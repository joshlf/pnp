/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeGridAssembly

/-!
# Propositional Embeddings, Depth-`6` `gridTseitin` Refutation, and Master Hierarchy

Formalizes the constant-depth propositional proof-complexity embeddings, unconditional strict
separations, and grand synthesis theorem, crediting
`cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`,
`Logics/Propositional/Frege.lean`) and `open-goat/pequalnp-proofs`
(`Defs/ProofComplexityLin.lean`):

1. **`DAGRes ≤_p AC⁰-Frege` & `AC⁰-Frege ≤_p AC⁰[p]-Frege`:**
   - Constructive depth-`1` translation of `DAGResProof` into `AC0FregeDerivation`
     (`ac0PKFrege_p_simulates_dagRes`), step-wise embedding of `AC0FregeDerivation` into
     `AC0ModPFregeDerivation` (`ac0ModPFrege_p_simulates_ac0PKFrege`), and transitive
     `ac0ModPFrege_p_simulates_ac0Frege` / `ac0ModPFrege_p_simulates_dagRes`.
2. **Depth-`6` Subexponential `gridTseitin` Refutation & Strict Separations:**
   - Transfers the constructive 3-level `gridTseitin_ac0PKFrege_depth6_subexp` (`≤ 2^(40·m^{3/2})`)
     bound from `ModularFregeGridAssembly` against `gridTseitin_dag_resolution_lower_bound`
     (`2^(m^2/4096)`), yielding `DAGRes ⊊_p AC⁰-Frege` (`ac0PKFrege_strictly_p_dominates_dagRes`),
     and transfers `benSassonTseitin_ac0ModP2_poly_refutation` against
     `ac0Frege_tseitin_exponential_lower_bound`, yielding `AC⁰-Frege ⊊_p AC⁰[2]-Frege`
     (`ac0ModP2_strictly_p_dominates_{ac0PKFrege,ac0Frege,dagRes}`).
3. **Master Constant-Depth Propositional Hierarchy Theorem:**
   - Unites `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege ≤_p pkFregeSystem`, distinct-prime
     `AC⁰[p]` vs. `AC⁰[q]` incomparability, and the bounded-arithmetic `V⁰ ⊊ V⁰[p]` reflection.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularFregeHierarchy

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeRefutations
open PNP.ModularFregeSeparations
open PNP.ModularFregeGridAssembly
open PNP.FregeTreeAndLogDepth

/-- Transitivity of polynomial simulation `PSimulates`. -/
theorem psimulates_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c₁, k₁, hsim12⟩ := h12
  obtain ⟨c₂, k₂, hsim23⟩ := h23
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₁ * max k₂ 1, fun {n cnf} π => ?_⟩
  obtain ⟨π2, hπ2⟩ := hsim23 π
  obtain ⟨π1, hπ1⟩ := hsim12 π2
  refine ⟨π1, ?_⟩
  let M := S₃.size π + cnfSize cnf + n + 2
  let E2 := max k₂ 1
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hMpos : 1 ≤ M := by omega
  have hpow_le : M ^ k₂ ≤ M ^ E2 := Nat.pow_le_pow_right hMpos (Nat.le_max_left k₂ 1)
  have hM_le : M ≤ M ^ E2 := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ E2 := Nat.pow_le_pow_right hMpos (Nat.le_max_right k₂ 1)
  have hleM : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c₂ + 1) * M ^ E2 := by
    have h1 : S₂.size π2 ≤ c₂ * M ^ E2 := Nat.le_trans hπ2 (Nat.mul_le_mul_left c₂ hpow_le)
    have h2 : cnfSize cnf + n + 2 ≤ M ^ E2 := Nat.le_trans (by dsimp only [M]; omega) hM_le
    have h3 : S₂.size π2 + (cnfSize cnf + n + 2) ≤ c₂ * M ^ E2 + M ^ E2 := Nat.add_le_add h1 h2
    calc S₂.size π2 + cnfSize cnf + n + 2
        = S₂.size π2 + (cnfSize cnf + n + 2) := by omega
      _ ≤ c₂ * M ^ E2 + M ^ E2 := h3
      _ = (c₂ + 1) * M ^ E2 := by rw [Nat.add_mul, Nat.one_mul]
  calc S₁.size π1
      ≤ c₁ * (S₂.size π2 + cnfSize cnf + n + 2) ^ k₁ := hπ1
    _ ≤ c₁ * ((c₂ + 1) * M ^ E2) ^ k₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleM _)
    _ = c₁ * ((c₂ + 1) ^ k₁ * (M ^ E2) ^ k₁) := by rw [Nat.mul_pow]
    _ = c₁ * (c₂ + 1) ^ k₁ * M ^ (k₁ * E2) := by
        rw [← Nat.pow_mul, Nat.mul_comm E2 k₁, Nat.mul_assoc]

private def negVarsAC0 {n : Nat} (c : Clause n) : List (AC02Formula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ c)).map AC02Formula.var

private def posVarsAC0 {n : Nat} (c : Clause n) : List (AC02Formula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ c)).map AC02Formula.var

private def clSeqAC0 {n : Nat} (c : Clause n) : AC0Sequent n :=
  ⟨negVarsAC0 c, posVarsAC0 c⟩

private theorem mem_negVarsAC0 {n : Nat} {c : Clause n} {x : AC02Formula n} :
    x ∈ negVarsAC0 c ↔ ∃ v : Fin n, (⟨v, false⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem mem_posVarsAC0 {n : Nat} {c : Clause n} {x : AC02Formula n} :
    x ∈ posVarsAC0 c ↔ ∃ v : Fin n, (⟨v, true⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem clSeqAC0_nil (n : Nat) : clSeqAC0 ([] : Clause n) = ⟨[], []⟩ := by
  have h1 : negVarsAC0 ([] : Clause n) = [] := by simp [negVarsAC0]
  have h2 : posVarsAC0 ([] : Clause n) = [] := by simp [posVarsAC0]
  dsimp only [clSeqAC0]
  rw [h1, h2]

private theorem varsAC0_noXor {n : Nat} (xs : List (Fin n)) :
    (xs.map AC02Formula.var).all AC02Formula.hasNoXor = true := by
  rw [List.all_map, List.all_eq_true]
  intro _ _
  rfl

private theorem varsAC0_maxDepth {n : Nat} (xs : List (Fin n)) :
    AC02Formula.depth.maxDepth (xs.map AC02Formula.var) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [AC02Formula.depth.maxDepth, AC02Formula.depth, ih]

private theorem varsAC0_sumSize {n : Nat} (xs : List (Fin n)) :
    AC02Formula.size.sumSize (xs.map AC02Formula.var) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [AC02Formula.size.sumSize, AC02Formula.size, ih, Nat.add_comm]

private theorem negVarsAC0_len {n : Nat} (c : Clause n) : (negVarsAC0 c).length ≤ n := by
  rw [negVarsAC0, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

private theorem posVarsAC0_len {n : Nat} (c : Clause n) : (posVarsAC0 c).length ≤ n := by
  rw [posVarsAC0, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

private theorem negVarsAC0_sumSize {n : Nat} (c : Clause n) :
    AC02Formula.size.sumSize (negVarsAC0 c) ≤ n := by
  have h : AC02Formula.size.sumSize (negVarsAC0 c) = (negVarsAC0 c).length := by
    dsimp only [negVarsAC0]; rw [varsAC0_sumSize, List.length_map]
  rw [h]; exact negVarsAC0_len c

private theorem posVarsAC0_sumSize {n : Nat} (c : Clause n) :
    AC02Formula.size.sumSize (posVarsAC0 c) ≤ n := by
  have h : AC02Formula.size.sumSize (posVarsAC0 c) = (posVarsAC0 c).length := by
    dsimp only [posVarsAC0]; rw [varsAC0_sumSize, List.length_map]
  rw [h]; exact posVarsAC0_len c

private theorem negVarsAC0_maxDepth {n : Nat} (c : Clause n) :
    AC02Formula.depth.maxDepth (negVarsAC0 c) = 0 := by
  dsimp only [negVarsAC0]; exact varsAC0_maxDepth _

private theorem posVarsAC0_maxDepth {n : Nat} (c : Clause n) :
    AC02Formula.depth.maxDepth (posVarsAC0 c) = 0 := by
  dsimp only [posVarsAC0]; exact varsAC0_maxDepth _

private theorem clSeqAC0_depth {n : Nat} (c : Clause n) : (clSeqAC0 c).depth = 0 := by
  dsimp only [clSeqAC0, AC0Sequent.depth]
  rw [negVarsAC0_maxDepth, posVarsAC0_maxDepth]
  rfl

private theorem clSeqAC0_size_le {n : Nat} (c : Clause n) : (clSeqAC0 c).size ≤ 2 * n + 1 := by
  dsimp only [clSeqAC0, AC0Sequent.size]
  have h1 := negVarsAC0_sumSize c
  have h2 := posVarsAC0_sumSize c
  omega

private theorem litToAC02_hasNoXor {n : Nat} (l : Lit n) : (litToAC02 l).hasNoXor = true := by
  dsimp only [litToAC02]; cases l.sign <;> rfl

private theorem litToAC02_size_le {n : Nat} (l : Lit n) : (litToAC02 l).size ≤ 2 := by
  dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]

private theorem clauseToAC02_hasNoXor_loc {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  have h0 : ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.hasNoXor = true) →
      AC02Formula.hasNoXor.allNoXor fs = true := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons _ _ ih =>
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true]
        exact ⟨hfs _ List.mem_cons_self, ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)⟩
  exact h0 _ fun f hf => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact litToAC02_hasNoXor l

private theorem clauseToAC02_size_le_loc {n : Nat} (c : Clause n) :
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02, AC02Formula.size]
  have hs : AC02Formula.size.sumSize (c.map litToAC02) ≤ 2 * c.length := by
    induction c with
    | nil => simp [AC02Formula.size.sumSize]
    | cons l ls ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
        have hl := litToAC02_size_le l
        omega
  omega

private def pushClauseLitCuts {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (c : Clause n) (hmax : 2 * n + 4 ≤ maxSz) :
    ∀ (ls : Clause n) (_hls : ∀ l ∈ ls, l ∈ c) (b : AC0FregeBuilder cnf d maxSz),
      { out : AC0FregeBuilder cnf d maxSz × List Nat × List (AC0FregeStep n) //
        out.1.steps = b.steps ++ out.2.2 ∧
        out.2.2.length ≤ 3 * ls.length ∧
        out.2.1.length = ls.length ∧
        (∀ (k : Nat) (hk : k < ls.length),
          ac0FregeGet (ac0FregeRun [] out.1.steps) (out.2.1.getD k 0) =
            some ⟨litToAC02 (ls[k]'hk) :: negVarsAC0 c, posVarsAC0 c⟩) }
  | [], _, b => ⟨(b, [], []), by simp⟩
  | l :: ls, _hls, b => by
      have ih := pushClauseLitCuts c hmax ls (fun x hx => _hls x (List.mem_cons_of_mem _ hx)) b
      let b1 := ih.1.1
      let idxs1 := ih.1.2.1
      let ex1 := ih.1.2.2
      have hl_c : l ∈ c := _hls l List.mem_cons_self
      have hn_sz := negVarsAC0_sumSize c
      have hp_sz := posVarsAC0_sumSize c
      have hn_nx : (negVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
      have hp_nx : (posVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
      have hn_dp : AC02Formula.depth.maxDepth (negVarsAC0 c) = 0 := negVarsAC0_maxDepth c
      have hp_dp : AC02Formula.depth.maxDepth (posVarsAC0 c) = 0 := posVarsAC0_maxDepth c
      have hax_v : (AC0FregeStep.ax (.var l.var)).isValid cnf (ac0FregeRun [] b1.steps) = true := rfl
      have hax_d : (AC0FregeStep.ax (.var l.var)).sequent.depth ≤ d := by
        simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
      have hax_s : (AC0FregeStep.ax (.var l.var)).sequent.size ≤ maxSz := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        omega
      let p_ax := b1.push (.ax (.var l.var)) hax_v hax_d hax_s
      let b2 := p_ax.1.1
      let i_ax := p_ax.1.2
      have hg_ax : ac0FregeGet (ac0FregeRun [] b2.steps) i_ax = some ⟨[.var l.var], [.var l.var]⟩ :=
        p_ax.2.2.2
      cases hs : l.sign with
      | true =>
          let tar : AC0Sequent n := ⟨litToAC02 l :: negVarsAC0 c, posVarsAC0 c⟩
          have hl_var : litToAC02 l = .var l.var := by simp [litToAC02, hs]
          have hl_nx : (litToAC02 l).hasNoXor = true := by rw [hl_var]; rfl
          have hst_v : (AC0FregeStep.struct i_ax tar.lhs tar.rhs).isValid cnf
              (ac0FregeRun [] b2.steps) = true := by
            dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg_ax ⊢
            rw [hg_ax]
            dsimp only [tar]
            simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons, List.mem_singleton]
            refine ⟨⟨⟨fun _ h => by subst h; rw [hl_var]; exact List.mem_cons_self,
              fun _ h => by
                subst h
                exact mem_posVarsAC0.mpr ⟨l.var, by rcases l with ⟨v, sg⟩; cases hs; exact hl_c, rfl⟩⟩,
              ⟨hl_nx, hn_nx⟩⟩, hp_nx⟩
          have hst_d : tar.depth ≤ d := by
            dsimp only [tar, AC0Sequent.depth, AC02Formula.depth.maxDepth]
            rw [hl_var]
            simp [AC02Formula.depth, hn_dp, hp_dp]
          have hst_s : tar.size ≤ maxSz := by
            dsimp only [tar, AC0Sequent.size, AC02Formula.size.sumSize]
            rw [hl_var]
            simp [AC02Formula.size]
            omega
          let p_st := b2.push (.struct i_ax tar.lhs tar.rhs) hst_v hst_d hst_s
          let b3 := p_st.1.1
          let i_st := p_st.1.2
          have h31 : b3.steps = b1.steps ++ [.ax (.var l.var), .struct i_ax tar.lhs tar.rhs] := by
            rw [p_st.2.1, p_ax.2.1, List.append_assoc]; rfl
          refine ⟨(b3, i_st :: idxs1, ex1 ++ [.ax (.var l.var), .struct i_ax tar.lhs tar.rhs]), ?_⟩
          refine ⟨by rw [h31, ih.2.1, List.append_assoc],
            by
              have hex1_len : ex1.length ≤ 3 * ls.length := ih.2.2.1
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega,
            by
              dsimp only [idxs1]
              simp [ih.2.2.2.1],
            ?_⟩
          intro k hk
          cases k with
          | zero => exact p_st.2.2.2
          | succ k' =>
              rw [h31]
              exact ac0FregeRun_mono_get b1.steps _ _ _ (ih.2.2.2.2 k' (Nat.succ_lt_succ_iff.mp hk))
      | false =>
          have hl_var : litToAC02 l = .neg (.var l.var) := by simp [litToAC02, hs]
          have hst_v : (AC0FregeStep.struct i_ax (negVarsAC0 c) (.var l.var :: posVarsAC0 c)).isValid cnf
              (ac0FregeRun [] b2.steps) = true := by
            dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg_ax ⊢
            rw [hg_ax]
            simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons, List.mem_singleton]
            refine ⟨⟨⟨fun _ h => by
                subst h
                exact mem_negVarsAC0.mpr ⟨l.var, by rcases l with ⟨v, sg⟩; cases hs; exact hl_c, rfl⟩,
              fun _ h => by subst h; exact List.mem_cons_self⟩, hn_nx⟩, ⟨rfl, hp_nx⟩⟩
          have hst_d : (AC0Sequent.mk (negVarsAC0 c) (.var l.var :: posVarsAC0 c)).depth ≤ d := by
            dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            simp [AC02Formula.depth, hn_dp, hp_dp]
          have hst_s : (AC0Sequent.mk (negVarsAC0 c) (.var l.var :: posVarsAC0 c)).size ≤ maxSz := by
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            simp [AC02Formula.size]
            omega
          let p_st := b2.push (.struct i_ax (negVarsAC0 c) (.var l.var :: posVarsAC0 c)) hst_v hst_d hst_s
          let b3 := p_st.1.1
          let i_st := p_st.1.2
          have hneg_v : (AC0FregeStep.negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)).isValid cnf
              (ac0FregeRun [] b3.steps) = true := by
            dsimp only [AC0FregeStep.isValid]
            have hget := p_st.2.2.2
            dsimp only [ac0FregeGet] at hget
            rw [hget]
            exact decide_eq_true rfl
          have hneg_d : (AC0FregeStep.negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)).sequent.depth ≤ d := by
            dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
            rw [hn_dp, hp_dp]; simp
          have hneg_s : (AC0FregeStep.negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)).sequent.size ≤
              maxSz := by
            dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega
          let p_neg := b3.push (.negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)) hneg_v hneg_d hneg_s
          let b4 := p_neg.1.1
          let i_neg := p_neg.1.2
          have h41 : b4.steps = b1.steps ++
              [.ax (.var l.var), .struct i_ax (negVarsAC0 c) (.var l.var :: posVarsAC0 c),
               .negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)] := by
            rw [p_neg.2.1, p_st.2.1, p_ax.2.1, List.append_assoc, List.append_assoc]; rfl
          refine ⟨(b4, i_neg :: idxs1, ex1 ++
              [.ax (.var l.var), .struct i_ax (negVarsAC0 c) (.var l.var :: posVarsAC0 c),
               .negL i_st (.var l.var) (negVarsAC0 c) (posVarsAC0 c)]), ?_⟩
          refine ⟨by rw [h41, ih.2.1, List.append_assoc],
            by
              have hex1_len : ex1.length ≤ 3 * ls.length := ih.2.2.1
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega,
            by
              dsimp only [idxs1]
              simp [ih.2.2.2.1],
            ?_⟩
          intro k hk
          cases k with
          | zero =>
              change ac0FregeGet (ac0FregeRun [] b4.steps) i_neg =
                some ⟨litToAC02 l :: negVarsAC0 c, posVarsAC0 c⟩
              rw [hl_var]
              exact p_neg.2.2.2
          | succ k' =>
              rw [h41]
              exact ac0FregeRun_mono_get b1.steps _ _ _ (ih.2.2.2.2 k' (Nat.succ_lt_succ_iff.mp hk))

private structure DagSimState {n : Nat} (cnf : CNF n) (d maxSz : Nat) (prev : List (Clause n)) where
  builder : AC0FregeBuilder cnf d maxSz
  idxs : List Nat
  len_eq : idxs.length = prev.length
  spec : ∀ (k : Nat), k < prev.length →
    ac0FregeGet (ac0FregeRun [] builder.steps) (idxs.getD k 0) =
      some (clSeqAC0 (prev.getD k []))

private def dagSimExtend {n : Nat} {cnf : CNF n} {d maxSz : Nat} {prev : List (Clause n)}
    (st : DagSimState cnf d maxSz prev) (c : Clause n) (b' : AC0FregeBuilder cnf d maxSz)
    (iNew : Nat) (extra : List (AC0FregeStep n)) (hextra : b'.steps = st.builder.steps ++ extra)
    (hnew : ac0FregeGet (ac0FregeRun [] b'.steps) iNew = some (clSeqAC0 c)) :
    DagSimState cnf d maxSz (prev ++ [c]) :=
  { builder := b'
    idxs := st.idxs ++ [iNew]
    len_eq := by simp [st.len_eq]
    spec := fun k hk => by
      have hk' : k < prev.length + 1 := by simpa using hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
      · have hi_lt : k < st.idxs.length := by rw [st.len_eq]; exact hlt
        have hi : (st.idxs ++ [iNew]).getD k 0 = st.idxs.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_lt, ← List.getD_eq_getElem?_getD]
        have hc : (prev ++ [c]).getD k [] = prev.getD k [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        rw [hi, hc, hextra]
        exact ac0FregeRun_mono_get st.builder.steps extra _ _ (st.spec k hlt)
      · subst heq
        have hi : (st.idxs ++ [iNew]).getD prev.length 0 = iNew := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.len_eq]),
            st.len_eq, Nat.sub_self]
          rfl
        have hc : (prev ++ [c]).getD prev.length [] = c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self]
          rfl
        rw [hi, hc]
        exact hnew }

private def simDagResSteps {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd1 : 1 ≤ d) (hmax : 2 * cnfSize cnf + 2 * n + 8 ≤ maxSz) :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (st : DagSimState cnf d maxSz prev),
      dagStepsValid cnf prev ss = true →
      { st' : DagSimState cnf d maxSz (prev ++ ss.map DAGResStep.clause) //
        st'.builder.steps.length ≤ st.builder.steps.length + ss.length * (3 * cnfSize cnf + 4) }
  | [], prev, st, _ =>
      ⟨{ builder := st.builder
         idxs := st.idxs
         len_eq := by simpa using st.len_eq
         spec := fun k hk => by simpa using st.spec k (by simpa using hk) },
       by simp⟩
  | s :: ss, prev, st, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hmax0 : 2 * n + 4 ≤ maxSz := by omega
      have hcs_depth : (clSeqAC0 s.clause).depth ≤ d := by
        rw [clSeqAC0_depth]; exact Nat.zero_le d
      have hcs_size : (clSeqAC0 s.clause).size ≤ maxSz := by
        have h1 := clSeqAC0_size_le s.clause; omega
      have hstep : { out : AC0FregeBuilder cnf d maxSz × Nat × List (AC0FregeStep n) //
          out.1.steps = st.builder.steps ++ out.2.2 ∧
          out.2.2.length ≤ 3 * cnfSize cnf + 4 ∧
          ac0FregeGet (ac0FregeRun [] out.1.steps) out.2.1 = some (clSeqAC0 s.clause) } := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            have hclen := length_lt_cnfSize hc
            have hcz_s := clauseToAC02_size_le_loc c
            have hcz_d : (clauseToAC02 c).depth = 1 := clauseToAC02_depth c
            have hcz_nx : (clauseToAC02 c).hasNoXor = true := clauseToAC02_hasNoXor_loc c
            have hn_nx : (negVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            have hp_nx : (posVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            have hn_dp : AC02Formula.depth.maxDepth (negVarsAC0 c) = 0 := negVarsAC0_maxDepth c
            have hp_dp : AC02Formula.depth.maxDepth (posVarsAC0 c) = 0 := posVarsAC0_maxDepth c
            have hn_sz := negVarsAC0_sumSize c
            have hp_sz := posVarsAC0_sumSize c
            have hyp_v : (AC0FregeStep.hyp c).isValid cnf (ac0FregeRun [] st.builder.steps) = true := hv.1
            have hyp_d : (AC0FregeStep.hyp c).sequent.depth ≤ d := by
              dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
              rw [hcz_d]; simp [hd1]
            have hyp_s : (AC0FregeStep.hyp c).sequent.size ≤ maxSz := by
              dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega
            let p_hyp := st.builder.push (.hyp c) hyp_v hyp_d hyp_s
            let b1 := p_hyp.1.1
            let i_hyp := p_hyp.1.2
            have hcuts := pushClauseLitCuts c hmax0 c (fun _ h => h) b1
            let b2 := hcuts.1.1
            let idxs_c := hcuts.1.2.1
            let ex_c := hcuts.1.2.2
            have h_orL_v : (AC0FregeStep.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c)).isValid
                cnf (ac0FregeRun [] b2.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨by rw [hcuts.2.2.2.1, List.length_map], hn_nx⟩, hp_nx⟩,
                List.all_eq_true.mpr fun pr hpr => ?_⟩
              obtain ⟨k, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
              rw [List.length_zip, hcuts.2.2.2.1, List.length_map, min_self] at hk
              have hk1 : k < idxs_c.length := by rw [hcuts.2.2.2.1]; exact hk
              have hk2 : k < (c.map litToAC02).length := by rw [List.length_map]; exact hk
              rw [List.getElem_zip] at hpr_eq
              rw [← hpr_eq, List.getElem_map]
              have hget := hcuts.2.2.2.2 k hk
              dsimp only [ac0FregeGet, b2, idxs_c] at hget
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hget
              exact decide_eq_true hget
            have h_orL_d : (AC0FregeStep.orL idxs_c (c.map litToAC02) (negVarsAC0 c)
                (posVarsAC0 c)).sequent.depth ≤ d := by
              dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
              change max (max (clauseToAC02 c).depth (AC02Formula.depth.maxDepth (negVarsAC0 c)))
                (AC02Formula.depth.maxDepth (posVarsAC0 c)) ≤ d
              rw [hcz_d, hn_dp, hp_dp]; omega
            have h_orL_s : (AC0FregeStep.orL idxs_c (c.map litToAC02) (negVarsAC0 c)
                (posVarsAC0 c)).sequent.size ≤ maxSz := by
              dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
              change (clauseToAC02 c).size + AC02Formula.size.sumSize (negVarsAC0 c) +
                AC02Formula.size.sumSize (posVarsAC0 c) + 1 ≤ maxSz
              omega
            let p_orL := b2.push (.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c))
              h_orL_v h_orL_d h_orL_s
            let b3 := p_orL.1.1
            let i_orL := p_orL.1.2
            have hi_hyp_b3 : ac0FregeGet (ac0FregeRun [] b3.steps) i_hyp = some ⟨[], [clauseToAC02 c]⟩ := by
              rw [p_orL.2.1, hcuts.2.1, List.append_assoc]
              exact ac0FregeRun_mono_get b1.steps _ _ _ p_hyp.2.2.2
            have h_st_v : (AC0FregeStep.struct i_hyp (negVarsAC0 c)
                (clauseToAC02 c :: posVarsAC0 c)).isValid cnf (ac0FregeRun [] b3.steps) = true := by
              dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi_hyp_b3 ⊢
              rw [hi_hyp_b3]
              simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons]
              refine ⟨⟨⟨(fun _ h => by cases h),
                (fun _ h => by
                  rw [List.mem_singleton.mp h]
                  exact List.mem_cons_self)⟩,
                hn_nx⟩, ⟨hcz_nx, hp_nx⟩⟩
            have h_st_d : (AC0Sequent.mk (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)).depth ≤ d := by
              dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
              rw [hcz_d, hn_dp, hp_dp]; omega
            have h_st_s : (AC0Sequent.mk (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)).size ≤ maxSz := by
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
            let p_st := b3.push (.struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c))
              h_st_v h_st_d h_st_s
            let b4 := p_st.1.1
            let i_st := p_st.1.2
            have hi_orL_b4 : ac0FregeGet (ac0FregeRun [] b4.steps) i_orL =
                some ⟨clauseToAC02 c :: negVarsAC0 c, posVarsAC0 c⟩ := by
              rw [p_st.2.1]
              exact ac0FregeRun_mono_get b3.steps _ _ _ p_orL.2.2.2
            have h_cut_v : (AC0FregeStep.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c)
                (posVarsAC0 c)).isValid cnf (ac0FregeRun [] b4.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              dsimp only [ac0FregeGet] at hi_orL_b4
              have hst4 := p_st.2.2.2
              dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hst4
              rw [hst4, hi_orL_b4]
              simp
            let p_cut := b4.push (.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c))
              h_cut_v hcs_depth hcs_size
            have hc_eq := p_cut.2.1
            have hs_eq := p_st.2.1
            have ho_eq := p_orL.2.1
            have hx_eq := hcuts.2.1
            have hh_eq := p_hyp.2.1
            let exAll : List (AC0FregeStep n) := [.hyp c] ++ ex_c ++
              [.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c),
               .struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c),
               .cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)]
            have hsteps_eq : p_cut.1.1.steps = st.builder.steps ++ exAll := by
              calc p_cut.1.1.steps
                  = b4.steps ++ [.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)] := hc_eq
                _ = (b3.steps ++ [.struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)]) ++
                      [.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)] :=
                    congrArg (· ++ _) hs_eq
                _ = ((b2.steps ++ [.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c)]) ++
                      [.struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)]) ++
                      [.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)] :=
                    congrArg (· ++ _ ++ _) ho_eq
                _ = (((b1.steps ++ ex_c) ++
                      [.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c)]) ++
                      [.struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)]) ++
                      [.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)] :=
                    congrArg (· ++ _ ++ _ ++ _) hx_eq
                _ = ((((st.builder.steps ++ [.hyp c]) ++ ex_c) ++
                      [.orL idxs_c (c.map litToAC02) (negVarsAC0 c) (posVarsAC0 c)]) ++
                      [.struct i_hyp (negVarsAC0 c) (clauseToAC02 c :: posVarsAC0 c)]) ++
                      [.cut i_st i_orL (clauseToAC02 c) (negVarsAC0 c) (posVarsAC0 c)] :=
                    congrArg (· ++ _ ++ _ ++ _ ++ _) hh_eq
                _ = st.builder.steps ++ exAll := by simp [exAll, List.append_assoc]
            refine ⟨(p_cut.1.1, p_cut.1.2, exAll), hsteps_eq, ?_, p_cut.2.2.2⟩
            have hxlen : ex_c.length ≤ 3 * c.length := hcuts.2.2.1
            dsimp only [exAll]
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
        | weaken idx c =>
            have hv1 := hv.1
            dsimp only [DAGResStep.isValid] at hv1
            have hn_nx : (negVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            have hp_nx : (posVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hv1; cases hv1
            · rw [hget] at hv1
              have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                of_decide_eq_true (List.all_eq_true.mp hv1 lt hlt)
              have hlt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
              have hc₀_eq : prev.getD idx [] = c₀ := by
                rw [List.getD_eq_getElem?_getD, hget]; rfl
              have hspec := st.spec idx hlt
              rw [hc₀_eq] at hspec
              let i₀ := st.idxs.getD idx 0
              have hsv : (AC0FregeStep.struct i₀ (negVarsAC0 c) (posVarsAC0 c)).isValid cnf
                  (ac0FregeRun [] st.builder.steps) = true := by
                dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hspec ⊢
                rw [hspec]
                simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
                refine ⟨⟨⟨fun x hx => by
                    obtain ⟨v, hv, rfl⟩ := mem_negVarsAC0.mp hx
                    exact mem_negVarsAC0.mpr ⟨v, hsub _ hv, rfl⟩,
                  fun x hx => by
                    obtain ⟨v, hv, rfl⟩ := mem_posVarsAC0.mp hx
                    exact mem_posVarsAC0.mpr ⟨v, hsub _ hv, rfl⟩⟩, hn_nx⟩, hp_nx⟩
              let p_st := st.builder.push (.struct i₀ (negVarsAC0 c) (posVarsAC0 c)) hsv hcs_depth hcs_size
              refine ⟨(p_st.1.1, p_st.1.2, [.struct i₀ (negVarsAC0 c) (posVarsAC0 c)]),
                p_st.2.1, by simp, p_st.2.2.2⟩
        | resolve v iL iR c =>
            have hv1 := hv.1
            dsimp only [DAGResStep.isValid] at hv1
            have hn_nx : (negVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            have hp_nx : (posVarsAC0 c).all AC02Formula.hasNoXor = true := varsAC0_noXor _
            have hn_dp : AC02Formula.depth.maxDepth (negVarsAC0 c) = 0 := negVarsAC0_maxDepth c
            have hp_dp : AC02Formula.depth.maxDepth (posVarsAC0 c) = 0 := posVarsAC0_maxDepth c
            have hn_sz := negVarsAC0_sumSize c
            have hp_sz := posVarsAC0_sumSize c
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hv1; cases hv1
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hv1; cases hv1
              · rw [hL, hR] at hv1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv1
                have hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c := hv1.1.2
                have hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c := hv1.2
                have hiL : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                have hcL_eq : prev.getD iL [] = cL := by
                  rw [List.getD_eq_getElem?_getD, hL]; rfl
                have hcR_eq : prev.getD iR [] = cR := by
                  rw [List.getD_eq_getElem?_getD, hR]; rfl
                have hspL := st.spec iL hiL; rw [hcL_eq] at hspL
                have hspR := st.spec iR hiR; rw [hcR_eq] at hspR
                let idxL := st.idxs.getD iL 0
                let idxR := st.idxs.getD iR 0
                have hvL : (AC0FregeStep.struct idxL (negVarsAC0 c) (.var v :: posVarsAC0 c)).isValid cnf
                    (ac0FregeRun [] st.builder.steps) = true := by
                  dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hspL ⊢
                  rw [hspL]
                  simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons]
                  refine ⟨⟨⟨fun x hx => by
                      obtain ⟨u, hu, rfl⟩ := mem_negVarsAC0.mp hx
                      rcases hsL _ hu with heq | hmem
                      · cases heq
                      · exact mem_negVarsAC0.mpr ⟨u, hmem, rfl⟩,
                    fun x hx => by
                      obtain ⟨u, hu, rfl⟩ := mem_posVarsAC0.mp hx
                      rcases hsL _ hu with heq | hmem
                      · cases heq; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (mem_posVarsAC0.mpr ⟨u, hmem, rfl⟩)⟩,
                    hn_nx⟩, ⟨rfl, hp_nx⟩⟩
                have hdL : (AC0Sequent.mk (negVarsAC0 c) (.var v :: posVarsAC0 c)).depth ≤ d := by
                  dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [hn_dp, hp_dp]; simp [AC02Formula.depth]
                have hszL : (AC0Sequent.mk (negVarsAC0 c) (.var v :: posVarsAC0 c)).size ≤ maxSz := by
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  simp [AC02Formula.size]; omega
                let pL := st.builder.push (.struct idxL (negVarsAC0 c) (.var v :: posVarsAC0 c))
                  hvL hdL hszL
                have hspR1 : ac0FregeGet (ac0FregeRun [] pL.1.1.steps) idxR = some (clSeqAC0 cR) := by
                  rw [pL.2.1]; exact ac0FregeRun_mono_get st.builder.steps _ _ _ hspR
                have hvR : (AC0FregeStep.struct idxR (.var v :: negVarsAC0 c) (posVarsAC0 c)).isValid cnf
                    (ac0FregeRun [] pL.1.1.steps) = true := by
                  dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hspR1 ⊢
                  rw [hspR1]
                  simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons]
                  refine ⟨⟨⟨fun x hx => by
                      obtain ⟨u, hu, rfl⟩ := mem_negVarsAC0.mp hx
                      rcases hsR _ hu with heq | hmem
                      · cases heq; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (mem_negVarsAC0.mpr ⟨u, hmem, rfl⟩),
                    fun x hx => by
                      obtain ⟨u, hu, rfl⟩ := mem_posVarsAC0.mp hx
                      rcases hsR _ hu with heq | hmem
                      · cases heq
                      · exact mem_posVarsAC0.mpr ⟨u, hmem, rfl⟩⟩,
                    ⟨rfl, hn_nx⟩⟩, hp_nx⟩
                have hdR : (AC0Sequent.mk (.var v :: negVarsAC0 c) (posVarsAC0 c)).depth ≤ d := by
                  dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [hn_dp, hp_dp]; simp [AC02Formula.depth]
                have hszR : (AC0Sequent.mk (.var v :: negVarsAC0 c) (posVarsAC0 c)).size ≤ maxSz := by
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  simp [AC02Formula.size]; omega
                let pR := pL.1.1.push (.struct idxR (.var v :: negVarsAC0 c) (posVarsAC0 c)) hvR hdR hszR
                have hiL_R : ac0FregeGet (ac0FregeRun [] pR.1.1.steps) pL.1.2 =
                    some ⟨negVarsAC0 c, .var v :: posVarsAC0 c⟩ := by
                  rw [pR.2.1]; exact ac0FregeRun_mono_get pL.1.1.steps _ _ _ pL.2.2.2
                have hvC : (AC0FregeStep.cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c)
                    (posVarsAC0 c)).isValid cnf (ac0FregeRun [] pR.1.1.steps) = true := by
                  dsimp only [AC0FregeStep.isValid]
                  dsimp only [ac0FregeGet] at hiL_R
                  have hr2 := pR.2.2.2
                  dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hr2
                  rw [hiL_R, hr2]
                  simp
                let pC := pR.1.1.push (.cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c) (posVarsAC0 c))
                  hvC hcs_depth hcs_size
                have hpC_eq := pC.2.1
                have hpR_eq := pR.2.1
                have hpL_eq := pL.2.1
                let exR : List (AC0FregeStep n) :=
                  [.struct idxL (negVarsAC0 c) (.var v :: posVarsAC0 c),
                   .struct idxR (.var v :: negVarsAC0 c) (posVarsAC0 c),
                   .cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c) (posVarsAC0 c)]
                have hstC : pC.1.1.steps = st.builder.steps ++ exR := by
                  calc pC.1.1.steps
                      = pR.1.1.steps ++ [.cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c) (posVarsAC0 c)] := hpC_eq
                    _ = (pL.1.1.steps ++ [.struct idxR (.var v :: negVarsAC0 c) (posVarsAC0 c)]) ++
                          [.cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c) (posVarsAC0 c)] :=
                        congrArg (· ++ _) hpR_eq
                    _ = ((st.builder.steps ++ [.struct idxL (negVarsAC0 c) (.var v :: posVarsAC0 c)]) ++
                          [.struct idxR (.var v :: negVarsAC0 c) (posVarsAC0 c)]) ++
                          [.cut pL.1.2 pR.1.2 (.var v) (negVarsAC0 c) (posVarsAC0 c)] :=
                        congrArg (· ++ _ ++ _) hpL_eq
                    _ = st.builder.steps ++ exR := by simp [exR, List.append_assoc]
                refine ⟨(pC.1.1, pC.1.2, exR), hstC, by simp [exR], pC.2.2.2⟩
      let st1 := dagSimExtend st s.clause hstep.1.1 hstep.1.2.1 hstep.1.2.2 hstep.2.1 hstep.2.2.2
      have ih := simDagResSteps hd1 hmax ss (prev ++ [s.clause]) st1 hv.2
      have hst1_len : st1.builder.steps.length ≤ st.builder.steps.length + (3 * cnfSize cnf + 4) := by
        dsimp only [st1, dagSimExtend]
        rw [hstep.2.1, List.length_append]
        have := hstep.2.2.1
        omega
      have hl_ss : (s :: ss).length = ss.length + 1 := rfl
      refine ⟨{ builder := ih.1.builder
                idxs := ih.1.idxs
                len_eq := by simpa [List.append_assoc] using ih.1.len_eq
                spec := fun k hk => by
                  simpa [List.append_assoc] using ih.1.spec k (by simpa [List.append_assoc] using hk) },
        ?_⟩
      change ih.1.builder.steps.length ≤ st.builder.steps.length + (s :: ss).length * (3 * cnfSize cnf + 4)
      rw [hl_ss, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans ih.2 (by omega)

/-- Weaken depth bound on an `AC0FregeDerivation` preserving symbol size. -/
def ac0FregeDerivation_weakenDepth {n : Nat} {cnf : CNF n} {d₁ d₂ : Nat} {target : AC0Sequent n}
    (h : d₁ ≤ d₂) (π : AC0FregeDerivation cnf d₁ target) : AC0FregeDerivation cnf d₂ target where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq
  depth_le := Nat.le_trans π.depth_le h
  no_xor := π.no_xor

/-- Symbol size is unchanged by `ac0FregeDerivation_weakenDepth`. -/
@[simp] theorem ac0FregeDerivation_weakenDepth_symbolSize {n : Nat} {cnf : CNF n} {d₁ d₂ : Nat}
    {target : AC0Sequent n} (h : d₁ ≤ d₂) (π : AC0FregeDerivation cnf d₁ target) :
    (ac0FregeDerivation_weakenDepth h π).symbolSize = π.symbolSize := rfl

/-- **Depth-`1` Sequent `AC⁰`-Frege `p`-Simulates General DAG Resolution (`[propext, Quot.sound]`):**
every `DAGResProof cnf` translates constructively into a depth-`1` `AC0FregeRefutation cnf 1`
with polynomial symbol size `O((π.size + cnfSize cnf + n + 2)^3)`. -/
theorem ac0PKFrege_p_simulates_dagRes : PSimulates (ac0PKFregeSystem 1) dagResSystem := by
  refine ⟨64, 3, fun {n cnf} (π : DAGResProof cnf) => ?_⟩
  let maxSz := 2 * cnfSize cnf + 2 * n + 8
  let st0 : DagSimState cnf 1 maxSz [] :=
    { builder := AC0FregeBuilder.empty cnf 1 maxSz
      idxs := []
      len_eq := rfl
      spec := fun k hk => by cases hk }
  have hsim := simDagResSteps (cnf := cnf) (d := 1) (maxSz := maxSz) (Nat.le_refl 1) (Nat.le_refl _)
    π.steps [] st0 π.valid
  let stEnd := hsim.1
  have hne : π.steps ≠ [] := π.nonempty
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil hne
  let kLast := π.steps.length - 1
  have hkLast : kLast < ([] ++ π.steps.map DAGResStep.clause).length := by
    simp [kLast]; exact hpos
  have hspLast := stEnd.spec kLast hkLast
  have hcLast : ([] ++ π.steps.map DAGResStep.clause).getD kLast [] = [] := by
    rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hlt_s : kLast < π.steps.length := Nat.sub_lt hpos Nat.one_pos
    rw [List.getElem?_eq_getElem hlt_s, Option.map_some, Option.getD_some]
    have hgl : π.steps[kLast]'hlt_s = π.steps.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    rw [hgl, π.last_nil]
  rw [hcLast, clSeqAC0_nil] at hspLast
  let iLast := stEnd.idxs.getD kLast 0
  have hfv : (AC0FregeStep.struct iLast [] []).isValid cnf (ac0FregeRun [] stEnd.builder.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hspLast ⊢
    rw [hspLast]
    simp [listSubsetBool]
  let pFin := stEnd.builder.push (.struct iLast [] []) hfv (Nat.zero_le 1)
    (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz])
  have hbne : pFin.1.1.steps ≠ [] := by
    rw [pFin.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlastEq : ac0FregeGet (ac0FregeRun [] pFin.1.1.steps) (pFin.1.1.steps.length - 1) =
      some ⟨[], []⟩ := by
    have hl : pFin.1.1.steps.length - 1 = pFin.1.2 := by
      rw [pFin.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel, pFin.2.2.1]
    rw [hl]
    exact pFin.2.2.2
  refine ⟨pFin.1.1.toDerivation hbne hlastEq, ?_⟩
  have hsz := pFin.1.1.toDerivation_symbolSize_le hbne hlastEq
  have hsteps_le : pFin.1.1.steps.length ≤ π.steps.length * (3 * cnfSize cnf + 4) + 1 := by
    rw [pFin.2.1, List.length_append, List.length_singleton]
    have hbd : stEnd.builder.steps.length ≤ 0 + π.steps.length * (3 * cnfSize cnf + 4) := hsim.2
    rw [Nat.zero_add] at hbd
    exact Nat.succ_le_succ hbd
  let M := π.size + cnfSize cnf + n + 2
  have hM1 : π.steps.length ≤ M := by dsimp only [M, dagResSystem, DAGResProof.size]; omega
  have hM2 : 3 * cnfSize cnf + 4 ≤ 4 * M := by dsimp only [M]; omega
  have hM3 : maxSz ≤ 4 * M := by dsimp only [maxSz, M]; omega
  have h1 : pFin.1.1.steps.length ≤ 5 * M ^ 2 := by
    calc pFin.1.1.steps.length
        ≤ M * (4 * M) + 1 := Nat.le_trans hsteps_le (Nat.succ_le_succ (Nat.mul_le_mul hM1 hM2))
      _ ≤ 5 * M ^ 2 := by
          have hMpos : 1 ≤ M * M := Nat.mul_pos (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          rw [Nat.pow_two]; nlinarith
  have h2 : pFin.1.1.steps.length * maxSz + 1 ≤ 64 * M ^ 3 := by
    have hMpos : 1 ≤ M * M * M := by dsimp only [M]; nlinarith
    calc pFin.1.1.steps.length * maxSz + 1
        ≤ (5 * M ^ 2) * (4 * M) + 1 := Nat.succ_le_succ (Nat.mul_le_mul h1 hM3)
      _ = 20 * (M * M * M) + 1 := by rw [Nat.pow_two]; ring
      _ ≤ 64 * M ^ 3 := by rw [show M ^ 3 = M * M * M by ring]; nlinarith
  exact Nat.le_trans hsz h2

/-- For every depth `d ≥ 1`, `ac0PKFregeSystem d` `p`-simulates `dagResSystem`. -/
theorem ac0PKFrege_p_simulates_dagRes_ge {d : Nat} (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) dagResSystem := by
  obtain ⟨c, k, hsim⟩ := ac0PKFrege_p_simulates_dagRes
  exact ⟨c, k, fun π =>
    let ⟨π', hπ'⟩ := hsim π
    ⟨ac0FregeDerivation_weakenDepth hd π', hπ'⟩⟩

/-- Translate an `AC02Formula n` into `AC0ModPFormula p n` (`xorList` maps to `const false` since
valid pure `AC⁰`-Frege derivations are XOR-free). -/
def ac02ToModP {p n : Nat} : AC02Formula n → AC0ModPFormula p n
  | .var i => .var i
  | .const b => .const b
  | .neg φ => .neg (ac02ToModP φ)
  | .orList fs => .bigOr (fs.map ac02ToModP)
  | .andList fs => .bigAnd (fs.map ac02ToModP)
  | .xorList _ => .const false

mutual
  private theorem ac02ToModP_depth_of_noXor {p n : Nat} :
      ∀ φ : AC02Formula n, φ.hasNoXor = true → (ac02ToModP (p := p) φ).depth = φ.depth
    | .var _, _ => by simp [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
    | .const _, _ => by simp [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
    | .neg φ, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        exact ac02ToModP_depth_of_noXor φ h
    | .orList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        rw [ac02ToModP_maxDepth fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .andList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        rw [ac02ToModP_maxDepth fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .xorList _, h => by cases h
  private theorem ac02ToModP_maxDepth {p n : Nat} :
      ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = true →
        AC0ModPCircuit.depth.listMaxDepth (fs.map (ac02ToModP (p := p))) =
          AC02Formula.depth.maxDepth fs
    | [], _ => rfl
    | f :: fs, h => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h
        simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth, AC02Formula.depth.maxDepth]
        rw [ac02ToModP_depth_of_noXor f h.1, ac02ToModP_maxDepth fs h.2]
end

mutual
  private theorem ac02ToModP_size_of_noXor {p n : Nat} :
      ∀ φ : AC02Formula n, φ.hasNoXor = true → (ac02ToModP (p := p) φ).size = φ.size
    | .var _, _ => by simp [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
    | .const _, _ => by simp [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
    | .neg φ, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_size_of_noXor φ h]
    | .orList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_sumSize fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .andList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_sumSize fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .xorList _, h => by cases h
  private theorem ac02ToModP_sumSize {p n : Nat} :
      ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = true →
        AC0ModPCircuit.size.listSumSize (fs.map (ac02ToModP (p := p))) =
          AC02Formula.size.sumSize fs
    | [], _ => rfl
    | f :: fs, h => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC02Formula.size.sumSize]
        rw [ac02ToModP_size_of_noXor f h.1, ac02ToModP_sumSize fs h.2]
end

private theorem ac02ToModP_clause {p n : Nat} (c : Clause n) :
    ac02ToModP (p := p) (clauseToAC02 c) = clauseToAC0ModP c := by
  dsimp only [clauseToAC02, clauseToAC0ModP]
  simp only [ac02ToModP]
  congr 1
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, ih]
      congr 1
      dsimp only [litToAC02, litToAC0ModP]
      cases hs : l.sign
      · simp [hs, ac02ToModP]
      · simp [hs, ac02ToModP]

private def ac0SeqToModP {p n : Nat} (S : AC0Sequent n) : AC0ModPSequent p n :=
  ⟨S.lhs.map ac02ToModP, S.rhs.map ac02ToModP⟩

private theorem map_ac02ToModP_maxDepth {p n : Nat} :
    ∀ xs : List (AC02Formula n), (∀ x ∈ xs, x.hasNoXor = true) →
      AC0ModPCircuit.depth.listMaxDepth (xs.map (ac02ToModP (p := p))) =
        AC02Formula.depth.maxDepth xs
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth, AC02Formula.depth.maxDepth]
      rw [ac02ToModP_depth_of_noXor x (h x List.mem_cons_self),
        map_ac02ToModP_maxDepth xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem map_ac02ToModP_sumSize {p n : Nat} :
    ∀ xs : List (AC02Formula n), (∀ x ∈ xs, x.hasNoXor = true) →
      AC0ModPCircuit.size.listSumSize (xs.map (ac02ToModP (p := p))) =
        AC02Formula.size.sumSize xs
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC02Formula.size.sumSize]
      rw [ac02ToModP_size_of_noXor x (h x List.mem_cons_self),
        map_ac02ToModP_sumSize xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem ac0SeqToModP_depth {p n : Nat} {S : AC0Sequent n} (hx : S.hasNoXor = true) :
    (ac0SeqToModP (p := p) S).depth = S.depth := by
  simp only [AC0Sequent.hasNoXor, Bool.and_eq_true, List.all_eq_true] at hx
  dsimp only [ac0SeqToModP, AC0ModPSequent.depth, AC0Sequent.depth]
  rw [map_ac02ToModP_maxDepth S.lhs hx.1, map_ac02ToModP_maxDepth S.rhs hx.2]

private theorem ac0SeqToModP_size {p n : Nat} {S : AC0Sequent n} (hx : S.hasNoXor = true) :
    (ac0SeqToModP (p := p) S).size = S.size := by
  simp only [AC0Sequent.hasNoXor, Bool.and_eq_true, List.all_eq_true] at hx
  dsimp only [ac0SeqToModP, AC0ModPSequent.size, AC0Sequent.size]
  rw [map_ac02ToModP_sumSize S.lhs hx.1, map_ac02ToModP_sumSize S.rhs hx.2]

private def ac0StepToModP {p n : Nat} : AC0FregeStep n → AC0ModPFregeStep p n
  | .hyp c => .hyp c
  | .ax φ => .ax (ac02ToModP φ)
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ Δ => .struct i (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .cut i j φ Γ Δ => .cut i j (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .negL i φ Γ Δ => .negL i (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .negR i φ Γ Δ => .negR i (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .andL i k fs Γ Δ => .andL i k (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .andR ks fs Γ Δ => .andR ks (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .orL ks fs Γ Δ => .orL ks (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)
  | .orR i k fs Γ Δ => .orR i k (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)

private theorem ac0StepToModP_sequent {p n : Nat} (hp : 0 < p) (s : AC0FregeStep n) :
    (ac0StepToModP (p := p) s).sequent hp = ac0SeqToModP s.sequent := by
  cases s <;>
    simp [ac0StepToModP, AC0ModPFregeStep.sequent, AC0FregeStep.sequent, ac0SeqToModP,
      ac02ToModP, ac02ToModP_clause]

private theorem getD_map_lt {α β : Type} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (k : Nat), k < xs.length → (xs.map f).getD k db = f (xs.getD k da)
  | [], _, hk => by cases hk
  | x :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => getD_map_lt f da db xs k (Nat.succ_lt_succ_iff.mp hk)

private theorem ac0StepToModP_isValid {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0Sequent n)) (s : AC0FregeStep n)
    (hv : s.isValid cnf prev = true) :
    (ac0StepToModP (p := p) s).isValid hp cnf (prev.map ac0SeqToModP) = true := by
  have hget : ∀ idx S, prev[idx]? = some S →
      ac0ModPGet (prev.map (ac0SeqToModP (p := p))) idx = some (ac0SeqToModP S) := by
    intro idx S h
    dsimp only [ac0ModPGet]
    rw [List.getElem?_map, h, Option.map_some]
  cases s with
  | hyp _ => exact hv
  | ax _ | constFalseL | constTrueR => rfl
  | struct idx Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[idx]? with
      | none => simp [hi] at hv
      | some S =>
          simp only [hi, Bool.and_eq_true, listSubsetBool_eq_true_iff] at hv
          dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
          rw [hget idx S hi]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun _ h => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
              exact List.mem_map_of_mem (hv.1.1.1 x hx),
            fun _ h => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
              exact List.mem_map_of_mem (hv.1.1.2 x hx)⟩
  | cut i j φ Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      rw [hget i _ hv.1, hget j _ hv.2]
      simp [ac0SeqToModP]
  | negL i φ Γ Δ =>
      simp only [AC0FregeStep.isValid, decide_eq_true_eq] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      rw [hget i _ hv]
      simp [ac0SeqToModP]
  | negR i φ Γ Δ =>
      simp only [AC0FregeStep.isValid, decide_eq_true_eq] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      rw [hget i _ hv]
      simp [ac0SeqToModP]
  | andL i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map]
      refine ⟨hv.1.1, ?_⟩
      have hgd := getD_map_lt (ac02ToModP (p := p)) (.const false) (.const true) fs k hv.1.1
      rw [hget i _ hv.2]
      dsimp only [ac0SeqToModP]
      simp only [List.map_cons, hgd]
  | orR i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map]
      refine ⟨hv.1.1, ?_⟩
      have hgd := getD_map_lt (ac02ToModP (p := p)) (.const false) (.const false) fs k hv.1.1
      rw [hget i _ hv.2]
      dsimp only [ac0SeqToModP]
      simp only [List.map_cons, hgd]
  | andR ks fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
      refine ⟨hv.1.1.1, fun pr hpr => ?_⟩
      obtain ⟨idx, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
      have hk1 : idx < ks.length := by
        have := hk; simp only [List.length_zip, List.length_map, hv.1.1.1, min_self] at this
        rw [hv.1.1.1]; exact this
      have hk2 : idx < fs.length := by rw [hv.1.1.1] at hk1; exact hk1
      rw [List.getElem_zip] at hpr_eq
      rw [← hpr_eq, List.getElem_map]
      have hpr0 : (ks[idx], fs[idx]) ∈ ks.zip fs := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hk1, hk2], by rw [List.getElem_zip]⟩
      rw [hget _ _ (hv.2 _ hpr0)]
      simp [ac0SeqToModP]
  | orL ks fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [ac0StepToModP, AC0ModPFregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
      refine ⟨hv.1.1.1, fun pr hpr => ?_⟩
      obtain ⟨idx, hk, hpr_eq⟩ := List.mem_iff_getElem.mp hpr
      have hk1 : idx < ks.length := by
        have := hk; simp only [List.length_zip, List.length_map, hv.1.1.1, min_self] at this
        rw [hv.1.1.1]; exact this
      have hk2 : idx < fs.length := by rw [hv.1.1.1] at hk1; exact hk1
      rw [List.getElem_zip] at hpr_eq
      rw [← hpr_eq, List.getElem_map]
      have hpr0 : (ks[idx], fs[idx]) ∈ ks.zip fs := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hk1, hk2], by rw [List.getElem_zip]⟩
      rw [hget _ _ (hv.2 _ hpr0)]
      simp [ac0SeqToModP]

private theorem ac0FregeSteps_to_modP_inv {p n : Nat} (hp : 0 < p) (cnf : CNF n) :
    ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev ss = true →
      ac0ModPRun hp (prev.map ac0SeqToModP) (ss.map ac0StepToModP) =
        (ac0FregeRun prev ss).map ac0SeqToModP ∧
      ac0ModPStepsValid hp cnf (prev.map ac0SeqToModP) (ss.map ac0StepToModP) = true
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have ih := ac0FregeSteps_to_modP_inv hp cnf ss (prev ++ [s.sequent]) hv.2
      simp only [List.map_cons, ac0ModPRun, ac0ModPStepsValid, ac0FregeRun, ac0StepToModP_sequent]
      rw [← List.map_singleton (f := ac0SeqToModP (p := p)), ← List.map_append]
      exact ⟨ih.1, (Bool.and_eq_true _ _).mpr ⟨ac0StepToModP_isValid hp cnf prev s hv.1, ih.2⟩⟩

private theorem foldl_max_depth_map_eq {p n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (init : Nat),
      (∀ S ∈ xs, S.hasNoXor = true) →
      (xs.map (ac0SeqToModP (p := p))).foldl (fun acc S => max acc S.depth) init =
        xs.foldl (fun acc S => max acc S.depth) init
  | [], _, _ => rfl
  | S :: xs, init, h => by
      simp only [List.map_cons, List.foldl_cons]
      rw [ac0SeqToModP_depth (h S List.mem_cons_self)]
      exact foldl_max_depth_map_eq xs _ fun T hT => h T (List.mem_cons_of_mem _ hT)

private theorem foldl_sum_size_map_eq {p n : Nat} :
    ∀ (xs : List (AC0Sequent n)) (init : Nat),
      (∀ S ∈ xs, S.hasNoXor = true) →
      (xs.map (ac0SeqToModP (p := p))).foldl (fun acc S => acc + S.size) init =
        xs.foldl (fun acc S => acc + S.size) init
  | [], _, _ => rfl
  | S :: xs, init, h => by
      simp only [List.map_cons, List.foldl_cons]
      rw [ac0SeqToModP_size (h S List.mem_cons_self)]
      exact foldl_sum_size_map_eq xs _ fun T hT => h T (List.mem_cons_of_mem _ hT)

/-- **General Modular Frege `p`-Simulates Pure `AC⁰`-Frege (`AC⁰-Frege ≤_p AC⁰[p]-Frege`):**
for every modulus `p ≥ 1` and depth `d`, `ac0ModPFregeSystem p d hp` `p`-simulates
`ac0PKFregeSystem d` with exact same depth `d` and exact `1×` symbol size. -/
theorem ac0ModPFrege_p_simulates_ac0PKFrege (p d : Nat) (hp : 0 < p) :
    PSimulates (ac0ModPFregeSystem p d hp) (ac0PKFregeSystem d) := by
  refine ⟨1, 1, fun {n cnf} (π : AC0FregeRefutation cnf d) => ?_⟩
  have hinv := ac0FregeSteps_to_modP_inv hp cnf π.steps [] π.valid
  have hrun : ac0ModPRun hp [] (π.steps.map (ac0StepToModP (p := p))) =
      (ac0FregeRun [] π.steps).map ac0SeqToModP := hinv.1
  have hnx : ∀ S ∈ ac0FregeRun [] π.steps, S.hasNoXor = true := List.all_eq_true.mp π.no_xor
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let π' : AC0ModPFregeRefutation p hp cnf d :=
    { steps := π.steps.map (ac0StepToModP (p := p))
      valid := hinv.2
      nonempty := by simp [π.nonempty]
      last_eq := by
        simp only [List.length_map]
        rw [hrun, getD_map_lt (ac0SeqToModP (p := p)) ⟨[], []⟩ ⟨[], []⟩
          (ac0FregeRun [] π.steps) (π.steps.length - 1) hlt, π.last_eq]
        rfl
      depth_le := by
        rw [hrun, foldl_max_depth_map_eq _ 0 hnx]
        exact π.depth_le }
  refine ⟨π', ?_⟩
  have hsz : π'.symbolSize = π.symbolSize := by
    dsimp only [π', AC0ModPFregeDerivation.symbolSize, AC0FregeDerivation.symbolSize]
    rw [hrun, foldl_sum_size_map_eq _ 0 hnx]
  show π'.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]
  omega

/-- For every modulus `p ≥ 1` and depth `d`, `ac0ModPFregeSystem p d hp` `p`-simulates
formula-based `ac0FregeSystem d`. -/
theorem ac0ModPFrege_p_simulates_ac0Frege (p d : Nat) (hp : 0 < p) :
    PSimulates (ac0ModPFregeSystem p d hp) (ac0FregeSystem d) :=
  psimulates_trans (ac0ModPFrege_p_simulates_ac0PKFrege p d hp) (ac0PKFrege_p_simulates_ac0Frege d)

/-- For every modulus `p ≥ 1` and depth `d ≥ 1`, `ac0ModPFregeSystem p d hp` `p`-simulates
general DAG resolution `dagResSystem`. -/
theorem ac0ModPFrege_p_simulates_dagRes (p d : Nat) (hp : 0 < p) (hd : 1 ≤ d) :
    PSimulates (ac0ModPFregeSystem p d hp) dagResSystem :=
  psimulates_trans (ac0ModPFrege_p_simulates_ac0PKFrege p d hp) (ac0PKFrege_p_simulates_dagRes_ge hd)

/-! ### Depth-`6` `AC⁰`-Frege Strict Dominance Over General DAG Resolution (`DAGRes ⊊_p AC⁰-Frege`) -/

private theorem gridTseitin_cnfSize_le (m : Nat) (hm : 2 ≤ m) :
    cnfSize (gridTseitinCNF m hm) ≤ 2304 * m ^ 4 := by
  have hp_len : ∀ (n : Nat) (vs : List (Fin n)) (target : Bool),
      (parityClausesAux vs target).length ≤ 2 ^ vs.length := by
    intro n vs target
    induction vs generalizing target with
    | nil => cases target <;> simp [parityClausesAux]
    | cons _ vs ih =>
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
      have h1 := ih (!target)
      have h2 := ih target
      omega
  have hp_mem : ∀ (n : Nat) (vs : List (Fin n)) (target : Bool) (c : Clause n),
      c ∈ parityClausesAux vs target → c.length ≤ vs.length := by
    intro n vs target c hc
    induction vs generalizing target c with
    | nil =>
      cases target
      · simp [parityClausesAux] at hc
      · simp [parityClausesAux] at hc; subst hc; simp
    | cons _ vs ih =>
      simp only [parityClausesAux, List.mem_append, List.mem_map, List.length_cons] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · exact Nat.succ_le_succ (ih (!target) c' hc')
      · exact Nat.succ_le_succ (ih target c' hc')
  have hlen : (gridTseitinCNF m hm).length ≤ 256 * m ^ 4 := by
    have hv256 : ∀ v : Fin (grid4Graph m hm).numV,
        (parityClausesAux (incEdges (grid4Graph m hm) v)
          (grid4OddCharge m hm v)).length ≤ 256 :=
      fun v => Nat.le_trans (hp_len _ _ _)
        (Nat.pow_le_pow_right Nat.two_pos (grid4_maxDeg_le_8 m hm v))
    dsimp only [gridTseitinCNF, tseitinCNF]
    have hflat : ∀ (vs : List (Fin (grid4Graph m hm).numV)),
        (vs.flatMap fun v => parityClausesAux (incEdges (grid4Graph m hm) v)
          (grid4OddCharge m hm v)).length ≤ vs.length * 256 := by
      intro vs
      induction vs with
      | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
      | cons v rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        exact Nat.le_trans (Nat.add_le_add (hv256 v) ih) (Nat.le_of_eq (Nat.add_comm _ _))
    have h1 := hflat (List.finRange (grid4Graph m hm).numV)
    rw [List.length_finRange] at h1
    have hV : (grid4Graph m hm).numV * 256 = 256 * m ^ 4 := by
      have hnumV : (grid4Graph m hm).numV = m ^ 4 := rfl
      rw [hnumV, Nat.mul_comm]
    exact Nat.le_trans h1 (Nat.le_of_eq hV)
  have hsz : cnfSize (gridTseitinCNF m hm) ≤ (gridTseitinCNF m hm).length * 9 := by
    apply cnfSize_le 9
    intro c hc
    dsimp only [gridTseitinCNF, tseitinCNF] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨v, _, hcv⟩ := hc
    have hw := Nat.le_trans (hp_mem _ _ _ c hcv) (grid4_maxDeg_le_8 m hm v)
    omega
  omega

private theorem gridTseitin_ac0PK_rhs_le (j : Nat) (hj : 2 ≤ j) :
    ∃ π : (ac0PKFregeSystem 6).Proof (gridTseitinCNF (j ^ 2) (sq_ge_two hj)),
      (ac0PKFregeSystem 6).size π + cnfSize (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) +
        (grid4Graph (j ^ 2) (sq_ge_two hj)).numE + 2 ≤ 2 ^ (41 * j ^ 3) := by
  obtain ⟨π, hπ⟩ := gridTseitin_ac0PKFrege_depth6_subexp j hj
  refine ⟨π, ?_⟩
  have hc := gridTseitin_cnfSize_le (j ^ 2) (sq_ge_two hj)
  have hj2_8 : (j ^ 2) ^ 4 = j ^ 8 := by ring
  rw [hj2_8] at hc
  have hnumE : (grid4Graph (j ^ 2) (sq_ge_two hj)).numE ≤ 4 * j ^ 8 := by
    dsimp only [grid4Graph, grid4NumE]
    have h1 : 4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * (j ^ 2 - 1)))) ≤
        4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * j ^ 2))) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))))
    have h2 : 4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * j ^ 2))) = 4 * j ^ 8 := by ring
    omega
  have hj3_8 : 8 ≤ j ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hj 3)
  have hpow8 : j ^ 8 ≤ 2 ^ (2 * j ^ 3) := by
    have hj_le : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
    have h1 : j ^ 8 ≤ (2 ^ j) ^ 8 := Nat.pow_le_pow_left hj_le 8
    rw [← Nat.pow_mul] at h1
    have h2 : j * 8 ≤ 2 * j ^ 3 := by
      have hj2 : 4 ≤ j ^ 2 := by rw [Nat.pow_two]; nlinarith
      have hj3 : j ^ 3 = j * j ^ 2 := by ring
      nlinarith
    exact Nat.le_trans h1 (Nat.pow_le_pow_right Nat.two_pos h2)
  have hrem : cnfSize (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) +
      (grid4Graph (j ^ 2) (sq_ge_two hj)).numE + 2 ≤ 2 ^ (40 * j ^ 3) := by
    have h2_pow : 1 ≤ 2 ^ (2 * j ^ 3) := Nat.one_le_pow _ _ (by omega)
    have h1 : 2304 * j ^ 8 + 4 * j ^ 8 + 2 ≤ 2310 * 2 ^ (2 * j ^ 3) := by omega
    have h2310 : 2310 ≤ 2 ^ 12 := by decide
    have h3 : 2310 * 2 ^ (2 * j ^ 3) ≤ 2 ^ 12 * 2 ^ (2 * j ^ 3) :=
      Nat.mul_le_mul_right _ h2310
    rw [← Nat.pow_add] at h3
    have h4 : 2 ^ (12 + 2 * j ^ 3) ≤ 2 ^ (40 * j ^ 3) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have hdbl : 2 ^ (40 * j ^ 3) + 2 ^ (40 * j ^ 3) = 2 ^ (40 * j ^ 3 + 1) := by
    rw [Nat.pow_succ]; omega
  have h41 : 2 ^ (40 * j ^ 3 + 1) ≤ 2 ^ (41 * j ^ 3) :=
    Nat.pow_le_pow_right Nat.two_pos (by omega)
  dsimp only [ac0PKFregeSystem]
  omega

/-- Depth-`6` `AC⁰`-Frege refutations can be viewed at any larger depth bound `d ≥ 6`. -/
def ac0FregeRefutation_weakenDepth {n d₁ d₂ : Nat} {cnf : CNF n} (hd : d₁ ≤ d₂)
    (π : AC0FregeRefutation cnf d₁) : AC0FregeRefutation cnf d₂ :=
  { steps := π.steps
    valid := π.valid
    nonempty := π.nonempty
    last_eq := π.last_eq
    depth_le := Nat.le_trans π.depth_le hd
    no_xor := π.no_xor }

/-- **DAG Resolution Does Not `p`-Simulate Depth-`d` `AC⁰`-Frege (`d ≥ 6`, `[propext, Quot.sound]`):**
Using the constructive `2 ^ (40 · j ^ 3)` depth-`6` `AC⁰`-Frege refutations of `gridTseitinCNF (j ^ 2) _`
and the `2 ^ (j ^ 4 / 4096)` DAG Resolution lower bound (`gridTseitin_dag_resolution_lower_bound`),
choosing `j = 4096 * (41 * k + c + 2)` yields `41 * k * j ^ 3 + c < j ^ 4 / 4096`. -/
theorem dagRes_cannot_p_simulate_ac0PKFrege (d : Nat) (hd : 6 ≤ d) :
    ¬ PSimulates dagResSystem (ac0PKFregeSystem d) := by
  rintro ⟨c, k, hsim⟩
  let j := 4096 * (41 * k + c + 2)
  have hj2 : 2 ≤ j := by dsimp only [j]; omega
  obtain ⟨π₆, hπ₆⟩ := gridTseitin_ac0PK_rhs_le j hj2
  let πd : (ac0PKFregeSystem d).Proof (gridTseitinCNF (j ^ 2) (sq_ge_two hj2)) :=
    ac0FregeRefutation_weakenDepth hd π₆
  have hsz_eq : (ac0PKFregeSystem d).size πd = (ac0PKFregeSystem 6).size π₆ := rfl
  obtain ⟨πr, hπr⟩ := hsim (n := (grid4Graph (j ^ 2) (sq_ge_two hj2)).numE)
    (cnf := gridTseitinCNF (j ^ 2) (sq_ge_two hj2)) πd
  have hlb := gridTseitin_dag_resolution_lower_bound (j ^ 2) (sq_ge_two hj2) πr
  have hm_sq : (j ^ 2) ^ 2 = j ^ 4 := by ring
  rw [hm_sq] at hlb
  have hpow_rhs :
      ((ac0PKFregeSystem d).size πd + cnfSize (gridTseitinCNF (j ^ 2) (sq_ge_two hj2)) +
        (grid4Graph (j ^ 2) (sq_ge_two hj2)).numE + 2) ^ k ≤ (2 ^ (41 * j ^ 3)) ^ k :=
    Nat.pow_le_pow_left (by rw [hsz_eq]; exact hπ₆) k
  rw [← Nat.pow_mul] at hpow_rhs
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hub : πr.size < 2 ^ (41 * j ^ 3 * k + c) := by
    have hmul : c * 2 ^ (41 * j ^ 3 * k) < 2 ^ c * 2 ^ (41 * j ^ 3 * k) :=
      Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos Nat.two_pos)
    rw [← Nat.pow_add, Nat.add_comm c (41 * j ^ 3 * k)] at hmul
    exact Nat.lt_of_le_of_lt (Nat.le_trans hπr (Nat.mul_le_mul_left c hpow_rhs)) hmul
  have hexp : 41 * j ^ 3 * k + c ≤ j ^ 4 / 4096 := by
    have hj3_pos : 1 ≤ j ^ 3 := Nat.pow_pos (by omega)
    have hj4_ge : (41 * j ^ 3 * k + c) * 4096 ≤ j ^ 4 := by
      have hj4 : j ^ 4 = j * j ^ 3 := by ring
      rw [hj4]
      have h1 : (41 * k + c + 2) * 4096 = j := by dsimp only [j]; omega
      have h2 : (41 * j ^ 3 * k + c) * 4096 ≤ (41 * k + c + 2) * 4096 * j ^ 3 := by nlinarith
      rw [h1] at h2
      exact h2
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr hj4_ge
  have hpow_cmp : 2 ^ (41 * j ^ 3 * k + c) ≤ 2 ^ (j ^ 4 / 4096) :=
    Nat.pow_le_pow_right Nat.two_pos hexp
  omega

/-- **Unconditional Separation `DAGRes ⊊_p AC⁰-Frege` (`100%` `[propext, Quot.sound]`):**
For every depth bound `d ≥ 6`, `ac0PKFregeSystem d` strictly `p`-dominates general DAG Resolution
`dagResSystem`. -/
theorem ac0PKFrege_strictly_p_dominates_dagRes (d : Nat) (hd : 6 ≤ d) :
    StrictPSimulates (ac0PKFregeSystem d) dagResSystem :=
  ⟨ac0PKFrege_p_simulates_dagRes_ge (by omega), dagRes_cannot_p_simulate_ac0PKFrege d hd⟩

/-! ### Strict Separation `AC⁰-Frege ⊊_p AC⁰[2]-Frege` via `ac0ModPFregeSystem 2` -/

private theorem benSassonTseitin_ac0ModP2_rhs_le (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ π : (ac0ModPFregeSystem 2 d Nat.zero_lt_two).Proof (benSassonTseitin n),
      (ac0ModPFregeSystem 2 d Nat.zero_lt_two).size π + cnfSize (benSassonTseitin n) +
        bsNumE n + 2 ≤ 2 ^ 35 * (n + 2) ^ 8 := by
  obtain ⟨π, hπ⟩ := benSassonTseitin_ac0ModP2_poly_refutation (n := n) (d := d) hn hd
  refine ⟨π, ?_⟩
  have hp_len : ∀ (m : Nat) (vs : List (Fin m)) (target : Bool),
      (parityClausesAux vs target).length ≤ 2 ^ vs.length := by
    intro m vs target
    induction vs generalizing target with
    | nil => cases target <;> simp [parityClausesAux]
    | cons _ vs ih =>
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
      have h1 := ih (!target)
      have h2 := ih target
      omega
  have hc : cnfSize (benSassonTseitin n) ≤ 64 * (n + 2) ^ 2 := by
    have hlen : (benSassonTseitin n).length ≤ 8 * bsNumV n := by
      have hv8 : ∀ v : Fin (benSassonGraph n).numV,
          (parityClausesAux (incEdges (benSassonGraph n) v)
            (benSassonCharge n v)).length ≤ 8 :=
        fun v => Nat.le_trans (hp_len _ _ _)
          (Nat.pow_le_pow_right Nat.two_pos (benSassonGraph_degree_le_three n v))
      dsimp only [benSassonTseitin, tseitinCNF]
      have hflat : ∀ (vs : List (Fin (benSassonGraph n).numV)),
          (vs.flatMap fun v => parityClausesAux (incEdges (benSassonGraph n) v)
            (benSassonCharge n v)).length ≤ vs.length * 8 := by
        intro vs
        induction vs with
        | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
        | cons v rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          exact Nat.le_trans (Nat.add_le_add (hv8 v) ih) (Nat.le_of_eq (Nat.add_comm _ _))
      have h1 := hflat (List.finRange (benSassonGraph n).numV)
      rw [List.length_finRange] at h1
      have hVeq : (benSassonGraph n).numV * 8 = 8 * bsNumV n := by
        have hnumV : (benSassonGraph n).numV = bsNumV n := rfl
        rw [hnumV, Nat.mul_comm]
      exact Nat.le_trans h1 (Nat.le_of_eq hVeq)
    have hsz : cnfSize (benSassonTseitin n) ≤ (benSassonTseitin n).length * 4 := by
      apply cnfSize_le 4
      intro c hc_mem
      have hw := benSassonTseitin_width_le n c hc_mem
      omega
    have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
      dsimp only [bsNumV]; rw [Nat.pow_two]; nlinarith
    have h1 : cnfSize (benSassonTseitin n) ≤ 32 * bsNumV n := by omega
    omega
  have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by dsimp only [bsNumV]; rw [Nat.pow_two]; nlinarith
  have hE : bsNumE n ≤ 3 * (n + 2) ^ 2 := by
    have hm1 : n - 1 ≤ n := Nat.sub_le n 1
    have hmul1 : (n + 1) * (n - 1) ≤ (n + 1) * n := Nat.mul_le_mul_left (n + 1) hm1
    dsimp only [bsNumE]; rw [Nat.pow_two]; nlinarith
  have hlin : 2 * bsNumE n + bsNumV n * 3 + bsNumV n + 2 + 12 ≤ 28 * (n + 2) ^ 2 := by
    have h1 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hpow4 : (2 * bsNumE n + bsNumV n * 3 + bsNumV n + 2 + 12) ^ 4 ≤ (28 * (n + 2) ^ 2) ^ 4 :=
    Nat.pow_le_pow_left hlin 4
  have heval : (28 * (n + 2) ^ 2) ^ 4 = 28 ^ 4 * (n + 2) ^ 8 := by ring
  rw [heval] at hpow4
  have h2_8 : (n + 2) ^ 2 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1_8 : 1 ≤ (n + 2) ^ 8 := Nat.pow_pos (by omega)
  have h6000 : 6000 * 2 ^ 3 * 28 ^ 4 + 25088 * 2 + 64 + 3 + 2 ≤ 2 ^ 35 := by decide
  have hsum : bsNumV n * 25088 + 6000 * 2 ^ 3 * (28 ^ 4 * (n + 2) ^ 8) +
      64 * (n + 2) ^ 2 + 3 * (n + 2) ^ 2 + 2 ≤
      (6000 * 2 ^ 3 * 28 ^ 4 + 25088 * 2 + 64 + 3 + 2) * (n + 2) ^ 8 := by nlinarith
  have hm := Nat.mul_le_mul_right ((n + 2) ^ 8) h6000
  dsimp only [ac0ModPFregeSystem]
  omega

/-- **Pure `AC⁰`-Frege Does Not `p`-Simulate `AC⁰[2]`-Frege (`[propext, Quot.sound]` + choice via PHP):**
For every `d` and `d₂ ≥ 1`, `ac0PKFregeSystem d` does not `p`-simulate `ac0ModPFregeSystem 2 d₂ _`. -/
theorem ac0PKFrege_cannot_p_simulate_ac0ModP2 (d d₂ : Nat) (hd₂ : 1 ≤ d₂) :
    ¬ PSimulates (ac0PKFregeSystem d) (ac0ModPFregeSystem 2 d₂ Nat.zero_lt_two) := by
  rintro ⟨c, k, hsim⟩
  let E0 := 5 ^ (d + 4)
  let E := 5 ^ (d + 5)
  have hEpos : 1 ≤ E := Nat.pow_pos (by decide)
  let C := c * (2 ^ (35 * k) + 1) + 1
  let K := 8 * E * k
  have h8sq : ∀ t : Nat, 10 ≤ t → 8 * t ^ 2 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k' hk' ih =>
      have hk1 : (k' + 1) ^ 2 ≤ 2 * k' ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; nlinarith
      have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
      omega
  have hbeat_ex : ∃ m : Nat, 200 * E0 ^ 2 ≤ m ∧ 10 ≤ m ∧ C * (m + 2) ^ K < 2 ^ m := by
    let t := max (200 * E0 ^ 2) (max 10 (max C (K + 1))) + 1
    let m := t * (K + 1)
    have ht10 : 10 ≤ t := by dsimp only [t]; omega
    have htK : K + 1 ≤ t := by dsimp only [t]; omega
    have hm_sq : m + 2 ≤ 2 ^ t := by
      have hm1 : m ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left t htK
      have ht2 : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
      exact Nat.le_trans (by omega : m + 2 ≤ 8 * t ^ 2) (h8sq t ht10)
    have hC_lt : C < 2 ^ t := by
      have ht2 : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left t (by omega)
      have hCt : C < t := by dsimp only [t]; omega
      exact Nat.lt_of_lt_of_le (by omega : C < 8 * t ^ 2) (h8sq t ht10)
    have hmul : C * (m + 2) ^ K < 2 ^ t * (2 ^ t) ^ K :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega)))
        (Nat.mul_le_mul_left (2 ^ t) (Nat.pow_le_pow_left hm_sq K))
    have hpow_m : 2 ^ t * (2 ^ t) ^ K = 2 ^ m := by
      dsimp only [m]; rw [← Nat.pow_mul, ← Nat.pow_add]; ring_nf
    have htm : t ≤ m := by
      have h1 : t * 1 ≤ t * (K + 1) := Nat.mul_le_mul_left t (Nat.le_add_left 1 K)
      dsimp only [m]
      omega
    exact ⟨m, by dsimp only [t] at *; omega, by dsimp only [t] at *; omega, hpow_m ▸ hmul⟩
  obtain ⟨m, hmM, _, hbeat⟩ := hbeat_ex
  let n := m ^ E
  have hn_ge : (200 * E0 ^ 2) ^ E ≤ n := Nat.pow_le_pow_left hmM E
  have hn1 : 1 ≤ n := Nat.pow_pos (by omega)
  have hm_root : m ≤ PNP.AC0FregePHPLowerBound.natRoot E n :=
    PNP.AC0FregePHPLowerBound.natRoot_ge_of_pow_le hEpos (Nat.le_refl n)
  obtain ⟨pi2, hpi2⟩ := benSassonTseitin_ac0ModP2_rhs_le n d₂ hn1 hd₂
  obtain ⟨π, hπ⟩ := hsim (n := bsNumE n) (cnf := benSassonTseitin n) pi2
  have hlb := (ac0Frege_tseitin_exponential_lower_bound d n hn_ge π).2
  have hpow_rhs :
      ((ac0ModPFregeSystem 2 d₂ Nat.zero_lt_two).size pi2 + cnfSize (benSassonTseitin n) +
        bsNumE n + 2) ^ k ≤ (2 ^ 35 * (n + 2) ^ 8) ^ k :=
    Nat.pow_le_pow_left hpi2 k
  have hn2_le : n + 2 ≤ (m + 2) ^ E := by
    have hpos : ∀ a b t : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ t → a ^ t + b ^ t ≤ (a + b) ^ t := by
      intro a b t ha hb ht
      induction t with
      | zero => omega
      | succ e ih =>
          by_cases he : e = 0
          · subst he; simp
          · have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
            have hdist : (a + b) ^ e * (a + b) = (a + b) ^ e * a + (a + b) ^ e * b := by ring
            have hmul1 : a ^ e * a ≤ (a + b) ^ e * a :=
              Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega) e)
            have hmul2 : b ^ e * b ≤ (a + b) ^ e * b :=
              Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega) e)
            omega
    have hbi2 := hpos m 2 E (by omega) (by decide) hEpos
    have h2e : 2 ≤ 2 ^ E :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hEpos)
    dsimp only [n]; omega
  have hpoly : c * (2 ^ 35 * (n + 2) ^ 8) ^ k ≤ C * (m + 2) ^ K := by
    have h1 : (2 ^ 35 * (n + 2) ^ 8) ^ k = (2 ^ 35) ^ k * ((n + 2) ^ 8) ^ k := Nat.mul_pow _ _ k
    have h2 : (2 ^ 35) ^ k = 2 ^ (35 * k) := (Nat.pow_mul 2 35 k).symm
    have h3 : ((n + 2) ^ 8) ^ k ≤ (((m + 2) ^ E) ^ 8) ^ k :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hn2_le 8) k
    have h4 : (((m + 2) ^ E) ^ 8) ^ k = (m + 2) ^ K := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; dsimp only [K]; ring_nf
    have hc_le : c * 2 ^ (35 * k) ≤ C := by
      dsimp only [C]
      have h1' : 2 ^ (35 * k) ≤ 2 ^ (35 * k) + 1 := Nat.le_succ _
      have h2' := Nat.mul_le_mul_left c h1'
      omega
    calc c * (2 ^ 35 * (n + 2) ^ 8) ^ k
        = c * (2 ^ (35 * k) * ((n + 2) ^ 8) ^ k) := by rw [h1, h2]
      _ ≤ (c * 2 ^ (35 * k)) * (m + 2) ^ K := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (h4 ▸ h3)
      _ ≤ C * (m + 2) ^ K := Nat.mul_le_mul_right _ hc_le
  have hup : 2 ^ PNP.AC0FregePHPLowerBound.natRoot E n ≤ C * (m + 2) ^ K :=
    Nat.le_trans hlb (Nat.le_trans hπ (Nat.le_trans (Nat.mul_le_mul_left c hpow_rhs) hpoly))
  have hlow : 2 ^ m ≤ 2 ^ PNP.AC0FregePHPLowerBound.natRoot E n :=
    Nat.pow_le_pow_right Nat.two_pos hm_root
  omega

/-- Formula-based `AC⁰`-Frege does not `p`-simulate `ac0ModPFregeSystem 2 d₂ _`. -/
theorem ac0Frege_cannot_p_simulate_ac0ModP2 (d d₂ : Nat) (hd₂ : 1 ≤ d₂) :
    ¬ PSimulates (ac0FregeSystem d) (ac0ModPFregeSystem 2 d₂ Nat.zero_lt_two) :=
  fun h => ac0PKFrege_cannot_p_simulate_ac0ModP2 d d₂ hd₂
    (psimulates_trans (ac0PKFrege_p_simulates_ac0Frege d) h)

/-- General DAG Resolution does not `p`-simulate `ac0ModPFregeSystem 2 d₂ _`. -/
theorem dagRes_cannot_p_simulate_ac0ModP2 (d₂ : Nat) (hd₂ : 1 ≤ d₂) :
    ¬ PSimulates dagResSystem (ac0ModPFregeSystem 2 d₂ Nat.zero_lt_two) :=
  fun h => ac0PKFrege_cannot_p_simulate_ac0ModP2 1 d₂ hd₂
    (psimulates_trans (ac0PKFrege_p_simulates_dagRes_ge (by decide)) h)

/-- **Unconditional Separation `AC⁰-Frege ⊊_p AC⁰[2]-Frege` (General `AC⁰[p]` Formalism):**
For every `d ≥ 1`, `ac0ModPFregeSystem 2 d _` strictly `p`-dominates `ac0PKFregeSystem d`,
`ac0FregeSystem d`, and `dagResSystem`. -/
theorem ac0ModP2_strictly_p_dominates_ac0PKFrege (d : Nat) (hd : 1 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d) :=
  ⟨ac0ModPFrege_p_simulates_ac0PKFrege 2 d Nat.zero_lt_two,
   ac0PKFrege_cannot_p_simulate_ac0ModP2 d d hd⟩

/-- For every `d ≥ 1`, `ac0ModPFregeSystem 2 d _` strictly `p`-dominates `ac0FregeSystem d`. -/
theorem ac0ModP2_strictly_p_dominates_ac0Frege (d : Nat) (hd : 1 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0FregeSystem d) :=
  ⟨ac0ModPFrege_p_simulates_ac0Frege 2 d Nat.zero_lt_two,
   ac0Frege_cannot_p_simulate_ac0ModP2 d d hd⟩

/-- For every `d ≥ 1`, `ac0ModPFregeSystem 2 d _` strictly `p`-dominates `dagResSystem`. -/
theorem ac0ModP2_strictly_p_dominates_dagRes (d : Nat) (hd : 1 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) dagResSystem :=
  ⟨ac0ModPFrege_p_simulates_dagRes 2 d Nat.zero_lt_two hd,
   dagRes_cannot_p_simulate_ac0ModP2 d hd⟩

/-- Full propositional Frege (`pkFregeSystem`) `p`-simulates formula-based `ac0FregeSystem d`. -/
theorem pkFrege_p_simulates_ac0Frege (d : Nat) :
    PSimulates pkFregeSystem (ac0FregeSystem d) :=
  psimulates_trans (frege_p_simulates_ac0_frege d) (ac0PKFrege_p_simulates_ac0Frege d)

/-- Full propositional Frege (`pkFregeSystem`) strictly `p`-dominates `ac0PKFregeSystem d`. -/
theorem pkFrege_strictly_p_dominates_ac0PKFrege (d : Nat) :
    StrictPSimulates pkFregeSystem (ac0PKFregeSystem d) :=
  frege_strictly_stronger_than_ac0_frege d

/-! ### Master Constant-Depth Propositional Hierarchy Theorem -/

/-- **Master Constant-Depth Propositional Hierarchy Theorem:**
Unites the complete chain of unconditional separations, simulations, modular arithmetic bridges, and
prime-modular incomparability results:
1. **`DAGRes ⊊_p AC⁰-Frege`:** For every `d ≥ 6`, `ac0PKFregeSystem d` strictly `p`-dominates
   `dagResSystem` (constructive depth-`6` `2 ^ (40 · m^{3/2})` `gridTseitin` refutations vs.
   `2 ^ (m ^ 2 / 4096)` DAG Resolution lower bound).
2. **`AC⁰-Frege ⊊_p AC⁰[2]-Frege`:** Both `ac0ModPFregeSystem 2 d _` (`∀ d ≥ 1`) and
   `ac02FregeSystem d` (`∀ d ≥ 6`) strictly `p`-dominate `ac0PKFregeSystem d` / `ac0FregeSystem d`,
   witnessed by polynomial `AC⁰[2]`-Frege parity refutations vs. `2 ^ n^{Ω(1)}` `AC⁰`-Frege lower
   bounds on `benSassonTseitin n`.
3. **`AC⁰-Frege ⊊_p Frege` & `DAGRes ≤_p Frege`:** `pkFregeSystem` strictly `p`-dominates
   `ac0PKFregeSystem d` (`∀ d`) and `p`-simulates `ac0FregeSystem d` and `dagResSystem`.
4. **`AC⁰-Frege ≤_p AC⁰[p]-Frege`, Soundness, & `V⁰[p] → AC⁰[p]` Translation:** For every
   `p ≥ 1`, `ac0ModPFregeSystem p d hp` is sound, `p`-simulates `ac0PKFregeSystem d`,
   `ac0FregeSystem d`, and `dagResSystem` (`1 ≤ d`), and receives polynomial-size Paris–Wilkie
   translations of `V⁰[p]` proofs.
5. **Distinct-Prime `AC⁰[p]` vs. `AC⁰[q]` Incomparability & `V⁰ ⊊ V⁰[p]` Reflection:** For every
   pair of distinct primes `p ≠ q`, `MOD_q` separates `AC⁰[q]`-Frege / `V⁰[q]` from polynomial-size
   constant-depth `AC⁰[p]` circuits and `V⁰[p]` comprehension, and conversely. -/
theorem master_constant_depth_propositional_hierarchy :
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
    (∀ d : Nat, 1 ≤ d → StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, 1 ≤ d → StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0FregeSystem d)) ∧
    (∀ d : Nat, 1 ≤ d → StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) dagResSystem) ∧
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac02FregeSystem d) (ac0FregeSystem d)) ∧
    (∀ d : Nat, StrictPSimulates pkFregeSystem (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (ac0FregeSystem d) ∧ PSimulates pkFregeSystem dagResSystem) ∧
    (∀ (p d : Nat) (hp : 0 < p),
      (∀ {n : Nat} {cnf : CNF n}, AC0ModPFregeRefutation p hp cnf d → cnf.Unsatisfiable) ∧
      PSimulates (ac0ModPFregeSystem p d hp) (ac0PKFregeSystem d) ∧
      PSimulates (ac0ModPFregeSystem p d hp) (ac0FregeSystem d)) ∧
    (∀ (p : Nat) (hp : 0 < p) (φ : SigmaB0ModPForm p),
      Nonempty (V0ModPProof p [] [φ]) →
      ∃ d c k : Nat, ∀ n : Nat,
        ∃ D : AC0ModPFregeDerivation p hp ([] : CNF n) d
            { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] },
          D.symbolSize ≤ c * (p + n + 2) ^ k) ∧
    (∀ (p q : Nat) [Fact p.Prime] (hq : q.Prime), p ≠ q →
      (∀ n x, (modQGateFormula q n hq.pos).eval x = modQFin q n x) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
      (∀ m d : Nat, 1 ≤ d →
        Nonempty (AC0ModPFregeRefutation (p := q) hq.pos
          (modPTseitinCNF hq.pos (cyclicModPHypergraph q m hq.pos)
            (cyclicModPCharge q m hq.pos)) d)) ∧
      (∀ n x, (modQGateFormula p n (Fact.out : p.Prime).pos).eval x = modQFin p n x) ∧
      (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit q n),
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
        ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin p n x) ∧
      IsEmpty (V0ModPSigmaB1Proof q [] []
        [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) ∧
      (∀ m d : Nat, 1 ≤ d →
        Nonempty (AC0ModPFregeRefutation (p := p) (Fact.out : p.Prime).pos
          (modPTseitinCNF (Fact.out : p.Prime).pos
            (cyclicModPHypergraph p m (Fact.out : p.Prime).pos)
            (cyclicModPCharge p m (Fact.out : p.Prime).pos)) d))) :=
  ⟨ac0PKFrege_strictly_p_dominates_dagRes,
   ac0ModP2_strictly_p_dominates_ac0PKFrege,
   ac0ModP2_strictly_p_dominates_ac0Frege,
   ac0ModP2_strictly_p_dominates_dagRes,
   ac02Frege_strictly_p_dominates_ac0Frege.1,
   pkFrege_strictly_p_dominates_ac0PKFrege,
   fun d => ⟨pkFrege_p_simulates_ac0Frege d, frege_p_simulates_dagRes⟩,
   fun p d hp => ⟨fun π => ac0ModPFrege_refutation_sound π,
     ac0ModPFrege_p_simulates_ac0PKFrege p d hp,
     ac0ModPFrege_p_simulates_ac0Frege p d hp⟩,
   fun p hp φ ⟨π⟩ => ⟨v0DepthBound π, 1, v0EnvMult π * v0SizeExp π, fun n =>
     ⟨(v0ModP_translates_to_ac0ModPFrege hp π n).1,
      by rw [Nat.one_mul]; exact (v0ModP_translates_to_ac0ModPFrege hp π n).2⟩⟩,
   fun p q _ hq hne => modP_modQ_pairwise_incomparability p q hq hne⟩

end PNP.ModularFregeHierarchy
