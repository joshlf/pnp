/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GeneralFregeSystemsAndBasesCore
import PNP.SpiraFormulaBalancing
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BussFregePHPPolyProof
import PNP.BasisFormulaBalancing

/-!
# Reckhow's Basis Independence Theorem and Fixed-Basis Rule-Set Simulation

This module proves Reckhow's (1976) Basis Independence Theorem and fixed-basis rule-set
simulation over the parameterized propositional Frege framework `FregeSystem B R` from
`PNP.GeneralFregeSystemsAndBasesCore`:

1. **Section 1 (Fixed-Basis Rule-Set Simulation):** Over any fixed functionally complete basis
   `B`, any two sound complete rule sets `R₁, R₂` mutually p-simulate each other via
   `translateDAGFrege` and `translateTreeToDAG` in `O(L)` lines, `O(L · S)` (`≤ O(S²)`)
   unconditional DAG symbol size, and `O(S)` symbol size on tree-like and bounded-fanout
   proofs (`fixedBasis_ruleSet_p_simulates`, `fixedBasis_ruleSet_p_equiv`).
2. **Section 2 (Exponential Blowup of Naive Homomorphic Translation):** Proves that every
   De Morgan `{¬, ∧, ∨}` formula computing `⊕` must contain at least `2` syntactic occurrences
   of each input variable, causing naive homomorphic translation of linear-size iterated XOR
   chains to incur `≥ 2 ^ n` exponential size blowup (`naive_homomorphic_translation_exp_blowup`).
3. **Section 3 (Dyadic Heavy-Path `BasisForm B → BForm` Balancing):** Compiles arbitrary
   `B`-formulas into `O(log |φ|)`-depth binary `BForm` formulas of polynomial size, proves
   polynomial-size `DAGFregeProof` commutation at every `k`-ary connective, compiles closed
   `(B₁, R₁)` DAG proofs into `BForm`, and compresses depth to `O(log S)` via
   `FregeTreeAndLogDepth.logDepthFrege_p_simulates_frege`.
4. **Section 4 (Reckhow's Basis Independence Theorem & `CNFProofSystem` P-Equivalence):**
   Homomorphically compiles `O(log S)`-depth `BForm` proofs into any `(B₂, R₂)` in polynomial
   symbol size, proving `reckhow_all_complete_frege_systems_p_equiv` and `pEquiv` across all
   `fregeCNFSystem` instances including `deMorganBasis`, `implicationNegBasis`, `nandBasis`,
   and `xorAndOneBasis`.
-/

set_option autoImplicit false

namespace PNP.ReckhowBasisIndependence

open PNP.GeneralFregeRobustness
open PNP.GeneralFregeRobustness.DAGFregeDeriv
open PNP.BasisFormulaBalancing

/-! ## Section 1: Fixed-Basis Rule-Set Simulation (`O(L)` Lines, `O(S)` Bounded Fanout, `O(L·S)` DAG) -/

private theorem foldl_max_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) : f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have mono : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun acc y => max acc (f y)) a := fun ys => by
    induction ys with
    | nil => intro a; exact Nat.le_refl a
    | cons z zs ihz => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (mono ys _)
      · exact ih _ hmem

private theorem nat_le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hm; exact Nat.le_add_right _ _
      exact Nat.le_trans (nat_le_sum_of_mem hm) (Nat.le_add_left _ _)

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]; omega

private theorem finNonemptyPi : ∀ (n : Nat) (P : Fin n → Sort*), (∀ i, Nonempty (P i)) → Nonempty (∀ i, P i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i⟩
  | n + 1, P, h =>
      let ⟨x0⟩ := h 0; let ⟨rest⟩ := finNonemptyPi n (fun j => P j.succ) (fun j => h j.succ); ⟨Fin.cases x0 rest⟩

private theorem prop_ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem prop_ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

/-- Step weight of a single line in a `DAGFregeLine B` prefix (its conclusion plus premise sizes). -/
def lineStepWeight {B : ConnectiveSig} (lines : List (DAGFregeLine B)) (l : DAGFregeLine B) : Nat :=
  l.formula.formSize +
    match l.just with
    | .hyp _ => 0
    | .rule _ _ ps => (ps.map fun p => (lines[p]?.map fun q => q.formula.formSize).getD 0).sum

/-- Total step weight across a list of `DAGFregeLine B` lines. -/
def linesStepWeight {B : ConnectiveSig} (lines : List (DAGFregeLine B)) : Nat :=
  (List.range lines.length).foldl (fun acc i =>
    acc + match lines[i]? with | some l => lineStepWeight lines l | none => 0) 0

private theorem lineStepWeight_append_old {B : ConnectiveSig}
    (ls : List (DAGFregeLine B)) (extra l : DAGFregeLine B)
    (hlt : ∀ p ∈ (match l.just with | .hyp _ => [] | .rule _ _ ps => ps), p < ls.length) :
    lineStepWeight (ls ++ [extra]) l = lineStepWeight ls l := by
  dsimp only [lineStepWeight]; cases hjust : l.just with
  | hyp _ => rfl
  | rule _ _ ps =>
      simp only [hjust] at hlt ⊢; congr 1; congr 1
      exact List.map_congr_left fun p hp => by rw [List.getElem?_append_left (hlt p hp)]

private theorem valid_rule_refs_lt {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (st : DAGState B R Γ) {i : Nat} (hi : i < st.lines.length)
    {l : DAGFregeLine B} (hl : st.lines[i]? = some l) :
    ∀ p ∈ (match l.just with | .hyp _ => [] | .rule _ _ ps => ps), p < st.lines.length := by
  have hv := st.valid i hi; dsimp only [DAGFregeLine.validAt] at hv; rw [hl] at hv; dsimp only at hv
  cases hjust : l.just with
  | hyp _ => simp
  | rule rIdx _ _ =>
      rw [hjust] at hv; dsimp only at hv; cases hr : R[rIdx]? with
      | none => rw [hr] at hv; simp at hv
      | some r =>
          rw [hr] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          exact fun p hp => Nat.lt_trans (hv.1.2 p hp) hi

private theorem foldl_range_stepWeight_append {B : ConnectiveSig}
    {R : List (FregeRule B)} {Γ : List (BasisForm B)} (st : DAGState B R Γ) (extra : DAGFregeLine B) :
    let ls := st.lines ++ [extra]
    ∀ k ≤ st.lines.length,
      (List.range k).foldl
        (fun acc i => acc + match ls[i]? with | some l => lineStepWeight ls l | none => 0) 0 =
      (List.range k).foldl
        (fun acc i => acc + match st.lines[i]? with | some l => lineStepWeight st.lines l | none => 0) 0
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := foldl_range_stepWeight_append st extra k (Nat.le_of_succ_le hk)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      congr 1; rw [List.getElem?_append_left hk]
      cases hget : st.lines[k]? with
      | none => rfl
      | some l => exact lineStepWeight_append_old _ _ l (valid_rule_refs_lt st hk hget)

private theorem linesStepWeight_pushLine {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (st : DAGState B R Γ) (line : DAGFregeLine B)
    (hnew : DAGFregeLine.validAt R Γ (st.lines ++ [line]) st.lines.length = true) :
    linesStepWeight (st.pushLine line hnew).lines =
      linesStepWeight st.lines + lineStepWeight (st.lines ++ [line]) line := by
  dsimp only [linesStepWeight, DAGState.pushLine]
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, foldl_range_stepWeight_append st line st.lines.length (Nat.le_refl _)]
  simp

private theorem rel_zip_formSize_sum {B : ConnectiveSig} {lines : List (DAGFregeLine B)} :
    ∀ {ps : List Nat} {ψs : List (BasisForm B)},
      List.Forall₂ (fun p ψ => p < lines.length ∧ (lines[p]?).map (fun l => l.formula) = some ψ) ps ψs →
      (ps.map fun p => (lines[p]?.map fun q => q.formula.formSize).getD 0).sum = (ψs.map BasisForm.formSize).sum
  | [], [], .nil => rfl
  | p :: ps, ψ :: ψs, .cons ⟨_, hpeq⟩ hrest => by
      have ih := rel_zip_formSize_sum hrest; cases hget : lines[p]? with
      | none => rw [hget] at hpeq; cases hpeq
      | some ln =>
          rw [hget] at hpeq; simp only [Option.map_some, Option.some.injEq] at hpeq; simp [hget, hpeq, ih]

private theorem forall₂_left_prop {α β : Type} {P : α → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun a _ => P a) xs ys) : ∀ a ∈ xs, P a := by
  induction h with
  | nil => intro _ ha; cases ha
  | cons ha _ ih => intro x hx; rcases List.mem_cons.mp hx with rfl | hr; exact ha; exact ih x hr

private theorem chainDAGChildren_stepWeight {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ (n : Nat) (φs : Fin n → BasisForm B) (bounds : Fin n → Nat)
      (step : (i : Fin n) → (s : DAGState B R Γ) → TreeToDAGRes s (φs i)),
      (∀ i s, linesStepWeight (step i s).state.lines ≤ linesStepWeight s.lines + bounds i) →
      ∀ (init : DAGState B R Γ),
      linesStepWeight (chainDAGChildren n φs step init).state.lines ≤ linesStepWeight init.lines + finSum n bounds
  | 0, _, _, _, _, init => by simp [chainDAGChildren, finSum]
  | n + 1, φs, bounds, step, hstep, init => by
      have ih := chainDAGChildren_stepWeight n (fun j => φs j.succ) (fun j => bounds j.succ)
        (fun j s => step j.succ s) (fun j s => hstep j.succ s) (step 0 init).state
      have h0 := hstep 0 init; dsimp only [chainDAGChildren, finSum]; omega

private theorem sum_map_subst_formSize {B : ConnectiveSig} (σ : Nat → BasisForm B) :
    ∀ xs : List (BasisForm B),
      ((xs.map (BasisForm.subst σ)).map BasisForm.formSize).sum = finSum xs.length (fun i => (xs[i].subst σ).formSize)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, finSum]; rw [sum_map_subst_formSize σ xs]; rfl

private theorem getElem_append_singleton_at {α : Type} (xs : List α) (v : α) (k : Nat)
    (hk : xs.length = k) (hb : k < (xs ++ [v]).length) : GetElem.getElem (xs ++ [v]) k hb = v := by subst hk; simp

private theorem finSum_sub_add_cancel :
    ∀ (m : Nat) (a b : Fin m → Nat), (∀ i, b i ≤ a i) → finSum m (fun i => a i - b i) + finSum m b = finSum m a
  | 0, _, _, _ => rfl
  | m + 1, a, b, hab => by
      have hrest := finSum_sub_add_cancel m (fun j => a j.succ) (fun j => b j.succ) (fun j => hab j.succ)
      have h0 := hab 0; simp only [finSum]; omega

private theorem finSum_two_mul : ∀ (m : Nat) (a : Fin m → Nat), finSum m (fun i => 2 * a i) = 2 * finSum m a
  | 0, _ => rfl
  | m + 1, a => by simp only [finSum, finSum_two_mul m (fun j => a j.succ)]; omega

/-- Recursive step-weight bound for `treeToDAGAux`. -/
theorem treeToDAGAux_stepWeight {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) (init : DAGState B R Γ),
      linesStepWeight (treeToDAGAux d init).state.lines ≤
        linesStepWeight init.lines + 2 * d.treeSymbolSize - φ.formSize
  | φ, .hyp hmem, init => by
      dsimp only [treeToDAGAux]
      rw [linesStepWeight_pushLine]
      simp only [lineStepWeight, TreeFregeDeriv.treeSymbolSize]
      have hpos := φ.formSize_pos
      omega
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, init => by
      dsimp only [treeToDAGAux]
      rw [linesStepWeight_pushLine]
      have hch := chainDAGChildren_stepWeight r.prems.length
        (fun i => r.prems[i].subst σ)
        (fun i => 2 * (children i).treeSymbolSize - (r.prems[i].subst σ).formSize)
        (fun i s => treeToDAGAux (children i) s)
        (fun i s => by
          have h := treeToDAGAux_stepWeight (children i) s
          have hpos := TreeFregeDeriv.concl_formSize_le_treeSymbolSize (children i)
          omega)
        init
      set chRes := chainDAGChildren r.prems.length _ _ init
      have hofFn : List.ofFn (fun i : Fin r.prems.length => r.prems[i].subst σ) =
          r.prems.map (BasisForm.subst σ) := by
        apply List.ext_getElem (by simp); intro k hk1 hk2; simp
      have hrel : List.Forall₂ (fun p ψ =>
          p < chRes.state.lines.length ∧
          (chRes.state.lines[p]?).map (fun l => l.formula) = some ψ)
          chRes.outIdxs (r.prems.map (BasisForm.subst σ)) := by
        simpa only [hofFn] using chRes.rel
      have hsumEq := rel_zip_formSize_sum hrel
      let line' : DAGFregeLine B :=
        { formula := r.concl.subst σ, just := .rule (findIndexMem r R hr).val σ chRes.outIdxs }
      have hlsw : lineStepWeight (chRes.state.lines ++ [line']) line' =
          (r.concl.subst σ).formSize +
            ((r.prems.map (BasisForm.subst σ)).map BasisForm.formSize).sum := by
        dsimp only [lineStepWeight, line']
        congr 1; rw [← hsumEq]; congr 1
        apply List.map_congr_left
        intro p hp
        have hlt : p < chRes.state.lines.length :=
          forall₂_left_prop (P := fun p => p < chRes.state.lines.length)
            (hrel.imp fun _ _ h => h.1) p hp
        rw [List.getElem?_append_left hlt]
      dsimp only [line'] at hlsw
      rw [hlsw]
      have hpremsSum : ((r.prems.map (BasisForm.subst σ)).map BasisForm.formSize).sum =
          finSum r.prems.length (fun i => (r.prems[i].subst σ).formSize) :=
        sum_map_subst_formSize σ r.prems
      rw [hpremsSum]
      have hle : ∀ i, (r.prems[i].subst σ).formSize ≤ 2 * (children i).treeSymbolSize := fun i => by
        have := TreeFregeDeriv.concl_formSize_le_treeSymbolSize (children i); omega
      have hcombine : finSum r.prems.length
            (fun i => 2 * (children i).treeSymbolSize - (r.prems[i].subst σ).formSize) +
          finSum r.prems.length (fun i => (r.prems[i].subst σ).formSize) =
          2 * finSum r.prems.length (fun i => (children i).treeSymbolSize) := by
        rw [finSum_sub_add_cancel r.prems.length _ _ hle, finSum_two_mul]
      simp only [TreeFregeDeriv.treeSymbolSize]
      have hposc := (r.concl.subst σ).formSize_pos
      omega

/-- `treeToDAG` total step weight is unconditionally at most `2 * d.treeSymbolSize`. -/
theorem treeToDAG_stepWeight_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) :
    linesStepWeight (treeToDAG d).lines ≤ 2 * d.treeSymbolSize := by
  have h := treeToDAGAux_stepWeight d (DAGState.empty B R Γ)
  have hempty : linesStepWeight (DAGState.empty B R Γ).lines = 0 := rfl
  dsimp only [treeToDAG]
  omega

private theorem forall₂_map_left_zip {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (st : DAGState B R Γ) {ps : List Nat} {prems : List (BasisForm B)}
    {σ : Nat → BasisForm B} (hlen : ps.length = prems.length)
    (hspec : ∀ (m : Nat) (hm : m < ps.length),
      let p := ps[m]'hm
      p < st.lines.length ∧
        (st.lines[p]?).map (fun l => l.formula) = some ((prems[m]'(hlen ▸ hm)).subst σ)) :
    (∀ p ∈ ps, p < st.lines.length) ∧
    ((List.zip ps prems).all fun (p, prem) =>
      match st.lines[p]? with
      | some pf => decide (pf.formula = prem.subst σ)
      | none => false) = true := by
  refine ⟨fun p hp => by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
    exact (hspec m hm).1, ?_⟩
  rw [List.all_eq_true]
  intro ⟨p, prem⟩ hzip
  obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hzip
  have hm_ps : m < ps.length := by
    have := hm; rw [List.length_zip, hlen] at this; omega
  have hm_pr : m < prems.length := hlen ▸ hm_ps
  rw [List.getElem_zip] at hmeq
  have hp_eq : ps[m]'hm_ps = p := congrArg Prod.fst hmeq
  have hpr_eq : prems[m]'hm_pr = prem := congrArg Prod.snd hmeq
  have hs := hspec m hm_ps
  dsimp only at hs ⊢
  rw [hp_eq, hpr_eq] at hs
  cases hget : st.lines[p]? with
  | none => rw [hget] at hs; simp at hs
  | some pf =>
      rw [hget] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      simp [hs.2]

private structure GraftAcc {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (init : DAGState B R Γ) (dLines : List (DAGFregeLine B)) (k : Nat) where
  state : DAGState B R Γ
  posMap : List Nat
  pos_len : posMap.length = k
  pos_spec : ∀ (q : Nat) (hq : q < k),
    let p := posMap[q]'(pos_len ▸ hq)
    p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) = (dLines[q]?).map (fun l => l.formula)
  len_ge : init.lines.length ≤ state.lines.length
  sym_ge : linesSymbolSize init.lines ≤ linesSymbolSize state.lines
  len_le : state.lines.length ≤ init.lines.length + k
  sym_le : linesSymbolSize state.lines ≤ linesSymbolSize init.lines + linesSymbolSize (dLines.take k)
  ext : ∀ i < init.lines.length, state.lines[i]? = init.lines[i]?

private def graftStep {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ₀ : List (BasisForm B)}
    {φ : BasisForm B} {init : DAGState B R Γ} (d : DAGFregeDeriv B R Γ₀ φ)
    (pos : (j : Nat) → (hj : j < Γ₀.length) →
      { p : Nat // p < init.lines.length ∧ (init.lines[p]?).map (fun l => l.formula) = some (Γ₀[j]'hj) })
    {k : Nat} (hk : k < d.lines.length) (acc : GraftAcc init d.lines k) :
    GraftAcc init d.lines (k + 1) :=
  let line := d.lines[k]'hk; have hv := d.valid k hk
  match hjust : line.just with
  | .hyp j =>
      have hj_and : ∃ h : j < Γ₀.length, line.formula = Γ₀[j] := by
        dsimp only [DAGFregeLine.validAt] at hv; rw [List.getElem?_eq_getElem hk] at hv
        dsimp only at hv; rw [hjust] at hv; dsimp only at hv
        cases hgj : Γ₀[j]? with
        | none => rw [hgj] at hv; simp at hv
        | some g =>
            have hj : j < Γ₀.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hgj; cases hgj
            rw [hgj] at hv; rw [List.getElem?_eq_getElem hj] at hgj
            exact ⟨hj, (of_decide_eq_true hv).trans (Option.some.inj hgj).symm⟩
      let pj := pos j hj_and.1
      have htake : linesSymbolSize (d.lines.take k) ≤ linesSymbolSize (d.lines.take (k + 1)) := by
        dsimp only [linesSymbolSize]
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      { state := acc.state, posMap := acc.posMap ++ [pj.val], pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
          · rw [List.getElem_append_left (by rw [acc.pos_len]; exact hq')]; exact acc.pos_spec q hq'
          · rw [getElem_append_singleton_at acc.posMap pj.val q acc.pos_len]
            exact ⟨Nat.lt_of_lt_of_le pj.property.1 acc.len_ge, by
              rw [acc.ext _ pj.property.1, pj.property.2, List.getElem?_eq_getElem hk]; simp [line, hj_and.2]⟩
        len_ge := acc.len_ge, sym_ge := acc.sym_ge, len_le := Nat.le_trans acc.len_le (Nat.le_succ _)
        sym_le := Nat.le_trans acc.sym_le (Nat.add_le_add_left htake _), ext := acc.ext }
  | .rule rIdx σ ps =>
      let ps' := ps.map (fun q => acc.posMap[q]?.getD 0)
      let newLine : DAGFregeLine B := { formula := line.formula, just := .rule rIdx σ ps' }
      have hnew : DAGFregeLine.validAt R Γ (acc.state.lines ++ [newLine]) acc.state.lines.length = true := by
        dsimp only [DAGFregeLine.validAt] at hv ⊢
        rw [List.getElem?_eq_getElem hk] at hv
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [Option.map_some, newLine] at hv ⊢; rw [hjust] at hv; dsimp only at hv
        cases hr : R[rIdx]? with
        | none => rw [hr] at hv; simp at hv
        | some r =>
            rw [hr] at hv; dsimp only at hv ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
            rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
            have hzipAll := forall₂_map_left_zip acc.state (ps := ps') (prems := r.prems) (σ := σ)
              (by simpa [ps'] using hlen) (fun m hm => by
                have hm_ps : m < ps.length := by simpa [ps'] using hm
                have hqk : ps[m] < k := hlt _ (List.getElem_mem hm_ps)
                have hpm : ps'[m] = acc.posMap[ps[m]]'(acc.pos_len ▸ hqk) := by simp [ps', acc.pos_len ▸ hqk]
                have hs := acc.pos_spec (ps[m]) hqk; have hps_lt := Nat.lt_trans hqk hk
                rw [hpm]; refine ⟨hs.1, ?_⟩; rw [hs.2, List.getElem?_eq_getElem hps_lt]
                have hz : (ps[m], r.prems[m]'(hlen ▸ hm_ps)) ∈ List.zip ps r.prems := List.mem_iff_getElem.mpr
                  ⟨m, by simp [hlen, hlen ▸ hm_ps], by simp [List.getElem_zip]⟩
                have hpc := hprems _ hz; rw [List.getElem?_eq_getElem hps_lt] at hpc
                simp only [Option.map_some]; congr 1; exact of_decide_eq_true hpc)
            refine ⟨⟨⟨heq, by simpa [ps'] using hlen⟩, hzipAll.1⟩, fun ⟨p', prem⟩ hzip => ?_⟩
            rw [List.getElem?_append_left (hzipAll.1 p' (List.of_mem_zip hzip).1)]
            exact (List.all_eq_true.mp hzipAll.2) (p', prem) hzip
      let st' := acc.state.pushLine newLine hnew
      have htake : linesSymbolSize (d.lines.take (k + 1)) =
          linesSymbolSize (d.lines.take k) + line.formula.formSize := by
        dsimp only [linesSymbolSize]; rw [List.take_add_one, List.getElem?_eq_getElem hk,
          Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      { state := st', posMap := acc.posMap ++ [acc.state.lines.length], pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
          · rw [List.getElem_append_left (by rw [acc.pos_len]; exact hq')]; have hprev := acc.pos_spec q hq'
            exact ⟨Nat.lt_trans hprev.1 (by simp [st', DAGState.pushLine]), by
              simpa [st', DAGState.pushLine, List.getElem?_append_left hprev.1] using hprev.2⟩
          · rw [getElem_append_singleton_at acc.posMap acc.state.lines.length q acc.pos_len]
            simp [st', DAGState.pushLine, newLine, line, hk]
        len_ge := Nat.le_trans acc.len_ge (by simp [st', DAGState.pushLine])
        sym_ge := Nat.le_trans acc.sym_ge (by simp [st', DAGState.pushLine, linesSymbolSize_append_singleton])
        len_le := by have := acc.len_le; simp [st', DAGState.pushLine]; omega
        sym_le := by
          have := acc.sym_le
          simp only [st', DAGState.pushLine, linesSymbolSize_append_singleton, newLine, htake]; omega
        ext := fun i hi => by
          simp only [st', DAGState.pushLine]; rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi acc.len_ge)]
          exact acc.ext i hi }

private def graftLoop {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ₀ : List (BasisForm B)}
    {φ : BasisForm B} {init : DAGState B R Γ} (d : DAGFregeDeriv B R Γ₀ φ)
    (pos : (j : Nat) → (hj : j < Γ₀.length) →
      { p : Nat // p < init.lines.length ∧ (init.lines[p]?).map (fun l => l.formula) = some (Γ₀[j]'hj) }) :
    (k : Nat) → k ≤ d.lines.length → GraftAcc init d.lines k → GraftAcc init d.lines d.lines.length
  | k, hk, acc =>
      if hlt : k < d.lines.length then graftLoop d pos (k + 1) hlt (graftStep d pos hlt acc)
      else (by omega : k = d.lines.length) ▸ acc
termination_by k => d.lines.length - k

/-- Graft `d : DAGFregeDeriv B R Γ₀ φ` onto `init` where every premise `Γ₀[j]` is already
available in `init`, adding at most `d.dagLines` lines and `d.dagSymbolSize` symbols. -/
def graftOnto {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ₀ : List (BasisForm B)}
    (init : DAGState B R Γ) {φ : BasisForm B} (d : DAGFregeDeriv B R Γ₀ φ)
    (pos : (j : Nat) → (hj : j < Γ₀.length) →
      { p : Nat // p < init.lines.length ∧ (init.lines[p]?).map (fun l => l.formula) = some (Γ₀[j]'hj) }) :
    { res : TreeToDAGRes init φ // res.addedLines ≤ d.dagLines ∧ res.addedSym ≤ d.dagSymbolSize } :=
  let initAcc : GraftAcc init d.lines 0 :=
    { state := init, posMap := [], pos_len := rfl, pos_spec := fun _ hq => False.elim (Nat.not_lt_zero _ hq),
      len_ge := Nat.le_refl _, sym_ge := Nat.le_refl _, len_le := Nat.le_refl _,
      sym_le := Nat.le_refl _, ext := fun _ _ => rfl }
  let finAcc := graftLoop d pos 0 (Nat.zero_le _) initAcc; have hspec := finAcc.pos_spec d.outIdx d.out_lt
  ⟨{ state := finAcc.state, outIdx := finAcc.posMap[d.outIdx]'(by rw [finAcc.pos_len]; exact d.out_lt)
     out_lt := hspec.1, out_eq := by rw [hspec.2, List.getElem?_eq_getElem d.out_lt]; simp [d.out_eq]
     len_ge := finAcc.len_ge, sym_ge := finAcc.sym_ge, ext := finAcc.ext
     addedLines := finAcc.state.lines.length - init.lines.length
     addedSym := linesSymbolSize finAcc.state.lines - linesSymbolSize init.lines
     len_eq := (Nat.add_sub_of_le finAcc.len_ge).symm, sym_eq := (Nat.add_sub_of_le finAcc.sym_ge).symm },
   by have := finAcc.len_le; dsimp only [DAGFregeDeriv.dagLines]; omega,
   by have := finAcc.sym_le; simp only [List.take_length] at this
      dsimp only [DAGFregeDeriv.dagSymbolSize, linesSymbolSize] at *; omega⟩

private theorem subst_clamp_eq {B : ConnectiveSig} (r : FregeRule B) (σ : Nat → BasisForm B) :
    let σ' : Nat → BasisForm B := fun v => if r.occursIn v then σ v else .var 0
    r.concl.subst σ' = r.concl.subst σ ∧ ∀ p ∈ r.prems, p.subst σ' = p.subst σ := by
  intro σ'
  refine ⟨BasisForm.subst_congr_occurs _ (fun v hv => by
      simp only [σ', FregeRule.occursIn, hv, Bool.true_or, ↓reduceIte]),
    fun p hp => BasisForm.subst_congr_occurs _ (fun v hv => by
      have hany : r.prems.any (fun q => q.occursIn v) = true := List.any_eq_true.mpr ⟨p, hp, hv⟩
      simp only [σ', FregeRule.occursIn, hany, Bool.or_true, ↓reduceIte])⟩

private theorem subst_clamp_le_stepWeight {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) {k : Nat} (hk : k < d.lines.length)
    {rIdx : Nat} {σ : Nat → BasisForm B} {ps : List Nat} (hjust : (d.lines[k]'hk).just = .rule rIdx σ ps)
    {r : FregeRule B} (hr : R[rIdx]? = some r) :
    ∀ v, (if r.occursIn v then σ v else (.var 0 : BasisForm B)).formSize ≤
      lineStepWeight d.lines (d.lines[k]'hk) := fun v => by
  split_ifs with hocc
  · have hv := d.valid k hk; dsimp only [DAGFregeLine.validAt] at hv
    simp only [List.getElem?_eq_getElem hk, hjust, hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
    simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at hocc
    rcases hocc with hconcl | ⟨p, hp, hpv⟩
    · have hs := BasisForm.formSize_occurs_var_le σ r.concl v hconcl; rw [← heq] at hs
      dsimp only [lineStepWeight]; omega
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp; have hm_ps : m < ps.length := hlen.symm ▸ hm
      have hzip : (ps[m], r.prems[m]) ∈ List.zip ps r.prems := by
        simpa [List.getElem_zip] using
          List.getElem_mem (show m < (List.zip ps r.prems).length from by
            simp only [List.length_zip, hlen, Nat.min_self]; exact hm)
      have hpcheck := hprems _ hzip; have hplt := Nat.lt_trans (hlt _ (List.getElem_mem hm_ps)) hk
      rw [List.getElem?_eq_getElem hplt] at hpcheck
      have hfeq : (d.lines[ps[m]]'hplt).formula = r.prems[m].subst σ := of_decide_eq_true hpcheck
      have hs := BasisForm.formSize_occurs_var_le σ r.prems[m] v hpv; rw [← hfeq] at hs
      have hmem : (d.lines[ps[m]]'hplt).formula.formSize ∈
          (ps.map fun p => (d.lines[p]?.map fun q => q.formula.formSize).getD 0) :=
        List.mem_map.mpr ⟨ps[m], List.getElem_mem hm_ps, by simp [List.getElem?_eq_getElem hplt]⟩
      have hsum := nat_le_sum_of_mem hmem
      dsimp only [lineStepWeight]; rw [hjust]; dsimp only; omega
  · have hpos := (d.lines[k]'hk).formula.formSize_pos
    have hvar : (.var 0 : BasisForm B).formSize = 1 := rfl; dsimp only [lineStepWeight]; omega

private structure TransAcc {B : ConnectiveSig} (R₂ : List (FregeRule B)) (Γ : List (BasisForm B))
    (dLines : List (DAGFregeLine B)) (M_lines M_sym : Nat) (k : Nat) where
  state : DAGState B R₂ Γ
  posMap : List Nat
  pos_len : posMap.length = k
  pos_spec : ∀ (q : Nat) (hq : q < k),
    let p := posMap[q]'(pos_len ▸ hq)
    p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) = (dLines[q]?).map (fun l => l.formula)
  len_le : state.lines.length ≤ M_lines * k
  sym_le : linesSymbolSize state.lines ≤ M_sym *
    ((List.range k).foldl (fun acc i =>
      acc + match dLines[i]? with | some l => lineStepWeight dLines l | none => 0) 0)

private def transStep {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    (d : DAGFregeDeriv B R₁ Γ φ) (M_lines M_sym : Nat)
    (hML : ∀ i, (sim i).dagLines ≤ M_lines) (_hML1 : 1 ≤ M_lines)
    (hMS : ∀ i, (sim i).dagSymbolSize ≤ M_sym) (hMS1 : 1 ≤ M_sym)
    {k : Nat} (hk : k < d.lines.length) (acc : TransAcc R₂ Γ d.lines M_lines M_sym k) :
    TransAcc R₂ Γ d.lines M_lines M_sym (k + 1) :=
  let line := d.lines[k]'hk
  let w := lineStepWeight d.lines line
  have hfold : (List.range (k + 1)).foldl (fun a i =>
      a + match d.lines[i]? with | some l => lineStepWeight d.lines l | none => 0) 0 =
      (List.range k).foldl (fun a i =>
        a + match d.lines[i]? with | some l => lineStepWeight d.lines l | none => 0) 0 + w := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getElem?_eq_getElem hk]
    rfl
  have hv := d.valid k hk
  match hjust : line.just with
  | .hyp j =>
      have hnew : DAGFregeLine.validAt R₂ Γ (acc.state.lines ++ [line]) acc.state.lines.length = true := by
        dsimp only [DAGFregeLine.validAt] at hv ⊢; rw [List.getElem?_eq_getElem hk] at hv
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        dsimp only at hv ⊢; rw [hjust] at hv ⊢; exact hv
      let st' := acc.state.pushLine line hnew
      have hw : line.formula.formSize ≤ w := by simp [w, lineStepWeight]
      { state := st', posMap := acc.posMap ++ [acc.state.lines.length], pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
          · rw [List.getElem_append_left (by rw [acc.pos_len]; exact hq')]; have hprev := acc.pos_spec q hq'
            exact ⟨Nat.lt_trans hprev.1 (by simp [st', DAGState.pushLine]), by
              simpa [st', DAGState.pushLine, List.getElem?_append_left hprev.1] using hprev.2⟩
          · rw [getElem_append_singleton_at acc.posMap acc.state.lines.length q acc.pos_len]
            simp [st', DAGState.pushLine, line, hk]
        len_le := by have := acc.len_le; simp [st', DAGState.pushLine, Nat.mul_add]; omega
        sym_le := by
          rw [hfold, Nat.mul_add]; simp only [st', DAGState.pushLine, linesSymbolSize_append_singleton]
          have hmul : line.formula.formSize ≤ M_sym * w := Nat.le_trans hw (Nat.le_mul_of_pos_left w hMS1)
          have := acc.sym_le; omega }
  | .rule rIdx σ ps =>
      have hri : rIdx < R₁.length := by
        dsimp only [DAGFregeLine.validAt] at hv; rw [List.getElem?_eq_getElem hk] at hv
        dsimp only at hv; rw [hjust] at hv; dsimp only at hv
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
      let r := R₁[rIdx]'hri
      have hv' : line.formula = r.concl.subst σ ∧ ps.length = r.prems.length ∧ (∀ p ∈ ps, p < k) ∧
          ((List.zip ps r.prems).all fun (p, prem) =>
            match d.lines[p]? with | some pf => decide (pf.formula = prem.subst σ) | none => false) = true := by
        have hjust' : (d.lines[k]'hk).just = .rule rIdx σ ps := hjust
        dsimp only [DAGFregeLine.validAt] at hv
        simp only [List.getElem?_eq_getElem hk, hjust', List.getElem?_eq_getElem hri,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
        exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, List.all_eq_true.mpr hv.2⟩
      let σ' : Nat → BasisForm B := fun v => if r.occursIn v then σ v else .var 0
      have hclamp := subst_clamp_eq r σ
      let sub0 := (sim ⟨rIdx, hri⟩).subst σ'
      let sub := sub0.castConcl (hclamp.1.trans hv'.1.symm)
      let gres := graftOnto acc.state sub fun j hj => by
        have hj_prems : j < r.prems.length := by simpa [sub, sub0] using hj
        have hj_ps : j < ps.length := hv'.2.1.symm ▸ hj_prems
        have hqk : ps[j] < k := hv'.2.2.1 _ (List.getElem_mem hj_ps)
        have hs := acc.pos_spec (ps[j]) hqk; have hplt : ps[j] < d.lines.length := Nat.lt_trans hqk hk
        have hzip : (ps[j], r.prems[j]) ∈ List.zip ps r.prems :=
          List.mem_iff_getElem.mpr ⟨j, by simp [List.length_zip, hv'.2.1]; exact hj_prems, by simp [List.getElem_zip]⟩
        have hpcheck := (List.all_eq_true.mp hv'.2.2.2) _ hzip; dsimp only at hpcheck
        rw [List.getElem?_eq_getElem hplt] at hpcheck
        refine ⟨acc.posMap[ps[j]]'(by rw [acc.pos_len]; exact hqk), hs.1, ?_⟩
        rw [hs.2, List.getElem?_eq_getElem hplt]; dsimp only [Option.map_some]; congr 1
        simp only [List.getElem_map]
        rw [of_decide_eq_true hpcheck, ← hclamp.2 _ (List.getElem_mem hj_prems)]; rfl
      have hwpos : 1 ≤ w := Nat.le_trans line.formula.formSize_pos (by simp [w, lineStepWeight])
      have hsub_sym : sub.dagSymbolSize ≤ M_sym * w := by
        have h1 : sub.dagSymbolSize ≤ (sim ⟨rIdx, hri⟩).dagSymbolSize * w := by
          simpa [sub, sub0, DAGFregeDeriv.castConcl, DAGFregeDeriv.dagSymbolSize] using
            DAGFregeDeriv.dagSymbolSize_subst_le σ' w hwpos
              (subst_clamp_le_stepWeight d hk hjust (List.getElem?_eq_getElem hri)) (sim ⟨rIdx, hri⟩)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right w (hMS ⟨rIdx, hri⟩))
      { state := gres.val.state, posMap := acc.posMap ++ [gres.val.outIdx], pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
          · rw [List.getElem_append_left (by rw [acc.pos_len]; exact hq')]; have hprev := acc.pos_spec q hq'
            refine ⟨Nat.lt_of_lt_of_le hprev.1 gres.val.len_ge, ?_⟩; rw [gres.val.ext _ hprev.1]; exact hprev.2
          · rw [getElem_append_singleton_at acc.posMap gres.val.outIdx q acc.pos_len]
            refine ⟨gres.val.out_lt, ?_⟩; rw [gres.val.out_eq, List.getElem?_eq_getElem hk]; rfl
        len_le := by
          have := gres.property.1
          have hdl : sub.dagLines ≤ M_lines := by
            simpa [sub, sub0, DAGFregeDeriv.castConcl, DAGFregeDeriv.dagLines, DAGFregeDeriv.subst] using
              hML ⟨rIdx, hri⟩
          have := acc.len_le; rw [gres.val.len_eq, Nat.mul_add, Nat.mul_one]; omega
        sym_le := by rw [hfold, Nat.mul_add, gres.val.sym_eq]; have := gres.property.2; have := acc.sym_le; omega }

private def transLoop {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    (d : DAGFregeDeriv B R₁ Γ φ) (M_lines M_sym : Nat) (hML : ∀ i, (sim i).dagLines ≤ M_lines)
    (hML1 : 1 ≤ M_lines) (hMS : ∀ i, (sim i).dagSymbolSize ≤ M_sym) (hMS1 : 1 ≤ M_sym) :
    (k : Nat) → k ≤ d.lines.length → TransAcc R₂ Γ d.lines M_lines M_sym k →
      TransAcc R₂ Γ d.lines M_lines M_sym d.lines.length
  | k, hk, acc =>
      if hlt : k < d.lines.length then
        transLoop sim d M_lines M_sym hML hML1 hMS hMS1 (k + 1) hlt
          (transStep sim d M_lines M_sym hML hML1 hMS hMS1 hlt acc)
      else
        have heq : k = d.lines.length := by omega
        by subst heq; exact acc
termination_by k => d.lines.length - k

/-- Fixed-basis rule-set simulation on `DAGFregeDeriv`: compiles any derivation in `(B, R₁)`
into `(B, R₂)` with `O(L)` lines and `O(stepWeight)` symbol size. -/
def translateDAGFrege {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ) : DAGFregeDeriv B R₂ Γ φ :=
  let M_lines := max 1 (finMax R₁.length (fun i => (sim i).dagLines))
  let M_sym := max 1 (finMax R₁.length (fun i => (sim i).dagSymbolSize))
  let initAcc : TransAcc R₂ Γ d.lines M_lines M_sym 0 :=
    { state := DAGState.empty B R₂ Γ, posMap := [], pos_len := rfl,
      pos_spec := fun _ hq => False.elim (Nat.not_lt_zero _ hq), len_le := Nat.zero_le _, sym_le := Nat.zero_le _ }
  let finAcc := transLoop sim d M_lines M_sym
    (fun i => Nat.le_trans (le_finMax R₁.length (fun i => (sim i).dagLines) i) (Nat.le_max_right _ _))
    (Nat.le_max_left _ _)
    (fun i => Nat.le_trans (le_finMax R₁.length (fun i => (sim i).dagSymbolSize) i) (Nat.le_max_right _ _))
    (Nat.le_max_left _ _) 0 (Nat.zero_le _) initAcc
  have hspec := finAcc.pos_spec d.outIdx d.out_lt
  { lines := finAcc.state.lines, outIdx := finAcc.posMap[d.outIdx]'(by rw [finAcc.pos_len]; exact d.out_lt)
    out_lt := hspec.1, valid := finAcc.state.valid
    out_eq := by
      have heq := hspec.2
      simp only [List.getElem?_eq_getElem hspec.1, List.getElem?_eq_getElem d.out_lt,
        Option.map_some, Option.some.injEq, d.out_eq] at heq
      exact heq }

/-- Line-count bound for `translateDAGFrege`: strictly linear `O(L)`. -/
theorem translateDAGFrege_dagLines_le {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ) :
    (translateDAGFrege sim d).dagLines ≤ max 1 (finMax R₁.length (fun i => (sim i).dagLines)) * d.dagLines :=
  (transLoop _ _ _ _ _ _ _ _ _ _ _).len_le

/-- Symbol-size bound for `translateDAGFrege`: bounded by `M_sym * linesStepWeight d.lines`. -/
theorem translateDAGFrege_dagSymbolSize_le {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ) :
    (translateDAGFrege sim d).dagSymbolSize ≤
      max 1 (finMax R₁.length (fun i => (sim i).dagSymbolSize)) * linesStepWeight d.lines :=
  (transLoop _ _ _ _ _ _ _ _ _ _ _).sym_le

/-- Fixed-basis rule-set simulation from `TreeFregeDeriv B R₁ Γ φ` into `DAGFregeDeriv B R₂ Γ φ`:
unconditionally linear `O(L)` lines and linear `O(S)` symbol size. -/
def translateTreeToDAG {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : TreeFregeDeriv B R₁ Γ φ) : DAGFregeDeriv B R₂ Γ φ :=
  translateDAGFrege sim (treeToDAG d)

/-- `translateTreeToDAG` has linear `O(L)` lines. -/
theorem translateTreeToDAG_dagLines_le {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : TreeFregeDeriv B R₁ Γ φ) :
    (translateTreeToDAG sim d).dagLines ≤ max 1 (finMax R₁.length (fun i => (sim i).dagLines)) * d.treeLines := by
  simpa [translateTreeToDAG] using translateDAGFrege_dagLines_le sim (treeToDAG d)

/-- `translateTreeToDAG` has unconditionally linear `O(S)` symbol size. -/
theorem translateTreeToDAG_dagSymbolSize_le {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)} {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : TreeFregeDeriv B R₁ Γ φ) :
    (translateTreeToDAG sim d).dagSymbolSize ≤
      2 * max 1 (finMax R₁.length (fun i => (sim i).dagSymbolSize)) * d.treeSymbolSize := by
  have h1 := translateDAGFrege_dagSymbolSize_le sim (treeToDAG d); have h2 := treeToDAG_stepWeight_le d
  simpa [translateTreeToDAG, Nat.mul_left_comm, Nat.mul_assoc] using Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)

/-- Maximum premise-list arity across a finite rule set `R`. -/
def maxRulePrems {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  (R.map fun r => r.prems.length).foldl max 0

private theorem le_maxRulePrems {B : ConnectiveSig} {R : List (FregeRule B)} {r : FregeRule B}
    (hr : r ∈ R) : r.prems.length ≤ maxRulePrems R := by
  have mono : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
    intro ys
    induction ys with
    | nil => intro a; exact Nat.le_refl a
    | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ih (max a z))
  have go : ∀ (xs : List Nat) (init : Nat) {n : Nat}, n ∈ xs → n ≤ xs.foldl max init := by
    intro xs
    induction xs with
    | nil => intro _ _ hn; cases hn
    | cons y ys ih =>
        intro init n hn
        rcases List.mem_cons.mp hn with rfl | hrest
        · exact Nat.le_trans (Nat.le_max_right _ _) (mono ys _)
        · exact ih _ hrest
  exact go (R.map fun x => x.prems.length) 0 (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Number of premise references pointing to line `i` across `lines`. -/
def lineFanout {B : ConnectiveSig} (lines : List (DAGFregeLine B)) (i : Nat) : Nat :=
  (lines.map fun l => match l.just with | .hyp _ => 0 | .rule _ _ ps => ps.count i).sum

/-- Unconditional `O(L · S)` (`≤ O(S^2)`) step-weight bound for any `DAGFregeDeriv`. -/
theorem linesStepWeight_le_mul_lines {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    linesStepWeight d.lines ≤ (1 + maxRulePrems R * d.dagLines) * d.dagSymbolSize := by
  have go : ∀ k ≤ d.lines.length,
      (List.range k).foldl (fun acc i =>
        acc + match d.lines[i]? with | some l => lineStepWeight d.lines l | none => 0) 0 ≤
      ((d.lines.take k).map fun l => l.formula.formSize).sum +
        k * (maxRulePrems R * d.dagSymbolSize) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
        have hk' : k < d.lines.length := hk; have hprev := ih (Nat.le_of_lt hk')
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.map_append, List.sum_append]
        have hstep : lineStepWeight d.lines (d.lines[k]'hk') ≤
            (d.lines[k]'hk').formula.formSize + maxRulePrems R * d.dagSymbolSize := by
          dsimp only [lineStepWeight]; have hv := d.valid k hk'
          dsimp only [DAGFregeLine.validAt] at hv; rw [List.getElem?_eq_getElem hk'] at hv
          cases hjust : (d.lines[k]'hk').just with
          | hyp _ => simp
          | rule rIdx σ ps =>
              simp only [hjust] at hv ⊢
              cases hr : R[rIdx]? with
              | none => rw [hr] at hv; simp at hv
              | some r =>
                  rw [hr] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
                  have hlen : ps.length ≤ maxRulePrems R := hv.1.1.2 ▸ le_maxRulePrems (List.mem_of_getElem? hr)
                  have hterm : (ps.map fun p => (d.lines[p]?.map fun q => q.formula.formSize).getD 0).sum ≤
                      ps.length * d.dagSymbolSize := by
                    have hlt_all := hv.1.2; clear hprev ih hjust hr hlen hv
                    induction ps with
                    | nil => simp
                    | cons p ps' ihps =>
                        simp only [List.mem_cons] at hlt_all
                        have ih' := ihps fun q hq => hlt_all q (Or.inr hq)
                        have hplt := Nat.lt_trans (hlt_all p (Or.inl rfl)) hk'
                        have hle : (d.lines[p]'hplt).formula.formSize ≤ d.dagSymbolSize :=
                          nat_le_sum_of_mem (List.mem_map.mpr ⟨d.lines[p]'hplt, List.getElem_mem hplt, rfl⟩)
                        rw [List.map_cons, List.sum_cons, List.getElem?_eq_getElem hplt]
                        simp only [Option.map_some, Option.getD_some, List.length_cons, Nat.add_mul, Nat.one_mul]
                        omega
                  have := Nat.mul_le_mul_right d.dagSymbolSize hlen; omega
        simp only [List.map_singleton, List.sum_singleton, Nat.add_mul, Nat.one_mul] at *; omega
  have hfin := go d.lines.length (Nat.le_refl _)
  simp only [List.take_length, Nat.add_mul, Nat.one_mul, DAGFregeDeriv.dagLines,
    DAGFregeDeriv.dagSymbolSize] at hfin ⊢
  dsimp only [linesStepWeight]; rwa [← Nat.mul_assoc, Nat.mul_comm d.lines.length (maxRulePrems R)] at hfin

private theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rw [← sum_map_add]

private theorem linesStepWeight_eq_sum_map {B : ConnectiveSig} (lines : List (DAGFregeLine B)) :
    linesStepWeight lines = (lines.map (lineStepWeight lines)).sum := by
  have aux : ∀ k ≤ lines.length,
      (List.range k).foldl (fun acc i =>
        acc + match lines[i]? with | some l => lineStepWeight lines l | none => 0) 0 =
      ((lines.take k).map (lineStepWeight lines)).sum := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getElem?_eq_getElem hk, ih (Nat.le_of_lt hk)]
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
        simp
  simpa [linesStepWeight] using aux lines.length (Nat.le_refl _)

private theorem sum_range_getElem_formSize {B : ConnectiveSig} (lines : List (DAGFregeLine B)) :
    ∀ k ≤ lines.length,
      ((List.range k).map fun i => (lines[i]?.map fun q => q.formula.formSize).getD 0).sum =
        ((lines.take k).map fun l => l.formula.formSize).sum
  | 0, _ => by simp
  | k + 1, hk => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_range_getElem_formSize lines k (Nat.le_of_lt hk),
        List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
      simp [List.getElem?_eq_getElem hk]

/-- Bounded-fanout `O(S)` step-weight bound for any `DAGFregeDeriv`. -/
theorem linesStepWeight_le_bounded_fanout {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) (F : Nat)
    (hF : ∀ i < d.lines.length, lineFanout d.lines i ≤ F) :
    linesStepWeight d.lines ≤ (1 + F) * d.dagSymbolSize := by
  let val : Nat → Nat := fun i => (d.lines[i]?.map fun q : DAGFregeLine B => q.formula.formSize).getD 0
  have hpt : ∀ n p, p < n → ((List.range n).map fun i => (if i = p then 1 else 0) * val i).sum = val p := by
    intro n p hn; induction n with
    | zero => cases hn
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hp | rfl
        · rw [prop_ite_neg (Nat.ne_of_gt hp), Nat.zero_mul, Nat.add_zero]; exact ih hp
        · have hz : ((List.range p).map fun i => (if i = p then 1 else 0) * val i).sum = 0 :=
            List.sum_eq_zero_iff.mpr fun _ hx => by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
              simp [prop_ite_neg (Nat.ne_of_lt (List.mem_range.mp hi))]
          rw [hz, Nat.zero_add, prop_ite_pos rfl, Nat.one_mul]
  have hswap : ∀ ps : List Nat, (ps.map val).sum =
      ((List.range d.lines.length).map fun i => ps.count i * val i).sum := by
    intro ps; induction ps with
    | nil => simp
    | cons p ps' ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        by_cases hlt : p < d.lines.length
        · have hc : ∀ i, (p :: ps').count i * val i =
              (if i = p then 1 else 0) * val i + ps'.count i * val i := fun i => by
            rw [List.count_cons]; by_cases hip : i = p
            · subst hip; simp [Nat.add_mul, Nat.add_comm]
            · simp [hip, beq_false_of_ne (Ne.symm hip)]
          simp_rw [hc]; rw [sum_map_add, hpt d.lines.length p hlt]
        · have hnone : d.lines[p]? = none := List.getElem?_eq_none (by omega)
          simp only [val, hnone, Option.map_none, Option.getD_none, Nat.zero_add]
          congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
          rw [List.count_cons, beq_false_of_ne (by omega)]; simp
  rw [linesStepWeight_eq_sum_map]
  have hsplit : (d.lines.map (lineStepWeight d.lines)).sum = (d.lines.map fun l => l.formula.formSize).sum +
      (d.lines.map fun l => match l.just with | .hyp _ => 0 | .rule _ _ ps => (ps.map val).sum).sum := by
    rw [← sum_map_add]; congr 1
  have hpremEq : (d.lines.map fun l => match l.just with | .hyp _ => 0 | .rule _ _ ps => (ps.map val).sum).sum =
      ((List.range d.lines.length).map fun i => lineFanout d.lines i * val i).sum := by
    have hcongr : (d.lines.map fun l => match l.just with | .hyp _ => 0 | .rule _ _ ps => (ps.map val).sum) =
        (d.lines.map fun l => ((List.range d.lines.length).map fun i =>
          (match l.just with | .hyp _ => 0 | .rule _ _ ps => ps.count i) * val i).sum) :=
      List.map_congr_left fun l _ => by cases l.just with | hyp _ => simp | rule _ _ ps => exact hswap ps
    rw [hcongr, sum_map_swap]; congr 1; apply List.map_congr_left; intro i _; dsimp only [lineFanout]
    have hms : ∀ (ls : List (DAGFregeLine B)) v,
        (ls.map fun l => match l.just with | .hyp _ => 0 | .rule _ _ ps => ps.count i).sum * v =
        (ls.map fun l => (match l.just with | .hyp _ => 0 | .rule _ _ ps => ps.count i) * v).sum :=
      fun ls v => by induction ls with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]
    exact (hms d.lines (val i)).symm
  have hfanBound : ((List.range d.lines.length).map fun i => lineFanout d.lines i * val i).sum ≤
      F * d.dagSymbolSize := by
    have hsum1 : ∀ xs : List Nat, (∀ i ∈ xs, i < d.lines.length) →
        (xs.map fun i => lineFanout d.lines i * val i).sum ≤ (xs.map fun i => F * val i).sum := fun xs hxs => by
      induction xs with
      | nil => simp
      | cons i xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := Nat.mul_le_mul_right (val i) (hF i (hxs i (List.mem_cons_self ..)))
          have := ih fun j hj => hxs j (List.mem_cons_of_mem _ hj); omega
    have hfac : ∀ xs : List Nat, (xs.map fun i => F * val i).sum = F * (xs.map val).sum := fun xs => by
      induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_add]
    have hlen := hsum1 (List.range d.lines.length) fun _ hi => List.mem_range.mp hi
    rwa [hfac, sum_range_getElem_formSize d.lines d.lines.length (Nat.le_refl _), List.take_length] at hlen
  rw [hsplit, hpremEq, Nat.add_mul, Nat.one_mul]; dsimp only [DAGFregeDeriv.dagSymbolSize] at *; omega

/-- Soundness-to-completeness extraction: any complete `FregeSystem B R₂` simulates every rule
in any sound rule set `R₁` via a rule-witness table `sim` (no `Classical.choice`). -/
theorem simOfFregeSystem {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)}
    (hsound₁ : ruleSetSound R₁) (hsys₂ : FregeSystem B R₂) :
    Nonempty ((i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl) := by
  refine finNonemptyPi R₁.length _ (fun i => ?_)
  have hval : Entails R₁[i].prems R₁[i].concl := hsound₁ R₁[i] (List.getElem_mem i.isLt)
  obtain ⟨t⟩ := hsys₂.complete R₁[i].prems R₁[i].concl hval
  exact ⟨treeToDAG t⟩

/-- **Fixed-Basis Rule-Set Simulation Theorem (`fixedBasis_ruleSet_p_simulates`):**
Over any fixed basis `B`, if `R₁` is sound and `R₂` is a complete `FregeSystem B R₂`, then there
exist fixed constants `cLines cSym ≥ 1` (depending only on `B, R₁, R₂`) such that every
`DAGFregeDeriv B R₁ Γ φ` compiles to `DAGFregeDeriv B R₂ Γ φ` with:
1. `O(L)` lines (`≤ cLines * d.dagLines`),
2. `O(L · S)` unconditional DAG symbol size (`≤ cSym * (1 + maxRulePrems R₁ * d.dagLines) * d.dagSymbolSize`),
3. `O(S)` linear symbol size on `TreeFregeDeriv`s and bounded-fanout DAG derivations. -/
theorem fixedBasis_ruleSet_p_simulates {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)}
    (hsound₁ : ruleSetSound R₁) (hsys₂ : FregeSystem B R₂) :
    ∃ cLines cSym : Nat, 1 ≤ cLines ∧ 1 ≤ cSym ∧
      (∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ),
        ∃ d' : DAGFregeDeriv B R₂ Γ φ,
          d'.dagLines ≤ cLines * d.dagLines ∧
          d'.dagSymbolSize ≤ cSym * (1 + maxRulePrems R₁ * d.dagLines) * d.dagSymbolSize) ∧
      (∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : TreeFregeDeriv B R₁ Γ φ),
        ∃ d' : DAGFregeDeriv B R₂ Γ φ,
          d'.dagLines ≤ cLines * d.treeLines ∧
          d'.dagSymbolSize ≤ 2 * cSym * d.treeSymbolSize) ∧
      (∀ (F : Nat) {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ),
        (∀ i < d.lines.length, lineFanout d.lines i ≤ F) →
        ∃ d' : DAGFregeDeriv B R₂ Γ φ,
          d'.dagLines ≤ cLines * d.dagLines ∧
          d'.dagSymbolSize ≤ (1 + F) * cSym * d.dagSymbolSize) := by
  obtain ⟨sim⟩ := simOfFregeSystem hsound₁ hsys₂
  let cLines := max 1 (finMax R₁.length (fun i => (sim i).dagLines))
  let cSym := max 1 (finMax R₁.length (fun i => (sim i).dagSymbolSize))
  refine ⟨cLines, cSym, Nat.le_max_left _ _, Nat.le_max_left _ _, ?_, ?_, ?_⟩
  · intro Γ φ d; refine ⟨translateDAGFrege sim d, translateDAGFrege_dagLines_le sim d, ?_⟩
    simpa [Nat.mul_assoc] using Nat.le_trans (translateDAGFrege_dagSymbolSize_le sim d)
      (Nat.mul_le_mul_left cSym (linesStepWeight_le_mul_lines d))
  · exact fun {Γ φ} d => ⟨translateTreeToDAG sim d, translateTreeToDAG_dagLines_le sim d,
      translateTreeToDAG_dagSymbolSize_le sim d⟩
  · intro F Γ φ d hF; refine ⟨translateDAGFrege sim d, translateDAGFrege_dagLines_le sim d, ?_⟩
    simpa [Nat.mul_left_comm, Nat.mul_assoc] using Nat.le_trans (translateDAGFrege_dagSymbolSize_le sim d)
      (Nat.mul_le_mul_left cSym (linesStepWeight_le_bounded_fanout d F hF))

/-- **Fixed-Basis Rule-Set P-Equivalence (`Frege_{B, R₁} ≡_p Frege_{B, R₂}`):**
Any two complete Frege systems over the same finite Boolean basis `B` mutually p-simulate each
other in linear `O(L)` lines and quadratic `O(L · S)` (and `O(S)` tree/bounded-fanout) symbol size. -/
theorem fixedBasis_ruleSet_p_equiv {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)}
    (hsys₁ : FregeSystem B R₁) (hsys₂ : FregeSystem B R₂) :
    (∃ cLines cSym : Nat, 1 ≤ cLines ∧ 1 ≤ cSym ∧
      ∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ),
        ∃ d' : DAGFregeDeriv B R₂ Γ φ,
          d'.dagLines ≤ cLines * d.dagLines ∧
          d'.dagSymbolSize ≤ cSym * (1 + maxRulePrems R₁ * d.dagLines) * d.dagSymbolSize) ∧
    (∃ cLines cSym : Nat, 1 ≤ cLines ∧ 1 ≤ cSym ∧
      ∀ {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R₂ Γ φ),
        ∃ d' : DAGFregeDeriv B R₁ Γ φ,
          d'.dagLines ≤ cLines * d.dagLines ∧
          d'.dagSymbolSize ≤ cSym * (1 + maxRulePrems R₂ * d.dagLines) * d.dagSymbolSize) :=
  let ⟨cL1, cS1, hL1, hS1, hf1, _⟩ := fixedBasis_ruleSet_p_simulates hsys₁.sound hsys₂
  let ⟨cL2, cS2, hL2, hS2, hf2, _⟩ := fixedBasis_ruleSet_p_simulates hsys₂.sound hsys₁
  ⟨⟨cL1, cS1, hL1, hS1, hf1⟩, ⟨cL2, cS2, hL2, hS2, hf2⟩⟩

/-! ## Section 2: Exponential Lower Bound for Naive Homomorphic Basis Translation -/

private theorem raw_formSizeList_eq_sum {B : ConnectiveSig} :
    ∀ xs : List (RawBasisForm B), RawBasisForm.formSizeList xs = (xs.map RawBasisForm.formSize).sum
  | [] => rfl | x :: xs => by simp [RawBasisForm.formSizeList, raw_formSizeList_eq_sum xs]

private theorem raw_evalList_eq_map {B : ConnectiveSig} (ρ : Nat → Bool) :
    ∀ xs : List (RawBasisForm B), RawBasisForm.evalList ρ xs = xs.map (RawBasisForm.eval ρ)
  | [] => rfl | x :: xs => by simp [RawBasisForm.evalList, raw_evalList_eq_map ρ xs]

private theorem raw_substList_eq_map {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ xs : List (RawBasisForm B), RawBasisForm.substList σ xs = xs.map (RawBasisForm.subst σ)
  | [] => rfl | x :: xs => by simp [RawBasisForm.substList, raw_substList_eq_map σ xs]

private theorem raw_wfList_eq_all {B : ConnectiveSig} :
    ∀ xs : List (RawBasisForm B), RawBasisForm.wfList xs = xs.all RawBasisForm.wf
  | [] => rfl | x :: xs => by simp [RawBasisForm.wfList, raw_wfList_eq_all xs]

/-- Number of syntactic leaf occurrences of variable `v` in a raw `deMorganBasis` formula. -/
def deMorganOccCount (v : Nat) : RawBasisForm deMorganBasis → Nat
  | .var u => if u = v then 1 else 0
  | .app _ args => deMorganOccCountList v args
where
  deMorganOccCountList (v : Nat) : List (RawBasisForm deMorganBasis) → Nat
    | [] => 0 | x :: xs => deMorganOccCount v x + deMorganOccCountList v xs

private theorem deMorganOccCountList_eq_sum (v : Nat) :
    ∀ xs : List (RawBasisForm deMorganBasis),
      deMorganOccCount.deMorganOccCountList v xs = (xs.map (deMorganOccCount v)).sum
  | [] => rfl | x :: xs => by simp [deMorganOccCount.deMorganOccCountList, deMorganOccCountList_eq_sum v xs]

/-- Every occurrence count `deMorganOccCount v r` is bounded by `r.formSize`. -/
theorem deMorganOccCount_le_formSize (v : Nat) :
    ∀ r : RawBasisForm deMorganBasis, deMorganOccCount v r ≤ r.formSize
  | .var u => by dsimp only [deMorganOccCount, RawBasisForm.formSize]; split_ifs <;> omega
  | .app _ args => by
      simp only [deMorganOccCount, deMorganOccCountList_eq_sum, RawBasisForm.formSize, raw_formSizeList_eq_sum]
      suffices h : ∀ xs : List (RawBasisForm deMorganBasis), (∀ x ∈ xs, deMorganOccCount v x ≤ x.formSize) →
          (xs.map (deMorganOccCount v)).sum ≤ (xs.map RawBasisForm.formSize).sum from
        Nat.le_trans (h args fun x hx => deMorganOccCount_le_formSize v x) (Nat.le_add_left _ 1)
      intro xs hxs; induction xs with
      | nil => simp
      | cons x xs ih =>
          have h1 := hxs x (List.mem_cons_self ..); have h2 := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, List.sum_cons]; omega
termination_by r => sizeOf r
decreasing_by have := List.sizeOf_lt_of_mem hx; simp only [RawBasisForm.app.sizeOf_spec]; omega

private theorem eval_const_of_occCount_zero (v : Nat) :
    ∀ (r : RawBasisForm deMorganBasis), deMorganOccCount v r = 0 →
      ∀ (ρ₁ ρ₂ : Nat → Bool), (∀ u ≠ v, ρ₁ u = ρ₂ u) → r.eval ρ₁ = r.eval ρ₂
  | .var u, hocc, ρ₁, ρ₂, hρ => by
      dsimp only [deMorganOccCount] at hocc
      have huv : u ≠ v := by intro heq; subst heq; simp at hocc
      exact hρ u huv
  | .app c args, hocc, ρ₁, ρ₂, hρ => by
      dsimp only [RawBasisForm.eval]
      have hmap : RawBasisForm.evalList ρ₁ args = RawBasisForm.evalList ρ₂ args := by
        rw [raw_evalList_eq_map, raw_evalList_eq_map]
        simp only [deMorganOccCount, deMorganOccCountList_eq_sum] at hocc
        have aux : ∀ xs : List (RawBasisForm deMorganBasis),
            (xs.map (deMorganOccCount v)).sum = 0 →
            (∀ x ∈ xs, ∀ ρ₁ ρ₂ : Nat → Bool, (∀ u ≠ v, ρ₁ u = ρ₂ u) → x.eval ρ₁ = x.eval ρ₂) →
            xs.map (fun x => x.eval ρ₁) = xs.map (fun x => x.eval ρ₂) := by
          intro xs hsum hih
          induction xs with
          | nil => rfl
          | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum
              rw [List.map_cons, List.map_cons, hih x (List.mem_cons_self ..) ρ₁ ρ₂ hρ,
                ihxs hsum.2 (fun y hy => hih y (List.mem_cons_of_mem _ hy))]
        exact aux args hocc (fun x hx => eval_const_of_occCount_zero v x
          (by
            have hmem : deMorganOccCount v x ≤ (args.map (deMorganOccCount v)).sum :=
              nat_le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
            omega))
      simp only [hmap]
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp only [RawBasisForm.app.sizeOf_spec]
  omega

private def deMorganPol (v : Nat) : RawBasisForm deMorganBasis → Bool
  | .var _ => true
  | .app ⟨0, _⟩ args => match args with | [a] => !(deMorganPol v a) | _ => true
  | .app ⟨1, _⟩ args => match args with
      | [a, b] => if deMorganOccCount v a = 0 then deMorganPol v b else deMorganPol v a
      | _ => true
  | .app ⟨_ + 2, _⟩ args => match args with
      | [a, b] => if deMorganOccCount v a = 0 then deMorganPol v b else deMorganPol v a
      | _ => true

private theorem bool_op_unate (op : Bool → Bool → Bool)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : Bool},
      (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) → op a₁ b₁ = true → op a₂ b₂ = true)
    {aF aT bF bT : Bool} (ha : aF = aT) (p : Bool)
    (hb : if p then bF = true → bT = true else bT = true → bF = true) :
    if p then op aF bF = true → op aT bT = true else op aT bT = true → op aF bF = true := by
  cases p
  · rw [prop_ite_neg (by simp)] at hb ⊢; exact hmono (fun h => ha ▸ h) hb
  · rw [prop_ite_pos (by simp)] at hb ⊢; exact hmono (fun h => ha ▸ h) hb

private theorem bool_op_unate_left (op : Bool → Bool → Bool)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : Bool},
      (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) → op a₁ b₁ = true → op a₂ b₂ = true)
    {aF aT bF bT : Bool} (hb : bF = bT) (p : Bool)
    (ha : if p then aF = true → aT = true else aT = true → aF = true) :
    if p then op aF bF = true → op aT bT = true else op aT bT = true → op aF bF = true := by
  cases p
  · rw [prop_ite_neg (by simp)] at ha ⊢; exact hmono ha (fun h => hb ▸ h)
  · rw [prop_ite_pos (by simp)] at ha ⊢; exact hmono ha (fun h => hb ▸ h)

private theorem deMorgan_bin_unate (op : Bool → Bool → Bool)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : Bool},
      (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) → op a₁ b₁ = true → op a₂ b₂ = true)
    (a b : RawBasisForm deMorganBasis) (ρF ρT : Nat → Bool)
    (ha_const : deMorganOccCount 0 a = 0 → a.eval ρF = a.eval ρT)
    (hb_const : deMorganOccCount 0 b = 0 → b.eval ρF = b.eval ρT)
    (iha : deMorganOccCount 0 a ≤ 1 →
      if deMorganPol 0 a then a.eval ρF = true → a.eval ρT = true
      else a.eval ρT = true → a.eval ρF = true)
    (ihb : deMorganOccCount 0 b ≤ 1 →
      if deMorganPol 0 b then b.eval ρF = true → b.eval ρT = true
      else b.eval ρT = true → b.eval ρF = true)
    (hsum : deMorganOccCount 0 a + deMorganOccCount 0 b ≤ 1) :
    if (if deMorganOccCount 0 a = 0 then deMorganPol 0 b else deMorganPol 0 a) then
      op (a.eval ρF) (b.eval ρF) = true → op (a.eval ρT) (b.eval ρT) = true
    else
      op (a.eval ρT) (b.eval ρT) = true → op (a.eval ρF) (b.eval ρF) = true := by
  by_cases ha0 : deMorganOccCount 0 a = 0
  · simp only [ha0, ↓reduceIte]
    exact bool_op_unate op hmono (ha_const ha0) (deMorganPol 0 b) (ihb (by omega))
  · simp only [ha0, ↓reduceIte]
    exact bool_op_unate_left op hmono (hb_const (by omega)) (deMorganPol 0 a) (iha (by omega))

private theorem deMorgan_single_occ_unate :
    ∀ (r : RawBasisForm deMorganBasis), r.wf = true → deMorganOccCount 0 r ≤ 1 →
      ∀ (ρ : Nat → Bool),
        let ρF := fun u => if u = 0 then false else ρ u
        let ρT := fun u => if u = 0 then true else ρ u
        if deMorganPol 0 r then r.eval ρF = true → r.eval ρT = true
        else r.eval ρT = true → r.eval ρF = true
  | .var u, _, _, ρ => by
      dsimp only [deMorganPol, RawBasisForm.eval]; by_cases hu : u = 0 <;> simp [hu]
  | .app ⟨0, hc⟩ args, hwf, hocc, ρ => by
      have hmem_sz : ∀ x ∈ args, sizeOf x < sizeOf (RawBasisForm.app ⟨0, hc⟩ args) := fun x hx => by
        have := List.sizeOf_lt_of_mem hx; simp only [RawBasisForm.app.sizeOf_spec]; omega
      have hlen : args.length = 1 ∧ ∀ x ∈ args, x.wf = true := by
        simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq, raw_wfList_eq_all, List.all_eq_true] at hwf
        exact ⟨by simpa [deMorganBasis] using hwf.1, hwf.2⟩
      rcases hargs : args with _ | ⟨a, _ | ⟨_, _⟩⟩
      · have := hlen.1; rw [hargs] at this; simp at this
      · have hwa := hlen.2 a (hargs ▸ List.mem_cons_self)
        have hpa : deMorganOccCount 0 a ≤ 1 := by
          simpa [hargs, deMorganOccCount, deMorganOccCount.deMorganOccCountList] using hocc
        have hszA := hmem_sz a (hargs ▸ List.mem_cons_self)
        have iha := deMorgan_single_occ_unate a hwa hpa ρ
        have hsem : ∀ ρ', (RawBasisForm.app ⟨0, hc⟩ [a]).eval ρ' = !(a.eval ρ') := fun _ => rfl
        have hpol : deMorganPol 0 (RawBasisForm.app ⟨0, hc⟩ [a]) = !(deMorganPol 0 a) := rfl
        cases hp : deMorganPol 0 a
        · rw [prop_ite_pos (by simp [hpol, hp]), hsem, hsem]; rw [prop_ite_neg (by simp [hp])] at iha
          intro h1; cases hT : a.eval _ <;> [rfl; (have hF := iha hT; rw [hF] at h1; cases h1)]
        · rw [prop_ite_neg (by simp [hpol, hp]), hsem, hsem]; rw [prop_ite_pos (by simp [hp])] at iha
          intro h1; cases hF : a.eval _ <;> [rfl; (have hT := iha hF; rw [hT] at h1; cases h1)]
      · have := hlen.1; rw [hargs] at this; simp at this
  | .app ⟨1, hc⟩ args, hwf, hocc, ρ => by
      have hmem_sz : ∀ x ∈ args, sizeOf x < sizeOf (RawBasisForm.app ⟨1, hc⟩ args) := fun x hx => by
        have := List.sizeOf_lt_of_mem hx; simp only [RawBasisForm.app.sizeOf_spec]; omega
      have hlen : args.length = 2 ∧ ∀ x ∈ args, x.wf = true := by
        simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq, raw_wfList_eq_all, List.all_eq_true] at hwf
        exact ⟨by simpa [deMorganBasis] using hwf.1, hwf.2⟩
      rcases hargs : args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · have := hlen.1; rw [hargs] at this; simp at this
      · have := hlen.1; rw [hargs] at this; simp at this
      · have hwa := hlen.2 a (hargs ▸ List.mem_cons_self)
        have hwb := hlen.2 b (hargs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hsum : deMorganOccCount 0 a + deMorganOccCount 0 b ≤ 1 := by
          simpa [hargs, deMorganOccCount, deMorganOccCount.deMorganOccCountList] using hocc
        have hszA := hmem_sz a (hargs ▸ List.mem_cons_self)
        have hszB := hmem_sz b (hargs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact deMorgan_bin_unate (· && ·)
          (fun ha hb h => by rw [Bool.and_eq_true] at h ⊢; exact ⟨ha h.1, hb h.2⟩) a b _ _
          (fun h => eval_const_of_occCount_zero 0 a h _ _ (fun _ hu => by simp [hu]))
          (fun h => eval_const_of_occCount_zero 0 b h _ _ (fun _ hu => by simp [hu]))
          (fun ha => deMorgan_single_occ_unate a hwa ha ρ)
          (fun hb => deMorgan_single_occ_unate b hwb hb ρ) hsum
      · have := hlen.1; rw [hargs] at this; simp at this
  | .app ⟨c + 2, hc⟩ args, hwf, hocc, ρ => by
      have hc0 : c = 0 := by dsimp [deMorganBasis] at hc; omega
      have hmem_sz : ∀ x ∈ args, sizeOf x < sizeOf (RawBasisForm.app ⟨c + 2, hc⟩ args) := fun x hx => by
        have := List.sizeOf_lt_of_mem hx; simp only [RawBasisForm.app.sizeOf_spec]; omega
      have hlen : args.length = 2 ∧ ∀ x ∈ args, x.wf = true := by
        simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq, raw_wfList_eq_all, List.all_eq_true] at hwf
        exact ⟨by simpa [deMorganBasis, hc0] using hwf.1, hwf.2⟩
      rcases hargs : args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · have := hlen.1; rw [hargs] at this; simp at this
      · have := hlen.1; rw [hargs] at this; simp at this
      · have hwa := hlen.2 a (hargs ▸ List.mem_cons_self)
        have hwb := hlen.2 b (hargs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hsum : deMorganOccCount 0 a + deMorganOccCount 0 b ≤ 1 := by
          simpa [hargs, deMorganOccCount, deMorganOccCount.deMorganOccCountList] using hocc
        have hszA := hmem_sz a (hargs ▸ List.mem_cons_self)
        have hszB := hmem_sz b (hargs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hb0 := deMorgan_bin_unate (· || ·)
          (fun ha hb h => by rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2 <;>
            [exact (Bool.or_eq_true _ _).mpr (Or.inl (ha h1)); exact (Bool.or_eq_true _ _).mpr (Or.inr (hb h2))])
          a b _ _ (fun h => eval_const_of_occCount_zero 0 a h _ _ (fun _ hu => by simp [hu]))
          (fun h => eval_const_of_occCount_zero 0 b h _ _ (fun _ hu => by simp [hu]))
          (fun ha => deMorgan_single_occ_unate a hwa ha ρ)
          (fun hb => deMorgan_single_occ_unate b hwb hb ρ) hsum
        subst hc0; exact hb0
      · have := hlen.1; rw [hargs] at this; simp at this
termination_by r => sizeOf r
decreasing_by
  all_goals assumption

/-- Every `deMorganBasis` formula computing `x₀ ⊕ x₁` must contain at least `2` syntactic
occurrences of variable `0`. -/
theorem deMorgan_xor_requires_two_occ0 (g : BasisForm deMorganBasis)
    (hg : g.Computes 2 (fun a => xor (a 0) (a 1))) :
    2 ≤ deMorganOccCount 0 g.val := by
  by_contra hlt
  have hle : deMorganOccCount 0 g.val ≤ 1 := by omega
  let ρ₁ : Nat → Bool := fun _ => false
  let ρ₂ : Nat → Bool := fun u => decide (u = 1)
  have hu0 := deMorgan_single_occ_unate g.val g.property hle ρ₁
  have hu1 := deMorgan_single_occ_unate g.val g.property hle ρ₂
  have eTF : g.val.eval (fun u => if u = 0 then true else ρ₁ u) = true := by
    change g.eval _ = true; rw [hg.2]; rfl
  have eFF : g.val.eval (fun u => if u = 0 then false else ρ₁ u) = false := by
    change g.eval _ = false; rw [hg.2]; rfl
  have eFT : g.val.eval (fun u => if u = 0 then false else ρ₂ u) = true := by
    change g.eval _ = true; rw [hg.2]; rfl
  have eTT : g.val.eval (fun u => if u = 0 then true else ρ₂ u) = false := by
    change g.eval _ = false; rw [hg.2]; rfl
  cases hp : deMorganPol 0 g.val
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hu0
    have := hu0 eTF; rw [eFF] at this; cases this
  · simp only [hp, ↓reduceIte] at hu1
    have := hu1 eFT; rw [eTT] at this; cases this

/-- Linear-size iterated XOR chain in `xorAndOneBasis`: `x₀ ⊕ x₁ ⊕ ... ⊕ xₙ` (`formSize = 2*n + 1`). -/
def xorChain : Nat → BasisForm xorAndOneBasis
  | 0 => .var 0
  | n + 1 => .app ⟨0, by decide⟩ (fun i => if i.val = 0 then xorChain n else .var (n + 1))

private theorem formSizeList_ofFn2 {B : ConnectiveSig} (f : Fin 2 → RawBasisForm B) :
    RawBasisForm.formSizeList (List.ofFn f) = (f 0).formSize + (f 1).formSize := by
  simp [raw_formSizeList_eq_sum, List.ofFn_succ]

/-- `xorChain n` has exact size `2 * n + 1` in `xorAndOneBasis`. -/
theorem formSize_xorChain : ∀ n : Nat, (xorChain n).formSize = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
      dsimp only [xorChain, BasisForm.formSize, BasisForm.app, RawBasisForm.formSize]
      change 1 + RawBasisForm.formSizeList (List.ofFn fun i : Fin 2 =>
        (if i.val = 0 then xorChain n else .var (n + 1)).val) = 2 * (n + 1) + 1
      rw [formSizeList_ofFn2]
      change 1 + ((xorChain n).formSize + 1) = 2 * (n + 1) + 1
      rw [formSize_xorChain n]
      omega

/-- Naive homomorphic translation of `xorChain` into `deMorganBasis` using any binary gadget `g`. -/
def homXorToDeMorgan (g : BasisForm deMorganBasis) : Nat → BasisForm deMorganBasis
  | 0 => .var 0
  | n + 1 => g.subst (fun v => if v = 0 then homXorToDeMorgan g n else .var (n + 1))

private theorem occCount_subst_ge (u : Nat) (σ : Nat → RawBasisForm deMorganBasis) :
    ∀ g : RawBasisForm deMorganBasis,
      deMorganOccCount 0 g * deMorganOccCount u (σ 0) ≤ deMorganOccCount u (g.subst σ)
  | .var v => by
      dsimp only [deMorganOccCount, RawBasisForm.subst]
      split_ifs with hv <;> simp [hv]
  | .app _ args => by
      simp only [deMorganOccCount, deMorganOccCountList_eq_sum, RawBasisForm.subst,
        raw_substList_eq_map, List.map_map, Function.comp_def]
      let K := deMorganOccCount u (σ 0)
      suffices h : ∀ xs : List (RawBasisForm deMorganBasis),
          (∀ x ∈ xs, deMorganOccCount 0 x * K ≤ deMorganOccCount u (x.subst σ)) →
          (xs.map (deMorganOccCount 0)).sum * K ≤ (xs.map fun x => deMorganOccCount u (x.subst σ)).sum from
        h args fun x hx => occCount_subst_ge u σ x
      intro xs hxs; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]
          have h1 := hxs x (List.mem_cons_self ..); have h2 := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy); omega
termination_by g => sizeOf g
decreasing_by have := List.sizeOf_lt_of_mem hx; simp only [RawBasisForm.app.sizeOf_spec]; omega

/-- **Exponential Blowup of Naive Homomorphic Basis Translation (`naive_homomorphic_translation_exp_blowup`):**
In `xorAndOneBasis`, `xorChain n` has linear size `2 * n + 1`, whereas naive homomorphic
translation into `deMorganBasis` using **any** `{¬, ∧, ∨}` gadget `g` computing `⊕` suffers
exponential blowup `2 ^ n ≤ (homXorToDeMorgan g n).formSize`! -/
theorem naive_homomorphic_translation_exp_blowup (g : BasisForm deMorganBasis)
    (hg : g.Computes 2 (fun a => xor (a 0) (a 1))) (n : Nat) :
    (xorChain n).formSize = 2 * n + 1 ∧ 2 ^ n ≤ (homXorToDeMorgan g n).formSize := by
  refine ⟨formSize_xorChain n, ?_⟩
  have hocc : 2 ≤ deMorganOccCount 0 g.val := deMorgan_xor_requires_two_occ0 g hg
  have hge : 2 ^ n ≤ deMorganOccCount 0 (homXorToDeMorgan g n).val := by
    induction n with
    | zero => simp [homXorToDeMorgan, deMorganOccCount, BasisForm.var]
    | succ n ih =>
        dsimp only [homXorToDeMorgan, BasisForm.subst]
        have hmul := occCount_subst_ge 0
          (fun v => (if v = 0 then homXorToDeMorgan g n else .var (n + 1)).val) g.val
        simp only [↓reduceIte] at hmul
        have h2 : 2 * 2 ^ n ≤ deMorganOccCount 0 g.val *
            deMorganOccCount 0 (homXorToDeMorgan g n).val :=
          Nat.mul_le_mul hocc ih
        rw [Nat.pow_succ, Nat.mul_comm]; omega
  exact Nat.le_trans hge (deMorganOccCount_le_formSize 0 (homXorToDeMorgan g n).val)

/-! ## Section 3: Closed `DAGFrege` to Logarithmic-Depth `BForm` Compiler -/

section ClosedDAGToLogDepth

open PNP.FregeTreeAndDepth (BForm DAGBuilder dagFrege_sound getElem?_append_preserve)
open PNP.SpiraFormulaBalancing (dagOfTree dagOfTree_size dagMP dagMP_size dagIffMP dagIffMP_size
  dagIffMPR dagIffMPR_size dagIffRefl dagIffRefl_size dagIffSymm dagIffSymm_size
  dagIffTrans dagIffTrans_size dagProofCast dagProofCast_size dagCongNeg dagCongNeg_bounds
  dagCongAnd dagCongAnd_bounds dagCongOr dagCongOr_bounds dagCongImp dagCongImp_bounds)
open PNP.FregeTreeAndLogDepth (logDepthFrege_p_simulates_frege cnfToBalBForm
  bEval_cnfToBalBForm bDepth_cnfToBalBForm_le)

private def listMax1 {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun a x => max a (f x)) 1

private theorem one_le_listMax1 {α : Type} (f : α → Nat) (xs : List α) : 1 ≤ listMax1 f xs := by
  have aux : ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun a x => max a (f x)) init := by
    intro l; induction l with
    | nil => intro init; exact le_refl _
    | cons _ _ ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  exact aux xs 1

private theorem le_listMax1_mem {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ≤ listMax1 f xs :=
  foldl_max_mem f xs 1 hx

/-- Implication chain in `BForm` representing the soundness tautology of schematic rule `r`. -/
def ruleImpBForm {B : ConnectiveSig} (r : FregeRule B) : BForm :=
  r.prems.foldr (fun p acc => .imp (dyadicToBForm p) acc) (dyadicToBForm r.concl)

private theorem bEval_ruleImpBForm {B : ConnectiveSig} (ρ : Nat → Bool) (ps : List (BasisForm B))
    (q : BForm) : (ps.foldr (fun p acc => .imp (dyadicToBForm p) acc) q).bEval ρ = true ↔
      ((∀ p ∈ ps, (dyadicToBForm p).bEval ρ = true) → q.bEval ρ = true) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons, BForm.bEval, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons]
      rw [ih]
      constructor
      · intro h hmem
        rcases h with hp | hps
        · exact False.elim (by have := hmem p (Or.inl rfl); rw [this] at hp; cases hp)
        · exact hps fun x hx => hmem x (Or.inr hx)
      · intro h
        cases hp : (dyadicToBForm p).bEval ρ
        · exact Or.inl rfl
        · refine Or.inr fun hps => h fun x hx => ?_
          rcases hx with rfl | hx
          · exact hp
          · exact hps x hx

private theorem bSubst_foldr_imp {B : ConnectiveSig} (τ : Nat → BForm) (ps : List (BasisForm B)) (q : BForm) :
    bSubst τ (ps.foldr (fun p acc => .imp (dyadicToBForm p) acc) q) =
      ps.foldr (fun p acc => .imp (bSubst τ (dyadicToBForm p)) acc) (bSubst τ q) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, bSubst, ih]

private def ruleImplBFormProof {B : ConnectiveSig} {R : List (FregeRule B)}
    (hsound : ruleSetSound R) {r : FregeRule B} (hr : r ∈ R) : BDAGProof (ruleImpBForm r) :=
  dagOfTree (bFormComplete (ruleImpBForm r) fun ρ =>
    (bEval_ruleImpBForm ρ r.prems (dyadicToBForm r.concl)).mpr fun hp => by
      rw [bEval_dyadicToBForm]
      exact hsound r hr ρ fun p hpm => by rw [← bEval_dyadicToBForm]; exact hp p hpm)

private def maxRuleFormSize {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  listMax1 (fun r => max r.concl.formSize (listMax1 BasisForm.formSize r.prems)) R

private theorem maxRuleFormSize_ge {B : ConnectiveSig} (R : List (FregeRule B)) {r : FregeRule B}
    (hr : r ∈ R) : r.concl.formSize ≤ maxRuleFormSize R ∧ ∀ p ∈ r.prems, p.formSize ≤ maxRuleFormSize R := by
  have hm := le_listMax1_mem (fun r => max r.concl.formSize (listMax1 BasisForm.formSize r.prems)) hr
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun p hp =>
    Nat.le_trans (le_listMax1_mem BasisForm.formSize hp) (Nat.le_trans (Nat.le_max_right _ _) hm)⟩

private def maxRuleImpBSize {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  listMax1 (fun r => (ruleImpBForm r).bSize) R

private def maxRuleDagSize {B : ConnectiveSig} (R : List (FregeRule B)) (hsound : ruleSetSound R) :
    (l : List (FregeRule B)) → (∀ r ∈ l, r ∈ R) → Nat
  | [], _ => 1
  | r :: rs, h => max (ruleImplBFormProof hsound (h r List.mem_cons_self)).dagSize
      (maxRuleDagSize R hsound rs fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem maxRuleDagSize_mem {B : ConnectiveSig} (R : List (FregeRule B)) (hsound : ruleSetSound R) :
    ∀ (l : List (FregeRule B)) (hl : ∀ r ∈ l, r ∈ R) {r : FregeRule B} (hr : r ∈ l),
      (ruleImplBFormProof hsound (hl r hr)).dagSize ≤ maxRuleDagSize R hsound l hl
  | [], _, _, hr => False.elim (by cases hr)
  | _ :: tl, hl, r, hr => by
      dsimp only [maxRuleDagSize]
      rcases List.mem_cons.mp hr with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (maxRuleDagSize_mem R hsound tl _ htl) (Nat.le_max_right _ _)

private theorem foldr_imp_bSize_le {B : ConnectiveSig} (ps : List (BasisForm B)) (q : BForm) (m : Nat) :
    ((ps.drop m).foldr (fun p acc => .imp (dyadicToBForm p) acc) q).bSize ≤
      (ps.foldr (fun p acc => .imp (dyadicToBForm p) acc) q).bSize := by
  induction m generalizing ps with
  | zero => simp
  | succ m ih =>
      cases ps with
      | nil => simp
      | cons _ ps =>
          simp only [List.drop_succ_cons, List.foldr_cons, BForm.bSize]
          exact Nat.le_trans (ih ps) (by omega)

private abbrev listGet? {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

private abbrev bHas (b : DAGBuilder) (idx : Nat) (φ : BForm) : Prop :=
  b.steps[idx]?.map PNP.FregeTreeAndDepth.DAGStep.formula = some φ

private theorem bHas_to_map {b : DAGBuilder} {idx : Nat} {φ : BForm} (h : bHas b idx φ) :
    listGet? (b.steps.map PNP.FregeTreeAndDepth.DAGStep.formula) idx = some φ := by
  simpa [listGet?, bHas, List.getElem?_map] using h

private theorem bHas_of_map {b : DAGBuilder} {idx : Nat} {φ : BForm}
    (h : listGet? (b.steps.map PNP.FregeTreeAndDepth.DAGStep.formula) idx = some φ) : bHas b idx φ := by
  simpa [listGet?, bHas, List.getElem?_map] using h

private theorem bHas_append {s1 s2 : List PNP.FregeTreeAndDepth.DAGStep} {idx : Nat} {φ : BForm}
    (h : s1[idx]?.map PNP.FregeTreeAndDepth.DAGStep.formula = some φ) :
    (listGet? (s1 ++ s2) idx).map PNP.FregeTreeAndDepth.DAGStep.formula = some φ := by
  have hlt : idx < s1.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  simp only [listGet?]; rw [List.getElem?_append_left hlt]; exact h

private theorem bHas_appendProof_preserve (b : DAGBuilder) {ψ : BForm} (p : BDAGProof ψ)
    {k : Nat} {x : BForm} (hk : bHas b k x) : bHas (b.appendProof p).1 k x := by
  dsimp only [bHas, DAGBuilder.appendProof]; exact bHas_append hk

private theorem bHas_pushAx_preserve (b : DAGBuilder) (ax : PNP.FregeTreeAndDepth.FregeAxiom)
    {k : Nat} {x : BForm} (hk : bHas b k x) : bHas (b.pushAx ax).1 k x := by
  dsimp only [bHas, DAGBuilder.pushAx]; exact bHas_append hk

private theorem bHas_pushMP_preserve (b : DAGBuilder) (impIdx antIdx : Nat) (φ ψ : BForm)
    (h1 : bHas b impIdx (.imp φ ψ)) (h2 : bHas b antIdx φ)
    {k : Nat} {x : BForm} (hk : bHas b k x) :
    bHas (b.pushMP impIdx antIdx φ ψ (bHas_to_map h1) (bHas_to_map h2)).1 k x := by
  dsimp only [bHas, DAGBuilder.pushMP]; exact bHas_append hk

@[irreducible] private def bStepBridge (b : DAGBuilder) (idx : Nat) {φ ψ : BForm}
    (hidx : bHas b idx φ) (pImp : BDAGProof (.imp φ ψ)) :
    { r : DAGBuilder × Nat // bHas r.1 r.2 ψ ∧
      r.1.size = b.size + pImp.dagSize + ψ.bSize ∧
      ∀ k x, bHas b k x → bHas r.1 k x } :=
  let r1 := b.appendProof pImp
  have h1 : bHas r1.1 r1.2 (.imp φ ψ) := bHas_of_map (DAGBuilder.appendProof_getElem? b pImp)
  have h2 : bHas r1.1 idx φ := bHas_appendProof_preserve b pImp hidx
  let r2 := r1.1.pushMP r1.2 idx φ ψ (bHas_to_map h1) (bHas_to_map h2)
  ⟨r2, bHas_of_map (DAGBuilder.pushMP_getElem? _ _ _ _ _ (bHas_to_map h1) (bHas_to_map h2)), by
    have hsz := DAGBuilder.appendProof_size b pImp
    dsimp only [DAGBuilder.size] at hsz
    dsimp only [r2, DAGBuilder.pushMP, DAGBuilder.size]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      PNP.FregeTreeAndDepth.DAGStep.formula]
    rw [hsz],
    fun k x hk =>
    bHas_pushMP_preserve _ _ _ _ _ h1 h2 (bHas_appendProof_preserve b pImp hk)⟩

private theorem closed_subst_clamp_le {B : ConnectiveSig} {R : List (FregeRule B)} {φ : BasisForm B}
    (d : DAGFregeProof B R φ) {k : Nat} (hk : k < d.lines.length)
    {rIdx : Nat} {σ : Nat → BasisForm B} {ps : List Nat} (hjust : (d.lines[k]'hk).just = .rule rIdx σ ps)
    {r : FregeRule B} (hr : R[rIdx]? = some r) :
    ∀ v, (if r.occursIn v then σ v else (.var 0 : BasisForm B)).formSize ≤ d.dagSymbolSize := fun v => by
  have hmem_sz : ∀ {i : Nat} (hi : i < d.lines.length), (d.lines[i]'hi).formula.formSize ≤ d.dagSymbolSize :=
    fun hi => nat_le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  split_ifs with hocc
  · have hv := d.valid k hk
    dsimp only [DAGFregeLine.validAt] at hv
    simp only [List.getElem?_eq_getElem hk, hjust, hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
    simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at hocc
    rcases hocc with hc | ⟨p, hp_mem, hp_occ⟩
    · exact Nat.le_trans (BasisForm.formSize_occurs_var_le σ r.concl v hc) (heq ▸ hmem_sz hk)
    · obtain ⟨j, hj_mem, rfl⟩ := List.mem_iff_getElem.mp hp_mem
      have hj_ps : j < ps.length := hlen.symm ▸ hj_mem
      have hpk : ps[j] < k := hlt _ (List.getElem_mem hj_ps)
      have hp_lt : ps[j] < d.lines.length := Nat.lt_trans hpk hk
      have hzip : (ps[j], r.prems[j]) ∈ List.zip ps r.prems :=
        List.mem_iff_getElem.mpr ⟨j, by simp [List.length_zip, hlen, hj_mem], by simp [List.getElem_zip]⟩
      have hpc := hprems _ hzip
      rw [List.getElem?_eq_getElem hp_lt] at hpc
      dsimp only at hpc
      exact Nat.le_trans (BasisForm.formSize_occurs_var_le σ r.prems[j] v hp_occ)
        ((of_decide_eq_true hpc) ▸ hmem_sz hp_lt)
  · exact Nat.le_trans (d.lines[d.outIdx]'d.out_lt).formula.formSize_pos (hmem_sz d.out_lt)

private abbrev bSubM (B : ConnectiveSig) (W : Nat) : Nat :=
  40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)

private abbrev bSubF (B : ConnectiveSig) (R : List (FregeRule B)) (W : Nat) : Nat :=
  10000 * 9 ^ B.maxArity * (maxRuleFormSize R * W) ^ (8 + 2 * B.maxArity)

/-- Per-line symbol bound for compiling a closed `DAGFregeProof B R` into `BDAGProof`. -/
def lineBCompileBound (B : ConnectiveSig) (R : List (FregeRule B)) (hsound : ruleSetSound R) (W : Nat) : Nat :=
  (maxRulePrems R + 2) * (substHomBound B (maxRuleFormSize R) W +
    (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * bSubM B W + bSubF B R W + 20)

private def bPremStepSize (B : ConnectiveSig) (R : List (FregeRule B)) (W : Nat) : Nat :=
  substHomBound B (maxRuleFormSize R) W + maxRuleImpBSize R * bSubM B W + bSubF B R W + 20

private theorem bSub_hom_size_bound {B : ConnectiveSig} {R : List (FregeRule B)} {r : FregeRule B}
    (hr : r ∈ R) (σ' : Nat → BasisForm B) (W : Nat) (hW : 1 ≤ W) (hσ' : ∀ v, (σ' v).formSize ≤ W)
    {q : BasisForm B} (hq : q.formSize ≤ maxRuleFormSize R) :
    let τ' := fun v => dyadicToBForm (σ' v)
    (dagDyadicToBForm_subst_hom B σ' W hW hσ' q).1.dagSize ≤ substHomBound B (maxRuleFormSize R) W ∧
    6 * ((dyadicToBForm (q.subst σ')).bSize + (bSubst τ' (dyadicToBForm q)).bSize) + 6 ≤
      bSubF B R W + 6 := by
  intro τ'
  have hSr1 : 1 ≤ maxRuleFormSize R := one_le_listMax1 _ _
  have hhom : (dagDyadicToBForm_subst_hom B σ' W hW hσ' q).1.dagSize ≤
      substHomBound B (maxRuleFormSize R) W := by
    refine Nat.le_trans (dagDyadicToBForm_subst_hom B σ' W hW hσ' q).2 ?_
    dsimp only [substHomBound]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hq)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right W hq) _))
  have hSW_sub : (q.subst σ').formSize ≤ maxRuleFormSize R * W :=
    Nat.le_trans (BasisForm.formSize_subst_le σ' q W hW (fun v _ => hσ' v)) (Nat.mul_le_mul_right W hq)
  have hb1 : (dyadicToBForm (q.subst σ')).bSize ≤
      40 * 3 ^ B.maxArity * (maxRuleFormSize R * W) ^ (8 + 2 * B.maxArity) :=
    Nat.le_trans (dyadicToBForm_bounds _).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSW_sub _))
  have hb2 : (bSubst τ' (dyadicToBForm q)).bSize ≤
      1600 * 9 ^ B.maxArity * (maxRuleFormSize R * W) ^ (8 + 2 * B.maxArity) := by
    have hτ' : ∀ v, (τ' v).bSize ≤ 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) := fun v =>
      Nat.le_trans (dyadicToBForm_bounds (σ' v)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ' v) _))
    have hxs := Nat.le_trans (dyadicToBForm_bounds q).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
    refine Nat.le_trans (bSize_bSubst_le τ' _ hτ' _) (Nat.le_trans (Nat.mul_le_mul hxs (le_refl _)) ?_)
    have h9eq : 3 ^ B.maxArity * 3 ^ B.maxArity = 9 ^ B.maxArity := by rw [← Nat.mul_pow]
    rw [Nat.mul_pow, ← h9eq]; ring_nf; exact le_refl _
  have h39 : 3 ^ B.maxArity ≤ 9 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
  have h39P := Nat.mul_le_mul_right ((maxRuleFormSize R * W) ^ (8 + 2 * B.maxArity)) h39
  have := (maxRuleFormSize_ge R hr).1
  dsimp only [bSubF]; rw [Nat.mul_assoc] at hb1 hb2 ⊢; exact ⟨hhom, by omega⟩

private structure BPremState {B : ConnectiveSig} (R : List (FregeRule B))
    (r : FregeRule B) (σ' : Nat → BasisForm B) (W : Nat) (b0 : DAGBuilder) (m : Nat) where
  b : DAGBuilder
  impIdx : Nat
  hExt : ∀ k x, bHas b0 k x → bHas b k x
  hImp : bHas b impIdx (bSubst (fun v => dyadicToBForm (σ' v))
    ((r.prems.drop m).foldr (fun p acc => .imp (dyadicToBForm p) acc) (dyadicToBForm r.concl)))
  sz_le : b.size ≤ b0.size + m * bPremStepSize B R W

@[irreducible] private def bPremStepState {B : ConnectiveSig} (R : List (FregeRule B))
    (r : FregeRule B) (hr : r ∈ R) (σ' : Nat → BasisForm B) (W : Nat) (hW : 1 ≤ W)
    (hσ' : ∀ v, (σ' v).formSize ≤ W) (b0 : DAGBuilder)
    (hPrems : ∀ (i : Nat) (hi : i < r.prems.length), { idx : Nat //
      bHas b0 idx (dyadicToBForm ((r.prems[i]'hi).subst σ')) })
    (m : Nat) (hlt : m < r.prems.length) (st : BPremState R r σ' W b0 m) :
    BPremState R r σ' W b0 (m + 1) :=
  let τ' := fun v => dyadicToBForm (σ' v)
  let pm := r.prems[m]'hlt
  have hdrop : (r.prems.drop m).foldr (fun p acc => .imp (dyadicToBForm p) acc) (dyadicToBForm r.concl) =
      .imp (dyadicToBForm pm) ((r.prems.drop (m + 1)).foldr (fun p acc => .imp (dyadicToBForm p) acc)
        (dyadicToBForm r.concl)) := by
    rw [List.drop_eq_getElem_cons hlt]; rfl
  have hImp' : bHas st.b st.impIdx (.imp (bSubst τ' (dyadicToBForm pm))
      (bSubst τ' ((r.prems.drop (m + 1)).foldr (fun p acc => .imp (dyadicToBForm p) acc)
        (dyadicToBForm r.concl)))) := by
    have h0 := st.hImp; rw [hdrop, bSubst] at h0; exact h0
  let p0 := hPrems m hlt
  have hp0 : bHas st.b p0.1 (dyadicToBForm (pm.subst σ')) := st.hExt _ _ p0.2
  let hom := dagDyadicToBForm_subst_hom B σ' W hW hσ' pm
  let rBr := bStepBridge st.b p0.1 hp0 (dagIffMP hom.1)
  have hImp'' : bHas rBr.1.1 st.impIdx (.imp (bSubst τ' (dyadicToBForm pm))
      (bSubst τ' ((r.prems.drop (m + 1)).foldr (fun p acc => .imp (dyadicToBForm p) acc)
        (dyadicToBForm r.concl)))) := rBr.2.2.2 _ _ hImp'
  let rMP := rBr.1.1.pushMP st.impIdx rBr.1.2 _ _ (bHas_to_map hImp'') (bHas_to_map rBr.2.1)
  { b := rMP.1
    impIdx := rMP.2
    hExt := fun k x hk => bHas_pushMP_preserve _ _ _ _ _ hImp'' rBr.2.1 (rBr.2.2.2 _ _ (st.hExt _ _ hk))
    hImp := bHas_of_map (DAGBuilder.pushMP_getElem? _ _ _ _ _ (bHas_to_map hImp'') (bHas_to_map rBr.2.1))
    sz_le := by
      have hpm_le := (maxRuleFormSize_ge R hr).2 pm (List.getElem_mem hlt)
      obtain ⟨hhom, h6⟩ := bSub_hom_size_bound hr σ' W hW hσ' hpm_le
      have hIffSz := dagIffMP_size hom.1
      have hτ' : ∀ v, (τ' v).bSize ≤ bSubM B W := fun v => Nat.le_trans (dyadicToBForm_bounds (σ' v)).2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ' v) _))
      have hb3 : (bSubst τ' ((r.prems.drop (m + 1)).foldr (fun p acc => .imp (dyadicToBForm p) acc)
          (dyadicToBForm r.concl))).bSize ≤ maxRuleImpBSize R * bSubM B W :=
        Nat.le_trans (bSize_bSubst_le τ' (bSubM B W) hτ' _)
          (Nat.mul_le_mul_right (bSubM B W)
            (Nat.le_trans (foldr_imp_bSize_le r.prems (dyadicToBForm r.concl) (m + 1))
              (le_listMax1_mem (fun r => (ruleImpBForm r).bSize) hr)))
      have hrMP_sz : rMP.1.size = rBr.1.1.size + (bSubst τ' ((r.prems.drop (m + 1)).foldr
          (fun p acc => .imp (dyadicToBForm p) acc) (dyadicToBForm r.concl))).bSize := by
        dsimp only [rMP, DAGBuilder.pushMP, DAGBuilder.size]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          PNP.FregeTreeAndDepth.DAGStep.formula]
      have hrBr_sz := rBr.2.2.1
      have hOne : rMP.1.size ≤ st.b.size + bPremStepSize B R W := by
        rw [hrMP_sz, hrBr_sz]
        dsimp only [bPremStepSize, hom, τ'] at hhom h6 hIffSz hb3 ⊢
        omega
      have hPrev := st.sz_le; rw [Nat.add_mul, Nat.one_mul]; omega }

private def bPremLoop {B : ConnectiveSig} (R : List (FregeRule B))
    (r : FregeRule B) (hr : r ∈ R) (σ' : Nat → BasisForm B) (W : Nat) (hW : 1 ≤ W)
    (hσ' : ∀ v, (σ' v).formSize ≤ W) (b0 : DAGBuilder)
    (hPrems : ∀ (i : Nat) (hi : i < r.prems.length), { idx : Nat //
      bHas b0 idx (dyadicToBForm ((r.prems[i]'hi).subst σ')) })
    (st0 : BPremState R r σ' W b0 0) :
    ∀ (m : Nat), m ≤ r.prems.length → BPremState R r σ' W b0 m
  | 0, _ => st0
  | m + 1, hm =>
      bPremStepState R r hr σ' W hW hσ' b0 hPrems m hm
        (bPremLoop R r hr σ' W hW hσ' b0 hPrems st0 m (Nat.le_of_succ_le hm))

private structure BCompileAcc {B : ConnectiveSig} (R : List (FregeRule B))
    (dLines : List (DAGFregeLine B)) (W : Nat) (hsound : ruleSetSound R) (k : Nat) where
  b : DAGBuilder
  pos : (i : Nat) → i < k → { p : Nat // ∃ hk : i < dLines.length,
    bHas b p (dyadicToBForm (dLines[i]'hk).formula) }
  sz_le : b.size ≤ k * lineBCompileBound B R hsound W

private def bCompileStep {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {φ : BasisForm B} (d : DAGFregeProof B R φ) {k : Nat} (hk : k < d.lines.length)
    (acc : BCompileAcc R d.lines d.dagSymbolSize hsound k) :
    BCompileAcc R d.lines d.dagSymbolSize hsound (k + 1) :=
  let line := d.lines[k]'hk; have hv := d.valid k hk
  match hjust : line.just with
  | .hyp j => False.elim (by
      dsimp only [DAGFregeLine.validAt] at hv; rw [List.getElem?_eq_getElem hk] at hv
      dsimp only at hv; rw [hjust] at hv; simp at hv)
  | .rule rIdx σ ps =>
      have hri : rIdx < R.length := by
        dsimp only [DAGFregeLine.validAt] at hv; rw [List.getElem?_eq_getElem hk] at hv
        dsimp only at hv; rw [hjust] at hv; dsimp only at hv
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
      let r := R[rIdx]'hri; have hr : r ∈ R := List.getElem_mem hri
      have hv' : line.formula = r.concl.subst σ ∧ ps.length = r.prems.length ∧ (∀ p ∈ ps, p < k) ∧
          ((List.zip ps r.prems).all fun (p, prem) =>
            match d.lines[p]? with | some pf => decide (pf.formula = prem.subst σ) | none => false) = true := by
        dsimp only [DAGFregeLine.validAt] at hv
        have hjust' : (d.lines[k]'hk).just = .rule rIdx σ ps := hjust
        simp only [List.getElem?_eq_getElem hk, hjust', List.getElem?_eq_getElem hri,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
        exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, List.all_eq_true.mpr hv.2⟩
      let σ' : Nat → BasisForm B := fun v => if r.occursIn v then σ v else .var 0
      let τ' : Nat → BForm := fun v => dyadicToBForm (σ' v)
      have hclamp := subst_clamp_eq r σ
      let W := d.dagSymbolSize
      have hW : 1 ≤ W := Nat.le_trans (d.lines[d.outIdx]'d.out_lt).formula.formSize_pos
        (nat_le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem d.out_lt, rfl⟩))
      have hσ' : ∀ v, (σ' v).formSize ≤ W := closed_subst_clamp_le d hk hjust (List.getElem?_eq_getElem hri)
      let pRule := bDagProofSubst τ' (ruleImplBFormProof hsound hr)
      let r1 := acc.b.appendProof pRule
      have hr1_eq : bHas r1.1 r1.2 (bSubst τ' (ruleImpBForm r)) :=
        bHas_of_map (DAGBuilder.appendProof_getElem? acc.b pRule)
      have hExt1 : ∀ q x, bHas acc.b q x → bHas r1.1 q x := fun q x hq =>
        bHas_appendProof_preserve acc.b pRule hq
      have hPrems : ∀ (i : Nat) (hi : i < r.prems.length), { idx : Nat //
          bHas r1.1 idx (dyadicToBForm ((r.prems[i]'hi).subst σ')) } := fun i hi => by
        have hi_ps : i < ps.length := hv'.2.1.symm ▸ hi
        have hpk : ps[i] < k := hv'.2.2.1 _ (List.getElem_mem hi_ps)
        have hprev := acc.pos (ps[i]) hpk
        have hzip : (ps[i], r.prems[i]) ∈ List.zip ps r.prems :=
          List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, hv'.2.1, hi], by simp [List.getElem_zip]⟩
        have hpc := (List.all_eq_true.mp hv'.2.2.2) _ hzip; dsimp only at hpc
        rw [List.getElem?_eq_getElem hprev.2.1] at hpc
        have hfeq : (d.lines[ps[i]]'hprev.2.1).formula = (r.prems[i]'hi).subst σ' :=
          (of_decide_eq_true hpc).trans (hclamp.2 _ (List.getElem_mem hi)).symm
        exact ⟨hprev.1, hfeq ▸ hExt1 _ _ hprev.2.2⟩
      let st0 : BPremState R r σ' W r1.1 0 :=
        { b := r1.1, impIdx := r1.2, hExt := fun _ _ h => h, hImp := hr1_eq, sz_le := by simp }
      let stFin := bPremLoop R r hr σ' W hW hσ' r1.1 hPrems st0 r.prems.length (le_refl _)
      have hFin_eq : bHas stFin.b stFin.impIdx (bSubst τ' (dyadicToBForm r.concl)) := by
        have h := stFin.hImp; rw [List.drop_length, List.foldr_nil] at h; exact h
      let homC := dagDyadicToBForm_subst_hom B σ' W hW hσ' r.concl
      let rEnd := bStepBridge stFin.b stFin.impIdx hFin_eq (dagIffMPR homC.1)
      have hEnd_eq : bHas rEnd.1.1 rEnd.1.2 (dyadicToBForm line.formula) := by
        have hce : r.concl.subst σ' = line.formula := hclamp.1.trans hv'.1.symm
        exact hce ▸ rEnd.2.1
      { b := rEnd.1.1
        pos := fun i hi =>
          if hilt : i < k then
            let hp := acc.pos i hilt
            ⟨hp.1, hp.2.1, rEnd.2.2.2 _ _ (stFin.hExt _ _ (hExt1 _ _ hp.2.2))⟩
          else
            have hieq : i = k := by omega
            hieq ▸ ⟨rEnd.1.2, hk, hEnd_eq⟩
        sz_le := by
          have hr1_sz : r1.1.size = acc.b.size + pRule.dagSize := DAGBuilder.appendProof_size acc.b pRule
          have hτ' : ∀ v, (τ' v).bSize ≤ bSubM B W := fun v => Nat.le_trans (dyadicToBForm_bounds (σ' v)).2
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ' v) _))
          have hpRule_sz : pRule.dagSize ≤ maxRuleDagSize R hsound R (fun _ h => h) * bSubM B W :=
            Nat.le_trans (bDagProofSubst_size τ' (bSubM B W) hτ' _)
              (Nat.mul_le_mul_right (bSubM B W) (maxRuleDagSize_mem R hsound R (fun _ h => h) hr))
          have hprems_le : r.prems.length ≤ maxRulePrems R := le_maxRulePrems hr
          have hloop_sz : stFin.b.size ≤ r1.1.size + maxRulePrems R * bPremStepSize B R W :=
            Nat.le_trans stFin.sz_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hprems_le) _)
          obtain ⟨hhomC, h6C⟩ := bSub_hom_size_bound hr σ' W hW hσ' (maxRuleFormSize_ge R hr).1
          have hIffC := dagIffMPR_size homC.1
          have hEnd_sz := rEnd.2.2.1
          have hb_dy_c : (dyadicToBForm (r.concl.subst σ')).bSize ≤ bSubF B R W := by
            have hSr1 := one_le_listMax1 (fun x : FregeRule B =>
              max x.concl.formSize (listMax1 BasisForm.formSize x.prems)) R
            have hc_sub : (r.concl.subst σ').formSize ≤ maxRuleFormSize R * W :=
              Nat.le_trans (BasisForm.formSize_subst_le σ' r.concl W hW (fun v _ => hσ' v))
                (Nat.mul_le_mul_right W (maxRuleFormSize_ge R hr).1)
            have h1 := Nat.le_trans (dyadicToBForm_bounds _).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc_sub _))
            have h39 : 3 ^ B.maxArity ≤ 9 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
            have h39P := Nat.mul_le_mul_right ((maxRuleFormSize R * W) ^ (8 + 2 * B.maxArity)) h39
            dsimp only [bSubF]; rw [Nat.mul_assoc] at h1 ⊢; omega
          have hStepC : (dagIffMPR homC.1).dagSize + (dyadicToBForm (r.concl.subst σ')).bSize ≤
              substHomBound B (maxRuleFormSize R) W + bSubF B R W + 20 := by
            dsimp only [homC, τ'] at hIffC h6C ⊢; omega
          have h1step : pRule.dagSize + maxRulePrems R * bPremStepSize B R W +
              (dagIffMPR homC.1).dagSize + (dyadicToBForm (r.concl.subst σ')).bSize ≤
              lineBCompileBound B R hsound d.dagSymbolSize := by
            dsimp only [lineBCompileBound, bPremStepSize, W] at *
            have hSubLe : maxRuleDagSize R hsound R (fun _ h => h) * bSubM B d.dagSymbolSize ≤
                (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * bSubM B d.dagSymbolSize :=
              Nat.mul_le_mul_right (bSubM B d.dagSymbolSize) (Nat.le_add_right _ _)
            have hImpLe : maxRuleImpBSize R * bSubM B d.dagSymbolSize ≤
                (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * bSubM B d.dagSymbolSize :=
              Nat.mul_le_mul_right (bSubM B d.dagSymbolSize) (Nat.le_add_left _ _)
            have hPremMul : maxRulePrems R * (substHomBound B (maxRuleFormSize R) d.dagSymbolSize +
                  maxRuleImpBSize R * bSubM B d.dagSymbolSize + bSubF B R d.dagSymbolSize + 20) ≤
                maxRulePrems R * (substHomBound B (maxRuleFormSize R) d.dagSymbolSize +
                  (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) *
                    bSubM B d.dagSymbolSize + bSubF B R d.dagSymbolSize + 20) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]
            have h2x : 2 * (substHomBound B (maxRuleFormSize R) d.dagSymbolSize +
                  (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * bSubM B d.dagSymbolSize +
                  bSubF B R d.dagSymbolSize + 20) =
                2 * substHomBound B (maxRuleFormSize R) d.dagSymbolSize +
                2 * ((maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) *
                  bSubM B d.dagSymbolSize) +
                2 * bSubF B R d.dagSymbolSize + 40 := by ring
            omega
          have := acc.sz_le; dsimp only [W] at hloop_sz hEnd_sz h1step; rw [Nat.add_mul, Nat.one_mul]; omega }

private def bCompileLoop {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {φ : BasisForm B} (d : DAGFregeProof B R φ) :
    ∀ (k : Nat), k ≤ d.lines.length → BCompileAcc R d.lines d.dagSymbolSize hsound k
  | 0, _ =>
      ⟨DAGBuilder.empty, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        by simp [DAGBuilder.empty, DAGBuilder.size]⟩
  | k + 1, hk => bCompileStep hsound d hk (bCompileLoop hsound d k (Nat.le_of_succ_le hk))

/-- Constructively compile any closed `DAGFregeProof B R φ` into a `BDAGProof (dyadicToBForm φ)`
of polynomial symbol size in `d.dagSymbolSize` (for fixed `B, R`). -/
def compileClosedDAGToBForm {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {φ : BasisForm B} (d : DAGFregeProof B R φ) : BDAGProof (dyadicToBForm φ) :=
  let finAcc := bCompileLoop hsound d d.lines.length (le_refl _)
  let pOut := finAcc.pos d.outIdx d.out_lt
  let ψ := dyadicToBForm φ
  have hpOut : bHas finAcc.b pOut.1 ψ := by
    have := pOut.2.2; rwa [d.out_eq] at this
  let rT := finAcc.b.pushAx .axTop
  let rK := rT.1.pushAx (.axK ψ .top)
  have hT : bHas rK.1 rT.2 .top :=
    bHas_pushAx_preserve rT.1 (.axK ψ .top) (bHas_of_map (DAGBuilder.pushAx_getElem? finAcc.b .axTop))
  have hOut' : bHas rK.1 pOut.1 ψ :=
    bHas_pushAx_preserve rT.1 (.axK ψ .top) (bHas_pushAx_preserve finAcc.b .axTop hpOut)
  have hK : bHas rK.1 rK.2 (.imp ψ (.imp .top ψ)) :=
    bHas_of_map (DAGBuilder.pushAx_getElem? rT.1 (.axK ψ .top))
  let rM1 := rK.1.pushMP rK.2 pOut.1 ψ (.imp .top ψ) (bHas_to_map hK) (bHas_to_map hOut')
  have hM1 : bHas rM1.1 rM1.2 (.imp .top ψ) :=
    bHas_of_map (DAGBuilder.pushMP_getElem? _ _ _ _ _ (bHas_to_map hK) (bHas_to_map hOut'))
  have hT' : bHas rM1.1 rT.2 .top := bHas_pushMP_preserve _ _ _ _ _ hK hOut' hT
  let rM2 := rM1.1.pushMP rM1.2 rT.2 .top ψ (bHas_to_map hM1) (bHas_to_map hT')
  have hne : rM2.1.steps ≠ [] := by dsimp only [rM2, DAGBuilder.pushMP]; simp
  have hlast : (rM2.1.steps.getLast hne).formula = ψ := by
    dsimp only [rM2, DAGBuilder.pushMP]
    simp [List.getLast_append_singleton, PNP.FregeTreeAndDepth.DAGStep.formula]
  rM2.1.toProof hne hlast

/-- Polynomial size bound for `compileClosedDAGToBForm`: `O(d.dagSymbolSize * lineBCompileBound)`. -/
theorem compileClosedDAGToBForm_size {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {φ : BasisForm B} (d : DAGFregeProof B R φ) :
    (compileClosedDAGToBForm hsound d).dagSize ≤
      d.dagSymbolSize * lineBCompileBound B R hsound d.dagSymbolSize + 4 * (dyadicToBForm φ).bSize + 6 := by
  dsimp only [compileClosedDAGToBForm, PNP.FregeTreeAndDepth.DAGBuilder.toProof,
    PNP.FregeTreeAndDepth.DAGFregeProof.dagSize, PNP.FregeTreeAndDepth.DAGFregeProof.lines]
  have hlin : d.lines.length ≤ d.dagSymbolSize := d.dagLines_le_dagSymbolSize
  have hacc := (bCompileLoop hsound d d.lines.length (le_refl _)).sz_le
  simp only [DAGBuilder.pushAx, DAGBuilder.pushMP, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, PNP.FregeTreeAndDepth.DAGStep.formula, PNP.FregeTreeAndDepth.FregeAxiom.formula,
    BForm.bSize] at hacc ⊢
  change (bCompileLoop hsound d d.lines.length (le_refl _)).b.size + 1 +
      ((dyadicToBForm φ).bSize + (1 + (dyadicToBForm φ).bSize + 1) + 1) +
      (1 + (dyadicToBForm φ).bSize + 1) + (dyadicToBForm φ).bSize ≤ _
  have := Nat.mul_le_mul_right (lineBCompileBound B R hsound d.dagSymbolSize) hlin
  omega

/-- Every closed `DAGFregeProof B R φ` constructively yields a logarithmic-depth `BDAGProof (dyadicToBForm φ)`
of polynomial symbol size. -/
theorem logDepthBForm_p_simulates_frege {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {φ : BasisForm B} (d : DAGFregeProof B R φ) :
    ∃ π : BDAGProof (dyadicToBForm φ),
      π.dagSize ≤ 2 * 10 ^ 11 * ((compileClosedDAGToBForm hsound d).dagSize + 1) ^ 10 ∧
      π.dagMaxDepth ≤ max (dyadicToBForm φ).bDepth
        (13 * Nat.log2 ((compileClosedDAGToBForm hsound d).dagSize + 1) + 145) + 40 :=
  (logDepthFrege_p_simulates_frege (compileClosedDAGToBForm hsound d)).2.2.1

end ClosedDAGToLogDepth

/-! ## Section 4: Reckhow's Basis Independence Theorem & `CNFProofSystem` P-Equivalence -/

section ReckhowBasisIndependenceMain

open PNP.FregeTreeAndDepth (BForm FregeAxiom bSize_balAnd_le dagFrege_sound)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance bSize_spiraBalance_le
  bDepth_spiraBalance_le dagOfTree dagOfTree_size dagMP dagMP_size dagIffMP dagIffMP_size
  dagIffSymm dagIffSymm_size dagIffTrans dagIffTrans_size dagIffRefl dagIffRefl_size
  dagCongNeg dagCongNeg_bounds dagCongAnd dagCongAnd_bounds dagCongOr dagCongOr_bounds
  dagCongImp dagCongImp_bounds frege_proves_spiraBalance_iff frege_proves_spiraBalance_iff_size)
open PNP.FregeTreeAndLogDepth (logDepthFrege_p_simulates_frege cnfToBalBForm clauseToBalBForm
  litToBForm balOr bEval_cnfToBalBForm bDepth_cnfToBalBForm_le)
open PNP.PigeonholeTreeResolution (CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize)

/-- Two `CNFProofSystem`s are polynomially equivalent (`≡_p`) when each `p`-simulates the other. -/
def CNFPEquiv (S T : CNFProofSystem) : Prop :=
  PSimulates S T ∧ PSimulates T S

/-- Direct homomorphic translation from canonical binary `BForm` formulas into arbitrary basis `B`
using derived connective bundle `ops : BasisOps B`. -/
def homBForm {B : ConnectiveSig} (ops : BasisOps B) : BForm → BasisForm B
  | .var v => .var v
  | .bot => ops.botF
  | .top => ops.topF
  | .neg φ => ops.neg (homBForm ops φ)
  | .and φ ψ => ops.and (homBForm ops φ) (homBForm ops ψ)
  | .or φ ψ => ops.or (homBForm ops φ) (homBForm ops ψ)
  | .imp φ ψ => ops.imp (homBForm ops φ) (homBForm ops ψ)

/-- Semantic evaluation of `homBForm ops φ` agrees identically with `φ.bEval ρ`. -/
@[simp] theorem eval_homBForm {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool) :
    ∀ φ : BForm, (homBForm ops φ).eval ρ = φ.bEval ρ
  | .var _ => rfl
  | .bot => BasisOps.eval_bot ops ρ
  | .top => BasisOps.eval_top ops ρ
  | .neg φ => by simp [homBForm, BForm.bEval, eval_homBForm ops ρ φ]
  | .and φ ψ => by simp [homBForm, BForm.bEval, eval_homBForm ops ρ φ, eval_homBForm ops ρ ψ]
  | .or φ ψ => by simp [homBForm, BForm.bEval, eval_homBForm ops ρ φ, eval_homBForm ops ρ ψ]
  | .imp φ ψ => by simp [homBForm, BForm.bEval, eval_homBForm ops ρ φ, eval_homBForm ops ρ ψ]

private theorem one_le_maxOpSize {B : ConnectiveSig} (ops : BasisOps B) : 1 ≤ ops.maxOpSize := by
  have h1 := ops.botF.formSize_pos
  have h2 : ops.botF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
  exact Nat.le_trans h1 h2

/-- Exponential-in-depth / linear-in-size upper bound on homomorphic translation:
`(homBForm ops φ).formSize ≤ ops.maxOpSize ^ (φ.bDepth + 1) * φ.bSize`.
When `φ` is Spira- or Bonet–Buss-balanced (`φ.bDepth = O(log S)`), this is polynomial in `S`. -/
theorem formSize_homBForm_le {B : ConnectiveSig} (ops : BasisOps B) :
    ∀ φ : BForm, (homBForm ops φ).formSize ≤ ops.maxOpSize ^ (φ.bDepth + 1) * φ.bSize
  | .var _ => by
      simp only [homBForm, BasisForm.formSize, BForm.bDepth, BForm.bSize, Nat.zero_add,
        Nat.pow_one, Nat.mul_one]
      exact one_le_maxOpSize ops
  | .bot => by
      have hle : ops.botF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
      simpa [homBForm, BForm.bDepth, BForm.bSize] using hle
  | .top => by
      have hle : ops.topF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
      simpa [homBForm, BForm.bDepth, BForm.bSize] using hle
  | .neg φ => by
      have ih := formSize_homBForm_le ops φ
      have hn := BasisOps.formSize_neg_le ops (homBForm ops φ)
      have hmul := Nat.mul_le_mul_left ops.maxOpSize ih
      have hstep : ops.maxOpSize * (ops.maxOpSize ^ (φ.bDepth + 1) * φ.bSize) ≤
          ops.maxOpSize ^ ((BForm.neg φ).bDepth + 1) * (BForm.neg φ).bSize := by
        dsimp only [BForm.bDepth, BForm.bSize]
        rw [Nat.mul_left_comm ops.maxOpSize (ops.maxOpSize ^ (φ.bDepth + 1)) φ.bSize,
          ← Nat.mul_assoc, ← Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
      exact Nat.le_trans hn (Nat.le_trans hmul hstep)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := one_le_maxOpSize ops
      have ih1 := formSize_homBForm_le ops φ
      have ih2 := formSize_homBForm_le ops ψ
      have hpow1 : ops.maxOpSize ^ (φ.bDepth + 1) ≤
          ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1) :=
        Nat.pow_le_pow_right h1 (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
      have hpow2 : ops.maxOpSize ^ (ψ.bDepth + 1) ≤
          ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1) :=
        Nat.pow_le_pow_right h1 (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
      have hsum : (homBForm ops φ).formSize + (homBForm ops ψ).formSize ≤
          ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1) * (φ.bSize + ψ.bSize) := by
        have ha := Nat.le_trans ih1 (Nat.mul_le_mul_right φ.bSize hpow1)
        have hb := Nat.le_trans ih2 (Nat.mul_le_mul_right ψ.bSize hpow2)
        rw [Nat.mul_add]; exact Nat.add_le_add ha hb
      have hbin : ∀ tmpl : BasisForm B, tmpl.formSize ≤ ops.maxOpSize →
          (tmpl.subst (fun v => if v = 0 then homBForm ops φ else homBForm ops ψ)).formSize ≤
            ops.maxOpSize * (ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1) * (φ.bSize + ψ.bSize)) :=
        fun tmpl htmpl => Nat.le_trans (BasisOps.formSize_bin_le ops htmpl _ _)
          (Nat.mul_le_mul_left ops.maxOpSize hsum)
      have hfinish : ops.maxOpSize * (ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1) * (φ.bSize + ψ.bSize)) ≤
          ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1 + 1) * (φ.bSize + ψ.bSize + 1) := by
        rw [Nat.mul_left_comm ops.maxOpSize (ops.maxOpSize ^ (max φ.bDepth ψ.bDepth + 1)) (φ.bSize + ψ.bSize),
          ← Nat.mul_assoc, ← Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
      first
      | exact Nat.le_trans (hbin ops.andF (by dsimp only [BasisOps.maxOpSize]; omega)) hfinish
      | exact Nat.le_trans (hbin ops.orF (by dsimp only [BasisOps.maxOpSize]; omega)) hfinish
      | exact Nat.le_trans (hbin ops.impF (by dsimp only [BasisOps.maxOpSize]; omega)) hfinish

/-- Polynomial bound for exponentiating any base `c ≥ 1` to `C₁ * Nat.log2 M + C₂`. -/
theorem pow_log2_poly (c C₁ C₂ M : Nat) (hM : 1 ≤ M) :
    c ^ (C₁ * Nat.log2 M + C₂) ≤
      2 ^ (C₂ * (Nat.log2 c + 1)) * M ^ (C₁ * (Nat.log2 c + 1)) := by
  by_cases hc : c = 0
  · subst hc
    by_cases he : C₁ * Nat.log2 M + C₂ = 0
    · simp only [he, Nat.pow_zero]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    · rw [Nat.zero_pow (Nat.pos_of_ne_zero he)]; exact Nat.zero_le _
  · have hc_le : c ≤ 2 ^ (Nat.log2 c + 1) := Nat.le_of_lt Nat.lt_log2_self
    have hlogM : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le (by omega)
    calc c ^ (C₁ * Nat.log2 M + C₂)
        ≤ (2 ^ (Nat.log2 c + 1)) ^ (C₁ * Nat.log2 M + C₂) := Nat.pow_le_pow_left hc_le _
      _ = (2 ^ (C₁ * Nat.log2 M + C₂)) ^ (Nat.log2 c + 1) := by
          rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ = ((2 ^ Nat.log2 M) ^ C₁ * 2 ^ C₂) ^ (Nat.log2 c + 1) := by
          rw [Nat.pow_add (2 : Nat), ← Nat.pow_mul (2 : Nat), Nat.mul_comm C₁ _, Nat.pow_mul (2 : Nat)]
      _ ≤ (M ^ C₁ * 2 ^ C₂) ^ (Nat.log2 c + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlogM C₁)) _
      _ = 2 ^ (C₂ * (Nat.log2 c + 1)) * M ^ (C₁ * (Nat.log2 c + 1)) := by
          rw [Nat.mul_pow, Nat.mul_comm ((M ^ C₁) ^ (Nat.log2 c + 1)) _, ← Nat.pow_mul, ← Nat.pow_mul]

/-- Check that every propositional variable occurring in a `BForm` has index `≥ 3` (disjoint
from dummy variable `0` possibly occurring in `ops.botF` / `ops.topF`). -/
def bVarsGe3 : BForm → Bool
  | .var v => decide (3 ≤ v)
  | .bot | .top => true
  | .neg φ => bVarsGe3 φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => bVarsGe3 φ && bVarsGe3 ψ

/-- When all variables in `ψ` have index `≥ 3`, substituting `v ↦ if v < 3 then .var v else
homBForm ops (args v)` commutes with `homBForm ops`. -/
theorem homBForm_bSubst_ge3 {B : ConnectiveSig} (ops : BasisOps B) (args : Nat → BForm) :
    ∀ (ψ : BForm), bVarsGe3 ψ = true →
      (homBForm ops ψ).subst (fun v => if v < 3 then .var v else homBForm ops (args v)) =
        homBForm ops (bSubst args ψ)
  | .var v, hv => by
      dsimp only [bVarsGe3] at hv; rw [decide_eq_true_eq] at hv
      have hn : ¬ (v < 3) := by omega
      dsimp only [homBForm, bSubst]; rw [BasisForm.subst_var_at]; simp only [hn, ↓reduceIte]
  | .bot, _ => BasisOps.subst_bot ops rfl
  | .top, _ => BasisOps.subst_top ops rfl
  | .neg a, ha => by
      dsimp only [bVarsGe3] at ha
      simp only [homBForm, bSubst, BasisOps.subst_neg, homBForm_bSubst_ge3 ops args a ha]
  | .and a b, hab => by
      simp only [bVarsGe3, Bool.and_eq_true] at hab
      simp only [homBForm, bSubst, BasisOps.subst_and,
        homBForm_bSubst_ge3 ops args a hab.1, homBForm_bSubst_ge3 ops args b hab.2]
  | .or a b, hab => by
      simp only [bVarsGe3, Bool.and_eq_true] at hab
      simp only [homBForm, bSubst, BasisOps.subst_or,
        homBForm_bSubst_ge3 ops args a hab.1, homBForm_bSubst_ge3 ops args b hab.2]
  | .imp a b, hab => by
      simp only [bVarsGe3, Bool.and_eq_true] at hab
      simp only [homBForm, bSubst, BasisOps.subst_imp,
        homBForm_bSubst_ge3 ops args a hab.1, homBForm_bSubst_ge3 ops args b hab.2]

/-- The 13 finite schematic axiom templates for `FregeAxiom`, encoded using variables `≥ 3`. -/
def axiomTemplate (i : Fin 13) : BForm :=
  let x3 := BForm.var 3
  let x4 := BForm.var 4
  let x5 := BForm.var 5
  match i.val with
  | 0 => .imp x3 (.imp x4 x3)
  | 1 => .imp (.imp x3 (.imp x4 x5)) (.imp (.imp x3 x4) (.imp x3 x5))
  | 2 => .top
  | 3 => .imp .bot x3
  | 4 => .imp (.imp x3 .bot) (.neg x3)
  | 5 => .imp (.neg x3) (.imp x3 .bot)
  | 6 => .imp (.neg (.neg x3)) x3
  | 7 => .imp x3 (.imp x4 (.and x3 x4))
  | 8 => .imp (.and x3 x4) x3
  | 9 => .imp (.and x3 x4) x4
  | 10 => .imp x3 (.or x3 x4)
  | 11 => .imp x4 (.or x3 x4)
  | _ => .imp (.imp x3 x5) (.imp (.imp x4 x5) (.imp (.or x3 x4) x5))

private theorem axiomTemplate_varsGe3 (i : Fin 13) : bVarsGe3 (axiomTemplate i) = true := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [axiomTemplate, bVarsGe3]
  | _ + 13 => exact False.elim (by omega)

private theorem axiomTemplate_taut (i : Fin 13) (ρ : Nat → Bool) :
    (axiomTemplate i).bEval ρ = true := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [axiomTemplate, BForm.bEval]
      cases ρ 3 <;> cases ρ 4 <;> rfl
  | 2 => rfl
  | 1 | 12 =>
      simp only [axiomTemplate, BForm.bEval]
      cases ρ 3 <;> cases ρ 4 <;> cases ρ 5 <;> rfl
  | _ + 13 => exact False.elim (by omega)

/-- Template index `0..12` for a `FregeAxiom` constructor. -/
def axiomIdx : FregeAxiom → Fin 13
  | .axK _ _ => ⟨0, by decide⟩
  | .axS _ _ _ => ⟨1, by decide⟩
  | .axTop => ⟨2, by decide⟩
  | .axBotE _ => ⟨3, by decide⟩
  | .axNegI _ => ⟨4, by decide⟩
  | .axNegE _ => ⟨5, by decide⟩
  | .axDNE _ => ⟨6, by decide⟩
  | .axAndI _ _ => ⟨7, by decide⟩
  | .axAndEL _ _ => ⟨8, by decide⟩
  | .axAndER _ _ => ⟨9, by decide⟩
  | .axOrIL _ _ => ⟨10, by decide⟩
  | .axOrIR _ _ => ⟨11, by decide⟩
  | .axOrE _ _ _ => ⟨12, by decide⟩

/-- Parameter assignment mapping schematic variables `3, 4, 5` to the subformulas of `a`. -/
def axiomArgs : FregeAxiom → Nat → BForm
  | .axK φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axS φ ψ χ, v => if v = 3 then φ else if v = 4 then ψ else if v = 5 then χ else .bot
  | .axTop, _ => .bot
  | .axBotE φ, v => if v = 3 then φ else .bot
  | .axNegI φ, v => if v = 3 then φ else .bot
  | .axNegE φ, v => if v = 3 then φ else .bot
  | .axDNE φ, v => if v = 3 then φ else .bot
  | .axAndI φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axAndEL φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axAndER φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axOrIL φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axOrIR φ ψ, v => if v = 3 then φ else if v = 4 then ψ else .bot
  | .axOrE φ ψ χ, v => if v = 3 then φ else if v = 4 then ψ else if v = 5 then χ else .bot

private theorem bSubst_axiomTemplate_eq (a : FregeAxiom) :
    bSubst (axiomArgs a) (axiomTemplate (axiomIdx a)) = a.formula := by
  cases a <;> rfl

private theorem axiomArgs_bounds (a : FregeAxiom) (v : Nat) :
    (axiomArgs a v).bSize ≤ a.formula.bSize ∧ (axiomArgs a v).bDepth ≤ a.formula.bDepth := by
  cases a with
  | axTop => simp [axiomArgs, FregeAxiom.formula, BForm.bSize, BForm.bDepth]
  | _ =>
      dsimp only [axiomArgs, FregeAxiom.formula]
      split_ifs <;> simp only [BForm.bSize, BForm.bDepth] <;> exact ⟨by omega, by omega⟩

private def basisAxProof {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (i : Fin 13) :
    DAGFregeProof B R (homBForm ops (axiomTemplate i)) :=
  DAGFregeDeriv.treeToDAG (treeDerivOfEntails kk [] _ (fun ρ _ => by
    rw [eval_homBForm]; exact axiomTemplate_taut i ρ))

private def basisMaxAxSymAux {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : (k : Nat) → k ≤ 13 → Nat
  | 0, _ => 1
  | k + 1, hk => max (basisAxProof kk ⟨k, hk⟩).dagSymbolSize
      (basisMaxAxSymAux kk k (Nat.le_of_succ_le hk))

/-- Uniform constant bounding the symbol size of all 13 finite axiom template derivations and
Modus Ponens inside `(B, R)` relative to `kk`. -/
def basisCompileConst {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : Nat :=
  max (basisMaxAxSymAux kk 13 (le_refl _)) kk.mp.treeSymbolSize

private theorem basisAxProof_sym_le {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (i : Fin 13) :
    (basisAxProof kk i).dagSymbolSize ≤ basisCompileConst kk := by
  have aux : ∀ (m : Nat) (hm : m ≤ 13) (j : Fin 13), j.val < m →
      (basisAxProof kk j).dagSymbolSize ≤ basisMaxAxSymAux kk m hm := by
    intro m; induction m with
    | zero => intro _ j hj; exact False.elim (Nat.not_lt_zero _ hj)
    | succ m ih =>
        intro hm j hj
        dsimp only [basisMaxAxSymAux]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjeq
        · exact Nat.le_trans (ih (Nat.le_of_succ_le hm) j hlt) (Nat.le_max_right _ _)
        · have heq : j = ⟨m, hm⟩ := Fin.ext hjeq
          rw [heq]; exact Nat.le_max_left _ _
  exact Nat.le_trans (aux 13 (le_refl _) i i.isLt) (Nat.le_max_left _ _)

private theorem one_le_basisCompileConst {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) : 1 ≤ basisCompileConst kk := by
  have aux : 1 ≤ basisMaxAxSymAux kk 0 (Nat.zero_le _) := le_refl 1
  have mono : ∀ (m : Nat) (hm : m ≤ 13), 1 ≤ basisMaxAxSymAux kk m hm := by
    intro m; induction m with
    | zero => intro _; exact le_refl 1
    | succ m ih => intro hm; exact Nat.le_trans (ih _) (Nat.le_max_right _ _)
  exact Nat.le_trans (mono 13 (le_refl _)) (Nat.le_max_left _ _)

private structure BasisCompileAcc {B : ConnectiveSig} (R : List (FregeRule B))
    (ops : BasisOps B) (steps : List PNP.FregeTreeAndDepth.DAGStep) (k : Nat) (S_step : Nat) where
  state : DAGState B R []
  posMap : List Nat
  pos_len : posMap.length = k
  pos_spec : ∀ (q : Nat) (hq : q < k),
    let p := posMap[q]'(pos_len ▸ hq)
    p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) =
        (steps[q]?).map (fun s => homBForm ops s.formula)
  sym_le : linesSymbolSize state.lines ≤ k * S_step

private def compileBStep {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) {k : Nat} (hk : k < π.steps.length)
    (acc : BasisCompileAcc R ops π.steps k
      (basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))) :
    BasisCompileAcc R ops π.steps (k + 1)
      (basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize)) :=
  let step := π.steps[k]'hk
  let M := ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize
  have h1op : 1 ≤ ops.maxOpSize := one_le_maxOpSize ops
  have h1sz : 1 ≤ π.dagSize := Nat.le_trans (π.steps[k]'hk).formula.bSize_pos (π.line_bSize_le_dagSize hk)
  have h1M : 1 ≤ M := Nat.mul_pos (Nat.pow_pos h1op) h1sz
  match hst : step with
  | .ax a =>
      let τ : Nat → BasisForm B := fun v => if v < 3 then .var v else homBForm ops (axiomArgs a v)
      let i := axiomIdx a
      let dInst := (basisAxProof kk i).subst τ
      let gr := graftOnto acc.state dInst (fun _ hj => False.elim (by simp at hj))
      have hExt := gr.1.ext
      have hconcl : (homBForm ops (axiomTemplate i)).subst τ = homBForm ops step.formula := by
        rw [homBForm_bSubst_ge3 ops (axiomArgs a) _ (axiomTemplate_varsGe3 i),
          bSubst_axiomTemplate_eq a, hst]; rfl
      { state := gr.1.state
        posMap := acc.posMap ++ [gr.1.outIdx]
        pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          if hlt : q < k then
            rw [List.getElem_append_left (by rw [acc.pos_len]; exact hlt)]
            have hp := acc.pos_spec q hlt
            exact ⟨Nat.lt_of_lt_of_le hp.1 gr.1.len_ge, by
              rw [hExt _ hp.1]; exact hp.2⟩
          else
            have hqk : q = k := by omega
            subst hqk
            rw [getElem_append_singleton_at acc.posMap gr.1.outIdx q acc.pos_len]
            refine ⟨gr.1.out_lt, ?_⟩
            rw [gr.1.out_eq, List.getElem?_eq_getElem hk, hconcl]; rfl
        sym_le := by
          have hτ : ∀ v, (τ v).formSize ≤ M := fun v => by
            dsimp only [τ]
            split_ifs
            · exact h1M
            · have hbd := axiomArgs_bounds a v
              have hd : a.formula.bDepth ≤ π.dagMaxDepth := by
                have hbd0 := π.bDepth_le_dagMaxDepth hk
                change step.formula.bDepth ≤ π.dagMaxDepth at hbd0
                rw [hst] at hbd0; exact hbd0
              have hs : a.formula.bSize ≤ π.dagSize := by
                have hbs0 := π.line_bSize_le_dagSize hk
                change step.formula.bSize ≤ π.dagSize at hbs0
                rw [hst] at hbs0; exact hbs0
              have hpow := Nat.pow_le_pow_right h1op (Nat.add_le_add_right (Nat.le_trans hbd.2 hd) 1)
              exact Nat.le_trans (formSize_homBForm_le ops (axiomArgs a v))
                (Nat.mul_le_mul hpow (Nat.le_trans hbd.1 hs))
          have hsub := DAGFregeDeriv.dagSymbolSize_subst_le τ M h1M hτ (basisAxProof kk i)
          have hax := basisAxProof_sym_le kk i
          have hmul : dInst.dagSymbolSize ≤ basisCompileConst kk * M :=
            Nat.le_trans hsub (Nat.mul_le_mul_right M hax)
          have hgr := gr.2.2; have heq := gr.1.sym_eq; have hacc := acc.sym_le
          dsimp only [M] at hmul
          rw [Nat.add_mul, Nat.one_mul]; omega }
  | .mp i j concl =>
      have hv : step.isValid ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula) = true :=
        π.valid k hk
      have hvalid_props : ∃ ant : BForm, i < k ∧ j < k ∧
          (π.steps[i]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some (.imp ant concl) ∧
          (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant := by
        rw [hst] at hv
        dsimp only [PNP.FregeTreeAndDepth.DAGStep.isValid] at hv
        split at hv
        · rename_i ant c ant' hi hj
          simp only [decide_eq_true_eq] at hv; obtain ⟨rfl, rfl⟩ := hv
          have hil : i < ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          have hjl : j < ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
          rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hil hjl
          rw [List.getElem?_map, List.getElem?_take_of_lt hil] at hi
          rw [List.getElem?_map, List.getElem?_take_of_lt hjl] at hj
          exact ⟨ant, hil, hjl, hi, hj⟩
        · cases hv
      match hsi : π.steps[i]? with
      | none => False.elim (by obtain ⟨_, _, _, hi, _⟩ := hvalid_props; rw [hsi] at hi; cases hi)
      | some stepI =>
          match hfi : stepI.formula with
          | .imp ant concl' =>
              have hconcl_eq : concl' = concl ∧ i < k ∧ j < k ∧
                  (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant := by
                obtain ⟨ant₀, hik, hjk, hi, hj⟩ := hvalid_props
                rw [hsi] at hi; simp only [Option.map_some, Option.some.injEq, hfi, BForm.imp.injEq] at hi
                obtain ⟨rfl, rfl⟩ := hi; exact ⟨rfl, hik, hjk, hj⟩
              have hce : concl' = concl := hconcl_eq.1
              have hik : i < k := hconcl_eq.2.1
              have hjk : j < k := hconcl_eq.2.2.1
              have hj_eq : (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant :=
                hconcl_eq.2.2.2
              let τ : Nat → BasisForm B := fun v => if v = 0 then homBForm ops ant else homBForm ops concl
              let dInst := (DAGFregeDeriv.treeToDAG kk.mp).subst τ
              let gr := graftOnto acc.state dInst (fun idx hj =>
                match idx with
                | 0 =>
                    let hp := acc.pos_spec j hjk
                    ⟨acc.posMap[j]'(by rw [acc.pos_len]; exact hjk), hp.1, by
                      have hmap : Option.map (fun s => homBForm ops s.formula) π.steps[j]? =
                          Option.map (homBForm ops)
                            (π.steps[j]?.map PNP.FregeTreeAndDepth.DAGStep.formula) := by
                        cases π.steps[j]? <;> rfl
                      have h1 := hp.2; rw [hmap, hj_eq] at h1
                      simpa [BasisForm.subst_var_at, τ] using h1⟩
                | 1 =>
                    let hp := acc.pos_spec i hik
                    ⟨acc.posMap[i]'(by rw [acc.pos_len]; exact hik), hp.1, by
                      have h1 := hp.2; rw [hsi] at h1
                      simp only [Option.map_some] at h1
                      simpa [BasisOps.subst_imp, BasisForm.subst_var_at, τ, homBForm, hfi, hce] using h1⟩
                | _ + 2 => False.elim (by simp at hj))
              { state := gr.1.state
                posMap := acc.posMap ++ [gr.1.outIdx]
                pos_len := by simp [acc.pos_len]
                pos_spec := fun q hq => by
                  if hlt : q < k then
                    rw [List.getElem_append_left (by rw [acc.pos_len]; exact hlt)]
                    have hp := acc.pos_spec q hlt
                    exact ⟨Nat.lt_of_lt_of_le hp.1 gr.1.len_ge, by
                      rw [gr.1.ext _ hp.1]; exact hp.2⟩
                  else
                    have hqk : q = k := by omega
                    subst hqk
                    rw [getElem_append_singleton_at acc.posMap gr.1.outIdx q acc.pos_len]
                    refine ⟨gr.1.out_lt, ?_⟩
                    have hout := gr.1.out_eq
                    have hc_eq : (BasisForm.var 1 : BasisForm B).subst τ = homBForm ops step.formula := by
                      rw [hst]; simp [BasisForm.subst_var_at, τ, PNP.FregeTreeAndDepth.DAGStep.formula]
                    rw [hout, hc_eq, List.getElem?_eq_getElem hk]; rfl
                sym_le := by
                  have hik : i < π.steps.length := Nat.lt_trans hconcl_eq.2.1 hk
                  have hi_dep : (BForm.imp ant concl).bDepth ≤ π.dagMaxDepth := by
                    have h1 := π.bDepth_le_dagMaxDepth hik
                    rw [List.getElem?_eq_getElem hik] at hsi; cases hsi
                    rwa [hfi, hconcl_eq.1] at h1
                  have hi_sz : (BForm.imp ant concl).bSize ≤ π.dagSize := by
                    have h1 := π.line_bSize_le_dagSize hik
                    rw [List.getElem?_eq_getElem hik] at hsi; cases hsi
                    rwa [hfi, hconcl_eq.1] at h1
                  have hτ : ∀ v, (τ v).formSize ≤ M := fun v => by
                    dsimp only [τ]
                    split_ifs
                    · have hbd : ant.bDepth ≤ π.dagMaxDepth := by
                        dsimp only [BForm.bDepth] at hi_dep; omega
                      have hbs : ant.bSize ≤ π.dagSize := by
                        dsimp only [BForm.bSize] at hi_sz; omega
                      exact Nat.le_trans (formSize_homBForm_le ops ant)
                        (Nat.mul_le_mul (Nat.pow_le_pow_right h1op (Nat.add_le_add_right hbd 1)) hbs)
                    · have hbd : concl.bDepth ≤ π.dagMaxDepth := by
                        dsimp only [BForm.bDepth] at hi_dep; omega
                      have hbs : concl.bSize ≤ π.dagSize := by
                        dsimp only [BForm.bSize] at hi_sz; omega
                      exact Nat.le_trans (formSize_homBForm_le ops concl)
                        (Nat.mul_le_mul (Nat.pow_le_pow_right h1op (Nat.add_le_add_right hbd 1)) hbs)
                  have hsub := DAGFregeDeriv.dagSymbolSize_subst_le τ M h1M hτ (DAGFregeDeriv.treeToDAG kk.mp)
                  rw [DAGFregeDeriv.treeToDAG_dagSymbolSize] at hsub
                  have hmp : kk.mp.treeSymbolSize ≤ basisCompileConst kk := by
                    dsimp only [basisCompileConst]; exact Nat.le_max_right _ _
                  have hmul : dInst.dagSymbolSize ≤ basisCompileConst kk * M :=
                    Nat.le_trans hsub (Nat.mul_le_mul_right M hmp)
                  have hgr := gr.2.2; have heq := gr.1.sym_eq; have hacc := acc.sym_le
                  dsimp only [M] at hmul
                  rw [Nat.add_mul, Nat.one_mul]; omega }
          | .var _ | .bot | .top | .neg _ | .and _ _ | .or _ _ =>
              False.elim (by
                obtain ⟨ant₀, _, _, hi, _⟩ := hvalid_props
                rw [hsi] at hi; simp only [Option.map_some, Option.some.injEq] at hi
                rw [hfi] at hi; cases hi)

private def compileBLoop {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    (k : Nat) → k ≤ π.steps.length →
      BasisCompileAcc R ops π.steps k
        (basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))
  | 0, _ =>
      { state := DAGState.empty B R []
        posMap := []
        pos_len := rfl
        pos_spec := fun _ hq => False.elim (Nat.not_lt_zero _ hq)
        sym_le := by simp [DAGState.empty, linesSymbolSize] }
  | k + 1, hk =>
      compileBStep ops kk π hk (compileBLoop ops kk π k (Nat.le_of_succ_le hk))

/-- Constructively compile any `BDAGProof φ` into a `DAGFregeProof B R (homBForm ops φ)`
over arbitrary basis `(B, R)` with `ops : BasisOps B` and `kk : KalmarKernel B R ops`. -/
def compileBProofToBasis {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    DAGFregeProof B R (homBForm ops φ) :=
  let finAcc := compileBLoop ops kk π π.steps.length (le_refl _)
  have hne : 0 < π.steps.length := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons _ _ => exact Nat.succ_pos _
  let lastIdx := π.steps.length - 1
  have hlast_lt : lastIdx < π.steps.length := Nat.sub_lt hne Nat.zero_lt_one
  have hspec := finAcc.pos_spec lastIdx hlast_lt
  let outIdx := finAcc.posMap[lastIdx]'(by rw [finAcc.pos_len]; exact hlast_lt)
  { lines := finAcc.state.lines
    outIdx := outIdx
    out_lt := hspec.1
    valid := finAcc.state.valid
    out_eq := by
      have hp1 : outIdx < finAcc.state.lines.length := hspec.1
      have hp2 : (finAcc.state.lines[outIdx]?).map (fun l => l.formula) =
          (π.steps[lastIdx]?).map (fun s => homBForm ops s.formula) := hspec.2
      rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hlast_lt] at hp2
      have hlast_eq : (π.steps[lastIdx]'hlast_lt).formula = φ := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.concl_eq
      simp only [Option.map_some, Option.some.injEq] at hp2
      rw [hp2, hlast_eq] }

/-- Symbol-size bound for `compileBProofToBasis`: quadratic in `π.dagSize` and linear in
`ops.maxOpSize ^ (π.dagMaxDepth + 1)` (hence polynomial whenever `π.dagMaxDepth = O(log |π|)`). -/
theorem compileBProofToBasis_size {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    (compileBProofToBasis ops kk π).dagSymbolSize ≤
      basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize ^ 2) := by
  have hfin := (compileBLoop ops kk π π.steps.length (le_refl _)).sym_le
  have hlen : π.steps.length ≤ π.dagSize := π.length_le_dagSize
  dsimp only [compileBProofToBasis, DAGFregeDeriv.dagSymbolSize]
  refine Nat.le_trans hfin ?_
  calc π.steps.length * (basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))
      ≤ π.dagSize * (basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize)) :=
        Nat.mul_le_mul_right _ hlen
    _ = basisCompileConst kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize ^ 2) := by
        rw [Nat.pow_two]; ring

/-- Spira-balanced basis translation of a `B₁`-formula into `B₂`. -/
def spiraBasisTranslate {B₁ B₂ : ConnectiveSig} (ops₂ : BasisOps B₂) (φ : BasisForm B₁) :
    BasisForm B₂ :=
  homBForm ops₂ (spiraBalance (dyadicToBForm φ))

/-- `spiraBasisTranslate` preserves Boolean evaluation identically on all assignments `ρ`. -/
@[simp] theorem eval_spiraBasisTranslate {B₁ B₂ : ConnectiveSig} (ops₂ : BasisOps B₂)
    (φ : BasisForm B₁) (ρ : Nat → Bool) :
    (spiraBasisTranslate ops₂ φ).eval ρ = φ.eval ρ := by
  dsimp only [spiraBasisTranslate]
  rw [eval_homBForm, bEval_spiraBalance, bEval_dyadicToBForm]

private theorem log2_le_of_le_mul_pow {X C A M : Nat} (hM : 1 ≤ M) (hX : X ≤ C * M ^ A) :
    Nat.log2 X ≤ A * Nat.log2 M + Nat.log2 (C + 1) + A := by
  have hmono : Nat.log2 X ≤ Nat.log2 (C * M ^ A + 1) := nat_log2_mono (Nat.le_trans hX (Nat.le_succ _))
  have hlt1 : C + 1 < 2 ^ (Nat.log2 (C + 1) + 1) := Nat.lt_log2_self
  have hlt2 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  have hp2 : M ^ A ≤ (2 ^ (Nat.log2 M + 1)) ^ A := Nat.pow_le_pow_left (Nat.le_of_lt hlt2) A
  rw [← Nat.pow_mul, Nat.mul_comm (Nat.log2 M + 1) A] at hp2
  have h1M : 1 ≤ M ^ A := Nat.pow_pos (by omega)
  have hlt : C * M ^ A + 1 < 2 ^ (A * Nat.log2 M + Nat.log2 (C + 1) + A + 1) := by
    have hmul : (C + 1) * M ^ A < 2 ^ (Nat.log2 (C + 1) + 1) * 2 ^ (A * (Nat.log2 M + 1)) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 h1M) (Nat.mul_le_mul_left _ hp2)
    have hpow : 2 ^ (Nat.log2 (C + 1) + 1) * 2 ^ (A * (Nat.log2 M + 1)) =
        2 ^ (A * Nat.log2 M + Nat.log2 (C + 1) + A + 1) := by
      rw [← Nat.pow_add]; congr 1; ring
    have hcm : C * M ^ A + 1 ≤ (C + 1) * M ^ A := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_le_of_lt hcm (hpow ▸ hmul)
  have hlog := (Nat.log2_lt (by omega)).mpr hlt
  omega

/-- Polynomial size bound for `spiraBasisTranslate`: translating any `B₁`-formula into `B₂` via
Spira balancing incurs only polynomial size blowup in `φ.formSize`. -/
private def spiraTrA1 (B₁ : ConnectiveSig) : Nat := 8 + 2 * B₁.maxArity

private def spiraTrK1 (B₁ : ConnectiveSig) : Nat := 40 * 3 ^ B₁.maxArity

private def spiraTrLc (B₁ : ConnectiveSig) : Nat := Nat.log2 (spiraTrK1 B₁ + 3) + spiraTrA1 B₁

private theorem spiraBasisTranslate_pack (c2 N e1 c1 e2 : Nat) :
    (c2 * N ^ e1) * (c1 * N ^ e2) = c1 * c2 * N ^ (e1 + e2) := by
  rw [Nat.pow_add]; ac_rfl

/-- Polynomial symbol-size bound for the Spira-balanced cross-basis formula translation
`spiraBasisTranslate`: `(spiraBasisTranslate ops₂ φ).formSize ≤ C * (φ.formSize + 1) ^ E`. -/
theorem formSize_spiraBasisTranslate_le {B₁ B₂ : ConnectiveSig} (ops₂ : BasisOps B₂) :
    ∃ C E : Nat, ∀ φ : BasisForm B₁,
      (spiraBasisTranslate ops₂ φ).formSize ≤ C * (φ.formSize + 1) ^ E := by
  let e₂ := Nat.log2 ops₂.maxOpSize + 1
  let C₁ := 6 * (spiraTrK1 B₁ + 1) ^ 4 * 2 ^ ((6 * spiraTrLc B₁ + 5) * e₂)
  let E₁ := 6 * spiraTrA1 B₁ * e₂ + 4 * spiraTrA1 B₁
  refine ⟨C₁, E₁, fun φ => ?_⟩
  have h1op := one_le_maxOpSize ops₂
  have hφ1 : 1 ≤ φ.formSize := φ.formSize_pos
  have hdy := dyadicToBForm_bounds φ
  have hsp_sz := bSize_spiraBalance_le (dyadicToBForm φ)
  have hsp_d := bDepth_spiraBalance_le (dyadicToBForm φ)
  have hhom := formSize_homBForm_le ops₂ (spiraBalance (dyadicToBForm φ))
  have hp1 : 1 ≤ (φ.formSize + 1) ^ spiraTrA1 B₁ := Nat.pow_pos (by omega)
  have hdy_mul : spiraTrK1 B₁ * φ.formSize ^ spiraTrA1 B₁ ≤
      spiraTrK1 B₁ * (φ.formSize + 1) ^ spiraTrA1 B₁ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hdy1 : (dyadicToBForm φ).bSize + 1 ≤ (spiraTrK1 B₁ + 1) * (φ.formSize + 1) ^ spiraTrA1 B₁ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.le_trans hdy.2 hdy_mul) hp1
  have hdy2 : (dyadicToBForm φ).bSize + 2 ≤ (spiraTrK1 B₁ + 2) * (φ.formSize + 1) ^ spiraTrA1 B₁ := by
    rw [Nat.add_mul]
    have hp2 : 2 ≤ 2 * (φ.formSize + 1) ^ spiraTrA1 B₁ := by omega
    exact Nat.add_le_add (Nat.le_trans hdy.2 hdy_mul) hp2
  have hlog_dy : Nat.log2 ((dyadicToBForm φ).bSize + 2) ≤
      spiraTrA1 B₁ * Nat.log2 (φ.formSize + 1) + spiraTrLc B₁ := by
    have h0 := log2_le_of_le_mul_pow (by omega : 1 ≤ φ.formSize + 1) hdy2
    have hK3 : spiraTrK1 B₁ + 2 + 1 = spiraTrK1 B₁ + 3 := rfl
    change Nat.log2 ((dyadicToBForm φ).bSize + 2) ≤
      spiraTrA1 B₁ * Nat.log2 (φ.formSize + 1) + (Nat.log2 (spiraTrK1 B₁ + 3) + spiraTrA1 B₁)
    rw [← hK3]; omega
  have hdep_le : (spiraBalance (dyadicToBForm φ)).bDepth + 1 ≤
      6 * spiraTrA1 B₁ * Nat.log2 (φ.formSize + 1) + (6 * spiraTrLc B₁ + 5) := by
    have hmul6 : 6 * (spiraTrA1 B₁ * Nat.log2 (φ.formSize + 1)) =
        6 * spiraTrA1 B₁ * Nat.log2 (φ.formSize + 1) := (Nat.mul_assoc _ _ _).symm
    omega
  have hpowM : ops₂.maxOpSize ^ ((spiraBalance (dyadicToBForm φ)).bDepth + 1) ≤
      2 ^ ((6 * spiraTrLc B₁ + 5) * e₂) * (φ.formSize + 1) ^ (6 * spiraTrA1 B₁ * e₂) := by
    have hmono := Nat.pow_le_pow_right h1op hdep_le
    exact Nat.le_trans hmono
      (pow_log2_poly ops₂.maxOpSize (6 * spiraTrA1 B₁) (6 * spiraTrLc B₁ + 5) (φ.formSize + 1) (by omega))
  have hsp_sz' : (spiraBalance (dyadicToBForm φ)).bSize ≤
      6 * (spiraTrK1 B₁ + 1) ^ 4 * (φ.formSize + 1) ^ (4 * spiraTrA1 B₁) := by
    have h4 := Nat.pow_le_pow_left hdy1 4
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (spiraTrA1 B₁) 4] at h4
    have hmul := Nat.mul_le_mul_left 6 h4
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans hsp_sz hmul
  dsimp only [spiraBasisTranslate, C₁, E₁]
  refine Nat.le_trans hhom (Nat.le_trans (Nat.mul_le_mul hpowM hsp_sz') (le_of_eq ?_))
  exact spiraBasisTranslate_pack _ (φ.formSize + 1) (6 * spiraTrA1 B₁ * e₂)
    (6 * (spiraTrK1 B₁ + 1) ^ 4) (4 * spiraTrA1 B₁)

private def lineCompilePolyConst (B : ConnectiveSig) (R : List (FregeRule B))
    (hsound : ruleSetSound R) : Nat :=
  let Sr := maxRuleFormSize R
  let E := 13 + 2 * B.maxArity
  let C_hom := (10 ^ 10 * 4 ^ B.maxArity) ^ Sr * (10 ^ 18 * 4 ^ (4 * B.maxArity) * Sr ^ E)
  let C_m := 40 * 3 ^ B.maxArity
  let C_f := 10000 * 9 ^ B.maxArity * Sr ^ E
  (maxRulePrems R + 2) *
    (C_hom + (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * C_m + C_f + 20)

private theorem lineBCompileBound_le_poly {B : ConnectiveSig} {R : List (FregeRule B)}
    (hsound : ruleSetSound R) {W : Nat} (hW : 1 ≤ W) :
    lineBCompileBound B R hsound W ≤ lineCompilePolyConst B R hsound * (W + 1) ^ (13 + 2 * B.maxArity) := by
  let Sr := maxRuleFormSize R
  let E := 13 + 2 * B.maxArity
  have hSr1 : 1 ≤ Sr := one_le_listMax1 _ R
  have hW1 : W ≤ W + 1 := Nat.le_succ W
  have hP1 : 1 ≤ (W + 1) ^ E := Nat.pow_pos (by omega)
  have hsub : substHomBound B Sr W ≤
      ((10 ^ 10 * 4 ^ B.maxArity) ^ Sr * (10 ^ 18 * 4 ^ (4 * B.maxArity) * Sr ^ E)) * (W + 1) ^ E := by
    dsimp only [substHomBound]
    have hp : (Sr * W) ^ E ≤ (Sr * (W + 1)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left Sr hW1) E
    rw [Nat.mul_pow Sr W E] at hp
    have hmul := Nat.mul_le_mul_left (10 ^ 18 * 4 ^ (4 * B.maxArity)) hp
    have hmul2 := Nat.mul_le_mul_left ((10 ^ 10 * 4 ^ B.maxArity) ^ Sr) hmul
    have hmp : (Sr * W) ^ (13 + 2 * B.maxArity) = Sr ^ E * W ^ E := Nat.mul_pow Sr W E
    rw [hmp]
    refine Nat.le_trans hmul2 (le_of_eq ?_)
    have heq1 : (10 ^ 10 * 4 ^ B.maxArity) ^ Sr * (10 ^ 18 * 4 ^ (4 * B.maxArity) * (Sr * (W + 1)) ^ E) =
        (10 ^ 10 * 4 ^ B.maxArity) ^ Sr * (10 ^ 18 * 4 ^ (4 * B.maxArity) * (Sr ^ E * (W + 1) ^ E)) := by
      rw [Nat.mul_pow Sr (W + 1) E]
    rw [heq1]; ac_rfl
  have hm : bSubM B W ≤ 40 * 3 ^ B.maxArity * (W + 1) ^ E := by
    dsimp only [bSubM]
    have hpw : W ^ (8 + 2 * B.maxArity) ≤ (W + 1) ^ E :=
      Nat.le_trans (Nat.pow_le_pow_left hW1 _) (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega))
    exact Nat.mul_le_mul_left _ hpw
  have hf : bSubF B R W ≤ 10000 * 9 ^ B.maxArity * Sr ^ E * (W + 1) ^ E := by
    dsimp only [bSubF]
    have hpw0 : (Sr * W) ^ (8 + 2 * B.maxArity) ≤ (Sr * (W + 1)) ^ E :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left Sr hW1) _)
        (Nat.pow_le_pow_right (Nat.mul_pos hSr1 (by omega)) (by dsimp only [E]; omega))
    have hpw1 : (Sr * (W + 1)) ^ E = Sr ^ E * (W + 1) ^ E := Nat.mul_pow Sr (W + 1) E
    rw [hpw1] at hpw0
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpw0) (le_of_eq (by ring))
  have hm_mul := Nat.mul_le_mul_left (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) hm
  have h20 : 20 ≤ 20 * (W + 1) ^ E := by omega
  have hsum : substHomBound B Sr W +
        (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * bSubM B W + bSubF B R W + 20 ≤
      (((10 ^ 10 * 4 ^ B.maxArity) ^ Sr * (10 ^ 18 * 4 ^ (4 * B.maxArity) * Sr ^ E)) +
        (maxRuleDagSize R hsound R (fun _ h => h) + maxRuleImpBSize R) * (40 * 3 ^ B.maxArity) +
        10000 * 9 ^ B.maxArity * Sr ^ E + 20) * (W + 1) ^ E := by
    have hr := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsub hm_mul) hf) h20
    refine Nat.le_trans hr (le_of_eq ?_); ring
  dsimp only [lineBCompileBound, lineCompilePolyConst]
  refine Nat.le_trans (Nat.mul_le_mul_left (maxRulePrems R + 2) hsum) (le_of_eq ?_)
  dsimp only [Sr, E]; ring

private theorem compileClosedDAGToBForm_poly {B : ConnectiveSig} {R : List (FregeRule B)}
    (hsound : ruleSetSound R) {φ : BasisForm B} (d : DAGFregeProof B R φ) :
    (compileClosedDAGToBForm hsound d).dagSize + 2 ≤
      (lineCompilePolyConst B R hsound + 160 * 3 ^ B.maxArity + 8) *
        (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := by
  have hmem : (d.lines[d.outIdx]'d.out_lt).formula.formSize ≤ d.dagSymbolSize :=
    nat_le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem d.out_lt, rfl⟩)
  have hW : 1 ≤ d.dagSymbolSize :=
    Nat.le_trans (d.lines[d.outIdx]'d.out_lt).formula.formSize_pos hmem
  have hφ_le : φ.formSize ≤ d.dagSymbolSize := by
    have heq := congrArg BasisForm.formSize d.out_eq; omega
  have hsz := compileClosedDAGToBForm_size hsound d
  have hl := lineBCompileBound_le_poly hsound hW
  have hmul : d.dagSymbolSize * lineBCompileBound B R hsound d.dagSymbolSize ≤
      lineCompilePolyConst B R hsound * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := by
    have h1 := Nat.mul_le_mul (Nat.le_succ d.dagSymbolSize) hl
    have heq1 :
        (d.dagSymbolSize + 1) * (lineCompilePolyConst B R hsound * (d.dagSymbolSize + 1) ^ (13 + 2 * B.maxArity)) =
        lineCompilePolyConst B R hsound * ((d.dagSymbolSize + 1) ^ (13 + 2 * B.maxArity) * (d.dagSymbolSize + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d.dagSymbolSize + 1) (lineCompilePolyConst B R hsound),
        Nat.mul_assoc, Nat.mul_comm (d.dagSymbolSize + 1) ((d.dagSymbolSize + 1) ^ (13 + 2 * B.maxArity))]
    refine Nat.le_trans h1 (le_of_eq ?_)
    rw [heq1, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.add_right_comm 13 (2 * B.maxArity) 1]
  have hdy := dyadicToBForm_bounds φ
  have hdy_pow : (dyadicToBForm φ).bSize ≤
      40 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := by
    have hp := Nat.pow_le_pow_left (Nat.le_trans hφ_le (Nat.le_succ _)) (8 + 2 * B.maxArity)
    have hp2 := Nat.pow_le_pow_right (by omega : 1 ≤ d.dagSymbolSize + 1)
      (show 8 + 2 * B.maxArity ≤ 14 + 2 * B.maxArity by omega)
    exact Nat.le_trans hdy.2 (Nat.mul_le_mul_left _ (Nat.le_trans hp hp2))
  have hp1 : 1 ≤ (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := Nat.pow_pos (by omega)
  have h8 : 8 ≤ 8 * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := Nat.le_mul_of_pos_right 8 hp1
  have h68 : (compileClosedDAGToBForm hsound d).dagSize + 2 ≤
      d.dagSymbolSize * lineBCompileBound B R hsound d.dagSymbolSize + 4 * (dyadicToBForm φ).bSize + 8 := by
    exact Nat.add_le_add_right hsz 2
  have h4 : 4 * (dyadicToBForm φ).bSize ≤
      160 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := by
    have h1 := Nat.mul_le_mul_left 4 hdy_pow
    have h2 : 4 * (40 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity)) =
        160 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ (14 + 2 * B.maxArity) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 4 * 40 = 160 by decide]
    exact h2 ▸ h1
  have hsum := Nat.add_le_add (Nat.add_le_add hmul h4) h8
  refine Nat.le_trans h68 (Nat.le_trans hsum (le_of_eq ?_))
  rw [← Nat.add_mul, ← Nat.add_mul]

private theorem reckhow_dep_arith {L E X C D : Nat}
    (hlog : L ≤ E * X + C) (hd : D ≤ 60 * L + 820) :
    D + 1 ≤ 60 * E * X + (60 * C + 821) := by
  have h1 : 60 * (E * X) = 60 * E * X := (Nat.mul_assoc 60 E X).symm
  omega

private theorem reckhow_fin_mul (K A N1 B N2 : Nat) :
    K * ((A * N1) * (B * N2)) = K * A * B * (N1 * N2) := by
  ring

private theorem reckhow_fin_le {tot K M1 D1 C1 E1 N C2 E2 : Nat}
    (h1 : tot ≤ K * (M1 * D1)) (h2 : M1 ≤ C1 * N ^ E1) (h3 : D1 ≤ C2 * N ^ E2) :
    tot ≤ K * C1 * C2 * N ^ (E1 + E2) := by
  refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul h2 h3)) (le_of_eq ?_))
  rw [reckhow_fin_mul, Nat.pow_add]

private def rkBasCcd (B₁ : ConnectiveSig) (R₁ : List (FregeRule B₁)) (hsound₁ : ruleSetSound R₁) : Nat :=
  lineCompilePolyConst B₁ R₁ hsound₁ + 160 * 3 ^ B₁.maxArity + 8

private def rkBasEcd (B₁ : ConnectiveSig) : Nat := 14 + 2 * B₁.maxArity

private def rkBasCbb (B₁ : ConnectiveSig) (R₁ : List (FregeRule B₁)) (hsound₁ : ruleSetSound R₁) : Nat :=
  2 * 10 ^ 115 * rkBasCcd B₁ R₁ hsound₁ ^ 40

private def rkBasEbb (B₁ : ConnectiveSig) : Nat := 40 * rkBasEcd B₁

private def rkBasLc (B₁ : ConnectiveSig) (R₁ : List (FregeRule B₁)) (hsound₁ : ruleSetSound R₁) : Nat :=
  Nat.log2 (rkBasCcd B₁ R₁ hsound₁ + 1) + rkBasEcd B₁

private def rkBasCpow {B₂ : ConnectiveSig} (B₁ : ConnectiveSig) (R₁ : List (FregeRule B₁))
    (hsound₁ : ruleSetSound R₁) (ops₂ : BasisOps B₂) : Nat :=
  2 ^ ((60 * rkBasLc B₁ R₁ hsound₁ + 821) * (Nat.log2 ops₂.maxOpSize + 1))

private def rkBasEpow {B₂ : ConnectiveSig} (B₁ : ConnectiveSig) (ops₂ : BasisOps B₂) : Nat :=
  60 * rkBasEcd B₁ * (Nat.log2 ops₂.maxOpSize + 1)

/-- Constructive (choice-free) Reckhow Basis Independence Theorem relative to `ops₂` and `kk₂`:
any closed `DAGFregeProof B₁ R₁ φ` translates to `DAGFregeProof B₂ R₂ (spiraBasisTranslate ops₂ φ)`
in polynomial symbol size `≤ C * (d.dagSymbolSize + 1) ^ E`. -/
theorem reckhow_basis_independence_of_kalmar {B₁ B₂ : ConnectiveSig}
    {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
    (hsound₁ : ruleSetSound R₁) (ops₂ : BasisOps B₂) (kk₂ : KalmarKernel B₂ R₂ ops₂) :
    ∃ C E : Nat, ∀ {φ : BasisForm B₁} (d : DAGFregeProof B₁ R₁ φ),
      ∃ d' : DAGFregeProof B₂ R₂ (spiraBasisTranslate ops₂ φ),
        d'.dagSymbolSize ≤ C * (d.dagSymbolSize + 1) ^ E := by
  refine ⟨basisCompileConst kk₂ * rkBasCpow B₁ R₁ hsound₁ ops₂ * rkBasCbb B₁ R₁ hsound₁ ^ 2,
    rkBasEpow B₁ ops₂ + 2 * rkBasEbb B₁, fun {φ} d => ?_⟩
  let dB := compileClosedDAGToBForm hsound₁ d
  obtain ⟨π', hπ'_sz, hπ'_d⟩ := (logDepthFrege_p_simulates_frege dB).1
  let d' := compileBProofToBasis ops₂ kk₂ π'
  refine ⟨d', ?_⟩
  have h1op := one_le_maxOpSize ops₂
  have hcd_le : dB.dagSize + 2 ≤ rkBasCcd B₁ R₁ hsound₁ * (d.dagSymbolSize + 1) ^ rkBasEcd B₁ :=
    compileClosedDAGToBForm_poly hsound₁ d
  have hcd1 : dB.dagSize + 1 ≤ rkBasCcd B₁ R₁ hsound₁ * (d.dagSymbolSize + 1) ^ rkBasEcd B₁ :=
    Nat.le_trans (Nat.le_succ _) hcd_le
  have hπ_sz' : π'.dagSize ≤ rkBasCbb B₁ R₁ hsound₁ * (d.dagSymbolSize + 1) ^ rkBasEbb B₁ := by
    have hp := Nat.pow_le_pow_left hcd1 40
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (rkBasEcd B₁) 40] at hp
    have hm := Nat.mul_le_mul_left (2 * 10 ^ 115) hp
    have h1 := Nat.le_trans hπ'_sz hm
    change π'.dagSize ≤
        2 * 10 ^ 115 * rkBasCcd B₁ R₁ hsound₁ ^ 40 * (d.dagSymbolSize + 1) ^ rkBasEbb B₁
    rwa [← Nat.mul_assoc] at h1
  have hlog : Nat.log2 (dB.dagSize + 2) ≤
      rkBasEcd B₁ * Nat.log2 (d.dagSymbolSize + 1) + rkBasLc B₁ R₁ hsound₁ := by
    have h0 := log2_le_of_le_mul_pow (by omega : 1 ≤ d.dagSymbolSize + 1) hcd_le
    change Nat.log2 (dB.dagSize + 2) ≤
      rkBasEcd B₁ * Nat.log2 (d.dagSymbolSize + 1) +
        (Nat.log2 (rkBasCcd B₁ R₁ hsound₁ + 1) + rkBasEcd B₁)
    rwa [Nat.add_assoc] at h0
  have hdep_le : π'.dagMaxDepth + 1 ≤
      60 * rkBasEcd B₁ * Nat.log2 (d.dagSymbolSize + 1) + (60 * rkBasLc B₁ R₁ hsound₁ + 821) :=
    reckhow_dep_arith hlog hπ'_d
  have hpowM : ops₂.maxOpSize ^ (π'.dagMaxDepth + 1) ≤
      rkBasCpow B₁ R₁ hsound₁ ops₂ * (d.dagSymbolSize + 1) ^ rkBasEpow B₁ ops₂ :=
    Nat.le_trans (Nat.pow_le_pow_right h1op hdep_le)
      (pow_log2_poly ops₂.maxOpSize (60 * rkBasEcd B₁) (60 * rkBasLc B₁ R₁ hsound₁ + 821)
        (d.dagSymbolSize + 1) (Nat.succ_pos _))
  have hsq : π'.dagSize ^ 2 ≤ rkBasCbb B₁ R₁ hsound₁ ^ 2 * (d.dagSymbolSize + 1) ^ (2 * rkBasEbb B₁) := by
    have h2 := Nat.pow_le_pow_left hπ_sz' 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (rkBasEbb B₁) 2] at h2; exact h2
  exact reckhow_fin_le (compileBProofToBasis_size ops₂ kk₂ π') hpowM hsq

/-- **Reckhow's (1976) Basis Independence Theorem (`reckhow_basis_independence_p_simulates`):**
For ANY two complete propositional Frege systems `(B₁, R₁)` and `(B₂, R₂)` over arbitrary finite
Boolean bases and rule sets, `(B₂, R₂)` polynomially simulates `(B₁, R₁)` via the Spira-balanced
polynomial-time formula translation `spiraBasisTranslate (extractBasisOps sys₂.funcComplete)`. -/
theorem reckhow_basis_independence_p_simulates {B₁ B₂ : ConnectiveSig}
    {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
    (sys₁ : FregeSystem B₁ R₁) (sys₂ : FregeSystem B₂ R₂) :
    let ops₂ := extractBasisOps sys₂.funcComplete
    (∀ φ : BasisForm B₁, ∀ ρ, (spiraBasisTranslate ops₂ φ).eval ρ = φ.eval ρ) ∧
    (∃ Cₜ Eₜ : Nat, ∀ φ : BasisForm B₁,
      (spiraBasisTranslate ops₂ φ).formSize ≤ Cₜ * (φ.formSize + 1) ^ Eₜ) ∧
    (∃ C E : Nat, ∀ {φ : BasisForm B₁} (d : DAGFregeProof B₁ R₁ φ),
      ∃ d' : DAGFregeProof B₂ R₂ (spiraBasisTranslate ops₂ φ),
        d'.dagSymbolSize ≤ C * (d.dagSymbolSize + 1) ^ E) := by
  let ops₂ := extractBasisOps sys₂.funcComplete
  obtain ⟨kk₂⟩ := kalmarKernel_of_fregeSystem sys₂ ops₂
  exact ⟨fun φ ρ => eval_spiraBasisTranslate ops₂ φ ρ,
    formSize_spiraBasisTranslate_le ops₂,
    reckhow_basis_independence_of_kalmar sys₁.sound ops₂ kk₂⟩

private def homBotIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.botF).iff .bot) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.botF).iff .bot) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm, BasisOps.eval_bot]; rfl)

private def homTopIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.topF).iff .top) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.topF).iff .top) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm, BasisOps.eval_top]; rfl)

private def homNegIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.negF).iff (.neg (.var 0))) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.negF).iff (.neg (.var 0))) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm]
    have hs := ops.neg_spec.2 ρ
    simp only [BForm.bEval]; rw [hs]; simp)

private def homAndIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.andF).iff (.and (.var 0) (.var 1))) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.andF).iff (.and (.var 0) (.var 1))) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm]
    have hs := ops.and_spec.2 ρ
    simp only [BForm.bEval]; rw [hs]; simp)

private def homOrIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.orF).iff (.or (.var 0) (.var 1))) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.orF).iff (.or (.var 0) (.var 1))) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm]
    have hs := ops.or_spec.2 ρ
    simp only [BForm.bEval]; rw [hs]; simp)

private def homImpIffProof {B : ConnectiveSig} (ops : BasisOps B) :
    BDAGProof ((dyadicToBForm ops.impF).iff (.imp (.var 0) (.var 1))) :=
  dagOfTree (bFormComplete ((dyadicToBForm ops.impF).iff (.imp (.var 0) (.var 1))) fun ρ => by
    rw [BForm.bEval_iff, bEval_dyadicToBForm]
    have hs := ops.imp_spec.2 ρ
    simp only [BForm.bEval]; rw [hs]; simp)

private def homOpMaxDagSize {B : ConnectiveSig} (ops : BasisOps B) : Nat :=
  max (max (homBotIffProof ops).dagSize (homTopIffProof ops).dagSize)
    (max (max (homNegIffProof ops).dagSize (homAndIffProof ops).dagSize)
      (max (homOrIffProof ops).dagSize (homImpIffProof ops).dagSize))

private def homIffConst {B : ConnectiveSig} (ops : BasisOps B) (W : Nat) : Nat :=
  let M_hom := 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)
  let M_op := 40 * 3 ^ B.maxArity * ops.maxOpSize ^ (8 + 2 * B.maxArity)
  substHomBound B ops.maxOpSize W + homOpMaxDagSize ops * M_hom +
    400000 * (M_op * M_hom + M_hom + 1) + 2 * 10 ^ 6

private theorem homIff_neg_arith {a H s1 s2 s3 cg tr1 tot t12 opSub lhs : Nat}
    (_ha : 1 ≤ a) (hH : 2 * 10 ^ 6 ≤ H) (hs1 : s1 ≤ a ^ 2 * H)
    (hrest : s3 + s2 + 30000 * (t12 + opSub + lhs + 10) + 60000 ≤ H)
    (hcg : cg ≤ s1 + 15000 * (t12 + a) + 25000)
    (htr1 : tr1 ≤ s2 + cg + 5100 * (opSub + (t12 + 1) + (a + 1)) + 8100)
    (htr2 : tot ≤ s3 + tr1 + 5100 * (lhs + opSub + (a + 1)) + 8100) :
    tot ≤ (a + 1) ^ 2 * H := by
  have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  rw [hsq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have haH : 30000 * a ≤ 2 * a * H := by
    have hmul := Nat.mul_le_mul_right (2 * a) (by omega : 15000 ≤ H)
    have h1 : 30000 * a = 15000 * (2 * a) := by ring
    have h2 : H * (2 * a) = 2 * a * H := by ring
    omega
  omega

private theorem homIff_neg_rest_arith {H S W q1 q2 t12 opSub lhs M_hom M_op : Nat}
    (hH : H = S + W * M_hom + 400000 * (M_op * M_hom + M_hom + 1) + 2 * 10 ^ 6)
    (hq1 : q1 ≤ S) (hq2 : q2 ≤ W * M_hom)
    (ht : t12 ≤ M_hom) (hop : opSub ≤ M_op * M_hom) (hlhs : lhs ≤ M_hom) :
    q1 + q2 + 30000 * (t12 + opSub + lhs + 10) + 60000 ≤ H := by
  subst hH; omega

private theorem homIff_bin_rest_arith {H S W q1 q2 t1 t2 opSub lhs M_hom M_op : Nat}
    (hH : H = S + W * M_hom + 400000 * (M_op * M_hom + M_hom + 1) + 2 * 10 ^ 6)
    (hq1 : q1 ≤ S) (hq2 : q2 ≤ W * M_hom)
    (ht1 : t1 ≤ M_hom) (ht2 : t2 ≤ M_hom) (hop : opSub ≤ M_op * M_hom) (hlhs : lhs ≤ M_hom) :
    q1 + q2 + 120000 * (t1 + t2 + opSub + lhs + 10) + 200000 ≤ H := by
  subst hH; omega

private theorem homIff_bin_arith {a b H sa sb s2 s3 cg tr1 tot t1 t2 opSub lhs : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : 2 * 10 ^ 6 ≤ H)
    (hsa : sa ≤ a ^ 2 * H) (hsb : sb ≤ b ^ 2 * H)
    (hrest : s3 + s2 + 120000 * (t1 + t2 + opSub + lhs + 10) + 200000 ≤ H)
    (hcg : cg ≤ sa + sb + 100100 * (t1 + a + t2 + b) + 150100)
    (htr1 : tr1 ≤ s2 + cg + 5100 * (opSub + (t1 + t2 + 1) + (a + b + 1)) + 8100)
    (htr2 : tot ≤ s3 + tr1 + 5100 * (lhs + opSub + (a + b + 1)) + 8100) :
    tot ≤ (a + b + 1) ^ 2 * H := by
  have hsq : (a + b + 1) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b + 2 * (a + b) + 1 := by ring
  rw [hsq, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have h2ab : 2 * H ≤ 2 * a * b * H := by
    have hmul := Nat.mul_le_mul_right H (show 2 ≤ 2 * (a * b) by omega)
    have h2 : 2 * (a * b) * H = 2 * a * b * H := by ring
    omega
  have habH : 200000 * (a + b) ≤ 2 * (a + b) * H := by
    have hmul := Nat.mul_le_mul_right (a + b) (by omega : 200000 ≤ 2 * H)
    have h1 : 2 * H * (a + b) = 2 * (a + b) * H := by ring
    omega
  omega

private def dagDyadicHomIffBinStep {B : ConnectiveSig} (ops : BasisOps B) (W : Nat) (hW : 1 ≤ W)
    (opF : BasisForm B) (hopF : opF.formSize ≤ ops.maxOpSize)
    (opB : BForm → BForm → BForm) (hopSz : ∀ x y, (opB x y).bSize = x.bSize + y.bSize + 1)
    (hopEq : ∀ a b, dyadicToBForm (homBForm ops (opB a b)) =
      dyadicToBForm (opF.subst (fun v => if v = 0 then homBForm ops a else homBForm ops b)))
    (pOp : BDAGProof ((dyadicToBForm opF).iff (opB (.var 0) (.var 1))))
    (hpOp : pOp.dagSize ≤ homOpMaxDagSize ops)
    (cong : ∀ {a₁ a₂ b₁ b₂ : BForm},
      BDAGProof (a₁.iff a₂) → BDAGProof (b₁.iff b₂) → BDAGProof ((opB a₁ b₁).iff (opB a₂ b₂)))
    (hcong : ∀ {a₁ a₂ b₁ b₂ : BForm} (pa : BDAGProof (a₁.iff a₂)) (pb : BDAGProof (b₁.iff b₂)),
      (cong pa pb).dagSize ≤
        pa.dagSize + pb.dagSize + 100100 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 150100)
    (hsubstOp : ∀ τ, bSubst τ (opB (.var 0) (.var 1)) = opB (τ 0) (τ 1))
    (a b : BForm) (ha : ops.maxOpSize ^ (a.bDepth + 1) * a.bSize ≤ W)
    (hb : ops.maxOpSize ^ (b.bDepth + 1) * b.bSize ≤ W)
    (hle : ops.maxOpSize ^ ((opB a b).bDepth + 1) * (opB a b).bSize ≤ W)
    (ihA : { π : BDAGProof ((dyadicToBForm (homBForm ops a)).iff a) //
      π.dagSize ≤ a.bSize ^ 2 * homIffConst ops W })
    (ihB : { π : BDAGProof ((dyadicToBForm (homBForm ops b)).iff b) //
      π.dagSize ≤ b.bSize ^ 2 * homIffConst ops W }) :
    { π : BDAGProof ((dyadicToBForm (homBForm ops (opB a b))).iff (opB a b)) //
      π.dagSize ≤ (opB a b).bSize ^ 2 * homIffConst ops W } :=
  let σ : Nat → BasisForm B := fun v => if v = 0 then homBForm ops a else homBForm ops b
  have hσ : ∀ v, (σ v).formSize ≤ W := fun v => by
    dsimp only [σ]; split_ifs
    · exact Nat.le_trans (formSize_homBForm_le ops a) ha
    · exact Nat.le_trans (formSize_homBForm_le ops b) hb
  let τ : Nat → BForm := fun v => dyadicToBForm (σ v)
  let q1 := dagDyadicToBForm_subst_hom B σ W hW hσ opF
  let q2_0 := bDagProofSubst τ pOp
  have hsubEq : bSubst τ ((dyadicToBForm opF).iff (opB (.var 0) (.var 1))) =
      (bSubst τ (dyadicToBForm opF)).iff
        (opB (dyadicToBForm (homBForm ops a)) (dyadicToBForm (homBForm ops b))) := by
    simp only [BForm.iff, bSubst]; rw [hsubstOp]; rfl
  let q2 := PNP.SpiraFormulaBalancing.dagProofCast hsubEq q2_0
  let q3 := cong ihA.1 ihB.1
  let res0 := dagIffTrans q1.1 (dagIffTrans q2 q3)
  let res := PNP.SpiraFormulaBalancing.dagProofCast
    (congrArg (fun x => x.iff (opB a b)) (hopEq a b).symm) res0
  ⟨res, by
    let M_hom := 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)
    let M_op := 40 * 3 ^ B.maxArity * ops.maxOpSize ^ (8 + 2 * B.maxArity)
    have hq1_sz : q1.1.dagSize ≤ substHomBound B ops.maxOpSize W :=
      Nat.le_trans q1.2 (Nat.mul_le_mul
        (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hopF)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right W hopF) _)))
    have hτ : ∀ v, (τ v).bSize ≤ M_hom := fun v =>
      Nat.le_trans (dyadicToBForm_bounds (σ v)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ v) _))
    have ht1 : (dyadicToBForm (homBForm ops a)).bSize ≤ M_hom := hτ 0
    have ht2 : (dyadicToBForm (homBForm ops b)).bSize ≤ M_hom := hτ 1
    have hq2_sz : q2.dagSize ≤ homOpMaxDagSize ops * M_hom := by
      dsimp only [q2]; rw [PNP.SpiraFormulaBalancing.dagProofCast_size]
      exact Nat.le_trans (bDagProofSubst_size τ M_hom hτ pOp) (Nat.mul_le_mul_right _ hpOp)
    have hdy_op : (dyadicToBForm opF).bSize ≤ M_op :=
      Nat.le_trans (dyadicToBForm_bounds _).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hopF _))
    have hsub_op : (bSubst τ (dyadicToBForm opF)).bSize ≤ M_op * M_hom :=
      Nat.le_trans (bSize_bSubst_le τ M_hom hτ _) (Nat.mul_le_mul_right _ hdy_op)
    have hlhs : (dyadicToBForm (homBForm ops (opB a b))).bSize ≤ M_hom := by
      have h1 := Nat.le_trans (dyadicToBForm_bounds _).2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (formSize_homBForm_le ops (opB a b)) _))
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))
    have htr1 := dagIffTrans_size q2 q3
    have htr2 := dagIffTrans_size q1.1 (dagIffTrans q2 q3)
    have hcg := hcong ihA.1 ihB.1
    rw [hopSz] at htr1 htr2 ⊢
    rw [hopSz] at htr1
    have hres_eq : res.dagSize = res0.dagSize := PNP.SpiraFormulaBalancing.dagProofCast_size _ _
    rw [hres_eq]
    have hH_ge : 2 * 10 ^ 6 ≤ homIffConst ops W := Nat.le_add_left _ _
    have hrest : q1.1.dagSize + q2.dagSize + 120000 * ((dyadicToBForm (homBForm ops a)).bSize +
          (dyadicToBForm (homBForm ops b)).bSize + (bSubst τ (dyadicToBForm opF)).bSize +
          (dyadicToBForm (homBForm ops (opB a b))).bSize + 10) + 200000 ≤ homIffConst ops W :=
      homIff_bin_rest_arith rfl hq1_sz hq2_sz ht1 ht2 hsub_op hlhs
    have htop := hopEq a b
    have ht1_tr2 : (dyadicToBForm (opF.subst σ)).bSize =
        (dyadicToBForm (homBForm ops (opB a b))).bSize := by
      rw [← htop]
    rw [ht1_tr2] at htr2
    exact homIff_bin_arith a.bSize_pos b.bSize_pos hH_ge ihA.2 ihB.2 hrest hcg htr1 htr2⟩

private def dagDyadicHomIffSelfAux {B : ConnectiveSig} (ops : BasisOps B) (W : Nat) (hW : 1 ≤ W) :
    (ψ : BForm) → ops.maxOpSize ^ (ψ.bDepth + 1) * ψ.bSize ≤ W →
    { π : BDAGProof ((dyadicToBForm (homBForm ops ψ)).iff ψ) //
      π.dagSize ≤ ψ.bSize ^ 2 * homIffConst ops W }
  | .var v, _ =>
      ⟨dagIffRefl (.var v), by
        have h := dagIffRefl_size (.var v)
        have hnum : 70 * (BForm.var v).bSize + 60 ≤ 2 * 10 ^ 6 := by
          simp only [BForm.bSize]; omega
        have hc : 2 * 10 ^ 6 ≤ homIffConst ops W := Nat.le_add_left _ _
        have hb : (BForm.var v).bSize = 1 := rfl
        rw [hb, Nat.one_pow, Nat.one_mul]
        exact Nat.le_trans h (Nat.le_trans hnum hc)⟩
  | .bot, _ =>
      ⟨homBotIffProof ops, by
        have h1 : 1 ≤ 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos hW)
        have hm : (homBotIffProof ops).dagSize ≤ homOpMaxDagSize ops := by
          dsimp only [homOpMaxDagSize]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hmul := Nat.le_trans hm (Nat.le_mul_of_pos_right _ h1)
        have hinc : homOpMaxDagSize ops * (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) ≤
            homIffConst ops W := by
          dsimp only [homIffConst]
          exact Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hb : BForm.bot.bSize = 1 := rfl
        rw [hb, Nat.one_pow, Nat.one_mul]
        exact Nat.le_trans hmul hinc⟩
  | .top, _ =>
      ⟨homTopIffProof ops, by
        have h1 : 1 ≤ 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos hW)
        have hm : (homTopIffProof ops).dagSize ≤ homOpMaxDagSize ops := by
          dsimp only [homOpMaxDagSize]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hmul := Nat.le_trans hm (Nat.le_mul_of_pos_right _ h1)
        have hinc : homOpMaxDagSize ops * (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) ≤
            homIffConst ops W := by
          dsimp only [homIffConst]
          exact Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hb : BForm.top.bSize = 1 := rfl
        rw [hb, Nat.one_pow, Nat.one_mul]
        exact Nat.le_trans hmul hinc⟩
  | .neg a, hle =>
      have h1op := one_le_maxOpSize ops
      have ha_le : ops.maxOpSize ^ (a.bDepth + 1) * a.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) (Nat.le_add_right _ 1)) hle
        dsimp only [BForm.bDepth]; omega
      let ihA := dagDyadicHomIffSelfAux ops W hW a ha_le
      let σ := fun (_ : Nat) => homBForm ops a
      have hσ : ∀ v, (σ v).formSize ≤ W := fun _ => Nat.le_trans (formSize_homBForm_le ops a) ha_le
      let τ := fun v => dyadicToBForm (σ v)
      let q1 := dagDyadicToBForm_subst_hom B σ W hW hσ ops.negF
      let q2 := bDagProofSubst τ (homNegIffProof ops)
      let q3 := dagCongNeg ihA.1
      let res := dagIffTrans q1.1 (dagIffTrans q2 q3)
      ⟨res, by
        let M_hom := 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)
        let M_op := 40 * 3 ^ B.maxArity * ops.maxOpSize ^ (8 + 2 * B.maxArity)
        have hnegF : ops.negF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
        have hq1_sz : q1.1.dagSize ≤ substHomBound B ops.maxOpSize W :=
          Nat.le_trans q1.2 (Nat.mul_le_mul
            (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hnegF)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right W hnegF) _)))
        have hτ : ∀ v, (τ v).bSize ≤ M_hom := fun _ =>
          Nat.le_trans (dyadicToBForm_bounds (homBForm ops a)).2
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ 0) _))
        have hq2_sz : q2.dagSize ≤ homOpMaxDagSize ops * M_hom :=
          Nat.le_trans (bDagProofSubst_size τ M_hom hτ _) (Nat.mul_le_mul_right _ (by
            dsimp only [homOpMaxDagSize]; omega))
        have hq3_bounds := (dagCongNeg_bounds ihA.1).1
        have hdy_op : (dyadicToBForm ops.negF).bSize ≤ M_op :=
          Nat.le_trans (dyadicToBForm_bounds _).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnegF _))
        have hsub_op : (bSubst τ (dyadicToBForm ops.negF)).bSize ≤ M_op * M_hom :=
          Nat.le_trans (bSize_bSubst_le τ M_hom hτ _) (Nat.mul_le_mul_right _ hdy_op)
        have hdy_lhs : (dyadicToBForm (homBForm ops (.neg a))).bSize ≤ M_hom := by
          have h1 := Nat.le_trans (dyadicToBForm_bounds _).2
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (formSize_homBForm_le ops (.neg a)) _))
          exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))
        have htr1 := dagIffTrans_size q2 q3
        have htr2 := dagIffTrans_size q1.1 (dagIffTrans q2 q3)
        have hsz_t12 := hτ 0
        have hH_ge : 2 * 10 ^ 6 ≤ homIffConst ops W := Nat.le_add_left _ _
        have hrest : q1.1.dagSize + q2.dagSize + 30000 * ((dyadicToBForm (homBForm ops a)).bSize +
              (bSubst τ (dyadicToBForm ops.negF)).bSize +
              (dyadicToBForm (homBForm ops (.neg a))).bSize + 10) + 60000 ≤ homIffConst ops W :=
          homIff_neg_rest_arith rfl hq1_sz hq2_sz hsz_t12 hsub_op hdy_lhs
        dsimp only [BForm.bSize] at htr1 htr2 hq3_bounds ⊢
        exact homIff_neg_arith a.bSize_pos hH_ge ihA.2 hrest hq3_bounds htr1 htr2⟩
  | .and a b, hle =>
      have h1op := one_le_maxOpSize ops
      have ha_le : ops.maxOpSize ^ (a.bDepth + 1) * a.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      have hb_le : ops.maxOpSize ^ (b.bDepth + 1) * b.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      dagDyadicHomIffBinStep ops W hW ops.andF (by dsimp only [BasisOps.maxOpSize]; omega)
        BForm.and (fun _ _ => rfl) (fun _ _ => rfl) (homAndIffProof ops)
        (by dsimp only [homOpMaxDagSize]; omega) dagCongAnd (fun pa pb => (dagCongAnd_bounds pa pb).1)
        (fun _ => rfl) a b ha_le hb_le hle
        (dagDyadicHomIffSelfAux ops W hW a ha_le) (dagDyadicHomIffSelfAux ops W hW b hb_le)
  | .or a b, hle =>
      have h1op := one_le_maxOpSize ops
      have ha_le : ops.maxOpSize ^ (a.bDepth + 1) * a.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      have hb_le : ops.maxOpSize ^ (b.bDepth + 1) * b.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      dagDyadicHomIffBinStep ops W hW ops.orF (by dsimp only [BasisOps.maxOpSize]; omega)
        BForm.or (fun _ _ => rfl) (fun _ _ => rfl) (homOrIffProof ops)
        (by dsimp only [homOpMaxDagSize]; omega) dagCongOr (fun pa pb => (dagCongOr_bounds pa pb).1)
        (fun _ => rfl) a b ha_le hb_le hle
        (dagDyadicHomIffSelfAux ops W hW a ha_le) (dagDyadicHomIffSelfAux ops W hW b hb_le)
  | .imp a b, hle =>
      have h1op := one_le_maxOpSize ops
      have ha_le : ops.maxOpSize ^ (a.bDepth + 1) * a.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      have hb_le : ops.maxOpSize ^ (b.bDepth + 1) * b.bSize ≤ W := by
        refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right h1op ?_) ?_) hle
        · dsimp only [BForm.bDepth]; omega
        · dsimp only [BForm.bSize]; omega
      dagDyadicHomIffBinStep ops W hW ops.impF (by dsimp only [BasisOps.maxOpSize]; omega)
        BForm.imp (fun _ _ => rfl) (fun _ _ => rfl) (homImpIffProof ops)
        (by dsimp only [homOpMaxDagSize]; omega) dagCongImp (fun pa pb => (dagCongImp_bounds pa pb).1)
        (fun _ => rfl) a b ha_le hb_le hle
        (dagDyadicHomIffSelfAux ops W hW a ha_le) (dagDyadicHomIffSelfAux ops W hW b hb_le)

/-- Polynomial-size biconditional equivalence proof inside `BDAGProof` between the dyadic
translation of `homBForm ops ψ` and `ψ` itself (quadratic in `ψ.bSize` and polynomial in
`ops.maxOpSize ^ (ψ.bDepth + 1)`). -/
def dagDyadicHomIffSelf {B : ConnectiveSig} (ops : BasisOps B) (ψ : BForm) :
    { π : BDAGProof ((dyadicToBForm (homBForm ops ψ)).iff ψ) //
      π.dagSize ≤ ψ.bSize ^ 2 * homIffConst ops (ops.maxOpSize ^ (ψ.bDepth + 1) * ψ.bSize) } :=
  let W := ops.maxOpSize ^ (ψ.bDepth + 1) * ψ.bSize
  have hW : 1 ≤ W := Nat.mul_pos (Nat.pow_pos (one_le_maxOpSize ops)) ψ.bSize_pos
  dagDyadicHomIffSelfAux ops W hW ψ (le_refl W)

private theorem homIffConst_le_poly {B : ConnectiveSig} (ops : BasisOps B) {W : Nat} (hW : 1 ≤ W) :
    homIffConst ops W ≤
      ((10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize *
        (10 ^ 18 * 4 ^ (4 * B.maxArity) * ops.maxOpSize ^ (13 + 2 * B.maxArity)) +
        homOpMaxDagSize ops * (40 * 3 ^ B.maxArity) +
        400000 * ((40 * 3 ^ B.maxArity * ops.maxOpSize ^ (8 + 2 * B.maxArity)) *
          (40 * 3 ^ B.maxArity) + 40 * 3 ^ B.maxArity + 1) + 2 * 10 ^ 6) *
        (W + 1) ^ (13 + 2 * B.maxArity) := by
  let E := 13 + 2 * B.maxArity
  let M_op := 40 * 3 ^ B.maxArity * ops.maxOpSize ^ (8 + 2 * B.maxArity)
  have h1op := one_le_maxOpSize ops
  have hP1 : 1 ≤ (W + 1) ^ E := Nat.pow_pos (by omega)
  have hpow8 : W ^ (8 + 2 * B.maxArity) ≤ (W + 1) ^ E :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ W) _)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega))
  have hsub : substHomBound B ops.maxOpSize W ≤
      ((10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize *
        (10 ^ 18 * 4 ^ (4 * B.maxArity) * ops.maxOpSize ^ E)) * (W + 1) ^ E := by
    dsimp only [substHomBound]
    have hp : (ops.maxOpSize * W) ^ E ≤ (ops.maxOpSize * (W + 1)) ^ E :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ W)) E
    rw [Nat.mul_pow ops.maxOpSize W E] at hp
    have h1 := Nat.mul_le_mul_left (10 ^ 18 * 4 ^ (4 * B.maxArity)) hp
    have h2 := Nat.mul_le_mul_left ((10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize) h1
    change (10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize *
        (10 ^ 18 * 4 ^ (4 * B.maxArity) * (ops.maxOpSize * W) ^ E) ≤ _
    rw [Nat.mul_pow ops.maxOpSize W E]
    have heq1 : (10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize *
          (10 ^ 18 * 4 ^ (4 * B.maxArity) * (ops.maxOpSize * (W + 1)) ^ E) =
        (10 ^ 10 * 4 ^ B.maxArity) ^ ops.maxOpSize *
          (10 ^ 18 * 4 ^ (4 * B.maxArity) * (ops.maxOpSize ^ E * (W + 1) ^ E)) := by
      rw [Nat.mul_pow ops.maxOpSize (W + 1) E]
    refine Nat.le_trans h2 (Nat.le_trans (le_of_eq heq1) (le_of_eq ?_))
    ring
  dsimp only [homIffConst, M_op] at *
  have hM : 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) ≤
      40 * 3 ^ B.maxArity * (W + 1) ^ E := Nat.mul_le_mul_left _ hpow8
  have hm1 := Nat.mul_le_mul_left (homOpMaxDagSize ops) hM
  have hm2 : 400000 * (M_op * (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) +
        40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) + 1) ≤
      400000 * (M_op * (40 * 3 ^ B.maxArity) + 40 * 3 ^ B.maxArity + 1) * (W + 1) ^ E := by
    have h1 := Nat.mul_le_mul_left M_op hM
    have h2 : M_op * (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) +
          40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) + 1 ≤
        (M_op * (40 * 3 ^ B.maxArity) + 40 * 3 ^ B.maxArity + 1) * (W + 1) ^ E := by
      have : (M_op * (40 * 3 ^ B.maxArity) + 40 * 3 ^ B.maxArity + 1) * (W + 1) ^ E =
          M_op * (40 * 3 ^ B.maxArity * (W + 1) ^ E) +
            40 * 3 ^ B.maxArity * (W + 1) ^ E + (W + 1) ^ E := by ring
      omega
    have h3 := Nat.mul_le_mul_left 400000 h2
    refine Nat.le_trans h3 (le_of_eq ?_); ring
  have hc : 2 * 10 ^ 6 ≤ 2 * 10 ^ 6 * (W + 1) ^ E := by omega
  have hall := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsub hm1) hm2) hc
  refine Nat.le_trans hall (le_of_eq ?_); dsimp only [E, M_op]; ring

private theorem bSize_balOr_nonempty : ∀ (n : Nat) (l : List BForm),
    l.length = n → l ≠ [] → (∀ φ ∈ l, 1 ≤ φ.bSize) →
    (balOr l).bSize + 1 ≤ 2 * (l.map BForm.bSize).sum
  | 0, [], _, hne, _ => absurd rfl hne
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | 1, [φ], _, _, hpos => by
      have := hpos φ (List.mem_cons_self ..)
      simp only [balOr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | _ + 1, [], hlen, _, _ => by simp at hlen
  | 1, _ :: _ :: _, hlen, _, _ => by simp at hlen
  | n + 2, φ :: ψ :: rest, hlen, _, hpos => by
      let l := φ :: ψ :: rest
      let l1 := l.take (l.length / 2)
      let l2 := l.drop (l.length / 2)
      have hl_len : l.length = n + 2 := hlen
      have hrest_eq : rest.length = n := by
        dsimp only [l] at hl_len; simp only [List.length_cons] at hl_len; omega
      have h1len : l1.length < n + 2 := by
        dsimp only [l1, l]; rw [List.length_take]; simp only [List.length_cons]; omega
      have h2len : l2.length < n + 2 := by
        dsimp only [l2, l]; rw [List.length_drop]; simp only [List.length_cons]; omega
      have h1ne : l1 ≠ [] := by
        intro h; have h0 := congrArg List.length h
        dsimp only [l1, l] at h0
        rw [List.length_take, List.length_nil] at h0
        simp only [List.length_cons] at h0; omega
      have h2ne : l2 ≠ [] := by
        intro h; have h0 := congrArg List.length h
        dsimp only [l2, l] at h0
        rw [List.length_drop, List.length_nil] at h0
        simp only [List.length_cons] at h0; omega
      have ih1 := bSize_balOr_nonempty l1.length l1 rfl h1ne
        (fun x hx => hpos x (List.mem_of_mem_take hx))
      have ih2 := bSize_balOr_nonempty l2.length l2 rfl h2ne
        (fun x hx => hpos x (List.mem_of_mem_drop hx))
      have hunf : balOr l = .or (balOr l1) (balOr l2) := by
        rw [balOr.eq_def]
      have hsum : (l.map BForm.bSize).sum = (l1.map BForm.bSize).sum + (l2.map BForm.bSize).sum := by
        have hs := List.take_append_drop (l.length / 2) l
        calc (l.map BForm.bSize).sum
            = ((l1 ++ l2).map BForm.bSize).sum := by congr 2; exact hs.symm
          _ = (l1.map BForm.bSize).sum + (l2.map BForm.bSize).sum := by
              rw [List.map_append, List.sum_append]
      change (balOr l).bSize + 1 ≤ 2 * (l.map BForm.bSize).sum
      rw [hunf, hsum]
      dsimp only [BForm.bSize]
      omega
termination_by n _ _ _ _ => n

/-- Linear symbol-size bound on `balOr`: `(balOr l).bSize ≤ 2 * (l.map BForm.bSize).sum + 1`. -/
theorem bSize_balOr_le (l : List BForm) : (balOr l).bSize ≤ 2 * (l.map BForm.bSize).sum + 1 := by
  by_cases hne : l = []
  · subst hne; simp [balOr, BForm.bSize]
  · have h := bSize_balOr_nonempty l.length l rfl hne (fun φ _ => φ.bSize_pos)
    omega

/-- Linear symbol-size bound on the balanced CNF encoding `(cnfToBalBForm cnf).bSize ≤ 8 * cnfSize cnf + 1`. -/
theorem bSize_cnfToBalBForm_le {n : Nat} (cnf : CNF n) :
    (cnfToBalBForm cnf).bSize ≤ 8 * cnfSize cnf + 1 := by
  have hcl : ∀ C : PNP.PigeonholeTreeResolution.Clause n, (clauseToBalBForm C).bSize ≤ 4 * (C.length + 1) := by
    intro C
    have hlit : ((C.map litToBForm).map BForm.bSize).sum ≤ 2 * C.length := by
      induction C with
      | nil => simp
      | cons l rest ih =>
          have h1 : (litToBForm l).bSize ≤ 2 := by
            dsimp only [litToBForm]; cases l.sign <;> simp [BForm.bSize]
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hb := bSize_balOr_le (C.map litToBForm)
    dsimp only [clauseToBalBForm]; omega
  have hsum : ((cnf.map clauseToBalBForm).map BForm.bSize).sum ≤ 4 * cnfSize cnf := by
    induction cnf with
    | nil => simp [cnfSize]
    | cons C rest ih =>
        have hc := hcl C
        simp only [List.map_cons, List.sum_cons, cnfSize]; omega
  exact Nat.le_trans (bSize_balAnd_le _) (by omega)

private theorem length_le_cnfSize {n : Nat} : ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.zero_le _
  | _ :: cs => by simp only [List.length_cons, cnfSize]; have := length_le_cnfSize cs; omega

/-- Logarithmic depth bound on `BForm.neg (cnfToBalBForm cnf)`: `≤ 3 * Nat.log2 (cnfSize cnf + 1) + 5`. -/
theorem bDepth_neg_cnfToBalBForm_le {n : Nat} (cnf : CNF n) :
    (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ 3 * Nat.log2 (cnfSize cnf + 1) + 5 := by
  have hW : ∀ C ∈ cnf, C.length ≤ cnfSize cnf + 1 := fun C hC =>
    Nat.le_trans (by have := length_lt_cnfSize hC; omega) (Nat.le_succ _)
  have hd := bDepth_cnfToBalBForm_le cnf (cnfSize cnf + 1) hW
  have hl := nat_log2_mono (by have := length_le_cnfSize cnf; omega : cnf.length ≤ cnfSize cnf + 1)
  dsimp only [BForm.bDepth]; omega

/-- Canonical Spira-balanced CNF encoding inside arbitrary finite Boolean basis `B` relative to
`ops : BasisOps B`. -/
def cnfToBalBasis {B : ConnectiveSig} (ops : BasisOps B) {n : Nat} (cnf : CNF n) : BasisForm B :=
  homBForm ops (.neg (cnfToBalBForm cnf))

/-- Semantic soundness: any `BasisForm B` tautology refuting `cnfToBalBasis ops cnf` certifies
`cnf.Unsatisfiable`. -/
theorem unsatisfiable_of_cnfToBalBasis_taut {B : ConnectiveSig} (ops : BasisOps B) {n : Nat}
    {cnf : CNF n} (htaut : Tautology (cnfToBalBasis ops cnf)) : cnf.Unsatisfiable := by
  intro α
  have h1 := htaut (fun i => if h : i < n then α ⟨i, h⟩ else false)
  dsimp only [cnfToBalBasis] at h1
  rw [eval_homBForm] at h1
  dsimp only [BForm.bEval] at h1
  rw [bEval_cnfToBalBForm] at h1
  cases hc : cnf.eval α <;> simp [hc] at h1 ⊢

/-- Package any complete propositional Frege system `(B, R)` with `ops : BasisOps B` as a sound
`CNFProofSystem` over `cnfToBalBasis ops`. -/
@[reducible] def fregeCNFSystem {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) : CNFProofSystem where
  Proof := fun cnf => DAGFregeProof B R (cnfToBalBasis ops cnf)
  size := fun d => d.dagSymbolSize
  sound := fun d => unsatisfiable_of_cnfToBalBasis_taut ops
    (fun ρ => (fregeSystem_sound sys).1 d ρ (fun _ h => by cases h))

private theorem cnfHom_pack_arith {tot pSp pHom sp al ps K_sp K_hi K_d Z_E : Nat}
    (htot : tot ≤ pSp + pHom + 5100 * (sp + al + ps) + 8100)
    (hA : pSp ≤ 2 * 10 ^ 10 * K_sp * Z_E)
    (hB : pHom ≤ K_hi * Z_E)
    (hC : sp ≤ 6 * K_sp * Z_E)
    (hD : al ≤ K_d * Z_E)
    (hψ : ps ≤ 10 * Z_E)
    (hZ : 1 ≤ Z_E) :
    tot ≤ (3 * 10 ^ 10 * K_sp + K_hi + 5100 * (K_d + 10) + 8100) * Z_E := by
  have h23 : 2 * 10 ^ 10 + 5100 * 6 ≤ 3 * 10 ^ 10 := by decide
  have hA' : pSp ≤ 2 * 10 ^ 10 * (K_sp * Z_E) := Nat.le_trans hA (le_of_eq (Nat.mul_assoc _ _ _))
  have hC' : 5100 * sp ≤ (5100 * 6) * (K_sp * Z_E) := by
    have hm := Nat.mul_le_mul_left 5100 hC
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc (5100 * 6)] at hm
    exact hm
  have hspC : pSp + 5100 * sp ≤ (3 * 10 ^ 10 * K_sp) * Z_E := by
    have h1 : pSp + 5100 * sp ≤ (2 * 10 ^ 10 + 5100 * 6) * (K_sp * Z_E) := by
      rw [Nat.add_mul]; exact Nat.add_le_add hA' hC'
    have h2 := Nat.mul_le_mul_right (K_sp * Z_E) h23
    exact Nat.le_trans h1 (Nat.le_trans h2 (le_of_eq (Nat.mul_assoc _ _ _).symm))
  have h81 : 8100 ≤ 8100 * Z_E := Nat.le_mul_of_pos_right 8100 hZ
  have hd : 5100 * (al + ps) ≤ 5100 * (K_d + 10) * Z_E := by
    have h1 : al + ps ≤ (K_d + 10) * Z_E := by rw [Nat.add_mul]; exact Nat.add_le_add hD hψ
    exact Nat.le_trans (Nat.mul_le_mul_left 5100 h1) (le_of_eq (Nat.mul_assoc _ _ _).symm)
  have hall := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hspC hB) hd) h81
  have hsum_eq : (3 * 10 ^ 10 * K_sp) * Z_E + K_hi * Z_E + 5100 * (K_d + 10) * Z_E + 8100 * Z_E =
      (3 * 10 ^ 10 * K_sp + K_hi + 5100 * (K_d + 10) + 8100) * Z_E := by
    simp only [Nat.add_mul]
  have htot' : tot ≤ (pSp + 5100 * sp) + pHom + 5100 * (al + ps) + 8100 := by omega
  exact Nat.le_trans htot' (Nat.le_trans hall (le_of_eq hsum_eq))

private def cnfHomEw {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  3 * (Nat.log2 ops₁.maxOpSize + 1) + 1

private def cnfHomCw {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  10 * 2 ^ (6 * (Nat.log2 ops₁.maxOpSize + 1))

private def cnfHomEhi (B₁ : ConnectiveSig) : Nat := 13 + 2 * B₁.maxArity

private def cnfHomChi {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  (10 ^ 10 * 4 ^ B₁.maxArity) ^ ops₁.maxOpSize *
      (10 ^ 18 * 4 ^ (4 * B₁.maxArity) * ops₁.maxOpSize ^ (13 + 2 * B₁.maxArity)) +
    homOpMaxDagSize ops₁ * (40 * 3 ^ B₁.maxArity) +
    400000 * ((40 * 3 ^ B₁.maxArity * ops₁.maxOpSize ^ (8 + 2 * B₁.maxArity)) *
      (40 * 3 ^ B₁.maxArity) + 40 * 3 ^ B₁.maxArity + 1) + 2 * 10 ^ 6

private def cnfHomCsp {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  6 * (40 * 3 ^ B₁.maxArity + 1) ^ 4 * (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity))

private def cnfHomCres {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  3 * 10 ^ 10 * ((40 * 3 ^ B₁.maxArity + 1) ^ 4 * (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity))) +
    100 * cnfHomChi ops₁ * (cnfHomCw ops₁ + 1) ^ cnfHomEhi B₁ +
    5100 * (40 * 3 ^ B₁.maxArity * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) + 10) + 8100

private def cnfHomEres {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  4 * (8 + 2 * B₁.maxArity) * cnfHomEw ops₁ + cnfHomEhi B₁ * cnfHomEw ops₁ + 2

private theorem cnf_mul_pow10 (p Z e : Nat) :
    p * Z ^ e * (10 * Z) = 10 * p * Z ^ (e + 1) := by
  rw [Nat.pow_succ]; ac_rfl

private theorem cnf_mul_100_pow2 (Z c1 c2 e : Nat) :
    100 * Z ^ 2 * (c1 * c2 * Z ^ e) = 100 * c1 * c2 * Z ^ (e + 2) := by
  rw [Nat.pow_add]; ac_rfl

private theorem cnf_homIff_poly {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) {n : Nat} (cnf : CNF n) :
    let ψ := BForm.neg (cnfToBalBForm cnf)
    let Z := cnfSize cnf + 1
    ∃ pIff : BDAGProof ((spiraBalance (dyadicToBForm (homBForm ops₁ ψ))).iff ψ),
      pIff.dagSize ≤ cnfHomCres ops₁ * Z ^ cnfHomEres ops₁ ∧
      (spiraBalance (dyadicToBForm (homBForm ops₁ ψ))).bSize ≤ cnfHomCsp ops₁ * Z ^ cnfHomEres ops₁ := by
  intro ψ Z
  have h1op := one_le_maxOpSize ops₁
  have hZ1 : 1 ≤ Z := Nat.succ_pos _
  have hψ_sz : ψ.bSize ≤ 10 * Z := by
    have h1 := bSize_cnfToBalBForm_le cnf
    dsimp only [ψ, BForm.bSize, Z]; omega
  have hψ_d : ψ.bDepth + 1 ≤ 3 * Nat.log2 Z + 6 := by
    have h1 := bDepth_neg_cnfToBalBForm_le cnf; dsimp only [ψ, Z] at *; omega
  let W := ops₁.maxOpSize ^ (ψ.bDepth + 1) * ψ.bSize
  have hW_bnd : W ≤ cnfHomCw ops₁ * Z ^ cnfHomEw ops₁ := by
    have hpow : ops₁.maxOpSize ^ (ψ.bDepth + 1) ≤
        2 ^ (6 * (Nat.log2 ops₁.maxOpSize + 1)) * Z ^ (3 * (Nat.log2 ops₁.maxOpSize + 1)) :=
      Nat.le_trans (Nat.pow_le_pow_right h1op hψ_d) (pow_log2_poly ops₁.maxOpSize 3 6 Z hZ1)
    change ops₁.maxOpSize ^ (ψ.bDepth + 1) * ψ.bSize ≤
      10 * 2 ^ (6 * (Nat.log2 ops₁.maxOpSize + 1)) * Z ^ (3 * (Nat.log2 ops₁.maxOpSize + 1) + 1)
    exact Nat.le_trans (Nat.mul_le_mul hpow hψ_sz) (le_of_eq (cnf_mul_pow10 _ Z _))
  have hW_pos : 1 ≤ W := Nat.mul_pos (Nat.pow_pos h1op) ψ.bSize_pos
  have hW1 : W + 1 ≤ (cnfHomCw ops₁ + 1) * Z ^ cnfHomEw ops₁ := by
    have hp : 1 ≤ Z ^ cnfHomEw ops₁ := Nat.pow_pos hZ1
    rw [Nat.add_mul, Nat.one_mul]; omega
  let α := dyadicToBForm (homBForm ops₁ ψ)
  have hα_sz : α.bSize ≤ 40 * 3 ^ B₁.maxArity * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
      Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) := by
    have h1 := Nat.le_trans (dyadicToBForm_bounds (homBForm ops₁ ψ)).2
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (formSize_homBForm_le ops₁ ψ) _))
    have h2 : W ^ (8 + 2 * B₁.maxArity) ≤ (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
        Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) := by
      have hp := Nat.pow_le_pow_left (show W ≤ (cnfHomCw ops₁ + 1) * Z ^ cnfHomEw ops₁ by omega)
        (8 + 2 * B₁.maxArity)
      rw [Nat.mul_pow (cnfHomCw ops₁ + 1) (Z ^ cnfHomEw ops₁), ← Nat.pow_mul,
        Nat.mul_comm (cnfHomEw ops₁) (8 + 2 * B₁.maxArity)] at hp
      exact hp
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hα1 : α.bSize + 1 ≤ (40 * 3 ^ B₁.maxArity + 1) * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
      Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) := by
    have hZP : 1 ≤ (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
        Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hZ1)
    have hsum := Nat.add_le_add hα_sz hZP
    have hl : 40 * 3 ^ B₁.maxArity * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
          Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) +
        (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) * Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) =
      (40 * 3 ^ B₁.maxArity + 1) * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity) *
        Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact hl ▸ hsum
  have hα4 : (α.bSize + 1) ^ 4 ≤
      (40 * 3 ^ B₁.maxArity + 1) ^ 4 * (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity)) *
        Z ^ (4 * ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁)) := by
    have hp := Nat.pow_le_pow_left hα1 4
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    exact Nat.le_trans hp (le_of_eq (by
      rw [Nat.mul_comm (8 + 2 * B₁.maxArity) 4, Nat.mul_comm ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) 4]))
  let pSp := dagIffSymm (frege_proves_spiraBalance_iff α)
  let pHom := dagDyadicHomIffSelf ops₁ ψ
  refine ⟨dagIffTrans pSp pHom.1, ?_, ?_⟩
  · have hpSp_sz : pSp.dagSize ≤ 2 * 10 ^ 10 * (α.bSize + 1) ^ 4 := by
      have hs1 := dagIffSymm_size (frege_proves_spiraBalance_iff α)
      have hs2 := frege_proves_spiraBalance_iff_size α
      have hsp := bSize_spiraBalance_le α
      have ha_pos := α.bSize_pos
      have h1_4 : 1 ≤ (α.bSize + 1) ^ 4 := Nat.pow_pos (by omega)
      have hlin4 : α.bSize ≤ (α.bSize + 1) ^ 4 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ α.bSize + 1) (show 1 ≤ 4 by decide)
        rw [Nat.pow_one] at this; omega
      dsimp only [pSp]; omega
    have hpHom_sz : pHom.1.dagSize ≤
        100 * cnfHomChi ops₁ * (cnfHomCw ops₁ + 1) ^ cnfHomEhi B₁ * Z ^ (cnfHomEhi B₁ * cnfHomEw ops₁ + 2) := by
      have h1 := pHom.2
      have h2 : homIffConst ops₁ W ≤ cnfHomChi ops₁ * (W + 1) ^ cnfHomEhi B₁ :=
        homIffConst_le_poly ops₁ hW_pos
      have hW_pow : (W + 1) ^ cnfHomEhi B₁ ≤
          (cnfHomCw ops₁ + 1) ^ cnfHomEhi B₁ * Z ^ (cnfHomEhi B₁ * cnfHomEw ops₁) := by
        have hp := Nat.pow_le_pow_left hW1 (cnfHomEhi B₁)
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (cnfHomEw ops₁) (cnfHomEhi B₁)] at hp
        exact hp
      have hψ2 : ψ.bSize ^ 2 ≤ 100 * Z ^ 2 := by
        have hp := Nat.pow_le_pow_left hψ_sz 2
        rw [Nat.mul_pow, show (10 : Nat) ^ 2 = 100 by decide] at hp
        exact hp
      have hc : homIffConst ops₁ W ≤
          cnfHomChi ops₁ * (cnfHomCw ops₁ + 1) ^ cnfHomEhi B₁ * Z ^ (cnfHomEhi B₁ * cnfHomEw ops₁) :=
        Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_left (cnfHomChi ops₁) hW_pow)
          (le_of_eq (Nat.mul_assoc _ _ _).symm))
      exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul hψ2 hc) (le_of_eq (cnf_mul_100_pow2 Z _ _ _)))
    have htr := dagIffTrans_size pSp pHom.1
    have hsp_sz : (spiraBalance α).bSize ≤ 6 * (α.bSize + 1) ^ 4 := bSize_spiraBalance_le α
    have hZP_res : ∀ k ≤ cnfHomEres ops₁, Z ^ k ≤ Z ^ cnfHomEres ops₁ := fun k hk => Nat.pow_le_pow_right hZ1 hk
    have hE1 : 4 * ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) ≤ cnfHomEres ops₁ := by
      dsimp only [cnfHomEres]
      exact Nat.le_trans (le_of_eq (Nat.mul_assoc 4 (8 + 2 * B₁.maxArity) (cnfHomEw ops₁)).symm)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hE2 : cnfHomEhi B₁ * cnfHomEw ops₁ + 2 ≤ cnfHomEres ops₁ := by
      dsimp only [cnfHomEres]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
    have hE3 : (8 + 2 * B₁.maxArity) * cnfHomEw ops₁ ≤ cnfHomEres ops₁ := by
      dsimp only [cnfHomEres]
      have hm1 : (8 + 2 * B₁.maxArity) * cnfHomEw ops₁ ≤ 4 * (8 + 2 * B₁.maxArity) * cnfHomEw ops₁ :=
        Nat.mul_le_mul_right (cnfHomEw ops₁) (by omega)
      exact Nat.le_trans hm1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hE4 : 1 ≤ cnfHomEres ops₁ := by dsimp only [cnfHomEres]; omega
    have h1 : (α.bSize + 1) ^ 4 ≤
        (40 * 3 ^ B₁.maxArity + 1) ^ 4 * (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity)) *
          Z ^ cnfHomEres ops₁ :=
      Nat.le_trans hα4 (Nat.mul_le_mul_left _ (hZP_res _ hE1))
    have h2 : Z ^ (cnfHomEhi B₁ * cnfHomEw ops₁ + 2) ≤ Z ^ cnfHomEres ops₁ := hZP_res _ hE2
    have h3 : Z ^ ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁) ≤ Z ^ cnfHomEres ops₁ := hZP_res _ hE3
    have h4 : Z ≤ Z ^ cnfHomEres ops₁ := by simpa using hZP_res 1 hE4
    have h5 : 1 ≤ Z ^ cnfHomEres ops₁ := Nat.pow_pos hZ1
    have hA : pSp.dagSize ≤ 2 * 10 ^ 10 * ((40 * 3 ^ B₁.maxArity + 1) ^ 4 *
          (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity))) * Z ^ cnfHomEres ops₁ := by
      have hm := Nat.le_trans hpSp_sz (Nat.mul_le_mul_left _ h1)
      rwa [← Nat.mul_assoc] at hm
    have hB : pHom.1.dagSize ≤ (100 * cnfHomChi ops₁ * (cnfHomCw ops₁ + 1) ^ cnfHomEhi B₁) * Z ^ cnfHomEres ops₁ :=
      Nat.le_trans hpHom_sz (Nat.mul_le_mul_left _ h2)
    have hC : (spiraBalance α).bSize ≤ 6 * ((40 * 3 ^ B₁.maxArity + 1) ^ 4 *
          (cnfHomCw ops₁ + 1) ^ (4 * (8 + 2 * B₁.maxArity))) * Z ^ cnfHomEres ops₁ := by
      have hm := Nat.le_trans hsp_sz (Nat.mul_le_mul_left _ h1)
      rwa [← Nat.mul_assoc] at hm
    have hD : α.bSize ≤ (40 * 3 ^ B₁.maxArity * (cnfHomCw ops₁ + 1) ^ (8 + 2 * B₁.maxArity)) * Z ^ cnfHomEres ops₁ :=
      Nat.le_trans hα_sz (Nat.mul_le_mul_left _ h3)
    have hψZ : ψ.bSize ≤ 10 * Z ^ cnfHomEres ops₁ := Nat.le_trans hψ_sz (Nat.mul_le_mul_left 10 h4)
    exact cnfHom_pack_arith htr hA hB hC hD hψZ h5
  · have hsp_sz : (spiraBalance α).bSize ≤ 6 * (α.bSize + 1) ^ 4 := bSize_spiraBalance_le α
    have h1 := Nat.le_trans hsp_sz (Nat.mul_le_mul_left 6 hα4)
    have hZle : Z ^ (4 * ((8 + 2 * B₁.maxArity) * cnfHomEw ops₁)) ≤ Z ^ cnfHomEres ops₁ :=
      Nat.pow_le_pow_right hZ1 (by
        dsimp only [cnfHomEres]
        exact Nat.le_trans (le_of_eq (Nat.mul_assoc 4 (8 + 2 * B₁.maxArity) (cnfHomEw ops₁)).symm)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    rw [← Nat.mul_assoc] at h1
    rw [← Nat.mul_assoc 6] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hZle)

private theorem reckhow_p2_arith {p2 mp_i p1 pIff sp ps : Nat}
    (hm1 : p2 = mp_i + p1 + ps) (hm2 : mp_i ≤ pIff + 4 * (sp + ps) + 6) :
    p2 + 1 ≤ p1 + pIff + 4 * sp + 5 * ps + 7 := by omega

private theorem reckhow_cnf_dep_arith {d0 dψ l N E2 Lc : Nat}
    (hd : d0 ≤ max dψ (13 * l + 145) + 40)
    (hl : l ≤ E2 * N + Lc) (hψ : dψ ≤ 3 * N + 5) (hE : 1 ≤ E2) :
    d0 + 1 ≤ (13 * E2 + 3) * N + (13 * Lc + 190) := by
  have h13 : 13 * (E2 * N) = 13 * E2 * N := (Nat.mul_assoc 13 E2 N).symm
  have hadd : (13 * E2 + 3) * N = 13 * E2 * N + 3 * N := Nat.add_mul (13 * E2) 3 N
  have hm : 3 * N ≤ 13 * E2 * N := Nat.mul_le_mul_right N (by omega)
  omega

private def rkCnfE2 {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  max (rkBasEbb B₁) (cnfHomEres ops₁)

private def rkCnfC2 {B₁ : ConnectiveSig} (R₁ : List (FregeRule B₁))
    (hsound₁ : ruleSetSound R₁) (ops₁ : BasisOps B₁) : Nat :=
  rkBasCbb B₁ R₁ hsound₁ + 5 * cnfHomCres ops₁ + 5 * cnfHomCsp ops₁ + 65

private def rkCnfCnc1 {B₁ : ConnectiveSig} (R₁ : List (FregeRule B₁))
    (hsound₁ : ruleSetSound R₁) (ops₁ : BasisOps B₁) : Nat :=
  2 * 10 ^ 11 * (rkCnfC2 R₁ hsound₁ ops₁ + 1) ^ 10

private def rkCnfEnc1 {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  10 * rkCnfE2 ops₁

private def rkCnfDmul {B₁ : ConnectiveSig} (ops₁ : BasisOps B₁) : Nat :=
  13 * rkCnfE2 ops₁ + 3

private def rkCnfDadd {B₁ : ConnectiveSig} (R₁ : List (FregeRule B₁))
    (hsound₁ : ruleSetSound R₁) (ops₁ : BasisOps B₁) : Nat :=
  13 * (Nat.log2 (rkCnfC2 R₁ hsound₁ ops₁ + 1) + rkCnfE2 ops₁) + 190

private def rkCnfCpow {B₁ B₂ : ConnectiveSig} (R₁ : List (FregeRule B₁))
    (hsound₁ : ruleSetSound R₁) (ops₁ : BasisOps B₁) (ops₂ : BasisOps B₂) : Nat :=
  2 ^ (rkCnfDadd R₁ hsound₁ ops₁ * (Nat.log2 ops₂.maxOpSize + 1))

private def rkCnfEpow {B₁ B₂ : ConnectiveSig} (ops₁ : BasisOps B₁) (ops₂ : BasisOps B₂) : Nat :=
  rkCnfDmul ops₁ * (Nat.log2 ops₂.maxOpSize + 1)

/-- **Reckhow CNF `p`-Simulation (`reckhow_cnf_p_simulates`):**
For ANY two complete propositional Frege systems `(B₁, R₁)` and `(B₂, R₂)` over arbitrary finite
Boolean bases and sound implicationally complete rule sets, `fregeCNFSystem sys₂ ops₂`
polynomially simulates `fregeCNFSystem sys₁ ops₁` in proof symbol size. -/
theorem reckhow_cnf_p_simulates {B₁ B₂ : ConnectiveSig}
    {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
    (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
    (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂) :
    PSimulates (fregeCNFSystem sys₂ ops₂) (fregeCNFSystem sys₁ ops₁) := by
  obtain ⟨kk₂⟩ := kalmarKernel_of_fregeSystem sys₂ ops₂
  refine ⟨basisCompileConst kk₂ * rkCnfCpow R₁ sys₁.sound ops₁ ops₂ * rkCnfCnc1 R₁ sys₁.sound ops₁ ^ 2,
    rkCnfEpow ops₁ ops₂ + 2 * rkCnfEnc1 ops₁, fun {n cnf} d => ?_⟩
  let d₀ : DAGFregeProof B₁ R₁ (cnfToBalBasis ops₁ cnf) := d
  let ψ := BForm.neg (cnfToBalBForm cnf)
  let N := d₀.dagSymbolSize + cnfSize cnf + n + 2
  have hN1 : 1 ≤ N := by omega
  have hd_le_N : d₀.dagSymbolSize + 1 ≤ N := by dsimp only [N]; omega
  have hZ_le_N : cnfSize cnf + 1 ≤ N := by dsimp only [N]; omega
  let dB := compileClosedDAGToBForm sys₁.sound d₀
  obtain ⟨p₁, hp₁_sz, _⟩ := (logDepthFrege_p_simulates_frege dB).1
  obtain ⟨pIff, hpIff_sz, hsp_sz⟩ := cnf_homIff_poly ops₁ cnf
  let p₂ := dagMP (dagIffMP pIff) p₁
  obtain ⟨π₀, hπ₀_sz, hπ₀_d⟩ := (logDepthFrege_p_simulates_frege p₂).2.2.1
  let d' := compileBProofToBasis ops₂ kk₂ π₀
  refine ⟨d', ?_⟩
  have hcd := compileClosedDAGToBForm_poly sys₁.sound d₀
  have hcd1 : dB.dagSize + 1 ≤ rkBasCcd B₁ R₁ sys₁.sound * N ^ rkBasEcd B₁ := by
    have h1 := Nat.le_trans (show dB.dagSize + 1 ≤ dB.dagSize + 2 by omega) hcd
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le_N _))
  have hp₁_N : p₁.dagSize ≤ rkBasCbb B₁ R₁ sys₁.sound * N ^ rkCnfE2 ops₁ := by
    have hp := Nat.pow_le_pow_left hcd1 40
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hle := Nat.le_trans hp₁_sz (Nat.mul_le_mul_left (2 * 10 ^ 115) hp)
    have he := Nat.pow_le_pow_right hN1
      (show rkBasEcd B₁ * 40 ≤ rkCnfE2 ops₁ by
        have h1 : rkBasEcd B₁ * 40 ≤ rkBasEbb B₁ := by dsimp only [rkBasEbb]; omega
        exact Nat.le_trans h1 (le_max_left _ _))
    change p₁.dagSize ≤ (2 * 10 ^ 115 * rkBasCcd B₁ R₁ sys₁.sound ^ 40) * N ^ rkCnfE2 ops₁
    rw [Nat.mul_assoc]
    exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
  have hpIff_N : pIff.dagSize ≤ cnfHomCres ops₁ * N ^ rkCnfE2 ops₁ :=
    Nat.le_trans hpIff_sz (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_left hZ_le_N (cnfHomEres ops₁)) (Nat.pow_le_pow_right hN1 (le_max_right _ _))))
  have hsp_N : (spiraBalance (dyadicToBForm (homBForm ops₁ ψ))).bSize ≤ cnfHomCsp ops₁ * N ^ rkCnfE2 ops₁ :=
    Nat.le_trans hsp_sz (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_left hZ_le_N (cnfHomEres ops₁)) (Nat.pow_le_pow_right hN1 (le_max_right _ _))))
  have hE2_pos : 1 ≤ rkCnfE2 ops₁ := by
    have h1 : 1 ≤ rkBasEbb B₁ := by dsimp only [rkBasEbb, rkBasEcd]; omega
    exact Nat.le_trans h1 (le_max_left _ _)
  have hψ_N : ψ.bSize ≤ 10 * N ^ rkCnfE2 ops₁ := by
    have h1 := bSize_cnfToBalBForm_le cnf
    have h3 : cnfSize cnf + 1 ≤ N ^ rkCnfE2 ops₁ :=
      Nat.le_trans hZ_le_N (by simpa using Nat.pow_le_pow_right hN1 hE2_pos)
    dsimp only [ψ, BForm.bSize] at *; omega
  have hp₂_sz : p₂.dagSize + 1 ≤ rkCnfC2 R₁ sys₁.sound ops₁ * N ^ rkCnfE2 ops₁ := by
    have hm1 := dagMP_size (dagIffMP pIff) p₁
    have hm2 := dagIffMP_size pIff
    have hNP : 1 ≤ N ^ rkCnfE2 ops₁ := Nat.pow_pos hN1
    have hraw : p₂.dagSize + 1 ≤
        p₁.dagSize + pIff.dagSize + 4 * (spiraBalance (dyadicToBForm (homBForm ops₁ ψ))).bSize +
          5 * ψ.bSize + 7 := by
      change p₂.dagSize = (dagIffMP pIff).dagSize + p₁.dagSize + ψ.bSize at hm1
      exact reckhow_p2_arith hm1 hm2
    have hsp4 : 4 * (spiraBalance (dyadicToBForm (homBForm ops₁ ψ))).bSize ≤
        5 * cnfHomCsp ops₁ * N ^ rkCnfE2 ops₁ := by
      have h1 := Nat.mul_le_mul_left 4 hsp_N
      have h45 : 4 * cnfHomCsp ops₁ ≤ 5 * cnfHomCsp ops₁ := Nat.mul_le_mul_right _ (by decide)
      refine Nat.le_trans h1 (Nat.le_trans (le_of_eq (Nat.mul_assoc 4 (cnfHomCsp ops₁) _).symm)
        (Nat.mul_le_mul_right _ h45))
    have hres5 : pIff.dagSize ≤ 5 * cnfHomCres ops₁ * N ^ rkCnfE2 ops₁ :=
      Nat.le_trans hpIff_N (Nat.mul_le_mul_right _ (Nat.le_trans (by rw [Nat.one_mul])
        (Nat.mul_le_mul_right (cnfHomCres ops₁) (by decide : 1 ≤ 5))))
    have hψ5 : 5 * ψ.bSize ≤ 50 * N ^ rkCnfE2 ops₁ := by
      have h1 := Nat.mul_le_mul_left 5 hψ_N
      refine Nat.le_trans h1 (le_of_eq ?_); rw [← Nat.mul_assoc]
    have h7 : 7 ≤ 15 * N ^ rkCnfE2 ops₁ := Nat.le_trans (by decide : 7 ≤ 15) (Nat.le_mul_of_pos_right 15 hNP)
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp₁_N hres5) hsp4) hψ5) h7
    have h65 : 50 * N ^ rkCnfE2 ops₁ + 15 * N ^ rkCnfE2 ops₁ = 65 * N ^ rkCnfE2 ops₁ := by rw [← Nat.add_mul]
    rw [Nat.add_assoc _ (50 * N ^ rkCnfE2 ops₁) (15 * N ^ rkCnfE2 ops₁), h65] at hsum
    refine Nat.le_trans hraw (Nat.le_trans hsum (le_of_eq ?_))
    dsimp only [rkCnfC2]; simp only [Nat.add_mul]
  have hp₂_le : p₂.dagSize + 1 ≤ (rkCnfC2 R₁ sys₁.sound ops₁ + 1) * N ^ rkCnfE2 ops₁ := by
    have := Nat.pow_pos hN1 (n := rkCnfE2 ops₁); rw [Nat.add_mul, Nat.one_mul]; omega
  have hπ₀_N : π₀.dagSize ≤ rkCnfCnc1 R₁ sys₁.sound ops₁ * N ^ rkCnfEnc1 ops₁ := by
    have hp := Nat.pow_le_pow_left hp₂_le 10
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (rkCnfE2 ops₁) 10] at hp
    change π₀.dagSize ≤ (2 * 10 ^ 11 * (rkCnfC2 R₁ sys₁.sound ops₁ + 1) ^ 10) * N ^ (10 * rkCnfE2 ops₁)
    rw [Nat.mul_assoc]
    exact Nat.le_trans hπ₀_sz (Nat.mul_le_mul_left _ hp)
  have hlog_p2 : Nat.log2 (p₂.dagSize + 1) ≤
      rkCnfE2 ops₁ * Nat.log2 N + (Nat.log2 (rkCnfC2 R₁ sys₁.sound ops₁ + 1) + rkCnfE2 ops₁) := by
    have h0 := log2_le_of_le_mul_pow hN1 hp₂_sz
    omega
  have hψ_d_N : ψ.bDepth ≤ 3 * Nat.log2 N + 5 := by
    have h1 := bDepth_neg_cnfToBalBForm_le cnf
    have h2 := nat_log2_mono hZ_le_N
    dsimp only [ψ]; omega
  have hdep_le : π₀.dagMaxDepth + 1 ≤ rkCnfDmul ops₁ * Nat.log2 N + rkCnfDadd R₁ sys₁.sound ops₁ := by
    change π₀.dagMaxDepth ≤ max ψ.bDepth (13 * Nat.log2 (p₂.dagSize + 1) + 145) + 40 at hπ₀_d
    exact reckhow_cnf_dep_arith hπ₀_d hlog_p2 hψ_d_N hE2_pos
  have hpowM : ops₂.maxOpSize ^ (π₀.dagMaxDepth + 1) ≤
      rkCnfCpow R₁ sys₁.sound ops₁ ops₂ * N ^ rkCnfEpow ops₁ ops₂ :=
    Nat.le_trans (Nat.pow_le_pow_right (one_le_maxOpSize ops₂) hdep_le)
      (pow_log2_poly ops₂.maxOpSize (rkCnfDmul ops₁) (rkCnfDadd R₁ sys₁.sound ops₁) N hN1)
  have hsq : π₀.dagSize ^ 2 ≤ rkCnfCnc1 R₁ sys₁.sound ops₁ ^ 2 * N ^ (2 * rkCnfEnc1 ops₁) := by
    have hp := Nat.pow_le_pow_left hπ₀_N 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (rkCnfEnc1 ops₁) 2] at hp; exact hp
  exact reckhow_fin_le (compileBProofToBasis_size ops₂ kk₂ π₀) hpowM hsq

/-- **Reckhow's Complete Basis & Rule-Set Invariance Theorem (`reckhow_all_complete_frege_systems_p_equiv`):**
1. **Arbitrary `(B₁, R₁) ≡_p (B₂, R₂)`:** Any two complete Frege systems over arbitrary finite
   Boolean bases and sound implicationally complete rule sets are mutually `p`-equivalent.
2. **Extracted Canonical Operators:** Using `extractBasisOps sys.funcComplete` alone yields
   `CNFPEquiv` across all `FregeSystem` pairs without needing user-supplied `BasisOps`.
3. **Four Concrete Universal Bases:** `deMorganFregeSystem` (`{¬, ∧, ∨}`),
   `implicationNegFregeSystem` (`{¬, →}`), `nandFregeSystem` (`{NAND}`), and
   `xorAndOneFregeSystem` (`{⊕, ∧, ⊤}`) are pairwise `p`-equivalent (`CNFPEquiv`). -/
theorem reckhow_all_complete_frege_systems_p_equiv :
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
        (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
      CNFPEquiv (fregeCNFSystem sys₁ ops₁) (fregeCNFSystem sys₂ ops₂)) ∧
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (sys₂ : FregeSystem B₂ R₂),
      CNFPEquiv
        (fregeCNFSystem sys₁ (extractBasisOps sys₁.funcComplete))
        (fregeCNFSystem sys₂ (extractBasisOps sys₂.funcComplete))) ∧
    (CNFPEquiv (fregeCNFSystem deMorganFregeSystem deMorganOps)
        (fregeCNFSystem implicationNegFregeSystem implicationNegOps) ∧
     CNFPEquiv (fregeCNFSystem implicationNegFregeSystem implicationNegOps)
        (fregeCNFSystem nandFregeSystem nandOps) ∧
     CNFPEquiv (fregeCNFSystem nandFregeSystem nandOps)
        (fregeCNFSystem xorAndOneFregeSystem xorAndOneOps) ∧
     CNFPEquiv (fregeCNFSystem deMorganFregeSystem deMorganOps)
        (fregeCNFSystem xorAndOneFregeSystem xorAndOneOps)) :=
  ⟨fun sys₁ ops₁ sys₂ ops₂ =>
      ⟨reckhow_cnf_p_simulates sys₂ ops₂ sys₁ ops₁, reckhow_cnf_p_simulates sys₁ ops₁ sys₂ ops₂⟩,
   fun sys₁ sys₂ =>
      ⟨reckhow_cnf_p_simulates sys₂ _ sys₁ _, reckhow_cnf_p_simulates sys₁ _ sys₂ _⟩,
   ⟨⟨reckhow_cnf_p_simulates _ _ _ _, reckhow_cnf_p_simulates _ _ _ _⟩,
    ⟨reckhow_cnf_p_simulates _ _ _ _, reckhow_cnf_p_simulates _ _ _ _⟩,
    ⟨reckhow_cnf_p_simulates _ _ _ _, reckhow_cnf_p_simulates _ _ _ _⟩,
    ⟨reckhow_cnf_p_simulates _ _ _ _, reckhow_cnf_p_simulates _ _ _ _⟩⟩⟩

end ReckhowBasisIndependenceMain

end PNP.ReckhowBasisIndependence
