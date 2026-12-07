/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussFregePHPPolyProof
import PNP.AC02FregeWRPBarrier

/-!
# Ben-Sasson Constant-Depth `AC⁰`-Frege `Tseitin` Lower Bounds & `AC⁰`-Frege `⊊_p` `AC⁰[2]`-Frege

Formalizes Ben-Sasson (2002, *Comput. Complex.* 11(3–4):109–136,
"Hard examples for the bounded depth Frege proof system"),
Maciel–Pitassi (1998), and Krajíček (1995) constant-depth `AC⁰`-Frege lower bounds for bounded-degree
`Tseitin` contradictions and the resulting unconditional exponential separation between `AC⁰`-Frege
and `AC⁰[2]`-Frege.

Prior-art attribution:
- `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`, `Logics/Propositional/Frege.lean`)
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`)

## Main Results

1. **Constant-Depth Substitution Closure & CNF Pullback (`Section 1`):**
   - `substAC02` and `ac0Frege_subst_depth_size`: substituting XOR-free formulas of depth `≤ d₀` and
     size `≤ s₀` into a depth-`d`, size-`S` `AC⁰`-Frege derivation yields a valid depth-`(d + d₀)`,
     size-`≤ S · s₀` `AC⁰`-Frege derivation.
   - `ac0Frege_cnf_pullback`: pulling back refutations across constant-depth formula substitutions
     whenever each substituted clause of the target CNF is derivable from the source CNF in bounded
     depth and size.
2. **Bijective Functional-Onto-PHP (`fOntoPhpCNF`) Exponential Lower Bound (`Section 2`):**
   - Extends `PNP.AC0FregePHPKEval.keval_step_sound` to `fOntoPhpCNF n` (adding hole-surjectivity
     and pigeon-functionality clauses) via `fOntoPhp_keval_step_sound`, yielding
     `ac0Frege_fOntoPhp_exponential_lower_bound`.
3. **Ben-Sasson Bounded-Degree `Tseitin` Graph, Contradictions, & Substitution (`Section 3`):**
   - Constructs `benSassonGraph n` (`Δ ≤ 3`, `2(n+1)n` vertices, total odd charge `2n + 1`),
     `benSassonTseitin n` (`benSassonTseitin_unsat`, `benSassonTseitin_width_le`), and the
     constant-depth formula substitution `benSassonSubst n` (`depth ≤ 1`, `size ≤ n + 2`,
     `hasNoXor = true`) over `fOntoPhpCNF n`.
   - `PNP.AC0FregeTseitinSeparations` derives every substituted Tseitin axiom from `fOntoPhpCNF n`
     and proves `ac0Frege_tseitin_exponential_lower_bound` and `ac02Frege_strictly_p_dominates_ac0Frege`.
-/

namespace PNP.AC0FregeTseitinCore

open PNP.PigeonholeTreeResolution
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPSwitching
open PNP.AC0FregePHPKEval
open PNP.AC0FregePHPLowerBound
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.AC02FregeWRPBarrier

/-! ### Section 1: Constant-Depth Substitution Closure & CNF Pullback -/

/-- Substitute XOR-free or general `AC02Formula m` expressions for variables `Fin n → AC02Formula m`
inside an `AC02Formula n`. -/
def substAC02 {n m : Nat} (σ : Fin n → AC02Formula m) : AC02Formula n → AC02Formula m
  | .var v => σ v
  | .const b => .const b
  | .neg φ => .neg (substAC02 σ φ)
  | .andList fs => .andList (substList fs)
  | .orList fs => .orList (substList fs)
  | .xorList fs => .xorList (substList fs)
where
  -- Map `substAC02 σ` structurally across a formula list.
  substList : List (AC02Formula n) → List (AC02Formula m)
    | [] => []
    | f :: fs => substAC02 σ f :: substList fs

private theorem substList_eq_map {n m : Nat} (σ : Fin n → AC02Formula m)
    (fs : List (AC02Formula n)) :
    substAC02.substList σ fs = fs.map (substAC02 σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change substAC02 σ f :: substAC02.substList σ fs = substAC02 σ f :: fs.map (substAC02 σ)
    rw [ih]

mutual
  /-- Semantic pullback of `substAC02`: evaluating `substAC02 σ φ` at `a` equals evaluating `φ`
  at the pullback assignment `v ↦ (σ v).eval a`. -/
  theorem substAC02_eval {n m : Nat} (σ : Fin n → AC02Formula m) (a : Fin m → Bool) :
      ∀ φ : AC02Formula n, (substAC02 σ φ).eval a = φ.eval (fun v => (σ v).eval a)
    | .var _ => rfl
    | .const _ => rfl
    | .neg ψ => by
      dsimp only [substAC02, AC02Formula.eval]
      rw [substAC02_eval σ a ψ]
    | .andList fs => by
      dsimp only [substAC02, AC02Formula.eval]
      exact substAC02_evalAnd σ a fs
    | .orList fs => by
      dsimp only [substAC02, AC02Formula.eval]
      exact substAC02_evalOr σ a fs
    | .xorList fs => by
      dsimp only [substAC02, AC02Formula.eval]
      exact substAC02_evalXor σ a fs

  /-- Structural helper for `andList` inside `substAC02_eval`. -/
  private theorem substAC02_evalAnd {n m : Nat} (σ : Fin n → AC02Formula m) (a : Fin m → Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.eval.evalAnd a (substAC02.substList σ fs) =
          AC02Formula.eval.evalAnd (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
      dsimp only [substAC02.substList, AC02Formula.eval.evalAnd]
      rw [substAC02_eval σ a f, substAC02_evalAnd σ a rest]

  /-- Structural helper for `orList` inside `substAC02_eval`. -/
  private theorem substAC02_evalOr {n m : Nat} (σ : Fin n → AC02Formula m) (a : Fin m → Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.eval.evalOr a (substAC02.substList σ fs) =
          AC02Formula.eval.evalOr (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
      dsimp only [substAC02.substList, AC02Formula.eval.evalOr]
      rw [substAC02_eval σ a f, substAC02_evalOr σ a rest]

  /-- Structural helper for `xorList` inside `substAC02_eval`. -/
  private theorem substAC02_evalXor {n m : Nat} (σ : Fin n → AC02Formula m) (a : Fin m → Bool) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.eval.evalXor a (substAC02.substList σ fs) =
          AC02Formula.eval.evalXor (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
      dsimp only [substAC02.substList, AC02Formula.eval.evalXor]
      rw [substAC02_eval σ a f, substAC02_evalXor σ a rest]
end

private theorem allNoXor_map {n m : Nat} (σ : Fin n → AC02Formula m)
    (_hσ : ∀ v, (σ v).hasNoXor = true) (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs, f.hasNoXor = true → (substAC02 σ f).hasNoXor = true) :
    AC02Formula.hasNoXor.allNoXor fs = true →
    AC02Formula.hasNoXor.allNoXor (substAC02.substList σ fs) = true := by
  induction fs with
  | nil => intro _; rfl
  | cons f rest ih_list =>
    intro hall
    dsimp only [AC02Formula.hasNoXor.allNoXor, substAC02.substList] at hall ⊢
    rw [Bool.and_eq_true] at hall ⊢
    exact ⟨ih f List.mem_cons_self hall.1,
      ih_list (fun g hg => ih g (List.mem_cons_of_mem f hg)) hall.2⟩

/-- Substituting XOR-free formulas preserves `hasNoXor = true`. -/
theorem substAC02_hasNoXor {n m : Nat} (σ : Fin n → AC02Formula m)
    (hσ : ∀ v, (σ v).hasNoXor = true) :
    ∀ φ : AC02Formula n, φ.hasNoXor = true → (substAC02 σ φ).hasNoXor = true
  | .var v, _ => hσ v
  | .const _, _ => rfl
  | .neg ψ, h => by
    dsimp only [substAC02, AC02Formula.hasNoXor] at h ⊢
    exact substAC02_hasNoXor σ hσ ψ h
  | .andList fs, h => by
    dsimp only [substAC02, AC02Formula.hasNoXor] at h ⊢
    exact allNoXor_map σ hσ fs (fun f _ hf => substAC02_hasNoXor σ hσ f hf) h
  | .orList fs, h => by
    dsimp only [substAC02, AC02Formula.hasNoXor] at h ⊢
    exact allNoXor_map σ hσ fs (fun f _ hf => substAC02_hasNoXor σ hσ f hf) h
  | .xorList _, h => by cases h

private theorem maxDepth_substList_le {n m : Nat} (σ : Fin n → AC02Formula m) (d₀ : Nat)
    (_hd₀ : ∀ v, (σ v).depth ≤ d₀) (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs, (substAC02 σ f).depth ≤ f.depth + d₀) :
    AC02Formula.depth.maxDepth (substAC02.substList σ fs) ≤
      AC02Formula.depth.maxDepth fs + d₀ := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f rest ih_list =>
    dsimp only [substAC02.substList, AC02Formula.depth.maxDepth]
    have hf := ih f List.mem_cons_self
    have hr := ih_list (fun g hg => ih g (List.mem_cons_of_mem f hg))
    omega

/-- Depth bound under `substAC02`: substituting depth-`≤ d₀` formulas increases formula depth by
at most `d₀`. -/
theorem substAC02_depth_le {n m : Nat} (σ : Fin n → AC02Formula m) (d₀ : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) :
    ∀ φ : AC02Formula n, (substAC02 σ φ).depth ≤ φ.depth + d₀
  | .var v => by
    dsimp only [substAC02, AC02Formula.depth]
    have hv := hd₀ v
    omega
  | .const _ => Nat.zero_le _
  | .neg ψ => by
    dsimp only [substAC02, AC02Formula.depth]
    exact substAC02_depth_le σ d₀ hd₀ ψ
  | .andList fs => by
    dsimp only [substAC02, AC02Formula.depth]
    have hm := maxDepth_substList_le σ d₀ hd₀ fs (fun f _ => substAC02_depth_le σ d₀ hd₀ f)
    omega
  | .orList fs => by
    dsimp only [substAC02, AC02Formula.depth]
    have hm := maxDepth_substList_le σ d₀ hd₀ fs (fun f _ => substAC02_depth_le σ d₀ hd₀ f)
    omega
  | .xorList fs => by
    dsimp only [substAC02, AC02Formula.depth]
    have hm := maxDepth_substList_le σ d₀ hd₀ fs (fun f _ => substAC02_depth_le σ d₀ hd₀ f)
    omega

private theorem AC02Formula_size_pos {n : Nat} : ∀ φ : AC02Formula n, 1 ≤ φ.size
  | .var _ => Nat.le_refl 1
  | .const _ => Nat.le_refl 1
  | .neg ψ => by dsimp only [AC02Formula.size]; omega
  | .andList _ => by dsimp only [AC02Formula.size]; omega
  | .orList _ => by dsimp only [AC02Formula.size]; omega
  | .xorList _ => by dsimp only [AC02Formula.size]; omega

private theorem sumSize_substList_le {n m : Nat} (σ : Fin n → AC02Formula m) (s₀ : Nat)
    (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs, (substAC02 σ f).size ≤ f.size * s₀) :
    AC02Formula.size.sumSize (substAC02.substList σ fs) ≤
      AC02Formula.size.sumSize fs * s₀ := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f rest ih_list =>
    dsimp only [substAC02.substList, AC02Formula.size.sumSize]
    have hf := ih f List.mem_cons_self
    have hr := ih_list (fun g hg => ih g (List.mem_cons_of_mem f hg))
    rw [Nat.add_mul]
    omega

/-- Size bound under `substAC02`: substituting size-`≤ s₀` formulas multiplies AST symbol size
by at most `s₀` (for `1 ≤ s₀`). -/
theorem substAC02_size_le {n m : Nat} (σ : Fin n → AC02Formula m) (s₀ : Nat)
    (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀) :
    ∀ φ : AC02Formula n, (substAC02 σ φ).size ≤ φ.size * s₀
  | .var v => by
    dsimp only [substAC02, AC02Formula.size]
    rw [Nat.one_mul]
    exact hs₀ v
  | .const _ => by
    dsimp only [substAC02, AC02Formula.size]
    rw [Nat.one_mul]
    exact hs₀_pos
  | .neg ψ => by
    dsimp only [substAC02, AC02Formula.size]
    have hψ := substAC02_size_le σ s₀ hs₀_pos hs₀ ψ
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | .andList fs => by
    dsimp only [substAC02, AC02Formula.size]
    have hm := sumSize_substList_le σ s₀ fs (fun f _ => substAC02_size_le σ s₀ hs₀_pos hs₀ f)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | .orList fs => by
    dsimp only [substAC02, AC02Formula.size]
    have hm := sumSize_substList_le σ s₀ fs (fun f _ => substAC02_size_le σ s₀ hs₀_pos hs₀ f)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | .xorList fs => by
    dsimp only [substAC02, AC02Formula.size]
    have hm := sumSize_substList_le σ s₀ fs (fun f _ => substAC02_size_le σ s₀ hs₀_pos hs₀ f)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Apply `substAC02 σ` to every formula in an `AC0Sequent n`. -/
def substSeq {n m : Nat} (σ : Fin n → AC02Formula m) (S : AC0Sequent n) : AC0Sequent m where
  lhs := S.lhs.map (substAC02 σ)
  rhs := S.rhs.map (substAC02 σ)

private theorem maxDepth_map_subst_le {n m : Nat} (σ : Fin n → AC02Formula m) (d₀ : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (fs : List (AC02Formula n)) :
    AC02Formula.depth.maxDepth (fs.map (substAC02 σ)) ≤
      AC02Formula.depth.maxDepth fs + d₀ := by
  rw [← substList_eq_map]
  exact maxDepth_substList_le σ d₀ hd₀ fs (fun f _ => substAC02_depth_le σ d₀ hd₀ f)

private theorem sumSize_map_subst_le {n m : Nat} (σ : Fin n → AC02Formula m) (s₀ : Nat)
    (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀) (fs : List (AC02Formula n)) :
    AC02Formula.size.sumSize (fs.map (substAC02 σ)) ≤
      AC02Formula.size.sumSize fs * s₀ := by
  rw [← substList_eq_map]
  exact sumSize_substList_le σ s₀ fs (fun f _ => substAC02_size_le σ s₀ hs₀_pos hs₀ f)

/-- Depth bound for `substSeq σ S`. -/
theorem substSeq_depth_le {n m : Nat} (σ : Fin n → AC02Formula m) (d₀ : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (S : AC0Sequent n) :
    (substSeq σ S).depth ≤ S.depth + d₀ := by
  dsimp only [AC0Sequent.depth, substSeq]
  have hL := maxDepth_map_subst_le σ d₀ hd₀ S.lhs
  have hR := maxDepth_map_subst_le σ d₀ hd₀ S.rhs
  omega

/-- Size bound for `substSeq σ S`. -/
theorem substSeq_size_le {n m : Nat} (σ : Fin n → AC02Formula m) (s₀ : Nat)
    (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀) (S : AC0Sequent n) :
    (substSeq σ S).size ≤ S.size * s₀ := by
  dsimp only [AC0Sequent.size, substSeq]
  have hL := sumSize_map_subst_le σ s₀ hs₀_pos hs₀ S.lhs
  have hR := sumSize_map_subst_le σ s₀ hs₀_pos hs₀ S.rhs
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Preserving `hasNoXor` on `substSeq σ S`. -/
theorem substSeq_hasNoXor {n m : Nat} (σ : Fin n → AC02Formula m)
    (hσ : ∀ v, (σ v).hasNoXor = true) {S : AC0Sequent n} (hS : S.hasNoXor = true) :
    (substSeq σ S).hasNoXor = true := by
  dsimp only [AC0Sequent.hasNoXor, substSeq] at hS ⊢
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hS ⊢
  constructor
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact substAC02_hasNoXor σ hσ f (hS.1 f hf)
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact substAC02_hasNoXor σ hσ f (hS.2 f hf)

/-- Remap line indices inside an `AC0FregeStep n`. -/
def mapIdxAC0FregeStep {n : Nat} (idxMap : Nat → Nat) : AC0FregeStep n → AC0FregeStep n
  | .ax φ => .ax φ
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (idxMap i) Γ' Δ'
  | .cut i j φ Γ Δ => .cut (idxMap i) (idxMap j) φ Γ Δ
  | .negL i φ Γ Δ => .negL (idxMap i) φ Γ Δ
  | .negR i φ Γ Δ => .negR (idxMap i) φ Γ Δ
  | .andL i k fs Γ Δ => .andL (idxMap i) k fs Γ Δ
  | .andR idxs fs Γ Δ => .andR (idxs.map idxMap) fs Γ Δ
  | .orL idxs fs Γ Δ => .orL (idxs.map idxMap) fs Γ Δ
  | .orR i k fs Γ Δ => .orR (idxMap i) k fs Γ Δ

private theorem mapIdxAC0FregeStep_sequent {n : Nat} (f : Nat → Nat) (s : AC0FregeStep n) :
    (mapIdxAC0FregeStep f s).sequent = s.sequent := by
  cases s <;> rfl

private def listAt? {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?

private theorem zip_map_fst_all {α : Type} (f : Nat → Nat) (xs : List Nat) (ys : List α)
    (p : Nat → α → Bool) (q : Nat → α → Bool)
    (hp : ∀ (k : Nat) (y : α), p k y = true → q (f k) y = true) :
    ((xs.zip ys).all (fun pr => p pr.1 pr.2) = true) →
    (((xs.map f).zip ys).all (fun pr => q pr.1 pr.2) = true) := by
  induction xs generalizing ys with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases ys with
    | nil => intro _; rfl
    | cons y ys =>
      intro hall
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
      exact ⟨hp x y hall.1, ih ys hall.2⟩

private theorem mapIdxAC0FregeStep_isValid {n : Nat} {cnf : CNF n} (off : Nat)
    (pre pref : List (AC0Sequent n)) (hpre : pre.length = off)
    {s : AC0FregeStep n} (hv : s.isValid cnf pref = true) :
    (mapIdxAC0FregeStep (· + off) s).isValid cnf (pre ++ pref) = true := by
  have hget : ∀ i S, pref[i]? = some S → listAt? (pre ++ pref) (i + off) = some S := by
    intro i S hi
    have hlt : i < pref.length := (List.getElem?_eq_some_iff.mp hi).1
    dsimp only [listAt?]
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel]
    exact hi
  cases s with
  | ax φ => exact hv
  | hyp c => exact hv
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    cases hi : pref[i]? with
    | none => rw [hi] at hv; cases hv
    | some S =>
      rw [hi] at hv
      have hi' := hget i S hi
      dsimp only [listAt?] at hi'
      rw [hi']
      exact hv
  | cut i j φ Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have h1 := hget i _ hv.1
    have h2 := hget j _ hv.2
    dsimp only [listAt?] at h1 h2
    exact ⟨h1, h2⟩
  | negL i φ Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    rw [decide_eq_true_eq] at hv ⊢
    have h1 := hget i _ hv
    dsimp only [listAt?] at h1
    exact h1
  | negR i φ Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    rw [decide_eq_true_eq] at hv ⊢
    have h1 := hget i _ hv
    dsimp only [listAt?] at h1
    exact h1
  | andL i k fs Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have h1 := hget i _ hv.2
    dsimp only [listAt?] at h1
    exact ⟨hv.1, h1⟩
  | andR idxs fs Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨⟨by rw [List.length_map]; exact hv.1.1, hv.1.2⟩, ?_⟩
    exact zip_map_fst_all (· + off) idxs fs
      (fun k f => decide (pref[k]? = some ⟨Γ, f :: Δ⟩))
      (fun k f => decide (listAt? (pre ++ pref) k = some ⟨Γ, f :: Δ⟩))
      (fun k f hk => decide_eq_true (hget k _ (of_decide_eq_true hk))) hv.2
  | orL idxs fs Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨⟨by rw [List.length_map]; exact hv.1.1, hv.1.2⟩, ?_⟩
    exact zip_map_fst_all (· + off) idxs fs
      (fun k f => decide (pref[k]? = some ⟨f :: Γ, Δ⟩))
      (fun k f => decide (listAt? (pre ++ pref) k = some ⟨f :: Γ, Δ⟩))
      (fun k f hk => decide_eq_true (hget k _ (of_decide_eq_true hk))) hv.2
  | orR i k fs Γ Δ =>
    dsimp only [mapIdxAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have h1 := hget i _ hv.2
    dsimp only [listAt?] at h1
    exact ⟨hv.1, h1⟩

/-- Substitute `σ : Fin n → AC02Formula m` and remap line indices inside a non-`hyp`
`AC0FregeStep n`. -/
def substAC0FregeStep {n m : Nat} (σ : Fin n → AC02Formula m) (idxMap : Nat → Nat) :
    AC0FregeStep n → AC0FregeStep m
  | .ax φ => .ax (substAC02 σ φ)
  | .hyp _ => .constTrueR
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (idxMap i) (Γ'.map (substAC02 σ)) (Δ'.map (substAC02 σ))
  | .cut i j φ Γ Δ =>
    .cut (idxMap i) (idxMap j) (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negL i φ Γ Δ => .negL (idxMap i) (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negR i φ Γ Δ => .negR (idxMap i) (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andL i k fs Γ Δ =>
    .andL (idxMap i) k (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andR idxs fs Γ Δ =>
    .andR (idxs.map idxMap) (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orL idxs fs Γ Δ =>
    .orL (idxs.map idxMap) (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orR i k fs Γ Δ =>
    .orR (idxMap i) k (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))

private theorem getD_map_lt {α β : Type} (g : α → β) (dα : α) (dβ : β)
    (xs : List α) {k : Nat} (hk : k < xs.length) :
    (xs.map g).getD k dβ = g (xs.getD k dα) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

private theorem substAC0FregeStep_sequent {n m : Nat}
    (σ : Fin n → AC02Formula m) (idxMap : Nat → Nat)
    {s : AC0FregeStep n} (hnonhyp : ∀ c, s ≠ .hyp c) :
    (substAC0FregeStep σ idxMap s).sequent = substSeq σ s.sequent := by
  cases s with
  | hyp c => exact False.elim (hnonhyp c rfl)
  | ax φ => rfl
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' => rfl
  | cut i j φ Γ Δ => rfl
  | negL i φ Γ Δ => rfl
  | negR i φ Γ Δ => rfl
  | andL i k fs Γ Δ =>
    simp only [substAC0FregeStep, AC0FregeStep.sequent, substSeq, substAC02,
      List.map_cons, substList_eq_map]
  | andR idxs fs Γ Δ =>
    simp only [substAC0FregeStep, AC0FregeStep.sequent, substSeq, substAC02,
      List.map_cons, substList_eq_map]
  | orL idxs fs Γ Δ =>
    simp only [substAC0FregeStep, AC0FregeStep.sequent, substSeq, substAC02,
      List.map_cons, substList_eq_map]
  | orR i k fs Γ Δ =>
    simp only [substAC0FregeStep, AC0FregeStep.sequent, substSeq, substAC02,
      List.map_cons, substList_eq_map]

private theorem all_hasNoXor_map {n m : Nat} (σ : Fin n → AC02Formula m)
    (hσ : ∀ v, (σ v).hasNoXor = true) (fs : List (AC02Formula n))
    (hf : fs.all AC02Formula.hasNoXor = true) :
    (fs.map (substAC02 σ)).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true] at hf ⊢
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact substAC02_hasNoXor σ hσ y (hf y hy)

private theorem listSubsetBool_ac0_map {n m : Nat} (g : AC02Formula n → AC02Formula m)
    (xs ys : List (AC02Formula n))
    (h : @listSubsetBool (AC02Formula n) instDecEqAC02FormulaCF xs ys = true) :
    @listSubsetBool (AC02Formula m) instDecEqAC02FormulaCF (xs.map g) (ys.map g) = true := by
  rw [listSubsetBool_ac0_eq_true_iff] at h ⊢
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map_of_mem (h a ha)

private theorem zip_map_both_all {α β : Type} (f : Nat → Nat) (g : α → β)
    (xs : List Nat) (ys : List α) (p : Nat → α → Bool) (q : Nat → β → Bool)
    (hp : ∀ (k : Nat) (y : α), p k y = true → q (f k) (g y) = true) :
    ((xs.zip ys).all (fun pr => p pr.1 pr.2) = true) →
    (((xs.map f).zip (ys.map g)).all (fun pr => q pr.1 pr.2) = true) := by
  induction xs generalizing ys with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases ys with
    | nil => intro _; rfl
    | cons y ys =>
      intro hall
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
      exact ⟨hp x y hall.1, ih ys hall.2⟩

private theorem substAC0FregeStep_isValid {n m : Nat} {cnf : CNF n} {cnf' : CNF m}
    (σ : Fin n → AC02Formula m) (hσ : ∀ v, (σ v).hasNoXor = true)
    (idxMap : Nat → Nat) (prev : List (AC0Sequent n)) (outPrev : List (AC0Sequent m))
    (hmap : ∀ k S, prev[k]? = some S → outPrev[idxMap k]? = some (substSeq σ S))
    {s : AC0FregeStep n} (hnonhyp : ∀ c, s ≠ .hyp c)
    (hv : s.isValid cnf prev = true) :
    (substAC0FregeStep σ idxMap s).isValid cnf' outPrev = true := by
  cases s with
  | hyp c => exact False.elim (hnonhyp c rfl)
  | ax φ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    exact substAC02_hasNoXor σ hσ φ hv
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    cases hi : prev[i]? with
    | none => rw [hi] at hv; cases hv
    | some S =>
      rw [hi] at hv
      simp only [Bool.and_eq_true] at hv
      rw [hmap i S hi]
      simp only [substSeq, Bool.and_eq_true]
      exact ⟨⟨⟨listSubsetBool_ac0_map (substAC02 σ) S.lhs Γ' hv.1.1.1,
        listSubsetBool_ac0_map (substAC02 σ) S.rhs Δ' hv.1.1.2⟩,
        all_hasNoXor_map σ hσ Γ' hv.1.2⟩,
        all_hasNoXor_map σ hσ Δ' hv.2⟩
  | cut i j φ Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv ⊢
    exact ⟨hmap i _ hv.1, hmap j _ hv.2⟩
  | negL i φ Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    rw [decide_eq_true_eq] at hv ⊢
    exact hmap i _ hv
  | negR i φ Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    rw [decide_eq_true_eq] at hv ⊢
    exact hmap i _ hv
  | andL i k fs Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have hk : k < fs.length := hv.1.1
    refine ⟨⟨by rw [List.length_map]; exact hk, all_hasNoXor_map σ hσ fs hv.1.2⟩, ?_⟩
    have hm := hmap i _ hv.2
    dsimp only [substSeq] at hm
    change outPrev[idxMap i]? = some
      { lhs := (fs.map (substAC02 σ)).getD k (.const false) :: Γ.map (substAC02 σ),
        rhs := Δ.map (substAC02 σ) }
    rw [getD_map_lt (substAC02 σ) (.const false) (.const false) fs hk]
    exact hm
  | andR idxs fs Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨⟨⟨by rw [List.length_map, List.length_map]; exact hv.1.1.1,
      all_hasNoXor_map σ hσ Γ hv.1.1.2⟩, all_hasNoXor_map σ hσ Δ hv.1.2⟩, ?_⟩
    exact zip_map_both_all idxMap (substAC02 σ) idxs fs
      (fun k f => decide (prev[k]? = some ⟨Γ, f :: Δ⟩))
      (fun k f => decide (outPrev[k]? = some ⟨Γ.map (substAC02 σ), f :: Δ.map (substAC02 σ)⟩))
      (fun k f hk => decide_eq_true (hmap k _ (of_decide_eq_true hk))) hv.2
  | orL idxs fs Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨⟨⟨by rw [List.length_map, List.length_map]; exact hv.1.1.1,
      all_hasNoXor_map σ hσ Γ hv.1.1.2⟩, all_hasNoXor_map σ hσ Δ hv.1.2⟩, ?_⟩
    exact zip_map_both_all idxMap (substAC02 σ) idxs fs
      (fun k f => decide (prev[k]? = some ⟨f :: Γ, Δ⟩))
      (fun k f => decide (outPrev[k]? = some ⟨f :: Γ.map (substAC02 σ), Δ.map (substAC02 σ)⟩))
      (fun k f hk => decide_eq_true (hmap k _ (of_decide_eq_true hk))) hv.2
  | orR i k fs Γ Δ =>
    dsimp only [substAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    have hk : k < fs.length := hv.1.1
    refine ⟨⟨by rw [List.length_map]; exact hk, all_hasNoXor_map σ hσ fs hv.1.2⟩, ?_⟩
    have hm := hmap i _ hv.2
    dsimp only [substSeq] at hm
    change outPrev[idxMap i]? = some
      { lhs := Γ.map (substAC02 σ),
        rhs := (fs.map (substAC02 σ)).getD k (.const false) :: Δ.map (substAC02 σ) }
    rw [getD_map_lt (substAC02 σ) (.const false) (.const false) fs hk]
    exact hm

private theorem ac0FregeRun_subst_eq {n m : Nat} (σ : Fin n → AC02Formula m)
    (prev : List (AC0Sequent n)) (steps : List (AC0FregeStep n))
    (hv : ac0FregeStepsValid ([] : CNF n) prev steps = true) :
    ac0FregeRun (prev.map (substSeq σ)) (steps.map (substAC0FregeStep σ id)) =
      (ac0FregeRun prev steps).map (substSeq σ) := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
    have hs_nh : ∀ c, s ≠ .hyp c := by
      intro c hc
      rw [hc] at hv
      cases hv.1
    simp only [List.map_cons, ac0FregeRun]
    rw [substAC0FregeStep_sequent σ id hs_nh]
    have hcons := ih (prev ++ [s.sequent]) hv.2
    rw [List.map_append, List.map_singleton] at hcons
    exact hcons

private theorem ac0FregeRun_pure_no_hyp {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid [] prev steps = true →
      ∀ s ∈ steps, ∀ c, s ≠ .hyp c
  | [], _, _, _, hs, _, _ => by cases hs
  | s :: ss, prev, hv, t, ht, c, htc => by
    dsimp only [ac0FregeStepsValid] at hv
    rw [Bool.and_eq_true] at hv
    rcases List.mem_cons.mp ht with rfl | hrest
    · rw [htc] at hv
      cases hv.1
    · exact ac0FregeRun_pure_no_hyp ss (prev ++ [s.sequent]) hv.2 t hrest c htc

private theorem ac0Frege_foldl_depth_subst_le {n m : Nat} (σ : Fin n → AC02Formula m) (d₀ : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (l : List (AC0Sequent n)) (acc : Nat) :
    (l.map (substSeq σ)).foldl (fun a S => max a S.depth) acc ≤
      max acc (l.foldl (fun a S => max a S.depth) 0 + d₀) := by
  induction l generalizing acc with
  | nil =>
    rw [List.map_nil, List.foldl_nil, List.foldl_nil]
    exact Nat.le_max_left _ _
  | cons S ss ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hmon2 : ∀ (xs : List (AC0Sequent n)) (k : Nat),
        xs.foldl (fun a T => max a T.depth) k = max k (xs.foldl (fun a T => max a T.depth) 0) := by
      intro xs
      induction xs with
      | nil => intro k; dsimp only [List.foldl_nil]; omega
      | cons x xs ihx =>
        intro k
        dsimp only [List.foldl_cons]
        rw [ihx (max k x.depth), ihx (max 0 x.depth)]
        omega
    have hmon2m : ∀ (xs : List (AC0Sequent m)) (k : Nat),
        xs.foldl (fun a T => max a T.depth) k = max k (xs.foldl (fun a T => max a T.depth) 0) := by
      intro xs
      induction xs with
      | nil => intro k; dsimp only [List.foldl_nil]; omega
      | cons x xs ihx =>
        intro k
        dsimp only [List.foldl_cons]
        rw [ihx (max k x.depth), ihx (max 0 x.depth)]
        omega
    have h0 := ih 0
    have hm1 := hmon2m (ss.map (substSeq σ)) (max acc (substSeq σ S).depth)
    have hm2 := hmon2 ss (max 0 S.depth)
    have hs := substSeq_depth_le σ d₀ hd₀ S
    rw [hm1, hm2]
    omega

private theorem ac0Frege_foldl_size_subst_le {n m : Nat} (σ : Fin n → AC02Formula m) (s₀ : Nat)
    (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀) (l : List (AC0Sequent n)) (acc : Nat) :
    (l.map (substSeq σ)).foldl (fun a S => a + S.size) acc ≤
      acc + l.foldl (fun a S => a + S.size) 0 * s₀ := by
  induction l generalizing acc with
  | nil => simp
  | cons S ss ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hadd : ∀ (xs : List (AC0Sequent n)) (k : Nat),
        xs.foldl (fun a T => a + T.size) k = k + xs.foldl (fun a T => a + T.size) 0 := by
      intro xs
      induction xs with
      | nil => intro k; simp
      | cons x xs ihx =>
        intro k
        dsimp only [List.foldl_cons]
        rw [ihx (k + x.size), ihx (0 + x.size)]
        omega
    have haddm : ∀ (xs : List (AC0Sequent m)) (k : Nat),
        xs.foldl (fun a T => a + T.size) k = k + xs.foldl (fun a T => a + T.size) 0 := by
      intro xs
      induction xs with
      | nil => intro k; simp
      | cons x xs ihx =>
        intro k
        dsimp only [List.foldl_cons]
        rw [ihx (k + x.size), ihx (0 + x.size)]
        omega
    have ih0 := ih 0
    have hadd1 := haddm (ss.map (substSeq σ)) (acc + (substSeq σ S).size)
    have hadd2 := hadd ss (0 + S.size)
    simp only [Nat.zero_add] at hadd2 ⊢
    rw [hadd1, hadd2, Nat.add_mul]
    have hS := substSeq_size_le σ s₀ hs₀_pos hs₀ S
    omega

/-- **Constant-Depth Substitution Closure for Pure `AC⁰`-Frege Derivations
(`ac0Frege_subst_depth_size`):**
Substituting XOR-free formulas `σ : Fin n → AC02Formula m` of depth `≤ d₀` and size `≤ s₀` (`1 ≤ s₀`)
for the atoms inside a depth-`d`, size-`S` hypothesis-free `AC0FregeDerivation [] d target` yields a
valid depth-`(d + d₀)`, size-`≤ S · s₀` derivation of `substSeq σ target`. -/
def ac0Frege_subst_depth_size {n m d d₀ s₀ : Nat} {target : AC0Sequent n}
    (σ : Fin n → AC02Formula m) (hσ_nx : ∀ v, (σ v).hasNoXor = true)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀)
    (π : AC0FregeDerivation ([] : CNF n) d target) :
    { π' : AC0FregeDerivation ([] : CNF m) (d + d₀) (substSeq σ target) //
      π'.steps.length = π.steps.length ∧ π'.symbolSize ≤ π.symbolSize * s₀ } := by
  have hnonhyp := ac0FregeRun_pure_no_hyp π.steps [] π.valid
  have hval : ac0FregeStepsValid ([] : CNF m) [] (π.steps.map (substAC0FregeStep σ id)) = true := by
    have haux : ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
        (∀ s ∈ steps, ∀ c, s ≠ .hyp c) →
        ac0FregeStepsValid ([] : CNF n) prev steps = true →
        ac0FregeStepsValid ([] : CNF m) (prev.map (substSeq σ))
          (steps.map (substAC0FregeStep σ id)) = true := by
      intro steps
      induction steps with
      | nil => intro _ _ _; rfl
      | cons s ss ih =>
        intro prev hnh hv
        simp only [ac0FregeStepsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
        have hs_nh : ∀ c, s ≠ .hyp c := hnh s List.mem_cons_self
        have hok : (substAC0FregeStep σ id s).isValid ([] : CNF m) (prev.map (substSeq σ)) = true :=
          substAC0FregeStep_isValid σ hσ_nx id prev (prev.map (substSeq σ))
            (fun k S hk => by
              have hm : listAt? (prev.map (substSeq σ)) k = (prev[k]?).map (substSeq σ) :=
                List.getElem?_map
              dsimp only [listAt?, id] at hm ⊢
              rw [hm, hk]
              rfl) hs_nh hv.1
        refine ⟨hok, ?_⟩
        rw [substAC0FregeStep_sequent σ id hs_nh]
        have hrec := ih (prev ++ [s.sequent]) (fun t ht => hnh t (List.mem_cons_of_mem s ht)) hv.2
        rwa [List.map_append, List.map_singleton] at hrec
    exact haux π.steps [] hnonhyp π.valid
  have hne : π.steps.map (substAC0FregeStep σ id) ≠ [] := fun h =>
    π.nonempty (List.map_eq_nil_iff.mp h)
  have hrun : ac0FregeRun [] (π.steps.map (substAC0FregeStep σ id)) =
      (ac0FregeRun [] π.steps).map (substSeq σ) :=
    ac0FregeRun_subst_eq σ [] π.steps π.valid
  have hlast : (ac0FregeRun [] (π.steps.map (substAC0FregeStep σ id))).getD
      ((π.steps.map (substAC0FregeStep σ id)).length - 1) ⟨[], []⟩ = substSeq σ target := by
    rw [hrun, List.length_map]
    have hlen : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
    let runIn := ac0FregeRun [] π.steps
    have hlen' : π.steps.length - 1 < runIn.length := hlen
    have hlast0 := π.last_eq
    change runIn.getD (π.steps.length - 1) ⟨[], []⟩ = target at hlast0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some] at hlast0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen',
      hlast0, Option.map_some, Option.getD_some]
  have hdepth : (ac0FregeRun [] (π.steps.map (substAC0FregeStep σ id))).foldl
      (fun acc S => max acc S.depth) 0 ≤ d + d₀ := by
    rw [hrun]
    have hfd := ac0Frege_foldl_depth_subst_le σ d₀ hd₀ (ac0FregeRun [] π.steps) 0
    have hpi := π.depth_le
    omega
  have hnoxor : (ac0FregeRun [] (π.steps.map (substAC0FregeStep σ id))).all AC0Sequent.hasNoXor = true := by
    rw [hrun, List.all_eq_true]
    intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    exact substSeq_hasNoXor σ hσ_nx (List.all_eq_true.mp π.no_xor T hT)
  refine ⟨{
    steps := π.steps.map (substAC0FregeStep σ id)
    valid := hval
    nonempty := hne
    last_eq := hlast
    depth_le := hdepth
    no_xor := hnoxor
  }, List.length_map _, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize]
  rw [hrun]
  have hsz := ac0Frege_foldl_size_subst_le σ s₀ hs₀_pos hs₀ (ac0FregeRun [] π.steps) 0
  rw [Nat.zero_add] at hsz
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem ac0FregeRun_append_stepsValid_gen {n : Nat} {cnf : CNF n}
    (ss₁ ss₂ : List (AC0FregeStep n)) (prev : List (AC0Sequent n))
    (h1 : ac0FregeStepsValid cnf prev ss₁ = true)
    (h2 : ac0FregeStepsValid cnf (ac0FregeRun prev ss₁) ss₂ = true) :
    ac0FregeStepsValid cnf prev (ss₁ ++ ss₂) = true := by
  rw [ac0FregeStepsValid_append, h1, h2]
  rfl

private theorem foldl_sum_append {n : Nat} (l₁ l₂ : List (AC0Sequent n)) (acc : Nat) :
    (l₁ ++ l₂).foldl (fun a S => a + S.size) acc =
      l₂.foldl (fun a S => a + S.size) (l₁.foldl (fun a S => a + S.size) acc) :=
  List.foldl_append

private theorem foldl_max_append {n : Nat} (l₁ l₂ : List (AC0Sequent n)) (acc : Nat) :
    (l₁ ++ l₂).foldl (fun a S => max a S.depth) acc =
      l₂.foldl (fun a S => max a S.depth) (l₁.foldl (fun a S => max a S.depth) acc) :=
  List.foldl_append

private theorem all_hasNoXor_append {n : Nat} (l₁ l₂ : List (AC0Sequent n)) :
    (l₁ ++ l₂).all AC0Sequent.hasNoXor = (l₁.all AC0Sequent.hasNoXor && l₂.all AC0Sequent.hasNoXor) :=
  List.all_append

private theorem ac0FregeRun_mapIdx {n : Nat} (off : Nat)
    (prev : List (AC0Sequent n)) (ss : List (AC0FregeStep n)) :
    ac0FregeRun prev (ss.map (mapIdxAC0FregeStep (· + off))) =
      prev ++ (ac0FregeRun [] ss) := by
  have haux : ∀ (xs : List (AC0FregeStep n)) (p q : List (AC0Sequent n)),
      ac0FregeRun (p ++ q) (xs.map (mapIdxAC0FregeStep (· + off))) =
        p ++ ac0FregeRun q xs := by
    intro xs
    induction xs with
    | nil => intro p q; rfl
    | cons x xs ih =>
      intro p q
      simp only [List.map_cons, ac0FregeRun]
      rw [mapIdxAC0FregeStep_sequent, List.append_assoc]
      exact ih p (q ++ [x.sequent])
  have h0 := haux ss prev []
  rwa [List.append_nil] at h0

private theorem ac0FregeStepsValid_mapIdx {n : Nat} {cnf : CNF n} (off : Nat)
    (pre : List (AC0Sequent n)) (hpre : pre.length = off)
    (ss : List (AC0FregeStep n)) (pref : List (AC0Sequent n))
    (hv : ac0FregeStepsValid cnf pref ss = true) :
    ac0FregeStepsValid cnf (pre ++ pref) (ss.map (mapIdxAC0FregeStep (· + off))) = true := by
  induction ss generalizing pref with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
    have hs := mapIdxAC0FregeStep_isValid off pre pref hpre hv.1
    refine ⟨hs, ?_⟩
    rw [mapIdxAC0FregeStep_sequent, List.append_assoc]
    exact ih (pref ++ [s.sequent]) hv.2

private theorem AC0Sequent_size_ge_one {n : Nat} (S : AC0Sequent n) : 1 ≤ S.size := by
  dsimp only [AC0Sequent.size]; omega

private theorem foldl_sum_add {n : Nat} (l : List (AC0Sequent n)) (a b : Nat) :
    l.foldl (fun acc S => acc + S.size) (a + b) =
      a + l.foldl (fun acc S => acc + S.size) b := by
  induction l generalizing a b with
  | nil => rfl
  | cons S ss ih =>
    dsimp only [List.foldl_cons]
    have heq : a + b + S.size = a + (b + S.size) := Nat.add_assoc a b S.size
    rw [heq]
    exact ih a (b + S.size)

private theorem foldl_sum_zero_add {n : Nat} (l : List (AC0Sequent n)) (a : Nat) :
    l.foldl (fun acc S => acc + S.size) a =
      a + l.foldl (fun acc S => acc + S.size) 0 := by
  have h := foldl_sum_add l a 0
  rwa [Nat.add_zero] at h

private theorem foldl_max_zero_add {n : Nat} (l : List (AC0Sequent n)) (a : Nat) :
    l.foldl (fun acc S => max acc S.depth) a =
      max a (l.foldl (fun acc S => max acc S.depth) 0) := by
  induction l generalizing a with
  | nil => dsimp only [List.foldl_nil]; omega
  | cons S ss ih =>
    dsimp only [List.foldl_cons]
    rw [ih (max a S.depth), ih (max 0 S.depth)]
    omega

private theorem ac0FregeRun_subset_self {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) (S : AC0Sequent n),
      S ∈ prev → S ∈ ac0FregeRun prev steps
  | [], _, _, h => h
  | st :: rest, prev, S, h =>
      ac0FregeRun_subset_self rest (prev ++ [st.sequent]) S (List.mem_append_left _ h)

private theorem mem_ac0FregeRun_of_foldl_max {n : Nat} {d : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ d →
      ∀ S ∈ l, S.depth ≤ d := by
  intro l
  induction l with
  | nil => intro _ _ S hS; cases hS
  | cons T ts ih =>
    intro acc hle S hS
    dsimp only [List.foldl_cons] at hle
    have hmon : max acc T.depth ≤ ts.foldl (fun a X => max a X.depth) (max acc T.depth) := by
      clear ih hle hS
      have hm : ∀ (xs : List (AC0Sequent n)) (k : Nat),
          k ≤ xs.foldl (fun a X => max a X.depth) k := by
        intro xs
        induction xs with
        | nil => intro k; exact Nat.le_refl k
        | cons x xs ihx =>
          intro k
          dsimp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left k x.depth) (ihx _)
      exact hm ts _
    rcases List.mem_cons.mp hS with rfl | hrest
    · omega
    · exact ih (max acc T.depth) hle S hrest

private def ac0StepHyp? {n : Nat} : AC0FregeStep n → Option (Clause n)
  | .hyp c => some c
  | _ => none

private theorem ac0StepHyp?_eq_some_iff {n : Nat} {s : AC0FregeStep n} {c : Clause n} :
    ac0StepHyp? s = some c ↔ s = .hyp c := by
  cases s <;> simp [ac0StepHyp?]

private theorem ac0StepHyp?_eq_none_iff {n : Nat} {s : AC0FregeStep n} :
    ac0StepHyp? s = none ↔ ∀ c, s ≠ .hyp c := by
  cases s <;> simp [ac0StepHyp?]

/-- **CNF Pullback for `AC⁰`-Frege (`ac0Frege_cnf_pullback`):**
Given a variable substitution `σ : Fin n → AC02Formula m` of depth `≤ d₀` and size `≤ s₀` (`1 ≤ s₀`),
and a family of `AC⁰`-Frege derivations `hhyps` deriving each substituted clause
`substAC02 σ (clauseToAC02 c)` (`c ∈ cnf`) from `cnf'` in depth `≤ d_hyp` and symbol size `≤ B`
(`1 ≤ B`), every refutation `π : AC0FregeRefutation cnf d` pulls back to a refutation
`π' : AC0FregeRefutation cnf' (max (d + d₀) d_hyp)` with `π'.symbolSize ≤ π.symbolSize * max s₀ B`. -/
def ac0Frege_cnf_pullback {n m d d₀ s₀ d_hyp B : Nat}
    {cnf : CNF n} {cnf' : CNF m}
    (σ : Fin n → AC02Formula m) (hσ_nx : ∀ v, (σ v).hasNoXor = true)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (hs₀_pos : 1 ≤ s₀) (hs₀ : ∀ v, (σ v).size ≤ s₀)
    (_hB_pos : 1 ≤ B)
    (hhyps : ∀ (c : Clause n), c ∈ cnf →
      { πc : AC0FregeDerivation cnf' d_hyp ⟨[], [substAC02 σ (clauseToAC02 c)]⟩ //
        πc.symbolSize ≤ B })
    (π : AC0FregeRefutation cnf d) :
    { π' : AC0FregeRefutation cnf' (max (d + d₀) d_hyp) //
      π'.symbolSize ≤ π.symbolSize * max s₀ B } := by
  let M := max s₀ B
  let dOut := max (d + d₀) d_hyp
  have hM_s0 : s₀ ≤ M := Nat.le_max_left _ _
  have hM_B : B ≤ M := Nat.le_max_right _ _
  let lookupIdx : List Nat → Nat → Nat := fun idxMap k => idxMap.getD k 0
  let invRun : ∀ (steps : List (AC0FregeStep n)) (inHist : List (AC0Sequent n))
      (outSteps : List (AC0FregeStep m)) (idxMap : List Nat),
      ac0FregeStepsValid cnf inHist steps = true →
      (∀ S ∈ ac0FregeRun inHist steps, S.depth ≤ d) →
      (∀ S ∈ ac0FregeRun inHist steps, S.hasNoXor = true) →
      ac0FregeStepsValid cnf' [] outSteps = true →
      (ac0FregeRun [] outSteps).foldl (fun a S => max a S.depth) 0 ≤ dOut →
      (ac0FregeRun [] outSteps).all AC0Sequent.hasNoXor = true →
      idxMap.length = inHist.length →
      (∀ k S, inHist[k]? = some S →
        listAt? (ac0FregeRun [] outSteps) (lookupIdx idxMap k) = some (substSeq σ S)) →
      (ac0FregeRun [] outSteps).foldl (fun a S => a + S.size) 0 ≤
        inHist.foldl (fun a S => a + S.size) 0 * M →
      { p : List (AC0FregeStep m) × List Nat //
        ac0FregeStepsValid cnf' [] p.1 = true ∧
        (ac0FregeRun [] p.1).foldl (fun a S => max a S.depth) 0 ≤ dOut ∧
        (ac0FregeRun [] p.1).all AC0Sequent.hasNoXor = true ∧
        p.2.length = inHist.length + steps.length ∧
        (steps ≠ [] → p.1 ≠ [] ∧ lookupIdx p.2 (inHist.length + steps.length - 1) = p.1.length - 1) ∧
        (∀ k S, listAt? (ac0FregeRun inHist steps) k = some S →
          listAt? (ac0FregeRun [] p.1) (lookupIdx p.2 k) = some (substSeq σ S)) ∧
        (ac0FregeRun [] p.1).foldl (fun a S => a + S.size) 0 ≤
          (ac0FregeRun inHist steps).foldl (fun a S => a + S.size) 0 * M } := by
    intro steps
    induction steps with
    | nil =>
      intro inHist outSteps idxMap _ _ _ hval hd hnx hlen hmap hsz
      exact ⟨(outSteps, idxMap), hval, hd, hnx, by simpa using hlen,
        fun h => False.elim (h rfl), hmap, hsz⟩
    | cons s ss ih =>
      intro inHist outSteps idxMap hv hin_d hin_nx hval hd hnx hlen hmap hsz
      dsimp only [ac0FregeStepsValid] at hv
      rw [Bool.and_eq_true] at hv
      have hs_mem : s.sequent ∈ ac0FregeRun (inHist ++ [s.sequent]) ss :=
        ac0FregeRun_subset_self ss (inHist ++ [s.sequent]) s.sequent
          (List.mem_append_right _ List.mem_cons_self)
      have hs_d : s.sequent.depth ≤ d := hin_d s.sequent hs_mem
      have hs_nx : s.sequent.hasNoXor = true := hin_nx s.sequent hs_mem
      let outRun := ac0FregeRun [] outSteps
      have houtLen : outRun.length = outSteps.length := by
        dsimp only [outRun]
        rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      cases hhyp : ac0StepHyp? s with
      | some c =>
        have hs_eq : s = .hyp c := ac0StepHyp?_eq_some_iff.mp hhyp
        have hc_cnf : c ∈ cnf := by
          rw [hs_eq] at hv
          exact of_decide_eq_true hv.1
        let πc := (hhyps c hc_cnf).1
        have hπc_sz : πc.symbolSize ≤ B := (hhyps c hc_cnf).2
        let shifted := πc.steps.map (mapIdxAC0FregeStep (· + outSteps.length))
        let outSteps' := outSteps ++ shifted
        let newIdx := outSteps.length + πc.steps.length - 1
        let idxMap' := idxMap ++ [newIdx]
        have hrun' : ac0FregeRun [] outSteps' = outRun ++ ac0FregeRun [] πc.steps := by
          dsimp only [outSteps', shifted, outRun]
          rw [ac0FregeRun_append, ac0FregeRun_mapIdx]
        have hval' : ac0FregeStepsValid cnf' [] outSteps' = true := by
          dsimp only [outSteps', shifted]
          refine ac0FregeRun_append_stepsValid_gen outSteps _ [] hval ?_
          have hmv := ac0FregeStepsValid_mapIdx outSteps.length outRun houtLen πc.steps [] πc.valid
          rwa [List.append_nil] at hmv
        have hd' : (ac0FregeRun [] outSteps').foldl (fun a S => max a S.depth) 0 ≤ dOut := by
          rw [hrun', foldl_max_append, foldl_max_zero_add]
          have h1 : (ac0FregeRun [] πc.steps).foldl (fun a S => max a S.depth) 0 ≤ d_hyp :=
            πc.depth_le
          dsimp only [outRun, dOut] at hd ⊢
          omega
        have hnx' : (ac0FregeRun [] outSteps').all AC0Sequent.hasNoXor = true := by
          rw [hrun', all_hasNoXor_append, Bool.and_eq_true]
          exact ⟨hnx, πc.no_xor⟩
        have hlen' : idxMap'.length = (inHist ++ [s.sequent]).length := by
          dsimp only [idxMap']
          rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton,
            hlen]
        have hmap' : ∀ k S, listAt? (inHist ++ [s.sequent]) k = some S →
            listAt? (ac0FregeRun [] outSteps') (lookupIdx idxMap' k) = some (substSeq σ S) := by
          intro k S hk
          dsimp only [listAt?] at hk ⊢
          rw [hrun']
          by_cases hk_lt : k < inHist.length
          · rw [List.getElem?_append_left hk_lt] at hk
            have hlkp : lookupIdx idxMap' k = lookupIdx idxMap k := by
              dsimp only [lookupIdx, idxMap']
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
            rw [hlkp]
            have hm := hmap k S hk
            dsimp only [listAt?] at hm
            have hm_lt : lookupIdx idxMap k < outRun.length :=
              (List.getElem?_eq_some_iff.mp hm).1
            rw [List.getElem?_append_left hm_lt]
            exact hm
          · have hk_len : k = inHist.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hk).1
              rw [List.length_append, List.length_singleton] at hlt
              omega
            subst hk_len
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at hk
            have hS : S = s.sequent := (Option.some.inj hk).symm
            subst hS
            have hlkp : lookupIdx idxMap' inHist.length = newIdx := by
              dsimp only [lookupIdx, idxMap']
              rw [List.getD_eq_getElem?_getD, ← hlen,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hlkp]
            have hlast_pos : 0 < πc.steps.length := List.length_pos_of_ne_nil πc.nonempty
            have hidx_eq : newIdx = outRun.length + (πc.steps.length - 1) := by
              dsimp only [newIdx]
              omega
            rw [hidx_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            have hrun_len : πc.steps.length - 1 < (ac0FregeRun [] πc.steps).length := by
              rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
              omega
            rw [List.getElem?_eq_getElem hrun_len]
            have hlast0 := πc.last_eq
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrun_len,
              Option.getD_some] at hlast0
            rw [hlast0, hs_eq]
            rfl
        have hsz' : (ac0FregeRun [] outSteps').foldl (fun a S => a + S.size) 0 ≤
            (inHist ++ [s.sequent]).foldl (fun a S => a + S.size) 0 * M := by
          have hsum_in : (inHist ++ [s.sequent]).foldl (fun a S => a + S.size) 0 =
              inHist.foldl (fun a S => a + S.size) 0 + s.sequent.size := by
            rw [foldl_sum_append]
            rfl
          rw [hrun', foldl_sum_append, foldl_sum_zero_add, hsum_in, Nat.add_mul]
          have hs_sz : 1 ≤ s.sequent.size := AC0Sequent_size_ge_one s.sequent
          have hπc_fold : (ac0FregeRun [] πc.steps).foldl (fun a S => a + S.size) 0 < B := by
            dsimp only [AC0FregeDerivation.symbolSize] at hπc_sz
            omega
          have hmul1 : M ≤ s.sequent.size * M := by
            simpa [Nat.one_mul] using Nat.mul_le_mul_right M hs_sz
          dsimp only [outRun, M] at hsz hM_B hmul1 ⊢
          omega
        cases ss with
        | nil =>
          have hne_out' : outSteps' ≠ [] := by
            dsimp only [outSteps', shifted]
            exact List.append_ne_nil_of_right_ne_nil _
              (fun h => πc.nonempty (List.map_eq_nil_iff.mp h))
          have hlen_out' : newIdx = outSteps'.length - 1 := by
            dsimp only [newIdx, outSteps', shifted]
            rw [List.length_append, List.length_map]
          have hlkp_last : lookupIdx idxMap' (inHist.length + [s].length - 1) = newIdx := by
            dsimp only [lookupIdx, idxMap']
            have heq_idx : inHist.length + [s].length - 1 = inHist.length := by simp
            rw [heq_idx, List.getD_eq_getElem?_getD, ← hlen,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
            rfl
          refine ⟨(outSteps', idxMap'), hval', hd', hnx', ?_, fun _ => ⟨hne_out', by rwa [hlkp_last]⟩,
            fun k S hk => ?_, ?_⟩
          · dsimp only [idxMap'] at hlen' ⊢
            rw [List.length_append, List.length_singleton] at hlen' ⊢
            simpa [List.length_singleton] using hlen
          · simpa [ac0FregeRun] using hmap' k S hk
          · simpa [ac0FregeRun] using hsz'
        | cons s₂ ss₂ =>
          have hrec := ih (inHist ++ [s.sequent]) outSteps' idxMap'
            hv.2 hin_d hin_nx hval' hd' hnx' hlen' hmap' hsz'
          rcases hrec with ⟨resPair, r1, r2, r3, r4, rlast, r5, r6⟩
          refine ⟨resPair, r1, r2, r3, ?_, ?_, r5, r6⟩
          · rw [List.length_append, List.length_singleton] at r4
            rw [List.length_cons]
            omega
          · intro _
            have hrl := rlast (List.cons_ne_nil _ _)
            rw [List.length_append, List.length_singleton] at hrl
            have har : inHist.length + 1 + (s₂ :: ss₂).length - 1 =
                inHist.length + (s :: s₂ :: ss₂).length - 1 := by
              simp only [List.length_cons]
              omega
            rwa [← har]
      | none =>
        have hnh : ∀ c, s ≠ .hyp c := ac0StepHyp?_eq_none_iff.mp hhyp
        let s' := substAC0FregeStep σ (lookupIdx idxMap) s
        let outSteps' := outSteps ++ [s']
        let idxMap' := idxMap ++ [outSteps.length]
        have hs'_seq : s'.sequent = substSeq σ s.sequent :=
          substAC0FregeStep_sequent σ (lookupIdx idxMap) hnh
        have hrun' : ac0FregeRun [] outSteps' = outRun ++ [substSeq σ s.sequent] := by
          dsimp only [outSteps', outRun]
          rw [ac0FregeRun_append, ac0FregeRun, ac0FregeRun, hs'_seq]
        have hs'_val : s'.isValid cnf' outRun = true :=
          substAC0FregeStep_isValid σ hσ_nx (lookupIdx idxMap) inHist outRun hmap hnh hv.1
        have hval' : ac0FregeStepsValid cnf' [] outSteps' = true := by
          dsimp only [outSteps']
          refine ac0FregeRun_append_stepsValid_gen outSteps [s'] [] hval ?_
          dsimp only [ac0FregeStepsValid]
          rw [hs'_val]
          rfl
        have hd' : (ac0FregeRun [] outSteps').foldl (fun a S => max a S.depth) 0 ≤ dOut := by
          rw [hrun', foldl_max_append]
          dsimp only [List.foldl_cons, List.foldl_nil, outRun, dOut] at hd ⊢
          have hsd := substSeq_depth_le σ d₀ hd₀ s.sequent
          omega
        have hnx' : (ac0FregeRun [] outSteps').all AC0Sequent.hasNoXor = true := by
          rw [hrun', all_hasNoXor_append, Bool.and_eq_true]
          exact ⟨hnx, by simp [substSeq_hasNoXor σ hσ_nx hs_nx]⟩
        have hlen' : idxMap'.length = (inHist ++ [s.sequent]).length := by
          dsimp only [idxMap']
          rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton,
            hlen]
        have hmap' : ∀ k S, listAt? (inHist ++ [s.sequent]) k = some S →
            listAt? (ac0FregeRun [] outSteps') (lookupIdx idxMap' k) = some (substSeq σ S) := by
          intro k S hk
          dsimp only [listAt?] at hk ⊢
          rw [hrun']
          by_cases hk_lt : k < inHist.length
          · rw [List.getElem?_append_left hk_lt] at hk
            have hlkp : lookupIdx idxMap' k = lookupIdx idxMap k := by
              dsimp only [lookupIdx, idxMap']
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
            rw [hlkp]
            have hm := hmap k S hk
            dsimp only [listAt?] at hm
            have hm_lt : lookupIdx idxMap k < outRun.length :=
              (List.getElem?_eq_some_iff.mp hm).1
            rw [List.getElem?_append_left hm_lt]
            exact hm
          · have hk_len : k = inHist.length := by
              have hlt := (List.getElem?_eq_some_iff.mp hk).1
              rw [List.length_append, List.length_singleton] at hlt
              omega
            subst hk_len
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at hk
            have hS : S = s.sequent := (Option.some.inj hk).symm
            subst hS
            have hlkp : lookupIdx idxMap' inHist.length = outSteps.length := by
              dsimp only [lookupIdx, idxMap']
              rw [List.getD_eq_getElem?_getD, ← hlen,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hlkp, ← houtLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
        have hsz' : (ac0FregeRun [] outSteps').foldl (fun a S => a + S.size) 0 ≤
            (inHist ++ [s.sequent]).foldl (fun a S => a + S.size) 0 * M := by
          have hsum_in : (inHist ++ [s.sequent]).foldl (fun a S => a + S.size) 0 =
              inHist.foldl (fun a S => a + S.size) 0 + s.sequent.size := by
            rw [foldl_sum_append]
            rfl
          rw [hrun', foldl_sum_append, hsum_in, Nat.add_mul]
          dsimp only [List.foldl_cons, List.foldl_nil, outRun]
          have hs_sz := substSeq_size_le σ s₀ hs₀_pos hs₀ s.sequent
          have hmul : (substSeq σ s.sequent).size ≤ s.sequent.size * M :=
            Nat.le_trans hs_sz (Nat.mul_le_mul_left _ hM_s0)
          omega
        cases ss with
        | nil =>
          have hne_out' : outSteps' ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hlen_out' : outSteps.length = outSteps'.length - 1 := by
            dsimp only [outSteps']
            rw [List.length_append, List.length_singleton]
            omega
          have hlkp_last : lookupIdx idxMap' (inHist.length + [s].length - 1) = outSteps.length := by
            dsimp only [lookupIdx, idxMap']
            have heq_idx : inHist.length + [s].length - 1 = inHist.length := by simp
            rw [heq_idx, List.getD_eq_getElem?_getD, ← hlen,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
            rfl
          refine ⟨(outSteps', idxMap'), hval', hd', hnx', ?_, fun _ => ⟨hne_out', by rwa [hlkp_last]⟩,
            fun k S hk => ?_, ?_⟩
          · dsimp only [idxMap'] at hlen' ⊢
            rw [List.length_append, List.length_singleton] at hlen' ⊢
            simpa [List.length_singleton] using hlen
          · simpa [ac0FregeRun] using hmap' k S hk
          · simpa [ac0FregeRun] using hsz'
        | cons s₂ ss₂ =>
          have hrec := ih (inHist ++ [s.sequent]) outSteps' idxMap'
            hv.2 hin_d hin_nx hval' hd' hnx' hlen' hmap' hsz'
          rcases hrec with ⟨resPair, r1, r2, r3, r4, rlast, r5, r6⟩
          refine ⟨resPair, r1, r2, r3, ?_, ?_, r5, r6⟩
          · rw [List.length_append, List.length_singleton] at r4
            rw [List.length_cons]
            omega
          · intro _
            have hrl := rlast (List.cons_ne_nil _ _)
            rw [List.length_append, List.length_singleton] at hrl
            have har : inHist.length + 1 + (s₂ :: ss₂).length - 1 =
                inHist.length + (s :: s₂ :: ss₂).length - 1 := by
              simp only [List.length_cons]
              omega
            rwa [← har]
  have hin_d : ∀ S ∈ ac0FregeRun [] π.steps, S.depth ≤ d :=
    fun S hS => mem_ac0FregeRun_of_foldl_max (ac0FregeRun [] π.steps) 0 π.depth_le S hS
  have hin_nx : ∀ S ∈ ac0FregeRun [] π.steps, S.hasNoXor = true :=
    fun S hS => List.all_eq_true.mp π.no_xor S hS
  obtain ⟨⟨resSteps, resMap⟩, rval, rd, rnx, _rlen, rlast, rmap, rsz⟩ := invRun π.steps [] [] []
    π.valid hin_d hin_nx rfl (Nat.zero_le _) rfl rfl (fun k _ hk => by simp at hk) (Nat.zero_le _)
  dsimp only at rval rd rnx rlast rmap rsz
  obtain ⟨hres_ne, hres_idx⟩ := rlast π.nonempty
  rw [List.length_nil, Nat.zero_add] at hres_idx
  have hpi_len : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  have hpi_last : listAt? (ac0FregeRun [] π.steps) (π.steps.length - 1) = some ⟨[], []⟩ := by
    dsimp only [listAt?]
    rw [List.getElem?_eq_getElem hpi_len]
    have hl := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi_len, Option.getD_some] at hl
    exact congrArg some hl
  have hout_last := rmap (π.steps.length - 1) ⟨[], []⟩ hpi_last
  simp only [listAt?, substSeq, List.map_nil] at hout_last
  rw [hres_idx] at hout_last
  have hres_last : (ac0FregeRun [] resSteps).getD (resSteps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [List.getD_eq_getElem?_getD, hout_last, Option.getD_some]
  refine ⟨{
    steps := resSteps
    valid := rval
    nonempty := hres_ne
    last_eq := hres_last
    depth_le := rd
    no_xor := rnx
  }, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize, AC0FregeRefutation, M] at rsz ⊢
  have hM_pos : 1 ≤ max s₀ B := Nat.le_trans hs₀_pos hM_s0
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add rsz hM_pos

/-! ### Section 2: Bijective Functional-Onto-PHP (`fOntoPhpCNF`) & `AC⁰`-Frege Lower Bound -/

/-- Hole-surjectivity (`onto`) clause for hole `j : Fin n`: `⋁_{i=0}^n x_{i, j}`. -/
def ontoHoleClause (n : Nat) (j : Fin n) : Clause ((n + 1) * n) :=
  (List.finRange (n + 1)).map fun i => ⟨phpVar n i j, true⟩

/-- All hole-surjectivity clauses for `n` holes. -/
def ontoHoleCNF (n : Nat) : CNF ((n + 1) * n) :=
  (List.finRange n).map (ontoHoleClause n)

/-- Pigeon-functionality clause for pigeon `i` and holes `j₁ < j₂`: `¬x_{i, j₁} ∨ ¬x_{i, j₂}`. -/
def pigeonFuncClause (n : Nat) (i : Fin (n + 1)) (j₁ j₂ : Fin n) : Clause ((n + 1) * n) :=
  [⟨phpVar n i j₁, false⟩, ⟨phpVar n i j₂, false⟩]

/-- All pigeon-functionality clauses across `n + 1` pigeons and ordered hole pairs `j₁ < j₂`. -/
def pigeonFuncCNF (n : Nat) : CNF ((n + 1) * n) :=
  (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange n).flatMap fun j₁ =>
      ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
        pigeonFuncClause n i j₁ j₂

/-- Bijective functional-onto Pigeonhole Principle (`fOntoPhpCNF n`): relational `phpCNF n`
augmented with hole surjectivity (`ontoHoleCNF n`) and pigeon functionality (`pigeonFuncCNF n`). -/
def fOntoPhpCNF (n : Nat) : CNF ((n + 1) * n) :=
  phpCNF n ++ ontoHoleCNF n ++ pigeonFuncCNF n

/-- Every clause of `fOntoPhpCNF n` belongs to `phpCNF n`, is an `ontoHoleClause`, or is a
`pigeonFuncClause` with `j₁.val < j₂.val`. -/
theorem fOntoPhpCNF_clause_cases {n : Nat} {c : Clause ((n + 1) * n)} (hc : c ∈ fOntoPhpCNF n) :
    c ∈ phpCNF n ∨
    (∃ j : Fin n, c = ontoHoleClause n j) ∨
    (∃ (i : Fin (n + 1)) (j₁ j₂ : Fin n), j₁.val < j₂.val ∧ c = pigeonFuncClause n i j₁ j₂) := by
  dsimp only [fOntoPhpCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact Or.inl h1
    · dsimp only [ontoHoleCNF] at h2
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      exact Or.inr (Or.inl ⟨j, rfl⟩)
  · dsimp only [pigeonFuncCNF] at h3
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h3
    obtain ⟨j₁, _, hj₁⟩ := List.mem_flatMap.mp hi
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hj₁
    have hlt : j₁.val < j₂.val := of_decide_eq_true (List.mem_filter.mp hj₂).2
    exact Or.inr (Or.inr ⟨i, j₁, j₂, hlt, rfl⟩)

private theorem mem_subformulasList_iff_f {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (χ : AC02Formula n),
      χ ∈ subformulasList fs ↔ ∃ f ∈ fs, χ ∈ subformulas f
  | [], _ => by simp [subformulasList]
  | f :: fs, χ => by
    simp only [subformulasList, List.mem_append, mem_subformulasList_iff_f fs χ]
    constructor
    · rintro (h | ⟨g, hg, hχ⟩)
      · exact ⟨f, List.mem_cons_self, h⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, hχ⟩
    · rintro ⟨g, hg, hχ⟩
      rcases List.mem_cons.mp hg with rfl | hrest
      · exact Or.inl hχ
      · exact Or.inr ⟨g, hrest, hχ⟩

private theorem size_union_disjoint_f {n : Nat} {ρ δ : PMatch n} (hd : δ.disjointFrom ρ) :
    (ρ.union δ (PMatch.compat_of_disjointFrom hd)).size = ρ.size + δ.size := by
  have h1 : ∀ l : List (Fin (n + 1)),
      (l.filter fun x => ((ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x).isSome).length =
      (l.filter fun x => (ρ.toFun x).isSome).length +
      (l.filter fun x => (δ.toFun x).isSome).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      have hu : (ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x =
          match ρ.toFun x with | some j => some j | none => δ.toFun x := rfl
      rw [hu]
      cases hρ : ρ.toFun x with
      | none =>
        cases hδ : δ.toFun x with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | some _ =>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega
      | some j =>
        have hδn : δ.toFun x = none := by
          cases hδ : δ.toFun x with
          | none => rfl
          | some j' =>
            have hno := (hd x j' hδ).1
            rw [hρ] at hno
            cases hno
        simp only [hδn, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
  have hfm : ∀ (m : PMatch n),
      m.size = ((List.finRange (n + 1)).filter fun x => (m.toFun x).isSome).length := by
    intro m
    dsimp only [PMatch.size, PMatch.pairs]
    have haux : ∀ l : List (Fin (n + 1)),
        (l.filterMap fun i => (m.toFun i).map (i, ·)).length =
          (l.filter fun i => (m.toFun i).isSome).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases m.toFun x with
        | none => simp [ih]
        | some _ => simp [ih]
    exact haux _
  rw [hfm (ρ.union δ _), h1, ← hfm ρ, ← hfm δ]

private theorem keval_seqFormula_false_disj_f {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {S : AC0Sequent ((n + 1) * n)}
    (hd : (seqFormula S).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (seqFormula S)).eval σ = some false) :
    (∀ φ ∈ S.lhs, (kevalTree ρ φ).eval σ ≠ some false) ∧
    (∀ ψ ∈ S.rhs, (kevalTree ρ ψ).eval σ ≠ some true) := by
  have hall := keval_orList_false_implies hmono hd hρσ hev
  refine ⟨fun φ hφ hff => ?_, fun ψ hψ hψt => ?_⟩
  · have hmem : .neg φ ∈ S.lhs.map .neg ++ S.rhs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
    exact hall (.neg φ) hmem (by rw [keval_neg_eval, hff]; rfl)
  · exact hall ψ (List.mem_append_right _ hψ) hψt

private theorem allTrue_of_refute_false_f {n D s : Nat} {ρ : Nat → PMatch n}
    {S : AC0Sequent ((n + 1) * n)}
    (hheight : (kevalTree ρ (seqFormula S)).height ≤ 2 * s)
    (hrefute : ∀ σ₀ : PMatch n, (ρ D).le σ₀ → σ₀.size ≤ (ρ D).size + 2 * s →
      (kevalTree ρ (seqFormula S)).eval σ₀ = some false → False) :
    (kevalTree ρ (seqFormula S)).allTrue (ρ D) := by
  intro δ b hmem
  cases b with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨hd, hsz, hev⟩ := (kevalTree ρ (seqFormula S)).branchDiffs_sound (ρ D) hmem
    let σ₀ := (ρ D).union δ (PMatch.compat_of_disjointFrom hd)
    have hσsz : σ₀.size ≤ (ρ D).size + 2 * s := by
      rw [size_union_disjoint_f hd]
      omega
    exact hrefute σ₀ ((ρ D).le_union_left δ _) hσsz (hev hd)

private theorem mem_of_seqFormula_rhs_f {n : Nat} {Γ : List (AC02Formula n)}
    {S : AC0Sequent n} {ψ : AC02Formula n}
    (hS : seqFormula S ∈ Γ)
    (hclosed : ∀ χ ∈ Γ, ∀ θ ∈ subformulas χ, θ ∈ Γ)
    (hψ : ψ ∈ S.rhs) : ψ ∈ Γ := by
  have hsub : ψ ∈ subformulas (seqFormula S) :=
    List.mem_cons_of_mem _ ((mem_subformulasList_iff_f _ _).mpr
      ⟨ψ, List.mem_append_right _ hψ, mem_subformulas_self _⟩)
  exact hclosed _ hS _ hsub

private theorem canonPHPTree_nil_f {n : Nat} (ρ : PMatch n) :
    canonPHPTree ([] : List (PMatch n)) ρ = .leaf false := by
  dsimp only [canonPHPTree]
  cases h : n - ρ.size <;> rfl

/-- **Local `k`-Evaluation Soundness for Functional-Onto-PHP (`fOntoPhp_keval_step_sound`):**
Every valid `AC0FregeStep` over `fOntoPhpCNF n` preserves `(kevalTree ρ (seqFormula S)).allTrue (ρ D)`,
delegating all non-`hyp` rules and `phpCNF` axioms directly to `AC0FregePHPKEval.keval_step_sound`. -/
theorem fOntoPhp_keval_step_sound {n D s : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) (hs : 2 ≤ s) (hfree : 8 * s ≤ n - (ρ D).size)
    (Γ : List (AC02Formula ((n + 1) * n)))
    (hΓclosed : ∀ φ ∈ Γ, ∀ ψ ∈ subformulas φ, ψ ∈ Γ)
    (hΓdepth : ∀ φ ∈ Γ, φ.depth ≤ D)
    (hΓheight : ∀ φ ∈ Γ, (kevalTree ρ φ).height ≤ 2 * s)
    {prev : List (AC0Sequent ((n + 1) * n))} {step : AC0FregeStep ((n + 1) * n)}
    (hv : step.isValid (fOntoPhpCNF n) prev = true)
    (hprev_Γ : ∀ S ∈ prev, seqFormula S ∈ Γ)
    (hstep_Γ : seqFormula step.sequent ∈ Γ)
    (hprev_ok : ∀ S ∈ prev, (kevalTree ρ (seqFormula S)).allTrue (ρ D)) :
    (kevalTree ρ (seqFormula step.sequent)).allTrue (ρ D) := by
  cases hhyp : ac0StepHyp? step with
  | none =>
    have hv_php : step.isValid (phpCNF n) prev = true := by
      cases step with
      | hyp c => simp [ac0StepHyp?] at hhyp
      | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
      | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
      | orL _ _ _ _ | orR _ _ _ _ => exact hv
    exact keval_step_sound hmono hs hfree Γ hΓclosed hΓdepth hΓheight hv_php hprev_Γ hstep_Γ hprev_ok
  | some c =>
    have hstep_eq : step = .hyp c := ac0StepHyp?_eq_some_iff.mp hhyp
    subst hstep_eq
    have hc_mem : c ∈ fOntoPhpCNF n := of_decide_eq_true hv
    rcases fOntoPhpCNF_clause_cases hc_mem with hc_php | hc_onto | hc_func
    · exact keval_step_sound hmono hs hfree Γ hΓclosed hΓdepth hΓheight
        (decide_eq_true hc_php) hprev_Γ hstep_Γ hprev_ok
    · obtain ⟨j, rfl⟩ := hc_onto
      have hconcl_h :
          (kevalTree ρ (seqFormula (AC0FregeStep.hyp (ontoHoleClause n j)).sequent)).height ≤
            2 * s :=
        hΓheight _ hstep_Γ
      have hconcl_d : (seqFormula (AC0FregeStep.hyp (ontoHoleClause n j)).sequent).depth ≤ D :=
        hΓdepth _ hstep_Γ
      have hρD_le : (ρ D).size + 8 * s ≤ n := by have := (ρ D).size_le; omega
      refine allTrue_of_refute_false_f hconcl_h fun σ₀ hρσ₀ hσ₀sz hσ₀f => ?_
      have hclΓ : clauseToAC02 (ontoHoleClause n j) ∈ Γ :=
        mem_of_seqFormula_rhs_f hstep_Γ hΓclosed List.mem_cons_self
      have hcl_h : (kevalTree ρ (clauseToAC02 (ontoHoleClause n j))).height ≤ 2 * s :=
        hΓheight _ hclΓ
      have hcl_d : (clauseToAC02 (ontoHoleClause n j)).depth ≤ D := hΓdepth _ hclΓ
      have hex_lit : ∃ (σ₁ : PMatch n) (lf : AC02Formula ((n + 1) * n)),
          σ₀.le σ₁ ∧ σ₁.size ≤ σ₀.size + 1 ∧
          lf ∈ (ontoHoleClause n j).map litToAC02 ∧ (kevalTree ρ lf).eval σ₁ = some true := by
        cases hj : σ₀.holeOwner j with
        | some i =>
          have hi : σ₀.toFun i = some j := (σ₀.holeOwner_eq_some_iff i j).mp hj
          refine ⟨σ₀, .var (phpVar n i j), σ₀.le_refl, by omega, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨⟨phpVar n i j, true⟩,
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
          · rw [keval_var_eval_of_toFun ρ σ₀ hi]
            simp
        | none =>
          have hfp_pos : 0 < σ₀.freePigeons.length := by
            rw [σ₀.freePigeons_length]
            have := σ₀.size_le
            omega
          cases hfp : σ₀.freePigeons with
          | nil => rw [hfp] at hfp_pos; cases hfp_pos
          | cons i _ =>
            have hi_none : σ₀.toFun i = none :=
              (σ₀.mem_freePigeons_iff i).mp (by rw [hfp]; exact List.mem_cons_self)
            let σ₁ := σ₀.extend i j hi_none hj
            refine ⟨σ₁, .var (phpVar n i j), σ₀.le_extend i j hi_none hj,
              by rw [σ₀.size_extend], ?_, ?_⟩
            · exact List.mem_map.mpr ⟨⟨phpVar n i j, true⟩,
                List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
            · rw [keval_var_eval_of_toFun ρ σ₁ (σ₀.extend_toFun_self i j hi_none hj)]
              simp
      obtain ⟨σ₁, lf, hσ₀₁, hσ₁sz, hlit_mem, hlit_ev⟩ := hex_lit
      obtain ⟨σ₂, hσ₁₂, _, b, hcl_ev⟩ :=
        (kevalTree ρ (clauseToAC02 (ontoHoleClause n j))).exists_ext_eval σ₁ (by omega)
      have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
      have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
      cases b with
      | true =>
        have hdisj := keval_seqFormula_false_disj_f hmono hconcl_d hρσ₂
          ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
        exact hdisj.2 (clauseToAC02 (ontoHoleClause n j)) List.mem_cons_self hcl_ev
      | false =>
        have hno := keval_orList_false_implies hmono hcl_d hρσ₂ hcl_ev lf hlit_mem
        exact hno ((kevalTree ρ lf).eval_mono hσ₁₂ hlit_ev)
    · obtain ⟨i, j₁, j₂, hlt, rfl⟩ := hc_func
      have hconcl_h : (kevalTree ρ
          (seqFormula (AC0FregeStep.hyp (pigeonFuncClause n i j₁ j₂)).sequent)).height ≤ 2 * s :=
        hΓheight _ hstep_Γ
      have hconcl_d :
          (seqFormula (AC0FregeStep.hyp (pigeonFuncClause n i j₁ j₂)).sequent).depth ≤ D :=
        hΓdepth _ hstep_Γ
      have hρD_le : (ρ D).size + 8 * s ≤ n := by have := (ρ D).size_le; omega
      refine allTrue_of_refute_false_f hconcl_h fun σ₀ hρσ₀ hσ₀sz hσ₀f => ?_
      have hclΓ : clauseToAC02 (pigeonFuncClause n i j₁ j₂) ∈ Γ :=
        mem_of_seqFormula_rhs_f hstep_Γ hΓclosed List.mem_cons_self
      have hcl_h : (kevalTree ρ (clauseToAC02 (pigeonFuncClause n i j₁ j₂))).height ≤ 2 * s :=
        hΓheight _ hclΓ
      have hcl_d : (clauseToAC02 (pigeonFuncClause n i j₁ j₂)).depth ≤ D := hΓdepth _ hclΓ
      have hj_ne : j₁ ≠ j₂ := fun h => by subst h; omega
      have hex_lit : ∃ (σ₁ : PMatch n) (lf : AC02Formula ((n + 1) * n)),
          σ₀.le σ₁ ∧ σ₁.size ≤ σ₀.size + 1 ∧
          lf ∈ (pigeonFuncClause n i j₁ j₂).map litToAC02 ∧ (kevalTree ρ lf).eval σ₁ = some true := by
        let jk : Fin n := if σ₀.toFun i = some j₁ then j₂ else j₁
        have hjk_or : jk = j₁ ∨ jk = j₂ := by
          dsimp only [jk]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hlit_mem : .neg (.var (phpVar n i jk)) ∈
            (pigeonFuncClause n i j₁ j₂).map litToAC02 := by
          rcases hjk_or with h | h <;> rw [h] <;> simp [pigeonFuncClause, litToAC02]
        have hik_neq : σ₀.toFun i ≠ some jk := by
          dsimp only [jk]
          split
          · rename_i heq
            intro h2
            rw [heq] at h2
            exact hj_ne (Option.some.inj h2)
          · rename_i hne
            exact hne
        cases hik : σ₀.toFun i with
        | some j' =>
          have hne_j : j' ≠ jk := fun h => hik_neq (h ▸ hik)
          refine ⟨σ₀, .neg (.var (phpVar n i jk)), σ₀.le_refl, by omega, hlit_mem, ?_⟩
          rw [keval_neg_eval, keval_var_eval_of_toFun ρ σ₀ hik]
          simp [hne_j]
        | none =>
          have hfh_ge : 2 ≤ σ₀.freeHoles.length := by rw [σ₀.freeHoles_length]; omega
          have hfh_nd : σ₀.freeHoles.Nodup := (List.nodup_finRange n).filter _
          cases hfh : σ₀.freeHoles with
          | nil => rw [hfh] at hfh_ge; simp at hfh_ge
          | cons ha rest =>
            cases rest with
            | nil => rw [hfh] at hfh_ge; simp at hfh_ge
            | cons hb rest' =>
              rw [hfh] at hfh_nd
              have h12 : ha ≠ hb := fun h => by
                subst h
                exact (List.nodup_cons.mp hfh_nd).1 List.mem_cons_self
              have hexj' : ∃ j' : Fin n, j' ∈ σ₀.freeHoles ∧ j' ≠ jk := by
                by_cases h1j : ha = jk
                · exact ⟨hb, by rw [hfh]; exact List.mem_cons_of_mem _ List.mem_cons_self,
                    fun h => h12 (h1j.trans h.symm)⟩
                · exact ⟨ha, by rw [hfh]; exact List.mem_cons_self, h1j⟩
              obtain ⟨j', hj'mem, hj'ne⟩ := hexj'
              have hj'_none : σ₀.holeOwner j' = none := (σ₀.mem_freeHoles_iff j').mp hj'mem
              let σ₁ := σ₀.extend i j' hik hj'_none
              refine ⟨σ₁, .neg (.var (phpVar n i jk)), σ₀.le_extend i j' hik hj'_none,
                by rw [σ₀.size_extend], hlit_mem, ?_⟩
              rw [keval_neg_eval,
                keval_var_eval_of_toFun ρ σ₁ (σ₀.extend_toFun_self i j' hik hj'_none)]
              simp [hj'ne]
      obtain ⟨σ₁, lf, hσ₀₁, hσ₁sz, hlit_mem, hlit_ev⟩ := hex_lit
      obtain ⟨σ₂, hσ₁₂, _, b, hcl_ev⟩ :=
        (kevalTree ρ (clauseToAC02 (pigeonFuncClause n i j₁ j₂))).exists_ext_eval σ₁ (by omega)
      have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
      have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
      cases b with
      | true =>
        have hdisj := keval_seqFormula_false_disj_f hmono hconcl_d hρσ₂
          ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
        exact hdisj.2 (clauseToAC02 (pigeonFuncClause n i j₁ j₂)) List.mem_cons_self hcl_ev
      | false =>
        have hno := keval_orList_false_implies hmono hcl_d hρσ₂ hcl_ev lf hlit_mem
        exact hno ((kevalTree ρ lf).eval_mono hσ₁₂ hlit_ev)

private theorem ac0FregeRun_subset_run_f {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) (S : AC0Sequent n),
      S ∈ prev → S ∈ ac0FregeRun prev steps
  | [], _, _, h => h
  | st :: rest, prev, S, h =>
      ac0FregeRun_subset_run_f rest (prev ++ [st.sequent]) S (List.mem_append_left _ h)

/-- **Global `k`-Evaluation Soundness over `fOntoPhpCNF n` (`fOntoPhp_keval_sound_for_ac0Frege`):**
Every sequent in `π : AC0FregeDerivation (fOntoPhpCNF n) d target` is `k`-valid (`allTrue`)
under any height-`≤ 2 * s` `k`-evaluation `ρ` leaving at least `8 * s` free holes at level `d + 1`. -/
theorem fOntoPhp_keval_sound_for_ac0Frege {n d s : Nat} {target : AC0Sequent ((n + 1) * n)}
    (π : AC0FregeDerivation (fOntoPhpCNF n) d target) {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) (hs : 2 ≤ s) (hfree : 8 * s ≤ n - (ρ (d + 1)).size)
    (hheight : ∀ φ ∈ proofClosure π, (kevalTree ρ φ).height ≤ 2 * s) :
    ∀ S ∈ ac0FregeRun [] π.steps, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1)) := by
  have hinv : ∀ (steps : List (AC0FregeStep ((n + 1) * n)))
      (prev : List (AC0Sequent ((n + 1) * n))),
      ac0FregeStepsValid (fOntoPhpCNF n) prev steps = true →
      (∀ S ∈ ac0FregeRun prev steps, seqFormula S ∈ proofClosure π) →
      (∀ S ∈ prev, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1))) →
      ∀ S ∈ ac0FregeRun prev steps, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1)) := by
    intro steps
    induction steps with
    | nil => intro prev _ _ hok S hS; exact hok S hS
    | cons st rest ih =>
      intro prev hv hsub hok S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have hprev_Γ : ∀ T ∈ prev, seqFormula T ∈ proofClosure π := fun T hT =>
        hsub T (ac0FregeRun_subset_run_f (st :: rest) prev T hT)
      have hst_Γ : seqFormula st.sequent ∈ proofClosure π :=
        hsub st.sequent (ac0FregeRun_subset_run_f rest (prev ++ [st.sequent]) st.sequent
          (List.mem_append_right _ List.mem_cons_self))
      have hst_ok := fOntoPhp_keval_step_sound hmono hs hfree (proofClosure π)
        (fun φ hφ ψ hψ => proofClosure_closed π hφ hψ)
        (fun φ hφ => (proofClosure_props π φ hφ).2)
        hheight hv.1 hprev_Γ hst_Γ hok
      refine ih (prev ++ [st.sequent]) hv.2 hsub (fun T hT => ?_) S hS
      rcases List.mem_append.mp hT with h1 | h2
      · exact hok T h1
      · rcases List.mem_singleton.mp h2 with rfl
        exact hst_ok
  exact hinv π.steps [] π.valid
    (fun S hS => List.mem_flatMap.mpr ⟨S, hS, mem_subformulas_self _⟩)
    (fun _ h => by cases h)

/-- **Parametric `AC⁰`-Frege Lower Bound for `fOntoPhpCNF n`
(`ac0Frege_fOntoPhp_size_lower_bound_of_param`):**
Whenever `2 ≤ s` and `(64 * s) ^ (5 ^ (d + 1)) ≤ n`, every depth-`d` pure `AC⁰`-Frege refutation
`π : AC0FregeRefutation (fOntoPhpCNF n) d` satisfies `2 ^ (s - 1) ≤ π.symbolSize`. -/
theorem ac0Frege_fOntoPhp_size_lower_bound_of_param (d n s : Nat)
    (hs : 2 ≤ s) (hn : (64 * s) ^ (5 ^ (d + 1)) ≤ n)
    (π : AC0FregeRefutation (fOntoPhpCNF n) d) :
    2 ^ (s - 1) ≤ π.symbolSize := by
  by_contra hlt
  have hsz_lt : π.symbolSize < 2 ^ (s - 1) := by omega
  have hΓlen : (proofClosure π).length < 2 ^ s := by
    have h1 := proofClosure_length_lt π
    have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      congr 1
      omega
    omega
  have htower : towerUp s (d + 1) ≤ n :=
    Nat.le_trans (towerUp_le_pow s (by omega) (d + 1)) hn
  obtain ⟨ρ, hmono, hfree, hheight⟩ :=
    iterated_php_switching_collapse (d + 1) s hs htower (proofClosure π) hΓlen
      (fun φ hφ => (proofClosure_props π φ hφ).1)
      (fun φ hφ ψ hψ => proofClosure_closed π hφ hψ)
  have hsound := fOntoPhp_keval_sound_for_ac0Frege π hmono hs hfree
    (fun φ hφ => hheight φ hφ (proofClosure_props π φ hφ).2)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hidx_lt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hempty_mem : (⟨[], []⟩ : AC0Sequent ((n + 1) * n)) ∈ ac0FregeRun [] π.steps := by
    have hmem : (ac0FregeRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
        ac0FregeRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      exact List.getElem_mem hidx_lt
    rwa [π.last_eq] at hmem
  have hall_empty := hsound ⟨[], []⟩ hempty_mem
  have heq_leaf : kevalTree ρ (seqFormula (⟨[], []⟩ : AC0Sequent ((n + 1) * n))) = .leaf false := by
    dsimp only [seqFormula, List.map_nil, List.nil_append, kevalTree, kevalTrueDiffs]
    exact canonPHPTree_nil_f _
  rw [heq_leaf] at hall_empty
  exact PHPTree.not_allTrue_leaf_false (ρ (d + 1)) hall_empty

/-- **Power-Form Exponential `AC⁰`-Frege Lower Bound for `fOntoPhpCNF n`:**
For every depth `d`, every `m ≥ 4`, and every `n ≥ m ^ (5 ^ (d + 2))`, every depth-`d`
`AC0FregeRefutation (fOntoPhpCNF n) d` satisfies `2 ^ m ≤ π.symbolSize`. -/
theorem ac0Frege_fOntoPhp_exp_lower_bound_of_pow (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (fOntoPhpCNF n) d) :
    2 ^ m ≤ π.symbolSize := by
  have h64 : 64 * (m + 1) ≤ m ^ 5 := by
    have hm4 : 128 ≤ m ^ 4 := by
      have h4 : 256 ≤ m ^ 4 := by
        calc 256 = 4 ^ 4 := rfl
          _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
      omega
    have hm5 : m ^ 4 * m = m ^ 5 := by rw [← Nat.pow_succ]
    calc 64 * (m + 1) ≤ 128 * m := by omega
      _ ≤ m ^ 4 * m := Nat.mul_le_mul_right m hm4
      _ = m ^ 5 := hm5
  have hbound : (64 * (m + 1)) ^ (5 ^ (d + 1)) ≤ n := by
    calc (64 * (m + 1)) ^ (5 ^ (d + 1))
        ≤ (m ^ 5) ^ (5 ^ (d + 1)) := Nat.pow_le_pow_left h64 _
      _ = m ^ (5 * 5 ^ (d + 1)) := by rw [← Nat.pow_mul]
      _ = m ^ (5 ^ (d + 2)) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ n := hn
  have hlb := ac0Frege_fOntoPhp_size_lower_bound_of_param d n (m + 1) (by omega) hbound π
  simpa only [Nat.add_sub_cancel] using hlb

/-- **Exponential `AC⁰`-Frege Lower Bound for `fOntoPhpCNF n`:**
For every depth `d`, setting `E := 5 ^ (d + 2)` and `N₀ := 4 ^ E`, every `n ≥ N₀` and every
`π : AC0FregeRefutation (fOntoPhpCNF n) d` satisfies `2 ^ (natRoot E n) ≤ π.symbolSize`. -/
theorem ac0Frege_fOntoPhp_exponential_lower_bound (d : Nat) :
    let E := 5 ^ (d + 2)
    let N₀ := 4 ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (fOntoPhpCNF n) d),
      4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize := by
  intro E N₀ n hn π
  have hEpos : 1 ≤ E := Nat.pow_pos (by omega)
  have hm4 : 4 ≤ natRoot E n := natRoot_ge_of_pow_le hEpos hn
  have hpow : (natRoot E n) ^ E ≤ n := natRoot_pow_le E n hEpos
  exact ⟨hm4, ac0Frege_fOntoPhp_exp_lower_bound_of_pow d n (natRoot E n) hm4 hpow π⟩

/-! ### Section 3: Ben-Sasson Bounded-Degree `Tseitin` Contradictions & `AC⁰`-Frege Lower Bound -/

/-- Number of vertices in the Ben-Sasson bipartite-comb Tseitin graph `benSassonGraph n`:
`n + 1` pigeon chains of length `n` plus `n` hole chains of length `n + 1`, totaling
`2 * (n + 1) * n` vertices. -/
def bsNumV (n : Nat) : Nat := 2 * ((n + 1) * n)

/-- Number of edges in `benSassonGraph n`: `(n + 1) * n` cross edges, `(n + 1) * (n - 1)`
pigeon-spine edges, and `n * n` hole-spine edges. -/
def bsNumE (n : Nat) : Nat := (n + 1) * n + (n + 1) * (n - 1) + n * n

private theorem bs_div_lt {a b k : Nat} (hk : k < a * b) : k / b < a := by
  by_cases hb : b = 0
  · subst hb; simp at hk
  · cases Nat.lt_or_ge (k / b) a with
    | inl h => exact h
    | inr h =>
      exfalso
      have hmul : a * b ≤ (k / b) * b := Nat.mul_le_mul_right b h
      have hdm := Nat.div_add_mod k b
      have hm : k % b < b := Nat.mod_lt k (Nat.pos_of_ne_zero hb)
      rw [Nat.mul_comm] at hdm
      omega

private theorem bs_mod_lt {a b k : Nat} (hk : k < a * b) : k % b < b := by
  by_cases hb : b = 0
  · subst hb; simp at hk
  · exact Nat.mod_lt k (Nat.pos_of_ne_zero hb)

/-- Pigeon-comb vertex `u_{i, j}` in `benSassonGraph n` (`i : Fin (n + 1), j : Fin n`). -/
def bsPVert (n : Nat) (i : Fin (n + 1)) (j : Fin n) : Fin (bsNumV n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n := j.isLt
    have hmul : i.val * n ≤ n * n := Nat.mul_le_mul_right n hi
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    dsimp only [bsNumV]
    rw [Nat.two_mul, Nat.succ_mul]
    omega⟩

/-- Hole-comb vertex `v_{i, j}` in `benSassonGraph n` (`i : Fin (n + 1), j : Fin n`). -/
def bsHVert (n : Nat) (i : Fin (n + 1)) (j : Fin n) : Fin (bsNumV n) :=
  ⟨(n + 1) * n + i.val * n + j.val, by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n := j.isLt
    have hmul : i.val * n ≤ n * n := Nat.mul_le_mul_right n hi
    dsimp only [bsNumV]
    rw [Nat.two_mul, Nat.succ_mul]
    omega⟩

/-- Cross edge `e_{i, j}` connecting `u_{i, j}` and `v_{i, j}` in `benSassonGraph n`. -/
def bsCrossEdge (n : Nat) (i : Fin (n + 1)) (j : Fin n) : Fin (bsNumE n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n := j.isLt
    have hmul : i.val * n ≤ n * n := Nat.mul_le_mul_right n hi
    dsimp only [bsNumE]
    rw [Nat.succ_mul]
    omega⟩

/-- Pigeon-spine edge `r_{i, j}` connecting `u_{i, j}` and `u_{i, j + 1}` (`j < n - 1`). -/
def bsPSpineEdge (n : Nat) (i : Fin (n + 1)) (j : Fin (n - 1)) : Fin (bsNumE n) :=
  ⟨(n + 1) * n + i.val * (n - 1) + j.val, by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n - 1 := j.isLt
    have hmul : i.val * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hi
    dsimp only [bsNumE]
    have hs : (n + 1) * (n - 1) = n * (n - 1) + (n - 1) := Nat.succ_mul n (n - 1)
    omega⟩

/-- Hole-spine edge `h_{i, j}` connecting `v_{i, j}` and `v_{i + 1, j}` (`i < n`). -/
def bsHSpineEdge (n : Nat) (i : Fin n) (j : Fin n) : Fin (bsNumE n) :=
  ⟨(n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val, by
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have hhi : i.val + 1 ≤ n := hi
    have hmul : i.val * n + n ≤ n * n := by
      have hm : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hhi
      rw [Nat.succ_mul] at hm
      exact hm
    dsimp only [bsNumE]
    omega⟩

/-- Bound on the index of pigeon-comb vertex `bsPVert n i j`. -/
theorem bsPVert_val_lt {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    (bsPVert n i j).val < (n + 1) * n := by
  dsimp only [bsPVert]
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val < n := j.isLt
  have hmul : i.val * n ≤ n * n := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul]
  omega

/-- Disjointness between pigeon-comb vertices and hole-comb vertices. -/
theorem bsPVert_ne_bsHVert {n : Nat} (i₁ i₂ : Fin (n + 1)) (j₁ j₂ : Fin n) :
    bsPVert n i₁ j₁ ≠ bsHVert n i₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  have h1 := bsPVert_val_lt i₁ j₁
  dsimp only [bsHVert] at hv
  omega

/-- Injectivity of `bsPVert n`. -/
theorem bsPVert_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : bsPVert n i₁ j₁ = bsPVert n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bsPVert] at hv
  have h1 := bs_div_lt (a := n + 1) (b := n) (k := i₁.val * n + j₁.val)
    (by rw [← (show (bsPVert n i₁ j₁).val = i₁.val * n + j₁.val from rfl)]; exact bsPVert_val_lt i₁ j₁)
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
      have hle := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hle
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have hle := Nat.mul_le_mul_right n hgt
        rw [Nat.succ_mul] at hle
        omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Injectivity of `bsHVert n`. -/
theorem bsHVert_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : bsHVert n i₁ j₁ = bsHVert n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bsHVert] at hv
  have hv' : i₁.val * n + j₁.val = i₂.val * n + j₂.val := by omega
  have hpe : bsPVert n i₁ j₁ = bsPVert n i₂ j₂ := Fin.ext hv'
  exact bsPVert_inj hpe

/-- Injectivity of `bsCrossEdge n`. -/
theorem bsCrossEdge_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : bsCrossEdge n i₁ j₁ = bsCrossEdge n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bsCrossEdge] at hv
  exact bsPVert_inj (Fin.ext hv)

/-- Injectivity of `bsPSpineEdge n`. -/
theorem bsPSpineEdge_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin (n - 1)}
    (h : bsPSpineEdge n i₁ j₁ = bsPSpineEdge n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bsPSpineEdge] at hv
  have hv' : i₁.val * (n - 1) + j₁.val = i₂.val * (n - 1) + j₂.val := by omega
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
      have hle := Nat.mul_le_mul_right (n - 1) hlt
      rw [Nat.succ_mul] at hle
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have hle := Nat.mul_le_mul_right (n - 1) hgt
        rw [Nat.succ_mul] at hle
        omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv'; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Injectivity of `bsHSpineEdge n`. -/
theorem bsHSpineEdge_inj {n : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin n}
    (h : bsHSpineEdge n i₁ j₁ = bsHSpineEdge n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bsHSpineEdge] at hv
  have hv' : i₁.val * n + j₁.val = i₂.val * n + j₂.val := by omega
  have hpe : bsPVert n ⟨i₁.val, by omega⟩ j₁ = bsPVert n ⟨i₂.val, by omega⟩ j₂ := Fin.ext hv'
  have ⟨hi, hj⟩ := bsPVert_inj hpe
  have hiv : i₁.val = i₂.val := congrArg (Fin.val (n := n + 1)) hi
  exact ⟨Fin.ext hiv, hj⟩

/-- Disjointness between cross edges and pigeon-spine edges. -/
theorem bsCrossEdge_ne_pSpine {n : Nat} (i₁ : Fin (n + 1)) (j₁ : Fin n)
    (i₂ : Fin (n + 1)) (j₂ : Fin (n - 1)) :
    bsCrossEdge n i₁ j₁ ≠ bsPSpineEdge n i₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  have hlt : (bsCrossEdge n i₁ j₁).val < (n + 1) * n := by
    change (bsPVert n i₁ j₁).val < (n + 1) * n
    exact bsPVert_val_lt i₁ j₁
  dsimp only [bsCrossEdge, bsPSpineEdge] at hv hlt
  omega

/-- Disjointness between cross edges and hole-spine edges. -/
theorem bsCrossEdge_ne_hSpine {n : Nat} (i₁ : Fin (n + 1)) (j₁ : Fin n)
    (i₂ j₂ : Fin n) :
    bsCrossEdge n i₁ j₁ ≠ bsHSpineEdge n i₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  have hlt : (bsCrossEdge n i₁ j₁).val < (n + 1) * n := by
    change (bsPVert n i₁ j₁).val < (n + 1) * n
    exact bsPVert_val_lt i₁ j₁
  dsimp only [bsCrossEdge, bsHSpineEdge] at hv hlt
  omega

/-- Disjointness between pigeon-spine edges and hole-spine edges. -/
theorem bsPSpineEdge_ne_hSpine {n : Nat} (i₁ : Fin (n + 1)) (j₁ : Fin (n - 1))
    (i₂ j₂ : Fin n) :
    bsPSpineEdge n i₁ j₁ ≠ bsHSpineEdge n i₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  have hhi : i₁.val ≤ n := Nat.lt_succ_iff.mp i₁.isLt
  have hj1 : j₁.val < n - 1 := j₁.isLt
  have hmul : i₁.val * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hhi
  have hs : (n + 1) * (n - 1) = n * (n - 1) + (n - 1) := Nat.succ_mul n (n - 1)
  dsimp only [bsPSpineEdge, bsHSpineEdge] at hv
  omega

/-- Endpoint function for `benSassonGraph n`, mapping cross, pigeon-spine, and hole-spine
edges to strictly ordered vertex pairs `(u, v)` with `u.val < v.val`. -/
def bsEndpoints (n : Nat) (e : Fin (bsNumE n)) : Fin (bsNumV n) × Fin (bsNumV n) :=
  if h1 : e.val < (n + 1) * n then
    let i : Fin (n + 1) := ⟨e.val / n, bs_div_lt h1⟩
    let j : Fin n := ⟨e.val % n, bs_mod_lt h1⟩
    (bsPVert n i j, bsHVert n i j)
  else if h2 : e.val < (n + 1) * n + (n + 1) * (n - 1) then
    let k := e.val - (n + 1) * n
    have hk : k < (n + 1) * (n - 1) := by omega
    let i : Fin (n + 1) := ⟨k / (n - 1), bs_div_lt hk⟩
    let j : Fin (n - 1) := ⟨k % (n - 1), bs_mod_lt hk⟩
    (bsPVert n i ⟨j.val, by omega⟩, bsPVert n i ⟨j.val + 1, by omega⟩)
  else
    let k := e.val - (n + 1) * n - (n + 1) * (n - 1)
    have hk : k < n * n := by
      have he := e.isLt
      dsimp only [bsNumE] at he
      omega
    let i : Fin n := ⟨k / n, bs_div_lt hk⟩
    let j : Fin n := ⟨k % n, bs_mod_lt hk⟩
    (bsHVert n ⟨i.val, by omega⟩ j, bsHVert n ⟨i.val + 1, by omega⟩ j)

private theorem bsEndpoints_no_self_loop (n : Nat) (e : Fin (bsNumE n)) :
    (bsEndpoints n e).1 ≠ (bsEndpoints n e).2 := by
  dsimp only [bsEndpoints]
  split
  · exact bsPVert_ne_bsHVert _ _ _ _
  · split
    · intro h
      have ⟨_, hj⟩ := bsPVert_inj h
      have hv := congrArg Fin.val hj
      simp only at hv
      omega
    · intro h
      have ⟨hi, _⟩ := bsHVert_inj h
      have hv := congrArg Fin.val hi
      simp only at hv
      omega

/-- **Ben-Sasson Bipartite-Comb Graph (`benSassonGraph n`):**
Degree-`≤ 3` undirected loopless graph with `2(n + 1)n` vertices and `(n+1)n + (n+1)(n-1) + n^2`
edges. -/
def benSassonGraph (n : Nat) : TseitinGraph where
  numV := bsNumV n
  numE := bsNumE n
  endpoints := bsEndpoints n
  no_self_loop := bsEndpoints_no_self_loop n

private theorem div_mod_add {a b k : Nat} (hb : 0 < b) (hk : k < b) :
    (a * b + k) / b = a ∧ (a * b + k) % b = k := by
  have hd : (a * b + k) / b = a := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left k a hb, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hm : (a * b + k) % b = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  exact ⟨hd, hm⟩

/-- Endpoints of a cross edge `bsCrossEdge n i j` are `(bsPVert n i j, bsHVert n i j)`. -/
theorem bsEndpoints_cross {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    (benSassonGraph n).endpoints (bsCrossEdge n i j) = (bsPVert n i j, bsHVert n i j) := by
  have h1 : (bsCrossEdge n i j).val < (n + 1) * n := by
    change (bsPVert n i j).val < (n + 1) * n
    exact bsPVert_val_lt i j
  dsimp only [benSassonGraph, bsEndpoints]
  split
  · have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have ⟨hd, hm⟩ := div_mod_add (a := i.val) hpos j.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only [bsPVert, bsCrossEdge]
      rw [hd, hm]
    · dsimp only [bsHVert, bsCrossEdge]
      rw [hd, hm]
  · rename_i hneg
    exact False.elim (hneg h1)

/-- Endpoints of a pigeon-spine edge `bsPSpineEdge n i j` are `bsPVert n i j` and `bsPVert n i (j + 1)`. -/
theorem bsEndpoints_pSpine {n : Nat} (i : Fin (n + 1)) (j : Fin (n - 1)) :
    (benSassonGraph n).endpoints (bsPSpineEdge n i j) =
      (bsPVert n i ⟨j.val, by omega⟩, bsPVert n i ⟨j.val + 1, by omega⟩) := by
  have hge : ¬ ((bsPSpineEdge n i j).val < (n + 1) * n) := by
    dsimp only [bsPSpineEdge]
    omega
  have h2 : (bsPSpineEdge n i j).val < (n + 1) * n + (n + 1) * (n - 1) := by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n - 1 := j.isLt
    have hmul : i.val * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hi
    have hs : (n + 1) * (n - 1) = n * (n - 1) + (n - 1) := Nat.succ_mul n (n - 1)
    dsimp only [bsPSpineEdge]
    omega
  dsimp only [benSassonGraph, bsEndpoints]
  split
  · rename_i h1
    exact False.elim (hge h1)
  · have hpos : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hk_eq : (bsPSpineEdge n i j).val - (n + 1) * n = i.val * (n - 1) + j.val := by
      dsimp only [bsPSpineEdge]
      omega
    have ⟨hd, hm⟩ := div_mod_add (a := i.val) hpos j.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [bsPVert, hk_eq, hd, hm]
    · simp only [bsPVert, hk_eq, hd, hm]

/-- Endpoints of a hole-spine edge `bsHSpineEdge n i j` are `bsHVert n i j` and `bsHVert n (i + 1) j`. -/
theorem bsEndpoints_hSpine {n : Nat} (i j : Fin n) :
    (benSassonGraph n).endpoints (bsHSpineEdge n i j) =
      (bsHVert n ⟨i.val, by omega⟩ j, bsHVert n ⟨i.val + 1, by omega⟩ j) := by
  have hge1 : ¬ ((bsHSpineEdge n i j).val < (n + 1) * n) := by
    dsimp only [bsHSpineEdge]
    omega
  have hge2 : ¬ ((bsHSpineEdge n i j).val < (n + 1) * n + (n + 1) * (n - 1)) := by
    dsimp only [bsHSpineEdge]
    omega
  dsimp only [benSassonGraph, bsEndpoints]
  split
  · rename_i h1
    exact False.elim (hge1 h1)
  · have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hk_eq : (bsHSpineEdge n i j).val - (n + 1) * n - (n + 1) * (n - 1) =
        i.val * n + j.val := by
      dsimp only [bsHSpineEdge]
      omega
    have ⟨hd, hm⟩ := div_mod_add (a := i.val) hpos j.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [bsHVert, hk_eq, hd, hm]
    · simp only [bsHVert, hk_eq, hd, hm]

/-- Surjective edge classification for `e : Fin (bsNumE n)` into cross, pigeon-spine,
or hole-spine edges. -/
theorem bsEdge_cases {n : Nat} (e : Fin (bsNumE n)) :
    (∃ i j, e = bsCrossEdge n i j) ∨
    (∃ i j, e = bsPSpineEdge n i j) ∨
    (∃ i j, e = bsHSpineEdge n i j) := by
  by_cases h1 : e.val < (n + 1) * n
  · refine Or.inl ⟨⟨e.val / n, bs_div_lt h1⟩, ⟨e.val % n, bs_mod_lt h1⟩, Fin.ext ?_⟩
    have hpos : 0 < n := by
      cases n with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    dsimp only [bsCrossEdge]
    have hdm := Nat.div_add_mod e.val n
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  · by_cases h2 : e.val < (n + 1) * n + (n + 1) * (n - 1)
    · have hk : e.val - (n + 1) * n < (n + 1) * (n - 1) := by omega
      have hpos : 0 < n - 1 := by
        cases h : n - 1 with
        | zero => rw [h] at hk; simp at hk
        | succ _ => exact Nat.succ_pos _
      refine Or.inr (Or.inl ⟨⟨(e.val - (n + 1) * n) / (n - 1), bs_div_lt hk⟩,
        ⟨(e.val - (n + 1) * n) % (n - 1), bs_mod_lt hk⟩, Fin.ext ?_⟩)
      dsimp only [bsPSpineEdge]
      have hdm := Nat.div_add_mod (e.val - (n + 1) * n) (n - 1)
      rw [Nat.mul_comm] at hdm
      omega
    · have hk : e.val - (n + 1) * n - (n + 1) * (n - 1) < n * n := by
        have he := e.isLt
        dsimp only [bsNumE] at he
        omega
      have hpos : 0 < n := by
        cases n with
        | zero => simp at hk
        | succ _ => exact Nat.succ_pos _
      refine Or.inr (Or.inr ⟨⟨(e.val - (n + 1) * n - (n + 1) * (n - 1)) / n, bs_div_lt hk⟩,
        ⟨(e.val - (n + 1) * n - (n + 1) * (n - 1)) % n, bs_mod_lt hk⟩, Fin.ext ?_⟩)
      dsimp only [bsHSpineEdge]
      have hdm := Nat.div_add_mod (e.val - (n + 1) * n - (n + 1) * (n - 1)) n
      rw [Nat.mul_comm] at hdm
      omega

/-- Surjective vertex classification for `w : Fin (bsNumV n)` into `bsPVert` or `bsHVert`. -/
theorem bsVert_cases {n : Nat} (w : Fin (bsNumV n)) :
    (∃ i j, w = bsPVert n i j) ∨ (∃ i j, w = bsHVert n i j) := by
  by_cases h1 : w.val < (n + 1) * n
  · refine Or.inl ⟨⟨w.val / n, bs_div_lt h1⟩, ⟨w.val % n, bs_mod_lt h1⟩, Fin.ext ?_⟩
    dsimp only [bsPVert]
    have hdm := Nat.div_add_mod w.val n
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  · have hk : w.val - (n + 1) * n < (n + 1) * n := by
      have hw := w.isLt
      dsimp only [bsNumV] at hw
      omega
    refine Or.inr ⟨⟨(w.val - (n + 1) * n) / n, bs_div_lt hk⟩,
      ⟨(w.val - (n + 1) * n) % n, bs_mod_lt hk⟩, Fin.ext ?_⟩
    dsimp only [bsHVert]
    have hdm := Nat.div_add_mod (w.val - (n + 1) * n) n
    rw [Nat.mul_comm] at hdm
    omega

/-- Vertex charge assignment for `benSassonGraph n`: `true` on `u_{i, n - 1}` (`n + 1` vertices)
and `v_{n, j}` (`n` vertices), `false` everywhere else, giving odd total charge `2n + 1`. -/
def benSassonCharge (n : Nat) (w : Fin (bsNumV n)) : Bool :=
  (decide (w.val < (n + 1) * n) && decide (w.val % n = n - 1)) ||
  decide ((n + 1) * n + n * n ≤ w.val)

/-- Parity charge on pigeon-comb vertex `bsPVert n i j` (`true` iff `j = n - 1`). -/
theorem benSassonCharge_pVert {n : Nat} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin n) :
    benSassonCharge n (bsPVert n i j) = decide (j.val = n - 1) := by
  have hlt := bsPVert_val_lt i j
  dsimp only [benSassonCharge]
  have h1 : decide ((bsPVert n i j).val < (n + 1) * n) = true := decide_eq_true hlt
  have h2 : decide ((n + 1) * n + n * n ≤ (bsPVert n i j).val) = false :=
    decide_eq_false (by omega)
  have hm : (bsPVert n i j).val % n = j.val :=
    (div_mod_add (a := i.val) hn j.isLt).2
  rw [h1, h2, hm, Bool.true_and, Bool.or_false]

/-- Parity charge on hole-comb vertex `bsHVert n i j` (`true` iff `i = n`). -/
theorem benSassonCharge_hVert {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    benSassonCharge n (bsHVert n i j) = decide (i.val = n) := by
  dsimp only [benSassonCharge, bsHVert]
  have hi := i.isLt
  have hj := j.isLt
  have h1 : decide ((n + 1) * n + i.val * n + j.val < (n + 1) * n) = false :=
    decide_eq_false (by omega)
  rw [h1, Bool.false_and, Bool.false_or]
  by_cases hin : i.val = n
  · have hle : (n + 1) * n + n * n ≤ (n + 1) * n + i.val * n + j.val := by
      rw [hin]
      omega
    rw [decide_eq_true hle, decide_eq_true hin]
  · have hlt : i.val + 1 ≤ n := by omega
    have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hlt
    rw [Nat.succ_mul] at hmul
    rw [decide_eq_false hin]
    exact decide_eq_false (by omega)

/-- Ben-Sasson bounded-degree (`Δ ≤ 3`) `Tseitin` contradiction CNF for parameter `n`. -/
def benSassonTseitin (n : Nat) : CNF (bsNumE n) :=
  tseitinCNF (benSassonGraph n) (benSassonCharge n)

private theorem list_map_finRange_val (N : Nat) :
    (List.finRange N).map Fin.val = List.range N := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem xorList_map {α β : Type} (g : β → Bool) (f : α → β) (l : List α) :
    xorList g (l.map f) = xorList (fun x => g (f x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, xorList, ih]

private theorem xorList_append_bs {α : Type} (f : α → Bool) (xs ys : List α) :
    xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih =>
    simp only [List.cons_append, xorList, ih]
    cases f x with
    | false =>
      cases xorList f xs with
      | false => cases xorList f ys with | false => rfl | true => rfl
      | true => cases xorList f ys with | false => rfl | true => rfl
    | true =>
      cases xorList f xs with
      | false => cases xorList f ys with | false => rfl | true => rfl
      | true => cases xorList f ys with | false => rfl | true => rfl

private theorem xorList_all_false {α : Type} (f : α → Bool) (l : List α)
    (hf : ∀ x ∈ l, f x = false) : xorList f l = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [xorList]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy)), Bool.false_xor]

private theorem xorList_all_true {α : Type} (f : α → Bool) (l : List α)
    (hf : ∀ x ∈ l, f x = true) : xorList f l = decide (l.length % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [xorList]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy)),
      List.length_cons]
    have hm2 : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
    rcases hm2 with h | h
    · have h1 : (xs.length + 1) % 2 = 1 := by omega
      rw [h, h1]
      rfl
    · have h0 : (xs.length + 1) % 2 = 0 := by omega
      rw [h, h0]
      rfl

/-- For every `n ≥ 1`, `benSassonCharge n` has odd global parity (`totalCharge = true`). -/
theorem benSassonCharge_total_true {n : Nat} (hn : 1 ≤ n) :
    totalCharge (benSassonGraph n) (benSassonCharge n) = true := by
  let bf : Nat → Bool := fun k =>
    (decide (k < (n + 1) * n) && decide (k % n = n - 1)) ||
    decide ((n + 1) * n + n * n ≤ k)
  have htot : totalCharge (benSassonGraph n) (benSassonCharge n) =
      xorList bf (List.range (bsNumV n)) := by
    dsimp only [totalCharge, benSassonGraph]
    rw [← list_map_finRange_val (bsNumV n), xorList_map]
    rfl
  rw [htot]
  dsimp only [bsNumV]
  rw [Nat.two_mul, List.range_add, xorList_append_bs, xorList_map]
  have hleft : ∀ m : Nat, m ≤ n + 1 → xorList bf (List.range (m * n)) = decide (m % 2 = 1) := by
    intro m hm
    induction m with
    | zero => simp [xorList]
    | succ m ih =>
      rw [Nat.succ_mul, List.range_add, xorList_append_bs, ih (by omega), xorList_map]
      have hseg : xorList (fun x => bf (m * n + x)) (List.range n) = true := by
        have hsplit : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hsplit]
        rw [List.range_add, xorList_append_bs, xorList_map]
        have hfront : xorList (fun x => bf (m * n + x)) (List.range (n - 1)) = false := by
          refine xorList_all_false _ _ (fun x hx => ?_)
          rw [List.mem_range] at hx
          dsimp only [bf]
          have hge : ¬ ((n + 1) * n + n * n ≤ m * n + x) := by
            have hm1 : m * n ≤ n * n := Nat.mul_le_mul_right n (Nat.lt_succ_iff.mp hm)
            rw [Nat.succ_mul]
            omega
          have hnz : (m * n + x) % n ≠ n - 1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [decide_eq_false hge, decide_eq_false hnz, Bool.and_false, Bool.or_false]
        have hlast : xorList (fun x => bf (m * n + (n - 1 + x))) (List.range 1) = true := by
          simp only [List.range_one, xorList, Bool.xor_false]
          dsimp only [bf]
          have hlt0 : m * n + (n - 1) < (n + 1) * n := by
            have hm1 : m * n ≤ n * n := Nat.mul_le_mul_right n (Nat.lt_succ_iff.mp hm)
            rw [Nat.succ_mul]
            omega
          have hmd0 : (m * n + (n - 1)) % n = n - 1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [Nat.add_zero, decide_eq_true hlt0, decide_eq_true hmd0]
          rfl
        rw [← hsplit, hfront, hlast, Bool.false_xor]
      rw [hseg]
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hm2 with h | h
      · have h1 : (m + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : (m + 1) % 2 = 0 := by omega
        simp [h, h0]
  have hright : xorList (fun x => bf ((n + 1) * n + x)) (List.range ((n + 1) * n)) =
      decide (n % 2 = 1) := by
    have hsp : (n + 1) * n = n * n + n := by rw [Nat.succ_mul]
    conv_lhs => rw [hsp]
    rw [List.range_add, xorList_append_bs, xorList_map]
    have hr1 : xorList (fun x => bf ((n + 1) * n + x)) (List.range (n * n)) = false := by
      refine xorList_all_false _ _ (fun x hx => ?_)
      rw [List.mem_range] at hx
      dsimp only [bf]
      have h1 : ¬ ((n + 1) * n + x < (n + 1) * n) := by omega
      have h2 : ¬ ((n + 1) * n + n * n ≤ (n + 1) * n + x) := by omega
      rw [decide_eq_false h1, decide_eq_false h2, Bool.false_and, Bool.or_false]
    have hr2 : xorList (fun x => bf ((n + 1) * n + (n * n + x))) (List.range n) =
        decide ((List.range n).length % 2 = 1) := by
      refine xorList_all_true _ _ (fun x _ => ?_)
      dsimp only [bf]
      have h1 : ¬ ((n + 1) * n + (n * n + x) < (n + 1) * n) := by omega
      have h2 : (n + 1) * n + n * n ≤ (n + 1) * n + (n * n + x) := by omega
      rw [decide_eq_false h1, decide_eq_true h2, Bool.false_and, Bool.false_or]
    rw [← hsp, hr1, hr2, List.length_range, Bool.false_xor]
  rw [hleft (n + 1) (Nat.le_refl _), hright]
  have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn2 with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : (n + 1) % 2 = 0 := by omega
    simp [h, h0]

/-- Unsatisfiability of `benSassonTseitin n` for all `n ≥ 1`. -/
theorem benSassonTseitin_unsat {n : Nat} (hn : 1 ≤ n) :
    (benSassonTseitin n).Unsatisfiable :=
  tseitinCNF_unsat (benSassonGraph n) (benSassonCharge n) (benSassonCharge_total_true hn)

private theorem pairwise_lt_finRange (N : Nat) :
    (List.finRange N).Pairwise (fun a b : Fin N => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem pairwise_lt_eq_of_iff {N : Nat} :
    ∀ (xs ys : List (Fin N)),
      xs.Pairwise (fun a b : Fin N => a.val < b.val) →
      ys.Pairwise (fun a b : Fin N => a.val < b.val) →
      (∀ x : Fin N, x ∈ xs ↔ x ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hmem => by
    have hm := (hmem y).mpr List.mem_cons_self
    cases hm
  | x :: xs, [], _, _, hmem => by
    have hm := (hmem x).mp List.mem_cons_self
    cases hm
  | x :: xs, y :: ys, hpx, hpy, hmem => by
    have hxm : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
    have hym : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
    have hle1 : y.val ≤ x.val := by
      rcases List.mem_cons.mp hxm with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hpy).1 x hrest)
    have hle2 : x.val ≤ y.val := by
      rcases List.mem_cons.mp hym with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hpx).1 y hrest)
    have hxy : x = y := Fin.ext (Nat.le_antisymm hle2 hle1)
    subst hxy
    have hnin_x : x ∉ xs := fun hx =>
      Nat.lt_irrefl _ ((List.pairwise_cons.mp hpx).1 x hx)
    have hnin_y : x ∉ ys := fun hy =>
      Nat.lt_irrefl _ ((List.pairwise_cons.mp hpy).1 x hy)
    congr 1
    refine pairwise_lt_eq_of_iff xs ys (List.pairwise_cons.mp hpx).2
      (List.pairwise_cons.mp hpy).2 (fun z => ?_)
    have hz := hmem z
    constructor
    · intro hzx
      have hne : z ≠ x := fun h => hnin_x (h ▸ hzx)
      rcases List.mem_cons.mp (hz.mp (List.mem_cons_of_mem x hzx)) with rfl | hzrest
      · exact False.elim (hne rfl)
      · exact hzrest
    · intro hzy
      have hne : z ≠ x := fun h => hnin_y (h ▸ hzy)
      rcases List.mem_cons.mp (hz.mpr (List.mem_cons_of_mem x hzy)) with rfl | hzrest
      · exact False.elim (hne rfl)
      · exact hzrest

private theorem filter_finRange_eq_of_pairwise {N : Nat} (p : Fin N → Bool) (xs : List (Fin N))
    (hpx : xs.Pairwise (fun a b : Fin N => a.val < b.val))
    (hiff : ∀ e : Fin N, p e = true ↔ e ∈ xs) :
    (List.finRange N).filter p = xs := by
  refine pairwise_lt_eq_of_iff ((List.finRange N).filter p) xs
    ((pairwise_lt_finRange N).filter p) hpx (fun e => ?_)
  rw [List.mem_filter]
  exact ⟨fun h => (hiff e).mp h.2, fun h => ⟨List.mem_finRange e, (hiff e).mpr h⟩⟩

/-- Canonical local edge neighborhood (`≤ 3` edges) for `bsPVert n i j`. -/
def bsPVertIncList (n : Nat) (i : Fin (n + 1)) (j : Fin n) : List (Fin (bsNumE n)) :=
  [bsCrossEdge n i j] ++
  (if hj0 : 0 < j.val then [bsPSpineEdge n i ⟨j.val - 1, by omega⟩] else []) ++
  (if hj1 : j.val + 1 < n then [bsPSpineEdge n i ⟨j.val, by omega⟩] else [])

/-- Canonical local edge neighborhood (`≤ 3` edges) for `bsHVert n i j`. -/
def bsHVertIncList (n : Nat) (i : Fin (n + 1)) (j : Fin n) : List (Fin (bsNumE n)) :=
  [bsCrossEdge n i j] ++
  (if hi0 : 0 < i.val then [bsHSpineEdge n ⟨i.val - 1, by omega⟩ j] else []) ++
  (if hi1 : i.val < n then [bsHSpineEdge n ⟨i.val, hi1⟩ j] else [])

private theorem pairwise_lt_two {N : Nat} {a b : Fin N} (hab : a.val < b.val) :
    ([a, b] : List (Fin N)).Pairwise (fun x y => x.val < y.val) :=
  List.pairwise_cons.mpr ⟨fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hab,
    List.pairwise_singleton _ _⟩

private theorem pairwise_lt_three {N : Nat} {a b c : Fin N}
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    ([a, b, c] : List (Fin N)).Pairwise (fun x y => x.val < y.val) :=
  List.pairwise_cons.mpr ⟨fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact hab
    · rcases List.mem_singleton.mp hy2 with rfl
      exact Nat.lt_trans hab hbc,
    pairwise_lt_two hbc⟩

/-- Exact edge incidence list of pigeon-comb vertex `bsPVert n i j`. -/
theorem incEdges_bsPVert {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    incEdges (benSassonGraph n) (bsPVert n i j) = bsPVertIncList n i j := by
  dsimp only [incEdges, benSassonGraph]
  refine filter_finRange_eq_of_pairwise _ (bsPVertIncList n i j) ?_ ?_
  · dsimp only [bsPVertIncList]
    have hcp : ∀ (j' : Fin (n - 1)), (bsCrossEdge n i j).val < (bsPSpineEdge n i j').val := by
      intro j'
      have hlt : (bsCrossEdge n i j).val < (n + 1) * n := by
        change (bsPVert n i j).val < (n + 1) * n
        exact bsPVert_val_lt i j
      dsimp only [bsPSpineEdge]
      omega
    by_cases hj0 : 0 < j.val
    · by_cases hj1 : j.val + 1 < n
      · simp only [hj0, hj1, ↓reduceDIte]
        exact pairwise_lt_three (hcp _) (by dsimp only [bsPSpineEdge]; omega)
      · simp only [hj0, hj1, ↓reduceDIte, List.append_nil]
        exact pairwise_lt_two (hcp _)
    · by_cases hj1 : j.val + 1 < n
      · simp only [hj0, hj1, ↓reduceDIte, List.append_nil]
        exact pairwise_lt_two (hcp _)
      · simp only [hj0, hj1, ↓reduceDIte, List.append_nil]
        exact List.pairwise_singleton _ _
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    intro e
    constructor
    · intro hor
      rcases bsEdge_cases e with ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩
      · have hbc : bsEndpoints n (bsCrossEdge n i' j') = (bsPVert n i' j', bsHVert n i' j') :=
          bsEndpoints_cross i' j'
        rw [hbc] at hor
        rcases hor with heq | heq
        · have ⟨hi, hj⟩ := bsPVert_inj heq
          subst hi; subst hj
          simp [bsPVertIncList]
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq.symm)
      · have hbp : bsEndpoints n (bsPSpineEdge n i' j') =
            (bsPVert n i' ⟨j'.val, by omega⟩, bsPVert n i' ⟨j'.val + 1, by omega⟩) :=
          bsEndpoints_pSpine i' j'
        rw [hbp] at hor
        rcases hor with heq | heq
        · have ⟨hi, hj⟩ := bsPVert_inj heq
          subst hi
          have hv : j'.val = j.val := congrArg Fin.val hj
          have hj1 : j.val + 1 < n := by omega
          have hj'eq : j' = ⟨j.val, by omega⟩ := Fin.ext hv
          rw [hj'eq]
          dsimp only [bsPVertIncList]
          simp [hj1]
        · have ⟨hi, hj⟩ := bsPVert_inj heq
          subst hi
          have hv : j'.val + 1 = j.val := congrArg Fin.val hj
          have hj0 : 0 < j.val := by omega
          have hj'eq : j' = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj'eq]
          dsimp only [bsPVertIncList]
          simp [hj0]
      · have hbh : bsEndpoints n (bsHSpineEdge n i' j') =
            (bsHVert n ⟨i'.val, by omega⟩ j', bsHVert n ⟨i'.val + 1, by omega⟩ j') :=
          bsEndpoints_hSpine i' j'
        rw [hbh] at hor
        rcases hor with heq | heq
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq.symm)
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq.symm)
    · intro hmem
      dsimp only [bsPVertIncList] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (rfl | hpL) | hpR
      · left
        have hbc : bsEndpoints n (bsCrossEdge n i j) = (bsPVert n i j, bsHVert n i j) :=
          bsEndpoints_cross i j
        exact congrArg Prod.fst hbc
      · by_cases hj0 : 0 < j.val
        · simp only [hj0, ↓reduceDIte] at hpL
          rcases List.mem_singleton.mp hpL with rfl
          right
          have hbp : bsEndpoints n (bsPSpineEdge n i ⟨j.val - 1, by omega⟩) =
              (bsPVert n i ⟨j.val - 1, by omega⟩, bsPVert n i ⟨j.val - 1 + 1, by omega⟩) :=
            bsEndpoints_pSpine i ⟨j.val - 1, by omega⟩
          rw [hbp]
          exact congrArg (bsPVert n i) (Fin.ext (by dsimp; omega))
        · simp only [hj0, ↓reduceDIte] at hpL
          cases hpL
      · by_cases hj1 : j.val + 1 < n
        · simp only [hj1, ↓reduceDIte] at hpR
          rcases List.mem_singleton.mp hpR with rfl
          left
          have hbp : bsEndpoints n (bsPSpineEdge n i ⟨j.val, by omega⟩) =
              (bsPVert n i ⟨j.val, by omega⟩, bsPVert n i ⟨j.val + 1, by omega⟩) :=
            bsEndpoints_pSpine i ⟨j.val, by omega⟩
          exact congrArg Prod.fst hbp
        · simp only [hj1, ↓reduceDIte] at hpR
          cases hpR

/-- Exact edge incidence list of hole-comb vertex `bsHVert n i j`. -/
theorem incEdges_bsHVert {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    incEdges (benSassonGraph n) (bsHVert n i j) = bsHVertIncList n i j := by
  dsimp only [incEdges, benSassonGraph]
  refine filter_finRange_eq_of_pairwise _ (bsHVertIncList n i j) ?_ ?_
  · dsimp only [bsHVertIncList]
    have hch : ∀ (i' : Fin n), (bsCrossEdge n i j).val < (bsHSpineEdge n i' j).val := by
      intro i'
      have hlt : (bsCrossEdge n i j).val < (n + 1) * n := by
        change (bsPVert n i j).val < (n + 1) * n
        exact bsPVert_val_lt i j
      dsimp only [bsHSpineEdge]
      omega
    by_cases hi0 : 0 < i.val
    · by_cases hi1 : i.val < n
      · simp only [hi0, hi1, ↓reduceDIte]
        refine pairwise_lt_three (hch _) ?_
        dsimp only [bsHSpineEdge]
        have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hle : (i.val - 1 + 1) * n ≤ i.val * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.succ_mul] at hle
        omega
      · simp only [hi0, hi1, ↓reduceDIte, List.append_nil]
        exact pairwise_lt_two (hch _)
    · by_cases hi1 : i.val < n
      · simp only [hi0, hi1, ↓reduceDIte, List.append_nil]
        exact pairwise_lt_two (hch _)
      · simp only [hi0, hi1, ↓reduceDIte, List.append_nil]
        exact List.pairwise_singleton _ _
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    intro e
    constructor
    · intro hor
      rcases bsEdge_cases e with ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩
      · have hbc : bsEndpoints n (bsCrossEdge n i' j') = (bsPVert n i' j', bsHVert n i' j') :=
          bsEndpoints_cross i' j'
        rw [hbc] at hor
        rcases hor with heq | heq
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq)
        · have ⟨hi, hj⟩ := bsHVert_inj heq
          subst hi; subst hj
          simp [bsHVertIncList]
      · have hbp : bsEndpoints n (bsPSpineEdge n i' j') =
            (bsPVert n i' ⟨j'.val, by omega⟩, bsPVert n i' ⟨j'.val + 1, by omega⟩) :=
          bsEndpoints_pSpine i' j'
        rw [hbp] at hor
        rcases hor with heq | heq
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq)
        · exact False.elim (bsPVert_ne_bsHVert _ _ _ _ heq)
      · have hbh : bsEndpoints n (bsHSpineEdge n i' j') =
            (bsHVert n ⟨i'.val, by omega⟩ j', bsHVert n ⟨i'.val + 1, by omega⟩ j') :=
          bsEndpoints_hSpine i' j'
        rw [hbh] at hor
        rcases hor with heq | heq
        · have ⟨hi, hj⟩ := bsHVert_inj heq
          subst hj
          have hv : i'.val = i.val := congrArg (Fin.val (n := n + 1)) hi
          have hi1 : i.val < n := by omega
          have hi'eq : i' = ⟨i.val, hi1⟩ := Fin.ext hv
          rw [hi'eq]
          dsimp only [bsHVertIncList]
          simp [hi1]
        · have ⟨hi, hj⟩ := bsHVert_inj heq
          subst hj
          have hv : i'.val + 1 = i.val := congrArg (Fin.val (n := n + 1)) hi
          have hi0 : 0 < i.val := by omega
          have hi'eq : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi'eq]
          dsimp only [bsHVertIncList]
          simp [hi0]
    · intro hmem
      dsimp only [bsHVertIncList] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (rfl | hhU) | hhD
      · right
        have hbc : bsEndpoints n (bsCrossEdge n i j) = (bsPVert n i j, bsHVert n i j) :=
          bsEndpoints_cross i j
        exact congrArg Prod.snd hbc
      · by_cases hi0 : 0 < i.val
        · simp only [hi0, ↓reduceDIte] at hhU
          rcases List.mem_singleton.mp hhU with rfl
          right
          have hbh : bsEndpoints n (bsHSpineEdge n ⟨i.val - 1, by omega⟩ j) =
              (bsHVert n ⟨i.val - 1, by omega⟩ j, bsHVert n ⟨i.val - 1 + 1, by omega⟩ j) :=
            bsEndpoints_hSpine ⟨i.val - 1, by omega⟩ j
          rw [hbh]
          exact congrArg (fun x => bsHVert n x j) (Fin.ext (by dsimp; omega))
        · simp only [hi0, ↓reduceDIte] at hhU
          cases hhU
      · by_cases hi1 : i.val < n
        · simp only [hi1, ↓reduceDIte] at hhD
          rcases List.mem_singleton.mp hhD with rfl
          left
          have hbh : bsEndpoints n (bsHSpineEdge n ⟨i.val, hi1⟩ j) =
              (bsHVert n ⟨i.val, by omega⟩ j, bsHVert n ⟨i.val + 1, by omega⟩ j) :=
            bsEndpoints_hSpine ⟨i.val, hi1⟩ j
          exact congrArg Prod.fst hbh
        · simp only [hi1, ↓reduceDIte] at hhD
          cases hhD

private theorem bsPVertIncList_length_le (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    (bsPVertIncList n i j).length ≤ 3 := by
  dsimp only [bsPVertIncList]
  rw [List.length_append, List.length_append]
  split
  · split
    · simp
    · simp
  · split
    · simp
    · simp

private theorem bsHVertIncList_length_le (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    (bsHVertIncList n i j).length ≤ 3 := by
  dsimp only [bsHVertIncList]
  rw [List.length_append, List.length_append]
  split
  · split
    · simp
    · simp
  · split
    · simp
    · simp

/-- Every vertex of `benSassonGraph n` has degree `≤ 3`. -/
theorem benSassonGraph_degree_le_three (n : Nat) :
    ∀ w : Fin (benSassonGraph n).numV, (incEdges (benSassonGraph n) w).length ≤ 3 := by
  intro w
  dsimp only [benSassonGraph] at w ⊢
  rcases bsVert_cases w with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · change (incEdges (benSassonGraph n) (bsPVert n i j)).length ≤ 3
    rw [incEdges_bsPVert]
    exact bsPVertIncList_length_le n i j
  · change (incEdges (benSassonGraph n) (bsHVert n i j)).length ≤ 3
    rw [incEdges_bsHVert]
    exact bsHVertIncList_length_le n i j

/-- Every clause of `benSassonTseitin n` has width `≤ 3`. -/
theorem benSassonTseitin_width_le (n : Nat) :
    ∀ c ∈ benSassonTseitin n, c.length ≤ 3 := by
  intro c hc
  dsimp only [benSassonTseitin, tseitinCNF, benSassonGraph] at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨w, _, hcw⟩ := hc
  exact Nat.le_trans (parityClausesAux_len_le _ _ c hcw) (benSassonGraph_degree_le_three n w)

/-! ### Section 3B: Ben-Sasson Constant-Depth Substitution Map `benSassonSubst` -/

/-- Literal-level substitution helper matching `substAC02 σ (litToAC02 l)`. -/
def substLit {n m : Nat} (σ : Fin n → AC02Formula m) (l : Lit n) : AC02Formula m :=
  if l.sign then σ l.var else .neg (σ l.var)

private theorem substAC02_substList_eq {n m : Nat} (σ : Fin n → AC02Formula m) :
    ∀ (fs : List (AC02Formula n)), substAC02.substList σ fs = fs.map (substAC02 σ)
  | [] => rfl
  | f :: fs => by
    change substAC02 σ f :: substAC02.substList σ fs = substAC02 σ f :: fs.map (substAC02 σ)
    rw [substAC02_substList_eq σ fs]

/-- Substituting `σ` into `clauseToAC02 c` yields `.orList (c.map (substLit σ))`. -/
theorem substAC02_clauseToAC02 {n m : Nat} (σ : Fin n → AC02Formula m) (c : Clause n) :
    substAC02 σ (clauseToAC02 c) = .orList (c.map (substLit σ)) := by
  dsimp only [clauseToAC02, substAC02]
  congr 1
  rw [substAC02_substList_eq, List.map_map]
  congr 1
  funext l
  dsimp only [Function.comp_apply, litToAC02, substLit]
  cases l.sign <;> rfl

/-- Variable list `x_{i, 0}, ..., x_{i, n-1}` along pigeon row `i`. -/
def pigeonRowVars (n : Nat) (i : Fin (n + 1)) : List (Fin ((n + 1) * n)) :=
  (List.finRange n).map (phpVar n i)

/-- Length of `pigeonRowVars n i` is `n`. -/
theorem pigeonRowVars_length (n : Nat) (i : Fin (n + 1)) :
    (pigeonRowVars n i).length = n := by
  dsimp only [pigeonRowVars]
  rw [List.length_map, List.length_finRange]

/-- Variable list `x_{0, j}, ..., x_{n, j}` along hole column `j`. -/
def holeColVars (n : Nat) (j : Fin n) : List (Fin ((n + 1) * n)) :=
  (List.finRange (n + 1)).map (fun i => phpVar n i j)

/-- Length of `holeColVars n j` is `n + 1`. -/
theorem holeColVars_length (n : Nat) (j : Fin n) :
    (holeColVars n j).length = n + 1 := by
  dsimp only [holeColVars]
  rw [List.length_map, List.length_finRange]

/-- Ben-Sasson (2002) constant-depth (`depth ≤ 1`) formula substitution mapping edges of
`benSassonGraph n` to `PHP` atoms and row/column prefix-`OR` formulas over `fOntoPhpCNF n`. -/
def benSassonSubst (n : Nat) (e : Fin (bsNumE n)) : AC02Formula ((n + 1) * n) :=
  if h1 : e.val < (n + 1) * n then
    .var ⟨e.val, h1⟩
  else if h2 : e.val < (n + 1) * n + (n + 1) * (n - 1) then
    let k := e.val - (n + 1) * n
    have hk : k < (n + 1) * (n - 1) := by omega
    let i : Fin (n + 1) := ⟨k / (n - 1), bs_div_lt hk⟩
    let jVal := k % (n - 1)
    .orList (((pigeonRowVars n i).take (jVal + 1)).map AC02Formula.var)
  else
    let k := e.val - ((n + 1) * n + (n + 1) * (n - 1))
    have hk : k < n * n := by
      have he := e.isLt
      dsimp only [bsNumE] at he
      omega
    let iVal := k / n
    let j : Fin n := ⟨k % n, bs_mod_lt hk⟩
    .orList (((holeColVars n j).take (iVal + 1)).map AC02Formula.var)

/-- Substitution image of a cross edge `bsCrossEdge n i j` is `.var (phpVar n i j)`. -/
theorem benSassonSubst_cross (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    benSassonSubst n (bsCrossEdge n i j) = .var (phpVar n i j) := by
  have hlt : (bsCrossEdge n i j).val < (n + 1) * n := by
    change (bsPVert n i j).val < (n + 1) * n
    exact bsPVert_val_lt i j
  dsimp only [benSassonSubst]
  simp only [hlt, ↓reduceDIte]
  rfl

/-- Substitution image of a pigeon-spine edge `bsPSpineEdge n i j` is the row prefix disjunction. -/
theorem benSassonSubst_pSpine (n : Nat) (i : Fin (n + 1)) (j : Fin (n - 1)) :
    benSassonSubst n (bsPSpineEdge n i j) =
      .orList (((pigeonRowVars n i).take (j.val + 1)).map AC02Formula.var) := by
  have he : (bsPSpineEdge n i j).val = (n + 1) * n + i.val * (n - 1) + j.val := rfl
  have h1 : ¬ ((bsPSpineEdge n i j).val < (n + 1) * n) := by omega
  have h2 : (bsPSpineEdge n i j).val < (n + 1) * n + (n + 1) * (n - 1) := by
    have hm : i.val * (n - 1) ≤ n * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (Nat.lt_succ_iff.mp i.isLt)
    have hs : (n + 1) * (n - 1) = n * (n - 1) + (n - 1) := Nat.succ_mul n (n - 1)
    have hj : j.val < n - 1 := j.isLt
    omega
  dsimp only [benSassonSubst]
  simp only [h1, h2, ↓reduceDIte]
  have hdiv : ((bsPSpineEdge n i j).val - (n + 1) * n) / (n - 1) = i.val ∧
      ((bsPSpineEdge n i j).val - (n + 1) * n) % (n - 1) = j.val := by
    have hk : (bsPSpineEdge n i j).val - (n + 1) * n = i.val * (n - 1) + j.val := by omega
    rw [hk]
    exact div_mod_add (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) j.isLt
  have hlt_k : (bsPSpineEdge n i j).val - (n + 1) * n < (n + 1) * (n - 1) := by omega
  have hieq : (⟨((bsPSpineEdge n i j).val - (n + 1) * n) / (n - 1),
      bs_div_lt hlt_k⟩ : Fin (n + 1)) = i := Fin.ext hdiv.1
  rw [hieq, hdiv.2]

/-- Substitution image of a hole-spine edge `bsHSpineEdge n i j` is the column prefix disjunction. -/
theorem benSassonSubst_hSpine (n : Nat) (i : Fin n) (j : Fin n) :
    benSassonSubst n (bsHSpineEdge n i j) =
      .orList (((holeColVars n j).take (i.val + 1)).map AC02Formula.var) := by
  have he_val : (bsHSpineEdge n i j).val =
      (n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val := rfl
  have h1 : ¬ ((bsHSpineEdge n i j).val < (n + 1) * n) := by omega
  have h2 : ¬ ((bsHSpineEdge n i j).val < (n + 1) * n + (n + 1) * (n - 1)) := by omega
  dsimp only [benSassonSubst]
  simp only [h1, h2, ↓reduceDIte]
  have hdiv : ((bsHSpineEdge n i j).val - ((n + 1) * n + (n + 1) * (n - 1))) / n = i.val ∧
      ((bsHSpineEdge n i j).val - ((n + 1) * n + (n + 1) * (n - 1))) % n = j.val := by
    have hk : (bsHSpineEdge n i j).val - ((n + 1) * n + (n + 1) * (n - 1)) =
        i.val * n + j.val := by omega
    rw [hk]
    exact div_mod_add (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) j.isLt
  have hlt_k : (bsHSpineEdge n i j).val - ((n + 1) * n + (n + 1) * (n - 1)) < n * n := by
    have he := (bsHSpineEdge n i j).isLt
    dsimp only [bsNumE] at he
    omega
  have hjeq : (⟨((bsHSpineEdge n i j).val - ((n + 1) * n + (n + 1) * (n - 1))) % n,
      bs_mod_lt hlt_k⟩ : Fin n) = j := Fin.ext hdiv.2
  rw [hjeq, hdiv.1]

/-- Maximum depth of a list of variable atoms is `0`. -/
theorem maxDepth_varMap {m : Nat} (vs : List (Fin m)) :
    AC02Formula.depth.maxDepth (vs.map AC02Formula.var) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change max (AC02Formula.depth (.var v))
      (AC02Formula.depth.maxDepth (vs.map AC02Formula.var)) = 0
    rw [ih]
    rfl

/-- Total AST symbol size of a list of variable atoms equals its list length. -/
theorem sumSize_varMap {m : Nat} (vs : List (Fin m)) :
    AC02Formula.size.sumSize (vs.map AC02Formula.var) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change 1 + AC02Formula.size.sumSize (vs.map AC02Formula.var) = vs.length + 1
    rw [ih]
    omega

/-- Every list of variable atoms is XOR-free (`allNoXor = true`). -/
theorem allNoXor_varMap {m : Nat} (vs : List (Fin m)) :
    AC02Formula.hasNoXor.allNoXor (vs.map AC02Formula.var) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simpa [List.map_cons, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor] using ih

/-- Every formula produced by `benSassonSubst n` is XOR-free (`hasNoXor = true`). -/
theorem benSassonSubst_hasNoXor (n : Nat) (e : Fin (bsNumE n)) :
    (benSassonSubst n e).hasNoXor = true := by
  dsimp only [benSassonSubst]
  split
  · rfl
  · split
    · change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _
    · change AC02Formula.hasNoXor.allNoXor _ = true
      exact allNoXor_varMap _

/-- Every formula produced by `benSassonSubst n` has alternation depth `≤ 1`. -/
theorem benSassonSubst_depth_le (n : Nat) (e : Fin (bsNumE n)) :
    (benSassonSubst n e).depth ≤ 1 := by
  dsimp only [benSassonSubst]
  split
  · exact Nat.zero_le 1
  · split
    · change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]
    · change 1 + AC02Formula.depth.maxDepth _ ≤ 1
      rw [maxDepth_varMap]

/-- Every formula produced by `benSassonSubst n` has symbol size `≤ n + 2`. -/
theorem benSassonSubst_size_le (n : Nat) (e : Fin (bsNumE n)) :
    (benSassonSubst n e).size ≤ n + 2 := by
  dsimp only [benSassonSubst]
  split
  · change 1 ≤ n + 2
    omega
  · split
    · change 1 + AC02Formula.size.sumSize _ ≤ n + 2
      rw [sumSize_varMap, List.length_take, pigeonRowVars_length]
      omega
    · change 1 + AC02Formula.size.sumSize _ ≤ n + 2
      rw [sumSize_varMap, List.length_take, holeColVars_length]
      omega

/-! ### Section 5: Monotonic `AC⁰`-Frege Derivation Builders & Sequent Packing Combinators -/

/-- Rewrite `List.getElem?` on `AC0Sequent` lists into `ac0FregeGet`. -/
theorem ac0FregeGet_eq {m : Nat} (l : List (AC0Sequent m)) (i : Nat) :
    l[i]? = ac0FregeGet l i := rfl

/-- Boolean subset decision lemma for arbitrary `DecidableEq` instances. -/
theorem listSubsetBool_any_eq_true {α : Type} (inst : DecidableEq α) (xs ys : List α)
    (h : ∀ x ∈ xs, x ∈ ys) : @listSubsetBool α inst xs ys = true :=
  @listSubsetBool_eq_true_iff α inst xs ys |>.mpr h

/-- Equivalence between `AC02Formula.hasNoXor.allNoXor` and `List.all AC02Formula.hasNoXor`. -/
theorem allNoXor_eq_all {m : Nat} :
    ∀ (fs : List (AC02Formula m)),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by
    change (f.hasNoXor && AC02Formula.hasNoXor.allNoXor fs) =
      (f.hasNoXor && fs.all AC02Formula.hasNoXor)
    rw [allNoXor_eq_all fs]

/-- Universal XOR-freedom helper for formula lists. -/
theorem all_hasNoXor_eq_true {m : Nat} (fs : List (AC02Formula m))
    (h : ∀ φ ∈ fs, φ.hasNoXor = true) : fs.all AC02Formula.hasNoXor = true :=
  List.all_eq_true.mpr h

/-- Every list of variable atoms is XOR-free. -/
theorem all_hasNoXor_of_varMap {m : Nat} (vs : List (Fin m)) :
    (vs.map AC02Formula.var).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]
  intro φ hφ
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
  rfl

/-- Upper bound on `AC02Formula.depth.maxDepth` from elementwise depth bounds. -/
theorem maxDepth_le_of_all {m : Nat} (fs : List (AC02Formula m)) (d : Nat)
    (h : ∀ φ ∈ fs, φ.depth ≤ d) : AC02Formula.depth.maxDepth fs ≤ d := by
  induction fs with
  | nil => exact Nat.zero_le d
  | cons f fs ih =>
    dsimp only [AC02Formula.depth.maxDepth]
    exact Nat.max_le.mpr ⟨h f List.mem_cons_self, ih (fun g hg => h g (List.mem_cons_of_mem f hg))⟩

/-- Sequent depth bound from antecedent and succedent depth bounds. -/
theorem seqDepth_le_of_all {m : Nat} (Γ Δ : List (AC02Formula m)) (d : Nat)
    (hL : ∀ φ ∈ Γ, φ.depth ≤ d) (hR : ∀ φ ∈ Δ, φ.depth ≤ d) :
    (⟨Γ, Δ⟩ : AC0Sequent m).depth ≤ d :=
  Nat.max_le.mpr ⟨maxDepth_le_of_all Γ d hL, maxDepth_le_of_all Δ d hR⟩

/-- Additivity of `AC02Formula.size.sumSize` over list append. -/
theorem sumSize_append_eq {m : Nat} (xs ys : List (AC02Formula m)) :
    AC02Formula.size.sumSize (xs ++ ys) =
      AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
    dsimp only [List.cons_append, AC02Formula.size.sumSize]
    omega

/-- Monotone extension relation preserving all previously derived sequent indices. -/
def MonoExt {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b b' : AC0FregeBuilder cnf d maxSz) : Prop :=
  ∀ k S, ac0FregeGet (ac0FregeRun [] b.steps) k = some S →
    ac0FregeGet (ac0FregeRun [] b'.steps) k = some S

/-- Transitivity of `MonoExt`. -/
theorem monoExt_trans {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    {b₁ b₂ b₃ : AC0FregeBuilder cnf d maxSz}
    (h12 : MonoExt b₁ b₂) (h23 : MonoExt b₂ b₃) : MonoExt b₁ b₃ :=
  fun k S hk => h23 k S (h12 k S hk)

/-- Result bundle for a single derived sequent at a known step delta. -/
structure StRes {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (S : AC0Sequent m) (delta : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  idx : Nat
  mono : MonoExt b builder
  idx_eq : idx = b.steps.length + delta - 1
  get_eq : ac0FregeGet (ac0FregeRun [] builder.steps) idx = some S
  len_eq : builder.steps.length = b.steps.length + delta

/-- Result bundle for deriving a list of target sequents in sequence. -/
structure BrRes {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (targets : List (AC0Sequent m)) (delta : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  idxs : List Nat
  mono : MonoExt b builder
  len_idxs : idxs.length = targets.length
  get_all : ∀ q ∈ idxs.zip targets,
    ac0FregeGet (ac0FregeRun [] builder.steps) q.1 = some q.2
  len_eq : builder.steps.length = b.steps.length + delta

/-- Append one valid `AC0FregeStep` to a builder and package its `StRes`. -/
def pushSt {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (s : AC0FregeStep m)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ d) (hs : s.sequent.size ≤ maxSz) :
    StRes b s.sequent 1 := by
  let r := b.push s hv hd hs
  refine
    { builder := r.1.1
      idx := r.1.2
      mono := fun k S hk => ?_
      idx_eq := ?_
      get_eq := r.2.2.2
      len_eq := ?_ }
  · rw [r.2.1]; exact ac0FregeRun_mono_get b.steps [s] k S hk
  · rw [r.2.2.1]; omega
  · rw [r.2.1, List.length_append, List.length_singleton]

/-- Apply a structural weakening/contraction/permutation step to sequent `i`. -/
def pushStruct {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (Γ Δ Γ' Δ' : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨Γ, Δ⟩)
    (hL : ∀ x ∈ Γ, x ∈ Γ') (hR : ∀ x ∈ Δ, x ∈ Δ')
    (hnxL : Γ'.all AC02Formula.hasNoXor = true)
    (hnxR : Δ'.all AC02Formula.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨Γ', Δ'⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨Γ', Δ'⟩ 1 :=
  pushSt b (.struct i Γ' Δ') (by
    dsimp only [AC0FregeStep.isValid]
    rw [ac0FregeGet_eq, hi]
    dsimp only
    rw [listSubsetBool_any_eq_true _ Γ Γ' hL, listSubsetBool_any_eq_true _ Δ Δ' hR, hnxL, hnxR]
    rfl) hd hs

/-- Apply right `orR` introduction at index `k` of `fs`. -/
def pushOrR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i k : Nat) (fs Γ Δ : List (AC02Formula m))
    (hk : k < fs.length) (hfs : fs.all AC02Formula.hasNoXor = true)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨Γ, fs.getD k (.const false) :: Δ⟩)
    (hd : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨Γ, .orList fs :: Δ⟩ 1 :=
  pushSt b (.orR i k fs Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]
    rw [decide_eq_true hk, hfs, ac0FregeGet_eq, hi]
    simp) hd hs

/-- Apply right negation introduction `negR`. -/
def pushNegR {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (φ : AC02Formula m)
    (Γ Δ : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨φ :: Γ, Δ⟩)
    (hd : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨Γ, .neg φ :: Δ⟩ 1 :=
  pushSt b (.negR i φ Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]
    rw [ac0FregeGet_eq, hi]
    exact decide_eq_true rfl) hd hs

/-- Apply left negation introduction `negL`. -/
def pushNegL {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i : Nat) (φ : AC02Formula m)
    (Γ Δ : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨Γ, φ :: Δ⟩)
    (hd : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨.neg φ :: Γ, Δ⟩ 1 :=
  pushSt b (.negL i φ Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]
    rw [ac0FregeGet_eq, hi]
    exact decide_eq_true rfl) hd hs

/-- Apply left disjunction elimination `orL` over branches `idxs`. -/
def pushOrL {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (idxs : List Nat) (fs Γ Δ : List (AC02Formula m))
    (hlen : idxs.length = fs.length)
    (hnxL : Γ.all AC02Formula.hasNoXor = true)
    (hnxR : Δ.all AC02Formula.hasNoXor = true)
    (hbr : ∀ q ∈ idxs.zip fs,
      ac0FregeGet (ac0FregeRun [] b.steps) q.1 = some ⟨q.2 :: Γ, Δ⟩)
    (hd : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨.orList fs :: Γ, Δ⟩ 1 :=
  pushSt b (.orL idxs fs Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]
    rw [decide_eq_true hlen, hnxL, hnxR]
    have hall : ((idxs.zip fs).all fun p =>
        decide (ac0FregeGet (ac0FregeRun [] b.steps) p.1 = some ⟨p.2 :: Γ, Δ⟩)) = true := by
      rw [List.all_eq_true]
      intro q hq
      exact decide_eq_true (hbr q hq)
    change (true && true && true && ((idxs.zip fs).all fun p =>
      decide (ac0FregeGet (ac0FregeRun [] b.steps) p.1 = some ⟨p.2 :: Γ, Δ⟩))) = true
    rw [hall]
    rfl) hd hs

/-- Apply sequent `cut` on cut formula `φ`. -/
def pushCut {m : Nat} {cnf : CNF m} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (i j : Nat) (φ : AC02Formula m)
    (Γ Δ : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨Γ, φ :: Δ⟩)
    (hj : ac0FregeGet (ac0FregeRun [] b.steps) j = some ⟨φ :: Γ, Δ⟩)
    (hd : (⟨Γ, Δ⟩ : AC0Sequent m).depth ≤ d)
    (hs : (⟨Γ, Δ⟩ : AC0Sequent m).size ≤ maxSz) :
    StRes b ⟨Γ, Δ⟩ 1 :=
  pushSt b (.cut i j φ Γ Δ) (by
    dsimp only [AC0FregeStep.isValid]
    rw [ac0FregeGet_eq, ac0FregeGet_eq, hi, hj]
    simp) hd hs

private def packOrAux {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (fs : List (AC02Formula m))
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1)
    (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz) :
    ∀ (pre post : List (AC02Formula m)) (i : Nat),
      pre ++ post = fs →
      0 < b.steps.length →
      i = b.steps.length - 1 →
      ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨[], post ++ [.orList fs]⟩ →
      { p : AC0FregeBuilder cnf 2 maxSz × Nat //
        MonoExt b p.1 ∧
        0 < p.1.steps.length ∧
        p.2 = p.1.steps.length - 1 ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList fs]⟩ ∧
        p.1.steps.length = b.steps.length + 2 * post.length }
  | _, [], i, _, hpos, hil, hi => ⟨(b, i), fun _ _ h => h, hpos, hil, hi, rfl⟩
  | pre, f :: post, i, hsplit, _, _, hi => by
    let O := AC02Formula.orList fs
    have hnO : O.hasNoXor = true := (allNoXor_eq_all fs).trans hnx
    have hdO : O.depth ≤ 2 := by
      change 1 + AC02Formula.depth.maxDepth fs ≤ 2
      have hm := maxDepth_le_of_all fs 1 hd
      omega
    have hsO : O.size = 1 + AC02Formula.size.sumSize fs := rfl
    have hsub_sum : AC02Formula.size.sumSize post ≤ AC02Formula.size.sumSize fs := by
      have heq := congrArg AC02Formula.size.sumSize hsplit
      rw [sumSize_append_eq] at heq
      dsimp only [AC02Formula.size.sumSize] at heq
      omega
    have hfs_sum : f.size + AC02Formula.size.sumSize post ≤ AC02Formula.size.sumSize fs := by
      have heq := congrArg AC02Formula.size.sumSize hsplit
      rw [sumSize_append_eq] at heq
      dsimp only [AC02Formula.size.sumSize] at heq
      omega
    have hk : pre.length < fs.length := by
      rw [← hsplit, List.length_append, List.length_cons]
      omega
    have hget : fs.getD pre.length (.const false) = f := by
      have heq : (pre ++ f :: post).getD pre.length (.const false) = f := by
        dsimp only [List.getD]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      simpa [hsplit] using heq
    have h1 := pushOrR b i pre.length fs [] (post ++ [O]) hk hnx (by rw [hget]; exact hi)
      (seqDepth_le_of_all [] (O :: post ++ [O]) 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'
        · exact hdO
        · rcases List.mem_append.mp h1' with h2' | h2'
          · exact Nat.le_trans (hd φ (by rw [← hsplit]; simp [h2'])) (Nat.le_succ 1)
          · rcases List.mem_singleton.mp h2' with rfl; exact hdO))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [sumSize_append_eq]
          dsimp only [AC02Formula.size.sumSize]
          change 0 + (O.size + (AC02Formula.size.sumSize post + (O.size + 0))) + 1 ≤ maxSz
          omega)
    have h2 := pushStruct h1.builder h1.idx [] (O :: post ++ [O]) [] (post ++ [O]) h1.get_eq
      (fun _ h => by cases h)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h1'
        · exact List.mem_append_right post List.mem_cons_self
        · exact h1')
      rfl
      (by
        rw [List.all_append, Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun φ hφ => ?_, ?_⟩
        · exact List.all_eq_true.mp hnx φ (by rw [← hsplit]; simp [hφ])
        · simp only [List.all_cons, List.all_nil, Bool.and_true, hnO])
      (seqDepth_le_of_all [] (post ++ [O]) 2 (fun _ h => by cases h) (fun φ hφ => by
        rcases List.mem_append.mp hφ with h2' | h2'
        · exact Nat.le_trans (hd φ (by rw [← hsplit]; simp [h2'])) (Nat.le_succ 1)
        · rcases List.mem_singleton.mp h2' with rfl; exact hdO))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [sumSize_append_eq]
          dsimp only [AC02Formula.size.sumSize]; omega)
    have hrec := packOrAux h2.builder fs hnx hd hsz (pre ++ [f]) post h2.idx
      (by simpa [List.append_assoc] using hsplit)
      (by rw [h2.len_eq]; omega) (by rw [h2.idx_eq, h2.len_eq]) h2.get_eq
    refine ⟨hrec.1, monoExt_trans h1.mono (monoExt_trans h2.mono hrec.2.1),
      hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
    rw [hrec.2.2.2.2.2, h2.len_eq, h1.len_eq, List.length_cons]
    omega

/-- Pack a sequent `⟨[], fs⟩` into `⟨[], [.orList fs]⟩` inside depth-`2` `AC⁰`-Frege. -/
def packOrFinish {m : Nat} {cnf : CNF m} {maxSz B : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (i : Nat) (fs : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨[], fs⟩)
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1)
    (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (b.steps.length + 1 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } := by
  let O := AC02Formula.orList fs
  have hnO : O.hasNoXor = true := (allNoXor_eq_all fs).trans hnx
  have hdO : O.depth ≤ 2 := by
    change 1 + AC02Formula.depth.maxDepth fs ≤ 2
    have hm := maxDepth_le_of_all fs 1 hd
    omega
  have hsO : O.size = 1 + AC02Formula.size.sumSize fs := rfl
  have h1 := pushStruct b i [] fs [] (fs ++ [O]) hi (fun _ h => by cases h)
    (fun x hx => List.mem_append_left [O] hx) rfl
    (by
      rw [List.all_append, hnx]
      simp only [List.all_cons, List.all_nil, Bool.and_true, hnO])
    (seqDepth_le_of_all [] (fs ++ [O]) 2 (fun _ h => by cases h) (fun φ hφ => by
      rcases List.mem_append.mp hφ with h1' | h1'
      · exact Nat.le_trans (hd φ h1') (Nat.le_succ 1)
      · rcases List.mem_singleton.mp h1' with rfl; exact hdO))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [sumSize_append_eq]
        dsimp only [AC02Formula.size.sumSize]; omega)
  have hrec := packOrAux h1.builder fs hnx hd hsz [] fs h1.idx rfl
    (by rw [h1.len_eq]; omega) (by rw [h1.idx_eq, h1.len_eq]) h1.get_eq
  have hne : hrec.1.1.steps ≠ [] := List.ne_nil_of_length_pos hrec.2.2.1
  have hlast : ac0FregeGet (ac0FregeRun [] hrec.1.1.steps) (hrec.1.1.steps.length - 1) =
      some ⟨[], [.orList fs]⟩ := by
    rw [← hrec.2.2.2.1]
    exact hrec.2.2.2.2.1
  refine ⟨hrec.1.1.toDerivation hne hlast, ?_⟩
  have hsym := hrec.1.1.toDerivation_symbolSize_le hne hlast
  have hlen : hrec.1.1.steps.length = b.steps.length + 1 + 2 * fs.length := by
    rw [hrec.2.2.2.2.2, h1.len_eq]
  rw [hlen] at hsym
  exact Nat.le_trans hsym hB

end PNP.AC0FregeTseitinCore
