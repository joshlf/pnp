/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWBoundaryExpansion
import PNP.ProofComplexityGenerators
import PNP.AC0FregePHPLowerBound

/-!
# Constant-Depth `AC⁰`-Frege Substitution Engine and `PHP`-Gadget Generator Lower Bound

Constructs a generic constant-depth formula-substitution compiler for pure `AC⁰`-Frege sequent
refutations (`ac0Frege_formula_subst`) and instantiates it on the explicit stretching pigeonhole
circuit generator `phpGenCircuit` / `phpPCGen` from `PNP.ABSRWBoundaryExpansion`. By reducing any
depth-`d` `AC⁰`-Frege refutation of `tauCNF (phpGenCircuit n) (phpTargetWord n)` to a
depth-`max (d + 1) 2` `AC⁰`-Frege refutation of `phpCNF n` with at most `O(n^2)` symbol-size
overhead, this module lifts `ac0_frege_php_exponential_lower_bound` to an unconditional exponential
constant-depth `AC⁰`-Frege lower bound on `tauCNF (phpGenCircuit n) (phpTargetWord n)` and proves
`∀ d, ¬ PolyBoundedOn (ac0PKFregeSystem d) phpPCGen ∧ ¬ PolyBoundedSystem (ac0PKFregeSystem d)`.

Prior-art acknowledgement: formalizes the constant-depth substitution lift of the
Ajtai / Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods `AC⁰`-Frege pigeonhole lower bound to
circuit `τ`-formulas in the style of Alekhnovich–Ben-Sasson–Razborov–Wigderson (*FOCS 2000* /
*SICOMP 2002*) and Krajíček (*Forcing with Random Variables and Proof Complexity 2011*); builds on
`PNP.ABSRWBoundaryExpansion`, `PNP.ProofComplexityGenerators`, `PNP.ParisWilkieAC0FregeCore`, and
`PNP.AC0FregePHPLowerBound`.

## Main Components

1. **Section 1 — Generic `AC⁰`-Frege Formula Substitution (`ac0Frege_formula_subst`):**
   - `substAC02`, `substAC0Seq`, `shiftAC0Step`, and `substAC0Step`: depth- and size-tracked
     substitution and premise-shifting combinators on `AC0FregeStep` traces.
   - `ac0Frege_formula_subst`: lifts any depth-`d` `AC⁰`-Frege refutation of `cnf` to a
     depth-`max (d + 1) D₀` refutation of `cnf'` whenever each substituted hypothesis clause has a
     bounded depth-`D₀` derivation from `cnf'`.

2. **Section 2 — `PHP`-Gadget Substitution & Exponential `AC⁰`-Frege Lower Bound:**
   - `phpOrPrefList`, `phpOrPref`, and `phpSubst`: explicit depth-`≤ 1`, size-`≤ n + 5` XOR-free
     substitution mapping every variable of `tauCNF (phpGenCircuit n) (phpTargetWord n)` to
     disjunctions and negations over `phpCNF n`, with verified depth-`2` `O(n^2)` derivations of
     every substituted gate and output clause (`phpSubst_tauCNF_hyp`).
   - `php_gadget_generator_ac0_frege_exp_lower_bound` and `phpPCGen_not_polyBoundedOn_ac0Frege`:
     unconditional exponential `AC⁰`-Frege lower bound on `phpGenCircuit` and defeat of
     `ac0PKFregeSystem d` by `phpPCGen`.
-/

namespace PNP.ABSRWGenerator

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem)
open PNP.ProofComplexityGenerators
open PNP.OracleCircuit (lookup)

/-- Any clause in `gatesCNF` belongs to `gateClauses` of some gate in the list. -/
theorem gatesCNF_mem_split {N : Nat} (inIdx gateIdx : Nat → Nat)
    (gs : List OracleCircuit.Gate) (j : Nat) {c : Clause N}
    (hc : c ∈ gatesCNF N inIdx gateIdx j gs) :
    ∃ (k : Nat) (hk : k < gs.length), c ∈ gateClauses N inIdx gateIdx (j + k) gs[k] := by
  induction gs generalizing j with
  | nil => cases hc
  | cons g gs ih =>
      rw [gatesCNF] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact ⟨0, Nat.succ_pos _, by simpa using h1⟩
      · obtain ⟨k, hk, hck⟩ := ih (j + 1) h2
        refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        have harith : j + (k + 1) = j + 1 + k := by omega
        rw [harith]; exact hck

/-- Any clause in `outClauses` belongs to one of the two equality terms for some output position. -/
theorem outClauses_mem_split {N : Nat} (G : MultiOutputCircuit) (St : Student) (i : Nat)
    (os : List Nat) (j : Nat) {c : Clause N} (hc : c ∈ outClauses N G St i j os) :
    ∃ (t : Nat) (ht : t < os.length),
      c ∈ termsToClauses [refTerm N (genIdx G St i) G.gates.length os[t] false,
            wireTerm N G St i (St.move i (j + t)) true] ∨
      c ∈ termsToClauses [refTerm N (genIdx G St i) G.gates.length os[t] true,
            wireTerm N G St i (St.move i (j + t)) false] := by
  induction os generalizing j with
  | nil => cases hc
  | cons o os ih =>
      rw [outClauses] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact ⟨0, Nat.succ_pos _, Or.inl (by simpa using h1)⟩
      · rcases List.mem_append.mp h2 with h21 | h22
        · exact ⟨0, Nat.succ_pos _, Or.inr (by simpa using h21)⟩
        · obtain ⟨t, ht, hct⟩ := ih (j + 1) h22
          refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
          have harith : j + (t + 1) = j + 1 + t := by omega
          rw [harith]; exact hct


/-! ## Section 1: Generic Constant-Depth Formula Substitution for Pure `AC⁰`-Frege Sequent Calculus -/

/-- Substitute an `AC02Formula M` for each variable `v : Fin N` in an `AC02Formula N`. -/
def substAC02 {N M : Nat} (σ : Fin N → AC02Formula M) : AC02Formula N → AC02Formula M
  | .var v => σ v
  | .const b => .const b
  | .neg φ => .neg (substAC02 σ φ)
  | .andList fs => .andList (substList σ fs)
  | .orList fs => .orList (substList σ fs)
  | .xorList fs => .xorList (substList σ fs)
where
  -- Elementwise formula substitution over a list.
  substList {N M : Nat} (σ : Fin N → AC02Formula M) :
      List (AC02Formula N) → List (AC02Formula M)
    | [] => []
    | f :: fs => substAC02 σ f :: substList σ fs

private theorem substList_eq_map {N M : Nat} (σ : Fin N → AC02Formula M) :
    ∀ fs : List (AC02Formula N), substAC02.substList σ fs = fs.map (substAC02 σ)
  | [] => rfl
  | f :: fs => by simp only [substAC02.substList, List.map_cons, substList_eq_map σ fs]

private theorem substAC02_andList {N M : Nat} (σ : Fin N → AC02Formula M)
    (fs : List (AC02Formula N)) :
    substAC02 σ (.andList fs) = .andList (fs.map (substAC02 σ)) := by
  simp only [substAC02, substList_eq_map]

private theorem substAC02_orList {N M : Nat} (σ : Fin N → AC02Formula M)
    (fs : List (AC02Formula N)) :
    substAC02 σ (.orList fs) = .orList (fs.map (substAC02 σ)) := by
  simp only [substAC02, substList_eq_map]

private theorem allNoXor_eq_all_local {M : Nat} :
    ∀ fs : List (AC02Formula M), AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, allNoXor_eq_all_local fs]

mutual
  private theorem substAC02_hasNoXor {N M : Nat} (σ : Fin N → AC02Formula M)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ φ : AC02Formula N, φ.hasNoXor = true → (substAC02 σ φ).hasNoXor = true
    | .var v, _ => hσ v
    | .const _, _ => rfl
    | .neg φ, h => substAC02_hasNoXor σ hσ φ h
    | .andList fs, h => by
        dsimp only [AC02Formula.hasNoXor] at h
        rw [substAC02_andList]; dsimp only [AC02Formula.hasNoXor]
        exact substAC02_allNoXor σ hσ fs h
    | .orList fs, h => by
        dsimp only [AC02Formula.hasNoXor] at h
        rw [substAC02_orList]; dsimp only [AC02Formula.hasNoXor]
        exact substAC02_allNoXor σ hσ fs h
    | .xorList _, h => by cases h

  private theorem substAC02_allNoXor {N M : Nat} (σ : Fin N → AC02Formula M)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.hasNoXor.allNoXor fs = true →
        AC02Formula.hasNoXor.allNoXor (fs.map (substAC02 σ)) = true
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at h
        rw [Bool.and_eq_true] at h
        simp only [List.map_cons, AC02Formula.hasNoXor.allNoXor,
          substAC02_hasNoXor σ hσ f h.1, substAC02_allNoXor σ hσ fs h.2, Bool.and_self]
end

private theorem substAC02_list_hasNoXor {N M : Nat} (σ : Fin N → AC02Formula M)
    (hσ : ∀ v, (σ v).hasNoXor = true) (fs : List (AC02Formula N))
    (h : fs.all AC02Formula.hasNoXor = true) :
    (fs.map (substAC02 σ)).all AC02Formula.hasNoXor = true := by
  rw [← allNoXor_eq_all_local] at h ⊢
  exact substAC02_allNoXor σ hσ fs h

mutual
  private theorem substAC02_depth_le {N M : Nat} (σ : Fin N → AC02Formula M)
      (hσ : ∀ v, (σ v).depth ≤ 1) :
      ∀ φ : AC02Formula N, (substAC02 σ φ).depth ≤ φ.depth + 1
    | .var v => Nat.le_trans (hσ v) (Nat.le_refl 1)
    | .const _ => Nat.zero_le 1
    | .neg φ => substAC02_depth_le σ hσ φ
    | .andList fs => by
        rw [substAC02_andList]
        dsimp only [AC02Formula.depth]
        have h := substAC02_maxDepth_le σ hσ fs
        omega
    | .orList fs => by
        rw [substAC02_orList]
        dsimp only [AC02Formula.depth]
        have h := substAC02_maxDepth_le σ hσ fs
        omega
    | .xorList fs => by
        simp only [substAC02, substList_eq_map, AC02Formula.depth]
        have h := substAC02_maxDepth_le σ hσ fs
        omega

  private theorem substAC02_maxDepth_le {N M : Nat} (σ : Fin N → AC02Formula M)
      (hσ : ∀ v, (σ v).depth ≤ 1) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.depth.maxDepth (fs.map (substAC02 σ)) ≤ AC02Formula.depth.maxDepth fs + 1
    | [] => Nat.zero_le 1
    | f :: fs => by
        simp only [List.map_cons, AC02Formula.depth.maxDepth]
        have h1 := substAC02_depth_le σ hσ f
        have h2 := substAC02_maxDepth_le σ hσ fs
        omega
end

mutual
  private theorem substAC02_size_le {N M B : Nat} (σ : Fin N → AC02Formula M)
      (hB : 1 ≤ B) (hσ : ∀ v, (σ v).size ≤ B) :
      ∀ φ : AC02Formula N, (substAC02 σ φ).size ≤ B * φ.size
    | .var v => by
        dsimp only [substAC02, AC02Formula.size]
        rw [Nat.mul_one]
        exact hσ v
    | .const _ => by
        dsimp only [substAC02, AC02Formula.size]
        rw [Nat.mul_one]
        exact hB
    | .neg φ => by
        dsimp only [substAC02, AC02Formula.size]
        have h := substAC02_size_le σ hB hσ φ
        rw [Nat.mul_add, Nat.mul_one]
        omega
    | .andList fs => by
        rw [substAC02_andList]
        dsimp only [AC02Formula.size]
        have h := substAC02_sumSize_le σ hB hσ fs
        rw [Nat.mul_add, Nat.mul_one]
        omega
    | .orList fs => by
        rw [substAC02_orList]
        dsimp only [AC02Formula.size]
        have h := substAC02_sumSize_le σ hB hσ fs
        rw [Nat.mul_add, Nat.mul_one]
        omega
    | .xorList fs => by
        simp only [substAC02, substList_eq_map, AC02Formula.size]
        have h := substAC02_sumSize_le σ hB hσ fs
        rw [Nat.mul_add, Nat.mul_one]
        omega

  private theorem substAC02_sumSize_le {N M B : Nat} (σ : Fin N → AC02Formula M)
      (hB : 1 ≤ B) (hσ : ∀ v, (σ v).size ≤ B) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.size.sumSize (fs.map (substAC02 σ)) ≤ B * AC02Formula.size.sumSize fs
    | [] => by simp [AC02Formula.size.sumSize]
    | f :: fs => by
        simp only [List.map_cons, AC02Formula.size.sumSize]
        have h1 := substAC02_size_le σ hB hσ f
        have h2 := substAC02_sumSize_le σ hB hσ fs
        rw [Nat.mul_add]
        omega
end

/-- Apply formula substitution `σ` pointwise to both sides of an `AC0Sequent`. -/
def substAC0Seq {N M : Nat} (σ : Fin N → AC02Formula M) (S : AC0Sequent N) : AC0Sequent M :=
  ⟨S.lhs.map (substAC02 σ), S.rhs.map (substAC02 σ)⟩

private theorem substAC0Seq_depth_le {N M : Nat} (σ : Fin N → AC02Formula M)
    (hσ : ∀ v, (σ v).depth ≤ 1) (S : AC0Sequent N) :
    (substAC0Seq σ S).depth ≤ S.depth + 1 := by
  dsimp only [substAC0Seq, AC0Sequent.depth]
  have h1 := substAC02_maxDepth_le σ hσ S.lhs
  have h2 := substAC02_maxDepth_le σ hσ S.rhs
  omega

private theorem substAC0Seq_size_le {N M B : Nat} (σ : Fin N → AC02Formula M)
    (hB : 1 ≤ B) (hσ : ∀ v, (σ v).size ≤ B) (S : AC0Sequent N) :
    (substAC0Seq σ S).size ≤ B * S.size := by
  dsimp only [substAC0Seq, AC0Sequent.size]
  have h1 := substAC02_sumSize_le σ hB hσ S.lhs
  have h2 := substAC02_sumSize_le σ hB hσ S.rhs
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

private theorem listSubsetBool_ac0_map {N M : Nat} (f : AC02Formula N → AC02Formula M)
    (xs ys : List (AC02Formula N))
    (h : @listSubsetBool (AC02Formula N) instDecEqAC02FormulaCF xs ys = true) :
    @listSubsetBool (AC02Formula M) instDecEqAC02FormulaCF (xs.map f) (ys.map f) = true := by
  rw [listSubsetBool_ac0_eq_true_iff] at h ⊢
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨a, h a ha, rfl⟩

/-- Shift every premise index in an `AC0FregeStep M` upward by `off`. -/
def shiftAC0Step {M : Nat} (off : Nat) : AC0FregeStep M → AC0FregeStep M
  | .ax φ => .ax φ
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (off + i) Γ' Δ'
  | .cut i j φ Γ Δ => .cut (off + i) (off + j) φ Γ Δ
  | .negL i φ Γ Δ => .negL (off + i) φ Γ Δ
  | .negR i φ Γ Δ => .negR (off + i) φ Γ Δ
  | .andL i k fs Γ Δ => .andL (off + i) k fs Γ Δ
  | .andR idxs fs Γ Δ => .andR (idxs.map (off + ·)) fs Γ Δ
  | .orL idxs fs Γ Δ => .orL (idxs.map (off + ·)) fs Γ Δ
  | .orR i k fs Γ Δ => .orR (off + i) k fs Γ Δ

private theorem shiftAC0Step_sequent {M : Nat} (off : Nat) (s : AC0FregeStep M) :
    (shiftAC0Step off s).sequent = s.sequent := by
  cases s <;> rfl

private theorem List.getElem?_append_shift {α : Type} (base prev : List α) (i : Nat) :
    getElem? (base ++ prev) (base.length + i) = prev[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem zip_map_left_all {α β γ : Type} (f : α → γ) (p : γ × β → Bool) :
    ∀ (xs : List α) (ys : List β),
      ((xs.map f).zip ys).all p = (xs.zip ys).all (fun q => p (f q.1, q.2))
  | [], _ => rfl
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, zip_map_left_all f p xs ys]

private theorem shiftAC0Step_isValid {M : Nat} (cnf : CNF M) (base prev : List (AC0Sequent M))
    (s : AC0FregeStep M) (hv : s.isValid cnf prev = true) :
    (shiftAC0Step base.length s).isValid cnf (base ++ prev) = true := by
  cases s with
  | ax φ | hyp c | constFalseL | constTrueR => exact hv
  | struct i Γ' Δ' =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.getElem?_append_shift base prev i]
      exact hv
  | cut i j φ Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.getElem?_append_shift base prev i, List.getElem?_append_shift base prev j]
      exact hv
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.getElem?_append_shift base prev i]
      exact hv
  | andL i k fs Γ Δ | orR i k fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.getElem?_append_shift base prev i]
      exact hv
  | andR idxs fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.length_map, zip_map_left_all]
      have hfn : ∀ q : Nat × AC02Formula M,
          decide (getElem? (base ++ prev) (base.length + q.1) = some ⟨Γ, q.2 :: Δ⟩) =
          decide (prev[q.1]? = some ⟨Γ, q.2 :: Δ⟩) := fun q => by rw [List.getElem?_append_shift]
      simp only [hfn]; exact hv
  | orL idxs fs Γ Δ =>
      dsimp only [shiftAC0Step, AC0FregeStep.isValid] at hv ⊢
      rw [List.length_map, zip_map_left_all]
      have hfn : ∀ q : Nat × AC02Formula M,
          decide (getElem? (base ++ prev) (base.length + q.1) = some ⟨q.2 :: Γ, Δ⟩) =
          decide (prev[q.1]? = some ⟨q.2 :: Γ, Δ⟩) := fun q => by rw [List.getElem?_append_shift]
      simp only [hfn]; exact hv

private theorem ac0FregeRun_shift {M : Nat} (base : List (AC0Sequent M)) :
    ∀ (prev : List (AC0Sequent M)) (ss : List (AC0FregeStep M)),
      ac0FregeRun (base ++ prev) (ss.map (shiftAC0Step base.length)) =
        base ++ ac0FregeRun prev ss
  | prev, [] => rfl
  | prev, s :: ss => by
      simp only [List.map_cons, ac0FregeRun, shiftAC0Step_sequent, List.append_assoc]
      exact ac0FregeRun_shift base (prev ++ [s.sequent]) ss

private theorem ac0FregeStepsValid_shift {M : Nat} (cnf : CNF M) (base : List (AC0Sequent M)) :
    ∀ (prev : List (AC0Sequent M)) (ss : List (AC0FregeStep M)),
      ac0FregeStepsValid cnf prev ss = true →
      ac0FregeStepsValid cnf (base ++ prev) (ss.map (shiftAC0Step base.length)) = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true, shiftAC0Step_sequent,
        List.append_assoc]
      exact ⟨shiftAC0Step_isValid cnf base prev s hv.1,
        ac0FregeStepsValid_shift cnf base (prev ++ [s.sequent]) ss hv.2⟩

/-- Apply substitution `σ` and premise remapping `idxMap` to a non-hypothesis `AC0FregeStep N`. -/
def substAC0Step {N M : Nat} (σ : Fin N → AC02Formula M) (idxMap : List Nat) :
    AC0FregeStep N → AC0FregeStep M
  | .ax φ => .ax (substAC02 σ φ)
  | .hyp _ => .constTrueR
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (idxMap.getD i 0) (Γ'.map (substAC02 σ)) (Δ'.map (substAC02 σ))
  | .cut i j φ Γ Δ =>
      .cut (idxMap.getD i 0) (idxMap.getD j 0) (substAC02 σ φ)
        (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negL i φ Γ Δ =>
      .negL (idxMap.getD i 0) (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negR i φ Γ Δ =>
      .negR (idxMap.getD i 0) (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andL i k fs Γ Δ =>
      .andL (idxMap.getD i 0) k (fs.map (substAC02 σ))
        (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andR idxs fs Γ Δ =>
      .andR (idxs.map fun i => idxMap.getD i 0) (fs.map (substAC02 σ))
        (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orL idxs fs Γ Δ =>
      .orL (idxs.map fun i => idxMap.getD i 0) (fs.map (substAC02 σ))
        (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orR i k fs Γ Δ =>
      .orR (idxMap.getD i 0) k (fs.map (substAC02 σ))
        (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))

private theorem substAC0Step_sequent {N M : Nat} (σ : Fin N → AC02Formula M)
    (idxMap : List Nat) (s : AC0FregeStep N) (hne : ∀ c, s ≠ .hyp c) :
    (substAC0Step σ idxMap s).sequent = substAC0Seq σ s.sequent := by
  cases s with
  | hyp c => exact absurd rfl (hne c)
  | ax φ => rfl
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' | cut i j φ Γ Δ => rfl
  | negL i φ Γ Δ | negR i φ Γ Δ => rfl
  | andL i k fs Γ Δ | andR idxs fs Γ Δ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Seq, List.map_cons, substAC02_andList]
  | orL idxs fs Γ Δ | orR i k fs Γ Δ =>
      simp only [substAC0Step, AC0FregeStep.sequent, substAC0Seq, List.map_cons, substAC02_orList]

private theorem getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (k : Nat)
    (hk : k < l.length) (d₁ : α) (d₂ : β) :
    (l.map f).getD k d₂ = f (l.getD k d₁) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Option.getD_some]

private theorem substAC0Step_isValid {N M : Nat} (σ : Fin N → AC02Formula M)
    (hσ : ∀ v, (σ v).hasNoXor = true) (cnf : CNF N) (cnf' : CNF M)
    (origPrev : List (AC0Sequent N)) (outPrev : List (AC0Sequent M)) (idxMap : List Nat)
    (hmap : ∀ i S, origPrev[i]? = some S → outPrev[idxMap.getD i 0]? = some (substAC0Seq σ S))
    (s : AC0FregeStep N) (hne : ∀ c, s ≠ .hyp c) (hv : s.isValid cnf origPrev = true) :
    (substAC0Step σ idxMap s).isValid cnf' outPrev = true := by
  cases s with
  | hyp c => exact absurd rfl (hne c)
  | ax φ => exact substAC02_hasNoXor σ hσ φ hv
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hget : origPrev[i]? with
      | none => rw [hget] at hv; cases hv
      | some S =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          dsimp only [substAC0Step, AC0FregeStep.isValid]
          rw [hmap i S hget]
          simp only [Bool.and_eq_true, substAC0Seq]
          exact ⟨⟨⟨listSubsetBool_ac0_map (substAC02 σ) S.lhs Γ' hv.1.1.1,
            listSubsetBool_ac0_map (substAC02 σ) S.rhs Δ' hv.1.1.2⟩,
            substAC02_list_hasNoXor σ hσ Γ' hv.1.2⟩,
            substAC02_list_hasNoXor σ hσ Δ' hv.2⟩
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      have hi := hmap i ⟨Γ, φ :: Δ⟩ hv.1
      have hj := hmap j ⟨φ :: Γ, Δ⟩ hv.2
      simp only [substAC0Seq, List.map_cons] at hi hj
      simp only [hi, hj, decide_true, Bool.and_self]
  | negL i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      have hi := hmap i ⟨Γ, φ :: Δ⟩ (of_decide_eq_true hv)
      simp only [substAC0Seq, List.map_cons] at hi
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      rw [hi]; exact decide_eq_true rfl
  | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      have hi := hmap i ⟨φ :: Γ, Δ⟩ (of_decide_eq_true hv)
      simp only [substAC0Seq, List.map_cons] at hi
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      rw [hi]; exact decide_eq_true rfl
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi := hmap i ⟨fs.getD k (.const false) :: Γ, Δ⟩ hv.2
      simp only [substAC0Seq, List.map_cons] at hi
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      rw [List.length_map, getD_map_of_lt (substAC02 σ) fs k hv.1.1 (.const false) (.const false),
        hi]
      simp only [hv.1.1, decide_true, substAC02_list_hasNoXor σ hσ fs hv.1.2, Bool.and_self]
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi := hmap i ⟨Γ, fs.getD k (.const false) :: Δ⟩ hv.2
      simp only [substAC0Seq, List.map_cons] at hi
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      rw [List.length_map, getD_map_of_lt (substAC02 σ) fs k hv.1.1 (.const false) (.const false),
        hi]
      simp only [hv.1.1, decide_true, substAC02_list_hasNoXor σ hσ fs hv.1.2, Bool.and_self]
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map]
      refine ⟨⟨⟨hv.1.1.1, substAC02_list_hasNoXor σ hσ Γ hv.1.1.2⟩,
        substAC02_list_hasNoXor σ hσ Δ hv.1.2⟩, ?_⟩
      rw [List.all_eq_true]
      intro q hq
      have hz := List.all_eq_true.mp hv.2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx_i : idx < idxs.length := by simp at hidx; omega
      have hidx_f : idx < fs.length := by simp at hidx; omega
      have hmem : (idxs[idx]'hidx_i, fs[idx]'hidx_f) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_i, hidx_f], by simp⟩
      have hprev := of_decide_eq_true (hz _ hmem)
      have hm := hmap (idxs[idx]'hidx_i) ⟨Γ, (fs[idx]'hidx_f) :: Δ⟩ hprev
      simp only [substAC0Seq, List.map_cons] at hm
      simp only [List.getElem_zip, List.getElem_map, hm, decide_true]
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [substAC0Step, AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map]
      refine ⟨⟨⟨hv.1.1.1, substAC02_list_hasNoXor σ hσ Γ hv.1.1.2⟩,
        substAC02_list_hasNoXor σ hσ Δ hv.1.2⟩, ?_⟩
      rw [List.all_eq_true]
      intro q hq
      have hz := List.all_eq_true.mp hv.2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      have hidx_i : idx < idxs.length := by simp at hidx; omega
      have hidx_f : idx < fs.length := by simp at hidx; omega
      have hmem : (idxs[idx]'hidx_i, fs[idx]'hidx_f) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_i, hidx_f], by simp⟩
      have hprev := of_decide_eq_true (hz _ hmem)
      have hm := hmap (idxs[idx]'hidx_i) ⟨(fs[idx]'hidx_f) :: Γ, Δ⟩ hprev
      simp only [substAC0Seq, List.map_cons] at hm
      simp only [List.getElem_zip, List.getElem_map, hm, decide_true]

private theorem foldl_sum_append_local {M : Nat} (l₁ l₂ : List (AC0Sequent M)) (acc : Nat) :
    (l₁ ++ l₂).foldl (fun a S => a + S.size) acc =
      l₂.foldl (fun a S => a + S.size) (l₁.foldl (fun a S => a + S.size) acc) :=
  List.foldl_append

private theorem foldl_sum_shift_local {M : Nat} :
    ∀ (l : List (AC0Sequent M)) (acc : Nat),
      l.foldl (fun a S => a + S.size) acc = acc + l.foldl (fun a S => a + S.size) 0
  | [], acc => by simp
  | S :: ss, acc => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_sum_shift_local ss (acc + S.size), foldl_sum_shift_local ss S.size]
      omega

private theorem foldl_max_le_iff_local {M : Nat} :
    ∀ (l : List (AC0Sequent M)) (acc d : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ d ↔ acc ≤ d ∧ ∀ S ∈ l, S.depth ≤ d
  | [], acc, d => by simp
  | S :: ss, acc, d => by
      rw [List.foldl_cons, foldl_max_le_iff_local ss (max acc S.depth) d]
      constructor
      · rintro ⟨hm, hall⟩
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | htail
        · exact Nat.le_trans (Nat.le_max_right _ _) hm
        · exact hall T htail
      · rintro ⟨hacc, hall⟩
        exact ⟨Nat.max_le.mpr ⟨hacc, hall S List.mem_cons_self⟩,
          fun T hT => hall T (List.mem_cons_of_mem S hT)⟩

private theorem ac0FregeRun_eq_append {M : Nat} :
    ∀ (prev : List (AC0Sequent M)) (ss : List (AC0FregeStep M)),
      ac0FregeRun prev ss = prev ++ ss.map AC0FregeStep.sequent
  | prev, [] => by simp [ac0FregeRun]
  | prev, s :: ss => by
      rw [ac0FregeRun, ac0FregeRun_eq_append (prev ++ [s.sequent]) ss, List.map_cons,
        List.append_assoc, List.singleton_append]

private theorem ac0Frege_subst_loop {N M d D₀ BSz B : Nat}
    {cnf : CNF N} {cnf' : CNF M}
    (σ : Fin N → AC02Formula M)
    (hσ_nox : ∀ v, (σ v).hasNoXor = true)
    (hσ_dep : ∀ v, (σ v).depth ≤ 1)
    (hσ_sz : ∀ v, (σ v).size ≤ BSz)
    (hBSz : 1 ≤ BSz)
    (hHyp : ∀ c ∈ cnf,
      ∃ δ : AC0FregeDerivation cnf' D₀ ⟨[], [substAC02 σ (clauseToAC02 c)]⟩,
        δ.symbolSize ≤ B) :
    ∀ (ss : List (AC0FregeStep N))
      (origPrev : List (AC0Sequent N))
      (outSteps : List (AC0FregeStep M))
      (idxMap : List Nat),
      ac0FregeStepsValid cnf origPrev ss = true →
      (∀ s ∈ ss, s.sequent.depth ≤ d) →
      ac0FregeStepsValid cnf' [] outSteps = true →
      (∀ S ∈ ac0FregeRun [] outSteps, S.depth ≤ max (d + 1) D₀) →
      idxMap.length = origPrev.length →
      (∀ i S, origPrev[i]? = some S →
        getElem? (ac0FregeRun [] outSteps) (idxMap.getD i 0) = some (substAC0Seq σ S)) →
      ∃ (outEnd : List (AC0FregeStep M)) (_ : List Nat),
        ac0FregeStepsValid cnf' [] outEnd = true ∧
        (∀ S ∈ ac0FregeRun [] outEnd, S.depth ≤ max (d + 1) D₀) ∧
        (ss ≠ [] → outEnd ≠ [] ∧
          getElem? (ac0FregeRun [] outEnd) (outEnd.length - 1) =
            some (substAC0Seq σ ((ss.map AC0FregeStep.sequent).getD (ss.length - 1) ⟨[], []⟩))) ∧
        (ac0FregeRun [] outEnd).foldl (fun a S => a + S.size) 0 ≤
          (ac0FregeRun [] outSteps).foldl (fun a S => a + S.size) 0 +
          max BSz B * (ss.map AC0FregeStep.sequent).foldl (fun a S => a + S.size) 0
  | [], origPrev, outSteps, idxMap, _, _, hvalOut, hdepOut, _, _ =>
      ⟨outSteps, idxMap, hvalOut, hdepOut, fun h => absurd rfl h, by simp⟩
  | s :: ss, origPrev, outSteps, idxMap, hval, hdep, hvalOut, hdepOut, hlenMap, hmap => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hval
      have hs_dep : s.sequent.depth ≤ d := hdep s List.mem_cons_self
      have hss_dep : ∀ t ∈ ss, t.sequent.depth ≤ d :=
        fun t ht => hdep t (List.mem_cons_of_mem s ht)
      have hstep : ∃ (out1 : List (AC0FregeStep M)) (idx1 : List Nat),
          ac0FregeStepsValid cnf' [] out1 = true ∧
          (∀ S ∈ ac0FregeRun [] out1, S.depth ≤ max (d + 1) D₀) ∧
          idx1.length = (origPrev ++ [s.sequent]).length ∧
          (∀ i S, getElem? (origPrev ++ [s.sequent]) i = some S →
            getElem? (ac0FregeRun [] out1) (idx1.getD i 0) = some (substAC0Seq σ S)) ∧
          out1 ≠ [] ∧
          getElem? (ac0FregeRun [] out1) (out1.length - 1) = some (substAC0Seq σ s.sequent) ∧
          (ac0FregeRun [] out1).foldl (fun a S => a + S.size) 0 ≤
            (ac0FregeRun [] outSteps).foldl (fun a S => a + S.size) 0 +
            max BSz B * s.sequent.size := by
        by_cases hhyp : ∃ c, s = .hyp c
        · rcases hhyp with ⟨c, rfl⟩
          have hc : c ∈ cnf := of_decide_eq_true hval.1
          obtain ⟨δ, hδ_bound⟩ := hHyp c hc
          let shifted := δ.steps.map (shiftAC0Step outSteps.length)
          let out1 := outSteps ++ shifted
          let newIdx := outSteps.length + δ.steps.length - 1
          let idx1 := idxMap ++ [newIdx]
          have hrunOut_len : (ac0FregeRun [] outSteps).length = outSteps.length := by
            rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
          have hrun1 : ac0FregeRun [] out1 =
              ac0FregeRun [] outSteps ++ ac0FregeRun [] δ.steps := by
            dsimp only [out1, shifted]
            rw [ac0FregeRun_append, ← hrunOut_len]
            have hsh := ac0FregeRun_shift (ac0FregeRun [] outSteps) [] δ.steps
            rwa [List.append_nil] at hsh
          have hval1 : ac0FregeStepsValid cnf' [] out1 = true := by
            dsimp only [out1, shifted]
            rw [ac0FregeStepsValid_append, hvalOut, Bool.true_and, ← hrunOut_len]
            have hsh := ac0FregeStepsValid_shift cnf' (ac0FregeRun [] outSteps) [] δ.steps δ.valid
            rwa [List.append_nil] at hsh
          have hδ_dep : ∀ S ∈ ac0FregeRun [] δ.steps, S.depth ≤ D₀ :=
            ((foldl_max_le_iff_local (ac0FregeRun [] δ.steps) 0 D₀).mp δ.depth_le).2
          have hdep1 : ∀ S ∈ ac0FregeRun [] out1, S.depth ≤ max (d + 1) D₀ := by
            intro S hS
            rw [hrun1] at hS
            rcases List.mem_append.mp hS with h1 | h2
            · exact hdepOut S h1
            · exact Nat.le_trans (hδ_dep S h2) (Nat.le_max_right _ _)
          have hδ_pos : 0 < δ.steps.length := List.length_pos_of_ne_nil δ.nonempty
          have hout1_len : out1.length = outSteps.length + δ.steps.length := by
            simp only [out1, shifted, List.length_append, List.length_map]
          have hout1_ne : out1 ≠ [] := fun h => by
            have := congrArg List.length h; rw [hout1_len, List.length_nil] at this; omega
          have hlast1 : getElem? (ac0FregeRun [] out1) newIdx =
              some (substAC0Seq σ (AC0FregeStep.hyp c).sequent) := by
            rw [hrun1, List.getElem?_append_right (by rw [hrunOut_len]; dsimp only [newIdx]; omega)]
            have hsub : newIdx - (ac0FregeRun [] outSteps).length = δ.steps.length - 1 := by
              rw [hrunOut_len]; dsimp only [newIdx]; omega
            rw [hsub]
            have hlt : δ.steps.length - 1 < (ac0FregeRun [] δ.steps).length := by
              rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
            have hlastδ := δ.last_eq
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlastδ
            rw [List.getElem?_eq_getElem hlt, hlastδ]
            rfl
          have hmap1 : ∀ i S, getElem? (origPrev ++ [(AC0FregeStep.hyp c).sequent]) i = some S →
              getElem? (ac0FregeRun [] out1) (idx1.getD i 0) = some (substAC0Seq σ S) := by
            intro i S hi
            by_cases hilt : i < origPrev.length
            · rw [List.getElem?_append_left hilt] at hi
              have hm_old := hmap i S hi
              have hi_map : i < idxMap.length := by omega
              have hgd : idx1.getD i 0 = idxMap.getD i 0 := by
                dsimp only [idx1]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_map,
                  ← List.getD_eq_getElem?_getD]
              rw [hgd, hrun1]
              obtain ⟨hlt_o, _⟩ := List.getElem?_eq_some_iff.mp hm_old
              rw [List.getElem?_append_left hlt_o]
              exact hm_old
            · have hieq : i = origPrev.length := by
                obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hi
                simp only [List.length_append, List.length_singleton] at h1
                omega
              subst hieq
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at hi
              obtain rfl := Option.some.inj hi
              have hgd : idx1.getD origPrev.length 0 = newIdx := by
                dsimp only [idx1]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  hlenMap, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hgd]
              exact hlast1
          have hsum1 : (ac0FregeRun [] out1).foldl (fun a S => a + S.size) 0 ≤
              (ac0FregeRun [] outSteps).foldl (fun a S => a + S.size) 0 +
              max BSz B * (AC0FregeStep.hyp c).sequent.size := by
            rw [hrun1, foldl_sum_append_local, foldl_sum_shift_local]
            have hδ_sz : (ac0FregeRun [] δ.steps).foldl (fun a S => a + S.size) 0 ≤ B := by
              have h := hδ_bound
              dsimp only [AC0FregeDerivation.symbolSize] at h
              omega
            have hseq_pos : 1 ≤ (AC0FregeStep.hyp c).sequent.size := by
              dsimp only [AC0Sequent.size]; omega
            have hmul : B ≤ max BSz B * (AC0FregeStep.hyp c).sequent.size :=
              Nat.le_trans (Nat.le_max_right BSz B)
                (Nat.le_mul_of_pos_right _ hseq_pos)
            omega
          refine ⟨out1, idx1, hval1, hdep1, by simp [idx1, hlenMap], hmap1, hout1_ne, ?_, hsum1⟩
          have heq_idx : out1.length - 1 = newIdx := by rw [hout1_len]
          rw [heq_idx]; exact hlast1
        · have hne : ∀ c, s ≠ .hyp c := fun c hc => hhyp ⟨c, hc⟩
          let st := substAC0Step σ idxMap s
          let out1 := outSteps ++ [st]
          let idx1 := idxMap ++ [outSteps.length]
          have hst_seq : st.sequent = substAC0Seq σ s.sequent :=
            substAC0Step_sequent σ idxMap s hne
          have hrunOut_len : (ac0FregeRun [] outSteps).length = outSteps.length := by
            rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
          have hrun1 : ac0FregeRun [] out1 =
              ac0FregeRun [] outSteps ++ [substAC0Seq σ s.sequent] := by
            dsimp only [out1]
            rw [ac0FregeRun_append, ac0FregeRun, ac0FregeRun, hst_seq]
          have hval1 : ac0FregeStepsValid cnf' [] out1 = true := by
            dsimp only [out1]
            rw [ac0FregeStepsValid_append, hvalOut, Bool.true_and]
            dsimp only [ac0FregeStepsValid]
            rw [substAC0Step_isValid σ hσ_nox cnf cnf' origPrev (ac0FregeRun [] outSteps) idxMap
              hmap s hne hval.1]; rfl
          have hdep1 : ∀ S ∈ ac0FregeRun [] out1, S.depth ≤ max (d + 1) D₀ := by
            intro S hS
            rw [hrun1] at hS
            rcases List.mem_append.mp hS with h1 | h2
            · exact hdepOut S h1
            · obtain rfl := List.mem_singleton.mp h2
              have hd := substAC0Seq_depth_le σ hσ_dep s.sequent
              exact Nat.le_trans (Nat.le_trans hd (Nat.succ_le_succ hs_dep))
                (Nat.le_max_left _ _)
          have hlast1 : getElem? (ac0FregeRun [] out1) outSteps.length =
              some (substAC0Seq σ s.sequent) := by
            rw [hrun1, List.getElem?_append_right (by rw [hrunOut_len]), hrunOut_len,
              Nat.sub_self, List.getElem?_cons_zero]
          have hmap1 : ∀ i S, getElem? (origPrev ++ [s.sequent]) i = some S →
              getElem? (ac0FregeRun [] out1) (idx1.getD i 0) = some (substAC0Seq σ S) := by
            intro i S hi
            by_cases hilt : i < origPrev.length
            · rw [List.getElem?_append_left hilt] at hi
              have hm_old := hmap i S hi
              have hi_map : i < idxMap.length := by omega
              have hgd : idx1.getD i 0 = idxMap.getD i 0 := by
                dsimp only [idx1]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_map,
                  ← List.getD_eq_getElem?_getD]
              rw [hgd, hrun1]
              obtain ⟨hlt_o, _⟩ := List.getElem?_eq_some_iff.mp hm_old
              rw [List.getElem?_append_left hlt_o]
              exact hm_old
            · have hieq : i = origPrev.length := by
                obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hi
                simp only [List.length_append, List.length_singleton] at h1
                omega
              subst hieq
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at hi
              obtain rfl := Option.some.inj hi
              have hgd : idx1.getD origPrev.length 0 = outSteps.length := by
                dsimp only [idx1]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                  hlenMap, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hgd]
              exact hlast1
          have hsum1 : (ac0FregeRun [] out1).foldl (fun a S => a + S.size) 0 ≤
              (ac0FregeRun [] outSteps).foldl (fun a S => a + S.size) 0 +
              max BSz B * s.sequent.size := by
            rw [hrun1, foldl_sum_append_local, List.foldl_cons, List.foldl_nil]
            have hsz := substAC0Seq_size_le σ hBSz hσ_sz s.sequent
            have hmul : BSz * s.sequent.size ≤ max BSz B * s.sequent.size :=
              Nat.mul_le_mul_right _ (Nat.le_max_left BSz B)
            omega
          refine ⟨out1, idx1, hval1, hdep1, by simp [idx1, hlenMap], hmap1,
            by simp [out1], ?_, hsum1⟩
          have heq_idx : out1.length - 1 = outSteps.length := by simp [out1]
          rw [heq_idx]; exact hlast1
      obtain ⟨out1, idx1, hval1, hdep1, hlen1, hmap1, hout1_ne, hlast1, hsum1⟩ := hstep
      cases ss with
      | nil =>
          refine ⟨out1, idx1, hval1, hdep1, fun _ => ⟨hout1_ne, ?_⟩, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
              Nat.add_sub_cancel, List.getD_cons_zero]
            exact hlast1
          · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
            exact hsum1
      | cons s2 ss2 =>
          obtain ⟨outEnd, idxEnd, hvalEnd, hdepEnd, hlastEnd, hsumEnd⟩ :=
            ac0Frege_subst_loop σ hσ_nox hσ_dep hσ_sz hBSz hHyp
              (s2 :: ss2) (origPrev ++ [s.sequent]) out1 idx1 hval.2 hss_dep hval1 hdep1
              hlen1 hmap1
          have ⟨houtEnd_ne, hlastE⟩ := hlastEnd (List.cons_ne_nil s2 ss2)
          refine ⟨outEnd, idxEnd, hvalEnd, hdepEnd, fun _ => ⟨houtEnd_ne, ?_⟩, ?_⟩
          · simp only [List.map_cons, List.length_cons, Nat.add_sub_cancel] at hlastE ⊢
            simpa only [List.getD_cons_succ] using hlastE
          · rw [List.map_cons, List.foldl_cons, Nat.zero_add,
              foldl_sum_shift_local _ s.sequent.size, Nat.mul_add]
            omega

/-- **Generic Constant-Depth Formula-Substitution Theorem for `AC⁰`-Frege (`ac0Frege_formula_subst`):**
given any depth-`≤ 1`, XOR-free substitution `σ : Fin N → AC02Formula M` of formula size `≤ BSz`
(`1 ≤ BSz`), if every clause `c ∈ cnf` has a depth-`D₀` `AC⁰`-Frege derivation of
`⇒ substAC02 σ (clauseToAC02 c)` from `cnf'` of symbol size `≤ B`, then every depth-`d`
`AC⁰`-Frege refutation `π` of `cnf` translates into a depth-`max (d + 1) D₀` `AC⁰`-Frege
refutation `π'` of `cnf'` with `π'.symbolSize ≤ max BSz B * π.symbolSize`. -/
theorem ac0Frege_formula_subst {N M d D₀ BSz B : Nat}
    {cnf : CNF N} {cnf' : CNF M}
    (σ : Fin N → AC02Formula M)
    (hσ_nox : ∀ v, (σ v).hasNoXor = true)
    (hσ_dep : ∀ v, (σ v).depth ≤ 1)
    (hσ_sz : ∀ v, (σ v).size ≤ BSz)
    (hBSz : 1 ≤ BSz)
    (hHyp : ∀ c ∈ cnf,
      ∃ δ : AC0FregeDerivation cnf' D₀ ⟨[], [substAC02 σ (clauseToAC02 c)]⟩,
        δ.symbolSize ≤ B)
    (π : AC0FregeRefutation cnf d) :
    ∃ π' : AC0FregeRefutation cnf' (max (d + 1) D₀),
      π'.symbolSize ≤ max BSz B * π.symbolSize := by
  have hrun_eq : ac0FregeRun [] π.steps = π.steps.map AC0FregeStep.sequent := by
    rw [ac0FregeRun_eq_append, List.nil_append]
  have hdep_all : ∀ s ∈ π.steps, s.sequent.depth ≤ d := by
    intro s hs
    have hmem : s.sequent ∈ ac0FregeRun [] π.steps := by
      rw [hrun_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    exact ((foldl_max_le_iff_local (ac0FregeRun [] π.steps) 0 d).mp π.depth_le).2 _ hmem
  obtain ⟨outEnd, _, hvalEnd, hdepEnd, hlastEnd, hsumEnd⟩ :=
    ac0Frege_subst_loop σ hσ_nox hσ_dep hσ_sz hBSz hHyp
      π.steps [] [] [] π.valid hdep_all rfl (fun _ h => by cases h) rfl
      (fun _ _ h => by cases h)
  obtain ⟨hout_ne, hlast_eq⟩ := hlastEnd π.nonempty
  have hlast_orig : (π.steps.map AC0FregeStep.sequent).getD (π.steps.length - 1) ⟨[], []⟩ =
      ⟨[], []⟩ := by
    rw [← hrun_eq]; exact π.last_eq
  rw [hlast_orig] at hlast_eq
  have hlast_final : (ac0FregeRun [] outEnd).getD (outEnd.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [List.getD_eq_getElem?_getD, hlast_eq]; rfl
  have hnox_end : (ac0FregeRun [] outEnd).all AC0Sequent.hasNoXor = true := by
    rw [List.all_eq_true]
    intro S hS
    have hinv : ∀ (ss : List (AC0FregeStep M)) (prev : List (AC0Sequent M)),
        ac0FregeStepsValid cnf' prev ss = true →
        (∀ T ∈ prev, T.hasNoXor = true) →
        ∀ T ∈ ac0FregeRun prev ss, T.hasNoXor = true := by
      intro ss
      induction ss with
      | nil => intro prev _ hp T hT; exact hp T hT
      | cons st sts ih =>
          intro prev hv hp T hT
          simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
          apply ih (prev ++ [st.sequent]) hv.2
          · intro U hU
            rcases List.mem_append.mp hU with h1 | h2
            · exact hp U h1
            · obtain rfl := List.mem_singleton.mp h2
              exact AC0FregeStep.hasNoXor_of_valid hv.1 hp
          · exact hT
    exact hinv outEnd [] hvalEnd (fun _ h => by cases h) S hS
  let π' : AC0FregeRefutation cnf' (max (d + 1) D₀) :=
    { steps := outEnd
      valid := hvalEnd
      nonempty := hout_ne
      last_eq := hlast_final
      depth_le := (foldl_max_le_iff_local (ac0FregeRun [] outEnd) 0 (max (d + 1) D₀)).mpr
        ⟨Nat.zero_le _, hdepEnd⟩
      no_xor := hnox_end }
  refine ⟨π', ?_⟩
  dsimp only [π', AC0FregeDerivation.symbolSize]
  rw [← hrun_eq] at hsumEnd
  simp only [ac0FregeRun, List.foldl_nil, Nat.zero_add] at hsumEnd
  have hmax_pos : 1 ≤ max BSz B := Nat.le_trans hBSz (Nat.le_max_left BSz B)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ## Section 2: `PHP`-Gadget Constant-Depth `AC⁰`-Frege Exponential Lower Bound -/

private theorem maxDepth_le_iff_local {M : Nat} :
    ∀ (fs : List (AC02Formula M)) (d : Nat),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [], _ => by simp [AC02Formula.depth.maxDepth]
  | f :: fs, d => by
      rw [AC02Formula.depth.maxDepth, Nat.max_le, maxDepth_le_iff_local fs d]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact h1
        · exact h2 x htail
      · intro h
        exact ⟨h f List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem f hx)⟩

private theorem ac0Push {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (s : AC0FregeStep M)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ 2) (hs : s.sequent.size ≤ maxSz) :
    ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (i : Nat),
      b'.steps = b.steps ++ [s] ∧ i = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] b'.steps) i = some s.sequent := by
  obtain ⟨⟨b', i⟩, h1, h2, h3⟩ := b.push s hv hd hs
  exact ⟨b', i, h1, h2, h3⟩

private theorem ac0SeqDepth_le_of_all {M d : Nat} {S : AC0Sequent M}
    (hL : ∀ f ∈ S.lhs, f.depth ≤ d) (hR : ∀ f ∈ S.rhs, f.depth ≤ d) : S.depth ≤ d :=
  Nat.max_le.mpr ⟨(maxDepth_le_iff_local S.lhs d).mpr hL, (maxDepth_le_iff_local S.rhs d).mpr hR⟩

private theorem ac0DeriveOr2OfSeq {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (idx : Nat) (A B : AC02Formula M)
    (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[], [A, B]⟩)
    (hAn : A.hasNoXor = true) (hBn : B.hasNoXor = true)
    (hAd : A.depth ≤ 1) (hBd : B.depth ≤ 1)
    (hsz : 2 * (1 + A.size + B.size) + 1 ≤ maxSz) :
    ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (i : Nat),
      b'.steps.length = b.steps.length + 4 ∧
      i = b'.steps.length - 1 ∧
      ac0FregeGet (ac0FregeRun [] b'.steps) i = some ⟨[], [.orList [A, B]]⟩ := by
  let O : AC02Formula M := .orList [A, B]
  have hOn : O.hasNoXor = true := by
    simp [O, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hAn, hBn]
  have hOd : O.depth ≤ 2 := by
    simp only [O, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hOs : O.size = 1 + A.size + B.size := by
    simp only [O, AC02Formula.size, AC02Formula.size.sumSize]; omega
  obtain ⟨b1, i1, hs1, hl1, hg1⟩ := ac0Push b (.orR idx 0 [A, B] [] [B])
    (by
      dsimp only [AC0FregeStep.isValid]
      dsimp only [ac0FregeGet] at hget
      simp [hAn, hBn, hget])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b2, i2, hs2, hl2, hg2⟩ := ac0Push b1 (.struct i1 [] [B, O])
    (by
      dsimp only [AC0FregeStep.isValid]
      dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, O, hBn, hOn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b3, i3, hs3, hl3, hg3⟩ := ac0Push b2 (.orR i2 1 [A, B] [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]
      dsimp only [ac0FregeGet] at hg2
      simp [AC0FregeStep.sequent, hAn, hBn, hg2])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b4, i4, hs4, hl4, hg4⟩ := ac0Push b3 (.struct i3 [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]
      dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, O, hOn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf; exact hOd))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  refine ⟨b4, i4, ?_, ?_, hg4⟩
  · simp only [hs4, hs3, hs2, hs1, List.length_append, List.length_singleton]
  · simp only [hl4, hs4, List.length_append, List.length_singleton]; omega

private theorem ac0DeriveOr3OfSeq {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (idx : Nat) (A B C : AC02Formula M)
    (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[], [A, B, C]⟩)
    (hAn : A.hasNoXor = true) (hBn : B.hasNoXor = true) (hCn : C.hasNoXor = true)
    (hAd : A.depth ≤ 1) (hBd : B.depth ≤ 1) (hCd : C.depth ≤ 1)
    (hsz : 2 * (1 + A.size + B.size + C.size) + C.size + 1 ≤ maxSz) :
    ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (i : Nat),
      b'.steps.length = b.steps.length + 6 ∧
      i = b'.steps.length - 1 ∧
      ac0FregeGet (ac0FregeRun [] b'.steps) i = some ⟨[], [.orList [A, B, C]]⟩ := by
  let O : AC02Formula M := .orList [A, B, C]
  have hOn : O.hasNoXor = true := by
    simp [O, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hAn, hBn, hCn]
  have hOd : O.depth ≤ 2 := by
    simp only [O, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hOs : O.size = 1 + A.size + B.size + C.size := by
    simp only [O, AC02Formula.size, AC02Formula.size.sumSize]; omega
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b (.orR idx 0 [A, B, C] [] [B, C])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hget; simp [hAn, hBn, hCn, hget])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.struct i1 [] [B, O, C])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, O, hBn, hOn, hCn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.orR i2 1 [A, B, C] [] [O, C])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      simp [AC0FregeStep.sequent, hAn, hBn, hCn, hg2])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b4, i4, hs4, _, hg4⟩ := ac0Push b3 (.struct i3 [] [C, O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, O, hCn, hOn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b5, i5, hs5, _, hg5⟩ := ac0Push b4 (.orR i4 2 [A, B, C] [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4
      simp [AC0FregeStep.sequent, hAn, hBn, hCn, hg4])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b6, i6, hs6, hl6, hg6⟩ := ac0Push b5 (.struct i5 [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg5
      rw [hg5]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, O, hOn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf; exact hOd))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  refine ⟨b6, i6, ?_, ?_, hg6⟩
  · simp only [hs6, hs5, hs4, hs3, hs2, hs1, List.length_append, List.length_singleton]
  · simp only [hl6, hs6, List.length_append, List.length_singleton]; omega

private theorem ac0DeriveEM2 {M maxSz : Nat} {cnf : CNF M} (φ : AC02Formula M) (flip : Bool)
    (hn : φ.hasNoXor = true) (hd : φ.depth ≤ 1) (hsz : 4 * φ.size + 5 ≤ maxSz) :
    ∃ δ : AC0FregeDerivation cnf 2 ⟨[], [if flip then .orList [φ, .neg φ] else .orList [.neg φ, φ]]⟩,
      δ.symbolSize ≤ 7 * maxSz + 1 := by
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.ax φ) hn
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.negR i1 φ [] [φ])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1; rw [hg1]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  cases flip with
  | false =>
      obtain ⟨b3, i3, hl3, hi3, hg3⟩ := ac0DeriveOr2OfSeq b2 i2 (.neg φ) φ hg2 hn hn hd hd
        (by simp only [AC02Formula.size]; omega)
      have hlen3 : b3.steps.length = 6 := by simp [hl3, hs2, hs1, b0, AC0FregeBuilder.empty]
      have hne : b3.steps ≠ [] := fun h => by rw [h] at hlen3; cases hlen3
      have hlast : ac0FregeGet (ac0FregeRun [] b3.steps) (b3.steps.length - 1) =
          some ⟨[], [.orList [.neg φ, φ]]⟩ := hi3 ▸ hg3
      refine ⟨b3.toDerivation hne hlast, ?_⟩
      exact Nat.le_trans (b3.toDerivation_symbolSize_le hne hlast) (by rw [hlen3]; omega)
  | true =>
      obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.struct i2 [] [φ, .neg φ])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
          rw [hg2]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, hn, AC02Formula.hasNoXor])
        (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
          simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      obtain ⟨b4, i4, hl4, hi4, hg4⟩ := ac0DeriveOr2OfSeq b3 i3 φ (.neg φ) hg3 hn hn hd hd
        (by simp only [AC02Formula.size]; omega)
      have hlen4 : b4.steps.length = 7 := by simp [hl4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty]
      have hne : b4.steps ≠ [] := fun h => by rw [h] at hlen4; cases hlen4
      have hlast : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) =
          some ⟨[], [.orList [φ, .neg φ]]⟩ := hi4 ▸ hg4
      refine ⟨b4.toDerivation hne hlast, ?_⟩
      exact Nat.le_trans (b4.toDerivation_symbolSize_le hne hlast) (by rw [hlen4])

private theorem ac0DeriveImpliesToOr2 {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (idx : Nat) (P Q : AC02Formula M)
    (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[P], [Q]⟩)
    (hPn : P.hasNoXor = true) (hQn : Q.hasNoXor = true)
    (hPd : P.depth ≤ 1) (hQd : Q.depth ≤ 1)
    (hsz : 2 * (4 + Q.size + P.size) + 1 ≤ maxSz) :
    ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (i : Nat),
      b'.steps.length = b.steps.length + 8 ∧
      i = b'.steps.length - 1 ∧
      ac0FregeGet (ac0FregeRun [] b'.steps) i =
        some ⟨[], [.orList [.neg (.neg Q), .neg P]]⟩ := by
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b (.negL idx Q [P] [])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hget; rw [hget]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
      (fun _ h => by cases h))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.negR i1 (.neg Q) [P] [])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1; rw [hg1]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth]; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.negR i2 P [] [.neg (.neg Q)])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2; rw [hg2]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b4, i4, hs4, _, hg4⟩ := ac0Push b3 (.struct i3 [] [.neg (.neg Q), .neg P])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, hPn, hQn, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b5, i5, hl5, hi5, hg5⟩ := ac0DeriveOr2OfSeq b4 i4 (.neg (.neg Q)) (.neg P) hg4
    hQn hPn hQd hPd (by simp only [AC02Formula.size]; omega)
  refine ⟨b5, i5, ?_, hi5, hg5⟩
  simp only [hl5, hs4, hs3, hs2, hs1, List.length_append, List.length_singleton]

private theorem ac0DeriveMemOr {M maxSz : Nat} {cnf : CNF M}
    (X : AC02Formula M) (qs : List (AC02Formula M)) (k : Nat)
    (hk : k < qs.length) (hgetk : qs.getD k (.const false) = X)
    (hqs_n : qs.all AC02Formula.hasNoXor = true)
    (hqs_d : ∀ q ∈ qs, q.depth = 0)
    (hsz : 2 * (4 + (AC02Formula.orList qs).size + X.size) + 1 ≤ maxSz) :
    ∃ δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.neg (.neg (.orList qs)), .neg X]]⟩,
      δ.symbolSize ≤ 10 * maxSz + 1 := by
  have hXmem : X ∈ qs := by
    rw [← hgetk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hXn : X.hasNoXor = true := List.all_eq_true.mp hqs_n X hXmem
  have hXd : X.depth ≤ 1 := by rw [hqs_d X hXmem]; exact Nat.zero_le 1
  have hQn : (AC02Formula.orList qs).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; rw [allNoXor_eq_all_local]; exact hqs_n
  have hQd : (AC02Formula.orList qs).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth qs ≤ 0 :=
      (maxDepth_le_iff_local qs 0).mpr fun q hq => by rw [hqs_d q hq]
    omega
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.ax X) hXn
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.orR i1 k qs [X] [])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hgetk, hg1]; simp [AC0FregeStep.sequent, hk, hqs_n])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b3, i3, hl3, hi3, hg3⟩ := ac0DeriveImpliesToOr2 b2 i2 X (.orList qs) hg2
    hXn hQn hXd hQd hsz
  have hlen3 : b3.steps.length = 10 := by simp [hl3, hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne : b3.steps ≠ [] := fun h => by rw [h] at hlen3; cases hlen3
  have hlast : ac0FregeGet (ac0FregeRun [] b3.steps) (b3.steps.length - 1) =
      some ⟨[], [.orList [.neg (.neg (.orList qs)), .neg X]]⟩ := hi3 ▸ hg3
  exact ⟨b3.toDerivation hne hlast,
    Nat.le_trans (b3.toDerivation_symbolSize_le hne hlast) (by rw [hlen3])⟩

private theorem ac0EmitOrSubLoop {M maxSz : Nat} {cnf : CNF M}
    (qs : List (AC02Formula M))
    (hqs_n : qs.all AC02Formula.hasNoXor = true)
    (hqs_d : ∀ q ∈ qs, q.depth = 0)
    (hsz : ∀ q ∈ qs, q.size + (AC02Formula.orList qs).size + 1 ≤ maxSz) :
    ∀ (ps : List (AC02Formula M)) (off : Nat) (b : AC0FregeBuilder cnf 2 maxSz),
      off + ps.length ≤ qs.length →
      (∀ t, t < ps.length → qs.getD (off + t) (.const false) = ps.getD t (.const false)) →
      ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (idxs : List Nat),
        (∃ ext, b'.steps = b.steps ++ ext) ∧
        b'.steps.length = b.steps.length + 2 * ps.length ∧
        idxs.length = ps.length ∧
        (idxs.zip ps).all (fun p =>
          decide (getElem? (ac0FregeRun [] b'.steps) p.1 = some ⟨[p.2], [.orList qs]⟩)) = true
  | [], _, b, _, _ => ⟨b, [], ⟨[], by simp⟩, by simp, rfl, rfl⟩
  | p :: ps, off, b, hlen, hmatch => by
      have hk : off < qs.length := by simp only [List.length_cons] at hlen; omega
      have hget0 : qs.getD off (.const false) = p := by
        have h := hmatch 0 (Nat.succ_pos _)
        simpa only [Nat.add_zero, List.getD_cons_zero] using h
      have hpmem : p ∈ qs := by
        rw [← hget0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      have hpn : p.hasNoXor = true := List.all_eq_true.mp hqs_n p hpmem
      have hpd : p.depth = 0 := hqs_d p hpmem
      have hQd : (AC02Formula.orList qs).depth ≤ 1 := by
        dsimp only [AC02Formula.depth]
        have hm : AC02Formula.depth.maxDepth qs ≤ 0 :=
          (maxDepth_le_iff_local qs 0).mpr fun q hq => by rw [hqs_d q hq]
        omega
      have hps_sz : p.size + (AC02Formula.orList qs).size + 1 ≤ maxSz := hsz p hpmem
      have hpp_sz : p.size + p.size + 1 ≤ maxSz := by
        have h1 : p.size ≤ (AC02Formula.orList qs).size := by
          have hmem_le : ∀ (l : List (AC02Formula M)) (x : AC02Formula M),
              x ∈ l → x.size ≤ AC02Formula.size.sumSize l := by
            intro l x hx
            induction l with
            | nil => cases hx
            | cons y ys ih =>
                rcases List.mem_cons.mp hx with rfl | htail
                · simp [AC02Formula.size.sumSize]
                · have := ih htail; simp [AC02Formula.size.sumSize]; omega
          dsimp only [AC02Formula.size]; have := hmem_le qs p hpmem; omega
        omega
      obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b (.ax p) hpn
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.orR i1 off qs [p] [])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hget0, hg1]; simp [AC0FregeStep.sequent, hk, hqs_n])
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hmatch' : ∀ t, t < ps.length →
          qs.getD (off + 1 + t) (.const false) = ps.getD t (.const false) := by
        intro t ht
        have h := hmatch (t + 1) (Nat.succ_lt_succ ht)
        have harith : off + (t + 1) = off + 1 + t := by omega
        rw [harith, List.getD_cons_succ] at h
        exact h
      obtain ⟨b', idxs, ⟨ext, hext⟩, hlen', hidxLen, hall⟩ :=
        ac0EmitOrSubLoop qs hqs_n hqs_d hsz ps (off + 1) b2
          (by simp only [List.length_cons] at hlen; omega) hmatch'
      have hmono : ac0FregeGet (ac0FregeRun [] b'.steps) i2 = some ⟨[p], [.orList qs]⟩ := by
        rw [hext]; exact ac0FregeRun_mono_get b2.steps ext i2 _ hg2
      refine ⟨b', i2 :: idxs, ⟨[.ax p, .orR i1 off qs [p] []] ++ ext, ?_⟩, ?_, ?_, ?_⟩
      · simp [hext, hs2, hs1, List.append_assoc]
      · simp [hlen', hs2, hs1]; omega
      · simp [hidxLen]
      · simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hmono, hall⟩

private theorem ac0DeriveTotConj1Or {M maxSz : Nat} {cnf : CNF M}
    (ps qs : List (AC02Formula M))
    (hlen : ps.length ≤ qs.length)
    (hmatch : ∀ t, t < ps.length → qs.getD t (.const false) = ps.getD t (.const false))
    (hqs_n : qs.all AC02Formula.hasNoXor = true)
    (hqs_d : ∀ q ∈ qs, q.depth = 0)
    (hsz : 2 * (4 + (AC02Formula.orList qs).size + (AC02Formula.orList ps).size) + 1 ≤ maxSz) :
    ∃ δ : AC0FregeDerivation cnf 2
        ⟨[], [.orList [.neg (.neg (.orList qs)), .neg (.orList ps)]]⟩,
      δ.symbolSize ≤ (2 * ps.length + 9) * maxSz + 1 := by
  have hps_sub : ∀ p ∈ ps, p ∈ qs := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have hm := hmatch t ht
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht,
      Option.getD_some, Option.getD_some] at hm
    rw [← hm]; exact List.getElem_mem (by omega)
  have hps_n : ps.all AC02Formula.hasNoXor = true :=
    List.all_eq_true.mpr fun p hp => List.all_eq_true.mp hqs_n p (hps_sub p hp)
  have hPn : (AC02Formula.orList ps).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; rw [allNoXor_eq_all_local]; exact hps_n
  have hQn : (AC02Formula.orList qs).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; rw [allNoXor_eq_all_local]; exact hqs_n
  have hPd : (AC02Formula.orList ps).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth ps ≤ 0 :=
      (maxDepth_le_iff_local ps 0).mpr fun p hp => by rw [hqs_d p (hps_sub p hp)]
    omega
  have hQd : (AC02Formula.orList qs).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth qs ≤ 0 :=
      (maxDepth_le_iff_local qs 0).mpr fun q hq => by rw [hqs_d q hq]
    omega
  have hq_sz : ∀ q ∈ qs, q.size + (AC02Formula.orList qs).size + 1 ≤ maxSz := by
    intro q hq
    have hmem_le : ∀ (l : List (AC02Formula M)) (x : AC02Formula M),
        x ∈ l → x.size ≤ AC02Formula.size.sumSize l := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | htail
          · simp [AC02Formula.size.sumSize]
          · have := ih htail; simp [AC02Formula.size.sumSize]; omega
    have h1 := hmem_le qs q hq
    dsimp only [AC02Formula.size] at hsz ⊢; omega
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, idxs, _, hlen1, hidxLen, hall⟩ :=
    ac0EmitOrSubLoop qs hqs_n hqs_d hq_sz ps 0 b0 (by omega)
      (fun t ht => by simpa only [Nat.zero_add] using hmatch t ht)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.orL idxs ps [] [.orList qs])
    (by dsimp only [AC0FregeStep.isValid]; simp [hidxLen, hQn, hall])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b3, i3, hl3, hi3, hg3⟩ := ac0DeriveImpliesToOr2 b2 i2 (.orList ps) (.orList qs) hg2
    hPn hQn hPd hQd hsz
  have hlen3 : b3.steps.length = 2 * ps.length + 9 := by
    simp [hl3, hs2, hlen1, b0, AC0FregeBuilder.empty]
  have hne : b3.steps ≠ [] := fun h => by rw [h] at hlen3; cases hlen3
  have hlast : ac0FregeGet (ac0FregeRun [] b3.steps) (b3.steps.length - 1) =
      some ⟨[], [.orList [.neg (.neg (.orList qs)), .neg (.orList ps)]]⟩ := hi3 ▸ hg3
  exact ⟨b3.toDerivation hne hlast,
    Nat.le_trans (b3.toDerivation_symbolSize_le hne hlast) (by rw [hlen3])⟩

private theorem ac0EmitOrSplitLoop {M maxSz : Nat} {cnf : CNF M}
    (P X : AC02Formula M) :
    ∀ (qs : List (AC02Formula M)) (b : AC0FregeBuilder cnf 2 maxSz),
      (∀ q ∈ qs, ∀ (b0 : AC0FregeBuilder cnf 2 maxSz),
        ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (idx : Nat),
          (∃ ext, b'.steps = b0.steps ++ ext) ∧
          b'.steps.length ≤ b0.steps.length + 3 ∧
          ac0FregeGet (ac0FregeRun [] b'.steps) idx = some ⟨[q], [P, X]⟩) →
      ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (idxs : List Nat),
        (∃ ext, b'.steps = b.steps ++ ext) ∧
        b'.steps.length ≤ b.steps.length + 3 * qs.length ∧
        idxs.length = qs.length ∧
        (idxs.zip qs).all (fun p =>
          decide (getElem? (ac0FregeRun [] b'.steps) p.1 = some ⟨[p.2], [P, X]⟩)) = true
  | [], b, _ => ⟨b, [], ⟨[], by simp⟩, by simp, rfl, rfl⟩
  | q :: qs, b, hall_q => by
      obtain ⟨b1, i1, ⟨ext1, hext1⟩, hl1, hg1⟩ := hall_q q List.mem_cons_self b
      obtain ⟨b2, idxs, ⟨ext2, hext2⟩, hl2, hlen, hall⟩ :=
        ac0EmitOrSplitLoop P X qs b1
          (fun r hr => hall_q r (List.mem_cons_of_mem q hr))
      have hmono : ac0FregeGet (ac0FregeRun [] b2.steps) i1 = some ⟨[q], [P, X]⟩ := by
        rw [hext2]; exact ac0FregeRun_mono_get b1.steps ext2 i1 _ hg1
      refine ⟨b2, i1 :: idxs, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩,
        by simp only [List.length_cons]; omega, by simp [hlen], ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hmono, hall⟩

private theorem ac0DeriveTotConj3 {M maxSz : Nat} {cnf : CNF M}
    (qs : List (AC02Formula M)) (P X : AC02Formula M)
    (hPn : P.hasNoXor = true) (hXn : X.hasNoXor = true)
    (hPd : P.depth ≤ 1) (hXd : X.depth ≤ 1)
    (hqs_n : qs.all AC02Formula.hasNoXor = true)
    (hqs_d : ∀ q ∈ qs, q.depth = 0)
    (hsplit : ∀ q ∈ qs, (q = P ∨ ∃ ps : List (AC02Formula M), P = .orList ps ∧ q ∈ ps) ∨ q = X)
    (hsz : 2 * (1 + (AC02Formula.orList qs).size + P.size + X.size + 6) + (X.size + 2) + 1 ≤ maxSz) :
    ∃ δ : AC0FregeDerivation cnf 2
        ⟨[], [.orList [.neg (.orList qs), .neg (.neg P), .neg (.neg X)]]⟩,
      δ.symbolSize ≤ (3 * qs.length + 14) * maxSz + 1 := by
  have hQn : (AC02Formula.orList qs).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; rw [allNoXor_eq_all_local]; exact hqs_n
  have hQd : (AC02Formula.orList qs).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have hm : AC02Formula.depth.maxDepth qs ≤ 0 :=
      (maxDepth_le_iff_local qs 0).mpr fun q hq => by rw [hqs_d q hq]
    omega
  have hq_le_Q : ∀ q ∈ qs, q.size ≤ (AC02Formula.orList qs).size := by
    intro q hq
    have hmem_le : ∀ (l : List (AC02Formula M)) (x : AC02Formula M),
        x ∈ l → x.size ≤ AC02Formula.size.sumSize l := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | htail
          · simp [AC02Formula.size.sumSize]
          · have := ih htail; simp [AC02Formula.size.sumSize]; omega
    dsimp only [AC02Formula.size]; have := hmem_le qs q hq; omega
  have hbranch : ∀ q ∈ qs, ∀ (b0 : AC0FregeBuilder cnf 2 maxSz),
      ∃ (b' : AC0FregeBuilder cnf 2 maxSz) (idx : Nat),
        (∃ ext, b'.steps = b0.steps ++ ext) ∧
        b'.steps.length ≤ b0.steps.length + 3 ∧
        ac0FregeGet (ac0FregeRun [] b'.steps) idx = some ⟨[q], [P, X]⟩ := by
    intro q hq b0
    have hqn : q.hasNoXor = true := List.all_eq_true.mp hqs_n q hq
    have hqd : q.depth = 0 := hqs_d q hq
    have hqs_le := hq_le_Q q hq
    obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.ax q) hqn
      (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
        (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
      (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    rcases hsplit q hq with (rfl | ⟨ps, hPeq, hqps⟩) | rfl
    · obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.struct i1 [q] [q, X])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, hqn, hXn])
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by
            simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> omega))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      exact ⟨b2, i2, ⟨[.ax q, .struct i1 [q] [q, X]], by simp [hs2, hs1]⟩,
        by simp [hs2, hs1], hg2⟩
    · obtain ⟨k, hk, hq_eq⟩ := List.mem_iff_getElem.mp hqps
      have hps_n : ps.all AC02Formula.hasNoXor = true := by
        rw [hPeq] at hPn; dsimp only [AC02Formula.hasNoXor] at hPn
        rwa [allNoXor_eq_all_local] at hPn
      have hgetk : ps.getD k (.const false) = q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hq_eq]
      obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.orR i1 k ps [q] [])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hgetk, hg1]; simp [AC0FregeStep.sequent, hk, hps_n])
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        rw [← hPeq]; omega))
        (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
          rw [← hPeq]; omega)
      obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.struct i2 [q] [P, X])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
          rw [hg2, hPeq]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, hqn, hXn, hPeq ▸ hPn])
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by
            simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> omega))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      exact ⟨b3, i3, ⟨[.ax q, .orR i1 k ps [q] [], .struct i2 [q] [P, X]],
        by simp [hs3, hs2, hs1, List.append_assoc]⟩, by simp [hs3, hs2, hs1], hg3⟩
    · obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.struct i1 [q] [P, q])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, hqn, hPn])
        (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
          (fun f hf => by
            simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> omega))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      exact ⟨b2, i2, ⟨[.ax q, .struct i1 [q] [P, q]], by simp [hs2, hs1]⟩,
        by simp [hs2, hs1], hg2⟩
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, idxs, _, hlen1, hidxLen, hall⟩ :=
    ac0EmitOrSplitLoop P X qs b0 hbranch
  let Q := AC02Formula.orList qs
  have hQdQ : Q.depth ≤ 1 := hQd
  have hQsQ : Q.size = (AC02Formula.orList qs).size := rfl
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.orL idxs qs [] [P, X])
    (by dsimp only [AC0FregeStep.isValid]; simp [hidxLen, hPn, hXn, hall])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.negL i2 P [Q] [X])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2; rw [hg2]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b4, i4, hs4, _, hg4⟩ := ac0Push b3 (.negR i3 (.neg P) [Q] [X])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3; rw [hg3]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b5, i5, hs5, _, hg5⟩ := ac0Push b4 (.struct i4 [Q] [X, .neg (.neg P)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4
      rw [hg4]
      simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, Q, hXn, hPn,
        AC02Formula.hasNoXor, allNoXor_eq_all_local, hqs_n])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b6, i6, hs6, _, hg6⟩ := ac0Push b5 (.negL i5 X [Q] [.neg (.neg P)])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg5; rw [hg5]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth]; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b7, i7, hs7, _, hg7⟩ := ac0Push b6 (.negR i6 (.neg X) [Q] [.neg (.neg P)])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg6; rw [hg6]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b8, i8, hs8, _, hg8⟩ := ac0Push b7 (.negR i7 Q [] [.neg (.neg X), .neg (.neg P)])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg7; rw [hg7]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b9, i9, hs9, _, hg9⟩ :=
    ac0Push b8 (.struct i8 [] [.neg Q, .neg (.neg P), .neg (.neg X)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg8
      rw [hg8]
      simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, Q, hPn, hXn,
        AC02Formula.hasNoXor, allNoXor_eq_all_local, hqs_n])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b10, i10, hl10, hi10, hg10⟩ :=
    ac0DeriveOr3OfSeq b9 i9 (.neg Q) (.neg (.neg P)) (.neg (.neg X)) hg9
      hQn hPn hXn hQdQ hPd hXd (by
        change 2 * (1 + (1 + Q.size) + (1 + (1 + P.size)) + (1 + (1 + X.size))) + (1 + (1 + X.size)) + 1 ≤ maxSz
        rw [hQsQ]; omega)
  have hlen10 : b10.steps.length ≤ 3 * qs.length + 14 := by
    simp only [hl10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, List.length_append,
      List.length_singleton]
    simp only [b0, AC0FregeBuilder.empty, List.length_nil, Nat.zero_add] at hlen1
    omega
  have hpos10 : 0 < b10.steps.length := by rw [hl10]; omega
  have hne : b10.steps ≠ [] := fun h => by rw [h] at hpos10; cases hpos10
  have hlast : ac0FregeGet (ac0FregeRun [] b10.steps) (b10.steps.length - 1) =
      some ⟨[], [.orList [.neg Q, .neg (.neg P), .neg (.neg X)]]⟩ := hi10 ▸ hg10
  refine ⟨b10.toDerivation hne hlast, ?_⟩
  exact Nat.le_trans (b10.toDerivation_symbolSize_le hne hlast)
    (Nat.succ_le_succ (Nat.mul_le_mul_right maxSz hlen10))

private theorem ac0DeriveInjConj12 {M maxSz : Nat} {cnf : CNF M}
    (v₁ v₂ : Fin M) (snd : Bool) (hsz : 30 ≤ maxSz) :
    let I : AC02Formula M := .orList [.neg (.var v₁), .neg (.var v₂)]
    ∃ δ : AC0FregeDerivation cnf 2
        ⟨[], [.orList [.neg (.neg I), if snd then .var v₂ else .var v₁]]⟩,
      δ.symbolSize ≤ 9 * maxSz + 1 := by
  intro I
  let X : AC02Formula M := if snd then .var v₂ else .var v₁
  let k : Nat := if snd then 1 else 0
  have hgetk : ([AC02Formula.neg (.var v₁), .neg (.var v₂)]).getD k (.const false) = .neg X := by
    cases snd <;> rfl
  have hk : k < 2 := by cases snd <;> decide
  have hXn : X.hasNoXor = true := by cases snd <;> rfl
  have hXd : X.depth = 0 := by cases snd <;> rfl
  have hXs : X.size = 1 := by cases snd <;> rfl
  have hIn : I.hasNoXor = true := rfl
  have hId : I.depth = 1 := rfl
  have hIs : I.size = 5 := rfl
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.ax X) hXn
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega)
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, hXs]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.negR i1 X [] [X])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1; rw [hg1]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, hXs]; omega)
  obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.orR i2 k [.neg (.var v₁), .neg (.var v₂)] [] [X])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      rw [hgetk, hg2]; simp [AC0FregeStep.sequent, hk, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [AC02Formula.depth, AC02Formula.depth.maxDepth]
      · omega))
    (by
      simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, hXs]
      change 5 + 1 + 1 ≤ maxSz; omega)
  obtain ⟨b4, i4, hs4, _, hg4⟩ := ac0Push b3 (.negL i3 I [] [X])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3; rw [hg3]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        simp [I, AC02Formula.depth, AC02Formula.depth.maxDepth])
      (fun f hf => by simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, hIs, hXs]; omega)
  obtain ⟨b5, i5, hs5, _, hg5⟩ := ac0Push b4 (.negR i4 (.neg I) [] [X])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4; rw [hg4]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, hIs, hXs]; omega)
  obtain ⟨b6, i6, hl6, hi6, hg6⟩ := ac0DeriveOr2OfSeq b5 i5 (.neg (.neg I)) X hg5
    hIn hXn (by simp [I, AC02Formula.depth, AC02Formula.depth.maxDepth]) (by omega)
    (by simp only [AC02Formula.size, hIs, hXs]; omega)
  have hlen6 : b6.steps.length = 9 := by simp [hl6, hs5, hs4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne : b6.steps ≠ [] := fun h => by rw [h] at hlen6; cases hlen6
  have hlast : ac0FregeGet (ac0FregeRun [] b6.steps) (b6.steps.length - 1) =
      some ⟨[], [.orList [.neg (.neg I), X]]⟩ := hi6 ▸ hg6
  exact ⟨b6.toDerivation hne hlast,
    Nat.le_trans (b6.toDerivation_symbolSize_le hne hlast) (by rw [hlen6])⟩

private theorem ac0DeriveInjConj3 {M maxSz : Nat} {cnf : CNF M}
    (v₁ v₂ : Fin M) (hsz : 30 ≤ maxSz) :
    let I : AC02Formula M := .orList [.neg (.var v₁), .neg (.var v₂)]
    ∃ δ : AC0FregeDerivation cnf 2
        ⟨[], [.orList [.neg I, .neg (.var v₁), .neg (.var v₂)]]⟩,
      δ.symbolSize ≤ 12 * maxSz + 1 := by
  intro I
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.ax (.neg (.var v₁))) rfl
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b2, i2, hs2, _, hg2⟩ := ac0Push b1 (.struct i1 [.neg (.var v₁)] [.neg (.var v₁), .neg (.var v₂)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b3, i3, hs3, _, hg3⟩ := ac0Push b2 (.ax (.neg (.var v₂))) rfl
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b4, i4, hs4, _, hg4⟩ := ac0Push b3 (.struct i3 [.neg (.var v₂)] [.neg (.var v₁), .neg (.var v₂)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_iff, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hg2_4 : ac0FregeGet (ac0FregeRun [] b4.steps) i2 =
      some ⟨[.neg (.var v₁)], [.neg (.var v₁), .neg (.var v₂)]⟩ := by
    have h4 : b4.steps = b2.steps ++ [.ax (.neg (.var v₂)),
        .struct i3 [.neg (.var v₂)] [.neg (.var v₁), .neg (.var v₂)]] := by
      simp [hs4, hs3, List.append_assoc]
    rw [h4]; exact ac0FregeRun_mono_get b2.steps _ i2 _ hg2
  obtain ⟨b5, i5, hs5, _, hg5⟩ :=
    ac0Push b4 (.orL [i2, i4] [.neg (.var v₁), .neg (.var v₂)] [] [.neg (.var v₁), .neg (.var v₂)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2_4 hg4
      simp [AC0FregeStep.sequent, AC02Formula.hasNoXor, hg2_4, hg4])
    (ac0SeqDepth_le_of_all
      (fun f hf => by
        simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (fun f hf => by
        simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b6, i6, hs6, _, hg6⟩ := ac0Push b5 (.negR i5 I [] [.neg (.var v₁), .neg (.var v₂)])
    (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg5; rw [hg5]; exact decide_eq_true rfl)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (dsimp only [I, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)))
    (by dsimp only [I, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨b7, i7, hl7, hi7, hg7⟩ :=
    ac0DeriveOr3OfSeq b6 i6 (.neg I) (.neg (.var v₁)) (.neg (.var v₂)) hg6
      rfl rfl rfl (by simp [I, AC02Formula.depth, AC02Formula.depth.maxDepth])
      (by simp [AC02Formula.depth]) (by simp [AC02Formula.depth])
      (by simp only [I, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  have hlen7 : b7.steps.length = 12 := by
    simp only [hl7, hs6, hs5, hs4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty,
      List.length_append, List.length_singleton, List.length_nil]
  have hne : b7.steps ≠ [] := fun h => by rw [h] at hlen7; cases hlen7
  have hlast : ac0FregeGet (ac0FregeRun [] b7.steps) (b7.steps.length - 1) =
      some ⟨[], [.orList [.neg I, .neg (.var v₁), .neg (.var v₂)]]⟩ := hi7 ▸ hg7
  exact ⟨b7.toDerivation hne hlast,
    Nat.le_trans (b7.toDerivation_symbolSize_le hne hlast) (by rw [hlen7])⟩

private theorem ac0DeriveUnitHyp {M maxSz : Nat} {cnf : CNF M} (c₀ : Clause M) (hc₀ : c₀ ∈ cnf)
    (hsz : (clauseToAC02 c₀).size + 2 ≤ maxSz) :
    ∃ δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [clauseToAC02 c₀]]⟩,
      δ.symbolSize ≤ 2 * maxSz + 1 := by
  have hcn : (clauseToAC02 c₀).hasNoXor = true := by
    dsimp only [clauseToAC02, AC02Formula.hasNoXor]
    rw [allNoXor_eq_all_local, List.all_map, List.all_eq_true]
    intro l _; dsimp only [Function.comp_apply, litToAC02]; cases l.sign <;> rfl
  have hcd : (clauseToAC02 c₀).depth = 1 := clauseToAC02_depth c₀
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨b1, i1, hs1, _, hg1⟩ := ac0Push b0 (.hyp c₀) (decide_eq_true hc₀)
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent] at hf; obtain rfl := List.mem_singleton.mp hf; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  obtain ⟨b2, i2, hs2, hl2, hg2⟩ := ac0Push b1 (.orR i1 0 [clauseToAC02 c₀] [] [])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, hcn])
    (ac0SeqDepth_le_of_all (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hlen2 : b2.steps.length = 2 := by simp [hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne : b2.steps ≠ [] := fun h => by rw [h] at hlen2; cases hlen2
  have hlast : ac0FregeGet (ac0FregeRun [] b2.steps) (b2.steps.length - 1) =
      some ⟨[], [.orList [clauseToAC02 c₀]]⟩ := by
    have : b2.steps.length - 1 = i2 := by rw [hl2, hs2]; simp
    rw [this]; exact hg2
  exact ⟨b2.toDerivation hne hlast,
    Nat.le_trans (b2.toDerivation_symbolSize_le hne hlast) (by rw [hlen2])⟩

/-- List of the first `t + 1` pigeon-`i` variable formulas `x_{i, 0}, …, x_{i, t}`. -/
def phpOrPrefList (n : Nat) (i : Fin (n + 1)) (t : Nat) : List (AC02Formula ((n + 1) * n)) :=
  ((List.finRange n).take (t + 1)).map fun j => .var (phpVar n i j)

/-- Depth-`≤ 1` formula representing the partial disjunction `⋁_{j ≤ t} x_{i, j}` in `phpSubst`. -/
def phpOrPref (n : Nat) (hn : 2 ≤ n) (i : Fin (n + 1)) (t : Nat) : AC02Formula ((n + 1) * n) :=
  if t = 0 then .var (phpVar n i ⟨0, by omega⟩)
  else .orList (phpOrPrefList n i t)

private theorem phpOrPrefList_length (n : Nat) (i : Fin (n + 1)) {t : Nat} (ht : t < n) :
    (phpOrPrefList n i t).length = t + 1 := by
  dsimp only [phpOrPrefList]
  rw [List.length_map, List.length_take, List.length_finRange, Nat.min_eq_left (by omega)]

private theorem phpOrPrefList_getD (n : Nat) (i : Fin (n + 1)) {t k : Nat}
    (ht : t < n) (hk : k ≤ t) :
    (phpOrPrefList n i t).getD k (.const false) = .var (phpVar n i ⟨k, by omega⟩) := by
  have hlen : k < (phpOrPrefList n i t).length := by rw [phpOrPrefList_length n i ht]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp [phpOrPrefList]

private theorem phpOrPref_full_eq_totality (n : Nat) (hn : 2 ≤ n) (i : Fin (n + 1)) :
    phpOrPref n hn i (n - 1) = clauseToAC02 (phpTotalityClause n i) := by
  have hne : n - 1 ≠ 0 := by omega
  dsimp only [phpOrPref, phpOrPrefList, clauseToAC02, phpTotalityClause]
  simp only [hne, ↓reduceIte]
  have htake : (List.finRange n).take (n - 1 + 1) = List.finRange n := by
    have : n - 1 + 1 = n := by omega
    rw [this, List.take_of_length_le (by simp)]
  rw [htake, List.map_map]
  rfl

/-- Constant-depth (`≤ 1`) formula substitution mapping every variable of
`tauCNF (phpGenCircuit n) (phpTargetWord n)` onto an XOR-free formula over `phpCNF n`. -/
def phpSubst (n : Nat) (hn : 2 ≤ n)
    (v : Fin ((phpGenCircuit n).inLen + (phpGenCircuit n).gates.length)) :
    AC02Formula ((n + 1) * n) :=
  if hv : v.val < (n + 1) * n then
    .var ⟨v.val, hv⟩
  else
    let g := v.val - (n + 1) * n
    let B := phpTotBlockLen n
    if hg : g < (n + 1) * B then
      let i := g / B
      let r := g % B
      have hBpos : 0 < B := by dsimp only [B, phpTotBlockLen]; omega
      have hi : i < n + 1 := (Nat.div_lt_iff_lt_mul hBpos).mpr hg
      if hr0 : r = 0 then
        phpOrPref n hn ⟨i, hi⟩ 0
      else
        let t := (r - 1) / 5
        let m := (r - 1) % 5
        have hr_lt : r < 5 * (n - 1) + 1 := Nat.mod_lt g hBpos
        have ht1 : t + 1 < n := by omega
        match m with
        | 0 => .var (phpVar n ⟨i, hi⟩ ⟨t + 1, ht1⟩)
        | 1 => .neg (phpOrPref n hn ⟨i, hi⟩ t)
        | 2 => .neg (.var (phpVar n ⟨i, hi⟩ ⟨t + 1, ht1⟩))
        | 3 => .neg (phpOrPref n hn ⟨i, hi⟩ (t + 1))
        | _ => phpOrPref n hn ⟨i, hi⟩ (t + 1)
    else
      let rem := g - (n + 1) * B
      let k := rem / 4
      let r := rem % 4
      if hk : k < (phpInjPairs n).length then
        let ps := phpInjPairs n
        let p := ps[k]'hk
        let I := clauseToAC02 (phpInjectivityClause n p.1 p.2.1 p.2.2)
        match r with
        | 0 => .var (phpVar n p.1 p.2.2)
        | 1 => .var (phpVar n p.2.1 p.2.2)
        | 2 => .neg I
        | _ => I
      else .const false

private theorem phpOrPrefList_props (n : Nat) (i : Fin (n + 1)) (t : Nat) :
    (phpOrPrefList n i t).all AC02Formula.hasNoXor = true ∧
    (∀ q ∈ phpOrPrefList n i t, q.depth = 0) ∧
    AC02Formula.size.sumSize (phpOrPrefList n i t) ≤ n := by
  have hlen : ((List.finRange n).take (t + 1)).length ≤ n := by
    rw [List.length_take, List.length_finRange]; exact Nat.min_le_right _ _
  have hsum : ∀ l : List (Fin n),
      AC02Formula.size.sumSize (l.map fun j => AC02Formula.var (phpVar n i j)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [AC02Formula.size.sumSize, AC02Formula.size, ih]; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [phpOrPrefList]; rw [List.all_map, List.all_eq_true]; intro _ _; rfl
  · intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; rfl
  · dsimp only [phpOrPrefList]; rw [hsum]; exact hlen

private theorem phpOrPref_props (n : Nat) (hn : 2 ≤ n) (i : Fin (n + 1)) (t : Nat) :
    (phpOrPref n hn i t).hasNoXor = true ∧
    (phpOrPref n hn i t).depth ≤ 1 ∧
    (phpOrPref n hn i t).size ≤ n + 1 := by
  dsimp only [phpOrPref]
  split_ifs with h0
  · exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
  · obtain ⟨hnx, hd, hs⟩ := phpOrPrefList_props n i t
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [AC02Formula.hasNoXor]; rw [allNoXor_eq_all_local]; exact hnx
    · dsimp only [AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth (phpOrPrefList n i t) ≤ 0 :=
        (maxDepth_le_iff_local _ 0).mpr fun q hq => by rw [hd q hq]
      omega
    · dsimp only [AC02Formula.size]; omega

private theorem phpSubst_props (n : Nat) (hn : 2 ≤ n)
    (v : Fin ((phpGenCircuit n).inLen + (phpGenCircuit n).gates.length)) :
    (phpSubst n hn v).hasNoXor = true ∧
    (phpSubst n hn v).depth ≤ 1 ∧
    (phpSubst n hn v).size ≤ n + 5 := by
  dsimp only [phpSubst]
  split_ifs with hv hg hr0 hk
  · exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
  · obtain ⟨h1, h2, h3⟩ := phpOrPref_props n hn _ 0; exact ⟨h1, h2, by omega⟩
  · cases ((v.val - (n + 1) * n) % phpTotBlockLen n - 1) % 5 with
    | zero => exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
    | succ m1 =>
      cases m1 with
      | zero =>
          obtain ⟨h1, h2, h3⟩ := phpOrPref_props n hn _ _
          exact ⟨h1, h2, by simp only [AC02Formula.size]; omega⟩
      | succ m2 =>
        cases m2 with
        | zero => exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
        | succ m3 =>
          cases m3 with
          | zero =>
              obtain ⟨h1, h2, h3⟩ := phpOrPref_props n hn _ _
              exact ⟨h1, h2, by simp only [AC02Formula.size]; omega⟩
          | succ _ =>
              have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
              obtain ⟨h1, h2, h3⟩ := phpOrPref_props n hn
                ⟨(v.val - (n + 1) * n) / phpTotBlockLen n, (Nat.div_lt_iff_lt_mul hBpos).mpr hg⟩
                (((v.val - (n + 1) * n) % phpTotBlockLen n - 1) / 5 + 1)
              exact ⟨h1, h2, Nat.le_trans h3 (by omega)⟩
  · cases ((v.val - (n + 1) * n - (n + 1) * phpTotBlockLen n) % 4) with
    | zero => exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
    | succ r1 =>
      cases r1 with
      | zero => exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩
      | succ r2 =>
        cases r2 with
        | zero =>
            exact ⟨rfl, by
              simp [clauseToAC02, phpInjectivityClause, litToAC02, AC02Formula.depth,
                AC02Formula.depth.maxDepth],
              by change 1 + (1 + (2 + (2 + 0))) ≤ n + 5; omega⟩
        | succ _ =>
            exact ⟨rfl, by
              simp [clauseToAC02, phpInjectivityClause, litToAC02, AC02Formula.depth,
                AC02Formula.depth.maxDepth],
              by change 1 + (2 + (2 + 0)) ≤ n + 5; omega⟩
  · exact ⟨rfl, Nat.zero_le 1, by simp [AC02Formula.size]⟩

private theorem orChainGates_getElem_split (base off k : Nat) :
    ∀ (r : Nat) (hr : r < 5 * k + 1),
      let gs := orChainGates base off k
      (r = 0 ∧ gs[r]'(by dsimp only [gs]; rw [orChainGates_length]; exact hr) = .input base) ∨
      ∃ (t m : Nat), t < k ∧ m < 5 ∧ r = 5 * t + 1 + m ∧
        gs[r]'(by dsimp only [gs]; rw [orChainGates_length]; exact hr) =
          if m = 0 then .input (base + t + 1)
          else if m = 1 then .neg (off + 5 * t)
          else if m = 2 then .neg (off + 5 * t + 1)
          else if m = 3 then .conj (off + 5 * t + 2) (off + 5 * t + 3)
          else .neg (off + 5 * t + 4) := by
  induction k with
  | zero =>
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
      intro r hr
      by_cases hlt : r < 5 * k + 1
      · have hpref := orChainGates_prefix base off (Nat.le_succ k) r
          (by rw [orChainGates_length]; exact hlt)
        rcases ih r hlt with ⟨hr0, hget⟩ | ⟨t, m, ht, hm, hreq, hget⟩
        · exact Or.inl ⟨hr0, by rw [hpref]; exact hget⟩
        · exact Or.inr ⟨t, m, Nat.lt_succ_of_lt ht, hm, hreq, by rw [hpref]; exact hget⟩
      · right
        refine ⟨k, r - (5 * k + 1), Nat.lt_succ_self k, by omega, by omega, ?_⟩
        let prev := orChainGates base off k
        have hplen : prev.length = 5 * k + 1 := orChainGates_length base off k
        have hstep : orChainGates base off (k + 1) =
            prev ++ ([.input (base + k + 1)] ++
              or2Gates (off + 5 * k) (off + 5 * k + 1) (off + 5 * k + 2)) := by
          dsimp only [orChainGates, prev]
          rw [List.append_assoc, hplen]
          have h1 : off + (5 * k + 1) - 1 = off + 5 * k := by omega
          have h2 : off + (5 * k + 1) = off + 5 * k + 1 := by omega
          rw [h1, h2]
        have hge : prev.length ≤ r := by omega
        let gs1 := orChainGates base off (k + 1)
        let tail := [OracleCircuit.Gate.input (base + k + 1)] ++
          or2Gates (off + 5 * k) (off + 5 * k + 1) (off + 5 * k + 2)
        have hgetR : gs1[r]'(by dsimp only [gs1]; rw [orChainGates_length]; exact hr) =
            tail[r - (5 * k + 1)]'(by simp [tail, or2Gates]; omega) := by
          simp only [gs1, tail, hstep, List.getElem_append_right hge, hplen]
        rw [hgetR]
        have h5 : ∀ (m : Nat) (hm : m < 5), tail[m]'(by simp [tail, or2Gates]; omega) =
            if m = 0 then .input (base + k + 1)
            else if m = 1 then .neg (off + 5 * k)
            else if m = 2 then .neg (off + 5 * k + 1)
            else if m = 3 then .conj (off + 5 * k + 2) (off + 5 * k + 3)
            else .neg (off + 5 * k + 4) := by
          intro m hm
          have hmc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
          rcases hmc with rfl | rfl | rfl | rfl | rfl <;> rfl
        exact h5 (r - (5 * k + 1)) (by omega)

private theorem phpSubst_gate_tot (n : Nat) (hn : 2 ≤ n) (i : Fin (n + 1)) (r : Nat)
    (hr : r < phpTotBlockLen n)
    (hidx : (n + 1) * n + (i.val * phpTotBlockLen n + r) <
      (phpGenCircuit n).inLen + (phpGenCircuit n).gates.length) :
    phpSubst n hn ⟨(n + 1) * n + (i.val * phpTotBlockLen n + r), hidx⟩ =
      if _ : r = 0 then phpOrPref n hn i 0
      else
        let t := (r - 1) / 5
        let m := (r - 1) % 5
        have ht1 : t + 1 < n := by
          have : phpTotBlockLen n = 5 * (n - 1) + 1 := rfl; omega
        match m with
        | 0 => .var (phpVar n i ⟨t + 1, ht1⟩)
        | 1 => .neg (phpOrPref n hn i t)
        | 2 => .neg (.var (phpVar n i ⟨t + 1, ht1⟩))
        | 3 => .neg (phpOrPref n hn i (t + 1))
        | _ => phpOrPref n hn i (t + 1) := by
  have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
  have hblk : i.val * phpTotBlockLen n + r < (n + 1) * phpTotBlockLen n :=
    ProofComplexityGenerators.block_lt i.isLt hr
  have hge : ¬ ((n + 1) * n + (i.val * phpTotBlockLen n + r) < (n + 1) * n) := by omega
  have hdiv : (i.val * phpTotBlockLen n + r) / phpTotBlockLen n = i.val :=
    ProofComplexityGenerators.block_div hr
  have hmod : (i.val * phpTotBlockLen n + r) % phpTotBlockLen n = r :=
    ProofComplexityGenerators.block_mod hr
  dsimp only [phpSubst]
  simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, hblk, hdiv, hmod]

private theorem phpSubst_gate_inj (n : Nat) (hn : 2 ≤ n) (k r : Nat)
    (hk : k < (phpInjPairs n).length) (hr : r < 4)
    (hidx : (n + 1) * n + ((n + 1) * phpTotBlockLen n + 4 * k + r) <
      (phpGenCircuit n).inLen + (phpGenCircuit n).gates.length) :
    let ps := phpInjPairs n
    let p := ps[k]'hk
    let I := clauseToAC02 (phpInjectivityClause n p.1 p.2.1 p.2.2)
    phpSubst n hn ⟨(n + 1) * n + ((n + 1) * phpTotBlockLen n + 4 * k + r), hidx⟩ =
      if r = 0 then .var (phpVar n p.1 p.2.2)
      else if r = 1 then .var (phpVar n p.2.1 p.2.2)
      else if r = 2 then .neg I
      else I := by
  have hge1 : ¬ ((n + 1) * n + ((n + 1) * phpTotBlockLen n + 4 * k + r) < (n + 1) * n) := by omega
  have hge2 : ¬ ((n + 1) * phpTotBlockLen n + 4 * k + r < (n + 1) * phpTotBlockLen n) := by omega
  have hsub : (n + 1) * phpTotBlockLen n + 4 * k + r - (n + 1) * phpTotBlockLen n = 4 * k + r := by
    omega
  have hdiv : (4 * k + r) / 4 = k := by omega
  have hmod : (4 * k + r) % 4 = r := by omega
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrc with rfl | rfl | rfl | rfl <;>
    simp only [phpSubst, hge1, ↓reduceDIte, Nat.add_sub_cancel_left, hge2, hsub, hdiv, hmod, hk] <;>
    rfl

private theorem phpSubst_tauCNF_hyp (n : Nat) (hn : 2 ≤ n)
    (c : Clause ((phpGenCircuit n).inLen + (phpGenCircuit n).gates.length))
    (hc : c ∈ tauCNF (phpGenCircuit n) (phpTargetWord n)) :
    ∃ δ : AC0FregeDerivation (phpCNF n) 2 ⟨[], [substAC02 (phpSubst n hn) (clauseToAC02 c)]⟩,
      δ.symbolSize ≤ 40 * (n + 10) ^ 2 := by
  let G := phpGenCircuit n
  let N := G.inLen + G.gates.length
  let σ := phpSubst n hn
  let maxSz := 10 * n + 50
  have hBnd : ∀ s : Nat, s ≤ 3 * n + 14 → s * maxSz + 1 ≤ 40 * (n + 10) ^ 2 := by
    intro s hs
    have h1 : s * maxSz ≤ (3 * n + 14) * (10 * n + 50) := Nat.mul_le_mul_right maxSz hs
    have h2 : (3 * n + 14) * (10 * n + 50) + 1 ≤ 40 * (n + 10) ^ 2 := by nlinarith
    omega
  have htau : tauCNF G (phpTargetWord n) =
      gatesCNF N (genInIdx N G (constStudent (phpTargetWord n)) 0)
          (genIdx G (constStudent (phpTargetWord n)) 0) 0 G.gates ++
        outClauses N G (constStudent (phpTargetWord n)) 0 0 G.outputs := rfl
  rw [htau] at hc
  have hgin : G.inLen = (n + 1) * n := rfl
  have hgl : G.gates.length = (n + 1) * phpTotBlockLen n + 4 * (phpInjPairs n).length :=
    phpGenCircuit_gates_length n
  have hgenIdx : ∀ q, genIdx G (constStudent (phpTargetWord n)) 0 q = (n + 1) * n + q := by
    intro q; simp [genIdx, constStudent, G, phpGenCircuit]
  have hgenIn : ∀ inp, inp < (n + 1) * n →
      genInIdx N G (constStudent (phpTargetWord n)) 0 inp = inp := by
    intro inp hinp; simp [genInIdx, G, phpGenCircuit, hinp]
  have hvarTerm : ∀ (u : Nat) (hu : u < N) (s : Bool),
      varTerm N u s = .lit ⟨⟨u, hu⟩, s⟩ := fun u hu s => by simp [varTerm, hu]
  have hrefTerm : ∀ (j idx : Nat) (h1 : idx < j) (h2 : (n + 1) * n + idx < N) (s : Bool),
      refTerm N (genIdx G (constStudent (phpTargetWord n)) 0) j idx s =
        .lit ⟨⟨(n + 1) * n + idx, h2⟩, s⟩ := by
    intro j idx h1 h2 s; simp [refTerm, h1, hgenIdx, varTerm, h2]
  have hsubst_cl2 : ∀ (u v : Fin N) (s₁ s₂ : Bool),
      substAC02 σ (clauseToAC02 [⟨u, s₁⟩, ⟨v, s₂⟩]) =
        .orList [if s₁ then σ u else .neg (σ u), if s₂ then σ v else .neg (σ v)] := by
    intro u v s₁ s₂
    cases s₁ <;> cases s₂ <;> simp [clauseToAC02, litToAC02, substAC02, substAC02.substList]
  have hsubst_cl3 : ∀ (u v w : Fin N) (s₁ s₂ s₃ : Bool),
      substAC02 σ (clauseToAC02 [⟨u, s₁⟩, ⟨v, s₂⟩, ⟨w, s₃⟩]) =
        .orList [if s₁ then σ u else .neg (σ u),
                 if s₂ then σ v else .neg (σ v),
                 if s₃ then σ w else .neg (σ w)] := by
    intro u v w s₁ s₂ s₃
    cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [clauseToAC02, litToAC02, substAC02, substAC02.substList]
  have hsubst_cl1 : ∀ (u : Fin N),
      substAC02 σ (clauseToAC02 [⟨u, true⟩]) = .orList [σ u] := by
    intro u; simp [clauseToAC02, litToAC02, substAC02, substAC02.substList]
  rcases List.mem_append.mp hc with hgate_mem | hout_mem
  · obtain ⟨pos, hpos, hc_g⟩ := gatesCNF_mem_split _ _ G.gates 0 hgate_mem
    rw [Nat.zero_add] at hc_g
    have hposN : (n + 1) * n + pos < N := by dsimp only [N]; rw [hgin]; omega
    by_cases htot : pos < (n + 1) * phpTotBlockLen n
    · have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
      let iVal := pos / phpTotBlockLen n
      let r := pos % phpTotBlockLen n
      have hi_lt : iVal < n + 1 := (Nat.div_lt_iff_lt_mul hBpos).mpr htot
      have hr_lt : r < phpTotBlockLen n := Nat.mod_lt pos hBpos
      have hpos_eq : pos = iVal * phpTotBlockLen n + r := by
        dsimp only [iVal, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod pos (phpTotBlockLen n)).symm
      let ocBlk := orChainGates (iVal * n) (iVal * phpTotBlockLen n) (n - 1)
      have hget_g : G.gates[pos]'hpos =
          ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) := by
        let pref := phpTotGatesPrefix n (n + 1)
        have hlt_pref : pos < pref.length := by
          dsimp only [pref]; rw [phpTotGatesPrefix_length]; exact htot
        have h1 : G.gates[pos]'hpos = pref[pos]'hlt_pref := by
          dsimp only [G, phpGenCircuit, pref]; exact List.getElem_append_left hlt_pref
        rw [h1]
        have h2 := phpTotGatesPrefix_getElem n (n + 1) iVal r hi_lt hr_lt
        simpa only [← hpos_eq] using h2
      let iFin : Fin (n + 1) := ⟨iVal, hi_lt⟩
      have hB_eq : phpTotBlockLen n = 5 * (n - 1) + 1 := rfl
      rcases orChainGates_getElem_split (iVal * n) (iVal * phpTotBlockLen n) (n - 1) r
          (by rw [← hB_eq]; exact hr_lt) with ⟨hr0, hgate_eq⟩ | ⟨t, m, ht, hm, hr_eq, hgate_eq⟩
      · -- r = 0: .input (iVal * n)
        rw [hget_g, hgate_eq, gateClauses, hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
        have hinp_lt : iVal * n < (n + 1) * n := Nat.mul_lt_mul_of_pos_right hi_lt (by omega)
        have hinp_ltN : iVal * n < N := by omega
        rw [hgenIn _ hinp_lt, hvarTerm _ hinp_ltN true, hvarTerm _ hinp_ltN false] at hc_g
        simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
        have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .var (phpVar n iFin ⟨0, by omega⟩) := by
          have h := phpSubst_gate_tot n hn iFin 0 hBpos (by rw [← hr0, ← hpos_eq]; exact hposN)
          simp only [↓reduceDIte, phpOrPref, ↓reduceIte] at h
          have hfin : (⟨(n + 1) * n + pos, hposN⟩ : Fin N) =
              ⟨(n + 1) * n + (iVal * phpTotBlockLen n + 0), by rw [← hr0, ← hpos_eq]; exact hposN⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact h
        have hσ_in : σ ⟨iVal * n, hinp_ltN⟩ = .var (phpVar n iFin ⟨0, by omega⟩) := by
          dsimp only [σ, phpSubst]; simp only [hinp_lt, ↓reduceDIte]
          congr 1
        rcases hc_g with rfl | rfl
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n iFin ⟨0, by omega⟩)) false rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n iFin ⟨0, by omega⟩)) true rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
      · -- r = 5 * t + 1 + m
        have hr_ne : r ≠ 0 := by omega
        have ht_div : (r - 1) / 5 = t := by omega
        have hm_mod : (r - 1) % 5 = m := by omega
        have ht1 : t + 1 < n := by omega
        have hσ_r : ∀ (r' : Nat) (hr' : r' < phpTotBlockLen n)
            (hidx' : (n + 1) * n + (iVal * phpTotBlockLen n + r') < N),
            σ ⟨(n + 1) * n + (iVal * phpTotBlockLen n + r'), hidx'⟩ =
              if hr0' : r' = 0 then phpOrPref n hn iFin 0
              else match (r' - 1) % 5 with
                | 0 => .var (phpVar n iFin ⟨(r' - 1) / 5 + 1, by rw [hB_eq] at hr'; omega⟩)
                | 1 => .neg (phpOrPref n hn iFin ((r' - 1) / 5))
                | 2 => .neg (.var (phpVar n iFin ⟨(r' - 1) / 5 + 1, by rw [hB_eq] at hr'; omega⟩))
                | 3 => .neg (phpOrPref n hn iFin ((r' - 1) / 5 + 1))
                | _ => phpOrPref n hn iFin ((r' - 1) / 5 + 1) :=
          fun r' hr' hidx' => phpSubst_gate_tot n hn iFin r' hr' hidx'
        have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl
        · -- m = 0: .input (iVal * n + t + 1)
          have hge0 : ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) =
              .input (iVal * n + t + 1) := by simpa using hgate_eq
          rw [hget_g, hge0, gateClauses, hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
          have hinp_lt : iVal * n + t + 1 < (n + 1) * n := by
            have := ProofComplexityGenerators.block_lt hi_lt ht1; omega
          have hinp_ltN : iVal * n + t + 1 < N := by omega
          rw [hgenIn _ hinp_lt, hvarTerm _ hinp_ltN true, hvarTerm _ hinp_ltN false] at hc_g
          simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
          have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .var (phpVar n iFin ⟨t + 1, ht1⟩) := by
            have h := hσ_r r hr_lt (hpos_eq ▸ hposN)
            simp only [hr_ne, ↓reduceDIte, ht_div, hm_mod] at h
            simpa only [← hpos_eq] using h
          have hσ_in : σ ⟨iVal * n + t + 1, hinp_ltN⟩ = .var (phpVar n iFin ⟨t + 1, ht1⟩) := by
            dsimp only [σ, phpSubst]; simp only [hinp_lt, ↓reduceDIte]
            congr 1
          rcases hc_g with rfl | rfl
          · rw [hsubst_cl2, hσ_g, hσ_in]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              (.var (phpVar n iFin ⟨t + 1, ht1⟩)) false rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
          · rw [hsubst_cl2, hσ_g, hσ_in]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              (.var (phpVar n iFin ⟨t + 1, ht1⟩)) true rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · -- m = 1: .neg (iVal * B + 5 * t)
          let prevIdx := iVal * phpTotBlockLen n + 5 * t
          have hprev_lt : prevIdx < pos := by dsimp only [prevIdx]; omega
          have hprevN : (n + 1) * n + prevIdx < N := by omega
          have hge1 : ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) =
              .neg prevIdx := by simpa [prevIdx] using hgate_eq
          rw [hget_g, hge1, gateClauses, hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true,
            hrefTerm pos prevIdx hprev_lt hprevN false, hrefTerm pos prevIdx hprev_lt hprevN true] at hc_g
          simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
          let P := phpOrPref n hn iFin t
          have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .neg P := by
            have h := hσ_r r hr_lt (hpos_eq ▸ hposN)
            simp only [hr_ne, ↓reduceDIte, ht_div, hm_mod] at h
            simpa only [← hpos_eq] using h
          have hσ_p : σ ⟨(n + 1) * n + prevIdx, hprevN⟩ = P := by
            have h := hσ_r (5 * t) (by rw [hB_eq]; omega) hprevN
            by_cases ht0 : t = 0
            · subst ht0; simp only [Nat.mul_zero, ↓reduceDIte] at h; exact h
            · have h5ne : 5 * t ≠ 0 := by omega
              have hd5 : (5 * t - 1) / 5 = t - 1 := by omega
              have hm5 : (5 * t - 1) % 5 = 4 := by omega
              simp only [h5ne, ↓reduceDIte, hd5, hm5] at h
              have ht1' : t - 1 + 1 = t := by omega
              simpa only [ht1'] using h
          obtain ⟨hPn, hPd, hPs⟩ := phpOrPref_props n hn iFin t
          have hPs' : P.size ≤ n + 1 := hPs
          rcases hc_g with rfl | rfl
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              (.neg P) false hPn hPd (by simp only [AC02Formula.size, maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              P false hPn hPd (by simp only [maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · -- m = 2: .neg (iVal * B + 5 * t + 1)
          let prevIdx := iVal * phpTotBlockLen n + (5 * t + 1)
          have hprev_lt : prevIdx < pos := by dsimp only [prevIdx]; omega
          have hprevN : (n + 1) * n + prevIdx < N := by omega
          have heq_p : iVal * phpTotBlockLen n + 5 * t + 1 = prevIdx := by dsimp only [prevIdx]; omega
          have hge2 : ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) =
              .neg prevIdx := by
            have h := hgate_eq; simp at h; rw [heq_p] at h; exact h
          rw [hget_g, hge2, gateClauses, hgenIdx, hvarTerm _ hposN false,
            hvarTerm _ hposN true, hrefTerm pos prevIdx hprev_lt hprevN false,
            hrefTerm pos prevIdx hprev_lt hprevN true] at hc_g
          simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
          let X : AC02Formula ((n + 1) * n) := .var (phpVar n iFin ⟨t + 1, ht1⟩)
          have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .neg X := by
            have h := hσ_r r hr_lt (hpos_eq ▸ hposN)
            simp only [hr_ne, ↓reduceDIte, ht_div, hm_mod] at h
            simpa only [← hpos_eq] using h
          have hσ_p : σ ⟨(n + 1) * n + prevIdx, hprevN⟩ = X := by
            have h := hσ_r (5 * t + 1) (by rw [hB_eq]; omega) hprevN
            have hne1 : 5 * t + 1 ≠ 0 := by omega
            have hd1 : (5 * t + 1 - 1) / 5 = t := by omega
            have hm1 : (5 * t + 1 - 1) % 5 = 0 := by omega
            simp only [hne1, ↓reduceDIte, hd1, hm1] at h; exact h
          rcases hc_g with rfl | rfl
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              (.neg X) false rfl (Nat.zero_le 1) (by simp [X, AC02Formula.size, maxSz])
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              X false rfl (Nat.zero_le 1) (by simp [X, AC02Formula.size, maxSz])
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · -- m = 3: .conj (iVal * B + 5 * t + 2) (iVal * B + 5 * t + 3)
          let idxA := iVal * phpTotBlockLen n + (5 * t + 2)
          let idxB := iVal * phpTotBlockLen n + (5 * t + 3)
          have hA_lt : idxA < pos := by dsimp only [idxA]; omega
          have hB_lt : idxB < pos := by dsimp only [idxB]; omega
          have hAN : (n + 1) * n + idxA < N := by omega
          have hBN : (n + 1) * n + idxB < N := by omega
          have heqA : iVal * phpTotBlockLen n + 5 * t + 2 = idxA := by dsimp only [idxA]; omega
          have heqB : iVal * phpTotBlockLen n + 5 * t + 3 = idxB := by dsimp only [idxB]; omega
          have hge3 : ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) =
              .conj idxA idxB := by
            have h := hgate_eq; simp at h; rw [heqA, heqB] at h; exact h
          rw [hget_g, hge3, gateClauses, hgenIdx, hvarTerm _ hposN false,
            hvarTerm _ hposN true, hrefTerm pos idxA hA_lt hAN true,
            hrefTerm pos idxB hB_lt hBN true, hrefTerm pos idxA hA_lt hAN false,
            hrefTerm pos idxB hB_lt hBN false] at hc_g
          simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
          let P := phpOrPref n hn iFin t
          let X : AC02Formula ((n + 1) * n) := .var (phpVar n iFin ⟨t + 1, ht1⟩)
          let qs := phpOrPrefList n iFin (t + 1)
          have hQ_eq : phpOrPref n hn iFin (t + 1) = .orList qs := by
            dsimp only [phpOrPref, qs]; simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .neg (.orList qs) := by
            have h := hσ_r r hr_lt (hpos_eq ▸ hposN)
            simp only [hr_ne, ↓reduceDIte, ht_div, hm_mod] at h
            rw [← hQ_eq]; simpa only [← hpos_eq] using h
          have hσ_A : σ ⟨(n + 1) * n + idxA, hAN⟩ = .neg P := by
            have h := hσ_r (5 * t + 2) (by rw [hB_eq]; omega) hAN
            have hne2 : 5 * t + 2 ≠ 0 := by omega
            have hd2 : (5 * t + 2 - 1) / 5 = t := by omega
            have hm2 : (5 * t + 2 - 1) % 5 = 1 := by omega
            simp only [hne2, ↓reduceDIte, hd2, hm2] at h; exact h
          have hσ_B : σ ⟨(n + 1) * n + idxB, hBN⟩ = .neg X := by
            have h := hσ_r (5 * t + 3) (by rw [hB_eq]; omega) hBN
            have hne3 : 5 * t + 3 ≠ 0 := by omega
            have hd3 : (5 * t + 3 - 1) / 5 = t := by omega
            have hm3 : (5 * t + 3 - 1) % 5 = 2 := by omega
            simp only [hne3, ↓reduceDIte, hd3, hm3] at h; exact h
          obtain ⟨hqs_n, hqs_d, hqs_s⟩ := phpOrPrefList_props n iFin (t + 1)
          have hqs_s' : AC02Formula.size.sumSize qs ≤ n := hqs_s
          obtain ⟨hPn, hPd, hPs⟩ := phpOrPref_props n hn iFin t
          have hPs' : P.size ≤ n + 1 := hPs
          have hqs_len : qs.length = t + 2 := phpOrPrefList_length n iFin ht1
          have hQs : (AC02Formula.orList qs).size ≤ n + 1 := by
            dsimp only [AC02Formula.size]; omega
          rcases hc_g with rfl | rfl | rfl
          · -- Clause 1: ¬(¬Q) ∨ ¬P
            rw [hsubst_cl2, hσ_g, hσ_A]
            by_cases ht0 : t = 0
            · subst ht0
              have hP0 : P = .var (phpVar n iFin ⟨0, by omega⟩) := rfl
              have hget0 : qs.getD 0 (.const false) = P := by
                rw [hP0]; exact phpOrPrefList_getD n iFin ht1 (Nat.zero_le _)
              obtain ⟨δ, hδ⟩ := ac0DeriveMemOr (cnf := phpCNF n) (maxSz := maxSz)
                P qs 0 (by omega) hget0 hqs_n hqs_d (by simp only [maxSz]; omega)
              exact ⟨δ, Nat.le_trans hδ (hBnd 10 (by omega))⟩
            · let ps := phpOrPrefList n iFin t
              have hPeq : P = .orList ps := by dsimp only [P, phpOrPref, ps]; simp [ht0]
              have hps_len : ps.length = t + 1 := phpOrPrefList_length n iFin (by omega)
              rw [hPeq]
              obtain ⟨δ, hδ⟩ := ac0DeriveTotConj1Or (cnf := phpCNF n) (maxSz := maxSz)
                ps qs (by omega)
                (fun k hk => by
                  rw [phpOrPrefList_getD n iFin ht1 (by omega),
                    phpOrPrefList_getD n iFin (by omega) (by omega)])
                hqs_n hqs_d (by rw [← hPeq]; simp only [maxSz]; omega)
              exact ⟨δ, Nat.le_trans hδ (hBnd (2 * ps.length + 9) (by omega))⟩
          · -- Clause 2: ¬(¬Q) ∨ ¬X
            rw [hsubst_cl2, hσ_g, hσ_B]
            have hgetX : qs.getD (t + 1) (.const false) = X :=
              phpOrPrefList_getD n iFin ht1 (Nat.le_refl _)
            obtain ⟨δ, hδ⟩ := ac0DeriveMemOr (cnf := phpCNF n) (maxSz := maxSz)
              X qs (t + 1) (by omega) hgetX hqs_n hqs_d (by
                have hXs : X.size = 1 := rfl; dsimp only [maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd 10 (by omega))⟩
          · -- Clause 3: ¬Q ∨ ¬(¬P) ∨ ¬(¬X)
            rw [hsubst_cl3, hσ_g, hσ_A, hσ_B]
            have hsplit : ∀ q ∈ qs,
                (q = P ∨ ∃ ps : List (AC02Formula ((n + 1) * n)), P = .orList ps ∧ q ∈ ps) ∨ q = X := by
              intro q hq
              obtain ⟨k, hk, hq_eq⟩ := List.mem_iff_getElem.mp hq
              have hqk : q = .var (phpVar n iFin ⟨k, by omega⟩) := by
                have h := phpOrPrefList_getD n iFin ht1 (by omega : k ≤ t + 1)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hq_eq] at h
                exact h
              by_cases hk_last : k = t + 1
              · right; subst hk_last; exact hqk
              · left
                by_cases ht0 : t = 0
                · left; have hk0 : k = 0 := by omega
                  subst ht0; subst hk0; exact hqk
                · right
                  refine ⟨phpOrPrefList n iFin t, by dsimp only [P, phpOrPref]; simp [ht0], ?_⟩
                  have hkt : k < (phpOrPrefList n iFin t).length := by
                    rw [phpOrPrefList_length n iFin (by omega)]; omega
                  have hgd := phpOrPrefList_getD n iFin (by omega) (by omega : k ≤ t)
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt, Option.getD_some] at hgd
                  rw [hqk, ← hgd]; exact List.getElem_mem hkt
            obtain ⟨δ, hδ⟩ := ac0DeriveTotConj3 (cnf := phpCNF n) (maxSz := maxSz)
              qs P X hPn rfl hPd (Nat.zero_le 1) hqs_n hqs_d hsplit
              (by have hXs : X.size = 1 := rfl; dsimp only [maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd (3 * qs.length + 14) (by omega))⟩
        · -- m = 4: .neg (iVal * B + 5 * t + 4)
          let prevIdx := iVal * phpTotBlockLen n + (5 * t + 4)
          have hprev_lt : prevIdx < pos := by dsimp only [prevIdx]; omega
          have hprevN : (n + 1) * n + prevIdx < N := by omega
          have heq_p : iVal * phpTotBlockLen n + 5 * t + 4 = prevIdx := by dsimp only [prevIdx]; omega
          have hge2 : ocBlk[r]'(by dsimp only [ocBlk]; rw [orChainGates_length]; exact hr_lt) =
              .neg prevIdx := by
            have h := hgate_eq; simp at h; rw [heq_p] at h; exact h
          rw [hget_g, hge2, gateClauses, hgenIdx, hvarTerm _ hposN false,
            hvarTerm _ hposN true, hrefTerm pos prevIdx hprev_lt hprevN false,
            hrefTerm pos prevIdx hprev_lt hprevN true] at hc_g
          simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
          let Q := phpOrPref n hn iFin (t + 1)
          have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = Q := by
            have h := hσ_r r hr_lt (hpos_eq ▸ hposN)
            simp only [hr_ne, ↓reduceDIte, ht_div, hm_mod] at h
            simpa only [← hpos_eq] using h
          have hσ_p : σ ⟨(n + 1) * n + prevIdx, hprevN⟩ = .neg Q := by
            have h := hσ_r (5 * t + 4) (by rw [hB_eq]; omega) hprevN
            have hne4 : 5 * t + 4 ≠ 0 := by omega
            have hd4 : (5 * t + 4 - 1) / 5 = t := by omega
            have hm4 : (5 * t + 4 - 1) % 5 = 3 := by omega
            simp only [hne4, ↓reduceDIte, hd4, hm4] at h; exact h
          obtain ⟨hQn, hQd, hQs⟩ := phpOrPref_props n hn iFin (t + 1)
          have hQs' : Q.size ≤ n + 1 := hQs
          rcases hc_g with rfl | rfl
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              (.neg Q) true hQn hQd (by simp only [AC02Formula.size, maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
          · rw [hsubst_cl2, hσ_g, hσ_p]
            obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
              Q true hQn hQd (by simp only [maxSz]; omega)
            exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
    · -- Injectivity gate block
      let rem := pos - (n + 1) * phpTotBlockLen n
      let k := rem / 4
      let r := rem % 4
      have hk : k < (phpInjPairs n).length := by omega
      have hr : r < 4 := Nat.mod_lt rem (by omega)
      have hpos_eq : pos = (n + 1) * phpTotBlockLen n + 4 * k + r := by omega
      let ps := phpInjPairs n
      let p := ps[k]'hk
      let I := clauseToAC02 (phpInjectivityClause n p.1 p.2.1 p.2.2)
      let iblk := phpInjBlockGates n p.1 p.2.1 p.2.2 ((n + 1) * phpTotBlockLen n + 4 * k)
      have hget_g : G.gates[pos]'hpos =
          iblk[r]'(by simp [iblk, phpInjBlockGates]; omega) := by
        have hge : (phpTotGatesPrefix n (n + 1)).length ≤ pos := by
          rw [phpTotGatesPrefix_length]; omega
        let injAll := phpInjGatesAux n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n)
        have h1 : G.gates[pos]'hpos =
            injAll[rem]'(by dsimp only [injAll]; rw [phpInjGatesAux_length]; omega) := by
          have hlen_p : (phpTotGatesPrefix n (n + 1)).length = (n + 1) * phpTotBlockLen n :=
            phpTotGatesPrefix_length n (n + 1)
          have hstep := List.getElem_append_right (as := phpTotGatesPrefix n (n + 1))
            (bs := injAll) (i := pos) (h₁ := hge) (h₂ := hpos)
          exact hstep.trans (by congr 1; dsimp only [rem]; rw [hlen_p])
        rw [h1]
        have h2 := phpInjGatesAux_getElem n ((n + 1) * phpTotBlockLen n) 0 (phpInjPairs n) k r hk hr
        have hdm : 4 * k + r = rem := by dsimp only [k, r]; exact Nat.div_add_mod rem 4
        simpa only [hdm, Nat.zero_add] using h2
      have hσ_inj : ∀ (r' : Nat) (hr' : r' < 4)
          (hidx' : (n + 1) * n + ((n + 1) * phpTotBlockLen n + 4 * k + r') < N),
          σ ⟨(n + 1) * n + ((n + 1) * phpTotBlockLen n + 4 * k + r'), hidx'⟩ =
            if r' = 0 then .var (phpVar n p.1 p.2.2)
            else if r' = 1 then .var (phpVar n p.2.1 p.2.2)
            else if r' = 2 then .neg I
            else I :=
        fun r' hr' hidx' => phpSubst_gate_inj n hn k r' hk hr' hidx'
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with hreq | hreq | hreq | hreq
      · -- r = 0: .input (phpVar n p.1 p.2.2).val
        let inp := (phpVar n p.1 p.2.2).val
        have hinp : inp < (n + 1) * n := (phpVar n p.1 p.2.2).isLt
        have hinpN : inp < N := by omega
        rw [hget_g] at hc_g; rw [hreq] at hpos_eq
        simp only [hreq, iblk, phpInjBlockGates, List.getElem_cons_zero, gateClauses, hgenIdx,
          hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
        rw [hgenIn (phpVar n p.1 p.2.2).val hinp, hvarTerm _ hinpN true, hvarTerm _ hinpN false] at hc_g
        simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
        have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .var (phpVar n p.1 p.2.2) := by
          have h := hσ_inj 0 (by omega) (hpos_eq ▸ hposN); simp only [↓reduceIte] at h; simpa only [← hpos_eq] using h
        have hσ_in : σ ⟨inp, hinpN⟩ = .var (phpVar n p.1 p.2.2) := by
          dsimp only [σ, phpSubst]; simp only [hinp, ↓reduceDIte]; rfl
        rcases hc_g with rfl | rfl
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n p.1 p.2.2)) false rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n p.1 p.2.2)) true rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
      · -- r = 1: .input (phpVar n p.2.1 p.2.2).val
        let inp := (phpVar n p.2.1 p.2.2).val
        have hinp : inp < (n + 1) * n := (phpVar n p.2.1 p.2.2).isLt
        have hinpN : inp < N := by omega
        rw [hget_g] at hc_g; rw [hreq] at hpos_eq
        simp only [hreq, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero,
          gateClauses, hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
        rw [hgenIn (phpVar n p.2.1 p.2.2).val hinp, hvarTerm _ hinpN true, hvarTerm _ hinpN false] at hc_g
        simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
        have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .var (phpVar n p.2.1 p.2.2) := by
          have h := hσ_inj 1 (by omega) (hpos_eq ▸ hposN)
          simp only [Nat.one_ne_zero, ↓reduceIte] at h; simpa only [← hpos_eq] using h
        have hσ_in : σ ⟨inp, hinpN⟩ = .var (phpVar n p.2.1 p.2.2) := by
          dsimp only [σ, phpSubst]; simp only [hinp, ↓reduceDIte]; rfl
        rcases hc_g with rfl | rfl
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n p.2.1 p.2.2)) false rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · rw [hsubst_cl2, hσ_g, hσ_in]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.var (phpVar n p.2.1 p.2.2)) true rfl (Nat.zero_le 1) (by simp [AC02Formula.size, maxSz])
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
      · -- r = 2: .conj off (off + 1)
        let off := (n + 1) * phpTotBlockLen n + 4 * k
        have h0_lt : off < pos := by dsimp only [off]; omega
        have h1_lt : off + 1 < pos := by dsimp only [off]; omega
        have h0N : (n + 1) * n + off < N := by omega
        have h1N : (n + 1) * n + (off + 1) < N := by omega
        rw [hget_g] at hc_g; rw [hreq] at hpos_eq
        simp only [hreq, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero, gateClauses,
          hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
        rw [hrefTerm pos off h0_lt h0N true, hrefTerm pos (off + 1) h1_lt h1N true,
          hrefTerm pos off h0_lt h0N false, hrefTerm pos (off + 1) h1_lt h1N false] at hc_g
        simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
        have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = .neg I := by
          have h := hσ_inj 2 (by omega) (hpos_eq ▸ hposN)
          simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
          simpa only [← hpos_eq] using h
        have hσ_0 : σ ⟨(n + 1) * n + off, h0N⟩ = .var (phpVar n p.1 p.2.2) := by
          have h := hσ_inj 0 (by omega) (by simpa only [Nat.add_zero] using h0N)
          simp only [↓reduceIte] at h; simpa only [Nat.add_zero] using h
        have hσ_1 : σ ⟨(n + 1) * n + (off + 1), h1N⟩ = .var (phpVar n p.2.1 p.2.2) := by
          have h := hσ_inj 1 (by omega) h1N; simp only [Nat.one_ne_zero, ↓reduceIte] at h; exact h
        rcases hc_g with rfl | rfl | rfl
        · rw [hsubst_cl2, hσ_g, hσ_0]
          obtain ⟨δ, hδ⟩ := ac0DeriveInjConj12 (cnf := phpCNF n) (maxSz := maxSz)
            (phpVar n p.1 p.2.2) (phpVar n p.2.1 p.2.2) false (by omega)
          exact ⟨δ, Nat.le_trans hδ (hBnd 9 (by omega))⟩
        · rw [hsubst_cl2, hσ_g, hσ_1]
          obtain ⟨δ, hδ⟩ := ac0DeriveInjConj12 (cnf := phpCNF n) (maxSz := maxSz)
            (phpVar n p.1 p.2.2) (phpVar n p.2.1 p.2.2) true (by omega)
          exact ⟨δ, Nat.le_trans hδ (hBnd 9 (by omega))⟩
        · rw [hsubst_cl3, hσ_g, hσ_0, hσ_1]
          obtain ⟨δ, hδ⟩ := ac0DeriveInjConj3 (cnf := phpCNF n) (maxSz := maxSz)
            (phpVar n p.1 p.2.2) (phpVar n p.2.1 p.2.2) (by omega)
          exact ⟨δ, Nat.le_trans hδ (hBnd 12 (by omega))⟩
      · -- r = 3: .neg (off + 2)
        let off2 := (n + 1) * phpTotBlockLen n + 4 * k + 2
        have h2_lt : off2 < pos := by dsimp only [off2]; omega
        have h2N : (n + 1) * n + off2 < N := by omega
        rw [hget_g] at hc_g; rw [hreq] at hpos_eq
        simp only [hreq, iblk, phpInjBlockGates, List.getElem_cons_succ, List.getElem_cons_zero, gateClauses,
          hgenIdx, hvarTerm _ hposN false, hvarTerm _ hposN true] at hc_g
        rw [hrefTerm pos off2 h2_lt h2N false, hrefTerm pos off2 h2_lt h2N true] at hc_g
        simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_g
        have hσ_g : σ ⟨(n + 1) * n + pos, hposN⟩ = I := by
          have h := hσ_inj 3 (by omega) (hpos_eq ▸ hposN); simp at h; simpa only [← hpos_eq] using h
        have hσ_2 : σ ⟨(n + 1) * n + off2, h2N⟩ = .neg I := by
          have h := hσ_inj 2 (by omega) h2N; simp at h; exact h
        rcases hc_g with rfl | rfl
        · rw [hsubst_cl2, hσ_g, hσ_2]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            (.neg I) true rfl
            (by simp [I, clauseToAC02, phpInjectivityClause, litToAC02, AC02Formula.depth,
              AC02Formula.depth.maxDepth])
            (by change 4 * (1 + (1 + (2 + (2 + 0)))) + 5 ≤ maxSz; omega)
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
        · rw [hsubst_cl2, hσ_g, hσ_2]
          obtain ⟨δ, hδ⟩ := ac0DeriveEM2 (cnf := phpCNF n) (maxSz := maxSz)
            I true rfl
            (by simp [I, clauseToAC02, phpInjectivityClause, litToAC02, AC02Formula.depth,
              AC02Formula.depth.maxDepth])
            (by change 4 * (1 + (2 + (2 + 0))) + 5 ≤ maxSz; omega)
          exact ⟨δ, Nat.le_trans hδ (hBnd 7 (by omega))⟩
  · -- Output clauses: unit clauses for totality and injectivity
    obtain ⟨t, ht, hcl_t⟩ :=
      outClauses_mem_split G (constStudent (phpTargetWord n)) 0 G.outputs 0 hout_mem
    have hlu : lookup (phpTargetWord n) (0 + t) = true := by
      rw [Nat.zero_add, lookup_eq_getElem (by simp [phpTargetWord]; exact ht)]
      simp [phpTargetWord]
    have hwf := phpGenCircuit_wf (by omega : 1 ≤ n)
    have hout_lt : G.outputs[t]'ht < G.gates.length := hwf.2 (G.outputs[t]'ht) (List.getElem_mem ht)
    have houtN : (n + 1) * n + G.outputs[t]'ht < N := by dsimp only [N]; rw [hgin]; omega
    rcases hcl_t with hc_f | hc_t
    · dsimp only [constStudent, wireTerm] at hc_f
      rw [hlu] at hc_f
      simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_f
    · rw [hrefTerm G.gates.length (G.outputs[t]'ht) hout_lt houtN true] at hc_t
      dsimp only [constStudent, wireTerm] at hc_t
      rw [hlu] at hc_t
      simp [BoundedDepthFregeAndInterpolation.termsToClauses] at hc_t
      subst hc_t
      rw [hsubst_cl1]
      by_cases ht_tot : t < n + 1
      · have hog : G.outputs[t]'ht = t * phpTotBlockLen n + (phpTotBlockLen n - 1) := by
          have hltL : t < ((List.range (n + 1)).map
              (fun j => j * phpTotBlockLen n + (phpTotBlockLen n - 1))).length := by simp [ht_tot]
          simp only [G, phpGenCircuit, List.getElem_append_left hltL, List.getElem_map,
            List.getElem_range]
        let iFin : Fin (n + 1) := ⟨t, ht_tot⟩
        have hBpos : 0 < phpTotBlockLen n := by unfold phpTotBlockLen; omega
        have hσ_out : σ ⟨(n + 1) * n + G.outputs[t]'ht, houtN⟩ =
            clauseToAC02 (phpTotalityClause n iFin) := by
          have h := phpSubst_gate_tot n hn iFin (phpTotBlockLen n - 1) (by omega)
            (by rw [← hog]; exact houtN)
          have hne0 : phpTotBlockLen n - 1 ≠ 0 := by unfold phpTotBlockLen; omega
          have hd : (phpTotBlockLen n - 1 - 1) / 5 = n - 2 := by unfold phpTotBlockLen; omega
          have hm : (phpTotBlockLen n - 1 - 1) % 5 = 4 := by unfold phpTotBlockLen; omega
          simp only [hne0, ↓reduceDIte, hd, hm] at h
          have hn1 : n - 2 + 1 = n - 1 := by omega
          rw [hn1, phpOrPref_full_eq_totality n hn iFin] at h
          have hfin : (⟨(n + 1) * n + G.outputs[t]'ht, houtN⟩ : Fin N) =
              ⟨(n + 1) * n + (t * phpTotBlockLen n + (phpTotBlockLen n - 1)),
                by rw [← hog]; exact houtN⟩ := Fin.ext (by dsimp only; rw [hog])
          rw [hfin]; exact h
        rw [hσ_out]
        have hmem_tot : phpTotalityClause n iFin ∈ phpCNF n :=
          List.mem_append_left _ (List.mem_map.mpr ⟨iFin, List.mem_finRange iFin, rfl⟩)
        have hsz_tot : (clauseToAC02 (phpTotalityClause n iFin)).size + 2 ≤ maxSz := by
          rw [← phpOrPref_full_eq_totality n hn iFin]
          have h := (phpOrPref_props n hn iFin (n - 1)).2.2
          dsimp only [maxSz]; omega
        obtain ⟨δ, hδ⟩ := ac0DeriveUnitHyp (phpTotalityClause n iFin) hmem_tot hsz_tot
        exact ⟨δ, Nat.le_trans hδ (hBnd 2 (by omega))⟩
      · let k := t - (n + 1)
        have hk : k < (phpInjPairs n).length := by
          rw [phpGenCircuit_outputs_length] at ht; omega
        have hog : G.outputs[t]'ht = (n + 1) * phpTotBlockLen n + 4 * k + 3 := by
          have hgeL : ((List.range (n + 1)).map
              (fun j => j * phpTotBlockLen n + (phpTotBlockLen n - 1))).length ≤ t := by
            simp; omega
          simp only [G, phpGenCircuit, List.getElem_append_right hgeL, List.getElem_map,
            List.getElem_range, List.length_map, List.length_range]
          simp [k]
        let ps := phpInjPairs n
        let p := ps[k]'hk
        have hσ_out : σ ⟨(n + 1) * n + G.outputs[t]'ht, houtN⟩ =
            clauseToAC02 (phpInjectivityClause n p.1 p.2.1 p.2.2) := by
          have h := phpSubst_gate_inj n hn k 3 hk (by omega) (by rw [← hog]; exact houtN)
          simp at h; simpa only [← hog] using h
        rw [hσ_out]
        have hlt12 : p.1.val < p.2.1.val := (mem_phpInjPairs_iff n p.1 p.2.1 p.2.2).mp
          (by dsimp only [p]; exact List.getElem_mem hk)
        have hmem_inj : phpInjectivityClause n p.1 p.2.1 p.2.2 ∈ phpCNF n := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨p.1, List.mem_finRange _, List.mem_flatMap.mpr
            ⟨p.2.1, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt12⟩,
              List.mem_map.mpr ⟨p.2.2, List.mem_finRange _, rfl⟩⟩⟩
        have hsz_inj : (clauseToAC02 (phpInjectivityClause n p.1 p.2.1 p.2.2)).size + 2 ≤ maxSz := by
          change 1 + (2 + (2 + 0)) + 2 ≤ maxSz; omega
        obtain ⟨δ, hδ⟩ := ac0DeriveUnitHyp (phpInjectivityClause n p.1 p.2.1 p.2.2) hmem_inj hsz_inj
        exact ⟨δ, Nat.le_trans hδ (hBnd 2 (by omega))⟩

/-- **Theorem 2B — Exponential Constant-Depth `AC⁰`-Frege Lower Bound on the `PHP`-Gadget
Generator (`php_gadget_generator_ac0_frege_exp_lower_bound`):**
for every fixed depth `d`, setting `d' := max (d + 1) 2`, `E := 5 ^ (d' + 2)`, and `N₀ := 4 ^ E`,
every `n ≥ N₀` and every depth-`d` pure `AC⁰`-Frege refutation `π` of
`tauCNF (phpGenCircuit n) (phpTargetWord n)` satisfies
`2 ^ (natRoot E n) ≤ 40 * (n + 10) ^ 2 * π.symbolSize` (with `4 ≤ natRoot E n`). -/
theorem php_gadget_generator_ac0_frege_exp_lower_bound (d : Nat) :
    let d' := max (d + 1) 2
    let E := 5 ^ (d' + 2)
    let N₀ := 4 ^ E
    ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : AC0FregeRefutation (tauCNF (phpGenCircuit n) (phpTargetWord n)) d),
        4 ≤ natRoot E n ∧
        2 ^ (natRoot E n) ≤ 40 * (n + 10) ^ 2 * π.symbolSize := by
  intro d' E N₀ n hn π
  have hEpos : 1 ≤ E := Nat.pow_pos (by omega)
  have hn2 : 2 ≤ n := by
    have h4 : 4 ≤ N₀ := by
      calc 4 = 4 ^ 1 := rfl
        _ ≤ 4 ^ E := Nat.pow_le_pow_right (by omega) hEpos
    omega
  obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst (phpSubst n hn2)
    (fun v => (phpSubst_props n hn2 v).1)
    (fun v => (phpSubst_props n hn2 v).2.1)
    (fun v => (phpSubst_props n hn2 v).2.2)
    (by omega)
    (fun c hc => phpSubst_tauCNF_hyp n hn2 c hc)
    π
  have hmax : max (n + 5) (40 * (n + 10) ^ 2) = 40 * (n + 10) ^ 2 :=
    Nat.max_eq_right (by nlinarith)
  rw [hmax] at hπ'
  obtain ⟨hr4, hlb⟩ := ac0_frege_php_exponential_lower_bound d' n hn π'
  exact ⟨hr4, Nat.le_trans hlb hπ'⟩

/-- **Theorem 2C — `phpPCGen` Defeats Constant-Depth `AC⁰`-Frege
(`phpPCGen_not_polyBoundedOn_ac0Frege`):**
for every fixed depth `d`, the stretching `PHP`-gadget generator `phpPCGen` is not polynomially
bounded for `ac0PKFregeSystem d`, witnessing unconditionally `¬ PolyBoundedSystem (ac0PKFregeSystem d)`. -/
theorem phpPCGen_not_polyBoundedOn_ac0Frege (d : Nat) :
    ¬ PolyBoundedOn (ac0PKFregeSystem d) phpPCGen ∧ ¬ PolyBoundedSystem (ac0PKFregeSystem d) := by
  have hnot : ¬ PolyBoundedOn (ac0PKFregeSystem d) phpPCGen := by
    rintro ⟨C, k, hpoly⟩
    let d' := max (d + 1) 2
    let C' := 360 * C * 13 ^ k
    obtain ⟨m, hm2, hlb⟩ := ac0_frege_php_superpoly_lower_bound d' (3 * k + 2) C'
    have hm_eq : (m - 2) + 2 = m := by omega
    have hav : IsAvoidSolution (phpPCGen.circ (m - 2)) (phpTargetWord m) := by
      show IsAvoidSolution (phpGenCircuit ((m - 2) + 2)) (phpTargetWord m)
      rw [hm_eq]; exact phpTargetWord_isAvoidSolution (by omega)
    obtain ⟨π, hπ⟩ := hpoly (m - 2) (phpTargetWord m) hav
    have hπ_cast : ∃ π₀ : AC0FregeRefutation (tauCNF (phpGenCircuit m) (phpTargetWord m)) d,
        π₀.symbolSize ≤ C * (phpPCGen.tauSize (m - 2) + 1) ^ k := by
      have hcirc : phpPCGen.circ (m - 2) = phpGenCircuit m := by
        show phpGenCircuit ((m - 2) + 2) = phpGenCircuit m; rw [hm_eq]
      revert π hπ
      rw [hcirc]
      intro π hπ; exact ⟨π, hπ⟩
    obtain ⟨π₀, hπ₀⟩ := hπ_cast
    obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst (phpSubst m hm2)
      (fun v => (phpSubst_props m hm2 v).1)
      (fun v => (phpSubst_props m hm2 v).2.1)
      (fun v => (phpSubst_props m hm2 v).2.2)
      (by omega)
      (fun c hc => phpSubst_tauCNF_hyp m hm2 c hc)
      π₀
    have hmax : max (m + 5) (40 * (m + 10) ^ 2) = 40 * (m + 10) ^ 2 :=
      Nat.max_eq_right (by nlinarith)
    rw [hmax] at hπ'
    have hts : phpPCGen.tauSize (m - 2) + 1 ≤ 13 * (m + 2) ^ 3 := by
      have h1 := phpPCGen_tauSize_le (m - 2)
      have h2 : m - 2 + 3 = m + 1 := by omega
      rw [h2] at h1
      have h3 : (m + 1) ^ 3 ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hpos : 1 ≤ (m + 2) ^ 3 := Nat.pow_pos (by omega)
      omega
    have h40 : 40 * (m + 10) ^ 2 ≤ 360 * (m + 2) ^ 2 := by nlinarith
    have hpow : (phpPCGen.tauSize (m - 2) + 1) ^ k ≤ 13 ^ k * (m + 2) ^ (3 * k) := by
      calc (phpPCGen.tauSize (m - 2) + 1) ^ k
          ≤ (13 * (m + 2) ^ 3) ^ k := Nat.pow_le_pow_left hts k
        _ = 13 ^ k * ((m + 2) ^ 3) ^ k := Nat.mul_pow _ _ _
        _ = 13 ^ k * (m + 2) ^ (3 * k) := by rw [← Nat.pow_mul]
    have hle : π'.symbolSize ≤ C' * (m + 2) ^ (3 * k + 2) := by
      calc π'.symbolSize
          ≤ 40 * (m + 10) ^ 2 * π₀.symbolSize := hπ'
        _ ≤ 360 * (m + 2) ^ 2 * (C * (phpPCGen.tauSize (m - 2) + 1) ^ k) :=
            Nat.mul_le_mul h40 hπ₀
        _ ≤ 360 * (m + 2) ^ 2 * (C * (13 ^ k * (m + 2) ^ (3 * k))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hpow)
        _ = 360 * C * 13 ^ k * ((m + 2) ^ (3 * k) * (m + 2) ^ 2) := by ring
        _ = C' * (m + 2) ^ (3 * k + 2) := by rw [← Nat.pow_add]
    exact absurd (hlb π') (Nat.not_lt.mpr hle)
  refine ⟨hnot, fun hsys => hnot ?_⟩
  obtain ⟨c, k, hsys⟩ := hsys
  refine ⟨c * 5 ^ k, k, fun n b hb => ?_⟩
  have hunsat : (tauCNF (phpPCGen.circ n) b).Unsatisfiable :=
    (tauCNF_unsat_iff_avoid (phpPCGen.circ n) hb.1).mpr hb
  obtain ⟨π, hπ⟩ := hsys _ (tauCNF (phpPCGen.circ n) b) hunsat
  have hlen : (tauCNF (phpPCGen.circ n) b).length ≤ 3 * (phpPCGen.tauSize n + 1) := by
    have h := tauCNF_length_le (phpPCGen.circ n) b
    dsimp only [PCGen.tauSize]
    omega
  have h1 : (phpPCGen.circ n).inLen + (phpPCGen.circ n).gates.length +
      (tauCNF (phpPCGen.circ n) b).length + 1 ≤ 5 * (phpPCGen.tauSize n + 1) := by
    dsimp only [PCGen.tauSize] at hlen ⊢; omega
  have h2 : ((phpPCGen.circ n).inLen + (phpPCGen.circ n).gates.length +
      (tauCNF (phpPCGen.circ n) b).length + 1) ^ k ≤
      5 ^ k * (phpPCGen.tauSize n + 1) ^ k := by
    calc ((phpPCGen.circ n).inLen + (phpPCGen.circ n).gates.length +
          (tauCNF (phpPCGen.circ n) b).length + 1) ^ k
        ≤ (5 * (phpPCGen.tauSize n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 5 ^ k * (phpPCGen.tauSize n + 1) ^ k := Nat.mul_pow _ _ _
  refine ⟨π, ?_⟩
  calc (ac0PKFregeSystem d).size π
      ≤ c * ((phpPCGen.circ n).inLen + (phpPCGen.circ n).gates.length +
          (tauCNF (phpPCGen.circ n) b).length + 1) ^ k := hπ
    _ ≤ c * (5 ^ k * (phpPCGen.tauSize n + 1) ^ k) := Nat.mul_le_mul_left c h2
    _ = c * 5 ^ k * (phpPCGen.tauSize n + 1) ^ k := (Nat.mul_assoc _ _ _).symm

end PNP.ABSRWGenerator
