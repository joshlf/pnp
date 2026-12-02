/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KristiansenNigglMuZeroSoundness

/-!
# Completeness of Kristiansen–Niggl `μ = 0` (`FP`) Stack Programs

This module proves the completeness direction and exact characterization of Kristiansen & Niggl
(*Theoretical Computer Science* 318(1–2):139–161, 2004, `doi:10.1016/j.tcs.2003.10.016`) for
imperative stack programs with garland measure `μ = 0`:

1. **Loop-Free & Strict-DAG `μ = 0` Certificates (`Section 1`):**
   Defines `IsStrictDAGMat` and `isLoopFree` on `StackStmt n`, showing both force
   `hasBranchingCycle = false` and `garlandMeasure = 0` (`garlandMeasure_loop_of_isLoopFree`,
   `garlandMeasure_loop_of_strictDAG`).
2. **Polynomial-Clock `BinaryMachine` → `StackStmt` Compiler (`Section 2`):**
   Compiles any `BinaryMachine.Program` `p` clocked at `c * (|x| + 1) ^ d` transitions into a
   `StackStmt (13 + d)` program `bmToStackStmt p c d` with `garlandMeasure = 0`, simulating
   `BinaryMachine.boundedRun` via unary state dispatch and dual tag/value tape stacks.
3. **Completeness & Exact Characterization (`Section 3`):**
   Derives `bmPolyTimeFn_implies_inStackMuZero` (`BMPolyTimeFn f → InStackMuZero f`) and
   `kristiansen_niggl_muZero_iff_bmPolyTimeFn` (`InStackMuZero f ↔ BMPolyTimeFn f`).
-/

set_option autoImplicit false

namespace PNP.KristiansenNigglCompleteness

open PNP.BinaryMachine
open PNP.ImperativeStackPrograms
open PNP.HeytingFPBinaryBridge
open PNP.KristiansenNigglSoundness

/-! ## Section 1: Loop-Free and Strict-DAG `μ = 0` Certificates -/

/-- Strict upper-triangularity with non-`∞` diagonal on a `DFMatrix n`:
every diagonal entry differs from `.inf` and every nonzero edge moves weakly forward in `Fin n`. -/
def IsStrictDAGMat {n : Nat} (M : DFMatrix n) : Prop :=
  (∀ i : Fin n, M i i ≠ .inf) ∧ (∀ i j : Fin n, M i j ≠ .zero → i.val ≤ j.val)

private theorem isStrictDAGMat_dfPath_le {n : Nat} {M : DFMatrix n} (h : IsStrictDAGMat M) :
    ∀ {u v : Fin n}, DFPath M u v → u.val ≤ v.val
  | _, _, .single huv => h.2 _ _ huv
  | _, _, .step q hkv => Nat.le_trans (isStrictDAGMat_dfPath_le h q) (h.2 _ _ hkv)

/-- A strict-DAG matrix has no branching or `∞`-weighted cycle (`hasBranchingCycle M = false`). -/
theorem hasBranchingCycle_false_of_isStrictDAGMat {n : Nat} {M : DFMatrix n}
    (h : IsStrictDAGMat M) : hasBranchingCycle M = false := by
  by_contra hbt
  have htrue : hasBranchingCycle M = true := by cases hc : hasBranchingCycle M <;> simp_all
  rcases (hasBranchingCycle_iff M).mp htrue with
    ⟨u, v, huv, hvu⟩ | ⟨u, v₁, v₂, hne, hv₁, hv₂, hr₁, hr₂⟩
  · obtain ⟨p⟩ := (reachMat_iff_dfPath M v u).mp hvu
    have h1 : u.val ≤ v.val := h.2 u v (by simp [huv])
    have h2 : v.val ≤ u.val := isStrictDAGMat_dfPath_le h p
    have heq : u = v := Fin.ext (by omega)
    subst heq
    exact h.1 u huv
  · obtain ⟨p₁⟩ := (reachMat_iff_dfPath M v₁ u).mp hr₁
    obtain ⟨p₂⟩ := (reachMat_iff_dfPath M v₂ u).mp hr₂
    have h1 : u.val ≤ v₁.val := h.2 u v₁ hv₁
    have h1' : v₁.val ≤ u.val := isStrictDAGMat_dfPath_le h p₁
    have h2 : u.val ≤ v₂.val := h.2 u v₂ hv₂
    have h2' : v₂.val ≤ u.val := isStrictDAGMat_dfPath_le h p₂
    exact hne (Fin.ext (by omega))

private theorem isStrictDAGMat_id {n : Nat} : IsStrictDAGMat (idMatrix (n := n)) := by
  refine ⟨fun i => by simp [idMatrix], fun i j hij => ?_⟩
  by_cases h : i = j
  · subst h; exact le_rfl
  · simp [idMatrix, h] at hij

private theorem isStrictDAGMat_nil {n : Nat} (r : Fin n) : IsStrictDAGMat (nilMatrix r) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases h : i = r <;> simp [nilMatrix, h]
  · by_cases hi : i = j <;> by_cases hj : j = r <;> simp_all [nilMatrix]

private theorem isStrictDAGMat_matJoin {n : Nat} {A B : DFMatrix n}
    (hA : IsStrictDAGMat A) (hB : IsStrictDAGMat B) : IsStrictDAGMat (matJoin A B) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have ha := hA.1 i
    have hb := hB.1 i
    change DFWeight.join (A i i) (B i i) ≠ .inf
    cases ha_v : A i i <;> cases hb_v : B i i <;> simp_all [DFWeight.join]
  · change DFWeight.join (A i j) (B i j) ≠ .zero at hij
    by_cases ha : A i j = .zero
    · have hb : B i j ≠ .zero := by
        intro hb0
        apply hij
        simp [DFWeight.join, ha, hb0]
      exact hB.2 i j hb
    · exact hA.2 i j ha

private theorem sumWeights_ne_zero_exists {α : Type} (xs : List α) (f : α → DFWeight)
    (h : sumWeights (xs.map f) ≠ .zero) : ∃ x ∈ xs, f x ≠ .zero := by
  induction xs with
  | nil => simp [sumWeights] at h
  | cons x xs ih =>
      simp only [List.map_cons, sumWeights] at h
      by_cases hx : f x = .zero
      · rw [hx, DFWeight.zero_add] at h
        rcases ih h with ⟨y, hy, hfy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
      · exact ⟨x, List.mem_cons_self, hx⟩

private theorem sumWeights_eq_zero_of_all {α : Type} (xs : List α) (f : α → DFWeight)
    (h : ∀ x ∈ xs, f x = .zero) : sumWeights (xs.map f) = .zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumWeights, h x List.mem_cons_self, DFWeight.zero_add]
      exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem sumWeights_eq_single {α : Type} (xs : List α) (hnd : xs.Nodup)
    (f : α → DFWeight) (i : α) (hi : i ∈ xs) (hzero : ∀ x ∈ xs, x ≠ i → f x = .zero) :
    sumWeights (xs.map f) = f i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, sumWeights]
      by_cases hxi : x = i
      · subst hxi
        have hz : sumWeights (xs.map f) = .zero :=
          sumWeights_eq_zero_of_all xs f fun y hy =>
            hzero y (List.mem_cons_of_mem x hy) (fun heq => by subst heq; exact hnd.1 hy)
        rw [hz, DFWeight.add_zero]
      · have hi' : i ∈ xs := by
          rcases List.mem_cons.mp hi with h1 | h2
          · exact absurd h1.symm hxi
          · exact h2
        rw [hzero x List.mem_cons_self hxi, DFWeight.zero_add]
        exact ih hnd.2 hi' fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne

private theorem isStrictDAGMat_matMul {n : Nat} {A B : DFMatrix n}
    (hA : IsStrictDAGMat A) (hB : IsStrictDAGMat B) : IsStrictDAGMat (matMul A B) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hsing : matMul A B i i = DFWeight.mul (A i i) (B i i) := by
      unfold matMul
      exact sumWeights_eq_single (List.finRange n) (List.nodup_finRange n)
        (fun k => DFWeight.mul (A i k) (B k i)) i (List.mem_finRange i) fun k _ hki => by
          by_cases ha0 : A i k = .zero
          · simp [ha0]
          · by_cases hb0 : B k i = .zero
            · simp [hb0]
            · have h1 := hA.2 i k ha0
              have h2 := hB.2 k i hb0
              exact absurd (Fin.ext (by omega)) hki
    rw [hsing]
    have ha := hA.1 i
    have hb := hB.1 i
    cases ha_v : A i i <;> cases hb_v : B i i <;> simp_all [DFWeight.mul]
  · rcases sumWeights_ne_zero_exists (List.finRange n)
      (fun k => DFWeight.mul (A i k) (B k j)) hij with ⟨k, _, hk⟩
    have ha0 : A i k ≠ .zero := by
      intro h0; simp [h0, DFWeight.mul] at hk
    have hb0 : B k j ≠ .zero := by
      intro h0; simp [h0, DFWeight.mul] at hk
    exact Nat.le_trans (hA.2 i k ha0) (hB.2 k j hb0)

/-- Syntactic predicate testing whether a `StackStmt n` contains no `loop` constructor. -/
def isLoopFree {n : Nat} : StackStmt n → Bool
  | .nop | .nil _ | .push _ _ | .pop _ => true
  | .seq p₁ p₂ => isLoopFree p₁ && isLoopFree p₂
  | .ifTop _ pE p₀ p₁ => isLoopFree pE && isLoopFree p₀ && isLoopFree p₁
  | .loop _ _ => false

/-- Every loop-free statement has `IsStrictDAGMat (dfAnalyze P).mat` and `garlandMeasure P = 0`. -/
theorem isStrictDAGMat_and_muZero_of_isLoopFree {n : Nat} {P : StackStmt n}
    (h : isLoopFree P = true) :
    IsStrictDAGMat (dfAnalyze P).mat ∧ garlandMeasure P = 0 := by
  induction P with
  | nop => exact ⟨isStrictDAGMat_id, rfl⟩
  | nil r => exact ⟨isStrictDAGMat_nil r, rfl⟩
  | push _ _ => exact ⟨isStrictDAGMat_id, rfl⟩
  | pop _ => exact ⟨isStrictDAGMat_id, rfl⟩
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [isLoopFree, Bool.and_eq_true] at h
      obtain ⟨hd₁, hg₁⟩ := ih₁ h.1
      obtain ⟨hd₂, hg₂⟩ := ih₂ h.2
      exact ⟨isStrictDAGMat_matMul hd₁ hd₂, by simp [garlandMeasure, hg₁, hg₂]⟩
  | ifTop _ pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [isLoopFree, Bool.and_eq_true] at h
      obtain ⟨hdE, hgE⟩ := ihE h.1.1
      obtain ⟨hd₀, hg₀⟩ := ih₀ h.1.2
      obtain ⟨hd₁, hg₁⟩ := ih₁ h.2
      exact ⟨isStrictDAGMat_matJoin hdE (isStrictDAGMat_matJoin hd₀ hd₁),
        by simp [garlandMeasure, hgE, hg₀, hg₁]⟩
  | loop _ _ => simp [isLoopFree] at h

/-- Any single `loop r body` whose body is loop-free has `garlandMeasure = 0`. -/
theorem garlandMeasure_loop_of_isLoopFree {n : Nat} (r : Fin n) {body : StackStmt n}
    (h : isLoopFree body = true) : garlandMeasure (.loop r body) = 0 := by
  obtain ⟨hd, hg⟩ := isStrictDAGMat_and_muZero_of_isLoopFree h
  have hbc := hasBranchingCycle_false_of_isStrictDAGMat hd
  simp [garlandMeasure, hbc, hg]

private theorem reachMat_idMatrix {n : Nat} (i j : Fin n) :
    reachMat (idMatrix (n := n)) i j = (i == j) := by
  by_cases hij : i = j
  · subst hij
    have h1 : (idMatrix (n := n)) i i ≠ .zero := by simp [idMatrix]
    simpa using reachMat_of_ne_zero h1
  · have hnot : reachMat (idMatrix (n := n)) i j = false := by
      cases hr : reachMat (idMatrix (n := n)) i j with
      | false => rfl
      | true =>
          obtain ⟨p⟩ := (reachMat_iff_dfPath (idMatrix (n := n)) i j).mp hr
          have hle : ∀ {u v : Fin n}, DFPath (idMatrix (n := n)) u v → u = v := by
            intro u v q
            induction q with
            | single huv => by_contra hne; simp [idMatrix, hne] at huv
            | step _ hkv ih =>
                rw [ih]
                by_contra hne
                simp [idMatrix, hne] at hkv
          exact absurd (hle p) hij
    simp [hij, hnot]

/-- A nested unary product loop `loop r1 (loop r2 (push r3 true))` with `r2.val < r3.val` has
`garlandMeasure = 0`. -/
theorem garlandMeasure_nested_push_loop {n : Nat} (r1 r2 r3 : Fin n) (hlt : r2.val < r3.val) :
    garlandMeasure (.loop r1 (.loop r2 (.push r3 true))) = 0 := by
  have hne : r2 ≠ r3 := fun h => by subst h; omega
  have hscc_all : ∀ k : Fin n, isSingletonSCC (idMatrix (n := n)) k = true := by
    intro k
    unfold isSingletonSCC
    rw [List.all_eq_true]
    intro u _
    by_cases huk : u = k
    · simp [huk]
    · simp [reachMat_idMatrix, huk]
  have hbc : hasBranchingCycle (idMatrix (n := n)) = false :=
    hasBranchingCycle_false_of_isStrictDAGMat isStrictDAGMat_id
  have hinner_dag : IsStrictDAGMat (dfAnalyze (.loop r2 (.push r3 true))).mat := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [dfAnalyze, loopDFAnalysis, hbc, Bool.false_eq_true, ↓reduceIte, hscc_all]
      have hndep : hasDepOnEarlierOrConst (idMatrix (n := n)) (fun j => j == r3) r2 = false := by
        unfold hasDepOnEarlierOrConst cReach
        simp only [Bool.or_eq_false_iff]
        refine ⟨⟨by simp [hne], ?_⟩, ?_⟩
        · rw [List.any_eq_false]
          intro m _ hmc
          simp only [Bool.and_eq_true, beq_iff_eq] at hmc
          rw [reachMat_idMatrix] at hmc
          simp only [beq_iff_eq] at hmc
          exact hne (hmc.1.symm.trans hmc.2).symm
        · rw [List.any_eq_false]
          intro u _ huc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at huc
          rw [reachMat_idMatrix] at huc
          simp only [beq_iff_eq] at huc
          exact huc.1 huc.2
      by_cases hir : i = r2 <;> simp [hir, hndep]
    · simp only [dfAnalyze, loopDFAnalysis, hbc, Bool.false_eq_true, ↓reduceIte, hscc_all] at hij
      by_cases hij_eq : i = j
      · subst hij_eq; exact le_rfl
      · have hne_b : (i == j) = false := beq_false_of_ne hij_eq
        simp only [hne_b, reachMat_idMatrix, Bool.false_or] at hij
        by_cases hcond : (i == r2 && hasDepOnEarlierOrConst idMatrix (fun x => x == r3) j) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hi : i = r2 := hcond.1
          have hdep : hasDepOnEarlierOrConst (idMatrix (n := n)) (fun x => x == r3) j = true := hcond.2
          have hj : j = r3 := by
            unfold hasDepOnEarlierOrConst cReach at hdep
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
              beq_iff_eq, bne_iff_ne, ne_eq, true_and] at hdep
            rcases hdep with (h0 | ⟨m, hm, hr⟩) | ⟨u, hu, hr⟩
            · exact h0
            · rw [reachMat_idMatrix] at hr; simp only [beq_iff_eq] at hr; exact (hm.symm.trans hr).symm
            · rw [reachMat_idMatrix] at hr; simp only [beq_iff_eq] at hr; exact absurd hr hu
          subst hi hj
          omega
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hij
          exact absurd rfl hij
  have hbc1 : hasBranchingCycle (dfAnalyze (.loop r2 (.push r3 true))).mat = false :=
    hasBranchingCycle_false_of_isStrictDAGMat hinner_dag
  have hbc0 : hasBranchingCycle (dfAnalyze (.push r3 true : StackStmt n)).mat = false :=
    hasBranchingCycle_false_of_isStrictDAGMat isStrictDAGMat_id
  simp [garlandMeasure, hbc1, hbc0]

/-! ## Section 2: Compiling Clocked `BinaryMachine` Transducers to `StackStmt` -/

section TransducerCompiler

/-- Auxiliary register index bound `12 + d`, so `numRegs d = auxRegs d + 1`. -/
abbrev auxRegs (d : Nat) : Nat := 12 + d

/-- Number of registers allocated for simulating a degree-`d` polynomial-time `BinaryMachine`:
`0..10` hold I/O, input-length counter, unary state, dual tape stacks, and output accumulator;
`11..11+d` hold powers `(|x|+1)^k`; `12+d` holds the step clock `c * (|x|+1)^d`. -/
abbrev numRegs (d : Nat) : Nat := auxRegs d + 1

/-- Register `0`: input word `x` initially and output word `f x` at termination. -/
abbrev rIO (d : Nat) : Fin (numRegs d) := ⟨0, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `1`: scratch register for reversing the input word. -/
abbrev rTmp (d : Nat) : Fin (numRegs d) := ⟨1, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `2`: unary `[true; |x| + 1]`. -/
abbrev rLen1 (d : Nat) : Fin (numRegs d) := ⟨2, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `3`: unary encoding `List.replicate q true` of transducer control state `q`. -/
abbrev rQ (d : Nat) : Fin (numRegs d) := ⟨3, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `4`: current head symbol tag (`[]` for blank `none`, `[true]` for `some b`). -/
abbrev rHTag (d : Nat) : Fin (numRegs d) := ⟨4, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `5`: current head symbol bit (`[]` for blank `none`, `[b]` for `some b`). -/
abbrev rHVal (d : Nat) : Fin (numRegs d) := ⟨5, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `6`: left tape tag stack (`L.map Option.isSome`). -/
abbrev rLTag (d : Nat) : Fin (numRegs d) := ⟨6, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `7`: left tape bit stack (`L.filterMap id`). -/
abbrev rLVal (d : Nat) : Fin (numRegs d) := ⟨7, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `8`: right tape tag stack (`R.map Option.isSome`). -/
abbrev rRTag (d : Nat) : Fin (numRegs d) := ⟨8, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `9`: right tape bit stack (`R.filterMap id`). -/
abbrev rRVal (d : Nat) : Fin (numRegs d) := ⟨9, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `10`: reversed output accumulator used when scanning `(H, R)`. -/
abbrev rOutRev (d : Nat) : Fin (numRegs d) := ⟨10, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `11 + k`: unary `[true; (|x| + 1)^k]` for `k : Fin (d + 1)`. -/
abbrev rPow (d : Nat) (k : Fin (d + 1)) : Fin (numRegs d) :=
  ⟨11 + k.val, by dsimp [numRegs, auxRegs]; omega⟩

/-- Register `12 + d`: unary clock `[true; c * (|x| + 1)^d]`. -/
abbrev rClk (d : Nat) : Fin (numRegs d) := ⟨12 + d, by dsimp [numRegs, auxRegs]; omega⟩

/-- Tag encoding of a single head symbol (`none ↦ []`, `some _ ↦ [true]`). -/
def headTag : BinaryMachine.Symbol → Word
  | none => []
  | some _ => [true]

/-- Value encoding of a single head symbol (`none ↦ []`, `some b ↦ [b]`). -/
def headVal : BinaryMachine.Symbol → Word
  | none => []
  | some b => [b]

/-- Tape-stack invariant relating a `BinaryMachine.TapeData` triple `(L, H, R)` to the six tape
registers `(rHTag, rHVal, rLTag, rLVal, rRTag, rRVal)`. -/
structure EncodesTape (d : Nat) (t : BinaryMachine.TapeData) (s : StackState (numRegs d)) : Prop where
  -- Head symbol tag matches `headTag t.2.1`.
  hTag : s (rHTag d) = headTag t.2.1
  -- Head symbol bit matches `headVal t.2.1`.
  hVal : s (rHVal d) = headVal t.2.1
  -- Left tape presence tags match `t.1.map Option.isSome`.
  lTag : s (rLTag d) = t.1.map Option.isSome
  -- Left tape bits match `t.1.filterMap id`.
  lVal : s (rLVal d) = t.1.filterMap id
  -- Right tape presence tags match `t.2.2.map Option.isSome`.
  rTag : s (rRTag d) = t.2.2.map Option.isSome
  -- Right tape bits match `t.2.2.filterMap id`.
  rVal : s (rRVal d) = t.2.2.filterMap id

/-- Full configuration invariant relating `BinaryMachine.Config` `(q, tape)` to `StackState`. -/
def EncodesConfig (d : Nat) (c : BinaryMachine.Config) (s : StackState (numRegs d)) : Prop :=
  s (rQ d) = List.replicate c.1 true ∧ EncodesTape d c.2 s

/-- Predicate stating that `s'` agrees with `s` outside the seven machine-state registers
`(rQ, rHTag, rHVal, rLTag, rLVal, rRTag, rRVal)`. -/
def NonMachineEq (d : Nat) (s s' : StackState (numRegs d)) : Prop :=
  ∀ i : Fin (numRegs d), i.val < 3 ∨ 10 ≤ i.val → s' i = s i

private theorem nonMachineEq_refl (d : Nat) (s : StackState (numRegs d)) : NonMachineEq d s s :=
  fun _ _ => rfl

private theorem nonMachineEq_trans {d : Nat} {s1 s2 s3 : StackState (numRegs d)}
    (h12 : NonMachineEq d s1 s2) (h23 : NonMachineEq d s2 s3) : NonMachineEq d s1 s3 :=
  fun i hi => (h23 i hi).trans (h12 i hi)

private theorem nonMachineEq_update_machine {d : Nat} (s : StackState (numRegs d))
    {r : Fin (numRegs d)} (hr : 3 ≤ r.val ∧ r.val ≤ 9) (v : Word) :
    NonMachineEq d s (updateStack s r v) := by
  intro i hi
  have hne : i ≠ r := by
    intro h; subst h; omega
  simp [updateStack, hne]

/-- Move one top bit from `src` to `dst` if `src` is nonempty (loop-free). -/
def moveTopStmt {n : Nat} (src dst : Fin n) : StackStmt n :=
  .ifTop src .nop
    (.seq (.pop src) (.push dst false))
    (.seq (.pop src) (.push dst true))

private theorem moveTopStmt_isLoopFree {n : Nat} (src dst : Fin n) :
    isLoopFree (moveTopStmt src dst) = true := rfl

private theorem evalStackStmt_moveTop_cons {n : Nat} {src dst : Fin n} (hne : src ≠ dst)
    (s : StackState n) (b : Bool) (bs : Word) (h : s src = b :: bs) :
    evalStackStmt (moveTopStmt src dst) s = updateStack (updateStack s src bs) dst (b :: s dst) := by
  unfold moveTopStmt
  cases b <;> simp only [evalStackStmt, h, List.tail_cons]
  · funext i; by_cases h1 : i = dst <;> by_cases h2 : i = src
    · exact absurd (h1.symm.trans h2) hne.symm
    · subst h1; simp [updateStack, hne.symm]
    · subst h2; simp [updateStack, hne]
    · simp [updateStack, h1, h2]
  · funext i; by_cases h1 : i = dst <;> by_cases h2 : i = src
    · exact absurd (h1.symm.trans h2) hne.symm
    · subst h1; simp [updateStack, hne.symm]
    · subst h2; simp [updateStack, hne]
    · simp [updateStack, h1, h2]

private theorem evalStackStmt_moveTop_nil {n : Nat} (src dst : Fin n) (s : StackState n)
    (h : s src = []) : evalStackStmt (moveTopStmt src dst) s = s := by
  simp [moveTopStmt, evalStackStmt, h]

/-- Push `k` copies of `true` onto register `r` (loop-free). -/
def pushOnes {n : Nat} (r : Fin n) : Nat → StackStmt n
  | 0 => .nop
  | k + 1 => .seq (.push r true) (pushOnes r k)

private theorem pushOnes_isLoopFree {n : Nat} (r : Fin n) (k : Nat) :
    isLoopFree (pushOnes r k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pushOnes, isLoopFree, ih]

private theorem evalStackStmt_pushOnes {n : Nat} (r : Fin n) (k : Nat) (s : StackState n) :
    evalStackStmt (pushOnes r k) s = updateStack s r (List.replicate k true ++ s r) := by
  induction k generalizing s with
  | zero =>
      simp only [pushOnes, evalStackStmt, List.replicate_zero, List.nil_append]
      funext i; unfold updateStack; split_ifs with h <;> simp [h]
  | succ k ih =>
      simp only [pushOnes, evalStackStmt]
      rw [ih (updateStack s r (true :: s r))]
      funext i; unfold updateStack
      by_cases h : i = r
      · subst h; simp [List.replicate_succ', List.append_assoc]
      · simp [h]

/-- Write a fixed symbol `sym : BinaryMachine.Symbol` into `(rHTag, rHVal)` (loop-free). -/
def writeStmt (d : Nat) (sym : BinaryMachine.Symbol) : StackStmt (numRegs d) :=
  match sym with
  | none => .seq (.nil (rHTag d)) (.nil (rHVal d))
  | some b => .seq (.nil (rHTag d)) (.seq (.nil (rHVal d)) (.seq (.push (rHTag d) true) (.push (rHVal d) b)))

private theorem writeStmt_isLoopFree (d : Nat) (sym : BinaryMachine.Symbol) :
    isLoopFree (writeStmt d sym) = true := by
  cases sym with
  | none => rfl
  | some b => cases b <;> rfl

private theorem evalStackStmt_writeStmt (d : Nat) (sym : BinaryMachine.Symbol) {wQ : Word}
    (t : BinaryMachine.TapeData) (s : StackState (numRegs d)) (ht : EncodesTape d t s)
    (hQ : s (rQ d) = wQ) :
    EncodesTape d (BinaryMachine.write sym t) (evalStackStmt (writeStmt d sym) s) ∧
      (evalStackStmt (writeStmt d sym) s) (rQ d) = wQ ∧
      NonMachineEq d s (evalStackStmt (writeStmt d sym) s) := by
  have hneq1 : rHTag d ≠ rHVal d := by simp [rHTag, rHVal, Fin.ext_iff]
  have hneqQ1 : rQ d ≠ rHTag d := by simp [rQ, rHTag, Fin.ext_iff]
  have hneqQ2 : rQ d ≠ rHVal d := by simp [rQ, rHVal, Fin.ext_iff]
  have hneqL1 : rLTag d ≠ rHTag d := by simp [rLTag, rHTag, Fin.ext_iff]
  have hneqL2 : rLTag d ≠ rHVal d := by simp [rLTag, rHVal, Fin.ext_iff]
  have hneqL3 : rLVal d ≠ rHTag d := by simp [rLVal, rHTag, Fin.ext_iff]
  have hneqL4 : rLVal d ≠ rHVal d := by simp [rLVal, rHVal, Fin.ext_iff]
  have hneqR1 : rRTag d ≠ rHTag d := by simp [rRTag, rHTag, Fin.ext_iff]
  have hneqR2 : rRTag d ≠ rHVal d := by simp [rRTag, rHVal, Fin.ext_iff]
  have hneqR3 : rRVal d ≠ rHTag d := by simp [rRVal, rHTag, Fin.ext_iff]
  have hneqR4 : rRVal d ≠ rHVal d := by simp [rRVal, rHVal, Fin.ext_iff]
  cases sym with
  | none =>
      simp only [writeStmt, evalStackStmt, BinaryMachine.write]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [updateStack, hneq1, headTag]
      · simp [updateStack, headVal]
      · simp [updateStack, hneqL1, hneqL2, ht.lTag]
      · simp [updateStack, hneqL3, hneqL4, ht.lVal]
      · simp [updateStack, hneqR1, hneqR2, ht.rTag]
      · simp [updateStack, hneqR3, hneqR4, ht.rVal]
      · simp [updateStack, hneqQ1, hneqQ2, hQ]
      · exact nonMachineEq_trans
          (nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ [])
          (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ [])
  | some b =>
      simp only [writeStmt, evalStackStmt, BinaryMachine.write]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [updateStack, headTag]
      · simp [updateStack, headVal]
      · simp [updateStack, hneqL1, hneqL2, ht.lTag]
      · simp [updateStack, hneqL3, hneqL4, ht.lVal]
      · simp [updateStack, hneqR1, hneqR2, ht.rTag]
      · simp [updateStack, hneqR3, hneqR4, ht.rVal]
      · simp [updateStack, hneqQ1, hneqQ2, hQ]
      · exact nonMachineEq_trans (nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ [])
          (nonMachineEq_trans (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ [])
            (nonMachineEq_trans (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _)
              (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _)))

/-- Pop the top symbol from `(rSTag, rSVal)` into empty `(rHTag, rHVal)` (loop-free). -/
def popSideIntoH {n : Nat} (rHTag rHVal rSTag rSVal : Fin n) : StackStmt n :=
  .ifTop rSTag .nop
    (.pop rSTag)
    (.seq (.pop rSTag) (.seq (.push rHTag true) (moveTopStmt rSVal rHVal)))

private theorem popSideIntoH_isLoopFree {n : Nat} (rHTag rHVal rSTag rSVal : Fin n) :
    isLoopFree (popSideIntoH rHTag rHVal rSTag rSVal) = true := rfl

private theorem popSideIntoH_eval {n : Nat} {rHTag rHVal rSTag rSVal : Fin n}
    (hHT_HV : rHTag ≠ rHVal) (hHT_ST : rHTag ≠ rSTag) (hHT_SV : rHTag ≠ rSVal)
    (hHV_ST : rHVal ≠ rSTag) (hHV_SV : rHVal ≠ rSVal) (hST_SV : rSTag ≠ rSVal)
    (xs : List BinaryMachine.Symbol) (s : StackState n)
    (hsHT : s rHTag = []) (hsHV : s rHVal = [])
    (hsST : s rSTag = xs.map Option.isSome) (hsSV : s rSVal = xs.filterMap id) :
    let s' := evalStackStmt (popSideIntoH rHTag rHVal rSTag rSVal) s
    s' rHTag = headTag (xs.head?.getD none) ∧
    s' rHVal = headVal (xs.head?.getD none) ∧
    s' rSTag = xs.tail.map Option.isSome ∧
    s' rSVal = xs.tail.filterMap id ∧
    (∀ i, i ≠ rHTag → i ≠ rHVal → i ≠ rSTag → i ≠ rSVal → s' i = s i) := by
  cases xs with
  | nil =>
      have hst0 : s rSTag = [] := by simpa using hsST
      have hsv0 : s rSVal = [] := by simpa using hsSV
      simp only [popSideIntoH, evalStackStmt, hst0, List.head?_nil,
        Option.getD_none, headTag, headVal, List.tail_nil, List.map_nil, List.filterMap_nil]
      exact ⟨hsHT, hsHV, trivial, hsv0, fun _ _ _ _ _ => trivial⟩
  | cons x rest =>
      cases x with
      | none =>
          simp only [popSideIntoH, evalStackStmt, hsST, List.map_cons, Option.isSome_none,
            List.tail_cons, List.head?_cons, Option.getD_some, headTag, headVal] at hsSV ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [updateStack, hHT_ST, hsHT]
          · simp [updateStack, hHV_ST, hsHV]
          · simp [updateStack]
          · simp [updateStack, hST_SV.symm, hsSV]
          · intro i _ _ hi3 _; simp [updateStack, hi3]
      | some b =>
          have hST_cons : s rSTag = true :: rest.map Option.isSome := by simpa using hsST
          have hSV_cons : s rSVal = b :: rest.filterMap id := by simpa using hsSV
          simp only [popSideIntoH, evalStackStmt, hST_cons, List.tail_cons]
          set s1 := updateStack (updateStack s rSTag (rest.map Option.isSome)) rHTag [true]
          have hs1_eq : updateStack (updateStack s rSTag (rest.map Option.isSome)) rHTag
              (true :: updateStack s rSTag (rest.map Option.isSome) rHTag) = s1 := by
            simp [s1, updateStack, hHT_ST, hsHT]
          rw [hs1_eq]
          have hs1_SV : s1 rSVal = b :: rest.filterMap id := by
            simp [s1, updateStack, hHT_SV.symm, hST_SV.symm, hSV_cons]
          have hs1_HV : s1 rHVal = [] := by
            simp [s1, updateStack, hHT_HV.symm, hHV_ST, hsHV]
          rw [evalStackStmt_moveTop_cons hHV_SV.symm s1 b (rest.filterMap id) hs1_SV, hs1_HV]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [s1, updateStack, hHT_SV, hHT_HV, headTag]
          · simp [updateStack, headVal]
          · simp [s1, updateStack, hST_SV, hHV_ST.symm, hHT_ST.symm]
          · simp [updateStack, hHV_SV.symm]
          · intro i hi1 hi2 hi3 hi4
            simp [s1, updateStack, hi1, hi2, hi3, hi4]

/-- Shift tape head left one cell (loop-free). -/
def leftStmt (d : Nat) : StackStmt (numRegs d) :=
  let pushHToR := StackStmt.ifTop (rHTag d)
    (.push (rRTag d) false)
    (.push (rRTag d) false)
    (.seq (.push (rRTag d) true) (moveTopStmt (rHVal d) (rRVal d)))
  .seq pushHToR
    (.seq (.nil (rHTag d))
      (.seq (.nil (rHVal d)) (popSideIntoH (rHTag d) (rHVal d) (rLTag d) (rLVal d))))

/-- Shift tape head right one cell (loop-free). -/
def rightStmt (d : Nat) : StackStmt (numRegs d) :=
  let pushHToL := StackStmt.ifTop (rHTag d)
    (.push (rLTag d) false)
    (.push (rLTag d) false)
    (.seq (.push (rLTag d) true) (moveTopStmt (rHVal d) (rLVal d)))
  .seq pushHToL
    (.seq (.nil (rHTag d))
      (.seq (.nil (rHVal d)) (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d))))

private theorem leftStmt_isLoopFree (d : Nat) : isLoopFree (leftStmt d) = true := rfl
private theorem rightStmt_isLoopFree (d : Nat) : isLoopFree (rightStmt d) = true := rfl

private theorem evalStackStmt_leftStmt (d : Nat) {wQ : Word} (t : BinaryMachine.TapeData)
    (s : StackState (numRegs d)) (ht : EncodesTape d t s) (hQ : s (rQ d) = wQ) :
    EncodesTape d (BinaryMachine.left t) (evalStackStmt (leftStmt d) s) ∧
      (evalStackStmt (leftStmt d) s) (rQ d) = wQ ∧
      NonMachineEq d s (evalStackStmt (leftStmt d) s) := by
  rcases t with ⟨L, H, R⟩
  have hL_ev : ∀ (s1 : StackState (numRegs d)),
      s1 (rLTag d) = L.map Option.isSome → s1 (rLVal d) = L.filterMap id →
      s1 (rRTag d) = (H :: R).map Option.isSome → s1 (rRVal d) = (H :: R).filterMap id →
      NonMachineEq d s s1 → s1 (rQ d) = wQ →
      let s2 := evalStackStmt (popSideIntoH (rHTag d) (rHVal d) (rLTag d) (rLVal d))
        (updateStack (updateStack s1 (rHTag d) []) (rHVal d) [])
      EncodesTape d (BinaryMachine.left (L, H, R)) s2 ∧ s2 (rQ d) = wQ ∧ NonMachineEq d s s2 := by
    intro s1 hLT hLV hRT hRV hnm hq1 s2
    set s1' := updateStack (updateStack s1 (rHTag d) []) (rHVal d) []
    have hpop := popSideIntoH_eval (rHTag := rHTag d) (rHVal := rHVal d)
      (rSTag := rLTag d) (rSVal := rLVal d)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) L s1'
      (by simp [s1', updateStack, show rHTag d ≠ rHVal d by simp [Fin.ext_iff]])
      (by simp [s1'])
      (by simp [s1', updateStack, show rLTag d ≠ rHTag d by simp [Fin.ext_iff],
        show rLTag d ≠ rHVal d by simp [Fin.ext_iff], hLT])
      (by simp [s1', updateStack, show rLVal d ≠ rHTag d by simp [Fin.ext_iff],
        show rLVal d ≠ rHVal d by simp [Fin.ext_iff], hLV])
    rcases hpop with ⟨hHT', hHV', hLT', hLV', hrest⟩
    change s2 (rHTag d) = headTag (L.head?.getD none) at hHT'
    change s2 (rHVal d) = headVal (L.head?.getD none) at hHV'
    change s2 (rLTag d) = List.map Option.isSome L.tail at hLT'
    change s2 (rLVal d) = List.filterMap id L.tail at hLV'
    change ∀ i, i ≠ rHTag d → i ≠ rHVal d → i ≠ rLTag d → i ≠ rLVal d → s2 i = s1' i at hrest
    refine ⟨⟨hHT', hHV', hLT', hLV', ?_, ?_⟩, ?_, ?_⟩
    · rw [hrest (rRTag d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [BinaryMachine.left, s1', updateStack, hRT, Fin.ext_iff]
    · rw [hrest (rRVal d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [BinaryMachine.left, s1', updateStack, hRV, Fin.ext_iff]
    · rw [hrest (rQ d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [s1', updateStack, hq1, Fin.ext_iff]
    · intro i hi
      have hi1 : i ≠ rHTag d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi2 : i ≠ rHVal d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi3 : i ≠ rLTag d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi4 : i ≠ rLVal d := by intro h; rw [h] at hi; dsimp at hi; omega
      rw [hrest i hi1 hi2 hi3 hi4]
      simp [s1', updateStack, hi1, hi2, hnm i hi]
  unfold leftStmt
  simp only [evalStackStmt]
  cases hH : H with
  | none =>
      subst hH
      have hht : s (rHTag d) = [] := by simpa [headTag] using ht.hTag
      simp only [hht]
      refine hL_ev (updateStack s (rRTag d) (false :: s (rRTag d))) ?_ ?_ ?_ ?_ ?_ ?_
      · simp [updateStack, ht.lTag, Fin.ext_iff]
      · simp [updateStack, ht.lVal, Fin.ext_iff]
      · simp [updateStack, ht.rTag]
      · simp [updateStack, ht.rVal, Fin.ext_iff]
      · exact nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _
      · simp [updateStack, hQ, Fin.ext_iff]
  | some b =>
      subst hH
      have hht : s (rHTag d) = [true] := by simpa [headTag] using ht.hTag
      have hhv : s (rHVal d) = [b] := by simpa [headVal] using ht.hVal
      simp only [hht]
      set s0 := updateStack s (rRTag d) (true :: s (rRTag d))
      have hs0_hv : s0 (rHVal d) = [b] := by
        simp [s0, show rHVal d ≠ rRTag d by simp [Fin.ext_iff], hhv]
      rw [evalStackStmt_moveTop_cons (by simp [Fin.ext_iff]) s0 b [] hs0_hv]
      refine hL_ev _ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [s0, updateStack, ht.lTag, Fin.ext_iff]
      · simp [s0, updateStack, ht.lVal, Fin.ext_iff]
      · simp [s0, updateStack, ht.rTag, Fin.ext_iff]
      · simp [s0, updateStack, ht.rVal, Fin.ext_iff]
      · exact nonMachineEq_trans (nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _)
          (nonMachineEq_trans (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _)
            (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _))
      · simp [s0, updateStack, hQ, Fin.ext_iff]

private theorem evalStackStmt_rightStmt (d : Nat) {wQ : Word} (t : BinaryMachine.TapeData)
    (s : StackState (numRegs d)) (ht : EncodesTape d t s) (hQ : s (rQ d) = wQ) :
    EncodesTape d (BinaryMachine.right t) (evalStackStmt (rightStmt d) s) ∧
      (evalStackStmt (rightStmt d) s) (rQ d) = wQ ∧
      NonMachineEq d s (evalStackStmt (rightStmt d) s) := by
  rcases t with ⟨L, H, R⟩
  have hR_ev : ∀ (s1 : StackState (numRegs d)),
      s1 (rLTag d) = (H :: L).map Option.isSome → s1 (rLVal d) = (H :: L).filterMap id →
      s1 (rRTag d) = R.map Option.isSome → s1 (rRVal d) = R.filterMap id →
      NonMachineEq d s s1 → s1 (rQ d) = wQ →
      let s2 := evalStackStmt (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d))
        (updateStack (updateStack s1 (rHTag d) []) (rHVal d) [])
      EncodesTape d (BinaryMachine.right (L, H, R)) s2 ∧ s2 (rQ d) = wQ ∧ NonMachineEq d s s2 := by
    intro s1 hLT hLV hRT hRV hnm hq1 s2
    set s1' := updateStack (updateStack s1 (rHTag d) []) (rHVal d) []
    have hpop := popSideIntoH_eval (rHTag := rHTag d) (rHVal := rHVal d)
      (rSTag := rRTag d) (rSVal := rRVal d)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) R s1'
      (by simp [s1', updateStack, show rHTag d ≠ rHVal d by simp [Fin.ext_iff]])
      (by simp [s1'])
      (by simp [s1', updateStack, show rRTag d ≠ rHTag d by simp [Fin.ext_iff],
        show rRTag d ≠ rHVal d by simp [Fin.ext_iff], hRT])
      (by simp [s1', updateStack, show rRVal d ≠ rHTag d by simp [Fin.ext_iff],
        show rRVal d ≠ rHVal d by simp [Fin.ext_iff], hRV])
    rcases hpop with ⟨hHT', hHV', hRT', hRV', hrest⟩
    change s2 (rHTag d) = headTag (R.head?.getD none) at hHT'
    change s2 (rHVal d) = headVal (R.head?.getD none) at hHV'
    change s2 (rRTag d) = List.map Option.isSome R.tail at hRT'
    change s2 (rRVal d) = List.filterMap id R.tail at hRV'
    change ∀ i, i ≠ rHTag d → i ≠ rHVal d → i ≠ rRTag d → i ≠ rRVal d → s2 i = s1' i at hrest
    refine ⟨⟨hHT', hHV', ?_, ?_, hRT', hRV'⟩, ?_, ?_⟩
    · rw [hrest (rLTag d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [BinaryMachine.right, s1', updateStack, hLT, Fin.ext_iff]
    · rw [hrest (rLVal d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [BinaryMachine.right, s1', updateStack, hLV, Fin.ext_iff]
    · rw [hrest (rQ d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simp [s1', updateStack, hq1, Fin.ext_iff]
    · intro i hi
      have hi1 : i ≠ rHTag d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi2 : i ≠ rHVal d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi3 : i ≠ rRTag d := by intro h; rw [h] at hi; dsimp at hi; omega
      have hi4 : i ≠ rRVal d := by intro h; rw [h] at hi; dsimp at hi; omega
      rw [hrest i hi1 hi2 hi3 hi4]
      simp [s1', updateStack, hi1, hi2, hnm i hi]
  unfold rightStmt
  simp only [evalStackStmt]
  cases hH : H with
  | none =>
      subst hH
      have hht : s (rHTag d) = [] := by simpa [headTag] using ht.hTag
      simp only [hht]
      refine hR_ev (updateStack s (rLTag d) (false :: s (rLTag d))) ?_ ?_ ?_ ?_ ?_ ?_
      · simp [updateStack, ht.lTag]
      · simp [updateStack, ht.lVal, Fin.ext_iff]
      · simp [updateStack, ht.rTag, Fin.ext_iff]
      · simp [updateStack, ht.rVal, Fin.ext_iff]
      · exact nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _
      · simp [updateStack, hQ, Fin.ext_iff]
  | some b =>
      subst hH
      have hht : s (rHTag d) = [true] := by simpa [headTag] using ht.hTag
      have hhv : s (rHVal d) = [b] := by simpa [headVal] using ht.hVal
      simp only [hht]
      set s0 := updateStack s (rLTag d) (true :: s (rLTag d))
      have hs0_hv : s0 (rHVal d) = [b] := by
        simp [s0, show rHVal d ≠ rLTag d by simp [Fin.ext_iff], hhv]
      rw [evalStackStmt_moveTop_cons (by simp [Fin.ext_iff]) s0 b [] hs0_hv]
      refine hR_ev _ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [s0, updateStack, ht.lTag, Fin.ext_iff]
      · simp [s0, updateStack, ht.lVal, Fin.ext_iff]
      · simp [s0, updateStack, ht.rTag, Fin.ext_iff]
      · simp [s0, updateStack, ht.rVal, Fin.ext_iff]
      · exact nonMachineEq_trans (nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _)
          (nonMachineEq_trans (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _)
            (nonMachineEq_update_machine _ ⟨by dsimp; omega, by dsimp; omega⟩ _))
      · simp [s0, updateStack, hQ, Fin.ext_iff]

/-- Compile a single lookup entry `(q', op)` for current state `q` and program length `lenP`. -/
def compileBranch (d q lenP : Nat) (ins? : Option BinaryMachine.Instruction) :
    StackStmt (numRegs d) :=
  match ins? with
  | some (q', op) =>
      if q' < lenP then
        if op = 1 then .seq (pushOnes (rQ d) q') (leftStmt d)
        else if op = 2 then .seq (pushOnes (rQ d) q') (rightStmt d)
        else if op = 3 then .seq (pushOnes (rQ d) q') (writeStmt d none)
        else if op = 4 then .seq (pushOnes (rQ d) q') (writeStmt d (some false))
        else if op = 5 then .seq (pushOnes (rQ d) q') (writeStmt d (some true))
        else pushOnes (rQ d) q
      else pushOnes (rQ d) q
  | none => pushOnes (rQ d) q

private theorem compileBranch_isLoopFree (d q lenP : Nat)
    (ins? : Option BinaryMachine.Instruction) :
    isLoopFree (compileBranch d q lenP ins?) = true := by
  unfold compileBranch
  rcases ins? with _ | ⟨q', op⟩
  · exact pushOnes_isLoopFree _ _
  · dsimp only
    split_ifs <;> simp [isLoopFree, pushOnes_isLoopFree, leftStmt_isLoopFree,
      rightStmt_isLoopFree, writeStmt_isLoopFree]

/-- Compile symbol dispatch on `(rHTag, rHVal)` for one state row `row` at state index `q`. -/
def handleRowStmt (d q lenP : Nat) (row : List BinaryMachine.Instruction) :
    StackStmt (numRegs d) :=
  .ifTop (rHTag d)
    (compileBranch d q lenP row[0]?)
    (compileBranch d q lenP row[0]?)
    (.ifTop (rHVal d) (compileBranch d q lenP row[1]?)
      (compileBranch d q lenP row[1]?) (compileBranch d q lenP row[2]?))

private theorem handleRowStmt_isLoopFree (d q lenP : Nat)
    (row : List BinaryMachine.Instruction) :
    isLoopFree (handleRowStmt d q lenP row) = true := by
  simp [handleRowStmt, isLoopFree, compileBranch_isLoopFree]

/-- Unary state-table dispatch over remaining rows `rows` starting at state index `k`. -/
def dispatchRowsStmt (d lenP : Nat) : Nat → List (List BinaryMachine.Instruction) →
    StackStmt (numRegs d)
  | k, [] => pushOnes (rQ d) k
  | k, row :: rest =>
      .ifTop (rQ d)
        (handleRowStmt d k lenP row)
        .nop
        (.seq (.pop (rQ d)) (dispatchRowsStmt d lenP (k + 1) rest))

private theorem dispatchRowsStmt_isLoopFree (d lenP : Nat) :
    ∀ k rows, isLoopFree (dispatchRowsStmt d lenP k rows) = true
  | k, [] => pushOnes_isLoopFree _ _
  | k, row :: rest => by
      simp [dispatchRowsStmt, isLoopFree, handleRowStmt_isLoopFree,
        dispatchRowsStmt_isLoopFree d lenP (k + 1) rest]

/-- Loop-free `StackStmt (numRegs d)` simulating one absorbing transition `(step p c).getD c` of
`BinaryMachine.Program` `p`. -/
def tmStepStmt (d : Nat) (p : BinaryMachine.Program) : StackStmt (numRegs d) :=
  dispatchRowsStmt d p.length 0 p

/-- `tmStepStmt d p` is strictly loop-free. -/
theorem tmStepStmt_isLoopFree (d : Nat) (p : BinaryMachine.Program) :
    isLoopFree (tmStepStmt d p) = true :=
  dispatchRowsStmt_isLoopFree d p.length 0 p

private theorem sym_encode_cases (a : BinaryMachine.Symbol) :
    (a = none ∧ Encodable.encode a = 0) ∨
    (a = some false ∧ Encodable.encode a = 1) ∨
    (a = some true ∧ Encodable.encode a = 2) := by
  cases a with
  | none => left; exact ⟨rfl, rfl⟩
  | some b => cases b with
    | false => right; left; exact ⟨rfl, rfl⟩
    | true => right; right; exact ⟨rfl, rfl⟩

private theorem compileBranch_exec (d q lenP : Nat) (ins? : Option BinaryMachine.Instruction)
    (t : BinaryMachine.TapeData) (s : StackState (numRegs d))
    (hsQ : s (rQ d) = []) (ht : EncodesTape d t s) :
    let nextCfg := match ins? with
      | some ins =>
          if ins.1 < lenP then
            match BinaryMachine.action ins.2 t with
            | some t' => (ins.1, t')
            | none => (q, t)
          else (q, t)
      | none => (q, t)
    EncodesConfig d nextCfg (evalStackStmt (compileBranch d q lenP ins?) s) ∧
      NonMachineEq d s (evalStackStmt (compileBranch d q lenP ins?) s) := by
  have hQ_push : ∀ m, (evalStackStmt (pushOnes (rQ d) m) s) (rQ d) = List.replicate m true ∧
      EncodesTape d t (evalStackStmt (pushOnes (rQ d) m) s) ∧
      NonMachineEq d s (evalStackStmt (pushOnes (rQ d) m) s) := by
    intro m
    rw [evalStackStmt_pushOnes, hsQ, List.append_nil]
    refine ⟨by simp [updateStack], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _⟩
    · simp [updateStack, show rHTag d ≠ rQ d by simp [Fin.ext_iff], ht.hTag]
    · simp [updateStack, show rHVal d ≠ rQ d by simp [Fin.ext_iff], ht.hVal]
    · simp [updateStack, show rLTag d ≠ rQ d by simp [Fin.ext_iff], ht.lTag]
    · simp [updateStack, show rLVal d ≠ rQ d by simp [Fin.ext_iff], ht.lVal]
    · simp [updateStack, show rRTag d ≠ rQ d by simp [Fin.ext_iff], ht.rTag]
    · simp [updateStack, show rRVal d ≠ rQ d by simp [Fin.ext_iff], ht.rVal]
  rcases ins? with _ | ⟨q', op⟩
  · rcases hQ_push q with ⟨hq, htp, hnm⟩
    exact ⟨⟨hq, htp⟩, hnm⟩
  · unfold compileBranch
    by_cases hql : q' < lenP
    · simp only [hql, ↓reduceIte]
      rcases hQ_push q' with ⟨hq', htp', hnm'⟩
      rcases hQ_push q with ⟨hq0, htp0, hnm0⟩
      by_cases h1 : op = 1
      · subst h1
        have hev := evalStackStmt_leftStmt d t _ htp' hq'
        simp only [BinaryMachine.action]
        exact ⟨⟨hev.2.1, hev.1⟩, nonMachineEq_trans hnm' hev.2.2⟩
      · by_cases h2 : op = 2
        · subst h2
          have hev := evalStackStmt_rightStmt d t _ htp' hq'
          simp only [BinaryMachine.action]
          exact ⟨⟨hev.2.1, hev.1⟩, nonMachineEq_trans hnm' hev.2.2⟩
        · by_cases h3 : op = 3
          · subst h3
            have hev := evalStackStmt_writeStmt d none t _ htp' hq'
            simp only [BinaryMachine.action]
            exact ⟨⟨hev.2.1, hev.1⟩, nonMachineEq_trans hnm' hev.2.2⟩
          · by_cases h4 : op = 4
            · subst h4
              have hev := evalStackStmt_writeStmt d (some false) t _ htp' hq'
              simp only [BinaryMachine.action]
              exact ⟨⟨hev.2.1, hev.1⟩, nonMachineEq_trans hnm' hev.2.2⟩
            · by_cases h5 : op = 5
              · subst h5
                have hev := evalStackStmt_writeStmt d (some true) t _ htp' hq'
                simp only [BinaryMachine.action]
                exact ⟨⟨hev.2.1, hev.1⟩, nonMachineEq_trans hnm' hev.2.2⟩
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, BinaryMachine.action]
                exact ⟨⟨hq0, htp0⟩, hnm0⟩
    · simp only [hql, ↓reduceIte]
      rcases hQ_push q with ⟨hq0, htp0, hnm0⟩
      exact ⟨⟨hq0, htp0⟩, hnm0⟩

private theorem dispatchRowsStmt_exec (d lenP : Nat) :
    ∀ (k m : Nat) (rows : List (List BinaryMachine.Instruction))
      (t : BinaryMachine.TapeData) (s : StackState (numRegs d)),
      s (rQ d) = List.replicate m true → EncodesTape d t s →
      let nextCfg := match rows[m]? with
        | some row =>
            match row[Encodable.encode t.2.1]? with
            | some ins =>
                if ins.1 < lenP then
                  match BinaryMachine.action ins.2 t with
                  | some t' => (ins.1, t')
                  | none => (k + m, t)
                else (k + m, t)
            | none => (k + m, t)
        | none => (k + m, t)
      EncodesConfig d nextCfg (evalStackStmt (dispatchRowsStmt d lenP k rows) s) ∧
        NonMachineEq d s (evalStackStmt (dispatchRowsStmt d lenP k rows) s)
  | k, m, [], t, s, hsQ, ht => by
      simp only [List.getElem?_nil, dispatchRowsStmt]
      rw [evalStackStmt_pushOnes, hsQ, ← List.replicate_add]
      refine ⟨⟨by simp [updateStack], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _⟩
      · simp [updateStack, ht.hTag]
      · simp [updateStack, ht.hVal]
      · simp [updateStack, ht.lTag]
      · simp [updateStack, ht.lVal]
      · simp [updateStack, ht.rTag]
      · simp [updateStack, ht.rVal]
  | k, 0, row :: rest, t, s, hsQ, ht => by
      simp only [List.getElem?_cons_zero, Nat.add_zero, dispatchRowsStmt, evalStackStmt,
        hsQ, List.replicate_zero, handleRowStmt]
      rcases sym_encode_cases t.2.1 with ⟨ha, henc⟩ | ⟨ha, henc⟩ | ⟨ha, henc⟩
      · have hht : s (rHTag d) = [] := by simpa [ha, headTag] using ht.hTag
        simp only [hht, henc]
        exact compileBranch_exec d k lenP row[0]? t s hsQ ht
      · have hht : s (rHTag d) = [true] := by simpa [ha, headTag] using ht.hTag
        have hhv : s (rHVal d) = [false] := by simpa [ha, headVal] using ht.hVal
        simp only [hht, hhv, henc]
        exact compileBranch_exec d k lenP row[1]? t s hsQ ht
      · have hht : s (rHTag d) = [true] := by simpa [ha, headTag] using ht.hTag
        have hhv : s (rHVal d) = [true] := by simpa [ha, headVal] using ht.hVal
        simp only [hht, hhv, henc]
        exact compileBranch_exec d k lenP row[2]? t s hsQ ht
  | k, m + 1, row :: rest, t, s, hsQ, ht => by
      have hsQ' : s (rQ d) = true :: List.replicate m true := by
        simpa [List.replicate_succ] using hsQ
      simp only [List.getElem?_cons_succ, dispatchRowsStmt, evalStackStmt, hsQ', List.tail_cons]
      set s1 := updateStack s (rQ d) (List.replicate m true)
      have ht1 : EncodesTape d t s1 := ⟨by simp [s1, ht.hTag],
        by simp [s1, ht.hVal],
        by simp [s1, ht.lTag],
        by simp [s1, ht.lVal],
        by simp [s1, ht.rTag],
        by simp [s1, ht.rVal]⟩
      have hih := dispatchRowsStmt_exec d lenP (k + 1) m rest t s1
        (by simp [s1]) ht1
      rw [show k + 1 + m = k + (m + 1) by omega] at hih
      exact ⟨hih.1, nonMachineEq_trans (nonMachineEq_update_machine s ⟨by dsimp; omega, by dsimp; omega⟩ _) hih.2⟩

/-- Exact one-step simulation theorem: `tmStepStmt d p` implements `(BinaryMachine.step p c).getD c`
while preserving all non-machine registers. -/
theorem tmStepStmt_exec (d : Nat) (p : BinaryMachine.Program) (c : BinaryMachine.Config)
    (s : StackState (numRegs d)) (hc : EncodesConfig d c s) :
    EncodesConfig d ((BinaryMachine.step p c).getD c) (evalStackStmt (tmStepStmt d p) s) ∧
      NonMachineEq d s (evalStackStmt (tmStepStmt d p) s) := by
  have h := dispatchRowsStmt_exec d p.length 0 c.1 p c.2 s hc.1 hc.2
  simp only [Nat.zero_add] at h
  have heq : (BinaryMachine.step p c).getD c =
      match p[c.1]? with
      | some row =>
          match row[Encodable.encode c.2.2.1]? with
          | some ins =>
              if ins.1 < p.length then
                match BinaryMachine.action ins.2 c.2 with
                | some t' => (ins.1, t')
                | none => c
              else c
          | none => c
      | none => c := by
    unfold BinaryMachine.step BinaryMachine.lookup
    cases hp : p[c.1]? with
    | none => simp [Option.getD]
    | some row =>
        simp only [Option.bind_some]
        cases hr : row[Encodable.encode c.2.2.1]? with
        | none => simp [Option.getD]
        | some ins =>
            simp only
            by_cases hlt : ins.1 < p.length
            · cases ha : BinaryMachine.action ins.2 c.2 <;> simp [hlt, ha]
            · simp [hlt]
  rw [heq]
  exact h

/-- Move all bits from `src` to `dst` in reverse order (`dst := src.reverse ++ dst`). -/
def revMoveStmt {n : Nat} (src dst : Fin n) : StackStmt n :=
  .loop src (moveTopStmt src dst)

private theorem revMoveStmt_muZero {n : Nat} (src dst : Fin n) :
    garlandMeasure (revMoveStmt src dst) = 0 :=
  garlandMeasure_loop_of_isLoopFree src (moveTopStmt_isLoopFree src dst)

private theorem iterEval_succ_left {n : Nat} (P : StackStmt n) :
    ∀ (k : Nat) (s : StackState n), iterEval P (k + 1) s = iterEval P k (evalStackStmt P s)
  | 0, _ => rfl
  | k + 1, s => by
      change evalStackStmt P (iterEval P (k + 1) s) = evalStackStmt P (iterEval P k (evalStackStmt P s))
      rw [iterEval_succ_left P k s]

private theorem revMoveStmt_exec {n : Nat} {src dst : Fin n} (hne : src ≠ dst) :
    ∀ (k : Nat) (w rest : Word) (s : StackState n),
      s src = w ++ rest → w.length = k →
      let s' := iterEval (moveTopStmt src dst) k s
      s' src = rest ∧ s' dst = w.reverse ++ s dst ∧
        ∀ i, i ≠ src → i ≠ dst → s' i = s i
  | 0, [], rest, s, hsrc, _ => by
      dsimp only
      simp only [iterEval, List.nil_append, List.reverse_nil] at hsrc ⊢
      exact ⟨hsrc, trivial, fun _ _ _ => trivial⟩
  | 0, _ :: _, _, _, _, hk => by simp at hk
  | k + 1, [], _, _, _, hk => by simp at hk
  | k + 1, b :: bs, rest, s, hsrc, hk => by
      dsimp only
      have hb : s src = b :: (bs ++ rest) := by simpa [List.cons_append] using hsrc
      have hs1 : evalStackStmt (moveTopStmt src dst) s =
          updateStack (updateStack s src (bs ++ rest)) dst (b :: s dst) :=
        evalStackStmt_moveTop_cons hne s b (bs ++ rest) hb
      have hsrc1 : (evalStackStmt (moveTopStmt src dst) s) src = bs ++ rest := by
        rw [hs1]; simp [updateStack, hne]
      have hih := revMoveStmt_exec hne k bs rest (evalStackStmt (moveTopStmt src dst) s) hsrc1
        (by simp only [List.length_cons] at hk; omega)
      rw [iterEval_succ_left]
      rcases hih with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, hs1]
        simp [updateStack, List.reverse_cons, List.append_assoc]
      · intro i hi1 hi2
        rw [h3 i hi1 hi2, hs1]
        simp [updateStack, hi1, hi2]

/-- Pop all bits from `rTmp` (holding `x.reverse`) into `(rRTag, rRVal)` and build `rLen1` of
length `|x|` (before appending the `+ 1` bit). -/
def unpackInputBody (d : Nat) : StackStmt (numRegs d) :=
  .ifTop (rTmp d) .nop
    (.seq (.pop (rTmp d)) (.seq (.push (rRTag d) true) (.seq (.push (rRVal d) false) (.push (rLen1 d) true))))
    (.seq (.pop (rTmp d)) (.seq (.push (rRTag d) true) (.seq (.push (rRVal d) true) (.push (rLen1 d) true))))

private theorem unpackInputBody_isLoopFree (d : Nat) : isLoopFree (unpackInputBody d) = true := rfl

private theorem unpackInput_exec (d : Nat) :
    ∀ (k : Nat) (w rest : Word) (s : StackState (numRegs d)),
      s (rTmp d) = w ++ rest → w.length = k →
      let s' := iterEval (unpackInputBody d) k s
      s' (rTmp d) = rest ∧
      s' (rRTag d) = List.replicate k true ++ s (rRTag d) ∧
      s' (rRVal d) = w.reverse ++ s (rRVal d) ∧
      s' (rLen1 d) = List.replicate k true ++ s (rLen1 d) ∧
      (∀ i, i ≠ rTmp d → i ≠ rRTag d → i ≠ rRVal d → i ≠ rLen1 d → s' i = s i)
  | 0, [], rest, s, ht, _ => by
      dsimp only
      simp only [iterEval, List.replicate_zero, List.reverse_nil, List.nil_append] at ht ⊢
      exact ⟨ht, trivial, trivial, trivial, fun _ _ _ _ _ => trivial⟩
  | 0, _ :: _, _, _, _, hk => by simp at hk
  | k + 1, [], _, _, _, hk => by simp at hk
  | k + 1, b :: bs, rest, s, ht, hk => by
      dsimp only
      have hb : s (rTmp d) = b :: (bs ++ rest) := by simpa [List.cons_append] using ht
      let s1 := evalStackStmt (unpackInputBody d) s
      have hs1 : s1 (rTmp d) = bs ++ rest ∧
          s1 (rRTag d) = true :: s (rRTag d) ∧
          s1 (rRVal d) = b :: s (rRVal d) ∧
          s1 (rLen1 d) = true :: s (rLen1 d) ∧
          (∀ i, i ≠ rTmp d → i ≠ rRTag d → i ≠ rRVal d → i ≠ rLen1 d → s1 i = s i) := by
        cases b <;> simp only [s1, unpackInputBody, evalStackStmt, hb, List.tail_cons]
        · refine ⟨by simp [updateStack], by simp [updateStack], by simp [updateStack],
            by simp [updateStack], fun i hi1 hi2 hi3 hi4 => by simp [updateStack, hi1, hi2, hi3, hi4]⟩
        · refine ⟨by simp [updateStack], by simp [updateStack], by simp [updateStack],
            by simp [updateStack], fun i hi1 hi2 hi3 hi4 => by simp [updateStack, hi1, hi2, hi3, hi4]⟩
      have hih := unpackInput_exec d k bs rest s1 hs1.1 (by simp at hk; omega)
      rw [iterEval_succ_left]
      rcases hih with ⟨ha, hb', hc, hd, he⟩
      refine ⟨ha, ?_, ?_, ?_, ?_⟩
      · rw [hb', hs1.2.1, List.replicate_succ', List.append_assoc]; rfl
      · rw [hc, hs1.2.2.1, List.reverse_cons, List.append_assoc]; rfl
      · rw [hd, hs1.2.2.2.1, List.replicate_succ', List.append_assoc]; rfl
      · intro i hi1 hi2 hi3 hi4
        rw [he i hi1 hi2 hi3 hi4, hs1.2.2.2.2 i hi1 hi2 hi3 hi4]

/-- Phase 1: move input `x` from `rIO` into `(rHTag, rHVal, rRTag, rRVal)` matching
`BinaryMachine.initial x`, clear `rIO`, and initialize `rLen1 = List.replicate (x.length + 1) true`. -/
def initInputStmt (d : Nat) : StackStmt (numRegs d) :=
  .seq (revMoveStmt (rIO d) (rTmp d))
    (.seq (.loop (rTmp d) (unpackInputBody d))
      (.seq (.push (rLen1 d) true) (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d))))

private theorem initInputStmt_muZero (d : Nat) :
    garlandMeasure (initInputStmt d) = 0 := by
  have h1 : garlandMeasure (revMoveStmt (rIO d) (rTmp d)) = 0 := revMoveStmt_muZero _ _
  have h2 : garlandMeasure (.loop (rTmp d) (unpackInputBody d)) = 0 :=
    garlandMeasure_loop_of_isLoopFree (rTmp d) (unpackInputBody_isLoopFree d)
  have h3 : garlandMeasure (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d)) = 0 :=
    (isStrictDAGMat_and_muZero_of_isLoopFree (popSideIntoH_isLoopFree _ _ _ _)).2
  change max (garlandMeasure (revMoveStmt (rIO d) (rTmp d)))
    (max (garlandMeasure (.loop (rTmp d) (unpackInputBody d)))
      (max 0 (garlandMeasure (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d))))) = 0
  rw [h1, h2, h3]; rfl

private theorem initInputStmt_exec (d : Nat) (x : Word) :
    let s1 := evalStackStmt (initInputStmt d) (initStackState (n := auxRegs d) x)
    EncodesConfig d (BinaryMachine.initial x) s1 ∧
      s1 (rLen1 d) = List.replicate (x.length + 1) true ∧
      s1 (rIO d) = [] ∧
      s1 (rOutRev d) = [] ∧
      s1 (rClk d) = [] ∧
      (∀ k : Fin (d + 1), s1 (rPow d k) = []) := by
  set s0 : StackState (numRegs d) := initStackState (n := auxRegs d) x
  have hs0_io : s0 (rIO d) = x := by simp [s0]
  have hs0_ne : ∀ i : Fin (numRegs d), i ≠ rIO d → s0 i = [] := by
    intro i hi
    have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [s0, initStackState, hiv]
  have h1 := revMoveStmt_exec (src := rIO d) (dst := rTmp d) (by simp [Fin.ext_iff]) x.length x [] s0
    (by rw [hs0_io, List.append_nil]) rfl
  set sA := evalStackStmt (revMoveStmt (rIO d) (rTmp d)) s0
  have hsA_def : sA = iterEval (moveTopStmt (rIO d) (rTmp d)) x.length s0 := by
    change evalStackStmt (StackStmt.loop (rIO d) (moveTopStmt (rIO d) (rTmp d))) s0 = _
    rw [evalStackStmt_loop, hs0_io]
  rw [← hsA_def] at h1
  rcases h1 with ⟨hsA_io, hsA_tmp, hsA_other⟩
  rw [hs0_ne (rTmp d) (by simp [Fin.ext_iff]), List.append_nil] at hsA_tmp
  have h2 := unpackInput_exec d x.length x.reverse [] sA (by rw [hsA_tmp, List.append_nil]) (List.length_reverse)
  set sB := evalStackStmt (.loop (rTmp d) (unpackInputBody d)) sA
  have hsB_def : sB = iterEval (unpackInputBody d) x.length sA := by
    change evalStackStmt (StackStmt.loop (rTmp d) (unpackInputBody d)) sA = _
    rw [evalStackStmt_loop, hsA_tmp, List.length_reverse]
  rw [← hsB_def] at h2
  rcases h2 with ⟨hsB_tmp, hsB_rt, hsB_rv, hsB_len, hsB_other⟩
  have hsA_rt : sA (rRTag d) = [] := by
    rw [hsA_other (rRTag d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hs0_ne _ (by simp [Fin.ext_iff])
  have hsA_rv : sA (rRVal d) = [] := by
    rw [hsA_other (rRVal d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hs0_ne _ (by simp [Fin.ext_iff])
  have hsA_len : sA (rLen1 d) = [] := by
    rw [hsA_other (rLen1 d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hs0_ne _ (by simp [Fin.ext_iff])
  rw [hsA_rt, List.append_nil] at hsB_rt
  rw [hsA_rv, List.reverse_reverse, List.append_nil] at hsB_rv
  rw [hsA_len, List.append_nil] at hsB_len
  set sC := updateStack sB (rLen1 d) (true :: sB (rLen1 d))
  have hsB_eq : ∀ r : Fin (numRegs d),
      r ≠ rIO d → r ≠ rTmp d → r ≠ rRTag d → r ≠ rRVal d → r ≠ rLen1 d → sB r = [] :=
    fun r h1 h2 h3 h4 h5 => (hsB_other r h2 h3 h4 h5).trans ((hsA_other r h1 h2).trans (hs0_ne r h1))
  have hsC_len : sC (rLen1 d) = List.replicate (x.length + 1) true := by
    simp only [sC, updateStack, ↓reduceIte, hsB_len, List.replicate_succ]
  have hsC_rt : sC (rRTag d) = (x.map some).map Option.isSome := by
    have hne : rRTag d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rRTag d) = _
    simp only [updateStack, hne, ↓reduceIte, hsB_rt, List.map_map, Function.comp_def]
    simp
  have hsC_rv : sC (rRVal d) = (x.map some).filterMap id := by
    have hne : rRVal d ≠ rLen1 d := by simp [Fin.ext_iff]
    simp only [sC, updateStack, hne, ↓reduceIte, hsB_rv, List.filterMap_map]
    simp
  have hpop := popSideIntoH_eval (rHTag := rHTag d) (rHVal := rHVal d)
    (rSTag := rRTag d) (rSVal := rRVal d)
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (x.map some) sC
    (by have hne : rHTag d ≠ rLen1 d := by simp [Fin.ext_iff]
        change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rHTag d) = []
        simp only [updateStack, hne, ↓reduceIte]
        exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) hne)
    (by have hne : rHVal d ≠ rLen1 d := by simp [Fin.ext_iff]
        change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rHVal d) = []
        simp only [updateStack, hne, ↓reduceIte]
        exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) hne)
    hsC_rt hsC_rv
  rcases hpop with ⟨hpHT, hpHV, hpRT, hpRV, hpRest⟩
  have hs1_eq : evalStackStmt (initInputStmt d) s0 =
      evalStackStmt (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d)) sC := by
    simp only [initInputStmt, evalStackStmt, sA, sB, sC, revMoveStmt]
  rw [← hs1_eq] at hpHT hpHV hpRT hpRV hpRest
  have hinit_q : (evalStackStmt (initInputStmt d) s0) (rQ d) = [] := by
    rw [hpRest (rQ d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hne : rQ d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rQ d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) hne
  have hinit_lt : (evalStackStmt (initInputStmt d) s0) (rLTag d) = [] := by
    rw [hpRest (rLTag d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])]
    have hne : rLTag d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rLTag d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) hne
  have hinit_lv : (evalStackStmt (initInputStmt d) s0) (rLVal d) = [] := by
    rw [hpRest (rLVal d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])]
    have hne : rLVal d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rLVal d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) hne
  have hhead_eq : (x.map some).head?.getD none = (x.head?.map some).getD none := by
    cases x <;> rfl
  have htail_eq : (x.map some).tail = x.tail.map some := by
    cases x <;> rfl
  refine ⟨⟨hinit_q, ⟨?_, ?_, by simpa [BinaryMachine.initial] using hinit_lt,
    by simpa [BinaryMachine.initial] using hinit_lv, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [BinaryMachine.initial, hhead_eq] using hpHT
  · simpa [BinaryMachine.initial, hhead_eq] using hpHV
  · simpa [BinaryMachine.initial] using hpRT
  · simpa [BinaryMachine.initial] using hpRV
  · rw [hpRest (rLen1 d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hsC_len]
  · rw [hpRest (rIO d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hne : rIO d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rIO d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact (hsB_other (rIO d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) hne).trans hsA_io
  · rw [hpRest (rOutRev d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hne : rOutRev d ≠ rLen1 d := by simp [Fin.ext_iff]
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rOutRev d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) hne
  · rw [hpRest (rClk d)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rHTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rHVal] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rRTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rRVal] at this; omega)]
    have hne : rClk d ≠ rLen1 d := by
      intro h; have := congrArg Fin.val h; dsimp [rClk, rLen1] at this; omega
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rClk d) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rIO] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rTmp] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rRTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rClk, rRVal] at this; omega) hne
  · intro k
    rw [hpRest (rPow d k)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rHTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rHVal] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rRTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rRVal] at this; omega)]
    have hne : rPow d k ≠ rLen1 d := by
      intro h; have := congrArg Fin.val h; dsimp [rPow, rLen1] at this; omega
    change updateStack sB (rLen1 d) (true :: sB (rLen1 d)) (rPow d k) = []
    simp only [updateStack, hne, ↓reduceIte]
    exact hsB_eq _
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rIO] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rTmp] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rRTag] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [rPow, rRVal] at this; omega) hne

/-- Build powers `(|x|+1)^0 .. (|x|+1)^d` in `rPow d 0 .. rPow d d` starting from `rLen1`. -/
def buildPowChain (d : Nat) : (k : Nat) → k ≤ d → StackStmt (numRegs d)
  | 0, _ => .push (rPow d ⟨0, Nat.zero_lt_succ d⟩) true
  | k + 1, hk =>
      .seq (buildPowChain d k (Nat.le_of_succ_le hk))
        (.loop (rLen1 d) (.loop (rPow d ⟨k, by omega⟩)
          (.push (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) true)))

private theorem buildPowChain_muZero (d : Nat) :
    ∀ k (hk : k ≤ d), garlandMeasure (buildPowChain d k hk) = 0
  | 0, _ => rfl
  | k + 1, hk => by
      have hn : garlandMeasure (.loop (rLen1 d) (.loop (rPow d ⟨k, by omega⟩)
          (.push (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) true))) = 0 :=
        garlandMeasure_nested_push_loop (rLen1 d) (rPow d ⟨k, by omega⟩)
          (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) (by dsimp [rPow]; omega)
      change max (garlandMeasure (buildPowChain d k (Nat.le_of_succ_le hk)))
        (garlandMeasure (.loop (rLen1 d) (.loop (rPow d ⟨k, by omega⟩)
          (.push (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) true)))) = 0
      rw [buildPowChain_muZero d k (Nat.le_of_succ_le hk), hn]; rfl

private theorem iterEval_push_true {n : Nat} (r : Fin n) :
    ∀ (m : Nat) (s : StackState n),
      iterEval (.push r true) m s = updateStack s r (List.replicate m true ++ s r)
  | 0, s => by
      simp only [iterEval, List.replicate_zero, List.nil_append]
      funext i; unfold updateStack; split_ifs with h <;> simp [h]
  | m + 1, s => by
      have hit : iterEval (.push r true) (m + 1) s =
          evalStackStmt (.push r true) (iterEval (.push r true) m s) := rfl
      rw [hit, iterEval_push_true r m s]
      simp only [evalStackStmt]
      funext i; unfold updateStack
      by_cases h : i = r
      · subst h; simp [List.replicate_succ]
      · simp [h]

private theorem buildPowChain_exec (d : Nat) :
    ∀ (k : Nat) (hk : k ≤ d) (m : Nat) (s : StackState (numRegs d)),
      s (rLen1 d) = List.replicate m true →
      (∀ j : Fin (d + 1), s (rPow d j) = []) →
      let s' := evalStackStmt (buildPowChain d k hk) s
      s' (rPow d ⟨k, Nat.lt_succ_of_le hk⟩) = List.replicate (m ^ k) true ∧
      (∀ i : Fin (numRegs d), i.val ≤ 10 ∨ i = rClk d → s' i = s i) ∧
      (∀ j : Fin (d + 1), k < j.val → s' (rPow d j) = [])
  | 0, hk, m, s, hlen, hzero => by
      dsimp only
      simp only [buildPowChain, evalStackStmt, Nat.pow_zero]
      refine ⟨?_, ?_, ?_⟩
      · simp only [updateStack, ↓reduceIte]
        rw [hzero ⟨0, Nat.zero_lt_succ d⟩]; rfl
      · intro i hi
        have hne : i ≠ rPow d ⟨0, Nat.zero_lt_succ d⟩ := by
          rcases hi with hi | hi
          · intro h; simp [rPow, Fin.ext_iff] at h; omega
          · subst hi; simp [rClk, rPow, Fin.ext_iff]; omega
        simp only [updateStack, hne, ↓reduceIte]
      · intro j hj
        have hne : rPow d j ≠ rPow d ⟨0, Nat.zero_lt_succ d⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [rPow] at this; omega
        simp only [updateStack, hne, ↓reduceIte]
        exact hzero j
  | k + 1, hk, m, s, hlen, hzero => by
      dsimp only
      have hih := buildPowChain_exec d k (Nat.le_of_succ_le hk) m s hlen hzero
      set sk := evalStackStmt (buildPowChain d k (Nat.le_of_succ_le hk)) s
      rcases hih with ⟨hpk, hpresk, hupk⟩
      have hsk_len : sk (rLen1 d) = List.replicate m true := by
        rw [hpresk (rLen1 d) (Or.inl (by dsimp [rLen1]; omega)), hlen]
      have hsk_next : sk (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) = [] := hupk _ (by simp)
      set inner := StackStmt.loop (rPow d ⟨k, by omega⟩)
        (.push (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) true)
      have hstep : ∀ (t : Nat) (st : StackState (numRegs d)),
          st (rPow d ⟨k, by omega⟩) = List.replicate (m ^ k) true →
          (iterEval inner t st) (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) =
            List.replicate (t * m ^ k) true ++ st (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
          (iterEval inner t st) (rPow d ⟨k, by omega⟩) = List.replicate (m ^ k) true ∧
          (∀ i, i ≠ rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩ → (iterEval inner t st) i = st i) := by
        intro t
        induction t with
        | zero =>
            intro st hst
            exact ⟨by simp [iterEval], hst, fun _ _ => rfl⟩
        | succ t iht =>
            intro st hst
            have h1 := iht st hst
            have hit : iterEval inner (t + 1) st = evalStackStmt inner (iterEval inner t st) := rfl
            rw [hit]
            have hpow_ne : rPow d ⟨k, by omega⟩ ≠ rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
              simp [rPow, Fin.ext_iff]
            have hev : evalStackStmt inner (iterEval inner t st) =
                updateStack (iterEval inner t st) (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩)
                  (List.replicate (m ^ k) true ++
                    (iterEval inner t st) (rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩)) := by
              simp only [inner, evalStackStmt_loop, h1.2.1, List.length_replicate]
              exact iterEval_push_true _ (m ^ k) _
            rw [hev]
            refine ⟨?_, ?_, ?_⟩
            · simp only [updateStack, ↓reduceIte, h1.1, Nat.succ_mul]
              rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm (m ^ k) (t * m ^ k),
                List.replicate_add, List.append_assoc]
            · simp [updateStack, hpow_ne, h1.2.1]
            · intro i hi
              simp [updateStack, hi, h1.2.2 i hi]
      have hdone := hstep m sk hpk
      have hfin_eq : evalStackStmt (buildPowChain d (k + 1) hk) s = iterEval inner m sk := by
        change evalStackStmt (.loop (rLen1 d) inner) sk = iterEval inner m sk
        rw [evalStackStmt_loop, hsk_len, List.length_replicate]
      rw [← hfin_eq] at hdone
      rcases hdone with ⟨hpow_res, _, hother⟩
      rw [hsk_next, List.append_nil, Nat.mul_comm, ← Nat.pow_succ] at hpow_res
      refine ⟨hpow_res, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
          rcases hi with hi | hi
          · intro h; simp [rPow, Fin.ext_iff] at h; omega
          · subst hi; simp [rClk, rPow, Fin.ext_iff]; omega
        rw [hother i hne, hpresk i hi]
      · intro j hj
        have hne : rPow d j ≠ rPow d ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
          simp [rPow, Fin.ext_iff]; omega
        rw [hother _ hne, hupk j (by omega)]

/-- Repeat `loop src (push dst true)` `c` times to compute `c * |src|` in `dst`. -/
def mulConstLoop {n : Nat} (src dst : Fin n) : Nat → StackStmt n
  | 0 => .nop
  | c + 1 => .seq (.loop src (.push dst true)) (mulConstLoop src dst c)

private theorem mulConstLoop_muZero {n : Nat} (src dst : Fin n) :
    ∀ c, garlandMeasure (mulConstLoop src dst c) = 0
  | 0 => rfl
  | c + 1 => by
      have hm : garlandMeasure (.loop src (.push dst true)) = 0 :=
        garlandMeasure_loop_of_isLoopFree src (by rfl)
      change max (garlandMeasure (.loop src (.push dst true))) (garlandMeasure (mulConstLoop src dst c)) = 0
      rw [hm, mulConstLoop_muZero src dst c]
      rfl

private theorem mulConstLoop_exec {n : Nat} {src dst : Fin n} (hne : src ≠ dst) :
    ∀ (c m : Nat) (s : StackState n),
      s src = List.replicate m true →
      let s' := evalStackStmt (mulConstLoop src dst c) s
      s' dst = List.replicate (c * m) true ++ s dst ∧ (∀ i, i ≠ dst → s' i = s i)
  | 0, _, s, _ => by
      dsimp only
      simp only [mulConstLoop, evalStackStmt, Nat.zero_mul, List.replicate_zero, List.nil_append]
      exact ⟨trivial, fun _ _ => trivial⟩
  | c + 1, m, s, hsrc => by
      dsimp only
      change evalStackStmt (mulConstLoop src dst c)
          (evalStackStmt (.loop src (.push dst true)) s) dst =
          List.replicate ((c + 1) * m) true ++ s dst ∧
        (∀ i, i ≠ dst →
          evalStackStmt (mulConstLoop src dst c)
            (evalStackStmt (.loop src (.push dst true)) s) i = s i)
      rw [evalStackStmt_loop, hsrc, List.length_replicate, iterEval_push_true dst m s]
      set s1 := updateStack s dst (List.replicate m true ++ s dst)
      have hsrc1 : s1 src = List.replicate m true := by
        change updateStack s dst (List.replicate m true ++ s dst) src = _
        simp only [updateStack, hne, ↓reduceIte]
        exact hsrc
      have hih := mulConstLoop_exec hne c m s1 hsrc1
      refine ⟨?_, ?_⟩
      · rw [hih.1]
        simp only [s1, updateStack, ↓reduceIte, Nat.succ_mul]
        rw [← List.append_assoc, List.replicate_add]
      · intro i hi
        rw [hih.2 i hi]
        change updateStack s dst (List.replicate m true ++ s dst) i = s i
        simp only [updateStack, hi, ↓reduceIte]

/-- Phase 2: build `rClk = List.replicate (c * (x.length + 1) ^ d) true`. -/
def buildClockStmt (d c : Nat) : StackStmt (numRegs d) :=
  .seq (buildPowChain d d le_rfl)
    (mulConstLoop (rPow d ⟨d, Nat.lt_succ_self d⟩) (rClk d) c)

private theorem buildClockStmt_muZero (d c : Nat) :
    garlandMeasure (buildClockStmt d c) = 0 := by
  simp [buildClockStmt, garlandMeasure, buildPowChain_muZero, mulConstLoop_muZero]

private theorem buildClockStmt_exec (d c m : Nat) (s : StackState (numRegs d))
    (hlen : s (rLen1 d) = List.replicate m true) (hclk : s (rClk d) = [])
    (hpow : ∀ j : Fin (d + 1), s (rPow d j) = []) :
    let s' := evalStackStmt (buildClockStmt d c) s
    s' (rClk d) = List.replicate (c * m ^ d) true ∧
      (∀ i : Fin (numRegs d), i.val ≤ 10 → s' i = s i) := by
  have h1 := buildPowChain_exec d d le_rfl m s hlen hpow
  set s1 := evalStackStmt (buildPowChain d d le_rfl) s
  rcases h1 with ⟨hp, hpres, _⟩
  have hs1_clk : s1 (rClk d) = [] := by rw [hpres (rClk d) (Or.inr rfl), hclk]
  have hne : rPow d ⟨d, Nat.lt_succ_self d⟩ ≠ rClk d := by
    simp [rPow, rClk, Fin.ext_iff]
  have h2 := mulConstLoop_exec hne c (m ^ d) s1 hp
  refine ⟨?_, ?_⟩
  · simpa [buildClockStmt, evalStackStmt, s1, hs1_clk] using h2.1
  · intro i hi
    have hni : i ≠ rClk d := by intro h; subst h; dsimp [rClk] at hi; omega
    simpa [buildClockStmt, evalStackStmt, s1] using (h2.2 i hni).trans (hpres i (Or.inl hi))

/-- Phase 4 loop body: extract one head bit from `(rHTag, rHVal)` into `rOutRev` and shift right,
idempotent once `rHTag = []`. -/
def extractStepStmt (d : Nat) : StackStmt (numRegs d) :=
  .ifTop (rHTag d) .nop .nop
    (.seq (moveTopStmt (rHVal d) (rOutRev d))
      (.seq (.nil (rHTag d)) (.seq (.nil (rHVal d)) (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d)))))

private theorem extractStepStmt_isLoopFree (d : Nat) : isLoopFree (extractStepStmt d) = true := rfl

private theorem readTapePrefix_cons_some (b : Bool) (xs : List BinaryMachine.Symbol) :
    readTapePrefix (some b :: xs) = b :: readTapePrefix xs := rfl

private theorem readTapePrefix_length_le :
    ∀ (xs : List BinaryMachine.Symbol), (readTapePrefix xs).length ≤ xs.length
  | [] => by simp [readTapePrefix]
  | none :: _ => by simp [readTapePrefix]
  | some _ :: rest => by
      simp only [readTapePrefix, List.length_cons]
      have := readTapePrefix_length_le rest
      omega

private theorem step_tape_len_le (p : BinaryMachine.Program) (c c' : BinaryMachine.Config)
    (h : BinaryMachine.step p c = some c') :
    c'.2.1.length + c'.2.2.2.length ≤ c.2.1.length + c.2.2.2.length + 1 := by
  unfold BinaryMachine.step at h
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      rcases ins with ⟨q', op⟩
      simp only [hl, Option.bind_some] at h
      by_cases hlt : q' < p.length
      · simp only [hlt, ↓reduceIte] at h
        cases ha : BinaryMachine.action op c.2 with
        | none => simp [ha] at h
        | some t' =>
            simp only [ha, Option.map_some, Option.some.injEq] at h
            have ht' : c'.2 = t' := (congrArg Prod.snd h).symm
            rw [ht']
            rcases c with ⟨q, L, H, R⟩
            by_cases h1 : op = 1
            · subst h1; simp [BinaryMachine.action] at ha
              rw [← ha]; simp [BinaryMachine.left]; omega
            · by_cases h2 : op = 2
              · subst h2; simp [BinaryMachine.action] at ha
                rw [← ha]; simp [BinaryMachine.right]; omega
              · by_cases h3 : op = 3
                · subst h3; simp [BinaryMachine.action] at ha
                  rw [← ha]; simp [BinaryMachine.write]
                · by_cases h4 : op = 4
                  · subst h4; simp [BinaryMachine.action] at ha
                    rw [← ha]; simp [BinaryMachine.write]
                  · by_cases h5 : op = 5
                    · subst h5; simp [BinaryMachine.action] at ha
                      rw [← ha]; simp [BinaryMachine.write]
                    · simp [BinaryMachine.action, h1, h2, h3, h4, h5] at ha
      · simp [hlt] at h

private theorem boundedRun_tape_len_le (p : BinaryMachine.Program) :
    ∀ (t : Nat) (x : Word),
      (BinaryMachine.boundedRun p t (BinaryMachine.initial x)).1.2.2.2.length + 1 ≤
        x.length + 1 + t
  | 0, x => by
      simp only [BinaryMachine.boundedRun, BinaryMachine.initial]
      cases x <;> simp
  | t + 1, x => by
      have hL0 : ∀ k, (BinaryMachine.boundedRun p k (BinaryMachine.initial x)).1.2.1.length +
          (BinaryMachine.boundedRun p k (BinaryMachine.initial x)).1.2.2.2.length ≤
          x.length + k := by
        intro k; induction k with
        | zero =>
            simp only [BinaryMachine.boundedRun, BinaryMachine.initial]
            cases x <;> simp
        | succ k ihk =>
            rw [BinaryMachine.boundedRun_succ]
            cases hbr : BinaryMachine.boundedRun p k (BinaryMachine.initial x) with
            | mk stk steps =>
                have ihk' : stk.2.1.length + stk.2.2.2.length ≤ x.length + k := by
                  simpa [hbr] using ihk
                cases hsk : BinaryMachine.step p stk with
                | none => simp only [BinaryMachine.tick, hsk]; omega
                | some d' =>
                    simp only [BinaryMachine.tick, hsk]
                    have := step_tape_len_le p stk d' hsk
                    omega
      have hk := hL0 (t + 1)
      omega

private theorem extractStep_exec (d : Nat) :
    ∀ (k : Nat) (L : List BinaryMachine.Symbol) (H : BinaryMachine.Symbol)
      (R : List BinaryMachine.Symbol) (acc : Word) (s : StackState (numRegs d)),
      EncodesTape d (L, H, R) s → s (rOutRev d) = acc →
      (readTapePrefix (H :: R)).length ≤ k →
      let s' := iterEval (extractStepStmt d) k s
      s' (rOutRev d) = (readTapePrefix (H :: R)).reverse ++ acc ∧
        s' (rIO d) = s (rIO d) ∧
        s' (rLen1 d) = s (rLen1 d) ∧
        s' (rClk d) = s (rClk d)
  | k, L, none, R, acc, s, ht, hacc, _ => by
      have hnil : s (rHTag d) = [] := by simpa [headTag] using ht.hTag
      have hconst : ∀ m, iterEval (extractStepStmt d) m s = s := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
            simp only [iterEval]
            rw [ihm]
            simp [extractStepStmt, evalStackStmt, hnil]
      rw [hconst k]
      simp [readTapePrefix, hacc]
  | 0, _, some b, _, _, _, _, _, hle => by
      simp [readTapePrefix] at hle
  | k + 1, L, some b, R, acc, s, ht, hacc, hle => by
      have hht : s (rHTag d) = [true] := by simpa [headTag] using ht.hTag
      have hhv : s (rHVal d) = [b] := by simpa [headVal] using ht.hVal
      let s1 := updateStack (updateStack s (rHVal d) []) (rOutRev d) (b :: s (rOutRev d))
      have hm1 : evalStackStmt (moveTopStmt (rHVal d) (rOutRev d)) s = s1 :=
        evalStackStmt_moveTop_cons (by simp [Fin.ext_iff]) s b [] hhv
      set s2 := updateStack (updateStack s1 (rHTag d) []) (rHVal d) []
      have hpop := popSideIntoH_eval (rHTag := rHTag d) (rHVal := rHVal d)
        (rSTag := rRTag d) (rSVal := rRVal d)
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) R s2
        (by simp [s2, updateStack, show rHTag d ≠ rHVal d by simp [Fin.ext_iff]])
        (by simp [s2])
        (by simp [s2, s1, updateStack, show rRTag d ≠ rHTag d by simp [Fin.ext_iff],
          show rRTag d ≠ rHVal d by simp [Fin.ext_iff], show rRTag d ≠ rOutRev d by simp [Fin.ext_iff], ht.rTag])
        (by simp [s2, s1, updateStack, show rRVal d ≠ rHTag d by simp [Fin.ext_iff],
          show rRVal d ≠ rHVal d by simp [Fin.ext_iff], show rRVal d ≠ rOutRev d by simp [Fin.ext_iff], ht.rVal])
      rcases hpop with ⟨hpHT, hpHV, hpRT, hpRV, hpRest⟩
      set s_next := evalStackStmt (extractStepStmt d) s
      have hsn_eq : s_next = evalStackStmt (popSideIntoH (rHTag d) (rHVal d) (rRTag d) (rRVal d)) s2 := by
        simp [s_next, extractStepStmt, evalStackStmt, hht, hm1, s2]
      rw [← hsn_eq] at hpHT hpHV hpRT hpRV hpRest
      have hlt' : s_next (rLTag d) = L.map Option.isSome := by
        rw [hpRest (rLTag d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        simp [s2, s1, updateStack, show rLTag d ≠ rHTag d by simp [Fin.ext_iff],
          show rLTag d ≠ rHVal d by simp [Fin.ext_iff], show rLTag d ≠ rOutRev d by simp [Fin.ext_iff], ht.lTag]
      have hlv' : s_next (rLVal d) = L.filterMap id := by
        rw [hpRest (rLVal d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        simp [s2, s1, updateStack, show rLVal d ≠ rHTag d by simp [Fin.ext_iff],
          show rLVal d ≠ rHVal d by simp [Fin.ext_iff], show rLVal d ≠ rOutRev d by simp [Fin.ext_iff], ht.lVal]
      have hacc' : s_next (rOutRev d) = b :: acc := by
        rw [hpRest (rOutRev d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        simp [s2, s1, updateStack, show rOutRev d ≠ rHTag d by simp [Fin.ext_iff],
          show rOutRev d ≠ rHVal d by simp [Fin.ext_iff], hacc]
      have hio' : s_next (rIO d) = s (rIO d) := by
        rw [hpRest (rIO d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        simp [s2, s1, updateStack, Fin.ext_iff]
      have hlen1' : s_next (rLen1 d) = s (rLen1 d) := by
        rw [hpRest (rLen1 d) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        simp [s2, s1, updateStack, Fin.ext_iff]
      have hclk' : s_next (rClk d) = s (rClk d) := by
        have h1 : rClk d ≠ rHTag d := by intro h; simp [Fin.ext_iff] at h; omega
        have h2 : rClk d ≠ rHVal d := by intro h; simp [Fin.ext_iff] at h; omega
        have h3 : rClk d ≠ rRTag d := by intro h; simp [Fin.ext_iff] at h; omega
        have h4 : rClk d ≠ rRVal d := by intro h; simp [Fin.ext_iff] at h; omega
        have h5 : rClk d ≠ rOutRev d := by intro h; simp [Fin.ext_iff] at h; omega
        rw [hpRest (rClk d) h1 h2 h3 h4]
        simp [s2, s1, updateStack, h1, h2, h5]
      have hread_eq : readTapePrefix (R.head?.getD none :: R.tail) = readTapePrefix R := by
        cases R with
        | nil => rfl
        | cons r rs => rfl
      have hle' : (readTapePrefix (R.head?.getD none :: R.tail)).length ≤ k := by
        rw [hread_eq]
        simp only [readTapePrefix, List.length_cons] at hle
        omega
      have hih := extractStep_exec d k L (R.head?.getD none) R.tail (b :: acc) s_next
        ⟨hpHT, hpHV, hlt', hlv', hpRT, hpRV⟩ hacc' hle'
      rw [iterEval_succ_left]
      rcases hih with ⟨ho, hi1, hi2, hi3⟩
      refine ⟨?_, hi1.trans hio', hi2.trans hlen1', hi3.trans hclk'⟩
      rw [ho, hread_eq, readTapePrefix_cons_some, List.reverse_cons, List.append_assoc]
      rfl

private theorem revMoveBound_exec {n : Nat} {src dst : Fin n} (hne : src ≠ dst) :
    ∀ (k : Nat) (w : Word) (s : StackState n),
      s src = w → w.length ≤ k →
      let s' := iterEval (moveTopStmt src dst) k s
      s' src = [] ∧ s' dst = w.reverse ++ s dst ∧ ∀ i, i ≠ src → i ≠ dst → s' i = s i
  | k, [], s, hsrc, _ => by
      have hconst : ∀ m, iterEval (moveTopStmt src dst) m s = s := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp only [iterEval]; rw [ihm, evalStackStmt_moveTop_nil src dst s hsrc]
      rw [hconst k]
      exact ⟨hsrc, rfl, fun _ _ _ => rfl⟩
  | 0, _ :: _, _, _, hk => by simp at hk
  | k + 1, b :: bs, s, hsrc, hk => by
      have hs1 := evalStackStmt_moveTop_cons hne s b bs hsrc
      set s1 := evalStackStmt (moveTopStmt src dst) s
      have hih := revMoveBound_exec hne k bs s1 (by rw [hs1]; simp [updateStack, hne])
        (by simp at hk; omega)
      rw [iterEval_succ_left]
      rcases hih with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, hs1]; simp [updateStack, List.reverse_cons, List.append_assoc]
      · intro i hi1 hi2; rw [h3 i hi1 hi2, hs1]; simp [updateStack, hi1, hi2]

/-- Complete `μ = 0` stack-program compiler for any `BinaryMachine.Program` `p` clocked at
`c * (|x| + 1) ^ d` transitions. -/
def bmToStackStmt (p : BinaryMachine.Program) (c d : Nat) : StackStmt (numRegs d) :=
  .seq (initInputStmt d)
    (.seq (buildClockStmt d c)
      (.seq (.loop (rClk d) (tmStepStmt d p))
        (.seq (.seq (.loop (rLen1 d) (extractStepStmt d)) (.loop (rClk d) (extractStepStmt d)))
          (.seq (.loop (rLen1 d) (moveTopStmt (rOutRev d) (rIO d)))
            (.loop (rClk d) (moveTopStmt (rOutRev d) (rIO d)))))))

/-- Every compiled transducer `bmToStackStmt p c d` has garland measure `μ = 0`. -/
theorem bmToStackStmt_muZero (p : BinaryMachine.Program) (c d : Nat) :
    garlandMeasure (bmToStackStmt p c d) = 0 := by
  have hm1 := garlandMeasure_loop_of_isLoopFree (rClk d) (tmStepStmt_isLoopFree d p)
  have hm2 := garlandMeasure_loop_of_isLoopFree (rLen1 d) (extractStepStmt_isLoopFree d)
  have hm3 := garlandMeasure_loop_of_isLoopFree (rClk d) (extractStepStmt_isLoopFree d)
  have hm4 := garlandMeasure_loop_of_isLoopFree (rLen1 d) (moveTopStmt_isLoopFree (rOutRev d) (rIO d))
  have hm5 := garlandMeasure_loop_of_isLoopFree (rClk d) (moveTopStmt_isLoopFree (rOutRev d) (rIO d))
  have hinit := initInputStmt_muZero d
  have hclk := buildClockStmt_muZero d c
  change max (garlandMeasure (initInputStmt d)) (max (garlandMeasure (buildClockStmt d c))
    (max (garlandMeasure (.loop (rClk d) (tmStepStmt d p)))
      (max (max (garlandMeasure (.loop (rLen1 d) (extractStepStmt d)))
          (garlandMeasure (.loop (rClk d) (extractStepStmt d))))
        (max (garlandMeasure (.loop (rLen1 d) (moveTopStmt (rOutRev d) (rIO d))))
          (garlandMeasure (.loop (rClk d) (moveTopStmt (rOutRev d) (rIO d)))))))) = 0
  rw [hinit, hclk, hm1, hm2, hm3, hm4, hm5]; rfl

private theorem iterEval_tmStepStmt_exec (d : Nat) (p : BinaryMachine.Program) :
    ∀ (t : Nat) (c : BinaryMachine.Config) (s : StackState (numRegs d)),
      EncodesConfig d c s →
      let s' := iterEval (tmStepStmt d p) t s
      EncodesConfig d (BinaryMachine.boundedRun p t c).1 s' ∧ NonMachineEq d s s'
  | 0, c, s, hc => ⟨hc, nonMachineEq_refl d s⟩
  | t + 1, c, s, hc => by
      have ih := iterEval_tmStepStmt_exec d p t c s hc
      rw [BinaryMachine.boundedRun_succ]
      have hst := tmStepStmt_exec d p (BinaryMachine.boundedRun p t c).1
        (iterEval (tmStepStmt d p) t s) ih.1
      have htick : (BinaryMachine.tick p (BinaryMachine.boundedRun p t c)).1 =
          (BinaryMachine.step p (BinaryMachine.boundedRun p t c).1).getD
            (BinaryMachine.boundedRun p t c).1 := by
        unfold BinaryMachine.tick
        cases BinaryMachine.step p (BinaryMachine.boundedRun p t c).1 <;> rfl
      rw [htick]
      exact ⟨hst.1, nonMachineEq_trans ih.2 hst.2⟩

private theorem evalStackStmt_moveTop_preserves_clk (d : Nat) (src dst : Fin (numRegs d))
    (hs : src ≠ rClk d) (hd : dst ≠ rClk d) (st : StackState (numRegs d)) :
    evalStackStmt (moveTopStmt src dst) st (rClk d) = st (rClk d) := by
  unfold moveTopStmt
  cases h : st src with
  | nil => simp [evalStackStmt, h]
  | cons b bs =>
      cases b <;> simp [evalStackStmt, h, updateStack, hs.symm, hd.symm]

private theorem evalStackStmt_extractStep_clk (d : Nat) (st : StackState (numRegs d)) :
    evalStackStmt (extractStepStmt d) st (rClk d) = st (rClk d) := by
  have h1 : rHVal d ≠ rClk d := by
    intro h; have := congrArg Fin.val h; dsimp [rHVal, rClk] at this; omega
  have h2 : rOutRev d ≠ rClk d := by
    intro h; have := congrArg Fin.val h; dsimp [rOutRev, rClk] at this; omega
  have h3 : rHTag d ≠ rClk d := by
    intro h; have := congrArg Fin.val h; dsimp [rHTag, rClk] at this; omega
  have h4 : rRTag d ≠ rClk d := by
    intro h; have := congrArg Fin.val h; dsimp [rRTag, rClk] at this; omega
  have h5 : rRVal d ≠ rClk d := by
    intro h; have := congrArg Fin.val h; dsimp [rRVal, rClk] at this; omega
  unfold extractStepStmt
  cases h : st (rHTag d) with
  | nil => simp [evalStackStmt, h]
  | cons bh bhs =>
      cases bh with
      | false => simp [evalStackStmt, h]
      | true =>
          simp only [evalStackStmt, h]
          set st1 := evalStackStmt (moveTopStmt (rHVal d) (rOutRev d)) st
          have hst1 : st1 (rClk d) = st (rClk d) :=
            evalStackStmt_moveTop_preserves_clk d _ _ h1 h2 st
          set st2 := updateStack (updateStack st1 (rHTag d) []) (rHVal d) []
          have hst2 : st2 (rClk d) = st (rClk d) := by
            simp [st2, updateStack, h3.symm, h1.symm, hst1]
          unfold popSideIntoH
          cases hrt : st2 (rRTag d) with
          | nil => simp [evalStackStmt, hrt, hst2]
          | cons br brs =>
              cases br with
              | false => simp [evalStackStmt, hrt, updateStack, h4.symm, hst2]
              | true =>
                  simp only [evalStackStmt, hrt, List.tail_cons]
                  set st3 := updateStack (updateStack st2 (rRTag d) brs) (rHTag d)
                    (true :: updateStack st2 (rRTag d) brs (rHTag d))
                  have hst3 : st3 (rClk d) = st (rClk d) := by
                    simp [st3, updateStack, h3.symm, h4.symm, hst2]
                  rw [evalStackStmt_moveTop_preserves_clk d (rRVal d) (rHVal d) h5 h1 st3, hst3]

private theorem iterEval_add {n : Nat} (P : StackStmt n) (a b : Nat) (s : StackState n) :
    iterEval P (a + b) s = iterEval P b (iterEval P a s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change evalStackStmt P (iterEval P (a + b) s) = evalStackStmt P (iterEval P b (iterEval P a s))
      rw [ih]

/-- Exact functional correctness of `bmToStackStmt p c d` on `initStackState x`: whenever
`evalTransducer p x (c * (x.length + 1) ^ d) = some y`, register `0` terminates holding `y`. -/
theorem bmToStackStmt_exec {p : BinaryMachine.Program} {c d : Nat} (x y : Word)
    (heval : evalTransducer p x (c * (x.length + 1) ^ d) = some y) :
    evalStackStmt (bmToStackStmt p c d) (initStackState (n := auxRegs d) x) 0 = y := by
  set s0 := initStackState (n := auxRegs d) x
  have h1 := initInputStmt_exec d x
  set s1 := evalStackStmt (initInputStmt d) s0
  rcases h1 with ⟨hc1, hlen1, hio1, hout1, hclk1, hpow1⟩
  have h2 := buildClockStmt_exec d c (x.length + 1) s1 hlen1 hclk1 hpow1
  set s2 := evalStackStmt (buildClockStmt d c) s1
  rcases h2 with ⟨hclk2, hpres2⟩
  have hc2 : EncodesConfig d (BinaryMachine.initial x) s2 := by
    refine ⟨by rw [hpres2 (rQ d) (by simp)]; exact hc1.1,
      ⟨by rw [hpres2 (rHTag d) (by simp)]; exact hc1.2.hTag,
       by rw [hpres2 (rHVal d) (by simp)]; exact hc1.2.hVal,
       by rw [hpres2 (rLTag d) (by simp)]; exact hc1.2.lTag,
       by rw [hpres2 (rLVal d) (by simp)]; exact hc1.2.lVal,
       by rw [hpres2 (rRTag d) (by simp)]; exact hc1.2.rTag,
       by rw [hpres2 (rRVal d) (by simp)]; exact hc1.2.rVal⟩⟩
  have hs2_len : s2 (rLen1 d) = List.replicate (x.length + 1) true := by
    rw [hpres2 (rLen1 d) (by simp), hlen1]
  have hs2_io : s2 (rIO d) = [] := by rw [hpres2 (rIO d) (by simp), hio1]
  have hs2_out : s2 (rOutRev d) = [] := by rw [hpres2 (rOutRev d) (by simp), hout1]
  set T := c * (x.length + 1) ^ d
  have h3 := iterEval_tmStepStmt_exec d p T (BinaryMachine.initial x) s2 hc2
  set s3 := evalStackStmt (.loop (rClk d) (tmStepStmt d p)) s2
  have hs3_def : s3 = iterEval (tmStepStmt d p) T s2 := by
    simp [s3, evalStackStmt_loop, hclk2, List.length_replicate, T]
  rw [← hs3_def] at h3
  rcases h3 with ⟨hc3, hnm3⟩
  set finCfg := (BinaryMachine.boundedRun p T (BinaryMachine.initial x)).1
  have hhalt : haltWordOutput p finCfg = some y := heval
  have hy : tapeWord finCfg.2 = y := by
    unfold haltWordOutput at hhalt
    split_ifs at hhalt with h
    exact Option.some.inj hhalt
  have htlen : (tapeWord finCfg.2).length ≤ (x.length + 1) + T := by
    have hb := boundedRun_tape_len_le p T x
    have hr := readTapePrefix_length_le (finCfg.2.2.1 :: finCfg.2.2.2)
    simpa [tapeWord, List.length_cons] using Nat.le_trans hr hb
  have hs3_len : s3 (rLen1 d) = List.replicate (x.length + 1) true := by
    rw [hnm3 (rLen1 d) (Or.inl (by simp)), hs2_len]
  have hs3_clk : s3 (rClk d) = List.replicate T true := by
    rw [hnm3 (rClk d) (Or.inr (by dsimp [rClk]; omega)), hclk2]
  have hs3_io : s3 (rIO d) = [] := by rw [hnm3 (rIO d) (Or.inl (by simp)), hs2_io]
  have hs3_out : s3 (rOutRev d) = [] := by
    rw [hnm3 (rOutRev d) (Or.inr (by simp)), hs2_out]
  have hs3_tap : EncodesTape d finCfg.2 s3 := hc3.2
  have h4 := extractStep_exec d ((x.length + 1) + T) finCfg.2.1 finCfg.2.2.1 finCfg.2.2.2
    [] s3 (by rcases finCfg with ⟨q, L, H, R⟩; exact hs3_tap) hs3_out htlen
  set s4 := evalStackStmt (.seq (.loop (rLen1 d) (extractStepStmt d))
    (.loop (rClk d) (extractStepStmt d))) s3
  have hs4_def : s4 = iterEval (extractStepStmt d) ((x.length + 1) + T) s3 := by
    change evalStackStmt (.loop (rClk d) (extractStepStmt d))
        (evalStackStmt (.loop (rLen1 d) (extractStepStmt d)) s3) = _
    rw [evalStackStmt_loop (rLen1 d) (extractStepStmt d) s3, hs3_len, List.length_replicate]
    have hclk_s3a : iterEval (extractStepStmt d) (x.length + 1) s3 (rClk d) = List.replicate T true := by
      have hinv : ∀ m (st : StackState (numRegs d)),
          st (rClk d) = List.replicate T true →
          iterEval (extractStepStmt d) m st (rClk d) = List.replicate T true := by
        intro m; induction m with
        | zero => intro st hst; exact hst
        | succ m ihm =>
            intro st hst
            have hstep_clk : evalStackStmt (extractStepStmt d) st (rClk d) = List.replicate T true :=
              (evalStackStmt_extractStep_clk d st).trans hst
            rw [iterEval_succ_left]
            exact ihm _ hstep_clk
      exact hinv (x.length + 1) s3 hs3_clk
    rw [evalStackStmt_loop, hclk_s3a, List.length_replicate]
    exact (iterEval_add (extractStepStmt d) (x.length + 1) T s3).symm
  rw [← hs4_def] at h4
  rcases h4 with ⟨hs4_out, hs4_io, hs4_len, hs4_clk⟩
  change s4 (rOutRev d) = (tapeWord finCfg.2).reverse ++ [] at hs4_out
  rw [hy, List.append_nil] at hs4_out
  rw [hs3_io] at hs4_io
  rw [hs3_len] at hs4_len
  rw [hs3_clk] at hs4_clk
  have h5 := revMoveBound_exec (src := rOutRev d) (dst := rIO d) (by simp [Fin.ext_iff])
    ((x.length + 1) + T) y.reverse s4 hs4_out (by simpa [← hy, List.length_reverse] using htlen)
  set s5 := evalStackStmt (.seq (.loop (rLen1 d) (moveTopStmt (rOutRev d) (rIO d)))
    (.loop (rClk d) (moveTopStmt (rOutRev d) (rIO d)))) s4
  have hs5_def : s5 = iterEval (moveTopStmt (rOutRev d) (rIO d)) ((x.length + 1) + T) s4 := by
    change evalStackStmt (.loop (rClk d) (moveTopStmt (rOutRev d) (rIO d)))
        (evalStackStmt (.loop (rLen1 d) (moveTopStmt (rOutRev d) (rIO d))) s4) = _
    rw [evalStackStmt_loop (rLen1 d) (moveTopStmt (rOutRev d) (rIO d)) s4, hs4_len, List.length_replicate]
    have hclk_s4a : iterEval (moveTopStmt (rOutRev d) (rIO d)) (x.length + 1) s4 (rClk d) =
        List.replicate T true := by
      have hinv : ∀ m (st : StackState (numRegs d)),
          st (rClk d) = List.replicate T true →
          iterEval (moveTopStmt (rOutRev d) (rIO d)) m st (rClk d) = List.replicate T true := by
        intro m; induction m with
        | zero => intro st hst; exact hst
        | succ m ihm =>
            intro st hst
            have hstep_clk : evalStackStmt (moveTopStmt (rOutRev d) (rIO d)) st (rClk d) =
                List.replicate T true := by
              have h1 : rOutRev d ≠ rClk d := by
                intro h; have := congrArg Fin.val h; dsimp [rOutRev, rClk] at this; omega
              have h2 : rIO d ≠ rClk d := by
                intro h; have := congrArg Fin.val h; dsimp [rIO, rClk] at this; omega
              exact (evalStackStmt_moveTop_preserves_clk d _ _ h1 h2 st).trans hst
            rw [iterEval_succ_left]
            exact ihm _ hstep_clk
      exact hinv (x.length + 1) s4 hs4_clk
    rw [evalStackStmt_loop, hclk_s4a, List.length_replicate]
    exact (iterEval_add (moveTopStmt (rOutRev d) (rIO d)) (x.length + 1) T s4).symm
  rw [← hs5_def] at h5
  rw [hs4_io, List.append_nil, List.reverse_reverse] at h5
  exact h5.2.1

end TransducerCompiler

/-! ## Section 3: Completeness & Exact `μ = 0 = FP` Characterization -/

/-- Completeness of Kristiansen & Niggl (2004): every polynomial-time `BinaryMachine` transducer
function (`BMPolyTimeFn f`) is computable by a `μ = 0` imperative stack program (`InStackMuZero f`). -/
theorem bmPolyTimeFn_implies_inStackMuZero {f : Word → Word} (hf : BMPolyTimeFn f) :
    InStackMuZero f := by
  rcases hf with ⟨w⟩
  refine ⟨auxRegs w.deg, bmToStackStmt w.prog w.coeff w.deg, ?_, ?_⟩
  · exact le_of_eq (bmToStackStmt_muZero w.prog w.coeff w.deg)
  · intro x
    exact bmToStackStmt_exec x (f x) (w.spec x)

/-- **Kristiansen & Niggl (2004) Main Theorem (`doi:10.1016/j.tcs.2003.10.016`):**
An imperative stack-program function has garland measure `μ = 0` iff it is computable in polynomial
time (`BMPolyTimeFn`). -/
theorem kristiansen_niggl_muZero_iff_bmPolyTimeFn (f : Word → Word) :
    InStackMuZero f ↔ BMPolyTimeFn f :=
  ⟨inStackMuZero_implies_bmPolyTimeFn, bmPolyTimeFn_implies_inStackMuZero⟩

end PNP.KristiansenNigglCompleteness
