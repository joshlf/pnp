/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.Imbs15BitwiseModelCore
import PNP.Imbs15ConsensusAlgorithmsTheorem

/-!
# Tight Consensus-Number Upper Bounds for Atomic Bitwise Registers (Imbs 2015)

Formalization of the wait-free consensus impossibility proofs, exact consensus numbers, and
boundary witnesses for Sections 5.2–5.4 of:
- Damien Imbs, *"The Synchronization Power of Atomic Bitwise Operations"*,
  *19th International Conference on Principles of Distributed Systems (OPODIS 2015)*,
  LIPIcs Vol. 46, Art. 26, pp. 26:1–26:17, `doi:10.4230/LIPIcs.OPODIS.2015.26`.

## Contents

1. **Critical-Schedule Execution & Indistinguishability Layer (`Section 1`):**
   - `CritSetup`: packaged witness extracted from `lemma8_critical_configuration` in which every
     process is poised to apply a modifying bitwise operation to a single `x`-bit bitwise object `X`.
   - `CritSetup.foldBit`, `CritSetup.exec_nodup`, `CritSetup.contradict_of_foldBit_eq`, and
     `foldBit_eq_of_mem_overwrite`: shared execution-projection and indistinguishability lemmas.
2. **`AND/OR` Upper Bound (`Section 2`, `Lemma 9` & `Theorem 10`):**
   - `complete_k_partite_pairs_card_ge`: complete `k`-partite spanning double-star lower bound
     establishing at least `n - 1` unordered process pairs with distinct forced decisions.
   - `lemma9_andOr_upper_bound`: `2n - 1 ≤ x` necessity for `2 ≤ n` (`CN(AND/OR_x) ≤ (x + 1) / 2`
     for `x ≥ 1`, and `max 1 ((x + 1) / 2)` for all `x : ℕ`).
   - `theorem10_andOr_consensus_number`: exact consensus number `max 1 ((x + 1) / 2)`.
3. **`GF(2)` Parity Pigeonhole & `AND/OR/XOR` Upper Bounds (`Section 3`, `Lemmas 11–12`, `Thm 13`):**
   - `lemma11_gf2_parity_pigeonhole`: indexed-family formulation (`f : ι → Finset S`) avoiding
     deduplication collapse when distinct processes flip identical bit subsets (`[Imbs15-E3]`).
   - `lemma12_bitwise_upper_bound_general`: `n ≤ x` necessity for `2 ≤ n` across arbitrary
     bitwise capability sets, including the `v_i = v_xor` split repair in Claim 2 (`[Imbs15-E2]`),
     non-`P_xor`-unique shared bits (`[Imbs15-P2-2]`), and `|P_xor| = 1` precision (`[Imbs15-P2-3]`).
   - `theorem13_andOrXor_consensus_number`, `theorem13_orXor_consensus_number`, and
     `theorem13_andXor_consensus_number`: exact consensus number `max 1 x`.
4. **Pure `AND`, `OR`, `XOR` Registers and `0`-Bit Boundary (`Section 4`, `§5.4`):**
   - `section54_pureBitOp_consensus_number`: `HasConsensusNumber (pureAllowed kind) x 1` for all
     `x : ℕ` via `applyBit_comm`.
   - `zeroBit_consensus_number_one`: `HasConsensusNumber allowed 0 1` for all `allowed` (`[Imbs15-E1]`).
5. **Executable Boundary Witnesses (`Section 5`):**
   - Finite `decide`-verified witnesses illustrating `[Imbs15-E1..E3]` and `[Imbs15-P2-2..3]`.
-/

set_option autoImplicit false

namespace PNP.Imbs15BitwiseLowerBoundsTheorem

open PNP.Ovens23SwapModelCore
open PNP.Imbs15BitwiseModelCore
open PNP.Imbs15ConsensusAlgorithmsTheorem

/-! ## Section 1: Critical-Schedule Execution and Indistinguishability Layer -/

section CriticalScheduleLayer

/-- Packaged critical multivalent configuration extracted from `lemma8_critical_configuration`:
every process `p : Fin n` is undecided, poised on the same `x`-bit bitwise object `X`, and
modifies `X` in one step while forcing a decision value `valOf p`. -/
structure CritSetup {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    (allowed : BitOpsAllowed) (x : ℕ) (A : DetAlgo n numObj obj Val Val) where
  -- Critical multivalent configuration `E`.
  E : DetConfig A
  -- Shared bitwise object `X` targeted by every process's next step.
  X : Fin numObj
  -- Bitwise register interface certifying `obj X`.
  view : BitwiseView allowed x (obj X)
  -- Decision value forced by each process's next step from `E`.
  valOf : Fin n → Val
  -- Reachability of `E`.
  hReach : A.Reachable E
  -- Multivalence of `E`.
  hMultiv : Multivalent A E
  -- Univalence of each single-step extension `A.step E p`.
  hUnival : ∀ p : Fin n, Univalent A (A.step E p) (valOf p)
  -- Witness of at least two distinct forced decisions.
  hDiff : ∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁
  -- Next operation poised by process `p` on `X`.
  opOf : Fin n → (obj X).Op
  -- Every process is undecided in `E`.
  hDec : ∀ p : Fin n, A.decided (E.procState p) = none
  -- Every process is poised on `⟨X, opOf p⟩` in `E`.
  hAct : ∀ p : Fin n, A.nextAct p (E.procState p) = some ⟨X, opOf p⟩
  -- Every process's poised step changes the state of `X`.
  hMod : ∀ p : Fin n, (A.step E p).objVal X ≠ E.objVal X

/-- Extract a `CritSetup` witness from any wait-free consensus protocol over a `BitwiseSystem`
with `2 ≤ n` and two distinct values `v₀ ≠ v₁ : Val`. -/
noncomputable def CritSetup.ofConsensus {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} (hn : 2 ≤ n)
    {A : DetAlgo n numObj obj Val Val} (hsol : SolvesWaitFreeConsensus A)
    (hsys : BitwiseSystem allowed x obj) {v₀ v₁ : Val} (hne : v₀ ≠ v₁) :
    CritSetup allowed x A := by
  let inp : Fin n → Val := fun i => if i.val = 0 then v₀ else v₁
  have hinp_ne : inp ⟨0, by omega⟩ ≠ inp ⟨1, by omega⟩ := by
    simpa [inp] using hne
  have hbiv0 : Multivalent A (A.initConfig inp) :=
    init_multivalent hn hsol inp hinp_ne
  have h8 := lemma8_critical_configuration hn hsol hsys (A.reachable_init inp) hbiv0
  let E := Classical.choose h8
  have h8_1 := Classical.choose_spec h8
  let X := Classical.choose h8_1
  have h8_2 := Classical.choose_spec h8_1
  let view := Classical.choose h8_2
  have h8_3 := Classical.choose_spec h8_2
  let valOf := Classical.choose h8_3
  have hspec := Classical.choose_spec h8_3
  rcases hspec with ⟨hCE, hEbiv, hvalOf, hdiff, hXspec⟩
  let opOf : Fin n → (obj X).Op := fun p => Classical.choose (hXspec p)
  have hopSpec : ∀ p : Fin n,
      A.decided (E.procState p) = none ∧
      A.nextAct p (E.procState p) = some ⟨X, opOf p⟩ ∧
      (A.step E p).objVal X ≠ E.objVal X :=
    fun p => Classical.choose_spec (hXspec p)
  exact
    { E := E
      X := X
      view := view
      valOf := valOf
      hReach := hCE.reachable (A.reachable_init inp)
      hMultiv := hEbiv
      hUnival := hvalOf
      hDiff := hdiff
      opOf := opOf
      hDec := fun p => (hopSpec p).1
      hAct := fun p => (hopSpec p).2.1
      hMod := fun p => (hopSpec p).2.2 }

/-- Decoded `(kind, mask)` pair of process `p`'s poised bitwise step in `C`. -/
def CritSetup.nextAction {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) (p : Fin n) :
    PureBitOpKind × (Fin x → Bool) :=
  match C.view.opKind (C.opOf p) with
  | .bitOp k m => (k, m)
  | .read => (.and, fun _ => false)

/-- Primitive bitwise modifier kind poised by process `p` in `C`. -/
def CritSetup.nextKind {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (p : Fin n) : PureBitOpKind :=
  (C.nextAction p).1

/-- Bitmask argument poised by process `p` in `C`. -/
def CritSetup.nextMask {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (p : Fin n) : Fin x → Bool :=
  (C.nextAction p).2

/-- Every process's poised step in `C` is classified as a modifier `.bitOp`, never `.read`. -/
theorem CritSetup.opKind_eq_bitOp {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) (p : Fin n) :
    C.view.opKind (C.opOf p) = .bitOp (C.nextKind p) (C.nextMask p) := by
  unfold CritSetup.nextKind CritSetup.nextMask CritSetup.nextAction
  cases h : C.view.opKind (C.opOf p) with
  | read =>
    exfalso
    apply C.hMod p
    unfold DetAlgo.step
    rw [C.hDec p, C.hAct p]
    dsimp only
    simp [C.view.spec_read (C.opOf p) (C.E.objVal C.X) h]
  | bitOp k m => rfl

/-- The modifier kind `C.nextKind p` is permitted by `allowed`. -/
theorem CritSetup.nextKind_allowed {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) (p : Fin n) :
    allowed.allows (C.nextKind p) = true := by
  have ha := C.view.opAllowed (C.opOf p)
  rw [C.opKind_eq_bitOp p] at ha
  exact ha

/-- State-independent response returned by `X` to process `p`'s poised step in `C`. -/
noncomputable def CritSetup.respOf {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (p : Fin n) : (obj C.X).Resp :=
  Classical.choose (C.view.spec_bitOp (C.opOf p) (C.nextKind p) (C.nextMask p)
    (C.opKind_eq_bitOp p))

/-- Bitwise transition and response-independence equation for process `p`'s poised step on `X`. -/
theorem CritSetup.spec_opOf {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (p : Fin n) (d : (obj C.X).Dom) :
    ((obj C.X).spec d (C.opOf p)).2 = C.respOf p ∧
    C.view.domEquiv ((obj C.X).spec d (C.opOf p)).1 =
      applyBitVec (C.nextKind p) (C.view.domEquiv d) (C.nextMask p) :=
  Classical.choose_spec (C.view.spec_bitOp (C.opOf p) (C.nextKind p) (C.nextMask p)
    (C.opKind_eq_bitOp p)) d

/-- Bitwise modifier predicate (`Imbs 2015`, Section 5.1): process `p` can modify bit `b` iff
its poised operation is `and` with `mask b = false`, or `or`/`xor` with `mask b = true`. -/
def CritSetup.canMod {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (p : Fin n) (b : Fin x) : Prop :=
  match C.nextKind p with
  | .and => C.nextMask p b = false
  | .or => C.nextMask p b = true
  | .xor => C.nextMask p b = true

instance {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) (p : Fin n) (b : Fin x) :
    Decidable (C.canMod p b) := by
  unfold CritSetup.canMod
  cases C.nextKind p <;> dsimp <;> infer_instance

/-- If `¬ C.canMod p b`, process `p`'s poised operation leaves bit `b` unchanged. -/
theorem CritSetup.applyBit_eq_of_not_canMod {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) {p : Fin n} {b : Fin x}
    (hnot : ¬ C.canMod p b) (v : Bool) :
    applyBit (C.nextKind p) v (C.nextMask p b) = v := by
  unfold CritSetup.canMod at hnot
  cases hk : C.nextKind p <;> rw [hk] at hnot <;>
    cases hm : C.nextMask p b <;> simp [hm] at hnot <;> simp [applyBit]

/-- If `C.nextKind p ≠ .xor` and `C.canMod p b`, process `p` overwrites bit `b` to a constant
value independent of the prior bit `v₁` vs `v₂`. -/
theorem CritSetup.applyBit_overwrite_of_canMod {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) {p : Fin n} {b : Fin x}
    (hnx : C.nextKind p ≠ .xor) (hmod : C.canMod p b) (v₁ v₂ : Bool) :
    applyBit (C.nextKind p) v₁ (C.nextMask p b) =
      applyBit (C.nextKind p) v₂ (C.nextMask p b) := by
  unfold CritSetup.canMod at hmod
  cases hk : C.nextKind p
  · rw [hk] at hmod; simp [applyBit, hmod]
  · rw [hk] at hmod; simp [applyBit, hmod]
  · exact absurd hk hnx

/-- Pure bit-level effect of executing a sequence `α : List (Fin n)` of poised steps on bit `b`. -/
def CritSetup.foldBit {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) (b : Fin x) : Bool → List (Fin n) → Bool
  | v, [] => v
  | v, p :: α => C.foldBit b (applyBit (C.nextKind p) v (C.nextMask p b)) α

/-- `CritSetup.foldBit` composes across list concatenation. -/
theorem CritSetup.foldBit_append {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) (b : Fin x) (v : Bool)
    (α β : List (Fin n)) :
    C.foldBit b v (α ++ β) = C.foldBit b (C.foldBit b v α) β := by
  induction α generalizing v with
  | nil => rfl
  | cons p α ih => exact ih (applyBit (C.nextKind p) v (C.nextMask p b))

/-- If no process in `α` can modify bit `b`, `foldBit` preserves `v`. -/
theorem CritSetup.foldBit_eq_of_all_not_canMod {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (C : CritSetup allowed x A) {b : Fin x}
    (v : Bool) {α : List (Fin n)} (hnot : ∀ p ∈ α, ¬ C.canMod p b) :
    C.foldBit b v α = v := by
  induction α generalizing v with
  | nil => rfl
  | cons p α ih =>
    simp only [CritSetup.foldBit,
      C.applyBit_eq_of_not_canMod (hnot p List.mem_cons_self) v]
    exact ih v (fun q hq => hnot q (List.mem_cons_of_mem p hq))

/-- If some `p ∈ α` executes an `and`/`or` operation modifying bit `b`, `foldBit` ignores the
initial bit `v₁` vs `v₂` completely. -/
theorem CritSetup.foldBit_eq_of_mem_overwrite {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) {b : Fin x} {α : List (Fin n)}
    {p : Fin n} (hp : p ∈ α) (hnx : C.nextKind p ≠ .xor) (hmod : C.canMod p b)
    (v₁ v₂ : Bool) :
    C.foldBit b v₁ α = C.foldBit b v₂ α := by
  induction α generalizing v₁ v₂ with
  | nil => cases hp
  | cons q α ih =>
    rcases List.mem_cons.1 hp with rfl | hmem
    · simp only [CritSetup.foldBit, C.applyBit_overwrite_of_canMod hnx hmod v₁ v₂]
    · exact ih hmem _ _

/-- Pure `xor` steps count modulo `2`: if every `p ∈ α` executes `.xor`, `foldBit` flips `v` iff
an odd number of elements in `α` can modify bit `b`. -/
theorem CritSetup.foldBit_xor_count {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) {b : Fin x} {α : List (Fin n)}
    (hxor : ∀ p ∈ α, C.nextKind p = .xor) (v : Bool) :
    C.foldBit b v α =
      if (α.countP (fun p => decide (C.canMod p b))) % 2 = 0 then v else !v := by
  induction α generalizing v with
  | nil => simp [CritSetup.foldBit]
  | cons p α ih =>
    have hp : C.nextKind p = .xor := hxor p List.mem_cons_self
    have htail : ∀ q ∈ α, C.nextKind q = .xor := fun q hq => hxor q (List.mem_cons_of_mem p hq)
    simp only [CritSetup.foldBit, List.countP_cons]
    rw [ih htail]
    by_cases hmod : C.canMod p b
    · have hm : C.nextMask p b = true := by
        unfold CritSetup.canMod at hmod; rw [hp] at hmod; exact hmod
      have hbit : applyBit (C.nextKind p) v (C.nextMask p b) = !v := by
        rw [hp, hm]; exact applyBit_xor_true v
      rw [hbit]
      simp only [hmod, decide_true, ↓reduceIte]
      split_ifs with h1 h2 h2
      · omega
      · rfl
      · exact Bool.not_not v
      · omega
    · have hbit : applyBit (C.nextKind p) v (C.nextMask p b) = v :=
        C.applyBit_eq_of_not_canMod hmod v
      rw [hbit]
      simp [hmod]

/-- Master projection theorem for any duplicate-free schedule `α : List (Fin n)` executed from a
configuration `D` matching `C.E.procState` on all processes in `α`:
1. every object `o ≠ C.X` retains its `D` value;
2. bit `b` of `C.X` evolves according to `C.foldBit b _ α`;
3. every process `q ∉ α` retains its `D.procState q`;
4. every process `q ∈ α` ends in `A.stepObj q (C.E.procState q) C.X (C.respOf q)`. -/
theorem CritSetup.exec_nodup {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (C : CritSetup allowed x A) {α : List (Fin n)} (hnd : α.Nodup)
    (D : DetConfig A) (hD : ∀ p ∈ α, D.procState p = C.E.procState p) :
    (∀ o : Fin numObj, o ≠ C.X → (A.exec D α).objVal o = D.objVal o) ∧
    (∀ b : Fin x,
      C.view.domEquiv ((A.exec D α).objVal C.X) b =
        C.foldBit b (C.view.domEquiv (D.objVal C.X) b) α) ∧
    (∀ q : Fin n, q ∉ α → (A.exec D α).procState q = D.procState q) ∧
    (∀ q : Fin n, q ∈ α →
      (A.exec D α).procState q = A.stepObj q (C.E.procState q) C.X (C.respOf q)) := by
  induction α generalizing D with
  | nil =>
    refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun q hq => by cases hq⟩
  | cons p α ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hp_not, hndα⟩
    have hp_st : D.procState p = C.E.procState p := hD p List.mem_cons_self
    have hdec_p : A.decided (D.procState p) = none := by rw [hp_st]; exact C.hDec p
    have hact_p : A.nextAct p (D.procState p) = some ⟨C.X, C.opOf p⟩ := by
      rw [hp_st]; exact C.hAct p
    have hstep_obj_ne : ∀ o : Fin numObj, o ≠ C.X → (A.step D p).objVal o = D.objVal o := by
      intro o ho
      unfold DetAlgo.step
      rw [hdec_p, hact_p]
      simp [ho]
    have hstep_obj_X :
        ∀ b : Fin x, C.view.domEquiv ((A.step D p).objVal C.X) b =
          applyBit (C.nextKind p) (C.view.domEquiv (D.objVal C.X) b) (C.nextMask p b) := by
      intro b
      unfold DetAlgo.step
      rw [hdec_p, hact_p]
      dsimp only
      simp only [↓reduceDIte]
      exact congrArg (fun f => f b) (C.spec_opOf p (D.objVal C.X)).2
    have hstep_proc_self :
        (A.step D p).procState p = A.stepObj p (C.E.procState p) C.X (C.respOf p) := by
      unfold DetAlgo.step
      rw [hdec_p, hact_p]
      dsimp only
      rw [Function.update_self, hp_st, (C.spec_opOf p (D.objVal C.X)).1]
    have hD' : ∀ q ∈ α, (A.step D p).procState q = C.E.procState q := by
      intro q hq
      have hqp : q ≠ p := fun h => hp_not (h ▸ hq)
      rw [A.step_procState_ne D p hqp]
      exact hD q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_ne, ih_X, ih_not, ih_mem⟩ := ih hndα (A.step D p) hD'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      rw [DetAlgo.exec_cons, ih_ne o ho, hstep_obj_ne o ho]
    · intro b
      rw [DetAlgo.exec_cons, ih_X b, hstep_obj_X b]
      rfl
    · intro q hq
      have hqα : q ∉ α := fun h => hq (List.mem_cons_of_mem p h)
      have hqp : q ≠ p := fun h => hq (h ▸ List.mem_cons_self)
      rw [DetAlgo.exec_cons, ih_not q hqα, A.step_procState_ne D p hqp]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hqα
      · rw [DetAlgo.exec_cons, ih_not q hp_not, hstep_proc_self]
      · rw [DetAlgo.exec_cons]
        exact ih_mem q hqα

/-- Indistinguishability contradiction helper: if two duplicate-free non-empty schedules `p :: α'`
and `q :: β'` start with processes forcing distinct values (`C.valOf p ≠ C.valOf q`), agree on
`foldBit` across all bits of `X`, and agree on membership for at least one process `r : Fin n`,
they yield a contradiction. -/
theorem CritSetup.contradict_of_foldBit_eq {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    {p q r : Fin n} {α' β' : List (Fin n)}
    (hndα : (p :: α').Nodup) (hndβ : (q :: β').Nodup)
    (hval : C.valOf p ≠ C.valOf q)
    (hr : r ∈ p :: α' ↔ r ∈ q :: β')
    (hbits : ∀ b : Fin x,
      C.foldBit b (C.view.domEquiv (C.E.objVal C.X) b) (p :: α') =
        C.foldBit b (C.view.domEquiv (C.E.objVal C.X) b) (q :: β')) :
    False := by
  obtain ⟨hα_ne, hα_X, hα_not, hα_mem⟩ := C.exec_nodup hndα C.E (fun _ _ => rfl)
  obtain ⟨hβ_ne, hβ_X, hβ_not, hβ_mem⟩ := C.exec_nodup hndβ C.E (fun _ _ => rfl)
  have hobj_eq : (A.exec C.E (p :: α')).objVal = (A.exec C.E (q :: β')).objVal := by
    funext o
    by_cases ho : o = C.X
    · subst ho
      apply C.view.domEquiv.injective
      funext b
      rw [hα_X b, hβ_X b]
      exact hbits b
    · rw [hα_ne o ho, hβ_ne o ho]
  have hproc_r : (A.exec C.E (p :: α')).procState r = (A.exec C.E (q :: β')).procState r := by
    by_cases hrα : r ∈ p :: α'
    · have hrβ : r ∈ q :: β' := hr.1 hrα
      rw [hα_mem r hrα, hβ_mem r hrβ]
    · have hrβ : r ∉ q :: β' := fun h => hrα (hr.2 h)
      rw [hα_not r hrα, hβ_not r hrβ]
  obtain ⟨t, ht⟩ := hsol.toObstructionFree (A.exec C.E (p :: α'))
    (A.reachable_exec C.hReach (p :: α')) r
  cases hdec :
      A.decided ((A.exec (A.exec (A.step C.E p) α') (List.replicate t r)).procState r) with
  | none => simp [hdec] at ht
  | some v =>
    have hind := A.exec_indist_all_obj (A.exec C.E (p :: α')) (A.exec C.E (q :: β'))
      (List.replicate t r) (P := fun s => s = r)
      (fun s hs => by subst hs; exact hproc_r) hobj_eq
      (fun s hs => List.eq_of_mem_replicate hs)
    have hcan_p : CanDecide A (A.step C.E p) v := by
      refine ⟨α' ++ List.replicate t r, r, ?_⟩
      rw [A.exec_append]
      exact hdec
    have hcan_q : CanDecide A (A.step C.E q) v := by
      refine ⟨β' ++ List.replicate t r, r, ?_⟩
      rw [A.exec_append, ← DetAlgo.exec_cons, ← hind.1 r rfl, DetAlgo.exec_cons]
      exact hdec
    exact hval (((C.hUnival p).2 v hcan_p).symm.trans ((C.hUnival q).2 v hcan_q))

end CriticalScheduleLayer

/-! ## Section 2: Complete `k`-Partite Edge Count, `Lemma 9`, and `Theorem 10` -/

section AndOrLowerBound

/-- Complete `k`-partite spanning double-star lower bound: for any `valOf : Fin n → Val` taking at
least two distinct values, there are at least `n - 1` unordered pairs `{p, q}` with
`valOf p ≠ valOf q`. -/
theorem complete_k_partite_pairs_card_ge {n : ℕ} {Val : Type} [DecidableEq Val]
    (valOf : Fin n → Val) (hdiff : ∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁) :
    n - 1 ≤ (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∀ p ∈ e, ∀ q ∈ e, p ≠ q → valOf p ≠ valOf q)).card := by
  classical
  rcases hdiff with ⟨p₀, p₁, hp01⟩
  let E := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∀ p ∈ e, ∀ q ∈ e, p ≠ q → valOf p ≠ valOf q)
  let A : Finset (Fin n) := Finset.univ.filter (fun p => valOf p = valOf p₀)
  let B : Finset (Fin n) := Finset.univ.filter (fun p => valOf p ≠ valOf p₀)
  let EA : Finset (Finset (Fin n)) := (A.erase p₀).image (fun a => ({a, p₁} : Finset (Fin n)))
  let EB : Finset (Finset (Fin n)) := B.image (fun b => ({p₀, b} : Finset (Fin n)))
  have hp0A : p₀ ∈ A := by simp [A]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hpB
    exact hpB hpA
  have hAB_union : A ∪ B = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    tauto
  have hAB_card : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
  have hEA_sub : EA ⊆ E := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨a, ha, rfl⟩
    have haA : valOf a = valOf p₀ := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ha)).2
    have hap1 : a ≠ p₁ := fun h => hp01 (by rw [← haA, h])
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨Finset.card_pair hap1, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [haA]; exact hp01
    · rw [haA]; exact hp01.symm
    · exact absurd rfl hxy
  have hEB_sub : EB ⊆ E := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨b, hb, rfl⟩
    have hbB : valOf b ≠ valOf p₀ := (Finset.mem_filter.1 hb).2
    have hp0b : p₀ ≠ b := fun h => hbB (by rw [h])
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨Finset.card_pair hp0b, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hbB.symm
    · exact hbB
    · exact absurd rfl hxy
  have hEA_inj : ∀ a₁ ∈ A.erase p₀, ∀ a₂ ∈ A.erase p₀,
      ({a₁, p₁} : Finset (Fin n)) = {a₂, p₁} → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha1A : valOf a₁ = valOf p₀ := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ha₁)).2
    have hmem : a₁ ∈ ({a₂, p₁} : Finset (Fin n)) := by rw [← heq]; simp
    rcases Finset.mem_insert.1 hmem with h1 | h1
    · exact h1
    · have : a₁ = p₁ := Finset.mem_singleton.1 h1
      exact absurd (ha1A ▸ congrArg valOf this) hp01
  have hEB_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      ({p₀, b₁} : Finset (Fin n)) = {p₀, b₂} → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hb1B : valOf b₁ ≠ valOf p₀ := (Finset.mem_filter.1 hb₁).2
    have hmem : b₁ ∈ ({p₀, b₂} : Finset (Fin n)) := by rw [← heq]; simp
    rcases Finset.mem_insert.1 hmem with h1 | h1
    · exact absurd (congrArg valOf h1) hb1B
    · exact Finset.mem_singleton.1 h1
  have hEAEB_disj : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.1 heA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 heB with ⟨b, hb, heq⟩
    have ha_ne : a ≠ p₀ := Finset.ne_of_mem_erase ha
    have hbB : valOf b ≠ valOf p₀ := (Finset.mem_filter.1 hb).2
    have hp0_mem : p₀ ∈ ({a, p₁} : Finset (Fin n)) := by rw [← heq]; simp
    rcases Finset.mem_insert.1 hp0_mem with h1 | h1
    · exact ha_ne h1.symm
    · exact hp01 (congrArg valOf (Finset.mem_singleton.1 h1))
  have hEA_card : EA.card = A.card - 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h => hEA_inj x hx y hy h),
      Finset.card_erase_of_mem hp0A]
  have hEB_card : EB.card = B.card :=
    Finset.card_image_of_injOn (fun x hx y hy h => hEB_inj x hx y hy h)
  have hA_pos : 1 ≤ A.card := Finset.card_pos.2 ⟨p₀, hp0A⟩
  have hle : (EA ∪ EB).card ≤ E.card := Finset.card_le_card (Finset.union_subset hEA_sub hEB_sub)
  rw [Finset.card_union_of_disjoint hEAEB_disj, hEA_card, hEB_card] at hle
  change n - 1 ≤ E.card
  omega

/-- Claim 1 of `Lemma 9`: when every process executes an `and` or `or` operation in critical
configuration `C`, each process `p_i` has a private bit `b` modifiable only by `p_i`. -/
private theorem crit_priv_bit_of_nonxor {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    (hnonxor : ∀ p : Fin n, C.nextKind p ≠ .xor) (p_i : Fin n) :
    ∃ b : Fin x, C.canMod p_i b ∧ ∀ q : Fin n, q ≠ p_i → ¬ C.canMod q b := by
  by_contra hnone
  push Not at hnone
  obtain ⟨p₀, p₁, hdiff⟩ := C.hDiff
  have hexj : ∃ p_j : Fin n, C.valOf p_i ≠ C.valOf p_j := by
    by_cases h0 : C.valOf p_i = C.valOf p₀
    · exact ⟨p₁, h0 ▸ hdiff⟩
    · exact ⟨p₀, h0⟩
  obtain ⟨p_j, hij⟩ := hexj
  have hpji : p_j ≠ p_i := fun h => hij (congrArg C.valOf h.symm)
  let othersFin : Finset (Fin n) := (Finset.univ.erase p_i).erase p_j
  let others : List (Fin n) := othersFin.toList
  have hothers_nd : others.Nodup := Finset.nodup_toList othersFin
  have hmem_others : ∀ q : Fin n, q ∈ others ↔ q ≠ p_i ∧ q ≠ p_j := by
    intro q
    simp [others, othersFin, Finset.mem_erase, and_comm]
  have hpi_not_others : p_i ∉ others := fun h => (hmem_others p_i).1 h |>.1 rfl
  have hpj_not_others : p_j ∉ others := fun h => (hmem_others p_j).1 h |>.2 rfl
  have hndβ : (p_j :: others).Nodup := List.nodup_cons.2 ⟨hpj_not_others, hothers_nd⟩
  have hndα : (p_i :: p_j :: others).Nodup := by
    refine List.nodup_cons.2 ⟨?_, hndβ⟩
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hpji h.symm
    · exact hpi_not_others h
  refine C.contradict_of_foldBit_eq hsol (p := p_i) (q := p_j) (r := p_j)
    (α' := p_j :: others) (β' := others) hndα hndβ hij ?_ ?_
  · simp
  · intro b
    by_cases hmod_i : C.canMod p_i b
    · obtain ⟨q, hqi, hmod_q⟩ := hnone b hmod_i
      have hq_in : q ∈ p_j :: others := by
        by_cases hqj : q = p_j
        · subst hqj; exact List.mem_cons_self
        · exact List.mem_cons_of_mem p_j ((hmem_others q).2 ⟨hqi, hqj⟩)
      simp only [CritSetup.foldBit]
      exact C.foldBit_eq_of_mem_overwrite hq_in (hnonxor q) hmod_q _ _
    · simp only [CritSetup.foldBit, C.applyBit_eq_of_not_canMod hmod_i]

/-- Claim 2 of `Lemma 9`: for each pair `{p_i, p_j}` forcing distinct decisions in a pure
`and`/`or` critical configuration, there is a bit modifiable solely by `p_i` and `p_j`. -/
private theorem crit_pair_bit_of_nonxor {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    (hnonxor : ∀ p : Fin n, C.nextKind p ≠ .xor)
    {p_i p_j : Fin n} (hij : C.valOf p_i ≠ C.valOf p_j) :
    ∃ b : Fin x, C.canMod p_i b ∧ C.canMod p_j b ∧
      ∀ q : Fin n, q ≠ p_i → q ≠ p_j → ¬ C.canMod q b := by
  by_contra hnone
  push Not at hnone
  have hpij : p_i ≠ p_j := fun h => hij (congrArg C.valOf h)
  let othersFin : Finset (Fin n) := (Finset.univ.erase p_i).erase p_j
  let others : List (Fin n) := othersFin.toList
  have hothers_nd : others.Nodup := Finset.nodup_toList othersFin
  have hmem_others : ∀ q : Fin n, q ∈ others ↔ q ≠ p_i ∧ q ≠ p_j := by
    intro q
    simp [others, othersFin, Finset.mem_erase, and_comm]
  have hpi_not_others : p_i ∉ others := fun h => (hmem_others p_i).1 h |>.1 rfl
  have hpj_not_others : p_j ∉ others := fun h => (hmem_others p_j).1 h |>.2 rfl
  have hndα : (p_i :: p_j :: others).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hpj_not_others, hothers_nd⟩⟩
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hpij h
    · exact hpi_not_others h
  have hndβ : (p_j :: p_i :: others).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hpi_not_others, hothers_nd⟩⟩
    intro hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hpij h.symm
    · exact hpj_not_others h
  refine C.contradict_of_foldBit_eq hsol (p := p_i) (q := p_j) (r := p_i)
    (α' := p_j :: others) (β' := p_i :: others) hndα hndβ hij ?_ ?_
  · simp
  · intro b
    by_cases hmi : C.canMod p_i b
    · by_cases hmj : C.canMod p_j b
      · obtain ⟨q, hqi, hqj, hmq⟩ := hnone b hmi hmj
        have hq_in : q ∈ others := (hmem_others q).2 ⟨hqi, hqj⟩
        change C.foldBit b _ (([p_i, p_j] ++ others)) = C.foldBit b _ (([p_j, p_i] ++ others))
        rw [C.foldBit_append, C.foldBit_append]
        exact C.foldBit_eq_of_mem_overwrite hq_in (hnonxor q) hmq _ _
      · simp only [CritSetup.foldBit, C.applyBit_eq_of_not_canMod hmj]
    · simp only [CritSetup.foldBit, C.applyBit_eq_of_not_canMod hmi]

/-- Core `2n - 1 ≤ x` bit-width lower bound from any critical configuration in which all
poised steps are `.and` or `.or`. -/
private theorem crit_nonxor_width_lb {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hn : 2 ≤ n) (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    (hnonxor : ∀ p : Fin n, C.nextKind p ≠ .xor) :
    2 * n - 1 ≤ x := by
  classical
  let privBits : Finset (Fin x) := Finset.univ.filter
    (fun b => ∃ p : Fin n, C.canMod p b ∧ ∀ q : Fin n, q ≠ p → ¬ C.canMod q b)
  let diffPairs : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∀ p ∈ e, ∀ q ∈ e, p ≠ q → C.valOf p ≠ C.valOf q)
  let pairBits : Finset (Fin x) := Finset.univ.filter
    (fun b => ∃ p q : Fin n, p ≠ q ∧ C.valOf p ≠ C.valOf q ∧
      C.canMod p b ∧ C.canMod q b ∧ ∀ r : Fin n, r ≠ p → r ≠ q → ¬ C.canMod r b)
  have hpriv_ge : n ≤ privBits.card := by
    have hex : ∀ p : Fin n, ∃ b : Fin x,
        C.canMod p b ∧ ∀ q : Fin n, q ≠ p → ¬ C.canMod q b :=
      fun p => crit_priv_bit_of_nonxor hsol C hnonxor p
    choose f hf using hex
    have hsub : Finset.image f Finset.univ ⊆ privBits := by
      intro b hb
      rcases Finset.mem_image.1 hb with ⟨p, _, rfl⟩
      simp only [privBits, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hf p⟩
    have hinj : ∀ p₁ ∈ (Finset.univ : Finset (Fin n)),
        ∀ p₂ ∈ (Finset.univ : Finset (Fin n)), f p₁ = f p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ heq
      by_contra hne
      have hm1 : C.canMod p₁ (f p₁) := (hf p₁).1
      rw [heq] at hm1
      exact (hf p₂).2 p₁ hne hm1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hpair_ge : diffPairs.card ≤ pairBits.card := by
    let modSet : Fin x → Finset (Fin n) := fun b => Finset.univ.filter (fun p => C.canMod p b)
    have hsurj : ∀ e ∈ diffPairs, ∃ b ∈ pairBits, modSet b = e := by
      intro e he
      simp only [diffPairs, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at he
      rcases he with ⟨he2, he_diff⟩
      rcases Finset.card_eq_two.1 he2 with ⟨p, q, hpq, rfl⟩
      have hvpq : C.valOf p ≠ C.valOf q := he_diff p (by simp) q (by simp) hpq
      obtain ⟨b, hmp, hmq, hrest⟩ := crit_pair_bit_of_nonxor hsol C hnonxor hvpq
      refine ⟨b, ?_, ?_⟩
      · simp only [pairBits, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p, q, hpq, hvpq, hmp, hmq, hrest⟩
      · ext r
        simp only [modSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hmr
          by_contra hnot
          push Not at hnot
          exact hrest r hnot.1 hnot.2 hmr
        · rintro (rfl | rfl)
          · exact hmp
          · exact hmq
    have himg : diffPairs ⊆ pairBits.image modSet := by
      intro e he
      obtain ⟨b, hb, hbe⟩ := hsurj e he
      exact Finset.mem_image.2 ⟨b, hb, hbe⟩
    exact le_trans (Finset.card_le_card himg) Finset.card_image_le
  have hpairs_ge : n - 1 ≤ diffPairs.card :=
    complete_k_partite_pairs_card_ge C.valOf C.hDiff
  have hdisj : Disjoint privBits pairBits := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [privBits, Finset.mem_filter, Finset.mem_univ, true_and] at hb1
    simp only [pairBits, Finset.mem_filter, Finset.mem_univ, true_and] at hb2
    rcases hb1 with ⟨r, _, huniq⟩
    rcases hb2 with ⟨p, q, hpq, _, hmp, hmq, _⟩
    by_cases hrp : p = r
    · exact huniq q (hrp ▸ hpq.symm) hmq
    · exact huniq p hrp hmp
  have hsub_univ : privBits ∪ pairBits ⊆ Finset.univ := Finset.subset_univ _
  have hcard_univ := Finset.card_le_card hsub_univ
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard_univ
  omega

/-- **Imbs (2015) Lemma 9 (general form):** no system of read/write registers and `x`-bit
`AND/OR` registers can solve wait-free consensus for `n > max 1 ((x + 1) / 2)` processes
whenever `Val` has at least two distinct values. -/
theorem lemma9_andOr_upper_bound {x n : ℕ} {Val : Type}
    (hgt : max 1 ((x + 1) / 2) < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable andOrAllowed x n Val := by
  rintro ⟨numObj, obj, hsys, A, hsol⟩
  have hn2 : 2 ≤ n := by have := le_max_left 1 ((x + 1) / 2); omega
  rcases hne with ⟨v₀, v₁, hv01⟩
  let C := CritSetup.ofConsensus hn2 hsol hsys hv01
  have hnonxor : ∀ p : Fin n, C.nextKind p ≠ .xor := by
    intro p hxp
    have ha := C.nextKind_allowed p
    rw [hxp] at ha
    simp [andOrAllowed, BitOpsAllowed.allows] at ha
  have hlb : 2 * n - 1 ≤ x := crit_nonxor_width_lb hn2 hsol C hnonxor
  have hright : (x + 1) / 2 < n := lt_of_le_of_lt (le_max_right 1 ((x + 1) / 2)) hgt
  omega

/-- **Imbs (2015) Lemma 9 (`1 ≤ x`):** `x`-bit `AND/OR` registers have consensus number at most
`(x + 1) / 2` (`1 ≤ x`). -/
theorem lemma9_andOr_upper_bound_pos {x n : ℕ} {Val : Type}
    (hx : 1 ≤ x) (hgt : (x + 1) / 2 < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable andOrAllowed x n Val :=
  lemma9_andOr_upper_bound (by rw [Nat.max_eq_right (by omega)]; exact hgt) hne

/-- **Imbs (2015) Theorem 10 (`1 ≤ x`):** shared `x`-bit `AND/OR` registers have wait-free
consensus number exactly `⌊(x + 1) / 2⌋` for every `1 ≤ x`. -/
theorem theorem10_andOr_consensus_number {x : ℕ} (hx : 1 ≤ x) :
    HasConsensusNumber andOrAllowed x ((x + 1) / 2) := by
  constructor
  · intro Val n hn1 hn
    exact corollary5_andOr_cn_ge hx Val hn1 (le_trans hn (le_max_right 1 ((x + 1) / 2)))
  · intro Val n hgt hne
    exact lemma9_andOr_upper_bound_pos hx hgt hne

/-- **Imbs (2015) Theorem 10 (all `x : ℕ`, `[Imbs15-E1]`):** shared `x`-bit `AND/OR` registers
have exact consensus number `max 1 ((x + 1) / 2)` for every bit width `x : ℕ`. -/
theorem theorem10_andOr_consensus_number_all (x : ℕ) :
    HasConsensusNumber andOrAllowed x (max 1 ((x + 1) / 2)) := by
  constructor
  · intro Val n hn1 hn
    by_cases hx : 1 ≤ x
    · exact corollary5_andOr_cn_ge hx Val hn1 hn
    · have hx0 : x = 0 := by omega
      subst hx0
      have hn_eq : n = 1 := by simp at hn; omega
      subst hn_eq
      exact bitwiseConsensusSolvable_one andOrAllowed 0 Val
  · intro Val n hgt hne
    exact lemma9_andOr_upper_bound hgt hne

end AndOrLowerBound

/-! ## Section 3: `GF(2)` Parity Pigeonhole (`Lemma 11`), `Lemma 12`, and `Theorem 13` -/

section XorLowerBound

/-- **Imbs (2015) Lemma 11 (`GF(2)` Parity Pigeonhole, indexed-family form `[Imbs15-E3]`):**
for any finite index type `ι` and finite set `S` with `Fintype.card S < Fintype.card ι`, every
indexed family `f : ι → Finset S` admits a nonempty subset `T : Finset ι` such that every
`s : S` belongs to an even number of sets `f i` for `i ∈ T`. -/
theorem lemma11_gf2_parity_pigeonhole {ι S : Type} [Fintype ι] [Fintype S]
    [DecidableEq ι] [DecidableEq S]
    (hlt : Fintype.card S < Fintype.card ι) (f : ι → Finset S) :
    ∃ T : Finset ι, T.Nonempty ∧
      ∀ s : S, Even (T.filter (fun i => s ∈ f i)).card := by
  let sig : Finset ι → (S → Bool) := fun B s =>
    decide ((B.filter (fun i => s ∈ f i)).card % 2 = 1)
  have hcard_lt : Fintype.card (S → Bool) < Fintype.card (Finset ι) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_finset]
    exact Nat.pow_lt_pow_right (by omega) hlt
  obtain ⟨B, C, hBC, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt
  let B' := B \ C
  let C' := C \ B
  refine ⟨B' ∪ C', ?_, ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hBC (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.1 hemp.2))
  · intro s
    let p : ι → Prop := fun i => s ∈ f i
    have hdisj_BC' : Disjoint B' C' := by
      rw [Finset.disjoint_left]
      intro i hiB hiC
      exact (Finset.mem_sdiff.1 hiC).2 (Finset.mem_sdiff.1 hiB).1
    have hdisj_BI : Disjoint B' (B ∩ C) := by
      rw [Finset.disjoint_left]
      intro i hiB hiI
      exact (Finset.mem_sdiff.1 hiB).2 (Finset.mem_inter.1 hiI).2
    have hdisj_CI : Disjoint C' (B ∩ C) := by
      rw [Finset.disjoint_left]
      intro i hiC hiI
      exact (Finset.mem_sdiff.1 hiC).2 (Finset.mem_inter.1 hiI).1
    have hB_split : B = B' ∪ (B ∩ C) := by
      ext i
      simp only [B', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hC_split : C = C' ∪ (B ∩ C) := by
      ext i
      simp only [C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hB_card : (B.filter p).card = (B'.filter p).card + ((B ∩ C).filter p).card := by
      conv_lhs => rw [hB_split, Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BI)
    have hC_card : (C.filter p).card = (C'.filter p).card + ((B ∩ C).filter p).card := by
      conv_lhs => rw [hC_split, Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_CI)
    have hT_card : ((B' ∪ C').filter p).card = (B'.filter p).card + (C'.filter p).card := by
      rw [Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BC')
    have hsig_s : (B.filter p).card % 2 = 1 ↔ (C.filter p).card % 2 = 1 := by
      have hs := congrArg (fun g => g s) hsig
      simpa [sig, p] using hs
    have hmod_eq : (B.filter p).card % 2 = (C.filter p).card % 2 := by
      have h1 : (B.filter p).card % 2 = 0 ∨ (B.filter p).card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : (C.filter p).card % 2 = 0 ∨ (C.filter p).card % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · rw [h1, h2] at hsig_s; exact absurd hsig_s (by decide)
      · rw [h1, h2] at hsig_s; exact absurd hsig_s (by decide)
      · omega
    rw [hB_card, hC_card] at hmod_eq
    have heven_mod : ((B' ∪ C').filter p).card % 2 = 0 := by omega
    exact Nat.even_iff.2 heven_mod

/-- Convenience specialization of `Lemma 11` directly on `Finset α` and `Finset β`. -/
theorem lemma11_gf2_parity_pigeonhole_finset {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : Finset α} {S : Finset β} (hlt : S.card < P.card) (f : α → Finset β) :
    ∃ T : Finset α, T.Nonempty ∧ T ⊆ P ∧
      ∀ s ∈ S, Even (T.filter (fun i => s ∈ f i)).card := by
  let hlt' : Fintype.card {s : β // s ∈ S} < Fintype.card {i : α // i ∈ P} := by
    simpa [Fintype.card_coe] using hlt
  let f' : {i : α // i ∈ P} → Finset {s : β // s ∈ S} :=
    fun i => Finset.univ.filter (fun s => s.1 ∈ f i.1)
  obtain ⟨T', hT'ne, hT'even⟩ := lemma11_gf2_parity_pigeonhole hlt' f'
  refine ⟨T'.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · rcases hT'ne with ⟨i, hi⟩
    exact ⟨i.1, Finset.mem_map.2 ⟨i, hi, rfl⟩⟩
  · intro x hx
    rcases Finset.mem_map.1 hx with ⟨i, _, rfl⟩
    exact i.2
  · intro s hs
    have hcard_eq :
        ((T'.map ⟨Subtype.val, Subtype.val_injective⟩).filter (fun i => s ∈ f i)).card =
          (T'.filter (fun i => ⟨s, hs⟩ ∈ f' i)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, by
        rcases Finset.mem_map.1 (Finset.mem_filter.1 hx).1 with ⟨i, _, rfl⟩
        exact i.2⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxmap, hxs⟩
        rcases Finset.mem_map.1 hxmap with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, f', Finset.mem_univ, true_and]
        exact ⟨hi, hxs⟩
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨i, hiP⟩ hi
        rcases Finset.mem_filter.1 hi with ⟨hiT, his⟩
        simp only [f', Finset.mem_filter, Finset.mem_univ, true_and] at his
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨⟨i, hiP⟩, hiT, rfl⟩, his⟩, rfl⟩
    rw [hcard_eq]
    exact hT'even ⟨s, hs⟩

/-- In a critical configuration `C`, all processes whose next step is `.xor` force the exact same
decision value `v_xor`. -/
private theorem crit_xor_all_same_val {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    {p q : Fin n} (hp : C.nextKind p = .xor) (hq : C.nextKind q = .xor) :
    C.valOf p = C.valOf q := by
  by_contra hne
  have hpq : p ≠ q := fun h => hne (congrArg C.valOf h)
  have hndα : [p, q].Nodup := by simp [hpq]
  have hndβ : [q, p].Nodup := by simp [hpq.symm]
  refine C.contradict_of_foldBit_eq hsol (p := p) (q := q) (r := p)
    (α' := [q]) (β' := [p]) hndα hndβ hne ?_ ?_
  · simp
  · intro b
    simp only [CritSetup.foldBit, hp, hq]
    exact applyBit_comm .xor _ (C.nextMask p b) (C.nextMask q b)

/-- Claim 1 of `Lemma 12`: when `P_xor` is nonempty, there are at least `|P_xor|` bits modified by
some process in `P_xor` and by no process outside `P_xor`. -/
private theorem crit_xor_claim1 {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    (Pxor : Finset (Fin n)) (hPxor_def : ∀ p : Fin n, p ∈ Pxor ↔ C.nextKind p = .xor)
    {v_xor : Val} (hv_xor : ∀ p ∈ Pxor, C.valOf p = v_xor)
    {p_ne : Fin n} (hp_ne_val : C.valOf p_ne ≠ v_xor) :
    Pxor.card ≤ (Finset.univ.filter
      (fun b : Fin x => (∃ p ∈ Pxor, C.canMod p b) ∧ ∀ q ∉ Pxor, ¬ C.canMod q b)).card := by
  classical
  let Sxor : Finset (Fin x) := Finset.univ.filter
    (fun b : Fin x => (∃ p ∈ Pxor, C.canMod p b) ∧ ∀ q ∉ Pxor, ¬ C.canMod q b)
  change Pxor.card ≤ Sxor.card
  by_contra hlt
  have hlt' : Sxor.card < Pxor.card := Nat.lt_of_not_ge hlt
  let f : Fin n → Finset (Fin x) := fun p => Finset.univ.filter (fun b => C.canMod p b)
  obtain ⟨T, hTne, hTP, hTeven⟩ := lemma11_gf2_parity_pigeonhole_finset hlt' f
  have hp_ne_not : p_ne ∉ Pxor := fun h => hp_ne_val (hv_xor p_ne h)
  let nonXorFin : Finset (Fin n) := Finset.univ.filter (fun q => q ∉ Pxor ∧ q ≠ p_ne)
  let others : List (Fin n) := nonXorFin.toList
  have hothers_nd : others.Nodup := Finset.nodup_toList nonXorFin
  have hmem_others : ∀ q : Fin n, q ∈ others ↔ q ∉ Pxor ∧ q ≠ p_ne := by
    intro q
    simp [others, nonXorFin]
  have hp_ne_not_others : p_ne ∉ others := fun h => (hmem_others p_ne).1 h |>.2 rfl
  have hpxor_nd : T.toList.Nodup := Finset.nodup_toList T
  have hpxor_ne : T.toList ≠ [] := by
    intro hemp
    rcases hTne with ⟨p₀, hp₀⟩
    have : p₀ ∈ T.toList := Finset.mem_toList.2 hp₀
    rw [hemp] at this
    cases this
  cases hpx : T.toList with
  | nil => exact absurd hpx hpxor_ne
  | cons p₀ pxorTail =>
    have hp₀T : p₀ ∈ T := Finset.mem_toList.1 (by rw [hpx]; exact List.mem_cons_self)
    have hp₀Pxor : p₀ ∈ Pxor := hTP hp₀T
    have hp₀_val : C.valOf p₀ ≠ C.valOf p_ne := by
      rw [hv_xor p₀ hp₀Pxor]
      exact hp_ne_val.symm
    have hndβ : (p_ne :: others).Nodup := List.nodup_cons.2 ⟨hp_ne_not_others, hothers_nd⟩
    have hndα : (p₀ :: (pxorTail ++ p_ne :: others)).Nodup := by
      have hsub : ∀ q ∈ p₀ :: pxorTail, q ∈ Pxor := by
        intro q hq
        rw [← hpx] at hq
        exact hTP (Finset.mem_toList.1 hq)
      have hdisj : List.Disjoint (p₀ :: pxorTail) (p_ne :: others) := by
        intro q hq1 hq2
        have hqP := hsub q hq1
        rcases List.mem_cons.1 hq2 with rfl | hq_o
        · exact hp_ne_not hqP
        · exact (hmem_others q).1 hq_o |>.1 hqP
      rw [← List.cons_append]
      exact List.Nodup.append (hpx ▸ hpxor_nd) hndβ hdisj
    refine C.contradict_of_foldBit_eq hsol (p := p₀) (q := p_ne) (r := p_ne)
      (α' := pxorTail ++ p_ne :: others) (β' := others) hndα hndβ hp₀_val ?_ ?_
    · simp
    · intro b
      change C.foldBit b _ ((p₀ :: pxorTail) ++ p_ne :: others) =
        C.foldBit b _ (p_ne :: others)
      rw [C.foldBit_append]
      by_cases hex_nonxor : ∃ q ∉ Pxor, C.canMod q b
      · obtain ⟨q, hqnot, hqmod⟩ := hex_nonxor
        have hq_in : q ∈ p_ne :: others := by
          by_cases hqne : q = p_ne
          · subst hqne; exact List.mem_cons_self
          · exact List.mem_cons_of_mem p_ne ((hmem_others q).2 ⟨hqnot, hqne⟩)
        have hq_nx : C.nextKind q ≠ .xor := fun h => hqnot ((hPxor_def q).2 h)
        exact C.foldBit_eq_of_mem_overwrite hq_in hq_nx hqmod _ _
      · push Not at hex_nonxor
        have hpxor_sub : ∀ p ∈ (p₀ :: pxorTail), C.nextKind p = .xor := by
          intro p hp
          rw [← hpx] at hp
          exact (hPxor_def p).1 (hTP (Finset.mem_toList.1 hp))
        have hzero : C.foldBit b (C.view.domEquiv (C.E.objVal C.X) b) (p₀ :: pxorTail) =
            C.view.domEquiv (C.E.objVal C.X) b := by
          by_cases hex_xor : ∃ p ∈ Pxor, C.canMod p b
          · have hbS : b ∈ Sxor := by
              simp only [Sxor, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hex_xor, hex_nonxor⟩
            have heven := hTeven b hbS
            have hcnt_eq : (p₀ :: pxorTail).countP (fun p => decide (C.canMod p b)) =
                (T.filter (fun i => b ∈ f i)).card := by
              rw [← hpx]
              have hnodup_f : (T.toList.filter (fun p => decide (C.canMod p b))).Nodup :=
                List.Nodup.filter _ hpxor_nd
              rw [List.countP_eq_length_filter]
              have hset : (T.toList.filter (fun p => decide (C.canMod p b))).toFinset =
                  T.filter (fun i => b ∈ f i) := by
                ext i
                simp [f]
              rw [← hset, List.toFinset_card_of_nodup hnodup_f]
            rw [C.foldBit_xor_count hpxor_sub, hcnt_eq, Nat.even_iff.1 heven]
            rfl
          · push Not at hex_xor
            apply C.foldBit_eq_of_all_not_canMod
            intro p hp
            rw [← hpx] at hp
            exact hex_xor p (hTP (Finset.mem_toList.1 hp))
        rw [hzero]

/-- Claim 2 of `Lemma 12` (repaired with explicit `v_i = v_xor` case split `[Imbs15-E2]`,
`[Imbs15-P2-2]`): for each process `p_i ∉ P_xor`, there is a bit `b` such that `p_i` is the unique
process outside `P_xor` that can modify `b`. -/
private theorem crit_xor_claim2 {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A)
    (Pxor : Finset (Fin n)) (hPxor_def : ∀ p : Fin n, p ∈ Pxor ↔ C.nextKind p = .xor)
    (hPxor_ne : Pxor.Nonempty)
    {v_xor : Val} (hv_xor : ∀ p ∈ Pxor, C.valOf p = v_xor)
    {p_ne : Fin n} (hp_ne_val : C.valOf p_ne ≠ v_xor)
    {p_i : Fin n} (_hpi_not : p_i ∉ Pxor) :
    ∃ b : Fin x, C.canMod p_i b ∧ ∀ q : Fin n, q ∉ Pxor → q ≠ p_i → ¬ C.canMod q b := by
  by_contra hnone
  push Not at hnone
  have hp_ne_not : p_ne ∉ Pxor := fun h => hp_ne_val (hv_xor p_ne h)
  by_cases hvi : C.valOf p_i = v_xor
  · -- `[Imbs15-E2]` branch when `valOf p_i = v_xor`: pit `p_i` against `p_ne` (`valOf p_ne ≠ v_xor`).
    have hpi_pk : p_i ≠ p_ne := fun h => hp_ne_val (h ▸ hvi)
    let othersFin : Finset (Fin n) := Finset.univ.filter
      (fun q => q ∉ Pxor ∧ q ≠ p_i ∧ q ≠ p_ne)
    let others : List (Fin n) := othersFin.toList
    have hothers_nd : others.Nodup := Finset.nodup_toList othersFin
    have hmem_others : ∀ q : Fin n, q ∈ others ↔ q ∉ Pxor ∧ q ≠ p_i ∧ q ≠ p_ne := by
      intro q; simp [others, othersFin]
    have hpi_not_others : p_i ∉ others := fun h => (hmem_others p_i).1 h |>.2.1 rfl
    have hpk_not_others : p_ne ∉ others := fun h => (hmem_others p_ne).1 h |>.2.2 rfl
    have hndβ : (p_ne :: others).Nodup := List.nodup_cons.2 ⟨hpk_not_others, hothers_nd⟩
    have hndα : (p_i :: p_ne :: others).Nodup := by
      refine List.nodup_cons.2 ⟨?_, hndβ⟩
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hpi_pk h
      · exact hpi_not_others h
    refine C.contradict_of_foldBit_eq hsol (p := p_i) (q := p_ne) (r := p_ne)
      (α' := p_ne :: others) (β' := others) hndα hndβ (hvi ▸ hp_ne_val.symm) ?_ ?_
    · simp
    · intro b
      by_cases hmod_i : C.canMod p_i b
      · obtain ⟨q, hqnot, hqi, hqmod⟩ := hnone b hmod_i
        have hq_in : q ∈ p_ne :: others := by
          by_cases hqk : q = p_ne
          · subst hqk; exact List.mem_cons_self
          · exact List.mem_cons_of_mem p_ne ((hmem_others q).2 ⟨hqnot, hqi, hqk⟩)
        have hq_nx : C.nextKind q ≠ .xor := fun h => hqnot ((hPxor_def q).2 h)
        simp only [CritSetup.foldBit]
        exact C.foldBit_eq_of_mem_overwrite hq_in hq_nx hqmod _ _
      · simp only [CritSetup.foldBit, C.applyBit_eq_of_not_canMod hmod_i]
  · -- Branch when `valOf p_i ≠ v_xor`: pit `p_i` against `p_j ∈ P_xor`.
    obtain ⟨p_j, hpj⟩ := hPxor_ne
    have hij : C.valOf p_i ≠ C.valOf p_j := by rw [hv_xor p_j hpj]; exact hvi
    have hpij : p_i ≠ p_j := fun h => hij (congrArg C.valOf h)
    let othersFin : Finset (Fin n) := Finset.univ.filter (fun q => q ∉ Pxor ∧ q ≠ p_i)
    let others : List (Fin n) := othersFin.toList
    have hothers_nd : others.Nodup := Finset.nodup_toList othersFin
    have hmem_others : ∀ q : Fin n, q ∈ others ↔ q ∉ Pxor ∧ q ≠ p_i := by
      intro q; simp [others, othersFin]
    have hpi_not_others : p_i ∉ others := fun h => (hmem_others p_i).1 h |>.2 rfl
    have hpj_not_others : p_j ∉ others := fun h => (hmem_others p_j).1 h |>.1 hpj
    have hndβ : (p_j :: others).Nodup := List.nodup_cons.2 ⟨hpj_not_others, hothers_nd⟩
    have hndα : (p_i :: p_j :: others).Nodup := by
      refine List.nodup_cons.2 ⟨?_, hndβ⟩
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hpij h
      · exact hpi_not_others h
    refine C.contradict_of_foldBit_eq hsol (p := p_i) (q := p_j) (r := p_j)
      (α' := p_j :: others) (β' := others) hndα hndβ hij ?_ ?_
    · simp
    · intro b
      by_cases hmod_i : C.canMod p_i b
      · obtain ⟨q, hqnot, hqi, hqmod⟩ := hnone b hmod_i
        have hq_in : q ∈ p_j :: others :=
          List.mem_cons_of_mem p_j ((hmem_others q).2 ⟨hqnot, hqi⟩)
        have hq_nx : C.nextKind q ≠ .xor := fun h => hqnot ((hPxor_def q).2 h)
        simp only [CritSetup.foldBit]
        exact C.foldBit_eq_of_mem_overwrite hq_in hq_nx hqmod _ _
      · simp only [CritSetup.foldBit, C.applyBit_eq_of_not_canMod hmod_i]

/-- General `n ≤ x` bit-width lower bound from any critical configuration `C` (`2 ≤ n`),
independent of which subset of `{and, or, xor}` is enabled. -/
private theorem crit_general_width_lb {n numObj x : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val}
    (hn : 2 ≤ n) (hsol : SolvesWaitFreeConsensus A) (C : CritSetup allowed x A) :
    n ≤ x := by
  classical
  let Pxor : Finset (Fin n) := Finset.univ.filter (fun p => C.nextKind p = .xor)
  have hPxor_def : ∀ p : Fin n, p ∈ Pxor ↔ C.nextKind p = .xor := by
    intro p; simp [Pxor]
  by_cases hPxor_ne : Pxor.Nonempty
  · have hPxor_ne' : Pxor.Nonempty := hPxor_ne
    obtain ⟨p_x, hpx⟩ := hPxor_ne'
    let v_xor := C.valOf p_x
    have hv_xor : ∀ p ∈ Pxor, C.valOf p = v_xor := fun p hp =>
      crit_xor_all_same_val hsol C ((hPxor_def p).1 hp) ((hPxor_def p_x).1 hpx)
    obtain ⟨p₀, p₁, hdiff⟩ := C.hDiff
    have hex_ne : ∃ p_ne : Fin n, C.valOf p_ne ≠ v_xor := by
      by_cases h0 : C.valOf p₀ = v_xor
      · exact ⟨p₁, h0 ▸ hdiff.symm⟩
      · exact ⟨p₀, h0⟩
    obtain ⟨p_ne, hp_ne_val⟩ := hex_ne
    let Sxor : Finset (Fin x) := Finset.univ.filter
      (fun b : Fin x => (∃ p ∈ Pxor, C.canMod p b) ∧ ∀ q ∉ Pxor, ¬ C.canMod q b)
    let Snonxor : Finset (Fin x) := Finset.univ.filter
      (fun b : Fin x => ∃ p ∉ Pxor, C.canMod p b ∧ ∀ q ∉ Pxor, q ≠ p → ¬ C.canMod q b)
    have h1 : Pxor.card ≤ Sxor.card :=
      crit_xor_claim1 hsol C Pxor hPxor_def hv_xor hp_ne_val
    have h2 : (Finset.univ \ Pxor).card ≤ Snonxor.card := by
      have hex2 : ∀ p ∈ Finset.univ \ Pxor, ∃ b : Fin x,
          C.canMod p b ∧ ∀ q ∉ Pxor, q ≠ p → ¬ C.canMod q b := by
        intro p hp
        exact crit_xor_claim2 hsol C Pxor hPxor_def hPxor_ne hv_xor hp_ne_val
          (Finset.mem_sdiff.1 hp).2
      let f : {p : Fin n // p ∈ Finset.univ \ Pxor} → Fin x :=
        fun p => Classical.choose (hex2 p.1 p.2)
      have hf : ∀ p : {p : Fin n // p ∈ Finset.univ \ Pxor},
          C.canMod p.1 (f p) ∧ ∀ q ∉ Pxor, q ≠ p.1 → ¬ C.canMod q (f p) :=
        fun p => Classical.choose_spec (hex2 p.1 p.2)
      have himg : Finset.univ.image f ⊆ Snonxor := by
        intro b hb
        rcases Finset.mem_image.1 hb with ⟨p, _, rfl⟩
        simp only [Snonxor, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.1, (Finset.mem_sdiff.1 p.2).2, hf p⟩
      have hinj : Function.Injective f := by
        intro p₁ p₂ heq
        by_contra hne
        have hne_val : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
        have hmod1 : C.canMod p₁.1 (f p₁) := (hf p₁).1
        rw [heq] at hmod1
        exact (hf p₂).2 p₁.1 (Finset.mem_sdiff.1 p₁.2).2 hne_val hmod1
      have hcard := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard
      exact hcard
    have hdisj : Disjoint Sxor Snonxor := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Sxor, Finset.mem_filter, Finset.mem_univ, true_and] at hb1
      simp only [Snonxor, Finset.mem_filter, Finset.mem_univ, true_and] at hb2
      rcases hb2 with ⟨p, hpnot, hpmod, _⟩
      exact hb1.2 p hpnot hpmod
    have hsub_univ : Sxor ∪ Snonxor ⊆ Finset.univ := Finset.subset_univ _
    have hcard_univ := Finset.card_le_card hsub_univ
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard_univ
    have hcompl : (Finset.univ \ Pxor).card = n - Pxor.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hple : Pxor.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Pxor
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hPxor_ne
    have hnonxor : ∀ p : Fin n, C.nextKind p ≠ .xor := by
      intro p hxp
      have hp : p ∈ Pxor := (hPxor_def p).2 hxp
      rw [hPxor_ne] at hp
      cases hp
    have h2n : 2 * n - 1 ≤ x := crit_nonxor_width_lb hn hsol C hnonxor
    omega

/-- **Imbs (2015) Lemma 12 (general bitwise capability upper bound):** no system of read/write
registers and `x`-bit bitwise registers (for any `allowed : BitOpsAllowed`) can solve wait-free
consensus for `n > max 1 x` processes whenever `Val` has at least two distinct values. -/
theorem lemma12_bitwise_upper_bound_general (allowed : BitOpsAllowed) {x n : ℕ} {Val : Type}
    (hgt : max 1 x < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable allowed x n Val := by
  rintro ⟨numObj, obj, hsys, A, hsol⟩
  have hn2 : 2 ≤ n := by have := le_max_left 1 x; omega
  rcases hne with ⟨v₀, v₁, hv01⟩
  let C := CritSetup.ofConsensus hn2 hsol hsys hv01
  have hlb : n ≤ x := crit_general_width_lb hn2 hsol C
  have hx_lt : x < n := lt_of_le_of_lt (le_max_right 1 x) hgt
  omega

/-- **Imbs (2015) Lemma 12 (`AND/OR/XOR`):** `x`-bit `AND/OR/XOR` registers have consensus number
at most `x` (`1 ≤ x`). -/
theorem lemma12_andOrXor_upper_bound {x n : ℕ} {Val : Type}
    (hx : 1 ≤ x) (hgt : x < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable andOrXorAllowed x n Val :=
  lemma12_bitwise_upper_bound_general andOrXorAllowed (by rw [Nat.max_eq_right hx]; exact hgt) hne

/-- **Imbs (2015) Lemma 12 (`OR/XOR`):** `x`-bit `OR/XOR` registers have consensus number at most
`x` (`1 ≤ x`). -/
theorem lemma12_orXor_upper_bound {x n : ℕ} {Val : Type}
    (hx : 1 ≤ x) (hgt : x < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable orXorAllowed x n Val :=
  lemma12_bitwise_upper_bound_general orXorAllowed (by rw [Nat.max_eq_right hx]; exact hgt) hne

/-- **Imbs (2015) Lemma 12 (`AND/XOR`):** `x`-bit `AND/XOR` registers have consensus number at
most `x` (`1 ≤ x`). -/
theorem lemma12_andXor_upper_bound {x n : ℕ} {Val : Type}
    (hx : 1 ≤ x) (hgt : x < n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable andXorAllowed x n Val :=
  lemma12_bitwise_upper_bound_general andXorAllowed (by rw [Nat.max_eq_right hx]; exact hgt) hne

/-- **Imbs (2015) Theorem 13 (`AND/OR/XOR`, `1 ≤ x`):** shared `x`-bit `AND/OR/XOR` registers
have exact wait-free consensus number `x` for every `1 ≤ x`. -/
theorem theorem13_andOrXor_consensus_number {x : ℕ} (hx : 1 ≤ x) :
    HasConsensusNumber andOrXorAllowed x x := by
  constructor
  · intro Val n hn1 hn
    exact corollary7_andOrXor_cn_ge hx Val hn1 (le_trans hn (le_max_right 1 x))
  · intro Val n hgt hne
    exact lemma12_andOrXor_upper_bound hx hgt hne

/-- **Imbs (2015) Section 5.4 (`OR/XOR`, `1 ≤ x`):** shared `x`-bit `OR/XOR` registers have exact
wait-free consensus number `x` for every `1 ≤ x`. -/
theorem theorem13_orXor_consensus_number {x : ℕ} (hx : 1 ≤ x) :
    HasConsensusNumber orXorAllowed x x := by
  constructor
  · intro Val n hn1 hn
    exact corollary7_orXor_cn_ge hx Val hn1 (le_trans hn (le_max_right 1 x))
  · intro Val n hgt hne
    exact lemma12_orXor_upper_bound hx hgt hne

/-- **Imbs (2015) Section 5.4 (`AND/XOR`, `1 ≤ x`):** shared `x`-bit `AND/XOR` registers have
exact wait-free consensus number `x` for every `1 ≤ x`. -/
theorem theorem13_andXor_consensus_number {x : ℕ} (hx : 1 ≤ x) :
    HasConsensusNumber andXorAllowed x x := by
  constructor
  · intro Val n hn1 hn
    exact corollary7_andXor_cn_ge hx Val hn1 (le_trans hn (le_max_right 1 x))
  · intro Val n hgt hne
    exact lemma12_andXor_upper_bound hx hgt hne

/-- **Imbs (2015) Theorem 13 (all `x : ℕ`, `[Imbs15-E1]`):** `AND/OR/XOR` registers of bit width
`x` have exact wait-free consensus number `max 1 x` for all `x : ℕ`. -/
theorem theorem13_andOrXor_consensus_number_all (x : ℕ) :
    HasConsensusNumber andOrXorAllowed x (max 1 x) := by
  by_cases hx : 1 ≤ x
  · rw [Nat.max_eq_right hx]
    exact theorem13_andOrXor_consensus_number hx
  · have hx0 : x = 0 := by omega
    subst hx0
    simp only [Nat.max_eq_left (by omega : 0 ≤ 1)]
    refine ⟨fun Val n hn1 hn => ?_, fun Val n hgt hne =>
      lemma12_bitwise_upper_bound_general andOrXorAllowed (by simpa using hgt) hne⟩
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact bitwiseConsensusSolvable_one andOrXorAllowed 0 Val

/-- **Imbs (2015) Section 5.4 (`OR/XOR`, all `x : ℕ`):** `OR/XOR` registers of bit width `x` have
exact wait-free consensus number `max 1 x` for all `x : ℕ`. -/
theorem theorem13_orXor_consensus_number_all (x : ℕ) :
    HasConsensusNumber orXorAllowed x (max 1 x) := by
  by_cases hx : 1 ≤ x
  · rw [Nat.max_eq_right hx]
    exact theorem13_orXor_consensus_number hx
  · have hx0 : x = 0 := by omega
    subst hx0
    simp only [Nat.max_eq_left (by omega : 0 ≤ 1)]
    refine ⟨fun Val n hn1 hn => ?_, fun Val n hgt hne =>
      lemma12_bitwise_upper_bound_general orXorAllowed (by simpa using hgt) hne⟩
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact bitwiseConsensusSolvable_one orXorAllowed 0 Val

/-- **Imbs (2015) Section 5.4 (`AND/XOR`, all `x : ℕ`):** `AND/XOR` registers of bit width `x`
have exact wait-free consensus number `max 1 x` for all `x : ℕ`. -/
theorem theorem13_andXor_consensus_number_all (x : ℕ) :
    HasConsensusNumber andXorAllowed x (max 1 x) := by
  by_cases hx : 1 ≤ x
  · rw [Nat.max_eq_right hx]
    exact theorem13_andXor_consensus_number hx
  · have hx0 : x = 0 := by omega
    subst hx0
    simp only [Nat.max_eq_left (by omega : 0 ≤ 1)]
    refine ⟨fun Val n hn1 hn => ?_, fun Val n hgt hne =>
      lemma12_bitwise_upper_bound_general andXorAllowed (by simpa using hgt) hne⟩
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact bitwiseConsensusSolvable_one andXorAllowed 0 Val

end XorLowerBound

/-! ## Section 4: Pure `AND`, `OR`, `XOR` Registers and `0`-Bit Boundary (`§5.4`) -/

section PureBitwiseAndZeroBit

/-- Single-operation pure bitwise registers (`AND`, `OR`, or `XOR`) cannot solve wait-free
consensus for `n ≥ 2` processes at any bit width `x`, because all modifier operations of the same
`kind` commute (`applyBit_comm`). -/
theorem pureBitOp_upper_bound (kind : PureBitOpKind) {x n : ℕ} {Val : Type}
    (hn : 2 ≤ n) (hne : ∃ v₀ v₁ : Val, v₀ ≠ v₁) :
    ¬ BitwiseConsensusSolvable (pureAllowed kind) x n Val := by
  rintro ⟨numObj, obj, hsys, A, hsol⟩
  rcases hne with ⟨v₀, v₁, hv01⟩
  let C := CritSetup.ofConsensus hn hsol hsys hv01
  have hkind : ∀ p : Fin n, C.nextKind p = kind := by
    intro p
    have ha := C.nextKind_allowed p
    cases hk : C.nextKind p <;> rw [hk] at ha <;> cases kind <;>
      simp [pureAllowed, BitOpsAllowed.allows] at ha ⊢
  obtain ⟨p₀, p₁, hdiff⟩ := C.hDiff
  have hp01 : p₀ ≠ p₁ := fun h => hdiff (congrArg C.valOf h)
  have hndα : [p₀, p₁].Nodup := by simp [hp01]
  have hndβ : [p₁, p₀].Nodup := by simp [hp01.symm]
  refine C.contradict_of_foldBit_eq hsol (p := p₀) (q := p₁) (r := p₀)
    (α' := [p₁]) (β' := [p₀]) hndα hndβ hdiff ?_ ?_
  · simp
  · intro b
    simp only [CritSetup.foldBit, hkind p₀, hkind p₁]
    exact applyBit_comm kind _ (C.nextMask p₀ b) (C.nextMask p₁ b)

/-- **Imbs (2015) Section 5.4 (Pure `AND`/`OR`/`XOR`):** for every modifier `kind` and bit width
`x : ℕ`, pure `x`-bit `kind` registers plus read/write registers have consensus number `1`. -/
theorem section54_pureBitOp_consensus_number (kind : PureBitOpKind) (x : ℕ) :
    HasConsensusNumber (pureAllowed kind) x 1 := by
  constructor
  · intro Val n hn1 hn
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact bitwiseConsensusSolvable_one (pureAllowed kind) x Val
  · intro Val n hgt hne
    exact pureBitOp_upper_bound kind (by omega) hne

/-- Pure `x`-bit `AND` registers have exact wait-free consensus number `1`. -/
theorem theorem_and_cn_one (x : ℕ) : HasConsensusNumber (pureAllowed .and) x 1 :=
  section54_pureBitOp_consensus_number .and x

/-- Pure `x`-bit `OR` registers have exact wait-free consensus number `1`. -/
theorem theorem_or_cn_one (x : ℕ) : HasConsensusNumber (pureAllowed .or) x 1 :=
  section54_pureBitOp_consensus_number .or x

/-- Pure `x`-bit `XOR` registers have exact wait-free consensus number `1`. -/
theorem theorem_xor_cn_one (x : ℕ) : HasConsensusNumber (pureAllowed .xor) x 1 :=
  section54_pureBitOp_consensus_number .xor x

/-- **Boundary Guard (`[Imbs15-E1]`):** for any bitwise capability `allowed`, `0`-bit bitwise
registers plus read/write registers have exact consensus number `1`. -/
theorem zeroBit_consensus_number_one (allowed : BitOpsAllowed) :
    HasConsensusNumber allowed 0 1 := by
  constructor
  · intro Val n hn1 hn
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact bitwiseConsensusSolvable_one allowed 0 Val
  · intro Val n hgt hne
    exact lemma12_bitwise_upper_bound_general allowed (by simpa using hgt) hne

end PureBitwiseAndZeroBit

/-! ## Section 5: Executable Boundary Witnesses and Audit Controls -/

section BoundaryWitnesses

/-- Boundary witness `[Imbs15-E1]`: at `x = 0`, `1`-process wait-free consensus is solvable over
`0`-bit `AND/OR` registers even though the naive raw formula `(0 + 1) / 2 = 0 < 1`. -/
theorem negControl_e1_x_zero_andOr_solvable :
    BitwiseConsensusSolvable andOrAllowed 0 1 Bool ∧ (0 + 1) / 2 = 0 :=
  ⟨bitwiseConsensusSolvable_one andOrAllowed 0 Bool, rfl⟩

/-- Concrete bit-level witness `[Imbs15-E2]`: when `p₀ ∉ P_xor` forces `v₀ = v_xor = false`
(`.or [true, false]`), `p₁ ∈ P_xor` forces `v_xor = false` (`.xor [false, true]`), and
`p₂ ∉ P_xor` forces `v₂ = true ≠ v_xor` (`.or [true, true]`) from initial state `[false, false]`:
- naive `[p₀, p₁, p₂]` vs `[p₁, p₂]` yields identical final state `[true, true]` AND equal
  forced values (`false = false`), yielding NO contradiction;
- repaired `[p₀, p₂]` vs `[p₂]` yields equal state `[true, true]` with distinct forced values
  `false ≠ true`. -/
theorem negControl_e2_lemma12_vi_eq_vxor_trace :
    let init : Fin 2 → Bool := fun _ => false
    let p0Mask : Fin 2 → Bool := fun i => decide (i.val = 0)
    let p1Mask : Fin 2 → Bool := fun i => decide (i.val = 1)
    let p2Mask : Fin 2 → Bool := fun _ => true
    let after_p0_p2 := applyBitVec .or (applyBitVec .or init p0Mask) p2Mask
    let after_p2 := applyBitVec .or init p2Mask
    let after_p0_p1_p2 := applyBitVec .or (applyBitVec .xor (applyBitVec .or init p0Mask) p1Mask) p2Mask
    let after_p1_p2 := applyBitVec .or (applyBitVec .xor init p1Mask) p2Mask
    (after_p0_p2 0 = after_p2 0 ∧ after_p0_p2 1 = after_p2 1) ∧
    (after_p0_p1_p2 0 = after_p1_p2 0 ∧ after_p0_p1_p2 1 = after_p1_p2 1) := by
  decide

/-- Concrete counterexample `[Imbs15-E3]`: on `S = Fin 1` (`|S| = 1`) and `ι = Fin 2` (`|ι| = 2`),
the indexed family `f i = {0}` has deduplicated image `{ {0} }` of cardinality `1 ≤ |S|`,
whereas the indexed subset `T = {0, 1}` is nonempty with even multiplicity `2` at `0`. -/
theorem negControl_e3_dedup_finset_fails_on_duplicate_subsets :
    let f : Fin 2 → Finset (Fin 1) := fun _ => ({0} : Finset (Fin 1))
    let img : Finset (Finset (Fin 1)) := Finset.univ.image f
    let T : Finset (Fin 2) := Finset.univ
    img.card = 1 ∧ Fintype.card (Fin 1) = 1 ∧ T.Nonempty ∧
      (T.filter (fun i => (0 : Fin 1) ∈ f i)).card = 2 := by
  decide

/-- Precision witness `[Imbs15-P2-2]` and `[Imbs15-P2-3]`:
1. `[Imbs15-P2-2]`: in a `3`-process, `2`-bit `AND/OR/XOR` configuration where `p₀ ∉ P_xor`
   (`or [true, false]`), `p₁ ∈ P_xor` (`xor [true, true]`), and `p₂ ∉ P_xor` (`or [false, true]`),
   bit `0` has `p₀` as its unique modifier in `P \ P_xor` even though `p₁ ∈ P_xor` also modifies it.
2. `[Imbs15-P2-3]`: when `|P_xor| = 1` (`p₁` only) and `p₁` sets bit `1` while `p₂ ∉ P_xor` also sets
   bit `1`, `S_xor = ∅` yet `p₁` still modifies bit `1` (so `[p₁, p₂]` matches `[p₂]` after `p₂`
   overwrites bit `1`). -/
theorem witness_p2_2_and_p2_3_bit_sharing :
    let init : Fin 2 → Bool := fun _ => false
    let p1Mask : Fin 2 → Bool := fun _ => true
    let p2Mask : Fin 2 → Bool := fun i => decide (i.val = 1)
    let after_p1_p2 := applyBitVec .or (applyBitVec .xor init p1Mask) p2Mask
    let after_p2 := applyBitVec .or init p2Mask
    after_p1_p2 1 = after_p2 1 := by
  decide

end BoundaryWitnesses

end PNP.Imbs15BitwiseLowerBoundsTheorem
