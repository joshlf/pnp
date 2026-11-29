import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.TreeCPDensityCore
import PNP.TreeCPVsDAGCP
import PNP.MonotoneNCHierarchyCore

/-!
# Pyramid Pebbling, Binary Communication Protocols, and DART Lifting Core

This module builds the binary communication protocol layer (`BinCommProtocol`) and the
Raz–McKenzie (*FOCS 1997* / *Combinatorica* 19(3):403–435, 1999) Density-Aware Rectangle
Traversal (`DART`) invariant over `pebIndCNF h m` (`TreeCPVsDAGCP`, `TreeCPDensityCore`)
with alphabet parameter `M ≥ 256 * tri h` (`m = M^5`).

## Main Results

- `BinCommProtocol` and `kwProtocol_to_binComm`: compiles any `KWProtocol (pyrGenVars h m)`
  solving `pyrGenEval h m` into a same-depth binary protocol solving the search problem of
  `pebIndCNF h m` over `XDom (tri h) m × YDom (tri h) m`.
- `binComm_alice_split`, `binComm_bob_split`: lossless factor-`2` combinatorial rectangle
  halving for binary deterministic protocols.
- `pebIndCNF_leaf_contradiction`: when `(A, B)` satisfies the `DARTState` invariants with
  `hasDTBool (pebPyrCNF h) ρOpt ((h - 2) - I.length) = false`, no single clause of
  `pebIndCNF h m` is falsified on all of `A × B`.
- `dart_log_sq_bound` and `dart_hMbound_of_log_budget`: establishes the projection-lemma
  algebraic bound `2 * r * 16 * (r * N) * 2048 ≤ M^4` whenever `256 * N ≤ M` and
  `t ≤ N * Nat.log 2 M`.
- `dart_init_state` and `dart_step_preservation`: initializes and preserves `DARTState`
  across each protocol bit (`t ↦ t + 1`) under `2 * (t + 1) < (h - 1) * Nat.log 2 M`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PyramidPebblingAndDARTCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP (indCombXY indEncA indEncB realProtocol_projection_lemma)
open PNP.MonotoneNCHierarchyCore

/-! ## Section 1: Binary Deterministic Communication Protocols (`BinCommProtocol`) -/

/-- Binary deterministic communication protocol tree between Alice (`X`) and Bob (`Y`)
emitting an answer in `Out` at each leaf. -/
inductive BinCommProtocol (X Y Out : Type) where
  | leaf (out : Out)
  | alice (f : X → Bool) (left right : BinCommProtocol X Y Out)
  | bob (g : Y → Bool) (left right : BinCommProtocol X Y Out)

/-- Execute a `BinCommProtocol` on inputs `(x, y)`. -/
def BinCommProtocol.eval {X Y Out : Type} : BinCommProtocol X Y Out → X → Y → Out
  | .leaf out, _, _ => out
  | .alice f l r, x, y => if f x then r.eval x y else l.eval x y
  | .bob g l r, x, y => if g y then r.eval x y else l.eval x y

/-- Worst-case number of bits exchanged by a `BinCommProtocol`. -/
def BinCommProtocol.depth {X Y Out : Type} : BinCommProtocol X Y Out → Nat
  | .leaf _ => 0
  | .alice _ l r => max l.depth r.depth + 1
  | .bob _ l r => max l.depth r.depth + 1

/-- Compile a `KWProtocol (pyrGenVars h m)` solving `pyrGenEval h m` into a binary
communication protocol over `(XDom (tri h) m, YDom (tri h) m)` outputting a clause of
`pebIndCNF h m`. -/
def kwProtocol_to_binComm (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    KWProtocol (pyrGenVars h m) →
    BinCommProtocol (XDom (tri h) m) (YDom (tri h) m) (Clause (2 * tri h * m))
  | .leaf u => .leaf (pyrGenVarToClause h m hh hm u)
  | .alice bit onF onT =>
      .alice (fun x => bit (pyrGenAliceInput h m hh hm x))
        (kwProtocol_to_binComm h m hh hm onF)
        (kwProtocol_to_binComm h m hh hm onT)
  | .bob bit onF onT =>
      .bob (fun y => bit (pyrGenBobInput h m hh hm y))
        (kwProtocol_to_binComm h m hh hm onF)
        (kwProtocol_to_binComm h m hh hm onT)

/-- Compiling a `KWProtocol` via `kwProtocol_to_binComm` preserves communication depth
exactly. -/
theorem kwProtocol_to_binComm_depth (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (π : KWProtocol (pyrGenVars h m)) :
    (kwProtocol_to_binComm h m hh hm π).depth = π.depth := by
  induction π with
  | leaf u => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_binComm, BinCommProtocol.depth, KWProtocol.depth]
      rw [ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_binComm, BinCommProtocol.depth, KWProtocol.depth]
      rw [ihF, ihT]

private theorem kwProtocol_to_binComm_eval_eq (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (π : KWProtocol (pyrGenVars h m)) (x : XDom (tri h) m) (y : YDom (tri h) m) :
    (kwProtocol_to_binComm h m hh hm π).eval x y =
      pyrGenVarToClause h m hh hm
        (π.run (pyrGenAliceInput h m hh hm x) (pyrGenBobInput h m hh hm y)) := by
  induction π with
  | leaf u => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_binComm, BinCommProtocol.eval, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_binComm, BinCommProtocol.eval, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- Correctness preservation: if `π : KWProtocol (pyrGenVars h m)` solves the monotone
Karchmer–Wigderson relation for `pyrGenEval h m`, then `kwProtocol_to_binComm` outputs a
clause of `pebIndCNF h m` falsified by `indCombXY (tri h) m hm x y` on every `(x, y)`. -/
theorem kwProtocol_to_binComm_solves (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (π : KWProtocol (pyrGenVars h m))
    (hsol : π.SolvesMonoKW (pyrGenEval h m hh hm))
    (x : XDom (tri h) m) (y : YDom (tri h) m) :
    (kwProtocol_to_binComm h m hh hm π).eval x y ∈ pebIndCNF h m hh ∧
    ((kwProtocol_to_binComm h m hh hm π).eval x y).eval
      (indCombXY (tri h) m hm x y) = false := by
  rw [kwProtocol_to_binComm_eval_eq]
  have hx1 := pyrGenEval_aliceInput h m hh hm x
  have hy0 := pyrGenEval_bobInput h m hh hm y
  obtain ⟨hA, hB⟩ := hsol (pyrGenAliceInput h m hh hm x) (pyrGenBobInput h m hh hm y) hx1
    (by dsimp only; rw [hy0]; rfl)
  exact pyrGenVarToClause_spec h m hh hm x y _ hA hB

/-! ### Lossless Factor-`2` Rectangle Halving -/

private theorem filter_bool_partition {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a <;> simp [List.length_cons] <;> omega

/-- Lossless factor-`2` split of a non-empty `Nodup` list `A` along a Boolean predicate `f`. -/
theorem binComm_alice_split {X : Type} (A : List X) (hAnd : A.Nodup) (hAne : A ≠ [])
    (f : X → Bool) :
    ∃ (bit : Bool) (A1 : List X),
      A1.Nodup ∧ (∀ x ∈ A1, x ∈ A) ∧ (∀ x ∈ A1, f x = bit) ∧
      A.length ≤ 2 * A1.length ∧ A1 ≠ [] := by
  have hpart := filter_bool_partition A f
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hAne
  by_cases hle : A.length ≤ 2 * (A.filter f).length
  · refine ⟨true, A.filter f, hAnd.filter _, fun _ hx => (List.mem_filter.mp hx).1,
      fun _ hx => (List.mem_filter.mp hx).2, hle, ?_⟩
    exact List.ne_nil_of_length_pos (by omega)
  · refine ⟨false, A.filter fun x => !f x, hAnd.filter _,
      fun _ hx => (List.mem_filter.mp hx).1, fun _ hx => ?_, by omega, ?_⟩
    · have hnot := (List.mem_filter.mp hx).2
      cases hxval : f _ with
      | false => rfl
      | true => rw [hxval] at hnot; cases hnot
    · exact List.ne_nil_of_length_pos (by omega)

/-- Symmetric lossless factor-`2` split of Bob's `Nodup` non-empty list `B` along `g`. -/
theorem binComm_bob_split {Y : Type} (B : List Y) (hBnd : B.Nodup) (hBne : B ≠ [])
    (g : Y → Bool) :
    ∃ (bit : Bool) (B1 : List Y),
      B1.Nodup ∧ (∀ y ∈ B1, y ∈ B) ∧ (∀ y ∈ B1, g y = bit) ∧
      B.length ≤ 2 * B1.length ∧ B1 ≠ [] :=
  binComm_alice_split B hBnd hBne g

/-! ## Section 2: Leaf Contradiction for `pebIndCNF h m` -/

private theorem mdense_singleton_lt_len {N m M : Nat} {A : List (XDom N m)}
    {J : List (Fin N)} (hM2 : 2 ≤ M) (hAne : A ≠ []) (hMd : MDense A J M)
    {v : Fin N} (hvJ : v ∈ J) (a : Fin m) :
    ∃ x ∈ A, x v ≠ a := by
  by_contra hnone
  have hall : ∀ x ∈ A, x v = a := fun x hx => by
    by_contra hne
    exact hnone ⟨x, hx, hne⟩
  let β : XDom N m := fun _ => a
  have hfilt : A.filter (xAgree [v] β) = A := by
    refine List.filter_eq_self.mpr fun x hx => ?_
    simp only [xAgree, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    exact hall x hx
  have hd := hMd [v] (by simp) (List.nodup_singleton v) (fun w hw => by
    rcases List.mem_singleton.mp hw with rfl; exact hvJ) β
  rw [hfilt, List.length_singleton, Nat.mul_one] at hd
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hM4 : 2 ≤ M ^ 4 := by
    have h1 : 1 ≤ M := by omega
    calc 2 ≤ M := hM2
      _ = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * (M * M * M) := Nat.mul_le_mul_left M (Nat.mul_pos (Nat.mul_pos h1 h1) h1)
      _ = M ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hlt : A.length < A.length * M ^ 4 := by
    calc A.length = A.length * 1 := (Nat.mul_one _).symm
      _ < A.length * 2 := Nat.mul_lt_mul_of_pos_left (by decide) hApos
      _ ≤ A.length * M ^ 4 := Nat.mul_le_mul_left A.length hM4
  omega

private theorem indCombXY_xVar_eq {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

private theorem indCombXY_yVar_eq {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]
  simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  exact congrArg₂ y (Fin.ext hdiv) (Fin.ext hmod)

/-- Leaf contradiction on `pebIndCNF h m`: whenever `(A, B)` is non-empty, `A` is `I`-fixed
and `M`-dense (`2 ≤ M`) on the free vertices, `B ⊆ yFiber I α ρ`, and `ρOpt` falsifies no
clause of `pebPyrCNF h`, every clause `C ∈ pebIndCNF h m` is satisfied on at least one
pair `(x, y) ∈ A × B`. -/
theorem pebIndCNF_leaf_contradiction {h m M : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m) (hM2 : 2 ≤ M)
    (I : List (Fin (tri h))) (α : XDom (tri h) m) (ρ : Fin (tri h) → Bool)
    (A : List (XDom (tri h) m)) (B : List (YDom (tri h) m))
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A ((List.finRange (tri h)).filter fun v => decide (v ∉ I)) M)
    (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hnoBase : ∀ D ∈ pebPyrCNF h hh,
      ¬ clauseFalsifiedBy D (fun v => if v ∈ I then some (ρ v) else none))
    (C : Clause (2 * tri h * m)) (hC : C ∈ pebIndCNF h m hh) :
    ∃ x ∈ A, ∃ y ∈ B, C.eval (indCombXY (tri h) m hm x y) = true := by
  let N := tri h
  let ρOpt : TreeCPDensityCore.PartialAssign N := fun v => if v ∈ I then some (ρ v) else none
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B hBne
  have hY0_ag : ∀ v ∈ I, y₀ v (α v) = ρ v := fun v hv =>
    eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp (hBsub y₀ hy₀)).2 v hv)
  have hlit_sat : ∀ (v : Fin N) (a : Fin m) (s : Bool),
      ρOpt v ≠ some (!s) →
      ∃ x ∈ A,
        (⟨indXVar N m v a, false⟩ : Lit (2 * N * m)).eval (indCombXY N m hm x y₀) = true ∨
        (⟨indYVar N m v a, s⟩ : Lit (2 * N * m)).eval (indCombXY N m hm x y₀) = true := by
    intro v a s hns
    by_cases hvI : v ∈ I
    · dsimp only [ρOpt] at hns
      simp only [hvI, ↓reduceIte] at hns
      have hρs : ρ v = s := by cases hr : ρ v <;> cases s <;> simp_all
      by_cases hxa : x₀ v = a
      · refine ⟨x₀, hx₀, Or.inr ?_⟩
        simp only [Lit.eval, indCombXY_yVar_eq]
        have hxv : α v = a := (hAfix x₀ hx₀ v hvI).symm.trans hxa
        have hya : y₀ v a = s := by rw [← hxv, hY0_ag v hvI, hρs]
        rw [hya]; exact beq_self_eq_true s
      · refine ⟨x₀, hx₀, Or.inl ?_⟩
        simp only [Lit.eval, indCombXY_xVar_eq]
        have hdec : decide (x₀ v = a) = false := decide_eq_false hxa
        rw [hdec]; rfl
    · have hvJ : v ∈ (List.finRange N).filter fun w => decide (w ∉ I) :=
        List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvI⟩
      obtain ⟨x, hxA, hxva⟩ := mdense_singleton_lt_len hM2 hAne hAdense hvJ a
      refine ⟨x, hxA, Or.inl ?_⟩
      simp only [Lit.eval, indCombXY_xVar_eq]
      have hdec : decide (x v = a) = false := decide_eq_false hxva
      rw [hdec]; rfl
  -- Dispatch the 4 clause families of `pebIndCNF h m hh` (`((ptr ++ sink) ++ src) ++ prop`).
  dsimp only [pebIndCNF] at hC
  rcases List.mem_append.mp hC with h123 | hProp
  · rcases List.mem_append.mp h123 with h12 | hSrc
    · rcases List.mem_append.mp h12 with hPtr | hSink
      · obtain ⟨v, _, hvEq⟩ := List.mem_map.mp hPtr
        subst hvEq
        refine ⟨x₀, hx₀, y₀, hy₀, List.any_eq_true.mpr
          ⟨⟨indXVar N m v (x₀ v), true⟩,
           List.mem_map.mpr ⟨x₀ v, List.mem_finRange _, rfl⟩, ?_⟩⟩
        simp only [N, Lit.eval, indCombXY_xVar_eq, decide_eq_true rfl]; rfl
      · obtain ⟨a, _, ha⟩ := List.mem_map.mp hSink
        subst ha
        have hBaseMem : pebSinkClause h hh ∈ pebPyrCNF h hh := pebSinkClause_mem h hh
        have hnotf := hnoBase _ hBaseMem
        have hns : ρOpt (pyrIdx h 0 0 hh (Nat.le_refl 0)) ≠ some true := by
          intro hEq
          apply hnotf
          intro l hl
          rcases List.mem_singleton.mp hl with rfl
          exact hEq
        obtain ⟨x, hxA, hlit⟩ := hlit_sat (pyrIdx h 0 0 hh (Nat.le_refl 0)) a false hns
        dsimp only [N] at hlit
        refine ⟨x, hxA, y₀, hy₀, ?_⟩
        simp only [indSinkClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
        rcases hlit with hl1 | hl2
        · simp [hl1]
        · simp [hl2]
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hSrc
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hc
      subst ha
      have hBaseMem : pebSourceClause h hh c ∈ pebPyrCNF h hh := by
        dsimp only [pebPyrCNF]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))))
      have hnotf := hnoBase _ hBaseMem
      have hns : ρOpt (pyrIdx h (h - 1) c.val (by omega) (by omega)) ≠ some false := by
        intro hEq
        apply hnotf
        intro l hl
        rcases List.mem_singleton.mp hl with rfl
        exact hEq
      obtain ⟨x, hxA, hlit⟩ := hlit_sat (pyrIdx h (h - 1) c.val (by omega) (by omega)) a true hns
      dsimp only [N] at hlit
      refine ⟨x, hxA, y₀, hy₀, ?_⟩
      simp only [indSourceClause, indTargetClause, Clause.eval, List.any_cons, List.any_nil,
        Bool.or_false]
      rcases hlit with hl1 | hl2
      · simp [hl1]
      · simp [hl2]
  · obtain ⟨r, _, hrMem⟩ := List.mem_flatMap.mp hProp
    obtain ⟨c, _, hcMem⟩ := List.mem_flatMap.mp hrMem
    obtain ⟨a, _, haMem⟩ := List.mem_flatMap.mp hcMem
    obtain ⟨b, _, hbMem⟩ := List.mem_flatMap.mp haMem
    obtain ⟨e, _, heEq⟩ := List.mem_map.mp hbMem
    subst heEq
    have hr_lt : r.val + 1 < h := by omega
    have hc_le : c.val ≤ r.val := Nat.le_of_lt_succ c.isLt
    have hBaseMem : pebPropClause h r.val c.val hr_lt hc_le ∈
        pebPyrCNF h hh := by
      dsimp only [pebPyrCNF]
      refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩))
      dsimp only [pebPropRowClauses]
      exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
    have hnotf := hnoBase _ hBaseMem
    let u := pyrIdx h (r.val + 1) c.val hr_lt (by omega)
    let w := pyrIdx h (r.val + 1) (c.val + 1) hr_lt (by omega)
    let p := pyrIdx h r.val c.val (by omega) hc_le
    have hex : ∃ (v : Fin N) (a0 : Fin m) (s0 : Bool),
        ρOpt v ≠ some (!s0) ∧
        ((⟨indXVar N m v a0, false⟩ : Lit (2 * N * m)) ∈
            indPropClause h m r.val c.val hr_lt hc_le a b e ∧
         (⟨indYVar N m v a0, s0⟩ : Lit (2 * N * m)) ∈
            indPropClause h m r.val c.val hr_lt hc_le a b e) := by
      by_cases h1 : ρOpt u = some true
      · by_cases h2 : ρOpt w = some true
        · by_cases h3 : ρOpt p = some false
          · exfalso; apply hnotf
            intro l hl
            simp only [pebPropClause, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          · exact ⟨p, e, true, h3, by simp [indPropClause, N, p], by simp [indPropClause, N, p]⟩
        · exact ⟨w, b, false, h2, by simp [indPropClause, N, w], by simp [indPropClause, N, w]⟩
      · exact ⟨u, a, false, h1, by simp [indPropClause, N, u], by simp [indPropClause, N, u]⟩
    obtain ⟨v, a0, s0, hns, hmemX, hmemY⟩ := hex
    obtain ⟨x, hxA, hlit⟩ := hlit_sat v a0 s0 hns
    refine ⟨x, hxA, y₀, hy₀, List.any_eq_true.mpr ?_⟩
    rcases hlit with hl1 | hl2
    · exact ⟨_, hmemX, hl1⟩
    · exact ⟨_, hmemY, hl2⟩

/-! ## Section 3: Algebraic DART Bounds & `realProtocol_projection_lemma` Interface -/

/-- For every `k : Nat`, `(k + 2)^2 ≤ 16 * 2^k`. -/
theorem dart_pow2_quad_bound : ∀ k : Nat, (k + 2) ^ 2 ≤ 16 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := dart_pow2_quad_bound (k + 1)
      have hpow : 16 * 2 ^ (k + 2) = 2 * (16 * 2 ^ (k + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 1)) 2]; ac_rfl
      have hstep : (k + 2 + 2) ^ 2 ≤ 2 * (k + 1 + 2) ^ 2 := by
        simp only [Nat.pow_two]; nlinarith
      calc (k + 2 + 2) ^ 2 ≤ 2 * (k + 1 + 2) ^ 2 := hstep
        _ ≤ 2 * (16 * 2 ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 16 * 2 ^ (k + 2) := hpow.symm

/-- Logarithmic quadratic bound `(Nat.log 2 M + 2)^2 ≤ 16 * M` valid for all `1 ≤ M`. -/
theorem dart_log_sq_bound {M : Nat} (hM : 1 ≤ M) :
    (Nat.log 2 M + 2) ^ 2 ≤ 16 * M := by
  calc (Nat.log 2 M + 2) ^ 2
      ≤ 16 * 2 ^ Nat.log 2 M := dart_pow2_quad_bound (Nat.log 2 M)
    _ ≤ 16 * M := Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (by omega))

/-- Algebraic bridge to `realProtocol_projection_lemma`'s `hMbound` hypothesis: whenever
`1 ≤ N`, `256 * N ≤ M`, and `t ≤ N * Nat.log 2 M`, we have
`2 * r * 16 * (r * N) * 2048 ≤ M^4` for `r = 2 * (2 * t + 4)`. -/
theorem dart_hMbound_of_log_budget {N M t : Nat} (hN : 1 ≤ N) (hM : 256 * N ≤ M)
    (ht : t ≤ N * Nat.log 2 M) :
    let r := 2 * (2 * t + 4)
    2 * r * 16 * (r * N) * 2048 ≤ M ^ 4 := by
  have hM1 : 1 ≤ M := by omega
  have hr_le : 2 * (2 * t + 4) ≤ 4 * N * (Nat.log 2 M + 2) := by
    calc 2 * (2 * t + 4) = 4 * t + 8 := by omega
      _ ≤ 4 * (N * Nat.log 2 M) + 8 * N := by
          have : 8 ≤ 8 * N := Nat.le_mul_of_pos_right 8 hN
          omega
      _ = 4 * N * (Nat.log 2 M + 2) := by rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hr_sq : (2 * (2 * t + 4)) ^ 2 ≤ 16 * N ^ 2 * (Nat.log 2 M + 2) ^ 2 := by
    calc (2 * (2 * t + 4)) ^ 2
        ≤ (4 * N * (Nat.log 2 M + 2)) ^ 2 := Nat.pow_le_pow_left hr_le 2
      _ = (4 * N) ^ 2 * (Nat.log 2 M + 2) ^ 2 := Nat.mul_pow _ _ 2
      _ = 16 * N ^ 2 * (Nat.log 2 M + 2) ^ 2 := by
          rw [Nat.mul_pow, show 4 ^ 2 = 16 by decide]
  have hlog_sq := dart_log_sq_bound hM1
  have hcoeff : 2 * (2 * (2 * t + 4)) * 16 * ((2 * (2 * t + 4)) * N) * 2048 =
      65536 * (2 * (2 * t + 4)) ^ 2 * N := by
    simp only [Nat.pow_two]; ring
  dsimp only
  rw [hcoeff]
  have hmain : 65536 * (2 * (2 * t + 4)) ^ 2 * N ≤ (256 * N) ^ 3 * M := by
    calc 65536 * (2 * (2 * t + 4)) ^ 2 * N
        ≤ 65536 * (16 * N ^ 2 * (Nat.log 2 M + 2) ^ 2) * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul_left 65536 hr_sq)
      _ ≤ 65536 * (16 * N ^ 2 * (16 * M)) * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul_left 65536 (Nat.mul_le_mul_left _ hlog_sq))
      _ = 256 ^ 3 * (N ^ 2 * N) * M := by
          have hc : 65536 * 16 * 16 = 256 ^ 3 := by decide
          rw [← hc]; ac_rfl
      _ = (256 * N) ^ 3 * M := by
          rw [Nat.mul_pow, show N ^ 3 = N ^ 2 * N by simp [Nat.pow_succ]]
  calc 65536 * (2 * (2 * t + 4)) ^ 2 * N
      ≤ (256 * N) ^ 3 * M := hmain
    _ ≤ M ^ 3 * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_left hM 3)
    _ = M ^ 4 := by simp [Nat.pow_succ]

/-! ## Section 4: `DARTState` Invariant, Initialization, and Step Preservation -/

/-- Density-Aware Rectangle Traversal (`DART`) invariant after `t` bits of a binary
communication protocol solving `pebIndCNF h (M ^ 5)`. -/
structure DARTState (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M) (t : Nat)
    (P : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
      (Clause (2 * tri h * M ^ 5)))
    (I : List (Fin (tri h))) (α : XDom (tri h) (M ^ 5)) (ρ : Fin (tri h) → Bool)
    (A : List (XDom (tri h) (M ^ 5))) (B : List (YDom (tri h) (M ^ 5))) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  b_nodup : B.Nodup
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = α v
  a_dense : MDense A ((List.finRange (tri h)).filter fun v => decide (v ∉ I)) M
  a_large : M ^ (5 * tri h - 4 * I.length) ≤ A.length * 2 ^ (2 * t)
  b_sub : ∀ y ∈ B, y ∈ yFiber I α ρ
  b_large : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t)
  no_short_dt :
    hasDTBool (pebPyrCNF h (by omega)) (fun v => if v ∈ I then some (ρ v) else none)
      ((h - 2) - I.length) = false
  solves :
    ∀ x ∈ A, ∀ y ∈ B,
      P.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
      (P.eval x y).eval (indCombXY (tri h) (M ^ 5)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false

/-- Initialization of `DARTState` at round `t = 0` over the full rectangle
`allXDom (tri h) (M ^ 5) × allYDom (tri h) (M ^ 5)`. -/
theorem dart_init_state (h M : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (P : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
      (Clause (2 * tri h * M ^ 5)))
    (hsolv : ∀ x y,
      P.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
      (P.eval x y).eval (indCombXY (tri h) (M ^ 5)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false) :
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    DARTState h M hh hM 0 P [] (fun _ => ⟨0, hm⟩) (fun _ => false)
      (allXDom (tri h) m) (allYDom (tri h) m) := by
  let N := tri h
  let m := M ^ 5
  have hN1 : 1 ≤ N := tri_pos (by omega)
  have hMpos : 1 ≤ M := by omega
  have hm : 1 ≤ m := Nat.pow_pos hMpos
  dsimp only
  refine ⟨List.nodup_nil, allXDom_nodup N m, allYDom_nodup N m,
    ?_, ?_, ?_, ?_, ?_, ?_, fun x _ y _ => hsolv x y⟩
  · intro _ _ _ hv; cases hv
  · intro K hKne hKnd hKJ β
    have hKsub : ∀ v ∈ K, v ∈ List.finRange N := fun v _ => List.mem_finRange v
    have hKlen : K.length ≤ N := by
      calc K.length ≤ (List.finRange N).length :=
            list_nodup_len_le_of_sub K (List.finRange N) hKnd hKsub
        _ = N := List.length_finRange
    have hcard := card_xFixed_le ((allXDom N m).filter (xAgree K β)) K β
      ((allXDom_nodup N m).filter _) hKnd (fun x hx v hv =>
        eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv))
    calc ((allXDom N m).filter (xAgree K β)).length * M ^ (4 * K.length)
        ≤ m ^ (N - K.length) * M ^ (4 * K.length) := Nat.mul_le_mul_right _ hcard
      _ = M ^ (5 * (N - K.length)) * M ^ (4 * K.length) := by
            simp only [m, ← Nat.pow_mul, Nat.mul_comm 5]
      _ = M ^ (5 * (N - K.length) + 4 * K.length) := (Nat.pow_add M _ _).symm
      _ ≤ M ^ (5 * N) := Nat.pow_le_pow_right hMpos (by omega)
      _ = m ^ N := by simp only [m, ← Nat.pow_mul, Nat.mul_comm 5]
      _ = (allXDom N m).length := (allXDom_length N m).symm
  · simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
      allXDom_length]
    change M ^ (5 * N) ≤ (M ^ 5) ^ N
    rw [← Nat.pow_mul, Nat.mul_comm 5 N]
  · intro y _
    simp only [yFiber, List.all_nil, List.filter_true]
    exact mem_allYDom y
  · simp only [yFiber, List.all_nil, List.filter_true, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl _
  · simpa using pebPyrCNF_no_short_dt h (by omega)

/-- Helper: `MDense` is monotone under shrinking the free-variable list `J' ⊆ J`. -/
private theorem mdense_subset {N m M : Nat} {A : List (XDom N m)} {J J' : List (Fin N)}
    (hMd : MDense A J M) (hsub : ∀ v ∈ J', v ∈ J) : MDense A J' M :=
  fun K hKne hKnd hKJ' β => hMd K hKne hKnd (fun v hv => hsub v (hKJ' v hv)) β

/-- Helper: `h ≤ tri h` for all `h : Nat`. -/
private theorem le_tri (h : Nat) : h ≤ tri h := by
  cases h with
  | zero => exact Nat.le_refl 0
  | succ k => rw [tri_succ]; omega

private theorem flatMap_map_length {α β γ : Type} (l : List α) (f : α → List β) (g : α → β → γ) :
    (l.flatMap fun a => (f a).map (g a)).length = (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]

private theorem flatMap_map_x {N m : Nat} (l : List (CarvedPiece N m))
    (g : CarvedPiece N m → XDom N m → TaggedX N m) (hg : ∀ p x, (g p x).x = x) :
    ((l.flatMap fun p => p.elems.map (g p)).map TaggedX.x) = l.flatMap CarvedPiece.elems := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, ih]
      congr 1
      induction p.elems with
      | nil => rfl
      | cons x xs ihx => simp [hg p x, ihx]

/-- Core rectangle-preservation step for `dart_step_preservation` once a child protocol
`P'` and half-rectangle `(A1, B1)` from `(A, B)` have been chosen. -/
private theorem dart_advance_rectangle {h M t : Nat} (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (P' : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
      (Clause (2 * tri h * M ^ 5)))
    (I : List (Fin (tri h))) (α : XDom (tri h) (M ^ 5)) (ρ : Fin (tri h) → Bool)
    (A A1 : List (XDom (tri h) (M ^ 5))) (B1 : List (YDom (tri h) (M ^ 5)))
    (hInd : I.Nodup) (hAne : A ≠ [])
    (hAdense : MDense A ((List.finRange (tri h)).filter fun v => decide (v ∉ I)) M)
    (hA1nd : A1.Nodup) (hA1sub : ∀ x ∈ A1, x ∈ A) (hAsplit : A.length ≤ 2 * A1.length)
    (hB1nd : B1.Nodup)
    (hA1fix : ∀ x ∈ A1, ∀ v ∈ I, x v = α v)
    (hA1_big : M ^ (5 * tri h - 4 * I.length) ≤ A1.length * 2 ^ (2 * t + 1))
    (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (hDT : hasDTBool (pebPyrCNF h (by omega)) (fun v => if v ∈ I then some (ρ v) else none)
      ((h - 2) - I.length) = false)
    (hsolv' : ∀ x ∈ A1, ∀ y ∈ B1,
      P'.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
      (P'.eval x y).eval (indCombXY (tri h) (M ^ 5)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false)
    (hbudget : 2 * (t + 1) < (h - 1) * Nat.log 2 M) :
    ∃ I' α' ρ' A' B', DARTState h M hh hM (t + 1) P' I' α' ρ' A' B' := by
  let N := tri h
  let m := M ^ 5
  have hN1 : 1 ≤ N := tri_pos (by omega)
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hm : 1 ≤ m := Nat.pow_pos hM1
  let J : List (Fin N) := (List.finRange N).filter fun v => decide (v ∉ I)
  have hJnd : J.Nodup := (List.nodup_finRange N).filter _
  have hcarve := densityCarveAux_spec A1.length J M hJnd A1.length A1 (Nat.le_refl _) hA1nd
  rcases hcarve with
    ⟨hRf_nd, hRf_sub, hPcs, hFlat_nd, _, hLenSum, hCase⟩
  let Rfin := (densityCarveAux A1.length J M A1.length A1).1
  let pieces := (densityCarveAux A1.length J M A1.length A1).2
  change Rfin.Nodup at hRf_nd
  change ∀ x ∈ Rfin, x ∈ A1 at hRf_sub
  change Rfin.length + (pieces.flatMap CarvedPiece.elems).length = A1.length at hLenSum
  rcases hCase with ⟨hRf_big, hRf_dense⟩ | hRf_small
  · -- Case 1: Uncarved dense remainder `Rfin`.
    refine ⟨I, α, ρ, Rfin, B1, hInd, hRf_nd, hB1nd,
      fun x hx v hv => hA1fix x (hRf_sub x hx) v hv, hRf_dense, ?_, hB1sub, ?_, hDT,
      fun x hx y hy => hsolv' x (hRf_sub x hx) y hy⟩
    · have hpow2 : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      calc M ^ (5 * N - 4 * I.length)
          ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
        _ ≤ (2 * Rfin.length) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ hRf_big
        _ = Rfin.length * 2 ^ (2 * (t + 1)) := by rw [hpow2]; ac_rfl
    · have hpow_le : 2 ^ (2 * t + 1) ≤ 2 ^ (2 * (t + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hB1_big (Nat.mul_le_mul_left B1.length hpow_le)
  · -- Case 2: Carved pieces carry at least half of `A1`; apply `realProtocol_projection_lemma`.
    let d := (h - 2) - I.length
    let ρOpt : TreeCPDensityCore.PartialAssign N := fun v => if v ∈ I then some (ρ v) else none
    let U : List (TaggedX N m) := pieces.flatMap fun p => p.elems.map fun x =>
      ⟨x, p.K, fun v => advBatch (pebPyrCNF h (by omega)) ρOpt d p.K v == some true⟩
    have hU_flat_len : U.length = (pieces.flatMap CarvedPiece.elems).length := by
      dsimp only [U]
      exact flatMap_map_length pieces CarvedPiece.elems (fun p x =>
        ({ x := x, K := p.K,
           ρK := fun v => advBatch (pebPyrCNF h (by omega)) ρOpt d p.K v == some true } :
          TaggedX N m))
    have hUx_map : U.map TaggedX.x = pieces.flatMap CarvedPiece.elems := by
      dsimp only [U]
      exact flatMap_map_x pieces (fun p x =>
        ⟨x, p.K, fun v => advBatch (pebPyrCNF h (by omega)) ρOpt d p.K v == some true⟩)
        (fun _ _ => rfl)
    have hUx_nd : (U.map TaggedX.x).Nodup := by rw [hUx_map]; exact hFlat_nd
    have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
      intro u hu
      obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp hu
      obtain ⟨x, hxEl, rfl⟩ := List.mem_map.mp hxMem
      exact hA1sub x ((hPcs p hpMem).2.2.2.2.1 x hxEl)
    have hU_big : A.length ≤ 8 * U.length := by
      rw [hU_flat_len]
      dsimp only [Rfin, pieces] at hLenSum hRf_small ⊢
      omega
    have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
      intro u hu
      obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp hu
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hxMem
      exact ⟨(hPcs p hpMem).1, (hPcs p hpMem).2.1, (hPcs p hpMem).2.2.1⟩
    have hdisj : ∀ v ∈ J, v ∉ I := fun v hv => by
      have := (List.mem_filter.mp hv).2
      simpa using this
    have ht_budget : t ≤ N * Nat.log 2 M := by
      have hleN : h ≤ N := le_tri h
      have hmul : (h - 1) * Nat.log 2 M ≤ N * Nat.log 2 M :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hMbound := dart_hMbound_of_log_budget hN1 hM ht_budget
    obtain ⟨u, huMem, hBproj⟩ := realProtocol_projection_lemma I J M t α ρ A B1 U
      hInd hdisj hM1 hAdense hAne hB1nd hB1sub hB1_big hUx_nd hUx_sub hU_big hUK hMbound
    obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp huMem
    obtain ⟨x₀, hx₀El, huEq⟩ := List.mem_map.mp hxMem
    rcases hPcs p hpMem with
      ⟨hpKne, hpKnd, hpKJ, hpElnd, hpElsub, hpElfix, hpDense, hpBig⟩
    let I' := I ++ p.K
    let α' : XDom N m := fun v => if v ∈ p.K then p.β v else α v
    let ρ' : Fin N → Bool := fun v =>
      if v ∈ p.K then (advBatch (pebPyrCNF h (by omega)) ρOpt d p.K v == some true) else ρ v
    let B' := B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v
    have hpK_disj : ∀ v ∈ p.K, v ∉ I := fun v hv => hdisj v (hpKJ v hv)
    have hI'nd : I'.Nodup :=
      List.nodup_append.mpr ⟨hInd, hpKnd, fun v hvI w hwK hEq => hpK_disj w hwK (hEq ▸ hvI)⟩
    have hI'len : I'.length = I.length + p.K.length := List.length_append
    have hI'leN : I'.length ≤ N := by
      calc I'.length ≤ (List.finRange N).length :=
            list_nodup_len_le_of_sub I' (List.finRange N) hI'nd (fun v _ => List.mem_finRange v)
        _ = N := List.length_finRange
    have hA'fix : ∀ x ∈ p.elems, ∀ v ∈ I', x v = α' v := by
      intro x hx v hv
      dsimp only [α']
      rcases List.mem_append.mp hv with hvI | hvK
      · have hnotK : v ∉ p.K := fun hvk => hpK_disj v hvk hvI
        simp only [hnotK, ↓reduceIte]
        exact hA1fix x (hpElsub x hx) v hvI
      · simp only [hvK, ↓reduceIte]
        exact hpElfix x hx v hvK
    have hA'dense : MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ I')) M := by
      refine mdense_subset hpDense fun v hv => ?_
      have hv_notI' : v ∉ I' := by simpa using (List.mem_filter.mp hv).2
      have hv_notI : v ∉ I := fun hvi => hv_notI' (List.mem_append.mpr (Or.inl hvi))
      have hv_notK : v ∉ p.K := fun hvk => hv_notI' (List.mem_append.mpr (Or.inr hvk))
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv_notI⟩,
        decide_eq_true hv_notK⟩
    have hpow2_step : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hA'large : M ^ (5 * N - 4 * I'.length) ≤ p.elems.length * 2 ^ (2 * (t + 1)) := by
      have hM4pos : 0 < M ^ (4 * p.K.length) := Nat.pow_pos hM1
      have hsum_exp : 5 * N - 4 * I.length = (5 * N - 4 * I'.length) + 4 * p.K.length := by
        omega
      have hmul : M ^ (5 * N - 4 * I'.length) * M ^ (4 * p.K.length) ≤
          (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
        calc M ^ (5 * N - 4 * I'.length) * M ^ (4 * p.K.length)
            = M ^ (5 * N - 4 * I.length) := by rw [← Nat.pow_add, ← hsum_exp]
          _ ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
          _ ≤ (2 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t + 1) :=
              Nat.mul_le_mul_right _ hpBig
          _ = (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
              rw [hpow2_step]; ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul hM4pos
    have hB'nd : B'.Nodup := hB1nd.filter _
    have huK_eq : u.K = p.K := by rw [← huEq]
    have hux_eq : u.x = x₀ := by rw [← huEq]
    have huρ_eq : u.ρK = fun v => advBatch (pebPyrCNF h (by omega)) ρOpt d p.K v == some true := by
      rw [← huEq]
    have hB'sub : ∀ y ∈ B', y ∈ yFiber I' α' ρ' := by
      intro y hy
      have hyB1 : y ∈ B1 := (List.mem_filter.mp hy).1
      have hyAgree : ∀ v ∈ u.K, (y v (u.x v) == u.ρK v) = true :=
        List.all_eq_true.mp (List.mem_filter.mp hy).2
      have hyI : ∀ v ∈ I, (y v (α v) == ρ v) = true :=
        List.all_eq_true.mp (List.mem_filter.mp (hB1sub y hyB1)).2
      refine List.mem_filter.mpr ⟨mem_allYDom y, List.all_eq_true.mpr fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hvI | hvK
      · have hnotK : v ∉ p.K := fun hvk => hpK_disj v hvk hvI
        dsimp only [α', ρ']
        simp only [hnotK, ↓reduceIte]
        exact hyI v hvI
      · dsimp only [α', ρ']
        simp only [hvK, ↓reduceIte]
        have hxv : u.x v = p.β v := by rw [hux_eq]; exact hpElfix x₀ hx₀El v hvK
        have hy_v := hyAgree v (huK_eq ▸ hvK)
        rw [hxv, huρ_eq] at hy_v
        exact hy_v
    have hB'large : (yFiber I' α' ρ').length ≤ B'.length * 2 ^ (2 * (t + 1)) := by
      have hmul_yf : 2 ^ p.K.length * (yFiber I' α' ρ').length = (yFiber I α ρ).length := by
        have h1 := yFiber_length_mul_pow I' hI'nd α' ρ'
        have h2 := yFiber_length_mul_pow I hInd α ρ
        have hpow_Ipos : 0 < 2 ^ I.length := Nat.pow_pos (by decide)
        have hsum : 2 ^ I.length * (2 ^ p.K.length * (yFiber I' α' ρ').length) =
            2 ^ I.length * (yFiber I α ρ).length := by
          calc 2 ^ I.length * (2 ^ p.K.length * (yFiber I' α' ρ').length)
              = 2 ^ (I.length + p.K.length) * (yFiber I' α' ρ').length := by
                  rw [Nat.pow_add, Nat.mul_assoc]
            _ = 2 ^ I'.length * (yFiber I' α' ρ').length := by rw [hI'len]
            _ = 2 ^ (N * m) := h1
            _ = 2 ^ I.length * (yFiber I α ρ).length := h2.symm
        exact Nat.eq_of_mul_eq_mul_left hpow_Ipos hsum
      have hpowK_pos : 0 < 2 ^ p.K.length := Nat.pow_pos (by decide)
      have hBproj' : B1.length ≤ 2 * 2 ^ p.K.length * B'.length := by
        simpa [B', huK_eq] using hBproj
      have hchain : 2 ^ p.K.length * (yFiber I' α' ρ').length ≤
          2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
        calc 2 ^ p.K.length * (yFiber I' α' ρ').length
            = (yFiber I α ρ).length := hmul_yf
          _ ≤ B1.length * 2 ^ (2 * t + 1) := hB1_big
          _ ≤ (2 * 2 ^ p.K.length * B'.length) * 2 ^ (2 * t + 1) :=
              Nat.mul_le_mul_right _ hBproj'
          _ = 2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
              rw [hpow2_step]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hchain hpowK_pos
    have hI'small : I'.length ≤ h - 2 := by
      have hp_card : p.elems.length ≤ m ^ (N - I'.length) :=
        card_xFixed_le p.elems I' α' hpElnd hI'nd hA'fix
      have hpow_m : m ^ (N - I'.length) = M ^ (5 * N - 5 * I.length - 5 * p.K.length) := by
        simp only [m, ← Nat.pow_mul]
        congr 1; omega
      have hexp_split : 5 * N - 4 * I'.length =
          (5 * N - 5 * I.length - 5 * p.K.length) + (I.length + p.K.length) := by
        omega
      have hM_bound : M ^ (I.length + p.K.length) ≤ 2 ^ (2 * (t + 1)) := by
        have hpos_tail : 0 < M ^ (5 * N - 5 * I.length - 5 * p.K.length) := Nat.pow_pos hM1
        have hmul : M ^ (5 * N - 5 * I.length - 5 * p.K.length) * M ^ (I.length + p.K.length) ≤
            M ^ (5 * N - 5 * I.length - 5 * p.K.length) * 2 ^ (2 * (t + 1)) := by
          calc M ^ (5 * N - 5 * I.length - 5 * p.K.length) * M ^ (I.length + p.K.length)
              = M ^ (5 * N - 4 * I'.length) := by rw [← Nat.pow_add, ← hexp_split]
            _ ≤ p.elems.length * 2 ^ (2 * (t + 1)) := hA'large
            _ ≤ m ^ (N - I'.length) * 2 ^ (2 * (t + 1)) := Nat.mul_le_mul_right _ hp_card
            _ = M ^ (5 * N - 5 * I.length - 5 * p.K.length) * 2 ^ (2 * (t + 1)) := by rw [hpow_m]
        exact Nat.le_of_mul_le_mul_left hmul hpos_tail
      have hpow_lt : M ^ I'.length < M ^ (h - 1) := by
        have h2pow : 2 ^ (2 * (t + 1)) < 2 ^ ((h - 1) * Nat.log 2 M) :=
          Nat.pow_lt_pow_right (by decide) hbudget
        have hMpow : 2 ^ ((h - 1) * Nat.log 2 M) ≤ M ^ (h - 1) := by
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) (h - 1)
        rw [hI'len]
        exact Nat.lt_of_le_of_lt hM_bound (Nat.lt_of_lt_of_le h2pow hMpow)
      have hlt_exp : I'.length < h - 1 := by
        by_contra hge
        have hle : M ^ (h - 1) ≤ M ^ I'.length := Nat.pow_le_pow_right hM1 (by omega)
        omega
      omega
    have hDT' : hasDTBool (pebPyrCNF h (by omega))
        (fun v => if v ∈ I' then some (ρ' v) else none) ((h - 2) - I'.length) = false := by
      have hpK_le_d : p.K.length ≤ d := by dsimp only [d]; omega
      have hadv := advBatch_spec (pebPyrCNF h (by omega)) p.K ρOpt d hpK_le_d hDT
      have hfn_eq : (fun v => if v ∈ I' then some (ρ' v) else none) =
          advBatch (pebPyrCNF h (by omega)) ρOpt d p.K := by
        funext v
        by_cases hvK : v ∈ p.K
        · have hvI' : v ∈ I' := List.mem_append.mpr (Or.inr hvK)
          simp only [hvI', ↓reduceIte, ρ', hvK]
          obtain ⟨b, hb⟩ := advBatch_defined_mem (pebPyrCNF h (by omega)) p.K ρOpt d v hvK
          rw [hb]
          cases b <;> rfl
        · have hout := advBatch_outside (pebPyrCNF h (by omega)) p.K ρOpt d v hvK
          rw [hout]
          by_cases hvI : v ∈ I
          · have hvI' : v ∈ I' := List.mem_append.mpr (Or.inl hvI)
            simp only [hvI', hvK, ↓reduceIte, ρ', ρOpt, hvI]
          · have hnotI' : v ∉ I' := fun h => by
              rcases List.mem_append.mp h with h1 | h2
              · exact hvI h1
              · exact hvK h2
            simp only [hnotI', ↓reduceIte, ρOpt, hvI]
      have hd_eq : (h - 2) - I'.length = d - p.K.length := by dsimp only [d]; omega
      rw [hfn_eq, hd_eq]
      exact hadv
    refine ⟨I', α', ρ', p.elems, B', hI'nd, hpElnd, hB'nd, hA'fix, hA'dense, hA'large,
      hB'sub, hB'large, hDT', fun x hx y hy => ?_⟩
    exact hsolv' x (hpElsub x hx) y (List.mem_filter.mp hy).1

/-- Single-bit `DARTState` preservation: any non-leaf protocol `P` in `DARTState` at round
`t` with `2 * (t + 1) < (h - 1) * Nat.log 2 M` advances to a strictly shallower child
protocol `P'` (`P'.depth < P.depth`) preserving `DARTState` at round `t + 1`. -/
theorem dart_step_preservation {h M t : Nat} (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    {P : BinCommProtocol (XDom (tri h) (M ^ 5)) (YDom (tri h) (M ^ 5))
      (Clause (2 * tri h * M ^ 5))}
    {I : List (Fin (tri h))} {α : XDom (tri h) (M ^ 5)} {ρ : Fin (tri h) → Bool}
    {A : List (XDom (tri h) (M ^ 5))} {B : List (YDom (tri h) (M ^ 5))}
    (hstate : DARTState h M hh hM t P I α ρ A B)
    (hpos : 0 < P.depth)
    (hbudget : 2 * (t + 1) < (h - 1) * Nat.log 2 M) :
    ∃ P' I' α' ρ' A' B',
      P'.depth < P.depth ∧ DARTState h M hh hM (t + 1) P' I' α' ρ' A' B' := by
  have hM1 : 1 ≤ M := by have := tri_pos (show 1 ≤ h by omega); omega
  have hAne : A ≠ [] := by
    intro hnil
    have hlen0 := hstate.a_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have : 0 < M ^ (5 * tri h - 4 * I.length) := Nat.pow_pos hM1
    omega
  have hBne : B ≠ [] := by
    intro hnil
    have hlen0 := hstate.b_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have hpos_yf := yFiber_length_pos I hstate.ind_nodup α ρ
    omega
  cases P with
  | leaf _ => cases hpos
  | alice f l r =>
      obtain ⟨bit, A1, hA1nd, hA1sub, hA1bit, hAsplit, _⟩ :=
        binComm_alice_split A hstate.a_nodup hAne f
      let P' := if bit then r else l
      have hP'dep : P'.depth < (BinCommProtocol.alice f l r).depth := by
        dsimp only [P', BinCommProtocol.depth]
        cases bit <;> simp
      have hA1_big : M ^ (5 * tri h - 4 * I.length) ≤ A1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc M ^ (5 * tri h - 4 * I.length)
            ≤ A.length * 2 ^ (2 * t) := hstate.a_large
          _ ≤ (2 * A1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hAsplit
          _ = A1.length * 2 ^ (2 * t + 1) := by rw [hpow]; ac_rfl
      have hB_big : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hstate.b_large (Nat.mul_le_mul_left B.length hpow)
      have hsolv' : ∀ x ∈ A1, ∀ y ∈ B,
          P'.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
          (P'.eval x y).eval (indCombXY (tri h) (M ^ 5)
            (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false := by
        intro x hx y hy
        have hs := hstate.solves x (hA1sub x hx) y hy
        dsimp only [BinCommProtocol.eval] at hs
        rw [hA1bit x hx] at hs
        dsimp only [P']
        cases bit <;> exact hs
      obtain ⟨I', α', ρ', A', B', hnext⟩ := dart_advance_rectangle hh hM P' I α ρ A A1 B
        hstate.ind_nodup hAne hstate.a_dense hA1nd hA1sub hAsplit hstate.b_nodup
        (fun x hx v hv => hstate.a_fixed x (hA1sub x hx) v hv)
        hA1_big hstate.b_sub hB_big hstate.no_short_dt hsolv' hbudget
      exact ⟨P', I', α', ρ', A', B', hP'dep, hnext⟩
  | bob g l r =>
      obtain ⟨bit, B1, hB1nd, hB1sub, hB1bit, hBsplit, _⟩ :=
        binComm_bob_split B hstate.b_nodup hBne g
      let P' := if bit then r else l
      have hP'dep : P'.depth < (BinCommProtocol.bob g l r).depth := by
        dsimp only [P', BinCommProtocol.depth]
        cases bit <;> simp
      have hA_big : M ^ (5 * tri h - 4 * I.length) ≤ A.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hstate.a_large (Nat.mul_le_mul_left A.length hpow)
      have hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc (yFiber I α ρ).length
            ≤ B.length * 2 ^ (2 * t) := hstate.b_large
          _ ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hBsplit
          _ = B1.length * 2 ^ (2 * t + 1) := by rw [hpow]; ac_rfl
      have hsolv' : ∀ x ∈ A, ∀ y ∈ B1,
          P'.eval x y ∈ pebIndCNF h (M ^ 5) (by omega) ∧
          (P'.eval x y).eval (indCombXY (tri h) (M ^ 5)
            (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)) x y) = false := by
        intro x hx y hy
        have hs := hstate.solves x hx y (hB1sub y hy)
        dsimp only [BinCommProtocol.eval] at hs
        rw [hB1bit y hy] at hs
        dsimp only [P']
        cases bit <;> exact hs
      obtain ⟨I', α', ρ', A', B', hnext⟩ := dart_advance_rectangle hh hM P' I α ρ A A B1
        hstate.ind_nodup hAne hstate.a_dense hstate.a_nodup (fun _ h => h) (by omega) hB1nd
        hstate.a_fixed hA_big (fun y hy => hstate.b_sub y (hB1sub y hy))
        hB1_big hstate.no_short_dt hsolv' hbudget
      exact ⟨P', I', α', ρ', A', B', hP'dep, hnext⟩

end PNP.PyramidPebblingAndDARTCore

