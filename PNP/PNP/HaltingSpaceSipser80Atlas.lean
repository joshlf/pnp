/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sipser80HaltingSpaceTheorem
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.PippengerFischerObliviousTMCore
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Cross-Module Atlas for Sipser (1980) Halting Space-Bounded Computations

This module connects `Sipser80HaltingSpaceTheorem` (Michael Sipser, *Halting space-bounded
computations*, TCS 10(3):335–338, 1980) with five subsystems across the repository:

1. **`PNP.SelfReduciblePSPACE` (`Section 1`):**
   Bridges weak vs. unconditionally halting `O(S(n))`-bit space simulation and complementation for
   `qbfWord` / `evalQBF` / `qbfWordFast` (`qbf_halting_space_simulation`), and contrasts unrelativized
   halting simulation with `passesQBFLocalTests_iff_correct` and `no_uniform_qbf_collapsing_solver`.
2. **`PNP.CKSAPTimeEqPSPACETheorem` (`Section 2`):**
   Compiles any deterministic `CKSAlternatingTMCore.TapeATM Q Γ` (`IsDet`) into a faithful
   `SpaceTM` (`detTapeATMToSpaceTM`, resolving `[Fintype]` to `[FinEnum]`, boundary clamping, and
   dropping the halting premise of `TapeATM.DecidesInSpace`), proving always-halting and
   complement-closed deterministic simulation (`weak_tape_det_to_halting_and_complement`), alongside
   `aptime_pspace_simulations`, `qbf_in_dspace`, and `sigma_in_dspace`.
3. **`PNP.PippengerFischerObliviousTMCore` (`Section 3`):**
   Compiles arbitrary `SpaceTM Q Γ` faithfully onto a `2`-tape Pippenger–Fischer `MultiTapeTM 2`
   (`spaceTMToMultiTape`), proves step-exact acceptance equivalence (`spaceTMToMultiTape_accepts_iff`),
   and synthesizes halting space simulation with `obliviousTM_to_linear_size_circuit`.
4. **`PNP.SATTimeSpaceTradeoff` (`Section 4`):**
   Identifies `ClockedSearch.Executes (BinaryMachine.step p)` with
   `Sipser80ConfigTreeCore.ReachesIn`, derives acyclicity of every halted `stepNSpace` trajectory
   (`stepNSpace_reaches_acyclic`), and connects to `encodeSpaceConfig`,
   `space_compressed_sigma2_tableau_size`, `indirect_diag_ceiling_barrier`, and `barrierModel`.
5. **`PNP.GrandBarrierSynthesis` (`Section 5`):**
   Unifies Sipser (1980) deterministic halting/complementation (`DSPACE`, `out-degree ≤ 1` backward
   DFS, zero constructibility) with `unconditional_proved_separations_and_conservativity_panorama`
   and `four_barrier_and_escape_route_synthesis`.

**Scope caveats & comparison:**
- `DSPACE` (Sipser 1980) vs. `NSPACE` (Immerman–Szelepcsényi 1988): Sipser's zero-stack backward DFS
  requires deterministic `out-degree ≤ 1` (`sipser80_determinism_sharpness`) and eliminates both the
  halting premise and space-constructibility without inductive counting; nondeterministic `NSPACE`
  complementation uses Immerman–Szelepcsényi inductive reachability counting on top of finite
  configuration bounds instead.
- Neither Sipser (1980) nor the CKS / Grand Barrier theorems resolve unrelativized `P ≠ PSPACE`,
  `ALOGSPACE ≠ APTIME`, or `SATCertificate.InP SATCertificate.satWord`.
-/

set_option autoImplicit false

namespace PNP.HaltingSpaceSipser80Atlas

open PNP.Sipser80ConfigTreeCore
open PNP.Sipser80BackwardDFSCore
open PNP.Sipser80HaltingSpaceTheorem

@[instance_reducible] private noncomputable def finEnumOfFintype (α : Type) [Fintype α] [Nonempty α] : FinEnum α :=
  let e := Fintype.equivFin α
  { card := Fintype.card α
    card_pos := Fintype.card_pos
    toFin := e
    ofFin := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-! ## Section 1: `SelfReduciblePSPACE` Bridge (`QBF` Halting Space Simulation) -/

/-- **Bridge 1 (`qbf_halting_space_simulation`):**
Any weak deterministic space-`S(n)` decider for `SelfReduciblePSPACE.qbfWord` with
`S(n) ≥ log₂(n + 2)` yields an unconditionally halting `O(S(n))`-bit `DetSpaceSim` `D` and its
unconditionally halting `O(S(n))`-bit complement `D.complement`, deciding both `qbfWordFast` and
`evalQBF` on canonical `encodeQBF` inputs. -/
theorem qbf_halting_space_simulation (S : Nat → Nat)
    (hlog : ∀ n : Nat, Nat.log 2 (n + 2) ≤ S n)
    (hweak : InWeakSpaceTM S (fun xs => PNP.SelfReduciblePSPACE.qbfWord xs = true)) :
    ∃ C : Nat, ∃ D : DetSpaceSim,
      (∀ x : List Bool, D.Halts x) ∧
      D.SpaceBounded (fun n => C * (S n + 1)) ∧
      (∀ x : List Bool, D.Accepts x ↔ PNP.SelfReduciblePSPACE.qbfWordFast x = true) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        D.Accepts (PNP.SelfReduciblePSPACE.encodeQBF qs f) ↔
          PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
      (∀ x : List Bool, D.complement.Halts x) ∧
      D.complement.SpaceBounded (fun n => C * (S n + 1)) ∧
      (∀ x : List Bool, D.complement.Accepts x ↔
        PNP.SelfReduciblePSPACE.qbfWordFast x = false) := by
  obtain ⟨C, D, hhalt, hsp, hacc⟩ := sipser80_halting_space_simulation S hlog _ hweak
  obtain ⟨hhalt', hacc', hsp'⟩ := D.complement_spec hhalt
  refine ⟨C, D, hhalt, hsp, ?_, ?_, hhalt', hsp' _ hsp, ?_⟩
  · intro x
    rw [hacc x, PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord]
  · intro qs f
    simpa [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF] using
      hacc (PNP.SelfReduciblePSPACE.encodeQBF qs f)
  · intro x
    rw [hacc' x, hacc x, PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord]
    dsimp only
    cases PNP.SelfReduciblePSPACE.qbfWord x <;> simp

/-- **QBF Self-Reduction vs. Relativized Collapse Contrast:**
Pairs the local Bellman self-reduction characterization (`passesQBFLocalTests_iff_correct`) and the
relativized `bstarQBF` uniform-oracle impossibility theorem (`no_uniform_qbf_collapsing_solver`) with
unrelativized Sipser (1980) `QBF` halting complementation. -/
theorem qbf_bellman_vs_collapsing_contrast :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ S : Nat → Nat, (∀ n, Nat.log 2 (n + 2) ≤ S n) →
      InWeakSpaceTM S (fun xs => PNP.SelfReduciblePSPACE.qbfWord xs = true) →
      ∃ C : Nat, InHaltingDSPACE (fun n => C * (S n + 1))
        (fun xs => PNP.SelfReduciblePSPACE.qbfWord xs ≠ true)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
      PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
      PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩,
    fun S hlog hweak => sipser80_dspace_closed_under_complement S hlog _ hweak⟩

/-! ## Section 2: `CKSAPTimeEqPSPACETheorem` Bridge (`TapeATM` Embedding and CKS Duals) -/

/-- Control states for compiling a deterministic `TapeATM Q Γ` into a faithful `SpaceTM`. -/
inductive DetTapeQ (Q : Type) where
  -- Initial step moving from `SpaceTM` left endmarker `0` to input index `1` (`TapeATM` `0`).
  | startInit
  -- Active `TapeATM` simulation at configuration state `q` (`ihead ≥ 1`, `j = ihead - 1`).
  | step (q : Q)
  -- Boundary bounce after moving input head left, clamping `ihead = 0` back to `1`.
  | bounce (q : Q)
  -- Explicit rejecting halting sink for empty `TapeATM.delta` lists.
  | rejHalt
  deriving DecidableEq

-- `FinEnum` instance for `DetTapeQ Q` derived from `[FinEnum Q]`.
instance instFinEnumDetTapeQ (Q : Type) [FinEnum Q] : FinEnum (DetTapeQ Q) where
  card := 2 * FinEnum.card Q + 2
  card_pos := by omega
  toFin
    | .startInit => ⟨0, by omega⟩
    | .rejHalt => ⟨1, by omega⟩
    | .step q => ⟨2 + (FinEnum.toFin q).val, by have := (FinEnum.toFin q).isLt; omega⟩
    | .bounce q => ⟨2 + FinEnum.card Q + (FinEnum.toFin q).val,
        by have := (FinEnum.toFin q).isLt; omega⟩
  ofFin i :=
    if _ : i.val = 0 then .startInit
    else if _ : i.val = 1 then .rejHalt
    else if h2 : i.val < 2 + FinEnum.card Q then
      .step (FinEnum.ofFin ⟨i.val - 2, by omega⟩)
    else
      .bounce (FinEnum.ofFin ⟨i.val - (2 + FinEnum.card Q), by have := i.isLt; omega⟩)
  left_inv q := by
    cases q with
    | startInit => rfl
    | rejHalt => rfl
    | step q =>
        have hlt := (FinEnum.toFin q).isLt
        have h0 : ¬ (2 + (FinEnum.toFin q).val = 0) := by omega
        have h1 : ¬ (2 + (FinEnum.toFin q).val = 1) := by omega
        have h2 : 2 + (FinEnum.toFin q).val < 2 + FinEnum.card Q := by omega
        simp [h1, h2, FinEnum.left_inv]
    | bounce q =>
        have hlt := (FinEnum.toFin q).isLt
        have h0 : ¬ (2 + FinEnum.card Q + (FinEnum.toFin q).val = 0) := by omega
        have h1 : ¬ (2 + FinEnum.card Q + (FinEnum.toFin q).val = 1) := by omega
        have h2 : ¬ (2 + FinEnum.card Q + (FinEnum.toFin q).val < 2 + FinEnum.card Q) := by omega
        simp [h1, h2, FinEnum.left_inv]
  right_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases h0 : v = 0
    · subst h0; rfl
    · by_cases h1 : v = 1
      · subst h1; rfl
      · by_cases h2 : v < 2 + FinEnum.card Q
        · simp only [h0, ↓reduceDIte, h1, h2]
          ext
          simp only [FinEnum.right_inv]
          omega
        · simp only [h0, ↓reduceDIte, h1, h2]
          ext
          simp only [FinEnum.right_inv]
          omega

/-- Translate CKS `TapeATM` directions to `SpaceTM` `Dir`. -/
def dirFromCKS : PNP.CKSAlternatingTMCore.Dir → Dir
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- Decode `SpaceTM` `InSym` (`1 ≤ ihead ≤ n + 1`) to `TapeATM` `Option Bool`. -/
def inSymToOptBool : InSym → Option Bool
  | .bit b => some b
  | _ => none

/-- Faithful compilation of any deterministic `TapeATM Q Γ` into a `SpaceTM (DetTapeQ Q) Γ`,
preserving work space usage and acceptance without requiring an initial halting guarantee. -/
def detTapeATMToSpaceTM {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    SpaceTM (DetTapeQ Q) Γ where
  start := .startInit
  blank := M.blank
  halt
    | .rejHalt => some false
    | .step q =>
        match M.mode q with
        | .acc => some true
        | .rej => some false
        | _ => none
    | _ => none
  δ
    | .startInit, _, g => (.step M.start, g, .right, .stay)
    | .bounce q, .leftEnd, g => (.step q, g, .right, .stay)
    | .bounce q, _, g => (.step q, g, .stay, .stay)
    | .rejHalt, _, g => (.rejHalt, g, .stay, .stay)
    | .step q, sym, g =>
        match (M.delta q (inSymToOptBool sym) g).head? with
        | none => (.rejHalt, g, .stay, .stay)
        | some tr =>
            match tr.2.2.1 with
            | .left => (.bounce tr.1, tr.2.1, .left, dirFromCKS tr.2.2.2)
            | .stay => (.step tr.1, tr.2.1, .stay, dirFromCKS tr.2.2.2)
            | .right => (.step tr.1, tr.2.1, .right, dirFromCKS tr.2.2.2)

/-- Weak (possibly looping on rejected inputs) deterministic space-`S(n)` acceptance on
`TapeATM`, dropping the `HaltsIn` premise of `TapeATM.DecidesInSpace`. -/
def WeakTapeDetSpace {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (S : Nat → Nat) (L : List Bool → Prop) : Prop :=
  M.IsDet ∧
  (∀ x : List Bool,
    (M.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size (S x.length) M.init ∧
    ((M.toATM x).Accepts M.init ↔ L x))

private def DetTapeCfgRel {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (x : List Bool) (fc : FullCfg (DetTapeQ Q) Γ x.length)
    (ct : PNP.CKSAlternatingTMCore.TCfg Q Γ) : Prop :=
  fc.state = .step ct.state ∧
  1 ≤ fc.ihead.val ∧
  ct.ihead = fc.ihead.val - 1 ∧
  fc.whead = ct.whead ∧
  (∀ k : Nat, fc.tape.getD k M.blank = ct.tape.getD k M.blank) ∧
  fc.spaceUsed ≤ ct.size

private theorem dirFromCKS_move_eq (d : PNP.CKSAlternatingTMCore.Dir) (w : Nat) :
    (match dirFromCKS d with | .left => w - 1 | .stay => w | .right => w + 1) = d.move w := by
  cases d <;> rfl

private theorem moveInput_stay_val (n : Nat) (i : Fin (n + 2)) :
    (moveInput n .stay i).val = i.val := rfl

private theorem moveInput_left_val (n : Nat) (i : Fin (n + 2)) :
    (moveInput n .left i).val = i.val - 1 := rfl

private theorem moveInput_right_val (n : Nat) (i : Fin (n + 2)) :
    (moveInput n .right i).val = if i.val + 1 < n + 2 then i.val + 1 else i.val := by
  dsimp only [moveInput]; split <;> rfl

private theorem inSymToOptBool_readInput {x : List Bool} {i : Fin (x.length + 2)}
    (hi : 1 ≤ i.val) :
    inSymToOptBool (readInput x i) = x[i.val - 1]? := by
  unfold readInput
  have h0 : ¬ (i.val = 0) := by omega
  simp only [h0, ↓reduceDIte]
  by_cases h1 : i.val ≤ x.length
  · have hlt : i.val - 1 < x.length := by omega
    simp [h1, inSymToOptBool, List.getElem?_eq_getElem hlt]
  · have hge : x.length ≤ i.val - 1 := by omega
    simp [h1, inSymToOptBool, List.getElem?_eq_none hge]

private theorem detTape_delta_unique {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (hdet : M.IsDet) (q : Q) (a : Option Bool) (g : Γ)
    {tr : Q × Γ × PNP.CKSAlternatingTMCore.Dir × PNP.CKSAlternatingTMCore.Dir}
    (htr : tr ∈ M.delta q a g) :
    (M.delta q a g).head? = some tr := by
  have hlen := hdet.2 q a g
  cases h : M.delta q a g with
  | nil => rw [h] at htr; cases htr
  | cons tr0 tl =>
      rw [h] at hlen htr
      cases tl with
      | nil => simp at htr; subst htr; rfl
      | cons _ _ => simp at hlen

private theorem detTape_start {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    (detTapeATMToSpaceTM M).start = .startInit := rfl

private theorem detTape_halt_rejHalt {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    (detTapeATMToSpaceTM M).halt .rejHalt = some false := rfl

private theorem detTape_halt_step {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (q : Q) :
    (detTapeATMToSpaceTM M).halt (.step q) =
      match M.mode q with | .acc => some true | .rej => some false | _ => none := rfl

private theorem detTape_halt_bounce {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (q : Q) :
    (detTapeATMToSpaceTM M).halt (.bounce q) = none := rfl

private theorem detTape_blank {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    (detTapeATMToSpaceTM M).blank = M.blank := rfl

private theorem detTape_δ_startInit {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (sym : InSym) (g : Γ) :
    (detTapeATMToSpaceTM M).δ .startInit sym g = (.step M.start, g, .right, .stay) := rfl

private theorem detTape_δ_bounce_leftEnd {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (q : Q) (g : Γ) :
    (detTapeATMToSpaceTM M).δ (.bounce q) .leftEnd g = (.step q, g, .right, .stay) := rfl

private theorem detTape_δ_bounce_bit {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (q : Q) (b : Bool) (g : Γ) :
    (detTapeATMToSpaceTM M).δ (.bounce q) (.bit b) g = (.step q, g, .stay, .stay) := rfl

private theorem detTape_δ_bounce_rightEnd {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (q : Q) (g : Γ) :
    (detTapeATMToSpaceTM M).δ (.bounce q) .rightEnd g = (.step q, g, .stay, .stay) := rfl

private theorem detTape_δ_step {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (q : Q) (sym : InSym) (g : Γ) :
    (detTapeATMToSpaceTM M).δ (.step q) sym g =
      match (M.delta q (inSymToOptBool sym) g).head? with
      | none => (.rejHalt, g, .stay, .stay)
      | some tr =>
          match tr.2.2.1 with
          | .left => (.bounce tr.1, tr.2.1, .left, dirFromCKS tr.2.2.2)
          | .stay => (.step tr.1, tr.2.1, .stay, dirFromCKS tr.2.2.2)
          | .right => (.step tr.1, tr.2.1, .right, dirFromCKS tr.2.2.2) := rfl

private theorem fullCfg_eq {Q Γ : Type} {n : Nat} {a b : FullCfg Q Γ n}
    (h1 : a.state = b.state) (h2 : a.ihead = b.ihead)
    (h3 : a.whead = b.whead) (h4 : a.tape = b.tape) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

private theorem detTape_one_step_strong {Q Γ : Type}
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (hdet : M.IsDet) (x : List Bool) {u : Nat}
    {ct ct' : PNP.CKSAlternatingTMCore.TCfg Q Γ}
    (hrel : DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x u) ct)
    (hact : ((M.toATM x).mode ct).IsActive)
    (hmem : ct' ∈ (M.toATM x).next ct) :
    (DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x (u + 1)) ct') ∨
    (∃ q : Q, ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = .bounce q ∧
      ((detTapeATMToSpaceTM M).fullRun x (u + 1)).spaceUsed ≤ ct'.size ∧
      DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x (u + 2)) ct') := by
  obtain ⟨hst, hi1, hj, hw, htp, hsp⟩ := hrel
  have hm_exist : M.mode ct.state = .exist := by
    rcases hact with h | h
    · exact h
    · exact absurd h (hdet.1 ct.state)
  simp only [PNP.CKSAlternatingTMCore.TapeATM.toATM, List.mem_map] at hmem
  obtain ⟨tr, htr_mem, rfl⟩ := hmem
  have hhead : (M.delta ct.state x[ct.ihead]? (ct.tape.getD ct.whead M.blank)).head? =
      some tr := detTape_delta_unique M hdet _ _ _ htr_mem
  have hhalt_u : (detTapeATMToSpaceTM M).halt ((detTapeATMToSpaceTM M).fullRun x u).state =
      none := by
    rw [hst]; simp [detTapeATMToSpaceTM, hm_exist]
  have hsym : inSymToOptBool (readInput x ((detTapeATMToSpaceTM M).fullRun x u).ihead) =
      x[ct.ihead]? := by
    rw [hj]; exact inSymToOptBool_readInput hi1
  have hws : ((detTapeATMToSpaceTM M).fullRun x u).tape.getD
      ((detTapeATMToSpaceTM M).fullRun x u).whead M.blank = ct.tape.getD ct.whead M.blank := by
    rw [hw, htp]
  have hblank : (detTapeATMToSpaceTM M).blank = M.blank := rfl
  have htp_eq : ∀ k : Nat,
      (writeAt (detTapeATMToSpaceTM M).blank
        ((detTapeATMToSpaceTM M).fullRun x u).tape
        ((detTapeATMToSpaceTM M).fullRun x u).whead tr.2.1).getD k M.blank =
      (PNP.CKSAlternatingTMCore.writeAt M.blank ct.tape ct.whead tr.2.1).getD k M.blank := by
    intro k
    rw [hblank]
    change (writeAt M.blank ((detTapeATMToSpaceTM M).fullRun x u).tape
        ((detTapeATMToSpaceTM M).fullRun x u).whead tr.2.1).getD k M.blank =
      (writeAt M.blank ct.tape ct.whead tr.2.1).getD k M.blank
    rw [writeAt_getD, writeAt_getD, hw, htp]
  have hsp_next :
      max (writeAt (detTapeATMToSpaceTM M).blank
          ((detTapeATMToSpaceTM M).fullRun x u).tape
          ((detTapeATMToSpaceTM M).fullRun x u).whead tr.2.1).length
        ((match dirFromCKS tr.2.2.2 with
          | .left => ((detTapeATMToSpaceTM M).fullRun x u).whead - 1
          | .stay => ((detTapeATMToSpaceTM M).fullRun x u).whead
          | .right => ((detTapeATMToSpaceTM M).fullRun x u).whead + 1) + 1) ≤
      (M.applyTr x.length ct tr).size := by
    rw [writeAt_length, dirFromCKS_move_eq, hw]
    have hsp0 : ((detTapeATMToSpaceTM M).fullRun x u).spaceUsed ≤ ct.size := hsp
    simp only [FullCfg.spaceUsed, PNP.CKSAlternatingTMCore.TCfg.size,
      PNP.CKSAlternatingTMCore.TapeATM.applyTr,
      PNP.CKSAlternatingTMCore.writeAt_length] at hsp0 ⊢
    omega
  cases hdi : tr.2.2.1 with
  | stay =>
      left
      rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt_u]
      rw [hst, detTape_δ_step, hsym, detTape_blank, hws, hhead]
      dsimp only
      rw [hdi]
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, htp_eq, hsp_next⟩
      · rw [moveInput_stay_val]; exact hi1
      · rw [moveInput_stay_val]
        dsimp only [PNP.CKSAlternatingTMCore.TapeATM.applyTr, PNP.CKSAlternatingTMCore.Dir.move]
        rw [hdi]
        dsimp only
        have hct_isLt := ((detTapeATMToSpaceTM M).fullRun x u).ihead.isLt
        omega
      · dsimp only [PNP.CKSAlternatingTMCore.TapeATM.applyTr]
        cases tr.2.2.2 <;> simp [dirFromCKS, hw, PNP.CKSAlternatingTMCore.Dir.move]
  | right =>
      left
      rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt_u]
      rw [hst, detTape_δ_step, hsym, detTape_blank, hws, hhead]
      dsimp only
      rw [hdi]
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, htp_eq, hsp_next⟩
      · rw [moveInput_right_val]
        split_ifs <;> omega
      · dsimp only [PNP.CKSAlternatingTMCore.TapeATM.applyTr, PNP.CKSAlternatingTMCore.Dir.move]
        rw [hdi]
        dsimp only
        rw [moveInput_right_val]
        have hct_isLt := ((detTapeATMToSpaceTM M).fullRun x u).ihead.isLt
        split_ifs <;> omega
      · dsimp only [PNP.CKSAlternatingTMCore.TapeATM.applyTr]
        cases tr.2.2.2 <;> simp [dirFromCKS, hw, PNP.CKSAlternatingTMCore.Dir.move]
  | left =>
      right
      have hhalt_u1 : (detTapeATMToSpaceTM M).halt
          ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = none := by
        rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt_u]
        rw [hst, detTape_δ_step, hsym, detTape_blank, hws, hhead]
        dsimp only
        rw [hdi]
        rfl
      have hfc1 : (detTapeATMToSpaceTM M).fullRun x (u + 1) =
          ⟨.bounce tr.1, moveInput x.length .left ((detTapeATMToSpaceTM M).fullRun x u).ihead,
            tr.2.2.2.move ct.whead,
            writeAt M.blank ((detTapeATMToSpaceTM M).fullRun x u).tape ct.whead tr.2.1⟩ := by
        rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt_u]
        rw [hst, detTape_δ_step, hsym, detTape_blank, hws, hhead]
        dsimp only
        rw [hdi]
        dsimp only
        exact fullCfg_eq rfl rfl
          (by cases tr.2.2.2 <;> simp [dirFromCKS, hw, PNP.CKSAlternatingTMCore.Dir.move])
          (by rw [hw])
      have hsp1 : ((detTapeATMToSpaceTM M).fullRun x (u + 1)).spaceUsed ≤
          (M.applyTr x.length ct tr).size := by
        rw [hfc1]
        simp only [FullCfg.spaceUsed, writeAt_length, PNP.CKSAlternatingTMCore.TCfg.size,
          PNP.CKSAlternatingTMCore.TapeATM.applyTr,
          PNP.CKSAlternatingTMCore.writeAt_length]
        have hsp0 : ((detTapeATMToSpaceTM M).fullRun x u).spaceUsed ≤ ct.size := hsp
        simp only [FullCfg.spaceUsed, PNP.CKSAlternatingTMCore.TCfg.size] at hsp0
        omega
      refine ⟨tr.1, by rw [hfc1], hsp1, ?_⟩
      rw [show u + 2 = (u + 1) + 1 by omega, SpaceTM.fullRun,
        SpaceTM.fullStepPad_none _ x hhalt_u1, hfc1]
      by_cases hi_one : ((detTapeATMToSpaceTM M).fullRun x u).ihead.val = 1
      · have hmv0 : moveInput x.length .left ((detTapeATMToSpaceTM M).fullRun x u).ihead =
            ⟨0, Nat.succ_pos _⟩ := by
          ext; simp [moveInput, hi_one]
        have hread0 : readInput x (moveInput x.length .left
            ((detTapeATMToSpaceTM M).fullRun x u).ihead) = .leftEnd := by
          rw [hmv0]; simp [readInput]
        dsimp only
        rw [hread0, hmv0, detTape_δ_bounce_leftEnd, detTape_blank]
        dsimp only
        refine ⟨rfl, by simp [moveInput], ?_, rfl, fun k => ?_, ?_⟩
        · simp [moveInput, PNP.CKSAlternatingTMCore.TapeATM.applyTr,
            PNP.CKSAlternatingTMCore.Dir.move, hj, hi_one, hdi]
        · rw [writeAt_getD]
          split
          · rename_i hkw
            rw [hkw, ← hw]
            exact htp_eq _
          · rw [← hw]
            exact htp_eq k
        · simp only [FullCfg.spaceUsed, writeAt_length, PNP.CKSAlternatingTMCore.TCfg.size,
            PNP.CKSAlternatingTMCore.TapeATM.applyTr,
            PNP.CKSAlternatingTMCore.writeAt_length] at hsp ⊢
          have hsp0 : ((detTapeATMToSpaceTM M).fullRun x u).spaceUsed ≤ ct.size := hsp
          simp only [FullCfg.spaceUsed, PNP.CKSAlternatingTMCore.TCfg.size] at hsp0
          omega
      · have hi_ge2 : 2 ≤ ((detTapeATMToSpaceTM M).fullRun x u).ihead.val := by omega
        have hread_ne : ∀ sym, readInput x (moveInput x.length .left
            ((detTapeATMToSpaceTM M).fullRun x u).ihead) = sym → sym ≠ .leftEnd := by
          intro sym hsym0 heq
          subst heq
          unfold readInput at hsym0
          have hmv : (moveInput x.length .left ((detTapeATMToSpaceTM M).fullRun x u).ihead).val =
              ((detTapeATMToSpaceTM M).fullRun x u).ihead.val - 1 := rfl
          have hnz : (moveInput x.length .left
              ((detTapeATMToSpaceTM M).fullRun x u).ihead).val ≠ 0 := by omega
          simp only [hnz, ↓reduceDIte] at hsym0
          split at hsym0 <;> cases hsym0
        cases hsym_b : readInput x (moveInput x.length .left
            ((detTapeATMToSpaceTM M).fullRun x u).ihead) with
        | leftEnd => exact absurd hsym_b (fun h => hread_ne .leftEnd h rfl)
        | bit _ =>
            dsimp only
            rw [detTape_δ_bounce_bit, detTape_blank]
            dsimp only
            refine ⟨rfl, ?_, ?_, rfl, fun k => ?_, ?_⟩
            · dsimp only [moveInput]; omega
            · dsimp only [moveInput, PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                PNP.CKSAlternatingTMCore.Dir.move]
              simp only [hdi]
              omega
            · rw [writeAt_getD]
              split
              · rename_i hkw; rw [hkw, ← hw]; exact htp_eq _
              · rw [← hw]; exact htp_eq k
            · simp only [FullCfg.spaceUsed, writeAt_length, PNP.CKSAlternatingTMCore.TCfg.size,
                PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                PNP.CKSAlternatingTMCore.writeAt_length] at hsp ⊢
              have hsp0 : ((detTapeATMToSpaceTM M).fullRun x u).spaceUsed ≤ ct.size := hsp
              simp only [FullCfg.spaceUsed, PNP.CKSAlternatingTMCore.TCfg.size] at hsp0
              omega
        | rightEnd =>
            dsimp only
            rw [detTape_δ_bounce_rightEnd, detTape_blank]
            dsimp only
            refine ⟨rfl, ?_, ?_, rfl, fun k => ?_, ?_⟩
            · dsimp only [moveInput]; omega
            · dsimp only [moveInput, PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                PNP.CKSAlternatingTMCore.Dir.move]
              simp only [hdi]
              omega
            · rw [writeAt_getD]
              split
              · rename_i hkw; rw [hkw, ← hw]; exact htp_eq _
              · rw [← hw]; exact htp_eq k
            · simp only [FullCfg.spaceUsed, writeAt_length, PNP.CKSAlternatingTMCore.TCfg.size,
                PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                PNP.CKSAlternatingTMCore.writeAt_length] at hsp ⊢
              have hsp0 : ((detTapeATMToSpaceTM M).fullRun x u).spaceUsed ≤ ct.size := hsp
              simp only [FullCfg.spaceUsed, PNP.CKSAlternatingTMCore.TCfg.size] at hsp0
              omega

private theorem detTape_reach_to_fullRun {Q Γ : Type}
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (hdet : M.IsDet) (x : List Bool) :
    ∀ {n : Nat} {c0 ct : PNP.CKSAlternatingTMCore.TCfg Q Γ},
      (M.toATM x).Reach n c0 ct →
      ∀ {u : Nat}, DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x u) c0 →
      ∃ v : Nat, u ≤ v ∧
        DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x v) ct := by
  intro n c0 ct hr
  induction hr with
  | refl c0 => exact fun {u} hrel => ⟨u, le_rfl, hrel⟩
  | step hact hmem _ ih =>
      intro u hrel
      rcases detTape_one_step_strong M hdet x hrel hact hmem with h1 | ⟨_, _, _, h2⟩
      · obtain ⟨v, hle, hvrel⟩ := ih h1
        exact ⟨v, by omega, hvrel⟩
      · obtain ⟨v, hle, hvrel⟩ := ih h2
        exact ⟨v, by omega, hvrel⟩

private theorem detTape_step1_rel {Q Γ : Type}
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : List Bool) :
    DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x 1) M.init := by
  have hhalt : (detTapeATMToSpaceTM M).halt ((detTapeATMToSpaceTM M).fullRun x 0).state = none := rfl
  have hfc0 : (detTapeATMToSpaceTM M).fullRun x 0 =
      FullCfg.init (detTapeATMToSpaceTM M) x.length := rfl
  rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt, hfc0]
  dsimp only [FullCfg.init, PNP.CKSAlternatingTMCore.TapeATM.init]
  rw [detTape_start, detTape_δ_startInit, detTape_blank]
  dsimp only
  refine ⟨rfl, le_rfl, rfl, rfl, fun k => ?_, by simp [FullCfg.spaceUsed, writeAt_length,
    PNP.CKSAlternatingTMCore.TCfg.size]⟩
  rw [writeAt_getD]
  simp [List.getD]

private def DetTapePosInv {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (S : Nat) (x : List Bool) (u : Nat) : Prop :=
  let fc := (detTapeATMToSpaceTM M).fullRun x (u + 1)
  fc.spaceUsed ≤ S ∧
  (fc.state = .rejHalt ∨
   (∃ ct, (∃ n, (M.toATM x).Reach n M.init ct) ∧ DetTapeCfgRel M x fc ct) ∨
   (∃ q, fc.state = .bounce q ∧
     ∃ ct, (∃ n, (M.toATM x).Reach n M.init ct) ∧
       DetTapeCfgRel M x ((detTapeATMToSpaceTM M).fullRun x (u + 2)) ct))

private theorem detTape_fullRun_pos_inv {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (hdet : M.IsDet) (x : List Bool) {S : Nat}
    (hsb : (M.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size S M.init) :
    ∀ u : Nat, DetTapePosInv M S x u := by
  intro u
  induction u with
  | zero =>
      have h1 := detTape_step1_rel M x
      exact ⟨le_trans h1.2.2.2.2.2 hsb.self, Or.inr (Or.inl ⟨M.init, ⟨0, .refl _⟩, h1⟩)⟩
  | succ u ih =>
      unfold DetTapePosInv at ih ⊢
      dsimp only at ih ⊢
      rcases ih with ⟨hsp_u, hrej | ⟨ct, ⟨n, hn⟩, hrel⟩ | ⟨_, _, ct, ⟨n, hn⟩, hrel⟩⟩
      · have hhalt : (detTapeATMToSpaceTM M).halt
            ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = some false := by
          rw [hrej]; rfl
        rw [SpaceTM.fullRun, SpaceTM.fullStepPad_some _ x hhalt]
        exact ⟨hsp_u, Or.inl hrej⟩
      · cases hm : M.mode ct.state with
        | acc =>
            have hhalt : (detTapeATMToSpaceTM M).halt
                ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = some true := by
              rw [hrel.1, detTape_halt_step, hm]
            rw [SpaceTM.fullRun, SpaceTM.fullStepPad_some _ x hhalt]
            exact ⟨hsp_u, Or.inr (Or.inl ⟨ct, ⟨n, hn⟩, hrel⟩)⟩
        | rej =>
            have hhalt : (detTapeATMToSpaceTM M).halt
                ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = some false := by
              rw [hrel.1, detTape_halt_step, hm]
            rw [SpaceTM.fullRun, SpaceTM.fullStepPad_some _ x hhalt]
            exact ⟨hsp_u, Or.inr (Or.inl ⟨ct, ⟨n, hn⟩, hrel⟩)⟩
        | univ => exact absurd hm (hdet.1 ct.state)
        | exist =>
            have hhalt : (detTapeATMToSpaceTM M).halt
                ((detTapeATMToSpaceTM M).fullRun x (u + 1)).state = none := by
              rw [hrel.1, detTape_halt_step, hm]
            have hsym : inSymToOptBool
                (readInput x ((detTapeATMToSpaceTM M).fullRun x (u + 1)).ihead) = x[ct.ihead]? := by
              rw [hrel.2.2.1]; exact inSymToOptBool_readInput hrel.2.1
            have hws : ((detTapeATMToSpaceTM M).fullRun x (u + 1)).tape.getD
                ((detTapeATMToSpaceTM M).fullRun x (u + 1)).whead M.blank =
                ct.tape.getD ct.whead M.blank := by
              rw [hrel.2.2.2.1, hrel.2.2.2.2.1]
            cases hd : M.delta ct.state x[ct.ihead]? (ct.tape.getD ct.whead M.blank) with
            | nil =>
                have hfc : ((detTapeATMToSpaceTM M).fullRun x (u + 2)).state = .rejHalt ∧
                    ((detTapeATMToSpaceTM M).fullRun x (u + 2)).spaceUsed ≤ S := by
                  rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none _ x hhalt]
                  rw [hrel.1, detTape_δ_step, hsym, detTape_blank, hws, hd]
                  dsimp only [List.head?]
                  refine ⟨rfl, ?_⟩
                  simp only [FullCfg.spaceUsed, writeAt_length]
                  have hsp0 : ((detTapeATMToSpaceTM M).fullRun x (u + 1)).spaceUsed ≤ ct.size :=
                    hrel.2.2.2.2.2
                  have hs_ct : ct.size ≤ S := hsb n ct hn
                  simp only [FullCfg.spaceUsed] at hsp0
                  omega
                exact ⟨hfc.2, Or.inl hfc.1⟩
            | cons tr tl =>
                have hmem : M.applyTr x.length ct tr ∈ (M.toATM x).next ct := by
                  simp only [PNP.CKSAlternatingTMCore.TapeATM.toATM, List.mem_map]
                  refine ⟨tr, ?_, rfl⟩
                  rw [hd]
                  simp
                have hact : ((M.toATM x).mode ct).IsActive := Or.inl hm
                have hreach' : (M.toATM x).Reach (n + 1) M.init (M.applyTr x.length ct tr) :=
                  (M.toATM x).reach_snoc hn hact hmem
                rcases detTape_one_step_strong M hdet x hrel hact hmem with
                  hstep1 | ⟨q, hbc, hspb, hstep2⟩
                · exact ⟨hstep1.2.2.2.2.2.trans (hsb (n + 1) _ hreach'),
                    Or.inr (Or.inl ⟨_, ⟨n + 1, hreach'⟩, hstep1⟩)⟩
                · exact ⟨hspb.trans (hsb (n + 1) _ hreach'),
                    Or.inr (Or.inr ⟨q, hbc, _, ⟨n + 1, hreach'⟩, hstep2⟩)⟩
      · exact ⟨hrel.2.2.2.2.2.trans (hsb n ct hn), Or.inr (Or.inl ⟨ct, ⟨n, hn⟩, hrel⟩)⟩

/-- Correctness of compiling a deterministic `TapeATM` into `detTapeATMToSpaceTM`: preserves both
space bounds (`SpaceBounded (S x.length) x`) and exact language acceptance without needing a `HaltsIn`
assumption. -/
theorem detTapeATMToSpaceTM_correct {Q Γ : Type} (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ)
    (hdet : M.IsDet) (S : Nat → Nat) (x : List Bool)
    (hsb : (M.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size (S x.length) M.init) :
    (detTapeATMToSpaceTM M).SpaceBounded (S x.length) x ∧
    ((detTapeATMToSpaceTM M).Accepts x ↔ (M.toATM x).Accepts M.init) := by
  constructor
  · intro t
    cases t with
    | zero =>
        have h1 : 1 ≤ S x.length := by
          simpa [PNP.CKSAlternatingTMCore.TapeATM.init_size] using hsb.self
        simp only [SpaceTM.fullRun, FullCfg.init_spaceUsed]
        omega
    | succ u =>
        exact Nat.le_succ_of_le (detTape_fullRun_pos_inv M hdet x hsb u).1
  · rw [(M.toATM x).accepts_iff_exists_eval]
    simp only [PNP.CKSAlternatingTMCore.ATM.eval_iff_path_of_nondet (M.toATM_isNondet hdet.1 x)]
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | zero => simp [SpaceTM.fullRun, FullCfg.init, detTapeATMToSpaceTM] at ht
      | succ u =>
          rcases (detTape_fullRun_pos_inv M hdet x hsb u).2 with
            hrej | ⟨ct, ⟨n, hn⟩, hrel⟩ | ⟨_, hbc, _, _, _⟩
          · rw [hrej, detTape_halt_rejHalt] at ht; cases ht
          · rw [hrel.1, detTape_halt_step] at ht
            cases hm : M.mode ct.state <;> simp [hm] at ht
            exact ⟨n, n, le_rfl, ct, hn, hm⟩
          · rw [hbc, detTape_halt_bounce] at ht; cases ht
    · rintro ⟨_, _, n, ct, hn, hm⟩
      obtain ⟨v, _, hrel⟩ := detTape_reach_to_fullRun M hdet x hn (detTape_step1_rel M x)
      refine ⟨v, ?_⟩
      rw [hrel.1, detTape_halt_step]
      simp only [PNP.CKSAlternatingTMCore.TapeATM.toATM] at hm
      simp [hm]

/-- **Bridge 2a (`weak_tape_det_to_halting_and_complement`):**
Every weak deterministic `TapeATM` language (`WeakTapeDetSpace`, without `HaltsIn` and despite
`TapeATM.dual` breaking `IsDet`) promotes unconditionally via `detTapeATMToSpaceTM` and
`sipser80_halting_space_simulation` into an always-halting `O(S(n))`-bit `DetSpaceSim` and its
always-halting `O(S(n))`-bit complement. -/
theorem weak_tape_det_to_halting_and_complement {Q Γ : Type} [Fintype Q] [Fintype Γ]
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (S : Nat → Nat) (L : List Bool → Prop)
    (hlog : ∀ n : Nat, Nat.log 2 (n + 2) ≤ S n)
    (hweak : WeakTapeDetSpace M S L) :
    ∃ C : Nat,
      InHaltingDSPACE (fun n => C * (S n + 1)) L ∧
      InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => ¬ L x) := by
  classical
  have : Nonempty Q := ⟨M.start⟩
  have : Nonempty Γ := ⟨M.blank⟩
  let _ : FinEnum Q := finEnumOfFintype Q
  let _ : FinEnum Γ := finEnumOfFintype Γ
  have hweak_st : InWeakSpaceTM S L := by
    refine ⟨DetTapeQ Q, Γ, inferInstance, inferInstance, inferInstance, inferInstance,
      detTapeATMToSpaceTM M, ?_, ?_⟩
    · intro x
      exact (detTapeATMToSpaceTM_correct M hweak.1 S x (hweak.2 x).1).1
    · intro x
      exact (detTapeATMToSpaceTM_correct M hweak.1 S x (hweak.2 x).1).2.trans (hweak.2 x).2
  obtain ⟨C, hsim⟩ := sipser80_halting_space_simulation S hlog L hweak_st
  exact ⟨C, hsim, halting_dspace_closed_under_complement_exact _ L hsim⟩

/-- **Bridge 2b (`sipser80_cks_unification`):**
Synthesizes `CKSAPTimeEqPSPACETheorem` evaluations (`APTIME = PSPACE`, `qbf_in_dspace`,
`sigma_in_dspace`) with Sipser (1980) halting deterministic space promotion for any `TapeATM`
deciding a language in deterministic space `S(n) ≥ log₂(n + 2)`. -/
theorem sipser80_cks_unification :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L → ∃ (Q Γ : Type)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : Nat), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
          (x.length ^ k + k) [] t' q → q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
            d.size ≤ x.length ^ k + k + 1) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ]
      (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (S : Nat → Nat) (L : List Bool → Bool),
      M.IsDet → (∀ n, Nat.log 2 (n + 2) ≤ S n) →
      M.DecidesInSpace S L →
      ∃ C : Nat,
        InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => L x = true) ∧
        InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => L x = false)) := by
  refine ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
      fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
      fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
    fun Q Γ _ _ M S L hdet hlog hdec => ?_⟩
  have hweak : WeakTapeDetSpace M S (fun x => L x = true) :=
    ⟨hdet, fun x => ⟨(hdec x).2.1, (hdec x).2.2⟩⟩
  obtain ⟨C, hpos, hneg⟩ := weak_tape_det_to_halting_and_complement M S _ hlog hweak
  refine ⟨C, hpos, ?_⟩
  obtain ⟨D, hhalt, hsp, hacc⟩ := hneg
  exact ⟨D, hhalt, hsp, fun x => (hacc x).trans (by cases L x <;> simp)⟩

/-! ## Section 3: `PippengerFischerObliviousTMCore` Bridge (`SpaceTM` to `MultiTapeTM 2`) -/

/-- Input-head position region tracked across Pippenger–Fischer `MultiTapeTM 2` simulation. -/
inductive PFIPos where
  -- Input head is virtually on the left endmarker (`MultiTapeTM` tape `0` head sits at `0`).
  | atLeft
  -- Input head is at cell `0 ≤ head 0 < |x|`, simulating `SpaceTM.ihead = head 0 + 1`.
  | onInput
  -- Input head is virtually on the right endmarker (`MultiTapeTM` tape `0` head sits at `|x|`).
  | atRight
  deriving DecidableEq

/-- Control states compiling a `SpaceTM Q Γ` into a `2`-tape Pippenger–Fischer `MultiTapeTM`. -/
inductive SpaceToPFQ (Q : Type) where
  -- Initial step moving tape `1` left to `-1`.
  | init0
  -- Second setup step writing `.sentinel` at `(tape 1, -1)` and returning tape `1` to `0`.
  | init1
  -- Active `SpaceTM` step in region `pos` and control state `q`.
  | exec (pos : PFIPos) (q : Q)
  -- Work-head boundary check after moving tape `1` (bounces off `.sentinel` at `-1`).
  | chkW (pos : PFIPos) (di : Dir) (q' : Q)
  -- Input-head check after moving tape `0` left (bounces off `.blank` at `-1` to `.atLeft`).
  | chkLeft (q' : Q)
  -- Input-head check after moving tape `0` right (transitions to `.atRight` on `.blank`).
  | chkRight (q' : Q)
  deriving DecidableEq

/-- Shared tape alphabet for `spaceTMToMultiTape`: binary input symbols, `Γ` work cells, and a
left work-tape sentinel. -/
inductive SpaceToPFΓ (Γ : Type) where
  -- Unvisited cell / endmarker blank.
  | blank
  -- Input bit symbol written initially on tape `0`.
  | bit (b : Bool)
  -- Explicitly written `SpaceTM` work-tape symbol.
  | work (g : Γ)
  -- Left work-tape wall written at cell `-1` on tape `1`.
  | sentinel
  deriving DecidableEq

/-- Translate `SpaceTM.Dir` to Pippenger–Fischer `Dir`. -/
def dirToPF : Dir → PNP.PippengerFischerObliviousTMCore.Dir
  | .left => .L
  | .stay => .S
  | .right => .R

/-- Decode input tape symbol at `PFIPos` from tape `0` cell. -/
private def pfInSym {Γ : Type} (pos : PFIPos) (s0 : SpaceToPFΓ Γ) : InSym :=
  match pos with
  | .atLeft => .leftEnd
  | .atRight => .rightEnd
  | .onInput => match s0 with | .bit b => .bit b | _ => .rightEnd

/-- Decode `SpaceTM` work-tape symbol from tape `1` cell. -/
private def pfWSym {Q Γ : Type} (M₀ : SpaceTM Q Γ) (s1 : SpaceToPFΓ Γ) : Γ :=
  match s1 with
  | .work g => g
  | _ => M₀.blank

/-- Next state for `.chkW` transition in `spaceTMToMultiTape`. -/
private def pfChkWState {Q Γ : Type} (pos : PFIPos) (di : Dir) (q' : Q)
    (s0 : SpaceToPFΓ Γ) : SpaceToPFQ Q :=
  match pos with
  | .atLeft =>
      match di with
      | .right => match s0 with | .bit _ => .exec .onInput q' | _ => .exec .atRight q'
      | _ => .exec .atLeft q'
  | .onInput =>
      match di with
      | .stay => .exec .onInput q'
      | .left => .chkLeft q'
      | .right => .chkRight q'
  | .atRight =>
      match di with
      | .left => .chkLeft q'
      | _ => .exec .atRight q'

/-- Tape `0` head move direction for `.chkW` transition in `spaceTMToMultiTape`. -/
private def pfChkWDir0 (pos : PFIPos) (di : Dir) :
    PNP.PippengerFischerObliviousTMCore.Dir :=
  match pos with
  | .atLeft => .S
  | .onInput => match di with | .stay => .S | .left => .L | .right => .R
  | .atRight => match di with | .left => .L | _ => .S

/-- Exact `2`-tape Pippenger–Fischer `MultiTapeTM` simulation of `M₀ : SpaceTM Q Γ`. -/
def spaceTMToMultiTape {Q Γ : Type} (M₀ : SpaceTM Q Γ) :
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ) where
  start := .init0
  accept
    | .exec _ q => decide (M₀.halt q = some true)
    | _ => false
  blank := .blank
  inp b := .bit b
  δ st scanned :=
    let s0 := scanned 0
    let s1 := scanned 1
    match st with
    | .init0 => (.init1, fun j => if j.val = 0 then s0 else s1,
        fun j => if j.val = 0 then .S else .L)
    | .init1 => (.exec .atLeft M₀.start, fun j => if j.val = 0 then s0 else .sentinel,
        fun j => if j.val = 0 then .S else .R)
    | .exec pos q =>
        match M₀.halt q with
        | some _ => (.exec pos q, fun j => if j.val = 0 then s0 else s1, fun _ => .S)
        | none =>
            let tr := M₀.δ q (pfInSym pos s0) (pfWSym M₀ s1)
            (.chkW pos tr.2.2.1 tr.1,
              fun j => if j.val = 0 then s0 else .work tr.2.1,
              fun j => if j.val = 0 then .S else dirToPF tr.2.2.2)
    | .chkW pos di q' =>
        let d1 : PNP.PippengerFischerObliviousTMCore.Dir :=
          match s1 with | .sentinel => .R | _ => .S
        (pfChkWState pos di q' s0, fun j => if j.val = 0 then s0 else s1,
          fun j => if j.val = 0 then pfChkWDir0 pos di else d1)
    | .chkLeft q' =>
        (match s0 with | .bit _ => .exec .onInput q' | _ => .exec .atLeft q',
          fun j => if j.val = 0 then s0 else s1,
          fun j => if j.val = 0 then
            (match s0 with
              | .bit _ => PNP.PippengerFischerObliviousTMCore.Dir.S | _ => .R)
            else .S)
    | .chkRight q' =>
        (match s0 with | .bit _ => .exec .onInput q' | _ => .exec .atRight q',
          fun j => if j.val = 0 then s0 else s1, fun _ => .S)

private theorem pf_start {Q Γ : Type} (M₀ : SpaceTM Q Γ) :
    (spaceTMToMultiTape M₀).start = .init0 := rfl

private theorem pf_δ_init0 {Q Γ : Type} (M₀ : SpaceTM Q Γ) (s : Fin 2 → SpaceToPFΓ Γ) :
    (spaceTMToMultiTape M₀).δ .init0 s =
      (.init1, fun j => if j.val = 0 then s 0 else s 1, fun j => if j.val = 0 then .S else .L) := rfl

private theorem pf_accept_init0 {Q Γ : Type} (M₀ : SpaceTM Q Γ) :
    (spaceTMToMultiTape M₀).accept .init0 = false := rfl

private theorem pf_accept_init1 {Q Γ : Type} (M₀ : SpaceTM Q Γ) :
    (spaceTMToMultiTape M₀).accept .init1 = false := rfl

private def PFTapeRel {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    (c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ))
    (fc : FullCfg Q Γ x.length) : Prop :=
  (∃ pos : PFIPos,
    c.state = .exec pos fc.state ∧
    (pos = .atLeft → fc.ihead.val = 0 ∧ c.head 0 = 0) ∧
    (pos = .onInput → 1 ≤ fc.ihead.val ∧ fc.ihead.val ≤ x.length ∧
      c.head 0 = (fc.ihead.val : ℤ) - 1) ∧
    (pos = .atRight → fc.ihead.val = x.length + 1 ∧ c.head 0 = x.length)) ∧
  c.head 1 = fc.whead ∧
  (∀ k : ℤ, c.tape 0 k =
    if 0 ≤ k ∧ k < x.length then .bit (x.getD k.toNat false) else .blank) ∧
  c.tape 1 (-1) = .sentinel ∧
  (∀ k : Nat, match c.tape 1 k with
    | .blank => fc.tape.getD k M₀.blank = M₀.blank
    | .work g => fc.tape.getD k M₀.blank = g
    | _ => False)

private theorem pf_lookup_eq_getD (x : List Bool) (k : Nat) :
    PNP.OracleCircuit.lookup x k = x.getD k false := by
  simp [PNP.OracleCircuit.lookup, List.getD_eq_getElem?_getD]

private theorem fin2_fun_eq {α : Type} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  funext j
  rcases j with ⟨_ | _ | _, hv⟩
  · exact h0
  · exact h1
  · omega

private theorem fin2_fun2_eq {α β : Type} {f g : Fin 2 → α → β}
    (h0 : ∀ a, f 0 a = g 0 a) (h1 : ∀ a, f 1 a = g 1 a) : f = g := by
  funext j a
  rcases j with ⟨_ | _ | _, hv⟩
  · exact h0 a
  · exact h1 a
  · omega

private theorem pfi_ne_al_oi {P : Prop} : PFIPos.atLeft = .onInput → P := fun h => by cases h
private theorem pfi_ne_al_ar {P : Prop} : PFIPos.atLeft = .atRight → P := fun h => by cases h
private theorem pfi_ne_oi_al {P : Prop} : PFIPos.onInput = .atLeft → P := fun h => by cases h
private theorem pfi_ne_oi_ar {P : Prop} : PFIPos.onInput = .atRight → P := fun h => by cases h
private theorem pfi_ne_ar_al {P : Prop} : PFIPos.atRight = .atLeft → P := fun h => by cases h
private theorem pfi_ne_ar_oi {P : Prop} : PFIPos.atRight = .onInput → P := fun h => by cases h

private theorem pf_update_self_apply {α β : Type} [DecidableEq α] (f : α → β) (a x : α) :
    Function.update f a (f a) x = f x := by
  by_cases h : x = a <;> simp [Function.update, h]

private theorem spaceTMToMultiTape_init2 {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) :
    PFTapeRel M₀ x ((spaceTMToMultiTape M₀).run x 2) (M₀.fullRun x 0) := by
  have h1 : (spaceTMToMultiTape M₀).run x 1 =
      ⟨.init1,
        fun j c => if j.val = 0 then (spaceTMToMultiTape M₀).initTape x 0 c
          else (spaceTMToMultiTape M₀).initTape x 1 c,
        fun j => if j.val = 0 then 0 else -1⟩ := by
    dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.run,
      PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step,
      PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initCfg,
      PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
    rw [pf_start, pf_δ_init0]
    congr 1
    · refine fin2_fun2_eq (fun c => ?_) (fun c => ?_)
      · simp only [Fin.val_zero, ↓reduceIte, Function.update]
        split_ifs with hc <;> first | (subst hc; rfl) | rfl
      · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Function.update]
        split_ifs with hc <;> first | (subst hc; rfl) | rfl
    · refine fin2_fun_eq ?_ ?_ <;>
        simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt]
  have h2 : (spaceTMToMultiTape M₀).run x 2 =
      (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x 1) := rfl
  rw [h2, h1]
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  refine ⟨⟨.atLeft, rfl, fun _ => ⟨rfl, rfl⟩, pfi_ne_al_oi, pfi_ne_al_ar⟩,
    ?_, fun k => ?_, ?_, fun k => ?_⟩
  · simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt, SpaceTM.fullRun, FullCfg.init]
  · by_cases hk0 : k = 0
    · subst hk0
      simp [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initTape, Function.update,
        pf_lookup_eq_getD]
    · simp only [Fin.val_zero, ↓reduceIte, Function.update, hk0]
      by_cases hkr : 0 ≤ k ∧ k < x.length
      · simp [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initTape, hkr, pf_lookup_eq_getD]
      · simp [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initTape, hkr]
  · simp [Function.update]
  · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Function.update]
    have hne : (k : ℤ) ≠ (-1 : ℤ) := by omega
    simp [hne, PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initTape, SpaceTM.fullRun,
      FullCfg.init, List.getD]

private theorem pf_step_exec_some {Q Γ : Type} (M₀ : SpaceTM Q Γ)
    {c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ)}
    {pos : PFIPos} {q : Q} {b : Bool}
    (hst : c.state = .exec pos q) (hh : M₀.halt q = some b) :
    (spaceTMToMultiTape M₀).step c = ⟨.exec pos q, c.tape, c.head⟩ := by
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  rw [hst]; dsimp only; rw [hh]
  congr 1
  · exact fin2_fun2_eq (pf_update_self_apply _ _) (pf_update_self_apply _ _)
  · exact fin2_fun_eq (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt])
      (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt])

private theorem pf_step_exec_none {Q Γ : Type} (M₀ : SpaceTM Q Γ)
    {c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ)}
    {pos : PFIPos} {q : Q} {inSym : InSym} {wSym : Γ}
    (hst : c.state = .exec pos q) (hh : M₀.halt q = none)
    (hin : pfInSym pos (c.tape 0 (c.head 0)) = inSym)
    (hw : pfWSym M₀ (c.tape 1 (c.head 1)) = wSym) :
    (spaceTMToMultiTape M₀).step c =
      let tr := M₀.δ q inSym wSym
      ⟨.chkW pos tr.2.2.1 tr.1,
        fun j => if j.val = 0 then c.tape 0
          else Function.update (c.tape 1) (c.head 1) (.work tr.2.1),
        fun j => if j.val = 0 then c.head 0
          else c.head 1 + (dirToPF tr.2.2.2).toInt⟩ := by
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  rw [hst]; dsimp only; rw [hh]; dsimp only; rw [hin, hw]
  congr 1
  · exact fin2_fun2_eq (pf_update_self_apply _ _) (fun _ => rfl)
  · exact fin2_fun_eq (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt]) rfl

private theorem pf_step_chkW {Q Γ : Type} (M₀ : SpaceTM Q Γ)
    {c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ)}
    {pos : PFIPos} {di : Dir} {q' : Q} (hst : c.state = .chkW pos di q') :
    (spaceTMToMultiTape M₀).step c =
      ⟨pfChkWState pos di q' (c.tape 0 (c.head 0)),
       c.tape,
       fun j => if j.val = 0 then c.head 0 + (pfChkWDir0 pos di).toInt
         else c.head 1 + (match c.tape 1 (c.head 1) with
           | .sentinel => PNP.PippengerFischerObliviousTMCore.Dir.R | _ => .S).toInt⟩ := by
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  rw [hst]
  congr 1
  · exact fin2_fun2_eq (pf_update_self_apply _ _) (pf_update_self_apply _ _)
  · exact fin2_fun_eq rfl rfl

private theorem pf_step_chkLeft {Q Γ : Type} (M₀ : SpaceTM Q Γ)
    {c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ)}
    {q' : Q} (hst : c.state = .chkLeft q') :
    (spaceTMToMultiTape M₀).step c =
      ⟨(match c.tape 0 (c.head 0) with
        | .bit _ => .exec .onInput q' | _ => .exec .atLeft q'),
       c.tape,
       fun j => if j.val = 0 then
           c.head 0 + (match c.tape 0 (c.head 0) with
             | .bit _ => PNP.PippengerFischerObliviousTMCore.Dir.S | _ => .R).toInt
         else c.head 1⟩ := by
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  rw [hst]
  congr 1
  · exact fin2_fun2_eq (pf_update_self_apply _ _) (pf_update_self_apply _ _)
  · exact fin2_fun_eq rfl (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt])

private theorem pf_step_chkRight {Q Γ : Type} (M₀ : SpaceTM Q Γ)
    {c : PNP.PippengerFischerObliviousTMCore.Cfg 2 (SpaceToPFQ Q) (SpaceToPFΓ Γ)}
    {q' : Q} (hst : c.state = .chkRight q') :
    (spaceTMToMultiTape M₀).step c =
      ⟨(match c.tape 0 (c.head 0) with
        | .bit _ => .exec .onInput q' | _ => .exec .atRight q'),
       c.tape, c.head⟩ := by
  dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step, spaceTMToMultiTape,
    PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
  rw [hst]
  congr 1
  · exact fin2_fun2_eq (pf_update_self_apply _ _) (pf_update_self_apply _ _)
  · exact fin2_fun_eq (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt])
      (by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt])

private def pfDelta {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    (fc : FullCfg Q Γ x.length) : Nat :=
  match M₀.halt fc.state with
  | some _ => 1
  | none =>
      let tr := M₀.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M₀.blank)
      if fc.ihead.val = 0 then 2
      else if fc.ihead.val ≤ x.length then
        match tr.2.2.1 with | .stay => 2 | _ => 3
      else
        match tr.2.2.1 with | .left => 3 | _ => 2

private theorem pfDelta_pos {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    (fc : FullCfg Q Γ x.length) : 1 ≤ pfDelta M₀ x fc := by
  unfold pfDelta
  cases hh : M₀.halt fc.state with
  | some _ => simp
  | none =>
      dsimp only
      split_ifs
      · decide
      · cases (M₀.δ fc.state (readInput x fc.ihead)
          (fc.tape.getD fc.whead M₀.blank)).2.2.1 <;> decide
      · cases (M₀.δ fc.state (readInput x fc.ihead)
          (fc.tape.getD fc.whead M₀.blank)).2.2.1 <;> decide

private theorem pfDelta_atLeft {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} (hh : M₀.halt fc.state = none) (hi0 : fc.ihead.val = 0) :
    pfDelta M₀ x fc = 2 := by
  unfold pfDelta; rw [hh]; dsimp only; simp only [hi0, ↓reduceIte]

private theorem pfDelta_onInput_stay {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} (hh : M₀.halt fc.state = none)
    (hne0 : fc.ihead.val ≠ 0) (hle : fc.ihead.val ≤ x.length)
    (hdi : (M₀.δ fc.state (readInput x fc.ihead)
      (fc.tape.getD fc.whead M₀.blank)).2.2.1 = .stay) :
    pfDelta M₀ x fc = 2 := by
  unfold pfDelta; rw [hh]; dsimp only; simp only [hne0, hle, ↓reduceIte]
  change (match (M₀.δ fc.state (readInput x fc.ihead)
    (fc.tape.getD fc.whead M₀.blank)).2.2.1 with | .stay => 2 | _ => 3) = 2
  rw [hdi]

private theorem pfDelta_onInput_move {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} (hh : M₀.halt fc.state = none)
    (hne0 : fc.ihead.val ≠ 0) (hle : fc.ihead.val ≤ x.length) {d : Dir} (hd : d ≠ .stay)
    (hdi : (M₀.δ fc.state (readInput x fc.ihead)
      (fc.tape.getD fc.whead M₀.blank)).2.2.1 = d) :
    pfDelta M₀ x fc = 3 := by
  unfold pfDelta; rw [hh]; dsimp only; simp only [hne0, hle, ↓reduceIte]
  change (match (M₀.δ fc.state (readInput x fc.ihead)
    (fc.tape.getD fc.whead M₀.blank)).2.2.1 with | .stay => 2 | _ => 3) = 3
  rw [hdi]; cases d <;> first | exact absurd rfl hd | rfl

private theorem pfDelta_atRight_left {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} (hh : M₀.halt fc.state = none)
    (hne0 : fc.ihead.val ≠ 0) (hng : ¬ (fc.ihead.val ≤ x.length))
    (hdi : (M₀.δ fc.state (readInput x fc.ihead)
      (fc.tape.getD fc.whead M₀.blank)).2.2.1 = .left) :
    pfDelta M₀ x fc = 3 := by
  unfold pfDelta; rw [hh]; dsimp only; simp only [hne0, hng, ↓reduceIte]
  change (match (M₀.δ fc.state (readInput x fc.ihead)
    (fc.tape.getD fc.whead M₀.blank)).2.2.1 with | .left => 3 | _ => 2) = 3
  rw [hdi]

private theorem pfDelta_atRight_other {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool)
    {fc : FullCfg Q Γ x.length} (hh : M₀.halt fc.state = none)
    (hne0 : fc.ihead.val ≠ 0) (hng : ¬ (fc.ihead.val ≤ x.length)) {d : Dir} (hd : d ≠ .left)
    (hdi : (M₀.δ fc.state (readInput x fc.ihead)
      (fc.tape.getD fc.whead M₀.blank)).2.2.1 = d) :
    pfDelta M₀ x fc = 2 := by
  unfold pfDelta; rw [hh]; dsimp only; simp only [hne0, hng, ↓reduceIte]
  change (match (M₀.δ fc.state (readInput x fc.ihead)
    (fc.tape.getD fc.whead M₀.blank)).2.2.1 with | .left => 3 | _ => 2) = 2
  rw [hdi]; cases d <;> first | exact absurd rfl hd | rfl

private theorem pf_one_step {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) (u : Nat)
    (fc : FullCfg Q Γ x.length)
    (hrel : PFTapeRel M₀ x ((spaceTMToMultiTape M₀).run x u) fc) :
    PFTapeRel M₀ x ((spaceTMToMultiTape M₀).run x (u + pfDelta M₀ x fc)) (M₀.fullStepPad x fc) ∧
    (∀ d : Nat, 0 < d → d < pfDelta M₀ x fc →
      (spaceTMToMultiTape M₀).accept ((spaceTMToMultiTape M₀).run x (u + d)).state = false) := by
  obtain ⟨⟨pos, hst, hAL, hOI, hAR⟩, hw, htp0, hsent, htp1⟩ := hrel
  set c0 := (spaceTMToMultiTape M₀).run x u with hc0
  cases hh : M₀.halt fc.state with
  | some b =>
      have hdel : pfDelta M₀ x fc = 1 := by simp [pfDelta, hh]
      rw [hdel]
      refine ⟨?_, fun d hd0 hlt => by omega⟩
      rw [SpaceTM.fullStepPad_some M₀ x hh, PNP.PippengerFischerObliviousTMCore.MultiTapeTM.run,
        ← hc0, pf_step_exec_some M₀ hst hh]
      exact ⟨⟨pos, rfl, hAL, hOI, hAR⟩, hw, htp0, hsent, htp1⟩
  | none =>
      have hinSym : pfInSym pos (c0.tape 0 (c0.head 0)) = readInput x fc.ihead := by
        cases pos with
        | atLeft =>
            have h0 := (hAL rfl).1
            simp [pfInSym, readInput, h0]
        | atRight =>
            have hR := (hAR rfl).1
            have hne0' : fc.ihead ≠ 0 := fun h => by rw [h] at hR; simp at hR
            have hng : ¬ (fc.ihead.val ≤ x.length) := by omega
            simp [pfInSym, readInput, hne0', hng]
        | onInput =>
            obtain ⟨h1, hle, hd⟩ := hOI rfl
            have hne0' : fc.ihead ≠ 0 := fun h => by rw [h] at h1; simp at h1
            have hlt : fc.ihead.val - 1 < x.length := by omega
            have ht0 : c0.tape 0 (c0.head 0) = .bit (x[fc.ihead.val - 1]'hlt) := by
              rw [htp0, hd]
              have h0k : (0 : ℤ) ≤ (fc.ihead.val : ℤ) - 1 := by omega
              have hkL : (fc.ihead.val : ℤ) - 1 < (x.length : ℤ) := by omega
              have htoN : ((fc.ihead.val : ℤ) - 1).toNat = fc.ihead.val - 1 := by omega
              simp only [h0k, hkL, and_self, ↓reduceIte, htoN, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hlt, Option.getD_some]
            simp [pfInSym, ht0, readInput, hne0', hle]
      have hwSym : pfWSym M₀ (c0.tape 1 (c0.head 1)) = fc.tape.getD fc.whead M₀.blank := by
        rw [hw]
        have h1 := htp1 fc.whead
        cases htk : c0.tape 1 (fc.whead : ℤ) <;> rw [htk] at h1
        · exact h1.symm
        · exact absurd h1 False.elim
        · exact h1.symm
        · exact absurd h1 False.elim
      set tr := M₀.δ fc.state (readInput x fc.ihead) (fc.tape.getD fc.whead M₀.blank)
      let w' : Nat :=
        match tr.2.2.2 with | .left => fc.whead - 1 | .stay => fc.whead | .right => fc.whead + 1
      have hw'_nonneg : ∀ k : Nat, (Function.update (c0.tape 1) (fc.whead : ℤ) (.work tr.2.1)) (k : ℤ) =
          if k = fc.whead then .work tr.2.1 else c0.tape 1 (k : ℤ) := by
        intro k
        by_cases hk : k = fc.whead
        · subst hk; simp [Function.update]
        · have hne : (k : ℤ) ≠ (fc.whead : ℤ) := by omega
          simp [Function.update, hne, hk]
      have hstep1 : (spaceTMToMultiTape M₀).run x (u + 1) =
          ⟨.chkW pos tr.2.2.1 tr.1,
            fun j => if j.val = 0 then c0.tape 0
              else Function.update (c0.tape 1) (c0.head 1) (.work tr.2.1),
            fun j => if j.val = 0 then c0.head 0
              else (fc.whead : ℤ) + (dirToPF tr.2.2.2).toInt⟩ := by
        rw [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.run, ← hc0,
          pf_step_exec_none M₀ hst hh hinSym hwSym]
        dsimp only [tr]
        rw [hw]
      set c1 := (spaceTMToMultiTape M₀).run x (u + 1) with hc1
      have hc1_t0 : ∀ k : ℤ, c1.tape 0 k =
          if 0 ≤ k ∧ k < x.length then .bit (x.getD k.toNat false) else .blank := by
        intro k; rw [hstep1]; exact htp0 k
      have hc1_sent : c1.tape 1 (-1) = .sentinel := by
        rw [hstep1]
        have hne : (-1 : ℤ) ≠ c0.head 1 := by omega
        simp [Function.update, hne, hsent]
      have hc1_t1 : ∀ k : Nat, match c1.tape 1 (k : ℤ) with
          | .blank => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = M₀.blank
          | .work g => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = g
          | _ => False := by
        intro k
        rw [hstep1]
        simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hw, hw'_nonneg k, writeAt_getD]
        split_ifs with hk
        · rfl
        · exact htp1 k
      have hchkW_whead : c1.head 1 + (match c1.tape 1 (c1.head 1) with
          | .sentinel => PNP.PippengerFischerObliviousTMCore.Dir.R | _ => .S).toInt = (w' : ℤ) := by
        have hh1 : c1.head 1 = (fc.whead : ℤ) + (dirToPF tr.2.2.2).toInt := by
          rw [hstep1]; rfl
        have hht : ∀ k : Nat, c1.head 1 = (k : ℤ) →
            c1.head 1 + (match c1.tape 1 (c1.head 1) with
              | .sentinel => PNP.PippengerFischerObliviousTMCore.Dir.R | _ => .S).toInt =
            (k : ℤ) := by
          intro k hk
          rw [hk]
          have htk := hc1_t1 k
          cases hts : c1.tape 1 (k : ℤ) with
          | sentinel => rw [hts] at htk; exact False.elim htk
          | blank => rfl
          | bit _ => rw [hts] at htk; exact False.elim htk
          | work _ => rfl
        cases hdw : tr.2.2.2 with
        | stay =>
            have hk := hht fc.whead (by rw [hh1, hdw]; rfl)
            simpa [w', hdw] using hk
        | right =>
            have hk := hht (fc.whead + 1)
              (by rw [hh1, hdw]; simp [dirToPF, PNP.PippengerFischerObliviousTMCore.Dir.toInt])
            simpa [w', hdw] using hk
        | left =>
            by_cases hw0 : fc.whead = 0
            · have hm1 : c1.head 1 = (-1 : ℤ) := by
                rw [hh1, hw0, hdw]; simp [dirToPF, PNP.PippengerFischerObliviousTMCore.Dir.toInt]
              rw [hm1, hc1_sent]
              simp [hdw, hw0, w', PNP.PippengerFischerObliviousTMCore.Dir.toInt]
            · have hk := hht (fc.whead - 1)
                (by rw [hh1, hdw]; simp [dirToPF, PNP.PippengerFischerObliviousTMCore.Dir.toInt]; omega)
              simpa [w', hdw] using hk
      have hc1_acc : (spaceTMToMultiTape M₀).accept c1.state = false := by rw [hstep1]; rfl
      have hfc_next : M₀.fullStepPad x fc =
          ⟨tr.1, moveInput x.length tr.2.2.1 fc.ihead, w',
            writeAt M₀.blank fc.tape fc.whead tr.2.1⟩ := SpaceTM.fullStepPad_none M₀ x hh
      cases pos with
      | atLeft =>
          have hi0 := (hAL rfl).1
          have hc0_z := (hAL rfl).2
          have hc1_h0 : c1.head 0 = 0 := by rw [hstep1]; exact hc0_z
          have hc1_st : c1.state = .chkW .atLeft tr.2.2.1 tr.1 := by rw [hstep1]
          have hdel : pfDelta M₀ x fc = 2 := pfDelta_atLeft M₀ x hh hi0
          rw [hdel]
          refine ⟨?_, fun d hd0 hlt => by
              have : d = 1 := by omega
              subst this; exact hc1_acc⟩
          have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
              (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
          rw [h2step, hfc_next, ← hc1, pf_step_chkW M₀ hc1_st]
          cases hdi : tr.2.2.1 with
          | left =>
              refine ⟨⟨.atLeft, rfl, fun _ => ⟨by rw [moveInput_left_val, hi0],
                  by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]⟩,
                pfi_ne_al_oi, pfi_ne_al_ar⟩,
                by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
          | stay =>
              refine ⟨⟨.atLeft, rfl, fun _ => ⟨by rw [moveInput_stay_val, hi0],
                  by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]⟩,
                pfi_ne_al_oi, pfi_ne_al_ar⟩,
                by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
          | right =>
              by_cases hne : x.length = 0
              · have ht0 : c1.tape 0 (c1.head 0) = .blank := by rw [hc1_t0, hc1_h0, hne]; simp
                rw [ht0]
                refine ⟨⟨.atRight, rfl, pfi_ne_ar_al, pfi_ne_ar_oi,
                  fun _ => ⟨by simp [moveInput_right_val, hi0, hne],
                    by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0, hne]⟩⟩,
                  by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
              · have hpos : 0 < x.length := Nat.pos_of_ne_zero hne
                have ht0 : c1.tape 0 (c1.head 0) = .bit (x.getD 0 false) := by
                  rw [hc1_t0, hc1_h0]; simp [hpos]
                rw [ht0]
                refine ⟨⟨.onInput, rfl, pfi_ne_oi_al,
                  fun _ => ⟨by rw [moveInput_right_val, hi0]; split_ifs <;> omega,
                    by rw [moveInput_right_val, hi0]; split_ifs <;> omega,
                    by rw [moveInput_right_val, hi0]; split_ifs <;>
                      (simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]; try omega)⟩,
                  pfi_ne_oi_ar⟩,
                  by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
      | onInput =>
          obtain ⟨h1, hle, hd0⟩ := hOI rfl
          have hne0 : fc.ihead.val ≠ 0 := by omega
          have hc1_h0 : c1.head 0 = (fc.ihead.val : ℤ) - 1 := by rw [hstep1]; exact hd0
          have hc1_st : c1.state = .chkW .onInput tr.2.2.1 tr.1 := by rw [hstep1]
          cases hdi : tr.2.2.1 with
          | stay =>
              have hdel : pfDelta M₀ x fc = 2 := pfDelta_onInput_stay M₀ x hh hne0 hle hdi
              rw [hdel]
              refine ⟨?_, fun d hd0' hlt => by have : d = 1 := (by omega); subst this; exact hc1_acc⟩
              have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
              rw [h2step, hfc_next, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
              refine ⟨⟨.onInput, rfl, pfi_ne_oi_al,
                fun _ => ⟨by rw [moveInput_stay_val]; exact h1,
                  by rw [moveInput_stay_val]; exact hle,
                  by rw [moveInput_stay_val]
                     simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]⟩,
                pfi_ne_oi_ar⟩,
                by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
          | left =>
              have hdel : pfDelta M₀ x fc = 3 :=
                pfDelta_onInput_move M₀ x hh hne0 hle (by decide) hdi
              rw [hdel]
              have hstep2 : (spaceTMToMultiTape M₀).run x (u + 2) =
                  ⟨.chkLeft tr.1, c1.tape,
                    fun j => if j.val = 0 then (fc.ihead.val : ℤ) - 2 else (w' : ℤ)⟩ := by
                have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                    (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
                rw [h2step, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
                congr 1
                refine fin2_fun_eq
                  (by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]; omega)
                  (by simpa using hchkW_whead)
              set c2 := (spaceTMToMultiTape M₀).run x (u + 2) with hc2
              have hc2_acc : (spaceTMToMultiTape M₀).accept c2.state = false := by rw [hstep2]; rfl
              have hc2_t0 : ∀ k : ℤ, c2.tape 0 k =
                  if 0 ≤ k ∧ k < x.length then .bit (x.getD k.toNat false) else .blank := by
                intro k; rw [hstep2]; exact hc1_t0 k
              have hc2_sent : c2.tape 1 (-1) = .sentinel := by rw [hstep2]; exact hc1_sent
              have hc2_t1 : ∀ k : Nat, match c2.tape 1 (k : ℤ) with
                  | .blank => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = M₀.blank
                  | .work g => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = g
                  | _ => False := by
                intro k; rw [hstep2]; exact hc1_t1 k
              refine ⟨?_, fun d hd0' hlt => by
                  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
                  · exact hc1_acc
                  · exact hc2_acc⟩
              have h3step : (spaceTMToMultiTape M₀).run x (u + 3) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 2)) := rfl
              have hc2_st : c2.state = .chkLeft tr.1 := by rw [hstep2]
              have hc2_h0 : c2.head 0 = (fc.ihead.val : ℤ) - 2 := by rw [hstep2]; rfl
              have hc2_h1 : c2.head 1 = (w' : ℤ) := by rw [hstep2]; rfl
              rw [h3step, hfc_next, ← hc2, pf_step_chkLeft M₀ hc2_st, hdi]
              by_cases hi_one : fc.ihead.val = 1
              · have ht0 : c2.tape 0 (c2.head 0) = .blank := by rw [hc2_t0, hc2_h0, hi_one]; simp
                rw [ht0]
                refine ⟨⟨.atLeft, rfl, fun _ => ⟨by rw [moveInput_left_val, hi_one],
                  by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc2_h0, hi_one]⟩,
                  pfi_ne_al_oi, pfi_ne_al_ar⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩
              · have hge2 : 2 ≤ fc.ihead.val := by omega
                have h0k : (0 : ℤ) ≤ c2.head 0 := by rw [hc2_h0]; omega
                have hkL : c2.head 0 < (x.length : ℤ) := by rw [hc2_h0]; omega
                have ht0 : c2.tape 0 (c2.head 0) = .bit (x.getD (c2.head 0).toNat false) := by
                  simp only [hc2_t0, h0k, hkL, and_self, ↓reduceIte]
                rw [ht0]
                refine ⟨⟨.onInput, rfl, pfi_ne_oi_al,
                  fun _ => ⟨by rw [moveInput_left_val]; omega,
                    by rw [moveInput_left_val]; omega,
                    by rw [moveInput_left_val]
                       simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc2_h0]; omega⟩,
                  pfi_ne_oi_ar⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩
          | right =>
              have hdel : pfDelta M₀ x fc = 3 :=
                pfDelta_onInput_move M₀ x hh hne0 hle (by decide) hdi
              rw [hdel]
              have hstep2 : (spaceTMToMultiTape M₀).run x (u + 2) =
                  ⟨.chkRight tr.1, c1.tape,
                    fun j => if j.val = 0 then (fc.ihead.val : ℤ) else (w' : ℤ)⟩ := by
                have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                    (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
                rw [h2step, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
                congr 1
                refine fin2_fun_eq
                  (by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0])
                  (by simpa using hchkW_whead)
              set c2 := (spaceTMToMultiTape M₀).run x (u + 2) with hc2
              have hc2_acc : (spaceTMToMultiTape M₀).accept c2.state = false := by rw [hstep2]; rfl
              have hc2_t0 : ∀ k : ℤ, c2.tape 0 k =
                  if 0 ≤ k ∧ k < x.length then .bit (x.getD k.toNat false) else .blank := by
                intro k; rw [hstep2]; exact hc1_t0 k
              have hc2_sent : c2.tape 1 (-1) = .sentinel := by rw [hstep2]; exact hc1_sent
              have hc2_t1 : ∀ k : Nat, match c2.tape 1 (k : ℤ) with
                  | .blank => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = M₀.blank
                  | .work g => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = g
                  | _ => False := by
                intro k; rw [hstep2]; exact hc1_t1 k
              refine ⟨?_, fun d hd0' hlt => by
                  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
                  · exact hc1_acc
                  · exact hc2_acc⟩
              have h3step : (spaceTMToMultiTape M₀).run x (u + 3) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 2)) := rfl
              have hc2_st : c2.state = .chkRight tr.1 := by rw [hstep2]
              have hc2_h0 : c2.head 0 = (fc.ihead.val : ℤ) := by rw [hstep2]; rfl
              have hc2_h1 : c2.head 1 = (w' : ℤ) := by rw [hstep2]; rfl
              rw [h3step, hfc_next, ← hc2, pf_step_chkRight M₀ hc2_st, hdi]
              by_cases hltL : fc.ihead.val < x.length
              · have h0k : (0 : ℤ) ≤ c2.head 0 := by rw [hc2_h0]; omega
                have hkL : c2.head 0 < (x.length : ℤ) := by rw [hc2_h0]; omega
                have ht0 : c2.tape 0 (c2.head 0) = .bit (x.getD (c2.head 0).toNat false) := by
                  simp only [hc2_t0, h0k, hkL, and_self, ↓reduceIte]
                rw [ht0]
                refine ⟨⟨.onInput, rfl, pfi_ne_oi_al,
                  fun _ => ⟨by rw [moveInput_right_val]; split_ifs <;> omega,
                    by rw [moveInput_right_val]; split_ifs <;> omega,
                    by rw [moveInput_right_val]; split_ifs <;> (simp [hc2_h0]; try omega)⟩,
                  pfi_ne_oi_ar⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩
              · have hieq : fc.ihead.val = x.length := by omega
                have ht0 : c2.tape 0 (c2.head 0) = .blank := by
                  rw [hc2_t0, hc2_h0, hieq]; simp
                rw [ht0]
                refine ⟨⟨.atRight, rfl, pfi_ne_ar_al, pfi_ne_ar_oi,
                  fun _ => ⟨by rw [moveInput_right_val, hieq]; split_ifs <;> omega,
                    by rw [hc2_h0, hieq]⟩⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩
      | atRight =>
          have hiR := (hAR rfl).1
          have hc0_R := (hAR rfl).2
          have hne0 : fc.ihead.val ≠ 0 := by omega
          have hng : ¬ (fc.ihead.val ≤ x.length) := by omega
          have hc1_h0 : c1.head 0 = (x.length : ℤ) := by rw [hstep1]; exact hc0_R
          have hc1_st : c1.state = .chkW .atRight tr.2.2.1 tr.1 := by rw [hstep1]
          cases hdi : tr.2.2.1 with
          | stay =>
              have hdel : pfDelta M₀ x fc = 2 :=
                pfDelta_atRight_other M₀ x hh hne0 hng (by decide) hdi
              rw [hdel]
              refine ⟨?_, fun d hd0' hlt => by have : d = 1 := (by omega); subst this; exact hc1_acc⟩
              have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
              rw [h2step, hfc_next, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
              refine ⟨⟨.atRight, rfl, pfi_ne_ar_al, pfi_ne_ar_oi,
                fun _ => ⟨by rw [moveInput_stay_val]; exact hiR,
                  by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]⟩⟩,
                by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
          | right =>
              have hdel : pfDelta M₀ x fc = 2 :=
                pfDelta_atRight_other M₀ x hh hne0 hng (by decide) hdi
              rw [hdel]
              refine ⟨?_, fun d hd0' hlt => by have : d = 1 := (by omega); subst this; exact hc1_acc⟩
              have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
              rw [h2step, hfc_next, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
              refine ⟨⟨.atRight, rfl, pfi_ne_ar_al, pfi_ne_ar_oi,
                fun _ => ⟨by rw [moveInput_right_val, hiR]; split_ifs <;> omega,
                  by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]⟩⟩,
                by simpa using hchkW_whead, hc1_t0, hc1_sent, hc1_t1⟩
          | left =>
              have hdel : pfDelta M₀ x fc = 3 := pfDelta_atRight_left M₀ x hh hne0 hng hdi
              rw [hdel]
              have hstep2 : (spaceTMToMultiTape M₀).run x (u + 2) =
                  ⟨.chkLeft tr.1, c1.tape,
                    fun j => if j.val = 0 then (x.length : ℤ) - 1 else (w' : ℤ)⟩ := by
                have h2step : (spaceTMToMultiTape M₀).run x (u + 2) =
                    (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 1)) := rfl
                rw [h2step, ← hc1, pf_step_chkW M₀ hc1_st, hdi]
                congr 1
                refine fin2_fun_eq
                  (by simp [pfChkWDir0, PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc1_h0]; omega)
                  (by simpa using hchkW_whead)
              set c2 := (spaceTMToMultiTape M₀).run x (u + 2) with hc2
              have hc2_acc : (spaceTMToMultiTape M₀).accept c2.state = false := by rw [hstep2]; rfl
              have hc2_t0 : ∀ k : ℤ, c2.tape 0 k =
                  if 0 ≤ k ∧ k < x.length then .bit (x.getD k.toNat false) else .blank := by
                intro k; rw [hstep2]; exact hc1_t0 k
              have hc2_sent : c2.tape 1 (-1) = .sentinel := by rw [hstep2]; exact hc1_sent
              have hc2_t1 : ∀ k : Nat, match c2.tape 1 (k : ℤ) with
                  | .blank => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = M₀.blank
                  | .work g => (writeAt M₀.blank fc.tape fc.whead tr.2.1).getD k M₀.blank = g
                  | _ => False := by
                intro k; rw [hstep2]; exact hc1_t1 k
              refine ⟨?_, fun d hd0' hlt => by
                  rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
                  · exact hc1_acc
                  · exact hc2_acc⟩
              have h3step : (spaceTMToMultiTape M₀).run x (u + 3) =
                  (spaceTMToMultiTape M₀).step ((spaceTMToMultiTape M₀).run x (u + 2)) := rfl
              have hc2_st : c2.state = .chkLeft tr.1 := by rw [hstep2]
              have hc2_h0 : c2.head 0 = (x.length : ℤ) - 1 := by rw [hstep2]; rfl
              have hc2_h1 : c2.head 1 = (w' : ℤ) := by rw [hstep2]; rfl
              rw [h3step, hfc_next, ← hc2, pf_step_chkLeft M₀ hc2_st, hdi]
              by_cases hx0 : x.length = 0
              · have ht0 : c2.tape 0 (c2.head 0) = .blank := by rw [hc2_t0, hc2_h0, hx0]; simp
                rw [ht0]
                refine ⟨⟨.atLeft, rfl, fun _ => ⟨by rw [moveInput_left_val, hiR, hx0],
                  by simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc2_h0, hx0]⟩,
                  pfi_ne_al_oi, pfi_ne_al_ar⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩
              · have hpos : 1 ≤ x.length := Nat.pos_of_ne_zero hx0
                have h0k : (0 : ℤ) ≤ c2.head 0 := by rw [hc2_h0]; omega
                have hkL : c2.head 0 < (x.length : ℤ) := by rw [hc2_h0]; omega
                have ht0 : c2.tape 0 (c2.head 0) = .bit (x.getD (c2.head 0).toNat false) := by
                  simp only [hc2_t0, h0k, hkL, and_self, ↓reduceIte]
                rw [ht0]
                refine ⟨⟨.onInput, rfl, pfi_ne_oi_al,
                  fun _ => ⟨by rw [moveInput_left_val, hiR]; omega,
                    by rw [moveInput_left_val, hiR]; omega,
                    by rw [moveInput_left_val, hiR]
                       simp [PNP.PippengerFischerObliviousTMCore.Dir.toInt, hc2_h0]⟩,
                  pfi_ne_oi_ar⟩,
                  hc2_h1, hc2_t0, hc2_sent, hc2_t1⟩

private noncomputable def pfStepCount {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) :
    Nat → Nat
  | 0 => 2
  | t + 1 => pfStepCount M₀ x t + pfDelta M₀ x (M₀.fullRun x t)

private theorem pfStepCount_strict_mono {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ t : Nat, pfStepCount M₀ x t < pfStepCount M₀ x (t + 1) := by
  intro t
  have hpos := pfDelta_pos M₀ x (M₀.fullRun x t)
  change pfStepCount M₀ x t < pfStepCount M₀ x t + pfDelta M₀ x (M₀.fullRun x t)
  omega

private theorem pfStepCount_step_rel {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ t : Nat,
      PFTapeRel M₀ x ((spaceTMToMultiTape M₀).run x (pfStepCount M₀ x t)) (M₀.fullRun x t) ∧
      (∀ u : Nat, pfStepCount M₀ x t < u → u < pfStepCount M₀ x (t + 1) →
        (spaceTMToMultiTape M₀).accept ((spaceTMToMultiTape M₀).run x u).state = false) := by
  intro t
  induction t with
  | zero =>
      have h0 := spaceTMToMultiTape_init2 M₀ x
      have h1 := pf_one_step M₀ x 2 (M₀.fullRun x 0) h0
      refine ⟨h0, fun u hu1 hu2 => ?_⟩
      change u < 2 + pfDelta M₀ x (M₀.fullRun x 0) at hu2
      change 2 < u at hu1
      obtain ⟨d, rfl, hd1, hd2⟩ : ∃ d, u = 2 + d ∧ 0 < d ∧ d < pfDelta M₀ x (M₀.fullRun x 0) :=
        ⟨u - 2, by omega, by omega, by omega⟩
      exact h1.2 d hd1 hd2
  | succ t ih =>
      have ht1 := pf_one_step M₀ x (pfStepCount M₀ x t) (M₀.fullRun x t) ih.1
      have hrel1 : PFTapeRel M₀ x ((spaceTMToMultiTape M₀).run x (pfStepCount M₀ x (t + 1)))
          (M₀.fullRun x (t + 1)) := by
        change PFTapeRel M₀ x
          ((spaceTMToMultiTape M₀).run x (pfStepCount M₀ x t + pfDelta M₀ x (M₀.fullRun x t)))
          (M₀.fullStepPad x (M₀.fullRun x t))
        exact ht1.1
      have ht2 := pf_one_step M₀ x (pfStepCount M₀ x (t + 1)) (M₀.fullRun x (t + 1)) hrel1
      refine ⟨hrel1, fun u hu1 hu2 => ?_⟩
      change u < pfStepCount M₀ x (t + 1) + pfDelta M₀ x (M₀.fullRun x (t + 1)) at hu2
      obtain ⟨d, rfl, hd1, hd2⟩ : ∃ d, u = pfStepCount M₀ x (t + 1) + d ∧
          0 < d ∧ d < pfDelta M₀ x (M₀.fullRun x (t + 1)) :=
        ⟨u - pfStepCount M₀ x (t + 1), by omega, by omega, by omega⟩
      exact ht2.2 d hd1 hd2

private theorem pf_locate_step {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) (U : Nat)
    (hge : 2 ≤ U) :
    ∃ t : Nat, pfStepCount M₀ x t ≤ U ∧ U < pfStepCount M₀ x (t + 1) := by
  induction U with
  | zero => omega
  | succ U ih =>
      by_cases hU2 : U < 2
      · have hU1 : U = 1 := by omega
        subst hU1
        exact ⟨0, le_rfl, pfStepCount_strict_mono M₀ x 0⟩
      · obtain ⟨t, ht1, ht2⟩ := ih (by omega)
        by_cases hlt : U + 1 < pfStepCount M₀ x (t + 1)
        · exact ⟨t, by omega, hlt⟩
        · have heq : U + 1 = pfStepCount M₀ x (t + 1) := by omega
          rw [heq]
          exact ⟨t + 1, le_rfl, pfStepCount_strict_mono M₀ x (t + 1)⟩

/-- Exact acceptance equivalence between `M₀ : SpaceTM Q Γ` and its Pippenger–Fischer
`2`-tape embedding `spaceTMToMultiTape M₀`. -/
theorem spaceTMToMultiTape_accepts_iff {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) :
    M₀.Accepts x ↔ ∃ T : Nat, (spaceTMToMultiTape M₀).accepts x T = true := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨pfStepCount M₀ x t, ?_⟩
    obtain ⟨⟨pos, hst, _, _, _⟩, _, _, _, _⟩ := (pfStepCount_step_rel M₀ x t).1
    dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.accepts]
    rw [hst]
    simp [spaceTMToMultiTape, ht]
  · rintro ⟨T, hT⟩
    dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.accepts] at hT
    by_cases h2 : T < 2
    · rcases (by omega : T = 0 ∨ T = 1) with rfl | rfl
      · change (spaceTMToMultiTape M₀).accept .init0 = true at hT
        rw [pf_accept_init0] at hT; cases hT
      · have h1st : ((spaceTMToMultiTape M₀).run x 1).state = .init1 := by
          dsimp only [PNP.PippengerFischerObliviousTMCore.MultiTapeTM.run,
            PNP.PippengerFischerObliviousTMCore.MultiTapeTM.step,
            PNP.PippengerFischerObliviousTMCore.MultiTapeTM.initCfg,
            PNP.PippengerFischerObliviousTMCore.MultiTapeTM.scanned]
          rw [pf_start, pf_δ_init0]
        rw [h1st, pf_accept_init1] at hT
        cases hT
    · obtain ⟨t, ht1, ht2⟩ := pf_locate_step M₀ x T (by omega)
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
      · obtain ⟨⟨pos, hst, _, _, _⟩, _, _, _, _⟩ := (pfStepCount_step_rel M₀ x t).1
        rw [hst] at hT
        simp only [spaceTMToMultiTape, decide_eq_true_eq] at hT
        exact ⟨t, hT⟩
      · have hfalse := (pfStepCount_step_rel M₀ x t).2 T hgt ht2
        rw [hfalse] at hT
        cases hT

/-- **Bridge 3 (`sipser80_pippenger_fischer_synthesis`):**
Connects Pippenger–Fischer oblivious linear-size circuits with Sipser (1980) halting space:
1. Every `SpaceTM Q Γ` embeds faithfully into `MultiTapeTM 2` (`spaceTMToMultiTape`).
2. When any `k`-tape `MultiTapeTM` is oblivious (`IsOblivious n pos`), it compiles directly into a
   well-formed linear-size Boolean circuit (`obliviousTM_to_linear_size_circuit`).
3. Independently of obliviousness or explicit runtime bounds, every space-`S(n)` bounded `SpaceTM`
   is simulated to halting in `O(S(n) + log n)` bits (`sipserSimulator_raw_simulation`). -/
theorem sipser80_pippenger_fischer_synthesis :
    (∀ {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool),
      M₀.Accepts x ↔ ∃ T : Nat, (spaceTMToMultiTape M₀).accepts x T = true) ∧
    (∀ {k : Nat} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : PNP.PippengerFischerObliviousTMCore.MultiTapeTM k Q Γ) (n T : Nat)
      (pos : Nat → Fin k → ℤ),
      M.IsOblivious n pos →
      ∃ C : PNP.OracleCircuit.Circuit, C.WellFormed ∧ C.varCount = n ∧
        C.gates.length ≤
          PNP.PippengerFischerObliviousTMCore.tmCircuitConst k (Fintype.card Q)
            (Fintype.card Γ) * (T + 1) ∧
        ∀ (Or : List Bool → Bool) (x : List Bool),
          x.length = n → PNP.OracleCircuit.evaluate Or C x = M.accepts x T) ∧
    (∀ {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
      (M₀ : SpaceTM Q Γ) (S : Nat → Nat),
      (∀ x : List Bool, M₀.SpaceBounded (S x.length) x) →
      ∃ C : Nat,
        (∀ x : List Bool, (sipserSimulator M₀).Halts x) ∧
        (∀ x : List Bool, (sipserSimulator M₀).Accepts x ↔ M₀.Accepts x) ∧
        (sipserSimulator M₀).SpaceBounded (fun n => C * (S n + Nat.log 2 (n + 2) + 1))) :=
  ⟨fun M₀ x => spaceTMToMultiTape_accepts_iff M₀ x,
    fun M n T pos hobl => PNP.PippengerFischerObliviousTMCore.obliviousTM_to_linear_size_circuit
      M n T pos hobl,
    fun M₀ S hsb =>
      let ⟨C, hraw⟩ := sipserSimulator_raw_simulation M₀
      ⟨C, hraw S hsb⟩⟩

/-! ## Section 4: `SATTimeSpaceTradeoff` Bridge (`BinaryMachine` Configuration Trees) -/

/-- Exact identification of `ClockedSearch.Executes (BinaryMachine.step p)` with
`Sipser80ConfigTreeCore.ReachesIn (BinaryMachine.step p)`. -/
theorem binaryMachine_executes_iff_reachesIn (p : BinaryMachine.Program) :
    ∀ {t : Nat} {c₀ c₁ : BinaryMachine.Config},
      PNP.ClockedSearch.Executes (BinaryMachine.step p) c₀ t c₁ ↔
        ReachesIn (BinaryMachine.step p) t c₀ c₁ := by
  intro t c₀ c₁
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | next hs _ ih => exact .step hs ih
  · intro h
    induction h with
    | refl => exact .refl _
    | step hs _ ih => exact .next hs ih

/-- **Configuration Tree Acyclicity for Space-Bounded `BinaryMachine`:**
Every `stepNSpace p S t (BinaryMachine.initial x) = some c_halt` with halted `c_halt` lies inside an
acyclic backward reachability tree under `BinaryMachine.step p`, and its space-`S` configurations
carry injective prefix-free encodings of bit length `≤ |p| + 2 * S + 5`. -/
theorem stepNSpace_reaches_acyclic (p : BinaryMachine.Program) (x : List Bool) (S t : Nat)
    {c_halt : BinaryMachine.Config}
    (hns : PNP.SATTimeSpaceTradeoff.stepNSpace p S t (BinaryMachine.initial x) = some c_halt)
    (hhalt : BinaryMachine.step p c_halt = none) :
    Reaches (BinaryMachine.step p) (BinaryMachine.initial x) c_halt ∧
    (∀ c : BinaryMachine.Config, Reaches (BinaryMachine.step p) c c_halt →
      ¬ ∃ k : Nat, 1 ≤ k ∧ ReachesIn (BinaryMachine.step p) k c c) ∧
    (∀ c : BinaryMachine.Config, c.1 ≤ p.length →
      PNP.SATTimeSpaceTradeoff.SpaceBounded S c →
      (PNP.SATTimeSpaceTradeoff.encodeSpaceConfig p.length S c).length ≤
        p.length + 2 * S + 5) ∧
    Function.Injective (PNP.SATTimeSpaceTradeoff.encodeSpaceConfig p.length S) := by
  obtain ⟨hex, _, _⟩ := PNP.SATTimeSpaceTradeoff.stepNSpace_implies_executes p S t hns
  have hr : Reaches (BinaryMachine.step p) (BinaryMachine.initial x) c_halt :=
    ⟨t, (binaryMachine_executes_iff_reachesIn p).mp hex⟩
  refine ⟨hr, fun _ hrc => reaches_acyclic hhalt hrc,
    fun _ hq hs => PNP.SATTimeSpaceTradeoff.encodeSpaceConfig_length_le hq hs,
    PNP.SATTimeSpaceTradeoff.encodeSpaceConfig_injective p.length S⟩

/-- **Bridge 4 (`sipser80_time_space_tradeoff_synthesis`):**
Unifies Sipser (1980) constructibility-free halting DFS with Fortnow–Lipton `Σ₂` midpoint
waypoint compression (`space_compressed_sigma2_tableau_size`), the `indirect_diag_ceiling_barrier`
(`c ≥ 2` fails `D²c(c+ε) < 2`), and the consistent model `barrierModel`. -/
theorem sipser80_time_space_tradeoff_synthesis :
    (∀ (_p : BinaryMachine.Program) (_x : List Bool) (S T : Nat),
      1 ≤ S → S ≤ T → ∀ _c_halt : BinaryMachine.Config,
      let b := Nat.sqrt (T / S)
      let L := (T + b - 1) / b
      1 ≤ b ∧ T ≤ b * L ∧ b * S ≤ Nat.sqrt (T * S) ∧ L ≤ 5 * Nat.sqrt (T * S) + 1) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ S : Nat → Nat, (∀ n, Nat.log 2 (n + 2) ≤ S n) →
      ∀ L : List Bool → Prop, InWeakSpaceTM S L →
      ∃ C : Nat, InHaltingDSPACE (fun n => C * (S n + 1)) L ∧
        InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => ¬ L x)) :=
  ⟨fun p x S T hS hST c_halt =>
      let h := PNP.SATTimeSpaceTradeoff.space_compressed_sigma2_tableau_size p x S T hS hST c_halt
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    fun S hlog L hL =>
      let ⟨C, hsim⟩ := sipser80_halting_space_simulation S hlog L hL
      ⟨C, hsim, halting_dspace_closed_under_complement_exact _ L hsim⟩⟩

/-! ## Section 5: `GrandBarrierSynthesis` Bridge (Panorama and Determinism Sharpness) -/

/-- **Bridge 5 (`sipser80_grand_barrier_synthesis`):**
Connects the unconditional complexity panorama (`unconditional_proved_separations_and_conservativity_panorama`)
and four-barrier synthesis (`four_barrier_and_escape_route_synthesis`) with Sipser (1980)'s
unconditional deterministic halting/complementation theorems, non-constructible diagonal separation,
concrete `loopingCounterTM` witness, and `nondetCycleGraph` determinism sharpness. -/
theorem sipser80_grand_barrier_synthesis [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ S : Nat → Nat, (∀ n, Nat.log 2 (n + 2) ≤ S n) →
      ∀ L : List Bool → Prop, InWeakSpaceTM S L →
      ∃ C : Nat,
        InHaltingDSPACE (fun n => C * (S n + 1)) L ∧
        InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => ¬ L x)) ∧
    ((∀ x : List Bool, loopingCounterTM.SpaceBounded 0 x) ∧
      (∀ x : List Bool, x.length % 2 = 1 → ¬ loopingCounterTM.Halts x) ∧
      (∀ x : List Bool, (sipserSimulator loopingCounterTM).Halts x) ∧
      (∀ x : List Bool, (sipserSimulator loopingCounterTM).Accepts x ↔ x.length % 2 = 0)) ∧
    (∀ u : Fin 3, RelReaches nondetStep u 2) ∧
    (nondetStep 0 1 ∧ nondetStep 1 0) ∧
    (∀ φ : Nat → (Nat → Option Nat),
      (∀ n, Nat.log 2 (n + 2) ≤ diagSpaceBound φ n) ∧
      (∀ e y : Nat, φ e e = some y → diagSpaceBound φ e - Nat.log 2 (e + 2) ≠ y)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hwit := sipserSimulator_loopingCounterTM_witness
  have hsharp := sipser80_determinism_sharpness
  refine ⟨?_, ⟨hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.1⟩, hsharp.1, hsharp.2.1, ?_,
    hpan.1.1.1, hfour.2.2.1.2.2⟩
  · intro S hlog L hL
    obtain ⟨C, hsim⟩ := sipser80_halting_space_simulation S hlog L hL
    exact ⟨C, hsim, halting_dspace_closed_under_complement_exact _ L hsim⟩
  · intro φ
    have hnc := sipser80_no_clock_overhead φ
    exact ⟨hnc.1, hnc.2.1⟩

end PNP.HaltingSpaceSipser80Atlas
