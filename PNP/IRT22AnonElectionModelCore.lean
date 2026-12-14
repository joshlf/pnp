/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Moore56SequentialMachineCore
import PNP.GM07SuccinctCellProbeCore

/-!
# Fully Anonymous Shared-Memory Election Model Core (Imbs, Raynal, and Taubenfeld 2022)

Foundational model and number-theoretic space predicate for election in fully anonymous
asynchronous shared-memory systems, following:
- Damien Imbs, Michel Raynal, and Gadi Taubenfeld, *Election in Fully Anonymous Shared Memory
  Systems: Tight Space Bounds and Algorithms*, 29th International Colloquium on Structural
  Information and Communication Complexity (*SIROCCO 2022*), LNCS Vol. 13298,
  `https://doi.org/10.1007/978-3-031-09993-9_10` (full version:
  `https://doi.org/10.48550/arXiv.2203.02988`).

## Main Components

1. **Number-Theoretic Space Predicate `M(n, d)` (`inMSet`):**
   - `inMSet n d m` states `∀ ℓ, 1 < ℓ → ℓ ≤ n → Nat.gcd ℓ m ≤ d`, with a computable Boolean
     decision procedure (`inMSetBool`) and `Decidable` instance, exact equivalence with the
     `1 ≤ ℓ ≤ n` form when `1 ≤ d`, reduction to pairwise coprimality `M(n)` at `d = 1`, and
     the non-divisibility criterion `not_dvd_of_inMSet` used in Algorithm 1.
2. **Atomic Register Primitives (`RWOp`, `RMWOp`, `applyRW`, `applyRMW`):**
   - Atomic read-write (`read`, `write`) and read-modify-write (`read`, `write`, `compare&swap`)
     operations over `m` registers initialized to a uniform default value, together with
     injective value-relabeling equivariance (`applyRMW_map_of_injective`).
3. **Symmetric and Fully Anonymous Process Models (`SymRMWAlgo`, `AnonRMWAlgo`, `AnonRWAlgo`):**
   - Memory anonymity assigns each process `p : Fin n` an adversarial register permutation
     `perms p : Equiv.Perm (Fin m)` over the `m` shared registers (explicitly permuting `Fin m`,
     correcting the typographical `{1, ..., n}` range in Section 1.2 of the paper).
   - Symmetric algorithms (`SymRMWAlgo`) allow equality comparisons on process identities via
     equivariance under the full symmetric group `Equiv.Perm (Fin n)` with an identity-invariant
     initial register value. Fully anonymous RMW and RW algorithms embed directly into
     `SymRMWAlgo`.
4. **Asynchronous Execution Semantics, Fairness, and Election Specifications:**
   - Deterministic step transitions, finite schedule execution, fair schedules on participating
     subsets `P : Finset (Fin n)`, and exact formalizations of non-mandatory `d`-election,
     mandatory exact `d`-election, mandatory `d`-election, and non-anonymous-memory RW election.
5. **Sequential Machine and Cell-Probe Bridges:**
   - Exact realization of any shared-memory system as a `MooreMach` from
     `PNP.Moore56SequentialMachineCore`, and realization of anonymous `m`-register scans via
     `CellProbeTree.relabel` from `PNP.GM07SuccinctCellProbeCore`.
-/

set_option autoImplicit false

namespace PNP.IRT22AnonElectionModelCore

open PNP.Moore56SequentialMachineCore
open PNP.GM07SuccinctCellProbeCore

/-! ## Section 1: The Number-Theoretic Space Set `M(n, d)` -/

/-- The space-feasibility set `M(n, d)` of register counts `m` satisfying `gcd(ℓ, m) ≤ d` for
every integer `1 < ℓ ≤ n`. -/
def inMSet (n d m : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 < ℓ → ℓ ≤ n → Nat.gcd ℓ m ≤ d

/-- Computable Boolean checker for `m ∈ M(n, d)`. -/
def inMSetBool (n d m : ℕ) : Bool :=
  (List.range' 2 (n - 1)).all (fun ℓ => decide (Nat.gcd ℓ m ≤ d))

/-- Equivalence between the propositional predicate `inMSet` and `inMSetBool`. -/
theorem inMSet_iff_inMSetBool (n d m : ℕ) : inMSet n d m ↔ inMSetBool n d m = true := by
  simp only [inMSet, inMSetBool, List.all_eq_true, List.mem_range', decide_eq_true_eq]
  constructor
  · intro h ℓ ⟨i, hi, hEq⟩
    subst hEq
    simpa [one_mul] using h (2 + i) (by omega) (by omega)
  · intro h ℓ hgt hle
    exact h ℓ ⟨ℓ - 2, by omega, by omega⟩

/-- Computable decidability of `inMSet n d m`. -/
instance instDecidableInMSet (n d m : ℕ) : Decidable (inMSet n d m) :=
  decidable_of_iff (inMSetBool n d m = true) (inMSet_iff_inMSetBool n d m).symm

/-- When `1 ≤ d`, quantifying over `1 < ℓ ≤ n` is equivalent to quantifying over `1 ≤ ℓ ≤ n`,
since `gcd(1, m) = 1 ≤ d`. -/
theorem inMSet_iff_one_le {n d m : ℕ} (hd : 1 ≤ d) :
    inMSet n d m ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → Nat.gcd ℓ m ≤ d := by
  constructor
  · intro h ℓ hge hle
    by_cases h1 : ℓ = 1
    · subst h1
      simpa using hd
    · exact h ℓ (by omega) hle
  · intro h ℓ hgt hle
    exact h ℓ (by omega) hle

/-- At `d = 1`, `M(n, 1)` coincides with the mutual-exclusion set `M(n)` of integers coprime to
every `ℓ ∈ {2, ..., n}`. -/
theorem inMSet_one_iff_coprime (n m : ℕ) :
    inMSet n 1 m ↔ ∀ ℓ : ℕ, 1 < ℓ → ℓ ≤ n → Nat.Coprime ℓ m := by
  constructor
  · intro h ℓ hgt hle
    have hle1 : Nat.gcd ℓ m ≤ 1 := h ℓ hgt hle
    have hpos : 0 < Nat.gcd ℓ m := Nat.gcd_pos_of_pos_left m (by omega)
    exact Nat.le_antisymm hle1 hpos
  · intro h ℓ hgt hle
    rw [(h ℓ hgt hle).gcd_eq_one]

/-- A single register (`m = 1`) belongs to `M(n, d)` whenever `1 ≤ d`. -/
theorem inMSet_one_mem {n d : ℕ} (hd : 1 ≤ d) : inMSet n d 1 := by
  intro ℓ _ _
  simpa using hd

/-- Monotonicity of `M(n, d)` in the leader upper bound `d`. -/
theorem inMSet_mono_d {n d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) (h : inMSet n d₁ m) : inMSet n d₂ m :=
  fun ℓ hgt hle => le_trans (h ℓ hgt hle) hd

/-- Antitonicity of `M(n, d)` in the process count `n`. -/
theorem inMSet_anti_n {n₁ n₂ d m : ℕ} (hn : n₁ ≤ n₂) (h : inMSet n₂ d m) : inMSet n₁ d m :=
  fun ℓ hgt hle => h ℓ hgt (le_trans hle hn)

/-- If `n ≥ 2` and `m ∈ M(n, d)`, then `gcd(m, n) ≤ d`. -/
theorem inMSet_gcd_le {n d m : ℕ} (hn : 2 ≤ n) (h : inMSet n d m) : Nat.gcd m n ≤ d := by
  rw [Nat.gcd_comm]
  exact h n (by omega) (le_refl n)

/-- Key non-divisibility lemma for Algorithm 1: if `m ∈ M(n, d)` with `1 ≤ d`, then no integer
`ℓ` satisfying `d < ℓ ≤ n` divides `m`. -/
theorem not_dvd_of_inMSet {n d m ℓ : ℕ} (hM : inMSet n d m) (hd : 1 ≤ d)
    (hgt : d < ℓ) (hle : ℓ ≤ n) : ¬ (ℓ ∣ m) := by
  intro hdvd
  have hgcd : Nat.gcd ℓ m = ℓ := Nat.gcd_eq_left hdvd
  have hle_d : Nat.gcd ℓ m ≤ d := hM ℓ (by omega) hle
  omega

/-- Witness extraction for failure of `m ∈ M(n, d)`: if `m ∉ M(n, d)`, there exists `1 < ℓ ≤ n`
with `d < gcd(m, ℓ)`. -/
theorem exists_gt_gcd_of_not_inMSet {n d m : ℕ} (h : ¬ inMSet n d m) :
    ∃ ℓ : ℕ, 1 < ℓ ∧ ℓ ≤ n ∧ d < Nat.gcd m ℓ := by
  unfold inMSet at h
  push Not at h
  obtain ⟨ℓ, hgt, hle, hlt⟩ := h
  exact ⟨ℓ, hgt, hle, by rwa [Nat.gcd_comm]⟩

/-! ## Section 2: Atomic Shared-Memory Operations -/

/-- Output decision returned by a process upon terminating an election algorithm. -/
inductive ElectionDecision
  | leader
  | notLeader
  deriving DecidableEq, Repr

/-- Atomic read-write register operations over value type `V`. -/
inductive RWOp (V : Type)
  | read
  | write (v : V)
  deriving DecidableEq

/-- Atomic read-modify-write register operations (`read`, `write`, and `compare&swap`) over
value type `V`. -/
inductive RMWOp (V : Type)
  | read
  | write (v : V)
  | cas (expected desired : V)
  deriving DecidableEq

/-- Embedding of a read-write operation as a read-modify-write operation. -/
def RWOp.toRMWOp {V : Type} : RWOp V → RMWOp V
  | .read => .read
  | .write v => .write v

/-- Return outcome of an atomic read-write operation. -/
inductive RWOutcome (V : Type)
  | readVal (v : V)
  | writeAck
  deriving DecidableEq

/-- Return outcome of an atomic read-modify-write operation. -/
inductive RMWOutcome (V : Type)
  | readVal (v : V)
  | writeAck
  | casRes (ok : Bool)
  deriving DecidableEq

/-- Embedding of an `RWOutcome` into an `RMWOutcome`. -/
def RWOutcome.toRMWOutcome {V : Type} : RWOutcome V → RMWOutcome V
  | .readVal v => .readVal v
  | .writeAck => .writeAck

/-- Relabel the values carried by an `RMWOp` along a function `f : V → V`. -/
def mapRMWOp {V : Type} (f : V → V) : RMWOp V → RMWOp V
  | .read => .read
  | .write v => .write (f v)
  | .cas old new => .cas (f old) (f new)

/-- Relabel the values carried by an `RMWOutcome` along a function `f : V → V`. -/
def mapRMWOutcome {V : Type} (f : V → V) : RMWOutcome V → RMWOutcome V
  | .readVal v => .readVal (f v)
  | .writeAck => .writeAck
  | .casRes ok => .casRes ok

/-- Functorial identity law for `mapRMWOp`. -/
theorem mapRMWOp_id {V : Type} (op : RMWOp V) : mapRMWOp id op = op := by
  cases op <;> rfl

/-- Functorial composition law for `mapRMWOp`. -/
theorem mapRMWOp_comp {V : Type} (f g : V → V) (op : RMWOp V) :
    mapRMWOp (fun v => f (g v)) op = mapRMWOp f (mapRMWOp g op) := by
  cases op <;> rfl

/-- Functorial identity law for `mapRMWOutcome`. -/
theorem mapRMWOutcome_id {V : Type} (out : RMWOutcome V) : mapRMWOutcome id out = out := by
  cases out <;> rfl

/-- Functorial composition law for `mapRMWOutcome`. -/
theorem mapRMWOutcome_comp {V : Type} (f g : V → V) (out : RMWOutcome V) :
    mapRMWOutcome (fun v => f (g v)) out = mapRMWOutcome f (mapRMWOutcome g out) := by
  cases out <;> rfl

/-- Sequential atomic semantics of an `RWOp` on a register currently holding `cur`. -/
def applyRW {V : Type} (cur : V) : RWOp V → V × RWOutcome V
  | .read => (cur, .readVal cur)
  | .write w => (w, .writeAck)

/-- Sequential atomic semantics of an `RMWOp` on a register currently holding `cur`. -/
def applyRMW {V : Type} [DecidableEq V] (cur : V) : RMWOp V → V × RMWOutcome V
  | .read => (cur, .readVal cur)
  | .write w => (w, .writeAck)
  | .cas old new =>
      if cur = old then (new, .casRes true) else (cur, .casRes false)

/-- `applyRMW` on an embedded `RWOp` matches `applyRW`. -/
theorem applyRMW_toRMWOp {V : Type} [DecidableEq V] (cur : V) (op : RWOp V) :
    applyRMW cur op.toRMWOp =
      ((applyRW cur op).1, (applyRW cur op).2.toRMWOutcome) := by
  cases op <;> rfl

/-- Injective value relabeling commutes with atomic RMW semantics (preserving equality tests
inside `compare&swap`). -/
theorem applyRMW_map_of_injective {V : Type} [DecidableEq V] {f : V → V}
    (hf : Function.Injective f) (cur : V) (op : RMWOp V) :
    applyRMW (f cur) (mapRMWOp f op) =
      (f (applyRMW cur op).1, mapRMWOutcome f (applyRMW cur op).2) := by
  cases op with
  | read => rfl
  | write w => rfl
  | cas old new =>
      simp only [applyRMW, mapRMWOp]
      by_cases h : cur = old
      · subst h
        simp [mapRMWOutcome]
      · have hne : f cur ≠ f old := fun heq => h (hf heq)
        simp [h, hne, mapRMWOutcome]

/-! ## Section 3: Fully Anonymous and Symmetric Shared-Memory Algorithms -/

/-- Adversarial register-address assignment for `n` processes accessing `m` anonymous shared
registers: each process `p : Fin n` receives a bijection `Equiv.Perm (Fin m)`. -/
abbrev MemPerms (n m : ℕ) := Fin n → Equiv.Perm (Fin m)

/-- The canonical non-anonymous register assignment where every process agrees on register
names (`f_p = id` on `Fin m`). -/
def idMemPerms (n m : ℕ) : MemPerms n m :=
  fun _ => Equiv.refl (Fin m)

/-- One atomic action taken by a process in an RMW shared-memory algorithm: terminate with a
decision, perform a local transition, or invoke an atomic RMW operation on local register
`reg : Fin m`. -/
inductive RMWAction (m : ℕ) (S V : Type)
  | done (res : ElectionDecision)
  | localStep (next : S)
  | memOp (reg : Fin m) (op : RMWOp V) (cont : RMWOutcome V → S)

/-- One atomic action taken by a process in an RW shared-memory algorithm. -/
inductive RWAction (m : ℕ) (S V : Type)
  | done (res : ElectionDecision)
  | localStep (next : S)
  | memOp (reg : Fin m) (op : RWOp V) (cont : RWOutcome V → S)

/-- Decision extracted from an `RMWAction` (`some res` iff the action is `.done res`). -/
def RMWAction.decision? {m : ℕ} {S V : Type} : RMWAction m S V → Option ElectionDecision
  | .done res => some res
  | .localStep _ => none
  | .memOp _ _ _ => none

/-- Decision extracted from an `RWAction` (`some res` iff the action is `.done res`). -/
def RWAction.decision? {m : ℕ} {S V : Type} : RWAction m S V → Option ElectionDecision
  | .done res => some res
  | .localStep _ => none
  | .memOp _ _ _ => none

/-- Embed an `RWAction` into an `RMWAction`. -/
def RWAction.toRMWAction {m : ℕ} {S V : Type} : RWAction m S V → RMWAction m S V
  | .done res => .done res
  | .localStep next => .localStep next
  | .memOp reg op cont =>
      .memOp reg op.toRMWOp (fun out =>
        match out with
        | .readVal v => cont (.readVal v)
        | .writeAck => cont .writeAck
        | .casRes _ => cont .writeAck)

/-- Relabel an `RMWAction` by a state map `fS` and mutually inverse value maps `fV`, `fVinv`,
keeping the local register index unchanged (identities cannot index register arrays). -/
def mapRMWAction {m : ℕ} {S V : Type} (fS : S → S) (fV fVinv : V → V) :
    RMWAction m S V → RMWAction m S V
  | .done res => .done res
  | .localStep next => .localStep (fS next)
  | .memOp reg op cont =>
      .memOp reg (mapRMWOp fV op) (fun out => fS (cont (mapRMWOutcome fVinv out)))

/-- A fully anonymous RMW shared-memory algorithm over `m` registers: every process runs the
same deterministic program from the same initial state `initState`, and every register begins
at `initVal`. -/
structure AnonRMWAlgo (m : ℕ) (S V : Type) where
  -- Uniform initial local state for every process.
  initState : S
  -- Uniform default initial value of all `m` shared registers.
  initVal : V
  -- Deterministic per-step action determined solely by local state.
  step : S → RMWAction m S V

/-- A fully anonymous RW shared-memory algorithm over `m` registers. -/
structure AnonRWAlgo (m : ℕ) (S V : Type) where
  -- Uniform initial local state for every process.
  initState : S
  -- Uniform default initial value of all `m` shared registers.
  initVal : V
  -- Deterministic per-step RW action determined solely by local state.
  step : S → RWAction m S V

/-- A symmetric RMW shared-memory algorithm for `n` processes and `m` anonymous registers:
processes have distinct identities in `Fin n` that may only be compared for equality, modeled
by equivariance of transitions, initial states, and the identity-free default register value
`initVal` under the full permutation group `Equiv.Perm (Fin n)`. -/
structure SymRMWAlgo (n m : ℕ) (S V : Type) where
  -- Initial local state of process `p : Fin n` (encoding only `p`'s identity).
  initState : Fin n → S
  -- Uniform default initial value of all `m` registers (not a process identity).
  initVal : V
  -- Deterministic per-step RMW action of a process in local state `s`.
  step : S → RMWAction m S V
  -- Identity-relabeling group action on local states.
  relabelS : Equiv.Perm (Fin n) → S → S
  -- Identity-relabeling group action on register values.
  relabelV : Equiv.Perm (Fin n) → V → V
  -- Identity permutation acts trivially on local states.
  relabelS_one : ∀ s, relabelS 1 s = s
  -- Composition law for local-state relabeling.
  relabelS_mul : ∀ π₁ π₂ s, relabelS (π₁ * π₂) s = relabelS π₁ (relabelS π₂ s)
  -- Identity permutation acts trivially on register values.
  relabelV_one : ∀ v, relabelV 1 v = v
  -- Composition law for register-value relabeling.
  relabelV_mul : ∀ π₁ π₂ v, relabelV (π₁ * π₂) v = relabelV π₁ (relabelV π₂ v)
  -- Initial state is equivariant with respect to identity relabeling.
  initState_equiv : ∀ π p, relabelS π (initState p) = initState (π p)
  -- Default register value is invariant under every identity permutation.
  initVal_inv : ∀ π, relabelV π initVal = initVal
  -- Equality-only symmetry: stepping commutes with identity relabeling without altering
  -- local register indices or decisions.
  step_equiv : ∀ π s,
    step (relabelS π s) = mapRMWAction (relabelS π) (relabelV π) (relabelV π⁻¹) (step s)

/-- Value relabeling in a `SymRMWAlgo` is left-inverted by `π⁻¹`. -/
theorem SymRMWAlgo.relabelV_inv_left {n m : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (π : Equiv.Perm (Fin n)) (v : V) : A.relabelV π⁻¹ (A.relabelV π v) = v := by
  rw [← A.relabelV_mul, inv_mul_cancel, A.relabelV_one]

/-- Value relabeling in a `SymRMWAlgo` is injective. -/
theorem SymRMWAlgo.relabelV_injective {n m : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (π : Equiv.Perm (Fin n)) : Function.Injective (A.relabelV π) := by
  intro v₁ v₂ h
  have h' := congrArg (A.relabelV π⁻¹) h
  simpa [A.relabelV_inv_left] using h'

/-- Decision predicate of a `SymRMWAlgo`. -/
def SymRMWAlgo.decision {n m : ℕ} {S V : Type} (A : SymRMWAlgo n m S V) (s : S) :
    Option ElectionDecision :=
  (A.step s).decision?

/-- Decision predicate of an `AnonRMWAlgo`. -/
def AnonRMWAlgo.decision {m : ℕ} {S V : Type} (A : AnonRMWAlgo m S V) (s : S) :
    Option ElectionDecision :=
  (A.step s).decision?

/-- Decision predicate of an `AnonRWAlgo`. -/
def AnonRWAlgo.decision {m : ℕ} {S V : Type} (A : AnonRWAlgo m S V) (s : S) :
    Option ElectionDecision :=
  (A.step s).decision?

/-- Decisions of a `SymRMWAlgo` are invariant under identity relabeling. -/
theorem SymRMWAlgo.decision_relabel {n m : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (π : Equiv.Perm (Fin n)) (s : S) : A.decision (A.relabelS π s) = A.decision s := by
  unfold SymRMWAlgo.decision
  rw [A.step_equiv π s]
  cases A.step s <;> rfl

/-- Embed any fully anonymous RMW algorithm as a symmetric RMW algorithm with trivial
identity actions. -/
def AnonRMWAlgo.toSymRMWAlgo (n : ℕ) {m : ℕ} {S V : Type} (A : AnonRMWAlgo m S V) :
    SymRMWAlgo n m S V where
  initState := fun _ => A.initState
  initVal := A.initVal
  step := A.step
  relabelS := fun _ s => s
  relabelV := fun _ v => v
  relabelS_one := fun _ => rfl
  relabelS_mul := fun _ _ _ => rfl
  relabelV_one := fun _ => rfl
  relabelV_mul := fun _ _ _ => rfl
  initState_equiv := fun _ _ => rfl
  initVal_inv := fun _ => rfl
  step_equiv := fun _ s => by
    cases h : A.step s with
    | done res => rfl
    | localStep next => rfl
    | memOp reg op cont =>
        simp only [mapRMWAction]
        congr 1
        · exact (mapRMWOp_id op).symm
        · funext out
          exact congrArg cont (mapRMWOutcome_id out).symm

/-- Embed any fully anonymous RW algorithm as a fully anonymous RMW algorithm. -/
def AnonRWAlgo.toAnonRMWAlgo {m : ℕ} {S V : Type} (A : AnonRWAlgo m S V) :
    AnonRMWAlgo m S V where
  initState := A.initState
  initVal := A.initVal
  step := fun s => (A.step s).toRMWAction

/-- Embed any fully anonymous RW algorithm as a symmetric RMW algorithm. -/
def AnonRWAlgo.toSymRMWAlgo (n : ℕ) {m : ℕ} {S V : Type} (A : AnonRWAlgo m S V) :
    SymRMWAlgo n m S V :=
  A.toAnonRMWAlgo.toSymRMWAlgo n

/-- Embedding an `AnonRWAlgo` preserves decisions. -/
theorem AnonRWAlgo.decision_toAnonRMWAlgo {m : ℕ} {S V : Type} (A : AnonRWAlgo m S V) (s : S) :
    A.toAnonRMWAlgo.decision s = A.decision s := by
  unfold AnonRMWAlgo.decision AnonRWAlgo.decision AnonRWAlgo.toAnonRMWAlgo
  dsimp only
  cases A.step s <;> rfl

/-- Embedding an `AnonRMWAlgo` into `SymRMWAlgo` preserves decisions. -/
theorem AnonRMWAlgo.decision_toSymRMWAlgo (n : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRMWAlgo m S V) (s : S) :
    (A.toSymRMWAlgo n).decision s = A.decision s :=
  rfl

/-! ## Section 4: Global Configurations, Schedules, Fairness, and Election Specifications -/

/-- Global configuration of an `n`-process, `m`-register shared-memory system. -/
structure SysCfg (n m : ℕ) (S V : Type) where
  -- Current values stored in the `m` physical shared registers.
  mem : Fin m → V
  -- Current local states of the `n` processes.
  proc : Fin n → S

/-- Initial global configuration of a symmetric RMW algorithm. -/
def initSymCfg {n m : ℕ} {S V : Type} (A : SymRMWAlgo n m S V) : SysCfg n m S V :=
  ⟨fun _ => A.initVal, A.initState⟩

/-- Initial global configuration of a fully anonymous RMW algorithm. -/
def initAnonCfg (n : ℕ) {m : ℕ} {S V : Type} (A : AnonRMWAlgo m S V) : SysCfg n m S V :=
  ⟨fun _ => A.initVal, fun _ => A.initState⟩

/-- Initial global configuration of a fully anonymous RW algorithm. -/
def initRWCfg (n : ℕ) {m : ℕ} {S V : Type} (A : AnonRWAlgo m S V) : SysCfg n m S V :=
  ⟨fun _ => A.initVal, fun _ => A.initState⟩

/-- Execute one atomic step of process `p` in a symmetric RMW algorithm under register
permutations `perms`. Halted processes perform a no-op. -/
def stepSymCfg {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (p : Fin n) : SysCfg n m S V :=
  match A.step (cfg.proc p) with
  | .done _ => cfg
  | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
  | .memOp reg op cont =>
      let phys := perms p reg
      let res := applyRMW (cfg.mem phys) op
      ⟨Function.update cfg.mem phys res.1, Function.update cfg.proc p (cont res.2)⟩

/-- Execute one atomic step of process `p` in a fully anonymous RMW algorithm. -/
def stepAnonCfg {n m : ℕ} {S V : Type} [DecidableEq V] (A : AnonRMWAlgo m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (p : Fin n) : SysCfg n m S V :=
  stepSymCfg (A.toSymRMWAlgo n) perms cfg p

/-- Execute one atomic step of process `p` in a fully anonymous RW algorithm. -/
def stepRWCfg {n m : ℕ} {S V : Type} (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (p : Fin n) : SysCfg n m S V :=
  match A.step (cfg.proc p) with
  | .done _ => cfg
  | .localStep next => ⟨cfg.mem, Function.update cfg.proc p next⟩
  | .memOp reg op cont =>
      let phys := perms p reg
      let res := applyRW (cfg.mem phys) op
      ⟨Function.update cfg.mem phys res.1, Function.update cfg.proc p (cont res.2)⟩

/-- Stepping an `AnonRWAlgo` coincides with stepping its `AnonRMWAlgo` embedding. -/
theorem stepRWCfg_eq_stepAnonCfg {n m : ℕ} {S V : Type} [DecidableEq V] (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (p : Fin n) :
    stepRWCfg A perms cfg p = stepAnonCfg A.toAnonRMWAlgo perms cfg p := by
  unfold stepRWCfg stepAnonCfg stepSymCfg AnonRWAlgo.toAnonRMWAlgo AnonRMWAlgo.toSymRMWAlgo
  dsimp only
  cases A.step (cfg.proc p) with
  | done res => rfl
  | localStep next => rfl
  | memOp reg op cont =>
      cases op with
      | read => rfl
      | write w => rfl

/-- Execute a finite sequence of scheduled process steps in a symmetric RMW algorithm. -/
def runSymList {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) : SysCfg n m S V → List (Fin n) → SysCfg n m S V
  | cfg, [] => cfg
  | cfg, p :: ps => runSymList A perms (stepSymCfg A perms cfg p) ps

/-- Execute a finite sequence of scheduled process steps in a fully anonymous RMW algorithm. -/
def runAnonList {n m : ℕ} {S V : Type} [DecidableEq V] (A : AnonRMWAlgo m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (w : List (Fin n)) : SysCfg n m S V :=
  runSymList (A.toSymRMWAlgo n) perms cfg w

/-- Configuration reached after `t` steps of an infinite schedule `sched` in a symmetric RMW
algorithm. -/
def execSym {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) (sched : ℕ → Fin n) : ℕ → SysCfg n m S V
  | 0 => initSymCfg A
  | t + 1 => stepSymCfg A perms (execSym A perms sched t) (sched t)

/-- Configuration reached after `t` steps of an infinite schedule `sched` in a fully anonymous
RMW algorithm. -/
def execAnon {n m : ℕ} {S V : Type} [DecidableEq V] (A : AnonRMWAlgo m S V)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) : SysCfg n m S V :=
  execSym (A.toSymRMWAlgo n) perms sched t

/-- Configuration reached after `t` steps of an infinite schedule `sched` in a fully anonymous
RW algorithm. -/
def execRW {n m : ℕ} {S V : Type} (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (sched : ℕ → Fin n) : ℕ → SysCfg n m S V
  | 0 => initRWCfg n A
  | t + 1 => stepRWCfg A perms (execRW A perms sched t) (sched t)

/-- Execution of an `AnonRWAlgo` agrees at every step with its `AnonRMWAlgo` embedding. -/
theorem execRW_eq_execAnon {n m : ℕ} {S V : Type} [DecidableEq V] (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) :
    execRW A perms sched t = execAnon A.toAnonRMWAlgo perms sched t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [execRW, execAnon, execSym]
      rw [ih]
      exact stepRWCfg_eq_stepAnonCfg A perms _ (sched t)

/-- Stepping another process does not change process `q`'s state. -/
theorem stepSymCfg_proc_ne {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) {p q : Fin n} (hne : q ≠ p) :
    (stepSymCfg A perms cfg p).proc q = cfg.proc q := by
  unfold stepSymCfg
  cases A.step (cfg.proc p) with
  | done _ => rfl
  | localStep _ => simp [Function.update, hne]
  | memOp _ _ _ => simp [Function.update, hne]

/-- Once a process has decided (`A.decision (cfg.proc q) = some res`), its local state never
changes on any subsequent step. -/
theorem stepSymCfg_proc_of_done {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) (cfg : SysCfg n m S V) (p q : Fin n) {res : ElectionDecision}
    (hdone : A.decision (cfg.proc q) = some res) :
    (stepSymCfg A perms cfg p).proc q = cfg.proc q := by
  by_cases hqp : q = p
  · subst hqp
    unfold stepSymCfg
    unfold SymRMWAlgo.decision at hdone
    cases hst : A.step (cfg.proc q) with
    | done _ => rfl
    | localStep _ => simp [hst, RMWAction.decision?] at hdone
    | memOp _ _ _ => simp [hst, RMWAction.decision?] at hdone
  · exact stepSymCfg_proc_ne A perms cfg hqp

/-- A schedule `sched : ℕ → Fin n` is fair for participating set `P` if only processes in `P`
take steps and every process in `P` is scheduled infinitely often. -/
def IsFairSchedule {n : ℕ} (P : Finset (Fin n)) (sched : ℕ → Fin n) : Prop :=
  (∀ t, sched t ∈ P) ∧ (∀ p ∈ P, ∀ t₀, ∃ t ≥ t₀, sched t = p)

/-- All participating processes in `P` have terminated (decided `leader` or `notLeader`). -/
def TerminatedOn {n m : ℕ} {S V : Type} (P : Finset (Fin n))
    (dec : S → Option ElectionDecision) (cfg : SysCfg n m S V) : Prop :=
  ∀ p ∈ P, (dec (cfg.proc p)).isSome

/-- The finite set of participating processes in `P` that have elected themselves `leader`. -/
def electedSet {n m : ℕ} {S V : Type} (P : Finset (Fin n))
    (dec : S → Option ElectionDecision) (cfg : SysCfg n m S V) : Finset (Fin n) :=
  P.filter (fun p => dec (cfg.proc p) = some .leader)

/-- The number of participating processes in `P` that have elected themselves `leader`. -/
def electedCount {n m : ℕ} {S V : Type} (P : Finset (Fin n))
    (dec : S → Option ElectionDecision) (cfg : SysCfg n m S V) : ℕ :=
  (electedSet P dec cfg).card

/-- A symmetric RMW algorithm solves non-mandatory `d`-election if for every nonempty
participating subset `P`, every memory permutation assignment `perms`, and every fair schedule
on `P`, all processes in `P` eventually decide with between `1` and `d` leaders. -/
def SymSolvesNonMandatoryDElection {n m : ℕ} {S V : Type} [DecidableEq V] (d : ℕ)
    (A : SymRMWAlgo n m S V) : Prop :=
  ∀ (P : Finset (Fin n)), P.Nonempty → ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule P sched →
      ∃ t : ℕ, TerminatedOn P A.decision (execSym A perms sched t) ∧
        1 ≤ electedCount P A.decision (execSym A perms sched t) ∧
        electedCount P A.decision (execSym A perms sched t) ≤ d

/-- A symmetric RMW algorithm solves mandatory exact `d`-election if whenever all `n` processes
participate, every memory permutation and fair schedule terminates with exactly `d` leaders. -/
def SymSolvesMandatoryExactDElection {n m : ℕ} {S V : Type} [DecidableEq V] (d : ℕ)
    (A : SymRMWAlgo n m S V) : Prop :=
  ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execSym A perms sched t) ∧
        electedCount Finset.univ A.decision (execSym A perms sched t) = d

/-- A symmetric RMW algorithm solves mandatory `d`-election if whenever all `n` processes
participate, every memory permutation and fair schedule terminates with between `1` and `d`
leaders. -/
def SymSolvesMandatoryDElection {n m : ℕ} {S V : Type} [DecidableEq V] (d : ℕ)
    (A : SymRMWAlgo n m S V) : Prop :=
  ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execSym A perms sched t) ∧
        1 ≤ electedCount Finset.univ A.decision (execSym A perms sched t) ∧
        electedCount Finset.univ A.decision (execSym A perms sched t) ≤ d

/-- A fully anonymous RMW algorithm solves non-mandatory `d`-election for `n` processes. -/
def AnonSolvesNonMandatoryDElection (n d : ℕ) {m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) : Prop :=
  SymSolvesNonMandatoryDElection d (A.toSymRMWAlgo n)

/-- A fully anonymous RMW algorithm solves mandatory exact `d`-election for `n` processes. -/
def AnonSolvesMandatoryExactDElection (n d : ℕ) {m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) : Prop :=
  SymSolvesMandatoryExactDElection d (A.toSymRMWAlgo n)

/-- A fully anonymous RMW algorithm solves mandatory `d`-election for `n` processes. -/
def AnonSolvesMandatoryDElection (n d : ℕ) {m : ℕ} {S V : Type} [DecidableEq V]
    (A : AnonRMWAlgo m S V) : Prop :=
  SymSolvesMandatoryDElection d (A.toSymRMWAlgo n)

/-- A process-anonymous RW algorithm solves mandatory `d`-election in non-anonymous memory
(all processes share the identity register mapping `idMemPerms`). -/
def RWSolvesNonAnonMemMandatoryDElection (n d : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRWAlgo m S V) : Prop :=
  ∀ (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execRW A (idMemPerms n m) sched t) ∧
        1 ≤ electedCount Finset.univ A.decision (execRW A (idMemPerms n m) sched t) ∧
        electedCount Finset.univ A.decision (execRW A (idMemPerms n m) sched t) ≤ d

/-- A process-anonymous RW algorithm solves mandatory exact `d`-election in non-anonymous
memory. -/
def RWSolvesNonAnonMemMandatoryExactDElection (n d : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRWAlgo m S V) : Prop :=
  ∀ (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execRW A (idMemPerms n m) sched t) ∧
        electedCount Finset.univ A.decision (execRW A (idMemPerms n m) sched t) = d

/-- A fully anonymous RW algorithm solves mandatory `d`-election over anonymous memory. -/
def RWSolvesAnonMemMandatoryDElection (n d : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRWAlgo m S V) : Prop :=
  ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execRW A perms sched t) ∧
        1 ≤ electedCount Finset.univ A.decision (execRW A perms sched t) ∧
        electedCount Finset.univ A.decision (execRW A perms sched t) ≤ d

/-- A fully anonymous RW algorithm solves non-mandatory `d`-election over anonymous memory. -/
def RWSolvesAnonMemNonMandatoryDElection (n d : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRWAlgo m S V) : Prop :=
  ∀ (P : Finset (Fin n)), P.Nonempty → ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule P sched →
      ∃ t : ℕ, TerminatedOn P A.decision (execRW A perms sched t) ∧
        1 ≤ electedCount P A.decision (execRW A perms sched t) ∧
        electedCount P A.decision (execRW A perms sched t) ≤ d

/-- A fully anonymous RW algorithm solves mandatory exact `d`-election over anonymous memory. -/
def RWSolvesAnonMemMandatoryExactDElection (n d : ℕ) {m : ℕ} {S V : Type}
    (A : AnonRWAlgo m S V) : Prop :=
  ∀ (perms : MemPerms n m) (sched : ℕ → Fin n),
    IsFairSchedule (Finset.univ : Finset (Fin n)) sched →
      ∃ t : ℕ, TerminatedOn Finset.univ A.decision (execRW A perms sched t) ∧
        electedCount Finset.univ A.decision (execRW A perms sched t) = d

/-- Any exact `d`-election algorithm (with `1 ≤ d`) trivially solves mandatory `d`-election. -/
theorem sym_mandatory_delection_of_exact {n m d : ℕ} {S V : Type} [DecidableEq V]
    {A : SymRMWAlgo n m S V} (hd : 1 ≤ d)
    (h : SymSolvesMandatoryExactDElection d A) : SymSolvesMandatoryDElection d A := by
  intro perms sched hfair
  obtain ⟨t, hterm, heq⟩ := h perms sched hfair
  exact ⟨t, hterm, by omega, by omega⟩

/-- Any non-mandatory `d`-election algorithm (with `1 ≤ n`) solves mandatory `d`-election. -/
theorem sym_mandatory_of_nonmandatory {n m d : ℕ} {S V : Type} [DecidableEq V]
    {A : SymRMWAlgo n m S V} (hn : 1 ≤ n)
    (h : SymSolvesNonMandatoryDElection d A) : SymSolvesMandatoryDElection d A := by
  intro perms sched hfair
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact h Finset.univ hne perms sched hfair

/-- Any anonymous-memory RW mandatory `d`-election algorithm works in non-anonymous memory
by specializing `perms` to `idMemPerms`. -/
theorem rw_nonanon_of_anon_mandatory {n m d : ℕ} {S V : Type} {A : AnonRWAlgo m S V}
    (h : RWSolvesAnonMemMandatoryDElection n d A) :
    RWSolvesNonAnonMemMandatoryDElection n d A :=
  fun sched hfair => h (idMemPerms n m) sched hfair

/-- Any anonymous-memory RW non-mandatory `d`-election algorithm (`1 ≤ n`) works in mandatory
non-anonymous memory. -/
theorem rw_nonanon_mandatory_of_anon_nonmandatory {n m d : ℕ} {S V : Type}
    {A : AnonRWAlgo m S V} (hn : 1 ≤ n)
    (h : RWSolvesAnonMemNonMandatoryDElection n d A) :
    RWSolvesNonAnonMemMandatoryDElection n d A := by
  intro sched hfair
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact h Finset.univ hne (idMemPerms n m) sched hfair

/-- Any anonymous-memory RW mandatory exact `d`-election algorithm works in non-anonymous
memory. -/
theorem rw_nonanon_of_anon_mandatory_exact {n m d : ℕ} {S V : Type} {A : AnonRWAlgo m S V}
    (h : RWSolvesAnonMemMandatoryExactDElection n d A) :
    RWSolvesNonAnonMemMandatoryExactDElection n d A :=
  fun sched hfair => h (idMemPerms n m) sched hfair

/-! ## Section 5: Bridges to `Moore56SequentialMachineCore` and `GM07SuccinctCellProbeCore` -/

/-- View any shared-memory system `(A, perms)` as a `MooreMach` whose input alphabet is the
scheduled process identifier `Fin n` and whose state output is the vector of current election
decisions. -/
def symMooreMach {n m : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (perms : MemPerms n m) :
    MooreMach (SysCfg n m S V) (Fin n) (Fin n → Option ElectionDecision) where
  step := stepSymCfg A perms
  out := fun cfg p => A.decision (cfg.proc p)

/-- Running a finite schedule list coincides with `MooreMach.run` on `symMooreMach`. -/
theorem runSymList_eq_mooreMach_run {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (perms : MemPerms n m) (cfg : SysCfg n m S V) (w : List (Fin n)) :
    runSymList A perms cfg w = (symMooreMach A perms).run cfg w := by
  induction w generalizing cfg with
  | nil => rfl
  | cons p ps ih => exact ih (stepSymCfg A perms cfg p)

/-- Schedule concatenation composes cleanly via `MooreMach.run_append`. -/
theorem runSymList_append {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (perms : MemPerms n m) (cfg : SysCfg n m S V)
    (u v : List (Fin n)) :
    runSymList A perms cfg (u ++ v) = runSymList A perms (runSymList A perms cfg u) v := by
  rw [runSymList_eq_mooreMach_run, runSymList_eq_mooreMach_run, runSymList_eq_mooreMach_run]
  exact (symMooreMach A perms).run_append cfg u v

/-- Finite prefix of an infinite schedule `sched` of length `t`. -/
def schedPrefix {n : ℕ} (sched : ℕ → Fin n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => schedPrefix sched t ++ [sched t]

/-- Step-`t` execution of `execSym` equals running `schedPrefix sched t` through
`symMooreMach`. -/
theorem execSym_eq_mooreMach_run {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (perms : MemPerms n m) (sched : ℕ → Fin n) (t : ℕ) :
    execSym A perms sched t =
      (symMooreMach A perms).run (initSymCfg A) (schedPrefix sched t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [execSym, schedPrefix]
      rw [ih, (symMooreMach A perms).run_append]
      rfl

/-- Adaptive cell-probe tree probing cells `k, k + 1, ..., m - 1` into an accumulator `acc`,
modeling a full linear scan of `m` shared registers. -/
def scanTreeAux (m : ℕ) (V : Type) :
    ∀ k : ℕ, k ≤ m → (Fin m → V) → CellProbeTree m V (Fin m → V)
  | k, hk, acc =>
      if hlt : k < m then
        .branch ⟨k, hlt⟩ (fun v =>
          scanTreeAux m V (k + 1) (by omega) (Function.update acc ⟨k, hlt⟩ v))
      else
        .leaf acc
termination_by k => m - k

/-- Depth bound for `scanTreeAux`: probing from index `k` uses at most `m - k` cell probes. -/
theorem scanTreeAux_hasDepthLe (m : ℕ) (V : Type) (k : ℕ) (hk : k ≤ m) (acc : Fin m → V) :
    (scanTreeAux m V k hk acc).HasDepthLe (m - k) := by
  unfold scanTreeAux
  split_ifs with hlt
  · have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [hsub]
    refine .branch ⟨k, hlt⟩ _ (m - (k + 1)) (fun v => ?_)
    exact scanTreeAux_hasDepthLe m V (k + 1) (by omega) (Function.update acc ⟨k, hlt⟩ v)
  · exact .leaf acc (m - k)
termination_by m - k

/-- Exact evaluation of `scanTreeAux`: cells `< k` retain `acc` and cells `≥ k` read `mem`. -/
theorem scanTreeAux_eval (m : ℕ) (V : Type) (k : ℕ) (hk : k ≤ m)
    (acc mem : Fin m → V) (i : Fin m) :
    (scanTreeAux m V k hk acc).eval mem i = if i.val < k then acc i else mem i := by
  unfold scanTreeAux
  by_cases hlt : k < m
  · simp only [hlt, dite_true, CellProbeTree.eval]
    rw [scanTreeAux_eval m V (k + 1) (by omega)
      (Function.update acc ⟨k, hlt⟩ (mem ⟨k, hlt⟩)) mem i]
    by_cases hi : i.val < k
    · have hi1 : i.val < k + 1 := by omega
      have hne : i ≠ ⟨k, hlt⟩ := fun h => by
        have hv : i.val = k := congrArg Fin.val h
        omega
      simp [hi, hi1, Function.update, hne]
    · by_cases hik : i.val = k
      · have hi1 : i.val < k + 1 := by omega
        have heq : i = ⟨k, hlt⟩ := Fin.ext hik
        subst heq
        simp [hi1, Function.update]
      · have hi1 : ¬ i.val < k + 1 := by omega
        simp [hi, hi1]
  · simp only [hlt, dite_false, CellProbeTree.eval]
    have hi : i.val < k := by have := i.isLt; omega
    simp [hi]
termination_by m - k

/-- Canonical `m`-probe cell-probe scan tree reading all `m` registers starting from a default
value `v₀`. -/
def anonScanTree (m : ℕ) (V : Type) (v₀ : V) : CellProbeTree m V (Fin m → V) :=
  scanTreeAux m V 0 (Nat.zero_le m) (fun _ => v₀)

/-- `anonScanTree` makes at most `m` probes. -/
theorem anonScanTree_hasDepthLe (m : ℕ) (V : Type) (v₀ : V) :
    (anonScanTree m V v₀).HasDepthLe m := by
  simpa [anonScanTree] using scanTreeAux_hasDepthLe m V 0 (Nat.zero_le m) (fun _ => v₀)

/-- Evaluating `anonScanTree` on `mem` recovers the exact memory vector `mem`. -/
theorem anonScanTree_eval (m : ℕ) (V : Type) (v₀ : V) (mem : Fin m → V) :
    (anonScanTree m V v₀).eval mem = mem := by
  funext i
  have h := scanTreeAux_eval m V 0 (Nat.zero_le m) (fun _ => v₀) mem i
  simpa [anonScanTree] using h

/-- Anonymous register-permutation action via `CellProbeTree.relabel`: relabeling
`anonScanTree` by `perms p : Equiv.Perm (Fin m)` preserves probe depth `m` and evaluates to
process `p`'s permuted local view `fun j => mem (perms p j)`. -/
theorem anonScanTree_relabel_eval (m : ℕ) (V : Type) (v₀ : V)
    (f : Equiv.Perm (Fin m)) (mem : Fin m → V) :
    ((anonScanTree m V v₀).relabel f).HasDepthLe m ∧
      ((anonScanTree m V v₀).relabel f).eval mem = fun j => mem (f j) := by
  refine ⟨(anonScanTree_hasDepthLe m V v₀).relabel f, ?_⟩
  rw [CellProbeTree.eval_relabel, anonScanTree_eval]

end PNP.IRT22AnonElectionModelCore
