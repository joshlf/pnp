/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.EGWZ19SignalDetectionCore

/-!
# Fault-Prone Shared-Memory Model, Covering Adversary Core, and CAS Max-Register (Chockler & Spiegelman, PODC 2017)

Foundational server-mapped asynchronous fault-prone shared-memory model `(B, S, δ)`, write-sequential
consistency (`WS-Regular`, `WS-Safe`), liveness (`WaitFree`, `ObstructionFree`), `f`-tolerance,
indistinguishability replay, covering adversary `Ad_i` (`Definitions 1–3`, `Lemma 2` clauses `1–11`,
`Corollary 1`), generic `HLLog`/`MaxRegImpl` infrastructure, and `Algorithm 1` (wait-free atomic
max-register from one CAS, `Theorem 4`, `[ChocklerS17-E4]`) for Gregory Chockler & Alexander
Spiegelman, *Space Complexity of Fault Tolerant Register Emulations* (*PODC 2017*,
`https://doi.org/10.1145/3087801.3087824`, `arXiv:1705.07212`).
-/

set_option autoImplicit false

namespace PNP.ChocklerS17FaultProneModelCore

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.EGWZ19SignalDetectionCore

/-! ## Section 1: Server-Mapped Base Objects `(B, S, δ)` and Pigeonhole Bounds -/

/-- Image `δ(X) ⊆ S` of a finite set of base objects `X ⊆ B` under server mapping `δ : B → S`. -/
def img {B S : Type} [DecidableEq S] (δ : B → S) (X : Finset B) : Finset S := X.image δ

/-- Preimage `δ⁻¹(T) ⊆ B` of a finite set of servers `T ⊆ S` under `δ : B → S`. -/
def preimg {B S : Type} [Fintype B] [DecidableEq S] (δ : B → S) (T : Finset S) : Finset B :=
  Finset.univ.filter (fun b => δ b ∈ T)

/-- Per-server fiber `δ⁻¹({s}) ⊆ B` of base objects hosted on server `s : S`. -/
def preimgSingleton {B S : Type} [Fintype B] [DecidableEq S] (δ : B → S) (s : S) : Finset B :=
  Finset.univ.filter (fun b => δ b = s)

/-- Membership characterization for `img δ X`. -/
@[simp] theorem mem_img_iff {B S : Type} [DecidableEq S] {δ : B → S} {X : Finset B} {s : S} :
    s ∈ img δ X ↔ ∃ b ∈ X, δ b = s := Finset.mem_image

/-- Membership characterization for `preimg δ T`. -/
@[simp] theorem mem_preimg_iff {B S : Type} [Fintype B] [DecidableEq S] {δ : B → S} {T : Finset S} {b : B} :
    b ∈ preimg δ T ↔ δ b ∈ T := by simp [preimg]

/-- Membership characterization for `preimgSingleton δ s`. -/
@[simp] theorem mem_preimgSingleton_iff {B S : Type} [Fintype B] [DecidableEq S] {δ : B → S} {s : S} {b : B} :
    b ∈ preimgSingleton δ s ↔ δ b = s := by simp [preimgSingleton]

/-- The server image of `X` has cardinality at most `|X|`. -/
theorem card_img_le {B S : Type} [DecidableEq S] (δ : B → S) (X : Finset B) :
    (img δ X).card ≤ X.card := Finset.card_image_le

/-- Monotonicity of `img δ`. -/
theorem img_mono {B S : Type} [DecidableEq S] (δ : B → S) {X Y : Finset B} (h : X ⊆ Y) :
    img δ X ⊆ img δ Y := Finset.image_subset_image h

/-- `img δ` distributes over finite union. -/
theorem img_union {B S : Type} [DecidableEq B] [DecidableEq S] (δ : B → S) (X Y : Finset B) :
    img δ (X ∪ Y) = img δ X ∪ img δ Y := by simp [img, Finset.image_union]

/-- `img δ` on the empty set is empty. -/
@[simp] theorem img_empty {B S : Type} [DecidableEq S] (δ : B → S) :
    img δ (∅ : Finset B) = ∅ := Finset.image_empty δ

/-- `img δ` on `insert b X`. -/
theorem img_insert {B S : Type} [DecidableEq B] [DecidableEq S] (δ : B → S) (b : B) (X : Finset B) :
    img δ (insert b X) = insert (δ b) (img δ X) := Finset.image_insert δ b X

/-- `preimg δ ∅ = ∅`. -/
@[simp] theorem preimg_empty {B S : Type} [Fintype B] [DecidableEq S] (δ : B → S) :
    preimg δ (∅ : Finset S) = ∅ := by ext b; simp

/-- `preimg δ (insert s T) = preimgSingleton δ s ∪ preimg δ T`. -/
theorem preimg_insert {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S] (δ : B → S)
    (s : S) (T : Finset S) : preimg δ (insert s T) = preimgSingleton δ s ∪ preimg δ T := by ext b; simp

/-- Disjoint server sets have disjoint base-object preimages. -/
theorem disjoint_preimg_of_disjoint {B S : Type} [Fintype B] [DecidableEq S] (δ : B → S)
    {T₁ T₂ : Finset S} (h : Disjoint T₁ T₂) : Disjoint (preimg δ T₁) (preimg δ T₂) :=
  Finset.disjoint_left.2 fun _ hb1 hb2 => Finset.disjoint_left.1 h (mem_preimg_iff.1 hb1) (mem_preimg_iff.1 hb2)

/-- Disjointness of `preimgSingleton δ s` and `preimg δ T` when `s ∉ T`. -/
theorem disjoint_preimgSingleton_preimg {B S : Type} [Fintype B] [DecidableEq S] (δ : B → S)
    {s : S} {T : Finset S} (hs : s ∉ T) : Disjoint (preimgSingleton δ s) (preimg δ T) :=
  Finset.disjoint_left.2 fun _ hb1 hb2 => hs (by rw [← mem_preimgSingleton_iff.1 hb1]; exact mem_preimg_iff.1 hb2)

/-- If `img δ X` is disjoint from `F`, then `X ⊆ preimg δ (Finset.univ \ F)`. -/
theorem subset_preimg_sdiff_of_disjoint_img {B S : Type} [Fintype B] [Fintype S] [DecidableEq S]
    {δ : B → S} {X : Finset B} {F : Finset S} (h : Disjoint (img δ X) F) :
    X ⊆ preimg δ (Finset.univ \ F) := fun b hb =>
  mem_preimg_iff.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
    fun hmem => Finset.disjoint_left.1 h (mem_img_iff.2 ⟨b, hb, rfl⟩) hmem⟩)

private theorem card_inter_preimg_insert {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S]
    (δ : B → S) (U : Finset B) {s : S} {T : Finset S} (hs : s ∉ T) :
    (U ∩ preimg δ (insert s T)).card = (U ∩ preimgSingleton δ s).card + (U ∩ preimg δ T).card := by
  have hdisj : Disjoint (U ∩ preimgSingleton δ s) (U ∩ preimg δ T) := Finset.disjoint_left.2 fun _ h1 h2 =>
    Finset.disjoint_left.1 (disjoint_preimgSingleton_preimg δ hs) (Finset.mem_inter.1 h1).2 (Finset.mem_inter.1 h2).2
  rw [preimg_insert, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj]

/-- Upper bound on a restricted preimage when every server in `T` hosts at most `m` objects of `U`. -/
theorem card_inter_preimg_le_mul {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S]
    (δ : B → S) (U : Finset B) (T : Finset S) (m : ℕ)
    (hm : ∀ s ∈ T, (U ∩ preimgSingleton δ s).card ≤ m) : (U ∩ preimg δ T).card ≤ T.card * m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
    rw [card_inter_preimg_insert δ U hs, Finset.card_insert_of_notMem hs]
    have h1 := hm s (Finset.mem_insert_self s T)
    have h2 := ih (fun t ht => hm t (Finset.mem_insert_of_mem ht)); nlinarith

/-- Lower bound on a restricted preimage when every server in `T` hosts at least `m` objects of `U`. -/
theorem mul_le_card_inter_preimg {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S]
    (δ : B → S) (U : Finset B) (T : Finset S) (m : ℕ)
    (hm : ∀ s ∈ T, m ≤ (U ∩ preimgSingleton δ s).card) : T.card * m ≤ (U ∩ preimg δ T).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
    rw [card_inter_preimg_insert δ U hs, Finset.card_insert_of_notMem hs]
    have h1 := hm s (Finset.mem_insert_self s T)
    have h2 := ih (fun t ht => hm t (Finset.mem_insert_of_mem ht)); nlinarith

/-- Pigeonhole lemma for server-mapped registers: if `T` is nonempty and `a ≤ |U ∩ δ⁻¹(T)|`,
some server `s ∈ T` hosts at least `⌈a / |T|⌉` objects of `U`. -/
theorem exists_server_ge_ceilDiv {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S]
    (δ : B → S) (U : Finset B) (T : Finset S) (a : ℕ)
    (hT : 1 ≤ T.card) (ha : a ≤ (U ∩ preimg δ T).card) :
    ∃ s ∈ T, ceilDiv a T.card ≤ (U ∩ preimgSingleton δ s).card := by
  by_contra hnot; push Not at hnot
  have hq : 1 ≤ ceilDiv a T.card := by
    by_cases ha0 : a = 0
    · subst ha0; have h0 := ceilDiv_zero hT
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < T.card); have := hnot s hs; omega
    · exact one_le_ceilDiv (Nat.pos_of_ne_zero ha0) hT
  have htot := card_inter_preimg_le_mul δ U T (ceilDiv a T.card - 1) (fun s hs => by have := hnot s hs; omega)
  have hce : ceilDiv a T.card ≤ ceilDiv a T.card - 1 := (ceilDiv_le_iff hT).2 (le_trans ha htot); omega

/-- Complement cardinality for a subset `F ⊆ Finset.univ` over a finite server set `S`. -/
theorem card_univ_sdiff {S : Type} [Fintype S] [DecidableEq S] (F : Finset S) :
    (Finset.univ \ F).card = Fintype.card S - F.card := by
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F); rw [Finset.card_univ] at hadd; omega

/-- Existence of a superset `F ⊇ G` of exact cardinality `m` whenever `|G| ≤ m ≤ |S|`. -/
theorem exists_superset_card_eq_of_le {S : Type} [Fintype S] [DecidableEq S]
    (G : Finset S) {m : ℕ} (hGm : G.card ≤ m) (hmS : m ≤ Fintype.card S) :
    ∃ F : Finset S, G ⊆ F ∧ F.card = m := by
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq
    (by rw [card_univ_sdiff]; omega : m - G.card ≤ (Finset.univ \ G).card)
  refine ⟨G ∪ E, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint G E := Finset.disjoint_left.2 fun _ hx hxE => (Finset.mem_sdiff.1 (hEsub hxE)).2 hx
  rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega

/-! ## Section 2: Clients, Fault-Prone Emulation Algorithms, and Operational Semantics -/

/-- Clients in a `k`-writer shared-memory system: `k` designated writers indexed by `Fin k`
(which may also read) plus countably many reader-only clients indexed by `ℕ`. -/
inductive Client (k : ℕ) where | writer (i : Fin k) | reader (r : ℕ) deriving DecidableEq, Repr

/-- Unique identifier for a low-level operation: `(client, per-client trigger sequence)`. -/
abbrev OpId (k : ℕ) := Client k × ℕ

/-- Whether an `RWOp` is a low-level write (`true`) or read (`false`). -/
def isWriteOp {RegVal : Type} : RWOp RegVal → Bool | .read => false | .write _ => true

/-- Projection of an `RWOp` to `AspnesHT18AbortableLockCore.OpKind`. -/
def rwOpToOpKind {RegVal : Type} : RWOp RegVal → OpKind | .read => .read | .write _ => .update

/-- Next enabled deterministic action of a client state machine in an emulation algorithm. -/
inductive ClientAct (B RegVal Val LState : Type) where
  | idle | trigger (b : B) (op : RWOp RegVal) (next : LState)
  | returnWrite (next : LState) | returnRead (v : Val) (next : LState)

/-- A deterministic client-side emulation algorithm for a `k`-writer register over a collection of
servers `S` hosting atomic MWMR read/write base registers `B` via mapping `δ : B → S`. -/
structure FaultProneAlg (k : ℕ) (S B Val RegVal LState : Type) where
  δ : B → S
  initVal : Val
  initReg : B → RegVal
  initState : Client k → LState
  onInvokeWrite : Fin k → LState → Val → LState
  onInvokeRead : Client k → LState → LState
  onRespond : Client k → LState → B → RWOutcome RegVal → LState
  nextAction : Client k → LState → ClientAct B RegVal Val LState

/-- Active high-level operation currently being executed by a client. -/
inductive ActiveOp (Val : Type) where | write (v : Val) | read deriving DecidableEq, Repr

/-- A pending low-level operation triggered by a client on a base register `reg`. `linOutcome` is
`none` before the operation's atomic linearization point and `some out` once linearized. -/
structure PendingOp (k : ℕ) (B RegVal : Type) where
  id : OpId k
  reg : B
  op : RWOp RegVal
  linOutcome : Option (RWOutcome RegVal)
  deriving DecidableEq

/-- Global configuration of a fault-prone emulation algorithm `A`. -/
structure Cfg {k : ℕ} {S B Val RegVal LState : Type} (A : FaultProneAlg k S B Val RegVal LState) where
  mem : B → RegVal
  clientState : Client k → LState
  activeOp : Client k → Option (ActiveOp Val)
  nextSeq : Client k → ℕ
  pending : List (PendingOp k B RegVal)
  crashedServers : Finset S
  crashedClients : Finset (Client k)

/-- Initial global configuration of emulation algorithm `A`. -/
def initCfg {k : ℕ} {S B Val RegVal LState : Type} (A : FaultProneAlg k S B Val RegVal LState) : Cfg A :=
  ⟨A.initReg, A.initState, fun _ => none, fun _ => 0, [], ∅, ∅⟩

/-- Atomic transition actions in a run of a fault-prone shared-memory system. -/
inductive StepAct (k : ℕ) (S Val : Type) where
  | invokeWrite (i : Fin k) (v : Val) | invokeRead (c : Client k) | trigger (c : Client k)
  | linOp (opId : OpId k) | respond (opId : OpId k) | returnWrite (i : Fin k) | returnRead (c : Client k)
  | crashServer (s : S) | crashClient (c : Client k)
  deriving DecidableEq

/-- Update the first pending operation matching `opId` with its linearization outcome `out`. -/
def setPendingLin {k : ℕ} {B RegVal : Type} (opId : OpId k) (out : RWOutcome RegVal) :
    List (PendingOp k B RegVal) → List (PendingOp k B RegVal)
  | [] => []
  | p :: ps => if p.id = opId then { p with linOutcome := some out } :: ps else p :: setPendingLin opId out ps

/-- Remove the first pending operation matching `opId`. -/
def erasePending {k : ℕ} {B RegVal : Type} (opId : OpId k) :
    List (PendingOp k B RegVal) → List (PendingOp k B RegVal)
  | [] => []
  | p :: ps => if p.id = opId then ps else p :: erasePending opId ps

/-- Deterministic single-step operational semantics of `FaultProneAlg`, returning `none` if the
action's preconditions fail. Uses `ChenWei16RegisterModelCore.baseAtomicStep` (`applyRW`) at
every low-level linearization point. -/
def stepCfg {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) : StepAct k S Val → Option (Cfg A)
  | .invokeWrite i v =>
      let c := Client.writer i
      if c ∉ cfg.crashedClients ∧ cfg.activeOp c = none then
        match A.nextAction c (cfg.clientState c) with
        | .idle => some { cfg with
            clientState := Function.update cfg.clientState c (A.onInvokeWrite i (cfg.clientState c) v),
            activeOp := Function.update cfg.activeOp c (some (.write v)) }
        | _ => none
      else none
  | .invokeRead c =>
      if c ∉ cfg.crashedClients ∧ cfg.activeOp c = none then
        match A.nextAction c (cfg.clientState c) with
        | .idle => some { cfg with
            clientState := Function.update cfg.clientState c (A.onInvokeRead c (cfg.clientState c)),
            activeOp := Function.update cfg.activeOp c (some .read) }
        | _ => none
      else none
  | .trigger c =>
      if c ∉ cfg.crashedClients then
        match A.nextAction c (cfg.clientState c) with
        | .trigger b op st' => some { cfg with
            clientState := Function.update cfg.clientState c st',
            nextSeq := Function.update cfg.nextSeq c (cfg.nextSeq c + 1),
            pending := cfg.pending ++ [⟨(c, cfg.nextSeq c), b, op, none⟩] }
        | _ => none
      else none
  | .linOp opId =>
      match cfg.pending.find? (fun p => decide (p.id = opId)) with
      | some p =>
          if p.linOutcome.isNone ∧ A.δ p.reg ∉ cfg.crashedServers then
            let res := baseAtomicStep (cfg.mem p.reg) p.op
            some { cfg with
              mem := Function.update cfg.mem p.reg res.1, pending := setPendingLin opId res.2 cfg.pending }
          else none
      | none => none
  | .respond opId =>
      match cfg.pending.find? (fun p => decide (p.id = opId)) with
      | some p => match p.linOutcome with
          | some out =>
              if A.δ p.reg ∉ cfg.crashedServers ∧ p.id.1 ∉ cfg.crashedClients then
                some { cfg with
                  clientState := Function.update cfg.clientState p.id.1
                    (A.onRespond p.id.1 (cfg.clientState p.id.1) p.reg out),
                  pending := erasePending opId cfg.pending }
              else none
          | none => none
      | none => none
  | .returnWrite i =>
      let c := Client.writer i
      if c ∉ cfg.crashedClients then
        match cfg.activeOp c, A.nextAction c (cfg.clientState c) with
        | some (.write _), .returnWrite st' => some { cfg with
            clientState := Function.update cfg.clientState c st', activeOp := Function.update cfg.activeOp c none }
        | _, _ => none
      else none
  | .returnRead c =>
      if c ∉ cfg.crashedClients then
        match cfg.activeOp c, A.nextAction c (cfg.clientState c) with
        | some .read, .returnRead _ st' => some { cfg with
            clientState := Function.update cfg.clientState c st', activeOp := Function.update cfg.activeOp c none }
        | _, _ => none
      else none
  | .crashServer s => some { cfg with crashedServers := insert s cfg.crashedServers }
  | .crashClient c => some { cfg with crashedClients := insert c cfg.crashedClients }

/-- Execute a finite list of `StepAct` actions from configuration `cfg`. -/
def execTrace {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) : Cfg A → List (StepAct k S Val) → Option (Cfg A)
  | cfg, [] => some cfg
  | cfg, a :: rest => match stepCfg A cfg a with | some cfg' => execTrace A cfg' rest | none => none

/-- Concatenation law for `execTrace`. -/
theorem execTrace_append {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (tr₁ tr₂ : List (StepAct k S Val)) :
    execTrace A cfg (tr₁ ++ tr₂) =
      match execTrace A cfg tr₁ with | some cfg₁ => execTrace A cfg₁ tr₂ | none => none := by
  induction tr₁ generalizing cfg with
  | nil => simp [execTrace]
  | cons a rest ih => simp only [List.cons_append, execTrace]; cases h : stepCfg A cfg a <;> simp [ih]

/-- A finite trace `tr` is valid from `initCfg A` with final configuration `cfg`. -/
def ValidRun {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (tr : List (StepAct k S Val)) (cfg : Cfg A) : Prop :=
  execTrace A (initCfg A) tr = some cfg

/-- The set `Cov(cfg) ⊆ B` of base registers covered by at least one pending low-level write in `cfg`. -/
def covRegs {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (cfg : Cfg A) : Finset B :=
  ((cfg.pending.filter (fun p => isWriteOp p.op)).map PendingOp.reg).toFinset

/-- Membership characterization for `covRegs`. -/
theorem mem_covRegs_iff {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (cfg : Cfg A) (b : B) :
    b ∈ covRegs cfg ↔ ∃ p ∈ cfg.pending, p.reg = b ∧ isWriteOp p.op = true := by
  simp only [covRegs, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨fun ⟨p, ⟨hp, hwr⟩, h⟩ => ⟨p, hp, h, hwr⟩, fun ⟨p, hp, h, hwr⟩ => ⟨p, ⟨hp, hwr⟩, h⟩⟩

/-- Every pending operation in `cfg` has distinct `(client, seq)` id strictly below `cfg.nextSeq p.id.1`. -/
def PendingWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    {A : FaultProneAlg k S B Val RegVal LState} (cfg : Cfg A) : Prop :=
  (cfg.pending.map PendingOp.id).Nodup ∧ ∀ p ∈ cfg.pending, p.id.2 < cfg.nextSeq p.id.1

/-- Assumption 1 invariant: no currently pending low-level operation has linearized yet. -/
def PendingOpsUnlin {k : ℕ} {S B Val RegVal LState : Type}
    {A : FaultProneAlg k S B Val RegVal LState} (cfg : Cfg A) : Prop :=
  ∀ p ∈ cfg.pending, p.linOutcome = none

/-- Helper: `setPendingLin` preserves `List.map PendingOp.id`. -/
theorem map_id_setPendingLin {k : ℕ} {B RegVal : Type} (opId : OpId k) (out : RWOutcome RegVal)
    (ps : List (PendingOp k B RegVal)) :
    (setPendingLin opId out ps).map PendingOp.id = ps.map PendingOp.id := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [setPendingLin]; split_ifs <;> simp [ih]

/-- Helper: membership in `setPendingLin` preserves `id`, `reg`, and `op`. -/
theorem mem_setPendingLin_iff {k : ℕ} {B RegVal : Type} {opId : OpId k} {out : RWOutcome RegVal}
    {ps : List (PendingOp k B RegVal)} (hnodup : (ps.map PendingOp.id).Nodup)
    (q : PendingOp k B RegVal) :
    q ∈ setPendingLin opId out ps ↔
      (q ∈ ps ∧ q.id ≠ opId) ∨ (∃ p ∈ ps, p.id = opId ∧ q = { p with linOutcome := some out }) := by
  induction ps with
  | nil => simp [setPendingLin]
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; obtain ⟨hnotmem, hnodup'⟩ := hnodup
    simp only [setPendingLin]; split_ifs with heq
    · constructor
      · intro hq; rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr ⟨p, List.mem_cons_self, heq, rfl⟩
        · exact Or.inl ⟨List.mem_cons_of_mem p hq, fun h => hnotmem (by rw [heq, ← h]; exact List.mem_map_of_mem hq)⟩
      · rintro (⟨hq, hne⟩ | ⟨r, hr, hrid, rfl⟩)
        · rcases List.mem_cons.1 hq with rfl | hq; exact False.elim (hne heq); exact List.mem_cons_of_mem _ hq
        · rcases List.mem_cons.1 hr with rfl | hr; exact List.mem_cons_self
          exact False.elim (hnotmem (by rw [heq, ← hrid]; exact List.mem_map_of_mem hr))
    · rw [List.mem_cons, ih hnodup']; constructor
      · rintro (rfl | ⟨hq, hne⟩ | ⟨r, hr, hrid, rfl⟩)
        · exact Or.inl ⟨List.mem_cons_self, heq⟩
        · exact Or.inl ⟨List.mem_cons_of_mem p hq, hne⟩
        · exact Or.inr ⟨r, List.mem_cons_of_mem p hr, hrid, rfl⟩
      · rintro (⟨hq, hne⟩ | ⟨r, hr, hrid, rfl⟩)
        · rcases List.mem_cons.1 hq with rfl | hq; exact Or.inl rfl; exact Or.inr (Or.inl ⟨hq, hne⟩)
        · rcases List.mem_cons.1 hr with rfl | hr; exact False.elim (heq hrid); exact Or.inr (Or.inr ⟨r, hr, hrid, rfl⟩)

/-- Helper: `find?` on a nodup-id list returns the unique entry with matching `id`. -/
theorem find?_pending_eq_some_of_mem {k : ℕ} {B RegVal : Type}
    {ps : List (PendingOp k B RegVal)} (hnodup : (ps.map PendingOp.id).Nodup)
    {p : PendingOp k B RegVal} (hp : p ∈ ps) :
    ps.find? (fun q => decide (q.id = p.id)) = some p := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [List.find?]
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp
    · have hne : a.id ≠ p.id := fun h => hnodup.1 (by rw [h]; exact List.mem_map_of_mem hp')
      simp [hne, ih hnodup.2 hp']

/-- Helper: membership in `erasePending` under nodup ids. -/
theorem mem_erasePending_iff {k : ℕ} {B RegVal : Type} {opId : OpId k}
    {ps : List (PendingOp k B RegVal)} (hnodup : (ps.map PendingOp.id).Nodup)
    (q : PendingOp k B RegVal) :
    q ∈ erasePending opId ps ↔ q ∈ ps ∧ q.id ≠ opId := by
  induction ps with
  | nil => simp [erasePending]
  | cons a ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [erasePending]; split_ifs with heq
    · refine ⟨fun hq => ⟨List.mem_cons_of_mem a hq,
          fun h => hnodup.1 (by rw [heq, ← h]; exact List.mem_map_of_mem hq)⟩,
        fun ⟨hq, hne⟩ => (List.mem_cons.1 hq).elim (fun h => False.elim (hne (h ▸ heq))) id⟩
    · rw [List.mem_cons, ih hnodup.2]
      exact ⟨fun h => h.elim (fun h => by subst h; exact ⟨List.mem_cons_self, heq⟩)
          (fun ⟨hq, hne⟩ => ⟨List.mem_cons_of_mem a hq, hne⟩),
        fun ⟨hq, hne⟩ => (List.mem_cons.1 hq).elim Or.inl (fun hq' => Or.inr ⟨hq', hne⟩)⟩

/-- Helper: `erasePending` preserves `Nodup` of pending ids. -/
theorem nodup_map_id_erasePending {k : ℕ} {B RegVal : Type} (opId : OpId k)
    {ps : List (PendingOp k B RegVal)} (hnodup : (ps.map PendingOp.id).Nodup) :
    ((erasePending opId ps).map PendingOp.id).Nodup := by
  induction ps with
  | nil => simp [erasePending]
  | cons a ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [erasePending]; split_ifs
    · exact hnodup.2
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnodup.2⟩
      obtain ⟨q, hq, hid⟩ := List.mem_map.1 hmem
      exact hnodup.1 (by rw [← hid]; exact List.mem_map_of_mem ((mem_erasePending_iff hnodup.2 q).1 hq).1)

/-- Helper: `initCfg A` satisfies `PendingWellFormed` and `PendingOpsUnlin`. -/
theorem initCfg_pendingWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    (A : FaultProneAlg k S B Val RegVal LState) :
    PendingWellFormed (initCfg A) ∧ PendingOpsUnlin (initCfg A) :=
  ⟨⟨by simp [initCfg], by simp [initCfg]⟩, by simp [PendingOpsUnlin, initCfg]⟩

/-- Every valid `stepCfg` transition preserves `PendingWellFormed`. -/
theorem stepCfg_preserves_pendingWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {cfg cfg' : Cfg A} {a : StepAct k S Val}
    (hwf : PendingWellFormed cfg) (hstep : stepCfg A cfg a = some cfg') :
    PendingWellFormed cfg' := by
  obtain ⟨hnodup, hlt⟩ := hwf
  cases a with
  | invokeWrite i v =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hna] at hstep
    cases hstep; exact ⟨hnodup, hlt⟩
  | invokeRead c =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna] at hstep; cases hstep; exact ⟨hnodup, hlt⟩
  | trigger c =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna] at hstep; cases hstep
    refine ⟨?_, fun q hq => ?_⟩
    · rw [List.map_append, List.nodup_append]; refine ⟨hnodup, by simp, fun x hx y hy hxy => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
      obtain ⟨q, hq, hqid⟩ := List.mem_map.1 hx
      have hqlt := hlt q hq; rw [hqid, hxy] at hqlt; exact Nat.lt_irrefl _ hqlt
    · dsimp only; rcases List.mem_append.1 hq with hq | hq
      · have hqlt := hlt q hq; by_cases hqc : q.id.1 = c
        · rw [hqc, Function.update_self]; rw [hqc] at hqlt; omega
        · rw [Function.update_of_ne hqc]; exact hqlt
      · simp only [List.mem_singleton] at hq; subst hq; simp [Function.update_self]
  | linOp opId =>
    simp only [stepCfg] at hstep; cases hfind : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hfind] at hstep
    | some p =>
      simp only [hfind] at hstep; split_ifs at hstep; cases hstep
      refine ⟨by rw [map_id_setPendingLin]; exact hnodup, fun q hq => ?_⟩
      rcases (mem_setPendingLin_iff hnodup q).1 hq with ⟨hq', _⟩ | ⟨r, hr, _, rfl⟩
      · exact hlt q hq'
      · exact hlt r hr
  | respond opId =>
    simp only [stepCfg] at hstep; cases hfind : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hfind] at hstep
    | some p =>
      simp only [hfind] at hstep; cases hout : p.linOutcome with
      | none => simp [hout] at hstep
      | some out =>
        simp only [hout] at hstep; split_ifs at hstep; cases hstep
        exact ⟨nodup_map_id_erasePending opId hnodup, fun q hq => hlt q ((mem_erasePending_iff hnodup q).1 hq).1⟩
  | returnWrite i =>
    simp only [stepCfg] at hstep; split_ifs at hstep; cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao =>
      cases ao <;> cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hop, hna] at hstep
      cases hstep; exact ⟨hnodup, hlt⟩
  | returnRead c =>
    simp only [stepCfg] at hstep; split_ifs at hstep; cases hop : cfg.activeOp c with
    | none => simp [hop] at hstep
    | some ao =>
      cases ao <;> cases hna : A.nextAction c (cfg.clientState c) <;> simp [hop, hna] at hstep
      cases hstep; exact ⟨hnodup, hlt⟩
  | crashServer _ | crashClient _ =>
    simp only [stepCfg, Option.some.injEq] at hstep; cases hstep; exact ⟨hnodup, hlt⟩

/-- Every valid `execTrace` preserves `PendingWellFormed`. -/
theorem execTrace_preserves_pendingWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {cfg cfg' : Cfg A} {tr : List (StepAct k S Val)}
    (hwf : PendingWellFormed cfg) (hex : execTrace A cfg tr = some cfg') : PendingWellFormed cfg' := by
  induction tr generalizing cfg with
  | nil => simp only [execTrace, Option.some.injEq] at hex; subst hex; exact hwf
  | cons a rest ih =>
    simp only [execTrace] at hex; cases h : stepCfg A cfg a with
    | none => simp [h] at hex
    | some cfg1 => simp only [h] at hex; exact ih (stepCfg_preserves_pendingWellFormed hwf h) hex

/-- Every reachable configuration from `initCfg A` satisfies `PendingWellFormed`. -/
theorem validRun_pendingWellFormed {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {tr : List (StepAct k S Val)} {cfg : Cfg A}
    (hrun : ValidRun A tr cfg) : PendingWellFormed cfg :=
  execTrace_preserves_pendingWellFormed (initCfg_pendingWellFormed A).1 hrun

/-- Extract the sequence of `AspnesHT18AbortableLockCore.SharedStep` low-level base-register
accesses triggered along a trace `tr` starting from `cfg`. -/
def runToSharedSteps {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) :
    Cfg A → List (StepAct k S Val) → List (SharedStep (Client k) B)
  | _, [] => []
  | cfg, a :: rest => match stepCfg A cfg a with
      | none => []
      | some cfg' => match a with
          | .trigger c => match A.nextAction c (cfg.clientState c) with
              | .trigger b op _ => ⟨c, b, rwOpToOpKind op⟩ :: runToSharedSteps A cfg' rest
              | _ => runToSharedSteps A cfg' rest
          | _ => runToSharedSteps A cfg' rest

/-- Concatenation law for `runToSharedSteps` along a valid trace split. -/
theorem runToSharedSteps_append {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg cfg₁ : Cfg A) (tr₁ tr₂ : List (StepAct k S Val))
    (h1 : execTrace A cfg tr₁ = some cfg₁) :
    runToSharedSteps A cfg (tr₁ ++ tr₂) = runToSharedSteps A cfg tr₁ ++ runToSharedSteps A cfg₁ tr₂ := by
  induction tr₁ generalizing cfg with
  | nil => simp only [execTrace, Option.some.injEq] at h1; subst h1; simp [runToSharedSteps]
  | cons a rest ih =>
    simp only [execTrace] at h1; cases h : stepCfg A cfg a with
    | none => simp [h] at h1
    | some cfg' =>
      simp only [h] at h1; simp only [List.cons_append, runToSharedSteps, h]
      cases a with
      | trigger c => cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna, ih cfg' h1]
      | _ => exact ih cfg' h1

/-- Every pending write in `cfg'` (reached from `initCfg A` along `tr`) has its target base
register in `updatedObjs (runToSharedSteps A (initCfg A) tr)`. -/
theorem covRegs_subset_updatedObjs {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S]
    [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {tr : List (StepAct k S Val)} {cfg : Cfg A} (hrun : ValidRun A tr cfg) :
    covRegs cfg ⊆ updatedObjs (runToSharedSteps A (initCfg A) tr) := by
  have hgen : ∀ (c0 c1 : Cfg A) (t : List (StepAct k S Val)), PendingWellFormed c0 →
      execTrace A c0 t = some c1 → covRegs c1 ⊆ covRegs c0 ∪ updatedObjs (runToSharedSteps A c0 t) := by
    intro c0 c1 t hwf hex; induction t generalizing c0 with
    | nil => simp only [execTrace, Option.some.injEq] at hex; subst hex; simp
    | cons a rest ih =>
      simp only [execTrace] at hex; cases h : stepCfg A c0 a with
      | none => simp [h] at hex
      | some c' =>
        simp only [h] at hex
        have hrec := ih c' (stepCfg_preserves_pendingWellFormed hwf h) hex
        intro b hb; have hb' := hrec hb; rw [Finset.mem_union] at hb' ⊢; simp only [runToSharedSteps, h]
        cases a with
        | trigger cl =>
          simp only [stepCfg] at h; split_ifs at h
          cases hna : A.nextAction cl (c0.clientState cl) with
          | trigger b0 op st' =>
            simp only [hna, Option.some.injEq] at h; simp only [hna]; cases h
            rcases hb' with hcov | hupd
            · rw [mem_covRegs_iff] at hcov; obtain ⟨p, hp, rfl, hwr⟩ := hcov
              rcases List.mem_append.1 hp with hp0 | hps
              · exact Or.inl ((mem_covRegs_iff c0 _).2 ⟨p, hp0, rfl, hwr⟩)
              · simp only [List.mem_singleton] at hps; subst hps
                cases op with
                | read => simp [isWriteOp] at hwr
                | write v => right; simp [rwOpToOpKind, updatedObjs]
            · right; cases op <;> simp [rwOpToOpKind, updatedObjs, hupd]
          | _ => simp [hna] at h
        | invokeWrite i _ =>
          simp only [stepCfg] at h; split_ifs at h
          cases hna : A.nextAction (.writer i) (c0.clientState (.writer i)) <;> simp [hna] at h; cases h; exact hb'
        | invokeRead cl =>
          simp only [stepCfg] at h; split_ifs at h
          cases hna : A.nextAction cl (c0.clientState cl) <;> simp [hna] at h; cases h; exact hb'
        | linOp opId =>
          simp only [stepCfg] at h; cases hfind : c0.pending.find? (fun p => decide (p.id = opId)) with
          | none => simp [hfind] at h
          | some _ =>
            simp only [hfind] at h; split_ifs at h; cases h; rcases hb' with hcov | hupd
            · left; rw [mem_covRegs_iff] at hcov ⊢; obtain ⟨q, hq, rfl, hwr⟩ := hcov
              rcases (mem_setPendingLin_iff hwf.1 q).1 hq with ⟨hq0, _⟩ | ⟨r, hr, _, rfl⟩
              · exact ⟨q, hq0, rfl, hwr⟩
              · exact ⟨r, hr, rfl, hwr⟩
            · exact Or.inr hupd
        | respond opId =>
          simp only [stepCfg] at h; cases hfind : c0.pending.find? (fun p => decide (p.id = opId)) with
          | none => simp [hfind] at h
          | some p0 =>
            simp only [hfind] at h; cases hout : p0.linOutcome with
            | none => simp [hout] at h
            | some _ =>
              simp only [hout] at h; split_ifs at h; cases h; rcases hb' with hcov | hupd
              · left; rw [mem_covRegs_iff] at hcov ⊢; obtain ⟨q, hq, rfl, hwr⟩ := hcov
                exact ⟨q, ((mem_erasePending_iff hwf.1 q).1 hq).1, rfl, hwr⟩
              · exact Or.inr hupd
        | returnWrite i =>
          simp only [stepCfg] at h; split_ifs at h; cases hop : c0.activeOp (.writer i) with
          | none => simp [hop] at h
          | some ao =>
            cases ao <;> cases hna : A.nextAction (.writer i) (c0.clientState (.writer i)) <;> simp [hop, hna] at h
            cases h; exact hb'
        | returnRead cl =>
          simp only [stepCfg] at h; split_ifs at h; cases hop : c0.activeOp cl with
          | none => simp [hop] at h
          | some ao =>
            cases ao <;> cases hna : A.nextAction cl (c0.clientState cl) <;> simp [hop, hna] at h; cases h; exact hb'
        | crashServer _ | crashClient _ => simp only [stepCfg, Option.some.injEq] at h; cases h; exact hb'
  simpa [show covRegs (initCfg A) = ∅ by simp [covRegs, initCfg]] using
    hgen (initCfg A) cfg tr (initCfg_pendingWellFormed A).1 hrun

/-- Covered-register cardinality is bounded by allocate-on-update and allocate-on-use space. -/
theorem card_covRegs_le_allocateOnUseSpace {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S]
    [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState} {tr : List (StepAct k S Val)}
    {cfg : Cfg A} (hrun : ValidRun A tr cfg) :
    (covRegs cfg).card ≤ allocateOnUpdateSpace (runToSharedSteps A (initCfg A) tr) ∧
    allocateOnUpdateSpace (runToSharedSteps A (initCfg A) tr) ≤
      allocateOnUseSpace (runToSharedSteps A (initCfg A) tr) :=
  ⟨Finset.card_le_card (covRegs_subset_updatedObjs hrun), allocateOnUpdateSpace_le_allocateOnUseSpace _⟩

/-- The finite set of base registers ever accessed in at least one valid run of `A`. -/
noncomputable def usedRegs {k : ℕ} {S B Val RegVal LState : Type} [Fintype B] [DecidableEq S]
    [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState) : Finset B := by
  classical
  exact Finset.univ.filter (fun b =>
    ∃ tr cfg, ValidRun A tr cfg ∧ b ∈ accessedObjs (runToSharedSteps A (initCfg A) tr))

/-- Every register covered in any valid run belongs to `usedRegs A`. -/
theorem covRegs_subset_usedRegs {k : ℕ} {S B Val RegVal LState : Type} [Fintype B] [DecidableEq S]
    [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState} {tr : List (StepAct k S Val)}
    {cfg : Cfg A} (hrun : ValidRun A tr cfg) : covRegs cfg ⊆ usedRegs A := fun b hb => by
  classical
  simp only [usedRegs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨tr, cfg, hrun, updatedObjs_subset_accessedObjs _ (covRegs_subset_updatedObjs hrun hb)⟩

/-- `usedRegs A` has cardinality at most `Fintype.card B`. -/
theorem card_usedRegs_le_fintype_card {k : ℕ} {S B Val RegVal LState : Type} [Fintype B]
    [DecidableEq S] [DecidableEq B] (A : FaultProneAlg k S B Val RegVal LState) :
    (usedRegs A).card ≤ Fintype.card B := Finset.card_le_univ (usedRegs A)

/-! ## Section 3: High-Level Operations, WS-Regularity, WS-Safety, and Liveness -/

/-- A high-level write operation recorded from a trace, using `ExecInterval`. -/
structure HLWriteOp (k : ℕ) (Val : Type) where
  writer : Fin k
  val : Val
  iv : ExecInterval

/-- A high-level read operation recorded from a trace, using `ExecInterval`. -/
structure HLReadOp (k : ℕ) (Val : Type) where
  client : Client k
  retVal : Option Val
  iv : ExecInterval

/-- Accumulated high-level operation log extracted alongside trace execution. -/
structure HLLog (k : ℕ) (Val : Type) where
  stepIdx : ℕ
  writes : List (HLWriteOp k Val)
  reads : List (HLReadOp k Val)
  maxContention : ℕ

/-- Complete the latest incomplete write by writer `i` at configuration index `t`. -/
def finishLastWrite {k : ℕ} {Val : Type} (i : Fin k) (t : ℕ) :
    List (HLWriteOp k Val) → List (HLWriteOp k Val)
  | [] => []
  | w :: ws =>
      if h : w.writer = i ∧ w.iv.endCfg.isNone ∧ w.iv.startCfg ≤ t then
        { w with iv := ⟨w.iv.startCfg, some t, fun _ he => by cases he; exact h.2.2⟩ } :: ws
      else w :: finishLastWrite i t ws

/-- Complete the latest incomplete read by client `c` with return value `v` at step index `t`. -/
def finishLastRead {k : ℕ} {Val : Type} (c : Client k) (v : Val) (t : ℕ) :
    List (HLReadOp k Val) → List (HLReadOp k Val)
  | [] => []
  | r :: rs =>
      if h : r.client = c ∧ r.iv.endCfg.isNone ∧ r.iv.startCfg ≤ t then
        { r with retVal := some v, iv := ⟨r.iv.startCfg, some t, fun _ he => by cases he; exact h.2.2⟩ } :: rs
      else r :: finishLastRead c v t rs

/-- Count how many clients currently have an incomplete high-level operation in `log`. -/
def activeCount {k : ℕ} {Val : Type} (log : HLLog k Val) : ℕ :=
  (log.writes.filter (fun w => w.iv.endCfg.isNone)).length +
  (log.reads.filter (fun r => r.iv.endCfg.isNone)).length

/-- Update `HLLog` by one executed step `a` from `cfg`. -/
def stepHLLog {k : ℕ} {S B Val RegVal LState : Type} (A : FaultProneAlg k S B Val RegVal LState)
    (cfg : Cfg A) (log : HLLog k Val) (a : StepAct k S Val) : HLLog k Val :=
  let t' := log.stepIdx + 1
  let log' := match a with
    | .invokeWrite i v =>
        let w : HLWriteOp k Val := ⟨i, v, ⟨t', none, fun _ h => by cases h⟩⟩
        { log with stepIdx := t', writes := log.writes ++ [w] }
    | .invokeRead c =>
        let r : HLReadOp k Val := ⟨c, none, ⟨t', none, fun _ h => by cases h⟩⟩
        { log with stepIdx := t', reads := log.reads ++ [r] }
    | .returnWrite i => { log with stepIdx := t', writes := finishLastWrite i t' log.writes }
    | .returnRead c => match A.nextAction c (cfg.clientState c) with
        | .returnRead v _ => { log with stepIdx := t', reads := finishLastRead c v t' log.reads }
        | _ => { log with stepIdx := t' }
    | _ => { log with stepIdx := t' }
  { log' with maxContention := max log.maxContention (activeCount log') }

/-- Extract the `HLLog` of a trace `tr` starting from `(cfg, log)`. -/
def extractHLLogAux {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) :
    Cfg A → HLLog k Val → List (StepAct k S Val) → HLLog k Val
  | _, log, [] => log
  | cfg, log, a :: rest => match stepCfg A cfg a with
      | none => log | some cfg' => extractHLLogAux A cfg' (stepHLLog A cfg log a) rest

/-- Initial empty high-level operation log. -/
def emptyHLLog (k : ℕ) (Val : Type) : HLLog k Val := ⟨0, [], [], 0⟩

/-- High-level operation log of a trace `tr` starting from `initCfg A`. -/
def extractHLLog {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (tr : List (StepAct k S Val)) : HLLog k Val :=
  extractHLLogAux A (initCfg A) (emptyHLLog k Val) tr

/-- Concatenation law for `extractHLLogAux`. -/
theorem extractHLLogAux_append {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg cfg₁ : Cfg A) (log : HLLog k Val)
    (tr₁ tr₂ : List (StepAct k S Val)) (h1 : execTrace A cfg tr₁ = some cfg₁) :
    extractHLLogAux A cfg log (tr₁ ++ tr₂) = extractHLLogAux A cfg₁ (extractHLLogAux A cfg log tr₁) tr₂ := by
  induction tr₁ generalizing cfg log with
  | nil => simp only [execTrace, Option.some.injEq] at h1; subst h1; rfl
  | cons a rest ih =>
    simp only [execTrace] at h1; cases h : stepCfg A cfg a with
    | none => simp [h] at h1
    | some cfg' => simp only [h] at h1; simp only [List.cons_append, extractHLLogAux, h]; exact ih cfg' _ h1

/-- Point contention `PntCont(tr)` of a trace `tr`: the maximum number of clients with an
incomplete high-level operation at any prefix of `tr`. -/
def pointContention {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (tr : List (StepAct k S Val)) : ℕ :=
  (extractHLLog A tr).maxContention

/-- A trace `tr` is **write-sequential** if its high-level writes are strictly ordered by
real-time precedence (`writes[i] ≺ writes[j]` for `i < j`). -/
def IsWriteSequentialLog {k : ℕ} {Val : Type} (writes : List (HLWriteOp k Val)) : Prop :=
  ∀ i j (hij : i < j) (hj : j < writes.length), (writes[i]'(Nat.lt_trans hij hj)).iv.precedes (writes[j]'hj).iv

/-- Write-sequentiality predicate on a trace `tr` of `A`. -/
def WriteSequential {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (tr : List (StepAct k S Val)) : Prop :=
  IsWriteSequentialLog (extractHLLog A tr).writes

/-- Linearizability of `writes ∪ {rd}` for a single complete read `rd` returning `v`, expressed
via pure-`ℕ` lexicographic linearization points `LinPt := ℕ × ℕ` (`ChenWei16RegisterModelCore`):
every complete write (and optionally an incomplete write) receives a `LinPt` respecting real-time
precedence, and `rd` returns either `initVal` (if linearized before all included writes) or the
value of the immediately preceding included write. -/
def HasReadLinearization {k : ℕ} {Val : Type} (initVal : Val)
    (writes : List (HLWriteOp k Val)) (rd : HLReadOp k Val) (v : Val) : Prop :=
  ∃ (inc : Fin writes.length → Bool) (wPt : Fin writes.length → LinPt) (rPt : LinPt),
    (∀ idx : Fin writes.length, (writes[idx]).iv.endCfg.isSome → inc idx = true) ∧
    (∀ idx₁ idx₂ : Fin writes.length, inc idx₁ = true → inc idx₂ = true →
      (writes[idx₁]).iv.precedes (writes[idx₂]).iv → LinPt.lt (wPt idx₁) (wPt idx₂)) ∧
    (∀ idx : Fin writes.length, inc idx = true →
      ((writes[idx]).iv.precedes rd.iv → LinPt.lt (wPt idx) rPt) ∧
      (rd.iv.precedes (writes[idx]).iv → LinPt.lt rPt (wPt idx))) ∧
    ((v = initVal ∧ ∀ idx : Fin writes.length, inc idx = true → LinPt.lt rPt (wPt idx)) ∨
     (∃ idx : Fin writes.length, inc idx = true ∧ (writes[idx]).val = v ∧ LinPt.lt (wPt idx) rPt ∧
        ∀ idx' : Fin writes.length, inc idx' = true → LinPt.lt (wPt idx') rPt →
          idx' = idx ∨ LinPt.lt (wPt idx') (wPt idx)))

/-- **Write-Sequential Regularity (`WS-Regular`, Appendix A.3):** For every valid write-sequential
run `tr` with `≤ f` server crashes, every complete high-level read `rd` admits a linearization
`L_rd` of `writes ∪ {rd}`. -/
def IsWSRegular {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop :=
  ∀ tr cfg, ValidRun A tr cfg → cfg.crashedServers.card ≤ f → WriteSequential A tr →
    let log := extractHLLog A tr
    ∀ rd ∈ log.reads, ∀ v e, rd.retVal = some v → rd.iv.endCfg = some e →
      HasReadLinearization A.initVal log.writes rd v

/-- **Write-Sequential Safety (`WS-Safe`, Appendix A.3):** Same as `WS-Regular`, restricted to
complete reads that are not concurrent with any high-level write. -/
def IsWSSafe {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop :=
  ∀ tr cfg, ValidRun A tr cfg → cfg.crashedServers.card ≤ f → WriteSequential A tr →
    let log := extractHLLog A tr
    ∀ rd ∈ log.reads, ∀ v e, rd.retVal = some v → rd.iv.endCfg = some e →
      (∀ w ∈ log.writes, ¬ w.iv.concurrent rd.iv) → HasReadLinearization A.initVal log.writes rd v

/-- Every `WS-Regular` algorithm is `WS-Safe`. -/
theorem isWSRegular_implies_isWSSafe {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ} (hreg : IsWSRegular A f) : IsWSSafe A f :=
  fun tr cfg hrun hcr hws rd hrd v e hv he _ => hreg tr cfg hrun hcr hws rd hrd v e hv he

/-- In a write-sequential log, if a complete read `rd` is preceded by every write in `writes`
(so no write is concurrent with or follows `rd`), then `HasReadLinearization` forces `rd` to
return `initVal` (when `writes = []`) or the value of the last write in `writes`. -/
theorem hasReadLinearization_of_all_writes_precede {k : ℕ} {Val : Type}
    {initVal : Val} {writes : List (HLWriteOp k Val)} {rd : HLReadOp k Val} {v : Val}
    (hws : IsWriteSequentialLog writes)
    (hprec : ∀ w ∈ writes, w.iv.precedes rd.iv)
    (hlin : HasReadLinearization initVal writes rd v) :
    (writes = [] ∧ v = initVal) ∨
    (∃ (hpos : 0 < writes.length), v = (writes[writes.length - 1]'(by omega)).val) := by
  obtain ⟨inc, wPt, rPt, hcomp, hww, hwr, hspec⟩ := hlin
  by_cases hlen : writes.length = 0
  · left; refine ⟨List.eq_nil_of_length_eq_zero hlen, ?_⟩
    rcases hspec with ⟨rfl, _⟩ | ⟨idx, _⟩; exact rfl; exfalso; have := idx.isLt; omega
  · right; refine ⟨by omega, ?_⟩
    let last : Fin writes.length := ⟨writes.length - 1, by omega⟩
    have hlastPrec : (writes[last]).iv.precedes rd.iv := hprec _ (List.getElem_mem _)
    have hlastComp : (writes[last]).iv.endCfg.isSome := by
      rcases hlastPrec with ⟨e, he, _⟩; exact Option.isSome_iff_exists.2 ⟨e, he⟩
    have hlastInc : inc last = true := hcomp last hlastComp
    have hlastLt : LinPt.lt (wPt last) rPt := (hwr last hlastInc).1 hlastPrec
    rcases hspec with ⟨_, hbefore⟩ | ⟨idx, hinc, hval, _, hmax⟩
    · exact False.elim (LinPt.not_lt_self rPt (LinPt.lt_trans (hbefore last hlastInc) hlastLt))
    · rcases hmax last hlastInc hlastLt with heq | hlt
      · subst heq; exact hval.symm
      · exfalso
        have hltIdx : idx.val < last.val := by
          rcases Nat.lt_or_eq_of_le (show idx.val ≤ last.val by show idx.val ≤ writes.length - 1; omega) with h | h
          · exact h
          · have heq : idx = last := Fin.ext h; subst heq; exact False.elim (LinPt.not_lt_self _ hlt)
        exact LinPt.not_lt_self _
          (LinPt.lt_trans (hww idx last hinc hlastInc (hws idx.val last.val hltIdx last.isLt)) hlt)

/-- Using `EGWZ19SignalDetectionCore.exists_last_mem_split`, every nonempty list of writes
decomposes cleanly around its final write. -/
theorem writes_last_split {k : ℕ} {Val : Type} [DecidableEq (HLWriteOp k Val)]
    {writes : List (HLWriteOp k Val)} {w : HLWriteOp k Val} (hw : w ∈ writes) :
    ∃ l₁ l₂ : List (HLWriteOp k Val), writes = l₁ ++ [w] ++ l₂ ∧ w ∉ l₂ :=
  exists_last_mem_split hw

/-- A single solo Assumption-1 step block for client `c`: either a local trigger/return of `c`,
or a paired `[.linOp opId, .respond opId]` on a pending operation belonging to `c` hosted on a
non-crashed server. -/
inductive SoloBlock (k : ℕ) (S Val : Type) (c : Client k) where
  | trigger | returnWrite (i : Fin k) (hc : c = .writer i) | returnRead | completeOp (seq : ℕ)

/-- Expand a single `SoloBlock` into its atomic `StepAct` list. -/
def SoloBlock.toActs {k : ℕ} {S Val : Type} {c : Client k} : SoloBlock k S Val c → List (StepAct k S Val)
  | .trigger => [.trigger c] | .returnWrite i _ => [.returnWrite i]
  | .returnRead => [.returnRead c] | .completeOp seq => [.linOp (c, seq), .respond (c, seq)]

/-- Expand a list of `SoloBlock`s into an atomic `StepAct` trace. -/
def soloBlocksToTrace {k : ℕ} {S Val : Type} {c : Client k} (bs : List (SoloBlock k S Val c)) :
    List (StepAct k S Val) := (bs.map SoloBlock.toActs).flatten

/-- **Obstruction Freedom (`f`-tolerant, Appendix A.5):** From any valid reachable configuration
`cfg` with `≤ f` crashed servers, `PendingOpsUnlin cfg`, where a non-crashed client `c` has an
active high-level operation and every other non-crashed client is idle with no pending ops on
non-crashed servers, there exists a finite solo Assumption-1 extension `bs` of `c` in which `c`'s
operation returns. -/
def IsObstructionFree {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop :=
  ∀ tr cfg (c : Client k), ValidRun A tr cfg → cfg.crashedServers.card ≤ f → PendingOpsUnlin cfg →
    c ∉ cfg.crashedClients → cfg.activeOp c ≠ none →
    (∀ c' : Client k, c' ≠ c → c' ∉ cfg.crashedClients → cfg.activeOp c' = none) →
    (∀ p ∈ cfg.pending, p.id.1 ≠ c → p.id.1 ∉ cfg.crashedClients → A.δ p.reg ∈ cfg.crashedServers) →
    ∃ (bs : List (SoloBlock k S Val c)) (cfg' : Cfg A),
      execTrace A cfg (soloBlocksToTrace bs) = some cfg' ∧ cfg'.activeOp c = none

/-- **Wait Freedom (`f`-tolerant, Appendix A.5):** From ANY valid reachable configuration `cfg`
with `≤ f` crashed servers and `PendingOpsUnlin cfg`, ANY non-crashed client `c` with an active
high-level operation can complete it via a finite solo Assumption-1 extension `bs`, regardless of
the states of other clients. -/
def IsWaitFree {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop :=
  ∀ tr cfg (c : Client k), ValidRun A tr cfg → cfg.crashedServers.card ≤ f → PendingOpsUnlin cfg →
    c ∉ cfg.crashedClients → cfg.activeOp c ≠ none →
    ∃ (bs : List (SoloBlock k S Val c)) (cfg' : Cfg A),
      execTrace A cfg (soloBlocksToTrace bs) = some cfg' ∧ cfg'.activeOp c = none

/-- Wait-freedom implies obstruction-freedom. -/
theorem isWaitFree_implies_isObstructionFree {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (hwf : IsWaitFree A f) : IsObstructionFree A f :=
  fun tr cfg c hrun hcr hunlin hnc hact _ _ => hwf tr cfg c hrun hcr hunlin hnc hact

/-- Bundled `f`-tolerant obstruction-free `WS-Safe` `k`-register emulation predicate. -/
structure IsFTolerantWSSafeOF {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop where
  wsSafe : IsWSSafe A f
  obstructionFree : IsObstructionFree A f

/-- Bundled `f`-tolerant wait-free `WS-Regular` `k`-register emulation predicate. -/
structure IsFTolerantWSRegWF {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (f : ℕ) : Prop where
  wsRegular : IsWSRegular A f
  waitFree : IsWaitFree A f

/-- Every `f`-tolerant wait-free `WS-Regular` emulation is `f`-tolerant obstruction-free `WS-Safe`. -/
theorem isFTolerantWSRegWF_implies_WSSafeOF {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState} {f : ℕ}
    (h : IsFTolerantWSRegWF A f) : IsFTolerantWSSafeOF A f :=
  ⟨isWSRegular_implies_isWSSafe h.wsRegular, isWaitFree_implies_isObstructionFree h.waitFree⟩

/-! ## Section 4: Indistinguishability Replay and Covering-Write Flushing -/

/-- Two configurations `cfg₁, cfg₂` are indistinguishable to client `c` if they agree on:
the set of crashed servers, the values of all registers on non-crashed servers, `c`'s crash
status, local state, active op, sequence counter, and `c`'s pending operations. -/
structure ClientIndist {k : ℕ} {S B Val RegVal LState : Type}
    {A : FaultProneAlg k S B Val RegVal LState} (c : Client k) (cfg₁ cfg₂ : Cfg A) : Prop where
  crashedServers_eq : cfg₁.crashedServers = cfg₂.crashedServers
  mem_eq : ∀ b : B, A.δ b ∉ cfg₁.crashedServers → cfg₁.mem b = cfg₂.mem b
  crashedClient_iff : c ∈ cfg₁.crashedClients ↔ c ∈ cfg₂.crashedClients
  state_eq : cfg₁.clientState c = cfg₂.clientState c
  activeOp_eq : cfg₁.activeOp c = cfg₂.activeOp c
  nextSeq_eq : cfg₁.nextSeq c = cfg₂.nextSeq c
  pending_eq :
    cfg₁.pending.filter (fun p => decide (p.id.1 = c)) =
      cfg₂.pending.filter (fun p => decide (p.id.1 = c))

/-- Helper: `find?` for `opId = (c, seq)` agrees with `find?` on the `c`-filtered pending list. -/
theorem find?_eq_find?_filter_client {k : ℕ} {B RegVal : Type} (c : Client k) (seq : ℕ)
    (ps : List (PendingOp k B RegVal)) :
    ps.find? (fun p => decide (p.id = (c, seq))) =
      (ps.filter (fun p => decide (p.id.1 = c))).find? (fun p => decide (p.id = (c, seq))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hc : p.id.1 = c
    · simp only [List.filter_cons, decide_eq_true hc, ↓reduceIte, List.find?_cons]
      by_cases hid : p.id = (c, seq) <;> simp [hid, ih]
    · have hne : p.id ≠ (c, seq) := fun h => hc (by rw [h]); simp [hc, hne, ih]

/-- Helper: `setPendingLin (c, seq)` commutes with filtering by client `c`. -/
theorem filter_client_setPendingLin {k : ℕ} {B RegVal : Type} (c : Client k) (seq : ℕ)
    (out : RWOutcome RegVal) (ps : List (PendingOp k B RegVal)) :
    (setPendingLin (c, seq) out ps).filter (fun p => decide (p.id.1 = c)) =
      setPendingLin (c, seq) out (ps.filter (fun p => decide (p.id.1 = c))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hid : p.id = (c, seq)
    · have hc : p.id.1 = c := congrArg Prod.fst hid; simp [setPendingLin, hid]
    · by_cases hc : p.id.1 = c <;> simp [setPendingLin, hid, hc, ih]

/-- Helper: `erasePending (c, seq)` commutes with filtering by client `c`. -/
theorem filter_client_erasePending {k : ℕ} {B RegVal : Type} (c : Client k) (seq : ℕ)
    (ps : List (PendingOp k B RegVal)) :
    (erasePending (c, seq) ps).filter (fun p => decide (p.id.1 = c)) =
      erasePending (c, seq) (ps.filter (fun p => decide (p.id.1 = c))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hid : p.id = (c, seq)
    · have hc : p.id.1 = c := congrArg Prod.fst hid; simp [erasePending, hid]
    · by_cases hc : p.id.1 = c <;> simp [erasePending, hid, hc, ih]

/-- Single-step replay of `invokeRead c` across `ClientIndist c`. -/
theorem replay_invokeRead {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {cfg₁ cfg₂ cfg₁' : Cfg A}
    (hind : ClientIndist c cfg₁ cfg₂)
    (hstep : stepCfg A cfg₁ (.invokeRead c) = some cfg₁') :
    ∃ cfg₂' : Cfg A, stepCfg A cfg₂ (.invokeRead c) = some cfg₂' ∧
      ClientIndist c cfg₁' cfg₂' := by
  simp only [stepCfg] at hstep; split_ifs at hstep with hcond
  cases hna : A.nextAction c (cfg₁.clientState c) <;> simp [hna] at hstep; cases hstep
  have hcond2 : c ∉ cfg₂.crashedClients ∧ cfg₂.activeOp c = none :=
    ⟨fun h => hcond.1 (hind.crashedClient_iff.2 h), by rw [← hind.activeOp_eq]; exact hcond.2⟩
  have hna2 : A.nextAction c (cfg₂.clientState c) = .idle := by rw [← hind.state_eq]; exact hna
  exact ⟨{ cfg₂ with
      clientState := Function.update cfg₂.clientState c (A.onInvokeRead c (cfg₂.clientState c)),
      activeOp := Function.update cfg₂.activeOp c (some .read) }, by simp [stepCfg, hcond2, hna2],
    ⟨hind.crashedServers_eq, hind.mem_eq, hind.crashedClient_iff, by simp [Function.update_self, hind.state_eq],
     by simp [Function.update_self], hind.nextSeq_eq, hind.pending_eq⟩⟩

/-- Single `SoloBlock` replay across `ClientIndist c`. -/
theorem replay_soloBlock {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {cfg₁ cfg₂ cfg₁' : Cfg A} {blk : SoloBlock k S Val c}
    (hind : ClientIndist c cfg₁ cfg₂)
    (hex : execTrace A cfg₁ blk.toActs = some cfg₁') :
    ∃ cfg₂' : Cfg A, execTrace A cfg₂ blk.toActs = some cfg₂' ∧
      ClientIndist c cfg₁' cfg₂' := by
  cases blk with
  | trigger =>
    simp only [SoloBlock.toActs, execTrace] at hex; cases hstep : stepCfg A cfg₁ (.trigger c) with
    | none => simp [hstep] at hex
    | some c1 =>
      simp only [hstep, Option.some.injEq] at hex; subst hex; simp only [stepCfg] at hstep; split_ifs at hstep with hnc
      cases hna : A.nextAction c (cfg₁.clientState c) <;> simp [hna] at hstep; rename_i b op st'; cases hstep
      have hnc2 : c ∉ cfg₂.crashedClients := fun h => hnc (hind.crashedClient_iff.2 h)
      have hna2 : A.nextAction c (cfg₂.clientState c) = .trigger b op st' := by rw [← hind.state_eq]; exact hna
      exact ⟨{ cfg₂ with
          clientState := Function.update cfg₂.clientState c st',
          nextSeq := Function.update cfg₂.nextSeq c (cfg₂.nextSeq c + 1),
          pending := cfg₂.pending ++ [⟨(c, cfg₂.nextSeq c), b, op, none⟩] },
        by simp [SoloBlock.toActs, execTrace, stepCfg, hnc2, hna2],
        ⟨hind.crashedServers_eq, hind.mem_eq, hind.crashedClient_iff, by simp [Function.update_self],
         hind.activeOp_eq, by simp [Function.update_self, hind.nextSeq_eq],
         by simp [List.filter_append, hind.pending_eq, hind.nextSeq_eq]⟩⟩
  | returnWrite i hc =>
    cases hc; simp only [SoloBlock.toActs, execTrace] at hex; cases hstep : stepCfg A cfg₁ (.returnWrite i) with
    | none => simp [hstep] at hex
    | some c1 =>
      simp only [hstep, Option.some.injEq] at hex; subst hex; simp only [stepCfg] at hstep; split_ifs at hstep with hnc
      cases hop : cfg₁.activeOp (.writer i) with
      | none => simp [hop] at hstep
      | some ao => cases ao with
        | read => simp [hop] at hstep
        | write v =>
          cases hna : A.nextAction (.writer i) (cfg₁.clientState (.writer i)) with
          | returnWrite st' =>
            simp only [hop, hna, Option.some.injEq] at hstep; cases hstep
            have hnc2 : .writer i ∉ cfg₂.crashedClients := fun h => hnc (hind.crashedClient_iff.2 h)
            have hop2 : cfg₂.activeOp (.writer i) = some (.write v) := by rw [← hind.activeOp_eq]; exact hop
            have hna2 : A.nextAction (.writer i) (cfg₂.clientState (.writer i)) = .returnWrite st' := by
              rw [← hind.state_eq]; exact hna
            exact ⟨{ cfg₂ with
                clientState := Function.update cfg₂.clientState (.writer i) st',
                activeOp := Function.update cfg₂.activeOp (.writer i) none },
              by simp [SoloBlock.toActs, execTrace, stepCfg, hnc2, hop2, hna2],
              ⟨hind.crashedServers_eq, hind.mem_eq, hind.crashedClient_iff, by simp [Function.update_self],
               by simp [Function.update_self], hind.nextSeq_eq, hind.pending_eq⟩⟩
          | _ => simp [hop, hna] at hstep
  | returnRead =>
    simp only [SoloBlock.toActs, execTrace] at hex; cases hstep : stepCfg A cfg₁ (.returnRead c) with
    | none => simp [hstep] at hex
    | some c1 =>
      simp only [hstep, Option.some.injEq] at hex; subst hex; simp only [stepCfg] at hstep; split_ifs at hstep with hnc
      cases hop : cfg₁.activeOp c with
      | none => simp [hop] at hstep
      | some ao => cases ao with
        | write _ => simp [hop] at hstep
        | read =>
          cases hna : A.nextAction c (cfg₁.clientState c) with
          | returnRead v st' =>
            simp only [hop, hna, Option.some.injEq] at hstep; cases hstep
            have hnc2 : c ∉ cfg₂.crashedClients := fun h => hnc (hind.crashedClient_iff.2 h)
            have hop2 : cfg₂.activeOp c = some .read := by rw [← hind.activeOp_eq]; exact hop
            have hna2 : A.nextAction c (cfg₂.clientState c) = .returnRead v st' := by rw [← hind.state_eq]; exact hna
            exact ⟨{ cfg₂ with
                clientState := Function.update cfg₂.clientState c st',
                activeOp := Function.update cfg₂.activeOp c none },
              by simp [SoloBlock.toActs, execTrace, stepCfg, hnc2, hop2, hna2],
              ⟨hind.crashedServers_eq, hind.mem_eq, hind.crashedClient_iff, by simp [Function.update_self],
               by simp [Function.update_self], hind.nextSeq_eq, hind.pending_eq⟩⟩
          | _ => simp [hop, hna] at hstep
  | completeOp seq =>
    simp only [SoloBlock.toActs, execTrace] at hex; cases hlin : stepCfg A cfg₁ (.linOp (c, seq)) with
    | none => simp [hlin] at hex
    | some mid1 =>
      simp only [hlin] at hex; cases hres : stepCfg A mid1 (.respond (c, seq)) with
      | none => simp [hres] at hex
      | some c1 =>
        simp only [hres, Option.some.injEq] at hex; subst hex; simp only [stepCfg] at hlin
        cases hfind1 : cfg₁.pending.find? (fun p => decide (p.id = (c, seq))) with
        | none => simp [hfind1] at hlin
        | some p =>
          simp only [hfind1] at hlin; split_ifs at hlin with hcond1; cases hlin
          have hfind2 : cfg₂.pending.find? (fun q => decide (q.id = (c, seq))) = some p := by
            rw [find?_eq_find?_filter_client, ← hind.pending_eq, ← find?_eq_find?_filter_client]; exact hfind1
          have hcond2 : p.linOutcome.isNone ∧ A.δ p.reg ∉ cfg₂.crashedServers :=
            ⟨hcond1.1, by rw [← hind.crashedServers_eq]; exact hcond1.2⟩
          have hlin2 : stepCfg A cfg₂ (.linOp (c, seq)) = some { cfg₂ with
              mem := Function.update cfg₂.mem p.reg (baseAtomicStep (cfg₁.mem p.reg) p.op).1,
              pending := setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2 cfg₂.pending } := by
            simp [stepCfg, hfind2, hcond2, hind.mem_eq p.reg hcond1.2]
          have hfiltMid : (setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2 cfg₁.pending).filter
              (fun q => decide (q.id.1 = c)) = (setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2
              cfg₂.pending).filter (fun q => decide (q.id.1 = c)) := by
            rw [filter_client_setPendingLin, filter_client_setPendingLin, hind.pending_eq]
          simp only [stepCfg] at hres
          cases hfindM1 : (setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2 cfg₁.pending).find?
              (fun q => decide (q.id = (c, seq))) with
          | none => simp [hfindM1] at hres
          | some q =>
            simp only [hfindM1] at hres; cases hout : q.linOutcome with
            | none => simp [hout] at hres
            | some out =>
              simp only [hout] at hres; split_ifs at hres with hrcond1; cases hres
              have hq1 : q.id.1 = c := by rw [(by simpa using List.find?_some hfindM1 : q.id = (c, seq))]
              have hfindM2 : (setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2 cfg₂.pending).find?
                  (fun r => decide (r.id = (c, seq))) = some q := by
                rw [find?_eq_find?_filter_client, ← hfiltMid, ← find?_eq_find?_filter_client]; exact hfindM1
              have hrcond2 : A.δ q.reg ∉ cfg₂.crashedServers ∧ q.id.1 ∉ cfg₂.crashedClients :=
                ⟨by rw [← hind.crashedServers_eq]; exact hrcond1.1,
                 by rw [hq1]; exact fun h => hrcond1.2 (by rw [hq1]; exact hind.crashedClient_iff.2 h)⟩
              exact ⟨{ cfg₂ with
                  mem := Function.update cfg₂.mem p.reg (baseAtomicStep (cfg₁.mem p.reg) p.op).1,
                  clientState := Function.update cfg₂.clientState q.id.1
                    (A.onRespond q.id.1 (cfg₂.clientState q.id.1) q.reg out),
                  pending := erasePending (c, seq) (setPendingLin (c, seq) (baseAtomicStep (cfg₁.mem p.reg) p.op).2
                    cfg₂.pending) },
                by simp only [SoloBlock.toActs, execTrace, hlin2]; simp [stepCfg, hfindM2, hout, hrcond2],
                ⟨hind.crashedServers_eq, fun b hb => by
                  by_cases hbp : b = p.reg
                  · subst hbp; simp [Function.update_self]
                  · simp [Function.update_of_ne hbp, hind.mem_eq b hb],
                 hind.crashedClient_iff, by rw [hq1]; simp [Function.update_self, hind.state_eq],
                 hind.activeOp_eq, hind.nextSeq_eq,
                 by rw [filter_client_erasePending, filter_client_erasePending, hfiltMid]⟩⟩

/-- Multi-block solo replay across `ClientIndist c`: any `SoloBlock` list executable from `cfg₁`
replays verbatim from `cfg₂` with the exact same final `ClientIndist c` relation. -/
theorem replay_soloBlocks {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {cfg₁ cfg₂ cfg₁' : Cfg A} {bs : List (SoloBlock k S Val c)}
    (hind : ClientIndist c cfg₁ cfg₂)
    (hex : execTrace A cfg₁ (soloBlocksToTrace bs) = some cfg₁') :
    ∃ cfg₂' : Cfg A, execTrace A cfg₂ (soloBlocksToTrace bs) = some cfg₂' ∧
      ClientIndist c cfg₁' cfg₂' := by
  induction bs generalizing cfg₁ cfg₂ with
  | nil => simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace, Option.some.injEq] at hex
           subst hex; exact ⟨cfg₂, rfl, hind⟩
  | cons blk rest ih =>
    simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons] at hex ⊢; rw [execTrace_append] at hex ⊢
    cases h1 : execTrace A cfg₁ blk.toActs with
    | none => simp [h1] at hex
    | some mid1 =>
      simp only [h1] at hex; obtain ⟨mid2, h2, hmid⟩ := replay_soloBlock hind h1; rw [h2]; exact ih hmid hex

/-- A `SoloBlock` trace produces the exact same `extractHLLogAux` return values on client `c`
under `ClientIndist c` (specifically, the last `returnRead c` returns the same value `v`). -/
theorem replay_soloBlocks_returnRead_eq {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {c : Client k} {cfg₁ cfg₂ : Cfg A}
    (bs : List (SoloBlock k S Val c))
    (hind : ClientIndist c cfg₁ cfg₂)
    (log₁ log₂ : HLLog k Val)
    (hstep : log₁.stepIdx = log₂.stepIdx)
    (hreads : ∀ r ∈ log₁.reads, r.client = c → r.iv.endCfg.isSome)
    (hreads2 : ∀ r ∈ log₂.reads, r.client = c → r.iv.endCfg.isSome)
    {cfg₁' cfg₂' : Cfg A}
    (hex₁ : execTrace A cfg₁ (StepAct.invokeRead c :: soloBlocksToTrace bs) = some cfg₁')
    (hex₂ : execTrace A cfg₂ (StepAct.invokeRead c :: soloBlocksToTrace bs) = some cfg₂')
    (hret₁ : cfg₁'.activeOp c = none) :
    ∃ (r₁ r₂ : HLReadOp k Val) (v : Val) (e₁ e₂ : ℕ),
      r₁ ∈ (extractHLLogAux A cfg₁ log₁ (StepAct.invokeRead c :: soloBlocksToTrace bs)).reads ∧
      r₂ ∈ (extractHLLogAux A cfg₂ log₂ (StepAct.invokeRead c :: soloBlocksToTrace bs)).reads ∧
      r₁.retVal = some v ∧ r₂.retVal = some v ∧
      r₁.iv.startCfg = log₁.stepIdx + 1 ∧ r₂.iv.startCfg = log₂.stepIdx + 1 ∧
      r₁.iv.endCfg = some e₁ ∧ r₂.iv.endCfg = some e₂ := by
  -- Helper tracking a single active read of client `c` along `soloBlocksToTrace bs`.
  have hgen : ∀ (bs' : List (SoloBlock k S Val c)) (c1 c2 c1' c2' : Cfg A) (l1 l2 : HLLog k Val) (tStart : ℕ),
      ClientIndist c c1 c2 → l1.stepIdx = l2.stepIdx → tStart ≤ l1.stepIdx → c1.activeOp c = some .read →
      (∃ pre1, l1.reads = pre1 ++ [⟨c, none, ⟨tStart, none, fun _ h => by cases h⟩⟩] ∧
        ∀ r ∈ pre1, r.client = c → r.iv.endCfg.isSome) →
      (∃ pre2, l2.reads = pre2 ++ [⟨c, none, ⟨tStart, none, fun _ h => by cases h⟩⟩] ∧
        ∀ r ∈ pre2, r.client = c → r.iv.endCfg.isSome) →
      execTrace A c1 (soloBlocksToTrace bs') = some c1' →
      execTrace A c2 (soloBlocksToTrace bs') = some c2' → c1'.activeOp c = none →
      ∃ (r₁ r₂ : HLReadOp k Val) (v : Val) (e₁ e₂ : ℕ),
        r₁ ∈ (extractHLLogAux A c1 l1 (soloBlocksToTrace bs')).reads ∧
        r₂ ∈ (extractHLLogAux A c2 l2 (soloBlocksToTrace bs')).reads ∧
        r₁.retVal = some v ∧ r₂.retVal = some v ∧
        r₁.iv.startCfg = tStart ∧ r₂.iv.startCfg = tStart ∧ r₁.iv.endCfg = some e₁ ∧ r₂.iv.endCfg = some e₂ := by
    intro bs'; induction bs' with
    | nil =>
      intro c1 c2 c1' c2' l1 l2 tStart _ _ _ hact _ _ hx1 _ hnone
      simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace, Option.some.injEq] at hx1
      subst hx1; rw [hact] at hnone; cases hnone
    | cons blk rest ih =>
      intro c1 c2 c1' c2' l1 l2 tStart hind' hidx htle hact hp1 hp2 hx1 hx2 hnone
      have hfinish : ∀ (pre : List (HLReadOp k Val)) (v : Val) (t : ℕ) (ht : tStart ≤ t),
          (∀ r ∈ pre, r.client = c → r.iv.endCfg.isSome) →
          finishLastRead c v t (pre ++ [⟨c, none, ⟨tStart, none, fun _ h => by cases h⟩⟩]) =
          pre ++ [⟨c, some v, ⟨tStart, some t, fun e he => by cases he; exact ht⟩⟩] := by
        intro pre v t ht hall; induction pre with
        | nil => simp [finishLastRead, ht]
        | cons x xs ihp =>
          simp only [List.cons_append, finishLastRead]
          have hnot : ¬ (x.client = c ∧ x.iv.endCfg.isNone = true ∧ x.iv.startCfg ≤ t) := by
            rintro ⟨hc, hne, _⟩; have hsome := hall x List.mem_cons_self hc
            cases hEnd : x.iv.endCfg <;> simp [hEnd] at hne hsome
          simp only [hnot, ↓reduceDIte]; congr 1; exact ihp (fun r hr => hall r (List.mem_cons_of_mem x hr))
      have hreads_mono : ∀ (ca : Cfg A) (la : HLLog k Val) (tr : List (StepAct k S Val)) (r : HLReadOp k Val),
          r ∈ la.reads → r.iv.endCfg.isSome → r ∈ (extractHLLogAux A ca la tr).reads := by
        intro ca la tr r hr hsome; induction tr generalizing ca la with
        | nil => exact hr
        | cons a rs ihr =>
          simp only [extractHLLogAux]; cases hs : stepCfg A ca a with
          | none => exact hr
          | some ca' =>
            apply ihr ca' (stepHLLog A ca la a)
            cases a with
            | invokeRead c' => simp [stepHLLog, hr]
            | returnRead c' =>
              simp only [stepHLLog]; cases A.nextAction c' (ca.clientState c') with
              | returnRead v _ =>
                have hflr : ∀ (ls : List (HLReadOp k Val)) (v0 : Val) (t0 : ℕ),
                    r ∈ ls → r.iv.endCfg.isSome → r ∈ finishLastRead c' v0 t0 ls := by
                  intro ls v0 t0 hmem hsm; induction ls with
                  | nil => cases hmem
                  | cons y ys ihls =>
                    simp only [finishLastRead]; rcases List.mem_cons.1 hmem with rfl | hmem'
                    · split_ifs with hcnd
                      · cases hE : r.iv.endCfg <;> simp [hE] at hsm hcnd
                      · exact List.mem_cons_self
                    · split_ifs
                      · exact List.mem_cons_of_mem _ hmem'
                      · exact List.mem_cons_of_mem _ (ihls hmem')
                exact hflr la.reads v (la.stepIdx + 1) hr hsome
              | _ => exact hr
            | _ => exact hr
      cases blk with
      | returnRead =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx1 hx2
        cases hst1 : stepCfg A c1 (.returnRead c) with
        | none => simp [hst1] at hx1
        | some m1 =>
          cases hst2 : stepCfg A c2 (.returnRead c) with
          | none => simp [hst2] at hx2
          | some m2 =>
            simp only [hst1] at hx1; simp only [hst2] at hx2
            have hst1' := hst1; simp only [stepCfg] at hst1'; split_ifs at hst1' with hnc1
            cases hna : A.nextAction c (c1.clientState c) <;> simp [hact, hna] at hst1'
            rename_i v st'
            have hna2 : A.nextAction c (c2.clientState c) = .returnRead v st' := by rw [← hind'.state_eq]; exact hna
            obtain ⟨pre1, hpre1, hall1⟩ := hp1; obtain ⟨pre2, hpre2, hall2⟩ := hp2
            let rDone1 : HLReadOp k Val :=
              ⟨c, some v, ⟨tStart, some (l1.stepIdx + 1), fun e he => by cases he; omega⟩⟩
            let rDone2 : HLReadOp k Val :=
              ⟨c, some v, ⟨tStart, some (l2.stepIdx + 1), fun e he => by cases he; omega⟩⟩
            have hr1_in : rDone1 ∈ (stepHLLog A c1 l1 (.returnRead c)).reads := by
              simp only [stepHLLog, hna, hpre1]; rw [hfinish pre1 v (l1.stepIdx + 1) (by omega) hall1]
              exact List.mem_append_right _ List.mem_cons_self
            have hr2_in : rDone2 ∈ (stepHLLog A c2 l2 (.returnRead c)).reads := by
              simp only [stepHLLog, hna2, hpre2]; rw [hfinish pre2 v (l2.stepIdx + 1) (by omega) hall2]
              exact List.mem_append_right _ List.mem_cons_self
            refine ⟨rDone1, rDone2, v, l1.stepIdx + 1, l2.stepIdx + 1, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
                List.singleton_append, extractHLLogAux, hst1]; exact hreads_mono m1 _ _ rDone1 hr1_in rfl
            · simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
                List.singleton_append, extractHLLogAux, hst2]; exact hreads_mono m2 _ _ rDone2 hr2_in rfl
      | returnWrite i hc =>
        cases hc; simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append, execTrace] at hx1
        cases hst1 : stepCfg A c1 (.returnWrite i) with
        | none => simp [hst1] at hx1
        | some m1 => simp only [stepCfg] at hst1; split_ifs at hst1; simp [hact] at hst1
      | trigger =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.singleton_append] at hx1 hx2 ⊢
        simp only [execTrace] at hx1 hx2
        cases hst1 : stepCfg A c1 (.trigger c) with
        | none => simp [hst1] at hx1
        | some m1 =>
          cases hst2 : stepCfg A c2 (.trigger c) with
          | none => simp [hst2] at hx2
          | some m2 =>
            simp only [hst1] at hx1; simp only [hst2] at hx2
            have hex1 : execTrace A c1 (SoloBlock.trigger (k := k) (S := S) (Val := Val) (c := c)).toActs = some m1 :=
              by simp [SoloBlock.toActs, execTrace, hst1]
            obtain ⟨m2', hm2', hmind⟩ := replay_soloBlock hind' hex1
            have hm2eq : m2 = m2' := by
              simp only [SoloBlock.toActs, execTrace, hst2, Option.some.injEq] at hm2'; exact hm2'
            subst hm2eq
            have hact' : m1.activeOp c = some .read := by
              simp only [stepCfg] at hst1; split_ifs at hst1
              cases hna : A.nextAction c (c1.clientState c) <;> simp [hna] at hst1; cases hst1; exact hact
            simp only [extractHLLogAux, hst1, hst2]
            exact ih m1 m2 c1' c2' (stepHLLog A c1 l1 (.trigger c)) (stepHLLog A c2 l2 (.trigger c)) tStart
              hmind (by simp [stepHLLog, hidx]) (by simp [stepHLLog]; omega) hact' hp1 hp2 hx1 hx2 hnone
      | completeOp seq =>
        simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
          List.cons_append, List.nil_append] at hx1 hx2 ⊢
        simp only [execTrace] at hx1 hx2
        cases hlin1 : stepCfg A c1 (.linOp (c, seq)) with
        | none => simp [hlin1] at hx1
        | some mid1 =>
          simp only [hlin1] at hx1
          cases hres1 : stepCfg A mid1 (.respond (c, seq)) with
          | none => simp [hres1] at hx1
          | some m1 =>
            simp only [hres1] at hx1
            cases hlin2 : stepCfg A c2 (.linOp (c, seq)) with
            | none => simp [hlin2] at hx2
            | some mid2 =>
              simp only [hlin2] at hx2
              cases hres2 : stepCfg A mid2 (.respond (c, seq)) with
              | none => simp [hres2] at hx2
              | some m2 =>
                simp only [hres2] at hx2
                have hex1 : execTrace A c1 (SoloBlock.completeOp (k := k) (S := S) (Val := Val)
                    (c := c) seq).toActs = some m1 := by simp [SoloBlock.toActs, execTrace, hlin1, hres1]
                obtain ⟨m2', hm2', hmind⟩ := replay_soloBlock hind' hex1
                have hm2eq : m2 = m2' := by
                  simp only [SoloBlock.toActs, execTrace, hlin2, hres2, Option.some.injEq] at hm2'; exact hm2'
                subst hm2eq
                have hact' : m1.activeOp c = some .read := by
                  have ha1 : mid1.activeOp c = some .read := by
                    simp only [stepCfg] at hlin1
                    cases hf : c1.pending.find? (fun p => decide (p.id = (c, seq))) with
                    | none => simp [hf] at hlin1
                    | some p0 => simp only [hf] at hlin1; split_ifs at hlin1; cases hlin1; exact hact
                  simp only [stepCfg] at hres1
                  cases hf : mid1.pending.find? (fun p => decide (p.id = (c, seq))) with
                  | none => simp [hf] at hres1
                  | some q =>
                    simp only [hf] at hres1; cases ho : q.linOutcome with
                    | none => simp [ho] at hres1
                    | some out => simp only [ho] at hres1; split_ifs at hres1; cases hres1; exact ha1
                simp only [extractHLLogAux, hlin1, hres1, hlin2, hres2]
                exact ih m1 m2 c1' c2'
                  (stepHLLog A mid1 (stepHLLog A c1 l1 (.linOp (c, seq))) (.respond (c, seq)))
                  (stepHLLog A mid2 (stepHLLog A c2 l2 (.linOp (c, seq))) (.respond (c, seq)))
                  tStart hmind (by simp [stepHLLog, hidx]) (by simp [stepHLLog]; omega) hact' hp1 hp2 hx1 hx2 hnone
  simp only [execTrace] at hex₁ hex₂
  cases hinv1 : stepCfg A cfg₁ (.invokeRead c) with
  | none => simp [hinv1] at hex₁
  | some c1 =>
    cases hinv2 : stepCfg A cfg₂ (.invokeRead c) with
    | none => simp [hinv2] at hex₂
    | some c2 =>
      simp only [hinv1] at hex₁; simp only [hinv2] at hex₂
      obtain ⟨c2', hc2', hind'⟩ := replay_invokeRead hind hinv1
      have hc2eq : c2 = c2' := by rw [hinv2] at hc2'; exact Option.some.inj hc2'
      subst hc2eq
      have hact1 : c1.activeOp c = some .read := by
        simp only [stepCfg] at hinv1; split_ifs at hinv1
        cases hna : A.nextAction c (cfg₁.clientState c) <;> simp [hna] at hinv1
        cases hinv1; simp [Function.update_self]
      simp only [extractHLLogAux, hinv1, hinv2]
      obtain ⟨r₁, r₂, v, e₁, e₂, hr1, hr2, hv1, hv2, hs1, hs2, he1, he2⟩ :=
        hgen bs c1 c2 cfg₁' cfg₂' (stepHLLog A cfg₁ log₁ (.invokeRead c)) (stepHLLog A cfg₂ log₂ (.invokeRead c))
          (log₁.stepIdx + 1) hind' (by simp [stepHLLog, hstep]) (by simp [stepHLLog]) hact1
          ⟨log₁.reads, by simp [stepHLLog], hreads⟩ ⟨log₂.reads, by simp [stepHLLog, hstep], hreads2⟩
          hex₁ hex₂ hret₁
      exact ⟨r₁, r₂, v, e₁, e₂, hr1, hr2, hv1, hv2, hs1, by rw [← hstep]; exact hs2, he1, he2⟩

/-- Crash a finite list of servers in sequence. -/
def crashServersActs {k : ℕ} {S Val : Type} (ss : List S) : List (StepAct k S Val) := ss.map StepAct.crashServer

/-- Crash a finite list of clients in sequence. -/
def crashClientsActs {k : ℕ} {S Val : Type} (cs : List (Client k)) : List (StepAct k S Val) :=
  cs.map StepAct.crashClient

/-- Executing `crashServersActs ss` inserts all servers in `ss` into `crashedServers`. -/
theorem execTrace_crashServersActs {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (ss : List S) :
    execTrace A cfg (crashServersActs ss) = some { cfg with crashedServers := ss.toFinset ∪ cfg.crashedServers } := by
  induction ss generalizing cfg with
  | nil => simp [crashServersActs, execTrace]
  | cons s rest ih =>
    show execTrace A { cfg with crashedServers := insert s cfg.crashedServers } (crashServersActs rest) = _
    rw [ih]; congr 2; ext x; simp

/-- Executing `crashClientsActs cs` inserts all clients in `cs` into `crashedClients`. -/
theorem execTrace_crashClientsActs {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) (cfg : Cfg A) (cs : List (Client k)) :
    execTrace A cfg (crashClientsActs cs) = some { cfg with crashedClients := cs.toFinset ∪ cfg.crashedClients } := by
  induction cs generalizing cfg with
  | nil => simp [crashClientsActs, execTrace]
  | cons c rest ih =>
    show execTrace A { cfg with crashedClients := insert c cfg.crashedClients } (crashClientsActs rest) = _
    rw [ih]; congr 2; ext x; simp

/-- Flush a list of pending write operations by executing `[.linOp p.id, .respond p.id]` in order. -/
def flushOpsActs {k : ℕ} {S B Val RegVal : Type} (ps : List (PendingOp k B RegVal)) : List (StepAct k S Val) :=
  (ps.map (fun p => [StepAct.linOp p.id, StepAct.respond p.id])).flatten

/-- Executing a single flush `[.linOp p.id, .respond p.id]` on an unlinearized pending write
`p ∈ cfg.pending` on a non-crashed server and non-crashed client succeeds and overwrites `mem p.reg`. -/
theorem execTrace_flush_one_write {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg : Cfg A} {p : PendingOp k B RegVal} {v : RegVal}
    (hwf : PendingWellFormed cfg) (hp : p ∈ cfg.pending) (hop : p.op = .write v) (hunlin : p.linOutcome = none)
    (hs : A.δ p.reg ∉ cfg.crashedServers) (hc : p.id.1 ∉ cfg.crashedClients) :
    execTrace A cfg [.linOp p.id, .respond p.id] = some { cfg with
      mem := Function.update cfg.mem p.reg v
      clientState := Function.update cfg.clientState p.id.1
        (A.onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck)
      pending := erasePending p.id (setPendingLin p.id .writeAck cfg.pending) } := by
  have hfind := find?_pending_eq_some_of_mem hwf.1 hp
  have hmem' : { p with linOutcome := some .writeAck } ∈ setPendingLin p.id .writeAck cfg.pending :=
    (mem_setPendingLin_iff hwf.1 _).2 (Or.inr ⟨p, hp, rfl, rfl⟩)
  have hfind2 := find?_pending_eq_some_of_mem (by rw [map_id_setPendingLin]; exact hwf.1) hmem'
  dsimp only at hfind2
  have h1 : stepCfg A cfg (.linOp p.id) = some { cfg with
      mem := Function.update cfg.mem p.reg v, pending := setPendingLin p.id .writeAck cfg.pending } := by
    simp [stepCfg, hfind, hunlin, hs, hop, baseAtomicStep_write]
  simp only [execTrace, h1]; simp [stepCfg, hfind2, hs, hc]

/-- Helper: `erasePending p.id (setPendingLin p.id out ps) = erasePending p.id ps`. -/
theorem erasePending_setPendingLin_self {k : ℕ} {B RegVal : Type} (opId : OpId k) (out : RWOutcome RegVal)
    (ps : List (PendingOp k B RegVal)) : erasePending opId (setPendingLin opId out ps) = erasePending opId ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [setPendingLin]; split_ifs with h <;> simp [erasePending, h, ih]

/-- Flushing a list `ps` of distinct unlinearized pending writes on non-crashed servers (from
non-crashed clients) overwrites every `b` touched by `ps` identically regardless of the
starting memory values on those registers, while leaving all untouched registers unchanged. -/
theorem execTrace_flushOpsActs_writes {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg : Cfg A} (ps : List (PendingOp k B RegVal))
    (hwf : PendingWellFormed cfg) (hsub : ∀ p ∈ ps, p ∈ cfg.pending) (hnodup : (ps.map PendingOp.id).Nodup)
    (hwr : ∀ p ∈ ps, ∃ v, p.op = .write v) (hunlin : ∀ p ∈ ps, p.linOutcome = none)
    (hs : ∀ p ∈ ps, A.δ p.reg ∉ cfg.crashedServers) (hc : ∀ p ∈ ps, p.id.1 ∉ cfg.crashedClients) :
    ∃ cfg' : Cfg A, execTrace A cfg (flushOpsActs ps) = some cfg' ∧
      cfg'.crashedServers = cfg.crashedServers ∧ cfg'.crashedClients = cfg.crashedClients ∧
      cfg'.activeOp = cfg.activeOp ∧ cfg'.nextSeq = cfg.nextSeq ∧
      (∀ c, (∀ p ∈ ps, p.id.1 ≠ c) → cfg'.clientState c = cfg.clientState c) ∧
      (∀ q, q ∈ cfg'.pending ↔ q ∈ cfg.pending ∧ ∀ p ∈ ps, q.id ≠ p.id) ∧
      (∀ b, (∀ p ∈ ps, p.reg ≠ b) → cfg'.mem b = cfg.mem b) ∧
      (∀ b, (∃ p ∈ ps, p.reg = b) → cfg'.mem b =
        (ps.foldl (fun m p => match p.op with | .write v => Function.update m p.reg v | .read => m) cfg.mem) b) ∧
      (∀ (m₁ m₂ : B → RegVal) (b : B), (∃ p ∈ ps, p.reg = b) →
        (ps.foldl (fun m p => match p.op with | .write v => Function.update m p.reg v | .read => m) m₁) b =
        (ps.foldl (fun m p => match p.op with | .write v => Function.update m p.reg v | .read => m) m₂) b) := by
  have hkeep : ∀ (rs : List (PendingOp k B RegVal)) (m : B → RegVal) (b : B), (¬ ∃ s ∈ rs, s.reg = b) →
      (rs.foldl (fun m0 s => match s.op with | .write v0 => Function.update m0 s.reg v0 | .read => m0) m) b = m b := by
    intro rs; induction rs with
    | nil => intro m _ _; rfl
    | cons s rs' ihrs =>
      intro m b hno; simp only [List.foldl_cons]
      rw [ihrs _ b (fun ⟨t, ht, htb⟩ => hno ⟨t, List.mem_cons_of_mem s ht, htb⟩)]
      cases s.op with
      | read => rfl
      | write v0 => exact Function.update_of_ne (Ne.symm (fun h => hno ⟨s, List.mem_cons_self, h⟩)) v0 m
  have hfold_indep : ∀ (qs : List (PendingOp k B RegVal)) (m₁ m₂ : B → RegVal) (b : B),
      (∀ q ∈ qs, ∃ v, q.op = .write v) → (∃ q ∈ qs, q.reg = b) →
      (qs.foldl (fun m q => match q.op with | .write v => Function.update m q.reg v | .read => m) m₁) b =
      (qs.foldl (fun m q => match q.op with | .write v => Function.update m q.reg v | .read => m) m₂) b := by
    intro qs; induction qs with
    | nil => intro _ _ _ _ ⟨q, hq, _⟩; cases hq
    | cons q rest ih =>
      intro m₁ m₂ b hwrq ⟨r, hr, hrb⟩
      obtain ⟨v, hv⟩ := hwrq q List.mem_cons_self; simp only [List.foldl_cons, hv]
      by_cases hrest : ∃ s ∈ rest, s.reg = b
      · exact ih _ _ b (fun s hs => hwrq s (List.mem_cons_of_mem q hs)) hrest
      · have hqb : q.reg = b := (List.mem_cons.1 hr).elim (fun h => h ▸ hrb) (fun h => False.elim (hrest ⟨r, h, hrb⟩))
        rw [hkeep rest _ b hrest, hkeep rest _ b hrest, hqb, Function.update_self, Function.update_self]
  induction ps generalizing cfg with
  | nil =>
    exact ⟨cfg, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp, fun _ _ => rfl,
      (fun _ ⟨_, hp, _⟩ => by cases hp), (fun _ _ _ ⟨_, hp, _⟩ => by cases hp)⟩
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; obtain ⟨hpNotIn, hnodupRest⟩ := hnodup
    obtain ⟨v, hv⟩ := hwr p List.mem_cons_self
    have hstep1 := execTrace_flush_one_write hwf (hsub p List.mem_cons_self) hv
      (hunlin p List.mem_cons_self) (hs p List.mem_cons_self) (hc p List.mem_cons_self)
    rw [erasePending_setPendingLin_self] at hstep1
    let cfg1 : Cfg A := { cfg with
      mem := Function.update cfg.mem p.reg v
      clientState := Function.update cfg.clientState p.id.1
        (A.onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck)
      pending := erasePending p.id cfg.pending }
    obtain ⟨cfg', hex', hcs', hcc', hao', hns', hst', hpend', hmemUn, hmemHit, _⟩ :=
      ih (execTrace_preserves_pendingWellFormed hwf hstep1)
        (fun q hq => (mem_erasePending_iff hwf.1 q).2
          ⟨hsub q (List.mem_cons_of_mem p hq), fun heq => hpNotIn (heq ▸ List.mem_map_of_mem hq)⟩)
        hnodupRest (fun q hq => hwr q (List.mem_cons_of_mem p hq))
        (fun q hq => hunlin q (List.mem_cons_of_mem p hq))
        (fun q hq => hs q (List.mem_cons_of_mem p hq)) (fun q hq => hc q (List.mem_cons_of_mem p hq))
    refine ⟨cfg', ?_, hcs', hcc', hao', hns', ?_, ?_, ?_, ?_, fun m₁ m₂ b hb => hfold_indep _ m₁ m₂ b hwr hb⟩
    · simp only [flushOpsActs, List.map_cons, List.flatten_cons]; rw [execTrace_append, hstep1]; exact hex'
    · intro c hne; rw [hst' c (fun q hq => hne q (List.mem_cons_of_mem p hq))]
      exact Function.update_of_ne (Ne.symm (hne p List.mem_cons_self)) _ _
    · intro q; rw [hpend', mem_erasePending_iff hwf.1]
      exact ⟨fun ⟨⟨hq, h1⟩, h2⟩ => ⟨hq, fun r hr => (List.mem_cons.1 hr).elim (fun h => h ▸ h1) (h2 r)⟩,
        fun ⟨hq, hne⟩ => ⟨⟨hq, hne p List.mem_cons_self⟩, fun r hr => hne r (List.mem_cons_of_mem p hr)⟩⟩
    · intro b hne; rw [hmemUn b (fun q hq => hne q (List.mem_cons_of_mem p hq))]
      exact Function.update_of_ne (Ne.symm (hne p List.mem_cons_self)) v cfg.mem
    · intro b hb; simp only [List.foldl_cons, hv]
      by_cases hbrest : ∃ q ∈ rest, q.reg = b
      · exact hmemHit b hbrest
      · rw [hmemUn b (fun q hq h => hbrest ⟨q, hq, h⟩), hkeep rest _ b hbrest]

/-! ## Section 5: Covering Adversary `Ad_i`, `Lemma 2` (11 Clauses), and `Corollary 1` -/

/-- State tracked by the covering adversary `Ad_i` after base configuration `cfg₀` (at time
`t_{i-1}`), parameterized by server subset `F ⊆ S` (`|F| = f + 1`), previously completed writers
`C₀ = C(t_{i-1})`, and previously covered registers `cov₀ = Cov(t_{i-1})`. -/
structure AdState {k : ℕ} {S B Val RegVal LState : Type}
    (A : FaultProneAlg k S B Val RegVal LState) where
  cfg : Cfg A
  tr : Finset B
  rr : Finset B
  Q : Finset S
  ext : List (StepAct k S Val)

/-- Initial `Ad_i` state at time `t = t_{i-1}` starting from `cfg₀`. -/
def initAdState {k : ℕ} {S B Val RegVal LState : Type} {A : FaultProneAlg k S B Val RegVal LState}
    (cfg₀ : Cfg A) : AdState A := ⟨cfg₀, ∅, ∅, ∅, []⟩

/-- **Definition 1.3:** `Cov_i(t) = Cov(t) \ Cov(t_{i-1})`. -/
def covI {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    (cov₀ : Finset B) (st : AdState A) : Finset B := covRegs st.cfg \ cov₀

/-- **Definition 1.5:** `F_i(t) = {s ∈ F | δ⁻¹({s}) ∩ Rr_i(t) ≠ ∅} = F ∩ δ(Rr_i(t))`. -/
def fI {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] {A : FaultProneAlg k S B Val RegVal LState}
    (F : Finset S) (st : AdState A) : Finset S := F ∩ img A.δ st.rr

/-- **Definition 1.6:** `M_i(t) = δ(Cov_i(t)) ∩ (F \ F_i(t))`. -/
def mI {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (cov₀ : Finset B) (st : AdState A) : Finset S :=
  img A.δ (covI cov₀ st) ∩ (F \ fI F st)

/-- **Definition 1.7:** `G_i(t) = M_i(t)` if `|Q_i(t)| < |F_i(t)|`, and `∅` otherwise. -/
def gI {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (cov₀ : Finset B) (st : AdState A) : Finset S :=
  if st.Q.card < (fI F st).card then mI F cov₀ st else ∅

/-- **Definition 1.4 update rule** for `Q_i(t + 1)` given new configuration `cfg'`. -/
def nextQ {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (cov₀ : Finset B)
    (oldQ : Finset S) (cfg' : Cfg A) : Finset S :=
  let cand := img A.δ (covRegs cfg' \ cov₀) \ F; if cand.card ≤ f then cand else oldQ

/-- **Definition 2 (`BlockedWrites_i(t)`):** A pending low-level write `p` is blocked at `st` iff
either (1) `p` was triggered by a client in `C₀ = C(t_{i-1})`, or (2) `δ(p.reg) ∈ Q_i(t) ∪ G_i(t)`. -/
def BlockedWrite {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (C₀ : Finset (Client k))
    (cov₀ : Finset B) (st : AdState A) (p : PendingOp k B RegVal) : Prop :=
  isWriteOp p.op = true ∧ (p.id.1 ∈ C₀ ∨ A.δ p.reg ∈ st.Q ∪ gI F cov₀ st)

/-- Single failure-free Assumption-1 transition permitted by adversary `Ad_i` (Definition 3) for a
single new client `ci ∉ C₀`. -/
inductive AdStep {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (cov₀ : Finset B) (ci : Fin k) : AdState A → AdState A → Prop where
  | invokeWrite (st : AdState A) (v : Val) (cfg' : Cfg A) (hstep : stepCfg A st.cfg (.invokeWrite ci v) = some cfg') :
      AdStep F f C₀ cov₀ ci st { st with cfg := cfg', ext := st.ext ++ [.invokeWrite ci v] }
  | triggerRead (st : AdState A) (b : B) (stL : LState) (cfg' : Cfg A)
      (hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) = .trigger b .read stL)
      (hstep : stepCfg A st.cfg (.trigger (.writer ci)) = some cfg') :
      AdStep F f C₀ cov₀ ci st { st with cfg := cfg', ext := st.ext ++ [.trigger (.writer ci)] }
  | triggerWrite (st : AdState A) (b : B) (v : RegVal) (stL : LState) (cfg' : Cfg A)
      (hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) = .trigger b (.write v) stL)
      (hstep : stepCfg A st.cfg (.trigger (.writer ci)) = some cfg') :
      AdStep F f C₀ cov₀ ci st
        ⟨cfg', insert b st.tr, st.rr, nextQ F f cov₀ st.Q cfg', st.ext ++ [.trigger (.writer ci)]⟩
  | respondRead (st : AdState A) (p : PendingOp k B RegVal) (cfg' : Cfg A) (hp : p ∈ st.cfg.pending)
      (hread : p.op = .read) (hc : p.id.1 = .writer ci)
      (hex : execTrace A st.cfg [.linOp p.id, .respond p.id] = some cfg') :
      AdStep F f C₀ cov₀ ci st { st with cfg := cfg', ext := st.ext ++ [.linOp p.id, .respond p.id] }
  | respondWrite (st : AdState A) (p : PendingOp k B RegVal) (v : RegVal) (cfg' : Cfg A) (hp : p ∈ st.cfg.pending)
      (hwr : p.op = .write v) (hnotblk : ¬ BlockedWrite F C₀ cov₀ st p)
      (hex : execTrace A st.cfg [.linOp p.id, .respond p.id] = some cfg') :
      AdStep F f C₀ cov₀ ci st ⟨cfg', st.tr, if p.reg ∈ cov₀ then st.rr else insert p.reg st.rr,
        nextQ F f cov₀ st.Q cfg', st.ext ++ [.linOp p.id, .respond p.id]⟩
  | returnWrite (st : AdState A) (cfg' : Cfg A) (hstep : stepCfg A st.cfg (.returnWrite ci) = some cfg') :
      AdStep F f C₀ cov₀ ci st { st with cfg := cfg', ext := st.ext ++ [.returnWrite ci] }

/-- Reflexive-transitive closure `⟨st₁, Ad_i⟩`: finite multi-step `Ad_i`-extensions. -/
inductive AdExec {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (cov₀ : Finset B) (ci : Fin k) : AdState A → AdState A → Prop where
  | refl (st : AdState A) : AdExec F f C₀ cov₀ ci st st
  | tail {st₁ st₂ st₃ : AdState A} (h12 : AdExec F f C₀ cov₀ ci st₁ st₂) (h23 : AdStep F f C₀ cov₀ ci st₂ st₃) :
      AdExec F f C₀ cov₀ ci st₁ st₃

/-- Transitivity of `AdExec`. -/
theorem AdExec.trans {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {cov₀ : Finset B} {ci : Fin k} {st₁ st₂ st₃ : AdState A}
    (h12 : AdExec F f C₀ cov₀ ci st₁ st₂) (h23 : AdExec F f C₀ cov₀ ci st₂ st₃) : AdExec F f C₀ cov₀ ci st₁ st₃ := by
  induction h23 with | refl => exact h12 | tail _ hstep ih => exact AdExec.tail ih hstep

/-- Single `AdStep` embeds into `AdExec`. -/
theorem AdExec.single {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {cov₀ : Finset B} {ci : Fin k} {st₁ st₂ : AdState A}
    (h : AdStep F f C₀ cov₀ ci st₁ st₂) : AdExec F f C₀ cov₀ ci st₁ st₂ := AdExec.tail (AdExec.refl st₁) h

/-- Preconditions on the base configuration `cfg₀` at time `t_{i-1}` before stage `i` starts. -/
structure AdBaseInv {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (ci : Fin k) (cfg₀ : Cfg A) : Prop where
  hf : 1 ≤ f
  hFcard : F.card = f + 1
  hci_not_mem : Client.writer ci ∉ C₀
  hnoServerCrash : cfg₀.crashedServers = ∅
  hnoClientCrash : cfg₀.crashedClients = ∅
  hwf : PendingWellFormed cfg₀
  hunlin : PendingOpsUnlin cfg₀
  hpendingC0 : ∀ p ∈ cfg₀.pending, isWriteOp p.op = true → p.id.1 ∈ C₀
  hcovDisjF : Disjoint (img A.δ (covRegs cfg₀)) F

/-- Structural invariants preserved by every `AdExec` from `initAdState cfg₀`, combining all
state-level properties of `Lemma 2` (`2.1`, `2.4`, `2.5`, `2.6`, `2.8`, `2.9`, `2.10`, `2.11`)
plus trace/memory tracking needed for `Claim 1`, `Lemma 3`, `Lemma 4`, and `Lemma 1`. -/
structure AdInv {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (ci : Fin k) (cfg₀ : Cfg A) (st : AdState A) : Prop where
  hexec : execTrace A cfg₀ st.ext = some st.cfg
  hnoServerCrash : st.cfg.crashedServers = ∅
  hnoClientCrash : st.cfg.crashedClients = ∅
  hwf : PendingWellFormed st.cfg
  hunlin : PendingOpsUnlin st.cfg
  hcov0_pending : ∀ p ∈ cfg₀.pending, isWriteOp p.op = true → p ∈ st.cfg.pending
  hnew_write : ∀ p ∈ st.cfg.pending, isWriteOp p.op = true →
    p ∈ cfg₀.pending ∨ (p.id.1 = .writer ci ∧ p.reg ∈ st.tr)
  hrr_sub : st.rr ⊆ st.tr \ covRegs cfg₀
  hmem_eq : ∀ b, b ∉ covRegs cfg₀ → b ∉ st.rr → st.cfg.mem b = cfg₀.mem b
  hQ_eq_of_le : (img A.δ (covI (covRegs cfg₀) st) \ F).card ≤ f →
    st.Q = img A.δ (covI (covRegs cfg₀) st) \ F
  h2_1 : st.Q ⊆ img A.δ (covI (covRegs cfg₀) st) \ F
  h2_4 : (fI F st).card ≤ st.Q.card + 1
  h2_5 : st.Q.card ≤ f
  h2_6 : (fI F st).card ≤ f + 1
  h2_8 : (mI F (covRegs cfg₀) st).card ≤ f + 1
  h2_9 : f ≤ (img A.δ (covI (covRegs cfg₀) st) \ F).card → f ≤ st.Q.card
  h2_10 : (img A.δ (covI (covRegs cfg₀) st) \ F).card < f → img A.δ st.rr \ F = ∅
  h2_11 : Disjoint (st.Q ∪ mI F (covRegs cfg₀) st) (img A.δ st.rr)

/-- Base case of `Lemma 2`: `initAdState cfg₀` satisfies `AdInv`. -/
theorem adInv_init {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {ci : Fin k} {cfg₀ : Cfg A} (hbase : AdBaseInv F f C₀ ci cfg₀) :
    AdInv F f C₀ ci cfg₀ (initAdState cfg₀) :=
  ⟨rfl, hbase.hnoServerCrash, hbase.hnoClientCrash, hbase.hwf, hbase.hunlin, fun _ hp _ => hp,
   fun _ hp _ => Or.inl hp, by simp [initAdState], fun _ _ _ => rfl, fun _ => by simp [initAdState, covI],
   by simp [initAdState], by simp [initAdState, fI], by simp [initAdState], by simp [initAdState, fI],
   by simp [initAdState, mI, covI], fun h => by
     simp only [initAdState, covI, Finset.sdiff_self, img_empty, Finset.empty_sdiff, Finset.card_empty] at h
     have := hbase.hf; omega, fun _ => by simp [initAdState], by simp [initAdState]⟩

/-- Helper: `covRegs` on a `triggerWrite` adds `b` to `covRegs`. -/
theorem covRegs_triggerWrite {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg cfg' : Cfg A} {c : Client k}
    {b : B} {v : RegVal} {stL : LState}
    (hna : A.nextAction c (cfg.clientState c) = .trigger b (.write v) stL)
    (hstep : stepCfg A cfg (.trigger c) = some cfg') :
    covRegs cfg' = insert b (covRegs cfg) := by
  simp only [stepCfg] at hstep; split_ifs at hstep; simp only [hna, Option.some.injEq] at hstep; cases hstep
  ext x; simp only [mem_covRegs_iff, Finset.mem_insert, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨p, hp, hreg, hwr⟩ => hp.elim (fun h => Or.inr ⟨p, h, hreg, hwr⟩) (fun h => Or.inl (by rw [← hreg, h])),
    fun h => h.elim (fun hx => ⟨⟨(c, cfg.nextSeq c), x, .write v, none⟩, Or.inr (by rw [hx]), rfl, rfl⟩)
      (fun ⟨p, hp, hreg, hwr⟩ => ⟨p, Or.inl hp, hreg, hwr⟩)⟩

/-- Helper: `covRegs` on a `triggerRead` is unchanged. -/
theorem covRegs_triggerRead {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg cfg' : Cfg A} {c : Client k}
    {b : B} {stL : LState}
    (hna : A.nextAction c (cfg.clientState c) = .trigger b .read stL)
    (hstep : stepCfg A cfg (.trigger c) = some cfg') :
    covRegs cfg' = covRegs cfg := by
  simp only [stepCfg] at hstep; split_ifs at hstep; simp only [hna, Option.some.injEq] at hstep; cases hstep
  ext x; simp only [mem_covRegs_iff, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨p, hp, hreg, hwr⟩ => hp.elim (fun h => ⟨p, h, hreg, hwr⟩)
      (fun h => by rw [h] at hwr; simp [isWriteOp] at hwr),
    fun ⟨p, hp, hreg, hwr⟩ => ⟨p, Or.inl hp, hreg, hwr⟩⟩

/-- Helper: executing `[.linOp p.id, .respond p.id]` on an unlinearized pending op `p` updates
`pending` to `erasePending p.id cfg.pending` and `mem` via `baseAtomicStep`. -/
theorem execTrace_pair_eq {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg cfg' : Cfg A} {p : PendingOp k B RegVal}
    (hwf : PendingWellFormed cfg) (hp : p ∈ cfg.pending) (hunlin : p.linOutcome = none)
    (hex : execTrace A cfg [.linOp p.id, .respond p.id] = some cfg') :
    let res := baseAtomicStep (cfg.mem p.reg) p.op
    cfg' = { cfg with
      mem := Function.update cfg.mem p.reg res.1
      clientState := Function.update cfg.clientState p.id.1
        (A.onRespond p.id.1 (cfg.clientState p.id.1) p.reg res.2)
      pending := erasePending p.id cfg.pending } := by
  have hfind := find?_pending_eq_some_of_mem hwf.1 hp
  simp only [execTrace, stepCfg, hfind, hunlin, Option.isNone_none, true_and] at hex; split_ifs at hex with hs
  have hnodup' : ((setPendingLin p.id (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending).map PendingOp.id).Nodup := by
    rw [map_id_setPendingLin]; exact hwf.1
  have hfind2 := find?_pending_eq_some_of_mem hnodup'
    ((mem_setPendingLin_iff hwf.1 _).2 (Or.inr ⟨p, hp, rfl, rfl⟩))
  simp only [hfind2] at hex; split_ifs at hex; simp only [Option.some.injEq] at hex
  rw [← hex, erasePending_setPendingLin_self]

/-- **Lemma 2 (Induction Step, All 11 Clauses):** Every `AdStep` from `st` to `st'` preserves
`AdInv` (clauses `2.1`, `2.4`, `2.5`, `2.6`, `2.8`, `2.9`, `2.10`, `2.11`) AND satisfies the
monotonicity clauses `2.2` (`Q_i(t) ⊆ Q_i(t+1)`), `2.3` (`F_i(t) ⊆ F_i(t+1)`), and `2.7`
(`F_i(t) = F_i(t+1) → M_i(t) ⊆ M_i(t+1)`). -/
theorem lemma2_step {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {cov₀ : Finset B} {ci : Fin k} {cfg₀ : Cfg A} {st st' : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hinv : AdInv F f C₀ ci cfg₀ st)
    (hstep : AdStep F f C₀ cov₀ ci st st')
    (hcov₀ : cov₀ = covRegs cfg₀) :
    AdInv F f C₀ ci cfg₀ st' ∧
    st.Q ⊆ st'.Q ∧
    fI F st ⊆ fI F st' ∧
    (fI F st = fI F st' → mI F (covRegs cfg₀) st ⊆ mI F (covRegs cfg₀) st') := by
  subst hcov₀; let cov₀ := covRegs cfg₀
  cases hstep with
  | invokeWrite v cfg' hst =>
    have hwf' := stepCfg_preserves_pendingWellFormed hinv.hwf hst
    have hst' := hst; simp only [stepCfg] at hst'; split_ifs at hst'
    cases hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) <;> simp [hna] at hst'
    cases hst'
    exact ⟨{ hinv with hexec := by rw [execTrace_append, hinv.hexec]; simp [execTrace, hst], hwf := hwf' },
      Finset.Subset.rfl, Finset.Subset.rfl, fun _ => Finset.Subset.rfl⟩
  | returnWrite cfg' hst =>
    have hwf' := stepCfg_preserves_pendingWellFormed hinv.hwf hst
    have hst' := hst; simp only [stepCfg] at hst'; split_ifs at hst'
    cases hop : st.cfg.activeOp (.writer ci) with
    | none => simp [hop] at hst'
    | some ao =>
      cases ao <;> cases hna : A.nextAction (.writer ci) (st.cfg.clientState (.writer ci)) <;> simp [hop, hna] at hst'
      cases hst'
      exact ⟨{ hinv with hexec := by rw [execTrace_append, hinv.hexec]; simp [execTrace, hst], hwf := hwf' },
        Finset.Subset.rfl, Finset.Subset.rfl, fun _ => Finset.Subset.rfl⟩
  | triggerRead b stL cfg' hna hst =>
    have hwf' := stepCfg_preserves_pendingWellFormed hinv.hwf hst
    have hcovEq : covRegs cfg' = covRegs st.cfg := covRegs_triggerRead hna hst
    have hst' := hst; simp only [stepCfg] at hst'; split_ifs at hst'; simp only [hna, Option.some.injEq] at hst'
    cases hst'
    exact ⟨{ hinv with
      hexec := by rw [execTrace_append, hinv.hexec]; simp [execTrace, hst]
      hwf := hwf'
      hunlin := fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · exact hinv.hunlin q hq
        · simp only [List.mem_singleton] at hq; subst hq; rfl
      hcov0_pending := fun q hq hwr => List.mem_append_left _ (hinv.hcov0_pending q hq hwr)
      hnew_write := fun q hq hwr => by
        rcases List.mem_append.1 hq with hq | hq
        · exact hinv.hnew_write q hq hwr
        · simp only [List.mem_singleton] at hq; subst hq; simp [isWriteOp] at hwr
      hQ_eq_of_le := by simpa [covI, hcovEq] using hinv.hQ_eq_of_le
      h2_1 := by simpa [covI, hcovEq] using hinv.h2_1
      h2_8 := by simpa [mI, fI, covI, hcovEq] using hinv.h2_8
      h2_9 := by simpa [covI, hcovEq] using hinv.h2_9
      h2_10 := by simpa [covI, hcovEq] using hinv.h2_10
      h2_11 := by simpa [mI, fI, covI, hcovEq] using hinv.h2_11 },
      Finset.Subset.rfl, Finset.Subset.rfl, fun _ => by simp [mI, fI, covI, hcovEq]⟩
  | respondRead p cfg' hp hread _ hex =>
    have hwf' := execTrace_preserves_pendingWellFormed hinv.hwf hex
    have heq := execTrace_pair_eq hinv.hwf hp (hinv.hunlin p hp) hex
    have hmemEq : cfg'.mem = st.cfg.mem := by rw [heq, hread, baseAtomicStep_read]; simp [Function.update_eq_self]
    have hneqP : ∀ q ∈ st.cfg.pending, isWriteOp q.op = true → q.id ≠ p.id := fun q hq hwr hid => by
      have hf1 := find?_pending_eq_some_of_mem hinv.hwf.1 hq; have hf2 := find?_pending_eq_some_of_mem hinv.hwf.1 hp
      rw [hid] at hf1; rw [hf1] at hf2; cases Option.some.inj hf2; simp [hread, isWriteOp] at hwr
    have hcovEq : covRegs cfg' = covRegs st.cfg := by
      rw [heq]; ext x; simp only [mem_covRegs_iff, mem_erasePending_iff hinv.hwf.1]
      exact ⟨fun ⟨q, ⟨hq, _⟩, hreg, hwr⟩ => ⟨q, hq, hreg, hwr⟩,
        fun ⟨q, hq, hreg, hwr⟩ => ⟨q, ⟨hq, hneqP q hq hwr⟩, hreg, hwr⟩⟩
    exact ⟨{ hinv with
      hexec := by rw [execTrace_append, hinv.hexec]; exact hex
      hnoServerCrash := by rw [heq]; exact hinv.hnoServerCrash
      hnoClientCrash := by rw [heq]; exact hinv.hnoClientCrash
      hwf := hwf'
      hunlin := fun q hq => by rw [heq] at hq; exact hinv.hunlin q ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1
      hcov0_pending := fun q hq hwr => by
        rw [heq, mem_erasePending_iff hinv.hwf.1]; have hq' := hinv.hcov0_pending q hq hwr
        exact ⟨hq', hneqP q hq' hwr⟩
      hnew_write := fun q hq hwr => by
        rw [heq] at hq; exact hinv.hnew_write q ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1 hwr
      hmem_eq := fun b hb1 hb2 => by rw [hmemEq]; exact hinv.hmem_eq b hb1 hb2
      hQ_eq_of_le := by simpa [covI, hcovEq] using hinv.hQ_eq_of_le
      h2_1 := by simpa [covI, hcovEq] using hinv.h2_1
      h2_8 := by simpa [mI, fI, covI, hcovEq] using hinv.h2_8
      h2_9 := by simpa [covI, hcovEq] using hinv.h2_9
      h2_10 := by simpa [covI, hcovEq] using hinv.h2_10
      h2_11 := by simpa [mI, fI, covI, hcovEq] using hinv.h2_11 },
      Finset.Subset.rfl, Finset.Subset.rfl, fun _ => by simp [mI, fI, covI, hcovEq]⟩
  | triggerWrite b v stL cfg' hna hst =>
    have hwf' := stepCfg_preserves_pendingWellFormed hinv.hwf hst
    have hcovEq : covRegs cfg' = insert b (covRegs st.cfg) := covRegs_triggerWrite hna hst
    have hst' := hst; simp only [stepCfg] at hst'; split_ifs at hst'; simp only [hna, Option.some.injEq] at hst'
    cases hst'
    let cand := img A.δ (covRegs st.cfg \ cov₀) \ F
    let cand' := img A.δ (insert b (covRegs st.cfg) \ cov₀) \ F
    let Q' := if cand'.card ≤ f then cand' else st.Q
    have hcovSub : covRegs st.cfg \ cov₀ ⊆ insert b (covRegs st.cfg) \ cov₀ := fun x hx => by
      rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩
    have hcandSub : cand ⊆ cand' := Finset.sdiff_subset_sdiff (img_mono A.δ hcovSub) Finset.Subset.rfl
    have hcandIns : cand' ⊆ insert (A.δ b) cand := fun s hs => by
      rw [Finset.mem_sdiff, mem_img_iff] at hs; obtain ⟨⟨x, hx, rfl⟩, hnotF⟩ := hs
      rw [Finset.mem_sdiff, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hxold
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.2 ⟨mem_img_iff.2 ⟨x, Finset.mem_sdiff.2 ⟨hxold, hx.2⟩, rfl⟩, hnotF⟩)
    have hcandCardLe : cand'.card ≤ cand.card + 1 :=
      le_trans (Finset.card_le_card hcandIns) (Finset.card_insert_le _ _)
    have h2_1' : Q' ⊆ cand' := by
      dsimp only [Q']; split_ifs; exact Finset.Subset.rfl; exact Finset.Subset.trans hinv.h2_1 hcandSub
    have h2_2 : st.Q ⊆ Q' := by
      dsimp only [Q']; split_ifs; exact Finset.Subset.trans hinv.h2_1 hcandSub; exact Finset.Subset.rfl
    have h2_5' : Q'.card ≤ f := by dsimp only [Q']; split_ifs with hle; exact hle; exact hinv.h2_5
    have h2_9' : f ≤ cand'.card → f ≤ Q'.card := fun hge => by
      by_cases hprev : f ≤ cand.card
      · exact le_trans (hinv.h2_9 hprev) (Finset.card_le_card h2_2)
      · have hcandEq : cand'.card = f := by omega
        dsimp only [Q']; simp [hcandEq]
    have h2_10' : cand'.card < f → img A.δ st.rr \ F = ∅ := fun hlt =>
      hinv.h2_10 (lt_of_le_of_lt (Finset.card_le_card hcandSub) hlt)
    have h2_11' : Disjoint (Q' ∪ (img A.δ (insert b (covRegs st.cfg) \ cov₀) ∩ (F \ (F ∩ img A.δ st.rr))))
        (img A.δ st.rr) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2; rcases Finset.mem_union.1 hs1 with hsQ | hsM
      · by_cases hsOld : s ∈ st.Q
        · exact Finset.disjoint_left.1 hinv.h2_11 (Finset.mem_union_left _ hsOld) hs2
        · have hle' : cand'.card ≤ f := by by_contra hgt; simp only [Q', hgt, ↓reduceIte] at hsQ; exact hsOld hsQ
          have hQlt : st.Q.card < f := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h2_2, fun heq => hsOld (heq ▸ hsQ)⟩); omega
          have hcandLt : cand.card < f := by by_contra hge; have := hinv.h2_9 (Nat.le_of_not_lt hge); omega
          have hmem : s ∈ img A.δ st.rr \ F := Finset.mem_sdiff.2 ⟨hs2, (Finset.mem_sdiff.1 (h2_1' hsQ)).2⟩
          rw [hinv.h2_10 hcandLt] at hmem; exact Finset.notMem_empty s hmem
      · rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_inter] at hsM; exact hsM.2.2 ⟨hsM.2.1, hs2⟩
    refine ⟨{
      hexec := by rw [execTrace_append, hinv.hexec]; simp [execTrace, hst]
      hnoServerCrash := hinv.hnoServerCrash, hnoClientCrash := hinv.hnoClientCrash, hwf := hwf'
      hunlin := fun q hq => by
        rcases List.mem_append.1 hq with hq | hq; exact hinv.hunlin q hq
        simp only [List.mem_singleton] at hq; subst hq; rfl
      hcov0_pending := fun q hq hwr => List.mem_append_left _ (hinv.hcov0_pending q hq hwr)
      hnew_write := fun q hq hwr => by
        rcases List.mem_append.1 hq with hq | hq
        · rcases hinv.hnew_write q hq hwr with h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, Finset.mem_insert_of_mem h3⟩
        · simp only [List.mem_singleton] at hq; subst hq; exact Or.inr ⟨rfl, Finset.mem_insert_self _ _⟩
      hrr_sub := Finset.Subset.trans hinv.hrr_sub
        (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) Finset.Subset.rfl)
      hmem_eq := hinv.hmem_eq
      hQ_eq_of_le := fun hle => by simp only [covI, hcovEq, nextQ] at hle ⊢; simp [hle]
      h2_1 := by simpa [covI, hcovEq, nextQ, Q', cand'] using h2_1'
      h2_4 := by
        simpa [fI, nextQ, hcovEq, Q', cand'] using
          le_trans hinv.h2_4 (Nat.add_le_add_right (Finset.card_le_card h2_2) 1)
      h2_5 := by simpa [nextQ, hcovEq, Q', cand'] using h2_5'
      h2_6 := hinv.h2_6
      h2_8 := le_trans
        (Finset.card_le_card (fun _ hs => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hs).2).1))
        (le_of_eq hbase.hFcard)
      h2_9 := by simpa [covI, hcovEq, nextQ, Q', cand'] using h2_9'
      h2_10 := by simpa [covI, hcovEq, cand'] using h2_10'
      h2_11 := by simpa [mI, fI, covI, hcovEq, nextQ, Q', cand'] using h2_11' },
      by simpa [nextQ, hcovEq, Q', cand'] using h2_2, Finset.Subset.rfl, fun _ => by
        simp only [mI, fI, covI, hcovEq]
        exact Finset.inter_subset_inter (img_mono A.δ hcovSub) Finset.Subset.rfl⟩
  | respondWrite p v cfg' hp hwr hnotblk hex =>
    have hwf' := execTrace_preserves_pendingWellFormed hinv.hwf hex
    have heq := execTrace_pair_eq hinv.hwf hp (hinv.hunlin p hp) hex
    have hpWrite : isWriteOp p.op = true := by simp [hwr, isWriteOp]
    have hpNotC0 : p.id.1 ∉ C₀ := fun hc => hnotblk ⟨hpWrite, Or.inl hc⟩
    have hpNotQG : A.δ p.reg ∉ st.Q ∪ gI F cov₀ st := fun h => hnotblk ⟨hpWrite, Or.inr h⟩
    have hpNotQ : A.δ p.reg ∉ st.Q := fun h => hpNotQG (Finset.mem_union_left _ h)
    have hpNotG : A.δ p.reg ∉ gI F cov₀ st := fun h => hpNotQG (Finset.mem_union_right _ h)
    have hcovSub : covRegs cfg' ⊆ covRegs st.cfg := fun x hx => by
      rw [heq, mem_covRegs_iff] at hx; rw [mem_covRegs_iff]
      obtain ⟨q, hq, rfl, hqw⟩ := hx; exact ⟨q, ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1, rfl, hqw⟩
    have hcovDiff : ∀ x ∈ covRegs st.cfg, x ∉ covRegs cfg' → x = p.reg := fun x hx hnotx => by
      obtain ⟨q, hq, rfl, hqw⟩ := (mem_covRegs_iff st.cfg x).1 hx
      by_contra hne; apply hnotx; rw [heq, mem_covRegs_iff]
      refine ⟨q, (mem_erasePending_iff hinv.hwf.1 q).2 ⟨hq, fun hid => ?_⟩, rfl, hqw⟩
      have hf1 := find?_pending_eq_some_of_mem hinv.hwf.1 hq; have hf2 := find?_pending_eq_some_of_mem hinv.hwf.1 hp
      rw [hid] at hf1; rw [hf1] at hf2; cases Option.some.inj hf2; exact hne rfl
    have hQsubCand' : st.Q ⊆ img A.δ (covRegs cfg' \ cov₀) \ F := fun s hsQ => by
      have hsOld := hinv.h2_1 hsQ; rw [Finset.mem_sdiff, mem_img_iff] at hsOld ⊢
      obtain ⟨⟨x, hx, rfl⟩, hnotF⟩ := hsOld; rw [covI, Finset.mem_sdiff] at hx
      refine ⟨⟨x, Finset.mem_sdiff.2 ⟨?_, hx.2⟩, rfl⟩, hnotF⟩
      by_contra hnotx; have hxp := hcovDiff x hx.1 hnotx; subst hxp; exact hpNotQ hsQ
    let cand := img A.δ (covRegs st.cfg \ cov₀) \ F
    let cand' := img A.δ (covRegs cfg' \ cov₀) \ F
    let Q' := if cand'.card ≤ f then cand' else st.Q
    let rr' := if p.reg ∈ cov₀ then st.rr else insert p.reg st.rr
    have hcand'Sub : cand' ⊆ cand :=
      Finset.sdiff_subset_sdiff (img_mono A.δ (Finset.sdiff_subset_sdiff hcovSub Finset.Subset.rfl)) Finset.Subset.rfl
    have h2_1' : Q' ⊆ cand' := by dsimp only [Q']; split_ifs; exact Finset.Subset.rfl; exact hQsubCand'
    have h2_2 : st.Q ⊆ Q' := by dsimp only [Q']; split_ifs; exact hQsubCand'; exact Finset.Subset.rfl
    have h2_3 : fI F st ⊆ F ∩ img A.δ rr' := Finset.inter_subset_inter Finset.Subset.rfl
      (img_mono A.δ (by dsimp only [rr']; split_ifs; exact Finset.Subset.rfl; exact Finset.subset_insert _ _))
    have h2_5' : Q'.card ≤ f := by dsimp only [Q']; split_ifs with hle; exact hle; exact hinv.h2_5
    have h2_6' : (F ∩ img A.δ rr').card ≤ f + 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hbase.hFcard)
    have h2_4' : (F ∩ img A.δ rr').card ≤ Q'.card + 1 := by
      by_cases hmem0 : p.reg ∈ cov₀
      · rw [show rr' = st.rr by simp [rr', hmem0]]
        exact le_trans hinv.h2_4 (Nat.add_le_add_right (Finset.card_le_card h2_2) 1)
      · have hrrEq : rr' = insert p.reg st.rr := by simp [rr', hmem0]
        by_cases hnewS : A.δ p.reg ∈ F \ fI F st
        · have hpM : A.δ p.reg ∈ mI F cov₀ st := Finset.mem_inter.2 ⟨mem_img_iff.2 ⟨p.reg,
            Finset.mem_sdiff.2 ⟨(mem_covRegs_iff st.cfg p.reg).2 ⟨p, hp, rfl, hpWrite⟩, hmem0⟩, rfl⟩, hnewS⟩
          have hFLeQ : (fI F st).card ≤ st.Q.card := by
            by_contra hgt; have hlt : st.Q.card < (fI F st).card := Nat.lt_of_not_ge hgt
            exact hpNotG ((by simp [gI, hlt] : gI F cov₀ st = mI F cov₀ st) ▸ hpM)
          have hF'Sub : F ∩ img A.δ rr' ⊆ insert (A.δ p.reg) (fI F st) := fun s hs => by
            rw [hrrEq, img_insert, Finset.mem_inter, Finset.mem_insert] at hs
            rcases hs.2 with rfl | hso
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hs.1, hso⟩)
          have h1 := le_trans (Finset.card_le_card hF'Sub) (Finset.card_insert_le _ _)
          have h2 := Finset.card_le_card h2_2; omega
        · have hF'Sub : F ∩ img A.δ rr' ⊆ fI F st := fun s hs => by
            rw [hrrEq, img_insert, Finset.mem_inter, Finset.mem_insert] at hs
            rcases hs.2 with rfl | hso
            · by_contra hnot; exact hnewS (Finset.mem_sdiff.2 ⟨hs.1, hnot⟩)
            · exact Finset.mem_inter.2 ⟨hs.1, hso⟩
          exact le_trans (Finset.card_le_card hF'Sub)
            (le_trans hinv.h2_4 (Nat.add_le_add_right (Finset.card_le_card h2_2) 1))
    have h2_9' : f ≤ cand'.card → f ≤ Q'.card := fun hge =>
      le_trans (hinv.h2_9 (le_trans hge (Finset.card_le_card hcand'Sub))) (Finset.card_le_card h2_2)
    have h2_10' : cand'.card < f → img A.δ rr' \ F = ∅ := fun hlt => by
      have hprev : cand.card < f := by
        by_contra hge; have hQf := hinv.h2_9 (Nat.le_of_not_lt hge)
        have hQ'f := le_trans hQf (Finset.card_le_card h2_2); have hle := Finset.card_le_card h2_1'; omega
      have hrrOld := hinv.h2_10 hprev; have hQeq := hinv.hQ_eq_of_le (le_of_lt hprev)
      by_cases hmem0 : p.reg ∈ cov₀
      · simp [rr', hmem0, hrrOld]
      · simp only [rr', hmem0, ↓reduceIte, img_insert]; ext s
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
        intro hs hsNotF; rcases hs with rfl | hsOld
        · have hpInCand : A.δ p.reg ∈ img A.δ (covI (covRegs cfg₀) st) \ F := Finset.mem_sdiff.2
            ⟨mem_img_iff.2 ⟨p.reg, Finset.mem_sdiff.2
              ⟨(mem_covRegs_iff st.cfg p.reg).2 ⟨p, hp, rfl, hpWrite⟩, hmem0⟩, rfl⟩, hsNotF⟩
          rw [← hQeq] at hpInCand; exact hpNotQ hpInCand
        · have hmem : s ∈ img A.δ st.rr \ F := Finset.mem_sdiff.2 ⟨hsOld, hsNotF⟩
          rw [hrrOld] at hmem; exact Finset.notMem_empty s hmem
    have h2_11' : Disjoint (Q' ∪ (img A.δ (covRegs cfg' \ cov₀) ∩ (F \ (F ∩ img A.δ rr')))) (img A.δ rr') := by
      rw [Finset.disjoint_left]; intro s hs1 hs2; rcases Finset.mem_union.1 hs1 with hsQ | hsM
      · have hsOldQ' : s ∈ st.Q := by
          by_cases hle' : cand'.card ≤ f
          · rw [show Q' = cand' by simp [Q', hle']] at hsQ
            by_cases hprev : f ≤ cand.card
            · have hQf := hinv.h2_9 hprev
              have hle'0 : (img A.δ (covRegs cfg' \ cov₀) \ F).card ≤ f := hle'
              exact (Finset.eq_of_subset_of_card_le hQsubCand' (by omega)).symm ▸ hsQ
            · rw [hinv.hQ_eq_of_le (le_of_lt (Nat.lt_of_not_ge hprev))]; exact hcand'Sub hsQ
          · simp only [Q', hle', ↓reduceIte] at hsQ; exact hsQ
        by_cases hmem0 : p.reg ∈ cov₀
        · simp only [rr', hmem0, ↓reduceIte] at hs2
          exact Finset.disjoint_left.1 hinv.h2_11 (Finset.mem_union_left _ hsOldQ') hs2
        · simp only [rr', hmem0, ↓reduceIte, img_insert, Finset.mem_insert] at hs2
          rcases hs2 with rfl | hsOldRr
          · exact hpNotQ hsOldQ'
          · exact Finset.disjoint_left.1 hinv.h2_11 (Finset.mem_union_left _ hsOldQ') hsOldRr
      · rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_inter] at hsM; exact hsM.2.2 ⟨hsM.2.1, hs2⟩
    have h2_7 : fI F st = F ∩ img A.δ rr' → mI F cov₀ st ⊆ img A.δ (covRegs cfg' \ cov₀) ∩ (F \ (F ∩ img A.δ rr')) := by
      intro hFeq s hs; rw [← hFeq]; rw [mI, Finset.mem_inter] at hs; rw [Finset.mem_inter]; refine ⟨?_, hs.2⟩
      obtain ⟨x, hx, rfl⟩ := mem_img_iff.1 hs.1; rw [covI, Finset.mem_sdiff] at hx
      refine mem_img_iff.2 ⟨x, Finset.mem_sdiff.2 ⟨?_, hx.2⟩, rfl⟩
      by_contra hnotx; have hxp := hcovDiff x hx.1 hnotx; subst hxp
      have hpF' : A.δ p.reg ∈ F ∩ img A.δ rr' :=
        Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hs.2).1, mem_img_iff.2 ⟨p.reg, by simp [rr', hx.2], rfl⟩⟩
      rw [← hFeq] at hpF'; exact (Finset.mem_sdiff.1 hs.2).2 hpF'
    exact ⟨{
      hexec := by rw [execTrace_append, hinv.hexec]; exact hex
      hnoServerCrash := by rw [heq]; exact hinv.hnoServerCrash
      hnoClientCrash := by rw [heq]; exact hinv.hnoClientCrash, hwf := hwf'
      hunlin := fun q hq => by rw [heq] at hq; exact hinv.hunlin q ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1
      hcov0_pending := fun q hq hqw => by
        rw [heq, mem_erasePending_iff hinv.hwf.1]; have hq' := hinv.hcov0_pending q hq hqw
        refine ⟨hq', fun hid => ?_⟩
        have hf1 := find?_pending_eq_some_of_mem hinv.hwf.1 hq'; have hf2 := find?_pending_eq_some_of_mem hinv.hwf.1 hp
        rw [hid] at hf1; rw [hf1] at hf2; cases Option.some.inj hf2; exact hpNotC0 (hbase.hpendingC0 p hq hqw)
      hnew_write := fun q hq hqw => by
        rw [heq] at hq; exact hinv.hnew_write q ((mem_erasePending_iff hinv.hwf.1 q).1 hq).1 hqw
      hrr_sub := by
        dsimp only [rr']; split_ifs with hmem0; exact hinv.hrr_sub
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hxold
        · rcases hinv.hnew_write p hp hpWrite with hp0 | ⟨_, hpTr⟩
          · exact False.elim (hpNotC0 (hbase.hpendingC0 p hp0 hpWrite))
          · exact Finset.mem_sdiff.2 ⟨hpTr, hmem0⟩
        · exact hinv.hrr_sub hxold
      hmem_eq := fun b hb1 hb2 => by
        rw [heq]; have hne : b ≠ p.reg := fun hbp => by subst hbp; exact hb2 (by simp [hb1])
        simp only [Function.update_of_ne hne]
        exact hinv.hmem_eq b hb1
          (fun h => hb2 (by dsimp only [rr']; split_ifs; exact h; exact Finset.mem_insert_of_mem h))
      hQ_eq_of_le := fun hle => by simp only [covI, nextQ] at hle ⊢; simp [hle]
      h2_1 := by simpa [covI, nextQ, Q', cand'] using h2_1'
      h2_4 := by simpa [fI, nextQ, Q', cand', rr'] using h2_4'
      h2_5 := by simpa [nextQ, Q', cand'] using h2_5'
      h2_6 := by simpa [fI, rr'] using h2_6'
      h2_8 := le_trans
        (Finset.card_le_card (fun _ hs => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hs).2).1))
        (le_of_eq hbase.hFcard)
      h2_9 := by simpa [covI, nextQ, Q', cand'] using h2_9'
      h2_10 := by simpa [covI, cand', rr'] using h2_10'
      h2_11 := by simpa [mI, fI, covI, nextQ, Q', cand', rr'] using h2_11' },
      by simpa [nextQ, Q', cand'] using h2_2, by simpa [fI, rr'] using h2_3, by simpa [mI, fI, covI, rr'] using h2_7⟩

/-- **Lemma 2 (Multi-Step Closure):** Along any `AdExec` from `st₁` to `st₂` (where `st₁`
satisfies `AdInv`), `st₂` satisfies `AdInv`, `Q_i(st₁) ⊆ Q_i(st₂)`, `F_i(st₁) ⊆ F_i(st₂)`, and
if `F_i(st₁) = F_i(st₂)` then `M_i(st₁) ⊆ M_i(st₂)`. -/
theorem lemma2_exec {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {ci : Fin k} {cfg₀ : Cfg A} {st₁ st₂ : AdState A} (hbase : AdBaseInv F f C₀ ci cfg₀)
    (hinv₁ : AdInv F f C₀ ci cfg₀ st₁) (hex : AdExec F f C₀ (covRegs cfg₀) ci st₁ st₂) :
    AdInv F f C₀ ci cfg₀ st₂ ∧ st₁.Q ⊆ st₂.Q ∧ fI F st₁ ⊆ fI F st₂ ∧
    (fI F st₁ = fI F st₂ → mI F (covRegs cfg₀) st₁ ⊆ mI F (covRegs cfg₀) st₂) := by
  induction hex with
  | refl => exact ⟨hinv₁, Finset.Subset.rfl, Finset.Subset.rfl, fun _ => Finset.Subset.rfl⟩
  | @tail stMid stEnd _ hstep ih =>
    obtain ⟨hinvM, hQM, hFM, hMM⟩ := ih; obtain ⟨hinvE, hQE, hFE, hME⟩ := lemma2_step hbase hinvM hstep rfl
    refine ⟨hinvE, Finset.Subset.trans hQM hQE, Finset.Subset.trans hFM hFE, fun hFeq => ?_⟩
    have hFM_eq : fI F st₁ = fI F stMid := Finset.Subset.antisymm hFM (hFeq ▸ hFE)
    exact Finset.Subset.trans (hMM hFM_eq) (hME (hFM_eq.symm.trans hFeq))

/-- Helper: `cov₀ ⊆ covRegs st.cfg` and `covI cov₀ st ⊆ st.tr \ cov₀` for every `AdInv` state. -/
theorem adInv_cov_facts {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ} {C₀ : Finset (Client k)}
    {ci : Fin k} {cfg₀ : Cfg A} {st : AdState A} (hinv : AdInv F f C₀ ci cfg₀ st) :
    covRegs cfg₀ ⊆ covRegs st.cfg ∧ covI (covRegs cfg₀) st ⊆ st.tr \ covRegs cfg₀ := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [mem_covRegs_iff] at hb ⊢; obtain ⟨p, hp, rfl, hwr⟩ := hb; exact ⟨p, hinv.hcov0_pending p hp hwr, rfl, hwr⟩
  · rw [covI, Finset.mem_sdiff, mem_covRegs_iff] at hb; obtain ⟨⟨p, hp, rfl, hwr⟩, hbNot0⟩ := hb
    rcases hinv.hnew_write p hp hwr with hp0 | ⟨_, hpTr⟩
    · exact False.elim (hbNot0 ((mem_covRegs_iff cfg₀ p.reg).2 ⟨p, hp0, rfl, hwr⟩))
    · exact Finset.mem_sdiff.2 ⟨hpTr, hbNot0⟩

/-- Stability predicate for `Q_i`, `F_i`, and `M_i` after `Ad_i`-state `st`. -/
def IsStableAfter {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} (F : Finset S) (f : ℕ) (C₀ : Finset (Client k))
    (cov₀ : Finset B) (ci : Fin k) (st : AdState A) : Prop :=
  ∀ st', AdExec F f C₀ cov₀ ci st st' → st'.Q = st.Q ∧ fI F st' = fI F st ∧ mI F cov₀ st' = mI F cov₀ st

/-- **Corollary 1:** From any `AdInv` state `st`, there exists an `Ad_i`-extension `st*` after
which `Q_i`, `F_i`, and `M_i` are all simultaneously stable. -/
theorem corollary1_stable_exists {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S]
    [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState} {F : Finset S} {f : ℕ}
    {C₀ : Finset (Client k)} {ci : Fin k} {cfg₀ : Cfg A} {st : AdState A}
    (hbase : AdBaseInv F f C₀ ci cfg₀) (hinv : AdInv F f C₀ ci cfg₀ st) :
    ∃ stStar : AdState A, AdExec F f C₀ (covRegs cfg₀) ci st stStar ∧
      IsStableAfter F f C₀ (covRegs cfg₀) ci stStar := by
  have hstab : ∀ (P : AdState A → Prop) (g : AdState A → Finset S) (Bnd : ℕ),
      (∀ s s', P s → AdExec F f C₀ (covRegs cfg₀) ci s s' → P s' ∧ g s ⊆ g s' ∧ (g s').card ≤ Bnd) →
      ∀ d s, P s → Bnd - (g s).card ≤ d →
        ∃ s1, AdExec F f C₀ (covRegs cfg₀) ci s s1 ∧ P s1 ∧
          ∀ s', AdExec F f C₀ (covRegs cfg₀) ci s1 s' → g s' = g s1 := by
    intro P g Bnd hstep d; induction d with
    | zero =>
      intro s hs hd; refine ⟨s, AdExec.refl s, hs, fun s' hex => ?_⟩
      obtain ⟨_, hsub, hle⟩ := hstep s s' hs hex; exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    | succ d ih =>
      intro s hs hd; by_cases hnow : ∀ s', AdExec F f C₀ (covRegs cfg₀) ci s s' → g s' = g s
      · exact ⟨s, AdExec.refl s, hs, hnow⟩
      · push Not at hnow; obtain ⟨sNext, hexNext, hne⟩ := hnow
        obtain ⟨hsNext, hsub, hle⟩ := hstep s sNext hs hexNext
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne⟩)
        obtain ⟨s1, hex1, hs1, hst1⟩ := ih sNext hsNext (by omega)
        exact ⟨s1, AdExec.trans hexNext hex1, hs1, hst1⟩
  obtain ⟨s1, hex1, hs1, hQ1⟩ := hstab (AdInv F f C₀ ci cfg₀) AdState.Q f
    (fun s s' hs hex => let r := lemma2_exec hbase hs hex; ⟨r.1, r.2.1, r.1.h2_5⟩) f st hinv (Nat.sub_le _ _)
  obtain ⟨s2, hex2, hs2, hF2⟩ := hstab (AdInv F f C₀ ci cfg₀) (fI F) (f + 1)
    (fun s s' hs hex => let r := lemma2_exec hbase hs hex; ⟨r.1, r.2.2.1, r.1.h2_6⟩) (f + 1) s1 hs1 (Nat.sub_le _ _)
  obtain ⟨s3, hex3, _, hM3⟩ := hstab
    (fun s => AdInv F f C₀ ci cfg₀ s ∧ ∀ s', AdExec F f C₀ (covRegs cfg₀) ci s s' → fI F s' = fI F s)
    (mI F (covRegs cfg₀)) (f + 1)
    (fun s s' ⟨hs, hFst⟩ hex => let r := lemma2_exec hbase hs hex
      ⟨⟨r.1, fun s'' hx => (hFst s'' (AdExec.trans hex hx)).trans (hFst s' hex).symm⟩,
        r.2.2.2 (hFst s' hex).symm, r.1.h2_8⟩) (f + 1) s2 ⟨hs2, hF2⟩ (Nat.sub_le _ _)
  exact ⟨s3, AdExec.trans hex1 (AdExec.trans hex2 hex3), fun s' hex' =>
    ⟨(hQ1 s' (AdExec.trans hex2 (AdExec.trans hex3 hex'))).trans (hQ1 s3 (AdExec.trans hex2 hex3)).symm,
     (hF2 s' (AdExec.trans hex3 hex')).trans (hF2 s3 hex3).symm, hM3 s' hex'⟩⟩

/-! ## Section 6: Generic `HLLog` Well-Formedness Across Any Valid Run -/

/-- Generic `HLLog` well-formedness invariant for any `FaultProneAlg`: step bounds, write/read
active-op correspondence, and uniqueness of incomplete high-level operations per client. -/
structure HLLogWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    {A : FaultProneAlg k S B Val RegVal LState} (cfg : Cfg A) (log : HLLog k Val) : Prop where
  hwriteBounds : ∀ w ∈ log.writes, 1 ≤ w.iv.startCfg ∧ w.iv.startCfg ≤ log.stepIdx ∧
    ∀ e, w.iv.endCfg = some e → e ≤ log.stepIdx
  hreadBounds : ∀ r ∈ log.reads, 1 ≤ r.iv.startCfg ∧ r.iv.startCfg ≤ log.stepIdx ∧
    ∀ e, r.iv.endCfg = some e → e ≤ log.stepIdx
  hwriteActive : ∀ i : Fin k,
    (∀ v, cfg.activeOp (.writer i) = some (.write v) →
      ∃ idx : Fin log.writes.length, (log.writes[idx]).writer = i ∧
        (log.writes[idx]).val = v ∧ (log.writes[idx]).iv.endCfg = none ∧
        ∀ idx' : Fin log.writes.length, (log.writes[idx']).writer = i →
          (log.writes[idx']).iv.endCfg = none → idx' = idx) ∧
    ((∀ v, cfg.activeOp (.writer i) ≠ some (.write v)) →
      ∀ w ∈ log.writes, w.writer = i → w.iv.endCfg.isSome)
  hreadActive : ∀ c : Client k,
    (cfg.activeOp c = some .read →
      ∃ idx : Fin log.reads.length, (log.reads[idx]).client = c ∧
        (log.reads[idx]).iv.endCfg = none ∧
        ∀ idx' : Fin log.reads.length, (log.reads[idx']).client = c →
          (log.reads[idx']).iv.endCfg = none → idx' = idx) ∧
    (cfg.activeOp c ≠ some .read → ∀ r ∈ log.reads, r.client = c → r.iv.endCfg.isSome)
  hreaderNoWrite : ∀ r : ℕ, ∀ v, cfg.activeOp (.reader r) ≠ some (.write v)

/-- `finishLastWrite` updates the unique incomplete write of `i` at `idx` and fixes all others. -/
theorem finishLastWrite_eq_set {k : ℕ} {Val : Type} {ws : List (HLWriteOp k Val)}
    {i : Fin k} {t : ℕ} {idx : Fin ws.length}
    (hi : (ws[idx]).writer = i) (hnone : (ws[idx]).iv.endCfg = none) (hle : (ws[idx]).iv.startCfg ≤ t)
    (huniq : ∀ idx' : Fin ws.length, (ws[idx']).writer = i → (ws[idx']).iv.endCfg = none → idx' = idx) :
    ∃ hlen : (finishLastWrite i t ws).length = ws.length,
    ∀ j : Fin ws.length, (finishLastWrite i t ws)[j.val]'(by rw [hlen]; exact j.isLt) =
      if j = idx then ⟨(ws[idx]).writer, (ws[idx]).val,
        ⟨(ws[idx]).iv.startCfg, some t, fun _ he => by cases he; exact hle⟩⟩ else ws[j] := by
  induction ws with
  | nil => exact Fin.elim0 idx
  | cons a rest ih =>
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hi hnone hle
      have hc : a.writer = i ∧ a.iv.endCfg.isNone ∧ a.iv.startCfg ≤ t := ⟨hi, by rw [hnone]; rfl, hle⟩
      rw [show finishLastWrite i t (a :: rest) = ⟨a.writer, a.val,
        ⟨a.iv.startCfg, some t, fun _ he => by cases he; exact hle⟩⟩ :: rest by simp [finishLastWrite, hc]]
      exact ⟨rfl, fun j => by cases j using Fin.cases <;> simp⟩
    | succ idx' =>
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at hi hnone hle
      have hnot : ¬ (a.writer = i ∧ a.iv.endCfg.isNone ∧ a.iv.startCfg ≤ t) := fun ⟨haw, han, _⟩ =>
        Fin.succ_ne_zero idx' (huniq 0 haw (by cases hE : a.iv.endCfg <;> simp [hE] at han ⊢)).symm
      rw [show finishLastWrite i t (a :: rest) = a :: finishLastWrite i t rest by
        simp only [finishLastWrite, hnot, ↓reduceDIte]]
      obtain ⟨hlen, hget⟩ := ih hi hnone hle (fun j' h1 h2 => Fin.succ_inj.1 (huniq j'.succ h1 h2))
      refine ⟨by simp [hlen], fun j => ?_⟩
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero idx').symm]
      | succ j' => simp only [Fin.val_succ, List.getElem_cons_succ, Fin.succ_inj]; exact hget j'

/-- `finishLastRead` updates the unique incomplete read of `c` at `idx` and fixes all others. -/
theorem finishLastRead_eq_set {k : ℕ} {Val : Type} {rs : List (HLReadOp k Val)}
    {c : Client k} {v : Val} {t : ℕ} {idx : Fin rs.length}
    (hc : (rs[idx]).client = c) (hnone : (rs[idx]).iv.endCfg = none) (hle : (rs[idx]).iv.startCfg ≤ t)
    (huniq : ∀ idx' : Fin rs.length, (rs[idx']).client = c → (rs[idx']).iv.endCfg = none → idx' = idx) :
    ∃ hlen : (finishLastRead c v t rs).length = rs.length,
    ∀ j : Fin rs.length, (finishLastRead c v t rs)[j.val]'(by rw [hlen]; exact j.isLt) =
      if j = idx then ⟨(rs[idx]).client, some v,
        ⟨(rs[idx]).iv.startCfg, some t, fun _ he => by cases he; exact hle⟩⟩ else rs[j] := by
  induction rs with
  | nil => exact Fin.elim0 idx
  | cons a rest ih =>
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hc hnone hle
      have hcond : a.client = c ∧ a.iv.endCfg.isNone ∧ a.iv.startCfg ≤ t := ⟨hc, by rw [hnone]; rfl, hle⟩
      rw [show finishLastRead c v t (a :: rest) = ⟨a.client, some v,
        ⟨a.iv.startCfg, some t, fun _ he => by cases he; exact hle⟩⟩ :: rest by simp [finishLastRead, hcond]]
      exact ⟨rfl, fun j => by cases j using Fin.cases <;> simp⟩
    | succ idx' =>
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at hc hnone hle
      have hnot : ¬ (a.client = c ∧ a.iv.endCfg.isNone ∧ a.iv.startCfg ≤ t) := fun ⟨hac, han, _⟩ =>
        Fin.succ_ne_zero idx' (huniq 0 hac (by cases hE : a.iv.endCfg <;> simp [hE] at han ⊢)).symm
      rw [show finishLastRead c v t (a :: rest) = a :: finishLastRead c v t rest by
        simp only [finishLastRead, hnot, ↓reduceDIte]]
      obtain ⟨hlen, hget⟩ := ih hc hnone hle (fun j' h1 h2 => Fin.succ_inj.1 (huniq j'.succ h1 h2))
      refine ⟨by simp [hlen], fun j => ?_⟩
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero idx').symm]
      | succ j' => simp only [Fin.val_succ, List.getElem_cons_succ, Fin.succ_inj]; exact hget j'

/-- Helper: list-append uniqueness for `invokeWrite`/`invokeRead`. -/
private theorem hlLog_append_active_iff {α ι : Type} [DecidableEq ι]
    {xs : List α} {owner : α → ι} {endOf : α → Option ℕ} {a : α} {i : ι}
    (hallI : ∀ x ∈ xs, owner x = i → (endOf x).isSome)
    (haOwn : owner a = i) :
    (∃ idx : Fin (xs ++ [a]).length, (xs ++ [a])[idx] = a ∧
      ∀ idx' : Fin (xs ++ [a]).length, owner ((xs ++ [a])[idx']) = i →
        endOf ((xs ++ [a])[idx']) = none → idx' = idx) ∧
    (∀ j ≠ i,
      (∀ idx : Fin xs.length, owner (xs[idx]) = j → endOf (xs[idx]) = none →
        (∀ idx' : Fin xs.length, owner (xs[idx']) = j → endOf (xs[idx']) = none → idx' = idx) →
        ∃ idx2 : Fin (xs ++ [a]).length, (xs ++ [a])[idx2] = xs[idx] ∧
          ∀ idx' : Fin (xs ++ [a]).length, owner ((xs ++ [a])[idx']) = j →
            endOf ((xs ++ [a])[idx']) = none → idx' = idx2) ∧
      ((∀ x ∈ xs, owner x = j → (endOf x).isSome) →
        ∀ x ∈ xs ++ [a], owner x = j → (endOf x).isSome)) := by
  refine ⟨⟨⟨xs.length, by simp⟩, by simp, fun idx' h1 h2 => ?_⟩,
    fun j hji => ⟨fun idx _ _ h4 => ?_, fun hnot x hx hxj => ?_⟩⟩
  · have hltA := idx'.isLt; simp only [List.length_append, List.length_singleton] at hltA
    simp only [Fin.getElem_fin] at h1 h2
    by_cases hlt : idx'.val < xs.length
    · rw [List.getElem_append_left hlt] at h1 h2
      have hs := hallI _ (List.getElem_mem hlt) h1; simp [h2] at hs
    · exact Fin.ext (by show idx'.val = xs.length; omega)
  · refine ⟨⟨idx.val, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt idx.isLt⟩,
      List.getElem_append_left idx.isLt, fun idx' hj' hn' => ?_⟩
    have hltA := idx'.isLt; simp only [List.length_append, List.length_singleton] at hltA
    simp only [Fin.getElem_fin] at hj' hn'
    by_cases hlt : idx'.val < xs.length
    · rw [List.getElem_append_left hlt] at hj' hn'
      exact Fin.ext (by simpa using congrArg Fin.val (h4 ⟨idx'.val, hlt⟩ hj' hn'))
    · have heq : idx'.val = xs.length := by omega
      rw [List.getElem_append_right (by omega)] at hj'
      simp only [heq, Nat.sub_self, List.getElem_cons_zero, haOwn] at hj'
      exact False.elim (hji hj'.symm)
  · rcases List.mem_append.1 hx with hx | hx
    · exact hnot x hx hxj
    · simp only [List.mem_singleton] at hx; subst hx; exact False.elim (hji (hxj.symm.trans haOwn))

/-- Helper: list-update uniqueness for `returnWrite`/`returnRead`. -/
private theorem hlLog_finish_active_iff {α ι : Type} [DecidableEq ι]
    {xs ys : List α} {owner : α → ι} {endOf : α → Option ℕ} {i : ι} {idx : Fin xs.length} {upd : α}
    (hlen : ys.length = xs.length)
    (hget : ∀ j : Fin xs.length, ys[j.val]'(by rw [hlen]; exact j.isLt) = if j = idx then upd else xs[j])
    (hidxOwn : owner (xs[idx]) = i)
    (hidxU : ∀ idx' : Fin xs.length, owner (xs[idx']) = i → endOf (xs[idx']) = none → idx' = idx)
    (hupdEnd : (endOf upd).isSome) :
    (∀ y ∈ ys, owner y = i → (endOf y).isSome) ∧
    (∀ j ≠ i,
      (∀ idx2 : Fin xs.length, owner (xs[idx2]) = j → endOf (xs[idx2]) = none →
        (∀ idx' : Fin xs.length, owner (xs[idx']) = j → endOf (xs[idx']) = none → idx' = idx2) →
        ∃ idx3 : Fin ys.length, ys[idx3] = xs[idx2] ∧
          ∀ idx' : Fin ys.length, owner (ys[idx']) = j →
            endOf (ys[idx']) = none → idx' = idx3) ∧
      ((∀ x ∈ xs, owner x = j → (endOf x).isSome) →
        ∀ y ∈ ys, owner y = j → (endOf y).isSome)) := by
  refine ⟨fun y hy hyi => ?_, fun j hji => ⟨fun idx2 h1 _ h4 => ?_, fun hnot y hy hyj => ?_⟩⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hy; have hm' : m < xs.length := by omega
    rw [hget ⟨m, hm'⟩] at hyi ⊢; split_ifs at hyi ⊢ with hmeq
    · exact hupdEnd
    · cases hE : endOf (xs[m]'hm') with
      | some _ => rfl
      | none => exact False.elim (hmeq (hidxU ⟨m, hm'⟩ hyi hE))
  · refine ⟨⟨idx2.val, by omega⟩, ?_, fun m hmO hmN => ?_⟩
    · simp only [Fin.getElem_fin]
      rw [hget idx2, ite_eq_right (fun h => hji (by rw [← h1, h, hidxOwn]))]; rfl
    · have hm' : m.val < xs.length := by omega
      simp only [Fin.getElem_fin] at hmO hmN
      rw [hget ⟨m.val, hm'⟩] at hmO hmN; split_ifs at hmO hmN
      · simp [hmN] at hupdEnd
      · exact Fin.ext (by simpa using congrArg Fin.val (h4 ⟨m.val, hm'⟩ hmO hmN))
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hy; have hm' : m < xs.length := by omega
    rw [hget ⟨m, hm'⟩] at hyj ⊢; split_ifs at hyj ⊢
    · exact hupdEnd
    · exact hnot _ (List.getElem_mem hm') hyj

/-- Single-step preservation of `HLLogWellFormed` under `stepCfg`. -/
theorem stepCfg_preserves_hlLogWellFormed {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {cfg cfg' : Cfg A} {log : HLLog k Val} {a : StepAct k S Val}
    (hwf : HLLogWellFormed cfg log) (hstep : stepCfg A cfg a = some cfg') :
    HLLogWellFormed cfg' (stepHLLog A cfg log a) := by
  have hbw : ∀ w ∈ log.writes, 1 ≤ w.iv.startCfg ∧ w.iv.startCfg ≤ log.stepIdx + 1 ∧
      ∀ e, w.iv.endCfg = some e → e ≤ log.stepIdx + 1 := fun w h =>
    let hb := hwf.hwriteBounds w h; ⟨hb.1, by omega, fun e he => by have := hb.2.2 e he; omega⟩
  have hbr : ∀ r ∈ log.reads, 1 ≤ r.iv.startCfg ∧ r.iv.startCfg ≤ log.stepIdx + 1 ∧
      ∀ e, r.iv.endCfg = some e → e ≤ log.stepIdx + 1 := fun r h =>
    let hb := hwf.hreadBounds r h; ⟨hb.1, by omega, fun e he => by have := hb.2.2 e he; omega⟩
  have htriv : ∀ (l' : HLLog k Val), cfg'.activeOp = cfg.activeOp → l'.writes = log.writes →
      l'.reads = log.reads → l'.stepIdx = log.stepIdx + 1 → HLLogWellFormed cfg' l' := by
    rintro ⟨st, ws, rs, mc⟩ hact hw hr hst
    dsimp only at hw hr hst; subst hw; subst hr; subst hst
    exact ⟨hbw, hbr, fun i => by rw [hact]; exact hwf.hwriteActive i,
      fun c => by rw [hact]; exact hwf.hreadActive c,
      fun r v => by rw [hact]; exact hwf.hreaderNoWrite r v⟩
  cases a with
  | trigger c =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna] at hstep; cases hstep; exact htriv _ rfl rfl rfl rfl
  | linOp opId =>
    simp only [stepCfg] at hstep; cases hf : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hf] at hstep
    | some p => simp only [hf] at hstep; split_ifs at hstep; cases hstep; exact htriv _ rfl rfl rfl rfl
  | respond opId =>
    simp only [stepCfg] at hstep; cases hf : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hf] at hstep
    | some p =>
      simp only [hf] at hstep; cases ho : p.linOutcome with
      | none => simp [ho] at hstep
      | some out => simp only [ho] at hstep; split_ifs at hstep; cases hstep; exact htriv _ rfl rfl rfl rfl
  | crashServer _ | crashClient _ =>
    simp only [stepCfg, Option.some.injEq] at hstep; cases hstep; exact htriv _ rfl rfl rfl rfl
  | invokeWrite i v =>
    simp only [stepCfg] at hstep; split_ifs at hstep with hcond
    cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hna] at hstep; cases hstep
    have haux := hlLog_append_active_iff (owner := HLWriteOp.writer) (endOf := fun w => w.iv.endCfg)
      (a := ⟨i, v, ⟨log.stepIdx + 1, none, fun _ h => by cases h⟩⟩)
      ((hwf.hwriteActive i).2 (by rw [hcond.2]; simp)) rfl
    refine ⟨fun w h => ?_, hbr, fun j => ?_, fun c => ?_, fun r v' => ?_⟩
    · simp only [stepHLLog] at h ⊢; rcases List.mem_append.1 h with h | h
      · exact hbw w h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨by dsimp only; omega, le_refl _, fun _ h => by cases h⟩
    · simp only [stepHLLog]; by_cases hji : j = i
      · subst hji; refine ⟨fun v' hv' => ?_, fun hne => False.elim (hne v (by simp))⟩
        simp only [Function.update_self, Option.some.injEq, ActiveOp.write.injEq] at hv'; subst hv'
        obtain ⟨idx, heq, hu⟩ := haux.1; exact ⟨idx, by simp [heq], by simp [heq], by simp [heq], hu⟩
      · rw [Function.update_of_ne (fun h => hji (by cases h; rfl))]
        refine ⟨fun v' hv' => ?_, fun hnot => (haux.2 j hji).2 ((hwf.hwriteActive j).2 hnot)⟩
        obtain ⟨idx, h1, h2, h3, h4⟩ := (hwf.hwriteActive j).1 v' hv'
        obtain ⟨idx2, heq, hu⟩ := (haux.2 j hji).1 idx h1 h3 h4
        exact ⟨idx2, by rw [heq]; exact h1, by rw [heq]; exact h2, by rw [heq]; exact h3, hu⟩
    · simp only [stepHLLog]; by_cases hc : c = .writer i
      · subst hc; exact ⟨fun h => by simp at h, fun _ => (hwf.hreadActive (.writer i)).2 (by rw [hcond.2]; simp)⟩
      · rw [Function.update_of_ne hc]; exact hwf.hreadActive c
    · dsimp only; rw [Function.update_of_ne (by simp)]; exact hwf.hreaderNoWrite r v'
  | invokeRead c =>
    simp only [stepCfg] at hstep; split_ifs at hstep with hcond
    cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna] at hstep; cases hstep
    have haux := hlLog_append_active_iff (owner := HLReadOp.client) (endOf := fun r => r.iv.endCfg)
      (a := ⟨c, none, ⟨log.stepIdx + 1, none, fun _ h => by cases h⟩⟩)
      ((hwf.hreadActive c).2 (by rw [hcond.2]; simp)) rfl
    refine ⟨hbw, fun r h => ?_, fun j => ?_, fun cl => ?_, fun r v' => ?_⟩
    · simp only [stepHLLog] at h ⊢; rcases List.mem_append.1 h with h | h
      · exact hbr r h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨by dsimp only; omega, le_refl _, fun _ h => by cases h⟩
    · simp only [stepHLLog]; by_cases hjc : (Client.writer j : Client k) = c
      · rw [hjc, Function.update_self]
        exact ⟨fun _ hv' => by simp at hv',
          fun _ => (hwf.hwriteActive j).2 (fun _ hv' => by rw [hjc, hcond.2] at hv'; cases hv')⟩
      · rw [Function.update_of_ne hjc]; exact hwf.hwriteActive j
    · simp only [stepHLLog]; by_cases hcl : cl = c
      · subst hcl; refine ⟨fun _ => ?_, fun hne => False.elim (hne (by simp))⟩
        obtain ⟨idx, heq, hu⟩ := haux.1; exact ⟨idx, by simp [heq], by simp [heq], hu⟩
      · rw [Function.update_of_ne hcl]
        refine ⟨fun hact => ?_, fun hnot => (haux.2 cl hcl).2 ((hwf.hreadActive cl).2 hnot)⟩
        obtain ⟨idx, h1, h2, h3⟩ := (hwf.hreadActive cl).1 hact
        obtain ⟨idx2, heq, hu⟩ := (haux.2 cl hcl).1 idx h1 h2 h3
        exact ⟨idx2, by rw [heq]; exact h1, by rw [heq]; exact h2, hu⟩
    · dsimp only; by_cases hr : (Client.reader r : Client k) = c
      · rw [hr, Function.update_self]; simp
      · rw [Function.update_of_ne hr]; exact hwf.hreaderNoWrite r v'
  | returnWrite i =>
    simp only [stepCfg] at hstep; split_ifs at hstep; cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | read => simp [hop] at hstep
      | write v =>
        cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hop, hna] at hstep; cases hstep
        obtain ⟨idx, hidxW, _, hidxN, hidxU⟩ := (hwf.hwriteActive i).1 v hop
        have hbd := hwf.hwriteBounds (log.writes[idx]) (List.getElem_mem idx.isLt)
        obtain ⟨hlen, hget⟩ := finishLastWrite_eq_set hidxW hidxN
          (by omega : (log.writes[idx]).iv.startCfg ≤ log.stepIdx + 1) hidxU
        have haux := hlLog_finish_active_iff (owner := HLWriteOp.writer)
          (endOf := fun w => w.iv.endCfg) hlen hget hidxW hidxU rfl
        refine ⟨fun w hmw => ?_, hbr, fun j => ?_, fun cl => ?_, fun r v' => ?_⟩
        · simp only [stepHLLog] at hmw ⊢
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmw; have hm' : m < log.writes.length := by omega
          rw [hget ⟨m, hm'⟩]; split_ifs
          · exact ⟨hbd.1, by show (log.writes[idx]).iv.startCfg ≤ log.stepIdx + 1; omega,
              fun e he => by cases he; exact le_refl _⟩
          · exact hbw _ (List.getElem_mem hm')
        · simp only [stepHLLog]; by_cases hji : j = i
          · subst hji; exact ⟨fun _ hv' => by simp at hv', fun _ => haux.1⟩
          · rw [Function.update_of_ne (fun h => hji (by cases h; rfl))]
            refine ⟨fun v' hv' => ?_, fun hnot => (haux.2 j hji).2 ((hwf.hwriteActive j).2 hnot)⟩
            obtain ⟨idx₂, h1, h2, h3, h4⟩ := (hwf.hwriteActive j).1 v' hv'
            obtain ⟨idx₃, heq, hu⟩ := (haux.2 j hji).1 idx₂ h1 h3 h4
            exact ⟨idx₃, by rw [heq]; exact h1, by rw [heq]; exact h2, by rw [heq]; exact h3, hu⟩
        · simp only [stepHLLog]; by_cases hcl : cl = .writer i
          · subst hcl; exact ⟨fun h => by simp at h, fun _ => (hwf.hreadActive (.writer i)).2 (by rw [hop]; simp)⟩
          · rw [Function.update_of_ne hcl]; exact hwf.hreadActive cl
        · dsimp only; rw [Function.update_of_ne (by simp)]; exact hwf.hreaderNoWrite r v'
  | returnRead c =>
    simp only [stepCfg] at hstep; split_ifs at hstep; cases hop : cfg.activeOp c with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | write _ => simp [hop] at hstep
      | read =>
        cases hna : A.nextAction c (cfg.clientState c) <;> simp [hop, hna] at hstep; cases hstep; rename_i v st'
        obtain ⟨idx, hidxC, hidxN, hidxU⟩ := (hwf.hreadActive c).1 hop
        have hbd := hwf.hreadBounds (log.reads[idx]) (List.getElem_mem idx.isLt)
        obtain ⟨hlen, hget⟩ := finishLastRead_eq_set (v := v) hidxC hidxN
          (by omega : (log.reads[idx]).iv.startCfg ≤ log.stepIdx + 1) hidxU
        have haux := hlLog_finish_active_iff (owner := HLReadOp.client)
          (endOf := fun r => r.iv.endCfg) hlen hget hidxC hidxU rfl
        have hlogEq : stepHLLog A cfg log (.returnRead c) = ⟨log.stepIdx + 1, log.writes,
            finishLastRead c v (log.stepIdx + 1) log.reads, max log.maxContention (activeCount ⟨log.stepIdx + 1,
              log.writes, finishLastRead c v (log.stepIdx + 1) log.reads, log.maxContention⟩)⟩ := by
          simp [stepHLLog, hna]
        rw [hlogEq]; refine ⟨hbw, fun r hmr => ?_, fun j => ?_, fun cl => ?_, fun r v' => ?_⟩
        · dsimp only at hmr ⊢
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmr; have hm' : m < log.reads.length := by omega
          rw [hget ⟨m, hm'⟩]; split_ifs
          · exact ⟨hbd.1, by show (log.reads[idx]).iv.startCfg ≤ log.stepIdx + 1; omega,
              fun e he => by cases he; exact le_refl _⟩
          · exact hbr _ (List.getElem_mem hm')
        · dsimp only; by_cases hjc : (Client.writer j : Client k) = c
          · rw [hjc, Function.update_self]
            exact ⟨fun _ hv' => by simp at hv',
              fun _ => (hwf.hwriteActive j).2 (fun _ hv' => by rw [hjc, hop] at hv'; cases hv')⟩
          · rw [Function.update_of_ne hjc]; exact hwf.hwriteActive j
        · dsimp only; by_cases hcl : cl = c
          · subst hcl; exact ⟨fun h => by simp at h, fun _ => haux.1⟩
          · rw [Function.update_of_ne hcl]
            refine ⟨fun hact => ?_, fun hnot => (haux.2 cl hcl).2 ((hwf.hreadActive cl).2 hnot)⟩
            obtain ⟨idx₂, h1, h2, h3⟩ := (hwf.hreadActive cl).1 hact
            obtain ⟨idx₃, heq, hu⟩ := (haux.2 cl hcl).1 idx₂ h1 h2 h3
            exact ⟨idx₃, by rw [heq]; exact h1, by rw [heq]; exact h2, hu⟩
        · dsimp only; by_cases hr : (Client.reader r : Client k) = c
          · rw [hr, Function.update_self]; simp
          · rw [Function.update_of_ne hr]; exact hwf.hreaderNoWrite r v'

/-- Every valid run of any `FaultProneAlg` satisfies `HLLogWellFormed`. -/
theorem validRun_hlLogWellFormed {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {tr : List (StepAct k S Val)} {cfg : Cfg A}
    (hrun : ValidRun A tr cfg) : HLLogWellFormed cfg (extractHLLog A tr) := by
  have hgen : ∀ (c0 c1 : Cfg A) (l0 : HLLog k Val) (t : List (StepAct k S Val)),
      HLLogWellFormed c0 l0 → execTrace A c0 t = some c1 → HLLogWellFormed c1 (extractHLLogAux A c0 l0 t) := by
    intro c0 c1 l0 t hwf hex; induction t generalizing c0 l0 with
    | nil => simp only [execTrace, Option.some.injEq] at hex; subst hex; exact hwf
    | cons a rest ih =>
      simp only [execTrace] at hex; cases h : stepCfg A c0 a with
      | none => simp [h] at hex
      | some cm =>
        simp only [h] at hex; simp only [extractHLLogAux, h]
        exact ih cm (stepHLLog A c0 l0 a) (stepCfg_preserves_hlLogWellFormed hwf h) hex
  exact hgen (initCfg A) cfg (emptyHLLog k Val) tr
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ => ⟨fun _ h => by simp [initCfg] at h, fun _ _ h => by cases h⟩),
      (fun _ => ⟨fun h => by simp [initCfg] at h, fun _ _ h => by cases h⟩),
      (fun _ _ h => by simp [initCfg] at h)⟩ hrun

/-- **Shared Timestamp Linearization Helper:** For any write-sequential log `writes` and complete
read `rd` returning `v`, if each write `idx` has a timestamp `wTs idx` (positive on complete writes
and strictly increasing on writes with positive timestamps) and `rd` has `rTs` dominating every
preceding write with an origin witness when `rTs > 0` (never strictly after `rd`), then
`HasReadLinearization` holds. -/
theorem hasReadLinearization_of_ts_spec {k : ℕ} {Val : Type}
    {initVal : Val} {writes : List (HLWriteOp k Val)} {rd : HLReadOp k Val} {v : Val}
    (hws : IsWriteSequentialLog writes)
    (wTs : Fin writes.length → ℕ) (rTs : ℕ)
    (hcompPos : ∀ idx : Fin writes.length, (writes[idx]).iv.endCfg.isSome → 0 < wTs idx)
    (hmono : ∀ idx₁ idx₂ : Fin writes.length, idx₁.val < idx₂.val → 0 < wTs idx₂ →
      0 < wTs idx₁ ∧ wTs idx₁ < wTs idx₂)
    (hprecLe : ∀ idx : Fin writes.length, (writes[idx]).iv.precedes rd.iv → wTs idx ≤ rTs)
    (hsrc : (rTs = 0 ∧ v = initVal) ∨
      ∃ idx₀ : Fin writes.length, 0 < wTs idx₀ ∧ wTs idx₀ = rTs ∧
        (writes[idx₀]).val = v ∧ ¬ rd.iv.precedes (writes[idx₀]).iv) :
    HasReadLinearization initVal writes rd v := by
  refine ⟨fun idx => decide (0 < wTs idx), fun idx => (2 * wTs idx, 0), (2 * rTs + 1, 0),
    ?_, ?_, ?_, ?_⟩
  · intro idx hc; simp [hcompPos idx hc]
  · intro idx₁ idx₂ _ hinc2 hprec
    have hpos2 : 0 < wTs idx₂ := by simpa using hinc2
    have hltIdx : idx₁.val < idx₂.val := by
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · have : idx₁ = idx₂ := Fin.ext heq.symm; subst this; exact ExecInterval.not_precedes_self _ hprec
      · exact ExecInterval.not_precedes_self _
          (ExecInterval.precedes_trans hprec (hws idx₂.val idx₁.val hgt idx₁.isLt))
    have hltTs := (hmono idx₁ idx₂ hltIdx hpos2).2; simp only [LinPt.lt]; left; omega
  · intro idx hinc
    have hpos : 0 < wTs idx := by simpa using hinc
    refine ⟨fun hprec => ?_, fun hprec => ?_⟩
    · have hle := hprecLe idx hprec; simp only [LinPt.lt]; left; omega
    · rcases hsrc with ⟨hr0, _⟩ | ⟨idx₀, _, hts0, _, hnotAfter⟩
      · simp only [LinPt.lt]; left; omega
      · have hltIdx : idx₀.val < idx.val := by
          by_contra hge
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
          · have : idx₀ = idx := Fin.ext heq.symm; subst this; exact hnotAfter hprec
          · exact hnotAfter (ExecInterval.precedes_trans hprec (hws idx.val idx₀.val hgt idx₀.isLt))
        have hltTs := (hmono idx₀ idx hltIdx hpos).2; simp only [LinPt.lt]; left; omega
  · rcases hsrc with ⟨hr0, hv0⟩ | ⟨idx₀, hpos0, hts0, hv0, _⟩
    · left; refine ⟨hv0, fun idx hinc => ?_⟩
      have hpos : 0 < wTs idx := by simpa using hinc
      simp only [LinPt.lt]; left; omega
    · right; refine ⟨idx₀, by simp [hpos0], hv0, by simp only [LinPt.lt]; left; omega, ?_⟩
      intro idx' hinc' hlt'
      have hpos' : 0 < wTs idx' := by simpa using hinc'
      simp only [LinPt.lt] at hlt'
      have hleTs : wTs idx' ≤ wTs idx₀ := by rcases hlt' with h1 | ⟨h1, _⟩ <;> omega
      rcases Nat.lt_trichotomy idx'.val idx₀.val with hlt | heq | hgt
      · right; have := (hmono idx' idx₀ hlt hpos0).2; simp only [LinPt.lt]; left; omega
      · left; exact Fin.ext heq
      · exfalso; have := (hmono idx₀ idx' hgt hpos').2; omega

/-- Extract the exact `HLLog` after appending a single valid step `a`. -/
theorem extractHLLog_snoc {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    (A : FaultProneAlg k S B Val RegVal LState) {tr : List (StepAct k S Val)} {cfg cfg' : Cfg A}
    {a : StepAct k S Val} (hrun : ValidRun A tr cfg) (hstep : stepCfg A cfg a = some cfg') :
    extractHLLog A (tr ++ [a]) = stepHLLog A cfg (extractHLLog A tr) a := by
  have hgen : ∀ (c0 : Cfg A) (l0 : HLLog k Val) (t : List (StepAct k S Val)),
      execTrace A c0 t = some cfg →
      extractHLLogAux A c0 l0 (t ++ [a]) = stepHLLog A cfg (extractHLLogAux A c0 l0 t) a := by
    intro c0 l0 t; induction t generalizing c0 l0 with
    | nil => intro hex; simp only [execTrace, Option.some.injEq] at hex; subst hex; simp [extractHLLogAux, hstep]
    | cons x rest ih =>
      intro hex; simp only [execTrace] at hex; cases hx : stepCfg A c0 x with
      | none => simp [hx] at hex
      | some cm =>
        simp only [hx] at hex; simp only [List.cons_append, extractHLLogAux, hx]
        exact ih cm (stepHLLog A c0 l0 x) hex
  exact hgen (initCfg A) (emptyHLLog k Val) tr hrun

/-- Completed writes persist verbatim across any single valid step of any `FaultProneAlg`. -/
theorem stepHLLog_comp_write_mem {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState}
    {tr : List (StepAct k S Val)} {cfg cfg' : Cfg A} {a : StepAct k S Val}
    (hrun : ValidRun A tr cfg) (hstep : stepCfg A cfg a = some cfg')
    {mw : HLWriteOp k Val} (hmw : mw ∈ (extractHLLog A tr).writes) (hcomp : mw.iv.endCfg.isSome) :
    mw ∈ (extractHLLog A (tr ++ [a])).writes := by
  rw [extractHLLog_snoc A hrun hstep]
  cases a with
  | invokeWrite _ _ => exact List.mem_append_left _ hmw
  | returnWrite i =>
    have hwf := validRun_hlLogWellFormed hrun
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | read => simp [hop] at hstep
      | write v =>
        cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hop, hna] at hstep
        obtain ⟨idx, h1, _, h3, h4⟩ := (hwf.hwriteActive i).1 v hop
        have hbdI' : ((extractHLLog A tr).writes[idx]).iv.startCfg ≤ (extractHLLog A tr).stepIdx + 1 :=
          Nat.le_succ_of_le (hwf.hwriteBounds _ (List.getElem_mem idx.isLt)).2.1
        obtain ⟨_, hget⟩ := finishLastWrite_eq_set (t := (extractHLLog A tr).stepIdx + 1) h1 h3 hbdI' h4
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmw
        have hne : (⟨m, hm⟩ : Fin _) ≠ idx := fun h => by
          have : (extractHLLog A tr).writes[m]'hm = (extractHLLog A tr).writes[idx] := by cases h; rfl
          rw [this, h3] at hcomp; cases hcomp
        have := hget ⟨m, hm⟩; simp only [hne, ↓reduceIte, Fin.getElem_fin] at this
        simp only [stepHLLog]; rw [← this]; exact List.getElem_mem _
  | returnRead c => simp only [stepHLLog]; cases A.nextAction c (cfg.clientState c) <;> exact hmw
  | _ => exact hmw

/-- Triggering a new low-level operation preserves `PendingOpsUnlin`. -/
theorem pendingOpsUnlin_trigger {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg cfg' : Cfg A} {c : Client k}
    (hu : PendingOpsUnlin cfg) (hst : stepCfg A cfg (.trigger c) = some cfg') : PendingOpsUnlin cfg' := by
  simp only [stepCfg] at hst; split_ifs at hst
  cases hna : A.nextAction c (cfg.clientState c) <;> simp [hna] at hst
  subst hst; intro p hp; rcases List.mem_append.1 hp with hp | hp
  · exact hu p hp
  · simp only [List.mem_singleton] at hp; subst hp; rfl

/-- Completing a matched `(.linOp, .respond)` pair preserves `PendingOpsUnlin`. -/
theorem pendingOpsUnlin_completePair {k : ℕ} {S B Val RegVal LState : Type} [DecidableEq S] [DecidableEq B]
    {A : FaultProneAlg k S B Val RegVal LState} {cfg cfg1 cfg2 : Cfg A} {opId : OpId k}
    (hpwf : PendingWellFormed cfg) (hu : PendingOpsUnlin cfg)
    (h1 : stepCfg A cfg (.linOp opId) = some cfg1) (h2 : stepCfg A cfg1 (.respond opId) = some cfg2) :
    PendingOpsUnlin cfg2 := by
  simp only [stepCfg] at h1; cases hf : cfg.pending.find? (fun p => decide (p.id = opId)) with
  | none => simp [hf] at h1
  | some p =>
    simp only [hf] at h1; split_ifs at h1; simp only [Option.some.injEq] at h1; subst h1
    simp only [stepCfg] at h2
    cases hf2 : (setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending).find?
        (fun q => decide (q.id = opId)) with
    | none => simp [hf2] at h2
    | some p2 =>
      simp only [hf2] at h2; cases ho : p2.linOutcome with
      | none => simp [ho] at h2
      | some out =>
        simp only [ho] at h2; split_ifs at h2; simp only [Option.some.injEq] at h2; subst h2
        intro q hq; dsimp only at hq
        rw [erasePending_setPendingLin_self, mem_erasePending_iff hpwf.1] at hq
        exact hu q hq.1

/-- Quorum intersection in `Fin (2 * f + 1)`: any two sets of size `≥ f + 1` share a server. -/
theorem quorum_inter_2f1 {f : ℕ} {A B : Finset (Fin (2 * f + 1))} (hA : f + 1 ≤ A.card) (hB : f + 1 ≤ B.card) :
    ∃ s : Fin (2 * f + 1), s ∈ A ∧ s ∈ B := by
  have hu : (A ∪ B).card ≤ 2 * f + 1 := by have := Finset.card_le_univ (A ∪ B); rwa [Fintype.card_fin] at this
  have hci := Finset.card_union_add_card_inter A B
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < (A ∩ B).card)
  exact ⟨s, (Finset.mem_inter.1 hs).1, (Finset.mem_inter.1 hs).2⟩

/-- Cyclic distance from `cur` to `target` modulo `m`. -/
def cycDist (m cur target : ℕ) : ℕ := (target + m - cur % m) % m

/-- Advancing the cursor past a distinct server encountered strictly before `target` strictly
decreases `cycDist`. -/
theorem cycDist_drop_of_lt {m cur : ℕ} (hm : 0 < m) {d dStar : ℕ} (hd : d < dStar)
    (hdStar : dStar < m) :
    cycDist m (((cur + d) % m + 1) % m) ((cur + dStar) % m) <
      cycDist m cur ((cur + dStar) % m) := by
  have hval : ∀ c0 dd, dd < m → cycDist m c0 ((c0 + dd) % m) = dd := by
    intro c0 dd hdd; unfold cycDist
    have hd0 := Nat.div_add_mod c0 m; have hmlt := Nat.mod_lt c0 hm
    by_cases hlt : c0 % m + dd < m
    · have heq : (c0 + dd) % m = c0 % m + dd := by
        rw [show c0 + dd = m * (c0 / m) + (c0 % m + dd) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [heq, show c0 % m + dd + m - c0 % m = dd + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hdd]
    · have hm1 : m * (c0 / m + 1) = m * (c0 / m) + m := by ring
      have heq : (c0 + dd) % m = c0 % m + dd - m := by
        rw [show c0 + dd = m * (c0 / m + 1) + (c0 % m + dd - m) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [heq, show c0 % m + dd - m + m - c0 % m = dd by omega, Nat.mod_eq_of_lt hdd]
  have hcur2 : ((cur + d) % m + 1) % m = (cur + (d + 1)) % m := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hst : (cur + dStar) % m = ((cur + (d + 1)) + (dStar - (d + 1))) % m := by congr 1; omega
  have h1 := hval cur dStar hdStar
  have h2 : cycDist m (((cur + d) % m + 1) % m) ((cur + dStar) % m) = dStar - (d + 1) := by
    rw [hcur2, hst]; unfold cycDist; rw [Nat.mod_mod]
    exact hval (cur + (d + 1)) (dStar - (d + 1)) (by omega)
  omega

/-- Pack a `(timestamp, value)` pair with `v : Fin (k + 1)` into `ℕ` so higher timestamps strictly
dominate lower timestamps. -/
def encodeTsVal (k ts : ℕ) (v : Fin (k + 1)) : ℕ := ts * (k + 1) + v.val

/-- Extract the timestamp component from an `encodeTsVal`-encoded natural number. -/
def decodeTs (k raw : ℕ) : ℕ := raw / (k + 1)

/-- Extract the `Fin (k + 1)` value component from an `encodeTsVal`-encoded natural number. -/
def decodeVal (k raw : ℕ) : Fin (k + 1) := ⟨raw % (k + 1), Nat.mod_lt raw (Nat.succ_pos k)⟩

/-- Roundtrip identity for `decodeTs ∘ encodeTsVal`. -/
theorem decodeTs_encodeTsVal (k ts : ℕ) (v : Fin (k + 1)) : decodeTs k (encodeTsVal k ts v) = ts := by
  unfold decodeTs encodeTsVal
  rw [Nat.mul_comm ts (k + 1), Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt v.isLt, add_zero]

/-- Roundtrip identity for `decodeVal ∘ encodeTsVal`. -/
theorem decodeVal_encodeTsVal (k ts : ℕ) (v : Fin (k + 1)) : decodeVal k (encodeTsVal k ts v) = v := by
  apply Fin.ext; unfold decodeVal encodeTsVal; dsimp only
  rw [Nat.mul_comm ts (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- Monotonicity of `decodeTs` with respect to `≤` on `ℕ`. -/
theorem decodeTs_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : decodeTs k a ≤ decodeTs k b := Nat.div_le_div_right h

/-- Decoding `0` yields timestamp `0` and initial value `0 : Fin (k + 1)`. -/
theorem decode_zero (k : ℕ) : decodeTs k 0 = 0 ∧ decodeVal k 0 = ⟨0, Nat.succ_pos k⟩ :=
  ⟨Nat.zero_div _, Fin.ext (Nat.zero_mod _)⟩

/-- Atomic linearizability specification for a fault-free `k`-writer `ℕ`-valued max-register over
`ℓ` atomic MWMR base registers (`S = Unit`, `B = Fin ℓ`). -/
def IsAtomicMaxReg {k ℓ : ℕ} {RegVal LState : Type}
    (A : FaultProneAlg k Unit (Fin ℓ) ℕ RegVal LState) : Prop :=
  ∀ tr cfg, ValidRun A tr cfg → cfg.crashedServers = ∅ →
    let log := extractHLLog A tr
    ∃ (inc : Fin log.writes.length → Bool)
      (wPt : Fin log.writes.length → LinPt) (rPt : Fin log.reads.length → LinPt),
      (∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg.isSome → inc idx = true) ∧
      (∀ w₁ w₂ : Fin log.writes.length, inc w₁ = true → inc w₂ = true →
        (log.writes[w₁]).iv.precedes (log.writes[w₂]).iv → LinPt.lt (wPt w₁) (wPt w₂)) ∧
      (∀ r₁ r₂ : Fin log.reads.length,
        (log.reads[r₁]).iv.precedes (log.reads[r₂]).iv → LinPt.lt (rPt r₁) (rPt r₂)) ∧
      (∀ w : Fin log.writes.length, ∀ r : Fin log.reads.length, inc w = true →
        ((log.writes[w]).iv.precedes (log.reads[r]).iv → LinPt.lt (wPt w) (rPt r)) ∧
        ((log.reads[r]).iv.precedes (log.writes[w]).iv → LinPt.lt (rPt r) (wPt w))) ∧
      (∀ r : Fin log.reads.length, ∀ v,
        (log.reads[r]).retVal = some v → (log.reads[r]).iv.endCfg.isSome →
        (∀ w : Fin log.writes.length, inc w = true → LinPt.lt (wPt w) (rPt r) →
          (log.writes[w]).val ≤ v) ∧
        (v = 0 ∨ ∃ w : Fin log.writes.length, inc w = true ∧
          LinPt.lt (wPt w) (rPt r) ∧ (log.writes[w]).val = v))

/-- Operational consequence of `IsAtomicMaxReg`: every complete read returning `v` dominates every
preceding write and either returns `0` or returns a write that does not strictly follow it. -/
theorem isAtomicMaxReg_read_spec {k ℓ : ℕ} {RegVal LState : Type}
    {A : FaultProneAlg k Unit (Fin ℓ) ℕ RegVal LState} (hat : IsAtomicMaxReg A) {tr cfg}
    (hrun : ValidRun A tr cfg) (hcr : cfg.crashedServers = ∅) {rd : HLReadOp k ℕ}
    (hrd : rd ∈ (extractHLLog A tr).reads) {v : ℕ} (hv : rd.retVal = some v) (hcomp : rd.iv.endCfg.isSome) :
    (∀ w ∈ (extractHLLog A tr).writes, w.iv.precedes rd.iv → w.val ≤ v) ∧
    (v = 0 ∨ ∃ w ∈ (extractHLLog A tr).writes, w.val = v ∧ ¬ rd.iv.precedes w.iv) := by
  obtain ⟨inc, wPt, rPt, hcompW, _, _, hwr, hspec⟩ := hat tr cfg hrun hcr
  obtain ⟨rIdx, hrLt, rfl⟩ := List.mem_iff_getElem.1 hrd; have hsp := hspec ⟨rIdx, hrLt⟩ v hv hcomp
  refine ⟨fun w hw hprec => ?_, ?_⟩
  · obtain ⟨wIdx, hwLt, rfl⟩ := List.mem_iff_getElem.1 hw
    have hcompI : ((extractHLLog A tr).writes[wIdx]'hwLt).iv.endCfg.isSome := by
      rcases hprec with ⟨e, he, _⟩; exact Option.isSome_iff_exists.2 ⟨e, he⟩
    exact hsp.1 ⟨wIdx, hwLt⟩ (hcompW ⟨wIdx, hwLt⟩ hcompI) ((hwr ⟨wIdx, hwLt⟩ ⟨rIdx, hrLt⟩ (hcompW _ hcompI)).1 hprec)
  · rcases hsp.2 with rfl | ⟨wIdx, hinc, hlt, hval⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(extractHLLog A tr).writes[wIdx], List.getElem_mem wIdx.isLt, hval, fun hp =>
        LinPt.not_lt_self _ (LinPt.lt_trans hlt ((hwr wIdx ⟨rIdx, hrLt⟩ hinc).2 hp))⟩

/-- A fault-free wait-free atomic `k`-writer `ℕ`-valued max-register implementation using `ℓ`
atomic MWMR base registers (`S = Unit`, `B = Fin ℓ`). -/
structure MaxRegImpl (k ℓ : ℕ) where
  RegVal : Type
  LState : Type
  alg : FaultProneAlg k Unit (Fin ℓ) ℕ RegVal LState
  hinitVal : alg.initVal = 0
  hinitIdle : ∀ c, alg.nextAction c (alg.initState c) = .idle
  hretWriteIdle : ∀ i st st', alg.nextAction (.writer i) st = .returnWrite st' → alg.nextAction (.writer i) st' = .idle
  hretReadIdle : ∀ c st v st', alg.nextAction c st = .returnRead v st' → alg.nextAction c st' = .idle
  hidleResp : ∀ c st b out, alg.nextAction c st = .idle → alg.nextAction c (alg.onRespond c st b out) = .idle
  hatomic : IsAtomicMaxReg alg
  hwaitFree : IsWaitFree alg 0

/-! ## Section 7: `Algorithm 1` — Wait-Free Atomic Max-Register from One CAS (`Appendix B`) -/

/-- Value-returning `b.CAS(exp, new)` from Algorithm 1 (Appendix B): sets `b ← new` iff `b = exp`,
and always returns the previous value `cur`. -/
def valueCAS {V : Type} [DecidableEq V] (cur exp new : V) : V × V :=
  (if cur = exp then new else cur, cur)

/-- Exact bridge between `valueCAS` and `IRT22AnonElectionModelCore.applyRMW`: the updated register
value coincides with `(applyRMW cur (.cas exp new)).1`, and CAS succeeds iff `applyRMW` returns
`.casRes true`. -/
theorem valueCAS_bridge_applyRMW {V : Type} [DecidableEq V] (cur exp new : V) :
    (valueCAS cur exp new).1 = (applyRMW cur (.cas exp new)).1 ∧
    (cur = exp ↔ (applyRMW cur (.cas exp new)).2 = .casRes true) := by
  unfold valueCAS applyRMW; by_cases h : cur = exp <;> simp [h]

/-- Per-client program counter for Algorithm 1 (Appendix B) over a single CAS object `b : ℕ`. -/
inductive Alg1PC where
  | idle | writeRead (v : ℕ) | writeCas (v tmp : ℕ) | writeRet (v : ℕ) | readCas | readRet (tmp : ℕ)
  deriving DecidableEq, Repr

/-- Recorded high-level operation in an Algorithm 1 execution, tracking its execution interval and
the line-3 / line-6 / line-8 CAS step indices used by Definition 4. -/
structure Alg1OpRec (P : Type) where
  client : P
  isWrite : Bool
  val : ℕ
  iv : ExecInterval
  lastLine3 : Option (ℕ × ℕ)
  lastSuccLine6 : Option ℕ
  line8 : Option ℕ

/-- Atomic CAS event logged on `b` during an Algorithm 1 execution. -/
structure Alg1CasEvent where
  stepIdx : ℕ
  oldVal : ℕ
  newVal : ℕ
  succeeded : Bool

/-- Global configuration of Algorithm 1 over a client type `P` and single `ℕ`-valued CAS object. -/
structure Alg1Cfg (P : Type) where
  reg : ℕ
  pc : P → Alg1PC
  stepIdx : ℕ
  active : P → Option (Alg1OpRec P)
  done : List (Alg1OpRec P)
  casLog : List Alg1CasEvent

/-- Membership predicate for all operations (completed or active) in an Algorithm 1 config. -/
def Alg1Cfg.allOps {P : Type} (cfg : Alg1Cfg P) (op : Alg1OpRec P) : Prop := op ∈ cfg.done ∨ ∃ p, cfg.active p = some op

/-- Initial configuration of Algorithm 1 (`b = 0`, all clients idle). -/
def initAlg1Cfg (P : Type) : Alg1Cfg P := ⟨0, fun _ => .idle, 0, fun _ => none, [], []⟩

/-- Atomic actions of Algorithm 1. -/
inductive Alg1Act (P : Type) where
  | invokeWrite (p : P) (v : ℕ) | invokeRead (p : P) | stepCAS (p : P) | returnOp (p : P)
  deriving DecidableEq, Repr

/-- Single-step operational semantics of Algorithm 1 over `V = ℕ`. -/
def stepAlg1 {P : Type} [DecidableEq P] (cfg : Alg1Cfg P) : Alg1Act P → Option (Alg1Cfg P)
  | .invokeWrite p v => match cfg.pc p with
      | .idle => some { cfg with
          pc := Function.update cfg.pc p (.writeRead v), stepIdx := cfg.stepIdx + 1,
          active := Function.update cfg.active p
            (some ⟨p, true, v, ⟨cfg.stepIdx + 1, none, fun _ h => by cases h⟩, none, none, none⟩) }
      | _ => none
  | .invokeRead p => match cfg.pc p with
      | .idle => some { cfg with
          pc := Function.update cfg.pc p .readCas, stepIdx := cfg.stepIdx + 1,
          active := Function.update cfg.active p
            (some ⟨p, false, 0, ⟨cfg.stepIdx + 1, none, fun _ h => by cases h⟩, none, none, none⟩) }
      | _ => none
  | .stepCAS p => match cfg.pc p, cfg.active p with
      | .writeRead v, some op =>
          let res := valueCAS cfg.reg 0 0; let t' := cfg.stepIdx + 1
          some { cfg with
            reg := res.1, pc := Function.update cfg.pc p (if v ≤ res.2 then .writeRet v else .writeCas v res.2),
            stepIdx := t', active := Function.update cfg.active p (some { op with lastLine3 := some (t', res.2) }),
            casLog := cfg.casLog ++ [⟨t', res.2, res.1, decide (cfg.reg = 0)⟩] }
      | .writeCas v tmp, some op =>
          let res := valueCAS cfg.reg tmp v; let succ := decide (cfg.reg = tmp); let t' := cfg.stepIdx + 1
          let op' := if succ then { op with lastSuccLine6 := some t' } else op
          some { cfg with
            reg := res.1, pc := Function.update cfg.pc p (.writeRead v), stepIdx := t',
            active := Function.update cfg.active p (some op'),
            casLog := cfg.casLog ++ [⟨t', res.2, res.1, succ⟩] }
      | .readCas, some op =>
          let res := valueCAS cfg.reg 0 0; let t' := cfg.stepIdx + 1
          some { cfg with
            reg := res.1, pc := Function.update cfg.pc p (.readRet res.2), stepIdx := t',
            active := Function.update cfg.active p (some { op with val := res.2, line8 := some t' }),
            casLog := cfg.casLog ++ [⟨t', res.2, res.1, decide (cfg.reg = 0)⟩] }
      | _, _ => none
  | .returnOp p => match cfg.pc p, cfg.active p with
      | .writeRet _, some op | .readRet _, some op =>
          let t' := cfg.stepIdx + 1
          if h : op.iv.startCfg ≤ t' then
            some { cfg with
              pc := Function.update cfg.pc p .idle, stepIdx := t',
              active := Function.update cfg.active p none,
              done := cfg.done ++ [{ op with iv := ⟨op.iv.startCfg, some t', fun _ he => by cases he; exact h⟩ }] }
          else none
      | _, _ => none

/-- Execute a trace of Algorithm 1 actions from `cfg`. -/
def execAlg1 {P : Type} [DecidableEq P] : Alg1Cfg P → List (Alg1Act P) → Option (Alg1Cfg P)
  | cfg, [] => some cfg
  | cfg, a :: rest => match stepAlg1 cfg a with | some cfg' => execAlg1 cfg' rest | none => none

/-- Concatenation law for `execAlg1`. -/
theorem execAlg1_append {P : Type} [DecidableEq P] (cfg : Alg1Cfg P) (tr₁ tr₂ : List (Alg1Act P)) :
    execAlg1 cfg (tr₁ ++ tr₂) =
      match execAlg1 cfg tr₁ with | some cfg₁ => execAlg1 cfg₁ tr₂ | none => none := by
  induction tr₁ generalizing cfg with
  | nil => simp [execAlg1]
  | cons a rest ih => simp only [List.cons_append, execAlg1]; cases stepAlg1 cfg a <;> simp [ih]

/-- Inductive invariant of Algorithm 1 supporting Observations 1–2, Lemma 5, and Theorem 4. -/
structure Alg1Inv {P : Type} (cfg : Alg1Cfg P) : Prop where
  hpc : ∀ p v tmp, cfg.pc p = .writeCas v tmp → tmp < v ∧ tmp ≤ cfg.reg
  hcasBound : ∀ ev ∈ cfg.casLog, ev.stepIdx ≤ cfg.stepIdx ∧ ev.oldVal ≤ ev.newVal ∧ ev.newVal ≤ cfg.reg
  hregLast : (cfg.casLog = [] ∧ cfg.reg = 0) ∨
    (∃ hpos : 0 < cfg.casLog.length, (cfg.casLog[cfg.casLog.length - 1]'(by omega)).newVal = cfg.reg)
  hcasChain : ∀ i (hi : i + 1 < cfg.casLog.length),
    (cfg.casLog[i + 1]'hi).oldVal = (cfg.casLog[i]'(by omega)).newVal ∧
    (cfg.casLog[i]'(by omega)).stepIdx < (cfg.casLog[i + 1]'hi).stepIdx
  hopBounds : ∀ op, cfg.allOps op → op.iv.startCfg ≤ cfg.stepIdx ∧ (∀ e, op.iv.endCfg = some e → e ≤ cfg.stepIdx)
  hdoneComp : ∀ op ∈ cfg.done, op.iv.endCfg.isSome
  hactiveMatch : ∀ p, (cfg.pc p = .idle ↔ cfg.active p = none) ∧
    ∀ op, cfg.active p = some op → op.client = p ∧ op.iv.endCfg = none ∧
      (op.isWrite = true → (∃ v, cfg.pc p = .writeRead v ∧ op.val = v) ∨
        (∃ v tmp, cfg.pc p = .writeCas v tmp ∧ op.val = v) ∨
        (∃ v, cfg.pc p = .writeRet v ∧ op.val = v ∧ ∃ t3 u, op.lastLine3 = some (t3, u) ∧ op.val ≤ u)) ∧
      (op.isWrite = false →
        cfg.pc p = .readCas ∨ (∃ tmp, cfg.pc p = .readRet tmp ∧ op.val = tmp ∧ op.line8.isSome))
  hline3Ev : ∀ op, cfg.allOps op → ∀ t3 u, op.lastLine3 = some (t3, u) →
    op.iv.contains t3 ∧ ∃ ev ∈ cfg.casLog, ev.stepIdx = t3 ∧ ev.oldVal = u ∧ ev.newVal = u
  hline6Ev : ∀ op, cfg.allOps op → ∀ t6, op.lastSuccLine6 = some t6 →
    op.isWrite = true ∧ op.iv.contains t6 ∧
    ∃ ev ∈ cfg.casLog, ev.stepIdx = t6 ∧ ev.newVal = op.val ∧ ev.succeeded = true
  hcompWrite : ∀ op, cfg.allOps op → op.isWrite = true → op.iv.endCfg.isSome →
    op.lastSuccLine6.isSome ∨ ∃ t3 u, op.lastLine3 = some (t3, u) ∧ op.val ≤ u
  hline8Ev : ∀ op, cfg.allOps op →
    (∀ t8, op.line8 = some t8 → op.isWrite = false ∧ op.iv.contains t8 ∧
      ∃ ev ∈ cfg.casLog, ev.stepIdx = t8 ∧ ev.oldVal = op.val ∧ ev.newVal = op.val) ∧
    (op.isWrite = false → op.iv.endCfg.isSome → op.line8.isSome)
  hvalOrigin : ∀ ev ∈ cfg.casLog, 0 < ev.newVal →
    ∃ op, cfg.allOps op ∧ op.isWrite = true ∧ op.val = ev.newVal ∧ ∃ t6, op.lastSuccLine6 = some t6 ∧ t6 ≤ ev.stepIdx
  holdOrigin : ∀ ev ∈ cfg.casLog, 0 < ev.oldVal →
    ∃ op, cfg.allOps op ∧ op.isWrite = true ∧ op.val = ev.oldVal ∧ ∃ t6, op.lastSuccLine6 = some t6 ∧ t6 < ev.stepIdx

/-- Monotonicity of `casLog` values along `Alg1Inv`. -/
theorem alg1Inv_casLog_mono {P : Type} {cfg : Alg1Cfg P} (hinv : Alg1Inv cfg)
    {i j : ℕ} (hij : i ≤ j) (hj : j < cfg.casLog.length) :
    (cfg.casLog[i]'(Nat.lt_of_le_of_lt hij hj)).newVal ≤ (cfg.casLog[j]'hj).newVal ∧
    (i < j → (cfg.casLog[i]'(Nat.lt_of_le_of_lt hij hj)).newVal ≤ (cfg.casLog[j]'hj).oldVal ∧
      (cfg.casLog[i]'(Nat.lt_of_le_of_lt hij hj)).stepIdx < (cfg.casLog[j]'hj).stepIdx) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; induction d with
  | zero => exact ⟨le_refl _, fun h => by omega⟩
  | succ d ih =>
    obtain ⟨hmonoPrev, hstrictPrev⟩ := ih (by omega) (by omega)
    have hch := hinv.hcasChain (i + d) hj
    have hbd := hinv.hcasBound (cfg.casLog[i + d + 1]'hj) (List.getElem_mem hj)
    have hIdx : cfg.casLog[i + (d + 1)]'hj = cfg.casLog[i + d + 1]'(by omega) := by congr 1
    rw [hIdx]
    refine ⟨le_trans hmonoPrev (by rw [← hch.1]; exact hbd.2.1), fun _ => ⟨by rw [hch.1]; exact hmonoPrev, ?_⟩⟩
    by_cases hd0 : d = 0
    · subst hd0; simpa using hch.2
    · exact Nat.lt_trans (hstrictPrev (by omega)).2 hch.2

private theorem casChain_snoc {P : Type} {cfg : Alg1Cfg P} (hinv : Alg1Inv cfg)
    (evNew : Alg1CasEvent) (hstep : evNew.stepIdx = cfg.stepIdx + 1) (hold : evNew.oldVal = cfg.reg) :
    ∀ i (hi : i + 1 < (cfg.casLog ++ [evNew]).length),
      ((cfg.casLog ++ [evNew])[i + 1]'hi).oldVal = ((cfg.casLog ++ [evNew])[i]'(by omega)).newVal ∧
      ((cfg.casLog ++ [evNew])[i]'(by omega)).stepIdx < ((cfg.casLog ++ [evNew])[i + 1]'hi).stepIdx := by
  intro i hi; rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i + 1 < cfg.casLog.length
  · simp only [List.getElem_append_left hilt, List.getElem_append_left (Nat.lt_of_succ_lt hilt)]
    exact hinv.hcasChain i hilt
  · have hposL : 0 < cfg.casLog.length := by omega
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp only [show i + 1 - cfg.casLog.length = 0 by omega, List.getElem_cons_zero]
    rcases hinv.hregLast with ⟨hnil, _⟩ | ⟨_, hlast⟩
    · simp [hnil] at hposL
    · have hbd := (hinv.hcasBound (cfg.casLog[i]'(by omega)) (List.getElem_mem (by omega))).1
      have hleEq : cfg.casLog[i]'(by omega) = cfg.casLog[cfg.casLog.length - 1]'(by omega) := by congr 1; omega
      exact ⟨by rw [hold, ← hlast, hleEq], by rw [hstep]; omega⟩

/-- Single-step preservation of `Alg1Inv` under `stepAlg1`. -/
theorem stepAlg1_preserves_inv {P : Type} [DecidableEq P] {cfg cfg' : Alg1Cfg P} {a : Alg1Act P}
    (hinv : Alg1Inv cfg) (hstep : stepAlg1 cfg a = some cfg') : Alg1Inv cfg' ∧ cfg.reg ≤ cfg'.reg := by
  have hregValOrigin : ∀ t, cfg.stepIdx < t → 0 < cfg.reg →
      ∃ op, cfg.allOps op ∧ op.isWrite = true ∧ op.val = cfg.reg ∧ ∃ t6, op.lastSuccLine6 = some t6 ∧ t6 < t := by
    intro t ht hpos; rcases hinv.hregLast with ⟨_, h0⟩ | ⟨hposL, hlast⟩
    · omega
    · let evL := cfg.casLog[cfg.casLog.length - 1]'(by omega)
      obtain ⟨op, hop, hwr, hval, t6, ht6, hle⟩ := hinv.hvalOrigin evL (List.getElem_mem _) (by rw [hlast]; exact hpos)
      have hbd := (hinv.hcasBound evL (List.getElem_mem _)).1
      exact ⟨op, hop, hwr, by rw [hval, hlast], t6, ht6, by omega⟩
  have hinvoke : ∀ (p : P) (nextPC : Alg1PC) (newOp : Alg1OpRec P),
      cfg.pc p = .idle → nextPC ≠ .idle → (∀ v' tmp, nextPC ≠ .writeCas v' tmp) →
      newOp.client = p → newOp.iv = ⟨cfg.stepIdx + 1, none, fun _ h => by cases h⟩ →
      newOp.lastLine3 = none → newOp.lastSuccLine6 = none → newOp.line8 = none →
      ((newOp.isWrite = true → ∃ v, nextPC = .writeRead v ∧ newOp.val = v) ∧
       (newOp.isWrite = false → nextPC = .readCas)) →
      Alg1Inv ⟨cfg.reg, Function.update cfg.pc p nextPC, cfg.stepIdx + 1,
        Function.update cfg.active p (some newOp), cfg.done, cfg.casLog⟩ := by
    intro p nextPC newOp hpc hni hncas hcl hiv hl3 hl6 hl8 hm
    have hnoneP : cfg.active p = none := (hinv.hactiveMatch p).1.1 hpc
    let c1 : Alg1Cfg P := ⟨cfg.reg, Function.update cfg.pc p nextPC, cfg.stepIdx + 1,
      Function.update cfg.active p (some newOp), cfg.done, cfg.casLog⟩
    have hsub : ∀ op, cfg.allOps op → c1.allOps op := by
      rintro op (hd | ⟨q, hq⟩); exact Or.inl hd
      have hqp : q ≠ p := fun h => by subst h; rw [hnoneP] at hq; cases hq
      exact Or.inr ⟨q, by simp [c1, Function.update_of_ne hqp, hq]⟩
    have hcases : ∀ op, c1.allOps op → cfg.allOps op ∨ op = newOp := by
      rintro op (hd | ⟨q, hq⟩); exact Or.inl (Or.inl hd)
      dsimp only [c1] at hq; by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq; exact Or.inr hq.symm
      · rw [Function.update_of_ne hqp] at hq; exact Or.inl (Or.inr ⟨q, hq⟩)
    exact ⟨fun q v' tmp hq => by
        dsimp only at hq ⊢; by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self] at hq; exact False.elim (hncas v' tmp hq)
        · rw [Function.update_of_ne hqp] at hq; exact hinv.hpc q v' tmp hq,
      fun ev hev => by dsimp only at hev ⊢; have h := hinv.hcasBound ev hev; exact ⟨by omega, h.2.1, h.2.2⟩,
      hinv.hregLast, hinv.hcasChain,
      fun op hop => by
        dsimp only; rcases hcases op hop with hop | rfl
        · have h := hinv.hopBounds op hop; exact ⟨by omega, fun e he => by have := h.2 e he; omega⟩
        · rw [hiv]; exact ⟨le_refl _, fun _ h => by cases h⟩,
      hinv.hdoneComp,
      fun q => by
        dsimp only; by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
          exact ⟨⟨fun h => False.elim (hni h), fun h => by cases h⟩, fun op hop => by
            cases hop; exact ⟨hcl, by rw [hiv], fun hw => Or.inl (hm.1 hw), fun hr => Or.inl (hm.2 hr)⟩⟩
        · simp only [Function.update_of_ne hqp]; exact hinv.hactiveMatch q,
      fun op hop t3 u ht3 => by
        rcases hcases op hop with hop | rfl; exact hinv.hline3Ev op hop t3 u ht3; simp [hl3] at ht3,
      fun op hop t6 ht6 => by
        rcases hcases op hop with hop | rfl; exact hinv.hline6Ev op hop t6 ht6; simp [hl6] at ht6,
      fun op hop hw hc => by
        rcases hcases op hop with hop | rfl; exact hinv.hcompWrite op hop hw hc; simp [hiv] at hc,
      fun op hop => by
        rcases hcases op hop with hop | rfl; exact hinv.hline8Ev op hop
        exact ⟨fun _ h => by simp [hl8] at h, fun _ h => by simp [hiv] at h⟩,
      fun ev hev hp => let ⟨op, hop, hr⟩ := hinv.hvalOrigin ev hev hp; ⟨op, hsub op hop, hr⟩,
      fun ev hev hp => let ⟨op, hop, hr⟩ := hinv.holdOrigin ev hev hp; ⟨op, hsub op hop, hr⟩⟩
  have hcasStep : ∀ (p : P) (newReg : ℕ) (nextPC : Alg1PC) (op0 op1 : Alg1OpRec P) (evNew : Alg1CasEvent),
      cfg.active p = some op0 → cfg.reg ≤ newReg → op1.iv = op0.iv →
      evNew.stepIdx = cfg.stepIdx + 1 → evNew.oldVal = cfg.reg → evNew.newVal = newReg →
      (∀ v' tmp, nextPC = .writeCas v' tmp → tmp < v' ∧ tmp ≤ newReg) →
      (nextPC ≠ .idle ∧ op1.client = p ∧
        (op1.isWrite = true → (∃ v, nextPC = .writeRead v ∧ op1.val = v) ∨
          (∃ v tmp, nextPC = .writeCas v tmp ∧ op1.val = v) ∨
          (∃ v, nextPC = .writeRet v ∧ op1.val = v ∧ ∃ t3 u, op1.lastLine3 = some (t3, u) ∧ op1.val ≤ u)) ∧
        (op1.isWrite = false →
          nextPC = .readCas ∨ (∃ tmp, nextPC = .readRet tmp ∧ op1.val = tmp ∧ op1.line8.isSome))) →
      (∀ t3 u, op1.lastLine3 = some (t3, u) → op1.iv.contains t3 ∧
        ∃ ev ∈ cfg.casLog ++ [evNew], ev.stepIdx = t3 ∧ ev.oldVal = u ∧ ev.newVal = u) →
      (∀ t6, op1.lastSuccLine6 = some t6 → op1.isWrite = true ∧ op1.iv.contains t6 ∧
        ∃ ev ∈ cfg.casLog ++ [evNew], ev.stepIdx = t6 ∧ ev.newVal = op1.val ∧ ev.succeeded = true) →
      (∀ t8, op1.line8 = some t8 → op1.isWrite = false ∧ op1.iv.contains t8 ∧
        ∃ ev ∈ cfg.casLog ++ [evNew], ev.stepIdx = t8 ∧ ev.oldVal = op1.val ∧ ev.newVal = op1.val) →
      (∀ t6, op0.isWrite = true → op0.lastSuccLine6 = some t6 →
        op1.isWrite = true ∧ op1.val = op0.val ∧ op1.lastSuccLine6 = some t6) →
      (0 < newReg → (newReg = cfg.reg) ∨
        (op1.isWrite = true ∧ op1.val = newReg ∧ ∃ t6, op1.lastSuccLine6 = some t6 ∧ t6 ≤ cfg.stepIdx + 1)) →
      Alg1Inv ⟨newReg, Function.update cfg.pc p nextPC, cfg.stepIdx + 1,
        Function.update cfg.active p (some op1), cfg.done, cfg.casLog ++ [evNew]⟩ := by
    intro p newReg nextPC op0 op1 evNew hact hregLe hiv1 hstE holdE hnewE hpcP hactP hl3P hl6P hl8P hkeep0 hvalNew
    have hm0 := (hinv.hactiveMatch p).2 op0 hact
    let c1 : Alg1Cfg P := ⟨newReg, Function.update cfg.pc p nextPC, cfg.stepIdx + 1,
      Function.update cfg.active p (some op1), cfg.done, cfg.casLog ++ [evNew]⟩
    have hcases : ∀ op, c1.allOps op → cfg.allOps op ∨ op = op1 := by
      rintro op (hd | ⟨q, hq⟩); exact Or.inl (Or.inl hd)
      dsimp only [c1] at hq; by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq; exact Or.inr hq.symm
      · rw [Function.update_of_ne hqp] at hq; exact Or.inl (Or.inr ⟨q, hq⟩)
    have hlft : ∀ x, cfg.allOps x → x.isWrite = true → ∀ t6, x.lastSuccLine6 = some t6 →
        ∃ op, c1.allOps op ∧ op.isWrite = true ∧ op.val = x.val ∧ op.lastSuccLine6 = some t6 := by
      rintro x (hd | ⟨q, hq⟩) hw t6 ht6; exact ⟨x, Or.inl hd, hw, rfl, ht6⟩
      by_cases hqp : q = p
      · subst hqp; rw [hact] at hq; cases hq
        exact ⟨op1, Or.inr ⟨q, by simp [c1]⟩, hkeep0 t6 hw ht6⟩
      · exact ⟨x, Or.inr ⟨q, by simp [c1, Function.update_of_ne hqp, hq]⟩, hw, rfl, ht6⟩
    exact ⟨fun q v' tmp hq => by
        dsimp only at hq ⊢; by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self] at hq; exact hpcP v' tmp hq
        · rw [Function.update_of_ne hqp] at hq; have h := hinv.hpc q v' tmp hq; exact ⟨h.1, le_trans h.2 hregLe⟩,
      fun ev hev => by
        dsimp only at hev ⊢; rcases List.mem_append.1 hev with hev | hev
        · have h := hinv.hcasBound ev hev; exact ⟨by omega, h.2.1, le_trans h.2.2 hregLe⟩
        · simp only [List.mem_singleton] at hev; subst hev; exact ⟨le_of_eq hstE, by omega, le_of_eq hnewE⟩,
      Or.inr ⟨by simp, by simp [List.getElem_append_right, hnewE]⟩, casChain_snoc hinv evNew hstE holdE,
      fun op hop => by
        dsimp only; rcases hcases op hop with hop | rfl
        · have h := hinv.hopBounds op hop; exact ⟨by omega, fun e he => by have := h.2 e he; omega⟩
        · have h := hinv.hopBounds op0 (Or.inr ⟨p, hact⟩)
          exact ⟨by rw [hiv1]; omega, fun e he => by rw [hiv1, hm0.2.1] at he; cases he⟩,
      hinv.hdoneComp,
      fun q => by
        dsimp only; by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
          exact ⟨⟨fun h => False.elim (hactP.1 h), fun h => by cases h⟩,
            fun op hop => by cases hop; exact ⟨hactP.2.1, by rw [hiv1, hm0.2.1], hactP.2.2.1, hactP.2.2.2⟩⟩
        · simp only [Function.update_of_ne hqp]; exact hinv.hactiveMatch q,
      fun op hop t3 u ht3 => by
        rcases hcases op hop with hop | rfl
        · obtain ⟨hc, ev, hev, hr⟩ := hinv.hline3Ev op hop t3 u ht3; exact ⟨hc, ev, List.mem_append_left _ hev, hr⟩
        · exact hl3P t3 u ht3,
      fun op hop t6 ht6 => by
        rcases hcases op hop with hop | rfl
        · obtain ⟨hw, hc, ev, hev, hr⟩ := hinv.hline6Ev op hop t6 ht6
          exact ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩
        · exact hl6P t6 ht6,
      (fun op hop hw hc => by
        rcases hcases op hop with hop | rfl; exact hinv.hcompWrite op hop hw hc; rw [hiv1, hm0.2.1] at hc; cases hc),
      fun op hop => by
        rcases hcases op hop with hop | rfl
        · exact ⟨fun t8 ht8 => let ⟨hw, hc, ev, hev, hr⟩ := (hinv.hline8Ev op hop).1 t8 ht8
            ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩, (hinv.hline8Ev op hop).2⟩
        · exact ⟨hl8P, fun _ hc => by rw [hiv1, hm0.2.1] at hc; cases hc⟩,
      fun ev hev hp => by
        rcases List.mem_append.1 hev with hev | hev
        · obtain ⟨x, hx, hwr, hval, t6, ht6, hle⟩ := hinv.hvalOrigin ev hev hp
          obtain ⟨op, hop, h1, h2, h3⟩ := hlft x hx hwr t6 ht6; exact ⟨op, hop, h1, h2.trans hval, t6, h3, hle⟩
        · simp only [List.mem_singleton] at hev; subst hev; rw [hnewE] at hp ⊢; rw [hstE]
          rcases hvalNew hp with hsame | ⟨hwr1, hv1, t6, ht6, hle⟩
          · rw [hsame] at hp ⊢
            obtain ⟨x, hx, hwr, hval, t6, ht6, hlt⟩ := hregValOrigin (cfg.stepIdx + 1) (by omega) hp
            obtain ⟨op, hop, h1, h2, h3⟩ := hlft x hx hwr t6 ht6
            exact ⟨op, hop, h1, h2.trans hval, t6, h3, le_of_lt hlt⟩
          · exact ⟨op1, Or.inr ⟨p, by simp⟩, hwr1, hv1, t6, ht6, hle⟩,
      fun ev hev hp => by
        rcases List.mem_append.1 hev with hev | hev
        · obtain ⟨x, hx, hwr, hval, t6, ht6, hlt⟩ := hinv.holdOrigin ev hev hp
          obtain ⟨op, hop, h1, h2, h3⟩ := hlft x hx hwr t6 ht6; exact ⟨op, hop, h1, h2.trans hval, t6, h3, hlt⟩
        · simp only [List.mem_singleton] at hev; subst hev; rw [holdE] at hp ⊢; rw [hstE]
          obtain ⟨x, hx, hwr, hval, t6, ht6, hlt⟩ := hregValOrigin (cfg.stepIdx + 1) (by omega) hp
          obtain ⟨op, hop, h1, h2, h3⟩ := hlft x hx hwr t6 ht6; exact ⟨op, hop, h1, h2.trans hval, t6, h3, hlt⟩⟩
  cases a with
  | invokeWrite p v =>
    simp only [stepAlg1] at hstep; cases hpc : cfg.pc p <;> simp [hpc] at hstep; subst hstep
    exact ⟨hinvoke p (.writeRead v) _ hpc (by simp) (by simp) rfl rfl rfl rfl rfl
      ⟨fun _ => ⟨v, rfl, rfl⟩, fun h => by cases h⟩, le_refl _⟩
  | invokeRead p =>
    simp only [stepAlg1] at hstep; cases hpc : cfg.pc p <;> simp [hpc] at hstep; subst hstep
    exact ⟨hinvoke p .readCas _ hpc (by simp) (by simp) rfl rfl rfl rfl rfl
      ⟨(fun h => by cases h), fun _ => rfl⟩, le_refl _⟩
  | stepCAS p =>
    simp only [stepAlg1] at hstep; cases hpc : cfg.pc p with
    | idle | writeRet _ | readRet _ => simp [hpc] at hstep
    | writeRead v =>
      cases hact : cfg.active p with
      | none => simp [hpc, hact] at hstep
      | some op0 =>
        simp only [hpc, hact, Option.some.injEq] at hstep; subst hstep
        have hres1 : (valueCAS cfg.reg 0 0).1 = cfg.reg := by unfold valueCAS; split_ifs <;> omega
        have hm0 := (hinv.hactiveMatch p).2 op0 hact
        have hwr0 : op0.isWrite = true := by
          cases hw : op0.isWrite; rcases hm0.2.2.2 hw with h | ⟨_, h, _, _⟩ <;> rw [hpc] at h <;> cases h; rfl
        have hval0 : op0.val = v := by
          rcases hm0.2.2.1 hwr0 with ⟨_, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _, _⟩ <;> rw [hpc] at h1 <;> cases h1
          exact h2
        let op1 : Alg1OpRec P := { op0 with lastLine3 := some (cfg.stepIdx + 1, cfg.reg) }
        exact ⟨hcasStep p _ _ op0 op1 _ hact (by rw [hres1]) rfl rfl rfl rfl
          (fun v' tmp hq => by
            simp only [valueCAS] at hq; by_cases hv : v ≤ cfg.reg; simp [hv] at hq
            simp only [hv, ↓reduceIte] at hq; cases hq; exact ⟨by omega, by rw [hres1]⟩)
          ⟨by split_ifs <;> simp, hm0.1, fun _ => by
            by_cases hv : v ≤ cfg.reg
            · right; right
              exact ⟨v, by simp [valueCAS, hv], hval0, cfg.stepIdx + 1, cfg.reg, rfl, by rw [hval0]; exact hv⟩
            · right; left; exact ⟨v, cfg.reg, by simp [valueCAS, hv], hval0⟩, fun h => by simp [op1, hwr0] at h⟩
          (fun t3 u ht3 => by
            simp only [op1, Option.some.injEq, Prod.mk.injEq] at ht3; obtain ⟨rfl, rfl⟩ := ht3
            have hst := (hinv.hopBounds op0 (Or.inr ⟨p, hact⟩)).1
            exact ⟨⟨by dsimp only [op1]; omega, fun e he => by simp [op1, hm0.2.1] at he⟩, _,
              List.mem_append_right _ List.mem_cons_self, rfl, rfl, hres1⟩)
          (fun t6 ht6 => let ⟨hw, hc, ev, hev, hr⟩ := hinv.hline6Ev op0 (Or.inr ⟨p, hact⟩) t6 ht6
            ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun t8 ht8 => let ⟨hw, hc, ev, hev, hr⟩ := (hinv.hline8Ev op0 (Or.inr ⟨p, hact⟩)).1 t8 ht8
            ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun _ hw ht6 => ⟨hw, rfl, ht6⟩) (fun _ => Or.inl hres1), by rw [hres1]⟩
    | writeCas v tmp =>
      cases hact : cfg.active p with
      | none => simp [hpc, hact] at hstep
      | some op0 =>
        simp only [hpc, hact, Option.some.injEq] at hstep; subst hstep
        have htmpLt := hinv.hpc p v tmp hpc
        have hregLe : cfg.reg ≤ (valueCAS cfg.reg tmp v).1 := by unfold valueCAS; split_ifs <;> omega
        have hm0 := (hinv.hactiveMatch p).2 op0 hact
        have hwr0 : op0.isWrite = true := by
          cases hw : op0.isWrite; rcases hm0.2.2.2 hw with h | ⟨_, h, _, _⟩ <;> rw [hpc] at h <;> cases h; rfl
        have hval0 : op0.val = v := by
          rcases hm0.2.2.1 hwr0 with ⟨_, h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, _, _⟩ <;> rw [hpc] at h1 <;> cases h1
          exact h2
        let succ := decide (cfg.reg = tmp)
        let op1 : Alg1OpRec P := if succ then { op0 with lastSuccLine6 := some (cfg.stepIdx + 1) } else op0
        exact ⟨hcasStep p _ _ op0 op1 _ hact hregLe (by dsimp only [op1]; split_ifs <;> rfl) rfl rfl rfl
          (fun _ _ h => by cases h)
          ⟨by simp, by dsimp only [op1]; split_ifs <;> exact hm0.1,
            fun _ => Or.inl ⟨v, rfl, by dsimp only [op1]; split_ifs <;> exact hval0⟩,
            fun h => by dsimp only [op1] at h; split_ifs at h <;> simp [hwr0] at h⟩
          (fun t3 u ht3 => by
            have ht3' : op0.lastLine3 = some (t3, u) := by dsimp only [op1] at ht3; split_ifs at ht3 <;> exact ht3
            obtain ⟨hc, ev, hev, hr⟩ := hinv.hline3Ev op0 (Or.inr ⟨p, hact⟩) t3 u ht3'
            exact ⟨by dsimp only [op1]; split_ifs <;> exact hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun t6 ht6 => by
            dsimp only [op1] at ht6 ⊢; split_ifs with hsu
            · simp only [hsu, ↓reduceIte, Option.some.injEq] at ht6; subst ht6
              have hst := (hinv.hopBounds op0 (Or.inr ⟨p, hact⟩)).1
              have hregEq : cfg.reg = tmp := by simpa [succ] using hsu
              exact ⟨hwr0, ⟨by show op0.iv.startCfg ≤ cfg.stepIdx + 1; omega, fun e he => by simp [hm0.2.1] at he⟩,
                _, List.mem_append_right _ List.mem_cons_self, rfl, by simp [valueCAS, hregEq, hval0], hsu⟩
            · simp only [hsu] at ht6; obtain ⟨hw, hc, ev, hev, hr⟩ := hinv.hline6Ev op0 (Or.inr ⟨p, hact⟩) t6 ht6
              exact ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun t8 ht8 => by
            have ht8' : op0.line8 = some t8 := by dsimp only [op1] at ht8; split_ifs at ht8 <;> exact ht8
            obtain ⟨hw, hc, ev, hev, hr⟩ := (hinv.hline8Ev op0 (Or.inr ⟨p, hact⟩)).1 t8 ht8'
            dsimp only [op1]; split_ifs <;> exact ⟨hw, hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun t6 _ ht6 => by
            by_cases hsu : succ = true
            · obtain ⟨_, _, ev6, hev6, _, hnew6, _⟩ := hinv.hline6Ev op0 (Or.inr ⟨p, hact⟩) t6 ht6
              have hbd6 := (hinv.hcasBound ev6 hev6).2.2; have hregEq : cfg.reg = tmp := by simpa [succ] using hsu
              omega
            · exact ⟨by simp [op1, hsu, hwr0], by simp [op1, hsu], by simp [op1, hsu, ht6]⟩)
          (fun _ => by
            by_cases hsu : succ = true
            · have hregEq : cfg.reg = tmp := by simpa [succ] using hsu
              exact Or.inr ⟨by simp [op1, hsu, hwr0], by simp [op1, hsu, hval0, valueCAS, hregEq],
                cfg.stepIdx + 1, by simp [op1, hsu], le_refl _⟩
            · have hne : cfg.reg ≠ tmp := by simpa [succ] using hsu
              exact Or.inl (by simp [valueCAS, hne])), hregLe⟩
    | readCas =>
      cases hact : cfg.active p with
      | none => simp [hpc, hact] at hstep
      | some op0 =>
        simp only [hpc, hact, Option.some.injEq] at hstep; subst hstep
        have hres1 : (valueCAS cfg.reg 0 0).1 = cfg.reg := by unfold valueCAS; split_ifs <;> omega
        have hm0 := (hinv.hactiveMatch p).2 op0 hact
        have hrd0 : op0.isWrite = false := by
          cases hw : op0.isWrite; rfl
          rcases hm0.2.2.1 hw with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ <;> rw [hpc] at h <;> cases h
        let op1 : Alg1OpRec P := { op0 with val := cfg.reg, line8 := some (cfg.stepIdx + 1) }
        exact ⟨hcasStep p _ _ op0 op1 _ hact (by rw [hres1]) rfl rfl rfl rfl (fun _ _ h => by cases h)
          ⟨by simp, hm0.1, fun h => by simp [op1, hrd0] at h, fun _ => Or.inr ⟨cfg.reg, by simp [valueCAS], rfl, rfl⟩⟩
          (fun t3 u ht3 => let ⟨hc, ev, hev, hr⟩ := hinv.hline3Ev op0 (Or.inr ⟨p, hact⟩) t3 u ht3
            ⟨hc, ev, List.mem_append_left _ hev, hr⟩)
          (fun t6 ht6 => by have := (hinv.hline6Ev op0 (Or.inr ⟨p, hact⟩) t6 ht6).1; simp [hrd0] at this)
          (fun t8 ht8 => by
            simp only [op1, Option.some.injEq] at ht8; subst ht8; have hst := (hinv.hopBounds op0 (Or.inr ⟨p, hact⟩)).1
            exact ⟨hrd0, ⟨by dsimp only [op1]; omega, fun e he => by simp [op1, hm0.2.1] at he⟩, _,
              List.mem_append_right _ List.mem_cons_self, rfl, rfl, hres1⟩)
          (fun _ hw _ => by simp [hrd0] at hw) (fun _ => Or.inl hres1), by rw [hres1]⟩
  | returnOp p =>
    simp only [stepAlg1] at hstep; cases hact : cfg.active p with
    | none => cases hpc : cfg.pc p <;> simp [hpc, hact] at hstep
    | some op0 =>
      have hret : (∃ v, cfg.pc p = .writeRet v) ∨ (∃ tmp, cfg.pc p = .readRet tmp) := by
        cases hpc : cfg.pc p with
        | writeRet v => exact Or.inl ⟨v, rfl⟩ | readRet tmp => exact Or.inr ⟨tmp, rfl⟩ | _ => simp [hpc, hact] at hstep
      have hst0 : op0.iv.startCfg ≤ cfg.stepIdx + 1 := by have := (hinv.hopBounds op0 (Or.inr ⟨p, hact⟩)).1; omega
      let opDone : Alg1OpRec P :=
        { op0 with iv := ⟨op0.iv.startCfg, some (cfg.stepIdx + 1), fun _ he => by cases he; exact hst0⟩ }
      let c1 : Alg1Cfg P := ⟨cfg.reg, Function.update cfg.pc p .idle, cfg.stepIdx + 1,
        Function.update cfg.active p none, cfg.done ++ [opDone], cfg.casLog⟩
      have hcfg' : cfg' = c1 := by
        rcases hret with ⟨v, hpc⟩ | ⟨tmp, hpc⟩ <;> simp [hpc, hact, hst0] at hstep <;> exact hstep.symm
      subst hcfg'; have hm0 := (hinv.hactiveMatch p).2 op0 hact
      have hcases : ∀ op, c1.allOps op → cfg.allOps op ∨ op = opDone := by
        rintro op (hd | ⟨q, hq⟩)
        · rcases List.mem_append.1 hd with hd | hd
          · exact Or.inl (Or.inl hd)
          · simp only [List.mem_singleton] at hd; exact Or.inr hd
        · dsimp only [c1] at hq; by_cases hqp : q = p; subst hqp; simp at hq
          rw [Function.update_of_ne hqp] at hq; exact Or.inl (Or.inr ⟨q, hq⟩)
      have hlft : ∀ x, cfg.allOps x → ∃ op, c1.allOps op ∧
          op.isWrite = x.isWrite ∧ op.val = x.val ∧ op.lastSuccLine6 = x.lastSuccLine6 := by
        rintro x (hd | ⟨q, hq⟩); exact ⟨x, Or.inl (List.mem_append_left _ hd), rfl, rfl, rfl⟩
        by_cases hqp : q = p
        · subst hqp; rw [hact] at hq; cases hq
          exact ⟨opDone, Or.inl (List.mem_append_right _ List.mem_cons_self), rfl, rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨q, by simp [c1, Function.update_of_ne hqp, hq]⟩, rfl, rfl, rfl⟩
      exact ⟨⟨fun q v' tmp hq => by
          dsimp only [c1] at hq ⊢; by_cases hqp : q = p; subst hqp; simp [Function.update_self] at hq
          rw [Function.update_of_ne hqp] at hq; exact hinv.hpc q v' tmp hq,
        fun ev hev => by dsimp only [c1] at hev ⊢; have h := hinv.hcasBound ev hev; exact ⟨by omega, h.2.1, h.2.2⟩,
        hinv.hregLast, hinv.hcasChain,
        fun op hop => by
          dsimp only [c1]; rcases hcases op hop with hop | rfl
          · have h := hinv.hopBounds op hop; exact ⟨by omega, fun e he => by have := h.2 e he; omega⟩
          · exact ⟨hst0, fun e he => by cases he; exact le_refl _⟩,
        fun op hop => by
          rcases List.mem_append.1 hop with hop | hop; exact hinv.hdoneComp op hop
          simp only [List.mem_singleton] at hop; subst hop; rfl,
        fun q => by
          dsimp only [c1]; by_cases hqp : q = p
          · subst hqp; rw [Function.update_self, Function.update_self]
            exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => by cases h⟩
          · simp only [Function.update_of_ne hqp]; exact hinv.hactiveMatch q,
        fun op hop t3 u ht3 => by
          rcases hcases op hop with hop | rfl; exact hinv.hline3Ev op hop t3 u ht3
          obtain ⟨hc, ev, hev, hr⟩ := hinv.hline3Ev op0 (Or.inr ⟨p, hact⟩) t3 u ht3
          have hbd := (hinv.hcasBound ev hev).1; exact ⟨⟨hc.1, fun e he => by cases he; omega⟩, ev, hev, hr⟩,
        fun op hop t6 ht6 => by
          rcases hcases op hop with hop | rfl; exact hinv.hline6Ev op hop t6 ht6
          obtain ⟨hw, hc, ev, hev, hr⟩ := hinv.hline6Ev op0 (Or.inr ⟨p, hact⟩) t6 ht6
          have hbd := (hinv.hcasBound ev hev).1; exact ⟨hw, ⟨hc.1, fun e he => by cases he; omega⟩, ev, hev, hr⟩,
        (fun op hop hw hc => by
          rcases hcases op hop with hop | rfl; exact hinv.hcompWrite op hop hw hc
          rcases hret with ⟨v, hpc⟩ | ⟨tmp, hpc⟩
          · rcases hm0.2.2.1 hw with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, t3, u, ht3, hle⟩
            · rw [hpc] at h; cases h
            · rw [hpc] at h; cases h
            · exact Or.inr ⟨t3, u, ht3, hle⟩
          · rcases hm0.2.2.1 hw with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ <;> rw [hpc] at h <;> cases h),
        fun op hop => by
          rcases hcases op hop with hop | rfl; exact hinv.hline8Ev op hop
          refine ⟨fun t8 ht8 => ?_, fun hr _ => ?_⟩
          · obtain ⟨hw, hc, ev, hev, hr⟩ := (hinv.hline8Ev op0 (Or.inr ⟨p, hact⟩)).1 t8 ht8
            have hbd := (hinv.hcasBound ev hev).1; exact ⟨hw, ⟨hc.1, fun e he => by cases he; omega⟩, ev, hev, hr⟩
          · rcases hret with ⟨v, hpc⟩ | ⟨tmp, hpc⟩
            · rcases hm0.2.2.2 hr with h | ⟨_, h, _, _⟩ <;> rw [hpc] at h <;> cases h
            · rcases hm0.2.2.2 hr with h | ⟨_, _, _, h8⟩; rw [hpc] at h; cases h; exact h8,
        fun ev hev hp => let ⟨x, hx, hwr, hval, t6, ht6, hle⟩ := hinv.hvalOrigin ev hev hp
          let ⟨op, hop, h1, h2, h3⟩ := hlft x hx
          ⟨op, hop, by rw [h1]; exact hwr, by rw [h2]; exact hval, t6, by rw [h3]; exact ht6, hle⟩,
        fun ev hev hp => let ⟨x, hx, hwr, hval, t6, ht6, hlt⟩ := hinv.holdOrigin ev hev hp
          let ⟨op, hop, h1, h2, h3⟩ := hlft x hx
          ⟨op, hop, by rw [h1]; exact hwr, by rw [h2]; exact hval, t6, by rw [h3]; exact ht6, hlt⟩⟩,
        le_refl _⟩

/-- Every reachable configuration of Algorithm 1 satisfies `Alg1Inv`. -/
theorem execAlg1_inv {P : Type} [DecidableEq P] {tr : List (Alg1Act P)} {cfg : Alg1Cfg P}
    (hex : execAlg1 (initAlg1Cfg P) tr = some cfg) : Alg1Inv cfg := by
  have hallInit : ∀ op, ¬ (initAlg1Cfg P).allOps op := by rintro op (h | ⟨_, h⟩) <;> cases h
  have hgen : ∀ (t : List (Alg1Act P)) (c₁ c₂ : Alg1Cfg P), Alg1Inv c₁ → execAlg1 c₁ t = some c₂ → Alg1Inv c₂ := by
    intro t; induction t with
    | nil => intro _ _ hi hx; simp [execAlg1] at hx; subst hx; exact hi
    | cons a rest ih =>
      intro c₁ c₂ hi hx; simp only [execAlg1] at hx; cases hs : stepAlg1 c₁ a with
      | none => simp [hs] at hx | some cm => simp only [hs] at hx; exact ih cm c₂ (stepAlg1_preserves_inv hi hs).1 hx
  exact hgen tr (initAlg1Cfg P) cfg ⟨(fun _ _ _ h => by simp [initAlg1Cfg] at h), (fun _ h => by cases h),
    Or.inl ⟨rfl, rfl⟩, (fun _ h => by simp [initAlg1Cfg] at h), (fun op h => False.elim (hallInit op h)),
    (fun _ h => by cases h), (fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => by cases h⟩),
    (fun op h => False.elim (hallInit op h)), (fun op h => False.elim (hallInit op h)),
    (fun op h => False.elim (hallInit op h)), (fun op h => False.elim (hallInit op h)),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩ hex

/-- **Observation 1 (Appendix B.1):** After any CAS at index `i`, the immediately following CAS at
index `i + 1` returns `oldVal = ev_i.newVal`. -/
theorem alg1_observation1 {P : Type} [DecidableEq P] {tr : List (Alg1Act P)} {cfg : Alg1Cfg P}
    (hex : execAlg1 (initAlg1Cfg P) tr = some cfg) (i : ℕ) (hi : i + 1 < cfg.casLog.length) :
    (cfg.casLog[i + 1]'hi).oldVal = (cfg.casLog[i]'(by omega)).newVal :=
  ((execAlg1_inv hex).hcasChain i hi).1

/-- **Observation 2 (Appendix B.1):** The values returned by CAS operations in Algorithm 1 are
monotonically non-decreasing across all CAS indices `i ≤ j`. -/
theorem alg1_observation2 {P : Type} [DecidableEq P] {tr : List (Alg1Act P)} {cfg : Alg1Cfg P}
    (hex : execAlg1 (initAlg1Cfg P) tr = some cfg) (i j : ℕ) (hij : i ≤ j) (hj : j < cfg.casLog.length) :
    (cfg.casLog[i]'(Nat.lt_of_le_of_lt hij hj)).oldVal ≤ (cfg.casLog[j]'hj).oldVal := by
  have hinv := execAlg1_inv hex; rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact le_trans (hinv.hcasBound _ (List.getElem_mem (Nat.lt_of_lt_of_le hlt (le_of_lt hj)))).2.1
      ((alg1Inv_casLog_mono hinv hij hj).2 hlt).1

/-- **Definition 4 (Appendix B.1) — Linearization Point of an Operation in Algorithm 1.** -/
def alg1LinPt {P : Type} (op : Alg1OpRec P) : Option LinPt :=
  if op.isWrite then
    match op.lastSuccLine6 with
    | some t6 => some (t6, 0)
    | none => match op.lastLine3 with | some (t3, u) => if op.val ≤ u then some (t3, 0) else none | none => none
  else match op.line8 with | some t8 => some (t8, 0) | none => none

/-- **Lemma 5 (Appendix B.1 — Atomicity / Linearizability of Algorithm 1):** For every finite run
of Algorithm 1 over `V = ℕ`, `alg1LinPt` (Definition 4) linearizes every complete operation inside
its execution interval and satisfies the sequential max-register specification. -/
theorem alg1_lemma5_atomic {P : Type} [DecidableEq P] {tr : List (Alg1Act P)} {cfg : Alg1Cfg P}
    (hex : execAlg1 (initAlg1Cfg P) tr = some cfg) :
    (∀ op, cfg.allOps op → op.iv.endCfg.isSome → (alg1LinPt op).isSome) ∧
    (∀ op, cfg.allOps op → ∀ pt, alg1LinPt op = some pt → op.iv.contains pt.1) ∧
    (∀ op₁ op₂, cfg.allOps op₁ → cfg.allOps op₂ → ∀ pt₁ pt₂,
      alg1LinPt op₁ = some pt₁ → alg1LinPt op₂ = some pt₂ → op₁.iv.precedes op₂.iv → LinPt.lt pt₁ pt₂) ∧
    (∀ mr, cfg.allOps mr → mr.isWrite = false → ∀ ptR, alg1LinPt mr = some ptR →
      (∀ w, cfg.allOps w → w.isWrite = true → ∀ ptW, alg1LinPt w = some ptW → LinPt.lt ptW ptR → w.val ≤ mr.val) ∧
      (0 < mr.val → ∃ w, cfg.allOps w ∧ w.isWrite = true ∧ w.val = mr.val ∧
        ∃ ptW, alg1LinPt w = some ptW ∧ LinPt.lt ptW ptR)) := by
  have hinv := execAlg1_inv hex
  have hcasOrder : ∀ ev₁ ∈ cfg.casLog, ∀ ev₂ ∈ cfg.casLog, ev₁.stepIdx < ev₂.stepIdx → ev₁.newVal ≤ ev₂.oldVal := by
    intro ev₁ h1 ev₂ h2 hlt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h1; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h2
    have hij : i < j := by
      by_contra hge; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
      · exact Nat.lt_irrefl _ hlt
      · have := ((alg1Inv_casLog_mono hinv (le_of_lt hji) hi).2 hji).2; omega
    exact ((alg1Inv_casLog_mono hinv (le_of_lt hij) hj).2 hij).1
  have hcomp : ∀ op, cfg.allOps op → op.iv.endCfg.isSome → (alg1LinPt op).isSome := fun op hop hc => by
    unfold alg1LinPt; cases hw : op.isWrite
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h8 := (hinv.hline8Ev op hop).2 hw hc; cases h : op.line8 <;> simp [h] at h8 ⊢
    · simp only [↓reduceIte]; rcases hinv.hcompWrite op hop hw hc with h6 | ⟨t3, u, ht3, hle⟩
      · cases h : op.lastSuccLine6 <;> simp [h] at h6 ⊢
      · cases h : op.lastSuccLine6 <;> simp [ht3, hle]
  have hcont : ∀ op, cfg.allOps op → ∀ pt, alg1LinPt op = some pt → op.iv.contains pt.1 := fun op hop pt hpt => by
    unfold alg1LinPt at hpt; cases hw : op.isWrite
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hpt; cases h8 : op.line8 with
      | none => simp [h8] at hpt
      | some t8 => simp only [h8, Option.some.injEq] at hpt; subst hpt; exact ((hinv.hline8Ev op hop).1 t8 h8).2.1
    · simp only [hw, ↓reduceIte] at hpt; cases h6 : op.lastSuccLine6 with
      | some t6 => simp only [h6, Option.some.injEq] at hpt; subst hpt; exact (hinv.hline6Ev op hop t6 h6).2.1
      | none =>
        simp only [h6] at hpt; cases h3 : op.lastLine3 with
        | none => simp [h3] at hpt
        | some p3 => simp only [h3] at hpt; split_ifs at hpt; cases hpt; exact (hinv.hline3Ev op hop p3.1 p3.2 h3).1
  refine ⟨hcomp, hcont, fun op₁ op₂ h1 h2 pt₁ pt₂ hp1 hp2 hprec =>
      Or.inl (ExecInterval.lt_of_precedes (hcont op₁ h1 pt₁ hp1) (hcont op₂ h2 pt₂ hp2) hprec), ?_⟩
  intro mr hmr hmrR ptR hptR; unfold alg1LinPt at hptR; simp only [hmrR, Bool.false_eq_true, ↓reduceIte] at hptR
  cases h8 : mr.line8 with
  | none => simp [h8] at hptR
  | some t8 =>
    simp only [h8, Option.some.injEq] at hptR; subst hptR
    obtain ⟨_, _, evR, hevR, hstepR, holdR, _⟩ := (hinv.hline8Ev mr hmr).1 t8 h8
    refine ⟨fun w hw hwr ptW hptW hltPt => ?_, fun hposR => ?_⟩
    · unfold alg1LinPt at hptW; simp only [hwr, ↓reduceIte] at hptW; cases h6 : w.lastSuccLine6 with
      | some t6 =>
        simp only [h6, Option.some.injEq] at hptW; subst hptW
        have hltT : t6 < t8 := by rcases hltPt with h | ⟨_, h⟩ <;> dsimp only at h <;> omega
        obtain ⟨_, _, evW, hevW, hstepW, hnewW, _⟩ := hinv.hline6Ev w hw t6 h6
        have := hcasOrder evW hevW evR hevR (by omega); omega
      | none =>
        simp only [h6] at hptW; cases h3 : w.lastLine3 with
        | none => simp [h3] at hptW
        | some p3 =>
          simp only [h3] at hptW; split_ifs at hptW; cases hptW
          have hltT : p3.1 < t8 := by rcases hltPt with h | ⟨_, h⟩ <;> dsimp only at h <;> omega
          obtain ⟨_, evW, hevW, hstepW, _, hnewW⟩ := hinv.hline3Ev w hw p3.1 p3.2 h3
          have := hcasOrder evW hevW evR hevR (by omega); omega
    · obtain ⟨w, hw, hwr, hvalW, t6, ht6, hlt6⟩ := hinv.holdOrigin evR hevR (by omega)
      exact ⟨w, hw, hwr, by omega, (t6, 0), by simp [alg1LinPt, hwr, ht6], Or.inl (by omega)⟩

/-- Remaining-step termination measure for client `p` in Algorithm 1 over `V = ℕ`. -/
def alg1Measure {P : Type} (cfg : Alg1Cfg P) (p : P) : ℕ :=
  match cfg.pc p with
  | .idle => 0 | .writeRead v => 2 * (v - min cfg.reg v) + 2
  | .writeCas v tmp => 2 * (v - min tmp v) + 1 | .writeRet _ | .readRet _ => 1 | .readCas => 2

/-- Count of progress steps (`stepCAS` or `returnOp`) taken by client `p` in an Algorithm 1 trace. -/
def alg1ClientSteps {P : Type} [DecidableEq P] (p : P) : List (Alg1Act P) → ℕ
  | [] => 0
  | .stepCAS q :: rest | .returnOp q :: rest => (if q = p then 1 else 0) + alg1ClientSteps p rest
  | _ :: rest => alg1ClientSteps p rest

/-- Every step by client `p` strictly decreases `alg1Measure`, and steps by `q ≠ p` do not increase it. -/
theorem alg1Measure_step_drop {P : Type} [DecidableEq P] {cfg cfg' : Alg1Cfg P} {a : Alg1Act P}
    (hinv : Alg1Inv cfg) (hstep : stepAlg1 cfg a = some cfg') (p : P) :
    match a with
    | .stepCAS q | .returnOp q =>
        if q = p then alg1Measure cfg' p < alg1Measure cfg p else alg1Measure cfg' p ≤ alg1Measure cfg p
    | .invokeWrite q _ | .invokeRead q =>
        if q = p then True else alg1Measure cfg' p ≤ alg1Measure cfg p := by
  have hregLe : cfg.reg ≤ cfg'.reg := (stepAlg1_preserves_inv hinv hstep).2
  have hother : ∀ q, q ≠ p → cfg'.pc p = cfg.pc p → alg1Measure cfg' p ≤ alg1Measure cfg p := fun _ _ hpcEq => by
    unfold alg1Measure; rw [hpcEq]; cases cfg.pc p with | writeRead v => simp; omega | _ => simp
  cases a with
  | invokeWrite q _ | invokeRead q =>
    by_cases hqp : q = p; simp [hqp]
    simp only [hqp, ↓reduceIte]; apply hother q hqp; simp only [stepAlg1] at hstep
    cases hq : cfg.pc q <;> simp [hq] at hstep; rcases hstep with rfl; simp [Function.update_of_ne (Ne.symm hqp)]
  | stepCAS q =>
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]; simp only [stepAlg1] at hstep; cases hpc : cfg.pc q with
      | idle | writeRet _ | readRet _ => simp [hpc] at hstep
      | writeRead v =>
        cases hact : cfg.active q <;> simp [hpc, hact] at hstep; rcases hstep with rfl
        by_cases hv : v ≤ cfg.reg <;> simp [alg1Measure, hpc, Function.update_self, valueCAS, hv]
      | writeCas v tmp =>
        cases hact : cfg.active q <;> simp [hpc, hact] at hstep; rcases hstep with rfl
        have htmp := hinv.hpc q v tmp hpc; unfold alg1Measure; simp only [hpc, Function.update_self, valueCAS]
        split_ifs <;> omega
      | readCas =>
        cases hact : cfg.active q <;> simp [hpc, hact] at hstep; rcases hstep with rfl
        unfold alg1Measure; simp [hpc, Function.update_self]
    · simp only [hqp, ↓reduceIte]; apply hother q hqp; simp only [stepAlg1] at hstep
      cases hq : cfg.pc q <;> cases hact : cfg.active q <;> simp [hq, hact] at hstep <;>
        (rcases hstep with rfl; simp [Function.update_of_ne (Ne.symm hqp)])
  | returnOp q =>
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]; simp only [stepAlg1] at hstep
      cases hpc : cfg.pc q <;> cases hact : cfg.active q <;> simp [hpc, hact] at hstep <;>
        (rcases hstep with ⟨_, rfl⟩; unfold alg1Measure; simp [hpc, Function.update_self])
    · simp only [hqp, ↓reduceIte]; apply hother q hqp; simp only [stepAlg1] at hstep
      cases hq : cfg.pc q <;> cases hact : cfg.active q <;> simp [hq, hact] at hstep <;>
        (rcases hstep with ⟨_, rfl⟩; simp [Function.update_of_ne (Ne.symm hqp)])

/-- **Theorem 4 (Appendix B.1 — Constructive Wait-Freedom & Atomicity of Algorithm 1 over `ℕ`):**
Under any interleaving `ext` without re-invoking `p`, client `p` performs at most `2` steps for
`readMax()` and at most `2 * (v - min cfg.reg v) + 2` steps for `writeMax(v)`. -/
theorem alg1_theorem4_waitFree {P : Type} [DecidableEq P] {tr ext : List (Alg1Act P)}
    {cfg cfg' : Alg1Cfg P} (hreach : execAlg1 (initAlg1Cfg P) tr = some cfg)
    (hext : execAlg1 cfg ext = some cfg') (p : P)
    (hnoReinv : ∀ a ∈ ext, (∀ v, a ≠ .invokeWrite p v) ∧ a ≠ .invokeRead p) :
    alg1ClientSteps p ext ≤ alg1Measure cfg p ∧
    (cfg.pc p = .readCas → alg1ClientSteps p ext ≤ 2) ∧
    (∀ v, cfg.pc p = .writeRead v → alg1ClientSteps p ext ≤ 2 * (v - min cfg.reg v) + 2) := by
  have hbound : ∀ (t : List (Alg1Act P)) (c₁ c₂ : Alg1Cfg P), Alg1Inv c₁ → execAlg1 c₁ t = some c₂ →
      (∀ a ∈ t, (∀ v, a ≠ .invokeWrite p v) ∧ a ≠ .invokeRead p) →
      alg1ClientSteps p t + alg1Measure c₂ p ≤ alg1Measure c₁ p := by
    intro t; induction t with
    | nil => intro c₁ c₂ _ hx _; simp [execAlg1] at hx; subst hx; simp [alg1ClientSteps]
    | cons a rest ih =>
      intro c₁ c₂ hinv₁ hx hno; simp only [execAlg1] at hx; cases hs : stepAlg1 c₁ a with
      | none => simp [hs] at hx
      | some cm =>
        simp only [hs] at hx
        have hrec := ih cm c₂ (stepAlg1_preserves_inv hinv₁ hs).1 hx (fun b hb => hno b (List.mem_cons_of_mem a hb))
        have hdrop := alg1Measure_step_drop hinv₁ hs p; have ha := hno a List.mem_cons_self
        cases a with
        | invokeWrite q v =>
          simp only [show q ≠ p from fun h => ha.1 v (by rw [h]), ↓reduceIte] at hdrop
          simp only [alg1ClientSteps]; omega
        | invokeRead q =>
          simp only [show q ≠ p from fun h => ha.2 (by rw [h]), ↓reduceIte] at hdrop
          simp only [alg1ClientSteps]; omega
        | stepCAS q | returnOp q =>
          simp only [alg1ClientSteps]; by_cases hqp : q = p <;> simp only [hqp, ↓reduceIte] at hdrop ⊢ <;> omega
  have hle := hbound ext cfg cfg' (execAlg1_inv hreach) hext hnoReinv
  refine ⟨by omega, fun hpc => by have h : alg1Measure cfg p = 2 := by simp [alg1Measure, hpc]
                                  omega,
    fun v hpc => by have h : alg1Measure cfg p = 2 * (v - min cfg.reg v) + 2 := by simp [alg1Measure, hpc]
                    omega⟩

/-- **Negative Control (`[ChocklerS17-E4]` Refutation, Pure `ℕ × ℕ` Lex Order):** On a
non-well-founded ordered value domain such as `ℕ × ℕ` under lexicographic order
(`(0, 0) < (0, 1) < (0, 2) < ... < (1, 0)`), Algorithm 1's `writeMax((1, 0))` fails to terminate
under adversarial concurrency. -/
theorem chocklerS17_E4_non_well_founded_livelock (N : ℕ) :
    let lexLt : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
    let regAt : ℕ → ℕ × ℕ := fun n => (0, n)
    (∀ n, lexLt (regAt n) (1, 0) ∧ (valueCAS (regAt n) (regAt n) (regAt (n + 1))).1 = regAt (n + 1) ∧
      (valueCAS (regAt (n + 1)) (regAt n) (1, 0)).1 = regAt (n + 1)) ∧ lexLt (regAt N) (1, 0) := by
  intro lexLt regAt
  refine ⟨fun n => ⟨Or.inl (by dsimp only [regAt]; omega), ?_, ?_⟩, Or.inl (by dsimp only [regAt]; omega)⟩ <;>
    simp [valueCAS, regAt]

end PNP.ChocklerS17FaultProneModelCore
