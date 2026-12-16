/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import PNP.JayantiJ18AbortableQueueCore

/-!
# Inductive Invariants `I_1..I_{12}`, Mutual Exclusion, AFCFS, Wait-Free Exit, and Fast Abort

Complete mechanization of Section 4 and Appendix A of Prasad Jayanti and Siddhartha Jayanti,
*Constant Amortized RMR Complexity Deterministic Abortable Mutual Exclusion Algorithm for CC and
DSM Models* (`arXiv:1809.04561v1`, *PODC 2019*, *ACM TOPC 2021*):

1. **Queue Decomposition & Uniqueness (`QueueDecomp`, `MainInv`, `queueDecomp_unique`):**
   - Formalizes all `12` inductive invariants `I_1 .. I_{12}` of Figure 1 together with the
     necessary predecessor-erasure invariant `I_predNil` (ensuring `*mynode_{q_{i-1}} ≠ &go_{q_i}`
     whenever `q_i` is at Lines `1, 3, 10, 11`, required to preserve `I_7` across splice-outs in
     Lines `3, 6, 9` Case 3), first-join hygiene `I_joined`, and latched-abort hygiene `I_abortFlag`.
   - Proves `Theorem 4.1` (inductive preservation and uniqueness of `(k, A, Q)`) and gives a
     computable queue extractor `extractQueue` equal to the unique queue `d.Q`.
2. **Mutual Exclusion (`Corollary 4.1.1`):**
   - `corollary_4_1_1_mutual_exclusion`: at most one process can hold Line `7` (CS / Exit entry)
     in any reachable configuration.
3. **Airline First Come First Served (`Theorem 4.2`):**
   - `theorem_4_2_afcfs`: queue ordering `QueueBeforeOrAbsent` is preserved across all interleaved
     steps, so if passage `π` by `p` A-precedes passage `π'` by `p'`, then `p'` cannot enter the
     CS before `p` does.
4. **Wait-Free Exit (`≤ 2` Steps) and Fast Abort (`≤ 6` Steps):**
   - `wait_free_exit`: from Line `7`, `p` reaches Remainder (`line1`) within at most `2` of its
     own steps under arbitrary interleaving.
   - `fast_abort`: once an abort signal is latched in Try (`line2..line6`), `p` reaches Remainder
     within at most `5` (hence `≤ 6`) of its own steps (and `≤ 6` even if latched prior to Line 1).
-/

set_option autoImplicit false

namespace PNP.JayantiJ18InvariantsAndAFCFS

open PNP.EghbaliW18SignalModelCore
open PNP.JayantiJ18AbortableQueueCore

/-! ## Section 1: Queue Decomposition, Invariants `I_1..I_{12}`, and Uniqueness -/

/-- Abstract queue decomposition `(a_0, Q)` representing the node-queue `A = a_0 :: Q.map mynode`
of length `k + 1` and process-queue `Q = [q_1, ..., q_k]` of length `k` from Figure 1. -/
structure QueueDecomp (n : Nat) where
  -- Address `a_0` of the unique unowned node at the head of the node-queue.
  a0 : NodeAddr n
  -- Process-queue `Q = [q_1, ..., q_k]` (`0`-indexed in Lean).
  Q : List (Fin n)
  deriving DecidableEq, Repr

/-- The node-queue `A = a_0, mynode_{q_1}, ..., mynode_{q_k}` associated with `d` in `cfg`. -/
def QueueDecomp.nodes {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) : List (NodeAddr n) :=
  d.a0 :: d.Q.map cfg.mynode

/-- Length of `d.nodes cfg` is `d.Q.length + 1`. -/
@[simp]
theorem QueueDecomp.nodes_length {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) :
    (d.nodes cfg).length = d.Q.length + 1 := by
  simp [QueueDecomp.nodes]

/-- `d.nodes cfg` is always nonempty. -/
theorem QueueDecomp.nodes_ne_nil {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) :
    d.nodes cfg ≠ [] :=
  List.cons_ne_nil _ _

/-- Index `0` of `d.nodes cfg` is `d.a0`. -/
@[simp]
theorem QueueDecomp.nodes_getElem_zero {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) :
    (d.nodes cfg)[0]'(by simp) = d.a0 := rfl

/-- Index `i + 1` of `d.nodes cfg` is `cfg.mynode d.Q[i]` (`I_2`). -/
@[simp]
theorem QueueDecomp.nodes_getElem_succ {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n)
    (i : Nat) (hi : i < d.Q.length) :
    (d.nodes cfg)[i + 1]'(by simp; omega) = cfg.mynode d.Q[i] := by
  simp [QueueDecomp.nodes]

/-- Last element of `d.nodes cfg` equals `(d.nodes cfg)[d.Q.length]`. -/
theorem QueueDecomp.nodes_getLast_eq_getElem {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) :
    (d.nodes cfg).getLast (d.nodes_ne_nil cfg) = (d.nodes cfg)[d.Q.length]'(by simp) := by
  have h1 := List.getLast_eq_getElem (d.nodes_ne_nil cfg)
  simpa only [QueueDecomp.nodes_length, Nat.add_sub_cancel] using h1

/-- Last element of `d.nodes cfg` when `0 < d.Q.length` is `cfg.mynode d.Q[d.Q.length - 1]`. -/
theorem QueueDecomp.nodes_getLast_of_pos {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n)
    (h : 0 < d.Q.length) :
    (d.nodes cfg).getLast (d.nodes_ne_nil cfg) = cfg.mynode d.Q[d.Q.length - 1] := by
  rw [QueueDecomp.nodes_getLast_eq_getElem]
  have h1 := QueueDecomp.nodes_getElem_succ cfg d (d.Q.length - 1) (by omega)
  simpa [Nat.sub_add_cancel h] using h1

/-- Complete inductive invariant `MainInv cfg d` combining Figure 1's twelve invariants
`I_1 .. I_{12}`, queue distinctness `nodupQ`, predecessor-erasure hygiene `I_predNil`,
unjoined-process hygiene `I_joined`, and latched-abort hygiene `I_abortFlag`. -/
structure MainInv {n : Nat} (cfg : JJ18Cfg n) (d : QueueDecomp n) : Prop where
  -- `Q` consists of distinct processes.
  nodupQ : d.Q.Nodup
  -- `I_1`: `tail = a_k`.
  I1 : cfg.tail = (d.nodes cfg).getLast (d.nodes_ne_nil cfg)
  -- `I_3` (head): if `k ≥ 1`, `pred_{q_1} = a_0`.
  I3_head : ∀ (h : 0 < d.Q.length), cfg.pred d.Q[0] = d.a0
  -- `I_3` (successor): for `i + 1 < k`, `pred_{q_{i+1}} = mynode_{q_i}`.
  I3_succ : ∀ (i : Nat) (hi : i + 1 < d.Q.length), cfg.pred d.Q[i + 1] = cfg.mynode d.Q[i]
  -- `I_4`: `N = {a_0} ∪ {mynode_p | p ∈ P}`.
  I4 : ∀ a : NodeAddr n, a = d.a0 ∨ ∃ p : Fin n, cfg.mynode p = a
  -- `I_5`: every `pred_p` belongs to `N`.
  I5 : ∀ p : Fin n, cfg.pred p ∈ (Finset.univ : Finset (NodeAddr n))
  -- `I_6a`: processes at Line 2 or Line 8 are not in `Q`.
  I6_notMem : ∀ p : Fin n, (cfg.pc p = .line2 ∨ cfg.pc p = .line8) → p ∉ d.Q
  -- `I_6b`: processes at Line 2 have `*mynode_p = nil`.
  I6_line2 : ∀ p : Fin n, cfg.pc p = .line2 → cfg.nodeVal (cfg.mynode p) = .nil
  -- `I_6c`: processes at Line 8 have `*mynode_p ∈ {nil, &go_p}`.
  I6_line8 : ∀ p : Fin n, cfg.pc p = .line8 →
    cfg.nodeVal (cfg.mynode p) = .nil ∨ cfg.nodeVal (cfg.mynode p) = .goAddr p
  -- `I_7` (tail active): if `q_k` is at `{3,4,5,6,7,9,10}`, `*mynode_{q_k} = nil`.
  I7_last_active : ∀ (i : Nat) (hi : i < d.Q.length), i + 1 = d.Q.length →
    (cfg.pc d.Q[i]).inQueueActive = true → cfg.nodeVal (cfg.mynode d.Q[i]) = .nil
  -- `I_7` (non-tail active): if `q_i` (`i + 1 < k`) is at `{3,4,5,6,7,9,10}`,
  -- `*mynode_{q_i} ∈ {nil, &go_{q_{i+1}}}`.
  I7_mid_active : ∀ (i : Nat) (hi : i + 1 < d.Q.length),
    (cfg.pc d.Q[i]).inQueueActive = true →
    cfg.nodeVal (cfg.mynode d.Q[i]) = .nil ∨
      cfg.nodeVal (cfg.mynode d.Q[i]) = .goAddr d.Q[i + 1]
  -- `I_7` (aborted in queue): if `q_i ∈ Q` is at `{1, 11}`, `*mynode_{q_i} = pred_{q_i}`.
  I7_aborted : ∀ (i : Nat) (hi : i < d.Q.length),
    (cfg.pc d.Q[i] = .line1 ∨ cfg.pc d.Q[i] = .line11) →
    cfg.nodeVal (cfg.mynode d.Q[i]) = .nodeAddr (cfg.pred d.Q[i])
  -- `I_8`: processes outside `Q` are at `{1, 2, 8, 11}` with `*mynode_p ≠ pred_p`.
  I8 : ∀ p : Fin n, p ∉ d.Q →
    (cfg.pc p = .line1 ∨ cfg.pc p = .line2 ∨ cfg.pc p = .line8 ∨ cfg.pc p = .line11) ∧
    cfg.nodeVal (cfg.mynode p) ≠ .nodeAddr (cfg.pred p)
  -- `I_9` (empty queue): when `Q = []`, `*a_0 = token`.
  I9_empty : d.Q = [] → cfg.nodeVal d.a0 = .token
  -- `I_9` (nonempty queue): `*a_0 = token` unless `pc_{q_1} = 7`, in which case
  -- `*a_0 ∈ {nil, &go_{q_1}}`.
  I9_nonempty : ∀ (h : 0 < d.Q.length),
    (cfg.pc d.Q[0] ≠ .line7 → cfg.nodeVal d.a0 = .token) ∧
    (cfg.pc d.Q[0] = .line7 →
      cfg.nodeVal d.a0 = .nil ∨ cfg.nodeVal d.a0 = .goAddr d.Q[0])
  -- `I_10`: only `q_1` can be at Line 7 (CS / Exit entry).
  I10 : ∀ p : Fin n, cfg.pc p = .line7 → ∃ h : 0 < d.Q.length, p = d.Q[0]
  -- `I_11a`: if `q_1` spins on `go_{q_1} = false`, some process is at Line 8 with `v_r = &go_{q_1}`.
  I11_head : ∀ (h : 0 < d.Q.length), cfg.pc d.Q[0] = .line4 → cfg.go d.Q[0] = false →
    ∃ r : Fin n, cfg.pc r = .line8 ∧ cfg.v r = .goAddr d.Q[0]
  -- `I_11b`: if `q_{i+1}` spins on `go_{q_{i+1}} = false`, either `*a_i = &go_{q_{i+1}}` or
  -- `q_i` is at Line 11 with `*a_i = pred_{q_i}` and `v_{q_i} = &go_{q_{i+1}}`.
  I11_succ : ∀ (i : Nat) (hi : i + 1 < d.Q.length),
    cfg.pc d.Q[i + 1] = .line4 → cfg.go d.Q[i + 1] = false →
    cfg.nodeVal (cfg.mynode d.Q[i]) = .goAddr d.Q[i + 1] ∨
      (cfg.nodeVal (cfg.mynode d.Q[i]) = .nodeAddr (cfg.pred d.Q[i]) ∧
        cfg.pc d.Q[i] = .line11 ∧ cfg.v d.Q[i] = .goAddr d.Q[i + 1])
  -- `I_11c`: at Lines 8 and 11, `v_p` holds `&go_q` for some `q`.
  I11_v : ∀ p : Fin n, (cfg.pc p = .line8 ∨ cfg.pc p = .line11) →
    ∃ q : Fin n, cfg.v p = .goAddr q
  -- `I_12`: at Line 5, `go_p = true`.
  I12 : ∀ p : Fin n, cfg.pc p = .line5 → cfg.go p = true
  -- Predecessor-erasure invariant: when `q_{i+1}` is at `{1, 3, 10, 11}`, `*a_i ≠ &go_{q_{i+1}}`.
  I_predNil : ∀ (i : Nat) (hi : i + 1 < d.Q.length),
    (cfg.pc d.Q[i + 1] = .line1 ∨ cfg.pc d.Q[i + 1] = .line3 ∨
      cfg.pc d.Q[i + 1] = .line10 ∨ cfg.pc d.Q[i + 1] = .line11) →
    cfg.nodeVal (cfg.mynode d.Q[i]) ≠ .goAddr d.Q[i + 1]
  -- Unjoined-process hygiene supporting active CC potential `PhiCCActive`.
  I_joined : ∀ p : Fin n, cfg.joined p = false →
    p ∉ d.Q ∧ cfg.pc p = .line1 ∧ cfg.go p = false ∧
      cfg.mynode p = .procNode p ∧ cfg.pred p = .procNode p ∧
      cfg.nodeVal (.procNode p) = .nil ∧ cfg.abortFlag p = false ∧
      (∀ r : Fin n, (cfg.pc r = .line8 ∨ cfg.pc r = .line11) → cfg.v r ≠ .goAddr p) ∧
      (∀ a : NodeAddr n, cfg.nodeVal a ≠ .goAddr p)
  -- Latched-abort hygiene: `abortFlag p` is true only while `p` is in Try (`line2..line6`).
  I_abortFlag : ∀ p : Fin n, cfg.abortFlag p = true → (cfg.pc p).inTryPostLine1 = true

/-- Unified `I_3` statement matching Figure 1: `∀ i < k, pred_{q_i} = A[i]`. -/
theorem MainInv.I3 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d)
    (i : Nat) (hi : i < d.Q.length) :
    cfg.pred d.Q[i] = (d.nodes cfg)[i]'(by simp; omega) := by
  cases i with
  | zero => exact h.I3_head hi
  | succ j =>
    rw [QueueDecomp.nodes_getElem_succ cfg d j (by omega)]
    exact h.I3_succ j hi

/-- Pigeonhole consequence of `I_4`: `cfg.mynode` is injective and `d.a0` is unowned. -/
theorem mynode_inj_and_a0_unowned_of_I4 {n : Nat} {mynode : Fin n → NodeAddr n}
    {a0 : NodeAddr n} (hI4 : ∀ a : NodeAddr n, a = a0 ∨ ∃ p : Fin n, mynode p = a) :
    Function.Injective mynode ∧ ∀ p : Fin n, mynode p ≠ a0 := by
  have huniv : insert a0 (Finset.univ.image mynode) = (Finset.univ : Finset (NodeAddr n)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hI4 a
  have hcard_univ : (insert a0 (Finset.univ.image mynode)).card = n + 1 := by
    rw [huniv, Finset.card_univ, fintype_card_nodeAddr]
  have himg_le : (Finset.univ.image mynode).card ≤ n := by
    calc (Finset.univ.image mynode).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  have ha0_notMem : a0 ∉ Finset.univ.image mynode := by
    intro hmem
    rw [Finset.insert_eq_of_mem hmem] at hcard_univ
    omega
  have himg_eq : (Finset.univ.image mynode).card = n := by
    rw [Finset.card_insert_of_notMem ha0_notMem] at hcard_univ
    omega
  have hinj : Function.Injective mynode := by
    have hcard_eq : (Finset.univ.image mynode).card = (Finset.univ : Finset (Fin n)).card := by
      rw [himg_eq, Finset.card_univ, Fintype.card_fin]
    have hsetInj := Finset.injOn_of_card_image_eq hcard_eq
    intro p q hpq
    exact hsetInj (Finset.mem_univ p) (Finset.mem_univ q) hpq
  refine ⟨hinj, fun p hp => ha0_notMem ?_⟩
  exact Finset.mem_image.2 ⟨p, Finset.mem_univ p, hp⟩

/-- `cfg.mynode` is injective under `MainInv`. -/
theorem MainInv.mynode_inj {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) : Function.Injective cfg.mynode :=
  (mynode_inj_and_a0_unowned_of_I4 h.I4).1

/-- No process owns `d.a0` under `MainInv`. -/
theorem MainInv.mynode_ne_a0 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (p : Fin n) : cfg.mynode p ≠ d.a0 :=
  (mynode_inj_and_a0_unowned_of_I4 h.I4).2 p

/-- The node-queue `d.nodes cfg` has no duplicate addresses under `MainInv`. -/
theorem MainInv.nodupA {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) : (d.nodes cfg).Nodup := by
  rw [QueueDecomp.nodes, List.nodup_cons]
  refine ⟨?_, h.nodupQ.map h.mynode_inj⟩
  intro hmem
  rcases List.mem_map.1 hmem with ⟨p, _, hp⟩
  exact h.mynode_ne_a0 p hp

/-- In a `Nodup` list, two indices yield equal elements iff the indices are equal. -/
theorem getElem_eq_iff_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    l[i] = l[j] ↔ i = j := by
  constructor
  · intro heq; exact (List.Nodup.getElem_inj_iff hnd).1 heq
  · rintro rfl; rfl

/-- Under `MainInv`, if `d.Q[i] = d.Q[j]`, then `i = j`. -/
theorem MainInv.Q_idx_eq {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {i j : Nat} (hi : i < d.Q.length) (hj : j < d.Q.length)
    (heq : d.Q[i] = d.Q[j]) : i = j :=
  (getElem_eq_iff_of_nodup h.nodupQ hi hj).1 heq

/-- Helper: every `p ∈ d.Q` has an index `i < d.Q.length` with `d.Q[i] = p`. -/
theorem MainInv.exists_idx_of_mem {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (_h : MainInv cfg d) {p : Fin n} (hp : p ∈ d.Q) :
    ∃ (i : Nat) (hi : i < d.Q.length), d.Q[i] = p := by
  obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.1 hp
  exact ⟨i, hi, hEq⟩

/-- Contrapositive of `I_8`: any process at `{3, 4, 5, 6, 7, 9, 10}` belongs to `d.Q`. -/
theorem MainInv.mem_Q_of_inQueueActive {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (ha : (cfg.pc p).inQueueActive = true) : p ∈ d.Q := by
  by_contra hnot
  have h8 := (h.I8 p hnot).1
  cases hpc : cfg.pc p <;> simp [hpc, PC.inQueueActive] at ha h8

/-- Contrapositive of `I_8`: if `*mynode_p = pred_p`, then `p ∈ d.Q`. -/
theorem MainInv.mem_Q_of_nodeVal_eq_pred {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n}
    (heq : cfg.nodeVal (cfg.mynode p) = .nodeAddr (cfg.pred p)) : p ∈ d.Q := by
  by_contra hnot
  exact (h.I8 p hnot).2 heq

/-- Contrapositive of `I_7`: if `p ∈ d.Q` has `pc p = line1`, then `*mynode_p = pred_p`. -/
theorem MainInv.nodeVal_eq_pred_of_mem_Q_line1 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hp : p ∈ d.Q) (hpc : cfg.pc p = .line1) :
    cfg.nodeVal (cfg.mynode p) = .nodeAddr (cfg.pred p) := by
  obtain ⟨i, hi, rfl⟩ := h.exists_idx_of_mem hp
  exact h.I7_aborted i hi (Or.inl hpc)

/-- Every process in `d.Q` has `pc p ≠ line2` and `pc p ≠ line8`. -/
theorem MainInv.pc_ne_line2_line8_of_mem_Q {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hp : p ∈ d.Q) :
    cfg.pc p ≠ .line2 ∧ cfg.pc p ≠ .line8 :=
  ⟨fun h2 => h.I6_notMem p (Or.inl h2) hp, fun h8 => h.I6_notMem p (Or.inr h8) hp⟩

/-- Every process in `d.Q` is either in `inQueueActive` or at `{line1, line11}`. -/
theorem MainInv.pc_cases_of_mem_Q {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hp : p ∈ d.Q) :
    (cfg.pc p).inQueueActive = true ∨ cfg.pc p = .line1 ∨ cfg.pc p = .line11 := by
  have hne := h.pc_ne_line2_line8_of_mem_Q hp
  cases hpc : cfg.pc p <;> simp [hpc, PC.inQueueActive] at hne ⊢

/-- Computable lookup of the unique process owning node address `a` (if any). -/
def ownerOfNode {n : Nat} (cfg : JJ18Cfg n) (a : NodeAddr n) : Option (Fin n) :=
  (List.finRange n).find? (fun p => decide (cfg.mynode p = a))

/-- Computable unowned head node `a_0` lookup. -/
def extractA0 {n : Nat} (cfg : JJ18Cfg n) : NodeAddr n :=
  ((allNodeAddrs n).find? (fun a => (ownerOfNode cfg a).isNone)).getD .sentinel

/-- Bounded backwards queue walk from `cur` along `mynode⁻¹` and `pred`. -/
def extractQueueAux {n : Nat} (cfg : JJ18Cfg n) :
    Nat → NodeAddr n → List (Fin n) → List (Fin n)
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    match ownerOfNode cfg cur with
    | none => acc
    | some p => extractQueueAux cfg fuel (cfg.pred p) (p :: acc)

/-- Computable extraction of the abstract process-queue `Q` from `cfg`. -/
def extractQueue {n : Nat} (cfg : JJ18Cfg n) : List (Fin n) :=
  extractQueueAux cfg (n + 1) cfg.tail []

/-- Computable extraction of `(a_0, Q)`. -/
def extractDecomp {n : Nat} (cfg : JJ18Cfg n) : QueueDecomp n :=
  ⟨extractA0 cfg, extractQueue cfg⟩

/-- Under `MainInv`, `ownerOfNode cfg d.a0 = none`. -/
theorem ownerOfNode_a0 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d) :
    ownerOfNode cfg d.a0 = none := by
  unfold ownerOfNode
  rw [List.find?_eq_none]
  intro p _
  simp [h.mynode_ne_a0 p]

/-- Under `MainInv`, `ownerOfNode cfg (cfg.mynode p) = some p`. -/
theorem ownerOfNode_mynode {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (p : Fin n) :
    ownerOfNode cfg (cfg.mynode p) = some p := by
  unfold ownerOfNode
  cases hf : (List.finRange n).find? (fun q => decide (cfg.mynode q = cfg.mynode p)) with
  | none =>
    have hnone := (List.find?_eq_none.1 hf) p (List.mem_finRange p)
    simp at hnone
  | some q =>
    have hq := List.find?_some hf
    simp only [decide_eq_true_eq] at hq
    exact congrArg some (h.mynode_inj hq)

/-- Under `MainInv`, `extractA0 cfg = d.a0`. -/
theorem extractA0_eq {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d) :
    extractA0 cfg = d.a0 := by
  unfold extractA0
  cases hf : (allNodeAddrs n).find? (fun a => (ownerOfNode cfg a).isNone) with
  | none =>
    have hnone := (List.find?_eq_none.1 hf) d.a0 (mem_allNodeAddrs d.a0)
    simp [ownerOfNode_a0 h] at hnone
  | some a =>
    have ha := List.find?_some hf
    rcases h.I4 a with rfl | ⟨p, hp⟩
    · rfl
    · rw [← hp, ownerOfNode_mynode h p] at ha
      simp at ha

/-- Helper induction for `extractQueueAux` along any valid prefix chain from `d.a0`. -/
private theorem extractQueueAux_eq_of_chain {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) :
    ∀ (k : Nat) (hk : k ≤ d.Q.length) (fuel : Nat), k < fuel →
      ∀ (acc : List (Fin n)),
        extractQueueAux cfg fuel ((d.nodes cfg)[k]'(by simp; omega)) acc =
          d.Q.take k ++ acc := by
  intro k
  induction k with
  | zero =>
    intro _ fuel hfuel acc
    cases fuel with
    | zero => omega
    | succ fuel' => simp [extractQueueAux, ownerOfNode_a0 h]
  | succ j ih =>
    intro hk fuel hfuel acc
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hj : j < d.Q.length := by omega
      rw [QueueDecomp.nodes_getElem_succ cfg d j hj]
      simp only [extractQueueAux, ownerOfNode_mynode h d.Q[j]]
      rw [h.I3 j hj]
      rw [ih (by omega) fuel' (by omega) (d.Q[j] :: acc)]
      have htake : d.Q.take (j + 1) = d.Q.take j ++ [d.Q[j]] := List.take_succ_eq_append_getElem hj
      rw [htake, List.append_assoc, List.singleton_append]

/-- Under `MainInv`, `d.Q.length ≤ n`. -/
theorem MainInv.Q_length_le {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) : d.Q.length ≤ n := by
  have h1 : d.Q.toFinset.card = d.Q.length := List.toFinset_card_of_nodup h.nodupQ
  have h2 : d.Q.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

/-- Under `MainInv`, computable `extractQueue cfg` equals `d.Q`. -/
theorem extractQueue_eq_Q {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d) :
    extractQueue cfg = d.Q := by
  unfold extractQueue
  rw [h.I1, QueueDecomp.nodes_getLast_eq_getElem]
  have hle := h.Q_length_le
  have heq := extractQueueAux_eq_of_chain h d.Q.length le_rfl (n + 1) (by omega) []
  simpa using heq

/-- **Uniqueness of `(k, A, Q)` (Theorem 4.1, Part 2):** Any two decompositions satisfying
`MainInv cfg` are identical (`d₁ = d₂`, hence identical `k`, `A`, and `Q`). -/
theorem queueDecomp_unique {n : Nat} {cfg : JJ18Cfg n} {d₁ d₂ : QueueDecomp n}
    (h1 : MainInv cfg d₁) (h2 : MainInv cfg d₂) : d₁ = d₂ := by
  have ha0 : d₁.a0 = d₂.a0 := (extractA0_eq h1).symm.trans (extractA0_eq h2)
  have hQ : d₁.Q = d₂.Q := (extractQueue_eq_Q h1).symm.trans (extractQueue_eq_Q h2)
  cases d₁; cases d₂
  simp only at ha0 hQ
  subst ha0 hQ
  rfl

/-- Under `MainInv cfg d`, `extractDecomp cfg = d`. -/
theorem extractDecomp_eq {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d) :
    extractDecomp cfg = d := by
  cases d
  simp [extractDecomp, extractA0_eq h, extractQueue_eq_Q h]

/-! ## Section 2: `List.eraseIdx` Helpers for Queue Splice-Outs -/

/-- Indexing helper for `l.eraseIdx j` when `r < j`. -/
private theorem eraseIdx_getElem_lt {α : Type*} {l : List α} {j r : Nat}
    (hr : r < (l.eraseIdx j).length) (hlt : r < j) :
    (l.eraseIdx j)[r] = l[r]'(by have := List.length_eraseIdx_le l j; omega) :=
  List.getElem_eraseIdx_of_lt hr hlt

/-- Indexing helper for `l.eraseIdx j` when `j ≤ r`. -/
private theorem eraseIdx_getElem_ge {α : Type*} {l : List α} {j r : Nat}
    (hr : r < (l.eraseIdx j).length) (hj : j < l.length) (hge : j ≤ r) :
    (l.eraseIdx j)[r] = l[r + 1]'(by have := List.length_eraseIdx_of_lt hj; omega) :=
  List.getElem_eraseIdx_of_ge hr hge

/-- Membership in `l.eraseIdx j` for a `Nodup` list `l` with `j < l.length`. -/
private theorem mem_eraseIdx_iff_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {j : Nat} (hj : j < l.length) (x : α) :
    x ∈ l.eraseIdx j ↔ x ∈ l ∧ x ≠ l[j] := by
  have hlen : (l.eraseIdx j).length = l.length - 1 := List.length_eraseIdx_of_lt hj
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    by_cases hlt : i < j
    · rw [eraseIdx_getElem_lt hi hlt]
      refine ⟨List.getElem_mem (by omega), fun heq => ?_⟩
      have := (getElem_eq_iff_of_nodup hnd (by omega) hj).1 heq; omega
    · rw [eraseIdx_getElem_ge hi hj (by omega)]
      refine ⟨List.getElem_mem (by omega), fun heq => ?_⟩
      have := (getElem_eq_iff_of_nodup hnd (by omega) hj).1 heq; omega
  · rintro ⟨hx, hne⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hne_idx : i ≠ j := fun h => hne (by subst h; rfl)
    by_cases hlt : i < j
    · have hi' : i < (l.eraseIdx j).length := by omega
      have heq : (l.eraseIdx j)[i]'hi' = l[i] := eraseIdx_getElem_lt hi' hlt
      rw [← heq]; exact List.getElem_mem hi'
    · have hi' : i - 1 < (l.eraseIdx j).length := by omega
      have heq : (l.eraseIdx j)[i - 1]'hi' = l[i] := by
        rw [eraseIdx_getElem_ge hi' hj (by omega)]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hi'

/-! ## Section 3: Base Case and Per-Line Preservation (`Theorem 4.1`) -/

/-- Base case of `Theorem 4.1`: `initCfg n` satisfies `MainInv` with `d = ⟨sentinel, []⟩`. -/
theorem mainInv_initCfg (n : Nat) : MainInv (initCfg n) ⟨.sentinel, []⟩ where
  nodupQ := List.nodup_nil
  I1 := rfl
  I3_head := fun h => by cases h
  I3_succ := fun _ h => by cases h
  I4 := fun a => by cases a with | sentinel => exact Or.inl rfl | procNode p => exact Or.inr ⟨p, rfl⟩
  I5 := fun _ => Finset.mem_univ _
  I6_notMem := fun _ _ h => by cases h
  I6_line2 := fun _ h => by cases h
  I6_line8 := fun _ h => by cases h
  I7_last_active := fun _ h => by cases h
  I7_mid_active := fun _ h => by cases h
  I7_aborted := fun _ h => by cases h
  I8 := fun p _ => ⟨Or.inl rfl, by simp [initCfg]⟩
  I9_empty := fun _ => rfl
  I9_nonempty := fun h => by cases h
  I10 := fun _ h => by cases h
  I11_head := fun h => by cases h
  I11_succ := fun _ h => by cases h
  I11_v := fun _ h => by rcases h with h | h <;> cases h
  I12 := fun _ h => by cases h
  I_predNil := fun _ h => by cases h
  I_joined := fun p _ => by
    refine ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro r hr; rcases hr with hr | hr <;> cases hr
    · intro a; cases a <;> simp [initCfg]
  I_abortFlag := fun _ h => by cases h

/-- Preservation of `MainInv` under environment abort signal `.abort p`. -/
theorem mainInv_step_abort {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (p : Fin n) :
    MainInv (stepAct cfg (.abort p)).cfg' d := by
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5, I6_notMem := h.I6_notMem, I6_line2 := h.I6_line2
    I6_line8 := h.I6_line8, I7_last_active := h.I7_last_active, I7_mid_active := h.I7_mid_active
    I7_aborted := h.I7_aborted, I8 := h.I8, I9_empty := h.I9_empty, I9_nonempty := h.I9_nonempty
    I10 := h.I10, I11_head := h.I11_head, I11_succ := h.I11_succ, I11_v := h.I11_v
    I12 := h.I12, I_predNil := h.I_predNil, I_joined := ?_, I_abortFlag := ?_ }
  · intro q hq
    have hj := h.I_joined q hq
    refine ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, ?_,
      hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩
    dsimp only [stepAct]
    by_cases hqp : q = p
    · subst hqp; simp [hj.2.1, PC.inTryPostLine1, hj.2.2.2.2.2.2.1]
    · split_ifs <;> simp [hqp, hj.2.2.2.2.2.2.1]
  · intro q hq
    dsimp only [stepAct] at hq
    by_cases hqp : q = p
    · subst hqp
      split_ifs at hq with htry
      · exact htry
      · exact h.I_abortFlag q hq
    · split_ifs at hq
      · simp only [Function.update_of_ne hqp] at hq; exact h.I_abortFlag q hq
      · exact h.I_abortFlag q hq

/-- Preservation of `MainInv` when process `π` executes Line 1. -/
theorem mainInv_step_line1 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line1) :
    MainInv (stepProc cfg π).cfg' d := by
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        nodeVal := Function.update cfg.nodeVal (cfg.mynode π) .nil
        pc := Function.update cfg.pc π
          (if cfg.nodeVal (cfg.mynode π) ≠ .nodeAddr (cfg.pred π) then .line2 else .line3)
        joined := Function.update cfg.joined π true } := by simp [stepProc, hpc]
  rw [hstep]
  by_cases hreclaim : cfg.nodeVal (cfg.mynode π) = .nodeAddr (cfg.pred π)
  · have hmem : π ∈ d.Q := h.mem_Q_of_nodeVal_eq_pred hreclaim
    simp only [hreclaim, ne_eq, not_true_eq_false, ite_false]
    refine {
      nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
      I4 := h.I4, I5 := h.I5
      I6_notMem := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
      I6_line2 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp
          simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line2 p hp
      I6_line8 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp
          simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line8 p hp
      I7_last_active := fun i hi hlast ha => by
        by_cases hq : d.Q[i] = π
        · simp [hq]
        · simp only [Function.update_of_ne hq] at ha
          simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
          exact h.I7_last_active i hi hlast ha
      I7_mid_active := fun i hi ha => by
        by_cases hq : d.Q[i] = π
        · simp [hq]
        · simp only [Function.update_of_ne hq] at ha
          simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
          exact h.I7_mid_active i hi ha
      I7_aborted := fun i hi hab => by
        by_cases hq : d.Q[i] = π
        · simp [hq] at hab
        · simp only [Function.update_of_ne hq] at hab
          simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
          exact h.I7_aborted i hi hab
      I8 := fun p hnot => by
        have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
        simp only [Function.update_of_ne hpπ, Function.update_of_ne (fun heq => hpπ (hinj heq))]
        exact h.I8 p hnot
      I9_empty := fun hnil => by rw [hnil] at hmem; cases hmem
      I9_nonempty := fun hpos => by
        simp only [Function.update_of_ne (ha0 π).symm]
        by_cases hq0 : d.Q[0] = π
        · simp only [hq0, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
            forall_const, false_implies, and_true]
          exact (h.I9_nonempty hpos).1 (by rw [hq0, hpc]; decide)
        · simp only [Function.update_of_ne hq0]; exact h.I9_nonempty hpos
      I10 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
      I11_head := fun hpos h4 hgo => by
        by_cases hq0 : d.Q[0] = π
        · simp [hq0] at h4
        · simp only [Function.update_of_ne hq0] at h4
          obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
          have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
          exact ⟨r, by simp [hrπ, hr8], hrv⟩
      I11_succ := fun i hi h4 hgo => by
        by_cases hq1 : d.Q[i + 1] = π
        · simp [hq1] at h4
        · simp only [Function.update_of_ne hq1] at h4
          by_cases hq0 : d.Q[i] = π
          · have h11 := h.I11_succ i hi h4 hgo; rw [hq0] at h11
            rcases h11 with hgo_eq | ⟨_, h11pc, _⟩
            · rw [hreclaim] at hgo_eq; cases hgo_eq
            · rw [hpc] at h11pc; cases h11pc
          · simp only [Function.update_of_ne (fun heq => hq0 (hinj heq)), Function.update_of_ne hq0]
            exact h.I11_succ i hi h4 hgo
      I11_v := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
      I12 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
      I_predNil := fun i hi hpc1 => by
        by_cases hq0 : d.Q[i] = π
        · simp [hq0]
        · simp only [Function.update_of_ne (fun heq => hq0 (hinj heq))]
          by_cases hq1 : d.Q[i + 1] = π
          · exact h.I_predNil i hi (Or.inl (hq1 ▸ hpc))
          · simp only [Function.update_of_ne hq1] at hpc1; exact h.I_predNil i hi hpc1
      I_joined := fun p hp => by
        have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
        simp only [Function.update_of_ne hpπ] at hp
        have hj := h.I_joined p hp
        refine ⟨hj.1, by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, ?_,
          hj.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hne : NodeAddr.procNode p ≠ cfg.mynode π := by
            rw [← hj.2.2.2.1]; exact fun heq => hpπ (hinj heq)
          simp [hne, hj.2.2.2.2.2.1]
        · intro r hr
          by_cases hrπ : r = π
          · subst hrπ; simp at hr
          · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
        · intro a
          by_cases ha : a = cfg.mynode π
          · subst ha; simp
          · simp [ha, hj.2.2.2.2.2.2.2.2 a]
      I_abortFlag := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; have hf := h.I_abortFlag p hp; rw [hpc] at hf; cases hf
        · simp only [Function.update_of_ne hpπ]; exact h.I_abortFlag p hp }
  · have hnotMem : π ∉ d.Q := fun hm => hreclaim (h.nodeVal_eq_pred_of_mem_Q_line1 hm hpc)
    simp only [hreclaim, ne_eq, not_false_eq_true, ite_true]
    refine {
      nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
      I4 := h.I4, I5 := h.I5
      I6_notMem := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; exact hnotMem
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
      I6_line2 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp
        · simp only [Function.update_of_ne hpπ] at hp
          simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line2 p hp
      I6_line8 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp
          simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line8 p hp
      I7_last_active := fun i hi hlast ha => by
        have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hi)
        simp only [Function.update_of_ne hq] at ha
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_last_active i hi hlast ha
      I7_mid_active := fun i hi ha => by
        have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        simp only [Function.update_of_ne hq] at ha
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_mid_active i hi ha
      I7_aborted := fun i hi hab => by
        have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hi)
        simp only [Function.update_of_ne hq] at hab
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_aborted i hi hab
      I8 := fun p hnot => by
        by_cases hpπ : p = π
        · subst hpπ; simp
        · simp only [Function.update_of_ne hpπ, Function.update_of_ne (fun heq => hpπ (hinj heq))]
          exact h.I8 p hnot
      I9_empty := fun hnil => by simp [Function.update_of_ne (ha0 π).symm, h.I9_empty hnil]
      I9_nonempty := fun hpos => by
        have hq0 : d.Q[0] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hpos)
        simp only [Function.update_of_ne (ha0 π).symm, Function.update_of_ne hq0]
        exact h.I9_nonempty hpos
      I10 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
      I11_head := fun hpos h4 hgo => by
        have hq0 : d.Q[0] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hpos)
        simp only [Function.update_of_ne hq0] at h4
        obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
        have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
        exact ⟨r, by simp [hrπ, hr8], hrv⟩
      I11_succ := fun i hi h4 hgo => by
        have hq1 : d.Q[i + 1] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hi)
        have hq0 : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        simp only [Function.update_of_ne hq1] at h4
        simp only [Function.update_of_ne (fun heq => hq0 (hinj heq)), Function.update_of_ne hq0]
        exact h.I11_succ i hi h4 hgo
      I11_v := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
      I12 := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; simp at hp
        · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
      I_predNil := fun i hi hpc1 => by
        have hq0 : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        have hq1 : d.Q[i + 1] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hi)
        simp only [Function.update_of_ne hq1] at hpc1
        simp only [Function.update_of_ne (fun heq => hq0 (hinj heq))]
        exact h.I_predNil i hi hpc1
      I_joined := fun p hp => by
        have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
        simp only [Function.update_of_ne hpπ] at hp
        have hj := h.I_joined p hp
        refine ⟨hj.1, by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, ?_,
          hj.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hne : NodeAddr.procNode p ≠ cfg.mynode π := by
            rw [← hj.2.2.2.1]; exact fun heq => hpπ (hinj heq)
          simp [hne, hj.2.2.2.2.2.1]
        · intro r hr
          by_cases hrπ : r = π
          · subst hrπ; simp at hr
          · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
        · intro a
          by_cases ha : a = cfg.mynode π
          · subst ha; simp
          · simp [ha, hj.2.2.2.2.2.2.2.2 a]
      I_abortFlag := fun p hp => by
        by_cases hpπ : p = π
        · subst hpπ; have hf := h.I_abortFlag p hp; rw [hpc] at hf; cases hf
        · simp only [Function.update_of_ne hpπ]; exact h.I_abortFlag p hp }

/-- Preservation of `MainInv` when process `π` executes Line 2 (appends `π` to `Q`). -/
theorem mainInv_step_line2 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line2) :
    MainInv (stepProc cfg π).cfg' ⟨d.a0, d.Q ++ [π]⟩ := by
  have hnotMem : π ∉ d.Q := h.I6_notMem π (Or.inl hpc)
  have hnil_π : cfg.nodeVal (cfg.mynode π) = .nil := h.I6_line2 π hpc
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        tail := cfg.mynode π
        pred := Function.update cfg.pred π cfg.tail
        pc := Function.update cfg.pc π .line3
        joined := Function.update cfg.joined π true } := by simp [stepProc, hpc]
  rw [hstep]
  refine {
    nodupQ := by
      rw [List.nodup_append]
      exact ⟨h.nodupQ, List.nodup_singleton π, fun a ha b hb heq => by
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hnotMem ha⟩
    I1 := by
      have hpos : 0 < (d.Q ++ [π]).length := by simp
      rw [QueueDecomp.nodes_getLast_of_pos _ _ hpos]; simp
    I3_head := fun _ => by
      dsimp only
      by_cases hlen0 : d.Q.length = 0
      · have hQ : d.Q = [] := List.eq_nil_iff_length_eq_zero.2 hlen0
        have htail : cfg.tail = d.a0 := by rw [h.I1]; simp [QueueDecomp.nodes, hQ]
        simp [hQ, htail]
      · have hpos : 0 < d.Q.length := by omega
        have hqne : d.Q[0] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hpos)
        simp [List.getElem_append_left hpos, hqne, h.I3_head hpos]
    I3_succ := fun i hi => by
      dsimp only at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < d.Q.length
      · have hqne : d.Q[i + 1] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hlt)
        simp [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < d.Q.length),
          hqne, h.I3_succ i hlt]
      · have hi_eq : i + 1 = d.Q.length := by omega
        have hpos : 0 < d.Q.length := by omega
        have htail : cfg.tail = cfg.mynode d.Q[i] := by
          rw [h.I1, QueueDecomp.nodes_getLast_of_pos cfg d hpos]; congr 2; omega
        simp [hi_eq, List.getElem_append_left (by omega : i < d.Q.length), htail]
    I4 := h.I4
    I5 := fun _ => Finset.mem_univ _
    I6_notMem := fun p hp hmem => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hq | rfl
        · exact h.I6_notMem p hp hq
        · exact hpπ rfl
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line8 p hp
    I7_last_active := fun i hi hlast _ => by
      simp only [List.length_append, List.length_singleton] at hi hlast
      have hi_eq : i = d.Q.length := by omega
      simp [hi_eq, hnil_π]
    I7_mid_active := fun i hi ha => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < d.Q.length
      · have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        simp only [List.getElem_append_left (by omega : i < d.Q.length),
          List.getElem_append_left hlt, Function.update_of_ne hq] at ha ⊢
        exact h.I7_mid_active i hlt ha
      · have hi_eq : i + 1 = d.Q.length := by omega
        have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        simp only [List.getElem_append_left (by omega : i < d.Q.length),
          Function.update_of_ne hq] at ha ⊢
        exact Or.inl (h.I7_last_active i (by omega) hi_eq ha)
    I7_aborted := fun i hi hab => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < d.Q.length
      · have hq : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hlt)
        simp only [List.getElem_append_left hlt, Function.update_of_ne hq] at hab ⊢
        exact h.I7_aborted i hlt hab
      · have hi_eq : i = d.Q.length := by omega
        simp [hi_eq] at hab
    I8 := fun p hnot => by
      simp only [List.mem_append, List.mem_singleton, not_or] at hnot
      simp only [Function.update_of_ne hnot.2]; exact h.I8 p hnot.1
    I9_empty := fun heq => by simp at heq
    I9_nonempty := fun _ => by
      dsimp only
      by_cases hlen0 : d.Q.length = 0
      · have hQ : d.Q = [] := List.eq_nil_iff_length_eq_zero.2 hlen0
        simp [hQ, h.I9_empty hQ]
      · have hpos : 0 < d.Q.length := by omega
        have hqne : d.Q[0] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hpos)
        simp only [List.getElem_append_left hpos, Function.update_of_ne hqne]
        exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp
        obtain ⟨hpos, heq⟩ := h.I10 p hp
        exact ⟨by simp, by simp [List.getElem_append_left hpos, heq]⟩
    I11_head := fun _ h4 hgo => by
      dsimp only at h4 hgo ⊢
      by_cases hlen0 : d.Q.length = 0
      · have hQ : d.Q = [] := List.eq_nil_iff_length_eq_zero.2 hlen0
        simp [hQ] at h4
      · have hpos : 0 < d.Q.length := by omega
        have hqne : d.Q[0] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hpos)
        simp only [List.getElem_append_left hpos, Function.update_of_ne hqne] at h4 hgo ⊢
        obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
        have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
        exact ⟨r, by simp [hrπ, hr8], hrv⟩
    I11_succ := fun i hi h4 hgo => by
      dsimp only at hi h4 hgo ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < d.Q.length
      · have hq1 : d.Q[i + 1] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hlt)
        have hq0 : d.Q[i] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem (by omega))
        simp only [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < d.Q.length),
          Function.update_of_ne hq1, Function.update_of_ne hq0] at h4 hgo ⊢
        exact h.I11_succ i hlt h4 hgo
      · have hi_eq : i + 1 = d.Q.length := by omega
        simp [hi_eq] at h4
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun i hi hpc1 => by
      dsimp only at hi hpc1 ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < d.Q.length
      · have hq1 : d.Q[i + 1] ≠ π := fun heq => hnotMem (heq ▸ List.getElem_mem hlt)
        simp only [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < d.Q.length),
          Function.update_of_ne hq1] at hpc1 ⊢
        exact h.I_predNil i hlt hpc1
      · have hi_eq : i + 1 = d.Q.length := by omega
        have hmem0 : d.Q[i] ∈ d.Q := List.getElem_mem (by omega)
        simp only [List.getElem_append_left (by omega : i < d.Q.length), hi_eq]
        rcases h.pc_cases_of_mem_Q hmem0 with ha | hab
        · rw [h.I7_last_active i (by omega) hi_eq ha]; simp
        · rw [h.I7_aborted i (by omega) hab]; simp
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨by simp [hj.1, hpπ], by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1,
        by simp [hpπ, hj.2.2.2.2.1], hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, ?_, hj.2.2.2.2.2.2.2.2⟩
      intro r hr
      by_cases hrπ : r = π
      · subst hrπ; simp at hr
      · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [PC.inTryPostLine1]
      · simp only [Function.update_of_ne hpπ]; exact h.I_abortFlag p hp }

/-- Shared Case-1 helper for Lines `3`, `6`, and `9`: `π = q_1` observes `token` in `*a_0`,
overwrites `*a_0` with `newA0 ∈ {nil, &go_{q_1}}`, and jumps to Line `7`. -/
private theorem mainInv_enter_line7 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (hpos : 0 < d.Q.length) {π : Fin n} (hQi : d.Q[0] = π)
    (hπ_pc : cfg.pc π = .line3 ∨ cfg.pc π = .line6 ∨ cfg.pc π = .line9)
    (newA0 : NodeVal n) (hnewA0 : newA0 = .nil ∨ newA0 = .goAddr π) :
    MainInv { cfg with
      nodeVal := Function.update cfg.nodeVal d.a0 newA0
      v := Function.update cfg.v π .token
      pc := Function.update cfg.pc π .line7
      abortFlag := Function.update cfg.abortFlag π false
      joined := Function.update cfg.joined π true } d := by
  have ha0 := h.mynode_ne_a0
  have hπ_inQA : (cfg.pc π).inQueueActive = true := by
    rcases hπ_pc with hp | hp | hp <;> simp [hp, PC.inQueueActive]
  have hmem : π ∈ d.Q := hQi ▸ List.getElem_mem hpos
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp
        simp only [Function.update_of_ne (ha0 p)]; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp
        simp only [Function.update_of_ne (ha0 p)]; exact h.I6_line8 p hp
    I7_last_active := fun r hr hlast ha => by
      simp only [Function.update_of_ne (ha0 d.Q[r])]
      by_cases hq : d.Q[r] = π
      · exact h.I7_last_active r hr hlast (hq ▸ hπ_inQA)
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_last_active r hr hlast ha
    I7_mid_active := fun r hr ha => by
      simp only [Function.update_of_ne (ha0 d.Q[r])]
      by_cases hq : d.Q[r] = π
      · exact h.I7_mid_active r hr (hq ▸ hπ_inQA)
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_mid_active r hr ha
    I7_aborted := fun r hr hab => by
      simp only [Function.update_of_ne (ha0 d.Q[r])]
      by_cases hq : d.Q[r] = π
      · simp [hq] at hab
      · simp only [Function.update_of_ne hq] at hab; exact h.I7_aborted r hr hab
    I8 := fun p hnot => by
      have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
      simp only [Function.update_of_ne hpπ, Function.update_of_ne (ha0 p)]; exact h.I8 p hnot
    I9_empty := fun heq => by rw [heq] at hpos; cases hpos
    I9_nonempty := fun _ => by simp [hQi, hnewA0]
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; exact ⟨hpos, hQi.symm⟩
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun _ h4 _ => by simp [hQi] at h4
    I11_succ := fun r hr h4 hgo => by
      have hne1 : d.Q[r + 1] ≠ π := fun heq => by
        have := h.Q_idx_eq hr hpos (heq.trans hQi.symm); omega
      simp only [Function.update_of_ne hne1] at h4
      simp only [Function.update_of_ne (ha0 d.Q[r])]
      by_cases hq0 : d.Q[r] = π
      · rcases h.I11_succ r hr h4 hgo with hgo_eq | ⟨_, h11pc, _⟩
        · exact Or.inl hgo_eq
        · rw [hq0] at h11pc; rcases hπ_pc with hp | hp | hp <;> (rw [hp] at h11pc; cases h11pc)
      · simp only [Function.update_of_ne hq0]; exact h.I11_succ r hr h4 hgo
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun r hr hpc1 => by
      have hne1 : d.Q[r + 1] ≠ π := fun heq => by
        have := h.Q_idx_eq hr hpos (heq.trans hQi.symm); omega
      simp only [Function.update_of_ne hne1] at hpc1
      simp only [Function.update_of_ne (ha0 d.Q[r])]; exact h.I_predNil r hr hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨hj.1, by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, ?_,
        by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, ?_⟩
      · have hne : NodeAddr.procNode p ≠ d.a0 := by rw [← hj.2.2.2.1]; exact ha0 p
        simp [hne, hj.2.2.2.2.2.1]
      · intro r hr
        by_cases hrπ : r = π
        · subst hrπ; simp at hr
        · simp only [Function.update_of_ne hrπ] at hr ⊢; exact hj.2.2.2.2.2.2.2.1 r hr
      · intro a
        by_cases ha : a = d.a0
        · subst ha; rcases hnewA0 with rfl | rfl <;> simp [hpπ.symm]
        · simp [ha, hj.2.2.2.2.2.2.2.2 a]
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Shared Case-2 helper for Lines `3`, `6`, and `9`: `π = d.Q[j+1]` overwrites active
predecessor `*mynode_{Q[j]}` with `newVal ∈ {nil, &go_π}` and advances to `nextPC ∈ {4, 9, 10}`. -/
private theorem mainInv_update_pred_node {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {j : Nat} (hi : j + 1 < d.Q.length) {π : Fin n} (hQi : d.Q[j + 1] = π)
    (hπ_pc : cfg.pc π = .line3 ∨ cfg.pc π = .line6 ∨ cfg.pc π = .line9)
    (hqj_act : (cfg.pc d.Q[j]).inQueueActive = true)
    (newVal : NodeVal n) (hnew : newVal = .nil ∨ newVal = .goAddr π)
    (nextPC : PC) (hnext : nextPC = .line4 ∨ nextPC = .line9 ∨ nextPC = .line10)
    (h4_imp : nextPC = .line4 → newVal = .goAddr π)
    (h10_imp : nextPC = .line10 → newVal = .nil) :
    MainInv { cfg with
      nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) newVal
      v := Function.update cfg.v π (cfg.nodeVal (cfg.mynode d.Q[j]))
      pc := Function.update cfg.pc π nextPC
      abortFlag := Function.update cfg.abortFlag π false
      joined := Function.update cfg.joined π true } d := by
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  have hj : j < d.Q.length := by omega
  have hmem : π ∈ d.Q := hQi ▸ List.getElem_mem hi
  have hqj_ne_π : d.Q[j] ≠ π := fun heq => by
    have := h.Q_idx_eq hj hi (heq.trans hQi.symm); omega
  have hπ_inQA : (cfg.pc π).inQueueActive = true := by
    rcases hπ_pc with hp | hp | hp <;> simp [hp, PC.inQueueActive]
  have hne1 : nextPC ≠ .line1 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne2 : nextPC ≠ .line2 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne3 : nextPC ≠ .line3 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne5 : nextPC ≠ .line5 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne7 : nextPC ≠ .line7 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne8 : nextPC ≠ .line8 := by rcases hnext with rfl | rfl | rfl <;> decide
  have hne11 : nextPC ≠ .line11 := by rcases hnext with rfl | rfl | rfl <;> decide
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne2, hne8] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne2] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        have hne : p ≠ d.Q[j] := fun heq => h.I6_notMem p (Or.inl hp) (heq ▸ List.getElem_mem hj)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne8] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        have hne : p ≠ d.Q[j] := fun heq => h.I6_notMem p (Or.inr hp) (heq ▸ List.getElem_mem hj)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]; exact h.I6_line8 p hp
    I7_last_active := fun r hr hlast ha => by
      have hne : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq hr hj heq; omega
      simp only [Function.update_of_ne (fun heq => hne (hinj heq))]
      by_cases hq : d.Q[r] = π
      · exact h.I7_last_active r hr hlast (hq ▸ hπ_inQA)
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_last_active r hr hlast ha
    I7_mid_active := fun r hr ha => by
      by_cases hrj : r = j
      · subst hrj; simp [hQi, hnew]
      · have hne : d.Q[r] ≠ d.Q[j] := fun heq => hrj (h.Q_idx_eq (by omega) hj heq)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]
        by_cases hq : d.Q[r] = π
        · exact h.I7_mid_active r hr (hq ▸ hπ_inQA)
        · simp only [Function.update_of_ne hq] at ha; exact h.I7_mid_active r hr ha
    I7_aborted := fun r hr hab => by
      by_cases hrj : r = j
      · subst hrj; simp only [Function.update_of_ne hqj_ne_π] at hab
        rcases hab with hab1 | hab1 <;> (rw [hab1] at hqj_act; cases hqj_act)
      · have hne : d.Q[r] ≠ d.Q[j] := fun heq => hrj (h.Q_idx_eq hr hj heq)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]
        by_cases hq : d.Q[r] = π
        · simp [hq, hne1, hne11] at hab
        · simp only [Function.update_of_ne hq] at hab; exact h.I7_aborted r hr hab
    I8 := fun p hnot => by
      have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
      have hpj : p ≠ d.Q[j] := fun heq => hnot (heq ▸ List.getElem_mem hj)
      simp only [Function.update_of_ne hpπ, Function.update_of_ne (fun heq => hpj (hinj heq))]
      exact h.I8 p hnot
    I9_empty := fun heq => by rw [heq] at hi; cases hi
    I9_nonempty := fun hpos => by
      have hq0 : d.Q[0] ≠ π := fun heq => by
        have := h.Q_idx_eq hpos hi (heq.trans hQi.symm); omega
      simp only [Function.update_of_ne (ha0 d.Q[j]).symm, Function.update_of_ne hq0]
      exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne7] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun hpos h4 hgo => by
      have hq0 : d.Q[0] ≠ π := fun heq => by
        have := h.Q_idx_eq hpos hi (heq.trans hQi.symm); omega
      simp only [Function.update_of_ne hq0] at h4
      obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
      have hrπ : r ≠ π := fun heq => by
        subst heq; rcases hπ_pc with hp | hp | hp <;> (rw [hp] at hr8; cases hr8)
      exact ⟨r, by simp [hrπ, hr8], by simp [hrπ, hrv]⟩
    I11_succ := fun r hr h4 hgo => by
      by_cases hrj : r = j
      · subst hrj; simp only [hQi, Function.update_self] at h4 ⊢
        exact Or.inl (h4_imp h4)
      · have hne_r : d.Q[r] ≠ d.Q[j] := fun heq => hrj (h.Q_idx_eq (by omega) hj heq)
        have hne_r1 : d.Q[r + 1] ≠ π := fun heq => hrj (by
          have := h.Q_idx_eq hr hi (heq.trans hQi.symm); omega)
        simp only [Function.update_of_ne hne_r1] at h4
        simp only [Function.update_of_ne (fun heq => hne_r (hinj heq))]
        by_cases hq0 : d.Q[r] = π
        · rcases h.I11_succ r hr h4 hgo with hgo_eq | ⟨_, h11pc, _⟩
          · exact Or.inl hgo_eq
          · rw [hq0] at h11pc; rcases hπ_pc with hp | hp | hp <;> (rw [hp] at h11pc; cases h11pc)
        · simp only [Function.update_of_ne hq0]; exact h.I11_succ r hr h4 hgo
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne8, hne11] at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [hne5] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun r hr hpc1 => by
      by_cases hrj : r = j
      · subst hrj; simp only [hQi, Function.update_self] at hpc1 ⊢
        rcases hpc1 with h1 | h3 | h10 | h11
        · exact False.elim (hne1 h1)
        · exact False.elim (hne3 h3)
        · rw [h10_imp h10]; simp
        · exact False.elim (hne11 h11)
      · have hne_r : d.Q[r] ≠ d.Q[j] := fun heq => hrj (h.Q_idx_eq (by omega) hj heq)
        have hne_r1 : d.Q[r + 1] ≠ π := fun heq => hrj (by
          have := h.Q_idx_eq hr hi (heq.trans hQi.symm); omega)
        simp only [Function.update_of_ne hne_r1] at hpc1
        simp only [Function.update_of_ne (fun heq => hne_r (hinj heq))]
        exact h.I_predNil r hr hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj_p := h.I_joined p hp
      have hpj : p ≠ d.Q[j] := fun heq => hj_p.1 (heq ▸ List.getElem_mem hj)
      refine ⟨hj_p.1, by simp [hpπ, hj_p.2.1], hj_p.2.2.1, hj_p.2.2.2.1, hj_p.2.2.2.2.1, ?_,
        by simp [hpπ, hj_p.2.2.2.2.2.2.1], ?_, ?_⟩
      · have hne : NodeAddr.procNode p ≠ cfg.mynode d.Q[j] := by
          rw [← hj_p.2.2.2.1]; exact fun heq => hpj (hinj heq)
        simp [hne, hj_p.2.2.2.2.2.1]
      · intro r hr
        by_cases hrπ : r = π
        · subst hrπ; simp [hne8, hne11] at hr
        · simp only [Function.update_of_ne hrπ] at hr ⊢; exact hj_p.2.2.2.2.2.2.2.1 r hr
      · intro a
        by_cases ha : a = cfg.mynode d.Q[j]
        · subst ha; rcases hnew with rfl | rfl <;> simp [hpπ.symm]
        · simp [ha, hj_p.2.2.2.2.2.2.2.2 a]
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Unified Case-3 helper for Lines `3`, `6`, and `9`: `π = d.Q[j+1]` splices out aborted
`d.Q[j]` (`PC ∈ {1, 11}`) from `Q`, yielding `Q' = d.Q.eraseIdx j`. -/
private theorem mainInv_splice_pred {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {j : Nat} (hj1 : j + 1 < d.Q.length)
    (hπ_pc : cfg.pc d.Q[j + 1] = .line3 ∨ cfg.pc d.Q[j + 1] = .line6 ∨ cfg.pc d.Q[j + 1] = .line9)
    (hval : cfg.nodeVal (cfg.mynode d.Q[j]) = .nodeAddr (cfg.pred d.Q[j]))
    (newNodeVal : NodeVal n)
    (hnew_ne_pred : newNodeVal ≠ .nodeAddr (cfg.pred d.Q[j]))
    (hnew_ne_go : ∀ p : Fin n, cfg.joined p = false → newNodeVal ≠ .goAddr p)
    (nextPC : PC)
    (hnext_act : nextPC = .line6 ∨ nextPC = .line9 ∨ nextPC = .line10) :
    let π := d.Q[j + 1]
    MainInv { cfg with
      nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) newNodeVal
      v := Function.update cfg.v π (.nodeAddr (cfg.pred d.Q[j]))
      pred := Function.update cfg.pred π (cfg.pred d.Q[j])
      pc := Function.update cfg.pc π nextPC
      abortFlag := Function.update cfg.abortFlag π false
      joined := Function.update cfg.joined π true } ⟨d.a0, d.Q.eraseIdx j⟩ := by
  intro π
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  have hj : j < d.Q.length := by omega
  have hπ_ne_qj : π ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq hj1 hj heq; omega
  have hqj_ab : cfg.pc d.Q[j] = .line1 ∨ cfg.pc d.Q[j] = .line11 := by
    rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with ha | hab
    · rcases h.I7_mid_active j hj1 ha with hnil | hgo
      · rw [hval] at hnil; cases hnil
      · rw [hval] at hgo; cases hgo
    · exact hab
  have hne1 : nextPC ≠ .line1 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne2 : nextPC ≠ .line2 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne4 : nextPC ≠ .line4 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne5 : nextPC ≠ .line5 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne7 : nextPC ≠ .line7 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne8 : nextPC ≠ .line8 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hne11 : nextPC ≠ .line11 := by rcases hnext_act with rfl | rfl | rfl <;> decide
  have hπ_inQA : (cfg.pc π).inQueueActive = true := by
    dsimp only [π]
    rcases hπ_pc with hp | hp | hp <;> simp [hp, PC.inQueueActive]
  have hlen : (d.Q.eraseIdx j).length = d.Q.length - 1 := List.length_eraseIdx_of_lt hj
  have hpos' : 0 < (d.Q.eraseIdx j).length := by omega
  refine {
    nodupQ := h.nodupQ.eraseIdx j
    I1 := by
      rw [QueueDecomp.nodes_getLast_of_pos _ _ hpos']
      dsimp only
      rw [eraseIdx_getElem_ge (by omega) hj (by omega)]
      have hidx : (d.Q.eraseIdx j).length - 1 + 1 = d.Q.length - 1 := by omega
      simp only [hidx]
      exact h.I1.trans (QueueDecomp.nodes_getLast_of_pos cfg d (by omega))
    I3_head := fun _ => by
      dsimp only
      by_cases hj0 : j = 0
      · subst hj0
        rw [eraseIdx_getElem_ge hpos' hj (Nat.zero_le 0)]
        simp [π, h.I3_head hj]
      · rw [eraseIdx_getElem_lt hpos' (by omega : 0 < j)]
        have hne : d.Q[0] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp [hne, h.I3_head (by omega)]
    I3_succ := fun r hr => by
      dsimp only at hr ⊢
      by_cases hr1 : r + 1 < j
      · rw [eraseIdx_getElem_lt hr hr1, eraseIdx_getElem_lt (by omega) (by omega)]
        have hne : d.Q[r + 1] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp [hne, h.I3_succ r (by omega)]
      · by_cases hr2 : r + 1 = j
        · rw [eraseIdx_getElem_ge hr hj (by omega), eraseIdx_getElem_lt (by omega) (by omega)]
          have hidx : r + 1 + 1 = j + 1 := by omega
          simp only [hidx, π, Function.update_self]
          have h3 := h.I3_succ r (by omega)
          simp only [hr2] at h3
          exact h3
        · rw [eraseIdx_getElem_ge hr hj (by omega), eraseIdx_getElem_ge (by omega) hj (by omega)]
          have hne : d.Q[r + 1 + 1] ≠ π := fun heq => by
            have := h.Q_idx_eq (by omega) hj1 heq; omega
          simp [hne, h.I3_succ (r + 1) (by omega)]
    I4 := h.I4
    I5 := fun _ => Finset.mem_univ _
    I6_notMem := fun p hp hmem => by
      dsimp only at hp hmem
      by_cases hpπ : p = π
      · subst hpπ; simp [hne2, hne8] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        rw [mem_eraseIdx_iff_of_nodup h.nodupQ hj] at hmem; exact h.I6_notMem p hp hmem.1
    I6_line2 := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp [hne2] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        have hne : p ≠ d.Q[j] := fun heq => h.I6_notMem p (Or.inl hp) (heq ▸ List.getElem_mem hj)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp [hne8] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        have hne : p ≠ d.Q[j] := fun heq => h.I6_notMem p (Or.inr hp) (heq ▸ List.getElem_mem hj)
        simp only [Function.update_of_ne (fun heq => hne (hinj heq))]; exact h.I6_line8 p hp
    I7_last_active := fun r hr hlast ha => by
      dsimp only at hr hlast ha ⊢
      rw [eraseIdx_getElem_ge hr hj (by omega)] at ha ⊢
      have hne_qj : d.Q[r + 1] ≠ d.Q[j] := fun heq => by
        have := h.Q_idx_eq (by omega) hj heq; omega
      simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
      by_cases hrj : r = j
      · subst r; exact h.I7_last_active (j + 1) hj1 (by omega) hπ_inQA
      · have hne_π : d.Q[r + 1] ≠ π := fun heq => by
          have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp only [Function.update_of_ne hne_π] at ha
        exact h.I7_last_active (r + 1) (by omega) (by omega) ha
    I7_mid_active := fun r hr ha => by
      dsimp only at hr ha ⊢
      by_cases hr1 : r + 1 < j
      · rw [eraseIdx_getElem_lt (by omega) (by omega)] at ha ⊢
        rw [eraseIdx_getElem_lt hr hr1]
        have hne_qj : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
        have hne_π : d.Q[r] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp only [Function.update_of_ne hne_π] at ha
        simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
        exact h.I7_mid_active r (by omega) ha
      · by_cases hr2 : r + 1 = j
        · rw [eraseIdx_getElem_lt (by omega) (by omega)] at ha ⊢
          rw [eraseIdx_getElem_ge hr hj (by omega)]
          have hne_qj : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
          have hne_π : d.Q[r] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
          simp only [Function.update_of_ne hne_π] at ha
          simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
          have hpn : cfg.nodeVal (cfg.mynode d.Q[r]) ≠ .goAddr d.Q[r + 1] := by
            apply h.I_predNil r (by omega)
            rcases hqj_ab with h1 | h11
            · exact Or.inl (by simpa [hr2] using h1)
            · exact Or.inr (Or.inr (Or.inr (by simpa [hr2] using h11)))
          rcases h.I7_mid_active r (by omega) ha with hnil | hgo
          · exact Or.inl hnil
          · exact False.elim (hpn hgo)
        · rw [eraseIdx_getElem_ge (by omega) hj (by omega)] at ha ⊢
          rw [eraseIdx_getElem_ge hr hj (by omega)]
          have hne_qj : d.Q[r + 1] ≠ d.Q[j] := fun heq => by
            have := h.Q_idx_eq (by omega) hj heq; omega
          simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
          by_cases hrj : r = j
          · subst r; exact h.I7_mid_active (j + 1) (by omega) hπ_inQA
          · have hne_π : d.Q[r + 1] ≠ π := fun heq => by
              have := h.Q_idx_eq (by omega) hj1 heq; omega
            simp only [Function.update_of_ne hne_π] at ha
            exact h.I7_mid_active (r + 1) (by omega) ha
    I7_aborted := fun r hr hab => by
      dsimp only at hr hab ⊢
      by_cases hlt : r < j
      · rw [eraseIdx_getElem_lt hr hlt] at hab ⊢
        have hne_qj : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
        have hne_π : d.Q[r] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp only [Function.update_of_ne hne_π] at hab ⊢
        simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
        exact h.I7_aborted r (by omega) hab
      · rw [eraseIdx_getElem_ge hr hj (by omega)] at hab ⊢
        by_cases hrj : r = j
        · subst r; simp [π, hne1, hne11] at hab
        · have hne_qj : d.Q[r + 1] ≠ d.Q[j] := fun heq => by
            have := h.Q_idx_eq (by omega) hj heq; omega
          have hne_π : d.Q[r + 1] ≠ π := fun heq => by
            have := h.Q_idx_eq (by omega) hj1 heq; omega
          simp only [Function.update_of_ne hne_π] at hab ⊢
          simp only [Function.update_of_ne (fun heq => hne_qj (hinj heq))]
          exact h.I7_aborted (r + 1) (by omega) hab
    I8 := fun p hnot => by
      dsimp only at hnot ⊢
      rw [mem_eraseIdx_iff_of_nodup h.nodupQ hj] at hnot
      by_cases hpj : p = d.Q[j]
      · subst hpj
        simp only [Function.update_of_ne hπ_ne_qj.symm, Function.update_self]
        refine ⟨?_, hnew_ne_pred⟩
        rcases hqj_ab with h1 | h11
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr h11))
      · have hp_notQ : p ∉ d.Q := fun hmem => hnot ⟨hmem, hpj⟩
        have hne_π : p ≠ π := fun heq => hp_notQ (heq ▸ List.getElem_mem hj1)
        simp only [Function.update_of_ne hne_π, Function.update_of_ne (fun heq => hpj (hinj heq))]
        exact h.I8 p hp_notQ
    I9_empty := fun heq => by
      dsimp only at heq
      have := congrArg List.length heq; simp [hlen] at this; omega
    I9_nonempty := fun _ => by
      dsimp only
      simp only [Function.update_of_ne (ha0 d.Q[j]).symm]
      by_cases hj0 : j = 0
      · subst hj0
        rw [eraseIdx_getElem_ge hpos' hj (Nat.zero_le 0)]
        have hne7_0 : cfg.pc d.Q[0] ≠ .line7 := by rcases hqj_ab with heq | heq <;> simp [heq]
        have htok0 := (h.I9_nonempty hj).1 hne7_0
        simp [π, hne7, htok0]
      · rw [eraseIdx_getElem_lt hpos' (by omega : 0 < j)]
        have hne_π : d.Q[0] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp only [Function.update_of_ne hne_π]; exact h.I9_nonempty (by omega)
    I10 := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp [hne7] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        obtain ⟨_, heq⟩ := h.I10 p hp
        have hj0 : 0 < j := by
          by_contra hle; have hj_eq : j = 0 := by omega
          subst hj_eq; rw [heq] at hp
          rcases hqj_ab with hab1 | hab1 <;> (rw [hab1] at hp; cases hp)
        refine ⟨hpos', ?_⟩
        rw [eraseIdx_getElem_lt hpos' hj0]; exact heq
    I11_head := fun _ h4 hgo => by
      dsimp only at h4 hgo ⊢
      by_cases hj0 : j = 0
      · subst hj0; rw [eraseIdx_getElem_ge hpos' hj (Nat.zero_le 0)] at h4; simp [π, hne4] at h4
      · rw [eraseIdx_getElem_lt hpos' (by omega : 0 < j)] at h4 hgo ⊢
        have hne_π : d.Q[0] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        simp only [Function.update_of_ne hne_π] at h4
        obtain ⟨r, hr8, hrv⟩ := h.I11_head (by omega) h4 hgo
        have hrπ : r ≠ π := fun heq => by
          subst heq; rcases hπ_pc with hp | hp | hp <;> (rw [hp] at hr8; cases hr8)
        exact ⟨r, by simp [hrπ, hr8], by simp [hrπ, hrv]⟩
    I11_succ := fun r hr h4 hgo => by
      dsimp only at hr h4 hgo ⊢
      by_cases hr1 : r + 1 < j
      · rw [eraseIdx_getElem_lt hr hr1] at h4 hgo ⊢
        rw [eraseIdx_getElem_lt (by omega) (by omega)]
        have hne1 : d.Q[r + 1] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        have hne0 : d.Q[r] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        have hne0j : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
        simp only [Function.update_of_ne hne1] at h4
        simp only [Function.update_of_ne (fun heq => hne0j (hinj heq)), Function.update_of_ne hne0]
        exact h.I11_succ r (by omega) h4 hgo
      · by_cases hr2 : r + 1 = j
        · rw [eraseIdx_getElem_ge hr hj (by omega)] at h4
          have hidx : r + 1 + 1 = j + 1 := by omega
          simp [hidx, π, hne4] at h4
        · rw [eraseIdx_getElem_ge hr hj (by omega)] at h4 hgo ⊢
          rw [eraseIdx_getElem_ge (by omega) hj (by omega)]
          have hne1 : d.Q[r + 1 + 1] ≠ π := fun heq => by
            have := h.Q_idx_eq (by omega) hj1 heq; omega
          have hne0j : d.Q[r + 1] ≠ d.Q[j] := fun heq => by
            have := h.Q_idx_eq (by omega) hj heq; omega
          simp only [Function.update_of_ne hne1] at h4
          simp only [Function.update_of_ne (fun heq => hne0j (hinj heq))]
          by_cases hrj : r = j
          · subst r
            rcases h.I11_succ (j + 1) (by omega) h4 hgo with hgo_eq | ⟨_, h11pc, _⟩
            · exact Or.inl hgo_eq
            · rcases hπ_pc with hp | hp | hp <;> (rw [hp] at h11pc; cases h11pc)
          · have hne0 : d.Q[r + 1] ≠ π := fun heq => by
              have := h.Q_idx_eq (by omega) hj1 heq; omega
            simp only [Function.update_of_ne hne0]
            exact h.I11_succ (r + 1) (by omega) h4 hgo
    I11_v := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp [hne8, hne11] at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I11_v p hp
    I12 := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp [hne5] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun r hr hpc1 => by
      dsimp only at hr hpc1 ⊢
      by_cases hr1 : r + 1 < j
      · rw [eraseIdx_getElem_lt hr hr1] at hpc1 ⊢
        rw [eraseIdx_getElem_lt (by omega) (by omega)]
        have hne1 : d.Q[r + 1] ≠ π := fun heq => by have := h.Q_idx_eq (by omega) hj1 heq; omega
        have hne0j : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
        simp only [Function.update_of_ne hne1] at hpc1
        simp only [Function.update_of_ne (fun heq => hne0j (hinj heq))]
        exact h.I_predNil r (by omega) hpc1
      · by_cases hr2 : r + 1 = j
        · rw [eraseIdx_getElem_lt (by omega) (by omega), eraseIdx_getElem_ge hr hj (by omega)]
          have hne0j : d.Q[r] ≠ d.Q[j] := fun heq => by have := h.Q_idx_eq (by omega) hj heq; omega
          simp only [Function.update_of_ne (fun heq => hne0j (hinj heq))]
          have hidx : r + 1 + 1 = j + 1 := by omega
          simp only [hidx]
          rcases h.pc_cases_of_mem_Q (List.getElem_mem (by omega : r < d.Q.length)) with ha | hab
          · rcases h.I7_mid_active r (by omega) ha with hnil | hgo
            · rw [hnil]; simp
            · rw [hgo]; intro heq; injection heq with hqeq
              have := h.Q_idx_eq (by omega) hj1 hqeq; omega
          · rw [h.I7_aborted r (by omega) hab]; simp
        · rw [eraseIdx_getElem_ge hr hj (by omega)] at hpc1 ⊢
          rw [eraseIdx_getElem_ge (by omega) hj (by omega)]
          have hne1 : d.Q[r + 1 + 1] ≠ π := fun heq => by
            have := h.Q_idx_eq (by omega) hj1 heq; omega
          have hne0j : d.Q[r + 1] ≠ d.Q[j] := fun heq => by
            have := h.Q_idx_eq (by omega) hj heq; omega
          simp only [Function.update_of_ne hne1] at hpc1
          simp only [Function.update_of_ne (fun heq => hne0j (hinj heq))]
          exact h.I_predNil (r + 1) (by omega) hpc1
    I_joined := fun p hp => by
      dsimp only at hp ⊢
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj_p := h.I_joined p hp
      have hpj : p ≠ d.Q[j] := fun heq => hj_p.1 (heq ▸ List.getElem_mem hj)
      refine ⟨?_, by simp [hpπ, hj_p.2.1], hj_p.2.2.1, hj_p.2.2.2.1,
        by simp [hpπ, hj_p.2.2.2.2.1], ?_, by simp [hpπ, hj_p.2.2.2.2.2.2.1], ?_, ?_⟩
      · rw [mem_eraseIdx_iff_of_nodup h.nodupQ hj]; exact fun hm => hj_p.1 hm.1
      · have hne : NodeAddr.procNode p ≠ cfg.mynode d.Q[j] := by
          rw [← hj_p.2.2.2.1]; exact fun heq => hpj (hinj heq)
        simp [hne, hj_p.2.2.2.2.2.1]
      · intro r hr
        by_cases hrπ : r = π
        · subst hrπ; simp [hne8, hne11] at hr
        · simp only [Function.update_of_ne hrπ] at hr ⊢; exact hj_p.2.2.2.2.2.2.2.1 r hr
      · intro a
        by_cases ha : a = cfg.mynode d.Q[j]
        · subst ha; simp [hnew_ne_go p hp]
        · simp [ha, hj_p.2.2.2.2.2.2.2.2 a]
    I_abortFlag := fun p hp => by
      dsimp only at hp ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Preservation of `MainInv` when process `π` executes Line 3 or Line 6 (`stepFASPred`). -/
theorem mainInv_step_fasPred {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line3 ∨ cfg.pc π = .line6) :
    ∃ d' : QueueDecomp n, MainInv (stepFASPred cfg π).cfg' d' ∧
      (d' = d ∨ ∃ (j : Nat) (_hj1 : j + 1 < d.Q.length),
        d.Q[j + 1] = π ∧ d' = ⟨d.a0, d.Q.eraseIdx j⟩) := by
  have hπ_inQA : (cfg.pc π).inQueueActive = true := by
    rcases hpc with hp | hp <;> simp [hp, PC.inQueueActive]
  have hmem : π ∈ d.Q := h.mem_Q_of_inQueueActive hπ_inQA
  obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem hmem
  have hpc3 : cfg.pc π = .line3 ∨ cfg.pc π = .line6 ∨ cfg.pc π = .line9 := by
    rcases hpc with h3 | h6; exact Or.inl h3; exact Or.inr (Or.inl h6)
  cases i with
  | zero =>
    have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
    have htok : cfg.nodeVal d.a0 = .token :=
      (h.I9_nonempty hi).1 (by rw [hQi]; rcases hpc with hp | hp <;> simp [hp])
    refine ⟨d, ?_, Or.inl rfl⟩
    have hstep : (stepFASPred cfg π).cfg' =
        { cfg with
          nodeVal := Function.update cfg.nodeVal d.a0 (.goAddr π)
          v := Function.update cfg.v π .token
          pc := Function.update cfg.pc π .line7
          abortFlag := Function.update cfg.abortFlag π false
          joined := Function.update cfg.joined π true } := by simp [stepFASPred, hpred, htok]
    rw [hstep]
    exact mainInv_enter_line7 h hi hQi hpc3 (.goAddr π) (Or.inr rfl)
  | succ j =>
    have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
    have hj : j < d.Q.length := by omega
    rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
    · have hval := h.I7_mid_active j hi hqj_act
      rw [hQi] at hval
      let nextPC : PC := if cfg.abortFlag π then .line9 else .line4
      have hstep : (stepFASPred cfg π).cfg' =
          { cfg with
            nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) (.goAddr π)
            v := Function.update cfg.v π (cfg.nodeVal (cfg.mynode d.Q[j]))
            pc := Function.update cfg.pc π nextPC
            abortFlag := Function.update cfg.abortFlag π false
            joined := Function.update cfg.joined π true } := by
        rcases hval with hv | hv <;> simp [stepFASPred, hpred, hv, nextPC]
      refine ⟨d, ?_, Or.inl rfl⟩
      rw [hstep]
      exact mainInv_update_pred_node h hi hQi hpc3 hqj_act (.goAddr π) (Or.inr rfl) nextPC
        (by dsimp only [nextPC]; split_ifs <;> simp) (fun _ => rfl)
        (fun h10 => by dsimp only [nextPC] at h10; by_cases hab : cfg.abortFlag π <;> simp [hab] at h10)
    · have hval := h.I7_aborted j hj hqj_ab
      let nextPC : PC := if cfg.abortFlag π then .line9 else .line6
      have hstep : (stepFASPred cfg π).cfg' =
          { cfg with
            nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) (.goAddr π)
            v := Function.update cfg.v π (.nodeAddr (cfg.pred d.Q[j]))
            pred := Function.update cfg.pred π (cfg.pred d.Q[j])
            pc := Function.update cfg.pc π nextPC
            abortFlag := Function.update cfg.abortFlag π false
            joined := Function.update cfg.joined π true } := by
        simp [stepFASPred, hpred, hval, nextPC]
      refine ⟨⟨d.a0, d.Q.eraseIdx j⟩, ?_, Or.inr ⟨j, hi, hQi, rfl⟩⟩
      rw [hstep]
      have hsp := mainInv_splice_pred h hi (by rw [hQi]; exact hpc3) hval (.goAddr π) (by simp)
        (fun p hp heq => by injection heq with hpeq; subst hpeq; exact (h.I_joined π hp).1 hmem)
        nextPC (by dsimp only [nextPC]; split_ifs <;> simp)
      simpa [hQi] using hsp

/-- Preservation of `MainInv` when process `π` executes Line 4. -/
theorem mainInv_step_line4 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line4) :
    MainInv (stepProc cfg π).cfg' d := by
  let nextPC : PC := if cfg.abortFlag π then .line9 else if cfg.go π then .line5 else .line4
  have hnext : nextPC = .line4 ∨ nextPC = .line5 ∨ nextPC = .line9 := by
    dsimp only [nextPC]; split_ifs <;> simp
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        pc := Function.update cfg.pc π nextPC
        abortFlag := Function.update cfg.abortFlag π false
        cached := Function.update cfg.cached π true
        joined := Function.update cfg.joined π true } := by simp [stepProc, hpc, nextPC]
  rw [hstep]
  have hmem : π ∈ d.Q := h.mem_Q_of_inQueueActive (by simp [hpc, PC.inQueueActive])
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line8 p hp
    I7_last_active := fun i hi hlast ha => by
      by_cases hq : d.Q[i] = π
      · exact h.I7_last_active i hi hlast (by simp [hq, hpc, PC.inQueueActive])
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_last_active i hi hlast ha
    I7_mid_active := fun i hi ha => by
      by_cases hq : d.Q[i] = π
      · exact h.I7_mid_active i hi (by simp [hq, hpc, PC.inQueueActive])
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_mid_active i hi ha
    I7_aborted := fun i hi hab => by
      by_cases hq : d.Q[i] = π
      · rw [hq] at hab; rcases hnext with hn | hn | hn <;> simp [hn] at hab
      · simp only [Function.update_of_ne hq] at hab; exact h.I7_aborted i hi hab
    I8 := fun p hnot => by
      have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
      simp only [Function.update_of_ne hpπ]; exact h.I8 p hnot
    I9_empty := h.I9_empty
    I9_nonempty := fun hpos => by
      by_cases hq0 : d.Q[0] = π
      · have hne7 : nextPC ≠ .line7 := by rcases hnext with hn | hn | hn <;> simp [hn]
        simp only [hq0, Function.update_self, hne7, ne_eq, not_false_eq_true, forall_const,
          false_implies, and_true]
        exact (h.I9_nonempty hpos).1 (by rw [hq0, hpc]; decide)
      · simp only [Function.update_of_ne hq0]; exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun hpos h4 hgo => by
      have h4' : cfg.pc d.Q[0] = .line4 := by
        by_cases hq0 : d.Q[0] = π
        · rw [hq0, hpc]
        · simp only [Function.update_of_ne hq0] at h4; exact h4
      obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4' hgo
      have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
      exact ⟨r, by simp [hrπ, hr8], hrv⟩
    I11_succ := fun i hi h4 hgo => by
      have h4' : cfg.pc d.Q[i + 1] = .line4 := by
        by_cases hq1 : d.Q[i + 1] = π
        · rw [hq1, hpc]
        · simp only [Function.update_of_ne hq1] at h4; exact h4
      rcases h.I11_succ i hi h4' hgo with hgo_eq | ⟨hnv, h11pc, hrv⟩
      · exact Or.inl hgo_eq
      · have hq0 : d.Q[i] ≠ π := fun heq => by rw [heq, hpc] at h11pc; cases h11pc
        exact Or.inr ⟨hnv, by simp [hq0, h11pc], hrv⟩
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp only [Function.update_self, nextPC] at hp
        by_cases hab : cfg.abortFlag p <;> by_cases hgo : cfg.go p <;> simp [hab, hgo] at hp ⊢
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun i hi hpc1 => by
      by_cases hq1 : d.Q[i + 1] = π
      · rw [hq1] at hpc1; rcases hnext with hn | hn | hn <;> simp [hn] at hpc1
      · simp only [Function.update_of_ne hq1] at hpc1; exact h.I_predNil i hi hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨hj.1, by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1,
        by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, hj.2.2.2.2.2.2.2.2⟩
      intro r hr
      by_cases hrπ : r = π
      · subst hrπ; rcases hnext with hn | hn | hn <;> simp [hn] at hr
      · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Preservation of `MainInv` when process `π` executes Line 5. -/
theorem mainInv_step_line5 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line5) :
    MainInv (stepProc cfg π).cfg' d := by
  let nextPC : PC := if cfg.abortFlag π then .line9 else .line6
  have hnext : nextPC = .line6 ∨ nextPC = .line9 := by dsimp only [nextPC]; split_ifs <;> simp
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        go := Function.update cfg.go π false
        pc := Function.update cfg.pc π nextPC
        abortFlag := Function.update cfg.abortFlag π false
        cached := Function.update cfg.cached π false
        joined := Function.update cfg.joined π true } := by simp [stepProc, hpc, nextPC]
  rw [hstep]
  have hmem : π ∈ d.Q := h.mem_Q_of_inQueueActive (by simp [hpc, PC.inQueueActive])
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line8 p hp
    I7_last_active := fun i hi hlast ha => by
      by_cases hq : d.Q[i] = π
      · exact h.I7_last_active i hi hlast (by simp [hq, hpc, PC.inQueueActive])
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_last_active i hi hlast ha
    I7_mid_active := fun i hi ha => by
      by_cases hq : d.Q[i] = π
      · exact h.I7_mid_active i hi (by simp [hq, hpc, PC.inQueueActive])
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_mid_active i hi ha
    I7_aborted := fun i hi hab => by
      by_cases hq : d.Q[i] = π
      · rw [hq] at hab; rcases hnext with hn | hn <;> simp [hn] at hab
      · simp only [Function.update_of_ne hq] at hab; exact h.I7_aborted i hi hab
    I8 := fun p hnot => by
      have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
      simp only [Function.update_of_ne hpπ]; exact h.I8 p hnot
    I9_empty := h.I9_empty
    I9_nonempty := fun hpos => by
      by_cases hq0 : d.Q[0] = π
      · have hne7 : nextPC ≠ .line7 := by rcases hnext with hn | hn <;> simp [hn]
        simp only [hq0, Function.update_self, hne7, ne_eq, not_false_eq_true, forall_const,
          false_implies, and_true]
        exact (h.I9_nonempty hpos).1 (by rw [hq0, hpc]; decide)
      · simp only [Function.update_of_ne hq0]; exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun hpos h4 hgo => by
      by_cases hq0 : d.Q[0] = π
      · rw [hq0] at h4; rcases hnext with hn | hn <;> simp [hn] at h4
      · simp only [Function.update_of_ne hq0] at h4 hgo
        obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
        have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
        exact ⟨r, by simp [hrπ, hr8], hrv⟩
    I11_succ := fun i hi h4 hgo => by
      by_cases hq1 : d.Q[i + 1] = π
      · rw [hq1] at h4; rcases hnext with hn | hn <;> simp [hn] at h4
      · simp only [Function.update_of_ne hq1] at h4 hgo
        rcases h.I11_succ i hi h4 hgo with hgo_eq | ⟨hnv, h11pc, hrv⟩
        · exact Or.inl hgo_eq
        · have hq0 : d.Q[i] ≠ π := fun heq => by rw [heq, hpc] at h11pc; cases h11pc
          exact Or.inr ⟨hnv, by simp [hq0, h11pc], hrv⟩
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I12 p hp
    I_predNil := fun i hi hpc1 => by
      by_cases hq1 : d.Q[i + 1] = π
      · rw [hq1] at hpc1; rcases hnext with hn | hn <;> simp [hn] at hpc1
      · simp only [Function.update_of_ne hq1] at hpc1; exact h.I_predNil i hi hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨hj.1, by simp [hpπ, hj.2.1], by simp [hpπ, hj.2.2.1], hj.2.2.2.1, hj.2.2.2.2.1,
        hj.2.2.2.2.2.1, by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, hj.2.2.2.2.2.2.2.2⟩
      intro r hr
      by_cases hrπ : r = π
      · subst hrπ; rcases hnext with hn | hn <;> simp [hn] at hr
      · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Preservation of `MainInv` when process `π` executes Line 7 (leaves head of `Q`, swaps
`mynode_π` with `a_0`). -/
theorem mainInv_step_line7 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line7) :
    MainInv (stepProc cfg π).cfg' ⟨cfg.mynode π, d.Q.tail⟩ := by
  obtain ⟨hpos, hπ0⟩ := h.I10 π hpc
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  have hpred : cfg.pred π = d.a0 := by rw [hπ0]; exact h.I3_head hpos
  have ha0_val : cfg.nodeVal d.a0 = .nil ∨ cfg.nodeVal d.a0 = .goAddr π := by
    have h9 := (h.I9_nonempty hpos).2 (by rw [← hπ0]; exact hpc); rwa [← hπ0] at h9
  obtain ⟨qs, hQeq⟩ : ∃ qs, d.Q = π :: qs := by
    cases hQ : d.Q with
    | nil => rw [hQ] at hpos; cases hpos
    | cons q₀ qs => simp only [hQ, List.getElem_cons_zero] at hπ0; exact ⟨qs, by rw [hπ0]⟩
  have hπ_not_qs : π ∉ qs := (List.nodup_cons.1 (hQeq ▸ h.nodupQ)).1
  have hqs_nd : qs.Nodup := (List.nodup_cons.1 (hQeq ▸ h.nodupQ)).2
  have htail_eq : d.Q.tail = qs := by simp [hQeq]
  rw [htail_eq]
  let oldVal := cfg.nodeVal (cfg.mynode π)
  let nextPC : PC := if oldVal ≠ .nil then .line8 else .line1
  have hnext_18 : nextPC = .line1 ∨ nextPC = .line8 := by dsimp only [nextPC]; split_ifs <;> simp
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        nodeVal := Function.update cfg.nodeVal (cfg.mynode π) .token
        mynode := Function.update cfg.mynode π d.a0
        v := Function.update cfg.v π oldVal
        pc := Function.update cfg.pc π nextPC
        abortFlag := Function.update cfg.abortFlag π false
        joined := Function.update cfg.joined π true } := by
    simp [stepProc, hpc, hpred, oldVal, nextPC]
  rw [hstep]
  have hmn_ne : ∀ p : Fin n, p ≠ π → cfg.mynode p ≠ cfg.mynode π := fun p hp heq => hp (hinj heq)
  have holdVal : (qs = [] → oldVal = .nil) ∧
      (∀ (hq : 0 < qs.length), oldVal = .nil ∨ oldVal = .goAddr qs[0]) := by
    refine ⟨fun hnil => ?_, fun hq => ?_⟩
    · have h7 := h.I7_last_active 0 hpos (by simp [hQeq, hnil])
        (by simp [hQeq, hpc, PC.inQueueActive])
      simpa [hQeq, oldVal] using h7
    · have h7 := h.I7_mid_active 0 (by simp [hQeq]; omega)
        (by simp [hQeq, hpc, PC.inQueueActive])
      simpa [hQeq, oldVal] using h7
  refine {
    nodupQ := hqs_nd
    I1 := by
      cases hqs : qs with
      | nil =>
        have h1 := h.I1; simp [hQeq, hqs, QueueDecomp.nodes] at h1 ⊢; exact h1
      | cons q₁ qs' =>
        have h1 := h.I1
        have hpos_qs : 0 < (q₁ :: qs').length := by simp
        rw [QueueDecomp.nodes_getLast_of_pos _ _ hpos_qs]
        dsimp only
        have hne : (q₁ :: qs')[(q₁ :: qs').length - 1] ≠ π :=
          fun heq => hπ_not_qs (hqs ▸ heq ▸ List.getElem_mem (by omega))
        simp only [Function.update_of_ne hne]
        rw [h1, QueueDecomp.nodes_getLast_of_pos cfg d hpos]
        simp [hQeq, hqs]
    I3_head := fun hq => by
      dsimp only at hq ⊢
      simpa [hQeq] using h.I3_succ 0 (by simp [hQeq]; omega)
    I3_succ := fun i hi => by
      dsimp only at hi ⊢
      have hi' : i < qs.length := by omega
      have hne : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi')
      simp only [Function.update_of_ne hne]
      simpa [hQeq] using h.I3_succ (i + 1) (by simp [hQeq]; omega)
    I4 := fun a => by
      rcases h.I4 a with rfl | ⟨p, hp⟩
      · exact Or.inr ⟨π, by simp⟩
      · by_cases hpπ : p = π
        · subst hpπ; exact Or.inl hp.symm
        · exact Or.inr ⟨p, by simp [hpπ, hp]⟩
    I5 := fun _ => Finset.mem_univ _
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; exact hπ_not_qs
      · simp only [Function.update_of_ne hpπ] at hp
        exact fun hm => h.I6_notMem p hp (by rw [hQeq]; exact List.mem_cons_of_mem _ hm)
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_18 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢
        simp only [Function.update_of_ne (hmn_ne p hpπ)]; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp [Function.update_of_ne (ha0 p).symm, ha0_val]
      · simp only [Function.update_of_ne hpπ] at hp ⊢
        simp only [Function.update_of_ne (hmn_ne p hpπ)]; exact h.I6_line8 p hp
    I7_last_active := fun i hi hlast ha => by
      have hne : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi)
      simp only [Function.update_of_ne hne] at ha ⊢
      simp only [Function.update_of_ne (hmn_ne qs[i] hne)]
      simpa [hQeq] using h.I7_last_active (i + 1) (by simp [hQeq]; omega) (by simp [hQeq]; omega)
        (by simpa [hQeq] using ha)
    I7_mid_active := fun i hi ha => by
      dsimp only at hi ha ⊢
      have hi' : i < qs.length := by omega
      have hne : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi')
      simp only [Function.update_of_ne hne] at ha ⊢
      simp only [Function.update_of_ne (hmn_ne qs[i] hne)]
      simpa [hQeq] using h.I7_mid_active (i + 1) (by simp [hQeq]; omega) (by simpa [hQeq] using ha)
    I7_aborted := fun i hi hab => by
      dsimp only at hi hab ⊢
      have hne : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi)
      simp only [Function.update_of_ne hne] at hab ⊢
      simp only [Function.update_of_ne (hmn_ne qs[i] hne)]
      simpa [hQeq] using h.I7_aborted (i + 1) (by simp [hQeq]; omega) (by simpa [hQeq] using hab)
    I8 := fun p hnot => by
      dsimp only at hnot ⊢
      by_cases hpπ : p = π
      · subst hpπ; simp only [Function.update_self]
        refine ⟨?_, ?_⟩
        · rcases hnext_18 with h1 | h8
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h8))
        · simp only [Function.update_of_ne (ha0 p).symm]
          rcases ha0_val with hv | hv <;> simp [hv]
      · have hnotQ : p ∉ d.Q := by rw [hQeq, List.mem_cons]; push Not; exact ⟨hpπ, hnot⟩
        simp only [Function.update_of_ne hpπ, Function.update_of_ne (hmn_ne p hpπ)]
        exact h.I8 p hnotQ
    I9_empty := fun _ => by simp
    I9_nonempty := fun hq => by
      dsimp only at hq ⊢
      have hne : qs[0] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hq)
      have hne7 : cfg.pc qs[0] ≠ .line7 := fun h7 => by
        obtain ⟨_, heq⟩ := h.I10 qs[0] h7; exact hne (by simpa [hQeq] using heq)
      simp only [Function.update_of_ne hne, Function.update_self]
      exact ⟨fun _ => trivial, fun h7 => False.elim (hne7 h7)⟩
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_18 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        obtain ⟨_, heq⟩ := h.I10 p hp; exact False.elim (hpπ (by simpa [hQeq] using heq))
    I11_head := fun hq h4 hgo => by
      dsimp only at hq h4 hgo ⊢
      have hne : qs[0] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hq)
      simp only [Function.update_of_ne hne] at h4
      have h11 := h.I11_succ 0 (by simp [hQeq]; omega) (by simpa [hQeq] using h4)
        (by simpa [hQeq] using hgo)
      simp only [hQeq, List.getElem_cons_zero, List.getElem_cons_succ] at h11
      rcases h11 with hgo_eq | ⟨_, h11pc, _⟩
      · exact ⟨π, by simp [nextPC, oldVal, hgo_eq], by simp [oldVal, hgo_eq]⟩
      · rw [hpc] at h11pc; cases h11pc
    I11_succ := fun i hi h4 hgo => by
      dsimp only at hi h4 hgo ⊢
      have hi' : i < qs.length := by omega
      have hne1 : qs[i + 1] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi)
      have hne0 : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi')
      simp only [Function.update_of_ne hne1] at h4
      simp only [Function.update_of_ne hne0, Function.update_of_ne (hmn_ne qs[i] hne0)]
      simpa [hQeq] using h.I11_succ (i + 1) (by simp [hQeq]; omega) (by simpa [hQeq] using h4)
        (by simpa [hQeq] using hgo)
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp only [Function.update_self] at hp ⊢
        have hold_ne : oldVal ≠ .nil := by
          dsimp only [nextPC] at hp; split_ifs at hp with hne; exact hne; simp at hp
        cases hqs : qs with
        | nil => exact False.elim (hold_ne (holdVal.1 hqs))
        | cons q₁ qs' =>
          rcases holdVal.2 (by simp [hqs]) with hnil | hgo
          · exact False.elim (hold_ne hnil)
          · exact ⟨q₁, by simpa [hqs] using hgo⟩
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_18 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun i hi hpc1 => by
      dsimp only at hi hpc1 ⊢
      have hi' : i < qs.length := by omega
      have hne1 : qs[i + 1] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi)
      have hne0 : qs[i] ≠ π := fun heq => hπ_not_qs (heq ▸ List.getElem_mem hi')
      simp only [Function.update_of_ne hne1] at hpc1
      simp only [Function.update_of_ne hne0, Function.update_of_ne (hmn_ne qs[i] hne0)]
      simpa [hQeq] using h.I_predNil (i + 1) (by simp [hQeq]; omega) (by simpa [hQeq] using hpc1)
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨fun hm => hj.1 (by rw [hQeq]; exact List.mem_cons_of_mem _ hm),
        by simp [hpπ, hj.2.1], hj.2.2.1, by simp [hpπ, hj.2.2.2.1], hj.2.2.2.2.1, ?_,
        by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, ?_⟩
      · have hne : NodeAddr.procNode p ≠ cfg.mynode π := by rw [← hj.2.2.2.1]; exact hmn_ne p hpπ
        simp [hne, hj.2.2.2.2.2.1]
      · intro r hr
        by_cases hrπ : r = π
        · subst r; simp only [Function.update_self]; exact hj.2.2.2.2.2.2.2.2 (cfg.mynode π)
        · simp only [Function.update_of_ne hrπ] at hr ⊢; exact hj.2.2.2.2.2.2.2.1 r hr
      · intro a
        by_cases ha : a = cfg.mynode π
        · subst ha; simp
        · simp [ha, hj.2.2.2.2.2.2.2.2 a]
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Shared preservation helper for Lines `8` and `11` (`*v_π ← true; goto 1`). -/
theorem mainInv_step_wake {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line8 ∨ cfg.pc π = .line11) :
    MainInv (stepProc cfg π).cfg' d := by
  obtain ⟨q, hvq⟩ := h.I11_v π hpc
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        go := Function.update cfg.go q true
        cached := Function.update cfg.cached q false
        pc := Function.update cfg.pc π .line1
        abortFlag := Function.update cfg.abortFlag π false
        joined := Function.update cfg.joined π true } := by
    rcases hpc with hp | hp <;> simp [stepProc, hp, hvq]
  rw [hstep]
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_line8 p hp
    I7_last_active := fun i hi hlast ha => by
      by_cases hq : d.Q[i] = π
      · simp [hq, PC.inQueueActive] at ha
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_last_active i hi hlast ha
    I7_mid_active := fun i hi ha => by
      by_cases hq : d.Q[i] = π
      · simp [hq, PC.inQueueActive] at ha
      · simp only [Function.update_of_ne hq] at ha; exact h.I7_mid_active i hi ha
    I7_aborted := fun i hi hab => by
      by_cases hq : d.Q[i] = π
      · rcases hpc with h8 | h11
        · exact False.elim (h.I6_notMem π (Or.inr h8) (hq ▸ List.getElem_mem hi))
        · exact h.I7_aborted i hi (Or.inr (hq ▸ h11))
      · simp only [Function.update_of_ne hq] at hab; exact h.I7_aborted i hi hab
    I8 := fun p hnot => by
      by_cases hpπ : p = π
      · subst hpπ; exact ⟨Or.inl (by simp), (h.I8 p hnot).2⟩
      · simp only [Function.update_of_ne hpπ]; exact h.I8 p hnot
    I9_empty := h.I9_empty
    I9_nonempty := fun hpos => by
      by_cases hq0 : d.Q[0] = π
      · simp only [hq0, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
          forall_const, false_implies, and_true]
        exact (h.I9_nonempty hpos).1 (by rw [hq0]; rcases hpc with hp | hp <;> simp [hp])
      · simp only [Function.update_of_ne hq0]; exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun hpos h4 hgo => by
      by_cases hq0 : d.Q[0] = π
      · simp [hq0] at h4
      · simp only [Function.update_of_ne hq0] at h4
        have hq0_ne : d.Q[0] ≠ q := fun heq => by simp [heq] at hgo
        simp only [Function.update_of_ne hq0_ne] at hgo
        obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
        have hrπ : r ≠ π := fun heq => by
          subst heq; rw [hvq] at hrv; injection hrv with hqq; exact hq0_ne hqq.symm
        exact ⟨r, by simp [hrπ, hr8], hrv⟩
    I11_succ := fun i hi h4 hgo => by
      by_cases hq1 : d.Q[i + 1] = π
      · simp [hq1] at h4
      · simp only [Function.update_of_ne hq1] at h4
        have hq1_ne : d.Q[i + 1] ≠ q := fun heq => by simp [heq] at hgo
        simp only [Function.update_of_ne hq1_ne] at hgo
        rcases h.I11_succ i hi h4 hgo with hgo_eq | ⟨hnv, h11pc, hrv⟩
        · exact Or.inl hgo_eq
        · by_cases hq0 : d.Q[i] = π
          · rw [hq0, hvq] at hrv; injection hrv with hqq; exact False.elim (hq1_ne hqq.symm)
          · exact Or.inr ⟨hnv, by simp [hq0, h11pc], hrv⟩
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq, h.I12 p hp]
    I_predNil := fun i hi hpc1 => by
      by_cases hq1 : d.Q[i + 1] = π
      · rcases hpc with h8 | h11
        · exact False.elim (h.I6_notMem π (Or.inr h8) (hq1 ▸ List.getElem_mem hi))
        · exact h.I_predNil i hi (Or.inr (Or.inr (Or.inr (hq1 ▸ h11))))
      · simp only [Function.update_of_ne hq1] at hpc1; exact h.I_predNil i hi hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      have hpq : p ≠ q := fun heq => by subst heq; exact hj.2.2.2.2.2.2.2.1 π hpc hvq
      refine ⟨hj.1, by simp [hpπ, hj.2.1], by simp [hpq, hj.2.2.1], hj.2.2.2.1, hj.2.2.2.2.1,
        hj.2.2.2.2.2.1, by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, hj.2.2.2.2.2.2.2.2⟩
      intro r hr
      by_cases hrπ : r = π
      · subst hrπ; simp at hr
      · simp only [Function.update_of_ne hrπ] at hr; exact hj.2.2.2.2.2.2.2.1 r hr
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Preservation of `MainInv` when process `π` executes Line 9 (Abort entry). -/
theorem mainInv_step_line9 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line9) :
    ∃ d' : QueueDecomp n, MainInv (stepProc cfg π).cfg' d' ∧
      (d' = d ∨ ∃ (j : Nat) (_hj1 : j + 1 < d.Q.length),
        d.Q[j + 1] = π ∧ d' = ⟨d.a0, d.Q.eraseIdx j⟩) := by
  have hmem : π ∈ d.Q := h.mem_Q_of_inQueueActive (by simp [hpc, PC.inQueueActive])
  obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem hmem
  cases i with
  | zero =>
    have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
    have htok : cfg.nodeVal d.a0 = .token := (h.I9_nonempty hi).1 (by rw [hQi, hpc]; decide)
    refine ⟨d, ?_, Or.inl rfl⟩
    have hstep : (stepProc cfg π).cfg' =
        { cfg with
          nodeVal := Function.update cfg.nodeVal d.a0 .nil
          v := Function.update cfg.v π .token
          pc := Function.update cfg.pc π .line7
          abortFlag := Function.update cfg.abortFlag π false
          joined := Function.update cfg.joined π true } := by simp [stepProc, hpc, hpred, htok]
    rw [hstep]
    exact mainInv_enter_line7 h hi hQi (Or.inr (Or.inr hpc)) .nil (Or.inl rfl)
  | succ j =>
    have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
    have hj : j < d.Q.length := by omega
    rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
    · have hval := h.I7_mid_active j hi hqj_act
      rw [hQi] at hval
      have hstep : (stepProc cfg π).cfg' =
          { cfg with
            nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) .nil
            v := Function.update cfg.v π (cfg.nodeVal (cfg.mynode d.Q[j]))
            pc := Function.update cfg.pc π .line10
            abortFlag := Function.update cfg.abortFlag π false
            joined := Function.update cfg.joined π true } := by
        rcases hval with hv | hv <;> simp [stepProc, hpc, hpred, hv]
      refine ⟨d, ?_, Or.inl rfl⟩
      rw [hstep]
      exact mainInv_update_pred_node h hi hQi (Or.inr (Or.inr hpc)) hqj_act .nil (Or.inl rfl)
        .line10 (Or.inr (Or.inr rfl)) (fun h4 => by cases h4) (fun _ => rfl)
    · have hval := h.I7_aborted j hj hqj_ab
      have hstep : (stepProc cfg π).cfg' =
          { cfg with
            nodeVal := Function.update cfg.nodeVal (cfg.mynode d.Q[j]) .nil
            v := Function.update cfg.v π (.nodeAddr (cfg.pred d.Q[j]))
            pred := Function.update cfg.pred π (cfg.pred d.Q[j])
            pc := Function.update cfg.pc π .line10
            abortFlag := Function.update cfg.abortFlag π false
            joined := Function.update cfg.joined π true } := by
        simp [stepProc, hpc, hpred, hval]
      refine ⟨⟨d.a0, d.Q.eraseIdx j⟩, ?_, Or.inr ⟨j, hi, hQi, rfl⟩⟩
      rw [hstep]
      have hsp := mainInv_splice_pred h hi (Or.inr (Or.inr (by rw [hQi]; exact hpc)))
        hval .nil (by simp) (fun _ _ => by simp) .line10 (Or.inr (Or.inr rfl))
      simpa [hQi] using hsp

/-- Preservation of `MainInv` when process `π` executes Line 10 (marks node aborted). -/
theorem mainInv_step_line10 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {π : Fin n} (hpc : cfg.pc π = .line10) :
    MainInv (stepProc cfg π).cfg' d := by
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  have hπ_inQA : (cfg.pc π).inQueueActive = true := by simp [hpc, PC.inQueueActive]
  have hmem : π ∈ d.Q := h.mem_Q_of_inQueueActive hπ_inQA
  obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem hmem
  let oldVal := cfg.nodeVal (cfg.mynode π)
  let nextPC : PC := if oldVal ≠ .nil then .line11 else .line1
  have hnext_111 : nextPC = .line1 ∨ nextPC = .line11 := by dsimp only [nextPC]; split_ifs <;> simp
  have hstep : (stepProc cfg π).cfg' =
      { cfg with
        nodeVal := Function.update cfg.nodeVal (cfg.mynode π) (.nodeAddr (cfg.pred π))
        v := Function.update cfg.v π oldVal
        pc := Function.update cfg.pc π nextPC
        abortFlag := Function.update cfg.abortFlag π false
        joined := Function.update cfg.joined π true } := by simp [stepProc, hpc, oldVal, nextPC]
  rw [hstep]
  refine {
    nodupQ := h.nodupQ, I1 := h.I1, I3_head := h.I3_head, I3_succ := h.I3_succ
    I4 := h.I4, I5 := h.I5
    I6_notMem := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_111 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I6_notMem p hp
    I6_line2 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_111 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line2 p hp
    I6_line8 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_111 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp
        simp only [Function.update_of_ne (fun heq => hpπ (hinj heq))]; exact h.I6_line8 p hp
    I7_last_active := fun r hr hlast ha => by
      by_cases hq : d.Q[r] = π
      · rw [hq] at ha; rcases hnext_111 with hn | hn <;> simp [hn, PC.inQueueActive] at ha
      · simp only [Function.update_of_ne hq] at ha
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_last_active r hr hlast ha
    I7_mid_active := fun r hr ha => by
      by_cases hq : d.Q[r] = π
      · rw [hq] at ha; rcases hnext_111 with hn | hn <;> simp [hn, PC.inQueueActive] at ha
      · simp only [Function.update_of_ne hq] at ha
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_mid_active r hr ha
    I7_aborted := fun r hr hab => by
      by_cases hq : d.Q[r] = π
      · simp [hq]
      · simp only [Function.update_of_ne hq] at hab
        simp only [Function.update_of_ne (fun heq => hq (hinj heq))]
        exact h.I7_aborted r hr hab
    I8 := fun p hnot => by
      have hpπ : p ≠ π := fun heq => hnot (heq ▸ hmem)
      simp only [Function.update_of_ne hpπ, Function.update_of_ne (fun heq => hpπ (hinj heq))]
      exact h.I8 p hnot
    I9_empty := fun heq => by rw [heq] at hi; cases hi
    I9_nonempty := fun hpos => by
      simp only [Function.update_of_ne (ha0 π).symm]
      by_cases hq0 : d.Q[0] = π
      · have hne7 : nextPC ≠ .line7 := by rcases hnext_111 with hn | hn <;> simp [hn]
        simp only [hq0, Function.update_self, hne7, ne_eq, not_false_eq_true, forall_const,
          false_implies, and_true]
        exact (h.I9_nonempty hpos).1 (by rw [hq0, hpc]; decide)
      · simp only [Function.update_of_ne hq0]; exact h.I9_nonempty hpos
    I10 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_111 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I10 p hp
    I11_head := fun hpos h4 hgo => by
      by_cases hq0 : d.Q[0] = π
      · rw [hq0] at h4; rcases hnext_111 with hn | hn <;> simp [hn] at h4
      · simp only [Function.update_of_ne hq0] at h4
        obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos h4 hgo
        have hrπ : r ≠ π := fun heq => by subst heq; rw [hpc] at hr8; cases hr8
        exact ⟨r, by simp [hrπ, hr8], by simp [hrπ, hrv]⟩
    I11_succ := fun r hr h4 hgo => by
      by_cases hq1 : d.Q[r + 1] = π
      · rw [hq1] at h4; rcases hnext_111 with hn | hn <;> simp [hn] at h4
      · simp only [Function.update_of_ne hq1] at h4
        by_cases hq0 : d.Q[r] = π
        · rcases h.I11_succ r hr h4 hgo with hgo_eq | ⟨_, h11pc, _⟩
          · rw [hq0] at hgo_eq ⊢
            exact Or.inr ⟨by simp, by simp [nextPC, oldVal, hgo_eq], by simp [oldVal, hgo_eq]⟩
          · rw [hq0, hpc] at h11pc; cases h11pc
        · simp only [Function.update_of_ne (fun heq => hq0 (hinj heq)), Function.update_of_ne hq0]
          exact h.I11_succ r hr h4 hgo
    I11_v := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp only [Function.update_self] at hp ⊢
        have hold_ne : oldVal ≠ .nil := by
          dsimp only [nextPC] at hp; split_ifs at hp with hne; exact hne; simp at hp
        by_cases hlast : i + 1 = d.Q.length
        · have hnil := h.I7_last_active i hi hlast (by rw [hQi]; exact hπ_inQA)
          rw [hQi] at hnil; exact False.elim (hold_ne hnil)
        · rcases h.I7_mid_active i (by omega) (by rw [hQi]; exact hπ_inQA) with hnil | hgo
          · rw [hQi] at hnil; exact False.elim (hold_ne hnil)
          · rw [hQi] at hgo; exact ⟨d.Q[i + 1], hgo⟩
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I11_v p hp
    I12 := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; rcases hnext_111 with hn | hn <;> simp [hn] at hp
      · simp only [Function.update_of_ne hpπ] at hp; exact h.I12 p hp
    I_predNil := fun r hr hpc1 => by
      by_cases hq0 : d.Q[r] = π
      · simp [hq0]
      · simp only [Function.update_of_ne (fun heq => hq0 (hinj heq))]
        by_cases hq1 : d.Q[r + 1] = π
        · exact h.I_predNil r hr (Or.inr (Or.inr (Or.inl (hq1 ▸ hpc))))
        · simp only [Function.update_of_ne hq1] at hpc1; exact h.I_predNil r hr hpc1
    I_joined := fun p hp => by
      have hpπ : p ≠ π := fun heq => by subst heq; simp at hp
      simp only [Function.update_of_ne hpπ] at hp
      have hj := h.I_joined p hp
      refine ⟨hj.1, by simp [hpπ, hj.2.1], hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, ?_,
        by simp [hpπ, hj.2.2.2.2.2.2.1], ?_, ?_⟩
      · have hne : NodeAddr.procNode p ≠ cfg.mynode π := by
          rw [← hj.2.2.2.1]; exact fun heq => hpπ (hinj heq)
        simp [hne, hj.2.2.2.2.2.1]
      · intro r hr
        by_cases hrπ : r = π
        · subst r; simp only [Function.update_self]; exact hj.2.2.2.2.2.2.2.2 (cfg.mynode π)
        · simp only [Function.update_of_ne hrπ] at hr ⊢; exact hj.2.2.2.2.2.2.2.1 r hr
      · intro a
        by_cases ha : a = cfg.mynode π
        · subst ha; simp
        · simp [ha, hj.2.2.2.2.2.2.2.2 a]
    I_abortFlag := fun p hp => by
      by_cases hpπ : p = π
      · subst hpπ; simp at hp
      · simp only [Function.update_of_ne hpπ] at hp ⊢; exact h.I_abortFlag p hp }

/-- Single-step invariant preservation with exact queue-evolution classification: `d'.Q` is either
unchanged, appended with `π ∉ d.Q` (Line 2), headless `d.Q.tail` (Line 7), or `d.Q.eraseIdx j`
(Lines `3, 6, 9` Case 3). -/
theorem mainInv_stepAct_classified {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (a : SchedAct n) :
    ∃ d' : QueueDecomp n, MainInv (stepAct cfg a).cfg' d' ∧
      (d'.Q = d.Q ∨
        (∃ π : Fin n, π ∉ d.Q ∧ d'.Q = d.Q ++ [π]) ∨
        (∃ π : Fin n, cfg.pc π = .line7 ∧ d.Q = π :: d'.Q) ∨
        (∃ (j : Nat) (_hj1 : j + 1 < d.Q.length),
          (cfg.pc d.Q[j] = .line1 ∨ cfg.pc d.Q[j] = .line11) ∧ d'.Q = d.Q.eraseIdx j)) := by
  cases a with
  | abort p => exact ⟨d, mainInv_step_abort h p, Or.inl rfl⟩
  | step π =>
    dsimp only [stepAct]
    cases hpc : cfg.pc π with
    | line1 => exact ⟨d, mainInv_step_line1 h hpc, Or.inl rfl⟩
    | line2 =>
      exact ⟨⟨d.a0, d.Q ++ [π]⟩, mainInv_step_line2 h hpc,
        Or.inr (Or.inl ⟨π, h.I6_notMem π (Or.inl hpc), rfl⟩)⟩
    | line3 =>
      obtain ⟨d', hd', hcls⟩ := mainInv_step_fasPred h (Or.inl hpc)
      have heq : (stepProc cfg π).cfg' = (stepFASPred cfg π).cfg' := by simp [stepProc, hpc]
      rw [heq]; refine ⟨d', hd', ?_⟩
      rcases hcls with rfl | ⟨j, hj1, hQj1, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inr (Or.inr ⟨j, hj1, ?_, rfl⟩))
        have hnot : d.Q[j] ∉ d.Q.eraseIdx j := by
          rw [mem_eraseIdx_iff_of_nodup h.nodupQ (by omega)]; simp
        have hne : d.Q[j] ≠ π := fun hq => by
          have := h.Q_idx_eq (by omega) hj1 (hq.trans hQj1.symm); omega
        have h8 := (hd'.I8 d.Q[j] hnot).1
        rw [(stepFASPred_other_locals cfg hne.symm).1] at h8
        have hne28 := h.pc_ne_line2_line8_of_mem_Q (List.getElem_mem (by omega : j < d.Q.length))
        rcases h8 with h1 | h2 | h8' | h11
        · exact Or.inl h1
        · exact False.elim (hne28.1 h2)
        · exact False.elim (hne28.2 h8')
        · exact Or.inr h11
    | line4 => exact ⟨d, mainInv_step_line4 h hpc, Or.inl rfl⟩
    | line5 => exact ⟨d, mainInv_step_line5 h hpc, Or.inl rfl⟩
    | line6 =>
      obtain ⟨d', hd', hcls⟩ := mainInv_step_fasPred h (Or.inr hpc)
      have heq : (stepProc cfg π).cfg' = (stepFASPred cfg π).cfg' := by simp [stepProc, hpc]
      rw [heq]; refine ⟨d', hd', ?_⟩
      rcases hcls with rfl | ⟨j, hj1, hQj1, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inr (Or.inr ⟨j, hj1, ?_, rfl⟩))
        have hnot : d.Q[j] ∉ d.Q.eraseIdx j := by
          rw [mem_eraseIdx_iff_of_nodup h.nodupQ (by omega)]; simp
        have hne : d.Q[j] ≠ π := fun hq => by
          have := h.Q_idx_eq (by omega) hj1 (hq.trans hQj1.symm); omega
        have h8 := (hd'.I8 d.Q[j] hnot).1
        rw [(stepFASPred_other_locals cfg hne.symm).1] at h8
        have hne28 := h.pc_ne_line2_line8_of_mem_Q (List.getElem_mem (by omega : j < d.Q.length))
        rcases h8 with h1 | h2 | h8' | h11
        · exact Or.inl h1
        · exact False.elim (hne28.1 h2)
        · exact False.elim (hne28.2 h8')
        · exact Or.inr h11
    | line7 =>
      obtain ⟨hpos, hπ0⟩ := h.I10 π hpc
      have hcons : d.Q = π :: d.Q.tail := by
        cases hQ : d.Q with
        | nil => rw [hQ] at hpos; cases hpos
        | cons q₀ qs => simp [hQ] at hπ0 ⊢; exact hπ0.symm
      exact ⟨⟨cfg.mynode π, d.Q.tail⟩, mainInv_step_line7 h hpc,
        Or.inr (Or.inr (Or.inl ⟨π, hpc, hcons⟩))⟩
    | line8 => exact ⟨d, mainInv_step_wake h (Or.inl hpc), Or.inl rfl⟩
    | line9 =>
      obtain ⟨d', hd', hcls⟩ := mainInv_step_line9 h hpc
      refine ⟨d', hd', ?_⟩
      rcases hcls with rfl | ⟨j, hj1, hQj1, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inr (Or.inr ⟨j, hj1, ?_, rfl⟩))
        have hnot : d.Q[j] ∉ d.Q.eraseIdx j := by
          rw [mem_eraseIdx_iff_of_nodup h.nodupQ (by omega)]; simp
        have hne : d.Q[j] ≠ π := fun hq => by
          have := h.Q_idx_eq (by omega) hj1 (hq.trans hQj1.symm); omega
        have h8 := (hd'.I8 d.Q[j] hnot).1
        rw [(stepProc_other_locals cfg hne.symm).1] at h8
        have hne28 := h.pc_ne_line2_line8_of_mem_Q (List.getElem_mem (by omega : j < d.Q.length))
        rcases h8 with h1 | h2 | h8' | h11
        · exact Or.inl h1
        · exact False.elim (hne28.1 h2)
        · exact False.elim (hne28.2 h8')
        · exact Or.inr h11
    | line10 => exact ⟨d, mainInv_step_line10 h hpc, Or.inl rfl⟩
    | line11 => exact ⟨d, mainInv_step_wake h (Or.inr hpc), Or.inl rfl⟩

/-- **Theorem 4.1 (Main Inductive Invariant & Uniqueness of `(k, A, Q)`):** Every reachable
configuration of Algorithm 1 satisfies `MainInv` (`I_1 .. I_{12}`) for a unique queue
decomposition `d = (a_0, Q)` (which equals `extractDecomp cfg`). -/
theorem theorem_4_1_invariant {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg) :
    ∃! d : QueueDecomp n, MainInv cfg d := by
  obtain ⟨σ, rfl⟩ := hreach
  suffices hex : ∃ d : QueueDecomp n, MainInv (execCfg (initCfg n) σ) d by
    obtain ⟨d, hd⟩ := hex
    exact ⟨d, hd, fun d' hd' => queueDecomp_unique hd' hd⟩
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n),
      (∃ d, MainInv c d) → ∃ d', MainInv (execCfg c τ) d' := by
    intro c τ
    induction τ generalizing c with
    | nil => intro hc; exact hc
    | cons a τ ih =>
      rintro ⟨d, hd⟩
      obtain ⟨d', hd', _⟩ := mainInv_stepAct_classified hd a
      exact ih _ ⟨d', hd'⟩
  exact hgen (initCfg n) σ ⟨⟨.sentinel, []⟩, mainInv_initCfg n⟩

/-- Direct extraction form of `Theorem 4.1`: every reachable configuration satisfies `MainInv`
with its computably extracted decomposition `extractDecomp cfg`. -/
theorem mainInv_extractDecomp {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg) :
    MainInv cfg (extractDecomp cfg) := by
  obtain ⟨d, hd, _⟩ := theorem_4_1_invariant hreach
  rwa [extractDecomp_eq hd]

/-! ## Section 4: `Corollary 4.1.1` (Mutual Exclusion) -/

/-- **Corollary 4.1.1 (Mutual Exclusion):** In any reachable configuration of Algorithm 1, at most
one process is in the Critical Section / Exit entry (`pc = line7`). -/
theorem corollary_4_1_1_mutual_exclusion {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg)
    {p q : Fin n} (hp : cfg.pc p = .line7) (hq : cfg.pc q = .line7) : p = q := by
  have h := mainInv_extractDecomp hreach
  obtain ⟨_, hp0⟩ := h.I10 p hp
  obtain ⟨_, hq0⟩ := h.I10 q hq
  exact hp0.trans hq0.symm

/-! ## Section 5: `Theorem 4.2` (Airline First Come First Served — AFCFS) -/

/-- Relative queue precedence predicate: `p` is currently in `Q`, and either `p'` is not yet in
`Q` or `p` appears strictly before `p'` in `Q`. -/
def QueueBeforeOrAbsent {n : Nat} (Q : List (Fin n)) (p p' : Fin n) : Prop :=
  p ∈ Q ∧
    (p' ∉ Q ∨ ∃ (i j : Nat) (_hi : i < Q.length) (_hj : j < Q.length),
      i < j ∧ Q[i] = p ∧ Q[j] = p')

/-- Whenever `QueueBeforeOrAbsent d.Q p p'` holds under `MainInv`, process `p'` cannot hold the
lock (`cfg.pc p' ≠ .line7`). -/
theorem not_in_cs_of_queueBeforeOrAbsent {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p p' : Fin n} (hord : QueueBeforeOrAbsent d.Q p p') :
    cfg.pc p' ≠ .line7 := by
  intro h7
  obtain ⟨hpos, hp0⟩ := h.I10 p' h7
  rcases hord.2 with hnot | ⟨i, j, hi, hj, hlt, _, hQj⟩
  · exact hnot (hp0 ▸ List.getElem_mem hpos)
  · have hj0 : j = 0 := h.Q_idx_eq hj hpos (hQj.trans hp0)
    omega

/-- Single-step preservation of `QueueBeforeOrAbsent`: as long as `p` stays in the Try waiting room
(`inWaitRoom`), no step of any process can remove `p` from `Q` or allow `p'` to overtake `p`. -/
theorem stepAct_preserves_queueBeforeOrAbsent {n : Nat} {cfg : JJ18Cfg n} {d d' : QueueDecomp n}
    (h : MainInv cfg d) (a : SchedAct n) (h' : MainInv (stepAct cfg a).cfg' d')
    {p p' : Fin n} (hwait : (cfg.pc p).inWaitRoom = true)
    (hord : QueueBeforeOrAbsent d.Q p p') :
    QueueBeforeOrAbsent d'.Q p p' := by
  obtain ⟨d'', hd'', hcls⟩ := mainInv_stepAct_classified h a
  have hd_eq : d' = d'' := queueDecomp_unique h' hd''
  subst hd_eq
  have hp_ne7 : cfg.pc p ≠ .line7 := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
  have hp_ne1 : cfg.pc p ≠ .line1 := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
  have hp_ne11 : cfg.pc p ≠ .line11 := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
  rcases hcls with hEq | ⟨π, hπ_not, hApp⟩ | ⟨π, hπ7, hCons⟩ | ⟨j, hj1, hqj_ab, hErase⟩
  · rw [hEq]; exact hord
  · rw [hApp]
    refine ⟨List.mem_append_left _ hord.1, ?_⟩
    rcases hord.2 with hnot | ⟨i, j, hi, hj, hlt, hQi, hQj⟩
    · by_cases hp'π : p' = π
      · subst hp'π
        obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem hord.1
        refine Or.inr ⟨i, d.Q.length, by simp; omega, by simp, hi, ?_, by simp⟩
        simp [List.getElem_append_left hi, hQi]
      · exact Or.inl (by simp [hnot, hp'π])
    · refine Or.inr ⟨i, j, by simp; omega, by simp; omega, hlt,
        by simp [List.getElem_append_left hi, hQi], by simp [List.getElem_append_left hj, hQj]⟩
  · have hp_ne_π : p ≠ π := fun heq => hp_ne7 (heq ▸ hπ7)
    have hp_in_tail : p ∈ d'.Q := by
      have hm := hord.1; rw [hCons, List.mem_cons] at hm; exact hm.resolve_left hp_ne_π
    refine ⟨hp_in_tail, ?_⟩
    rcases hord.2 with hnot | ⟨i, j, hi, hj, hlt, hQi, hQj⟩
    · exact Or.inl (fun hm => hnot (by rw [hCons]; exact List.mem_cons_of_mem _ hm))
    · cases j with
      | zero => omega
      | succ j' =>
        cases i with
        | zero => simp [hCons] at hQi; exact False.elim (hp_ne_π hQi.symm)
        | succ i' =>
          have hi' : i' < d'.Q.length := by simp [hCons] at hi; omega
          have hj' : j' < d'.Q.length := by simp [hCons] at hj; omega
          exact Or.inr ⟨i', j', hi', hj', by omega,
            by simpa [hCons] using hQi, by simpa [hCons] using hQj⟩
  · have hp_ne_qj : p ≠ d.Q[j] := fun heq => by
      rcases hqj_ab with h1 | h11
      · exact hp_ne1 (heq ▸ h1)
      · exact hp_ne11 (heq ▸ h11)
    have hj : j < d.Q.length := by omega
    rw [hErase]
    refine ⟨(mem_eraseIdx_iff_of_nodup h.nodupQ hj p).2 ⟨hord.1, hp_ne_qj⟩, ?_⟩
    rcases hord.2 with hnot | ⟨i, r, hi, hr, hlt, hQi, hQr⟩
    · exact Or.inl (fun hm => hnot ((mem_eraseIdx_iff_of_nodup h.nodupQ hj p').1 hm).1)
    · by_cases hrj : r = j
      · subst r; rw [← hQr]
        exact Or.inl (fun hm => ((mem_eraseIdx_iff_of_nodup h.nodupQ hj d.Q[j]).1 hm).2 rfl)
      · have hij : i ≠ j := fun heq => by subst i; exact hp_ne_qj hQi.symm
        have hlen : (d.Q.eraseIdx j).length = d.Q.length - 1 := List.length_eraseIdx_of_lt hj
        let i' := if i < j then i else i - 1
        let r' := if r < j then r else r - 1
        have hi' : i' < (d.Q.eraseIdx j).length := by dsimp only [i']; split_ifs <;> omega
        have hr' : r' < (d.Q.eraseIdx j).length := by dsimp only [r']; split_ifs <;> omega
        have hlt' : i' < r' := by dsimp only [i', r']; split_ifs <;> omega
        have hQi' : (d.Q.eraseIdx j)[i']'hi' = p := by
          by_cases h1 : i < j
          · have heq_i : i' = i := by simp [i', h1]
            simp only [heq_i]
            rw [eraseIdx_getElem_lt (by omega) h1]; exact hQi
          · have heq_i : i' = i - 1 := by simp [i', h1]
            simp only [heq_i]
            rw [eraseIdx_getElem_ge (by omega) hj (by omega)]
            have : i - 1 + 1 = i := by omega
            simp only [this]; exact hQi
        have hQr' : (d.Q.eraseIdx j)[r']'hr' = p' := by
          by_cases h1 : r < j
          · have heq_r : r' = r := by simp [r', h1]
            simp only [heq_r]
            rw [eraseIdx_getElem_lt (by omega) h1]; exact hQr
          · have heq_r : r' = r - 1 := by simp [r', h1]
            simp only [heq_r]
            rw [eraseIdx_getElem_ge (by omega) hj (by omega)]
            have : r - 1 + 1 = r := by omega
            simp only [this]; exact hQr
        exact Or.inr ⟨i', r', hi', hr', hlt', hQi', hQr'⟩

/-- Multi-step preservation of `QueueBeforeOrAbsent`. -/
theorem queueBeforeOrAbsent_preserved_exec {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg)
    (σ : Schedule n) {p p' : Fin n}
    (hord : QueueBeforeOrAbsent (extractQueue cfg) p p')
    (hstay : ∀ σ₁ σ₂, σ = σ₁ ++ σ₂ → σ₂ ≠ [] → ((execCfg cfg σ₁).pc p).inWaitRoom = true) :
    QueueBeforeOrAbsent (extractQueue (execCfg cfg σ)) p p' ∧
      (execCfg cfg σ).pc p' ≠ .line7 := by
  induction σ generalizing cfg with
  | nil =>
    have h := mainInv_extractDecomp hreach
    exact ⟨hord, not_in_cs_of_queueBeforeOrAbsent h hord⟩
  | cons a σ ih =>
    have hwait : (cfg.pc p).inWaitRoom = true := hstay [] (a :: σ) rfl (List.cons_ne_nil _ _)
    have h := mainInv_extractDecomp hreach
    have hreach' : Reachable (stepAct cfg a).cfg' := hreach.step a
    have h' := mainInv_extractDecomp hreach'
    have hord' := stepAct_preserves_queueBeforeOrAbsent h a h' hwait hord
    exact ih hreach' hord' (fun σ₁ σ₂ heq hne => hstay (a :: σ₁) σ₂ (by simp [heq]) hne)

/-- **Theorem 4.2 (Airline First Come First Served — AFCFS):**
Suppose process `p` finishes its doorway (Lines 1–2) at `cfg₁` (`cfg₁.pc p = line3`),
after an intermediate schedule `σ₂` process `p'` begins a fresh passage at `cfg₂ = execCfg cfg₁ σ₂`
(`p' ∉ extractQueue cfg₂`, holding both initially and immediately after any successful Exit), and
throughout `σ₂ ++ σ₃` process `p` remains in the Try waiting room prior to entering CS. Then `p'`
does not enter the CS (`pc p' ≠ line7`) at the end of `σ₃` (or at any prefix before `p` enters CS). -/
theorem theorem_4_2_afcfs {n : Nat} {cfg₁ : JJ18Cfg n} (hreach₁ : Reachable cfg₁)
    (σ₂ σ₃ : Schedule n) {p p' : Fin n}
    (hdoorway : cfg₁.pc p = .line3)
    (hp'_fresh : p' ∉ extractQueue (execCfg cfg₁ σ₂))
    (hstay₂ : ∀ τ₁ τ₂, σ₂ = τ₁ ++ τ₂ → τ₂ ≠ [] → ((execCfg cfg₁ τ₁).pc p).inWaitRoom = true)
    (hstay₃ : ∀ τ₁ τ₂, σ₃ = τ₁ ++ τ₂ → τ₂ ≠ [] →
      ((execCfg (execCfg cfg₁ σ₂) τ₁).pc p).inWaitRoom = true) :
    (execCfg (execCfg cfg₁ σ₂) σ₃).pc p' ≠ .line7 := by
  have h1 := mainInv_extractDecomp hreach₁
  have hp_in₁ : p ∈ extractQueue cfg₁ :=
    h1.mem_Q_of_inQueueActive (by simp [hdoorway, PC.inQueueActive])
  have hp_in₂ : p ∈ extractQueue (execCfg cfg₁ σ₂) := by
    have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c → p ∈ extractQueue c →
        (∀ τ₁ τ₂, τ = τ₁ ++ τ₂ → τ₂ ≠ [] → ((execCfg c τ₁).pc p).inWaitRoom = true) →
        p ∈ extractQueue (execCfg c τ) := by
      intro c τ
      induction τ generalizing c with
      | nil => intro _ hm _; exact hm
      | cons a τ ih =>
        intro hrc hm hst
        have hwait : (c.pc p).inWaitRoom = true := hst [] (a :: τ) rfl (List.cons_ne_nil _ _)
        have hc := mainInv_extractDecomp hrc
        have hrc' := hrc.step a
        have hc' := mainInv_extractDecomp hrc'
        obtain ⟨d'', hd'', hcls⟩ := mainInv_stepAct_classified hc a
        have hd_eq : extractDecomp (stepAct c a).cfg' = d'' := queueDecomp_unique hc' hd''
        have hm' : p ∈ extractQueue (stepAct c a).cfg' := by
          change p ∈ (extractDecomp (stepAct c a).cfg').Q
          rw [hd_eq]
          have hp_ne7 : c.pc p ≠ .line7 := by
            cases hpc : c.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
          have hp_ne1 : c.pc p ≠ .line1 := by
            cases hpc : c.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
          have hp_ne11 : c.pc p ≠ .line11 := by
            cases hpc : c.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
          rcases hcls with hEq | ⟨π, _, hApp⟩ | ⟨π, hπ7, hCons⟩ | ⟨j, hj1, hqj_ab, hErase⟩
          · rw [hEq]; exact hm
          · rw [hApp]; exact List.mem_append_left _ hm
          · change p ∈ (extractDecomp c).Q at hm
            rw [hCons, List.mem_cons] at hm; exact hm.resolve_left (fun heq => hp_ne7 (heq ▸ hπ7))
          · rw [hErase, mem_eraseIdx_iff_of_nodup hc.nodupQ (by omega)]
            refine ⟨hm, fun heq => ?_⟩
            rcases hqj_ab with h1 | h11
            · exact hp_ne1 (heq ▸ h1)
            · exact hp_ne11 (heq ▸ h11)
        exact ih _ hrc' hm' (fun τ₁ τ₂ heq hne => hst (a :: τ₁) τ₂ (by simp [heq]) hne)
    exact hgen cfg₁ σ₂ hreach₁ hp_in₁ hstay₂
  have hord₂ : QueueBeforeOrAbsent (extractQueue (execCfg cfg₁ σ₂)) p p' :=
    ⟨hp_in₂, Or.inl hp'_fresh⟩
  exact (queueBeforeOrAbsent_preserved_exec (hreach₁.exec σ₂) σ₃ hord₂ hstay₃).2

/-! ## Section 6: Wait-Free Exit (`≤ 2` Steps) and Fast Abort (`≤ 6` Steps) -/

/-- Remaining worst-case own steps to reach Remainder (`line1`) from Exit (`line7, line8`). -/
def exitCountdown : PC → Nat
  | .line7 => 2
  | .line8 => 1
  | _ => 0

/-- Remaining worst-case own steps to reach Remainder (`line1`) once an abort is active. -/
def abortCountdown : PC → Nat
  | .line1 => 6
  | .line2 => 5
  | .line3 => 4
  | .line4 => 4
  | .line5 => 4
  | .line6 => 4
  | .line9 => 3
  | .line7 => 2
  | .line10 => 2
  | .line8 => 1
  | .line11 => 1

/-- Single step of `p` from Exit (`line7` or `line8`) either reaches `line1` or strictly decreases
`exitCountdown` while keeping `p` in Exit. -/
private theorem exitCountdown_step_self {n : Nat} (cfg : JJ18Cfg n) (p : Fin n)
    (hexit : cfg.pc p = .line7 ∨ cfg.pc p = .line8) :
    (stepProc cfg p).cfg'.pc p = .line1 ∨
      (((stepProc cfg p).cfg'.pc p = .line7 ∨ (stepProc cfg p).cfg'.pc p = .line8) ∧
        exitCountdown ((stepProc cfg p).cfg'.pc p) < exitCountdown (cfg.pc p)) := by
  rcases hexit with h7 | h8
  · simp only [stepProc, h7, Function.update_self]
    split_ifs
    · exact Or.inr ⟨Or.inr rfl, by decide⟩
    · exact Or.inl rfl
  · simp only [stepProc, h8]
    cases cfg.v p <;> exact Or.inl (by simp)

/-- **Wait-Free Exit (`≤ 2` Own Steps, Section 5):** From any configuration where `cfg.pc p = line7`,
in any schedule `σ` giving `p` at least `2` own steps (under arbitrary interleaving of all other
processes), there is a prefix `σ₁ <+: σ` with `procStepCount p σ₁ ≤ 2` at which `p` has returned
to Remainder (`line1`). -/
theorem wait_free_exit {n : Nat} (cfg : JJ18Cfg n) (σ : Schedule n) (p : Fin n)
    (h7 : cfg.pc p = .line7) (hsteps : 2 ≤ procStepCount p σ) :
    ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ σ₂ ∧
      procStepCount p σ₁ ≤ 2 ∧ (execCfg cfg σ₁).pc p = .line1 := by
  suffices hgen : ∀ (k : Nat) (c : JJ18Cfg n) (τ : Schedule n),
      (c.pc p = .line7 ∨ c.pc p = .line8) →
      exitCountdown (c.pc p) ≤ k →
      k ≤ procStepCount p τ →
      ∃ τ₁ τ₂, τ = τ₁ ++ τ₂ ∧ procStepCount p τ₁ ≤ k ∧ (execCfg c τ₁).pc p = .line1 by
    exact hgen 2 cfg σ (Or.inl h7) (by simp [h7, exitCountdown]) hsteps
  intro k
  induction k with
  | zero =>
    intro c _ hexit hle _
    rcases hexit with he | he <;> simp [he, exitCountdown] at hle
  | succ k ih =>
    intro c τ hexit hle hcnt
    induction τ generalizing c with
    | nil => simp at hcnt
    | cons a τ ihτ =>
      cases a with
      | abort q =>
        have hcnt' : k + 1 ≤ procStepCount p τ := by
          rw [procStepCount_cons] at hcnt; simpa using hcnt
        have hpc_eq : (stepAct c (.abort q)).cfg'.pc p = c.pc p := rfl
        obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ihτ (stepAct c (.abort q)).cfg'
          (hpc_eq.symm ▸ hexit) (hpc_eq.symm ▸ hle) hcnt'
        exact ⟨.abort q :: τ₁, τ₂, by simp [hEq],
          by rw [procStepCount_cons]; simpa using hle1, hdone⟩
      | step q =>
        by_cases hqp : q = p
        · subst hqp
          rw [procStepCount_cons] at hcnt
          simp only [ite_true] at hcnt
          rcases exitCountdown_step_self c q hexit with hdone | ⟨hexit', hlt⟩
          · exact ⟨[.step q], τ, rfl, by rw [procStepCount_cons]; simp, hdone⟩
          · obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ih (stepProc c q).cfg' τ hexit'
              (by omega) (by omega)
            exact ⟨.step q :: τ₁, τ₂, by simp [hEq],
              by rw [procStepCount_cons]; simp; omega, hdone⟩
        · have hne : (SchedAct.step q : SchedAct n) ≠ .step p := fun h => hqp (by cases h; rfl)
          have hcnt' : k + 1 ≤ procStepCount p τ := by
            rw [procStepCount_cons] at hcnt; simpa [hne] using hcnt
          have hpc_eq : (stepProc c q).cfg'.pc p = c.pc p := (stepProc_other_locals c hqp).1
          obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ihτ (stepProc c q).cfg'
            (hpc_eq.symm ▸ hexit) (hpc_eq.symm ▸ hle) hcnt'
          exact ⟨.step q :: τ₁, τ₂, by simp [hEq],
            by rw [procStepCount_cons]; simpa [hne] using hle1, hdone⟩

/-- Predicate that process `p` is committed to aborting (either in Try with `abortFlag p = true`,
or already executing Exit/Abort `line7..line11`). -/
def AbortingState {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : Prop :=
  cfg.abortFlag p = true ∨
    cfg.pc p = .line7 ∨ cfg.pc p = .line8 ∨
    cfg.pc p = .line9 ∨ cfg.pc p = .line10 ∨ cfg.pc p = .line11

/-- Stepping `p` in an `AbortingState` either returns `p` to Remainder (`line1`) or stays in an
`AbortingState` with strictly smaller `abortCountdown`. -/
private theorem abortCountdown_step_self {n : Nat} (cfg : JJ18Cfg n) (p : Fin n)
    (hab : AbortingState cfg p) :
    (stepProc cfg p).cfg'.pc p = .line1 ∨
      (AbortingState (stepProc cfg p).cfg' p ∧
        abortCountdown ((stepProc cfg p).cfg'.pc p) < abortCountdown (cfg.pc p)) := by
  cases hpc : cfg.pc p with
  | line1 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp only [stepProc, hpc, Function.update_self]
    split_ifs <;> exact Or.inr ⟨Or.inl haf, by decide⟩
  | line2 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp only [stepProc, hpc, Function.update_self]
    exact Or.inr ⟨Or.inl haf, by decide⟩
  | line3 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp only [stepProc, hpc, stepFASPred]
    cases cfg.nodeVal (cfg.pred p) <;> simp [haf, AbortingState, abortCountdown]
  | line4 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp [stepProc, hpc, haf, AbortingState, abortCountdown]
  | line5 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp [stepProc, hpc, haf, AbortingState, abortCountdown]
  | line6 =>
    have haf : cfg.abortFlag p = true := by
      rcases hab with h | h | h | h | h | h
      · exact h
      all_goals (rw [hpc] at h; cases h)
    simp only [stepProc, hpc, stepFASPred]
    cases cfg.nodeVal (cfg.pred p) <;> simp [haf, AbortingState, abortCountdown]
  | line7 =>
    simp only [stepProc, hpc, Function.update_self]
    split_ifs
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl (by simp))), by decide⟩
    · exact Or.inl rfl
  | line8 =>
    simp only [stepProc, hpc]; cases cfg.v p <;> exact Or.inl (by simp)
  | line9 =>
    simp only [stepProc, hpc]
    cases cfg.nodeVal (cfg.pred p) <;> simp [AbortingState, abortCountdown]
  | line10 =>
    simp only [stepProc, hpc, Function.update_self]
    split_ifs
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))), by decide⟩
    · exact Or.inl rfl
  | line11 =>
    simp only [stepProc, hpc]; cases cfg.v p <;> exact Or.inl (by simp)

/-- **Fast Abort (`≤ 6` Own Steps, Theorem 5.4 / Section 2.1):** Whenever process `p` is in an
`AbortingState` (immediately after receiving `.abort p` anywhere in Try `line2..line6`, or even
with `abortFlag p = true` at `line1`), in any schedule `σ` giving `p` at least `6` own steps
(under arbitrary interleaving), `p` reaches Remainder (`line1`) within at most `6` own steps. -/
theorem fast_abort_of_abortingState {n : Nat} (cfg : JJ18Cfg n) (σ : Schedule n) (p : Fin n)
    (hab : AbortingState cfg p) (hsteps : 6 ≤ procStepCount p σ) :
    ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ σ₂ ∧
      procStepCount p σ₁ ≤ 6 ∧ (execCfg cfg σ₁).pc p = .line1 := by
  have hle6 : abortCountdown (cfg.pc p) ≤ 6 := by cases cfg.pc p <;> decide
  suffices hgen : ∀ (k : Nat) (c : JJ18Cfg n) (τ : Schedule n),
      AbortingState c p →
      abortCountdown (c.pc p) ≤ k →
      k ≤ procStepCount p τ →
      ∃ τ₁ τ₂, τ = τ₁ ++ τ₂ ∧ procStepCount p τ₁ ≤ k ∧ (execCfg c τ₁).pc p = .line1 by
    exact hgen 6 cfg σ hab hle6 hsteps
  intro k
  induction k with
  | zero =>
    intro c _ _ hle _
    cases hpc : c.pc p <;> simp [hpc, abortCountdown] at hle
  | succ k ih =>
    intro c τ hab_c hle hcnt
    induction τ generalizing c with
    | nil => simp at hcnt
    | cons a τ ihτ =>
      cases a with
      | abort q =>
        have hcnt' : k + 1 ≤ procStepCount p τ := by
          rw [procStepCount_cons] at hcnt; simpa using hcnt
        have hpc_eq : (stepAct c (.abort q)).cfg'.pc p = c.pc p := rfl
        have hab' : AbortingState (stepAct c (.abort q)).cfg' p := by
          rcases hab_c with haf | h7 | h8 | h9 | h10 | h11
          · left
            by_cases hqp : q = p
            · subst hqp; dsimp only [stepAct]; split_ifs <;> simp [haf]
            · exact (stepAct_abort_other c hqp).2.2.2.2.1.trans haf
          · exact Or.inr (Or.inl h7)
          · exact Or.inr (Or.inr (Or.inl h8))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h11))))
        obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ihτ (stepAct c (.abort q)).cfg'
          hab' (hpc_eq.symm ▸ hle) hcnt'
        exact ⟨.abort q :: τ₁, τ₂, by simp [hEq],
          by rw [procStepCount_cons]; simpa using hle1, hdone⟩
      | step q =>
        by_cases hqp : q = p
        · subst hqp
          rw [procStepCount_cons] at hcnt
          simp only [ite_true] at hcnt
          rcases abortCountdown_step_self c q hab_c with hdone | ⟨hab', hlt⟩
          · exact ⟨[.step q], τ, rfl, by rw [procStepCount_cons]; simp, hdone⟩
          · obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ih (stepProc c q).cfg' τ hab'
              (by omega) (by omega)
            exact ⟨.step q :: τ₁, τ₂, by simp [hEq],
              by rw [procStepCount_cons]; simp; omega, hdone⟩
        · have hne : (SchedAct.step q : SchedAct n) ≠ .step p := fun h => hqp (by cases h; rfl)
          have hcnt' : k + 1 ≤ procStepCount p τ := by
            rw [procStepCount_cons] at hcnt; simpa [hne] using hcnt
          have hloc := stepProc_other_locals c hqp
          have hab' : AbortingState (stepProc c q).cfg' p := by
            unfold AbortingState at hab_c ⊢; rw [hloc.1, hloc.2.2.2.2.1]; exact hab_c
          obtain ⟨τ₁, τ₂, hEq, hle1, hdone⟩ := ihτ (stepProc c q).cfg'
            hab' (hloc.1.symm ▸ hle) hcnt'
          exact ⟨.step q :: τ₁, τ₂, by simp [hEq],
            by rw [procStepCount_cons]; simpa [hne] using hle1, hdone⟩

/-- **Fast Abort after `.abort p` in Try (`≤ 6` Own Steps):** If process `p` is in the Try section
outside Remainder (`(cfg.pc p).inTryPostLine1 = true`) and receives `.abort p`, then in any
subsequent schedule `σ` containing at least `6` own steps of `p`, `p` reaches Remainder (`line1`)
within at most `6` of its own steps. -/
theorem fast_abort {n : Nat} (cfg : JJ18Cfg n) (σ : Schedule n) (p : Fin n)
    (htry : (cfg.pc p).inTryPostLine1 = true) (hsteps : 6 ≤ procStepCount p σ) :
    ∃ σ₁ σ₂ : Schedule n, σ = σ₁ ++ σ₂ ∧
      procStepCount p σ₁ ≤ 6 ∧ (execCfg (stepAct cfg (.abort p)).cfg' σ₁).pc p = .line1 := by
  have hab : AbortingState (stepAct cfg (.abort p)).cfg' p := by
    left; simp [stepAct, htry]
  exact fast_abort_of_abortingState (stepAct cfg (.abort p)).cfg' σ p hab hsteps

end PNP.JayantiJ18InvariantsAndAFCFS
