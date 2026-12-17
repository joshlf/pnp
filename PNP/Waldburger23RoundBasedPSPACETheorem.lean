/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23SharedMemoryCore
import PNP.Waldburger23RoundBasedFootprintCore
import PNP.Waldburger23RoundBasedQBFCore

/-!
# Round-Based Shared-Memory PSPACE Completeness (`Waldburger23` + Inlined `BMSW22`)

Completes the PSPACE-completeness theorem for round-based shared-memory presence reachability
(`Theorem 20` and `Proposition 19`) on top of `PNP.Waldburger23RoundBasedQBFCore` and
`PNP.Waldburger23RoundBasedFootprintCore`:
- `pQBF_lemma27` (`BMSW22 Lemma 27`): round-by-round gadget and message symbol invariant;
- `pQBF_cover_iff` (`Proposition 19` / `BMSW22 Theorem 23`): uninitialized `v = 0, dim = 1` `COVER`
  PSPACE-hardness from `3-QBF`;
- `bmsw22_fig7b_bug_witness`: concrete refutation of the literal inverted `Figure 7b` gadget;
- `waldburger23_theorem20_pspace_complete` (`Theorem 20`): combined `PSPACE`-completeness theorem.
-/

set_option autoImplicit false

namespace PNP.Waldburger23RoundBasedPSPACETheorem

open PNP.Waldburger23SharedMemoryCore
open PNP.Waldburger23RoundBasedFootprintCore
open PNP.Waldburger23RoundBasedQBFCore
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: `BMSW22 Lemma 27` & `Proposition 19` (`pQBF` Completeness) -/

section PQBFCompleteness

private theorem boolBit_le_one (b : Bool) : boolBit b ≤ 1 := by cases b <;> decide

private theorem valMsg_toNat_le_two (m : ValMsg) : m.toNat ≤ 2 := by cases m <;> decide

private theorem pQBF_mem_gadget_writeLit (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) :
    ⟨pQBF_gStart φ i val, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i val),
      pQBF_gWrote φ i val⟩ ∈ (pQBF φ).trans :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨(i, val), mem_finBoolList (i, val),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))⟩)

private theorem pQBF_mem_gadget_inc (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) :
    ⟨pQBF_gWrote φ i val, .inc, pQBF_gReady φ i val⟩ ∈ (pQBF φ).trans :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨(i, val), mem_finBoolList (i, val),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)

private theorem pQBF_mem_gadget_readMsg (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg) :
    ⟨pQBF_gReady φ i val, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      (pQBF_msgSym φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ msg), pQBF_gRead φ i val msg⟩ ∈ (pQBF φ).trans := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(i, val), mem_finBoolList (i, val), ?_⟩)
  cases msg
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_right _ List.mem_cons_self

private theorem pQBF_mem_gadget_writeMsg (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg) :
    ⟨pQBF_gRead φ i val msg, .write ⟨0, Nat.zero_lt_one⟩
      (pQBF_msgSym φ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (qbfNextBit i.val val msg).2),
      pQBF_gStart φ i (qbfNextBit i.val val msg).1⟩ ∈ (pQBF φ).trans := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(i, val), mem_finBoolList (i, val), ?_⟩)
  cases msg
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem pQBF_mem_fixed_yesInc (φ : QBF3) :
    ⟨pQBF_qyes φ, .inc, pQBF_qYesInc φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem pQBF_mem_fixed_yesWrite (φ : QBF3) :
    ⟨pQBF_qYesInc φ, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .yes),
      pQBF_qpsi φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem pQBF_mem_fixed_noInc (φ : QBF3) :
    ⟨pQBF_qno φ, .inc, pQBF_qNoInc φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem pQBF_mem_fixed_noWrite (φ : QBF3) :
    ⟨pQBF_qNoInc φ, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ .no),
      pQBF_qpsi φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

private theorem pQBF_mem_fixed_intInc (φ : QBF3) :
    ⟨pQBF_qint φ, .inc, pQBF_qint φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))

private theorem pQBF_mem_fixed_intRead (φ : QBF3) :
    ⟨pQBF_qint φ, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      (pQBF_msgSym φ ⟨2 * φ.m, Nat.lt_succ_self _⟩ .yes), pQBF_qerr φ⟩ ∈ (pQBF φ).trans :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

private theorem pQBF_no_round0_incTarget (φ : QBF3) :
    (¬ RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, 0)) ∧
    (¬ RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, 0)) ∧
    (∀ i val, ¬ RBCoverLoc (pQBF φ) (pQBF_gReady φ i val, 0)) ∧
    (∀ i val msg, ¬ RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, 0)) ∧
    (∀ j msg, ¬ RBCanWrite (pQBF φ) 0 (pQBF_reg0 φ) (pQBF_msgSym φ j msg)) := by
  have hYI : ¬ RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, 0) := by
    intro h
    have hnon : pQBFInitState φ (pQBF_qYesInc φ) = false :=
      pQBF_initState_false_of_val φ (by simp [pQBF_qYesInc]) (by simp [pQBF_qYesInc])
        (fun i => by simp [pQBF_qYesInc]; omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hpos, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨i', val', hq, _⟩ |
      ⟨i', val', m', hq, _⟩ | ⟨i', val', m', hq, _⟩
    · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qYesInc, pQBF_qClause] at hv; omega
    case inr.inr.inr.inr.inl => omega
    all_goals
      have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      simp [pQBF_qYesInc, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
      try omega
  have hNI : ¬ RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, 0) := by
    intro h
    have hnon : pQBFInitState φ (pQBF_qNoInc φ) = false :=
      pQBF_initState_false_of_val φ (by simp [pQBF_qNoInc]) (by simp [pQBF_qNoInc])
        (fun i => by simp [pQBF_qNoInc]; omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, hpos, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨i', val', hq, _⟩ |
      ⟨i', val', m', hq, _⟩ | ⟨i', val', m', hq, _⟩
    · exfalso; have hv := congrArg Fin.val hq; simp [pQBF_qNoInc, pQBF_qClause] at hv; omega
    case inr.inr.inr.inr.inr.inr.inl => omega
    all_goals
      have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      simp [pQBF_qNoInc, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
      try omega
  have hRdy : ∀ i val, ¬ RBCoverLoc (pQBF φ) (pQBF_gReady φ i val, 0) := by
    intro i val h
    have hnon : pQBFInitState φ (pQBF_gReady φ i val) = false :=
      pQBF_initState_false_of_val φ (by cases val <;> simp [pQBF_gReady, boolBit] <;> omega)
        (by cases val <;> simp [pQBF_gReady, boolBit] <;> omega)
        (fun i' => by cases val <;> simp [pQBF_gReady, boolBit] <;> omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨_, _, _, hpos, _⟩ |
      ⟨i', val', m', hq, _⟩ | ⟨i', val', m', hq, _⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => omega
    all_goals
      have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      cases val <;> simp [pQBF_gReady, boolBit, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gRead, pQBF_gStart] at hv <;>
        try omega
  have hRd : ∀ i val msg, ¬ RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, 0) := by
    intro i val msg h
    have hnon : pQBFInitState φ (pQBF_gRead φ i val msg) = false :=
      pQBF_initState_false_of_val φ
        (by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
        (by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
        (fun i' => by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨i', val', hq, _⟩ |
      ⟨i', val', _, _, hs, _⟩ | ⟨i', val', m', hq, _⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact hRdy i' val' hs
    all_goals
      have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat, pQBF_qClause, pQBF_qNo1,
        pQBF_qNo2, pQBF_qno, pQBF_qpsi, pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote,
        pQBF_gReady, pQBF_gStart] at hv <;> try omega
  refine ⟨hYI, hNI, hRdy, hRd, fun j msg hw => ?_⟩
  rcases pQBF_canWrite_inv hw with ⟨i, val, hd, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨i, val, m', _, hs⟩
  · exact pQBF_litSym_ne_msgSym φ i val j msg hd.symm
  · exact hYI hs
  · exact hNI hs
  · exact hRd i val m' hs

private theorem pQBF_gWrote_iff (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (k : Nat) :
    RBCoverLoc (pQBF φ) (pQBF_gWrote φ i val, k) ↔ RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k) := by
  constructor
  · intro h
    have hnon : pQBFInitState φ (pQBF_gWrote φ i val) = false :=
      pQBF_initState_false_of_val φ (by cases val <;> simp [pQBF_gWrote, boolBit] <;> omega)
        (by cases val <;> simp [pQBF_gWrote, boolBit] <;> omega)
        (fun i' => by cases val <;> simp [pQBF_gWrote, boolBit] <;> omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, hs⟩ | ⟨i', val', hq, _⟩ |
      ⟨i', val', m', hq, _⟩ | ⟨i', val', m', hq, _⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      have hv := congrArg Fin.val hq; cases val <;> cases val' <;> simp [pQBF_gWrote, boolBit] at hv
      · have : i = i' := Fin.ext (by omega); subst this; exact hs
      · omega
      · omega
      · have : i = i' := Fin.ext (by omega); subst this; exact hs
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      cases val <;> simp [pQBF_gWrote, boolBit, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv <;>
        try omega
  · intro hs; exact (rb_step_write_cover (pQBF_mem_gadget_writeLit φ i val) rfl hs).2

private theorem pQBF_gReady_iff (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (k : Nat) :
    RBCoverLoc (pQBF φ) (pQBF_gReady φ i val, k + 1) ↔ RBCoverLoc (pQBF φ) (pQBF_gWrote φ i val, k) := by
  constructor
  · intro h
    rcases pQBF_cover_inv h (Or.inl (Nat.succ_pos k)) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨i', val', hq, _, hs⟩ |
      ⟨i', val', m', hq, _⟩ | ⟨i', val', m', hq, _⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      have hv := congrArg Fin.val hq; cases val <;> cases val' <;> simp [pQBF_gReady, boolBit] at hv
      · have : i = i' := Fin.ext (by omega); subst this; exact hs
      · omega
      · omega
      · have : i = i' := Fin.ext (by omega); subst this; exact hs
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      cases val <;> simp [pQBF_gReady, boolBit, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gRead, pQBF_gStart] at hv <;>
        try omega
  · intro hs; exact rb_step_inc_cover (pQBF_mem_gadget_inc φ i val) rfl hs

private theorem pQBF_gRead_iff (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (msg : ValMsg) (k : Nat) :
    RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, k) ↔
      RBCoverLoc (pQBF φ) (pQBF_gReady φ i val, k) ∧
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ msg) := by
  constructor
  · intro h
    have hnon : pQBFInitState φ (pQBF_gRead φ i val msg) = false :=
      pQBF_initState_false_of_val φ
        (by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
        (by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
        (fun i' => by cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat] <;> omega)
    rcases pQBF_cover_inv h (Or.inr hnon) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨i', val', hq, _⟩ | ⟨i', val', hq, _⟩ |
      ⟨i', val', m', hq, hs, hw⟩ | ⟨i', val', m', hq, _⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      have hv := congrArg Fin.val hq
      simp only [pQBF_gRead] at hv
      have hvb := boolBit_le_one val
      have hvb' := boolBit_le_one val'
      have hvm := valMsg_toNat_le_two msg
      have hvm' := valMsg_toNat_le_two m'
      have hiEq : i = i' := Fin.ext (by omega)
      have hvalEq : val = val' := by
        have hb : boolBit val = boolBit val' := by omega
        cases val <;> cases val' <;> simp [boolBit] at hb ⊢
      have hmsgEq : msg = m' := by
        have hm : msg.toNat = m'.toNat := by omega
        cases msg <;> cases m' <;> simp [ValMsg.toNat] at hm ⊢
      subst hiEq; subst hvalEq; subst hmsgEq; exact ⟨hs, hw⟩
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      try (have := boolBit_le_one val')
      try (have := valMsg_toNat_le_two m')
      cases val <;> cases msg <;> simp [pQBF_gRead, boolBit, ValMsg.toNat, pQBF_qClause, pQBF_qNo1,
        pQBF_qNo2, pQBF_qno, pQBF_qpsi, pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote,
        pQBF_gReady, pQBF_gStart] at hv <;> try omega
  · rintro ⟨hs, hw⟩
    exact uninit_rb_step_read_cover (pQBF_uninit φ) (pQBF_mem_gadget_readMsg φ i val msg) rfl
      (Nat.zero_le k) hs hw

private theorem pQBF_litSym_canWrite_iff (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) (k : Nat) :
    RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litSym φ i val) ↔
      RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k) := by
  constructor
  · intro hw
    rcases pQBF_canWrite_inv hw with ⟨i', val', hd, hs⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨i', val', m', hd, _⟩
    · obtain ⟨rfl, rfl⟩ := pQBF_litSym_inj φ hd; exact hs
    · exact absurd hd (pQBF_litSym_ne_msgSym φ i val _ _)
    · exact absurd hd (pQBF_litSym_ne_msgSym φ i val _ _)
    · exact absurd hd (pQBF_litSym_ne_msgSym φ i val _ _)
  · intro hs; exact (rb_step_write_cover (pQBF_mem_gadget_writeLit φ i val) rfl hs).1

private theorem pQBF_gStart_succ_iff (φ : QBF3) (i : Fin (2 * φ.m)) (val' : Bool) (k : Nat) :
    RBCoverLoc (pQBF φ) (pQBF_gStart φ i val', k + 1) ↔
      ∃ val msg, (qbfNextBit i.val val msg).1 = val' ∧
        RBCoverLoc (pQBF φ) (pQBF_gRead φ i val msg, k + 1) := by
  constructor
  · intro h
    rcases pQBF_cover_inv h (Or.inl (Nat.succ_pos k)) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, vb, hq, _⟩ | ⟨_, vb, hq, _⟩ | ⟨_, vb, mg, hq, _⟩ |
      ⟨i', val, msg, hq, hs⟩
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
      have hv := congrArg Fin.val hq
      simp only [pQBF_gStart] at hv
      have h1 := boolBit_le_one val'
      have h2 := boolBit_le_one (qbfNextBit i'.val val msg).1
      have hi : i = i' := Fin.ext (by omega)
      subst hi
      have hvb : (qbfNextBit i.val val msg).1 = val' := by
        have hb : boolBit (qbfNextBit i.val val msg).1 = boolBit val' := by omega
        cases hb' : (qbfNextBit i.val val msg).1 <;> cases val' <;> simp [boolBit, hb'] at hb ⊢
      exact ⟨val, msg, hvb, hs⟩
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      try (have := boolBit_le_one vb)
      try (have := valMsg_toNat_le_two mg)
      cases val' <;> simp [pQBF_gStart, boolBit, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead] at hv <;>
        try omega
  · rintro ⟨val, msg, rfl, hs⟩
    exact (rb_step_write_cover (pQBF_mem_gadget_writeMsg φ i val msg) rfl hs).2

private theorem pQBF_msgSym_zero_iff (φ : QBF3) (msg : ValMsg) (k : Nat) :
    RBCanWrite (pQBF φ) (k + 1) (pQBF_reg0 φ) (pQBF_msgSym φ ⟨0, Nat.zero_lt_succ _⟩ msg) ↔
      (msg = .yes ∧ RBCoverLoc (pQBF φ) (pQBF_qyes φ, k)) ∨
      (msg = .no ∧ RBCoverLoc (pQBF φ) (pQBF_qno φ, k)) := by
  have hyInc : RBCoverLoc (pQBF φ) (pQBF_qYesInc φ, k + 1) →
      RBCoverLoc (pQBF φ) (pQBF_qyes φ, k) := by
    intro h; rcases pQBF_cover_inv h (Or.inl (Nat.succ_pos k)) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, _, hs⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, _, hq, _⟩ | ⟨_, _, _, hq, _⟩
    case inr.inr.inr.inr.inl => exact hs
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      simp [pQBF_qYesInc, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
      try omega
  have hnInc : RBCoverLoc (pQBF φ) (pQBF_qNoInc φ, k + 1) →
      RBCoverLoc (pQBF φ) (pQBF_qno φ, k) := by
    intro h; rcases pQBF_cover_inv h (Or.inl (Nat.succ_pos k)) with
      ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, _, hs⟩ |
      ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, _, hq, _⟩ | ⟨_, _, _, hq, _⟩
    case inr.inr.inr.inr.inr.inr.inl => exact hs
    all_goals
      exfalso; have hv := congrArg Fin.val hq
      simp [pQBF_qNoInc, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
        pQBF_qYesInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
      try omega
  constructor
  · intro hw
    rcases pQBF_canWrite_inv hw with ⟨i, val, hd, _⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨i, val, m', hd, _⟩
    · exact absurd hd.symm (pQBF_litSym_ne_msgSym φ i val _ _)
    · exact Or.inl ⟨(pQBF_msgSym_inj φ hd).2, hyInc hs⟩
    · exact Or.inr ⟨(pQBF_msgSym_inj φ hd).2, hnInc hs⟩
    · exfalso; have := congrArg Fin.val (pQBF_msgSym_inj φ hd).1; simp at this
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩)
    · have h1 := rb_step_inc_cover (pQBF_mem_fixed_yesInc φ) rfl hs
      exact (rb_step_write_cover (pQBF_mem_fixed_yesWrite φ) rfl h1).1
    · have h1 := rb_step_inc_cover (pQBF_mem_fixed_noInc φ) rfl hs
      exact (rb_step_write_cover (pQBF_mem_fixed_noWrite φ) rfl h1).1

private theorem pQBF_msgSym_succ_iff (φ : QBF3) {j : Nat} (hj : j < 2 * φ.m) (msg' : ValMsg) (k : Nat) :
    RBCanWrite (pQBF φ) (k + 1) (pQBF_reg0 φ)
        (pQBF_msgSym φ ⟨j + 1, Nat.succ_lt_succ hj⟩ msg') ↔
      ∃ val msg, (qbfNextBit j val msg).2 = msg' ∧
        RBCoverLoc (pQBF φ) (pQBF_gRead φ ⟨j, hj⟩ val msg, k + 1) := by
  constructor
  · intro hw
    rcases pQBF_canWrite_inv hw with ⟨i, val, hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨i, val, msg, hd, hs⟩
    · exact absurd hd.symm (pQBF_litSym_ne_msgSym φ i val _ _)
    · exfalso; have := congrArg Fin.val (pQBF_msgSym_inj φ hd).1; simp at this
    · exfalso; have := congrArg Fin.val (pQBF_msgSym_inj φ hd).1; simp at this
    · obtain ⟨hjEq, hmEq⟩ := pQBF_msgSym_inj φ hd
      have hiVal := congrArg Fin.val hjEq
      have hi : i = ⟨j, hj⟩ := Fin.ext (by dsimp at hiVal ⊢; omega)
      subst hi; exact ⟨val, msg, hmEq.symm, hs⟩
  · rintro ⟨val, msg, rfl, hs⟩
    exact (rb_step_write_cover (pQBF_mem_gadget_writeMsg φ ⟨j, hj⟩ val msg) rfl hs).1

/-- **Round-by-Round QBF Enumeration Invariant (`BMSW22 Lemma 27`).**
At round `k`, the coverable gadget start states `q_{val, i}` and writable literal symbols
encode `ν_k = next^k(0^{2m})`, `(q_ψ, k)` and `(q_int, k)` are coverable, and for `k > 0`
the writable message symbols `msg_j` encode `qbfNextMsgs φ ν_{k-1} j`. -/
theorem pQBF_lemma27 (φ : QBF3) (k : Nat) :
    let ν := Nat.repeat (qbfNext φ) k (fun _ => false)
    (∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k) ↔ ν i = val) ∧
    (∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litSym φ i val) ↔ ν i = val) ∧
    RBCoverLoc (pQBF φ) (pQBF_qpsi φ, k) ∧
    RBCoverLoc (pQBF φ) (pQBF_qint φ, k) ∧
    (0 < k → ∀ j : Fin (2 * φ.m + 1), ∀ msg : ValMsg,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ j msg) ↔
        qbfNextMsgs φ (Nat.repeat (qbfNext φ) (k - 1) (fun _ => false)) j.val = msg) := by
  induction k with
  | zero =>
    have h0 := pQBF_no_round0_incTarget φ
    have hgs : ∀ i val, RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, 0) ↔ false = val := by
      intro i val
      cases val
      · exact ⟨fun _ => rfl, fun _ => pQBF_gStart_false_init_cover φ i⟩
      · constructor
        · intro hc
          have hnon : pQBFInitState φ (pQBF_gStart φ i true) = false :=
            pQBF_initState_false_of_val φ (by simp [pQBF_gStart, boolBit])
              (by simp [pQBF_gStart, boolBit]; omega) (fun i' => by simp [pQBF_gStart, boolBit]; omega)
          rcases pQBF_cover_inv hc (Or.inr hnon) with
            ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
            ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, vb, hq, _⟩ | ⟨_, vb, hq, _⟩ | ⟨_, vb, mg, hq, _⟩ |
            ⟨i', val', m', _, hs⟩
          case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
            exact False.elim (h0.2.2.2.1 i' val' m' hs)
          all_goals
            exfalso; have hv := congrArg Fin.val hq
            try (have := boolBit_le_one vb)
            try (have := valMsg_toNat_le_two mg)
            simp [pQBF_gStart, boolBit, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
              pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_qerr, pQBF_gWrote, pQBF_gReady, pQBF_gRead] at hv
            try omega
        · intro h; cases h
    refine ⟨hgs, fun i val => (pQBF_litSym_canWrite_iff φ i val 0).trans (hgs i val),
      pQBF_qpsi_init_cover φ, pQBF_qint_init_cover φ, fun hk => by omega⟩
  | succ k ih =>
    rcases ih with ⟨ihStart, ihLit, ihQpsi, ihQint, _⟩
    let νk := Nat.repeat (qbfNext φ) k (fun _ => false)
    have h24 := pQBF_lemma24 φ k νk ihQpsi ihLit
    have hqpsi1 : RBCoverLoc (pQBF φ) (pQBF_qpsi φ, k + 1) := by
      cases hm : evalQBFMatrix φ νk
      · have hno := h24.2.2 hm
        have h1 := rb_step_inc_cover (pQBF_mem_fixed_noInc φ) rfl hno
        exact (rb_step_write_cover (pQBF_mem_fixed_noWrite φ) rfl h1).2
      · have hyes := h24.1.2 hm
        have h1 := rb_step_inc_cover (pQBF_mem_fixed_yesInc φ) rfl hyes
        exact (rb_step_write_cover (pQBF_mem_fixed_yesWrite φ) rfl h1).2
    have hqint1 : RBCoverLoc (pQBF φ) (pQBF_qint φ, k + 1) :=
      rb_step_inc_cover (pQBF_mem_fixed_intInc φ) rfl ihQint
    have hmsg : ∀ (j : Nat) (hj : j ≤ 2 * φ.m) (msg : ValMsg),
        RBCanWrite (pQBF φ) (k + 1) (pQBF_reg0 φ) (pQBF_msgSym φ ⟨j, Nat.lt_succ_of_le hj⟩ msg) ↔
          qbfNextMsgs φ νk j = msg := by
      intro j; induction j with
      | zero =>
        intro _ msg
        rw [pQBF_msgSym_zero_iff φ msg k, h24.1, h24.2]
        cases hm : evalQBFMatrix φ νk <;> cases msg <;> simp [qbfNextMsgs, hm]
      | succ j ihj =>
        intro hj msg'
        have hjlt : j < 2 * φ.m := hj
        rw [pQBF_msgSym_succ_iff φ hjlt msg' k]
        constructor
        · rintro ⟨val, msg, hbit, hread⟩
          obtain ⟨hrdy, hwmsg⟩ := (pQBF_gRead_iff φ ⟨j, hjlt⟩ val msg (k + 1)).1 hread
          have hval : νk ⟨j, hjlt⟩ = val := (ihStart ⟨j, hjlt⟩ val).1
            ((pQBF_gWrote_iff φ ⟨j, hjlt⟩ val k).1 ((pQBF_gReady_iff φ ⟨j, hjlt⟩ val k).1 hrdy))
          have hm : qbfNextMsgs φ νk j = msg := (ihj (by omega) msg).1 hwmsg
          simpa [qbfNextMsgs, hjlt, hval, hm] using hbit
        · intro hEq
          refine ⟨νk ⟨j, hjlt⟩, qbfNextMsgs φ νk j, ?_, ?_⟩
          · simpa [qbfNextMsgs, hjlt] using hEq
          · refine (pQBF_gRead_iff φ ⟨j, hjlt⟩ _ _ (k + 1)).2 ⟨?_, ?_⟩
            · exact (pQBF_gReady_iff φ _ _ k).2 ((pQBF_gWrote_iff φ _ _ k).2
                ((ihStart ⟨j, hjlt⟩ (νk ⟨j, hjlt⟩)).2 rfl))
            · exact (ihj (by omega) _).2 rfl
    have hstart1 : ∀ i : Fin (2 * φ.m), ∀ val' : Bool,
        RBCoverLoc (pQBF φ) (pQBF_gStart φ i val', k + 1) ↔ qbfNext φ νk i = val' := by
      intro i val'
      rw [pQBF_gStart_succ_iff φ i val' k]
      constructor
      · rintro ⟨val, msg, hbit, hread⟩
        obtain ⟨hrdy, hwmsg⟩ := (pQBF_gRead_iff φ i val msg (k + 1)).1 hread
        have hval : νk i = val := (ihStart i val).1
          ((pQBF_gWrote_iff φ i val k).1 ((pQBF_gReady_iff φ i val k).1 hrdy))
        have hm : qbfNextMsgs φ νk i.val = msg := (hmsg i.val (Nat.le_of_lt i.isLt) msg).1 hwmsg
        simpa [qbfNext, hval, hm] using hbit
      · intro hEq
        refine ⟨νk i, qbfNextMsgs φ νk i.val, hEq, ?_⟩
        refine (pQBF_gRead_iff φ i _ _ (k + 1)).2 ⟨?_, ?_⟩
        · exact (pQBF_gReady_iff φ i _ k).2 ((pQBF_gWrote_iff φ i _ k).2 ((ihStart i (νk i)).2 rfl))
        · exact (hmsg i.val (Nat.le_of_lt i.isLt) _).2 rfl
    exact ⟨hstart1, fun i val' => (pQBF_litSym_canWrite_iff φ i val' (k + 1)).trans (hstart1 i val'),
      hqpsi1, hqint1, fun _ j msg => hmsg j.val (Nat.le_of_lt_succ j.isLt) msg⟩

/-- **Round-Based Uninitialized `COVER` PSPACE-Hardness (`Proposition 19` / `BMSW22 Theorem 23`).**
For every `3-QBF` instance `φ`, state `q_err` is coverable in the uninitialized `v = 0, dim = 1`
protocol `pQBF φ` if and only if `φ` is valid. -/
theorem pQBF_cover_iff (φ : QBF3) :
    RBCover (pQBF φ) (pQBF_qerr φ) ↔ evalQBF3 φ = true := by
  have herrIff : ∀ k, RBCoverLoc (pQBF φ) (pQBF_qerr φ, k) ↔
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ ⟨2 * φ.m, Nat.lt_succ_self _⟩ .yes) := by
    intro k
    constructor
    · intro h
      have hnon : pQBFInitState φ (pQBF_qerr φ) = false :=
        pQBF_initState_false_of_val φ (by simp [pQBF_qerr]) (by simp [pQBF_qerr])
          (fun i => by simp [pQBF_qerr]; omega)
      rcases pQBF_cover_inv h (Or.inr hnon) with
        ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨_, hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ |
        ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨_, _, hw⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, _, hq, _⟩ | ⟨_, _, _, hq, _⟩
      case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact hw
      all_goals
        exfalso; have hv := congrArg Fin.val hq
        simp [pQBF_qerr, pQBF_qClause, pQBF_qNo1, pQBF_qNo2, pQBF_qno, pQBF_qpsi,
          pQBF_qYesInc, pQBF_qNoInc, pQBF_qint, pQBF_gWrote, pQBF_gReady, pQBF_gRead, pQBF_gStart] at hv
        try omega
    · intro hw
      have hqint : RBCoverLoc (pQBF φ) (pQBF_qint φ, k) := (pQBF_lemma27 φ k).2.2.2.1
      exact uninit_rb_step_read_cover (pQBF_uninit φ) (pQBF_mem_fixed_intRead φ)
        rfl (Nat.zero_le k) hqint hw
  have hL25 := (bmsw22_lemma_25 φ).2.1
  rw [← hL25]
  constructor
  · rintro ⟨k, hk⟩
    have hw := (herrIff k).1 hk
    cases k with
    | zero => exact False.elim ((pQBF_no_round0_incTarget φ).2.2.2.2 _ _ hw)
    | succ r =>
      refine ⟨r, ?_⟩
      exact ((pQBF_lemma27 φ (r + 1)).2.2.2.2 (Nat.succ_pos r) ⟨2 * φ.m, Nat.lt_succ_self _⟩ .yes).1 hw
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, (herrIff (r + 1)).2 ?_⟩
    exact ((pQBF_lemma27 φ (r + 1)).2.2.2.2 (Nat.succ_pos r) ⟨2 * φ.m, Nat.lt_succ_self _⟩ .yes).2 hr

end PQBFCompleteness

/-! ## Section 2: Literal `Figure 7b` Refutation & `Theorem 20` -/

section Fig7bAndTheorem20

/-- Literal `BMSW22 Figure 7b` gadget transitions that invert `x_i` / `¬x_i` write labels on
universally quantified (odd) variables `i`. -/
def bmsw22LiteralFig7bGadget (φ : QBF3) (i : Fin (2 * φ.m)) (val : Bool) :
    List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) :=
  let wVal := if i.val % 2 = 1 then !val else val
  let ji : Fin (2 * φ.m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let ji1 : Fin (2 * φ.m + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let msgStep : ValMsg → List (RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0) := fun msg =>
    let res := qbfNextBit i.val val msg
    [ ⟨pQBF_gReady φ i val, .read ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ji msg),
        pQBF_gRead φ i val msg⟩,
      ⟨pQBF_gRead φ i val msg, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_msgSym φ ji1 res.2),
        pQBF_gStart φ i res.1⟩ ]
  [ ⟨pQBF_gStart φ i val, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i wVal), pQBF_gWrote φ i val⟩,
    ⟨pQBF_gWrote φ i val, .inc, pQBF_gReady φ i val⟩ ] ++
    msgStep .wait ++ msgStep .yes ++ msgStep .no

/-- Unrepaired `BMSW22 Figure 7b` protocol using the literal inverted gadget labels. -/
def bmsw22LiteralFig7bProto (φ : QBF3) : RBProtocol where
  numStates := pQBFNumStates φ
  dim := 1
  numData := pQBFNumData φ
  v := 0
  d0 := pQBF_d0 φ
  initState := pQBFInitState φ
  trans := (List.finRange φ.clauses.length).flatMap (pQBFClauseTrans φ) ++
    pQBFFixedTrans φ ++ (finBoolList (2 * φ.m)).flatMap (fun iv => bmsw22LiteralFig7bGadget φ iv.1 iv.2)

/-- Concrete `1`-quantifier-pair (`m = 1`, empty matrix) refutation witness showing that the
literal `BMSW22 Figure 7b` protocol makes `x_1` writable and `¬x_1` non-writable at round `0`,
directly violating `BMSW22 Lemma 27` at `k = 0` (`ν_0(x_1) = false`). -/
theorem bmsw22_fig7b_bug_witness :
    let φ : QBF3 := ⟨1, []⟩
    let P := bmsw22LiteralFig7bProto φ
    let i1 : Fin (2 * φ.m) := ⟨1, by decide⟩
    let r0 : Fin P.dim := ⟨0, Nat.zero_lt_one⟩
    RBCanWrite P 0 r0 (pQBF_litSym φ i1 true) ∧ ¬ RBCanWrite P 0 r0 (pQBF_litSym φ i1 false) := by
  let φ : QBF3 := ⟨1, []⟩
  let P := bmsw22LiteralFig7bProto φ
  let i1 : Fin (2 * φ.m) := ⟨1, by decide⟩
  let r0 : Fin P.dim := ⟨0, Nat.zero_lt_one⟩
  have hinit0 : RBAbstractInit P ⟨fun loc => if loc.2 = 0 then pQBFInitState φ loc.1 else false,
      fun _ => pQBF_d0 φ⟩ := by
    refine ⟨⟨(pQBF_qpsi φ, 0), by simp [pQBFInitState]⟩, fun q k hq => ?_, fun _ _ => rfl⟩
    simp only at hq; cases hk : k with
    | zero => exact ⟨rfl, by dsimp only [P, bmsw22LiteralFig7bProto]; simpa [hk] using hq⟩
    | succ _ => simp [hk] at hq
  have htr : ⟨pQBF_gStart φ i1 false, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i1 true),
      pQBF_gWrote φ i1 false⟩ ∈ P.trans :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨(i1, false), mem_finBoolList (i1, false),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))⟩)
  refine ⟨⟨_, [], _, ⟨pQBF_gStart φ i1 false, .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i1 true),
      pQBF_gWrote φ i1 false⟩, hinit0, ⟨trivial, rfl⟩, htr, rfl,
      by simp [sysRunFrom, pQBFInitState]; exact Or.inr ⟨i1, rfl⟩⟩, ?_⟩
  intro ⟨σ₀, ρ, σ, δ0, hi, hr, hδ0, ha0, hst0⟩
  have hno0 : ∀ (δ : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0), δ ∈ P.trans →
      ∀ (σ₀' : RBAbstractCfg P.numStates P.dim P.numData) ρ' σ',
      RBAbstractInit P σ₀' → RBAbstractExec P σ₀' ρ' σ' →
      δ.act = .write ⟨0, Nat.zero_lt_one⟩ (pQBF_litSym φ i1 false) →
      σ'.st (δ.src, 0) = true → False := by
    intro δ hδ σ₀' ρ' σ' hi' ⟨hv', hr'⟩ hact hst'
    have hinv0 : ∀ (ρx : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)),
        sysExecValid (rbAllowed P) σ₀' ρx →
        ∀ q : Fin P.numStates, (sysRunFrom σ₀' ρx).st (q, 0) = true →
        q = pQBF_qpsi φ ∨ q = pQBF_qint φ ∨ (∃ i, q = pQBF_gStart φ i false) ∨
        (∃ i val, q = pQBF_gWrote φ i val) ∨ (∃ j, q = pQBF_qClause φ j) ∨
        (∃ j, q = pQBF_qNo1 φ j) ∨ (∃ j, q = pQBF_qNo2 φ j) ∨ q = pQBF_qno φ ∨ q = pQBF_qerr φ := by
      intro ρx hvx
      refine list_reverse_ind (P := fun l => sysExecValid (rbAllowed P) σ₀' l →
        ∀ q : Fin P.numStates, (sysRunFrom σ₀' l).st (q, 0) = true →
        q = pQBF_qpsi φ ∨ q = pQBF_qint φ ∨ (∃ i, q = pQBF_gStart φ i false) ∨
        (∃ i val, q = pQBF_gWrote φ i val) ∨ (∃ j, q = pQBF_qClause φ j) ∨
        (∃ j, q = pQBF_qNo1 φ j) ∨ (∃ j, q = pQBF_qNo2 φ j) ∨ q = pQBF_qno φ ∨ q = pQBF_qerr φ)
        ?_ ?_ ρx hvx
      · intro _ q hq
        rcases pQBF_initState_val φ (hi'.2.1 q 0 hq).2 with rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
      · intro init e ih hve q hqe
        obtain ⟨hvi, hstep⟩ := sysExecValid_append.1 hve
        rw [sysRunFrom_append] at hqe
        rcases e with ⟨mv, b⟩
        by_cases hdst : mv.dst = (q, 0)
        · rcases hstep.1 with ⟨⟨δe, hδe, ke, hmv, _⟩, hsrc, _⟩
          have hStep : ∀ (δt : RBTransition (pQBFNumStates φ) 1 (pQBFNumData φ) 0), δt ∈ P.trans →
              (rbMoveOf δt ke).dst = (q, 0) → (sysRunFrom σ₀' init).st (δt.src, ke) = true →
              q = pQBF_qpsi φ ∨ q = pQBF_qint φ ∨ (∃ i, q = pQBF_gStart φ i false) ∨
              (∃ i val, q = pQBF_gWrote φ i val) ∨ (∃ j, q = pQBF_qClause φ j) ∨
              (∃ j, q = pQBF_qNo1 φ j) ∨ (∃ j, q = pQBF_qNo2 φ j) ∨ q = pQBF_qno φ ∨ q = pQBF_qerr φ := by
            intro δt hδt hd0 hst0'
            dsimp only [P, bmsw22LiteralFig7bProto] at hδt
            rcases List.mem_append.1 hδt with h1 | hgad
            · rcases List.mem_append.1 h1 with hcl | hfix
              · obtain ⟨j, _⟩ := List.mem_flatMap.1 hcl; exact Fin.elim0 j
              · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
                rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
                · have hsn := congrArg Prod.snd hd0
                  simp [rbMoveOf] at hsn
                · rw [rbMoveOf] at hd0; exact Or.inl (congrArg Prod.fst hd0).symm
                · have hsn := congrArg Prod.snd hd0
                  simp [rbMoveOf] at hsn
                · rw [rbMoveOf] at hd0; exact Or.inl (congrArg Prod.fst hd0).symm
                · have hsn := congrArg Prod.snd hd0
                  simp [rbMoveOf] at hsn
                · rw [rbMoveOf] at hd0
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (congrArg Prod.fst hd0).symm)))))))
            · obtain ⟨⟨i, val⟩, _, hiv⟩ := List.mem_flatMap.1 hgad
              simp only [bmsw22LiteralFig7bGadget, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hiv
              rcases hiv with (((h | h) | h) | h)
              · rcases h with rfl | rfl
                · rw [rbMoveOf] at hd0
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, val, (congrArg Prod.fst hd0).symm⟩)))
                · have hsn := congrArg Prod.snd hd0
                  simp [rbMoveOf] at hsn
              all_goals
                rcases h with rfl | rfl
                · rw [rbMoveOf] at hd0
                  have hk0 : ke = 0 := congrArg Prod.snd hd0
                  subst hk0
                  have hih := ih hvi (pQBF_gReady φ i val) hst0'
                  rcases hih with hq | hq | ⟨i', hq⟩ | ⟨i', val', hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | hq | hq
                  all_goals
                    first
                    | exact Fin.elim0 j
                    | (have hv := congrArg Fin.val hq
                       try (have := boolBit_le_one val')
                       try (have := j.isLt)
                       cases val <;> simp [pQBF_gReady, boolBit, pQBF_qpsi, pQBF_qClause, pQBF_qint,
                         pQBF_gStart, pQBF_gWrote, pQBF_qno, pQBF_qerr] at hv <;> try omega)
                · rw [rbMoveOf] at hd0
                  have hk0 : ke = 0 := congrArg Prod.snd hd0
                  subst hk0
                  have hih := ih hvi (pQBF_gRead φ i val _) hst0'
                  rcases hih with hq | hq | ⟨i', hq⟩ | ⟨i', val', hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | hq | hq
                  all_goals
                    first
                    | exact Fin.elim0 j
                    | (have hv := congrArg Fin.val hq
                       try (have := boolBit_le_one val')
                       try (have := j.isLt)
                       cases val <;> simp [pQBF_gRead, boolBit, ValMsg.toNat, pQBF_qpsi, pQBF_qClause,
                         pQBF_qint, pQBF_gStart, pQBF_gWrote, pQBF_qno, pQBF_qerr] at hv <;> try omega)
          exact hStep δe hδe ((congrArg RegMove.dst hmv).trans hdst)
            (by cases ha : δe.act <;> rw [← hmv] at hsrc <;> simpa [rbMoveOf, ha] using hsrc)
        · simp only [sysRunFrom, sysApplyStep, Ne.symm hdst, ↓reduceIte] at hqe
          cases hb : (b && decide ((q, 0) = mv.src)) <;> simp [hb] at hqe
          exact ih hvi q hqe
    have hqsrc := hinv0 ρ' hv' δ.src (hr' ▸ hst')
    dsimp only [P, bmsw22LiteralFig7bProto] at hδ
    rcases List.mem_append.1 hδ with h1 | hgad
    · rcases List.mem_append.1 h1 with hcl | hfix
      · obtain ⟨j, _⟩ := List.mem_flatMap.1 hcl; exact Fin.elim0 j
      · simp only [pQBFFixedTrans, List.mem_cons, List.not_mem_nil, or_false] at hfix
        rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hact
        · injection hact with _ hsym; exact absurd hsym (pQBF_litSym_ne_msgSym φ i1 false _ _).symm
        · cases hact
        · injection hact with _ hsym; exact absurd hsym (pQBF_litSym_ne_msgSym φ i1 false _ _).symm
        · cases hact
        · cases hact
    · obtain ⟨⟨i, val⟩, _, hiv⟩ := List.mem_flatMap.1 hgad
      simp only [bmsw22LiteralFig7bGadget, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with (((h | h) | h) | h)
      · rcases h with rfl | rfl
        · injection hact with _ hsym
          obtain ⟨hiEq, hvEq⟩ := pQBF_litSym_inj φ hsym
          have hv1 : i = i1 := hiEq
          subst hv1
          have hvalT : val = true := by cases val <;> simp [i1] at hvEq ⊢
          subst hvalT
          rcases hqsrc with hq | hq | ⟨i', hq⟩ | ⟨i', val', hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | ⟨j, hq⟩ | hq | hq
          all_goals
            first
            | exact Fin.elim0 j
            | (have hv := congrArg Fin.val hq
               simp [pQBF_gStart, boolBit, pQBF_qpsi, pQBF_qClause, pQBF_qint, pQBF_gWrote, pQBF_qno, pQBF_qerr] at hv
               try omega)
        · cases hact
      all_goals
        rcases h with rfl | rfl
        · cases hact
        · injection hact with _ hsym
          exact pQBF_litSym_ne_msgSym φ i1 false _ _ hsym.symm
  exact hno0 δ0 hδ0 σ₀ ρ σ hi hr ha0 hst0

/-- **Round-Based Presence Reachability is PSPACE-Complete (`Waldburger23 Theorem 20`).**
Combines the polynomial-space upper bound for general `RBPRP` (concrete/abstract equivalence,
normal-form `Algorithm 1` trace correctness, repaired polynomial bit-space bound `≤ 140 S^4 + 3 F^2`,
and bitvector pigeonhole loop-shortcutting) with PSPACE-hardness via the linear-size
uninitialized `v = 0, dim = 1` reduction `pQBF φ` from `3-QBF` (`Proposition 19`). -/
theorem waldburger23_theorem20_pspace_complete :
    (∀ (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData),
      (RBPRPConcrete P ψ ↔ RBPRP P ψ) ∧
      ((∀ φ, RBAPC.closed φ ∈ formulaAPCs ψ → φ.isClosed = true) →
        (RBPRP P ψ ↔ ∃ tr : Alg1Trace P ψ, ∀ k (hk : k ≤ tr.K),
          (tr.T k hk).steps.length ≤ (effVis P + 2) * (P.numStates * (2 * P.v + 5) + P.dim))) ∧
      alg1StateBits P ψ ≤
        140 * ((P.size + 2) * (P.size + 2) * (P.size + 2) * (P.size + 2)) +
          3 * ((rbFormulaSize ψ + rbFormulaMaxConst ψ + rbFormulaAtomCount ψ + 1) *
               (rbFormulaSize ψ + rbFormulaMaxConst ψ + rbFormulaAtomCount ψ + 1))) ∧
    (∀ (State : Type) (Step : State → State → Prop) (Accept : State → Prop)
        (B k₀ : Nat) (enc : State → List Bool),
      (∀ s, (enc s).length = B) → (∀ s₁ s₂, enc s₁ = enc s₂ → s₁ = s₂) →
      ∀ s₀, (∃ (K : Nat) (run : (k : Nat) → k ≤ K → State), run 0 (Nat.zero_le K) = s₀ ∧
        (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
        Accept (run K (Nat.le_refl K))) →
      ∃ (K : Nat) (run : (k : Nat) → k ≤ K → State), K ≤ k₀ + 2 ^ B ∧ run 0 (Nat.zero_le K) = s₀ ∧
        (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
        Accept (run K (Nat.le_refl K))) ∧
    (∀ φ : QBF3,
      (pQBF φ).Uninitialized ∧ (pQBF φ).WellFormed ∧
      (pQBF φ).v = 0 ∧ (pQBF φ).dim = 1 ∧
      (pQBF φ).size ≤ 9 * φ.clauses.length + 70 * φ.m + 17 ∧
      (RBPRPConcrete (pQBF φ) (.apc (.existsK (.atom (.populated (pQBF_qerr φ) (.varPlus 0))))) ↔
        evalQBF3 φ = true)) := by
  refine ⟨fun P ψ => ⟨rbPRP_concrete_iff_abstract P ψ, fun hwf => rb_proposition_22 hwf,
      rb_proposition_23_poly_space P ψ⟩,
    fun State Step Accept B k₀ enc hlen hinj s₀ hreach =>
      finiteState_pigeonhole_stopping Step Accept B k₀ enc hlen hinj s₀ hreach,
    fun φ => ⟨pQBF_uninit φ, pQBF_wf φ, (pQBF_params φ).1, (pQBF_params φ).2, pQBF_size_le φ,
      (rbPRP_concrete_iff_abstract (pQBF φ) _).trans ((rbCover_iff_rbPRP (pQBF φ) (pQBF_qerr φ)).symm.trans
        (pQBF_cover_iff φ))⟩⟩

end Fig7bAndTheorem20

end PNP.Waldburger23RoundBasedPSPACETheorem
