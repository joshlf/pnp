/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import PNP.ReversiblePebbleTransducerCore
import PNP.ReversiblePebbleEqualitySimTheorem

/-!
# Composition and Normalization for Reversible Pebble Transducers

This module formalizes reversible pebble-transducer normalization and polynomial-size composition
(`Theorem 4.1`, `Lemma 4.7`, `Theorem 4.6`), following:

- Luc Dartois, Paul Gastin, Loïc Germerie Guizouarn, and Shankaranarayanan Krishna,
  *"Reversible Pebble Transducers"*, `arXiv:2506.11334` (CONCUR 2025), Section 4.

## Main Components & Formalization Repairs

1. **Transducer Normalization (`normalizeSingleOut`, `prependHashOutput`, `normalizeFullRead`):**
   Splits multi-letter outputs into single-symbol transitions while preserving reversibility, prepends
   the circular endmarker `#` via a fresh initial state (`|Q| + 1`), and adds a full-tape initial
   scan state (`|Q'| + 1`) so composition preserves exact domains.
2. **`0`-Pebble Composition (`Theorem 4.1`, `compZeroPT`, `composeZeroPT`):**
   Composes a reversible `n-PT=` with a deterministic (or reversible) `0-PT` in `2 |Q| |Q'|`
   states (`Claims 4.2–4.4`, handling endmarker `# : Option Γ`).
3. **Static Pebble-Op Normalization (`Lemma 4.7`, `splitDropLiftMove`):**
   Splits pebble drop/lift moves into stationary targets in `3 |Q|` states while preserving input
   symbol `t.sym` on the second transition `t''` to maintain determinism and reverse-determinism.
4. **General Composition (`Theorem 4.6`, `compGenPT`):**
   Composes a reversible `n-PT=` with an `m-PT=` using `(n + 1)(m + 1) - 1` pebbles and
   polynomial states (`Claims 4.8–4.11`), repairing `lift-b` reverse-determinism by guarding
   `(q, q', x_k, y_k)` and exact stack length `|peb| = y_k - 1`, with full reversibility,
   `compGenPT_rel`, `composeGenPT_thm`, and the reachable-configuration negative control for
   unrepaired `lift-b` completed in `PNP.ReversiblePebbleTransducerAtlas`.
-/

set_option autoImplicit false

namespace PNP.ReversiblePebbleCompositionTheorem

open PNP.ReversiblePebbleTransducerCore
open PNP.ReversiblePebbleEqualitySimTheorem

/-! ## Section 1: Single-Output, Endmarker-Output, and Full-Read Normalization -/

private theorem enabledAt_congr {Q₁ Q₂ α Γ₁ Γ₂ : Type} {k : ℕ} (peb : List ℕ) (h : ℕ)
    {t₁ : PebTrans Q₁ α Γ₁ k} {t₂ : PebTrans Q₂ α Γ₂ k} (ht : t₁.test = t₂.test) (hop : t₁.op = t₂.op) :
    PebTransducer.enabledAt peb h t₁ = PebTransducer.enabledAt peb h t₂ := by simp [PebTransducer.enabledAt, ht, hop]

private theorem enabledAt_mk_rev {Q Q' α Γ Δ : Type} {k : ℕ} (peb : List ℕ) (h : ℕ) (src dst : Q')
    (sym : Option α) (out : List Δ) (t : PebTrans Q α Γ k) :
    PebTransducer.enabledAt peb h (PebTrans.mk src sym (t.op.transformTest t.test) t.op.rev out dst) =
      PebTransducer.revEnabledAt peb h t := by rw [← PebTransducer.enabledAt_revTrans_iff]; rfl

private theorem revEnabledAt_mk_rev {Q Q' α Γ Δ : Type} {k : ℕ} (peb' : List ℕ) (h_prev : ℕ) (src dst : Q')
    (sym : Option α) (out : List Δ) (t : PebTrans Q α Γ k) :
    PebTransducer.revEnabledAt peb' h_prev (PebTrans.mk src sym (t.op.transformTest t.test) t.op.rev out dst) =
      PebTransducer.enabledAt peb' h_prev t := by rw [← PebTransducer.revEnabledAt_revTrans_iff]; rfl

/-- State space for `normalizeSingleOut`: original states plus intermediate single-character
emission states indexed by transition and output offset. -/
inductive NormOutState (Q α Γ : Type) (k : ℕ) where
  -- Original control state `q ∈ Q`.
  | orig (q : Q)
  -- Intermediate stationary state emitting `t.out[step + 1]`.
  | emit (t : PebTrans Q α Γ k) (step : ℕ)
  deriving DecidableEq, Repr

/-- Expands a single transition `t` into single-output transitions over `NormOutState`. -/
def splitOutTrans {Q α Γ : Type} {k : ℕ} (t : PebTrans Q α Γ k) :
    List (PebTrans (NormOutState Q α Γ k) α Γ k) :=
  if _ : t.out.length ≤ 1 then
    [{ src := .orig t.src, sym := t.sym, test := t.test, op := t.op, out := t.out, dst := .orig t.dst }]
  else
    (List.range t.out.length).map fun i =>
      if hi : i < t.out.length then
        { src := if i = 0 then .orig t.src else .emit t (i - 1), sym := t.sym,
          test := if i + 1 = t.out.length then t.test else .and t.test t.op.guard,
          op := if i + 1 = t.out.length then t.op else .nop, out := [t.out[i]'hi],
          dst := if i + 1 = t.out.length then .orig t.dst else .emit t i }
      else { src := .orig t.src, sym := t.sym, test := .ff, op := .nop, out := [], dst := .orig t.dst }

/-- Splits every multi-letter output transition of `T` into single-output transitions
(`t.out.length ≤ 1`) while preserving determinism, reverse-determinism, and `rel` (`Section 4.2`). -/
def normalizeSingleOut {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ] {k : ℕ}
    (T : PebTransducer Q α Γ k) : PebTransducer (NormOutState Q α Γ k) α Γ k where
  dir | .orig q => T.dir q | .emit _ _ => .stay
  start := .orig T.start; accept := .orig T.accept
  trans := T.trans.dedup.flatMap splitOutTrans

private theorem mem_splitOutTrans_iff {Q α Γ : Type} {k : ℕ} (t : PebTrans Q α Γ k)
    (t' : PebTrans (NormOutState Q α Γ k) α Γ k) :
    t' ∈ splitOutTrans t ↔
      (t.out.length ≤ 1 ∧ t' = ⟨.orig t.src, t.sym, t.test, t.op, t.out, .orig t.dst⟩) ∨
      (1 < t.out.length ∧ ∃ i, ∃ hi : i < t.out.length,
        t' = ⟨if i = 0 then .orig t.src else .emit t (i - 1), t.sym,
          if i + 1 = t.out.length then t.test else .and t.test t.op.guard,
          if i + 1 = t.out.length then t.op else .nop, [t.out[i]'hi],
          if i + 1 = t.out.length then .orig t.dst else .emit t i⟩) := by
  unfold splitOutTrans; split_ifs with h
  · exact ⟨fun hm => Or.inl ⟨h, List.mem_singleton.mp hm⟩, fun | Or.inl ⟨_, hm⟩ => by simp [hm] | Or.inr _ => by omega⟩
  · simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨i, hi, h'⟩ => Or.inr ⟨by omega, i, hi, by simpa [hi] using h'.symm⟩,
      fun | Or.inl ⟨hle, _⟩ => by omega | Or.inr ⟨_, i, hi, hm⟩ => ⟨i, hi, by simp [hi, hm]⟩⟩

private theorem mem_normalizeSingleOut_trans_iff {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} {t' : PebTrans (NormOutState Q α Γ k) α Γ k} :
    t' ∈ (normalizeSingleOut T).trans ↔ ∃ t ∈ T.trans, t' ∈ splitOutTrans t := by
  simp [normalizeSingleOut, List.mem_flatMap, List.mem_dedup]

/-- `normalizeSingleOut` produces single-output transitions (`t'.out.length ≤ 1`). -/
theorem normalizeSingleOut_isSingleOutput {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} (T : PebTransducer Q α Γ k) : (normalizeSingleOut T).IsSingleOutput := by
  intro t' ht'; rcases mem_normalizeSingleOut_trans_iff.mp ht' with ⟨t, _, hsp⟩
  rcases (mem_splitOutTrans_iff t t').mp hsp with ⟨hle, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp_all

/-- `normalizeSingleOut` preserves canonical endpoint discipline. -/
theorem normalizeSingleOut_isCanonical {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} (hCan : T.IsCanonicalEndpoints) :
    (normalizeSingleOut T).IsCanonicalEndpoints := by
  rcases hCan with ⟨hs, ha, hne, hend⟩
  refine ⟨hs, ha, fun h => hne (NormOutState.orig.inj h), fun t' ht' => ?_⟩
  rcases mem_normalizeSingleOut_trans_iff.mp ht' with ⟨t, ht, hsp⟩
  rcases (mem_splitOutTrans_iff t t').mp hsp with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact ⟨fun h => (hend t ht).1 (NormOutState.orig.inj h), fun h => (hend t ht).2 (NormOutState.orig.inj h)⟩
  · refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | exact fun h => (hend t ht).1 (NormOutState.orig.inj h) |
      exact fun h => (hend t ht).2 (NormOutState.orig.inj h) | simp [normalizeSingleOut]

/-- `normalizeSingleOut` preserves stationary pebble-operation targets (`IsStaticPebOps`). -/
theorem normalizeSingleOut_isStaticPebOps {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} (hSt : T.IsStaticPebOps) :
    (normalizeSingleOut T).IsStaticPebOps := by
  intro t' ht' hne; rcases mem_normalizeSingleOut_trans_iff.mp ht' with ⟨t, ht, hsp⟩
  rcases (mem_splitOutTrans_iff t t').mp hsp with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hSt t ht hne
  · dsimp only at hne ⊢; split_ifs at hne ⊢ <;> first | exact hSt t ht hne | exact (hne rfl).elim

private theorem splitOut_enabled_base {Q α Γ : Type} {k : ℕ} {peb : List ℕ} {h : ℕ}
    {t : PebTrans Q α Γ k} {s₁ s₂ : NormOutState Q α Γ k} {out : List Γ}
    (he : PebTransducer.enabledAt peb h (PebTrans.mk s₁ t.sym (.and t.test t.op.guard) .nop out s₂) = true) :
    PebTransducer.enabledAt peb h t = true := by
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq, PebTest.sat_and] at he
  simp [PebTransducer.enabledAt, he.1.1, he.1.2.1, (PebOp.guard_sat_iff he.1.1 h t.op).mp he.1.2.2]

/-- `normalizeSingleOut` preserves determinism (`IsDet`). -/
theorem normalizeSingleOut_isDet {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    {k : ℕ} {T : PebTransducer Q α Γ k} (hDet : T.IsDet) : (normalizeSingleOut T).IsDet := by
  intro t₁' ht₁' t₂' ht₂' hsrc hsym ⟨peb, h, he₁, he₂⟩
  rcases mem_normalizeSingleOut_trans_iff.mp ht₁' with ⟨t₁, ht₁, hsp₁⟩
  rcases mem_normalizeSingleOut_trans_iff.mp ht₂' with ⟨t₂, ht₂, hsp₂⟩
  rcases (mem_splitOutTrans_iff t₁ t₁').mp hsp₁ with ⟨_, rfl⟩ | ⟨_, i₁, _, rfl⟩ <;>
    rcases (mem_splitOutTrans_iff t₂ t₂').mp hsp₂ with ⟨_, rfl⟩ | ⟨_, i₂, _, rfl⟩
  · rcases hDet t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hsrc) hsym ⟨peb, h, he₁, he₂⟩ with rfl; rfl
  · dsimp only at hsrc hsym; split_ifs at hsrc with h20
    · simp only [show ¬(i₂ + 1 = t₂.out.length) by omega, ↓reduceIte] at he₂
      rcases hDet t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hsrc) hsym ⟨peb, h, he₁, splitOut_enabled_base he₂⟩ with rfl
      omega
  · dsimp only at hsrc hsym; split_ifs at hsrc with h10
    · simp only [show ¬(i₁ + 1 = t₁.out.length) by omega, ↓reduceIte] at he₁
      rcases hDet t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hsrc) hsym ⟨peb, h, splitOut_enabled_base he₁, he₂⟩ with rfl
      omega
  · dsimp only at hsrc hsym; split_ifs at hsrc with h10 h20
    · simp only [show ¬(i₁ + 1 = t₁.out.length) by omega,
        show ¬(i₂ + 1 = t₂.out.length) by omega, ↓reduceIte] at he₁ he₂
      rcases hDet t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hsrc) hsym
        ⟨peb, h, splitOut_enabled_base he₁, splitOut_enabled_base he₂⟩ with rfl; subst h10 h20; rfl
    · obtain ⟨hteq, _⟩ := NormOutState.emit.inj hsrc; have hieq : i₁ = i₂ := by omega
      subst hteq hieq; rfl

/-- `normalizeSingleOut` preserves reverse-determinism (`IsRevDet`). -/
theorem normalizeSingleOut_isRevDet {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} (hRev : T.IsRevDet) : (normalizeSingleOut T).IsRevDet := by
  intro t₁' ht₁' t₂' ht₂' hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  rcases mem_normalizeSingleOut_trans_iff.mp ht₁' with ⟨t₁, ht₁, hsp₁⟩
  rcases mem_normalizeSingleOut_trans_iff.mp ht₂' with ⟨t₂, ht₂, hsp₂⟩
  rcases (mem_splitOutTrans_iff t₁ t₁').mp hsp₁ with ⟨_, rfl⟩ | ⟨_, i₁, _, rfl⟩ <;>
    rcases (mem_splitOutTrans_iff t₂ t₂').mp hsp₂ with ⟨_, rfl⟩ | ⟨_, i₂, _, rfl⟩
  · rcases hRev t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hdst) hsym ⟨peb', h_prev, hr₁, hr₂⟩ with rfl; rfl
  · dsimp only at hdst hsym; split_ifs at hdst with hil2
    · rcases hRev t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hdst) hsym
        ⟨peb', h_prev, hr₁, by simpa [PebTransducer.revEnabledAt, hil2] using hr₂⟩ with rfl; omega
  · dsimp only at hdst hsym; split_ifs at hdst with hil1
    · rcases hRev t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hdst) hsym
        ⟨peb', h_prev, by simpa [PebTransducer.revEnabledAt, hil1] using hr₁, hr₂⟩ with rfl; omega
  · dsimp only at hdst hsym; split_ifs at hdst with hil1 hil2
    · rcases hRev t₁ ht₁ t₂ ht₂ (NormOutState.orig.inj hdst) hsym
        ⟨peb', h_prev, by simpa [PebTransducer.revEnabledAt, hil1] using hr₁,
          by simpa [PebTransducer.revEnabledAt, hil2] using hr₂⟩ with rfl
      have hieq : i₁ = i₂ := by omega
      subst hieq; rfl
    · obtain ⟨hteq, hstep⟩ := NormOutState.emit.inj hdst; subst hteq hstep; rfl

/-- `normalizeSingleOut` preserves reversibility (`IsReversible`). -/
theorem normalizeSingleOut_isReversible {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} (hRev : T.IsReversible) :
    (normalizeSingleOut T).IsReversible :=
  ⟨normalizeSingleOut_isDet hRev.1, normalizeSingleOut_isRevDet hRev.2⟩

private theorem splitOutTrans_chain {Q α Γ : Type} [DecidableEq Q] [DecidableEq α]
    [DecidableEq Γ] {k : ℕ} {T : PebTransducer Q α Γ k} {u : List α}
    {c₁ c₂ : PebTransducer.Cfg Q k u.length} {t : PebTrans Q α Γ k} (hs : T.Step u c₁ t c₂) :
    (normalizeSingleOut T).Run u ⟨.orig c₁.state, c₁.peb, c₁.head⟩
      ⟨.orig c₂.state, c₂.peb, c₂.head⟩ t.out := by
  rcases hs with ⟨ht, hsrc, hsym, hen, hc2⟩
  by_cases hle : t.out.length ≤ 1
  · exact .single ⟨mem_normalizeSingleOut_trans_iff.mpr ⟨t, ht, (mem_splitOutTrans_iff t _).mpr (Or.inl ⟨hle, rfl⟩)⟩,
      congrArg NormOutState.orig hsrc, hsym, hen, by cases c₂; simp [normalizeSingleOut] at hc2 ⊢; exact hc2⟩
  · have hlt : 1 < t.out.length := by omega
    have hen_split : PebTransducer.enabledAt (c₁.peb.map Fin.val) c₁.head.val
        ({ src := NormOutState.orig t.src, sym := t.sym, test := .and t.test t.op.guard,
           op := .nop, out := [], dst := NormOutState.emit t 0 } : PebTrans (NormOutState Q α Γ k) α Γ k) = true := by
      have hpeb_le : (c₁.peb.map Fin.val).length ≤ k := by
        simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq] at hen; exact hen.1.1
      simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq, PebTest.sat_and,
        PebOp.guard_sat_iff hpeb_le, PebOp.enabled, and_true] at hen ⊢
      exact ⟨hen.1.1, hen.1.2, hen.2⟩
    have hrem : ∀ m ≤ t.out.length, 0 < m → (normalizeSingleOut T).Run u
        ⟨if t.out.length - m = 0 then .orig c₁.state else .emit t (t.out.length - m - 1), c₁.peb, c₁.head⟩
        ⟨.orig c₂.state, c₂.peb, c₂.head⟩ (t.out.drop (t.out.length - m)) := by
      intro m; induction m with
      | zero => intro _ hm; omega
      | succ m ih =>
          intro hle_m _; set idx := t.out.length - (m + 1); have hidx_lt : idx < t.out.length := by omega
          let tr_step : PebTrans (NormOutState Q α Γ k) α Γ k :=
            { src := if idx = 0 then NormOutState.orig t.src else .emit t (idx - 1), sym := t.sym,
              test := if idx + 1 = t.out.length then t.test else .and t.test t.op.guard,
              op := if idx + 1 = t.out.length then t.op else .nop, out := [t.out[idx]'hidx_lt],
              dst := if idx + 1 = t.out.length then NormOutState.orig t.dst else .emit t idx }
          have hmem : tr_step ∈ (normalizeSingleOut T).trans := mem_normalizeSingleOut_trans_iff.mpr
            ⟨t, ht, (mem_splitOutTrans_iff t _).mpr (Or.inr ⟨hlt, idx, hidx_lt, rfl⟩)⟩
          by_cases hm0 : m = 0
          · subst hm0; have hlast : idx + 1 = t.out.length := by omega
            have hnz : idx ≠ 0 := by omega
            rw [show t.out.drop idx = [t.out[idx]'hidx_lt] by
              rw [List.drop_eq_getElem_cons hidx_lt, List.drop_eq_nil_of_le (by omega)]]
            exact .single ⟨hmem, by simp [tr_step, hnz], hsym,
              by simpa [tr_step, PebTransducer.enabledAt, hlast] using hen,
              by cases c₂; simp [tr_step, hlast, normalizeSingleOut] at hc2 ⊢; exact hc2⟩
          · have hnot : idx + 1 ≠ t.out.length := by omega
            have ih' := ih (by omega) (by omega)
            rw [show t.out.length - m = idx + 1 by omega] at ih'
            simp only [show idx + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at ih'
            rw [List.drop_eq_getElem_cons hidx_lt]
            exact .step ⟨hmem, by dsimp only [tr_step]; split_ifs <;> simp [hsrc], hsym,
              by simpa [tr_step, PebTransducer.enabledAt, hnot] using hen_split,
              by simp [tr_step, hnot, normalizeSingleOut, PebOp.applyFin, moveHead]⟩ ih'
    simpa using hrem t.out.length (le_refl _) (by omega)

/-- Exact relation preservation `(normalizeSingleOut T).rel = T.rel`. -/
theorem normalizeSingleOut_rel {Q α Γ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Γ]
    {k : ℕ} (T : PebTransducer Q α Γ k) : (normalizeSingleOut T).rel = T.rel := by
  ext ⟨u, v⟩; simp only [PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]; constructor
  · intro hr
    have hgen : ∀ (c₁' c₂' : PebTransducer.Cfg (NormOutState Q α Γ k) k u.length) (w : List Γ),
        (normalizeSingleOut T).Run u c₁' c₂' w → c₂'.state = .orig T.accept →
        (∀ q, c₁'.state = .orig q → T.Run u ⟨q, c₁'.peb, c₁'.head⟩ ⟨T.accept, c₂'.peb, c₂'.head⟩ w) ∧
        (∀ t i, i + 1 < t.out.length → t ∈ T.trans → c₁'.state = .emit t i → readCirc u c₁'.head = t.sym →
          PebTransducer.enabledAt (c₁'.peb.map Fin.val) c₁'.head.val t = true →
          ∃ c_end rest, T.Step u ⟨t.src, c₁'.peb, c₁'.head⟩ t c_end ∧ w = t.out.drop (i + 1) ++ rest ∧
            T.Run u c_end ⟨T.accept, c₂'.peb, c₂'.head⟩ rest) := by
      intro c₁' c₂' w hrun; induction hrun with
      | nil _ => intro hacc; refine ⟨fun q hq => ?_, fun t i _ _ hemit _ _ => by simp [hemit] at hacc⟩
                 cases NormOutState.orig.inj (hq.symm.trans hacc); exact .nil _
      | @step c₁' c₂' c₃' t' w' hs' _ ih =>
          intro hacc; obtain ⟨ihOrig, ihEmit⟩ := ih hacc; rcases hs' with ⟨ht', hsrc', hsym', hen', hc2'⟩
          rcases mem_normalizeSingleOut_trans_iff.mp ht' with ⟨t, ht, hsp⟩
          refine ⟨fun q hq => ?_, fun t0 i0 hi0 ht0 hemit hsym0 hen0 => ?_⟩
          · rcases (mem_splitOutTrans_iff t t').mp hsp with ⟨_, rfl⟩ | ⟨_, i, hi, rfl⟩
            · cases NormOutState.orig.inj (hq.symm.trans hsrc')
              exact .step ⟨ht, rfl, hsym', hen', by rw [hc2']; rfl⟩ (ihOrig t.dst (by rw [hc2']))
            · dsimp only at hsrc' hsym' hen' hc2'
              have hi0' : i = 0 := by by_contra hnz; simp [hq, hnz] at hsrc'
              subst hi0'; cases NormOutState.orig.inj (hq.symm.trans (by simpa using hsrc'))
              have hnot : (0 : ℕ) + 1 ≠ t.out.length := by omega
              have hen_t := splitOut_enabled_base (by simp only [hnot, ↓reduceIte] at hen'; exact hen')
              have hc2_p : c₂'.peb = c₁'.peb := by rw [hc2']; simp [hnot, PebOp.applyFin]
              have hc2_h : c₂'.head = c₁'.head := by rw [hc2']; simp [hnot, normalizeSingleOut, moveHead]
              obtain ⟨c_end, rest, hstepT, rfl, htail⟩ := ihEmit t 0 (by omega) ht (by rw [hc2']; simp [hnot])
                (by rw [hc2_h]; exact hsym') (by rw [hc2_p, hc2_h]; exact hen_t)
              rw [hc2_p, hc2_h] at hstepT
              have hdrop0 : [t.out[0]'hi] ++ t.out.drop 1 = t.out := by
                rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.drop_zero]
              dsimp only; rw [← List.append_assoc, hdrop0]; exact .step hstepT htail
          · rcases (mem_splitOutTrans_iff t t').mp hsp with ⟨_, rfl⟩ | ⟨_, i, hi, rfl⟩
            · simp [hemit] at hsrc'
            · dsimp only at hsrc' hsym' hen' hc2'
              have hnz : i ≠ 0 := fun hz => by subst hz; simp [hemit] at hsrc'
              have ⟨rfl, hi0⟩ : t = t0 ∧ i - 1 = i0 := by
                simp only [hemit, hnz, ↓reduceIte] at hsrc'; injection hsrc' with h1 h2; exact ⟨h1.symm, h2.symm⟩
              have hieq : i = i0 + 1 := by omega
              by_cases hlast : i + 1 = t.out.length
              · have hstepT : T.Step u ⟨t.src, c₁'.peb, c₁'.head⟩ t ⟨t.dst, c₂'.peb, c₂'.head⟩ :=
                  ⟨ht0, rfl, hsym0, hen0, by rw [hc2']; simp [hlast, normalizeSingleOut]⟩
                have hdrop : [t.out[i]'hi] = t.out.drop (i0 + 1) := by
                  rw [← hieq, List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
                exact ⟨_, w', hstepT, by dsimp only; rw [← hdrop, List.singleton_append],
                  ihOrig t.dst (by rw [hc2']; simp [hlast])⟩
              · have hc2_p : c₂'.peb = c₁'.peb := by rw [hc2']; simp [hlast, PebOp.applyFin]
                have hc2_h : c₂'.head = c₁'.head := by rw [hc2']; simp [hlast, normalizeSingleOut, moveHead]
                obtain ⟨c_end, rest, hstepT, rfl, htail⟩ := ihEmit t i (by omega) ht0 (by rw [hc2']; simp [hlast])
                  (by rw [hc2_h]; exact hsym0) (by rw [hc2_p, hc2_h]; exact hen0)
                rw [hc2_p, hc2_h] at hstepT; refine ⟨c_end, rest, hstepT, ?_, htail⟩; dsimp only
                rw [← List.append_assoc]
                change (t.out[i]'hi :: t.out.drop (i + 1)) ++ rest = t.out.drop (i0 + 1) ++ rest
                rw [← hieq, List.drop_eq_getElem_cons hi]
    exact (hgen _ _ v hr rfl).1 T.start rfl
  · intro hr
    have hgen : ∀ (c₁ c₂ : PebTransducer.Cfg Q k u.length) (w : List Γ), T.Run u c₁ c₂ w →
        (normalizeSingleOut T).Run u ⟨.orig c₁.state, c₁.peb, c₁.head⟩ ⟨.orig c₂.state, c₂.peb, c₂.head⟩ w := by
      intro c₁ c₂ w hrun; induction hrun with
      | nil _ => exact .nil _ | step hs _ ih => exact (splitOutTrans_chain hs).append ih
    exact hgen (T.initCfg u) (T.acceptCfg u) v hr

/-- Predicate stating that every initial transition reads `#` (`none`) and outputs `[none]` (`#`),
while all non-initial transitions never output `none` (`Section 4.2`). -/
def IsHeadEndmarked {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α (Option Γ) k) : Prop :=
  (∀ t ∈ T.trans, t.src = T.start → t.sym = none ∧ t.out = [none]) ∧
    (∀ t ∈ T.trans, t.src ≠ T.start → none ∉ t.out)

/-- Prepends `#` (`none : Option Γ`) via a fresh initial state `none : Option Q`, lifting output
alphabet `Γ` to `Option Γ` (`Section 4.2`, `|Q| + 1` states). -/
def prependHashOutput {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) :
    PebTransducer (Option Q) α (Option Γ) k where
  dir | none => .stay | some q => T.dir q
  start := none; accept := some T.accept
  trans :=
    ⟨none, none, .tt, .nop, [none], some T.start⟩ ::
    T.trans.map fun t => ⟨some t.src, t.sym, t.test, t.op, t.out.map some, some t.dst⟩

/-- `prependHashOutput` satisfies `IsHeadEndmarked`. -/
theorem prependHashOutput_isHeadEndmarked {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) :
    IsHeadEndmarked (prependHashOutput T) := by
  refine ⟨fun t ht hsrc => ?_, fun t ht hns => ?_⟩ <;>
    simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht <;> rcases ht with rfl | ⟨t₀, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp [prependHashOutput] at hsrc
  · exact (hns rfl).elim
  · simp

/-- `prependHashOutput` preserves single-output transitions (`IsSingleOutput`). -/
theorem prependHashOutput_isSingleOutput {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hOut : T.IsSingleOutput) : (prependHashOutput T).IsSingleOutput := by
  intro t ht; simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨t₀, ht₀, rfl⟩ <;> [simp; simpa using hOut t₀ ht₀]

/-- `prependHashOutput` preserves canonical endpoint conventions. -/
theorem prependHashOutput_isCanonical {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) : (prependHashOutput T).IsCanonicalEndpoints := by
  rcases hCan with ⟨_, ha, _, hend⟩
  refine ⟨rfl, ha, by simp [prependHashOutput], fun t ht => ?_⟩
  simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨t₀, ht₀, rfl⟩
  · exact ⟨by simp [prependHashOutput], by simp [prependHashOutput]⟩
  · exact ⟨by simp [prependHashOutput], fun h => (hend t₀ ht₀).2 (Option.some.inj h)⟩

/-- `prependHashOutput` preserves stationary pebble-operation targets (`IsStaticPebOps`). -/
theorem prependHashOutput_isStaticPebOps {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hSt : T.IsStaticPebOps) : (prependHashOutput T).IsStaticPebOps := by
  intro t ht hne; simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨t₀, ht₀, rfl⟩ <;> [exact (hne rfl).elim; exact hSt t₀ ht₀ hne]

/-- `prependHashOutput` preserves determinism (`IsDet`). -/
theorem prependHashOutput_isDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hDet : T.IsDet) : (prependHashOutput T).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht₁ ht₂
  rcases ht₁ with rfl | ⟨a₁, ha₁, rfl⟩ <;> rcases ht₂ with rfl | ⟨a₂, ha₂, rfl⟩
  · rfl
  · simp at hsrc
  · simp at hsrc
  · have := hDet a₁ ha₁ a₂ ha₂ (Option.some.inj hsrc) hsym ⟨peb, h, he₁, he₂⟩; subst this; rfl

/-- `prependHashOutput` preserves reverse-determinism (`IsRevDet`). -/
theorem prependHashOutput_isRevDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet) : (prependHashOutput T).IsRevDet := by
  intro t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht₁ ht₂
  rcases ht₁ with rfl | ⟨a₁, ha₁, rfl⟩ <;> rcases ht₂ with rfl | ⟨a₂, ha₂, rfl⟩
  · rfl
  · exact ((hCan.2.2.2 a₂ ha₂).1 (Option.some.inj hdst.symm)).elim
  · exact ((hCan.2.2.2 a₁ ha₁).1 (Option.some.inj hdst)).elim
  · have := hRev a₁ ha₁ a₂ ha₂ (Option.some.inj hdst) hsym ⟨peb', h_prev, hr₁, hr₂⟩; subst this; rfl

/-- `prependHashOutput` preserves reversibility (`IsReversible`). -/
theorem prependHashOutput_isReversible {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) : (prependHashOutput T).IsReversible :=
  ⟨prependHashOutput_isDet hRev.1, prependHashOutput_isRevDet hCan hRev.2⟩

/-- Exact relation correspondence for `prependHashOutput`:
`(u, w) ∈ (prependHashOutput T).rel ↔ ∃ v, w = none :: v.map some ∧ (u, v) ∈ T.rel`. -/
theorem prependHashOutput_rel {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k)
    (hCan : T.IsCanonicalEndpoints) (u : List α) (w : List (Option Γ)) :
    (u, w) ∈ (prependHashOutput T).rel ↔ ∃ v, w = none :: v.map some ∧ (u, v) ∈ T.rel := by
  constructor
  · intro hr
    have hlift : ∀ (c₁' c₂' : PebTransducer.Cfg (Option Q) k u.length) w',
        (prependHashOutput T).Run u c₁' c₂' w' → ∀ c₁ : PebTransducer.Cfg Q k u.length,
        c₁' = ⟨some c₁.state, c₁.peb, c₁.head⟩ → c₂' = ⟨some T.accept, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩ →
        ∃ v, w' = v.map some ∧ T.Run u c₁ (T.acceptCfg u) v := by
      intro c₁' c₂' w' hrr; induction hrr with
      | nil _ => intro c₁ h1 h2; rw [h1] at h2; injection h2 with hs hp hh; cases c₁
                 cases Option.some.inj hs; subst hp hh; exact ⟨[], rfl, .nil _⟩
      | @step c₁' c₂' _ t' w' hs' _ ih =>
          intro c₁ h1 h2; subst h1; rcases hs' with ⟨ht', hsrc', hsym', hen', hc'⟩
          simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht'
          rcases ht' with rfl | ⟨t₀, ht₀, rfl⟩
          · simp at hsrc'
          · obtain ⟨v', rfl, htail⟩ := ih ⟨t₀.dst, t₀.op.applyFin c₁.peb c₁.head,
              moveHead (T.dir t₀.dst) c₁.head⟩ (by rw [hc']; rfl) h2
            exact ⟨t₀.out ++ v', by simp, .step ⟨ht₀, Option.some.inj hsrc', hsym', hen', rfl⟩ htail⟩
    cases hr with | @step _ _ _ _ _ hs hrest =>
      rcases hs with ⟨ht, hsrc, _, _, hc2s⟩; simp only [prependHashOutput, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨_, _, rfl⟩
      · obtain ⟨v, rfl, hrunT⟩ := hlift _ _ _ hrest (T.initCfg u)
          (by rw [hc2s]; simp [prependHashOutput, PebTransducer.initCfg, PebOp.applyFin, moveHead, hCan.1]) rfl
        exact ⟨v, rfl, hrunT⟩
      · cases hsrc
  · rintro ⟨v, rfl, hr⟩
    have hlift : ∀ (c₁ c₂ : PebTransducer.Cfg Q k u.length) w, T.Run u c₁ c₂ w →
        (prependHashOutput T).Run u ⟨some c₁.state, c₁.peb, c₁.head⟩
          ⟨some c₂.state, c₂.peb, c₂.head⟩ (w.map some) := by
      intro c₁ c₂ w hrun; induction hrun with | nil _ => exact .nil _ | @step c₁ c₂ _ t _ hs _ ih =>
        rcases hs with ⟨ht, hsrc, hsym, hen, hc2⟩; rw [List.map_append]
        have hstep' : (prependHashOutput T).Step u ⟨some c₁.state, c₁.peb, c₁.head⟩
            ⟨some t.src, t.sym, t.test, t.op, t.out.map some, some t.dst⟩ ⟨some c₂.state, c₂.peb, c₂.head⟩ :=
          ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), congrArg some hsrc, hsym, hen,
            by simp [prependHashOutput, hc2]⟩
        exact PebTransducer.Run.step hstep' ih
    have h0 : (prependHashOutput T).Step u ((prependHashOutput T).initCfg u)
        ⟨none, none, .tt, .nop, [none], some T.start⟩ ⟨some T.start, [], ⟨0, Nat.zero_lt_succ u.length⟩⟩ :=
      ⟨List.mem_cons_self, rfl, readCirc_zero u,
        by simp [PebTransducer.initCfg, PebTransducer.enabledAt, PebTest.sat, PebOp.enabled],
        by simp [prependHashOutput, PebTransducer.initCfg, PebOp.applyFin, moveHead, hCan.1]⟩
    exact PebTransducer.Run.step h0 (hlift (T.initCfg u) (T.acceptCfg u) v hr)

/-- Predicate stating that `T'` starts by scanning its entire input tape once from `start` via a
dedicated right-moving `scan` state (`Section 4.2`). -/
def IsFullRead {Q' Γ Δ : Type} {m : ℕ} (T' : PebTransducer Q' Γ Δ m) : Prop :=
  ∃ scan : Q', scan ≠ T'.start ∧ scan ≠ T'.accept ∧ T'.dir scan = .right ∧
    (∀ t' ∈ T'.trans, t'.src = T'.start →
      t'.sym = none ∧ t'.op = .nop ∧ t'.out = [] ∧ t'.dst = scan) ∧
    (∀ t' ∈ T'.trans, t'.src = scan → ∀ g : Γ, t'.sym = some g → t'.dst = scan) ∧
    (∃ t₀ ∈ T'.trans, t₀.src = T'.start)

/-- Adds an initial right-moving full-tape scan state `none : Option Q'` (`|Q'| + 1` states) so
the transducer always reads its entire input `#v` before returning to `#` (`Section 4.2`). -/
def normalizeFullRead {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) (T' : PebTransducer Q' Γ Δ m) :
    PebTransducer (Option Q') Γ Δ m where
  dir
    | none => .right
    | some q' => T'.dir q'
  start := some T'.start; accept := some T'.accept
  trans :=
    ({ src := some T'.start, sym := none, test := .tt, op := .nop, out := [], dst := none } ::
      gammaList.dedup.map fun g => ⟨none, some g, .tt, .nop, [], none⟩) ++
    (T'.trans.filterMap fun t' =>
      if t'.src = T'.start then
        match t'.sym with
        | none => some { t' with src := none, dst := some t'.dst }
        | some _ => none
      else
        some { t' with src := some t'.src, dst := some t'.dst })

private theorem mem_normalizeFullRead_trans_iff {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ]
    {m : ℕ} (gammaList : List Γ) (T' : PebTransducer Q' Γ Δ m) (t'' : PebTrans (Option Q') Γ Δ m) :
    t'' ∈ (normalizeFullRead gammaList T').trans ↔
      t'' = { src := some T'.start, sym := none, test := .tt, op := .nop, out := [], dst := none } ∨
      (∃ g ∈ gammaList, t'' = ⟨none, some g, .tt, .nop, [], none⟩) ∨
      (∃ t' ∈ T'.trans,
        (t'.src = T'.start ∧ t'.sym = none ∧ t'' = { t' with src := none, dst := some t'.dst }) ∨
        (t'.src ≠ T'.start ∧ t'' = { t' with src := some t'.src, dst := some t'.dst })) := by
  unfold normalizeFullRead
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ((rfl | ⟨g, hg, rfl⟩) | ⟨t', ht', hfm⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
    · right; right; refine ⟨t', ht', ?_⟩
      by_cases hs : t'.src = T'.start
      · cases hsy : t'.sym <;> simp [hs, hsy] at hfm; exact Or.inl ⟨hs, rfl, hfm.symm⟩
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hfm; exact Or.inr ⟨hs, hfm.symm⟩
  · rintro (rfl | ⟨g, hg, rfl⟩ | ⟨t', ht', ⟨hs, hsy, rfl⟩ | ⟨hs, rfl⟩⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨g, hg, rfl⟩)
    · exact Or.inr ⟨t', ht', by simp [hs, hsy]⟩
    · exact Or.inr ⟨t', ht', by simp [hs]⟩

/-- `normalizeFullRead` satisfies `IsFullRead`. -/
theorem normalizeFullRead_isFullRead {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) (T' : PebTransducer Q' Γ Δ m) : IsFullRead (normalizeFullRead gammaList T') := by
  refine ⟨none, by simp [normalizeFullRead], by simp [normalizeFullRead], rfl, ?_, ?_, ?_⟩
  · intro t'' ht'' hsrc
    rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
      rfl | ⟨_, _, rfl⟩ | ⟨t', _, ⟨_, _, rfl⟩ | ⟨hs, rfl⟩⟩ <;>
      first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases hsrc | exact (hs (Option.some.inj hsrc)).elim
  · intro t'' ht'' hsrc g hsym
    rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
      rfl | ⟨_, _, rfl⟩ | ⟨_, _, ⟨_, hsy, rfl⟩ | ⟨_, rfl⟩⟩ <;> first | rfl | (cases hsrc; done) | simp [hsy] at hsym
  · exact ⟨_, (mem_normalizeFullRead_trans_iff gammaList T' _).mpr (Or.inl rfl), rfl⟩

/-- `normalizeFullRead` preserves canonical endpoints. -/
theorem normalizeFullRead_isCanonical {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) {T' : PebTransducer Q' Γ Δ m} (hCan : T'.IsCanonicalEndpoints) :
    (normalizeFullRead gammaList T').IsCanonicalEndpoints := by
  rcases hCan with ⟨hs, ha, hne, hend⟩
  refine ⟨hs, ha, fun h => hne (Option.some.inj h), fun t'' ht'' => ?_⟩
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
    rfl | ⟨_, _, rfl⟩ | ⟨t', ht', ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · exact ⟨by simp [normalizeFullRead], fun h => hne (Option.some.inj h)⟩
  · exact ⟨by simp [normalizeFullRead], by simp [normalizeFullRead]⟩
  · exact ⟨fun h => (hend t' ht').1 (Option.some.inj h), by simp [normalizeFullRead]⟩
  · exact ⟨fun h => (hend t' ht').1 (Option.some.inj h), fun h => (hend t' ht').2 (Option.some.inj h)⟩

/-- `normalizeFullRead` preserves stationary pebble-operation targets (`IsStaticPebOps`). -/
theorem normalizeFullRead_isStaticPebOps {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) {T' : PebTransducer Q' Γ Δ m} (hSt : T'.IsStaticPebOps) :
    (normalizeFullRead gammaList T').IsStaticPebOps := by
  intro t'' ht'' hne
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
    rfl | ⟨_, _, rfl⟩ | ⟨t', ht', ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> first | exact (hne rfl).elim | exact hSt t' ht' hne

/-- `normalizeFullRead` preserves determinism (`IsDet`). -/
theorem normalizeFullRead_isDet {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) {T' : PebTransducer Q' Γ Δ m} (hDet : T'.IsDet) :
    (normalizeFullRead gammaList T').IsDet := by
  intro t₁'' ht₁'' t₂'' ht₂'' hsrc hsym ⟨peb, h, he₁, he₂⟩
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t₁'').mp ht₁'' with
    rfl | ⟨g₁, _, rfl⟩ | ⟨t₁, ht₁, ⟨hs₁, hsy₁, rfl⟩ | ⟨hs₁, rfl⟩⟩ <;>
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t₂'').mp ht₂'' with
    rfl | ⟨g₂, _, rfl⟩ | ⟨t₂, ht₂, ⟨hs₂, hsy₂, rfl⟩ | ⟨hs₂, rfl⟩⟩ <;> try (dsimp only at hsrc; cases hsrc; done)
  · rfl
  · simp only [Option.some.injEq] at hsrc; exact (hs₂ hsrc.symm).elim
  · simp only [Option.some.injEq] at hsym; subst hsym; rfl
  · simp [hsy₂] at hsym
  · simp [hsy₁] at hsym
  · have hteq := hDet t₁ ht₁ t₂ ht₂ (hs₁.trans hs₂.symm) (hsy₁.trans hsy₂.symm) ⟨peb, h, he₁, he₂⟩; subst hteq; rfl
  · simp only [Option.some.injEq] at hsrc; exact (hs₁ hsrc).elim
  · have hteq := hDet t₁ ht₁ t₂ ht₂ (Option.some.inj hsrc) hsym ⟨peb, h, he₁, he₂⟩; subst hteq; rfl

/-- `normalizeFullRead` preserves reverse-determinism (`IsRevDet`). -/
theorem normalizeFullRead_isRevDet {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) {T' : PebTransducer Q' Γ Δ m} (hRev : T'.IsRevDet) :
    (normalizeFullRead gammaList T').IsRevDet := by
  intro t₁'' ht₁'' t₂'' ht₂'' hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t₁'').mp ht₁'' with
    rfl | ⟨g₁, _, rfl⟩ | ⟨t₁, ht₁, ⟨hs₁, hsy₁, rfl⟩ | ⟨hs₁, rfl⟩⟩ <;>
  rcases (mem_normalizeFullRead_trans_iff gammaList T' t₂'').mp ht₂'' with
    rfl | ⟨g₂, _, rfl⟩ | ⟨t₂, ht₂, ⟨hs₂, hsy₂, rfl⟩ | ⟨hs₂, rfl⟩⟩ <;> try (dsimp only at hdst; cases hdst; done)
  · rfl
  · cases hsym
  · cases hsym
  · simp only [Option.some.injEq] at hsym; subst hsym; rfl
  all_goals (have hteq := hRev t₁ ht₁ t₂ ht₂ (Option.some.inj hdst) hsym ⟨peb', h_prev, hr₁, hr₂⟩
             subst hteq; first | rfl | exact (hs₂ hs₁).elim | exact (hs₁ hs₂).elim)

/-- `normalizeFullRead` preserves reversibility (`IsReversible`). -/
theorem normalizeFullRead_isReversible {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) {T' : PebTransducer Q' Γ Δ m} (hRev : T'.IsReversible) :
    (normalizeFullRead gammaList T').IsReversible :=
  ⟨normalizeFullRead_isDet gammaList hRev.1, normalizeFullRead_isRevDet gammaList hRev.2⟩

/-- Exact relation equivalence `(normalizeFullRead gammaList T').rel = T'.rel` when `gammaList`
covers `Γ` and `T'` has canonical endpoints. -/
theorem normalizeFullRead_rel {Q' Γ Δ : Type} [DecidableEq Q'] [DecidableEq Γ] {m : ℕ}
    (gammaList : List Γ) (hGamma : ∀ g : Γ, g ∈ gammaList) {T' : PebTransducer Q' Γ Δ m}
    (hCan : T'.IsCanonicalEndpoints) : (normalizeFullRead gammaList T').rel = T'.rel := by
  ext ⟨v, w⟩; simp only [PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]
  have hlift : ∀ {c₁ c₂ : PebTransducer.Cfg Q' m v.length} {w'}, T'.Run v c₁ c₂ w' → c₁.state ≠ T'.start →
      (normalizeFullRead gammaList T').Run v ⟨some c₁.state, c₁.peb, c₁.head⟩
        ⟨some c₂.state, c₂.peb, c₂.head⟩ w' := by
    intro c₁ c₂ w' hrun; induction hrun with
    | nil _ => intro _; exact .nil _
    | @step c₁ c₂ _ t' _ hs _ ih =>
        intro hns; rcases hs with ⟨ht', hsrc', hsym', hen', hc2'⟩
        exact .step ⟨(mem_normalizeFullRead_trans_iff gammaList T' _).mpr
            (Or.inr (Or.inr ⟨t', ht', Or.inr ⟨hsrc' ▸ hns, rfl⟩⟩)),
          congrArg some hsrc', hsym', hen', by simp [normalizeFullRead, hc2']⟩
          (ih (by rw [hc2']; exact (hCan.2.2.2 t' ht').1))
  have hproj : ∀ {c₁'' c₂'' : PebTransducer.Cfg (Option Q') m v.length} {w'},
      (normalizeFullRead gammaList T').Run v c₁'' c₂'' w' → ∀ c₁ : PebTransducer.Cfg Q' m v.length,
      c₁.state ≠ T'.start → c₁'' = ⟨some c₁.state, c₁.peb, c₁.head⟩ →
      c₂'' = ⟨some T'.accept, [], ⟨0, Nat.zero_lt_succ v.length⟩⟩ → T'.Run v c₁ (T'.acceptCfg v) w' := by
    intro c₁'' c₂'' w' hrun; induction hrun with
    | nil _ => intro c₁ _ h1 h2; rw [h1] at h2; injection h2 with hs hp hh; cases c₁
               cases Option.some.inj hs; subst hp hh; exact .nil _
    | @step c₁'' c₂'' _ t'' _ hs'' _ ih =>
        intro c₁ hns h1 h2; subst h1; rcases hs'' with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
        rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
          rfl | ⟨_, _, rfl⟩ | ⟨t', ht', ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> try (simp at hsrc''; done)
        · exact (hns (Option.some.inj hsrc'')).elim
        · exact .step ⟨ht', Option.some.inj hsrc'', hsym'', hen'', rfl⟩
            (ih _ (hCan.2.2.2 t' ht').1 (by rw [hc2'']; rfl) h2)
  have hscan_fwd : ∀ k ≤ v.length, (normalizeFullRead gammaList T').Run v
      ⟨none, [], ⟨(v.length - k + 1) % (v.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩⟩
      ⟨none, [], ⟨0, Nat.zero_lt_succ v.length⟩⟩ [] := by
    intro k; induction k with
    | zero => intro _; rw [show (⟨(v.length - 0 + 1) % (v.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ :
        Fin (v.length + 1)) = ⟨0, Nat.zero_lt_succ v.length⟩ from Fin.ext (by simp)]; exact .nil _
    | succ k ih =>
        intro hk; set i := v.length - (k + 1); have hi_lt : i < v.length := by omega
        have hmod : (v.length - (k + 1) + 1) % (v.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep : (normalizeFullRead gammaList T').Step v
            ⟨none, [], ⟨(v.length - (k + 1) + 1) % (v.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩⟩
            { src := none, sym := some (v[i]'hi_lt), test := .tt, op := .nop, out := [], dst := none }
            ⟨none, [], ⟨(v.length - k + 1) % (v.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩⟩ := by
          refine ⟨(mem_normalizeFullRead_trans_iff gammaList T' _).mpr
              (Or.inr (Or.inl ⟨v[i]'hi_lt, hGamma _, rfl⟩)), rfl,
            by convert readCirc_succ v i hi_lt using 2; exact Fin.ext hmod,
            by simp [PebTransducer.enabledAt, PebTest.sat, PebOp.enabled], ?_⟩
          congr 1; apply Fin.ext; simp only [normalizeFullRead, moveHead, hmod]; split_ifs with hlt
          · rw [Nat.mod_eq_of_lt (by omega)]; dsimp only; omega
          · rw [show v.length - k + 1 = v.length + 1 by omega, Nat.mod_self]
        simpa using PebTransducer.Run.step hstep (ih (by omega))
  have hscan_start : (normalizeFullRead gammaList T').Run v
      ((normalizeFullRead gammaList T').initCfg v) ⟨none, [], ⟨0, Nat.zero_lt_succ v.length⟩⟩ [] := by
    have h0 : (normalizeFullRead gammaList T').Step v ((normalizeFullRead gammaList T').initCfg v)
        ⟨some T'.start, none, .tt, .nop, [], none⟩
        ⟨none, [], ⟨(v.length - v.length + 1) % (v.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩⟩ := by
      refine ⟨(mem_normalizeFullRead_trans_iff gammaList T' _).mpr (Or.inl rfl), rfl, readCirc_zero v,
        by simp [PebTransducer.initCfg, PebTransducer.enabledAt, PebTest.sat, PebOp.enabled], ?_⟩
      congr 1; apply Fin.ext; simp only [normalizeFullRead, PebTransducer.initCfg, moveHead, Nat.sub_self,
        Nat.zero_add]
      split_ifs with h1 <;> [rw [Nat.mod_eq_of_lt h1]; simp [show v.length = 0 by omega]]
    simpa using PebTransducer.Run.step h0 (hscan_fwd v.length (le_refl _))
  constructor
  · intro hr
    have hfrom_scan : ∀ {c₁'' c₂'' : PebTransducer.Cfg (Option Q') m v.length} {w'},
        (normalizeFullRead gammaList T').Run v c₁'' c₂'' w' →
        c₂'' = ⟨some T'.accept, [], ⟨0, Nat.zero_lt_succ v.length⟩⟩ →
        c₁''.state = none → c₁''.peb = [] → T'.Run v (T'.initCfg v) (T'.acceptCfg v) w' := by
      intro c₁'' c₂'' w' hrun; induction hrun with
      | nil _ => intro hacc hst _; rw [hacc] at hst; cases hst
      | @step c₁'' c₂'' _ t'' _ hs'' hrest ih =>
          intro hacc hst hpeb; rcases hs'' with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
          rcases (mem_normalizeFullRead_trans_iff gammaList T' t'').mp ht'' with
            rfl | ⟨g, _, rfl⟩ | ⟨t', ht', ⟨hs', hsy', rfl⟩ | ⟨hs', rfl⟩⟩ <;> try (simp [hst] at hsrc''; done)
          · exact ih hacc (by rw [hc2'']) (by rw [hc2'']; simp [hpeb, PebOp.applyFin])
          · have hhead0 : c₁''.head = ⟨0, Nat.zero_lt_succ v.length⟩ :=
              Fin.ext ((readCirc_eq_none_iff v c₁''.head).mp (hsym''.trans hsy'))
            exact .step ⟨ht', hs'.symm, by simp [PebTransducer.initCfg, readCirc, circTape, hsy'],
                by simpa [PebTransducer.initCfg, PebTransducer.enabledAt, hpeb, hhead0] using hen'', rfl⟩
              (hproj hrest _ (hCan.2.2.2 t' ht').1
                (by rw [hc2'']; simp [normalizeFullRead, PebTransducer.initCfg, hpeb, hhead0]) hacc)
    generalize hc1 : (normalizeFullRead gammaList T').initCfg v = c₁ at hr
    generalize hc2 : (normalizeFullRead gammaList T').acceptCfg v = c₂ at hr
    cases hr with
    | nil =>
        have hs := congrArg PebTransducer.Cfg.state (hc1.trans hc2.symm)
        simp only [normalizeFullRead, PebTransducer.initCfg, PebTransducer.acceptCfg, Option.some.injEq] at hs
        exact (hCan.2.2.1 hs).elim
    | @step _ _ _ _ _ hs0 hrest0 =>
        rcases hs0 with ⟨ht0, hsrc0, _, _, hc20⟩
        rcases (mem_normalizeFullRead_trans_iff gammaList T' _).mp ht0 with
          rfl | ⟨_, _, rfl⟩ | ⟨t', _, ⟨_, _, rfl⟩ | ⟨hs', rfl⟩⟩ <;>
          try (simp [← hc1, PebTransducer.initCfg, normalizeFullRead] at hsrc0; done)
        · exact hfrom_scan hrest0 hc2.symm (by rw [hc20])
            (by rw [hc20, ← hc1]; simp [PebOp.applyFin, PebTransducer.initCfg])
        · simp only [← hc1, PebTransducer.initCfg, normalizeFullRead] at hsrc0
          exact (hs' (Option.some.inj hsrc0).symm).elim
  · intro hr
    generalize hc1 : T'.initCfg v = c₁ at hr; generalize hc2 : T'.acceptCfg v = c₂ at hr
    cases hr with
    | nil => exact (hCan.2.2.1 (congrArg PebTransducer.Cfg.state (hc1.trans hc2.symm))).elim
    | @step _ c₂s _ t' _ hs hrest =>
        subst hc1 hc2; rcases hs with ⟨ht', hsrc', hsym', hen', hc2'⟩
        have ht'_sym : t'.sym = none := by rw [← hsym']; simp [PebTransducer.initCfg, readCirc, circTape]
        have hstep1 : (normalizeFullRead gammaList T').Step v ⟨none, [], ⟨0, Nat.zero_lt_succ v.length⟩⟩
            { t' with src := none, dst := some t'.dst } ⟨some c₂s.state, c₂s.peb, c₂s.head⟩ :=
          ⟨(mem_normalizeFullRead_trans_iff gammaList T' _).mpr
              (Or.inr (Or.inr ⟨t', ht', Or.inl ⟨hsrc'.symm, ht'_sym, rfl⟩⟩)),
            rfl, by simp [readCirc, circTape, ht'_sym], hen', by simp [normalizeFullRead, PebTransducer.initCfg, hc2']⟩
        simpa [PebTransducer.acceptCfg, normalizeFullRead] using
          hscan_start.append (PebTransducer.Run.step hstep1 (hlift hrest (by rw [hc2']; exact (hCan.2.2.2 t' ht').1)))

/-! ## Section 2: Cycle Run Abstraction and `0`-Pebble Composition (`Theorem 4.1`) -/

/-- Transition wrapping `(T.accept, [], 0)` back to `(T.start, [], 0)` with empty output
(`Section 4.2`). -/
def wrapTrans {Q α Γ : Type} (n : ℕ) (T : PebTransducer Q α Γ n) : PebTrans Q α Γ n :=
  { src := T.accept, sym := none, test := PebTest.pebEmpty n, op := .nop, out := [], dst := T.start }

/-- Cyclic extension `T ∪ {t_{f,i}}` used internally inside transducer composition. -/
def wrapPT {Q α Γ : Type} (n : ℕ) (T : PebTransducer Q α Γ n) : PebTransducer Q α Γ n :=
  { T with trans := wrapTrans n T :: T.trans }

/-- `wrapPT` preserves determinism whenever `T` has canonical endpoints and is deterministic. -/
theorem wrapPT_isDet {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α Γ n}
    (hCan : T.IsCanonicalEndpoints) (hDet : T.IsDet) : (wrapPT n T).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  simp only [wrapPT, List.mem_cons] at ht₁ ht₂
  rcases ht₁ with rfl | ht₁ <;> rcases ht₂ with rfl | ht₂
  · rfl
  · exact ((hCan.2.2.2 t₂ ht₂).2 hsrc.symm).elim
  · exact ((hCan.2.2.2 t₁ ht₁).2 hsrc).elim
  · exact hDet t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩

/-- `wrapPT` preserves reverse-determinism whenever `T` has canonical endpoints and is
reverse-deterministic. -/
theorem wrapPT_isRevDet {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α Γ n}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet) : (wrapPT n T).IsRevDet := by
  intro t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  simp only [wrapPT, List.mem_cons] at ht₁ ht₂
  rcases ht₁ with rfl | ht₁ <;> rcases ht₂ with rfl | ht₂
  · rfl
  · exact ((hCan.2.2.2 t₂ ht₂).1 hdst.symm).elim
  · exact ((hCan.2.2.2 t₁ ht₁).1 hdst).elim
  · exact hRev t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩

/-- `wrapPT` preserves reversibility (`IsReversible`). -/
theorem wrapPT_isReversible {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α Γ n}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) : (wrapPT n T).IsReversible :=
  ⟨wrapPT_isDet hCan hRev.1, wrapPT_isRevDet hCan hRev.2⟩

/-- Explicit cyclic decomposition of an accepting run of `T` on `u` emitting `none :: v.map some`. -/
structure CycleRun {Q α Γ : Type} (n : ℕ) (T : PebTransducer Q α (Option Γ) n)
    (u : List α) (v : List Γ) where
  -- Number of steps in the wrapped cycle (`M + 1 ≥ 2`).
  len : ℕ
  -- Cycle has length at least `2`.
  len_ge : 2 ≤ len
  -- Sequence of configurations around the cycle (`cfg 0 = T.initCfg u`).
  cfg : Fin len → PebTransducer.Cfg Q n u.length
  -- Sequence of transitions around the cycle.
  tr : Fin len → PebTrans Q α (Option Γ) n
  -- Initial configuration is at index `0`.
  cfg_zero : cfg ⟨0, by omega⟩ = T.initCfg u
  -- Last configuration (before `wrapTrans`) is at index `len - 1`.
  cfg_last : cfg ⟨len - 1, by omega⟩ = T.acceptCfg u
  -- Non-initial states never return to `T.start`.
  cfg_ne_start : ∀ i : Fin len, 0 < i.val → (cfg i).state ≠ T.start
  -- Every cyclic edge is a valid step of `wrapPT n T`.
  step_cyc : ∀ i : Fin len,
    (wrapPT n T).Step u (cfg i) (tr i) (cfg ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)
  -- Index `len - 1` is the wrap-around transition.
  tr_last : tr ⟨len - 1, by omega⟩ = wrapTrans n T
  -- Every earlier transition belongs to `T.trans`.
  tr_mem : ∀ i : Fin len, i.val + 1 < len → tr i ∈ T.trans
  -- Position `j` in `#v` is emitted at sorted cycle index `emitIdx j`.
  emitIdx : Fin (v.length + 1) → Fin len
  -- Position `0` (`#`) is emitted at cycle index `0`.
  emitIdx_zero : emitIdx ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, by omega⟩
  -- `emitIdx` is strictly increasing.
  emitIdx_mono : StrictMono emitIdx
  -- Each `emitIdx j` emits `[readCirc v j]`.
  emitIdx_out : ∀ j : Fin (v.length + 1), (tr (emitIdx j)).out = [readCirc v j]
  -- Non-emission indices emit `[]`.
  silent_out : ∀ i : Fin len, (∀ j, emitIdx j ≠ i) → (tr i).out = []

private theorem run_to_list {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α Γ n} {u : List α}
    {c₁ c₂ : PebTransducer.Cfg Q n u.length} {w : List Γ} (hr : T.Run u c₁ c₂ w) :
    ∃ steps : List (PebTransducer.Cfg Q n u.length × PebTrans Q α Γ n),
      w = (steps.map (fun p => p.2.out)).flatten ∧ (steps = [] → c₁ = c₂) ∧
      (∀ (hne : steps ≠ []), (steps[0]'(List.length_pos_of_ne_nil hne)).1 = c₁) ∧
      (∀ i (hi : i < steps.length), T.Step u (steps[i]'hi).1 (steps[i]'hi).2
        (if hnxt : i + 1 < steps.length then (steps[i + 1]'hnxt).1 else c₂)) := by
  induction hr with
  | nil c => exact ⟨[], rfl, fun _ => rfl, fun h => (h rfl).elim, fun i hi => by simp at hi⟩
  | @step c₁ c₂ c₃ t w' hs _ ih =>
      rcases ih with ⟨steps, hw, hnil, hhead, hsteps⟩
      refine ⟨(c₁, t) :: steps, by simp [hw], (fun h => by cases h), fun _ => rfl, fun i hi => ?_⟩
      cases i with
      | zero =>
          split_ifs with h1
          · simpa [hhead (List.ne_nil_of_length_pos (by simpa using h1))] using hs
          · simpa [hnil (List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at h1; omega))] using hs
      | succ j => simpa using hsteps j (by simp at hi; omega)

private theorem build_emit_indices {α : Type} {L : ℕ} (outs : Fin L → List α) (hlen : ∀ i, (outs i).length ≤ 1) :
    ∃ (v : List α) (f : Fin v.length → Fin L), (List.finRange L).flatMap outs = v ∧ StrictMono f ∧
      (∀ j : Fin v.length, outs (f j) = [v[j.val]]) ∧ (∀ i : Fin L, (∀ j, f j ≠ i) → outs i = []) := by
  have haux : ∀ k ≤ L, ∃ (v : List α) (f : Fin v.length → Fin L),
      ((List.finRange L).take k).flatMap outs = v ∧ StrictMono f ∧ (∀ j : Fin v.length, (f j).val < k) ∧
      (∀ j : Fin v.length, outs (f j) = [v[j.val]]) ∧ (∀ i : Fin L, i.val < k → (∀ j, f j ≠ i) → outs i = []) := by
    intro k; induction k with
    | zero => intro _; exact ⟨[], Fin.elim0, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun _ _ _ => by omega⟩
    | succ k ih =>
        intro hk; obtain ⟨v, f, hv, hmono, hlt, hout, hsil⟩ := ih (by omega)
        have htake : (List.finRange L).take (k + 1) = (List.finRange L).take k ++ [⟨k, hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.flatMap_singleton, hv]
        cases hlen_k : (outs ⟨k, hk⟩).length with
        | zero =>
            have hk_nil := List.length_eq_zero_iff.mp hlen_k
            refine ⟨v, f, by simp [hk_nil], hmono, fun j => Nat.lt_succ_of_lt (hlt j), hout, fun i hi hne => ?_⟩
            by_cases hik : i.val < k; · exact hsil i hik hne
            · rw [show i = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]; exact hk_nil
        | succ len' =>
            have hle_k := hlen ⟨k, hk⟩; have hlen1 : (outs ⟨k, hk⟩).length = 1 := by omega
            obtain ⟨x, hx⟩ : ∃ x, outs ⟨k, hk⟩ = [x] := by
              cases h0' : outs ⟨k, hk⟩ with | nil => simp [h0'] at hlen1 | cons x xs =>
                have : xs = [] := List.length_eq_zero_iff.mp (Nat.succ_inj.mp (by simpa [h0'] using hlen1))
                subst this; exact ⟨x, rfl⟩
            let f' : Fin (v ++ [x]).length → Fin L := fun j =>
              if hj : j.val < v.length then f ⟨j.val, hj⟩ else ⟨k, hk⟩
            have hmono' : StrictMono f' := fun j₁ j₂ hj12 => by
              dsimp only [f']; split_ifs with h1 h2
              · exact hmono hj12
              · exact hlt ⟨j₁.val, h1⟩
              · have := j₁.isLt; simp at this; omega
              · have := j₁.isLt; have := j₂.isLt; simp at *; omega
            refine ⟨v ++ [x], f', by simp [hx], hmono',
              (fun j => by dsimp only [f']; split_ifs; exact Nat.lt_succ_of_lt (hlt _); exact Nat.lt_succ_self k),
              (fun j => by
                dsimp only [f']; split_ifs with hj
                · rw [hout ⟨j.val, hj⟩, List.getElem_append_left hj]
                · have := j.isLt; simp at this
                  rw [show (v ++ [x])[j.val] = x by simp [show j.val = v.length by omega], hx]),
              (fun i _ hne => by
                by_cases hik : i.val < k
                · exact hsil i hik fun j heq => hne ⟨j.val, by simp; omega⟩ (by simpa [f', j.isLt] using heq)
                · exfalso; apply hne ⟨v.length, by simp⟩; simp [f', (Fin.ext (by dsimp; omega) : i = ⟨k, hk⟩)])⟩
  obtain ⟨v, f, hv, hmono, _, hout, hsil⟩ := haux L (le_refl L)
  exact ⟨v, f, by simpa [List.take_of_length_le (by simp : (List.finRange L).length ≤ L)] using hv,
    hmono, hout, fun i => hsil i i.isLt⟩

/-- Constructs a `CycleRun` from any accepting run of `T` emitting `none :: v.map some`. -/
theorem cycleRun_of_accepting {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    (hCan : T.IsCanonicalEndpoints) (hOut : T.IsSingleOutput) (hHead : IsHeadEndmarked T)
    {u : List α} {v : List Γ} (hr : T.AcceptingRun u (none :: v.map some)) : Nonempty (CycleRun n T u v) := by
  obtain ⟨steps, hw, hnil, hhead, hsteps⟩ := run_to_list hr
  have hne : steps ≠ [] := fun h0 => hCan.2.2.1 (congrArg PebTransducer.Cfg.state (hnil h0))
  set M := steps.length; have hM : 0 < M := List.length_pos_of_ne_nil hne
  let cfg : Fin (M + 1) → PebTransducer.Cfg Q n u.length := fun i =>
    if hi : i.val < M then (steps[i.val]'hi).1 else T.acceptCfg u
  let tr : Fin (M + 1) → PebTrans Q α (Option Γ) n := fun i =>
    if hi : i.val < M then (steps[i.val]'hi).2 else wrapTrans n T
  have hcfg0 : cfg ⟨0, by omega⟩ = T.initCfg u := by simp [cfg, hM, hhead hne]
  have htr_mem : ∀ i : Fin (M + 1), i.val + 1 < M + 1 → tr i ∈ T.trans := fun i hi => by
    have hi' : i.val < M := by omega
    simp only [tr, hi', ↓reduceDIte]; exact (hsteps i.val hi').1
  have hstep_cyc : ∀ i : Fin (M + 1),
      (wrapPT n T).Step u (cfg i) (tr i) (cfg ⟨(i.val + 1) % (M + 1), Nat.mod_lt _ (by omega)⟩) := fun i => by
    by_cases hi : i.val < M
    · have hst := hsteps i.val hi
      simp only [cfg, tr, hi, Nat.mod_eq_of_lt (by omega : i.val + 1 < M + 1), ↓reduceDIte]
      exact ⟨List.mem_cons_of_mem _ hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩
    · have hiM : i.val = M := by omega
      rw [show cfg ⟨(i.val + 1) % (M + 1), Nat.mod_lt _ (by omega)⟩ = T.initCfg u by
        simpa [show (i.val + 1) % (M + 1) = 0 by rw [hiM]; exact Nat.mod_self _] using hcfg0]
      simp only [cfg, tr, hi, ↓reduceDIte]
      exact ⟨List.mem_cons_self, rfl, readCirc_zero u,
        by simp [wrapTrans, PebTransducer.acceptCfg, PebTransducer.enabledAt, PebTest.sat_pebEmpty_iff, PebOp.enabled],
        by simp [wrapPT, wrapTrans, PebTransducer.acceptCfg, PebTransducer.initCfg, PebOp.applyFin, moveHead, hCan.1]⟩
  have hcfg_ne_start : ∀ i : Fin (M + 1), 0 < i.val → (cfg i).state ≠ T.start := fun i hi => by
    by_cases him : i.val < M
    · have hst := hsteps (i.val - 1) (by omega); have hn : i.val - 1 + 1 < M := by omega
      have hs_eq : (steps[i.val]'him).1 =
          (if hnxt : i.val - 1 + 1 < M then (steps[i.val - 1 + 1]'hnxt).1 else T.acceptCfg u) := by
        split_ifs; congr 2; exact (Nat.sub_add_cancel hi).symm
      rw [show cfg i = (steps[i.val]'him).1 by simp [cfg, him], hs_eq, hst.2.2.2.2]; exact (hCan.2.2.2 _ hst.1).1
    · simp [cfg, show i.val = M by omega, PebTransducer.acceptCfg, hCan.2.2.1.symm]
  have h0_out : (tr ⟨0, by omega⟩).out = [none] := by
    have hst := hstep_cyc ⟨0, by omega⟩
    exact (hHead.1 _ (htr_mem ⟨0, by omega⟩ (by simpa using hM)) (by rw [← hst.2.1, hcfg0]; rfl)).2
  have hflat : (List.finRange (M + 1)).flatMap (fun i => (tr i).out) = none :: v.map some := by
    have hdrop : (List.finRange M).map (fun i => (tr ⟨i.val, by omega⟩).out) = steps.map (fun p => p.2.out) :=
      List.ext_getElem (by simp [M]) fun i _ _ => by simp [tr]
    have hsplit : List.finRange (M + 1) =
        (List.finRange M).map (fun i => ⟨i.val, by omega⟩) ++ [⟨M, Nat.lt_succ_self M⟩] :=
      List.ext_getElem (by simp) fun i h1 _ => by
        by_cases hi : i < M; · simp [List.getElem_append_left, hi]
        · have heq : i = M := by simp at h1; omega
          subst heq; simp
    rw [hsplit, List.flatMap_append, List.flatMap_singleton,
      show (tr ⟨M, Nat.lt_succ_self M⟩).out = [] by simp [tr, wrapTrans], List.append_nil, List.flatMap_map]
    change ((List.finRange M).map (fun i => (tr ⟨i.val, by omega⟩).out)).flatten = _; rw [hdrop, ← hw]
  obtain ⟨w, f, hw_eq, hmono, hout, hsil⟩ := build_emit_indices (fun i => (tr i).out) fun i => by
    by_cases hi : i.val < M; exact hOut _ (htr_mem i (by omega)); simp [tr, show i.val = M by omega, wrapTrans]
  rw [hflat] at hw_eq; have hw_len : w.length = v.length + 1 := by rw [← hw_eq]; simp
  let emitIdx : Fin (v.length + 1) → Fin (M + 1) := fun j => f ⟨j.val, by omega⟩
  have hemit_zero : emitIdx ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, by omega⟩ := by
    by_contra hne0
    have hnil0 := hsil ⟨0, by omega⟩ fun j heq => by
      rcases j with ⟨jv, hjv⟩; by_cases hj0 : jv = 0; · subst hj0; exact hne0 heq
      · have hlt := @hmono ⟨0, by omega⟩ ⟨jv, hjv⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_of_ne_zero hj0))
        change (emitIdx ⟨0, Nat.zero_lt_succ _⟩).val < (f ⟨jv, hjv⟩).val at hlt; rw [heq] at hlt; dsimp at hlt; omega
    rw [h0_out] at hnil0; cases hnil0
  have hemit_out : ∀ j : Fin (v.length + 1), (tr (emitIdx j)).out = [readCirc v j] := fun j => by
    have get_eq : ∀ {l₁ l₂ : List (Option Γ)} (h : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
        l₁[k]'hk₁ = l₂[k]'hk₂ := by intro l₁ l₂ h _ _ _; subst h; rfl
    rw [hout ⟨j.val, by omega⟩]; apply congrArg (fun x => [x])
    rw [get_eq hw_eq.symm j.val (by omega) (by simp)]; simp [readCirc, circTape]
  exact ⟨⟨M + 1, by omega, cfg, tr, hcfg0, by simp [cfg], hcfg_ne_start, hstep_cyc, by simp [tr],
    htr_mem, emitIdx, hemit_zero, fun _ _ hab => hmono hab, hemit_out,
    fun i hi => hsil i fun j => hi ⟨j.val, by omega⟩⟩⟩

/-- State space for `Theorem 4.1`: synchronization states `sync q q'` (`Q × Q'`) and simulation
states `sim q q'` (`Q̂ × Q'`). -/
inductive CompZeroState (Q Q' : Type) where
  -- Synchronized transition pair `(q, q') ∈ Q × Q'`.
  | sync (q : Q) (q' : Q')
  -- Silent forward/backward simulation state `(q̂, q')`.
  | sim (q : Q) (q' : Q')
  deriving DecidableEq, Repr

private def compZeroStateEquiv (Q Q' : Type) : CompZeroState Q Q' ≃ (Q × Q') ⊕ (Q × Q') where
  toFun | .sync q q' => .inl (q, q') | .sim q q' => .inr (q, q')
  invFun | .inl (q, q') => .sync q q' | .inr (q, q') => .sim q q'
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance (Q Q' : Type) [Fintype Q] [Fintype Q'] : Fintype (CompZeroState Q Q') :=
  Fintype.ofEquiv ((Q × Q') ⊕ (Q × Q')) (compZeroStateEquiv Q Q').symm

/-- Exact cardinality of `CompZeroState Q Q'`: `2 * |Q| * |Q'|` (`Theorem 4.1`). -/
theorem card_compZeroState (Q Q' : Type) [Fintype Q] [Fintype Q'] :
    Fintype.card (CompZeroState Q Q') = 2 * Fintype.card Q * Fintype.card Q' := by
  rw [Fintype.card_congr (compZeroStateEquiv Q Q'), Fintype.card_sum, Fintype.card_prod, two_mul, add_mul]

/-- Synchronized product composing a `#`-prefixed `n-PT=` `T` and a `0-PT` `T'`
(`Theorem 4.1`, `Claims 4.2–4.4`). -/
def compZeroPT {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    (T : PebTransducer Q α (Option Γ) n) (T' : PebTransducer Q' Γ Δ 0) :
    PebTransducer (CompZeroState Q Q') α Δ n where
  dir | .sync _ _ => .stay
      | .sim q q' => match T'.dir q' with | .stay => .stay | .right => T.dir q | .left => (T.dir q).rev
  start := .sync T.start T'.start; accept := .sync T.start T'.accept
  trans :=
    let T_cyc := wrapPT n T
    let qMove := (T'.trans.flatMap fun t' => [t'.src, t'.dst]).filter fun q' => T'.dir q' != .stay
    (T_cyc.trans.flatMap fun t => match t.out with
      | [a'] => T'.trans.filterMap fun t' =>
          if t'.sym == a' && t'.test.sat [] 0 then match T'.dir t'.dst with
            | .right => some ⟨.sync t.src t'.src, t.sym, t.test, t.op, t'.out, .sim t.dst t'.dst⟩
            | .left => some ⟨.sync t.src t'.src, t.sym, .and t.test t.op.guard, .nop, t'.out, .sim t.src t'.dst⟩
            | .stay => some ⟨.sync t.src t'.src, t.sym, .and t.test t.op.guard, .nop, t'.out, .sync t.src t'.dst⟩
          else none
      | _ => []) ++
    (T_cyc.trans.flatMap fun t => qMove.filterMap fun q' => match t.out, T'.dir q' with
      | [], .right => some ⟨.sim t.src q', t.sym, t.test, t.op, [], .sim t.dst q'⟩
      | [], .left => some ⟨.sim t.dst q', t.sym, t.op.transformTest t.test, t.op.rev, [], .sim t.src q'⟩
      | [_], .right => some ⟨.sim t.src q', t.sym, .and t.test t.op.guard, .nop, [], .sync t.src q'⟩
      | [_], .left => some ⟨.sim t.dst q', t.sym, t.op.transformTest t.test, t.op.rev, [], .sync t.src q'⟩
      | _, _ => none)

private theorem compZeroPT_mem_cases {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {t'' : PebTrans (CompZeroState Q Q') α Δ n} (ht'' : t'' ∈ (compZeroPT T T').trans) :
    (∃ t ∈ (wrapPT n T).trans, ∃ a', t.out = [a'] ∧ ∃ t' ∈ T'.trans,
      t'.sym = a' ∧ t'.test.sat [] 0 = true ∧
      ((T'.dir t'.dst = .right ∧ t'' = .mk (.sync t.src t'.src) t.sym t.test t.op t'.out (.sim t.dst t'.dst)) ∨
       (T'.dir t'.dst = .left ∧ t'' = .mk (.sync t.src t'.src) t.sym (.and t.test t.op.guard) .nop t'.out
          (.sim t.src t'.dst)) ∨
       (T'.dir t'.dst = .stay ∧ t'' = .mk (.sync t.src t'.src) t.sym (.and t.test t.op.guard) .nop t'.out
          (.sync t.src t'.dst)))) ∨
    (∃ t ∈ (wrapPT n T).trans, ∃ q', T'.dir q' ≠ .stay ∧
      ((t.out = [] ∧ T'.dir q' = .right ∧ t'' = .mk (.sim t.src q') t.sym t.test t.op [] (.sim t.dst q')) ∨
       (t.out = [] ∧ T'.dir q' = .left ∧
          t'' = .mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sim t.src q')) ∨
       ((∃ a', t.out = [a']) ∧ T'.dir q' = .right ∧
          t'' = .mk (.sim t.src q') t.sym (.and t.test t.op.guard) .nop [] (.sync t.src q')) ∨
       ((∃ a', t.out = [a']) ∧ T'.dir q' = .left ∧
          t'' = .mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sync t.src q')))) := by
  simp only [compZeroPT, List.mem_append, List.mem_flatMap] at ht''
  rcases ht'' with ⟨t, ht, hbody⟩ | ⟨t, ht, hbody⟩
  · left; cases ho : t.out with | nil => simp [ho] at hbody | cons a' rest => cases rest with
    | cons _ _ => simp [ho] at hbody
    | nil =>
        simp only [ho, List.mem_filterMap] at hbody; rcases hbody with ⟨t', ht', hcnd⟩
        split_ifs at hcnd with hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases hd : T'.dir t'.dst <;> simp only [hd, Option.some.injEq] at hcnd
        · exact ⟨t, ht, a', ho, t', ht', hc.1, hc.2, Or.inr (Or.inr ⟨hd, hcnd.symm⟩)⟩
        · exact ⟨t, ht, a', ho, t', ht', hc.1, hc.2, Or.inl ⟨hd, hcnd.symm⟩⟩
        · exact ⟨t, ht, a', ho, t', ht', hc.1, hc.2, Or.inr (Or.inl ⟨hd, hcnd.symm⟩)⟩
  · right; simp only [List.mem_filterMap, List.mem_filter, bne_iff_ne, ne_eq] at hbody
    rcases hbody with ⟨q', ⟨_, hq'⟩, hcnd⟩; cases ho : t.out with
    | nil =>
        cases hd : T'.dir q' <;> simp only [ho, hd, Option.some.injEq] at hcnd
        · exact (hq' hd).elim
        · exact ⟨t, ht, q', hq', Or.inl ⟨ho, hd, hcnd.symm⟩⟩
        · exact ⟨t, ht, q', hq', Or.inr (Or.inl ⟨ho, hd, hcnd.symm⟩)⟩
    | cons a' rest =>
        cases rest with
        | cons _ _ => simp [ho] at hcnd
        | nil =>
            cases hd : T'.dir q' <;> simp only [ho, hd, Option.some.injEq] at hcnd
            · exact (hq' hd).elim
            · exact ⟨t, ht, q', hq', Or.inr (Or.inr (Or.inl ⟨⟨a', ho⟩, hd, hcnd.symm⟩))⟩
            · exact ⟨t, ht, q', hq', Or.inr (Or.inr (Or.inr ⟨⟨a', ho⟩, hd, hcnd.symm⟩))⟩

private theorem compZeroPT_isCanonical {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan' : T'.IsCanonicalEndpoints) : (compZeroPT T T').IsCanonicalEndpoints := by
  rcases hCan' with ⟨hs', _, hne', hend'⟩
  refine ⟨rfl, rfl, fun h => hne' (CompZeroState.sync.inj h).2, fun t'' ht'' => ?_⟩
  rcases compZeroPT_mem_cases ht'' with ⟨_, _, _, _, t', ht', _, _, hbr⟩ | ⟨_, _, _, _, hbr⟩
  · rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨by simp [compZeroPT], fun h => (hend' t' ht').2 (CompZeroState.sync.inj h).2⟩
    · exact ⟨by simp [compZeroPT], fun h => (hend' t' ht').2 (CompZeroState.sync.inj h).2⟩
    · exact ⟨fun h => (hend' t' ht').1 (CompZeroState.sync.inj h).2,
        fun h => (hend' t' ht').2 (CompZeroState.sync.inj h).2⟩
  · rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, hdir, rfl⟩ | ⟨_, hdir, rfl⟩
    · exact ⟨by simp [compZeroPT], by simp [compZeroPT]⟩
    · exact ⟨by simp [compZeroPT], by simp [compZeroPT]⟩
    all_goals exact ⟨(fun h => by dsimp [compZeroPT] at h; rw [(CompZeroState.sync.inj h).2, hs'] at hdir; cases hdir),
      (by simp [compZeroPT])⟩

private theorem enabledAt_guard_nop_iff {Q Q' α Γ Δ : Type} {n : ℕ} (peb : List ℕ) (h : ℕ)
    (src dst : Q') (sym : Option α) (out : List Δ) (t : PebTrans Q α Γ n) :
    PebTransducer.enabledAt peb h (PebTrans.mk src sym (.and t.test t.op.guard) .nop out dst) = true ↔
      PebTransducer.enabledAt peb h t = true := by
  constructor <;> intro hen <;>
    have hle : peb.length ≤ n := by
      simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq] at hen; exact hen.1.1
  · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
      PebTest.sat_and, PebOp.guard_sat_iff hle] at hen ⊢; exact ⟨⟨hen.1.1, hen.1.2.1⟩, hen.1.2.2⟩
  · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
      PebTest.sat_and, PebOp.guard_sat_iff hle, PebOp.enabled, and_true] at hen ⊢; exact ⟨hen.1.1, hen.1.2, hen.2⟩

private theorem revEnabledAt_guard_nop {Q Q' α Γ Δ : Type} {n : ℕ} {peb' : List ℕ} {h_prev : ℕ}
    {src dst : Q'} {sym : Option α} {out : List Δ} {t : PebTrans Q α Γ n}
    (hr : PebTransducer.revEnabledAt peb' h_prev (PebTrans.mk src sym (.and t.test t.op.guard) .nop out dst) = true) :
    PebTransducer.enabledAt peb' h_prev t = true := by
  simp only [PebTransducer.revEnabledAt, Bool.and_eq_true, decide_eq_true_eq,
    PebOp.rev, PebOp.enabled, PebOp.apply, PebTest.sat_and] at hr
  simp [PebTransducer.enabledAt, hr.1.1, hr.2.1, (PebOp.guard_sat_iff hr.1.1 h_prev t.op).mp hr.2.2]

private theorem compZeroPT_src_sync_spec {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {t'' : PebTrans (CompZeroState Q Q') α Δ n} {peb : List ℕ} {h : ℕ}
    (ht'' : t'' ∈ (compZeroPT T T').trans) (he : PebTransducer.enabledAt peb h t'' = true)
    {q : Q} {q' : Q'} (hsrc : t''.src = .sync q q') :
    ∃ t ∈ (wrapPT n T).trans, ∃ a', t.out = [a'] ∧ ∃ t' ∈ T'.trans,
      t'.sym = a' ∧ t'.test.sat [] 0 = true ∧ t.src = q ∧ t'.src = q' ∧ t.sym = t''.sym ∧
      PebTransducer.enabledAt peb h t = true ∧
      ((T'.dir t'.dst = .right ∧ t'' = .mk (.sync q q') t.sym t.test t.op t'.out (.sim t.dst t'.dst)) ∨
       (T'.dir t'.dst = .left ∧ t'' = .mk (.sync q q') t.sym (.and t.test t.op.guard) .nop t'.out (.sim t.src t'.dst)) ∨
       (T'.dir t'.dst = .stay ∧
          t'' = .mk (.sync q q') t.sym (.and t.test t.op.guard) .nop t'.out (.sync t.src t'.dst))) := by
  rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', hsat', hbr⟩ | ⟨_, _, _, _, hbr⟩
  · rcases hbr with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;>
      (obtain ⟨hq, hq'⟩ := CompZeroState.sync.inj hsrc; subst hq hq')
    · exact ⟨t, ht, a', ho, t', ht', hsym', hsat', rfl, rfl, rfl, he, Or.inl ⟨hd, rfl⟩⟩
    · exact ⟨t, ht, a', ho, t', ht', hsym', hsat', rfl, rfl, rfl, (enabledAt_guard_nop_iff _ _ _ _ _ _ _).mp he,
        Or.inr (Or.inl ⟨hd, rfl⟩)⟩
    · exact ⟨t, ht, a', ho, t', ht', hsym', hsat', rfl, rfl, rfl, (enabledAt_guard_nop_iff _ _ _ _ _ _ _).mp he,
        Or.inr (Or.inr ⟨hd, rfl⟩)⟩
  · rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc

private theorem compZeroPT_src_sim_spec {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {t'' : PebTrans (CompZeroState Q Q') α Δ n} {peb : List ℕ} {h : ℕ}
    (ht'' : t'' ∈ (compZeroPT T T').trans) (he : PebTransducer.enabledAt peb h t'' = true)
    {q : Q} {q' : Q'} (hsrc : t''.src = .sim q q') :
    ∃ t ∈ (wrapPT n T).trans, t.sym = t''.sym ∧
      ((T'.dir q' = .right ∧ t.src = q ∧ PebTransducer.enabledAt peb h t = true ∧
          ((t.out = [] ∧ t'' = .mk (.sim q q') t.sym t.test t.op [] (.sim t.dst q')) ∨
           ((∃ a', t.out = [a']) ∧ t'' = .mk (.sim q q') t.sym (.and t.test t.op.guard) .nop [] (.sync t.src q')))) ∨
       (T'.dir q' = .left ∧ t.dst = q ∧ PebTransducer.revEnabledAt peb h t = true ∧
          ((t.out = [] ∧ t'' = .mk (.sim q q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sim t.src q')) ∨
           ((∃ a', t.out = [a']) ∧
              t'' = .mk (.sim q q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sync t.src q'))))) := by
  rcases compZeroPT_mem_cases ht'' with ⟨_, _, _, _, _, _, _, _, hbr⟩ | ⟨t, ht, _, _, hbr⟩
  · rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc
  · rcases hbr with ⟨ho, hd, rfl⟩ | ⟨ho, hd, rfl⟩ | ⟨ho, hd, rfl⟩ | ⟨ho, hd, rfl⟩ <;>
      (obtain ⟨hq, hq'⟩ := CompZeroState.sim.inj hsrc; subst hq hq')
    · exact ⟨t, ht, rfl, Or.inl ⟨hd, rfl, he, Or.inl ⟨ho, rfl⟩⟩⟩
    · rw [enabledAt_mk_rev] at he; exact ⟨t, ht, rfl, Or.inr ⟨hd, rfl, he, Or.inl ⟨ho, rfl⟩⟩⟩
    · exact ⟨t, ht, rfl, Or.inl ⟨hd, rfl, (enabledAt_guard_nop_iff _ _ _ _ _ _ _).mp he, Or.inr ⟨ho, rfl⟩⟩⟩
    · rw [enabledAt_mk_rev] at he; exact ⟨t, ht, rfl, Or.inr ⟨hd, rfl, he, Or.inr ⟨ho, rfl⟩⟩⟩

/-- Determinism preservation for `Theorem 4.1` (`Claim 4.3`). -/
theorem compZeroPT_isDet {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hDet' : T'.IsDet) : (compZeroPT T T').IsDet := by
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2
  intro t₁'' ht₁'' t₂'' ht₂'' hsrc hsym ⟨peb, h, he₁, he₂⟩; cases hs : t₁''.src with
  | sync q q' =>
      obtain ⟨t₁, ht₁, a₁', ho₁, t₁', ht₁', hs₁', hst₁', hq₁, hq₁', hs₁, he₁', hbr₁⟩ :=
        compZeroPT_src_sync_spec ht₁'' he₁ hs
      obtain ⟨t₂, ht₂, a₂', ho₂, t₂', ht₂', hs₂', hst₂', hq₂, hq₂', hs₂, he₂', hbr₂⟩ :=
        compZeroPT_src_sync_spec ht₂'' he₂ (hsrc.symm.trans hs)
      have hteq := hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm) (hs₁.trans (hsym.trans hs₂.symm)) ⟨peb, h, he₁', he₂'⟩
      subst hteq; have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
      have ht'eq := hDet' t₁' ht₁' t₂' ht₂' (hq₁'.trans hq₂'.symm) (hs₁'.trans hs₂'.symm)
        ⟨[], 0, by simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, PebOp.enabled, hst₁'],
          by simp [PebTransducer.enabledAt, PebOp.eq_nop_zero, PebOp.enabled, hst₂']⟩; subst ht'eq
      rcases hbr₁ with ⟨hd₁, rfl⟩ | ⟨hd₁, rfl⟩ | ⟨hd₁, rfl⟩ <;>
        rcases hbr₂ with ⟨hd₂, rfl⟩ | ⟨hd₂, rfl⟩ | ⟨hd₂, rfl⟩ <;> simp [hd₁] at hd₂ <;> rfl
  | sim q q' =>
      obtain ⟨t₁, ht₁, hsym₁, hbr₁⟩ := compZeroPT_src_sim_spec ht₁'' he₁ hs
      obtain ⟨t₂, ht₂, hsym₂, hbr₂⟩ := compZeroPT_src_sim_spec ht₂'' he₂ (hsrc.symm.trans hs)
      rcases hbr₁ with ⟨hd₁, hq₁, he₁', hbr₁⟩ | ⟨hd₁, hq₁, he₁', hbr₁⟩ <;>
        rcases hbr₂ with ⟨hd₂, hq₂, he₂', hbr₂⟩ | ⟨hd₂, hq₂, he₂', hbr₂⟩ <;> try (rw [hd₁] at hd₂; cases hd₂)
      all_goals
        have hteq := by first | exact hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hsym₁.trans (hsym.trans hsym₂.symm)) ⟨peb, h, he₁', he₂'⟩
                              | exact hRevC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hsym₁.trans (hsym.trans hsym₂.symm)) ⟨peb, h, he₁', he₂'⟩
        subst hteq; rcases hbr₁ with ⟨ho₁, rfl⟩ | ⟨⟨_, ho₁⟩, rfl⟩ <;>
          rcases hbr₂ with ⟨ho₂, rfl⟩ | ⟨⟨_, ho₂⟩, rfl⟩ <;> first | rfl | simp [ho₁] at ho₂

private theorem compZeroPT_dst_sync_spec {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {t'' : PebTrans (CompZeroState Q Q') α Δ n} {peb' : List ℕ} {h_prev : ℕ}
    (ht'' : t'' ∈ (compZeroPT T T').trans) (hr : PebTransducer.revEnabledAt peb' h_prev t'' = true)
    {q : Q} {q' : Q'} (hdst : t''.dst = .sync q q') :
    ∃ t ∈ (wrapPT n T).trans, ∃ a', t.out = [a'] ∧ t.src = q ∧ t.sym = t''.sym ∧
      PebTransducer.enabledAt peb' h_prev t = true ∧
      ((∃ t' ∈ T'.trans, t'.sym = a' ∧ t'.test.sat [] 0 = true ∧ t'.dst = q' ∧ T'.dir q' = .stay ∧
          t'' = .mk (.sync q t'.src) t.sym (.and t.test t.op.guard) .nop t'.out (.sync q q')) ∨
       (T'.dir q' = .right ∧ t'' = .mk (.sim q q') t.sym (.and t.test t.op.guard) .nop [] (.sync q q')) ∨
       (T'.dir q' = .left ∧ t'' = .mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sync q q'))) := by
  rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', hsat', hbr⟩ | ⟨t, ht, _, _, hbr⟩
  · rcases hbr with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> try (cases hdst; done)
    obtain ⟨hq, hq'⟩ := CompZeroState.sync.inj hdst; subst hq hq'
    exact ⟨t, ht, a', ho, rfl, rfl, revEnabledAt_guard_nop hr, Or.inl ⟨t', ht', hsym', hsat', rfl, hd, rfl⟩⟩
  · rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨⟨a', ho⟩, hd, rfl⟩ | ⟨⟨a', ho⟩, hd, rfl⟩ <;> try (cases hdst; done)
    · obtain ⟨hq, hq'⟩ := CompZeroState.sync.inj hdst; subst hq hq'
      exact ⟨t, ht, a', ho, rfl, rfl, revEnabledAt_guard_nop hr, Or.inr (Or.inl ⟨hd, rfl⟩)⟩
    · obtain ⟨hq, hq'⟩ := CompZeroState.sync.inj hdst; subst hq hq'
      rw [revEnabledAt_mk_rev] at hr; exact ⟨t, ht, a', ho, rfl, rfl, hr, Or.inr (Or.inr ⟨hd, rfl⟩)⟩

private theorem compZeroPT_dst_sim_spec {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {t'' : PebTrans (CompZeroState Q Q') α Δ n} {peb' : List ℕ} {h_prev : ℕ}
    (ht'' : t'' ∈ (compZeroPT T T').trans) (hr : PebTransducer.revEnabledAt peb' h_prev t'' = true)
    {q : Q} {q' : Q'} (hdst : t''.dst = .sim q q') :
    ∃ t ∈ (wrapPT n T).trans, t.sym = t''.sym ∧
      ((T'.dir q' = .right ∧ t.dst = q ∧ PebTransducer.revEnabledAt peb' h_prev t = true ∧
          ((∃ a', t.out = [a'] ∧ ∃ t' ∈ T'.trans, t'.sym = a' ∧ t'.test.sat [] 0 = true ∧
              t'.dst = q' ∧ t'' = .mk (.sync t.src t'.src) t.sym t.test t.op t'.out (.sim q q')) ∨
           (t.out = [] ∧ t'' = .mk (.sim t.src q') t.sym t.test t.op [] (.sim q q')))) ∨
       (T'.dir q' = .left ∧ t.src = q ∧ PebTransducer.enabledAt peb' h_prev t = true ∧
          ((∃ a', t.out = [a'] ∧ ∃ t' ∈ T'.trans, t'.sym = a' ∧ t'.test.sat [] 0 = true ∧
              t'.dst = q' ∧ t'' = .mk (.sync t.src t'.src) t.sym (.and t.test t.op.guard) .nop t'.out (.sim q q')) ∨
           (t.out = [] ∧ t'' = .mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sim q q'))))) := by
  rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', hsat', hbr⟩ | ⟨t, ht, _, _, hbr⟩
  · rcases hbr with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> try (cases hdst; done)
    · obtain ⟨hq, hq'⟩ := CompZeroState.sim.inj hdst; subst hq hq'
      exact ⟨t, ht, rfl, Or.inl ⟨hd, rfl, hr, Or.inl ⟨a', ho, t', ht', hsym', hsat', rfl, rfl⟩⟩⟩
    · obtain ⟨hq, hq'⟩ := CompZeroState.sim.inj hdst; subst hq hq'
      exact ⟨t, ht, rfl, Or.inr ⟨hd, rfl, revEnabledAt_guard_nop hr, Or.inl ⟨a', ho, t', ht', hsym', hsat', rfl, rfl⟩⟩⟩
  · rcases hbr with ⟨ho, hd, rfl⟩ | ⟨ho, hd, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> try (cases hdst; done)
    · obtain ⟨hq, hq'⟩ := CompZeroState.sim.inj hdst; subst hq hq'
      exact ⟨t, ht, rfl, Or.inl ⟨hd, rfl, hr, Or.inr ⟨ho, rfl⟩⟩⟩
    · obtain ⟨hq, hq'⟩ := CompZeroState.sim.inj hdst; subst hq hq'
      rw [revEnabledAt_mk_rev] at hr; exact ⟨t, ht, rfl, Or.inr ⟨hd, rfl, hr, Or.inr ⟨ho, rfl⟩⟩⟩

/-- Reverse-determinism preservation for `Theorem 4.1` (`Claim 4.4`). -/
theorem compZeroPT_isRevDet {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hRev' : T'.IsRevDet) :
    (compZeroPT T T').IsRevDet := by
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2
  intro t₁'' ht₁'' t₂'' ht₂'' hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  have revT' : ∀ {t₁' t₂' : PebTrans Q' Γ Δ 0} {a' : Option Γ} {q' : Q'},
      t₁' ∈ T'.trans → t₂' ∈ T'.trans → t₁'.sym = a' → t₂'.sym = a' →
      t₁'.test.sat [] 0 = true → t₂'.test.sat [] 0 = true → t₁'.dst = q' → t₂'.dst = q' → t₁' = t₂' :=
    fun h1 h2 hs1 hs2 ht1 ht2 hd1 hd2 => hRev' _ h1 _ h2 (hd1.trans hd2.symm) (hs1.trans hs2.symm) ⟨[], 0,
      by simp [PebTransducer.revEnabledAt, PebOp.eq_nop_zero, PebOp.rev, PebOp.enabled, PebOp.apply, ht1],
      by simp [PebTransducer.revEnabledAt, PebOp.eq_nop_zero, PebOp.rev, PebOp.enabled, PebOp.apply, ht2]⟩
  cases hd : t₁''.dst with
  | sync q q' =>
      obtain ⟨t₁, ht₁, a₁', ho₁, hq₁, hsym₁, he₁, hbr₁⟩ := compZeroPT_dst_sync_spec ht₁'' hr₁ hd
      obtain ⟨t₂, ht₂, a₂', ho₂, hq₂, hsym₂, he₂, hbr₂⟩ := compZeroPT_dst_sync_spec ht₂'' hr₂ (hdst.symm.trans hd)
      have hteq := hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
        (hsym₁.trans (hsym.trans hsym₂.symm)) ⟨peb', h_prev, he₁, he₂⟩
      subst hteq; have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
      rcases hbr₁ with ⟨t₁', ht₁', hsym₁', hsat₁', hq₁', hd₁, rfl⟩ | ⟨hd₁, rfl⟩ | ⟨hd₁, rfl⟩ <;>
        rcases hbr₂ with ⟨t₂', ht₂', hsym₂', hsat₂', hq₂', hd₂, rfl⟩ | ⟨hd₂, rfl⟩ | ⟨hd₂, rfl⟩ <;>
        first | rfl | (cases (hd₁.symm.trans hd₂); done) |
          (have hteq' := revT' ht₁' ht₂' hsym₁' hsym₂' hsat₁' hsat₂' hq₁' hq₂'; subst hteq'; rfl)
  | sim q q' =>
      obtain ⟨t₁, ht₁, hsym₁, hbr₁⟩ := compZeroPT_dst_sim_spec ht₁'' hr₁ hd
      obtain ⟨t₂, ht₂, hsym₂, hbr₂⟩ := compZeroPT_dst_sim_spec ht₂'' hr₂ (hdst.symm.trans hd)
      rcases hbr₁ with ⟨hd₁, hq₁, hr₁', hbr₁⟩ | ⟨hd₁, hq₁, hr₁', hbr₁⟩ <;>
        rcases hbr₂ with ⟨hd₂, hq₂, hr₂', hbr₂⟩ | ⟨hd₂, hq₂, hr₂', hbr₂⟩ <;>
        try (cases (hd₁.symm.trans hd₂); done)
      all_goals
        have hteq := by first | exact hRevC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hsym₁.trans (hsym.trans hsym₂.symm)) ⟨peb', h_prev, hr₁', hr₂'⟩
                              | exact hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hsym₁.trans (hsym.trans hsym₂.symm)) ⟨peb', h_prev, hr₁', hr₂'⟩
        subst hteq; rcases hbr₁ with ⟨a₁', ho₁, t₁', ht₁', hsym₁', hsat₁', hq₁', rfl⟩ | ⟨ho₁, rfl⟩ <;>
          rcases hbr₂ with ⟨a₂', ho₂, t₂', ht₂', hsym₂', hsat₂', hq₂', rfl⟩ | ⟨ho₂, rfl⟩ <;>
          first | rfl | (simp [ho₂] at ho₁; done) | (simp [ho₁] at ho₂; done) |
            (have ha := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst ha
             have hteq' := revT' ht₁' ht₂' hsym₁' hsym₂' hsat₁' hsat₂' hq₁' hq₂'; subst hteq'; rfl)

/-- Reversibility preservation for `Theorem 4.1`. -/
theorem compZeroPT_isReversible {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hRev' : T'.IsReversible) :
    (compZeroPT T T').IsReversible :=
  ⟨compZeroPT_isDet hCan hRev hRev'.1, compZeroPT_isRevDet hCan hRev hRev'.2⟩


private theorem mem_qMove_of_mem_trans {Q' Γ Δ : Type} {m : ℕ} {T' : PebTransducer Q' Γ Δ m}
    {t' : PebTrans Q' Γ Δ m} (ht' : t' ∈ T'.trans) (q' : Q')
    (hq : q' = t'.src ∨ q' = t'.dst) (hdir : T'.dir q' ≠ .stay) :
    q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay := by
  rw [List.mem_filter, List.mem_flatMap]
  refine ⟨⟨t', ht', by rcases hq with rfl | rfl <;> simp⟩, ?_⟩
  simp [bne_iff_ne, hdir]

private def fwdArcPos {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) :
    Fin cyc.len :=
  ⟨((cyc.emitIdx j).val + k) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩

private def fwdDist {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) : ℕ :=
  if h : j.val + 1 < v.length + 1 then
    (cyc.emitIdx ⟨j.val + 1, h⟩).val - (cyc.emitIdx j).val
  else
    cyc.len - (cyc.emitIdx j).val

private theorem one_le_fwdDist {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) : 1 ≤ fwdDist cyc j := by
  dsimp only [fwdDist]; split_ifs with h
  · have := cyc.emitIdx_mono (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self j.val); omega
  · have := (cyc.emitIdx j).isLt; omega

private theorem fwdDist_le_len {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) : fwdDist cyc j ≤ cyc.len := by
  dsimp only [fwdDist]; split_ifs with h <;> [(have := (cyc.emitIdx ⟨j.val + 1, h⟩).isLt; omega); omega]

private theorem fwdArcPos_zero {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) :
    fwdArcPos cyc j 0 = cyc.emitIdx j :=
  Fin.ext (by dsimp only [fwdArcPos]; rw [Nat.add_zero, Nat.mod_eq_of_lt (cyc.emitIdx j).isLt])

private theorem fwdArcPos_fwdDist {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) :
    fwdArcPos cyc j (fwdDist cyc j) = cyc.emitIdx (moveHead .right j) := by
  apply Fin.ext; dsimp only [fwdArcPos, fwdDist, moveHead]; split_ifs with h
  · have hle := Nat.le_of_lt (cyc.emitIdx_mono (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self j.val))
    rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt (cyc.emitIdx ⟨j.val + 1, h⟩).isLt]
  · rw [Nat.add_sub_of_le (Nat.le_of_lt (cyc.emitIdx j).isLt), Nat.mod_self, cyc.emitIdx_zero]

private theorem fwdArcPos_step {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) :
    fwdArcPos cyc j (k + 1) =
      ⟨((fwdArcPos cyc j k).val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩ := by
  apply Fin.ext; dsimp only [fwdArcPos]
  rw [Nat.add_mod (((cyc.emitIdx j).val + k) % cyc.len) 1, Nat.mod_mod_of_dvd _ (dvd_refl _),
    ← Nat.add_mod, Nat.add_assoc]

private theorem fwdArcPos_silent {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < fwdDist cyc j) : (cyc.tr (fwdArcPos cyc j k)).out = [] := by
  apply cyc.silent_out; intro j' heq; dsimp only [fwdDist] at hkd
  have hlt_len : (cyc.emitIdx j).val + k < cyc.len := by
    split_ifs at hkd with h <;> [(have := (cyc.emitIdx ⟨j.val + 1, h⟩).isLt; omega); omega]
  have heq_val : (cyc.emitIdx j').val = (cyc.emitIdx j).val + k := by
    rw [← Nat.mod_eq_of_lt hlt_len]; exact congrArg Fin.val heq
  have hj_lt : j < j' := by
    by_contra hle; have hval := cyc.emitIdx_mono.monotone (not_lt.mp hle); omega
  split_ifs at hkd with h
  · have := cyc.emitIdx_mono.monotone (show (⟨j.val + 1, h⟩ : Fin (v.length + 1)) ≤ j' from
      Fin.mk_le_mk.mpr hj_lt); omega
  · have := cyc.emitIdx_mono.monotone (show j' ≤ j from
      Fin.mk_le_mk.mpr (by omega)); omega

private theorem has_accepting_T_of_compZeroPT {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hHead : IsHeadEndmarked T)
    (hCan' : T'.IsCanonicalEndpoints) (hFull' : IsFullRead T') {u : List α} {w : List Δ}
    (hr : (compZeroPT T T').AcceptingRun u w) : ∃ v : List Γ, (u, none :: v.map some) ∈ T.rel := by
  rcases hFull' with ⟨scan, _, hscan_a, hscan_dir, hstart_rules, hscan_rules, _⟩
  have hinv : ∀ {c'' cEnd : PebTransducer.Cfg (CompZeroState Q Q') n u.length} {wrem},
      (compZeroPT T T').Run u c'' cEnd wrem → cEnd = (compZeroPT T T').acceptCfg u →
      ((c'' = (compZeroPT T T').initCfg u) ∨ (∃ c : PebTransducer.Cfg Q n u.length, ∃ acc : List Γ,
        c.state ≠ T.start ∧ T.Run u (T.initCfg u) c (none :: acc.map some) ∧
        (c'' = ⟨.sim c.state scan, c.peb, c.head⟩ ∨ c'' = ⟨.sync c.state scan, c.peb, c.head⟩))) →
      ∃ v : List Γ, (u, none :: v.map some) ∈ T.rel := by
    intro c'' cEnd wrem hrun; induction hrun with
    | nil _ =>
        rintro rfl (h0 | ⟨c, _, _, _, hsim | hsync⟩)
        · have hs := congrArg PebTransducer.Cfg.state h0
          simp only [compZeroPT, PebTransducer.initCfg, PebTransducer.acceptCfg, CompZeroState.sync.injEq] at hs
          exact (hCan'.2.2.1 hs.2.symm).elim
        · simp [compZeroPT, PebTransducer.acceptCfg] at hsim
        · have hs := congrArg PebTransducer.Cfg.state hsync
          simp only [compZeroPT, PebTransducer.acceptCfg, CompZeroState.sync.injEq] at hs
          exact (hscan_a hs.2.symm).elim
    | @step c₁'' c₂'' c₃'' t'' w' hs _ ih =>
        rintro rfl (rfl | ⟨c, acc, hc_ns, hrun_c, hsim | hsync⟩) <;> rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
        · rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', _, hbr⟩ | ⟨_, _, _, _, hbr⟩
          · have ⟨ht_src, ht'_src⟩ : t.src = T.start ∧ t'.src = T'.start := by
              rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact CompZeroState.sync.inj hsrc''.symm
            rcases hstart_rules t' ht' ht'_src with ⟨ht'_sym, _, _, ht'_dst⟩
            have ha' : a' = none := hsym'.symm.trans ht'_sym; subst ha'
            have ht_mem : t ∈ T.trans := (List.mem_cons.mp ht).elim (fun h0 => by subst h0; simp [wrapTrans] at ho) id
            rcases hbr with ⟨hd', rfl⟩ | ⟨hd', rfl⟩ | ⟨hd', rfl⟩ <;> try (rw [ht'_dst, hscan_dir] at hd'; cases hd')
            let cN : PebTransducer.Cfg Q n u.length :=
              ⟨t.dst, t.op.applyFin [] ⟨0, Nat.zero_lt_succ _⟩, moveHead (T.dir t.dst) ⟨0, Nat.zero_lt_succ _⟩⟩
            have hstepT : T.Step u (T.initCfg u) t cN := ⟨ht_mem, ht_src.symm,
              by simpa [compZeroPT, PebTransducer.initCfg] using hsym'',
              by simpa [compZeroPT, PebTransducer.initCfg, PebTransducer.enabledAt] using hen'', rfl⟩
            exact ih rfl (Or.inr ⟨cN, [], (hCan.2.2.2 t ht_mem).1,
              by simpa [ho] using PebTransducer.Run.single hstepT,
              Or.inl (by rw [hc2'']; simp [compZeroPT, PebTransducer.initCfg, ht'_dst, hscan_dir, cN])⟩)
          · exfalso; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
        · subst hsim; rcases compZeroPT_mem_cases ht'' with ⟨_, _, _, _, _, _, _, _, hbr⟩ | ⟨t, ht, q', _, hbr⟩
          · exfalso; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
          · rcases hbr with ⟨ho, hdir, rfl⟩ | ⟨_, hdir, rfl⟩ | ⟨_, hdir, rfl⟩ | ⟨_, hdir, rfl⟩ <;>
              try (rw [(CompZeroState.sim.inj hsrc'').2.symm, hscan_dir] at hdir; cases hdir)
            · have hq' := (CompZeroState.sim.inj hsrc'').2.symm; have hcs := (CompZeroState.sim.inj hsrc'').1
              rcases List.mem_cons.mp ht with rfl | ht_mem
              · have hpeb0 : c.peb = [] := by
                  simp only [wrapTrans, PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
                    PebTest.sat_pebEmpty_iff] at hen''
                  exact List.length_eq_zero_iff.mp (hen''.1.2.elim
                    (fun _ => by have := hen''.1.1; simp at this; omega)
                    (fun h0 => by simp [List.map_eq_nil_iff.mp h0]))
                have hhead0 : c.head = ⟨0, Nat.zero_lt_succ u.length⟩ :=
                  Fin.ext <| (readCirc_eq_none_iff u c.head).mp (by simpa [wrapTrans] using hsym'')
                have hc_acc : c = T.acceptCfg u := by
                  cases c; simp only at hcs hpeb0 hhead0; subst hcs hpeb0 hhead0; rfl
                rw [hc_acc] at hrun_c; exact ⟨acc, hrun_c⟩
              · exact ih rfl (Or.inr ⟨⟨t.dst, t.op.applyFin c.peb c.head, moveHead (T.dir t.dst) c.head⟩, acc,
                  (hCan.2.2.2 t ht_mem).1,
                  by simpa [ho] using hrun_c.append (.single ⟨ht_mem, hcs, hsym'', hen'', rfl⟩),
                  Or.inl (by rw [hc2'']; simp [compZeroPT, hq', hscan_dir])⟩)
            · exact ih rfl (Or.inr ⟨c, acc, hc_ns, hrun_c, Or.inr (by
                rw [hc2'']; simp [compZeroPT, (CompZeroState.sim.inj hsrc'').2.symm,
                  (CompZeroState.sim.inj hsrc'').1, PebOp.applyFin, moveHead])⟩)
        · subst hsync; rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', _, hbr⟩ | ⟨_, _, _, _, hbr⟩
          · have ⟨hcs, hq'⟩ : c.state = t.src ∧ scan = t'.src := by
              rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact CompZeroState.sync.inj hsrc''
            have ht_mem : t ∈ T.trans := (List.mem_cons.mp ht).elim (fun h0 => by subst h0; simp [wrapTrans] at ho) id
            rcases hno : a' with _ | g
            · exact (hHead.2 t ht_mem (hcs ▸ hc_ns) (by simp [ho, hno])).elim
            · have ht'_dst : t'.dst = scan := hscan_rules t' ht' hq'.symm g (hsym'.trans hno)
              rcases hbr with ⟨hd', rfl⟩ | ⟨hd', rfl⟩ | ⟨hd', rfl⟩ <;> try (rw [ht'_dst, hscan_dir] at hd'; cases hd')
              have hrn := hrun_c.append (PebTransducer.Run.single ⟨ht_mem, hcs, hsym'', hen'', rfl⟩)
              rw [ho, hno] at hrn; exact ih rfl (Or.inr ⟨⟨t.dst, t.op.applyFin c.peb c.head,
                moveHead (T.dir t.dst) c.head⟩, acc ++ [g], (hCan.2.2.2 t ht_mem).1, by simpa using hrn,
                Or.inl (by rw [hc2'']; simp [compZeroPT, ht'_dst, hscan_dir])⟩)
          · exfalso; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
  exact hinv hr rfl (Or.inl rfl)

/-- Next cyclic step index in `CycleRun`. -/
def nextCyc {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) : Fin cyc.len :=
  ⟨(i.val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩

/-- `fwdArcPos cyc j (k + 1)` equals `nextCyc cyc (fwdArcPos cyc j k)`. -/
theorem fwdArcPos_succ_eq_nextCyc {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) :
    fwdArcPos cyc j (k + 1) = nextCyc cyc (fwdArcPos cyc j k) := fwdArcPos_step cyc j k

/-- Determinism picks the unique cycle transition `cyc.tr i` from state and guard match. -/
theorem wrapStep_det {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n} (hDetC : (wrapPT n T).IsDet)
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) {t : PebTrans Q α (Option Γ) n}
    (ht : t ∈ (wrapPT n T).trans) (hsrc : (cyc.cfg i).state = t.src) (hsym : readCirc u (cyc.cfg i).head = t.sym)
    (hen : PebTransducer.enabledAt ((cyc.cfg i).peb.map Fin.val) (cyc.cfg i).head.val t = true) :
    t = cyc.tr i :=
  hDetC t ht (cyc.tr i) (cyc.step_cyc i).1 (hsrc.symm.trans (cyc.step_cyc i).2.1)
    (hsym.symm.trans (cyc.step_cyc i).2.2.1) ⟨_, _, hen, (cyc.step_cyc i).2.2.2.1⟩

/-- Reverse-determinism picks the unique cycle transition `cyc.tr i` backward from `nextCyc cyc i`. -/
theorem wrapStep_revDet {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    (hRevC : (wrapPT n T).IsRevDet) {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len)
    {t : PebTrans Q α (Option Γ) n} (ht : t ∈ (wrapPT n T).trans) (hdst : t.dst = (cyc.cfg (nextCyc cyc i)).state)
    (hsym : readCirc u (moveHead (T.dir (cyc.cfg (nextCyc cyc i)).state).rev
      (cyc.cfg (nextCyc cyc i)).head) = t.sym)
    (hen : PebTransducer.enabledAt ((cyc.cfg (nextCyc cyc i)).peb.map Fin.val)
      (moveHead (T.dir (cyc.cfg (nextCyc cyc i)).state).rev (cyc.cfg (nextCyc cyc i)).head).val
      (PebTransducer.revTrans t) = true) : t = cyc.tr i := by
  rcases cyc.step_cyc i with ⟨htc, _, hsymc, henc, hcfgc⟩
  have hst_c : (cyc.cfg (nextCyc cyc i)).state = (cyc.tr i).dst := by dsimp only [nextCyc]; rw [hcfgc]
  have hhd_c : moveHead (T.dir (cyc.cfg (nextCyc cyc i)).state).rev (cyc.cfg (nextCyc cyc i)).head =
      (cyc.cfg i).head := by dsimp only [nextCyc]; rw [hcfgc]; exact moveHead_rev_cancel _ _
  have hpeb_c : (cyc.cfg (nextCyc cyc i)).peb = (cyc.tr i).op.applyFin (cyc.cfg i).peb (cyc.cfg i).head := by
    dsimp only [nextCyc]; rw [hcfgc]
  rw [PebTransducer.enabledAt_revTrans_iff] at hen
  have hrev1 : PebTransducer.revEnabledAt ((cyc.cfg (nextCyc cyc i)).peb.map Fin.val) (cyc.cfg i).head.val t = true :=
    by simpa [hhd_c] using hen
  have hrev2 : PebTransducer.revEnabledAt ((cyc.cfg (nextCyc cyc i)).peb.map Fin.val) (cyc.cfg i).head.val
      (cyc.tr i) = true :=
    (PebTransducer.revEnabledAt_iff_exists_enabledAt).mpr ⟨_, henc, by simp [hpeb_c]⟩
  exact hRevC t ht (cyc.tr i) htc (hdst.trans hst_c)
    ((hsym.symm.trans (congrArg (readCirc u) hhd_c)).trans hsymc) ⟨_, _, hrev1, hrev2⟩

private def syncCfg {Q Q' α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') :
    PebTransducer.Cfg (CompZeroState Q Q') n u.length :=
  ⟨.sync (cyc.cfg (cyc.emitIdx j)).state q', (cyc.cfg (cyc.emitIdx j)).peb, (cyc.cfg (cyc.emitIdx j)).head⟩

private def simFwdCfg {Q Q' α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) (q' : Q') :
    PebTransducer.Cfg (CompZeroState Q Q') n u.length :=
  ⟨.sim (cyc.cfg i).state q', (cyc.cfg i).peb, (cyc.cfg i).head⟩

private def simBwdCfg {Q Q' α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) (q' : Q') :
    PebTransducer.Cfg (CompZeroState Q Q') n u.length :=
  ⟨.sim (cyc.cfg i).state q', (cyc.cfg i).peb, moveHead (T.dir (cyc.cfg i).state).rev (cyc.cfg i).head⟩

private theorem syncCfg_init {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {u : List α} {v : List Γ} (cyc : CycleRun n T u v) :
    syncCfg cyc ⟨0, Nat.zero_lt_succ _⟩ T'.start = (compZeroPT T T').initCfg u := by
  dsimp only [syncCfg]; rw [cyc.emitIdx_zero, cyc.cfg_zero]; rfl

private theorem syncCfg_accept {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {u : List α} {v : List Γ} (cyc : CycleRun n T u v) :
    syncCfg cyc ⟨0, Nat.zero_lt_succ _⟩ T'.accept = (compZeroPT T T').acceptCfg u := by
  dsimp only [syncCfg]; rw [cyc.emitIdx_zero, cyc.cfg_zero]; rfl

private theorem mem_compZeroPT_mvFwd {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {t : PebTrans Q α (Option Γ) n} (ht : t ∈ (wrapPT n T).trans) (hout : t.out = [])
    {q' : Q'} (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay)
    (hdir : T'.dir q' = .right) :
    PebTrans.mk (.sim t.src q') t.sym t.test t.op [] (.sim t.dst q') ∈ (compZeroPT T T').trans :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr ⟨q', hqm, by simp [hout, hdir]⟩⟩))

private theorem mem_compZeroPT_swFwd {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {t : PebTrans Q α (Option Γ) n} (ht : t ∈ (wrapPT n T).trans) {a' : Option Γ}
    (hout : t.out = [a']) {q' : Q'}
    (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay)
    (hdir : T'.dir q' = .right) :
    PebTrans.mk (.sim t.src q') t.sym (.and t.test t.op.guard) .nop [] (.sync t.src q') ∈ (compZeroPT T T').trans :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr ⟨q', hqm, by simp [hout, hdir]⟩⟩))

private theorem mem_compZeroPT_mvBwd {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {t : PebTrans Q α (Option Γ) n} (ht : t ∈ (wrapPT n T).trans) (hout : t.out = [])
    {q' : Q'} (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay)
    (hdir : T'.dir q' = .left) :
    PebTrans.mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sim t.src q') ∈
      (compZeroPT T T').trans :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr ⟨q', hqm, by simp [hout, hdir]⟩⟩))

private theorem mem_compZeroPT_swBwd {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ 0} {t : PebTrans Q α (Option Γ) n} (ht : t ∈ (wrapPT n T).trans) {a' : Option Γ}
    (hout : t.out = [a']) {q' : Q'}
    (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay)
    (hdir : T'.dir q' = .left) :
    PebTrans.mk (.sim t.dst q') t.sym (t.op.transformTest t.test) t.op.rev [] (.sync t.src q') ∈
      (compZeroPT T T').trans :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr ⟨q', hqm, by simp [hout, hdir]⟩⟩))

private theorem compZeroPT_fwd_chain {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') (hdir : T'.dir q' = .right)
    (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay) :
    ∀ k, 1 ≤ k → k ≤ fwdDist cyc j →
      (compZeroPT T T').Run u (simFwdCfg cyc (fwdArcPos cyc j k) q') (syncCfg cyc (moveHead .right j) q') [] := by
  have hrun_rem : ∀ d k, k + d = fwdDist cyc j → 1 ≤ k →
      (compZeroPT T T').Run u (simFwdCfg cyc (fwdArcPos cyc j k) q') (syncCfg cyc (moveHead .right j) q') [] := by
    intro d; induction d with
    | zero =>
        intro k hk _; have hkeq : k = fwdDist cyc j := by omega
        subst hkeq; rw [fwdArcPos_fwdDist cyc j]
        set i := cyc.emitIdx (moveHead .right j); set t := cyc.tr i; have hst := cyc.step_cyc i
        refine .single ⟨mem_compZeroPT_swFwd hst.1 (cyc.emitIdx_out _) hqm hdir,
          by dsimp only [simFwdCfg]; rw [hst.2.1], hst.2.2.1,
          (enabledAt_guard_nop_iff _ _ _ _ _ _ _).mpr hst.2.2.2.1, ?_⟩
        dsimp only [simFwdCfg, syncCfg, compZeroPT, i, t]; rw [← hst.2.1]
        have hstay : moveHead .stay (cyc.cfg i).head = (cyc.cfg i).head := rfl
        rw [hstay, PebOp.applyFin]
    | succ d ih =>
        intro k hk hk1; set i := fwdArcPos cyc j k; set t := cyc.tr i; have hst := cyc.step_cyc i
        have hstep : (compZeroPT T T').Step u (simFwdCfg cyc i q')
            ⟨.sim t.src q', t.sym, t.test, t.op, [], .sim t.dst q'⟩ (simFwdCfg cyc (fwdArcPos cyc j (k + 1)) q') :=
          ⟨mem_compZeroPT_mvFwd hst.1 (fwdArcPos_silent cyc j hk1 (by omega)) hqm hdir,
            by dsimp only [simFwdCfg]; rw [hst.2.1], hst.2.2.1, hst.2.2.2.1,
            by rw [fwdArcPos_succ_eq_nextCyc]; dsimp only [simFwdCfg, nextCyc, compZeroPT]; rw [hdir, hst.2.2.2.2]; rfl⟩
        simpa using PebTransducer.Run.step hstep (ih (k + 1) (by omega) (by omega))
  intro k hk1 _; exact hrun_rem (fwdDist cyc j - k) k (by omega) hk1

private theorem compZeroPT_bwd_chain {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') (hdir : T'.dir q' = .left)
    (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay) :
    ∀ k, 1 ≤ k → k ≤ fwdDist cyc j →
      (compZeroPT T T').Run u (simBwdCfg cyc (fwdArcPos cyc j k) q') (syncCfg cyc j q') [] := by
  intro k; induction k with | zero => intro h; omega | succ k ih =>
    intro _ hkd; set iPrev := fwdArcPos cyc j k; set t := cyc.tr iPrev
    have hnxt_eq := fwdArcPos_succ_eq_nextCyc cyc j k; have hst := cyc.step_cyc iPrev
    rcases PebTransducer.step_revPT_of_step (wrapPT n T) u hst with ⟨_, _, hsym_r, hen_r, _⟩
    have hdst_eq : (cyc.cfg (nextCyc cyc iPrev)).state = t.dst := by dsimp only [nextCyc]; rw [hst.2.2.2.2]
    have hhd_eq : moveHead (T.dir (cyc.cfg (nextCyc cyc iPrev)).state).rev (cyc.cfg (nextCyc cyc iPrev)).head =
        (cyc.cfg iPrev).head := by dsimp only [nextCyc]; rw [hst.2.2.2.2]; exact moveHead_rev_cancel _ _
    have hpeb_eq : t.op.rev.applyFin (cyc.cfg (nextCyc cyc iPrev)).peb (cyc.cfg iPrev).head =
        (cyc.cfg iPrev).peb := by
      dsimp only [nextCyc]
      simpa [hst.2.2.2.2] using PebOp.rev_applyFin_cancel ((Bool.and_eq_true _ _).mp hst.2.2.2.1).2
    have hsym_eq : readCirc u (moveHead (T.dir (cyc.cfg (nextCyc cyc iPrev)).state).rev
        (cyc.cfg (nextCyc cyc iPrev)).head) = t.sym := by
      dsimp only [nextCyc] at hhd_eq ⊢; simpa [wrapPT, PebTransducer.revTrans, hhd_eq] using hsym_r
    have hen_eq : ∀ s₁ s₂ : CompZeroState Q Q',
        PebTransducer.enabledAt ((cyc.cfg (nextCyc cyc iPrev)).peb.map Fin.val)
          (moveHead (T.dir (cyc.cfg (nextCyc cyc iPrev)).state).rev (cyc.cfg (nextCyc cyc iPrev)).head).val
          ⟨s₁, t.sym, t.op.transformTest t.test, t.op.rev, ([] : List Δ), s₂⟩ = true := fun s₁ s₂ => by
      dsimp only [nextCyc] at hhd_eq ⊢
      simpa [PebTransducer.enabledAt, wrapPT, PebTransducer.revTrans, hhd_eq] using hen_r
    cases k with
    | zero =>
        have hi0 : iPrev = cyc.emitIdx j := fwdArcPos_zero cyc j
        refine .single ⟨mem_compZeroPT_swBwd hst.1 (by simpa [t, hi0] using cyc.emitIdx_out j) hqm hdir,
          by rw [hnxt_eq]; dsimp only [simBwdCfg]; rw [hdst_eq], by rw [hnxt_eq]; exact hsym_eq,
          by rw [hnxt_eq]; exact hen_eq _ _, ?_⟩
        rw [hnxt_eq]; dsimp only [simBwdCfg, syncCfg, compZeroPT]; rw [hhd_eq, hpeb_eq, ← hst.2.1, hi0]; rfl
    | succ k' =>
        have hstep : (compZeroPT T T').Step u (simBwdCfg cyc (fwdArcPos cyc j (k' + 2)) q')
            ⟨.sim t.dst q', t.sym, t.op.transformTest t.test, t.op.rev, [], .sim t.src q'⟩ (simBwdCfg cyc iPrev q') :=
          ⟨mem_compZeroPT_mvBwd hst.1 (fwdArcPos_silent cyc j (Nat.zero_lt_succ k') (by omega)) hqm hdir,
            by rw [hnxt_eq]; dsimp only [simBwdCfg]; rw [hdst_eq], by rw [hnxt_eq]; exact hsym_eq,
            by rw [hnxt_eq]; exact hen_eq _ _,
            by rw [hnxt_eq]; dsimp only [simBwdCfg, compZeroPT]; rw [hdir, hhd_eq, hpeb_eq, hst.2.1]⟩
        simpa using .step hstep (ih (Nat.zero_lt_succ k') (by omega))

private inductive Phase2State {Q Q' α Γ Δ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    (T' : PebTransducer Q' Γ Δ 0) {u : List α} {v : List Γ} (cyc : CycleRun n T u v) :
    PebTransducer.Cfg (CompZeroState Q Q') n u.length → Q' → Fin (v.length + 1) → Prop
  | sync (q' : Q') (j : Fin (v.length + 1)) : Phase2State T' cyc (syncCfg cyc j q') q' j
  | simFwd (q' : Q') (jPrev : Fin (v.length + 1)) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ fwdDist cyc jPrev)
      (hdir : T'.dir q' = .right) :
      Phase2State T' cyc (simFwdCfg cyc (fwdArcPos cyc jPrev k) q') q' (moveHead .right jPrev)
  | simBwd (q' : Q') (j : Fin (v.length + 1)) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ fwdDist cyc j)
      (hdir : T'.dir q' = .left) : Phase2State T' cyc (simBwdCfg cyc (fwdArcPos cyc j k) q') q' j

private theorem cyc_bwd_step_cfg {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) :
    moveHead (T.dir (cyc.cfg (fwdArcPos cyc j (k + 1))).state).rev
      (cyc.cfg (fwdArcPos cyc j (k + 1))).head = (cyc.cfg (fwdArcPos cyc j k)).head ∧
    (cyc.tr (fwdArcPos cyc j k)).op.rev.applyFin (cyc.cfg (fwdArcPos cyc j (k + 1))).peb
      (cyc.cfg (fwdArcPos cyc j k)).head = (cyc.cfg (fwdArcPos cyc j k)).peb ∧
    (cyc.tr (fwdArcPos cyc j k)).src = (cyc.cfg (fwdArcPos cyc j k)).state := by
  have hst := cyc.step_cyc (fwdArcPos cyc j k)
  rw [show (⟨((fwdArcPos cyc j k).val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩ : Fin cyc.len) =
    fwdArcPos cyc j (k + 1) from (fwdArcPos_succ_eq_nextCyc cyc j k).symm] at hst
  have hpeb_en := ((Bool.and_eq_true _ _).mp hst.2.2.2.1).2
  exact ⟨by rw [hst.2.2.2.2]; exact moveHead_rev_cancel _ _,
    by rw [hst.2.2.2.2]; exact PebOp.rev_applyFin_cancel hpeb_en, hst.2.1.symm⟩

/-- Exact relational equivalence for `compZeroPT` (`Theorem 4.1`):
`compZeroPT T T'` realizes `{ (u, w) | ∃ v, (u, #v) ∈ T.rel ∧ (v, w) ∈ T'.rel }`. -/
theorem compZeroPT_rel {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible)
    (hOut : T.IsSingleOutput) (hHead : IsHeadEndmarked T)
    (hCan' : T'.IsCanonicalEndpoints) (hFull' : IsFullRead T') :
    (compZeroPT T T').rel =
      { p : List α × List Δ | ∃ v : List Γ, (p.1, none :: v.map some) ∈ T.rel ∧ (v, p.2) ∈ T'.rel } := by
  ext ⟨u, w⟩; simp only [Set.mem_ofPred_eq, PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2; constructor
  · intro hr; obtain ⟨v, hTv⟩ := has_accepting_T_of_compZeroPT hCan hHead hCan' hFull' hr
    obtain ⟨cyc⟩ := cycleRun_of_accepting hCan hOut hHead hTv
    have hproj : ∀ {c'' cEnd : PebTransducer.Cfg (CompZeroState Q Q') n u.length} {w'},
        (compZeroPT T T').Run u c'' cEnd w' → cEnd = (compZeroPT T T').acceptCfg u →
        ∀ {q' j}, Phase2State T' cyc c'' q' j → T'.Run v ⟨q', [], j⟩ (T'.acceptCfg v) w' := by
      intro c'' cEnd w' hrun; induction hrun with
      | nil _ => rintro hcEnd q' j hph; cases hph with
          | sync q' j =>
              have hst_eq : (cyc.cfg (cyc.emitIdx j)).state = T.start ∧ q' = T'.accept := by
                simpa [syncCfg, compZeroPT, PebTransducer.acceptCfg] using congrArg PebTransducer.Cfg.state hcEnd
              have he0 : cyc.emitIdx j = ⟨0, by have := cyc.len_ge; omega⟩ := by
                by_contra hne
                exact cyc.cfg_ne_start (cyc.emitIdx j) (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)) hst_eq.1
              have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := cyc.emitIdx_mono.injective (he0.trans cyc.emitIdx_zero.symm)
              subst hj0; rw [hst_eq.2]; exact .nil _
          | simFwd _ _ _ _ _ _ => simp [simFwdCfg, compZeroPT, PebTransducer.acceptCfg] at hcEnd
          | simBwd _ _ _ _ _ _ => simp [simBwdCfg, compZeroPT, PebTransducer.acceptCfg] at hcEnd
      | @step c₁'' c₂'' c₃'' t'' w' hs _ ih =>
          rintro hcEnd q' j hph; rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩; cases hph with
          | sync q' j =>
              rcases compZeroPT_mem_cases ht'' with ⟨t, ht, a', ho, t', ht', hsym', hsat', hbr⟩ | ⟨_, _, _, _, hbr⟩
              · have hen_t : PebTransducer.enabledAt ((cyc.cfg (cyc.emitIdx j)).peb.map Fin.val)
                    (cyc.cfg (cyc.emitIdx j)).head.val t = true := by
                  rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                    first | exact hen'' | exact (enabledAt_guard_nop_iff _ _ _ _ _ _ _).mp hen''
                have ⟨hsrc_t, hsrc_t'⟩ : (cyc.cfg (cyc.emitIdx j)).state = t.src ∧ q' = t'.src := by
                  rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact CompZeroState.sync.inj hsrc''
                have hteq := wrapStep_det hDetC cyc (cyc.emitIdx j) ht hsrc_t
                  (by rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa [syncCfg] using hsym'') hen_t
                subst hteq; have haeq := (List.cons.inj (ho.symm.trans (cyc.emitIdx_out j))).1; subst haeq
                have hstep' : T'.Step v ⟨q', [], j⟩ t' ⟨t'.dst, [], moveHead (T'.dir t'.dst) j⟩ :=
                  ⟨ht', hsrc_t', hsym'.symm,
                    by simp [PebTransducer.enabledAt, PebOp.eq_nop_zero t'.op, PebOp.enabled, hsat'],
                    by simp [PebOp.eq_nop_zero t'.op, PebOp.applyFin]⟩
                rcases hbr with ⟨hd', rfl⟩ | ⟨hd', rfl⟩ | ⟨hd', rfl⟩
                · have hst := cyc.step_cyc (cyc.emitIdx j)
                  rw [show c₂'' = simFwdCfg cyc (fwdArcPos cyc j 1) t'.dst from by
                    rw [hc2'', fwdArcPos_succ_eq_nextCyc cyc j 0, fwdArcPos_zero cyc j]
                    dsimp only [simFwdCfg, syncCfg, compZeroPT, nextCyc]
                    rw [hd']; dsimp only; rw [hst.2.2.2.2]; rfl] at ih
                  exact .step hstep' (by
                    simpa [hd'] using ih hcEnd (Phase2State.simFwd t'.dst j 1 (le_refl 1) (one_le_fwdDist cyc j) hd'))
                · let jP := moveHead .left j
                  have hemit_j : cyc.emitIdx j = fwdArcPos cyc jP (fwdDist cyc jP) := by
                    have hj_next : moveHead .right jP = j := moveHead_rev_cancel .left j
                    rw [fwdArcPos_fwdDist cyc jP, hj_next]
                  rw [show c₂'' = simBwdCfg cyc (fwdArcPos cyc jP (fwdDist cyc jP)) t'.dst from by
                    rw [hc2'', ← hemit_j]; simp [simBwdCfg, syncCfg, compZeroPT, hd', hsrc_t, PebOp.applyFin]] at ih
                  exact .step hstep' (by simpa [hd'] using ih hcEnd (Phase2State.simBwd t'.dst jP (fwdDist cyc jP)
                    (one_le_fwdDist cyc jP) (le_refl _) hd'))
                · rw [show c₂'' = syncCfg cyc j t'.dst from by
                    rw [hc2'']; simp [syncCfg, compZeroPT, hsrc_t, PebOp.applyFin, moveHead]] at ih
                  exact .step hstep' (by simpa [hd', moveHead] using ih hcEnd (Phase2State.sync t'.dst j))
              · exfalso; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
          | simFwd q' jPrev k hk1 hkd hdir =>
              rcases compZeroPT_mem_cases ht'' with ⟨_, _, _, _, _, _, _, _, hbr⟩ | ⟨t, ht, r', _, hbr⟩
              · exfalso; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
              · have hr_eq : q' = r' := by
                  rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact (CompZeroState.sim.inj hsrc'').2
                subst hr_eq; rcases hbr with ⟨ho, _, rfl⟩ | ⟨_, hd, rfl⟩ | ⟨⟨_, ho⟩, _, rfl⟩ | ⟨_, hd, rfl⟩ <;>
                  try (rw [hdir] at hd; cases hd)
                · have hteq := wrapStep_det hDetC cyc (fwdArcPos cyc jPrev k) ht
                    (CompZeroState.sim.inj hsrc'').1 hsym'' hen''
                  subst hteq; by_cases hlt : k < fwdDist cyc jPrev
                  · have hst := cyc.step_cyc (fwdArcPos cyc jPrev k)
                    rw [show c₂'' = simFwdCfg cyc (fwdArcPos cyc jPrev (k + 1)) q' from by
                      rw [hc2'', fwdArcPos_succ_eq_nextCyc]; dsimp only [simFwdCfg, compZeroPT, nextCyc]
                      rw [hdir]; dsimp only; rw [hst.2.2.2.2]; rfl] at ih
                    simpa using ih hcEnd (Phase2State.simFwd q' jPrev (k + 1) (by omega) (by omega) hdir)
                  · have hkeq : k = fwdDist cyc jPrev := by omega
                    subst hkeq; rw [fwdArcPos_fwdDist cyc jPrev, cyc.emitIdx_out] at ho; cases ho
                · have hteq := wrapStep_det hDetC cyc (fwdArcPos cyc jPrev k) ht (CompZeroState.sim.inj hsrc'').1
                    hsym'' ((enabledAt_guard_nop_iff _ _ _ _ _ _ _).mp hen''); subst hteq
                  by_cases hlt : k < fwdDist cyc jPrev
                  · have hsil := fwdArcPos_silent cyc jPrev hk1 hlt; rw [ho] at hsil; cases hsil
                  · have hkeq : k = fwdDist cyc jPrev := (by omega)
                    subst hkeq
                    have hs_t := (CompZeroState.sim.inj hsrc'').1; rw [fwdArcPos_fwdDist] at hs_t
                    rw [show c₂'' = syncCfg cyc (moveHead .right jPrev) q' from by
                      rw [hc2'', fwdArcPos_fwdDist cyc jPrev]; dsimp only [syncCfg, simFwdCfg, compZeroPT]
                      rw [← hs_t]; simp [moveHead, PebOp.applyFin]] at ih
                    simpa using ih hcEnd (Phase2State.sync q' (moveHead .right jPrev))
          | simBwd q' j k hk1 hkd hdir =>
              rcases compZeroPT_mem_cases ht'' with ⟨_, _, _, _, _, _, _, _, hbr⟩ | ⟨t, ht, r', _, hbr⟩
              · exfalso; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
              · have hr_eq : q' = r' := by
                  rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact (CompZeroState.sim.inj hsrc'').2
                subst hr_eq; have hk_pos : k - 1 + 1 = k := by omega
                have hpos_eq : fwdArcPos cyc j k = nextCyc cyc (fwdArcPos cyc j (k - 1)) := by
                  rw [← fwdArcPos_succ_eq_nextCyc cyc j (k - 1), hk_pos]
                rcases hbr with ⟨_, hd, rfl⟩ | ⟨ho, _, rfl⟩ | ⟨_, hd, rfl⟩ | ⟨⟨_, ho⟩, _, rfl⟩ <;>
                  try (rw [hdir] at hd; cases hd)
                all_goals
                  have hteq := wrapStep_revDet hRevC cyc (fwdArcPos cyc j (k - 1)) ht
                    (by rw [← hpos_eq]; exact (CompZeroState.sim.inj hsrc'').1.symm) (by rw [← hpos_eq]; exact hsym'')
                    (by rw [← hpos_eq]; simpa [simBwdCfg, PebTransducer.enabledAt, PebTransducer.revTrans] using hen'')
                  subst hteq; by_cases h1 : 1 < k
                · have hbc := cyc_bwd_step_cfg cyc j (k - 1); rw [hk_pos] at hbc
                  rw [show c₂'' = simBwdCfg cyc (fwdArcPos cyc j (k - 1)) q' from by
                    rw [hc2'']; simp [simBwdCfg, compZeroPT, hdir, hbc.1, hbc.2.1, hbc.2.2]] at ih
                  simpa using ih hcEnd (Phase2State.simBwd q' j (k - 1) (by omega) (by omega) hdir)
                · have hkeq : k = 1 := (by omega)
                  subst hkeq; simp only [Nat.sub_self, fwdArcPos_zero] at ho; rw [cyc.emitIdx_out j] at ho; cases ho
                · have hsil := fwdArcPos_silent cyc j (k := k - 1) (by omega) (by omega); rw [ho] at hsil; cases hsil
                · have hkeq : k = 1 := (by omega)
                  subst hkeq; have hbc := cyc_bwd_step_cfg cyc j 0
                  rw [show c₂'' = syncCfg cyc j q' from by
                    rw [hc2'']; dsimp only [simBwdCfg, syncCfg, compZeroPT]
                    rw [Nat.sub_self, hbc.1, hbc.2.1, hbc.2.2, fwdArcPos_zero]; rfl] at ih
                  simpa using ih hcEnd (Phase2State.sync q' j)
    refine ⟨v, hTv, ?_⟩; rw [← syncCfg_init cyc] at hr
    exact hproj hr rfl (Phase2State.sync T'.start ⟨0, Nat.zero_lt_succ _⟩)
  · rintro ⟨v, hTv, hT'⟩; obtain ⟨cyc⟩ := cycleRun_of_accepting hCan hOut hHead hTv
    have hsim : ∀ {c₁' c₂' : PebTransducer.Cfg Q' 0 v.length} {w'},
        T'.Run v c₁' c₂' w' → c₂' = T'.acceptCfg v → c₁'.peb = [] →
        (compZeroPT T T').Run u (syncCfg cyc c₁'.head c₁'.state) ((compZeroPT T T').acceptCfg u) w' := by
      intro c₁' c₂' w' hrun; induction hrun with
      | nil _ => rintro rfl _; simp only [PebTransducer.acceptCfg]; rw [syncCfg_accept cyc]; exact .nil _
      | @step c₁' c₂' c₃' t' w' hs _ ih =>
          rintro rfl hpeb1; rcases hs with ⟨ht', hsrc', hsym', hen', hc2'⟩
          have hpeb2 : c₂'.peb = [] := by rw [hc2', PebOp.eq_nop_zero t'.op]; simp [PebOp.applyFin, hpeb1]
          have hsat' : t'.test.sat [] 0 = true := by
            simp only [PebTransducer.enabledAt, Bool.and_eq_true, PebTest.sat_zero] at hen'; exact hen'.1.2
          have hst := cyc.step_cyc (cyc.emitIdx c₁'.head); let i := cyc.emitIdx c₁'.head; let t := cyc.tr i
          have hout : t.out = [readCirc v c₁'.head] := cyc.emitIdx_out c₁'.head
          have htsym' : t'.sym = readCirc v c₁'.head := hsym'.symm; have htail := ih rfl hpeb2
          have hmem_sync : ∀ {test' op'} {dst'' : CompZeroState Q Q'},
              (match T'.dir t'.dst with
              | .right => some (⟨.sync t.src t'.src, t.sym, t.test, t.op, t'.out, .sim t.dst t'.dst⟩ :
                  PebTrans (CompZeroState Q Q') α Δ n)
              | .left => some ⟨.sync t.src t'.src, t.sym, .and t.test t.op.guard, .nop, t'.out, .sim t.src t'.dst⟩
              | .stay => some ⟨.sync t.src t'.src, t.sym, .and t.test t.op.guard, .nop, t'.out, .sync t.src t'.dst⟩)
              = some ⟨.sync t.src t'.src, t.sym, test', op', t'.out, dst''⟩ →
              (⟨.sync t.src t'.src, t.sym, test', op', t'.out, dst''⟩ : PebTrans _ _ _ _) ∈
                (compZeroPT T T').trans := fun h => List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
            ⟨t, hst.1, by simp [hout]; exact ⟨t', ht', by simp [htsym', hsat']; exact h⟩⟩))
          cases hdir : T'.dir t'.dst with
          | stay =>
              exact .step ⟨hmem_sync (dst'' := .sync t.src t'.dst) (by simp [hdir]),
                (by dsimp only [syncCfg, t, i]; rw [hst.2.1, hsrc']), hst.2.2.1,
                (enabledAt_guard_nop_iff _ _ _ _ _ _ t).mpr hst.2.2.2.1, by
                  dsimp only [syncCfg, compZeroPT, i, t]; rw [show c₂'.head = c₁'.head by rw [hc2', hdir]; rfl,
                    show c₂'.state = t'.dst by rw [hc2'], hst.2.1]; rfl⟩ htail
          | right =>
              have hstep : (compZeroPT T T').Step u (syncCfg cyc c₁'.head c₁'.state)
                  ⟨.sync t.src t'.src, t.sym, t.test, t.op, t'.out, .sim t.dst t'.dst⟩
                  (simFwdCfg cyc (fwdArcPos cyc c₁'.head 1) t'.dst) :=
                ⟨hmem_sync (by simp [hdir]), (by dsimp only [syncCfg, t, i]; rw [hst.2.1, hsrc']),
                  hst.2.2.1, hst.2.2.2.1, by
                    rw [fwdArcPos_succ_eq_nextCyc cyc c₁'.head 0, fwdArcPos_zero cyc c₁'.head]
                    dsimp only [simFwdCfg, syncCfg, compZeroPT, nextCyc]; rw [hdir, hst.2.2.2.2]; rfl⟩
              have hqm := mem_qMove_of_mem_trans ht' t'.dst (Or.inr rfl) (by simp [hdir])
              have hchain := compZeroPT_fwd_chain cyc c₁'.head t'.dst hdir hqm 1 (le_refl 1) (one_le_fwdDist cyc _)
              rw [hc2', hdir] at htail; simpa using .step hstep (hchain.append htail)
          | left =>
              let jP := moveHead .left c₁'.head
              have hemit_i : i = fwdArcPos cyc jP (fwdDist cyc jP) := by
                have hj_next : moveHead .right jP = c₁'.head := moveHead_rev_cancel .left c₁'.head
                simp only [i]; rw [fwdArcPos_fwdDist cyc jP, hj_next]
              have hstep : (compZeroPT T T').Step u (syncCfg cyc c₁'.head c₁'.state)
                  ⟨.sync t.src t'.src, t.sym, .and t.test t.op.guard, .nop, t'.out, .sim t.src t'.dst⟩
                  (simBwdCfg cyc (fwdArcPos cyc jP (fwdDist cyc jP)) t'.dst) :=
                ⟨hmem_sync (by simp [hdir]), (by dsimp only [syncCfg, t, i]; rw [hst.2.1, hsrc']), hst.2.2.1,
                  (enabledAt_guard_nop_iff _ _ _ _ _ _ t).mpr hst.2.2.2.1,
                  by rw [← hemit_i]; simp [simBwdCfg, syncCfg, compZeroPT, i, t, hdir, hst.2.1, PebOp.applyFin]⟩
              have hqm := mem_qMove_of_mem_trans ht' t'.dst (Or.inr rfl) (by simp [hdir])
              have hchain := compZeroPT_bwd_chain cyc jP t'.dst hdir hqm
                (fwdDist cyc jP) (one_le_fwdDist cyc jP) (le_refl _)
              rw [hc2', hdir] at htail; simpa using .step hstep (hchain.append htail)
    rw [← syncCfg_init cyc]; exact hsim hT' rfl rfl

/-- Full `Theorem 4.1` bundle for normalized reversible composition (`compZeroPT`). -/
theorem compZeroPT_thm {Q Q' α Γ Δ : Type} [DecidableEq Γ] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hOut : T.IsSingleOutput)
    (hHead : IsHeadEndmarked T) (hCan' : T'.IsCanonicalEndpoints) (hRev' : T'.IsReversible)
    (hFull' : IsFullRead T') :
    (compZeroPT T T').IsCanonicalEndpoints ∧ (compZeroPT T T').IsReversible ∧
      (compZeroPT T T').rel = { p : List α × List Δ |
        ∃ v : List Γ, (p.1, none :: v.map some) ∈ T.rel ∧ (v, p.2) ∈ T'.rel } :=
  ⟨compZeroPT_isCanonical hCan', compZeroPT_isReversible hCan hRev hRev',
    compZeroPT_rel hCan hRev hOut hHead hCan' hFull'⟩

/-- End-to-end reversible composition of an arbitrary `n-PT=` `T` and an arbitrary `0-PT` `T'`,
applying single-output normalization, `#`-prefixing, and full-read normalization (`Theorem 4.1`). -/
def composeZeroPT {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q'] [DecidableEq Γ]
    {n : ℕ} (gammaList : List Γ) (T : PebTransducer Q α Γ n) (T' : PebTransducer Q' Γ Δ 0) :
    PebTransducer (CompZeroState (Option (NormOutState Q α Γ n)) (Option Q')) α Δ n :=
  compZeroPT (prependHashOutput (normalizeSingleOut T)) (normalizeFullRead gammaList T')

/-- End-to-end `Theorem 4.1` correctness: canonical endpoints, reversibility preservation, and
exact relational composition `T.rel ;; T'.rel`. -/
theorem composeZeroPT_thm {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q']
    [DecidableEq Γ] {n : ℕ} (gammaList : List Γ) (hGamma : ∀ g : Γ, g ∈ gammaList)
    {T : PebTransducer Q α Γ n} {T' : PebTransducer Q' Γ Δ 0}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible)
    (hCan' : T'.IsCanonicalEndpoints) (hRev' : T'.IsReversible) :
    (composeZeroPT gammaList T T').IsCanonicalEndpoints ∧ (composeZeroPT gammaList T T').IsReversible ∧
      (composeZeroPT gammaList T T').rel =
        { p : List α × List Δ | ∃ v : List Γ, (p.1, v) ∈ T.rel ∧ (v, p.2) ∈ T'.rel } := by
  obtain ⟨hc, hr, hrel⟩ := compZeroPT_thm (prependHashOutput_isCanonical (normalizeSingleOut_isCanonical hCan))
    (prependHashOutput_isReversible (normalizeSingleOut_isCanonical hCan) (normalizeSingleOut_isReversible hRev))
    (prependHashOutput_isSingleOutput (normalizeSingleOut_isSingleOutput T))
    (prependHashOutput_isHeadEndmarked (normalizeSingleOut T)) (normalizeFullRead_isCanonical gammaList hCan')
    (normalizeFullRead_isReversible gammaList hRev') (normalizeFullRead_isFullRead gammaList T')
  refine ⟨hc, hr, ?_⟩; dsimp only [composeZeroPT]; rw [hrel, Set.ext_iff]; rintro ⟨u, w⟩
  simp only [Set.mem_ofPred_eq, prependHashOutput_rel _ (normalizeSingleOut_isCanonical hCan),
    normalizeSingleOut_rel, normalizeFullRead_rel gammaList hGamma hCan']
  exact ⟨fun ⟨v, ⟨v', hv', hT⟩, hT'⟩ =>
      ⟨v, (List.map_injective_iff.mpr (Option.some_injective Γ) (List.cons.inj hv').2) ▸ hT, hT'⟩,
    fun ⟨v, hT, hT'⟩ => ⟨v, ⟨v, rfl, hT⟩, hT'⟩⟩

/-! ## Section 3: Stationary Pebble Operations (`Lemma 4.7`) -/

/-- Three-copy state space for splitting moving pebble operations into a stationary operation step
followed by a head-moving `nop` step (`Lemma 4.7`, `3 |Q|` states). -/
inductive SplitOpState (Q : Type) where
  -- Original transducer state `q`.
  | orig (q : Q)
  -- Stationary intermediate state after executing `drop i` prior to moving to `q`.
  | dropSt (q : Q)
  -- Stationary intermediate state after executing `lift i` prior to moving to `q`.
  | liftSt (q : Q)
  deriving DecidableEq, Repr

private def splitOpStateEquiv (Q : Type) : SplitOpState Q ≃ Q ⊕ Q ⊕ Q where
  toFun | .orig q => .inl q | .dropSt q => .inr (.inl q) | .liftSt q => .inr (.inr q)
  invFun | .inl q => .orig q | .inr (.inl q) => .dropSt q | .inr (.inr q) => .liftSt q
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with q | q | q <;> rfl

instance (Q : Type) [Fintype Q] : Fintype (SplitOpState Q) :=
  Fintype.ofEquiv (Q ⊕ Q ⊕ Q) (splitOpStateEquiv Q).symm

/-- Exact cardinality `3 * |Q|` of `SplitOpState Q` (`Lemma 4.7`). -/
theorem card_splitOpState (Q : Type) [Fintype Q] : Fintype.card (SplitOpState Q) = 3 * Fintype.card Q := by
  rw [Fintype.card_congr (splitOpStateEquiv Q), Fintype.card_sum, Fintype.card_sum]; omega

/-- Splits every non-stationary `drop`/`lift` transition into a stationary pebble-operation step
followed by a `nop` move step preserving `sym := t.sym` and exact reverse guard (`Lemma 4.7`). -/
def splitOpTrans {Q α Γ : Type} {k : ℕ} (dir : Q → HeadDir)
    (t : PebTrans Q α Γ k) : List (PebTrans (SplitOpState Q) α Γ k) :=
  match dir t.dst, t.op with
  | .stay, _ => [PebTrans.mk (.orig t.src) t.sym t.test t.op t.out (.orig t.dst)]
  | _, .nop => [PebTrans.mk (.orig t.src) t.sym t.test .nop t.out (.orig t.dst)]
  | _, .drop _ =>
      [PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.dropSt t.dst),
       PebTrans.mk (.dropSt t.dst) t.sym (.and (t.op.transformTest t.test) t.op.rev.guard)
         .nop t.out (.orig t.dst)]
  | _, .lift _ =>
      [PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.liftSt t.dst),
       PebTrans.mk (.liftSt t.dst) t.sym (.and (t.op.transformTest t.test) t.op.rev.guard)
         .nop t.out (.orig t.dst)]

/-- Stationary pebble-operation normal form (`Lemma 4.7`, `3 |Q|` states). -/
def splitDropLiftMove {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) :
    PebTransducer (SplitOpState Q) α Γ k where
  dir
    | .orig q => T.dir q
    | .dropSt _ => .stay
    | .liftSt _ => .stay
  start := .orig T.start
  accept := .orig T.accept
  trans := T.trans.flatMap (splitOpTrans T.dir)

private theorem splitOp_nop_enabled_iff {Q α Γ : Type} {k : ℕ} (peb' : List ℕ) (h_prev : ℕ)
    (t : PebTrans Q α Γ k) {s₁ s₂ : SplitOpState Q} {out : List Γ} :
    PebTransducer.enabledAt peb' h_prev
        (PebTrans.mk s₁ t.sym (.and (t.op.transformTest t.test) t.op.rev.guard) .nop out s₂) = true ↔
      PebTransducer.revEnabledAt peb' h_prev t = true := by
  rw [← PebTransducer.enabledAt_revTrans_iff]
  simp only [PebTransducer.enabledAt, PebTransducer.revTrans, Bool.and_eq_true, PebTest.sat_and,
    PebOp.enabled, and_true]
  exact ⟨fun ⟨hd, hs, hg⟩ => ⟨⟨hd, hs⟩, (PebOp.guard_sat_iff (of_decide_eq_true hd) h_prev _).mp hg⟩,
    fun ⟨⟨hd, hs⟩, hr⟩ => ⟨hd, hs, (PebOp.guard_sat_iff (of_decide_eq_true hd) h_prev _).mpr hr⟩⟩

private theorem splitOp_nop_revEnabled_iff {Q α Γ : Type} {k : ℕ} (peb' : List ℕ) (h_prev : ℕ)
    (t : PebTrans Q α Γ k) {s₁ s₂ : SplitOpState Q} {out : List Γ} :
    PebTransducer.revEnabledAt peb' h_prev
        (PebTrans.mk s₁ t.sym (.and (t.op.transformTest t.test) t.op.rev.guard) .nop out s₂) = true ↔
      PebTransducer.revEnabledAt peb' h_prev t = true := by
  rw [← splitOp_nop_enabled_iff peb' h_prev t (s₁ := s₁) (s₂ := s₂) (out := out)]
  simp [PebTransducer.revEnabledAt, PebTransducer.enabledAt, PebOp.rev, PebOp.enabled, PebOp.apply]

private theorem mem_splitOpTrans_cases {Q α Γ : Type} {k : ℕ} (dir : Q → HeadDir)
    {t : PebTrans Q α Γ k} {t' : PebTrans (SplitOpState Q) α Γ k} (ht' : t' ∈ splitOpTrans dir t) :
    ((dir t.dst = .stay ∨ t.op = .nop) ∧
      t' = PebTrans.mk (.orig t.src) t.sym t.test t.op t.out (.orig t.dst)) ∨
    (dir t.dst ≠ .stay ∧ t.op ≠ .nop ∧
      ((t' = PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.dropSt t.dst) ∧ ∃ i, t.op = .drop i) ∨
       (t' = PebTrans.mk (.dropSt t.dst) t.sym (.and (t.op.transformTest t.test) t.op.rev.guard)
          .nop t.out (.orig t.dst) ∧ ∃ i, t.op = .drop i) ∨
       (t' = PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.liftSt t.dst) ∧ ∃ i, t.op = .lift i) ∨
       (t' = PebTrans.mk (.liftSt t.dst) t.sym (.and (t.op.transformTest t.test) t.op.rev.guard)
          .nop t.out (.orig t.dst) ∧ ∃ i, t.op = .lift i))) := by
  dsimp only [splitOpTrans] at ht'; cases hd : dir t.dst with
  | stay => rw [hd] at ht'; exact Or.inl ⟨Or.inl rfl, List.mem_singleton.mp ht'⟩
  | right | left => cases hop : t.op with
    | nop => simp only [hd, hop, List.mem_singleton] at ht'; exact Or.inl ⟨Or.inr rfl, by simpa [hop] using ht'⟩
    | drop i => simp only [hd, hop, List.mem_cons, List.not_mem_nil, or_false] at ht'
                rcases ht' with rfl | rfl
                · exact Or.inr ⟨(by decide), (by simp), Or.inl ⟨rfl, i, rfl⟩⟩
                · exact Or.inr ⟨(by decide), (by simp), Or.inr (Or.inl ⟨rfl, i, rfl⟩)⟩
    | lift i => simp only [hd, hop, List.mem_cons, List.not_mem_nil, or_false] at ht'
                rcases ht' with rfl | rfl
                · exact Or.inr ⟨(by decide), (by simp), Or.inr (Or.inr (Or.inl ⟨rfl, i, rfl⟩))⟩
                · exact Or.inr ⟨(by decide), (by simp), Or.inr (Or.inr (Or.inr ⟨rfl, i, rfl⟩))⟩

/-- `splitDropLiftMove` preserves canonical endpoints (`Lemma 4.7`). -/
theorem splitDropLiftMove_isCanonical {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) : (splitDropLiftMove T).IsCanonicalEndpoints := by
  rcases hCan with ⟨hs, ha, hne, hend⟩
  refine ⟨hs, ha, fun h => hne (SplitOpState.orig.inj h), fun t' ht' => ?_⟩
  rcases List.mem_flatMap.mp ht' with ⟨t, ht, hsp⟩
  rcases mem_splitOpTrans_cases T.dir hsp with
    ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
    exact ⟨fun h => (hend t ht).1 (by first | exact SplitOpState.orig.inj h | simp [splitDropLiftMove] at h),
      fun h => (hend t ht).2 (by first | exact SplitOpState.orig.inj h | simp [splitDropLiftMove] at h)⟩

/-- `splitDropLiftMove` guarantees stationary pebble operations (`IsStaticPebOps`, `Lemma 4.7`). -/
theorem splitDropLiftMove_isStaticPebOps {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k) :
    (splitDropLiftMove T).IsStaticPebOps := by
  intro t' ht' hne; rcases List.mem_flatMap.mp ht' with ⟨t, _, hsp⟩
  rcases mem_splitOpTrans_cases T.dir hsp with
    ⟨hcond, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact hcond.elim id fun h => (hne h).elim
  · rfl
  · exact (hne rfl).elim
  · rfl
  · exact (hne rfl).elim

/-- `splitDropLiftMove` preserves determinism (`Lemma 4.7`). -/
theorem splitDropLiftMove_isDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsReversible) : (splitDropLiftMove T).IsDet := by
  intro t₁' ht₁' t₂' ht₂' hsrc hsym ⟨peb, h, he₁, he₂⟩
  rcases List.mem_flatMap.mp ht₁' with ⟨t₁, ht₁, hsp₁⟩
  rcases List.mem_flatMap.mp ht₂' with ⟨t₂, ht₂, hsp₂⟩
  rcases mem_splitOpTrans_cases T.dir hsp₁ with
    ⟨h1, rfl⟩ | ⟨hd1, hn1, ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩⟩ <;>
  rcases mem_splitOpTrans_cases T.dir hsp₂ with
    ⟨h2, rfl⟩ | ⟨hd2, hn2, ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩⟩ <;>
  try cases hsrc
  all_goals
    first
    | (rw [splitOp_nop_enabled_iff] at he₁ he₂
       have hteq := hRev.2 t₁ ht₁ t₂ ht₂
         (by first | exact SplitOpState.dropSt.inj hsrc | exact SplitOpState.liftSt.inj hsrc)
         hsym ⟨peb, h, he₁, he₂⟩
       subst hteq; rfl)
    | (have hteq := hRev.1 t₁ ht₁ t₂ ht₂ (SplitOpState.orig.inj hsrc) hsym ⟨peb, h, he₁, he₂⟩
       subst hteq; first | rfl | (exfalso; simp_all))

/-- `splitDropLiftMove` preserves reverse-determinism (`Lemma 4.7`). -/
theorem splitDropLiftMove_isRevDet {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsRevDet) : (splitDropLiftMove T).IsRevDet := by
  intro t₁' ht₁' t₂' ht₂' hdst hsym ⟨peb', h_prev, hr₁, hr₂⟩
  rcases List.mem_flatMap.mp ht₁' with ⟨t₁, ht₁, hsp₁⟩
  rcases List.mem_flatMap.mp ht₂' with ⟨t₂, ht₂, hsp₂⟩
  rcases mem_splitOpTrans_cases T.dir hsp₁ with
    ⟨h1, rfl⟩ | ⟨hd1, hn1, ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩ | ⟨rfl, _, hop1⟩⟩ <;>
  rcases mem_splitOpTrans_cases T.dir hsp₂ with
    ⟨h2, rfl⟩ | ⟨hd2, hn2, ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩ | ⟨rfl, _, hop2⟩⟩ <;>
  try cases hdst
  all_goals
    try rw [splitOp_nop_revEnabled_iff] at hr₁
    try rw [splitOp_nop_revEnabled_iff] at hr₂
    have hteq := hRev t₁ ht₁ t₂ ht₂ (by
      first | exact SplitOpState.orig.inj hdst | exact SplitOpState.dropSt.inj hdst |
        exact SplitOpState.liftSt.inj hdst) hsym ⟨peb', h_prev, hr₁, hr₂⟩
    subst hteq; first | rfl | (exfalso; simp_all)

/-- `splitDropLiftMove` preserves reversibility (`Lemma 4.7`). -/
theorem splitDropLiftMove_isReversible {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsReversible) : (splitDropLiftMove T).IsReversible :=
  ⟨splitDropLiftMove_isDet hRev, splitDropLiftMove_isRevDet hRev.2⟩

private theorem splitOpTrans_chain {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    {u : List α} {c₁ c₂ : PebTransducer.Cfg Q k u.length} {t : PebTrans Q α Γ k} (hs : T.Step u c₁ t c₂) :
    (splitDropLiftMove T).Run u ⟨.orig c₁.state, c₁.peb, c₁.head⟩ ⟨.orig c₂.state, c₂.peb, c₂.head⟩ t.out := by
  rcases hs with ⟨ht, hsrc, hsym, hen, hc2⟩
  have hmem : ∀ x ∈ splitOpTrans T.dir t, x ∈ (splitDropLiftMove T).trans :=
    fun x hx => List.mem_flatMap.mpr ⟨t, ht, hx⟩
  have hrev_t : PebTransducer.revEnabledAt ((t.op.applyFin c₁.peb c₁.head).map Fin.val) c₁.head.val t = true :=
    (PebTransducer.revEnabledAt_iff_exists_enabledAt).mpr ⟨_, hen, by simp⟩
  cases hd : T.dir t.dst with
  | stay => exact .single ⟨hmem (PebTrans.mk (.orig t.src) t.sym t.test t.op t.out (.orig t.dst))
      (by simp [splitOpTrans, hd]), congrArg SplitOpState.orig hsrc, hsym, hen, by simp [splitDropLiftMove, hc2]⟩
  | right | left => cases hop : t.op with
    | nop => exact .single ⟨hmem (PebTrans.mk (.orig t.src) t.sym t.test .nop t.out (.orig t.dst))
        (by simp [splitOpTrans, hd, hop]), congrArg SplitOpState.orig hsrc, hsym,
        by simpa [PebTransducer.enabledAt, hop] using hen, by simp [splitDropLiftMove, hc2, hop]⟩
    | drop i =>
        exact .step (c₂ := ⟨.dropSt t.dst, t.op.applyFin c₁.peb c₁.head, c₁.head⟩)
          ⟨hmem (PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.dropSt t.dst)) (by simp [splitOpTrans, hd, hop]),
            congrArg SplitOpState.orig hsrc, hsym, hen, by simp [splitDropLiftMove, moveHead]⟩
          (.single ⟨hmem (PebTrans.mk (.dropSt t.dst) t.sym
            (.and (t.op.transformTest t.test) t.op.rev.guard) .nop t.out (.orig t.dst))
            (by simp [splitOpTrans, hd, hop]), rfl, hsym, (splitOp_nop_enabled_iff _ _ t).mpr hrev_t,
            by simp [splitDropLiftMove, hc2, PebOp.applyFin]⟩)
    | lift i =>
        exact .step (c₂ := ⟨.liftSt t.dst, t.op.applyFin c₁.peb c₁.head, c₁.head⟩)
          ⟨hmem (PebTrans.mk (.orig t.src) t.sym t.test t.op [] (.liftSt t.dst)) (by simp [splitOpTrans, hd, hop]),
            congrArg SplitOpState.orig hsrc, hsym, hen, by simp [splitDropLiftMove, moveHead]⟩
          (.single ⟨hmem (PebTrans.mk (.liftSt t.dst) t.sym
            (.and (t.op.transformTest t.test) t.op.rev.guard) .nop t.out (.orig t.dst))
            (by simp [splitOpTrans, hd, hop]), rfl, hsym, (splitOp_nop_enabled_iff _ _ t).mpr hrev_t,
            by simp [splitDropLiftMove, hc2, PebOp.applyFin]⟩)

/-- Exact relational equivalence `(splitDropLiftMove T).rel = T.rel` (`Lemma 4.7`). -/
theorem splitDropLiftMove_rel {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hRev : T.IsRevDet) : (splitDropLiftMove T).rel = T.rel := by
  ext ⟨u, v⟩; simp only [PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]; constructor
  · intro hr
    have hgen : ∀ {c₁' c₂' : PebTransducer.Cfg (SplitOpState Q) k u.length} {w},
        (splitDropLiftMove T).Run u c₁' c₂' w → c₂' = (splitDropLiftMove T).acceptCfg u →
        (∀ c₁ : PebTransducer.Cfg Q k u.length,
          c₁' = ⟨.orig c₁.state, c₁.peb, c₁.head⟩ → T.Run u c₁ (T.acceptCfg u) w) ∧
        (∀ (t₁ : PebTrans Q α Γ k) (c₀ : PebTransducer.Cfg Q k u.length), t₁ ∈ T.trans → T.Step u c₀ t₁
          ⟨t₁.dst, t₁.op.applyFin c₀.peb c₀.head, moveHead (T.dir t₁.dst) c₀.head⟩ →
          ((c₁' = ⟨.dropSt t₁.dst, t₁.op.applyFin c₀.peb c₀.head, c₀.head⟩ ∧ ∃ i, t₁.op = .drop i) ∨
           (c₁' = ⟨.liftSt t₁.dst, t₁.op.applyFin c₀.peb c₀.head, c₀.head⟩ ∧ ∃ i, t₁.op = .lift i)) →
          ∃ rest, w = t₁.out ++ rest ∧
            T.Run u ⟨t₁.dst, t₁.op.applyFin c₀.peb c₀.head, moveHead (T.dir t₁.dst) c₀.head⟩ (T.acceptCfg u) rest) := by
      intro c₁' c₂' w hrun; induction hrun with
      | nil _ =>
          intro hc2; refine ⟨fun c₁ hc1 => ?_, fun _ _ _ _ hmid => ?_⟩
          · injection hc1.symm.trans hc2 with hs hp hh; cases c₁
            simp only [splitDropLiftMove, SplitOpState.orig.injEq] at hs; subst hs hp hh; exact .nil _
          · rcases hmid with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h] at hc2; cases hc2)
      | @step c₁' c₂' c₃' t' w' hs' _ ih =>
          intro hc2; obtain ⟨ihOrig, ihMid⟩ := ih hc2
          rcases hs' with ⟨ht', hsrc', hsym', hen', hc2'⟩; rcases List.mem_flatMap.mp ht' with ⟨t, ht, hsp⟩
          refine ⟨fun c₁ hc1 => ?_, fun t₁ c₀ ht₁ hstep₁ hmid => ?_⟩
          · have hst := fun (h1 : c₁.state = t.src) (h2 : readCirc u c₁.head = t.sym)
                (h3 : PebTransducer.enabledAt (c₁.peb.map Fin.val) c₁.head.val t = true) =>
                (⟨ht, h1, h2, h3, rfl⟩ : T.Step u c₁ t _)
            rcases mem_splitOpTrans_cases T.dir hsp with
              ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, i, hop⟩ | ⟨rfl, _⟩ | ⟨rfl, i, hop⟩ | ⟨rfl, _⟩⟩ <;>
              try (rw [hc1] at hsrc'; cases hsrc')
            · exact .step (hst (SplitOpState.orig.inj ((congrArg PebTransducer.Cfg.state hc1).symm.trans hsrc'))
                (by simpa [hc1] using hsym') (by simpa [hc1, PebTransducer.enabledAt] using hen'))
                (ihOrig _ (by rw [hc2', hc1]; rfl))
            all_goals
              have hstepT := hst (SplitOpState.orig.inj ((congrArg PebTransducer.Cfg.state hc1).symm.trans hsrc'))
                (by simpa [hc1] using hsym') (by simpa [hc1, PebTransducer.enabledAt] using hen')
              obtain ⟨rest, rfl, htail⟩ := ihMid t c₁ ht hstepT (by
                first | exact Or.inl ⟨by rw [hc2', hc1]; simp [splitDropLiftMove, moveHead], i, hop⟩
                      | exact Or.inr ⟨by rw [hc2', hc1]; simp [splitDropLiftMove, moveHead], i, hop⟩)
              simpa using PebTransducer.Run.step hstepT htail
          · have hrev_t1 :
                PebTransducer.revEnabledAt ((t₁.op.applyFin c₀.peb c₀.head).map Fin.val) c₀.head.val t₁ = true :=
              (PebTransducer.revEnabledAt_iff_exists_enabledAt).mpr ⟨c₀.peb.map Fin.val, hstep₁.2.2.2.1, by simp⟩
            rcases mem_splitOpTrans_cases T.dir hsp with
              ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
              (rcases hmid with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hsrc' <;> try cases hsrc') <;>
              (rw [hm] at hen' hsym' hc2'; rw [splitOp_nop_enabled_iff] at hen';
               have hteq := hRev t ht t₁ ht₁ (by first | exact (SplitOpState.dropSt.inj hsrc').symm |
                 exact (SplitOpState.liftSt.inj hsrc').symm) (hsym'.symm.trans hstep₁.2.2.1)
                 ⟨_, c₀.head.val, hen', hrev_t1⟩; subst hteq
               exact ⟨w', rfl, ihOrig _ (by rw [hc2']; simp [splitDropLiftMove, PebOp.applyFin])⟩)
    exact (hgen hr rfl).1 (T.initCfg u) rfl
  · intro hr
    have hgen : ∀ {c₁ c₂ : PebTransducer.Cfg Q k u.length} {w}, T.Run u c₁ c₂ w →
        (splitDropLiftMove T).Run u ⟨.orig c₁.state, c₁.peb, c₁.head⟩ ⟨.orig c₂.state, c₂.peb, c₂.head⟩ w := by
      intro c₁ c₂ w hrun; induction hrun with
      | nil _ => exact .nil _ | step hs _ ih => exact (splitOpTrans_chain hs).append ih
    exact hgen hr

/-- Full `Lemma 4.7` bundle for `splitDropLiftMove`. -/
theorem splitDropLiftMove_thm {Q α Γ : Type} {k : ℕ} {T : PebTransducer Q α Γ k}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) :
    (splitDropLiftMove T).IsCanonicalEndpoints ∧ (splitDropLiftMove T).IsStaticPebOps ∧
      (splitDropLiftMove T).IsReversible ∧ (splitDropLiftMove T).rel = T.rel :=
  ⟨splitDropLiftMove_isCanonical hCan, splitDropLiftMove_isStaticPebOps T,
    splitDropLiftMove_isReversible hRev, splitDropLiftMove_rel hRev.2⟩

/-! ## Section 4: General Composition (`Theorem 4.6`, `Claims 4.8–4.11`) -/

/-- Exact pebble count `(n + 1)(m + 1) - 1` for `Theorem 4.6`. -/
def compGenPebs (n m : ℕ) : ℕ := (n + 1) * (m + 1) - 1

/-- Rewrites `compGenPebs` in offset form `m * (n + 1) + n`. -/
theorem compGenPebs_eq (n m : ℕ) : compGenPebs n m = m * (n + 1) + n := by
  have hm : (n + 1) * (m + 1) = m * (n + 1) + (n + 1) := by rw [Nat.mul_comm, Nat.succ_mul]
  dsimp [compGenPebs]; omega

/-- Stack-layout descriptor tracking `k ≤ m` saved `T'` pebbles (`Theorem 4.6`). -/
structure StackDesc (Q : Type) (n m : ℕ) where
  -- Saved `(state, working-stack length)` pairs from bottom (`0`) to top (`depth - 1`).
  levels : List (Q × Fin (n + 1))
  -- Stack depth is bounded by `m`.
  hlen : levels.length ≤ m
  deriving DecidableEq, Repr

namespace StackDesc

/-- Empty descriptor (`0` dropped `T'` pebbles). -/
def empty {Q : Type} {n m : ℕ} : StackDesc Q n m := ⟨[], Nat.zero_le m⟩
/-- Active `T'` pebble count. -/
def depth {Q : Type} {n m : ℕ} (d : StackDesc Q n m) : ℕ := d.levels.length
/-- Total `compGenPebs` slots occupied by the `d.depth` saved blocks. -/
def totalOffset {Q : Type} {n m : ℕ} (d : StackDesc Q n m) : ℕ := (d.levels.map fun p => p.2.val + 1).sum

private theorem list_sum_offset_le {Q : Type} {n : ℕ} :
    ∀ l : List (Q × Fin (n + 1)), (l.map fun p => p.2.val + 1).sum ≤ l.length * (n + 1)
  | [] => by simp
  | p :: rest => by
      have ih := list_sum_offset_le rest; have hlt : p.2.val + 1 ≤ n + 1 := p.2.isLt
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- Upper bound `d.totalOffset + n ≤ compGenPebs n m`. -/
theorem totalOffset_add_le {Q : Type} {n m : ℕ} (d : StackDesc Q n m) : d.totalOffset + n ≤ compGenPebs n m := by
  have h1 : d.totalOffset ≤ m * (n + 1) := (list_sum_offset_le d.levels).trans (Nat.mul_le_mul_right (n + 1) d.hlen)
  rw [compGenPebs_eq]; omega

/-- Pushes a new saved `T'`-pebble block `(q, z)` (`z + 1` slots). -/
def push {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (q : Q) (z : Fin (n + 1)) (hlt : d.depth < m) :
    StackDesc Q n m := ⟨d.levels ++ [(q, z)], by simpa [depth] using Nat.succ_le_of_lt hlt⟩
/-- Pops the topmost saved `T'`-pebble block. -/
def pop {Q : Type} {n m : ℕ} (d : StackDesc Q n m) : StackDesc Q n m :=
  ⟨d.levels.dropLast, by simp; have := d.hlen; omega⟩
/-- Saved `T`-state of the topmost block (`0 < d.depth`). -/
def topState {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) : Q :=
  (d.levels.getLast (List.ne_nil_of_length_pos hpos)).1
/-- Saved `T`-pebble count (`z = y_k - 1`) of the topmost block (`0 < d.depth`). -/
def topZ {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) : Fin (n + 1) :=
  (d.levels.getLast (List.ne_nil_of_length_pos hpos)).2
/-- `totalOffset` after pushing `(q, z)`. -/
theorem totalOffset_push {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (q : Q) (z : Fin (n + 1))
    (hlt : d.depth < m) : (d.push q z hlt).totalOffset = d.totalOffset + z.val + 1 := by
  simp only [totalOffset, push, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega
/-- Pushing then popping recovers `d`. -/
theorem push_pop {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (q : Q) (z : Fin (n + 1))
    (hlt : d.depth < m) : (d.push q z hlt).pop = d := by cases d; simp [pop, push, List.dropLast_append_of_ne_nil]
/-- Popping then pushing the top entry recovers `d`. -/
theorem pop_push {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) :
    d.pop.push (d.topState hpos) (d.topZ hpos)
      (by dsimp only [depth] at hpos; simp [pop, depth]; have := d.hlen; omega) = d := by
  cases d; simp only [pop, push, topState, topZ, mk.injEq]
  exact List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
/-- `totalOffset` in terms of `d.pop`. -/
theorem totalOffset_pop {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) :
    d.totalOffset = d.pop.totalOffset + (d.topZ hpos).val + 1 := by
  have h := congrArg totalOffset (d.pop_push hpos); rw [totalOffset_push] at h; exact h.symm
/-- Starting slot index `d_r` of block `r` in `peb''`. -/
def blockStart {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (r : ℕ) : ℕ :=
  ((d.levels.take r).map fun p => p.2.val + 1).sum
/-- Saved `T`-state `x_r` of block `r` (`r < d.depth`). -/
def blockState {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (r : ℕ) (hr : r < d.depth) : Q := (d.levels[r]'hr).1
/-- Saved `T`-pebble count `z_r` of block `r` (`r < d.depth`). -/
def blockZ {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (r : ℕ) (hr : r < d.depth) : Fin (n + 1) := (d.levels[r]'hr).2
/-- Slot bound `blockStart r + blockZ r + 1 ≤ totalOffset`. -/
theorem blockStart_add_le {Q : Type} {n m : ℕ} (d : StackDesc Q n m) {r : ℕ} (hr : r < d.depth) :
    d.blockStart r + (d.blockZ r hr).val + 1 ≤ d.totalOffset := by
  have hsum : ((d.levels.take (r + 1)).map fun p => p.2.val + 1).sum ≤ d.totalOffset := by
    dsimp only [totalOffset]
    conv_rhs => rw [← List.take_append_drop (r + 1) d.levels, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  simp only [List.take_succ_eq_append_getElem hr, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton] at hsum; dsimp only [blockStart, blockZ]; omega
/-- `blockStart` equals `d.totalOffset` at `r = d.depth`. -/
theorem blockStart_depth {Q : Type} {n m : ℕ} (d : StackDesc Q n m) :
    d.blockStart d.depth = d.totalOffset := by simp [blockStart, totalOffset, depth]
/-- `blockStart` is preserved on prefixes `r ≤ d.depth` after `push`. -/
theorem blockStart_push_le {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (q : Q) (z : Fin (n + 1))
    (hlt : d.depth < m) {r : ℕ} (hr : r ≤ d.depth) : (d.push q z hlt).blockStart r = d.blockStart r := by
  simp only [blockStart, push]; rw [List.take_append_of_le_length hr]
/-- Top block end `blockStart (d.depth - 1) + topZ + 1 = d.totalOffset`. -/
theorem blockStart_top {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) :
    d.blockStart (d.depth - 1) + (d.topZ hpos).val + 1 = d.totalOffset := by
  dsimp only [depth] at hpos
  have h1 : d.levels.take (d.levels.length - 1) ++ [d.levels.getLast (List.ne_nil_of_length_pos hpos)] =
      d.levels := by rw [← List.dropLast_eq_take]; exact List.dropLast_append_getLast (List.ne_nil_of_length_pos hpos)
  have hsum := congrArg (fun l : List (Q × Fin (n + 1)) => (l.map fun p => p.2.val + 1).sum) h1
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hsum; exact hsum
/-- Position index in `peb''` storing the saved head of block `r` (`0 ≤ r < d.depth`). -/
def pebPos {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (r : ℕ) : ℕ :=
  ((d.levels.take (r + 1)).map fun p => p.2.val + 1).sum - 1
/-- `pebPos r = d.blockStart r + (d.blockZ r hr).val`. -/
theorem pebPos_eq_blockStart {Q : Type} {n m : ℕ} (d : StackDesc Q n m) {r : ℕ} (hr : r < d.depth) :
    d.pebPos r = d.blockStart r + (d.blockZ r hr).val := by
  simp only [pebPos, blockStart, blockZ, List.take_succ_eq_append_getElem hr, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]; omega
/-- `pebPos r < d.totalOffset` for `r < d.depth`. -/
theorem pebPos_lt_totalOffset {Q : Type} {n m : ℕ} (d : StackDesc Q n m) {r : ℕ} (hr : r < d.depth) :
    d.pebPos r < d.totalOffset := by have := d.blockStart_add_le hr; rw [d.pebPos_eq_blockStart hr]; omega
/-- Top pebble index equals `d.totalOffset - 1`. -/
theorem pebPos_top {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth) :
    d.pebPos (d.depth - 1) = d.totalOffset - 1 := by
  dsimp only [depth] at hpos; simp only [pebPos, totalOffset, depth, Nat.sub_add_cancel hpos, List.take_length]
private def allListsUpTo {α : Type} (elems : List α) : (k : ℕ) → List { l : List α // l.length ≤ k }
  | 0 => [⟨[], Nat.le_refl 0⟩]
  | k + 1 => (allListsUpTo elems k).map (fun x => ⟨x.1, Nat.le_succ_of_le x.2⟩) ++
      (allListsUpTo elems k).flatMap fun x => elems.map fun a => ⟨x.1 ++ [a], by simpa using Nat.succ_le_succ x.2⟩
private theorem mem_allListsUpTo {α : Type} (elems : List α) :
    ∀ (k : ℕ) (l : List α) (hl : l.length ≤ k), (∀ a ∈ l, a ∈ elems) → ⟨l, hl⟩ ∈ allListsUpTo elems k
  | 0, [], _, _ => by simp [allListsUpTo]
  | 0, _ :: _, hl, _ => by simp at hl
  | k + 1, l, hl, ha => by
      by_cases hle : l.length ≤ k
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨l, hle⟩, mem_allListsUpTo elems k l hle ha, rfl⟩)
      · have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdl : l.dropLast.length ≤ k := by simp; omega
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨l.dropLast, hdl⟩,
          mem_allListsUpTo elems k l.dropLast hdl (fun a h => ha a (List.mem_of_mem_dropLast h)),
          List.mem_map.mpr ⟨l.getLast hne, ha _ (List.getLast_mem hne),
            Subtype.ext (List.dropLast_append_getLast hne)⟩⟩)
/-- Computable enumeration of all `StackDesc Q n m` whose `Q`-entries belong to `qList`. -/
def allDescs {Q : Type} (qList : List Q) (n m : ℕ) : List (StackDesc Q n m) :=
  (allListsUpTo (qList.product (List.finRange (n + 1))) m).map fun x => ⟨x.1, x.2⟩
/-- Membership completeness of `allDescs`. -/
theorem mem_allDescs {Q : Type} {qList : List Q} {n m : ℕ} (d : StackDesc Q n m)
    (hq : ∀ p ∈ d.levels, p.1 ∈ qList) : d ∈ allDescs qList n m :=
  List.mem_map.mpr ⟨⟨d.levels, d.hlen⟩, mem_allListsUpTo _ m d.levels d.hlen
    (fun p hp => List.mem_product.mpr ⟨hq p hp, List.mem_finRange _⟩), rfl⟩
private def stackDescToFun {Q : Type} {n m : ℕ} (d : StackDesc Q n m) :
    Fin m → Option (Q × Fin (n + 1)) := fun i => d.levels[i.val]?
private theorem stackDescToFun_inj {Q : Type} {n m : ℕ} :
    Function.Injective (stackDescToFun (Q := Q) (n := n) (m := m)) := by
  rintro ⟨l₁, h1⟩ ⟨l₂, h2⟩ h; congr 1; apply List.ext_getElem?; intro j
  by_cases hj : j < m <;> [exact congrFun h ⟨j, hj⟩; rw [List.getElem?_eq_none (by omega),
    List.getElem?_eq_none (by omega)]]
/-- Polynomial upper bound `(|Q| * (n + 1) + 1) ^ m` on `|StackDesc Q n m|` (`Claim 4.8`). -/
theorem card_stackDesc_le (Q : Type) [Fintype Q] (n m : ℕ) :
    @Fintype.card (StackDesc Q n m) (Fintype.ofInjective stackDescToFun stackDescToFun_inj) ≤
      (Fintype.card Q * (n + 1) + 1) ^ m :=
  (@Fintype.card_le_of_injective _ _ (Fintype.ofInjective _ stackDescToFun_inj) _
    stackDescToFun stackDescToFun_inj).trans_eq (by simp [Fintype.card_option, Fintype.card_prod])
end StackDesc

/-- Guard asserting `lo ≤ peb.length ≤ hi` whenever `peb.length ≤ M`. -/
def pebRangeTest (lo hi M : ℕ) (h : lo ≤ M) : PebTest M :=
  .and (match lo with | 0 => .tt | lo' + 1 => .pebEq ⟨lo', by omega⟩ ⟨lo', by omega⟩)
    (if hlt : hi < M then .not (.pebEq ⟨hi, hlt⟩ ⟨hi, hlt⟩) else .tt)

/-- Soundness and completeness of `pebRangeTest`. -/
theorem pebRangeTest_sat {lo hi M : ℕ} (h : lo ≤ M) (peb : List ℕ) (hd : ℕ) (hle : peb.length ≤ M) :
    (pebRangeTest lo hi M h).sat peb hd = true ↔ lo ≤ peb.length ∧ peb.length ≤ hi := by
  dsimp only [pebRangeTest]; rw [PebTest.sat_and, Bool.and_eq_true]
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ <;>
    first | (cases lo <;> [omega; (simp only [PebTest.sat_pebEq_self, decide_eq_true_eq] at h1; omega)])
          | (cases lo <;> [rfl; (simp only [PebTest.sat_pebEq_self, decide_eq_true_eq]; omega)])
          | (split_ifs at h2 with hlt <;> [
              (simp only [PebTest.sat_not, PebTest.sat_pebEq_self, Bool.not_eq_true',
                decide_eq_false_iff_not] at h2; omega); omega])
          | (split_ifs with hlt <;> [
              (simp only [PebTest.sat_not, PebTest.sat_pebEq_self, Bool.not_eq_true',
                decide_eq_false_iff_not]; omega); rfl])

/-- Exact stack-length guard `peb.length = N` whenever `peb.length ≤ M`. -/
abbrev exactStackLenTest (N M : ℕ) (h : N ≤ M) : PebTest M := pebRangeTest N N M h

/-- Soundness and completeness of `exactStackLenTest`. -/
theorem exactStackLenTest_sat {N M : ℕ} (h : N ≤ M) (peb : List ℕ) (hd : ℕ) (hle : peb.length ≤ M) :
    (exactStackLenTest N M h).sat peb hd = true ↔ peb.length = N := by
  rw [exactStackLenTest, pebRangeTest_sat h peb hd hle]; omega

/-- Conjunction asserting `peb''[d₁ + i] = peb''[d₂ + i]` for `i < z` (`Claim 4.8`). -/
def pebEqPrefixTest (d₁ d₂ z M : ℕ) (h₁ : d₁ + z ≤ M) (h₂ : d₂ + z ≤ M) : PebTest M :=
  PebTest.andList ((List.finRange z).map fun i => .pebEq ⟨d₁ + i.val, by omega⟩ ⟨d₂ + i.val, by omega⟩)

/-- Soundness and completeness of `pebEqPrefixTest`. -/
theorem pebEqPrefixTest_sat {d₁ d₂ z M : ℕ} (h₁ : d₁ + z ≤ M) (h₂ : d₂ + z ≤ M)
    (peb'' : List ℕ) (hd : ℕ) (hl1 : d₁ + z ≤ peb''.length) (hl2 : d₂ + z ≤ peb''.length) :
    (pebEqPrefixTest d₁ d₂ z M h₁ h₂).sat peb'' hd = true ↔
      ∀ i (hi : i < z), peb''[d₁ + i]'(by omega) = peb''[d₂ + i]'(by omega) := by
  simp only [pebEqPrefixTest, PebTest.sat_andList, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun h i hi => ?_, fun h x hx => ?_⟩
  · simpa [PebTest.sat, show d₁ + i < peb''.length ∧ d₂ + i < peb''.length by omega] using h _ ⟨⟨i, hi⟩, rfl⟩
  · rcases hx with ⟨i, rfl⟩
    simpa [PebTest.sat, show d₁ + i.val < peb''.length ∧ d₂ + i.val < peb''.length by omega] using h i.val i.isLt

/-- Shifts `φ : PebTest n` to offset `d` inside `PebTest M`. -/
def shiftTestAt (d : ℕ) {n M : ℕ} (hd : d + n ≤ M) : PebTest n → PebTest M
  | .tt => .tt | .ff => .ff | .headEq i => .headEq ⟨d + i.val, by omega⟩
  | .pebEq i j => .pebEq ⟨d + i.val, by omega⟩ ⟨d + j.val, by omega⟩
  | .not φ => .not (shiftTestAt d hd φ) | .and φ₁ φ₂ => .and (shiftTestAt d hd φ₁) (shiftTestAt d hd φ₂)

/-- `shiftTestAt` preserves test satisfaction on `peb''.drop d`. -/
theorem shiftTestAt_sat {d n M : ℕ} (hd : d + n ≤ M) (peb'' : List ℕ) (hd_pos : ℕ)
    (hlen : d ≤ peb''.length) (φ : PebTest n) :
    (shiftTestAt d hd φ).sat peb'' hd_pos = φ.sat (peb''.drop d) hd_pos := by
  induction φ with
  | tt => rfl | ff => rfl | not _ ih => simp [shiftTestAt, ih] | and _ _ ih₁ ih₂ => simp [shiftTestAt, ih₁, ih₂]
  | headEq i =>
      simp only [shiftTestAt, PebTest.sat, List.length_drop]; by_cases hi : i.val < peb''.length - d
      · simp [hi, show d + i.val < peb''.length by omega, List.getElem_drop]
      · simp [hi, show ¬(d + i.val < peb''.length) by omega]
  | pebEq i j =>
      simp only [shiftTestAt, PebTest.sat, List.length_drop]
      by_cases hij : i.val < peb''.length - d ∧ j.val < peb''.length - d
      · simp [hij, show d + i.val < peb''.length ∧ d + j.val < peb''.length by omega, List.getElem_drop]
      · simp [hij, show ¬(d + i.val < peb''.length ∧ d + j.val < peb''.length) by omega]

/-- Shifts `op : PebOp n` to offset `d` inside `PebOp M`. -/
def shiftOpAt (d : ℕ) {n M : ℕ} (hd : d + n ≤ M) : PebOp n → PebOp M
  | .nop => .nop | .drop i => .drop ⟨d + i.val, by omega⟩ | .lift i => .lift ⟨d + i.val, by omega⟩
/-- `shiftOpAt` commutes with `PebOp.rev`. -/
theorem shiftOpAt_rev {d n M : ℕ} (hd : d + n ≤ M) (op : PebOp n) :
    (shiftOpAt d hd op).rev = shiftOpAt d hd op.rev := by cases op <;> rfl
/-- `shiftOpAt` preserves `enabled` on `peb''.drop d`. -/
theorem shiftOpAt_enabled_iff {d n M : ℕ} (hd : d + n ≤ M) (peb'' : List ℕ) (hd_pos : ℕ)
    (hlen : d ≤ peb''.length) (op : PebOp n) :
    (shiftOpAt d hd op).enabled peb'' hd_pos = op.enabled (peb''.drop d) hd_pos := by
  cases op with
  | nop => rfl
  | drop i => simp only [shiftOpAt, PebOp.enabled, List.length_drop]; congr 1; exact propext (by omega)
  | lift i =>
      simp only [shiftOpAt, PebOp.enabled, List.length_drop]; by_cases hi : i.val < peb''.length - d
      · simp only [hi, show d + i.val < peb''.length by omega, ↓reduceDIte, List.getElem_drop]
        congr 1; exact propext (by omega)
      · simp [hi, show ¬(d + i.val < peb''.length) by omega]

/-- `shiftOpAt` commutes with `apply` modulo `drop d`. -/
theorem shiftOpAt_apply_drop {d n M : ℕ} (hd : d + n ≤ M) (peb'' : List ℕ) (hd_pos : ℕ)
    (hlen : d ≤ peb''.length) (op : PebOp n) (hen : op.enabled (peb''.drop d) hd_pos = true) :
    ((shiftOpAt d hd op).apply peb'' hd_pos).drop d = op.apply (peb''.drop d) hd_pos := by
  cases op with
  | nop => rfl
  | drop i => simp only [shiftOpAt, PebOp.apply]; rw [List.drop_append_of_le_length hlen]
  | lift i =>
      simp only [PebOp.enabled, List.length_drop] at hen; split_ifs at hen with hi
      simp only [shiftOpAt, PebOp.apply]
      conv_lhs => rw [← List.take_append_drop d peb'', List.dropLast_append_of_ne_nil
        (List.ne_nil_of_length_pos (by simp; omega))]
      rw [List.drop_append_of_le_length (le_of_eq (List.length_take_of_le hlen).symm)]; simp

/-- Prefix `peb''.take d` is untouched by `shiftOpAt d hd op`. -/
theorem shiftOpAt_apply_take {d n M : ℕ} (hd : d + n ≤ M) (peb'' : List ℕ) (hd_pos : ℕ)
    (hlen : d ≤ peb''.length) (op : PebOp n) (hen : op.enabled (peb''.drop d) hd_pos = true) :
    ((shiftOpAt d hd op).apply peb'' hd_pos).take d = peb''.take d := by
  cases op with
  | nop => rfl
  | drop i => simp only [shiftOpAt, PebOp.apply]; rw [List.take_append_of_le_length hlen]
  | lift i =>
      simp only [PebOp.enabled, List.length_drop] at hen; split_ifs at hen with hi
      simp only [shiftOpAt, PebOp.apply]
      conv_lhs => rw [← List.take_append_drop d peb'', List.dropLast_append_of_ne_nil
        (List.ne_nil_of_length_pos (by simp; omega))]
      rw [List.take_append_of_le_length (le_of_eq (List.length_take_of_le hlen).symm), List.take_take, Nat.min_self]

private def findPos {α : Type} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0 | y :: ys, x => if y = x then 0 else findPos ys x + 1
private theorem findPos_lt_length {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → findPos xs x < xs.length
  | _ :: _, _, hx => by
      simp only [findPos, List.length_cons]; split_ifs with h
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (findPos_lt_length ((List.mem_cons.mp hx).resolve_left (Ne.symm h)))
private theorem findPos_getElem_of_lt {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α) (hlt : findPos xs x < xs.length), xs[findPos xs x]'hlt = x
  | _ :: ys, x, hlt => by
      dsimp only [findPos] at hlt ⊢; split_ifs at hlt ⊢ with h
      · exact h
      · exact findPos_getElem_of_lt ys x (Nat.lt_of_succ_lt_succ hlt)
private theorem findPos_eq_iff {α : Type} [DecidableEq α] {xs : List α} {x y : α} (hx : x ∈ xs) :
    findPos xs y = findPos xs x ↔ y = x := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have h1 := findPos_getElem_of_lt xs y (h ▸ findPos_lt_length hx)
  have h2 := findPos_getElem_of_lt xs x (findPos_lt_length hx)
  exact h1.symm.trans (Eq.trans (by congr 1) h2)

/-- Translates `ψ : PebTest m` into `PebTest (compGenPebs n m)` relative to `(d, q)` (`Claim 4.8`). -/
def mapTest {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q) : PebTest m → PebTest (compGenPebs n m)
  | .tt => .tt | .ff => .ff
  | .headEq i => if hi : i.val < d.depth then if _hq : d.blockState i.val hi = q then
      let z := (d.blockZ i.val hi).val; let st := d.blockStart i.val
      have hst : st + z < compGenPebs n m :=
        Nat.lt_of_lt_of_le (d.blockStart_add_le hi) (Nat.le_trans (by omega) d.totalOffset_add_le)
      have hdz : d.totalOffset + z ≤ compGenPebs n m :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ (d.blockZ i.val hi).isLt) _) d.totalOffset_add_le
      .and (exactStackLenTest (d.totalOffset + z) (compGenPebs n m) hdz)
        (.and (pebEqPrefixTest d.totalOffset st z (compGenPebs n m) hdz (by omega)) (.headEq ⟨st + z, hst⟩))
    else .ff else .ff
  | .pebEq i j => if hi : i.val < d.depth then if hj : j.val < d.depth then
      if _hs : d.blockState i.val hi = d.blockState j.val hj then
        if _hz : d.blockZ i.val hi = d.blockZ j.val hj then
          let len := (d.blockZ i.val hi).val + 1
          have h1 : d.blockStart i.val + len ≤ compGenPebs n m :=
            (d.blockStart_add_le hi).trans (Nat.le_trans (by omega) d.totalOffset_add_le)
          have h2 : d.blockStart j.val + len ≤ compGenPebs n m := by
            have := d.blockStart_add_le hj; rw [← _hz] at this
            exact this.trans (Nat.le_trans (by omega) d.totalOffset_add_le)
          pebEqPrefixTest (d.blockStart i.val) (d.blockStart j.val) len (compGenPebs n m) h1 h2
        else .ff else .ff else .ff else .ff
  | .not ψ => .not (mapTest d q ψ) | .and ψ₁ ψ₂ => .and (mapTest d q ψ₁) (mapTest d q ψ₂)

private def blockEntry {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (peb'' : List ℕ)
    (hlen : d.totalOffset ≤ peb''.length) (r : Fin d.depth) : Q × List ℕ :=
  (d.blockState r.val r.isLt, (List.finRange ((d.blockZ r.val r.isLt).val + 1)).map fun ℓ =>
    peb''[d.blockStart r.val + ℓ.val]'(by have := d.blockStart_add_le r.isLt; have := ℓ.isLt; omega))

/-- Canonical equivalence-class pebble list extracted from `peb''` for `T'` (`Claim 4.8`). -/
def encPebSyn {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (peb'' : List ℕ)
    (hlen : d.totalOffset ≤ peb''.length) : List ℕ :=
  let entries := (List.finRange d.depth).map (blockEntry d peb'' hlen)
  (List.finRange d.depth).map fun r => findPos entries (blockEntry d peb'' hlen r)

/-- Canonical equivalence-class head position extracted from `peb''` for `T'` (`Claim 4.8`). -/
def encHeadSyn {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q) (peb'' : List ℕ)
    (hd : ℕ) (hlen : d.totalOffset ≤ peb''.length) : ℕ :=
  findPos ((List.finRange d.depth).map (blockEntry d peb'' hlen)) (q, peb''.drop d.totalOffset ++ [hd])

/-- Length of `encPebSyn` equals `d.depth`. -/
@[simp] theorem encPebSyn_length {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m)
    (peb'' : List ℕ) (hlen : d.totalOffset ≤ peb''.length) : (encPebSyn d peb'' hlen).length = d.depth := by
  simp [encPebSyn]

private theorem headPair_eq_blockEntry_iff {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (q : Q)
    (peb'' : List ℕ) (hd : ℕ) (h1 : d.totalOffset ≤ peb''.length) {i : ℕ} (hi : i < d.depth) :
    (q, peb''.drop d.totalOffset ++ [hd]) = blockEntry d peb'' h1 ⟨i, hi⟩ ↔
      d.blockState i hi = q ∧ ∃ (hlen : peb''.length = d.totalOffset + (d.blockZ i hi).val),
      (∀ ℓ (hℓ : ℓ < (d.blockZ i hi).val), peb''[d.totalOffset + ℓ]'(by omega) =
        peb''[d.blockStart i + ℓ]'(by have := d.blockStart_add_le hi; omega)) ∧
      peb''[d.blockStart i + (d.blockZ i hi).val]'(by have := d.blockStart_add_le hi; omega) = hd := by
  have hl2 := d.blockStart_add_le hi; refine ⟨fun hpair => ?_, fun ⟨hq, hlen, hpref, hhd⟩ => ?_⟩
  · obtain ⟨hq', hlst⟩ := Prod.ext_iff.mp hpair
    have hlen : peb''.length = d.totalOffset + (d.blockZ i hi).val := by
      have := congrArg List.length hlst; simp [blockEntry] at this; omega
    have hdrop : (peb''.drop d.totalOffset).length = (d.blockZ i hi).val := by simp [hlen]
    refine ⟨hq'.symm, hlen, fun ℓ hℓ => ?_, ?_⟩
    · have hg := congrArg (fun l => l[ℓ]?) hlst
      rw [List.getElem?_eq_getElem (by simp [hdrop]; omega),
        List.getElem?_eq_getElem (by simp [blockEntry]; omega)] at hg
      have hv := Option.some.inj hg; rw [List.getElem_append_left (by simp [hdrop]; omega), List.getElem_drop] at hv
      simpa [blockEntry] using hv
    · have hg := congrArg (fun l => l[(d.blockZ i hi).val]?) hlst
      rw [List.getElem?_append_right (by rw [hdrop]), hdrop, Nat.sub_self, List.getElem?_singleton,
        List.getElem?_eq_getElem (by simp [blockEntry])] at hg
      simpa [blockEntry] using (Option.some.inj hg).symm
  · refine Prod.ext hq.symm (List.ext_getElem (by simp [blockEntry]; omega) fun ℓ hℓ _ => ?_)
    have hdrop : (peb''.drop d.totalOffset).length = (d.blockZ i hi).val := by simp [hlen]
    simp only [blockEntry, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases hltz : ℓ < (d.blockZ i hi).val
    · rw [List.getElem_append_left (by simp [hdrop]; omega), List.getElem_drop]; exact hpref ℓ hltz
    · simp only [List.length_append, hdrop, List.length_singleton] at hℓ
      have hℓz : ℓ = (d.blockZ i hi).val := by omega
      rw [List.getElem_append_right (by rw [hdrop]; exact Nat.le_of_eq hℓz.symm)]
      simp only [hdrop, hℓz, Nat.sub_self, List.getElem_singleton]; exact hhd.symm

private theorem blockEntry_eq_iff {Q : Type} {n m : ℕ} (d : StackDesc Q n m) (peb'' : List ℕ)
    (h1 : d.totalOffset ≤ peb''.length) {i j : ℕ} (hi : i < d.depth) (hj : j < d.depth) :
    blockEntry d peb'' h1 ⟨i, hi⟩ = blockEntry d peb'' h1 ⟨j, hj⟩ ↔
      ∃ (_ : d.blockState i hi = d.blockState j hj) (hz : d.blockZ i hi = d.blockZ j hj),
        ∀ ℓ (hℓ : ℓ < (d.blockZ i hi).val + 1), peb''[d.blockStart i + ℓ]'(by
          have := d.blockStart_add_le hi; omega) = peb''[d.blockStart j + ℓ]'(by
          have := d.blockStart_add_le hj; rw [← hz] at this; omega) := by
  refine ⟨fun hpair => ?_, fun ⟨hs, hz, hpref⟩ => ?_⟩
  · obtain ⟨hq1, hq2⟩ := Prod.ext_iff.mp hpair
    have hlen := congrArg List.length hq2; simp only [blockEntry, List.length_map, List.length_finRange] at hlen
    have hz : d.blockZ i hi = d.blockZ j hj := Fin.ext (by omega)
    refine ⟨hq1, hz, fun ℓ hℓ => ?_⟩
    have hg := congrArg (fun l => l[ℓ]?) hq2
    rw [List.getElem?_eq_getElem (by simp [blockEntry]; omega),
      List.getElem?_eq_getElem (by simp [blockEntry, ← hz]; omega)] at hg
    simpa [blockEntry] using Option.some.inj hg
  · refine Prod.ext hs (List.ext_getElem (by simp [blockEntry, hz]) fun ℓ hℓ _ => ?_)
    simp only [blockEntry, List.length_map, List.length_finRange] at hℓ; simpa [blockEntry, hz] using hpref ℓ hℓ

/-- Exact equivalence (`Claim 4.8 (2)`) between `mapTest d q ψ` and `ψ` on `(encPebSyn, encHeadSyn)`. -/
theorem mapTest_sat_iff {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q)
    (peb'' : List ℕ) (hd : ℕ) (h1 : d.totalOffset ≤ peb''.length)
    (hle : peb''.length ≤ compGenPebs n m) (ψ : PebTest m) :
    (mapTest d q ψ).sat peb'' hd = ψ.sat (encPebSyn d peb'' h1) (encHeadSyn d q peb'' hd h1) := by
  let entries := (List.finRange d.depth).map (blockEntry d peb'' h1)
  have hmem : ∀ r : Fin d.depth, blockEntry d peb'' h1 r ∈ entries :=
    fun r => List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
  have hget : ∀ (i : ℕ) (hi : i < d.depth),
      (encPebSyn d peb'' h1)[i]'(by simp [hi]) = findPos entries (blockEntry d peb'' h1 ⟨i, hi⟩) :=
    fun i hi => by simp [encPebSyn, entries]
  induction ψ with
  | tt => rfl | ff => rfl | not _ ih => simp [mapTest, ih] | and _ _ ih₁ ih₂ => simp [mapTest, ih₁, ih₂]
  | headEq i =>
      dsimp only [mapTest]; apply Bool.eq_iff_iff.mpr; by_cases hi : i.val < d.depth
      · have heq : (PebTest.headEq i).sat (encPebSyn d peb'' h1) (encHeadSyn d q peb'' hd h1) = true ↔
            (q, peb''.drop d.totalOffset ++ [hd]) = blockEntry d peb'' h1 ⟨i.val, hi⟩ := by
          simp only [PebTest.sat, encPebSyn_length, hi, ↓reduceDIte, decide_eq_true_eq, hget i.val hi, encHeadSyn]
          exact findPos_eq_iff (hmem ⟨i.val, hi⟩)
        rw [heq, headPair_eq_blockEntry_iff]; by_cases hq : d.blockState i.val hi = q
        · have hl2 := d.blockStart_add_le hi
          have hltp : d.blockStart i.val + (d.blockZ i.val hi).val < peb''.length := by omega
          have hltm : d.blockStart i.val + (d.blockZ i.val hi).val < compGenPebs n m :=
            Nat.lt_of_lt_of_le hl2 (Nat.le_trans (by omega) d.totalOffset_add_le)
          split_ifs
          rw [PebTest.sat_and, Bool.and_eq_true, PebTest.sat_and, Bool.and_eq_true, exactStackLenTest_sat _ _ _ hle]
          refine ⟨fun ⟨hl, hp, hh⟩ => ?_, fun ⟨_, hl, hp, hh⟩ => ?_⟩
          · rw [pebEqPrefixTest_sat _ _ peb'' hd (by omega) (by omega)] at hp
            exact ⟨hq, hl, hp, by simpa [PebTest.sat, hltp, hltm, eq_comm] using hh⟩
          · refine ⟨hl, ?_, by simpa [PebTest.sat, hltp, hltm, eq_comm] using hh⟩
            rw [pebEqPrefixTest_sat _ _ peb'' hd (by omega) (by omega)]; exact hp
        · simp [PebTest.sat, hi, hq]
      · simp [PebTest.sat, hi]
  | pebEq i j =>
      dsimp only [mapTest]; apply Bool.eq_iff_iff.mpr; by_cases hi : i.val < d.depth <;> by_cases hj : j.val < d.depth
      · have heq : (PebTest.pebEq i j).sat (encPebSyn d peb'' h1) (encHeadSyn d q peb'' hd h1) = true ↔
            blockEntry d peb'' h1 ⟨i.val, hi⟩ = blockEntry d peb'' h1 ⟨j.val, hj⟩ := by
          simp only [PebTest.sat, encPebSyn_length, hi, hj, and_self, ↓reduceDIte, decide_eq_true_eq,
            hget i.val hi, hget j.val hj]; exact findPos_eq_iff (hmem ⟨j.val, hj⟩)
        rw [heq, blockEntry_eq_iff]; by_cases hs : d.blockState i.val hi = d.blockState j.val hj
        · by_cases hz : d.blockZ i.val hi = d.blockZ j.val hj
          · have hl1 := d.blockStart_add_le hi; have hl2 := d.blockStart_add_le hj; rw [← hz] at hl2
            split_ifs; rw [pebEqPrefixTest_sat _ _ peb'' hd (by omega) (by omega)]
            exact ⟨fun h => ⟨hs, hz, h⟩, fun ⟨_, _, h⟩ => h⟩
          · simp [PebTest.sat, hi, hj, hs, hz]
        · simp [PebTest.sat, hi, hj, hs]
      all_goals simp [PebTest.sat, hi, hj]

/-- Combined guard `ξ̄(d, q, φ, ψ)` verifying `T` in `[d_k, d_k + n]` with `φ` and `T'` with `ψ`. -/
def xiBar {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q)
    (φ : PebTest n) (ψ : PebTest m) : PebTest (compGenPebs n m) :=
  .and (pebRangeTest d.totalOffset (d.totalOffset + n) (compGenPebs n m)
      (Nat.le_trans (by omega) d.totalOffset_add_le))
    (.and (shiftTestAt d.totalOffset d.totalOffset_add_le φ) (mapTest d q ψ))

/-- Satisfaction characterization of `xiBar d q φ ψ`. -/
theorem xiBar_sat {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q)
    (φ : PebTest n) (ψ : PebTest m) (peb'' : List ℕ) (hd : ℕ) (hle : peb''.length ≤ compGenPebs n m) :
    (xiBar d q φ ψ).sat peb'' hd = true ↔
      ∃ (h1 : d.totalOffset ≤ peb''.length), peb''.length ≤ d.totalOffset + n ∧
        φ.sat (peb''.drop d.totalOffset) hd = true ∧
        ψ.sat (encPebSyn d peb'' h1) (encHeadSyn d q peb'' hd h1) = true := by
  simp only [xiBar, PebTest.sat_and, Bool.and_eq_true, pebRangeTest_sat _ peb'' hd hle]
  exact ⟨fun ⟨⟨h1, h2⟩, hφ, hψ⟩ => ⟨h1, h2, by rwa [← shiftTestAt_sat d.totalOffset_add_le peb'' hd h1],
    by rwa [← mapTest_sat_iff d q peb'' hd h1 hle]⟩, fun ⟨h1, h2, hφ, hψ⟩ => ⟨⟨h1, h2⟩,
    by rwa [shiftTestAt_sat d.totalOffset_add_le peb'' hd h1],
    by rwa [mapTest_sat_iff d q peb'' hd h1 hle]⟩⟩

/-- Simulation walk direction (`fwd` or `bwd`) during `T'` transitions (`Theorem 4.6`). -/
inductive GenSimDir
  -- Simulating `T` forward (`T'` moves right).
  | fwd
  -- Simulating `T` backward (`T'` moves left).
  | bwd
  deriving DecidableEq, Repr

private def genSimDirEquivBool : GenSimDir ≃ Bool where
  toFun | .fwd => true | .bwd => false
  invFun | true => .fwd | false => .bwd
  left_inv g := by cases g <;> rfl
  right_inv b := by cases b <;> rfl

/-- Control state of `compGenPT` (`Theorem 4.6`). -/
inductive CompGenState (Q Q' : Type) (n m : ℕ)
  -- Synchronized at `T`-state `q`, `T'`-state `q'`, and descriptor `desc`.
  | sync (q : Q) (q' : Q') (desc : StackDesc Q n m)
  -- Simulating `T` forward or backward toward `q'` under `desc`.
  | sim (q : Q) (dir : GenSimDir) (q' : Q') (desc : StackDesc Q n m)
  -- Copying `T`'s `z` pebbles and head while simulating `T'.drop` (`step ≤ z`).
  | dropWait (q : Q) (q' : Q') (desc : StackDesc Q n m) (z step : Fin (n + 1))
  -- Lifting `rem` working `T` pebbles and saved head while simulating `T'.lift` (`rem ≤ z`).
  | liftWait (q : Q) (q' : Q') (desc : StackDesc Q n m) (rem : Fin (n + 1))
  -- Stationary handoff state after lifting the last saved pebble of `desc`.
  | liftDone (q : Q) (q' : Q') (desc : StackDesc Q n m)
  deriving DecidableEq, Repr

private def compGenStateEquiv (Q Q' : Type) (n m : ℕ) : CompGenState Q Q' n m ≃
    (Q × Q' × StackDesc Q n m) ⊕ (Q × GenSimDir × Q' × StackDesc Q n m) ⊕
    (Q × Q' × StackDesc Q n m × Fin (n + 1) × Fin (n + 1)) ⊕
    (Q × Q' × StackDesc Q n m × Fin (n + 1)) ⊕ (Q × Q' × StackDesc Q n m) where
  toFun
    | .sync q q' d => .inl (q, q', d) | .sim q g q' d => .inr (.inl (q, g, q', d))
    | .dropWait q q' d z s => .inr (.inr (.inl (q, q', d, z, s)))
    | .liftWait q q' d r => .inr (.inr (.inr (.inl (q, q', d, r))))
    | .liftDone q q' d => .inr (.inr (.inr (.inr (q, q', d))))
  invFun
    | .inl (q, q', d) => .sync q q' d | .inr (.inl (q, g, q', d)) => .sim q g q' d
    | .inr (.inr (.inl (q, q', d, z, s))) => .dropWait q q' d z s
    | .inr (.inr (.inr (.inl (q, q', d, r)))) => .liftWait q q' d r
    | .inr (.inr (.inr (.inr (q, q', d)))) => .liftDone q q' d
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Polynomial bound `|Q| * |Q'| * ((n + 1)^2 + n + 5) * (|Q| * (n + 1) + 1)^m` on
`|CompGenState Q Q' n m|` (`Theorem 4.6`). -/
theorem card_compGenState_le (Q Q' : Type) [Fintype Q] [Fintype Q'] (n m : ℕ) :
    @Fintype.card (CompGenState Q Q' n m)
        (let _ := Fintype.ofInjective (StackDesc.stackDescToFun (Q := Q) (n := n) (m := m))
          StackDesc.stackDescToFun_inj
        let _ := Fintype.ofEquiv Bool genSimDirEquivBool.symm
        Fintype.ofEquiv _ (compGenStateEquiv Q Q' n m).symm) ≤
      Fintype.card Q * Fintype.card Q' * ((n + 1) ^ 2 + n + 5) * (Fintype.card Q * (n + 1) + 1) ^ m := by
  let instSD := Fintype.ofInjective (StackDesc.stackDescToFun (Q := Q) (n := n) (m := m))
    StackDesc.stackDescToFun_inj
  let instG := Fintype.ofEquiv Bool genSimDirEquivBool.symm
  let instCG := Fintype.ofEquiv _ (compGenStateEquiv Q Q' n m).symm
  have hg : @Fintype.card GenSimDir instG = 2 := by
    rw [@Fintype.card_congr _ _ instG _ genSimDirEquivBool]; exact Fintype.card_bool
  have hcard : @Fintype.card (CompGenState Q Q' n m) instCG =
      Fintype.card Q * Fintype.card Q' * ((n + 1) ^ 2 + n + 5) * @Fintype.card (StackDesc Q n m) instSD := by
    rw [Fintype.card_congr (compGenStateEquiv Q Q' n m)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hg]
    set A := Fintype.card Q; set B := Fintype.card Q'; set D := @Fintype.card (StackDesc Q n m) instSD
    rw [show (n + 1) ^ 2 + n + 5 = 1 + (2 + ((n + 1) * (n + 1) + ((n + 1) + 1))) by rw [Nat.pow_two]; omega]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; ac_rfl
  rw [hcard]; exact Nat.mul_le_mul_left _ (StackDesc.card_stackDesc_le Q n m)

/-- Circular symbol sweep transitions (`out = []`) for `syms : List (Option α)`. -/
def headSweepTrans {Q α Γ : Type} {k : ℕ} (syms : List (Option α)) (src dst : Q)
    (test : PebTest k) (op : PebOp k) : List (PebTrans Q α Γ k) :=
  syms.map fun a => ⟨src, a, test, op, [], dst⟩

private theorem mem_headSweepTrans_iff {Q α Γ : Type} {k : ℕ} {syms : List (Option α)}
    {src dst : Q} {test : PebTest k} {op : PebOp k} {t : PebTrans Q α Γ k} :
    t ∈ headSweepTrans syms src dst test op ↔ ∃ a ∈ syms, t = ⟨src, a, test, op, [], dst⟩ := by
  simp only [headSweepTrans, List.mem_map]; exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- Every circular tape reading belongs to `none :: alphaList.dedup.map some`. -/
theorem readCirc_mem_syms {α : Type} [DecidableEq α] (alphaList : List α)
    (hAlpha : ∀ a : α, a ∈ alphaList) (u : List α) (h : Fin (u.length + 1)) :
    readCirc u h ∈ (none :: alphaList.dedup.map some) := by
  rcases h with ⟨v, hv⟩; cases v with
  | zero => simp [readCirc, circTape]
  | succ i =>
      simp only [readCirc_succ u i (Nat.lt_of_succ_lt_succ hv), List.mem_cons, List.mem_map, List.mem_dedup]
      exact Or.inr ⟨u[i], hAlpha _, rfl⟩

/-- Rightward circular head sweep from `moveHead .right h₀` to `target`. -/
theorem circleWalk_headSweep {Q α Γ : Type} {k : ℕ} (T : PebTransducer Q α Γ k)
    (u : List α) (q : Q) (peb : List (Fin (u.length + 1))) (h₀ target : Fin (u.length + 1))
    (hdir : T.dir q = .right) (test : PebTest k)
    (hmem : ∀ h : Fin (u.length + 1), ⟨q, readCirc u h, test, .nop, [], q⟩ ∈ T.trans)
    (hsat : ∀ h : Fin (u.length + 1), h ≠ h₀ → h ≠ target → test.sat (peb.map Fin.val) h.val = true)
    (hlen : peb.length ≤ k) : T.Run u ⟨q, peb, moveHead .right h₀⟩ ⟨q, peb, target⟩ [] := by
  let L := u.length + 1
  let d : ℕ := if h₀.val < target.val then target.val - h₀.val else L - h₀.val + target.val
  have hd_le : 1 ≤ d ∧ d ≤ L := by dsimp only [d]; have := h₀.isLt; have := target.isLt; split_ifs <;> omega
  have hmod_d : (h₀.val + d) % L = target.val := by
    dsimp only [d]; have := h₀.isLt; have := target.isLt; split_ifs with hlt
    · rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_eq_of_lt this]
    · rw [show h₀.val + (L - h₀.val + target.val) = L + target.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt this]
  have hne_of : ∀ {x : Fin L} {j : ℕ} (_ : 1 ≤ j) (hjd : j < d) (hx : x = h₀ ∨ x = target),
      (⟨(h₀.val + j) % L, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin L) ≠ x := by
    intro x j hj1 hjd hx h
    have hv := congrArg Fin.val h; dsimp only at hv; have := h₀.isLt; by_cases hw : h₀.val + j < L
    · rw [Nat.mod_eq_of_lt hw] at hv
      rcases hx with rfl | rfl <;> (dsimp only [d] at hjd; split_ifs at hjd <;> omega)
    · rw [show h₀.val + j = L + (h₀.val + j - L) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hv
      rcases hx with rfl | rfl <;> (dsimp only [d] at hjd; split_ifs at hjd <;> omega)
  have hrun : ∀ rem j, j + rem = d → 1 ≤ j →
      T.Run u ⟨q, peb, ⟨(h₀.val + j) % L, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩⟩ ⟨q, peb, target⟩ [] := by
    intro rem; induction rem with
    | zero => intro j hj _; have hjd : j = d := by omega
              subst hjd
              rw [show (⟨(h₀.val + d) % L, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin L) = target from Fin.ext hmod_d]
              exact .nil _
    | succ rem ih =>
        intro j hj hj1; have hjd : j < d := by omega
        let hcur : Fin L := ⟨(h₀.val + j) % L, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
        have hmv : moveHead (T.dir q) hcur = ⟨(h₀.val + (j + 1)) % L, Nat.mod_lt _ (by omega : 0 < L)⟩ := by
          apply Fin.ext; simp only [hdir, moveHead, hcur]; split_ifs with hlt
          · rw [← Nat.add_assoc, Nat.add_mod (h₀.val + j) 1 L, Nat.mod_eq_of_lt (by omega : 1 < L),
              Nat.mod_eq_of_lt hlt]
          · dsimp only [L] at hlt ⊢; have hle_L : (h₀.val + j) % (u.length + 1) = u.length := by
              have := Nat.mod_lt (h₀.val + j) (by omega : 0 < u.length + 1); omega
            by_cases hu : u.length = 0
            · simp [hu, Nat.mod_one]
            · rw [← Nat.add_assoc, Nat.add_mod, hle_L, Nat.mod_eq_of_lt (by omega : 1 < u.length + 1), Nat.mod_self]
        exact PebTransducer.Run.step ⟨hmem hcur, rfl, rfl,
          by simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
              hlen, PebOp.enabled, true_and, and_true]
             exact hsat hcur (hne_of hj1 hjd (Or.inl rfl)) (hne_of hj1 hjd (Or.inr rfl)),
          by simpa [PebOp.applyFin] using hmv.symm⟩ (ih (j + 1) (by omega) (by omega))
  rw [show moveHead .right h₀ = ⟨(h₀.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ from Fin.ext (by
    simp only [moveHead]; split_ifs with hlt; exact (Nat.mod_eq_of_lt hlt).symm
    have : h₀.val + 1 = L := by have := h₀.isLt; omega
    rw [this, Nat.mod_self])]
  exact hrun (d - 1) 1 (by omega) (le_refl 1)

/-- Pebble length at any `CycleRun` position is bounded by `n`. -/
theorem cyc_peb_le {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) : (cyc.cfg i).peb.length ≤ n := by
  have hen := (cyc.step_cyc i).2.2.2.1
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at hen; exact hen.1.1

/-- `CycleRun.cfg` is injective when `T` is canonical and reverse-deterministic. -/
theorem cyc_cfg_injective {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet) {u : List α} {v : List Γ}
    (cyc : CycleRun n T u v) : Function.Injective cyc.cfg := by
  have hRevC := wrapPT_isRevDet hCan hRev
  have hstep_bwd : ∀ {p₁ p₂ d₁ d₂ : Fin cyc.len},
      p₁.val + 1 = d₁.val → p₂.val + 1 = d₂.val → cyc.cfg d₁ = cyc.cfg d₂ → cyc.cfg p₁ = cyc.cfg p₂ := by
    intro p₁ p₂ d₁ d₂ hd₁ hd₂ hc
    have haux : ∀ p d : Fin cyc.len, p.val + 1 = d.val →
        moveHead (T.dir (cyc.cfg d).state).rev (cyc.cfg d).head = (cyc.cfg p).head ∧
        PebTransducer.revEnabledAt ((cyc.cfg d).peb.map Fin.val) (cyc.cfg p).head.val (cyc.tr p) = true ∧
        (cyc.tr p).op.rev.applyFin (cyc.cfg d).peb (cyc.cfg p).head = (cyc.cfg p).peb ∧
        (cyc.tr p).dst = (cyc.cfg d).state := by
      intro p d hd; have hs := cyc.step_cyc p
      rw [show (⟨(p.val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩ : Fin cyc.len) = d from
        Fin.ext (by dsimp only; rw [hd, Nat.mod_eq_of_lt d.isLt])] at hs
      refine ⟨by rw [hs.2.2.2.2]; exact moveHead_rev_cancel _ _,
        (PebTransducer.revEnabledAt_iff_exists_enabledAt).mpr ⟨_, hs.2.2.2.1, by simp [hs.2.2.2.2]⟩,
        by simpa [hs.2.2.2.2] using PebOp.rev_applyFin_cancel ((Bool.and_eq_true _ _).mp hs.2.2.2.1).2,
        (congrArg PebTransducer.Cfg.state hs.2.2.2.2).symm⟩
    obtain ⟨hhd₁, hr₁, hpeb₁, hdt₁⟩ := haux p₁ d₁ hd₁; obtain ⟨hhd₂, hr₂, hpeb₂, hdt₂⟩ := haux p₂ d₂ hd₂
    have hs₁ := cyc.step_cyc p₁; have hs₂ := cyc.step_cyc p₂
    have hhd_eq : (cyc.cfg p₁).head = (cyc.cfg p₂).head := by rw [← hhd₁, ← hhd₂, hc]
    have hteq := hRevC _ hs₁.1 _ hs₂.1 (by rw [hdt₁, hdt₂, hc])
      (by rw [← hs₁.2.2.1, ← hs₂.2.2.1, ← hhd₁, ← hhd₂, hc]) ⟨_, _, hr₁, by rw [hc, hhd_eq]; exact hr₂⟩
    have hst_eq : (cyc.cfg p₁).state = (cyc.cfg p₂).state := by rw [hs₁.2.1, hs₂.2.1, hteq]
    have hpeb_eq : (cyc.cfg p₁).peb = (cyc.cfg p₂).peb := by rw [← hpeb₁, ← hpeb₂, hc, hteq, hhd_eq]
    cases hp1 : cyc.cfg p₁; cases hp2 : cyc.cfg p₂
    simp only [hp1, hp2] at hst_eq hhd_eq hpeb_eq; subst hst_eq hhd_eq hpeb_eq; rfl
  have hbwd : ∀ d (i₁ i₂ : Fin cyc.len), d ≤ i₁.val → d ≤ i₂.val → cyc.cfg i₁ = cyc.cfg i₂ →
      cyc.cfg ⟨i₁.val - d, by omega⟩ = cyc.cfg ⟨i₂.val - d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _ _ _ _ h; simpa using h
    | succ d ih =>
        intro i₁ i₂ h1 h2 h
        exact hstep_bwd (p₁ := ⟨i₁.val - (d + 1), by omega⟩) (p₂ := ⟨i₂.val - (d + 1), by omega⟩)
          (d₁ := ⟨i₁.val - d, by omega⟩) (d₂ := ⟨i₂.val - d, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
          (ih i₁ i₂ (by omega) (by omega) h)
  have hlt_absurd : ∀ {i₁ i₂ : Fin cyc.len}, i₁.val < i₂.val → cyc.cfg i₁ = cyc.cfg i₂ → False := by
    intro i₁ i₂ hlt h
    have hst := congrArg PebTransducer.Cfg.state (hbwd i₁.val i₁ i₂ (le_refl _) (Nat.le_of_lt hlt) h)
    rw [show (⟨i₁.val - i₁.val, by omega⟩ : Fin cyc.len) = ⟨0, by have := cyc.len_ge; omega⟩ from
      Fin.ext (Nat.sub_self _), cyc.cfg_zero] at hst
    exact cyc.cfg_ne_start ⟨i₂.val - i₁.val, by omega⟩ (by simp; omega) hst.symm
  intro i₁ i₂ h; by_contra hne
  rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · exact hlt_absurd hlt h
  · exact hne (Fin.ext heq)
  · exact hlt_absurd hgt h.symm

/-- Stack layout descriptor induced by `T'`'s pebble stack `peb'`. -/
def descOf {Q α Γ : Type} {n m : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v)
    (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) : StackDesc Q n m where
  levels := peb'.map fun r =>
    ((cyc.cfg (cyc.emitIdx r)).state, ⟨(cyc.cfg (cyc.emitIdx r)).peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩)
  hlen := by simpa using hlen

/-- Concatenated `T`-configuration blocks encoding `peb'`. -/
def encPebBlocks {Q α Γ : Type} {n : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1))) :
    List (Fin (u.length + 1)) :=
  peb'.flatMap fun r => let c := cyc.cfg (cyc.emitIdx r); c.peb ++ [c.head]

/-- `(descOf cyc peb' hlen).totalOffset` equals `(encPebBlocks cyc peb').length`. -/
theorem descOf_totalOffset {Q α Γ : Type} {n m : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v)
    (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) :
    (descOf cyc peb' hlen).totalOffset = (encPebBlocks cyc peb').length := by
  induction peb' with
  | nil => rfl
  | cons r rest ih =>
      simp only [descOf, StackDesc.totalOffset, encPebBlocks, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.length_append, List.length_singleton] at ih ⊢
      have := ih (Nat.le_of_succ_le hlen); omega

/-- Pushing a `T'` pebble matches appending to `peb'` under `descOf`. -/
theorem descOf_push {Q α Γ : Type} {n m : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1)))
    (hlt : peb'.length < m) (r : Fin (v.length + 1)) :
    (descOf cyc peb' (Nat.le_of_lt hlt)).push (cyc.cfg (cyc.emitIdx r)).state
      ⟨(cyc.cfg (cyc.emitIdx r)).peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩
      (by simpa [StackDesc.depth, descOf] using hlt) =
      descOf cyc (peb' ++ [r]) (by simpa using Nat.succ_le_of_lt hlt) := by
  cases peb' <;> simp [descOf, StackDesc.push]

/-- `blockEntry` at index `r` recovers the `T`-configuration for `peb'[r]`. -/
theorem blockEntry_descOf {Q α Γ : Type} {n m : ℕ} {T : PebTransducer Q α (Option Γ) n}
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1)))
    (hlen : peb'.length ≤ m) (extra : List ℕ) (r : Fin (descOf cyc peb' hlen).depth) :
    blockEntry (descOf cyc peb' hlen) ((encPebBlocks cyc peb').map Fin.val ++ extra)
      (by simp [descOf_totalOffset cyc peb' hlen]) r =
      ((cyc.cfg (cyc.emitIdx (peb'[r.val]'(by simpa [StackDesc.depth, descOf] using r.isLt)))).state,
        (cyc.cfg (cyc.emitIdx (peb'[r.val]'(by simpa [StackDesc.depth, descOf] using r.isLt)))).peb.map Fin.val ++
          [(cyc.cfg (cyc.emitIdx (peb'[r.val]'(by simpa [StackDesc.depth, descOf] using r.isLt)))).head.val]) := by
  have hr : r.val < peb'.length := by simpa [StackDesc.depth, descOf] using r.isLt
  set x := peb'[r.val]'hr; set c := cyc.cfg (cyc.emitIdx x)
  have hsplit : peb' = peb'.take r.val ++ [x] ++ peb'.drop (r.val + 1) := by
    rw [← List.take_succ_eq_append_getElem hr]; exact (List.take_append_drop (r.val + 1) peb').symm
  have hlen_pre : (descOf cyc peb' hlen).blockStart r.val = (encPebBlocks cyc (peb'.take r.val)).length := by
    have h1 := descOf_totalOffset cyc (peb'.take r.val) (Nat.le_trans (by simp) hlen)
    simpa [StackDesc.blockStart, descOf, List.map_take, StackDesc.totalOffset] using h1
  have henc : (encPebBlocks cyc peb').map Fin.val ++ extra = (encPebBlocks cyc (peb'.take r.val)).map Fin.val ++
      ((c.peb.map Fin.val ++ [c.head.val]) ++ ((encPebBlocks cyc (peb'.drop (r.val + 1))).map Fin.val ++ extra)) := by
    conv_lhs => rw [hsplit]
    simp [encPebBlocks, c, List.flatMap_append, List.append_assoc]
  have hz : ((descOf cyc peb' hlen).blockZ r.val r.isLt).val = c.peb.length := by simp [StackDesc.blockZ, descOf, c, x]
  refine Prod.ext (by simp [blockEntry, StackDesc.blockState, descOf, c, x]) ?_
  apply List.ext_getElem (by simp [blockEntry, hz]); intro ℓ hℓ _
  have hℓ' : ℓ < (c.peb.map Fin.val ++ [c.head.val]).length := by
    simp only [blockEntry, List.length_map, List.length_finRange, hz] at hℓ; simpa using hℓ
  simp only [blockEntry, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hget_opt := congrArg (fun l => l[(descOf cyc peb' hlen).blockStart r.val + ℓ]?) henc
  have hpre_le : ((encPebBlocks cyc (peb'.take r.val)).map Fin.val).length ≤
      (descOf cyc peb' hlen).blockStart r.val + ℓ := by rw [List.length_map, ← hlen_pre]; omega
  have hlen_ex : ((encPebBlocks cyc peb').map Fin.val ++ extra).length =
      (encPebBlocks cyc peb').length + extra.length := by simp
  have hℓ_lt : ℓ < ((descOf cyc peb' hlen).blockZ r.val r.isLt).val + 1 := by
    simp only [List.length_append, List.length_map, List.length_singleton] at hℓ'; omega
  rw [List.getElem?_eq_getElem (by
      have := (descOf cyc peb' hlen).blockStart_add_le r.isLt; have := descOf_totalOffset cyc peb' hlen; omega),
    List.getElem?_eq_getElem (by
      rw [← henc]; have := (descOf cyc peb' hlen).blockStart_add_le r.isLt
      have := descOf_totalOffset cyc peb' hlen; omega), List.getElem_append_right hpre_le] at hget_opt
  have hsub : (descOf cyc peb' hlen).blockStart r.val + ℓ - ((encPebBlocks cyc (peb'.take r.val)).map Fin.val).length =
      ℓ := by rw [List.length_map, ← hlen_pre]; omega
  have hrhs : ((c.peb.map Fin.val ++ [c.head.val]) ++ ((encPebBlocks cyc (peb'.drop (r.val + 1))).map Fin.val ++
      extra))[(descOf cyc peb' hlen).blockStart r.val + ℓ -
        ((encPebBlocks cyc (peb'.take r.val)).map Fin.val).length]'(by
          simp only [List.length_append, List.length_map, List.length_singleton] at hℓ' ⊢; omega) =
      (c.peb.map Fin.val ++ [c.head.val])[ℓ]'hℓ' := by rw [List.getElem_append_left (by rw [hsub]; exact hℓ')]; congr 1
  rw [hrhs] at hget_opt; exact Option.some.inj hget_opt

/-- Equality of encoded emission-point blocks characterizes emission index equality. -/
theorem headPair_eq_blockEntry_cyc_iff {Q α Γ : Type} {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet)
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (j₁ j₂ : Fin (v.length + 1)) :
    ((cyc.cfg (cyc.emitIdx j₁)).state, (cyc.cfg (cyc.emitIdx j₁)).peb.map Fin.val ++
      [(cyc.cfg (cyc.emitIdx j₁)).head.val]) =
    ((cyc.cfg (cyc.emitIdx j₂)).state, (cyc.cfg (cyc.emitIdx j₂)).peb.map Fin.val ++
      [(cyc.cfg (cyc.emitIdx j₂)).head.val]) ↔ j₁ = j₂ := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩; obtain ⟨hq, hl⟩ := Prod.ext_iff.mp h
  have hlen : (cyc.cfg (cyc.emitIdx j₁)).peb.length = (cyc.cfg (cyc.emitIdx j₂)).peb.length := by
    have := congrArg List.length hl; simp at this; exact this
  have hpeb : (cyc.cfg (cyc.emitIdx j₁)).peb = (cyc.cfg (cyc.emitIdx j₂)).peb := by
    apply List.ext_getElem hlen; intro i h1 h2; apply Fin.ext; have hg := congrArg (fun l => l[i]?) hl
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_append_left (by simpa using h1), List.getElem_append_left (by simpa using h2)] at hg
    simpa using Option.some.inj hg
  have hhd : (cyc.cfg (cyc.emitIdx j₁)).head = (cyc.cfg (cyc.emitIdx j₂)).head := by
    apply Fin.ext; have hg := congrArg (fun l => l[(cyc.cfg (cyc.emitIdx j₁)).peb.length]?) hl
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp [hlen]),
      List.getElem_append_right (by simp), List.getElem_append_right (by simp [hlen]),
      List.getElem_singleton] at hg; simpa [hlen] using Option.some.inj hg
  have hcfg : cyc.cfg (cyc.emitIdx j₁) = cyc.cfg (cyc.emitIdx j₂) := by
    cases h1 : cyc.cfg (cyc.emitIdx j₁); cases h2 : cyc.cfg (cyc.emitIdx j₂)
    simp only [h1, h2] at hq hpeb hhd; subst hq hpeb hhd; rfl
  exact cyc.emitIdx_mono.injective (cyc_cfg_injective hCan hRev cyc hcfg)

/-- `ψ` evaluated on `(encPebSyn, encHeadSyn)` agrees with `T'`'s pebble configuration. -/
theorem mapTest_encPebBlocks {Q α Γ : Type} [DecidableEq Q] {n m : ℕ}
    {T : PebTransducer Q α (Option Γ) n} (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet)
    {u : List α} {v : List Γ} (cyc : CycleRun n T u v)
    (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) (j : Fin (v.length + 1)) :
    let d := descOf cyc peb' hlen
    let peb'' := (encPebBlocks cyc peb').map Fin.val ++ (cyc.cfg (cyc.emitIdx j)).peb.map Fin.val
    let h1 : d.totalOffset ≤ peb''.length := by simp [d, peb'', descOf_totalOffset]
    ∀ ψ : PebTest m, ψ.sat (encPebSyn d peb'' h1)
        (encHeadSyn d (cyc.cfg (cyc.emitIdx j)).state peb'' (cyc.cfg (cyc.emitIdx j)).head.val h1) =
      ψ.sat (peb'.map Fin.val) j.val := by
  intro d peb'' h1 ψ; have hlen_d : d.depth = peb'.length := by simp [d, StackDesc.depth, descOf]
  have hdrop : peb''.drop d.totalOffset = (cyc.cfg (cyc.emitIdx j)).peb.map Fin.val := by
    simp [peb'', show d.totalOffset = ((encPebBlocks cyc peb').map Fin.val).length by
      simp [d, descOf_totalOffset cyc peb' hlen]]
  let entries := (List.finRange d.depth).map (blockEntry d peb'' h1)
  have hmem : ∀ r : Fin d.depth, blockEntry d peb'' h1 r ∈ entries :=
    fun r => List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
  have hget : ∀ (i : ℕ) (hi : i < d.depth),
      (encPebSyn d peb'' h1)[i]'(by simp [hi]) = findPos entries (blockEntry d peb'' h1 ⟨i, hi⟩) :=
    fun i hi => by simp [encPebSyn, entries]
  induction ψ with
  | tt => rfl | ff => rfl | not _ ih => simp [PebTest.sat, ih] | and _ _ ih₁ ih₂ => simp [PebTest.sat, ih₁, ih₂]
  | headEq i =>
      apply Bool.eq_iff_iff.mpr; by_cases hi : i.val < d.depth
      · have hi' : i.val < peb'.length := hlen_d ▸ hi
        simp only [PebTest.sat, encPebSyn_length, List.length_map, hi, hi', ↓reduceDIte,
          decide_eq_true_eq, hget i.val hi, encHeadSyn, hdrop, List.getElem_map]
        rw [findPos_eq_iff (hmem ⟨i.val, hi⟩), blockEntry_descOf cyc peb' hlen _ ⟨i.val, hi⟩,
          headPair_eq_blockEntry_cyc_iff hCan hRev cyc j (peb'[i.val]'hi'), eq_comm, Fin.ext_iff]; exact eq_comm
      · have hi' : ¬(i.val < peb'.length) := fun h => hi (hlen_d.symm ▸ h); simp [PebTest.sat, hi, hi']
  | pebEq i₁ i₂ =>
      apply Bool.eq_iff_iff.mpr; by_cases h1i : i₁.val < d.depth <;> by_cases h2i : i₂.val < d.depth
      · have h1' : i₁.val < peb'.length := hlen_d ▸ h1i; have h2' : i₂.val < peb'.length := hlen_d ▸ h2i
        simp only [PebTest.sat, encPebSyn_length, List.length_map, h1i, h2i, h1', h2', and_self,
          ↓reduceDIte, decide_eq_true_eq, hget i₁.val h1i, hget i₂.val h2i, List.getElem_map]
        rw [findPos_eq_iff (hmem ⟨i₂.val, h2i⟩), blockEntry_descOf cyc peb' hlen _ ⟨i₁.val, h1i⟩,
          blockEntry_descOf cyc peb' hlen _ ⟨i₂.val, h2i⟩, headPair_eq_blockEntry_cyc_iff hCan hRev cyc, Fin.ext_iff]
      all_goals simp [PebTest.sat, h1i, h2i, ← hlen_d]

/-- Deduplicated state list of `T` used to enumerate `StackDesc`. -/
def compGenQList {Q α Γ : Type} [DecidableEq Q] {n : ℕ} (T : PebTransducer Q α (Option Γ) n) : List Q :=
  (T.start :: T.accept :: T.trans.flatMap fun t => [t.src, t.dst]).dedup

/-- Every state visited along `cyc` belongs to `compGenQList T`. -/
theorem cyc_state_mem_qList {Q α Γ : Type} [DecidableEq Q] {n : ℕ}
    {T : PebTransducer Q α (Option Γ) n} {u : List α} {v : List Γ} (cyc : CycleRun n T u v) (i : Fin cyc.len) :
    (cyc.cfg i).state ∈ compGenQList T := by
  rcases i with ⟨iv, hiv⟩; cases iv with
  | zero => rw [show (⟨0, hiv⟩ : Fin cyc.len) = ⟨0, by have := cyc.len_ge; omega⟩ from rfl, cyc.cfg_zero]
            simp [compGenQList, PebTransducer.initCfg]
  | succ iv =>
      set p : Fin cyc.len := ⟨iv, by omega⟩; have hst := cyc.step_cyc p
      rw [show (⟨(p.val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩ : Fin cyc.len) =
        ⟨iv + 1, hiv⟩ from Fin.ext (Nat.mod_eq_of_lt hiv)] at hst
      rw [hst.2.2.2.2]; simp only [compGenQList, List.mem_dedup, List.mem_cons, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨cyc.tr p, cyc.tr_mem p (by omega), by simp⟩)

/-- Full polynomial-size general composition of a reversible `n-PT=` `T` and a reversible
stationary-op `m-PT=` `T'` (`Theorem 4.6`, `Claims 4.8–4.11`). -/
def compGenPT {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q'] [DecidableEq Γ]
    {n m : ℕ} (alphaList : List α) (T : PebTransducer Q α (Option Γ) n) (T' : PebTransducer Q' Γ Δ m) :
    PebTransducer (CompGenState Q Q' n m) α Δ (compGenPebs n m) where
  dir
    | .sync _ _ _ => .stay | .sim q .fwd _ _ => T.dir q | .sim q .bwd _ _ => (T.dir q).rev
    | .dropWait _ _ _ _ _ => .right | .liftWait _ _ _ _ => .right | .liftDone _ _ _ => .stay
  start := .sync T.start T'.start StackDesc.empty
  accept := .sync T.start T'.accept StackDesc.empty
  trans :=
    let T_cyc := wrapPT n T; let qList := compGenQList T
    let qPList := (T'.start :: T'.accept :: T'.trans.flatMap fun t' => [t'.src, t'.dst]).dedup
    let allD := StackDesc.allDescs qList n m; let syms := none :: alphaList.dedup.map some
    let qMove := (T'.trans.flatMap fun t' => [t'.src, t'.dst]).filter fun q' => T'.dir q' != .stay
    (allD.flatMap fun (d : StackDesc Q n m) => T_cyc.trans.flatMap fun t => match t.out with
      | [a'] => T'.trans.flatMap fun t' => if t'.sym == a' then
          let d0 := d.totalOffset
          match t'.op with
          | .nop => match T'.dir t'.dst with
              | .right => [⟨.sync t.src t'.src d, t.sym, xiBar d t.src t.test t'.test,
                  shiftOpAt d0 d.totalOffset_add_le t.op, t'.out, .sim t.dst .fwd t'.dst d⟩]
              | .left => [⟨.sync t.src t'.src d, t.sym, xiBar d t.src (.and t.test t.op.guard) t'.test,
                  .nop, t'.out, .sim t.src .bwd t'.dst d⟩]
              | .stay => [⟨.sync t.src t'.src d, t.sym, xiBar d t.src (.and t.test t.op.guard) t'.test,
                  .nop, t'.out, .sync t.src t'.dst d⟩]
          | .drop k => if hk : k.val = d.depth then if _hs : T'.dir t'.dst = .stay then
                have hlt : d.depth < m := hk ▸ k.isLt
                (List.finRange (n + 1)).map fun (z : Fin (n + 1)) =>
                  have hz_le : d0 + z.val ≤ compGenPebs n m :=
                    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ z.isLt) _) d.totalOffset_add_le
                  have hz_lt : d0 + z.val < compGenPebs n m := by
                    have hp := (d.push t.src z hlt).totalOffset_add_le
                    rw [StackDesc.totalOffset_push] at hp; dsimp only [d0]; omega
                  ⟨.sync t.src t'.src d, t.sym, .and (exactStackLenTest (d0 + z.val) _ hz_le)
                      (xiBar d t.src (.and t.test t.op.guard) t'.test),
                    .drop ⟨d0 + z.val, hz_lt⟩, [], .dropWait t.src t'.src d z ⟨0, Nat.zero_lt_succ n⟩⟩
              else [] else []
          | .lift k => if hpos : 0 < d.depth then if hk : k.val + 1 = d.depth then
                if hq : t.src = d.topState hpos then if _hs : T'.dir t'.dst = .stay then
                  let z := d.topZ hpos; let d0' := d.pop.totalOffset
                  have hd0_eq : d0 = d0' + z.val + 1 := d.totalOffset_pop hpos
                  have hle : d0 + z.val ≤ compGenPebs n m :=
                    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ z.isLt) _) d.totalOffset_add_le
                  have hslot : d0' + z.val < compGenPebs n m := by omega
                  [⟨.sync t.src t'.src d, t.sym, .and (exactStackLenTest (d0 + z.val) _ hle)
                      (.and (.headEq ⟨d0' + z.val, hslot⟩)
                        (.and (pebEqPrefixTest d0' d0 z.val _ (by omega) hle)
                          (xiBar d t.src (.and t.test t.op.guard) t'.test))),
                    .nop, [], .liftWait t.src t'.src d z⟩]
                else [] else [] else [] else []
        else []
      | _ => []) ++
    (allD.flatMap fun (d : StackDesc Q n m) => T_cyc.trans.flatMap fun t => qMove.filterMap fun q' =>
      let d0 := d.totalOffset; have hdn : d0 + n ≤ compGenPebs n m := d.totalOffset_add_le
      let rng := pebRangeTest d0 (d0 + n) (compGenPebs n m) (Nat.le_trans (by omega) hdn)
      match t.out, T'.dir q' with
      | [], .right => some ⟨.sim t.src .fwd q' d, t.sym, .and rng (shiftTestAt d0 hdn t.test),
          shiftOpAt d0 hdn t.op, [], .sim t.dst .fwd q' d⟩
      | [], .left => some ⟨.sim t.dst .bwd q' d, t.sym,
          .and rng (shiftTestAt d0 hdn (t.op.transformTest t.test)), shiftOpAt d0 hdn t.op.rev, [],
          .sim t.src .bwd q' d⟩
      | [_], .right => some ⟨.sim t.src .fwd q' d, t.sym,
          .and rng (shiftTestAt d0 hdn (.and t.test t.op.guard)), .nop, [], .sync t.src q' d⟩
      | [_], .left => some ⟨.sim t.dst .bwd q' d, t.sym,
          .and rng (shiftTestAt d0 hdn (t.op.transformTest t.test)), shiftOpAt d0 hdn t.op.rev, [],
          .sync t.src q' d⟩
      | _, _ => none) ++
    (allD.flatMap fun (d : StackDesc Q n m) => if hd : d.depth < m then
      let d0 := d.totalOffset
      qList.flatMap fun (q : Q) => (List.finRange (n + 1)).flatMap fun (z : Fin (n + 1)) =>
        let d' := d.push q z hd
        have hd'_le : d0 + z.val + 1 + z.val ≤ compGenPebs n m := by
          have := d'.totalOffset_add_le; simp only [d', StackDesc.totalOffset_push] at this; omega
        ((List.finRange (n + 1)).flatMap fun (step : Fin (n + 1)) => if hstep : step.val ≤ z.val then
          let curLen := d0 + z.val + 1 + step.val; let prev := if step.val = 0 then z.val else step.val - 1
          have hcur : curLen ≤ compGenPebs n m := by omega
          have htgt : d0 + step.val < compGenPebs n m := by omega
          have hprv : d0 + prev < compGenPebs n m := by dsimp only [prev]; split_ifs <;> omega
          qPList.flatMap fun (q' : Q') =>
            headSweepTrans syms (.dropWait q q' d z step) (.dropWait q q' d z step)
              (.and (exactStackLenTest curLen _ hcur)
                (.and (.not (.headEq ⟨d0 + step.val, htgt⟩)) (.not (.headEq ⟨d0 + prev, hprv⟩)))) .nop ++
            (if hlt : step.val < z.val then
              headSweepTrans syms (.dropWait q q' d z step) (.dropWait q q' d z ⟨step.val + 1, by omega⟩)
                (.and (exactStackLenTest curLen _ hcur) (.headEq ⟨d0 + step.val, htgt⟩))
                (.drop ⟨curLen, by omega⟩)
            else T_cyc.trans.flatMap fun t => match t.out with
              | [a'] => if hq : t.src = q then T'.trans.filterMap fun t' =>
                  if t'.src == q' && t'.sym == a' && t'.op == .drop ⟨d.depth, hd⟩ && T'.dir t'.dst == .stay then
                    some ⟨.dropWait q q' d z step, t.sym, .and (exactStackLenTest (d0 + 2 * z.val + 1) _ (by omega))
                        (.and (.headEq ⟨d0 + z.val, by omega⟩)
                          (.and (pebEqPrefixTest d0 (d0 + z.val + 1) z.val _ (by omega) (by omega))
                            (xiBar d' q (.and t.test t.op.guard) (t'.op.transformTest t'.test)))),
                      .nop, t'.out, .sync q t'.dst d'⟩
                  else none else []
              | _ => []) else []) else []) ++
    (allD.flatMap fun (d : StackDesc Q n m) => if hpos : 0 < d.depth then
      let q := d.topState hpos; let z := d.topZ hpos; let d0' := d.pop.totalOffset; let d0 := d.totalOffset
      have hd0_eq : d0 = d0' + z.val + 1 := d.totalOffset_pop hpos
      have hdn : d0 + n ≤ compGenPebs n m := d.totalOffset_add_le
      ; ((List.finRange (n + 1)).flatMap fun (rem : Fin (n + 1)) => if hrem : rem.val ≤ z.val then
          have hcur : d0 + rem.val ≤ compGenPebs n m :=
            Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ rem.isLt) _) hdn
          let tgt := match rem.val with | 0 => d0' + z.val | r + 1 => d0 + r
          have htgt : tgt < compGenPebs n m := by dsimp only [tgt]; split <;> omega
          have hprv : d0' + rem.val < compGenPebs n m := by omega
          qPList.flatMap fun (q' : Q') =>
            headSweepTrans syms (.liftWait q q' d rem) (.liftWait q q' d rem)
              (.and (exactStackLenTest (d0 + rem.val) _ hcur)
                (.and (.not (.headEq ⟨tgt, htgt⟩)) (.not (.headEq ⟨d0' + rem.val, hprv⟩)))) .nop ++
            (if hz : 0 < rem.val then
              let r := rem.val - 1
              headSweepTrans syms (.liftWait q q' d rem) (.liftWait q q' d ⟨r, by omega⟩)
                (.and (exactStackLenTest (d0 + rem.val) _ hcur)
                  (.and (.headEq ⟨d0 + r, by omega⟩) (.headEq ⟨d0' + r, by omega⟩)))
                (.lift ⟨d0 + r, by omega⟩)
            else headSweepTrans syms (.liftWait q q' d rem) (.liftDone q q' d)
                (.and (exactStackLenTest d0 _ (by omega)) (.headEq ⟨d0' + z.val, by omega⟩))
                (.lift ⟨d0' + z.val, by omega⟩))
        else []) ++
      (T_cyc.trans.flatMap fun t => match t.out with
        | [a'] => if hq : t.src = q then T'.trans.filterMap fun t' =>
            have hdm : d.depth ≤ m := d.hlen
            if t'.sym == a' && t'.op == .lift ⟨d.depth - 1, by omega⟩ && T'.dir t'.dst == .stay then
              some ⟨.liftDone q t'.src d, t.sym,
                .and (exactStackLenTest (d0' + z.val) _ (by have := d.pop.totalOffset_add_le; omega))
                  (xiBar d.pop q (.and t.test t.op.guard) (t'.op.transformTest t'.test)),
                .nop, t'.out, .sync q t'.dst d.pop⟩
            else none else []
        | _ => []) else [])

/-- Target pebble index cleared at step `rem` of `compGenPT`'s lift loop. -/
def liftLoopTgt (d0 d0' z rem : ℕ) : ℕ := match rem with | 0 => d0' + z | r + 1 => d0 + r

/-- Membership witness classifying every transition of `compGenPT`. -/
inductive CompGenMem {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q']
    [DecidableEq Γ] {n m : ℕ} (alphaList : List α) (T : PebTransducer Q α (Option Γ) n)
    (T' : PebTransducer Q' Γ Δ m) (t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)) : Prop
  -- Synchronized `nop` transition of `T'`.
  | syncNop (d : StackDesc Q n m) (t : PebTrans Q α (Option Γ) n) (a' : Option Γ) (t' : PebTrans Q' Γ Δ m) :
      t ∈ (wrapPT n T).trans → t.out = [a'] → t' ∈ T'.trans → t'.sym = a' → t'.op = .nop →
      ((T'.dir t'.dst = .right ∧ t'' = ⟨.sync t.src t'.src d, t.sym, xiBar d t.src t.test t'.test,
          shiftOpAt d.totalOffset d.totalOffset_add_le t.op, t'.out, .sim t.dst .fwd t'.dst d⟩) ∨
       (T'.dir t'.dst = .left ∧ t'' = ⟨.sync t.src t'.src d, t.sym,
          xiBar d t.src (.and t.test t.op.guard) t'.test, .nop, t'.out, .sim t.src .bwd t'.dst d⟩) ∨
       (T'.dir t'.dst = .stay ∧ t'' = ⟨.sync t.src t'.src d, t.sym,
          xiBar d t.src (.and t.test t.op.guard) t'.test, .nop, t'.out, .sync t.src t'.dst d⟩)) →
      CompGenMem alphaList T T' t''
  -- Synchronized `drop` initiation pushing `h_pos` onto the copied working block.
  | syncDrop (d : StackDesc Q n m) (t : PebTrans Q α (Option Γ) n) (a' : Option Γ) (t' : PebTrans Q' Γ Δ m)
      (k : Fin m) (hk : k.val = d.depth) (z : Fin (n + 1)) (hz_le : d.totalOffset + z.val ≤ compGenPebs n m)
      (hz_lt : d.totalOffset + z.val < compGenPebs n m) :
      t ∈ (wrapPT n T).trans → t.out = [a'] → t' ∈ T'.trans → t'.sym = a' → t'.op = .drop k → T'.dir t'.dst = .stay →
      t'' = ⟨.sync t.src t'.src d, t.sym, .and (exactStackLenTest (d.totalOffset + z.val) _ hz_le)
        (xiBar d t.src (.and t.test t.op.guard) t'.test), .drop ⟨d.totalOffset + z.val, hz_lt⟩, [],
        .dropWait t.src t'.src d z ⟨0, Nat.zero_lt_succ n⟩⟩ → CompGenMem alphaList T T' t''
  -- Synchronized `lift` initiation guarded by `(q, q', x_k, y_k)` and `exactStackLenTest`.
  | syncLift (d : StackDesc Q n m) (hpos : 0 < d.depth) (t : PebTrans Q α (Option Γ) n) (a' : Option Γ)
      (t' : PebTrans Q' Γ Δ m) (k : Fin m) (hk : k.val + 1 = d.depth) (hq : t.src = d.topState hpos)
      (hle : d.totalOffset + (d.topZ hpos).val ≤ compGenPebs n m)
      (hslot : d.pop.totalOffset + (d.topZ hpos).val < compGenPebs n m)
      (hle' : d.pop.totalOffset + (d.topZ hpos).val ≤ compGenPebs n m) :
      t ∈ (wrapPT n T).trans → t.out = [a'] → t' ∈ T'.trans → t'.sym = a' → t'.op = .lift k → T'.dir t'.dst = .stay →
      t'' = ⟨.sync t.src t'.src d, t.sym, .and (exactStackLenTest (d.totalOffset + (d.topZ hpos).val) _ hle)
        (.and (.headEq ⟨d.pop.totalOffset + (d.topZ hpos).val, hslot⟩)
          (.and (pebEqPrefixTest d.pop.totalOffset d.totalOffset (d.topZ hpos).val _ hle' hle)
            (xiBar d t.src (.and t.test t.op.guard) t'.test))),
        .nop, [], .liftWait t.src t'.src d (d.topZ hpos)⟩ → CompGenMem alphaList T T' t''
  -- Forward/backward silent `T`-simulation step under `T'` head motion.
  | simMove (d : StackDesc Q n m) (t : PebTrans Q α (Option Γ) n) (q' : Q') (hdn : d.totalOffset + n ≤ compGenPebs n m)
      (hrng : d.totalOffset ≤ compGenPebs n m) : t ∈ (wrapPT n T).trans → T'.dir q' ≠ .stay →
      ((t.out = [] ∧ T'.dir q' = .right ∧ t'' = ⟨.sim t.src .fwd q' d, t.sym,
          .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng) (shiftTestAt d.totalOffset hdn t.test),
          shiftOpAt d.totalOffset hdn t.op, [], .sim t.dst .fwd q' d⟩) ∨
       (t.out = [] ∧ T'.dir q' = .left ∧ t'' = ⟨.sim t.dst .bwd q' d, t.sym,
          .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng)
            (shiftTestAt d.totalOffset hdn (t.op.transformTest t.test)),
          shiftOpAt d.totalOffset hdn t.op.rev, [], .sim t.src .bwd q' d⟩) ∨
       ((∃ a', t.out = [a']) ∧ T'.dir q' = .right ∧ t'' = ⟨.sim t.src .fwd q' d, t.sym,
          .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng)
            (shiftTestAt d.totalOffset hdn (.and t.test t.op.guard)), .nop, [], .sync t.src q' d⟩) ∨
       ((∃ a', t.out = [a']) ∧ T'.dir q' = .left ∧ t'' = ⟨.sim t.dst .bwd q' d, t.sym,
          .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng)
            (shiftTestAt d.totalOffset hdn (t.op.transformTest t.test)),
          shiftOpAt d.totalOffset hdn t.op.rev, [], .sync t.src q' d⟩)) → CompGenMem alphaList T T' t''
  -- Circular right sweep while searching for `peb''[d0 + step]` during `drop`.
  | dropLoop (d : StackDesc Q n m) (hd : d.depth < m) (q : Q) (q' : Q') (z step : Fin (n + 1))
      (hstep : step.val ≤ z.val) (a : Option α) (hcur : d.totalOffset + z.val + 1 + step.val ≤ compGenPebs n m)
      (htgt : d.totalOffset + step.val < compGenPebs n m)
      (hprv : d.totalOffset + (if step.val = 0 then z.val else step.val - 1) < compGenPebs n m) :
      a ∈ none :: alphaList.dedup.map some → t'' = ⟨.dropWait q q' d z step, a,
        .and (exactStackLenTest (d.totalOffset + z.val + 1 + step.val) _ hcur)
          (.and (.not (.headEq ⟨d.totalOffset + step.val, htgt⟩))
            (.not (.headEq ⟨d.totalOffset + (if step.val = 0 then z.val else step.val - 1), hprv⟩))),
        .nop, [], .dropWait q q' d z step⟩ → CompGenMem alphaList T T' t''
  -- Copying pebble slot `step < z` during `drop`.
  | dropStep (d : StackDesc Q n m) (hd : d.depth < m) (q : Q) (q' : Q') (z step : Fin (n + 1))
      (hlt : step.val < z.val) (a : Option α) (hcur : d.totalOffset + z.val + 1 + step.val ≤ compGenPebs n m)
      (htgt : d.totalOffset + step.val < compGenPebs n m) (hlt1 : step.val + 1 < n + 1)
      (hcur1 : d.totalOffset + z.val + 1 + step.val < compGenPebs n m) :
      a ∈ none :: alphaList.dedup.map some → t'' = ⟨.dropWait q q' d z step, a,
        .and (exactStackLenTest (d.totalOffset + z.val + 1 + step.val) _ hcur)
          (.headEq ⟨d.totalOffset + step.val, htgt⟩),
        .drop ⟨d.totalOffset + z.val + 1 + step.val, hcur1⟩, [], .dropWait q q' d z ⟨step.val + 1, hlt1⟩⟩ →
      CompGenMem alphaList T T' t''
  -- Completing `drop` at `step = z` and entering `.sync q t'.dst (d.push q z hd)`.
  | dropFinish (d : StackDesc Q n m) (hd : d.depth < m) (q : Q) (z step : Fin (n + 1)) (hstep : step.val = z.val)
      (t : PebTrans Q α (Option Γ) n) (a' : Option Γ) (t' : PebTrans Q' Γ Δ m)
      (hcur : d.totalOffset + 2 * z.val + 1 ≤ compGenPebs n m) (htgt : d.totalOffset + z.val < compGenPebs n m)
      (hpre1 : d.totalOffset + z.val ≤ compGenPebs n m) (hpre2 : d.totalOffset + z.val + 1 + z.val ≤ compGenPebs n m) :
      t ∈ (wrapPT n T).trans → t.out = [a'] → t.src = q → t' ∈ T'.trans → t'.sym = a' →
      t'.op = .drop ⟨d.depth, hd⟩ → T'.dir t'.dst = .stay → t'' = ⟨.dropWait q t'.src d z step, t.sym,
        .and (exactStackLenTest (d.totalOffset + 2 * z.val + 1) _ hcur) (.and (.headEq ⟨d.totalOffset + z.val, htgt⟩)
          (.and (pebEqPrefixTest d.totalOffset (d.totalOffset + z.val + 1) z.val _ hpre1 hpre2)
            (xiBar (d.push q z hd) q (.and t.test t.op.guard) (t'.op.transformTest t'.test)))),
        .nop, t'.out, .sync q t'.dst (d.push q z hd)⟩ → CompGenMem alphaList T T' t''
  -- Circular right sweep while locating the top working pebble or saved head during `lift`.
  | liftLoop (d : StackDesc Q n m) (hpos : 0 < d.depth) (q' : Q') (rem : Fin (n + 1))
      (hrem : rem.val ≤ (d.topZ hpos).val) (a : Option α) (hcur : d.totalOffset + rem.val ≤ compGenPebs n m)
      (htgt : liftLoopTgt d.totalOffset d.pop.totalOffset (d.topZ hpos).val rem.val < compGenPebs n m)
      (hprv : d.pop.totalOffset + rem.val < compGenPebs n m) : a ∈ none :: alphaList.dedup.map some →
      t'' = ⟨.liftWait (d.topState hpos) q' d rem, a, .and (exactStackLenTest (d.totalOffset + rem.val) _ hcur)
        (.and (.not (.headEq ⟨liftLoopTgt d.totalOffset d.pop.totalOffset (d.topZ hpos).val rem.val, htgt⟩))
          (.not (.headEq ⟨d.pop.totalOffset + rem.val, hprv⟩))), .nop, [], .liftWait (d.topState hpos) q' d rem⟩ →
      CompGenMem alphaList T T' t''
  -- Lifting working pebble slot `rem - 1` matching saved slot `d0' + (rem - 1)` during `lift`.
  | liftStep (d : StackDesc Q n m) (hpos : 0 < d.depth) (q' : Q') (rem : Fin (n + 1))
      (hrem : rem.val ≤ (d.topZ hpos).val) (hz : 0 < rem.val) (a : Option α)
      (hcur : d.totalOffset + rem.val ≤ compGenPebs n m) (h1 : d.totalOffset + (rem.val - 1) < compGenPebs n m)
      (h2 : d.pop.totalOffset + (rem.val - 1) < compGenPebs n m) (hr : rem.val - 1 < n + 1) :
      a ∈ none :: alphaList.dedup.map some → t'' = ⟨.liftWait (d.topState hpos) q' d rem, a,
        .and (exactStackLenTest (d.totalOffset + rem.val) _ hcur)
          (.and (.headEq ⟨d.totalOffset + (rem.val - 1), h1⟩) (.headEq ⟨d.pop.totalOffset + (rem.val - 1), h2⟩)),
        .lift ⟨d.totalOffset + (rem.val - 1), h1⟩, [], .liftWait (d.topState hpos) q' d ⟨rem.val - 1, hr⟩⟩ →
      CompGenMem alphaList T T' t''
  -- Lifting the saved head pebble at `d0' + z` when `rem = 0`.
  | liftDone (d : StackDesc Q n m) (hpos : 0 < d.depth) (q' : Q') (rem : Fin (n + 1)) (hz : rem.val = 0)
      (a : Option α) (hcur : d.totalOffset ≤ compGenPebs n m)
      (htgt : d.pop.totalOffset + (d.topZ hpos).val < compGenPebs n m) :
      a ∈ none :: alphaList.dedup.map some → t'' = ⟨.liftWait (d.topState hpos) q' d rem, a,
        .and (exactStackLenTest d.totalOffset _ hcur) (.headEq ⟨d.pop.totalOffset + (d.topZ hpos).val, htgt⟩),
        .lift ⟨d.pop.totalOffset + (d.topZ hpos).val, htgt⟩, [], .liftDone (d.topState hpos) q' d⟩ →
      CompGenMem alphaList T T' t''
  -- Completing `lift` from `.liftDone` to `.sync (d.topState hpos) t'.dst d.pop`.
  | liftFinish (d : StackDesc Q n m) (hpos : 0 < d.depth) (t : PebTrans Q α (Option Γ) n) (a' : Option Γ)
      (t' : PebTrans Q' Γ Δ m) (hcur : d.pop.totalOffset + (d.topZ hpos).val ≤ compGenPebs n m)
      (hdm : d.depth - 1 < m) :
      t ∈ (wrapPT n T).trans → t.out = [a'] → t.src = d.topState hpos → t' ∈ T'.trans → t'.sym = a' →
      t'.op = .lift ⟨d.depth - 1, hdm⟩ → T'.dir t'.dst = .stay → t'' = ⟨.liftDone (d.topState hpos) t'.src d, t.sym,
        .and (exactStackLenTest (d.pop.totalOffset + (d.topZ hpos).val) _ hcur)
          (xiBar d.pop (d.topState hpos) (.and t.test t.op.guard) (t'.op.transformTest t'.test)),
        .nop, t'.out, .sync (d.topState hpos) t'.dst d.pop⟩ → CompGenMem alphaList T T' t''

/-- Inversion lemma characterizing every transition in `(compGenPT alphaList T T').trans`. -/
theorem compGenPT_mem_cases {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q']
    [DecidableEq Γ] {n m : ℕ} {alphaList : List α} {T : PebTransducer Q α (Option Γ) n}
    {T' : PebTransducer Q' Γ Δ m} {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)}
    (ht'' : t'' ∈ (compGenPT alphaList T T').trans) : CompGenMem alphaList T T' t'' := by
  dsimp only [compGenPT] at ht''; simp only [List.mem_append] at ht''
  rcases ht'' with (((h1 | h2) | h3) | h4)
  · rcases List.mem_flatMap.mp h1 with ⟨d, _, h⟩; rcases List.mem_flatMap.mp h with ⟨t, ht, h⟩
    cases ho : t.out with | nil => simp [ho] at h | cons a' rest => cases rest with
      | cons _ _ => simp [ho] at h
      | nil =>
          simp only [ho, List.mem_flatMap] at h; rcases h with ⟨t', ht', h⟩
          by_cases hsym : (t'.sym == a') = true
          · simp only [hsym, ↓reduceIte] at h; have hsym' := beq_iff_eq.mp hsym; cases hop : t'.op with
            | nop => simp only [hop] at h; cases hdir : T'.dir t'.dst <;>
                (simp only [hdir, List.mem_singleton] at h; subst h; exact .syncNop d t a' t' ht ho ht' hsym' hop
                  (by first | exact Or.inl ⟨hdir, rfl⟩ | exact Or.inr (Or.inl ⟨hdir, rfl⟩)
                            | exact Or.inr (Or.inr ⟨hdir, rfl⟩)))
            | drop k =>
                simp only [hop] at h
                by_cases hk : k.val = d.depth <;> simp only [hk, ↓reduceDIte] at h
                · by_cases hs : T'.dir t'.dst = .stay <;> simp only [hs, ↓reduceDIte] at h
                  · rcases List.mem_map.mp h with ⟨z, _, rfl⟩
                    exact .syncDrop d t a' t' k hk z _ _ ht ho ht' hsym' hop hs rfl
                  · cases h
                · cases h
            | lift k =>
                simp only [hop] at h
                by_cases hpos : 0 < d.depth <;> simp only [hpos, ↓reduceDIte] at h
                · by_cases hk : k.val + 1 = d.depth <;> simp only [hk, ↓reduceDIte] at h
                  · by_cases hq : t.src = d.topState hpos <;> simp only [hq, ↓reduceDIte] at h
                    · by_cases hs : T'.dir t'.dst = .stay <;> simp only [hs, ↓reduceDIte] at h
                      · simp only [List.mem_singleton] at h; subst h
                        have hd0_eq := d.totalOffset_pop hpos; have hdn := d.totalOffset_add_le
                        have hle : d.totalOffset + (d.topZ hpos).val ≤ compGenPebs n m :=
                          Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ (d.topZ hpos).isLt) _) hdn
                        exact .syncLift d hpos t a' t' k hk hq hle (by omega) (by omega) ht ho ht' hsym' hop hs
                          (by simp only [hq])
                      · cases h
                    · cases h
                  · cases h
                · cases h
          · simp [hsym] at h
  · rcases List.mem_flatMap.mp h2 with ⟨d, _, h⟩; rcases List.mem_flatMap.mp h with ⟨t, ht, h⟩
    rcases List.mem_filterMap.mp h with ⟨q', hqm, h⟩
    have hns : T'.dir q' ≠ .stay := bne_iff_ne.mp (List.mem_filter.mp hqm).2
    cases ho : t.out with
    | nil =>
        cases hdir : T'.dir q' with
        | stay => exact (hns hdir).elim
        | right => simp only [ho, hdir] at h; cases h; exact .simMove d t q' _ _ ht hns (Or.inl ⟨ho, hdir, rfl⟩)
        | left => simp only [ho, hdir] at h; cases h; exact .simMove d t q' _ _ ht hns (Or.inr (Or.inl ⟨ho, hdir, rfl⟩))
    | cons a' rest =>
        cases rest with
        | cons _ _ => simp [ho] at h
        | nil =>
            cases hdir : T'.dir q' with
            | stay => exact (hns hdir).elim
            | right => simp only [ho, hdir] at h; cases h
                       exact .simMove d t q' _ _ ht hns (Or.inr (Or.inr (Or.inl ⟨⟨a', ho⟩, hdir, rfl⟩)))
            | left => simp only [ho, hdir] at h; cases h
                      exact .simMove d t q' _ _ ht hns (Or.inr (Or.inr (Or.inr ⟨⟨a', ho⟩, hdir, rfl⟩)))
  · rcases List.mem_flatMap.mp h3 with ⟨d, _, h⟩; by_cases hd : d.depth < m <;> simp only [hd, ↓reduceDIte] at h
    swap; · cases h
    rcases List.mem_flatMap.mp h with ⟨q, _, h⟩; rcases List.mem_flatMap.mp h with ⟨z, _, h⟩
    rcases List.mem_flatMap.mp h with ⟨step, _, h⟩
    by_cases hstep : step.val ≤ z.val <;> simp only [hstep, ↓reduceDIte] at h; swap; · cases h
    rcases List.mem_flatMap.mp h with ⟨q', _, h⟩; rcases List.mem_append.mp h with h | h
    · rcases mem_headSweepTrans_iff.mp h with ⟨a, ha, rfl⟩; exact .dropLoop d hd q q' z step hstep a _ _ _ ha rfl
    · by_cases hlt : step.val < z.val <;> simp only [hlt, ↓reduceDIte] at h
      · rcases mem_headSweepTrans_iff.mp h with ⟨a, ha, rfl⟩; exact .dropStep d hd q q' z step hlt a _ _ _ _ ha rfl
      · rcases List.mem_flatMap.mp h with ⟨t, ht, h⟩
        cases ho : t.out with
        | nil => simp [ho] at h
        | cons a' rest =>
            cases rest with
            | cons _ _ => simp [ho] at h
            | nil =>
                simp only [ho] at h
                by_cases hq : t.src = q <;> simp only [hq, ↓reduceDIte] at h
                swap; · cases h
                rcases List.mem_filterMap.mp h with ⟨t', ht', h⟩
                by_cases hc : (t'.src == q' && t'.sym == a' && t'.op == .drop ⟨d.depth, hd⟩ &&
                    T'.dir t'.dst == .stay) = true <;> simp only [hc, ↓reduceIte] at h
                · cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  have hp' := (d.push q z hd).totalOffset_add_le; rw [StackDesc.totalOffset_push] at hp'
                  have hcur : d.totalOffset + 2 * z.val + 1 ≤ compGenPebs n m := by have := z.isLt; omega
                  exact .dropFinish d hd q z step (by omega) t a' t' hcur (by omega) (by omega) (by omega)
                    ht ho hq ht' hc.1.1.2 hc.1.2 hc.2 (by simp [hc.1.1.1])
                · cases h
  · rcases List.mem_flatMap.mp h4 with ⟨d, _, h⟩; by_cases hpos : 0 < d.depth <;> simp only [hpos, ↓reduceDIte] at h
    swap; · cases h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_flatMap.mp h with ⟨rem, _, h⟩
      by_cases hrem : rem.val ≤ (d.topZ hpos).val <;> simp only [hrem, ↓reduceDIte] at h; swap; · cases h
      rcases List.mem_flatMap.mp h with ⟨q', _, h⟩; rcases List.mem_append.mp h with h | h
      · rcases mem_headSweepTrans_iff.mp h with ⟨a, ha, rfl⟩; exact .liftLoop d hpos q' rem hrem a _ _ _ ha rfl
      · by_cases hz : 0 < rem.val <;> simp only [hz, ↓reduceDIte] at h
        · rcases mem_headSweepTrans_iff.mp h with ⟨a, ha, rfl⟩; exact .liftStep d hpos q' rem hrem hz a _ _ _ _ ha rfl
        · rcases mem_headSweepTrans_iff.mp h with ⟨a, ha, rfl⟩; exact .liftDone d hpos q' rem (by omega) a _ _ ha rfl
    · rcases List.mem_flatMap.mp h with ⟨t, ht, h⟩
      cases ho : t.out with
      | nil => simp [ho] at h
      | cons a' rest =>
          cases rest with
          | cons _ _ => simp [ho] at h
          | nil =>
              simp only [ho] at h
              by_cases hq : t.src = d.topState hpos <;> simp only [hq, ↓reduceDIte] at h
              swap; · cases h
              rcases List.mem_filterMap.mp h with ⟨t', ht', h⟩
              have hdm : d.levels.length ≤ m := d.hlen; have hpos' : 0 < d.levels.length := hpos
              have hdm1 : d.depth - 1 < m := Nat.lt_of_lt_of_le (Nat.sub_lt hpos' Nat.one_pos) hdm
              by_cases hc : (t'.sym == a' && t'.op == .lift ⟨d.depth - 1, hdm1⟩ &&
                  T'.dir t'.dst == .stay) = true <;> simp only [hc, ↓reduceIte] at h
              · cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                exact .liftFinish d hpos t a' t' _ hdm1 ht ho hq ht' hc.1.1 hc.1.2 hc.2 rfl
              · cases h

/-- Canonical endpoint preservation for `compGenPT` (`Theorem 4.6`). -/
theorem compGenPT_isCanonical {Q Q' α Γ Δ : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq Q'] [DecidableEq Γ]
    {n m : ℕ} {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m}
    (hCan' : T'.IsCanonicalEndpoints) : (compGenPT alphaList T T').IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, fun h => hCan'.2.2.1 (CompGenState.sync.inj h).2.1, fun t'' ht'' => ?_⟩
  cases compGenPT_mem_cases ht'' with
  | syncNop _ _ _ t' _ _ ht' _ _ hbr =>
      rcases hbr with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> subst heq <;>
        exact ⟨fun h => (hCan'.2.2.2 t' ht').1 (by first | exact (CompGenState.sync.inj h).2.1 | cases h),
          fun h => (hCan'.2.2.2 t' ht').2 (CompGenState.sync.inj h).2.1⟩
  | syncDrop _ _ _ t' _ _ _ _ _ _ _ ht' _ _ _ heq =>
      subst heq; exact ⟨fun h => (by cases h), fun h => (hCan'.2.2.2 t' ht').2 (CompGenState.sync.inj h).2.1⟩
  | syncLift _ _ _ _ t' _ _ _ _ _ _ _ _ ht' _ _ _ heq =>
      subst heq; exact ⟨fun h => (by cases h), fun h => (hCan'.2.2.2 t' ht').2 (CompGenState.sync.inj h).2.1⟩
  | simMove _ _ _ _ _ _ _ hbr =>
      rcases hbr with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, hdir, heq⟩ | ⟨_, hdir, heq⟩ <;> subst heq
      · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases hdir.symm.trans ((congrArg T'.dir (CompGenState.sync.inj h).2.1).trans hCan'.1)),
          fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases hdir.symm.trans ((congrArg T'.dir (CompGenState.sync.inj h).2.1).trans hCan'.1)),
          fun h => (by cases h)⟩
  | dropLoop _ _ _ _ _ _ _ _ _ _ _ _ heq => subst heq; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | dropStep _ _ _ _ _ _ _ _ _ _ _ _ _ heq => subst heq; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | dropFinish _ _ _ _ _ _ _ _ t' _ _ _ _ _ _ _ ht' _ _ _ heq =>
      subst heq; exact ⟨fun h => (hCan'.2.2.2 t' ht').1 (CompGenState.sync.inj h).2.1, fun h => (by cases h)⟩
  | liftLoop _ _ _ _ _ _ _ _ _ _ heq => subst heq; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | liftStep _ _ _ _ _ _ _ _ _ _ _ _ heq => subst heq; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | liftDone _ _ _ _ _ _ _ _ _ heq => subst heq; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | liftFinish _ _ _ _ t' _ _ _ _ _ ht' _ _ _ heq =>
      subst heq; exact ⟨fun h => (hCan'.2.2.2 t' ht').1 (CompGenState.sync.inj h).2.1, fun h => (by cases h)⟩

/-- Appending a suffix `[y]` preserves `findPos` on existing elements and on `y`. -/
theorem findPos_append_self_or_mem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (y x : α), x ∈ xs ∨ x = y → findPos (xs ++ [y]) x = findPos xs x
  | [], y, x, hx => by rcases hx with h | rfl; cases h; simp [findPos]
  | z :: zs, y, x, hx => by
      simp only [List.cons_append, findPos]; split_ifs with h
      · rfl
      · congr 1; exact findPos_append_self_or_mem zs y x (hx.elim (fun h1 =>
          Or.inl ((List.mem_cons.mp h1).resolve_left (Ne.symm h))) Or.inr)

/-- Enabled `shiftOpAt d hd op` requires `d ≤ peb.length` if the post-state has length `≥ d`. -/
theorem le_length_of_shiftOpAt_enabled {d n M : ℕ} (hd : d + n ≤ M) (op : PebOp n) (peb : List ℕ) (h : ℕ)
    (hen : (shiftOpAt d hd op).enabled peb h = true) (hl : d ≤ ((shiftOpAt d hd op).apply peb h).length) :
    d ≤ peb.length := by
  (cases op <;> simp_all [shiftOpAt, PebOp.enabled, PebOp.apply]); omega

/-- Syntactic equivalence-class encoding lemma for `dropFinish` (`Theorem 4.6`). -/
theorem dropFinish_enc {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (q : Q) (z : Fin (n + 1))
    (hd : d.depth < m) (peb'' : List ℕ) (h_pos : ℕ) (hlen : peb''.length = d.totalOffset + 2 * z.val + 1)
    (hhd : peb''[d.totalOffset + z.val]'(by omega) = h_pos)
    (hpref : ∀ ℓ (hℓ : ℓ < z.val), peb''[d.totalOffset + ℓ]'(by omega) =
      peb''[(d.push q z hd).totalOffset + ℓ]'(by rw [d.totalOffset_push]; omega)) :
    let d' := d.push q z hd; let peb_pre := peb''.take d.totalOffset ++ peb''.drop d'.totalOffset
    have h1' : d'.totalOffset ≤ peb''.length := by rw [d.totalOffset_push]; omega
    have h1p : d.totalOffset ≤ peb_pre.length := by simp [peb_pre]; omega
    encPebSyn d' peb'' h1' = encPebSyn d peb_pre h1p ++ [encHeadSyn d q peb_pre h_pos h1p] ∧
    encHeadSyn d' q peb'' h_pos h1' = encHeadSyn d q peb_pre h_pos h1p := by
  intro d' peb_pre h1' h1p
  have hd'_off : d'.totalOffset = d.totalOffset + z.val + 1 := d.totalOffset_push q z hd
  have htake : (peb''.take d.totalOffset).length = d.totalOffset := List.length_take_of_le (by omega)
  have hdrop : peb_pre.drop d.totalOffset = peb''.drop d'.totalOffset := by simp [peb_pre, htake]
  let ep := (List.finRange d.depth).map (blockEntry d peb_pre h1p)
  let enew := (q, peb_pre.drop d.totalOffset ++ [h_pos])
  let e' := (List.finRange d'.depth).map (blockEntry d' peb'' h1')
  have hb_top : d'.blockStart d.depth = d.totalOffset :=
    (d.blockStart_push_le q z hd (le_refl _)).trans d.blockStart_depth
  have hdrop_len : peb''.length = d'.totalOffset + z.val := by rw [hd'_off, hlen]; omega
  have htop_z : d'.blockZ d.depth (by simp [d', StackDesc.depth, StackDesc.push]) = z := by
    simp [d', StackDesc.blockZ, StackDesc.push, StackDesc.depth]
  have hent_new : enew = blockEntry d' peb'' h1' ⟨d.depth, by simp [d', StackDesc.depth, StackDesc.push]⟩ := by
    dsimp only [enew]; rw [hdrop, headPair_eq_blockEntry_iff d' q peb'' h_pos h1' (i := d.depth)
      (hi := by simp [d', StackDesc.depth, StackDesc.push])]
    refine ⟨by simp [d', StackDesc.blockState, StackDesc.push, StackDesc.depth],
      (by simpa [htop_z] using hdrop_len), fun ℓ hℓ => ?_, ?_⟩
    · rw [htop_z] at hℓ
      exact ((hpref ℓ hℓ).symm).trans (by congr 1; exact congrArg (· + ℓ) hb_top.symm)
    · refine Eq.trans ?_ hhd; congr 1; rw [hb_top, htop_z]
  have hd'_dep : d'.depth = d.depth + 1 := by simp [d', StackDesc.depth, StackDesc.push]
  have he'_len : e'.length = d.depth + 1 := by simp only [e', List.length_map, List.length_finRange, hd'_dep]
  have hep_len : ep.length = d.depth := by simp only [ep, List.length_map, List.length_finRange]
  have hentries : e' = ep ++ [enew] := by
    apply List.ext_getElem (by simp [he'_len, hep_len]); intro r hr _; rw [he'_len] at hr
    by_cases hrd : r < d.depth
    · have hr' : r < d'.depth := by rw [hd'_dep]; omega
      rw [show e'[r]'(by omega) = blockEntry d' peb'' h1' ⟨r, hr'⟩ by simp [e'],
        show (ep ++ [enew])[r]'(by simp [hep_len]; omega) = blockEntry d peb_pre h1p ⟨r, hrd⟩ by
          rw [List.getElem_append_left (by omega)]; simp [ep]]
      have hz_eq : d'.blockZ r hr' = d.blockZ r hrd := by
        simp [d', StackDesc.blockZ, StackDesc.push, List.getElem_append_left hrd]
      refine Prod.ext (by simp [blockEntry, d', StackDesc.blockState, StackDesc.push, List.getElem_append_left hrd])
        (List.ext_getElem (by simp [blockEntry, hz_eq]) fun ℓ hℓ _ => ?_)
      simp only [blockEntry, List.length_map, List.length_finRange, hz_eq] at hℓ
      have hbs : d'.blockStart r = d.blockStart r := d.blockStart_push_le q z hd (le_of_lt hrd)
      have hlt_off : d.blockStart r + ℓ < d.totalOffset := by have := d.blockStart_add_le hrd; omega
      simp [blockEntry, hbs, peb_pre,
        List.getElem_append_left (by omega : d.blockStart r + ℓ < (peb''.take d.totalOffset).length)]
    · have hr_eq : r = d.depth := by omega
      subst hr_eq
      rw [show e'[d.depth]'(by omega) = blockEntry d' peb'' h1' ⟨d.depth, by simp [d', StackDesc.depth, StackDesc.push]⟩
        by simp [e'], show (ep ++ [enew])[d.depth]'(by simp [hep_len]) = enew by
          rw [List.getElem_append_right (by omega)]; simp [hep_len, ep], ← hent_new]
  refine ⟨List.ext_getElem (by simp [d', StackDesc.depth, StackDesc.push]) fun r hr _ => ?_, ?_⟩
  · simp only [encPebSyn_length, d', StackDesc.depth, StackDesc.push, List.length_append, List.length_singleton] at hr
    by_cases hrd : r < d.depth
    · have hm : blockEntry d peb_pre h1p ⟨r, hrd⟩ ∈ ep := List.mem_map.mpr ⟨⟨r, hrd⟩, List.mem_finRange _, rfl⟩
      have hr' : r < d'.depth := by simp [d', StackDesc.depth, StackDesc.push]; exact hr
      have hb_eq : blockEntry d' peb'' h1' ⟨r, hr'⟩ = blockEntry d peb_pre h1p ⟨r, hrd⟩ := by
        have := congrArg (fun l => l[r]?) hentries
        rw [List.getElem?_eq_getElem (by simp [e', hr']), List.getElem?_append_left (by simp [ep, hrd]),
          List.getElem?_eq_getElem (by simp [ep, hrd])] at this; exact Option.some.inj (by simpa [e', ep] using this)
      rw [List.getElem_append_left (by simp [encPebSyn_length, hrd])]
      simp only [encPebSyn, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        show (List.finRange d'.depth).map (blockEntry d' peb'' h1') = ep ++ [enew] from hentries, hb_eq]
      exact findPos_append_self_or_mem ep enew _ (Or.inl hm)
    · have hr_eq : r = d.depth := by dsimp only [StackDesc.depth] at *; omega
      subst hr_eq
      rw [List.getElem_append_right (by simp [encPebSyn_length])]
      simp only [List.getElem_singleton, encPebSyn, encHeadSyn, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        show (List.finRange d'.depth).map (blockEntry d' peb'' h1') = ep ++ [enew] from hentries, ← hent_new]
      exact findPos_append_self_or_mem ep enew enew (Or.inr rfl)
  · simp only [encHeadSyn, show (List.finRange d'.depth).map (blockEntry d' peb'' h1') = ep ++ [enew] from hentries,
      ← hdrop]; exact findPos_append_self_or_mem ep enew enew (Or.inr rfl)

/-- Lift-operation enabledness on encoded pebble state at `syncLift` (`Theorem 4.6`). -/
theorem liftStart_op_enabled {Q : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m) (hpos : 0 < d.depth)
    (peb'' : List ℕ) (h_pos : ℕ) (hlen : peb''.length = d.totalOffset + (d.topZ hpos).val)
    (hhd : peb''[d.pop.totalOffset + (d.topZ hpos).val]'(by have := d.totalOffset_pop hpos; omega) = h_pos)
    (hpref : ∀ ℓ (hℓ : ℓ < (d.topZ hpos).val), peb''[d.pop.totalOffset + ℓ]'(by have := d.totalOffset_pop hpos; omega) =
      peb''[d.totalOffset + ℓ]'(by omega)) (hm : d.depth - 1 < m) :
    let h1 : d.totalOffset ≤ peb''.length := by omega
    (PebOp.lift ⟨d.depth - 1, hm⟩).enabled
      (encPebSyn d peb'' h1) (encHeadSyn d (d.topState hpos) peb'' h_pos h1) = true := by
  intro h1
  have htop_st : d.blockState (d.depth - 1) (by omega) = d.topState hpos := by
    simp [StackDesc.blockState, StackDesc.topState, List.getLast_eq_getElem, StackDesc.depth]
  have htop_z : d.blockZ (d.depth - 1) (by omega) = d.topZ hpos := by
    simp [StackDesc.blockZ, StackDesc.topZ, List.getLast_eq_getElem, StackDesc.depth]
  have htop_bs : d.blockStart (d.depth - 1) = d.pop.totalOffset := by
    have h1' := d.blockStart_top hpos; have h2' := d.totalOffset_pop hpos; omega
  have hpair : (d.topState hpos, peb''.drop d.totalOffset ++ [h_pos]) =
      blockEntry d peb'' h1 ⟨d.depth - 1, by omega⟩ := by
    rw [headPair_eq_blockEntry_iff]; refine ⟨htop_st, by simp [htop_z, hlen], fun ℓ hℓ => ?_, ?_⟩
    · simp only [htop_z] at hℓ; simpa [htop_bs, htop_z] using (hpref ℓ hℓ).symm
    · simpa [htop_bs, htop_z] using hhd
  simp only [PebOp.enabled, encPebSyn_length, show d.depth - 1 < d.depth by omega, ↓reduceDIte, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  simp only [encPebSyn, encHeadSyn, List.getElem_map, List.getElem_finRange, Fin.cast_mk, hpair]

/-- Forward/reverse enabledness and post-state at `liftFinish` (`Theorem 4.6`). -/
theorem liftFinish_enabled {Q Q' Γ Δ : Type} [DecidableEq Q] {n m : ℕ} (d : StackDesc Q n m)
    (hpos : 0 < d.depth) (peb'' : List ℕ) (h_pos : ℕ) (h1 : d.pop.totalOffset ≤ peb''.length)
    (t' : PebTrans Q' Γ Δ m) (hdm : d.depth - 1 < m) (hop : t'.op = .lift ⟨d.depth - 1, hdm⟩)
    (hsat : (t'.op.transformTest t'.test).sat (encPebSyn d.pop peb'' h1)
      (encHeadSyn d.pop (d.topState hpos) peb'' h_pos h1) = true) :
    let peb_b := encPebSyn d.pop peb'' h1 ++ [encHeadSyn d.pop (d.topState hpos) peb'' h_pos h1]
    let hd_b := encHeadSyn d.pop (d.topState hpos) peb'' h_pos h1
    PebTransducer.enabledAt peb_b hd_b t' = true ∧ t'.op.apply peb_b hd_b = encPebSyn d.pop peb'' h1 ∧
      PebTransducer.revEnabledAt (encPebSyn d.pop peb'' h1) hd_b t' = true := by
  intro peb_b hd_b; have hpop_d : d.pop.depth = d.depth - 1 := by simp [StackDesc.pop, StackDesc.depth]
  have hen_op : t'.op.enabled peb_b hd_b = true := by
    rw [hop]; simp only [PebOp.enabled, peb_b, List.length_append, encPebSyn_length, List.length_singleton,
      hpop_d, show d.depth - 1 < d.depth - 1 + 1 by omega, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨trivial, by rw [List.getElem_append_right (by simp [hpop_d])]; simp [hd_b, hpop_d]⟩
  have happ : t'.op.apply peb_b hd_b = encPebSyn d.pop peb'' h1 := by rw [hop]; simp [peb_b, PebOp.apply]
  have htest : t'.test.sat peb_b hd_b = true := by rwa [← PebOp.sat_transformTest hen_op, happ]
  have hen_t' : PebTransducer.enabledAt peb_b hd_b t' = true := by
    simp [PebTransducer.enabledAt, htest, hen_op, peb_b, hpop_d]; have := d.hlen; omega
  exact ⟨hen_t', happ, PebTransducer.revEnabledAt_iff_exists_enabledAt.mpr ⟨peb_b, hen_t', happ⟩⟩
