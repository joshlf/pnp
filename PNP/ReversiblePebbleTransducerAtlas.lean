/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ReversiblePebbleTransducerCore
import PNP.ReversiblePebbleEqualitySimTheorem
import PNP.ReversiblePebbleCompositionTheorem
import PNP.GI09PebbleTwoWayCore

/-!
# Reversible Pebble Transducers Atlas (`DartoisGG25`, Sections 4–6 & Witness Suite)
This module completes the `DartoisGG25` (`arXiv:2506.11334`, CONCUR 2025) formalization with zero
direct Mathlib imports:
1. **General Composition (`Theorem 4.6`):** Reversibility (`compGenPT_isReversible`), relational
   equivalence (`compGenPT_rel`), and normalized composition (`composeGenPT_thm`).
2. **Section 5 Pebble Constructions (self-contained, with corrected pop/push and final rules):**
   `squaringPT`, `iterRevPT`, `configsKPT` (`Lemma 5.2`), `eqEnrichPT` (`Lemma 5.3`), and
   `simZeroPT` (`Lemma 5.4`), strictly excluding Section 5 non-decidability material.
3. **Reachable-Config `lift-b` Negative Control:** Explicit reachable-configuration failure of
   reverse-determinism when the state-tracking `(q, q', x_k, y_k)` and stack-height `|peb| = y_k - 1`
   guards are omitted.
4. **`GI09PebbleTwoWayCore` Bridges:** `classical2FAToZeroPT` (`2DFA` -> `0-PT`) and
   `pebble2FAToOnePT` (1-pebble `2FA` -> `1-PT`) with canonical endpoints, determinism, and
   exact language preservation.
5. **Unified Theorem Exports & Pure Kernel `decide` Witnesses:** Consolidated entrypoints across
   all modules plus 7 pure kernel `decide` witnesses (zero incomplete proof placeholders).
-/

set_option autoImplicit false

namespace PNP.ReversiblePebbleTransducerAtlas
open PNP.ReversiblePebbleTransducerCore
open PNP.ReversiblePebbleEqualitySimTheorem
open PNP.ReversiblePebbleCompositionTheorem
open PebTransducer (enabledAt revEnabledAt revEnabledAt_iff_exists_enabledAt enabledAt_revTrans_iff)
open List (mem_append mem_flatMap mem_map mem_cons mem_finRange mem_filterMap mem_singleton
  not_mem_nil length_map length_append map_append getElem_map getElem?_eq_getElem
  drop_left' append_assoc length_take_of_le getElem_append_right getElem_append_left
  ne_nil_of_length_pos getLast_eq_getElem map_dropLast)
open Bool (and_eq_true not_eq_true' false_eq_true)
open PebTest (sat sat_and)
open PebOp (enabled applyFin applyFin_map_val sat_transformTest guard_sat_iff)
open Nat (zero_lt_succ succ_le_of_lt)
open Option (isNone_none isNone_some isSome_some isSome_none)
open Fintype (card_congr card_sum card_prod card_fin)

/-! ## Section 1: Completion of General Composition (`Theorem 4.6`) -/
section Sec1
open PebTransducer (Cfg acceptCfg initCfg revTrans)
open StackDesc (depth pop push topState topZ totalOffset_push)
variable {Q Q' α Γ Δ : Type} {n m : ℕ}
private theorem enabledAt_xiBar_T [DecidableEq Q] (d : StackDesc Q n m) (q : Q) {peb : List ℕ} {hd : ℕ} (hle :
    peb.length ≤ compGenPebs n m) {t : PebTrans Q α (Option Γ) n} {ψ : PebTest m} (hsat : (xiBar d q (.and t.test
    t.op.guard) ψ).sat peb hd = true) : ∃ (h1 : d.totalOffset ≤ peb.length), peb.length ≤ d.totalOffset + n ∧ enabledAt
    (peb.drop d.totalOffset) hd t = true ∧ ψ.sat (encPebSyn d peb h1) (encHeadSyn d q peb hd h1) = true := by
  obtain ⟨h1, h2, hφ, hψ⟩ := (xiBar_sat d q _ ψ peb hd hle).mp hsat
  simp only [sat_and, and_eq_true] at hφ; have hlen : (peb.drop d.totalOffset).length ≤ n := by simp; omega
  exact ⟨h1, h2, by simp only [enabledAt, and_eq_true, decide_eq_true_eq]
                    exact ⟨⟨hlen, hφ.1⟩, (guard_sat_iff hlen hd t.op).mp hφ.2⟩, hψ⟩
private theorem enabledAt_shiftOpAt_T {d M : ℕ} (hd : d + n ≤ M) {peb : List ℕ} {hd' : ℕ}
    (h1 : d ≤ peb.length) (h2 : peb.length ≤ d + n) {op : PebOp n} {φ : PebTest n}
    (ht : (shiftTestAt d hd φ).sat peb hd' = true) (ho : (shiftOpAt d hd op).enabled peb hd' = true) :
    (peb.drop d).length ≤ n ∧ φ.sat (peb.drop d) hd' = true ∧ op.enabled (peb.drop d) hd' = true :=
  ⟨by simp; omega, by rwa [← shiftTestAt_sat hd peb hd' h1], by rwa [← shiftOpAt_enabled_iff hd peb hd' h1]⟩
private theorem shiftOpAt_applyFin {d M len : ℕ} (hd : d + n ≤ M) (peb : List (Fin (len + 1))) (h : Fin (len + 1))
    (op : PebOp n) : (shiftOpAt d hd op).applyFin peb h = op.applyFin peb h := by cases op <;> rfl
private theorem shiftOpAt_applyFin_append {d M len : ℕ} (hd : d + n ≤ M) {pref peb : List (Fin (len + 1))}
    {op : PebOp n} {h : Fin (len + 1)} (hen : op.enabled (peb.map Fin.val) h.val = true) :
    (shiftOpAt d hd op).applyFin (pref ++ peb) h = pref ++ op.applyFin peb h := by
  cases op with
  | nop => rfl | drop _ => simp [applyFin, shiftOpAt]
  | lift _ =>
      simp only [enabled, length_map] at hen; split_ifs at hen; simp only [decide_eq_true_eq] at hen
      have hne : peb ≠ [] := ne_nil_of_length_pos (by have := hen.1; omega)
      simp [applyFin, shiftOpAt, List.dropLast_append_of_ne_nil hne]
private theorem T'_nop_enabledAt {t' : PebTrans Q' Γ Δ m} (hop : t'.op = .nop) {peb' : List ℕ} {hd' : ℕ}
    (hlen : peb'.length ≤ m) (hsat : t'.test.sat peb' hd' = true) : enabledAt peb' hd' t' = true := by
  simp [enabledAt, hlen, hsat, hop, enabled]
private theorem dropFinish_T'_en [DecidableEq Q] (d₀ : StackDesc Q n m) (hd₀ : d₀.depth < m) (q₀ : Q) (z₀ : Fin (n + 1))
    {peb : List ℕ} {h : ℕ} {t' : PebTrans Q' Γ Δ m} (hop : t'.op = .drop ⟨d₀.depth, hd₀⟩) (hlen1 : peb.length =
    d₀.totalOffset + 2 * z₀.val + 1) {htgt : d₀.totalOffset + z₀.val < compGenPebs n m} {hp1 : d₀.totalOffset + z₀.val ≤
    compGenPebs n m} {hp2 : d₀.totalOffset + z₀.val + 1 + z₀.val ≤ compGenPebs n m} (hhd1 : (PebTest.headEq
    ⟨d₀.totalOffset + z₀.val, htgt⟩).sat peb h = true) (hpre1 : (pebEqPrefixTest d₀.totalOffset (d₀.totalOffset + z₀.val
    + 1) z₀.val _ hp1 hp2).sat peb h = true) (h1 : (d₀.push q₀ z₀ hd₀).totalOffset ≤ peb.length) (hψ :
    (t'.op.transformTest t'.test).sat (encPebSyn (d₀.push q₀ z₀ hd₀) peb h1) (encHeadSyn (d₀.push q₀ z₀ hd₀) q₀ peb h
    h1) = true) :
    let peb_pre := peb.take d₀.totalOffset ++ peb.drop (d₀.push q₀ z₀ hd₀).totalOffset
    ∃ h1p : d₀.totalOffset ≤ peb_pre.length,
      enabledAt (encPebSyn d₀ peb_pre h1p) (encHeadSyn d₀ q₀ peb_pre h h1p) t' = true ∧
      revEnabledAt (encPebSyn (d₀.push q₀ z₀ hd₀) peb h1) (encHeadSyn (d₀.push q₀ z₀ hd₀) q₀ peb h h1) t' = true := by
  intro peb_pre; rw [pebEqPrefixTest_sat _ _ peb h (by omega) (by omega)] at hpre1
  have hhd' : peb[d₀.totalOffset + z₀.val]'(by omega) = h := by
    simp only [sat] at hhd1; split_ifs at hhd1; exact (of_decide_eq_true hhd1).symm
  have hde := dropFinish_enc d₀ q₀ z₀ hd₀ peb h hlen1 hhd' fun ℓ hℓ => by simpa [totalOffset_push] using hpre1 ℓ hℓ
  have h1p : d₀.totalOffset ≤ peb_pre.length := (by simp [peb_pre]; omega); let hd_a := encHeadSyn d₀ q₀ peb_pre h h1p
  have hen_op : t'.op.enabled (encPebSyn d₀ peb_pre h1p) hd_a = true := by rw [hop]; simp [enabled, encPebSyn_length]
  have happ : t'.op.apply (encPebSyn d₀ peb_pre h1p) hd_a = encPebSyn d₀ peb_pre h1p ++ [hd_a] := by
    rw [hop]; simp [hd_a, PebOp.apply]
  have hen' : enabledAt (encPebSyn d₀ peb_pre h1p) hd_a t' = true := by
    have htest : t'.test.sat (encPebSyn d₀ peb_pre h1p) hd_a = true := by
      rw [← sat_transformTest hen_op, happ, ← hde.1]; dsimp only [hd_a]; rw [← hde.2]; exact hψ
    simp [enabledAt, htest, hen_op, encPebSyn_length]; omega
  exact ⟨h1p, hen', by rw [hde.1, hde.2]; exact revEnabledAt_iff_exists_enabledAt.mpr ⟨_, hen', happ⟩⟩
private theorem syncLift_T'_en [DecidableEq Q] (d₁ : StackDesc Q n m) (hpos : 0 < d₁.depth) {peb : List ℕ} {h : ℕ} {q :
    Q} {t' : PebTrans Q' Γ Δ m} {k : Fin m} (hk : k.val + 1 = d₁.depth) (hq : q = d₁.topState hpos) (hop : t'.op = .lift
    k) (hlen_eq : peb.length = d₁.totalOffset + (d₁.topZ hpos).val) {hslot : d₁.pop.totalOffset + (d₁.topZ hpos).val <
    compGenPebs n m} {hle' : d₁.pop.totalOffset + (d₁.topZ hpos).val ≤ compGenPebs n m} {hle'' : d₁.totalOffset +
    (d₁.topZ hpos).val ≤ compGenPebs n m} (hhead_eq : (PebTest.headEq ⟨d₁.pop.totalOffset + (d₁.topZ hpos).val,
    hslot⟩).sat peb h = true) (hpref_eq : (pebEqPrefixTest d₁.pop.totalOffset d₁.totalOffset (d₁.topZ hpos).val _ hle'
    hle'').sat peb h = true) (h1 : d₁.totalOffset ≤ peb.length) (hψ : t'.test.sat (encPebSyn d₁ peb h1) (encHeadSyn d₁ q
    peb h h1) = true) : enabledAt (encPebSyn d₁ peb h1) (encHeadSyn d₁ q peb h h1) t' = true := by
  have hd0_pop := d₁.totalOffset_pop hpos; rw [pebEqPrefixTest_sat _ _ peb h (by omega) (by omega)] at hpref_eq
  have hhd' : peb[d₁.pop.totalOffset + (d₁.topZ hpos).val]'(by omega) = h := by
    simp only [sat] at hhead_eq; split_ifs at hhead_eq; exact (of_decide_eq_true hhead_eq).symm
  have hm : d₁.depth - 1 < m := by have := k.isLt; omega
  simp only [enabledAt, and_eq_true, decide_eq_true_eq, encPebSyn_length, hψ, hop]; exact ⟨⟨d₁.hlen, trivial⟩, by
    rw [hq, show k = ⟨d₁.depth - 1, hm⟩ from Fin.ext (by dsimp only; omega)]
    exact liftStart_op_enabled d₁ hpos peb h hlen_eq hhd' hpref_eq hm⟩
private theorem ite_headEq_congr {peb : List ℕ} {h a b : ℕ} (hab : a = b) :
    (if _ : a < peb.length then decide (h = peb[a]) else false) =
      if _ : b < peb.length then decide (h = peb[b]) else false := by subst hab; rfl
private theorem liftLoopTgt_succ {d0 d0' z r : ℕ} (hr : 0 < r) :
    liftLoopTgt d0 d0' z r = d0 + (r - 1) := by cases r with | zero => omega | succ _ => rfl
private theorem op_apply_length_le {op : PebOp n} {peb : List ℕ} {h : ℕ}
    (hlen : peb.length ≤ n) (hen : op.enabled peb h = true) : (op.apply peb h).length ≤ n := by
  cases op <;> (simp_all [enabled, PebOp.apply]; try omega)
private theorem revEnabledAt_shiftOpAt {d M : ℕ} (hd : d + n ≤ M) (hrng : d ≤ M) {Q₀ Q₁ α₀ Γ₀ : Type} {q0 q1 : Q₀} {sym
    : Option α₀} {out : List Γ₀} {a₁ a₂ : Q₁} {peb' : List ℕ} {h' : ℕ} {op : PebOp n} {φ : PebTest n} (hrev :
    revEnabledAt peb' h' (⟨a₁, sym, .and (pebRangeTest d (d + n) M hrng) (shiftTestAt d hd φ), shiftOpAt d hd op, out,
    a₂⟩ : PebTrans _ α₀ Γ₀ M) = true) : ∃ peb_pre : List ℕ, d ≤ peb_pre.length ∧ peb_pre.length ≤ d + n ∧ φ.sat
    (peb_pre.drop d) h' = true ∧ op.enabled (peb_pre.drop d) h' = true ∧ op.apply (peb_pre.drop d) h' = peb'.drop d ∧
    (shiftOpAt d hd op).apply peb_pre h' = peb' ∧ revEnabledAt (peb'.drop d) h' (⟨q0, sym, φ, op, out, q1⟩ : PebTrans Q₀
    α₀ Γ₀ n) = true := by
  obtain ⟨peb_pre, hen, happ⟩ := (revEnabledAt_iff_exists_enabledAt).mp hrev
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen; obtain ⟨⟨hle, hsat⟩, hop_en⟩ := hen
  simp only [sat_and, and_eq_true, pebRangeTest_sat hrng peb_pre h' hle] at hsat; obtain ⟨⟨h1, h2⟩, hφ⟩ := hsat
  rw [shiftTestAt_sat hd peb_pre h' h1] at hφ; rw [shiftOpAt_enabled_iff hd peb_pre h' h1] at hop_en
  have happ_d : op.apply (peb_pre.drop d) h' = peb'.drop d :=
    happ ▸ (shiftOpAt_apply_drop hd peb_pre h' h1 op hop_en).symm
  exact ⟨peb_pre, h1, h2, hφ, hop_en, happ_d, happ, (revEnabledAt_iff_exists_enabledAt).mpr ⟨_, by
    simp only [enabledAt, and_eq_true, decide_eq_true_eq]; exact ⟨⟨by simp; omega, hφ⟩, hop_en⟩, happ_d⟩⟩
private theorem enabledAt_of_revTrans_step (t : PebTrans Q α Γ n) {peb peb' : List ℕ} {h : ℕ} (hlen : peb.length ≤ n)
    (hsat : (t.op.transformTest t.test).sat peb h = true) (hrev : t.op.rev.enabled peb h = true) (happ : t.op.rev.apply
    peb h = peb') : enabledAt peb' h t = true := by
  rcases t with ⟨src, sym, test, op, out, dst⟩; dsimp only at *
  cases op with
  | nop => simp only [PebOp.rev, PebOp.transformTest, PebOp.apply] at hsat hrev happ; subst happ
           simp [enabledAt, hlen, hsat, enabled]
  | drop i =>
      simp only [PebOp.rev, enabled, PebOp.apply] at hrev happ; split_ifs at hrev with hi
      simp only [decide_eq_true_eq] at hrev; have hlen' : peb'.length = i.val := by rw [← happ]; simp [hrev.1]
      have hen_op : (PebOp.drop i).enabled peb' h = true := by simp [enabled, hlen']
      have hne : peb ≠ [] := ne_nil_of_length_pos (by omega)
      have happ_b : (PebOp.drop i).apply peb' h = peb := by
        rw [← happ]; dsimp only [PebOp.apply]
        rw [← show peb.getLast hne = h by rw [getLast_eq_getElem]; simp [hrev]]; exact List.dropLast_append_getLast hne
      simp [enabledAt, ← sat_transformTest hen_op, happ_b, hsat, hen_op, hlen', le_of_lt i.isLt]
  | lift i =>
      simp only [PebOp.rev, enabled, decide_eq_true_eq, PebOp.apply] at hrev happ; subst happ
      have hen_op : (PebOp.lift i).enabled (peb ++ [h]) h = true := by simp [enabled, hrev]
      simp [enabledAt, ← sat_transformTest hen_op, PebOp.apply, hsat, hen_op, hrev]; exact succ_le_of_lt i.isLt
private theorem stackDesc_ext_pop {d₁ d₂ : StackDesc Q n m} (h₁ : 0 < d₁.depth) (h₂ : 0 < d₂.depth)
    (hpop : d₁.pop = d₂.pop) (hst : d₁.topState h₁ = d₂.topState h₂) (hz : d₁.topZ h₁ = d₂.topZ h₂) : d₁ = d₂ := by
  have h1 := (d₁.pop_push h₁).symm; have h2 := (d₂.pop_push h₂).symm; cases d₁; cases d₂
  simp only [pop, push, topState, topZ, StackDesc.mk.injEq] at *; rw [h1, h2, hpop, Prod.ext hst hz]
private theorem revEnabledAt_nop_iff {k : ℕ} {peb' : List ℕ} {h' : ℕ} {t : PebTrans Q α Γ k} (hop : t.op = .nop) :
    revEnabledAt peb' h' t = true ↔ peb'.length ≤ k ∧ t.test.sat peb' h' = true := by
  simp [revEnabledAt, hop, PebOp.rev, enabled, PebOp.apply]
private theorem revDrop_headEq_true {M : ℕ} {peb' : List ℕ} {h' : ℕ} {src dst : Q} {sym : Option α} {test : PebTest M}
    {out : List Γ} {idx : Fin M} (hr : revEnabledAt peb' h' ⟨src, sym, test, .drop idx, out, dst⟩ = true) : (if _ :
    idx.val < peb'.length then decide (h' = peb'[idx.val]) else false) = true := by
  obtain ⟨peb0, hen0, happ0⟩ := (revEnabledAt_iff_exists_enabledAt).mp hr
  have hp_en := ((and_eq_true _ _).mp hen0).2; simp only [enabled, decide_eq_true_eq] at hp_en
  have hlen' : peb'.length = idx.val + 1 := by rw [← happ0]; simp [PebOp.apply, hp_en]
  have hg := congrArg (fun l => l[idx.val]?) happ0
  rw [PebOp.apply, getElem?_eq_getElem (by simp [hp_en]), getElem_append_right (by simp [hp_en]),
    getElem?_eq_getElem (by omega)] at hg; simp [hlen', show peb'[idx.val]'(by omega) = h' by simpa [hp_en] using
      hg.symm]
private theorem dropStep_rev_headEq_true {M : ℕ} {peb' : List ℕ} {h' : ℕ} {src dst : Q} {sym : Option α} {out : List Γ}
    {cur : ℕ} {hcur : cur ≤ M} {hcur' : cur < M} {slot : Fin M} (hslot : slot.val < cur) (hr : revEnabledAt peb' h'
    ⟨src, sym, .and (exactStackLenTest cur M hcur) (.headEq slot), .drop ⟨cur, hcur'⟩, out, dst⟩ = true) : (if _ :
    slot.val < peb'.length then decide (h' = peb'[slot.val]) else false) = true := by
  obtain ⟨peb0, hen0, happ0⟩ := (revEnabledAt_iff_exists_enabledAt).mp hr
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen0; obtain ⟨⟨hle0, hsat0⟩, hop0⟩ := hen0
  simp only [sat, exactStackLenTest_sat _ peb0 h' hle0, and_eq_true, enabled, decide_eq_true_eq] at hsat0 hop0
  have hlen' : peb'.length = cur + 1 := by rw [← happ0]; simp [PebOp.apply]; omega
  have hget0 : peb0[slot.val]'(by omega) = h' := by have hh0 := hsat0.2; split_ifs at hh0; exact (of_decide_eq_true
    hh0).symm
  have hg := congrArg (fun l => l[slot.val]?) happ0
  rw [PebOp.apply, getElem?_eq_getElem (by simp; omega), getElem_append_left (by omega),
    getElem?_eq_getElem (by omega)] at hg
  simp [hlen', (Option.some.inj hg.symm).trans hget0, show slot.val < cur + 1 by omega]
private theorem liftStep_rev_headEq_true {M : ℕ} {peb' : List ℕ} {h' : ℕ} {src dst : Q} {sym : Option α} {out : List Γ}
    {cur : ℕ} {s_top s_prv : Fin M} {h1 : cur ≤ M} (hs_prv : s_prv.val < cur - 1) (hs_len : s_top.val = cur - 1) (hr :
    revEnabledAt peb' h' ⟨src, sym, .and (exactStackLenTest cur M h1) (.and (.headEq s_top) (.headEq s_prv)), .lift
    s_top, out, dst⟩ = true) : (if _ : s_prv.val < peb'.length then decide (h' = peb'[s_prv.val]) else false) = true
    := by
  obtain ⟨peb0, hen0, happ0⟩ := (revEnabledAt_iff_exists_enabledAt).mp hr
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen0; obtain ⟨⟨hle0, hsat0⟩, hop0⟩ := hen0
  simp only [sat, exactStackLenTest_sat _ peb0 h' hle0, and_eq_true] at hsat0
  simp only [enabled] at hop0; split_ifs at hop0 with hl0; simp only [decide_eq_true_eq] at hop0
  have hlen' : peb'.length = cur - 1 := by rw [← happ0]; simp [PebOp.apply]; omega
  have hg0 : peb0[s_prv.val]'(by omega) = h' := by have hh0 := hsat0.2.2; split_ifs at hh0; exact (of_decide_eq_true
    hh0).symm
  have hg := congrArg (fun l => l[s_prv.val]?) happ0
  rw [PebOp.apply, getElem?_eq_getElem (by simp; omega), List.getElem_dropLast, getElem?_eq_getElem (by omega)] at hg
  simp [hlen', (Option.some.inj hg.symm).trans hg0, hs_prv]
section CompGenDet
variable [DecidableEq Q] [DecidableEq α] [DecidableEq Q'] [DecidableEq Γ]
section CompGenDetPriv
variable {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m}
private theorem compGenPT_src_sync_spec {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} {peb : List ℕ} {h
    : ℕ} (ht'' : t'' ∈ (compGenPT alphaList T T').trans) (hen : enabledAt peb h t'' = true) {q : Q} {q' : Q'} {d :
    StackDesc Q n m} (hsrc : t''.src = .sync q q' d) : ∃ (t : PebTrans Q α (Option Γ) n) (a' : Option Γ) (t' : PebTrans
    Q' Γ Δ m) (h1 : d.totalOffset ≤ peb.length), t ∈ (wrapPT n T).trans ∧ t.out = [a'] ∧ t.src = q ∧ t.sym = t''.sym ∧
    enabledAt (peb.drop d.totalOffset) h t = true ∧ t' ∈ T'.trans ∧ t'.sym = a' ∧ t'.src = q' ∧ enabledAt (encPebSyn d
    peb h1) (encHeadSyn d q peb h h1) t' = true ∧ ((t'.op = .nop ∧ T'.dir t'.dst = .right ∧ t'' = ⟨.sync q q' d, t.sym,
    xiBar d q t.test t'.test, shiftOpAt d.totalOffset d.totalOffset_add_le t.op, t'.out, .sim t.dst .fwd t'.dst d⟩) ∨
    (t'.op = .nop ∧ T'.dir t'.dst = .left ∧ t'' = ⟨.sync q q' d, t.sym, xiBar d q (.and t.test t.op.guard) t'.test,
    .nop, t'.out, .sim q .bwd t'.dst d⟩) ∨ (t'.op = .nop ∧ T'.dir t'.dst = .stay ∧ t'' = ⟨.sync q q' d, t.sym, xiBar d q
    (.and t.test t.op.guard) t'.test, .nop, t'.out, .sync q t'.dst d⟩) ∨ (∃ (k : Fin m) (_ : k.val = d.depth) (z : Fin
    (n + 1)), ∃ hz_le hz_lt, t'.op = .drop k ∧ T'.dir t'.dst = .stay ∧ peb.length = d.totalOffset + z.val ∧ t'' = ⟨.sync
    q q' d, t.sym, .and (exactStackLenTest (d.totalOffset + z.val) _ hz_le) (xiBar d q (.and t.test t.op.guard)
    t'.test), .drop ⟨d.totalOffset + z.val, hz_lt⟩, [], .dropWait q q' d z ⟨0, zero_lt_succ n⟩⟩) ∨ (∃ (hpos : 0 <
    d.depth) (k : Fin m) (_ : k.val + 1 = d.depth) (_ : q = d.topState hpos), ∃ hle hslot hle', t'.op = .lift k ∧ T'.dir
    t'.dst = .stay ∧ t'' = ⟨.sync q q' d, t.sym, .and (exactStackLenTest (d.totalOffset + (d.topZ hpos).val) _ hle)
    (.and (.headEq ⟨d.pop.totalOffset + (d.topZ hpos).val, hslot⟩) (.and (pebEqPrefixTest d.pop.totalOffset
    d.totalOffset (d.topZ hpos).val _ hle' hle) (xiBar d q (.and t.test t.op.guard) t'.test))), .nop, [], .liftWait q q'
    d (d.topZ hpos)⟩)) := by
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen; rcases hen with ⟨⟨hle, ht_sat⟩, hop_en⟩
  cases compGenPT_mem_cases ht'' with
  | syncNop d₁ t a' t' ht ho ht' hsym' hop hbr =>
      rcases hbr with ⟨hdir, heq⟩ | ⟨hdir, heq⟩ | ⟨hdir, heq⟩ <;> subst heq <;>
        obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hsrc
      · simp only [xiBar, sat_and, and_eq_true, pebRangeTest_sat _ peb h hle] at ht_sat
        obtain ⟨⟨h1, h2⟩, hφ, hψ⟩ := ht_sat; have hen_t := enabledAt_shiftOpAt_T d₁.totalOffset_add_le h1 h2 hφ hop_en
        rw [mapTest_sat_iff d₁ t.src peb h h1 hle] at hψ; exact ⟨t, a', t', h1, ht, ho, rfl, rfl, by
            simp only [enabledAt, and_eq_true, decide_eq_true_eq]; exact ⟨⟨hen_t.1, hen_t.2.1⟩, hen_t.2.2⟩,
          ht', hsym', rfl, T'_nop_enabledAt hop (by simp only [encPebSyn_length]; exact d₁.hlen) hψ, Or.inl ⟨hop, hdir,
            rfl⟩⟩
      · obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hle ht_sat
        exact ⟨t, a', t', h1, ht, ho, rfl, rfl, hen_t, ht', hsym', rfl,
          T'_nop_enabledAt hop (by simp only [encPebSyn_length]; exact d₁.hlen) hψ, Or.inr (Or.inl ⟨hop, hdir, rfl⟩)⟩
      · obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hle ht_sat
        exact ⟨t, a', t', h1, ht, ho, rfl, rfl, hen_t, ht', hsym', rfl, T'_nop_enabledAt hop
          (by simp only [encPebSyn_length]; exact d₁.hlen) hψ, Or.inr (Or.inr (Or.inl ⟨hop, hdir, rfl⟩))⟩
  | syncDrop d₁ t a' t' k hk z hz_le hz_lt ht ho ht' hsym' hop hdir heq =>
      subst heq; obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hsrc
      simp only [sat_and, and_eq_true, exactStackLenTest_sat _ peb h hle] at ht_sat
      obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hle ht_sat.2
      exact ⟨t, a', t', h1, ht, ho, rfl, rfl, hen_t, ht', hsym', rfl,
        by simp [enabledAt, hψ, hop, enabled, encPebSyn_length, hk]; exact d₁.hlen,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, z, hz_le, hz_lt, hop, hdir, ht_sat.1, rfl⟩)))⟩
  | syncLift d₁ hpos t a' t' k hk hq hle' hslot hle'' ht ho ht' hsym' hop hdir heq =>
      subst heq; obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hsrc
      simp only [sat_and, and_eq_true, exactStackLenTest_sat _ peb h hle] at ht_sat
      obtain ⟨hlen_eq, hhead_eq, hpref_eq, hxi⟩ := ht_sat
      obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hle hxi
      exact ⟨t, a', t', h1, ht, ho, rfl, rfl, hen_t, ht', hsym', rfl, syncLift_T'_en d₁ hpos hk hq hop hlen_eq hhead_eq
        hpref_eq h1 hψ, Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, k, hk, hq, hle', hslot, hle'', hop, hdir, rfl⟩)))⟩
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc
  | _ => subst_vars; cases hsrc
private theorem compGenPT_src_sim_spec {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} {peb : List ℕ} {h
    : ℕ} (ht'' : t'' ∈ (compGenPT alphaList T T').trans) (hen : enabledAt peb h t'' = true) {q : Q} {g : GenSimDir} {q'
    : Q'} {d : StackDesc Q n m} (hsrc : t''.src = .sim q g q' d) : ∃ t ∈ (wrapPT n T).trans, ∃ hdn hrng, t.sym = t''.sym
    ∧ ((g = .fwd ∧ T'.dir q' = .right ∧ t.src = q ∧ enabledAt (peb.drop d.totalOffset) h t = true ∧ ((t.out = [] ∧ t'' =
    ⟨.sim q .fwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng) (shiftTestAt d.totalOffset
    hdn t.test), shiftOpAt d.totalOffset hdn t.op, [], .sim t.dst .fwd q' d⟩) ∨ ((∃ a', t.out = [a']) ∧ t'' = ⟨.sim q
    .fwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng) (shiftTestAt d.totalOffset hdn (.and
    t.test t.op.guard)), .nop, [], .sync q q' d⟩))) ∨ (g = .bwd ∧ T'.dir q' = .left ∧ t.dst = q ∧ revEnabledAt (peb.drop
    d.totalOffset) h t = true ∧ ((t.out = [] ∧ t'' = ⟨.sim q .bwd q' d, t.sym, .and (pebRangeTest d.totalOffset
    (d.totalOffset + n) _ hrng) (shiftTestAt d.totalOffset hdn (t.op.transformTest t.test)), shiftOpAt d.totalOffset hdn
    t.op.rev, [], .sim t.src .bwd q' d⟩) ∨ ((∃ a', t.out = [a']) ∧ t'' = ⟨.sim q .bwd q' d, t.sym, .and (pebRangeTest
    d.totalOffset (d.totalOffset + n) _ hrng) (shiftTestAt d.totalOffset hdn (t.op.transformTest t.test)), shiftOpAt
    d.totalOffset hdn t.op.rev, [], .sync t.src q' d⟩)))) := by
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen; rcases hen with ⟨⟨hle, ht_sat⟩, hop_en⟩
  cases compGenPT_mem_cases ht'' with
  | simMove d₁ t r' hdn hrng ht _ hbr =>
      rcases hbr with ⟨ho, hd, heq⟩ | ⟨ho, hd, heq⟩ | ⟨ho, hd, heq⟩ | ⟨ho, hd, heq⟩ <;> subst heq <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := CompGenState.sim.inj hsrc <;>
        simp only [sat_and, and_eq_true, pebRangeTest_sat _ peb h hle] at ht_sat <;>
        obtain ⟨⟨h1, h2⟩, hφ⟩ := ht_sat
      · have he := enabledAt_shiftOpAt_T hdn h1 h2 hφ hop_en; exact ⟨t, ht, hdn, hrng, rfl, Or.inl ⟨rfl, hd, rfl, by
          simp only [enabledAt, and_eq_true, decide_eq_true_eq]; exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩, Or.inl ⟨ho, rfl⟩⟩⟩
      · have he := enabledAt_shiftOpAt_T hdn h1 h2 hφ hop_en; exact ⟨t, ht, hdn, hrng, rfl, Or.inr ⟨rfl, hd, rfl, by
          rw [← enabledAt_revTrans_iff]; simp only [enabledAt, revTrans, and_eq_true, decide_eq_true_eq]
          exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩, Or.inl ⟨ho, rfl⟩⟩⟩
      · simp only [shiftTestAt, sat_and, and_eq_true] at hφ
        rw [shiftTestAt_sat hdn peb h h1, shiftTestAt_sat hdn peb h h1] at hφ
        have hlen : (peb.drop d₁.totalOffset).length ≤ n := by simp; omega
        exact ⟨t, ht, hdn, hrng, rfl, Or.inl ⟨rfl, hd, rfl, by
          simp only [enabledAt, and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hlen, hφ.1⟩, (guard_sat_iff hlen h t.op).mp hφ.2⟩, Or.inr ⟨ho, rfl⟩⟩⟩
      · have he := enabledAt_shiftOpAt_T hdn h1 h2 hφ hop_en; exact ⟨t, ht, hdn, hrng, rfl, Or.inr ⟨rfl, hd, rfl, by
          rw [← enabledAt_revTrans_iff]; simp only [enabledAt, revTrans, and_eq_true, decide_eq_true_eq]
          exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩, Or.inr ⟨ho, rfl⟩⟩⟩
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc
  | _ => subst_vars; cases hsrc
private theorem compGenPT_src_dropWait_det (hDetC : (wrapPT n T).IsDet) (hRev' : T'.IsReversible) {peb : List ℕ} {h : ℕ}
    {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} (ht₁'' : t₁'' ∈ (compGenPT alphaList T
    T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T T').trans) (he₁ : enabledAt peb h t₁'' = true) (he₂ : enabledAt
    peb h t₂'' = true) (hsrc : t₁''.src = t₂''.src) (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d : StackDesc Q n m}
    {z step : Fin (n + 1)} (hs : t₁''.src = .dropWait q q' d z step) : t₁'' = t₂'' := by
  have hs₂ : t₂''.src = .dropWait q q' d z step := hsrc.symm.trans hs
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at he₁ he₂
  obtain ⟨⟨hle, ht₁⟩, _⟩ := he₁; obtain ⟨⟨_, ht₂⟩, _⟩ := he₂; cases compGenPT_mem_cases ht₁''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hs; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hs; done)
    | (rename_i he; subst he; first | (cases hs; done) |
        obtain ⟨rfl, hq₁', rfl, rfl, rfl⟩ := CompGenState.dropWait.inj hs.symm)
  all_goals cases compGenPT_mem_cases ht₂''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hs₂; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hs₂; done)
    | (rename_i he; subst he; first | (cases hs₂; done) |
        obtain ⟨rfl, hq₂', rfl, rfl, rfl⟩ := CompGenState.dropWait.inj hs₂.symm)
  all_goals try (subst hsym; subst hq₁' hq₂'; rfl)
  all_goals try omega
  all_goals simp only [sat_and, exactStackLenTest_sat _ peb h hle, and_eq_true] at ht₁ ht₂
  all_goals try (simp only [sat, not_eq_true'] at ht₁ ht₂; first
    | (rw [ht₁.2.1] at ht₂; simp at ht₂; done) | (rw [ht₂.2.1] at ht₁; simp at ht₁; done)
    | (rw [ite_headEq_congr (b := d.totalOffset + z.val) (by omega)] at ht₁; rw [ht₁.2.1] at ht₂; simp at ht₂; done)
    | (rw [ite_headEq_congr (b := d.totalOffset + z.val) (by omega)] at ht₂; rw [ht₂.2.1] at ht₁; simp at ht₁; done))
  obtain ⟨h1₁, _, hen₁, hψ₁⟩ := enabledAt_xiBar_T _ _ hle ht₁.2.2.2
  obtain ⟨h1₂, _, hen₂, hψ₂⟩ := enabledAt_xiBar_T _ _ hle ht₂.2.2.2
  obtain ⟨_, hen₁', _⟩ := (fun hop => dropFinish_T'_en d _ q z hop ht₁.1 ht₁.2.1 ht₁.2.2.1 h1₁ hψ₁) (by assumption)
  obtain ⟨_, hen₂', _⟩ := (fun hop => dropFinish_T'_en d _ q z hop ht₂.1 ht₂.2.1 ht₂.2.2.1 h1₂ hψ₂) (by assumption)
  have hteq := (fun ht1 ht2 hq1 hq2 => hDetC _ ht1 _ ht2 (Eq.trans (b := q) hq1 (Eq.symm hq2)) hsym ⟨_, _, hen₁, hen₂⟩)
    (by assumption) (by assumption) (by assumption) (by assumption); subst hteq
  have hteq' := (fun ht1' ht2' hsy' =>
    hRev'.1 _ ht1' _ ht2' (hq₁'.symm.trans hq₂') hsy' ⟨_, _, hen₁', by simpa using hen₂'⟩)
    (by assumption) (by assumption) (by simp_all); subst hteq'; rfl
private theorem compGenPT_src_liftWait_det {peb : List ℕ} {h : ℕ} {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ
    (compGenPebs n m)} (ht₁'' : t₁'' ∈ (compGenPT alphaList T T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T
    T').trans) (he₁ : enabledAt peb h t₁'' = true) (he₂ : enabledAt peb h t₂'' = true) (hsrc : t₁''.src = t₂''.src)
    (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d : StackDesc Q n m} {rem : Fin (n + 1)} (hs : t₁''.src = .liftWait
    q q' d rem) : t₁'' = t₂'' := by
  have hs₂ : t₂''.src = .liftWait q q' d rem := hsrc.symm.trans hs
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at he₁ he₂
  obtain ⟨⟨_, ht₁⟩, _⟩ := he₁; obtain ⟨⟨_, ht₂⟩, _⟩ := he₂; cases compGenPT_mem_cases ht₁''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hs; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hs; done)
    | (rename_i he; subst he; first | (cases hs; done) | obtain ⟨_, rfl, rfl, rfl⟩ := CompGenState.liftWait.inj hs.symm)
  all_goals cases compGenPT_mem_cases ht₂''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hs₂; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hs₂; done)
    | (rename_i he; subst he; first | (cases hs₂; done) |
        obtain ⟨_, rfl, rfl, rfl⟩ := CompGenState.liftWait.inj hs₂.symm)
  all_goals try (subst hsym; rfl)
  all_goals try omega
  all_goals simp only [sat, and_eq_true, not_eq_true'] at ht₁ ht₂
  all_goals first
    | (rw [ite_headEq_congr (liftLoopTgt_succ (by assumption : 0 < rem.val))] at ht₁; rw [ht₁.2.1] at ht₂; simp at ht₂)
    | (have hz0 : rem.val = 0 := (by assumption); simp only [liftLoopTgt, hz0] at ht₁; rw [ht₁.2.1] at ht₂; simp at ht₂)
    | (rw [ite_headEq_congr (liftLoopTgt_succ (by assumption : 0 < rem.val))] at ht₂; rw [ht₂.2.1] at ht₁; simp at ht₁)
    | (have hz0 : rem.val = 0 := (by assumption); simp only [liftLoopTgt, hz0] at ht₂; rw [ht₂.2.1] at ht₁; simp at ht₁)
private theorem compGenPT_src_liftDone_det (hDetC : (wrapPT n T).IsDet) (hRev' : T'.IsReversible) {peb : List ℕ} {h : ℕ}
    {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} (ht₁'' : t₁'' ∈ (compGenPT alphaList T
    T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T T').trans) (he₁ : enabledAt peb h t₁'' = true) (he₂ : enabledAt
    peb h t₂'' = true) (hsrc : t₁''.src = t₂''.src) (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d : StackDesc Q n m}
    (hs : t₁''.src = .liftDone q q' d) : t₁'' = t₂'' := by
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at he₁ he₂
  obtain ⟨⟨hle, ht1⟩, _⟩ := he₁; obtain ⟨⟨_, ht2⟩, _⟩ := he₂
  cases compGenPT_mem_cases ht₁'' with
  | liftFinish d₁ hpos₁ t₁ a₁' t₁' _ hdm₁ ht₁m ho₁ hq₁ ht₁' hsy₁' hop₁ _ he₁' =>
      subst he₁'; obtain ⟨_, rfl, rfl⟩ := CompGenState.liftDone.inj hs
      cases compGenPT_mem_cases ht₂'' with
      | liftFinish d₂ hpos₂ t₂ a₂' t₂' _ hdm₂ ht₂m ho₂ hq₂ ht₂' hsy₂' hop₂ _ he₂' =>
          subst he₂'; obtain ⟨_, hsrc', rfl⟩ := CompGenState.liftDone.inj hsrc
          simp only [sat_and, and_eq_true] at ht1 ht2; obtain ⟨h1₁, _, hen1, hψ1⟩ := enabledAt_xiBar_T _ _ hle ht1.2
          obtain ⟨h1₂, _, hen2, hψ2⟩ := enabledAt_xiBar_T _ _ hle ht2.2
          have hteq := hDetC t₁ ht₁m t₂ ht₂m (hq₁.trans hq₂.symm) hsym ⟨_, _, hen1, hen2⟩; subst hteq
          have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
          have ⟨hen1', _, _⟩ := liftFinish_enabled d₁ hpos₁ peb h h1₁ t₁' hdm₁ hop₁ hψ1
          have ⟨hen2', _, _⟩ := liftFinish_enabled d₁ hpos₂ peb h h1₂ t₂' hdm₂ hop₂ hψ2
          have hteq' := hRev'.1 t₁' ht₁' t₂' ht₂' hsrc' (hsy₁'.trans hsy₂'.symm) ⟨_, _, hen1', by simpa using hen2'⟩
          subst hteq'; rfl
      | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc
      | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        cases hsrc
      | _ => subst_vars; cases hsrc
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hs
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hs
  | _ => subst_vars; cases hs
private theorem compGenPT_dst_sync_spec {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} {peb' : List ℕ}
    {h' : ℕ} (ht'' : t'' ∈ (compGenPT alphaList T T').trans) (hrev : revEnabledAt peb' h' t'' = true) {q : Q} {q' : Q'}
    {d : StackDesc Q n m} (hdst : t''.dst = .sync q q' d) : ∃ (t : PebTrans Q α (Option Γ) n) (a' : Option Γ) (h1 :
    d.totalOffset ≤ peb'.length), t ∈ (wrapPT n T).trans ∧ t.out = [a'] ∧ t.src = q ∧ t.sym = t''.sym ∧ enabledAt
    (peb'.drop d.totalOffset) h' t = true ∧ ((∃ t' ∈ T'.trans, t'.sym = a' ∧ t'.op = .nop ∧ T'.dir q' = .stay ∧ t'.dst =
    q' ∧ revEnabledAt (encPebSyn d peb' h1) (encHeadSyn d q peb' h' h1) t' = true ∧ t'' = ⟨.sync q t'.src d, t.sym,
    xiBar d q (.and t.test t.op.guard) t'.test, .nop, t'.out, .sync q q' d⟩) ∨ (T'.dir q' = .right ∧ t'' = ⟨.sim q .fwd
    q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ (le_trans (by omega) d.totalOffset_add_le))
    (shiftTestAt d.totalOffset d.totalOffset_add_le (.and t.test t.op.guard)), .nop, [], .sync q q' d⟩) ∨ (T'.dir q' =
    .left ∧ t'' = ⟨.sim t.dst .bwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ (le_trans
    (by omega) d.totalOffset_add_le)) (shiftTestAt d.totalOffset d.totalOffset_add_le (t.op.transformTest t.test)),
    shiftOpAt d.totalOffset d.totalOffset_add_le t.op.rev, [], .sync q q' d⟩) ∨ (∃ (hpos : 0 < d.depth), ∃ t' ∈
    T'.trans, ∃ (k : Fin m), k.val = d.pop.depth ∧ t'.sym = a' ∧ t'.op = .drop k ∧ T'.dir q' = .stay ∧ t'.dst = q' ∧ q =
    d.topState hpos ∧ revEnabledAt (encPebSyn d peb' h1) (encHeadSyn d q peb' h' h1) t' = true ∧ ∃ (s : Fin (n + 1)),
    s.val = (d.topZ hpos).val ∧ ∃ hcur htgt hp1 hp2, t'' = ⟨.dropWait q t'.src d.pop (d.topZ hpos) s, t.sym, .and
    (exactStackLenTest (d.pop.totalOffset + 2 * (d.topZ hpos).val + 1) _ hcur) (.and (.headEq ⟨d.pop.totalOffset +
    (d.topZ hpos).val, htgt⟩) (.and (pebEqPrefixTest d.pop.totalOffset (d.pop.totalOffset + (d.topZ hpos).val + 1)
    (d.topZ hpos).val _ hp1 hp2) (xiBar d q (.and t.test t.op.guard) (t'.op.transformTest t'.test)))), .nop, t'.out,
    .sync q q' d⟩) ∨ (∃ (d₁ : StackDesc Q n m) (hpos : 0 < d₁.depth), ∃ t' ∈ T'.trans, ∃ (_ : d₁.pop = d) (_ :
    d₁.topState hpos = q) (_ : peb'.length = d.totalOffset + (d₁.topZ hpos).val) (hdm : d₁.depth - 1 < m), ∃ hcur,
    t'.sym = a' ∧ t'.op = .lift ⟨d₁.depth - 1, hdm⟩ ∧ T'.dir q' = .stay ∧ t'.dst = q' ∧ revEnabledAt (encPebSyn d peb'
    h1) (encHeadSyn d q peb' h' h1) t' = true ∧ t'' = ⟨.liftDone q t'.src d₁, t.sym, .and (exactStackLenTest
    (d.totalOffset + (d₁.topZ hpos).val) _ hcur) (xiBar d q (.and t.test t.op.guard) (t'.op.transformTest t'.test)),
    .nop, t'.out, .sync q q' d⟩)) := by
  cases compGenPT_mem_cases ht'' with
  | syncNop d₁ t a' t' ht ho ht' hsym' hop hbr =>
      rcases hbr with ⟨_, he⟩ | ⟨_, he⟩ | ⟨hdir, he⟩ <;> subst he <;> try (cases hdst; done)
      obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hdst; rw [revEnabledAt_nop_iff rfl] at hrev
      obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hrev.1 hrev.2
      exact ⟨t, a', h1, ht, ho, rfl, rfl, hen_t, Or.inl ⟨t', ht', hsym', hop, hdir, rfl,
        (revEnabledAt_nop_iff hop).mpr ⟨by simp only [encPebSyn_length]; exact d₁.hlen, hψ⟩, rfl⟩⟩
  | simMove d₁ t r' hdn hrng ht _ hbr =>
      rcases hbr with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨⟨a', ho⟩, hdir, he⟩ | ⟨⟨a', ho⟩, hdir, he⟩ <;>
        subst he <;> try (cases hdst; done)
      · obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hdst; rw [revEnabledAt_nop_iff rfl] at hrev
        obtain ⟨hle, hsat⟩ := hrev; simp only [sat, pebRangeTest_sat hrng peb' h' hle, and_eq_true] at hsat
        obtain ⟨⟨h1, h2⟩, hφ⟩ := hsat; rw [shiftTestAt_sat hdn peb' h' h1, sat_and, and_eq_true] at hφ
        have hlen : (peb'.drop d₁.totalOffset).length ≤ n := (by simp; omega); exact ⟨t, a', h1, ht, ho, rfl, rfl, by
          simp only [enabledAt, and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hlen, hφ.1⟩, (guard_sat_iff hlen h' t.op).mp hφ.2⟩, Or.inr (Or.inl ⟨hdir, rfl⟩)⟩
      · obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hdst
        obtain ⟨peb_pre, h1p, h2p, hsat_pre, hop_pre, happ_drop, happ_full, _⟩ :=
          revEnabledAt_shiftOpAt hdn hrng (q0 := t.src) (q1 := t.dst) hrev
        have h1 : d₁.totalOffset ≤ peb'.length := by
          have htk := congrArg List.length (happ_full ▸ shiftOpAt_apply_take hdn peb_pre h' h1p t.op.rev hop_pre)
          rw [length_take_of_le h1p] at htk; have : (peb'.take d₁.totalOffset).length ≤ peb'.length := by simp
          omega
        exact ⟨t, a', h1, ht, ho, rfl, rfl, enabledAt_of_revTrans_step t (by simp; omega) hsat_pre hop_pre happ_drop,
          Or.inr (Or.inr (Or.inl ⟨hdir, rfl⟩))⟩
  | dropFinish d₀ hd₀ q₀ z₀ s₀ hsq t a' t' hcur htgt hp1 hp2 ht ho hq ht' hsy' hop hdir he =>
      subst he; obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hdst; rw [revEnabledAt_nop_iff rfl] at hrev
      obtain ⟨hle, hsat⟩ := hrev; simp only [sat_and, exactStackLenTest_sat _ peb' h' hle, and_eq_true] at hsat
      obtain ⟨hlen1, hhd1, hpre1, hxi1⟩ := hsat
      obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T (d₀.push q₀ z₀ hd₀) q₀ hle hxi1
      obtain ⟨_, _, hrev'⟩ := dropFinish_T'_en d₀ hd₀ q₀ z₀ hop hlen1 hhd1 hpre1 h1 hψ
      have hpop : (d₀.push q₀ z₀ hd₀).pop = d₀ := d₀.push_pop q₀ z₀ hd₀
      have hts : (d₀.push q₀ z₀ hd₀).topState (by simp [depth, push]) = q₀ := by simp [topState, push]
      have htz : (d₀.push q₀ z₀ hd₀).topZ (by simp [depth, push]) = z₀ := by simp [topZ, push]
      refine ⟨t, a', h1, ht, ho, hq, rfl, hq ▸ hen_t, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; subst hq
      exact ⟨by simp [depth, push], t', ht', ⟨d₀.depth, hd₀⟩, by simp [hpop], hsy', hop, hdir, rfl,
        hts.symm, hrev', s₀, by simpa [htz] using hsq, by simpa [hpop, htz] using hcur,
        by simpa [hpop, htz] using htgt, by simpa [hpop, htz] using hp1, by simpa [hpop, htz] using hp2,
        by simp [hpop, htz]⟩
  | liftFinish d₁ hpos t a' t' hcur hdm ht ho hq ht' hsy' hop hdir he =>
      subst he; obtain ⟨rfl, rfl, rfl⟩ := CompGenState.sync.inj hdst; rw [revEnabledAt_nop_iff rfl] at hrev
      obtain ⟨hle, hsat⟩ := hrev; simp only [sat_and, exactStackLenTest_sat _ peb' h' hle, and_eq_true] at hsat
      obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁.pop (d₁.topState hpos) hle hsat.2
      have ⟨_, _, hrev'⟩ := liftFinish_enabled d₁ hpos peb' h' h1 t' hdm hop hψ
      exact ⟨t, a', h1, ht, ho, hq, rfl, hen_t, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d₁, hpos, t', ht', rfl, rfl, hsat.1, hdm, hcur, hsy', hop, hdir, rfl, hrev', rfl⟩)))⟩
  | _ => subst_vars; cases hdst
private theorem compGenPT_dst_sim_spec {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} {peb' : List ℕ}
    {h' : ℕ} (ht'' : t'' ∈ (compGenPT alphaList T T').trans) (hrev : revEnabledAt peb' h' t'' = true) {q : Q} {g :
    GenSimDir} {q' : Q'} {d : StackDesc Q n m} (hdst : t''.dst = .sim q g q' d) : ∃ t ∈ (wrapPT n T).trans, ∃ hdn hrng,
    t.sym = t''.sym ∧ ((g = .fwd ∧ T'.dir q' = .right ∧ t.dst = q ∧ revEnabledAt (peb'.drop d.totalOffset) h' t = true ∧
    ((t.out = [] ∧ t'' = ⟨.sim t.src .fwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng)
    (shiftTestAt d.totalOffset hdn t.test), shiftOpAt d.totalOffset hdn t.op, [], .sim q .fwd q' d⟩) ∨ (∃ (a' : Option
    Γ), ∃ t' ∈ T'.trans, t.out = [a'] ∧ t'.sym = a' ∧ t'.op = .nop ∧ t'.dst = q' ∧
              let p0 := (shiftOpAt d.totalOffset d.totalOffset_add_le t.op).rev.apply peb' h'
              ∃ (h1 : d.totalOffset ≤ p0.length), revEnabledAt (encPebSyn d p0 h1)
                (encHeadSyn d t.src p0 h' h1) t' = true ∧ t'' = ⟨.sync t.src t'.src d, t.sym,
                xiBar d t.src t.test t'.test, shiftOpAt d.totalOffset hdn t.op, t'.out, .sim q .fwd q' d⟩))) ∨
       (g = .bwd ∧ T'.dir q' = .left ∧ t.src = q ∧ enabledAt (peb'.drop d.totalOffset) h' t = true ∧
          ((t.out = [] ∧ t'' = ⟨.sim t.dst .bwd q' d, t.sym,
              .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ hrng)
                (shiftTestAt d.totalOffset hdn (t.op.transformTest t.test)),
              shiftOpAt d.totalOffset hdn t.op.rev, [], .sim q .bwd q' d⟩) ∨
           (∃ (a' : Option Γ), ∃ t' ∈ T'.trans, t.out = [a'] ∧ t'.sym = a' ∧ t'.op = .nop ∧ t'.dst = q' ∧
              ∃ (h1 : d.totalOffset ≤ peb'.length),
              revEnabledAt (encPebSyn d peb' h1) (encHeadSyn d t.src peb' h' h1) t' = true ∧
              t'' = ⟨.sync t.src t'.src d, t.sym, xiBar d t.src (.and t.test t.op.guard) t'.test,
                .nop, t'.out, .sim q .bwd q' d⟩)))) := by
  cases compGenPT_mem_cases ht'' with
  | syncNop d₁ t a' t' ht ho ht' hsym' hop hbr =>
      rcases hbr with ⟨hdir, he⟩ | ⟨hdir, he⟩ | ⟨_, he⟩ <;> subst he <;> try (cases hdst; done)
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := CompGenState.sim.inj hdst
        obtain ⟨peb_pre, hen'', happ''⟩ := (revEnabledAt_iff_exists_enabledAt).mp hrev
        simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''; obtain ⟨⟨hle, hsat⟩, hop_en⟩ := hen''
        have hpeb_eq : (shiftOpAt d₁.totalOffset d₁.totalOffset_add_le t.op).rev.apply peb' h' = peb_pre := by
          rw [← happ'']; exact PebOp.rev_apply_cancel hop_en
        rw [xiBar_sat d₁ t.src t.test t'.test peb_pre h' hle] at hsat; obtain ⟨h1, h2, hφ, hψ⟩ := hsat
        have hop_d : t.op.enabled (peb_pre.drop d₁.totalOffset) h' = true := by
          rwa [← shiftOpAt_enabled_iff d₁.totalOffset_add_le peb_pre h' h1 t.op]
        exact ⟨t, ht, d₁.totalOffset_add_le, le_trans (by omega) d₁.totalOffset_add_le, rfl,
          Or.inl ⟨rfl, hdir, rfl, (revEnabledAt_iff_exists_enabledAt).mpr ⟨_, by
              simp only [enabledAt, and_eq_true, decide_eq_true_eq]; exact ⟨⟨by simp; omega, hφ⟩, hop_d⟩,
              by rw [← happ'']; exact (shiftOpAt_apply_drop d₁.totalOffset_add_le peb_pre h' h1 t.op hop_d).symm⟩,
            Or.inr ⟨a', t', ht', ho, hsym', hop, rfl, by rw [hpeb_eq]; exact h1, (revEnabledAt_nop_iff hop).mpr
              ⟨by simp only [encPebSyn_length]; exact d₁.hlen, by simpa [hpeb_eq] using hψ⟩, rfl⟩⟩⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := CompGenState.sim.inj hdst; rw [revEnabledAt_nop_iff rfl] at hrev
        obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d₁ t.src hrev.1 hrev.2
        exact ⟨t, ht, d₁.totalOffset_add_le, le_trans (by omega) d₁.totalOffset_add_le, rfl,
          Or.inr ⟨rfl, hdir, rfl, hen_t, Or.inr ⟨a', t', ht', ho, hsym', hop, rfl, h1,
            (revEnabledAt_nop_iff hop).mpr ⟨by simp only [encPebSyn_length]; exact d₁.hlen, hψ⟩, rfl⟩⟩⟩
  | simMove d₁ t r' hdn hrng ht _ hbr =>
      rcases hbr with ⟨ho, hdir, he⟩ | ⟨ho, hdir, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> subst he <;> try (cases hdst; done)
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := CompGenState.sim.inj hdst
        obtain ⟨_, _, _, _, _, _, _, hrev_t⟩ := revEnabledAt_shiftOpAt hdn hrng (q0 := t.src) (q1 := t.dst) hrev
        exact ⟨t, ht, hdn, hrng, rfl, Or.inl ⟨rfl, hdir, rfl, hrev_t, Or.inl ⟨ho, rfl⟩⟩⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := CompGenState.sim.inj hdst
        obtain ⟨peb_pre, h1p, h2p, hsat_pre, hop_pre, happ_drop, _, _⟩ :=
          revEnabledAt_shiftOpAt hdn hrng (q0 := t.dst) (q1 := t.src) hrev
        exact ⟨t, ht, hdn, hrng, rfl, Or.inr ⟨rfl, hdir, rfl,
          enabledAt_of_revTrans_step t (by simp; omega) hsat_pre hop_pre happ_drop, Or.inl ⟨ho, rfl⟩⟩⟩
  | _ => subst_vars; cases hdst
private theorem compGenPT_dst_dropWait_det (hDetC : (wrapPT n T).IsDet) (hRev' : T'.IsReversible) {peb' : List ℕ} {h' :
    ℕ} {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} (ht₁'' : t₁'' ∈ (compGenPT alphaList T
    T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T T').trans) (hr₁ : revEnabledAt peb' h' t₁'' = true) (hr₂ :
    revEnabledAt peb' h' t₂'' = true) (hdst : t₁''.dst = t₂''.dst) (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d :
    StackDesc Q n m} {z step : Fin (n + 1)} (hd : t₁''.dst = .dropWait q q' d z step) : t₁'' = t₂'' := by
  have hd₂ : t₂''.dst = .dropWait q q' d z step := hdst.symm.trans hd
  have hsync : ∀ {t : PebTrans Q α (Option Γ) n} {t' : PebTrans Q' Γ Δ m} {k : Fin m} {hz_le hz_lt}, k.val = d.depth →
    t'.op = .drop k → revEnabledAt peb' h' (⟨.sync t.src t'.src d, t.sym, .and (exactStackLenTest (d.totalOffset +
    z.val) _ hz_le) (xiBar d t.src (.and t.test t.op.guard) t'.test), .drop ⟨d.totalOffset + z.val, hz_lt⟩, [],
    .dropWait t.src t'.src d z ⟨0, zero_lt_succ n⟩⟩ : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)) = true → ∃
    h1 : d.totalOffset ≤ peb'.dropLast.length, enabledAt (peb'.dropLast.drop d.totalOffset) h' t = true ∧ enabledAt
    (encPebSyn d peb'.dropLast h1) (encHeadSyn d t.src peb'.dropLast h' h1) t' = true := by
    intro t t' k hz_le hz_lt hk hop hr; obtain ⟨peb0, hen, happ⟩ := (revEnabledAt_iff_exists_enabledAt).mp hr
    have hpre : peb0 = peb'.dropLast := by rw [← happ]; simp [PebOp.apply]
    subst hpre; simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and] at hen
    obtain ⟨h1, _, hen_t, hψ⟩ := enabledAt_xiBar_T d t.src hen.1.1 hen.1.2.2
    exact ⟨h1, hen_t, by simp [enabledAt, hψ, hop, enabled, encPebSyn_length, hk]; exact d.hlen⟩
  have hfin_add : ∀ {x y : Fin (n + 1)} {hx hy}, step = (⟨x.val + 1, hx⟩ : Fin (n + 1)) →
      step = (⟨y.val + 1, hy⟩ : Fin (n + 1)) → x = y := fun h1 h2 =>
    Fin.ext (by have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp only at *; omega)
  have hstep_hb : ∀ {q0 q0' s a hc ht hl hc1}, step = (⟨s.val + 1, hl⟩ : Fin (n + 1)) →
      revEnabledAt peb' h' (⟨.dropWait q0 q0' d z s, a, .and (exactStackLenTest (d.totalOffset + z.val + 1 + s.val) _
        hc) (.headEq ⟨d.totalOffset + s.val, ht⟩), .drop ⟨d.totalOffset + z.val + 1 + s.val, hc1⟩, [], .dropWait q0 q0'
        d z ⟨s.val + 1, hl⟩⟩ : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)) = true →
      (if _ : d.totalOffset + (if step.val = 0 then z.val else step.val - 1) < peb'.length then
        decide (h' = peb'[d.totalOffset + (if step.val = 0 then z.val else step.val - 1)]) else false) = true :=
    fun {q0 q0' s _ _ _ _ _} hsq hr => by
      have hse : step.val = s.val + 1 := congrArg Fin.val hsq
      rw [ite_headEq_congr (b := d.totalOffset + s.val) (by split_ifs <;> omega)]
      exact dropStep_rev_headEq_true (slot := ⟨d.totalOffset + s.val, _⟩) (by dsimp only; omega) hr
  cases compGenPT_mem_cases ht₁''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hd; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hd; done)
    | (rename_i he; subst he; first | (cases hd; done) |
        obtain ⟨hq₁, hq₁', rfl, rfl, hsq₁⟩ := CompGenState.dropWait.inj hd.symm)
  all_goals cases compGenPT_mem_cases ht₂''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hd₂; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hd₂; done)
    | (rename_i he; subst he; first | (cases hd₂; done) |
        obtain ⟨hq₂, hq₂', rfl, rfl, hsq₂⟩ := CompGenState.dropWait.inj hd₂.symm)
  all_goals try (subst hsym; subst hq₁ hq₁' hq₂ hq₂' hsq₁ hsq₂; rfl)
  all_goals first
    | (obtain ⟨_, hen₁, hen₁'⟩ := (fun hop hk => hsync hk hop hr₁) (by assumption) (by assumption)
       obtain ⟨_, hen₂, hen₂'⟩ := (fun hop hk => hsync hk hop hr₂) (by assumption) (by assumption)
       have hteq := (fun ht1 ht2 => hDetC _ ht1 _ ht2 (hq₁.symm.trans hq₂) hsym ⟨_, _, hen₁, hen₂⟩)
         (by assumption) (by assumption); subst hteq
       have hteq' := (fun ht1' ht2' hsy' =>
         hRev'.1 _ ht1' _ ht2' (hq₁'.symm.trans hq₂') hsy' ⟨_, _, hen₁', by simpa using hen₂'⟩)
         (by assumption) (by assumption) (by simp_all); subst hteq'; rfl)
    | (have := congrArg Fin.val hsq₁; have := congrArg Fin.val hsq₂; dsimp only at *; omega)
    | (rw [revEnabledAt_nop_iff rfl] at hr₂; simp only [sat, and_eq_true, not_eq_true'] at hr₂
       have h2 := hr₂.2.2.2; rw [ite_headEq_congr (b := d.totalOffset + z.val) (by
         have := congrArg Fin.val hsq₁; have := congrArg Fin.val hsq₂; dsimp only at *; split_ifs <;> omega),
         revDrop_headEq_true hr₁] at h2; cases h2)
    | (rw [revEnabledAt_nop_iff rfl] at hr₁; simp only [sat, and_eq_true, not_eq_true'] at hr₁
       have h1 := hr₁.2.2.2; rw [ite_headEq_congr (b := d.totalOffset + z.val) (by
         have := congrArg Fin.val hsq₁; have := congrArg Fin.val hsq₂; dsimp only at *; split_ifs <;> omega),
         revDrop_headEq_true hr₂] at h1; cases h1)
    | (rw [revEnabledAt_nop_iff rfl] at hr₁; simp only [sat, and_eq_true, not_eq_true'] at hr₁
       subst hsq₁; rw [hstep_hb hsq₂ hr₂] at hr₁; simp at hr₁)
    | (rw [revEnabledAt_nop_iff rfl] at hr₂; simp only [sat, and_eq_true, not_eq_true'] at hr₂
       subst hsq₂; rw [hstep_hb hsq₁ hr₁] at hr₂; simp at hr₂)
    | (obtain rfl := hfin_add hsq₁ hsq₂; subst hsym hq₁ hq₁' hq₂ hq₂'; rfl)
private theorem compGenPT_dst_liftWait_det (hDetC : (wrapPT n T).IsDet) (hRev' : T'.IsReversible) {peb' : List ℕ} {h' :
    ℕ} {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} (ht₁'' : t₁'' ∈ (compGenPT alphaList T
    T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T T').trans) (hr₁ : revEnabledAt peb' h' t₁'' = true) (hr₂ :
    revEnabledAt peb' h' t₂'' = true) (hdst : t₁''.dst = t₂''.dst) (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d :
    StackDesc Q n m} {rem : Fin (n + 1)} (hd : t₁''.dst = .liftWait q q' d rem) : t₁'' = t₂'' := by
  have hd₂ : t₂''.dst = .liftWait q q' d rem := hdst.symm.trans hd
  have hfin_sub : ∀ {x y : Fin (n + 1)} {hx hy}, 0 < x.val → 0 < y.val →
      rem = (⟨x.val - 1, hx⟩ : Fin (n + 1)) → rem = (⟨y.val - 1, hy⟩ : Fin (n + 1)) → x = y := fun _ _ e1 e2 =>
    Fin.ext (by have := congrArg Fin.val e1; have := congrArg Fin.val e2; dsimp only at *; omega)
  have hstep_hb : ∀ {hpos q0' r hc h1 h2 hr' a}, 0 < r.val → rem = (⟨r.val - 1, hr'⟩ : Fin (n + 1)) →
      revEnabledAt peb' h' (⟨.liftWait (d.topState hpos) q0' d r, a, .and (exactStackLenTest (d.totalOffset + r.val) _
        hc) (.and (.headEq ⟨d.totalOffset + (r.val - 1), h1⟩) (.headEq ⟨d.pop.totalOffset + (r.val - 1), h2⟩)), .lift
        ⟨d.totalOffset + (r.val - 1), h1⟩, [], .liftWait (d.topState hpos) q0' d ⟨r.val - 1, hr'⟩⟩ : PebTrans
        (CompGenState Q Q' n m) α Δ (compGenPebs n m)) = true →
      (if _ : d.pop.totalOffset + rem.val < peb'.length then
        decide (h' = peb'[d.pop.totalOffset + rem.val]) else false) = true :=
    fun {hpos _ r hc h1 h2 _ _} hz hrq hr => by
      have hrv : rem.val = r.val - 1 := congrArg Fin.val hrq; have := d.totalOffset_pop hpos
      rw [ite_headEq_congr (b := d.pop.totalOffset + (r.val - 1)) (by omega)]
      exact liftStep_rev_headEq_true (h1 := hc) (s_top := ⟨d.totalOffset + (r.val - 1), h1⟩)
        (s_prv := ⟨d.pop.totalOffset + (r.val - 1), h2⟩) (by dsimp only; omega) (by dsimp only; omega) hr
  cases compGenPT_mem_cases ht₁''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hd; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hd; done)
    | (rename_i he; subst he; first | (cases hd; done) |
        obtain ⟨hq₁, hq₁', rfl, hrq₁⟩ := CompGenState.liftWait.inj hd.symm)
  all_goals cases compGenPT_mem_cases ht₂''
  all_goals first
    | (rename_i hbr; rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hd₂; done)
    | (rename_i hbr; rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hd₂; done)
    | (rename_i he; subst he; first | (cases hd₂; done) |
        obtain ⟨hq₂, hq₂', rfl, hrq₂⟩ := CompGenState.liftWait.inj hd₂.symm)
  all_goals try (subst hsym; subst hq₁' hq₂' hrq₁ hrq₂; rfl)
  all_goals try first
    | (have h1 := congrArg Fin.val hrq₁; have h2 := congrArg Fin.val hrq₂; dsimp only at h1 h2; omega)
    | (rw [revEnabledAt_nop_iff rfl] at hr₁ hr₂; simp only [sat, and_eq_true, not_eq_true'] at hr₁ hr₂
       have h2 := hr₂.2.2.2; rw [ite_headEq_congr (b := d.pop.totalOffset + (d.topZ (by assumption : 0 < d.depth)).val)
         (by have := congrArg Fin.val hrq₁; have := congrArg Fin.val hrq₂; dsimp only at *; omega), hr₁.2.2.1] at h2
       cases h2)
    | (rw [revEnabledAt_nop_iff rfl] at hr₁ hr₂; simp only [sat, and_eq_true, not_eq_true'] at hr₁ hr₂
       have h1 := hr₁.2.2.2; rw [ite_headEq_congr (b := d.pop.totalOffset + (d.topZ (by assumption : 0 < d.depth)).val)
         (by have := congrArg Fin.val hrq₁; have := congrArg Fin.val hrq₂; dsimp only at *; omega), hr₂.2.2.1] at h1
       cases h1)
    | (rw [revEnabledAt_nop_iff rfl] at hr₁; simp only [sat, and_eq_true, not_eq_true'] at hr₁
       subst hrq₁; rw [(fun hz => hstep_hb hz hrq₂ hr₂) (by assumption)] at hr₁; simp at hr₁)
    | (rw [revEnabledAt_nop_iff rfl] at hr₂; simp only [sat, and_eq_true, not_eq_true'] at hr₂
       subst hrq₂; rw [(fun hz => hstep_hb hz hrq₁ hr₁) (by assumption)] at hr₂; simp at hr₂)
    | (obtain rfl := (fun h1 h2 => hfin_sub h1 h2 hrq₁ hrq₂) (by assumption) (by assumption)
       subst hsym hq₁' hq₂'; rfl)
  rw [revEnabledAt_nop_iff rfl] at hr₁ hr₂
  simp only [sat_and, exactStackLenTest_sat _ peb' h' hr₁.1, and_eq_true] at hr₁ hr₂
  obtain ⟨h1₁, _, hen₁, hψ₁⟩ := enabledAt_xiBar_T d _ hr₁.1 hr₁.2.2.2.2
  obtain ⟨h1₂, _, hen₂, hψ₂⟩ := enabledAt_xiBar_T d _ hr₂.1 hr₂.2.2.2.2
  have hteq := (fun ht1 ht2 => hDetC _ ht1 _ ht2 (hq₁.symm.trans hq₂) hsym ⟨_, _, hen₁, hen₂⟩)
    (by assumption) (by assumption); subst hteq; have hpos : 0 < d.depth := by assumption
  have hen₁' := (fun hop hk hqq => syncLift_T'_en d hpos hk hqq hop hr₁.2.1 hr₁.2.2.1 hr₁.2.2.2.1 h1₁ hψ₁)
    (by assumption) (by assumption) (by assumption)
  have hen₂' := (fun hop hk hqq => syncLift_T'_en d hpos hk hqq hop hr₂.2.1 hr₂.2.2.1 hr₂.2.2.2.1 h1₂ hψ₂)
    (by assumption) (by assumption) (by assumption)
  have hteq' := (fun ht1' ht2' hsy' =>
    hRev'.1 _ ht1' _ ht2' (hq₁'.symm.trans hq₂') hsy' ⟨_, _, hen₁', by simpa using hen₂'⟩)
    (by assumption) (by assumption) (by simp_all); subst hteq'; rfl
private theorem compGenPT_dst_liftDone_det {t₁'' t₂'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} (ht₁'' :
    t₁'' ∈ (compGenPT alphaList T T').trans) (ht₂'' : t₂'' ∈ (compGenPT alphaList T T').trans) (hdst : t₁''.dst =
    t₂''.dst) (hsym : t₁''.sym = t₂''.sym) {q : Q} {q' : Q'} {d : StackDesc Q n m} (hd : t₁''.dst = .liftDone q q' d) :
    t₁'' = t₂'' := by
  cases compGenPT_mem_cases ht₁'' with
  | liftDone d₁ _ _ rem₁ hz₁ _ _ _ _ he₁' =>
      subst he₁'; obtain ⟨_, rfl, rfl⟩ := CompGenState.liftDone.inj hd
      cases compGenPT_mem_cases ht₂'' with
      | liftDone _ _ _ rem₂ hz₂ _ _ _ _ he₂' =>
          subst he₂'; obtain ⟨_, rfl, rfl⟩ := CompGenState.liftDone.inj hdst
          have hrm : rem₁ = rem₂ := Fin.ext (hz₁.trans hz₂.symm); subst hrm hsym; rfl
      | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hdst
      | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        cases hdst
      | _ => subst_vars; cases hdst
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hd
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hd
  | _ => subst_vars; cases hd
end CompGenDetPriv
/-- Determinism preservation for `compGenPT` (`Theorem 4.6`, top-level proof). -/
theorem compGenPT_isDet {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m} (hCan :
    T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hRev' : T'.IsReversible) : (compGenPT alphaList T T').IsDet := by
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2
  intro t₁'' ht₁'' t₂'' ht₂'' hsrc hsym ⟨peb, h, he₁, he₂⟩
  cases hs : t₁''.src with
  | sync q q' d =>
      obtain ⟨t₁, a₁', t₁', _, ht₁, ho₁, hq₁, hs₁, hen₁, ht₁', hsy₁, hq₁', hen₁', hbr₁⟩ :=
        compGenPT_src_sync_spec ht₁'' he₁ hs
      obtain ⟨t₂, a₂', t₂', _, ht₂, ho₂, hq₂, hs₂, hen₂, ht₂', hsy₂, hq₂', hen₂', hbr₂⟩ :=
        compGenPT_src_sync_spec ht₂'' he₂ (hsrc.symm.trans hs)
      have hteq := hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm) (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hen₁, hen₂⟩
      subst hteq; have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
      have hteq' := hRev'.1 t₁' ht₁' t₂' ht₂' (hq₁'.trans hq₂'.symm) (hsy₁.trans hsy₂.symm)
        ⟨_, _, hen₁', by simpa using hen₂'⟩; subst hteq'
      rcases hbr₁ with ⟨hop₁, hd₁, rfl⟩ | ⟨hop₁, hd₁, rfl⟩ | ⟨hop₁, hd₁, rfl⟩ |
          ⟨k₁, _, z₁, _, _, hop₁, _, hl₁, rfl⟩ | ⟨_, k₁, _, _, _, _, _, hop₁, _, rfl⟩ <;>
        rcases hbr₂ with ⟨hop₂, hd₂, rfl⟩ | ⟨hop₂, hd₂, rfl⟩ | ⟨hop₂, hd₂, rfl⟩ |
            ⟨k₂, _, z₂, _, _, hop₂, _, hl₂, rfl⟩ | ⟨_, k₂, _, _, _, _, _, hop₂, _, rfl⟩ <;>
        first | rfl | (exfalso; rw [hop₁] at hop₂; cases hop₂ <;> done) |
          (exfalso; rw [hd₁] at hd₂; cases hd₂) | (have hz : z₁ = z₂ := Fin.ext (by omega); subst hz; rfl)
  | sim q g q' d =>
      obtain ⟨t₁, ht₁, _, _, hs₁, hbr₁⟩ := compGenPT_src_sim_spec ht₁'' he₁ hs
      obtain ⟨t₂, ht₂, _, _, hs₂, hbr₂⟩ := compGenPT_src_sim_spec ht₂'' he₂ (hsrc.symm.trans hs)
      rcases hbr₁ with ⟨hg₁, _, hq₁, hen₁, hb₁⟩ | ⟨hg₁, _, hq₁, hen₁, hb₁⟩ <;>
        rcases hbr₂ with ⟨hg₂, _, hq₂, hen₂, hb₂⟩ | ⟨hg₂, _, hq₂, hen₂, hb₂⟩ <;>
        try (rw [hg₁] at hg₂; cases hg₂)
      all_goals
        have hteq := by first | exact hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hen₁, hen₂⟩
                              | exact hRevC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hen₁, hen₂⟩
        subst hteq; rcases hb₁ with ⟨ho₁, rfl⟩ | ⟨⟨_, ho₁⟩, rfl⟩ <;>
          rcases hb₂ with ⟨ho₂, rfl⟩ | ⟨⟨_, ho₂⟩, rfl⟩ <;> first | rfl | simp [ho₁] at ho₂
  | dropWait _ _ _ _ _ => exact compGenPT_src_dropWait_det hDetC hRev' ht₁'' ht₂'' he₁ he₂ hsrc hsym hs
  | liftWait _ _ _ _ => exact compGenPT_src_liftWait_det ht₁'' ht₂'' he₁ he₂ hsrc hsym hs
  | liftDone _ _ _ => exact compGenPT_src_liftDone_det hDetC hRev' ht₁'' ht₂'' he₁ he₂ hsrc hsym hs
/-- Reverse-determinism preservation for `compGenPT` (`Theorem 4.6`). -/
theorem compGenPT_isRevDet {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hRev' : T'.IsReversible) :
    (compGenPT alphaList T T').IsRevDet := by
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2
  intro t₁'' ht₁'' t₂'' ht₂'' hdst hsym ⟨peb', h', hr₁, hr₂⟩
  cases hd : t₁''.dst with
  | sync q q' d =>
      obtain ⟨t₁, a₁', h1₁, ht₁, ho₁, hq₁, hs₁, hen₁, hbr₁⟩ := compGenPT_dst_sync_spec ht₁'' hr₁ hd
      obtain ⟨t₂, a₂', h1₂, ht₂, ho₂, hq₂, hs₂, hen₂, hbr₂⟩ := compGenPT_dst_sync_spec ht₂'' hr₂ (hdst.symm.trans hd)
      have hteq := hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm) (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hen₁, hen₂⟩
      subst hteq; have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
      rcases hbr₁ with ⟨t₁', ht₁', hsy₁', hop₁', hdir₁, hdt₁, hrv₁, rfl⟩ | ⟨hdir₁, rfl⟩ | ⟨hdir₁, rfl⟩ |
          ⟨hpos₁, t₁', ht₁', k₁, _, hsy₁', hop₁', hdir₁, hdt₁, _, hrv₁, s₁, hsq₁, _, _, _, _, rfl⟩ |
          ⟨d₁, hpos₁, t₁', ht₁', hd₁_p, hq₁_p, hlen₁, _, _, hsy₁', hop₁', hdir₁, hdt₁, hrv₁, rfl⟩ <;>
        rcases hbr₂ with ⟨t₂', ht₂', hsy₂', hop₂', hdir₂, hdt₂, hrv₂, rfl⟩ | ⟨hdir₂, rfl⟩ | ⟨hdir₂, rfl⟩ |
            ⟨hpos₂, t₂', ht₂', k₂, _, hsy₂', hop₂', hdir₂, hdt₂, _, hrv₂, s₂, hsq₂, _, _, _, _, rfl⟩ |
            ⟨d₂, hpos₂, t₂', ht₂', hd₂_p, hq₂_p, hlen₂, _, _, hsy₂', hop₂', hdir₂, hdt₂, hrv₂, rfl⟩ <;>
        first | rfl | (rw [hdir₁] at hdir₂; contradiction) |
          (have hteq' := hRev'.2 t₁' ht₁' t₂' ht₂' (hdt₁.trans hdt₂.symm) (hsy₁'.trans hsy₂'.symm)
              ⟨_, _, hrv₁, by simpa using hrv₂⟩; subst hteq'
           first | rfl | (rw [hop₁'] at hop₂'; contradiction) |
             (have hs_eq : s₁ = s₂ := Fin.ext (hsq₁.trans hsq₂.symm); subst hs_eq; rfl) |
             (have hd_eq := stackDesc_ext_pop hpos₁ hpos₂ (hd₁_p.trans hd₂_p.symm)
                (hq₁_p.trans hq₂_p.symm) (Fin.ext (by omega)); subst hd_eq; rfl))
  | sim q g q' d =>
      obtain ⟨t₁, ht₁, _, _, hs₁, hbr₁⟩ := compGenPT_dst_sim_spec ht₁'' hr₁ hd
      obtain ⟨t₂, ht₂, _, _, hs₂, hbr₂⟩ := compGenPT_dst_sim_spec ht₂'' hr₂ (hdst.symm.trans hd)
      rcases hbr₁ with ⟨hg₁, _, hq₁, hr₁_t, hb₁⟩ | ⟨hg₁, _, hq₁, hr₁_t, hb₁⟩ <;>
        rcases hbr₂ with ⟨hg₂, _, hq₂, hr₂_t, hb₂⟩ | ⟨hg₂, _, hq₂, hr₂_t, hb₂⟩ <;>
        try (rw [hg₁] at hg₂; cases hg₂)
      all_goals
        have hteq := by first | exact hRevC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hr₁_t, hr₂_t⟩
                              | exact hDetC t₁ ht₁ t₂ ht₂ (hq₁.trans hq₂.symm)
                                  (hs₁.trans (hsym.trans hs₂.symm)) ⟨_, _, hr₁_t, hr₂_t⟩
        subst hteq
        rcases hb₁ with ⟨ho₁, rfl⟩ | ⟨a₁', t₁', ht₁', ho₁, hsy₁', _, hdt₁', _, hrv₁', rfl⟩ <;>
          rcases hb₂ with ⟨ho₂, rfl⟩ | ⟨a₂', t₂', ht₂', ho₂, hsy₂', _, hdt₂', _, hrv₂', rfl⟩ <;>
          first | rfl | (simp [ho₁] at ho₂; done) | (simp [ho₂] at ho₁; done) |
            (have haeq := (List.cons.inj (ho₁.symm.trans ho₂)).1; subst haeq
             have hteq' := hRev'.2 t₁' ht₁' t₂' ht₂' (hdt₁'.trans hdt₂'.symm) (hsy₁'.trans hsy₂'.symm)
               ⟨_, _, hrv₁', by simpa using hrv₂'⟩; subst hteq'; rfl)
  | dropWait _ _ _ _ _ => exact compGenPT_dst_dropWait_det hDetC hRev' ht₁'' ht₂'' hr₁ hr₂ hdst hsym hd
  | liftWait _ _ _ _ => exact compGenPT_dst_liftWait_det hDetC hRev' ht₁'' ht₂'' hr₁ hr₂ hdst hsym hd
  | liftDone _ _ _ => exact compGenPT_dst_liftDone_det ht₁'' ht₂'' hdst hsym hd
/-- Full reversibility preservation for `compGenPT` (`Theorem 4.6`). -/
theorem compGenPT_isReversible {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m}
    (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hRev' : T'.IsReversible) : (compGenPT alphaList T
    T').IsReversible :=
  ⟨compGenPT_isDet hCan hRev hRev', compGenPT_isRevDet hCan hRev hRev'⟩
end CompGenDet
section CycleHelpers
variable {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m} {u : List α} {v : List Γ}
private theorem mem_qPList_of_mem [DecidableEq Q'] {t' : PebTrans Q' Γ Δ m} (ht' : t' ∈ T'.trans) :
    t'.src ∈ (T'.start :: T'.accept :: T'.trans.flatMap fun e => [e.src, e.dst]).dedup ∧
    t'.dst ∈ (T'.start :: T'.accept :: T'.trans.flatMap fun e => [e.src, e.dst]).dedup := by
  simp only [List.mem_dedup, mem_cons, mem_flatMap]
  exact ⟨Or.inr (Or.inr ⟨t', ht', by simp⟩), Or.inr (Or.inr ⟨t', ht', by simp⟩)⟩
private theorem mem_qMove_of_mem [DecidableEq Q'] {t' : PebTrans Q' Γ Δ m} (ht' : t' ∈ T'.trans)
    (q' : Q') (hq : q' = t'.src ∨ q' = t'.dst) (hns : T'.dir q' ≠ .stay) :
    q' ∈ (T'.trans.flatMap fun e => [e.src, e.dst]).filter fun r => T'.dir r != .stay := by
  simp only [List.mem_filter, mem_flatMap, bne_iff_ne, ne_eq]
  exact ⟨⟨t', ht', hq.elim (fun h => by simp [h]) (fun h => by simp [h])⟩, hns⟩
private theorem descOf_mem_allDescs [DecidableEq Q] (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1))) (hlen :
    peb'.length ≤ m) : descOf cyc peb' hlen ∈ StackDesc.allDescs (compGenQList T) n m := by
  refine StackDesc.mem_allDescs (descOf cyc peb' hlen) fun p hp => ?_
  simp only [descOf, mem_map] at hp; obtain ⟨r, _, rfl⟩ := hp; exact cyc_state_mem_qList cyc (cyc.emitIdx r)
private def fwdArcPosGen (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) : Fin cyc.len :=
  ⟨((cyc.emitIdx j).val + k) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩
private def fwdDistGen (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) : ℕ :=
  if h : j.val + 1 < v.length + 1 then (cyc.emitIdx ⟨j.val + 1, h⟩).val - (cyc.emitIdx j).val
  else cyc.len - (cyc.emitIdx j).val
private theorem one_le_fwdDistGen (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) : 1 ≤ fwdDistGen cyc j := by
  dsimp only [fwdDistGen]; split_ifs with h
  · have := cyc.emitIdx_mono (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self j.val); omega
  · have := (cyc.emitIdx j).isLt; omega
private theorem fwdArcPosGen_zero (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) :
    fwdArcPosGen cyc j 0 = cyc.emitIdx j :=
  Fin.ext (by dsimp only [fwdArcPosGen]; rw [Nat.add_zero, Nat.mod_eq_of_lt (cyc.emitIdx j).isLt])
private theorem fwdArcPosGen_fwdDist (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) :
    fwdArcPosGen cyc j (fwdDistGen cyc j) = cyc.emitIdx (moveHead .right j) := by
  apply Fin.ext; dsimp only [fwdArcPosGen, fwdDistGen, moveHead]; split_ifs with h
  · have hle := le_of_lt (cyc.emitIdx_mono (show j < ⟨j.val + 1, h⟩ from Nat.lt_succ_self j.val))
    rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt (cyc.emitIdx ⟨j.val + 1, h⟩).isLt]
  · rw [Nat.add_sub_of_le (le_of_lt (cyc.emitIdx j).isLt), Nat.mod_self, cyc.emitIdx_zero]
private theorem fwdArcPosGen_succ_eq_nextCyc (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) :
    fwdArcPosGen cyc j (k + 1) = nextCyc cyc (fwdArcPosGen cyc j k) := by
  apply Fin.ext; dsimp only [fwdArcPosGen, nextCyc]
  rw [Nat.add_mod (((cyc.emitIdx j).val + k) % cyc.len) 1, Nat.mod_mod_of_dvd _ (dvd_refl _),
    ← Nat.add_mod, Nat.add_assoc]
private theorem fwdArcPosGen_silent (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < fwdDistGen cyc j) : (cyc.tr (fwdArcPosGen cyc j k)).out = [] := by
  apply cyc.silent_out; intro j' heq; dsimp only [fwdDistGen] at hkd
  have hlt : (cyc.emitIdx j).val + k < cyc.len := by
    split_ifs at hkd with h <;> [(have := (cyc.emitIdx ⟨j.val + 1, h⟩).isLt; omega); omega]
  have hev : (cyc.emitIdx j').val = (cyc.emitIdx j).val + k := (Nat.mod_eq_of_lt hlt).symm ▸ congrArg Fin.val heq
  have hj_lt : j < j' := by by_contra hle; have := cyc.emitIdx_mono.monotone (not_lt.mp hle); omega
  split_ifs at hkd with h
  · have := cyc.emitIdx_mono.monotone (show (⟨j.val + 1, h⟩ : Fin (v.length + 1)) ≤ j' from Fin.mk_le_mk.mpr hj_lt)
    omega
  · have := cyc.emitIdx_mono.monotone (show j' ≤ j from Fin.mk_le_mk.mpr (by omega)); omega
private theorem cycBwdStepCfg (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (k : ℕ) : moveHead (T.dir (cyc.cfg
    (fwdArcPosGen cyc j (k + 1))).state).rev (cyc.cfg (fwdArcPosGen cyc j (k + 1))).head = (cyc.cfg (fwdArcPosGen cyc j
    k)).head ∧ (cyc.tr (fwdArcPosGen cyc j k)).op.rev.applyFin (cyc.cfg (fwdArcPosGen cyc j (k + 1))).peb (cyc.cfg
    (fwdArcPosGen cyc j k)).head = (cyc.cfg (fwdArcPosGen cyc j k)).peb ∧ (cyc.tr (fwdArcPosGen cyc j k)).src = (cyc.cfg
    (fwdArcPosGen cyc j k)).state := by
  have hst := cyc.step_cyc (fwdArcPosGen cyc j k)
  rw [show (⟨((fwdArcPosGen cyc j k).val + 1) % cyc.len, Nat.mod_lt _ (by have := cyc.len_ge; omega)⟩ : Fin cyc.len) =
      fwdArcPosGen cyc j (k + 1) from (fwdArcPosGen_succ_eq_nextCyc cyc j k).symm] at hst
  exact ⟨by rw [hst.2.2.2.2]; exact moveHead_rev_cancel _ _,
    by rw [hst.2.2.2.2]; exact PebOp.rev_applyFin_cancel ((and_eq_true _ _).mp hst.2.2.2.1).2, hst.2.1.symm⟩
private def syncCfgGen (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') (peb' : List (Fin (v.length + 1)))
    (hlen : peb'.length ≤ m) : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length :=
  ⟨.sync (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen),
    encPebBlocks cyc peb' ++ (cyc.cfg (cyc.emitIdx j)).peb, (cyc.cfg (cyc.emitIdx j)).head⟩
private def simFwdCfgGen (cyc : CycleRun n T u v) (i : Fin cyc.len) (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen :
    peb'.length ≤ m) : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length :=
  ⟨.sim (cyc.cfg i).state .fwd q' (descOf cyc peb' hlen), encPebBlocks cyc peb' ++ (cyc.cfg i).peb, (cyc.cfg i).head⟩
private def simBwdCfgGen (cyc : CycleRun n T u v) (i : Fin cyc.len) (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen :
    peb'.length ≤ m) : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length :=
  ⟨.sim (cyc.cfg i).state .bwd q' (descOf cyc peb' hlen), encPebBlocks cyc peb' ++ (cyc.cfg i).peb,
    moveHead (T.dir (cyc.cfg i).state).rev (cyc.cfg i).head⟩
private theorem encPebBlocks_append_single (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1)))
    (r : Fin (v.length + 1)) : encPebBlocks cyc (peb' ++ [r]) =
      encPebBlocks cyc peb' ++ ((cyc.cfg (cyc.emitIdx r)).peb ++ [(cyc.cfg (cyc.emitIdx r)).head]) := by
  simp [encPebBlocks, List.flatMap_append]
private theorem getElem_append_mid {β : Type} (a b c : List β) {d0 i : ℕ} (ha : a.length = d0) (hi : i < b.length) :
    (a ++ b ++ c)[d0 + i]'(by simp; omega) = b[i]'hi := by
  have hg : (a ++ b ++ c)[d0 + i]? = some (b[i]'hi) := by
    rw [append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; simp [ha]
  exact Option.some.inj ((getElem?_eq_getElem (by simp; omega)).symm.trans hg)
private theorem pebEqPrefix_append_self {M len d0 z : ℕ} (a b : List (Fin (len + 1))) (x : Fin (len + 1))
    (ha : a.length = d0) (hb : b.length = z) (h1 : d0 + z ≤ M) (h2 : d0 + z + 1 + z ≤ M) (hd : ℕ) :
    (pebEqPrefixTest d0 (d0 + z + 1) z M h1 h2).sat ((a ++ b ++ [x] ++ b).map Fin.val) hd = true := by
  rw [pebEqPrefixTest_sat _ _ _ _ (by simp; omega) (by simp; omega)]; intro ℓ hℓ; simp only [getElem_map]
  rw [show (a ++ b ++ [x] ++ b)[d0 + ℓ]'(by simp; omega) = b[ℓ]'(by omega) by
    simpa [append_assoc] using getElem_append_mid a b ([x] ++ b) ha (by omega)]
  rw [getElem_append_right (by simp; omega)]; congr 2; simp [ha, hb]; omega
private theorem sweep_loop_sat {len i1 i2 : ℕ} (M N : ℕ) (peb : List (Fin (len + 1))) (hN : N ≤ M) (hlen : peb.length =
    N) {hi1 : i1 < peb.length} {hi2 : i2 < peb.length} {tgt prv hw : Fin (len + 1)} (h1 : peb[i1]'hi1 = tgt) (h2 :
    peb[i2]'hi2 = prv) (hne1 : hw ≠ prv) (hne2 : hw ≠ tgt) (hi1M : i1 < M) (hi2M : i2 < M) : ((exactStackLenTest N M
    hN).and ((PebTest.not (.headEq ⟨i1, hi1M⟩)).and (.not (.headEq ⟨i2, hi2M⟩)))).sat (peb.map Fin.val) hw.val = true
    := by
  have hp_le : (peb.map Fin.val).length ≤ M := by rw [length_map, hlen]; exact hN
  simp only [sat_and, and_eq_true, exactStackLenTest_sat _ _ _ hp_le, length_map]
  exact ⟨hlen, by simp [sat, hi1, h1, show hw.val ≠ tgt.val from fun h => hne2 (Fin.ext h)],
    by simp [sat, hi2, h2, show hw.val ≠ prv.val from fun h => hne1 (Fin.ext h)]⟩
private theorem xiBar_enc_sat [DecidableEq Q] (hCan : T.IsCanonicalEndpoints) (hRev : T.IsRevDet)
    (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m)
    (j : Fin (v.length + 1)) (φ : PebTest m) (hφ : φ.sat (peb'.map Fin.val) j.val = true) :
    let i := cyc.emitIdx j; let t := cyc.tr i
    (xiBar (descOf cyc peb' hlen) (cyc.cfg i).state (.and t.test t.op.guard) φ).sat
      ((encPebBlocks cyc peb' ++ (cyc.cfg i).peb).map Fin.val) (cyc.cfg i).head.val = true := by
  intro i t; have hd_tot := descOf_totalOffset cyc peb' hlen
  have hle : ((encPebBlocks cyc peb' ++ (cyc.cfg i).peb).map Fin.val).length ≤ compGenPebs n m := by
    have := (descOf cyc peb' hlen).totalOffset_add_le; have := cyc_peb_le cyc i; simp; omega
  rw [xiBar_sat _ _ _ _ _ _ hle]
  refine ⟨by simp [hd_tot], by simp [hd_tot]; exact cyc_peb_le cyc i, ?_,
    by simpa [map_append] using (mapTest_encPebBlocks hCan hRev cyc peb' hlen j φ).trans hφ⟩
  rw [map_append, drop_left' (by simp [hd_tot])]; have hen := (cyc.step_cyc i).2.2.2.1
  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen
  simp only [sat, and_eq_true]; exact ⟨hen.1.2, (guard_sat_iff hen.1.1 _ _).mpr hen.2⟩
private theorem pebRange_shift_enabledAt {M len d : ℕ} {S : Type} (hd : d + n ≤ M) (hrng : d ≤ M) {a b : List (Fin (len
    + 1))} (ha : a.length = d) (hb : b.length ≤ n) (h : Fin (len + 1)) {s₁ s₂ : S} {sym : Option α} {φ : PebTest n} {op
    : PebOp n} {out : List Δ} (hφ : φ.sat (b.map Fin.val) h.val = true) (hop : op.enabled (b.map Fin.val) h.val = true)
    : enabledAt ((a ++ b).map Fin.val) h.val (⟨s₁, sym, .and (pebRangeTest d (d + n) M hrng) (shiftTestAt d hd φ),
    shiftOpAt d hd op, out, s₂⟩ : PebTrans S α Δ M) = true := by
  have hle : ((a ++ b).map Fin.val).length ≤ M := by simp [ha]; omega
  simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, pebRangeTest_sat hrng _ _ hle]
  exact ⟨⟨hle, ⟨by simp [ha], by simp [ha]; omega⟩,
      by rwa [shiftTestAt_sat hd _ _ (by simp [ha]), map_append, drop_left' (by simp [ha])]⟩,
    by rwa [shiftOpAt_enabled_iff hd _ _ (by simp [ha]), map_append, drop_left' (by simp [ha])]⟩
end CycleHelpers
section CompGenRel
variable [DecidableEq Q] [DecidableEq α] [DecidableEq Q'] [DecidableEq Γ]
section CompGenRelPriv
variable {alphaList : List α} {T : PebTransducer Q α (Option Γ) n} {T' : PebTransducer Q' Γ Δ m}
variable {u : List α} {v : List Γ}
private theorem has_accepting_T_of_compGenPT (hCan : T.IsCanonicalEndpoints) (hHead : IsHeadEndmarked T)
    (hCan' : T'.IsCanonicalEndpoints) (hFull' : IsFullRead T') {w : List Δ}
    (hr : (compGenPT alphaList T T').AcceptingRun u w) : ∃ v : List Γ, (u, none :: v.map some) ∈ T.rel := by
  let P := compGenPT alphaList T T'; rcases hFull' with ⟨scan, _, hscan_a, hscan_dir, hstart_rules, hscan_rules, _⟩
  have hxi_en : ∀ {t : PebTrans Q α (Option Γ) n} {t' : PebTrans Q' Γ Δ m} {peb : List ℕ} {h : ℕ},
      enabledAt peb h (⟨.sync t.src t'.src StackDesc.empty, t.sym, xiBar (StackDesc.empty : StackDesc Q n m) t.src
        t.test t'.test, shiftOpAt (StackDesc.empty : StackDesc Q n m).totalOffset (StackDesc.empty : StackDesc Q n
        m).totalOffset_add_le t.op, t'.out, .sim t.dst .fwd t'.dst StackDesc.empty⟩ : PebTrans (CompGenState Q Q' n m) α
        Δ (compGenPebs n m)) = true →
      enabledAt peb h t = true := fun {t _ peb h} hen => by
    simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen ⊢
    obtain ⟨h1, h2, hφ, _⟩ := (xiBar_sat (StackDesc.empty : StackDesc Q n m) _ _ _ _ _ hen.1.1).mp hen.1.2
    have hop := hen.2; rw [shiftOpAt_enabled_iff (StackDesc.empty : StackDesc Q n m).totalOffset_add_le _ _ h1] at hop
    simpa [StackDesc.empty, StackDesc.totalOffset] using And.intro (And.intro h2 hφ) hop
  have hinv : ∀ {c'' cEnd : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length} {wrem}, P.Run u c'' cEnd wrem → cEnd
    = P.acceptCfg u → (c'' = P.initCfg u ∨ ∃ c : Cfg Q n u.length, ∃ acc : List Γ, c.state ≠ T.start ∧ T.Run u
    (T.initCfg u) c (none :: acc.map some) ∧ (c'' = ⟨.sim c.state .fwd scan .empty, c.peb, c.head⟩ ∨ c'' = ⟨.sync
    c.state scan .empty, c.peb, c.head⟩)) → ∃ v : List Γ, (u, none :: v.map some) ∈ T.rel := by
    intro c'' cEnd wrem hrun; induction hrun with
    | nil _ =>
        rintro rfl (h0 | ⟨c, _, _, _, hsim | hsync⟩)
        · exact (hCan'.2.2.1 (CompGenState.sync.inj (congrArg Cfg.state h0)).2.1.symm).elim
        · simp [P, compGenPT, acceptCfg] at hsim
        · exact (hscan_a (CompGenState.sync.inj (congrArg Cfg.state hsync)).2.1.symm).elim
    | @step c₁'' c₂'' c₃'' t'' w' hs _ ih =>
        rintro rfl (rfl | ⟨c, acc, hc_ns, hrun_c, hsim | hsync⟩) <;> rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
        · cases compGenPT_mem_cases ht'' with
          | syncNop _ t a' t' ht ho ht' hsym' _ hbr =>
              rcases hbr with ⟨hdir, rfl⟩ | ⟨hdir, rfl⟩ | ⟨hdir, rfl⟩ <;>
                obtain ⟨ht_src, ht'_src, rfl⟩ := CompGenState.sync.inj hsrc''.symm <;>
                obtain ⟨ht'_sym, _, _, ht'_dst⟩ := hstart_rules t' ht' ht'_src
              · obtain rfl := hsym'.symm.trans ht'_sym
                have ht_m : t ∈ T.trans := (mem_cons.mp ht).elim (fun h0 => by subst h0; simp [wrapTrans] at ho) id
                let cN : Cfg Q n u.length :=
                  ⟨t.dst, t.op.applyFin [] ⟨0, zero_lt_succ _⟩, moveHead (T.dir t.dst) ⟨0, zero_lt_succ _⟩⟩
                exact ih rfl (Or.inr ⟨cN, [], (hCan.2.2.2 t ht_m).1,
                  by simpa [ho] using PebTransducer.Run.single (⟨ht_m, ht_src.symm,
                    by simpa [P, compGenPT, initCfg] using hsym'', hxi_en hen'', rfl⟩ : T.Step u (T.initCfg u) t cN),
                  Or.inl (by rw [hc2'']; simp [cN, ht'_dst, initCfg, shiftOpAt_applyFin, P, compGenPT])⟩)
              · rw [ht'_dst, hscan_dir] at hdir; cases hdir
              · rw [ht'_dst, hscan_dir] at hdir; cases hdir
          | syncDrop _ _ _ t' _ _ _ _ _ _ _ ht' _ _ hdir he =>
              subst he; obtain ⟨_, ht'_src, _⟩ := CompGenState.sync.inj hsrc''.symm
              obtain ⟨_, _, _, ht'_dst⟩ := hstart_rules t' ht' ht'_src; rw [ht'_dst, hscan_dir] at hdir; cases hdir
          | syncLift _ hpos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he =>
              subst he; obtain ⟨_, _, rfl⟩ := CompGenState.sync.inj hsrc''.symm; cases hpos
          | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            cases hsrc''
          | _ => subst_vars; cases hsrc''
        · subst hsim; cases compGenPT_mem_cases ht'' with
          | simMove _ t _ hdn hrng ht _ hbr =>
              rcases hbr with ⟨ho, hdir, rfl⟩ | ⟨_, hdir, rfl⟩ | ⟨⟨_, _⟩, hdir, rfl⟩ | ⟨_, hdir, rfl⟩ <;>
                try cases hsrc''
              · obtain ⟨hcs, _, hq', rfl⟩ := CompGenState.sim.inj hsrc''.symm; subst hq'
                simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''; obtain ⟨⟨hle, hsat⟩, hop_en⟩ := hen''
                simp only [sat, pebRangeTest_sat hrng _ _ hle, and_eq_true] at hsat
                have he := enabledAt_shiftOpAt_T hdn hsat.1.1 hsat.1.2 hsat.2 hop_en
                have hen_t : enabledAt (c.peb.map Fin.val) c.head.val t = true := by
                  simp only [enabledAt, and_eq_true, decide_eq_true_eq]
                  simpa [StackDesc.empty, StackDesc.totalOffset] using And.intro (And.intro he.1 he.2.1) he.2.2
                rcases mem_cons.mp ht with rfl | ht_m
                · have hpeb0 : c.peb = [] := by
                    simp only [wrapTrans, enabledAt, and_eq_true, decide_eq_true_eq, PebTest.sat_pebEmpty_iff] at hen_t
                    exact List.length_eq_zero_iff.mp (hen_t.1.2.elim
                      (fun _ => by have := hen_t.1.1; simp at this; omega) (fun h0 => by simp [List.map_eq_nil_iff.mp
                        h0]))
                  have hhead0 : c.head = ⟨0, zero_lt_succ u.length⟩ :=
                    Fin.ext <| (readCirc_eq_none_iff u c.head).mp (by simpa [wrapTrans] using hsym'')
                  have hc_acc : c = T.acceptCfg u := by
                    cases c; simp only at hcs hpeb0 hhead0; subst hcs hpeb0 hhead0; rfl
                  rw [hc_acc] at hrun_c; exact ⟨acc, hrun_c⟩
                · exact ih rfl (Or.inr ⟨⟨t.dst, t.op.applyFin c.peb c.head, moveHead (T.dir t.dst) c.head⟩, acc,
                    (hCan.2.2.2 t ht_m).1, by simpa [ho] using hrun_c.append (.single ⟨ht_m, hcs.symm, hsym'', hen_t,
                      rfl⟩),
                    Or.inl (by rw [hc2'']; simp [P, compGenPT, shiftOpAt_applyFin])⟩)
              · rw [(CompGenState.sim.inj hsrc''.symm).2.2.1, hscan_dir] at hdir; cases hdir
              · obtain ⟨hcs, _, hq', rfl⟩ := CompGenState.sim.inj hsrc''.symm; subst hq'
                exact ih rfl (Or.inr ⟨c, acc, hc_ns, hrun_c,
                  Or.inr (by rw [hc2'']; simp [P, compGenPT, hcs, applyFin, moveHead])⟩)
              · rw [(CompGenState.sim.inj hsrc''.symm).2.2.1, hscan_dir] at hdir; cases hdir
          | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
          | _ => subst_vars; cases hsrc''
        · subst hsync; cases compGenPT_mem_cases ht'' with
          | syncNop d₁ t a' t' ht ho ht' hsym' _ hbr =>
              have hsrc_t'' : t''.src = .sync t.src t'.src d₁ := by rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                rfl
              obtain ⟨hcs, hq', hd₁⟩ := CompGenState.sync.inj (hsrc''.trans hsrc_t'').symm; subst hd₁
              have ht_m : t ∈ T.trans := (mem_cons.mp ht).elim (fun h0 => by subst h0; simp [wrapTrans] at ho) id
              rcases hno : a' with _ | g
              · exact (hHead.2 t ht_m (hcs.symm ▸ hc_ns) (by simp [ho, hno])).elim
              · have ht'_dst : t'.dst = scan := hscan_rules t' ht' hq' g (hsym'.trans hno)
                rcases hbr with ⟨hdir, rfl⟩ | ⟨hdir, rfl⟩ | ⟨hdir, rfl⟩
                · have hrn := hrun_c.append (.single ⟨ht_m, hcs.symm, hsym'', hxi_en hen'', rfl⟩); rw [ho, hno] at hrn
                  exact ih rfl (Or.inr ⟨⟨t.dst, t.op.applyFin c.peb c.head, moveHead (T.dir t.dst) c.head⟩,
                    acc ++ [g], (hCan.2.2.2 t ht_m).1, by simpa using hrn,
                    Or.inl (by rw [hc2'']; dsimp only [P, compGenPT]; rw [ht'_dst, shiftOpAt_applyFin])⟩)
                all_goals (subst ht'_dst; rw [hscan_dir] at hdir; cases hdir)
          | syncDrop _ t a' t' _ _ _ _ _ ht ho ht' hsym' _ hdir he =>
              subst he; obtain ⟨hcs, hq', rfl⟩ := CompGenState.sync.inj hsrc''.symm
              have ht_m : t ∈ T.trans := (mem_cons.mp ht).elim (fun h0 => by subst h0; simp [wrapTrans] at ho) id
              rcases hno : a' with _ | g
              · exact (hHead.2 t ht_m (hcs.symm ▸ hc_ns) (by simp [ho, hno])).elim
              · rw [hscan_rules t' ht' hq' g (hsym'.trans hno), hscan_dir] at hdir; cases hdir
          | syncLift _ hpos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he =>
              subst he; obtain ⟨_, _, rfl⟩ := CompGenState.sync.inj hsrc''.symm; cases hpos
          | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            cases hsrc''
          | _ => subst_vars; cases hsrc''
  exact hinv hr rfl (Or.inl rfl)
private theorem syncCfgGen_init (cyc : CycleRun n T u v) :
    syncCfgGen cyc ⟨0, zero_lt_succ _⟩ T'.start [] (Nat.zero_le m) = (compGenPT alphaList T T').initCfg u := by
  dsimp only [syncCfgGen]; rw [cyc.emitIdx_zero, cyc.cfg_zero]; rfl
private theorem syncCfgGen_accept (cyc : CycleRun n T u v) :
    syncCfgGen cyc ⟨0, zero_lt_succ _⟩ T'.accept [] (Nat.zero_le m) = (compGenPT alphaList T T').acceptCfg u := by
  dsimp only [syncCfgGen]; rw [cyc.emitIdx_zero, cyc.cfg_zero]; rfl
private theorem compGenPT_drop_chain (hAlpha : ∀ a : α, a ∈ alphaList) (hCan : T.IsCanonicalEndpoints)
    (hRev : T.IsRevDet) (cyc : CycleRun n T u v) (peb' : List (Fin (v.length + 1))) (hlt : peb'.length < m)
    (j : Fin (v.length + 1)) {t' : PebTrans Q' Γ Δ m} (ht' : t' ∈ T'.trans) (hsym' : t'.sym = readCirc v j)
    (hop : t'.op = .drop ⟨peb'.length, hlt⟩) (hdir : T'.dir t'.dst = .stay)
    (hsat' : (t'.op.transformTest t'.test).sat (peb'.map Fin.val ++ [j.val]) j.val = true) :
    let d := descOf cyc peb' (le_of_lt hlt); let c := cyc.cfg (cyc.emitIdx j)
    let z : Fin (n + 1) := ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩
    (compGenPT alphaList T T').Run u ⟨.dropWait c.state t'.src d z ⟨0, zero_lt_succ n⟩,
        encPebBlocks cyc peb' ++ c.peb ++ [c.head], moveHead .right c.head⟩
      (syncCfgGen cyc j t'.dst (peb' ++ [j]) (by simpa using succ_le_of_lt hlt)) t'.out := by
  intro d c z; let hst := cyc.step_cyc (cyc.emitIdx j); let t := cyc.tr (cyc.emitIdx j)
  have hd_mem := descOf_mem_allDescs cyc peb' (le_of_lt hlt)
  have hd_lt : d.depth < m := by simpa [d, depth, descOf] using hlt
  have hqm := cyc_state_mem_qList cyc (cyc.emitIdx j); have hqm' := (mem_qPList_of_mem ht').1
  have hd0_eq : d.totalOffset = (encPebBlocks cyc peb').length := descOf_totalOffset cyc peb' _
  have hz_eq : z.val = c.peb.length := rfl
  have hcur_z : d.totalOffset + 2 * z.val + 1 ≤ compGenPebs n m := by
    have := (d.push c.state z hd_lt).totalOffset_add_le; rw [totalOffset_push] at this; have := z.isLt; omega
  have hwalk_step : ∀ (step : Fin (n + 1)) (hstep : step.val ≤ z.val) (h_prev target : Fin (u.length + 1)),
      let peb_fin := encPebBlocks cyc peb' ++ c.peb ++ [c.head] ++ c.peb.take step.val
      h_prev = (if hz : step.val = 0 then c.head else c.peb[step.val - 1]'(by dsimp [z] at hstep; omega)) →
      peb_fin[d.totalOffset + step.val]'(by
        have htk := length_take_of_le (show step.val ≤ c.peb.length by dsimp [z] at hstep; omega)
        simp [peb_fin, hd0_eq, htk]; omega) = target →
      (compGenPT alphaList T T').Run u ⟨.dropWait c.state t'.src d z step, peb_fin, moveHead .right h_prev⟩
        ⟨.dropWait c.state t'.src d z step, peb_fin, target⟩ [] := by
    intro step hstep h_prev target peb_fin hp_eq h_tgt
    have htk := length_take_of_le (show step.val ≤ c.peb.length by dsimp [z] at hstep; omega)
    have hp_len : peb_fin.length = d.totalOffset + z.val + 1 + step.val := by simp [peb_fin, hd0_eq, htk, hz_eq]; omega
    have h_prev_slot : peb_fin[d.totalOffset + (if step.val = 0 then z.val else step.val - 1)]'(by split_ifs <;>
      omega) = h_prev := by
      rw [hp_eq]; split_ifs with hz
      · simp [peb_fin, hd0_eq, hz_eq, append_assoc, getElem_append_right]
      · simp only [peb_fin, append_assoc (encPebBlocks cyc peb' ++ c.peb)]
        exact getElem_append_mid (encPebBlocks cyc peb') c.peb _ hd0_eq.symm (by omega)
    exact circleWalk_headSweep (compGenPT alphaList T T') u (.dropWait c.state t'.src d z step) peb_fin h_prev target
      rfl _ (fun hd_w => by
        refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩))))
        simp only [hd_lt, ↓reduceDIte]
        refine mem_flatMap.mpr ⟨c.state, hqm, mem_flatMap.mpr ⟨z, mem_finRange z,
          mem_flatMap.mpr ⟨step, mem_finRange step, by
            simp only [hstep, ↓reduceDIte]
            exact mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inl
              (mem_map.mpr ⟨_, readCirc_mem_syms alphaList hAlpha u hd_w, rfl⟩))⟩⟩⟩⟩)
      (fun hw hne1 hne2 => sweep_loop_sat (compGenPebs n m) (d.totalOffset + z.val + 1 + step.val)
        peb_fin (by omega) hp_len h_tgt h_prev_slot hne1 hne2 (by omega) (by split_ifs <;> omega))
      (by rw [hp_len]; omega)
  have hstep_walk : ∀ rem step (hstep : step.val ≤ z.val) (hrem : step.val + rem = z.val) (h_prev : Fin (u.length + 1)),
    h_prev = (if hz : step.val = 0 then c.head else c.peb[step.val - 1]'(by dsimp [z] at hstep; omega)) → (compGenPT
    alphaList T T').Run u ⟨.dropWait c.state t'.src d z step, encPebBlocks cyc peb' ++ c.peb ++ [c.head] ++ c.peb.take
    step.val, moveHead .right h_prev⟩ (syncCfgGen cyc j t'.dst (peb' ++ [j]) (by simpa using succ_le_of_lt hlt)) t'.out
    := by
    intro rem; induction rem with
    | zero =>
        intro step hstep hrem h_prev hp_eq; have hsteq : step.val = z.val := by omega
        let peb_fin := encPebBlocks cyc peb' ++ c.peb ++ [c.head] ++ c.peb.take step.val
        have hc_peb : c.peb.take step.val = c.peb := List.take_of_length_le (by dsimp [z] at hsteq; omega)
        have hpeb_eq : peb_fin = encPebBlocks cyc (peb' ++ [j]) ++ c.peb := by
          simp [peb_fin, hc_peb, encPebBlocks_append_single, c, append_assoc]
        have hp_len : peb_fin.length = d.totalOffset + 2 * z.val + 1 := by simp [peb_fin, hc_peb, hd0_eq, hz_eq]; omega
        have h_tgt : peb_fin[d.totalOffset + z.val]'(by omega) = c.head := by
          simp [peb_fin, hd0_eq, hz_eq, append_assoc, getElem_append_right]
        have hd_push := descOf_push cyc peb' hlt j
        have hxi := xiBar_enc_sat hCan hRev cyc (peb' ++ [j]) (by simpa using succ_le_of_lt hlt) j
          (t'.op.transformTest t'.test) (by simpa [map_append] using hsat')
        have hp_le : (peb_fin.map Fin.val).length ≤ compGenPebs n m := by rw [length_map, hp_len]; omega
        exact (hwalk_step step hstep h_prev c.head hp_eq (by simpa only [peb_fin, hsteq] using h_tgt)).append
          (.single (c₁ := ⟨.dropWait c.state t'.src d z step, peb_fin, c.head⟩)
            (t := (⟨.dropWait c.state t'.src d z step, t.sym,
              .and (exactStackLenTest (d.totalOffset + 2 * z.val + 1) _ (by omega))
                (.and (.headEq ⟨d.totalOffset + z.val, by omega⟩)
                  (.and (pebEqPrefixTest d.totalOffset (d.totalOffset + z.val + 1) z.val _ (by omega) (by omega))
                    (xiBar (d.push c.state z hd_lt) c.state (.and t.test t.op.guard) (t'.op.transformTest t'.test)))),
              .nop, t'.out, .sync c.state t'.dst (d.push c.state z hd_lt)⟩ :
                PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m))) ⟨by
            dsimp only [compGenPT]
            refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩))))
            simp only [hd_lt, ↓reduceDIte]
            exact mem_flatMap.mpr ⟨c.state, hqm, mem_flatMap.mpr ⟨z, mem_finRange z,
              mem_flatMap.mpr ⟨step, mem_finRange step, by
                simp only [hstep, ↓reduceDIte]; refine mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inr ?_)⟩
                simp only [show ¬(step.val < z.val) by omega, ↓reduceDIte]
                refine mem_flatMap.mpr ⟨t, hst.1, ?_⟩; simp only [t, c, cyc.emitIdx_out j, hst.2.1.symm, ↓reduceDIte]
                exact mem_filterMap.mpr ⟨t', ht', by
                  simp [hsym', hdir, show t'.op = .drop ⟨d.depth, hd_lt⟩ by simpa [d, depth, descOf] using hop]⟩⟩⟩⟩,
            rfl, hst.2.2.1, by
            simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, enabled, and_true]
            exact ⟨hp_le, (exactStackLenTest_sat _ _ _ hp_le).mpr (by rw [length_map, hp_len]),
              by simp [sat, length_map, hp_len, h_tgt, show d.totalOffset + z.val < d.totalOffset + 2 * z.val + 1 by
                omega],
              by simpa only [peb_fin, hc_peb] using pebEqPrefix_append_self (encPebBlocks cyc peb') c.peb c.head
                   hd0_eq.symm hz_eq.symm (by omega) (by omega) c.head.val,
              by simpa only [hd_push, hpeb_eq, d, c, z, t] using hxi⟩,
            by dsimp only [applyFin, compGenPT, moveHead, syncCfgGen]; simp [hd_push, hpeb_eq, d, c, z]⟩)
    | succ rem ih =>
        intro step hstep hrem h_prev hp_eq; have hlt_s : step.val < z.val := by omega
        let peb_fin := encPebBlocks cyc peb' ++ c.peb ++ [c.head] ++ c.peb.take step.val
        have htk : (c.peb.take step.val).length = step.val := length_take_of_le (by dsimp [z] at hstep; omega)
        have hp_len : peb_fin.length = d.totalOffset + z.val + 1 + step.val := by
          simp [peb_fin, hd0_eq, htk, hz_eq]; omega
        let target : Fin (u.length + 1) := c.peb[step.val]'(by dsimp [z] at hlt_s; omega)
        have h_tgt : peb_fin[d.totalOffset + step.val]'(by omega) = target := by
          simp only [peb_fin, append_assoc (encPebBlocks cyc peb' ++ c.peb)]
          exact getElem_append_mid (encPebBlocks cyc peb') c.peb _ hd0_eq.symm (by dsimp [z] at hlt_s; omega)
        have hp_le : (peb_fin.map Fin.val).length ≤ compGenPebs n m := by rw [length_map, hp_len]; omega
        exact ((hwalk_step step hstep h_prev target hp_eq h_tgt).append
          (.single (c₁ := ⟨.dropWait c.state t'.src d z step, peb_fin, target⟩)
            (t := (⟨.dropWait c.state t'.src d z step, readCirc u target,
              .and (exactStackLenTest (d.totalOffset + z.val + 1 + step.val) _ (by omega))
                (.headEq ⟨d.totalOffset + step.val, by omega⟩),
              .drop ⟨d.totalOffset + z.val + 1 + step.val, by omega⟩, [],
              .dropWait c.state t'.src d z ⟨step.val + 1, by omega⟩⟩ :
                PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)))
            (c₂ := ⟨.dropWait c.state t'.src d z ⟨step.val + 1, by omega⟩,
              encPebBlocks cyc peb' ++ c.peb ++ [c.head] ++ c.peb.take (step.val + 1), moveHead .right target⟩)
            ⟨by dsimp only [compGenPT]
                refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩))))
                simp only [hd_lt, ↓reduceDIte]
                exact mem_flatMap.mpr ⟨c.state, hqm, mem_flatMap.mpr ⟨z, mem_finRange z,
                  mem_flatMap.mpr ⟨step, mem_finRange step, by
                    simp only [hstep, ↓reduceDIte]; refine mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inr ?_)⟩
                    simp only [hlt_s, ↓reduceDIte]
                    exact mem_map.mpr ⟨_, readCirc_mem_syms alphaList hAlpha u target, rfl⟩⟩⟩⟩, rfl, rfl, by
               simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, exactStackLenTest_sat _ _ _ hp_le]
               exact ⟨⟨hp_le, by rw [length_map, hp_len], by simp [sat, hp_len, h_tgt]; omega⟩,
                 by simp [enabled, hp_len]⟩, by
               dsimp only [applyFin, compGenPT, peb_fin, target]
               rw [List.take_succ_eq_append_getElem (by dsimp [z] at hlt_s; omega : step.val < c.peb.length)]
               simp only [append_assoc]⟩)).append
          (ih ⟨step.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) target (by simp [target]))
  convert hstep_walk z.val ⟨0, zero_lt_succ n⟩ (Nat.zero_le _) (by simp) c.head (by simp) using 2; simp
private theorem compGenPT_lift_chain (hAlpha : ∀ a : α, a ∈ alphaList) (hCan : T.IsCanonicalEndpoints)
    (hRev : T.IsRevDet) (cyc : CycleRun n T u v) (peb_p : List (Fin (v.length + 1))) (hlt : peb_p.length < m)
    (j : Fin (v.length + 1)) {t' : PebTrans Q' Γ Δ m} (ht' : t' ∈ T'.trans) (hsym' : t'.sym = readCirc v j)
    (hop : t'.op = .lift ⟨peb_p.length, hlt⟩) (hdir : T'.dir t'.dst = .stay)
    (hsat' : (t'.op.transformTest t'.test).sat (peb_p.map Fin.val) j.val = true) :
    let d := descOf cyc (peb_p ++ [j]) (by simpa using succ_le_of_lt hlt)
    let hpos : 0 < d.depth := (by simp [d, depth, descOf]); let c := cyc.cfg (cyc.emitIdx j)
    (compGenPT alphaList T T').Run u ⟨.liftWait (d.topState hpos) t'.src d (d.topZ hpos),
        encPebBlocks cyc (peb_p ++ [j]) ++ c.peb, moveHead .right c.head⟩
      (syncCfgGen cyc j t'.dst peb_p (le_of_lt hlt)) t'.out := by
  intro d hpos c; let hst := cyc.step_cyc (cyc.emitIdx j); let t := cyc.tr (cyc.emitIdx j)
  have hd_mem := descOf_mem_allDescs cyc (peb_p ++ [j]) (by simpa using succ_le_of_lt hlt)
  have hd_le := d.totalOffset_add_le; have hz_le_n : (d.topZ hpos).val ≤ n := Nat.le_of_lt_succ (d.topZ hpos).isLt
  have hpop : d.pop = descOf cyc peb_p (le_of_lt hlt) := by
    dsimp only [d]; rw [← descOf_push cyc peb_p hlt j]; exact StackDesc.push_pop _ _ _ _
  have htop_st : d.topState hpos = c.state := by simp [d, topState, descOf, c]
  have htop_z : (d.topZ hpos).val = c.peb.length := by simp [d, topZ, descOf, c]
  have hd_dep : d.depth = peb_p.length + 1 := by simp [d, depth, descOf]
  have hd0_pop := d.totalOffset_pop hpos; have hqm' := (mem_qPList_of_mem ht').1
  have hd0p_eq : d.pop.totalOffset = (encPebBlocks cyc peb_p).length := by
    rw [hpop]; exact descOf_totalOffset cyc peb_p _
  have hd0_eq : d.totalOffset = (encPebBlocks cyc (peb_p ++ [j])).length := descOf_totalOffset cyc (peb_p ++ [j]) _
  have hwalk_step : ∀ r (hr : r ≤ c.peb.length) (h_prev target : Fin (u.length + 1)),
      let rem : Fin (n + 1) := ⟨r, by have := cyc_peb_le cyc (cyc.emitIdx j); omega⟩
      let peb_fin := encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take r
      h_prev = (if hr_eq : r = c.peb.length then c.head else c.peb[r]'(by omega)) →
      peb_fin[liftLoopTgt d.totalOffset d.pop.totalOffset (d.topZ hpos).val r]'(by
        simp [peb_fin, hd0_eq, length_take_of_le hr, liftLoopTgt]; split <;> omega) = target →
      (compGenPT alphaList T T').Run u ⟨.liftWait (d.topState hpos) t'.src d rem, peb_fin, moveHead .right h_prev⟩
        ⟨.liftWait (d.topState hpos) t'.src d rem, peb_fin, target⟩ [] := by
    intro r hr h_prev target rem peb_fin hp_eq h_tgt
    have hp_len : peb_fin.length = d.totalOffset + r := by simp [peb_fin, hd0_eq, length_take_of_le hr]
    have hpeb_exp : peb_fin = encPebBlocks cyc peb_p ++ c.peb ++ ([c.head] ++ c.peb.take r) := by
      simp [peb_fin, encPebBlocks_append_single, c, append_assoc]
    have h_prev_slot : peb_fin[d.pop.totalOffset + r]'(by omega) = h_prev := by
      rw [hp_eq]; split_ifs with hz
      · simp [peb_fin, encPebBlocks_append_single, hd0p_eq, hz, append_assoc, getElem_append_right, c]
      · simp only [hpeb_exp]; exact getElem_append_mid (encPebBlocks cyc peb_p) c.peb _ hd0p_eq.symm (by omega)
    exact circleWalk_headSweep (compGenPT alphaList T T') u (.liftWait (d.topState hpos) t'.src d rem) peb_fin h_prev
      target rfl _ (fun hd_w => by
        refine mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩)); simp only [hpos, ↓reduceDIte]
        refine mem_append.mpr (Or.inl (mem_flatMap.mpr ⟨rem, mem_finRange rem, by
          simp only [show rem.val ≤ (d.topZ hpos).val by dsimp [rem]; omega, ↓reduceDIte]
          exact mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inl
            (mem_map.mpr ⟨_, readCirc_mem_syms alphaList hAlpha u hd_w, rfl⟩))⟩⟩)))
      (fun hw hne1 hne2 => sweep_loop_sat (compGenPebs n m) (d.totalOffset + rem.val)
        peb_fin (by dsimp [rem]; omega) hp_len h_tgt h_prev_slot hne1 hne2
        (by dsimp [liftLoopTgt]; split <;> omega) (by omega)) (by rw [hp_len]; omega)
  have hstep_walk : ∀ r (hr : r ≤ c.peb.length), ∀ h_prev : Fin (u.length + 1),
      h_prev = (if hr_eq : r = c.peb.length then c.head else c.peb[r]'(by omega)) → (compGenPT alphaList T T').Run u
        ⟨.liftWait (d.topState hpos) t'.src d ⟨r, by have := cyc_peb_le cyc (cyc.emitIdx j); omega⟩,
          encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take r, moveHead .right h_prev⟩
        (syncCfgGen cyc j t'.dst peb_p (le_of_lt hlt)) t'.out := by
    intro r; induction r with
    | zero =>
        intro hr0 h_prev hp_eq; let rem : Fin (n + 1) := ⟨0, zero_lt_succ n⟩
        let peb_fin := encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take 0
        have hpeb_eq : peb_fin = encPebBlocks cyc peb_p ++ c.peb ++ [c.head] := by
          simp [peb_fin, encPebBlocks_append_single, c, append_assoc]
        have hp_len : peb_fin.length = d.totalOffset := by simp [peb_fin, hd0_eq]
        have h_tgt : peb_fin[d.pop.totalOffset + (d.topZ hpos).val]'(by omega) = c.head := by
          simp [hpeb_eq, hd0p_eq, htop_z, append_assoc, getElem_append_right]
        have hp_le : (peb_fin.map Fin.val).length ≤ compGenPebs n m := by rw [length_map, hp_len]; omega
        have hlt_hd_p : d.pop.totalOffset + (d.topZ hpos).val < peb_fin.length := by omega
        have hdone_walk := (hwalk_step 0 hr0 h_prev c.head hp_eq h_tgt).append
          (.single (c₁ := ⟨.liftWait (d.topState hpos) t'.src d rem, peb_fin, c.head⟩)
            (t := (⟨.liftWait (d.topState hpos) t'.src d rem, readCirc u c.head,
              .and (exactStackLenTest d.totalOffset _ (by omega))
                (.headEq ⟨d.pop.totalOffset + (d.topZ hpos).val, by omega⟩),
              .lift ⟨d.pop.totalOffset + (d.topZ hpos).val, by omega⟩, [], .liftDone (d.topState hpos) t'.src d⟩ :
                PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)))
            (c₂ := ⟨.liftDone (d.topState hpos) t'.src d, encPebBlocks cyc peb_p ++ c.peb, c.head⟩)
            ⟨by dsimp only [compGenPT]
                refine mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩)); simp only [hpos, ↓reduceDIte]
                refine mem_append.mpr (Or.inl (mem_flatMap.mpr ⟨rem, mem_finRange rem, by
                  simp only [show rem.val ≤ (d.topZ hpos).val by dsimp [rem]; omega, ↓reduceDIte]
                  refine mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inr ?_)⟩
                  simp only [rem, Nat.lt_irrefl, ↓reduceDIte]
                  exact mem_map.mpr ⟨_, readCirc_mem_syms alphaList hAlpha u c.head, rfl⟩⟩)), rfl, rfl, by
              simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, exactStackLenTest_sat _ _ _ hp_le]
              refine ⟨⟨hp_le, by rw [length_map, hp_len], by simp [sat, hlt_hd_p, h_tgt]⟩, ?_⟩
              dsimp only [enabled]; rw [dite_eq_left_of_eq_true (eq_true (by rw [length_map]; exact hlt_hd_p))]
              simpa [decide_eq_true_eq, length_map, getElem_map, h_tgt, hp_len] using hd0_pop,
              by simp [applyFin, compGenPT, moveHead, hpeb_eq]⟩)
        have hfin_len : (encPebBlocks cyc peb_p ++ c.peb).length = d.pop.totalOffset + (d.topZ hpos).val := by
          simp [hd0p_eq, htop_z]
        have hfin_le : ((encPebBlocks cyc peb_p ++ c.peb).map Fin.val).length ≤ compGenPebs n m := by
          rw [length_map, hfin_len]; omega
        have hxi := xiBar_enc_sat hCan hRev cyc peb_p (le_of_lt hlt) j (t'.op.transformTest t'.test) hsat'
        exact hdone_walk.append (.single (t := (⟨.liftDone (d.topState hpos) t'.src d, t.sym,
            .and (exactStackLenTest (d.pop.totalOffset + (d.topZ hpos).val) _ (by omega))
              (xiBar d.pop (d.topState hpos) (.and t.test t.op.guard) (t'.op.transformTest t'.test)),
            .nop, t'.out, .sync (d.topState hpos) t'.dst d.pop⟩ :
              PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m))) ⟨by
          dsimp only [compGenPT]
          refine mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩)); simp only [hpos, ↓reduceDIte]
          refine mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨t, hst.1, ?_⟩))
          simp only [t, cyc.emitIdx_out j, hst.2.1.symm.trans htop_st.symm, ↓reduceDIte]
          exact mem_filterMap.mpr ⟨t', ht', by
            simp [hsym', hdir, show t'.op = .lift ⟨d.depth - 1, by omega⟩ by simpa [hd_dep] using hop]⟩,
          rfl, hst.2.2.1, by
            simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, exactStackLenTest_sat _ _ _ hfin_le]
            exact ⟨⟨hfin_le, by rw [length_map, hfin_len], by simpa only [hpop, htop_st, c, t] using hxi⟩, rfl⟩,
            by simp [applyFin, compGenPT, moveHead, syncCfgGen, hpop, htop_st, c]⟩)
    | succ r ih =>
        intro hr h_prev hp_eq; let rem : Fin (n + 1) := ⟨r + 1, by have := cyc_peb_le cyc (cyc.emitIdx j); omega⟩
        let peb_fin := encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take (r + 1)
        have hpeb_exp : peb_fin = encPebBlocks cyc peb_p ++ c.peb ++ ([c.head] ++ c.peb.take (r + 1)) := by
          simp [peb_fin, encPebBlocks_append_single, c, append_assoc]
        have hp_len : peb_fin.length = d.totalOffset + (r + 1) := by simp [peb_fin, hd0_eq, length_take_of_le hr]
        let target : Fin (u.length + 1) := c.peb[r]'(by omega)
        have h_tgt : peb_fin[d.totalOffset + r]'(by omega) = target := by
          simp [peb_fin, hd0_eq, getElem_append_right, target]
        have hpop_tgt : peb_fin[d.pop.totalOffset + r]'(by omega) = target := by
          simp only [hpeb_exp]; exact getElem_append_mid (encPebBlocks cyc peb_p) c.peb _ hd0p_eq.symm (by omega)
        have hpeb_dropLast : peb_fin.dropLast = encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take r := by
          simp only [peb_fin, List.take_succ_eq_append_getElem (by omega : r < c.peb.length), ← append_assoc]
          exact List.dropLast_concat
        have hp_le : (peb_fin.map Fin.val).length ≤ compGenPebs n m := by rw [length_map, hp_len]; omega
        exact ((hwalk_step (r + 1) hr h_prev target hp_eq h_tgt).append
          (.single (c₁ := ⟨.liftWait (d.topState hpos) t'.src d rem, peb_fin, target⟩)
            (t := (⟨.liftWait (d.topState hpos) t'.src d rem, readCirc u target,
              .and (exactStackLenTest (d.totalOffset + rem.val) _ (by omega))
                (.and (.headEq ⟨d.totalOffset + (rem.val - 1), by omega⟩)
                  (.headEq ⟨d.pop.totalOffset + (rem.val - 1), by omega⟩)),
              .lift ⟨d.totalOffset + (rem.val - 1), by omega⟩, [],
              .liftWait (d.topState hpos) t'.src d ⟨rem.val - 1, by omega⟩⟩ :
                PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)))
            (c₂ := ⟨.liftWait (d.topState hpos) t'.src d ⟨r, by have := cyc_peb_le cyc (cyc.emitIdx j); omega⟩,
              encPebBlocks cyc (peb_p ++ [j]) ++ c.peb.take r, moveHead .right target⟩)
            ⟨by dsimp only [compGenPT]
                refine mem_append.mpr (Or.inr (mem_flatMap.mpr ⟨d, hd_mem, ?_⟩)); simp only [hpos, ↓reduceDIte]
                refine mem_append.mpr (Or.inl (mem_flatMap.mpr ⟨rem, mem_finRange rem, by
                  simp only [show rem.val ≤ (d.topZ hpos).val by dsimp [rem]; omega, ↓reduceDIte]
                  refine mem_flatMap.mpr ⟨t'.src, hqm', mem_append.mpr (Or.inr ?_)⟩
                  simp only [rem, zero_lt_succ, ↓reduceDIte]
                  exact mem_map.mpr ⟨_, readCirc_mem_syms alphaList hAlpha u target, rfl⟩⟩)), rfl, rfl, by
               simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, exactStackLenTest_sat _ _ _ hp_le]
               refine ⟨⟨hp_le, by rw [length_map, hp_len], by simp [sat, hp_len, rem, h_tgt, hpop_tgt,
                 show d.pop.totalOffset + r < d.totalOffset + (r + 1) by omega]⟩, ?_⟩
               dsimp only [enabled, rem]; rw [dite_eq_left_of_eq_true (eq_true (by rw [length_map, hp_len]; omega))]
               simp [hp_len, h_tgt]; omega,
             by simp [applyFin, compGenPT, hpeb_dropLast, rem]⟩)).append
          (ih (le_of_lt hr) target (by simp [target, show r ≠ c.peb.length by omega]))
  have htop_fin : d.topZ hpos = ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ := Fin.ext htop_z
  convert hstep_walk c.peb.length (le_refl _) c.head (by simp) using 2 <;> simp [htop_fin]
private inductive Phase2GenState (T' : PebTransducer Q' Γ Δ m) (cyc : CycleRun n T u v) :
    Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length → Q' →
      List (Fin (v.length + 1)) → Fin (v.length + 1) → Prop
  | sync (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) (j : Fin (v.length + 1)) :
      Phase2GenState T' cyc (syncCfgGen cyc j q' peb' hlen) q' peb' j
  | simFwd (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) (jPrev : Fin (v.length + 1))
      (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ fwdDistGen cyc jPrev) (hdir : T'.dir q' = .right) :
      Phase2GenState T' cyc (simFwdCfgGen cyc (fwdArcPosGen cyc jPrev k) q' peb' hlen) q' peb' (moveHead .right jPrev)
  | simBwd (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) (j : Fin (v.length + 1))
      (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ fwdDistGen cyc j) (hdir : T'.dir q' = .left) :
      Phase2GenState T' cyc (simBwdCfgGen cyc (fwdArcPosGen cyc j k) q' peb' hlen) q' peb' j
  | dropWait (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m) (hlt : peb'.length < m)
      (j : Fin (v.length + 1)) (step : Fin (n + 1)) (peb_cur : List (Fin (u.length + 1))) (h_cur : Fin (u.length + 1))
      (htk : peb_cur.take ((descOf cyc peb' hlen).totalOffset + (cyc.cfg (cyc.emitIdx j)).peb.length + 1) =
        encPebBlocks cyc peb' ++ (cyc.cfg (cyc.emitIdx j)).peb ++ [(cyc.cfg (cyc.emitIdx j)).head]) :
      Phase2GenState T' cyc ⟨.dropWait (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen)
        ⟨(cyc.cfg (cyc.emitIdx j)).peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ step, peb_cur, h_cur⟩ q' peb' j
  | liftWait (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m)
      (hpos : 0 < (descOf cyc peb' hlen).depth) (j : Fin (v.length + 1)) (rem : Fin (n + 1))
      (peb_cur : List (Fin (u.length + 1))) (h_cur : Fin (u.length + 1))
      (hj_top : peb'[peb'.length - 1]'(by simpa [depth, descOf] using hpos) = j)
      (htk : peb_cur.take (descOf cyc peb' hlen).totalOffset = encPebBlocks cyc peb') :
      Phase2GenState T' cyc ⟨.liftWait (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen) rem,
        peb_cur, h_cur⟩ q' peb' j
  | liftDone (q' : Q') (peb' : List (Fin (v.length + 1))) (hlen : peb'.length ≤ m)
      (hpos : 0 < (descOf cyc peb' hlen).depth) (j : Fin (v.length + 1))
      (peb_cur : List (Fin (u.length + 1))) (h_cur : Fin (u.length + 1))
      (hj_top : peb'[peb'.length - 1]'(by simpa [depth, descOf] using hpos) = j)
      (hpeb_eq : peb_cur = encPebBlocks cyc peb'.dropLast ++ (cyc.cfg (cyc.emitIdx j)).peb)
      (hhd_eq : h_cur = (cyc.cfg (cyc.emitIdx j)).head) :
      Phase2GenState T' cyc ⟨.liftDone (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen),
        peb_cur, h_cur⟩ q' peb' j
private theorem compGenPT_fwd_chain (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') (peb' : List (Fin
    (v.length + 1))) (hlen : peb'.length ≤ m) (hdir : T'.dir q' = .right) (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src,
    e.dst]).filter fun r => T'.dir r != .stay) : ∀ k, 1 ≤ k → k ≤ fwdDistGen cyc j → (compGenPT alphaList T T').Run u
    (simFwdCfgGen cyc (fwdArcPosGen cyc j k) q' peb' hlen) (syncCfgGen cyc (moveHead .right j) q' peb' hlen) [] := by
  let d := descOf cyc peb' hlen; have hd_mem := descOf_mem_allDescs cyc peb' hlen
  have hd0_eq : d.totalOffset = (encPebBlocks cyc peb').length := descOf_totalOffset cyc peb' hlen
  suffices ∀ rem k, k + rem = fwdDistGen cyc j → 1 ≤ k → (compGenPT alphaList T T').Run u (simFwdCfgGen cyc
    (fwdArcPosGen cyc j k) q' peb' hlen) (syncCfgGen cyc (moveHead .right j) q' peb' hlen) [] from fun k hk1 hkd => this
    (fwdDistGen cyc j - k) k (by omega) hk1
  intro rem; induction rem with
  | zero =>
      intro k hk _; obtain rfl : k = fwdDistGen cyc j := by omega
      rw [fwdArcPosGen_fwdDist cyc j]; set i := cyc.emitIdx (moveHead .right j); set t := cyc.tr i
      have hst := cyc.step_cyc i; have ho : t.out = [readCirc v (moveHead .right j)] := cyc.emitIdx_out (moveHead .right
        j)
      have hen := hst.2.2.2.1; simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen
      exact .single (t := ⟨.sim t.src .fwd q' d, t.sym,
        .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ (le_trans (by omega) d.totalOffset_add_le))
          (shiftTestAt d.totalOffset d.totalOffset_add_le (.and t.test t.op.guard)), .nop, [], .sync t.src q' d⟩)
        ⟨mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inr
          (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1,
            mem_filterMap.mpr ⟨q', hqm, by simp [ho, hdir]⟩⟩⟩)))))),
        by dsimp [simFwdCfgGen]; rw [hst.2.1], hst.2.2.1,
        pebRange_shift_enabledAt (op := .nop) d.totalOffset_add_le _ hd0_eq.symm (cyc_peb_le cyc i) _
          (by simp only [sat, and_eq_true]; exact ⟨hen.1.2, (guard_sat_iff hen.1.1 _ _).mpr hen.2⟩) rfl,
        by dsimp only [simFwdCfgGen, syncCfgGen, compGenPT, i]; rw [← hst.2.1, applyFin, moveHead]⟩
  | succ rem ih =>
      intro k hk hk1; set i := fwdArcPosGen cyc j k; set t := cyc.tr i; have hst := cyc.step_cyc i
      have ho : t.out = [] := fwdArcPosGen_silent cyc j hk1 (by omega)
      have hen := hst.2.2.2.1; simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen
      exact .step (t := ⟨.sim t.src .fwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ (le_trans
        (by omega) d.totalOffset_add_le)) (shiftTestAt d.totalOffset d.totalOffset_add_le t.test), shiftOpAt
        d.totalOffset d.totalOffset_add_le t.op, [], .sim t.dst .fwd q' d⟩)
        ⟨mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inr
          (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1,
            mem_filterMap.mpr ⟨q', hqm, by simp [ho, hdir]⟩⟩⟩)))))),
        by dsimp [simFwdCfgGen]; rw [hst.2.1], hst.2.2.1,
        pebRange_shift_enabledAt d.totalOffset_add_le _ hd0_eq.symm (cyc_peb_le cyc i) _ hen.1.2 hen.2,
        by rw [fwdArcPosGen_succ_eq_nextCyc]; dsimp only [simFwdCfgGen, compGenPT, nextCyc]
           rw [shiftOpAt_applyFin_append d.totalOffset_add_le hen.2, hst.2.2.2.2]; rfl⟩
        (ih (k + 1) (by omega) (by omega))
private theorem compGenPT_bwd_chain (cyc : CycleRun n T u v) (j : Fin (v.length + 1)) (q' : Q') (peb' : List (Fin
    (v.length + 1))) (hlen : peb'.length ≤ m) (hdir : T'.dir q' = .left) (hqm : q' ∈ (T'.trans.flatMap fun e => [e.src,
    e.dst]).filter fun r => T'.dir r != .stay) : ∀ k, 1 ≤ k → k ≤ fwdDistGen cyc j → (compGenPT alphaList T T').Run u
    (simBwdCfgGen cyc (fwdArcPosGen cyc j k) q' peb' hlen) (syncCfgGen cyc j q' peb' hlen) [] := by
  let d := descOf cyc peb' hlen; have hd_mem := descOf_mem_allDescs cyc peb' hlen
  have hd0_eq : d.totalOffset = (encPebBlocks cyc peb').length := descOf_totalOffset cyc peb' hlen
  intro k hk1 hkd; induction k with
  | zero => omega
  | succ k ih =>
      set p := fwdArcPosGen cyc j k; set t := cyc.tr p; have hst := cyc.step_cyc p; have hbc := cycBwdStepCfg cyc j k
      have hrev_t : revEnabledAt (List.map Fin.val (cyc.cfg (fwdArcPosGen cyc j (k + 1))).peb) (cyc.cfg p).head.val t =
        true :=
        (revEnabledAt_iff_exists_enabledAt).mpr ⟨_, hst.2.2.2.1, by
          rw [fwdArcPosGen_succ_eq_nextCyc]; dsimp only [nextCyc]; rw [hst.2.2.2.2]
          exact (applyFin_map_val _ _ _).symm⟩
      rw [← enabledAt_revTrans_iff] at hrev_t; simp only [enabledAt, revTrans, and_eq_true, decide_eq_true_eq] at hrev_t
      have happ_b : (shiftOpAt d.totalOffset d.totalOffset_add_le t.op.rev).applyFin (encPebBlocks cyc peb' ++ (cyc.cfg
        (fwdArcPosGen cyc j (k + 1))).peb) (cyc.cfg p).head = encPebBlocks cyc peb' ++ (cyc.cfg p).peb := by
        rw [shiftOpAt_applyFin_append d.totalOffset_add_le hrev_t.2, hbc.2.1]
      have hmk : ∀ (dst : CompGenState Q Q' n m) c2,
          (⟨.sim t.dst .bwd q' d, t.sym, .and (pebRangeTest d.totalOffset (d.totalOffset + n) _ (le_trans (by omega)
            d.totalOffset_add_le)) (shiftTestAt d.totalOffset d.totalOffset_add_le (t.op.transformTest t.test)),
            shiftOpAt d.totalOffset d.totalOffset_add_le t.op.rev, [], dst⟩ : PebTrans (CompGenState Q Q' n m) α Δ
            (compGenPebs n m)) ∈ (compGenPT alphaList T T').trans →
          c2 = ⟨dst, encPebBlocks cyc peb' ++ (cyc.cfg p).peb,
            moveHead ((compGenPT alphaList T T').dir dst) (cyc.cfg p).head⟩ →
          (compGenPT alphaList T T').Step u (simBwdCfgGen cyc (fwdArcPosGen cyc j (k + 1)) q' peb' hlen) _ c2 :=
        fun dst c2 hmem hc2 => ⟨hmem,
          by rw [fwdArcPosGen_succ_eq_nextCyc]; dsimp only [nextCyc, simBwdCfgGen]; rw [hst.2.2.2.2],
          by dsimp only [simBwdCfgGen]; rw [hbc.1]; exact hst.2.2.1,
          by dsimp only [simBwdCfgGen]; rw [hbc.1]
             exact pebRange_shift_enabledAt d.totalOffset_add_le _ hd0_eq.symm (cyc_peb_le cyc _) _ hrev_t.1.2 hrev_t.2,
          by rw [hc2, ← happ_b]; dsimp only [simBwdCfgGen]; rw [hbc.1]⟩
      cases hk0 : k with
      | zero =>
          subst hk0; have ho : t.out = [readCirc v j] := by
            dsimp [t, p]; rw [fwdArcPosGen_zero]; exact cyc.emitIdx_out j
          exact .single (hmk (.sync t.src q' d) (syncCfgGen cyc j q' peb' hlen)
            (mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inr
              (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1,
                mem_filterMap.mpr ⟨q', hqm, by simp [ho, hdir]⟩⟩⟩)))))))
            (by dsimp only [syncCfgGen, compGenPT]; rw [hbc.2.2]; simp [d, p, fwdArcPosGen_zero, moveHead]))
      | succ k' =>
          subst hk0; have ho : t.out = [] := fwdArcPosGen_silent cyc j (by omega) (by omega)
          exact .step (hmk (.sim t.src .bwd q' d) (simBwdCfgGen cyc (fwdArcPosGen cyc j (k' + 1)) q' peb' hlen)
            (mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inr
              (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1,
                mem_filterMap.mpr ⟨q', hqm, by simp [ho, hdir]⟩⟩⟩)))))))
            (by dsimp only [simBwdCfgGen, compGenPT]; rw [hbc.2.2])) (ih (by omega) (by omega))
private theorem compGenPT_rel_fwd_sync (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (cyc : CycleRun n T u v)
    {c₂'' : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length} {t'' : PebTrans (CompGenState Q Q' n m) α Δ
    (compGenPebs n m)} {w' : List Δ} {q' : Q'} {peb' : List (Fin (v.length + 1))} (hlen : peb'.length ≤ m) {j : Fin
    (v.length + 1)} (hs : (compGenPT alphaList T T').Step u (syncCfgGen cyc j q' peb' hlen) t'' c₂'') (ih : ∀ {q'₂ peb'₂
    j₂}, Phase2GenState T' cyc c₂'' q'₂ peb'₂ j₂ → T'.Run v ⟨q'₂, peb'₂, j₂⟩ (T'.acceptCfg v) w') : T'.Run v ⟨q', peb',
    j⟩ (T'.acceptCfg v) (t''.out ++ w') := by
  have hDetC := wrapPT_isDet hCan hRev.1; rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
  obtain ⟨t, a', t', h1, ht, ho, hsrc_t, hsym_t, hen_t, ht', hsym_t', hsrc_t', hen_t', hbr⟩ :=
    compGenPT_src_sync_spec ht'' hen'' (by simpa [syncCfgGen] using hsrc''.symm)
  have hteq := wrapStep_det hDetC cyc (cyc.emitIdx j) ht hsrc_t.symm
    (by simpa [syncCfgGen, hsym_t] using hsym'') (by simpa [syncCfgGen, descOf_totalOffset cyc peb' hlen] using hen_t)
  subst hteq; obtain rfl := (List.cons.inj (ho.symm.trans (cyc.emitIdx_out j))).1
  have hmp := mapTest_encPebBlocks hCan hRev.2 cyc peb' hlen j
  set d := descOf cyc peb' hlen; set c := cyc.cfg (cyc.emitIdx j)
  let pcat := (encPebBlocks cyc peb').map Fin.val ++ c.peb.map Fin.val
  have htot_le : d.totalOffset ≤ pcat.length := by simp [d, pcat, descOf_totalOffset]
  have hmp' : ∀ ψ : PebTest m, ψ.sat (encPebSyn d pcat htot_le) (encHeadSyn d c.state pcat c.head.val htot_le) =
      ψ.sat (peb'.map Fin.val) j.val := fun ψ => by simpa [pcat, d, c, map_append] using hmp ψ
  have hen_t'_real : enabledAt (peb'.map Fin.val) j.val t' = true := by
    simp only [enabledAt, and_eq_true, decide_eq_true_eq, length_map] at hen_t' ⊢
    refine ⟨⟨hlen, by rw [← hmp' t'.test]; simpa [syncCfgGen, pcat, d, c, map_append] using hen_t'.1.2⟩, ?_⟩
    cases hop' : t'.op with
    | nop => simp [enabled]
    | drop k => simp only [hop', enabled, encPebSyn_length, depth, descOf, length_map] at hen_t' ⊢
                exact hen_t'.2
    | lift k =>
        have hle_enc := hen_t'.2; simp only [hop', enabled, encPebSyn_length, depth, descOf, length_map] at hle_enc
        split_ifs at hle_enc with hk_lt; simp only [decide_eq_true_eq] at hle_enc; have hh_sat := hmp' (.headEq k)
        simp only [sat, encPebSyn_length, depth, descOf, length_map, hk_lt, ↓reduceDIte, d] at hh_sat
        have hval : (peb'.map Fin.val)[k.val]'(by simp [hk_lt]) = j.val := (of_decide_eq_true (hh_sat.symm.trans
          (decide_eq_true (by simpa [syncCfgGen, pcat, d, c, map_append] using hle_enc.2)))).symm
        simp only [enabled, length_map, hk_lt, ↓reduceDIte, decide_eq_true_eq]
        exact ⟨hle_enc.1, by simpa using hval.symm⟩
  rcases hbr with ⟨hop', hd', rfl⟩ | ⟨hop', hd', rfl⟩ | ⟨hop', hd', rfl⟩ |
      ⟨k, hk, z, _, _, hop', hd', _, rfl⟩ | ⟨hpos, k, hk, _, _, _, _, hop', hd', rfl⟩
  · have hst := cyc.step_cyc (cyc.emitIdx j)
    have happ_p := shiftOpAt_applyFin_append d.totalOffset_add_le (pref := encPebBlocks cyc peb')
      ((and_eq_true _ _).mp hst.2.2.2.1).2
    rw [show c₂'' = simFwdCfgGen cyc (fwdArcPosGen cyc j 1) t'.dst peb' hlen from by
      rw [hc2'', fwdArcPosGen_succ_eq_nextCyc cyc j 0, fwdArcPosGen_zero cyc j]
      dsimp only [simFwdCfgGen, syncCfgGen, compGenPT, nextCyc]; rw [happ_p, hst.2.2.2.2]; rfl] at ih
    exact .step (c₂ := ⟨t'.dst, peb', moveHead .right j⟩)
      ⟨ht', hsrc_t'.symm, hsym_t'.symm, hen_t'_real, by simp [hop', hd', applyFin]⟩
      (ih (.simFwd t'.dst peb' hlen j 1 (le_refl 1) (one_le_fwdDistGen cyc j) hd'))
  · let jP := moveHead .left j
    have hemit_j : cyc.emitIdx j = fwdArcPosGen cyc jP (fwdDistGen cyc jP) := by
      rw [fwdArcPosGen_fwdDist cyc jP]; exact congrArg cyc.emitIdx (moveHead_rev_cancel .left j).symm
    rw [show c₂'' = simBwdCfgGen cyc (fwdArcPosGen cyc jP (fwdDistGen cyc jP)) t'.dst peb' hlen from by
      rw [hc2'', ← hemit_j]; simp [simBwdCfgGen, syncCfgGen, compGenPT, applyFin, c, d]] at ih
    exact .step (c₂ := ⟨t'.dst, peb', jP⟩)
      ⟨ht', hsrc_t'.symm, hsym_t'.symm, hen_t'_real, by simp [hop', hd', applyFin, jP]⟩
      (ih (.simBwd t'.dst peb' hlen jP (fwdDistGen cyc jP) (one_le_fwdDistGen cyc jP) (le_refl _) hd'))
  · rw [show c₂'' = syncCfgGen cyc j t'.dst peb' hlen from by
      rw [hc2'']; simp [syncCfgGen, compGenPT, applyFin, moveHead, c, d]] at ih
    exact .step (c₂ := ⟨t'.dst, peb', j⟩)
      ⟨ht', hsrc_t'.symm, hsym_t'.symm, hen_t'_real, by simp [hop', hd', applyFin, moveHead]⟩
      (ih (.sync t'.dst peb' hlen j))
  · have hpeb_lt : peb'.length < m := by have := k.isLt; simp only [d, depth, descOf, length_map] at hk; omega
    have hlt_n : c.peb.length < n + 1 := Nat.lt_succ_of_le (cyc_peb_le cyc _)
    have hz_eq : z = ⟨c.peb.length, hlt_n⟩ := Fin.ext (by
      simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and] at hen''
      have hlen_c := (exactStackLenTest_sat _ _ _ hen''.1.1).mp hen''.1.2.1
      simp only [syncCfgGen, length_map, length_append] at hlen_c
      have := descOf_totalOffset cyc peb' hlen; dsimp only [d, c] at *; omega)
    subst hz_eq
    rw [show c₂'' = ⟨.dropWait c.state q' d ⟨c.peb.length, hlt_n⟩ ⟨0, zero_lt_succ n⟩,
        encPebBlocks cyc peb' ++ c.peb ++ [c.head], moveHead .right c.head⟩ from by
      rw [hc2'']; simp [syncCfgGen, compGenPT, applyFin, append_assoc, d, c]] at ih
    simpa using ih (.dropWait q' peb' hlen hpeb_lt j ⟨0, zero_lt_succ n⟩ _ _
      (by rw [descOf_totalOffset]; exact List.take_of_length_le (by simp [c]; omega)))
  · have hpos_len : 0 < peb'.length := by simpa [d, depth, descOf] using hpos
    have hlast_lt : peb'.length - 1 < peb'.length := by omega
    have hen_l := ((and_eq_true _ _).mp hen_t'_real).2; simp only [hop', enabled, length_map] at hen_l
    split_ifs at hen_l with hk_lt; simp only [decide_eq_true_eq, getElem_map] at hen_l
    have hkeq : k.val = peb'.length - 1 := by simp [depth, descOf, d] at hk; omega
    have hj_top : peb'[peb'.length - 1]'hlast_lt = j :=
      Fin.ext ((show (peb'[peb'.length - 1]'hlast_lt).val = (peb'[k.val]'hk_lt).val by simp [hkeq]).trans hen_l.2.symm)
    rw [show c₂'' = ⟨.liftWait c.state q' d (d.topZ hpos), encPebBlocks cyc peb' ++ c.peb,
        moveHead .right c.head⟩ from by rw [hc2'']; simp [syncCfgGen, compGenPT, applyFin, d, c]] at ih
    simpa using ih (.liftWait q' peb' hlen hpos j _ _ _ hj_top (by rw [descOf_totalOffset]; exact List.take_left' rfl))
private theorem compGenPT_rel_fwd_dropWait (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (cyc : CycleRun n T u
    v) {c₂'' : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length} {t'' : PebTrans (CompGenState Q Q' n m) α Δ
    (compGenPebs n m)} {w' : List Δ} {q' : Q'} {peb' : List (Fin (v.length + 1))} (hlen : peb'.length ≤ m) (hlt :
    peb'.length < m) {j : Fin (v.length + 1)} {step : Fin (n + 1)} {peb_cur : List (Fin (u.length + 1))} {h_cur : Fin
    (u.length + 1)} (htk : peb_cur.take ((descOf cyc peb' hlen).totalOffset + (cyc.cfg (cyc.emitIdx j)).peb.length + 1)
    = encPebBlocks cyc peb' ++ (cyc.cfg (cyc.emitIdx j)).peb ++ [(cyc.cfg (cyc.emitIdx j)).head]) (hs : (compGenPT
    alphaList T T').Step u ⟨.dropWait (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen) ⟨(cyc.cfg (cyc.emitIdx
    j)).peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ step, peb_cur, h_cur⟩ t'' c₂'') (ih : ∀ {q'₂ peb'₂ j₂},
    Phase2GenState T' cyc c₂'' q'₂ peb'₂ j₂ → T'.Run v ⟨q'₂, peb'₂, j₂⟩ (T'.acceptCfg v) w') : T'.Run v ⟨q', peb', j⟩
    (T'.acceptCfg v) (t''.out ++ w') := by
  have hDetC := wrapPT_isDet hCan hRev.1; rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
  let d := descOf cyc peb' hlen; let c := cyc.cfg (cyc.emitIdx j)
  cases compGenPT_mem_cases ht'' with
  | dropLoop _ _ _ _ _ _ _ _ _ _ _ _ he =>
      subst he; obtain ⟨rfl, rfl, rfl, hzq, rfl⟩ := CompGenState.dropWait.inj hsrc''
      rw [show c₂'' = ⟨.dropWait c.state q' d ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ step,
        peb_cur, moveHead .right h_cur⟩ from by rw [hc2'']; simp [compGenPT, applyFin, ← hzq, c, d]] at ih
      exact ih (.dropWait q' peb' hlen hlt j step peb_cur (moveHead .right h_cur) htk)
  | dropStep _ _ _ _ _ _ _ _ _ _ _ _ _ he =>
      subst he; obtain ⟨rfl, rfl, rfl, hzq, rfl⟩ := CompGenState.dropWait.inj hsrc''
      simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''
      have hcur_len : peb_cur.length = d.totalOffset + c.peb.length + 1 + step.val := by
        simp only [sat, exactStackLenTest_sat _ _ _ hen''.1.1, and_eq_true, length_map] at hen''
        have := Fin.mk.inj hzq; dsimp only [d, c] at *; omega
      rw [show c₂'' = ⟨.dropWait c.state q' d ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩
          ⟨step.val + 1, by omega⟩, peb_cur ++ [h_cur], moveHead .right h_cur⟩ from by
        rw [hc2'']; simp [compGenPT, applyFin, ← hzq, c, d]] at ih
      exact ih (.dropWait q' peb' hlen hlt j ⟨step.val + 1, by omega⟩ (peb_cur ++ [h_cur]) _
        (by dsimp only [d, c] at hcur_len; rw [List.take_append_of_le_length (by omega)]; exact htk))
  | dropFinish d₀ hd₀ q₀ z₀ s₀ hsq t a' t' hcur htgt hp1 hp2 ht ho hq ht' hsy' hop hdir he =>
      subst he; obtain ⟨hq_eq, hq'_eq, hd_eq, hz_eq, _⟩ := CompGenState.dropWait.inj hsrc''; subst hd_eq hq'_eq
      simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''; have hle_m := hen''.1.1; have hsat := hen''.1.2
      simp only [sat, exactStackLenTest_sat _ _ _ hle_m, and_eq_true] at hsat
      obtain ⟨hlen_cur, hhd_eq, hpre_eq, hxi⟩ := hsat
      have hlen_cur' : peb_cur.length = (descOf cyc peb' hlen).totalOffset + 2 * z₀.val + 1 := by
        simpa [length_map] using hlen_cur
      have hze : z₀.val = (cyc.cfg (cyc.emitIdx j)).peb.length := Fin.mk.inj hz_eq.symm
      rw [pebEqPrefixTest_sat _ _ _ _ (by omega) (by rw [hlen_cur]; omega)] at hpre_eq
      have hd_tot := descOf_totalOffset cyc peb' hlen
      have htk_at : ∀ idx (hi : idx < (descOf cyc peb' hlen).totalOffset + z₀.val + 1),
          peb_cur[idx]'(by omega) = (encPebBlocks cyc peb' ++ (cyc.cfg (cyc.emitIdx j)).peb ++
            [(cyc.cfg (cyc.emitIdx j)).head])[idx]'(by simp; omega) := fun idx hi => by
        have hg := congrArg (fun l => l[idx]?) htk
        rw [getElem?_eq_getElem (by rw [length_take_of_le (by omega)]; omega), List.getElem_take,
          getElem?_eq_getElem (by simp; omega)] at hg; exact Option.some.inj hg
      have hcur_eq : peb_cur = encPebBlocks cyc (peb' ++ [j]) ++ (cyc.cfg (cyc.emitIdx j)).peb := by
        simp only [encPebBlocks_append_single, ← append_assoc]
        apply List.ext_getElem (by simp [hd_tot, hze, hlen_cur']; omega)
        intro idx h1 h2; by_cases hi : idx < (descOf cyc peb' hlen).totalOffset + z₀.val + 1
        · rw [getElem_append_left (by simp; omega)]; exact htk_at idx hi
        · have hpre := hpre_eq (idx - ((descOf cyc peb' hlen).totalOffset + z₀.val + 1)) (by omega)
          simp only [getElem_map] at hpre
          have hpeb_val : peb_cur[(descOf cyc peb' hlen).totalOffset +
              (idx - ((descOf cyc peb' hlen).totalOffset + z₀.val + 1))]'(by omega) = peb_cur[idx]'h1 :=
            Fin.ext (by simpa [show (descOf cyc peb' hlen).totalOffset + z₀.val + 1 +
              (idx - ((descOf cyc peb' hlen).totalOffset + z₀.val + 1)) = idx by omega] using hpre)
          rw [getElem_append_right (by simp; omega)]; refine hpeb_val.symm.trans ((htk_at _ (by omega)).trans ?_)
          rw [getElem_append_left (by simp; omega), getElem_append_right (by simp [hd_tot])]
          congr 1; simp [hd_tot, hze]; omega
      have hc_hd : h_cur = (cyc.cfg (cyc.emitIdx j)).head := by
        rw [dite_eq_left_of_eq_true (eq_true (by rw [hlen_cur]; omega)), decide_eq_true_eq, getElem_map] at hhd_eq
        exact Fin.ext (hhd_eq.trans (congrArg Fin.val ((htk_at _ (by omega)).trans
          (by rw [getElem_append_right (by simp [hd_tot, hze])]; simp [hd_tot, hze]))))
      have hd_push : (descOf cyc peb' hlen).push q₀ z₀ hd₀ =
          descOf cyc (peb' ++ [j]) (by simpa using succ_le_of_lt hlt) := by
        have hze_fin : z₀ = ⟨(cyc.cfg (cyc.emitIdx j)).peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ := Fin.ext hze
        subst hze_fin; simpa [hq_eq] using descOf_push cyc peb' hlt j
      obtain ⟨_, _, hen_tx, hψ⟩ := enabledAt_xiBar_T _ q₀ hle_m hxi; simp only [hd_push, hcur_eq, hc_hd] at hψ
      have hψ' : (t'.op.transformTest t'.test).sat (peb'.map Fin.val ++ [j.val]) j.val = true := by
        simpa using (mapTest_encPebBlocks hCan hRev.2 cyc (peb' ++ [j]) (by simpa using succ_le_of_lt hlt) j
          (t'.op.transformTest t'.test)).symm.trans (by simpa [hq_eq] using hψ)
      have hdrop_tx : (peb_cur.map Fin.val).drop ((descOf cyc peb' hlen).push q₀ z₀ hd₀).totalOffset =
          (cyc.cfg (cyc.emitIdx j)).peb.map Fin.val := by
        rw [hd_push, descOf_totalOffset, hcur_eq, map_append, drop_left' (by simp)]
      have ht_mem_cyc : t = cyc.tr (cyc.emitIdx j) := wrapStep_det hDetC cyc (cyc.emitIdx j) ht
        (hq_eq.trans hq.symm) (by simpa [hc_hd] using hsym'') (by rwa [hdrop_tx, hc_hd] at hen_tx)
      have haeq : a' = readCirc v j := (List.cons.inj (ho.symm.trans (ht_mem_cyc ▸ cyc.emitIdx_out j))).1
      have hop_k : t'.op = .drop ⟨peb'.length, hlt⟩ := by simpa [depth, descOf] using hop
      have htest' : t'.test.sat (peb'.map Fin.val) j.val = true := by
        rw [← sat_transformTest (show t'.op.enabled (peb'.map Fin.val) j.val = true by simp [hop_k, enabled])]
        simpa [hop_k, PebOp.apply] using hψ'
      rw [show c₂'' = syncCfgGen cyc j t'.dst (peb' ++ [j]) (by simpa using succ_le_of_lt hlt) from by
        rw [hc2'']; dsimp only [syncCfgGen, compGenPT]; rw [applyFin, moveHead]
        simp [hd_push, hcur_eq, hc_hd, hq_eq]] at ih
      exact .step ⟨ht', rfl, (hsy'.trans haeq).symm, by simp [enabledAt, hlen, htest', hop_k, enabled],
        by simp [hop_k, applyFin, hdir, moveHead]⟩ (ih (.sync t'.dst (peb' ++ [j]) _ j))
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
  | _ => subst_vars; cases hsrc''
private theorem compGenPT_rel_fwd_liftWait (cyc : CycleRun n T u v) {c₂'' : Cfg (CompGenState Q Q' n m) (compGenPebs n
    m) u.length} {t'' : PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)} {w' : List Δ} {q' : Q'} {peb' : List
    (Fin (v.length + 1))} (hlen : peb'.length ≤ m) (hpos : 0 < (descOf cyc peb' hlen).depth) {j : Fin (v.length + 1)}
    {rem : Fin (n + 1)} {peb_cur : List (Fin (u.length + 1))} {h_cur : Fin (u.length + 1)} (hj_top : peb'[peb'.length -
    1]'(by simpa [depth, descOf] using hpos) = j) (htk : peb_cur.take (descOf cyc peb' hlen).totalOffset = encPebBlocks
    cyc peb') (hs : (compGenPT alphaList T T').Step u ⟨.liftWait (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb'
    hlen) rem, peb_cur, h_cur⟩ t'' c₂'') (ih : ∀ {q'₂ peb'₂ j₂}, Phase2GenState T' cyc c₂'' q'₂ peb'₂ j₂ → T'.Run v
    ⟨q'₂, peb'₂, j₂⟩ (T'.acceptCfg v) w') : T'.Run v ⟨q', peb', j⟩ (T'.acceptCfg v) (t''.out ++ w') := by
  rcases hs with ⟨ht'', hsrc'', _, hen'', hc2''⟩; set d := descOf cyc peb' hlen; set c := cyc.cfg (cyc.emitIdx j)
  cases compGenPT_mem_cases ht'' with
  | liftLoop _ _ _ _ _ _ _ _ _ _ he =>
      subst he; obtain ⟨hq_eq, rfl, rfl, rfl⟩ := CompGenState.liftWait.inj hsrc''
      rw [show c₂'' = ⟨.liftWait c.state q' d rem, peb_cur, moveHead .right h_cur⟩ from by
        rw [hc2'']; simp [compGenPT, applyFin, hq_eq]] at ih
      exact ih (.liftWait q' peb' hlen hpos j rem peb_cur (moveHead .right h_cur) hj_top htk)
  | liftStep d₁ hpos₁ _ _ _ hz₁ _ _ _ _ _ _ he =>
      subst he; obtain ⟨hq_eq, rfl, rfl, rfl⟩ := CompGenState.liftWait.inj hsrc''
      simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''
      have hsat := hen''.1.2; simp only [sat, exactStackLenTest_sat _ _ _ hen''.1.1, and_eq_true] at hsat
      have hlen_cur : peb_cur.length = d.totalOffset + rem.val := by simpa [length_map] using hsat.1
      rw [show c₂'' = ⟨.liftWait c.state q' d ⟨rem.val - 1, by omega⟩, peb_cur.dropLast, moveHead .right h_cur⟩ from by
        rw [hc2'']; simp [compGenPT, applyFin, hq_eq]] at ih
      exact ih (.liftWait q' peb' hlen hpos₁ j ⟨rem.val - 1, by omega⟩ peb_cur.dropLast _ hj_top
        (by dsimp only [d] at hlen_cur; rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]; exact
          htk))
  | liftDone d₁ hpos₁ _ _ _ _ _ _ _ he =>
      subst he; obtain ⟨hq_eq, rfl, rfl, rfl⟩ := CompGenState.liftWait.inj hsrc''
      simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''
      have hsat := hen''.1.2; simp only [sat, exactStackLenTest_sat _ _ _ hen''.1.1, and_eq_true] at hsat
      have hlen_cur : peb_cur.length = d.totalOffset := by simpa [length_map] using hsat.1
      have hne := ne_nil_of_length_pos (show 0 < peb'.length by simpa [d, depth, descOf] using hpos₁)
      have hpeb_split : peb' = peb'.dropLast ++ [j] := by
        rw [← hj_top, ← getLast_eq_getElem hne]; exact (List.dropLast_append_getLast hne).symm
      have hfull' : peb_cur = encPebBlocks cyc peb'.dropLast ++ c.peb ++ [c.head] := by
        rw [(List.take_of_length_le (by omega)).symm.trans htk]
        (conv_lhs => rw [hpeb_split]); rw [encPebBlocks_append_single, ← append_assoc]
      have hpop_tot : d.pop.totalOffset = (encPebBlocks cyc peb'.dropLast).length := by
        rw [show d.pop = descOf cyc peb'.dropLast (le_trans (by simp) hlen) by
          simp [d, pop, descOf, map_dropLast]]; exact descOf_totalOffset cyc _ _
      have htop_z : (d.topZ hpos₁).val = c.peb.length := by simp [d, c, topZ, descOf, getLast_eq_getElem, hj_top]
      have hhd_cur : h_cur = c.head := by
        have hhd_sat := hsat.2
        rw [dite_eq_left_of_eq_true (eq_true (by rw [length_map, hfull']; simp [hpop_tot, htop_z])),
          decide_eq_true_eq, getElem_map] at hhd_sat
        have hg := congrArg (fun l => l[d.pop.totalOffset + (d.topZ hpos₁).val]?) hfull'
        rw [getElem?_eq_getElem (by rw [hfull']; simp [hpop_tot, htop_z]),
          getElem?_eq_getElem (by simp [hpop_tot, htop_z]), getElem_append_right (by simp [hpop_tot, htop_z])] at hg
        exact Fin.ext (hhd_sat.trans (by simpa [hpop_tot, htop_z] using congrArg Fin.val (Option.some.inj hg)))
      rw [show c₂'' = ⟨.liftDone c.state q' d, peb_cur.dropLast, h_cur⟩ from by
        rw [hc2'']; simp [compGenPT, applyFin, moveHead, ← hq_eq]] at ih
      exact ih (.liftDone q' peb' hlen hpos₁ j peb_cur.dropLast h_cur hj_top (by rw [hfull']; exact
        List.dropLast_concat) hhd_cur)
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
  | _ => subst_vars; cases hsrc''
private theorem compGenPT_rel_fwd_liftDone (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (cyc : CycleRun n T u
    v) {c₂'' : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length} {t'' : PebTrans (CompGenState Q Q' n m) α Δ
    (compGenPebs n m)} {w' : List Δ} {q' : Q'} {peb' : List (Fin (v.length + 1))} (hlen : peb'.length ≤ m) (hpos : 0 <
    (descOf cyc peb' hlen).depth) {j : Fin (v.length + 1)} {peb_cur : List (Fin (u.length + 1))} {h_cur : Fin (u.length
    + 1)} (hj_top : peb'[peb'.length - 1]'(by simpa [depth, descOf] using hpos) = j) (hpeb_eq : peb_cur = encPebBlocks
    cyc peb'.dropLast ++ (cyc.cfg (cyc.emitIdx j)).peb) (hhd_eq : h_cur = (cyc.cfg (cyc.emitIdx j)).head) (hs :
    (compGenPT alphaList T T').Step u ⟨.liftDone (cyc.cfg (cyc.emitIdx j)).state q' (descOf cyc peb' hlen), peb_cur,
    h_cur⟩ t'' c₂'') (ih : ∀ {q'₂ peb'₂ j₂}, Phase2GenState T' cyc c₂'' q'₂ peb'₂ j₂ → T'.Run v ⟨q'₂, peb'₂, j₂⟩
    (T'.acceptCfg v) w') : T'.Run v ⟨q', peb', j⟩ (T'.acceptCfg v) (t''.out ++ w') := by
  have hDetC := wrapPT_isDet hCan hRev.1; rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
  set d := descOf cyc peb' hlen; set c := cyc.cfg (cyc.emitIdx j)
  cases compGenPT_mem_cases ht'' with
  | liftFinish d₁ hpos₁ t a' t' _ hdm₁ ht ho hq ht' hsy' hop hdir he =>
      subst he; obtain ⟨hq_eq, hq'_eq, rfl⟩ := CompGenState.liftDone.inj hsrc''
      simp only [enabledAt, and_eq_true, decide_eq_true_eq] at hen''; have hle_m := hen''.1.1; have hsat := hen''.1.2
      simp only [sat, exactStackLenTest_sat _ _ _ hle_m, and_eq_true] at hsat
      have hpos_len : 0 < peb'.length := by simpa [d, depth, descOf] using hpos₁
      have hlt_p : peb'.dropLast.length < m := by simp; omega
      have hpop : d.pop = descOf cyc peb'.dropLast (le_of_lt hlt_p) := by simp [d, pop, descOf, map_dropLast]
      have hpop_tot : d.pop.totalOffset = (encPebBlocks cyc peb'.dropLast).length := by
        rw [hpop]; exact descOf_totalOffset cyc _ _
      obtain ⟨_, _, hen_t, hψ⟩ := enabledAt_xiBar_T _ _ hle_m hsat.2
      have hdrop_peb : (peb_cur.map Fin.val).drop d.pop.totalOffset = c.peb.map Fin.val := by
        rw [hpeb_eq, map_append, drop_left' (by simp [hpop_tot])]
      have ht_mem_cyc : t = cyc.tr (cyc.emitIdx j) := wrapStep_det hDetC cyc (cyc.emitIdx j) ht
        (hq_eq.trans hq.symm) (by simpa [hhd_eq] using hsym'') (by rwa [hdrop_peb, hhd_eq] at hen_t)
      subst ht_mem_cyc; have haeq : a' = readCirc v j := (List.cons.inj (ho.symm.trans (cyc.emitIdx_out j))).1
      have hψ' : (t'.op.transformTest t'.test).sat (peb'.dropLast.map Fin.val) j.val = true :=
        (mapTest_encPebBlocks hCan hRev.2 cyc peb'.dropLast (le_of_lt hlt_p) j
          (t'.op.transformTest t'.test)).symm.trans (by simpa [hpop, hpeb_eq, hhd_eq, hq_eq, map_append, d, c] using hψ)
      have hen_lift : t'.op.enabled (peb'.map Fin.val) j.val = true := by
        simp only [hop, enabled, length_map, depth, d, descOf]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.sub_lt hpos_len Nat.one_pos))]
        simp only [decide_eq_true_eq, getElem_map, hj_top, and_true]; omega
      have htest' : t'.test.sat (peb'.map Fin.val) j.val = true := by
        rw [← sat_transformTest hen_lift, show t'.op.apply (peb'.map Fin.val) j.val = peb'.dropLast.map Fin.val by
          simp [hop, PebOp.apply, map_dropLast]]; exact hψ'
      rw [show c₂'' = syncCfgGen cyc j t'.dst peb'.dropLast (le_of_lt hlt_p) from by
        rw [hc2'']; dsimp only [syncCfgGen, compGenPT]; rw [applyFin, moveHead]
        simp [hpop, hpeb_eq, hhd_eq, hq_eq, c]] at ih
      exact .step ⟨ht', hq'_eq, (hsy'.trans haeq).symm, by simp [enabledAt, hlen, htest', hen_lift],
        by simp [hop, applyFin, hdir, moveHead]⟩ (ih (.sync t'.dst peb'.dropLast _ j))
  | syncNop _ _ _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hsrc''
  | simMove _ _ _ _ _ _ _ hbr => rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hsrc''
  | _ => subst_vars; cases hsrc''
private theorem compGenPT_rel_fwd (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (cyc : CycleRun n T u v) {c''
    cEnd : Cfg (CompGenState Q Q' n m) (compGenPebs n m) u.length} {w' : List Δ} (hrun : (compGenPT alphaList T T').Run
    u c'' cEnd w') (hcEnd : cEnd = (compGenPT alphaList T T').acceptCfg u) : ∀ {q' peb' j}, Phase2GenState T' cyc c'' q'
    peb' j → T'.Run v ⟨q', peb', j⟩ (T'.acceptCfg v) w' := by
  have hDetC := wrapPT_isDet hCan hRev.1; have hRevC := wrapPT_isRevDet hCan hRev.2
  induction hrun with
  | nil _ =>
      intro q' peb' j hph; cases hph with
      | sync q' peb' hlen j =>
          have hst_eq : (cyc.cfg (cyc.emitIdx j)).state = T.start ∧ q' = T'.accept ∧
              descOf cyc peb' hlen = StackDesc.empty := by
            simpa [syncCfgGen, compGenPT, acceptCfg] using congrArg Cfg.state hcEnd
          have he0 : cyc.emitIdx j = ⟨0, by have := cyc.len_ge; omega⟩ := by
            by_contra hne; exact cyc.cfg_ne_start (cyc.emitIdx j) (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)) hst_eq.1
          obtain rfl : j = ⟨0, zero_lt_succ _⟩ := cyc.emitIdx_mono.injective (he0.trans cyc.emitIdx_zero.symm)
          obtain rfl : peb' = [] := List.length_eq_zero_iff.mp
            (by simpa [descOf, depth, StackDesc.empty] using congrArg depth hst_eq.2.2)
          rw [hst_eq.2.1]; exact .nil _
      | _ => simp [simFwdCfgGen, simBwdCfgGen, compGenPT, acceptCfg] at hcEnd
  | @step c₁'' c₂'' c₃'' t'' w' hs _ ih =>
      intro q' peb' j hph; cases hph with
      | sync q' peb' hlen j => exact compGenPT_rel_fwd_sync hCan hRev cyc hlen hs (ih hcEnd)
      | dropWait q' peb' hlen hlt j _ _ _ htk => exact compGenPT_rel_fwd_dropWait hCan hRev cyc hlen hlt htk hs (ih
        hcEnd)
      | liftWait q' peb' hlen hpos j _ _ _ hj_top htk =>
          exact compGenPT_rel_fwd_liftWait cyc hlen hpos hj_top htk hs (ih hcEnd)
      | liftDone q' peb' hlen hpos j _ _ hj_top hpeb_eq hhd_eq =>
          exact compGenPT_rel_fwd_liftDone hCan hRev cyc hlen hpos hj_top hpeb_eq hhd_eq hs (ih hcEnd)
      | simFwd q' peb' hlen jPrev k hk1 hkd hdir =>
          rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
          obtain ⟨t, ht, _, _, hs', hbr⟩ := compGenPT_src_sim_spec ht'' hen'' (by simpa [simFwdCfgGen] using
            hsrc''.symm)
          rcases hbr with ⟨_, _, hq, hen_t, ⟨ho, rfl⟩ | ⟨⟨a', ho⟩, rfl⟩⟩ | ⟨hc, _⟩ <;> try cases hc
          all_goals
            have hteq := wrapStep_det hDetC cyc (fwdArcPosGen cyc jPrev k) ht (by simpa [simFwdCfgGen] using hq.symm)
              (by dsimp only [simFwdCfgGen] at hsym''; exact hsym''.trans hs'.symm)
              (by simpa [simFwdCfgGen, descOf_totalOffset] using hen_t)
            subst hteq
          · by_cases hlt : k < fwdDistGen cyc jPrev
            · have hst := cyc.step_cyc (fwdArcPosGen cyc jPrev k)
              have happ_p := shiftOpAt_applyFin_append (descOf cyc peb' hlen).totalOffset_add_le
                (pref := encPebBlocks cyc peb') ((and_eq_true _ _).mp hst.2.2.2.1).2
              rw [show c₂'' = simFwdCfgGen cyc (fwdArcPosGen cyc jPrev (k + 1)) q' peb' hlen from by
                rw [hc2'', fwdArcPosGen_succ_eq_nextCyc]; dsimp only [simFwdCfgGen, compGenPT, nextCyc]
                rw [happ_p, hst.2.2.2.2]; rfl] at ih
              simpa using ih hcEnd (.simFwd q' peb' hlen jPrev (k + 1) (by omega) (by omega) hdir)
            · obtain rfl : k = fwdDistGen cyc jPrev := by omega
              rw [fwdArcPosGen_fwdDist, cyc.emitIdx_out] at ho; cases ho
          · by_cases hlt : k < fwdDistGen cyc jPrev
            · have hsil := fwdArcPosGen_silent cyc jPrev hk1 hlt; rw [ho] at hsil; cases hsil
            · obtain rfl : k = fwdDistGen cyc jPrev := by omega
              have hs_t := (CompGenState.sim.inj hsrc'').1.symm; rw [fwdArcPosGen_fwdDist] at hs_t
              rw [show c₂'' = syncCfgGen cyc (moveHead .right jPrev) q' peb' hlen from by
                rw [hc2'', fwdArcPosGen_fwdDist cyc jPrev]; dsimp only [syncCfgGen, simFwdCfgGen, compGenPT]
                rw [← hs_t]; simp [moveHead, applyFin]] at ih
              simpa using ih hcEnd (.sync q' peb' hlen (moveHead .right jPrev))
      | simBwd q' peb' hlen j k hk1 hkd hdir =>
          rcases hs with ⟨ht'', hsrc'', hsym'', hen'', hc2''⟩
          obtain ⟨t, ht, _, _, hs', hbr⟩ := compGenPT_src_sim_spec ht'' hen'' (by simpa [simBwdCfgGen] using
            hsrc''.symm)
          rcases hbr with ⟨hc, _⟩ | ⟨_, _, hq, hrev_t, ⟨ho, rfl⟩ | ⟨⟨a', ho⟩, rfl⟩⟩ <;> try cases hc
          all_goals
            have hk_pos : k - 1 + 1 = k := by omega
            have hpos_eq : fwdArcPosGen cyc j k = nextCyc cyc (fwdArcPosGen cyc j (k - 1)) := by
              rw [← fwdArcPosGen_succ_eq_nextCyc cyc j (k - 1), hk_pos]
            have hrev_t_drop : revEnabledAt (List.map Fin.val (cyc.cfg (fwdArcPosGen cyc j k)).peb) (moveHead (T.dir
              (cyc.cfg (fwdArcPosGen cyc j k)).state).rev (cyc.cfg (fwdArcPosGen cyc j k)).head).val t = true := by
              dsimp only [simBwdCfgGen] at hrev_t; rwa [map_append, drop_left' (by simp [descOf_totalOffset])] at hrev_t
            have hteq := wrapStep_revDet hRevC cyc (fwdArcPosGen cyc j (k - 1)) ht (by rw [← hpos_eq]; exact hq)
              (by rw [← hpos_eq]; dsimp only [simBwdCfgGen] at hsym''; exact hsym''.trans hs'.symm)
              (by rw [← hpos_eq, enabledAt_revTrans_iff]; exact hrev_t_drop)
            subst hteq; have hbc := cycBwdStepCfg cyc j (k - 1); rw [hk_pos] at hbc
            have hrev_en : (cyc.tr (fwdArcPosGen cyc j (k - 1))).op.rev.enabled (List.map Fin.val (cyc.cfg (fwdArcPosGen
              cyc j k)).peb) (cyc.cfg (fwdArcPosGen cyc j (k - 1))).head.val = true := by
              have h1 := hrev_t_drop; rw [← enabledAt_revTrans_iff, hbc.1] at h1; exact ((and_eq_true _ _).mp h1).2
            have happ_b : (shiftOpAt (descOf cyc peb' hlen).totalOffset (descOf cyc peb' hlen).totalOffset_add_le
                (cyc.tr (fwdArcPosGen cyc j (k - 1))).op.rev).applyFin
                (encPebBlocks cyc peb' ++ (cyc.cfg (fwdArcPosGen cyc j k)).peb) (cyc.cfg (fwdArcPosGen cyc j (k -
                  1))).head =
                encPebBlocks cyc peb' ++ (cyc.cfg (fwdArcPosGen cyc j (k - 1))).peb := by
              rw [shiftOpAt_applyFin_append _ hrev_en, hbc.2.1]
          · by_cases h1 : 1 < k
            · rw [show c₂'' = simBwdCfgGen cyc (fwdArcPosGen cyc j (k - 1)) q' peb' hlen from by
                rw [hc2'']; dsimp only [simBwdCfgGen, compGenPT]; rw [hbc.1, happ_b, hbc.2.2]] at ih
              simpa using ih hcEnd (.simBwd q' peb' hlen j (k - 1) (by omega) (by omega) hdir)
            · obtain rfl : k = 1 := by omega
              simp only [Nat.sub_self, fwdArcPosGen_zero] at ho; rw [cyc.emitIdx_out j] at ho; cases ho
          · by_cases h1 : 1 < k
            · have hsil := fwdArcPosGen_silent cyc j (k := k - 1) (by omega) (by omega); rw [ho] at hsil; cases hsil
            · obtain rfl : k = 1 := by omega
              simp only [Nat.sub_self, fwdArcPosGen_zero] at hbc happ_b
              rw [show c₂'' = syncCfgGen cyc j q' peb' hlen from by
                rw [hc2'']; dsimp only [simBwdCfgGen, syncCfgGen, compGenPT]
                simp only [Nat.sub_self, fwdArcPosGen_zero]; rw [hbc.1, happ_b, hbc.2.2]; rfl] at ih
              simpa using ih hcEnd (.sync q' peb' hlen j)
private theorem compGenPT_rel_bwd (hAlpha : ∀ a : α, a ∈ alphaList) (hCan : T.IsCanonicalEndpoints) (hRev :
    T.IsReversible) (hSt' : T'.IsStaticPebOps) (cyc : CycleRun n T u v) {c₁' c₂' : Cfg Q' m v.length} {w' : List Δ}
    (hlen : c₁'.peb.length ≤ m) (hrun : T'.Run v c₁' c₂' w') (hc2 : c₂' = T'.acceptCfg v) : (compGenPT alphaList T
    T').Run u (syncCfgGen cyc c₁'.head c₁'.state c₁'.peb hlen) ((compGenPT alphaList T T').acceptCfg u) w' := by
  induction hrun with
  | nil _ =>
      subst hc2; simp only [acceptCfg] at *
      rw [show (syncCfgGen cyc _ T'.accept [] hlen) = (compGenPT alphaList T T').acceptCfg u from syncCfgGen_accept cyc]
      exact .nil _
  | @step c₁' c₂' c₃' t' w' hs _ ih =>
      subst hc2; rcases hs with ⟨ht', hsrc', hsym', hen', hc2'⟩
      have hlen2 : c₂'.peb.length ≤ m := by
        rw [hc2', ← length_map (f := Fin.val), applyFin_map_val]
        exact op_apply_length_le (by simpa using hlen) ((and_eq_true _ _).mp hen').2
      set i := cyc.emitIdx c₁'.head; set t := cyc.tr i; set c := cyc.cfg i; have hst := cyc.step_cyc i
      have hout : t.out = [readCirc v c₁'.head] := cyc.emitIdx_out c₁'.head
      have htsym' : t'.sym = readCirc v c₁'.head := hsym'.symm
      have htail := ih hlen2 rfl; set d := descOf cyc c₁'.peb hlen; have hd_mem := descOf_mem_allDescs cyc c₁'.peb hlen
      have hd_tot : d.totalOffset = (encPebBlocks cyc c₁'.peb).length := descOf_totalOffset cyc c₁'.peb hlen
      have hmp := mapTest_encPebBlocks hCan hRev.2 cyc c₁'.peb hlen c₁'.head
      have hen_sub := ((and_eq_true _ _).mp hen').1; have hen_op := ((and_eq_true _ _).mp hen').2
      simp only [and_eq_true, decide_eq_true_eq, length_map] at hen_sub
      have hxi_sat : ∀ φ : PebTest m, φ.sat (c₁'.peb.map Fin.val) c₁'.head.val = true →
          (xiBar d t.src (.and t.test t.op.guard) φ).sat ((encPebBlocks cyc c₁'.peb ++ c.peb).map Fin.val) c.head.val =
            true := fun φ hφ => by rw [← hst.2.1]; exact xiBar_enc_sat hCan hRev.2 cyc c₁'.peb hlen c₁'.head φ hφ
      have htot_le : ((encPebBlocks cyc c₁'.peb ++ c.peb).map Fin.val).length ≤ compGenPebs n m := by
        have := d.totalOffset_add_le; have : c.peb.length ≤ n := cyc_peb_le cyc i; simp; omega
      cases hop : t'.op with
      | nop =>
          have hmem_s : (match T'.dir t'.dst with
              | .right => PebTrans.mk (.sync t.src t'.src d) t.sym (xiBar d t.src t.test t'.test)
                  (shiftOpAt d.totalOffset d.totalOffset_add_le t.op) t'.out (.sim t.dst .fwd t'.dst d)
              | .left => PebTrans.mk (.sync t.src t'.src d) t.sym (xiBar d t.src (.and t.test t.op.guard) t'.test)
                  .nop t'.out (.sim t.src .bwd t'.dst d)
              | .stay => PebTrans.mk (.sync t.src t'.src d) t.sym (xiBar d t.src (.and t.test t.op.guard) t'.test)
                  .nop t'.out (.sync t.src t'.dst d)) ∈ (compGenPT alphaList T T').trans := by
            refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inl
              (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1, ?_⟩⟩))))))
            simp only [hout]; exact mem_flatMap.mpr ⟨t', ht', by
              simp only [htsym', hop, beq_self_eq_true, ↓reduceIte]; cases T'.dir t'.dst <;> simp⟩
          have hnop_en : ∀ (dst : CompGenState Q Q' n m),
              enabledAt ((encPebBlocks cyc c₁'.peb ++ c.peb).map Fin.val) c.head.val
                (⟨.sync t.src t'.src d, t.sym, xiBar d t.src (.and t.test t.op.guard) t'.test, .nop, t'.out, dst⟩ :
                  PebTrans (CompGenState Q Q' n m) α Δ (compGenPebs n m)) = true := fun dst => by
            rw [enabledAt, and_eq_true, and_eq_true, decide_eq_true_eq]; exact ⟨⟨htot_le, hxi_sat _ hen_sub.2⟩, rfl⟩
          cases hdir : T'.dir t'.dst with
          | stay =>
              rw [hdir] at hmem_s; dsimp only at hmem_s
              have hc2_eq : c₂' = ⟨t'.dst, c₁'.peb, c₁'.head⟩ := by rw [hc2', hop, hdir]; simp [applyFin, moveHead]
              exact .step (c₂ := syncCfgGen cyc c₁'.head t'.dst c₁'.peb hlen)
                ⟨hmem_s, by simp [syncCfgGen, hst.2.1, hsrc', t, d, i], hst.2.2.1, hnop_en _,
                  by simp [syncCfgGen, compGenPT, hst.2.1, applyFin, moveHead, t, d, i]⟩
                (by convert htail using 2 <;> simp [hc2_eq])
          | right =>
              rw [hdir] at hmem_s; dsimp only at hmem_s
              have hchain := compGenPT_fwd_chain (alphaList := alphaList) cyc c₁'.head t'.dst c₁'.peb hlen hdir
                (mem_qMove_of_mem ht' t'.dst (Or.inr rfl) (by simp [hdir])) 1 (le_refl 1) (one_le_fwdDistGen cyc _)
              have hc2_eq : c₂' = ⟨t'.dst, c₁'.peb, moveHead .right c₁'.head⟩ := by
                rw [hc2', hop, hdir]; simp [applyFin]
              exact .step (c₂ := simFwdCfgGen cyc (fwdArcPosGen cyc c₁'.head 1) t'.dst c₁'.peb hlen)
                ⟨hmem_s, by simp [syncCfgGen, hst.2.1, hsrc', t, d, i], hst.2.2.1, by
                  dsimp only [syncCfgGen]; have henc := hst.2.2.2.1
                  simp only [enabledAt, and_eq_true, decide_eq_true_eq] at henc ⊢
                  refine ⟨⟨htot_le, (xiBar_sat _ _ _ _ _ _ htot_le).mpr ⟨by simp [hd_tot],
                      by simp [hd_tot]; exact cyc_peb_le cyc i,
                      by rw [map_append, drop_left' (by simp [hd_tot])]; exact henc.1.2,
                      by dsimp only [d, i]; rw [← hst.2.1]; simpa [map_append] using (hmp _).trans hen_sub.2⟩⟩,
                    by rw [shiftOpAt_enabled_iff d.totalOffset_add_le _ _ (by simp [hd_tot]), map_append,
                        drop_left' (by simp [hd_tot])]; exact henc.2⟩, by
                  rw [fwdArcPosGen_succ_eq_nextCyc cyc c₁'.head 0, fwdArcPosGen_zero]
                  dsimp only [simFwdCfgGen, syncCfgGen, compGenPT, nextCyc]
                  rw [shiftOpAt_applyFin_append d.totalOffset_add_le ((and_eq_true _ _).mp hst.2.2.2.1).2,
                    hst.2.2.2.2]; rfl⟩
                (hchain.append (by convert htail using 2 <;> simp [hc2_eq]))
          | left =>
              rw [hdir] at hmem_s; dsimp only at hmem_s; let jP := moveHead .left c₁'.head
              have hemit_i : i = fwdArcPosGen cyc jP (fwdDistGen cyc jP) := by
                rw [fwdArcPosGen_fwdDist cyc jP]; exact congrArg cyc.emitIdx (moveHead_rev_cancel .left c₁'.head).symm
              have hchain := compGenPT_bwd_chain (alphaList := alphaList) cyc jP t'.dst c₁'.peb hlen hdir
                (mem_qMove_of_mem ht' t'.dst (Or.inr rfl) (by simp [hdir]))
                (fwdDistGen cyc jP) (one_le_fwdDistGen cyc jP) (le_refl _)
              have hc2_eq : c₂' = ⟨t'.dst, c₁'.peb, jP⟩ := by rw [hc2', hop, hdir]; simp [applyFin, jP]
              exact .step (c₂ := simBwdCfgGen cyc (fwdArcPosGen cyc jP (fwdDistGen cyc jP)) t'.dst c₁'.peb hlen)
                ⟨hmem_s, by simp [syncCfgGen, hst.2.1, hsrc', t, d, i], hst.2.2.1, hnop_en _,
                  by rw [← hemit_i]; simp [simBwdCfgGen, syncCfgGen, compGenPT, hst.2.1, applyFin, t, d, i]⟩
                (hchain.append (by convert htail using 2 <;> simp [hc2_eq]))
      | drop k =>
          have hdir : T'.dir t'.dst = .stay := hSt' t' ht' (by simp [hop])
          simp only [hop, enabled, length_map, decide_eq_true_eq] at hen_op; have hlt : c₁'.peb.length < m := by omega
          have hk_eq : k.val = d.depth := by simp [d, depth, descOf, hen_op]
          have hz_le : d.totalOffset + c.peb.length ≤ compGenPebs n m := by
            have := d.totalOffset_add_le; have : c.peb.length ≤ n := cyc_peb_le cyc i; omega
          have hz_lt : d.totalOffset + c.peb.length < compGenPebs n m := by
            have hp := (d.push t.src ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩
              (by simpa [d, depth, descOf] using hlt)).totalOffset_add_le
            rw [totalOffset_push] at hp; dsimp only at hp; omega
          have hmem : PebTrans.mk (.sync t.src t'.src d) t.sym (.and (exactStackLenTest (d.totalOffset + c.peb.length) _
            hz_le) (xiBar d t.src (.and t.test t.op.guard) t'.test)) (.drop ⟨d.totalOffset + c.peb.length, hz_lt⟩) []
            (.dropWait t.src t'.src d ⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩ ⟨0, zero_lt_succ n⟩) ∈
            (compGenPT alphaList T T').trans := by
            refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inl
              (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1, ?_⟩⟩))))))
            simp only [hout]; refine mem_flatMap.mpr ⟨t', ht', ?_⟩
            simp only [htsym', hop, beq_self_eq_true, ↓reduceIte, hk_eq, ↓reduceDIte, hdir, mem_map, mem_finRange,
              true_and]
            exact ⟨⟨c.peb.length, Nat.lt_succ_of_le (cyc_peb_le cyc _)⟩, rfl⟩
          have hsat_trans : (t'.op.transformTest t'.test).sat (c₁'.peb.map Fin.val ++ [c₁'.head.val]) c₁'.head.val =
            true := by
            have := sat_transformTest (φ := t'.test) (peb := c₁'.peb.map Fin.val) (h := c₁'.head.val)
              (op := t'.op) (by simp [hop, enabled, hen_op]); simpa [hop, PebOp.apply] using this.trans hen_sub.2
          have hchain := compGenPT_drop_chain hAlpha hCan hRev.2 cyc c₁'.peb hlt c₁'.head ht' htsym'
            (by simp [hop, hen_op]) hdir hsat_trans
          have hc2_eq : c₂' = ⟨t'.dst, c₁'.peb ++ [c₁'.head], c₁'.head⟩ := by rw [hc2', hop, hdir]; simp [applyFin,
            moveHead]
          exact .step ⟨hmem, by simp [syncCfgGen, hst.2.1, hsrc', t, d, i], hst.2.2.1, by
              dsimp only [syncCfgGen, i, c] at htot_le ⊢
              simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and, exactStackLenTest_sat _ _ _ htot_le,
                enabled]
              exact ⟨⟨htot_le, by simp [hd_tot], hxi_sat _ hen_sub.2⟩, by simp [hd_tot]⟩,
              by simp [syncCfgGen, compGenPT, hst.2.1, applyFin, append_assoc, t, d, i, c]⟩
            (hchain.append (by convert htail using 2 <;> simp [hc2_eq]))
      | lift k =>
          have hdir : T'.dir t'.dst = .stay := hSt' t' ht' (by simp [hop])
          simp only [hop, enabled] at hen_op; split_ifs at hen_op with hk_lt
          simp only [length_map, decide_eq_true_eq] at hen_op; have hk_pos : 0 < c₁'.peb.length := by omega
          have hne : c₁'.peb ≠ [] := ne_nil_of_length_pos hk_pos
          have hl_elem : c₁'.peb[c₁'.peb.length - 1]'(by omega) = c₁'.head :=
            Fin.ext (by simpa [show c₁'.peb.length - 1 = k.val by omega] using hen_op.2.symm)
          have hpeb_split : c₁'.peb = c₁'.peb.dropLast ++ [c₁'.head] := by
            rw [← hl_elem, ← getLast_eq_getElem hne]; exact (List.dropLast_append_getLast hne).symm
          have hlt_p : c₁'.peb.dropLast.length < m := by simp; omega
          have hpos_d : 0 < d.depth := by simp [d, depth, descOf]; exact hk_pos
          have htop_st : d.topState hpos_d = c.state := by simp [d, c, topState, descOf, getLast_eq_getElem, hl_elem, i]
          have htop_z : (d.topZ hpos_d).val = c.peb.length := by simp [d, c, topZ, descOf, getLast_eq_getElem, hl_elem,
            i]
          have hd0_p := d.totalOffset_pop hpos_d; have hle : d.totalOffset + (d.topZ hpos_d).val ≤ compGenPebs n m :=
            le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ (d.topZ hpos_d).isLt) _) d.totalOffset_add_le
          have hslot : d.pop.totalOffset + (d.topZ hpos_d).val < compGenPebs n m := by omega
          have hle' : d.pop.totalOffset + (d.topZ hpos_d).val ≤ compGenPebs n m := by omega
          have hmem : PebTrans.mk (.sync t.src t'.src d) t.sym (.and (exactStackLenTest (d.totalOffset + (d.topZ
            hpos_d).val) _ hle) (.and (.headEq ⟨d.pop.totalOffset + (d.topZ hpos_d).val, hslot⟩) (.and (pebEqPrefixTest
            d.pop.totalOffset d.totalOffset (d.topZ hpos_d).val _ hle' hle) (xiBar d t.src (.and t.test t.op.guard)
            t'.test)))) .nop [] (.liftWait t.src t'.src d (d.topZ hpos_d)) ∈ (compGenPT alphaList T T').trans := by
            refine mem_append.mpr (Or.inl (mem_append.mpr (Or.inl (mem_append.mpr (Or.inl
              (mem_flatMap.mpr ⟨d, hd_mem, mem_flatMap.mpr ⟨t, hst.1, ?_⟩⟩))))))
            simp only [hout]; refine mem_flatMap.mpr ⟨t', ht', ?_⟩
            have htsrc_top : t.src = d.topState hpos_d := hst.2.1.symm.trans htop_st.symm
            have hkd : k.val + 1 = d.depth := by simp [d, depth, descOf]; omega
            simp only [htsym', hop, beq_self_eq_true, ↓reduceIte, hpos_d, hkd, htsrc_top, hdir, ↓reduceDIte,
              mem_singleton]
          have hpop_eq : d.pop.totalOffset = (encPebBlocks cyc c₁'.peb.dropLast).length := by
            rw [show d.pop = descOf cyc c₁'.peb.dropLast (le_of_lt hlt_p) by simp [pop, d, descOf, map_dropLast]]
            exact descOf_totalOffset cyc _ _
          have hstep : (compGenPT alphaList T T').Step u (syncCfgGen cyc c₁'.head c₁'.state c₁'.peb hlen) _
              ⟨.liftWait (d.topState hpos_d) t'.src d (d.topZ hpos_d), encPebBlocks cyc c₁'.peb ++ c.peb,
                moveHead .right c.head⟩ :=
            ⟨hmem, by simp [syncCfgGen, hst.2.1, hsrc', t, d, i], hst.2.2.1, by
              dsimp only [syncCfgGen, i, c] at htot_le htop_z ⊢
              simp only [enabledAt, and_eq_true, decide_eq_true_eq, sat_and,
                exactStackLenTest_sat _ _ _ htot_le, enabled, and_true]
              refine ⟨htot_le, by rw [length_map, length_append, hd_tot, htop_z], ?_, ?_, hxi_sat _ hen_sub.2⟩
              · simp only [sat]; (conv_lhs => rw [hpeb_split])
                simp [encPebBlocks_append_single, hpop_eq, htop_z, append_assoc]
              · have hpe := pebEqPrefix_append_self (encPebBlocks cyc c₁'.peb.dropLast) c.peb c.head
                  hpop_eq.symm htop_z.symm hle' (by omega) c.head.val
                have hpe_rw : encPebBlocks cyc c₁'.peb ++ c.peb = encPebBlocks cyc c₁'.peb.dropLast ++ c.peb ++
                  [c.head] ++ c.peb := by
                  (conv_lhs => rw [hpeb_split]); simp [encPebBlocks_append_single, append_assoc, i, c]
                simpa only [← hpe_rw, hd0_p] using hpe,
              by simp [syncCfgGen, compGenPT, hst.2.1, htop_st, applyFin, t, d, i, c]⟩
          have hsat_trans : (t'.op.transformTest t'.test).sat (c₁'.peb.dropLast.map Fin.val) c₁'.head.val = true := by
            have := sat_transformTest (φ := t'.test) (peb := c₁'.peb.map Fin.val) (h := c₁'.head.val)
              (op := t'.op) (by simp [hop, enabled, hen_op])
            simpa [hop, PebOp.apply, map_dropLast] using this.trans hen_sub.2
          have hchain := compGenPT_lift_chain hAlpha hCan hRev.2 cyc c₁'.peb.dropLast hlt_p c₁'.head ht' htsym'
            (by simp [hop]; exact Fin.ext (by simp; omega)) hdir hsat_trans
          have hc2_eq : c₂' = ⟨t'.dst, c₁'.peb.dropLast, c₁'.head⟩ := by rw [hc2', hop, hdir]; simp [applyFin, moveHead]
          have hch : (compGenPT alphaList T T').Run u ⟨.liftWait (d.topState hpos_d) t'.src d (d.topZ hpos_d),
            encPebBlocks cyc c₁'.peb ++ c.peb, moveHead .right c.head⟩ (syncCfgGen cyc c₁'.head t'.dst c₁'.peb.dropLast
            (le_of_lt hlt_p)) t'.out := by
            convert hchain using 2
            · congr 1
              · exact htop_st.trans (by simp [topState, descOf, c, i])
              · dsimp only [d]; congr 1
              · exact Fin.ext (htop_z.trans (by simp [topZ, descOf, c, i]))
            · rw [← hpeb_split]
          exact .step hstep (hch.append (by convert htail using 2 <;> simp [hc2_eq]))
end CompGenRelPriv
/-- Exact relational equivalence for `compGenPT` (`Theorem 4.6`):
`compGenPT alphaList T T'` realizes `{ (u, w) | ∃ v, (u, #v) ∈ T.rel ∧ (v, w) ∈ T'.rel }`. -/
theorem compGenPT_rel (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) {T : PebTransducer Q α (Option Γ) n} {T' :
    PebTransducer Q' Γ Δ m} (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hOut : T.IsSingleOutput) (hHead :
    IsHeadEndmarked T) (hCan' : T'.IsCanonicalEndpoints) (_hRev' : T'.IsReversible) (hFull' : IsFullRead T') (hSt' :
    T'.IsStaticPebOps) : (compGenPT alphaList T T').rel =
      { p : List α × List Δ | ∃ v : List Γ, (p.1, none :: v.map some) ∈ T.rel ∧ (v, p.2) ∈ T'.rel } := by
  ext ⟨u, w⟩; simp only [Set.mem_ofPred_eq, PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]; constructor
  · intro hr; obtain ⟨v, hTv⟩ := has_accepting_T_of_compGenPT hCan hHead hCan' hFull' hr
    obtain ⟨cyc⟩ := cycleRun_of_accepting hCan hOut hHead hTv
    refine ⟨v, hTv, ?_⟩; rw [← syncCfgGen_init (alphaList := alphaList) cyc] at hr
    exact compGenPT_rel_fwd hCan hRev cyc hr rfl (.sync T'.start [] (Nat.zero_le m) ⟨0, zero_lt_succ _⟩)
  · rintro ⟨v, hTv, hT'⟩; obtain ⟨cyc⟩ := cycleRun_of_accepting hCan hOut hHead hTv
    rw [← syncCfgGen_init (alphaList := alphaList) cyc]
    exact compGenPT_rel_bwd hAlpha hCan hRev hSt' cyc (c₁' := T'.initCfg v) (Nat.zero_le m) hT' rfl
/-- Full `Theorem 4.6` bundle for normalized general reversible composition (`compGenPT`). -/
theorem compGenPT_thm (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) {T : PebTransducer Q α (Option Γ) n} {T' :
    PebTransducer Q' Γ Δ m} (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) (hOut : T.IsSingleOutput) (hHead :
    IsHeadEndmarked T) (hCan' : T'.IsCanonicalEndpoints) (hRev' : T'.IsReversible) (hFull' : IsFullRead T') (hSt' :
    T'.IsStaticPebOps) : (compGenPT alphaList T T').IsCanonicalEndpoints ∧ (compGenPT alphaList T T').IsReversible ∧
    (compGenPT alphaList T T').rel = { p : List α × List Δ | ∃ v : List Γ, (p.1, none :: v.map some) ∈ T.rel ∧ (v, p.2)
    ∈ T'.rel } :=
  ⟨compGenPT_isCanonical hCan', compGenPT_isReversible hCan hRev hRev',
    compGenPT_rel alphaList hAlpha hCan hRev hOut hHead hCan' hRev' hFull' hSt'⟩
/-- End-to-end general reversible composition of an arbitrary reversible `n-PT=` `T` and an
arbitrary reversible `m-PT=` `T'`, realizing `T.rel ;; T'.rel` with `compGenPebs n m = (n + 1) * (m + 1)`
pebbles and polynomial states (`Theorem 4.6`). -/
def composeGenPT (alphaList : List α) (gammaList : List Γ) (T : PebTransducer Q α Γ n) (T' : PebTransducer Q' Γ Δ m) :
    PebTransducer (CompGenState (Option (NormOutState Q α Γ n)) (Option (SplitOpState Q')) n m) α Δ (compGenPebs n m) :=
  compGenPT alphaList (prependHashOutput (normalizeSingleOut T)) (normalizeFullRead gammaList (splitDropLiftMove T'))
/-- End-to-end `Theorem 4.6` correctness: canonical endpoints, reversibility preservation, and
exact relational composition `T.rel ;; T'.rel`. -/
theorem composeGenPT_thm (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) (gammaList : List Γ) (hGamma : ∀ g : Γ,
    g ∈ gammaList) {T : PebTransducer Q α Γ n} {T' : PebTransducer Q' Γ Δ m} (hCan : T.IsCanonicalEndpoints) (hRev :
    T.IsReversible) (hCan' : T'.IsCanonicalEndpoints) (hRev' : T'.IsReversible) : (composeGenPT alphaList gammaList T
    T').IsCanonicalEndpoints ∧ (composeGenPT alphaList gammaList T T').IsReversible ∧ (composeGenPT alphaList gammaList
    T T').rel = { p : List α × List Δ | ∃ v : List Γ, (p.1, v) ∈ T.rel ∧ (v, p.2) ∈ T'.rel } := by
  obtain ⟨hc, hr, hrel⟩ := compGenPT_thm alphaList hAlpha
    (prependHashOutput_isCanonical (normalizeSingleOut_isCanonical hCan))
    (prependHashOutput_isReversible (normalizeSingleOut_isCanonical hCan) (normalizeSingleOut_isReversible hRev))
    (prependHashOutput_isSingleOutput (normalizeSingleOut_isSingleOutput T))
    (prependHashOutput_isHeadEndmarked (normalizeSingleOut T))
    (normalizeFullRead_isCanonical gammaList (splitDropLiftMove_isCanonical hCan'))
    (normalizeFullRead_isReversible gammaList (splitDropLiftMove_isReversible hRev'))
    (normalizeFullRead_isFullRead gammaList (splitDropLiftMove T'))
    (normalizeFullRead_isStaticPebOps gammaList (splitDropLiftMove_isStaticPebOps T'))
  refine ⟨hc, hr, ?_⟩; dsimp only [composeGenPT]; rw [hrel, Set.ext_iff]; rintro ⟨u, w⟩
  simp only [Set.mem_ofPred_eq, prependHashOutput_rel _ (normalizeSingleOut_isCanonical hCan), normalizeSingleOut_rel,
    normalizeFullRead_rel gammaList hGamma (splitDropLiftMove_isCanonical hCan'), splitDropLiftMove_rel hRev'.2]
  exact ⟨fun ⟨v, ⟨v', hv', hT⟩, hT'⟩ =>
      ⟨v, (List.map_injective_iff.mpr (Option.some_injective Γ) (List.cons.inj hv').2) ▸ hT, hT'⟩,
    fun ⟨v, hT, hT'⟩ => ⟨v, ⟨v, rfl, hT⟩, hT'⟩⟩
end CompGenRel
end Sec1

/-! ## Section 2: Concrete Examples & Section 5 Decomposition Constructions -/
section Sec2
/-- Reversible `1`-pebble squaring transducer (`Example 3.2`, `Figure 1`, `6` states): for each
letter `a_i` of `u`, drops pebble `0` at `i`, emits `Sum.inl a_i` followed by `Sum.inr u`, lifts
pebble `0`, and advances to `i + 1`. -/
def squaringPT {α : Type} (alphaList : List α) : PebTransducer (Fin 6) α (α ⊕ α) 1 where
  dir | 0 => .stay | 5 => .stay | _ => .right; start := 0; accept := 5
  trans := [⟨0, none, .tt, .nop, [], 1⟩, ⟨1, none, .tt, .nop, [], 5⟩,
     ⟨2, none, .not (.headEq 0), .nop, [], 3⟩, ⟨3, none, .tt, .nop, [], 4⟩] ++
    alphaList.flatMap fun a =>
      [⟨1, some a, .tt, .drop 0, [.inl a], 2⟩, ⟨2, some a, .not (.headEq 0), .nop, [], 2⟩, ⟨3, some a, .tt, .nop, [.inr
        a], 3⟩, ⟨4, some a, .not (.headEq 0), .nop, [], 4⟩, ⟨4, some a, .headEq 0, .lift 0, [], 1⟩]
/-- `squaringPT` has canonical endpoints (`start = 0`, `accept = 5`, both stationary). -/
theorem squaringPT_isCanonical {α : Type} (alphaList : List α) : (squaringPT alphaList).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [squaringPT], fun t ht => ?_⟩
  simp only [squaringPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht
  rcases ht with (rfl | rfl | rfl | rfl) | ⟨a, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp [squaringPT]
/-- `squaringPT` is a basic `1`-pebble transducer (uses only `.tt`, `.headEq`, and `.not`). -/
theorem squaringPT_isBasic {α : Type} (alphaList : List α) : (squaringPT alphaList).IsBasic := by
  intro t ht; simp only [squaringPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht
  rcases ht with (rfl | rfl | rfl | rfl) | ⟨a, _, rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
/-- `squaringPT` is globally reversible (`IsDet ∧ IsRevDet`). -/
theorem squaringPT_isReversible {α : Type} (alphaList : List α) : (squaringPT alphaList).IsReversible := by
  constructor
  · intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
    simp only [squaringPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht₁ ht₂
    rcases ht₁ with (rfl | rfl | rfl | rfl) | ⟨a₁, _, rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases ht₂ with (rfl | rfl | rfl | rfl) | ⟨a₂, _, rfl | rfl | rfl | rfl | rfl⟩ <;>
      (dsimp only at hsrc hsym
       first | rfl | (cases hsrc; done) | (cases hsym; done) | (cases hsym; rfl)
             | (simp only [enabledAt, sat, and_eq_true, not_eq_true'] at he₁ he₂
                simp_all))
  · intro t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h', hr₁, hr₂⟩
    simp only [squaringPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht₁ ht₂
    rcases ht₁ with (rfl | rfl | rfl | rfl) | ⟨a₁, _, rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases ht₂ with (rfl | rfl | rfl | rfl) | ⟨a₂, _, rfl | rfl | rfl | rfl | rfl⟩ <;>
      (dsimp only at hdst hsym
       first | rfl | (cases hdst; done) | (cases hsym; done) | (cases hsym; rfl)
             | (simp only [revEnabledAt, PebOp.rev, enabled, PebOp.apply, sat,
                  and_eq_true, decide_eq_true_eq] at hr₁ hr₂; split_ifs at hr₁ hr₂ <;> simp_all))
/-- Reversible `0`-pebble iterated-factor reversal transducer (`Figure 15`, `5` states): over
alphabet `Option α` (`none` = factor separator, `some a` = letter), reverses each factor between
separators while preserving separator order. -/
def iterRevPT {α : Type} (alphaList : List α) : PebTransducer (Fin 5) (Option α) (Option α) 0 where
  dir | 0 => .stay | 1 => .right | 2 => .left | 3 => .right | 4 => .stay; start := 0; accept := 4; trans :=
    [⟨0, none, .tt, .nop, [], 1⟩, ⟨1, none, .tt, .nop, [], 2⟩, ⟨1, some none, .tt, .nop, [], 2⟩, ⟨2, none, .tt, .nop,
      [], 3⟩, ⟨2, some none, .tt, .nop, [], 3⟩, ⟨3, some none, .tt, .nop, [none], 1⟩, ⟨3, none, .tt, .nop, [], 4⟩] ++
    alphaList.flatMap fun a => [⟨1, some (some a), .tt, .nop, [], 1⟩, ⟨2, some (some a), .tt, .nop, [some a], 2⟩,
       ⟨3, some (some a), .tt, .nop, [], 3⟩]
/-- `iterRevPT` has canonical endpoints (`start = 0`, `accept = 4`, both stationary). -/
theorem iterRevPT_isCanonical {α : Type} (alphaList : List α) : (iterRevPT alphaList).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [iterRevPT], fun t ht => ?_⟩
  simp only [iterRevPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht
  rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a, _, rfl | rfl | rfl⟩ <;> simp [iterRevPT]
/-- `iterRevPT` is a basic `0`-pebble transducer. -/
theorem iterRevPT_isBasic {α : Type} (alphaList : List α) : (iterRevPT alphaList).IsBasic := by
  intro t ht; simp only [iterRevPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht
  rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a, _, rfl | rfl | rfl⟩ <;> rfl
/-- `iterRevPT` is globally reversible (`IsDet ∧ IsRevDet`). -/
theorem iterRevPT_isReversible {α : Type} (alphaList : List α) : (iterRevPT alphaList).IsReversible := by
  constructor
  all_goals intro t₁ ht₁ t₂ ht₂ h hsym _
  all_goals simp only [iterRevPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht₁ ht₂
  all_goals rcases ht₁ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a₁, _, rfl | rfl | rfl⟩ <;>
    rcases ht₂ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a₂, _, rfl | rfl | rfl⟩ <;>
    (dsimp only at h hsym; first | rfl | (cases h; done) | (cases hsym; done) | (cases hsym; rfl))
/-- State space of the `k`-pebble configuration enumerator `C_k` (`Lemma 5.2`): `5 * k + 3` states
(`3` global states plus `5` loop phases per pebble level `i : Fin k`). -/
inductive ConfigsKState (k : ℕ) where
  | start | accept | emit | lvl (i : Fin k) (phase : Fin 5) deriving DecidableEq, Repr
private def configsKStateEquiv (k : ℕ) : ConfigsKState k ≃ Fin 3 ⊕ (Fin k × Fin 5) where
  toFun | .start => .inl 0 | .accept => .inl 1 | .emit => .inl 2 | .lvl i p => .inr (i, p)
  invFun | .inl 0 => .start | .inl 1 => .accept | .inl 2 => .emit | .inr (i, p) => .lvl i p
  left_inv s := (by cases s <;> rfl)
  right_inv s := by rcases s with ⟨_ | _ | _ | _, hp⟩ | ⟨i, p⟩ <;> first | rfl | omega
instance (k : ℕ) : Fintype (ConfigsKState k) := Fintype.ofEquiv (Fin 3 ⊕ (Fin k × Fin 5)) (configsKStateEquiv k).symm
/-- Exact linear state count `5 * k + 3 = O(k)` for `ConfigsKState k` (`Lemma 5.2`). -/
theorem card_configsKState (k : ℕ) : Fintype.card (ConfigsKState k) = 5 * k + 3 := by
  rw [card_congr (configsKStateEquiv k), card_sum, card_prod, card_fin, card_fin, card_fin]; omega
/-- Reversible basic `k`-pebble transducer `C_k` (`Lemma 5.2`, `k ≥ 1`, `5 * k + 3` states)
enumerating all `(n + 1)^k` pebble placements in lexicographic order as `# u` copies tagged with
each position's pebble-match bitvector `HeadVec k`. -/
def configsKPT {α : Type} (k : ℕ) (hk : 0 < k) (alphaList : List α) :
    PebTransducer (ConfigsKState k) α (Option α × HeadVec k) k where
  dir | .start | .accept | .lvl _ 0 | .lvl _ 2 => .stay | .emit | .lvl _ _ => .right; start := .start; accept := .accept
  trans := [⟨.start, none, .tt, .nop, [], .lvl ⟨0, hk⟩ 0⟩,
     ⟨.emit, none, .tt, .nop, [], .lvl ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ 2⟩] ++
    (alphaList.flatMap fun a => (allHeadVecs k).map fun b =>
      ⟨.emit, some a, headGuard b, .nop, [(some a, b)], .emit⟩) ++
    (List.finRange k).flatMap fun i =>
      [⟨.lvl i 0, none, .tt, .drop i, [], .lvl i 1⟩, ⟨.lvl i 2, none, .headEq i, .lift i, [], .lvl i 4⟩,
       ⟨.lvl i 2, none, .not (.headEq i), .nop, [], .lvl i 3⟩,
       ⟨.lvl i 4, none, .tt, .nop, [], if h : 0 < i.val then .lvl ⟨i.val - 1, by omega⟩ 2 else .accept⟩] ++
      (if h : i.val + 1 < k then [⟨.lvl i 1, none, .tt, .nop, [], .lvl ⟨i.val + 1, h⟩ 0⟩]
       else (allHeadVecs k).map fun b => ⟨.lvl i 1, none, headGuard b, .nop, [(none, b)], .emit⟩) ++
      alphaList.flatMap fun a =>
        [⟨.lvl i 1, some a, .not (.headEq i), .nop, [], .lvl i 1⟩, ⟨.lvl i 3, some a, .not (.headEq i), .nop, [], .lvl i
          3⟩, ⟨.lvl i 3, some a, .headEq i, .lift i, [], .lvl i 4⟩, ⟨.lvl i 4, some a, .tt, .drop i, [], .lvl i 1⟩]
private theorem configsKPT_mem {α : Type} {k : ℕ} {hk : 0 < k} {alphaList : List α}
    {t : PebTrans (ConfigsKState k) α (Option α × HeadVec k) k} (ht : t ∈ (configsKPT k hk alphaList).trans) :
    t = ⟨.start, none, .tt, .nop, [], .lvl ⟨0, hk⟩ 0⟩ ∨ t = ⟨.emit, none, .tt, .nop, [], .lvl ⟨k - 1, Nat.sub_lt hk
      Nat.one_pos⟩ 2⟩ ∨ (∃ a b, t = ⟨.emit, some a, headGuard b, .nop, [(some a, b)], .emit⟩) ∨ (∃ i : Fin k,
      t = ⟨.lvl i 0, none, .tt, .drop i, [], .lvl i 1⟩ ∨ t = ⟨.lvl i 2, none, .headEq i, .lift i, [], .lvl i 4⟩ ∨
      t = ⟨.lvl i 2, none, .not (.headEq i), .nop, [], .lvl i 3⟩ ∨ t = ⟨.lvl i 4, none, .tt, .nop, [],
        if h : 0 < i.val then .lvl ⟨i.val - 1, by omega⟩ 2 else .accept⟩ ∨
      (∃ h : i.val + 1 < k, t = ⟨.lvl i 1, none, .tt, .nop, [], .lvl ⟨i.val + 1, h⟩ 0⟩) ∨
      (¬(i.val + 1 < k) ∧ ∃ b, t = ⟨.lvl i 1, none, headGuard b, .nop, [(none, b)], .emit⟩) ∨
      (∃ a, t = ⟨.lvl i 1, some a, .not (.headEq i), .nop, [], .lvl i 1⟩ ∨ t = ⟨.lvl i 3, some a, .not (.headEq i),
          .nop, [], .lvl i 3⟩ ∨ t = ⟨.lvl i 3, some a, .headEq i, .lift i, [], .lvl i 4⟩ ∨
        t = ⟨.lvl i 4, some a, .tt, .drop i, [], .lvl i 1⟩)) := by
  simp only [configsKPT, mem_append, mem_cons, not_mem_nil, or_false,
    mem_flatMap, mem_map, mem_finRange, true_and] at ht
  rcases ht with ((rfl | rfl) | ⟨a, _, b, _, rfl⟩) | ⟨i, hmem⟩
  all_goals try solve | simp
  refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
  rcases hmem with ((rfl | rfl | rfl | rfl) | hbr) | ⟨a, _, rfl | rfl | rfl | rfl⟩
  all_goals try solve | simp
  split_ifs at hbr with hi
  · simp only [mem_singleton] at hbr; subst hbr; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, rfl⟩))))
  · simp only [mem_map] at hbr; rcases hbr with ⟨b, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, b, rfl⟩)))))
/-- `configsKPT` has canonical endpoints (`start` and `accept` stationary, no incoming to `start`,
no outgoing from `accept`). -/
theorem configsKPT_isCanonical {α : Type} (k : ℕ) (hk : 0 < k) (alphaList : List α) :
    (configsKPT k hk alphaList).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [configsKPT], fun t ht => ?_⟩
  rcases configsKPT_mem ht with rfl | rfl | ⟨_, _, rfl⟩ |
    ⟨i, rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩⟩
  all_goals first | (split_ifs <;> simp [configsKPT]) | simp [configsKPT]
/-- `configsKPT` is a basic `k`-pebble transducer (uses only `.tt`, `.headEq`, `.not`, and `headGuard`). -/
theorem configsKPT_isBasic {α : Type} (k : ℕ) (hk : 0 < k) (alphaList : List α) :
    (configsKPT k hk alphaList).IsBasic := by
  intro t ht
  rcases configsKPT_mem ht with rfl | rfl | ⟨_, _, rfl⟩ |
    ⟨i, rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩⟩
  all_goals first | rfl | exact headGuard_isBasic _
private theorem headGuard_unique {k : ℕ} {peb : List ℕ} {h : ℕ} {b₁ b₂ : HeadVec k}
    (h1 : (headGuard b₁).sat peb h = true) (h2 : (headGuard b₂).sat peb h = true) : b₁ = b₂ := by
  rw [sat_headGuard_iff] at h1 h2; exact h1.symm.trans h2
/-- `configsKPT` is globally reversible (`IsDet ∧ IsRevDet`) for every `k ≥ 1`. -/
theorem configsKPT_isReversible {α : Type} (k : ℕ) (hk : 0 < k) (alphaList : List α) :
    (configsKPT k hk alphaList).IsReversible := by
  constructor
  · intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
    rcases configsKPT_mem ht₁ with rfl | rfl | ⟨a₁, b₁, rfl⟩ |
        ⟨i₁, rfl | rfl | rfl | rfl | ⟨hi₁, rfl⟩ | ⟨hi₁, b₁, rfl⟩ | ⟨a₁, rfl | rfl | rfl | rfl⟩⟩ <;>
      rcases configsKPT_mem ht₂ with rfl | rfl | ⟨a₂, b₂, rfl⟩ |
        ⟨i₂, rfl | rfl | rfl | rfl | ⟨hi₂, rfl⟩ | ⟨hi₂, b₂, rfl⟩ | ⟨a₂, rfl | rfl | rfl | rfl⟩⟩ <;>
      dsimp only at hsrc hsym
    all_goals first
      | rfl | (cases hsrc; done) | (cases hsym; done)
      | (obtain ⟨rfl, _⟩ := ConfigsKState.lvl.inj hsrc
         first | rfl | (cases hsym; rfl) | omega
               | (simp only [enabledAt, and_eq_true] at he₁ he₂; rw [headGuard_unique he₁.1.2 he₂.1.2])
               | (simp only [enabledAt, sat, and_eq_true, not_eq_true'] at he₁ he₂; simp_all))
      | (cases hsym; simp only [enabledAt, and_eq_true] at he₁ he₂; rw [headGuard_unique he₁.1.2 he₂.1.2])
  · intro t₁ ht₁ t₂ ht₂ hdst hsym ⟨peb', h', hr₁, hr₂⟩
    rcases configsKPT_mem ht₁ with rfl | rfl | ⟨a₁, b₁, rfl⟩ |
        ⟨i₁, rfl | rfl | rfl | rfl | ⟨hi₁, rfl⟩ | ⟨hi₁, b₁, rfl⟩ | ⟨a₁, rfl | rfl | rfl | rfl⟩⟩ <;>
      rcases configsKPT_mem ht₂ with rfl | rfl | ⟨a₂, b₂, rfl⟩ |
        ⟨i₂, rfl | rfl | rfl | rfl | ⟨hi₂, rfl⟩ | ⟨hi₂, b₂, rfl⟩ | ⟨a₂, rfl | rfl | rfl | rfl⟩⟩ <;>
      dsimp only at hdst hsym
    all_goals try split_ifs at hdst
    all_goals first
      | rfl | (cases hdst; done) | (cases hsym; done)
      | (have hp := congrArg (fun | ConfigsKState.lvl _ p => p.val | _ => 9) hdst; dsimp only at hp; omega)
      | (have hval := congrArg (fun | ConfigsKState.lvl i _ => i.val | _ => 0) hdst; dsimp only at hval
         first | omega
               | (have hve : i₁ = i₂ := Fin.ext (by omega); subst hve
                  first | rfl | (cases hsym; rfl)
                        | (simp only [revEnabledAt, and_eq_true] at hr₁ hr₂; rw [headGuard_unique hr₁.2 hr₂.2])
                        | (simp only [revEnabledAt, PebOp.rev, enabled, PebOp.apply, sat, and_eq_true, not_eq_true',
                             decide_eq_true_eq] at hr₁ hr₂; split_ifs at hr₁ hr₂ <;> simp_all)))
      | (cases hsym; simp only [revEnabledAt, and_eq_true] at hr₁ hr₂; rw [headGuard_unique hr₁.2 hr₂.2])
/-- All-ones `k × k` boolean matrix (equality matrix when all `k` pebbles coincide). -/
def oneMat (k : ℕ) : EqMat k := fun _ _ => true
/-- Outer-product equality matrix `M_b` with `(M_b)_{i,j} = b_i ∧ b_j` (`Lemma 5.3`). -/
def matOfVec {k : ℕ} (b : HeadVec k) : EqMat k := fun i j => b i && b j
/-- Boolean disjointness test `M ∩ N = ∅` guarding reversible matrix addition (`Lemma 5.3`). -/
def matDisjoint {k : ℕ} (M N : EqMat k) : Bool :=
  (List.finRange k).all fun i => (List.finRange k).all fun j => !(M i j && N i j)
/-- Boolean subset test `N ⊆ M` guarding reversible matrix subtraction (`Lemma 5.3`). -/
def matSubset {k : ℕ} (N M : EqMat k) : Bool :=
  (List.finRange k).all fun i => (List.finRange k).all fun j => !N i j || M i j
/-- Entrywise boolean OR (`M + N`) on `EqMat k`. -/
def matOr {k : ℕ} (M N : EqMat k) : EqMat k := fun i j => M i j || N i j
/-- Entrywise boolean set difference (`M \ N`) on `EqMat k`. -/
def matDiff {k : ℕ} (M N : EqMat k) : EqMat k := fun i j => M i j && !N i j
private theorem matOr_left_inj {k : ℕ} {M₁ M₂ N : EqMat k} (hd₁ : matDisjoint M₁ N = true)
    (hd₂ : matDisjoint M₂ N = true) (heq : matOr M₁ N = matOr M₂ N) : M₁ = M₂ := by
  funext i j; simp only [matDisjoint, List.all_eq_true, mem_finRange, true_implies, not_eq_true',
    Bool.and_eq_false_iff] at hd₁ hd₂
  have h1 := hd₁ i j; have h2 := hd₂ i j; have h3 := congrFun (congrFun heq i) j
  simp only [matOr] at h3; cases hM₁ : M₁ i j <;> cases hM₂ : M₂ i j <;> cases hN : N i j <;> simp_all
private theorem matDiff_left_inj {k : ℕ} {M₁ M₂ N : EqMat k} (hs₁ : matSubset N M₁ = true)
    (hs₂ : matSubset N M₂ = true) (heq : matDiff M₁ N = matDiff M₂ N) : M₁ = M₂ := by
  funext i j; simp only [matSubset, List.all_eq_true, mem_finRange, true_implies, Bool.or_eq_true,
    not_eq_true'] at hs₁ hs₂
  have h1 := hs₁ i j; have h2 := hs₂ i j; have h3 := congrFun (congrFun heq i) j
  simp only [matDiff] at h3; cases hM₁ : M₁ i j <;> cases hM₂ : M₂ i j <;> cases hN : N i j <;> simp_all
/-- Operational modes for the equality-matrix enrichment transducer `C_k^=` (`Lemma 5.3`):
compute (`c`), scan-left (`l`), write (`w`), and undo (`u`). -/
inductive EqEnrichMode where | c | l | w | u deriving DecidableEq, Repr
/-- State space of the `0`-pebble equality-matrix enrichment transducer `C_k^=` (`Lemma 5.3`). -/
inductive EqEnrichState (k : ℕ) where | init | accept | reset | run (M : EqMat k) (mode : EqEnrichMode)
private def eqEnrichModeEquiv : EqEnrichMode ≃ Fin 4 where
  toFun | .c => 0 | .l => 1 | .w => 2 | .u => 3; invFun | 0 => .c | 1 => .l | 2 => .w | 3 => .u
  left_inv m := (by cases m <;> rfl); right_inv i := by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
instance : Fintype EqEnrichMode := Fintype.ofEquiv (Fin 4) eqEnrichModeEquiv.symm
private def eqEnrichStateEquiv (k : ℕ) : EqEnrichState k ≃ Fin 3 ⊕ (EqMat k × EqEnrichMode) where
  toFun | .init => .inl 0 | .accept => .inl 1 | .reset => .inl 2 | .run M m => .inr (M, m)
  invFun | .inl 0 => .init | .inl 1 => .accept | .inl 2 => .reset | .inr (M, m) => .run M m
  left_inv s := (by cases s <;> rfl)
  right_inv s := by rcases s with ⟨_ | _ | _ | _, hp⟩ | ⟨M, m⟩ <;> first | rfl | omega
instance (k : ℕ) : DecidableEq (EqEnrichState k) := fun s₁ s₂ =>
  decidable_of_iff (eqEnrichStateEquiv k s₁ = eqEnrichStateEquiv k s₂) (eqEnrichStateEquiv k).injective.eq_iff
instance (k : ℕ) : Fintype (EqEnrichState k) := Fintype.ofEquiv _ (eqEnrichStateEquiv k).symm
/-- Exact state count `4 * 2^(k * k) + 3` for `EqEnrichState k` (`Lemma 5.3`). -/
theorem card_eqEnrichState (k : ℕ) : Fintype.card (EqEnrichState k) = 4 * 2 ^ (k * k) + 3 := by
  rw [card_congr (eqEnrichStateEquiv k), card_sum, card_prod, card_fin, card_congr eqEnrichModeEquiv, card_fin]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, card_fin, ← Nat.pow_mul]; omega
/-- Reversible `0`-pebble transducer `C_k^=` (`Lemma 5.3`) enriching each `# u` copy produced by
`configsKPT` with its pebble-equality matrix `M : EqMat k`. Entry transitions from `init` via
`reset` handle the leading `(#, b)` marker cleanly while preserving global reversibility via
disjoint matrix addition (`matDisjoint`) and subset-guarded subtraction (`matSubset`). -/
def eqEnrichPT {α : Type} (k : ℕ) (alphaList : List α) :
    PebTransducer (EqEnrichState k) (Option α × HeadVec k) (Option α × HeadVec k × EqMat k) 0 where
  dir | .init | .accept => .stay | .reset | .run _ .c | .run _ .w => .right | .run _ .l | .run _ .u => .left
  start := .init; accept := .accept
  trans := [⟨.init, none, .tt, .nop, [], .reset⟩, ⟨.run (oneMat k) .c, none, .tt, .nop, [], .run (oneMat k) .l⟩,
     ⟨.run (oneMat k) .w, none, .tt, .nop, [], .accept⟩] ++
    ((allHeadVecs k).flatMap fun b => [⟨.run (matOfVec b) .u, some (none, b), .tt, .nop, [], .reset⟩,
       ⟨.reset, some (none, b), .tt, .nop, [], .run (matOfVec b) .c⟩] ++
      alphaList.map fun a => ⟨.reset, some (some a, b), .tt, .nop, [], .reset⟩) ++
    (allMatrices k).flatMap fun M => (allHeadVecs k).flatMap fun b =>
      [⟨.run M .c, some (none, b), .tt, .nop, [], .run M .l⟩, ⟨.run M .l, some (none, b), .tt, .nop, [(none, b, M)],
        .run M .w⟩, ⟨.run M .w, some (none, b), .tt, .nop, [], .run M .u⟩] ++
      alphaList.flatMap fun a => [⟨.run M .l, some (some a, b), .tt, .nop, [], .run M .l⟩,
         ⟨.run M .w, some (some a, b), .tt, .nop, [(some a, b, M)], .run M .w⟩] ++
        (if matDisjoint M (matOfVec b) then
          [⟨.run M .c, some (some a, b), .tt, .nop, [], .run (matOr M (matOfVec b)) .c⟩] else []) ++
        (if matSubset (matOfVec b) M then
          [⟨.run M .u, some (some a, b), .tt, .nop, [], .run (matDiff M (matOfVec b)) .u⟩] else [])
private theorem eqEnrichPT_mem {α : Type} {k : ℕ} {alphaList : List α} {t : PebTrans (EqEnrichState k) (Option α ×
    HeadVec k) (Option α × HeadVec k × EqMat k) 0} (ht : t ∈ (eqEnrichPT k alphaList).trans) : t = ⟨.init, none, .tt,
    .nop, [], .reset⟩ ∨ t = ⟨.run (oneMat k) .c, none, .tt, .nop, [], .run (oneMat k) .l⟩ ∨ t = ⟨.run (oneMat k) .w,
    none, .tt, .nop, [], .accept⟩ ∨ (∃ b, t = ⟨.run (matOfVec b) .u, some (none, b), .tt, .nop, [], .reset⟩ ∨ t =
    ⟨.reset, some (none, b), .tt, .nop, [], .run (matOfVec b) .c⟩ ∨ ∃ a, t = ⟨.reset, some (some a, b), .tt, .nop, [],
    .reset⟩) ∨ (∃ M b, t = ⟨.run M .c, some (none, b), .tt, .nop, [], .run M .l⟩ ∨ t = ⟨.run M .l, some (none, b), .tt,
    .nop, [(none, b, M)], .run M .w⟩ ∨ t = ⟨.run M .w, some (none, b), .tt, .nop, [], .run M .u⟩ ∨ ∃ a, t = ⟨.run M .l,
    some (some a, b), .tt, .nop, [], .run M .l⟩ ∨ t = ⟨.run M .w, some (some a, b), .tt, .nop, [(some a, b, M)], .run M
    .w⟩ ∨ (matDisjoint M (matOfVec b) = true ∧ t = ⟨.run M .c, some (some a, b), .tt, .nop, [], .run (matOr M (matOfVec
    b)) .c⟩) ∨ (matSubset (matOfVec b) M = true ∧ t = ⟨.run M .u, some (some a, b), .tt, .nop, [], .run (matDiff M
    (matOfVec b)) .u⟩)) := by
  simp only [eqEnrichPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap, mem_map] at ht
  rcases ht with ((rfl | rfl | rfl) | ⟨b, _, (rfl | rfl) | ⟨a, _, rfl⟩⟩) |
    ⟨M, _, b, _, (rfl | rfl | rfl) | ⟨a, _, (((rfl | rfl) | hc) | hu)⟩⟩
  all_goals try solve | simp
  · split_ifs at hc with hd <;> [(simp only [mem_singleton] at hc; subst hc; simp [hd]); cases hc]
  · split_ifs at hu with hs <;> [(simp only [mem_singleton] at hu; subst hu; simp [hs]); cases hu]
/-- `eqEnrichPT` has canonical endpoints (`init` and `accept` stationary). -/
theorem eqEnrichPT_isCanonical {α : Type} (k : ℕ) (alphaList : List α) :
    (eqEnrichPT k alphaList).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [eqEnrichPT], fun t ht => ?_⟩
  rcases eqEnrichPT_mem ht with rfl | rfl | rfl | ⟨_, rfl | rfl | ⟨_, rfl⟩⟩ |
    ⟨_, _, rfl | rfl | rfl | ⟨_, rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ <;> simp [eqEnrichPT]
/-- `eqEnrichPT` is a basic `0`-pebble transducer. -/
theorem eqEnrichPT_isBasic {α : Type} (k : ℕ) (alphaList : List α) : (eqEnrichPT k alphaList).IsBasic := by
  intro t ht; rcases eqEnrichPT_mem ht with rfl | rfl | rfl | ⟨_, rfl | rfl | ⟨_, rfl⟩⟩ |
    ⟨_, _, rfl | rfl | rfl | ⟨_, rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ <;> rfl
/-- `eqEnrichPT` is globally reversible (`IsDet ∧ IsRevDet`). -/
theorem eqEnrichPT_isReversible {α : Type} (k : ℕ) (alphaList : List α) : (eqEnrichPT k alphaList).IsReversible := by
  constructor
  · intro t₁ ht₁ t₂ ht₂ hsrc hsym _
    rcases eqEnrichPT_mem ht₁ with rfl | rfl | rfl | ⟨b₁, rfl | rfl | ⟨a₁, rfl⟩⟩ | ⟨M₁, b₁, rfl | rfl | rfl | ⟨a₁, rfl |
        rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ <;> rcases eqEnrichPT_mem ht₂ with rfl | rfl | rfl | ⟨b₂, rfl | rfl | ⟨a₂, rfl⟩⟩ |
        ⟨M₂, b₂, rfl | rfl | rfl | ⟨a₂, rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ <;> dsimp only at hsrc hsym
    all_goals first | rfl | (cases hsym; done) | (cases hsrc; done) | simp_all
  · intro t₁ ht₁ t₂ ht₂ hdst hsym _
    rcases eqEnrichPT_mem ht₁ with rfl | rfl | rfl | ⟨b₁, rfl | rfl | ⟨a₁, rfl⟩⟩ | ⟨M₁, b₁, rfl | rfl | rfl | ⟨a₁, rfl |
        rfl | ⟨hd₁, rfl⟩ | ⟨hs₁, rfl⟩⟩⟩ <;> rcases eqEnrichPT_mem ht₂ with rfl | rfl | rfl | ⟨b₂, rfl | rfl | ⟨a₂, rfl⟩⟩
        | ⟨M₂, b₂, rfl | rfl | rfl | ⟨a₂, rfl | rfl | ⟨hd₂, rfl⟩ | ⟨hs₂, rfl⟩⟩⟩ <;> dsimp only at hdst hsym
    all_goals try first | rfl | (cases hsym; done) | (cases hdst; done) | (simp_all; done)
    · obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj hsym); cases h1
      rw [matOr_left_inj hd₁ hd₂ (EqEnrichState.run.inj hdst).1]
    · obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj hsym); cases h1
      rw [matDiff_left_inj hs₁ hs₂ (EqEnrichState.run.inj hdst).1]
/-- Operational modes for the `0`-pebble simulator `T_0` (`Lemma 5.4`): active simulation (`sim`),
moving left (`ml`), and moving right (`mr`). -/
inductive SimZeroMode where | sim | ml | mr deriving DecidableEq, Repr
/-- State space of the `0`-pebble simulator `T_0` (`Lemma 5.4`, `3 * |Q| * (k + 1) + 2 = O(k |Q|)` states). -/
inductive SimZeroState (Q : Type) (k : ℕ) where
  | init | accept | node (q : Q) (i : Fin (k + 1)) (mode : SimZeroMode) deriving DecidableEq, Repr
private def simZeroModeEquiv : SimZeroMode ≃ Fin 3 where
  toFun | .sim => 0 | .ml => 1 | .mr => 2; invFun | 0 => .sim | 1 => .ml | 2 => .mr; left_inv m := by cases m <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
instance : Fintype SimZeroMode := Fintype.ofEquiv (Fin 3) simZeroModeEquiv.symm
private def simZeroStateEquiv (Q : Type) (k : ℕ) : SimZeroState Q k ≃ Fin 2 ⊕ (Q × Fin (k + 1) × SimZeroMode) where
  toFun | .init => .inl 0 | .accept => .inl 1 | .node q i m => .inr (q, i, m)
  invFun | .inl 0 => .init | .inl 1 => .accept | .inr (q, i, m) => .node q i m; left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨_ | _ | _, hp⟩ | ⟨q, i, m⟩ <;> first | rfl | omega
instance (Q : Type) [Fintype Q] (k : ℕ) : Fintype (SimZeroState Q k) := Fintype.ofEquiv _ (simZeroStateEquiv Q k).symm
/-- Exact linear-in-`k` state count `3 * |Q| * (k + 1) + 2 = O(k * |Q|)` for `SimZeroState Q k` (`Lemma 5.4`). -/
theorem card_simZeroState (Q : Type) [Fintype Q] (k : ℕ) :
    Fintype.card (SimZeroState Q k) = 3 * Fintype.card Q * (k + 1) + 2 := by
  rw [card_congr (simZeroStateEquiv Q k), card_sum, card_prod, card_prod, card_fin, card_fin,
    card_congr simZeroModeEquiv, card_fin]; simp [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]
/-- All-ones `k`-bit head-match vector `1^k`. -/
def allOnesVec (k : ℕ) : HeadVec k := fun _ => true
/-- Predicate `b^{+i}` asserting that all inactive pebbles `j ≥ i` sit at the current head. -/
def allTailOnes {k : ℕ} (i : ℕ) (b : HeadVec k) : Bool := (List.finRange k).all fun j => decide (j.val < i) || b j
/-- Restricts an equality matrix `M` to the first `i` active pebbles (`r, c < i`). -/
def truncMat {k : ℕ} (i : ℕ) (M : EqMat k) : EqMat k := fun r c => decide (r.val < i ∧ c.val < i) && M r c
/-- Restricts a head-match vector `b` to the first `i` active pebbles (`r < i`). -/
def truncVec {k : ℕ} (i : ℕ) (b : HeadVec k) : HeadVec k := fun r => decide (r.val < i) && b r
private def simZeroNextIdx {k : ℕ} (i : Fin (k + 1)) : PebOp k → Option (Fin (k + 1))
  | .nop => some i | .drop ℓ => if h : ℓ.val = i.val then some ⟨i.val + 1, by omega⟩ else none
  | .lift ℓ => if h : ℓ.val + 1 = i.val then some ⟨i.val - 1, by omega⟩ else none
/-- `0`-pebble transducer `T_0` (`Lemma 5.4`) simulating a `k`-pebble transducer `T` on the
equality-enriched configuration stream `C_k^=(u)`. Includes both corrected transition rules:
`lift` decrements stack height `i -> i - 1` (and `drop` increments `i -> i + 1`), and the final
acceptance transition fires from `(T.accept, 0, .ml)` on `$` rather than from `T.start`. -/
def simZeroPT {Q α Γ : Type} {k : ℕ} (qList : List Q) (alphaList : List α) (T : PebTransducer Q α Γ k) :
    PebTransducer (SimZeroState Q k) (Option α × HeadVec k × EqMat k) Γ 0 where
  dir | .init | .accept | .node _ _ .sim => .stay | .node _ _ .ml => .left | .node _ _ .mr => .right
  start := .init; accept := .accept; trans :=
    let i0 : Fin (k + 1) := ⟨0, zero_lt_succ k⟩; let syms : List (Option α) := none :: alphaList.map some
    [⟨.init, none, .tt, .nop, [], .node T.start i0 .mr⟩, ⟨.node T.start i0 .mr, some (none, allOnesVec k, oneMat k),
      .tt, .nop, [], .node T.start i0 .sim⟩, ⟨.node T.accept i0 .sim, some (none, allOnesVec k, oneMat k), .tt, .nop,
      [], .node T.accept i0 .ml⟩, ⟨.node T.accept i0 .ml, none, .tt, .nop, [], .accept⟩] ++
    (T.trans.flatMap fun t => (List.finRange (k + 1)).flatMap fun i => match simZeroNextIdx i t.op with
      | none => []
      | some i' =>
          let m : SimZeroMode :=
            match T.dir t.dst with | .stay => .sim | .left => if t.sym.isNone then .mr else .ml | .right => .mr
          (allHeadVecs k).flatMap fun b => if allTailOnes i.val b && (match t.op with | .lift ℓ => b ℓ | _ => true) then
              (allMatrices k).filterMap fun M => if basicConsistentb (truncMat i.val M) (truncVec i.val b) &&
                    evalMatTest (truncMat i.val M) (truncVec i.val b) t.test &&
                    opConsistent t.op (truncMat i.val M) (truncVec i.val b) then
                  some ⟨.node t.src i .sim, some (t.sym, b, M), .tt, .nop, t.out, .node t.dst i' m⟩ else none
            else []) ++
    (qList.flatMap fun q => (List.finRange (k + 1)).flatMap fun i => match T.dir q with
      | .stay => []
      | .left => [⟨.node q i .mr, none, .tt, .nop, [], .node q i .ml⟩] ++
          (allHeadVecs k).flatMap fun b => (allMatrices k).flatMap fun M => (syms.map fun σ =>
              ⟨.node q i .ml, some (σ, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .sim else .ml)⟩) ++
            [⟨.node q i .mr, some (none, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .ml else .mr)⟩] ++
            (alphaList.map fun a => ⟨.node q i .mr, some (some a, b, M), .tt, .nop, [], .node q i .mr⟩)
      | .right => [⟨.node q i .mr, none, .tt, .nop, [], .node q i .ml⟩] ++
          (allHeadVecs k).flatMap fun b => (allMatrices k).flatMap fun M =>
            [⟨.node q i .mr, some (none, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .ml else .mr)⟩,
             ⟨.node q i .ml, some (none, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .sim else .ml)⟩]
              ++ (alphaList.flatMap fun a => [⟨.node q i .mr, some (some a, b, M), .tt, .nop, [],
                  .node q i (if allTailOnes i.val b then .sim else .mr)⟩,
                ⟨.node q i .ml, some (some a, b, M), .tt, .nop, [], .node q i .ml⟩]))
private theorem simZeroPT_mem_cases {Q α Γ : Type} {k : ℕ} {qList : List Q} {alphaList : List α} {T : PebTransducer Q α
    Γ k} {t : PebTrans (SimZeroState Q k) (Option α × HeadVec k × EqMat k) Γ 0} (ht : t ∈ (simZeroPT qList alphaList
    T).trans) :
    let i0 : Fin (k + 1) := ⟨0, zero_lt_succ k⟩
    t = ⟨.init, none, .tt, .nop, [], .node T.start i0 .mr⟩ ∨ t
    = ⟨.node T.start i0 .mr, some (none, allOnesVec k, oneMat k), .tt, .nop, [], .node T.start i0 .sim⟩ ∨ t = ⟨.node
    T.accept i0 .sim, some (none, allOnesVec k, oneMat k), .tt, .nop, [], .node T.accept i0 .ml⟩ ∨ t = ⟨.node T.accept
    i0 .ml, none, .tt, .nop, [], .accept⟩ ∨ (∃ t₀ ∈ T.trans, ∃ (i i' : Fin (k + 1)) (b : HeadVec k) (M : EqMat k),
    basicConsistentb (truncMat i.val M) (truncVec i.val b) = true ∧ evalMatTest (truncMat i.val M) (truncVec i.val b)
    t₀.test = true ∧ opConsistent t₀.op (truncMat i.val M) (truncVec i.val b) = true ∧ simZeroNextIdx i t₀.op = some i'
    ∧ t = ⟨.node t₀.src i .sim, some (t₀.sym, b, M), .tt, .nop, t₀.out, .node t₀.dst i'
          (match T.dir t₀.dst with | .stay => .sim | .left => if t₀.sym.isNone then .mr else .ml | .right => .mr)⟩) ∨
    (∃ (q : Q) (i : Fin (k + 1)), T.dir q = .left ∧ (t = ⟨.node q i .mr, none, .tt, .nop, [], .node q i .ml⟩ ∨ ∃ b M, (∃
      σ, t = ⟨.node q i .ml, some (σ, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .sim else .ml)⟩) ∨ t
      = ⟨.node q i .mr, some (none, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .ml else .mr)⟩ ∨ ∃ a, t
      = ⟨.node q i .mr, some (some a, b, M), .tt, .nop, [], .node q i .mr⟩)) ∨
    (∃ (q : Q) (i : Fin (k + 1)), T.dir q = .right ∧ (t = ⟨.node q i .mr, none, .tt, .nop, [], .node q i .ml⟩ ∨
       ∃ b M, t = ⟨.node q i .mr, some (none, b, M), .tt, .nop, [],
           .node q i (if allTailOnes i.val b then .ml else .mr)⟩ ∨
         t = ⟨.node q i .ml, some (none, b, M), .tt, .nop, [], .node q i (if allTailOnes i.val b then .sim else .ml)⟩ ∨
         ∃ a, t = ⟨.node q i .mr, some (some a, b, M), .tt, .nop, [],
             .node q i (if allTailOnes i.val b then .sim else .mr)⟩ ∨
           t = ⟨.node q i .ml, some (some a, b, M), .tt, .nop, [], .node q i .ml⟩)) := by
  simp only [simZeroPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at ht
  rcases ht with ((rfl | rfl | rfl | rfl) | ⟨t₀, ht₀, i, _, htr⟩) | ⟨q, _, i, _, hmv⟩
  all_goals try solve | simp
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    cases hn : simZeroNextIdx i t₀.op with
    | none => simp [hn] at htr
    | some i' =>
        simp only [hn, mem_flatMap] at htr; rcases htr with ⟨b, _, hb⟩
        by_cases hbb : (allTailOnes i.val b && (match t₀.op with | .lift ℓ => b ℓ | _ => true)) = true
        · simp only [hbb, ↓reduceIte, mem_filterMap] at hb; rcases hb with ⟨M, _, hM⟩
          by_cases hg : (basicConsistentb (truncMat i.val M) (truncVec i.val b) && evalMatTest (truncMat i.val M)
            (truncVec i.val b) t₀.test && opConsistent t₀.op (truncMat i.val M) (truncVec i.val b)) = true
          · simp only [hg, ↓reduceIte, Option.some.injEq] at hM; simp only [and_eq_true] at hg
            exact ⟨t₀, ht₀, i, i', b, M, hg.1.1, hg.1.2, hg.2, hn, hM.symm⟩
          · simp [hg] at hM
        · simp [hbb] at hb
  · cases hdq : T.dir q with
    | stay => simp only [hdq] at hmv; cases hmv
    | left =>
        simp only [hdq, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap, mem_map] at hmv
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, i, hdq, ?_⟩)))))
        rcases hmv with rfl | ⟨b, _, M, _, ((⟨σ, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩)⟩ <;> simp
    | right =>
        simp only [hdq, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at hmv
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, i, hdq, ?_⟩)))))
        rcases hmv with rfl | ⟨b, _, M, _, ((rfl | rfl) | ⟨a, _, rfl | rfl⟩)⟩ <;> simp
/-- `simZeroPT` preserves canonical endpoints (`init` and `accept` stationary). -/
theorem simZeroPT_isCanonical {Q α Γ : Type} {k : ℕ} (qList : List Q) (alphaList : List α)
    {T : PebTransducer Q α Γ k} : (simZeroPT qList alphaList T).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [simZeroPT], fun t ht => ?_⟩
  rcases simZeroPT_mem_cases ht with rfl | rfl | rfl | rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl | ⟨_, _, ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩⟩⟩ |
    ⟨_, _, _, rfl | ⟨_, _, rfl | rfl | ⟨_, rfl | rfl⟩⟩⟩ <;> simp [simZeroPT]
/-- `simZeroPT` is a basic `0`-pebble transducer. -/
theorem simZeroPT_isBasic {Q α Γ : Type} {k : ℕ} (qList : List Q) (alphaList : List α)
    {T : PebTransducer Q α Γ k} : (simZeroPT qList alphaList T).IsBasic := by
  intro t ht; rcases simZeroPT_mem_cases ht with rfl | rfl | rfl | rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl | ⟨_, _, ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩⟩⟩ | ⟨_, _, _, rfl | ⟨_, _, rfl | rfl | ⟨_, rfl | rfl⟩⟩⟩ <;> rfl
/-- `simZeroPT` preserves determinism (`T.IsDet → (simZeroPT qList alphaList T).IsDet`). -/
theorem simZeroPT_isDet {Q α Γ : Type} {k : ℕ} (qList : List Q) (alphaList : List α) {T : PebTransducer Q α Γ k} (hCan :
    T.IsCanonicalEndpoints) (hDet : T.IsDet) : (simZeroPT qList alphaList T).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym _
  rcases simZeroPT_mem_cases ht₁ with rfl | rfl | rfl | rfl | ⟨t₁₀, ht₁₀, i₁, i₁', b₁, M₁, hbc₁, hev₁, hop₁, hi₁, rfl⟩ |
      ⟨q₁, i₁, hd₁, rfl | ⟨b₁, M₁, ⟨σ₁, rfl⟩ | rfl | ⟨a₁, rfl⟩⟩⟩ | ⟨q₁, i₁, hd₁, rfl | ⟨b₁, M₁, rfl | rfl |
      ⟨a₁, rfl | rfl⟩⟩⟩ <;> rcases simZeroPT_mem_cases ht₂ with rfl | rfl | rfl | rfl | ⟨t₂₀, ht₂₀, i₂, i₂', b₂, M₂,
      hbc₂, hev₂, hop₂, hi₂, rfl⟩ | ⟨q₂, i₂, hd₂, rfl | ⟨b₂, M₂, ⟨σ₂, rfl⟩ | rfl | ⟨a₂, rfl⟩⟩⟩ |
      ⟨q₂, i₂, hd₂, rfl | ⟨b₂, M₂, rfl | rfl | ⟨a₂, rfl | rfl⟩⟩⟩ <;> dsimp only at hsrc hsym
  all_goals try first
    | rfl | (cases hsym; done) | (cases hsrc; done) | (simp_all; done)
    | (obtain ⟨rfl, _⟩ := SimZeroState.node.inj hsrc; rw [hCan.1] at hd₁; cases hd₁)
    | (obtain ⟨rfl, _⟩ := SimZeroState.node.inj hsrc; rw [hCan.1] at hd₂; cases hd₂)
  · obtain ⟨hs, _⟩ := SimZeroState.node.inj hsrc; exact ((hCan.2.2.2 t₂₀ ht₂₀).2 hs.symm).elim
  · obtain ⟨hs, _⟩ := SimZeroState.node.inj hsrc; exact ((hCan.2.2.2 t₁₀ ht₁₀).2 hs).elim
  · obtain ⟨hs, rfl, _⟩ := SimZeroState.node.inj hsrc
    rcases (show t₁₀.sym = t₂₀.sym ∧ b₁ = b₂ ∧ M₁ = M₂ by simpa using hsym) with ⟨hsy, rfl, rfl⟩
    have hcw := cfgWitness_of_basicConsistent ((basicConsistentb_eq_true_iff _ _).mp hbc₁)
    set peb := (cfgWitness (truncMat i₁.val M₁) (truncVec i₁.val b₁)).1
    set h := (cfgWitness (truncMat i₁.val M₁) (truncVec i₁.val b₁)).2
    have hmk : ∀ t₀ : PebTrans Q α Γ k, evalMatTest (truncMat i₁.val M₁) (truncVec i₁.val b₁) t₀.test = true →
        opConsistent t₀.op (truncMat i₁.val M₁) (truncVec i₁.val b₁) = true →
        enabledAt peb h t₀ = true := fun t₀ hev hop => by
      simp only [enabledAt, and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hcw.1, by rw [← evalMatTest_phi h, hcw.2.1, hcw.2.2]; exact hev⟩,
        by rw [← opConsistent_phi hcw.1 h, hcw.2.1, hcw.2.2]; exact hop⟩
    have hteq : t₁₀ = t₂₀ := hDet t₁₀ ht₁₀ t₂₀ ht₂₀ hs hsy ⟨peb, h, hmk t₁₀ hev₁ hop₁, hmk t₂₀ hev₂ hop₂⟩; subst hteq
    obtain rfl := Option.some.inj (hi₁.symm.trans hi₂); rfl
end Sec2

/-! ## Section 3: Reachable-Configuration `lift-b` Negative Control (`Theorem 4.6`) -/
section Sec3
/-- Minimal deterministic `1`-pebble transducer illustrating the `Theorem 4.6` `lift-b` state
collapse when the stack-height guard `|peb| = y_k` is omitted from the `liftWait` sweep loop:
both `t_lift` (lifting pebble `0` from height `1` to `0`) and `t_loop` (sweeping with `¬headEq 0`
without an exact-length guard) enter state `2` on `some false`. -/
def unrepairedLiftBPT : PebTransducer (Fin 4) Bool Unit 1 where
  dir | 0 => .stay | 1 => .right | 2 => .right | 3 => .stay; start := 0; accept := 3
  trans := [⟨0, none, .tt, .nop, [], 1⟩, ⟨1, some false, .tt, .drop 0, [], 2⟩, ⟨2, none, .tt, .nop, [], 2⟩,
    ⟨2, some false, .not (.headEq 0), .nop, [], 2⟩, ⟨2, some false, .headEq 0, .lift 0, [], 2⟩]
/-- `unrepairedLiftBPT` has canonical endpoints (`start = 0`, `accept = 3`). -/
theorem unrepairedLiftBPT_isCanonical : unrepairedLiftBPT.IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by decide, fun t ht => ?_⟩; simp only [unrepairedLiftBPT, mem_cons, not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
/-- `unrepairedLiftBPT` is forward-deterministic (`IsDet`). -/
theorem unrepairedLiftBPT_isDet : unrepairedLiftBPT.IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  simp only [unrepairedLiftBPT, mem_cons, not_mem_nil, or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at hsrc hsym
     first | rfl | (cases hsrc; done) | (cases hsym; done)
           | (simp only [enabledAt, sat, and_eq_true, not_eq_true'] at he₁ he₂; simp_all))
/-- Reachable-configuration failure of reverse-determinism for `unrepairedLiftBPT`: on input
`u = [false, false]`, two distinct reachable configurations `c₁ = ⟨2, [1], 1⟩` and
`c₂ = ⟨2, [], 1⟩` step via distinct transitions `t_lift ≠ t_loop` to the exact same reachable
configuration `c_tgt = ⟨2, [], 2⟩`, refuting `IsRevDet` (in contrast to `compGenPT_isRevDet`,
which preserves `(q, q', d, rem)` and `exactStackLenTest`). -/
theorem unrepairedLiftBPT_reachable_not_isRevDet :
    let u : List Bool := [false, false]; let cTgt : PebTransducer.Cfg (Fin 4) 1 u.length := ⟨2, [], ⟨2, by decide⟩⟩
    let cLift : PebTransducer.Cfg (Fin 4) 1 u.length := ⟨2, [⟨1, by decide⟩], ⟨1, by decide⟩⟩
    let cLoop : PebTransducer.Cfg (Fin 4) 1 u.length := ⟨2, [], ⟨1, by decide⟩⟩
    let tLift : PebTrans (Fin 4) Bool Unit 1 := ⟨2, some false, .headEq 0, .lift 0, [], 2⟩
    let tLoop : PebTrans (Fin 4) Bool Unit 1 := ⟨2, some false, .not (.headEq 0), .nop, [], 2⟩
    unrepairedLiftBPT.Run u (unrepairedLiftBPT.initCfg u) cLift [] ∧
    unrepairedLiftBPT.Run u (unrepairedLiftBPT.initCfg u) cLoop [] ∧
    unrepairedLiftBPT.Step u cLift tLift cTgt ∧ unrepairedLiftBPT.Step u cLoop tLoop cTgt ∧
    tLift ≠ tLoop ∧ ¬ unrepairedLiftBPT.IsRevDet := by
  intro u cTgt cLift cLoop tLift tLoop
  have hs0 : unrepairedLiftBPT.Step u (unrepairedLiftBPT.initCfg u) ⟨0, none, .tt, .nop, [], 1⟩
      ⟨1, [], ⟨1, by decide⟩⟩ := ⟨by simp [unrepairedLiftBPT], rfl, rfl, by decide, rfl⟩
  have hs1 : unrepairedLiftBPT.Step u ⟨1, [], ⟨1, by decide⟩⟩ ⟨1, some false, .tt, .drop 0, [], 2⟩
      ⟨2, [⟨1, by decide⟩], ⟨2, by decide⟩⟩ := ⟨by simp [unrepairedLiftBPT], rfl, rfl, by decide, rfl⟩
  have hs2 : unrepairedLiftBPT.Step u ⟨2, [⟨1, by decide⟩], ⟨2, by decide⟩⟩ tLoop
      ⟨2, [⟨1, by decide⟩], ⟨0, by decide⟩⟩ := ⟨by simp [unrepairedLiftBPT, tLoop], rfl, rfl, by decide, rfl⟩
  have hs3 : unrepairedLiftBPT.Step u ⟨2, [⟨1, by decide⟩], ⟨0, by decide⟩⟩ ⟨2, none, .tt, .nop, [], 2⟩ cLift :=
    ⟨by simp [unrepairedLiftBPT], rfl, rfl, by decide, rfl⟩
  have hsLift : unrepairedLiftBPT.Step u cLift tLift cTgt :=
    ⟨by simp [unrepairedLiftBPT, tLift], rfl, rfl, by decide, rfl⟩
  have hrLift := PebTransducer.Run.step hs0 (.step hs1 (.step hs2 (.single hs3)))
  refine ⟨hrLift, hrLift.append (.step hsLift (.step (t := tLoop) (c₂ := ⟨2, [], ⟨0, by decide⟩⟩)
      ⟨by simp [unrepairedLiftBPT, tLoop], rfl, rfl, by decide, rfl⟩
      (.single (t := ⟨2, none, .tt, .nop, [], 2⟩) ⟨by simp [unrepairedLiftBPT], rfl, rfl, by decide, rfl⟩))),
    hsLift, ⟨by simp [unrepairedLiftBPT, tLoop], rfl, rfl, by decide, rfl⟩, by decide, fun hRev => ?_⟩
  have heq := hRev tLift (by simp [unrepairedLiftBPT, tLift]) tLoop (by simp [unrepairedLiftBPT, tLoop]) rfl rfl
    ⟨[], 1, by decide, by decide⟩; dsimp [tLift, tLoop] at heq; cases heq
end Sec3

/-! ## Section 4: Bridges from `GI09PebbleTwoWayCore` (`Classical2FA` and `Pebble2FA`) -/
section Sec4
open PNP.GI09PebbleTwoWayCore
/-- State space for embedding a `Classical2FA` into a `0`-pebble transducer: tracks `atRight` at
circular index `0` to distinguish `⊢` (`false`) from `⊣` (`true`), plus move and sweep states. -/
inductive Classical2ZeroState (Q : Type) where
  | init | accept | act (q : Q) (atRight : Bool) | mvR (q : Q) | mvL (q : Q) | sweep deriving DecidableEq, Repr
private def c2zDecodeHead {n : ℕ} (h : Fin (n + 1)) (atRight : Bool) : Fin (n + 2) :=
  if h.val = 0 ∧ atRight then ⟨n + 1, by omega⟩ else ⟨h.val, by omega⟩
private def c2zEncodeHead {n : ℕ} (h : Fin (n + 2)) : Fin (n + 1) × Bool :=
  if hle : h.val ≤ n then (⟨h.val, by omega⟩, false) else (⟨0, zero_lt_succ n⟩, true)
private def c2zTapeSym {α : Type} (ar : Bool) : Option α → PNP.RS59FiniteAutomataCore.TapeSym α
  | none => if ar then .rightEnd else .leftEnd | some a => .sym a
private def c2zDst {Q : Type} (ar : Bool) (q' : Q) : MoveDir → Classical2ZeroState Q
  | .stay => .act q' ar | .right => .mvR q' | .left => .mvL q'
private theorem c2zDecode_encode {n : ℕ} (h : Fin (n + 2)) :
    c2zDecodeHead (c2zEncodeHead h).1 (c2zEncodeHead h).2 = h := by
  unfold c2zEncodeHead c2zDecodeHead; split_ifs with h1 h2
  · cases h2.2
  · rfl
  · exact Fin.ext (by dsimp only; have := h.isLt; omega)
  · simp_all
private theorem c2zEncode_decode {n : ℕ} (h : Fin (n + 1)) (ar : Bool) (har : ar = true → h.val = 0) :
    c2zEncodeHead (c2zDecodeHead h ar) = (h, ar) := by
  have hle : h.val ≤ n := by omega
  cases ar with
  | false => simp [c2zDecodeHead, c2zEncodeHead, hle]
  | true =>
      have h0 := har rfl
      simp only [c2zDecodeHead, c2zEncodeHead, h0, and_self, ↓reduceIte, show ¬(n + 1 ≤ n) by omega, ↓reduceDIte]
      exact Prod.ext (Fin.ext h0.symm) rfl
private theorem c2zEncodeHead_snd_true {n : ℕ} (h : Fin (n + 2)) {hc : Fin (n + 1)} {ar : Bool}
    (he : c2zEncodeHead h = (hc, ar)) (htr : ar = true) : hc.val = 0 := by
  subst htr; unfold c2zEncodeHead at he; split_ifs at he <;> simp_all
private theorem readCirc_of_ne_zero {α : Type} (w : List α) (h : Fin (w.length + 1)) (h0 : h.val ≠ 0) :
    readCirc w h = some (w[h.val - 1]'(by omega)) := by
  rcases h with ⟨hv, hlt⟩; cases hv with | zero => exact (h0 rfl).elim | succ k => simp [readCirc, circTape]
private theorem readCirc_some_ne_zero {α : Type} {w : List α} {h : Fin (w.length + 1)} {a : α}
    (hs : readCirc w h = some a) : h.val ≠ 0 := fun hz => by rw [(readCirc_eq_none_iff w h).mpr hz] at hs; cases hs
private theorem ar_false_of_some {α : Type} {ar : Bool} {s : Option α} {a : α} (har : ar = true → s = none)
    (hs : s = some a) : ar = false := by cases ar with | false => rfl | true => rw [har rfl] at hs; cases hs
private theorem mem_syms {α : Type} {alphaList : List α} (hA : ∀ a : α, a ∈ alphaList) (s : Option α) :
    s ∈ none :: alphaList.map some := by cases s <;> simp [hA]
private theorem mem_po (po : Option Bool) : po ∈ ([some false, some true, none] : List (Option Bool)) := by
  cases po with | none => simp | some b => cases b <;> simp
private theorem c2z_isNone_eq {α : Type} (w : List α) (h : Fin (w.length + 1)) :
    (readCirc w h).isNone = decide (h.val = 0) := by
  cases hs : readCirc w h with
  | none => simp [(readCirc_eq_none_iff w h).mp hs] | some _ => simp [readCirc_some_ne_zero hs]
private theorem c2zTapeSym_readCirc {α : Type} (w : List α) (h : Fin (w.length + 1)) (ar : Bool)
    (har : ar = true → readCirc w h = none) : c2zTapeSym ar (readCirc w h) = tapeSymAt w (c2zDecodeHead h ar) := by
  cases hs : readCirc w h with
  | none => have h0 := (readCirc_eq_none_iff w h).mp hs; cases ar <;> simp [c2zTapeSym, c2zDecodeHead, h0, tapeSymAt]
  | some a =>
      have hrf := ar_false_of_some har hs; subst hrf; have h0 := readCirc_some_ne_zero hs
      have hget := Option.some.inj ((readCirc_of_ne_zero w h h0).symm.trans hs)
      simp [c2zTapeSym, c2zDecodeHead, h0, tapeSymAt, show h.val ≤ w.length by omega, hget]
private theorem c2z_step_right {n : ℕ} (h : Fin (n + 1)) : applyMove (c2zDecodeHead h false) .right =
    some (c2zDecodeHead (moveHead .right h) (decide ((moveHead .right h).val = 0))) := by
  have hlt := h.isLt; unfold c2zDecodeHead applyMove moveHead; by_cases h1 : h.val + 1 < n + 1
  · simp [h1, show h.val + 1 < n + 2 by omega]
  · simp [show h.val + 1 = n + 1 by omega]
private theorem c2z_step_left {n : ℕ} (h : Fin (n + 1)) (ar : Bool) (har : ar = true → h.val = 0) (hne : h.val = 0 → ar
    = true) : applyMove (c2zDecodeHead h ar) .left = some (c2zDecodeHead (moveHead .left h) false) := by
  have hlt := h.isLt; unfold c2zDecodeHead applyMove moveHead
  cases ar with | true => simp [har rfl] | false => simp [show h.val ≠ 0 from fun hz => by cases hne hz]
private theorem circRightRun {Q α Γ : Type} {k : ℕ} (P : PebTransducer Q α Γ k) (w : List α) (st : Q) (peb : List (Fin
    (w.length + 1))) (target : Fin (w.length + 1)) (hstep : ∀ h : Fin (w.length + 1), h ≠ target → ∃ t, t.out = [] ∧
    P.Step w ⟨st, peb, h⟩ t ⟨st, peb, moveHead .right h⟩) : ∀ h : Fin (w.length + 1), P.Run w ⟨st, peb, h⟩ ⟨st, peb,
    target⟩ [] := by
  let dist (h : Fin (w.length + 1)) : ℕ :=
    if h.val ≤ target.val then target.val - h.val else w.length + 1 - h.val + target.val
  have hgo : ∀ rem h, dist h = rem → P.Run w ⟨st, peb, h⟩ ⟨st, peb, target⟩ [] := by
    intro rem; induction rem with
    | zero =>
        intro h hr; obtain rfl : h = target := Fin.ext (by dsimp [dist] at hr; have := h.isLt; split_ifs at hr <;>
          omega)
        exact .nil _
    | succ rem ih =>
        intro h hr; have hne : h ≠ target := fun e => by subst e; simp [dist] at hr
        obtain ⟨t, hout, hst⟩ := hstep h hne
        simpa [hout] using PebTransducer.Run.step hst (ih (moveHead .right h) (by
          have hmv : (moveHead .right h).val = if h.val + 1 < w.length + 1 then h.val + 1 else 0 := by
            unfold moveHead; split_ifs <;> rfl
          dsimp only [dist] at hr ⊢; rw [hmv]; have := h.isLt; have := target.isLt
          have : h.val ≠ target.val := fun e => hne (Fin.ext e); split_ifs at hr ⊢ <;> omega))
  exact fun h => hgo _ h rfl
/-- Embeds a `GI09PebbleTwoWayCore.Classical2FA` into a canonical basic `0`-pebble transducer
preserving determinism and exact language acceptance (`(w, v) ∈ rel ↔ A.Accepts w ∧ v = []`). -/
def classical2FAToZeroPT {Q α : Type} (qList : List Q) (alphaList : List α) (A : Classical2FA Q α) :
    PebTransducer (Classical2ZeroState Q) α Unit 0 where
  dir | .init | .accept | .act _ _ => .stay | .mvR _ | .sweep => .right | .mvL _ => .left
  start := .init; accept := .accept; trans :=
    let syms : List (Option α) := none :: alphaList.map some; [⟨.init, none, .tt, .nop, [], .act A.start false⟩] ++
    (syms.map fun sym => ⟨.sweep, sym, .tt, .nop, [], if sym.isNone then .accept else .sweep⟩) ++ qList.flatMap fun q =>
      (syms.flatMap fun sym =>
        [⟨.mvR q, sym, .tt, .nop, [], .act q sym.isNone⟩, ⟨.mvL q, sym, .tt, .nop, [], .act q false⟩]) ++
      ([false, true].flatMap fun ar => syms.flatMap fun sym => if ar && sym.isSome then []
        else if A.accept q then [⟨.act q ar, sym, .tt, .nop, [], if sym.isNone then .accept else .sweep⟩]
        else qList.flatMap fun q' => [MoveDir.stay, .right, .left].flatMap fun d =>
          if A.delta q (c2zTapeSym ar sym) q' d then [⟨.act q ar, sym, .tt, .nop, [], c2zDst ar q' d⟩] else [])
private theorem classical2FAToZeroPT_mem {Q α : Type} {qList : List Q} {alphaList : List α} {A : Classical2FA Q α} {t :
    PebTrans (Classical2ZeroState Q) α Unit 0} (ht : t ∈ (classical2FAToZeroPT qList alphaList A).trans) : t = ⟨.init,
    none, .tt, .nop, [], .act A.start false⟩ ∨ (∃ sym, t = ⟨.sweep, sym, .tt, .nop, [], if sym.isNone then .accept else
    .sweep⟩) ∨ (∃ q sym, t = ⟨.mvR q, sym, .tt, .nop, [], .act q sym.isNone⟩ ∨ t = ⟨.mvL q, sym, .tt, .nop, [], .act q
    false⟩) ∨ (∃ q ar sym, A.accept q = true ∧ (ar = true → sym = none) ∧ t = ⟨.act q ar, sym, .tt, .nop, [], if
    sym.isNone then .accept else .sweep⟩) ∨ (∃ q ar sym q' d, A.accept q = false ∧ (ar = true → sym = none) ∧ A.delta q
    (c2zTapeSym ar sym) q' d = true ∧ t = ⟨.act q ar, sym, .tt, .nop, [], c2zDst ar q' d⟩) := by
  simp only [classical2FAToZeroPT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap, mem_map] at ht
  rcases ht with (rfl | ⟨sym, _, rfl⟩) | ⟨q, _, ⟨sym, _, rfl | rfl⟩ | ⟨ar, _, sym, _, h⟩⟩
  all_goals try solve | simp
  by_cases hbad : ar && sym.isSome
  · simp [hbad] at h
  · have har : ar = true → sym = none := fun ha => by cases sym with | none => rfl | some _ => simp [ha] at hbad
    simp only [hbad, false_eq_true, ↓reduceIte] at h
    cases hacc : A.accept q <;> simp only [hacc, false_eq_true, ↓reduceIte] at h
    · simp only [mem_flatMap] at h; rcases h with ⟨q', _, d, _, hd⟩; split_ifs at hd with hdel <;> simp at hd; subst hd
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, ar, sym, q', d, hacc, har, hdel, rfl⟩)))
    · simp only [mem_cons, not_mem_nil, or_false] at h; subst h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, ar, sym, hacc, har, rfl⟩)))
/-- `classical2FAToZeroPT` has canonical endpoints (`init` and `accept` stationary). -/
theorem classical2FAToZeroPT_isCanonical {Q α : Type} (qList : List Q) (alphaList : List α) (A : Classical2FA Q α) :
    (classical2FAToZeroPT qList alphaList A).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [classical2FAToZeroPT], fun t ht => ?_⟩
  rcases classical2FAToZeroPT_mem ht with rfl | ⟨sym, rfl⟩ | ⟨_, _, rfl | rfl⟩ |
    ⟨_, _, sym, _, _, rfl⟩ | ⟨_, _, _, _, d, _, _, _, rfl⟩
  all_goals first | (cases sym <;> simp [classical2FAToZeroPT]) |
    (cases d <;> simp [classical2FAToZeroPT, c2zDst]) | simp [classical2FAToZeroPT]
/-- `classical2FAToZeroPT` is a basic `0`-pebble transducer. -/
theorem classical2FAToZeroPT_isBasic {Q α : Type} (qList : List Q) (alphaList : List α) (A : Classical2FA Q α) :
    (classical2FAToZeroPT qList alphaList A).IsBasic := by
  intro t ht
  rcases classical2FAToZeroPT_mem ht with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rfl
/-- `classical2FAToZeroPT` preserves determinism (`A.IsDet → (classical2FAToZeroPT ... A).IsDet`). -/
theorem classical2FAToZeroPT_isDet {Q α : Type} (qList : List Q) (alphaList : List α) {A : Classical2FA Q α}
    (hDet : A.IsDet) : (classical2FAToZeroPT qList alphaList A).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym _
  rcases classical2FAToZeroPT_mem ht₁ with rfl | ⟨s₁, rfl⟩ | ⟨q₁, s₁, rfl | rfl⟩ |
      ⟨q₁, ar₁, s₁, ha₁, _, rfl⟩ | ⟨q₁, ar₁, s₁, q₁', d₁, ha₁, _, hd₁, rfl⟩ <;>
    rcases classical2FAToZeroPT_mem ht₂ with rfl | ⟨s₂, rfl⟩ | ⟨q₂, s₂, rfl | rfl⟩ |
      ⟨q₂, ar₂, s₂, ha₂, _, rfl⟩ | ⟨q₂, ar₂, s₂, q₂', d₂, ha₂, _, hd₂, rfl⟩ <;>
    dsimp only at hsrc hsym
  all_goals first
    | rfl | (cases hsrc; done)
    | (obtain ⟨rfl, rfl⟩ := Classical2ZeroState.act.inj hsrc; subst hsym; first
        | rfl | (rw [ha₁] at ha₂; cases ha₂; done) | (obtain ⟨rfl, rfl⟩ := hDet _ _ _ _ _ _ hd₁ hd₂; rfl))
    | (subst hsym; cases hsrc; rfl)
/-- Exact language preservation for `classical2FAToZeroPT`:
`(w, v) ∈ (classical2FAToZeroPT qList alphaList A).rel ↔ A.Accepts w ∧ v = []`. -/
theorem classical2FAToZeroPT_rel {Q α : Type} (qList : List Q) (hQ : ∀ q : Q, q ∈ qList) (alphaList : List α)
    (hAlpha : ∀ a : α, a ∈ alphaList) (A : Classical2FA Q α) :
    (classical2FAToZeroPT qList alphaList A).rel = { p : List α × List Unit | A.Accepts p.1 ∧ p.2 = [] } := by
  ext ⟨w, v⟩; simp only [Set.mem_ofPred_eq, PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]
  let P := classical2FAToZeroPT qList alphaList A
  have hsweep : ∀ h : Fin (w.length + 1), P.Run w ⟨.sweep, [], h⟩ (P.acceptCfg w) [] := fun h =>
    (circRightRun P w .sweep [] ⟨0, zero_lt_succ w.length⟩ (fun h hne =>
      ⟨⟨.sweep, some (w[h.val - 1]'(by have := h.isLt; have : h.val ≠ 0 := fun hz => hne (Fin.ext hz); omega)),
          .tt, .nop, [], .sweep⟩, rfl,
        by simp [P, classical2FAToZeroPT]; exact Or.inl (hAlpha _), rfl,
        readCirc_of_ne_zero w h (fun hz => hne (Fin.ext hz)), rfl, rfl⟩) h).append
      (.single (t := ⟨.sweep, none, .tt, .nop, [], .accept⟩) ⟨by simp [P, classical2FAToZeroPT], rfl, rfl, rfl, rfl⟩)
  constructor
  · intro hr
    let Inv (c : PebTransducer.Cfg (Classical2ZeroState Q) 0 w.length) : Prop := match c.state with
      | .init => c = P.initCfg w | .sweep | .accept => A.Accepts w
      | .act q ar => (ar = true → c.head.val = 0) ∧ A.Reach w (A.initCfg w) (q, c2zDecodeHead c.head ar)
      | .mvR q => A.Reach w (A.initCfg w) (q, c2zDecodeHead c.head (decide (c.head.val = 0)))
      | .mvL q => A.Reach w (A.initCfg w) (q, c2zDecodeHead c.head false)
    have hinv : ∀ {c₁ c₂ : PebTransducer.Cfg (Classical2ZeroState Q) 0 w.length} {out},
        P.Run w c₁ c₂ out → c₂ = P.acceptCfg w → Inv c₁ → A.Accepts w ∧ out = [] := by
      intro c₁ c₂ out hrun; induction hrun with
      | nil c => rintro rfl hst; exact ⟨hst, rfl⟩
      | @step c₁ c₂ c₃ t w' hs _ ih =>
          intro heq hst; rcases hs with ⟨ht, hsrc, hsym, _, hc2⟩; dsimp only [Inv] at hst; rw [hsrc] at hst
          rcases classical2FAToZeroPT_mem ht with rfl | ⟨sym, rfl⟩ | ⟨q, sym, rfl | rfl⟩ |
            ⟨q, ar, sym, ha, _, rfl⟩ | ⟨q, ar, sym, q', d, _, har0, hd, rfl⟩
          · dsimp only at hst; subst hst; exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, .refl⟩)
          · exact ih heq (by rw [hc2]; dsimp only [Inv, P, classical2FAToZeroPT]; cases sym <;> exact hst)
          · dsimp only at hsym
            have hdec : sym.isNone = decide (c₁.head.val = 0) := by rw [← hsym]; exact c2z_isNone_eq w c₁.head
            exact ih heq (by rw [hc2]; exact ⟨fun htr => of_decide_eq_true (hdec ▸ htr), hdec ▸ hst⟩)
          · exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, hst⟩)
          · exact ih heq (by rw [hc2]; dsimp only [Inv, P, classical2FAToZeroPT]; cases sym <;> exact ⟨q, _, hst.2, ha⟩)
          · dsimp only at hsym; rcases hst with ⟨har, hR⟩
            have hts : c2zTapeSym ar sym = tapeSymAt w (c2zDecodeHead c₁.head ar) := by
              rw [← hsym]; exact c2zTapeSym_readCirc w c₁.head ar (fun h => by rw [hsym]; exact har0 h)
            rw [hts] at hd; cases d with
            | stay => exact ih heq (by rw [hc2]; exact ⟨har, Relation.ReflTransGen.tail hR ⟨.stay, hd, rfl⟩⟩)
            | right =>
                have harF : ar = false := by cases ar with | false => rfl | true =>
                  rw [show tapeSymAt w (c2zDecodeHead c₁.head true) = .rightEnd by rw [← hts, har0 rfl]; rfl,
                    A.validRight] at hd; cases hd
                subst harF; exact ih heq (by rw [hc2]; exact Relation.ReflTransGen.tail hR ⟨.right, hd,
                  c2z_step_right c₁.head⟩)
            | left =>
                have hne : c₁.head.val = 0 → ar = true := fun hz => by cases ar with | true => rfl | false =>
                  rw [show tapeSymAt w (c2zDecodeHead c₁.head false) = .leftEnd by
                    rw [← hts, ← hsym, (readCirc_eq_none_iff w c₁.head).mpr hz]; rfl, A.validLeft] at hd; cases hd
                exact ih heq (by rw [hc2]; exact Relation.ReflTransGen.tail hR ⟨.left, hd, c2z_step_left c₁.head ar har
                  hne⟩)
    exact hinv hr rfl rfl
  · rintro ⟨⟨qF, hF, hreach, haccF⟩, rfl⟩; obtain ⟨t, hri⟩ := (Classical2FA.reach_iff_exists_reachIn A w _ _).mp hreach
    have hact_mem : ∀ q ar sym dst, (ar = true → sym = none) → ((A.accept q = true ∧ dst = if sym.isNone then .accept
      else .sweep) ∨ (A.accept q = false ∧ ∃ q' d, A.delta q (c2zTapeSym ar sym) q' d = true ∧ dst = c2zDst ar q' d)) →
      (⟨.act q ar, sym, .tt, .nop, [], dst⟩ : PebTrans (Classical2ZeroState Q) α Unit 0) ∈ P.trans := by
      intro q ar sym dst har hbody
      have hbad : (ar && sym.isSome) = false := by cases ar with | false => rfl | true => simp [har rfl]
      simp only [P, classical2FAToZeroPT, mem_append, mem_flatMap]
      refine Or.inr ⟨q, hQ q, Or.inr ⟨ar, by cases ar <;> simp, sym, mem_syms hAlpha sym, ?_⟩⟩
      simp only [hbad, false_eq_true, ↓reduceIte]; rcases hbody with ⟨ha, rfl⟩ | ⟨ha, q', d, hd, rfl⟩
      · simp [ha]
      · simp only [ha, false_eq_true, ↓reduceIte, mem_flatMap]; exact ⟨q', hQ q', d, by cases d <;> simp, by simp [hd]⟩
    have hexit : ∀ (q : Q) (h : Fin (w.length + 2)), A.accept q = true →
        P.Run w ⟨.act q (c2zEncodeHead h).2, [], (c2zEncodeHead h).1⟩ (P.acceptCfg w) [] := by
      intro q h ha; rcases heh : c2zEncodeHead h with ⟨hc, ar⟩
      have har : ar = true → readCirc w hc = none := fun htr => (readCirc_eq_none_iff w hc).mpr (c2zEncodeHead_snd_true
        h heh htr)
      cases hs : readCirc w hc with
      | none =>
          have h0 : hc = ⟨0, zero_lt_succ w.length⟩ := Fin.ext ((readCirc_eq_none_iff w hc).mp hs)
          exact .single ⟨hact_mem q ar none .accept (fun _ => rfl) (Or.inl ⟨ha, rfl⟩), rfl, hs, rfl,
            by simp [P, classical2FAToZeroPT, PebTransducer.acceptCfg, applyFin, moveHead, h0]⟩
      | some a =>
          exact .step ⟨hact_mem q ar (some a) .sweep (fun htr => hs ▸ har htr) (Or.inl ⟨ha, rfl⟩), rfl, hs, rfl,
            rfl⟩ (hsweep _)
    have hsim : ∀ {k} {c cF : Q × Fin (w.length + 2)}, A.ReachIn w k c cF → A.accept cF.1 = true →
        P.Run w ⟨.act c.1 (c2zEncodeHead c.2).2, [], (c2zEncodeHead c.2).1⟩ (P.acceptCfg w) [] := by
      intro k c cF hR hacc; induction hR with
      | zero c => exact hexit c.1 c.2 hacc
      | @step k c₁ c₂ _ hst _ ih =>
          rcases c₁ with ⟨q, h⟩; rcases c₂ with ⟨q', h'⟩; cases ha : A.accept q with
          | true => exact hexit q h ha
          | false =>
              rcases hst with ⟨d, hd, hm⟩; rcases heh : c2zEncodeHead h with ⟨hc, ar⟩
              have hdecH : c2zDecodeHead hc ar = h := by have := c2zDecode_encode h; rwa [heh] at this
              have har0 := c2zEncodeHead_snd_true h heh
              have har : ar = true → readCirc w hc = none := fun htr => (readCirc_eq_none_iff w hc).mpr (har0 htr)
              have hts : c2zTapeSym ar (readCirc w hc) = tapeSymAt w h := by rw [c2zTapeSym_readCirc w hc ar har, hdecH]
              rw [← hts] at hd
              have hstep1 : P.Step w ⟨.act q ar, [], hc⟩ ⟨.act q ar, readCirc w hc, .tt, .nop, [], c2zDst ar q' d⟩
                  ⟨c2zDst ar q' d, [], moveHead (P.dir (c2zDst ar q' d)) hc⟩ :=
                ⟨hact_mem q ar (readCirc w hc) _ har (Or.inr ⟨ha, q', d, hd, rfl⟩), rfl, rfl, rfl, rfl⟩
              have hmv : P.Run w ⟨.act q ar, [], hc⟩ ⟨.act q' (c2zEncodeHead h').2, [], (c2zEncodeHead h').1⟩ [] := by
                have hmv_step : ∀ (isR : Bool) (h1 : Fin (w.length + 1)),
                    P.Run w ⟨if isR then .mvR q' else .mvL q', [], h1⟩
                      ⟨.act q' (if isR then (readCirc w h1).isNone else false), [], h1⟩ [] := fun isR h1 =>
                  .single (t := (⟨if isR then .mvR q' else .mvL q', readCirc w h1, .tt, .nop, [], .act q' (if isR then
                    (readCirc w h1).isNone else false)⟩ : PebTrans (Classical2ZeroState Q) α Unit 0))
                    ⟨by simp only [P, classical2FAToZeroPT, mem_append, mem_flatMap]
                        exact Or.inr ⟨q', hQ q', Or.inl ⟨readCirc w h1, mem_syms hAlpha _, by cases isR <;> simp⟩⟩,
                      rfl, rfl, rfl, by cases isR <;> rfl⟩
                cases d with
                | stay =>
                    simp only [applyMove, Option.some.injEq] at hm; subst hm; rw [heh]
                    exact .single (by simpa [c2zDst, moveHead, show P.dir (.act q' ar) = .stay from rfl] using hstep1)
                | right =>
                    have harF : ar = false := by cases ar with | false => rfl | true =>
                      rw [show c2zTapeSym true (readCirc w hc) = .rightEnd by rw [har rfl]; rfl, A.validRight] at hd
                      cases hd
                    subst harF; have hsr := c2z_step_right hc; rw [hdecH, hm] at hsr
                    obtain rfl := Option.some.inj hsr.symm; set h1 := moveHead .right hc
                    rw [c2zEncode_decode h1 (decide (h1.val = 0)) of_decide_eq_true, ← c2z_isNone_eq w h1]
                    exact .step (by simpa [c2zDst, h1, show P.dir (.mvR q') = .right from rfl] using hstep1) (hmv_step
                      true h1)
                | left =>
                    have hne : hc.val = 0 → ar = true := fun hz => by cases ar with | true => rfl | false =>
                      rw [show c2zTapeSym false (readCirc w hc) = .leftEnd by
                        rw [(readCirc_eq_none_iff w hc).mpr hz]; rfl, A.validLeft] at hd; cases hd
                    have hsl := c2z_step_left hc ar har0 hne; rw [hdecH, hm] at hsl
                    obtain rfl := Option.some.inj hsl.symm; set h1 := moveHead .left hc
                    rw [c2zEncode_decode h1 false (fun h => nomatch h)]
                    exact .step (by simpa [c2zDst, h1, show P.dir (.mvL q') = .left from rfl] using hstep1) (hmv_step
                      false h1)
              exact hmv.append (ih hacc)
    have hd0 : (classical2FAToZeroPT qList alphaList A).dir (.act A.start false) = .stay := rfl
    exact .step (t := ⟨.init, none, .tt, .nop, [], .act A.start false⟩)
      ⟨by simp [classical2FAToZeroPT], rfl, readCirc_zero w, rfl,
        by simp [PebTransducer.initCfg, Classical2FA.initCfg, c2zEncodeHead, applyFin, hd0, moveHead]⟩ (hsim hri haccF)
/-- State space for embedding a one-pebble `Pebble2FA` into a `1`-pebble transducer: tracks
`atRight : Bool` (whether head is at `⊣`), `pebAt : Option Bool` (`some false` = pebble at `⊢`,
`some true` = pebble at `⊣`, `none` = pebble dropped on an interior cell), head/carry moves,
and accepting pebble-cleanup states. -/
inductive Pebble2OneState (Q : Type) where
  | init | accept | act (q : Q) (atRight : Bool) (pebAt : Option Bool) | mvR (q : Q) (pebAt : Option Bool)
  | mvL (q : Q) (pebAt : Option Bool) | carryR (q : Q) | carryL (q : Q) | cleanPeb | sweepEmpty
  deriving DecidableEq, Repr
private def p2oDst {Q : Type} (ar : Bool) (po : Option Bool) (q' : Q) : PebbleMove → Pebble2OneState Q
  | .stay => .act q' ar po | .right => .mvR q' po | .left => .mvL q' po
  | .rightPeb => .carryR q' | .leftPeb => .carryL q'
private def p2oTest {α : Type} (sym : Option α) (po : Option Bool) (hasPeb : Bool) : PebTest 1 :=
  if sym.isNone || po.isSome then .tt else if hasPeb then .headEq 0 else .not (.headEq 0)
private def p2oOp {α : Type} (sym : Option α) (d : PebbleMove) : PebOp 1 :=
  if sym.isSome && (d == .rightPeb || d == .leftPeb) then .lift 0 else .nop
private def p2oEncodePeb {n : ℕ} (p : Fin (n + 2)) : Option Bool × List (Fin (n + 1)) :=
  if p.val = 0 then (some false, []) else if hle : p.val ≤ n then (none, [⟨p.val, by omega⟩]) else (some true, [])
private def p2oDecodePeb {n : ℕ} (po : Option Bool) (peb : List (Fin (n + 1))) : Option (Fin (n + 2)) :=
  match po, peb with
  | some false, [] => some ⟨0, zero_lt_succ _⟩ | some true, [] => some ⟨n + 1, Nat.lt_succ_self _⟩
  | none, [k] => if k.val = 0 then none else some ⟨k.val, by omega⟩ | _, _ => none
private theorem p2oDecodePeb_cases {n : ℕ} {po : Option Bool} {peb : List (Fin (n + 1))} {p : Fin (n + 2)}
    (hd : p2oDecodePeb po peb = some p) : (po = some false ∧ peb = [] ∧ p = ⟨0, zero_lt_succ _⟩) ∨
    (po = some true ∧ peb = [] ∧ p = ⟨n + 1, Nat.lt_succ_self _⟩) ∨
    (∃ k : Fin (n + 1), po = none ∧ peb = [k] ∧ k.val ≠ 0 ∧ p = ⟨k.val, by omega⟩) := by
  cases po with
  | some b => cases b <;> cases peb <;> simp only [p2oDecodePeb, Option.some.injEq] at hd <;>
      first | exact Or.inl ⟨rfl, rfl, hd.symm⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, hd.symm⟩) | cases hd
  | none => rcases peb with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp only [p2oDecodePeb] at hd <;>
      first | (solve | cases hd) | (split_ifs at hd with h0; exact Or.inr (Or.inr ⟨k, rfl, rfl, h0,
        (Option.some.inj hd).symm⟩))
private theorem p2oEncodePeb_cases {n : ℕ} (p : Fin (n + 2)) {po : Option Bool} {peb : List (Fin (n + 1))} (he :
    p2oEncodePeb p = (po, peb)) : (p.val = 0 ∧ po = some false ∧ peb = []) ∨ (p.val = n + 1 ∧ po = some true ∧ peb = [])
    ∨ (∃ hle : p.val ≤ n, p.val ≠ 0 ∧ po = none ∧ peb = [⟨p.val, Nat.lt_succ_of_le hle⟩]) := by
  unfold p2oEncodePeb at he; split_ifs at he with h0 hle <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  · exact Or.inl ⟨h0, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨hle, h0, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨by have := p.isLt; omega, rfl, rfl⟩)
private theorem p2o_hasPeb_eq {α : Type} (w : List α) (h : Fin (w.length + 1)) (ar : Bool) (po : Option Bool) (peb :
    List (Fin (w.length + 1))) (p : Fin (w.length + 2)) (hasPeb : Bool) (har : ar = true → readCirc w h = none) (hdec :
    p2oDecodePeb po peb = some p) (hEnd : readCirc w h = none → hasPeb = decide (po = some ar)) (hInt : (readCirc w
    h).isSome = true → po.isSome = true → hasPeb = false) (hsat : (p2oTest (readCirc w h) po hasPeb).sat (peb.map
    Fin.val) h.val = true) : hasPeb = decide (c2zDecodeHead h ar = p) := by
  rcases p2oDecodePeb_cases hdec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, hk0, rfl⟩
  all_goals cases hs : readCirc w h with
  | none =>
      have h0 := (readCirc_eq_none_iff w h).mp hs; rw [hEnd hs]
      cases ar <;> simp [c2zDecodeHead, h0, Fin.ext_iff] <;> (try have := k.isLt; omega)
  | some a =>
      have harF := ar_false_of_some har hs; have h0 := readCirc_some_ne_zero hs; subst harF
      first
        | (rw [hInt (by simp [hs]) rfl, eq_comm, decide_eq_false_iff_not]
           intro he; have hv := congrArg Fin.val he
           simp only [c2zDecodeHead, false_eq_true, and_false, ↓reduceIte] at hv; have := h.isLt; omega)
        | (simp only [hs, p2oTest, isNone_some, isSome_none, Bool.or_false] at hsat
           have hiff : (c2zDecodeHead h false = ⟨k.val, by omega⟩) ↔ h.val = k.val :=
             ⟨fun e => by simpa [c2zDecodeHead] using congrArg Fin.val e, fun e => Fin.ext (by simp [c2zDecodeHead, e])⟩
           cases hasPeb <;> simp [sat, hiff] at hsat ⊢ <;> exact hsat)
private theorem p2o_step_mv {n : ℕ} {x y p : Fin (n + 2)} : (applyMove x .right = some y → applyPebbleMove x p .right =
    some (y, p)) ∧ (applyMove x .left = some y → applyPebbleMove x p .left = some (y, p)) ∧ (applyMove x .right = some y
    → x = p → applyPebbleMove x p .rightPeb = some (y, y)) ∧ (applyMove x .left = some y → x = p → applyPebbleMove x p
    .leftPeb = some (y, y)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h hp => ?_, fun h hp => ?_⟩
  all_goals try subst_vars
  all_goals (simp only [applyPebbleMove, applyMove] at h ⊢; split_ifs at h; all_goals simp_all)
/-- Embeds a `GI09PebbleTwoWayCore.Pebble2FA` into a canonical basic `1`-pebble transducer
preserving determinism and exact language acceptance (`(w, v) ∈ rel ↔ M.Accepts w ∧ v = []`). -/
def pebble2FAToOnePT {Q α : Type} (qList : List Q) (alphaList : List α) (M : Pebble2FA Q α) :
    PebTransducer (Pebble2OneState Q) α Unit 1 where
  dir | .init | .accept | .act _ _ _ => .stay | .mvR _ _ | .carryR _ | .cleanPeb | .sweepEmpty => .right
      | .mvL _ _ | .carryL _ => .left
  start := .init; accept := .accept; trans :=
    let syms : List (Option α) := none :: alphaList.map some
    let pOpts : List (Option Bool) := [some false, some true, none]
    let moves : List PebbleMove := [.stay, .right, .left, .rightPeb, .leftPeb]
    [⟨.init, none, .tt, .nop, [], .act M.start false (some false)⟩, ⟨.cleanPeb, none, .tt, .nop, [], .cleanPeb⟩] ++
    (syms.map fun sym => ⟨.sweepEmpty, sym, .tt, .nop, [], if sym.isNone then .accept else .sweepEmpty⟩) ++
    (alphaList.flatMap fun a => [⟨.cleanPeb, some a, .not (.headEq 0), .nop, [], .cleanPeb⟩,
       ⟨.cleanPeb, some a, .headEq 0, .lift 0, [], .sweepEmpty⟩]) ++
    qList.flatMap fun q => (syms.flatMap fun sym => [⟨.carryR q, sym, .tt, if sym.isSome then .drop 0 else .nop, [],
            if sym.isNone then .act q true (some true) else .act q false none⟩,
         ⟨.carryL q, sym, .tt, if sym.isSome then .drop 0 else .nop, [],
            if sym.isNone then .act q false (some false) else .act q false none⟩]) ++
      (pOpts.flatMap fun po => syms.flatMap fun sym => [⟨.mvR q po, sym, .tt, .nop, [], .act q sym.isNone po⟩,
         ⟨.mvL q po, sym, .tt, .nop, [], .act q false po⟩]) ++
      ([false, true].flatMap fun ar => pOpts.flatMap fun po => syms.flatMap fun sym => if ar && sym.isSome then []
        else if M.accept q then
          match po, sym with
          | some _, _ => [⟨.act q ar po, sym, .tt, .nop, [], if sym.isNone then .accept else .sweepEmpty⟩]
          | none, none => [⟨.act q ar none, none, .tt, .nop, [], .cleanPeb⟩]
          | none, some a =>
              [⟨.act q false none, some a, .not (.headEq 0), .nop, [], .cleanPeb⟩,
               ⟨.act q false none, some a, .headEq 0, .lift 0, [], .sweepEmpty⟩]
        else
          let pbs := if sym.isNone then [decide (po = some ar)] else if po.isSome then [false] else [false, true]
          pbs.flatMap fun hasPeb => qList.flatMap fun q' => moves.flatMap fun d =>
            if M.delta q (c2zTapeSym ar sym) hasPeb q' d then
              [⟨.act q ar po, sym, p2oTest sym po hasPeb, p2oOp sym d, [], p2oDst ar po q' d⟩] else [])
private theorem pebble2FAToOnePT_mem {Q α : Type} {qList : List Q} {alphaList : List α} {M : Pebble2FA Q α} {t :
    PebTrans (Pebble2OneState Q) α Unit 1} (ht : t ∈ (pebble2FAToOnePT qList alphaList M).trans) : t = ⟨.init, none,
    .tt, .nop, [], .act M.start false (some false)⟩ ∨ (∃ sym, t = ⟨.sweepEmpty, sym, .tt, .nop, [], if sym.isNone then
    .accept else .sweepEmpty⟩) ∨ (t = ⟨.cleanPeb, none, .tt, .nop, [], .cleanPeb⟩ ∨ ∃ a, t = ⟨.cleanPeb, some a, .not
    (.headEq 0), .nop, [], .cleanPeb⟩ ∨ t = ⟨.cleanPeb, some a, .headEq 0, .lift 0, [], .sweepEmpty⟩) ∨ (∃ q sym, t =
    ⟨.carryR q, sym, .tt, if sym.isSome then .drop 0 else .nop, [], if sym.isNone then .act q true (some true) else .act
    q false none⟩ ∨ t = ⟨.carryL q, sym, .tt, if sym.isSome then .drop 0 else .nop, [], if sym.isNone then .act q false
    (some false) else .act q false none⟩) ∨ (∃ q po sym, t = ⟨.mvR q po, sym, .tt, .nop, [], .act q sym.isNone po⟩ ∨ t =
    ⟨.mvL q po, sym, .tt, .nop, [], .act q false po⟩) ∨ (∃ q ar po sym, M.accept q = true ∧ (ar = true → sym = none) ∧
    ((∃ b, po = some b ∧ t = ⟨.act q ar (some b), sym, .tt, .nop, [], if sym.isNone then .accept else .sweepEmpty⟩) ∨
    (po = none ∧ sym = none ∧ t = ⟨.act q ar none, none, .tt, .nop, [], .cleanPeb⟩) ∨ (ar = false ∧ po = none ∧ ∃ a, sym
    = some a ∧ (t = ⟨.act q false none, some a, .not (.headEq 0), .nop, [], .cleanPeb⟩ ∨ t = ⟨.act q false none, some a,
    .headEq 0, .lift 0, [], .sweepEmpty⟩)))) ∨ (∃ q ar po sym hasPeb q' d, M.accept q = false ∧ (ar = true → sym = none)
    ∧ (sym = none → hasPeb = decide (po = some ar)) ∧ (sym.isSome = true → po.isSome = true → hasPeb = false) ∧ M.delta
    q (c2zTapeSym ar sym) hasPeb q' d = true ∧ t = ⟨.act q ar po, sym, p2oTest sym po hasPeb, p2oOp sym d, [], p2oDst ar
    po q' d⟩) := by
  simp only [pebble2FAToOnePT, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap, mem_map] at ht
  rcases ht with (((rfl | rfl) | ⟨sym, _, rfl⟩) | ⟨a, _, rfl | rfl⟩) |
    ⟨q, _, (⟨sym, _, rfl | rfl⟩ | ⟨po, _, sym, _, rfl | rfl⟩) | ⟨ar, _, po, _, sym, _, h⟩⟩
  all_goals try solve | simp
  by_cases hbad : ar && sym.isSome
  · simp [hbad] at h
  · have har : ar = true → sym = none := fun ha => by cases sym with | none => rfl | some _ => simp [ha] at hbad
    simp only [hbad, false_eq_true, ↓reduceIte] at h
    cases hacc : M.accept q <;> simp only [hacc, false_eq_true, ↓reduceIte] at h
    · simp only [mem_flatMap] at h; rcases h with ⟨hasPeb, hpb, q', _, d, _, hd⟩
      split_ifs at hd with hdel <;> simp at hd; subst hd
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, ar, po, sym, hasPeb, q', d, hacc, har,
        fun h0 => by subst h0; simp at hpb; exact hpb, fun hs hp => by cases sym <;> cases po <;> simp_all,
        hdel, rfl⟩)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, ar, po, sym, hacc, har, ?_⟩)))))
      cases po with
      | some b => simp only [mem_cons, not_mem_nil, or_false] at h; subst h; exact Or.inl ⟨b, rfl, rfl⟩
      | none =>
          cases sym with
          | none => simp only [mem_cons, not_mem_nil, or_false] at h; subst h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          | some a =>
              have harF := ar_false_of_some har rfl; subst harF; simp only [mem_cons, not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> [exact Or.inr (Or.inr ⟨rfl, rfl, a, rfl, Or.inl rfl⟩);
                exact Or.inr (Or.inr ⟨rfl, rfl, a, rfl, Or.inr rfl⟩)]
/-- `pebble2FAToOnePT` has canonical endpoints (`init` and `accept` stationary). -/
theorem pebble2FAToOnePT_isCanonical {Q α : Type} (qList : List Q) (alphaList : List α) (M : Pebble2FA Q α) :
    (pebble2FAToOnePT qList alphaList M).IsCanonicalEndpoints := by
  refine ⟨rfl, rfl, by simp [pebble2FAToOnePT], fun t ht => ?_⟩
  rcases pebble2FAToOnePT_mem ht with rfl | ⟨sym, rfl⟩ | (rfl | ⟨_, rfl | rfl⟩) | ⟨_, sym, rfl | rfl⟩ |
    ⟨_, _, _, rfl | rfl⟩ | ⟨_, _, _, sym, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ |
    ⟨_, _, _, _, _, _, d, _, _, _, _, _, rfl⟩
  all_goals first | (cases sym <;> simp [pebble2FAToOnePT]) |
    (cases d <;> simp [pebble2FAToOnePT, p2oDst]) | simp [pebble2FAToOnePT]
/-- `pebble2FAToOnePT` is a basic `1`-pebble transducer. -/
theorem pebble2FAToOnePT_isBasic {Q α : Type} (qList : List Q) (alphaList : List α) (M : Pebble2FA Q α) :
    (pebble2FAToOnePT qList alphaList M).IsBasic := by
  intro t ht
  rcases pebble2FAToOnePT_mem ht with rfl | ⟨_, rfl⟩ | (rfl | ⟨_, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩ |
    ⟨_, _, _, rfl | rfl⟩ | ⟨_, _, _, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ |
    ⟨_, _, po, sym, hasPeb, _, _, _, _, _, _, _, rfl⟩
  all_goals first | rfl | (unfold PebTest.IsBasic p2oTest; split_ifs <;> rfl)
/-- `pebble2FAToOnePT` preserves determinism (`M.IsDet → (pebble2FAToOnePT ... M).IsDet`). -/
theorem pebble2FAToOnePT_isDet {Q α : Type} (qList : List Q) (alphaList : List α) {M : Pebble2FA Q α}
    (hDet : M.IsDet) : (pebble2FAToOnePT qList alphaList M).IsDet := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym ⟨peb, h, he₁, he₂⟩
  rcases pebble2FAToOnePT_mem ht₁ with rfl | ⟨s₁, rfl⟩ | (rfl | ⟨a₁, rfl | rfl⟩) | ⟨q₁, s₁, rfl | rfl⟩ |
      ⟨q₁, po₁, s₁, rfl | rfl⟩ | ⟨q₁, ar₁, po₁, s₁, ha₁, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ |
      ⟨q₁, ar₁, po₁, s₁, pb₁, q₁', d₁, ha₁, _, he₁', hi₁, hd₁, rfl⟩ <;>
    rcases pebble2FAToOnePT_mem ht₂ with rfl | ⟨s₂, rfl⟩ | (rfl | ⟨a₂, rfl | rfl⟩) | ⟨q₂, s₂, rfl | rfl⟩ |
      ⟨q₂, po₂, s₂, rfl | rfl⟩ | ⟨q₂, ar₂, po₂, s₂, ha₂, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩⟩ |
      ⟨q₂, ar₂, po₂, s₂, pb₂, q₂', d₂, ha₂, _, he₂', hi₂, hd₂, rfl⟩ <;>
    dsimp only at hsrc hsym
  all_goals first
    | rfl | (cases hsrc; done) | (cases hsym; done) | (cases hsrc; cases hsym; rfl)
    | (obtain ⟨rfl, _, _⟩ := Pebble2OneState.act.inj hsrc; rw [ha₁] at ha₂; cases ha₂; done)
    | (simp only [enabledAt, sat, and_eq_true, not_eq_true'] at he₁ he₂; rw [he₁.1.2] at he₂; cases he₂.1.2)
    | (obtain ⟨rfl, rfl, rfl⟩ := Pebble2OneState.act.inj hsrc; subst hsym
       have hpb : pb₁ = pb₂ := by
         cases s₁ with
         | none => rw [he₁' rfl, he₂' rfl]
         | some a => cases po₁ with
           | some b => rw [hi₁ rfl rfl, hi₂ rfl rfl]
           | none => cases pb₁ <;> cases pb₂ <;> first | rfl |
               (simp only [enabledAt, p2oTest, isNone_some, isSome_none, Bool.or_false,
                  and_eq_true, false_eq_true, ↓reduceIte, sat, not_eq_true'] at he₁ he₂
                rw [he₁.1.2] at he₂; cases he₂.1.2)
       subst hpb; obtain ⟨rfl, rfl⟩ := hDet _ _ _ _ _ _ _ hd₁ hd₂; rfl)
private theorem p2o_sweep_exit {Q α : Type} (qList : List Q) (hQ : ∀ q : Q, q ∈ qList) (alphaList : List α) (hAlpha : ∀
    a : α, a ∈ alphaList) (M : Pebble2FA Q α) (w : List α) (q : Q) (h p : Fin (w.length + 2)) (ha : M.accept q = true) :
    (pebble2FAToOnePT qList alphaList M).Run w ⟨.act q (c2zEncodeHead h).2 (p2oEncodePeb p).1, (p2oEncodePeb p).2,
    (c2zEncodeHead h).1⟩ ((pebble2FAToOnePT qList alphaList M).acceptCfg w) [] := by
  let P := pebble2FAToOnePT qList alphaList M
  have hsweep : ∀ h : Fin (w.length + 1), P.Run w ⟨.sweepEmpty, [], h⟩ (P.acceptCfg w) [] := fun h =>
    (circRightRun P w .sweepEmpty [] ⟨0, zero_lt_succ w.length⟩ (fun h hne =>
      ⟨⟨.sweepEmpty, some (w[h.val - 1]'(by have := h.isLt; have : h.val ≠ 0 := fun hz => hne (Fin.ext hz); omega)),
          .tt, .nop, [], .sweepEmpty⟩, rfl, by simp [P, pebble2FAToOnePT]; exact Or.inl (hAlpha _), rfl,
        readCirc_of_ne_zero w h (fun hz => hne (Fin.ext hz)), rfl, rfl⟩) h).append
      (.single (t := ⟨.sweepEmpty, none, .tt, .nop, [], .accept⟩) ⟨by simp [P, pebble2FAToOnePT], rfl, rfl, rfl, rfl⟩)
  have hclean : ∀ (k h : Fin (w.length + 1)), k.val ≠ 0 → P.Run w ⟨.cleanPeb, [k], h⟩ (P.acceptCfg w) [] :=
    fun k h hk0 => (circRightRun P w .cleanPeb [k] k (fun h hne => by
      by_cases hz : h.val = 0
      · exact ⟨⟨.cleanPeb, none, .tt, .nop, [], .cleanPeb⟩, rfl, by simp [P, pebble2FAToOnePT], rfl,
          (readCirc_eq_none_iff w h).mpr hz, by simp [enabledAt, sat, enabled], rfl⟩
      · exact ⟨⟨.cleanPeb, some (w[h.val - 1]'(by omega)), .not (.headEq 0), .nop, [], .cleanPeb⟩, rfl,
          by simp [P, pebble2FAToOnePT]; exact Or.inl (hAlpha _), rfl, readCirc_of_ne_zero w h hz,
          by simp [enabledAt, sat, enabled,
            show h.val ≠ k.val from fun e => hne (Fin.ext e)], rfl⟩) h).append
      (.step (t := ⟨.cleanPeb, some (w[k.val - 1]'(by omega)), .headEq 0, .lift 0, [], .sweepEmpty⟩)
        ⟨by simp [P, pebble2FAToOnePT]; exact Or.inl (hAlpha _), rfl, readCirc_of_ne_zero w k hk0,
          by simp [enabledAt, sat, enabled], by simp [P, pebble2FAToOnePT, applyFin]⟩ (hsweep (moveHead .right k)))
  rcases heh : c2zEncodeHead h with ⟨hc, ar⟩; rcases hep : p2oEncodePeb p with ⟨po, peb⟩
  change P.Run w ⟨.act q ar po, peb, hc⟩ (P.acceptCfg w) []
  have har : ar = true → readCirc w hc = none := fun htr => (readCirc_eq_none_iff w hc).mpr (c2zEncodeHead_snd_true h
    heh htr)
  have hbad : (ar && (readCirc w hc).isSome) = false := by cases ar with | false => rfl | true => simp [har rfl]
  have hact_mem : ∀ ar' po' sym (e : PebTrans (Pebble2OneState Q) α Unit 1), (ar' && sym.isSome) = false →
      e ∈ ((match po', sym with
        | some _, _ => [⟨.act q ar' po', sym, .tt, .nop, [], if sym.isNone then .accept else .sweepEmpty⟩]
        | none, none => [⟨.act q ar' none, none, .tt, .nop, [], .cleanPeb⟩]
        | none, some a => [⟨.act q false none, some a, .not (.headEq 0), .nop, [], .cleanPeb⟩,
            ⟨.act q false none, some a, .headEq 0, .lift 0, [], .sweepEmpty⟩]) :
          List (PebTrans (Pebble2OneState Q) α Unit 1)) → e ∈ P.trans := fun ar' po' sym e hbd hm => by
    simp only [P, pebble2FAToOnePT, mem_append, mem_flatMap]
    exact Or.inr ⟨q, hQ q, Or.inr ⟨ar', by cases ar' <;> simp, po', mem_po _, sym, mem_syms hAlpha _,
      by simp [hbd, ha] at hm ⊢; exact hm⟩⟩
  have hexit_some : ∀ b : Bool, P.Run w ⟨.act q ar (some b), [], hc⟩ (P.acceptCfg w) [] := fun b => by
    cases hs : readCirc w hc with
    | none =>
        have h0 : hc = ⟨0, zero_lt_succ w.length⟩ := Fin.ext ((readCirc_eq_none_iff w hc).mp hs)
        exact .single (t := ⟨.act q ar (some b), none, .tt, .nop, [], .accept⟩)
          ⟨hact_mem ar (some b) none _ (by simp) (by simp), rfl, hs, rfl,
            by simp [P, pebble2FAToOnePT, PebTransducer.acceptCfg, applyFin, moveHead, h0]⟩
    | some a =>
        exact .step (t := ⟨.act q ar (some b), some a, .tt, .nop, [], .sweepEmpty⟩) ⟨hact_mem ar (some b) (some a) _
          (by simpa [hs] using hbad) (by simp), rfl, hs, rfl, rfl⟩ (hsweep (moveHead .right hc))
  rcases p2oEncodePeb_cases p hep with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, hp0, rfl, rfl⟩
  · exact hexit_some false
  · exact hexit_some true
  · cases hs : readCirc w hc with
    | none =>
        exact .step (t := ⟨.act q ar none, none, .tt, .nop, [], .cleanPeb⟩)
          ⟨hact_mem ar none none _ (by simp) (by simp), rfl, hs,
            by simp [enabledAt, sat, enabled], rfl⟩ (hclean _ _ hp0)
    | some a =>
        have harF := ar_false_of_some har hs; subst harF; by_cases heq : hc.val = p.val
        · exact .step (t := ⟨.act q false none, some a, .headEq 0, .lift 0, [], .sweepEmpty⟩)
            ⟨hact_mem false none (some a) _ rfl (by simp), rfl, hs, by simp [enabledAt, sat, enabled, heq],
              by simp [P, pebble2FAToOnePT, applyFin]⟩ (hsweep (moveHead .right hc))
        · exact .step (t := ⟨.act q false none, some a, .not (.headEq 0), .nop, [], .cleanPeb⟩)
            ⟨hact_mem false none (some a) _ rfl (by simp), rfl, hs,
              by simp [enabledAt, sat, enabled, heq], rfl⟩ (hclean _ _ hp0)
private theorem p2o_rel_fwd {Q α : Type} (qList : List Q) (alphaList : List α) (M : Pebble2FA Q α) (w : List α)
    (v : List Unit) (hr : (pebble2FAToOnePT qList alphaList M).Run w ((pebble2FAToOnePT qList alphaList M).initCfg w)
      ((pebble2FAToOnePT qList alphaList M).acceptCfg w) v) : M.Accepts w ∧ v = [] := by
  let P := pebble2FAToOnePT qList alphaList M
  let Inv (c : PebTransducer.Cfg (Pebble2OneState Q) 1 w.length) : Prop := match c.state with
    | .init => c = P.initCfg w | .sweepEmpty | .cleanPeb | .accept => M.Accepts w
    | .act q ar po => (ar = true → c.head.val = 0) ∧ ∃ p, p2oDecodePeb po c.peb = some p ∧
        M.Reach w (M.initCfg w) (q, c2zDecodeHead c.head ar, p)
    | .mvR q po => ∃ p, p2oDecodePeb po c.peb = some p ∧
        M.Reach w (M.initCfg w) (q, c2zDecodeHead c.head (decide (c.head.val = 0)), p)
    | .mvL q po => ∃ p, p2oDecodePeb po c.peb = some p ∧ M.Reach w (M.initCfg w) (q, c2zDecodeHead c.head false, p)
    | .carryR q => c.peb = [] ∧ M.Reach w (M.initCfg w)
        (q, c2zDecodeHead c.head (decide (c.head.val = 0)), c2zDecodeHead c.head (decide (c.head.val = 0)))
    | .carryL q => c.peb = [] ∧ M.Reach w (M.initCfg w) (q, c2zDecodeHead c.head false, c2zDecodeHead c.head false)
  have hinv : ∀ {c₁ c₂ : PebTransducer.Cfg (Pebble2OneState Q) 1 w.length} {out},
      P.Run w c₁ c₂ out → c₂ = P.acceptCfg w → Inv c₁ → M.Accepts w ∧ out = [] := by
    intro c₁ c₂ out hrun; induction hrun with
    | nil c => rintro rfl hst; exact ⟨hst, rfl⟩
    | @step c₁ c₂ c₃ t w' hs _ ih =>
        intro heq hst; rcases hs with ⟨ht, hsrc, hsym, hen, hc2⟩; dsimp only [Inv] at hst; rw [hsrc] at hst
        rcases pebble2FAToOnePT_mem ht with rfl | ⟨sym, rfl⟩ | (rfl | ⟨a, rfl | rfl⟩) | ⟨q, sym, rfl | rfl⟩ |
          ⟨q, po, sym, rfl | rfl⟩ | ⟨q, ar, po, sym, ha, _, hacc⟩ |
          ⟨q, ar, po, sym, hasPeb, q', d, _, har0, hEnd, hInt, hd, rfl⟩
        · dsimp only at hst; subst hst
          exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, ⟨0, zero_lt_succ _⟩, rfl, .refl⟩)
        · exact ih heq (by rw [hc2]; dsimp only [Inv, P, pebble2FAToOnePT]; cases sym <;> exact hst)
        · exact ih heq (by rw [hc2]; exact hst)
        · exact ih heq (by rw [hc2]; exact hst)
        · exact ih heq (by rw [hc2]; exact hst)
        · dsimp only at hsym; rcases hst with ⟨hpeb, hR⟩; cases sym with
          | none => have h0 := (readCirc_eq_none_iff w c₁.head).mp hsym
                    exact ih heq (by rw [hc2]; exact ⟨fun _ => h0, ⟨w.length + 1, by omega⟩,
                      by simp [applyFin, hpeb, p2oDecodePeb],
                      by simpa [P, pebble2FAToOnePT, moveHead, c2zDecodeHead, h0] using hR⟩)
          | some _ => have hne := readCirc_some_ne_zero hsym
                      exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, ⟨c₁.head.val, by omega⟩,
                        by simp [applyFin, hpeb, p2oDecodePeb, hne],
                        by simpa [P, pebble2FAToOnePT, moveHead, c2zDecodeHead, hne] using hR⟩)
        · dsimp only at hsym; rcases hst with ⟨hpeb, hR⟩; cases sym with
          | none => have h0 := (readCirc_eq_none_iff w c₁.head).mp hsym
                    exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, ⟨0, zero_lt_succ _⟩,
                      by simp [applyFin, hpeb, p2oDecodePeb],
                      by simpa [P, pebble2FAToOnePT, moveHead, c2zDecodeHead, h0] using hR⟩)
          | some _ => have hne := readCirc_some_ne_zero hsym
                      exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, ⟨c₁.head.val, by omega⟩,
                        by simp [applyFin, hpeb, p2oDecodePeb, hne],
                        by simpa [P, pebble2FAToOnePT, moveHead, c2zDecodeHead, hne] using hR⟩)
        · dsimp only at hsym; rcases hst with ⟨p, hdec, hR⟩
          have hdec0 : sym.isNone = decide (c₁.head.val = 0) := by rw [← hsym]; exact c2z_isNone_eq w c₁.head
          exact ih heq (by rw [hc2]; exact ⟨fun htr => of_decide_eq_true (hdec0 ▸ htr), p, hdec, hdec0 ▸ hR⟩)
        · rcases hst with ⟨p, hdec, hR⟩; exact ih heq (by rw [hc2]; exact ⟨Bool.noConfusion, p, hdec, hR⟩)
        · rcases hacc with ⟨b, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, a, rfl, rfl | rfl⟩ <;>
            (rcases hst with ⟨_, p, _, hR⟩; exact ih heq (by
              rw [hc2]; dsimp only [Inv, P, pebble2FAToOnePT]
              first | (cases sym <;> exact ⟨q, _, _, hR, ha⟩) | exact ⟨q, _, _, hR, ha⟩))
        · dsimp only at hsym; rcases hst with ⟨har, p, hdec, hR⟩
          have hts : c2zTapeSym ar sym = tapeSymAt w (c2zDecodeHead c₁.head ar) := by
            rw [← hsym]; exact c2zTapeSym_readCirc w c₁.head ar (fun h => by rw [hsym]; exact har0 h)
          simp only [enabledAt, and_eq_true] at hen; have hpb : hasPeb = decide (c2zDecodeHead c₁.head ar = p) :=
            p2o_hasPeb_eq w c₁.head ar po c₁.peb p hasPeb (fun h => by rw [hsym]; exact har0 h) hdec
              (fun h => hEnd (hsym.symm.trans h)) (fun hs1 => hInt (by rw [← hsym]; exact hs1))
              (by rw [hsym]; exact hen.1.2)
          rw [hts, hpb] at hd
          have hcarry_empty : ∀ d' : PebbleMove, (d' = .rightPeb ∨ d' = .leftPeb) → c2zDecodeHead c₁.head ar = p →
              (p2oOp sym d').applyFin c₁.peb c₁.head = [] := fun d' hd' heqp => by
            rcases p2oDecodePeb_cases hdec with ⟨rfl, hpeb, rfl⟩ | ⟨rfl, hpeb, rfl⟩ | ⟨k, rfl, hpeb, _, rfl⟩ <;>
              cases sym with
              | none => first | (solve | simp [hpeb, p2oOp, applyFin])
                              | (have := hEnd rfl; rw [hpb, decide_eq_true heqp] at this; cases this)
              | some _ => rcases hd' with rfl | rfl <;> simp [hpeb, p2oOp, applyFin]
          have hR_ar : (d = .right ∨ d = .rightPeb) → ar = false := fun hdr => by
            cases ar with | false => rfl | true =>
              rw [show tapeSymAt w (c2zDecodeHead c₁.head true) = .rightEnd by rw [← hts, har0 rfl]; rfl] at hd
              rcases hdr with rfl | rfl <;>
                [rw [(M.validRight q _ q').1] at hd; rw [(M.validRight q _ q').2] at hd] <;> cases hd
          have hL_ne : (d = .left ∨ d = .leftPeb) → c₁.head.val = 0 → ar = true := fun hdl hz => by
            cases ar with | true => rfl | false =>
              rw [show tapeSymAt w (c2zDecodeHead c₁.head false) = .leftEnd by
                rw [← hts, ← hsym, (readCirc_eq_none_iff w c₁.head).mpr hz]; rfl] at hd
              rcases hdl with rfl | rfl <;>
                [rw [(M.validLeft q _ q').1] at hd; rw [(M.validLeft q _ q').2] at hd] <;> cases hd
          cases d with
          | stay => exact ih heq (by rw [hc2]; exact ⟨har, p, by simpa [p2oOp, applyFin] using hdec,
              Relation.ReflTransGen.tail hR ⟨.stay, hd, rfl⟩⟩)
          | right => have harF := hR_ar (Or.inl rfl); subst harF; exact ih heq (by rw [hc2]; exact ⟨p,
              by simpa [p2oOp, applyFin] using hdec,
              Relation.ReflTransGen.tail hR ⟨.right, hd, p2o_step_mv.1 (c2z_step_right c₁.head)⟩⟩)
          | left => exact ih heq (by rw [hc2]; exact ⟨p, by simpa [p2oOp, applyFin] using hdec,
              Relation.ReflTransGen.tail hR
                ⟨.left, hd, p2o_step_mv.2.1 (c2z_step_left c₁.head ar har (hL_ne (Or.inl rfl)))⟩⟩)
          | rightPeb =>
              have heqp : c2zDecodeHead c₁.head ar = p := by
                by_contra hne; rw [decide_eq_false hne, (M.validNoPeb q _ q').2] at hd; cases hd
              have harF := hR_ar (Or.inr rfl); subst harF; exact ih heq (by rw [hc2]; exact
                ⟨hcarry_empty .rightPeb (Or.inl rfl) heqp,
                 Relation.ReflTransGen.tail hR ⟨.rightPeb, hd, p2o_step_mv.2.2.1 (c2z_step_right c₁.head) heqp⟩⟩)
          | leftPeb =>
              have heqp : c2zDecodeHead c₁.head ar = p := by
                by_contra hne; rw [decide_eq_false hne, (M.validNoPeb q _ q').1] at hd; cases hd
              exact ih heq (by rw [hc2]; exact ⟨hcarry_empty .leftPeb (Or.inr rfl) heqp, Relation.ReflTransGen.tail hR
                ⟨.leftPeb, hd, p2o_step_mv.2.2.2 (c2z_step_left c₁.head ar har (hL_ne (Or.inr rfl))) heqp⟩⟩)
  exact hinv hr rfl rfl
private theorem p2o_step_sim {Q α : Type} (qList : List Q) (hQ : ∀ q : Q, q ∈ qList) (alphaList : List α) (hAlpha : ∀ a
    : α, a ∈ alphaList) (M : Pebble2FA Q α) (w : List α) {q q' : Q} {h h' p p' : Fin (w.length + 2)} (ha : M.accept q =
    false) (hst : M.Step w (q, h, p) (q', h', p')) : (pebble2FAToOnePT qList alphaList M).Run w ⟨.act q (c2zEncodeHead
    h).2 (p2oEncodePeb p).1, (p2oEncodePeb p).2, (c2zEncodeHead h).1⟩ ⟨.act q' (c2zEncodeHead h').2 (p2oEncodePeb p').1,
    (p2oEncodePeb p').2, (c2zEncodeHead h').1⟩ [] := by
  let P := pebble2FAToOnePT qList alphaList M
  rcases hst with ⟨d, hd, hm⟩; rcases heh : c2zEncodeHead h with ⟨hc, ar⟩; rcases hep : p2oEncodePeb p with ⟨po, peb⟩
  change P.Run w ⟨.act q ar po, peb, hc⟩ _ []
  have hdecH : c2zDecodeHead hc ar = h := by have := c2zDecode_encode h; rwa [heh] at this
  have har0 := c2zEncodeHead_snd_true h heh
  have har : ar = true → readCirc w hc = none := fun htr => (readCirc_eq_none_iff w hc).mpr (har0 htr)
  have hbad : (ar && (readCirc w hc).isSome) = false := by cases ar with | false => rfl | true => simp [har rfl]
  have hts : c2zTapeSym ar (readCirc w hc) = tapeSymAt w h := by rw [c2zTapeSym_readCirc w hc ar har, hdecH]
  have hpc := p2oEncodePeb_cases p hep
  have hlen : peb.length ≤ 1 := by rcases hpc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  have hpbMem : decide (h = p) ∈
      (if (readCirc w hc).isNone then [decide (po = some ar)] else if po.isSome then [false] else [false, true]) := by
    cases hs : readCirc w hc with
    | none =>
        have h0 := (readCirc_eq_none_iff w hc).mp hs; simp only [isNone_none, ↓reduceIte, mem_singleton]
        rw [← hdecH]; rcases hpc with ⟨hp0, rfl, rfl⟩ | ⟨hp0, rfl, rfl⟩ | ⟨_, hp0, rfl, rfl⟩ <;>
          cases ar <;> simp [c2zDecodeHead, h0, Fin.ext_iff, hp0] <;> omega
    | some a =>
        have harF := ar_false_of_some har hs; have h0 := readCirc_some_ne_zero hs
        simp only [isNone_some, false_eq_true, ↓reduceIte]
        rcases hpc with ⟨hp0, rfl, rfl⟩ | ⟨hp1, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · simp [← hdecH, harF, c2zDecodeHead, Fin.ext_iff, hp0, h0]
        · simp only [isSome_some, ↓reduceIte, mem_singleton, decide_eq_false_iff_not]
          intro he; have hv := congrArg Fin.val he; rw [← hdecH, harF] at hv
          simp [c2zDecodeHead, hp1] at hv; have := hc.isLt; omega
        · simp only [isSome_none, false_eq_true, ↓reduceIte]; cases decide (h = p) <;> simp
  have hsat : (p2oTest (readCirc w hc) po (decide (h = p))).sat (peb.map Fin.val) hc.val = true := by
    unfold p2oTest; split_ifs with h1 h2
    · rfl
    all_goals
      have hpoN : po = none := by cases po with | none => rfl | some _ => simp at h1
      have hsn : (readCirc w hc).isNone = false := by cases hrc : readCirc w hc <;> simp_all
      have harF : ar = false := by cases ar with | false => rfl | true => simp [har rfl] at hsn
      rcases hpc with ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, _, rfl⟩
      all_goals try cases hpoN.symm.trans h'
      first
        | (have hv : hc.val = p.val := by rw [← of_decide_eq_true h2, ← hdecH, harF]; simp [c2zDecodeHead]
           simp [sat, hv])
        | (have hne : h ≠ p := of_decide_eq_false (Bool.eq_false_iff.mpr h2)
           simp [sat, show hc.val ≠ p.val from fun he => hne (Fin.ext (by rw [← hdecH, harF]; simp [c2zDecodeHead,
             he]))])
  have hopEn : (p2oOp (readCirc w hc) d).enabled (peb.map Fin.val) hc.val = true := by
    unfold p2oOp; split_ifs with h1
    · simp only [and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
      have hEq : h = p := by
        by_contra hne; rcases h1.2 with rfl | rfl <;>
          [rw [decide_eq_false hne, (M.validNoPeb q _ q').2] at hd;
           rw [decide_eq_false hne, (M.validNoPeb q _ q').1] at hd] <;> cases hd
      have h0 : hc.val ≠ 0 := fun hz => by rw [(readCirc_eq_none_iff w hc).mpr hz] at h1; simp at h1
      have harF : ar = false := by cases ar with | false => rfl | true => rw [har rfl] at h1; simp at h1
      have hpV : p.val = hc.val := by rw [← hEq, ← hdecH, harF]; simp [c2zDecodeHead]
      rcases hpc with ⟨hp0, _, _⟩ | ⟨hp1, _, _⟩ | ⟨_, _, _, rfl⟩ <;> [omega; (have := hc.isLt; omega); simp [enabled,
        hpV]]
    · rfl
  have hstep1 : P.Step w ⟨.act q ar po, peb, hc⟩
      ⟨.act q ar po, readCirc w hc, p2oTest (readCirc w hc) po (decide (h = p)), p2oOp (readCirc w hc) d, [],
        p2oDst ar po q' d⟩
      ⟨p2oDst ar po q' d, (p2oOp (readCirc w hc) d).applyFin peb hc, moveHead (P.dir (p2oDst ar po q' d)) hc⟩ :=
    ⟨by simp only [P, pebble2FAToOnePT, mem_append, mem_flatMap]
        refine Or.inr ⟨q, hQ q, Or.inr ⟨ar, by cases ar <;> simp, po, mem_po po, readCirc w hc, mem_syms hAlpha _, ?_⟩⟩
        simp only [hbad, ha, false_eq_true, ↓reduceIte, mem_flatMap]
        exact ⟨decide (h = p), hpbMem, q', hQ q', d, by cases d <;> simp, by rw [hts]; simp [hd]⟩,
      rfl, rfl, by simp [enabledAt, hlen, hsat, hopEn], rfl⟩
  have hpebE : ∀ {d' : PebbleMove}, (d' = .rightPeb ∨ d' = .leftPeb) → h = p →
      (p2oOp (readCirc w hc) d').applyFin peb hc = [] := fun hd' heqp => by
    cases hs : readCirc w hc with
    | some _ =>
        have h0 := readCirc_some_ne_zero hs; have harF := ar_false_of_some har hs
        have hpV : p.val = hc.val := by rw [← heqp, ← hdecH, harF]; simp [c2zDecodeHead]
        rcases hpc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, rfl⟩ <;>
          [omega; (have := hc.isLt; omega); (rcases hd' with rfl | rfl <;> simp [p2oOp, applyFin])]
    | none =>
        have h0 := (readCirc_eq_none_iff w hc).mp hs
        have hpV : p.val = if ar then w.length + 1 else 0 := by
          rw [← heqp, ← hdecH]; cases ar <;> simp [c2zDecodeHead, h0]
        rcases hpc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hle, hp0, _, _⟩ <;> first | rfl | (split_ifs at hpV <;> omega)
  have hcarry_finish : ∀ (isR : Bool) (h1 : Fin (w.length + 1)),
      let stC : Pebble2OneState Q := if isR then .carryR q' else .carryL q'
      let ar1 : Bool := if isR then decide (h1.val = 0) else false; let p1 := c2zDecodeHead h1 ar1
      P.Run w ⟨stC, [], h1⟩ ⟨.act q' (c2zEncodeHead p1).2 (p2oEncodePeb p1).1, (p2oEncodePeb p1).2,
        (c2zEncodeHead p1).1⟩ [] := fun isR h1 => by
    dsimp only; set ar1 : Bool := if isR then decide (h1.val = 0) else false
    rw [c2zEncode_decode h1 ar1 (fun htr => by cases isR <;> simp_all [ar1])]
    have hstep2 : P.Step w ⟨if isR then .carryR q' else .carryL q', [], h1⟩
        (⟨if isR then .carryR q' else .carryL q', readCirc w h1, .tt, if (readCirc w h1).isSome then .drop 0 else .nop,
          [], if (readCirc w h1).isNone then .act q' isR (some isR) else .act q' false none⟩ : PebTrans (Pebble2OneState
          Q) α Unit 1)
        ⟨if (readCirc w h1).isNone then .act q' isR (some isR) else .act q' false none,
          (if (readCirc w h1).isSome then PebOp.drop (0 : Fin 1) else PebOp.nop).applyFin [] h1, h1⟩ :=
      ⟨by simp only [P, pebble2FAToOnePT, mem_append, mem_flatMap]
          exact Or.inr ⟨q', hQ q', Or.inl (Or.inl ⟨readCirc w h1, mem_syms hAlpha _, by cases isR <;> simp⟩)⟩,
        rfl, rfl, by cases readCirc w h1 <;> rfl, by cases readCirc w h1 <;> simp [P, pebble2FAToOnePT, applyFin,
          moveHead]⟩
    cases hs1 : readCirc w h1 with
    | none =>
        have h0 := (readCirc_eq_none_iff w h1).mp hs1
        simp only [hs1, isNone_none, isSome_none, false_eq_true, ↓reduceIte, applyFin] at hstep2
        rw [show p2oEncodePeb (c2zDecodeHead h1 ar1) = (some isR, []) by cases isR <;> simp [ar1, c2zDecodeHead, h0,
          p2oEncodePeb],
          show ar1 = isR by cases isR <;> simp [ar1, h0]]; exact .single hstep2
    | some a =>
        have hne := readCirc_some_ne_zero hs1
        simp only [hs1, isNone_some, isSome_some, false_eq_true, ↓reduceIte, applyFin, List.nil_append] at hstep2
        rw [show p2oEncodePeb (c2zDecodeHead h1 ar1) = (none, [h1]) by
          cases isR <;> simp [ar1, c2zDecodeHead, hne, p2oEncodePeb, show h1.val ≤ w.length by omega],
          show ar1 = false by cases isR <;> simp [ar1, hne]]; exact .single hstep2
  have hR_ar : (d = .right ∨ d = .rightPeb) → ar = false := fun hdr => by
    cases ar with | false => rfl | true =>
      rw [show tapeSymAt w h = .rightEnd by rw [← hts, har rfl]; rfl] at hd
      rcases hdr with rfl | rfl <;> [rw [(M.validRight q _ q').1] at hd; rw [(M.validRight q _ q').2] at hd] <;>
        cases hd
  have hL_ne : (d = .left ∨ d = .leftPeb) → hc.val = 0 → ar = true := fun hdl hz => by
    cases ar with | true => rfl | false =>
      rw [show tapeSymAt w h = .leftEnd by rw [← hts, (readCirc_eq_none_iff w hc).mpr hz]; rfl] at hd
      rcases hdl with rfl | rfl <;> [rw [(M.validLeft q _ q').1] at hd; rw [(M.validLeft q _ q').2] at hd] <;> cases hd
  have hmv_step : ∀ (isR : Bool) (h1 : Fin (w.length + 1)), P.Run w ⟨if isR then .mvR q' po else .mvL q' po, peb, h1⟩
        ⟨.act q' (if isR then (readCirc w h1).isNone else false) po, peb, h1⟩ [] := fun isR h1 =>
    .single (t := (⟨if isR then .mvR q' po else .mvL q' po, readCirc w h1, .tt, .nop, [],
        .act q' (if isR then (readCirc w h1).isNone else false) po⟩ : PebTrans (Pebble2OneState Q) α Unit 1))
      ⟨by simp only [P, pebble2FAToOnePT, mem_append, mem_flatMap]
          exact Or.inr ⟨q', hQ q', Or.inl (Or.inr ⟨po, mem_po po, readCirc w h1, mem_syms hAlpha _, by cases isR <;>
            simp⟩)⟩,
        rfl, rfl, by simp [enabledAt, hlen, sat, enabled], by cases isR <;> rfl⟩
  cases d with
  | stay =>
      simp only [applyPebbleMove, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [heh, hep]
      exact .single (by simpa [p2oDst, p2oOp, applyFin, moveHead, show P.dir (.act q' ar po) = .stay from rfl] using
        hstep1)
  | right =>
      have harF := hR_ar (Or.inl rfl); subst harF
      have hsr := (p2o_step_mv (p := p)).1 (c2z_step_right hc); rw [hdecH, hm] at hsr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsr.symm); set h1 := moveHead .right hc
      rw [c2zEncode_decode h1 (decide (h1.val = 0)) of_decide_eq_true, hep, ← c2z_isNone_eq w h1]
      exact .step (by simpa [p2oDst, p2oOp, applyFin, h1, show P.dir (.mvR q' po) = .right from rfl] using hstep1)
        (hmv_step true h1)
  | left =>
      have hsl := (p2o_step_mv (p := p)).2.1 (c2z_step_left hc ar har0 (hL_ne (Or.inl rfl))); rw [hdecH, hm] at hsl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsl.symm); set h1 := moveHead .left hc
      rw [c2zEncode_decode h1 false (fun h => nomatch h), hep]
      exact .step (by simpa [p2oDst, p2oOp, applyFin, h1, show P.dir (.mvL q' po) = .left from rfl] using hstep1)
        (hmv_step false h1)
  | rightPeb =>
      have heqp : h = p := by by_contra hne; rw [decide_eq_false hne, (M.validNoPeb q _ q').2] at hd; cases hd
      have harF := hR_ar (Or.inr rfl); subst harF
      have hsr := p2o_step_mv.2.2.1 (c2z_step_right hc) (hdecH.trans heqp); rw [hdecH, hm] at hsr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsr.symm)
      exact .step (by simpa [p2oDst, hpebE (Or.inl rfl) heqp, show P.dir (.carryR q') = .right from rfl] using hstep1)
        (hcarry_finish true (moveHead .right hc))
  | leftPeb =>
      have heqp : h = p := by by_contra hne; rw [decide_eq_false hne, (M.validNoPeb q _ q').1] at hd; cases hd
      have hsl := p2o_step_mv.2.2.2 (c2z_step_left hc ar har0 (hL_ne (Or.inr rfl))) (hdecH.trans heqp)
      rw [hdecH, hm] at hsl; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsl.symm)
      exact .step (by simpa [p2oDst, hpebE (Or.inr rfl) heqp, show P.dir (.carryL q') = .left from rfl] using hstep1)
        (hcarry_finish false (moveHead .left hc))
/-- Exact language preservation for `pebble2FAToOnePT`:
`(w, v) ∈ (pebble2FAToOnePT qList alphaList M).rel ↔ M.Accepts w ∧ v = []`. -/
theorem pebble2FAToOnePT_rel {Q α : Type} (qList : List Q) (hQ : ∀ q : Q, q ∈ qList) (alphaList : List α)
    (hAlpha : ∀ a : α, a ∈ alphaList) (M : Pebble2FA Q α) :
    (pebble2FAToOnePT qList alphaList M).rel = { p : List α × List Unit | M.Accepts p.1 ∧ p.2 = [] } := by
  ext ⟨w, v⟩; simp only [Set.mem_ofPred_eq, PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]; constructor
  · exact p2o_rel_fwd qList alphaList M w v
  · rintro ⟨⟨qF, hF, pF, hreach, haccF⟩, rfl⟩; obtain ⟨t, hri⟩ := (Pebble2FA.reach_iff_exists_reachIn M w _ _).mp hreach
    have hsim : ∀ {k} {c cF : Pebble2FA.Cfg Q (w.length + 2)}, M.ReachIn w k c cF → M.accept cF.1 = true →
      (pebble2FAToOnePT qList alphaList M).Run w ⟨.act c.1 (c2zEncodeHead c.2.1).2 (p2oEncodePeb c.2.2).1, (p2oEncodePeb
      c.2.2).2, (c2zEncodeHead c.2.1).1⟩ ((pebble2FAToOnePT qList alphaList M).acceptCfg w) [] := by
      intro k c cF hR hacc; induction hR with
      | zero c => exact p2o_sweep_exit qList hQ alphaList hAlpha M w c.1 c.2.1 c.2.2 hacc
      | @step k c₁ c₂ _ hst _ ih => rcases c₁ with ⟨q, h, p⟩; rcases c₂ with ⟨q', h', p'⟩; cases ha : M.accept q with
          | false => exact (p2o_step_sim qList hQ alphaList hAlpha M w ha hst).append (ih hacc)
          | true => exact p2o_sweep_exit qList hQ alphaList hAlpha M w q h p ha
    have hd0 : (pebble2FAToOnePT qList alphaList M).dir (.act M.start false (some false)) = .stay := rfl
    exact .step (t := ⟨.init, none, .tt, .nop, [], .act M.start false (some false)⟩) ⟨by simp [pebble2FAToOnePT], rfl,
      readCirc_zero w, rfl, by simp [PebTransducer.initCfg, Pebble2FA.initCfg, c2zEncodeHead, p2oEncodePeb, applyFin,
      hd0, moveHead]⟩ (hsim hri haccF)
end Sec4

/-! ## Section 5: Unified Theorem Exports & Pure Kernel `decide` Witnesses -/
section Sec5
/-- Unified export summary of the `DartoisGG25` formalization across core `0`-pebble equivalence,
equality-test elimination (`Theorem 4.1`), reversible composition (`Theorem 4.6`), Section 5
decompositions (`Lemmas 5.2–5.4`), and `GI09PebbleTwoWayCore` bridges. -/
theorem dartoisGG25_atlas_summary {Q α Γ : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α] (alphaList : List α) (k :
    ℕ) (hk : 0 < k) (T : PebTransducer Q α Γ k) (hCan : T.IsCanonicalEndpoints) (hRev : T.IsReversible) :
    ((PebTransducer.revPT T).IsReversible ∧ ∀ u v, (u, v) ∈ (PebTransducer.revPT T).rel ↔ (u, v.reverse) ∈ T.rel) ∧
    ((basicSim k T).IsBasic ∧ (basicSim k T).IsReversible ∧ (basicSim k T).rel = T.rel ∧ Fintype.card (Q × EqMat k) =
    Fintype.card Q * 2 ^ (k * k)) ∧ ((configsKPT k hk alphaList).IsBasic ∧ (configsKPT k hk alphaList).IsReversible ∧
    Fintype.card (ConfigsKState k) = 5 * k + 3) ∧ ((eqEnrichPT k alphaList).IsBasic ∧ (eqEnrichPT k
    alphaList).IsReversible ∧ Fintype.card (EqEnrichState k) = 4 * 2 ^ (k * k) + 3) ∧ ((simZeroPT (Finset.univ.toList)
    alphaList T).IsBasic ∧ (simZeroPT (Finset.univ.toList) alphaList T).IsDet ∧ Fintype.card (SimZeroState Q k) = 3 *
    Fintype.card Q * (k + 1) + 2) :=
  ⟨⟨PebTransducer.revPT_isReversible hRev, PebTransducer.revPT_rel T hCan.1 hCan.2.1⟩,
   ⟨basicSim_isBasic k T, basicSim_isReversible hRev, basicSim_rel k T, card_state_prod_eqMat Q k⟩,
   ⟨configsKPT_isBasic k hk alphaList, configsKPT_isReversible k hk alphaList, card_configsKState k⟩,
   ⟨eqEnrichPT_isBasic k alphaList, eqEnrichPT_isReversible k alphaList, card_eqEnrichState k⟩,
   ⟨simZeroPT_isBasic _ alphaList, simZeroPT_isDet _ alphaList hCan hRev.1, card_simZeroState Q k⟩⟩
/-- Unified bridge and composition export tying `Theorem 4.6`, `unrepairedLiftBPT` reverse-determinism
failure, and `GI09PebbleTwoWayCore` automaton embeddings together. -/
theorem dartoisGG25_composition_and_bridges {Q₁ Q₂ : Type} (q₁List : List Q₁) (hQ₁ : ∀ q : Q₁, q ∈ q₁List) (q₂List :
    List Q₂) (hQ₂ : ∀ q : Q₂, q ∈ q₂List) {α : Type} (alphaList : List α) (hAlpha : ∀ a : α, a ∈ alphaList) (A :
    PNP.GI09PebbleTwoWayCore.Classical2FA Q₁ α) (hDetA : A.IsDet) (M : PNP.GI09PebbleTwoWayCore.Pebble2FA Q₂ α) (hDetM :
    M.IsDet) : ((classical2FAToZeroPT q₁List alphaList A).IsDet ∧ (classical2FAToZeroPT q₁List alphaList A).rel =
      { p : List α × List Unit | A.Accepts p.1 ∧ p.2 = [] }) ∧ ((pebble2FAToOnePT q₂List alphaList M).IsDet ∧
      (pebble2FAToOnePT q₂List alphaList M).rel = { p : List α × List Unit | M.Accepts p.1 ∧ p.2 = [] }) ∧
      (unrepairedLiftBPT.IsDet ∧ ¬ unrepairedLiftBPT.IsRevDet) :=
  ⟨⟨classical2FAToZeroPT_isDet q₁List alphaList hDetA, classical2FAToZeroPT_rel q₁List hQ₁ alphaList hAlpha A⟩,
   ⟨pebble2FAToOnePT_isDet q₂List alphaList hDetM, pebble2FAToOnePT_rel q₂List hQ₂ alphaList hAlpha M⟩,
   ⟨unrepairedLiftBPT_isDet, unrepairedLiftBPT_reachable_not_isRevDet.2.2.2.2.2⟩⟩
/-- Concrete reversible identity `0`-pebble transducer over `Bool` used for reversal witness checks. -/
def idZeroBoolPT : PebTransducer (Fin 3) Bool Bool 0 where
  dir | 0 => .stay | 1 => .right | 2 => .stay; start := 0; accept := 2; trans := [⟨0, none, .tt, .nop, [], 1⟩,
    ⟨1, some false, .tt, .nop, [false], 1⟩, ⟨1, some true, .tt, .nop, [true], 1⟩, ⟨1, none, .tt, .nop, [], 2⟩]
/-- Concrete `2`-pebble transducer exercising an explicit `.pebEq 0 1` equality test for the `basicSim` witness. -/
def eqPairBoolPT : PebTransducer (Fin 5) Bool Bool 2 where
  dir | 0 => .stay | 1 => .stay | 2 => .right | 3 => .stay | 4 => .stay; start := 0; accept := 4
  trans := [⟨0, none, .tt, .drop 0, [], 1⟩, ⟨1, none, .tt, .drop 1, [], 2⟩, ⟨2, some false, .pebEq 0 1, .nop, [true],
    2⟩, ⟨2, none, .pebEq 0 1, .lift 1, [], 3⟩, ⟨3, none, .headEq 0, .lift 0, [], 4⟩]
/-- Kernel `decide` witness 1: Bell-number prefix-sum equivalence-matrix counts `validEquivMatCount`
exceed `2^k` at `k = 4` (`24 > 16`). -/
theorem witness_validEquivMatCount :
    [0, 1, 2, 3, 4, 5].map validEquivMatCount = [1, 2, 4, 9, 24, 76] ∧ validEquivMatCount 4 > 2 ^ 4 := by decide
/-- Kernel `decide` witness 2: `PebOp.transformTest` refutes naive post-`drop` substitution of
`headEq 0` on `peb = [5]`, `h = 5`. -/
theorem witness_drop_transformTest_falsifier :
    ((PebOp.drop (⟨0, by decide⟩ : Fin 1)).transformTest (.headEq ⟨0, by decide⟩)).sat [5] 5 = false ∧
      (PebTest.headEq (⟨0, by decide⟩ : Fin 1)).sat [5] 5 = true := by decide
/-- Kernel `decide` witness 3: unreachable-matrix reverse-enablement gap between `basicSim 3` and
the underlying `3-PT=` at `peb' = [5, 7]`, `h' = 9`. -/
theorem witness_sameCfg_revEnabled_diff :
    let t : PebTrans (Fin 2) Unit Unit 3 :=
      { src := 0, sym := none, test := .pebEq ⟨0, by decide⟩ ⟨1, by decide⟩, op := .nop, out := [], dst := 1 }
    let t' : PebTrans (Fin 2 × EqMat 3) Unit Unit 3 :=
      { src := (0, phi1 3 [5, 5]), sym := none, test := headGuard (fun _ => false), op := .nop, out := [],
        dst := (1, phi1 3 [5, 5]) }
    revEnabledAt [5, 7] 9 t' = true ∧ revEnabledAt [5, 7] 9 t = false := by decide
/-- Kernel `decide` witness 4: `revPT idZeroBoolPT` reverses the output on `[true, false, false]` to
`[false, false, true]` while `idZeroBoolPT` preserves it. -/
theorem witness_revPT_reversal : idZeroBoolPT.runDetBounded [true, false, false] 10 (idZeroBoolPT.initCfg
    [true, false, false]) [] = some [true, false, false] ∧ (PebTransducer.revPT idZeroBoolPT).runDetBounded
    [true, false, false] 10 ((PebTransducer.revPT idZeroBoolPT).initCfg [true, false, false]) [] =
    some [false, false, true] := by decide
/-- Kernel `decide` witness 5: `basicSim 2 eqPairBoolPT` eliminates `.pebEq 0 1` while matching
`eqPairBoolPT` on `[false]` (`some [true]`). -/
theorem witness_basicSim_exec : eqPairBoolPT.runDetBounded [false] 12 (eqPairBoolPT.initCfg [false]) [] = some [true] ∧
    (basicSim 2 eqPairBoolPT).runDetBounded [false] 12 ((basicSim 2 eqPairBoolPT).initCfg [false]) [] =
      some [true] := by decide
/-- Kernel `decide` witness 6: `unrepairedLiftBPT` exhibits a concrete reverse-determinism clash
between `tLift` and `tLoop` at `peb' = []`, `h' = 1`. -/
theorem witness_liftB_nc :
    let tLift : PebTrans (Fin 4) Bool Unit 1 := ⟨2, some false, .headEq 0, .lift 0, [], 2⟩
    let tLoop : PebTrans (Fin 4) Bool Unit 1 := ⟨2, some false, .not (.headEq 0), .nop, [], 2⟩
    revEnabledAt [] 1 tLift = true ∧ revEnabledAt [] 1 tLoop = true ∧ tLift ≠ tLoop := by decide
/-- Kernel `decide` witness 7: end-to-end execution of `squaringPT`, `iterRevPT`, and the Section 5
three-stage decomposition (`configsKPT 1` -> `eqEnrichPT 1` -> `simZeroPT`) reproducing
`squaringPT [false]` on `[false]`. -/
theorem witness_sec5_exec :
    let sq := squaringPT [false, true]; let ir := iterRevPT [false, true]
    let ck := configsKPT 1 (by decide) [false]; let eq := eqEnrichPT 1 [false]
    let s0 := simZeroPT (List.finRange 6) [false] (squaringPT [false])
    sq.runDetBounded [false, true] 30 (sq.initCfg [false, true]) [] = some [.inl false, .inr false, .inr true,
      .inl true, .inr false, .inr true] ∧ ir.runDetBounded [some false, some true, none, some true, some false] 40
      (ir.initCfg [some false, some true, none, some true, some false]) [] = some [some true, some false, none,
      some false, some true] ∧ ((ck.runDetBounded [false] 30 (ck.initCfg [false]) []).bind fun u1 =>
      (eq.runDetBounded u1 40 (eq.initCfg u1) []).bind fun u2 =>
        s0.runDetBounded u2 60 (s0.initCfg u2) []) = some [.inl false, .inr false] := by decide
end Sec5

end PNP.ReversiblePebbleTransducerAtlas
