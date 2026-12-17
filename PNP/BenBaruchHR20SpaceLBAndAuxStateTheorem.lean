/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import PNP.BenBaruchHR20RecoverableModelCore
import PNP.BenBaruchHR20SpaceLBTheorem
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Auxiliary-State Necessity, Doubly-Perturbing Classification, and Max-Register (BBHR 2020, Sec. 5)

Formalizes the auxiliary-state impossibility theorem, doubly-perturbing object classification,
and auxiliary-state-free detectable Max-Register separation from:
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).

Also re-exports `Theorem 1` (`cas_detectable_space_lb`, `smallDomainCASImpl`,
`cas_small_domain_guard`) from `PNP.BenBaruchHR20SpaceLBTheorem`.

## Contents

1. **External Auxiliary-State Necessity (`Theorem 2`, Section 5):**
   - `auxState_necessary_of_doublyPerturbing`: any weak obstruction-free implementation of a
     doubly-perturbing object using neither external NVM initialization nor extra invocation
     arguments (`UsesNoAuxState`) cannot be durably linearizable and detectable.
2. **Doubly-Perturbing Classification & Counter Sharpness (`Lemmas 3–8`):**
   - Positive `DoublyPerturbing` witnesses for `rwAbsObj` (`Lemma 3`),
     `boundedCounterAbsObj maxVal` with `2 ≤ maxVal` (`Lemma 5`), `casAbsObj` (`Lemma 6`),
     `faaAbsObj` (`Lemma 7`), and `queueAbsObj` (`Lemma 8`).
   - Impossibility proofs for `maxRegAbsObj` (`Lemma 4`) and `boundedCounterAbsObj maxVal`
     with `maxVal ≤ 1` (`{0, 1}` counter sharpness, `[BBHR20-E4]`).

For the auxiliary-state-free detectable Max-Register implementation (`Algorithm 3`,
`alg3MaxReg`), see `PNP.BenBaruchHR20MaxRegisterTheorem`.
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20SpaceLBAndAuxStateTheorem

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.BenBaruchHR20SpaceLBTheorem
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

export PNP.BenBaruchHR20SpaceLBTheorem
  (NoSharedOnInvoke cas_detectable_space_lb smallDomainCASImpl cas_small_domain_guard)

/-! ## Section 2: External Auxiliary-State Necessity (`Theorem 2`) -/

section Theorem2AuxState

/-- A strictly increasing function on `[0, M)` into `[0, M)` is the identity. -/
private theorem strictMono_fin_self {M : ℕ} (f : ℕ → ℕ)
    (hlt : ∀ i < M, f i < M) (hmono : ∀ i j, i < j → j < M → f i < f j) :
    ∀ i < M, f i = i := by
  have hge : ∀ i < M, i ≤ f i := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i' ih =>
        have hlt1 : f i' < f (i' + 1) := hmono i' (i' + 1) (Nat.lt_succ_self _) hi
        have := ih (Nat.lt_of_succ_lt hi)
        omega
  have hstep : ∀ k i, i + k < M → f i + k ≤ f (i + k) := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k' ih =>
        intro i hi
        have hlt1 : f (i + k') < f (i + (k' + 1)) :=
          hmono (i + k') (i + (k' + 1)) (Nat.lt_succ_self _) hi
        have := ih i (by omega)
        omega
  intro i hi
  have h1 := hge i hi
  have h2 := hstep (M - 1 - i) i (by omega)
  have h3 := hlt (M - 1) (by omega)
  have heq : i + (M - 1 - i) = M - 1 := by omega
  rw [heq] at h2
  omega

/-- Extract exact sequential linearization order `L = List.range hist.length` whenever all
entries succeed with non-overlapping `[invTime, endTime]` intervals. -/
private theorem validLin_eq_range_of_nonoverlap {O : AbsObj}
    {hist : List (OpHistEntry O.Op O.Resp)} {L : List ℕ} (hL : ValidLin O hist L)
    (hdone : ∀ i (hi : i < hist.length),
      ∃ resp et, hist[i].outcome = some (.ok resp) ∧ hist[i].endTime = some et)
    (hseq : ∀ i j (hi : i < hist.length) (hj : j < hist.length), i < j →
      ∀ et, hist[i].endTime = some et → et ≤ hist[j].invTime) :
    L = List.range hist.length := by
  have hmem : ∀ i (hi : i < hist.length),
      ∃ (a : ℕ) (ha : a < L.length), L[a]'ha = i := by
    intro i hi
    rcases hdone i hi with ⟨resp, _, hout, _⟩
    have hm := hL.2.2.1 ⟨i, hi⟩
    erw [hout] at hm; dsimp only at hm
    exact List.mem_iff_getElem.1 (mem_of_mem_seqEval hm)
  choose idx hidx_lt hidx_eq using hmem
  have hmono : ∀ i j (hi : i < hist.length) (hj : j < hist.length),
      i < j → idx i hi < idx j hj := by
    intro i j hi hj hij
    rcases hdone i hi with ⟨_, et, _, het⟩
    have hinv := hseq i j hi hj hij et het
    have hne : L[idx j hj]'(hidx_lt j hj) ≠ L[idx i hi]'(hidx_lt i hi) := by
      rw [hidx_eq j hj, hidx_eq i hi]; omega
    exact validLin_precedes hL (hidx_lt j hj) (hidx_lt i hi)
      (by rw [hidx_eq j hj]; exact hj) (by rw [hidx_eq i hi]; exact hi)
      (by simpa [hidx_eq i hi] using het) (by simpa [hidx_eq j hj] using hinv) hne
  have hlen_le : hist.length ≤ L.length := by
    have hsub : ∀ i ∈ List.range hist.length, i ∈ L := fun i hi => by
      have hhi : i < hist.length := List.mem_range.1 hi
      rw [← hidx_eq i hhi]
      exact List.getElem_mem (hidx_lt i hhi)
    have hnd : (List.range hist.length).Nodup := List.nodup_range
    have hle := nodup_length_le_of_subset hnd hsub
    simpa [List.length_range] using hle
  have hlen_ge : L.length ≤ hist.length := by
    have hsub : ∀ x ∈ L, x ∈ List.range hist.length := fun x hx =>
      List.mem_range.2 (hL.2.1 x hx)
    have hle := nodup_length_le_of_subset hL.1 hsub
    simpa [List.length_range] using hle
  have hlen : L.length = hist.length := le_antisymm hlen_ge hlen_le
  let f : ℕ → ℕ := fun i => if hi : i < hist.length then idx i hi else 0
  have hf_lt : ∀ i < hist.length, f i < hist.length := fun i hi => by
    dsimp only [f]; split_ifs
    rw [← hlen]; exact hidx_lt i hi
  have hf_mono : ∀ i j, i < j → j < hist.length → f i < f j := fun i j hij hj => by
    have hi : i < hist.length := Nat.lt_trans hij hj
    dsimp only [f]; split_ifs
    exact hmono i j hi hj hij
  have hf_id := strictMono_fin_self f hf_lt hf_mono
  refine List.ext_getElem (by rw [hlen, List.length_range]) (fun a ha1 _ => ?_)
  have ha_len : a < hist.length := by rw [← hlen]; exact ha1
  have hfa : f a = a := hf_id a ha_len
  dsimp only [f] at hfa; split_ifs at hfa
  calc L[a] = L[idx a ha_len]'(hidx_lt a ha_len) := by simp only [hfa]
    _ = a := hidx_eq a ha_len
    _ = (List.range hist.length)[a] := by simp [List.getElem_range]

/-- Response extraction from `L = List.range hist.length` via `ValidLin`. -/
private theorem validLin_range_resp {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)}
    (hL : ValidLin O hist (List.range hist.length)) {i : ℕ} (hi : i < hist.length)
    {r : O.Resp} (hout : hist[i].outcome = some (.ok r)) :
    r = (O.step (O.fold O.init ((hist.map OpHistEntry.op).take i)) hist[i].op).2 := by
  have hm := hL.2.2.1 ⟨i, hi⟩
  erw [hout] at hm; dsimp only at hm
  have hsplit : List.range hist.length =
      List.range i ++ i :: List.range' (i + 1) (hist.length - i - 1) := by
    refine List.ext_getElem (by simp; omega) (fun a ha1 _ => ?_)
    have ha_len : a < hist.length := by simpa using ha1
    rw [List.getElem_range]
    by_cases hlt : a < i
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
    · by_cases heq : a = i
      · subst heq
        rw [List.getElem_append_right (by simp)]
        simp [List.length_range]
      · have hpos : 0 < a - i := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨d, hd⟩
        rw [List.getElem_append_right (by simp; omega)]
        simp [List.length_range, hd, List.getElem_range']; omega
  have hnd : (List.range i ++ i :: List.range' (i + 1) (hist.length - i - 1)).Nodup := by
    rw [← hsplit]; exact hL.1
  let getOp : ℕ → O.Op := fun j => match hist[j]? with | some e => e.op | none => hist[i].op
  change (i, r) ∈ seqEval getOp O.init (List.range hist.length) at hm
  rw [hsplit] at hm
  have hres := mem_seqEval_split hnd hm
  have hmap : List.map getOp (List.range i) = (hist.map OpHistEntry.op).take i := by
    refine List.ext_getElem (by simp [Nat.min_eq_left (Nat.le_of_lt hi)]) (fun a ha1 _ => ?_)
    have hai : a < i := by simpa using ha1
    have ha_len : a < hist.length := Nat.lt_trans hai hi
    simp [getOp, List.getElem_take, List.getElem?_eq_getElem ha_len]
  have hget_i : getOp i = hist[i].op := by simp [getOp, List.getElem?_eq_getElem hi]
  rw [hmap, hget_i] at hres
  exact hres

/-- A `.step p` transition ending in `status p = .idle` from `.running` must be `.ret`, so it
leaves `shared`, all `priv`, all `r ≠ p`, and `hist.length` intact while setting `status p = .idle`. -/
private theorem solo_ret_step_preserves {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    {st st' : ExecState A} {p : Fin N} {op : O.Op} {arg : A.Arg} {id : ℕ} {pc : A.PC}
    (hrun : st.cfg.status p = .running op arg id pc)
    (hev : execEvent A st (.step p) = some st')
    (hidle : st'.cfg.status p = .idle) :
    st'.cfg.shared = st.cfg.shared ∧
    st'.cfg.priv = st.cfg.priv ∧
    (∀ r : Fin N, r ≠ p → st'.cfg.localVar r = st.cfg.localVar r ∧ st'.cfg.status r = st.cfg.status r) ∧
    st'.hist.length = st.hist.length ∧
    (∀ (i : ℕ), i ≠ id → st'.hist[i]? = st.hist[i]?) := by
  simp only [execEvent, hrun, Option.some.injEq] at hev
  cases hact : A.opStep p op arg pc (st.cfg.localVar p) with
  | shared fn =>
      rcases hfn : fn st.cfg.shared (st.cfg.localVar p) with ⟨sh', loc', pc'⟩
      rw [hact, applyStepAction, hfn] at hev; dsimp only at hev; subst hev
      simp [Function.update_self] at hidle
  | priv fn =>
      rcases hfn : fn (st.cfg.priv p) (st.cfg.localVar p) with ⟨pv', loc', pc'⟩
      rw [hact, applyStepAction, hfn] at hev; dsimp only at hev; subst hev
      simp [Function.update_self] at hidle
  | localStep fn =>
      rcases hfn : fn (st.cfg.localVar p) with ⟨loc', pc'⟩
      rw [hact, applyStepAction, hfn] at hev; dsimp only at hev; subst hev
      simp [Function.update_self] at hidle
  | ret res =>
      rw [hact, applyStepAction] at hev; subst hev
      refine ⟨rfl, rfl, fun r hrp => by simp [Function.update_of_ne hrp], ?_, ?_⟩
      · cases st.hist[id]? <;> simp
      · intro i hid
        cases he : st.hist[id]? with
        | none => rfl
        | some e =>
            have hne : id ≠ i := Ne.symm hid
            simp [List.getElem?_set_ne hne]

/-- Execute a sequential history `H` from an all-`.idle` state using `WeakObstructionFree`,
producing non-overlapping completed entries in `st'.hist`. -/
private theorem runSeqHist_from {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    (hwof : WeakObstructionFree A) (arg₀ : A.Arg)
    (H : SeqHist N O) {st₀ : ExecState A}
    (hr₀ : Reachable A st₀) (hidle₀ : ∀ r : Fin N, st₀.cfg.status r = .idle) :
    ∃ st' : ExecState A,
      Reachable A st' ∧
      (∀ r : Fin N, st'.cfg.status r = .idle) ∧
      st'.hist.length = st₀.hist.length + H.length ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), st₀.hist[i]? = some e → st'.hist[i]? = some e) ∧
      st₀.time ≤ st'.time ∧
      (∀ j (hj : j < H.length), ∃ (resp : O.Resp) (et : ℕ) (e : OpHistEntry O.Op O.Resp),
        st'.hist[st₀.hist.length + j]? = some e ∧
        e.proc = H[j].1.1 ∧ e.op = H[j].2 ∧ e.outcome = some (.ok resp) ∧ e.endTime = some et ∧
        st₀.time ≤ e.invTime ∧ e.invTime < et ∧ et ≤ st'.time) ∧
      (∀ j₁ j₂ (_h1 : j₁ < H.length) (_h2 : j₂ < H.length), j₁ < j₂ →
        ∀ e₁ e₂ : OpHistEntry O.Op O.Resp,
          st'.hist[st₀.hist.length + j₁]? = some e₁ →
          st'.hist[st₀.hist.length + j₂]? = some e₂ →
          ∀ et₁, e₁.endTime = some et₁ → et₁ ≤ e₂.invTime) := by
  induction H generalizing st₀ with
  | nil =>
      exact ⟨st₀, hr₀, hidle₀, rfl, fun _ _ he => he, le_rfl,
        fun j hj => False.elim (Nat.not_lt_zero _ hj),
        fun j₁ _ h1 _ => False.elim (Nat.not_lt_zero _ h1)⟩
  | cons hd tl ih =>
      rcases hd with ⟨p, op⟩
      rcases (hwof st₀ hr₀ p (fun q _ => hidle₀ q)).1 (hidle₀ p) op arg₀ with
        ⟨k, _, st₁, hrun1, hidle1⟩
      have hr₁ : Reachable A st₁ := hr₀.extend hrun1
      have hidle1_all : ∀ r : Fin N, st₁.cfg.status r = .idle := fun r => by
        by_cases hrp : r = p
        · subst hrp; exact hidle1
        · rw [(solo_inv_frame hrun1 r hrp).2]; exact hidle₀ r
      rcases solo_inv_outcome_ok hr₀ hrun1 hidle1 with
        ⟨hlen1, hpre1, resp₀, et₀, hentry0, het0⟩
      have hm1 := runSched_hist_mono hr₀ hrun1
      have hwf0 := (hr₁.wellFormed.hist_valid st₀.hist.length (by omega)).2.2 et₀
      have het0_gt : st₀.time < et₀ := by
        have h_entry : st₁.hist[st₀.hist.length] =
            ⟨st₀.hist.length, p.1, op, st₀.time, some (.ok resp₀), some et₀⟩ :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hentry0)
        have hlt1 := (hwf0 (by rw [h_entry])).1
        have hinv0 : st₁.hist[st₀.hist.length].invTime = st₀.time := by
          rw [h_entry]
        omega
      rcases ih hr₁ hidle1_all with
        ⟨st', hr', hidle', hlen', hpre', htime', hitems', horder'⟩
      refine ⟨st', hr', hidle', by simp [hlen', hlen1]; omega, ?_, le_trans hm1.1 htime', ?_, ?_⟩
      · intro i e he; exact hpre' i e (hpre1 i e he)
      · intro j hj
        cases j with
        | zero =>
            refine ⟨resp₀, et₀, _, hpre' _ _ hentry0, rfl, rfl, rfl, rfl, le_rfl,
              het0_gt, le_trans het0 htime'⟩
        | succ j' =>
            rcases hitems' j' (Nat.lt_of_succ_lt_succ hj) with
              ⟨r', et', e', he', hpr, hop, hout, hend, hinv_ge, hlt_et, het_le⟩
            have he'' : st'.hist[st₀.hist.length + (j' + 1)]? = some e' := by
              convert he' using 2; omega
            exact ⟨r', et', e', he'', hpr, hop, hout, hend, le_trans hm1.1 hinv_ge, hlt_et, het_le⟩
      · intro j₁ j₂ h1 h2 hij e₁ e₂ he₁ he₂ et₁ het₁
        cases j₁ with
        | zero =>
            cases j₂ with
            | zero => omega
            | succ j₂' =>
                have he₁' := hpre' _ _ hentry0
                rw [Nat.add_zero] at he₁
                rw [he₁] at he₁'
                have heq₁ := Option.some.inj he₁'
                rw [heq₁] at het₁; cases het₁
                rcases hitems' j₂' (Nat.lt_of_succ_lt_succ h2) with
                  ⟨_, _, e₂', he₂', _, _, _, _, hinv_ge, _, _⟩
                have he₂'' : st'.hist[st₀.hist.length + (j₂' + 1)]? = some e₂' := by
                  convert he₂' using 2; omega
                rw [he₂] at he₂''
                have heq₂ := Option.some.inj he₂''
                rw [heq₂]; exact le_trans het0 hinv_ge
        | succ j₁' =>
            cases j₂ with
            | zero => omega
            | succ j₂' =>
                have h1' : j₁' < tl.length := Nat.lt_of_succ_lt_succ h1
                have h2' : j₂' < tl.length := Nat.lt_of_succ_lt_succ h2
                have he₁' : st'.hist[st₁.hist.length + j₁']? = some e₁ := by
                  convert he₁ using 2; omega
                have he₂' : st'.hist[st₁.hist.length + j₂']? = some e₂ := by
                  convert he₂ using 2; omega
                exact horder' j₁' j₂' h1' h2' (Nat.lt_of_succ_lt_succ hij) e₁ e₂ he₁' he₂' et₁ het₁

/-- Execute a `p`-avoiding sequential history `H` in parallel from two configurations `D₀` and
`E₀` that are `IndistOn` on `fun r => r ≠ p`, keeping all `r ≠ p` outcomes identical. -/
private theorem runSeqHist_paired {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    (hwof : WeakObstructionFree A) (arg₀ : A.Arg) (p : Fin N)
    (H : SeqHist N O) (hnoP : ∀ e ∈ H, e.1 ≠ p)
    {D₀ E₀ : ExecState A} (hrD₀ : Reachable A D₀) (hrE₀ : Reachable A E₀)
    (hind₀ : IndistOn D₀.cfg E₀.cfg (fun r => r ≠ p))
    (hidleD₀ : ∀ r : Fin N, r ≠ p → D₀.cfg.status r = .idle)
    (hidleE₀ : ∀ r : Fin N, E₀.cfg.status r = .idle) :
    ∃ D₁ E₁ : ExecState A,
      Reachable A D₁ ∧ Reachable A E₁ ∧
      IndistOn D₁.cfg E₁.cfg (fun r => r ≠ p) ∧
      D₁.cfg.priv p = D₀.cfg.priv p ∧ E₁.cfg.priv p = E₀.cfg.priv p ∧
      D₁.cfg.status p = D₀.cfg.status p ∧
      (∀ r : Fin N, r ≠ p → D₁.cfg.status r = .idle) ∧
      (∀ r : Fin N, E₁.cfg.status r = .idle) ∧
      D₁.hist.length = D₀.hist.length + H.length ∧
      E₁.hist.length = E₀.hist.length + H.length ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), D₀.hist[i]? = some e → D₁.hist[i]? = some e) ∧
      (∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp), E₀.hist[i]? = some e → E₁.hist[i]? = some e) ∧
      D₀.time ≤ D₁.time ∧ E₀.time ≤ E₁.time ∧
      (∀ j (hj : j < H.length), ∃ (resp : O.Resp) (etD etE : ℕ) (eD eE : OpHistEntry O.Op O.Resp),
        D₁.hist[D₀.hist.length + j]? = some eD ∧
        E₁.hist[E₀.hist.length + j]? = some eE ∧
        eD.op = H[j].2 ∧ eE.op = H[j].2 ∧
        eD.outcome = some (.ok resp) ∧ eE.outcome = some (.ok resp) ∧
        eD.endTime = some etD ∧ eE.endTime = some etE ∧
        D₀.time ≤ eD.invTime ∧ eD.invTime < etD ∧ etD ≤ D₁.time ∧
        E₀.time ≤ eE.invTime ∧ eE.invTime < etE ∧ etE ≤ E₁.time) ∧
      (∀ j₁ j₂ (_h1 : j₁ < H.length) (_h2 : j₂ < H.length), j₁ < j₂ →
        ∀ eD₁ eD₂ eE₁ eE₂ : OpHistEntry O.Op O.Resp,
          D₁.hist[D₀.hist.length + j₁]? = some eD₁ →
          D₁.hist[D₀.hist.length + j₂]? = some eD₂ →
          E₁.hist[E₀.hist.length + j₁]? = some eE₁ →
          E₁.hist[E₀.hist.length + j₂]? = some eE₂ →
          ∀ etD etE, eD₁.endTime = some etD → eE₁.endTime = some etE →
            etD ≤ eD₂.invTime ∧ etE ≤ eE₂.invTime) := by
  induction H generalizing D₀ E₀ with
  | nil =>
      exact ⟨D₀, E₀, hrD₀, hrE₀, hind₀, rfl, rfl, rfl, hidleD₀, hidleE₀, rfl, rfl,
        fun _ _ he => he, fun _ _ he => he, le_rfl, le_rfl,
        fun j hj => False.elim (Nat.not_lt_zero _ hj),
        fun j₁ _ h1 _ => False.elim (Nat.not_lt_zero _ h1)⟩
  | cons hd tl ih =>
      rcases hd with ⟨q, op⟩
      have hqp : q ≠ p := hnoP (q, op) (List.mem_cons_self)
      rcases (hwof E₀ hrE₀ q (fun r _ => hidleE₀ r)).1 (hidleE₀ q) op arg₀ with
        ⟨k, _, E_m, hrunE, hidleEm⟩
      let s_q := SchedEvent.inv q op arg₀ :: List.replicate k (.step q)
      have honly : IsOnlyOn (fun r => r ≠ p) s_q := by
        intro ev hev
        simp only [s_q, List.mem_cons, List.mem_replicate] at hev
        rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨q, rfl, hqp⟩
      have hind₀_symm : IndistOn E₀.cfg D₀.cfg (fun r => r ≠ p) :=
        ⟨hind₀.1.symm, fun r hr =>
          ⟨(hind₀.2 r hr).1.symm, (hind₀.2 r hr).2.1.symm, (hind₀.2 r hr).2.2.symm⟩⟩
      rcases indistOn_runSched honly hind₀_symm hrunE with ⟨D_m, hrunD, hindm_rev, hfr_p⟩
      have hindm : IndistOn D_m.cfg E_m.cfg (fun r => r ≠ p) :=
        ⟨hindm_rev.1.symm, fun r hr =>
          ⟨(hindm_rev.2 r hr).1.symm, (hindm_rev.2 r hr).2.1.symm,
            (hindm_rev.2 r hr).2.2.symm⟩⟩
      have hrDm : Reachable A D_m := hrD₀.extend hrunD
      have hrEm : Reachable A E_m := hrE₀.extend hrunE
      have hidleDm_q : D_m.cfg.status q = .idle := by
        have hv := (hindm.2 q hqp).2.2
        cases h : D_m.cfg.status q <;> simp [hidleEm, h, ProcStatus.visible] at hv ⊢
      have hidleDm : ∀ r : Fin N, r ≠ p → D_m.cfg.status r = .idle := fun r hrp => by
        by_cases hrq : r = q
        · subst hrq; exact hidleDm_q
        · rw [(solo_inv_frame hrunD r hrq).2]; exact hidleD₀ r hrp
      have hidleEm_all : ∀ r : Fin N, E_m.cfg.status r = .idle := fun r => by
        by_cases hrq : r = q
        · subst hrq; exact hidleEm
        · rw [(solo_inv_frame hrunE r hrq).2]; exact hidleE₀ r
      have hp_fr := hfr_p p (fun hp => hp rfl)
      rcases solo_inv_outcome_ok hrD₀ hrunD hidleDm_q with
        ⟨hlenDm, hpreDm, respD, etD₀, hentryDm, hetDm⟩
      rcases solo_inv_outcome_ok hrE₀ hrunE hidleEm with
        ⟨hlenEm, hpreEm, respE, etE₀, hentryEm, hetEm⟩
      have hresp_eq : respD = respE := by
        have heq := indistOn_solo_inv_outcome (Q := fun r => r ≠ p) hqp op arg₀ k hind₀
          hrunD hrunE hidleDm_q
        rw [hentryDm, hentryEm, Option.bind_some, Option.bind_some] at heq
        injection heq with h1; injection h1
      subst hresp_eq
      have hmDm := runSched_hist_mono hrD₀ hrunD
      have hmEm := runSched_hist_mono hrE₀ hrunE
      have hetD_gt : D₀.time < etD₀ := by
        have h_entry : D_m.hist[D₀.hist.length] =
            ⟨D₀.hist.length, q.1, op, D₀.time, some (.ok respD), some etD₀⟩ :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hentryDm)
        have hlt := ((hrDm.wellFormed.hist_valid D₀.hist.length (by omega)).2.2 etD₀
          (by rw [h_entry])).1
        have hinv : D_m.hist[D₀.hist.length].invTime = D₀.time := by rw [h_entry]
        omega
      have hetE_gt : E₀.time < etE₀ := by
        have h_entry : E_m.hist[E₀.hist.length] =
            ⟨E₀.hist.length, q.1, op, E₀.time, some (.ok respD), some etE₀⟩ :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hentryEm)
        have hlt := ((hrEm.wellFormed.hist_valid E₀.hist.length (by omega)).2.2 etE₀
          (by rw [h_entry])).1
        have hinv : E_m.hist[E₀.hist.length].invTime = E₀.time := by rw [h_entry]
        omega
      rcases ih (fun e he => hnoP e (List.mem_cons_of_mem _ he)) hrDm hrEm hindm hidleDm
        hidleEm_all with
        ⟨D₁, E₁, hrD₁, hrE₁, hind₁, hDp_priv, hEp_priv, hp_stat, hidleD₁, hidleE₁,
          hlenD₁, hlenE₁, hpreD₁, hpreE₁, htD₁, htE₁, hitems₁, horder₁⟩
      refine ⟨D₁, E₁, hrD₁, hrE₁, hind₁, hDp_priv.trans hp_fr.2.1, hEp_priv.trans hp_fr.1,
        hp_stat.trans hp_fr.2.2.2.2.2,
        hidleD₁, hidleE₁, by simp [hlenD₁, hlenDm]; omega, by simp [hlenE₁, hlenEm]; omega,
        fun i e he => hpreD₁ i e (hpreDm i e he), fun i e he => hpreE₁ i e (hpreEm i e he),
        le_trans hmDm.1 htD₁, le_trans hmEm.1 htE₁, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
            refine ⟨respD, etD₀, etE₀, _, _, hpreD₁ _ _ hentryDm, hpreE₁ _ _ hentryEm,
              rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, hetD_gt, le_trans hetDm htD₁,
              le_rfl, hetE_gt, le_trans hetEm htE₁⟩
        | succ j' =>
            rcases hitems₁ j' (Nat.lt_of_succ_lt_succ hj) with
              ⟨r', etD', etE', eD', eE', heD', heE', hopD', hopE', houtD', houtE',
                hendD', hendE', hinvD', hltD', hetD', hinvE', hltE', hetE'⟩
            have heD'' : D₁.hist[D₀.hist.length + (j' + 1)]? = some eD' := by
              convert heD' using 2; omega
            have heE'' : E₁.hist[E₀.hist.length + (j' + 1)]? = some eE' := by
              convert heE' using 2; omega
            exact ⟨r', etD', etE', eD', eE', heD'', heE'', hopD', hopE', houtD', houtE',
              hendD', hendE', le_trans hmDm.1 hinvD', hltD', hetD',
              le_trans hmEm.1 hinvE', hltE', hetE'⟩
      · intro j₁ j₂ h1 h2 hij eD₁ eD₂ eE₁ eE₂ heD₁ heD₂ heE₁ heE₂ etD etE hetD hetE
        cases j₁ with
        | zero =>
            cases j₂ with
            | zero => omega
            | succ j₂' =>
                have heD₁' := hpreD₁ _ _ hentryDm
                have heE₁' := hpreE₁ _ _ hentryEm
                rw [Nat.add_zero] at heD₁ heE₁
                rw [heD₁] at heD₁'; have hqD₁ := Option.some.inj heD₁'
                rw [heE₁] at heE₁'; have hqE₁ := Option.some.inj heE₁'
                rw [hqD₁] at hetD; cases hetD
                rw [hqE₁] at hetE; cases hetE
                rcases hitems₁ j₂' (Nat.lt_of_succ_lt_succ h2) with
                  ⟨_, _, _, eD₂', eE₂', heD₂', heE₂', _, _, _, _, _, _,
                    hinvD₂, _, _, hinvE₂, _, _⟩
                have heD₂'' : D₁.hist[D₀.hist.length + (j₂' + 1)]? = some eD₂' := by
                  convert heD₂' using 2; omega
                have heE₂'' : E₁.hist[E₀.hist.length + (j₂' + 1)]? = some eE₂' := by
                  convert heE₂' using 2; omega
                rw [heD₂] at heD₂''; have hqD₂ := Option.some.inj heD₂''
                rw [heE₂] at heE₂''; have hqE₂ := Option.some.inj heE₂''
                rw [hqD₂, hqE₂]
                exact ⟨le_trans hetDm hinvD₂, le_trans hetEm hinvE₂⟩
        | succ j₁' =>
            cases j₂ with
            | zero => omega
            | succ j₂' =>
                have h1' : j₁' < tl.length := Nat.lt_of_succ_lt_succ h1
                have h2' : j₂' < tl.length := Nat.lt_of_succ_lt_succ h2
                have heD₁' : D₁.hist[D_m.hist.length + j₁']? = some eD₁ := by
                  convert heD₁ using 2; omega
                have heD₂' : D₁.hist[D_m.hist.length + j₂']? = some eD₂ := by
                  convert heD₂ using 2; omega
                have heE₁' : E₁.hist[E_m.hist.length + j₁']? = some eE₁ := by
                  convert heE₁ using 2; omega
                have heE₂' : E₁.hist[E_m.hist.length + j₂']? = some eE₂ := by
                  convert heE₂ using 2; omega
                exact horder₁ j₁' j₂' h1' h2' (Nat.lt_of_succ_lt_succ hij)
                  eD₁ eD₂ eE₁ eE₂ heD₁' heD₂' heE₁' heE₂' etD etE hetD hetE

/-- Shared contradiction helper: `q₁` at index `m + 1` cannot linearize directly after `0 .. m - 1`
without `m` (`p`'s `op_p`). -/
private theorem validLin_q1_immediately_after_pre {O : AbsObj}
    {hist : List (OpHistEntry O.Op O.Resp)} {L : List ℕ} (hL : ValidLin O hist L)
    {m : ℕ} (hm_lt : m + 1 < hist.length) (hm_L : m < L.length)
    (htake : L.take m = List.range m) (hLm : L[m] = m + 1)
    (hp_diff : ∀ resp₁, hist[m + 1].outcome = some (.ok resp₁) →
      resp₁ ≠ (O.step (O.fold O.init ((hist.map OpHistEntry.op).take m)) hist[m + 1].op).2)
    {resp₁ : O.Resp} (hout₁ : hist[m + 1].outcome = some (.ok resp₁)) : False := by
  have hsplit : L = List.range m ++ (m + 1) :: L.drop (m + 1) := by
    have hd := List.take_append_drop m L
    rw [htake, List.drop_eq_getElem_cons hm_L, hLm] at hd
    exact hd.symm
  have hnd : (List.range m ++ (m + 1) :: L.drop (m + 1)).Nodup := by
    rw [← hsplit]; exact hL.1
  let getOp : ℕ → O.Op := fun j => match hist[j]? with | some e => e.op | none => hist[m + 1].op
  have hm₁ := hL.2.2.1 ⟨m + 1, hm_lt⟩
  erw [hout₁] at hm₁; dsimp only at hm₁
  change (m + 1, resp₁) ∈ seqEval getOp O.init L at hm₁
  rw [hsplit] at hm₁
  have hres := mem_seqEval_split hnd hm₁
  have hmap : List.map getOp (List.range m) = (hist.map OpHistEntry.op).take m := by
    refine List.ext_getElem (by simp [Nat.min_eq_left (by omega : m ≤ hist.length)])
      (fun a ha1 _ => ?_)
    have ham : a < m := by simpa using ha1
    simp [getOp, List.getElem_take, List.getElem?_eq_getElem (by omega : a < hist.length)]
  have hget : getOp (m + 1) = hist[m + 1].op := by
    simp [getOp, List.getElem?_eq_getElem hm_lt]
  rw [hmap, hget] at hres
  exact hp_diff resp₁ hout₁ hres

/-- Helper: `ValidLin` order analysis on `D₄.hist` where `m` is `p`'s stalled-then-recovered
invocation overlapping `(q₁, op₁) :: ext`. -/
private theorem validLin_d4_order {O : AbsObj} {hist : List (OpHistEntry O.Op O.Resp)}
    {L : List ℕ} (hL : ValidLin O hist L) {m k : ℕ} (hk : 1 ≤ k)
    (hlen : hist.length = m + 1 + k + 1)
    (hpre_ok : ∀ i (hi : i < m),
      ∃ resp et, hist[i].outcome = some (.ok resp) ∧ hist[i].endTime = some et)
    (hpre_seq : ∀ i j (hi : i < m) (hj : j < m), i < j →
      ∀ et, hist[i].endTime = some et → et ≤ hist[j].invTime)
    (hpre_before : ∀ i (hi : i < m) j (hj : j < hist.length), m ≤ j →
      ∀ et, hist[i].endTime = some et → et ≤ hist[j].invTime)
    (hmid_ok : ∀ j (hj : j < k),
      ∃ resp et, hist[m + 1 + j].outcome = some (.ok resp) ∧ hist[m + 1 + j].endTime = some et)
    (hmid_seq : ∀ j₁ j₂ (h1 : j₁ < k) (h2 : j₂ < k), j₁ < j₂ →
      ∀ et₁, hist[m + 1 + j₁].endTime = some et₁ → et₁ ≤ hist[m + 1 + j₂].invTime)
    (hmid_before_q2 : ∀ j (hj : j < k),
      ∀ et, hist[m + 1 + j].endTime = some et → et ≤ hist[m + 1 + k].invTime)
    (hq2_ok : ∃ resp, hist[m + 1 + k].outcome = some (.ok resp))
    (hp_out : ∃ out_p et_p, hist[m].outcome = some out_p ∧ hist[m].endTime = some et_p)
    (hp_before_q2 : ∀ et_p, hist[m].endTime = some et_p → et_p ≤ hist[m + 1 + k].invTime)
    (hp_diff : ∀ resp₁, hist[m + 1].outcome = some (.ok resp₁) →
      resp₁ ≠ (O.step (O.fold O.init ((hist.map OpHistEntry.op).take m)) hist[m + 1].op).2) :
    (∃ r_p, hist[m].outcome = some (.ok r_p)) ∧ L = List.range hist.length := by
  have hmem_of_ok : ∀ i (hi : i < hist.length) r, hist[i].outcome = some (.ok r) → i ∈ L := by
    intro i hi r hout
    have hm := hL.2.2.1 ⟨i, hi⟩
    erw [hout] at hm; dsimp only at hm
    exact mem_of_mem_seqEval hm
  have hmem_pre : ∀ i (hi : i < m), ∃ (a : ℕ) (ha : a < L.length), L[a]'ha = i := fun i hi => by
    rcases hpre_ok i hi with ⟨r, _, hout, _⟩
    exact List.mem_iff_getElem.1 (hmem_of_ok i (by omega) r hout)
  have hmem_mid : ∀ j (hj : j < k), ∃ (a : ℕ) (ha : a < L.length), L[a]'ha = m + 1 + j := fun j hj => by
    rcases hmid_ok j hj with ⟨r, _, hout, _⟩
    exact List.mem_iff_getElem.1 (hmem_of_ok (m + 1 + j) (by omega) r hout)
  have hmem_q2 : ∃ (a : ℕ) (ha : a < L.length), L[a]'ha = m + 1 + k := by
    rcases hq2_ok with ⟨r, hout⟩
    exact List.mem_iff_getElem.1 (hmem_of_ok (m + 1 + k) (by omega) r hout)
  rcases hp_out with ⟨out_p, et_p, hout_p, het_p⟩
  have hr_p : ∃ r_p, hist[m].outcome = some (.ok r_p) := by
    cases out_p with
    | ok r_p => exact ⟨r_p, hout_p⟩
    | fail =>
        exfalso
        have hm_not : m ∉ L := by
          intro hm
          have hm' := hL.2.2.1 ⟨m, by omega⟩
          erw [hout_p] at hm'; dsimp only at hm'
          exact hm' hm
        let xs := List.range m ++ List.range' (m + 1) (k + 1)
        have hxs_len : xs.length = m + k + 1 := by simp [xs, List.length_append, Nat.add_assoc]
        have hxs_get : ∀ a (ha : a < m + k + 1),
            xs[a]'(by rw [hxs_len]; exact ha) = if a < m then a else a + 1 := by
          intro a ha
          simp only [xs, List.getElem_append, List.length_range]
          split_ifs with h1
          · exact List.getElem_range _
          · simp [List.getElem_range']; omega
        have hxs_mem : ∀ a (ha : a < m + k + 1), xs[a]'(by rw [hxs_len]; exact ha) ∈ L :=
          fun a ha => by
            rw [hxs_get a ha]
            split_ifs with h1
            · rcases hmem_pre a h1 with ⟨idxa, hidxa, hLa⟩; rw [← hLa]; exact List.getElem_mem hidxa
            · by_cases hq2 : a + 1 = m + 1 + k
              · rw [hq2]; rcases hmem_q2 with ⟨idxa, hidxa, hLa⟩; rw [← hLa]; exact List.getElem_mem hidxa
              · rcases hmem_mid (a - m) (by omega) with ⟨idxa, hidxa, hLa⟩
                have heq : m + 1 + (a - m) = a + 1 := by omega
                rw [heq] at hLa; rw [← hLa]; exact List.getElem_mem hidxa
        have hxs_nd : xs.Nodup := by
          refine List.pairwise_iff_getElem.2 (fun a b ha hb hab => ?_)
          rw [hxs_len] at ha hb
          simp only [hxs_get a ha, hxs_get b hb]
          split_ifs <;> omega
        have hL_sub : ∀ x ∈ L, x ∈ xs := fun x hx => by
          have hxlt : x < m + 1 + k + 1 := by rw [← hlen]; exact hL.2.1 x hx
          have hxne : x ≠ m := fun heq => hm_not (heq ▸ hx)
          by_cases hxm : x < m
          · exact List.mem_append.2 (Or.inl (List.mem_range.2 hxm))
          · refine List.mem_append.2 (Or.inr ?_)
            simp only [List.mem_range'_1]
            exact ⟨by omega, by omega⟩
        have hmem_idx : ∀ a (ha : a < m + k + 1),
            ∃ (idx : ℕ) (hidx : idx < L.length), L[idx]'hidx = xs[a]'(by rw [hxs_len]; exact ha) :=
          fun a ha => List.mem_iff_getElem.1 (hxs_mem a ha)
        choose idx hidx_lt hidx_eq using hmem_idx
        have hlenL_eq : L.length = m + k + 1 := by
          have h1 := nodup_length_le_of_subset hL.1 hL_sub
          have h2 := nodup_length_le_of_subset hxs_nd (fun x hx => by
            rcases List.mem_iff_getElem.1 hx with ⟨a, ha, rfl⟩
            have ha' : a < m + k + 1 := by rw [hxs_len] at ha; exact ha
            rw [← hidx_eq a ha']
            exact List.getElem_mem (hidx_lt a ha'))
          omega
        have hmono : ∀ a b (ha : a < m + k + 1) (hb : b < m + k + 1),
            a < b → idx a ha < idx b hb := by
          intro a b ha hb hab
          have ha_xs : xs[a]'(by rw [hxs_len]; exact ha) < hist.length := by
            rw [hxs_get a ha]; split_ifs <;> omega
          have hb_xs : xs[b]'(by rw [hxs_len]; exact hb) < hist.length := by
            rw [hxs_get b hb]; split_ifs <;> omega
          have hne : L[idx b hb]'(hidx_lt b hb) ≠ L[idx a ha]'(hidx_lt a ha) := by
            rw [hidx_eq b hb, hidx_eq a ha, hxs_get a ha, hxs_get b hb]
            split_ifs <;> omega
          have hprec : ∃ et, hist[xs[a]'(by rw [hxs_len]; exact ha)].endTime = some et ∧
              et ≤ hist[xs[b]'(by rw [hxs_len]; exact hb)].invTime := by
            by_cases h1 : a < m <;> by_cases h2 : b < m
            · have hxa : xs[a]'(by rw [hxs_len]; exact ha) = a := by
                rw [hxs_get a ha]; split_ifs; rfl
              have hxb : xs[b]'(by rw [hxs_len]; exact hb) = b := by
                rw [hxs_get b hb]; split_ifs; rfl
              rcases hpre_ok a h1 with ⟨_, et, _, het⟩
              refine ⟨et, by simpa [hxa] using het, ?_⟩
              simpa [hxb] using hpre_seq a b h1 h2 hab et het
            · have hxa : xs[a]'(by rw [hxs_len]; exact ha) = a := by
                rw [hxs_get a ha]; split_ifs; rfl
              have hxb : xs[b]'(by rw [hxs_len]; exact hb) = b + 1 := by
                rw [hxs_get b hb]; split_ifs; rfl
              rcases hpre_ok a h1 with ⟨_, et, _, het⟩
              refine ⟨et, by simpa [hxa] using het, ?_⟩
              simpa [hxb] using hpre_before a h1 (b + 1) (by omega) (by omega) et het
            · omega
            · have hxa : xs[a]'(by rw [hxs_len]; exact ha) = a + 1 := by
                rw [hxs_get a ha]; split_ifs; rfl
              have hxb : xs[b]'(by rw [hxs_len]; exact hb) = b + 1 := by
                rw [hxs_get b hb]; split_ifs; rfl
              by_cases hbq2 : b + 1 = m + 1 + k
              · rcases hmid_ok (a - m) (by omega) with ⟨_, et, _, het⟩
                have ha_eq : m + 1 + (a - m) = a + 1 := by omega
                refine ⟨et, by simpa [hxa, ha_eq] using het, ?_⟩
                simpa [hxb, hbq2] using hmid_before_q2 (a - m) (by omega) et het
              · rcases hmid_ok (a - m) (by omega) with ⟨_, et, _, het⟩
                have ha_eq : m + 1 + (a - m) = a + 1 := by omega
                have hb_eq : m + 1 + (b - m) = b + 1 := by omega
                refine ⟨et, by simpa [hxa, ha_eq] using het, ?_⟩
                simpa [hxb, hb_eq] using
                  hmid_seq (a - m) (b - m) (by omega) (by omega) (by omega) et het
          rcases hprec with ⟨et, het, hinv⟩
          exact validLin_precedes hL (hidx_lt b hb) (hidx_lt a ha)
            (by rw [hidx_eq b hb]; exact hb_xs) (by rw [hidx_eq a ha]; exact ha_xs)
            (by simpa [hidx_eq a ha] using het) (by simpa [hidx_eq b hb] using hinv) hne
        let f : ℕ → ℕ := fun a => if ha : a < m + k + 1 then idx a ha else 0
        have hf_lt : ∀ a < m + k + 1, f a < m + k + 1 := fun a ha => by
          dsimp only [f]; split_ifs
          rw [← hlenL_eq]; exact hidx_lt a ha
        have hf_mono : ∀ a b, a < b → b < m + k + 1 → f a < f b := fun a b hab hb => by
          have ha : a < m + k + 1 := Nat.lt_trans hab hb
          dsimp only [f]; split_ifs
          exact hmono a b ha hb hab
        have hf_id := strictMono_fin_self f hf_lt hf_mono
        have hL_eq : L = xs := by
          refine List.ext_getElem (by rw [hlenL_eq, hxs_len]) (fun a ha1 _ => ?_)
          have ha : a < m + k + 1 := by rw [← hlenL_eq]; exact ha1
          have hfa := hf_id a ha
          dsimp only [f] at hfa; split_ifs at hfa
          calc L[a] = L[idx a ha]'(hidx_lt a ha) := by simp only [hfa]
            _ = xs[a]'(by rw [hxs_len]; exact ha) := hidx_eq a ha
        rcases hmid_ok 0 hk with ⟨resp₁, _, hout₁, _⟩
        have htake : L.take m = List.range m := by
          refine List.ext_getElem (by simp [hlenL_eq]; omega) (fun a ha1 _ => ?_)
          have ham : a < m := (Nat.lt_min.1 (by simpa using ha1)).1
          rw [List.getElem_take]
          simp only [hL_eq, hxs_get a (by omega), List.getElem_range]
          split_ifs; rfl
        have hLm : L[m]'(by rw [hlenL_eq]; omega) = m + 1 := by
          simp only [hL_eq, hxs_get m (by omega)]; simp
        exact validLin_q1_immediately_after_pre hL (by omega) (by rw [hlenL_eq]; omega)
          htake hLm hp_diff hout₁
  rcases hr_p with ⟨r_p, hout_rp⟩
  refine ⟨⟨r_p, hout_rp⟩, ?_⟩
  have hmem_all : ∀ i (hi : i < hist.length),
      ∃ (a : ℕ) (ha : a < L.length), L[a]'ha = i := fun i hi => by
    by_cases him : i < m
    · exact hmem_pre i him
    · by_cases hmeq : i = m
      · exact List.mem_iff_getElem.1 (hmem_of_ok i hi r_p (by simpa [hmeq] using hout_rp))
      · by_cases hq2 : i = m + 1 + k
        · simpa [hq2] using hmem_q2
        · have hij := hmem_mid (i - (m + 1)) (by omega)
          have heq : m + 1 + (i - (m + 1)) = i := by omega
          simpa [heq] using hij
  choose idx hidx_lt hidx_eq using hmem_all
  have hlenL : L.length = hist.length := by
    have h1 := nodup_length_le_of_subset hL.1 (fun x hx => List.mem_range.2 (hL.2.1 x hx))
    have h2 := nodup_length_le_of_subset List.nodup_range (fun x hx => by
      have hx' : x < hist.length := List.mem_range.1 hx
      rw [← hidx_eq x hx']
      exact List.getElem_mem (hidx_lt x hx'))
    simp only [List.length_range] at h1 h2; omega
  have hpre_lt : ∀ i j (hi : i < m) (hj : j < hist.length), i < j →
      idx i (by omega) < idx j hj := fun i j hi hj hij => by
    rcases hpre_ok i hi with ⟨_, et, _, het⟩
    have hinv : et ≤ hist[j].invTime := by
      by_cases hjm : j < m
      · exact hpre_seq i j hi hjm hij et het
      · exact hpre_before i hi j hj (by omega) et het
    have hne : L[idx j hj]'(hidx_lt j hj) ≠ L[idx i (by omega)]'(hidx_lt i (by omega)) := by
      rw [hidx_eq j hj, hidx_eq i (by omega)]; omega
    exact validLin_precedes hL (hidx_lt j hj) (hidx_lt i (by omega))
      (by rw [hidx_eq j hj]; exact hj) (by rw [hidx_eq i (by omega)]; omega)
      (by simpa [hidx_eq i (by omega)] using het) (by simpa [hidx_eq j hj] using hinv) hne
  have hmid_lt : ∀ j₁ j₂ (h1 : j₁ < k) (h2 : j₂ < k), j₁ < j₂ →
      idx (m + 1 + j₁) (by omega) < idx (m + 1 + j₂) (by omega) := fun j₁ j₂ h1 h2 hij => by
    rcases hmid_ok j₁ h1 with ⟨_, et, _, het⟩
    have hne : L[idx (m + 1 + j₂) (by omega)]'(hidx_lt _ _) ≠
        L[idx (m + 1 + j₁) (by omega)]'(hidx_lt _ _) := by
      rw [hidx_eq _ _, hidx_eq _ _]; omega
    exact validLin_precedes hL (hidx_lt _ _) (hidx_lt _ _) (by rw [hidx_eq _ _]; omega)
      (by rw [hidx_eq _ _]; omega) (by simpa [hidx_eq _ _] using het)
      (by simpa [hidx_eq _ _] using hmid_seq j₁ j₂ h1 h2 hij et het) hne
  have hq2_gt_p : idx m (by omega) < idx (m + 1 + k) (by omega) := by
    have hne : L[idx (m + 1 + k) (by omega)]'(hidx_lt _ _) ≠ L[idx m (by omega)]'(hidx_lt _ _) := by
      rw [hidx_eq _ _, hidx_eq _ _]; omega
    exact validLin_precedes hL (hidx_lt _ _) (hidx_lt _ _) (by rw [hidx_eq _ _]; omega)
      (by rw [hidx_eq _ _]; omega) (by simpa [hidx_eq _ _] using het_p)
      (by simpa [hidx_eq _ _] using hp_before_q2 et_p het_p) hne
  have hq2_gt_mid : ∀ j (hj : j < k),
      idx (m + 1 + j) (by omega) < idx (m + 1 + k) (by omega) := fun j hj => by
    rcases hmid_ok j hj with ⟨_, et, _, het⟩
    have hne : L[idx (m + 1 + k) (by omega)]'(hidx_lt _ _) ≠
        L[idx (m + 1 + j) (by omega)]'(hidx_lt _ _) := by
      rw [hidx_eq _ _, hidx_eq _ _]; omega
    exact validLin_precedes hL (hidx_lt _ _) (hidx_lt _ _) (by rw [hidx_eq _ _]; omega)
      (by rw [hidx_eq _ _]; omega) (by simpa [hidx_eq _ _] using het)
      (by simpa [hidx_eq _ _] using hmid_before_q2 j hj et het) hne
  have hpre_bound : ∀ i (hi : i < m), idx i (by omega) < m := by
    intro i hi
    have hnodup_hi : ((List.range' m (k + 2)).map (fun j =>
        if hj : j < hist.length then idx j hj else 0)).Nodup := by
      refine List.pairwise_iff_getElem.2 (fun a b ha hb hab => ?_)
      simp only [List.length_map, List.length_range'] at ha hb
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      have ha' : m + a < hist.length := by omega
      have hb' : m + b < hist.length := by omega
      split_ifs
      intro heq
      have h1 := hidx_eq (m + a) ha'
      have h2 := hidx_eq (m + b) hb'
      have h3 : L[idx (m + a) ha']'(hidx_lt _ _) = L[idx (m + b) hb']'(hidx_lt _ _) := by
        simp only [heq]
      rw [h1, h2] at h3
      omega
    have hsub_hi : ∀ x ∈ (List.range' m (k + 2)).map (fun j =>
        if hj : j < hist.length then idx j hj else 0),
        x ∈ List.range' (idx i (by omega) + 1)
          (L.length - (idx i (by omega) + 1)) := by
      intro x hx
      rcases List.mem_map.1 hx with ⟨j, hj, rfl⟩
      simp only [List.mem_range'_1] at hj
      have hj' : j < hist.length := by omega
      split_ifs
      have hgt := hpre_lt i j hi hj' (by omega)
      have hlt' : idx j hj' < L.length := hidx_lt j hj'
      simp only [List.mem_range'_1]
      exact ⟨by omega, by omega⟩
    have hlen_hi := nodup_length_le_of_subset hnodup_hi hsub_hi
    simp only [List.length_map, List.length_range'] at hlen_hi
    omega
  have hpre_id : ∀ i (hi : i < m), idx i (by omega) = i := by
    let g : ℕ → ℕ := fun i => if hi : i < m then idx i (by omega) else 0
    have hg_lt : ∀ i < m, g i < m := fun i hi => by
      dsimp only [g]; split_ifs
      exact hpre_bound i hi
    have hg_mono : ∀ i j, i < j → j < m → g i < g j := fun i j hij hj => by
      have hi : i < m := Nat.lt_trans hij hj
      dsimp only [g]; split_ifs
      exact hpre_lt i j hi (by omega) hij
    have hg_id := strictMono_fin_self g hg_lt hg_mono
    intro i hi
    have h := hg_id i hi
    dsimp only [g] at h; split_ifs at h
    exact h
  have hge_m : ∀ j (hj : j < hist.length), m ≤ j → m ≤ idx j hj := by
    intro j hj hjm
    by_contra hlt
    have hltm : idx j hj < m := Nat.lt_of_not_ge hlt
    have heq := hidx_eq j hj
    have heqi := hidx_eq (idx j hj) (by omega)
    have hidi := hpre_id (idx j hj) hltm
    have hfin : L[idx (idx j hj) (by omega)]'(hidx_lt _ _) = L[idx j hj]'(hidx_lt j hj) := by
      simp only [hidi]
    rw [heqi, heq] at hfin; omega
  have htake_pre : L.take m = List.range m := by
    refine List.ext_getElem (by simp [hlenL, hlen]; omega) (fun a ha1 _ => ?_)
    have ham : a < m := (Nat.lt_min.1 (by simpa using ha1)).1
    have hida := hpre_id a ham
    rw [List.getElem_take]
    calc L[a] = L[idx a (by omega)]'(hidx_lt a (by omega)) := by simp only [hida]
      _ = a := hidx_eq a (by omega)
      _ = (List.range m)[a] := by simp [List.getElem_range]
  have hm1_ub : idx (m + 1) (by omega) ≤ m + 1 := by
    have hsteps : ∀ d (hd : m + 1 + d < hist.length),
        idx (m + 1) (by omega) + d ≤ idx (m + 1 + d) hd := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
          intro hd
          have hd' : m + 1 + d' < hist.length := by omega
          have hprev := ih hd'
          by_cases hdk : d' + 1 = k
          · have hdj : d' < k := by rw [← hdk]; exact Nat.lt_succ_self d'
            have hq := hq2_gt_mid d' hdj
            have hidx_eq_k : idx (m + 1 + (d' + 1)) hd = idx (m + 1 + k) (by omega) := by
              simp only [hdk]
            omega
          · have hdj1 : d' < k := by omega
            have hdj2 : d' + 1 < k := by omega
            have hm := hmid_lt d' (d' + 1) hdj1 hdj2 (Nat.lt_succ_self _)
            omega
    have hk_lt : m + 1 + k < hist.length := by omega
    have hstep_k := hsteps k hk_lt
    have hq2lt : idx (m + 1 + k) hk_lt < m + 1 + k + 1 := by
      have h := hidx_lt (m + 1 + k) hk_lt
      omega
    omega
  have hm1_ge : m ≤ idx (m + 1) (by omega) := hge_m (m + 1) (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le hm1_ge with heqm | hgtm
  · exfalso
    rcases hmid_ok 0 hk with ⟨resp₁, _, hout₁, _⟩
    have hLm : L[m]'(by rw [hlenL, hlen]; omega) = m + 1 := by
      simpa [← heqm] using hidx_eq (m + 1) (by omega)
    exact validLin_q1_immediately_after_pre hL (by omega) (by rw [hlenL, hlen]; omega)
      htake_pre hLm hp_diff hout₁
  · have hm1_eq : idx (m + 1) (by omega) = m + 1 := by omega
    have hmono_all : ∀ i j (hi : i < hist.length) (hj : j < hist.length),
        i < j → idx i hi < idx j hj := by
      have hlt_ge_m1 : ∀ u v (hu : u < hist.length) (hv : v < hist.length),
          m + 1 ≤ u → u < v → idx u hu < idx v hv := by
        intro u v hu hv hum huv
        have hu_eq : m + 1 + (u - (m + 1)) = u := by omega
        by_cases hvq2 : v = m + 1 + k
        · have h := hq2_gt_mid (u - (m + 1)) (by omega)
          simpa [hu_eq, hvq2] using h
        · have hv_eq : m + 1 + (v - (m + 1)) = v := by omega
          have h := hmid_lt (u - (m + 1)) (v - (m + 1)) (by omega) (by omega) (by omega)
          simpa [hu_eq, hv_eq] using h
      intro i j hi hj hij
      by_cases him : i < m
      · exact hpre_lt i j him hj hij
      · by_cases him_eq : i = m
        · have hm_lt : m < hist.length := by omega
          have hpm : m ≤ idx m hm_lt := hge_m m hm_lt le_rfl
          have hne_pm : idx m hm_lt ≠ m + 1 := by
            intro heq
            have h1' : L[idx (m + 1) (by omega)]'(hidx_lt _ _) =
                L[idx m hm_lt]'(hidx_lt m hm_lt) := by
              simp only [heq, hm1_eq]
            rw [hidx_eq m hm_lt, hidx_eq (m + 1) (by omega)] at h1'
            omega
          have hm_eq : idx m hm_lt = m := by
            by_contra hgt
            have hgt2 : m + 2 ≤ idx m hm_lt := by omega
            have hm_in : ∃ (r : ℕ) (hr : r < hist.length), idx r hr = m := by
              have hmL : m < L.length := by rw [hlenL, hlen]; omega
              have hLm : L[m]'hmL < hist.length := hL.2.1 _ (List.getElem_mem hmL)
              refine ⟨L[m]'hmL, hLm, ?_⟩
              have hfin := (List.nodup_iff_injective_getElem.1 hL.1)
                (a₁ := ⟨idx (L[m]'hmL) hLm, hidx_lt _ hLm⟩)
                (a₂ := ⟨m, hmL⟩) (hidx_eq _ hLm)
              exact congrArg Fin.val hfin
            rcases hm_in with ⟨r, hr, hreq⟩
            by_cases hrm : r < m
            · have := hpre_id r hrm; omega
            · by_cases hreq_m : r = m
              · have : idx r hr = idx m hm_lt := by simp only [hreq_m]
                omega
              · have hm1_gt : idx (m + 1) (by omega) < idx r hr := by
                  by_cases hr1 : r = m + 1
                  · have : idx r hr = idx (m + 1) (by omega) := by simp only [hr1]
                    rw [hm1_eq, hreq] at this; omega
                  · exact hlt_ge_m1 (m + 1) r (by omega) hr le_rfl (by omega)
                rw [hm1_eq, hreq] at hm1_gt; omega
          have hj_ge1 : m + 1 ≤ idx j hj := by
            by_cases hj1 : j = m + 1
            · have : idx j hj = idx (m + 1) (by omega) := by simp only [hj1]
              rw [this, hm1_eq]
            · have hm1_gt := hlt_ge_m1 (m + 1) j (by omega) hj le_rfl (by omega)
              omega
          have hi_m : idx i hi = idx m hm_lt := by congr 1
          omega
        · exact hlt_ge_m1 i j hi hj (by omega) hij
    let f : ℕ → ℕ := fun i => if hi : i < hist.length then idx i hi else 0
    have hf_lt : ∀ i < hist.length, f i < hist.length := fun i hi => by
      dsimp only [f]; split_ifs; rw [← hlenL]; exact hidx_lt i hi
    have hf_mono : ∀ i j, i < j → j < hist.length → f i < f j := fun i j hij hj => by
      have hi : i < hist.length := Nat.lt_trans hij hj
      dsimp only [f]; split_ifs; exact hmono_all i j hi hj hij
    have hf_id := strictMono_fin_self f hf_lt hf_mono
    refine List.ext_getElem (by rw [hlenL, List.length_range]) (fun a ha1 _ => ?_)
    have ha : a < hist.length := by rw [← hlenL]; exact ha1
    have hfa := hf_id a ha
    dsimp only [f] at hfa; split_ifs at hfa
    calc L[a] = L[idx a ha]'(hidx_lt a ha) := by simp only [hfa]
      _ = a := hidx_eq a ha
      _ = (List.range hist.length)[a] := by simp [List.getElem_range]

/-- Helper: extracts the durable-linearizable witness response `r_p` and `respD4` from `D₄.hist`
for `auxState_necessary_of_doublyPerturbing`. -/
private theorem auxState_d4_witness {N : ℕ} {O : AbsObj} {A : RecImpl N O}
    (hdlin : DLinAndDetectable A)
    {p q₁ q₂ : Fin N} {op_p op₁ op₂ : O.Op} {H₁ ext : SeqHist N O} {arg₀ : A.Arg}
    (hdiff1 : (O.step (O.fold O.init (H₁.ops ++ [op_p])) op₁).2 ≠
      (O.step (O.fold O.init H₁.ops) op₁).2)
    {st₁ st_pre st₁_p_end D₁ D₂ D₃ D₄ E₁ : ExecState A} {k' : ℕ}
    (hr₁ : Reachable A st₁) (hlen₁ : st₁.hist.length = H₁.length)
    (hitems₁ : ∀ (j : ℕ) (hj : j < H₁.length), ∃ resp et e,
      st₁.hist[j]? = some e ∧ e.proc = ↑(H₁[j]'hj).1 ∧ e.op = (H₁[j]'hj).2 ∧
        e.outcome = some (.ok resp) ∧ e.endTime = some et ∧
        0 ≤ e.invTime ∧ e.invTime < et ∧ et ≤ st₁.time)
    (horder₁ : ∀ (j₁ j₂ : ℕ), j₁ < H₁.length → j₂ < H₁.length → j₁ < j₂ →
      ∀ (e₁ e₂ : OpHistEntry O.Op O.Resp), st₁.hist[j₁]? = some e₁ → st₁.hist[j₂]? = some e₂ →
        ∀ (et₁ : ℕ), e₁.endTime = some et₁ → et₁ ≤ e₂.invTime)
    (hpre : runSched A st₁ (SchedEvent.inv p op_p arg₀ :: List.replicate k' (.step p)) =
      some st_pre)
    (hpre_len : st_pre.hist.length = st₁.hist.length + 1)
    (hpre_pre : ∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp),
      st₁.hist[i]? = some e → st_pre.hist[i]? = some e)
    (hpre_cur : st_pre.hist[st₁.hist.length]? =
      some ⟨st₁.hist.length, ↑p, op_p, st₁.time, none, none⟩)
    (hp_end_len' : st₁_p_end.hist.length = H₁.length + 1)
    (hD1_len : D₁.hist.length = st_pre.hist.length + ((q₁, op₁) :: ext).length)
    (hD1_pre : ∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp),
      st_pre.hist[i]? = some e → D₁.hist[i]? = some e)
    (htD₁ : st_pre.time ≤ D₁.time)
    (hmid_items : ∀ (j : ℕ) (hj : j < ((q₁, op₁) :: ext).length),
      ∃ resp etD etE eD eE,
        D₁.hist[st_pre.hist.length + j]? = some eD ∧
          E₁.hist[st₁_p_end.hist.length + j]? = some eE ∧
            eD.op = (((q₁, op₁) :: ext)[j]'hj).2 ∧
              eE.op = (((q₁, op₁) :: ext)[j]'hj).2 ∧
              eD.outcome = some (.ok resp) ∧ eE.outcome = some (.ok resp) ∧
                eD.endTime = some etD ∧ eE.endTime = some etE ∧
                  st_pre.time ≤ eD.invTime ∧ eD.invTime < etD ∧ etD ≤ D₁.time ∧
                    st₁_p_end.time ≤ eE.invTime ∧ eE.invTime < etE ∧ etE ≤ E₁.time)
    (hmid_order : ∀ (j₁ j₂ : ℕ),
      j₁ < ((q₁, op₁) :: ext).length → j₂ < ((q₁, op₁) :: ext).length → j₁ < j₂ →
        ∀ (eD₁ eD₂ eE₁ eE₂ : OpHistEntry O.Op O.Resp),
          D₁.hist[st_pre.hist.length + j₁]? = some eD₁ →
            D₁.hist[st_pre.hist.length + j₂]? = some eD₂ →
              E₁.hist[st₁_p_end.hist.length + j₁]? = some eE₁ →
                E₁.hist[st₁_p_end.hist.length + j₂]? = some eE₂ →
                  ∀ (etD etE : ℕ), eD₁.endTime = some etD → eE₁.endTime = some etE →
                    etD ≤ eD₂.invTime ∧ etE ≤ eE₂.invTime)
    (hE1_q1_resp : ∃ resp₁, E₁.hist[H₁.length + 1]?.bind OpHistEntry.outcome = some (.ok resp₁) ∧
      resp₁ = (O.step (O.fold O.init (H₁.ops ++ [op_p])) op₁).2)
    (hcD_time : D₁.time < D₂.time) (hD2_hist : D₂.hist = D₁.hist) (hm_recD_time : D₂.time ≤ D₃.time)
    (hD3_len : D₃.hist.length = D₂.hist.length)
    (hD3_other : ∀ (i : ℕ), i ≠ H₁.length → D₃.hist[i]? = D₂.hist[i]?)
    {e0D e'D : OpHistEntry O.Op O.Resp} {out_pD : RecOutcome O.Resp} {et_pD : ℕ}
    (he0D : D₂.hist[H₁.length]? = some e0D) (he'D : D₃.hist[H₁.length]? = some e'D)
    (heqD : e'D = ⟨e0D.id, e0D.proc, e0D.op, e0D.invTime, some out_pD, some et_pD⟩)
    (hetD3 : et_pD ≤ D₃.time) (hrD₄ : Reachable A D₄)
    (hD4_len : D₄.hist.length = D₃.hist.length + 1)
    (hD4_pre : ∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp),
      D₃.hist[i]? = some e → D₄.hist[i]? = some e)
    {respD4 : O.Resp} {etD4 : ℕ}
    (hentryD4 : D₄.hist[D₃.hist.length]? = some ⟨D₃.hist.length, ↑q₂, op₂, D₃.time,
      some (.ok respD4), some etD4⟩) :
    ∃ (r_p : O.Resp) (hlt : H₁.length < D₄.hist.length),
      (D₄.hist[H₁.length]'hlt).outcome = some (.ok r_p) ∧
      respD4 = (O.step (O.fold O.init (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops) op₂).2 := by
  rcases hdlin D₄ hrD₄ with ⟨L_D, hL_D⟩
  have hpre_len' : st_pre.hist.length = H₁.length + 1 := by rw [← hlen₁]; exact hpre_len
  have hD4_hlen : D₄.hist.length = H₁.length + 1 + (ext.length + 1) + 1 := by
    rw [hD4_len, hD3_len, hD2_hist, hD1_len, hpre_len']; simp
  have hD4_pre_entry : ∀ i (hi : i < H₁.length), D₄.hist[i]? = D₁.hist[i]? := fun i hi => by
    have hhi : i < D₃.hist.length := by rw [hD3_len, hD2_hist, hD1_len]; simp; omega
    have h3 : D₃.hist[i]? = D₂.hist[i]? := hD3_other i (by omega)
    rw [hD2_hist] at h3
    have h4 := hD4_pre i D₃.hist[i] (by rw [← List.getElem?_eq_getElem hhi])
    rw [← List.getElem?_eq_getElem hhi, h3] at h4
    exact h4
  have hD4_mid_entry : ∀ j (hj : j < ext.length + 1),
      D₄.hist[H₁.length + 1 + j]? = D₁.hist[H₁.length + 1 + j]? := fun j hj => by
    have hhj : H₁.length + 1 + j < D₃.hist.length := by
      rw [hD3_len, hD2_hist, hD1_len]; simp; omega
    have h3 : D₃.hist[H₁.length + 1 + j]? = D₂.hist[H₁.length + 1 + j]? := hD3_other _ (by omega)
    rw [hD2_hist] at h3
    have h4 := hD4_pre _ D₃.hist[H₁.length + 1 + j] (by rw [← List.getElem?_eq_getElem hhj])
    rw [← List.getElem?_eq_getElem hhj, h3] at h4
    exact h4
  have hD4_p_entry : D₄.hist[H₁.length]? = some e'D := hD4_pre _ e'D he'D
  have hD4_e0D : e0D = ⟨H₁.length, p.1, op_p, st₁.time, none, none⟩ := by
    have hpre_cur' : st_pre.hist[H₁.length]? =
        some ⟨H₁.length, p.1, op_p, st₁.time, none, none⟩ := by
      rw [← hlen₁]; exact hpre_cur
    have h1 := hD1_pre H₁.length _ hpre_cur'
    rw [hD2_hist] at he0D; rw [h1] at he0D; exact (Option.some.inj he0D).symm
  have hD4_pre_ok : ∀ i (hi : i < H₁.length),
      ∃ resp et, D₄.hist[i].outcome = some (.ok resp) ∧
        D₄.hist[i].endTime = some et := fun i hi => by
    rcases hitems₁ i hi with ⟨resp, et, e, he, _, _, hout, het, _, _, _⟩
    have hde : D₄.hist[i]? = some e := by
      rw [hD4_pre_entry i hi]; exact hD1_pre i e (hpre_pre i e he)
    have hdeq : D₄.hist[i] = e :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hde)
    exact ⟨resp, et, by rw [hdeq]; exact hout, by rw [hdeq]; exact het⟩
  have hD4_pre_seq : ∀ i j (hi : i < H₁.length) (hj : j < H₁.length),
      i < j → ∀ et, (D₄.hist[i]'(by rw [hD4_hlen]; omega)).endTime = some et →
        et ≤ (D₄.hist[j]'(by rw [hD4_hlen]; omega)).invTime := fun i j hi hj hij et het => by
    have hiD : i < D₄.hist.length := by rw [hD4_hlen]; omega
    have hjD : j < D₄.hist.length := by rw [hD4_hlen]; omega
    rcases hitems₁ i hi with ⟨_, _, e1, he1, _, _, _, _, _, _, _⟩
    rcases hitems₁ j hj with ⟨_, _, e2, he2, _, _, _, _, _, _, _⟩
    have hx1 : D₄.hist[i]? = some e1 := by
      rw [hD4_pre_entry i hi]; exact hD1_pre i e1 (hpre_pre i e1 he1)
    have hx2 : D₄.hist[j]? = some e2 := by
      rw [hD4_pre_entry j hj]; exact hD1_pre j e2 (hpre_pre j e2 he2)
    have h1 : D₄.hist[i]'hiD = e1 :=
      Option.some.inj ((List.getElem?_eq_getElem hiD).symm.trans hx1)
    have h2 : D₄.hist[j]'hjD = e2 :=
      Option.some.inj ((List.getElem?_eq_getElem hjD).symm.trans hx2)
    rw [h1] at het; rw [h2]
    exact horder₁ i j hi hj hij e1 e2 he1 he2 et het
  have hD4_pre_before : ∀ i (hi : i < H₁.length) j (hj : j < D₄.hist.length), H₁.length ≤ j →
      ∀ et, D₄.hist[i].endTime = some et → et ≤ D₄.hist[j].invTime := fun i hi j hj hjm et het => by
    rcases hitems₁ i hi with ⟨_, et₁, e₁, he₁, _, _, _, het₁, _, _, het_le⟩
    have h1 : D₄.hist[i] = e₁ := by
      have hx := hD4_pre_entry i hi
      rw [hD1_pre i e₁ (hpre_pre i e₁ he₁), List.getElem?_eq_getElem (by omega)] at hx
      exact Option.some.inj hx
    rw [h1, het₁, Option.some.injEq] at het; subst het
    have hst_inv : st₁.time ≤ D₄.hist[j].invTime := by
      by_cases hjm_eq : j = H₁.length
      · subst hjm_eq
        have hx := hD4_p_entry
        rw [List.getElem?_eq_getElem hj] at hx
        have hpeq := Option.some.inj hx
        rw [hpeq, heqD, hD4_e0D]
      · by_cases hj_q2 : j = H₁.length + 1 + (ext.length + 1)
        · subst hj_q2
          have hq2' : D₄.hist[D₃.hist.length]? =
              some ⟨D₃.hist.length, q₂.1, op₂, D₃.time, some (.ok respD4), some etD4⟩ := hentryD4
          have hq2len : D₃.hist.length = H₁.length + 1 + (ext.length + 1) := by
            rw [hD3_len, hD2_hist, hD1_len, hpre_len']; simp
          rw [hq2len, List.getElem?_eq_getElem hj] at hq2'
          rw [Option.some.inj hq2']; dsimp only
          have hm1 := runSched_hist_mono hr₁ hpre
          exact le_trans hm1.1 (le_trans htD₁ (le_trans (Nat.le_of_lt hcD_time) hm_recD_time))
        · have hj_lt' : j < H₁.length + 1 + (ext.length + 1) := by rw [hD4_hlen] at hj; omega
          have hmid_j : j - (H₁.length + 1) < ext.length + 1 := by omega
          rcases hmid_items (j - (H₁.length + 1)) (by simp; omega) with
            ⟨_, _, _, eD, _, heD, _, _, _, _, _, _, _, hinvD, _, _, _⟩
          have heqj : H₁.length + 1 + (j - (H₁.length + 1)) = j := by omega
          have heD' : D₁.hist[j]? = some eD := by simpa [hpre_len', heqj] using heD
          have hx := hD4_mid_entry (j - (H₁.length + 1)) hmid_j
          rw [heqj, heD', List.getElem?_eq_getElem hj] at hx
          rw [Option.some.inj hx]
          have hm1 := runSched_hist_mono hr₁ hpre
          exact le_trans hm1.1 hinvD
    exact le_trans het_le hst_inv
  have hD4_mid_ok : ∀ j (hj : j < ext.length + 1),
      ∃ resp et, (D₄.hist[H₁.length + 1 + j]'(by rw [hD4_hlen]; omega)).outcome = some (.ok resp) ∧
        (D₄.hist[H₁.length + 1 + j]'(by rw [hD4_hlen]; omega)).endTime = some et := fun j hj => by
    rcases hmid_items j (by simp; omega) with
      ⟨resp, etD, _, eD, _, heD, _, _, _, houtD, _, hetD, _, _⟩
    have hlt : H₁.length + 1 + j < D₄.hist.length := by rw [hD4_hlen]; omega
    have heD' : D₁.hist[H₁.length + 1 + j]? = some eD := by simpa [hpre_len'] using heD
    have hx := hD4_mid_entry j hj
    rw [heD', List.getElem?_eq_getElem hlt] at hx
    have hjeq := Option.some.inj hx
    exact ⟨resp, etD, by rw [hjeq]; exact houtD, by rw [hjeq]; exact hetD⟩
  have hD4_mid_seq : ∀ j₁ j₂ (h1 : j₁ < ext.length + 1) (h2 : j₂ < ext.length + 1),
      j₁ < j₂ → ∀ et₁, (D₄.hist[H₁.length + 1 + j₁]'(by rw [hD4_hlen]; omega)).endTime = some et₁ →
        et₁ ≤ (D₄.hist[H₁.length + 1 + j₂]'(by rw [hD4_hlen]; omega)).invTime :=
    fun j₁ j₂ h1 h2 hij et₁ het₁ => by
      rcases hmid_items j₁ (by simp; omega) with
        ⟨_, etD₁, etE₁, eD₁, eE₁, heD₁, heE₁, _, _, _, _, hetD₁, hetE₁, _⟩
      rcases hmid_items j₂ (by simp; omega) with ⟨_, _, _, eD₂, eE₂, heD₂, heE₂, _⟩
      have h1lt : H₁.length + 1 + j₁ < D₄.hist.length := by rw [hD4_hlen]; omega
      have h2lt : H₁.length + 1 + j₂ < D₄.hist.length := by rw [hD4_hlen]; omega
      have heD1' : D₁.hist[H₁.length + 1 + j₁]? = some eD₁ := by simpa [hpre_len'] using heD₁
      have heD2' : D₁.hist[H₁.length + 1 + j₂]? = some eD₂ := by simpa [hpre_len'] using heD₂
      have hx₁ := hD4_mid_entry j₁ h1
      rw [heD1', List.getElem?_eq_getElem h1lt] at hx₁
      have hx₂ := hD4_mid_entry j₂ h2
      rw [heD2', List.getElem?_eq_getElem h2lt] at hx₂
      rw [Option.some.inj hx₁, hetD₁, Option.some.injEq] at het₁
      subst het₁
      rw [Option.some.inj hx₂]
      exact (hmid_order j₁ j₂ (by simp; omega) (by simp; omega) hij
        eD₁ eD₂ eE₁ eE₂ heD₁ heD₂ heE₁ heE₂ etD₁ etE₁ hetD₁ hetE₁).1
  have hD4_mid_before_q2 : ∀ j (hj : j < ext.length + 1),
      ∀ et, (D₄.hist[H₁.length + 1 + j]'(by rw [hD4_hlen]; omega)).endTime = some et →
        et ≤ (D₄.hist[H₁.length + 1 + (ext.length + 1)]'(by rw [hD4_hlen]; omega)).invTime :=
    fun j hj et het => by
      rcases hmid_items j (by simp; omega) with
        ⟨_, etD, _, eD, _, heD, _, _, _, _, _, hetD, _, _, _, het_le, _⟩
      have hlt : H₁.length + 1 + j < D₄.hist.length := by rw [hD4_hlen]; omega
      have heD' : D₁.hist[H₁.length + 1 + j]? = some eD := by simpa [hpre_len'] using heD
      have hx := hD4_mid_entry j hj
      rw [heD', List.getElem?_eq_getElem hlt] at hx
      rw [Option.some.inj hx, hetD, Option.some.injEq] at het
      subst het
      have hq2lt : H₁.length + 1 + (ext.length + 1) < D₄.hist.length := by rw [hD4_hlen]; omega
      have hq2eq : D₄.hist[D₃.hist.length]? =
          some ⟨D₃.hist.length, q₂.1, op₂, D₃.time, some (.ok respD4), some etD4⟩ := hentryD4
      have hq2len : D₃.hist.length = H₁.length + 1 + (ext.length + 1) := by
        rw [hD3_len, hD2_hist, hD1_len, hpre_len']; simp
      rw [hq2len, List.getElem?_eq_getElem hq2lt] at hq2eq
      rw [Option.some.inj hq2eq]; dsimp only
      exact le_trans het_le (le_trans (Nat.le_of_lt hcD_time) hm_recD_time)
  have hD4_q2_ok :
      ∃ resp, (D₄.hist[H₁.length + 1 + (ext.length + 1)]'(by rw [hD4_hlen]; omega)).outcome =
        some (.ok resp) := by
    have hq2lt : H₁.length + 1 + (ext.length + 1) < D₄.hist.length := by rw [hD4_hlen]; omega
    have hq2len : D₃.hist.length = H₁.length + 1 + (ext.length + 1) := by
      rw [hD3_len, hD2_hist, hD1_len, hpre_len']; simp
    have hq2eq := hentryD4
    rw [hq2len, List.getElem?_eq_getElem hq2lt] at hq2eq
    exact ⟨respD4, by rw [Option.some.inj hq2eq]⟩
  have hD4_p_out :
      ∃ out_p et_p, (D₄.hist[H₁.length]'(by rw [hD4_hlen]; omega)).outcome = some out_p ∧
        (D₄.hist[H₁.length]'(by rw [hD4_hlen]; omega)).endTime = some et_p := by
    have hlt : H₁.length < D₄.hist.length := by rw [hD4_hlen]; omega
    have hx := hD4_p_entry
    rw [List.getElem?_eq_getElem hlt] at hx
    rw [Option.some.inj hx, heqD]
    exact ⟨out_pD, et_pD, rfl, rfl⟩
  have hD4_p_before_q2 : ∀ et_p,
      (D₄.hist[H₁.length]'(by rw [hD4_hlen]; omega)).endTime = some et_p →
      et_p ≤ (D₄.hist[H₁.length + 1 + (ext.length + 1)]'(by rw [hD4_hlen]; omega)).invTime :=
    fun et_p het_p => by
      have hlt : H₁.length < D₄.hist.length := by rw [hD4_hlen]; omega
      have hx := hD4_p_entry
      rw [List.getElem?_eq_getElem hlt] at hx
      rw [Option.some.inj hx, heqD] at het_p; cases het_p
      have hq2lt : H₁.length + 1 + (ext.length + 1) < D₄.hist.length := by rw [hD4_hlen]; omega
      have hq2len : D₃.hist.length = H₁.length + 1 + (ext.length + 1) := by
        rw [hD3_len, hD2_hist, hD1_len, hpre_len']; simp
      have hq2eq := hentryD4
      rw [hq2len, List.getElem?_eq_getElem hq2lt] at hq2eq
      rw [Option.some.inj hq2eq]; dsimp only
      exact hetD3
  have hD4_take_pre : (D₄.hist.map OpHistEntry.op).take H₁.length = H₁.ops := by
    refine List.ext_getElem (by simp [SeqHist.ops, hD4_hlen]; omega) (fun a ha1 _ => ?_)
    rw [List.getElem_take, List.getElem_map]
    have hal : a < H₁.length := by simp at ha1; exact ha1.1
    have haD : a < D₄.hist.length := by rw [hD4_hlen]; omega
    rcases hitems₁ a hal with ⟨_, _, e, he, _, hop, _⟩
    have hde : D₄.hist[a]? = some e := by
      rw [hD4_pre_entry a hal]; exact hD1_pre a e (hpre_pre a e he)
    rw [List.getElem?_eq_getElem haD] at hde
    rw [Option.some.inj hde, hop]; simp [SeqHist.ops]
  have hD4_q1_diff : ∀ resp₁,
      (D₄.hist[H₁.length + 1]'(by rw [hD4_hlen]; omega)).outcome = some (.ok resp₁) →
      resp₁ ≠ (O.step (O.fold O.init ((D₄.hist.map OpHistEntry.op).take H₁.length))
        (D₄.hist[H₁.length + 1]'(by rw [hD4_hlen]; omega)).op).2 := by
    intro resp₁ hout₁
    rcases hmid_items 0 (by simp) with
      ⟨_, _, _, eD₁, eE₁, heD₁, heE₁, hopD₁, _, houtD₁, houtE₁, _⟩
    have h1lt : H₁.length + 1 < D₄.hist.length := by rw [hD4_hlen]; omega
    have heD1' : D₁.hist[H₁.length + 1]? = some eD₁ := by simpa [hpre_len'] using heD₁
    have hx := hD4_mid_entry 0 (Nat.zero_lt_succ _)
    rw [heD1', List.getElem?_eq_getElem h1lt] at hx
    rw [Option.some.inj hx] at hout₁ ⊢
    rw [houtD₁, Option.some.injEq] at hout₁
    cases hout₁
    rcases hE1_q1_resp with ⟨resp_E1, hE1_out, hE1_eq⟩
    have heE1' : E₁.hist[H₁.length + 1]? = some eE₁ := by simpa [hp_end_len'] using heE₁
    rw [heE1', Option.bind_some, houtE₁, Option.some.injEq] at hE1_out
    cases hE1_out
    rw [hD4_take_pre, hopD₁, hE1_eq]
    exact hdiff1
  rcases validLin_d4_order hL_D (Nat.succ_pos ext.length) hD4_hlen
      hD4_pre_ok hD4_pre_seq hD4_pre_before hD4_mid_ok hD4_mid_seq
      hD4_mid_before_q2 hD4_q2_ok hD4_p_out hD4_p_before_q2 hD4_q1_diff with
    ⟨⟨r_p, hr_pD4⟩, hL_D_eq⟩
  have hrespD4_val :
      respD4 = (O.step (O.fold O.init (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops) op₂).2 := by
    cases hL_D_eq
    have hq2lt : H₁.length + 1 + (ext.length + 1) < D₄.hist.length := by rw [hD4_hlen]; omega
    have hq2len : D₃.hist.length = H₁.length + 1 + (ext.length + 1) := by
      rw [hD3_len, hD2_hist, hD1_len, hpre_len']; simp
    have hq2eq := hentryD4
    rw [hq2len, List.getElem?_eq_getElem hq2lt] at hq2eq
    have hres := validLin_range_resp hL_D hq2lt (by rw [Option.some.inj hq2eq])
    have hmap_pre : (D₄.hist.map OpHistEntry.op).take (H₁.length + 1 + (ext.length + 1)) =
        (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops := by
      refine List.ext_getElem (by simp [SeqHist.ops, hD4_hlen]; omega) (fun a ha1 _ => ?_)
      rw [List.getElem_take, List.getElem_map]
      have hal : a < H₁.length + 1 + (ext.length + 1) := by simp at ha1; omega
      have haD : a < D₄.hist.length := by rw [hD4_hlen]; omega
      by_cases h1 : a < H₁.length
      · rcases hitems₁ a h1 with ⟨_, _, e, he, _, hop, _⟩
        have hde : D₄.hist[a]? = some e := by
          rw [hD4_pre_entry a h1]; exact hD1_pre a e (hpre_pre a e he)
        rw [List.getElem?_eq_getElem haD] at hde
        rw [Option.some.inj hde, hop]
        simp only [SeqHist.ops, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        rw [List.getElem_append_left (by simp [h1])]; simp
      · by_cases hp : a = H₁.length
        · subst hp
          have hx := hD4_p_entry
          rw [List.getElem?_eq_getElem haD] at hx
          rw [Option.some.inj hx, heqD, hD4_e0D]
          simp [SeqHist.ops]
        · have hja : a - (H₁.length + 1) < ext.length + 1 := by omega
          rcases hmid_items (a - (H₁.length + 1)) (by simp; omega) with
            ⟨_, _, _, eD, _, heD, _, hopD, _⟩
          have heqa : H₁.length + 1 + (a - (H₁.length + 1)) = a := by omega
          have heD' : D₁.hist[a]? = some eD := by simpa [hpre_len', heqa] using heD
          have hx := hD4_mid_entry (a - (H₁.length + 1)) hja
          rw [heqa, heD', List.getElem?_eq_getElem haD] at hx
          rw [Option.some.inj hx, hopD]
          by_cases ha0 : a = H₁.length + 1
          · subst ha0
            simp [SeqHist.ops, List.getElem_append_right]
          · have hext_lt : a - (H₁.length + 2) < ext.length := by omega
            have hidx1 : a - (H₁.length + 1) = (a - (H₁.length + 2)) + 1 := by omega
            have hLHS : ((q₁, op₁) :: ext)[a - (H₁.length + 1)].2 = ext[a - (H₁.length + 2)].2 := by
              simp [hidx1]
            rw [hLHS]
            have hidx2 : a - H₁.length = (a - (H₁.length + 2)) + 2 := by omega
            simp only [SeqHist.ops, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega)]
            simp [hidx2]
    rw [hmap_pre, Option.some.inj hq2eq] at hres
    exact hres
  exact ⟨r_p, by rw [hD4_hlen]; omega, hr_pD4, hrespD4_val⟩

/-- **Theorem 2 (Ben-Baruch, Hendler, Rusanovsky 2020 — Necessity of Auxiliary State):**
No weak obstruction-free implementation `A` of a `DoublyPerturbing` object `O` with
`UsesNoAuxState A` can be durably linearizable and detectable (`[BBHR20-S5]`). -/
theorem auxState_necessary_of_doublyPerturbing {N : ℕ} {O : AbsObj} (A : RecImpl N O)
    (hnoaux : UsesNoAuxState A) (hdp : DoublyPerturbing N O)
    (hwof : WeakObstructionFree A) (hdlin : DLinAndDetectable A) : False := by
  rcases hnoaux with ⟨hnonvm, hneArg, hsubArg⟩
  rcases hdp with ⟨p, op_p, H₁, q₁, op₁, ext, hqp1, hdiff1, hnoP, q₂, op₂, hqp2, hdiff2⟩
  let arg₀ : A.Arg := Classical.arbitrary A.Arg
  have hr_init : Reachable A (initExecState A) := ⟨[], rfl⟩
  rcases runSeqHist_from hwof arg₀ H₁ hr_init (fun _ => rfl) with
    ⟨st₁, hr₁, hidle₁, hlen₁, _, _, hitems₁, horder₁⟩
  simp only [initExecState, List.length_nil, Nat.zero_add] at hlen₁ hitems₁ horder₁
  rcases (hwof st₁ hr₁ p (fun r _ => hidle₁ r)).1 (hidle₁ p) op_p arg₀ with
    ⟨k_p, hk_p, st₁_p_end, hrun_p0, hp_end_idle⟩
  have hrun_p := hrun_p0
  have hr₁_p : Reachable A st₁_p_end := hr₁.extend hrun_p0
  rcases Nat.exists_eq_add_of_le' hk_p with ⟨k', hk_eq⟩
  rw [hk_eq, List.replicate_add] at hrun_p
  have hrun_p' : runSched A st₁
      ((.inv p op_p arg₀ :: List.replicate k' (.step p)) ++ [.step p]) = some st₁_p_end := by
    simpa [List.cons_append] using hrun_p
  rw [runSched_append] at hrun_p'
  cases hpre : runSched A st₁ (.inv p op_p arg₀ :: List.replicate k' (.step p)) with
  | none => rw [hpre] at hrun_p'; cases hrun_p'
  | some st_pre =>
      rw [hpre] at hrun_p'
      simp only [runSched] at hrun_p'
      cases hev_last : execEvent A st_pre (.step p) with
      | none => rw [hev_last] at hrun_p'; cases hrun_p'
      | some st_last =>
          rw [hev_last] at hrun_p'; simp only [Option.some.injEq] at hrun_p'; subst st_last
          have hcf_inv_pre : ∃ st₀, execEvent A st₁ (.inv p op_p arg₀) = some st₀ ∧
              runSched A st₀ (List.replicate k' (.step p)) = some st_pre := by
            simp only [runSched] at hpre
            cases hi : execEvent A st₁ (.inv p op_p arg₀) with
            | none => rw [hi] at hpre; cases hpre
            | some st₀ => rw [hi] at hpre; exact ⟨st₀, rfl, hpre⟩
          rcases solo_prefix_running hcf_inv_pre hev_last with
            ⟨⟨pc_ret, hp_pre_run⟩, hpre_frame, _, hpre_len, hpre_pre, hpre_cur⟩
          rcases solo_ret_step_preserves hp_pre_run hev_last hp_end_idle with
            ⟨hsh_eq, hpv_eq, hloc_r, _, _⟩
          rcases solo_inv_outcome_ok hr₁ hrun_p0 hp_end_idle with
            ⟨hp_end_len, hp_end_pre, resp_p1, et_p1_end, hp_end_entry, het_p1_le⟩
          have hp_end_len' : st₁_p_end.hist.length = H₁.length + 1 := by
            rw [← hlen₁]; exact hp_end_len
          have hp_end_entry' : st₁_p_end.hist[H₁.length]? =
              some ⟨H₁.length, p.1, op_p, st₁.time, some (.ok resp_p1), some et_p1_end⟩ := by
            rw [← hlen₁]; exact hp_end_entry
          have hr_pre : Reachable A st_pre := hr₁.extend hpre
          have hidle_end_all : ∀ r : Fin N, st₁_p_end.cfg.status r = .idle := fun r => by
            by_cases hrp : r = p
            · subst hrp; exact hp_end_idle
            · rw [(solo_inv_frame hrun_p0 r hrp).2]; exact hidle₁ r
          have hidle_pre_other : ∀ r : Fin N, r ≠ p → st_pre.cfg.status r = .idle := fun r hrp => by
            rw [(hpre_frame r hrp).2]; exact hidle₁ r
          have hind_pre : IndistOn st_pre.cfg st₁_p_end.cfg (fun r => r ≠ p) := by
            refine ⟨hsh_eq.symm, fun r hrp => ?_⟩
            have h1 := hloc_r r hrp
            have hpv := congrArg (fun f => f r) hpv_eq
            exact ⟨hpv.symm, h1.1.symm, congrArg ProcStatus.visible h1.2.symm⟩
          let H_mid : SeqHist N O := (q₁, op₁) :: ext
          have hnoP_mid : ∀ e ∈ H_mid, e.1 ≠ p := fun e he => by
            simp only [H_mid, List.mem_cons] at he
            rcases he with rfl | he'
            · exact hqp1
            · exact hnoP e he'
          rcases runSeqHist_paired hwof arg₀ p H_mid hnoP_mid hr_pre hr₁_p hind_pre
              hidle_pre_other hidle_end_all with
            ⟨D₁, E₁, hrD₁, hrE₁, hind₁, hD1_priv, hE1_priv, hD1_stat, hidleD₁, hidleE₁,
              hD1_len, hE1_len, hD1_pre, hE1_pre, htD₁, htE₁, hmid_items, hmid_order⟩
          have hE1_map : (E₁.hist.map OpHistEntry.op) =
              (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops := by
            refine List.ext_getElem (by simp [SeqHist.ops, hE1_len, hp_end_len, hlen₁, H_mid]; omega)
              (fun a ha1 _ => ?_)
            simp only [List.getElem_map, SeqHist.ops]
            have ha_len : a < H₁.length + 1 + (ext.length + 1) := by
              simpa [hE1_len, hp_end_len, hlen₁, H_mid] using ha1
            by_cases h1 : a < H₁.length
            · rcases hitems₁ a h1 with ⟨_, _, e, he, _, hop, _, _, _, _, _⟩
              have he' := hE1_pre a e (hp_end_pre a e he)
              have he_eq : E₁.hist[a] = e := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans he')
              rw [he_eq, hop]
              simp [List.getElem_append_left h1]
            · by_cases hp : a = H₁.length
              · subst hp
                have he' := hE1_pre _ _ hp_end_entry'
                have he_eq : E₁.hist[H₁.length] =
                    ⟨H₁.length, p.1, op_p, st₁.time, some (.ok resp_p1), some et_p1_end⟩ :=
                  Option.some.inj ((List.getElem?_eq_getElem _).symm.trans he')
                rw [he_eq]
                simp [List.getElem_append_right le_rfl]
              · have hja : a - (H₁.length + 1) < H_mid.length := by simp [H_mid]; omega
                rcases hmid_items (a - (H₁.length + 1)) hja with
                  ⟨_, _, _, _, eE, _, heE, _, hopE, _, _, _, _, _, _, _, _, _, _⟩
                have heE' : E₁.hist[a]? = some eE := by
                  simpa [hp_end_len', show H₁.length + 1 + (a - (H₁.length + 1)) = a by omega]
                    using heE
                have he_eq : E₁.hist[a] = eE := Option.some.inj ((List.getElem?_eq_getElem _).symm.trans heE')
                rw [he_eq, hopE]
                simp only [H_mid]
                by_cases ha0 : a = H₁.length + 1
                · subst ha0
                  simp [List.getElem_append_right]
                · have hext_lt : a - (H₁.length + 2) < ext.length := by
                    simp [H_mid] at hja; omega
                  have hidx1 : a - (H₁.length + 1) = (a - (H₁.length + 2)) + 1 := by omega
                  have hLHS : ((q₁, op₁) :: ext)[a - (H₁.length + 1)]'hja =
                      ext[a - (H₁.length + 2)]'hext_lt := by
                    simp only [hidx1, List.getElem_cons_succ]
                  rw [hLHS]
                  have hidx2 : a - H₁.length = (a - (H₁.length + 2)) + 2 := by omega
                  simp only [List.append_assoc]
                  rw [List.getElem_append_right (by omega)]
                  simp [hidx2]
          -- Obtain `E₁_q1` response from `E₁`: non-overlapping `.ok` entries `H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext`.
          have hE1_q1_resp : ∃ resp₁, E₁.hist[H₁.length + 1]?.bind OpHistEntry.outcome =
              some (.ok resp₁) ∧
              resp₁ = (O.step (O.fold O.init (H₁.ops ++ [op_p])) op₁).2 := by
            rcases hdlin E₁ hrE₁ with ⟨LE1, hLE1⟩
            have hE1_done : ∀ i (hi : i < E₁.hist.length),
                ∃ resp et, E₁.hist[i].outcome = some (.ok resp) ∧ E₁.hist[i].endTime = some et := by
              intro i hi
              have hi' : i < H₁.length + 1 + H_mid.length := by
                rw [← hp_end_len', ← hE1_len]; exact hi
              by_cases h1 : i < H₁.length
              · rcases hitems₁ i h1 with ⟨r, et, e, he, _, _, hout, hend, _, _, _⟩
                have he' := hE1_pre i e (hp_end_pre i e he)
                have := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he')
                rw [this]; exact ⟨r, et, hout, hend⟩
              · by_cases hp : i = H₁.length
                · subst hp
                  have he' := hE1_pre _ _ hp_end_entry'
                  have := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he')
                  rw [this]; exact ⟨resp_p1, et_p1_end, rfl, rfl⟩
                · rcases hmid_items (i - (H₁.length + 1)) (by omega) with
                    ⟨r, _, etE, _, eE, _, heE, _, _, _, houtE, _, hendE, _, _, _, _, _, _⟩
                  have heE' : E₁.hist[i]? = some eE := by
                    simpa [hp_end_len', show H₁.length + 1 + (i - (H₁.length + 1)) = i by omega]
                      using heE
                  have := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans heE')
                  rw [this]; exact ⟨r, etE, houtE, hendE⟩
            have hE1_seq : ∀ i j (hi : i < E₁.hist.length) (hj : j < E₁.hist.length), i < j →
                ∀ et, E₁.hist[i].endTime = some et → et ≤ E₁.hist[j].invTime := by
              intro i j hi hj hij et het
              have hi' : i < H₁.length + 1 + H_mid.length := by
                rw [← hp_end_len', ← hE1_len]; exact hi
              have hj' : j < H₁.length + 1 + H_mid.length := by
                rw [← hp_end_len', ← hE1_len]; exact hj
              have hm_p := runSched_hist_mono hr₁ hrun_p
              by_cases hi1 : i < H₁.length
              · rcases hitems₁ i hi1 with ⟨_, eti, ei, hei, _, _, _, hendi, _, _, heti_le⟩
                have hei' := hE1_pre i ei (hp_end_pre i ei hei)
                have hiei : E₁.hist[i] = ei := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hei')
                rw [hiei, hendi] at het; cases het
                by_cases hj1 : j < H₁.length
                · rcases hitems₁ j hj1 with ⟨_, _, ej, hej, _, _, _, _, _, _, _⟩
                  have hej' := hE1_pre j ej (hp_end_pre j ej hej)
                  have hjej : E₁.hist[j] = ej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hej')
                  rw [hjej]; exact horder₁ i j hi1 hj1 hij ei ej hei hej et hendi
                · by_cases hjp : j = H₁.length
                  · subst hjp
                    have hej' := hE1_pre _ _ hp_end_entry'
                    have hjej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hej')
                    rw [hjej]; exact heti_le
                  · rcases hmid_items (j - (H₁.length + 1)) (by omega) with
                      ⟨_, _, _, _, eE, _, heE, _, _, _, _, _, _, _, _, _, hinvE, _, _⟩
                    have heE' : E₁.hist[j]? = some eE := by
                      simpa [hp_end_len', show H₁.length + 1 + (j - (H₁.length + 1)) = j by omega]
                        using heE
                    have hjej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans heE')
                    rw [hjej]; exact le_trans heti_le (le_trans hm_p.1 hinvE)
              · by_cases hip : i = H₁.length
                · subst hip
                  have hei' := hE1_pre _ _ hp_end_entry'
                  have hiei := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hei')
                  rw [hiei] at het; cases het
                  rcases hmid_items (j - (H₁.length + 1)) (by omega) with
                    ⟨_, _, _, _, eE, _, heE, _, _, _, _, _, _, _, _, _, hinvE, _, _⟩
                  have heE' : E₁.hist[j]? = some eE := by
                    simpa [hp_end_len', show H₁.length + 1 + (j - (H₁.length + 1)) = j by omega]
                      using heE
                  have hjej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans heE')
                  rw [hjej]; exact le_trans het_p1_le hinvE
                · rcases hmid_items (i - (H₁.length + 1)) (by omega) with
                    ⟨_, etDi, _, eDi, eEi, heDi, heEi, _, _, _, _, hendDi, _, _, _, _, _, _, _⟩
                  rcases hmid_items (j - (H₁.length + 1)) (by omega) with
                    ⟨_, _, _, eDj, eEj, heDj, heEj, _, _, _, _, _, _, _, _, _, _, _, _⟩
                  have heEi' : E₁.hist[i]? = some eEi := by
                    simpa [hp_end_len', show H₁.length + 1 + (i - (H₁.length + 1)) = i by omega]
                      using heEi
                  have heEj' : E₁.hist[j]? = some eEj := by
                    simpa [hp_end_len', show H₁.length + 1 + (j - (H₁.length + 1)) = j by omega]
                      using heEj
                  have hiei := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans heEi')
                  have hjej := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans heEj')
                  have hord := hmid_order (i - (H₁.length + 1)) (j - (H₁.length + 1))
                    (by omega) (by omega) (by omega)
                    eDi eDj eEi eEj heDi heDj heEi heEj etDi et hendDi
                    (by rw [← hiei]; exact het)
                  rw [hjej]; exact hord.2
            have hLE1_eq := validLin_eq_range_of_nonoverlap hLE1 hE1_done hE1_seq
            rw [hLE1_eq] at hLE1
            rcases hmid_items 0 (by simp [H_mid]) with
              ⟨resp₁, _, _, _, eE₁, _, heE₁, _, hopE₁, _, houtE₁, _, _, _, _, _, _, _, _⟩
            have heE1' : E₁.hist[H₁.length + 1]? = some eE₁ := by
              simpa [hp_end_len'] using heE₁
            have hlt1 : H₁.length + 1 < E₁.hist.length := (List.getElem?_eq_some_iff.1 heE1').1
            have heq1 : E₁.hist[H₁.length + 1] = eE₁ :=
              (List.getElem?_eq_getElem hlt1).symm.trans heE1' |> Option.some.inj
            have hres := validLin_range_resp hLE1 hlt1 (by rw [heq1]; exact houtE₁)
            have htake_map : (E₁.hist.map OpHistEntry.op).take (H₁.length + 1) = H₁.ops ++ [op_p] := by
              rw [hE1_map]
              have hops_eq : (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops =
                  H₁.ops ++ (op_p :: op₁ :: ext.ops) := by
                simp [SeqHist.ops, List.append_assoc]
              rw [hops_eq]
              refine List.ext_getElem (by simp [SeqHist.ops]) (fun a ha1 _ => ?_)
              rw [List.getElem_take]
              by_cases ha : a < H₁.length
              · rw [List.getElem_append_left (by simp [SeqHist.ops, ha]),
                  List.getElem_append_left (by simp [SeqHist.ops, ha])]
              · have haeq : a = H₁.length := by simp [SeqHist.ops] at ha1; omega
                subst haeq
                rw [List.getElem_append_right (by simp [SeqHist.ops]),
                  List.getElem_append_right (by simp [SeqHist.ops])]
                simp [SeqHist.ops]
            rw [htake_map, heq1, hopE₁] at hres
            exact ⟨resp₁, by rw [heE1', Option.bind_some, houtE₁], hres⟩
          -- Now invoke 2nd `(p, op_p)` on `E₁` -> `E₁_inv`, crash `D₁` (`D₂`) and `E₁_inv` (`E₂`)!
          cases hinv2 : execEvent A E₁ (.inv p op_p arg₀) with
          | none => simp [execEvent, hidleE₁ p] at hinv2
          | some E₁_inv =>
              cases hcD : execEvent A D₁ .crash with
              | none => simp [execEvent] at hcD
              | some D₂ =>
                  cases hcE : execEvent A E₁_inv .crash with
                  | none => simp [execEvent] at hcE
                  | some E₂ =>
                      have hr_E1_inv : Reachable A E₁_inv :=
                        hrE₁.extend (s := [.inv p op_p arg₀]) (by simp [runSched, hinv2])
                      have hrD₂ : Reachable A D₂ :=
                        hrD₁.extend (s := [.crash]) (by simp [runSched, hcD])
                      have hrE₂ : Reachable A E₂ :=
                        hr_E1_inv.extend (s := [.crash]) (by simp [runSched, hcE])
                      have hD1_p_stat : D₁.cfg.status p = .running op_p arg₀ H₁.length pc_ret := by
                        rw [hD1_stat, hp_pre_run, hlen₁]
                      have hE1_inv_len : E₁_inv.hist.length = E₁.hist.length + 1 := by
                        simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                        rw [← hinv2]; simp
                      have hE1_inv_pre : ∀ (i : ℕ) (e : OpHistEntry O.Op O.Resp),
                          E₁.hist[i]? = some e → E₁_inv.hist[i]? = some e := by
                        intro i e he
                        have hi := (List.getElem?_eq_some_iff.1 he).1
                        simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                        rw [← hinv2]; simpa [List.getElem?_append_left hi] using he
                      have hE1_inv_cur : E₁_inv.hist[E₁.hist.length]? =
                          some ⟨E₁.hist.length, p.1, op_p, E₁.time, none, none⟩ := by
                        simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                        rw [← hinv2]; simp
                      have hD2_cr_p : D₂.cfg.status p = .crashed op_p arg₀ H₁.length := by
                        simp only [execEvent, Option.some.injEq] at hcD; rw [← hcD]; simp [hD1_p_stat]
                      have hE2_cr_p : E₂.cfg.status p = .crashed op_p arg₀ E₁.hist.length := by
                        simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2 hcE
                        rw [← hcE, ← hinv2]; simp [Function.update_self]
                      have hE2_hist : E₂.hist = E₁_inv.hist := by
                        simp only [execEvent, Option.some.injEq] at hcE; rw [← hcE]
                      have hD2_hist : D₂.hist = D₁.hist := by
                        simp only [execEvent, Option.some.injEq] at hcD; rw [← hcD]
                      have hind₂ : IndistOn D₂.cfg E₂.cfg (fun _ => True) := by
                        have hinv_sh : E₁_inv.cfg.shared = E₁.cfg.shared := by
                          simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                          rw [← hinv2]; exact hnonvm.1 p op_p arg₀ E₁.cfg.shared
                        have hinv_pv : E₁_inv.cfg.priv = E₁.cfg.priv := by
                          simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                          rw [← hinv2]; ext r
                          by_cases hrp : r = p
                          · rw [hrp]; simp [Function.update_self, hnonvm.2]
                          · simp [Function.update_of_ne hrp]
                        have hinv_st_other : ∀ r ≠ p, E₁_inv.cfg.status r = E₁.cfg.status r := by
                          intro r hrp
                          simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                          rw [← hinv2]; simp [Function.update_of_ne hrp]
                        refine indistOn_crash ?_ ?_ ?_ hcD hcE
                        · rw [hinv_sh]; exact hind₁.1
                        · intro r
                          by_cases hrp : r = p
                          · rw [hrp, hinv_pv]
                            have hpv' : st_pre.cfg.priv p = st₁_p_end.cfg.priv p :=
                              congrArg (fun f => f p) hpv_eq.symm
                            exact (hD1_priv.trans hpv').trans hE1_priv.symm
                          · rw [hinv_pv]; exact (hind₁.2 r hrp).1
                        · intro r
                          by_cases hrp : r = p
                          · rw [hrp]
                            have h1 : D₁.cfg.status p = .running op_p arg₀ H₁.length pc_ret :=
                              hD1_p_stat
                            have h2 : E₁_inv.cfg.status p =
                                .running op_p arg₀ E₁.hist.length A.opInitPC := by
                              simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                              rw [← hinv2]; simp [Function.update_self]
                            rw [h1, h2]
                            simp [ProcStatus.afterCrashVisible]
                          · have h1 := hidleD₁ r hrp
                            have h2 := hinv_st_other r hrp
                            rw [h2, hidleE₁ r, h1]
                      have hidleD2_other : ∀ r : Fin N, r ≠ p → D₂.cfg.status r = .idle :=
                        fun r hrp => by
                          simp only [execEvent, Option.some.injEq] at hcD; rw [← hcD]
                          simp [hidleD₁ r hrp]
                      have hidleE2_other : ∀ r : Fin N, r ≠ p → E₂.cfg.status r = .idle :=
                        fun r hrp => by
                          simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2 hcE
                          rw [← hcE, ← hinv2]; simp [Function.update_of_ne hrp, hidleE₁ r]
                      -- Recover `p` in `D₂` (`D₃`) and mirror in `E₂` (`E₃`).
                      rcases (hwof D₂ hrD₂ p hidleD2_other).2.2
                          ⟨op_p, arg₀, H₁.length, hD2_cr_p⟩ with
                        ⟨k_rec, _, D₃, hrun_recD, hp_doneD⟩
                      let s_rec : List (SchedEvent N O.Op A.Arg) :=
                        SchedEvent.recover p :: List.replicate k_rec (.step p)
                      have honly_rec :
                          IsOnlyOn (Op := O.Op) (Arg := A.Arg) (fun _ => True) s_rec := by
                        intro ev hev
                        simp only [s_rec, List.mem_cons, List.mem_replicate] at hev
                        rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨p, rfl, trivial⟩
                      have honly_rec_p :
                          IsOnlyOn (Op := O.Op) (Arg := A.Arg) (fun r => r = p) s_rec := by
                        intro ev hev
                        simp only [s_rec, List.mem_cons, List.mem_replicate] at hev
                        rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨p, rfl, rfl⟩
                      rcases indistOn_runSched honly_rec hind₂ hrun_recD with
                        ⟨E₃, hrun_recE, hind₃, _⟩
                      have hrD₃ : Reachable A D₃ := hrD₂.extend hrun_recD
                      have hrE₃ : Reachable A E₃ := hrE₂.extend hrun_recE
                      have hp_doneE : E₃.cfg.status p = .idle := by
                        have := (hind₃.2 p trivial).2.2
                        cases h : E₃.cfg.status p <;>
                          simp [hp_doneD, h, ProcStatus.visible] at this ⊢
                      have hidleD3 : ∀ r : Fin N, D₃.cfg.status r = .idle := fun r => by
                        by_cases hrp : r = p
                        · subst hrp; exact hp_doneD
                        · rcases indistOn_runSched honly_rec_p
                              ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩ hrun_recD with ⟨_, _, _, hfr_D⟩
                          rw [(hfr_D r hrp).2.2.2.2.1]; exact hidleD2_other r hrp
                      have hidleE3 : ∀ r : Fin N, E₃.cfg.status r = .idle := fun r => by
                        by_cases hrp : r = p
                        · subst hrp; exact hp_doneE
                        · rcases indistOn_runSched honly_rec_p
                              ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩ hrun_recE with ⟨_, _, _, hfr_E⟩
                          rw [(hfr_E r hrp).2.2.2.2.1]; exact hidleE2_other r hrp
                      rcases solo_recover_outcome_some hrD₂ hD2_cr_p hrun_recD hp_doneD with
                        ⟨hD3_len, hD3_other, _, e0D, e'D, out_pD, et_pD, he0D, he'D, heqD, hetD3⟩
                      rcases solo_recover_outcome_some hrE₂ hE2_cr_p hrun_recE hp_doneE with
                        ⟨hE3_len, hE3_other, _, e0E, e'E, out_pE, et_pE, he0E, he'E, heqE, hetE3⟩
                      have hout_rec_eq : out_pD = out_pE := by
                        have hd_out :
                            (D₃.hist[H₁.length]?).bind OpHistEntry.outcome = some out_pD := by
                          rw [he'D, heqD]; rfl
                        have he_out :
                            (E₃.hist[E₁.hist.length]?).bind OpHistEntry.outcome = some out_pE := by
                          rw [he'E, heqE]; rfl
                        have hsplitD : ∃ D_m, execEvent A D₂ (.recover p) = some D_m ∧
                            runSched A D_m (List.replicate k_rec (.step p)) = some D₃ := by
                          simp only [runSched] at hrun_recD
                          cases h : execEvent A D₂ (.recover p) with
                          | none => rw [h] at hrun_recD; cases hrun_recD
                          | some x => rw [h] at hrun_recD; exact ⟨x, rfl, hrun_recD⟩
                        have hsplitE : ∃ E_m, execEvent A E₂ (.recover p) = some E_m ∧
                            runSched A E_m (List.replicate k_rec (.step p)) = some E₃ := by
                          simp only [s_rec, runSched] at hrun_recE
                          cases h : execEvent A E₂ (.recover p) with
                          | none => rw [h] at hrun_recE; cases hrun_recE
                          | some x => rw [h] at hrun_recE; exact ⟨x, rfl, hrun_recE⟩
                        rcases hsplitD with ⟨D_m, hrecD, hrepD⟩
                        rcases hsplitE with ⟨E_m, hrecE, hrepE⟩
                        have hind_m : IndistOn D_m.cfg E_m.cfg (fun _ => True) := by
                          rcases indistOn_execEvent (Q := fun _ => True) hind₂
                              (ev := .recover p) rfl trivial hrecD with ⟨E_m', heE', hind', _⟩
                          have hEq := Option.some.inj (heE'.symm.trans hrecE)
                          exact hEq ▸ hind'
                        have hDm_len : D_m.hist.length = D₂.hist.length := by
                          simp only [execEvent, hD2_cr_p, Option.some.injEq] at hrecD
                          rw [← hrecD]
                        have hEm_len : E_m.hist.length = E₂.hist.length := by
                          simp only [execEvent, hE2_cr_p, Option.some.injEq] at hrecE
                          rw [← hrecE]
                        have heq_rec := indistOn_solo_replicate_outcome (Q := fun _ => True)
                          (p := p) trivial k_rec hind_m (id₁ := H₁.length) (id₂ := E₁.hist.length)
                          (by simp only [execEvent, hD2_cr_p, Option.some.injEq] at hrecD
                              rw [← hrecD]; simp [Function.update_self, ProcStatus.opId?])
                          (by simp only [execEvent, hE2_cr_p, Option.some.injEq] at hrecE
                              rw [← hrecE]; simp [Function.update_self, ProcStatus.opId?])
                          (by rw [hDm_len, hD2_hist, hD1_len]; omega)
                          (by rw [hEm_len, hE2_hist, hE1_inv_len]; omega)
                          hrepD hrepE hp_doneD
                        rw [hd_out, he_out] at heq_rec
                        exact Option.some.inj heq_rec
                      -- Execute `(q₂, op₂)` on `D₃` (`D₄`) and mirror on `E₃` (`E₄`).
                      rcases (hwof D₃ hrD₃ q₂ (fun r _ => hidleD3 r)).1
                          (hidleD3 q₂) op₂ arg₀ with
                        ⟨k_q2, _, D₄, hrun_q2D, hdone_q2D⟩
                      let s_q2 := SchedEvent.inv q₂ op₂ arg₀ :: List.replicate k_q2 (.step q₂)
                      have honly_q2 :
                          IsOnlyOn (Op := O.Op) (Arg := A.Arg) (fun _ => True) s_q2 := by
                        intro ev hev
                        simp only [s_q2, List.mem_cons, List.mem_replicate] at hev
                        rcases hev with rfl | ⟨_, rfl⟩ <;> exact ⟨q₂, rfl, trivial⟩
                      rcases indistOn_runSched honly_q2 hind₃ hrun_q2D with
                        ⟨E₄, hrun_q2E, hind₄, _⟩
                      have hrD₄ : Reachable A D₄ := hrD₃.extend hrun_q2D
                      have hrE₄ : Reachable A E₄ := hrE₃.extend hrun_q2E
                      have hdone_q2E : E₄.cfg.status q₂ = .idle := by
                        have := (hind₄.2 q₂ trivial).2.2
                        cases h : E₄.cfg.status q₂ <;>
                          simp [hdone_q2D, h, ProcStatus.visible] at this ⊢
                      rcases solo_inv_outcome_ok hrD₃ hrun_q2D hdone_q2D with
                        ⟨hD4_len, hD4_pre, respD4, etD4, hentryD4, hetD4⟩
                      rcases solo_inv_outcome_ok hrE₃ hrun_q2E hdone_q2E with
                        ⟨hE4_len, hE4_pre, respE4, etE4, hentryE4, hetE4⟩
                      have hresp4_eq : respD4 = respE4 := by
                        have heq := indistOn_solo_inv_outcome (Q := fun _ => True) (p := q₂)
                          trivial op₂ arg₀ k_q2 hind₃ hrun_q2D hrun_q2E hdone_q2D
                        rw [hentryD4, hentryE4, Option.bind_some, Option.bind_some] at heq
                        injection heq with h1; injection h1
                      have hm_recD := runSched_hist_mono hrD₂ hrun_recD
                      have hm_recE := runSched_hist_mono hrE₂ hrun_recE
                      have hcD_time : D₁.time < D₂.time := by
                        simp only [execEvent, Option.some.injEq] at hcD; rw [← hcD]; simp
                      have hcE_time : E₁_inv.time < E₂.time := by
                        simp only [execEvent, Option.some.injEq] at hcE; rw [← hcE]; simp
                      have hinv2_time : E₁.time < E₁_inv.time := by
                        simp only [execEvent, hidleE₁ p, Option.some.injEq] at hinv2
                        rw [← hinv2]; simp
                      -- Apply `validLin_d4_order` to `D₄.hist` via `auxState_d4_witness`.
                      rcases auxState_d4_witness hdlin hdiff1 hr₁ hlen₁ hitems₁ horder₁ hpre
                          hpre_len hpre_pre hpre_cur hp_end_len' hD1_len hD1_pre htD₁ hmid_items
                          hmid_order hE1_q1_resp hcD_time hD2_hist hm_recD.1 hD3_len hD3_other
                          he0D he'D heqD hetD3 hrD₄ hD4_len hD4_pre hentryD4 with
                        ⟨r_p, hD4_hlt, hr_pD4, hrespD4_val⟩
                      -- Recover `out_pE = .ok r_p`, so all entries in `E₄.hist` succeed in order!
                      have hout_pE_ok : out_pE = .ok r_p := by
                        have hx := hD4_pre _ e'D he'D
                        rw [List.getElem?_eq_getElem hD4_hlt] at hx
                        have hr_p' : (D₄.hist[H₁.length]'hD4_hlt).outcome = some (.ok r_p) := hr_pD4
                        rw [Option.some.inj hx, heqD] at hr_p'
                        dsimp only at hr_p'
                        rw [← hout_rec_eq]; exact Option.some.inj hr_p'
                      rcases hdlin E₄ hrE₄ with ⟨L_E, hL_E⟩
                      have hE4_hlen :
                          E₄.hist.length = H₁.length + 1 + (ext.length + 1) + 2 := by
                        rw [hE4_len, hE3_len, hE2_hist, hE1_inv_len, hE1_len, hp_end_len']; simp [H_mid]
                      have hm_E1_len : E₁.hist.length = H₁.length + 1 + (ext.length + 1) := by
                        rw [hE1_len, hp_end_len']; simp [H_mid]
                      have hE4_pre_entry : ∀ i (hi : i < E₁.hist.length),
                          E₄.hist[i]? = E₁.hist[i]? := fun i hi => by
                        have hhi : i < E₃.hist.length := by rw [hE3_len, hE2_hist, hE1_inv_len]; omega
                        have h3 : E₃.hist[i]? = E₂.hist[i]? := hE3_other i (by omega)
                        rw [hE2_hist] at h3
                        have h4 := hE4_pre i E₃.hist[i] (by rw [← List.getElem?_eq_getElem hhi])
                        rw [← List.getElem?_eq_getElem hhi, h3,
                          hE1_inv_pre i E₁.hist[i] (by rw [← List.getElem?_eq_getElem hi]),
                          ← List.getElem?_eq_getElem hi] at h4
                        exact h4
                      have hE4_p2_entry : E₄.hist[E₁.hist.length]? = some e'E :=
                        hE4_pre _ e'E he'E
                      have hE4_e0E :
                          e0E = ⟨E₁.hist.length, p.1, op_p, E₁.time, none, none⟩ := by
                        rw [hE2_hist, hE1_inv_cur] at he0E; exact (Option.some.inj he0E).symm
                      have hE4_done : ∀ i (hi : i < E₄.hist.length),
                          ∃ resp et, E₄.hist[i].outcome = some (.ok resp) ∧
                            E₄.hist[i].endTime = some et := fun i hi => by
                        by_cases h1 : i < E₁.hist.length
                        · have hx := hE4_pre_entry i h1
                          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1] at hx
                          rw [Option.some.inj hx]
                          by_cases ha : i < H₁.length
                          · rcases hitems₁ i ha with ⟨r, et, e, he, _, _, hout, het, _, _, _⟩
                            have he' := hE1_pre i e (hp_end_pre i e he)
                            rw [List.getElem?_eq_getElem h1] at he'
                            rw [Option.some.inj he']; exact ⟨r, et, hout, het⟩
                          · by_cases hp : i = H₁.length
                            · subst hp
                              have he' := hE1_pre _ _ hp_end_entry'
                              rw [List.getElem?_eq_getElem h1] at he'
                              rw [Option.some.inj he']; exact ⟨resp_p1, et_p1_end, rfl, rfl⟩
                            · have h1_mid : i < H₁.length + 1 + (ext.length + 1) := by
                                rw [← hm_E1_len]; exact h1
                              rcases hmid_items (i - (H₁.length + 1)) (by omega) with
                                ⟨r, _, etE, _, eE, _, heE, _, _, _, houtE, _, hendE, _⟩
                              have heqa : H₁.length + 1 + (i - (H₁.length + 1)) = i := by omega
                              have heE' : E₁.hist[i]? = some eE := by
                                simpa [hp_end_len, hlen₁, heqa] using heE
                              rw [List.getElem?_eq_getElem h1] at heE'
                              rw [Option.some.inj heE']; exact ⟨r, etE, houtE, hendE⟩
                        · by_cases hp2 : i = E₁.hist.length
                          · subst hp2
                            have hx := hE4_p2_entry
                            rw [List.getElem?_eq_getElem hi] at hx
                            rw [Option.some.inj hx, heqE, hout_pE_ok]
                            exact ⟨r_p, et_pE, rfl, rfl⟩
                          · have hq2eq_idx : i = E₃.hist.length := by
                              rw [hE3_len, hE2_hist, hE1_inv_len]; omega
                            subst hq2eq_idx
                            have hx := hentryE4
                            rw [List.getElem?_eq_getElem hi] at hx
                            rw [Option.some.inj hx]; exact ⟨respE4, etE4, rfl, rfl⟩
                      have hE4_seq : ∀ i j (hi : i < E₄.hist.length)
                          (hj : j < E₄.hist.length), i < j → ∀ et,
                          E₄.hist[i].endTime = some et → et ≤ E₄.hist[j].invTime :=
                        fun i j hi hj hij et het => by
                          have hpre_et_le : ∀ a (ha : a < E₁.hist.length) eta,
                              E₁.hist[a].endTime = some eta → eta ≤ E₁.time := fun a ha eta heta => by
                            by_cases h1 : a < H₁.length
                            · rcases hitems₁ a h1 with ⟨_, eta', ea, hea, _, _, _, heta', _, _, hle⟩
                              have hea' := hE1_pre a ea (hp_end_pre a ea hea)
                              rw [List.getElem?_eq_getElem ha] at hea'
                              rw [Option.some.inj hea', heta', Option.some.injEq] at heta
                              subst heta
                              exact le_trans hle (le_trans (runSched_hist_mono hr₁ hrun_p).1 htE₁)
                            · by_cases hp : a = H₁.length
                              · subst hp
                                have hea' := hE1_pre _ _ hp_end_entry'
                                rw [List.getElem?_eq_getElem ha] at hea'
                                rw [Option.some.inj hea'] at heta; cases heta
                                exact le_trans het_p1_le htE₁
                              · have ha_mid : a < H₁.length + 1 + (ext.length + 1) := by
                                  rw [← hm_E1_len]; exact ha
                                rcases hmid_items (a - (H₁.length + 1)) (by simp [H_mid]; omega) with
                                  ⟨_, _, etaE, _, eaE, _, heaE, _, _, _, _, _, hetaE, _, _, _, _, _, hle⟩
                                have heqa : H₁.length + 1 + (a - (H₁.length + 1)) = a := by omega
                                have hea' : E₁.hist[a]? = some eaE := by
                                  simpa [hp_end_len, hlen₁, heqa] using heaE
                                rw [List.getElem?_eq_getElem ha] at hea'
                                rw [Option.some.inj hea', hetaE, Option.some.injEq] at heta
                                subst heta; exact hle
                          have hm_E3 : E₁.time ≤ E₃.time :=
                            le_trans (Nat.le_of_lt hinv2_time)
                              (le_trans (Nat.le_of_lt hcE_time) hm_recE.1)
                          by_cases hi1 : i < E₁.hist.length
                          · have hxi := hE4_pre_entry i hi1
                            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1] at hxi
                            rw [Option.some.inj hxi] at het
                            have heti_le := hpre_et_le i hi1 et het
                            by_cases hj1 : j < E₁.hist.length
                            · have hxj := hE4_pre_entry j hj1
                              rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1] at hxj
                              rw [Option.some.inj hxj]
                              by_cases ha : i < H₁.length
                              · rcases hitems₁ i ha with ⟨_, eti, ei, hei, _, _, _, hendi, _, _, hle_i⟩
                                have hei' := hE1_pre i ei (hp_end_pre i ei hei)
                                rw [List.getElem?_eq_getElem hi1] at hei'
                                rw [Option.some.inj hei', hendi, Option.some.injEq] at het
                                subst het
                                by_cases hja : j < H₁.length
                                · rcases hitems₁ j hja with ⟨_, _, ej, hej, _⟩
                                  have hej' := hE1_pre j ej (hp_end_pre j ej hej)
                                  rw [List.getElem?_eq_getElem hj1] at hej'
                                  rw [Option.some.inj hej']
                                  exact horder₁ i j ha hja hij ei ej hei hej eti hendi
                                · by_cases hjp : j = H₁.length
                                  · subst hjp
                                    have hej' := hE1_pre _ _ hp_end_entry'
                                    rw [List.getElem?_eq_getElem hj1] at hej'
                                    rw [Option.some.inj hej']; exact hle_i
                                  · have hj_mid : j < H₁.length + 1 + (ext.length + 1) := by
                                      rw [← hm_E1_len]; exact hj1
                                    rcases hmid_items (j - (H₁.length + 1)) (by simp [H_mid]; omega) with
                                      ⟨_, _, _, _, eEj, _, heEj, _, _, _, _, _, _, _, _, _, hinvj, _⟩
                                    have heqa : H₁.length + 1 + (j - (H₁.length + 1)) = j := by
                                      omega
                                    have hej' : E₁.hist[j]? = some eEj := by
                                      simpa [hp_end_len, hlen₁, heqa] using heEj
                                    rw [List.getElem?_eq_getElem hj1] at hej'
                                    rw [Option.some.inj hej']
                                    exact le_trans hle_i
                                      (le_trans (runSched_hist_mono hr₁ hrun_p).1 hinvj)
                              · by_cases hip : i = H₁.length
                                · subst hip
                                  have hei' := hE1_pre _ _ hp_end_entry'
                                  rw [List.getElem?_eq_getElem hi1] at hei'
                                  rw [Option.some.inj hei'] at het; cases het
                                  have hj_mid : j < H₁.length + 1 + (ext.length + 1) := by
                                    rw [← hm_E1_len]; exact hj1
                                  rcases hmid_items (j - (H₁.length + 1)) (by simp [H_mid]; omega) with
                                    ⟨_, _, _, _, eEj, _, heEj, _, _, _, _, _, _, _, _, _, hinvj, _⟩
                                  have heqa : H₁.length + 1 + (j - (H₁.length + 1)) = j := by omega
                                  have hej' : E₁.hist[j]? = some eEj := by
                                    simpa [hp_end_len, hlen₁, heqa] using heEj
                                  rw [List.getElem?_eq_getElem hj1] at hej'
                                  rw [Option.some.inj hej']; exact le_trans het_p1_le hinvj
                                · have hi_mid : i < H₁.length + 1 + (ext.length + 1) := by
                                    rw [← hm_E1_len]; exact hi1
                                  have hj_mid : j < H₁.length + 1 + (ext.length + 1) := by
                                    rw [← hm_E1_len]; exact hj1
                                  rcases hmid_items (i - (H₁.length + 1)) (by simp [H_mid]; omega) with
                                    ⟨_, etDi, _, eDi, eEi, heDi, heEi, _, _, _, _, hendDi, _, _⟩
                                  rcases hmid_items (j - (H₁.length + 1)) (by simp [H_mid]; omega) with
                                    ⟨_, _, _, eDj, eEj, heDj, heEj, _⟩
                                  have heqi : H₁.length + 1 + (i - (H₁.length + 1)) = i := by omega
                                  have heqj : H₁.length + 1 + (j - (H₁.length + 1)) = j := by omega
                                  have hei' : E₁.hist[i]? = some eEi := by
                                    simpa [hp_end_len, hlen₁, heqi] using heEi
                                  have hej' : E₁.hist[j]? = some eEj := by
                                    simpa [hp_end_len, hlen₁, heqj] using heEj
                                  rw [List.getElem?_eq_getElem hi1] at hei'
                                  rw [List.getElem?_eq_getElem hj1] at hej'
                                  rw [Option.some.inj hei'] at het
                                  rw [Option.some.inj hej']
                                  exact (hmid_order (i - (H₁.length + 1)) (j - (H₁.length + 1))
                                    (by simp [H_mid]; omega) (by simp [H_mid]; omega) (by omega)
                                    eDi eDj eEi eEj heDi heDj heEi heEj etDi et hendDi het).2
                            · by_cases hj2 : j = E₁.hist.length
                              · subst hj2
                                have hxj := hE4_p2_entry
                                rw [List.getElem?_eq_getElem hj] at hxj
                                rw [Option.some.inj hxj, heqE, hE4_e0E]
                                exact heti_le
                              · have hq2_idx : j = E₃.hist.length := by
                                  rw [hE3_len, hE2_hist, hE1_inv_len]; omega
                                subst hq2_idx
                                have hxj := hentryE4
                                rw [List.getElem?_eq_getElem hj] at hxj
                                rw [Option.some.inj hxj]; dsimp only
                                exact le_trans heti_le hm_E3
                          · have hi2 : i = E₁.hist.length := by
                              rw [hE4_len, hE3_len, hE2_hist, hE1_inv_len] at hj; omega
                            subst hi2
                            have hj_idx : j = E₃.hist.length := by
                              rw [hE3_len, hE2_hist, hE1_inv_len]; omega
                            subst hj_idx
                            have hxi := hE4_p2_entry
                            rw [List.getElem?_eq_getElem hi] at hxi
                            rw [Option.some.inj hxi, heqE] at het; cases het
                            have hxj := hentryE4
                            rw [List.getElem?_eq_getElem hj] at hxj
                            rw [Option.some.inj hxj]; dsimp only
                            exact hetE3
                      have hLE4_eq := validLin_eq_range_of_nonoverlap hL_E hE4_done hE4_seq
                      cases hLE4_eq
                      have hq2E_lt : E₁.hist.length + 1 < E₄.hist.length := by omega
                      have hq2E_idx : E₃.hist.length = E₁.hist.length + 1 := by
                        rw [hE3_len, hE2_hist, hE1_inv_len]
                      have hq2E_entry : E₄.hist[E₁.hist.length + 1]? =
                          some ⟨E₁.hist.length + 1, q₂.1, op₂, E₃.time,
                            some (.ok respE4), some etE4⟩ := by
                        simpa [hq2E_idx] using hentryE4
                      rw [List.getElem?_eq_getElem hq2E_lt] at hq2E_entry
                      have hresE4 := validLin_range_resp hL_E hq2E_lt
                        (by rw [Option.some.inj hq2E_entry])
                      have hE4_map_pre :
                          (E₄.hist.map OpHistEntry.op).take (E₁.hist.length + 1) =
                          (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops ++ [op_p] := by
                        have hpre_take :
                            (E₄.hist.map OpHistEntry.op).take E₁.hist.length =
                            (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops := by
                          rw [← hE1_map]
                          refine List.ext_getElem (by simp; omega) (fun a ha1 _ => ?_)
                          have hal : a < E₁.hist.length := by simp at ha1; exact ha1.1
                          rw [List.getElem_take, List.getElem_map, List.getElem_map]
                          have hx := hE4_pre_entry a hal
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem hal] at hx
                          rw [Option.some.inj hx]
                        refine List.ext_getElem
                          (by simp [SeqHist.ops, hm_E1_len]; omega) (fun a ha1 _ => ?_)
                        rw [List.getElem_take, List.getElem_map]
                        have hal : a < E₁.hist.length + 1 := by
                          simp at ha1; exact Nat.lt_succ_of_le ha1.1
                        by_cases h1 : a < E₁.hist.length
                        · have h1' : a < (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops.length := by
                            simp [SeqHist.ops]; omega
                          have hx := hE4_pre_entry a h1
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem h1] at hx
                          have hE_at := congrArg (fun l => l[a]?) hE1_map
                          simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
                            List.getElem?_eq_getElem h1', Option.map_some, Option.some.injEq] at hE_at
                          rw [Option.some.inj hx, hE_at, List.getElem_append_left h1']
                        · have haeq : a = E₁.hist.length := by omega
                          subst haeq
                          have hx := hE4_p2_entry
                          rw [List.getElem?_eq_getElem (by omega)] at hx
                          rw [Option.some.inj hx, heqE, hE4_e0E]
                          have hlen_ops :
                              (H₁ ++ [(p, op_p), (q₁, op₁)] ++ ext).ops.length =
                                E₁.hist.length := by
                            simp [SeqHist.ops, hm_E1_len]; omega
                          rw [List.getElem_append_right (le_of_eq hlen_ops)]
                          simp
                      rw [hE4_map_pre, Option.some.inj hq2E_entry] at hresE4
                      rw [hrespD4_val, hresE4] at hresp4_eq
                      exact hdiff2 hresp4_eq.symm

end Theorem2AuxState

/-! ## Section 3: Concrete Doubly-Perturbing Objects and `MaxReg` / `{0, 1}` Sharpness (`[BBHR20-E4]`) -/

section ConcreteDoublyPerturbing

/-- Helper: executing a list of operations on `maxRegAbsObj` never decreases the state. -/
private theorem maxReg_fold_ge (s : ℕ) (l : List MaxRegOp) :
    s ≤ (maxRegAbsObj.fold s l : ℕ) := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons op tl ih =>
      cases op with
      | writeMax v =>
          exact le_trans (le_max_left s v) (ih (max s v))
      | read =>
          exact ih s

/-- Helper: nil-list evaluation of `AbsObj.fold`. -/
private theorem absObj_fold_nil (O : AbsObj) (s : O.State) : O.fold s [] = s := rfl

/-- Helper: cons evaluation of `AbsObj.fold`. -/
private theorem absObj_fold_cons (O : AbsObj) (s : O.State) (op : O.Op) (ops : List O.Op) :
    O.fold s (op :: ops) = O.fold (O.step s op).1 ops := rfl

/-- Helper: state `1` is absorbing for `boundedCounterAbsObj 1`. -/
private theorem boundedCounter_one_absorbing (l : List (boundedCounterAbsObj 1).Op) :
    (boundedCounterAbsObj 1).fold ((1 : ℕ) : (boundedCounterAbsObj 1).State) l =
      ((1 : ℕ) : (boundedCounterAbsObj 1).State) := by
  induction l with
  | nil => rfl
  | cons op tl ih =>
      cases op with
      | inc => exact ih
      | read => exact ih

/-- Helper: every reachable state of `boundedCounterAbsObj 0` starting from `0` is `0`. -/
private theorem boundedCounter_zero_const (l : List (boundedCounterAbsObj 0).Op) :
    (boundedCounterAbsObj 0).fold (boundedCounterAbsObj 0).init l =
      (boundedCounterAbsObj 0).init := by
  induction l with
  | nil => rfl
  | cons op tl ih =>
      cases op with
      | inc => exact ih
      | read => exact ih

/-- **Lemma 3 (`[BBHR20-L3]`):** A multi-valued read/write register over a domain with two
distinct values `v₀ ≠ v₁` (for `N ≥ 2` processes) is `DoublyPerturbing`. -/
theorem rwAbsObj_doublyPerturbing {N : ℕ} (hN : 2 ≤ N) {Val : Type}
    (v₀ v₁ : Val) (hne : v₀ ≠ v₁) :
    DoublyPerturbing N (rwAbsObj Val v₀) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have hv := congrArg Fin.val h; dsimp [p, q] at hv; omega
  refine ⟨p, .write v₁, [], q, .read, [(q, .write v₀)], hqp, ?_, ?_, ?_⟩
  · intro h
    have h' : RWOutcome.readVal v₁ = RWOutcome.readVal v₀ := h
    cases h'; exact hne rfl
  · intro e he
    simp only [List.mem_singleton] at he
    rw [he]; exact hqp
  · refine ⟨q, .read, hqp, ?_⟩
    intro h
    have h' : RWOutcome.readVal v₁ = RWOutcome.readVal v₀ := h
    cases h'; exact hne rfl

/-- **Lemma 4 (`[BBHR20-L4]`):** For any process count `N`, `maxRegAbsObj` over `ℕ` is NOT
`DoublyPerturbing`. Intuitively, once `writeMax v` executes once, any later `writeMax v` finds
state `≥ v` by monotonicity (`maxReg_fold_ge`) and cannot change any response. -/
theorem maxRegAbsObj_not_doublyPerturbing (N : ℕ) :
    ¬ DoublyPerturbing N maxRegAbsObj := by
  rintro ⟨p, op_p, H₁, q₁, op₁, ext, _, hdiff1, _, q₂, op₂, _, hdiff2⟩
  cases op_p with
  | read =>
      let rop : maxRegAbsObj.Op := MaxRegOp.read
      have heq : maxRegAbsObj.fold maxRegAbsObj.init (H₁.ops ++ [rop]) =
          maxRegAbsObj.fold maxRegAbsObj.init H₁.ops := by
        exact (AbsObj.fold_append (O := maxRegAbsObj) maxRegAbsObj.init H₁.ops [rop]).trans rfl
      change ((maxRegAbsObj.step
        (maxRegAbsObj.fold maxRegAbsObj.init (H₁.ops ++ [rop])) op₁).2 ≠
        (maxRegAbsObj.step
          (maxRegAbsObj.fold maxRegAbsObj.init H₁.ops) op₁).2) at hdiff1
      rw [heq] at hdiff1
      exact hdiff1 rfl
  | writeMax v =>
      let wop : maxRegAbsObj.Op := MaxRegOp.writeMax v
      let s₁ : ℕ := maxRegAbsObj.fold maxRegAbsObj.init H₁.ops
      have hge1 : v ≤ max s₁ v := le_max_right s₁ v
      let tail : SeqHist N maxRegAbsObj := (q₁, op₁) :: ext
      let H₂ : SeqHist N maxRegAbsObj := H₁ ++ [(p, wop), (q₁, op₁)] ++ ext
      have hH2 : H₂.ops = H₁.ops ++ (wop :: tail.ops) := by
        simp [H₂, tail, SeqHist.ops, List.append_assoc]
      have hfold_split : maxRegAbsObj.fold maxRegAbsObj.init H₂.ops =
          maxRegAbsObj.fold ((max s₁ v : ℕ) : maxRegAbsObj.State) tail.ops := by
        rw [hH2, AbsObj.fold_append (O := maxRegAbsObj), absObj_fold_cons (O := maxRegAbsObj)]
        rfl
      have hge2 : v ≤ (maxRegAbsObj.fold maxRegAbsObj.init H₂.ops : ℕ) := by
        rw [hfold_split]
        exact le_trans hge1 (maxReg_fold_ge (max s₁ v) tail.ops)
      have hstep_eq : maxRegAbsObj.fold maxRegAbsObj.init (H₂.ops ++ [wop]) =
          maxRegAbsObj.fold maxRegAbsObj.init H₂.ops := by
        rw [AbsObj.fold_append (O := maxRegAbsObj)]
        change @Eq ℕ (max (maxRegAbsObj.fold maxRegAbsObj.init H₂.ops : ℕ) v)
          (maxRegAbsObj.fold maxRegAbsObj.init H₂.ops : ℕ)
        exact Nat.max_eq_left hge2
      change ((maxRegAbsObj.step
        (maxRegAbsObj.fold maxRegAbsObj.init (H₂.ops ++ [wop])) op₂).2 ≠
        (maxRegAbsObj.step
          (maxRegAbsObj.fold maxRegAbsObj.init H₂.ops) op₂).2) at hdiff2
      rw [hstep_eq] at hdiff2
      exact hdiff2 rfl

/-- **Lemma 5 (`[BBHR20-L5]`):** A saturating bounded counter with `2 ≤ maxVal` (domain size
`≥ 3`, supporting `{0, 1, 2}`) is `DoublyPerturbing` for `N ≥ 2` processes. -/
theorem boundedCounterAbsObj_doublyPerturbing {N : ℕ} (hN : 2 ≤ N)
    {maxVal : ℕ} (hmax : 2 ≤ maxVal) :
    DoublyPerturbing N (boundedCounterAbsObj maxVal) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have hv := congrArg Fin.val h; dsimp [p, q] at hv; omega
  refine ⟨p, .inc, [], q, .read, [], hqp, ?_, (fun _ h => by cases h), ?_⟩
  · intro h
    have h' : CounterResp.readVal (min (0 + 1) maxVal) = CounterResp.readVal 0 := h
    rw [Nat.min_eq_left (by omega : 0 + 1 ≤ maxVal)] at h'
    cases h'
  · refine ⟨q, .read, hqp, ?_⟩
    intro h
    have h' : CounterResp.readVal (min (min (0 + 1) maxVal + 1) maxVal) =
        CounterResp.readVal (min (0 + 1) maxVal) := h
    rw [Nat.min_eq_left (by omega : 0 + 1 ≤ maxVal),
      Nat.min_eq_left (by omega : 1 + 1 ≤ maxVal)] at h'
    cases h'

/-- **Sharpness Bound (`[BBHR20-E4]`):** `boundedCounterAbsObj maxVal` with `maxVal ≤ 1` is NOT
`DoublyPerturbing` for any `N` (matching `{0, 1}` counter sharpness against `2 ≤ maxVal`). -/
theorem boundedCounterAbsObj_le_one_not_doublyPerturbing (N : ℕ)
    {maxVal : ℕ} (hmax : maxVal ≤ 1) :
    ¬ DoublyPerturbing N (boundedCounterAbsObj maxVal) := by
  rintro ⟨p, op_p, H₁, q₁, op₁, ext, _, hdiff1, _, q₂, op₂, _, hdiff2⟩
  cases op_p with
  | read =>
      let rop : (boundedCounterAbsObj maxVal).Op := CounterOp.read
      have heq : (boundedCounterAbsObj maxVal).fold (boundedCounterAbsObj maxVal).init
          (H₁.ops ++ [rop]) =
          (boundedCounterAbsObj maxVal).fold (boundedCounterAbsObj maxVal).init H₁.ops := by
        exact (AbsObj.fold_append (O := boundedCounterAbsObj maxVal)
          (boundedCounterAbsObj maxVal).init H₁.ops [rop]).trans rfl
      change ((boundedCounterAbsObj maxVal).step
        ((boundedCounterAbsObj maxVal).fold (boundedCounterAbsObj maxVal).init
          (H₁.ops ++ [rop])) op₁).2 ≠
        ((boundedCounterAbsObj maxVal).step
          ((boundedCounterAbsObj maxVal).fold (boundedCounterAbsObj maxVal).init H₁.ops) op₁).2 at hdiff1
      rw [heq] at hdiff1
      exact hdiff1 rfl
  | inc =>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hmax with rfl | rfl
      · let iop0 : (boundedCounterAbsObj 0).Op := CounterOp.inc
        have h1 := boundedCounter_zero_const (H₁.ops ++ [iop0])
        have h2 := boundedCounter_zero_const H₁.ops
        change ((boundedCounterAbsObj 0).step
          ((boundedCounterAbsObj 0).fold (boundedCounterAbsObj 0).init
            (H₁.ops ++ [iop0])) op₁).2 ≠
          ((boundedCounterAbsObj 0).step
            ((boundedCounterAbsObj 0).fold (boundedCounterAbsObj 0).init H₁.ops) op₁).2 at hdiff1
        rw [h1, h2] at hdiff1
        exact hdiff1 rfl
      · let iop1 : (boundedCounterAbsObj 1).Op := CounterOp.inc
        have hs_le : Nat.le ((boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₁.ops) 1 := by
          have hgen : ∀ (s : ℕ) (l : List CounterOp), s ≤ 1 →
              Nat.le ((boundedCounterAbsObj 1).fold (s : (boundedCounterAbsObj 1).State) l) 1 := by
            intro s l hs
            induction l generalizing s with
            | nil => exact hs
            | cons op tl ih =>
                cases op with
                | inc => exact ih (min (s + 1) 1) (Nat.min_le_right _ 1)
                | read => exact ih s hs
          exact hgen 0 H₁.ops (Nat.zero_le 1)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs_le with hs0 | hs1
        · have hs0' : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₁.ops =
              ((0 : ℕ) : (boundedCounterAbsObj 1).State) := hs0
          have h1_after : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init
              (H₁.ops ++ [iop1]) =
              ((1 : ℕ) : (boundedCounterAbsObj 1).State) := by
            rw [AbsObj.fold_append (O := boundedCounterAbsObj 1), hs0']; rfl
          let H₂ : SeqHist N (boundedCounterAbsObj 1) :=
            H₁ ++ [(p, iop1), (q₁, op₁)] ++ ext
          have hH2 : H₂.ops = (H₁.ops ++ [iop1]) ++ ([op₁] ++ ext.ops) := by
            simp [H₂, SeqHist.ops, List.append_assoc]
          have hmid_eq : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₂.ops =
              ((1 : ℕ) : (boundedCounterAbsObj 1).State) := by
            rw [hH2, AbsObj.fold_append (O := boundedCounterAbsObj 1), h1_after]
            exact boundedCounter_one_absorbing _
          have hstep2 : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init
              (H₂.ops ++ [iop1]) =
              ((1 : ℕ) : (boundedCounterAbsObj 1).State) := by
            rw [AbsObj.fold_append (O := boundedCounterAbsObj 1), hmid_eq]; rfl
          change ((boundedCounterAbsObj 1).step
            ((boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init
              (H₂.ops ++ [iop1])) op₂).2 ≠
            ((boundedCounterAbsObj 1).step
              ((boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₂.ops) op₂).2 at hdiff2
          rw [hmid_eq, hstep2] at hdiff2
          exact hdiff2 rfl
        · have hs1' : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₁.ops =
              ((1 : ℕ) : (boundedCounterAbsObj 1).State) := hs1
          have h1 : (boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init
              (H₁.ops ++ [iop1]) =
              ((1 : ℕ) : (boundedCounterAbsObj 1).State) := by
            rw [AbsObj.fold_append (O := boundedCounterAbsObj 1), hs1']; rfl
          change ((boundedCounterAbsObj 1).step
            ((boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init
              (H₁.ops ++ [iop1])) op₁).2 ≠
            ((boundedCounterAbsObj 1).step
              ((boundedCounterAbsObj 1).fold (boundedCounterAbsObj 1).init H₁.ops) op₁).2 at hdiff1
          rw [h1, hs1'] at hdiff1
          exact hdiff1 rfl

/-- Corollary (`[BBHR20-E4]`): The trivial 1-state counter (`maxVal = 0`) is not doubly-perturbing. -/
theorem boundedCounterAbsObj_zero_not_doublyPerturbing (N : ℕ) :
    ¬ DoublyPerturbing N (boundedCounterAbsObj 0) :=
  boundedCounterAbsObj_le_one_not_doublyPerturbing N (Nat.zero_le 1)

/-- Corollary (`[BBHR20-E4]`): The binary flip counter (`maxVal = 1`) is not doubly-perturbing. -/
theorem boundedCounterAbsObj_one_not_doublyPerturbing (N : ℕ) :
    ¬ DoublyPerturbing N (boundedCounterAbsObj 1) :=
  boundedCounterAbsObj_le_one_not_doublyPerturbing N le_rfl

/-- **Lemma 6 (`[BBHR20-L6]`):** A Compare-And-Swap (`CAS`) object over a domain with two
distinct values `v₀ ≠ v₁` (`N ≥ 2`) is `DoublyPerturbing`. -/
theorem casAbsObj_doublyPerturbing {N : ℕ} (hN : 2 ≤ N) {Val : Type} [DecidableEq Val]
    (v₀ v₁ : Val) (hne : v₀ ≠ v₁) :
    DoublyPerturbing N (casAbsObj Val v₀) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have hv := congrArg Fin.val h; dsimp [p, q] at hv; omega
  let cop01 : (casAbsObj Val v₀).Op := .cas v₀ v₁
  let cop10 : (casAbsObj Val v₀).Op := .cas v₁ v₀
  refine ⟨p, .cas v₀ v₁, [], q, .cas v₀ v₁, [(q, .cas v₁ v₀)], hqp, ?_, ?_, ?_⟩
  · intro h
    change ((casAbsObj Val v₀).step ((casAbsObj Val v₀).fold (casAbsObj Val v₀).init [cop01])
      cop01).2 =
      ((casAbsObj Val v₀).step ((casAbsObj Val v₀).fold (casAbsObj Val v₀).init
      ([] : List (casAbsObj Val v₀).Op)) cop01).2 at h
    rw [absObj_fold_cons, absObj_fold_nil, absObj_fold_nil] at h
    dsimp only [casAbsObj, cop01] at h
    split_ifs at h <;> simp_all
  · intro e he
    simp only [List.mem_singleton] at he
    rw [he]; exact hqp
  · refine ⟨q, .cas v₀ v₁, hqp, ?_⟩
    intro h
    change ((casAbsObj Val v₀).step ((casAbsObj Val v₀).fold (casAbsObj Val v₀).init
      [cop01, cop01, cop10, cop01]) cop01).2 =
      ((casAbsObj Val v₀).step ((casAbsObj Val v₀).fold (casAbsObj Val v₀).init
      [cop01, cop01, cop10]) cop01).2 at h
    rw [absObj_fold_cons, absObj_fold_cons, absObj_fold_cons, absObj_fold_cons, absObj_fold_nil,
      absObj_fold_cons, absObj_fold_cons, absObj_fold_cons, absObj_fold_nil] at h
    dsimp only [casAbsObj, cop01, cop10] at h
    split_ifs at h <;> simp_all

/-- **Lemma 7 (`[BBHR20-L7]`):** A Fetch-And-Add (`FAA`) object over `ℕ` (`N ≥ 2`) is
`DoublyPerturbing`. -/
theorem faaAbsObj_doublyPerturbing {N : ℕ} (hN : 2 ≤ N) :
    DoublyPerturbing N faaAbsObj := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have hv := congrArg Fin.val h; dsimp [p, q] at hv; omega
  refine ⟨p, .faa 1, [], q, .read, [], hqp, ?_, (fun _ h => by cases h), ?_⟩
  · intro h
    have h' : FAAResp.readVal 1 = FAAResp.readVal 0 := h
    cases h'
  · refine ⟨q, .read, hqp, ?_⟩
    intro h
    have h' : FAAResp.readVal 2 = FAAResp.readVal 1 := h
    cases h'

/-- **Lemma 8 (`[BBHR20-L8]`):** A FIFO queue over any non-empty domain (`v₀ : Val`, `N ≥ 2`)
is `DoublyPerturbing`: `enq v₀`, then `deq_p` flips `deq_q` from `some v₀` to `none`, and
extending by `enq_q v₀` restores a `deq_p`-perturbing configuration. -/
theorem queueAbsObj_doublyPerturbing {N : ℕ} (hN : 2 ≤ N) {Val : Type} (v₀ : Val) :
    DoublyPerturbing N (queueAbsObj Val) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have hv := congrArg Fin.val h; dsimp [p, q] at hv; omega
  refine ⟨p, .deq, [(p, .enq v₀)], q, .deq, [(q, .enq v₀)], hqp, ?_, ?_, ?_⟩
  · intro h
    have h' : QueueResp.deqVal (none : Option Val) = QueueResp.deqVal (some v₀) := h
    cases h'
  · intro e he
    simp only [List.mem_singleton] at he
    rw [he]; exact hqp
  · refine ⟨q, .deq, hqp, ?_⟩
    intro h
    have h' : QueueResp.deqVal (none : Option Val) = QueueResp.deqVal (some v₀) := h
    cases h'

end ConcreteDoublyPerturbing

end PNP.BenBaruchHR20SpaceLBAndAuxStateTheorem
