/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import PNP.ImbsKR17ProgressSpaceCore
import PNP.ImbsKR17AfekSnapshot
import PNP.ImbsKR17LockFreeAlg

/-!
# Progress Theorems for Algorithm 1 (`Lemma 3`–`Lemma 5`, `Theorem 2`)

Progress proofs for Algorithm 1 (`Imbs–Kuznetsov–Rieutord 2017`) in `n + k - 1` SWMR registers:
`Collect()` wait-freedom, `Write()` termination under persistent visibility,
`1`-lock-freedom when no process completes infinitely many writes (**Lemma 3**), helping of
observed entries by infinitely active writers (**Lemma 4**), `k`-lock-freedom (**Lemma 5** /
**Theorem 2**), wait-free specialization (`k = n`), and concrete `decide` execution witnesses.
-/

set_option autoImplicit false

namespace PNP.ImbsKR17LockFreeAlgAndAfekTheorem

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore
open PNP.ImbsKR17AfekSnapshot
open PNP.ImbsKR17LockFreeAlg

/-! ## Section 5: Algorithm 1 Progress (`Lemma 3`, `Lemma 4`, `Lemma 5`, and `Theorem 2`) -/

private theorem alg1_execInf_eq_run {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (sched : ℕ → SchedStep n' Val) {t T : ℕ} (ht : t ≤ T) :
    execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t =
      alg1Run hn hk hkn swapOrder ids (infPrefix sched T) t := by
  dsimp only [alg1Run]; rw [infPrefix_take_eq sched ht, ← execInf_eq_runMWMR]

private theorem alg1_inf_step_cases {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (sched : ℕ → SchedStep n' Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (t : ℕ) :
    let run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched; let act := sched t
    (∀ p ≠ act.proc, (run (t + 1)).proc p = (run t).proc p) ∧
      Alg1StepSpec hn hk hkn swapOrder (run t).mem (run (t + 1)).mem
        ((run t).proc act.proc) ((run (t + 1)).proc act.proc) act.op? := by
  dsimp only; set T := t + 1; have hlt : t < (infPrefix sched T).length := by rw [infPrefix_length]; omega
  have hsc := alg1_step_cases hn hk hkn swapOrder ids (infPrefix sched T) (validSchedFrom_infPrefix hval T) hlt
  have heq : (infPrefix sched T)[t]'hlt = sched t := infPrefix_getElem sched (Nat.lt_succ_self t)
  have r0 := alg1_execInf_eq_run hn hk hkn swapOrder ids sched (t := t) (T := T) (Nat.le_succ t)
  have r1 := alg1_execInf_eq_run hn hk hkn swapOrder ids sched (t := t + 1) (T := T) le_rfl
  rw [heq] at hsc; rw [r0, r1]; exact hsc

private theorem alg1_inf_cumViews_mono {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (p : Fin n') :
    ∀ e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₁).proc p).cumViews,
      ∃ e' ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₂).proc p).cumViews,
        e'.1 = e.1 ∧ e.2.1 ≤ e'.2.1 := by
  rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched h12,
    alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := t₂))]
  exact alg1_cumViews_mono (validSchedFrom_infPrefix hval t₂) h12 (by rw [infPrefix_length]) p

private theorem alg1_inf_opSeq_mono {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (p : Fin n') :
    ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₁).proc p).opSeq ≤
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₂).proc p).opSeq := by
  rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched h12,
    alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := t₂))]
  have hv := validSchedFrom_infPrefix hval t₂
  rw [alg1_opSeq_eq hn hk hkn swapOrder ids _ hv t₁ (by rw [infPrefix_length]; exact h12) p,
    alg1_opSeq_eq hn hk hkn swapOrder ids _ hv t₂ (by rw [infPrefix_length]) p]
  exact alg1WriteSeqAt_mono _ h12 p

private theorem alg1_inf_cumViews_bound {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} (hids : Function.Injective ids) {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (t : ℕ) (p : Fin n')
    {e : ℕ × ℕ × Val} (he : e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).cumViews) :
    ∃ q : Fin n', ids q = e.1 ∧ 1 ≤ e.2.1 ∧
      e.2.1 ≤ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).opSeq := by
  rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := t))] at he ⊢
  have hv := validSchedFrom_infPrefix hval t
  obtain ⟨t0, ht0_lt, ht0_len, q, hp_t0, hop, hpid, hseq⟩ :=
    ((alg1_write_origins_hold hn hk hkn swapOrder ids hids (infPrefix sched t) hv t
      (by rw [infPrefix_length])).1 p).1 e he
  refine ⟨q, hpid, ?_, ?_⟩
  · rw [← hseq, alg1WriteSeqAt_succ _ ht0_len q]; simp [isAlg1WriteStep, hop, hp_t0]
  · rw [alg1_opSeq_eq hn hk hkn swapOrder ids _ hv t (by rw [infPrefix_length]) q, ← hseq]
    exact alg1WriteSeqAt_mono _ (by omega) q

private theorem alg1_cumViews_nodup {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) :
    ∀ t ≤ α.length, ∀ p : Fin n', (((alg1Run hn hk hkn swapOrder ids α t).proc p).cumViews.map Prod.fst).Nodup := by
  intro t; induction t with
  | zero => intro _ p; simp [alg1Run, runMWMR, initMWMRCfg, alg1]
  | succ t ih =>
      intro ht p; have hlt : t < α.length := by omega
      obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
      by_cases hpq : p = (α[t]'hlt).proc
      · subst hpq; cases hstep with
        | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
        | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ih (by omega) _
        | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih (by omega) _
        | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih (by omega) _
        | idleOrColDone _ _ _ _ hcv _ _ _ _ _ _ _ => rw [hcv]; exact ih (by omega) _
        | updateSnapDone v sub sr _ _ _ _ hq' =>
            rw [hq']; refine alg1MergeViews_nodup sr ?_; rw [alg1UpsertView_eq_gen]
            exact alg1UpsertGen_nodup Prod.fst (fun e => e.2.1) _ (ih (by omega) _)
      · rw [hother p hpq]; exact ih (by omega) p

private theorem alg1LookupSeq_viewsToSeqs_ge {Val : Type} : ∀ {vs : List (ℕ × ℕ × Val)},
    (vs.map Prod.fst).Nodup → ∀ {e : ℕ × ℕ × Val}, e ∈ vs →
      e.2.1 ≤ alg1LookupSeq (alg1ViewsToSeqs vs) e.1
  | [], _, _, he => by cases he
  | (u0, c0, _) :: tl, hnd, e, he => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.1 he with rfl | htl
      · simp [alg1LookupSeq, alg1ViewsToSeqs]
      · by_cases hu : e.1 = u0
        · exact False.elim (hnd.1 ⟨e, htl, hu⟩)
        · have hne : (u0 == e.1) = false := beq_false_of_ne (Ne.symm hu)
          simp only [alg1LookupSeq, alg1ViewsToSeqs, List.map_cons, List.find?, hne]
          exact alg1LookupSeq_viewsToSeqs_ge hnd.2 htl

private theorem alg1AddUid_mem (u : ℕ) (xs : List ℕ) {x : ℕ} :
    (x ∈ xs → x ∈ alg1AddUid u xs) ∧ (x ∈ alg1AddUid u xs → x = u ∨ x ∈ xs) := by
  dsimp only [alg1AddUid]; split_ifs
  · exact ⟨id, Or.inr⟩
  · exact ⟨List.mem_cons_of_mem u, fun h => (List.mem_cons.1 h).imp id id⟩

private theorem alg1AddUid_nodup (u : ℕ) {xs : List ℕ} (hnd : xs.Nodup) : (alg1AddUid u xs).Nodup := by
  dsimp only [alg1AddUid]; split_ifs with h
  · exact hnd
  · exact List.nodup_cons.2 ⟨fun hx => h (List.any_eq_true.2 ⟨u, hx, beq_self_eq_true u⟩), hnd⟩

private theorem alg1AddChanged_mem_left {Val : Type} (selfPid : ℕ) (ss : List (ℕ × ℕ)) :
    ∀ (views : List (ℕ × ℕ × Val)) (xs : List ℕ) {u : ℕ}, u ∈ xs → u ∈ alg1AddChanged selfPid ss views xs
  | [], _, _, hu => hu
  | e :: rest, xs, _, hu => by
      dsimp only [alg1AddChanged, List.foldl_cons]; split_ifs
      · exact alg1AddChanged_mem_left selfPid ss rest (alg1AddUid e.1 xs) ((alg1AddUid_mem e.1 xs).1 hu)
      · exact alg1AddChanged_mem_left selfPid ss rest xs hu

private theorem alg1AddChanged_mem_of {Val : Type} (selfPid : ℕ) (ss : List (ℕ × ℕ)) (P : ℕ → Prop) :
    ∀ (views : List (ℕ × ℕ × Val)) (xs : List ℕ), (∀ u ∈ xs, P u) →
      (∀ e ∈ views, e.1 ≠ selfPid → alg1LookupSeq ss e.1 < e.2.1 → P e.1) →
      ∀ u ∈ alg1AddChanged selfPid ss views xs, P u
  | [], _, hxs, _ => hxs
  | e :: rest, xs, hxs, hv => by
      dsimp only [alg1AddChanged, List.foldl_cons]; split_ifs with hcond
      · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
        refine alg1AddChanged_mem_of selfPid ss P rest (alg1AddUid e.1 xs) (fun u hu =>
          ((alg1AddUid_mem e.1 xs).2 hu).elim (fun h => h ▸ hv e List.mem_cons_self hcond.1 hcond.2) (hxs u))
          fun z hz => hv z (List.mem_cons_of_mem e hz)
      · exact alg1AddChanged_mem_of selfPid ss P rest xs hxs fun z hz => hv z (List.mem_cons_of_mem e hz)

private theorem alg1AddChanged_nodup {Val : Type} (selfPid : ℕ) (ss : List (ℕ × ℕ)) :
    ∀ (views : List (ℕ × ℕ × Val)) (xs : List ℕ), xs.Nodup → (alg1AddChanged selfPid ss views xs).Nodup
  | [], _, hnd => hnd
  | e :: rest, xs, hnd => by
      dsimp only [alg1AddChanged, List.foldl_cons]; split_ifs
      · exact alg1AddChanged_nodup selfPid ss rest (alg1AddUid e.1 xs) (alg1AddUid_nodup e.1 hnd)
      · exact alg1AddChanged_nodup selfPid ss rest xs hnd

/-- `s.changed` is always duplicate-free, contains only other processes' identifiers, and therefore
has length at most `n' - 1`. -/
theorem alg1_changed_props {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n' Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (t : ℕ) (p : Fin n') :
    let chg := ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).changed
    chg.Nodup ∧ (∀ u ∈ chg, u ≠ ids p ∧ ∃ q : Fin n', ids q = u) ∧ chg.length ≤ n' - 1 := by
  classical
  have hinv : ∀ t : ℕ, ∀ p : Fin n',
      let chg := ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).changed
      chg.Nodup ∧ (∀ u ∈ chg, u ≠ ids p ∧ ∃ q : Fin n', ids q = u) := by
    intro t; induction t with
    | zero => intro p; simp [execInf, initMWMRCfg, alg1]
    | succ t ih =>
        intro p; obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t
        by_cases hpq : p = (sched t).proc
        · subst hpq; cases hstep with
          | invokeWrite _ _ _ _ hq' => rw [hq']; simp
          | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
          | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ih _
          | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih _
          | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih _
          | idleOrColDone _ _ _ _ _ _ _ _ hch _ _ _ => rw [hch]; exact ih _
          | updateSnapDone v sub sr _ _ _ _ hq' =>
              have hpid : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc (sched t).proc).pid =
                  ids (sched t).proc := by
                rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (t := t) (T := t) le_rfl]
                exact (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids (infPrefix sched t)
                  (validSchedFrom_infPrefix hval t) t (by rw [infPrefix_length])).1 _
              have hcum : ∀ e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (t + 1)).proc
                    (sched t).proc).cumViews, ∃ q : Fin n', ids q = e.1 := fun e he => by
                obtain ⟨q, hq, _⟩ := alg1_inf_cumViews_bound hids hval (t + 1) (sched t).proc he; exact ⟨q, hq⟩
              rw [hq'] at hcum ⊢; rw [hpid] at hcum ⊢
              exact ⟨alg1AddChanged_nodup _ _ _ _ (ih _).1,
                alg1AddChanged_mem_of (ids (sched t).proc) _ (fun u => u ≠ ids (sched t).proc ∧ ∃ q, ids q = u)
                  _ _ (ih _).2 fun e he hne _ => ⟨hne, hcum e he⟩⟩
        · rw [hother p hpq]; exact ih p
  obtain ⟨hnd, hmem⟩ := hinv t p; refine ⟨hnd, hmem, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).changed.toFinset ⊆
      (Finset.univ.erase p).image ids := fun u hu => by
    obtain ⟨hne, q, rfl⟩ := hmem u (List.mem_toFinset.1 hu)
    exact Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨fun hpq => hne (hpq ▸ rfl), Finset.mem_univ _⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]

/-- Any correct process whose current phase is `.inCollectSnap` or `.inCollectRet` eventually
returns `.collectRes` (`Collect()` wait-freedom). -/
theorem alg1_collect_wait_free {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n' Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (p : Fin n')
    (hcorr : IsCorrectProc sched p) (t0 : ℕ)
    (hcol : (∃ vals, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t0).proc p).phase = .inCollectRet vals) ∨
      ∃ st, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t0).proc p).phase = .inCollectSnap st) :
    ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
      (alg1 n k hn hk hkn Val swapOrder).isIdle
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p) = false ∧
      ∃ vals nextIdle, (alg1 n k hn hk hkn Val swapOrder).step
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p) = .returnOp (.collectRes vals) nextIdle := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder
  have hcol' : C.phase ((execInf C.algo ids sched t0).proc p) = .inCollectRet ∨
      ∃ st, C.phase ((execInf C.algo ids sched t0).proc p) = .inCollectSnap st :=
    hcol.elim (fun ⟨_, h⟩ => Or.inl (by simp [C, alg1_toClient, alg1PhaseToClient, h]))
      (fun ⟨st, h⟩ => Or.inr ⟨st, by simp [C, alg1_toClient, alg1PhaseToClient, h]⟩)
  exact afekClient_inCollect_returns C ids hids sched hval p hcorr t0 hcol'

private abbrev Alg1InWriteLoop {m : ℕ} {Val : Type} (ph : Alg1Phase m Val) : Prop :=
  (∃ v sub, ph = .inUpdateSnap v sub) ∨ (∃ v sr dn, ph = .inUpdateWrite v sr dn) ∨
    (∃ v dn, ph = .inUpdateCheck v dn)

private theorem alg1_changed_mono_of_no_idle {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {p : Fin n'} {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (hne : ∀ u, t₁ ≤ u → u < t₂ → ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched u).proc p).phase ≠ .idle) :
    ∀ uid ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₁).proc p).changed,
      uid ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₂).proc p).changed := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12; induction d with
  | zero => exact fun _ h => h
  | succ d ih =>
      intro uid hu; have hu' := ih (fun u h1 h2 => hne u h1 (by omega)) uid hu
      rw [← Nat.add_assoc]; set u := t₁ + d
      obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
      by_cases hpq : p = (sched u).proc
      · subst hpq; cases hstep with
        | invokeWrite _ _ hph _ _ | invokeCollect _ hph _ _ => exact absurd hph (hne u (by omega) (by omega))
        | updateSnapStay _ _ _ _ _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact hu'
        | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact hu'
        | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact hu'
        | idleOrColDone _ _ _ _ _ _ _ _ hch _ _ _ => rw [hch]; exact hu'
        | updateSnapDone _ _ _ _ _ _ _ hq' =>
            rw [hq']; exact alg1AddChanged_mem_left _ _ _ _ hu'
      · rw [hother p hpq]; exact hu'

private theorem alg1_changed_mem_of_no_growth {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (W : Finset (Fin n')) {q : Fin n'}
    {t_s t : ℕ} (hts : t_s ≤ t)
    (hinit : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_s).proc q).changed = [])
    (hg : ∀ u, t_s ≤ u → u < t → (sched u).proc = q → (sched u).op? = none →
      ∀ v sub sr, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched u).proc q).phase = .inUpdateSnap v sub →
      afekStep sub = .done sr → ∀ e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (u + 1)).proc q).cumViews,
      e.1 ≠ ids q → alg1LookupSeq ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (u + 1)).proc q).startSeqs
        e.1 < e.2.1 → ∃ p' ∈ W, ids p' = e.1) :
    ∀ uid ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).changed, ∃ p' ∈ W, ids p' = uid := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts; induction d with
  | zero => simp [hinit]
  | succ d ih =>
      have ih_u := ih (fun u h1 h2 => hg u h1 (by omega))
      rw [← Nat.add_assoc]; set u := t_s + d
      obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
      by_cases hqp : q = (sched u).proc
      · subst hqp; cases hstep with
        | invokeWrite _ _ _ _ hq' => rw [hq']; intro _ h; cases h
        | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
        | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ih_u
        | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih_u
        | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih_u
        | idleOrColDone _ _ _ _ _ _ _ _ hch _ _ _ => rw [hch]; exact ih_u
        | updateSnapDone v sub sr hop hph haf _ hq' =>
            have hpid : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched u).proc (sched u).proc).pid =
                ids (sched u).proc := by
              rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (t := u) (T := u) le_rfl]
              exact (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids (infPrefix sched u)
                (validSchedFrom_infPrefix hval u) u (by rw [infPrefix_length])).1 _
            have hq_u := hg u (Nat.le_add_right _ _) (Nat.lt_succ_self _) rfl hop v sub sr hph haf
            rw [hq'] at hq_u ⊢; rw [hpid] at hq_u ⊢
            exact alg1AddChanged_mem_of _ _ (fun uid => ∃ p' ∈ W, ids p' = uid) _ _ ih_u hq_u
      · rw [hother q hqp]; exact ih_u

private abbrev Alg1CompletesInfWrites {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (sched : ℕ → SchedStep n' Val) (q : Fin n') : Prop :=
  ∀ t0 : ℕ, ∃ t ≥ t0, (sched t).proc = q ∧ (sched t).op? = none ∧
    (alg1 n k hn hk hkn Val swapOrder).isIdle
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q) = false ∧
    ∃ nextIdle, (alg1 n k hn hk hkn Val swapOrder).step
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q) = .returnOp .writeDone nextIdle

private theorem alg1_inWriteLoop_opSeq_pos {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) : ∀ t (p : Fin n'),
    (Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase ∨
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase = .inUpdateRet) →
    1 ≤ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq := by
  intro t; induction t with
  | zero =>
      intro p h; rcases h with (⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩) | he <;> cases he
  | succ t ih =>
      intro p h; obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t
      by_cases hpq : p = (sched t).proc
      · subst hpq; cases hstep with
        | invokeWrite _ _ _ _ hq' => rw [hq']; dsimp only; omega
        | invokeCollect _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' =>
            rw [hq'] at h; rcases h with (⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩) | he <;> cases he
        | updateSnapStay _ _ _ _ hph _ _ hq' | updateSnapDone _ _ _ _ hph _ _ hq' =>
            rw [hq']; exact ih _ (Or.inl (Or.inl ⟨_, _, hph⟩))
        | updateWrite _ _ _ _ hph hq' => rw [hq'.2]; exact ih _ (Or.inl (Or.inr (Or.inl ⟨_, _, _, hph⟩)))
        | updateCheck _ dn _ hph _ hq' =>
            rw [hq'] at h ⊢; cases dn <;> exact ih _ (Or.inl (Or.inr (Or.inr ⟨_, _, hph⟩)))
        | idleOrColDone _ hph1 _ hopseq _ _ _ _ _ _ _ _ =>
            rw [hopseq]; rcases hph1 with hi | ⟨_, hc⟩ <;> [rw [hi] at h; rw [hc] at h] <;>
              rcases h with (⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩) | he <;> cases he
      · rw [hother p hpq] at h ⊢; exact ih p h

private theorem alg1_inWriteLoop_not_idleOrColDone {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (u : ℕ)
    (hwl : Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched u).proc (sched u).proc).phase) :
    ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (u + 1)).proc (sched u).proc).phase ≠ .idle ∧
      ∀ vals, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (u + 1)).proc (sched u).proc).phase ≠
        .inCollectRet vals := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder; set run := execInf C.algo ids sched
  have hid : C.algo.isIdle ((run u).proc (sched u).proc) = false := by
    rcases hwl with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
      (dsimp only [run, C, alg1_toClient, alg1, SWMRAlgo.isIdle] at h ⊢; rw [h]; rfl)
  have hop : (sched u).op? = none := by
    rcases hop' : (sched u).op? with _ | _; · rfl
    · have h1 := stepEnabled_some_isIdle (validInf_stepEnabled_at hval u) hop'
      change C.algo.isIdle ((run u).proc (sched u).proc) = true at h1; rw [hid] at h1; cases h1
  have hnc : C.phase ((run (u + 1)).proc (sched u).proc) ≠ .idle ∧
      C.phase ((run (u + 1)).proc (sched u).proc) ≠ .inCollectRet := by
    rcases hwl with ⟨_, sub, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · have hss := (afekClient_snap_step C (run u) (sched u) (sched u).proc rfl hop hid (isUp := true)
        (by dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [h]; rfl)).2
      rw [← execInf_succ C.algo ids sched u] at hss; cases haf : afekStep sub <;> rw [haf] at hss
      · simp only [↓reduceIte] at hss; rw [hss]; simp
      · simp only [↓reduceIte] at hss; rw [hss]; simp
      · obtain ⟨_, _, hq', hph'⟩ := hss; simp only [↓reduceIte] at hph'; rw [hq', hph'.1]; simp
    · obtain ⟨_, _, s', _, hst, _, _, hph'⟩ := C.step_inUpdateWrite ((run u).proc (sched u).proc)
        (by dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [h])
      have hs := stepMWMR_active_eq C.algo (run u) (sched u) (sched u).proc rfl hop hid
      rw [← execInf_succ C.algo ids sched u] at hs; change run (u + 1) = _ at hs
      rw [hs, hst]; dsimp only; rw [Function.update_self]
      rcases hph' with h1 | h1 <;> rw [h1] <;> simp
    · obtain ⟨s', hst, _, _, hph'⟩ := C.step_inUpdateCheck ((run u).proc (sched u).proc)
        (by dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [h])
      have hs := stepMWMR_active_eq C.algo (run u) (sched u) (sched u).proc rfl hop hid
      rw [← execInf_succ C.algo ids sched u] at hs; change run (u + 1) = _ at hs
      rw [hs, hst]; dsimp only; rw [Function.update_self]
      rcases hph' with h1 | h1 <;> rw [h1] <;> simp
  refine ⟨fun he => hnc.1 ?_, fun vals he => hnc.2 ?_⟩ <;>
    (dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [he])

private theorem alg1_inf_no_progress_stuck_write {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} (hids : Function.Injective ids) {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {p : Fin n'}
    (hcorr : IsCorrectProc sched p) (hnprog : ¬ MakesProgress (alg1 n k hn hk hkn Val swapOrder) ids sched p) :
    ∃ T_b : ℕ, ∀ t ≥ T_b,
      Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched T_b).proc p).opSeq ∧
      1 ≤ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq := by
  classical
  simp only [MakesProgress, not_forall, not_exists, not_and] at hnprog; obtain ⟨t0, ht0⟩ := hnprog
  set run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched
  set C := alg1_toClient n k hn hk hkn Val swapOrder
  have hno_ret : ∀ t1 ≥ t0, ((run t1).proc p).phase ≠ .inUpdateRet := fun t1 ht1 hph => by
    obtain ⟨t2, ht2, ht2_p, hop2, hid2, hproc2⟩ := afekClient_nextStep_active C ids sched hval p hcorr t1 (by
      dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [hph]; simp)
    have hph2 : ((run t2).proc p).phase = .inUpdateRet := by
      dsimp only [run, C, alg1_toClient] at hproc2 ⊢; rw [hproc2]; exact hph
    exact ht0 t2 (le_trans ht1 ht2) ht2_p hop2 hid2 .writeDone
      { (run t2).proc p with phase := .idle } (by dsimp [alg1]; rw [hph2])
  have hno_col : ∀ t1 ≥ t0, (∀ vals, ((run t1).proc p).phase ≠ .inCollectRet vals) ∧
      (∀ st, ((run t1).proc p).phase ≠ .inCollectSnap st) := fun t1 ht1 => by
    refine ⟨fun vals h => ?_, fun st h => ?_⟩ <;> [obtain ⟨t2, ht2, ht2_p, hop2, hid2, _, _, hs⟩ :=
      alg1_collect_wait_free hn hk hkn swapOrder ids hids sched hval p hcorr t1 (Or.inl ⟨vals, h⟩);
      obtain ⟨t2, ht2, ht2_p, hop2, hid2, _, _, hs⟩ :=
        alg1_collect_wait_free hn hk hkn swapOrder ids hids sched hval p hcorr t1 (Or.inr ⟨st, h⟩)] <;>
    exact ht0 t2 (le_trans ht1 ht2) ht2_p hop2 hid2 _ _ hs
  have hloop_from : ∀ T1, t0 ≤ T1 → Alg1InWriteLoop ((run T1).proc p).phase → ∀ t ≥ T1,
      Alg1InWriteLoop ((run t).proc p).phase ∧ ((run t).proc p).opSeq = ((run T1).proc p).opSeq ∧
        1 ≤ ((run t).proc p).opSeq := fun T1 hT1 hph1 t ht => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    have hstep_stay : ∀ d : ℕ, Alg1InWriteLoop ((run (T1 + d)).proc p).phase ∧
        ((run (T1 + d)).proc p).opSeq = ((run T1).proc p).opSeq := by
      intro d; induction d with
      | zero => exact ⟨hph1, rfl⟩
      | succ d ih =>
          obtain ⟨ihl, ihseq⟩ := ih; rw [← Nat.add_assoc]; set u := T1 + d
          obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
          by_cases hpq : p = (sched u).proc
          · subst hpq; cases hstep with
            | invokeWrite _ _ hph _ _ | invokeCollect _ hph _ _ =>
                rcases ihl with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [hph] at h <;> cases h
            | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']; exact ⟨Or.inl ⟨_, _, rfl⟩, ihseq⟩
            | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']; exact ⟨Or.inr (Or.inl ⟨_, _, _, rfl⟩), ihseq⟩
            | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ⟨Or.inr (Or.inr ⟨_, _, rfl⟩), ihseq⟩
            | updateCheck _ dn _ _ _ hq' =>
                cases dn with
                | false => rw [hq']; exact ⟨Or.inl ⟨_, _, rfl⟩, ihseq⟩
                | true =>
                    have hret : ((run (u + 1)).proc (sched u).proc).phase = .inUpdateRet := by rw [hq']; rfl
                    exact absurd hret (hno_ret (u + 1) (by omega))
            | collectSnapStay _ _ _ hph _ _ _ =>
                rcases ihl with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [hph] at h <;> cases h
            | idleOrColDone _ hph1 _ _ _ _ _ _ _ _ _ _ =>
                have hbad := alg1_inWriteLoop_not_idleOrColDone hval u ihl
                exact False.elim (hph1.elim hbad.1 fun ⟨vals, hv⟩ => hbad.2 vals hv)
          · rw [hother p hpq]; exact ⟨ihl, ihseq⟩
    exact ⟨(hstep_stay d).1, (hstep_stay d).2, alg1_inWriteLoop_opSeq_pos hval (T1 + d) p (Or.inl (hstep_stay d).1)⟩
  cases hph0 : ((run t0).proc p).phase with
  | inUpdateSnap _ _ => exact ⟨t0, hloop_from t0 le_rfl (Or.inl ⟨_, _, hph0⟩)⟩
  | inUpdateWrite _ _ _ => exact ⟨t0, hloop_from t0 le_rfl (Or.inr (Or.inl ⟨_, _, _, hph0⟩))⟩
  | inUpdateCheck _ _ => exact ⟨t0, hloop_from t0 le_rfl (Or.inr (Or.inr ⟨_, _, hph0⟩))⟩
  | inUpdateRet => exact absurd hph0 (hno_ret t0 le_rfl)
  | inCollectSnap st => exact absurd hph0 ((hno_col t0 le_rfl).2 st)
  | inCollectRet vals => exact absurd hph0 ((hno_col t0 le_rfl).1 vals)
  | idle =>
      set t2 := Nat.find (hcorr t0); have ht2_le := (Nat.find_spec (hcorr t0)).1
      have ht2_p := (Nat.find_spec (hcorr t0)).2
      have hproc2 := afekClient_proc_until_next (alg1 n k hn hk hkn Val swapOrder) ids sched p hcorr t0
      have hid2 : (alg1 n k hn hk hkn Val swapOrder).isIdle ((run t2).proc p) = true := by
        dsimp only [run, t2] at hph0 ⊢; rw [hproc2]
        exact (afekClient_isIdle_iff (alg1_toClient n k hn hk hkn Val swapOrder) _).2
          (by dsimp only [alg1_toClient, alg1PhaseToClient]; rw [hph0])
      rcases hop2 : (sched t2).op? with _ | op
      · have := validInf_stepEnabled_at hval t2; rw [stepEnabled, hop2, ht2_p, hid2] at this; cases this
      · obtain ⟨_, hstep2⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t2
        cases op with
        | collect =>
            have hcol : ∃ st, ((run (t2 + 1)).proc p).phase = .inCollectSnap st := by
              rw [← ht2_p]; cases hstep2 with
              | invokeCollect _ _ _ hq' => rw [hq']; exact ⟨_, rfl⟩
              | invokeWrite _ hop _ _ _ | updateSnapStay _ _ _ hop _ _ _ _ | collectSnapStay _ _ hop _ _ _ _
              | updateSnapDone _ _ _ hop _ _ _ _ | updateWrite _ _ _ hop _ _ | updateCheck _ _ hop _ _ _
              | idleOrColDone hop _ _ _ _ _ _ _ _ _ _ _ => rw [hop2] at hop; cases hop
            exact absurd hcol.choose_spec ((hno_col (t2 + 1) (by omega)).2 _)
        | write v =>
            have hwr : Alg1InWriteLoop ((run (t2 + 1)).proc p).phase := by
              rw [← ht2_p]; cases hstep2 with
              | invokeWrite _ _ _ _ hq' => rw [hq']; exact Or.inl ⟨_, _, rfl⟩
              | invokeCollect hop _ _ _ | updateSnapStay _ _ _ hop _ _ _ _ | collectSnapStay _ _ hop _ _ _ _
              | updateSnapDone _ _ _ hop _ _ _ _ | updateWrite _ _ _ hop _ _ | updateCheck _ _ hop _ _ _
              | idleOrColDone hop _ _ _ _ _ _ _ _ _ _ _ => rw [hop2] at hop; cases hop
            exact ⟨t2 + 1, hloop_from (t2 + 1) (by omega) hwr⟩

private theorem alg1_writeLoop_returns_writeDone {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {q : Fin n'} {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (hwl : Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₁).proc q).phase ∨
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₁).proc q).phase = .inUpdateRet)
    (hend : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₂).proc q).phase = .idle ∨
      ((sched t₂).proc = q ∧ (sched t₂).op? = none ∧
        ∃ resp ni, (alg1 n k hn hk hkn Val swapOrder).step
          ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t₂).proc q) = .returnOp resp ni)) :
    ∃ t_r, t₁ ≤ t_r ∧ t_r ≤ t₂ ∧ (sched t_r).proc = q ∧ (sched t_r).op? = none ∧
      (alg1 n k hn hk hkn Val swapOrder).isIdle
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_r).proc q) = false ∧
      ∃ nextIdle, (alg1 n k hn hk hkn Val swapOrder).step
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_r).proc q) = .returnOp .writeDone nextIdle := by
  set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12; revert hwl hend
  induction d generalizing t₁ with
  | zero =>
      intro hwl hend
      have hid : A.isIdle ((run t₁).proc q) = false := by
        rcases hwl with (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩) | h <;> simp [A, alg1, SWMRAlgo.isIdle, h]
      rcases hend with hi | ⟨hp, hop, resp, ni, hs⟩
      · exfalso; rw [Nat.add_zero] at hi
        rcases hwl with (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩) | h <;>
          (dsimp only [run] at h; rw [hi] at h; cases h)
      · have hret : ((run t₁).proc q).phase = .inUpdateRet := by
          rw [Nat.add_zero] at hs
          rcases hwl with (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, dn, h⟩) | h <;> dsimp only [run] at h
          · dsimp only [A, alg1] at hs; rw [h] at hs; dsimp only at hs
            cases haf : afekStep _ <;> rw [haf] at hs <;> cases hs
          · dsimp only [A, alg1] at hs; rw [h] at hs; cases hs
          · dsimp only [A, alg1] at hs; rw [h] at hs; dsimp only at hs; cases dn <;> cases hs
          · exact h
        exact ⟨t₁, le_rfl, Nat.le_add_right _ _, hp, hop, hid,
          { (execInf A ids sched t₁).proc q with phase := .idle }, by
            dsimp only [run] at hret; dsimp only [A, alg1]; rw [hret]; rfl⟩
  | succ d ih =>
      intro hwl hend
      have hne_idle : ((run t₁).proc q).phase ≠ .idle := by
        rcases hwl with (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩) | h <;> intro he <;> rw [he] at h <;> cases h
      by_cases hret_now : (sched t₁).proc = q ∧ ((run t₁).proc q).phase = .inUpdateRet
      · obtain ⟨hp, hph⟩ := hret_now
        have hid : A.isIdle ((run t₁).proc q) = false := by simp [A, alg1, SWMRAlgo.isIdle, hph]
        have hop : (sched t₁).op? = none := by
          rcases hop' : (sched t₁).op? with _ | _
          · rfl
          · have := stepEnabled_some_isIdle (validInf_stepEnabled_at hval t₁) hop'
            dsimp only [run] at hid; rw [hp, hid] at this; cases this
        exact ⟨t₁, le_rfl, Nat.le_add_right _ _, hp, hop, hid,
          { (execInf A ids sched t₁).proc q with phase := .idle }, by
            dsimp only [run] at hph; dsimp only [A, alg1]; rw [hph]; rfl⟩
      · have hwl1 : Alg1InWriteLoop ((run (t₁ + 1)).proc q).phase ∨ ((run (t₁ + 1)).proc q).phase = .inUpdateRet := by
          obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t₁
          by_cases hqp : q = (sched t₁).proc
          · subst hqp; cases hstep with
            | invokeWrite _ _ hph _ _ | invokeCollect _ hph _ _ => exact absurd hph hne_idle
            | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']; exact Or.inl (Or.inl ⟨_, _, rfl⟩)
            | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']; exact Or.inl (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
            | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact Or.inl (Or.inr (Or.inr ⟨_, _, rfl⟩))
            | updateCheck _ dn _ _ _ hq' =>
                rw [hq']; cases dn <;> [exact Or.inl (Or.inl ⟨_, _, rfl⟩); exact Or.inr rfl]
            | collectSnapStay _ _ _ hph _ _ _ =>
                rw [hph] at hwl
                rcases hwl with (⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩) | he <;> cases he
            | idleOrColDone _ hph1 _ _ _ _ _ _ _ _ _ _ =>
                rcases hwl with hwl_l | h_ret
                · have hbad := alg1_inWriteLoop_not_idleOrColDone hval t₁ hwl_l
                  exact False.elim (hph1.elim hbad.1 fun ⟨vals, hv⟩ => hbad.2 vals hv)
                · exact absurd ⟨rfl, h_ret⟩ hret_now
          · rw [hother q hqp]; exact hwl
        obtain ⟨t_r, htr1, htr2, rest⟩ := ih hwl1
          (by rw [show t₁ + 1 + d = t₁ + (d + 1) by omega]; exact hend)
        exact ⟨t_r, by omega, by omega, rest⟩

private theorem alg1_inf_proc_finite_writes_cutoff {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (q : Fin n')
    (hnw : ¬ Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q) :
    (∃ T_q : ℕ, ∀ t ≥ T_q, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).opSeq =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched T_q).proc q).opSeq) ∧
      ((IsCorrectProc sched q → MakesProgress (alg1 n k hn hk hkn Val swapOrder) ids sched q) →
        ∃ T_s : ℕ, ∀ t ≥ T_s, (sched t).proc = q → (sched t).op? = none →
          ∀ v sr dn, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).phase ≠
            .inUpdateWrite v sr dn) := by
  classical
  set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
  simp only [Alg1CompletesInfWrites, not_forall, not_exists, not_and] at hnw; obtain ⟨T_w, hTw⟩ := hnw
  have hno_two : ∃ T_q ≥ T_w, ∀ t ≥ T_q, ¬ ((sched t).proc = q ∧ ∃ v, (sched t).op? = some (.write v)) := by
    by_cases hex1 : ∃ t1 ≥ T_w, (sched t1).proc = q ∧ ∃ v, (sched t1).op? = some (.write v)
    · obtain ⟨t1, ht1, h1p, v1, h1op⟩ := hex1
      refine ⟨t1 + 1, by omega, fun t2 ht2 ⟨h2p, v2, h2op⟩ => ?_⟩
      have hph1 : ((run (t1 + 1)).proc q).phase = .inUpdateSnap v1 (afekInit (n + k - 1) (Alg1Data Val)) := by
        have hid1 := stepEnabled_some_isIdle (validInf_stepEnabled_at hval t1) h1op
        have hq1 : A.isIdle ((run t1).proc q) = true := by rw [← h1p]; exact hid1
        dsimp only [run]
        rw [execInf_succ, stepMWMR_invoke_eq A (execInf A ids sched t1) (sched t1) q (.write v1) h1p h1op hq1]
        simp [A, alg1, Function.update_self]
      have hph2 : ((run t2).proc q).phase = .idle := by
        have hid2 := stepEnabled_some_isIdle (validInf_stepEnabled_at hval t2) h2op
        rw [h2p] at hid2
        have hp2 := (afekClient_isIdle_iff (alg1_toClient n k hn hk hkn Val swapOrder) _).1 hid2
        dsimp only [alg1_toClient, alg1PhaseToClient] at hp2
        cases hq2 : ((run t2).proc q).phase
        · rfl
        all_goals (dsimp only [run, A] at hq2; rw [hq2] at hp2; cases hp2)
      obtain ⟨t_r, htr1, _, hrp, hrop, hrid, ni, hrs⟩ :=
        alg1_writeLoop_returns_writeDone hval (by omega : t1 + 1 ≤ t2) (Or.inl (Or.inl ⟨_, _, hph1⟩)) (Or.inl hph2)
      exact absurd hrs (hTw t_r (by omega) hrp hrop hrid ni)
    · push Not at hex1; exact ⟨T_w, le_rfl, fun t ht ⟨hp, v, hv⟩ => hex1 t ht hp v hv⟩
  obtain ⟨T_q, hTq_w, hTq⟩ := hno_two
  refine ⟨⟨T_q, fun t ht => ?_⟩, fun hmp => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht; induction d with
    | zero => rfl
    | succ d ih =>
        rw [← Nat.add_assoc]; set u := T_q + d
        obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
        by_cases hqp : q = (sched u).proc
        · subst hqp; cases hstep with
          | invokeWrite v hop _ _ _ => exact absurd ⟨rfl, v, hop⟩ (hTq u (by omega))
          | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq'
          | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']; exact ih
          | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih
          | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih
          | idleOrColDone _ _ _ hopseq _ _ _ _ _ _ _ _ => rw [hopseq]; exact ih
        · rw [hother q hqp]; exact ih
  · by_cases hcorr_q : IsCorrectProc sched q
    · have hprog_q := hmp hcorr_q
      refine ⟨T_q, fun t ht _ _ v sr dn hph => ?_⟩
      obtain ⟨t2, ht2, h2p, h2op, _, resp, ni, h2s⟩ := hprog_q t
      obtain ⟨t_r, htr1, _, hrp, hrop, hrid, ni', hrs⟩ :=
        alg1_writeLoop_returns_writeDone hval ht2 (Or.inl (Or.inr (Or.inl ⟨v, sr, dn, hph⟩)))
          (Or.inr ⟨h2p, h2op, resp, ni, h2s⟩)
      exact absurd hrs (hTw t_r (by omega) hrp hrop hrid ni')
    · simp only [IsCorrectProc, not_forall, not_exists, not_and] at hcorr_q
      obtain ⟨T_stop, hTs⟩ := hcorr_q; exact ⟨T_stop, fun t ht hqp => absurd hqp (hTs t ht)⟩

private theorem alg1_stuck_until_write {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {p : Fin n'} {T_b : ℕ}
    (hstuck : ∀ t ≥ T_b, Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase)
    {t : ℕ} (ht : T_b ≤ t) (v0 : Val) (sub0 : AfekSubState (n + k - 1) (Alg1Data Val))
    (hph0 : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase =
      .inUpdateSnap v0 sub0)
    (hids : Function.Injective ids) (hcorr : IsCorrectProc sched p) :
    ∃ tw ≥ t, (sched tw).proc = p ∧ (sched tw).op? = none ∧
      (∃ v sr dn, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).phase =
        .inUpdateWrite v sr dn) ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).writePos =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).writePos ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).writePosMax =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).writePosMax ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).opSeq =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq ∧
      ∃ t_d v_d sub_d sr_d, t ≤ t_d ∧ t_d < tw ∧ (sched t_d).proc = p ∧ (sched t_d).op? = none ∧
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_d).proc p).phase = .inUpdateSnap v_d sub_d ∧
        afekStep sub_d = .done sr_d ∧
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (t_d + 1)).proc p).phase =
          .inUpdateWrite v_d sr_d (alg1ShouldExit n sr_d
            ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_d).proc p).pid
            ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_d).proc p).opSeq) := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder
  set run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched
  have hfin := afekClient_snap_finishes C ids hids sched hval p hcorr t true (by
    dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [hph0]; rfl)
  obtain ⟨ts, hts, hts_ph⟩ := hfin; simp only [↓reduceIte] at hts_ph
  have hfirst_ex : ∃ d, ∃ v sr dn, ((run (t + d)).proc p).phase = .inUpdateWrite v sr dn := by
    refine ⟨ts - t, ?_⟩; rw [show t + (ts - t) = ts by omega]
    dsimp only [C, alg1_toClient, alg1PhaseToClient] at hts_ph
    cases hq : ((run ts).proc p).phase
    case inUpdateWrite => exact ⟨_, _, _, rfl⟩
    all_goals (dsimp only [run] at hq; rw [hq] at hts_ph; cases hts_ph)
  classical
  set d₀ := Nat.find hfirst_ex; have hd0 := Nat.find_spec hfirst_ex
  have hstay : ∀ j ≤ d₀, ((run (t + j)).proc p).writePos = ((run t).proc p).writePos ∧
      ((run (t + j)).proc p).writePosMax = ((run t).proc p).writePosMax ∧
      ((run (t + j)).proc p).opSeq = ((run t).proc p).opSeq ∧
      ((∃ v sub, ((run (t + j)).proc p).phase = .inUpdateSnap v sub) ∨
        (j = d₀ ∧ ∃ v sr dn, ((run (t + j)).proc p).phase = .inUpdateWrite v sr dn)) := fun j => by
    induction j with
    | zero => intro _; exact ⟨rfl, rfl, rfl, Or.inl ⟨v0, sub0, hph0⟩⟩
    | succ j ih =>
        intro hj; obtain ⟨ihw, ihm, ihs, ihph⟩ := ih (by omega)
        have hsn_j : ∃ v sub, ((run (t + j)).proc p).phase = .inUpdateSnap v sub :=
          ihph.elim id fun ⟨hjd, _⟩ => by omega
        rw [← Nat.add_assoc]; set u := t + j
        obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
        by_cases hpq : p = (sched u).proc
        · subst hpq; obtain ⟨vj, subj, hphj⟩ := hsn_j
          cases hstep with
          | invokeWrite _ _ h _ _ | invokeCollect _ h _ _ | collectSnapStay _ _ _ h _ _ _
          | updateWrite _ _ _ _ h _ | updateCheck _ _ _ h _ _ => rw [hphj] at h; cases h
          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
              have hb := alg1_inWriteLoop_not_idleOrColDone hval u (hstuck u (by omega))
              exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
          | updateSnapStay _ _ _ _ _ _ _ hq' =>
              rw [hq']; exact ⟨ihw, ihm, ihs, Or.inl ⟨_, _, rfl⟩⟩
          | updateSnapDone _ _ _ _ _ _ _ hq' =>
              rw [hq']; refine ⟨ihw, ihm, ihs, ?_⟩
              by_cases hjd : j + 1 = d₀
              · exact Or.inr ⟨hjd, _, _, _, rfl⟩
              · exfalso; have hlt : j + 1 < d₀ := by omega
                exact Nat.find_min hfirst_ex hlt ⟨_, _, _, by rw [← Nat.add_assoc, hq']⟩
        · rw [hother p hpq]; exact ⟨ihw, ihm, ihs, Or.inl hsn_j⟩
  obtain ⟨hw, hm, hs, hph_d⟩ := hstay d₀ le_rfl
  have hwr_d : ∃ v sr dn, ((run (t + d₀)).proc p).phase = .inUpdateWrite v sr dn :=
    hph_d.elim (fun ⟨_, _, hs⟩ => by obtain ⟨_, _, _, hw'⟩ := hd0; rw [hs] at hw'; cases hw') fun ⟨_, h⟩ => h
  obtain ⟨tw, htw_le, htw_p, htw_op, _, htw_eq⟩ := afekClient_nextStep_active C ids sched hval p hcorr (t + d₀) (by
    obtain ⟨_, _, _, hw'⟩ := hwr_d; dsimp only [run] at hw'
    dsimp only [C, alg1_toClient, alg1PhaseToClient]; rw [hw']; simp)
  have hd0_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h => by
    obtain ⟨_, _, _, hw'⟩ := hd0; dsimp only [d₀] at h; dsimp only [run] at hw'
    rw [h, Nat.add_zero, hph0] at hw'; cases hw'
  have hsn_d : ∃ v sub, ((run (t + (d₀ - 1))).proc p).phase = .inUpdateSnap v sub :=
    ((hstay (d₀ - 1) (by omega)).2.2.2).elim id fun ⟨h1, _⟩ => by omega
  obtain ⟨vd, subd, hph_d⟩ := hsn_d; set td := t + (d₀ - 1)
  change ((run td).proc p).phase = _ at hph_d
  have htd1 : t + d₀ = td + 1 := by omega
  obtain ⟨hother_d, hstep_d⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval td
  have htd_p : (sched td).proc = p := by_contra fun hne => by
    have := hother_d p (Ne.symm hne); rw [← htd1] at this; rw [this, hph_d] at hwr_d
    obtain ⟨_, _, _, hw'⟩ := hwr_d; cases hw'
  have hres_d : (sched td).op? = none ∧ ∃ srd, afekStep subd = .done srd ∧
      ((run (td + 1)).proc p).phase = .inUpdateWrite vd srd (alg1ShouldExit n srd
        ((run td).proc p).pid ((run td).proc p).opSeq) := by
    rw [htd_p] at hstep_d
    cases hstep_d with
    | updateSnapDone _ _ _ hop h hd' _ hq' =>
        rw [hph_d] at h; cases h; rw [hq']; exact ⟨hop, _, hd', rfl⟩
    | updateSnapStay _ _ _ _ _ _ _ hq' =>
        obtain ⟨_, _, _, hw'⟩ := hwr_d; rw [htd1, hq'] at hw'; cases hw'
    | invokeWrite _ _ h _ _ | invokeCollect _ h _ _
    | collectSnapStay _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ | updateCheck _ _ _ h _ _ =>
        rw [hph_d] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval td (by rw [htd_p]; exact hstuck td (by omega))
        rw [← htd_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  obtain ⟨htd_op, srd, hd_sr, htd_wr⟩ := hres_d
  have htw_eq' : (run tw).proc p = (run (t + d₀)).proc p := htw_eq
  refine ⟨tw, by omega, htw_p, htw_op, htw_eq'.symm ▸ hwr_d, htw_eq'.symm ▸ hw, htw_eq'.symm ▸ hm,
    htw_eq'.symm ▸ hs, td, vd, subd, srd, by omega, by omega, htd_p, htd_op, hph_d, hd_sr, htd_wr⟩

private theorem alg1_stuck_write_hits_all {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} (hids : Function.Injective ids) {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {p : Fin n'} (hcorr : IsCorrectProc sched p)
    {T_b C : ℕ}
    (hstuck : ∀ t ≥ T_b, Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase)
    (hC : ∀ t ≥ T_b, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).changed.length = C)
    (t_after : ℕ) (ht_after : T_b ≤ t_after) :
    let M := min (n + k - 1) (n + C)
    ∀ r : Fin (n + k - 1), r.1 < M → ∃ tw ≥ t_after, (sched tw).proc = p ∧ (sched tw).op? = none ∧
      (∃ v sr dn, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).phase =
        .inUpdateWrite v sr dn) ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched tw).proc p).writePos % (n + k - 1) = r.1 := by
  set cl := alg1_toClient n k hn hk hkn Val swapOrder
  set run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched
  set M := min (n + k - 1) (n + C)
  have hM_pos : 0 < M := lt_min (by omega) (by omega)
  have hM_le : M ≤ n + k - 1 := min_le_left _ _
  have hcycle_from_snap : ∀ t ≥ T_b, ∀ v sub, ((run t).proc p).phase = .inUpdateSnap v sub →
      ∃ tw tc, t ≤ tw ∧ tw + 1 ≤ tc ∧ (sched tw).proc = p ∧ (sched tw).op? = none ∧
        (∃ v' sr' dn', ((run tw).proc p).phase = .inUpdateWrite v' sr' dn') ∧
        ((run tw).proc p).writePos = ((run t).proc p).writePos ∧
        (sched tc).proc = p ∧ (sched tc).op? = none ∧
        ((run (tc + 1)).proc p).writePosMax = M ∧
        ((run (tc + 1)).proc p).writePos =
          (((run t).proc p).writePos + 1) % max 1 (if swapOrder then ((run t).proc p).writePosMax else M) ∧
        ∃ v2 sub2, ((run (tc + 1)).proc p).phase = .inUpdateSnap v2 sub2 := by
    intro t ht v sub hph
    obtain ⟨tw, htw, htw_p, htw_op, ⟨vw, srw, dnw, htw_ph⟩, hwp, hwm, _⟩ :=
      alg1_stuck_until_write hval hstuck ht v sub hph hids hcorr
    have htw1 : ((run (tw + 1)).proc p).phase = .inUpdateCheck vw dnw ∧
        ((run (tw + 1)).proc p).writePos = ((run tw).proc p).writePos ∧
        ((run (tw + 1)).proc p).writePosMax = ((run tw).proc p).writePosMax := by
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
      rw [htw_p] at hstep; cases hstep with
      | updateWrite _ _ _ _ h hq' => rw [htw_ph] at h; cases h; rw [hq'.2]; exact ⟨rfl, rfl, rfl⟩
      | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw_op] at h; cases h
      | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
      | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw_ph] at h; cases h
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tw (by rw [htw_p]; exact hstuck tw (by omega))
          rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    obtain ⟨tc, htc, htc_p, htc_op, _, htc_eq⟩ := afekClient_nextStep_active cl ids sched hval p hcorr (tw + 1)
      (by dsimp only [run, cl, alg1_toClient, alg1PhaseToClient]; rw [htw1.1]; simp)
    have htc_eq' : (run tc).proc p = (run (tw + 1)).proc p := htc_eq
    have hdn_false : dnw = false := by
      cases dnw with
      | false => rfl
      | true =>
          obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
          have htc_ph : ((run tc).proc (sched tc).proc).phase = .inUpdateCheck vw true := by
            rw [htc_p, htc_eq']; exact htw1.1
          exfalso; cases hstep with
          | updateCheck _ dn _ h _ hq' =>
              rw [htc_ph] at h; cases h; have := hstuck (tc + 1) (by omega)
              rw [← htc_p] at this; rw [hq'] at this
              rcases this with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
          | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
          | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
          | updateSnapDone _ _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ => rw [htc_ph] at h; cases h
          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
              have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact hstuck tc (by omega))
              exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    subst hdn_false
    have htc1 : ((run (tc + 1)).proc p).writePosMax = M ∧
        ((run (tc + 1)).proc p).writePos =
          (((run t).proc p).writePos + 1) % max 1 (if swapOrder then ((run t).proc p).writePosMax else M) ∧
        ∃ v2 sub2, ((run (tc + 1)).proc p).phase = .inUpdateSnap v2 sub2 := by
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
      have htc_ph : ((run tc).proc p).phase = .inUpdateCheck vw false := by rw [htc_eq', htw1.1]
      rw [htc_p] at hstep; cases hstep with
      | updateCheck _ dn _ h _ hq' =>
          rw [htc_ph] at h; cases h; rw [hq', hC tc (by omega), htc_eq', htw1.2.1, htw1.2.2, hwp, hwm]
          exact ⟨rfl, rfl, _, _, rfl⟩
      | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
      | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
      | updateSnapDone _ _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ => rw [htc_ph] at h; cases h
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact hstuck tc (by omega))
          rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    exact ⟨tw, tc, htw, htc, htw_p, htw_op, ⟨vw, srw, false, htw_ph⟩, hwp, htc_p, htc_op, htc1.1, htc1.2.1, htc1.2.2⟩
  have hsnap_reach : ∀ t ≥ T_b, ∃ ts ≥ t, ∃ v s, ((run ts).proc p).phase = .inUpdateSnap v s := fun t ht => by
    rcases hstuck t ht with ⟨v, s, h⟩ | ⟨v, sr, dn, h⟩ | ⟨v, dn, h⟩
    · exact ⟨t, le_rfl, v, s, h⟩
    · obtain ⟨tw, htw, htw_p, htw_op, _, htw_eq⟩ := afekClient_nextStep_active cl ids sched hval p hcorr t
        (by dsimp only [run, cl, alg1_toClient, alg1PhaseToClient]; rw [h]; simp)
      have htw1 : ((run (tw + 1)).proc p).phase = .inUpdateCheck v dn := by
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
        rw [htw_p] at hstep; have htw_ph : ((run tw).proc p).phase = .inUpdateWrite v sr dn := by
          change ((execInf cl.algo ids sched tw).proc p).phase = _; rw [htw_eq]; exact h
        cases hstep with
        | updateWrite _ _ _ _ h' hq' => rw [htw_ph] at h'; cases h'; rw [hq'.2]
        | invokeWrite _ h' _ _ _ | invokeCollect h' _ _ _ => rw [htw_op] at h'; cases h'
        | updateSnapStay _ _ _ _ h' _ _ _ | collectSnapStay _ _ _ h' _ _ _
        | updateSnapDone _ _ _ _ h' _ _ _ | updateCheck _ _ _ h' _ _ => rw [htw_ph] at h'; cases h'
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            have hb := alg1_inWriteLoop_not_idleOrColDone hval tw (by rw [htw_p]; exact hstuck tw (by omega))
            rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
      obtain ⟨tc, htc, htc_p, htc_op, _, htc_eq⟩ := afekClient_nextStep_active cl ids sched hval p hcorr (tw + 1)
        (by dsimp only [run, cl, alg1_toClient, alg1PhaseToClient] at htw1 ⊢; rw [htw1]; simp)
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
      rw [htc_p] at hstep; have htc_ph : ((run tc).proc p).phase = .inUpdateCheck v dn := by
        change ((execInf cl.algo ids sched tc).proc p).phase = _; rw [htc_eq]; exact htw1
      cases hstep with
      | updateCheck _ dn' _ h' _ hq' =>
          rw [htc_ph] at h'; cases h'; cases dn with
          | false => refine ⟨tc + 1, by omega, v, afekInit (n + k - 1) (Alg1Data Val), ?_⟩; rw [hq']; rfl
          | true =>
              exfalso; have := hstuck (tc + 1) (by omega); rw [hq'] at this
              rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      | invokeWrite _ h' _ _ _ | invokeCollect h' _ _ _ => rw [htc_op] at h'; cases h'
      | updateSnapStay _ _ _ _ h' _ _ _ | collectSnapStay _ _ _ h' _ _ _
      | updateSnapDone _ _ _ _ h' _ _ _ | updateWrite _ _ _ _ h' _ => rw [htc_ph] at h'; cases h'
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact hstuck tc (by omega))
          rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    · obtain ⟨tc, htc, htc_p, htc_op, _, htc_eq⟩ := afekClient_nextStep_active cl ids sched hval p hcorr t
        (by dsimp only [run, cl, alg1_toClient, alg1PhaseToClient]; rw [h]; simp)
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
      rw [htc_p] at hstep; have htc_ph : ((run tc).proc p).phase = .inUpdateCheck v dn := by
        change ((execInf cl.algo ids sched tc).proc p).phase = _; rw [htc_eq]; exact h
      cases hstep with
      | updateCheck _ dn' _ h' _ hq' =>
          rw [htc_ph] at h'; cases h'; cases dn with
          | false => refine ⟨tc + 1, by omega, v, afekInit (n + k - 1) (Alg1Data Val), ?_⟩; rw [hq']; rfl
          | true =>
              exfalso; have := hstuck (tc + 1) (by omega); rw [hq'] at this
              rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      | invokeWrite _ h' _ _ _ | invokeCollect h' _ _ _ => rw [htc_op] at h'; cases h'
      | updateSnapStay _ _ _ _ h' _ _ _ | collectSnapStay _ _ _ h' _ _ _
      | updateSnapDone _ _ _ _ h' _ _ _ | updateWrite _ _ _ _ h' _ => rw [htc_ph] at h'; cases h'
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact hstuck tc (by omega))
          rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  obtain ⟨ts0, hts0, v0, s0, hph0⟩ := hsnap_reach t_after ht_after
  obtain ⟨_, tc0, htw0, htc0, _, _, _, _, _, _, hwm1, _, v1, s1, hph1⟩ :=
    hcycle_from_snap ts0 (by omega) v0 s0 hph0
  obtain ⟨_, tc1, htw1, htc1, _, _, _, _, _, _, hwm2, hwp2, v2, s2, hph2⟩ :=
    hcycle_from_snap (tc0 + 1) (by omega) v1 s1 hph1
  set t_w := tc1 + 1; set wp0 := ((run t_w).proc p).writePos
  have hwp0_lt : wp0 < M := by
    rw [hwp2, hwm1]
    have hmx : max 1 (if swapOrder then M else M) = M := by split_ifs <;> omega
    rw [hmx]; exact Nat.mod_lt _ hM_pos
  have hwalk : ∀ j : ℕ, ∃ tj ≥ t_w, ((run tj).proc p).writePosMax = M ∧
      ((run tj).proc p).writePos = (wp0 + j) % M ∧
      (∃ vj sj, ((run tj).proc p).phase = .inUpdateSnap vj sj) := fun j => by
    induction j with
    | zero => exact ⟨t_w, le_rfl, hwm2, by simp [wp0, Nat.mod_eq_of_lt hwp0_lt], v2, s2, hph2⟩
    | succ j ih =>
        obtain ⟨tj, htj, hwj, hwpj, vj, sj, hphj⟩ := ih
        obtain ⟨_, tc', htw', htc', _, _, _, _, _, _, hwm', hwp', v', s', hph'⟩ :=
          hcycle_from_snap tj (by omega) vj sj hphj
        refine ⟨tc' + 1, by omega, hwm', ?_, v', s', hph'⟩
        have hmx : max 1 (if swapOrder then ((run tj).proc p).writePosMax else M) = M := by
          rw [hwj]; split_ifs <;> omega
        rw [hwp', hmx, hwpj, Nat.mod_add_mod, Nat.add_assoc]
  dsimp only; intro r hr
  have hM_ge : 1 ≤ M := hM_pos
  set j := (M - wp0 + r.1) % M
  obtain ⟨tj, htj, hwj, hwpj, vj, sj, hphj⟩ := hwalk j
  obtain ⟨tw, tc', htw, _, htw_p, htw_op, htw_ph, htw_wp, _⟩ := hcycle_from_snap tj (by omega) vj sj hphj
  refine ⟨tw, by omega, htw_p, htw_op, htw_ph, ?_⟩
  have hmod_r : (wp0 + j) % M = r.1 := by
    dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl M), ← Nat.add_mod]
    rw [show wp0 + (M - wp0 + r.1) = M + r.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  change ((run tw).proc p).writePos % (n + k - 1) = r.1
  rw [htw_wp, hwpj, hmod_r, Nat.mod_eq_of_lt (lt_of_lt_of_le hr hM_le)]

private theorem alg1_inUpdateWrite_self_cumViews {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) : ∀ t (p : Fin n'),
    ((∃ v sr dn, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase = .inUpdateWrite v sr dn) ∨
      (∃ v dn, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase = .inUpdateCheck v dn) ∨
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase = .inUpdateRet) →
    ∃ e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).cumViews,
      e.1 = ids p ∧ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq ≤ e.2.1 := by
  intro t; induction t with
  | zero => intro p h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
  | succ t ih =>
      intro p h; obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t
      by_cases hpq : p = (sched t).proc
      · subst hpq
        have hpid : ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc (sched t).proc).pid =
            ids (sched t).proc := by
          rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (t := t) (T := t) le_rfl]
          exact (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids (infPrefix sched t)
            (validSchedFrom_infPrefix hval t) t (by rw [infPrefix_length])).1 _
        cases hstep with
        | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' =>
            rw [hq'] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
        | updateSnapStay _ _ _ _ _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' =>
            rw [hq'] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
        | updateSnapDone v sr_sub sr _ _ _ _ hq' =>
            rw [hq']; dsimp only; rw [hpid]
            obtain ⟨e1, he1, ha1, hb1⟩ := alg1UpsertView_incorp_self (ids (sched t).proc)
              ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc (sched t).proc).opSeq v
              ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc (sched t).proc).cumViews
            obtain ⟨e2, he2, ha2, hb2⟩ := alg1MergeViews_incorp_cur sr _ he1
            exact ⟨e2, he2, ha2.trans ha1, le_trans hb1 hb2⟩
        | updateWrite _ _ _ _ hph hq' => rw [hq'.2]; exact ih _ (Or.inl ⟨_, _, _, hph⟩)
        | updateCheck _ dn _ hph _ hq' =>
            rw [hq'] at h ⊢; cases dn
            · simp only [Bool.false_eq_true, ↓reduceIte] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
            · exact ih _ (Or.inr (Or.inl ⟨_, _, hph⟩))
        | idleOrColDone _ h1 _ hopseq hcv _ _ _ _ _ _ _ =>
            rw [hopseq, hcv]; rcases h1 with hi | ⟨_, hc⟩ <;> [rw [hi] at h; rw [hc] at h] <;>
              rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
      · rw [hother p hpq] at h ⊢; exact ih p h

/-- If a correct process `p` is stuck in a `Write` from `T_b` onward and its `(ids p, c_p)` entry
persists in some register at every step `≥ T_mem`, then `p` eventually reads `≥ n` incorporating
registers and completes its `Write`, yielding a contradiction. -/
theorem alg1_blocked_terminates_of_mem_forever {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n' Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {p : Fin n'} (hcorr : IsCorrectProc sched p)
    {T_b T_mem : ℕ}
    (hstuck : ∀ t ≥ T_b, Alg1InWriteLoop ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).phase ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq =
        ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched T_b).proc p).opSeq ∧
      1 ≤ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc p).opSeq)
    (hmem : ∀ t ≥ T_mem, ∃ r c0, (execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).mem r = some c0 ∧
      alg1Incorp (ids p) ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched T_b).proc p).opSeq c0.val = true) :
    False := by
  classical
  set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
  set c_p := ((run T_b).proc p).opSeq
  let KnownS (s : Alg1State n k Val) : Prop := ∃ e ∈ s.cumViews, e.1 = ids p ∧ c_p ≤ e.2.1
  let KnownD (d : Alg1Data Val) : Prop := alg1Incorp (ids p) c_p d = true
  have hknownS_mono : ∀ {q t1 t2}, t1 ≤ t2 → KnownS ((run t1).proc q) → KnownS ((run t2).proc q) :=
    fun h12 ⟨e, he, ha, hb⟩ =>
      let ⟨e', he', ha', hb'⟩ := alg1_inf_cumViews_mono hval h12 _ e he; ⟨e', he', ha'.trans ha, le_trans hb hb'⟩
  have hq_dich : ∀ q : Fin n', ∃ T_q ≥ max T_b T_mem, ∀ t ≥ T_q,
      ((sched t).proc = q → (sched t).op? = none →
        (∃ v sr dn, ((run t).proc q).phase = .inUpdateWrite v sr dn) → KnownS ((run t).proc q)) := by
    intro q
    let SnapDoneAt (t : ℕ) := T_mem ≤ t ∧ (sched t).proc = q ∧ (sched t).op? = none ∧
      ∃ v sub sr, ((run t).proc q).phase = .inUpdateSnap v sub ∧ afekStep sub = .done sr
    by_cases htwo : ∃ t1 t2, t1 < t2 ∧ SnapDoneAt t1 ∧ SnapDoneAt t2
    · obtain ⟨t1, t2, ht12, ⟨ht1_m, h1p, h1op, v1, sub1, sr1, hph1, hd1⟩,
          ⟨_, h2p, h2op, v2, sub2, sr2, hph2, hd2⟩⟩ := htwo
      set T := t2 + 1; have hvalT := validSchedFrom_infPrefix hval T
      have hph2' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T) t2).proc q).phase = .inUpdateSnap v2 sub2 := by
        rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t2 ≤ T)]; exact hph2
      obtain ⟨es, τ, hes_le, hτ_le, hes_init, hes_some, hτeq⟩ :=
        alg1_snap_lin_win hn hk hkn swapOrder ids hids (infPrefix sched T) hvalT
          (by rw [infPrefix_length]; omega) hph2' hd2
      have hgt1 : t1 + 1 ≤ es := by_contra fun hle => by
        have h1_w : ∃ v sr dn, ((run (t1 + 1)).proc q).phase = .inUpdateWrite v sr dn := by
          obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t1
          rw [h1p] at hstep; cases hstep with
          | updateSnapDone _ _ _ _ h hd _ hq' => rw [hph1] at h; cases h; rw [hq']; exact ⟨_, _, _, rfl⟩
          | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [h1op] at h; cases h
          | updateSnapStay _ _ _ _ h hno _ _ => rw [hph1] at h; cases h; exact absurd hd1 (hno sr1)
          | collectSnapStay _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ | updateCheck _ _ _ h _ _ =>
              rw [hph1] at h; cases h
          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
              have hb := alg1_inWriteLoop_not_idleOrColDone hval t1 (by rw [h1p]; exact Or.inl ⟨_, _, hph1⟩)
              rw [← h1p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
        have hm_s := hes_some (t1 + 1) (by omega) (by omega)
        rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t1 + 1 ≤ T)] at hm_s
        obtain ⟨_, _, _, hpw⟩ := h1_w; dsimp only [run] at hpw; rw [hpw] at hm_s
        simp [alg1PhaseToClient, afekClientSnap?] at hm_s
      obtain ⟨r, c0, hrc0, hinc⟩ := hmem τ (by omega)
      have hks_t2 : KnownS ((run (t2 + 1)).proc q) := by
        dsimp only [run]; rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := T))]
        have hsd := alg1_snapDone_proc hvalT (by rw [infPrefix_length]; omega)
          (by rw [infPrefix_getElem sched (Nat.lt_succ_self t2)]; exact h2p)
          (by rw [infPrefix_getElem sched (Nat.lt_succ_self t2)]; exact h2op) hph2' hd2
        rw [hsd]; simp only [alg1Incorp_iff] at hinc; obtain ⟨e, he, ha, hb⟩ := hinc
        have hsr : sr2 r = some c0.val := by
          rw [hτeq r, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τ ≤ T), hrc0]; rfl
        exact alg1MergeViews_incorp_snap sr2 _ hsr he |>.imp fun e' ⟨h1, h2, h3⟩ => ⟨h1, h2.trans ha, le_trans hb h3⟩
      exact ⟨max (max T_b T_mem) (t2 + 1), le_max_left _ _, fun t ht _ _ _ => hknownS_mono (by omega) hks_t2⟩
    · have hex_one : ∃ T1 ≥ max T_b T_mem, ∀ t ≥ T1, ¬ SnapDoneAt t := by
        by_cases hex1 : ∃ t1, SnapDoneAt t1
        · obtain ⟨t1, ht1⟩ := hex1
          exact ⟨max (max T_b T_mem) (t1 + 1), le_max_left _ _, fun t2 ht2 ht2_sd =>
            htwo ⟨t1, t2, by omega, ht1, ht2_sd⟩⟩
        · exact ⟨max T_b T_mem, le_rfl, fun t _ ht_sd => hex1 ⟨t, ht_sd⟩⟩
      obtain ⟨T1, hT1_ge, hT1⟩ := hex_one
      have hfin_wr : ∃ T_q ≥ T1, ∀ t ≥ T_q, (sched t).proc = q → (sched t).op? = none →
          ∀ v sr dn, ((run t).proc q).phase ≠ .inUpdateWrite v sr dn := by
        by_cases hw1 : ∃ t1 ≥ T1, (sched t1).proc = q ∧ (sched t1).op? = none ∧
            ∃ v sr dn, ((run t1).proc q).phase = .inUpdateWrite v sr dn
        · obtain ⟨t1, ht1, h1p, h1op, v1, sr1, dn1, hph1⟩ := hw1
          have hno_wr_aft : ∀ d : ℕ, ∀ v sr dn, ((run (t1 + 1 + d)).proc q).phase ≠ .inUpdateWrite v sr dn := by
            intro d; induction d with
            | zero =>
                obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t1
                rw [h1p] at hstep; cases hstep with
                | updateWrite _ _ _ _ h hq' => rw [hph1] at h; cases h; rw [hq'.2]; intro _ _ _ he; cases he
                | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [h1op] at h; cases h
                | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
                | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [hph1] at h; cases h
                | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
                    rcases h1 with hi | ⟨_, hc⟩ <;> [rw [hi]; rw [hc]] <;> intro _ _ _ he <;> cases he
            | succ d ih =>
                rw [← Nat.add_assoc]; set u := t1 + 1 + d
                obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
                by_cases hqp : q = (sched u).proc
                · subst hqp; cases hstep with
                  | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
                  | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; intro _ _ _ he; cases he
                  | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; intro _ _ _ he; cases he
                  | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> intro _ _ _ he <;> cases he
                  | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
                      rcases h1 with hi | ⟨_, hc⟩ <;> [rw [hi]; rw [hc]] <;> intro _ _ _ he <;> cases he
                  | updateSnapDone _ sub sr hop hph haf _ _ =>
                      exfalso; exact hT1 u (by omega) ⟨by omega, rfl, hop, _, sub, sr, hph, haf⟩
                · rw [hother q hqp]; exact ih
          refine ⟨t1 + 1, by omega, fun t2 ht2 _ _ v2 sr2 dn2 hph2 => ?_⟩
          exact hno_wr_aft (t2 - (t1 + 1)) v2 sr2 dn2 (by rw [show t1 + 1 + (t2 - (t1 + 1)) = t2 by omega]; exact hph2)
        · push Not at hw1; exact ⟨T1, le_rfl, fun t ht hqp hop v sr dn hph => hw1 t ht hqp hop v sr dn hph⟩
      obtain ⟨T_q, hTq_ge, hTq⟩ := hfin_wr
      exact ⟨T_q, le_trans hT1_ge hTq_ge, fun t ht hqp hop hw =>
        let ⟨v, sr, dn, hph⟩ := hw; absurd hph (hTq t ht hqp hop v sr dn)⟩
  set T_all := max (max T_b T_mem) (Finset.univ.sup fun q : Fin n' => (hq_dich q).choose)
  have hmem_stay : ∀ r u, T_all ≤ u → (∃ c0, (run u).mem r = some c0 ∧ KnownD c0.val) →
      ∃ c0, (run (u + 1)).mem r = some c0 ∧ KnownD c0.val := fun r u hu ⟨c0, hrc, hkd⟩ => by
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
    cases hstep with
    | invokeWrite _ _ _ hm _ | invokeCollect _ _ hm _ | updateSnapStay _ _ _ _ _ _ hm _
    | collectSnapStay _ _ _ _ _ hm _ | updateSnapDone _ _ _ _ _ _ hm _ | updateCheck _ _ _ _ hm _
    | idleOrColDone _ _ hm _ _ _ _ _ _ _ _ _ => rw [hm]; exact ⟨c0, hrc, hkd⟩
    | updateWrite _ _ _ hop hph hw =>
        rw [hw.1]; set q := (sched u).proc
        by_cases hrr : r = ⟨((run u).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
        · subst hrr; rw [Function.update_self]; refine ⟨_, rfl, alg1Incorp_iff.2 ?_⟩
          obtain ⟨e, he, ha, hb⟩ := (hq_dich q).choose_spec.2 u
            (le_trans (Finset.le_sup (f := fun q : Fin n' => (hq_dich q).choose) (Finset.mem_univ q))
              (le_trans (le_max_right _ _) hu)) rfl hop ⟨_, _, _, hph⟩
          exact ⟨e, he, ha, hb⟩
        · rw [Function.update_of_ne hrr]; exact ⟨c0, hrc, hkd⟩
  have hmem_forever : ∀ r t0, T_all ≤ t0 → (∃ c0, (run t0).mem r = some c0 ∧ KnownD c0.val) →
      ∀ t ≥ t0, ∃ c0, (run t).mem r = some c0 ∧ KnownD c0.val := fun r t0 ht0 h0 t ht => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht; induction d with
    | zero => exact h0
    | succ d ih => rw [← Nat.add_assoc]; exact hmem_stay r (t0 + d) (by omega) ih
  have hex_C : ∃ T_chg ≥ T_b, ∃ C : ℕ, ∀ t ≥ T_chg, ((run t).proc p).changed.length = C := by
    have hne : (Set.range fun t => ((run (T_b + t)).proc p).changed.length).Nonempty := ⟨_, 0, rfl⟩
    have hbd : BddAbove (Set.range fun t => ((run (T_b + t)).proc p).changed.length) :=
      ⟨n' - 1, fun _ ⟨t, ht⟩ => ht ▸ (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_b + t) p).2.2⟩
    obtain ⟨d0, hd0⟩ := (Nat.sSup_mem hne hbd : sSup _ ∈ _)
    refine ⟨T_b + d0, by omega, ((run (T_b + d0)).proc p).changed.length, fun t ht => ?_⟩
    have hle : ((run t).proc p).changed.length ≤ sSup (Set.range fun d => ((run (T_b + d)).proc p).changed.length) :=
      le_csSup hbd ⟨t - T_b, by dsimp only; rw [show T_b + (t - T_b) = t by omega]⟩
    have hge : ((run (T_b + d0)).proc p).changed.length ≤ ((run t).proc p).changed.length := by
      have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_b + d0) p).1
      have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval t p).1
      rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
      exact Finset.card_le_card fun uid hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval ht
        (fun u hu1 _ => by
          rcases (hstuck u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
            intro e <;> rw [e] at h <;> cases h)
        uid (List.mem_toFinset.1 hu))
    rw [← hd0] at hle; exact Nat.le_antisymm hle hge
  obtain ⟨T_chg, hTchg, C, hC⟩ := hex_C; set T_cut := max T_all T_chg
  have hwr_each : ∀ j : Fin n, ∃ tw ≥ T_cut, ∀ t ≥ tw + 1,
      ∃ c0, (run t).mem ⟨j.1, by omega⟩ = some c0 ∧ KnownD c0.val := fun j => by
    obtain ⟨tw, htw, htw_p, htw_op, ⟨vw, srw, dnw, htw_ph⟩, htw_wp⟩ :=
      alg1_stuck_write_hits_all hids hval hcorr (fun t ht => (hstuck t (le_trans hTchg ht)).1)
        hC T_cut (le_max_right _ _) ⟨j.1, by omega⟩
        (show ((⟨j.1, by omega⟩ : Fin (n + k - 1)).1) < min (n + k - 1) (n + C) by simp; omega)
    refine ⟨tw, htw, hmem_forever _ (tw + 1) (by omega) ?_⟩
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
    rw [htw_p] at hstep; cases hstep with
    | updateWrite _ _ _ _ h hw =>
        rw [htw_ph] at h; cases h; rw [hw.1]
        have hreg : (⟨((run tw).proc p).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + k - 1)) =
            ⟨j.1, by omega⟩ := Fin.ext htw_wp
        rw [← hreg, Function.update_self]; refine ⟨_, rfl, alg1Incorp_iff.2 ?_⟩
        obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval tw p (Or.inl ⟨vw, srw, dnw, htw_ph⟩)
        exact ⟨e, he, ha, (hstuck tw (by omega)).2.1 ▸ hb⟩
    | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw_op] at h; cases h
    | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
    | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw_ph] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval tw (by rw [htw_p]; exact (hstuck tw (by omega)).1)
        rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  set T_full := max T_cut (Finset.univ.sup fun j : Fin n => (hwr_each j).choose + 1)
  have hmem_all : ∀ t ≥ T_full, ∀ j : Fin n, ∃ c0, (run t).mem ⟨j.1, by omega⟩ = some c0 ∧ KnownD c0.val :=
    fun t ht j => (hwr_each j).choose_spec.2 t
      (le_trans (Finset.le_sup (f := fun j : Fin n => (hwr_each j).choose + 1) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) ht))
  have hsnap_after : ∃ tc ≥ T_full, (sched tc).proc = p ∧ (sched tc).op? = none ∧
      ∃ vc, ((run tc).proc p).phase = .inUpdateCheck vc false := by
    obtain ⟨tw, htw, htw_p, htw_op, ⟨vw, srw, dnw, htw_ph⟩, _⟩ :=
      alg1_stuck_write_hits_all hids hval hcorr (fun t ht => (hstuck t (le_trans hTchg ht)).1)
        hC T_full (le_trans (le_max_right _ _) (le_max_left _ _)) ⟨0, by omega⟩
        (show ((⟨0, by omega⟩ : Fin (n + k - 1)).1) < min (n + k - 1) (n + C) by simp; omega)
    have htw1 : ((run (tw + 1)).proc p).phase = .inUpdateCheck vw dnw := by
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
      rw [htw_p] at hstep; cases hstep with
      | updateWrite _ _ _ _ h hw => rw [htw_ph] at h; cases h; rw [hw.2]
      | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw_op] at h; cases h
      | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
      | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw_ph] at h; cases h
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tw (by rw [htw_p]; exact (hstuck tw (by omega)).1)
          rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    obtain ⟨tc, htc, htc_p, htc_op, _, htc_eq⟩ := afekClient_nextStep_active (alg1_toClient n k hn hk hkn Val swapOrder)
      ids sched hval p hcorr (tw + 1) (by
        dsimp only [alg1_toClient, alg1PhaseToClient]; rw [htw1]; simp)
    have htc_ph : ((run tc).proc p).phase = .inUpdateCheck vw dnw := by
      change ((execInf (alg1_toClient n k hn hk hkn Val swapOrder).algo ids sched tc).proc p).phase = _
      rw [htc_eq]; exact htw1
    cases dnw with
    | false => exact ⟨tc, by omega, htc_p, htc_op, vw, htc_ph⟩
    | true =>
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
        rw [htc_p] at hstep; cases hstep with
        | updateCheck _ dn' _ h _ hq' =>
            rw [htc_ph] at h; cases h; have := (hstuck (tc + 1) (by omega)).1; rw [hq'] at this
            rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
        | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
        | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
        | updateSnapDone _ _ _ _ h _ _ _ => rw [htc_ph] at h; cases h
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact (hstuck tc (by omega)).1)
            rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
        | updateWrite _ _ _ _ h _ => rw [htc_ph] at h; cases h
  obtain ⟨tc, htc_ge, htc_p, htc_op, vc, htc_chk⟩ := hsnap_after
  have htc1 : ∃ sub1, ((run (tc + 1)).proc p).phase = .inUpdateSnap vc sub1 := by
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
    rw [htc_p] at hstep; cases hstep with
    | updateCheck _ _ _ h _ hq' => rw [htc_chk] at h; cases h; rw [hq']; exact ⟨_, rfl⟩
    | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
    | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
    | updateSnapDone _ _ _ _ h _ _ _ => rw [htc_chk] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval tc (by rw [htc_p]; exact (hstuck tc (by omega)).1)
        rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    | updateWrite _ _ _ _ h _ => rw [htc_chk] at h; cases h
  obtain ⟨sub1, htc1_ph⟩ := htc1
  obtain ⟨_, _, _, _, _, _, _, _, t_d, v_d, sub_d, sr_d, htd_ge, _, htd_p, htd_op, htd_ph, hd_sr, htd_wr⟩ :=
    alg1_stuck_until_write hval (fun t ht => (hstuck t ht).1) (by omega : T_b ≤ tc + 1) vc sub1 htc1_ph hids hcorr
  set T := t_d + 1; have hvalT := validSchedFrom_infPrefix hval T
  have hph_td' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T) t_d).proc p).phase =
      .inUpdateSnap v_d sub_d := by
    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_d ≤ T)]; exact htd_ph
  obtain ⟨es, τ, hes_le, hτ_le, _, hes_some, hτeq⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids
    (infPrefix sched T) hvalT (by rw [infPrefix_length]; omega) hph_td' hd_sr
  have hes_gt : tc + 1 ≤ es := by_contra fun hle => by
    have hm_s := hes_some tc (by omega) (by omega)
    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : tc ≤ T)] at hm_s
    rw [htc_chk] at hm_s; simp [alg1PhaseToClient, afekClientSnap?] at hm_s
  have hTb_td : T_b ≤ t_d := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans htc_ge (by omega)))))
  have hcnt : n ≤ alg1IncorpCount sr_d (ids p) c_p := by
    rw [alg1IncorpCount, list_countP_finRange]
    have hsub : Finset.univ.image (fun j : Fin n => (⟨j.1, by omega⟩ : Fin (n + k - 1))) ⊆ Finset.univ.filter
        fun r => (match sr_d r with | none => false | some d => alg1Incorp (ids p) c_p d) = true := by
      intro r hr; rcases Finset.mem_image.1 hr with ⟨j, _, rfl⟩
      obtain ⟨c0, hrc0, hkd⟩ := hmem_all τ (by omega) j
      have hsr : sr_d ⟨j.1, by omega⟩ = some c0.val := by
        rw [hτeq ⟨j.1, by omega⟩, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τ ≤ T), hrc0]; rfl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hsr]; exact hkd⟩
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)), Finset.card_univ, Fintype.card_fin]
  have hpid_td : ((run t_d).proc p).pid = ids p := by
    dsimp only [run]; rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_d ≤ T)]
    exact (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids (infPrefix sched T) hvalT
      t_d (by rw [infPrefix_length]; omega)).1 p
  have hse_true : alg1ShouldExit n sr_d ((run t_d).proc p).pid ((run t_d).proc p).opSeq = true := by
    rw [hpid_td, (hstuck t_d hTb_td).2.1]; simp [alg1ShouldExit, hcnt]
  rw [hse_true] at htd_wr
  obtain ⟨tw', htw', htw'_p, htw'_op, _, htw'_eq⟩ :=
    afekClient_nextStep_active (alg1_toClient n k hn hk hkn Val swapOrder) ids sched hval p hcorr (t_d + 1) (by
      dsimp only [alg1_toClient, alg1PhaseToClient]; rw [htd_wr]; simp)
  have htw'_ph : ((run tw').proc p).phase = .inUpdateWrite v_d sr_d true := by
    change ((execInf (alg1_toClient n k hn hk hkn Val swapOrder).algo ids sched tw').proc p).phase = _
    rw [htw'_eq]; exact htd_wr
  have htw'1 : ((run (tw' + 1)).proc p).phase = .inUpdateCheck v_d true := by
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw'
    rw [htw'_p] at hstep; cases hstep with
    | updateWrite _ _ _ _ h hw => rw [htw'_ph] at h; cases h; rw [hw.2]
    | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw'_op] at h; cases h
    | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
    | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw'_ph] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval tw' (by rw [htw'_p]; exact (hstuck tw' (by omega)).1)
        rw [← htw'_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  obtain ⟨tc', htc', htc'_p, htc'_op, _, htc'_eq⟩ :=
    afekClient_nextStep_active (alg1_toClient n k hn hk hkn Val swapOrder) ids sched hval p hcorr (tw' + 1) (by
      dsimp only [alg1_toClient, alg1PhaseToClient]; rw [htw'1]; simp)
  have htc'_ph : ((run tc').proc p).phase = .inUpdateCheck v_d true := by
    change ((execInf (alg1_toClient n k hn hk hkn Val swapOrder).algo ids sched tc').proc p).phase = _
    rw [htc'_eq]; exact htw'1
  obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc'
  rw [htc'_p] at hstep; cases hstep with
  | updateCheck _ dn' _ h _ hq' =>
      rw [htc'_ph] at h; cases h; have := (hstuck (tc' + 1) (by omega)).1; rw [hq'] at this
      rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
  | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc'_op] at h; cases h
  | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
  | updateSnapDone _ _ _ _ h _ _ _ => rw [htc'_ph] at h; cases h
  | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
      have hb := alg1_inWriteLoop_not_idleOrColDone hval tc'
        (by rw [htc'_p]; exact (hstuck tc' (by omega)).1)
      rw [← htc'_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  | updateWrite _ _ _ _ h _ => rw [htc'_ph] at h; cases h

/-- **Lemma 3** (`ImbsKR17` Lemma 3, generalized to any run with no process completing infinitely
many `Write`s): if `corr \ prog` is nonempty while `progW = ∅`, a static uncovered register
`r* < n` preserves some stuck process's entry forever, contradicting
`alg1_blocked_terminates_of_mem_forever`. -/
theorem alg1_write_one_lock_free {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (corr prog : Finset (Fin n))
    (hcorr : ∀ p, p ∈ corr ↔ IsCorrectProc sched p)
    (hprog : ∀ p, p ∈ prog ↔ MakesProgress (alg1 n k hn hk hkn Val swapOrder) ids sched p)
    (hnonempty : (corr \ prog).Nonempty)
    (hno_inf_w : ∀ q ∈ prog, ¬ Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q) : False := by
  classical
  set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
  have hblk : ∀ p : Fin n, p ∈ corr \ prog → ∃ T_b : ℕ, ∀ t ≥ T_b,
      Alg1InWriteLoop ((run t).proc p).phase ∧ ((run t).proc p).opSeq = ((run T_b).proc p).opSeq ∧
        1 ≤ ((run t).proc p).opSeq := fun p hp =>
    alg1_inf_no_progress_stuck_write hids hval ((hcorr p).1 (Finset.mem_sdiff.1 hp).1)
      (fun h => (Finset.mem_sdiff.1 hp).2 ((hprog p).2 h))
  have hnw_other : ∀ q : Fin n, q ∉ corr \ prog → ∃ T_nw : ℕ, ∀ t ≥ T_nw,
      (sched t).proc = q → (sched t).op? = none →
      ∀ v sr dn, ((run t).proc q).phase ≠ .inUpdateWrite v sr dn := fun q hq => by
    have hq_nw : ¬ Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q := fun hcw => by
      by_cases hqp : q ∈ prog
      · exact hno_inf_w q hqp hcw
      · exact hqp ((hprog q).2 fun t0 => let ⟨t, ht, h1, h2, h3, ni, hs⟩ := hcw t0; ⟨t, ht, h1, h2, h3, _, ni, hs⟩)
    exact (alg1_inf_proc_finite_writes_cutoff hval q hq_nw).2 fun hcq => by_contra fun hnp =>
      hq (Finset.mem_sdiff.2 ⟨(hcorr q).2 hcq, fun hp => hnp ((hprog q).1 hp)⟩)
  choose T_blk hT_blk using fun p (hp : p ∈ corr \ prog) => hblk p hp
  choose T_nw hT_nw using fun q (hq : q ∉ corr \ prog) => hnw_other q hq
  set T₀ := max ((corr \ prog).attach.sup fun x => T_blk x.1 x.2)
    ((Finset.univ \ (corr \ prog)).attach.sup fun x => T_nw x.1 (Finset.mem_sdiff.1 x.2).2)
  have hT0_blk : ∀ p ∈ corr \ prog, ∀ t ≥ T₀,
      Alg1InWriteLoop ((run t).proc p).phase ∧ ((run t).proc p).opSeq = ((run T₀).proc p).opSeq ∧
        1 ≤ ((run t).proc p).opSeq := fun p hp t ht => by
    have hle : T_blk p hp ≤ T₀ := le_trans (Finset.le_sup (f := fun x : {x // x ∈ corr \ prog} => T_blk x.1 x.2)
      (Finset.mem_attach _ ⟨p, hp⟩)) (le_max_left _ _)
    have h1 := hT_blk p hp t (le_trans hle ht); have h2 := hT_blk p hp T₀ hle
    exact ⟨h1.1, h1.2.1.trans h2.2.1.symm, h1.2.2⟩
  have hT0_nw : ∀ q ∉ corr \ prog, ∀ t ≥ T₀, (sched t).proc = q → (sched t).op? = none →
      ∀ v sr dn, ((run t).proc q).phase ≠ .inUpdateWrite v sr dn := fun q hq t ht =>
    hT_nw q hq t (le_trans (le_trans (Finset.le_sup (f := fun x : {x // x ∈ Finset.univ \ (corr \ prog)} =>
      T_nw x.1 (Finset.mem_sdiff.1 x.2).2) (Finset.mem_attach _ ⟨q, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hq⟩⟩))
      (le_max_right _ _)) ht)
  obtain ⟨p₀, hp0⟩ := hnonempty
  have hex_C0 : ∃ T_chg ≥ T₀, ∃ C₀ : ℕ, ∀ t ≥ T_chg, ((run t).proc p₀).changed.length = C₀ := by
    have hne : (Set.range fun t => ((run (T₀ + t)).proc p₀).changed.length).Nonempty := ⟨_, 0, rfl⟩
    have hbd : BddAbove (Set.range fun t => ((run (T₀ + t)).proc p₀).changed.length) :=
      ⟨n - 1, fun _ ⟨t, ht⟩ => ht ▸ (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T₀ + t) p₀).2.2⟩
    obtain ⟨d0, hd0⟩ := (Nat.sSup_mem hne hbd : sSup _ ∈ _)
    refine ⟨T₀ + d0, by omega, ((run (T₀ + d0)).proc p₀).changed.length, fun t ht => ?_⟩
    have hle : ((run t).proc p₀).changed.length ≤ sSup (Set.range fun d => ((run (T₀ + d)).proc p₀).changed.length) :=
      le_csSup hbd ⟨t - T₀, by dsimp only; rw [show T₀ + (t - T₀) = t by omega]⟩
    have hge : ((run (T₀ + d0)).proc p₀).changed.length ≤ ((run t).proc p₀).changed.length := by
      have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T₀ + d0) p₀).1
      have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval t p₀).1
      rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
      exact Finset.card_le_card fun uid hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval ht
        (fun u hu1 _ => by
          rcases (hT0_blk p₀ hp0 u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
            intro e <;> rw [e] at h <;> cases h)
        uid (List.mem_toFinset.1 hu))
    rw [← hd0] at hle; exact Nat.le_antisymm hle hge
  obtain ⟨T_chg, hTchg, C₀, hC0⟩ := hex_C0
  have hmem_stay : ∀ r u, T₀ ≤ u → (∃ c0, (run u).mem r = some c0 ∧
        ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true) →
      ∃ c0, (run (u + 1)).mem r = some c0 ∧
        ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true := by
    intro r u hu ⟨c0, hrc, q0, hq0, hinc0⟩
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
    cases hstep with
    | invokeWrite _ _ _ hm _ | invokeCollect _ _ hm _ | updateSnapStay _ _ _ _ _ _ hm _
    | collectSnapStay _ _ _ _ _ hm _ | updateSnapDone _ _ _ _ _ _ hm _ | updateCheck _ _ _ _ hm _
    | idleOrColDone _ _ hm _ _ _ _ _ _ _ _ _ => rw [hm]; exact ⟨c0, hrc, q0, hq0, hinc0⟩
    | updateWrite _ _ _ hop hph hw =>
        rw [hw.1]; set q := (sched u).proc
        by_cases hrr : r = ⟨((run u).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
        · subst hrr; rw [Function.update_self]; refine ⟨_, rfl, q, ?_, ?_⟩
          · by_contra hqn; exact hT0_nw q hqn u hu rfl hop _ _ _ hph
          · by_cases hqb : q ∈ corr \ prog
            · obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval u q (Or.inl ⟨_, _, _, hph⟩)
              exact alg1Incorp_iff.2 ⟨e, he, ha, (hT0_blk q hqb u hu).2.1 ▸ hb⟩
            · exact absurd hph (hT0_nw q hqb u hu rfl hop _ _ _)
        · rw [Function.update_of_ne hrr]; exact ⟨c0, hrc, q0, hq0, hinc0⟩
  have hmem_forever : ∀ r t0, T₀ ≤ t0 → (∃ c0, (run t0).mem r = some c0 ∧
        ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true) →
      ∀ t ≥ t0, ∃ c0, (run t).mem r = some c0 ∧
        ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true := by
    intro r t0 ht0 h0 t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction d with | zero => exact h0 | succ d ih => rw [← Nat.add_assoc]; exact hmem_stay r _ (by omega) ih
  have hwr_j : ∀ j : Fin n, ∃ tw ≥ T_chg, ∀ t ≥ tw + 1, ∃ c0, (run t).mem ⟨j.1, by omega⟩ = some c0 ∧
      ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true := fun j => by
    obtain ⟨tw, htw, htw_p, htw_op, ⟨vw, srw, dnw, htw_ph⟩, htw_wp⟩ :=
      alg1_stuck_write_hits_all hids hval ((hcorr p₀).1 (Finset.mem_sdiff.1 hp0).1)
        (fun t ht => (hT0_blk p₀ hp0 t (le_trans hTchg ht)).1) hC0 T_chg le_rfl ⟨j.1, by omega⟩
        (show ((⟨j.1, by omega⟩ : Fin (n + k - 1)).1) < min (n + k - 1) (n + C₀) by simp; omega)
    refine ⟨tw, htw, hmem_forever _ (tw + 1) (by omega) ?_⟩
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
    rw [htw_p] at hstep; cases hstep with
    | updateWrite _ _ _ _ h hw =>
        rw [htw_ph] at h; cases h; rw [hw.1]
        have hreg : (⟨((run tw).proc p₀).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + k - 1)) =
            ⟨j.1, by omega⟩ := Fin.ext htw_wp
        rw [← hreg, Function.update_self]; refine ⟨_, rfl, p₀, hp0, alg1Incorp_iff.2 ?_⟩
        obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval tw p₀ (Or.inl ⟨vw, srw, dnw, htw_ph⟩)
        exact ⟨e, he, ha, (hT0_blk p₀ hp0 tw (by omega)).2.1 ▸ hb⟩
    | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw_op] at h; cases h
    | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
    | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw_ph] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval tw
          (by rw [htw_p]; exact (hT0_blk p₀ hp0 tw (by omega)).1)
        rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  set T_fill := max T_chg (Finset.univ.sup fun j : Fin n => (hwr_j j).choose + 1)
  have hmem_fill : ∀ t ≥ T_fill, ∀ j : Fin n, ∃ c0, (run t).mem ⟨j.1, by omega⟩ = some c0 ∧
      ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T₀).proc q).opSeq c0.val = true := fun t ht j =>
    (hwr_j j).choose_spec.2 t (le_trans (Finset.le_sup (f := fun j : Fin n => (hwr_j j).choose + 1)
      (Finset.mem_univ j)) (le_trans (le_max_right _ _) ht))
  have htc0_ex : ∃ tc ≥ T_fill, (sched tc).proc = p₀ ∧ (sched tc).op? = none ∧
      ∃ vc, ((run tc).proc p₀).phase = .inUpdateCheck vc false := by
    obtain ⟨tw, htw, htw_p, htw_op, ⟨vw, srw, dnw, htw_ph⟩, _⟩ :=
      alg1_stuck_write_hits_all hids hval ((hcorr p₀).1 (Finset.mem_sdiff.1 hp0).1)
        (fun t ht => (hT0_blk p₀ hp0 t (le_trans hTchg ht)).1) hC0 T_fill (le_max_left _ _) ⟨0, by omega⟩
        (show ((⟨0, by omega⟩ : Fin (n + k - 1)).1) < min (n + k - 1) (n + C₀) by simp; omega)
    have htw1 : ((run (tw + 1)).proc p₀).phase = .inUpdateCheck vw dnw := by
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
      rw [htw_p] at hstep; cases hstep with
      | updateWrite _ _ _ _ h hw => rw [htw_ph] at h; cases h; rw [hw.2]
      | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htw_op] at h; cases h
      | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
      | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htw_ph] at h; cases h
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tw
            (by rw [htw_p]; exact (hT0_blk p₀ hp0 tw (by omega)).1)
          rw [← htw_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    obtain ⟨tc, htc, htc_p, htc_op, _, htc_eq⟩ := afekClient_nextStep_active (alg1_toClient n k hn hk hkn Val swapOrder)
      ids sched hval p₀ ((hcorr p₀).1 (Finset.mem_sdiff.1 hp0).1) (tw + 1)
      (by dsimp only [alg1_toClient, alg1PhaseToClient]; rw [htw1]; simp)
    have htc_ph : ((run tc).proc p₀).phase = .inUpdateCheck vw dnw := by
      change ((execInf (alg1_toClient n k hn hk hkn Val swapOrder).algo ids sched tc).proc p₀).phase = _
      rw [htc_eq]; exact htw1
    cases dnw with
    | false => exact ⟨tc, by omega, htc_p, htc_op, vw, htc_ph⟩
    | true =>
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
        rw [htc_p] at hstep; cases hstep with
        | updateCheck _ dn' _ h _ hq' =>
            rw [htc_ph] at h; cases h; have := (hT0_blk p₀ hp0 (tc + 1) (by omega)).1; rw [hq'] at this
            rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
        | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
        | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
        | updateSnapDone _ _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ => rw [htc_ph] at h; cases h
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            have hb := alg1_inWriteLoop_not_idleOrColDone hval tc
              (by rw [htc_p]; exact (hT0_blk p₀ hp0 tc (by omega)).1)
            rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  obtain ⟨tc, htc_ge, htc_p, htc_op, vc, htc_chk⟩ := htc0_ex
  have htc1 : ∃ sub1, ((run (tc + 1)).proc p₀).phase = .inUpdateSnap vc sub1 := by
    obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
    rw [htc_p] at hstep; cases hstep with
    | updateCheck _ _ _ h _ hq' => rw [htc_chk] at h; cases h; rw [hq']; exact ⟨_, rfl⟩
    | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htc_op] at h; cases h
    | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
    | updateSnapDone _ _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ => rw [htc_chk] at h; cases h
    | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
        have hb := alg1_inWriteLoop_not_idleOrColDone hval tc
          (by rw [htc_p]; exact (hT0_blk p₀ hp0 tc (by omega)).1)
        rw [← htc_p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
  obtain ⟨sub1, htc1_ph⟩ := htc1
  obtain ⟨_, _, _, _, _, _, _, _, t_d, v_d, sub_d, sr_d, htd_ge, _, htd_p, htd_op, htd_ph, hd_sr, _⟩ :=
    alg1_stuck_until_write hval (fun t ht => (hT0_blk p₀ hp0 t (le_trans hTchg ht)).1)
      (by have : T_chg ≤ tc + 1 := by omega
          exact this) vc sub1 htc1_ph hids ((hcorr p₀).1 (Finset.mem_sdiff.1 hp0).1)
  set T := t_d + 1; have hvalT := validSchedFrom_infPrefix hval T
  have hph_td' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T) t_d).proc p₀).phase =
      .inUpdateSnap v_d sub_d := by
    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_d ≤ T)]; exact htd_ph
  obtain ⟨es, τ, hes_le, hτ_le, _, hes_some, hτeq⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids
    (infPrefix sched T) hvalT (by rw [infPrefix_length]; omega) hph_td' hd_sr
  have hes_gt : tc + 1 ≤ es := by_contra fun hle => by
    have hm_s := hes_some tc (by omega) (by omega)
    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : tc ≤ T)] at hm_s
    rw [htc_chk] at hm_s; simp [alg1PhaseToClient, afekClientSnap?] at hm_s
  let FirstN : Finset (Fin (n + k - 1)) := Finset.univ.image fun j : Fin n => ⟨j.1, by omega⟩
  let Covered : Finset (Fin (n + k - 1)) := ((corr \ prog).erase p₀).image fun p' =>
    ⟨((run τ).proc p').writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
  have hcov_lt : Covered.card < FirstN.card := by
    have hcard1 : Covered.card ≤ ((corr \ prog).erase p₀).card := Finset.card_image_le
    have hcard2 : ((corr \ prog).erase p₀).card + 1 = (corr \ prog).card := Finset.card_erase_add_one hp0
    have hcard3 : (corr \ prog).card ≤ n :=
      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
    have hfn : FirstN.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)), Finset.card_univ, Fintype.card_fin]
    omega
  have hr_ex : ∃ r_star ∈ FirstN, r_star ∉ Covered := by
    by_contra hnone; push Not at hnone
    exact absurd (Finset.card_le_card fun r hr => hnone r hr) (Nat.not_le.2 hcov_lt)
  obtain ⟨r_star, hr_first, hr_uncov⟩ := hr_ex
  rcases Finset.mem_image.1 hr_first with ⟨j_star, _, rfl⟩
  set r_star : Fin (n + k - 1) := ⟨j_star.1, by omega⟩
  obtain ⟨c_star, hr_star_τ, q_star, hq_star, hinc_star⟩ := hmem_fill τ (by omega) j_star
  let c_q := ((run T₀).proc q_star).opSeq
  let KnownS (s : Alg1State n k Val) : Prop := ∃ e ∈ s.cumViews, e.1 = ids q_star ∧ c_q ≤ e.2.1
  have hknownS_from_snap : ∀ (q : Fin n) (t_d' v' sub' sr') (τ' : ℕ),
      (sched t_d').proc = q → (sched t_d').op? = none →
      ((run t_d').proc q).phase = .inUpdateSnap v' sub' → afekStep sub' = .done sr' →
      (∀ r, sr' r = Option.map AfekRegEntry.val ((run τ').mem r)) →
      (∃ c0, (run τ').mem r_star = some c0 ∧ alg1Incorp (ids q_star) c_q c0.val = true) →
      ∀ u ≥ t_d' + 1, KnownS ((run u).proc q) := by
    intro q t_d' v' sub' sr' τ' hqp hop hph hdn hτ' ⟨c0, hrc0, hinc⟩ u hu
    set T' := t_d' + 1; have hvalT' := validSchedFrom_infPrefix hval T'
    have hph' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T') t_d').proc q).phase =
        .inUpdateSnap v' sub' := by
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_d' ≤ T')]; exact hph
    have hsd := alg1_snapDone_proc hvalT' (by rw [infPrefix_length]; omega)
      (by rw [infPrefix_getElem sched (Nat.lt_succ_self t_d')]; exact hqp)
      (by rw [infPrefix_getElem sched (Nat.lt_succ_self t_d')]; exact hop) hph' hdn
    have hks1 : KnownS ((run (t_d' + 1)).proc q) := by
      dsimp only [run]; rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := T')), hsd]
      simp only [alg1Incorp_iff] at hinc; obtain ⟨e, he, ha, hb⟩ := hinc
      have hsr : sr' r_star = some c0.val := by rw [hτ' r_star, hrc0]; rfl
      exact (alg1MergeViews_incorp_snap sr' _ hsr he).imp fun e' ⟨h1, h2, h3⟩ => ⟨h1, h2.trans ha, le_trans hb h3⟩
    obtain ⟨e, he, ha, hb⟩ := hks1
    obtain ⟨e', he', ha', hb'⟩ := alg1_inf_cumViews_mono hval hu q e he
    exact ⟨e', he', ha'.trans ha, le_trans hb hb'⟩
  have hsafe_all : ∀ d : ℕ, ∃ c0, (run (τ + d)).mem r_star = some c0 ∧
      alg1Incorp (ids q_star) c_q c0.val = true := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
      cases d with
      | zero => exact ⟨c_star, hr_star_τ, hinc_star⟩
      | succ m =>
        obtain ⟨c0, hrc0, hinc0⟩ := ih m (Nat.lt_succ_self m)
        set u := τ + m; rw [show τ + (m + 1) = u + 1 by omega]
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
        cases hstep with
        | invokeWrite _ _ _ hm _ | invokeCollect _ _ hm _ | updateSnapStay _ _ _ _ _ _ hm _
        | collectSnapStay _ _ _ _ _ hm _ | updateSnapDone _ _ _ _ _ _ hm _ | updateCheck _ _ _ _ hm _
        | idleOrColDone _ _ hm _ _ _ _ _ _ _ _ _ => rw [hm]; exact ⟨c0, hrc0, hinc0⟩
        | updateWrite vw srw dnw hop hph hw =>
            rw [hw.1]; set q := (sched u).proc
            by_cases hrr : r_star = ⟨((run u).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
            · have hks_q : KnownS ((run u).proc q) := by
                have hqb : q ∈ corr \ prog := by
                  by_contra hqn; exact hT0_nw q hqn u (by omega) rfl hop _ _ _ hph
                by_cases hqp0 : q = p₀
                · have hutd : t_d + 1 ≤ u := by_contra fun hlt => by
                    have hsn := hes_some u (by omega) (by omega)
                    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : u ≤ T)] at hsn
                    rw [hqp0] at hph; rw [hph] at hsn
                    simp [alg1PhaseToClient, afekClientSnap?] at hsn
                  rw [hqp0]; exact hknownS_from_snap p₀ t_d v_d sub_d sr_d τ htd_p htd_op htd_ph hd_sr
                    (fun r => by
                      rw [hτeq r, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τ ≤ T)])
                    ⟨c_star, hr_star_τ, hinc_star⟩ u hutd
                · have hne_wp : ((run u).proc q).writePos ≠ ((run τ).proc q).writePos := fun heq =>
                    hr_uncov (Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨hqp0, hqb⟩,
                      Fin.ext (by rw [← heq, ← Fin.ext_iff.1 hrr])⟩)
                  have htc_ex : ∃ t_c, τ ≤ t_c ∧ t_c < u ∧ (sched t_c).proc = q ∧ (sched t_c).op? = none ∧
                      ∃ vc, ((run t_c).proc q).phase = .inUpdateCheck vc false ∧
                        ∃ subc, ((run (t_c + 1)).proc q).phase = .inUpdateSnap vc subc := by
                    by_contra hnone; push Not at hnone
                    have hwp_stay : ∀ w ≤ u - τ, ((run (τ + w)).proc q).writePos = ((run τ).proc q).writePos := by
                      intro w; induction w with | zero => intro _; rfl | succ w ihw =>
                        intro hw; rw [← ihw (by omega), ← Nat.add_assoc]; set x := τ + w
                        obtain ⟨hother, hstepx⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval x
                        by_cases hxq : q = (sched x).proc
                        · rw [← hxq] at hstepx; cases hstepx with
                          | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']
                          | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']
                          | updateWrite _ _ _ _ _ hq' => rw [hq'.2]
                          | invokeWrite _ _ hi _ _ | invokeCollect _ hi _ _ =>
                              exfalso; have := (hT0_blk q hqb x (by omega)).1; rw [hi] at this
                              rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
                          | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']
                          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ hwp _ => rw [hwp]
                          | updateCheck vc dn hopx hphx _ hq' =>
                              cases dn with
                              | false =>
                                  exact False.elim (hnone x (by omega) (by omega) hxq.symm hopx vc hphx
                                    (afekInit (n + k - 1) (Alg1Data Val)) (by dsimp only [run]; rw [hq']; rfl))
                              | true =>
                                  exfalso; have := (hT0_blk q hqb (x + 1) (by omega)).1
                                  dsimp only [run] at this; rw [hq'] at this
                                  rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
                        · rw [hother q hxq]
                    exact hne_wp (by simpa [show τ + (u - τ) = u by omega] using hwp_stay (u - τ) le_rfl)
                  obtain ⟨t_c, htc_τ, htc_u, htc_qp, htc_opx, vc, htc_phx, subc, htc1_phx⟩ := htc_ex
                  have htd'_ex : ∃ t_d', t_c + 1 ≤ t_d' ∧ t_d' < u ∧ (sched t_d').proc = q ∧
                      (sched t_d').op? = none ∧ ∃ vd subd srd,
                        ((run t_d').proc q).phase = .inUpdateSnap vd subd ∧ afekStep subd = .done srd := by
                    by_contra hnone; push Not at hnone
                    have hstay : ∀ w ≤ u - (t_c + 1),
                        ∃ vs subs, ((run (t_c + 1 + w)).proc q).phase = .inUpdateSnap vs subs := by
                      intro w; induction w with | zero => intro _; exact ⟨vc, subc, htc1_phx⟩ | succ w ihw =>
                        intro hw; obtain ⟨vs, subs, hpw⟩ := ihw (by omega)
                        rw [← Nat.add_assoc]; set x := t_c + 1 + w
                        obtain ⟨hother, hstepx⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval x
                        by_cases hxq : q = (sched x).proc
                        · rw [← hxq] at hstepx; cases hstepx with
                          | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']; exact ⟨_, _, rfl⟩
                          | updateSnapDone _ _ sr hopx hpx hd _ _ =>
                              rw [hpw] at hpx; cases hpx
                              exact False.elim (hnone x (by omega) (by omega) hxq.symm hopx vs subs sr hpw hd)
                          | invokeWrite _ _ hi _ _ | invokeCollect _ hi _ _ => rw [hpw] at hi; cases hi
                          | collectSnapStay _ _ _ hpx _ _ _ | updateWrite _ _ _ _ hpx _
                          | updateCheck _ _ _ hpx _ _ => rw [hpw] at hpx; cases hpx
                          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
                              have := (hT0_blk q hqb (x + 1) (by omega)).1
                              rcases h1 with hi | ⟨_, hc⟩ <;> [rw [hi] at this; rw [hc] at this] <;>
                                rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
                        · rw [hother q hxq]; exact ⟨vs, subs, hpw⟩
                    obtain ⟨vs, subs, hpu⟩ := hstay (u - (t_c + 1)) le_rfl
                    rw [show t_c + 1 + (u - (t_c + 1)) = u by omega, hph] at hpu; cases hpu
                  obtain ⟨t_d', htd'_ge, htd'_u, htd'_qp, htd'_opx, vd, subd, srd, htd'_phx, hdn'⟩ := htd'_ex
                  set T' := t_d' + 1; have hvalT' := validSchedFrom_infPrefix hval T'
                  have hph'_td : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T') t_d').proc q).phase =
                      .inUpdateSnap vd subd := by
                    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_d' ≤ T')]; exact htd'_phx
                  obtain ⟨es', τ', hes'_le, hτ'_le, _, hes'_some, hτeq'⟩ :=
                    alg1_snap_lin_win hn hk hkn swapOrder ids hids (infPrefix sched T') hvalT'
                      (by rw [infPrefix_length]; omega) hph'_td hdn'
                  have hes'_gt : t_c + 1 ≤ es' := by_contra fun hlt => by
                    have hsn := hes'_some t_c (by omega) (by omega)
                    rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_c ≤ T')] at hsn
                    dsimp only [run] at htc_phx; rw [htc_phx] at hsn
                    simp [alg1PhaseToClient, afekClientSnap?] at hsn
                  have hmem_τ' := ih (τ' - τ) (by omega)
                  rw [show τ + (τ' - τ) = τ' by omega] at hmem_τ'
                  exact hknownS_from_snap q t_d' vd subd srd τ' htd'_qp htd'_opx htd'_phx hdn'
                    (fun r => by
                      rw [hτeq' r, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τ' ≤ T')])
                    hmem_τ' u (by omega)
              obtain ⟨e, he, ha, hb⟩ := hks_q
              rw [← hrr, Function.update_self]; exact ⟨_, rfl, alg1Incorp_iff.2 ⟨e, he, ha, hb⟩⟩
            · rw [Function.update_of_ne hrr]; exact ⟨c0, hrc0, hinc0⟩
  exact alg1_blocked_terminates_of_mem_forever hn hk hkn swapOrder ids hids sched hval
    ((hcorr q_star).1 (Finset.mem_sdiff.1 hq_star).1) (T_b := T₀) (T_mem := τ) (hT0_blk q_star hq_star)
    fun t ht => ⟨r_star, by
      dsimp only [run, c_q] at hsafe_all
      simpa only [show τ + (t - τ) = t by omega] using hsafe_all (t - τ)⟩

private theorem alg1AddChanged_mem_of_view {Val : Type} (selfPid : ℕ) (ss : List (ℕ × ℕ)) :
    ∀ (views : List (ℕ × ℕ × Val)) (xs : List ℕ) {e : ℕ × ℕ × Val},
      e ∈ views → e.1 ≠ selfPid → alg1LookupSeq ss e.1 < e.2.1 → e.1 ∈ alg1AddChanged selfPid ss views xs
  | [], _, _, he, _, _ => by cases he
  | a :: rest, xs, e, he, hne, hlt => by
      dsimp only [alg1AddChanged, List.foldl_cons]
      rcases List.mem_cons.1 he with rfl | htl
      · have hcond : (e.1 != selfPid && decide (alg1LookupSeq ss e.1 < e.2.1)) = true := by
          simp [hne, hlt]
        simp only [hcond, ↓reduceIte]
        refine alg1AddChanged_mem_left selfPid ss rest _ ?_
        dsimp only [alg1AddUid]; split_ifs with h
        · exact (List.any_eq_true.1 h).elim fun x ⟨hx, hbeq⟩ => (beq_iff_eq.1 hbeq) ▸ hx
        · exact List.mem_cons_self
      · split_ifs <;> exact alg1AddChanged_mem_of_view selfPid ss rest _ htl hne hlt

private theorem alg1LookupSeq_viewsToSeqs_bound {Val : Type} (vs : List (ℕ × ℕ × Val)) (u : ℕ) :
    alg1LookupSeq (alg1ViewsToSeqs vs) u = 0 ∨ ∃ v, (u, alg1LookupSeq (alg1ViewsToSeqs vs) u, v) ∈ vs := by
  dsimp only [alg1LookupSeq, alg1ViewsToSeqs]; cases hf : (vs.map fun e => (e.1, e.2.1)).find? (fun e => e.1 == u) with
  | none => exact Or.inl rfl
  | some p =>
      right; have hpred := List.find?_some hf; have hmem := List.mem_of_find?_eq_some hf
      rcases List.mem_map.1 hmem with ⟨⟨u0, c0, v0⟩, hv0, heq⟩
      cases heq; dsimp only at hpred ⊢; have hu := beq_iff_eq.1 hpred; subst hu; exact ⟨v0, hv0⟩

private theorem alg1_inf_return_writeDone_idle {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (_hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {q : Fin n'} {t : ℕ}
    (hp : (sched t).proc = q) (hop : (sched t).op? = none) {s' : Alg1State n k Val}
    (hst : (alg1 n k hn hk hkn Val swapOrder).step ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q) =
      .returnOp .writeDone s') :
    ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).phase = .inUpdateRet ∧
    ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched (t + 1)).proc q).phase = .idle := by
  set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
  have hph : ((run t).proc q).phase = .inUpdateRet := by
    dsimp [A, alg1] at hst; cases hq : ((run t).proc q).phase with
    | inUpdateRet => rfl
    | idle | inUpdateWrite _ _ _ => rw [hq] at hst; cases hst
    | inUpdateCheck _ dn => rw [hq] at hst; cases dn <;> cases hst
    | inUpdateSnap _ sub | inCollectSnap sub =>
        rw [hq] at hst; dsimp only at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> cases hst
    | inCollectRet _ => rw [hq] at hst; cases hst
  refine ⟨hph, ?_⟩
  have hid : A.isIdle ((run t).proc q) = false := by dsimp only [A, alg1, SWMRAlgo.isIdle]; rw [hph]; rfl
  have hs := stepMWMR_active_eq A (run t) (sched t) q hp hop hid
  rw [← execInf_succ A ids sched t] at hs
  have hq1 : (run (t + 1)).proc q = _ := congrArg (fun cfg => cfg.proc q) hs
  dsimp [A, alg1] at hst; rw [hph] at hst; cases hst
  rw [hq1]; dsimp [A, alg1]; rw [hph]; simp [Function.update_self]

private theorem alg1_inf_writes_has_invoke {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {q : Fin n'}
    (hq_wr : Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q) (T₀ : ℕ) :
    ∃ t ≥ T₀, (sched t).proc = q ∧ (∃ v, (sched t).op? = some (.write v)) ∧
      ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).proc q).phase = .idle := by
  set run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched
  obtain ⟨t1, ht1, h1p, h1op, _, _, h1st⟩ := hq_wr T₀
  have h1id := (alg1_inf_return_writeDone_idle hval h1p h1op h1st).2
  obtain ⟨t2, ht2, h2p, h2op, _, _, h2st⟩ := hq_wr (t1 + 1)
  have h2ret := (alg1_inf_return_writeDone_idle hval h2p h2op h2st).1
  have h12 : t1 + 1 < t2 := by_contra fun h => by
    have heq : t2 = t1 + 1 := by omega
    rw [heq, h1id] at h2ret; cases h2ret
  by_contra hnone; push Not at hnone
  have hstay : ∀ w ≤ t2 - (t1 + 1), ((run (t1 + 1 + w)).proc q).phase = .idle ∨
      (∃ st, ((run (t1 + 1 + w)).proc q).phase = .inCollectSnap st) ∨
      (∃ vs, ((run (t1 + 1 + w)).proc q).phase = .inCollectRet vs) := by
    intro w; induction w with | zero => intro _; exact Or.inl h1id | succ w ih =>
      intro hw; have ih' := ih (by omega); rw [← Nat.add_assoc]; set u := t1 + 1 + w
      obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
      by_cases huq : q = (sched u).proc
      · rw [← huq] at hstep; cases hstep with
        | invokeWrite v hop hphi _ _ =>
            exfalso; exact hnone u (by omega) huq.symm ⟨v, hop⟩ hphi
        | invokeCollect _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact Or.inr (Or.inl ⟨_, rfl⟩)
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            exact h1.elim Or.inl fun ⟨vs, hv⟩ => Or.inr (Or.inr ⟨vs, hv⟩)
        | updateSnapStay _ _ _ _ hph _ _ _ | updateSnapDone _ _ _ _ hph _ _ _
        | updateWrite _ _ _ _ hph _ | updateCheck _ _ _ hph _ _ =>
            rcases ih' with hi | ⟨_, hc⟩ | ⟨_, hr⟩ <;> [rw [hi] at hph; rw [hc] at hph; rw [hr] at hph] <;> cases hph
      · rw [hother q huq]; exact ih'
  obtain hbad := hstay (t2 - (t1 + 1)) le_rfl
  rw [show t1 + 1 + (t2 - (t1 + 1)) = t2 by omega, h2ret] at hbad
  rcases hbad with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem alg1_inf_writes_opSeq_unbounded {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {sched : ℕ → SchedStep n' Val}
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) {q : Fin n'}
    (hq_wr : Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q) (C₀ T₀ : ℕ) :
    ∃ t_r ≥ T₀, ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_r).proc q).phase = .inUpdateRet ∧
      C₀ < ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_r).proc q).opSeq := by
  set run := execInf (alg1 n k hn hk hkn Val swapOrder) ids sched
  have hex : ∀ d : ℕ, ∃ t ≥ T₀, d ≤ ((run t).proc q).opSeq := by
    intro d; induction d with | zero => exact ⟨T₀, le_rfl, Nat.zero_le _⟩ | succ d ih =>
      obtain ⟨t1, ht1, hd1⟩ := ih
      obtain ⟨t2, ht2, h2p, ⟨v2, h2op⟩, h2id⟩ := alg1_inf_writes_has_invoke hval hq_wr t1
      have hmo := alg1_inf_opSeq_mono hval ht2 q
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval t2
      rw [h2p] at hstep; cases hstep with
      | invokeWrite _ _ _ _ hq' =>
          refine ⟨t2 + 1, by omega, ?_⟩
          dsimp only [run] at hd1 hmo ⊢; rw [hq']; dsimp only; omega
      | invokeCollect h _ _ _ => rw [h2op] at h; cases h
      | updateSnapStay _ _ _ h _ _ _ _ | collectSnapStay _ _ h _ _ _ _ | updateSnapDone _ _ _ h _ _ _ _
      | updateWrite _ _ _ h _ _ | updateCheck _ _ h _ _ _ | idleOrColDone h _ _ _ _ _ _ _ _ _ _ _ =>
          rw [h2op] at h; cases h
  obtain ⟨t1, ht1, hgt1⟩ := hex (C₀ + 1)
  obtain ⟨tr, htr, hrp, hrop, _, _, hrst⟩ := hq_wr t1
  have hr_ret := (alg1_inf_return_writeDone_idle hval hrp hrop hrst).1
  have hmo := alg1_inf_opSeq_mono hval htr q
  dsimp only [run] at hgt1 hmo ⊢; exact ⟨tr, le_trans ht1 htr, hr_ret, by omega⟩

/-- **Lemma 4** (`ImbsKR17` Lemma 4): if process `q` completes infinitely many `Write`s and holds
entry `(u, ≥ c)` in `cumViews` at step `t_obs`, then from some step `T_mem ≥ t_obs` onward every
execution prefix persists `(u, ≥ c)` in some shared register. -/
theorem alg1_obs_next_write_persists {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    (hn' : n' ≤ n) {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} (hids : Function.Injective ids)
    {sched : ℕ → SchedStep n' Val} (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched)
    {q : Fin n'} (hq_wr : Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q) {t_obs u c : ℕ}
    (hobs : ∃ e ∈ ((execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t_obs).proc q).cumViews,
      e.1 = u ∧ c ≤ e.2.1) :
    ∃ T_mem ≥ t_obs, ∀ t ≥ T_mem, ∃ r c0,
      (execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).mem r = some c0 ∧
      alg1Incorp u c c0.val = true := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder; set run := execInf C.algo ids sched
  obtain ⟨t_r1, htr1_ge, h1p, h1op, _, _, h1st⟩ := hq_wr t_obs
  have hr1_idle := (alg1_inf_return_writeDone_idle hval h1p h1op h1st).2
  obtain ⟨t_r2, htr2_ge, h2p, h2op, _, s2', h2st⟩ := hq_wr (t_r1 + 1)
  have hr2_ret := (alg1_inf_return_writeDone_idle hval h2p h2op h2st).1
  have h12 : t_r1 + 1 < t_r2 := by_contra fun h => by
    have heq : t_r2 = t_r1 + 1 := by omega
    rw [heq, hr1_idle] at hr2_ret; cases hr2_ret
  refine ⟨t_r2, by omega, fun t ht => ?_⟩
  set T := t + 1; have hvalT := validSchedFrom_infPrefix hval T; set α := infPrefix sched T
  let tr (s : ℕ) := runTrace C.algo (initTraceState C.algo ids) (α.take s)
  have hcfg_eq : ∀ s ≤ T, (tr s).cfg = run s := fun s hs => by
    dsimp only [tr]; rw [runTrace_cfg]; exact (alg1_execInf_eq_run hn hk hkn swapOrder ids sched hs).symm
  have htr1_none : (tr (t_r1 + 1)).inflight q = none := by
    have hinv := (traceClientCollectInv_holds C ids hids (Fin.pos q) α hvalT (t_r1 + 1)
      (by rw [infPrefix_length]; omega)).2.1 q
    refine hinv.1 ?_; rw [hcfg_eq _ (by omega)]
    exact (afekClient_isIdle_iff C _).2
      (by dsimp only [run, C, alg1_toClient, alg1PhaseToClient]; rw [hr1_idle])
  have hinf_ge : ∀ d, t_r1 + 1 + d ≤ t_r2 → ∀ w0, (tr (t_r1 + 1 + d)).inflight q = some w0 →
      t_r1 + 1 ≤ w0.startStep := by
    intro d; induction d with
    | zero => intro _ _ hw; rw [htr1_none] at hw; cases hw
    | succ d ih =>
        intro hd w0 hw; rw [← Nat.add_assoc] at hw; set s := t_r1 + 1 + d
        have hslt : s < α.length := by rw [infPrefix_length]; omega
        have hstep_tr : tr (s + 1) = stepTrace C.algo (tr s) (α[s]'hslt) := by
          dsimp only [tr]; rw [List.take_add_one, List.getElem?_eq_getElem hslt,
            Option.toList_some, runTrace_append]; rfl
        have hidx_s := (traceClientCollectInv_holds C ids hids (Fin.pos q) α hvalT s (by omega)).1
        rw [hstep_tr] at hw; unfold stepTrace at hw
        cases hop : (α[s]'hslt).op? with
        | none =>
            rw [hop] at hw; cases hid : C.algo.isIdle ((tr s).cfg.proc (α[s]'hslt).proc) <;> rw [hid] at hw
            · dsimp only at hw; cases hst : C.algo.step ((tr s).cfg.proc (α[s]'hslt).proc) <;> rw [hst] at hw
              · exact ih (by omega) w0 hw
              · exact ih (by omega) w0 hw
              · dsimp only at hw; by_cases hpq : q = (α[s]'hslt).proc
                · subst hpq; simp [Function.update_self] at hw
                · rw [Function.update_of_ne hpq] at hw; exact ih (by omega) w0 hw
            · exact ih (by omega) w0 hw
        | some op =>
            rw [hop] at hw; cases hid : C.algo.isIdle ((tr s).cfg.proc (α[s]'hslt).proc) <;> rw [hid] at hw
            · exact ih (by omega) w0 hw
            · dsimp only at hw; by_cases hpq : q = (α[s]'hslt).proc
              · subst hpq; simp [Function.update_self] at hw; cases hw; dsimp only; rw [hidx_s]; omega
              · rw [Function.update_of_ne hpq] at hw; exact ih (by omega) w0 hw
  have hinv_r2 := traceClientCollectInv_holds C ids hids (Fin.pos q) α hvalT t_r2 (by rw [infPrefix_length]; omega)
  have hno_id2 : C.algo.isIdle ((tr t_r2).cfg.proc q) = false := by
    rw [hcfg_eq t_r2 (by omega)]
    cases h : C.algo.isIdle ((run t_r2).proc q) with
    | false => rfl
    | true =>
        exfalso; have hp := (afekClient_isIdle_iff C _).1 h
        dsimp only [run, C, alg1_toClient, alg1PhaseToClient] at hp; rw [hr2_ret] at hp; cases hp
  have hne_none : (tr t_r2).inflight q ≠ none := fun hn => by
    rw [hinv_r2.2.1 q |>.2 hn] at hno_id2; cases hno_id2
  obtain ⟨w0, hw0⟩ := Option.ne_none_iff_exists'.1 hne_none
  have hw0_st : t_obs < w0.startStep := by
    have := hinf_ge (t_r2 - (t_r1 + 1)) (by omega) w0
      (by rw [show t_r1 + 1 + (t_r2 - (t_r1 + 1)) = t_r2 by omega]; exact hw0)
    omega
  have hw0_info := hinv_r2.2.2.1 q w0 hw0
  have hw0_wr : w0.isWrite = true := by
    have hok : C.algo.opKind ((tr t_r2).cfg.proc q) = some true := by
      have hph_r2' : ((run t_r2).proc q).phase = .inUpdateRet := hr2_ret
      rw [hcfg_eq t_r2 (by omega)]; dsimp only [C, alg1_toClient, alg1]; rw [hph_r2']
    cases hwop : w0.op with
    | write _ => simp [HighOpRecord.isWrite, hwop]
    | collect =>
        have hc := hw0_info.2.2.2.2.1 hwop
        rw [hok] at hc; cases hc
  set w : HighOpRecord n' Val := ⟨w0.proc, w0.op, w0.startStep, some t_r2, some .writeDone⟩
  have hw_comp_step : w ∈ (tr (t_r2 + 1)).completed := by
    have hr2lt : t_r2 < α.length := by rw [infPrefix_length]; omega
    have hstep_tr : tr (t_r2 + 1) = stepTrace C.algo (tr t_r2) (α[t_r2]'hr2lt) := by
      dsimp only [tr]; rw [List.take_add_one, List.getElem?_eq_getElem hr2lt, Option.toList_some, runTrace_append]; rfl
    have h2p' : (α[t_r2]'hr2lt).proc = q := by
      have hget := infPrefix_getElem sched (T := T) (i := t_r2) (by omega)
      change (infPrefix sched T)[t_r2].proc = q; rw [hget]; exact h2p
    have h2op' : (α[t_r2]'hr2lt).op? = none := by
      have hget := infPrefix_getElem sched (T := T) (i := t_r2) (by omega)
      change (infPrefix sched T)[t_r2].op? = none; rw [hget]; exact h2op
    have hid' : C.algo.isIdle ((tr t_r2).cfg.proc (α[t_r2]'hr2lt).proc) = false := by rw [h2p']; exact hno_id2
    have hst' : C.algo.step ((tr t_r2).cfg.proc (α[t_r2]'hr2lt).proc) = .returnOp .writeDone s2' := by
      rw [h2p', hcfg_eq t_r2 (by omega)]; exact h2st
    rw [hstep_tr]; unfold stepTrace; rw [h2op', hid', hst', h2p', hw0, hinv_r2.1]
    exact List.mem_append_right _ List.mem_cons_self
  have hw_mem : w ∈ extractOps C.algo ids α := by
    refine List.mem_append_left _ ?_
    have hmono := runTrace_completed_mono_local C.algo ids α
      (by rw [infPrefix_length]; omega : t_r2 + 1 ≤ α.length) le_rfl w hw_comp_step
    simpa [List.take_length] using hmono
  obtain ⟨r, c0, hrc0, hinc⟩ := alg1_completed_write_persists hn hk hkn hn' swapOrder ids hids α hvalT
    hw_mem (by dsimp only [HighOpRecord.isWrite, w]; exact hw0_wr) (rfl : w.endStep = some t_r2)
    t (by omega) (by rw [infPrefix_length]; omega)
  have hpid_w : w.proc = q := hw0_info.1
  have hfi_r2 : ((alg1Run hn hk hkn swapOrder ids α t_r2).proc q).firstIter = false :=
    (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hvalT t_r2
      (by rw [infPrefix_length]; omega) q).1 (Or.inr (Or.inr (by
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_r2 ≤ T)]; exact hr2_ret)))
  obtain ⟨t₀, ht0_lt, v0, sub0, sr0, ht0_len, ht0_p, ht0_op, ht0_ph, hd0, hfi0, hst0_op, hst0_sv, _⟩ :=
    (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hvalT t_r2
      (by rw [infPrefix_length]; omega) q).2 (by
      dsimp only [C, alg1_toClient, alg1]
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_r2 ≤ T), hr2_ret]) hfi_r2
  have hopseq_r2 : ((alg1Run hn hk hkn swapOrder ids α t_r2).proc q).opSeq =
      alg1WriteSeqAt α (w0.startStep + 1) q := by
    have := alg1_inflight_write_opSeq hn hk hkn swapOrder ids α hvalT t_r2
      (by rw [infPrefix_length]; omega) q w0 hw0 hw0_wr
    exact this
  have hst0_gt : w0.startStep < t₀ := by_contra fun hle => by
    obtain ⟨hwlen, hwp, hwop, _⟩ :=
      (afekClient_extractOps_write_start C ids hids (Fin.pos q) α hvalT).2 w hw_mem
    cases hwkind : w0.op with
    | collect => simp [HighOpRecord.isWrite, hwkind] at hw0_wr
    | write v_w =>
        have hwop' : (α[w0.startStep]'hwlen).op? = some (.write v_w) := by
          dsimp only [w] at hwop; rw [hwkind] at hwop; exact hwop
        have hne_st : t₀ ≠ w0.startStep := fun heq => by
          subst heq; rw [ht0_op] at hwop'; cases hwop'
        have hlt_s := alg1WriteSeqAt_lt_of_write α (show t₀ < w0.startStep by omega)
          hwlen (hwp.trans hw0_info.1) hwop'
        have hm_t0 := alg1WriteSeqAt_mono α (Nat.le_succ t₀) q
        rw [Nat.succ_eq_add_one] at hm_t0
        rw [← alg1_opSeq_eq hn hk hkn swapOrder ids α hvalT t₀ (by omega) q, hst0_op, hopseq_r2] at hm_t0
        omega
  have hobs_t0 : ∃ e' ∈ ((alg1Run hn hk hkn swapOrder ids α t₀).proc q).cumViews, e'.1 = u ∧ c ≤ e'.2.1 := by
    obtain ⟨e, he, ha, hb⟩ := hobs
    have he' : e ∈ ((alg1Run hn hk hkn swapOrder ids α t_obs).proc q).cumViews := by
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_obs ≤ T)]; exact he
    exact alg1_cumViews_mono hvalT (by omega : t_obs ≤ t₀) (by omega) q e he' |>.imp fun e' ⟨h1, h2, h3⟩ =>
      ⟨h1, h2.trans ha, le_trans hb h3⟩
  have hsv_t0 : ∃ e' ∈ ((alg1Run hn hk hkn swapOrder ids α (t₀ + 1)).proc q).startViews,
      e'.1 = u ∧ c ≤ e'.2.1 := by
    obtain ⟨e, he, ha, hb⟩ := hobs_t0
    rw [alg1_snapDone_proc hvalT ht0_len ht0_p ht0_op ht0_ph hd0]; simp only [hfi0, ↓reduceIte]
    obtain ⟨e1, he1, ha1, hb1⟩ := alg1UpsertView_incorp_old _ _ v0 he
    obtain ⟨e2, he2, ha2, hb2⟩ := alg1MergeViews_incorp_cur sr0 _ he1
    exact ⟨e2, he2, ha2.trans (ha1.trans ha), le_trans hb (le_trans hb1 hb2)⟩
  have hcaus := alg1_startViews_causal hn hk hkn swapOrder ids hids α hvalT ht0_len ht0_p ht0_op ht0_ph hd0
    hfi0 hst0_op hsv_t0 t (by rw [infPrefix_length]; omega)
  have hrc0' : (run t).mem r = some c0 := by
    change (execInf (alg1 n k hn hk hkn Val swapOrder) ids sched t).mem r = some c0
    rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t ≤ T)]; exact hrc0
  rw [hpid_w] at hinc
  change alg1Incorp (ids q) (alg1WriteSeqAt α (w0.startStep + 1) q) c0.val = true at hinc
  rw [← hopseq_r2] at hinc; rw [alg1Incorp_iff] at hinc
  obtain ⟨e', he', ha', hb'⟩ := (hcaus.2.2.2 r c0 hrc0).1 (hinc.imp fun e ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩)
  exact ⟨r, c0, hrc0', alg1Incorp_iff.2 ⟨e', he', ha', hb'⟩⟩

/-- **Lemma 5** (`ImbsKR17` Lemma 5): `alg1 n k` is `k`-lock-free on `n` processes. -/
theorem alg1_write_k_lock_free {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n Val)
    (hval : ValidInfSched (alg1 n k hn hk hkn Val swapOrder) ids sched) (corr prog : Finset (Fin n))
    (hcorr : ∀ p, p ∈ corr ↔ IsCorrectProc sched p)
    (hprog : ∀ p, p ∈ prog ↔ MakesProgress (alg1 n k hn hk hkn Val swapOrder) ids sched p) :
    min k corr.card ≤ prog.card := by
  classical
  by_contra hlt
  have hnonempty_blk : (corr \ prog).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    have := Finset.card_le_card hem; omega
  let progW : Finset (Fin n) := prog.filter fun q => Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q
  by_cases hpw_ne : progW.Nonempty
  · set A := alg1 n k hn hk hkn Val swapOrder; set run := execInf A ids sched
    set ℓ := progW.card
    have h_ell_pos : 1 ≤ ℓ := Finset.card_pos.2 hpw_ne
    have h_ell_lt_k : ℓ < k := lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
    let r_target : Fin (n + k - 1) := ⟨n + ℓ - 1, by omega⟩
    have hnw_fin : ∀ q ∉ progW, ¬ Alg1CompletesInfWrites hn hk hkn swapOrder ids sched q := fun q hq hc =>
      hq (Finset.mem_filter.2 ⟨(hprog q).2 fun t0 =>
        let ⟨t, ht, h1, h2, h3, _, hs⟩ := hc t0; ⟨t, ht, h1, h2, h3, _, _, hs⟩, hc⟩)
    choose T_op hT_op using fun q (hq : q ∉ progW) =>
      (alg1_inf_proc_finite_writes_cutoff hval q (hnw_fin q hq)).1
    have hc_max_bd : ∀ q (hq : q ∉ progW) t,
        ((run t).proc q).opSeq ≤ ((run (T_op q hq)).proc q).opSeq := fun q hq t => by
      by_cases ht : t ≤ T_op q hq
      · exact alg1_inf_opSeq_mono hval ht q
      · rw [hT_op q hq t (by omega)]
    let maxView (pw pout : Fin n) (t : ℕ) : ℕ :=
      alg1LookupSeq (alg1ViewsToSeqs ((run t).proc pw).cumViews) (ids pout)
    have hmax_bd : ∀ pw pout (hpout : pout ∉ progW), BddAbove (Set.range (maxView pw pout)) := fun pw pout hpout =>
      ⟨((run (T_op pout hpout)).proc pout).opSeq, fun _ ⟨t, ht⟩ => by
        rw [← ht]; rcases alg1LookupSeq_viewsToSeqs_bound ((run t).proc pw).cumViews (ids pout) with h0 | ⟨v, hv⟩
        · dsimp only [maxView]; rw [h0]; exact Nat.zero_le _
        · obtain ⟨q0, hq0, _, hle⟩ := alg1_inf_cumViews_bound hids hval t pw hv
          have : q0 = pout := hids hq0
          exact le_trans (this ▸ hle) (hc_max_bd pout hpout t)⟩
    choose T_max hT_max using fun (pw : Fin n) (pout : Fin n) (hpout : pout ∉ progW) =>
      Nat.sSup_mem (Set.range_nonempty (maxView pw pout)) (hmax_bd pw pout hpout)
    have hview_le_S : ∀ pw (pout : Fin n) (hpout : pout ∉ progW) t,
        maxView pw pout t ≤ maxView pw pout (T_max pw pout hpout) := fun pw pout hpout t =>
      (hT_max pw pout hpout).symm ▸ le_csSup (hmax_bd pw pout hpout) ⟨t, rfl⟩
    let T_sat (pw : Fin n) : ℕ := (Finset.univ \ progW).attach.sup fun x =>
      T_max pw x.1 (Finset.mem_sdiff.1 x.2).2
    choose T_inv hT_inv using fun (pw : Fin n) (hpw : pw ∈ progW) =>
      alg1_inf_writes_has_invoke hval (Finset.mem_filter.1 hpw).2 (T_sat pw)
    have hnw_other : ∀ q : Fin n, q ∉ corr \ prog → q ∉ progW → ∃ T_nw : ℕ, ∀ t ≥ T_nw,
        (sched t).proc = q → (sched t).op? = none →
        ∀ v sr dn, ((run t).proc q).phase ≠ .inUpdateWrite v sr dn := fun q hqc hqp =>
      (alg1_inf_proc_finite_writes_cutoff hval q (hnw_fin q hqp)).2 fun hcq => by_contra fun hnp =>
        hqc (Finset.mem_sdiff.2 ⟨(hcorr q).2 hcq, fun hp => hnp ((hprog q).1 hp)⟩)
    choose T_nw hT_nw using fun (q : Fin n) (hq : q ∉ corr \ prog ∧ q ∉ progW) => hnw_other q hq.1 hq.2
    have hblk : ∀ p : Fin n, p ∈ corr \ prog → ∃ T_b : ℕ, ∀ t ≥ T_b,
        Alg1InWriteLoop ((run t).proc p).phase ∧ ((run t).proc p).opSeq = ((run T_b).proc p).opSeq ∧
          1 ≤ ((run t).proc p).opSeq := fun p hp =>
      alg1_inf_no_progress_stuck_write hids hval ((hcorr p).1 (Finset.mem_sdiff.1 hp).1)
        (fun h => (Finset.mem_sdiff.1 hp).2 ((hprog p).2 h))
    choose T_blk hT_blk using fun p (hp : p ∈ corr \ prog) => hblk p hp
    set T_cut := max (progW.attach.sup fun x => T_inv x.1 x.2 + 1)
      (max ((Finset.univ.filter fun q => q ∉ corr \ prog ∧ q ∉ progW).attach.sup fun x =>
          T_nw x.1 (Finset.mem_filter.1 x.2).2)
        ((corr \ prog).attach.sup fun x => T_blk x.1 x.2))
    have hcut_nw : ∀ q, q ∉ corr \ prog → q ∉ progW → ∀ t ≥ T_cut,
        (sched t).proc = q → (sched t).op? = none →
        ∀ v sr dn, ((run t).proc q).phase ≠ .inUpdateWrite v sr dn := fun q h1 h2 t ht =>
      hT_nw q ⟨h1, h2⟩ t (le_trans (le_trans (Finset.le_sup (f := fun x : {x // x ∈ _} =>
        T_nw x.1 (Finset.mem_filter.1 x.2).2)
        (Finset.mem_attach _ ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩))
        (le_trans (le_max_left _ _) (le_max_right _ _))) ht)
    have hcut_blk : ∀ p ∈ corr \ prog, ∀ t ≥ T_cut,
        Alg1InWriteLoop ((run t).proc p).phase ∧ ((run t).proc p).opSeq = ((run T_cut).proc p).opSeq ∧
          1 ≤ ((run t).proc p).opSeq := fun p hp t ht => by
      have hle : T_blk p hp ≤ T_cut := le_trans (Finset.le_sup (f := fun x : {x // x ∈ corr \ prog} =>
        T_blk x.1 x.2) (Finset.mem_attach _ ⟨p, hp⟩)) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 := hT_blk p hp t (le_trans hle ht); have h2 := hT_blk p hp T_cut hle
      exact ⟨h1.1, h1.2.1.trans h2.2.1.symm, h1.2.2⟩
    have hpw_small : ∀ pw ∈ progW, ∀ t ≥ T_cut,
        ((run t).proc pw).writePos < n + ℓ - 1 ∧ ((run t).proc pw).writePosMax ≤ n + ℓ - 1 := by
      intro pw hpw t ht
      have hle_inv : T_inv pw hpw + 1 ≤ T_cut := le_trans (Finset.le_sup (f := fun x : {x // x ∈ progW} =>
        T_inv x.1 x.2 + 1) (Finset.mem_attach _ ⟨pw, hpw⟩)) (le_max_left _ _)
      obtain ⟨ht_ge, h_p, ⟨v_i, h_op⟩, h_id⟩ := hT_inv pw hpw
      have hinv_all : ∀ d : ℕ,
          let s := (run (T_inv pw hpw + 1 + d)).proc pw
          s.writePos < n + ℓ - 1 ∧ s.writePosMax ≤ n + ℓ - 1 ∧ 1 ≤ s.writePosMax ∧
          (∀ uid ∈ s.changed, ∃ q ∈ progW.erase pw, ids q = uid) ∧
          (s.firstIter = false → ∀ pout (hpout : pout ∉ progW),
            maxView pw pout (T_max pw pout hpout) ≤ alg1LookupSeq s.startSeqs (ids pout)) := by
        intro d; induction d with
        | zero =>
            obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval (T_inv pw hpw)
            rw [h_p] at hstep; cases hstep with
            | invokeWrite _ _ _ _ hq' =>
                rw [hq']; dsimp only; refine ⟨by omega, by omega, by omega,
                  fun _ h => by simp at h, fun h => by cases h⟩
            | invokeCollect h _ _ _ => rw [h_op] at h; cases h
            | updateSnapStay _ _ _ h _ _ _ _ | collectSnapStay _ _ h _ _ _ _ | updateSnapDone _ _ _ h _ _ _ _
            | updateWrite _ _ _ h _ _ | updateCheck _ _ h _ _ _ | idleOrColDone h _ _ _ _ _ _ _ _ _ _ _ =>
                rw [h_op] at h; cases h
        | succ d ih =>
            rcases ih with ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
            rw [← Nat.add_assoc]; set x := T_inv pw hpw + 1 + d
            obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval x
            by_cases hxp : pw = (sched x).proc
            · rw [← hxp] at hstep; cases hstep with
              | invokeWrite _ _ _ _ hq' =>
                  rw [hq']; dsimp only
                  refine ⟨by omega, by omega, by omega,
                    fun _ h => by simp at h, fun h => by cases h⟩
              | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' =>
                  dsimp only; rw [hq']; exact ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
              | updateWrite _ _ _ _ _ hq' =>
                  dsimp only; rw [hq'.2]; exact ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
              | idleOrColDone _ _ _ _ _ _ _ hfi hch hss hwp hwm =>
                  dsimp only; rw [hwp, hwm, hch, hfi, hss]; exact ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
              | updateCheck _ dn _ _ _ hq' =>
                  dsimp only; rw [hq']; cases dn with
                  | true => simp only [↓reduceIte]; exact ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
                  | false =>
                      have hnd_chg := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval x pw).1
                      have hsub_chg : ((run x).proc pw).changed.toFinset ⊆ (progW.erase pw).image ids := by
                        intro u hu; obtain ⟨q, hq, rfl⟩ := ih_chg u (List.mem_toFinset.1 hu)
                        exact Finset.mem_image.2 ⟨q, hq, rfl⟩
                      have hcl : ((run x).proc pw).changed.length ≤ ℓ - 1 := by
                        rw [← List.toFinset_card_of_nodup hnd_chg]
                        refine le_trans (Finset.card_le_card hsub_chg) (Finset.card_image_le.trans ?_)
                        rw [Finset.card_erase_of_mem hpw]
                      have hnew_le : min (n + k - 1) (n + ((run x).proc pw).changed.length) ≤ n + ℓ - 1 :=
                        le_trans (min_le_right _ _) (by omega)
                      have hnew_pos : 1 ≤ min (n + k - 1) (n + ((run x).proc pw).changed.length) :=
                        le_min (by omega) (by omega)
                      have hden_pos : 1 ≤ max 1 (if swapOrder then ((run x).proc pw).writePosMax
                          else min (n + k - 1) (n + ((run x).proc pw).changed.length)) := le_max_left _ _
                      have hden_le : max 1 (if swapOrder then ((run x).proc pw).writePosMax
                          else min (n + k - 1) (n + ((run x).proc pw).changed.length)) ≤ n + ℓ - 1 := by
                        split_ifs <;> omega
                      refine ⟨lt_of_lt_of_le (Nat.mod_lt _ hden_pos) hden_le,
                        hnew_le, hnew_pos, ih_chg, ih_ss⟩
              | updateSnapDone v sub sr hop hph hd _ hq' =>
                  have hss_new : ∀ pout (hpout : pout ∉ progW),
                      maxView pw pout (T_max pw pout hpout) ≤ alg1LookupSeq
                        (if ((run x).proc pw).firstIter then
                          alg1ViewsToSeqs (alg1MergeViews sr ((run x).proc pw).cumViews)
                        else ((run x).proc pw).startSeqs) (ids pout) := by
                    intro pout hpout; split_ifs with hfi
                    · have hle_tx : T_max pw pout hpout ≤ x := by
                        have hts := Finset.le_sup (f := fun z : {z // z ∈ Finset.univ \ progW} =>
                          T_max pw z.1 (Finset.mem_sdiff.1 z.2).2)
                          (Finset.mem_attach _ ⟨pout, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hpout⟩⟩)
                        exact le_trans hts (le_trans ht_ge (by omega))
                      rcases alg1LookupSeq_viewsToSeqs_bound ((run (T_max pw pout hpout)).proc pw).cumViews (ids pout)
                        with h0 | ⟨vm, hvm⟩
                      · dsimp only [maxView]; rw [h0]; exact Nat.zero_le _
                      · obtain ⟨e1, he1, ha1, hb1⟩ := alg1_inf_cumViews_mono hval hle_tx pw _ hvm
                        obtain ⟨e2, he2, ha2, hb2⟩ := alg1MergeViews_incorp_cur sr _ he1
                        have hnd_x : (((alg1Run hn hk hkn swapOrder ids (infPrefix sched x) x).proc pw).cumViews.map
                            Prod.fst).Nodup := alg1_cumViews_nodup hn hk hkn swapOrder ids (infPrefix sched x)
                          (validSchedFrom_infPrefix hval x) x (by rw [infPrefix_length]) pw
                        rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : x ≤ x)] at hnd_x
                        have hnd_m : ((alg1MergeViews sr ((run x).proc pw).cumViews).map Prod.fst).Nodup :=
                          alg1MergeViews_nodup sr hnd_x
                        have hge2 := alg1LookupSeq_viewsToSeqs_ge hnd_m he2
                        rw [ha2, ha1] at hge2; exact le_trans hb1 (le_trans hb2 hge2)
                    · exact ih_ss (Bool.eq_false_iff.2 hfi) pout hpout
                  have hnd_next : (((run (x + 1)).proc pw).cumViews.map Prod.fst).Nodup := by
                    have hnd := alg1_cumViews_nodup hn hk hkn swapOrder ids (infPrefix sched (x + 1))
                      (validSchedFrom_infPrefix hval (x + 1)) (x + 1) (by rw [infPrefix_length]) pw
                    rwa [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := x + 1))] at hnd
                  have hpid_pw : ((run x).proc pw).pid = ids pw := by
                    dsimp only [run, A]
                    rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := x))]
                    exact (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids
                      (infPrefix sched x) (validSchedFrom_infPrefix hval x) x (by rw [infPrefix_length])).1 pw
                  rw [hq'] at hnd_next ⊢
                  refine ⟨ih_wp, ih_wm, ih_wpos, ?_, fun _ => hss_new⟩
                  refine alg1AddChanged_mem_of _ _ _ _ _ ih_chg fun e he hne hlt_e => ?_
                  obtain ⟨q, hqid, _⟩ := alg1_inf_cumViews_bound hids hval (x + 1) pw
                    (by dsimp only [run] at hq'; rw [hq']; exact he)
                  refine ⟨q, Finset.mem_erase.2 ⟨fun hqpw =>
                    hne (hqid.symm.trans ((congrArg ids hqpw).trans hpid_pw.symm)), ?_⟩, hqid⟩
                  by_contra hq_out
                  have hbd1 : e.2.1 ≤ maxView pw q (T_max pw q hq_out) := by
                    have hge_mv := alg1LookupSeq_viewsToSeqs_ge hnd_next he
                    rw [← hqid] at hge_mv
                    have hle_s : alg1LookupSeq (alg1ViewsToSeqs ((run (x + 1)).proc pw).cumViews) (ids q) ≤
                        maxView pw q (T_max pw q hq_out) := hview_le_S pw q hq_out (x + 1)
                    dsimp only [run] at hq' hle_s; rw [hq'] at hle_s; exact le_trans hge_mv hle_s
                  have hbd2 := hss_new q hq_out
                  rw [← hqid] at hlt_e; exact absurd hlt_e (Nat.not_lt.2 (le_trans hbd1 hbd2))
            · rw [hother pw hxp]; exact ⟨ih_wp, ih_wm, ih_wpos, ih_chg, ih_ss⟩
      have hres := hinv_all (t - (T_inv pw hpw + 1))
      rw [show T_inv pw hpw + 1 + (t - (T_inv pw hpw + 1)) = t by omega] at hres
      exact ⟨hres.1, hres.2.1⟩
    obtain ⟨p_star, hp_star⟩ := hnonempty_blk
    have hex_snap0 : ∃ t_d0 ≥ T_cut, ((run (t_d0 + 1)).proc p_star).firstIter = false := by
      have hneC : (Set.range fun t => ((run (T_cut + t)).proc p_star).changed.length).Nonempty := ⟨_, 0, rfl⟩
      have hbdC : BddAbove (Set.range fun t => ((run (T_cut + t)).proc p_star).changed.length) :=
        ⟨n - 1, fun _ ⟨t, ht⟩ => ht ▸ (alg1_changed_props hn hk hkn swapOrder ids hids sched hval _ p_star).2.2⟩
      obtain ⟨d0, hd0⟩ := (Nat.sSup_mem hneC hbdC : sSup _ ∈ _)
      have hC_st : ∀ t ≥ T_cut + d0, ((run t).proc p_star).changed.length =
          ((run (T_cut + d0)).proc p_star).changed.length := fun t ht => by
        have hle : ((run t).proc p_star).changed.length ≤ sSup _ :=
          le_csSup hbdC ⟨t - T_cut, by dsimp only; rw [show T_cut + (t - T_cut) = t by omega]⟩
        have hge : ((run (T_cut + d0)).proc p_star).changed.length ≤ ((run t).proc p_star).changed.length := by
          have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_cut + d0) p_star).1
          have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval t p_star).1
          rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
          exact Finset.card_le_card fun u hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval ht
            (fun u hu1 _ => by
              rcases (hcut_blk p_star hp_star u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
                intro e <;> rw [e] at h <;> cases h)
            u (List.mem_toFinset.1 hu))
        rw [← hd0] at hle; exact Nat.le_antisymm hle hge
      obtain ⟨tw0, htw0, hw0p, hw0op, ⟨vw0, srw0, dnw0, hw0ph⟩, _⟩ :=
        alg1_stuck_write_hits_all hids hval ((hcorr p_star).1 (Finset.mem_sdiff.1 hp_star).1)
          (fun t ht => (hcut_blk p_star hp_star t (by omega)).1) hC_st (T_cut + d0) le_rfl ⟨0, by omega⟩
          (by simp; omega)
      refine ⟨tw0, by omega, ?_⟩
      have hf := (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids (infPrefix sched (tw0 + 1))
        (validSchedFrom_infPrefix hval (tw0 + 1)) tw0 (by rw [infPrefix_length]; omega) p_star).1
        (Or.inl ⟨vw0, srw0, dnw0, by
          rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : tw0 ≤ tw0 + 1)]; exact hw0ph⟩)
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw0
      rw [hw0p] at hstep; cases hstep with
      | updateWrite _ _ _ _ h hq' =>
          rw [hw0ph] at h; cases h; rw [hq'.2]
          rwa [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : tw0 ≤ tw0 + 1)] at hf
      | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [hw0op] at h; cases h
      | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
      | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [hw0ph] at h; cases h
      | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
          have hb := alg1_inWriteLoop_not_idleOrColDone hval tw0
            (by rw [hw0p]; exact (hcut_blk p_star hp_star tw0 (by omega)).1)
          rw [← hw0p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
    obtain ⟨t_d0, htd0_ge, hp_fi0⟩ := hex_snap0
    set T_ps := t_d0 + 1; set ss_star := ((run T_ps).proc p_star).startSeqs
    have hss_stay : ∀ t ≥ T_ps,
        ((run t).proc p_star).firstIter = false ∧ ((run t).proc p_star).startSeqs = ss_star := by
      intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
      induction d with | zero => exact ⟨hp_fi0, rfl⟩ | succ d ih =>
        rw [← Nat.add_assoc]; set x := T_ps + d
        obtain ⟨hother, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval x
        by_cases hxp : p_star = (sched x).proc
        · rw [← hxp] at hstep; cases hstep with
          | invokeWrite _ _ hi _ _ | invokeCollect _ hi _ _ =>
              have := (hcut_blk p_star hp_star x (by omega)).1; rw [hi] at this
              rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
          | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']; exact ih
          | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']; dsimp only; rw [ih.1]; exact ⟨rfl, ih.2⟩
          | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih
          | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih
          | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ih
          | idleOrColDone _ _ _ _ _ _ _ hfi _ hss _ _ => exact ⟨hfi ▸ ih.1, hss.trans ih.2⟩
        · rw [hother p_star hxp]; exact ih
    have hpers_q : ∀ q ∈ progW, ∃ T_pq ≥ T_ps, ∀ t ≥ T_pq, ∃ r c0,
        (run t).mem r = some c0 ∧ alg1Incorp (ids q) (alg1LookupSeq ss_star (ids q) + 1) c0.val = true := by
      intro q hq; have hq_wr := (Finset.mem_filter.1 hq).2
      obtain ⟨tr, htr, hret, hseq⟩ := alg1_inf_writes_opSeq_unbounded hval hq_wr (alg1LookupSeq ss_star (ids q)) T_ps
      obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval tr q (Or.inr (Or.inr hret))
      obtain ⟨T_m, h1, h2⟩ := alg1_obs_next_write_persists le_rfl hids hval hq_wr
        ⟨e, he, ha, (by omega : alg1LookupSeq ss_star (ids q) + 1 ≤ e.2.1)⟩
      exact ⟨T_m, le_trans htr h1, h2⟩
    choose T_pq hT_pq using fun q (hq : q ∈ progW) => hpers_q q hq
    set T_pers := max T_ps (progW.attach.sup fun x => T_pq x.1 x.2)
    have hpers_all : ∀ t ≥ T_pers, ∀ q ∈ progW, ∃ r c0,
        (run t).mem r = some c0 ∧ alg1Incorp (ids q) (alg1LookupSeq ss_star (ids q) + 1) c0.val = true := by
      intro t ht q hq
      exact (hT_pq q hq).2 t (le_trans (le_trans (Finset.le_sup (f := fun x : {x // x ∈ progW} =>
        T_pq x.1 x.2) (Finset.mem_attach _ ⟨q, hq⟩)) (le_max_right _ _)) ht)
    have hchg_ge : ∃ T_c1 ≥ T_pers, ℓ ≤ ((run T_c1).proc p_star).changed.length := by
      have hneC : (Set.range fun t => ((run (T_pers + t)).proc p_star).changed.length).Nonempty := ⟨_, 0, rfl⟩
      have hbdC : BddAbove (Set.range fun t => ((run (T_pers + t)).proc p_star).changed.length) :=
        ⟨n - 1, fun _ ⟨t, ht⟩ => ht ▸ (alg1_changed_props hn hk hkn swapOrder ids hids sched hval _ p_star).2.2⟩
      obtain ⟨d0, hd0⟩ := (Nat.sSup_mem hneC hbdC : sSup _ ∈ _)
      have hC_st : ∀ t ≥ T_pers + d0, ((run t).proc p_star).changed.length =
          ((run (T_pers + d0)).proc p_star).changed.length := fun t ht => by
        have hle : ((run t).proc p_star).changed.length ≤ sSup _ :=
          le_csSup hbdC ⟨t - T_pers, by dsimp only; rw [show T_pers + (t - T_pers) = t by omega]⟩
        have hge : ((run (T_pers + d0)).proc p_star).changed.length ≤ ((run t).proc p_star).changed.length := by
          have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_pers + d0) p_star).1
          have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval t p_star).1
          rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
          exact Finset.card_le_card fun u hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval ht
            (fun u hu1 _ => by
              rcases (hcut_blk p_star hp_star u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
                intro e <;> rw [e] at h <;> cases h)
            u (List.mem_toFinset.1 hu))
        rw [← hd0] at hle; exact Nat.le_antisymm hle hge
      obtain ⟨tw0, htw0, hw0p, hw0op, ⟨vw0, srw0, dnw0, hw0ph⟩, _⟩ :=
        alg1_stuck_write_hits_all hids hval ((hcorr p_star).1 (Finset.mem_sdiff.1 hp_star).1)
          (fun t ht => (hcut_blk p_star hp_star t (by omega)).1) hC_st (T_pers + d0) le_rfl ⟨0, by omega⟩
          (by simp; omega)
      have htw1 : ((run (tw0 + 1)).proc p_star).phase = .inUpdateCheck vw0 dnw0 := by
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw0
        rw [hw0p] at hstep; cases hstep with
        | updateWrite _ _ _ _ h hq' => rw [hw0ph] at h; cases h; rw [hq'.2]
        | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [hw0op] at h; cases h
        | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
        | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [hw0ph] at h; cases h
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            have hb := alg1_inWriteLoop_not_idleOrColDone hval tw0
              (by rw [hw0p]; exact (hcut_blk p_star hp_star tw0 (by omega)).1)
            rw [← hw0p] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
      obtain ⟨tc, htc, htcp, htcop, _, htceq⟩ := afekClient_nextStep_active (alg1_toClient n k hn hk hkn Val swapOrder)
        ids sched hval p_star ((hcorr p_star).1 (Finset.mem_sdiff.1 hp_star).1) (tw0 + 1)
        (by dsimp only [alg1_toClient, alg1PhaseToClient]; rw [htw1]; simp)
      have htc_ph : ((run tc).proc p_star).phase = .inUpdateCheck vw0 dnw0 := by
        change ((execInf (alg1_toClient n k hn hk hkn Val swapOrder).algo ids sched tc).proc p_star).phase = _
        rw [htceq]; exact htw1
      have htc1 : ∃ sub1, ((run (tc + 1)).proc p_star).phase = .inUpdateSnap vw0 sub1 := by
        obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tc
        rw [htcp] at hstep; cases hstep with
        | updateCheck _ dn _ h _ hq' =>
            rw [htc_ph] at h; cases h; cases dnw0 with
            | false => rw [hq']; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
            | true =>
                have := (hcut_blk p_star hp_star (tc + 1) (by omega)).1
                dsimp only [run] at this; rw [hq'] at this; simp only [↓reduceIte] at this
                rcases this with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e
        | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htcop] at h; cases h
        | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
        | updateSnapDone _ _ _ _ h _ _ _ | updateWrite _ _ _ _ h _ => rw [htc_ph] at h; cases h
        | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
            have hb := alg1_inWriteLoop_not_idleOrColDone hval tc
              (by rw [htcp]; exact (hcut_blk p_star hp_star tc (by omega)).1)
            rw [← htcp] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
      obtain ⟨sub1, htc1_ph⟩ := htc1
      obtain ⟨_, _, _, _, _, _, _, _, td1, vd1, subd1, srd1, htd1_ge, _, htd1_p, htd1_op, htd1_ph, hd1_sr, _⟩ :=
        alg1_stuck_until_write hval (fun t ht => (hcut_blk p_star hp_star t (by omega)).1) (by omega : T_cut ≤ tc + 1)
          vw0 sub1 htc1_ph hids ((hcorr p_star).1 (Finset.mem_sdiff.1 hp_star).1)
      set T1 := td1 + 1; have hvalT1 := validSchedFrom_infPrefix hval T1
      have hph1' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T1) td1).proc p_star).phase =
          .inUpdateSnap vd1 subd1 := by
        rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : td1 ≤ T1)]; exact htd1_ph
      obtain ⟨es1, τ1, hes1_le, hτ1_le, _, hes1_some, hτeq1⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids
        (infPrefix sched T1) hvalT1 (by rw [infPrefix_length]; omega) hph1' hd1_sr
      have hes1_gt : tc + 1 ≤ es1 := by_contra fun hlt => by
        have hsn := hes1_some tc (by omega) (by omega)
        rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : tc ≤ T1)] at hsn
        rw [htc_ph] at hsn; simp [alg1PhaseToClient, afekClientSnap?] at hsn
      have hsd1 := alg1_snapDone_proc hvalT1 (by rw [infPrefix_length]; omega)
        (by rw [infPrefix_getElem sched (Nat.lt_succ_self td1)]; exact htd1_p)
        (by rw [infPrefix_getElem sched (Nat.lt_succ_self td1)]; exact htd1_op) hph1' hd1_sr
      have hsub_chg : progW.image ids ⊆ ((run (td1 + 1)).proc p_star).changed.toFinset := by
        intro uid huid; rcases Finset.mem_image.1 huid with ⟨q, hq, rfl⟩
        obtain ⟨rq, cq, hrq, hincq⟩ := hpers_all τ1 (by omega) q hq
        rw [alg1Incorp_iff] at hincq; obtain ⟨eq, heq, haq, hbq⟩ := hincq
        have hsr : srd1 rq = some cq.val := by
          rw [hτeq1 rq, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τ1 ≤ T1), hrq]; rfl
        obtain ⟨ev, hev, hav, hbv⟩ := alg1MergeViews_incorp_snap srd1
          (alg1UpsertView ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T1) td1).proc p_star).pid
            ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T1) td1).proc p_star).opSeq vd1
            ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T1) td1).proc p_star).cumViews)
          hsr heq
        have hpid_ps : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched T1) td1).proc p_star).pid = ids p_star :=
          (afekClient_prefix_inv (alg1_toClient n k hn hk hkn Val swapOrder) ids (infPrefix sched T1) hvalT1
            td1 (by rw [infPrefix_length]; omega)).1 p_star
        have htd1_fi : ((run td1).proc p_star).firstIter = false := (hss_stay td1 (by omega)).1
        have htd1_ss : ((run td1).proc p_star).startSeqs = ss_star := (hss_stay td1 (by omega)).2
        dsimp only [run, A] at htd1_fi htd1_ss
        rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : td1 ≤ T1)] at htd1_fi htd1_ss
        refine List.mem_toFinset.2 ?_
        dsimp only [run]; rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := T1)), hsd1]
        dsimp only; rw [htd1_fi]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [htd1_ss, hpid_ps]
        have hne_ids : ev.1 ≠ ids p_star := fun he => by
          have : q = p_star := hids (haq.symm.trans (hav.symm.trans he))
          exact (Finset.mem_sdiff.1 hp_star).2 (this ▸ Finset.mem_filter.1 hq |>.1)
        have hev1 : ev.1 = ids q := hav.trans haq
        rw [hpid_ps] at hev; rw [← hev1]
        exact alg1AddChanged_mem_of_view (ids p_star) ss_star _ _ hev hne_ids
          (by rw [hev1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hbq hbv))
      have hnd_ps := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (td1 + 1) p_star).1
      have hle_c : ℓ ≤ ((run (td1 + 1)).proc p_star).changed.length := by
        dsimp only [ℓ]; rw [← Finset.card_image_of_injective progW hids, ← List.toFinset_card_of_nodup hnd_ps]
        exact Finset.card_le_card hsub_chg
      exact ⟨td1 + 1, by omega, hle_c⟩
    obtain ⟨T_c1, hTc1_ge, hc1_le⟩ := hchg_ge
    have hex_C1 : ∃ T_chg ≥ T_c1, ∃ C1 ≥ ℓ, ∀ t ≥ T_chg, ((run t).proc p_star).changed.length = C1 := by
      have hneC : (Set.range fun t => ((run (T_c1 + t)).proc p_star).changed.length).Nonempty := ⟨_, 0, rfl⟩
      have hbdC : BddAbove (Set.range fun t => ((run (T_c1 + t)).proc p_star).changed.length) :=
        ⟨n - 1, fun _ ⟨t, ht⟩ => ht ▸ (alg1_changed_props hn hk hkn swapOrder ids hids sched hval _ p_star).2.2⟩
      obtain ⟨d0, hd0⟩ := (Nat.sSup_mem hneC hbdC : sSup _ ∈ _)
      have hC_st : ∀ t ≥ T_c1 + d0, ((run t).proc p_star).changed.length =
          ((run (T_c1 + d0)).proc p_star).changed.length := fun t ht => by
        have hle : ((run t).proc p_star).changed.length ≤ sSup _ :=
          le_csSup hbdC ⟨t - T_c1, by dsimp only; rw [show T_c1 + (t - T_c1) = t by omega]⟩
        have hge : ((run (T_c1 + d0)).proc p_star).changed.length ≤ ((run t).proc p_star).changed.length := by
          have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_c1 + d0) p_star).1
          have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval t p_star).1
          rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
          exact Finset.card_le_card fun u hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval ht
            (fun u hu1 _ => by
              rcases (hcut_blk p_star hp_star u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
                intro e <;> rw [e] at h <;> cases h)
            u (List.mem_toFinset.1 hu))
        rw [← hd0] at hle; exact Nat.le_antisymm hle hge
      have hge_ell : ℓ ≤ ((run (T_c1 + d0)).proc p_star).changed.length := by
        have hnd1 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval T_c1 p_star).1
        have hnd2 := (alg1_changed_props hn hk hkn swapOrder ids hids sched hval (T_c1 + d0) p_star).1
        rw [← List.toFinset_card_of_nodup hnd1] at hc1_le; rw [← List.toFinset_card_of_nodup hnd2]
        exact le_trans hc1_le (Finset.card_le_card fun u hu => List.mem_toFinset.2 (alg1_changed_mono_of_no_idle hval
          (Nat.le_add_right _ _) (fun u hu1 _ => by
            rcases (hcut_blk p_star hp_star u (by omega)).1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
              intro e <;> rw [e] at h <;> cases h)
          u (List.mem_toFinset.1 hu)))
      exact ⟨T_c1 + d0, Nat.le_add_right _ _, _, hge_ell, hC_st⟩
    obtain ⟨T_chg, hTchg, C1, hC1_ge, hC1⟩ := hex_C1
    obtain ⟨tw, htw, htwp, htwop, ⟨vw, srw, dnw, htwph⟩, htwwp⟩ :=
      alg1_stuck_write_hits_all hids hval ((hcorr p_star).1 (Finset.mem_sdiff.1 hp_star).1)
        (fun t ht => (hcut_blk p_star hp_star t (by omega)).1) hC1 T_chg le_rfl r_target
        (show r_target.1 < min (n + k - 1) (n + C1) by simp only [r_target]; omega)
    have hmem_rt : ∀ t ≥ tw + 1, ∃ c0, (run t).mem r_target = some c0 ∧
        ∃ q ∈ corr \ prog, alg1Incorp (ids q) ((run T_cut).proc q).opSeq c0.val = true := by
      intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
      induction d with
      | zero =>
          obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval tw
          rw [htwp] at hstep; cases hstep with
          | updateWrite _ _ _ _ h hw =>
              rw [htwph] at h; cases h; rw [hw.1]
              have hreg : (⟨((run tw).proc p_star).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩ :
                  Fin (n + k - 1)) = r_target := Fin.ext htwwp
              rw [← hreg, Function.update_self]
              obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval tw p_star
                (Or.inl ⟨vw, srw, dnw, htwph⟩)
              exact ⟨_, rfl, p_star, hp_star, alg1Incorp_iff.2 ⟨e, he, ha, (hcut_blk p_star hp_star tw
                (by omega)).2.1 ▸ hb⟩⟩
          | invokeWrite _ h _ _ _ | invokeCollect h _ _ _ => rw [htwop] at h; cases h
          | updateSnapStay _ _ _ _ h _ _ _ | collectSnapStay _ _ _ h _ _ _
          | updateSnapDone _ _ _ _ h _ _ _ | updateCheck _ _ _ h _ _ => rw [htwph] at h; cases h
          | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
              have hb := alg1_inWriteLoop_not_idleOrColDone hval tw
                (by rw [htwp]; exact (hcut_blk p_star hp_star tw (by omega)).1)
              rw [← htwp] at h1; exact False.elim (h1.elim hb.1 fun ⟨vals, hv⟩ => hb.2 vals hv)
      | succ d ih =>
          rw [← Nat.add_assoc]; set u := tw + 1 + d; obtain ⟨c0, hrc0, q0, hq0, hinc0⟩ := ih
          obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval u
          cases hstep with
          | invokeWrite _ _ _ hm _ | invokeCollect _ _ hm _ | updateSnapStay _ _ _ _ _ _ hm _
          | collectSnapStay _ _ _ _ _ hm _ | updateSnapDone _ _ _ _ _ _ hm _ | updateCheck _ _ _ _ hm _
          | idleOrColDone _ _ hm _ _ _ _ _ _ _ _ _ => rw [hm]; exact ⟨c0, hrc0, q0, hq0, hinc0⟩
          | updateWrite _ _ _ hop hph hw =>
              rw [hw.1]; set q := (sched u).proc
              by_cases hrr : r_target = ⟨((run u).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
              · have hqb : q ∈ corr \ prog := by
                  by_contra hqb
                  by_cases hqpw : q ∈ progW
                  · have hlt_w := (hpw_small q hqpw u (by omega)).1
                    have heq_rt := Fin.ext_iff.1 hrr
                    simp only [r_target] at heq_rt
                    rw [Nat.mod_eq_of_lt (by omega : ((run u).proc q).writePos < n + k - 1)] at heq_rt; omega
                  · exact hcut_nw q hqb hqpw u (by omega) rfl hop _ _ _ hph
                obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateWrite_self_cumViews hval u q (Or.inl ⟨_, _, _, hph⟩)
                rw [← hrr, Function.update_self]
                exact ⟨_, rfl, q, hqb, alg1Incorp_iff.2 ⟨e, he, ha, (hcut_blk q hqb u (by omega)).2.1 ▸ hb⟩⟩
              · rw [Function.update_of_ne hrr]; exact ⟨c0, hrc0, q0, hq0, hinc0⟩
    obtain ⟨q_inf, hq_inf⟩ := hpw_ne
    have hq_inf_wr := (Finset.mem_filter.1 hq_inf).2
    obtain ⟨ti, hti, hip, ⟨vi, hiop⟩, hiid⟩ := alg1_inf_writes_has_invoke hval hq_inf_wr (tw + 1)
    obtain ⟨tr, htr, hrp, hrop, _, _, hrst⟩ := hq_inf_wr (ti + 1)
    have hrret := (alg1_inf_return_writeDone_idle hval hrp hrop hrst).1
    have hti1_ph : ((run (ti + 1)).proc q_inf).phase = .inUpdateSnap vi (afekInit (n + k - 1) (Alg1Data Val)) := by
      obtain ⟨_, hstep⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval ti
      rw [hip] at hstep; cases hstep with
      | invokeWrite _ hop _ _ hq' => rw [hiop] at hop; cases hop; rw [hq']
      | invokeCollect h _ _ _ => rw [hiop] at h; cases h
      | updateSnapStay _ _ _ h _ _ _ _ | collectSnapStay _ _ h _ _ _ _ | updateSnapDone _ _ _ h _ _ _ _
      | updateWrite _ _ _ h _ _ | updateCheck _ _ h _ _ _ | idleOrColDone h _ _ _ _ _ _ _ _ _ _ _ =>
          rw [hiop] at h; cases h
    have htdq_ex : ∃ t_d, ti + 1 ≤ t_d ∧ t_d < tr ∧ (sched t_d).proc = q_inf ∧ (sched t_d).op? = none ∧
        ∃ vd subd srd, ((run t_d).proc q_inf).phase = .inUpdateSnap vd subd ∧ afekStep subd = .done srd := by
      by_contra hnone; push Not at hnone
      have hstay : ∀ w ≤ tr - (ti + 1),
          ∃ vs subs, ((run (ti + 1 + w)).proc q_inf).phase = .inUpdateSnap vs subs := by
        intro w; induction w with | zero => intro _; exact ⟨vi, _, hti1_ph⟩ | succ w ihw =>
          intro hw; obtain ⟨vs, subs, hpw⟩ := ihw (by omega)
          rw [← Nat.add_assoc]; set x := ti + 1 + w
          obtain ⟨hother, hstepx⟩ := alg1_inf_step_cases hn hk hkn swapOrder ids sched hval x
          by_cases hxq : q_inf = (sched x).proc
          · rw [← hxq] at hstepx; cases hstepx with
            | updateSnapStay _ _ _ _ _ _ _ hq' => rw [hq']; exact ⟨_, _, rfl⟩
            | updateSnapDone _ _ sr hopx hpx hd _ _ =>
                rw [hpw] at hpx; cases hpx
                exact False.elim (hnone x (by omega) (by omega) hxq.symm hopx vs subs sr hpw hd)
            | invokeWrite _ _ hi _ _ | invokeCollect _ hi _ _ => rw [hpw] at hi; cases hi
            | collectSnapStay _ _ _ hpx _ _ _ | updateWrite _ _ _ _ hpx _ | updateCheck _ _ _ hpx _ _ =>
                rw [hpw] at hpx; cases hpx
            | idleOrColDone _ h1 _ _ _ _ _ _ _ _ _ _ =>
                have hbad := alg1_inWriteLoop_not_idleOrColDone hval x (by rw [← hxq]; exact Or.inl ⟨_, _, hpw⟩)
                rw [hxq] at h1; exact False.elim (h1.elim hbad.1 fun ⟨vals, hv⟩ => hbad.2 vals hv)
          · rw [hother q_inf hxq]; exact ⟨vs, subs, hpw⟩
      obtain ⟨vs, subs, hbad⟩ := hstay (tr - (ti + 1)) le_rfl
      rw [show ti + 1 + (tr - (ti + 1)) = tr by omega, hrret] at hbad; cases hbad
    obtain ⟨t_dq, htdq_ge, htdq_lt, htdq_p, htdq_op, vd, subd, srd, htdq_ph, hdnq⟩ := htdq_ex
    set Tq := t_dq + 1; have hvalTq := validSchedFrom_infPrefix hval Tq
    have hphq' : ((alg1Run hn hk hkn swapOrder ids (infPrefix sched Tq) t_dq).proc q_inf).phase =
        .inUpdateSnap vd subd := by
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : t_dq ≤ Tq)]; exact htdq_ph
    obtain ⟨esq, τq, hesq_le, hτq_le, _, hesq_some, hτeqq⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids
      (infPrefix sched Tq) hvalTq (by rw [infPrefix_length]; omega) hphq' hdnq
    have hesq_gt : ti + 1 ≤ esq := by_contra fun hlt => by
      have hsn := hesq_some ti (by omega) (by omega)
      rw [← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : ti ≤ Tq)] at hsn
      rw [hiid] at hsn; simp [alg1PhaseToClient, afekClientSnap?] at hsn
    obtain ⟨c0, hrc0, q_hit, hq_hit, hinc_hit⟩ := hmem_rt τq (by omega)
    have hsdq := alg1_snapDone_proc hvalTq (by rw [infPrefix_length]; omega)
      (by rw [infPrefix_getElem sched (Nat.lt_succ_self t_dq)]; exact htdq_p)
      (by rw [infPrefix_getElem sched (Nat.lt_succ_self t_dq)]; exact htdq_op) hphq' hdnq
    have hobs_q : ∃ e ∈ ((run (t_dq + 1)).proc q_inf).cumViews,
        e.1 = ids q_hit ∧ ((run T_cut).proc q_hit).opSeq ≤ e.2.1 := by
      rw [alg1Incorp_iff] at hinc_hit; obtain ⟨eh, heh, hah, hbh⟩ := hinc_hit
      have hsr : srd r_target = some c0.val := by
        rw [hτeqq r_target, ← alg1_execInf_eq_run hn hk hkn swapOrder ids sched (by omega : τq ≤ Tq), hrc0]; rfl
      dsimp only [run]; rw [alg1_execInf_eq_run hn hk hkn swapOrder ids sched (le_rfl (a := Tq)), hsdq]
      exact (alg1MergeViews_incorp_snap srd _ hsr heh).imp fun e' ⟨h1, h2, h3⟩ =>
        ⟨h1, h2.trans hah, le_trans hbh h3⟩
    obtain ⟨T_mem, hTmem_ge, hmem_forever⟩ :=
      alg1_obs_next_write_persists le_rfl hids hval hq_inf_wr hobs_q
    exact alg1_blocked_terminates_of_mem_forever hn hk hkn swapOrder ids hids sched hval
      ((hcorr q_hit).1 (Finset.mem_sdiff.1 hq_hit).1) (T_b := T_cut) (T_mem := T_mem)
      (hcut_blk q_hit hq_hit) hmem_forever
  · exact alg1_write_one_lock_free hn hk hkn swapOrder ids hids sched hval corr prog hcorr hprog hnonempty_blk
      fun q hqp hcw => hpw_ne ⟨q, Finset.mem_filter.2 ⟨hqp, hcw⟩⟩

/-- **Theorem 2** (`ImbsKR17` Theorem 2): `alg1 n k` solves `k`-lock-free atomic collect in
`n + k - 1` SWMR registers (`1 ≤ k ≤ n`). -/
theorem alg1_k_lock_free (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (Val : Type)
    (swapOrder : Bool := false) : KLockFree k n (n + k - 1) (alg1 n k hn hk hkn Val swapOrder) :=
  fun ids hids sched hval corr prog hcorr hprog =>
    alg1_write_k_lock_free hn hk hkn swapOrder ids hids sched hval corr prog hcorr hprog

/-- Corollary (`k = 1`): `1`-lock-free collect in `n` SWMR registers. -/
theorem alg1_one_lock_free (n : ℕ) (hn : 1 ≤ n) (Val : Type) (swapOrder : Bool := false) :
    KLockFree 1 n n (alg1 n 1 hn (le_refl 1) hn Val swapOrder) := by
  simpa [Nat.add_sub_cancel] using alg1_k_lock_free n 1 hn (le_refl 1) hn Val swapOrder

/-- Corollary (`k = n`): wait-free collect in `n + n - 1` (`2n - 1`) SWMR registers. -/
theorem alg1_n_wait_free (n : ℕ) (hn : 1 ≤ n) (Val : Type) (swapOrder : Bool := false) :
    WaitFree n (n + n - 1) (alg1 n n hn hn (le_refl n) Val swapOrder) := by
  rw [waitFree_iff_nLockFree]; exact alg1_k_lock_free n n hn hn (le_refl n) Val swapOrder

/-- Concrete decidable execution witness for `alg1 1 1` (`1`-lock-free in `1` SWMR register). -/
theorem alg1_witness_one_one :
    let A := alg1 1 1 (le_refl 1) (le_refl 1) (le_refl 1) Bool false
    let cfg0 := initMWMRCfg A (fun i : Fin 1 => i.1)
    let st : SchedStep 1 Bool := ⟨0, some (.write true)⟩
    stepEnabled A cfg0 st = true ∧ ((runMWMR A cfg0 [st]).proc 0).opSeq = 1 ∧
      ((runMWMR A cfg0 [st]).proc 0).writePosMax = 1 := by
  decide

/-- Concrete decidable execution witness for `alg1 2 2` (wait-free `k = 2` in `3` SWMR registers). -/
theorem alg1_witness_two_two :
    let A := alg1 2 2 (by decide) (by decide) (le_refl 2) Bool false
    let cfg0 := initMWMRCfg A (fun i : Fin 2 => i.1)
    let s1 : SchedStep 2 Bool := ⟨0, some (.write true)⟩
    let s2 : SchedStep 2 Bool := ⟨1, some .collect⟩
    stepEnabled A cfg0 s1 = true ∧ stepEnabled A (stepMWMR A cfg0 s1) s2 = true ∧
      ((runMWMR A cfg0 [s1, s2]).proc 0).opSeq = 1 ∧ ((runMWMR A cfg0 [s1, s2]).proc 0).writePosMax = 2 ∧
      A.isIdle ((runMWMR A cfg0 [s1, s2]).proc 1) = false := by
  decide

export PNP.ImbsKR17AfekSnapshot (AfekAlgoPhase AfekAlgoState afekExtractLatestVals afekSnapAlgo
  afekSnapAlgo_wait_free afekSnapAlgo_linearizable)

export PNP.ImbsKR17LockFreeAlg (Alg1Data Alg1Phase Alg1State alg1MergeViews alg1UpsertView
  alg1MergePersisted alg1PromotePersisted alg1ViewsToSeqs alg1LookupSeq alg1AddUid alg1AddChanged
  alg1Incorp alg1Persisted alg1IncorpCount alg1ShouldExit alg1ExtractLatestVals alg1 alg1_compBased
  alg1_completed_write_persists alg1_hasReadingMapFor)

end PNP.ImbsKR17LockFreeAlgAndAfekTheorem
