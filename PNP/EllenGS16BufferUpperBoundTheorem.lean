/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem

/-!
# Bounded-Size History Buffer Simulations and `m`-Valued Consensus (EGSZ 2016/2020, Section 6.1)

This module formalizes Section 6.1 of Faith Ellen, Rati Gelashvili, Nir Shavit, and Leqi Zhu,
*"A Complexity-Based Hierarchy for Multiprocessor Synchronization"* (`PODC 2016`,
`doi:10.1145/2933057.2933113`; *Distributed Computing* **33**:21–37, 2020,
`doi:10.1007/s00446-019-00361-3`; `arXiv:1607.06139v2`):

1. **Bounded-Buffer History Simulation (`Lemma 6.1`):**
   Simulating an unbounded-history buffer from a single bounded `ℓ`-buffer (`ℓ ≥ 1`) by
   appending the decoded history `decodeHistory ℓ` together with a unique `(writer, seq)` tag.
2. **SWMR Register Simulation (`Lemma 6.2`):**
   Simulating `ℓ` single-writer multi-reader registers via `readRegFromHistory` on top of the
   history object.
3. **`⌈n / ℓ⌉`-Buffer Obstruction-Free Consensus (`Theorem 6.3`):**
   Constructing obstruction-free `m`-valued (`theorem63_lbuffer_m_consensus`), `n`-valued
   (`theorem63_lbuffer_n_consensus`), and binary (`theorem63_lbuffer_binary_consensus`)
   consensus protocols among `n` processes from `ceilDiv n ℓ` `ℓ`-buffers.
-/

set_option autoImplicit false

namespace PNP.EllenGS16BufferUpperBoundTheorem

open PNP.Ovens23SwapModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem

/-! ## Section 6.1: Bounded-Buffer History Simulation and Upper Bound (`Lemmas 6.1–6.2`, `Theorem 6.3`) -/

section BufferUpperBound

/-- Tagged payload stored by writer `writer : Fin ℓ` at local sequence `seq : ℕ`. -/
structure HistTaggedVal (ℓ : ℕ) (Val : Type) where
  -- Writer identifier in `{0, ..., ℓ - 1}`.
  writer : Fin ℓ
  -- Strictly increasing per-writer sequence number ensuring uniqueness across appends.
  seq : ℕ
  -- Payload appended to the simulated history object.
  val : Val
  deriving DecidableEq

/-- Entry written to the backing `ℓ`-buffer in `Lemma 6.1`: `(h, x)` where `h` is the history
observed by the writer's preceding `get-history` read and `x` is the appended tagged value. -/
abbrev HistBufEntry (ℓ : ℕ) (Val : Type) :=
  List (HistTaggedVal ℓ Val) × HistTaggedVal ℓ Val

/-- Select the longest recorded history prefix among non-empty `ℓ`-buffer entries. -/
def longestHistEntry {ℓ : ℕ} {Val : Type} :
    List (HistBufEntry ℓ Val) → List (HistTaggedVal ℓ Val)
  | [] => []
  | (h, _) :: rest =>
    let hr := longestHistEntry rest
    if hr.length ≤ h.length then h else hr

private lemma longestHistEntry_spec {ℓ : ℕ} {Val : Type} :
    ∀ (l : List (HistBufEntry ℓ Val)), l ≠ [] →
      (∃ e ∈ l, longestHistEntry l = e.1) ∧
      (∀ e ∈ l, e.1.length ≤ (longestHistEntry l).length)
  | [], hne => False.elim (hne rfl)
  | [(h, x)], _ => ⟨⟨(h, x), List.mem_cons_self, rfl⟩, fun e he => by
      rw [List.mem_singleton.mp he]; simp [longestHistEntry]⟩
  | (h, x) :: y :: rest, _ => by
    have hih := longestHistEntry_spec (y :: rest) (by simp)
    rcases hih with ⟨⟨e₀, he₀, hlongest⟩, hmax⟩
    have hunfold : longestHistEntry ((h, x) :: y :: rest) =
        if (longestHistEntry (y :: rest)).length ≤ h.length then h
        else longestHistEntry (y :: rest) := rfl
    rw [hunfold]
    split_ifs with hle
    · refine ⟨⟨(h, x), List.mem_cons_self, rfl⟩, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he_rest
      · exact le_rfl
      · exact le_trans (hmax e he_rest) hle
    · refine ⟨⟨e₀, List.mem_cons_of_mem _ he₀, hlongest⟩, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he_rest
      · exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
      · exact hmax e he_rest

/-- Decode the full history of appended values from an `ℓ`-buffer read view (`Lemma 6.1`). -/
def decodeHistory (ℓ : ℕ) {Val : Type} [DecidableEq Val]
    (view : List (Option (HistBufEntry ℓ Val))) : List (HistTaggedVal ℓ Val) :=
  let entries := view.filterMap id
  match entries with
  | [] => []
  | (_, x₁) :: _ =>
    if entries.length < ℓ then entries.map Prod.snd
    else
      let h := longestHistEntry entries
      if x₁ ∈ h then h.takeWhile (fun y => decide (y ≠ x₁)) ++ entries.map Prod.snd
      else h ++ entries.map Prod.snd

private lemma filterMap_id_replicate_none {α : Type} :
    ∀ k : ℕ, (List.replicate k (none : Option α)).filterMap id = []
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, List.filterMap_cons, filterMap_id_replicate_none k]; rfl

private lemma filterMap_id_map_some {α : Type} :
    ∀ l : List α, (l.map some).filterMap id = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.filterMap_cons, filterMap_id_map_some l]; rfl

private lemma filterMap_id_lBufferView {α : Type} (ℓ : ℕ) :
    ∀ (buf : List α), buf.length ≤ ℓ → (lBufferView ℓ buf).filterMap id = buf := by
  intro buf hbuf
  have htake : buf.take ℓ = buf := List.take_of_length_le hbuf
  simp only [lBufferView, htake, List.filterMap_append]
  rw [filterMap_id_replicate_none, filterMap_id_map_some, List.nil_append]

private lemma takeWhile_ne_nodup_prefix {α : Type} [DecidableEq α] :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), l.Nodup → ∀ (m : ℕ), k < m → m ≤ l.length →
      (l.take m).takeWhile (fun y => decide (y ≠ l[k]'hk)) = l.take k := by
  intro l
  induction l with
  | nil => intro k hk; cases hk
  | cons a l ih =>
    intro k hk hnodup m hm hmle
    rcases List.nodup_cons.mp hnodup with ⟨ha, hnodup'⟩
    cases k with
    | zero =>
      cases m with
      | zero => cases hm
      | succ m' => simp [List.take_succ_cons]
    | succ k' =>
      cases m with
      | zero => cases hm
      | succ m' =>
        have hk' : k' < l.length := Nat.lt_of_succ_lt_succ hk
        have hne : a ≠ l[k']'hk' := fun heq => ha (heq ▸ List.getElem_mem hk')
        simp only [List.take_succ_cons, List.getElem_cons_succ, List.takeWhile, decide_eq_true hne]
        congr 1
        exact ih k' hk' hnodup' m' (Nat.lt_of_succ_lt_succ hm) (Nat.le_of_succ_le_succ hmle)

/-- Inductive invariant proving linearizability of `Lemma 6.1`'s `ℓ`-buffer history
simulation across concurrent `get-history` and `append` operations by at most `ℓ` writers. -/
structure HistLogInv (ℓ : ℕ) {Val : Type} (buf : List (HistBufEntry ℓ Val))
    (log : List (HistBufEntry ℓ Val)) (pending : Fin ℓ → Option (List (HistTaggedVal ℓ Val))) :
    Prop where
  -- Physical `ℓ`-buffer holds the last `min log.length ℓ` written pairs.
  buf_eq : buf = log.drop (log.length - ℓ)
  -- No tagged entry appears twice in the logical write log.
  nodup_hist : (log.map Prod.snd).Nodup
  -- Each logged entry carries a valid prefix of the logical history at its write index.
  prefix_h : ∀ i (hi : i < log.length),
    log[i].1.length ≤ i ∧ log[i].1 = (log.map Prod.snd).take log[i].1.length
  -- Writer `w` performing entry `i` took no intervening writes between its read and `i`.
  no_reentry : ∀ i (hi : i < log.length) j (hj : j < log.length),
    log[i].1.length ≤ j → j < i → log[j].2.writer ≠ log[i].2.writer
  -- Any in-flight writer holding cached history `h` has performed no write since `h` was read.
  pending_ok : ∀ w h, pending w = some h →
    h.length ≤ log.length ∧ h = (log.map Prod.snd).take h.length ∧
    ∀ j (hj : j < log.length), h.length ≤ j → log[j].2.writer ≠ w

/-- Initial empty configuration satisfies `HistLogInv`. -/
lemma histLogInv_init (ℓ : ℕ) {Val : Type} :
    HistLogInv ℓ (Val := Val) [] [] (fun _ => none) where
  buf_eq := by simp
  nodup_hist := List.nodup_nil
  prefix_h := fun _ hi => by cases hi
  no_reentry := fun _ hi => by cases hi
  pending_ok := fun _ _ h => by cases h

/-- **Lemma 6.1 (History Decoding):** Under `HistLogInv`, `decodeHistory` on `lBufferView ℓ buf`
recovers the exact ordered sequence `log.map Prod.snd` of all appended entries. -/
theorem lemma61_decodeHistory_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Val : Type} [DecidableEq Val]
    {buf log : List (HistBufEntry ℓ Val)}
    {pending : Fin ℓ → Option (List (HistTaggedVal ℓ Val))}
    (hInv : HistLogInv ℓ buf log pending) :
    decodeHistory ℓ (lBufferView ℓ buf) = log.map Prod.snd := by
  have hlen_buf : buf.length ≤ ℓ := by rw [hInv.buf_eq, List.length_drop]; omega
  have hfm : (lBufferView ℓ buf).filterMap id = buf := filterMap_id_lBufferView ℓ buf hlen_buf
  unfold decodeHistory
  rw [hfm]
  cases hbuf_eq : buf with
  | nil =>
    have hlog0 : log.length = 0 := by
      have := hInv.buf_eq
      rw [hbuf_eq] at this
      have hlen := congrArg List.length this.symm
      rw [List.length_drop, List.length_nil] at hlen
      omega
    have hlog_nil : log = [] := List.eq_nil_of_length_eq_zero hlog0
    subst hlog_nil; rfl
  | cons e₀ rest =>
    by_cases hlt : (e₀ :: rest).length < ℓ
    · have hlen_le : log.length < ℓ := by
        have hlen := congrArg List.length hInv.buf_eq
        rw [hbuf_eq, List.length_drop] at hlen
        omega
      have hsub0 : log.length - ℓ = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlen_le)
      have hbeq : e₀ :: rest = log := by
        rw [← hbuf_eq, hInv.buf_eq, hsub0, List.drop_zero]
      simp only [hlt, ↓reduceIte]
      rw [hbeq]
    · have hℓ_le : ℓ ≤ log.length := by
        have hlen := congrArg List.length hInv.buf_eq
        rw [hbuf_eq, List.length_drop] at hlen
        omega
      let i₀ := log.length - ℓ
      have hi₀_lt : i₀ < log.length := by omega
      have hbuf_drop : e₀ :: rest = log.drop i₀ := hbuf_eq ▸ hInv.buf_eq
      have he₀_eq : e₀ = log[i₀]'hi₀_lt := by
        have hdrop := List.drop_eq_getElem_cons hi₀_lt
        rw [← hbuf_drop] at hdrop
        exact (List.cons.inj hdrop).1
      have hmap_buf : (e₀ :: rest).map Prod.snd = (log.map Prod.snd).drop i₀ := by
        rw [hbuf_drop, List.map_drop]
      simp only [hlt, ↓reduceIte]
      obtain ⟨⟨e_m, he_m_mem, hlongest_eq⟩, hlongest_max⟩ :=
        longestHistEntry_spec (e₀ :: rest) (by simp)
      have he_m_drop : e_m ∈ log.drop i₀ := hbuf_drop ▸ he_m_mem
      obtain ⟨idx, hidx_lt, he_m_idx⟩ := List.mem_iff_getElem.mp he_m_drop
      rw [List.length_drop] at hidx_lt
      have hm_lt : i₀ + idx < log.length := by omega
      have hm_eq : e_m = log[i₀ + idx]'hm_lt := by
        rw [← he_m_idx, List.getElem_drop]
      let h := longestHistEntry (e₀ :: rest)
      have h_eq_m : h = log[i₀ + idx].1 := by dsimp [h]; rw [hlongest_eq, hm_eq]
      obtain ⟨hm_le, hm_pref⟩ := hInv.prefix_h (i₀ + idx) hm_lt
      have h_pref : h = (log.map Prod.snd).take h.length := by
        rw [h_eq_m]; exact hm_pref
      have hh_lt_log : h.length < log.length := by rw [h_eq_m]; omega
      have h_max_drop : ∀ j (hj_lo : i₀ ≤ j) (hj_hi : j < log.length), log[j].1.length ≤ h.length := by
        intro j hj_lo hj_hi
        have hj_mem : log[j]'hj_hi ∈ e₀ :: rest := by
          rw [hbuf_drop]
          have hsub : j - i₀ < (log.drop i₀).length := by rw [List.length_drop]; omega
          have hget : (log.drop i₀)[j - i₀]'hsub = log[j]'hj_hi := by
            rw [List.getElem_drop]; congr 1; omega
          exact hget ▸ List.getElem_mem hsub
        exact hlongest_max _ hj_mem
      by_cases hi₀_h : i₀ < h.length
      · have hx₁_eq : e₀.2 = (log.map Prod.snd)[i₀]'(by simp; exact hi₀_lt) := by
          rw [he₀_eq]; simp
        have hlt_take : i₀ < ((log.map Prod.snd).take h.length).length := by
          rw [List.length_take, List.length_map]; omega
        have hget : ((log.map Prod.snd).take h.length)[i₀]'hlt_take =
            (log.map Prod.snd)[i₀]'(by simp; exact hi₀_lt) := List.getElem_take
        have hx₁_mem : e₀.2 ∈ h := by
          rw [h_pref, hx₁_eq]
          exact hget ▸ List.getElem_mem hlt_take
        have hx₁_mem' : e₀.2 ∈ longestHistEntry (e₀ :: rest) := hx₁_mem
        change (if e₀.2 ∈ longestHistEntry (e₀ :: rest) then _ else _) = _
        split_ifs
        change h.takeWhile (fun y => decide (y ≠ e₀.2)) ++ (e₀ :: rest).map Prod.snd = log.map Prod.snd
        rw [h_pref, hx₁_eq]
        have htw := takeWhile_ne_nodup_prefix (log.map Prod.snd) i₀
          (by simp; exact hi₀_lt) hInv.nodup_hist h.length hi₀_h (by simp; omega)
        change ((log.map Prod.snd).take h.length).takeWhile
            (fun y => decide (y ≠ (log.map Prod.snd)[i₀]'(by simp; exact hi₀_lt))) ++
            (e₀ :: rest).map Prod.snd = log.map Prod.snd
        rw [htw, hmap_buf, List.take_append_drop]
      · have hh_le_i₀ : h.length ≤ i₀ := Nat.le_of_not_lt hi₀_h
        have hx₁_not_mem : e₀.2 ∉ h := by
          intro hx₁_in
          rw [h_pref] at hx₁_in
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hx₁_in
          have hj_lt_take : j < ((log.map Prod.snd).take h.length).length := hj_lt
          rw [List.length_take, List.length_map] at hj_lt
          have hj_log : j < (log.map Prod.snd).length := by simp; omega
          have hi₀_log : i₀ < (log.map Prod.snd).length := by simp; exact hi₀_lt
          have heq_elem : (log.map Prod.snd)[j]'hj_log = (log.map Prod.snd)[i₀]'hi₀_log := by
            have hgt : ((log.map Prod.snd).take h.length)[j]'hj_lt_take =
                (log.map Prod.snd)[j]'hj_log := List.getElem_take
            rw [← hgt, hj_eq, he₀_eq]; simp
          have hji := List.Nodup.getElem_inj_iff hInv.nodup_hist |>.mp heq_elem
          omega
        have hh_eq_i₀ : h.length = i₀ := by
          by_contra hne
          have hh_lt_i₀ : h.length < i₀ := Nat.lt_of_le_of_ne hh_le_i₀ hne
          let fn : Fin ℓ → Fin ℓ := fun k =>
            (log[i₀ + k.val]'(by omega)).2.writer
          have hfn_inj : Function.Injective fn := by
            intro k₁ k₂ hkeq
            by_contra hkne
            have hk_lt : k₁.val < k₂.val ∨ k₂.val < k₁.val := by
              have hne_val : k₁.val ≠ k₂.val := fun h => hkne (Fin.ext h)
              omega
            rcases hk_lt with h12 | h21
            · have hlen2 : log[i₀ + k₂.val].1.length ≤ h.length :=
                h_max_drop (i₀ + k₂.val) (by omega) (by omega)
              exact hInv.no_reentry (i₀ + k₂.val) (by omega) (i₀ + k₁.val) (by omega)
                (by omega) (by omega) hkeq
            · have hlen1 : log[i₀ + k₁.val].1.length ≤ h.length :=
                h_max_drop (i₀ + k₁.val) (by omega) (by omega)
              exact hInv.no_reentry (i₀ + k₁.val) (by omega) (i₀ + k₂.val) (by omega)
                (by omega) (by omega) hkeq.symm
          have hfn_surj : Function.Surjective fn := Finite.injective_iff_surjective.mp hfn_inj
          obtain ⟨k, hk⟩ := hfn_surj ((log[h.length]'(by omega)).2.writer)
          have hlen_k : log[i₀ + k.val].1.length ≤ h.length :=
            h_max_drop (i₀ + k.val) (by omega) (by omega)
          exact hInv.no_reentry (i₀ + k.val) (by omega) h.length (by omega)
            hlen_k (by omega) hk.symm
        have hx₁_not_mem' : e₀.2 ∉ longestHistEntry (e₀ :: rest) := hx₁_not_mem
        change (if e₀.2 ∈ longestHistEntry (e₀ :: rest) then _ else _) = _
        split_ifs
        change h ++ (e₀ :: rest).map Prod.snd = log.map Prod.snd
        rw [h_pref, hh_eq_i₀, hmap_buf, List.take_append_drop]

/-- Starting an `append` operation by writer `w` preserves `HistLogInv` and records the exact
linearized history at the read step. -/
lemma histLogInv_startAppend {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Val : Type} [DecidableEq Val]
    {buf log : List (HistBufEntry ℓ Val)}
    {pending : Fin ℓ → Option (List (HistTaggedVal ℓ Val))}
    (hInv : HistLogInv ℓ buf log pending) (w : Fin ℓ) :
    HistLogInv ℓ buf log (Function.update pending w (some (decodeHistory ℓ (lBufferView ℓ buf)))) := by
  have hdec := lemma61_decodeHistory_eq hℓ hInv
  refine ⟨hInv.buf_eq, hInv.nodup_hist, hInv.prefix_h, hInv.no_reentry, fun w' h' hw' => ?_⟩
  by_cases hww : w' = w
  · subst hww; simp only [Function.update_self, Option.some.injEq] at hw'
    rw [← hw', hdec, List.length_map]
    exact ⟨le_rfl, by simp, fun j hj hle => False.elim (by omega)⟩
  · rw [Function.update_of_ne hww] at hw'
    exact hInv.pending_ok w' h' hw'

private lemma drop_append_drop_eq {α : Type*} (ℓ : ℕ) (A B : List α) :
    (A.drop (A.length - ℓ) ++ B).drop ((A.drop (A.length - ℓ)).length + B.length - ℓ) =
      (A ++ B).drop ((A ++ B).length - ℓ) := by
  rw [List.drop_append, List.drop_append, List.drop_drop, List.length_drop, List.length_append]
  by_cases hB : ℓ ≤ B.length
  · rw [List.drop_eq_nil_of_le
        (by omega : A.length ≤ A.length - ℓ + (A.length - (A.length - ℓ) + B.length - ℓ)),
      List.drop_eq_nil_of_le (by omega : A.length ≤ A.length + B.length - ℓ),
      List.nil_append, List.nil_append]
    congr 1; omega
  · rw [show A.length - (A.length - ℓ) + B.length - ℓ - (A.length - (A.length - ℓ)) = 0 by omega,
      show A.length + B.length - ℓ - A.length = 0 by omega, List.drop_zero]
    congr 2; omega

/-- Completing an `append` operation by writer `w` with fresh tagged value `x` (`x.writer = w`)
preserves `HistLogInv` and linearizes `x` at the end of `log`. -/
lemma histLogInv_finishAppend {ℓ : ℕ} {Val : Type} [DecidableEq Val]
    {buf log : List (HistBufEntry ℓ Val)}
    {pending : Fin ℓ → Option (List (HistTaggedVal ℓ Val))}
    (hInv : HistLogInv ℓ buf log pending) (w : Fin ℓ) (h : List (HistTaggedVal ℓ Val))
    (hpw : pending w = some h) (x : HistTaggedVal ℓ Val) (hxw : x.writer = w)
    (hfresh : x ∉ log.map Prod.snd) :
    HistLogInv ℓ (lBufferPush ℓ buf (h, x)) (log ++ [(h, x)]) (Function.update pending w none) := by
  obtain ⟨hh_le, hh_pref, hh_nore⟩ := hInv.pending_ok w h hpw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold lBufferPush
    rw [hInv.buf_eq]
    simpa [List.length_append] using drop_append_drop_eq ℓ log [(h, x)]
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hInv.nodup_hist, List.nodup_singleton _, fun a ha b hb heq => by
      rw [List.mem_singleton.mp hb] at heq; subst heq; exact hfresh ha⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < log.length
    · rw [List.getElem_append_left hilt]
      obtain ⟨hle, hpref⟩ := hInv.prefix_h i hilt
      refine ⟨hle, ?_⟩
      conv_lhs => rw [hpref]
      rw [List.map_append, List.take_append_of_le_length (by simp only [List.length_map]; omega)]
    · have hieq : i = log.length := by omega
      subst hieq
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨hh_le, ?_⟩
      conv_lhs => rw [hh_pref]
      rw [List.map_append, List.take_append_of_le_length (by simp only [List.length_map]; omega)]
  · intro i hi j hj hle hji
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hilt : i < log.length
    · have hjlt : j < log.length := by omega
      rw [List.getElem_append_left hilt] at hle
      rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
      exact hInv.no_reentry i hilt j hjlt hle hji
    · have hieq : i = log.length := by omega
      subst hieq
      have hjlt : j < log.length := by omega
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left hjlt] at hle ⊢
      rw [hxw]
      exact hh_nore j hjlt hle
  · intro w' h' hw'
    by_cases hww : w' = w
    · subst hww; simp [Function.update_self] at hw'
    · rw [Function.update_of_ne hww] at hw'
      obtain ⟨h'le, h'pref, h'nore⟩ := hInv.pending_ok w' h' hw'
      refine ⟨by simp; omega, ?_, fun j hj hle => ?_⟩
      · rw [List.map_append, List.take_append_of_le_length (by simp; omega)]; exact h'pref
      · rw [List.length_append, List.length_singleton] at hj
        by_cases hjlt : j < log.length
        · rw [List.getElem_append_left hjlt]; exact h'nore j hjlt hle
        · have hjeq : j = log.length := by omega
          subst hjeq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          simpa [hxw] using Ne.symm hww

/-- Read single-writer register `i : Fin ℓ` from a decoded history (`Lemma 6.2`): returns the
payload of the most recent entry written by `i`, if any. -/
def readRegFromHistory {ℓ : ℕ} {Val : Type} (h : List (HistTaggedVal ℓ Val)) (i : Fin ℓ) :
    Option Val :=
  ((h.filter (fun tv => decide (tv.writer = i))).getLast?).map HistTaggedVal.val

/-- **Lemma 6.2 (SWMR Register Simulation):** Appending a value `x` written by `i : Fin ℓ` updates
register `i` to `some x.val` while leaving every distinct register `j ≠ i` unchanged. -/
theorem lemma62_swmr_registers_linearizable {ℓ : ℕ} {Val : Type}
    (h : List (HistTaggedVal ℓ Val)) (x : HistTaggedVal ℓ Val) :
    readRegFromHistory (h ++ [x]) x.writer = some x.val ∧
    ∀ j : Fin ℓ, j ≠ x.writer →
      readRegFromHistory (h ++ [x]) j = readRegFromHistory h j := by
  refine ⟨?_, fun j hj => ?_⟩
  · unfold readRegFromHistory
    rw [List.filter_append]
    simp
  · unfold readRegFromHistory
    rw [List.filter_append]
    have hne : decide (x.writer = j) = false := decide_eq_false hj.symm
    simp [hne]

private lemma local_div_lt_ceilDiv {i n d : ℕ} (hi : i < n) (hd : 1 ≤ d) :
    i / d < ceilDiv n d := by
  have hle := le_mul_ceilDiv n hd
  have hmul : d * (i / d) ≤ i := Nat.mul_div_le i d
  by_contra hge
  have : ceilDiv n d ≤ i / d := Nat.le_of_not_lt hge
  nlinarith

/-- Buffer index `p / ℓ` in `[0, ceilDiv n ℓ)` assigned to process `p : Fin n`. -/
def bufIdx (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Fin n) : Fin (ceilDiv n ℓ) :=
  ⟨p.val / ℓ, local_div_lt_ceilDiv p.isLt hℓ⟩

/-- Writer slot `p % ℓ` in `[0, ℓ)` assigned to process `p : Fin n` within its buffer. -/
def slotIdx {n : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Fin n) : Fin ℓ :=
  ⟨p.val % ℓ, Nat.mod_lt p.val hℓ⟩

private lemma buf_slot_injective {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p q : Fin n}
    (hb : bufIdx n ℓ hℓ p = bufIdx n ℓ hℓ q) (hs : slotIdx ℓ hℓ p = slotIdx ℓ hℓ q) :
    p = q := by
  apply Fin.ext
  have hb' : p.val / ℓ = q.val / ℓ := congrArg Fin.val hb
  have hs' : p.val % ℓ = q.val % ℓ := congrArg Fin.val hs
  have hp := Nat.div_add_mod p.val ℓ
  have hq := Nat.div_add_mod q.val ℓ
  rw [hb', hs'] at hp
  omega

/-- Local execution stage of the `⌈n / ℓ⌉`-buffer `m`-valued consensus protocol (`Theorem 6.3`). -/
inductive LBufStage (n ℓ m : ℕ) where
  | writeRead (target : Fin m)
  | writeWrite (target : Fin m) (h : List (HistTaggedVal ℓ (Fin m → ℕ)))
  | collect1 (idx : ℕ) (snap1 : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
  | collect2 (idx : ℕ) (snap1 : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
  | done (out : Fin m)

/-- Full local state of a process in the `Theorem 6.3` consensus algorithm. -/
structure LBufState (n ℓ m : ℕ) where
  -- Locally committed component increment counts written to process `p`'s SWMR register.
  counts : Fin m → ℕ
  -- Monotonically increasing write sequence number for ABA-free buffer appends.
  seq : ℕ
  -- Current stage of the append / double-collect / racing-counter loop.
  stage : LBufStage n ℓ m

/-- Sum the latest committed counts across all `n` simulated SWMR registers from a snapshot of
all `⌈n / ℓ⌉` buffers. -/
def decodeLBufCounts (n ℓ m : ℕ) (hℓ : 1 ≤ ℓ)
    (snap : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ)))) : Fin m → ℕ :=
  let hists : Fin (ceilDiv n ℓ) → List (HistTaggedVal ℓ (Fin m → ℕ)) :=
    fun b => decodeHistory ℓ (snap b)
  fun v => ∑ q : Fin n,
    ((readRegFromHistory (hists (bufIdx n ℓ hℓ q)) (slotIdx ℓ hℓ q)).getD (fun _ => 0)) v

/-- Scan rule for `m`-valued racing counters (`Theorem 6.3`): decides `v` if `f v ≥ f v' + n + 1`
for every `v' ≠ v`; otherwise selects an argmax component `v*` to increment next. -/
def lbufScanRule (n ℓ m : ℕ) (hm : 1 ≤ m)
    (f : Fin m → ℕ) : LBufStage n ℓ m :=
  let win? := (List.finRange m).find? (fun v =>
    (List.finRange m).all (fun v' => decide (v' = v) || decide (f v' + n + 1 ≤ f v)))
  match win? with
  | some v => .done v
  | none =>
    let best := (List.finRange m).foldl
      (fun cur v => if f cur < f v then v else cur) ⟨0, hm⟩
    .writeRead best

private lemma lbufScanRule_done_implies (n ℓ m : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ) (v : Fin m)
    (hd : lbufScanRule n ℓ m hm f = .done v) :
    ∀ v' : Fin m, v' ≠ v → f v' + n + 1 ≤ f v := by
  dsimp only [lbufScanRule] at hd
  split at hd
  · next w hfind =>
    cases hd
    have hall := List.find?_some hfind
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hall
    intro v' hv'
    exact (hall v' (List.mem_finRange v')).resolve_left hv'
  · cases hd

private lemma lbufScanRule_exists_done_of_lead (n ℓ m : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ)
    {v : Fin m} (hlead : ∀ v' : Fin m, v' ≠ v → f v' + n + 1 ≤ f v) :
    ∃ w : Fin m, lbufScanRule n ℓ m hm f = .done w := by
  dsimp only [lbufScanRule]
  have hpred : (List.finRange m).all (fun v' => decide (v' = v) || decide (f v' + n + 1 ≤ f v)) =
      true := by
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro v' _
    by_cases hv' : v' = v
    · exact Or.inl hv'
    · exact Or.inr (hlead v' hv')
  have hne : ((List.finRange m).find? (fun w =>
      (List.finRange m).all (fun v' => decide (v' = w) || decide (f v' + n + 1 ≤ f w)))).isSome =
      true := by
    rw [List.find?_isSome]
    exact ⟨v, List.mem_finRange v, hpred⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hne
  exact ⟨w, by rw [hw]⟩

private lemma foldl_argmax_le {m : ℕ} (f : Fin m → ℕ) :
    ∀ (l : List (Fin m)) (acc : Fin m),
      f acc ≤ f (l.foldl (fun cur v => if f cur < f v then v else cur) acc) ∧
      ∀ u ∈ l, f u ≤ f (l.foldl (fun cur v => if f cur < f v then v else cur) acc)
  | [], acc => ⟨le_rfl, fun _ hu => by cases hu⟩
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    have hih := foldl_argmax_le f xs (if f acc < f x then x else acc)
    refine ⟨le_trans (by split_ifs <;> omega) hih.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | huxs
    · exact le_trans (by split_ifs <;> omega) hih.1
    · exact hih.2 u huxs

private lemma lbufScanRule_writeRead_argmax (n ℓ m : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ)
    (best : Fin m) (hw : lbufScanRule n ℓ m hm f = .writeRead best) :
    ∀ u : Fin m, f u ≤ f best := by
  dsimp only [lbufScanRule] at hw
  split at hw
  · cases hw
  · cases hw
    exact fun u => (foldl_argmax_le f (List.finRange m) ⟨0, hm⟩).2 u (List.mem_finRange u)

/-- Decision readout for `LBufState n ℓ m`. -/
def lbufDecided {n ℓ m : ℕ} (s : LBufState n ℓ m) : Option (Fin m) :=
  match s.stage with
  | .done out => some out
  | _ => none

/-- **`Theorem 6.3` Protocol:** Obstruction-free `m`-valued consensus among `n` processes using
`ceilDiv n ℓ` `ℓ`-buffers (`1 ≤ n`, `1 ≤ ℓ`, `1 ≤ m`). -/
def lBufferConsensusAlgo (n ℓ m : ℕ) (_hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    DetAlgo n (ceilDiv n ℓ)
      (fun _ => lBufferObjSpec ℓ (HistBufEntry ℓ (Fin m → ℕ))) (Fin m) (Fin m) where
  State := LBufState n ℓ m
  initState := fun _ inp => ⟨fun _ => 0, 0, .writeRead inp⟩
  decided := lbufDecided
  nextAct := fun p s =>
    match s.stage with
    | .writeRead _ => some ⟨bufIdx n ℓ hℓ p, .read⟩
    | .writeWrite target h =>
      let counts' := Function.update s.counts target (s.counts target + 1)
      let tv : HistTaggedVal ℓ (Fin m → ℕ) := ⟨slotIdx ℓ hℓ p, s.seq + 1, counts'⟩
      some ⟨bufIdx n ℓ hℓ p, .write (h, tv)⟩
    | .collect1 idx _ =>
      if hidx : idx < ceilDiv n ℓ then some ⟨⟨idx, hidx⟩, .read⟩ else none
    | .collect2 idx _ =>
      if hidx : idx < ceilDiv n ℓ then some ⟨⟨idx, hidx⟩, .read⟩ else none
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s o resp =>
    match s.stage with
    | .writeRead target =>
      ⟨s.counts, s.seq, .writeWrite target (decodeHistory ℓ resp)⟩
    | .writeWrite target _ =>
      let counts' := Function.update s.counts target (s.counts target + 1)
      ⟨counts', s.seq + 1, .collect1 0 (fun _ => [])⟩
    | .collect1 idx snap1 =>
      let snap1' := Function.update snap1 o resp
      if idx + 1 < ceilDiv n ℓ then ⟨s.counts, s.seq, .collect1 (idx + 1) snap1'⟩
      else ⟨s.counts, s.seq, .collect2 0 snap1'⟩
    | .collect2 idx snap1 =>
      if resp = snap1 o then
        if idx + 1 < ceilDiv n ℓ then ⟨s.counts, s.seq, .collect2 (idx + 1) snap1⟩
        else ⟨s.counts, s.seq, lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1)⟩
      else ⟨s.counts, s.seq, .collect1 0 (fun _ => [])⟩
    | .done out => ⟨s.counts, s.seq, .done out⟩
  stepLocal_decided_mono := fun _ _ _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    unfold lbufDecided at hv ⊢
    cases hst : s.stage <;> simp [hst] at hv ⊢
    exact hv

private def actualLBufCounts {n ℓ m : ℕ} {hn : 1 ≤ n} {hℓ : 1 ≤ ℓ} {hm : 1 ≤ m}
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (v : Fin m) : ℕ :=
  ∑ q : Fin n, (C.procState q).counts v

private def lbufPendingOf (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm))
    (b : Fin (ceilDiv n ℓ)) (w : Fin ℓ) : Option (List (HistTaggedVal ℓ (Fin m → ℕ))) :=
  ((List.finRange n).find? (fun p =>
      decide (bufIdx n ℓ hℓ p = b) && decide (slotIdx ℓ hℓ p = w))).bind fun p =>
    match (C.procState p).stage with
    | .writeWrite _ h => some h
    | _ => none

private lemma finRange_find_unique {α : Type} (l : List α) (P : α → Bool) {p : α}
    (hmem : p ∈ l) (hPp : P p = true) (huniq : ∀ q ∈ l, P q = true → q = p) :
    l.find? P = some p := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    cases hPa : P a with
    | true =>
      have hap : a = p := huniq a List.mem_cons_self hPa
      simp only [List.find?_cons, hPa]
      exact congrArg some hap
    | false =>
      have hmem' : p ∈ l := by
        rcases List.mem_cons.mp hmem with rfl | hp
        · simp [hPp] at hPa
        · exact hp
      simp only [List.find?_cons, hPa]
      exact ih hmem' (fun q hq hPq => huniq q (List.mem_cons_of_mem a hq) hPq)

private lemma lbufPendingOf_apply (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n) :
    lbufPendingOf n ℓ m hn hℓ hm C (bufIdx n ℓ hℓ p) (slotIdx ℓ hℓ p) =
      match (C.procState p).stage with
      | .writeWrite _ h => some h
      | _ => none := by
  unfold lbufPendingOf
  rw [finRange_find_unique (List.finRange n) _ (List.mem_finRange p)
    (by simp) (fun q _ hPq => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPq
      exact buf_slot_injective hℓ hPq.1 hPq.2)]
  rfl

private abbrev LBufLog (n ℓ m : ℕ) :=
  Fin (ceilDiv n ℓ) → List (HistBufEntry ℓ (Fin m → ℕ))

private def lbufStepLog (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m)
    (p : Fin n) : LBufLog n ℓ m :=
  match (C.procState p).stage with
  | .writeWrite target h =>
    let counts' := Function.update (C.procState p).counts target ((C.procState p).counts target + 1)
    let tv : HistTaggedVal ℓ (Fin m → ℕ) := ⟨slotIdx ℓ hℓ p, (C.procState p).seq + 1, counts'⟩
    Function.update logs (bufIdx n ℓ hℓ p) (logs (bufIdx n ℓ hℓ p) ++ [(h, tv)])
  | _ => logs

private def lbufRunPair (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm) × LBufLog n ℓ m :=
  α.foldl (fun st p => ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step st.1 p,
    lbufStepLog n ℓ m hn hℓ hm st.1 st.2 p))
    ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp, fun _ => [])

private lemma lbufRunPair_append (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α β : List (Fin n)) :
    lbufRunPair n ℓ m hn hℓ hm inp (α ++ β) =
      β.foldl (fun st p => ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step st.1 p,
        lbufStepLog n ℓ m hn hℓ hm st.1 st.2 p)) (lbufRunPair n ℓ m hn hℓ hm inp α) := by
  unfold lbufRunPair; rw [List.foldl_append]

private lemma lbufRunPair_fst (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    (lbufRunPair n ℓ m hn hℓ hm inp α).1 =
      (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α p ih =>
    rw [lbufRunPair_append, List.foldl_cons, List.foldl_nil, ih,
      DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]

private lemma lbufRunPair_prefix (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ α.length →
      ∀ b, (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₁)).2 b <+:
           (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₂)).2 b := by
  intro k₁ k₂ h12 h2len b
  have hstep : ∀ (st : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm) × LBufLog n ℓ m) p,
      st.2 b <+: (lbufStepLog n ℓ m hn hℓ hm st.1 st.2 p) b := by
    intro st p
    unfold lbufStepLog
    cases (st.1.procState p).stage with
    | writeWrite target h =>
      dsimp only
      by_cases hb : bufIdx n ℓ hℓ p = b
      · rw [hb, Function.update_self]; exact List.prefix_append _ _
      · rw [Function.update_of_ne (Ne.symm hb)]
    | writeRead _ | collect1 _ _ | collect2 _ _ | done _ => exact List.prefix_refl _
  have hdrop : α.take k₂ = α.take k₁ ++ (α.take k₂).drop k₁ := by
    have htake : α.take k₁ = (α.take k₂).take k₁ := by rw [List.take_take, Nat.min_eq_left h12]
    rw [htake]; exact (List.take_append_drop k₁ (α.take k₂)).symm
  rw [hdrop, lbufRunPair_append]
  have hfold : ∀ (l : List (Fin n)) (init : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm) × LBufLog n ℓ m),
      init.2 b <+:
        (l.foldl (fun st p => ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step st.1 p,
          lbufStepLog n ℓ m hn hℓ hm st.1 st.2 p)) init).2 b := by
    intro l
    induction l with
    | nil => intro init; exact List.prefix_refl _
    | cons q rest ih =>
      intro init
      exact List.IsPrefix.trans (hstep init q)
        (ih ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step init.1 q,
          lbufStepLog n ℓ m hn hℓ hm init.1 init.2 q))
  exact hfold ((α.take k₂).drop k₁) _

private lemma one_le_ceilDiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) (by omega)

private def stagePending {n ℓ m : ℕ} (st : LBufStage n ℓ m) :
    Option (List (HistTaggedVal ℓ (Fin m → ℕ))) :=
  match st with
  | .writeWrite _ h => some h
  | _ => none

private lemma lbufPendingOf_step_update (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n) :
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    (∀ b, b ≠ bufIdx n ℓ hℓ p → lbufPendingOf n ℓ m hn hℓ hm C' b = lbufPendingOf n ℓ m hn hℓ hm C b) ∧
    lbufPendingOf n ℓ m hn hℓ hm C' (bufIdx n ℓ hℓ p) =
      Function.update (lbufPendingOf n ℓ m hn hℓ hm C (bufIdx n ℓ hℓ p)) (slotIdx ℓ hℓ p)
        (stagePending (C'.procState p).stage) := by
  intro C'
  refine ⟨fun b hb => ?_, ?_⟩
  · funext w
    unfold lbufPendingOf
    cases hfind : (List.finRange n).find?
        (fun q => decide (bufIdx n ℓ hℓ q = b) && decide (slotIdx ℓ hℓ q = w)) with
    | none => rfl
    | some q =>
      have hPq := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPq
      have hqp : q ≠ p := fun h => hb (h ▸ hPq.1.symm)
      simp only [Option.bind_some]
      rw [DetAlgo.step_procState_ne _ C p hqp]
  · funext w
    by_cases hw : w = slotIdx ℓ hℓ p
    · subst hw
      rw [lbufPendingOf_apply, Function.update_self]
      rfl
    · rw [Function.update_of_ne hw]
      unfold lbufPendingOf
      cases hfind : (List.finRange n).find? (fun q =>
          decide (bufIdx n ℓ hℓ q = bufIdx n ℓ hℓ p) && decide (slotIdx ℓ hℓ q = w)) with
      | none => rfl
      | some q =>
        have hPq := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPq
        have hqp : q ≠ p := fun h => hw (h ▸ hPq.2.symm)
        simp only [Option.bind_some]
        rw [DetAlgo.step_procState_ne _ C p hqp]

private structure LBufStateInv (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m) : Prop where
  histInv : ∀ b : Fin (ceilDiv n ℓ),
    HistLogInv ℓ (C.objVal b) (logs b) (lbufPendingOf n ℓ m hn hℓ hm C b)
  seq_pos : ∀ p e, e ∈ logs (bufIdx n ℓ hℓ p) → e.2.writer = slotIdx ℓ hℓ p →
    1 ≤ e.2.seq ∧ e.2.seq ≤ (C.procState p).seq
  reg_sync : ∀ p : Fin n,
    readRegFromHistory ((logs (bufIdx n ℓ hℓ p)).map Prod.snd) (slotIdx ℓ hℓ p) =
      if (C.procState p).seq = 0 then none else some (C.procState p).counts
  seq_zero_counts : ∀ p : Fin n, (C.procState p).seq = 0 → (C.procState p).counts = fun _ => 0
  seq_pos_sum : ∀ p : Fin n, 1 ≤ (C.procState p).seq → 1 ≤ ∑ v : Fin m, (C.procState p).counts v
  collect_bounds : ∀ p : Fin n,
    match (C.procState p).stage with
    | .collect1 idx _ => idx < ceilDiv n ℓ
    | .collect2 idx _ => idx < ceilDiv n ℓ
    | _ => True

private lemma lbuf_step_done (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n) (out : Fin m)
    (hst : (C.procState p).stage = .done out) :
    (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p = C := by
  dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided]
  rw [hst]

private lemma lbuf_step_writeRead (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n) (target : Fin m)
    (hst : (C.procState p).stage = .writeRead target) :
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    C'.objVal = C.objVal ∧
    C'.procState p = ⟨(C.procState p).counts, (C.procState p).seq,
      .writeWrite target (decodeHistory ℓ (lBufferView ℓ (C.objVal (bufIdx n ℓ hℓ p))))⟩ := by
  dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided, lBufferObjSpec]
  rw [hst]
  refine ⟨funext fun o => ?_, by simp [Function.update_self]⟩
  dsimp only
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma lbuf_step_writeWrite (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n)
    (target : Fin m) (h : List (HistTaggedVal ℓ (Fin m → ℕ)))
    (hst : (C.procState p).stage = .writeWrite target h) :
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    let counts' := Function.update (C.procState p).counts target ((C.procState p).counts target + 1)
    let tv : HistTaggedVal ℓ (Fin m → ℕ) := ⟨slotIdx ℓ hℓ p, (C.procState p).seq + 1, counts'⟩
    C'.objVal = Function.update C.objVal (bufIdx n ℓ hℓ p)
      (lBufferPush ℓ (C.objVal (bufIdx n ℓ hℓ p)) (h, tv)) ∧
    C'.procState p = ⟨counts', (C.procState p).seq + 1, .collect1 0 (fun _ => [])⟩ := by
  dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided, lBufferObjSpec]
  rw [hst]
  refine ⟨funext fun o => ?_, by simp [Function.update_self]⟩
  dsimp only
  split_ifs with ho
  · subst ho; simp [Function.update_self]
  · simp [Function.update_of_ne ho]

private lemma lbuf_step_collect1 (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n)
    (idx : ℕ) (hidx : idx < ceilDiv n ℓ)
    (snap1 : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
    (hst : (C.procState p).stage = .collect1 idx snap1) :
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    let snap1' := Function.update snap1 ⟨idx, hidx⟩ (lBufferView ℓ (C.objVal ⟨idx, hidx⟩))
    C'.objVal = C.objVal ∧
    C'.procState p = ⟨(C.procState p).counts, (C.procState p).seq,
      if idx + 1 < ceilDiv n ℓ then .collect1 (idx + 1) snap1' else .collect2 0 snap1'⟩ := by
  dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided, lBufferObjSpec]
  rw [hst]
  simp only [hidx, ↓reduceDIte]
  refine ⟨funext fun o => ?_, ?_⟩
  · split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [Function.update_self]
    split_ifs <;> rfl

private lemma lbuf_step_collect2 (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n)
    (idx : ℕ) (hidx : idx < ceilDiv n ℓ)
    (snap1 : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
    (hst : (C.procState p).stage = .collect2 idx snap1) :
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    C'.objVal = C.objVal ∧
    C'.procState p = ⟨(C.procState p).counts, (C.procState p).seq,
      if lBufferView ℓ (C.objVal ⟨idx, hidx⟩) = snap1 ⟨idx, hidx⟩ then
        if idx + 1 < ceilDiv n ℓ then .collect2 (idx + 1) snap1
        else lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1)
      else .collect1 0 (fun _ => [])⟩ := by
  dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided, lBufferObjSpec]
  rw [hst]
  simp only [hidx, ↓reduceDIte]
  refine ⟨funext fun o => ?_, ?_⟩
  · split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [Function.update_self]
    split_ifs <;> rfl

private lemma lbufStateInv_init (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) :
    LBufStateInv n ℓ m hn hℓ hm ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp)
      (fun _ => []) := by
  refine ⟨fun b => ?_, (fun p e he _ => by cases he), fun p => ?_, fun _ _ => rfl,
    fun p h => by simp [DetAlgo.initConfig, lBufferConsensusAlgo] at h,
    fun p => by simp [DetAlgo.initConfig, lBufferConsensusAlgo]⟩
  · have hpend : lbufPendingOf n ℓ m hn hℓ hm
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) b = fun _ => none := by
      funext w
      unfold lbufPendingOf
      cases ((List.finRange n).find? (fun q =>
          decide (bufIdx n ℓ hℓ q = b) && decide (slotIdx ℓ hℓ q = w))) with
      | none => rfl
      | some q => simp [DetAlgo.initConfig, lBufferConsensusAlgo]
    rw [hpend]
    simpa [DetAlgo.initConfig, lBufferConsensusAlgo, lBufferObjSpec] using
      (histLogInv_init (ℓ := ℓ) (Val := Fin m → ℕ))
  · simp [DetAlgo.initConfig, lBufferConsensusAlgo, readRegFromHistory]

private lemma lbufScanRule_pending_bounds (n ℓ m : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ) :
    stagePending (lbufScanRule n ℓ m hm f) = none ∧
    match lbufScanRule n ℓ m hm f with
    | .collect1 idx _ => idx < ceilDiv n ℓ
    | .collect2 idx _ => idx < ceilDiv n ℓ
    | _ => True := by
  dsimp only [lbufScanRule]
  cases ((List.finRange m).find? (fun v =>
      (List.finRange m).all (fun v' => decide (v' = v) || decide (f v' + n + 1 ≤ f v)))) <;>
    simp [stagePending]

private lemma lbufStateInv_preserve_local (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C C' : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m)
    (hInv : LBufStateInv n ℓ m hn hℓ hm C logs) (p : Fin n)
    (hobj : C'.objVal = C.objVal)
    (hproc_ne : ∀ q, q ≠ p → C'.procState q = C.procState q)
    (hcounts : (C'.procState p).counts = (C.procState p).counts)
    (hseq : (C'.procState p).seq = (C.procState p).seq)
    (hpend : stagePending (C'.procState p).stage = stagePending (C.procState p).stage)
    (hbounds : match (C'.procState p).stage with
      | .collect1 idx _ => idx < ceilDiv n ℓ
      | .collect2 idx _ => idx < ceilDiv n ℓ
      | _ => True) :
    LBufStateInv n ℓ m hn hℓ hm C' logs := by
  have hpend_eq : lbufPendingOf n ℓ m hn hℓ hm C' = lbufPendingOf n ℓ m hn hℓ hm C := by
    funext b w
    unfold lbufPendingOf
    cases ((List.finRange n).find? (fun q =>
        decide (bufIdx n ℓ hℓ q = b) && decide (slotIdx ℓ hℓ q = w))) with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      by_cases hqp : q = p
      · subst hqp; exact hpend
      · rw [hproc_ne q hqp]
  refine ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobj, hpend_eq]; exact hInv.histInv b
  · intro q e he hqw
    by_cases hqp : q = p
    · subst hqp; rw [hseq]; exact hInv.seq_pos q e he hqw
    · rw [hproc_ne q hqp]; exact hInv.seq_pos q e he hqw
  · intro q
    by_cases hqp : q = p
    · subst hqp; rw [hcounts, hseq]; exact hInv.reg_sync q
    · rw [hproc_ne q hqp]; exact hInv.reg_sync q
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; rw [hcounts]; rw [hseq] at hq; exact hInv.seq_zero_counts q hq
    · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_zero_counts q hq
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; rw [hcounts]; rw [hseq] at hq; exact hInv.seq_pos_sum q hq
    · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_pos_sum q hq
  · intro q
    by_cases hqp : q = p
    · subst hqp; exact hbounds
    · rw [hproc_ne q hqp]; exact hInv.collect_bounds q

private lemma lbufStateInv_step (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m)
    (hInv : LBufStateInv n ℓ m hn hℓ hm C logs) (p : Fin n) :
    LBufStateInv n ℓ m hn hℓ hm ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p)
      (lbufStepLog n ℓ m hn hℓ hm C logs p) := by
  have hm1 : 1 ≤ ceilDiv n ℓ := one_le_ceilDiv hn hℓ
  obtain ⟨hp_ne, hp_eq⟩ := lbufPendingOf_step_update n ℓ m hn hℓ hm C p
  let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
  have hproc_ne : ∀ q, q ≠ p → C'.procState q = C.procState q :=
    fun q hqp => DetAlgo.step_procState_ne _ C p hqp
  cases hst : (C.procState p).stage with
  | done out =>
    have hstep_eq : C' = C := lbuf_step_done n ℓ m hn hℓ hm C p out hst
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
      unfold lbufStepLog; rw [hst]
    change LBufStateInv n ℓ m hn hℓ hm C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    rw [hstep_eq, hlog_eq]; exact hInv
  | writeRead target =>
    obtain ⟨hobj, hp⟩ := lbuf_step_writeRead n ℓ m hn hℓ hm C p target hst
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
      unfold lbufStepLog; rw [hst]
    have hsp : stagePending (C'.procState p).stage =
        some (decodeHistory ℓ (lBufferView ℓ (C.objVal (bufIdx n ℓ hℓ p)))) := by
      rw [hp]; rfl
    change LBufStateInv n ℓ m hn hℓ hm C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    rw [hlog_eq]
    refine ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hb : b = bufIdx n ℓ hℓ p
      · subst hb
        rw [hp_eq, hsp, hobj]
        exact histLogInv_startAppend hℓ (hInv.histInv (bufIdx n ℓ hℓ p)) (slotIdx ℓ hℓ p)
      · rw [hp_ne b hb, hobj]
        exact hInv.histInv b
    · intro q e he hqw
      by_cases hqp : q = p
      · subst hqp; rw [hp]; exact hInv.seq_pos q e he hqw
      · rw [hproc_ne q hqp]; exact hInv.seq_pos q e he hqw
    · intro q
      by_cases hqp : q = p
      · subst hqp; rw [hp]; exact hInv.reg_sync q
      · rw [hproc_ne q hqp]; exact hInv.reg_sync q
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hq ⊢; exact hInv.seq_zero_counts q hq
      · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_zero_counts q hq
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hq ⊢; exact hInv.seq_pos_sum q hq
      · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_pos_sum q hq
    · intro q
      by_cases hqp : q = p
      · subst hqp; rw [hp]; trivial
      · rw [hproc_ne q hqp]; exact hInv.collect_bounds q
  | writeWrite target h =>
    obtain ⟨hobj, hp⟩ := lbuf_step_writeWrite n ℓ m hn hℓ hm C p target h hst
    let counts' := Function.update (C.procState p).counts target ((C.procState p).counts target + 1)
    let tv : HistTaggedVal ℓ (Fin m → ℕ) := ⟨slotIdx ℓ hℓ p, (C.procState p).seq + 1, counts'⟩
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p =
        Function.update logs (bufIdx n ℓ hℓ p) (logs (bufIdx n ℓ hℓ p) ++ [(h, tv)]) := by
      unfold lbufStepLog; rw [hst]
    have hsp : stagePending (C'.procState p).stage = none := by rw [hp]; rfl
    have hpend_p : lbufPendingOf n ℓ m hn hℓ hm C (bufIdx n ℓ hℓ p) (slotIdx ℓ hℓ p) = some h := by
      rw [lbufPendingOf_apply, hst]
    have hfresh : tv ∉ (logs (bufIdx n ℓ hℓ p)).map Prod.snd := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, hetv⟩
      have hseq := (hInv.seq_pos p e he (by simp [hetv, tv])).2
      have hseq_eq : e.2.seq = (C.procState p).seq + 1 := by simp [hetv, tv]
      omega
    change LBufStateInv n ℓ m hn hℓ hm C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    rw [hlog_eq]
    refine ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hb : b = bufIdx n ℓ hℓ p
      · subst hb
        rw [hp_eq, hsp, Function.update_self, hobj, Function.update_self]
        exact histLogInv_finishAppend (hInv.histInv (bufIdx n ℓ hℓ p)) (slotIdx ℓ hℓ p) h
          hpend_p tv rfl hfresh
      · rw [hp_ne b hb, Function.update_of_ne hb, hobj, Function.update_of_ne hb]
        exact hInv.histInv b
    · intro q e he hqw
      by_cases hb : bufIdx n ℓ hℓ q = bufIdx n ℓ hℓ p
      · rw [hb, Function.update_self, List.mem_append, List.mem_singleton] at he
        by_cases hqp : q = p
        · subst hqp
          rw [hp]; dsimp only
          rcases he with he | rfl
          · have h1 := hInv.seq_pos q e he hqw; omega
          · simp [tv]
        · rw [hproc_ne q hqp]
          rcases he with he | rfl
          · exact hInv.seq_pos q e (hb ▸ he) hqw
          · exfalso; exact hqp (buf_slot_injective hℓ hb hqw.symm)
      · rw [Function.update_of_ne hb] at he
        have hqp : q ≠ p := fun h => hb (h ▸ rfl)
        rw [hproc_ne q hqp]
        exact hInv.seq_pos q e he hqw
    · intro q
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self, List.map_append, List.map_singleton, hp]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact (lemma62_swmr_registers_linearizable _ tv).1
      · rw [hproc_ne q hqp]
        by_cases hb : bufIdx n ℓ hℓ q = bufIdx n ℓ hℓ p
        · rw [hb, Function.update_self, List.map_append, List.map_singleton]
          have hsw : slotIdx ℓ hℓ q ≠ slotIdx ℓ hℓ p := fun h =>
            hqp (buf_slot_injective hℓ hb h)
          rw [(lemma62_swmr_registers_linearizable _ tv).2 (slotIdx ℓ hℓ q) hsw]
          exact hb ▸ hInv.reg_sync q
        · rw [Function.update_of_ne hb]; exact hInv.reg_sync q
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; rw [hp] at hq; simp at hq
      · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_zero_counts q hq
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; rw [hp]; dsimp only
        calc
          1 ≤ counts' target := by simp [counts']
          _ ≤ ∑ v : Fin m, counts' v :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ target)
      · rw [hproc_ne q hqp] at hq ⊢; exact hInv.seq_pos_sum q hq
    · intro q
      by_cases hqp : q = p
      · subst hqp; rw [hp]; exact hm1
      · rw [hproc_ne q hqp]; exact hInv.collect_bounds q
  | collect1 idx snap1 =>
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
      unfold lbufStepLog; rw [hst]
    have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds p
    obtain ⟨hobj, hp⟩ := lbuf_step_collect1 n ℓ m hn hℓ hm C p idx hidx snap1 hst
    change LBufStateInv n ℓ m hn hℓ hm C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    rw [hlog_eq]
    refine lbufStateInv_preserve_local n ℓ m hn hℓ hm C C' logs hInv p hobj hproc_ne
      (by rw [hp]) (by rw [hp])
      (by rw [hp, hst]; dsimp only; split_ifs <;> rfl)
      (by rw [hp]; dsimp only; split_ifs with h; exact h; exact hm1)
  | collect2 idx snap1 =>
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
      unfold lbufStepLog; rw [hst]
    have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds p
    obtain ⟨hobj, hp⟩ := lbuf_step_collect2 n ℓ m hn hℓ hm C p idx hidx snap1 hst
    have hsb := lbufScanRule_pending_bounds n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1)
    change LBufStateInv n ℓ m hn hℓ hm C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    rw [hlog_eq]
    refine lbufStateInv_preserve_local n ℓ m hn hℓ hm C C' logs hInv p hobj hproc_ne
      (by rw [hp]) (by rw [hp])
      (by
        rw [hp, hst]; dsimp only
        split_ifs
        · rfl
        · exact hsb.1
        · rfl)
      (by
        rw [hp]; dsimp only
        split_ifs with hmatch hnext
        · exact hnext
        · exact hsb.2
        · exact hm1)

private lemma lbufRunPair_inv (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    LBufStateInv n ℓ m hn hℓ hm (lbufRunPair n ℓ m hn hℓ hm inp α).1
      (lbufRunPair n ℓ m hn hℓ hm inp α).2 := by
  induction α using List.reverseRecOn with
  | nil => exact lbufStateInv_init n ℓ m hn hℓ hm inp
  | append_singleton α p ih =>
    rw [lbufRunPair_append, List.foldl_cons, List.foldl_nil]
    exact lbufStateInv_step n ℓ m hn hℓ hm _ _ ih p

private lemma lbufRunPair_take_step (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {k : ℕ} (hk : k < α.length) :
    lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1)) =
      ((lBufferConsensusAlgo n ℓ m hn hℓ hm).step
        (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1 α[k],
       lbufStepLog n ℓ m hn hℓ hm
        (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
        (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).2 α[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    lbufRunPair_append, List.foldl_cons, List.foldl_nil]

private lemma decodeLBufCounts_of_eq_logs (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)} {logs : LBufLog n ℓ m}
    (hInv : LBufStateInv n ℓ m hn hℓ hm C logs)
    (snap : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
    (hsnap : ∀ b : Fin (ceilDiv n ℓ), decodeHistory ℓ (snap b) = (logs b).map Prod.snd) :
    decodeLBufCounts n ℓ m hℓ snap = actualLBufCounts C := by
  funext v
  unfold decodeLBufCounts actualLBufCounts
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [hsnap (bufIdx n ℓ hℓ q), hInv.reg_sync q]
  by_cases hq0 : (C.procState q).seq = 0
  · simp [hq0, hInv.seq_zero_counts q hq0]
  · simp [hq0]

private lemma lbufScanRule_mem_support {n ℓ m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ)
    {P : Fin m → Prop} (hP_nonempty : ∃ v, 1 ≤ f v ∧ P v)
    (hP_zero : ∀ u, ¬ P u → f u = 0) :
    match lbufScanRule n ℓ m hm f with
    | .done out => P out
    | .writeRead best => P best
    | _ => True := by
  obtain ⟨v₀, hv₀_pos, hPv₀⟩ := hP_nonempty
  cases hrule : lbufScanRule n ℓ m hm f with
  | done out =>
    dsimp only
    by_contra hnout
    have hlead := lbufScanRule_done_implies n ℓ m hm f out hrule v₀
      (fun h => hnout (h ▸ hPv₀))
    have hzero := hP_zero out hnout
    omega
  | writeRead best =>
    dsimp only
    by_contra hnbest
    have hmax := lbufScanRule_writeRead_argmax n ℓ m hm f best hrule v₀
    have hzero := hP_zero best hnbest
    omega
  | collect1 _ _ | collect2 _ _ | writeWrite _ _ => trivial

private structure LBufValidInv (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm))
    (logs : LBufLog n ℓ m) : Prop where
  counts_zero : ∀ q u, (∀ r, inp r ≠ u) → (C.procState q).counts u = 0
  log_zero : ∀ b e, e ∈ logs b → ∀ u, (∀ r, inp r ≠ u) → e.2.val u = 0
  stage_ok : ∀ q,
    match (C.procState q).stage with
    | .writeRead target => ∃ r, inp r = target
    | .writeWrite target h =>
      (∃ r, inp r = target) ∧ (∀ tv ∈ h, ∀ u, (∀ r, inp r ≠ u) → tv.val u = 0)
    | .collect1 idx snap1 =>
      1 ≤ (C.procState q).seq ∧
      (∀ b tv, tv ∈ decodeHistory ℓ (snap1 b) → ∀ u, (∀ r, inp r ≠ u) → tv.val u = 0) ∧
      ((bufIdx n ℓ hℓ q).val < idx →
        ∃ cq, readRegFromHistory (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q))) (slotIdx ℓ hℓ q) =
          some cq ∧ 1 ≤ ∑ v : Fin m, cq v)
    | .collect2 _ snap1 =>
      1 ≤ (C.procState q).seq ∧
      (∀ b tv, tv ∈ decodeHistory ℓ (snap1 b) → ∀ u, (∀ r, inp r ≠ u) → tv.val u = 0) ∧
      (∃ cq, readRegFromHistory (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q))) (slotIdx ℓ hℓ q) =
        some cq ∧ 1 ≤ ∑ v : Fin m, cq v)
    | .done out => ∃ r, inp r = out

private lemma decodeHistory_lBufferView_subset {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Val : Type} [DecidableEq Val]
    {buf log : List (HistBufEntry ℓ Val)}
    {pending : Fin ℓ → Option (List (HistTaggedVal ℓ Val))}
    (hInv : HistLogInv ℓ buf log pending) :
    ∀ tv ∈ decodeHistory ℓ (lBufferView ℓ buf), ∃ e ∈ log, e.2 = tv := by
  intro tv htv
  rw [lemma61_decodeHistory_eq hℓ hInv] at htv
  rcases List.mem_map.mp htv with ⟨e, he, hetv⟩
  exact ⟨e, he, hetv⟩

private lemma readRegFromHistory_mem {ℓ : ℕ} {Val : Type}
    {h : List (HistTaggedVal ℓ Val)} {i : Fin ℓ} {v : Val}
    (hr : readRegFromHistory h i = some v) :
    ∃ tv ∈ h, tv.val = v := by
  unfold readRegFromHistory at hr
  cases hlast : (h.filter (fun tv => decide (tv.writer = i))).getLast? with
  | none => simp [hlast] at hr
  | some tv =>
    simp [hlast] at hr
    have hmem := List.mem_of_getLast? hlast
    exact ⟨tv, (List.mem_filter.mp hmem).1, hr⟩

private lemma lbufValidInv_exec (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    let st := lbufRunPair n ℓ m hn hℓ hm inp α
    LBufValidInv n ℓ m hn hℓ hm inp st.1 st.2 := by
  induction α using List.reverseRecOn with
  | nil =>
    refine ⟨(fun _ _ _ => rfl), (fun _ _ he _ _ => by cases he), fun q => ?_⟩
    simp [lbufRunPair, DetAlgo.initConfig, lBufferConsensusAlgo]
  | append_singleton α p ih =>
    let C := (lbufRunPair n ℓ m hn hℓ hm inp α).1
    let logs := (lbufRunPair n ℓ m hn hℓ hm inp α).2
    have hInv : LBufStateInv n ℓ m hn hℓ hm C logs := lbufRunPair_inv n ℓ m hn hℓ hm inp α
    have ih' : LBufValidInv n ℓ m hn hℓ hm inp C logs := ih
    let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    have hproc_ne : ∀ q, q ≠ p → C'.procState q = C.procState q :=
      fun q hqp => DetAlgo.step_procState_ne _ C p hqp
    rw [lbufRunPair_append, List.foldl_cons, List.foldl_nil]
    change LBufValidInv n ℓ m hn hℓ hm inp C' (lbufStepLog n ℓ m hn hℓ hm C logs p)
    cases hst : (C.procState p).stage with
    | done out =>
      have hstep_eq : C' = C := lbuf_step_done n ℓ m hn hℓ hm C p out hst
      have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
        unfold lbufStepLog; rw [hst]
      rw [hstep_eq, hlog_eq]; exact ih'
    | writeRead target =>
      obtain ⟨_, hp⟩ := lbuf_step_writeRead n ℓ m hn hℓ hm C p target hst
      have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
        unfold lbufStepLog; rw [hst]
      have htarget : ∃ r, inp r = target := by simpa [hst] using ih'.stage_ok p
      rw [hlog_eq]
      refine ⟨fun q u hu => ?_, ih'.log_zero, fun q => ?_⟩
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; exact ih'.counts_zero q u hu
        · rw [hproc_ne q hqp]; exact ih'.counts_zero q u hu
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; dsimp only
          refine ⟨htarget, fun tv htv u hu => ?_⟩
          obtain ⟨e, he, rfl⟩ := decodeHistory_lBufferView_subset hℓ
            (hInv.histInv (bufIdx n ℓ hℓ q)) tv htv
          exact ih'.log_zero _ e he u hu
        · rw [hproc_ne q hqp]; exact ih'.stage_ok q
    | writeWrite target h =>
      obtain ⟨_, hp⟩ := lbuf_step_writeWrite n ℓ m hn hℓ hm C p target h hst
      have hst_ok : (∃ r, inp r = target) ∧ (∀ tv ∈ h, ∀ u, (∀ r, inp r ≠ u) → tv.val u = 0) := by
        simpa [hst] using ih'.stage_ok p
      let counts' := Function.update (C.procState p).counts target ((C.procState p).counts target + 1)
      let tv : HistTaggedVal ℓ (Fin m → ℕ) := ⟨slotIdx ℓ hℓ p, (C.procState p).seq + 1, counts'⟩
      have hc' : ∀ u, (∀ r, inp r ≠ u) → counts' u = 0 := by
        intro u hu
        have hne : u ≠ target := fun h => by rcases hst_ok.1 with ⟨r, hr⟩; exact hu r (hr.trans h.symm)
        simp only [counts', Function.update_of_ne hne]
        exact ih'.counts_zero p u hu
      have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p =
          Function.update logs (bufIdx n ℓ hℓ p) (logs (bufIdx n ℓ hℓ p) ++ [(h, tv)]) := by
        unfold lbufStepLog; rw [hst]
      rw [hlog_eq]
      refine ⟨fun q u hu => ?_, fun b e he u hu => ?_, fun q => ?_⟩
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; exact hc' u hu
        · rw [hproc_ne q hqp]; exact ih'.counts_zero q u hu
      · by_cases hb : b = bufIdx n ℓ hℓ p
        · subst hb
          rw [Function.update_self, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact ih'.log_zero _ e he u hu
          · exact hc' u hu
        · rw [Function.update_of_ne hb] at he
          exact ih'.log_zero b e he u hu
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; dsimp only
          refine ⟨by omega, fun _ _ h => ?_, fun hlt => absurd hlt (Nat.not_lt_zero _)⟩
          simp [decodeHistory] at h
        · rw [hproc_ne q hqp]; exact ih'.stage_ok q
    | collect1 idx snap1 =>
      have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds p
      obtain ⟨_, hp⟩ := lbuf_step_collect1 n ℓ m hn hℓ hm C p idx hidx snap1 hst
      have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
        unfold lbufStepLog; rw [hst]
      have hok := ih'.stage_ok p
      rw [hst] at hok
      obtain ⟨hseq, hzero, hreg⟩ := hok
      have hsnap'_zero : ∀ b tv, tv ∈ decodeHistory ℓ
          (Function.update snap1 ⟨idx, hidx⟩ (lBufferView ℓ (C.objVal ⟨idx, hidx⟩)) b) →
          ∀ u, (∀ r, inp r ≠ u) → tv.val u = 0 := by
        intro b tv htv u hu
        by_cases hb : b = ⟨idx, hidx⟩
        · subst hb
          rw [Function.update_self] at htv
          obtain ⟨e, he, rfl⟩ := decodeHistory_lBufferView_subset hℓ
            (hInv.histInv ⟨idx, hidx⟩) tv htv
          exact ih'.log_zero _ e he u hu
        · rw [Function.update_of_ne hb] at htv
          exact hzero b tv htv u hu
      have hreg' : ∀ hlt : (bufIdx n ℓ hℓ p).val < idx + 1,
          ∃ cq, readRegFromHistory (decodeHistory ℓ
            (Function.update snap1 ⟨idx, hidx⟩ (lBufferView ℓ (C.objVal ⟨idx, hidx⟩))
              (bufIdx n ℓ hℓ p))) (slotIdx ℓ hℓ p) = some cq ∧ 1 ≤ ∑ v : Fin m, cq v := by
        intro hlt
        by_cases heq : (bufIdx n ℓ hℓ p).val = idx
        · have hb : bufIdx n ℓ hℓ p = ⟨idx, hidx⟩ := Fin.ext heq
          rw [hb, Function.update_self, lemma61_decodeHistory_eq hℓ (hInv.histInv ⟨idx, hidx⟩),
            ← hb, hInv.reg_sync p]
          have hseq0 : (C.procState p).seq ≠ 0 := by omega
          simp only [hseq0, ↓reduceIte]
          exact ⟨(C.procState p).counts, rfl, hInv.seq_pos_sum p hseq⟩
        · have hlt0 : (bufIdx n ℓ hℓ p).val < idx := by omega
          have hne : bufIdx n ℓ hℓ p ≠ ⟨idx, hidx⟩ := fun h => heq (congrArg Fin.val h)
          rw [Function.update_of_ne hne]
          exact hreg hlt0
      rw [hlog_eq]
      refine ⟨fun q u hu => ?_, ih'.log_zero, fun q => ?_⟩
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; exact ih'.counts_zero q u hu
        · rw [hproc_ne q hqp]; exact ih'.counts_zero q u hu
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; dsimp only
          split_ifs with hnext
          · exact ⟨hseq, hsnap'_zero, hreg'⟩
          · have hlt : (bufIdx n ℓ hℓ q).val < idx + 1 := by
              have hb := (bufIdx n ℓ hℓ q).isLt
              omega
            exact ⟨hseq, hsnap'_zero, hreg' hlt⟩
        · rw [hproc_ne q hqp]; exact ih'.stage_ok q
    | collect2 idx snap1 =>
      have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds p
      obtain ⟨_, hp⟩ := lbuf_step_collect2 n ℓ m hn hℓ hm C p idx hidx snap1 hst
      have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by
        unfold lbufStepLog; rw [hst]
      have hok := ih'.stage_ok p
      rw [hst] at hok
      obtain ⟨hseq, hzero, cq, hcq_eq, hcq_sum⟩ := hok
      rw [hlog_eq]
      refine ⟨fun q u hu => ?_, ih'.log_zero, fun q => ?_⟩
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; exact ih'.counts_zero q u hu
        · rw [hproc_ne q hqp]; exact ih'.counts_zero q u hu
      · by_cases hqp : q = p
        · subst hqp; rw [hp]; dsimp only
          split_ifs with hmatch hnext
          · exact ⟨hseq, hzero, cq, hcq_eq, hcq_sum⟩
          · have hsup := lbufScanRule_mem_support (n := n) (ℓ := ℓ) hm (decodeLBufCounts n ℓ m hℓ snap1)
              (P := fun out => ∃ r, inp r = out)
              (by
                have hpos_v : ∃ v : Fin m, 1 ≤ cq v := by
                  by_contra hnone
                  have hsum0 : ∑ v : Fin m, cq v = 0 :=
                    Finset.sum_eq_zero fun v _ =>
                      Nat.eq_zero_of_not_pos fun hpos => hnone ⟨v, hpos⟩
                  omega
                obtain ⟨v₀, hv₀⟩ := hpos_v
                have hv₀_inp : ∃ r, inp r = v₀ := by
                  by_contra hno
                  obtain ⟨tv, htv_mem, htv_val⟩ := readRegFromHistory_mem hcq_eq
                  have ht0 := hzero _ tv htv_mem v₀ (fun r hr => hno ⟨r, hr⟩)
                  rw [htv_val] at ht0
                  omega
                have hle : cq v₀ ≤ decodeLBufCounts n ℓ m hℓ snap1 v₀ := by
                  unfold decodeLBufCounts
                  calc
                    cq v₀ = ((readRegFromHistory (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q)))
                        (slotIdx ℓ hℓ q)).getD (fun _ => 0)) v₀ := by simp [hcq_eq]
                    _ ≤ ∑ q' : Fin n, ((readRegFromHistory
                        (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q')))
                          (slotIdx ℓ hℓ q')).getD (fun _ => 0)) v₀ :=
                      Finset.single_le_sum
                        (f := fun q' => ((readRegFromHistory
                          (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q')))
                            (slotIdx ℓ hℓ q')).getD (fun _ => 0)) v₀)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
                exact ⟨v₀, le_trans hv₀ hle, hv₀_inp⟩)
              (by
                intro u hnu
                unfold decodeLBufCounts
                refine Finset.sum_eq_zero fun q' _ => ?_
                cases hreg' : readRegFromHistory (decodeHistory ℓ (snap1 (bufIdx n ℓ hℓ q')))
                    (slotIdx ℓ hℓ q') with
                | none => rfl
                | some cq' =>
                  obtain ⟨tv, htv_mem, htv_val⟩ := readRegFromHistory_mem hreg'
                  simpa [← htv_val] using hzero _ tv htv_mem u (fun r hr => hnu ⟨r, hr⟩))
            cases hrule : lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1) with
            | writeRead best => simp only [hrule] at hsup ⊢; exact hsup
            | done out => simp only [hrule] at hsup ⊢; exact hsup
            | writeWrite _ _ | collect1 _ _ | collect2 _ _ =>
              exfalso
              dsimp only [lbufScanRule] at hrule
              cases hfind : ((List.finRange m).find? (fun v => (List.finRange m).all (fun v' =>
                  decide (v' = v) || decide (decodeLBufCounts n ℓ m hℓ snap1 v' + n + 1 ≤
                    decodeLBufCounts n ℓ m hℓ snap1 v)))) <;>
                rw [hfind] at hrule <;> cases hrule
          · refine ⟨hseq, fun _ _ h => by simp [decodeHistory] at h,
              fun hlt => absurd hlt (Nat.not_lt_zero _)⟩
        · rw [hproc_ne q hqp]; exact ih'.stage_ok q

private def inCollectStage {n ℓ m : ℕ} (s : LBufState n ℓ m) : Prop :=
  match s.stage with
  | .collect1 _ _ | .collect2 _ _ => True
  | _ => False

private lemma lbuf_step_counts_eq_of_inCollect (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm))
    {logs : LBufLog n ℓ m} (hInv : LBufStateInv n ℓ m hn hℓ hm C logs)
    (p q : Fin n) (hin : inCollectStage (C.procState q)) :
    (((lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p).procState q).counts =
      (C.procState q).counts := by
  by_cases hqp : q = p
  · subst hqp
    cases hst : (C.procState q).stage with
    | done _ | writeRead _ | writeWrite _ _ => simp [inCollectStage, hst] at hin
    | collect1 idx snap1 =>
      have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds q
      rw [(lbuf_step_collect1 n ℓ m hn hℓ hm C q idx hidx snap1 hst).2]
    | collect2 idx snap1 =>
      have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds q
      rw [(lbuf_step_collect2 n ℓ m hn hℓ hm C q idx hidx snap1 hst).2]
  · rw [DetAlgo.step_procState_ne _ C p hqp]

private lemma lbuf_run_counts_le (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ α.length)
    (q : Fin n) (v : Fin m) :
    ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₁)).1.procState q).counts v ≤
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₂)).1.procState q).counts v := by
  have hdiff : ∀ d, k₁ + d ≤ α.length →
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₁)).1.procState q).counts v ≤
        ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (k₁ + d))).1.procState q).counts v := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hlen
      have hst := lbufRunPair_take_step n ℓ m hn hℓ hm inp α (k := k₁ + d) (by omega)
      have hstep_le : ∀ (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (p : Fin n),
          (C.procState q).counts v ≤
            (((lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p).procState q).counts v := by
        intro C p
        by_cases hqp : q = p
        · subst hqp
          cases hstC : (C.procState q).stage with
          | done out => rw [lbuf_step_done n ℓ m hn hℓ hm C q out hstC]
          | writeRead t => rw [(lbuf_step_writeRead n ℓ m hn hℓ hm C q t hstC).2]
          | writeWrite t h =>
            rw [(lbuf_step_writeWrite n ℓ m hn hℓ hm C q t h hstC).2]
            by_cases hvt : v = t
            · subst hvt; simp [Function.update_self]
            · simp [Function.update_of_ne hvt]
          | collect1 idx snap1 =>
            by_cases hidx : idx < ceilDiv n ℓ
            · rw [(lbuf_step_collect1 n ℓ m hn hℓ hm C q idx hidx snap1 hstC).2]
            · dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided]
              rw [hstC]; dsimp only; simp [hidx]
          | collect2 idx snap1 =>
            by_cases hidx : idx < ceilDiv n ℓ
            · rw [(lbuf_step_collect2 n ℓ m hn hℓ hm C q idx hidx snap1 hstC).2]
            · dsimp only [DetAlgo.step, lBufferConsensusAlgo, lbufDecided]
              rw [hstC]; dsimp only; simp [hidx]
        · rw [DetAlgo.step_procState_ne _ C p hqp]
      exact le_trans (ih (by omega)) (by rw [← Nat.add_assoc, hst]; exact hstep_le _ _)
  have hk2 : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hk2]
  exact hdiff (k₂ - k₁) (by omega)

private lemma lbuf_run_counts_eq_of_inCollect (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ α.length)
    (q : Fin n) (hin : ∀ j, a ≤ j → j < b →
      inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState q)) :
    ((lbufRunPair n ℓ m hn hℓ hm inp (α.take b)).1.procState q).counts =
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take a)).1.procState q).counts := by
  have hdiff : ∀ d, a + d ≤ α.length →
      (∀ j, a ≤ j → j < a + d →
        inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState q)) →
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (a + d))).1.procState q).counts =
        ((lbufRunPair n ℓ m hn hℓ hm inp (α.take a)).1.procState q).counts := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro hlen hj
      have hst := lbufRunPair_take_step n ℓ m hn hℓ hm inp α (k := a + d) (by omega)
      have heq := lbuf_step_counts_eq_of_inCollect n ℓ m hn hℓ hm
        (lbufRunPair n ℓ m hn hℓ hm inp (α.take (a + d))).1
        (lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take (a + d))) α[a + d] q
        (hj (a + d) (by omega) (by omega))
      have heq' : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (a + (d + 1)))).1.procState q).counts =
          ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (a + d))).1.procState q).counts := by
        rw [← Nat.add_assoc, hst]; exact heq
      rw [heq', ih (by omega) (fun j h1 h2 => hj j h1 (by omega))]
  have hba : b = a + (b - a) := by omega
  rw [hba]
  exact hdiff (b - a) (by omega) (fun j h1 h2 => hin j h1 (by omega))

private def LBufCollectInvAt (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (k : ℕ) (p : Fin n) : Prop :=
  let C := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
  match (C.procState p).stage with
  | .collect1 idx snap1 =>
    ∃ k_ent ≤ k,
      (∀ j, k_ent ≤ j → j ≤ k →
        inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState p)) ∧
      (∀ b : Fin (ceilDiv n ℓ), b.val < idx →
        ∃ t₁, k_ent ≤ t₁ ∧ t₁ < k ∧
          snap1 b = lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).1.objVal b))
  | .collect2 idx snap1 =>
    ∃ k_ent k_mid, k_ent ≤ k_mid ∧ k_mid < k ∧
      (∀ j, k_ent ≤ j → j ≤ k →
        inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState p)) ∧
      (∀ b : Fin (ceilDiv n ℓ),
        ∃ t₁, t₁ ≤ k_mid ∧
          snap1 b = lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).1.objVal b)) ∧
      (∀ b : Fin (ceilDiv n ℓ), b.val < idx →
        ∃ t₂, k_mid < t₂ ∧ t₂ < k ∧
          lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).1.objVal b) = snap1 b)
  | _ => True

private lemma lbufCollectInv_all (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k, k ≤ α.length → ∀ p, LBufCollectInvAt n ℓ m hn hℓ hm inp α k p := by
  intro k
  induction k with
  | zero =>
    intro _ p
    simp [LBufCollectInvAt, lbufRunPair, DetAlgo.initConfig, lBufferConsensusAlgo]
  | succ k ih =>
    intro hk p
    let C := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
    have hInv : LBufStateInv n ℓ m hn hℓ hm C (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).2 :=
      lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take k)
    have ihk : match (C.procState p).stage with
      | .collect1 idx snap1 =>
        ∃ k_ent ≤ k,
          (∀ j, k_ent ≤ j → j ≤ k →
            inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState p)) ∧
          (∀ b : Fin (ceilDiv n ℓ), b.val < idx →
            ∃ t₁, k_ent ≤ t₁ ∧ t₁ < k ∧
              snap1 b = lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).1.objVal b))
      | .collect2 idx snap1 =>
        ∃ k_ent k_mid, k_ent ≤ k_mid ∧ k_mid < k ∧
          (∀ j, k_ent ≤ j → j ≤ k →
            inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState p)) ∧
          (∀ b : Fin (ceilDiv n ℓ),
            ∃ t₁, t₁ ≤ k_mid ∧
              snap1 b = lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).1.objVal b)) ∧
          (∀ b : Fin (ceilDiv n ℓ), b.val < idx →
            ∃ t₂, k_mid < t₂ ∧ t₂ < k ∧
              lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).1.objVal b) = snap1 b)
      | _ => True := ih (by omega) p
    have hst_take := lbufRunPair_take_step n ℓ m hn hℓ hm inp α (k := k) (by omega)
    let C' := (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1
    have hC' : C' = (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C α[k] := by
      dsimp only [C', C]; rw [hst_take]
    by_cases hpa : p = α[k]
    · subst hpa
      unfold LBufCollectInvAt
      change match (C'.procState α[k]).stage with | .collect1 _ _ => _ | .collect2 _ _ => _ | _ => True
      rw [hC']
      cases hst : (C.procState α[k]).stage with
      | done out =>
        rw [lbuf_step_done n ℓ m hn hℓ hm C α[k] out hst, hst]; trivial
      | writeRead t =>
        rw [(lbuf_step_writeRead n ℓ m hn hℓ hm C α[k] t hst).2]; trivial
      | writeWrite t h =>
        rw [(lbuf_step_writeWrite n ℓ m hn hℓ hm C α[k] t h hst).2]
        refine ⟨k + 1, le_rfl, fun j hj1 hj2 => ?_, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
        have hjk : j = k + 1 := by omega
        subst hjk
        change inCollectStage (C'.procState α[k])
        rw [hC', (lbuf_step_writeWrite n ℓ m hn hℓ hm C α[k] t h hst).2]
        trivial
      | collect1 idx snap1 =>
        have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds α[k]
        rw [(lbuf_step_collect1 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
        dsimp only
        rw [hst] at ihk
        obtain ⟨k_ent, hkent, hcol, hsnap⟩ := ihk
        split_ifs with hnext
        · refine ⟨k_ent, by omega, fun j hj1 hj2 => ?_, fun b hb => ?_⟩
          · by_cases hjk : j = k + 1
            · subst hjk
              change inCollectStage (C'.procState α[k])
              rw [hC', (lbuf_step_collect1 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
              simp [inCollectStage, hnext]
            · exact hcol j hj1 (by omega)
          · by_cases hbe : b.val = idx
            · have hbf : b = ⟨idx, hidx⟩ := Fin.ext hbe
              exact ⟨k, hkent, Nat.lt_succ_self k, by rw [hbf, Function.update_self]⟩
            · have hlt : b.val < idx := by omega
              have hne : b ≠ ⟨idx, hidx⟩ := fun h => hbe (congrArg Fin.val h)
              obtain ⟨t₁, ht1a, ht1b, ht1v⟩ := hsnap b hlt
              exact ⟨t₁, ht1a, by omega, by rw [Function.update_of_ne hne]; exact ht1v⟩
        · refine ⟨k_ent, k, hkent, Nat.lt_succ_self k, fun j hj1 hj2 => ?_,
              fun b => ?_, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
          · by_cases hjk : j = k + 1
            · subst hjk
              change inCollectStage (C'.procState α[k])
              rw [hC', (lbuf_step_collect1 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
              simp [inCollectStage, hnext]
            · exact hcol j hj1 (by omega)
          · by_cases hbe : b.val = idx
            · have hbf : b = ⟨idx, hidx⟩ := Fin.ext hbe
              exact ⟨k, le_rfl, by rw [hbf, Function.update_self]⟩
            · have hlt : b.val < idx := by have hbi := b.isLt; omega
              have hne : b ≠ ⟨idx, hidx⟩ := fun h => hbe (congrArg Fin.val h)
              obtain ⟨t₁, _, ht1b, ht1v⟩ := hsnap b hlt
              exact ⟨t₁, by omega, by rw [Function.update_of_ne hne]; exact ht1v⟩
      | collect2 idx snap1 =>
        have hidx : idx < ceilDiv n ℓ := by simpa [hst] using hInv.collect_bounds α[k]
        rw [(lbuf_step_collect2 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
        dsimp only
        rw [hst] at ihk
        obtain ⟨k_ent, k_mid, h1, h2, hcol, h1s, h2s⟩ := ihk
        split_ifs with hmatch hnext
        · refine ⟨k_ent, k_mid, h1, by omega, fun j hj1 hj2 => ?_, h1s, fun b hb => ?_⟩
          · by_cases hjk : j = k + 1
            · subst hjk
              change inCollectStage (C'.procState α[k])
              rw [hC', (lbuf_step_collect2 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
              simp [inCollectStage, hmatch, hnext]
            · exact hcol j hj1 (by omega)
          · by_cases hbe : b.val = idx
            · have hbf : b = ⟨idx, hidx⟩ := Fin.ext hbe
              exact ⟨k, h2, Nat.lt_succ_self k, by rw [hbf]; exact hmatch⟩
            · obtain ⟨t₂, ht2a, ht2b, ht2v⟩ := h2s b (by omega)
              exact ⟨t₂, ht2a, by omega, ht2v⟩
        · dsimp only [lbufScanRule]
          cases ((List.finRange m).find? (fun v => (List.finRange m).all (fun v' =>
              decide (v' = v) || decide (decodeLBufCounts n ℓ m hℓ snap1 v' + n + 1 ≤
                decodeLBufCounts n ℓ m hℓ snap1 v)))) <;> trivial
        · refine ⟨k + 1, le_rfl, fun j hj1 hj2 => ?_, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
          have hjk : j = k + 1 := by omega
          subst hjk
          change inCollectStage (C'.procState α[k])
          rw [hC', (lbuf_step_collect2 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2]
          simp [inCollectStage, hmatch]
    · change match (C'.procState p).stage with | .collect1 _ _ => _ | .collect2 _ _ => _ | _ => True
      have hpeq : C'.procState p = C.procState p := by
        rw [hC']; exact DetAlgo.step_procState_ne _ C α[k] hpa
      rw [hpeq]
      cases hst : (C.procState p).stage with
      | done _ | writeRead _ | writeWrite _ _ => trivial
      | collect1 idx snap1 =>
        rw [hst] at ihk
        obtain ⟨k_ent, hkent, hcol, hsnap⟩ := ihk
        refine ⟨k_ent, by omega, fun j hj1 hj2 => ?_, fun b hb => ?_⟩
        · by_cases hjk : j = k + 1
          · subst hjk; change inCollectStage (C'.procState p); rw [hpeq]; simp [inCollectStage, hst]
          · exact hcol j hj1 (by omega)
        · obtain ⟨t₁, ht1a, ht1b, ht1v⟩ := hsnap b hb
          exact ⟨t₁, ht1a, by omega, ht1v⟩
      | collect2 idx snap1 =>
        rw [hst] at ihk
        obtain ⟨k_ent, k_mid, h1, h2, hcol, h1s, h2s⟩ := ihk
        refine ⟨k_ent, k_mid, h1, by omega, fun j hj1 hj2 => ?_, h1s, fun b hb => ?_⟩
        · by_cases hjk : j = k + 1
          · subst hjk; change inCollectStage (C'.procState p); rw [hpeq]; simp [inCollectStage, hst]
          · exact hcol j hj1 (by omega)
        · obtain ⟨t₂, ht2a, ht2b, ht2v⟩ := h2s b hb
          exact ⟨t₂, ht2a, by omega, ht2v⟩

private lemma lbuf_collect2_done_snapshot (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {k : ℕ} (hk : k < α.length) {p : Fin n}
    {idx : ℕ} (hidx : idx < ceilDiv n ℓ) (hlast : ¬ (idx + 1 < ceilDiv n ℓ))
    {snap1 : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ)))}
    (hst : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1.procState p).stage =
      .collect2 idx snap1)
    (hmatch : lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1.objVal ⟨idx, hidx⟩) =
      snap1 ⟨idx, hidx⟩) :
    ∃ k_ent k_mid, k_ent ≤ k_mid ∧ k_mid < k ∧
      (∀ j, k_ent ≤ j → j ≤ k →
        inCollectStage ((lbufRunPair n ℓ m hn hℓ hm inp (α.take j)).1.procState p)) ∧
      decodeLBufCounts n ℓ m hℓ snap1 =
        actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).1 := by
  have hcol := lbufCollectInv_all n ℓ m hn hℓ hm inp α k (by omega) p
  unfold LBufCollectInvAt at hcol
  dsimp only at hcol
  rw [hst] at hcol
  obtain ⟨k_ent, k_mid, h1, h2, hstay, h1s, h2s⟩ := hcol
  refine ⟨k_ent, k_mid, h1, h2, hstay,
    decodeLBufCounts_of_eq_logs n ℓ m hn hℓ hm
      (lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take k_mid)) snap1 fun b => ?_⟩
  obtain ⟨t₁, ht1_le, ht1_v⟩ := h1s b
  have ht₂ : ∃ t₂, k_mid ≤ t₂ ∧ t₂ ≤ k ∧
      lBufferView ℓ ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).1.objVal b) = snap1 b := by
    by_cases hbe : b.val = idx
    · have hbf : b = ⟨idx, hidx⟩ := Fin.ext hbe
      exact ⟨k, by omega, le_rfl, by rw [hbf]; exact hmatch⟩
    · have hlt : b.val < idx := by have hbi := b.isLt; omega
      obtain ⟨t₂, ht2a, ht2b, ht2v⟩ := h2s b hlt
      exact ⟨t₂, by omega, by omega, ht2v⟩
  obtain ⟨t₂, ht2_ge, ht2_le, ht2_v⟩ := ht₂
  have hInv1 := (lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take t₁)).histInv b
  have hInv2 := (lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take t₂)).histInv b
  have hmap1 : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).2 b).map Prod.snd =
      decodeHistory ℓ (snap1 b) := by
    rw [ht1_v]; exact (lemma61_decodeHistory_eq hℓ hInv1).symm
  have hmap2 : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).2 b).map Prod.snd =
      decodeHistory ℓ (snap1 b) := by
    rw [← ht2_v]; exact (lemma61_decodeHistory_eq hℓ hInv2).symm
  have hpref1 : (lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).2 b <+:
      (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).2 b :=
    lbufRunPair_prefix n ℓ m hn hℓ hm inp α t₁ k_mid ht1_le (by omega) b
  have hpref2 : (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).2 b <+:
      (lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).2 b :=
    lbufRunPair_prefix n ℓ m hn hℓ hm inp α k_mid t₂ ht2_ge (by omega) b
  have hlen12 : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).2 b).length =
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₂)).2 b).length := by
    have hm := congrArg List.length (hmap1.trans hmap2.symm)
    simpa [List.length_map] using hm
  have hlen1m : ((lbufRunPair n ℓ m hn hℓ hm inp (α.take t₁)).2 b).length =
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).2 b).length := by
    have ha := hpref1.length_le
    have hb := hpref2.length_le
    omega
  have heq_log := hpref1.eq_of_length hlen1m
  rw [← heq_log, hmap1]

private def lbufGoodAfter (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (out₀ : Fin m) (k₀ k : ℕ) (q : Fin n) : Prop :=
  let C₀ := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1
  let C := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
  (∀ u, u ≠ out₀ → (C.procState q).counts u = (C₀.procState q).counts u) ∨
  ((∀ u, u ≠ out₀ → (C.procState q).counts u ≤ (C₀.procState q).counts u + 1) ∧
    match (C.procState q).stage with
    | .writeRead t | .writeWrite t _ | .done t => t = out₀
    | .collect1 _ _ | .collect2 _ _ => True)

private lemma lbuf_winner_dominates (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {k₀ : ℕ} (_hk₀ : k₀ ≤ α.length) (out₀ : Fin m)
    (hwin : ∀ u : Fin m, u ≠ out₀ →
      actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1 u + n + 1 ≤
        actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1 out₀) :
    ∀ k, k₀ ≤ k → k ≤ α.length →
      ∀ u : Fin m, u ≠ out₀ →
        actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1 u <
          actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1 out₀ := by
  have hmain : ∀ d, k₀ + d ≤ α.length →
      (∀ u : Fin m, u ≠ out₀ →
        actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k₀ + d))).1 u <
          actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k₀ + d))).1 out₀) ∧
      (∀ q : Fin n, lbufGoodAfter n ℓ m hn hℓ hm inp α out₀ k₀ (k₀ + d) q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hlen
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        refine ⟨fun u hu => ?_, fun q => Or.inl fun _ _ => rfl⟩
        have hlt := hwin u hu
        omega
      | succ d =>
        have ihd := ih d (Nat.lt_succ_self d) (by omega)
        let k := k₀ + d
        have hk_lt : k < α.length := by omega
        have hInv := lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take k)
        let C := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
        have hC' : (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1 =
            (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C α[k] :=
          congrArg Prod.fst (lbufRunPair_take_step n ℓ m hn hℓ hm inp α hk_lt)
        have hgood' : ∀ q : Fin n, lbufGoodAfter n ℓ m hn hℓ hm inp α out₀ k₀ (k + 1) q := by
          intro q
          have hgq := ihd.2 q
          by_cases hqp : q = α[k]
          · subst hqp
            unfold lbufGoodAfter at hgq ⊢
            dsimp only
            rw [hC']
            cases hst : (C.procState α[k]).stage with
            | done out =>
              rw [lbuf_step_done n ℓ m hn hℓ hm C α[k] out hst]
              exact hgq
            | writeRead t =>
              have hp := (lbuf_step_writeRead n ℓ m hn hℓ hm C α[k] t hst).2
              rw [hp]
              rcases hgq with h_eq | ⟨h_le, h_st⟩
              · exact Or.inl h_eq
              · refine Or.inr ⟨h_le, ?_⟩
                change match (C.procState α[k]).stage with
                  | .writeRead t | .writeWrite t _ | .done t => t = out₀
                  | .collect1 _ _ | .collect2 _ _ => True at h_st
                dsimp only [C, k] at h_st
                rw [hst] at h_st
                exact h_st
            | writeWrite t h =>
              have hp := (lbuf_step_writeWrite n ℓ m hn hℓ hm C α[k] t h hst).2
              rw [hp]
              rcases hgq with h_eq | ⟨h_le, h_st⟩
              · refine Or.inr ⟨fun u hu => ?_, trivial⟩
                dsimp only
                have hequ := h_eq u hu
                dsimp only [C, k] at hequ ⊢
                by_cases hut : u = t
                · subst hut; simp only [Function.update_self]; omega
                · simp only [Function.update_of_ne hut]; omega
              · have ht_out : t = out₀ := by
                  change match (C.procState α[k]).stage with
                    | .writeRead t | .writeWrite t _ | .done t => t = out₀
                    | .collect1 _ _ | .collect2 _ _ => True at h_st
                  dsimp only [C, k] at h_st
                  rw [hst] at h_st
                  exact h_st
                refine Or.inr ⟨fun u hu => ?_, trivial⟩
                dsimp only
                rw [Function.update_of_ne (ht_out ▸ hu)]
                exact h_le u hu
            | collect1 idx snap1 =>
              have hidx := hInv.collect_bounds α[k]
              change match (C.procState α[k]).stage with
                | .collect1 idx _ => idx < ceilDiv n ℓ
                | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
              rw [hst] at hidx
              have hp := (lbuf_step_collect1 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2
              rw [hp]
              rcases hgq with h_eq | ⟨h_le, _⟩
              · exact Or.inl h_eq
              · exact Or.inr ⟨h_le, by dsimp only; split_ifs <;> trivial⟩
            | collect2 idx snap1 =>
              have hidx := hInv.collect_bounds α[k]
              change match (C.procState α[k]).stage with
                | .collect1 idx _ => idx < ceilDiv n ℓ
                | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
              rw [hst] at hidx
              have hp := (lbuf_step_collect2 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hst).2
              rw [hp]
              by_cases hfull : lBufferView ℓ (C.objVal ⟨idx, hidx⟩) = snap1 ⟨idx, hidx⟩ ∧
                  ¬ (idx + 1 < ceilDiv n ℓ)
              · rcases hgq with h_eq | ⟨h_le, _⟩
                · exact Or.inl h_eq
                · by_cases hall : ∀ u, u ≠ out₀ →
                      (C.procState α[k]).counts u =
                        ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1.procState α[k]).counts u
                  · exact Or.inl hall
                  · obtain ⟨k_ent, k_mid, hkm1, hkm2, hstay, hsnap_eq⟩ :=
                      lbuf_collect2_done_snapshot n ℓ m hn hℓ hm inp α hk_lt hidx hfull.2 hst hfull.1
                    have hk_lt_ent : k₀ < k_ent := by
                      by_contra hle
                      have hcnt := lbuf_run_counts_eq_of_inCollect n ℓ m hn hℓ hm inp α k₀ k
                        (by omega) (by omega) α[k] (fun j hj1 hj2 => hstay j (by omega) (by omega))
                      exact hall fun u _ => congrFun hcnt u
                    have hkmid_eq : k₀ + (k_mid - k₀) = k_mid := by omega
                    have hdom := (ih (k_mid - k₀) (by omega) (by omega)).1
                    rw [hkmid_eq] at hdom
                    have hrule_out : match lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1) with
                        | .writeRead t | .writeWrite t _ | .done t => t = out₀
                        | .collect1 _ _ | .collect2 _ _ => True := by
                      rw [hsnap_eq]
                      set f := actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).1
                      cases hrule : lbufScanRule n ℓ m hm f with
                      | done out =>
                        by_contra hne
                        have hlead := lbufScanRule_done_implies n ℓ m hm f out hrule out₀ (Ne.symm hne)
                        have hlt := hdom out hne
                        omega
                      | writeRead best =>
                        by_contra hne
                        have hmax := lbufScanRule_writeRead_argmax n ℓ m hm f best hrule out₀
                        have hlt := hdom best hne
                        omega
                      | writeWrite _ _ =>
                        exfalso
                        dsimp only [lbufScanRule] at hrule
                        cases hfind : ((List.finRange m).find? (fun v => (List.finRange m).all (fun v' =>
                            decide (v' = v) || decide (f v' + n + 1 ≤ f v)))) <;>
                          rw [hfind] at hrule <;> cases hrule
                      | collect1 _ _ | collect2 _ _ => trivial
                    dsimp only
                    split_ifs with hm hn
                    · exact absurd hn hfull.2
                    · exact Or.inr ⟨h_le, hrule_out⟩
                    · exact absurd hfull.1 hm
              · rcases hgq with h_eq | ⟨h_le, _⟩
                · exact Or.inl h_eq
                · refine Or.inr ⟨h_le, ?_⟩
                  dsimp only
                  by_cases hm : lBufferView ℓ (C.objVal ⟨idx, hidx⟩) = snap1 ⟨idx, hidx⟩
                  · have hnext : idx + 1 < ceilDiv n ℓ := by
                      by_contra hno; exact hfull ⟨hm, hno⟩
                    simp [hm, hnext]
                  · simp [hm]
          · unfold lbufGoodAfter at hgq ⊢
            dsimp only
            rw [hC', DetAlgo.step_procState_ne _ C α[k] hqp]
            exact hgq
        refine ⟨fun u hu => ?_, by simpa only [← Nat.add_assoc] using hgood'⟩
        have hsum_le :
            actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1 u ≤
              actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1 u + n := by
          unfold actualLBufCounts
          calc
            ∑ q : Fin n, ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1.procState q).counts u
              ≤ ∑ q : Fin n,
                  (((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1.procState q).counts u + 1) := by
                refine Finset.sum_le_sum fun q _ => ?_
                rcases hgood' q with h_eq | ⟨h_le, _⟩
                · have heq := h_eq u hu
                  change ((lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1.procState q).counts u =
                    _ at heq
                  omega
                · exact h_le u hu
            _ = (∑ q : Fin n,
                  ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1.procState q).counts u) + n := by
                simp [Finset.sum_add_distrib]
        have hout_mono :
            actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k₀)).1 out₀ ≤
              actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1 out₀ := by
          unfold actualLBufCounts
          exact Finset.sum_le_sum fun q _ =>
            lbuf_run_counts_le n ℓ m hn hℓ hm inp α k₀ (k + 1) (by omega) (by omega) q out₀
        have hwin_u := hwin u hu
        change actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1 u <
          actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take (k + 1))).1 out₀
        omega
  intro k hk1 hk2 u hu
  have hk_eq : k = k₀ + (k - k₀) := by omega
  rw [hk_eq]
  exact (hmain (k - k₀) (by omega)).1 u hu

private lemma lbuf_decided_witness (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k, k ≤ α.length → ∀ p out,
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1.procState p).stage = .done out →
      ∃ k_mid ≤ α.length, ∀ u : Fin m, u ≠ out →
        actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).1 u + n + 1 ≤
          actualLBufCounts (lbufRunPair n ℓ m hn hℓ hm inp (α.take k_mid)).1 out := by
  intro k
  induction k with
  | zero =>
    intro _ p out hst
    simp [lbufRunPair, DetAlgo.initConfig, lBufferConsensusAlgo] at hst
  | succ k ih =>
    intro hk p out hst
    let C := (lbufRunPair n ℓ m hn hℓ hm inp (α.take k)).1
    have hInv := lbufRunPair_inv n ℓ m hn hℓ hm inp (α.take k)
    have hst_take := lbufRunPair_take_step n ℓ m hn hℓ hm inp α (k := k) (by omega)
    rw [hst_take] at hst
    by_cases hpa : p = α[k]
    · subst hpa
      cases hprev : (C.procState α[k]).stage with
      | done out' =>
        rw [lbuf_step_done n ℓ m hn hℓ hm C α[k] out' hprev] at hst
        rw [hprev] at hst; cases hst
        exact ih (by omega) α[k] out hprev
      | writeRead t =>
        rw [(lbuf_step_writeRead n ℓ m hn hℓ hm C α[k] t hprev).2] at hst
        cases hst
      | writeWrite t h =>
        rw [(lbuf_step_writeWrite n ℓ m hn hℓ hm C α[k] t h hprev).2] at hst
        cases hst
      | collect1 idx snap1 =>
        have hidx := hInv.collect_bounds α[k]
        change match (C.procState α[k]).stage with
          | .collect1 idx _ => idx < ceilDiv n ℓ | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
        rw [hprev] at hidx
        rw [(lbuf_step_collect1 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hprev).2] at hst
        dsimp only at hst
        split_ifs at hst
      | collect2 idx snap1 =>
        have hidx := hInv.collect_bounds α[k]
        change match (C.procState α[k]).stage with
          | .collect1 idx _ => idx < ceilDiv n ℓ | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
        rw [hprev] at hidx
        rw [(lbuf_step_collect2 n ℓ m hn hℓ hm C α[k] idx hidx snap1 hprev).2] at hst
        dsimp only at hst
        split_ifs at hst with hmatch hnext
        obtain ⟨_, k_mid, _, hkm2, _, hsnap_eq⟩ :=
          lbuf_collect2_done_snapshot n ℓ m hn hℓ hm inp α (by omega) hidx hnext hprev hmatch
        rw [hsnap_eq] at hst
        exact ⟨k_mid, by omega, lbufScanRule_done_implies n ℓ m hm _ out hst⟩
    · rw [DetAlgo.step_procState_ne _ C α[k] hpa] at hst
      exact ih (by omega) p out hst

private lemma lbuf_agreement (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ∀ inp (α : List (Fin n)) (p q : Fin n) (u v : Fin m),
      (lBufferConsensusAlgo n ℓ m hn hℓ hm).decided
        (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
          ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState p) = some u →
      (lBufferConsensusAlgo n ℓ m hn hℓ hm).decided
        (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
          ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState q) = some v →
      u = v := by
  intro inp α p q u v hu hv
  have hdec_eq : ∀ r out, (lBufferConsensusAlgo n ℓ m hn hℓ hm).decided
      (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState r) = some out →
      ((lbufRunPair n ℓ m hn hℓ hm inp (α.take α.length)).1.procState r).stage = .done out := by
    intro r out hr
    rw [List.take_length, lbufRunPair_fst]
    change lbufDecided (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState r) = some out at hr
    unfold lbufDecided at hr
    cases hst : (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState r).stage with
    | done w => rw [hst] at hr; dsimp only at hr; cases hr; rfl
    | _ => rw [hst] at hr; dsimp only at hr; cases hr
  obtain ⟨k₁, hk1, hwin1⟩ := lbuf_decided_witness n ℓ m hn hℓ hm inp α α.length le_rfl p u (hdec_eq p u hu)
  obtain ⟨k₂, hk2, hwin2⟩ := lbuf_decided_witness n ℓ m hn hℓ hm inp α α.length le_rfl q v (hdec_eq q v hv)
  by_contra hne
  have h1 := lbuf_winner_dominates n ℓ m hn hℓ hm inp α hk1 u hwin1 (max k₁ k₂)
    (le_max_left _ _) (max_le hk1 hk2) v (Ne.symm hne)
  have h2 := lbuf_winner_dominates n ℓ m hn hℓ hm inp α hk2 v hwin2 (max k₁ k₂)
    (le_max_right _ _) (max_le hk1 hk2) u hne
  omega

private lemma lbuf_validity (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ∀ inp (α : List (Fin n)) (p : Fin n) (v : Fin m),
      (lBufferConsensusAlgo n ℓ m hn hℓ hm).decided
        (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
          ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState p) = some v →
      ∃ q, inp q = v := by
  intro inp α p v hv
  have hok := (lbufValidInv_exec n ℓ m hn hℓ hm inp α).stage_ok p
  rw [lbufRunPair_fst] at hok
  change lbufDecided (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
      ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState p) = some v at hv
  unfold lbufDecided at hv
  cases hst : (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
      ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α).procState p).stage with
  | done out =>
    rw [hst] at hv hok; dsimp only at hv hok; cases hv; exact hok
  | _ => rw [hst] at hv; dsimp only at hv; cases hv

private lemma lbuf_exec_replicate_add {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {I O : Type}
    (A : DetAlgo n numObj obj I O) (C : DetConfig A) (a b : ℕ) (p : Fin n) :
    A.exec C (List.replicate (a + b) p) = A.exec (A.exec C (List.replicate a p)) (List.replicate b p) := by
  induction a generalizing C with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, List.replicate_succ, DetAlgo.exec_cons, ih]

private lemma lbuf_solo_collect1 (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (p : Fin n) :
    ∀ d idx snap1 C logs, LBufStateInv n ℓ m hn hℓ hm C logs →
      (C.procState p).stage = .collect1 idx snap1 →
      idx < ceilDiv n ℓ → idx + d = ceilDiv n ℓ →
      let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate d p)
      LBufStateInv n ℓ m hn hℓ hm C' logs ∧
      C'.objVal = C.objVal ∧
      (∀ q ≠ p, C'.procState q = C.procState q) ∧
      (C'.procState p).counts = (C.procState p).counts ∧
      (C'.procState p).seq = (C.procState p).seq ∧
      ∃ snap1', (C'.procState p).stage = .collect2 0 snap1' ∧
        ∀ b : Fin (ceilDiv n ℓ),
          if idx ≤ b.val then snap1' b = lBufferView ℓ (C.objVal b) else snap1' b = snap1 b := by
  intro d
  induction d with
  | zero => intro idx _ _ _ _ _ hidx heq; omega
  | succ d ih =>
    intro idx snap1 C logs hInv hst hidx heq
    obtain ⟨hobj, hp⟩ := lbuf_step_collect1 n ℓ m hn hℓ hm C p idx hidx snap1 hst
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by unfold lbufStepLog; rw [hst]
    have hInv1 := hlog_eq ▸ lbufStateInv_step n ℓ m hn hℓ hm C logs hInv p
    set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    by_cases hnext : idx + 1 < ceilDiv n ℓ
    · have hp1 : (C₁.procState p).stage = .collect1 (idx + 1)
          (Function.update snap1 ⟨idx, hidx⟩ (lBufferView ℓ (C.objVal ⟨idx, hidx⟩))) := by
        rw [hp]; simp [hnext]
      obtain ⟨hI', hO', hne', hc', hs', snap1', hst', hsn'⟩ :=
        ih (idx + 1) _ C₁ logs hInv1 hp1 hnext (by omega)
      refine ⟨by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hI',
        by rw [List.replicate_succ, DetAlgo.exec_cons, hO', hobj],
        fun q hqp => by rw [List.replicate_succ, DetAlgo.exec_cons, hne' q hqp, DetAlgo.step_procState_ne _ C p hqp],
        by rw [List.replicate_succ, DetAlgo.exec_cons, hc', hp],
        by rw [List.replicate_succ, DetAlgo.exec_cons, hs', hp],
        snap1', by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hst', fun b => ?_⟩
      have hb := hsn' b
      by_cases hbi : idx + 1 ≤ b.val
      · simp only [hbi, ↓reduceIte] at hb
        have hbi0 : idx ≤ b.val := by omega
        simp only [hbi0, ↓reduceIte, hb, hobj]
      · simp only [hbi, ↓reduceIte] at hb
        by_cases hbeq : idx = b.val
        · have hbf : b = ⟨idx, hidx⟩ := Fin.ext hbeq.symm
          have hbi0 : idx ≤ b.val := by omega
          simp only [hbi0, ↓reduceIte]
          rw [hb, hbf, Function.update_self]
        · have hnle : ¬ idx ≤ b.val := by omega
          have hne : b ≠ ⟨idx, hidx⟩ := fun h => hbeq (congrArg Fin.val h).symm
          simp only [hnle, ↓reduceIte, hb, Function.update_of_ne hne]
    · have hd0 : d = 0 := by omega
      subst hd0
      have hp1 : (C₁.procState p).stage = .collect2 0
          (Function.update snap1 ⟨idx, hidx⟩ (lBufferView ℓ (C.objVal ⟨idx, hidx⟩))) := by
        rw [hp]; simp [hnext]
      refine ⟨by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hInv1,
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hobj],
        fun q hqp => by
          rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, DetAlgo.step_procState_ne _ C p hqp],
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hp],
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hp],
        _, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hp1, fun b => ?_⟩
      split_ifs with hbi
      · have hbf : b = ⟨idx, hidx⟩ := Fin.ext
          (Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_lt_of_le b.isLt (Nat.not_lt.mp hnext))) hbi)
        rw [hbf, Function.update_self]
      · have hne : b ≠ ⟨idx, hidx⟩ := fun h => hbi (by rw [congrArg Fin.val h])
        rw [Function.update_of_ne hne]

private lemma lbuf_solo_collect2_exact (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (p : Fin n) :
    ∀ d idx snap1 C logs, LBufStateInv n ℓ m hn hℓ hm C logs →
      (C.procState p).stage = .collect2 idx snap1 →
      idx < ceilDiv n ℓ → idx + d = ceilDiv n ℓ →
      (∀ b : Fin (ceilDiv n ℓ), idx ≤ b.val → snap1 b = lBufferView ℓ (C.objVal b)) →
      let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate d p)
      LBufStateInv n ℓ m hn hℓ hm C' logs ∧
      C'.objVal = C.objVal ∧
      (∀ q ≠ p, C'.procState q = C.procState q) ∧
      (C'.procState p).counts = (C.procState p).counts ∧
      (C'.procState p).seq = (C.procState p).seq ∧
      (C'.procState p).stage = lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1) := by
  intro d
  induction d with
  | zero => intro idx _ _ _ _ _ hidx heq _; omega
  | succ d ih =>
    intro idx snap1 C logs hInv hst hidx heq hmatch
    obtain ⟨hobj, hp⟩ := lbuf_step_collect2 n ℓ m hn hℓ hm C p idx hidx snap1 hst
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by unfold lbufStepLog; rw [hst]
    have hInv1 := hlog_eq ▸ lbufStateInv_step n ℓ m hn hℓ hm C logs hInv p
    set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    have hm_idx : lBufferView ℓ (C.objVal ⟨idx, hidx⟩) = snap1 ⟨idx, hidx⟩ := (hmatch ⟨idx, hidx⟩ le_rfl).symm
    by_cases hnext : idx + 1 < ceilDiv n ℓ
    · have hp1 : (C₁.procState p).stage = .collect2 (idx + 1) snap1 := by
        rw [hp]; simp [hm_idx, hnext]
      obtain ⟨hI', hO', hne', hc', hs', hst'⟩ := ih (idx + 1) snap1 C₁ logs hInv1 hp1 hnext (by omega)
        (fun b hb => by rw [hobj]; exact hmatch b (by omega))
      exact ⟨by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hI',
        by rw [List.replicate_succ, DetAlgo.exec_cons, hO', hobj],
        fun q hqp => by rw [List.replicate_succ, DetAlgo.exec_cons, hne' q hqp, DetAlgo.step_procState_ne _ C p hqp],
        by rw [List.replicate_succ, DetAlgo.exec_cons, hc', hp],
        by rw [List.replicate_succ, DetAlgo.exec_cons, hs', hp],
        by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hst'⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      have hp1 : (C₁.procState p).stage = lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1) := by
        rw [hp]; simp [hm_idx, hnext]
      exact ⟨by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hInv1,
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hobj],
        fun q hqp => by
          rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, DetAlgo.step_procState_ne _ C p hqp],
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hp],
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil, hp],
        by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hp1⟩

private lemma lbuf_solo_collect2_reaches (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (p : Fin n) :
    ∀ d idx snap1 C logs, LBufStateInv n ℓ m hn hℓ hm C logs →
      (C.procState p).stage = .collect2 idx snap1 →
      idx < ceilDiv n ℓ → idx + d = ceilDiv n ℓ →
      ∃ t logs',
        let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate t p)
        LBufStateInv n ℓ m hn hℓ hm C' logs' ∧
        ((lbufDecided (C'.procState p)).isSome ∨
          (C'.procState p).stage = .collect1 0 (fun _ => [])) := by
  intro d
  induction d with
  | zero => intro idx _ _ _ _ _ hidx heq; omega
  | succ d ih =>
    intro idx snap1 C logs hInv hst hidx heq
    obtain ⟨_, hp⟩ := lbuf_step_collect2 n ℓ m hn hℓ hm C p idx hidx snap1 hst
    have hlog_eq : lbufStepLog n ℓ m hn hℓ hm C logs p = logs := by unfold lbufStepLog; rw [hst]
    have hInv1 := hlog_eq ▸ lbufStateInv_step n ℓ m hn hℓ hm C logs hInv p
    set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    by_cases hmatch : lBufferView ℓ (C.objVal ⟨idx, hidx⟩) = snap1 ⟨idx, hidx⟩
    · by_cases hnext : idx + 1 < ceilDiv n ℓ
      · have hp1 : (C₁.procState p).stage = .collect2 (idx + 1) snap1 := by
          rw [hp]; simp [hmatch, hnext]
        obtain ⟨t, logs', hIt, hdone⟩ := ih (idx + 1) snap1 C₁ logs hInv1 hp1 hnext (by omega)
        exact ⟨t + 1, logs',
          by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hIt,
          by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hdone⟩
      · cases hrule : lbufScanRule n ℓ m hm (decodeLBufCounts n ℓ m hℓ snap1) with
        | done out =>
          have hp1 : (C₁.procState p).stage = .done out := by
            rw [hp]; simp [hmatch, hnext, hrule]
          exact ⟨1, logs, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hInv1,
            Or.inl (by
              rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
              change (lbufDecided (C₁.procState p)).isSome
              simp [lbufDecided, hp1])⟩
        | writeRead best =>
          have hp1 : (C₁.procState p).stage = .writeRead best := by
            rw [hp]; simp [hmatch, hnext, hrule]
          have hInv2 := lbufStateInv_step n ℓ m hn hℓ hm C₁ logs hInv1 p
          set C₂ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C₁ p
          set l₂ := lbufStepLog n ℓ m hn hℓ hm C₁ logs p
          have hInv3 := lbufStateInv_step n ℓ m hn hℓ hm C₂ l₂ hInv2 p
          have hp2 := congrArg LBufState.stage (lbuf_step_writeRead n ℓ m hn hℓ hm C₁ p best hp1).2
          have hp3 := congrArg LBufState.stage (lbuf_step_writeWrite n ℓ m hn hℓ hm C₂ p best _ hp2).2
          exact ⟨3, _, hInv3, Or.inr hp3⟩
        | writeWrite _ _ | collect1 _ _ | collect2 _ _ =>
          exfalso
          dsimp only [lbufScanRule] at hrule
          cases hfind : ((List.finRange m).find? (fun v => (List.finRange m).all (fun v' =>
              decide (v' = v) || decide (decodeLBufCounts n ℓ m hℓ snap1 v' + n + 1 ≤
                decodeLBufCounts n ℓ m hℓ snap1 v)))) <;> rw [hfind] at hrule <;> cases hrule
    · have hp1 : (C₁.procState p).stage = .collect1 0 (fun _ => []) := by
        rw [hp]; simp [hmatch]
      exact ⟨1, logs, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hInv1,
        Or.inr (by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hp1)⟩

private lemma lbuf_solo_reach_collect1_or_done (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (p : Fin n) (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m)
    (hInv : LBufStateInv n ℓ m hn hℓ hm C logs) :
    ∃ t logs' snap,
      let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate t p)
      LBufStateInv n ℓ m hn hℓ hm C' logs' ∧
      ((lbufDecided (C'.procState p)).isSome ∨ (C'.procState p).stage = .collect1 0 snap) := by
  cases hst : (C.procState p).stage with
  | done out => exact ⟨0, logs, fun _ => [], hInv, Or.inl (by simp [lbufDecided, hst])⟩
  | writeRead target =>
    have hp1 := congrArg LBufState.stage (lbuf_step_writeRead n ℓ m hn hℓ hm C p target hst).2
    have hInv1 := lbufStateInv_step n ℓ m hn hℓ hm C logs hInv p
    set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C p
    set l₁ := lbufStepLog n ℓ m hn hℓ hm C logs p
    have hp2 := congrArg LBufState.stage (lbuf_step_writeWrite n ℓ m hn hℓ hm C₁ p target _ hp1).2
    exact ⟨2, _, fun _ => [], lbufStateInv_step n ℓ m hn hℓ hm C₁ l₁ hInv1 p, Or.inr hp2⟩
  | writeWrite target h =>
    have hp1 := congrArg LBufState.stage (lbuf_step_writeWrite n ℓ m hn hℓ hm C p target h hst).2
    exact ⟨1, _, fun _ => [], lbufStateInv_step n ℓ m hn hℓ hm C logs hInv p, Or.inr hp1⟩
  | collect1 idx snap1 =>
    have hidx := hInv.collect_bounds p
    change match (C.procState p).stage with
      | .collect1 idx _ => idx < ceilDiv n ℓ | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
    rw [hst] at hidx
    obtain ⟨hI1, _, _, _, _, snap1', hst1, _⟩ :=
      lbuf_solo_collect1 n ℓ m hn hℓ hm p (ceilDiv n ℓ - idx) idx snap1 C logs hInv hst hidx (by omega)
    obtain ⟨t₂, logs₂, hI2, hres⟩ := lbuf_solo_collect2_reaches n ℓ m hn hℓ hm p (ceilDiv n ℓ) 0 snap1'
      ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (ceilDiv n ℓ - idx) p))
      logs hI1 hst1 (one_le_ceilDiv hn hℓ) (Nat.zero_add _)
    refine ⟨ceilDiv n ℓ - idx + t₂, logs₂, fun _ => [], ?_, ?_⟩
    · rw [lbuf_exec_replicate_add]; exact hI2
    · rw [lbuf_exec_replicate_add]; exact hres
  | collect2 idx snap1 =>
    have hidx := hInv.collect_bounds p
    change match (C.procState p).stage with
      | .collect1 idx _ => idx < ceilDiv n ℓ | .collect2 idx _ => idx < ceilDiv n ℓ | _ => True at hidx
    rw [hst] at hidx
    obtain ⟨t, logs', hIt, hres⟩ :=
      lbuf_solo_collect2_reaches n ℓ m hn hℓ hm p (ceilDiv n ℓ - idx) idx snap1 C logs hInv hst hidx (by omega)
    exact ⟨t, logs', fun _ => [], hIt, hres⟩

private lemma lbuf_solo_one_round (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (p : Fin n) (C : DetConfig (lBufferConsensusAlgo n ℓ m hn hℓ hm)) (logs : LBufLog n ℓ m)
    (snap : Fin (ceilDiv n ℓ) → List (Option (HistBufEntry ℓ (Fin m → ℕ))))
    (hInv : LBufStateInv n ℓ m hn hℓ hm C logs)
    (hst : (C.procState p).stage = .collect1 0 snap) :
    let M := ceilDiv n ℓ
    (lbufDecided (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C
      (List.replicate (M + M) p)).procState p)).isSome ∨
    ∃ best l',
      let C' := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (M + M + 2) p)
      LBufStateInv n ℓ m hn hℓ hm C' l' ∧
      (C'.procState p).stage = .collect1 0 (fun _ => []) ∧
      (∀ u : Fin m, actualLBufCounts C u ≤ actualLBufCounts C best) ∧
      (∀ v : Fin m, actualLBufCounts C' v = actualLBufCounts C v + if v = best then 1 else 0) := by
  let M := ceilDiv n ℓ
  have hm1 : 1 ≤ M := one_le_ceilDiv hn hℓ
  obtain ⟨hI1, hO1, hne1, hc1, _, snap1', hst1, hsn1⟩ :=
    lbuf_solo_collect1 n ℓ m hn hℓ hm p M 0 snap C logs hInv hst hm1 (Nat.zero_add M)
  set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate M p)
  obtain ⟨hI2, _, hne2, hc2, _, hst2⟩ :=
    lbuf_solo_collect2_exact n ℓ m hn hℓ hm p M 0 snap1' C₁ logs hI1 hst1 hm1 (Nat.zero_add M)
      (fun b _ => by rw [hO1]; simpa using hsn1 b)
  set C₂ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C₁ (List.replicate M p)
  have hdec : decodeLBufCounts n ℓ m hℓ snap1' = actualLBufCounts C := by
    refine decodeLBufCounts_of_eq_logs n ℓ m hn hℓ hm hInv snap1' fun b => ?_
    have hb : snap1' b = lBufferView ℓ (C.objVal b) := by simpa using hsn1 b
    rw [hb]; exact lemma61_decodeHistory_eq hℓ (hInv.histInv b)
  rw [hdec] at hst2
  cases hrule : lbufScanRule n ℓ m hm (actualLBufCounts C) with
  | done w =>
    rw [hrule] at hst2
    refine Or.inl ?_
    rw [lbuf_exec_replicate_add]
    change (lbufDecided (C₂.procState p)).isSome
    simp [lbufDecided, hst2]
  | writeRead best =>
    rw [hrule] at hst2
    have hInv3 := lbufStateInv_step n ℓ m hn hℓ hm C₂ logs hI2 p
    set C₃ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C₂ p
    set l₃ := lbufStepLog n ℓ m hn hℓ hm C₂ logs p
    have hp3 := (lbuf_step_writeRead n ℓ m hn hℓ hm C₂ p best hst2).2
    have hInv4 := lbufStateInv_step n ℓ m hn hℓ hm C₃ l₃ hInv3 p
    set C₄ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).step C₃ p
    set l₄ := lbufStepLog n ℓ m hn hℓ hm C₃ l₃ p
    have hp4 := (lbuf_step_writeWrite n ℓ m hn hℓ hm C₃ p best _ (congrArg LBufState.stage hp3)).2
    have hC4 : (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (M + M + 2) p) = C₄ := by
      rw [lbuf_exec_replicate_add, lbuf_exec_replicate_add]; rfl
    refine Or.inr ⟨best, l₄, by rw [hC4]; exact hInv4, by rw [hC4, hp4],
      lbufScanRule_writeRead_argmax n ℓ m hm (actualLBufCounts C) best hrule, fun v => ?_⟩
    rw [hC4]
    have hp_eq : (C₄.procState p).counts v = (C.procState p).counts v + if v = best then 1 else 0 := by
      rw [hp4]; dsimp only; rw [hp3]; dsimp only; rw [hc2, hc1]
      by_cases hvb : v = best <;> simp [hvb]
    have hq_eq : ∀ q ≠ p, (C₄.procState q).counts v = (C.procState q).counts v := by
      intro q hqp
      rw [DetAlgo.step_procState_ne _ C₃ p hqp, DetAlgo.step_procState_ne _ C₂ p hqp, hne2 q hqp, hne1 q hqp]
    unfold actualLBufCounts
    rw [← Finset.add_sum_erase Finset.univ (fun q => (C₄.procState q).counts v) (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ (fun q => (C.procState q).counts v) (Finset.mem_univ p)]
    rw [hp_eq, Finset.sum_congr rfl (fun q hq => hq_eq q (Finset.ne_of_mem_erase hq))]
    omega
  | writeWrite _ _ | collect1 _ _ | collect2 _ _ =>
    exfalso
    dsimp only [lbufScanRule] at hrule
    cases hfind : ((List.finRange m).find? (fun v => (List.finRange m).all (fun v' =>
        decide (v' = v) || decide (actualLBufCounts C v' + n + 1 ≤ actualLBufCounts C v)))) <;>
      rw [hfind] at hrule <;> cases hrule

private lemma lbuf_solo_converge (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (p : Fin n) :
    ∀ k r best C logs snap, LBufStateInv n ℓ m hn hℓ hm C logs →
      (C.procState p).stage = .collect1 0 snap →
      1 ≤ r → r + k = n + 1 →
      (∀ u : Fin m, u ≠ best → actualLBufCounts C u + r ≤ actualLBufCounts C best) →
      ∃ t, (lbufDecided (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate t p)).procState p)).isSome := by
  intro k
  induction k with
  | zero =>
    intro r best C logs snap hInv hst hr hsum hlead
    let M := ceilDiv n ℓ
    have hm1 : 1 ≤ M := one_le_ceilDiv hn hℓ
    obtain ⟨hI1, hO1, _, _, _, snap1', hst1, hsn1⟩ :=
      lbuf_solo_collect1 n ℓ m hn hℓ hm p M 0 snap C logs hInv hst hm1 (Nat.zero_add M)
    set C₁ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate M p)
    obtain ⟨_, _, _, _, _, hst2⟩ :=
      lbuf_solo_collect2_exact n ℓ m hn hℓ hm p M 0 snap1' C₁ logs hI1 hst1 hm1 (Nat.zero_add M)
        (fun b _ => by rw [hO1]; simpa using hsn1 b)
    have hdec : decodeLBufCounts n ℓ m hℓ snap1' = actualLBufCounts C := by
      refine decodeLBufCounts_of_eq_logs n ℓ m hn hℓ hm hInv snap1' fun b => ?_
      have hb : snap1' b = lBufferView ℓ (C.objVal b) := by simpa using hsn1 b
      rw [hb]; exact lemma61_decodeHistory_eq hℓ (hInv.histInv b)
    rw [hdec] at hst2
    obtain ⟨w, hw⟩ := lbufScanRule_exists_done_of_lead n ℓ m hm (actualLBufCounts C)
      (fun v' hv' => by have := hlead v' hv'; omega)
    rw [hw] at hst2
    exact ⟨M + M, by
      rw [lbuf_exec_replicate_add]
      change (lbufDecided (((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C₁ (List.replicate M p)).procState p)).isSome
      simp [lbufDecided, hst2]⟩
  | succ k ih =>
    intro r best C logs snap hInv hst hr hsum hlead
    let M := ceilDiv n ℓ
    rcases lbuf_solo_one_round n ℓ m hn hℓ hm p C logs snap hInv hst with hdone | ⟨b_max, l', hI', hst', hmax, hcnt⟩
    · exact ⟨M + M, hdone⟩
    · have hb_eq : b_max = best := by
        by_contra hne
        have hm := hmax best
        have hl := hlead b_max hne
        omega
      have hcnt' : ∀ v : Fin m,
          actualLBufCounts ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (M + M + 2) p)) v =
            actualLBufCounts C v + if v = best then 1 else 0 := by
        intro v; simpa [hb_eq] using hcnt v
      have hlead' : ∀ u : Fin m, u ≠ best →
          actualLBufCounts ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (M + M + 2) p)) u +
            (r + 1) ≤
          actualLBufCounts ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C (List.replicate (M + M + 2) p)) best := by
        intro u hu
        rw [hcnt' u, hcnt' best]
        have hl := hlead u hu
        split_ifs <;> omega
      obtain ⟨t, ht⟩ := ih (r + 1) best _ l' (fun _ => []) hI' hst' (by omega) (by omega) hlead'
      exact ⟨M + M + 2 + t, by rw [lbuf_exec_replicate_add]; exact ht⟩

private lemma lbuf_obstructionFree (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (lBufferConsensusAlgo n ℓ m hn hℓ hm).ObstructionFree := by
  intro C hC p
  rcases hC with ⟨inp, α, rfl⟩
  rw [← lbufRunPair_fst n ℓ m hn hℓ hm inp α]
  have hInv := lbufRunPair_inv n ℓ m hn hℓ hm inp α
  obtain ⟨t₀, logs₀, snap₀, hInv₀, hres⟩ :=
    lbuf_solo_reach_collect1_or_done n ℓ m hn hℓ hm p
      (lbufRunPair n ℓ m hn hℓ hm inp α).1 (lbufRunPair n ℓ m hn hℓ hm inp α).2 hInv
  set C₀ := (lBufferConsensusAlgo n ℓ m hn hℓ hm).exec (lbufRunPair n ℓ m hn hℓ hm inp α).1 (List.replicate t₀ p)
  rcases hres with hdone | hcol1
  · exact ⟨t₀, hdone⟩
  · let M := ceilDiv n ℓ
    rcases lbuf_solo_one_round n ℓ m hn hℓ hm p C₀ logs₀ snap₀ hInv₀ hcol1 with
      hdone | ⟨best, l', hI', hst', hmax, hcnt⟩
    · exact ⟨t₀ + (M + M), by rw [lbuf_exec_replicate_add]; exact hdone⟩
    · have hlead' : ∀ u : Fin m, u ≠ best →
          actualLBufCounts ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C₀ (List.replicate (M + M + 2) p)) u + 1 ≤
          actualLBufCounts ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec C₀ (List.replicate (M + M + 2) p)) best := by
        intro u hu
        rw [hcnt u, hcnt best]
        have hm := hmax u
        split_ifs <;> omega
      obtain ⟨t, ht⟩ := lbuf_solo_converge n ℓ m hn hℓ hm p n 1 best _ l' (fun _ => [])
        hI' hst' le_rfl (Nat.add_comm 1 n) hlead'
      exact ⟨t₀ + (M + M + 2 + t), by
        rw [lbuf_exec_replicate_add, lbuf_exec_replicate_add]
        exact ht⟩

/-- **Theorem 6.3 (`m`-Valued Consensus):** For all `1 ≤ n`, `1 ≤ ℓ`, `1 ≤ m`, there is a deterministic
algorithm solving obstruction-free `m`-valued consensus among `n` processes using `ceilDiv n ℓ`
`ℓ`-buffers. -/
theorem theorem63_lbuffer_m_consensus (n ℓ m : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    SolvesOFConsensus (lBufferConsensusAlgo n ℓ m hn hℓ hm) := by
  refine
    { agreement := fun inp α => ?_
      validity := lbuf_validity n ℓ m hn hℓ hm
      obstructionFree := lbuf_obstructionFree n ℓ m hn hℓ hm }
  by_cases hne : ((lBufferConsensusAlgo n ℓ m hn hℓ hm).decidedSet
      ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α)).Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hsub : (lBufferConsensusAlgo n ℓ m hn hℓ hm).decidedSet
        ((lBufferConsensusAlgo n ℓ m hn hℓ hm).exec
          ((lBufferConsensusAlgo n ℓ m hn hℓ hm).initConfig inp) α) ⊆ {u} := by
      intro v hv
      rw [Finset.mem_singleton]
      rw [DetAlgo.mem_decidedSet_iff] at hu hv
      obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact lbuf_agreement n ℓ m hn hℓ hm inp α q p v u hq hp
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Theorem 6.3 (`n`-Valued Consensus):** Specializing `m = n` yields obstruction-free `n`-valued
consensus among `n` processes using `ceilDiv n ℓ` `ℓ`-buffers. -/
theorem theorem63_lbuffer_n_consensus (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    SolvesOFConsensus (lBufferConsensusAlgo n ℓ n hn hℓ hn) :=
  theorem63_lbuffer_m_consensus n ℓ n hn hℓ hn

/-- Input-output type wrapper converting any `Fin 2`-valued consensus algorithm to a `Bool`-valued one. -/
def fin2ToBoolDetAlgo {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj (Fin 2) (Fin 2)) :
    DetAlgo n numObj obj Bool Bool where
  State := A.State
  initState := fun p b => A.initState p (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  decided := fun s => (A.decided s).map (fun x => x.val == 1)
  nextAct := A.nextAct
  stepLocal := A.stepLocal
  stepObj := A.stepObj
  stepLocal_decided_mono := fun p s v hv => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp [A.stepLocal_decided_mono p s w hw]
  stepObj_decided_mono := fun p s o r v hv => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp [A.stepObj_decided_mono p s o r w hw]

private lemma fin2ToBoolDetAlgo_solvesOFConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj (Fin 2) (Fin 2)) (hA : SolvesOFConsensus A) :
    (fin2ToBoolDetAlgo A).SolvesOFBinaryConsensus := by
  let enc : Bool → Fin 2 := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let dec : Fin 2 → Bool := fun x => x.val == 1
  have hde : ∀ b, dec (enc b) = b := fun b => by cases b <;> rfl
  have hinit : ∀ inp, (fin2ToBoolDetAlgo A).initConfig inp =
      ⟨(A.initConfig (fun p => enc (inp p))).objVal,
       (A.initConfig (fun p => enc (inp p))).procState⟩ := fun _ => rfl
  have hstep : ∀ (C : DetConfig A) p,
      (fin2ToBoolDetAlgo A).step ⟨C.objVal, C.procState⟩ p =
        ⟨(A.step C p).objVal, (A.step C p).procState⟩ := by
    intro C p
    unfold DetAlgo.step fin2ToBoolDetAlgo
    dsimp only
    cases A.decided (C.procState p) with
    | some _ => rfl
    | none =>
      dsimp only
      cases A.nextAct p (C.procState p) with
      | none => rfl
      | some act => rcases act with ⟨o, op⟩; rfl
  have hexec : ∀ (C : DetConfig A) α,
      (fin2ToBoolDetAlgo A).exec ⟨C.objVal, C.procState⟩ α =
        ⟨(A.exec C α).objVal, (A.exec C α).procState⟩ := by
    intro C α
    induction α generalizing C with
    | nil => rfl
    | cons p α ih => exact (congrArg (fun x => (fin2ToBoolDetAlgo A).exec x α) (hstep C p)).trans (ih _)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨inp, α, rfl⟩ p q u v hp hq
    rw [hinit, hexec] at hp hq
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hq
    exact congrArg dec (pairwiseAgreement_of_solvesOFConsensus hA ⟨fun r => enc (inp r), α, rfl⟩ hu' hv')
  · intro inp α p v hv
    rw [hinit, hexec] at hv
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨q, hq⟩ := hA.validity (fun r => enc (inp r)) α p v' hv'
    exact ⟨q, by cases hq' : inp q <;> simp [← hq, hq', enc]⟩
  · rintro _ ⟨inp, α, rfl⟩ p
    rw [hinit, hexec]
    obtain ⟨t, ht⟩ := hA.obstructionFree (A.exec (A.initConfig (fun r => enc (inp r))) α)
      ⟨fun r => enc (inp r), α, rfl⟩ p
    refine ⟨t, ?_⟩
    rw [hexec]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
    simp [fin2ToBoolDetAlgo, hw]

/-- **Theorem 6.3 (Binary Consensus):** Obstruction-free binary consensus among `n` processes using
`ceilDiv n ℓ` `ℓ`-buffers (`1 ≤ n`, `1 ≤ ℓ`). -/
theorem theorem63_lbuffer_binary_consensus (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (fin2ToBoolDetAlgo (lBufferConsensusAlgo n ℓ 2 hn hℓ (by omega))).SolvesOFBinaryConsensus :=
  fin2ToBoolDetAlgo_solvesOFConsensus (lBufferConsensusAlgo n ℓ 2 hn hℓ (by omega))
    (theorem63_lbuffer_m_consensus n ℓ 2 hn hℓ (by omega))

end BufferUpperBound

end PNP.EllenGS16BufferUpperBoundTheorem
