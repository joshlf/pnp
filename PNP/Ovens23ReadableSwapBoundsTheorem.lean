/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.ChenWei16RegisterModelCore

/-!
# Ovens (2023) Readable Binary and Bounded-Domain Swap Lower Bounds

This module formalizes Section 5 of Sean Ovens, *"The Space Complexity of Consensus from Swap"*
(`arXiv:2305.06507v2`, PODC 2022, DISC 2023 BA, *Journal of the ACM* 2024,
DOI `10.1145/3631390`):

1. **Trace & Value-Change Infrastructure:** General lemmas linking `traceOfProc` equality to
   shared-memory `Swap` steps (`exists_swap_prefix_of_trace_eq`), value changes along prefixes
   (`ObjChangesAlong`), and the non-local critical-step consequence of `Lemma 14`
   (`lemma14_critical_step_is_shared`).
2. **Readable Binary Swap Lower Bound (Section 5.1):**
   - `BinarySwapInv`, `claim17_covered_value_eq` (`Claim 17`), `lemma16_binary_induction`
     (`Lemma 16`, with explicit Case 2 `Y_i`-modification split between IH `(d)` and the
     contrapositive of `Observation 15`),
   - `theorem18_readable_binary_swap_lb` (`Theorem 18`: `n - 2 ≤ numObj` for `n ≥ 2`),
   - `corollary19_of_binary_historyless_lb` (inline `0`-BB obstruction-free binary historyless
     lower bound `n - 2 ≤ numObj` via `simulateDetHistoryless_preserves_OFBinaryConsensus`).
3. **Readable Bounded-Domain Swap Lower Bound (Section 5.2):**
   - `BoundedSwapInv`, `claim21_no_forbidden_swap` (`Claim 21`), `lemma20_bounded_induction`
     (`Lemma 20`, fixing the paper's `B` vs `B⋆` notation in Case 1 `(e)`),
   - `theorem22_readable_bounded_swap_lb` (`Theorem 22`: `n - 2 ≤ (3 * b + 1) * numObj` and
     `ceilDiv (n - 2) (3 * b + 1) ≤ numObj` for `n ≥ 2`, `b ≥ 2`),
   - `corollary23_of_bounded_historyless_lb` (inline `0`-BB obstruction-free bounded-domain
     historyless lower bound via `simulateDetHistoryless_preserves_OFBinaryConsensus`),
   - `erratum_E5_domain_one_impossibility` and `erratum_E5_nondet_domain_one_impossibility`
     (domain-1 impossibility for `n ≥ 2` binary consensus over arbitrary `numObj` objects).

All proofs are pure discrete `ℕ`/`Bool`/`Fin` combinatorics with zero axioms beyond Lean's
standard `{propext, Classical.choice, Quot.sound}`.
-/

namespace PNP.Ovens23ReadableSwapBoundsTheorem

open PNP.Ovens23SwapModelCore
open PNP.ChenWei16RegisterModelCore

/-! ## Section 1: Trace, Value-Change, and Block-Swap Equivalence Helpers -/

section SharedHelpers

/-- Object `o` changes value from its initial value `C.objVal o` at some prefix of execution `α`. -/
def ObjChangesAlong {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (α : List (Fin n))
    (o : Fin numObj) : Prop :=
  ∃ k ≤ α.length, (R.exec C (α.take k)).objVal o ≠ C.objVal o

/-- Value change in a prefix `α` lifts to `α ++ β`. -/
theorem objChangesAlong_append_left {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (α β : List (Fin n))
    (o : Fin numObj) (h : ObjChangesAlong R C α o) :
    ObjChangesAlong R C (α ++ β) o := by
  rcases h with ⟨k, hk, hne⟩
  refine ⟨k, le_trans hk (by simp), ?_⟩
  rw [List.take_append_of_le_length hk]
  exact hne

/-- Value change in a suffix `β` (starting from `R.exec C α`) lifts to `α ++ β`. -/
theorem objChangesAlong_append_right {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (α β : List (Fin n))
    (o : Fin numObj) (h : ObjChangesAlong R (R.exec C α) β o) :
    ObjChangesAlong R C (α ++ β) o := by
  by_cases hα : (R.exec C α).objVal o = C.objVal o
  · rcases h with ⟨k, hk, hne⟩
    refine ⟨α.length + k, by simp [List.length_append]; omega, ?_⟩
    have htake : (α ++ β).take (α.length + k) = α ++ β.take k := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      simp
    rw [htake, R.exec_append, ← hα]
    exact hne
  · refine ⟨α.length, by simp, ?_⟩
    rw [List.take_append_of_le_length le_rfl, List.take_length]
    exact hα

/-- An end-state value difference implies `ObjChangesAlong`. -/
theorem objChangesAlong_of_end_ne {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (α : List (Fin n))
    (o : Fin numObj) (hne : (R.exec C α).objVal o ≠ C.objVal o) :
    ObjChangesAlong R C α o :=
  ⟨α.length, le_rfl, by simpa [List.take_length] using hne⟩

/-- If `¬ ObjChangesAlong R C α o`, then `o` retains `C.objVal o` at every prefix of `α`. -/
theorem objVal_eq_of_not_objChangesAlong {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C : DetConfig R} {α : List (Fin n)}
    {o : Fin numObj} (h : ¬ ObjChangesAlong R C α o) {k : ℕ} (hk : k ≤ α.length) :
    (R.exec C (α.take k)).objVal o = C.objVal o := by
  by_contra hne
  exact h ⟨k, hk, hne⟩

/-- On a binary (`Bool`) object, any value change along `α` visits every target bit `v : Bool`. -/
theorem exists_prefix_val_eq_of_objChangesAlong_bool {n numObj : ℕ} {initObj : Fin numObj → Bool}
    (R : ReadableSwapAlgo n numObj Bool initObj) {C : DetConfig R} {α : List (Fin n)}
    {o : Fin numObj} (h : ObjChangesAlong R C α o) (v : Bool) :
    ∃ k ≤ α.length, (R.exec C (α.take k)).objVal o = v := by
  by_cases h0 : C.objVal o = v
  · exact ⟨0, Nat.zero_le _, by simpa using h0⟩
  · rcases h with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    have hv_bool : ∀ (a b c : Bool), a ≠ b → b ≠ c → a = c := by decide
    exact hv_bool ((R.exec C (α.take k)).objVal o) (C.objVal o) v hne h0

/-- Membership in `traceOfProc` corresponds to an exact step index `u < α.length` with
`stepEvent = some ev`. -/
theorem stepEvent_mem_traceOfProc {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (α : List (Fin n)) {t : ℕ} (ht : t < α.length)
    (hp : α[t]'ht = p) {ev : DetStepEvent obj}
    (hev : A.stepEvent (A.exec C (α.take t)) p = some ev) :
    ev ∈ A.traceOfProc p C α := by
  induction α generalizing C t with
  | nil => cases ht
  | cons a α ih =>
    cases t with
    | zero =>
      have hap : a = p := hp
      simp only [List.take_zero, DetAlgo.exec_nil] at hev
      simp [DetAlgo.traceOfProc, hap, hev]
    | succ t =>
      have ht' : t < α.length := Nat.lt_of_succ_lt_succ ht
      have hp' : α[t]'ht' = p := hp
      simp only [List.take_succ_cons, DetAlgo.exec_cons] at hev
      have hmem := ih (A.step C a) ht' hp' hev
      unfold DetAlgo.traceOfProc
      split_ifs
      · cases A.stepEvent C p with
        | none => exact hmem
        | some _ => exact List.mem_cons_of_mem _ hmem
      · exact hmem

/-- Every event recorded in `traceOfProc p C α` arises at some step index `u < α.length` of `p`. -/
theorem exists_step_of_mem_traceOfProc {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) (C : DetConfig A) (α : List (Fin n))
    {ev : DetStepEvent obj} (hev : ev ∈ A.traceOfProc p C α) :
    ∃ u : ℕ, ∃ hu : u < α.length, α[u]'hu = p ∧
      A.stepEvent (A.exec C (α.take u)) p = some ev := by
  induction α generalizing C with
  | nil => cases hev
  | cons a α ih =>
    unfold DetAlgo.traceOfProc at hev
    split_ifs at hev with hap
    · cases hse : A.stepEvent C p with
      | none =>
        rw [hse] at hev
        obtain ⟨u, hu, hup, heq⟩ := ih (A.step C a) hev
        exact ⟨u + 1, Nat.succ_lt_succ hu, hup, by simpa [List.take_succ_cons] using heq⟩
      | some ev0 =>
        rw [hse] at hev
        rcases List.mem_cons.1 hev with rfl | htail
        · exact ⟨0, Nat.zero_lt_succ _, hap, hse⟩
        · obtain ⟨u, hu, hup, heq⟩ := ih (A.step C a) htail
          exact ⟨u + 1, Nat.succ_lt_succ hu, hup, by simpa [List.take_succ_cons] using heq⟩
    · obtain ⟨u, hu, hup, heq⟩ := ih (A.step C a) hev
      exact ⟨u + 1, Nat.succ_lt_succ hu, hup, by simpa [List.take_succ_cons] using heq⟩

/-- Extract `poisedOp R C p = some (o, op)` from `R.stepEvent C p = some (some ⟨o, op, resp⟩)`. -/
theorem poisedOp_of_stepEvent_objStep {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C : DetConfig R} {p : Fin n}
    {o : Fin numObj} {op : ReadableSwapOp Dom} {resp : Dom}
    (h : R.stepEvent C p = some (some ⟨o, op, resp⟩)) :
    poisedOp R C p = some (o, op) := by
  unfold DetAlgo.stepEvent at h
  unfold poisedOp
  cases hdec : R.decided (C.procState p) with
  | some _ => rw [hdec] at h; cases h
  | none =>
    rw [hdec] at h
    cases hact : R.nextAct p (C.procState p) with
    | none => rw [hact] at h; cases h
    | some act =>
      rcases act with ⟨o', op'⟩
      rw [hact] at h
      have h1 := Option.some.inj (Option.some.inj h)
      have ho : o' = o := congrArg Sigma.fst h1
      subst ho
      have hp_eq : (op', ((readableSwapObjSpec Dom (initObj o')).spec (C.objVal o') op').2) =
          (op, resp) := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
      have hop : op' = op := (Prod.mk.inj hp_eq).1
      subst hop
      rfl

/-- Converse: if `poisedOp R C p = some (o, op)`, then
`R.stepEvent C p = some (some ⟨o, op, C.objVal o⟩)`. -/
theorem stepEvent_of_poisedOp {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C : DetConfig R} {p : Fin n}
    {o : Fin numObj} {op : ReadableSwapOp Dom} (h : poisedOp R C p = some (o, op)) :
    R.stepEvent C p = some (some ⟨o, op, C.objVal o⟩) := by
  unfold poisedOp at h
  unfold DetAlgo.stepEvent
  cases hdec : R.decided (C.procState p) with
  | some _ => rw [hdec] at h; cases h
  | none =>
    rw [hdec] at h
    cases hact : R.nextAct p (C.procState p) with
    | none => rw [hact] at h; cases h
    | some act =>
      rcases act with ⟨o', op'⟩
      rw [hact] at h
      have hpair := Prod.mk.inj (Option.some.inj h)
      rcases hpair with ⟨rfl, rfl⟩
      cases op' <;> rfl

/-- Trace-transfer lemma for `Swap` steps: if `p` executes `Swap(o, w)` during `δ` from `C₂` and
`traceOfProc p C₁ α = traceOfProc p C₂ δ`, then `p` executes `Swap(o, w)` at some step `u < α.length`
in `α`, setting `o` to `w` immediately after step `u`. -/
theorem exists_swap_prefix_of_trace_eq {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C₁ C₂ : DetConfig R} {p : Fin n}
    {α δ : List (Fin n)} (htr : R.traceOfProc p C₁ α = R.traceOfProc p C₂ δ)
    {t : ℕ} (ht : t < δ.length) (hδp : δ[t]'ht = p)
    {o : Fin numObj} {w : Dom}
    (hpo : poisedOp R (R.exec C₂ (δ.take t)) p = some (o, .swap w)) :
    ∃ u : ℕ, ∃ hu : u < α.length, α[u]'hu = p ∧
      poisedOp R (R.exec C₁ (α.take u)) p = some (o, .swap w) ∧
      (R.exec C₁ (α.take (u + 1))).objVal o = w := by
  have hev_eq := stepEvent_of_poisedOp R hpo
  have hev_mem : (some ⟨o, .swap w, (R.exec C₂ (δ.take t)).objVal o⟩ :
      DetStepEvent (fun o => readableSwapObjSpec Dom (initObj o))) ∈ R.traceOfProc p C₁ α := by
    rw [htr]
    exact stepEvent_mem_traceOfProc R p C₂ δ ht hδp hev_eq
  obtain ⟨u, hu, hup, heq⟩ := exists_step_of_mem_traceOfProc R p C₁ α hev_mem
  have hpo_u : poisedOp R (R.exec C₁ (α.take u)) p = some (o, .swap w) :=
    poisedOp_of_stepEvent_objStep R heq
  refine ⟨u, hu, hup, hpo_u, ?_⟩
  rw [List.take_succ_eq_append_getElem hu, R.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil,
      hup, objVal_step_readableSwap, hpo_u]
  simp only [↓reduceIte]
  rfl

/-- Solo value-origin lemma: if `o` holds `w` after `t` solo steps of `p` from `C` and `C.objVal o ≠ w`,
then `p` was poised on `Swap(o, w)` at some step `s < t`. -/
theorem exists_swap_step_of_solo_val_ne {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (C : DetConfig R) (p : Fin n) (o : Fin numObj)
    (w : Dom) :
    ∀ t : ℕ, (R.exec C (List.replicate t p)).objVal o = w → C.objVal o ≠ w →
      ∃ s < t, poisedOp R (R.exec C (List.replicate s p)) p = some (o, .swap w) := by
  intro t
  induction t with
  | zero =>
    intro h1 h2
    exact False.elim (h2 h1)
  | succ t ih =>
    intro h1 h2
    rw [List.replicate_succ', R.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil] at h1
    by_cases hprev : (R.exec C (List.replicate t p)).objVal o = w
    · obtain ⟨s, hs, hpo⟩ := ih hprev h2
      exact ⟨s, Nat.lt_succ_of_lt hs, hpo⟩
    · refine ⟨t, Nat.lt_succ_self t, ?_⟩
      rw [objVal_step_readableSwap] at h1
      cases hpo : poisedOp R (R.exec C (List.replicate t p)) p with
      | none => rw [hpo] at h1; exact False.elim (hprev h1)
      | some act =>
        rcases act with ⟨o', op⟩
        rw [hpo] at h1
        cases op with
        | read => exact False.elim (hprev h1)
        | swap w' =>
          dsimp only at h1
          by_cases hoo : o = o'
          · subst hoo
            simp only [↓reduceIte] at h1
            subst h1
            rfl
          · simp only [hoo, ↓reduceIte] at h1
            exact False.elim (hprev h1)

/-- Consequence of `Lemma 14`: at the critical prefix index `j`, process `p_i` is necessarily
poised on a shared-memory operation (never a pure local step). -/
theorem lemma14_critical_step_is_shared {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    {i j : ℕ} {hi : i + 2 < n} {C C' : DetConfig R}
    {α_j : List (Fin n)} (hα_j : ProcOnly (inQorPi i) α_j)
    (hbiv : BivalentQ R (R.exec C α_j))
    (htr : R.traceOfProc (procPi hi) C α_j =
      R.traceOfProc (procPi hi) C' (List.replicate j (procPi hi)))
    (hpartC : ∀ (α_j lam1 lam2 : List (Fin n)),
      ProcOnly (inQorPi i) α_j →
      R.traceOfProc (procPi hi) C α_j =
        R.traceOfProc (procPi hi) C' (List.replicate j (procPi hi)) →
      ProcOnly (inQorPi (i + 1)) lam1 →
      ProcOnly (inQorPi (i + 1)) lam2 →
      (∀ B op, poisedOp R (R.exec C' (List.replicate j (procPi hi))) (procPi hi) =
          some (B, op) →
        (R.exec C' (List.replicate j (procPi hi))).objVal B =
          (R.step (R.exec C' (List.replicate j (procPi hi))) (procPi hi)).objVal B ∧
        (R.exec (R.exec C α_j) lam1).objVal B =
          (R.exec C' (List.replicate j (procPi hi))).objVal B) →
      IsUnivalentQ R (R.exec (R.exec C α_j) (lam1 ++ lam2))) :
    ∃ B op, poisedOp R (R.exec C' (List.replicate j (procPi hi))) (procPi hi) = some (B, op) := by
  cases hpo : poisedOp R (R.exec C' (List.replicate j (procPi hi))) (procPi hi) with
  | some act => exact ⟨act.1, act.2, rfl⟩
  | none =>
    have huni := hpartC α_j [] [] hα_j htr (procOnly_nil _) (procOnly_nil _)
      (fun B op h => by rw [hpo] at h; cases h)
    exact False.elim (huni hbiv)

/-- A single process `p ∉ Q` poised on `Swap(B, w)` forms a 1-process covering set `{p}` of `{B}`. -/
theorem covers_singleton {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C : DetConfig R}
    {p : Fin n} (hp : ¬ inQ p) {B : Fin numObj} {w : Dom}
    (hpo : CoversObj R C p B w) :
    Covers R C {p} {B} where
  sub_P := fun _ hq => (Finset.mem_singleton.1 hq) ▸ hp
  poised_swap := fun _ hq => ⟨B, Finset.mem_singleton_self B, w, (Finset.mem_singleton.1 hq) ▸ hpo⟩
  inj_obj := fun _ hp₁ _ hp₂ _ _ _ _ _ =>
    (Finset.mem_singleton.1 hp₁).trans (Finset.mem_singleton.1 hp₂).symm
  surj_obj := fun _ ho => ⟨p, Finset.mem_singleton_self p, w, (Finset.mem_singleton.1 ho) ▸ hpo⟩

/-- Singleton list `[p]` is a block swap for `{p}`. -/
theorem isBlockSwap_singleton {n : ℕ} (p : Fin n) : IsBlockSwap {p} [p] where
  nodup := List.nodup_singleton p
  mem_iff := fun q => by simp

/-- Extending a covering `(S, B)` by a fresh process `p ∉ S` (`p ∉ Q`) covering a fresh object
`o ∉ B`. -/
theorem covers_insert_fresh {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {p : Fin n} (hpQ : ¬ inQ p) {o : Fin numObj} (hoB : o ∉ B) {w : Dom}
    (hpo : CoversObj R C p o w) :
    Covers R C (insert p S) (insert o B) where
  sub_P := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact hpQ
    · exact hcov.sub_P q hqS
  poised_swap := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact ⟨o, Finset.mem_insert_self o B, w, hpo⟩
    · obtain ⟨o', ho', w', hco'⟩ := hcov.poised_swap q hqS
      exact ⟨o', Finset.mem_insert_of_mem ho', w', hco'⟩
  inj_obj := fun p₁ hp₁ p₂ hp₂ o' w₁ w₂ hc₁ hc₂ => by
    have hne_obj : ∀ q ∈ S, ∀ wq, ¬ CoversObj R C q o wq := by
      intro q hq wq hcq
      obtain ⟨o'', ho'', _, hco''⟩ := hcov.poised_swap q hq
      unfold CoversObj at hcq hco''
      rw [hcq] at hco''
      exact hoB ((Prod.mk.inj (Option.some.inj hco'')).1 ▸ ho'')
    have hp_obj : ∀ o'' w', CoversObj R C p o'' w' → o'' = o := by
      intro o'' w' hcp
      unfold CoversObj at hpo hcp
      rw [hpo] at hcp
      exact (Prod.mk.inj (Option.some.inj hcp)).1.symm
    rcases Finset.mem_insert.1 hp₁ with rfl | h₁ <;> rcases Finset.mem_insert.1 hp₂ with rfl | h₂
    · rfl
    · have ho' := hp_obj o' w₁ hc₁
      exact False.elim (hne_obj p₂ h₂ w₂ (ho' ▸ hc₂))
    · have ho' := hp_obj o' w₂ hc₂
      exact False.elim (hne_obj p₁ h₁ w₁ (ho' ▸ hc₁))
    · exact hcov.inj_obj p₁ h₁ p₂ h₂ o' w₁ w₂ hc₁ hc₂
  surj_obj := fun o' ho' => by
    rcases Finset.mem_insert.1 ho' with rfl | ho'B
    · exact ⟨p, Finset.mem_insert_self p S, w, hpo⟩
    · obtain ⟨q, hqS, w', hco'⟩ := hcov.surj_obj o' ho'B
      exact ⟨q, Finset.mem_insert_of_mem hqS, w', hco'⟩

/-- Removing one process `p ∈ S` and its covered object `o ∈ B` from a covering `(S, B)`. -/
theorem covers_erase_pair {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {p : Fin n} (hpS : p ∈ S) {o : Fin numObj} {w : Dom}
    (hpo : CoversObj R C p o w) :
    Covers R C (S.erase p) (B.erase o) where
  sub_P := fun q hq => hcov.sub_P q (Finset.mem_of_mem_erase hq)
  poised_swap := fun q hq => by
    have ⟨hqp, hqS⟩ := Finset.mem_erase.1 hq
    obtain ⟨o', ho'B, w', hco'⟩ := hcov.poised_swap q hqS
    have ho'ne : o' ≠ o := fun heq =>
      hqp (hcov.inj_obj q hqS p hpS o' w' w hco' (heq ▸ hpo))
    exact ⟨o', Finset.mem_erase.2 ⟨ho'ne, ho'B⟩, w', hco'⟩
  inj_obj := fun p₁ hp₁ p₂ hp₂ o' w₁ w₂ h₁ h₂ =>
    hcov.inj_obj p₁ (Finset.mem_of_mem_erase hp₁) p₂ (Finset.mem_of_mem_erase hp₂) o' w₁ w₂ h₁ h₂
  surj_obj := fun o' ho' => by
    have ⟨ho'ne, ho'B⟩ := Finset.mem_erase.1 ho'
    obtain ⟨q, hqS, w', hco'⟩ := hcov.surj_obj o' ho'B
    have hqp : q ≠ p := by
      intro heq; subst heq
      unfold CoversObj at hco' hpo
      rw [hpo] at hco'
      exact ho'ne (Prod.mk.inj (Option.some.inj hco')).1.symm
    exact ⟨q, Finset.mem_erase.2 ⟨hqp, hqS⟩, w', hco'⟩

/-- Replacing the process `p_old ∈ S` covering `o ∈ B` with a fresh process `p_new ∉ Q` covering `o`. -/
theorem covers_replace_proc {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    {R : ReadableSwapAlgo n numObj Dom initObj} {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {p_old : Fin n} (hp_old : p_old ∈ S) {o : Fin numObj} (hoB : o ∈ B) {w_old : Dom}
    (hco_old : CoversObj R C p_old o w_old)
    {p_new : Fin n} (hp_newQ : ¬ inQ p_new) {w_new : Dom}
    (hco_new : CoversObj R C p_new o w_new) :
    Covers R C (insert p_new (S.erase p_old)) B := by
  have h1 := covers_insert_fresh (covers_erase_pair hcov hp_old hco_old) hp_newQ
    (Finset.notMem_erase o B) hco_new
  rwa [Finset.insert_erase hoB] at h1

/-- Any two block swaps for `insert p S` (where `S` covers `B` and `p` covers `o ∉ B`) produce
identical object values and identical `Q`-process states as executing `[p]` followed by a block
swap `β` of `S`. -/
theorem bivalentQ_blockSwap_insert_iff {n numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) {C : DetConfig R}
    {S : Finset (Fin n)} {B : Finset (Fin numObj)} (hcov : Covers R C S B)
    {p : Fin n} (hpQ : ¬ inQ p) (hpS : p ∉ S)
    {o : Fin numObj} (hoB : o ∉ B) {w : Dom} (hpo : CoversObj R C p o w)
    {β_new : List (Fin n)} (hβ_new : IsBlockSwap (insert p S) β_new)
    {β : List (Fin n)} (hβ : IsBlockSwap S β) :
    BivalentQ R (R.exec C β_new) ↔ BivalentQ R (R.exec (R.step C p) β) := by
  have hcov_new : Covers R C (insert p S) (insert o B) := covers_insert_fresh hcov hpQ hoB hpo
  have hcov_step : Covers R (R.step C p) S B :=
    hcov.of_exec_disjoint (α := [p]) (fun q hq hmem =>
      hpS ((List.mem_singleton.1 hmem) ▸ hq))
  have hQ : ∀ q, inQ q → (R.exec C β_new).procState q = (R.exec (R.step C p) β).procState q := by
    intro q hq
    rw [procState_exec_blockSwap_Q R hcov_new hβ_new hq,
        procState_exec_blockSwap_Q R hcov_step hβ hq,
        R.step_procState_ne C p (fun heq => hpQ (heq ▸ hq))]
  have hO : ∀ o' : Fin numObj, (R.exec C β_new).objVal o' = (R.exec (R.step C p) β).objVal o' := by
    intro o'
    by_cases ho' : o' = o
    · subst ho'
      rw [val_exec_blockSwap_covered R hcov_new hβ_new (Finset.mem_insert_self p S) hpo,
          val_exec_blockSwap_uncovered R hcov_step hβ hoB,
          objVal_step_readableSwap, show poisedOp R C p = some (o', .swap w) from hpo]
      simp only [↓reduceIte]
      rfl
    · by_cases ho'B : o' ∈ B
      · obtain ⟨q, hqS, wq, hcoq⟩ := hcov.surj_obj o' ho'B
        have hqp : q ≠ p := fun heq => hpS (heq ▸ hqS)
        have hcoq' : CoversObj R (R.step C p) q o' wq := by
          unfold CoversObj
          rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne C p hqp)]
          exact hcoq
        rw [val_exec_blockSwap_covered R hcov_new hβ_new (Finset.mem_insert_of_mem hqS) hcoq,
            val_exec_blockSwap_covered R hcov_step hβ hqS hcoq']
      · have ho'_not : o' ∉ insert o B := by simp [ho', ho'B]
        rw [val_exec_blockSwap_uncovered R hcov_new hβ_new ho'_not,
            val_exec_blockSwap_uncovered R hcov_step hβ ho'B,
            objVal_step_readableSwap, show poisedOp R C p = some (o, .swap w) from hpo]
        simp [ho']
  exact ⟨fun hb => bivalentQ_of_indist R hQ hO hb,
    fun hb => bivalentQ_of_indist R (fun q hq => (hQ q hq).symm) (fun o' => (hO o').symm) hb⟩

/-- Convenience monotonicity: `inQorPi (i + 1) p → inQorPi i p`. -/
theorem inQorPi_succ_sub {n i : ℕ} {p : Fin n} (h : inQorPi (i + 1) p) : inQorPi i p := by
  rcases h with hq | hp
  · exact Or.inl hq
  · exact Or.inr (by unfold inPi at hp ⊢; omega)

/-- Convenience membership: `procPi hi` belongs to `inQorPi i` and is outside `inQorPi (i + 1)`. -/
theorem procPi_mem_inQorPi {n i : ℕ} (hi : i + 2 < n) :
    inQorPi i (procPi hi) ∧ ¬ inQorPi (i + 1) (procPi hi) ∧ ¬ inQ (procPi hi) := by
  refine ⟨Or.inr (by simp [inPi, procPi]), ?_, ?_⟩
  · rintro (hq | hp)
    · unfold inQ at hq; simp [procPi] at hq
    · unfold inPi at hp; simp [procPi] at hp
  · intro hq; unfold inQ at hq; simp [procPi] at hq

/-- Every process in `P - P_i` is disjoint from `Q ∪ P_i`. -/
theorem inPminusPi_disjoint_inQorPi {n i : ℕ} {p : Fin n}
    (hp : inPminusPi i p) : ¬ inQorPi i p := by
  rcases hp with ⟨hge, hlt⟩
  rintro (hq | hpi)
  · unfold inQ at hq; omega
  · unfold inPi at hpi; omega

/-- Every process in `P - P_i` remains in `P - P_{i+1}`. -/
theorem inPminusPi_mono {n i : ℕ} {p : Fin n} (hp : inPminusPi i p) : inPminusPi (i + 1) p :=
  ⟨hp.1, by have := hp.2; omega⟩

/-- `procPi hi` belongs to `P - P_{i+1}`. -/
theorem procPi_inPminusPi_succ {n i : ℕ} (hi : i + 2 < n) : inPminusPi (i + 1) (procPi hi) := by
  unfold inPminusPi procPi
  dsimp only
  omega

end SharedHelpers

/-! ## Section 2: Readable Binary Swap Lower Bound (`Lemma 16`, `Claim 17`, `Theorem 18`, `Corollary 19`) -/

section ReadableBinarySwapLB

/-- Inductive invariant of `Lemma 16` (Ovens 2023, Section 5.1) at stage `i ≤ n - 2` for an
`n`-process obstruction-free binary consensus algorithm `R` from `numObj` readable binary swap
objects. -/
structure BinarySwapInv {n numObj : ℕ} {initObj : Fin numObj → Bool}
    (R : ReadableSwapAlgo n numObj Bool initObj) (i : ℕ) where
  -- Reachable configuration `C_i`.
  C : DetConfig R
  reach : R.Reachable C
  -- Disjoint object sets `X_i` and `Y_i` of combined cardinality `i`.
  X : Finset (Fin numObj)
  Y : Finset (Fin numObj)
  disj : Disjoint X Y
  card_union : (X ∪ Y).card = i
  -- Covering process set `S_i ⊆ P \ P_i`.
  S : Finset (Fin n)
  sub_PminusPi : ∀ p ∈ S, inPminusPi i p
  -- Property (a): `Q` is bivalent in `C_i`.
  biv : BivalentQ R C
  -- Property (b): `S_i` covers `Y_i` in `C_i`.
  covers : Covers R C S Y
  -- Property (c): any `(Q ∪ P_i)`-only execution `lam` changing an object in `X_i` makes `Q` univalent.
  prop_c : ∀ lam : List (Fin n), ProcOnly (inQorPi i) lam →
    (∃ o ∈ X, ObjChangesAlong R C lam o) → IsUnivalentQ R (R.exec C lam)
  -- Property (d): for any `(Q ∪ P_i)`-only execution `lam` and block swap `β` of `S_i`, if `β`
  -- changes some object in `Y_i` when applied in `C_i lam`, then `Q` is univalent in `C_i lam β`.
  prop_d : ∀ (lam β : List (Fin n)), ProcOnly (inQorPi i) lam → IsBlockSwap S β →
    (∃ o ∈ Y, (R.exec (R.exec C lam) β).objVal o ≠ (R.exec C lam).objVal o) →
    IsUnivalentQ R (R.exec (R.exec C lam) β)

/-- **Claim 17 (Ovens 2023):** Under `BinarySwapInv R i`, if `γ` is a `Q`-only execution from `C_i`
making `Q` bivalent in `C_i γ β_i`, `j` is the critical prefix index of `Lemma 14` for `p_i`
starting from `C_i γ`, and `p_i` is poised to access `B ∈ Y_i` after `δ_j`, then the value written
to `B` by `β_i` equals `value(B, C_i γ δ_j)`. -/
theorem claim17_covered_value_eq {n numObj i : ℕ} {initObj : Fin numObj → Bool}
    (R : ReadableSwapAlgo n numObj Bool initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus)
    (hi : i + 2 < n) (inv : BinarySwapInv R i)
    {γ β : List (Fin n)} (hγQ : ProcOnly inQ γ) (hβ : IsBlockSwap inv.S β)
    (hbiv_γβ : BivalentQ R (R.exec (R.exec inv.C γ) β))
    {j : ℕ}
    (hpartA : ∀ j' ≤ j, ∃ α : List (Fin n),
      ProcOnly (inQorPi i) α ∧ BivalentQ R (R.exec (R.exec inv.C γ) α) ∧
      R.traceOfProc (procPi hi) (R.exec inv.C γ) α =
        R.traceOfProc (procPi hi) (R.exec inv.C γ) (List.replicate j' (procPi hi)))
    {B : Fin numObj} (hBY : B ∈ inv.Y) :
    (R.exec (R.exec inv.C γ) β).objVal B =
      (R.exec (R.exec inv.C γ) (List.replicate j (procPi hi))).objVal B := by
  let pi := procPi hi
  let Cγ := R.exec inv.C γ
  let v := (R.exec Cγ (List.replicate j pi)).objVal B
  by_contra hne
  have hγ_only : ProcOnly (inQorPi i) γ := procOnly_mono (fun _ h => Or.inl h) hγQ
  have hcov_γ : Covers R Cγ inv.S inv.Y :=
    inv.covers.of_exec_disjoint (fun p hp hmem => inv.covers.sub_P p hp (hγQ p hmem))
  -- If `Cγ.objVal B = v`, then `β` changes `B` when applied in `Cγ`, contradicting `(d)` on `γ`!
  by_cases hCγv : Cγ.objVal B = v
  · have hchg : (R.exec Cγ β).objVal B ≠ Cγ.objVal B := by rw [hCγv]; exact hne
    exact inv.prop_d γ β hγ_only hβ ⟨B, hBY, hchg⟩ hbiv_γβ
  · -- Otherwise `Cγ.objVal B ≠ v`, so `p_i` executes `Swap(B, v)` at some step `t < j` of `δ_j`!
    obtain ⟨t, htj, hpo_t⟩ := exists_swap_step_of_solo_val_ne R Cγ pi B v j rfl hCγv
    obtain ⟨α_t, hα_t_only, hbiv_αt, htr_t⟩ := hpartA t (Nat.le_of_lt htj)
    have hst_t : (R.exec Cγ α_t).procState pi = (R.exec Cγ (List.replicate t pi)).procState pi :=
      R.exec_procState_eq_of_trace_eq rfl htr_t
    have hpo_αt : poisedOp R (R.exec Cγ α_t) pi = some (B, .swap v) := by
      rw [poisedOp_eq_of_procState_eq R hst_t]; exact hpo_t
    -- Apply `Lemma 13` to `Cγ α_t` with `S = inv.S`!
    have hcov_αt : Covers R (R.exec Cγ α_t) inv.S inv.Y :=
      hcov_γ.of_exec_disjoint (fun p hp hmem =>
        inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hp) (hα_t_only p hmem))
    have hreach_αt : R.Reachable (R.exec Cγ α_t) :=
      R.reachable_exec (R.reachable_exec inv.reach γ) α_t
    obtain ⟨γ', hγ'Q, hbiv_β⟩ := lemma13_blockSwap_bivalentQ R hn hsol hreach_αt hbiv_αt hcov_αt hβ
    -- Show `Q` is ALSO bivalent in `Cγ α_t γ' [pi] β` because `β` overwrites `B ∈ Y_i`!
    let Cmid := R.exec (R.exec Cγ α_t) γ'
    have hpi_not_γ' : pi ∉ γ' := fun h => (procPi_mem_inQorPi hi).2.2 (hγ'Q pi h)
    have hpo_mid : poisedOp R Cmid pi = some (B, .swap v) := by
      rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ' hpi_not_γ')]
      exact hpo_αt
    have hcov_mid : Covers R Cmid inv.S inv.Y :=
      hcov_αt.of_exec_disjoint (fun p hp hmem => inv.covers.sub_P p hp (hγ'Q p hmem))
    have hpi_not_S : pi ∉ inv.S := fun h =>
      inPminusPi_disjoint_inQorPi (inv.sub_PminusPi pi h) (procPi_mem_inQorPi hi).1
    have hcov_mid_pi : Covers R (R.step Cmid pi) inv.S inv.Y :=
      hcov_mid.of_exec_disjoint (α := [pi]) (fun p hp hmem =>
        hpi_not_S ((List.mem_singleton.1 hmem) ▸ hp))
    have hQ_eq : ∀ q, inQ q → (R.exec Cmid β).procState q = (R.exec (R.step Cmid pi) β).procState q := by
      intro q hq
      have hpi_notQ : ¬ inQ pi := (procPi_mem_inQorPi hi).2.2
      rw [procState_exec_blockSwap_Q R hcov_mid hβ hq,
          procState_exec_blockSwap_Q R hcov_mid_pi hβ hq,
          R.step_procState_ne Cmid pi (fun heq => hpi_notQ (heq ▸ hq))]
    have hO_eq : ∀ o, (R.exec Cmid β).objVal o = (R.exec (R.step Cmid pi) β).objVal o := by
      intro o
      by_cases hoY : o ∈ inv.Y
      · obtain ⟨p, hpS, w, hco⟩ := hcov_mid.surj_obj o hoY
        have hppi : p ≠ pi := fun heq => hpi_not_S (heq ▸ hpS)
        have hco' : CoversObj R (R.step Cmid pi) p o w := by
          unfold CoversObj
          rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne Cmid pi hppi)]
          exact hco
        rw [val_exec_blockSwap_covered R hcov_mid hβ hpS hco,
            val_exec_blockSwap_covered R hcov_mid_pi hβ hpS hco']
      · have hoB : o ≠ B := fun heq => hoY (heq ▸ hBY)
        rw [val_exec_blockSwap_uncovered R hcov_mid hβ hoY,
            val_exec_blockSwap_uncovered R hcov_mid_pi hβ hoY,
            objVal_step_readableSwap, hpo_mid]
        simp [hoB]
    have hbiv_pi_β : BivalentQ R (R.exec (R.step Cmid pi) β) :=
      bivalentQ_of_indist R hQ_eq hO_eq hbiv_β
    -- Compute values of `B` before and after `β` from `R.step Cmid pi`!
    have hval_before : (R.step Cmid pi).objVal B = v := by
      rw [objVal_step_readableSwap, hpo_mid]; simp only [↓reduceIte]
    have hval_after : (R.exec (R.step Cmid pi) β).objVal B = (R.exec Cγ β).objVal B := by
      obtain ⟨p, hpS, w, hco_γ⟩ := hcov_γ.surj_obj B hBY
      have hp_not_αt : p ∉ α_t := fun h =>
        inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS) (hα_t_only p h)
      have hp_not_γ' : p ∉ γ' := fun h => inv.covers.sub_P p hpS (hγ'Q p h)
      have hppi : p ≠ pi := fun heq => hpi_not_S (heq ▸ hpS)
      have hco_step : CoversObj R (R.step Cmid pi) p B w := by
        unfold CoversObj
        rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne Cmid pi hppi),
            poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ' hp_not_γ'),
            poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ α_t hp_not_αt)]
        exact hco_γ
      rw [val_exec_blockSwap_covered R hcov_mid_pi hβ hpS hco_step,
          val_exec_blockSwap_covered R hcov_γ hβ hpS hco_γ]
    -- Apply IH `(d)` to `lam := γ ++ α_t ++ γ' ++ [pi]`!
    let lam := γ ++ α_t ++ γ' ++ [pi]
    have hlam_only : ProcOnly (inQorPi i) lam := by
      rw [procOnly_append, procOnly_append, procOnly_append]
      exact ⟨⟨⟨hγ_only, hα_t_only⟩, procOnly_mono (fun _ h => Or.inl h) hγ'Q⟩,
        fun q hq => by rw [List.mem_singleton.1 hq]; exact (procPi_mem_inQorPi hi).1⟩
    have hexec_eq : R.exec inv.C lam = R.step Cmid pi := by
      simp [lam, Cmid, Cγ, R.exec_append]
    have huni := inv.prop_d lam β hlam_only hβ ⟨B, hBY, by
      rw [hexec_eq, hval_before, hval_after]
      exact hne⟩
    rw [hexec_eq] at huni
    exact huni hbiv_pi_β

/-- **Lemma 16 (Ovens 2023):** For every `i ≤ n - 2`, an `n`-process obstruction-free binary
consensus algorithm from `numObj` readable binary swap objects admits `BinarySwapInv R i`.
Includes explicit Case 2 `Y_i`-modification split between IH `(d)` and the contrapositive of
`Observation 15`. -/
theorem lemma16_binary_induction {n numObj : ℕ} {initObj : Fin numObj → Bool}
    (R : ReadableSwapAlgo n numObj Bool initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus) :
    ∀ i ≤ n - 2, Nonempty (BinarySwapInv R i) := by
  intro i
  induction i with
  | zero =>
    intro _
    let C0 := R.initConfig (bivalentInitInput hn)
    have hbiv0 : BivalentQ R C0 :=
      observation12_init_bivalentQ R hn hsol (bivalentInitInput hn)
        (by simp [bivalentInitInput])
        (by
          have hne : procQ1 hn ≠ procQ0 hn := by
            intro h; have := congrArg Fin.val h; simp [procQ0, procQ1] at this
          simp [bivalentInitInput, hne])
    refine ⟨{
      C := C0
      reach := R.reachable_init _
      X := ∅
      Y := ∅
      disj := Finset.disjoint_empty_left ∅
      card_union := by simp
      S := ∅
      sub_PminusPi := fun _ h => False.elim (by cases h)
      biv := hbiv0
      covers := {
        sub_P := fun _ h => False.elim (by cases h)
        poised_swap := fun _ h => False.elim (by cases h)
        inj_obj := fun _ h => False.elim (by cases h)
        surj_obj := fun _ h => False.elim (by cases h)
      }
      prop_c := fun _ _ ⟨_, ho, _⟩ => False.elim (by cases ho)
      prop_d := fun _ _ _ _ ⟨_, ho, _⟩ => False.elim (by cases ho)
    }⟩
  | succ i ih =>
    intro hi_le
    obtain ⟨inv⟩ := ih (Nat.le_of_succ_le hi_le)
    have hi : i + 2 < n := by omega
    let pi := procPi hi
    obtain ⟨β, hβ⟩ := exists_isBlockSwap inv.S
    -- Apply `Lemma 13` to get `Q`-only `γ` with `Q` bivalent in `C_i γ β` (and `C_i γ`!).
    obtain ⟨γ, hγQ, hbiv_γβ⟩ := lemma13_blockSwap_bivalentQ R hn hsol inv.reach inv.biv inv.covers hβ
    have hγ_only : ProcOnly (inQorPi i) γ := procOnly_mono (fun _ h => Or.inl h) hγQ
    let Cγ := R.exec inv.C γ
    have hCγ_reach : R.Reachable Cγ := R.reachable_exec inv.reach γ
    have hcov_γ : Covers R Cγ inv.S inv.Y :=
      inv.covers.of_exec_disjoint (fun p hp hmem => inv.covers.sub_P p hp (hγQ p hmem))
    -- By IH `(d)`, `β` changes NO object in `Y_i` when applied in `C_i γ`, so `Observation 15`
    -- gives `Q` bivalent in `C_i γ`!
    have hβ_unch_γ : ∀ o ∈ inv.Y, Cγ.objVal o = (R.exec Cγ β).objVal o := by
      intro o hoY
      by_contra hne
      exact inv.prop_d γ β hγ_only hβ ⟨o, hoY, Ne.symm hne⟩ hbiv_γβ
    have hbiv_γ : BivalentQ R Cγ :=
      observation15_blockSwap_unchanged_bivalent R hcov_γ hβ hbiv_γβ hβ_unch_γ
    -- Apply `Lemma 14` to `C = C' = C_i γ`!
    obtain ⟨r, j, _, _, _, _, hpartA, _, hpartB, hpartC⟩ :=
      lemma14_critical_prefix R hsol hi hCγ_reach hCγ_reach hbiv_γ rfl
    obtain ⟨α_j, hα_j_only, hbiv_next, htr_j⟩ := hpartA j le_rfl
    let Cnext := R.exec Cγ α_j
    have hCnext_reach : R.Reachable Cnext := R.reachable_exec hCγ_reach α_j
    -- By `lemma14_critical_step_is_shared`, `p_i` is poised on some `(B, d)` in `C_i γ δ_j`.
    obtain ⟨B, op, hpo_j⟩ := lemma14_critical_step_is_shared R hα_j_only hbiv_next htr_j hpartC
    let Cδj := R.exec Cγ (List.replicate j pi)
    let v : Bool := Cδj.objVal B
    have hcov_next : Covers R Cnext inv.S inv.Y :=
      hcov_γ.of_exec_disjoint (fun p hp hmem =>
        inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hp) (hα_j_only p hmem))
    have hst_j : Cnext.procState pi = Cδj.procState pi :=
      R.exec_procState_eq_of_trace_eq rfl htr_j
    have hpo_next : poisedOp R Cnext pi = some (B, op) := by
      rw [poisedOp_eq_of_procState_eq R hst_j]; exact hpo_j
    -- Helper: `C_i γ` and `C_i γ α_j` preserve `B ∉ Y_i` once we apply `Claim 17` + `Lemma 13`.
    -- Split into Case 1 (`value(B, Cδj d) = v`) and Case 2 (`value(B, Cδj d) ≠ v`).
    by_cases hcase1 : (R.step Cδj pi).objVal B = v
    · -- **Case 1:** `d` does NOT change `B` (`Read` or `Swap(B, v)`).
      -- First prove `B ∉ inv.X`:
      have hBnotX : B ∉ inv.X := by
        intro hBX
        have hCnext_ne : Cnext.objVal B ≠ v := by
          intro heq
          have huni := hpartC α_j [] [] hα_j_only htr_j (procOnly_nil _) (procOnly_nil _)
            (fun B' op' h => by
              have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
              rcases hpair with ⟨rfl, rfl⟩
              exact ⟨hcase1.symm, heq⟩)
          exact huni hbiv_next
        have hchg_αj : ObjChangesAlong R Cγ α_j B := by
          by_cases hCγv : Cγ.objVal B = v
          · exact objChangesAlong_of_end_ne R Cγ α_j B (by rw [hCγv]; exact hCnext_ne)
          · obtain ⟨t, htj, hpo_t⟩ := exists_swap_step_of_solo_val_ne R Cγ pi B v j rfl hCγv
            have htlen : t < (List.replicate j pi).length := by simp [htj]
            have hget : (List.replicate j pi)[t]'htlen = pi := List.getElem_replicate htlen
            have hpo_t' : poisedOp R (R.exec Cγ ((List.replicate j pi).take t)) pi =
                some (B, .swap v) := by
              rw [List.take_replicate, min_eq_left (Nat.le_of_lt htj)]; exact hpo_t
            obtain ⟨u, hu, _, _, hval_u⟩ :=
              exists_swap_prefix_of_trace_eq R htr_j htlen hget hpo_t'
            exact ⟨u + 1, Nat.succ_le_of_lt hu, by rw [hval_u]; exact Ne.symm hCγv⟩
        have hchg_γαj : ObjChangesAlong R inv.C (γ ++ α_j) B :=
          objChangesAlong_append_right R inv.C γ α_j B hchg_αj
        have hγαj_only : ProcOnly (inQorPi i) (γ ++ α_j) :=
          (procOnly_append _ _ _).2 ⟨hγ_only, hα_j_only⟩
        have huni := inv.prop_c (γ ++ α_j) hγαj_only ⟨B, hBX, hchg_γαj⟩
        rw [R.exec_append] at huni
        exact huni hbiv_next
      -- Second prove `B ∉ inv.Y`:
      have hBnotY : B ∉ inv.Y := by
        intro hBY
        have hclaim17 : (R.exec Cγ β).objVal B = v :=
          claim17_covered_value_eq R hn hsol hi inv hγQ hβ hbiv_γβ hpartA hBY
        obtain ⟨γ'', hγ''Q, hbiv_γ''β⟩ :=
          lemma13_blockSwap_bivalentQ R hn hsol hCnext_reach hbiv_next hcov_next hβ
        have hlam_only : ProcOnly (inQorPi i) (γ ++ α_j ++ γ'') := by
          rw [procOnly_append, procOnly_append]
          exact ⟨⟨hγ_only, hα_j_only⟩, procOnly_mono (fun _ h => Or.inl h) hγ''Q⟩
        have hcov_γ'' : Covers R (R.exec Cnext γ'') inv.S inv.Y :=
          hcov_next.of_exec_disjoint (fun p hp hmem => inv.covers.sub_P p hp (hγ''Q p hmem))
        have hunch_γ'' : ∀ o ∈ inv.Y,
            (R.exec Cnext γ'').objVal o = (R.exec (R.exec Cnext γ'') β).objVal o := by
          intro o hoY
          by_contra hne
          have huni := inv.prop_d (γ ++ α_j ++ γ'') β hlam_only hβ
            ⟨o, hoY, by simpa [Cnext, Cγ, R.exec_append] using Ne.symm hne⟩
          simp only [R.exec_append] at huni
          exact huni hbiv_γ''β
        have hbiv_γ'' : BivalentQ R (R.exec Cnext γ'') :=
          observation15_blockSwap_unchanged_bivalent R hcov_γ'' hβ hbiv_γ''β hunch_γ''
        have hval_B : (R.exec Cnext γ'').objVal B = v := by
          rw [hunch_γ'' B hBY]
          obtain ⟨p, hpS, w, hco_γ⟩ := hcov_γ.surj_obj B hBY
          have hp_not_αj : p ∉ α_j := fun h =>
            inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS) (hα_j_only p h)
          have hp_not_γ'' : p ∉ γ'' := fun h => inv.covers.sub_P p hpS (hγ''Q p h)
          have hco_γ'' : CoversObj R (R.exec Cnext γ'') p B w := by
            unfold CoversObj
            rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ'' hp_not_γ''),
                poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ α_j hp_not_αj)]
            exact hco_γ
          rw [val_exec_blockSwap_covered R hcov_γ'' hβ hpS hco_γ'',
              ← val_exec_blockSwap_covered R hcov_γ hβ hpS hco_γ, hclaim17]
        have huni := hpartC α_j γ'' [] hα_j_only htr_j
          (procOnly_mono (fun _ h => Or.inl h) hγ''Q) (procOnly_nil _)
          (fun B' op' h => by
            have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
            rcases hpair with ⟨rfl, rfl⟩
            exact ⟨hcase1.symm, hval_B⟩)
        simp only [List.append_nil] at huni
        exact huni hbiv_γ''
      -- Assemble stage `i + 1`: `X_{i+1} = insert B X_i`, `Y_{i+1} = Y_i`, `S_{i+1} = S_i`!
      have hBnotU : B ∉ inv.X ∪ inv.Y := by simp [hBnotX, hBnotY]
      refine ⟨{
        C := Cnext
        reach := hCnext_reach
        X := insert B inv.X
        Y := inv.Y
        disj := Finset.disjoint_insert_left.2 ⟨hBnotY, inv.disj⟩
        card_union := by
          rw [Finset.insert_union, Finset.card_insert_of_notMem hBnotU, inv.card_union]
        S := inv.S
        sub_PminusPi := fun p hp => inPminusPi_mono (inv.sub_PminusPi p hp)
        biv := hbiv_next
        covers := hcov_next
        prop_c := fun lam' hlam' ⟨o, hoX, hchg⟩ => by
          have hlam'_i : ProcOnly (inQorPi i) lam' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam'
          rcases Finset.mem_insert.1 hoX with rfl | hoXi
          · -- `o = B`: binary change along `lam'` visits `v`, so `Lemma 14(c)` gives univalence!
            obtain ⟨k, hk, hval_k⟩ :=
              exists_prefix_val_eq_of_objChangesAlong_bool R hchg v
            have htake_only : ProcOnly (inQorPi (i + 1)) (lam'.take k) :=
              fun p hp => hlam' p (List.mem_of_mem_take hp)
            have hdrop_only : ProcOnly (inQorPi (i + 1)) (lam'.drop k) :=
              fun p hp => hlam' p (List.mem_of_mem_drop hp)
            have huni := hpartC α_j (lam'.take k) (lam'.drop k) hα_j_only htr_j
              htake_only hdrop_only
              (fun B' op' h => by
                have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
                rcases hpair with ⟨rfl, rfl⟩
                exact ⟨hcase1.symm, hval_k⟩)
            simpa [Cnext, List.take_append_drop] using huni
          · have hfull_only : ProcOnly (inQorPi i) ((γ ++ α_j) ++ lam') :=
              (procOnly_append _ _ _).2 ⟨(procOnly_append _ _ _).2 ⟨hγ_only, hα_j_only⟩, hlam'_i⟩
            have hchg_full : ObjChangesAlong R inv.C ((γ ++ α_j) ++ lam') o :=
              objChangesAlong_append_right R inv.C (γ ++ α_j) lam' o
                (by simpa [Cnext, Cγ, R.exec_append] using hchg)
            have huni := inv.prop_c ((γ ++ α_j) ++ lam') hfull_only ⟨o, hoXi, hchg_full⟩
            simpa [Cnext, Cγ, R.exec_append] using huni
        prop_d := fun lam' β' hlam' hβ' hchg => by
          have hlam'_i : ProcOnly (inQorPi i) lam' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam'
          have hfull_only : ProcOnly (inQorPi i) (γ ++ α_j ++ lam') := by
            rw [procOnly_append, procOnly_append]
            exact ⟨⟨hγ_only, hα_j_only⟩, hlam'_i⟩
          have huni := inv.prop_d (γ ++ α_j ++ lam') β' hfull_only hβ'
            (by simpa [Cnext, Cγ, R.exec_append] using hchg)
          simpa [Cnext, Cγ, R.exec_append] using huni
      }⟩
    · -- **Case 2:** `d` changes `B` when applied in `Cδj`, so `op = .swap (!v)`!
      have hop_swap : op = .swap (!v) := by
        have hstep_val := objVal_step_readableSwap R Cδj pi B
        rw [hpo_j] at hstep_val
        cases op with
        | read => exact False.elim (hcase1 hstep_val)
        | swap w =>
          simp only [↓reduceIte] at hstep_val
          rw [hstep_val] at hcase1
          have hneq_bool : ∀ (a b : Bool), a ≠ b → a = !b := by decide
          exact congrArg ReadableSwapOp.swap (hneq_bool w v hcase1)
      subst hop_swap
      have hpo_next_cov : CoversObj R Cnext pi B (!v) := hpo_next
      -- First prove `B ∉ inv.X`:
      have hBnotX : B ∉ inv.X := by
        intro hBX
        have hcov_pi : Covers R Cnext {pi} {B} :=
          covers_singleton R (procPi_mem_inQorPi hi).2.2 hpo_next_cov
        obtain ⟨γ_i, hγiQ, hbiv_γi⟩ :=
          lemma13_blockSwap_bivalentQ R hn hsol hCnext_reach hbiv_next hcov_pi
            (isBlockSwap_singleton pi)
        let lam_full := γ ++ α_j ++ γ_i ++ [pi]
        have hlam_only : ProcOnly (inQorPi i) lam_full := by
          rw [procOnly_append, procOnly_append, procOnly_append]
          exact ⟨⟨⟨hγ_only, hα_j_only⟩, procOnly_mono (fun _ h => Or.inl h) hγiQ⟩,
            fun q hq => by rw [List.mem_singleton.1 hq]; exact (procPi_mem_inQorPi hi).1⟩
        have hno_chg : ¬ ObjChangesAlong R inv.C lam_full B := fun hchg => by
          have huni := inv.prop_c lam_full hlam_only ⟨B, hBX, hchg⟩
          simp only [lam_full, R.exec_append] at huni
          exact huni hbiv_γi
        have hpi_not_γi : pi ∉ γ_i := fun h => (procPi_mem_inQorPi hi).2.2 (hγiQ pi h)
        have hpo_γi : poisedOp R (R.exec Cnext γ_i) pi = some (B, .swap (!v)) := by
          rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ_i hpi_not_γi)]
          exact hpo_next
        have hval_end : (R.exec inv.C lam_full).objVal B = !v := by
          have : R.exec inv.C lam_full = R.step (R.exec Cnext γ_i) pi := by
            simp [lam_full, Cnext, Cγ, R.exec_append]
          rw [this, objVal_step_readableSwap, hpo_γi]
          simp only [↓reduceIte]; rfl
        have hC_val : inv.C.objVal B = !v := by
          have h := objVal_eq_of_not_objChangesAlong R hno_chg (k := lam_full.length) le_rfl
          rw [List.take_length, hval_end] at h
          exact h.symm
        have hCγ_val : Cγ.objVal B = !v := by
          have h := objVal_eq_of_not_objChangesAlong R hno_chg
            (k := γ.length) (by simp [lam_full, List.length_append])
          have htake : lam_full.take γ.length = γ := by
            simp only [lam_full, List.append_assoc]
            rw [List.take_append_of_le_length le_rfl, List.take_length]
          rw [htake] at h
          exact h.trans hC_val
        -- Since `Cγ.objVal B = !v ≠ v = Cδj.objVal B`, `p_i` applied `Swap(B, v)` during `δ_j`,
        -- hence during `α_j`, contradicting `¬ ObjChangesAlong R inv.C lam_full B`!
        have hCγ_ne : Cγ.objVal B ≠ v := by rw [hCγ_val]; exact Bool.not_ne_self v
        obtain ⟨t, htj, hpo_t⟩ := exists_swap_step_of_solo_val_ne R Cγ pi B v j rfl hCγ_ne
        have htlen : t < (List.replicate j pi).length := by simp [htj]
        have hget : (List.replicate j pi)[t]'htlen = pi := List.getElem_replicate htlen
        have hpo_t' : poisedOp R (R.exec Cγ ((List.replicate j pi).take t)) pi =
            some (B, .swap v) := by
          rw [List.take_replicate, min_eq_left (Nat.le_of_lt htj)]; exact hpo_t
        obtain ⟨u, hu, _, _, hval_u⟩ :=
          exists_swap_prefix_of_trace_eq R htr_j htlen hget hpo_t'
        have hchg_u : ObjChangesAlong R inv.C lam_full B := by
          refine ⟨γ.length + (u + 1), by
            simp only [lam_full, List.length_append, List.length_singleton]; omega, ?_⟩
          have htake : lam_full.take (γ.length + (u + 1)) = γ ++ α_j.take (u + 1) := by
            simp only [lam_full, List.append_assoc]
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left,
                List.take_append_of_le_length (Nat.succ_le_of_lt hu)]
          rw [htake, R.exec_append, hval_u, hC_val]
          exact (Bool.not_ne_self v).symm
        exact hno_chg hchg_u
      -- Second prove `B ∉ inv.Y`:
      have hBnotY : B ∉ inv.Y := by
        intro hBY
        have hclaim17 : (R.exec Cγ β).objVal B = v :=
          claim17_covered_value_eq R hn hsol hi inv hγQ hβ hbiv_γβ hpartA hBY
        obtain ⟨γ'', hγ''Q, hbiv_γ''β⟩ :=
          lemma13_blockSwap_bivalentQ R hn hsol hCnext_reach hbiv_next hcov_next hβ
        let Cmid := R.exec Cnext γ''
        have hpi_not_γ'' : pi ∉ γ'' := fun h => (procPi_mem_inQorPi hi).2.2 (hγ''Q pi h)
        have hpo_mid : poisedOp R Cmid pi = some (B, .swap (!v)) := by
          rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ'' hpi_not_γ'')]
          exact hpo_next
        have hcov_mid : Covers R Cmid inv.S inv.Y :=
          hcov_next.of_exec_disjoint (fun p hp hmem => inv.covers.sub_P p hp (hγ''Q p hmem))
        have hpi_not_S : pi ∉ inv.S := fun h =>
          inPminusPi_disjoint_inQorPi (inv.sub_PminusPi pi h) (procPi_mem_inQorPi hi).1
        have hcov_mid_pi : Covers R (R.step Cmid pi) inv.S inv.Y :=
          hcov_mid.of_exec_disjoint (α := [pi]) (fun p hp hmem =>
            hpi_not_S ((List.mem_singleton.1 hmem) ▸ hp))
        -- `Cmid β` and `Cmid [pi] β` have identical object values and `Q` states!
        have hQ_eq : ∀ q, inQ q → (R.exec Cmid β).procState q =
            (R.exec (R.step Cmid pi) β).procState q := by
          intro q hq
          have hpi_notQ : ¬ inQ pi := (procPi_mem_inQorPi hi).2.2
          rw [procState_exec_blockSwap_Q R hcov_mid hβ hq,
              procState_exec_blockSwap_Q R hcov_mid_pi hβ hq,
              R.step_procState_ne Cmid pi (fun heq => hpi_notQ (heq ▸ hq))]
        have hO_eq : ∀ o, (R.exec Cmid β).objVal o = (R.exec (R.step Cmid pi) β).objVal o := by
          intro o
          by_cases hoY : o ∈ inv.Y
          · obtain ⟨p, hpS, w, hco⟩ := hcov_mid.surj_obj o hoY
            have hppi : p ≠ pi := fun heq => hpi_not_S (heq ▸ hpS)
            have hco' : CoversObj R (R.step Cmid pi) p o w := by
              unfold CoversObj
              rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne Cmid pi hppi)]
              exact hco
            rw [val_exec_blockSwap_covered R hcov_mid hβ hpS hco,
                val_exec_blockSwap_covered R hcov_mid_pi hβ hpS hco']
          · have hoB : o ≠ B := fun heq => hoY (heq ▸ hBY)
            rw [val_exec_blockSwap_uncovered R hcov_mid hβ hoY,
                val_exec_blockSwap_uncovered R hcov_mid_pi hβ hoY,
                objVal_step_readableSwap, hpo_mid]
            simp [hoB]
        have hbiv_pi_β : BivalentQ R (R.exec (R.step Cmid pi) β) :=
          bivalentQ_of_indist R hQ_eq hO_eq hbiv_γ''β
        -- Compute values of `B` in `R.step Cmid pi` (`!v`) vs after `β` (`v`)!
        have hval_before : (R.step Cmid pi).objVal B = !v := by
          rw [objVal_step_readableSwap, hpo_mid]; simp only [↓reduceIte]; rfl
        have hval_after : (R.exec (R.step Cmid pi) β).objVal B = v := by
          obtain ⟨p, hpS, w, hco_γ⟩ := hcov_γ.surj_obj B hBY
          have hp_not_αj : p ∉ α_j := fun h =>
            inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS) (hα_j_only p h)
          have hp_not_γ'' : p ∉ γ'' := fun h => inv.covers.sub_P p hpS (hγ''Q p h)
          have hppi : p ≠ pi := fun heq => hpi_not_S (heq ▸ hpS)
          have hco_step : CoversObj R (R.step Cmid pi) p B w := by
            unfold CoversObj
            rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne Cmid pi hppi),
                poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ'' hp_not_γ''),
                poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ α_j hp_not_αj)]
            exact hco_γ
          rw [val_exec_blockSwap_covered R hcov_mid_pi hβ hpS hco_step,
              ← val_exec_blockSwap_covered R hcov_γ hβ hpS hco_γ, hclaim17]
        let lam_full := γ ++ α_j ++ γ'' ++ [pi]
        have hlam_only : ProcOnly (inQorPi i) lam_full := by
          rw [procOnly_append, procOnly_append, procOnly_append]
          exact ⟨⟨⟨hγ_only, hα_j_only⟩, procOnly_mono (fun _ h => Or.inl h) hγ''Q⟩,
            fun q hq => by rw [List.mem_singleton.1 hq]; exact (procPi_mem_inQorPi hi).1⟩
        have hexec_eq : R.exec inv.C lam_full = R.step Cmid pi := by
          simp [lam_full, Cmid, Cnext, Cγ, R.exec_append]
        have huni := inv.prop_d lam_full β hlam_only hβ ⟨B, hBY, by
          rw [hexec_eq, hval_before, hval_after]
          exact (Bool.not_ne_self v).symm⟩
        rw [hexec_eq] at huni
        exact huni hbiv_pi_β
      -- Assemble stage `i + 1`: `X_{i+1} = X_i`, `Y_{i+1} = insert B Y_i`, `S_{i+1} = insert pi S_i`!
      have hBnotU : B ∉ inv.X ∪ inv.Y := by simp [hBnotX, hBnotY]
      have hpi_not_S : pi ∉ inv.S := fun h =>
        inPminusPi_disjoint_inQorPi (inv.sub_PminusPi pi h) (procPi_mem_inQorPi hi).1
      refine ⟨{
        C := Cnext
        reach := hCnext_reach
        X := inv.X
        Y := insert B inv.Y
        disj := Finset.disjoint_insert_right.2 ⟨hBnotX, inv.disj⟩
        card_union := by
          rw [Finset.union_insert, Finset.card_insert_of_notMem hBnotU, inv.card_union]
        S := insert pi inv.S
        sub_PminusPi := fun p hp => by
          rcases Finset.mem_insert.1 hp with rfl | hpS
          · exact procPi_inPminusPi_succ hi
          · exact inPminusPi_mono (inv.sub_PminusPi p hpS)
        biv := hbiv_next
        covers := covers_insert_fresh hcov_next (procPi_mem_inQorPi hi).2.2 hBnotY hpo_next_cov
        prop_c := fun lam' hlam' ⟨o, hoX, hchg⟩ => by
          have hlam'_i : ProcOnly (inQorPi i) lam' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam'
          have hfull_only : ProcOnly (inQorPi i) ((γ ++ α_j) ++ lam') :=
            (procOnly_append _ _ _).2 ⟨(procOnly_append _ _ _).2 ⟨hγ_only, hα_j_only⟩, hlam'_i⟩
          have hchg_full : ObjChangesAlong R inv.C ((γ ++ α_j) ++ lam') o :=
            objChangesAlong_append_right R inv.C (γ ++ α_j) lam' o
              (by simpa [Cnext, Cγ, R.exec_append] using hchg)
          have huni := inv.prop_c ((γ ++ α_j) ++ lam') hfull_only ⟨o, hoX, hchg_full⟩
          simpa [Cnext, Cγ, R.exec_append] using huni
        prop_d := fun lam' β_new hlam' hβ_new ⟨o_chg, ho_mem, ho_neq⟩ => by
          -- Explicit `Y_i`-modification split: IH `(d)` vs `Lemma 14(b)` + contrapositive of `Obs 15`!
          let C1 := R.exec Cnext lam'
          have hlam'_i : ProcOnly (inQorPi i) lam' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam'
          have hpi_not_lam' : pi ∉ lam' := fun h => (procPi_mem_inQorPi hi).2.1 (hlam' pi h)
          have hcov_C1 : Covers R C1 inv.S inv.Y :=
            hcov_next.of_exec_disjoint (fun p hp hmem =>
              inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hp) (hlam'_i p hmem))
          have hpo_C1 : CoversObj R C1 pi B (!v) := by
            unfold CoversObj
            rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ lam' hpi_not_lam')]
            exact hpo_next_cov
          have hcov_C1_pi : Covers R (R.step C1 pi) inv.S inv.Y :=
            hcov_C1.of_exec_disjoint (α := [pi]) (fun p hp hmem =>
              hpi_not_S ((List.mem_singleton.1 hmem) ▸ hp))
          have hbiv_equiv := bivalentQ_blockSwap_insert_iff R hcov_C1 (procPi_mem_inQorPi hi).2.2
            hpi_not_S hBnotY hpo_C1 hβ_new hβ
          -- Reduce `IsUnivalentQ R (R.exec C1 β_new)` to `IsUnivalentQ R (R.exec (R.step C1 pi) β)`.
          suffices huni_seq : IsUnivalentQ R (R.exec (R.step C1 pi) β) by
            exact fun hb => huni_seq (hbiv_equiv.1 hb)
          by_cases hYi_chg : ∃ o ∈ inv.Y,
              (R.exec (R.step C1 pi) β).objVal o ≠ (R.step C1 pi).objVal o
          · -- Subcase 2a: `β` modifies some object in `Y_i` -> IH `(d)` on `γ ++ α_j ++ lam' ++ [pi]`!
            let lam_full := γ ++ α_j ++ lam' ++ [pi]
            have hlam_only : ProcOnly (inQorPi i) lam_full := by
              rw [procOnly_append, procOnly_append, procOnly_append]
              exact ⟨⟨⟨hγ_only, hα_j_only⟩, hlam'_i⟩,
                fun q hq => by rw [List.mem_singleton.1 hq]; exact (procPi_mem_inQorPi hi).1⟩
            have hexec_eq : R.exec inv.C lam_full = R.step C1 pi := by
              simp [lam_full, C1, Cnext, Cγ, R.exec_append]
            have huni := inv.prop_d lam_full β hlam_only hβ (by simpa [hexec_eq] using hYi_chg)
            simpa [hexec_eq] using huni
          · -- Subcase 2b: `β` modifies NO object in `Y_i` -> `B` MUST have changed, so
            -- `C1.objVal B = v`; `Lemma 14(b)` + contrapositive of `Observation 15` close!
            push Not at hYi_chg
            have hC1_B_eq_v : C1.objVal B = v := by
              have ho_eq_B : o_chg = B := by
                rcases Finset.mem_insert.1 ho_mem with rfl | hoY
                · rfl
                · -- Contradiction: `β_new` cannot change `o_chg ∈ Y_i` when `β` leaves all `Y_i` unchanged!
                  obtain ⟨p, hpS, w, hco⟩ := hcov_C1.surj_obj o_chg hoY
                  have hppi : p ≠ pi := fun heq => hpi_not_S (heq ▸ hpS)
                  have hco' : CoversObj R (R.step C1 pi) p o_chg w := by
                    unfold CoversObj
                    rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne C1 pi hppi)]
                    exact hco
                  have hval_new : (R.exec C1 β_new).objVal o_chg = w :=
                    val_exec_blockSwap_covered R
                      (covers_insert_fresh hcov_C1 (procPi_mem_inQorPi hi).2.2 hBnotY hpo_C1)
                      hβ_new (Finset.mem_insert_of_mem hpS) hco
                  have hval_β : (R.exec (R.step C1 pi) β).objVal o_chg = w :=
                    val_exec_blockSwap_covered R hcov_C1_pi hβ hpS hco'
                  have ho_ne_B : o_chg ≠ B := fun heq => hBnotY (heq ▸ hoY)
                  have hstep_o : (R.step C1 pi).objVal o_chg = C1.objVal o_chg := by
                    rw [objVal_step_readableSwap, show poisedOp R C1 pi = some (B, .swap (!v)) from hpo_C1]
                    simp [ho_ne_B]
                  have heq_w : w = C1.objVal o_chg := by
                    rw [← hval_β, hYi_chg o_chg hoY, hstep_o]
                  exact False.elim (ho_neq (hval_new.trans heq_w))
              rw [ho_eq_B] at ho_neq
              have hval_new : (R.exec C1 β_new).objVal B = !v :=
                val_exec_blockSwap_covered R
                  (covers_insert_fresh hcov_C1 (procPi_mem_inQorPi hi).2.2 hBnotY hpo_C1)
                  hβ_new (Finset.mem_insert_self pi inv.S) hpo_C1
              change (R.exec C1 β_new).objVal B ≠ C1.objVal B at ho_neq
              rw [hval_new] at ho_neq
              have hneq_bool : ∀ (a b : Bool), (!a) ≠ b → b = a := by decide
              exact hneq_bool v (C1.objVal B) ho_neq
            have huni_pi : IsUnivalentQ R (R.step C1 pi) :=
              hpartB α_j lam' hα_j_only htr_j hlam' (fun B' op' h => by
                have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
                rcases hpair with ⟨rfl, rfl⟩
                exact hC1_B_eq_v)
            exact observation15_contrapositive R hcov_C1_pi hβ huni_pi
              (fun o hoY => (hYi_chg o hoY).symm)
      }⟩

/-- **Theorem 18 (Ovens 2023):** For all `n ≥ 2`, every `n`-process obstruction-free binary
consensus algorithm from readable binary swap objects uses at least `n - 2` objects. -/
theorem theorem18_readable_binary_swap_lb {n numObj : ℕ} (hn : 2 ≤ n)
    {initObj : Fin numObj → Bool}
    (R : ReadableSwapAlgo n numObj Bool initObj)
    (hsol : R.SolvesOFBinaryConsensus) :
    n - 2 ≤ numObj := by
  obtain ⟨inv⟩ := lemma16_binary_induction R hn hsol (n - 2) le_rfl
  calc n - 2 = (inv.X ∪ inv.Y).card := inv.card_union.symm
    _ ≤ numObj := by simpa [Fintype.card_fin] using Finset.card_le_univ (inv.X ∪ inv.Y)

/-- **Corollary 19 (Obstruction-Free `0`-BB, Ovens 2023):** Using the inline Fich–Herlihy–Shavit /
Ellen–Fatourou–Ruppert historyless-by-readable-swap simulation (`0`-BB), for all `n ≥ 2`, every
`n`-process obstruction-free binary consensus algorithm from binary historyless objects uses at
least `n - 2` objects. -/
theorem corollary19_of_binary_historyless_lb {n numObj : ℕ} (hn : 2 ≤ n)
    (hObj : Fin numObj → HistorylessSpec Bool)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) Bool Bool)
    (hsol : A.SolvesOFBinaryConsensus) :
    n - 2 ≤ numObj :=
  theorem18_readable_binary_swap_lb hn
    (simulateDetHistorylessByReadableSwap hObj A)
    (simulateDetHistoryless_preserves_OFBinaryConsensus hObj A hsol)

end ReadableBinarySwapLB

/-! ## Section 3: Readable Bounded-Domain Swap Lower Bound (`Lemma 20`, `Theorem 22`, `Corollary 23`) -/

section ReadableBoundedSwapLB

/-- Inductive invariant of `Lemma 20` (Ovens 2023, Section 5.2) at stage `i ≤ n - 2` for an
`n`-process obstruction-free binary consensus algorithm `R` from `numObj` readable swap objects
over any finite domain `Dom`. -/
structure BoundedSwapInv {n numObj : ℕ} {Dom : Type} [DecidableEq Dom]
    {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj) (i : ℕ) where
  -- Reachable configuration `C_i`.
  C : DetConfig R
  reach : R.Reachable C
  -- Covering process set `S_i ⊆ P \ P_i` and covered object set `B_i`.
  S : Finset (Fin n)
  B : Finset (Fin numObj)
  sub_PminusPi : ∀ p ∈ S, inPminusPi i p
  -- Forbidden-value sets `f_i(o)` and `g_i(o)` per object.
  f : Fin numObj → Finset Dom
  g : Fin numObj → Finset Dom
  -- Property (a): `Q` is bivalent in `C_i`.
  biv : BivalentQ R C
  -- Property (b): `S_i` covers `B_i` in `C_i`.
  covers : Covers R C S B
  -- Property (c): every `p ∈ S_i` poised on `Swap(o, x)` has `x ∉ f_i(o) ∪ g_i(o)`.
  prop_c : ∀ p ∈ S, ∀ o x, CoversObj R C p o x → x ∉ f o ∪ g o
  -- Property (d): potential bound `i ≤ ∑_o (2 * |f_i(o)| + |g_i(o)|) + |S_i|`.
  prop_d : i ≤ (∑ o : Fin numObj, (2 * (f o).card + (g o).card)) + S.card
  -- Property (e): if any prefix of a `(Q ∪ P_i)`-only execution `lam` gives object `o` a value
  -- in `f_i(o)`, then `Q` is univalent in `C_i lam`.
  prop_e : ∀ lam : List (Fin n), ProcOnly (inQorPi i) lam →
    (∃ k ≤ lam.length, ∃ o : Fin numObj, (R.exec C (lam.take k)).objVal o ∈ f o) →
    IsUnivalentQ R (R.exec C lam)
  -- Property (f): if some `p ∈ P_i` is poised on `Swap(o, x)` with `x ∈ g_i(o)` in `C_i lam`,
  -- then `Q` is univalent in `C_i lam`.
  prop_f : ∀ lam : List (Fin n), ProcOnly (inQorPi i) lam →
    (∃ p : Fin n, inPi i p ∧ ∃ o x, CoversObj R (R.exec C lam) p o x ∧ x ∈ g o) →
    IsUnivalentQ R (R.exec C lam)

/-- **Claim 21 (Ovens 2023):** Under `BoundedSwapInv R i`, let `β` be a block swap of `S_i` and `j`
be the critical prefix index of `Lemma 14` for `p_i` starting from `C = C_i` and `C' = C_i β`.
Then for all `t ≤ j`, `o : Fin numObj`, and `x ∈ f_i(o) ∪ g_i(o)`, process `p_i` is NOT poised on
`Swap(o, x)` in `C_i β δ_t`. -/
theorem claim21_no_forbidden_swap {n numObj i : ℕ} {Dom : Type} [DecidableEq Dom]
    {initObj : Fin numObj → Dom} (R : ReadableSwapAlgo n numObj Dom initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus)
    (hi : i + 2 < n) (inv : BoundedSwapInv R i)
    {β : List (Fin n)} (hβ : IsBlockSwap inv.S β) {j : ℕ}
    (hpartA : ∀ j' ≤ j, ∃ α : List (Fin n),
      ProcOnly (inQorPi i) α ∧ BivalentQ R (R.exec inv.C α) ∧
      R.traceOfProc (procPi hi) inv.C α =
        R.traceOfProc (procPi hi) (R.exec inv.C β) (List.replicate j' (procPi hi))) :
    ∀ t ≤ j, ∀ (o : Fin numObj) (x : Dom), x ∈ inv.f o ∪ inv.g o →
      ¬ CoversObj R (R.exec (R.exec inv.C β) (List.replicate t (procPi hi))) (procPi hi) o x := by
  intro t htj o x hx hpo_t
  let pi := procPi hi
  have hpi_not_S : pi ∉ inv.S := fun h =>
    inPminusPi_disjoint_inQorPi (inv.sub_PminusPi pi h) (procPi_mem_inQorPi hi).1
  have hind : inv.C.procState pi = (R.exec inv.C β).procState pi :=
    (procState_exec_blockSwap_outside R hβ hpi_not_S).symm
  obtain ⟨α_t, hα_t_only, hbiv_αt, htr_t⟩ := hpartA t htj
  have hst_t : (R.exec inv.C α_t).procState pi =
      (R.exec (R.exec inv.C β) (List.replicate t pi)).procState pi :=
    R.exec_procState_eq_of_trace_eq hind htr_t
  have hpo_αt : CoversObj R (R.exec inv.C α_t) pi o x := by
    unfold CoversObj
    rw [poisedOp_eq_of_procState_eq R hst_t]
    exact hpo_t
  rcases Finset.mem_union.1 hx with hxf | hxg
  · -- `x ∈ f_i(o)`: `Lemma 13` with `S = {pi}` gives `Q`-only `γ` with `Q` bivalent in `C_i α_t γ [pi]`,
    -- contradicting IH `(e)` since `(C_i α_t γ [pi]).objVal o = x ∈ f_i(o)`!
    have hcov_pi : Covers R (R.exec inv.C α_t) {pi} {o} :=
      covers_singleton R (procPi_mem_inQorPi hi).2.2 hpo_αt
    obtain ⟨γ, hγQ, hbiv_γpi⟩ := lemma13_blockSwap_bivalentQ R hn hsol
      (R.reachable_exec inv.reach α_t) hbiv_αt hcov_pi (isBlockSwap_singleton pi)
    have hpi_not_γ : pi ∉ γ := fun h => (procPi_mem_inQorPi hi).2.2 (hγQ pi h)
    have hpo_γ : poisedOp R (R.exec (R.exec inv.C α_t) γ) pi = some (o, .swap x) := by
      rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ hpi_not_γ)]
      exact hpo_αt
    let lam := α_t ++ γ ++ [pi]
    have hlam_only : ProcOnly (inQorPi i) lam := by
      rw [procOnly_append, procOnly_append]
      exact ⟨⟨hα_t_only, procOnly_mono (fun _ h => Or.inl h) hγQ⟩,
        fun q hq => by rw [List.mem_singleton.1 hq]; exact (procPi_mem_inQorPi hi).1⟩
    have hval_o : (R.exec inv.C (lam.take lam.length)).objVal o = x := by
      rw [List.take_length]
      have hex : R.exec inv.C lam = R.step (R.exec (R.exec inv.C α_t) γ) pi := by
        simp [lam, R.exec_append]
      rw [hex, objVal_step_readableSwap, hpo_γ]
      simp only [↓reduceIte]; rfl
    have huni := inv.prop_e lam hlam_only ⟨lam.length, le_rfl, o, by rw [hval_o]; exact hxf⟩
    simp only [lam, R.exec_append] at huni
    exact huni hbiv_γpi
  · -- `x ∈ g_i(o)`: direct contradiction with IH `(f)` on `α_t`!
    have hpi_inPi : inPi i pi := by simp [inPi, pi, procPi]
    exact inv.prop_f α_t hα_t_only ⟨pi, hpi_inPi, o, x, hpo_αt, hxg⟩ hbiv_αt

/-- Helper: updating one entry of a `Finset`-valued function by inserting a fresh element increases
the `Finset.sum` of `2 * (f o).card + (g o).card` cleanly. -/
private theorem sum_update_f_insert {numObj : ℕ} {Dom : Type} [DecidableEq Dom]
    (f g : Fin numObj → Finset Dom) (Bstar : Fin numObj) (vstar : Dom)
    (hnot : vstar ∉ f Bstar) :
    (∑ o : Fin numObj, (2 * (Function.update f Bstar (insert vstar (f Bstar)) o).card + (g o).card)) =
      (∑ o : Fin numObj, (2 * (f o).card + (g o).card)) + 2 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun o => 2 * (Function.update f Bstar (insert vstar (f Bstar)) o).card + (g o).card)
    (Finset.mem_univ Bstar)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun o => 2 * (f o).card + (g o).card) (Finset.mem_univ Bstar)
  have hsum_eq :
      ∑ o ∈ Finset.univ.erase Bstar,
        (2 * (Function.update f Bstar (insert vstar (f Bstar)) o).card + (g o).card) =
      ∑ o ∈ Finset.univ.erase Bstar, (2 * (f o).card + (g o).card) := by
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 ho).1]
  rw [← h1, ← h2, hsum_eq, Function.update_self, Finset.card_insert_of_notMem hnot]
  omega

/-- Helper: updating `g Bstar` by inserting a fresh element increases the sum by `1`. -/
private theorem sum_update_g_insert {numObj : ℕ} {Dom : Type} [DecidableEq Dom]
    (f g : Fin numObj → Finset Dom) (Bstar : Fin numObj) (vstar : Dom)
    (hnot : vstar ∉ g Bstar) :
    (∑ o : Fin numObj, (2 * (f o).card + (Function.update g Bstar (insert vstar (g Bstar)) o).card)) =
      (∑ o : Fin numObj, (2 * (f o).card + (g o).card)) + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun o => 2 * (f o).card + (Function.update g Bstar (insert vstar (g Bstar)) o).card)
    (Finset.mem_univ Bstar)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun o => 2 * (f o).card + (g o).card) (Finset.mem_univ Bstar)
  have hsum_eq :
      ∑ o ∈ Finset.univ.erase Bstar,
        (2 * (f o).card + (Function.update g Bstar (insert vstar (g Bstar)) o).card) =
      ∑ o ∈ Finset.univ.erase Bstar, (2 * (f o).card + (g o).card) := by
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 ho).1]
  rw [← h1, ← h2, hsum_eq, Function.update_self, Finset.card_insert_of_notMem hnot]
  omega

/-- Helper: updating `g Bstar` by inserting any element (fresh or already present) never decreases
the sum. -/
private theorem sum_update_g_ge {numObj : ℕ} {Dom : Type} [DecidableEq Dom]
    (f g : Fin numObj → Finset Dom) (Bstar : Fin numObj) (vstar : Dom) :
    (∑ o : Fin numObj, (2 * (f o).card + (g o).card)) ≤
      (∑ o : Fin numObj, (2 * (f o).card + (Function.update g Bstar (insert vstar (g Bstar)) o).card)) := by
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases ho : o = Bstar
  · subst ho
    rw [Function.update_self]
    have := Finset.card_le_card (Finset.subset_insert vstar (g o))
    omega
  · rw [Function.update_of_ne ho]

/-- **Lemma 20 (Ovens 2023):** For every `i ≤ n - 2`, an `n`-process obstruction-free binary
consensus algorithm from `numObj` readable swap objects over finite domain `Dom` admits
`BoundedSwapInv R i`. -/
theorem lemma20_bounded_induction {n numObj : ℕ} {Dom : Type} [DecidableEq Dom]
    {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (hn : 2 ≤ n) (hsol : R.SolvesOFBinaryConsensus) :
    ∀ i ≤ n - 2, Nonempty (BoundedSwapInv R i) := by
  intro i
  induction i with
  | zero =>
    intro _
    let C0 := R.initConfig (bivalentInitInput hn)
    have hbiv0 : BivalentQ R C0 :=
      observation12_init_bivalentQ R hn hsol (bivalentInitInput hn)
        (by simp [bivalentInitInput])
        (by
          have hne : procQ1 hn ≠ procQ0 hn := by
            intro h; have := congrArg Fin.val h; simp [procQ0, procQ1] at this
          simp [bivalentInitInput, hne])
    refine ⟨{
      C := C0
      reach := R.reachable_init _
      S := ∅
      B := ∅
      sub_PminusPi := fun _ h => False.elim (by cases h)
      f := fun _ => ∅
      g := fun _ => ∅
      biv := hbiv0
      covers := {
        sub_P := fun _ h => False.elim (by cases h)
        poised_swap := fun _ h => False.elim (by cases h)
        inj_obj := fun _ h => False.elim (by cases h)
        surj_obj := fun _ h => False.elim (by cases h)
      }
      prop_c := fun _ h => False.elim (by cases h)
      prop_d := Nat.zero_le _
      prop_e := fun _ _ ⟨_, _, _, ho⟩ => False.elim (by cases ho)
      prop_f := fun _ _ ⟨_, _, _, _, _, ho⟩ => False.elim (by cases ho)
    }⟩
  | succ i ih =>
    intro hi_le
    obtain ⟨inv⟩ := ih (Nat.le_of_succ_le hi_le)
    have hi : i + 2 < n := by omega
    let pi := procPi hi
    obtain ⟨β, hβ⟩ := exists_isBlockSwap inv.S
    let Cβ := R.exec inv.C β
    have hCβ_reach : R.Reachable Cβ := R.reachable_exec inv.reach β
    have hpi_not_S : pi ∉ inv.S := fun h =>
      inPminusPi_disjoint_inQorPi (inv.sub_PminusPi pi h) (procPi_mem_inQorPi hi).1
    have hind : inv.C.procState pi = Cβ.procState pi :=
      (procState_exec_blockSwap_outside R hβ hpi_not_S).symm
    -- Apply `Lemma 14` with `C = C_i` and `C' = C_i β`!
    obtain ⟨r, j, _, _, _, _, hpartA, _, hpartB, hpartC⟩ :=
      lemma14_critical_prefix R hsol hi inv.reach hCβ_reach inv.biv hind
    obtain ⟨α_j, hα_j_only, hbiv_next, htr_j⟩ := hpartA j le_rfl
    let Cnext := R.exec inv.C α_j
    have hCnext_reach : R.Reachable Cnext := R.reachable_exec inv.reach α_j
    obtain ⟨Bstar, op, hpo_j⟩ := lemma14_critical_step_is_shared R hα_j_only hbiv_next htr_j hpartC
    let Cβδj := R.exec Cβ (List.replicate j pi)
    let vstar : Dom := Cβδj.objVal Bstar
    have hclaim21 := claim21_no_forbidden_swap R hn hsol hi inv hβ hpartA
    have hcov_next : Covers R Cnext inv.S inv.B :=
      inv.covers.of_exec_disjoint (fun p hp hmem =>
        inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hp) (hα_j_only p hmem))
    have hst_j : Cnext.procState pi = Cβδj.procState pi :=
      R.exec_procState_eq_of_trace_eq hind htr_j
    have hpo_next : poisedOp R Cnext pi = some (Bstar, op) := by
      rw [poisedOp_eq_of_procState_eq R hst_j]; exact hpo_j
    -- Split into Case 1 (`(R.step Cβδj pi).objVal Bstar = vstar`) vs Case 2 (`≠ vstar`).
    by_cases hcase1 : (R.step Cβδj pi).objVal Bstar = vstar
    · -- **Case 1:** `d` does not change `Bstar` -> add `vstar` to `f_i(Bstar)`.
      let fnext := Function.update inv.f Bstar (insert vstar (inv.f Bstar))
      -- Show `vstar ∉ inv.f Bstar` using `Claim 21`, IH `(c)`, and IH `(e)`!
      have hvstar_not_f : vstar ∉ inv.f Bstar := by
        intro hmem
        have hCβ_eq : Cβ.objVal Bstar = vstar := by
          by_contra hne
          obtain ⟨t, htj, hpo_t⟩ := exists_swap_step_of_solo_val_ne R Cβ pi Bstar vstar j rfl hne
          exact hclaim21 t (Nat.le_of_lt htj) Bstar vstar (Finset.mem_union_left _ hmem) hpo_t
        by_cases hBcov : Bstar ∈ inv.B
        · obtain ⟨p, hpS, w, hco⟩ := inv.covers.surj_obj Bstar hBcov
          have hw : w = vstar := by
            rw [← val_exec_blockSwap_covered R inv.covers hβ hpS hco]
            exact hCβ_eq
          exact inv.prop_c p hpS Bstar vstar (hw ▸ hco) (Finset.mem_union_left _ hmem)
        · have hC_eq : inv.C.objVal Bstar = vstar := by
            rw [← val_exec_blockSwap_uncovered R inv.covers hβ hBcov]
            exact hCβ_eq
          have hmem0 : (R.exec inv.C (([] : List (Fin n)).take 0)).objVal Bstar ∈ inv.f Bstar := by
            simp only [List.take_zero, DetAlgo.exec_nil]
            rw [hC_eq]; exact hmem
          have huni := inv.prop_e [] (procOnly_nil _) ⟨0, le_rfl, Bstar, hmem0⟩
          exact huni inv.biv
      -- Drop any process `p ∈ inv.S` covering `Bstar` with `vstar` (at most one by injectivity!).
      by_cases hex_drop : ∃ p ∈ inv.S, CoversObj R inv.C p Bstar vstar
      · obtain ⟨p_drop, hp_dropS, hco_drop⟩ := hex_drop
        have hco_drop_next : CoversObj R Cnext p_drop Bstar vstar := by
          unfold CoversObj
          rw [poisedOp_eq_of_procState_eq R
            (R.exec_procState_of_not_mem inv.C α_j
              (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p_drop hp_dropS)
                (hα_j_only p_drop h)))]
          exact hco_drop
        have hcard_S : (inv.S.erase p_drop).card + 1 = inv.S.card := by
          rw [Finset.card_erase_of_mem hp_dropS]
          have := Finset.card_pos.2 ⟨p_drop, hp_dropS⟩
          omega
        refine ⟨{
          C := Cnext
          reach := hCnext_reach
          S := inv.S.erase p_drop
          B := inv.B.erase Bstar
          sub_PminusPi := fun p hp =>
            inPminusPi_mono (inv.sub_PminusPi p (Finset.mem_of_mem_erase hp))
          f := fnext
          g := inv.g
          biv := hbiv_next
          covers := covers_erase_pair hcov_next hp_dropS hco_drop_next
          prop_c := fun p hp o x hco => by
            have ⟨hp_ne, hpS⟩ := Finset.mem_erase.1 hp
            have hco_C : CoversObj R inv.C p o x := by
              unfold CoversObj at hco ⊢
              rwa [poisedOp_eq_of_procState_eq R
                (R.exec_procState_of_not_mem inv.C α_j
                  (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS)
                    (hα_j_only p h)))] at hco
            have hnot_old := inv.prop_c p hpS o x hco_C
            by_cases ho : o = Bstar
            · subst ho
              exact False.elim (hp_ne (inv.covers.inj_obj p hpS p_drop hp_dropS o x vstar hco_C hco_drop))
            · simp only [fnext, Function.update_of_ne ho]
              exact hnot_old
          prop_d := by
            have hsum := sum_update_f_insert inv.f inv.g Bstar vstar hvstar_not_f
            have hpd := inv.prop_d
            dsimp only [fnext]
            omega
          prop_e := fun lam'' hlam'' ⟨k, hk, o, hmem⟩ => by
            have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
            by_cases ho : o = Bstar
            · subst ho
              simp only [fnext, Function.update_self] at hmem
              have hmem' : ((R.exec Cnext (lam''.take k)).objVal o : Dom) ∈ insert vstar (inv.f o) :=
                hmem
              rcases (Finset.mem_insert (α := Dom)).1 hmem' with hval_eq | hmem_old
              · -- Value of `Bstar` equals `vstar` at step `k` of `lam''`: apply `Lemma 14(c)`!
                have htake_only : ProcOnly (inQorPi (i + 1)) (lam''.take k) :=
                  fun p hp => hlam'' p (List.mem_of_mem_take hp)
                have hdrop_only : ProcOnly (inQorPi (i + 1)) (lam''.drop k) :=
                  fun p hp => hlam'' p (List.mem_of_mem_drop hp)
                have huni := hpartC α_j (lam''.take k) (lam''.drop k) hα_j_only htr_j
                  htake_only hdrop_only
                  (fun B' op' h => by
                    have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
                    rcases hpair with ⟨rfl, rfl⟩
                    exact ⟨hcase1.symm, hval_eq⟩)
                simpa [Cnext, List.take_append_drop] using huni
              · have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
                  (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
                have htake : (α_j ++ lam'').take (α_j.length + k) = α_j ++ lam''.take k := by
                  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]; simp
                have huni := inv.prop_e (α_j ++ lam'') hfull_only
                  ⟨α_j.length + k, by simp [List.length_append]; omega, o, by
                    rw [htake, R.exec_append]; exact hmem_old⟩
                simpa [Cnext, R.exec_append] using huni
            · simp only [fnext, Function.update_of_ne ho] at hmem
              have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
                (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
              have htake : (α_j ++ lam'').take (α_j.length + k) = α_j ++ lam''.take k := by
                rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]; simp
              have huni := inv.prop_e (α_j ++ lam'') hfull_only
                ⟨α_j.length + k, by simp [List.length_append]; omega, o, by
                  rw [htake, R.exec_append]; exact hmem⟩
              simpa [Cnext, R.exec_append] using huni
          prop_f := fun lam'' hlam'' ⟨p, hpPi1, o, x, hco, hxg⟩ => by
            have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
            have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
              (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
            have hpPi : inPi i p := by unfold inPi at hpPi1 ⊢; omega
            have huni := inv.prop_f (α_j ++ lam'') hfull_only
              ⟨p, hpPi, o, x, by simpa [Cnext, R.exec_append] using hco, hxg⟩
            simpa [Cnext, R.exec_append] using huni
        }⟩
      · -- No process in `inv.S` covers `Bstar` with `vstar`: keep `S_{i+1} = inv.S`, `B_{i+1} = inv.B`!
        refine ⟨{
          C := Cnext
          reach := hCnext_reach
          S := inv.S
          B := inv.B
          sub_PminusPi := fun p hp => inPminusPi_mono (inv.sub_PminusPi p hp)
          f := fnext
          g := inv.g
          biv := hbiv_next
          covers := hcov_next
          prop_c := fun p hpS o x hco => by
            have hco_C : CoversObj R inv.C p o x := by
              unfold CoversObj at hco ⊢
              rwa [poisedOp_eq_of_procState_eq R
                (R.exec_procState_of_not_mem inv.C α_j
                  (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS)
                    (hα_j_only p h)))] at hco
            have hnot_old := inv.prop_c p hpS o x hco_C
            by_cases ho : o = Bstar
            · subst ho
              simp only [fnext, Function.update_self, Finset.mem_union, Finset.mem_insert,
                not_or] at hnot_old ⊢
              exact ⟨⟨fun hxv => hex_drop ⟨p, hpS, hxv ▸ hco_C⟩, hnot_old.1⟩, hnot_old.2⟩
            · simp only [fnext, Function.update_of_ne ho]
              exact hnot_old
          prop_d := by
            have hsum := sum_update_f_insert inv.f inv.g Bstar vstar hvstar_not_f
            have hpd := inv.prop_d
            dsimp only [fnext]
            omega
          prop_e := fun lam'' hlam'' ⟨k, hk, o, hmem⟩ => by
            have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
            by_cases ho : o = Bstar
            · subst ho
              simp only [fnext, Function.update_self] at hmem
              have hmem' : ((R.exec Cnext (lam''.take k)).objVal o : Dom) ∈ insert vstar (inv.f o) :=
                hmem
              rcases (Finset.mem_insert (α := Dom)).1 hmem' with hval_eq | hmem_old
              · have htake_only : ProcOnly (inQorPi (i + 1)) (lam''.take k) :=
                  fun p hp => hlam'' p (List.mem_of_mem_take hp)
                have hdrop_only : ProcOnly (inQorPi (i + 1)) (lam''.drop k) :=
                  fun p hp => hlam'' p (List.mem_of_mem_drop hp)
                have huni := hpartC α_j (lam''.take k) (lam''.drop k) hα_j_only htr_j
                  htake_only hdrop_only
                  (fun B' op' h => by
                    have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
                    rcases hpair with ⟨rfl, rfl⟩
                    exact ⟨hcase1.symm, hval_eq⟩)
                simpa [Cnext, List.take_append_drop] using huni
              · have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
                  (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
                have htake : (α_j ++ lam'').take (α_j.length + k) = α_j ++ lam''.take k := by
                  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]; simp
                have huni := inv.prop_e (α_j ++ lam'') hfull_only
                  ⟨α_j.length + k, by simp [List.length_append]; omega, o, by
                    rw [htake, R.exec_append]; exact hmem_old⟩
                simpa [Cnext, R.exec_append] using huni
            · simp only [fnext, Function.update_of_ne ho] at hmem
              have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
                (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
              have htake : (α_j ++ lam'').take (α_j.length + k) = α_j ++ lam''.take k := by
                rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]; simp
              have huni := inv.prop_e (α_j ++ lam'') hfull_only
                ⟨α_j.length + k, by simp [List.length_append]; omega, o, by
                  rw [htake, R.exec_append]; exact hmem⟩
              simpa [Cnext, R.exec_append] using huni
          prop_f := fun lam'' hlam'' ⟨p, hpPi1, o, x, hco, hxg⟩ => by
            have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
            have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
              (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
            have hpPi : inPi i p := by unfold inPi at hpPi1 ⊢; omega
            have huni := inv.prop_f (α_j ++ lam'') hfull_only
              ⟨p, hpPi, o, x, by simpa [Cnext, R.exec_append] using hco, hxg⟩
            simpa [Cnext, R.exec_append] using huni
        }⟩
    · -- **Case 2:** `d` changes `Bstar`, so `op = .swap v'` with `v' ≠ vstar`!
      have hop_swap : ∃ v' : Dom, op = .swap v' ∧ v' ≠ vstar := by
        have hstep_val := objVal_step_readableSwap R Cβδj pi Bstar
        rw [hpo_j] at hstep_val
        cases op with
        | read => exact False.elim (hcase1 hstep_val)
        | swap v' =>
          simp only [↓reduceIte] at hstep_val
          rw [hstep_val] at hcase1
          exact ⟨v', rfl, hcase1⟩
      obtain ⟨v', rfl, hv'_ne⟩ := hop_swap
      have hpo_next_cov : CoversObj R Cnext pi Bstar v' := hpo_next
      have hv'_not_fg : v' ∉ inv.f Bstar ∪ inv.g Bstar := fun hmem =>
        hclaim21 j le_rfl Bstar v' hmem hpo_j
      let gnext := Function.update inv.g Bstar (insert vstar (inv.g Bstar))
      -- Shared proof of properties `(e)` and `(f)` for Case 2 (identical for both subcases of `Bstar ∈ inv.B`!).
      have hprop_e_next : ∀ lam'' : List (Fin n), ProcOnly (inQorPi (i + 1)) lam'' →
          (∃ k ≤ lam''.length, ∃ o : Fin numObj, (R.exec Cnext (lam''.take k)).objVal o ∈ inv.f o) →
          IsUnivalentQ R (R.exec Cnext lam'') := by
        intro lam'' hlam'' ⟨k, hk, o, hmem⟩
        have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
        have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
          (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
        have htake : (α_j ++ lam'').take (α_j.length + k) = α_j ++ lam''.take k := by
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]; simp
        have huni := inv.prop_e (α_j ++ lam'') hfull_only
          ⟨α_j.length + k, by simp [List.length_append]; omega, o, by
            rw [htake, R.exec_append]; exact hmem⟩
        simpa [Cnext, R.exec_append] using huni
      have hprop_f_next : ∀ lam'' : List (Fin n), ProcOnly (inQorPi (i + 1)) lam'' →
          (∃ p : Fin n, inPi (i + 1) p ∧ ∃ o x, CoversObj R (R.exec Cnext lam'') p o x ∧ x ∈ gnext o) →
          IsUnivalentQ R (R.exec Cnext lam'') := by
        intro lam'' hlam'' ⟨p, hpPi1, o, x, hco, hxg⟩
        have hlam''_i : ProcOnly (inQorPi i) lam'' := procOnly_mono (fun _ => inQorPi_succ_sub) hlam''
        by_cases ho : o = Bstar
        · subst ho
          simp only [gnext, Function.update_self, Finset.mem_insert] at hxg
          rcases hxg with rfl | hxg_old
          · -- `p ∈ P_{i+1}` poised on `Swap(Bstar, vstar)` in `Cnext lam''`:
            -- Apply `Lemma 13` with `S = {pi}` and `Lemma 14(b)`!
            intro hbiv_lam''
            let C1 := R.exec Cnext lam''
            have hpi_not_lam'' : pi ∉ lam'' := fun h => (procPi_mem_inQorPi hi).2.1 (hlam'' pi h)
            have hpo_pi_C1 : CoversObj R C1 pi o v' := by
              unfold CoversObj
              rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ lam'' hpi_not_lam'')]
              exact hpo_next_cov
            have hcov_pi : Covers R C1 {pi} {o} :=
              covers_singleton R (procPi_mem_inQorPi hi).2.2 hpo_pi_C1
            obtain ⟨γ, hγQ, hbiv_γpi⟩ := lemma13_blockSwap_bivalentQ R hn hsol
              (R.reachable_exec hCnext_reach lam'') hbiv_lam'' hcov_pi (isBlockSwap_singleton pi)
            let Cmid := R.exec C1 γ
            have hp_not_Q : ¬ inQ p := by
              intro hq; unfold inQ at hq; unfold inPi at hpPi1; omega
            have hp_ne_pi : p ≠ pi := by
              intro heq; subst heq; unfold inPi at hpPi1; simp [pi, procPi] at hpPi1
            have hp_not_γ : p ∉ γ := fun h => hp_not_Q (hγQ p h)
            have hpi_not_γ : pi ∉ γ := fun h => (procPi_mem_inQorPi hi).2.2 (hγQ pi h)
            have hpo_p_mid : poisedOp R Cmid p = some (o, .swap vstar) := by
              rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ hp_not_γ)]
              exact hco
            have hpo_pi_mid : poisedOp R Cmid pi = some (o, .swap v') := by
              rw [poisedOp_eq_of_procState_eq R (R.exec_procState_of_not_mem _ γ hpi_not_γ)]
              exact hpo_pi_C1
            have hpo_pi_after_p : poisedOp R (R.step Cmid p) pi = some (o, .swap v') := by
              rw [poisedOp_eq_of_procState_eq R (R.step_procState_ne Cmid p hp_ne_pi.symm)]
              exact hpo_pi_mid
            -- `R.step Cmid pi` and `R.step (R.step Cmid p) pi` agree on all objects and `Q` states!
            have hQ_eq : ∀ q, inQ q → (R.step Cmid pi).procState q =
                (R.step (R.step Cmid p) pi).procState q := by
              intro q hq
              have hpi_notQ : ¬ inQ pi := (procPi_mem_inQorPi hi).2.2
              have hq_pi : q ≠ pi := fun heq => hpi_notQ (heq ▸ hq)
              have hq_p : q ≠ p := fun heq => hp_not_Q (heq ▸ hq)
              rw [R.step_procState_ne Cmid pi hq_pi,
                  R.step_procState_ne (R.step Cmid p) pi hq_pi,
                  R.step_procState_ne Cmid p hq_p]
            have hO_eq : ∀ o', (R.step Cmid pi).objVal o' = (R.step (R.step Cmid p) pi).objVal o' := by
              intro o'
              rw [objVal_step_readableSwap, hpo_pi_mid,
                  objVal_step_readableSwap, hpo_pi_after_p,
                  objVal_step_readableSwap, hpo_p_mid]
              by_cases hoo : o' = o
              · subst hoo; simp only [↓reduceIte]; rfl
              · simp [hoo]
            have hbiv_p_pi : BivalentQ R (R.step (R.step Cmid p) pi) :=
              bivalentQ_of_indist R hQ_eq hO_eq (by simpa [Cmid, C1] using hbiv_γpi)
            -- Yet `lam'' ++ γ ++ [p]` is `(Q ∪ P_{i+1})`-only and sets `o = Bstar` to `vstar`!
            have hlam'_only : ProcOnly (inQorPi (i + 1)) (lam'' ++ γ ++ [p]) := by
              rw [procOnly_append, procOnly_append]
              exact ⟨⟨hlam'', procOnly_mono (fun _ h => Or.inl h) hγQ⟩, by simp [inQorPi, hpPi1]⟩
            have hval_o : (R.exec Cnext (lam'' ++ γ ++ [p])).objVal o = vstar := by
              have : R.exec Cnext (lam'' ++ γ ++ [p]) = R.step Cmid p := by
                simp [Cmid, C1, R.exec_append]
              rw [this, objVal_step_readableSwap, hpo_p_mid]
              simp only [↓reduceIte]; rfl
            have huni := hpartB α_j (lam'' ++ γ ++ [p]) hα_j_only htr_j hlam'_only
              (fun B' op' h => by
                have hpair := Prod.mk.inj (Option.some.inj (hpo_j.symm.trans h))
                rcases hpair with ⟨rfl, rfl⟩
                exact hval_o)
            have hex_eq : R.step (R.exec Cnext (lam'' ++ γ ++ [p])) pi =
                R.step (R.step Cmid p) pi := by simp [Cmid, C1, R.exec_append]
            rw [hex_eq] at huni
            exact huni hbiv_p_pi
          · have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
              (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
            have hpPi : inPi i p := by unfold inPi at hpPi1 ⊢; omega
            have huni := inv.prop_f (α_j ++ lam'') hfull_only
              ⟨p, hpPi, o, x, by simpa [Cnext, R.exec_append] using hco, hxg_old⟩
            simpa [Cnext, R.exec_append] using huni
        · simp only [gnext, Function.update_of_ne ho] at hxg
          have hfull_only : ProcOnly (inQorPi i) (α_j ++ lam'') :=
            (procOnly_append _ _ _).2 ⟨hα_j_only, hlam''_i⟩
          have hpPi : inPi i p := by unfold inPi at hpPi1 ⊢; omega
          have huni := inv.prop_f (α_j ++ lam'') hfull_only
            ⟨p, hpPi, o, x, by simpa [Cnext, R.exec_append] using hco, hxg⟩
          simpa [Cnext, R.exec_append] using huni
      -- Now split on whether `Bstar` is already covered by `inv.S` (`Bstar ∈ inv.B`)!
      by_cases hBcov : Bstar ∈ inv.B
      · -- Subcase 2A: `Bstar ∈ inv.B` -> replace `p_old` with `pi`; `vstar ∉ inv.g Bstar` gives `+1`!
        obtain ⟨p_old, hp_oldS, w_old, hco_old⟩ := inv.covers.surj_obj Bstar hBcov
        have hco_old_next : CoversObj R Cnext p_old Bstar w_old := by
          unfold CoversObj
          rw [poisedOp_eq_of_procState_eq R
            (R.exec_procState_of_not_mem inv.C α_j
              (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p_old hp_oldS)
                (hα_j_only p_old h)))]
          exact hco_old
        have hvstar_not_g : vstar ∉ inv.g Bstar := by
          intro hmem
          have hCβ_eq : Cβ.objVal Bstar = vstar := by
            by_contra hne
            obtain ⟨t, htj, hpo_t⟩ := exists_swap_step_of_solo_val_ne R Cβ pi Bstar vstar j rfl hne
            exact hclaim21 t (Nat.le_of_lt htj) Bstar vstar (Finset.mem_union_right _ hmem) hpo_t
          have hw : w_old = vstar := by
            rw [← val_exec_blockSwap_covered R inv.covers hβ hp_oldS hco_old]
            exact hCβ_eq
          exact inv.prop_c p_old hp_oldS Bstar vstar (hw ▸ hco_old) (Finset.mem_union_right _ hmem)
        have hcard_S : (insert pi (inv.S.erase p_old)).card = inv.S.card := by
          have hpi_not_er : pi ∉ inv.S.erase p_old := fun h => hpi_not_S (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hpi_not_er, Finset.card_erase_of_mem hp_oldS]
          have := Finset.card_pos.2 ⟨p_old, hp_oldS⟩
          omega
        refine ⟨{
          C := Cnext
          reach := hCnext_reach
          S := insert pi (inv.S.erase p_old)
          B := inv.B
          sub_PminusPi := fun p hp => by
            rcases Finset.mem_insert.1 hp with rfl | hper
            · exact procPi_inPminusPi_succ hi
            · exact inPminusPi_mono (inv.sub_PminusPi p (Finset.mem_of_mem_erase hper))
          f := inv.f
          g := gnext
          biv := hbiv_next
          covers := covers_replace_proc hcov_next hp_oldS hBcov hco_old_next
            (procPi_mem_inQorPi hi).2.2 hpo_next_cov
          prop_c := fun p hp o x hco => by
            rcases Finset.mem_insert.1 hp with rfl | hper
            · unfold CoversObj at hco hpo_next_cov
              rw [hpo_next_cov] at hco
              have hpair := Prod.mk.inj (Option.some.inj hco)
              rcases hpair with ⟨rfl, hx_eq⟩
              have hxv : x = v' := (ReadableSwapOp.swap.inj hx_eq).symm
              subst hxv
              simp only [gnext, Function.update_self, Finset.union_insert, Finset.mem_insert,
                not_or]
              exact ⟨hv'_ne, hv'_not_fg⟩
            · have ⟨hp_ne, hpS⟩ := Finset.mem_erase.1 hper
              have hco_C : CoversObj R inv.C p o x := by
                unfold CoversObj at hco ⊢
                rwa [poisedOp_eq_of_procState_eq R
                  (R.exec_procState_of_not_mem inv.C α_j
                    (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS)
                      (hα_j_only p h)))] at hco
              have hone : o ≠ Bstar := fun heq =>
                hp_ne (inv.covers.inj_obj p hpS p_old hp_oldS Bstar x w_old (heq ▸ hco_C) hco_old)
              simp only [gnext, Function.update_of_ne hone]
              exact inv.prop_c p hpS o x hco_C
          prop_d := by
            have hsum := sum_update_g_insert inv.f inv.g Bstar vstar hvstar_not_g
            have hpd := inv.prop_d
            dsimp only [gnext]
            omega
          prop_e := hprop_e_next
          prop_f := hprop_f_next
        }⟩
      · -- Subcase 2B: `Bstar ∉ inv.B` -> add `pi` to `inv.S` (`|S_{i+1}| = |S_i| + 1` gives `+1`!).
        refine ⟨{
          C := Cnext
          reach := hCnext_reach
          S := insert pi inv.S
          B := insert Bstar inv.B
          sub_PminusPi := fun p hp => by
            rcases Finset.mem_insert.1 hp with rfl | hpS
            · exact procPi_inPminusPi_succ hi
            · exact inPminusPi_mono (inv.sub_PminusPi p hpS)
          f := inv.f
          g := gnext
          biv := hbiv_next
          covers := covers_insert_fresh hcov_next (procPi_mem_inQorPi hi).2.2 hBcov hpo_next_cov
          prop_c := fun p hp o x hco => by
            rcases Finset.mem_insert.1 hp with rfl | hpS
            · unfold CoversObj at hco hpo_next_cov
              rw [hpo_next_cov] at hco
              have hpair := Prod.mk.inj (Option.some.inj hco)
              rcases hpair with ⟨rfl, hx_eq⟩
              have hxv : x = v' := (ReadableSwapOp.swap.inj hx_eq).symm
              subst hxv
              simp only [gnext, Function.update_self, Finset.union_insert, Finset.mem_insert,
                not_or]
              exact ⟨hv'_ne, hv'_not_fg⟩
            · have hco_C : CoversObj R inv.C p o x := by
                unfold CoversObj at hco ⊢
                rwa [poisedOp_eq_of_procState_eq R
                  (R.exec_procState_of_not_mem inv.C α_j
                    (fun h => inPminusPi_disjoint_inQorPi (inv.sub_PminusPi p hpS)
                      (hα_j_only p h)))] at hco
              have hone : o ≠ Bstar := by
                intro heq
                subst heq
                obtain ⟨o', ho'B, _, hco'⟩ := inv.covers.poised_swap p hpS
                unfold CoversObj at hco_C hco'
                rw [hco_C] at hco'
                exact hBcov ((Prod.mk.inj (Option.some.inj hco')).1 ▸ ho'B)
              simp only [gnext, Function.update_of_ne hone]
              exact inv.prop_c p hpS o x hco_C
          prop_d := by
            have hsum := sum_update_g_ge inv.f inv.g Bstar vstar
            have hpd := inv.prop_d
            rw [Finset.card_insert_of_notMem hpi_not_S]
            dsimp only [gnext]
            omega
          prop_e := hprop_e_next
          prop_f := hprop_f_next
        }⟩

/-- **Theorem 22 (Ovens 2023):** For all `n ≥ 2` and `b ≥ 2`, every `n`-process obstruction-free
binary consensus algorithm from `numObj` readable swap objects with domain cardinality `≤ b`
satisfies `n - 2 ≤ (3 * b + 1) * numObj` and `ceilDiv (n - 2) (3 * b + 1) ≤ numObj`. -/
theorem theorem22_readable_bounded_swap_lb {n b numObj : ℕ} (hn : 2 ≤ n) (_hb : 2 ≤ b)
    {Dom : Type} [Fintype Dom] [DecidableEq Dom] (hDom : Fintype.card Dom ≤ b)
    {initObj : Fin numObj → Dom}
    (R : ReadableSwapAlgo n numObj Dom initObj)
    (hsol : R.SolvesOFBinaryConsensus) :
    n - 2 ≤ (3 * b + 1) * numObj ∧ ceilDiv (n - 2) (3 * b + 1) ≤ numObj := by
  obtain ⟨inv⟩ := lemma20_bounded_induction R hn hsol (n - 2) le_rfl
  have hsum_le : (∑ o : Fin numObj, (2 * (inv.f o).card + (inv.g o).card)) ≤ 3 * b * numObj := by
    calc (∑ o : Fin numObj, (2 * (inv.f o).card + (inv.g o).card))
        ≤ ∑ _o : Fin numObj, (3 * b) := by
          refine Finset.sum_le_sum fun o _ => ?_
          have hf : (inv.f o).card ≤ b := le_trans (Finset.card_le_univ (inv.f o)) hDom
          have hg : (inv.g o).card ≤ b := le_trans (Finset.card_le_univ (inv.g o)) hDom
          omega
      _ = numObj * (3 * b) := by simp
      _ = 3 * b * numObj := Nat.mul_comm _ _
  have hS_le : inv.S.card ≤ numObj := inv.covers.card_le_numObj
  have hmul : n - 2 ≤ (3 * b + 1) * numObj := by
    have hpd := inv.prop_d
    nlinarith
  refine ⟨hmul, ?_⟩
  rw [ceilDiv_le_iff (by omega : 1 ≤ 3 * b + 1)]
  exact hmul

/-- **Theorem 22 Specialization to `Fin b`:** For all `n ≥ 2` and `b ≥ 2`, every `n`-process
obstruction-free binary consensus algorithm from `numObj` readable swap objects over `Fin b`
uses at least `ceilDiv (n - 2) (3 * b + 1)` objects. -/
theorem theorem22_fin_readable_bounded_swap_lb {n b numObj : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b)
    {initObj : Fin numObj → Fin b}
    (R : ReadableSwapAlgo n numObj (Fin b) initObj)
    (hsol : R.SolvesOFBinaryConsensus) :
    ceilDiv (n - 2) (3 * b + 1) ≤ numObj :=
  (theorem22_readable_bounded_swap_lb hn hb (by simp) R hsol).2

/-- **Corollary 23 (Obstruction-Free `0`-BB, Ovens 2023):** Using the inline Fich–Herlihy–Shavit /
Ellen–Fatourou–Ruppert simulation (`0`-BB), for all `n ≥ 2` and `b ≥ 2`, every `n`-process
obstruction-free binary consensus algorithm from `numObj` historyless objects with domain size `≤ b`
satisfies `n - 2 ≤ (3 * b + 1) * numObj` and `ceilDiv (n - 2) (3 * b + 1) ≤ numObj`. -/
theorem corollary23_of_bounded_historyless_lb {n b numObj : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b)
    {Dom : Type} [Fintype Dom] [DecidableEq Dom] (hDom : Fintype.card Dom ≤ b)
    (hObj : Fin numObj → HistorylessSpec Dom)
    (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) Bool Bool)
    (hsol : A.SolvesOFBinaryConsensus) :
    n - 2 ≤ (3 * b + 1) * numObj ∧ ceilDiv (n - 2) (3 * b + 1) ≤ numObj :=
  theorem22_readable_bounded_swap_lb hn hb hDom
    (simulateDetHistorylessByReadableSwap hObj A)
    (simulateDetHistoryless_preserves_OFBinaryConsensus hObj A hsol)

/-- **Domain-1 Impossibility (Deterministic / Obstruction-Free, `[E5]`):** For all `n ≥ 2`, NO
obstruction-free binary consensus algorithm exists using ANY number `numObj` of shared objects
whose state domains are all subsingletons (e.g., `Fin 1` readable swap or `Fin 1` historyless
objects). -/
theorem erratum_E5_domain_one_impossibility {n numObj : ℕ} (hn : 2 ≤ n)
    {obj : Fin numObj → ObjSpec} (hsub : ∀ o : Fin numObj, Subsingleton (obj o).Dom)
    (A : DetAlgo n numObj obj Bool Bool)
    (hsol : A.SolvesOFBinaryConsensus) : False := by
  let p0 := procQ0 hn
  let p1 := procQ1 hn
  have hp01 : p0 ≠ p1 := by
    intro h; have := congrArg Fin.val h; simp [p0, p1, procQ0, procQ1] at this
  let inp : Fin n → Bool := bivalentInitInput hn
  -- `p0` solo-terminates from all-`false` and decides `false`.
  obtain ⟨t0, ht0⟩ := hsol.obstructionFree (A.initConfig (fun _ => false)) (A.reachable_init _) p0
  cases hd0 : A.decided ((A.exec (A.initConfig (fun _ => false))
      (List.replicate t0 p0)).procState p0) with
  | none => simp [hd0] at ht0
  | some v0 =>
    obtain ⟨_, hv0⟩ := hsol.validity (fun _ => false) (List.replicate t0 p0) p0 v0 hd0
    subst hv0
    -- Replay `p0`'s solo run from `initConfig inp`!
    have hrep0 := A.exec_indist_all_obj (A.initConfig (fun _ => false)) (A.initConfig inp)
      (List.replicate t0 p0) (P := fun p => p = p0)
      (fun p hp => by subst hp; simp [DetAlgo.initConfig, inp, bivalentInitInput, p0])
      rfl (fun p hp => List.eq_of_mem_replicate hp)
    let C1 := A.exec (A.initConfig inp) (List.replicate t0 p0)
    have hp0_dec : A.decided (C1.procState p0) = some false := by
      rw [← hrep0.1 p0 rfl]; exact hd0
    -- `p1` solo-terminates from all-`true` and decides `true`.
    obtain ⟨t1, ht1⟩ := hsol.obstructionFree (A.initConfig (fun _ => true)) (A.reachable_init _) p1
    cases hd1 : A.decided ((A.exec (A.initConfig (fun _ => true))
        (List.replicate t1 p1)).procState p1) with
    | none => simp [hd1] at ht1
    | some v1 =>
      obtain ⟨_, hv1⟩ := hsol.validity (fun _ => true) (List.replicate t1 p1) p1 v1 hd1
      subst hv1
      -- Because every object domain is `Subsingleton`, `C1.objVal = (initConfig true).objVal`!
      have hO_eq : (A.initConfig (fun _ => true)).objVal = C1.objVal := by
        funext o
        exact (hsub o).elim _ _
      have hp1_st : (A.initConfig (fun _ => true)).procState p1 = C1.procState p1 := by
        have hnot : p1 ∉ List.replicate t0 p0 := fun h => hp01 (List.eq_of_mem_replicate h).symm
        rw [A.exec_procState_of_not_mem _ _ hnot]
        simp [DetAlgo.initConfig, inp, bivalentInitInput, p0, hp01.symm]
      have hrep1 := A.exec_indist_all_obj (A.initConfig (fun _ => true)) C1
        (List.replicate t1 p1) (P := fun p => p = p1)
        (fun p hp => by subst hp; exact hp1_st) hO_eq
        (fun p hp => List.eq_of_mem_replicate hp)
      let C2 := A.exec C1 (List.replicate t1 p1)
      have hp0_still : A.decided (C2.procState p0) = some false :=
        A.exec_decided_mono C1 (List.replicate t1 p1) hp0_dec
      have hp1_dec : A.decided (C2.procState p1) = some true := by
        rw [← hrep1.1 p1 rfl]; exact hd1
      have hreach2 : A.Reachable C2 :=
        A.reachable_exec (A.reachable_exec (A.reachable_init inp) _) _
      have heq := hsol.agreement C2 hreach2 p0 p1 false true hp0_still hp1_dec
      cases heq

/-- **Domain-1 Impossibility (Nondeterministic Solo-Terminating, `[E5]`):** Even nondeterministic
solo-terminating binary consensus (`k = 1`) is impossible for `n ≥ 2` over any number `numObj` of
subsingleton (`Fin 1`) objects. -/
theorem erratum_E5_nondet_domain_one_impossibility {n numObj : ℕ} (hn : 2 ≤ n)
    {obj : Fin numObj → ObjSpec} (hsub : ∀ o : Fin numObj, Subsingleton (obj o).Dom)
    (A : NondetAlgo n numObj obj Bool Bool)
    (hsol : A.SolvesKSetAgreement 1) : False := by
  let p0 := procQ0 hn
  let p1 := procQ1 hn
  have hp01 : p0 ≠ p1 := by
    intro h; have := congrArg Fin.val h; simp [p0, p1, procQ0, procQ1] at this
  let inp : Fin n → Bool := bivalentInitInput hn
  obtain ⟨α0, hα0Only, hα0Dec⟩ := hsol.soloTerm (fun _ => false) [] p0
  simp only [NondetAlgo.exec_nil] at hα0Dec
  cases hd0 : A.decided ((A.exec (A.initConfig (fun _ => false)) α0).procState p0) with
  | none => rw [hd0] at hα0Dec; cases hα0Dec
  | some v0 =>
    obtain ⟨_, hv0⟩ := hsol.validity (fun _ => false) α0 p0 v0 hd0
    subst hv0
    have hrep0 := A.exec_indist_replay (P := fun p => p = p0) (O := fun _ => True)
      (A.initConfig (fun _ => false)) (A.initConfig inp) α0
      (fun p hp => by subst hp; simp [NondetAlgo.initConfig, inp, bivalentInitInput, p0])
      (fun _ _ => rfl) hα0Only (fun _ _ _ _ => trivial)
    let C1 := A.exec (A.initConfig inp) α0
    have hp0_dec : A.decided (C1.procState p0) = some false := by
      rw [← hrep0.1 p0 rfl]; exact hd0
    obtain ⟨α1, hα1Only, hα1Dec⟩ := hsol.soloTerm (fun _ => true) [] p1
    simp only [NondetAlgo.exec_nil] at hα1Dec
    cases hd1 : A.decided ((A.exec (A.initConfig (fun _ => true)) α1).procState p1) with
    | none => rw [hd1] at hα1Dec; cases hα1Dec
    | some v1 =>
      obtain ⟨_, hv1⟩ := hsol.validity (fun _ => true) α1 p1 v1 hd1
      subst hv1
      have hp1_st : (A.initConfig (fun _ => true)).procState p1 = C1.procState p1 := by
        rw [A.exec_procState_of_not_in (A.initConfig inp) α0 (fun e he (hEq : e.proc = p1) =>
          hp01 ((hα0Only e he).symm.trans hEq))]
        simp [NondetAlgo.initConfig, inp, bivalentInitInput, p0, hp01.symm]
      have hrep1 := A.exec_indist_replay (P := fun p => p = p1) (O := fun _ => True)
        (A.initConfig (fun _ => true)) C1 α1
        (fun p hp => by subst hp; exact hp1_st)
        (fun o _ => (hsub o).elim _ _) hα1Only (fun _ _ _ _ => trivial)
      let C2 := A.exec C1 α1
      have hC2_eq : C2 = A.exec (A.initConfig inp) (α0 ++ α1) := (A.exec_append _ _ _).symm
      have hf_in : false ∈ A.decidedSet C2 :=
        (A.mem_decidedSet_iff C2 false).2 ⟨p0, A.exec_decided_mono C1 α1 hp0_dec⟩
      have ht_in : true ∈ A.decidedSet C2 :=
        (A.mem_decidedSet_iff C2 true).2 ⟨p1, by rw [← hrep1.1 p1 rfl]; exact hd1⟩
      have hsub2 : ({false, true} : Finset Bool) ⊆ A.decidedSet C2 := by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact hf_in
        · rw [Finset.mem_singleton.1 hb']; exact ht_in
      have hcard2 : 2 ≤ (A.decidedSet C2).card := by
        have h := Finset.card_le_card hsub2
        simpa using h
      have hle1 : (A.decidedSet C2).card ≤ 1 := by
        rw [hC2_eq]; exact hsol.agreement inp (α0 ++ α1)
      omega

/-- Concrete specialization of `[E5]` to `Fin 1` readable swap objects. -/
theorem erratum_E5_fin1_readable_swap_impossible {n numObj : ℕ} (hn : 2 ≤ n)
    {initObj : Fin numObj → Fin 1}
    (R : ReadableSwapAlgo n numObj (Fin 1) initObj)
    (hsol : R.SolvesOFBinaryConsensus) : False :=
  erratum_E5_domain_one_impossibility hn
    (fun _ => (inferInstance : Subsingleton (Fin 1))) R hsol

end ReadableBoundedSwapLB

end PNP.Ovens23ReadableSwapBoundsTheorem
