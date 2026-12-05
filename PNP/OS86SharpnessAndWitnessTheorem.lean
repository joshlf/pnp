/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OS86DensePolyCoresTheoremsCore

/-!
# Orponen–Schöning (1986): Exponential-Density `EXP` Cores, Sharpness Contrasts & Witnesses

This module completes the core theorems and sharp separations of
Pekka Orponen & Uwe Schöning (1986), *"The density and complexity of polynomial cores for
intractable sets"*, *Information and Control* **70**(1):54–68, July 1986
(`doi:10.1016/s0019-9958(86)80024-9`), complementing the core and immunity API of
`cslib-frontier@785acc5b` (`Immune/{Core,PolyTimeCore,RecursiveCore}.lean`,
`[OrponenSchoening1986]`) with explicit exponential-density `E`/`EXP` cores, Berman-style
`1-1` length-increasing linear transfer, sharpness counterexamples, and `decide`-verified
finite witnesses.

## Contents

1. **Flagship Theorem 3 (`os86_exp_complete_exp_dense_core`,
   `os86_exptime_complete_exp_dense_core`):**
   Unconditional construction of an explicit `E`-diagonal language `greedyLang` that is
   exponentially dense (`IsExpDense greedyLang`) and `P`-bi-immune (`IsPolyCore greedyLang
   (fun _ => true)`), an explicit `≤_m^p`-complete language `univExpLang` for `EXP`, and
   Berman–Orponen–Schöning `≤_{1-1,li,lin}^p` image-core transfer showing that `univExpLang`
   and every `≤_{1-1,li,lin}^p`-hard language for `E` possess a proper exponential-density
   polynomial complexity core recognizable in `E ⊆ EXP`.
2. **Sharpness Contrasts (`≥ 3` counterexamples):**
   - `os86_sparse_core_exhaustion_contrast`: sparse exhaustion implies `P/poly` lookup advice
     (and `InAPT` when witnessed by a consistent poly-time machine), ruling out non-sparse
     cores, contradicting `P ≠ NP` on `NP`-hard targets, and separating unconditionally from
     `greedyLang` and `univExpLang`.
   - `os86_no_poly_core_in_p`: languages in `P` possess no polynomial complexity core; no proper
     polynomial complexity core belongs to `P`; and `C ∈ P` plus `A \ C ∈ P` forces `A ∈ P`.
   - `os86_core_vs_bi_immune_contrast`: `splitEasyHardLang` admits a proper exponential-density
     polynomial complexity core in `E` while containing an exponential-density `P`-easy subset
     (so it is NOT `P`-immune), whereas `greedyLang` is `P`-bi-immune.
3. **Executable `decide` Witnesses (`4` finite certified witnesses):**
   Cancellation trace (`os86_witness_cancellation_trace`), sparse ceiling vs `2^{n/2}` density
   (`os86_witness_sparse_vs_exp_density`), Berman-style injective padded map
   (`os86_witness_berman_pad_injective`), and `A \ C` easy-vs-hard partition
   (`os86_witness_easy_vs_hard_partition`).
-/

namespace PNP.OS86

/-! ## Section 1: Flagship Theorem 3 — Exponential-Density Cores for `EXP`-Complete Sets -/

/-- Specification of `greedyFindCancel`: first uncanceled `i ∈ is` whose agenda program halts
on `y` within `(|y|+2)^{agendaExp i}` steps. -/
def greedyFindSpec (canceled : List Nat) (y : Word) : List Nat → Option (Nat × Bool)
  | [] => none
  | i :: is =>
    if i ∈ canceled then greedyFindSpec canceled y is
    else match evalWP (agendaProg i) y ((y.length + 2) ^ (agendaExp i)) with
      | some b => some (i, b)
      | none => greedyFindSpec canceled y is

/-- Specification of `greedyDiagLoop`: returns `(bit, canceledAfter)` at word index `k`. -/
def greedySpec : Nat → Bool × List Nat
  | 0 =>
    match greedyFindSpec [] (natToWord 0) (List.range (greedyCap (natToWord 0).length)) with
    | none => (true, [])
    | some (i, b) => (!b, [i])
  | k + 1 =>
    let (_, canc) := greedySpec k
    let y := natToWord (k + 1)
    match greedyFindSpec canc y (List.range (greedyCap y.length)) with
    | none => (true, canc)
    | some (i, b) => (!b, i :: canc)

/-- Explicit `E`-diagonal language whose own membership set is an exponential-density proper
polynomial complexity core (`greedyLang x := (greedySpec (wordToNat x)).1`). -/
def greedyLang (x : Word) : Bool := (greedySpec (wordToNat x)).1

/-- Exact budget specification for `greedyFindCancel`. -/
theorem greedyFindCancel_spec {cap B : Nat} (canceled : List Nat) (y : Word) (is : List Nat)
    (hB : ∀ i ∈ is, agendaExp i ≤ B) {rem : Nat} (hrem : rem ≤ cap)
    (hf : is.length * ((y.length + 2) ^ B + 1) + 1 ≤ rem) :
    ∃ s, s ≤ is.length * ((y.length + 2) ^ B + 1) + 1 ∧
      greedyFindCancel cap (fun q z t _ => evalSteps q z t) canceled y is rem hrem =
        some (greedyFindSpec canceled y is, s) := by
  set stepB := (y.length + 2) ^ B + 1
  induction is generalizing rem with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    unfold greedyFindCancel greedyFindSpec
    have h1 : 1 ≤ rem := by simp at hf; omega
    simp [h1]
  | cons i is ih =>
    have hsplit : (i :: is).length * stepB + 1 = stepB + (is.length * stepB + 1) := by
      simp [Nat.succ_mul]; omega
    have hBi : agendaExp i ≤ B := hB i (List.mem_cons_self ..)
    have hBis : ∀ j ∈ is, agendaExp j ≤ B := fun j hj => hB j (List.mem_cons_of_mem _ hj)
    have hclk : (y.length + 2) ^ agendaExp i + 1 ≤ stepB := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ y.length + 2) hBi
      dsimp [stepB]; omega
    unfold greedyFindCancel greedyFindSpec
    by_cases hmem : i ∈ canceled
    · simp only [hmem, ite_true]
      have h1 : 1 ≤ rem := by omega
      simp only [h1, dite_true]
      obtain ⟨s, hsle, hseq⟩ := ih hBis (rem := rem - 1) (by omega) (by omega)
      refine ⟨s + 1, by omega, by rw [hseq]⟩
    · simp only [hmem, ite_false]
      have hrc : runClocked cap (fun q z t _ => evalSteps q z t) (agendaProg i) y
          ((y.length + 2) ^ agendaExp i) rem hrem =
          some (evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i),
            (y.length + 2) ^ agendaExp i + 1) := by
        unfold runClocked evalWP
        have hc : (y.length + 2) ^ agendaExp i + 1 ≤ rem := by omega
        simp only [hc, dite_true]
        cases evalSteps (agendaProg i) y ((y.length + 2) ^ agendaExp i) <;> rfl
      rw [hrc]
      have hs1 : (y.length + 2) ^ agendaExp i + 1 ≤ rem := by omega
      simp only [hs1, dite_true]
      cases ho : evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i) with
      | some b => exact ⟨(y.length + 2) ^ agendaExp i + 1, by omega, rfl⟩
      | none =>
        obtain ⟨s2, hs2le, hs2eq⟩ := ih hBis (rem := rem - ((y.length + 2) ^ agendaExp i + 1))
          (by omega) (by omega)
        exact ⟨(y.length + 2) ^ agendaExp i + 1 + s2, by omega, by rw [hs2eq]⟩

/-- Exact budget specification for `greedyDiagLoop` up to `k ≤ wordToNat x`. -/
theorem greedyDiagLoop_spec {cap : Nat} (x : Word) (k : Nat) (hk : k ≤ wordToNat x)
    {rem : Nat} (hrem : rem ≤ cap)
    (hf : (k + 1) * (greedyCap x.length * ((x.length + 2) ^ greedyCap x.length + 1) + 1) ≤ rem) :
    ∃ s, s ≤ (k + 1) * (greedyCap x.length * ((x.length + 2) ^ greedyCap x.length + 1) + 1) ∧
      greedyDiagLoop cap (fun q z t _ => evalSteps q z t) k rem hrem =
        some (greedySpec k, s) := by
  set n := x.length
  set per := greedyCap n * ((n + 2) ^ greedyCap n + 1) + 1
  have hstep : ∀ j ≤ wordToNat x, ∀ canc rem' (hr' : rem' ≤ cap), per ≤ rem' →
      ∃ s, s ≤ per ∧
        greedyFindCancel cap (fun q z t _ => evalSteps q z t) canc (natToWord j)
          (List.range (greedyCap (natToWord j).length)) rem' hr' =
          some (greedyFindSpec canc (natToWord j)
            (List.range (greedyCap (natToWord j).length)), s) := by
    intro j hj canc rem' hr' hp
    have hyl : (natToWord j).length ≤ n := natToWord_length_le_of_le hj
    have hcap : greedyCap (natToWord j).length ≤ greedyCap n := by
      unfold greedyCap; exact Nat.log_mono_right (by omega)
    have hB : ∀ i ∈ List.range (greedyCap (natToWord j).length), agendaExp i ≤ greedyCap n := by
      intro i hi; rw [List.mem_range] at hi; exact le_trans (agendaExp_le i) (by omega)
    have hfb : (List.range (greedyCap (natToWord j).length)).length *
        (((natToWord j).length + 2) ^ greedyCap n + 1) + 1 ≤ per := by
      rw [List.length_range]
      have hp1 := Nat.pow_le_pow_left (by omega : (natToWord j).length + 2 ≤ n + 2) (greedyCap n)
      have hm := Nat.mul_le_mul hcap (by omega :
        ((natToWord j).length + 2) ^ greedyCap n + 1 ≤ (n + 2) ^ greedyCap n + 1)
      dsimp [per]; omega
    obtain ⟨s, hsle, hseq⟩ := greedyFindCancel_spec canc (natToWord j)
      (List.range (greedyCap (natToWord j).length)) hB hr' (le_trans hfb hp)
    exact ⟨s, le_trans hsle hfb, hseq⟩
  induction k generalizing rem with
  | zero =>
    obtain ⟨s, hsle, hseq⟩ := hstep 0 (Nat.zero_le _) [] rem hrem (by simpa using hf)
    refine ⟨s, by simpa using hsle, ?_⟩
    unfold greedyDiagLoop greedySpec; dsimp only; rw [hseq]
    cases greedyFindSpec [] (natToWord 0) (List.range (greedyCap (natToWord 0).length)) with
    | none => rfl
    | some p => rcases p with ⟨i, b⟩; rfl
  | succ k ih =>
    have hsplit : (k + 1 + 1) * per = (k + 1) * per + per := by ring
    obtain ⟨s1, hs1le, hs1eq⟩ := ih (by omega) hrem (by omega)
    obtain ⟨s2, hs2le, hs2eq⟩ := hstep (k + 1) hk (greedySpec k).2 (rem - s1) (by omega) (by omega)
    refine ⟨s1 + s2, by omega, ?_⟩
    unfold greedyDiagLoop
    conv_rhs => unfold greedySpec
    rw [hs1eq]
    have h1 : s1 ≤ rem := by omega
    simp only [h1, dite_true]; rw [hs2eq]
    cases greedyFindSpec (greedySpec k).2 (natToWord (k + 1))
        (List.range (greedyCap (natToWord (k + 1)).length)) with
    | none => rfl
    | some p => rcases p with ⟨i, b⟩; rfl

/-- `greedyLang` is decided in `DTIME(2^{4 n + 24})`, hence belongs to `InE` (and `InEXP`). -/
theorem greedyLang_decides : DecidesIn .greedyDiagE (fun n => 2 ^ (4 * n + 24)) greedyLang := by
  intro x
  set n := x.length
  set L := greedyCap n
  have hlog_pow : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n + 2 ≤ 2 ^ (L + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide) (n + 2))
  have hpowL : (n + 2) ^ L ≤ 2 ^ (n + 18) := by
    have h1 : (n + 2) ^ L ≤ (2 ^ (L + 1)) ^ L := Nat.pow_le_pow_left hlt_pow L
    rw [← Nat.pow_mul] at h1
    have h2 := mul_succ_le_two_pow_add L
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hL_le : L ≤ n + 2 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hlog_pow
  have hper : L * ((n + 2) ^ L + 1) + 1 ≤ 2 ^ (2 * n + 21) := by
    have h1 : L * ((n + 2) ^ L + 1) + 1 ≤ (n + 2) * (2 ^ (n + 18) + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hL_le (Nat.add_le_add_right hpowL 1)) 1
    have h2 : n + 2 ≤ 2 ^ (n + 2) := by
      have := Nat.lt_two_pow_self (n := n + 1)
      have hp : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      omega
    have h3 : (n + 2) * (2 ^ (n + 18) + 1) + 1 ≤ 2 ^ (n + 2) * 2 ^ (n + 19) := by
      have hp : 2 ^ (n + 19) = 2 ^ (n + 18) + 2 ^ (n + 18) := by rw [Nat.pow_succ]; omega
      have hge : 2 ≤ 2 ^ (n + 18) := by
        have : 2 ^ 1 ≤ 2 ^ (n + 18) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hm := Nat.mul_le_mul h2 (by omega : 2 ^ (n + 18) + 1 ≤ 2 ^ (n + 19) - 1)
      have hsub : 2 ^ (n + 2) * (2 ^ (n + 19) - 1) + 1 ≤ 2 ^ (n + 2) * 2 ^ (n + 19) := by
        have h1' : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : 2 ^ (n + 2) ≤ 2 ^ (n + 2) * 2 ^ (n + 19) :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
        omega
      omega
    have hadd : 2 ^ (n + 2) * 2 ^ (n + 19) = 2 ^ (2 * n + 21) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have htot : (wordToNat x + 1) * (L * ((n + 2) ^ L + 1) + 1) ≤ 2 ^ (4 * n + 24) - 1 := by
    have hw : wordToNat x + 1 ≤ 2 ^ (n + 1) := wordToNat_lt_pow x
    have hm := Nat.mul_le_mul hw hper
    have hadd : 2 ^ (n + 1) * 2 ^ (2 * n + 21) = 2 ^ (3 * n + 22) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (3 * n + 22) + 1 ≤ 2 ^ (4 * n + 24) := by
      have ha : 2 ^ (3 * n + 22) ≤ 2 ^ (4 * n + 23) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (4 * n + 24) = 2 ^ (4 * n + 23) + 2 ^ (4 * n + 23) := by
        rw [Nat.pow_succ]; omega
      have hc : 1 ≤ 2 ^ (4 * n + 23) := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  have hTpos : 1 ≤ 2 ^ (4 * n + 24) := Nat.one_le_pow _ _ (by decide)
  have hTsucc : 2 ^ (4 * n + 24) = (2 ^ (4 * n + 24) - 1) + 1 := by omega
  dsimp only; unfold evalWP; rw [hTsucc]; simp only [evalSteps]; unfold greedyDiagExec
  obtain ⟨s, _, hseq⟩ := greedyDiagLoop_spec x (wordToNat x) le_rfl (cap := 2 ^ (4 * n + 24) - 1)
    (rem := 2 ^ (4 * n + 24) - 1) le_rfl htot
  rw [hseq]; rfl

/-- `greedyLang` belongs to `InE`. -/
theorem greedyLang_inE : InE greedyLang :=
  ⟨24, .greedyDiagE, fun x => evalWP_mono (greedyLang_decides x)
    (Nat.pow_le_pow_right (by decide) (by omega : 4 * x.length + 24 ≤ 24 * x.length + 24))⟩

/-- Pigeonhole length bound for a duplicate-free list mapped injectively into a target list. -/
private theorem nodup_length_le_of_inj_into {α β : Type} [DecidableEq β]
    {l : List α} {t : List β} (hl : l.Nodup) (f : α → β)
    (hmem : ∀ a ∈ l, f a ∈ t)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : l.length ≤ t.length := by
  have hnd : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
      intro hfa
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hfa
      have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
      exact hl.1 (heq ▸ hb)
  have hle := nodup_length_le_of_subset hnd (fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact hmem a ha)
  simpa [List.length_map] using hle

/-- Filter partition identity: `|l.filter p| + |l.filter (!p)| = |l|`. -/
private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih => cases hp : p a <;> simp [hp] <;> omega

/-- Correctness of `greedyFindSpec`. -/
private theorem greedyFindSpec_spec (canc : List Nat) (y : Word) (is : List Nat) :
    ∀ i b, greedyFindSpec canc y is = some (i, b) →
      i ∈ is ∧ i ∉ canc ∧ evalWP (agendaProg i) y ((y.length + 2) ^ agendaExp i) = some b := by
  induction is with
  | nil => intro _ _ h; cases h
  | cons a as ih =>
    intro i b h
    unfold greedyFindSpec at h
    by_cases hm : a ∈ canc
    · simp only [hm, ite_true] at h
      obtain ⟨h1, h2, h3⟩ := ih i b h
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
    · simp only [hm, ite_false] at h
      cases ho : evalWP (agendaProg a) y ((y.length + 2) ^ agendaExp a) with
      | none =>
        rw [ho] at h; obtain ⟨h1, h2, h3⟩ := ih i b h
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      | some b0 =>
        rw [ho] at h; injection h with h'; simp only [Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl⟩; exact ⟨List.mem_cons_self .., hm, ho⟩

/-- Exact cancellation-trace invariants for `greedySpec`. -/
private theorem greedySpec_invariants (k : Nat) :
    (greedySpec k).2.Nodup ∧
    (∀ i ∈ (greedySpec k).2, i < greedyCap (natToWord k).length ∧
      ∃ j ≤ k, evalWP (agendaProg i) (natToWord j)
        (((natToWord j).length + 2) ^ agendaExp i) = some (!(greedySpec j).1)) := by
  induction k with
  | zero =>
    unfold greedySpec
    cases hf : greedyFindSpec [] (natToWord 0) (List.range (greedyCap (natToWord 0).length)) with
    | none => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | some p =>
      rcases p with ⟨i, b⟩
      obtain ⟨hmem, _, hev⟩ := greedyFindSpec_spec [] _ _ i b hf
      rw [List.mem_range] at hmem
      refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun j hj => ?_⟩
      simp only [List.mem_singleton] at hj; subst hj
      exact ⟨hmem, 0, le_rfl, by simpa [greedySpec, hf] using hev⟩
  | succ k ih =>
    have hlen_mono : greedyCap (natToWord k).length ≤ greedyCap (natToWord (k + 1)).length := by
      unfold greedyCap; apply Nat.log_mono_right
      have h1 : (natToWord k).length ≤ (natToWord (k + 1)).length := by
        simpa [wordToNat_natToWord] using natToWord_length_le_of_le (k := k)
          (w := natToWord (k + 1)) (by simp [wordToNat_natToWord])
      omega
    cases hf : greedyFindSpec (greedySpec k).2 (natToWord (k + 1))
        (List.range (greedyCap (natToWord (k + 1)).length)) with
    | none =>
      have hstep : greedySpec (k + 1) = (true, (greedySpec k).2) := by
        simp only [greedySpec, hf]
      rw [hstep]
      refine ⟨ih.1, fun j hj => ?_⟩
      obtain ⟨hlt, j0, hj0, hev⟩ := ih.2 j hj
      exact ⟨Nat.lt_of_lt_of_le hlt hlen_mono, j0, Nat.le_succ_of_le hj0, hev⟩
    | some p =>
      rcases p with ⟨i, b⟩
      have hstep : greedySpec (k + 1) = (!b, i :: (greedySpec k).2) := by
        simp only [greedySpec, hf]
      obtain ⟨hmem, hnc, hev⟩ := greedyFindSpec_spec _ _ _ i b hf
      rw [List.mem_range] at hmem
      rw [hstep]
      refine ⟨List.nodup_cons.mpr ⟨hnc, ih.1⟩, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ⟨hmem, k + 1, le_rfl, by rw [hstep]; simpa using hev⟩
      · obtain ⟨hlt, j0, hj0, hev0⟩ := ih.2 j hj'
        exact ⟨Nat.lt_of_lt_of_le hlt hlen_mono, j0, Nat.le_succ_of_le hj0, hev0⟩

/-- Cancellation lists along `greedySpec` grow monotonically with `k`. -/
private theorem greedySpec_canc_mono {j k : Nat} (h : j ≤ k) :
    ∀ i ∈ (greedySpec j).2, i ∈ (greedySpec k).2 := by
  induction k with
  | zero => rcases Nat.eq_zero_of_le_zero h with rfl; exact fun _ hi => hi
  | succ k ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact hi
    · have hi' := ih (by omega) i hi
      unfold greedySpec
      dsimp only
      cases greedyFindSpec (greedySpec k).2 (natToWord (k + 1))
          (List.range (greedyCap (natToWord (k + 1)).length)) with
      | none => exact hi'
      | some p => exact List.mem_cons_of_mem p.1 hi'

/-- `greedyLang` has exponential density: for every `n ≥ 4`, `census greedyLang n ≥ 2 ^ n`
(at most `greedyCap n ≤ n + 2` words of length `≤ n` can ever be canceled to `false`). -/
theorem greedyLang_census_ge (n : Nat) (hn : 4 ≤ n) : 2 ^ n ≤ census greedyLang n := by
  let headCanc (w : Word) : Nat := ((greedySpec (wordToNat w)).2).headD 0
  have hfalse_prop : ∀ w ∈ (wordsUpTo n).filter (fun w => !greedyLang w),
      headCanc w < greedyCap n ∧
      headCanc w ∈ (greedySpec (wordToNat w)).2 ∧
      (wordToNat w = 0 ∨ headCanc w ∉ (greedySpec (wordToNat w - 1)).2) := by
    intro w hw
    obtain ⟨hwu, hwf⟩ := List.mem_filter.mp hw
    have hwl : w.length ≤ n := (mem_wordsUpTo_iff n w).mp hwu
    have hcap_le : greedyCap w.length ≤ greedyCap n := by
      unfold greedyCap; exact Nat.log_mono_right (by omega)
    have hgfalse : (greedySpec (wordToNat w)).1 = false := by
      unfold greedyLang at hwf; simpa using hwf
    cases hwn : wordToNat w with
    | zero =>
      have hy0 : natToWord 0 = w := by rw [← hwn, natToWord_wordToNat]
      rw [hwn] at hgfalse; unfold greedySpec at hgfalse
      cases hf : greedyFindSpec [] (natToWord 0) (List.range (greedyCap (natToWord 0).length)) with
      | none => rw [hf] at hgfalse; cases hgfalse
      | some p =>
        rcases p with ⟨j, b⟩
        have hmem := (greedyFindSpec_spec [] _ _ j b hf).1
        rw [List.mem_range, hy0] at hmem
        have hhd : headCanc w = j := by simp [headCanc, hwn, greedySpec, hf]
        rw [hhd]
        exact ⟨Nat.lt_of_lt_of_le hmem hcap_le, by simp [greedySpec, hf], Or.inl rfl⟩
    | succ r =>
      have hyr : natToWord (r + 1) = w := by rw [← hwn, natToWord_wordToNat]
      rw [hwn] at hgfalse; unfold greedySpec at hgfalse; dsimp only at hgfalse
      cases hf : greedyFindSpec (greedySpec r).2 (natToWord (r + 1))
          (List.range (greedyCap (natToWord (r + 1)).length)) with
      | none => rw [hf] at hgfalse; cases hgfalse
      | some p =>
        rcases p with ⟨j, b⟩
        obtain ⟨hmem, hnc, _⟩ := greedyFindSpec_spec _ _ _ j b hf
        rw [List.mem_range, hyr] at hmem
        have hhd : headCanc w = j := by simp [headCanc, hwn, greedySpec, hf]
        rw [hhd]
        exact ⟨Nat.lt_of_lt_of_le hmem hcap_le, by simp [greedySpec, hf],
          Or.inr (by simpa [Nat.succ_sub_one] using hnc)⟩
  have hfalse_le : ((wordsUpTo n).filter (fun w => !greedyLang w)).length ≤ greedyCap n := by
    have hle := nodup_length_le_of_inj_into (t := List.range (greedyCap n))
      ((wordsUpTo_nodup n).filter _) headCanc
      (fun a ha => List.mem_range.mpr (hfalse_prop a ha).1)
      (fun a ha b hb heq => by
        by_contra hne
        have hwn_ne : wordToNat a ≠ wordToNat b := fun h => by
          have := congrArg natToWord h; rw [natToWord_wordToNat, natToWord_wordToNat] at this
          exact hne this
        rcases Nat.lt_or_gt_of_ne hwn_ne with hlt | hgt
        · rcases (hfalse_prop b hb).2.2 with hb0 | hbnc
          · omega
          · exact hbnc (heq ▸ greedySpec_canc_mono (by omega) _ (hfalse_prop a ha).2.1)
        · rcases (hfalse_prop a ha).2.2 with ha0 | hanc
          · omega
          · exact hanc (heq.symm ▸ greedySpec_canc_mono (by omega) _ (hfalse_prop b hb).2.1))
    simpa [List.length_range] using hle
  have hpart := length_filter_add_not (wordsUpTo n) greedyLang
  have htot := wordsUpTo_length_add_one n
  have hcap_le : greedyCap n ≤ n + 2 :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by omega))
  have hpow4 : n + 4 ≤ 2 ^ n := by
    have hall : ∀ m, 4 ≤ m → m + 4 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ihm =>
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        omega
    exact hall n hn
  have hpow_succ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have h1 : ((wordsUpTo n).filter greedyLang).length = census greedyLang n := rfl
  omega

/-- `greedyLang` has exponential density (`IsExpDense greedyLang`, with constant `c = 1`). -/
theorem greedyLang_exp_dense : IsExpDense greedyLang :=
  ⟨1, le_rfl, fun N => ⟨max N 4, le_max_left _ _, by
    simpa [Nat.div_one] using greedyLang_census_ge (max N 4) (le_max_right _ _)⟩⟩

/-- `greedyLang` is its own proper polynomial complexity core and is strongly `P`-bi-immune
(`IsPolyCore greedyLang (fun _ => true)`). -/
theorem greedyLang_self_core :
    IsProperPolyCore greedyLang greedyLang ∧ IsPolyCore greedyLang (fun _ => true) := by
  have hcore_all : IsPolyCore greedyLang (fun _ => true) := by
    refine ⟨(isInfiniteLang_iff _).mpr (fun n => ⟨List.replicate n false, by simp, rfl⟩),
      fun m k hcons => ?_⟩
    set i0 := agendaCode m k
    have hlt_i0 : ∀ (canc : List Nat) (y : Word) (B : Nat), i0 < B → i0 ∉ canc →
        (evalWP m y ((y.length + 2) ^ k)).isSome = true →
        ∃ j b, greedyFindSpec canc y (List.range B) = some (j, b) ∧ j ≤ i0 := by
      intro canc y B hB hnc hsome
      have hord : ∀ is : List Nat, is.Pairwise (· < ·) → i0 ∈ is →
          ∃ j b, greedyFindSpec canc y is = some (j, b) ∧ j ≤ i0 := by
        intro is hp hmem
        induction is with
        | nil => cases hmem
        | cons a as ih =>
          rw [List.pairwise_cons] at hp
          unfold greedyFindSpec
          by_cases hm : a ∈ canc
          · simp only [hm, ite_true]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact absurd hm hnc
            · exact ih hp.2 hmem'
          · simp only [hm, ite_false]
            cases ho : evalWP (agendaProg a) y ((y.length + 2) ^ agendaExp a) with
            | some b =>
              refine ⟨a, b, rfl, ?_⟩
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact le_rfl
              · exact Nat.le_of_lt (hp.1 i0 hmem')
            | none =>
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · simp only [i0, agendaProg_agendaCode, agendaExp_agendaCode] at ho
                simp [ho] at hsome
              · exact ih hp.2 hmem'
      exact hord (List.range B) List.pairwise_lt_range (List.mem_range.mpr hB)
    have hi0_never : ∀ r, i0 ∉ (greedySpec r).2 := by
      intro r hmem
      obtain ⟨_, j, _, hev⟩ := (greedySpec_invariants r).2 i0 hmem
      simp only [i0, agendaProg_agendaCode, agendaExp_agendaCode] at hev
      have heq := hcons (natToWord j) (!(greedySpec j).1) hev
      unfold greedyLang at heq; rw [wordToNat_natToWord] at heq
      cases hgj : (greedySpec j).1 <;> simp [hgj] at heq
    by_contra hinf
    have hinf' : ∀ N : Nat, ∃ y : Word, N ≤ y.length ∧
        (evalWP m y ((y.length + 2) ^ k)).isSome = true := by
      intro N
      have := (isInfiniteLang_iff _).mp hinf N
      obtain ⟨y, hyl, htrue⟩ := this
      exact ⟨y, hyl, by simpa using htrue⟩
    have hstep_pick : ∀ N : Nat, ∃ r ≥ N, ∃ j < i0,
        j ∈ (greedySpec r).2 ∧ (r = 0 ∨ j ∉ (greedySpec (r - 1)).2) := by
      intro N
      obtain ⟨y, hyl, hsome'⟩ := hinf' (max N (2 ^ (i0 + 1)))
      have hcap : i0 < greedyCap y.length := by
        unfold greedyCap
        have h1 : 2 ^ (i0 + 1) ≤ y.length + 2 := by omega
        have h2 := Nat.log_mono_right (b := 2) h1
        rw [Nat.log_pow (by decide : 1 < 2)] at h2; omega
      have hrge : N ≤ wordToNat y := by
        have h1 : 2 ^ N ≤ 2 ^ y.length := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        have h3 : (natToWord (wordToNat y)).length = y.length := by rw [natToWord_wordToNat]
        rw [natToWord_length] at h3
        have h4 : 2 ^ y.length ≤ wordToNat y + 1 := by
          rw [← h3]; exact Nat.pow_log_le_self 2 (by omega)
        omega
      cases hwy : wordToNat y with
      | zero =>
        obtain ⟨j, b, hf, hjle⟩ := hlt_i0 [] y (greedyCap y.length) hcap (by simp) hsome'
        have hy0 : natToWord 0 = y := by rw [← hwy, natToWord_wordToNat]
        have hjmem : j ∈ (greedySpec 0).2 := by unfold greedySpec; rw [hy0, hf]; simp
        have hjne : j ≠ i0 := fun h => hi0_never 0 (h ▸ hjmem)
        exact ⟨0, by omega, j, by omega, hjmem, Or.inl rfl⟩
      | succ r' =>
        have hyr : natToWord (r' + 1) = y := by rw [← hwy, natToWord_wordToNat]
        obtain ⟨j, b, hf, hjle⟩ := hlt_i0 (greedySpec r').2 y (greedyCap y.length)
          hcap (hi0_never r') hsome'
        have hjnc : j ∉ (greedySpec r').2 := (greedyFindSpec_spec _ _ _ j b hf).2.1
        have hjmem : j ∈ (greedySpec (r' + 1)).2 := by
          unfold greedySpec; dsimp only; rw [hyr, hf]; simp
        have hjne : j ≠ i0 := fun h => hi0_never (r' + 1) (h ▸ hjmem)
        exact ⟨r' + 1, by omega, j, by omega, hjmem, Or.inr hjnc⟩
    have hbuild : ∀ m : Nat, ∃ (R : Nat) (js : List Nat),
        js.length = m ∧ js.Nodup ∧ (∀ j ∈ js, j < i0 ∧ j ∈ (greedySpec R).2) := by
      intro m; induction m with
      | zero => exact ⟨0, [], rfl, List.nodup_nil, fun _ h => by cases h⟩
      | succ m ih =>
        obtain ⟨R, js, hlen, hnd, hmem⟩ := ih
        obtain ⟨R', hR', j, hjlt, hjmem, hjnew⟩ := hstep_pick (R + 1)
        have hjnot : j ∉ js := by
          intro hjs
          have h1 := (hmem j hjs).2
          rcases hjnew with rfl | hnc
          · omega
          · exact hnc (greedySpec_canc_mono (by omega) j h1)
        refine ⟨R', j :: js, by simp [hlen], List.nodup_cons.mpr ⟨hjnot, hnd⟩, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨hjlt, hjmem⟩
        · exact ⟨(hmem z hz').1, greedySpec_canc_mono (by omega) z (hmem z hz').2⟩
    obtain ⟨_, js, hlen, hnd, hmem⟩ := hbuild (i0 + 1)
    have hle := nodup_length_le_of_subset hnd (fun z hz => List.mem_range.mpr (hmem z hz).1)
    rw [hlen, List.length_range] at hle; omega
  refine ⟨⟨fun _ h => h, isInfiniteLang_of_nonSparse (isNonSparse_of_expDense greedyLang_exp_dense),
    fun m k hcons => ?_⟩, hcore_all⟩
  obtain ⟨N, hN⟩ := hcore_all.2 m k hcons
  exact ⟨N, fun x hx => by have := hN x hx; simp at this; simp [this]⟩

/-! ### Universal `EXP`-Complete Set `univExpLang` and Berman–Orponen–Schöning Transfer -/

/-- Canonical `EXP`-complete language decided by `WordProg.univExp`: accepts `pair3Word eW yW tW`
iff `decodeWP (decodeNatWord eW)` accepts `yW` within `2 ^ tW.length` steps. -/
def univExpLang (w : Word) : Bool :=
  match unpair3Word w with
  | none => false
  | some (eW, yW, tW) =>
    evalWP (decodeWP (decodeNatWord eW)) yW (2 ^ tW.length) == some true

/-- A language `B` is `≤_m^p`-hard for `InEXP`. -/
def IsEXPHard (B : Lang) : Prop := ∀ A : Lang, InEXP A → PolyManyOneRed A B

/-- A language `B` is `≤_m^p`-complete for `InEXP`. -/
def IsEXPComplete (B : Lang) : Prop := InEXP B ∧ IsEXPHard B

/-- A language `B` is `≤_{1-1,li,lin}^p`-hard for `InE` (Berman–Orponen–Schöning padding class). -/
def IsEHardLiLin (B : Lang) : Prop := ∀ A : Lang, InE A → PolyOneOneLiLinRed A B

/-- Component length bound for `unpair3Word`. -/
private theorem unpair3Word_lengths {w eW yW tW : Word}
    (h : unpair3Word w = some (eW, yW, tW)) :
    eW.length ≤ w.length ∧ yW.length ≤ w.length ∧ tW.length ≤ w.length := by
  have hunp : ∀ a b z, unpairWord z = some (a, b) → pairWord a b = z := by
    intro a b z hz
    have hgen : ∀ n acc rest, rest.length ≤ n → unpairWordAux acc rest = some (a, b) →
        doubleBits acc.reverse ++ rest = pairWord a b := by
      intro n; induction n with
      | zero => intro acc rest hl h'; cases rest <;> simp [unpairWordAux] at h' hl
      | succ n ihn =>
        intro acc rest hl h'
        cases rest with
        | nil => simp [unpairWordAux] at h'
        | cons b1 r1 =>
          cases r1 with
          | nil => simp [unpairWordAux] at h'
          | cons b2 r2 =>
            cases b1 <;> cases b2 <;> simp only [unpairWordAux] at h'
            · have hrec := ihn (false :: acc) r2 (by simp at hl; omega) h'
              have hdb : ∀ l, doubleBits (l ++ [false]) = doubleBits l ++ [false, false] := by
                intro l; induction l with | nil => rfl | cons c cs ihc => simp [doubleBits, ihc]
              simpa [List.reverse_cons, hdb, List.append_assoc] using hrec
            · injection h' with hp; simp only [Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩; simp [pairWord]
            · cases h'
            · have hrec := ihn (true :: acc) r2 (by simp at hl; omega) h'
              have hdb : ∀ l, doubleBits (l ++ [true]) = doubleBits l ++ [true, true] := by
                intro l; induction l with | nil => rfl | cons c cs ihc => simp [doubleBits, ihc]
              simpa [List.reverse_cons, hdb, List.append_assoc] using hrec
    simpa [pairWord, doubleBits] using (hgen z.length [] z le_rfl hz).symm
  unfold unpair3Word at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨a1, r1⟩
    rw [h1] at h; dsimp only at h
    cases h2 : unpairWord r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨a2, a3⟩
      rw [h2] at h; dsimp only at h; injection h with heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨he1, he2, he3⟩; subst he1; subst he2; subst he3
      have hEq : pairWord a1 (pairWord a2 a3) = w := by
        rw [hunp a2 a3 r1 h2, hunp a1 r1 w h1]
      have hlen : (pairWord a1 (pairWord a2 a3)).length = w.length := congrArg List.length hEq
      simp only [pairWord_length] at hlen; omega

/-- `univExpLang` belongs to `InE` (`DTIME(2^{3 n + 3})`), hence to `InEXP`. -/
theorem univExpLang_inE : InE univExpLang := by
  refine ⟨3, .univExp, fun w => ?_⟩
  dsimp only
  set T := 2 ^ (3 * w.length + 3)
  have hTpos : 1 ≤ T := Nat.one_le_pow _ _ (by decide)
  have hTsucc : T = (T - 1) + 1 := by omega
  unfold evalWP univExpLang
  rw [hTsucc]; simp only [evalSteps]
  have hw_lt : w.length + 1 ≤ 2 ^ (w.length + 1) := by
    have := Nat.lt_two_pow_self (n := w.length + 1); omega
  have hT8 : 4 * 2 ^ (w.length + 1) ≤ T := by
    have h1 : 4 * 2 ^ (w.length + 1) = 2 ^ (w.length + 3) := by
      rw [show w.length + 3 = (w.length + 1) + 2 by omega, Nat.pow_add]; ring
    rw [h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
  cases hu : unpair3Word w with
  | none =>
    have h1 : w.length + 1 ≤ (T - 1) + 1 := by omega
    simp only [h1, ite_true, Option.map_some]
  | some tup =>
    rcases tup with ⟨eW, yW, tW⟩
    have hlen := unpair3Word_lengths hu
    have h2t : 2 ^ tW.length ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hlen.2.2
    have h2w : 2 ^ (w.length + 1) = 2 ^ w.length + 2 ^ w.length := by rw [Nat.pow_succ]; omega
    have hcond : 2 ^ tW.length + (w.length + 1) ≤ (T - 1) + 1 ∧ 2 ^ tW.length ≤ T - 1 := by omega
    simp only [hcond, and_self, ite_true]
    cases hs : evalSteps (decodeWP (decodeNatWord eW)) yW (2 ^ tW.length) with
    | none => simp [evalWP, hs]
    | some r => rcases r with ⟨b, s⟩; cases b <;> simp [evalWP, hs]

/-- `univExpLang` belongs to `InEXP`. -/
theorem univExpLang_inEXP : InEXP univExpLang := inEXP_of_inE univExpLang_inE

/-- `univExpLang` is `≤_m^p`-complete for `InEXP` and `≤_{1-1,li,lin}^p`-hard for `InE`. -/
theorem univExpLang_complete : IsEXPComplete univExpLang ∧ IsEHardLiLin univExpLang := by
  refine ⟨⟨univExpLang_inEXP, fun A hA => ?_⟩, fun A hA => ?_⟩
  · obtain ⟨k, p, hp⟩ := hA
    let f : WordFn := .pair (.const (encodeNatWord (encodeWP p))) (.pair .id (.unaryPoly k))
    refine ⟨f, fun x => ?_⟩
    have hf : evalFn f x = pair3Word (encodeNatWord (encodeWP p)) x
        (unaryWord ((x.length + 2) ^ k)) := by simp [f, pair3Word, evalFn]
    rw [hf]; unfold univExpLang
    rw [unpair3Word_pair3Word]; dsimp only
    rw [decodeNatWord_encodeNatWord, decodeWP_encodeWP, unaryWord_length, hp x]
    cases A x <;> rfl
  · obtain ⟨c, p, hp⟩ := hA
    let eW := encodeNatWord (encodeWP p)
    let f : WordFn := .pair (.const eW) (.pair .id (.unaryLin c c))
    refine ⟨f, c + 2 * eW.length + c + 6, by omega, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ heq
      have h1 : evalFn f x₁ = pair3Word eW x₁ (unaryWord (c * x₁.length + c)) := by
        simp [f, pair3Word, evalFn]
      have h2 : evalFn f x₂ = pair3Word eW x₂ (unaryWord (c * x₂.length + c)) := by
        simp [f, pair3Word, evalFn]
      rw [h1, h2] at heq
      have hu := congrArg unpair3Word heq
      simp only [unpair3Word_pair3Word, Option.some.injEq, Prod.mk.injEq] at hu
      exact hu.2.1
    · intro x
      have hf : evalFn f x = pair3Word eW x (unaryWord (c * x.length + c)) := by
        simp [f, pair3Word, evalFn]
      rw [hf]; unfold pair3Word; simp only [pairWord_length, unaryWord_length]; omega
    · intro x
      have hf : evalFn f x = pair3Word eW x (unaryWord (c * x.length + c)) := by
        simp [f, pair3Word, evalFn]
      rw [hf]; unfold pair3Word; simp only [pairWord_length, unaryWord_length]
      have : 2 * x.length + c * x.length ≤ (c + 2 * eW.length + c + 6) * x.length := by
        have h1 : (c + 2) * x.length ≤ (c + 2 * eW.length + c + 6) * x.length :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (c + 2) * x.length = c * x.length + 2 * x.length := by ring
        omega
      omega
    · intro x
      have hf : evalFn f x = pair3Word eW x (unaryWord (c * x.length + c)) := by
        simp [f, pair3Word, evalFn]
      rw [hf]; unfold univExpLang
      rw [unpair3Word_pair3Word]; dsimp only
      rw [decodeNatWord_encodeNatWord, decodeWP_encodeWP, unaryWord_length, hp x]
      cases A x <;> rfl

/-- Image core under a length-nondecreasing map `f`: accepts `y` iff some `x` of length `≤ |y|`
maps to `y` under `evalFn f` and satisfies `C x = true`. -/
def imageCore (f : WordFn) (C : Lang) (y : Word) : Bool :=
  (wordsUpTo y.length).any (fun x => (evalFn f x == y) && C x)

/-- Exact specification for `preimageSearchList` when `p` decides `C` within `T_p` on every
candidate in `ys` and every candidate satisfies `fnCost f z + x.length + 1 ≤ cMax`. -/
theorem preimageSearchList_spec {cap cMax T_p : Nat} {f : WordFn} {p : WordProg} {C : Lang}
    {x : Word} (ys : List Word)
    (hp : ∀ z ∈ ys, evalWP p z T_p = some (C z))
    (hc : ∀ z ∈ ys, fnCost f z + x.length + 1 ≤ cMax)
    {rem : Nat} (hrem : rem ≤ cap) (hf : ys.length * (cMax + T_p) + 1 ≤ rem) :
    ∃ s, s ≤ ys.length * (cMax + T_p) + 1 ∧
      preimageSearchList cap (fun q z t _ => evalSteps q z t) f p x ys rem hrem =
        some (ys.any (fun z => (evalFn f z == x) && C z), s) := by
  set step := cMax + T_p
  induction ys generalizing rem with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    unfold preimageSearchList
    have h1 : 1 ≤ rem := by simp at hf; omega
    simp [h1]
  | cons z zs ih =>
    have hsplit : (z :: zs).length * step + 1 = step + (zs.length * step + 1) := by
      simp [Nat.succ_mul]; omega
    have hcz : fnCost f z + x.length + 1 ≤ cMax := hc z (List.mem_cons_self ..)
    have hpz := hp z (List.mem_cons_self ..)
    have hpzs : ∀ u ∈ zs, evalWP p u T_p = some (C u) := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    have hczs : ∀ u ∈ zs, fnCost f u + x.length + 1 ≤ cMax :=
      fun u hu => hc u (List.mem_cons_of_mem _ hu)
    have h1 : fnCost f z + x.length + 1 ≤ rem := by omega
    unfold preimageSearchList
    dsimp only
    simp only [h1, dite_true]
    cases heq : (evalFn f z == x) with
    | false =>
      obtain ⟨s2, hs2le, hs2eq⟩ := ih hpzs hczs (rem := rem - (fnCost f z + x.length + 1))
        (by omega) (by omega)
      refine ⟨fnCost f z + x.length + 1 + s2, by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hs2eq, List.any_cons, heq, Bool.false_and,
        Bool.false_or]
    | true =>
      have hTp : T_p ≤ rem - (fnCost f z + x.length + 1) := by omega
      unfold evalWP at hpz
      cases hs : evalSteps p z T_p with
      | none => rw [hs] at hpz; cases hpz
      | some r =>
        rw [hs] at hpz; simp only [Option.map_some, Option.some.injEq] at hpz
        have hle := evalSteps_le_fuel T_p p z r.1 r.2 hs
        have hs' := evalSteps_mono T_p p z (rem - (fnCost f z + x.length + 1)) r.1 r.2 hTp hs
        rcases r with ⟨b, s2⟩; dsimp only at hpz hle
        rw [hs']; subst hpz
        have h2 : fnCost f z + x.length + 1 + s2 ≤ rem := by omega
        simp only [ite_true, h2, dite_true]
        cases hCz : C z with
        | true =>
          refine ⟨fnCost f z + x.length + 1 + s2, by omega, ?_⟩
          simp [heq, hCz]
        | false =>
          obtain ⟨s3, hs3le, hs3eq⟩ := ih hpzs hczs
            (rem := rem - (fnCost f z + x.length + 1 + s2)) (by omega) (by omega)
          refine ⟨fnCost f z + x.length + 1 + s2 + s3, by omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hs3eq, List.any_cons, heq, hCz, Bool.and_false,
            Bool.false_or]

/-- Berman–Orponen–Schöning transfer theorem: every `B` admitting a `≤_{1-1,li,lin}^p` reduction
from `greedyLang` has a proper exponential-density polynomial complexity core recognizable in
`InE` (and hence in `InEXP`). -/
theorem polyOneOneLiLinRed_transfers_exp_dense_core {B : Lang}
    (hred : PolyOneOneLiLinRed greedyLang B) :
    ∃ C : Lang, IsProperPolyCore B C ∧ IsExpDense C ∧ InE C ∧ InEXP C := by
  obtain ⟨f, c, hc1, hinj, hli, hlin, hf_red⟩ := hred
  let C := imageCore f greedyLang
  obtain ⟨df, hdf⟩ := fnCost_poly_bound f
  -- 1. `C ⊆ B`:
  have hsub : ∀ y, C y = true → B y = true := by
    intro y hy
    unfold C imageCore at hy
    rw [List.any_eq_true] at hy
    obtain ⟨x, _, hpair⟩ := hy
    rw [Bool.and_eq_true, beq_iff_eq] at hpair
    rw [← hpair.1, ← hf_red x]; exact hpair.2
  -- 2. `IsExpDense C` (using `c' = 2 * c`):
  have hexp : IsExpDense C := by
    refine ⟨2 * c, by omega, fun N => ?_⟩
    set m := max N 4
    set n := c * m + c
    have hNm : N ≤ m := le_max_left _ _
    have hmc : m ≤ c * m := Nat.le_mul_of_pos_left m (by omega)
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    have hgm := greedyLang_census_ge m (le_max_right _ _)
    have hdiv : n / (2 * c) ≤ m := by
      have h1 : n < 2 * c * (m + 1) := by dsimp [n]; nlinarith
      have h2 := Nat.div_lt_of_lt_mul h1
      omega
    have hpow : 2 ^ (n / (2 * c)) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hdiv
    have hmap : census greedyLang m ≤ census C n := by
      unfold census
      apply nodup_length_le_of_inj_into ((wordsUpTo_nodup m).filter _) (evalFn f)
      · intro x hx
        obtain ⟨hxu, hxg⟩ := List.mem_filter.mp hx
        have hxl : x.length ≤ m := (mem_wordsUpTo_iff m x).mp hxu
        have hyl : (evalFn f x).length ≤ n := by
          have := hlin x; have := Nat.mul_le_mul_left c hxl; dsimp [n]; omega
        refine List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n _).mpr hyl, ?_⟩
        unfold C imageCore; rw [List.any_eq_true]
        exact ⟨x, (mem_wordsUpTo_iff _ x).mpr (hli x), by simp [hxg]⟩
      · intro a _ b _ heq; exact hinj heq
    exact le_trans hpow (le_trans hgm hmap)
  -- 3. `IsPolyCore B C`:
  have hcore : IsPolyCore B C := by
    refine ⟨isInfiniteLang_of_nonSparse (isNonSparse_of_expDense hexp), fun m k hcons => ?_⟩
    set k' := (df + 2) * (k + 1) + 6
    let stall : WordProg := .comp (.unaryPoly (k' + 1)) (.const false)
    let mCl : WordProg := .comp f (.clockedTry m k stall)
    have hbudget : ∀ x : Word,
        fnCost f x + ((evalFn f x).length + 2) ^ k + 4 ≤ (x.length + 2) ^ k' := by
      intro x
      have hfx := hdf x
      have hbase : (evalFn f x).length + 2 ≤ (x.length + 2) ^ (df + 2) := by
        have h1 : 1 ≤ (x.length + 2) ^ df := Nat.one_le_pow _ _ (by omega)
        have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
        have hp : (x.length + 2) ^ (df + 2) =
            (x.length + 2) ^ df * ((x.length + 2) * (x.length + 2)) := by ring
        nlinarith
      have hpowk : ((evalFn f x).length + 2) ^ k ≤ (x.length + 2) ^ ((df + 2) * k) :=
        calc ((evalFn f x).length + 2) ^ k
            ≤ ((x.length + 2) ^ (df + 2)) ^ k := Nat.pow_le_pow_left hbase k
          _ = (x.length + 2) ^ ((df + 2) * k) := (Nat.pow_mul _ _ _).symm
      have hcf : fnCost f x ≤ (x.length + 2) ^ ((df + 2) * (k + 1)) :=
        le_trans hfx.1 (Nat.pow_le_pow_right (by omega) (by nlinarith))
      have hpk : ((evalFn f x).length + 2) ^ k ≤ (x.length + 2) ^ ((df + 2) * (k + 1)) :=
        le_trans hpowk (Nat.pow_le_pow_right (by omega) (by nlinarith))
      have hge : 1 ≤ (x.length + 2) ^ ((df + 2) * (k + 1)) := Nat.one_le_pow _ _ (by omega)
      have h64 : 64 ≤ (x.length + 2) ^ 6 := by
        have : 2 ^ 6 ≤ (x.length + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6; omega
      have hT : (x.length + 2) ^ k' =
          (x.length + 2) ^ ((df + 2) * (k + 1)) * (x.length + 2) ^ 6 :=
        Nat.pow_add (x.length + 2) ((df + 2) * (k + 1)) 6
      have h64T : 64 * (x.length + 2) ^ ((df + 2) * (k + 1)) ≤ (x.length + 2) ^ k' :=
        calc 64 * (x.length + 2) ^ ((df + 2) * (k + 1))
            = (x.length + 2) ^ ((df + 2) * (k + 1)) * 64 := Nat.mul_comm _ _
          _ ≤ (x.length + 2) ^ ((df + 2) * (k + 1)) * (x.length + 2) ^ 6 :=
              Nat.mul_le_mul_left _ h64
          _ = (x.length + 2) ^ k' := hT.symm
      omega
    have hmCl_eq : ∀ x : Word,
        evalWP mCl x ((x.length + 2) ^ k') =
          evalWP m (evalFn f x) (((evalFn f x).length + 2) ^ k) := by
      intro x
      have hbud := hbudget x
      have hpos : 1 ≤ (x.length + 2) ^ k' := Nat.one_le_pow _ _ (by omega)
      have hsucc : (x.length + 2) ^ k' = ((x.length + 2) ^ k' - 1) + 1 := by omega
      unfold evalWP; rw [hsucc]; simp only [mCl, evalSteps]
      have hcF : fnCost f x ≤ (x.length + 2) ^ k' - 1 := by omega
      simp only [hcF, ite_true]
      have hrem_pos : 1 ≤ (x.length + 2) ^ k' - 1 - fnCost f x := by omega
      have hrem_s : (x.length + 2) ^ k' - 1 - fnCost f x =
          ((x.length + 2) ^ k' - 1 - fnCost f x - 1) + 1 := by omega
      rw [hrem_s]; simp only [evalSteps]
      have hclk_le : ((evalFn f x).length + 2) ^ k ≤
          (x.length + 2) ^ k' - 1 - fnCost f x - 1 := by omega
      simp only [hclk_le, ite_true]
      cases hs : evalSteps m (evalFn f x) (((evalFn f x).length + 2) ^ k) with
      | some r => simp
      | none =>
        have hstall : evalSteps stall (evalFn f x)
            ((x.length + 2) ^ k' - 1 - fnCost f x - 1 - ((evalFn f x).length + 2) ^ k) = none := by
          generalize hF : ((x.length + 2) ^ k' - 1 - fnCost f x - 1 -
              ((evalFn f x).length + 2) ^ k) = fuel
          cases fuel with
          | zero => simp [evalSteps]
          | succ F' =>
            simp only [stall, evalSteps, fnCost]
            have hli' : x.length + 2 ≤ (evalFn f x).length + 2 := by have := hli x; omega
            have hpow : (x.length + 2) ^ (k' + 1) ≤ ((evalFn f x).length + 2) ^ (k' + 1) :=
              Nat.pow_le_pow_left hli' (k' + 1)
            have hgt : (x.length + 2) ^ k' < (x.length + 2) ^ (k' + 1) + 1 := by
              have h1 : 1 ≤ (x.length + 2) ^ k' := Nat.one_le_pow _ _ (by omega)
              have h2 : (x.length + 2) ^ k' * 2 ≤ (x.length + 2) ^ k' * (x.length + 2) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.pow_succ _ k']; omega
            have hnot : ¬ ((evalFn f x).length + 2) ^ (k' + 1) + 1 ≤ F' := by omega
            simp [hnot]
        rw [hstall]
    have hcons' : ConsistentInPoly mCl k' greedyLang := by
      intro x b hb
      rw [hmCl_eq x] at hb
      rw [hf_red x]; exact hcons (evalFn f x) b hb
    obtain ⟨N0, hN0⟩ := greedyLang_self_core.2.2 mCl k' hcons'
    refine ⟨(N0 + 2) ^ df + 1, fun y hy => ?_⟩
    dsimp only
    cases hCy : C y with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      unfold C imageCore at hCy
      rw [List.any_eq_true] at hCy
      obtain ⟨x, _, hpair⟩ := hCy
      rw [Bool.and_eq_true, beq_iff_eq] at hpair
      have hxge : N0 ≤ x.length := by
        by_contra hlt
        have h1 : (evalFn f x).length ≤ (x.length + 2) ^ df := (hdf x).2
        have h2 : (x.length + 2) ^ df ≤ (N0 + 2) ^ df := Nat.pow_le_pow_left (by omega) df
        rw [hpair.1] at h1; omega
      have hnone := hN0 x hxge
      dsimp only at hnone; simp only [Bool.true_and] at hnone
      rw [← hpair.1, ← hmCl_eq x]
      exact hnone
  -- 4. `InE C` via `WordProg.preimageSearch f .greedyDiagE`:
  have hinE : InE C := by
    refine ⟨2 * df + 30, .preimageSearch f .greedyDiagE, fun y => ?_⟩
    set n := y.length
    set cMax := 2 ^ ((df + 2) * n + 2 * df + 4)
    set Tp := 2 ^ (4 * n + 24)
    set Eexp := (2 * df + 30) * n + (2 * df + 30)
    have hTpos : 1 ≤ 2 ^ Eexp := Nat.one_le_pow _ _ (by decide)
    have hTsucc : 2 ^ Eexp = (2 ^ Eexp - 1) + 1 := by omega
    have hc_le : ∀ z ∈ wordsUpTo n, fnCost f z + n + 1 ≤ cMax := by
      intro z hz
      have hzl : z.length ≤ n := (mem_wordsUpTo_iff n z).mp hz
      have hf1 : fnCost f z ≤ (n + 2) ^ df :=
        le_trans (hdf z).1 (Nat.pow_le_pow_left (by omega) df)
      have hn2 : n + 2 ≤ 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n + 1)
        have hp : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hf2 : (n + 2) ^ df ≤ 2 ^ (df * n + 2 * df) := by
        have hmul_eq : (n + 2) * df = df * n + 2 * df := by ring
        calc (n + 2) ^ df ≤ (2 ^ (n + 2)) ^ df := Nat.pow_le_pow_left hn2 df
          _ = 2 ^ ((n + 2) * df) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ (df * n + 2 * df) := by rw [hmul_eq]
      have h1 : 2 ^ (df * n + 2 * df) ≤ 2 ^ ((df + 2) * n + 2 * df + 2) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have h2 : n + 2 ≤ 2 ^ ((df + 2) * n + 2 * df + 2) :=
        le_trans hn2 (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have h3 : cMax = 4 * 2 ^ ((df + 2) * n + 2 * df + 2) := by
        dsimp [cMax]; rw [show (df + 2) * n + 2 * df + 4 = ((df + 2) * n + 2 * df + 2) + 2 by omega,
          Nat.pow_add]; ring
      omega
    have hp_ok : ∀ z ∈ wordsUpTo n, evalWP .greedyDiagE z Tp = some (greedyLang z) := by
      intro z hz
      have hzl : z.length ≤ n := (mem_wordsUpTo_iff n z).mp hz
      exact evalWP_mono (greedyLang_decides z)
        (Nat.pow_le_pow_right (by decide) (by omega : 4 * z.length + 24 ≤ 4 * n + 24))
    have hfuel : (wordsUpTo n).length * (cMax + Tp) + 1 ≤ 2 ^ Eexp - 1 := by
      have hw : (wordsUpTo n).length ≤ 2 ^ (n + 1) := wordsUpTo_length_le n
      have hA : cMax ≤ 2 ^ ((df + 4) * n + 2 * df + 26) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hB : Tp ≤ 2 ^ ((df + 4) * n + 2 * df + 26) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hsum : cMax + Tp ≤ 2 ^ ((df + 4) * n + 2 * df + 27) := by
        have hp : 2 ^ ((df + 4) * n + 2 * df + 27) =
            2 ^ ((df + 4) * n + 2 * df + 26) + 2 ^ ((df + 4) * n + 2 * df + 26) := by
          rw [Nat.pow_succ]; omega
        omega
      have hmul := Nat.mul_le_mul hw hsum
      have hprod : 2 ^ (n + 1) * 2 ^ ((df + 4) * n + 2 * df + 27) =
          2 ^ ((df + 5) * n + 2 * df + 28) := by
        have hadd : (n + 1) + ((df + 4) * n + 2 * df + 27) = (df + 5) * n + 2 * df + 28 := by ring
        rw [← Nat.pow_add, hadd]
      have hfin : 2 ^ ((df + 5) * n + 2 * df + 28) + 2 ≤ 2 ^ Eexp := by
        have hE1 : (df + 5) * n + 2 * df + 28 ≤ Eexp - 1 := by dsimp [Eexp]; nlinarith
        have ha : 2 ^ ((df + 5) * n + 2 * df + 28) ≤ 2 ^ (Eexp - 1) :=
          Nat.pow_le_pow_right (by decide) hE1
        have hEp : 2 ≤ Eexp := by dsimp [Eexp]; omega
        have hb : 2 ^ Eexp = 2 ^ (Eexp - 1) + 2 ^ (Eexp - 1) := by
          conv_lhs => rw [show Eexp = (Eexp - 1) + 1 by omega]
          rw [Nat.pow_succ]; omega
        have hc : 2 ≤ 2 ^ (Eexp - 1) := by
          have : 2 ^ 1 ≤ 2 ^ (Eexp - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      omega
    dsimp only; unfold evalWP; rw [hTsucc]; simp only [evalSteps]
    obtain ⟨s, _, hseq⟩ := preimageSearchList_spec (wordsUpTo n) hp_ok hc_le
      (cap := 2 ^ Eexp - 1) (rem := 2 ^ Eexp - 1) le_rfl hfuel
    rw [hseq]; rfl
  exact ⟨C, ⟨hsub, hcore⟩, hexp, hinE, inEXP_of_inE hinE⟩

/-- **Flagship Theorem 3a (Orponen–Schöning 1986 — Explicit `EXP`-Complete Exponential-Density
Core):** The canonical `≤_m^p`-complete set `univExpLang` for `EXP` unconditionally admits a
proper exponential-density polynomial complexity core `C ⊆ univExpLang` recognizable in
`E ⊆ EXP`. -/
theorem os86_exp_complete_exp_dense_core :
    IsEXPComplete univExpLang ∧
    ∃ C : Lang, IsProperPolyCore univExpLang C ∧ IsExpDense C ∧ InE C ∧ InEXP C :=
  ⟨univExpLang_complete.1,
    polyOneOneLiLinRed_transfers_exp_dense_core (univExpLang_complete.2 greedyLang greedyLang_inE)⟩

/-- **Flagship Theorem 3b (Orponen–Schöning 1986 — Universal `E`/`EXP`-Complete Transfer):**
Every language `B` that is `≤_{1-1,li,lin}^p`-hard for `E` (including Berman–Orponen–Schöning
padded `EXP`-complete languages) unconditionally admits a proper exponential-density
polynomial complexity core `C ⊆ B` recognizable in `E ⊆ EXP`. -/
theorem os86_exptime_complete_exp_dense_core {B : Lang} (hB : IsEHardLiLin B) :
    ∃ C : Lang, IsProperPolyCore B C ∧ IsExpDense C ∧ InE C ∧ InEXP C :=
  polyOneOneLiLinRed_transfers_exp_dense_core (hB greedyLang greedyLang_inE)

/-! ## Section 2: Sharpness Contrasts (`3` Counterexamples) -/

/-- `P`-immunity: an infinite language containing no infinite subset in `InP`. -/
def IsPImmune (A : Lang) : Prop :=
  IsInfiniteLang A ∧ ∀ S : Lang, InP S → (∀ x, S x = true → A x = true) → IsFiniteLang S

/-- `P`-bi-immunity: both `A` and its complement `!A` are `P`-immune. -/
def IsPBiImmune (A : Lang) : Prop := IsPImmune A ∧ IsPImmune (fun x => !A x)

/-- Nonuniform polynomial-size lookup advice witness (`A` agrees with a poly-time machine up to
a polynomial-size advice list `adv` at every length bound `n`). -/
def HasPolyLookupAdvice (A : Lang) : Prop :=
  ∃ (d k : Nat) (p : WordProg),
    ∀ n : Nat, ∃ adv : List Word, adv.length ≤ (n + 2) ^ d ∧
      ∀ x : Word, x.length ≤ n →
        (A x = true ↔ evalWP p x ((x.length + 2) ^ k) = some true ∨ x ∈ adv)

/-- **Sharpness Contrast 1 (Sparse Core Exhaustion Collapse):**
1. If `C ⊆ A` is sparse and `A \ C ∈ InP`, then `A` has polynomial-size nonuniform lookup
   advice (`HasPolyLookupAdvice A`).
2. If a consistent poly-time machine `m` decides `A` outside a sparse set `C`, then `InAPT A`,
   so `A` has NO non-sparse polynomial complexity core, `IsNPHard A → ¬ PNeqNP`, and
   unconditionally `A ≠ greedyLang ∧ A ≠ univExpLang`. -/
theorem os86_sparse_core_exhaustion_contrast {A C : Lang} (hC : IsSparseDensity C) :
    ((∀ x, C x = true → A x = true) → InP (fun x => A x && !C x) → HasPolyLookupAdvice A) ∧
    ((∃ m k, ConsistentInPoly m k A ∧
        ∀ x, C x = false → (evalWP m x ((x.length + 2) ^ k)).isSome = true) →
      InAPT A ∧
      (∀ C', IsPolyCore A C' → IsSparseDensity C') ∧
      (IsNPHard A → ¬ PNeqNP) ∧
      A ≠ greedyLang ∧ A ≠ univExpLang) := by
  constructor
  · rintro hsub ⟨k, p, hp⟩
    obtain ⟨d, hd⟩ := hC
    refine ⟨d, k, p, fun n => ⟨(wordsUpTo n).filter C, hd n, fun x hx => ?_⟩⟩
    rw [hp x, List.mem_filter]
    cases hCx : C x with
    | true =>
      simp [hsub x hCx, (mem_wordsUpTo_iff n x).mpr hx]
    | false =>
      cases hAx : A x <;> simp [hAx, hCx]
  · rintro ⟨m, k, hcons, hdec_off⟩
    have hAPT : InAPT A := by
      refine ⟨m, k, hcons, isSparseDensity_of_subset (fun x hx => ?_) hC⟩
      cases hCx : C x with
      | true => rfl
      | false =>
        have hsome := hdec_off x hCx
        simp [hsome] at hx
    have hno_ns : ∀ C', IsPolyCore A C' → IsSparseDensity C' := by
      intro C' hcore
      obtain ⟨m', k', hcons', hsp'⟩ := hAPT
      obtain ⟨N, hN⟩ := hcore.2 m' k' hcons'
      refine isSparseDensity_of_subset (T := fun x => decide (x.length < N) ||
        !(evalWP m' x ((x.length + 2) ^ k')).isSome) (fun x hCx => ?_)
        (isSparseDensity_or (isSparseDensity_of_finite ⟨N, fun y hy => decide_eq_false (by omega)⟩)
          hsp')
      by_cases hx : x.length < N
      · simp [hx]
      · have hf := hN x (by omega); simp only [hCx, Bool.true_and] at hf; simp [hf]
    refine ⟨hAPT, hno_ns, fun hHard hP => not_inAPT_of_npHard_of_pNeqNP hP hHard hAPT, ?_, ?_⟩
    · intro heq
      subst heq
      exact isNonSparse_of_expDense greedyLang_exp_dense (hno_ns greedyLang greedyLang_self_core.1.2)
    · intro heq
      subst heq
      obtain ⟨_, C', hcore', hexp', _, _⟩ := os86_exp_complete_exp_dense_core
      exact isNonSparse_of_expDense hexp' (hno_ns C' hcore'.2)

/-- **Sharpness Contrast 2 (Why `P` Languages and `P`-Recognizable Proper Cores Fail):**
1. If `InP A`, then `A` admits NO polynomial complexity core (`∀ C, ¬ IsPolyCore A C`).
2. No proper polynomial complexity core `C ⊆ A` can belong to `InP`
   (`IsProperPolyCore A C → ¬ InP C`) — unconditionally, via a short-circuiting `.or` decider
   consistent with `A` that halts on all of `C` and times out off `C`.
3. If `C ⊆ A`, `InP C`, and `InP (fun x => A x && !C x)`, then `InP A`. -/
theorem os86_no_poly_core_in_p (A : Lang) :
    (InP A → ∀ C, ¬ IsPolyCore A C) ∧
    (∀ C, IsProperPolyCore A C → ¬ InP C) ∧
    (∀ C, (∀ x, C x = true → A x = true) → InP C → InP (fun x => A x && !C x) → InP A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, p, hp⟩ C hcore
    have hcons : ConsistentInPoly p k A := fun x b hb => by
      have := hp x; rw [hb] at this; exact Option.some.inj this
    obtain ⟨N, hN⟩ := hcore.2 p k hcons
    obtain ⟨w, hwl, hCw⟩ := (isInfiniteLang_iff C).mp hcore.1 N
    have hf := hN w hwl
    simp only [hCw, hp w, Option.isSome_some, Bool.and_self] at hf
    exact Bool.noConfusion hf
  · rintro C ⟨hsub, hcore⟩ ⟨k, mC, hmC⟩
    let stall : WordProg := .comp (.unaryPoly (k + 3)) (.const false)
    let m' : WordProg := .or mC stall
    have hstall_none : ∀ x F, F ≤ (x.length + 2) ^ (k + 2) → evalSteps stall x F = none := by
      intro x F hF
      cases F with
      | zero => simp [evalSteps]
      | succ F' =>
        simp only [stall, evalSteps, fnCost]
        have hbig : (x.length + 2) ^ (k + 2) < (x.length + 2) ^ (k + 3) + 1 := by
          have hp : (x.length + 2) ^ (k + 3) = (x.length + 2) ^ (k + 2) * (x.length + 2) := by
            rw [Nat.pow_succ]
          have h1 : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have hnot : ¬ (x.length + 2) ^ (k + 3) + 1 ≤ F' := by omega
        simp [hnot]
    have hcons' : ConsistentInPoly m' (k + 2) A := by
      intro x b hb
      have hpos : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have hsucc : (x.length + 2) ^ (k + 2) = ((x.length + 2) ^ (k + 2) - 1) + 1 := by omega
      have hle_k : (x.length + 2) ^ k ≤ (x.length + 2) ^ (k + 2) - 1 := by
        have hp : (x.length + 2) ^ (k + 2) = (x.length + 2) ^ k * ((x.length + 2) * (x.length + 2)) := by
          rw [Nat.pow_add]; ring
        have h1 : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
        have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
        nlinarith
      have hCx := hmC x
      unfold evalWP at hCx hb; rw [hsucc] at hb; simp only [m', evalSteps] at hb
      cases hs : evalSteps mC x ((x.length + 2) ^ k) with
      | none => rw [hs] at hCx; cases hCx
      | some r =>
        rw [hs] at hCx; simp only [Option.map_some, Option.some.injEq] at hCx
        have hs' := evalSteps_mono _ mC x ((x.length + 2) ^ (k + 2) - 1) r.1 r.2 hle_k hs
        rw [hs'] at hb; rcases r with ⟨b1, s1⟩; dsimp only at hCx hb
        cases b1 with
        | true =>
          simp only [Option.map_some, Option.some.injEq] at hb
          rw [← hb, hsub x hCx.symm]
        | false =>
          dsimp only at hb
          split_ifs at hb with hs1
          · rw [hstall_none x _ (by omega)] at hb; cases hb
          · cases hb
    have hhalt_C : ∀ x, C x = true → evalWP m' x ((x.length + 2) ^ (k + 2)) = some true := by
      intro x hCx
      have hpos : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have hsucc : (x.length + 2) ^ (k + 2) = ((x.length + 2) ^ (k + 2) - 1) + 1 := by omega
      have hle_k : (x.length + 2) ^ k ≤ (x.length + 2) ^ (k + 2) - 1 := by
        have hp : (x.length + 2) ^ (k + 2) = (x.length + 2) ^ k * ((x.length + 2) * (x.length + 2)) := by
          rw [Nat.pow_add]; ring
        have h1 : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
        have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
        nlinarith
      have hm := hmC x; rw [hCx] at hm
      unfold evalWP at hm ⊢; rw [hsucc]; simp only [m', evalSteps]
      cases hs : evalSteps mC x ((x.length + 2) ^ k) with
      | none => rw [hs] at hm; cases hm
      | some r =>
        rw [hs] at hm; simp only [Option.map_some, Option.some.injEq] at hm
        have hs' := evalSteps_mono _ mC x ((x.length + 2) ^ (k + 2) - 1) r.1 r.2 hle_k hs
        rw [hs']; rcases r with ⟨b1, s1⟩; dsimp only at hm; subst hm; simp
    obtain ⟨N, hN⟩ := hcore.2 m' (k + 2) hcons'
    obtain ⟨w, hwl, hCw⟩ := (isInfiniteLang_iff C).mp hcore.1 N
    have hf := hN w hwl
    simp only [hCw, hhalt_C w hCw, Option.isSome_some, Bool.and_self] at hf
    exact Bool.noConfusion hf
  · intro C hsub hCP hdiffP
    have hEq : A = fun x => C x || (A x && !C x) := by
      funext x
      cases hCx : C x with
      | true => simp [hsub x hCx]
      | false => simp
    rw [hEq]
    exact inP_or hCP hdiffP

/-- Explicit split language separating proper core density from `P`-immunity: tags `pairWord [false] y`
are unconditionally accepted (`P`-easy slice of exponential density), while tags `pairWord [true] y`
encode `greedyLang y` (exponential-density proper polynomial complexity core). -/
def splitEasyHardLang (w : Word) : Bool :=
  match unpairWord w with
  | some ([false], _) => true
  | some ([true], y) => greedyLang y
  | _ => false

/-- The `P`-easy slice of `splitEasyHardLang`: accepts every `w` with `unpairWord w = some ([false], _)`. -/
def splitEasySlice (w : Word) : Bool :=
  match unpairWord w with
  | some (u, _) => u == [false]
  | none => false

/-- `greedyLang` is `P`-bi-immune (`IsPBiImmune greedyLang`). -/
theorem greedyLang_pBiImmune : IsPBiImmune greedyLang := by
  have hcons_sub : ∀ (A S : Lang), InP S → (∀ x, S x = true → A x = true) →
      IsPolyCore A (fun _ => true) → IsFiniteLang S := by
    intro A S ⟨k, mS, hmS⟩ hsub hcore
    let stall : WordProg := .comp (.unaryPoly (k + 3)) (.const false)
    let m' : WordProg := .or mS stall
    have hstall_none : ∀ x F, F ≤ (x.length + 2) ^ (k + 2) → evalSteps stall x F = none := by
      intro x F hF
      cases F with
      | zero => simp [evalSteps]
      | succ F' =>
        simp only [stall, evalSteps, fnCost]
        have hp : (x.length + 2) ^ (k + 3) = (x.length + 2) ^ (k + 2) * (x.length + 2) := by
          rw [Nat.pow_succ]
        have h1 : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
        have hnot : ¬ (x.length + 2) ^ (k + 3) + 1 ≤ F' := by nlinarith
        simp [hnot]
    have hle_k : ∀ x : Word, (x.length + 2) ^ k ≤ (x.length + 2) ^ (k + 2) - 1 := by
      intro x
      have hp : (x.length + 2) ^ (k + 2) = (x.length + 2) ^ k * ((x.length + 2) * (x.length + 2)) := by
        rw [Nat.pow_add]; ring
      have h1 : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
      have hge : (x.length + 2) ^ k + 1 ≤ (x.length + 2) ^ (k + 2) := by nlinarith
      omega
    have hcons' : ConsistentInPoly m' (k + 2) A := by
      intro x b hb
      have hpos : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have hsucc : (x.length + 2) ^ (k + 2) = ((x.length + 2) ^ (k + 2) - 1) + 1 := by omega
      have hSx := hmS x
      unfold evalWP at hSx hb; rw [hsucc] at hb; simp only [m', evalSteps] at hb
      cases hs : evalSteps mS x ((x.length + 2) ^ k) with
      | none => rw [hs] at hSx; cases hSx
      | some r =>
        rw [hs] at hSx; simp only [Option.map_some, Option.some.injEq] at hSx
        have hs' := evalSteps_mono _ mS x ((x.length + 2) ^ (k + 2) - 1) r.1 r.2 (hle_k x) hs
        rw [hs'] at hb; rcases r with ⟨b1, s1⟩; dsimp only at hSx hb
        cases b1 with
        | true => simp only [Option.map_some, Option.some.injEq] at hb; rw [← hb, hsub x hSx.symm]
        | false =>
          dsimp only at hb
          split_ifs at hb with hs1
          · rw [hstall_none x _ (by omega)] at hb; cases hb
          · cases hb
    obtain ⟨N, hN⟩ := hcore.2 m' (k + 2) hcons'
    refine ⟨N, fun x hx => ?_⟩
    cases hSx : S x with
    | false => rfl
    | true =>
      have hpos : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have hsucc : (x.length + 2) ^ (k + 2) = ((x.length + 2) ^ (k + 2) - 1) + 1 := by omega
      have hm := hmS x; rw [hSx] at hm
      have hhalt : evalWP m' x ((x.length + 2) ^ (k + 2)) = some true := by
        unfold evalWP at hm ⊢; rw [hsucc]; simp only [m', evalSteps]
        cases hs : evalSteps mS x ((x.length + 2) ^ k) with
        | none => rw [hs] at hm; cases hm
        | some r =>
          rw [hs] at hm; simp only [Option.map_some, Option.some.injEq] at hm
          have hs' := evalSteps_mono _ mS x ((x.length + 2) ^ (k + 2) - 1) r.1 r.2 (hle_k x) hs
          rw [hs']; rcases r with ⟨b1, s1⟩; dsimp only at hm; subst hm; simp
      have hf := hN x hx
      simp [hhalt] at hf
  have hcomp_core : IsPolyCore (fun x => !greedyLang x) (fun _ => true) := by
    refine ⟨greedyLang_self_core.2.1, fun m k hcons => ?_⟩
    let stall : WordProg := .comp (.unaryPoly (k + 4)) (.const false)
    let mNot : WordProg := .not (.clockedTry m k stall)
    have hmNot_eq : ∀ x : Word,
        evalWP mNot x ((x.length + 2) ^ (k + 2)) =
          (evalWP m x ((x.length + 2) ^ k)).map (!·) := by
      intro x
      have hpos : 1 ≤ (x.length + 2) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      have hpow2 : (x.length + 2) ^ (k + 2) =
          (x.length + 2) ^ k * ((x.length + 2) * (x.length + 2)) := by
        rw [Nat.pow_add]; ring
      have h1k : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
      have hge4 : (x.length + 2) ^ k + 3 ≤ (x.length + 2) ^ (k + 2) := by nlinarith
      have hsucc1 : (x.length + 2) ^ (k + 2) = ((x.length + 2) ^ (k + 2) - 1) + 1 := by omega
      have hsucc2 : (x.length + 2) ^ (k + 2) - 1 = ((x.length + 2) ^ (k + 2) - 2) + 1 := by omega
      unfold evalWP; rw [hsucc1]; simp only [mNot, evalSteps]
      rw [hsucc2]; simp only [evalSteps]
      have hclk : (x.length + 2) ^ k ≤ (x.length + 2) ^ (k + 2) - 2 := by omega
      simp only [hclk, ite_true]
      cases hs : evalSteps m x ((x.length + 2) ^ k) with
      | some r => simp
      | none =>
        have hstall : evalSteps stall x ((x.length + 2) ^ (k + 2) - 2 - (x.length + 2) ^ k) =
            none := by
          generalize hF : ((x.length + 2) ^ (k + 2) - 2 - (x.length + 2) ^ k) = fuel
          cases fuel with
          | zero => simp [evalSteps]
          | succ F' =>
            simp only [stall, evalSteps, fnCost]
            have hpow4 : (x.length + 2) ^ (k + 4) =
                (x.length + 2) ^ (k + 2) * ((x.length + 2) * (x.length + 2)) := by
              rw [Nat.pow_add]; ring
            have hge4' : (x.length + 2) ^ (k + 2) < (x.length + 2) ^ (k + 4) + 1 := by nlinarith
            have hnot : ¬ (x.length + 2) ^ (k + 4) + 1 ≤ F' := by omega
            simp [hnot]
        rw [hstall]; rfl
    have hcons_not : ConsistentInPoly mNot (k + 2) greedyLang := by
      intro x b hb
      rw [hmNot_eq x] at hb
      cases hm : evalWP m x ((x.length + 2) ^ k) with
      | none => rw [hm] at hb; cases hb
      | some b0 =>
        rw [hm] at hb; simp only [Option.map_some, Option.some.injEq] at hb
        have heq := hcons x b0 hm
        rw [← hb, heq]; simp
    obtain ⟨N, hN⟩ := greedyLang_self_core.2.2 mNot (k + 2) hcons_not
    refine ⟨N, fun x hx => ?_⟩
    have hf := hN x hx
    simp only [Bool.true_and, hmNot_eq x, Option.isSome_map] at hf ⊢
    exact hf
  exact ⟨⟨isInfiniteLang_of_nonSparse (isNonSparse_of_expDense greedyLang_exp_dense),
    fun S hSP hsub => hcons_sub greedyLang S hSP hsub greedyLang_self_core.2⟩,
    ⟨by
      -- `!greedyLang` is also infinite (otherwise `greedyLang` is co-finite, hence in `InP`!):
      intro hfin
      have hnot_inP : InP (fun x => !greedyLang x) := by
        obtain ⟨N, hN⟩ := hfin
        let ws := (wordsUpTo N).filter (fun x => !greedyLang x)
        have hEq : (fun x => !greedyLang x) = fun x => decide (x ∈ ws) := by
          funext x
          by_cases hx : x.length ≤ N
          · simp [ws, List.mem_filter, (mem_wordsUpTo_iff N x).mpr hx]
          · have h1 := hN x (by omega)
            have h2 : x ∉ ws := by
              intro hm; have := (mem_wordsUpTo_iff N x).mp (List.mem_filter.mp hm).1; omega
            simp [h1, h2]
        rw [hEq]; exact finiteListWP_inP ws
      have hG_inP : InP greedyLang := by
        have hEq : greedyLang = fun x => !(!greedyLang x) := by funext x; simp
        rw [hEq]; exact inP_not hnot_inP
      exact (os86_no_poly_core_in_p greedyLang).1 hG_inP greedyLang greedyLang_self_core.1.2,
    fun S hSP hsub => hcons_sub (fun x => !greedyLang x) S hSP hsub hcomp_core⟩⟩

/-- **Sharpness Contrast 3 (Core Density vs `P`-Immunity):**
`splitEasyHardLang` admits a proper exponential-density polynomial complexity core `C` in `InE`,
yet is NOT `P`-immune (it contains the exponential-density `P`-decidable slice `splitEasySlice`),
contrasting directly with the `P`-bi-immune `E`-language `greedyLang`. -/
theorem os86_core_vs_bi_immune_contrast :
    (∃ C : Lang, IsProperPolyCore splitEasyHardLang C ∧ IsExpDense C ∧ InE C) ∧
    InP splitEasySlice ∧
    IsExpDense splitEasySlice ∧
    (∀ x, splitEasySlice x = true → splitEasyHardLang x = true) ∧
    ¬ IsPImmune splitEasyHardLang ∧
    IsPBiImmune greedyLang := by
  have hred : PolyOneOneLiLinRed greedyLang splitEasyHardLang := by
    let f : WordFn := .pair (.const [true]) .id
    refine ⟨f, 4, by omega, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ heq
      have h1 : evalFn f x₁ = pairWord [true] x₁ := rfl
      have h2 : evalFn f x₂ = pairWord [true] x₂ := rfl
      rw [h1, h2] at heq
      have hu := congrArg unpairWord heq
      simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hu
      exact hu.2
    · intro x; change x.length ≤ (pairWord [true] x).length; rw [pairWord_length]; omega
    · intro x; change (pairWord [true] x).length ≤ 4 * x.length + 4; rw [pairWord_length]; simp; omega
    · intro x; change greedyLang x = splitEasyHardLang (pairWord [true] x)
      unfold splitEasyHardLang; rw [unpairWord_pairWord]
  obtain ⟨C, hcore, hexp, hinE, _⟩ := polyOneOneLiLinRed_transfers_exp_dense_core hred
  have heasy_inP : InP splitEasySlice := by
    refine ⟨3, .comp (.fst .id) (.eqWord [false]), fun x => ?_⟩
    have hcost : fnCost (.fst .id) x + (1 + (evalFn (.fst .id) x).length + 1) + 1 ≤
        (x.length + 2) ^ 3 := by
      have hf : fnCost (.fst .id) x = 2 * x.length + 2 := by simp [fnCost, evalFn]; omega
      have hl : (evalFn (.fst .id) x).length ≤ x.length := by
        have := evalFn_length_le_fnCost (.fst .id) x
        -- Direct check from `unpairWord`:
        simp only [evalFn]
        cases hu : unpairWord x with
        | none => simp
        | some p =>
          have hgen : ∀ n acc rest, rest.length ≤ n → unpairWordAux acc rest = some p →
              p.1.length ≤ acc.length + rest.length := by
            intro n; induction n with
            | zero => intro acc rest hl h'; cases rest <;> simp [unpairWordAux] at h' hl
            | succ n ihn =>
              intro acc rest hl h'
              cases rest with
              | nil => simp [unpairWordAux] at h'
              | cons b1 r1 =>
                cases r1 with
                | nil => simp [unpairWordAux] at h'
                | cons b2 r2 =>
                  cases b1 <;> cases b2 <;> simp only [unpairWordAux] at h'
                  · have := ihn (false :: acc) r2 (by simp at hl; omega) h'; simp at this ⊢; omega
                  · injection h' with hp; subst hp; simp
                  · cases h'
                  · have := ihn (true :: acc) r2 (by simp at hl; omega) h'; simp at this ⊢; omega
          simpa using hgen x.length [] x le_rfl hu
      have hpow : (x.length + 2) ^ 3 = (x.length + 2) * (x.length + 2) * (x.length + 2) := by ring
      nlinarith
    have heq : evalWP (.eqWord [false]) (evalFn (.fst .id) x)
        (1 + (evalFn (.fst .id) x).length + 1) = some (splitEasySlice x) := by
      unfold evalWP
      have hpos : 1 ≤ 1 + (evalFn (.fst .id) x).length + 1 := by omega
      have hs : 1 + (evalFn (.fst .id) x).length + 1 =
          (1 + (evalFn (.fst .id) x).length) + 1 := by omega
      rw [hs]; simp only [evalSteps, List.length_singleton]
      have hle : 1 + (evalFn (.fst .id) x).length + 1 ≤ (1 + (evalFn (.fst .id) x).length) + 1 :=
        by omega
      simp only [hle, ite_true, Option.map_some, Option.some.injEq]
      unfold splitEasySlice; simp only [evalFn]
      cases unpairWord x <;> simp
    exact evalWP_comp_of_le heq hcost
  have heasy_exp : IsExpDense splitEasySlice := by
    refine ⟨2, by omega, fun N => ?_⟩
    set m := max N 4
    set n := m + 4
    refine ⟨n, by dsimp [n, m]; omega, ?_⟩
    have hdiv : n / 2 ≤ m := by dsimp [n, m]; omega
    have hpow : 2 ^ (n / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hdiv
    have hmap : (wordsOfLen m).length ≤ census splitEasySlice n := by
      unfold census
      apply nodup_length_le_of_inj_into (wordsOfLen_nodup m) (fun y => pairWord [false] y)
      · intro y hy
        have hyl : y.length = m := (mem_wordsOfLen_iff m y).mp hy
        refine List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n _).mpr ?_, ?_⟩
        · rw [pairWord_length, List.length_singleton, hyl]; dsimp [n]; omega
        · unfold splitEasySlice; rw [unpairWord_pairWord]; rfl
      · intro a _ b _ heq
        have hu := congrArg unpairWord heq
        simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hu
        exact hu.2
    rw [wordsOfLen_length] at hmap
    exact le_trans hpow hmap
  have heasy_sub : ∀ x, splitEasySlice x = true → splitEasyHardLang x = true := by
    intro x hx
    unfold splitEasySlice at hx; unfold splitEasyHardLang
    cases hu : unpairWord x with
    | none => rw [hu] at hx; cases hx
    | some p =>
      rw [hu] at hx; rcases p with ⟨u, y⟩
      simp only [beq_iff_eq] at hx; subst hx; rfl
  refine ⟨⟨C, hcore, hexp, hinE⟩, heasy_inP, heasy_exp, heasy_sub, ?_, greedyLang_pBiImmune⟩
  intro himm
  exact isInfiniteLang_of_nonSparse (isNonSparse_of_expDense heasy_exp)
    (himm.2 splitEasySlice heasy_inP heasy_sub)

/-! ## Section 3: Executable `decide`-Verified Finite Witnesses (`4` Witnesses) -/

/-- Bounded 4-machine cancellation simulator over a finite trace of 8 inputs: records which
machine (index `0..3`) is canceled at each step and isolates the uncanceled hard-core inputs. -/
def finiteCancelTrace (halts : Nat → Nat → Bool) : Nat → List Nat → List (Nat × Option Nat)
  | 0, _ => []
  | k + 1, canc =>
    let prev := finiteCancelTrace halts k canc
    let cancNow := prev.filterMap Prod.snd
    let picked := (List.range 4).find? (fun m => !(m ∈ cancNow) && halts m k)
    prev ++ [(k, picked)]

/-- **Executable Witness 1 (`decide`):** Exact finite cancellation trace across 4 bounded machines
and 8 words, canceling each of the 4 machines at most once and isolating 4 surviving hard-core
words where no remaining machine halts. -/
theorem os86_witness_cancellation_trace :
    let halts : Nat → Nat → Bool := fun m x =>
      match m with
      | 0 => x == 1 || x == 5
      | 1 => x == 2 || x == 6
      | 2 => x == 4 || x == 7
      | 3 => x == 6 || x == 7
      | _ => false
    let tr := finiteCancelTrace halts 8 []
    tr = [(0, none), (1, some 0), (2, some 1), (3, none),
          (4, some 2), (5, none), (6, some 3), (7, none)] ∧
    (tr.filter (fun p => p.2.isNone)).length = 4 ∧
    (tr.filterMap Prod.snd).Nodup := by
  decide

/-- **Executable Witness 2 (`decide`):** Exact sparse density ceiling vs exponential witness count
at lengths `n = 4` (directly enumerating all `31` words of `wordsUpTo 4`) and `n = 6` (`2^7 - 1 = 127`
words): at `n = 6`, a greedy cancellation set of size `greedyCap 6 = 3` leaves `124` surviving hard
words, strictly dominating both the quadratic ceiling `(6 + 2)^2 = 64` and `2^(6 / 2) = 8`. -/
theorem os86_witness_sparse_vs_exp_density :
    (wordsUpTo 4).length = 31 ∧
    greedyCap 4 = 2 ∧
    2 ^ 4 < (wordsUpTo 4).length - greedyCap 4 ∧
    2 ^ (6 + 1) - 1 = 127 ∧
    greedyCap 6 = 3 ∧
    (6 + 2) ^ 2 < 127 - greedyCap 6 ∧
    2 ^ (6 / 2) < 127 - greedyCap 6 := by
  decide

/-- **Executable Witness 3 (`decide`):** Exact Berman-style `1-1` length-increasing linear padding
map `x ↦ pair3Word [true] x (unaryWord (x.length + 1))` over all `7` words of `{0,1}^{≤ 2}`,
certifying injectivity (`Nodup` image), length monotonicity, linear length bound `≤ 4|x| + 7`,
and exact preservation of a `6`-element hard-core subset. -/
theorem os86_witness_berman_pad_injective :
    let f : Word → Word := fun x => pair3Word [true] x (unaryWord (x.length + 1))
    let dom := wordsUpTo 2
    let img := dom.map f
    let hard : Word → Bool := fun x => decide (1 ≤ x.length)
    dom.length = 7 ∧
    img.Nodup ∧
    dom.all (fun x => decide (x.length < (f x).length ∧ (f x).length ≤ 4 * x.length + 7)) = true ∧
    (dom.filter hard).length = 6 ∧
    ((dom.filter hard).map f).Nodup := by
  decide

/-- **Executable Witness 4 (`decide`):** Exact `A \ C` easy-slice vs `C` hard-core partition
witness over `{0, 1}^4` (`16` words): half (`8` words) fall in the `P`-easy `false`-headed slice
and `6` of the `8` `true`-headed words form the hard core `C`, giving `|A| = 14`, `|A \ C| = 8`,
`|C| = 6`, disjointness, and exact union coverage. -/
theorem os86_witness_easy_vs_hard_partition :
    let dom := wordsOfLen 4
    let easy : Word → Bool := fun w => match w with | false :: _ => true | _ => false
    let hard : Word → Bool := fun w =>
      match w with
      | true :: b1 :: b2 :: _ => b1 || b2
      | _ => false
    let langA : Word → Bool := fun w => easy w || hard w
    dom.length = 16 ∧
    (dom.filter easy).length = 8 ∧
    (dom.filter hard).length = 6 ∧
    (dom.filter langA).length = 14 ∧
    dom.all (fun w => !(easy w && hard w)) = true ∧
    dom.all (fun w => (langA w && !hard w) == easy w) = true := by
  decide

end PNP.OS86
