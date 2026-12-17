/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MakinoOno12CharsetEnvelopeCore

/-!
# Model-Based Deduction and Horn Envelope Algorithms

This module continues the zero-Mathlib (`ml = 0`) formalization of Kazuhisa Makino and Hirotaka
Ono, *"Deductive Inference for the Interiors and Exteriors of Horn Theories"*, *ACM Transactions
on Computational Logic* **13**(3), Article 23, pp. 1–16 (Aug 2012, `doi:10.1145/2287718.2287723`;
`arXiv:0903.0422v1`), building directly over `PNP.MakinoOno12CharsetEnvelopeCore`.

## Main Components

1. **Repaired `Algorithm 2` (`Theorem 12`) and Polynomial Trace Verifier (`Section 1`):**
   - **Algorithm 2** (`alg2`) with empty-superset early-`Yes` repair (`S_v = ∅ → yes`),
     `O((n + 1)^{α+2} (|C| + 1))` step bound, and `O(n^2 (|C| + 1))` trace verifier `alg2Verify`.
2. **Repaired `Lemma 16` and Dual-Branch Clocked `Theorem 17` (`Section 2`):**
   - Subtraction-free **Lemma 16** (`|S| + α ≥ |P(c)|`, `|OFF(w) ∩ N(c)| + |P(c)| ≥ α + |S| + 1`)
     and dual-branch **Theorem 17** (`algExtCharset`) with explicit `S = ∅` scanning over `char(Σ)`.
3. **`Lemma 19` and Repaired `Algorithm 3` (`Theorem 22`) (`Section 3`):**
   - **Lemma 19** (`char` and `mod` forms) and repaired **Algorithm 3** (`alg3`: `α > |N(c)|`,
     `α ≥ 1`, `foundAny`, and positive-literal pre-filtering) proving **Theorem 22**.
-/

namespace PNP.MakinoOno12

open PNP.BussK14

/-- Coverage-flag helper: `!(found && L.all cov) = true` iff `found = true` implies some `j ∈ L`
has `cov j = false`. -/
theorem not_found_all_iff {α : Type _} (L : List α) (found : Bool) (cov : α → Bool) :
    (!(found && L.all cov)) = true ↔ (found = true → ∃ j ∈ L, cov j = false) := by
  cases found
  · simp
  · simp only [Bool.true_and, Bool.not_eq_true', forall_const]
    constructor
    · intro hf
      by_cases hex : ∃ j ∈ L, cov j = false
      · exact hex
      · exfalso
        have hall : L.all cov = true := List.all_eq_true.mpr fun j hj => by
          cases hc : cov j; exact absurd ⟨j, hj, hc⟩ hex; rfl
        rw [hall] at hf; contradiction
    · rintro ⟨j, hj, hcj⟩
      cases hall : L.all cov
      · rfl
      · have := List.all_eq_true.mp hall j hj; rw [hcj] at this; contradiction

private theorem flipSet_filter_neg_eq_true {n : Nat} (v : BoolVec n) (L : List (Fin n))
    {i : Fin n} (hi : i ∈ L) : flipSet v (L.filter (fun k => !v k)) i = true := by
  dsimp only [flipSet]
  cases hvi : v i
  · rw [contains_true_iff_mem.mpr (List.mem_filter.mpr ⟨hi, by simp [hvi]⟩)]; rfl
  · have hnf : (L.filter (fun k => !v k)).contains i = false := by
      cases hc : (L.filter (fun k => !v k)).contains i; rfl
      have := (List.mem_filter.mp (contains_true_iff_mem.mp hc)).2; rw [hvi] at this; contradiction
    rw [hnf]; rfl

private theorem vecAnd_allOnes_left {n : Nat} (v : BoolVec n) : vecAnd (allOnes n) v = v :=
  funext fun i => by simp [vecAnd, allOnes]

private theorem complSublist_sublist {n : Nat} (L D : List (Fin n)) :
    (complSublist L D).Sublist L := List.filter_sublist

private theorem sum_map_sublistsAtMost_eq {α₁ α₂ : Type _} (L₁ : List α₁) (L₂ : List α₂)
    (k : Nat) (f : Nat → Nat) (hlen : L₁.length = L₂.length) :
    ((sublistsAtMost L₁ k).map (fun D => f D.length)).sum =
    ((sublistsAtMost L₂ k).map (fun D => f D.length)).sum := by
  induction L₁ generalizing L₂ k f with
  | nil => cases L₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [sublistsAtMost, List.map_append, List.sum_append, List.map_map]
        have hlen' : as.length = bs.length := by simp at hlen; exact hlen
        have hc1 : (sublistsAtMost as k').map ((fun D : List α₁ => f D.length) ∘ (a :: ·)) =
            (sublistsAtMost as k').map (fun D => f (D.length + 1)) := List.map_congr_left fun _ _ => rfl
        have hc2 : (sublistsAtMost bs k').map ((fun D : List α₂ => f D.length) ∘ (b :: ·)) =
            (sublistsAtMost bs k').map (fun D => f (D.length + 1)) := List.map_congr_left fun _ _ => rfl
        rw [hc1, hc2, ih bs (k' + 1) f hlen', ih bs k' (fun m => f (m + 1)) hlen']

private theorem exists_sublist_of_len_superset {α : Type _} [DecidableEq α] (L : List α)
    (hL : L.Nodup) (p : α → Bool) (k : Nat) (hle : L.countP p ≤ k) (hkl : k ≤ L.length) :
    ∃ D : List α, D.Sublist L ∧ D.length = k ∧ ∀ x ∈ L, p x = true → x ∈ D := by
  let F := L.filter p
  let pad := (L.filter (fun i => !p i)).take (k - F.length)
  have hFlen : F.length = L.countP p := by dsimp only [F]; rw [← List.countP_eq_length_filter]
  have hcomp := countP_add_compl p L
  have hpad : pad.length = k - F.length := by
    dsimp only [pad, F]; rw [List.length_take, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; omega
  let D := L.filter (fun i => F.contains i || pad.contains i)
  have hFP_nd : (F ++ pad).Nodup := List.nodup_append.mpr
    ⟨hL.filter _, (hL.filter _).sublist (List.take_sublist _ _), fun a ha b hb heq => by
      have h1 := (List.mem_filter.mp ha).2
      have h2 := (List.mem_filter.mp (List.mem_of_mem_take (heq ▸ hb))).2
      rw [h1] at h2; contradiction⟩
  have ha := nodup_length_le_of_subset (hL.filter _) (l₂ := F ++ pad) fun i hi => by
    rcases Bool.or_eq_true _ _ |>.mp (List.mem_filter.mp hi).2 with h1 | h2
    · exact List.mem_append_left _ (contains_true_iff_mem.mp h1)
    · exact List.mem_append_right _ (contains_true_iff_mem.mp h2)
  have hb := nodup_length_le_of_subset hFP_nd (l₂ := D) fun i hi => by
    rcases List.mem_append.mp hi with h1 | h2
    · exact List.mem_filter.mpr ⟨(List.mem_filter.mp h1).1,
        by rw [contains_true_iff_mem.mpr h1]; rfl⟩
    · exact List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_of_mem_take h2)).1,
        by rw [contains_true_iff_mem.mpr h2, Bool.or_true]⟩
  rw [List.length_append] at ha hb; dsimp only [D] at ha hb ⊢
  refine ⟨D, List.filter_sublist, by dsimp only [D]; omega, fun x hx hpx => ?_⟩
  have hxF : x ∈ F := List.mem_filter.mpr ⟨hx, hpx⟩
  exact List.mem_filter.mpr ⟨hx, by rw [contains_true_iff_mem.mpr hxF]; rfl⟩

/-! ## Section 1: Repaired Algorithm 2 (`Theorem 12`) and Polynomial Trace Verifier -/

/-- Outcome of checking one candidate vector `v ∈ N_α(v^*)` in **Algorithm 2**. -/
inductive Alg2Outcome (n : Nat) where | ok | yes | extend (J : List (Fin n))
  deriving DecidableEq, Repr

/-- Single vector test in **Algorithm 2** with the empty-superset early-`Yes` repair
(`S_v = ∅ → yes`). -/
def alg2CheckVec {n : Nat} (C : List (BoolVec n)) (c : HClause n) (N : List (Fin n))
    (v : BoolVec n) : Alg2Outcome n :=
  let Sv := C.filter (fun w => vecLeb v w)
  if Sv.isEmpty then .yes
  else
    let u := vecAndList Sv
    let J := (List.finRange n).filter (fun j => u j && !v j)
    if J.isEmpty then .ok
    else if J.any (fun j => N.contains j || c.pos.contains j) then .yes
    else .extend J

private theorem alg2_flip_on_v {n : Nat} {N : List (Fin n)} {v x : BoolVec n}
    (hxn : ∀ i ∈ N, x i = true) (extra : List (Fin n)) (hext_nd : extra.Nodup)
    (hext_v : ∀ i ∈ extra, v i = false) :
    let fl := extra ++ (List.finRange n).filter (fun i => v i && !x i)
    fl.Nodup ∧ fl.length ≤ extra.length + countFin (fun i => v i && !N.contains i) ∧
    vecLe v (flipSet x fl) ∧ (∀ j, j ∉ extra → x j = false → v j = false → flipSet x fl j = false) := by
  let core := (List.finRange n).filter (fun i => v i && !x i)
  have hnd : (extra ++ core).Nodup := List.nodup_append.mpr
    ⟨hext_nd, (List.nodup_finRange n).filter _, fun a ha b hb heq => by
      have h := (List.mem_filter.mp (heq ▸ hb)).2; rw [hext_v a ha] at h; contradiction⟩
  have hlen : core.length ≤ countFin (fun i => v i && !N.contains i) := by
    dsimp only [core, countFin]; rw [← List.countP_eq_length_filter]
    exact countP_mono (fun i hi => by
      obtain ⟨hvi, hxi⟩ := Bool.and_eq_true _ _ |>.mp hi
      cases hc : N.contains i
      · rw [hvi]; rfl
      · rw [hxn i (contains_true_iff_mem.mp hc)] at hxi; contradiction) _
  refine ⟨hnd, by dsimp only [core] at hlen; rw [List.length_append]; omega, fun i hvi => ?_, fun j hjx hxj hvj => ?_⟩
  · dsimp only [flipSet]
    cases hxi : x i
    · rw [contains_true_iff_mem.mpr (List.mem_append_right _
        (List.mem_filter.mpr ⟨List.mem_finRange i, by rw [hvi, hxi]; rfl⟩))]; rfl
    · have hnf : (extra ++ core).contains i = false := by
        cases hc : (extra ++ core).contains i; rfl
        rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hm | hm
        · rw [hext_v i hm] at hvi; contradiction
        · have := (List.mem_filter.mp hm).2; rw [hxi] at this; simp at this
      rw [hnf]; rfl
  · have hnf : (extra ++ core).contains j = false := by
      cases hc : (extra ++ core).contains j; rfl
      rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hm | hm
      · exact absurd hm hjx
      · have := (List.mem_filter.mp hm).2; rw [hvj] at this; contradiction
    dsimp only [flipSet]; rw [hnf, hxj]; rfl

/-- Soundness of all three branches of `alg2CheckVec` for `d_H(v, N.contains) ≤ α`. -/
theorem alg2CheckVec_spec {n : Nat} {C : List (BoolVec n)} {c : HClause n} {N : List (Fin n)}
    {α : Nat} {v : BoolVec n} (hdist : hammingDist v (fun i => N.contains i) ≤ α) :
    match alg2CheckVec C c N v with
    | .ok => clAndList C v
    | .yes => entailsClause (interior α (clAndList C)) ⟨c.pos, N⟩
    | .extend J =>
      J ≠ [] ∧ J.Nodup ∧ (∀ j ∈ J, j ∉ N ∧ j ∉ c.pos) ∧
      (entailsClause (interior α (clAndList C)) ⟨c.pos, N⟩ ↔
        entailsClause (interior α (clAndList C)) ⟨c.pos, J ++ N⟩) := by
  dsimp only [alg2CheckVec]
  let Sv := C.filter (fun w => vecLeb v w)
  have hcl_imp : ∀ x, clAndList C x → vecLe v x → vecLe (vecAndList Sv) x := by
    rintro x ⟨L, _, hLC, rfl⟩ hle i hi
    refine vecAndList_eval_true_iff.mpr fun w hw => vecAndList_eval_true_iff.mp hi w
      (List.mem_filter.mpr ⟨hLC w hw, vecLeb_eq_true_iff.mpr (vecLe_trans hle (vecAndList_le_of_mem hw))⟩)
  have hbound : countFin (fun i => v i && !N.contains i) ≤ α :=
    Nat.le_trans (countFin_mono fun i hi => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hi
      have h2f : N.contains i = false := by cases h : N.contains i; rfl; rw [h] at h2; contradiction
      dsimp only; rw [h1, h2f]; rfl) hdist
  have hon_to_int : ∀ x, interior α (clAndList C) x → (⟨c.pos, N⟩ : HClause n).eval x = false →
      ∃ w, clAndList C w ∧ vecLe v w ∧ (∀ j, x j = false → v j = false → w j = false) := by
    intro x hx hxf
    obtain ⟨hnd, hlen, hvw, hpres⟩ :=
      alg2_flip_on_v (N := N) (HClause.eval_eq_false_iff.mp hxf).2 [] List.nodup_nil
        (fun _ h => absurd h List.not_mem_nil)
    exact ⟨_, hx _ (by rw [hammingDist_flipSet x hnd]; rw [List.length_nil, Nat.zero_add] at hlen; omega), hvw,
      fun j hxj hvj => hpres j List.not_mem_nil hxj hvj⟩
  cases hSv : Sv.isEmpty
  · rw [ite_false_of Bool.false_ne_true]
    let u := vecAndList Sv
    let J := (List.finRange n).filter (fun j => u j && !v j)
    cases hJ : J.isEmpty
    · rw [ite_false_of Bool.false_ne_true]
      by_cases hany : J.any (fun j => N.contains j || c.pos.contains j) = true
      · rw [ite_true_of hany]
        obtain ⟨j, hjJ, hjNP⟩ := List.any_eq_true.mp hany
        obtain ⟨huj, hvj_n⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hjJ).2
        have hvj : v j = false := by cases h : v j; rfl; rw [h] at hvj_n; contradiction
        intro x hx; dsimp only [modOfClause]
        cases hxf : (⟨c.pos, N⟩ : HClause n).eval x
        · exfalso; obtain ⟨hxp, hxn⟩ := HClause.eval_eq_false_iff.mp hxf
          rcases Bool.or_eq_true _ _ |>.mp hjNP with hjN | hjP
          · have hstrict : countFin (fun i => v i && !N.contains i) + 1 ≤ α := by
              have hsub : ((List.finRange n).filter (fun i => v i && !N.contains i)).length <
                  ((List.finRange n).filter (fun i => v i != N.contains i)).length :=
                nodup_length_lt_of_ssubset ((List.nodup_finRange n).filter _)
                  (fun i hi => by
                    obtain ⟨hvi, hni⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hi).2
                    have hnf : N.contains i = false := by cases h : N.contains i; rfl; rw [h] at hni; contradiction
                    exact List.mem_filter.mpr ⟨List.mem_finRange i, by rw [hvi, hnf]; rfl⟩)
                  (List.mem_filter.mpr ⟨List.mem_finRange j, by rw [hvj, hjN]; rfl⟩)
                  (fun hm => by have := (List.mem_filter.mp hm).2; rw [hvj] at this; contradiction)
              dsimp only [countFin, hammingDist] at hdist ⊢
              rw [List.countP_eq_length_filter] at hdist ⊢; omega
            obtain ⟨hnd, hlen, hvw, _⟩ := alg2_flip_on_v (N := N) hxn [j]
              (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun i hi => by simp at hi; exact hi ▸ hvj)
            have hwM : clAndList C _ :=
              hx _ (by rw [hammingDist_flipSet x hnd]; rw [List.length_singleton] at hlen; omega)
            have hwj := hcl_imp _ hwM hvw j huj
            dsimp only [flipSet] at hwj
            rw [contains_true_iff_mem.mpr (List.mem_append_left _ (List.mem_cons_self ..)),
              hxn j (contains_true_iff_mem.mp hjN)] at hwj
            simp at hwj
          · obtain ⟨w, hwM, hvw, hxj_w⟩ := hon_to_int x hx hxf
            have := hcl_imp w hwM hvw j huj
            rw [hxj_w j (hxp j (contains_true_iff_mem.mp hjP)) hvj] at this; contradiction
        · rfl
      · rw [ite_false_of hany]
        have hJdisj : ∀ j ∈ J, j ∉ N ∧ j ∉ c.pos := fun j hj => by
          have hbf : (N.contains j || c.pos.contains j) = false := by
            cases hb : (N.contains j || c.pos.contains j); rfl
            exact absurd (List.any_eq_true.mpr ⟨j, hj, hb⟩) hany
          exact ⟨fun h => by rw [contains_true_iff_mem.mpr h] at hbf; simp at hbf,
                 fun h => by rw [contains_true_iff_mem.mpr h] at hbf; simp at hbf⟩
        refine ⟨List.isEmpty_eq_false_iff.mp hJ, (List.nodup_finRange n).filter _, hJdisj,
          ⟨fun hent x hx => ?_, fun hent x hx => ?_⟩⟩
        · rcases HClause.eval_eq_true_iff.mp (hent x hx) with ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
          · exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hxi⟩)
          · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, List.mem_append_right _ hi, hxi⟩)
        · dsimp only [modOfClause]
          cases hxf : (⟨c.pos, N⟩ : HClause n).eval x
          · exfalso; obtain ⟨hxp, hxn⟩ := HClause.eval_eq_false_iff.mp hxf
            rcases HClause.eval_eq_true_iff.mp (hent x hx) with ⟨i, hip, hxi⟩ | ⟨i, hin, hxi⟩
            · rw [hxp i hip] at hxi; contradiction
            · rcases List.mem_append.mp hin with hiJ | hiN
              · obtain ⟨w, hwM, hvw, hxi_w⟩ := hon_to_int x hx hxf
                obtain ⟨hui, hvi_n⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hiJ).2
                have hvi : v i = false := by cases h : v i; rfl; rw [h] at hvi_n; contradiction
                have := hcl_imp w hwM hvw i hui; rw [hxi_w i hxi hvi] at this; contradiction
              · rw [hxn i hiN] at hxi; contradiction
          · rfl
    · rw [ite_true_of rfl]
      have hJnil : J = [] := List.isEmpty_iff.mp hJ
      have hu_eq : u = v := vecLe_antisymm
        (fun i hui => by
          cases hvi : v i
          · exfalso
            have hiJ : i ∈ J := List.mem_filter.mpr ⟨List.mem_finRange i, by rw [hui, hvi]; rfl⟩
            rw [hJnil] at hiJ; exact List.not_mem_nil hiJ
          · rfl)
        (vecLe_vecAndList_iff.mpr fun w hw => vecLeb_eq_true_iff.mp (List.mem_filter.mp hw).2)
      exact ⟨Sv, List.isEmpty_eq_false_iff.mp hSv, fun w hw => (List.mem_filter.mp hw).1, hu_eq⟩
  · rw [ite_true_of rfl]
    have hSvnil : Sv = [] := List.isEmpty_iff.mp hSv
    intro x hx; dsimp only [modOfClause]
    cases hxf : (⟨c.pos, N⟩ : HClause n).eval x
    · exfalso; obtain ⟨_, ⟨L, hLne, hLC, rfl⟩, hvw, _⟩ := hon_to_int x hx hxf
      cases L with
      | nil => exact absurd rfl hLne
      | cons a _ =>
        have haSv : a ∈ Sv := List.mem_filter.mpr ⟨hLC a (List.mem_cons_self ..),
          vecLeb_eq_true_iff.mpr (vecLe_trans hvw (vecAndList_le_of_mem (List.mem_cons_self ..)))⟩
        rw [hSvnil] at haSv; exact List.not_mem_nil haSv
    · rfl

/-- Scan a Hamming ball list in **Algorithm 2** until finding a `.yes` or `.extend` vector. -/
def alg2ScanBall {n : Nat} (C : List (BoolVec n)) (c : HClause n) (N : List (Fin n)) :
    List (BoolVec n) → Option (BoolVec n × Alg2Outcome n) × Nat
  | [] => (none, 0)
  | v :: vs =>
    let step := n * C.length + 2 * n + 2
    match alg2CheckVec C c N v with
    | .ok => let (res, st) := alg2ScanBall C c N vs; (res, step + st)
    | out => (some (v, out), step)

/-- Outer loop of **Algorithm 2** returning `(entailed, witnessTrace, steps)`. -/
def alg2Loop {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) :
    Nat → List (Fin n) → Bool × List (BoolVec n) × Nat
  | 0, _ => (false, [], 0)
  | fuel + 1, N =>
    let vStar : BoolVec n := fun i => N.contains i
    match alg2ScanBall C c N (hammingBallList n α vStar) with
    | (none, st) => (false, [], st + 1)
    | (some (v, .yes), st) => (true, [v], st + 1)
    | (some (v, .extend J), st) =>
      let (ans, tr, st') := alg2Loop C c α fuel (J ++ N)
      (ans, v :: tr, st + 1 + st')
    | (some (_, .ok), st) => (false, [], st + 1)

/-- Repaired **Algorithm 2 (`Deduction-Interior-from-Charset`)** with empty-superset early-`Yes`. -/
def alg2 {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) :
    Bool × List (BoolVec n) × Nat :=
  alg2Loop C c α (n + 1) c.neg

/-- Polynomial-time verifier for **Algorithm 2** inconsistency/entailment traces (`≤ n + 1` vectors). -/
def alg2VerifyLoop {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) :
    List (BoolVec n) → List (Fin n) → Bool × Nat
  | [], _ => (false, 1)
  | v :: vs, N =>
    let vStar : BoolVec n := fun i => N.contains i
    let step := n * C.length + 3 * n + 2
    if hammingDist v vStar ≤ α then
      match alg2CheckVec C c N v with
      | .yes => (true, step)
      | .extend J => let (ok, st) := alg2VerifyLoop C c α vs (J ++ N); (ok, step + st)
      | .ok => (false, step)
    else (false, step)

/-- Top-level polynomial-time trace verifier for `σ_{-α}(clAndList C) ⊨ c`. -/
def alg2Verify {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat)
    (tr : List (BoolVec n)) : Bool × Nat :=
  alg2VerifyLoop C c α tr c.neg

private theorem alg2ScanBall_spec {n : Nat} (C : List (BoolVec n)) (c : HClause n) (N : List (Fin n))
    (ball : List (BoolVec n)) :
    let res := alg2ScanBall C c N ball
    res.2 ≤ ball.length * (n * C.length + 2 * n + 2) ∧
    (res.1 = none → ∀ v ∈ ball, alg2CheckVec C c N v = .ok) ∧
    (∀ v out, res.1 = some (v, out) → v ∈ ball ∧ alg2CheckVec C c N v = out ∧ out ≠ .ok) := by
  induction ball with
  | nil => exact ⟨by simp [alg2ScanBall], fun _ _ h => absurd h List.not_mem_nil,
      fun _ _ h => by simp [alg2ScanBall] at h⟩
  | cons v vs ih =>
    dsimp only [alg2ScanBall]
    cases hout : alg2CheckVec C c N v with
    | ok =>
      rcases hr : alg2ScanBall C c N vs with ⟨opt, st⟩
      rw [hr] at ih; dsimp only at ih ⊢
      refine ⟨by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; have := ih.1; omega,
        fun hn w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hout; exact ih.2.1 hn w hw',
        fun w out hs => by
          obtain ⟨hw, heq, hne⟩ := ih.2.2 w out hs; exact ⟨List.mem_cons_of_mem _ hw, heq, hne⟩⟩
    | yes =>
      exact ⟨by dsimp only; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, fun h => by contradiction,
        fun w out hs => by cases hs; exact ⟨List.mem_cons_self .., hout, fun h => by cases h⟩⟩
    | extend J =>
      exact ⟨by dsimp only; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, fun h => by contradiction,
        fun w out hs => by cases hs; exact ⟨List.mem_cons_self .., hout, fun h => by cases h⟩⟩

/-- **Theorem 12**: repaired **Algorithm 2** decides `σ_{-α}(clAndList C) ⊨ c` in
`O((n + 1)^{α+2} (|C| + 1))` steps and produces a verified trace of length `≤ n + 1` whenever
entailment holds. -/
theorem theorem12_alg2 {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF) (α : Nat) :
    let res := alg2 C c α
    (res.1 = true ↔ entailsClause (interior α (clAndList C)) c) ∧
    (res.1 = true → res.2.1.length ≤ n + 1 ∧ (alg2Verify C c α res.2.1).1 = true) ∧
    res.2.2 ≤ (n + 1) * (chooseSum n α * (n * C.length + 2 * n + 2) + 1) := by
  suffices hloop : ∀ (fuel : Nat) (N : List (Fin n)),
      N.Nodup → (∀ i ∈ c.pos, i ∉ N) → n - N.length < fuel →
      let res := alg2Loop C c α fuel N
      (res.1 = true ↔ entailsClause (interior α (clAndList C)) ⟨c.pos, N⟩) ∧
      (res.1 = true → res.2.1.length ≤ fuel ∧ (alg2VerifyLoop C c α res.2.1 N).1 = true) ∧
      res.2.2 ≤ fuel * (chooseSum n α * (n * C.length + 2 * n + 2) + 1) by
    simpa [alg2, alg2Verify] using hloop (n + 1) c.neg hcwf.2.1 hcwf.2.2 (by omega)
  intro fuel; induction fuel with
  | zero => intro _ _ _ hf; omega
  | succ f ih =>
    intro N hNnd hdisj hfuel
    let vStar : BoolVec n := fun i => N.contains i
    let ball := hammingBallList n α vStar
    have hscan := alg2ScanBall_spec C c N ball
    dsimp only [alg2Loop]
    rcases hsr : alg2ScanBall C c N ball with ⟨opt, st⟩
    rw [hsr] at hscan; dsimp only at hscan
    have hst : st ≤ chooseSum n α * (n * C.length + 2 * n + 2) := by
      have := hscan.1; dsimp only [ball] at this; rw [hammingBallList_length] at this; exact this
    cases opt with
    | none =>
      have hv_int : interior α (clAndList C) vStar := fun v hdv => by
        have hok := hscan.2.1 rfl v (mem_hammingBallList_iff.mpr hdv)
        have hsp := alg2CheckVec_spec (C := C) (c := c) (N := N) (α := α) (by rw [hammingDist_comm]; exact hdv)
        rw [hok] at hsp; exact hsp
      have hcf := HClause.eval_minFalsifying (c := ⟨c.pos, N⟩) hdisj
      exact ⟨⟨fun h => by contradiction, fun hent => by
          have ht : (⟨c.pos, N⟩ : HClause n).eval (⟨c.pos, N⟩ : HClause n).minFalsifying = true := hent vStar hv_int
          rw [hcf] at ht; contradiction⟩,
        fun h => by contradiction, by dsimp only; rw [Nat.succ_mul]; omega⟩
    | some p =>
      rcases p with ⟨v, out⟩
      obtain ⟨hvball, hvout, hne_ok⟩ := hscan.2.2 v out rfl
      have hdv : hammingDist v vStar ≤ α := by rw [hammingDist_comm]; exact mem_hammingBallList_iff.mp hvball
      have hsp := alg2CheckVec_spec (C := C) (c := c) (N := N) (α := α) hdv
      cases out with
      | ok => exact absurd rfl hne_ok
      | yes =>
        rw [hvout] at hsp
        refine ⟨⟨fun _ => hsp, fun _ => rfl⟩, fun _ => ⟨by simp, ?_⟩, by dsimp only; rw [Nat.succ_mul]; omega⟩
        dsimp only [alg2VerifyLoop]; rw [ite_true_of hdv, hvout]
      | extend J =>
        rw [hvout] at hsp; obtain ⟨hJne, hJnd, hJdisj, hequiv⟩ := hsp
        have hJNnd : (J ++ N).Nodup :=
          List.nodup_append.mpr ⟨hJnd, hNnd, fun a ha b hb heq => (hJdisj a ha).1 (heq ▸ hb)⟩
        have hJNdisj : ∀ i ∈ c.pos, i ∉ J ++ N := fun i hi hm =>
          (List.mem_append.mp hm).elim (fun h1 => (hJdisj i h1).2 hi) (hdisj i hi)
        have hNlt : N.length < (J ++ N).length := by
          rw [List.length_append]; cases J with | nil => exact absurd rfl hJne | cons _ _ => simp
        have hJNle : (J ++ N).length ≤ n := by
          simpa using nodup_length_le_of_subset hJNnd (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
        have hrec := ih (J ++ N) hJNnd hJNdisj (by omega); dsimp only
        rcases hlr : alg2Loop C c α f (J ++ N) with ⟨ans, tr, st'⟩
        rw [hlr] at hrec; dsimp only at hrec ⊢
        refine ⟨hrec.1.trans hequiv.symm, fun hans => ?_, by have := hrec.2.2; rw [Nat.succ_mul]; omega⟩
        obtain ⟨hlen, hver⟩ := hrec.2.1 hans; refine ⟨by rw [List.length_cons]; omega, ?_⟩
        dsimp only [alg2VerifyLoop]; rw [ite_true_of hdv, hvout]; dsimp only
        rcases hv : alg2VerifyLoop C c α tr (J ++ N) with ⟨ok, _⟩; rw [hv] at hver; exact hver

/-- Soundness, completeness, and polynomial step bound of `alg2Verify` (used for **Theorem 13**
and **Corollary 14**). -/
theorem alg2Verify_spec {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF) (α : Nat) :
    ((∃ tr : List (BoolVec n), tr.length ≤ n + 1 ∧ (alg2Verify C c α tr).1 = true) ↔
      entailsClause (interior α (clAndList C)) c) ∧
    ∀ tr : List (BoolVec n),
      (alg2Verify C c α tr).2 ≤ tr.length * (n * C.length + 3 * n + 2) + 1 := by
  have hloop : ∀ (tr : List (BoolVec n)) (N : List (Fin n)),
      ((alg2VerifyLoop C c α tr N).1 = true → entailsClause (interior α (clAndList C)) ⟨c.pos, N⟩) ∧
      (alg2VerifyLoop C c α tr N).2 ≤ tr.length * (n * C.length + 3 * n + 2) + 1 := by
    intro tr; induction tr with
    | nil => intro N; exact ⟨fun h => by simp [alg2VerifyLoop] at h, by simp [alg2VerifyLoop]⟩
    | cons v vs ih =>
      intro N; dsimp only [alg2VerifyLoop]
      by_cases hd : hammingDist v (fun i => N.contains i) ≤ α
      · rw [ite_true_of hd]
        have hsp := alg2CheckVec_spec (C := C) (c := c) (N := N) (α := α) hd
        cases hout : alg2CheckVec C c N v with
        | ok => exact ⟨fun h => by contradiction,
            by dsimp only; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
        | yes => rw [hout] at hsp; exact ⟨fun _ => hsp,
            by dsimp only; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
        | extend J =>
          rw [hout] at hsp; obtain ⟨_, _, _, hequiv⟩ := hsp; have hrec := ih (J ++ N); dsimp only
          rcases hv : alg2VerifyLoop C c α vs (J ++ N) with ⟨ok, st⟩; rw [hv] at hrec; dsimp only at hrec ⊢
          exact ⟨fun ht => hequiv.mpr (hrec.1 ht),
            by have := hrec.2; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
      · rw [ite_false_of hd]
        exact ⟨fun h => by contradiction,
          by dsimp only; rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
  refine ⟨⟨fun ⟨tr, _, ht⟩ => (hloop tr c.neg).1 ht, fun hent => ?_⟩,
    fun tr => by simpa [alg2Verify] using (hloop tr c.neg).2⟩
  have h12 := theorem12_alg2 C hcwf α; obtain ⟨hlen, hver⟩ := h12.2.1 (h12.1.mpr hent)
  exact ⟨(alg2 C c α).2.1, hlen, hver⟩

/-! ## Section 2: Repaired Lemma 16 and Dual-Branch Clocked Theorem 17 -/

/-- **Repaired Lemma 16** (subtraction-free in `ℕ`): for any model set `M`, well-formed clause `c`,
and `α : Nat`, `σ_α(M) ⊨ c` iff every sublist `S ⊆ P(c)` with `|S| + α ≥ |P(c)|` satisfies
`|OFF(w) ∩ N(c)| + |P(c)| ≥ α + |S| + 1` for all `w ∈ M` with `OFF(w) ∩ P(c) = S`. -/
theorem lemma16_repaired {n : Nat} {M : ModelSet n} {c : HClause n} (hcwf : c.WF) (α : Nat) :
    entailsClause (exterior α M) c ↔
      ∀ S : List (Fin n), S.Sublist c.pos → c.pos.length ≤ S.length + α →
        ∀ w, M w → (∀ i ∈ c.pos, w i = false ↔ i ∈ S) →
          α + S.length + 1 ≤ c.neg.countP (fun i => !w i) + c.pos.length := by
  rw [exterior_entailsClause_iff hcwf]
  have hS_cnt : ∀ (w : BoolVec n) (S : List (Fin n)), S.Sublist c.pos →
      (∀ i ∈ c.pos, w i = false ↔ i ∈ S) → S.length = c.pos.countP (fun i => !w i) := by
    intro w S hsub hiff; rw [List.countP_eq_length_filter]
    have ha := nodup_length_le_of_subset (hcwf.1.sublist hsub) (l₂ := c.pos.filter (fun i => !w i))
      (fun i hi => List.mem_filter.mpr ⟨hsub.subset hi, by rw [(hiff i (hsub.subset hi)).mpr hi]; rfl⟩)
    have hb := nodup_length_le_of_subset (hcwf.1.filter (p := fun i => !w i)) (l₂ := S) fun i hi => by
      obtain ⟨hip, hwi⟩ := List.mem_filter.mp hi
      exact (hiff i hip).mp (by cases h : w i; rfl; rw [h] at hwi; contradiction)
    omega
  refine ⟨fun hent S hsub _ w hw hiff => ?_, fun hall w hw => ?_⟩
  · have hlt := hent w hw; dsimp only [countTrueLits] at hlt
    have hcomp := countP_add_compl (fun i => w i) c.pos; have hS := hS_cnt w S hsub hiff; omega
  · let S := c.pos.filter (fun i => !w i); have hcomp := countP_add_compl (fun i => w i) c.pos
    have hSlen : S.length = c.pos.countP (fun i => !w i) := by dsimp only [S]; rw [List.countP_eq_length_filter]
    dsimp only [countTrueLits]
    by_cases hbig : α < c.pos.countP (fun i => w i); · omega
    · have hiff : ∀ i ∈ c.pos, w i = false ↔ i ∈ S := fun i hi => by
        dsimp only [S]; rw [List.mem_filter]
        exact ⟨fun hf => ⟨hi, by simp [hf]⟩, fun ⟨_, h⟩ => by cases hw' : w i; rfl; simp [hw'] at h⟩
      have hge := hall S List.filter_sublist (by omega) w hw hiff; omega

/-- Branch A of **Theorem 17** (`Lemma 10` over `char(Σ)` with empty-superset guard). -/
def algExtCharsetALoop {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) :
    List (List (Fin n)) → Bool × Nat
  | [] => (true, 0)
  | D :: Ds =>
    let S := complSublist c.neg D
    let Sc := C.filter (fun w => S.all (fun i => w i))
    let step := (n + 1) * (C.length + 1) + 2
    if Sc.isEmpty then let (ok, st) := algExtCharsetALoop C c α Ds; (ok, step + st)
    else if α + S.length + 1 ≤ c.pos.countP (fun j => vecAndList Sc j) + c.neg.length then
      let (ok, st) := algExtCharsetALoop C c α Ds; (ok, step + st)
    else (false, step)

/-- Branch A top-level wrapper (`O(chooseSum |N(c)| α · n · |C|)`). -/
def algExtCharsetA {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) : Bool × Nat :=
  algExtCharsetALoop C c α (sublistsAtMost c.neg α)

/-- Branch B tuple enumerator over `S ⊆ P(c)` (`S ≠ []`): enumerates all `|S|`-tuples from `CS`
with `w_i i = false`, maintaining the running meet `acc`. -/
def algExtCharsetBTuples {n : Nat} (c : HClause n) (α sLen : Nat) (CS : List (BoolVec n)) :
    List (Fin n) → BoolVec n → Bool × Nat
  | [], acc => (decide (α + sLen + 1 ≤ c.neg.countP (fun i => !acc i) + c.pos.length), n + 1)
  | i :: is, acc =>
    CS.foldr (fun w rest =>
      if !w i then
        let (ok1, st1) := algExtCharsetBTuples c α sLen CS is (vecAnd acc w)
        if ok1 then (rest.1, n + 1 + st1 + rest.2) else (false, n + 1 + st1)
      else (rest.1, 1 + rest.2)) (true, 1)

/-- Single-`D` check in Branch B of **Theorem 17** (`S = []` linear scan vs. `S ≠ []` tuple meet). -/
def algExtCharsetBStep {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat)
    (D : List (Fin n)) : Bool × Nat :=
  let S := complSublist c.pos D
  let CS := C.filter (fun w => c.pos.all (fun i => w i || S.contains i))
  match S with
  | [] => (CS.all (fun w => decide (α + 1 ≤ c.neg.countP (fun i => !w i) + c.pos.length)),
      (n + 1) * (C.length + 1) + 1)
  | _ :: _ => algExtCharsetBTuples c α S.length CS S (allOnes n)

/-- Branch B of **Theorem 17** (`Lemma 16` over `char(Σ)`, with explicit `S = []` scan). -/
def algExtCharsetBLoop {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) :
    List (List (Fin n)) → Bool × Nat
  | [] => (true, 0)
  | D :: Ds =>
    let st0 := (n + 1) * (C.length + 1) + 1
    let (ok, st1) := algExtCharsetBStep C c α D
    if ok then let (ok2, st2) := algExtCharsetBLoop C c α Ds; (ok2, st0 + st1 + st2)
    else (false, st0 + st1)

/-- Branch B top-level wrapper (`O((n + 1) ∑_{D} (|C| + 1)^{max 1 (|P(c)| - |D|)})`). -/
def algExtCharsetB {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) : Bool × Nat :=
  algExtCharsetBLoop C c α (sublistsAtMost c.pos α)

/-- Explicit work bound for Branch A of **Theorem 17**. -/
def boundExtCharsetA (n cLen negLen α : Nat) : Nat :=
  chooseSum negLen α * ((n + 1) * (cLen + 1) + 2)

/-- Explicit work bound for Branch B of **Theorem 17** (`|C|^{max 1 |S|}` per `S ⊆ P(c)`). -/
def boundExtCharsetB (n cLen posLen α : Nat) : Nat :=
  ((sublistsAtMost (List.range posLen) α).map (fun D =>
    (n + 1) * (cLen + 1) + 1 +
    (n + 2) * ((cLen + 1) ^ (max 1 (posLen - D.length)) + 1) * (posLen + 1))).sum

/-- Dual-branch **Theorem 17** algorithm choosing the cheaper of Branch A and Branch B. -/
def algExtCharset {n : Nat} (C : List (BoolVec n)) (c : HClause n) (α : Nat) : Bool × Nat :=
  if boundExtCharsetA n C.length c.neg.length α ≤ boundExtCharsetB n C.length c.pos.length α then
    algExtCharsetA C c α
  else
    algExtCharsetB C c α

/-- Correctness and step bound of Branch A (`algExtCharsetA`). -/
theorem algExtCharsetA_spec {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF)
    (α : Nat) :
    ((algExtCharsetA C c α).1 = true ↔ entailsClause (exterior α (clAndList C)) c) ∧
    (algExtCharsetA C c α).2 ≤ boundExtCharsetA n C.length c.neg.length α := by
  have hloop : ∀ (Ds : List (List (Fin n))),
      ((algExtCharsetALoop C c α Ds).1 = true ↔
        ∀ D ∈ Ds,
          let S := complSublist c.neg D
          let Sc := C.filter (fun w => S.all (fun i => w i))
          Sc = [] ∨ α + S.length + 1 ≤ c.pos.countP (fun j => vecAndList Sc j) + c.neg.length) ∧
      (algExtCharsetALoop C c α Ds).2 ≤ Ds.length * ((n + 1) * (C.length + 1) + 2) := by
    intro Ds; induction Ds with
    | nil => exact ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩, by simp [algExtCharsetALoop]⟩
    | cons D Ds ih =>
      dsimp only [algExtCharsetALoop]
      let S := complSublist c.neg D
      let Sc := C.filter (fun w => S.all (fun i => w i))
      rcases hr : algExtCharsetALoop C c α Ds with ⟨ok, st⟩
      rw [hr] at ih; dsimp only at ih
      cases hSc : Sc.isEmpty
      · rw [ite_false_of Bool.false_ne_true]
        by_cases hok : α + S.length + 1 ≤ c.pos.countP (fun j => vecAndList Sc j) + c.neg.length
        · rw [ite_true_of hok]; dsimp only
          exact ⟨⟨fun h E hE => by
              rcases List.mem_cons.mp hE with rfl | hE'; exact Or.inr hok; exact ih.1.mp h E hE',
            fun hall => ih.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩,
            by rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; have := ih.2; omega⟩
        · rw [ite_false_of hok]; dsimp only
          exact ⟨⟨fun h => by contradiction, fun hall => by
              rcases hall D (List.mem_cons_self ..) with h0 | h1
              · exact absurd h0 (List.isEmpty_eq_false_iff.mp hSc)
              · exact absurd h1 hok⟩,
            by rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; omega⟩
      · rw [ite_true_of rfl]; dsimp only
        exact ⟨⟨fun h E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · exact Or.inl (List.isEmpty_iff.mp hSc)
            · exact ih.1.mp h E hE',
          fun hall => ih.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩,
          by rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; have := ih.2; omega⟩
  have hm := hloop (sublistsAtMost c.neg α)
  rw [sublistsAtMost_length] at hm
  refine ⟨hm.1.trans ?_, hm.2⟩
  rw [exterior_entailsClause_iff hcwf]
  constructor
  · rintro hall w ⟨L, hLne, hLC, rfl⟩
    let D := c.neg.filter (fun i => !vecAndList L i)
    have hcomp := countP_add_compl (fun i => vecAndList L i) c.neg
    have hDlen : D.length = c.neg.countP (fun i => !vecAndList L i) := by
      dsimp only [D]; rw [List.countP_eq_length_filter]
    dsimp only [countTrueLits]
    by_cases hbig : α < c.neg.countP (fun i => !vecAndList L i)
    · omega
    · have hDmem : D ∈ sublistsAtMost c.neg α :=
        mem_sublistsAtMost_iff.mpr ⟨List.filter_sublist, by omega⟩
      let S := complSublist c.neg D
      let Sc := C.filter (fun u => S.all (fun i => u i))
      have hLsub : ∀ u ∈ L, u ∈ Sc := fun u hu => List.mem_filter.mpr ⟨hLC u hu,
        List.all_eq_true.mpr fun i hi => by
          obtain ⟨hin, hniD⟩ := mem_complSublist_iff.mp hi
          have hvt : vecAndList L i = true := by
            cases h : vecAndList L i
            · exact absurd (List.mem_filter.mpr ⟨hin, by simp [h]⟩) hniD
            · rfl
          exact vecAndList_eval_true_iff.mp hvt u hu⟩
      rcases hall D hDmem with hnil | hge
      · exfalso; cases L with
        | nil => exact absurd rfl hLne
        | cons a _ =>
          have := hLsub a (List.mem_cons_self ..); dsimp only [Sc, S] at this; rw [hnil] at this
          exact List.not_mem_nil this
      · have hpos_le : c.pos.countP (fun j => vecAndList Sc j) ≤ c.pos.countP (fun j => vecAndList L j) :=
          countP_mono (fun j hj => vecAndList_eval_true_iff.mpr fun u hu =>
            vecAndList_eval_true_iff.mp hj u (hLsub u hu)) c.pos
        have hSD := complSublist_length_add hcwf.2.1 (List.filter_sublist (l := c.neg)
          (p := fun i => !vecAndList L i))
        dsimp only [S, Sc, D] at hpos_le hSD hDlen hge ⊢; omega
  · intro hent D hD; let S := complSublist c.neg D; let Sc := C.filter (fun u => S.all (fun i => u i))
    by_cases hSc : Sc = []
    · exact Or.inl hSc
    · right
      have hlt := hent (vecAndList Sc) ⟨Sc, hSc, fun u hu => (List.mem_filter.mp hu).1, rfl⟩
      dsimp only [countTrueLits] at hlt
      have hoff_le : c.neg.countP (fun i => !vecAndList Sc i) + S.length ≤ c.neg.length := by
        have hcomp := countP_add_compl (fun i => vecAndList Sc i) c.neg
        have hge : S.length ≤ c.neg.countP (fun i => vecAndList Sc i) := by
          rw [List.countP_eq_length_filter]
          exact nodup_length_le_of_subset (hcwf.2.1.sublist List.filter_sublist) fun i hi =>
            List.mem_filter.mpr ⟨(mem_complSublist_iff.mp hi).1, vecAndList_eval_true_iff.mpr fun u hu =>
              List.all_eq_true.mp (List.mem_filter.mp hu).2 i hi⟩
        omega
      dsimp only [S, Sc] at hlt hoff_le ⊢; omega

private theorem algExtCharsetBTuples_spec {n : Nat} (c : HClause n) (α sLen : Nat)
    (CS : List (BoolVec n)) (S : List (Fin n)) (acc : BoolVec n) :
    let res := algExtCharsetBTuples c α sLen CS S acc
    (res.1 = true ↔
      ∀ L : List (BoolVec n), (hL : L.length = S.length) →
        (∀ w ∈ L, w ∈ CS) →
        (∀ (k : Nat) (hk : k < S.length), (L[k]'(hL ▸ hk)) (S[k]'hk) = false) →
        α + sLen + 1 ≤ c.neg.countP (fun i => !(vecAnd acc (vecAndList L)) i) + c.pos.length) ∧
    res.2 ≤ (n + 2) * (CS.length + 1) ^ S.length * (S.length + 1) := by
  induction S generalizing acc with
  | nil =>
    dsimp only [algExtCharsetBTuples]
    refine ⟨?_, by rw [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.mul_one]; omega⟩
    rw [decide_eq_true_iff]
    have hnil : vecAnd acc (vecAndList []) = acc :=
      funext fun i => by simp [vecAnd, vecAndList, allOnes]
    exact ⟨fun h L hL _ _ => by cases L with | nil => rw [hnil]; exact h | cons _ _ => simp at hL,
      fun hall => by
        have h := hall [] rfl (fun _ h => absurd h List.not_mem_nil) (fun _ hk => by simp at hk)
        rw [hnil] at h; exact h⟩
  | cons i is ih =>
    have hfold : ∀ (ws : List (BoolVec n)),
        let r := ws.foldr (fun w rest =>
          if !w i then
            let (ok1, st1) := algExtCharsetBTuples c α sLen CS is (vecAnd acc w)
            if ok1 then (rest.1, n + 1 + st1 + rest.2) else (false, n + 1 + st1)
          else (rest.1, 1 + rest.2)) (true, 1)
        (r.1 = true ↔
          ∀ w ∈ ws, w i = false →
            ∀ L : List (BoolVec n), (hL : L.length = is.length) →
              (∀ u ∈ L, u ∈ CS) →
              (∀ (k : Nat) (hk : k < is.length), (L[k]'(hL ▸ hk)) (is[k]'hk) = false) →
              α + sLen + 1 ≤
                c.neg.countP (fun x => !(vecAnd (vecAnd acc w) (vecAndList L)) x) + c.pos.length) ∧
        r.2 ≤ ws.length * ((n + 1) + (n + 2) * (CS.length + 1) ^ is.length * (is.length + 1)) + 1 := by
      intro ws; induction ws with
      | nil => exact ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩, by simp⟩
      | cons w ws ihw =>
        dsimp only [List.foldr_cons]
        cases hwi : w i
        · rw [Bool.not_false, ite_true_of rfl]
          have hsub := ih (vecAnd acc w)
          rcases hr : algExtCharsetBTuples c α sLen CS is (vecAnd acc w) with ⟨ok1, st1⟩
          rw [hr] at hsub; dsimp only at hsub ihw ⊢
          cases ok1
          · rw [ite_false_of Bool.false_ne_true]; dsimp only
            exact ⟨⟨fun h => by contradiction, fun hall => by
                have := hsub.1.mpr (hall w (List.mem_cons_self ..) hwi); contradiction⟩,
              by have := hsub.2; rw [List.length_cons, Nat.succ_mul]; omega⟩
          · rw [ite_true_of rfl]; dsimp only
            refine ⟨⟨fun h u hu hui => ?_,
              fun hall => ihw.1.mpr fun u hu => hall u (List.mem_cons_of_mem _ hu)⟩, ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu'; exact hsub.1.mp rfl; exact ihw.1.mp h u hu' hui
            · have h1 := hsub.2; have h2 := ihw.2; rw [List.length_cons, Nat.succ_mul]; omega
        · rw [Bool.not_true, ite_false_of Bool.false_ne_true]; dsimp only at ihw ⊢
          refine ⟨⟨fun h u hu hui => ?_,
            fun hall => ihw.1.mpr fun u hu => hall u (List.mem_cons_of_mem _ hu)⟩,
            by have h2 := ihw.2; rw [List.length_cons, Nat.succ_mul]; omega⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · rw [hwi] at hui; contradiction
          · exact ihw.1.mp h u hu' hui
    have hg := hfold CS; dsimp only [algExtCharsetBTuples] at hg ⊢
    refine ⟨hg.1.trans ?_, ?_⟩
    · have hassoc : ∀ w Ls, vecAnd acc (vecAndList (w :: Ls)) = vecAnd (vecAnd acc w) (vecAndList Ls) :=
        fun w Ls => funext fun x => by simp [vecAnd, vecAndList, Bool.and_assoc]
      constructor
      · intro hall L hL hLCS hLidx; cases L with
        | nil => simp at hL
        | cons w Ls =>
          rw [hassoc]; exact hall w (hLCS w (List.mem_cons_self ..)) (hLidx 0 (by simp)) Ls
            (by simp at hL; exact hL) (fun u hu => hLCS u (List.mem_cons_of_mem _ hu))
            (fun k hk => hLidx (k + 1) (Nat.succ_lt_succ hk))
      · intro hall w hwCS hwi Ls hLs hLsCS hLsidx
        rw [← hassoc]; exact hall (w :: Ls) (by simp [hLs])
          (fun u hu => (List.mem_cons.mp hu).elim (· ▸ hwCS) (hLsCS u))
          (fun k hk => by cases k with | zero => exact hwi | succ k' => exact hLsidx k' (Nat.lt_of_succ_lt_succ hk))
    · have hstep := hg.2
      rw [show (CS.length + 1) ^ (i :: is).length = (CS.length + 1) ^ is.length * (CS.length + 1) by
        simp [Nat.pow_succ]]
      have hp1 : 1 ≤ (CS.length + 1) ^ is.length := Nat.one_le_pow _ _ (by omega)
      have ha : CS.length * (n + 1) + 1 ≤ (n + 2) * ((CS.length + 1) ^ is.length * (CS.length + 1)) :=
        Nat.le_trans (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul,
            Nat.mul_comm CS.length n]; omega)
          (Nat.mul_le_mul_left (n + 2) (Nat.le_mul_of_pos_left _ (by omega)))
      have hb : CS.length * ((n + 2) * (CS.length + 1) ^ is.length * (is.length + 1)) ≤
          (n + 2) * ((CS.length + 1) ^ is.length * (CS.length + 1)) * (is.length + 1) := by
        rw [show CS.length * ((n + 2) * (CS.length + 1) ^ is.length * (is.length + 1)) =
            (n + 2) * ((CS.length + 1) ^ is.length * CS.length) * (is.length + 1) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      have hc : (n + 2) * ((CS.length + 1) ^ is.length * (CS.length + 1)) * (is.length + 1 + 1) =
          (n + 2) * ((CS.length + 1) ^ is.length * (CS.length + 1)) * (is.length + 1) +
          (n + 2) * ((CS.length + 1) ^ is.length * (CS.length + 1)) := Nat.mul_succ ..
      rw [Nat.mul_add] at hstep; rw [List.length_cons]; omega

/-- Correctness and step bound of Branch B (`algExtCharsetB`, incl. `S = []` scan). -/
theorem algExtCharsetB_spec {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF)
    (α : Nat) :
    ((algExtCharsetB C c α).1 = true ↔ entailsClause (exterior α (clAndList C)) c) ∧
    (algExtCharsetB C c α).2 ≤ boundExtCharsetB n C.length c.pos.length α := by
  have hS_step : ∀ (D : List (Fin n)), D.Sublist c.pos →
      let S := complSublist c.pos D
      let res := algExtCharsetBStep C c α D
      (res.1 = true ↔
        ∀ w, clAndList C w → (∀ i ∈ c.pos, w i = false ↔ i ∈ S) →
          α + S.length + 1 ≤ c.neg.countP (fun i => !w i) + c.pos.length) ∧
      res.2 ≤ (n + 2) * ((C.length + 1) ^ max 1 (c.pos.length - D.length) + 1) * (c.pos.length + 1) := by
    intro D hDsub
    let S := complSublist c.pos D
    let CS := C.filter (fun w => c.pos.all (fun i => w i || S.contains i))
    have hSD := complSublist_length_add hcwf.1 hDsub
    have hCSlen : CS.length ≤ C.length := List.length_filter_le ..
    have hCS_mem : ∀ w, w ∈ CS ↔ w ∈ C ∧ ∀ i ∈ c.pos, w i = false → i ∈ S := fun w => by
      dsimp only [CS]; rw [List.mem_filter, List.all_eq_true]
      exact ⟨fun ⟨hC, hall⟩ => ⟨hC, fun i hi hwf => by
          have := hall i hi; rw [hwf] at this; exact contains_true_iff_mem.mp (by simpa using this)⟩,
        fun ⟨hC, hall⟩ => ⟨hC, fun i hi => by
          cases hwi : w i; · rw [contains_true_iff_mem.mpr (hall i hi hwi)]; rfl
          · rfl⟩⟩
    dsimp only [algExtCharsetBStep]
    generalize hS : complSublist c.pos D = S'
    have hS' : S = S' := hS
    cases S' with
    | nil =>
      refine ⟨?_, ?_⟩
      · rw [List.all_eq_true]; constructor
        · rintro hall w ⟨L, hLne, hLC, rfl⟩ hiff
          cases L with
          | nil => exact absurd rfl hLne
          | cons u us =>
            have huCS : u ∈ CS := (hCS_mem u).mpr ⟨hLC u (List.mem_cons_self ..), fun i hi huf =>
              hS'.symm ▸ (hiff i hi).mp (vecAndList_eval_false_iff.mpr ⟨u, List.mem_cons_self .., huf⟩)⟩
            have hge := of_decide_eq_true (hall u (by dsimp only [CS, S] at huCS; rw [hS] at huCS; exact huCS))
            have hmono : c.neg.countP (fun i => !u i) ≤ c.neg.countP (fun i => !vecAndList (u :: us) i) :=
              countP_mono (fun i hi => by
                have huf : u i = false := by cases h : u i; rfl; simp [h] at hi
                rw [vecAndList_eval_false_iff.mpr ⟨u, List.mem_cons_self .., huf⟩]; rfl) c.neg
            simp only [List.length_nil, Nat.add_zero]; omega
        · intro hall w hwCS
          have hwCS' : w ∈ CS := by dsimp only [CS, S]; rw [hS]; exact hwCS
          obtain ⟨hwC, hwS⟩ := (hCS_mem w).mp hwCS'
          exact decide_eq_true (by
            have h0 := hall w (subset_clAnd hwC)
              (fun i hi => ⟨by rw [← hS']; exact hwS i hi, fun h => absurd h List.not_mem_nil⟩)
            simpa using h0)
      · have hp : C.length + 1 ≤ (C.length + 1) ^ max 1 (c.pos.length - D.length) :=
          Nat.le_trans (by simp) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left 1 _))
        have hm1 : (n + 1) * (C.length + 1) + 1 ≤ (n + 2) * ((C.length + 1) + 1) := by
          rw [Nat.mul_add (n + 2), Nat.mul_one, Nat.add_mul n 1, Nat.add_mul n 2]; omega
        exact Nat.le_trans (Nat.le_trans hm1 (Nat.mul_le_mul_left _ (by omega)))
          (Nat.le_mul_of_pos_right _ (by omega))
    | cons s₀ ss =>
      have ht := algExtCharsetBTuples_spec c α (s₀ :: ss).length
        (C.filter (fun w => c.pos.all (fun i => w i || (s₀ :: ss).contains i))) (s₀ :: ss) (allOnes n)
      have hCS_eq : C.filter (fun w => c.pos.all (fun i => w i || (s₀ :: ss).contains i)) = CS := by
        dsimp only [CS, S]; rw [hS]
      refine ⟨ht.1.trans ?_, ?_⟩
      · constructor
        · rintro hall w ⟨L, _, hLC, rfl⟩ hiff
          have hL_CS : ∀ u ∈ L, u ∈ CS := fun u hu => (hCS_mem u).mpr ⟨hLC u hu, fun i hi huf =>
            hS'.symm ▸ (hiff i hi).mp (vecAndList_eval_false_iff.mpr ⟨u, hu, huf⟩)⟩
          have hex : ∀ (T : List (Fin n)), (∀ i ∈ T, i ∈ c.pos ∧ vecAndList L i = false) →
              ∃ M : List (BoolVec n), ∃ hMlen : M.length = T.length, (∀ u ∈ M, u ∈ L) ∧
                ∀ (k : Nat) (hk : k < T.length), (M[k]'(hMlen ▸ hk)) (T[k]'hk) = false := by
            intro T; induction T with
            | nil => intro _; exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ hk => by simp at hk⟩
            | cons a as iha =>
              intro hT
              obtain ⟨u, huL, huf⟩ := vecAndList_eval_false_iff.mp (hT a (List.mem_cons_self ..)).2
              obtain ⟨M, hMlen, hML, hMidx⟩ := iha (fun x hx => hT x (List.mem_cons_of_mem _ hx))
              refine ⟨u :: M, by simp [hMlen],
                fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact huL; exact hML x hx',
                fun k hk => by
                  cases k with | zero => exact huf | succ k' => exact hMidx k' (Nat.lt_of_succ_lt_succ hk)⟩
          obtain ⟨M, hMlen, hML, hMidx⟩ := hex (s₀ :: ss) fun i hi => by
            have hip : i ∈ c.pos := (mem_complSublist_iff.mp (hS ▸ hi)).1
            exact ⟨hip, (hiff i hip).mpr hi⟩
          have hge := hall M hMlen (fun u hu => hCS_eq ▸ hL_CS u (hML u hu)) hMidx
          rw [vecAnd_allOnes_left] at hge
          have hmono : c.neg.countP (fun i => !vecAndList M i) ≤ c.neg.countP (fun i => !vecAndList L i) :=
            countP_mono (fun i hi => by
              obtain ⟨u, huM, huf⟩ := vecAndList_eval_false_iff.mp
                (by cases h : vecAndList M i; rfl; simp [h] at hi)
              rw [vecAndList_eval_false_iff.mpr ⟨u, hML u huM, huf⟩]; rfl) c.neg
          omega
        · intro hall L hLlen hLCS hLidx
          have hLne : L ≠ [] := by cases L with | nil => simp at hLlen | cons _ _ => simp
          have hLM : clAndList C (vecAndList L) :=
            ⟨L, hLne, fun w hw => ((hCS_mem w).mp (hCS_eq ▸ hLCS w hw)).1, rfl⟩
          have hiff : ∀ i ∈ c.pos, vecAndList L i = false ↔ i ∈ s₀ :: ss := fun i hi => by
            constructor
            · intro hf; obtain ⟨w, hwL, hwf⟩ := vecAndList_eval_false_iff.mp hf
              exact hS' ▸ ((hCS_mem w).mp (hCS_eq ▸ hLCS w hwL)).2 i hi hwf
            · intro hm; obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hm
              exact vecAndList_eval_false_iff.mpr ⟨L[k]'(hLlen ▸ hk), List.getElem_mem .., hget ▸ hLidx k hk⟩
          rw [vecAnd_allOnes_left]; exact hall (vecAndList L) hLM hiff
      · have hlen_eq : (s₀ :: ss).length = c.pos.length - D.length := by rw [hS] at hSD; omega
        have hmax_eq : max 1 (c.pos.length - D.length) = (s₀ :: ss).length := by
          rw [← hlen_eq]; simp
        have hpow_le : (CS.length + 1) ^ (s₀ :: ss).length ≤
            (C.length + 1) ^ max 1 (c.pos.length - D.length) := by
          rw [hmax_eq]; exact Nat.pow_le_pow_left (by omega) _
        rw [hCS_eq] at ht ⊢
        have hlen_le : (s₀ :: ss).length + 1 ≤ c.pos.length + 1 := by omega
        exact Nat.le_trans ht.2
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hpow_le)) hlen_le)
  have hloop : ∀ (Ds : List (List (Fin n))),
      (∀ D ∈ Ds, D.Sublist c.pos) →
      ((algExtCharsetBLoop C c α Ds).1 = true ↔
        ∀ D ∈ Ds,
          ∀ w, clAndList C w → (∀ i ∈ c.pos, w i = false ↔ i ∈ complSublist c.pos D) →
            α + (complSublist c.pos D).length + 1 ≤ c.neg.countP (fun i => !w i) + c.pos.length) ∧
      (algExtCharsetBLoop C c α Ds).2 ≤
        (Ds.map (fun D => (n + 1) * (C.length + 1) + 1 +
          (n + 2) * ((C.length + 1) ^ max 1 (c.pos.length - D.length) + 1) * (c.pos.length + 1))).sum := by
    intro Ds; induction Ds with
    | nil => intro _; exact ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩,
        by simp [algExtCharsetBLoop]⟩
    | cons D Ds ih =>
      intro hDs; dsimp only [algExtCharsetBLoop]
      have hsp := hS_step D (hDs D (List.mem_cons_self ..)); dsimp only at hsp
      have hrec := ih (fun E hE => hDs E (List.mem_cons_of_mem _ hE))
      rcases hr1 : algExtCharsetBStep C c α D with ⟨ok, st1⟩
      rw [hr1] at hsp; dsimp only at hsp ⊢
      cases ok
      · rw [ite_false_of Bool.false_ne_true]; dsimp only
        exact ⟨⟨fun h => by contradiction, fun hall => by
            have := hsp.1.mpr (hall D (List.mem_cons_self ..)); contradiction⟩,
          by have := hsp.2; simp only [List.map_cons, List.sum_cons]; omega⟩
      · rw [ite_true_of rfl]
        rcases hr2 : algExtCharsetBLoop C c α Ds with ⟨ok2, st2⟩
        rw [hr2] at hrec; dsimp only at hrec ⊢
        exact ⟨⟨fun h E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'; exact hsp.1.mp rfl; exact hrec.1.mp h E hE',
          fun hall => hrec.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩,
          by have h1 := hsp.2; have h2 := hrec.2; simp only [List.map_cons, List.sum_cons]; omega⟩
  have hm := hloop (sublistsAtMost c.pos α) (fun D hD => (mem_sublistsAtMost_iff.mp hD).1)
  have hsum_eq := sum_map_sublistsAtMost_eq c.pos (List.range c.pos.length) α
    (fun m => (n + 1) * (C.length + 1) + 1 +
      (n + 2) * ((C.length + 1) ^ max 1 (c.pos.length - m) + 1) * (c.pos.length + 1)) (by simp)
  refine ⟨hm.1.trans ?_, by dsimp only [algExtCharsetB, boundExtCharsetB]; rw [← hsum_eq]; exact hm.2⟩
  rw [lemma16_repaired hcwf α]
  constructor
  · intro hall S hsub hlen w hw hiff
    let D := complSublist c.pos S
    have hDlen : D.length ≤ α := by have := complSublist_length_add hcwf.1 hsub; dsimp only [D]; omega
    have hScg : ∀ i, i ∈ complSublist c.pos D ↔ i ∈ S := fun i => by
      rw [mem_complSublist_iff, mem_complSublist_iff]
      exact ⟨fun ⟨h1, h2⟩ => by by_cases hs : i ∈ S; exact hs; exact absurd ⟨h1, hs⟩ h2,
        fun hs => ⟨hsub.subset hs, fun h => h.2 hs⟩⟩
    have hSlen : (complSublist c.pos D).length = S.length := by
      have ha := nodup_length_le_of_subset (hcwf.1.sublist (complSublist_sublist c.pos D))
        (l₂ := S) (fun i hi => (hScg i).mp hi)
      have hb := nodup_length_le_of_subset (hcwf.1.sublist hsub)
        (l₂ := complSublist c.pos D) (fun i hi => (hScg i).mpr hi)
      omega
    have hge := hall D (mem_sublistsAtMost_iff.mpr ⟨complSublist_sublist c.pos S, hDlen⟩) w hw
      (fun i hi => (hiff i hi).trans (hScg i).symm)
    rw [hSlen] at hge; exact hge
  · intro hall D hD w hw hiff
    obtain ⟨hDsub, hDlen⟩ := mem_sublistsAtMost_iff.mp hD
    have := complSublist_length_add hcwf.1 hDsub
    exact hall (complSublist c.pos D) (complSublist_sublist c.pos D) (by omega) w hw hiff

/-- **Theorem 17** (dual-branch model-based exterior deduction): `algExtCharset C c α` decides
`σ_α(clAndList C) ⊨ c` within `min (boundExtCharsetA ...) (boundExtCharsetB ...)` steps. -/
theorem theorem17_algExtCharset {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF)
    (α : Nat) :
    ((algExtCharset C c α).1 = true ↔ entailsClause (exterior α (clAndList C)) c) ∧
    (algExtCharset C c α).2 ≤
      min (boundExtCharsetA n C.length c.neg.length α)
          (boundExtCharsetB n C.length c.pos.length α) := by
  dsimp only [algExtCharset]
  by_cases hle : boundExtCharsetA n C.length c.neg.length α ≤ boundExtCharsetB n C.length c.pos.length α
  · rw [ite_true_of hle]; have hA := algExtCharsetA_spec C hcwf α; exact ⟨hA.1, by have := hA.2; omega⟩
  · rw [ite_false_of hle]; have hB := algExtCharsetB_spec C hcwf α; exact ⟨hB.1, by have := hB.2; omega⟩

/-! ## Section 3: Lemma 19 and Repaired Algorithm 3 (`Theorem 22`) -/

/-- **Lemma 19 (`char(Σ)` form)**: `σ_α(clAndList C)_e ⊨ c` iff (i) every `v ∈ C` has
`|OFF(v) ∩ N(c)| ≥ α` and (ii) whenever `S = {v ∈ C | |OFF(v) ∩ N(c)| = α}` is nonempty,
some `j ∈ P(c)` satisfies `v j = true` for all `v ∈ S`. -/
theorem lemma19_charset {n : Nat} (C : List (BoolVec n)) {c : HClause n} (hcwf : c.WF) (α : Nat) :
    entailsClause (hornEnvelope (exterior α (clAndList C))) c ↔
      (∀ v ∈ C, α ≤ c.neg.countP (fun i => !v i)) ∧
      ((∃ v ∈ C, c.neg.countP (fun i => !v i) = α) →
        ∃ j ∈ c.pos, ∀ v ∈ C, c.neg.countP (fun i => !v i) = α → v j = true) := by
  constructor
  · intro hent
    have h1 : ∀ v ∈ C, α ≤ c.neg.countP (fun i => !v i) := by
      intro v hvC
      by_cases hge : α ≤ c.neg.countP (fun i => !v i)
      · exact hge
      · exfalso
        let flipN := c.neg.filter (fun i => !v i)
        have hfl_nd : flipN.Nodup := hcwf.2.1.filter _
        have hfl_len : flipN.length < α := by dsimp only [flipN]; rw [← List.countP_eq_length_filter]; omega
        let base := flipSet v flipN
        have hbase_neg : ∀ i ∈ c.neg, base i = true := fun i hi => flipSet_filter_neg_eq_true v c.neg hi
        cases hpos : c.pos with
        | nil =>
          have ht := hent base (subset_clAnd ⟨v, by rw [hammingDist_comm, hammingDist_flipSet v hfl_nd]; omega,
            subset_clAnd hvC⟩)
          dsimp only [modOfClause] at ht
          rw [HClause.eval_eq_false_iff.mpr ⟨fun _ h => by rw [hpos] at h; exact absurd h List.not_mem_nil,
            hbase_neg⟩] at ht; contradiction
        | cons j₀ js =>
          let mkW : Fin n → BoolVec n := fun j => vecSet base j false; let L := c.pos.map mkW
          have hLext : ∀ w ∈ L, exterior α (clAndList C) w := fun w hw => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
            have hd1 : hammingDist (mkW j) base ≤ 1 := by
              have hle : countFin (fun i => mkW j i != base i) ≤ countFin (fun i => [j].contains i) :=
                countFin_mono fun i hi => by
                  dsimp only [mkW, vecSet] at hi
                  by_cases hij : i = j; exact contains_true_iff_mem.mpr (hij ▸ List.mem_cons_self ..); simp [hij] at hi
              have h1' := countFin_contains_nodup (l := [j]) (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
              exact Nat.le_trans hle (by rw [h1']; exact Nat.le_refl _)
            have hd2 : hammingDist base v = flipN.length := by rw [hammingDist_comm]; exact hammingDist_flipSet v hfl_nd
            have htri := hammingDist_triangle (mkW j) base v; exact ⟨v, by omega, subset_clAnd hvC⟩
          have hLf : c.eval (vecAndList L) = false := HClause.eval_eq_false_iff.mpr
            ⟨fun j hj => vecAndList_eval_false_iff.mpr ⟨mkW j, List.mem_map.mpr ⟨j, hj, rfl⟩, by simp [mkW, vecSet]⟩,
             fun i hi => vecAndList_eval_true_iff.mpr fun w hw => by
               obtain ⟨j, hjP, rfl⟩ := List.mem_map.mp hw
               simp [mkW, vecSet, show i ≠ j from fun h => hcwf.2.2 j hjP (h ▸ hi), hbase_neg i hi]⟩
          have ht := hent (vecAndList L) ⟨L, by dsimp only [L]; rw [hpos]; simp, hLext, rfl⟩
          dsimp only [modOfClause] at ht; rw [hLf] at ht; contradiction
    refine ⟨h1, fun ⟨v₀, hv₀C, hv₀eq⟩ => ?_⟩
    by_cases hex : ∃ j ∈ c.pos, ∀ v ∈ C, c.neg.countP (fun i => !v i) = α → v j = true
    · exact hex
    · exfalso; let S := C.filter (fun v => decide (c.neg.countP (fun i => !v i) = α))
      have hSne : S ≠ [] := fun hn => by
        have hm : v₀ ∈ S := List.mem_filter.mpr ⟨hv₀C, decide_eq_true hv₀eq⟩; rw [hn] at hm; exact List.not_mem_nil hm
      let mkU : BoolVec n → BoolVec n := fun v => flipSet v (c.neg.filter (fun i => !v i)); let L := S.map mkU
      have hLne : L ≠ [] := by
        cases hS : S with | nil => exact absurd hS hSne | cons _ _ => dsimp only [L]; rw [hS]; simp
      have hLext : ∀ u ∈ L, exterior α (clAndList C) u := fun u hu => by
        obtain ⟨v, hvS, rfl⟩ := List.mem_map.mp hu; obtain ⟨hvC, hveq⟩ := List.mem_filter.mp hvS
        have hd : hammingDist (mkU v) v = α := by
          rw [hammingDist_comm, hammingDist_flipSet v (hcwf.2.1.filter _), ← List.countP_eq_length_filter]
          exact of_decide_eq_true hveq
        exact ⟨v, by omega, subset_clAnd hvC⟩
      have hLf : c.eval (vecAndList L) = false := HClause.eval_eq_false_iff.mpr
        ⟨fun j hjP => by
           have hexv : ∃ v ∈ C, c.neg.countP (fun i => !v i) = α ∧ v j = false := by
             by_cases h : ∃ v ∈ C, c.neg.countP (fun i => !v i) = α ∧ v j = false; exact h
             exfalso; apply hex; refine ⟨j, hjP, fun v hvC hveq => ?_⟩
             cases hvj : v j; exact absurd ⟨v, hvC, hveq, hvj⟩ h; rfl
           obtain ⟨v, hvC, hveq, hvj⟩ := hexv
           have hnf : (c.neg.filter (fun i => !v i)).contains j = false := by
             cases hc : (c.neg.filter (fun i => !v i)).contains j; rfl
             exact absurd (List.mem_filter.mp (contains_true_iff_mem.mp hc)).1 (hcwf.2.2 j hjP)
           exact vecAndList_eval_false_iff.mpr
             ⟨mkU v, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hvC, decide_eq_true hveq⟩, rfl⟩,
              by dsimp only [mkU, flipSet]; rw [hnf, hvj]; rfl⟩,
         fun i hiN => vecAndList_eval_true_iff.mpr fun u hu => by
           obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; exact flipSet_filter_neg_eq_true v c.neg hiN⟩
      have ht := hent (vecAndList L) ⟨L, hLne, hLext, rfl⟩
      dsimp only [modOfClause] at ht; rw [hLf] at ht; contradiction
  · rintro ⟨h1, h2⟩ w hw; obtain ⟨L, hLne, hL, rfl⟩ := (prop18_envelope_exterior C α w).mp hw
    dsimp only [modOfClause]; cases hcf : c.eval (vecAndList L)
    · exfalso; obtain ⟨hwp, hwn⟩ := HClause.eval_eq_false_iff.mp hcf
      have hL_eq : ∀ u ∈ L, ∃ v ∈ C, c.neg.countP (fun i => !v i) = α ∧ ∀ j ∈ c.pos, u j = v j := fun u hu => by
        obtain ⟨v, hvC, hduv⟩ := hL u hu
        have hu_neg : ∀ i ∈ c.neg, u i = true := fun i hi => vecAndList_eval_true_iff.mp (hwn i hi) u hu
        have hge := h1 v hvC
        have hdiff_sub : ∀ i ∈ c.neg.filter (fun k => !v k), i ∈ (List.finRange n).filter (fun k => u k != v k) :=
          fun i hi => by
            obtain ⟨hiN, hvi⟩ := List.mem_filter.mp hi
            have hvif : v i = false := by cases h : v i; rfl; simp [h] at hvi
            exact List.mem_filter.mpr ⟨List.mem_finRange i, by rw [hu_neg i hiN, hvif]; rfl⟩
        have hle_dist : c.neg.countP (fun i => !v i) ≤ hammingDist u v := by
          dsimp only [hammingDist, countFin]; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
          exact nodup_length_le_of_subset (hcwf.2.1.filter _) hdiff_sub
        refine ⟨v, hvC, by omega, fun j hjP => ?_⟩
        by_cases heq : u j = v j; · exact heq
        · exfalso
          have hlt := nodup_length_lt_of_ssubset (hcwf.2.1.filter _) hdiff_sub
            (List.mem_filter.mpr ⟨List.mem_finRange j,
              by cases hu' : u j <;> cases hv' : v j <;> simp [hu', hv'] at heq ⊢⟩)
            (fun hm => hcwf.2.2 j hjP (List.mem_filter.mp hm).1)
          dsimp only [hammingDist, countFin] at hduv
          rw [List.countP_eq_length_filter] at hduv; rw [← List.countP_eq_length_filter] at hlt; omega
      cases L with
      | nil => exact absurd rfl hLne
      | cons u₀ us =>
        obtain ⟨v₀, hv₀C, hv₀eq, _⟩ := hL_eq u₀ (List.mem_cons_self ..); obtain ⟨j, hjP, hjall⟩ := h2 ⟨v₀, hv₀C, hv₀eq⟩
        have hjt : vecAndList (u₀ :: us) j = true := vecAndList_eval_true_iff.mpr fun u hu => by
          obtain ⟨v, hvC, hveq, hagree⟩ := hL_eq u hu; rw [hagree j hjP]; exact hjall v hvC hveq
        rw [hwp j hjP] at hjt; contradiction
    · rfl

/-- **Lemma 19 (`mod(Σ)` form)**: exact same characterization over all models `M` of any
Horn-closed theory (used by **Algorithm 3**). -/
theorem lemma19_mod {n : Nat} {M : ModelSet n} [DecidablePred M] (hH : IsHornClosed M)
    {c : HClause n} (hcwf : c.WF) (α : Nat) :
    entailsClause (hornEnvelope (exterior α M)) c ↔
      (∀ v, M v → α ≤ c.neg.countP (fun i => !v i)) ∧
      ((∃ v, M v ∧ c.neg.countP (fun i => !v i) = α) →
        ∃ j ∈ c.pos, ∀ v, M v → c.neg.countP (fun i => !v i) = α → v j = true) := by
  let C := (allBoolVecs n).filter (fun v => decide (M v))
  have hCmem : ∀ v, v ∈ C ↔ M v := fun v => by
    dsimp only [C]; rw [List.mem_filter]
    exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨mem_allBoolVecs v, decide_eq_true h⟩⟩
  have hCeq : ∀ v, clAndList C v ↔ M v := fun v =>
    (Iff.intro (clAnd_mono (fun w hw => (hCmem w).mp hw) v)
      (clAnd_mono (fun w hw => (hCmem w).mpr hw) v)).trans (clAnd_eq_self_of_hornClosed hH)
  have henv : ∀ v, hornEnvelope (exterior α (clAndList C)) v ↔ hornEnvelope (exterior α M) v :=
    fun v => ⟨clAnd_mono (exterior_mono (fun w hw => (hCeq w).mp hw)) v,
      clAnd_mono (exterior_mono (fun w hw => (hCeq w).mpr hw)) v⟩
  rw [show entailsClause (hornEnvelope (exterior α M)) c ↔
      entailsClause (hornEnvelope (exterior α (clAndList C))) c from
    ⟨fun h v hv => h v ((henv v).mp hv), fun h v hv => h v ((henv v).mpr hv)⟩, lemma19_charset C hcwf α]
  simp only [hCmem]

/-- Step-1 loop of repaired **Algorithm 3** checking whether any `(α - 1)`-complement `N ⊆ N(c)`
makes `Γ ∧ ⋀_{i ∈ N} x_i` satisfiable. -/
def alg3Step1 {n : Nat} (Γ : CNF n) (c : HClause n) : List (List (Fin n)) → Bool × Nat
  | [] => (true, 0)
  | D :: Ds =>
    let N := complSublist c.neg D
    let (mOpt, _, st) := hornMinModel Γ N (allZeros n)
    let step := st + c.neg.length + 1
    match mOpt with
    | some _ => (false, step)
    | none => let (ok, st') := alg3Step1 Γ c Ds; (ok, step + st')

/-- Step-2 loop of repaired **Algorithm 3** tracking `foundAny : Bool` and coverage over `pIn`. -/
def alg3Step2 {n : Nat} (Γ : CNF n) (c : HClause n) (pIn : List (Fin n)) :
    List (List (Fin n)) → Bool → BoolVec n → Bool × Nat
  | [], foundAny, cov => (!(foundAny && pIn.all (fun j => cov j)), pIn.length + 1)
  | D :: Ds, foundAny, cov =>
    let (mOpt, _, st) := hornMinModel Γ (complSublist c.neg D) (allZeros n)
    let step := st + c.neg.length + pIn.length + 1
    match mOpt with
    | none => let (ok, st') := alg3Step2 Γ c pIn Ds foundAny cov; (ok, step + st')
    | some v => let (ok, st') := alg3Step2 Γ c pIn Ds true (fun j => cov j || !v j); (ok, step + st')

/-- Repaired clocked **Algorithm 3 (`Deduction-Envelope-Exterior-from-Horn-Theory`)** with
`α > |N(c)|` guard, `α ≥ 1` Step-1 guard, `foundAny` Step-2 flag, and positive-literal pre-filter. -/
def alg3 {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) : Bool × Nat :=
  if c.neg.length < α then
    let (mOpt, _, st) := hornMinModel Γ [] (allZeros n)
    (mOpt.isNone, st + 1)
  else
    let (ok1, st1) := if 0 < α then alg3Step1 Γ c (sublistsOfLen c.neg (α - 1)) else (true, 0)
    if !ok1 then (false, st1 + 1)
    else
      let pIn := c.pos.filter (fun j => Γ.any (fun d => d.pos.contains j))
      let (ok2, st2) := alg3Step2 Γ c pIn (sublistsOfLen c.neg α) false (allZeros n)
      (ok2, st1 + c.pos.length + Γ.length + 1 + st2)

/-- **Theorem 22**: repaired **Algorithm 3** decides `σ_α(Γ)_e ⊨ c` in
`O((C(|N(c)|, α - 1) + C(|N(c)|, α)) · (‖Γ‖ + |Γ| + |N(c)| + 1) + |P(c)|)` steps. -/
theorem theorem22_alg3 {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} (hcwf : c.WF) (α : Nat) :
    ((alg3 Γ c α).1 = true ↔ entailsClause (hornEnvelope (exterior α (modOf Γ))) c) ∧
    (alg3 Γ c α).2 ≤
      (natChoose c.neg.length (α - 1) + natChoose c.neg.length α + 1) *
        (2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3) + c.pos.length + Γ.length + 2 := by
  let pIn := c.pos.filter (fun j => Γ.any (fun d => d.pos.contains j))
  have hpIn_le : pIn.length ≤ Γ.length := by
    let heads := Γ.filterMap (fun d => d.pos.head?)
    have hsub : ∀ j ∈ pIn, j ∈ heads := fun j hj => by
      obtain ⟨d, hdΓ, hdj⟩ := List.any_eq_true.mp (List.mem_filter.mp hj).2
      have hdm := contains_true_iff_mem.mp hdj
      cases hp : d.pos with
      | nil => rw [hp] at hdm; exact absurd hdm List.not_mem_nil
      | cons a as =>
        have has : as = [] := by
          have hl : d.pos.length ≤ 1 := hΓH d hdΓ; rw [hp] at hl
          cases as with | nil => rfl | cons _ _ => simp at hl
        subst has; rw [hp, List.mem_singleton] at hdm; subst hdm
        exact List.mem_filterMap.mpr ⟨d, hdΓ, by simp [hp]⟩
    exact Nat.le_trans (nodup_length_le_of_subset (hcwf.1.filter _) hsub) (List.length_filterMap_le ..)
  rw [lemma19_mod (modOf_isHornClosed hΓH) hcwf α]
  dsimp only [alg3]
  by_cases hgt : c.neg.length < α
  · rw [ite_true_of hgt]
    have hsp := hornMinModel_spec hΓwf hΓH List.nodup_nil (allZeros n)
    rcases hm : hornMinModel Γ [] (allZeros n) with ⟨mOpt, _, st⟩
    rw [hm] at hsp; dsimp only at hsp ⊢
    have hst : st ≤ 2 * Γ.normSize + 3 * Γ.length + 1 := by simpa using hsp.1
    refine ⟨?_, ?_⟩
    · cases mOpt with
      | none =>
        have hunsat : ∀ v, ¬ modOf Γ v := fun v hv => by
          have ht := hsp.2.1.mp rfl v hv; simp [modOfClause, HClause.eval] at ht
        simp [hunsat]
      | some v =>
        have hcnt : c.neg.countP (fun i => !v i) < α := Nat.lt_of_le_of_lt List.countP_le_length hgt
        exact ⟨fun h => by contradiction, fun ⟨h1, _⟩ => by have := h1 v (hsp.2.2 v rfl).1; omega⟩
    · have h1 := Nat.mul_le_mul_right (2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3)
        (show 1 ≤ natChoose c.neg.length (α - 1) + natChoose c.neg.length α + 1 by omega)
      rw [Nat.one_mul] at h1; omega
  · rw [ite_false_of hgt]
    have hst1_spec : ∀ (Ds : List (List (Fin n))),
        ((alg3Step1 Γ c Ds).1 = true ↔
          ∀ D ∈ Ds, ∀ v, modOf Γ v → ∃ i ∈ complSublist c.neg D, v i = false) ∧
        (alg3Step1 Γ c Ds).2 ≤ Ds.length * (2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2) := by
      intro Ds; induction Ds with
      | nil => exact ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩, by simp [alg3Step1]⟩
      | cons D Ds ih =>
        dsimp only [alg3Step1]
        let N := complSublist c.neg D
        have hNlen : (complSublist c.neg D).length ≤ c.neg.length := (complSublist_sublist c.neg D).length_le
        have hsp := hornMinModel_spec hΓwf hΓH (hcwf.2.1.sublist (complSublist_sublist c.neg D)) (allZeros n)
        rcases hm : hornMinModel Γ N (allZeros n) with ⟨mOpt, _, st⟩
        rw [hm] at hsp; dsimp only at hsp
        have hst_one : st + c.neg.length + 1 ≤ 2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2 := by
          have := hsp.1; omega
        cases mOpt with
        | some v =>
          obtain ⟨hvM, hvN, _, _⟩ := hsp.2.2 v rfl
          exact ⟨⟨fun h => by contradiction, fun hall => by
              obtain ⟨i, hi, hvf⟩ := hall D (List.mem_cons_self ..) v hvM; rw [hvN i hi] at hvf; contradiction⟩,
            by dsimp only; rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; omega⟩
        | none =>
          have hent0 : ∀ v, modOf Γ v → ∃ i ∈ N, v i = false := fun v hv =>
            (HClause.eval_eq_true_iff.mp (hsp.2.1.mp rfl v hv)).elim (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil) id
          rcases hr : alg3Step1 Γ c Ds with ⟨ok, st'⟩; rw [hr] at ih; dsimp only at ih ⊢
          exact ⟨⟨fun h E hE => (List.mem_cons.mp hE).elim (· ▸ hent0) (ih.1.mp h E),
            fun hall => ih.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩,
            by have := ih.2; rw [List.length_cons, Nat.succ_mul]; omega⟩
    have hok1_iff : (if 0 < α then alg3Step1 Γ c (sublistsOfLen c.neg (α - 1)) else (true, 0)).1 = true ↔
        ∀ v, modOf Γ v → α ≤ c.neg.countP (fun i => !v i) := by
      by_cases hpos : 0 < α
      · rw [ite_true_of hpos, (hst1_spec _).1]
        refine ⟨fun hall v hv => ?_, fun hall D hD v hv => ?_⟩
        · by_cases hge : α ≤ c.neg.countP (fun i => !v i); · exact hge
          · exfalso
            obtain ⟨D, hDsub, hDlen, hFsub⟩ := exists_sublist_of_len_superset c.neg hcwf.2.1
              (fun i => !v i) (α - 1) (by omega) (by omega)
            obtain ⟨i, hiN, hvf⟩ := hall D (mem_sublistsOfLen_iff.mpr ⟨hDsub, hDlen⟩) v hv
            obtain ⟨hiNeg, hiND⟩ := mem_complSublist_iff.mp hiN
            exact hiND (hFsub i hiNeg (by rw [hvf]; rfl))
        · obtain ⟨_, hDlen⟩ := mem_sublistsOfLen_iff.mp hD; have hge := hall v hv
          by_cases hex : ∃ i ∈ complSublist c.neg D, v i = false; · exact hex
          · exfalso
            have hle : c.neg.countP (fun i => !v i) ≤ D.length := by
              rw [List.countP_eq_length_filter]
              exact nodup_length_le_of_subset (hcwf.2.1.filter _) fun i hi => by
                obtain ⟨hiN, hvi⟩ := List.mem_filter.mp hi
                have hvf : v i = false := by cases h : v i; rfl; simp [h] at hvi
                by_cases hiD : i ∈ D; exact hiD; exact absurd ⟨i, mem_complSublist_iff.mpr ⟨hiN, hiD⟩, hvf⟩ hex
            omega
      · rw [ite_false_of hpos]; simp; omega
    have hst1_le : (if 0 < α then alg3Step1 Γ c (sublistsOfLen c.neg (α - 1)) else (true, 0)).2 ≤
        natChoose c.neg.length (α - 1) * (2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2) := by
      by_cases hpos : 0 < α
      · rw [ite_true_of hpos]; have := (hst1_spec (sublistsOfLen c.neg (α - 1))).2
        rw [sublistsOfLen_length] at this; exact this
      · rw [ite_false_of hpos]; simp
    rcases hr1 : (if 0 < α then alg3Step1 Γ c (sublistsOfLen c.neg (α - 1)) else (true, 0)) with ⟨ok1, st1⟩
    rw [hr1] at hok1_iff hst1_le; dsimp only at hok1_iff hst1_le ⊢
    cases ok1
    · rw [Bool.not_false, ite_true_of rfl]
      refine ⟨⟨fun h => by contradiction, fun ⟨h1, _⟩ => by have := hok1_iff.mpr h1; contradiction⟩, ?_⟩
      have h1 := Nat.mul_le_mul_left (natChoose c.neg.length (α - 1))
        (show 2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2 ≤
          2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3 by omega)
      have h3 := Nat.mul_le_mul_right (2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3)
        (show natChoose c.neg.length (α - 1) ≤
          natChoose c.neg.length (α - 1) + natChoose c.neg.length α + 1 by omega)
      omega
    · rw [Bool.not_true, ite_false_of Bool.false_ne_true]
      have h1 : ∀ v, modOf Γ v → α ≤ c.neg.countP (fun i => !v i) := hok1_iff.mp rfl
      have hst2_spec : ∀ (Ds : List (List (Fin n))) (found : Bool) (cov : BoolVec n),
          ((alg3Step2 Γ c pIn Ds found cov).1 = true ↔
            ((found = true ∨ ∃ D ∈ Ds, ∃ v, modOf Γ v ∧ ∀ i ∈ complSublist c.neg D, v i = true) →
              ∃ j ∈ pIn, cov j = false ∧
                ∀ D ∈ Ds, ∀ v, modOf Γ v → (∀ i ∈ complSublist c.neg D, v i = true) → v j = true)) ∧
          (alg3Step2 Γ c pIn Ds found cov).2 ≤
            Ds.length * (2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 2) + pIn.length + 1 := by
        intro Ds; induction Ds with
        | nil =>
          intro found cov; dsimp only [alg3Step2]
          refine ⟨(not_found_all_iff pIn found cov).trans ?_, by simp⟩
          exact ⟨fun h hor => by
              obtain ⟨j, hj, hcj⟩ := h (hor.resolve_right (by rintro ⟨_, hm, _⟩; exact List.not_mem_nil hm))
              exact ⟨j, hj, hcj, fun _ hm => absurd hm List.not_mem_nil⟩,
            fun h hf => by obtain ⟨j, hj, hcj, _⟩ := h (Or.inl hf); exact ⟨j, hj, hcj⟩⟩
        | cons D Ds ih =>
          intro found cov; dsimp only [alg3Step2]
          let N := complSublist c.neg D
          have hNlen : (complSublist c.neg D).length ≤ c.neg.length := (complSublist_sublist c.neg D).length_le
          have hsp := hornMinModel_spec hΓwf hΓH (hcwf.2.1.sublist (complSublist_sublist c.neg D)) (allZeros n)
          rcases hm : hornMinModel Γ N (allZeros n) with ⟨mOpt, _, st⟩
          rw [hm] at hsp; dsimp only at hsp
          have hst_one : st + c.neg.length + pIn.length + 1 ≤
              2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 2 := by have := hsp.1; omega
          cases mOpt with
          | none =>
            have hunsat : ∀ v, modOf Γ v → ¬ ∀ i ∈ N, v i = true := fun v hv hall => by
              rcases HClause.eval_eq_true_iff.mp (hsp.2.1.mp rfl v hv) with ⟨_, h, _⟩ | ⟨i, hi, hvf⟩
              · exact absurd h List.not_mem_nil
              · rw [hall i hi] at hvf; contradiction
            have hrec := ih found cov; dsimp only
            rcases hr : alg3Step2 Γ c pIn Ds found cov with ⟨ok, st'⟩
            rw [hr] at hrec; dsimp only at hrec ⊢
            refine ⟨hrec.1.trans ?_,
              by have := hrec.2; rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; omega⟩
            constructor
            · intro h hor
              obtain ⟨j, hj, hcj, hjall⟩ := h (by
                rcases hor with hf | ⟨E, hE, v, hv, hvN⟩; · exact Or.inl hf
                · rcases List.mem_cons.mp hE with rfl | hE'
                  · exact absurd hvN (hunsat v hv)
                  · exact Or.inr ⟨E, hE', v, hv, hvN⟩)
              exact ⟨j, hj, hcj, fun E hE v hv hvN => (List.mem_cons.mp hE).elim
                (fun he => absurd (by subst he; exact hvN) (hunsat v hv)) (fun hE' => hjall E hE' v hv hvN)⟩
            · intro h hor
              obtain ⟨j, hj, hcj, hjall⟩ := h (hor.elim Or.inl fun ⟨E, hE, v, hv, hvN⟩ =>
                Or.inr ⟨E, List.mem_cons_of_mem _ hE, v, hv, hvN⟩)
              exact ⟨j, hj, hcj, fun E hE => hjall E (List.mem_cons_of_mem _ hE)⟩
          | some v₀ =>
            obtain ⟨hv₀M, hv₀N, hv₀min, _⟩ := hsp.2.2 v₀ rfl
            have hrec := ih true (fun j => cov j || !v₀ j); dsimp only
            rcases hr : alg3Step2 Γ c pIn Ds true (fun j => cov j || !v₀ j) with ⟨ok, st'⟩
            rw [hr] at hrec; dsimp only at hrec ⊢
            refine ⟨hrec.1.trans ?_,
              by have := hrec.2; rw [List.length_cons, Nat.add_mul Ds.length 1, Nat.one_mul]; omega⟩
            constructor
            · intro h _; obtain ⟨j, hj, hcov', hjall⟩ := h (Or.inl rfl)
              have ⟨hcj, hv₀j⟩ : cov j = false ∧ v₀ j = true := by
                cases hc : cov j <;> cases hv : v₀ j <;> simp [hc, hv] at hcov' ⊢
              exact ⟨j, hj, hcj, fun E hE v hv hvN => (List.mem_cons.mp hE).elim
                (fun he => hv₀min v hv (by subst he; exact hvN) j hv₀j) (fun hE' => hjall E hE' v hv hvN)⟩
            · intro h _
              obtain ⟨j, hj, hcj, hjall⟩ := h (Or.inr ⟨D, List.mem_cons_self .., v₀, hv₀M, hv₀N⟩)
              exact ⟨j, hj, by simp [hcj, hjall D (List.mem_cons_self ..) v₀ hv₀M hv₀N],
                fun E hE => hjall E (List.mem_cons_of_mem _ hE)⟩
      have hm2 := hst2_spec (sublistsOfLen c.neg α) false (allZeros n)
      rcases hr2 : alg3Step2 Γ c pIn (sublistsOfLen c.neg α) false (allZeros n) with ⟨ok2, st2⟩
      rw [hr2, sublistsOfLen_length] at hm2; dsimp only at hm2 ⊢
      have hD_equiv : ∀ v, modOf Γ v → (c.neg.countP (fun i => !v i) = α ↔
          ∃ D ∈ sublistsOfLen c.neg α, ∀ i ∈ complSublist c.neg D, v i = true) := fun v hv =>
        ⟨fun heq => by
          let D := c.neg.filter (fun i => !v i)
          have hDlen : D.length = α := by dsimp only [D]; rw [← List.countP_eq_length_filter]; exact heq
          refine ⟨D, mem_sublistsOfLen_iff.mpr ⟨List.filter_sublist, hDlen⟩, fun i hi => ?_⟩
          obtain ⟨hiN, hiND⟩ := mem_complSublist_iff.mp hi
          cases hvi : v i; exact absurd (List.mem_filter.mpr ⟨hiN, by simp [hvi]⟩) hiND; rfl,
         fun ⟨D, hD, hvN⟩ => by
          have hle : c.neg.countP (fun i => !v i) ≤ α := by
            rw [List.countP_eq_length_filter, ← (mem_sublistsOfLen_iff.mp hD).2]
            exact nodup_length_le_of_subset (hcwf.2.1.filter _) fun i hi => by
              obtain ⟨hiN, hvi⟩ := List.mem_filter.mp hi; by_cases hiD : i ∈ D; exact hiD
              have := hvN i (mem_complSublist_iff.mpr ⟨hiN, hiD⟩); rw [this] at hvi; contradiction
          have hge := h1 v hv; omega⟩
      refine ⟨hm2.1.trans ?_, ?_⟩
      · simp only [Bool.false_eq_true, false_or, allZeros, true_and]
        refine ⟨fun h => ⟨h1, fun ⟨v, hvM, hveq⟩ => ?_⟩, fun ⟨_, h2⟩ ⟨D, hD, v, hvM, hvN⟩ => ?_⟩
        · obtain ⟨D, hD, hvN⟩ := (hD_equiv v hvM).mp hveq
          obtain ⟨j, hjpIn, hjall⟩ := h ⟨D, hD, v, hvM, hvN⟩
          exact ⟨j, (List.mem_filter.mp hjpIn).1, fun u huM hueq => by
            obtain ⟨E, hE, huN⟩ := (hD_equiv u huM).mp hueq; exact hjall E hE u huM huN⟩
        · obtain ⟨j, hjP, hjall⟩ := h2 ⟨v, hvM, (hD_equiv v hvM).mpr ⟨D, hD, hvN⟩⟩
          have hjpIn : j ∈ pIn := List.mem_filter.mpr ⟨hjP, by
            by_cases hex : Γ.any (fun d => d.pos.contains j) = true; · exact hex
            · exfalso
              have hsp := hornMinModel_spec hΓwf hΓH (hcwf.2.1.sublist (complSublist_sublist c.neg D)) (allZeros n)
              cases hm : (hornMinModel Γ (complSublist c.neg D) (allZeros n)).1 with
              | none =>
                rcases HClause.eval_eq_true_iff.mp (hsp.2.1.mp hm v hvM) with ⟨_, h, _⟩ | ⟨i, hi, hvf⟩
                · exact absurd h List.not_mem_nil
                · rw [hvN i hi] at hvf; contradiction
              | some vMin =>
                obtain ⟨hvMinM, hvMinN, hvMin_min, _⟩ := hsp.2.2 vMin hm
                have hf := hornMinModel_false_of_not_pos hvMinM hvMinN hvMin_min
                  (fun hm => hcwf.2.2 j hjP (mem_complSublist_iff.mp hm).1)
                  (fun d hd hjd => hex (List.any_eq_true.mpr ⟨d, hd, contains_true_iff_mem.mpr hjd⟩))
                have ht := hjall vMin hvMinM ((hD_equiv vMin hvMinM).mpr ⟨D, hD, hvMinN⟩)
                rw [hf] at ht; contradiction⟩
          exact ⟨j, hjpIn, fun E hE u huM huN => hjall u huM ((hD_equiv u huM).mpr ⟨E, hE, huN⟩)⟩
      · have h2 := hm2.2; dsimp only [pIn] at h2 hpIn_le ⊢
        let W := 2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 3
        have ha := Nat.mul_le_mul_left (natChoose c.neg.length (α - 1))
          (show 2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2 ≤ W by dsimp only [W]; omega)
        have hb := Nat.mul_le_mul_left (natChoose c.neg.length α)
          (show 2 * Γ.normSize + 4 * Γ.length + 3 * c.neg.length + 2 ≤ W by dsimp only [W]; omega)
        have hc : (natChoose c.neg.length (α - 1) + natChoose c.neg.length α + 1) * W =
            natChoose c.neg.length (α - 1) * W + natChoose c.neg.length α * W + W := by
          simp only [Nat.add_mul, Nat.one_mul]
        dsimp only [W] at ha hb hc; omega

end PNP.MakinoOno12
