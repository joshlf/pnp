/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MakinoOno12HornIntExtCore

/-!
# Formula-Based Deduction Algorithms and Horn Envelope Structural Core

This module develops the zero-Mathlib (`ml = 0`) formula-based deduction algorithms and envelope
structural theorems of Kazuhisa Makino and Hirotaka Ono, *"Deductive Inference for the Interiors
and Exteriors of Horn Theories"*, *ACM Transactions on Computational Logic* **13**(3), Article 23,
pp. 1–16 (Aug 2012, `doi:10.1145/2287718.2287723`; `arXiv:0903.0422v1`), building directly over
`PNP.MakinoOno12HornIntExtCore`.

## Main Components

1. **Binomial Enumerators and Hamming Balls (`Section 1`):**
   - Structural `natChoose` / `chooseSum`, exact-length `sublistsOfLen`, at-most-length
     `sublistsAtMost`, `hammingBallList` of exact size `chooseSum n α ≤ (n + 1) ^ α`, and
     complement sublists `complSublist`.
2. **Linear-Time `Algorithm 1` (`Theorem 7`) and Dowling–Gallier Unit Propagation (`Section 2`):**
   - Factored linear-time worklist engine (`alg1Core`, `alg1`) proving **Theorem 7** in
     `O(‖Γ‖ + |Γ| + |c| + 1)` steps, plus its `α = 0` specialization (`hornMinModel`) computing
     Horn satisfiability and the unique minimal model of `Γ ∧ ⋀_{i ∈ N} x_i` in linear time.
3. **Repaired `Lemma 10` and Clocked `Theorem 11` (`Section 3`):**
   - Subtraction-free **Lemma 10** (`|S| + α ≥ |N(c)|`, `cnt + |N(c)| ≥ α + |S| + 1`) with the
     mandatory purely-negative prime implicate disjunct `Γ ⊨ ⋁_{i ∈ S} ¬x_i` (needed even when
     `P(c) ≠ ∅`), and clocked **Theorem 11** (`algExtFormula`).
4. **Horn Envelope Representation (`Proposition 18`) and Equation `(11)` (`Section 4`):**
   - Constructive proof of **Proposition 18** (`mod(σ_α(Γ)_e) = Cl_∧(⋃_{v ∈ char(Γ)} N_α(v))`)
     and Equation `(11)` characterizing `clAndList C ⊨ c` via the superset meet above `v^*`.
-/

namespace PNP.MakinoOno12

open PNP.BussK14

/-- Decidable predicate instance for `modOf Γ`. -/
instance instDecidableModOf {n : Nat} (Γ : CNF n) : DecidablePred (modOf Γ) :=
  fun v => inferInstanceAs (Decidable (Γ.eval v = true))

/-- Decidable instance for `entailsClause M c` whenever `M` is decidable. -/
instance instDecidableEntailsClause {n : Nat} (M : ModelSet n) [DecidablePred M] (c : HClause n) :
    Decidable (entailsClause M c) :=
  instDecidableForallBoolVec (fun v => M v → c.eval v = true)

/-! ## Section 1: Binomial Enumerators and Hamming Balls -/

/-- Binomial coefficient `C(m, k)` defined structurally without Mathlib. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => natChoose m (k + 1) + natChoose m k

/-- Cumulative binomial sum `∑_{p=0}^k C(m, p)`. -/
def chooseSum : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, k + 1 => chooseSum m (k + 1) + chooseSum m k

/-- `chooseSum m k ≤ (m + 1) ^ k`. -/
theorem chooseSum_le_pow : ∀ m k : Nat, chooseSum m k ≤ (m + 1) ^ k
  | _, 0 => by simp [chooseSum]
  | 0, k + 1 => by simp [chooseSum]
  | m + 1, k + 1 => by
    dsimp only [chooseSum]
    have h1 := chooseSum_le_pow m (k + 1)
    have h2 := chooseSum_le_pow m k
    have hstep : (m + 1) ^ (k + 1) + (m + 1) ^ k ≤ (m + 1 + 1) ^ (k + 1) := by
      have hm1 : (m + 1) ^ (k + 1) + (m + 1) ^ k = (m + 1 + 1) * (m + 1) ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm ((m + 1) ^ k) (m + 1), Nat.add_mul (m + 1) 1, Nat.one_mul]
      rw [hm1, Nat.pow_succ, Nat.mul_comm ((m + 1 + 1) ^ k) (m + 1 + 1)]
      exact Nat.mul_le_mul_left (m + 1 + 1) (Nat.pow_le_pow_left (by omega) k)
    omega

/-- All sublists of `L` of exact length `k`. -/
def sublistsOfLen {α : Type _} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: as, k + 1 => sublistsOfLen as (k + 1) ++ (sublistsOfLen as k).map (a :: ·)

/-- Exact length of `sublistsOfLen L k` is `natChoose L.length k`. -/
theorem sublistsOfLen_length {α : Type _} :
    ∀ (L : List α) (k : Nat), (sublistsOfLen L k).length = natChoose L.length k
  | [], 0 | _ :: _, 0 | [], _ + 1 => rfl
  | a :: as, k + 1 => by
    simp only [sublistsOfLen, List.length_append, List.length_map, List.length_cons,
      natChoose, sublistsOfLen_length as (k + 1), sublistsOfLen_length as k]

/-- Exact membership in `sublistsOfLen L k`. -/
theorem mem_sublistsOfLen_iff {α : Type _} :
    ∀ {L S : List α} {k : Nat}, S ∈ sublistsOfLen L k ↔ S.Sublist L ∧ S.length = k
  | [], S, 0 => by
    simp only [sublistsOfLen, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨List.Sublist.slnil, rfl⟩, fun ⟨hs, _⟩ => by cases hs; rfl⟩
  | _ :: _, S, 0 => by
    simp only [sublistsOfLen, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨List.nil_sublist _, rfl⟩,
      fun ⟨_, hl⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | [], _, _ + 1 => by
    simp only [sublistsOfLen, List.not_mem_nil, false_iff]
    rintro ⟨hs, hl⟩; cases hs; simp at hl
  | a :: as, S, k + 1 => by
    simp only [sublistsOfLen, List.mem_append, List.mem_map]
    refine ⟨fun h => ?_, fun ⟨hs, hl⟩ => ?_⟩
    · rcases h with h1 | ⟨T, hT, rfl⟩
      · obtain ⟨hs, hl⟩ := mem_sublistsOfLen_iff.mp h1; exact ⟨List.Sublist.cons a hs, hl⟩
      · obtain ⟨hs, hl⟩ := mem_sublistsOfLen_iff.mp hT; exact ⟨List.Sublist.cons_cons a hs, by simp [hl]⟩
    · cases hs with
      | cons _ hs' => exact Or.inl (mem_sublistsOfLen_iff.mpr ⟨hs', hl⟩)
      | cons_cons _ hs' =>
        simp only [List.length_cons] at hl; exact Or.inr ⟨_, mem_sublistsOfLen_iff.mpr ⟨hs', by omega⟩, rfl⟩

/-- All sublists of `L` of length at most `k`. -/
def sublistsAtMost {α : Type _} : List α → Nat → List (List α)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | a :: as, k + 1 => sublistsAtMost as (k + 1) ++ (sublistsAtMost as k).map (a :: ·)

/-- Exact length of `sublistsAtMost L k` is `chooseSum L.length k`. -/
theorem sublistsAtMost_length {α : Type _} :
    ∀ (L : List α) (k : Nat), (sublistsAtMost L k).length = chooseSum L.length k
  | [], 0 | [], _ + 1 | _ :: _, 0 => rfl
  | a :: as, k + 1 => by
    simp only [sublistsAtMost, List.length_append, List.length_map, List.length_cons,
      chooseSum, sublistsAtMost_length as (k + 1), sublistsAtMost_length as k]

/-- Exact membership in `sublistsAtMost L k`. -/
theorem mem_sublistsAtMost_iff {α : Type _} :
    ∀ {L S : List α} {k : Nat}, S ∈ sublistsAtMost L k ↔ S.Sublist L ∧ S.length ≤ k
  | [], S, _ => by
    simp only [sublistsAtMost, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨List.Sublist.slnil, Nat.zero_le _⟩, fun ⟨hs, _⟩ => by cases hs; rfl⟩
  | _ :: _, S, 0 => by
    simp only [sublistsAtMost, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨List.nil_sublist _, Nat.le_refl 0⟩,
      fun ⟨_, hl⟩ => List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)⟩
  | a :: as, S, k + 1 => by
    simp only [sublistsAtMost, List.mem_append, List.mem_map]
    refine ⟨fun h => ?_, fun ⟨hs, hl⟩ => ?_⟩
    · rcases h with h1 | ⟨T, hT, rfl⟩
      · obtain ⟨hs, hl⟩ := mem_sublistsAtMost_iff.mp h1; exact ⟨List.Sublist.cons a hs, hl⟩
      · obtain ⟨hs, hl⟩ := mem_sublistsAtMost_iff.mp hT; exact ⟨List.Sublist.cons_cons a hs, Nat.succ_le_succ hl⟩
    · cases hs with
      | cons _ hs' => exact Or.inl (mem_sublistsAtMost_iff.mpr ⟨hs', hl⟩)
      | cons_cons _ hs' =>
        simp only [List.length_cons] at hl; exact Or.inr ⟨_, mem_sublistsAtMost_iff.mpr ⟨hs', by omega⟩, rfl⟩

/-- Computable enumerator of the Hamming `α`-ball `N_α(v)`. -/
def hammingBallList (n α : Nat) (v : BoolVec n) : List (BoolVec n) :=
  (sublistsAtMost (List.finRange n) α).map (flipSet v)

/-- Length of `hammingBallList n α v` is `chooseSum n α ≤ (n + 1) ^ α`. -/
theorem hammingBallList_length (n α : Nat) (v : BoolVec n) :
    (hammingBallList n α v).length = chooseSum n α := by
  simp [hammingBallList, sublistsAtMost_length, List.length_finRange]

/-- Exact membership in `hammingBallList n α v`. -/
theorem mem_hammingBallList_iff {n α : Nat} {v w : BoolVec n} :
    w ∈ hammingBallList n α v ↔ hammingDist v w ≤ α := by
  dsimp only [hammingBallList]; rw [List.mem_map]
  refine ⟨fun ⟨S, hS, hEq⟩ => ?_, fun hd => ?_⟩
  · subst hEq; obtain ⟨hsub, hlen⟩ := mem_sublistsAtMost_iff.mp hS
    rw [hammingDist_flipSet v ((List.nodup_finRange n).sublist hsub)]; exact hlen
  · let S := (List.finRange n).filter (fun i => v i != w i)
    have hlen : S.length ≤ α := by dsimp only [S]; rw [← List.countP_eq_length_filter]; exact hd
    exact ⟨S, mem_sublistsAtMost_iff.mpr ⟨List.filter_sublist, hlen⟩, flipSet_diff_eq v w⟩

/-- Complement sublist `L \ D`. -/
def complSublist {n : Nat} (L D : List (Fin n)) : List (Fin n) :=
  L.filter (fun i => !D.contains i)

/-- Exact membership in `complSublist L D`. -/
theorem mem_complSublist_iff {n : Nat} {L D : List (Fin n)} {i : Fin n} :
    i ∈ complSublist L D ↔ i ∈ L ∧ i ∉ D := by
  dsimp only [complSublist]; rw [List.mem_filter]
  exact ⟨fun ⟨hL, hD⟩ => ⟨hL, fun hm => by rw [contains_true_iff_mem.mpr hm] at hD; contradiction⟩,
    fun ⟨hL, hD⟩ => ⟨hL, by cases hc : D.contains i; rfl; exact absurd (contains_true_iff_mem.mp hc) hD⟩⟩

/-- Length identity for `complSublist L D` when `D.Sublist L` and `L.Nodup`. -/
theorem complSublist_length_add {n : Nat} {L D : List (Fin n)}
    (hL : L.Nodup) (hsub : D.Sublist L) :
    (complSublist L D).length + D.length = L.length := by
  have h1 := countP_add_compl (fun i => D.contains i) L
  have hfilt : L.countP (fun i => D.contains i) = D.length := by
    rw [List.countP_eq_length_filter]
    have ha := nodup_length_le_of_subset (hL.filter _) (l₂ := D)
      (fun x hx => contains_true_iff_mem.mp (List.mem_filter.mp hx).2)
    have hb := nodup_length_le_of_subset (hL.sublist hsub)
      (l₂ := L.filter (fun i => D.contains i))
      (fun x hx => List.mem_filter.mpr ⟨hsub.subset hx, contains_true_iff_mem.mpr hx⟩)
    omega
  dsimp only [complSublist]; rw [← List.countP_eq_length_filter]; omega

/-! ## Section 2: Linear-Time Algorithm 1 (Theorem 7) and Dowling–Gallier Unit Propagation -/

/-- Generic single-entry update lemma for sums over duplicate-free lists. -/
private theorem sum_map_update_nodup {α : Type _} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (f : α → Nat) (a : α) (v : Nat) :
    (L.map (fun x => if x = a then v else f x)).sum + (if a ∈ L then f a else 0) =
      (L.map f).sum + (if a ∈ L then v else 0) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hba : b = a
    · subst hba
      have h := ih hbs; simp [hb] at h ⊢; omega
    · simp only [ite_false_of hba]; have h := ih hbs
      by_cases ha : a ∈ bs
      · simp [ha] at h ⊢; omega
      · have hne : a ≠ b := Ne.symm hba
        simp [ha, hne] at h ⊢; omega

/-- Generic single-entry update lemma for `countP` over duplicate-free lists. -/
private theorem countP_update_nodup {α : Type _} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (p : α → Bool) (a : α) (b : Bool) :
    L.countP (fun x => if x = a then b else p x) + (if a ∈ L ∧ p a = true then 1 else 0) =
      L.countP p + (if a ∈ L ∧ b = true then 1 else 0) := by
  have h := sum_map_update_nodup L hL (fun x => if p x then 1 else 0) a (if b then 1 else 0)
  have h1 : ∀ (q : α → Bool) (M : List α), (M.map (fun x => if q x then 1 else 0)).sum = M.countP q := by
    intro q M; induction M with | nil => rfl | cons x xs ih => simp [List.countP_cons, ih]; cases q x <;> simp <;> omega
  have h2 : (L.map (fun x => if x = a then (if b then 1 else 0) else (if p x then 1 else 0))) =
      L.map (fun x => if (if x = a then b else p x) then 1 else 0) :=
    List.map_congr_left fun x _ => by by_cases hxa : x = a <;> simp [hxa]
  rw [h2, h1, h1] at h
  by_cases ha : a ∈ L
  · rw [ite_true_of ha] at h
    cases hp : p a <;> cases b <;> simp [ha, hp] at h ⊢ <;> omega
  · rw [ite_false_of ha] at h
    simp [ha] at h ⊢; omega

/-- Clause indices in `Γ` where variable `i` occurs negatively. -/
def negOccs {n : Nat} (Γ : CNF n) (i : Fin n) : List Nat :=
  (List.range Γ.length).filter (fun k =>
    match Γ[k]? with | some d => d.neg.contains i | none => false)

/-- Membership characterization of `negOccs`. -/
theorem mem_negOccs_iff {n : Nat} {Γ : CNF n} {i : Fin n} {k : Nat} :
    k ∈ negOccs Γ i ↔ ∃ d, Γ[k]? = some d ∧ i ∈ d.neg := by
  dsimp only [negOccs]; rw [List.mem_filter, List.mem_range]
  refine ⟨fun ⟨_, hm⟩ => ?_, fun ⟨d, hget, hi⟩ => ?_⟩
  · cases hget : Γ[k]? with
    | none => rw [hget] at hm; contradiction
    | some d => rw [hget] at hm; exact ⟨d, rfl, contains_true_iff_mem.mp hm⟩
  · have hk : k < Γ.length := by
      cases hlt : decide (k < Γ.length)
      · have := List.getElem?_eq_none (l := Γ) (i := k) (by simp at hlt; omega)
        rw [this] at hget; contradiction
      · exact of_decide_eq_true hlt
    exact ⟨hk, by rw [hget]; exact contains_true_iff_mem.mpr hi⟩

/-- Total length of all occurrence lists `negOccs Γ i` is bounded by `‖Γ‖`. -/
theorem sum_negOccs_le {n : Nat} (Γ : CNF n) :
    ((List.finRange n).map (fun i => (negOccs Γ i).length)).sum ≤ Γ.normSize := by
  suffices h : ∀ (m : Nat),
      ((List.finRange n).map (fun i => ((List.range m).filter (fun k =>
        match Γ[k]? with | some d => d.neg.contains i | none => false)).length)).sum ≤
      ((List.range m).map (fun k =>
        match Γ[k]? with | some d => d.neg.length | none => 0)).sum by
    have hm := h Γ.length
    have hnorm : ∀ (Δ : CNF n), ((List.range Δ.length).map (fun k =>
        match Δ[k]? with | some d => d.neg.length | none => 0)).sum ≤ Δ.normSize := by
      intro Δ; induction Δ with
      | nil => simp [CNF.normSize]
      | cons d ds ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hcomp : ((List.range ds.length).map
            ((fun k => match (d :: ds)[k]? with | some e => e.neg.length | none => 0) ∘ Nat.succ)) =
            (List.range ds.length).map (fun k => match ds[k]? with | some e => e.neg.length | none => 0) :=
          List.map_congr_left fun k _ => rfl
        rw [hcomp]
        simp only [List.getElem?_cons_zero, CNF.normSize, List.map_cons, List.sum_cons,
          HClause.size] at ih ⊢
        omega
    exact Nat.le_trans hm (hnorm Γ)
  intro m; induction m with
  | zero =>
    have hz : ∀ (A : List (Fin n)), (A.map (fun _ => 0)).sum = 0 := fun A => by
      induction A with | nil => rfl | cons _ _ iha => simp [iha]
    simp [hz]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have hsplit : ∀ (p : Nat → Fin n → Bool) (A : List (Fin n)),
        (A.map (fun i => ((List.range m ++ [m]).filter (fun k => p k i)).length)).sum =
        (A.map (fun i => ((List.range m).filter (fun k => p k i)).length)).sum +
        (A.filter (fun i => p m i)).length := by
      intro p A; induction A with
      | nil => simp
      | cons a as iha =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons,
          iha, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        cases p m a <;> simp <;> omega
    have hs := hsplit (fun k i => match Γ[k]? with | some d => d.neg.contains i | none => false)
      (List.finRange n)
    have hle : ((List.finRange n).filter (fun i =>
        match Γ[m]? with | some d => d.neg.contains i | none => false)).length ≤
        (match Γ[m]? with | some d => d.neg.length | none => 0) := by
      cases hget : Γ[m]? with
      | none => simp
      | some d =>
        exact nodup_length_le_of_subset ((List.nodup_finRange n).filter _) (l₂ := d.neg)
          (fun x hx => contains_true_iff_mem.mp (List.mem_filter.mp hx).2)
    omega

/-- Result record of the clocked linear-time worklist engine (`Algorithm 1` & Dowling–Gallier). -/
structure Alg1Result (n : Nat) where
  entailed : Bool
  closure : BoolVec n
  pHits : Nat
  steps : Nat

/-- Single-clause threshold trigger shared by initial scan and occurrence-list propagation. -/
def alg1Trigger {n : Nat} (inP : BoolVec n) (α r : Nat) (d : HClause n)
    (queued : BoolVec n) (Q : List (Fin n)) : Bool × BoolVec n × List (Fin n) :=
  if r < α then (true, queued, Q)
  else if r = α then
    match d.pos with
    | [] => (true, queued, Q)
    | j :: _ =>
      if inP j then (true, queued, Q)
      else if queued j then (false, queued, Q)
      else (false, vecSet queued j true, j :: Q)
  else (false, queued, Q)

/-- Process occurrence list `ks` when popping variable `i`. -/
def alg1ScanOcc {n : Nat} (Γ : CNF n) (inP : BoolVec n) (α : Nat) :
    List Nat → (Nat → Nat) → BoolVec n → List (Fin n) → Nat →
      Bool × (Nat → Nat) × BoolVec n × List (Fin n) × Nat
  | [], rem, queued, Q, steps => (false, rem, queued, Q, steps)
  | k :: ks, rem, queued, Q, steps =>
    let r := rem k - 1
    let rem' := fun k' => if k' = k then r else rem k'
    match Γ[k]? with
    | none => alg1ScanOcc Γ inP α ks rem' queued Q (steps + 1)
    | some d =>
      let (hit, queued', Q') := alg1Trigger inP α r d queued Q
      if hit then (true, rem', queued', Q', steps + 1)
      else alg1ScanOcc Γ inP α ks rem' queued' Q' (steps + 1)

/-- Main queue loop of `Algorithm 1`. -/
def alg1Loop {n : Nat} (Γ : CNF n) (inP trackP : BoolVec n) (α : Nat) :
    Nat → (Nat → Nat) → BoolVec n → BoolVec n → List (Fin n) → Nat → Nat → Alg1Result n
  | 0, _, proc, _, _, pHits, steps => ⟨false, proc, pHits, steps⟩
  | _ + 1, _, proc, _, [], pHits, steps => ⟨false, proc, pHits, steps⟩
  | fuel + 1, rem, proc, queued, i :: Q, pHits, steps =>
    let proc' := vecSet proc i true
    let pHits' := if trackP i then pHits + 1 else pHits
    let (hit, rem', queued', Q', steps') := alg1ScanOcc Γ inP α (negOccs Γ i) rem queued Q (steps + 1)
    if hit then ⟨true, proc', pHits', steps'⟩
    else alg1Loop Γ inP trackP α fuel rem' proc' queued' Q' pHits' steps'

/-- Initial single-pass clause scan over `Γ`. -/
def alg1InitClauses {n : Nat} (inP : BoolVec n) (α : Nat) :
    CNF n → BoolVec n → List (Fin n) → Nat → Bool × BoolVec n × List (Fin n) × Nat
  | [], queued, Q, steps => (false, queued, Q, steps)
  | d :: ds, queued, Q, steps =>
    let (hit, queued', Q') := alg1Trigger inP α d.neg.length d queued Q
    if hit then (true, queued', Q', steps + 1)
    else alg1InitClauses inP α ds queued' Q' (steps + 1)

/-- Enqueue initial negative literals `c.neg` without duplicates. -/
def alg1Enqueue {n : Nat} :
    List (Fin n) → BoolVec n → List (Fin n) → Nat → BoolVec n × List (Fin n) × Nat
  | [], queued, Q, steps => (queued, Q, steps)
  | i :: is, queued, Q, steps =>
    if queued i then alg1Enqueue is queued Q (steps + 1)
    else alg1Enqueue is (vecSet queued i true) (i :: Q) (steps + 1)

/-- Clocked linear-time worklist engine unifying **Algorithm 1** and Dowling–Gallier propagation. -/
def alg1Core {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) (trackP : BoolVec n) :
    Alg1Result n :=
  let inP : BoolVec n := fun i => c.pos.contains i
  let st0 := Γ.normSize + Γ.length + c.pos.length
  let (hit0, queued0, Q0, st1) := alg1InitClauses inP α Γ (allZeros n) [] st0
  if hit0 then ⟨true, allZeros n, 0, st1⟩
  else
    let (queued1, Q1, st2) := alg1Enqueue c.neg queued0 Q0 st1
    let rem0 : Nat → Nat := fun k => match Γ[k]? with | some d => d.neg.length | none => 0
    alg1Loop Γ inP trackP α (n + 1) rem0 (allZeros n) queued1 Q1 0 st2

/-- **Algorithm 1 (`Deduction-Interior-from-Horn-Theory`)** deciding `σ_{-α}(Γ) ⊨ c`. -/
def alg1 {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) : Alg1Result n :=
  alg1Core Γ c α (allZeros n)

/-- Remaining occurrence potential `∑_{proc i = false} |negOccs Γ i|`. -/
private def remOccPot {n : Nat} (Γ : CNF n) (proc : BoolVec n) : Nat :=
  ((List.finRange n).map (fun i => if proc i then 0 else (negOccs Γ i).length)).sum

/-- Number of clauses still strictly above threshold `α`. -/
private def remUntrig {n : Nat} (Γ : CNF n) (rem : Nat → Nat) (α : Nat) : Nat :=
  (List.range Γ.length).countP (fun k => decide (α < rem k))

/-- Soundness step when a Horn clause `d ∈ Γ` has `|N(d) \ proc| ≤ α`. -/
private theorem horn_force_step {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} {proc : BoolVec n}
    (hsound : ∀ i, proc i = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v i = true)
    {d : HClause n} (hd : d ∈ Γ) {v : BoolVec n}
    (hv : interior α (modOf Γ) v) (hcf : c.eval v = false) :
    (d.neg.countP (fun i => !proc i) < α → False) ∧
    (d.neg.countP (fun i => !proc i) = α → ∃ j, d.pos = [j] ∧ v j = true ∧ j ∉ c.pos) := by
  have hdv := (interior_clause_iff_countTrueLits (hΓwf d hd) α v).mp
    ((interior_modOf_iff_all α Γ v).mp hv d hd)
  have hneg_le : d.neg.countP (fun i => !v i) ≤ d.neg.countP (fun i => !proc i) :=
    countP_mono (fun i hvi => by
      cases hpi : proc i; rfl; rw [hsound i hpi v hv hcf] at hvi; contradiction) d.neg
  have hpos_le : d.pos.countP (fun i => v i) ≤ 1 := Nat.le_trans List.countP_le_length (hΓH d hd)
  dsimp only [countTrueLits] at hdv
  refine ⟨fun hlt => by omega, fun heq => ?_⟩
  cases hp : d.pos with
  | nil => rw [hp] at hdv; simp at hdv; omega
  | cons j js =>
    have hjs : js = [] := by
      have hlen : d.pos.length ≤ 1 := hΓH d hd; rw [hp] at hlen
      cases js with | nil => rfl | cons _ _ => simp at hlen
    subst hjs
    have hvj : v j = true := by
      rw [hp, List.countP_cons, List.countP_nil] at hdv
      cases h : v j; rw [h] at hdv; simp at hdv; omega; rfl
    have hnotP : j ∉ c.pos := fun hj => by
      have := (HClause.eval_eq_false_iff.mp hcf).1 j hj; rw [hvj] at this; contradiction
    exact ⟨j, rfl, hvj, hnotP⟩

/-- Unified specification of `alg1Trigger`. -/
private theorem alg1Trigger_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α r : Nat} {d : HClause n} (hd : d ∈ Γ)
    {proc queued : BoolVec n} {Q : List (Fin n)}
    (hr : r = d.neg.countP (fun u => !proc u))
    (hsound_p : ∀ u, proc u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true)
    (hq_nd : Q.Nodup) (hq_iff : ∀ u, queued u = true ↔ proc u = true ∨ u ∈ Q)
    (hpd : ∀ u, proc u = true → u ∉ Q) (hdp : ∀ u ∈ c.pos, queued u = false)
    (hsound_q : ∀ u, queued u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) :
    let res := alg1Trigger (fun u => c.pos.contains u) α r d queued Q
    (res.1 = true → entailsClause (interior α (modOf Γ)) c) ∧
    (res.1 = false →
      α ≤ r ∧
      (r = α → ∃ j, d.pos = [j] ∧ res.2.1 j = true ∧ j ∉ c.pos) ∧
      res.2.2.Nodup ∧
      (∀ u, res.2.1 u = true ↔ proc u = true ∨ u ∈ res.2.2) ∧
      (∀ u, proc u = true → u ∉ res.2.2) ∧
      (∀ u ∈ c.pos, res.2.1 u = false) ∧
      (∀ u, queued u = true → res.2.1 u = true) ∧
      (∀ u, res.2.1 u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) ∧
      res.2.2.length ≤ Q.length + (if r = α then 1 else 0)) := by
  dsimp only [alg1Trigger]
  by_cases hlt : r < α
  · rw [ite_true_of hlt]
    refine ⟨fun _ v hv => ?_, fun h => by contradiction⟩
    dsimp only [modOfClause]; cases hc : c.eval v
    · exact absurd (hr ▸ hlt) (horn_force_step hΓwf hΓH hsound_p hd hv hc).1
    · rfl
  · rw [ite_false_of hlt]
    by_cases heq : r = α
    · rw [ite_true_of heq]
      cases hpos : d.pos with
      | nil =>
        refine ⟨fun _ v hv => ?_, fun h => by contradiction⟩
        dsimp only [modOfClause]; cases hc : c.eval v
        · obtain ⟨_, hj, _⟩ := (horn_force_step hΓwf hΓH hsound_p hd hv hc).2 (hr ▸ heq)
          rw [hpos] at hj; contradiction
        · rfl
      | cons j js =>
        have hjs : js = [] := by
          have hlen : d.pos.length ≤ 1 := hΓH d hd; rw [hpos] at hlen
          cases js with | nil => rfl | cons _ _ => simp at hlen
        subst hjs
        dsimp only
        by_cases hinP : c.pos.contains j = true
        · rw [ite_true_of hinP]
          refine ⟨fun _ v hv => ?_, fun h => by contradiction⟩
          dsimp only [modOfClause]; cases hc : c.eval v
          · obtain ⟨j', hj', _, hnotP⟩ :=
              (horn_force_step hΓwf hΓH hsound_p hd hv hc).2 (hr ▸ heq)
            rw [hpos] at hj'; cases hj'; exact absurd (contains_true_iff_mem.mp hinP) hnotP
          · rfl
        · rw [ite_false_of hinP]
          have hnotP : j ∉ c.pos := fun hm => hinP (contains_true_iff_mem.mpr hm)
          by_cases hqj : queued j = true
          · rw [ite_true_of hqj]
            exact ⟨fun h => by contradiction, fun _ =>
              ⟨by omega, fun _ => ⟨j, rfl, hqj, hnotP⟩, hq_nd, hq_iff, hpd, hdp,
               fun _ h => h, hsound_q, by simp⟩⟩
          · rw [ite_false_of hqj]
            have hjp : proc j = false := by
              cases h : proc j; rfl; exact absurd ((hq_iff j).mpr (Or.inl h)) hqj
            have hjQ : j ∉ Q := fun hm => hqj ((hq_iff j).mpr (Or.inr hm))
            refine ⟨fun h => by contradiction, fun _ =>
              ⟨by omega, fun _ => ⟨j, rfl, by simp [vecSet], hnotP⟩,
               List.nodup_cons.mpr ⟨hjQ, hq_nd⟩,
               fun u => by by_cases huj : u = j; subst huj; simp [vecSet]; simp [vecSet, hq_iff u, huj],
               fun u hu hm => by
                 rcases List.mem_cons.mp hm with rfl | hm'
                 · rw [hjp] at hu; contradiction
                 · exact hpd u hu hm',
               fun u hu => by have hne : u ≠ j := fun h => hnotP (h ▸ hu); simp [vecSet, hne, hdp u hu],
               fun u hu => by by_cases huj : u = j; subst huj; simp [vecSet]; simp [vecSet, huj, hu],
               fun u hu v hv hcf => by
                 by_cases huj : u = j
                 · subst huj
                   obtain ⟨j', hj', hvj', _⟩ :=
                     (horn_force_step hΓwf hΓH hsound_p hd hv hcf).2 (hr ▸ heq)
                   rw [hpos] at hj'; cases hj'; exact hvj'
                 · simp only [vecSet, ite_false_of huj] at hu; exact hsound_q u hu v hv hcf,
               by simp [heq]⟩⟩
    · rw [ite_false_of heq]
      exact ⟨fun h => by contradiction, fun _ =>
        ⟨by omega, fun h => absurd h heq, hq_nd, hq_iff, hpd, hdp, fun _ h => h, hsound_q,
         by simp [heq]⟩⟩

/-- Loop invariant for `alg1Loop`. -/
private structure Alg1Inv {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) (trackP : BoolVec n)
    (rem : Nat → Nat) (proc queued : BoolVec n) (Q : List (Fin n)) (pHits : Nat) : Prop where
  q_nodup : Q.Nodup
  queued_iff : ∀ i, queued i = true ↔ proc i = true ∨ i ∈ Q
  proc_disj_q : ∀ i, proc i = true → i ∉ Q
  disj_pos : ∀ i ∈ c.pos, queued i = false
  rem_eq : ∀ k d, Γ[k]? = some d → rem k = d.neg.countP (fun i => !proc i)
  ge_alpha : ∀ k d, Γ[k]? = some d → α ≤ rem k
  eq_alpha_q : ∀ k d, Γ[k]? = some d → rem k = α →
    ∃ j, d.pos = [j] ∧ queued j = true ∧ j ∉ c.pos
  sound_q : ∀ i, queued i = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v i = true
  pHits_eq : pHits = countFin (fun i => proc i && trackP i)

/-- Specification of `alg1ScanOcc`. -/
private theorem alg1ScanOcc_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} (i : Fin n) {proc : BoolVec n} (hpi : proc i = false)
    (hsound_p : ∀ u, vecSet proc i true u = true →
      ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true)
    (ks : List Nat) (hks_nd : ks.Nodup) (hks_in : ∀ k ∈ ks, ∃ d, Γ[k]? = some d ∧ i ∈ d.neg)
    (rem : Nat → Nat) (queued : BoolVec n) (Q : List (Fin n)) (steps : Nat)
    (hq_nd : Q.Nodup)
    (hq_iff : ∀ u, queued u = true ↔ vecSet proc i true u = true ∨ u ∈ Q)
    (hpd : ∀ u, vecSet proc i true u = true → u ∉ Q) (hdp : ∀ u ∈ c.pos, queued u = false)
    (hrem : ∀ k d, Γ[k]? = some d →
      rem k = d.neg.countP (fun u => !(if k ∈ ks then proc else vecSet proc i true) u))
    (hge : ∀ k d, Γ[k]? = some d → α ≤ rem k)
    (heq_q : ∀ k d, Γ[k]? = some d → rem k = α → ∃ j, d.pos = [j] ∧ queued j = true ∧ j ∉ c.pos)
    (hsound_q : ∀ u, queued u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) :
    let res := alg1ScanOcc Γ (fun u => c.pos.contains u) α ks rem queued Q steps
    res.2.2.2.2 ≤ steps + ks.length ∧
    (res.1 = true → entailsClause (interior α (modOf Γ)) c) ∧
    (res.1 = false →
      res.2.2.2.1.Nodup ∧
      (∀ u, res.2.2.1 u = true ↔ vecSet proc i true u = true ∨ u ∈ res.2.2.2.1) ∧
      (∀ u, vecSet proc i true u = true → u ∉ res.2.2.2.1) ∧
      (∀ u ∈ c.pos, res.2.2.1 u = false) ∧
      (∀ u, queued u = true → res.2.2.1 u = true) ∧
      (∀ k d, Γ[k]? = some d → res.2.1 k = d.neg.countP (fun u => !vecSet proc i true u)) ∧
      (∀ k d, Γ[k]? = some d → α ≤ res.2.1 k) ∧
      (∀ k d, Γ[k]? = some d → res.2.1 k = α →
        ∃ j, d.pos = [j] ∧ res.2.2.1 j = true ∧ j ∉ c.pos) ∧
      (∀ u, res.2.2.1 u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) ∧
      res.2.2.2.1.length + remUntrig Γ res.2.1 α ≤ Q.length + remUntrig Γ rem α) := by
  induction ks generalizing rem queued Q steps with
  | nil =>
    dsimp only [alg1ScanOcc]
    exact ⟨by omega, fun h => by contradiction, fun _ =>
      ⟨hq_nd, hq_iff, hpd, hdp, fun _ h => h, fun k d hk => by simpa using hrem k d hk,
       hge, heq_q, hsound_q, by omega⟩⟩
  | cons k ks ih =>
    obtain ⟨hk_not, hks_nd'⟩ := List.nodup_cons.mp hks_nd
    obtain ⟨dk, hdk, hik⟩ := hks_in k (List.mem_cons_self ..)
    have hdk_mem : dk ∈ Γ := List.mem_of_getElem? hdk
    have hk_lt : k < Γ.length := by
      cases hlt : decide (k < Γ.length)
      · have := List.getElem?_eq_none (l := Γ) (i := k) (by simp at hlt; omega)
        rw [this] at hdk; contradiction
      · exact of_decide_eq_true hlt
    have hdec : dk.neg.countP (fun u => !vecSet proc i true u) + 1 = rem k := by
      have hr := hrem k dk hdk; rw [ite_true_of (List.mem_cons_self ..)] at hr; rw [hr]
      have hupd := countP_update_nodup dk.neg (hΓwf dk hdk_mem).2.1 (fun u => !proc u) i false
      have hcongr : dk.neg.countP (fun u => !vecSet proc i true u) =
          dk.neg.countP (fun u => if u = i then false else !proc u) :=
        countP_congr fun u _ => by dsimp only [vecSet]; by_cases hui : u = i <;> simp [hui]
      rw [← hcongr, ite_true_of ⟨hik, by simp [hpi]⟩, ite_false_of (by simp)] at hupd; exact hupd
    let r := rem k - 1
    let rem' := fun k' => if k' = k then r else rem k'
    have hr_eq : r = dk.neg.countP (fun u => !vecSet proc i true u) := by omega
    have htrig := alg1Trigger_spec hΓwf hΓH (c := c) (α := α) (r := r) hdk_mem hr_eq
      hsound_p hq_nd hq_iff hpd hdp hsound_q
    dsimp only [alg1ScanOcc]; rw [hdk]; dsimp only
    rcases htr : alg1Trigger (fun u => c.pos.contains u) α (rem k - 1) dk queued Q with
      ⟨hit, queued', Q'⟩
    have htr' : alg1Trigger (fun u => c.pos.contains u) α r dk queued Q = (hit, queued', Q') := htr
    rw [htr'] at htrig
    cases hit
    · dsimp only; rw [ite_false_of Bool.false_ne_true]
      obtain ⟨hge_r, heq_r, t_nd, t_iff, t_pd, t_dp, t_mono, t_snd, t_len⟩ := htrig.2 rfl
      have hrem' : ∀ k' d, Γ[k']? = some d →
          rem' k' = d.neg.countP (fun u => !(if k' ∈ ks then proc else vecSet proc i true) u) := by
        intro k' d hk'
        by_cases heqk : k' = k
        · subst heqk; rw [hdk] at hk'; cases hk'; dsimp only [rem']
          rw [ite_true_of rfl, ite_false_of hk_not, hr_eq]
        · dsimp only [rem']; rw [ite_false_of heqk]; have hr0 := hrem k' d hk'
          by_cases hm : k' ∈ ks
          · rw [ite_true_of (List.mem_cons_of_mem _ hm)] at hr0; rw [ite_true_of hm]; exact hr0
          · rw [ite_false_of (fun h => hm ((List.mem_cons.mp h).resolve_left heqk))] at hr0
            rw [ite_false_of hm]; exact hr0
      have hge' : ∀ k' d, Γ[k']? = some d → α ≤ rem' k' := fun k' d hk' => by
        dsimp only [rem']; by_cases heqk : k' = k
        · rw [ite_true_of heqk]; exact hge_r
        · rw [ite_false_of heqk]; exact hge k' d hk'
      have heq_q' : ∀ k' d, Γ[k']? = some d → rem' k' = α →
          ∃ j, d.pos = [j] ∧ queued' j = true ∧ j ∉ c.pos := fun k' d hk' hrk' => by
        dsimp only [rem'] at hrk'
        by_cases heqk : k' = k
        · subst heqk; rw [hdk] at hk'; cases hk'; rw [ite_true_of rfl] at hrk'; exact heq_r hrk'
        · rw [ite_false_of heqk] at hrk'
          obtain ⟨j, hdp', hqj', hjP⟩ := heq_q k' d hk' hrk'
          exact ⟨j, hdp', t_mono j hqj', hjP⟩
      have huntrig : remUntrig Γ rem' α + (if r = α then 1 else 0) = remUntrig Γ rem α := by
        dsimp only [remUntrig]
        have hu := countP_update_nodup (List.range Γ.length) List.nodup_range
          (fun k' => decide (α < rem k')) k (decide (α < r))
        have hcg : (List.range Γ.length).countP (fun k' => decide (α < rem' k')) =
            (List.range Γ.length).countP (fun k' => if k' = k then decide (α < r) else decide (α < rem k')) :=
          countP_congr fun k' _ => by dsimp only [rem']; by_cases heqk : k' = k <;> simp [heqk]
        rw [hcg]; have hkm : k ∈ List.range Γ.length := List.mem_range.mpr hk_lt
        have hpos : α < rem k := by omega
        rw [ite_true_of ⟨hkm, decide_eq_true hpos⟩] at hu
        by_cases heqr : r = α
        · rw [ite_false_of (by simp [heqr])] at hu; rw [ite_true_of heqr]; omega
        · rw [ite_true_of ⟨hkm, decide_eq_true (by omega)⟩] at hu; rw [ite_false_of heqr]; omega
      have hrec := ih hks_nd' (fun x hx => hks_in x (List.mem_cons_of_mem _ hx))
        rem' queued' Q' (steps + 1) t_nd t_iff t_pd t_dp hrem' hge' heq_q' t_snd
      have hrec_st := hrec.1
      dsimp only [rem', r] at hrec_st
      refine ⟨by simp only [List.length_cons]; omega, hrec.2.1, fun hf => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hrec.2.2 hf
      dsimp only [rem', r] at huntrig t_len a10
      exact ⟨a1, a2, a3, a4, fun u hu => a5 u (t_mono u hu), a6, a7, a8, a9, by omega⟩
    · dsimp only; rw [ite_true_of rfl]
      exact ⟨by simp only [List.length_cons]; omega, fun _ => htrig.1 rfl, fun h => by contradiction⟩

/-- Full specification of `alg1Loop`. -/
private theorem alg1Loop_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} (trackP : BoolVec n) (fuel : Nat)
    (rem : Nat → Nat) (proc queued : BoolVec n) (Q : List (Fin n)) (pHits steps : Nat)
    (hfuel : countFin (fun i => !proc i) < fuel)
    (hinv : Alg1Inv Γ c α trackP rem proc queued Q pHits)
    (hneg_q : ∀ i ∈ c.neg, queued i = true) :
    let res := alg1Loop Γ (fun i => c.pos.contains i) trackP α fuel rem proc queued Q pHits steps
    res.steps ≤ steps + Q.length + remUntrig Γ rem α + remOccPot Γ proc ∧
    (res.entailed = true ↔ entailsClause (interior α (modOf Γ)) c) ∧
    (res.entailed = false →
      interior α (modOf Γ) res.closure ∧ c.eval res.closure = false ∧
      (∀ v, interior α (modOf Γ) v → c.eval v = false → vecLe res.closure v) ∧
      res.pHits = countFin (fun i => res.closure i && trackP i)) := by
  induction fuel generalizing rem proc queued Q pHits steps with
  | zero => omega
  | succ f ih =>
    cases Q with
    | nil =>
      dsimp only [alg1Loop]
      have hpeq : ∀ i, proc i = queued i := fun i => by
        cases hqi : queued i
        · cases hpi : proc i; rfl
          have := (hinv.queued_iff i).mpr (Or.inl hpi); rw [hqi] at this; contradiction
        · rcases (hinv.queued_iff i).mp hqi with hpi | hmem
          · exact hpi
          · exact absurd hmem List.not_mem_nil
      have hcf : c.eval proc = false := HClause.eval_eq_false_iff.mpr
        ⟨fun i hi => by rw [hpeq]; exact hinv.disj_pos i hi,
         fun i hi => by rw [hpeq]; exact hneg_q i hi⟩
      have hint : interior α (modOf Γ) proc := (interior_modOf_iff_all α Γ proc).mpr fun d hd => by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hd
        have hget' : Γ[k]? = some d := by rw [List.getElem?_eq_getElem hk, hget]
        rw [interior_clause_iff_countTrueLits (hΓwf d hd)]
        have hrem := hinv.rem_eq k d hget'; have hge := hinv.ge_alpha k d hget'
        dsimp only [countTrueLits]
        by_cases heq : rem k = α
        · obtain ⟨j, hdp, hqj, _⟩ := hinv.eq_alpha_q k d hget' heq
          have hpj : proc j = true := by rw [hpeq]; exact hqj
          rw [hdp, List.countP_cons, List.countP_nil, hpj]; simp; omega
        · omega
      exact ⟨by omega,
        ⟨fun h => by contradiction, fun hent => by
          have ht : c.eval proc = true := hent proc hint; rw [hcf] at ht; contradiction⟩,
        fun _ => ⟨hint, hcf, fun v hv hvcf i hpi =>
          hinv.sound_q i ((hinv.queued_iff i).mpr (Or.inl hpi)) v hv hvcf, hinv.pHits_eq⟩⟩
    | cons i Qs =>
      obtain ⟨hi_not_Qs, hQs_nd⟩ := List.nodup_cons.mp hinv.q_nodup
      have hpi : proc i = false := by
        cases h : proc i; rfl; exact absurd (List.mem_cons_self ..) (hinv.proc_disj_q i h)
      have hsound_p : ∀ u, vecSet proc i true u = true →
          ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true := fun u hu =>
        hinv.sound_q u (by
          by_cases hui : u = i
          · subst hui; exact (hinv.queued_iff u).mpr (Or.inr (List.mem_cons_self ..))
          · simp only [vecSet, ite_false_of hui] at hu; exact (hinv.queued_iff u).mpr (Or.inl hu))
      have hscan := alg1ScanOcc_spec hΓwf hΓH (c := c) (α := α) i hpi hsound_p
        (negOccs Γ i) (List.nodup_range.filter _) (fun k hk => mem_negOccs_iff.mp hk)
        rem queued Qs (steps + 1) hQs_nd
        (fun u => by
          rw [hinv.queued_iff u]; constructor
          · rintro (hpu | huq)
            · left; by_cases hui : u = i; subst hui; simp [vecSet]; simp [vecSet, hui, hpu]
            · rcases List.mem_cons.mp huq with rfl | huq'
              · left; simp [vecSet]
              · exact Or.inr huq'
          · rintro (hpu | huq')
            · by_cases hui : u = i
              · subst hui; exact Or.inr (List.mem_cons_self ..)
              · simp only [vecSet, ite_false_of hui] at hpu; exact Or.inl hpu
            · exact Or.inr (List.mem_cons_of_mem _ huq'))
        (fun u hu hm => by
          by_cases hui : u = i
          · subst hui; exact hi_not_Qs hm
          · simp only [vecSet, ite_false_of hui] at hu
            exact hinv.proc_disj_q u hu (List.mem_cons_of_mem _ hm))
        hinv.disj_pos
        (fun k d hk => by
          by_cases hkm : k ∈ negOccs Γ i
          · rw [ite_true_of hkm]; exact hinv.rem_eq k d hk
          · rw [ite_false_of hkm, hinv.rem_eq k d hk]
            have hni : i ∉ d.neg := fun hi => hkm (mem_negOccs_iff.mpr ⟨d, hk, hi⟩)
            have hu := countP_update_nodup d.neg (hΓwf d (List.mem_of_getElem? hk)).2.1
              (fun u => !proc u) i false
            have hcg : d.neg.countP (fun u => !vecSet proc i true u) =
                d.neg.countP (fun u => if u = i then false else !proc u) :=
              countP_congr fun u _ => by dsimp only [vecSet]; by_cases hui : u = i <;> simp [hui]
            rw [hcg]; simp only [hni, false_and, ↓reduceIte, Nat.add_zero] at hu; exact hu.symm)
        hinv.ge_alpha hinv.eq_alpha_q hinv.sound_q
      have hpot : remOccPot Γ (vecSet proc i true) + (negOccs Γ i).length = remOccPot Γ proc := by
        dsimp only [remOccPot]
        have hu := sum_map_update_nodup (List.finRange n) (List.nodup_finRange n)
          (fun j => if proc j then 0 else (negOccs Γ j).length) i 0
        have hcg : (List.finRange n).map (fun j => if vecSet proc i true j then 0 else (negOccs Γ j).length) =
            (List.finRange n).map (fun j => if j = i then 0 else if proc j then 0 else (negOccs Γ j).length) :=
          List.map_congr_left fun j _ => by dsimp only [vecSet]; by_cases hji : j = i <;> simp [hji]
        rw [hcg]; simp only [List.mem_finRange, ↓reduceIte, hpi, Bool.false_eq_true, Nat.add_zero] at hu
        exact hu
      dsimp only [alg1Loop]
      rcases hres : alg1ScanOcc Γ (fun u => c.pos.contains u) α (negOccs Γ i)
        rem queued Qs (steps + 1) with ⟨hit, rem', queued', Q', steps'⟩
      rw [hres] at hscan
      cases hit
      · dsimp only; rw [ite_false_of Bool.false_ne_true]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hscan.2.2 rfl
        have hfuel' : countFin (fun j => !vecSet proc i true j) < f := by
          dsimp only [countFin] at hfuel ⊢
          have hu := countP_update_nodup (List.finRange n) (List.nodup_finRange n) (fun j => !proc j) i false
          have hcg : (List.finRange n).countP (fun j => !vecSet proc i true j) =
              (List.finRange n).countP (fun j => if j = i then false else !proc j) :=
            countP_congr fun j _ => by dsimp only [vecSet]; by_cases hji : j = i <;> simp [hji]
          rw [hcg]; simp only [List.mem_finRange, hpi, Bool.not_false, and_self, ↓reduceIte,
            Bool.false_eq_true, and_false, Nat.add_zero] at hu; omega
        have hpHits' : (if trackP i then pHits + 1 else pHits) =
            countFin (fun j => vecSet proc i true j && trackP j) := by
          dsimp only [countFin]; rw [hinv.pHits_eq]; dsimp only [countFin]
          have hu := countP_update_nodup (List.finRange n) (List.nodup_finRange n)
            (fun j => proc j && trackP j) i (trackP i)
          have hcg : (List.finRange n).countP (fun j => vecSet proc i true j && trackP j) =
              (List.finRange n).countP (fun j => if j = i then trackP i else proc j && trackP j) :=
            countP_congr fun j _ => by dsimp only [vecSet]; by_cases hji : j = i <;> simp [hji]
          rw [hcg]; cases hti : trackP i <;>
            simp only [List.mem_finRange, hpi, Bool.false_and, Bool.false_eq_true, and_false,
              ↓reduceIte, Nat.add_zero, hti, and_self] at hu ⊢ <;> omega
        have hrec := ih rem' (vecSet proc i true) queued' Q'
          (if trackP i then pHits + 1 else pHits) steps' hfuel'
          ⟨a1, a2, a3, a4, a6, a7, a8, a9, hpHits'⟩ (fun u hu => a5 u (hneg_q u hu))
        have hsteps := hscan.1; have hrec_st := hrec.1
        dsimp only at hsteps hrec_st a10
        simp only [List.length_cons]
        exact ⟨by omega, hrec.2.1, hrec.2.2⟩
      · dsimp only; rw [ite_true_of rfl]
        have hent := hscan.2.1 rfl; have hsteps := hscan.1
        dsimp only at hsteps
        exact ⟨by simp only [List.length_cons]; omega, ⟨fun _ => hent, fun _ => rfl⟩,
          fun h => by contradiction⟩

/-- Specification of `alg1InitClauses`. -/
private theorem alg1InitClauses_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} {α : Nat} (Δ : CNF n) (hΔ : ∀ d ∈ Δ, d ∈ Γ)
    (queued : BoolVec n) (Q : List (Fin n)) (steps : Nat)
    (hq_nd : Q.Nodup) (hq_iff : ∀ u, queued u = true ↔ u ∈ Q)
    (hdp : ∀ u ∈ c.pos, queued u = false)
    (hsound : ∀ u, queued u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) :
    let res := alg1InitClauses (fun u => c.pos.contains u) α Δ queued Q steps
    res.2.2.2 ≤ steps + Δ.length ∧
    (res.1 = true → entailsClause (interior α (modOf Γ)) c) ∧
    (res.1 = false →
      res.2.2.1.Nodup ∧ (∀ u, res.2.1 u = true ↔ u ∈ res.2.2.1) ∧
      (∀ u ∈ c.pos, res.2.1 u = false) ∧
      (∀ u, queued u = true → res.2.1 u = true) ∧
      (∀ d ∈ Δ, α ≤ d.neg.length) ∧
      (∀ d ∈ Δ, d.neg.length = α → ∃ j, d.pos = [j] ∧ res.2.1 j = true ∧ j ∉ c.pos) ∧
      (∀ u, res.2.1 u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) ∧
      res.2.2.1.length + Δ.countP (fun d => decide (α < d.neg.length)) ≤ Q.length + Δ.length) := by
  induction Δ generalizing queued Q steps with
  | nil =>
    dsimp only [alg1InitClauses]
    exact ⟨by omega, fun h => by contradiction, fun _ =>
      ⟨hq_nd, hq_iff, hdp, fun _ h => h, fun _ h => absurd h List.not_mem_nil,
       fun _ h => absurd h List.not_mem_nil, hsound, by simp⟩⟩
  | cons d ds ih =>
    have hd : d ∈ Γ := hΔ d (List.mem_cons_self ..)
    have htrig := alg1Trigger_spec hΓwf hΓH (c := c) (α := α) (r := d.neg.length) (proc := allZeros n)
      hd (by simp [allZeros]) (fun _ h => by simp [allZeros] at h)
      hq_nd (fun u => by simp [allZeros, hq_iff u]) (fun _ h => by simp [allZeros] at h)
      hdp hsound
    dsimp only [alg1InitClauses]
    rcases htr : alg1Trigger (fun u => c.pos.contains u) α d.neg.length d queued Q with ⟨hit, queued', Q'⟩
    rw [htr] at htrig
    cases hit
    · dsimp only; rw [ite_false_of Bool.false_ne_true]
      obtain ⟨hge, heq, t_nd, t_iff, _, t_dp, t_mono, t_snd, t_len⟩ := htrig.2 rfl
      have hrec := ih (fun e he => hΔ e (List.mem_cons_of_mem _ he))
        queued' Q' (steps + 1) t_nd (fun u => by simpa [allZeros] using t_iff u) t_dp t_snd
      have hrec_st := hrec.1
      refine ⟨by simp only [List.length_cons]; omega, hrec.2.1, fun hf => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hrec.2.2 hf
      refine ⟨a1, a2, a3, fun u hu => a4 u (t_mono u hu),
        fun e he => by rcases List.mem_cons.mp he with rfl | he'; exact hge; exact a5 e he',
        fun e he hlen => by
          rcases List.mem_cons.mp he with rfl | he'
          · obtain ⟨j, hj, hqj, hjP⟩ := heq hlen; exact ⟨j, hj, a4 j hqj, hjP⟩
          · exact a6 e he' hlen,
        a7, ?_⟩
      simp only [List.countP_cons, List.length_cons]
      dsimp only at t_len a8
      by_cases heqd : d.neg.length = α
      · rw [decide_eq_false (by omega)]; rw [ite_true_of heqd] at t_len
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · rw [decide_eq_true (by omega)]; rw [ite_false_of heqd] at t_len
        simp only [↓reduceIte, Nat.add_zero] at t_len ⊢; omega
    · dsimp only; rw [ite_true_of rfl]
      exact ⟨by simp only [List.length_cons]; omega, fun _ => htrig.1 rfl, fun h => by contradiction⟩

/-- Specification of `alg1Enqueue`. -/
private theorem alg1Enqueue_spec {n : Nat} {Γ : CNF n} {c : HClause n} {α : Nat}
    (L : List (Fin n)) (hL : ∀ i ∈ L, i ∈ c.neg) (hcwf : c.WF)
    (queued : BoolVec n) (Q : List (Fin n)) (steps : Nat)
    (hq_nd : Q.Nodup) (hq_iff : ∀ u, queued u = true ↔ u ∈ Q)
    (hdp : ∀ u ∈ c.pos, queued u = false)
    (hsound : ∀ u, queued u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) :
    let res := alg1Enqueue L queued Q steps
    res.2.2 ≤ steps + L.length ∧
    res.2.1.Nodup ∧ (∀ u, res.1 u = true ↔ u ∈ res.2.1) ∧
    (∀ u ∈ c.pos, res.1 u = false) ∧
    (∀ u, queued u = true → res.1 u = true) ∧
    (∀ u ∈ L, res.1 u = true) ∧
    (∀ u, res.1 u = true → ∀ v, interior α (modOf Γ) v → c.eval v = false → v u = true) ∧
    res.2.1.length ≤ Q.length + L.length := by
  induction L generalizing queued Q steps with
  | nil =>
    dsimp only [alg1Enqueue]
    exact ⟨by omega, hq_nd, hq_iff, hdp, fun _ h => h, fun _ h => absurd h List.not_mem_nil,
      hsound, by omega⟩
  | cons i is ih =>
    have hi_neg : i ∈ c.neg := hL i (List.mem_cons_self ..)
    dsimp only [alg1Enqueue]
    by_cases hqi : queued i = true
    · rw [ite_true_of hqi]
      have hrec := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)) queued Q (steps + 1)
        hq_nd hq_iff hdp hsound
      have hst := hrec.1; have hlen := hrec.2.2.2.2.2.2.2
      exact ⟨by simp only [List.length_cons]; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
        hrec.2.2.2.2.1,
        fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hrec.2.2.2.2.1 u hqi
          · exact hrec.2.2.2.2.2.1 u hu',
        hrec.2.2.2.2.2.2.1, by simp only [List.length_cons]; omega⟩
    · rw [ite_false_of hqi]
      have hiQ : i ∉ Q := fun hm => hqi ((hq_iff i).mpr hm)
      have hrec := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)) (vecSet queued i true) (i :: Q)
        (steps + 1) (List.nodup_cons.mpr ⟨hiQ, hq_nd⟩)
        (fun u => by by_cases hui : u = i; subst hui; simp [vecSet]; simp [vecSet, hq_iff u, hui])
        (fun u hu => by have hne : u ≠ i := fun h => hcwf.2.2 u hu (h ▸ hi_neg); simp [vecSet, hne, hdp u hu])
        (fun u hu v hv hcf => by
          by_cases hui : u = i
          · subst hui; exact (HClause.eval_eq_false_iff.mp hcf).2 u hi_neg
          · simp only [vecSet, ite_false_of hui] at hu; exact hsound u hu v hv hcf)
      have hst := hrec.1; have hlen := hrec.2.2.2.2.2.2.2
      simp only [List.length_cons] at hlen
      exact ⟨by simp only [List.length_cons]; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
        fun u hu => hrec.2.2.2.2.1 u (by by_cases hui : u = i; subst hui; simp [vecSet]; simp [vecSet, hui, hu]),
        fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hrec.2.2.2.2.1 u (by simp [vecSet])
          · exact hrec.2.2.2.2.2.1 u hu',
        hrec.2.2.2.2.2.2.1, by simp only [List.length_cons]; omega⟩

/-- Full specification of `alg1Core`: soundness, completeness, minimal falsifying interior model
when `entailed = false`, exact `pHits`, and strict linear step bound `O(‖Γ‖ + |Γ| + |c| + 1)`. -/
theorem alg1Core_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} (hcwf : c.WF) (α : Nat) (trackP : BoolVec n) :
    let res := alg1Core Γ c α trackP
    (res.entailed = true ↔ entailsClause (interior α (modOf Γ)) c) ∧
    res.steps ≤ 2 * Γ.normSize + 3 * Γ.length + 2 * c.size + 1 ∧
    (res.entailed = false →
      interior α (modOf Γ) res.closure ∧ c.eval res.closure = false ∧
      (∀ v, interior α (modOf Γ) v → c.eval v = false → vecLe res.closure v) ∧
      res.pHits = countFin (fun i => res.closure i && trackP i)) := by
  dsimp only [alg1Core]
  have hinit := alg1InitClauses_spec hΓwf hΓH (c := c) (α := α) Γ (fun _ h => h)
    (allZeros n) [] (Γ.normSize + Γ.length + c.pos.length)
    List.nodup_nil (fun _ => by simp [allZeros]) (fun _ _ => rfl) (fun _ h => by simp [allZeros] at h)
  rcases hi : alg1InitClauses (fun i => c.pos.contains i) α Γ (allZeros n) []
    (Γ.normSize + Γ.length + c.pos.length) with ⟨hit0, queued0, Q0, st1⟩
  rw [hi] at hinit
  cases hit0
  · dsimp only; rw [ite_false_of Bool.false_ne_true]
    obtain ⟨i_nd, i_iff, i_dp, _, i_ge, i_eq, i_snd, i_len⟩ := hinit.2.2 rfl
    have henq := alg1Enqueue_spec (Γ := Γ) (α := α) c.neg (fun _ h => h) hcwf
      queued0 Q0 st1 i_nd i_iff i_dp i_snd
    rcases he : alg1Enqueue c.neg queued0 Q0 st1 with ⟨queued1, Q1, st2⟩
    rw [he] at henq
    let rem0 : Nat → Nat := fun k => match Γ[k]? with | some d => d.neg.length | none => 0
    have hinv0 : Alg1Inv Γ c α trackP rem0 (allZeros n) queued1 Q1 0 :=
      ⟨henq.2.1, fun u => by simp [allZeros, henq.2.2.1 u], fun _ h => by simp [allZeros] at h,
       henq.2.2.2.1, fun k d hk => by dsimp only [rem0]; rw [hk]; simp [allZeros],
       fun k d hk => by dsimp only [rem0]; rw [hk]; exact i_ge d (List.mem_of_getElem? hk),
       fun k d hk hlen => by
         dsimp only [rem0] at hlen; rw [hk] at hlen
         obtain ⟨j, hj, hqj, hjP⟩ := i_eq d (List.mem_of_getElem? hk) hlen
         exact ⟨j, hj, henq.2.2.2.2.1 j hqj, hjP⟩,
       henq.2.2.2.2.2.2.1, by simp [allZeros, countFin]⟩
    have hloop := alg1Loop_spec hΓwf hΓH (c := c) (α := α) trackP (n + 1) rem0 (allZeros n)
      queued1 Q1 0 st2 (by have := countFin_le (fun i : Fin n => !allZeros n i); omega)
      hinv0 henq.2.2.2.2.2.1
    have huntrig_eq : remUntrig Γ rem0 α = Γ.countP (fun d => decide (α < d.neg.length)) := by
      dsimp only [remUntrig, rem0]
      suffices h : ∀ (Δ : CNF n),
          (List.range Δ.length).countP (fun k => decide (α < match Δ[k]? with | some d => d.neg.length | none => 0)) =
          Δ.countP (fun d => decide (α < d.neg.length)) from h Γ
      intro Δ; induction Δ with
      | nil => rfl
      | cons d ds ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
          List.countP_map]
        have hcg : (List.range ds.length).countP
            ((fun k => decide (α < match (d :: ds)[k]? with | some e => e.neg.length | none => 0)) ∘ Nat.succ) =
            (List.range ds.length).countP
              (fun k => decide (α < match ds[k]? with | some e => e.neg.length | none => 0)) :=
          countP_congr fun k _ => rfl
        rw [hcg, ih]; rfl
    have hpot0 : remOccPot Γ (allZeros n) ≤ Γ.normSize := by
      dsimp only [remOccPot, allZeros]; simpa using sum_negOccs_le Γ
    have hst_init := hinit.1; have hst_enq := henq.1; have hlen_enq := henq.2.2.2.2.2.2.2
    have hst_loop := hloop.1
    dsimp only at hst_init hst_enq hlen_enq hst_loop i_len
    rw [huntrig_eq] at hst_loop
    dsimp only [rem0] at hst_loop
    simp only [List.length_nil, Nat.zero_add] at i_len
    dsimp only [HClause.size]
    exact ⟨hloop.2.1, by omega, hloop.2.2⟩
  · dsimp only; rw [ite_true_of rfl]
    have hst := hinit.1; dsimp only [HClause.size] at hst ⊢
    exact ⟨⟨fun _ => hinit.2.1 rfl, fun _ => rfl⟩, by omega, fun h => by contradiction⟩

/-- **Theorem 7** (linear-time deduction for Horn interiors): `alg1 Γ c α` decides `σ_{-α}(Γ) ⊨ c`
in `≤ 2 ‖Γ‖ + 3 |Γ| + 2 |c| + 1` steps. -/
theorem theorem7_alg1 {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} (hcwf : c.WF) (α : Nat) :
    ((alg1 Γ c α).entailed = true ↔ entailsClause (interior α (modOf Γ)) c) ∧
    (alg1 Γ c α).steps ≤ 2 * Γ.normSize + 3 * Γ.length + 2 * c.size + 1 :=
  let ⟨h1, h2, _⟩ := alg1Core_spec hΓwf hΓH hcwf α (allZeros n)
  ⟨h1, h2⟩

/-- Linear-time Dowling–Gallier Horn satisfiability and unique minimal model solver for
`Γ ∧ ⋀_{i ∈ N} x_i`, simultaneously counting `pHits = |ON(v) ∩ trackP|` in `O(1)` extra time. -/
def hornMinModel {n : Nat} (Γ : CNF n) (N : List (Fin n)) (trackP : BoolVec n) :
    Option (BoolVec n) × Nat × Nat :=
  let res := alg1Core Γ ⟨[], N⟩ 0 trackP
  if res.entailed then (none, 0, res.steps) else (some res.closure, res.pHits, res.steps)

/-- Exact specification of `hornMinModel`: linear steps, UNSAT iff `none`, and unique minimal
model with exact `pHits` count when `some v`. -/
theorem hornMinModel_spec {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {N : List (Fin n)} (hN : N.Nodup) (trackP : BoolVec n) :
    let res := hornMinModel Γ N trackP
    res.2.2 ≤ 2 * Γ.normSize + 3 * Γ.length + 2 * N.length + 1 ∧
    (res.1 = none ↔ entailsClause (modOf Γ) ⟨[], N⟩) ∧
    (∀ v, res.1 = some v →
      modOf Γ v ∧ (∀ i ∈ N, v i = true) ∧
      (∀ w, modOf Γ w → (∀ i ∈ N, w i = true) → vecLe v w) ∧
      res.2.1 = countFin (fun i => v i && trackP i)) := by
  have hcwf : (⟨[], N⟩ : HClause n).WF := ⟨List.nodup_nil, hN, fun _ h => absurd h List.not_mem_nil⟩
  have hspec := alg1Core_spec hΓwf hΓH hcwf 0 trackP
  dsimp only [hornMinModel]
  have hent_iff : entailsClause (interior 0 (modOf Γ)) ⟨[], N⟩ ↔ entailsClause (modOf Γ) ⟨[], N⟩ :=
    ⟨fun h v hv => h v ((interior_zero (modOf Γ) v).mpr hv),
     fun h v hv => h v ((interior_zero (modOf Γ) v).mp hv)⟩
  cases he : (alg1Core Γ ⟨[], N⟩ 0 trackP).entailed
  · rw [ite_false_of (by simp)]
    obtain ⟨hv_int, hcf, hmin, hpHits⟩ := hspec.2.2 he
    refine ⟨by simpa [HClause.size] using hspec.2.1,
      ⟨fun h => by contradiction, fun hent => by
        have := hspec.1.mpr (hent_iff.mpr hent); rw [he] at this; contradiction⟩,
      fun v hv => by
        cases hv
        exact ⟨(interior_zero (modOf Γ) _).mp hv_int, (HClause.eval_eq_false_iff.mp hcf).2,
          fun w hw hwn => hmin w ((interior_zero (modOf Γ) w).mpr hw)
            (HClause.eval_eq_false_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil, hwn⟩), hpHits⟩⟩
  · rw [ite_true_of rfl]
    exact ⟨by simpa [HClause.size] using hspec.2.1,
      ⟨fun _ => hent_iff.mp (hspec.1.mp he), fun _ => rfl⟩, fun _ h => by contradiction⟩

/-- If variable `j ∉ N` never occurs positively in `Γ`, then the minimal model `v` of
`Γ ∧ ⋀_{i ∈ N} x_i` has `v j = false`. -/
theorem hornMinModel_false_of_not_pos {n : Nat} {Γ : CNF n} {N : List (Fin n)} {v : BoolVec n}
    {j : Fin n} (hv_mod : modOf Γ v) (hv_N : ∀ i ∈ N, v i = true)
    (hv_min : ∀ w, modOf Γ w → (∀ i ∈ N, w i = true) → vecLe v w)
    (hjN : j ∉ N) (hjP : ∀ d ∈ Γ, j ∉ d.pos) : v j = false := by
  let w := vecSet v j false
  have hw_mod : modOf Γ w := List.all_eq_true.mpr fun d hd => by
    rcases HClause.eval_eq_true_iff.mp (List.all_eq_true.mp hv_mod d hd) with ⟨i, hip, hvi⟩ | ⟨i, hin, hvi⟩
    · have hne : i ≠ j := fun h => hjP d hd (h ▸ hip)
      exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hip, by simp [w, vecSet, hne, hvi]⟩)
    · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hin, by
        by_cases hij : i = j; subst hij; simp [w, vecSet]; simp [w, vecSet, hij, hvi]⟩)
  have hw_N : ∀ i ∈ N, w i = true := fun i hi => by
    have hne : i ≠ j := fun h => hjN (h ▸ hi)
    simp [w, vecSet, hne, hv_N i hi]
  cases hvj : v j
  · rfl
  · have := hv_min w hw_mod hw_N j hvj; simp [w, vecSet] at this

/-! ## Section 3: Repaired Lemma 10 and Clocked Theorem 11 -/

/-- **Repaired Lemma 10** (subtraction-free in `ℕ`, with purely-negative prime implicate guard
required even when `P(c) ≠ ∅`): for Horn CNF `Γ`, well-formed `c`, and `α : Nat`,
`σ_α(Γ) ⊨ c` iff for every sublist `S ⊆ N(c)` with `|S| + α ≥ |N(c)|`, either
`Γ ⊨ ⋁_{i ∈ S} ¬x_i` or `|{j ∈ P(c) | Γ ⊨ (⋁_{i ∈ S} ¬x_i) ∨ x_j}| + |N(c)| ≥ α + |S| + 1`. -/
theorem lemma10_repaired {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} (hcwf : c.WF) (α : Nat) :
    entailsClause (exterior α (modOf Γ)) c ↔
      ∀ S : List (Fin n), S.Sublist c.neg → c.neg.length ≤ S.length + α →
        entailsClause (modOf Γ) ⟨[], S⟩ ∨
        α + S.length + 1 ≤
          c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) + c.neg.length := by
  rw [exterior_entailsClause_iff hcwf]
  constructor
  · intro hent S hsub hlen
    have hSnd : S.Nodup := hcwf.2.1.sublist hsub
    have hspec := hornMinModel_spec hΓwf hΓH hSnd (allZeros n)
    cases hres : (hornMinModel Γ S (allZeros n)).1 with
    | none => exact Or.inl (hspec.2.1.mp hres)
    | some wS =>
      right
      obtain ⟨hwS_mod, hwS_S, hwS_min, _⟩ := hspec.2.2 wS hres
      have hcnt_eq : c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) =
          c.pos.countP (fun j => wS j) := countP_congr fun j _ => by
        cases hwj : wS j
        · apply decide_eq_false; intro h
          have ht := HClause.eval_eq_true_iff.mp (h wS hwS_mod)
          rcases ht with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
          · simp only [List.mem_singleton] at hi; subst hi; rw [hwj] at hvi; contradiction
          · rw [hwS_S i hi] at hvi; contradiction
        · apply decide_eq_true; intro w hw
          dsimp only [modOfClause]; rw [HClause.eval_eq_true_iff]
          by_cases hall : ∀ i ∈ S, w i = true
          · exact Or.inl ⟨j, List.mem_cons_self .., hwS_min w hw hall j hwj⟩
          · by_cases hex : ∃ i ∈ S, w i = false
            · exact Or.inr hex
            · exfalso; apply hall; intro i hi; cases hwi : w i
              · exact absurd ⟨i, hi, hwi⟩ hex
              · rfl
      have hoff_le : c.neg.countP (fun i => !wS i) + S.length ≤ c.neg.length := by
        have hcomp := countP_add_compl (fun i => wS i) c.neg
        have hsub_on : S.length ≤ c.neg.countP (fun i => wS i) := by
          rw [List.countP_eq_length_filter]
          exact nodup_length_le_of_subset hSnd fun i hi =>
            List.mem_filter.mpr ⟨hsub.subset hi, hwS_S i hi⟩
        omega
      have hlt := hent wS hwS_mod
      dsimp only [countTrueLits] at hlt
      rw [hcnt_eq]; omega
  · intro hall w hw
    let S := c.neg.filter (fun i => w i)
    have hcomp := countP_add_compl (fun i => w i) c.neg
    have hSlen : S.length = c.neg.countP (fun i => w i) := by
      dsimp only [S]; rw [List.countP_eq_length_filter]
    dsimp only [countTrueLits]
    by_cases hbig : α < c.neg.countP (fun i => !w i)
    · omega
    · rcases hall S List.filter_sublist (by omega) with hneg | hpos
      · exfalso
        rcases HClause.eval_eq_true_iff.mp (hneg w hw) with ⟨_, hi, _⟩ | ⟨i, hi, hwi⟩
        · exact absurd hi List.not_mem_nil
        · have := (List.mem_filter.mp hi).2; rw [hwi] at this; contradiction
      · have hcnt_le : c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) ≤
            c.pos.countP (fun j => w j) := countP_mono (fun j hj => by
          have hentj := of_decide_eq_true hj
          rcases HClause.eval_eq_true_iff.mp (hentj w hw) with ⟨i, hi, hwi⟩ | ⟨i, hi, hwi⟩
          · simp only [List.mem_singleton] at hi; exact hi ▸ hwi
          · have := (List.mem_filter.mp hi).2; rw [hwi] at this; contradiction) c.pos
        omega

/-- Loop helper for clocked **Theorem 11** (`algExtFormula`). -/
def algExtFormulaLoop {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) (inP : BoolVec n) :
    List (List (Fin n)) → Nat → Bool × Nat
  | [], steps => (true, steps)
  | D :: Ds, steps =>
    let S := complSublist c.neg D
    let (mOpt, pHits, st) := hornMinModel Γ S inP
    let steps' := steps + st + c.neg.length + 1
    match mOpt with
    | none => algExtFormulaLoop Γ c α inP Ds steps'
    | some _ =>
      if α + S.length + 1 ≤ pHits + c.neg.length then
        algExtFormulaLoop Γ c α inP Ds steps'
      else (false, steps')

/-- Clocked **Theorem 11** algorithm deciding `σ_α(Γ) ⊨ c` from Horn CNF `Γ`. -/
def algExtFormula {n : Nat} (Γ : CNF n) (c : HClause n) (α : Nat) : Bool × Nat :=
  let inP : BoolVec n := fun i => c.pos.contains i
  algExtFormulaLoop Γ c α inP (sublistsAtMost c.neg α) c.pos.length

/-- **Theorem 11**: `algExtFormula Γ c α` decides `σ_α(Γ) ⊨ c` in
`O(chooseSum |N(c)| α · (‖Γ‖ + |Γ| + |N(c)| + 1) + |P(c)|)` steps. -/
theorem theorem11_algExtFormula {n : Nat} {Γ : CNF n} (hΓwf : Γ.WF) (hΓH : Γ.IsHorn)
    {c : HClause n} (hcwf : c.WF) (α : Nat) :
    ((algExtFormula Γ c α).1 = true ↔ entailsClause (exterior α (modOf Γ)) c) ∧
    (algExtFormula Γ c α).2 ≤
      c.pos.length +
      chooseSum c.neg.length α * (2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2) := by
  let inP : BoolVec n := fun i => c.pos.contains i
  have hloop : ∀ (Ds : List (List (Fin n))) (st0 : Nat),
      (∀ D ∈ Ds, D.Sublist c.neg) →
      ((algExtFormulaLoop Γ c α inP Ds st0).1 = true ↔
        ∀ D ∈ Ds,
          let S := complSublist c.neg D
          entailsClause (modOf Γ) ⟨[], S⟩ ∨
          α + S.length + 1 ≤
            c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) + c.neg.length) ∧
      (algExtFormulaLoop Γ c α inP Ds st0).2 ≤
        st0 + Ds.length * (2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2) := by
    intro Ds; induction Ds with
    | nil => intro st0 _; exact ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩, by simp [algExtFormulaLoop]⟩
    | cons D Ds ih =>
      intro st0 hDs
      let S := complSublist c.neg D
      have hSsub : S.Sublist c.neg := List.filter_sublist
      have hSnd : S.Nodup := hcwf.2.1.sublist hSsub
      have hSlen_le : S.length ≤ c.neg.length := hSsub.length_le
      have hspec := hornMinModel_spec hΓwf hΓH hSnd inP
      dsimp only [algExtFormulaLoop]
      rcases hm : hornMinModel Γ S inP with ⟨mOpt, pHits, st⟩
      rw [hm] at hspec
      have hst_one : st + c.neg.length + 1 ≤
          2 * Γ.normSize + 3 * Γ.length + 3 * c.neg.length + 2 := by
        have := hspec.1; dsimp only at this; omega
      have hrec := ih (st0 + st + c.neg.length + 1)
        (fun E hE => hDs E (List.mem_cons_of_mem _ hE))
      cases mOpt with
      | none =>
        have hent0 : entailsClause (modOf Γ) ⟨[], S⟩ := hspec.2.1.mp rfl
        refine ⟨⟨fun h E hE => by
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact Or.inl hent0
          · exact hrec.1.mp h E hE',
          fun hall => hrec.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩, ?_⟩
        have hstep := hrec.2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      | some wS =>
        obtain ⟨hwS_mod, hwS_S, hwS_min, hpHits⟩ := hspec.2.2 wS rfl
        have hnot0 : ¬ entailsClause (modOf Γ) ⟨[], S⟩ := fun h => by
          have := hspec.2.1.mpr h; contradiction
        have hp_eq : pHits =
            c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) := by
          dsimp only at hpHits; rw [hpHits]
          have h1 : countFin (fun j => wS j && inP j) = c.pos.countP (fun j => wS j) := by
            dsimp only [countFin, inP]; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
            have ha := nodup_length_le_of_subset ((List.nodup_finRange n).filter _)
              (l₂ := c.pos.filter wS) fun j hj => by
                obtain ⟨hwj, hin⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hj).2
                exact List.mem_filter.mpr ⟨contains_true_iff_mem.mp hin, hwj⟩
            have hb := nodup_length_le_of_subset (hcwf.1.filter wS)
              (l₂ := (List.finRange n).filter (fun j => wS j && c.pos.contains j)) fun j hj => by
                obtain ⟨hjp, hwj⟩ := List.mem_filter.mp hj
                exact List.mem_filter.mpr ⟨List.mem_finRange j,
                  Bool.and_eq_true _ _ |>.mpr ⟨hwj, contains_true_iff_mem.mpr hjp⟩⟩
            exact Nat.le_antisymm ha hb
          rw [h1]; apply countP_congr; intro j _
          cases hwj : wS j
          · symm; apply decide_eq_false; intro h
            rcases HClause.eval_eq_true_iff.mp (h wS hwS_mod) with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
            · simp only [List.mem_singleton] at hi; subst hi; rw [hwj] at hvi; contradiction
            · rw [hwS_S i hi] at hvi; contradiction
          · symm; apply decide_eq_true; intro w hw
            dsimp only [modOfClause]; rw [HClause.eval_eq_true_iff]
            by_cases hall : ∀ i ∈ S, w i = true
            · exact Or.inl ⟨j, List.mem_cons_self .., hwS_min w hw hall j hwj⟩
            · by_cases hex : ∃ i ∈ S, w i = false
              · exact Or.inr hex
              · exfalso; apply hall; intro i hi; cases hwi : w i
                · exact absurd ⟨i, hi, hwi⟩ hex
                · rfl
        by_cases hok : α + S.length + 1 ≤ pHits + c.neg.length
        · dsimp only; rw [ite_true_of hok]
          refine ⟨⟨fun h E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · exact Or.inr (hp_eq ▸ hok)
            · exact hrec.1.mp h E hE',
            fun hall => hrec.1.mpr fun E hE => hall E (List.mem_cons_of_mem _ hE)⟩, ?_⟩
          have hstep := hrec.2
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · dsimp only; rw [ite_false_of hok]
          refine ⟨⟨fun h => by contradiction, fun hall => by
            rcases hall D (List.mem_cons_self ..) with h0 | h1
            · exact absurd h0 hnot0
            · exact absurd (hp_eq ▸ h1) hok⟩, ?_⟩
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  dsimp only [algExtFormula]
  have hmain := hloop (sublistsAtMost c.neg α) c.pos.length
    (fun D hD => (mem_sublistsAtMost_iff.mp hD).1)
  rw [sublistsAtMost_length] at hmain
  refine ⟨hmain.1.trans ?_, hmain.2⟩
  rw [lemma10_repaired hΓwf hΓH hcwf α]
  constructor
  · intro hall S hsub hlen
    let D := complSublist c.neg S
    have hDsub : D.Sublist c.neg := List.filter_sublist
    have hDlen : D.length ≤ α := by
      have := complSublist_length_add hcwf.2.1 hsub; dsimp only [D]; omega
    have hDmem : D ∈ sublistsAtMost c.neg α := mem_sublistsAtMost_iff.mpr ⟨hDsub, hDlen⟩
    have hScg : ∀ i, i ∈ complSublist c.neg D ↔ i ∈ S := fun i => by
      rw [mem_complSublist_iff, mem_complSublist_iff]
      exact ⟨fun ⟨h1, h2⟩ => by by_cases hs : i ∈ S; exact hs; exact absurd ⟨h1, hs⟩ h2,
        fun hs => ⟨hsub.subset hs, fun h => h.2 hs⟩⟩
    have hSlen_eq : (complSublist c.neg D).length = S.length := by
      have ha : (complSublist c.neg D).length ≤ S.length :=
        nodup_length_le_of_subset (hcwf.2.1.sublist List.filter_sublist) (l₂ := S)
          (fun i hi => (hScg i).mp hi)
      have hb : S.length ≤ (complSublist c.neg D).length :=
        nodup_length_le_of_subset (hcwf.2.1.sublist hsub) (l₂ := complSublist c.neg D)
          (fun i hi => (hScg i).mpr hi)
      omega
    have hent_eq : ∀ p : List (Fin n),
        entailsClause (modOf Γ) ⟨p, complSublist c.neg D⟩ ↔ entailsClause (modOf Γ) ⟨p, S⟩ :=
      fun p => ⟨fun h v hv => by
          rcases HClause.eval_eq_true_iff.mp (h v hv) with ⟨i, hi, hv'⟩ | ⟨i, hi, hv'⟩
          · exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hv'⟩)
          · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, (hScg i).mp hi, hv'⟩),
        fun h v hv => by
          rcases HClause.eval_eq_true_iff.mp (h v hv) with ⟨i, hi, hv'⟩ | ⟨i, hi, hv'⟩
          · exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hv'⟩)
          · exact HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, (hScg i).mpr hi, hv'⟩)⟩
    rcases hall D hDmem with h0 | h1
    · exact Or.inl ((hent_eq []).mp h0)
    · right; rw [hSlen_eq] at h1
      have hpcg : c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], complSublist c.neg D⟩)) =
          c.pos.countP (fun j => decide (entailsClause (modOf Γ) ⟨[j], S⟩)) :=
        countP_congr fun j _ => by
          by_cases hj : entailsClause (modOf Γ) ⟨[j], S⟩
          · rw [decide_eq_true ((hent_eq [j]).mpr hj), decide_eq_true hj]
          · rw [decide_eq_false (fun h => hj ((hent_eq [j]).mp h)), decide_eq_false hj]
      rw [← hpcg]; exact h1
  · intro hall D hD
    obtain ⟨hDsub, hDlen⟩ := mem_sublistsAtMost_iff.mp hD
    have := complSublist_length_add hcwf.2.1 hDsub
    exact hall (complSublist c.neg D) List.filter_sublist (by omega)

/-! ## Section 4: Horn Envelope Representation (`Proposition 18`) and Equation `(11)` -/

/-- **Proposition 18** (Makino & Ono, Sec. 5.1): for any generating/characteristic set `C`,
`mod(σ_α(clAndList C)_e) = Cl_∧(⋃_{u ∈ C} N_α(u))`. -/
theorem prop18_envelope_exterior {n : Nat} (C : List (BoolVec n)) (α : Nat) (v : BoolVec n) :
    hornEnvelope (exterior α (clAndList C)) v ↔
      clAnd (fun w => ∃ u ∈ C, hammingDist w u ≤ α) v := by
  dsimp only [hornEnvelope]
  constructor
  · intro hv
    refine clAnd_idemp.mp (clAnd_mono ?_ v hv)
    rintro w ⟨u, hwu, ⟨L, hLne, hLC, rfl⟩⟩
    let mkW : BoolVec n → BoolVec n := fun z i => if w i == (vecAndList L) i then z i else w i
    refine ⟨L.map mkW, by cases L with | nil => exact absurd rfl hLne | cons _ _ => simp, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hzL, rfl⟩ := List.mem_map.mp hx
      refine ⟨z, hLC z hzL, Nat.le_trans ?_ hwu⟩
      exact countFin_mono fun i hi => by
        dsimp only [mkW] at hi
        cases hwi : w i <;> cases hui : vecAndList L i <;> cases hzi : z i <;>
          simp [hwi, hui, hzi] at hi ⊢
    · funext i
      by_cases heq : w i = vecAndList L i
      · cases hwi : w i
        · have hf : vecAndList L i = false := heq.symm.trans hwi
          obtain ⟨z, hzL, hzf⟩ := vecAndList_eval_false_iff.mp hf
          exact vecAndList_eval_false_iff.mpr
            ⟨mkW z, List.mem_map.mpr ⟨z, hzL, rfl⟩, by simp [mkW, heq, hzf]⟩
        · exact vecAndList_eval_true_iff.mpr fun x hx => by
            obtain ⟨z, hzL, rfl⟩ := List.mem_map.mp hx
            have hzt := vecAndList_eval_true_iff.mp (heq.symm.trans hwi) z hzL
            simp [mkW, heq, hzt]
      · cases L with
        | nil => exact absurd rfl hLne
        | cons z₀ zs =>
          have hbf : (w i == vecAndList (z₀ :: zs) i) = false := beq_eq_false_iff_ne.mpr heq
          cases hwi : w i
          · exact vecAndList_eval_false_iff.mpr
              ⟨mkW z₀, List.mem_map.mpr ⟨z₀, List.mem_cons_self .., rfl⟩,
               by dsimp only [mkW]; rw [hbf]; exact hwi⟩
          · exact vecAndList_eval_true_iff.mpr fun x hx => by
              obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
              dsimp only [mkW]; rw [hbf]; exact hwi
  · exact fun hv => clAnd_mono (fun _ ⟨u, huC, hd⟩ => ⟨u, hd, subset_clAnd huC⟩) v hv

/-- **Equation `(11)`** (Kautz–Kearns–Selman / Makino & Ono): for a clause `c` and
characteristic set `C`, `clAndList C ⊨ c` iff the superset `S = {w ∈ C | v^* ≤ w}` is empty or
its meet satisfies `c`. -/
theorem eq11_charset_entails_iff {n : Nat} {C : List (BoolVec n)} {c : HClause n} :
    entailsClause (clAndList C) c ↔
      let S := C.filter (fun w => vecLeb c.minFalsifying w)
      S = [] ∨ c.eval (vecAndList S) = true := by
  dsimp only; let S := C.filter (fun w => vecLeb c.minFalsifying w)
  change entailsClause (clAndList C) c ↔ S = [] ∨ c.eval (vecAndList S) = true
  constructor
  · intro hent
    by_cases hS : S = []
    · exact Or.inl hS
    · exact Or.inr (hent (vecAndList S) ⟨S, hS, fun w hw => (List.mem_filter.mp hw).1, rfl⟩)
  · rintro (hnil | hsat) v ⟨L, hLne, hLC, rfl⟩
    · dsimp only [modOfClause]; cases hc : c.eval (vecAndList L)
      · exfalso; have hle := HClause.minFalsifying_le_of_eval_false hc
        cases L with
        | nil => exact absurd rfl hLne
        | cons a _ =>
          have haS : a ∈ S := List.mem_filter.mpr ⟨hLC a (List.mem_cons_self ..),
            vecLeb_eq_true_iff.mpr (vecLe_trans hle (vecAndList_le_of_mem (List.mem_cons_self ..)))⟩
          rw [hnil] at haS; exact List.not_mem_nil haS
      · rfl
    · dsimp only [modOfClause]; cases hc : c.eval (vecAndList L)
      · exfalso; have hle := HClause.minFalsifying_le_of_eval_false hc
        have hsub : ∀ w ∈ L, w ∈ S := fun w hw => List.mem_filter.mpr ⟨hLC w hw,
          vecLeb_eq_true_iff.mpr (vecLe_trans hle (vecAndList_le_of_mem hw))⟩
        have hSv : vecLe (vecAndList S) (vecAndList L) := fun i hi =>
          vecAndList_eval_true_iff.mpr fun w hw => vecAndList_eval_true_iff.mp hi w (hsub w hw)
        rcases HClause.eval_eq_true_iff.mp hsat with ⟨i, hip, hSi⟩ | ⟨i, hin, hSi⟩
        · have := (HClause.eval_eq_false_iff.mp hc).1 i hip; rw [hSv i hSi] at this; contradiction
        · have hleS : vecLe c.minFalsifying (vecAndList S) :=
            vecLe_vecAndList_iff.mpr fun w hw => vecLeb_eq_true_iff.mp (List.mem_filter.mp hw).2
          have := hleS i (contains_true_iff_mem.mpr hin); rw [hSi] at this; contradiction
      · rfl

end PNP.MakinoOno12
