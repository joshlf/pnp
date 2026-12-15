/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BerndtLLR17ALStarStarLearningTheorem

/-!
# Exponential Residual Succinctness Separations (Berndt et al., 2017)

This module formalizes Section 5 and Appendix C of Sebastian Berndt, Maciej Liśkiewicz, Matthias
Lutter, and Rüdiger Reischuk, *Learning Residual Alternating Automata* (ECCC TR17-046 / AAAI 2017,
`doi:10.1609/aaai.v31i1.10891`), establishing the three exponential and double-exponential
succinctness separations for residual alternating finite automata (`RAFA`) together with explicit
fixes and witnesses for the boundary and proof-repair items:

1. **Theorem 4 (`RAFA` vs. `NFA` and `UFA`, family `A_n`):**
   Over `Σ_n = Σ_a ∪ Σ_b` (`2n` letters), `A_n = {w₁ w₂ | w₁ ∈ Σ_a*, w₂ ∈ Σ_n*, all aᵢ ∈ w₁,
   not all bⱼ ∈ w₂}` is accepted by a `(2n + 1)`-state residual AFA (`rafaA n`) for every even
   `n ≥ 2` (repairing the omitted `n ≥ 2` guard on `n = 0`), while every NFA and every UFA
   accepting `A_n` requires at least `Nat.choose n (n / 2)` states.
2. **Lemma 13 & Theorem 5 (`UFA`/`NFA` vs. `RAFA`, binary family `B_n`):**
   Proves `Lemma 13` (`(A.fromConfig (A.stepWord A.Q0 w)).lang = residualLang L w` for any AFA `A`
   recognizing `L`), constructs the `(2n + 2)`-state binary UFA `ufaB n` accepting `B_n` (and its
   dual `(2n + 2)`-state NFA for `¬ B_n`), proves via first-bit flip (`v` vs. `flipFirst v`) that
   every RAFA accepting `B_n` or `¬ B_n` requires at least `2 ^ n` states, and explicitly refutes
   the literal residual trichotomy claim on `B₂`.
3. **Theorem 6 (`RAFA` vs. `DFA`, double-exponential family `C_n`):**
   Constructs the `(2n² + 5n)`-state residual AFA `rafaC n` for `C_n` (`n ≥ 2`, fixing the second
   disjunct prefix alphabet to `{a, b, ♯}*` and constructor disjointness), and proves via
   `PairwiseDistinguishable` (`Ang87DFAMyhillNerodeCore`) that every DFA accepting `C_n` requires
   at least `2 ^ (2 ^ n)` states.
-/

set_option autoImplicit false

namespace PNP.BerndtLLR17ResidualSuccinctnessTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.BerndtLLR17ResidualAFACore
open PNP.BerndtLLR17ALStarStarLearningTheorem

-- Shared list/AFA helpers.
private theorem fromState_eval {α Q : Type} (A : AFA α Q) (q : Q) (w : List α) :
    (A.fromState q).eval w = A.evalConfig (.var q) w :=
  A.fromConfig_evalConfig (.var q) (.var q) w

private theorem evalConfig_var_cons {α Q : Type} (A : AFA α Q) (q : Q) (c : α) (xs : List α) :
    A.evalConfig (.var q) (c :: xs) = A.evalConfig (A.delta q c) xs :=
  rfl

private theorem evalConfig_bot {α Q : Type} (A : AFA α Q) (w : List α) :
    A.evalConfig .bot w = false := by
  induction w with
  | nil => rfl
  | cons c xs ih =>
      rw [AFA.evalConfig_cons]
      exact ih

private theorem takeWhile_eq_self_of {α : Type} (p : α → Bool) (xs : List α)
    (hx : ∀ x ∈ xs, p x = true) : xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.takeWhile_cons, hx x List.mem_cons_self, ↓reduceIte]
      rw [ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))]

private theorem dropWhile_eq_nil_of {α : Type} (p : α → Bool) (xs : List α)
    (hx : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.dropWhile_cons, hx x List.mem_cons_self, ↓reduceIte]
      exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))

private theorem mem_of_mem_takeWhile' {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.takeWhile p) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.takeWhile_cons] at h
      split_ifs at h with hy
      · rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h')
      · cases h

private theorem takeWhile_append_true {α : Type} (p : α → Bool) (xs ys : List α)
    (hx : ∀ x ∈ xs, p x = true) :
    (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.cons_append, List.takeWhile_cons, hx x List.mem_cons_self, ↓reduceIte]
      rw [ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))]

private theorem dropWhile_append_true {α : Type} (p : α → Bool) (xs ys : List α)
    (hx : ∀ x ∈ xs, p x = true) :
    (xs ++ ys).dropWhile p = ys.dropWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.cons_append, List.dropWhile_cons, hx x List.mem_cons_self, ↓reduceIte]
      exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))

private theorem takeWhile_append_head_false {α : Type} (p : α → Bool) (xs : List α)
    {y : α} (ys : List α) (hx : ∀ x ∈ xs, p x = true) (hy : p y = false) :
    (xs ++ y :: ys).takeWhile p = xs := by
  rw [takeWhile_append_true p xs (y :: ys) hx]
  simp [hy]

private theorem dropWhile_append_head_false {α : Type} (p : α → Bool) (xs : List α)
    {y : α} (ys : List α) (hx : ∀ x ∈ xs, p x = true) (hy : p y = false) :
    (xs ++ y :: ys).dropWhile p = y :: ys := by
  rw [dropWhile_append_true p xs (y :: ys) hx]
  simp [hy]

private theorem not_contains_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    (!l.contains x) = true ↔ x ∉ l := by
  simp

/-! ## Section 1: Theorem 4 (`RAFA` Exponentially More Succinct Than `NFA` and `UFA`) -/

/-- Alphabet `Σ_n = Σ_a ∪ Σ_b` of size `2n` for Theorem 4 (`A_n`). -/
inductive Sym4 (n : Nat) : Type where
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq

/-- State space `{p₁,…,p_n, q₁,…,q_n, x}` of size `2n + 1` for `rafaA n`. -/
inductive State4 (n : Nat) : Type where
  | p (i : Fin n)
  | q (i : Fin n)
  | x
  deriving DecidableEq

/-- Explicit equivalence `State4 n ≃ Fin n ⊕ Fin n ⊕ Unit`. -/
def State4.equiv (n : Nat) : State4 n ≃ Fin n ⊕ Fin n ⊕ Unit where
  toFun
    | .p i => Sum.inl i
    | .q i => Sum.inr (Sum.inl i)
    | .x => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl i => .p i
    | Sum.inr (Sum.inl i) => .q i
    | Sum.inr (Sum.inr ()) => .x
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with i | (i | u) <;> [rfl; rfl; (cases u; rfl)]

/-- Finite type instance on `State4 n`. -/
instance instFintypeState4 (n : Nat) : Fintype (State4 n) :=
  Fintype.ofEquiv _ (State4.equiv n).symm

/-- Exact state count `|State4 n| = 2n + 1`. -/
theorem State4_card (n : Nat) : Fintype.card (State4 n) = 2 * n + 1 := by
  have h := Fintype.card_congr (State4.equiv n)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h
  omega

/-- Indicator for letters in `Σ_a`. -/
def isSym4A {n : Nat} : Sym4 n → Bool
  | .a _ => true
  | .b _ => false

/-- Indicator that the maximal post-`Σ_a*` suffix omits at least one symbol `b_j`. -/
def hasSuffixWitness (n : Nat) (w : List (Sym4 n)) : Bool :=
  (List.finRange n).any (fun j => !(w.dropWhile isSym4A).contains (.b j))

/-- Computable decision predicate for `A_n`: `w₁ = takeWhile Σ_a` has all `aᵢ` and `w₂ = dropWhile Σ_a`
omits some `bⱼ`. -/
def langA (n : Nat) (w : List (Sym4 n)) : Bool :=
  (List.finRange n).all (fun i => (w.takeWhile isSym4A).contains (.a i)) && hasSuffixWitness n w

/-- Residual AFA `A_n` over `State4 n` recognizing `langA n` for `n ≥ 1` (`2 ≤ n` for residuality). -/
def rafaA (n : Nat) : AFA (Sym4 n) (State4 n) where
  Q0 := PBool.mkAnd ((List.finRange n).map State4.p)
  F
    | .q _ => true
    | _ => false
  delta q s :=
    match q, s with
    | .p i, .a j =>
        if i == j then
          .or (.var (.p i)) (PBool.mkOr ((List.finRange n).map (fun k => PBool.var (.q k))))
        else .var (.p i)
    | .p _, .b _ => .var .x
    | .q i, .b j => if i == j then .var .x else .var (.q i)
    | .q i, .a _ => .var (.q i)
    | .x, _ => .var .x

-- Sink state `x` rejects every string.
private theorem rafaA_eval_x (n : Nat) (w : List (Sym4 n)) :
    (rafaA n).evalConfig (.var .x) w = false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [evalConfig_var_cons]; exact ih

-- States `q_i` accept iff `b_i` does not occur.
private theorem rafaA_eval_q (n : Nat) (i : Fin n) (w : List (Sym4 n)) :
    (rafaA n).evalConfig (.var (.q i)) w = !(w.contains (.b i)) := by
  induction w with
  | nil => rfl
  | cons s xs ih =>
      rw [evalConfig_var_cons]
      cases s with
      | a j => exact ih
      | b j =>
          change (rafaA n).evalConfig (if i == j then .var .x else .var (.q i)) xs = _
          by_cases hij : i = j
          · subst hij; simp [rafaA_eval_x]
          · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, ih, List.contains_cons]
            rw [beq_false_of_ne (fun h => hij (by cases h; rfl)), Bool.false_or]

-- Membership of `.b j` in `w` coincides with membership in `w.dropWhile isSym4A`.
private theorem contains_b_dropWhile_iff {n : Nat} (j : Fin n) (w : List (Sym4 n)) :
    (w.dropWhile isSym4A).contains (.b j) = w.contains (.b j) := by
  induction w with
  | nil => rfl
  | cons s xs ih =>
      cases s with
      | a k =>
          rw [show (Sym4.a k :: xs).dropWhile isSym4A = xs.dropWhile isSym4A from rfl, ih,
            List.contains_cons]
          rfl
      | b _ => rw [List.dropWhile_cons]; simp only [isSym4A, Bool.false_eq_true, ↓reduceIte]

-- States `p_i` accept iff `a_i` occurs in `w.takeWhile isSym4A` and some `b_k` is absent from `w`.
private theorem rafaA_eval_p (n : Nat) (i : Fin n) (w : List (Sym4 n)) :
    (rafaA n).evalConfig (.var (.p i)) w =
      ((w.takeWhile isSym4A).contains (.a i) && hasSuffixWitness n w) := by
  induction w with
  | nil => rfl
  | cons s xs ih =>
      rw [evalConfig_var_cons]
      cases s with
      | b k =>
          change (rafaA n).evalConfig (.var .x) xs = _
          rw [rafaA_eval_x]
          simp [isSym4A]
      | a j =>
          change (rafaA n).evalConfig (if i == j then
            .or (.var (.p i)) (PBool.mkOr ((List.finRange n).map (fun k => PBool.var (.q k))))
            else .var (.p i)) xs = _
          by_cases hij : i = j
          · subst hij
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [AFA.evalConfig_eq_eval]
            simp only [PBool.eval_or, PBool.eval_var, PBool.eval_mkOr, List.any_map,
              Function.comp_def]
            rw [ih]
            have hq : (List.finRange n).any (fun k =>
                (rafaA n).evalConfig (.var (.q k)) xs) = hasSuffixWitness n xs := by
              simp only [hasSuffixWitness]
              congr 1; funext k
              rw [rafaA_eval_q, contains_b_dropWhile_iff]
            rw [hq]
            have htw : ((.a i :: xs).takeWhile isSym4A).contains (.a i) = true := by
              simp [List.takeWhile_cons, isSym4A]
            have hdw : (.a i :: xs).dropWhile isSym4A = xs.dropWhile isSym4A := rfl
            simp only [htw, Bool.true_and, hasSuffixWitness, hdw]
            cases (List.takeWhile isSym4A xs).contains (.a i) <;>
              cases (List.finRange n).any (fun k => !(xs.dropWhile isSym4A).contains (.b k)) <;> rfl
          · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, ih]
            have hdw : (.a j :: xs).dropWhile isSym4A = xs.dropWhile isSym4A := rfl
            have ha : (Sym4.a i == Sym4.a j) = false :=
              beq_false_of_ne (fun h => hij (by cases h; rfl))
            simp only [List.takeWhile_cons, isSym4A, ↓reduceIte, List.contains_cons, ha,
              Bool.false_or, hasSuffixWitness, hdw]

/-- Exact language equality `(rafaA n).lang = langA n` whenever `1 ≤ n`. -/
theorem rafaA_lang (n : Nat) (hn : 1 ≤ n) : (rafaA n).lang = langA n := by
  funext w
  dsimp only [AFA.lang, AFA.eval]
  change (rafaA n).evalConfig (PBool.mkAnd ((List.finRange n).map State4.p)) w = _
  rw [AFA.evalConfig_eq_eval, PBool.eval_mkAnd]
  simp only [List.all_map, Function.comp_def]
  have hp : ∀ i : Fin n, (rafaA n).evalConfig (.var (.p i)) w =
      ((w.takeWhile isSym4A).contains (.a i) && hasSuffixWitness n w) :=
    fun i => rafaA_eval_p n i w
  simp only [hp]
  dsimp only [langA]
  cases hw : hasSuffixWitness n w
  · simp only [Bool.and_false, List.all_eq_false]
    exact ⟨⟨0, hn⟩, List.mem_finRange _, Bool.false_ne_true⟩
  · simp

/-- `rafaA n` is a residual AFA whenever `2 ≤ n`. -/
theorem rafaA_isResidual (n : Nat) (hn : 2 ≤ n) : IsResidual (rafaA n) := by
  intro q
  cases q with
  | x =>
      refine ⟨(List.finRange n).map Sym4.a ++ (List.finRange n).map Sym4.b, ?_⟩
      funext w
      change ((rafaA n).fromState .x).eval w = (rafaA n).lang _
      rw [rafaA_lang n (by omega), fromState_eval, rafaA_eval_x]
      have hallA : ∀ y ∈ (List.finRange n).map (Sym4.a : Fin n → Sym4 n), isSym4A y = true := by
        intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
      have hdw : ((List.finRange n).map Sym4.a ++ (List.finRange n).map Sym4.b ++ w).dropWhile
          isSym4A = ((List.finRange n).map Sym4.b ++ w).dropWhile isSym4A := by
        rw [List.append_assoc]
        exact dropWhile_append_true isSym4A _ _ hallA
      dsimp only [langA, hasSuffixWitness]
      rw [hdw]
      have hnone : ((List.finRange n).any fun j =>
          !(((List.finRange n).map Sym4.b ++ w).dropWhile isSym4A).contains (.b j)) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨j, hj, hnot⟩
        rw [contains_b_dropWhile_iff, not_contains_iff, List.mem_append, List.mem_map] at hnot
        exact hnot (Or.inl ⟨j, hj, rfl⟩)
      rw [hnone, Bool.and_false]
  | q i =>
      let bRest := ((List.finRange n).filter (fun j => j != i)).map Sym4.b
      have hb_ne : bRest ≠ [] := by
        intro hemp
        let k : Fin n := if i.val = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
        have hki : k ≠ i := by
          dsimp only [k]; split_ifs with hi
          · exact fun h => by have hv := congrArg Fin.val h; rw [hi] at hv; simp at hv
          · exact fun h => hi (congrArg Fin.val h.symm)
        have hmem : Sym4.b k ∈ bRest :=
          List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, bne_iff_ne.mpr hki⟩, rfl⟩
        rw [hemp] at hmem; cases hmem
      refine ⟨(List.finRange n).map Sym4.a ++ bRest, ?_⟩
      funext w
      change ((rafaA n).fromState (.q i)).eval w = (rafaA n).lang _
      rw [rafaA_lang n (by omega), fromState_eval, rafaA_eval_q]
      have hallA : ∀ y ∈ (List.finRange n).map (Sym4.a : Fin n → Sym4 n), isSym4A y = true := by
        intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
      obtain ⟨b0, bt, hb0⟩ := List.exists_cons_of_ne_nil hb_ne
      have hb0_isB : isSym4A b0 = false := by
        have hm : b0 ∈ bRest := hb0 ▸ List.mem_cons_self
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
      have htake : (((List.finRange n).map Sym4.a ++ bRest ++ w).takeWhile isSym4A) =
          (List.finRange n).map Sym4.a := by
        rw [List.append_assoc, hb0]
        exact takeWhile_append_head_false isSym4A _ _ hallA hb0_isB
      have hdrop : (((List.finRange n).map Sym4.a ++ bRest ++ w).dropWhile isSym4A) = bRest ++ w := by
        rw [List.append_assoc, hb0]
        simpa [hb0] using dropWhile_append_head_false isSym4A _ _ hallA hb0_isB
      dsimp only [langA, hasSuffixWitness]
      rw [htake, hdrop]
      have hall_in : ((List.finRange n).all fun k =>
          ((List.finRange n).map (Sym4.a : Fin n → Sym4 n)).contains (.a k)) = true :=
        List.all_eq_true.mpr (fun k hk => List.contains_iff_mem.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩))
      rw [hall_in, Bool.true_and]
      cases hw : w.contains (.b i)
      · simp only [Bool.not_false]; symm; rw [List.any_eq_true]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [not_contains_iff, List.mem_append]
        rintro (hm | hm)
        · obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
          cases heq; simp only [List.mem_filter, bne_iff_ne] at hk; exact hk.2 rfl
        · exact absurd (List.contains_iff_mem.mpr hm) (by rw [hw]; simp)
      · simp only [Bool.not_true]; symm; rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨j, hj, hnot⟩
        rw [not_contains_iff, List.mem_append] at hnot
        by_cases hij : j = i
        · subst hij; exact hnot (Or.inr (List.contains_iff_mem.mp hw))
        · exact hnot (Or.inl (List.mem_map.mpr
            ⟨j, List.mem_filter.mpr ⟨hj, bne_iff_ne.mpr hij⟩, rfl⟩))
  | p i =>
      let aRest := ((List.finRange n).filter (fun j => j != i)).map Sym4.a
      refine ⟨aRest, ?_⟩
      funext w
      change ((rafaA n).fromState (.p i)).eval w = (rafaA n).lang _
      rw [rafaA_lang n (by omega), fromState_eval, rafaA_eval_p]
      have hallA : ∀ y ∈ aRest, isSym4A y = true := by
        intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
      have htake : (aRest ++ w).takeWhile isSym4A = aRest ++ w.takeWhile isSym4A :=
        takeWhile_append_true isSym4A aRest w hallA
      have hdrop : (aRest ++ w).dropWhile isSym4A = w.dropWhile isSym4A :=
        dropWhile_append_true isSym4A aRest w hallA
      dsimp only [langA, hasSuffixWitness]
      rw [htake, hdrop]
      have hall_eq : ((List.finRange n).all fun k =>
          (aRest ++ w.takeWhile isSym4A).contains (.a k)) =
          (w.takeWhile isSym4A).contains (.a i) := by
        cases hwi : (w.takeWhile isSym4A).contains (.a i)
        · rw [List.all_eq_false]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.contains_iff_mem]
          intro hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm1
            cases heq; simp only [List.mem_filter, bne_iff_ne] at hk; exact hk.2 rfl
          · exact absurd (List.contains_iff_mem.mpr hm2) (by rw [hwi]; simp)
        · rw [List.all_eq_true]
          intro k _
          rw [List.contains_iff_mem, List.mem_append]
          by_cases hki : k = i
          · subst hki; exact Or.inr (List.contains_iff_mem.mp hwi)
          · exact Or.inl (List.mem_map.mpr
              ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, bne_iff_ne.mpr hki⟩, rfl⟩)
      rw [hall_eq]

-- Auxiliary list representation of `S ⊆ Fin n`.
private def symList4 {n : Nat} (f : Fin n → Sym4 n) (S : Finset (Fin n)) : List (Sym4 n) :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map f

private theorem mem_symList4_iff {n : Nat} {f : Fin n → Sym4 n} (hf : Function.Injective f)
    (S : Finset (Fin n)) (i : Fin n) : f i ∈ symList4 f S ↔ i ∈ S := by
  simp only [symList4, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, heq⟩ => hf heq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem langA_partA_true {n : Nat} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    langA n (symList4 .a S ++ symList4 .a Sᶜ) = true := by
  dsimp only [langA, hasSuffixWitness]
  have hallA : ∀ y ∈ symList4 .a S ++ symList4 .a Sᶜ, isSym4A y = true := by
    intro y hy
    rcases List.mem_append.mp hy with h | h <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl
  rw [takeWhile_eq_self_of isSym4A _ hallA, dropWhile_eq_nil_of isSym4A _ hallA]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun i _ => ?_,
    List.any_eq_true.mpr ⟨⟨0, hn⟩, List.mem_finRange _, by simp⟩⟩
  rw [List.contains_iff_mem, List.mem_append]
  by_cases hi : i ∈ S
  · exact Or.inl ((mem_symList4_iff (fun _ _ h => by cases h; rfl) S i).mpr hi)
  · exact Or.inr ((mem_symList4_iff (fun _ _ h => by cases h; rfl) Sᶜ i).mpr
      (Finset.mem_compl.mpr hi))

private theorem langA_partA_imp_subset {n : Nat} (S S' : Finset (Fin n))
    (h : langA n (symList4 .a S ++ symList4 .a S'ᶜ) = true) : S' ⊆ S := by
  dsimp only [langA] at h
  obtain ⟨hall, _⟩ := Bool.and_eq_true_iff.mp h
  intro i hi'
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hall i (List.mem_finRange i))
  have hm2 : Sym4.a i ∈ symList4 .a S ++ symList4 .a S'ᶜ := mem_of_mem_takeWhile' hm
  rcases List.mem_append.mp hm2 with h1 | h2
  · exact (mem_symList4_iff (fun _ _ h => by cases h; rfl) S i).mp h1
  · exact absurd ((mem_symList4_iff (fun _ _ h => by cases h; rfl) S'ᶜ i).mp h2)
      (Finset.mem_compl.not.mpr (not_not.mpr hi'))

private theorem langA_partB_false {n : Nat} (S : Finset (Fin n)) :
    langA n (((List.finRange n).map .a ++ symList4 .b S) ++ symList4 .b Sᶜ) = false := by
  rw [List.append_assoc]
  dsimp only [langA, hasSuffixWitness]
  have hallA : ∀ y ∈ (List.finRange n).map (Sym4.a : Fin n → Sym4 n), isSym4A y = true := by
    intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
  have hdw := dropWhile_append_true isSym4A ((List.finRange n).map .a)
    (symList4 .b S ++ symList4 .b Sᶜ) hallA
  rw [hdw]
  have hnone : ((List.finRange n).any fun j =>
      !((symList4 .b S ++ symList4 .b Sᶜ).dropWhile isSym4A).contains (.b j)) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨j, _, hnot⟩
    rw [contains_b_dropWhile_iff, not_contains_iff, List.mem_append] at hnot
    by_cases hj : j ∈ S
    · exact hnot (Or.inl ((mem_symList4_iff (fun _ _ h => by cases h; rfl) S j).mpr hj))
    · exact hnot (Or.inr ((mem_symList4_iff (fun _ _ h => by cases h; rfl) Sᶜ j).mpr
        (Finset.mem_compl.mpr hj)))
  rw [hnone, Bool.and_false]

private theorem langA_partB_imp_subset {n : Nat} (S S' : Finset (Fin n))
    (h : langA n (((List.finRange n).map .a ++ symList4 .b S) ++ symList4 .b S'ᶜ) = false) :
    S' ⊆ S := by
  rw [List.append_assoc] at h
  dsimp only [langA, hasSuffixWitness] at h
  have hallA : ∀ y ∈ (List.finRange n).map (Sym4.a : Fin n → Sym4 n), isSym4A y = true := by
    intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
  have hallB : ∀ y ∈ symList4 .b S ++ symList4 .b S'ᶜ, isSym4A y = false := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  have htw : ((List.finRange n).map (Sym4.a : Fin n → Sym4 n) ++
      (symList4 .b S ++ symList4 .b S'ᶜ)).takeWhile isSym4A = (List.finRange n).map .a := by
    cases hb : symList4 .b S ++ symList4 .b S'ᶜ with
    | nil => simp [takeWhile_eq_self_of isSym4A _ hallA]
    | cons y ys =>
        have hy : isSym4A y = false := hallB y (hb ▸ List.mem_cons_self)
        exact takeWhile_append_head_false isSym4A _ ys hallA hy
  have hall_in : ((List.finRange n).all fun i =>
      (((List.finRange n).map (Sym4.a : Fin n → Sym4 n) ++
        (symList4 .b S ++ symList4 .b S'ᶜ)).takeWhile isSym4A).contains (.a i)) = true := by
    rw [htw, List.all_eq_true]
    exact fun i hi => List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [hall_in, Bool.true_and, Bool.eq_false_iff, ne_eq, List.any_eq_true] at h
  intro j hj'
  by_contra hj
  apply h
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [contains_b_dropWhile_iff, not_contains_iff, List.mem_append]
  rintro (hm | hm)
  · obtain ⟨_, _, hne⟩ := List.mem_map.mp hm; cases hne
  · rcases List.mem_append.mp hm with h1 | h2
    · exact hj ((mem_symList4_iff (fun _ _ h => by cases h; rfl) S j).mp h1)
    · exact (Finset.mem_compl.mp ((mem_symList4_iff (fun _ _ h => by cases h; rfl) S'ᶜ j).mp h2))
        hj'

/-- Explicit `n = 0` boundary counterexample (`[BerndtLLR17-E4]`): `rafaA 0` accepts `[]` because
its empty conjunction initial configuration evaluates to `true`, whereas `langA 0 [] = false`. -/
theorem theorem4_n0_edge_refutation :
    (rafaA 0).lang ≠ langA 0 ∧ langA 0 [] = false ∧ (rafaA 0).eval [] = true := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  have := congrFun h []
  simp [AFA.lang, AFA.eval, rafaA, PBool.mkAnd, langA, hasSuffixWitness] at this

/-- **Theorem 4 (Berndt et al., 2017, repaired `even n ≥ 2`):** For every even `n ≥ 2`, `rafaA n`
is a `(2n + 1)`-state residual AFA recognizing `langA n`, while every NFA and every UFA
recognizing `langA n` requires at least `Nat.choose n (n / 2)` states. -/
theorem theorem4_rafa_vs_nfa_and_ufa (n : Nat) (_hn_even : n % 2 = 0) (hn2 : 2 ≤ n) :
    (Fintype.card (State4 n) = 2 * n + 1 ∧ (rafaA n).lang = langA n ∧ IsResidual (rafaA n)) ∧
    (∀ {Q : Type} [Fintype Q] (N : AFA (Sym4 n) Q),
      N.IsNFA → N.lang = langA n → Nat.choose n (n / 2) ≤ Fintype.card Q) ∧
    (∀ {Q : Type} [Fintype Q] (U : AFA (Sym4 n) Q),
      U.IsUFA → U.lang = langA n → Nat.choose n (n / 2) ≤ Fintype.card Q) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let Half := { S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2) }
  have hcardHalf : Fintype.card Half = Nat.choose n (n / 2) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  refine ⟨⟨State4_card n, rafaA_lang n hn1, rafaA_isResidual n hn2⟩, ?_, ?_⟩
  · intro Q _ N hN hN_lang
    have hex : ∀ S : Half, ∃ q : Q,
        N.reachPred (fun s => N.Q0.HasVar s) (symList4 .a S.1) q ∧
        N.evalConfig (.var q) (symList4 .a S.1ᶜ) = true := by
      intro S
      have heval : N.eval (symList4 .a S.1 ++ symList4 .a S.1ᶜ) = true := by
        change N.lang _ = true; rw [hN_lang]; exact langA_partA_true hn1 S.1
      exact (N.nfa_eval_append_iff hN (symList4 .a S.1) (symList4 .a S.1ᶜ)).mp heval
    choose qOf hq using hex
    have hinj : Function.Injective qOf := by
      intro S₁ S₂ heq
      have hacc : N.eval (symList4 .a S₁.1 ++ symList4 .a S₂.1ᶜ) = true :=
        (N.nfa_eval_append_iff hN _ _).mpr ⟨qOf S₁, (hq S₁).1, heq ▸ (hq S₂).2⟩
      change N.lang _ = true at hacc; rw [hN_lang] at hacc
      have hsub := langA_partA_imp_subset S₁.1 S₂.1 hacc
      have hcard1 := (Finset.mem_powersetCard.mp S₁.2).2
      have hcard2 := (Finset.mem_powersetCard.mp S₂.2).2
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hle := Fintype.card_le_of_injective qOf hinj
    rwa [hcardHalf] at hle
  · intro Q _ U hU hU_lang
    have hex : ∀ S : Half, ∃ q : Q,
        U.reachPred (fun s => U.Q0.HasVar s) ((List.finRange n).map .a ++ symList4 .b S.1) q ∧
        U.evalConfig (.var q) (symList4 .b S.1ᶜ) = false := by
      intro S
      have heval : U.eval (((List.finRange n).map .a ++ symList4 .b S.1) ++
          symList4 .b S.1ᶜ) = false := by
        change U.lang _ = false; rw [hU_lang]; exact langA_partB_false S.1
      exact (U.ufa_eval_append_false_iff hU _ _).mp heval
    choose qOf hq using hex
    have hinj : Function.Injective qOf := by
      intro S₁ S₂ heq
      have hrej : U.eval (((List.finRange n).map .a ++ symList4 .b S₁.1) ++
          symList4 .b S₂.1ᶜ) = false :=
        (U.ufa_eval_append_false_iff hU _ _).mpr ⟨qOf S₁, (hq S₁).1, heq ▸ (hq S₂).2⟩
      change U.lang _ = false at hrej; rw [hU_lang] at hrej
      have hsub := langA_partB_imp_subset S₁.1 S₂.1 hrej
      have hcard1 := (Finset.mem_powersetCard.mp S₁.2).2
      have hcard2 := (Finset.mem_powersetCard.mp S₂.2).2
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hle := Fintype.card_le_of_injective qOf hinj
    rwa [hcardHalf] at hle

/-! ## Section 2: Lemma 13 & Theorem 5 (`UFA`/`NFA` Exponentially More Succinct Than `RAFA`) -/

/-- **Lemma 13 (Berndt et al., 2017):** For any AFA `A` accepting `L` and any prefix `w`, the
configuration `φ_w := A.stepWord A.Q0 w` satisfies `L(A.fromConfig φ_w) = residualLang L w`. -/
theorem lemma13_residual_stepWord_language {α Q : Type} (A : AFA α Q) {L : List α → Bool}
    (hA : A.lang = L) (w : List α) :
    (A.fromConfig (A.stepWord A.Q0 w)).lang = residualLang L w := by
  funext v
  change (A.fromConfig (A.stepWord A.Q0 w)).evalConfig (A.stepWord A.Q0 w) v = L (w ++ v)
  rw [A.fromConfig_evalConfig, AFA.evalConfig_eq_eval, ← AFA.eval_append]
  change A.lang (w ++ v) = L (w ++ v)
  rw [hA]

/-- State space `{p, q, a₁,…,a_n, b₁,…,b_n}` of size `2n + 2` for `ufaB n`. -/
inductive State5 (n : Nat) : Type where
  | p
  | q
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq

/-- Explicit equivalence `State5 n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n`. -/
def State5.equiv (n : Nat) : State5 n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .p => Sum.inl ()
    | .q => Sum.inr (Sum.inl ())
    | .a i => Sum.inr (Sum.inr (Sum.inl i))
    | .b i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl () => .p
    | Sum.inr (Sum.inl ()) => .q
    | Sum.inr (Sum.inr (Sum.inl i)) => .a i
    | Sum.inr (Sum.inr (Sum.inr i)) => .b i
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with u | (u | (i | i)) <;> [cases u; cases u; rfl; rfl] <;> rfl

/-- Finite type instance on `State5 n`. -/
instance instFintypeState5 (n : Nat) : Fintype (State5 n) :=
  Fintype.ofEquiv _ (State5.equiv n).symm

/-- Exact state count `|State5 n| = 2n + 2`. -/
theorem State5_card (n : Nat) : Fintype.card (State5 n) = 2 * n + 2 := by
  have h := Fintype.card_congr (State5.equiv n)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h
  omega

/-- Binary periodic language `B_n = {w* w₀ | w ∈ Bool^n, w₀ <+: w}` (`n ≥ 1`), decided
recursively by checking `x == xs[n - 1]` whenever `n - 1 < xs.length`. -/
def langB (n : Nat) : List Bool → Bool
  | [] => true
  | x :: xs => (if _h : n - 1 < xs.length then x == xs[n - 1] else true) && langB n xs

/-- Universal finite automaton `U_n` of `2n + 2` states recognizing `langB n` for `1 ≤ n`. -/
def ufaB (n : Nat) (hn : 1 ≤ n) : AFA Bool (State5 n) where
  Q0 := .var .p
  F
    | .q => false
    | _ => true
  delta s c :=
    match s with
    | .p => .and (.var .p) (.var (if c then .b ⟨0, hn⟩ else .a ⟨0, hn⟩))
    | .q => .var .q
    | .a i =>
        if hi : i.val + 1 < n then .var (.a ⟨i.val + 1, hi⟩)
        else if !c then .var .p else .var .q
    | .b i =>
        if hi : i.val + 1 < n then .var (.b ⟨i.val + 1, hi⟩)
        else if c then .var .p else .var .q

/-- `ufaB n hn` is a universal finite automaton (`IsUFA`). -/
theorem ufaB_isUFA (n : Nat) (hn : 1 ≤ n) : (ufaB n hn).IsUFA := by
  refine ⟨trivial, fun s c => ?_⟩
  cases s with
  | p => exact ⟨trivial, trivial⟩
  | q => exact trivial
  | a i => dsimp only [ufaB]; split_ifs <;> trivial
  | b i => dsimp only [ufaB]; split_ifs <;> trivial

private theorem ufaB_eval_q (n : Nat) (hn : 1 ≤ n) (w : List Bool) :
    (ufaB n hn).evalConfig (.var .q) w = false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [evalConfig_var_cons]; exact ih

private theorem langB_tail {n : Nat} {x : Bool} {xs : List Bool}
    (h : langB n (x :: xs) = true) : langB n xs = true := by
  dsimp only [langB] at h
  exact (Bool.and_eq_true_iff.mp h).2

private theorem langB_drop {n : Nat} : ∀ (k : Nat) (w : List Bool),
    langB n w = true → langB n (w.drop k) = true
  | 0, w, hw => by simpa using hw
  | _ + 1, [], _ => rfl
  | k + 1, _ :: xs, hw => langB_drop k xs (langB_tail hw)

private theorem ufaB_eval_all (n : Nat) (hn : 1 ≤ n) (w : List Bool) :
    (ufaB n hn).evalConfig (.var .p) w = langB n w ∧
    (∀ i : Fin n, (ufaB n hn).evalConfig (.var (.a i)) w =
      if h : n - 1 - i.val < w.length then !(w[n - 1 - i.val]) && langB n (w.drop (n - i.val))
      else true) ∧
    (∀ i : Fin n, (ufaB n hn).evalConfig (.var (.b i)) w =
      if h : n - 1 - i.val < w.length then w[n - 1 - i.val] && langB n (w.drop (n - i.val))
      else true) := by
  induction w with
  | nil =>
      refine ⟨rfl, fun i => ?_, fun i => ?_⟩ <;> simp [AFA.evalConfig, ufaB]
  | cons c xs ih =>
      obtain ⟨ihp, iha, ihb⟩ := ih
      have ha' : ∀ i : Fin n, (ufaB n hn).evalConfig (.var (.a i)) (c :: xs) =
          if h : n - 1 - i.val < (c :: xs).length then
            !((c :: xs)[n - 1 - i.val]) && langB n ((c :: xs).drop (n - i.val))
          else true := by
        intro i
        rw [evalConfig_var_cons]
        by_cases hi : i.val + 1 < n
        · have hδ : (ufaB n hn).delta (.a i) c = .var (.a ⟨i.val + 1, hi⟩) := by
            dsimp only [ufaB]; split_ifs; rfl
          rw [hδ, iha ⟨i.val + 1, hi⟩]
          dsimp only
          by_cases h1 : n - 1 - (i.val + 1) < xs.length
          · have h2 : n - 1 - i.val < (c :: xs).length := by simp; omega
            split_ifs
            have heq : n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 := by omega
            have hdrop : (c :: xs).drop (n - i.val) = xs.drop (n - (i.val + 1)) := by
              rw [show n - i.val = (n - (i.val + 1)) + 1 from by omega, List.drop_succ_cons]
            simp only [heq, List.getElem_cons_succ, hdrop]
          · have h2 : ¬ (n - 1 - i.val < (c :: xs).length) := by simp; omega
            split_ifs
            rfl
        · have hlt : n - 1 - i.val < (c :: xs).length := by simp; omega
          have h0 : n - 1 - i.val = 0 := by omega
          have h1 : n - i.val = 1 := by omega
          cases c
          · have hδ : (ufaB n hn).delta (.a i) false = .var .p := by
              dsimp only [ufaB]; split_ifs <;> first | contradiction | rfl
            rw [hδ, ihp]
            split_ifs
            simp [h0, h1]
          · have hδ : (ufaB n hn).delta (.a i) true = .var .q := by
              dsimp only [ufaB]; split_ifs <;> first | contradiction | rfl
            rw [hδ, ufaB_eval_q]
            split_ifs
            simp [h0, h1]
      have hb' : ∀ i : Fin n, (ufaB n hn).evalConfig (.var (.b i)) (c :: xs) =
          if h : n - 1 - i.val < (c :: xs).length then
            (c :: xs)[n - 1 - i.val] && langB n ((c :: xs).drop (n - i.val))
          else true := by
        intro i
        rw [evalConfig_var_cons]
        by_cases hi : i.val + 1 < n
        · have hδ : (ufaB n hn).delta (.b i) c = .var (.b ⟨i.val + 1, hi⟩) := by
            dsimp only [ufaB]; split_ifs; rfl
          rw [hδ, ihb ⟨i.val + 1, hi⟩]
          dsimp only
          by_cases h1 : n - 1 - (i.val + 1) < xs.length
          · have h2 : n - 1 - i.val < (c :: xs).length := by simp; omega
            split_ifs
            have heq : n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 := by omega
            have hdrop : (c :: xs).drop (n - i.val) = xs.drop (n - (i.val + 1)) := by
              rw [show n - i.val = (n - (i.val + 1)) + 1 from by omega, List.drop_succ_cons]
            simp only [heq, List.getElem_cons_succ, hdrop]
          · have h2 : ¬ (n - 1 - i.val < (c :: xs).length) := by simp; omega
            split_ifs
            rfl
        · have hlt : n - 1 - i.val < (c :: xs).length := by simp; omega
          have h0 : n - 1 - i.val = 0 := by omega
          have h1 : n - i.val = 1 := by omega
          cases c
          · have hδ : (ufaB n hn).delta (.b i) false = .var .q := by
              dsimp only [ufaB]; split_ifs <;> first | contradiction | rfl
            rw [hδ, ufaB_eval_q]
            split_ifs
            simp [h0, h1]
          · have hδ : (ufaB n hn).delta (.b i) true = .var .p := by
              dsimp only [ufaB]; split_ifs <;> first | contradiction | rfl
            rw [hδ, ihp]
            split_ifs
            simp [h0, h1]
      refine ⟨?_, ha', hb'⟩
      rw [evalConfig_var_cons]
      change (ufaB n hn).evalConfig
        (.and (.var .p) (.var (if c then .b ⟨0, hn⟩ else .a ⟨0, hn⟩))) xs = _
      rw [AFA.evalConfig_eq_eval, PBool.eval_and, ← AFA.evalConfig_eq_eval,
        ← AFA.evalConfig_eq_eval, ihp]
      dsimp only [langB]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, iha ⟨0, hn⟩, Nat.sub_zero]
        split_ifs with hlt
        · cases hB : langB n xs
          · simp
          · have hd : langB n (xs.drop n) = true := langB_drop n xs hB
            simp [hd]
        · simp
      · simp only [↓reduceIte, ihb ⟨0, hn⟩, Nat.sub_zero]
        split_ifs with hlt
        · cases hB : langB n xs
          · simp
          · have hd : langB n (xs.drop n) = true := langB_drop n xs hB
            simp [hd]
        · simp

/-- Exact language equality `(ufaB n hn).lang = langB n`. -/
theorem ufaB_lang (n : Nat) (hn : 1 ≤ n) : (ufaB n hn).lang = langB n := by
  funext w
  exact (ufaB_eval_all n hn w).1

/-- Dual `(2n + 2)`-state NFA recognizing the complement `fun w => !(langB n w)`. -/
theorem dual_ufaB_nfa (n : Nat) (hn : 1 ≤ n) :
    (ufaB n hn).dual.IsNFA ∧ (ufaB n hn).dual.lang = fun w => !(langB n w) :=
  ⟨AFA.dual_isNFA_of_isUFA (ufaB_isUFA n hn),
   (AFA.dual_lang (ufaB n hn)).trans (congrArg (fun f w => !(f w)) (ufaB_lang n hn))⟩

-- Flip the first bit of a nonempty binary word (`[BerndtLLR17-E5]` witness).
private def flipFirst : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

private theorem flipFirst_length (v : List Bool) : (flipFirst v).length = v.length := by
  cases v <;> rfl

-- Encode `k : Fin (2 ^ n)` as an `n`-bit `List Bool`.
private def wordOfFin {n : Nat} (k : Fin (2 ^ n)) : List Bool :=
  (List.finRange n).map (fun i => k.val.testBit i.val)

private theorem wordOfFin_length {n : Nat} (k : Fin (2 ^ n)) : (wordOfFin k).length = n := by
  simp [wordOfFin]

private theorem wordOfFin_injective {n : Nat} : Function.Injective (wordOfFin (n := n)) := by
  intro k₁ k₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hget := congrArg (fun l : List Bool => l[i]?) h
    simp only [wordOfFin, List.getElem?_eq_getElem (by simp; omega :
      i < ((List.finRange n).map (fun j : Fin n => k₁.val.testBit j.val)).length),
      List.getElem?_eq_getElem (by simp; omega :
      i < ((List.finRange n).map (fun j : Fin n => k₂.val.testBit j.val)).length),
      List.getElem_map, List.getElem_finRange] at hget
    exact Option.some.inj hget
  · have hlt : n ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k₁.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k₂.isLt hpow)]

private theorem langB_eq_true_iff (n : Nat) (hn : 1 ≤ n) (w : List Bool) :
    langB n w = true ↔ ∀ (i : Nat) (hi : i + n < w.length), w[i] = w[i + n] := by
  induction w with
  | nil => simp [langB]
  | cons x xs ih =>
      dsimp only [langB]
      rw [Bool.and_eq_true_iff, ih]
      constructor
      · rintro ⟨hhead, hrest⟩ i hi
        cases i with
        | zero =>
            split_ifs at hhead
            · rw [beq_iff_eq] at hhead
              simp only [Nat.zero_add, List.getElem_cons_zero]
              have hget : (x :: xs)[n] = xs[n - 1] := by
                cases n with | zero => omega | succ m => simp
              rw [hget]; exact hhead
            · simp at hi; omega
        | succ j =>
            simp only [Nat.add_right_comm, List.getElem_cons_succ]
            exact hrest j (by simp at hi; omega)
      · intro hall
        refine ⟨?_, fun j hj => ?_⟩
        · split_ifs with hlt
          · have hi0 : 0 + n < (x :: xs).length := by simp; omega
            have h0 := hall 0 hi0
            simp only [Nat.zero_add, List.getElem_cons_zero] at h0
            have hget : (x :: xs)[n] = xs[n - 1] := by
              cases n with | zero => omega | succ m => simp
            rw [hget] at h0
            exact beq_iff_eq.mpr h0
          · rfl
        · have hij : (j + 1) + n < (x :: xs).length := by simp; omega
          simpa only [Nat.add_right_comm, List.getElem_cons_succ] using hall (j + 1) hij

private theorem langB_self_concat (n : Nat) (hn : 1 ≤ n) {v : List Bool} (hv : v.length = n) :
    langB n (v ++ v) = true := by
  rw [langB_eq_true_iff n hn]
  intro i hi
  have hil : i < v.length := by simp [hv] at hi ⊢; omega
  have hir : i + n - v.length = i := by omega
  rw [List.getElem_append_left hil, List.getElem_append_right (by omega)]
  simp [hir]

private theorem langB_eq_of_len (n : Nat) (hn : 1 ≤ n) {v z : List Bool}
    (hv : v.length = n) (hz : z.length = n) (h : langB n (v ++ z) = true) : z = v := by
  rw [langB_eq_true_iff n hn] at h
  apply List.ext_getElem (by omega)
  intro i hiz hiv
  have hi : i + n < (v ++ z).length := by simp [hv, hz] at hiz ⊢; omega
  have heq := h i hi
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at heq
  simpa [hv] using heq.symm

private theorem langB_flipFirst_of_short (n : Nat) (hn : 1 ≤ n) {u v : List Bool}
    (hu : u.length < n) (hv : v.length = n) (h : langB n (u ++ v) = true) :
    langB n (u ++ flipFirst v) = true := by
  rw [langB_eq_true_iff n hn] at h ⊢
  intro i hi
  have hiu : i < u.length := by simp [flipFirst_length, hv] at hi; omega
  have hidx_pos : 1 ≤ i + n - u.length := by omega
  have h1 : i + n < (u ++ v).length := by simpa [flipFirst_length] using hi
  have heq := h i h1
  rw [List.getElem_append_left hiu, List.getElem_append_right (by omega)] at heq ⊢
  rw [heq]
  cases v with
  | nil => simp at hv; omega
  | cons b bs =>
      have hpos : ∃ m, i + n - u.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      obtain ⟨m, hm⟩ := hpos
      simp only [flipFirst, hm, List.getElem_cons_succ]

private theorem langB_eq_drop_of_long (n : Nat) (hn : 1 ≤ n) {u v : List Bool}
    (hu : n ≤ u.length) (hv : v.length = n) (h : langB n (u ++ v) = true) :
    v = u.drop (u.length - n) := by
  rw [langB_eq_true_iff n hn] at h
  apply List.ext_getElem (by rw [hv, List.length_drop]; omega)
  intro j hjv hjd
  have hij : (u.length - n + j) + n < (u ++ v).length := by simp [hv] at hjv ⊢; omega
  have heq := h (u.length - n + j) hij
  have hi_lt : u.length - n + j < u.length := by omega
  rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)] at heq
  have hr : u.length - n + j + n - u.length = j := by omega
  rw [List.getElem_drop]
  simpa [hr] using heq.symm

-- Unified RAFA lower bound via first-bit flip (`same = true` for `B_n`, `same = false` for `¬ B_n`).
private theorem theorem5_rafa_lower_bound_core (n : Nat) (hn : 1 ≤ n) (same : Bool)
    {Q : Type} [Fintype Q] (A : AFA Bool Q)
    (hA_lang : A.lang = if same then langB n else fun w => !(langB n w))
    (hA_res : IsResidual A) :
    2 ^ n ≤ Fintype.card Q := by
  classical
  choose uOf huOf using hA_res
  have hex : ∀ k : Fin (2 ^ n), ∃ q : Q,
      n ≤ (uOf q).length ∧ langB n (uOf q ++ wordOfFin k) = true := by
    intro k
    let v := wordOfFin k
    have hv : v.length = n := wordOfFin_length k
    let φ := A.stepWord A.Q0 v
    have hsat : ∃ S : List Q,
        (∀ q ∈ S, langB n (uOf q ++ v) = true) ∧
        (∀ z : List Bool, (∀ q ∈ S, langB n (uOf q ++ z) = true) → langB n (v ++ z) = true) := by
      cases same
      · simp only [Bool.false_eq_true, ↓reduceIte] at hA_lang
        have hdual : φ.dual.eval (fun q => !((A.fromState q).eval v)) = true := by
          rw [PBool.eval_dual]
          have hev : φ.eval (fun q => (A.fromState q).eval v) = A.eval (v ++ v) := by
            have hc := PBool.eval_congr_on φ (val₁ := fun q => (A.fromState q).eval v)
              (val₂ := fun q => A.evalConfig (.var q) v) (fun q _ => fromState_eval A q v)
            rw [hc, ← AFA.eval_append]
          rw [hev, show A.eval (v ++ v) = A.lang (v ++ v) from rfl, hA_lang]
          dsimp only
          rw [langB_self_concat n hn hv]
          rfl
        obtain ⟨S, hS1, hS2⟩ := PBool.exists_witness_list hdual
        refine ⟨S, fun q hq => ?_, fun z hz => ?_⟩
        · have hq0 := hS1 q hq
          rw [Bool.not_eq_true'] at hq0
          change (A.fromState q).lang v = false at hq0
          rw [huOf q, residualLang, hA_lang] at hq0
          simpa using hq0
        · have hfalse : φ.dual.eval (fun q => !((A.fromState q).eval z)) = true := by
            apply hS2
            intro q hq
            have hqz := hz q hq
            rw [Bool.not_eq_true']
            change (A.fromState q).lang z = false
            rw [huOf q, residualLang, hA_lang]
            simp [hqz]
          rw [PBool.eval_dual] at hfalse
          have hev : φ.eval (fun q => (A.fromState q).eval z) = A.eval (v ++ z) := by
            have hc := PBool.eval_congr_on φ (val₁ := fun q => (A.fromState q).eval z)
              (val₂ := fun q => A.evalConfig (.var q) z) (fun q _ => fromState_eval A q z)
            rw [hc, ← AFA.eval_append]
          rw [hev, show A.eval (v ++ z) = A.lang (v ++ z) from rfl, hA_lang] at hfalse
          simpa using hfalse
      · simp only [↓reduceIte] at hA_lang
        have hself : φ.eval (fun q => (A.fromState q).eval v) = true := by
          have hc := PBool.eval_congr_on φ (val₁ := fun q => (A.fromState q).eval v)
            (val₂ := fun q => A.evalConfig (.var q) v) (fun q _ => fromState_eval A q v)
          rw [hc, ← AFA.eval_append]
          change A.lang (v ++ v) = true
          rw [hA_lang, langB_self_concat n hn hv]
        obtain ⟨S, hS1, hS2⟩ := PBool.exists_witness_list hself
        refine ⟨S, fun q hq => ?_, fun z hz => ?_⟩
        · have hq0 : (A.fromState q).lang v = true := hS1 q hq
          rw [huOf q, residualLang, hA_lang] at hq0
          exact hq0
        · have htrue : φ.eval (fun q => (A.fromState q).eval z) = true := by
            apply hS2
            intro q hq
            change (A.fromState q).lang z = true
            rw [huOf q, residualLang, hA_lang]
            exact hz q hq
          have hc := PBool.eval_congr_on φ (val₁ := fun q => (A.fromState q).eval z)
            (val₂ := fun q => A.evalConfig (.var q) z) (fun q _ => fromState_eval A q z)
          rw [hc, ← AFA.eval_append] at htrue
          change A.lang (v ++ z) = true at htrue
          rwa [hA_lang] at htrue
    obtain ⟨S, hS1, hS2⟩ := hsat
    by_contra hnone
    have hshort : ∀ q ∈ S, (uOf q).length < n := fun q hq =>
      Nat.lt_of_not_ge (fun hge => hnone ⟨q, hge, hS1 q hq⟩)
    have hflip : ∀ q ∈ S, langB n (uOf q ++ flipFirst v) = true := fun q hq =>
      langB_flipFirst_of_short n hn (hshort q hq) hv (hS1 q hq)
    have hbv : langB n (v ++ flipFirst v) = true := hS2 (flipFirst v) hflip
    have heqv := langB_eq_of_len n hn hv (by rw [flipFirst_length, hv]) hbv
    cases hv0 : v with
    | nil => simp [hv0] at hv; omega
    | cons b bs =>
        rw [hv0, flipFirst] at heqv
        have hhd := congrArg List.head? heqv
        simp at hhd
  choose qOf hq using hex
  have hinj : Function.Injective qOf := by
    intro k₁ k₂ heq
    have h1 := langB_eq_drop_of_long n hn (hq k₁).1 (wordOfFin_length k₁) (hq k₁).2
    have h2 := langB_eq_drop_of_long n hn (hq k₂).1 (wordOfFin_length k₂) (hq k₂).2
    rw [heq] at h1
    exact wordOfFin_injective (h1.trans h2.symm)
  have hle := Fintype.card_le_of_injective qOf hinj
  rwa [Fintype.card_fin] at hle

/-- **Theorem 5 (Berndt et al., 2017, repaired first-bit flip):** For every `n ≥ 1`, `langB n` is
recognized by the `(2n + 2)`-state UFA `ufaB n` (and its complement by the `(2n + 2)`-state NFA
`(ufaB n).dual`), whereas every residual AFA recognizing `langB n` or `¬ langB n` requires at
least `2 ^ n` states. -/
theorem theorem5_rafa_vs_ufa_and_nfa (n : Nat) (hn : 1 ≤ n) :
    (Fintype.card (State5 n) = 2 * n + 2 ∧
      (ufaB n hn).IsUFA ∧ (ufaB n hn).lang = langB n ∧
      (ufaB n hn).dual.IsNFA ∧ (ufaB n hn).dual.lang = fun w => !(langB n w)) ∧
    (∀ {Q : Type} [Fintype Q] (A : AFA Bool Q),
      A.lang = langB n → IsResidual A → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ {Q : Type} [Fintype Q] (A : AFA Bool Q),
      A.lang = (fun w => !(langB n w)) → IsResidual A → 2 ^ n ≤ Fintype.card Q) :=
  ⟨⟨State5_card n, ufaB_isUFA n hn, ufaB_lang n hn,
      (dual_ufaB_nfa n hn).1, (dual_ufaB_nfa n hn).2⟩,
   fun A hL hR => theorem5_rafa_lower_bound_core n hn true A hL hR,
   fun A hL hR => theorem5_rafa_lower_bound_core n hn false A hL hR⟩

/-- Explicit counterexample refuting the literal residual-language trichotomy (`[BerndtLLR17-E5]`):
on `B₂`, `[false, false]⁻¹ B₂` and `[true, true]⁻¹ B₂` are non-disjoint (both accept `[]`), yet
neither residual language is contained in the other. -/
theorem theorem5_trichotomy_refutation_n2 :
    ∃ u u' : List Bool,
      residualLang (langB 2) u [] = true ∧
      residualLang (langB 2) u' [] = true ∧
      (∃ w : List Bool,
        residualLang (langB 2) u w = true ∧ residualLang (langB 2) u' w = false) ∧
      (∃ w : List Bool,
        residualLang (langB 2) u' w = true ∧ residualLang (langB 2) u w = false) := by
  refine ⟨[false, false], [true, true], by decide, by decide,
    ⟨[false, false], by decide, by decide⟩, ⟨[true, true], by decide, by decide⟩⟩

/-! ## Section 3: Theorem 6 (`RAFA` Double-Exponentially More Succinct Than `DFA`) -/

/-- Alphabet `Σ_n = {a, b, ♯, $} ∪ {sᵢ | 1 < i ≤ n} ∪ {s_{i,σ} | 1 ≤ i ≤ n, σ ∈ {a, b}}`
for Theorem 6 (`C_n`), with pairwise constructor disjointness (`[BerndtLLR17-E6]`). -/
inductive Sym6 (n : Nat) : Type where
  | a
  | b
  | sep
  | dollar
  | sIdx (i : Fin (n - 1))
  | sPair (i : Fin n) (σ : Bool)
  deriving DecidableEq

/-- State space `{qᵢ, q_{i,σ}, q_{i,σ,j} | 1 ≤ i ≤ n, σ ∈ {a,b}, 0 ≤ j ≤ n}` of size
`2n² + 5n` for `rafaC n`. -/
inductive State6 (n : Nat) : Type where
  | q (i : Fin n)
  | qPair (i : Fin n) (σ : Bool)
  | qTrip (i : Fin n) (σ : Bool) (j : Fin (n + 1))
  deriving DecidableEq

/-- Explicit equivalence `State6 n ≃ Fin n ⊕ (Fin n × Bool) ⊕ (Fin n × Bool × Fin (n + 1))`. -/
def State6.equiv (n : Nat) :
    State6 n ≃ Fin n ⊕ (Fin n × Bool) ⊕ (Fin n × Bool × Fin (n + 1)) where
  toFun
    | .q i => Sum.inl i
    | .qPair i σ => Sum.inr (Sum.inl (i, σ))
    | .qTrip i σ j => Sum.inr (Sum.inr (i, σ, j))
  invFun
    | Sum.inl i => .q i
    | Sum.inr (Sum.inl (i, σ)) => .qPair i σ
    | Sum.inr (Sum.inr (i, σ, j)) => .qTrip i σ j
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | (p | t)
    · rfl
    · rcases p with ⟨i, σ⟩; rfl
    · rcases t with ⟨i, σ, j⟩; rfl

/-- Finite type instance on `State6 n`. -/
instance instFintypeState6 (n : Nat) : Fintype (State6 n) :=
  Fintype.ofEquiv _ (State6.equiv n).symm

/-- Exact state count `|State6 n| = 2n² + 5n`. -/
theorem State6_card (n : Nat) : Fintype.card (State6 n) = 2 * n * n + 5 * n := by
  have h := Fintype.card_congr (State6.equiv n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at h
  have h1 : n * (2 * n) = 2 * n * n := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have h2 : n * 2 = 2 * n := Nat.mul_comm n 2
  omega

/-- Binary symbol encoding in `Sym6 n` (`false ↦ a`, `true ↦ b`). -/
def symOfBool {n : Nat} (σ : Bool) : Sym6 n :=
  if σ then .b else .a

/-- Indicator for binary letters `{a, b}` in `Sym6 n`. -/
def isSym6AB {n : Nat} : Sym6 n → Bool
  | .a => true
  | .b => true
  | _ => false

/-- Indicator for prefix letters `{a, b, ♯}` in `Sym6 n` (`[BerndtLLR17-E6]`). -/
def isABSep {n : Nat} : Sym6 n → Bool
  | .a => true
  | .b => true
  | .sep => true
  | _ => false

/-- Residual language of state `q_{i, σ, j}`: `n - j` letters in `{a, b}` with `σ` at `i - j` if
`j ≤ i`. -/
def tripTarget (n : Nat) (i : Fin n) (σ : Bool) (j : Fin (n + 1)) (w : List (Sym6 n)) : Bool :=
  w.length == n - j.val && w.all isSym6AB &&
  (if _h : j.val ≤ i.val then w[i.val - j.val]? == some (symOfBool σ) else true)

/-- Residual language of state `q_{i, σ}`: `{a, b, ♯}* $ post` with `post ∈ {a, b}^n` and
`post[i] = σ`. -/
def pairTarget (n : Nat) (i : Fin n) (σ : Bool) (w : List (Sym6 n)) : Bool :=
  match w.dropWhile isABSep with
  | .dollar :: post => post.length == n && post.all isSym6AB && post[i.val]? == some (symOfBool σ)
  | _ => false

/-- Residual language of state `q_k` (`k > 0`): `{a, b}^{n - k}` block matching suffix `post[k..]`. -/
def qTailTarget (n : Nat) (k : Nat) (w : List (Sym6 n)) : Bool :=
  let x := w.take (n - k)
  let tail := w.drop (n - k)
  x.length == n - k && x.all isSym6AB &&
  match tail.dropWhile isABSep with
  | .dollar :: post2 =>
      post2.length == n && post2.all isSym6AB &&
      (List.range (n - k)).all (fun m => post2[k + m]? == x[m]?)
  | _ => false

/-- Computable decision predicate for `C_n` (`[BerndtLLR17-E6]` repaired prefix `{a, b, ♯}*`). -/
def langC (n : Nat) (w : List (Sym6 n)) : Bool :=
  let pre := w.takeWhile isABSep
  match w.dropWhile isABSep with
  | .dollar :: post =>
      post.length == n && post.all isSym6AB &&
      (List.range (pre.length + 1)).any (fun t => (pre.drop t).take n == post)
  | .sIdx i :: post => qTailTarget n (i.val + 1) post
  | .sPair i σ :: post => pairTarget n i σ post
  | _ => false

/-- Residual AFA `A_n` of `2n² + 5n` states recognizing `langC n` for `n ≥ 2`. -/
def rafaC (n : Nat) (hn : 2 ≤ n) : AFA (Sym6 n) (State6 n) where
  Q0 := .var (.q ⟨0, by omega⟩)
  F
    | .qTrip _ _ j => decide (j.val == n)
    | _ => false
  delta st sym :=
    match st with
    | .q i =>
        if _hi0 : i.val = 0 then
          match sym with
          | .sep => .var (.q ⟨0, by omega⟩)
          | .sIdx idx => .var (.q ⟨idx.val + 1, by omega⟩)
          | .sPair j σ => .var (.qPair j σ)
          | .a => .or (.and (.var (.qPair ⟨0, by omega⟩ false)) (.var (.q ⟨1, hn⟩)))
                    (.var (.q ⟨0, by omega⟩))
          | .b => .or (.and (.var (.qPair ⟨0, by omega⟩ true)) (.var (.q ⟨1, hn⟩)))
                    (.var (.q ⟨0, by omega⟩))
          | .dollar => .bot
        else if hi1 : i.val + 1 < n then
          match sym with
          | .a => .and (.var (.qPair i false)) (.var (.q ⟨i.val + 1, hi1⟩))
          | .b => .and (.var (.qPair i true)) (.var (.q ⟨i.val + 1, hi1⟩))
          | _ => .bot
        else
          match sym with
          | .a => .var (.qPair i false)
          | .b => .var (.qPair i true)
          | _ => .bot
    | .qPair i σ =>
        match sym with
        | .a | .b | .sep => .var (.qPair i σ)
        | .dollar => .var (.qTrip i σ ⟨0, Nat.zero_lt_succ _⟩)
        | _ => .bot
    | .qTrip i σ j =>
        if _hj : j.val < n then
          match sym with
          | .a =>
              if j.val == i.val then
                if !σ then .var (.qTrip i σ ⟨j.val + 1, by omega⟩) else .bot
              else .var (.qTrip i σ ⟨j.val + 1, by omega⟩)
          | .b =>
              if j.val == i.val then
                if σ then .var (.qTrip i σ ⟨j.val + 1, by omega⟩) else .bot
              else .var (.qTrip i σ ⟨j.val + 1, by omega⟩)
          | _ => .bot
        else .bot

private theorem rafaC_delta_qTrip_lt (n : Nat) (hn : 2 ≤ n) (i : Fin n) (σ : Bool)
    (j : Fin (n + 1)) (hj : j.val < n) (sym : Sym6 n) :
    (rafaC n hn).delta (.qTrip i σ j) sym =
      match sym with
      | .a => if j.val == i.val then
          if !σ then .var (.qTrip i σ ⟨j.val + 1, by omega⟩) else .bot
          else .var (.qTrip i σ ⟨j.val + 1, by omega⟩)
      | .b => if j.val == i.val then
          if σ then .var (.qTrip i σ ⟨j.val + 1, by omega⟩) else .bot
          else .var (.qTrip i σ ⟨j.val + 1, by omega⟩)
      | _ => .bot := by
  cases sym <;> dsimp only [rafaC] <;> split_ifs <;> first | contradiction | rfl

private theorem rafaC_eval_qTrip (n : Nat) (hn : 2 ≤ n) (i : Fin n) (σ : Bool)
    (w : List (Sym6 n)) :
    ∀ j : Fin (n + 1), (rafaC n hn).evalConfig (.var (.qTrip i σ j)) w = tripTarget n i σ j w := by
  induction w with
  | nil =>
      intro j
      dsimp only [AFA.evalConfig, rafaC, tripTarget]
      by_cases hj : j.val = n
      · simp [hj]
      · have hnz : 0 ≠ n - j.val := by omega
        simp [hj, hnz]
  | cons sym xs ih =>
      intro j
      rw [evalConfig_var_cons]
      by_cases hj : j.val < n
      · rw [rafaC_delta_qTrip_lt n hn i σ j hj sym]
        cases sym with
        | a =>
            dsimp only [tripTarget]
            have hlen : (xs.length + 1 == n - j.val) = (xs.length == n - (j.val + 1)) := by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
            by_cases hji : j.val = i.val
            · have hbeq : (j.val == i.val) = true := beq_iff_eq.mpr hji
              have hle : j.val ≤ i.val := by omega
              have hle' : ¬ (j.val + 1 ≤ i.val) := by omega
              have hsub : i.val - j.val = 0 := by omega
              cases σ
              · simp only [hbeq, Bool.not_false, ↓reduceIte, ih ⟨j.val + 1, by omega⟩]
                simp [tripTarget, symOfBool, isSym6AB, hle, hle', hsub, hlen]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalConfig_bot]
                simp [symOfBool, hle, hsub]
            · have hbeq : (j.val == i.val) = false := beq_false_of_ne hji
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih ⟨j.val + 1, by omega⟩]
              simp only [tripTarget, List.length_cons, List.all_cons, isSym6AB, Bool.true_and, hlen]
              by_cases hle : j.val ≤ i.val
              · have hle' : j.val + 1 ≤ i.val := by omega
                have hsub : i.val - j.val = (i.val - (j.val + 1)) + 1 := by omega
                simp [hle, hle', hsub]
              · have hle' : ¬ (j.val + 1 ≤ i.val) := by omega
                simp [hle, hle']
        | b =>
            dsimp only [tripTarget]
            have hlen : (xs.length + 1 == n - j.val) = (xs.length == n - (j.val + 1)) := by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
            by_cases hji : j.val = i.val
            · have hbeq : (j.val == i.val) = true := beq_iff_eq.mpr hji
              have hle : j.val ≤ i.val := by omega
              have hle' : ¬ (j.val + 1 ≤ i.val) := by omega
              have hsub : i.val - j.val = 0 := by omega
              cases σ
              · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalConfig_bot]
                simp [symOfBool, hle, hsub]
              · simp only [hbeq, ↓reduceIte, ih ⟨j.val + 1, by omega⟩]
                simp [tripTarget, symOfBool, isSym6AB, hle, hle', hsub, hlen]
            · have hbeq : (j.val == i.val) = false := beq_false_of_ne hji
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih ⟨j.val + 1, by omega⟩]
              simp only [tripTarget, List.length_cons, List.all_cons, isSym6AB, Bool.true_and, hlen]
              by_cases hle : j.val ≤ i.val
              · have hle' : j.val + 1 ≤ i.val := by omega
                have hsub : i.val - j.val = (i.val - (j.val + 1)) + 1 := by omega
                simp [hle, hle', hsub]
              · have hle' : ¬ (j.val + 1 ≤ i.val) := by omega
                simp [hle, hle']
        | sep => rw [evalConfig_bot]; simp [tripTarget, isSym6AB]
        | dollar => rw [evalConfig_bot]; simp [tripTarget, isSym6AB]
        | sIdx _ => rw [evalConfig_bot]; simp [tripTarget, isSym6AB]
        | sPair _ _ => rw [evalConfig_bot]; simp [tripTarget, isSym6AB]
      · have hδ : (rafaC n hn).delta (.qTrip i σ j) sym = .bot := by
          cases sym <;> dsimp only [rafaC] <;> split_ifs <;> first | contradiction | rfl
        rw [hδ, evalConfig_bot]
        have he : n - j.val = 0 := by omega
        simp [tripTarget, he]

private theorem rafaC_eval_qPair (n : Nat) (hn : 2 ≤ n) (i : Fin n) (σ : Bool)
    (w : List (Sym6 n)) :
    (rafaC n hn).evalConfig (.var (.qPair i σ)) w = pairTarget n i σ w := by
  induction w with
  | nil => rfl
  | cons sym xs ih =>
      rw [evalConfig_var_cons]
      cases sym with
      | a =>
          change (rafaC n hn).evalConfig (.var (.qPair i σ)) xs = _
          simp only [pairTarget, List.dropWhile_cons, isABSep, ↓reduceIte]; exact ih
      | b =>
          change (rafaC n hn).evalConfig (.var (.qPair i σ)) xs = _
          simp only [pairTarget, List.dropWhile_cons, isABSep, ↓reduceIte]; exact ih
      | sep =>
          change (rafaC n hn).evalConfig (.var (.qPair i σ)) xs = _
          simp only [pairTarget, List.dropWhile_cons, isABSep, ↓reduceIte]; exact ih
      | dollar =>
          change (rafaC n hn).evalConfig (.var (.qTrip i σ ⟨0, Nat.zero_lt_succ _⟩)) xs = _
          rw [rafaC_eval_qTrip]
          simp [tripTarget, pairTarget, isABSep]
      | sIdx _ =>
          change (rafaC n hn).evalConfig .bot xs = _
          rw [evalConfig_bot]; simp [pairTarget, isABSep]
      | sPair _ _ =>
          change (rafaC n hn).evalConfig .bot xs = _
          rw [evalConfig_bot]; simp [pairTarget, isABSep]

private theorem take_takeWhile_eq_of_le {α : Type} (p : α → Bool) (w : List α) {k : Nat}
    (hk : k ≤ (w.takeWhile p).length) : w.take k = (w.takeWhile p).take k := by
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := p) (l := w)]
  rw [List.take_append_of_le_length hk]

private theorem dropWhile_take_all_eq {n : Nat} {x tail : List (Sym6 n)}
    (hx : x.all isSym6AB = true) :
    (x ++ tail).dropWhile isABSep = tail.dropWhile isABSep := by
  apply dropWhile_append_true isABSep x tail
  intro y hy
  have hy' := List.all_eq_true.mp hx y hy
  cases y <;> simp_all [isSym6AB, isABSep]

private theorem qTailTarget_cons_notAB {n k : Nat} (hk : k < n) (c : Sym6 n)
    (hc : isSym6AB c = false) (xs : List (Sym6 n)) :
    qTailTarget n k (c :: xs) = false := by
  have hne : n - k = (n - k - 1) + 1 := by omega
  dsimp only [qTailTarget]
  rw [hne, List.take_succ_cons]
  simp [hc]

private theorem rafaC_eval_qTail_ab_step {n : Nat} (i : Nat) (hi1 : i + 1 < n)
    (c : Bool) (xs : List (Sym6 n)) :
    (pairTarget n ⟨i, by omega⟩ c xs && qTailTarget n (i + 1) xs) =
      qTailTarget n i (symOfBool c :: xs) := by
  dsimp only [pairTarget, qTailTarget]
  have hpre : n - i = (n - (i + 1)) + 1 := by omega
  have htake : (symOfBool c :: xs).take (n - i) = symOfBool c :: xs.take (n - (i + 1)) := by
    rw [hpre, List.take_succ_cons]
  have hdrop : (symOfBool c :: xs).drop (n - i) = xs.drop (n - (i + 1)) := by
    rw [hpre, List.drop_succ_cons]
  have hlen : ((xs.take (n - (i + 1))).length + 1 == n - i) =
      ((xs.take (n - (i + 1))).length == n - (i + 1)) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  have hsym : isSym6AB (symOfBool c : Sym6 n) = true := by cases c <;> rfl
  rw [htake, hdrop]
  simp only [List.length_cons, List.all_cons, hsym, Bool.true_and, hlen]
  cases hxs : ((xs.take (n - (i + 1))).length == n - (i + 1) &&
      (xs.take (n - (i + 1))).all isSym6AB)
  · simp
  · obtain ⟨_, hall'⟩ := Bool.and_eq_true_iff.mp hxs
    have hsplit : xs = xs.take (n - (i + 1)) ++ xs.drop (n - (i + 1)) :=
      (List.take_append_drop _ _).symm
    have hdw : xs.dropWhile isABSep = (xs.drop (n - (i + 1))).dropWhile isABSep := by
      conv_lhs => rw [hsplit]
      exact dropWhile_take_all_eq hall'
    rw [hdw]
    cases (xs.drop (n - (i + 1))).dropWhile isABSep with
    | nil => rfl
    | cons hd tl =>
        cases hd with
        | dollar =>
            simp only [Bool.true_and]
            have hrange : ∀ P : Nat → Bool,
                (List.range (n - i)).all P =
                (P 0 && (List.range (n - (i + 1))).all (fun m => P (m + 1))) := by
              intro P
              rw [hpre, List.range_succ_eq_map, List.all_cons, List.all_map]
              rfl
            have hr_eq := hrange (fun m =>
              tl[i + m]? == (symOfBool c :: xs.take (n - (i + 1)))[m]?)
            rw [hr_eq]
            simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
            have hadd : (fun m => tl[i + (m + 1)]? == (xs.take (n - (i + 1)))[m]?) =
                (fun m => tl[i + 1 + m]? == (xs.take (n - (i + 1)))[m]?) :=
              funext fun m => congrArg (· == _)
                (congrArg (fun k => tl[k]?) (by omega : i + (m + 1) = i + 1 + m))
            rw [hadd]
            cases (tl.length == n && tl.all isSym6AB) <;>
              cases (tl[i]? == some (symOfBool c)) <;>
              cases ((List.range (n - (i + 1))).all fun m =>
                tl[i + 1 + m]? == (xs.take (n - (i + 1)))[m]?) <;> rfl
        | a | b | sep | sIdx _ | sPair _ _ => rfl

private theorem rafaC_eval_qTail (n : Nat) (hn : 2 ≤ n) :
    ∀ (r : Nat) (i : Fin n) (_hi : 0 < i.val) (_hr : r = n - i.val) (w : List (Sym6 n)),
      (rafaC n hn).evalConfig (.var (.q i)) w = qTailTarget n i.val w := by
  intro r
  induction r with
  | zero => intro i _ hr; omega
  | succ r' ih =>
      intro i hi hr w
      cases w with
      | nil =>
          dsimp only [AFA.evalConfig, rafaC, qTailTarget]
          simp
      | cons sym xs =>
          rw [evalConfig_var_cons]
          by_cases hi1 : i.val + 1 < n
          · have hr' : r' = n - (i.val + 1) := by omega
            cases sym with
            | a =>
                have hδ : (rafaC n hn).delta (.q i) .a =
                    .and (.var (.qPair i false)) (.var (.q ⟨i.val + 1, hi1⟩)) := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, AFA.evalConfig_eq_eval, PBool.eval_and, ← AFA.evalConfig_eq_eval,
                  ← AFA.evalConfig_eq_eval, rafaC_eval_qPair,
                  ih ⟨i.val + 1, hi1⟩ (Nat.zero_lt_succ _) hr' xs]
                exact rafaC_eval_qTail_ab_step i.val hi1 false xs
            | b =>
                have hδ : (rafaC n hn).delta (.q i) .b =
                    .and (.var (.qPair i true)) (.var (.q ⟨i.val + 1, hi1⟩)) := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, AFA.evalConfig_eq_eval, PBool.eval_and, ← AFA.evalConfig_eq_eval,
                  ← AFA.evalConfig_eq_eval, rafaC_eval_qPair,
                  ih ⟨i.val + 1, hi1⟩ (Nat.zero_lt_succ _) hr' xs]
                exact rafaC_eval_qTail_ab_step i.val hi1 true xs
            | sep =>
                have hδ : (rafaC n hn).delta (.q i) .sep = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]; exact (qTailTarget_cons_notAB i.isLt .sep rfl xs).symm
            | dollar =>
                have hδ : (rafaC n hn).delta (.q i) .dollar = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]; exact (qTailTarget_cons_notAB i.isLt .dollar rfl xs).symm
            | sIdx j =>
                have hδ : (rafaC n hn).delta (.q i) (.sIdx j) = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]
                exact (qTailTarget_cons_notAB i.isLt (.sIdx j) rfl xs).symm
            | sPair j σ =>
                have hδ : (rafaC n hn).delta (.q i) (.sPair j σ) = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]
                exact (qTailTarget_cons_notAB i.isLt (.sPair j σ) rfl xs).symm
          · have hni : n - i.val = 1 := by omega
            cases sym with
            | a =>
                have hδ : (rafaC n hn).delta (.q i) .a = .var (.qPair i false) := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, rafaC_eval_qPair]
                dsimp only [pairTarget, qTailTarget]
                simp [hni, isSym6AB, symOfBool]
            | b =>
                have hδ : (rafaC n hn).delta (.q i) .b = .var (.qPair i true) := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, rafaC_eval_qPair]
                dsimp only [pairTarget, qTailTarget]
                simp [hni, isSym6AB, symOfBool]
            | sep =>
                have hδ : (rafaC n hn).delta (.q i) .sep = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]; exact (qTailTarget_cons_notAB i.isLt .sep rfl xs).symm
            | dollar =>
                have hδ : (rafaC n hn).delta (.q i) .dollar = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]; exact (qTailTarget_cons_notAB i.isLt .dollar rfl xs).symm
            | sIdx j =>
                have hδ : (rafaC n hn).delta (.q i) (.sIdx j) = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]
                exact (qTailTarget_cons_notAB i.isLt (.sIdx j) rfl xs).symm
            | sPair j σ =>
                have hδ : (rafaC n hn).delta (.q i) (.sPair j σ) = .bot := by
                  dsimp only [rafaC]; split_ifs <;> first | omega | contradiction | rfl
                rw [hδ, evalConfig_bot]
                exact (qTailTarget_cons_notAB i.isLt (.sPair j σ) rfl xs).symm

private theorem take_succ_sub_one {α : Type} (x : α) (l : List α) {m : Nat} (hm : 1 ≤ m) :
    (x :: l).take m = x :: l.take (m - 1) := by
  cases m with
  | zero => omega
  | succ k => rfl

/-- Exact language equality `(rafaC n hn).lang = langC n` for `n ≥ 2`. -/
theorem rafaC_lang (n : Nat) (hn : 2 ≤ n) : (rafaC n hn).lang = langC n := by
  funext w
  change (rafaC n hn).evalConfig (.var (.q ⟨0, by omega⟩)) w = langC n w
  induction w with
  | nil => rfl
  | cons sym xs ih =>
      rw [evalConfig_var_cons]
      have hδ : (rafaC n hn).delta (.q ⟨0, by omega⟩) sym =
          match sym with
          | .sep => .var (.q ⟨0, by omega⟩)
          | .sIdx idx => .var (.q ⟨idx.val + 1, by omega⟩)
          | .sPair j σ => .var (.qPair j σ)
          | .a => .or (.and (.var (.qPair ⟨0, by omega⟩ false)) (.var (.q ⟨1, hn⟩)))
                    (.var (.q ⟨0, by omega⟩))
          | .b => .or (.and (.var (.qPair ⟨0, by omega⟩ true)) (.var (.q ⟨1, hn⟩)))
                    (.var (.q ⟨0, by omega⟩))
          | .dollar => .bot := by
        dsimp only [rafaC]; split_ifs <;> first | contradiction | rfl
      rw [hδ]
      cases sym with
      | sep =>
          rw [ih]
          dsimp only [langC]
          have htw : (Sym6.sep :: xs).takeWhile isABSep = .sep :: xs.takeWhile isABSep := rfl
          have hdw : (Sym6.sep :: xs).dropWhile isABSep = xs.dropWhile isABSep := rfl
          rw [htw, hdw]
          cases hrest : xs.dropWhile isABSep with
          | nil => rfl
          | cons hd tl =>
              cases hd with
              | dollar =>
                  simp only [List.length_cons, List.range_succ_eq_map, List.any_cons,
                    List.any_map, Function.comp_def, List.drop_zero, List.drop_succ_cons]
                  cases hlen : tl.length == n
                  · simp
                  · cases hall : tl.all isSym6AB
                    · simp
                    · have hne : (Sym6.sep :: xs.takeWhile isABSep).take n ≠ tl := by
                        intro heq
                        have hpre : ((Sym6.sep :: xs.takeWhile isABSep).take n)[0]? = some .sep := by
                          cases n with | zero => omega | succ m => rfl
                        rw [heq] at hpre
                        have hm : Sym6.sep ∈ tl := List.mem_of_getElem? hpre
                        have hfalse := List.all_eq_true.mp hall .sep hm
                        cases hfalse
                      simp [beq_false_of_ne hne]
              | a | b | sep | sIdx _ | sPair _ _ => rfl
      | dollar =>
          rw [evalConfig_bot]
          dsimp only [langC]
          have htw : (Sym6.dollar :: xs).takeWhile isABSep = [] := rfl
          have hdw : (Sym6.dollar :: xs).dropWhile isABSep = .dollar :: xs := rfl
          rw [htw, hdw]
          simp only [List.length_nil, Nat.zero_add, List.range_one, List.any_cons,
            List.any_nil, Bool.or_false, List.drop_zero, List.take_nil]
          cases hlen : xs.length == n
          · simp
          · have hne : ([] : List (Sym6 n)) ≠ xs := by
              intro h; rw [← h] at hlen; simp only [List.length_nil, beq_iff_eq] at hlen; omega
            simp [beq_false_of_ne hne]
      | sIdx idx =>
          rw [rafaC_eval_qTail n hn (n - (idx.val + 1)) ⟨idx.val + 1, by omega⟩
            (Nat.zero_lt_succ _) rfl xs]
          dsimp only [langC]
          rfl
      | sPair j σ =>
          rw [rafaC_eval_qPair]
          dsimp only [langC]
          rfl
      | a | b =>
          rw [AFA.evalConfig_eq_eval, PBool.eval_or, PBool.eval_and, ← AFA.evalConfig_eq_eval,
            ← AFA.evalConfig_eq_eval, ← AFA.evalConfig_eq_eval, rafaC_eval_qPair,
            rafaC_eval_qTail n hn (n - 1) ⟨1, hn⟩ Nat.zero_lt_one rfl xs, ih]
          dsimp only [langC]
          have htw_eq : ∀ s : Sym6 n, isABSep s = true →
              (s :: xs).takeWhile isABSep = s :: xs.takeWhile isABSep := fun s hs => by
            simp [hs]
          have hdw_eq : ∀ s : Sym6 n, isABSep s = true →
              (s :: xs).dropWhile isABSep = xs.dropWhile isABSep := fun s hs => by
            simp [hs]
          have hstep : ∀ (b : Bool),
              ((pairTarget n ⟨0, by omega⟩ b xs && qTailTarget n 1 xs) ||
                (match xs.dropWhile isABSep with
                | .dollar :: post => post.length == n && post.all isSym6AB &&
                    (List.range ((xs.takeWhile isABSep).length + 1)).any fun t =>
                      ((xs.takeWhile isABSep).drop t).take n == post
                | .sIdx i :: post => qTailTarget n (i.val + 1) post
                | .sPair i σ :: post => pairTarget n i σ post
                | _ => false)) =
              (match ((symOfBool b :: xs).dropWhile isABSep) with
              | .dollar :: post => post.length == n && post.all isSym6AB &&
                  (List.range (((symOfBool b :: xs).takeWhile isABSep).length + 1)).any fun t =>
                    (((symOfBool b :: xs).takeWhile isABSep).drop t).take n == post
              | .sIdx i :: post => qTailTarget n (i.val + 1) post
              | .sPair i σ :: post => pairTarget n i σ post
              | _ => false) := by
            intro b
            have hsAB : isABSep (symOfBool b : Sym6 n) = true := by cases b <;> rfl
            rw [htw_eq _ hsAB, hdw_eq _ hsAB]
            cases hdw : xs.dropWhile isABSep with
            | nil =>
                have hp : pairTarget n ⟨0, by omega⟩ b xs = false := by simp [pairTarget, hdw]
                simp [hp]
            | cons hd tl =>
                cases hd with
                | dollar =>
                    dsimp only [pairTarget, qTailTarget]
                    rw [hdw]
                    simp only [List.length_cons, List.range_succ_eq_map, List.any_cons,
                      List.any_map, Function.comp_def, List.drop_zero, List.drop_succ_cons]
                    cases hlen : tl.length == n
                    · simp
                    · cases hall : tl.all isSym6AB
                      · simp
                      · simp only [Bool.true_and]
                        have hiff : ((tl[0]? == some (symOfBool b)) &&
                            ((xs.take (n - 1)).length == n - 1 &&
                              (xs.take (n - 1)).all isSym6AB &&
                              match (xs.drop (n - 1)).dropWhile isABSep with
                              | .dollar :: post2 => post2.length == n && post2.all isSym6AB &&
                                  (List.range (n - 1)).all fun m =>
                                    post2[1 + m]? == (xs.take (n - 1))[m]?
                              | _ => false)) =
                            ((symOfBool b :: xs.takeWhile isABSep).take n == tl) := by
                          apply Bool.eq_iff_iff.mpr
                          constructor
                          · intro h1
                            obtain ⟨hb0, hqt⟩ := Bool.and_eq_true_iff.mp h1
                            obtain ⟨hx, hdw2⟩ := Bool.and_eq_true_iff.mp hqt
                            obtain ⟨hxlen, hxab⟩ := Bool.and_eq_true_iff.mp hx
                            have hx_le : n - 1 ≤ (xs.takeWhile isABSep).length := by
                              have hpfx : (xs.take (n - 1)).all isABSep = true := by
                                rw [List.all_eq_true]
                                intro y hy
                                have hy' := List.all_eq_true.mp hxab y hy
                                cases y <;> simp_all [isSym6AB, isABSep]
                              have htake_tw : (xs.take (n - 1)).length ≤ (xs.takeWhile isABSep).length := by
                                conv_rhs => rw [← List.take_append_drop (n - 1) xs]
                                rw [takeWhile_append_true isABSep _ _ (List.all_eq_true.mp hpfx),
                                  List.length_append]
                                omega
                              exact (beq_iff_eq.mp hxlen) ▸ htake_tw
                            have htw_eq2 : (xs.takeWhile isABSep).take (n - 1) = xs.take (n - 1) :=
                              (take_takeWhile_eq_of_le isABSep xs hx_le).symm
                            have hdw_eq2 : (xs.drop (n - 1)).dropWhile isABSep = .dollar :: tl := by
                              have hpfx : (xs.take (n - 1)).all isABSep = true := by
                                rw [List.all_eq_true]
                                intro y hy
                                have hy' := List.all_eq_true.mp hxab y hy
                                cases y <;> simp_all [isSym6AB, isABSep]
                              rw [← hdw]
                              conv_rhs => rw [← List.take_append_drop (n - 1) xs]
                              exact (dropWhile_append_true isABSep _ _ (List.all_eq_true.mp hpfx)).symm
                            rw [hdw_eq2] at hdw2
                            obtain ⟨_, hm⟩ := Bool.and_eq_true_iff.mp hdw2
                            rw [List.all_eq_true] at hm
                            rw [beq_iff_eq]
                            apply List.ext_getElem?
                            intro k
                            rw [take_succ_sub_one (symOfBool b) _ (by omega), htw_eq2]
                            cases k with
                            | zero =>
                                simp only [List.getElem?_cons_zero]
                                exact (beq_iff_eq.mp hb0).symm
                            | succ k' =>
                                simp only [List.getElem?_cons_succ]
                                by_cases hk : k' < n - 1
                                · have hkm := beq_iff_eq.mp (hm k' (List.mem_range.mpr hk))
                                  simpa [Nat.add_comm] using hkm.symm
                                · have hge1 : (xs.take (n - 1)).length ≤ k' := by
                                    rw [beq_iff_eq.mp hxlen]; omega
                                  have hge2 : tl.length ≤ k' + 1 := by
                                    rw [beq_iff_eq.mp hlen]; omega
                                  rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
                          · intro h2
                            rw [beq_iff_eq] at h2
                            rw [take_succ_sub_one (symOfBool b) _ (by omega)] at h2
                            have htl_len : tl.length = n := beq_iff_eq.mp hlen
                            have htw_len : (symOfBool b :: (xs.takeWhile isABSep).take (n - 1)).length =
                                n := by rw [h2, htl_len]
                            have hle : n - 1 ≤ (xs.takeWhile isABSep).length := by
                              simp only [List.length_cons, List.length_take] at htw_len
                              omega
                            have htx : xs.take (n - 1) = (xs.takeWhile isABSep).take (n - 1) :=
                              take_takeWhile_eq_of_le isABSep xs hle
                            have hle_xs : n - 1 ≤ xs.length := by
                              have hl := congrArg List.length
                                (List.takeWhile_append_dropWhile (p := isABSep) (l := xs))
                              rw [List.length_append] at hl
                              omega
                            have hxlen : (xs.take (n - 1)).length = n - 1 := by
                              rw [List.length_take]; omega
                            have h0 : tl[0]? = some (symOfBool b) := by
                              rw [← h2]; rfl
                            have hxab : (xs.take (n - 1)).all isSym6AB = true := by
                              rw [List.all_eq_true]
                              intro y hy
                              have hy' : y ∈ tl := by
                                rw [← h2]; exact List.mem_cons_of_mem _ (htx ▸ hy)
                              exact List.all_eq_true.mp hall y hy'
                            have hpfx : (xs.take (n - 1)).all isABSep = true := by
                              rw [List.all_eq_true]
                              intro y hy
                              have hy' := List.all_eq_true.mp hxab y hy
                              cases y <;> simp_all [isSym6AB, isABSep]
                            have hdw2 : (xs.drop (n - 1)).dropWhile isABSep = .dollar :: tl := by
                              rw [← hdw]
                              conv_rhs => rw [← List.take_append_drop (n - 1) xs]
                              exact (dropWhile_append_true isABSep _ _ (List.all_eq_true.mp hpfx)).symm
                            rw [hdw2]
                            simp only [h0, hxlen, hxab, hlen, hall, beq_self_eq_true, Bool.true_and,
                              List.all_eq_true, List.mem_range]
                            intro m _
                            rw [beq_iff_eq]
                            have htl_m : tl[1 + m]? =
                                (symOfBool b :: (xs.takeWhile isABSep).take (n - 1))[1 + m]? := by
                              rw [← h2]
                            rw [htl_m, show 1 + m = m + 1 from by omega, List.getElem?_cons_succ, htx]
                        rw [hiff]
                | a | b | sep | sIdx _ | sPair _ _ =>
                    have hp : pairTarget n ⟨0, by omega⟩ b xs = false := by simp [pairTarget, hdw]
                    simp [hp]
          first | exact hstep false | exact hstep true

-- Subword extraction lemma for `.sep`-separated `n`-blocks (`Theorem 6` residuality + LB).
private theorem mem_flatMap_sep_iff (n : Nat) (hn : 1 ≤ n) (W : List (List (Sym6 n)))
    (hW : ∀ w ∈ W, w.length = n ∧ w.all isSym6AB = true)
    (post : List (Sym6 n)) (hpost : post.length = n ∧ post.all isSym6AB = true) :
    (∃ t ≤ (W.flatMap (fun w => w ++ [Sym6.sep])).length,
      ((W.flatMap (fun w => w ++ [Sym6.sep])).drop t).take n = post) ↔ post ∈ W := by
  induction W with
  | nil =>
      simp only [List.flatMap_nil, List.length_nil, Nat.le_zero_eq, List.not_mem_nil, iff_false]
      rintro ⟨t, rfl, ht⟩
      simp at ht
      have h0 := hpost.1
      rw [ht] at h0
      simp at h0
      omega
  | cons w₀ W' ih =>
      have hw₀ := hW w₀ List.mem_cons_self
      have hW' : ∀ w ∈ W', w.length = n ∧ w.all isSym6AB = true :=
        fun w hw => hW w (List.mem_cons_of_mem _ hw)
      have ih' := ih hW'
      simp only [List.flatMap_cons, List.mem_cons]
      constructor
      · rintro ⟨t, ht_le, ht⟩
        by_cases ht0 : t = 0
        · subst ht0
          left
          rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)] at ht
          exact ht.symm
        · by_cases htn : t ≤ n
          · exfalso
            have hidx_post : n - t < post.length := by omega
            have hget_post : post[n - t]? = some (post[n - t]'hidx_post) := List.getElem?_eq_getElem hidx_post
            have hget_lhs : ((w₀ ++ [Sym6.sep] ++ W'.flatMap (fun w => w ++ [Sym6.sep])).drop t |>.take n)[n - t]? =
                (w₀ ++ [Sym6.sep] ++ W'.flatMap (fun w => w ++ [Sym6.sep]))[n]? := by
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
                show t + (n - t) = n from by omega]
            have hget_sep : (w₀ ++ [Sym6.sep] ++ W'.flatMap (fun w => w ++ [Sym6.sep]))[n]? =
                some Sym6.sep := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hw₀.1, Nat.sub_self]
              rfl
            have heq_opt : some (post[n - t]'hidx_post) = some Sym6.sep := by
              rw [← hget_post, ← ht, hget_lhs, hget_sep]
            have hmem : Sym6.sep ∈ post := (Option.some.inj heq_opt) ▸ List.getElem_mem hidx_post
            have hfalse := List.all_eq_true.mp hpost.2 Sym6.sep hmem
            cases hfalse
          · right
            apply ih'.mp
            have hskip : (w₀ ++ [Sym6.sep]).length ≤ t := by simp [hw₀.1]; omega
            refine ⟨t - (n + 1), ?_, ?_⟩
            · simp only [List.length_append, List.length_cons, List.length_nil, hw₀.1] at ht_le
              omega
            · have hdrop : (w₀ ++ [Sym6.sep] ++ W'.flatMap (fun w => w ++ [Sym6.sep])).drop t =
                  (W'.flatMap (fun w => w ++ [Sym6.sep])).drop (t - (n + 1)) := by
                rw [List.drop_append, List.drop_eq_nil_of_le hskip, List.nil_append]
                simp [hw₀.1]
              rwa [hdrop] at ht
      · rintro (rfl | hmem)
        · refine ⟨0, Nat.zero_le _, ?_⟩
          rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        · obtain ⟨t', ht'_le, ht'⟩ := ih'.mpr hmem
          refine ⟨(n + 1) + t', ?_, ?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil, hw₀.1]; omega
          · have hlen1 : (w₀ ++ [Sym6.sep]).length = n + 1 := by simp [hw₀.1]
            have hdrop : (w₀ ++ [Sym6.sep] ++ W'.flatMap (fun w => w ++ [Sym6.sep])).drop (n + 1 + t') =
                (W'.flatMap (fun w => w ++ [Sym6.sep])).drop t' := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                hlen1, Nat.add_sub_cancel_left]
            rwa [hdrop]

-- Encode/decode `Fin (2 ^ n)` <-> `{a, b}^n` in `Sym6 n`.
private def bitsOfFin6 {n : Nat} (k : Fin (2 ^ n)) : List (Sym6 n) :=
  (List.finRange n).map (fun j => symOfBool (k.val.testBit j.val))

private theorem bitsOfFin6_props {n : Nat} (k : Fin (2 ^ n)) :
    (bitsOfFin6 k).length = n ∧ (bitsOfFin6 k).all isSym6AB = true := by
  refine ⟨by simp [bitsOfFin6], List.all_eq_true.mpr fun y hy => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  cases k.val.testBit j.val <;> rfl

private theorem bitsOfFin6_injective {n : Nat} : Function.Injective (bitsOfFin6 (n := n)) := by
  intro k₁ k₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have hget := congrArg (fun l : List (Sym6 n) => l[j]?) h
    simp only [bitsOfFin6, List.getElem?_eq_getElem (by simp; omega :
      j < ((List.finRange n).map (fun r : Fin n => symOfBool (k₁.val.testBit r.val))).length),
      List.getElem?_eq_getElem (by simp; omega :
      j < ((List.finRange n).map (fun r : Fin n => symOfBool (k₂.val.testBit r.val))).length),
      List.getElem_map, List.getElem_finRange] at hget
    have heq := Option.some.inj hget
    cases h1 : k₁.val.testBit j <;> cases h2 : k₂.val.testBit j <;> simp_all [symOfBool]
  · have hlt : n ≤ j := Nat.le_of_not_lt hj
    have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k₁.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k₂.isLt hpow)]

private def packSym6 {n : Nat} : List (Sym6 n) → Nat
  | [] => 0
  | s :: ss => (if s == .b then 1 else 0) + 2 * packSym6 ss

private theorem packSym6_lt {n : Nat} (u : List (Sym6 n)) : packSym6 u < 2 ^ u.length := by
  induction u with
  | nil => simp [packSym6]
  | cons s ss ih =>
      dsimp only [packSym6, List.length_cons]
      rw [Nat.pow_succ']
      split_ifs <;> omega

private theorem symOfBool_testBit_packSym6 {n : Nat} (u : List (Sym6 n))
    (hu : u.all isSym6AB = true) :
    ∀ (j : Nat) (hj : j < u.length), symOfBool ((packSym6 u).testBit j) = u[j] := by
  induction u with
  | nil => intro j hj; cases hj
  | cons s ss ih =>
      intro j hj
      have hs : isSym6AB s = true := List.all_eq_true.mp hu s List.mem_cons_self
      have hss : ss.all isSym6AB = true :=
        List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hu x (List.mem_cons_of_mem _ hx)
      cases j with
      | zero =>
          dsimp only [packSym6, List.getElem_cons_zero]
          cases s with
          | a => simp [symOfBool, Nat.testBit_zero]
          | b => simp [symOfBool, Nat.testBit_zero]
          | sep | dollar | sIdx _ | sPair _ _ => simp [isSym6AB] at hs
      | succ j' =>
          have ih' := ih hss j' (by simp at hj; omega)
          rw [Nat.testBit_succ, show packSym6 (s :: ss) / 2 = packSym6 ss from by
            dsimp only [packSym6]; split_ifs <;> omega]
          exact ih'

private theorem exists_fin_bitsOfFin6 {n : Nat} (u : List (Sym6 n))
    (hlen : u.length = n) (hab : u.all isSym6AB = true) :
    ∃ k : Fin (2 ^ n), bitsOfFin6 k = u := by
  have hlt : packSym6 u < 2 ^ n := Nat.lt_of_lt_of_eq (packSym6_lt u) (congrArg (2 ^ ·) hlen)
  refine ⟨⟨packSym6 u, hlt⟩, List.ext_getElem (by simp [bitsOfFin6, hlen]) fun j hj1 hj2 => ?_⟩
  simp only [bitsOfFin6, List.getElem_map, List.getElem_finRange]
  exact symOfBool_testBit_packSym6 u hab j hj2

/-- `rafaC n hn` is a residual AFA whenever `2 ≤ n`. -/
theorem rafaC_isResidual (n : Nat) (hn : 2 ≤ n) : IsResidual (rafaC n hn) := by
  intro st
  cases st with
  | q i =>
      by_cases hi0 : i.val = 0
      · refine ⟨[], funext fun w => ?_⟩
        dsimp only [AFA.lang, residualLang]
        have hiz : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [fromState_eval, hiz]
        rfl
      · let idx : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        refine ⟨[.sIdx idx], funext fun w => ?_⟩
        dsimp only [AFA.lang, residualLang]
        rw [fromState_eval, rafaC_eval_qTail n hn (n - i.val) i (by omega) rfl w]
        change _ = (rafaC n hn).lang ([Sym6.sIdx idx] ++ w)
        rw [rafaC_lang n hn]
        simp [langC, idx, isABSep, show i.val - 1 + 1 = i.val from by omega]
  | qPair i σ =>
      refine ⟨[.sPair i σ], funext fun w => ?_⟩
      dsimp only [AFA.lang, residualLang]
      rw [fromState_eval, rafaC_eval_qPair]
      change pairTarget n i σ w = (rafaC n hn).lang ([Sym6.sPair i σ] ++ w)
      rw [rafaC_lang n hn]
      simp [langC, isABSep]
  | qTrip i σ j =>
      let W : List (List (Sym6 n)) :=
        ((List.finRange (2 ^ n)).map bitsOfFin6).filter (fun w => w[i.val]? == some (symOfBool σ))
      let pre : List (Sym6 n) := W.flatMap (fun w => w ++ [Sym6.sep])
      let rep : List (Sym6 n) := List.replicate j.val (symOfBool σ)
      refine ⟨pre ++ [Sym6.dollar] ++ rep, funext fun v => ?_⟩
      dsimp only [AFA.lang, residualLang]
      rw [fromState_eval, rafaC_eval_qTrip]
      change tripTarget n i σ j v = (rafaC n hn).lang ((pre ++ [Sym6.dollar] ++ rep) ++ v)
      rw [rafaC_lang n hn]
      have hW_props : ∀ w ∈ W, w.length = n ∧ w.all isSym6AB = true := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
        exact bitsOfFin6_props k
      have hallSep : ∀ x ∈ pre, isABSep x = true := by
        intro x hx
        obtain ⟨w, hw, hx'⟩ := List.mem_flatMap.mp hx
        rcases List.mem_append.mp hx' with h1 | h2
        · have hy := List.all_eq_true.mp (hW_props w hw).2 x h1
          cases x <;> simp_all [isSym6AB, isABSep]
        · rw [List.mem_singleton.mp h2]; rfl
      have htw := takeWhile_append_head_false isABSep pre (rep ++ v) hallSep (rfl : isABSep .dollar = false)
      have hdw := dropWhile_append_head_false isABSep pre (rep ++ v) hallSep (rfl : isABSep .dollar = false)
      dsimp only [langC]
      rw [show (pre ++ [Sym6.dollar] ++ rep) ++ v = pre ++ .dollar :: (rep ++ v) by
        simp only [List.append_assoc, List.cons_append, List.nil_append]]
      rw [htw, hdw]
      apply Bool.eq_iff_iff.mpr
      dsimp only [tripTarget]
      have hrep_ab : rep.all isSym6AB = true := by
        rw [List.all_eq_true]
        intro y hy
        rw [List.mem_replicate.mp hy |>.2]
        cases σ <;> rfl
      have hrep_len : rep.length = j.val := List.length_replicate
      symm
      constructor
      · intro hC
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hC
        obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h1
        rw [List.length_append, hrep_len] at hlen
        rw [List.all_append, hrep_ab, Bool.true_and] at hall
        have hv_len : v.length = n - j.val := by rw [beq_iff_eq] at hlen; omega
        have hpost_props : (rep ++ v).length = n ∧ (rep ++ v).all isSym6AB = true :=
          ⟨by simp [hrep_len]; omega, by simp [hrep_ab, hall]⟩
        obtain ⟨t, ht_lt, ht_eq⟩ := List.any_eq_true.mp h2
        have hmemW := (mem_flatMap_sep_iff n (by omega) W hW_props (rep ++ v) hpost_props).mp
          ⟨t, Nat.le_of_lt_succ (List.mem_range.mp ht_lt), beq_iff_eq.mp ht_eq⟩
        have hbit : (rep ++ v)[i.val]? = some (symOfBool σ) :=
          beq_iff_eq.mp (List.mem_filter.mp hmemW).2
        simp only [hv_len, beq_self_eq_true, hall, Bool.true_and]
        split_ifs with hji
        · rw [List.getElem?_append_right (by omega), hrep_len] at hbit
          exact beq_iff_eq.mpr hbit
        · rfl
      · intro hT
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hT
        obtain ⟨hv_len, hv_ab⟩ := Bool.and_eq_true_iff.mp h1
        have hv_l : v.length = n - j.val := beq_iff_eq.mp hv_len
        have hpost_props : (rep ++ v).length = n ∧ (rep ++ v).all isSym6AB = true :=
          ⟨by rw [List.length_append, hrep_len, hv_l]; omega, by simp [hrep_ab, hv_ab]⟩
        have hbit : (rep ++ v)[i.val]? = some (symOfBool σ) := by
          split_ifs at h2 with hji
          · rw [List.getElem?_append_right (by omega), hrep_len]; exact beq_iff_eq.mp h2
          · rw [List.getElem?_append_left (by rw [hrep_len]; omega)]
            simp [rep, show i.val < j.val from by omega]
        obtain ⟨k, hk⟩ := exists_fin_bitsOfFin6 (rep ++ v) hpost_props.1 hpost_props.2
        have hmemW : rep ++ v ∈ W := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨k, List.mem_finRange k, hk⟩, beq_iff_eq.mpr hbit⟩
        obtain ⟨t, ht_le, ht_eq⟩ := (mem_flatMap_sep_iff n (by omega) W hW_props (rep ++ v) hpost_props).mpr hmemW
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hpost_props.1,
          hpost_props.2⟩, List.any_eq_true.mpr
          ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht_le), beq_iff_eq.mpr ht_eq⟩⟩

-- Subset prefix construction encoding `S : Fin (2 ^ n) → Bool`.
private def prefOfSubset6 (n : Nat) (S : Fin (2 ^ n) → Bool) : List (Sym6 n) :=
  ((List.finRange (2 ^ n)).filter (fun k => S k)).flatMap (fun k => bitsOfFin6 k ++ [Sym6.sep]) ++
    [Sym6.dollar]

/-- **Theorem 6 (Berndt et al., 2017, repaired):** For every `n ≥ 2`, `rafaC n hn` is a
`(2n² + 5n)`-state residual AFA recognizing `langC n`, while every DFA accepting `langC n`
requires at least `2 ^ (2 ^ n)` states. Includes explicit `[BerndtLLR17-E6]` alphabet
disjointness witnesses. -/
theorem theorem6_rafa_vs_dfa (n : Nat) (hn : 2 ≤ n) :
    (Fintype.card (State6 n) = 2 * n * n + 5 * n ∧ (rafaC n hn).lang = langC n ∧
      IsResidual (rafaC n hn)) ∧
    (∀ {Q : Type} [Fintype Q] (M : AngDFA (Sym6 n) Q),
      M.lang = langC n → 2 ^ (2 ^ n) ≤ nerodeIndex (langC n) ∧ 2 ^ (2 ^ n) ≤ Fintype.card Q) ∧
    (∀ i : Fin (n - 1), ¬ isABSep (Sym6.sIdx i : Sym6 n)) ∧
    ¬ isABSep (Sym6.dollar : Sym6 n) := by
  refine ⟨⟨State6_card n, rafaC_lang n hn, rafaC_isResidual n hn⟩, ?_,
    fun _ => Bool.false_ne_true, Bool.false_ne_true⟩
  intro Q _ M hM
  have hc := dfa_card_ge_nerodeIndex M hM
  have _f : Finite (NerodeState (langC n)) := hc.1
  let eqv := (Fintype.equivFin (Fin (2 ^ n) → Bool)).symm
  have hdist : PairwiseDistinguishable (langC n) (fun idx => prefOfSubset6 n (eqv idx)) := by
    intro idx₁ idx₂ hne
    have hSne : eqv idx₁ ≠ eqv idx₂ := fun h => hne (eqv.injective h)
    have hex : ∃ k : Fin (2 ^ n), eqv idx₁ k ≠ eqv idx₂ k := by
      by_contra hall
      apply hSne; funext k
      by_contra hk
      exact hall ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hex
    refine ⟨bitsOfFin6 k, ?_⟩
    have heval : ∀ S : Fin (2 ^ n) → Bool,
        langC n (prefOfSubset6 n S ++ bitsOfFin6 k) = S k := by
      intro S
      let W := ((List.finRange (2 ^ n)).filter (fun r => S r)).map bitsOfFin6
      let pre := W.flatMap (fun w => w ++ [Sym6.sep])
      have hpre_eq : ((List.finRange (2 ^ n)).filter (fun r => S r)).flatMap
          (fun r => bitsOfFin6 r ++ [Sym6.sep]) = pre := by
        simp [pre, W, List.flatMap_map]
      have hW_props : ∀ w ∈ W, w.length = n ∧ w.all isSym6AB = true := by
        intro w hw
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
        exact bitsOfFin6_props r
      have hallSep : ∀ x ∈ pre, isABSep x = true := by
        intro x hx
        obtain ⟨w, hw, hx'⟩ := List.mem_flatMap.mp hx
        rcases List.mem_append.mp hx' with h1 | h2
        · have hy := List.all_eq_true.mp (hW_props w hw).2 x h1
          cases x <;> simp_all [isSym6AB, isABSep]
        · rw [List.mem_singleton.mp h2]; rfl
      dsimp only [prefOfSubset6, langC]
      rw [hpre_eq, List.append_assoc, List.singleton_append,
        takeWhile_append_head_false isABSep pre (bitsOfFin6 k) hallSep rfl,
        dropWhile_append_head_false isABSep pre (bitsOfFin6 k) hallSep rfl]
      dsimp only
      have hkp := bitsOfFin6_props k
      rw [beq_iff_eq.mpr hkp.1, hkp.2, Bool.true_and, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · rintro ⟨t, ht_lt, ht_eq⟩
        have hm := (mem_flatMap_sep_iff n (by omega) W hW_props (bitsOfFin6 k) hkp).mp
          ⟨t, Nat.le_of_lt_succ (List.mem_range.mp ht_lt), beq_iff_eq.mp ht_eq⟩
        obtain ⟨r, hr, heqr⟩ := List.mem_map.mp hm
        have hr_eq : r = k := bitsOfFin6_injective heqr
        rw [← hr_eq]
        exact (List.mem_filter.mp hr).2
      · intro hSk
        have hm : bitsOfFin6 k ∈ W := List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, hSk⟩, rfl⟩
        obtain ⟨t, ht_le, ht_eq⟩ := (mem_flatMap_sep_iff n (by omega) W hW_props (bitsOfFin6 k) hkp).mpr hm
        exact ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht_le), beq_iff_eq.mpr ht_eq⟩
    rw [heval (eqv idx₁), heval (eqv idx₂)]
    exact hk
  have hl := pairwiseDistinguishable_le_nerodeIndex (fun idx => prefOfSubset6 n (eqv idx)) hdist
  have hcard : Fintype.card (Fin (2 ^ n) → Bool) = 2 ^ (2 ^ n) := by simp [Fintype.card_bool]
  rw [hcard] at hl
  exact ⟨hl, Nat.le_trans hl hc.2.2⟩

end PNP.BerndtLLR17ResidualSuccinctnessTheorem
