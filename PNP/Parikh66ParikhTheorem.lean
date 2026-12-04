/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parikh66TreeDecompositionCore
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Parikh's Theorem, Regular Letter-Equivalence, Unary Regularity, and Sharpness

This module assembles the four flagship theorems of Rohit J. Parikh, *On Context-Free Languages*,
Journal of the ACM 13(4):570–581 (1966), `doi:10.1145/321356.321364`, together with non-CFL
separations, sharpness contrasts, and concrete kernel-checked grammar and automaton witnesses.

## Main theorems

1. **Flagship Theorem 1 (`parikh66_parikh_theorem`):**
   Every context-free grammar `G` over `Fin k` with finite nonterminal type `V` has a semilinear
   Parikh image (`IsSemilinear (parikhImage G)`), witnessed explicitly by `cfgSemilinearBasis G`.
2. **Flagship Theorem 2 (`parikh66_letter_equivalent_regular`):**
   Every context-free grammar `G` is letter-equivalent (`langParikhImage L = parikhImage G`) to an
   explicit finite-state NFA (`cfgLetterEquivNFA G`) and its determinized finite-state DFA
   (`cfgLetterEquivDFA G`), constructed directly from the finite union of linear-set period loops.
3. **Flagship Theorem 3 (`parikh66_unary_cfl_is_regular`):**
   Every unary (`k = 1`) context-free language is regular (`Language.IsRegular (cfgLanguage G)`),
   realized as an explicit finite union of arithmetic progressions (`ArithProg`) compiled into an
   explicit finite-state DFA (`arithProgListDFA`) accepting the exact same unary language.
4. **Flagship Theorem 4 (`parikh66_non_cfl_separations` & Sharpness Contrasts):**
   - Unconditional non-context-freeness of `{ a^{n²} | n ∈ ℕ }` (`squares_not_cfl`) and
     `{ a^{2^n} | n ∈ ℕ }` (`powers_of_two_not_cfl`) via Parikh's theorem and 1D ultimate
     periodicity.
   - Sharpness contrast 1 (`anbn_nonregular_yet_letter_equiv_ab_star`): `{ a^n b^n }` is context-free
     and non-regular (pigeonhole / Myhill–Nerode), yet letter-equivalent to regular `(ab)^*`.
   - Sharpness contrast 2 (`anbncn_linear_parikh_not_cfl`): `{ a^n b^n c^n }` has linear Parikh
     image `{ (n, n, n) }`, yet is not context-free (via the Bar-Hillel / CFL pumping lemma
     `parikh66_cfl_pumping_lemma`).
   - Concrete kernel-checked witnesses: Dyck-1 balanced parentheses (`dyck1CFG`), `{ a^n b^n }`
     (`anbnCFG`), and unary `a^{2n+3}` (`unary2n3CFG`, `unary2n3DFA`).
-/

namespace PNP.Parikh66ParikhTheorem

open PNP.Parikh66CFGSemilinearCore
open PNP.Parikh66TreeDecompositionCore
open scoped BigOperators

/-! ## Section 1: Flagship Theorem 1 — Parikh's Theorem -/

/-- **Flagship Theorem 1 (Parikh 1966):** every context-free grammar `G` over `Fin k` with finite
nonterminal alphabet `V` has a semilinear Parikh image. -/
theorem parikh66_parikh_theorem {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    IsSemilinear (parikhImage G) :=
  ⟨cfgSemilinearBasis G, parikhImage_eq_cfgSemilinearBasis G⟩

/-- Explicit finite-basis form of Parikh's theorem giving concrete base and period witnesses. -/
theorem parikh66_parikh_theorem_explicit {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    parikhImage G = ⋃ L ∈ cfgSemilinearBasis G, L.toSet :=
  parikhImage_eq_cfgSemilinearBasis G

/-! ## Section 2: Flagship Theorem 2 — Letter-Equivalent Explicit Finite Automaton -/

/-- Finite state space for the period-loop NFA realizing `{w₀} · (⋃_{u ∈ ws} {u})^*`:
`Sum.inl i` tracks progress along `w₀` (with `i = w₀.length` as the accepting hub), and
`Sum.inr ⟨j, pos⟩` tracks progress inside period word `ws[j]` at offset `pos`. -/
abbrev LinearLoopState (k : ℕ) (w₀ : List (Fin k)) (ws : List (List (Fin k))) :=
  Fin (w₀.length + 1) ⊕ Σ j : Fin ws.length, Fin (ws[j.val]).length

/-- The hub (accepting) state of `LinearLoopState k w₀ ws`. -/
def linearLoopHub {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k))) :
    LinearLoopState k w₀ ws :=
  Sum.inl ⟨w₀.length, Nat.lt_succ_self _⟩

/-- The start state of `LinearLoopState k w₀ ws`. -/
def linearLoopStart {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k))) :
    LinearLoopState k w₀ ws :=
  Sum.inl ⟨0, Nat.succ_pos _⟩

/-- Transition relation of `linearLoopNFA`: walks `w₀` to the hub, then loops nondeterministically
through any nonempty period word `u ∈ ws` and returns to the hub. -/
def linearLoopStep {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k)))
    (s : LinearLoopState k w₀ ws) (a : Fin k) : Set (LinearLoopState k w₀ ws) :=
  match s with
  | Sum.inl i =>
      if hi : i.val < w₀.length then
        { t | w₀[i.val] = a ∧ t = Sum.inl ⟨i.val + 1, Nat.succ_lt_succ hi⟩ }
      else
        { t | ∃ (j : Fin ws.length) (h0 : 0 < (ws[j.val]).length),
            (ws[j.val])[0]'h0 = a ∧
            if h1 : 1 < (ws[j.val]).length then
              t = Sum.inr ⟨j, ⟨1, h1⟩⟩
            else
              t = linearLoopHub w₀ ws }
  | Sum.inr ⟨j, pos⟩ =>
      { t | (ws[j.val])[pos.val]'pos.isLt = a ∧
          if hnext : pos.val + 1 < (ws[j.val]).length then
            t = Sum.inr ⟨j, ⟨pos.val + 1, hnext⟩⟩
          else
            t = linearLoopHub w₀ ws }

/-- Explicit finite-state NFA accepting `{w₀} · (⋃_{u ∈ ws} {u})^*` when every `u ∈ ws` is
nonempty. -/
def linearLoopNFA {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k))) :
    NFA (Fin k) (LinearLoopState k w₀ ws) where
  step := linearLoopStep w₀ ws
  start := {linearLoopStart w₀ ws}
  accept := {linearLoopHub w₀ ws}

/-- From `Sum.inl i`, reading the suffix `w₀.drop i.val` reaches the hub state. -/
theorem linearLoopNFA_evalFrom_base_drop {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k))) :
    ∀ (r : ℕ) (i : Fin (w₀.length + 1)), w₀.length - i.val = r →
      linearLoopHub w₀ ws ∈ (linearLoopNFA w₀ ws).evalFrom {Sum.inl i} (w₀.drop i.val) := by
  intro r
  induction r with
  | zero =>
      intro i hr
      have hi : i = ⟨w₀.length, Nat.lt_succ_self _⟩ := by
        apply Fin.ext
        dsimp
        omega
      subst hi
      simp [linearLoopHub, NFA.evalFrom_nil]
  | succ r ih =>
      intro i hr
      have hilt : i.val < w₀.length := by omega
      have hdrop : w₀.drop i.val = w₀[i.val] :: w₀.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hilt
      rw [hdrop, NFA.evalFrom_cons]
      have hstep : Sum.inl ⟨i.val + 1, Nat.succ_lt_succ hilt⟩ ∈
          (linearLoopNFA w₀ ws).stepSet {Sum.inl i} w₀[i.val] := by
        rw [NFA.stepSet_singleton]
        change Sum.inl ⟨i.val + 1, Nat.succ_lt_succ hilt⟩ ∈ linearLoopStep w₀ ws (Sum.inl i) _
        simp [linearLoopStep, hilt]
      have hreach := ih ⟨i.val + 1, Nat.succ_lt_succ hilt⟩ (by dsimp; omega)
      rw [NFA.mem_evalFrom_iff_exists] at hreach ⊢
      rcases hreach with ⟨s, hs, hmem⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨_, hstep, hmem⟩

/-- From `Sum.inr ⟨j, pos⟩`, reading the suffix `(ws[j.val]).drop pos.val` reaches the hub state. -/
theorem linearLoopNFA_evalFrom_loop_drop {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k)))
    (j : Fin ws.length) :
    ∀ (r : ℕ) (pos : Fin (ws[j.val]).length), (ws[j.val]).length - pos.val = r →
      linearLoopHub w₀ ws ∈
        (linearLoopNFA w₀ ws).evalFrom {Sum.inr ⟨j, pos⟩} ((ws[j.val]).drop pos.val) := by
  intro r
  induction r with
  | zero =>
      intro pos hr
      omega
  | succ r ih =>
      intro pos hr
      have hdrop : (ws[j.val]).drop pos.val =
          (ws[j.val])[pos.val]'pos.isLt :: (ws[j.val]).drop (pos.val + 1) :=
        List.drop_eq_getElem_cons pos.isLt
      rw [hdrop, NFA.evalFrom_cons]
      by_cases hnext : pos.val + 1 < (ws[j.val]).length
      · have hstep : Sum.inr ⟨j, ⟨pos.val + 1, hnext⟩⟩ ∈
            (linearLoopNFA w₀ ws).stepSet {Sum.inr ⟨j, pos⟩} ((ws[j.val])[pos.val]'pos.isLt) := by
          rw [NFA.stepSet_singleton]
          change _ ∈ linearLoopStep w₀ ws (Sum.inr ⟨j, pos⟩) _
          simp only [linearLoopStep, hnext, ↓reduceDIte, Set.mem_ofPred_eq, and_self]
        have hreach := ih ⟨pos.val + 1, hnext⟩ (by dsimp; omega)
        rw [NFA.mem_evalFrom_iff_exists] at hreach ⊢
        rcases hreach with ⟨s, hs, hmem⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact ⟨_, hstep, hmem⟩
      · have hnil : (ws[j.val]).drop (pos.val + 1) = [] := by
          apply List.drop_eq_nil_of_le
          omega
        rw [hnil, NFA.evalFrom_nil, NFA.stepSet_singleton]
        change linearLoopHub w₀ ws ∈ linearLoopStep w₀ ws (Sum.inr ⟨j, pos⟩) _
        simp only [linearLoopStep, hnext, ↓reduceDIte, Set.mem_ofPred_eq, and_self]

/-- From the hub state, reading any nonempty period word `ws[j.val]` returns to the hub state. -/
theorem linearLoopNFA_evalFrom_hub_period {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k)))
    (j : Fin ws.length) (hpos : 0 < (ws[j.val]).length) :
    linearLoopHub w₀ ws ∈
      (linearLoopNFA w₀ ws).evalFrom {linearLoopHub w₀ ws} ws[j.val] := by
  have hdrop : ws[j.val] = (ws[j.val])[0]'hpos :: (ws[j.val]).drop 1 := by
    simpa using List.drop_eq_getElem_cons hpos
  rw [hdrop, NFA.evalFrom_cons]
  by_cases h1 : 1 < (ws[j.val]).length
  · have hstep : Sum.inr ⟨j, ⟨1, h1⟩⟩ ∈
        (linearLoopNFA w₀ ws).stepSet {linearLoopHub w₀ ws} ((ws[j.val])[0]'hpos) := by
      rw [NFA.stepSet_singleton]
      change _ ∈ linearLoopStep w₀ ws (linearLoopHub w₀ ws) _
      simp only [linearLoopHub, linearLoopStep, lt_irrefl, ↓reduceDIte, Set.mem_ofPred_eq]
      exact ⟨j, hpos, rfl, by simp only [h1, ↓reduceDIte]⟩
    have hreach := linearLoopNFA_evalFrom_loop_drop w₀ ws j ((ws[j.val]).length - 1) ⟨1, h1⟩ rfl
    rw [NFA.mem_evalFrom_iff_exists] at hreach ⊢
    rcases hreach with ⟨s, hs, hmem⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨_, hstep, hmem⟩
  · have hnil : (ws[j.val]).drop 1 = [] := by
      apply List.drop_eq_nil_of_le
      omega
    rw [hnil, NFA.evalFrom_nil, NFA.stepSet_singleton]
    change linearLoopHub w₀ ws ∈ linearLoopStep w₀ ws (linearLoopHub w₀ ws) _
    simp only [linearLoopHub, linearLoopStep, lt_irrefl, ↓reduceDIte, Set.mem_ofPred_eq]
    exact ⟨j, hpos, rfl, by simp only [h1, ↓reduceDIte]⟩

/-- Structural characterization of words reaching `linearLoopHub w₀ ws` from any state `s`. -/
theorem linearLoopNFA_evalFrom_hub_implies {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k))) :
    ∀ (x : List (Fin k)) (s : LinearLoopState k w₀ ws),
      linearLoopHub w₀ ws ∈ (linearLoopNFA w₀ ws).evalFrom {s} x →
      match s with
      | Sum.inl i => ∃ us : List (List (Fin k)), (∀ u ∈ us, u ∈ ws) ∧ x = w₀.drop i.val ++ us.flatten
      | Sum.inr ⟨j, pos⟩ =>
          ∃ us : List (List (Fin k)),
            (∀ u ∈ us, u ∈ ws) ∧ x = (ws[j.val]).drop pos.val ++ us.flatten := by
  intro x
  induction x with
  | nil =>
      intro s hs
      rw [NFA.evalFrom_nil, Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨[], by simp, ?_⟩
      simp
  | cons a xs ih =>
      intro s hs
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hs
      rcases hs with ⟨t, htStep, htReach⟩
      have hrec := ih t htReach
      cases s with
      | inl i =>
          change t ∈ linearLoopStep w₀ ws (Sum.inl i) a at htStep
          by_cases hi : i.val < w₀.length
          · simp only [linearLoopStep, hi, ↓reduceDIte, Set.mem_ofPred_eq] at htStep
            rcases htStep with ⟨ha, rfl⟩
            rcases hrec with ⟨us, hus, rfl⟩
            refine ⟨us, hus, ?_⟩
            have hdrop : w₀.drop i.val = w₀[i.val] :: w₀.drop (i.val + 1) :=
              List.drop_eq_getElem_cons hi
            rw [hdrop, ha, List.cons_append]
          · have hieq : i.val = w₀.length := by omega
            simp only [linearLoopStep, hi, ↓reduceDIte, Set.mem_ofPred_eq] at htStep
            rcases htStep with ⟨j, h0, ha, htEq⟩
            by_cases h1 : 1 < (ws[j.val]).length
            · simp only [h1, ↓reduceDIte] at htEq
              subst htEq
              rcases hrec with ⟨us, hus, rfl⟩
              refine ⟨ws[j.val] :: us, ?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.getElem_mem j.isLt
                · exact hus u hu'
              · have hdrop : ws[j.val] = (ws[j.val])[0]'h0 :: (ws[j.val]).drop 1 := by
                  simpa using List.drop_eq_getElem_cons h0
                rw [hieq, List.drop_length, List.nil_append, List.flatten_cons]
                conv_rhs => rw [hdrop]
                rw [ha, List.cons_append]
            · simp only [h1, ↓reduceDIte] at htEq
              subst htEq
              rcases hrec with ⟨us, hus, rfl⟩
              refine ⟨ws[j.val] :: us, ?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.getElem_mem j.isLt
                · exact hus u hu'
              · have hdrop : ws[j.val] = [a] := by
                  have hd : ws[j.val] = (ws[j.val])[0]'h0 :: (ws[j.val]).drop 1 := by
                    simpa using List.drop_eq_getElem_cons h0
                  have hnil : (ws[j.val]).drop 1 = [] := List.drop_eq_nil_of_le (by omega)
                  rw [hnil, ha] at hd
                  exact hd
                rw [hieq, List.drop_length, List.nil_append, List.flatten_cons, hdrop]
                simp
      | inr jp =>
          rcases jp with ⟨j, pos⟩
          change t ∈ linearLoopStep w₀ ws (Sum.inr ⟨j, pos⟩) a at htStep
          simp only [linearLoopStep, Set.mem_ofPred_eq] at htStep
          rcases htStep with ⟨ha, htEq⟩
          by_cases hnext : pos.val + 1 < (ws[j.val]).length
          · simp only [hnext, ↓reduceDIte] at htEq
            subst htEq
            rcases hrec with ⟨us, hus, rfl⟩
            refine ⟨us, hus, ?_⟩
            have hdrop : (ws[j.val]).drop pos.val =
                (ws[j.val])[pos.val]'pos.isLt :: (ws[j.val]).drop (pos.val + 1) :=
              List.drop_eq_getElem_cons pos.isLt
            rw [hdrop, ha, List.cons_append]
          · simp only [hnext, ↓reduceDIte] at htEq
            subst htEq
            rcases hrec with ⟨us, hus, rfl⟩
            refine ⟨us, hus, ?_⟩
            have hdrop : (ws[j.val]).drop pos.val = [a] := by
              have hd := List.drop_eq_getElem_cons pos.isLt
              have hnil : (ws[j.val]).drop (pos.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [hnil, ha] at hd
              exact hd
            rw [hdrop]
            simp

/-- Exact language accepted by `linearLoopNFA w₀ ws` when every `u ∈ ws` is nonempty:
`{ w₀ ++ us.flatten | ∀ u ∈ us, u ∈ ws }`. -/
theorem linearLoopNFA_accepts {k : ℕ} (w₀ : List (Fin k)) (ws : List (List (Fin k)))
    (hnonempty : ∀ u ∈ ws, u ≠ []) (w : List (Fin k)) :
    w ∈ (linearLoopNFA w₀ ws).accepts ↔
      ∃ us : List (List (Fin k)), (∀ u ∈ us, u ∈ ws) ∧ w = w₀ ++ us.flatten := by
  constructor
  · intro hw
    rw [NFA.mem_accepts] at hw
    rcases hw with ⟨s, hsAcc, hsReach⟩
    change s ∈ ({linearLoopHub w₀ ws} : Set _) at hsAcc
    rw [Set.mem_singleton_iff] at hsAcc
    subst hsAcc
    have h := linearLoopNFA_evalFrom_hub_implies w₀ ws w (linearLoopStart w₀ ws) hsReach
    simpa [linearLoopStart] using h
  · rintro ⟨us, hus, rfl⟩
    rw [NFA.mem_accepts]
    refine ⟨linearLoopHub w₀ ws, Set.mem_singleton _, ?_⟩
    change linearLoopHub w₀ ws ∈
      (linearLoopNFA w₀ ws).evalFrom {linearLoopStart w₀ ws} (w₀ ++ us.flatten)
    rw [NFA.evalFrom_append]
    have hbase : linearLoopHub w₀ ws ∈
        (linearLoopNFA w₀ ws).evalFrom {linearLoopStart w₀ ws} w₀ := by
      simpa [linearLoopStart] using
        linearLoopNFA_evalFrom_base_drop w₀ ws w₀.length ⟨0, Nat.succ_pos _⟩ (by simp)
    have hloop : ∀ (vs : List (List (Fin k))), (∀ u ∈ vs, u ∈ ws) →
        linearLoopHub w₀ ws ∈
          (linearLoopNFA w₀ ws).evalFrom {linearLoopHub w₀ ws} vs.flatten := by
      intro vs
      induction vs with
      | nil => intro _; simp [NFA.evalFrom_nil]
      | cons u vs ih =>
          intro hvs
          have huMem : u ∈ ws := hvs u (List.mem_cons_self ..)
          rcases List.mem_iff_getElem.mp huMem with ⟨j, hj, rfl⟩
          have hpos : 0 < (ws[j]'hj).length :=
            List.length_pos_of_ne_nil (hnonempty _ huMem)
          have h1 := linearLoopNFA_evalFrom_hub_period w₀ ws ⟨j, hj⟩ hpos
          have h2 := ih (fun v hv => hvs v (List.mem_cons_of_mem _ hv))
          rw [List.flatten_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
          exact ⟨linearLoopHub w₀ ws, h1, h2⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨linearLoopHub w₀ ws, hbase, hloop us hus⟩

/-- List of nonempty canonical period words associated with a `LinearSet k`. -/
noncomputable def linearPeriodWords {k : ℕ} (L : LinearSet k) : List (List (Fin k)) :=
  (L.periods.toList.filter (fun p => decide (p ≠ 0))).map canonicalWord

/-- Every word in `linearPeriodWords L` is nonempty. -/
theorem linearPeriodWords_nonempty {k : ℕ} (L : LinearSet k) :
    ∀ u ∈ linearPeriodWords L, u ≠ [] := by
  intro u hu
  rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
  have hpne : p ≠ 0 := of_decide_eq_true (List.mem_filter.mp hp).2
  intro hnil
  apply hpne
  rw [← parikhVec_canonicalWord p, hnil, parikhVec_nil]

/-- Explicit finite-state NFA whose Parikh image is identically `L.toSet`. -/
noncomputable def linearSetNFA {k : ℕ} (L : LinearSet k) :
    NFA (Fin k) (LinearLoopState k (canonicalWord L.base) (linearPeriodWords L)) :=
  linearLoopNFA (canonicalWord L.base) (linearPeriodWords L)

/-- The Parikh image of `(linearSetNFA L).accepts` equals `L.toSet`. -/
theorem linearSetNFA_parikhImage {k : ℕ} (L : LinearSet k) :
    langParikhImage (linearSetNFA L).accepts = L.toSet := by
  ext v
  simp only [langParikhImage, LinearSet.mem_toSet_iff_exists_list]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w ∈ (linearSetNFA L).accepts at hw
    rw [linearSetNFA, linearLoopNFA_accepts _ _ (linearPeriodWords_nonempty L)] at hw
    rcases hw with ⟨us, hus, rfl⟩
    refine ⟨us.map parikhVec, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp (hus u hu) with ⟨q, hq, rfl⟩
      rw [parikhVec_canonicalWord]
      exact Finset.mem_toList.mp (List.mem_filter.mp hq).1
    · rw [parikhVec_append, parikhVec_canonicalWord, parikhVec_flatten]
  · rintro ⟨ps, hps, rfl⟩
    let psNz := ps.filter (fun p => decide (p ≠ 0))
    have hsumEq : psNz.sum = ps.sum := by
      have hgen : ∀ (qs : List (ParikhVec k)),
          (qs.filter (fun p => decide (p ≠ 0))).sum = qs.sum := by
        intro qs
        induction qs with
        | nil => rfl
        | cons q qs ih =>
            by_cases hq : q = 0
            · subst hq
              rw [List.filter_cons]
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.sum_cons, zero_add]
              exact ih
            · rw [List.filter_cons]
              simp only [hq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons, ih]
      exact hgen ps
    refine ⟨canonicalWord L.base ++ (psNz.map canonicalWord).flatten, ?_, ?_⟩
    · change _ ∈ (linearSetNFA L).accepts
      rw [linearSetNFA, linearLoopNFA_accepts _ _ (linearPeriodWords_nonempty L)]
      refine ⟨psNz.map canonicalWord, ?_, rfl⟩
      intro u hu
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hpMem, hpNz⟩
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (hps p hpMem), hpNz⟩,
        rfl⟩
    · rw [parikhVec_append, parikhVec_canonicalWord, parikhVec_flatten, List.map_map]
      have hcomp : (parikhVec (k := k) ∘ canonicalWord) = id := by
        funext q; exact parikhVec_canonicalWord q
      rw [hcomp, List.map_id, hsumEq]

/-- Disjoint-union state type for a finite `SemilinearSet k`. -/
abbrev SemilinearNFAState {k : ℕ} (S : SemilinearSet k) :=
  Σ L : { L : LinearSet k // L ∈ S },
    LinearLoopState k (canonicalWord L.val.base) (linearPeriodWords L.val)

/-- Disjoint-union finite-state NFA for an arbitrary semilinear set `S`. -/
noncomputable def semilinearNFA {k : ℕ} (S : SemilinearSet k) :
    NFA (Fin k) (SemilinearNFAState S) where
  step s a :=
    { t | ∃ (h : t.1 = s.1), (h ▸ t.2) ∈ (linearSetNFA s.1.val).step s.2 a }
  start := { s | s.2 ∈ (linearSetNFA s.1.val).start }
  accept := { s | s.2 ∈ (linearSetNFA s.1.val).accept }

/-- Evaluation in `semilinearNFA S` stays inside each disjoint component `L ∈ S`. -/
theorem semilinearNFA_evalFrom_component {k : ℕ} (S : SemilinearSet k)
    (L : { L : LinearSet k // L ∈ S }) (x : List (Fin k))
    (s : LinearLoopState k (canonicalWord L.val.base) (linearPeriodWords L.val))
    (t : SemilinearNFAState S) :
    t ∈ (semilinearNFA S).evalFrom {⟨L, s⟩} x ↔
      ∃ (h : t.1 = L), (h ▸ t.2) ∈ (linearSetNFA L.val).evalFrom {s} x := by
  induction x generalizing s with
  | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h, h2⟩
        rcases t with ⟨L', t'⟩
        dsimp at h h2
        subst h
        subst h2
        rfl
  | cons a xs ih =>
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      constructor
      · rintro ⟨u, huStep, huReach⟩
        rcases huStep with ⟨huEq, huStep'⟩
        rcases u with ⟨L', u'⟩
        dsimp at huEq huStep'
        subst huEq
        rcases (ih u').mp huReach with ⟨htEq, htReach'⟩
        refine ⟨htEq, ?_⟩
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
        exact ⟨u', huStep', htReach'⟩
      · rintro ⟨htEq, htReach⟩
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at htReach
        rcases htReach with ⟨u', huStep', huReach'⟩
        refine ⟨⟨L, u'⟩, ⟨rfl, huStep'⟩, (ih u').mpr ⟨htEq, huReach'⟩⟩

/-- Exact language of `semilinearNFA S`: union over `L ∈ S` of `(linearSetNFA L).accepts`. -/
theorem semilinearNFA_accepts {k : ℕ} (S : SemilinearSet k) (w : List (Fin k)) :
    w ∈ (semilinearNFA S).accepts ↔ ∃ (L : LinearSet k) (_ : L ∈ S), w ∈ (linearSetNFA L).accepts := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨t, htAcc, htReach⟩
    rw [NFA.mem_evalFrom_iff_exists] at htReach
    rcases htReach with ⟨s, hsStart, htReach⟩
    rcases s with ⟨L, s'⟩
    rcases (semilinearNFA_evalFrom_component S L w s' t).mp htReach with ⟨htEq, htReach'⟩
    rcases t with ⟨L', t'⟩
    dsimp at htEq htReach' htAcc
    cases htEq
    refine ⟨L.val, L.property, ?_⟩
    rw [NFA.mem_accepts]
    exact ⟨t', htAcc, (NFA.mem_evalFrom_iff_exists).mpr ⟨s', hsStart, htReach'⟩⟩
  · rintro ⟨L, hL, hw⟩
    rw [NFA.mem_accepts] at hw
    rcases hw with ⟨t', htAcc, htReach'⟩
    rw [NFA.mem_evalFrom_iff_exists] at htReach'
    rcases htReach' with ⟨s', hsStart, htReach'⟩
    refine ⟨⟨⟨L, hL⟩, t'⟩, htAcc, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨⟨⟨L, hL⟩, s'⟩, hsStart,
      (semilinearNFA_evalFrom_component S ⟨L, hL⟩ w s' ⟨⟨L, hL⟩, t'⟩).mpr ⟨rfl, htReach'⟩⟩

/-- The Parikh image of `(semilinearNFA S).accepts` equals `S.toSet`. -/
theorem semilinearNFA_parikhImage {k : ℕ} (S : SemilinearSet k) :
    langParikhImage (semilinearNFA S).accepts = S.toSet := by
  ext v
  simp only [langParikhImage, SemilinearSet.mem_toSet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w ∈ (semilinearNFA S).accepts at hw
    rcases (semilinearNFA_accepts S w).mp hw with ⟨L, hL, hwL⟩
    refine ⟨L, hL, ?_⟩
    rw [← linearSetNFA_parikhImage L]
    exact ⟨w, hwL, rfl⟩
  · rintro ⟨L, hL, hv⟩
    rw [← linearSetNFA_parikhImage L] at hv
    rcases hv with ⟨w, hwL, rfl⟩
    exact ⟨w, (semilinearNFA_accepts S w).mpr ⟨L, hL, hwL⟩, rfl⟩

/-- Explicit finite-state NFA letter-equivalent to a context-free grammar `G`. -/
noncomputable def cfgLetterEquivNFA {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    NFA (Fin k) (SemilinearNFAState (cfgSemilinearBasis G)) :=
  semilinearNFA (cfgSemilinearBasis G)

/-- Determinized finite-state DFA letter-equivalent to a context-free grammar `G`. -/
noncomputable def cfgLetterEquivDFA {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    DFA (Fin k) (Set (SemilinearNFAState (cfgSemilinearBasis G))) :=
  (cfgLetterEquivNFA G).toDFA

/-- The explicit finite-state DFA `cfgLetterEquivDFA G` has the exact same Parikh image as `G`. -/
theorem cfgLetterEquivDFA_parikhImage {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    langParikhImage (cfgLetterEquivDFA G).accepts = parikhImage G := by
  rw [cfgLetterEquivDFA, NFA.toDFA_correct, cfgLetterEquivNFA, semilinearNFA_parikhImage,
    parikhImage_eq_cfgSemilinearBasis]

/-- **Flagship Theorem 2 (Parikh 1966):** every context-free grammar `G` over `Fin k` is
letter-equivalent (identical Parikh image) to a regular language recognized by the explicit
finite-state DFA `cfgLetterEquivDFA G`. -/
theorem parikh66_letter_equivalent_regular {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    ∃ L : Language (Fin k), L.IsRegular ∧ langParikhImage L = parikhImage G := by
  classical
  refine ⟨(cfgLetterEquivDFA G).accepts, ?_, cfgLetterEquivDFA_parikhImage G⟩
  exact ⟨Set (SemilinearNFAState (cfgSemilinearBasis G)), inferInstance, cfgLetterEquivDFA G, rfl⟩

/-! ## Section 3: Flagship Theorem 3 — Unary Context-Free Languages Are Regular -/

/-- A 1D arithmetic progression `{ base + period * t | t ∈ ℕ }`. -/
structure ArithProg where
  -- Starting offset `b`.
  base : ℕ
  -- Step size `q` (`q = 0` yields the singleton `{b}`).
  period : ℕ
  deriving DecidableEq, Repr

/-- The subset of `ℕ` generated by an arithmetic progression `ap`. -/
def ArithProg.toSet (ap : ArithProg) : Set ℕ :=
  { m | ∃ t : ℕ, m = ap.base + ap.period * t }

/-- Every 1D linear set `L : LinearSet 1` (viewed as a subset of `ℕ` via coordinate `0`) is a
finite union of single-period arithmetic progressions `ArithProg`. -/
theorem linearSet1D_eq_finset_arithProgs (L : LinearSet 1) :
    ∃ aps : List ArithProg,
      { m : ℕ | (fun _ : Fin 1 => m) ∈ L.toSet } = ⋃ ap ∈ aps, ap.toSet := by
  classical
  let A : Set ℕ := { m : ℕ | (fun _ : Fin 1 => m) ∈ L.toSet }
  by_cases hpos : ∃ p ∈ L.periods, 0 < p 0
  · rcases hpos with ⟨p₀, hp₀Mem, hp₀Pos⟩
    let q : ℕ := p₀ 0
    have hqPos : 0 < q := hp₀Pos
    let residueProgs : List ArithProg :=
      (List.finRange q).filterMap fun r =>
        if h : ∃ m : ℕ, m ∈ A ∧ m % q = r.val then
          some ⟨Nat.find h, q⟩
        else none
    refine ⟨residueProgs, ?_⟩
    ext m
    simp only [Set.mem_iUnion]
    constructor
    · intro hm
      let r : Fin q := ⟨m % q, Nat.mod_lt m hqPos⟩
      have hex : ∃ n : ℕ, n ∈ A ∧ n % q = r.val := ⟨m, hm, rfl⟩
      have hfind := Nat.find_spec hex
      have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm, rfl⟩
      have hdiv : q ∣ (m - Nat.find hex) := by
        have h1 := Nat.div_add_mod m q
        have h2 := Nat.div_add_mod (Nat.find hex) q
        have hmod : m % q = Nat.find hex % q := hfind.2.symm
        refine ⟨m / q - Nat.find hex / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases hdiv with ⟨t, ht⟩
      refine ⟨⟨Nat.find hex, q⟩, ?_, ⟨t, by dsimp; omega⟩⟩
      simp only [residueProgs, List.mem_filterMap]
      exact ⟨r, List.mem_finRange r, by simp [hex]⟩
    · rintro ⟨ap, hapMem, ⟨t, rfl⟩⟩
      simp only [residueProgs, List.mem_filterMap] at hapMem
      rcases hapMem with ⟨r, _, hopt⟩
      by_cases hex : ∃ n : ℕ, n ∈ A ∧ n % q = r.val
      · simp only [hex, ↓reduceDIte, Option.some.injEq] at hopt
        subst hopt
        have hbase : (fun _ : Fin 1 => Nat.find hex) ∈ L.toSet := (Nat.find_spec hex).1
        have hadd := L.add_nsmul_period_mem hbase hp₀Mem t
        have heq : (fun _ : Fin 1 => Nat.find hex) + t • p₀ =
            (fun _ : Fin 1 => Nat.find hex + q * t) := by
          ext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp [q, mul_comm]
        rw [heq] at hadd
        exact hadd
      · simp [hex] at hopt
  · push Not at hpos
    refine ⟨[⟨L.base 0, 0⟩], ?_⟩
    ext m
    simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, ArithProg.toSet, Set.mem_ofPred_eq,
      zero_mul, add_zero, exists_const]
    constructor
    · rintro ⟨c, hc⟩
      have h0 := congr_fun hc 0
      have hsum0 : ∀ T : Finset (ParikhVec 1), (∀ p ∈ T, p 0 = 0) →
          (∑ p ∈ T, c p • p) 0 = 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
            intro hT
            rw [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply,
              hT a (Finset.mem_insert_self a s)]
            simp only [nsmul_eq_mul, mul_zero, zero_add]
            exact ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
      have hzero : (∑ p ∈ L.periods, c p • p) 0 = 0 :=
        hsum0 L.periods (fun p hp => Nat.eq_zero_of_le_zero (hpos p hp))
      rw [Pi.add_apply, hzero, add_zero] at h0
      exact h0
    · intro hm
      subst hm
      have heq : (fun _ : Fin 1 => L.base 0) = L.base := by
        ext i; rw [Subsingleton.elim i 0]
      rw [heq]
      exact L.base_mem

/-- Every 1D semilinear set `S : SemilinearSet 1` is a finite union of `ArithProg`s. -/
theorem semilinearSet1D_eq_finset_arithProgs (S : SemilinearSet 1) :
    ∃ aps : List ArithProg,
      { m : ℕ | (fun _ : Fin 1 => m) ∈ S.toSet } = ⋃ ap ∈ aps, ap.toSet := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨[], ?_⟩
      ext m
      simp [SemilinearSet.toSet]
  | @insert L s _ ih =>
      rcases linearSet1D_eq_finset_arithProgs L with ⟨aps₁, h1⟩
      rcases ih with ⟨aps₂, h2⟩
      refine ⟨aps₁ ++ aps₂, ?_⟩
      ext m
      have hm1 : (fun _ : Fin 1 => m) ∈ L.toSet ↔ m ∈ ⋃ ap ∈ aps₁, ap.toSet := by
        rw [← h1]; rfl
      have hm2 : (fun _ : Fin 1 => m) ∈ SemilinearSet.toSet s ↔ m ∈ ⋃ ap ∈ aps₂, ap.toSet := by
        rw [← h2]; rfl
      change (fun _ : Fin 1 => m) ∈ SemilinearSet.toSet (insert L s) ↔ _
      rw [SemilinearSet.mem_toSet]
      have hLHS : (∃ L' ∈ insert L s, (fun _ : Fin 1 => m) ∈ L'.toSet) ↔
          (fun _ : Fin 1 => m) ∈ L.toSet ∨ (fun _ : Fin 1 => m) ∈ SemilinearSet.toSet s := by
        simp [SemilinearSet.toSet]
      rw [hLHS, hm1, hm2]
      simp only [Set.mem_iUnion, List.mem_append]
      constructor
      · rintro (⟨ap, h1, h2⟩ | ⟨ap, h1, h2⟩)
        · exact ⟨ap, Or.inl h1, h2⟩
        · exact ⟨ap, Or.inr h1, h2⟩
      · rintro ⟨ap, (h1 | h1), h2⟩
        · exact Or.inl ⟨ap, h1, h2⟩
        · exact Or.inr ⟨ap, h1, h2⟩

/-- Explicit finite-state DFA over unary alphabet `Fin 1` recognizing `{ 0^m | m ∈ ap.toSet }`,
using `ap.base + ap.period + 2` states. -/
def arithProgDFA (ap : ArithProg) : DFA (Fin 1) (Fin (ap.base + ap.period + 2)) where
  step s _ :=
    if hq : ap.period = 0 then
      if h : s.val < ap.base + 1 then ⟨s.val + 1, by omega⟩ else ⟨ap.base + 1, by omega⟩
    else
      if h : s.val + 1 < ap.base + ap.period then ⟨s.val + 1, by omega⟩ else ⟨ap.base, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨ap.base, by omega⟩}

/-- Exact state reached by `arithProgDFA ap` after reading a unary word of length `m` when
`ap.period = 0`. -/
theorem arithProgDFA_eval_zero (ap : ArithProg) (hq : ap.period = 0) (w : List (Fin 1)) :
    ((arithProgDFA ap).eval w).val = min w.length (ap.base + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [arithProgDFA]
  | append_singleton w a ih =>
      rw [DFA.eval_append_singleton]
      generalize (arithProgDFA ap).eval w = s at ih ⊢
      simp only [arithProgDFA, hq, ↓reduceDIte]
      by_cases h : s.val < ap.base + 1
      · simp only [h, ↓reduceDIte, List.length_append, List.length_singleton]
        omega
      · simp only [h, ↓reduceDIte, List.length_append, List.length_singleton]
        omega

/-- Exact state reached by `arithProgDFA ap` after reading a unary word of length `m` when
`0 < ap.period`. -/
theorem arithProgDFA_eval_pos (ap : ArithProg) (hq : 0 < ap.period) (w : List (Fin 1)) :
    ((arithProgDFA ap).eval w).val =
      if w.length < ap.base then w.length else ap.base + (w.length - ap.base) % ap.period := by
  have hne : ap.period ≠ 0 := Nat.ne_of_gt hq
  induction w using List.reverseRecOn with
  | nil =>
      by_cases hb : 0 < ap.base
      · simp [arithProgDFA, hb]
      · have hb0 : ap.base = 0 := by omega
        simp [arithProgDFA, hb0]
  | append_singleton w a ih =>
      rw [DFA.eval_append_singleton]
      generalize (arithProgDFA ap).eval w = s at ih ⊢
      simp only [arithProgDFA, hne, ↓reduceDIte, List.length_append, List.length_singleton]
      by_cases hlt : w.length < ap.base
      · simp only [hlt, ↓reduceIte] at ih
        have hstep : s.val + 1 < ap.base + ap.period := by omega
        simp only [hstep, ↓reduceDIte]
        by_cases hlt2 : w.length + 1 < ap.base
        · simp only [hlt2, ↓reduceIte]; omega
        · have heq : w.length + 1 = ap.base := by omega
          simp only [↓reduceIte, heq, lt_irrefl, Nat.sub_self, Nat.zero_mod, add_zero]
          omega
      · simp only [hlt, ↓reduceIte] at ih
        have hlt2 : ¬ (w.length + 1 < ap.base) := by omega
        simp only [hlt2, ↓reduceIte]
        have hmodlt : (w.length - ap.base) % ap.period < ap.period := Nat.mod_lt _ hq
        have hsub : w.length + 1 - ap.base = (w.length - ap.base) + 1 := by omega
        rw [hsub]
        by_cases hwrap : s.val + 1 < ap.base + ap.period
        · simp only [hwrap, ↓reduceDIte]
          have hrem : ((w.length - ap.base) + 1) % ap.period =
              (w.length - ap.base) % ap.period + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ap.period)]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        · simp only [hwrap, ↓reduceDIte]
          have hrem : (w.length - ap.base) % ap.period + 1 = ap.period := by omega
          have hdiv : ((w.length - ap.base) + 1) % ap.period = 0 := by
            have h1 := Nat.div_add_mod (w.length - ap.base) ap.period
            have heq : (w.length - ap.base) + 1 =
                ap.period * ((w.length - ap.base) / ap.period + 1) := by
              rw [Nat.mul_succ]; omega
            rw [heq, Nat.mul_mod_right]
          omega

/-- `arithProgDFA ap` accepts a unary word `w` iff `w.length ∈ ap.toSet`. -/
theorem arithProgDFA_accepts (ap : ArithProg) (w : List (Fin 1)) :
    w ∈ (arithProgDFA ap).accepts ↔ w.length ∈ ap.toSet := by
  change (arithProgDFA ap).eval w = ⟨ap.base, by omega⟩ ↔ ∃ t : ℕ, w.length = ap.base + ap.period * t
  rw [Fin.ext_iff]
  by_cases hq : ap.period = 0
  · rw [arithProgDFA_eval_zero ap hq w]
    simp only [hq, zero_mul, add_zero, exists_const]
    omega
  · have hqpos : 0 < ap.period := Nat.pos_of_ne_zero hq
    rw [arithProgDFA_eval_pos ap hqpos w]
    by_cases hlt : w.length < ap.base
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; omega
      · rintro ⟨t, ht⟩; omega
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h
        have hmod : (w.length - ap.base) % ap.period = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      · rintro ⟨t, ht⟩
        have hsub : w.length - ap.base = ap.period * t := by omega
        rw [hsub, Nat.mul_mod_right, add_zero]

/-- Product-union state type for a finite list of unary arithmetic-progression DFAs. -/
def ArithProgListState : List ArithProg → Type
  | [] => Unit
  | ap :: aps => Fin (ap.base + ap.period + 2) × ArithProgListState aps

/-- `Fintype` instance for `ArithProgListState aps`. -/
instance arithProgListStateFintype (aps : List ArithProg) : Fintype (ArithProgListState aps) := by
  induction aps with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons ap aps ih =>
      letI := ih
      exact inferInstanceAs (Fintype (Fin (ap.base + ap.period + 2) × ArithProgListState aps))

/-- Explicit finite-state DFA recognizing the union of a finite list of arithmetic progressions. -/
def arithProgListDFA : (aps : List ArithProg) → DFA (Fin 1) (ArithProgListState aps)
  | [] => ⟨fun _ _ => (), (), ∅⟩
  | ap :: aps => (arithProgDFA ap).union (arithProgListDFA aps)

/-- `arithProgListDFA aps` accepts `w` iff `w.length ∈ ap.toSet` for some `ap ∈ aps`. -/
theorem arithProgListDFA_accepts (aps : List ArithProg) (w : List (Fin 1)) :
    w ∈ (arithProgListDFA aps).accepts ↔ ∃ ap ∈ aps, w.length ∈ ap.toSet := by
  induction aps with
  | nil =>
      constructor
      · intro h; exact False.elim h
      · simp
  | cons ap aps ih =>
      change w ∈ ((arithProgDFA ap).union (arithProgListDFA aps)).accepts ↔ _
      rw [DFA.accepts_union]
      simp only [Language.mem_add, arithProgDFA_accepts, ih, List.mem_cons, exists_eq_or_imp]

/-- Explicit arithmetic-progression DFA theorem for unary context-free grammars: every unary CFG
equals the exact language of `arithProgListDFA aps` for an explicit finite list `aps`. -/
theorem parikh66_unary_cfl_arithProg_dfa {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG 1 V) :
    ∃ aps : List ArithProg, cfgLanguage G = (arithProgListDFA aps).accepts := by
  rcases semilinearSet1D_eq_finset_arithProgs (cfgSemilinearBasis G) with ⟨aps, haps⟩
  refine ⟨aps, ?_⟩
  ext w
  change w ∈ cfgLanguage G ↔ w ∈ (arithProgListDFA aps).accepts
  rw [arithProgListDFA_accepts]
  have hwVec : parikhVec w = (fun _ : Fin 1 => w.length) := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hsum := parikhVec_sum_eq_length w
    simpa using hsum
  have hmemCfg : w ∈ cfgLanguage G ↔ parikhVec w ∈ parikhImage G := by
    constructor
    · intro hw; exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', hvec⟩
      rw [parikhVec_unary_injective hvec] at hw'
      exact hw'
  rw [hmemCfg, parikhImage_eq_cfgSemilinearBasis, hwVec]
  have hmemSet : (fun _ : Fin 1 => w.length) ∈ (cfgSemilinearBasis G).toSet ↔
      w.length ∈ ⋃ ap ∈ aps, ap.toSet := by
    rw [← haps]; rfl
  rw [hmemSet]
  simp

/-- **Flagship Theorem 3 (Parikh 1966):** every unary (`k = 1`) context-free language is regular. -/
theorem parikh66_unary_cfl_is_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG 1 V) :
    Language.IsRegular (cfgLanguage G) := by
  rcases parikh66_unary_cfl_arithProg_dfa G with ⟨aps, hEq⟩
  exact ⟨ArithProgListState aps, inferInstance, arithProgListDFA aps, hEq.symm⟩

/-! ## Section 4: Flagship Theorem 4 — Non-CFL Separations, Sharpness Contrasts & Witnesses -/

/-- Any infinite subset of `ℕ` contained in a finite union of `ArithProg`s must contain an infinite
arithmetic progression (`0 < ap.period`). -/
theorem exists_pos_arithProg_of_unbounded_union {A : Set ℕ} {aps : List ArithProg}
    (hsub : A = ⋃ ap ∈ aps, ap.toSet) (hunb : ∀ N : ℕ, ∃ m ∈ A, N < m) :
    ∃ ap ∈ aps, 0 < ap.period ∧ ap.toSet ⊆ A := by
  by_contra hnone
  push Not at hnone
  let M : ℕ := (aps.map (fun ap => ap.base)).foldr max 0
  rcases hunb M with ⟨m, hmA, hmGt⟩
  rw [hsub] at hmA
  simp only [Set.mem_iUnion] at hmA
  rcases hmA with ⟨ap, hapMem, ⟨t, rfl⟩⟩
  have hsubAp : ap.toSet ⊆ A := by
    rw [hsub]
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨ap, hapMem, hx⟩
  have hper0 : ap.period = 0 := by
    by_contra hne
    exact hnone ap hapMem (Nat.pos_of_ne_zero hne) hsubAp
  have hbaseLe : ap.base ≤ M := by
    have hmemBase : ap.base ∈ aps.map (fun ap => ap.base) :=
      List.mem_map.mpr ⟨ap, hapMem, rfl⟩
    have hfold : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro _ hx; cases hx
      | cons y ys ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact le_trans (ih x hx') (le_max_right _ _)
    exact hfold _ _ hmemBase
  rw [hper0, zero_mul, add_zero] at hmGt
  omega

/-- The unary language of square lengths `{ 0^{n²} | n ∈ ℕ }`. -/
def squaresLang : Language (Fin 1) :=
  { w | ∃ n : ℕ, w = List.replicate (n * n) 0 }

/-- **Non-CFL Separation 1:** `{ a^{n²} | n ∈ ℕ }` is not context-free, proved unconditionally
from Parikh's theorem and the arithmetic-progression decomposition of 1D semilinear sets. -/
theorem squares_not_cfl :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = squaresLang := by
  rintro ⟨V, _, _, G, hEq⟩
  rcases parikh66_unary_cfl_arithProg_dfa G with ⟨aps, hdfa⟩
  let A : Set ℕ := { m | ∃ n : ℕ, m = n * n }
  have hAeq : A = ⋃ ap ∈ aps, ap.toSet := by
    ext m
    have hmem : List.replicate m (0 : Fin 1) ∈ squaresLang ↔
        List.replicate m (0 : Fin 1) ∈ (arithProgListDFA aps).accepts := by
      rw [← hEq, hdfa]
    rw [arithProgListDFA_accepts, List.length_replicate] at hmem
    have hlhs : List.replicate m (0 : Fin 1) ∈ squaresLang ↔ m ∈ A := by
      simp only [squaresLang, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have := congr_arg List.length hn
        simp at this
        exact ⟨n, this⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n, rfl⟩
    rw [hlhs] at hmem
    simpa using hmem
  have hunb : ∀ N : ℕ, ∃ m ∈ A, N < m := by
    intro N
    refine ⟨(N + 1) * (N + 1), ⟨N + 1, rfl⟩, ?_⟩
    nlinarith
  rcases exists_pos_arithProg_of_unbounded_union hAeq hunb with ⟨ap, _, hqPos, hsub⟩
  have hm1 : ap.base + ap.period * ap.period ∈ A := hsub ⟨ap.period, rfl⟩
  have hm2 : ap.base + ap.period * (ap.period + 1) ∈ A := hsub ⟨ap.period + 1, rfl⟩
  rcases hm1 with ⟨k, hk⟩
  rcases hm2 with ⟨l, hl⟩
  have hmul : ap.period * (ap.period + 1) = ap.period * ap.period + ap.period :=
    Nat.mul_succ ap.period ap.period
  have hkl : k < l := by nlinarith
  have hkge : ap.period ≤ k := by nlinarith
  have hdiff : l * l - k * k = ap.period := by omega
  have hlb : 2 * k + 1 ≤ l * l - k * k := by
    have : (k + 1) * (k + 1) ≤ l * l := Nat.mul_le_mul hkl hkl
    nlinarith
  omega

/-- The unary language of power-of-two lengths `{ 0^{2^n} | n ∈ ℕ }`. -/
def powersOfTwoLang : Language (Fin 1) :=
  { w | ∃ n : ℕ, w = List.replicate (2 ^ n) 0 }

/-- **Non-CFL Separation 2:** `{ a^{2^n} | n ∈ ℕ }` is not context-free, proved unconditionally
from Parikh's theorem and 1D arithmetic-progression decomposition. -/
theorem powers_of_two_not_cfl :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = powersOfTwoLang := by
  rintro ⟨V, _, _, G, hEq⟩
  rcases parikh66_unary_cfl_arithProg_dfa G with ⟨aps, hdfa⟩
  let A : Set ℕ := { m | ∃ n : ℕ, m = 2 ^ n }
  have hAeq : A = ⋃ ap ∈ aps, ap.toSet := by
    ext m
    have hmem : List.replicate m (0 : Fin 1) ∈ powersOfTwoLang ↔
        List.replicate m (0 : Fin 1) ∈ (arithProgListDFA aps).accepts := by
      rw [← hEq, hdfa]
    rw [arithProgListDFA_accepts, List.length_replicate] at hmem
    have hlhs : List.replicate m (0 : Fin 1) ∈ powersOfTwoLang ↔ m ∈ A := by
      simp only [powersOfTwoLang, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have := congr_arg List.length hn
        simp at this
        exact ⟨n, this⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n, rfl⟩
    rw [hlhs] at hmem
    simpa using hmem
  have hunb : ∀ N : ℕ, ∃ m ∈ A, N < m := by
    intro N
    exact ⟨2 ^ (N + 1), ⟨N + 1, rfl⟩, lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)⟩
  rcases exists_pos_arithProg_of_unbounded_union hAeq hunb with ⟨ap, _, hqPos, hsub⟩
  have hm1 : ap.base + ap.period * 2 ∈ A := hsub ⟨2, rfl⟩
  have hm2 : ap.base + ap.period * 3 ∈ A := hsub ⟨3, rfl⟩
  rcases hm1 with ⟨a, ha⟩
  rcases hm2 with ⟨b, hb⟩
  have hab : a < b := by
    by_contra hle
    push Not at hle
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hle
    omega
  have hpow : 2 * 2 ^ a ≤ 2 ^ b := by
    have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
    simpa [Nat.pow_succ, mul_comm] using this
  omega

/-! ### Sharpness Contrast 1: `{ a^n b^n }` Is Non-Regular Yet Letter-Equivalent to `(ab)^*` -/

/-- The classic context-free language `{ 0^n 1^n | n ∈ ℕ }` over `Fin 2`. -/
def anbnLang : Language (Fin 2) :=
  { w | ∃ n : ℕ, w = List.replicate n (0 : Fin 2) ++ List.replicate n (1 : Fin 2) }

/-- Explicit 2-rule CFG `S → 0 S 1 | ε` generating `anbnLang`. -/
def anbnCFG : ParikhCFG 2 Unit where
  start := ()
  prods :=
    [ ⟨(), [.term 0, .nonterm (), .term 1]⟩,
      ⟨(), []⟩ ]

/-- Explicit parse tree for `0^n 1^n` in `anbnCFG`. -/
def anbnParseTree : ℕ → ParseTree anbnCFG ()
  | 0 => .node (by simp [anbnCFG]) .nil
  | n + 1 =>
      .node (by simp [anbnCFG])
        (.consTerm (a := 0) (.consNonterm (anbnParseTree n) (.consTerm (a := 1) .nil)))

/-- The yield of `anbnParseTree n` is `0^n 1^n`. -/
theorem anbnParseTree_yield (n : ℕ) :
    (anbnParseTree n).yield =
      List.replicate n (0 : Fin 2) ++ List.replicate n (1 : Fin 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [anbnParseTree, ParseTree.yield, ParseForest.yield, ih]
      rw [List.replicate_succ, List.replicate_succ']
      simp [List.append_assoc]

/-- `anbnCFG` generates `anbnLang` exactly. -/
theorem anbnCFG_language : cfgLanguage anbnCFG = anbnLang := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    suffices h : ∀ (u : ParseTree anbnCFG ()), u.yield ∈ anbnLang by exact h t
    intro u
    have hrec : ∀ (sz : ℕ) (u : ParseTree anbnCFG ()), u.size ≤ sz → u.yield ∈ anbnLang := by
      intro sz
      induction sz with
      | zero => intro u hsz; have := u.size_pos; omega
      | succ sz ih =>
          intro u hsz
          cases u with
          | node hrule ch =>
              simp only [anbnCFG, List.mem_cons, List.not_mem_nil, or_false,
                CFGProd.mk.injEq, true_and] at hrule
              rcases hrule with rfl | rfl
              · cases ch with
                | consTerm ch1 =>
                    cases ch1 with
                    | consNonterm sub ch2 =>
                        cases ch2 with
                        | consTerm ch3 =>
                            cases ch3 with
                            | nil =>
                                have hsubsz : sub.size ≤ sz := by
                                  simp [ParseTree.size, ParseForest.size] at hsz
                                  omega
                                rcases ih sub hsubsz with ⟨n, hn⟩
                                refine ⟨n + 1, ?_⟩
                                simp only [ParseTree.yield, ParseForest.yield, hn]
                                rw [List.replicate_succ, List.replicate_succ']
                                simp [List.append_assoc]
              · cases ch with
                | nil => exact ⟨0, rfl⟩
    exact hrec u.size u (le_refl _)
  · rintro ⟨n, rfl⟩
    exact ⟨anbnParseTree n, anbnParseTree_yield n⟩

/-- Myhill–Nerode / pigeonhole proof that `anbnLang` is not regular. -/
theorem anbnLang_not_regular : ¬ Language.IsRegular anbnLang := by
  rintro ⟨σ, hfin, M, hM⟩
  have hpig := Fintype.exists_ne_map_eq_of_card_lt
    (f := fun i : Fin (Fintype.card σ + 1) => M.eval (List.replicate i.val (0 : Fin 2)))
    (by simp)
  rcases hpig with ⟨i, j, hne, heq⟩
  have hiMem : List.replicate i.val (0 : Fin 2) ++ List.replicate i.val (1 : Fin 2) ∈ M.accepts := by
    rw [hM]; exact ⟨i.val, rfl⟩
  have hjMem : List.replicate j.val (0 : Fin 2) ++ List.replicate i.val (1 : Fin 2) ∈ M.accepts := by
    change M.eval (List.replicate j.val 0 ++ List.replicate i.val 1) ∈ M.accept
    rw [DFA.eval, DFA.evalFrom_of_append]
    change M.evalFrom (M.eval (List.replicate j.val 0)) (List.replicate i.val 1) ∈ M.accept
    rw [← heq]
    simpa [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using hiMem
  rw [hM] at hjMem
  rcases hjMem with ⟨n, hn⟩
  have hcount0 : (List.replicate j.val (0 : Fin 2) ++ List.replicate i.val (1 : Fin 2)).count 0 =
      (List.replicate n (0 : Fin 2) ++ List.replicate n (1 : Fin 2)).count 0 :=
    congr_arg (List.count (0 : Fin 2)) hn
  have hcount1 : (List.replicate j.val (0 : Fin 2) ++ List.replicate i.val (1 : Fin 2)).count 1 =
      (List.replicate n (0 : Fin 2) ++ List.replicate n (1 : Fin 2)).count 1 :=
    congr_arg (List.count (1 : Fin 2)) hn
  simp [List.count_append, List.count_replicate] at hcount0 hcount1
  exact hne (Fin.ext (by omega))

/-- Explicit 3-state DFA over `Fin 2` accepting `(01)^*`:
state `0` is start/accept, state `1` expects `1`, and state `2` is the rejecting sink. -/
def abStarDFA : DFA (Fin 2) (Fin 3) where
  step s a :=
    match s.val, a.val with
    | 0, 0 => 1
    | 1, 1 => 0
    | _, _ => 2
  start := 0
  accept := {0}

/-- Exact state transitions of `abStarDFA` on repeating `[0, 1]`. -/
theorem abStarDFA_accepts_rep (n : ℕ) :
    (List.replicate n [(0 : Fin 2), (1 : Fin 2)]).flatten ∈ abStarDFA.accepts := by
  change abStarDFA.eval (List.replicate n [0, 1]).flatten = 0
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, DFA.eval, DFA.evalFrom_of_append]
      have h01 : abStarDFA.evalFrom 0 [(0 : Fin 2), (1 : Fin 2)] = 0 := rfl
      change abStarDFA.evalFrom (abStarDFA.evalFrom 0 [0, 1]) _ = 0
      rw [h01]
      exact ih

/-- Every word accepted by `abStarDFA` has equal counts of `0` and `1`. -/
theorem abStarDFA_counts_eq (w : List (Fin 2)) :
    (abStarDFA.eval w = 0 → parikhVec w 0 = parikhVec w 1) ∧
    (abStarDFA.eval w = 1 → parikhVec w 0 = parikhVec w 1 + 1) := by
  induction w using List.reverseRecOn with
  | nil =>
      constructor
      · intro _; simp
      · intro h; simp [abStarDFA] at h
  | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, parikhVec_append, parikhVec_singleton]
      fin_cases a
      · constructor
        · intro h
          generalize abStarDFA.eval w = s at h
          fin_cases s <;> simp [abStarDFA] at h
        · intro h
          have hs0 : abStarDFA.eval w = 0 := by
            generalize abStarDFA.eval w = s at h ⊢
            fin_cases s <;> simp [abStarDFA] at h ⊢
          have := ih.1 hs0
          simp [singleVec, this]
      · constructor
        · intro h
          have hs1 : abStarDFA.eval w = 1 := by
            generalize abStarDFA.eval w = s at h ⊢
            fin_cases s <;> simp [abStarDFA] at h ⊢
          have := ih.2 hs1
          simp [singleVec, this]
        · intro h
          generalize abStarDFA.eval w = s at h
          fin_cases s <;> simp [abStarDFA] at h

/-- Exact Parikh image of `abStarDFA.accepts`: `{ v | v 0 = v 1 }`. -/
theorem abStarDFA_parikhImage :
    langParikhImage abStarDFA.accepts = { v : ParikhVec 2 | v 0 = v 1 } := by
  ext v
  simp only [langParikhImage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (abStarDFA_counts_eq w).1 hw
  · intro hv
    refine ⟨(List.replicate (v 0) [(0 : Fin 2), (1 : Fin 2)]).flatten,
      abStarDFA_accepts_rep (v 0), ?_⟩
    have hrep : ∀ n : ℕ, parikhVec (List.replicate n [(0 : Fin 2), (1 : Fin 2)]).flatten =
        fun _ => n := by
      intro n
      induction n with
      | zero => ext i; simp
      | succ n ih =>
          rw [List.replicate_succ, List.flatten_cons, parikhVec_append, ih]
          ext i
          fin_cases i <;> simp [singleVec] <;> omega
    rw [hrep]
    ext i
    fin_cases i
    · rfl
    · exact hv

/-- Exact Parikh image of `anbnLang`: `{ v | v 0 = v 1 }`. -/
theorem anbnLang_parikhImage :
    langParikhImage anbnLang = { v : ParikhVec 2 | v 0 = v 1 } := by
  ext v
  simp only [langParikhImage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
    simp [singleVec]
  · intro hv
    refine ⟨List.replicate (v 0) (0 : Fin 2) ++ List.replicate (v 0) (1 : Fin 2),
      ⟨v 0, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · simp [singleVec]
    · simp [singleVec, hv]

/-- **Sharpness Contrast 1:** `anbnLang` is context-free and non-regular, yet letter-equivalent
to the regular language accepted by `abStarDFA`. -/
theorem anbn_nonregular_yet_letter_equiv_ab_star :
    cfgLanguage anbnCFG = anbnLang ∧
    ¬ Language.IsRegular anbnLang ∧
    Language.IsRegular abStarDFA.accepts ∧
    langParikhImage anbnLang = langParikhImage abStarDFA.accepts := by
  refine ⟨anbnCFG_language, anbnLang_not_regular, ⟨Fin 3, inferInstance, abStarDFA, rfl⟩, ?_⟩
  rw [anbnLang_parikhImage, abStarDFA_parikhImage]

/-! ### Sharpness Contrast 2: `{ a^n b^n c^n }` Has Linear Parikh Image Yet Is Not Context-Free -/

/-- Maximum production RHS length of a grammar `G`, floored at `2` so `2 ≤ maxRHS G`. -/
def maxRHS {k : ℕ} {V : Type} (G : ParikhCFG k V) : ℕ :=
  max 2 ((G.prods.map (fun p => p.rhs.length)).foldr max 0)

/-- `2 ≤ maxRHS G` always holds. -/
theorem two_le_maxRHS {k : ℕ} {V : Type} (G : ParikhCFG k V) : 2 ≤ maxRHS G :=
  le_max_left _ _

/-- Every production rule `prod ∈ G.prods` has `prod.rhs.length ≤ maxRHS G`. -/
theorem rhs_length_le_maxRHS {k : ℕ} {V : Type} {G : ParikhCFG k V}
    {prod : CFGProd k V} (h : prod ∈ G.prods) : prod.rhs.length ≤ maxRHS G := by
  apply le_trans _ (le_max_right 2 _)
  have hmem : prod.rhs.length ∈ G.prods.map (fun p => p.rhs.length) :=
    List.mem_map.mpr ⟨prod, h, rfl⟩
  have hfold : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact le_trans (ih x hx') (le_max_right _ _)
  exact hfold _ _ hmem

mutual
  /-- Yield length bound: every `ParseTree G A` has `t.yield.length ≤ (maxRHS G) ^ t.height`. -/
  theorem yield_length_le_maxRHS_pow {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
      (t : ParseTree G A) : t.yield.length ≤ (maxRHS G) ^ t.height := by
    cases t with
    | node hrule ch =>
        rename_i rhs
        have hlen : rhs.length ≤ maxRHS G := rhs_length_le_maxRHS hrule
        have hch := forest_yield_length_le_maxRHS_pow ch
        simp only [ParseTree.yield, ParseTree.height, Nat.pow_succ]
        calc ch.yield.length ≤ rhs.length * (maxRHS G) ^ ch.height := hch
          _ ≤ maxRHS G * (maxRHS G) ^ ch.height := Nat.mul_le_mul_right _ hlen
          _ = (maxRHS G) ^ ch.height * maxRHS G := Nat.mul_comm _ _

  /-- Forest analogue of `yield_length_le_maxRHS_pow`: `f.yield.length ≤ rhs.length * (maxRHS G) ^ f.height`. -/
  theorem forest_yield_length_le_maxRHS_pow {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} (f : ParseForest G rhs) :
      f.yield.length ≤ rhs.length * (maxRHS G) ^ f.height := by
    cases f with
    | nil => simp [ParseForest.yield]
    | consTerm tl =>
        have htl := forest_yield_length_le_maxRHS_pow tl
        have hpow : 1 ≤ (maxRHS G) ^ tl.height :=
          Nat.one_le_pow _ _ (by have := two_le_maxRHS G; omega)
        simp only [ParseForest.yield, ParseForest.height, List.length_cons, Nat.succ_mul]
        omega
    | consNonterm hd tl =>
        rename_i B rest
        have hhd := yield_length_le_maxRHS_pow hd
        have htl := forest_yield_length_le_maxRHS_pow tl
        have hpos : 0 < maxRHS G := by have := two_le_maxRHS G; omega
        have hhdPow : (maxRHS G) ^ hd.height ≤ (maxRHS G) ^ max hd.height tl.height :=
          Nat.pow_le_pow_right hpos (le_max_left _ _)
        have htlPow : (maxRHS G) ^ tl.height ≤ (maxRHS G) ^ max hd.height tl.height :=
          Nat.pow_le_pow_right hpos (le_max_right _ _)
        have htlMul : rest.length * (maxRHS G) ^ tl.height ≤
            rest.length * (maxRHS G) ^ max hd.height tl.height :=
          Nat.mul_le_mul_left rest.length htlPow
        simp only [ParseForest.yield, ParseForest.height, List.length_append, List.length_cons,
          Nat.succ_mul]
        omega
end

/-- **Bar-Hillel / CFL Pumping Lemma (`parikh66_cfl_pumping_lemma`):** for every context-free
grammar `G` with finite nonterminals `V`, taking `P = (maxRHS G) ^ (Fintype.card V + 1)`, every
word `w ∈ cfgLanguage G` of length `> P` splits as `w = u ++ v ++ x ++ y ++ z` with
`(v ++ x ++ y).length ≤ P`, `0 < (v ++ y).length`, and all pumped words
`u ++ v^i ++ x ++ y^i ++ z` in `cfgLanguage G`. -/
theorem parikh66_cfl_pumping_lemma {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) :
    let P := (maxRHS G) ^ (Fintype.card V + 1)
    ∀ w ∈ cfgLanguage G, P < w.length →
      ∃ u v x y z : List (Fin k),
        w = u ++ v ++ x ++ y ++ z ∧
        (v ++ x ++ y).length ≤ P ∧
        0 < (v ++ y).length ∧
        ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ x ++
          (List.replicate i y).flatten ++ z ∈ cfgLanguage G := by
  classical
  intro P w hw hlen
  -- Choose a minimum-size parse tree `t` for `w`.
  have hexSz : ∃ sz : ℕ, ∃ t : ParseTree G G.start, t.yield = w ∧ t.size = sz := by
    rcases hw with ⟨t, ht⟩
    exact ⟨t.size, t, ht, rfl⟩
  let minSz := Nat.find hexSz
  rcases Nat.find_spec hexSz with ⟨t, htyield, htsz⟩
  have hmin : ∀ t' : ParseTree G G.start, t'.yield = w → minSz ≤ t'.size :=
    fun t' ht' => Nat.find_min' hexSz ⟨t', ht', rfl⟩
  have hhtGt : Fintype.card V + 1 < t.height := by
    by_contra hle
    push Not at hle
    have hpow : t.yield.length ≤ (maxRHS G) ^ (Fintype.card V + 1) :=
      le_trans (yield_length_le_maxRHS_pow t)
        (Nat.pow_le_pow_right (by have := two_le_maxRHS G; omega) hle)
    rw [htyield] at hpow
    exact absurd hpow (not_le.mpr hlen)
  let d : ℕ := t.height - (Fintype.card V + 1)
  have hdlt : d < t.height := by omega
  rcases treeDescendDeepest d t hdlt with ⟨A, cOuter, sub, hplugOuter, _, hsubHt⟩
  have hsubHtEq : sub.height = Fintype.card V + 1 := by omega
  have hsubU : sub.interiorNTs ⊆ Finset.univ := Finset.subset_univ _
  have hsubGtCard : (Finset.univ : Finset V).card < sub.height := by
    rw [Finset.card_univ, hsubHtEq]
    exact Nat.lt_succ_self _
  rcases exists_pump_of_height_gt_card sub hsubU hsubGtCard with ⟨B, cMid, pump, inner, hplugMid⟩
  let cAll : TreeCtx G B G.start := cOuter.comp cMid
  have hplugAll : cAll.plug (pump.ctx.plug inner) = t := by
    rw [TreeCtx.plug_comp, hplugMid, hplugOuter]
  refine ⟨cAll.yieldLeft, pump.ctx.yieldLeft, inner.yield, pump.ctx.yieldRight, cAll.yieldRight,
    ?_, ?_, ?_, ?_⟩
  · rw [← htyield, ← hplugAll, TreeCtx.yield_plug, TreeCtx.yield_plug]
    simp [List.append_assoc]
  · have hsubLen : sub.yield.length ≤ P := by
      have := yield_length_le_maxRHS_pow sub
      rwa [hsubHtEq] at this
    have hsubYield : sub.yield = cMid.yieldLeft ++ (pump.ctx.yieldLeft ++ inner.yield ++
        pump.ctx.yieldRight) ++ cMid.yieldRight := by
      rw [← hplugMid, TreeCtx.yield_plug, TreeCtx.yield_plug]
    have hleSub : (pump.ctx.yieldLeft ++ inner.yield ++ pump.ctx.yieldRight).length ≤
        sub.yield.length := by
      rw [hsubYield]
      simp only [List.length_append]
      omega
    exact le_trans hleSub hsubLen
  · by_contra hzero
    have hnil : pump.ctx.yieldLeft = [] ∧ pump.ctx.yieldRight = [] := by
      simp only [List.length_append] at hzero
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    let tSmall : ParseTree G G.start := cAll.plug inner
    have hsmallYield : tSmall.yield = w := by
      rw [← htyield, ← hplugAll]
      simp only [tSmall, TreeCtx.yield_plug, hnil.1, hnil.2, List.nil_append, List.append_nil]
    have hsmallSz : tSmall.size < minSz := by
      show tSmall.size < Nat.find hexSz
      rw [← htsz, ← hplugAll]
      simp only [tSmall, TreeCtx.size_plug]
      have := pump.nonempty
      omega
    have := hmin tSmall hsmallYield
    omega
  · intro i
    refine ⟨cAll.plug (pump.iterPlug i inner), ?_⟩
    rw [TreeCtx.yield_plug, PumpTree.yield_iterPlug]
    simp [List.append_assoc]

/-- The classic non-context-free language `{ 0^n 1^n 2^n | n ∈ ℕ }` over `Fin 3`. -/
def anbncnLang : Language (Fin 3) :=
  { w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 }

/-- `anbncnLang` has the linear Parikh image `{ (n, n, n) | n ∈ ℕ } = L(0, {(1, 1, 1)})`. -/
theorem anbncn_parikhImage_linear :
    langParikhImage anbncnLang = (⟨0, {fun _ : Fin 3 => 1}⟩ : LinearSet 3).toSet := by
  ext v
  simp only [langParikhImage, LinearSet.toSet, Set.mem_ofPred_eq,
    Finset.sum_singleton, zero_add]
  constructor
  · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
    refine ⟨fun _ => n, ?_⟩
    ext i
    fin_cases i <;> simp [singleVec]
  · rintro ⟨c, rfl⟩
    let n := c (fun _ => 1)
    refine ⟨List.replicate n (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate n 2, ⟨n, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [singleVec, n]

/-- Helper: no contiguous substring of `0^P ++ 1^P ++ 2^P` of length `≤ P` can contain both
`0` and `2`. -/
theorem not_both_zero_and_two_in_short_substring (P : ℕ) {u s z : List (Fin 3)}
    (heq : List.replicate P (0 : Fin 3) ++ List.replicate P 1 ++ List.replicate P 2 = u ++ s ++ z)
    (hlen : s.length ≤ P) :
    (0 : Fin 3) ∉ s ∨ (2 : Fin 3) ∉ s := by
  by_contra hboth
  push Not at hboth
  rcases List.mem_iff_getElem.mp hboth.1 with ⟨i, hi, hsi⟩
  rcases List.mem_iff_getElem.mp hboth.2 with ⟨j, hj, hsj⟩
  let full := List.replicate P (0 : Fin 3) ++ List.replicate P 1 ++ List.replicate P 2
  have hfullLen : full.length = 3 * P := by
    simp only [full, List.length_append, List.length_replicate]; omega
  have hfull0 : ∀ idx (hidx : idx < full.length), full[idx]'hidx = 0 → idx < P := by
    intro idx hidx hval
    by_contra hge
    push Not at hge
    by_cases hlt2 : idx < 2 * P
    · have h1 : full[idx]'hidx = 1 := by
        simp only [full, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      rw [h1] at hval; exact absurd hval (by decide)
    · have h2 : full[idx]'hidx = 2 := by
        simp only [full]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [h2] at hval; exact absurd hval (by decide)
  have hfull2 : ∀ idx (hidx : idx < full.length), full[idx]'hidx = 2 → 2 * P ≤ idx := by
    intro idx hidx hval
    by_contra hlt2
    push Not at hlt2
    by_cases hlt1 : idx < P
    · have h0 : full[idx]'hidx = 0 := by
        simp only [full, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      rw [h0] at hval; exact absurd hval (by decide)
    · have h1 : full[idx]'hidx = 1 := by
        simp only [full, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      rw [h1] at hval; exact absurd hval (by decide)
  have hfullEqLen : full.length = u.length + s.length + z.length := by
    have hl := congr_arg List.length heq
    simp only [full, List.length_append] at hl ⊢
    omega
  have hget : ∀ idx (hidx : idx < s.length),
      full[u.length + idx]'(by omega) = s[idx]'hidx := by
    intro idx hidx
    have heq' : full = u ++ (s ++ z) := by simpa [full, List.append_assoc] using heq
    have h1 : full[u.length + idx]'(by omega) =
        (u ++ (s ++ z))[u.length + idx]'(by simp; omega) := by
      congr 1
    rw [h1, List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hidx]
  have hiLt := hfull0 (u.length + i) _ ((hget i hi).trans hsi)
  have hjGe := hfull2 (u.length + j) _ ((hget j hj).trans hsj)
  omega

/-- `{ a^n b^n c^n | n ∈ ℕ }` is not context-free (via Bar-Hillel pumping contradiction). -/
theorem anbncn_not_cfl :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 3 V),
        cfgLanguage G = anbncnLang := by
  rintro ⟨V, _, _, G, hEq⟩
  let P := (maxRHS G) ^ (Fintype.card V + 1)
  have hPpos : 0 < P := Nat.pow_pos (by have := two_le_maxRHS G; omega)
  let w : List (Fin 3) := List.replicate P 0 ++ List.replicate P 1 ++ List.replicate P 2
  have hwMem : w ∈ cfgLanguage G := by rw [hEq]; exact ⟨P, rfl⟩
  have hwLen : P < w.length := by
    simp only [w, List.length_append, List.length_replicate]; omega
  rcases parikh66_cfl_pumping_lemma G w hwMem hwLen with ⟨u, v, x, y, z, hwEq, hlen, hvyPos, hpump⟩
  have h0Mem := hpump 0
  rw [hEq] at h0Mem
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at h0Mem
  rcases h0Mem with ⟨n, hn⟩
  have hsub : w = u ++ (v ++ x ++ y) ++ z := by simpa [List.append_assoc] using hwEq
  have hnotBoth := not_both_zero_and_two_in_short_substring P hsub hlen
  have hparW : parikhVec w = fun _ => P := by
    ext a; fin_cases a <;> simp [w, singleVec]
  have hpar0 : parikhVec (u ++ x ++ z) = fun _ => n := by
    rw [hn]; ext a; fin_cases a <;> simp [singleVec]
  have hparAdd : parikhVec w = parikhVec (u ++ x ++ z) + parikhVec (v ++ y) := by
    rw [hwEq]
    simp only [parikhVec_append]
    abel
  have hvySum : ∑ a : Fin 3, parikhVec (v ++ y) a = (v ++ y).length := parikhVec_sum_eq_length _
  have h0eq : P = n + parikhVec (v ++ y) 0 := by
    have := congr_fun hparAdd 0
    rw [hparW, Pi.add_apply, hpar0] at this
    exact this
  have h1eq : P = n + parikhVec (v ++ y) 1 := by
    have := congr_fun hparAdd 1
    rw [hparW, Pi.add_apply, hpar0] at this
    exact this
  have h2eq : P = n + parikhVec (v ++ y) 2 := by
    have := congr_fun hparAdd 2
    rw [hparW, Pi.add_apply, hpar0] at this
    exact this
  have hvyExpand : parikhVec (v ++ y) 0 + parikhVec (v ++ y) 1 + parikhVec (v ++ y) 2 =
      (v ++ y).length := by
    rw [← hvySum]
    change _ = ((List.finRange 3).map (fun a => parikhVec (v ++ y) a)).sum
    simp [List.finRange, add_assoc]
  rcases hnotBoth with hno0 | hno2
  · have hvy0 : parikhVec (v ++ y) 0 = 0 := by
      rw [parikhVec_eq_count]
      apply List.count_eq_zero.mpr
      intro hmem
      apply hno0
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    omega
  · have hvy2 : parikhVec (v ++ y) 2 = 0 := by
      rw [parikhVec_eq_count]
      apply List.count_eq_zero.mpr
      intro hmem
      apply hno2
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    omega

/-- **Sharpness Contrast 2:** `{ a^n b^n c^n }` has a linear (hence semilinear) Parikh image,
yet is not context-free, proving that semilinearity is necessary but not sufficient for
context-freeness. -/
theorem anbncn_linear_parikh_not_cfl :
    IsSemilinear (langParikhImage anbncnLang) ∧
    langParikhImage anbncnLang = (⟨0, {fun _ : Fin 3 => 1}⟩ : LinearSet 3).toSet ∧
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 3 V),
        cfgLanguage G = anbncnLang :=
  ⟨⟨{⟨0, {fun _ : Fin 3 => 1}⟩}, by
      rw [anbncn_parikhImage_linear]; ext v; simp [SemilinearSet.toSet]⟩,
   anbncn_parikhImage_linear,
   anbncn_not_cfl⟩

/-- **Flagship Theorem 4 (Combined Non-CFL Separations & Sharpness Contrasts):** bundles the
non-context-freeness of `{ a^{n²} }` and `{ a^{2^n} }` with both sharpness contrasts. -/
theorem parikh66_non_cfl_separations :
    (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = squaresLang) ∧
    (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = powersOfTwoLang) ∧
    (¬ Language.IsRegular anbnLang ∧
      langParikhImage anbnLang = langParikhImage abStarDFA.accepts) ∧
    (IsSemilinear (langParikhImage anbncnLang) ∧
      ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 3 V),
          cfgLanguage G = anbncnLang) :=
  ⟨squares_not_cfl, powers_of_two_not_cfl,
   ⟨anbnLang_not_regular, by rw [anbnLang_parikhImage, abStarDFA_parikhImage]⟩,
   ⟨anbncn_linear_parikh_not_cfl.1, anbncn_not_cfl⟩⟩

/-! ### Concrete Kernel-Checked Witnesses: Dyck-1, `{ a^n b^n }`, and Unary `a^{2n+3}` -/

/-- Explicit Dyck-1 balanced-parentheses grammar `S → 0 S 1 S | ε` over `Fin 2`. -/
def dyck1CFG : ParikhCFG 2 Unit where
  start := ()
  prods :=
    [ ⟨(), [.term 0, .nonterm (), .term 1, .nonterm ()]⟩,
      ⟨(), []⟩ ]

/-- Empty Dyck-1 parse tree (`ε`). -/
def dyck1EmptyTree : ParseTree dyck1CFG () :=
  .node (by simp [dyck1CFG]) .nil

/-- Concrete Dyck-1 parse tree yielding `()()` = `[0, 1, 0, 1]`. -/
def dyck1WitnessParallel : ParseTree dyck1CFG () :=
  .node (A := ()) (by simp [dyck1CFG])
    (.consTerm (a := 0) (.consNonterm dyck1EmptyTree
      (.consTerm (a := 1) (.consNonterm
        (.node (A := ()) (by simp [dyck1CFG])
          (.consTerm (a := 0) (.consNonterm dyck1EmptyTree
            (.consTerm (a := 1) (.consNonterm dyck1EmptyTree .nil))))) .nil))))

/-- Concrete Dyck-1 parse tree yielding `(())` = `[0, 0, 1, 1]`. -/
def dyck1WitnessNested : ParseTree dyck1CFG () :=
  .node (A := ()) (by simp [dyck1CFG])
    (.consTerm (a := 0) (.consNonterm
      (.node (A := ()) (by simp [dyck1CFG])
        (.consTerm (a := 0) (.consNonterm dyck1EmptyTree
          (.consTerm (a := 1) (.consNonterm dyck1EmptyTree .nil)))))
      (.consTerm (a := 1) (.consNonterm dyck1EmptyTree .nil))))

/-- Family of Dyck-1 parse trees realizing `(01)^n` for every `n : ℕ`. -/
def dyck1ChainTree : ℕ → ParseTree dyck1CFG ()
  | 0 => dyck1EmptyTree
  | n + 1 =>
      .node (by simp [dyck1CFG])
        (.consTerm (a := 0) (.consNonterm dyck1EmptyTree
          (.consTerm (a := 1) (.consNonterm (dyck1ChainTree n) .nil))))

/-- Kernel-checked concrete Dyck-1 witnesses: both `[0, 1, 0, 1]` and `[0, 0, 1, 1]` belong to
`cfgLanguage dyck1CFG`. -/
theorem dyck1_concrete_witnesses :
    [(0 : Fin 2), 1, 0, 1] ∈ cfgLanguage dyck1CFG ∧
    [(0 : Fin 2), 0, 1, 1] ∈ cfgLanguage dyck1CFG :=
  ⟨⟨dyck1WitnessParallel, rfl⟩, ⟨dyck1WitnessNested, rfl⟩⟩

/-- Every Dyck-1 parse tree has equal counts of `0` and `1`, and conversely every balanced vector
`(n, n)` is realized by `dyck1ChainTree n`. -/
theorem dyck1_parikhImage :
    parikhImage dyck1CFG = { v : ParikhVec 2 | v 0 = v 1 } := by
  ext v
  rw [mem_parikhImage_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hrec : ∀ (sz : ℕ) (u : ParseTree dyck1CFG ()), u.size ≤ sz →
        parikhVec u.yield 0 = parikhVec u.yield 1 := by
      intro sz
      induction sz with
      | zero => intro u hsz; have := u.size_pos; omega
      | succ sz ih =>
          intro u hsz
          cases u with
          | node hrule ch =>
              simp only [dyck1CFG, List.mem_cons, List.not_mem_nil, or_false,
                CFGProd.mk.injEq, true_and] at hrule
              rcases hrule with rfl | rfl
              · cases ch with
                | consTerm ch1 =>
                    cases ch1 with
                    | consNonterm t₁ ch2 =>
                        cases ch2 with
                        | consTerm ch3 =>
                            cases ch3 with
                            | consNonterm t₂ ch4 =>
                                cases ch4 with
                                | nil =>
                                    simp only [ParseTree.size, ParseForest.size] at hsz
                                    have h1 := ih t₁ (by omega)
                                    have h2 := ih t₂ (by omega)
                                    simp [ParseTree.yield, ParseForest.yield, singleVec]
                                    omega
              · cases ch with
                | nil => simp [ParseTree.yield, ParseForest.yield]
    exact hrec t.size t (le_refl _)
  · intro hv
    refine ⟨dyck1ChainTree (v 0), ?_⟩
    have hchain : ∀ n : ℕ, parikhVec (dyck1ChainTree n).yield = fun _ => n := by
      intro n
      induction n with
      | zero =>
          ext i; simp [dyck1ChainTree, dyck1EmptyTree, ParseTree.yield, ParseForest.yield]
      | succ n ih =>
          ext i
          simp only [dyck1ChainTree, dyck1EmptyTree, ParseTree.yield, ParseForest.yield,
            List.nil_append, List.append_nil, parikhVec_cons, Pi.add_apply, ih]
          fin_cases i <;> simp [singleVec] <;> omega
    rw [hchain]
    ext i
    fin_cases i
    · rfl
    · exact hv

/-- Explicit unary CFG `S → 0 0 S | 0 0 0` generating `{ 0^{2n+3} | n ∈ ℕ }`. -/
def unary2n3CFG : ParikhCFG 1 Unit where
  start := ()
  prods :=
    [ ⟨(), [.term 0, .term 0, .nonterm ()]⟩,
      ⟨(), [.term 0, .term 0, .term 0]⟩ ]

/-- Explicit unary DFA recognizing `{ 0^{2n+3} | n ∈ ℕ }` (from `arithProgDFA ⟨3, 2⟩`). -/
def unary2n3DFA : DFA (Fin 1) (Fin 7) :=
  arithProgDFA ⟨3, 2⟩

/-- Explicit parse tree for `0^{2n+3}` in `unary2n3CFG`. -/
def unary2n3ParseTree : ℕ → ParseTree unary2n3CFG ()
  | 0 =>
      .node (by simp [unary2n3CFG])
        (.consTerm (a := 0) (.consTerm (a := 0) (.consTerm (a := 0) .nil)))
  | n + 1 =>
      .node (by simp [unary2n3CFG])
        (.consTerm (a := 0) (.consTerm (a := 0) (.consNonterm (unary2n3ParseTree n) .nil)))

/-- The yield of `unary2n3ParseTree n` is `0^{2n+3}`. -/
theorem unary2n3ParseTree_yield (n : ℕ) :
    (unary2n3ParseTree n).yield = List.replicate (3 + 2 * n) (0 : Fin 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [unary2n3ParseTree, ParseTree.yield, ParseForest.yield, List.append_nil, ih]
      have hlen : 3 + 2 * (n + 1) = (3 + 2 * n) + 2 := by omega
      rw [hlen, List.replicate_succ, List.replicate_succ]

/-- Exact language equality for the concrete unary witness: `unary2n3CFG` and `unary2n3DFA`
accept the exact same unary language `{ 0^{3 + 2n} | n ∈ ℕ }`. -/
theorem unary2n3_cfg_eq_dfa :
    cfgLanguage unary2n3CFG = unary2n3DFA.accepts ∧
    unary2n3DFA.accepts = { w : List (Fin 1) | ∃ n : ℕ, w = List.replicate (3 + 2 * n) 0 } := by
  have hdfa : unary2n3DFA.accepts = { w : List (Fin 1) | ∃ n : ℕ, w = List.replicate (3 + 2 * n) 0 } := by
    ext w
    rw [unary2n3DFA, arithProgDFA_accepts]
    simp only [ArithProg.toSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hu := unary_eq_replicate_parikhVec w
      have hsum : parikhVec w 0 = w.length := by simpa using parikhVec_sum_eq_length w
      rw [hu, hsum, hn]
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp⟩
  refine ⟨?_, hdfa⟩
  rw [hdfa]
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hrec : ∀ (sz : ℕ) (u : ParseTree unary2n3CFG ()), u.size ≤ sz →
        ∃ n : ℕ, u.yield = List.replicate (3 + 2 * n) 0 := by
      intro sz
      induction sz with
      | zero => intro u hsz; have := u.size_pos; omega
      | succ sz ih =>
          intro u hsz
          cases u with
          | node hrule ch =>
              simp only [unary2n3CFG, List.mem_cons, List.not_mem_nil, or_false,
                CFGProd.mk.injEq, true_and] at hrule
              rcases hrule with rfl | rfl
              · cases ch with
                | consTerm ch1 =>
                    cases ch1 with
                    | consTerm ch2 =>
                        cases ch2 with
                        | consNonterm sub ch3 =>
                            cases ch3 with
                            | nil =>
                                simp only [ParseTree.size, ParseForest.size] at hsz
                                rcases ih sub (by omega) with ⟨n, hn⟩
                                refine ⟨n + 1, ?_⟩
                                simp only [ParseTree.yield, ParseForest.yield, List.append_nil, hn]
                                have hlen : 3 + 2 * (n + 1) = (3 + 2 * n) + 2 := by omega
                                rw [hlen, List.replicate_succ, List.replicate_succ]
              · cases ch with
                | consTerm ch1 =>
                    cases ch1 with
                    | consTerm ch2 =>
                        cases ch2 with
                        | consTerm ch3 =>
                            cases ch3 with
                            | nil => exact ⟨0, rfl⟩
    exact hrec t.size t (le_refl _)
  · rintro ⟨n, rfl⟩
    exact ⟨unary2n3ParseTree n, unary2n3ParseTree_yield n⟩

end PNP.Parikh66ParikhTheorem
