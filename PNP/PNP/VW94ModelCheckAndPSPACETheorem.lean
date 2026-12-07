/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import PNP.VW94BuchiTranslationCore
import PNP.VW94LTLAndTableauCore

/-!
# Vardi–Wolper (`1994`) Model Checking Decidability, `O(|φ|)`-Bit `PSPACE` Lasso Bound, and Sharpness

This module establishes Flagship Theorems 2 and 3 of Moshe Y. Vardi and Pierre Wolper,
*"Reasoning about infinite computations"* (*Information and Computation* 115(1):1–37, November
1994, `doi:10.1006/inco.1994.1092`), together with Pierre Wolper's (`1983`) non-expressibility
theorem for `EVEN_p` and stuttering invariance for `X`-free `LTL`.

## Main Results

1. **Constructive `NBW` Lasso & Emptiness Decider (`decideNBWNonempty`):**
   - Exact equivalence `nbw_nonempty_iff_bounded_lasso`: an `NBW` language is nonempty iff it
     contains an ultimately periodic lasso `u · v^ω` with `|u| ≤ |Q|` and `1 ≤ |v| ≤ |Q|`.
   - Executable early-stopping graph reachability decider `decideNBWNonempty` proved sound and
     complete (`decideNBWNonempty_iff`).
2. **Flagship Theorem 2 (Automata-Theoretic Model Checking, Satisfiability, & `O(|φ|)`-Bit Space):**
   - Constructive Kripke structure product automaton `kripkeProductNBW M A` with exact intersection
     `(kripkeProductNBW M A).lang = M.traces ∩ A.lang`.
   - Executable model checker `kripkeModelCheck M φ` and satisfiability decider `decideLTLSat φ`
     proved exact (`vw94_model_checking_decidable`, `vw94_ltl_sat_decidable`).
   - Explicit injective bit-encodings `encodeLTLNBWState` (`≤ 2 · |φ| + 1` bits) and on-the-fly
     nondeterministic lasso configuration graph `OnTheFlyLassoCfg φ` (`≤ 4 · |φ| + 4` bits,
     cardinality `≤ 2^(4 · |φ| + 4)`), proving `vw94_ltl_sat_pspace_space_bound`.
3. **Flagship Theorem 3 (Sharpness — Wolper's `EVEN_p`, Stuttering Invariance, & Kernel Witnesses):**
   - 2-state `NBW` `evenPNBW p` recognizing `evenP p` (`evenPNBW_lang_eq`).
   - Full-`LTL` non-expressibility (`wolper83_evenP_not_ltl`): no `LTL` formula (even with
     arbitrary `X` and `U` nesting) defines `evenP p`.
   - Exact stuttering invariance for `X`-free `LTL` (`xFree_stutter_invariant`), yielding the strict
     expressiveness chain `LTL \ {X} ⊊ LTL ⊊ NBW` (`vw94_flagship_expressiveness_sharpness`).
   - Kernel-verified `decide` witnesses on `G (p → F q)`, `p U q`, unsatisfiable `G p ∧ F (¬p)`,
     and a concrete 2-state Kripke model.
-/

namespace PNP.VW94ModelCheckAndPSPACETheorem

open PNP.VW94LTLAndTableauCore PNP.VW94BuchiTranslationCore

/-! ## Section 1: Finite Paths, Ultimately Periodic Lassos, and `decideNBWNonempty` -/

section LassoAndEmptiness

/-- Finite labeled path `q →^w q'` in an `NBW`. -/
def nbwHasPath {α Q : Type} (A : NBW α Q) : Q → List α → Q → Prop
  | q, [], q' => q = q'
  | q, a :: w, q' => ∃ q₁, A.step q a q₁ = true ∧ nbwHasPath A q₁ w q'

/-- Concatenation of two finite labeled paths in an `NBW`. -/
theorem nbwHasPath_append {α Q : Type} {A : NBW α Q} {q₁ q₂ q₃ : Q} {u v : List α}
    (hu : nbwHasPath A q₁ u q₂) (hv : nbwHasPath A q₂ v q₃) : nbwHasPath A q₁ (u ++ v) q₃ := by
  induction u generalizing q₁ with
  | nil =>
    cases hu
    exact hv
  | cons a u ih =>
    rcases hu with ⟨qm, hstep, hrest⟩
    exact ⟨qm, hstep, ih hrest⟩

/-- A finite labeled path yields an indexed state sequence witnessing every transition. -/
theorem nbwHasPath_exists_seq {α Q : Type} {A : NBW α Q} {q q' : Q} {w : List α}
    (h : nbwHasPath A q w q') :
    ∃ f : ℕ → Q, f 0 = q ∧ f w.length = q' ∧
      ∀ i (hi : i < w.length), A.step (f i) (w[i]'hi) (f (i + 1)) = true := by
  induction w generalizing q with
  | nil =>
    cases h
    exact ⟨fun _ => q', rfl, rfl, fun _ hi => by cases hi⟩
  | cons a w ih =>
    rcases h with ⟨q₁, hstep, hrest⟩
    obtain ⟨f₁, hf₁0, hf₁end, hf₁step⟩ := ih hrest
    refine ⟨fun i => match i with | 0 => q | n + 1 => f₁ n, rfl, hf₁end, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [hf₁0] using hstep
    | succ n => exact hf₁step n (Nat.lt_of_succ_lt_succ hi)

/-- Extracting a `nbwHasPath` from a state sequence over a slice `[a, a + k]` of an infinite run. -/
theorem nbwHasPath_of_seq {α Q : Type} {A : NBW α Q} {π : ℕ → α} {ρ : ℕ → Q}
    (hstep : ∀ n, A.step (ρ n) (π n) (ρ (n + 1)) = true) (a : ℕ) :
    ∀ k : ℕ, ∃ w : List α, w.length = k ∧ nbwHasPath A (ρ a) w (ρ (a + k)) := by
  intro k
  induction k generalizing a with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨w, hlen, hpath⟩ := ih (a + 1)
    refine ⟨π a :: w, by simp [hlen], ρ (a + 1), hstep a, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpath

/-- Constructing a `nbwHasPath` from an explicit state function over a prefix of a list. -/
theorem nbwHasPath_take_of_seq {α Q : Type} {A : NBW α Q} {w : List α} {f : ℕ → Q}
    (hstep : ∀ i (hi : i < w.length), A.step (f i) (w[i]'hi) (f (i + 1)) = true) :
    ∀ k ≤ w.length, nbwHasPath A (f 0) (w.take k) (f k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hlt : k < w.length := Nat.lt_of_succ_le hle
    have hprev := ih (Nat.le_of_lt hlt)
    rw [List.take_succ_eq_append_getElem hlt]
    exact nbwHasPath_append hprev ⟨f (k + 1), hstep k hlt, rfl⟩

/-- Constructing a `nbwHasPath` from an explicit state function over a suffix of a list. -/
theorem nbwHasPath_drop_of_seq {α Q : Type} {A : NBW α Q} {w : List α} {f : ℕ → Q}
    (hstep : ∀ i (hi : i < w.length), A.step (f i) (w[i]'hi) (f (i + 1)) = true) :
    ∀ j ≤ w.length, nbwHasPath A (f j) (w.drop j) (f w.length) := by
  have haux : ∀ d j, j + d = w.length → nbwHasPath A (f j) (w.drop j) (f w.length) := by
    intro d
    induction d with
    | zero =>
      intro j heq
      have hjw : j = w.length := by omega
      subst hjw
      simp [nbwHasPath]
    | succ d ih =>
      intro j heq
      have hlt : j < w.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      exact ⟨f (j + 1), hstep j hlt, ih (j + 1) (by omega)⟩
  intro j hj
  exact haux (w.length - j) j (Nat.add_sub_of_le hj)

/-- Ultimately periodic lasso `ω`-word `u · v^ω` for `v ≠ []`. -/
def lassoWord {α : Type} (u v : List α) (hv : v ≠ []) : ℕ → α :=
  fun n =>
    if h : n < u.length then
      u[n]'h
    else
      v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hv))

/-- Any accepting lasso `(q₀ →^u q, q →^v q)` with `q₀ ∈ init` and `q ∈ acc` witnesses
`lassoWord u v hv ∈ A.lang`. -/
theorem nbw_lang_of_lasso {α Q : Type} (A : NBW α Q) {q₀ q : Q} {u v : List α} (hv : v ≠ [])
    (hinit : A.init q₀ = true) (hu : nbwHasPath A q₀ u q)
    (hacc : A.acc q = true) (hvpath : nbwHasPath A q v q) :
    lassoWord u v hv ∈ A.lang := by
  obtain ⟨fu, hfu0, hfuend, hfustep⟩ := nbwHasPath_exists_seq hu
  obtain ⟨fv, hfv0, hfvend, hfvstep⟩ := nbwHasPath_exists_seq hvpath
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  let ρ : ℕ → Q := fun n =>
    if n < u.length then fu n else fv ((n - u.length) % v.length)
  refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [ρ]
    by_cases hu0 : 0 < u.length
    · simp [hu0, hfu0, hinit]
    · have hul : u.length = 0 := by omega
      have hqq : q₀ = q := by rw [← hfu0, ← hfuend, hul]
      simp [hu0, hfv0, ← hqq, hinit]
  · intro n
    dsimp only [ρ, lassoWord]
    by_cases hn : n < u.length
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      by_cases hns : n + 1 < u.length
      · simp only [hns, ↓reduceIte]
        exact hfustep n hn
      · have hne : n + 1 = u.length := by omega
        have hstepn : A.step (fu n) (u[n]'hn) q = true := by
          have hs := hfustep n hn
          rwa [hne, hfuend] at hs
        simp only [hne, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_mod, hfv0]
        exact hstepn
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      have hns : ¬ (n + 1 < u.length) := by omega
      simp only [hns, ↓reduceIte]
      set r := (n - u.length) % v.length with hr_def
      have hrlt : r < v.length := Nat.mod_lt _ hvpos
      have hsub : n + 1 - u.length = (n - u.length) + 1 := by omega
      rw [hsub]
      by_cases hrnext : r + 1 < v.length
      · have hmod : ((n - u.length) + 1) % v.length = r + 1 := by
          rw [Nat.add_mod, ← hr_def, Nat.mod_eq_of_lt (by omega : 1 < v.length),
            Nat.mod_eq_of_lt hrnext]
        rw [hmod]
        exact hfvstep r hrlt
      · have hreq : r + 1 = v.length := by omega
        have hmod : ((n - u.length) + 1) % v.length = 0 := by
          rw [Nat.add_mod, ← hr_def]
          by_cases hv1 : v.length = 1
          · rw [hv1]; simp [Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < v.length), hreq, Nat.mod_self]
        have hstepr : A.step (fv r) (v[r]'hrlt) q = true := by
          have hs := hfvstep r hrlt
          rwa [hreq, hfvend] at hs
        rw [hmod, hfv0]
        exact hstepr
  · intro N
    have hmul : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
    refine ⟨u.length + N * v.length, by omega, ?_⟩
    dsimp only [ρ]
    have hge : ¬ (u.length + N * v.length < u.length) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hfv0, hacc]

/-- Pigeonhole path shortening: any path in a finite `NBW` shortens to length `< |Q|`. -/
theorem nbw_shorten_path {α Q : Type} [Fintype Q] (A : NBW α Q) :
    ∀ n (q q' : Q) (u : List α), u.length = n → nbwHasPath A q u q' →
      ∃ u' : List α, u'.length < Fintype.card Q ∧ nbwHasPath A q u' q' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q q' u hlen hpath
    by_cases hlt : n < Fintype.card Q
    · exact ⟨u, by omega, hpath⟩
    · obtain ⟨f, hf0, hfend, hfstep⟩ := nbwHasPath_exists_seq hpath
      have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hne, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => f k.1) hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b ≤ u.length ∧ f a = f b := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hltij | hgtij
        · exact ⟨i.1, j.1, hltij, by omega, hfeq⟩
        · exact ⟨j.1, i.1, hgtij, by omega, hfeq.symm⟩
      obtain ⟨a, b, hab, hble, hfab⟩ := hpair
      have htake : nbwHasPath A (f 0) (u.take a) (f a) :=
        nbwHasPath_take_of_seq hfstep a (by omega)
      have hdrop : nbwHasPath A (f b) (u.drop b) (f u.length) :=
        nbwHasPath_drop_of_seq hfstep b hble
      rw [hf0] at htake
      rw [← hfab, hfend] at hdrop
      have hshort : nbwHasPath A q (u.take a ++ u.drop b) q' := nbwHasPath_append htake hdrop
      have hshort_len : (u.take a ++ u.drop b).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      exact ih (u.take a ++ u.drop b).length hshort_len q q' (u.take a ++ u.drop b) rfl hshort

/-- Pigeonhole shortening for nonempty paths: length `1 ≤ |v'| ≤ |Q|`. -/
theorem nbw_shorten_pos_path {α Q : Type} [Fintype Q] (A : NBW α Q) {q q' : Q} {v : List α}
    (hv : v ≠ []) (hpath : nbwHasPath A q v q') :
    ∃ v' : List α, v' ≠ [] ∧ v'.length ≤ Fintype.card Q ∧ nbwHasPath A q v' q' := by
  cases v with
  | nil => exact absurd rfl hv
  | cons a w =>
    rcases hpath with ⟨q₁, hstep, hrest⟩
    obtain ⟨w', hwlen, hwpath⟩ := nbw_shorten_path A w.length q₁ q' w rfl hrest
    exact ⟨a :: w', List.cons_ne_nil _ _, by simp; omega, ⟨q₁, hstep, hwpath⟩⟩

/-- Every accepting run of a finite `NBW` repeats some accepting state at two indices `i < j`. -/
theorem nbw_accepting_run_repeat {α Q : Type} [Fintype Q] (A : NBW α Q) {π : ℕ → α} {ρ : ℕ → Q}
    (hacc : A.IsAcceptingRun π ρ) :
    ∃ i j : ℕ, i < j ∧ A.acc (ρ i) = true ∧ ρ i = ρ j := by
  classical
  let nextAcc : ℕ → ℕ := fun m => Nat.find (hacc.2 m)
  have hnext_ge : ∀ m, m ≤ nextAcc m := fun m => (Nat.find_spec (hacc.2 m)).1
  have hnext_acc : ∀ m, A.acc (ρ (nextAcc m)) = true := fun m => (Nat.find_spec (hacc.2 m)).2
  let visit : ℕ → ℕ := Nat.rec (nextAcc 0) (fun _ prev => nextAcc (prev + 1))
  have hvisit_acc : ∀ k, A.acc (ρ (visit k)) = true := by
    intro k
    cases k with
    | zero => exact hnext_acc 0
    | succ k => exact hnext_acc (visit k + 1)
  have hvisit_strict : ∀ a b, a < b → visit a < visit b := by
    intro a b hab
    induction hab with
    | refl =>
      have := hnext_ge (visit a + 1)
      show visit a < nextAcc (visit a + 1)
      omega
    | step _ ih =>
      rename_i m _
      have := hnext_ge (visit m + 1)
      show visit a < nextAcc (visit m + 1)
      omega
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨a, b, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card Q + 1) => ρ (visit k.1)) hcard
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨visit a.1, visit b.1, hvisit_strict a.1 b.1 hlt, hvisit_acc a.1, heq⟩
  · exact ⟨visit b.1, visit a.1, hvisit_strict b.1 a.1 hgt, hvisit_acc b.1, heq.symm⟩

/-- **NBW Nonemptiness ↔ Bounded Accepting Lasso (`|u|, |v| ≤ |Q|`):**
A finite `NBW` accepts some infinite word iff it accepts an ultimately periodic lasso `u · v^ω`
with `u.length ≤ |Q|` and `1 ≤ v.length ≤ |Q|`. -/
theorem nbw_nonempty_iff_bounded_lasso {α Q : Type} [Fintype Q] (A : NBW α Q) :
    A.lang.Nonempty ↔
      ∃ (u v : List α) (hv : v ≠ []),
        u.length ≤ Fintype.card Q ∧ v.length ≤ Fintype.card Q ∧
        lassoWord u v hv ∈ A.lang := by
  constructor
  · rintro ⟨π, ρ, hacc⟩
    obtain ⟨i, j, hij, hacci, hrij⟩ := nbw_accepting_run_repeat A hacc
    obtain ⟨u, _, hupath⟩ := nbwHasPath_of_seq hacc.1.2 0 i
    obtain ⟨v, hvlen, hvpath⟩ := nbwHasPath_of_seq hacc.1.2 i (j - i)
    rw [Nat.zero_add] at hupath
    rw [Nat.add_sub_of_le (Nat.le_of_lt hij), ← hrij] at hvpath
    have hvne : v ≠ [] := by
      intro hnil
      rw [hnil] at hvlen
      simp at hvlen
      omega
    obtain ⟨u', hulen, hu'path⟩ := nbw_shorten_path A u.length (ρ 0) (ρ i) u rfl hupath
    obtain ⟨v', hv'ne, hv'len, hv'path⟩ := nbw_shorten_pos_path A hvne hvpath
    exact ⟨u', v', hv'ne, Nat.le_of_lt hulen, hv'len,
      nbw_lang_of_lasso A hv'ne hacc.1.1 hu'path hacci hv'path⟩
  · rintro ⟨u, v, hv, _, _, hmem⟩
    exact ⟨lassoWord u v hv, hmem⟩

/-- Unlabeled directed edge relation induced by an `NBW`. -/
def hasEdge {α Q : Type} [Fintype α] (A : NBW α Q) (q q' : Q) : Bool :=
  decide (∃ a : α, A.step q a q' = true)

/-- Exact `k`-step directed path predicate for a Boolean edge relation. -/
def EdgePath {Q : Type} (edge : Q → Q → Bool) : ℕ → Q → Q → Prop
  | 0, q, q' => q = q'
  | k + 1, q, q' => ∃ q₁, edge q q₁ = true ∧ EdgePath edge k q₁ q'

/-- Concatenation of unlabeled edge paths. -/
theorem EdgePath.trans {Q : Type} {edge : Q → Q → Bool} {m n : ℕ} {q₁ q₂ q₃ : Q}
    (h1 : EdgePath edge m q₁ q₂) (h2 : EdgePath edge n q₂ q₃) :
    EdgePath edge (m + n) q₁ q₃ := by
  induction m generalizing q₁ with
  | zero =>
    cases h1
    simpa using h2
  | succ m ih =>
    rcases h1 with ⟨qm, he, hrest⟩
    rw [Nat.succ_add]
    exact ⟨qm, he, ih hrest⟩

/-- A `k`-step path in `hasEdge A` corresponds to a `k`-letter `nbwHasPath`. -/
theorem edgePath_hasEdge_iff_hasPath {α Q : Type} [Fintype α] (A : NBW α Q) :
    ∀ (k : ℕ) (q q' : Q),
      EdgePath (hasEdge A) k q q' ↔ ∃ w : List α, w.length = k ∧ nbwHasPath A q w q' := by
  intro k
  induction k with
  | zero =>
    intro q q'
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, hlen, hp⟩
      cases w with
      | nil => exact hp
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro q q'
    constructor
    · rintro ⟨q₁, he, hrest⟩
      simp only [hasEdge, decide_eq_true_eq] at he
      obtain ⟨a, ha⟩ := he
      obtain ⟨w, hlen, hp⟩ := (ih q₁ q').mp hrest
      exact ⟨a :: w, by simp [hlen], q₁, ha, hp⟩
    · rintro ⟨w, hlen, hp⟩
      cases w with
      | nil => simp at hlen
      | cons a w =>
        rcases hp with ⟨q₁, ha, hrest⟩
        refine ⟨q₁, by simp [hasEdge]; exact ⟨a, ha⟩,
          (ih q₁ q').mpr ⟨w, by simpa using hlen, hrest⟩⟩

/-- One-step forward image of a state set under `edge`. -/
def stepFinset {Q : Type} [Fintype Q] (edge : Q → Q → Bool) (S : Finset Q) : Finset Q :=
  Finset.univ.filter (fun q' => decide (∃ q ∈ S, edge q q' = true))

/-- Membership characterization for `stepFinset`. -/
theorem mem_stepFinset {Q : Type} [Fintype Q] (edge : Q → Q → Bool) (S : Finset Q) (q' : Q) :
    q' ∈ stepFinset edge S ↔ ∃ q ∈ S, edge q q' = true := by
  simp [stepFinset]

/-- Early-stopping `n`-step bounded reachability from `S`. -/
def reachLe {Q : Type} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) :
    ℕ → Finset Q → Finset Q
  | 0, S => S
  | n + 1, S =>
    let S' := S ∪ stepFinset edge S
    if S' = S then S else reachLe edge n S'

/-- Any state in `reachLe edge n S` is reachable from `S` in some finite number of steps. -/
theorem mem_reachLe_implies_path {Q : Type} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) :
    ∀ (n : ℕ) (S : Finset Q) (q' : Q),
      q' ∈ reachLe edge n S → ∃ q ∈ S, ∃ k, EdgePath edge k q q' := by
  intro n
  induction n with
  | zero =>
    intro S q' hq
    exact ⟨q', hq, 0, rfl⟩
  | succ n ih =>
    intro S q' hq
    simp only [reachLe] at hq
    split_ifs at hq with hfix
    · exact ⟨q', hq, 0, rfl⟩
    · obtain ⟨qm, hqm, k, hpath⟩ := ih (S ∪ stepFinset edge S) q' hq
      rcases Finset.mem_union.mp hqm with hS | hstep
      · exact ⟨qm, hS, k, hpath⟩
      · obtain ⟨q₀, hq₀, he⟩ := (mem_stepFinset edge S qm).mp hstep
        exact ⟨q₀, hq₀, k + 1, qm, he, hpath⟩

/-- Every state reachable from `S` in `k ≤ n` steps lies in `reachLe edge n S`. -/
theorem path_implies_mem_reachLe {Q : Type} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) :
    ∀ (n : ℕ) (S : Finset Q) (q q' : Q) (k : ℕ),
      q ∈ S → k ≤ n → EdgePath edge k q q' → q' ∈ reachLe edge n S := by
  intro n
  induction n with
  | zero =>
    intro S q q' k hq hk hp
    have hk0 : k = 0 := by omega
    subst hk0
    cases hp
    exact hq
  | succ n ih =>
    intro S q q' k hq hk hp
    simp only [reachLe]
    split_ifs with hfix
    · have hclosed : ∀ m x y, x ∈ S → EdgePath edge m x y → y ∈ S := by
        intro m
        induction m with
        | zero => intro x y hx h0; cases h0; exact hx
        | succ m ihm =>
          rintro x y hx ⟨x₁, he, hrest⟩
          have hx₁ : x₁ ∈ S := by
            rw [← hfix]
            exact Finset.mem_union_right _ ((mem_stepFinset edge S x₁).mpr ⟨x, hx, he⟩)
          exact ihm x₁ y hx₁ hrest
      exact hclosed k q q' hq hp
    · cases k with
      | zero =>
        cases hp
        exact ih (S ∪ stepFinset edge S) q q 0 (Finset.mem_union_left _ hq) (Nat.zero_le n) rfl
      | succ k' =>
        rcases hp with ⟨q₁, he, hrest⟩
        have hq₁ : q₁ ∈ S ∪ stepFinset edge S :=
          Finset.mem_union_right _ ((mem_stepFinset edge S q₁).mpr ⟨q, hq, he⟩)
        exact ih (S ∪ stepFinset edge S) q₁ q' k' hq₁ (Nat.le_of_succ_le_succ hk) hrest

/-- States reachable from `q` in `≥ 1` (and `≤ n + 1`) steps. -/
def reachPlus {Q : Type} [Fintype Q] [DecidableEq Q] (edge : Q → Q → Bool) (n : ℕ) (q : Q) :
    Finset Q :=
  reachLe edge n (stepFinset edge {q})

/-- Constructive executable `NBW` nonemptiness decider via bounded BFS lasso search. -/
def decideNBWNonempty {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : NBW α Q) : Bool :=
  let edge := hasEdge A
  let N := Fintype.card Q
  let initSet := Finset.univ.filter (fun q => A.init q = true)
  let reachable := reachLe edge N initSet
  decide (∃ q ∈ reachable, A.acc q = true ∧ q ∈ reachPlus edge N q)

/-- **Soundness and Completeness of `decideNBWNonempty`:**
`decideNBWNonempty A = true ↔ A.lang.Nonempty`. -/
theorem decideNBWNonempty_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : NBW α Q) :
    decideNBWNonempty A = true ↔ A.lang.Nonempty := by
  simp only [decideNBWNonempty, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hreach, hacc, hcycle⟩
    obtain ⟨q₀, hq₀init, ku, hupath⟩ := mem_reachLe_implies_path (hasEdge A) _ _ _ hreach
    have hinit : A.init q₀ = true := (Finset.mem_filter.mp hq₀init).2
    obtain ⟨q₁, hq₁step, kv, hvrest⟩ := mem_reachLe_implies_path (hasEdge A) _ _ _ hcycle
    obtain ⟨q', hq'eq, he1⟩ := (mem_stepFinset (hasEdge A) {q} q₁).mp hq₁step
    have hqq' : q' = q := Finset.mem_singleton.mp hq'eq
    subst hqq'
    have hvpath_edge : EdgePath (hasEdge A) (kv + 1) q' q' := ⟨q₁, he1, hvrest⟩
    obtain ⟨u, _, hu⟩ := (edgePath_hasEdge_iff_hasPath A ku q₀ q').mp hupath
    obtain ⟨v, hvlen, hv⟩ := (edgePath_hasEdge_iff_hasPath A (kv + 1) q' q').mp hvpath_edge
    have hvne : v ≠ [] := by intro hnil; rw [hnil] at hvlen; simp at hvlen
    exact ⟨lassoWord u v hvne, nbw_lang_of_lasso A hvne hinit hu hacc hv⟩
  · rintro ⟨π, ρ, hacc⟩
    obtain ⟨i, j, hij, hacci, hrij⟩ := nbw_accepting_run_repeat A hacc
    obtain ⟨u, _, hupath⟩ := nbwHasPath_of_seq hacc.1.2 0 i
    obtain ⟨v, hvlen, hvpath⟩ := nbwHasPath_of_seq hacc.1.2 i (j - i)
    rw [Nat.zero_add] at hupath
    rw [Nat.add_sub_of_le (Nat.le_of_lt hij), ← hrij] at hvpath
    have hvne : v ≠ [] := by intro hnil; rw [hnil] at hvlen; simp at hvlen; omega
    obtain ⟨u', hulen, hu'path⟩ := nbw_shorten_path A u.length (ρ 0) (ρ i) u rfl hupath
    obtain ⟨v', hv'ne, hv'len, hv'path⟩ := nbw_shorten_pos_path A hvne hvpath
    have hu_edge : EdgePath (hasEdge A) u'.length (ρ 0) (ρ i) :=
      (edgePath_hasEdge_iff_hasPath A u'.length (ρ 0) (ρ i)).mpr ⟨u', rfl, hu'path⟩
    have hinit_mem : ρ 0 ∈ Finset.univ.filter (fun q => A.init q = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc.1.1⟩
    have hreach : ρ i ∈ reachLe (hasEdge A) (Fintype.card Q)
        (Finset.univ.filter (fun q => A.init q = true)) :=
      path_implies_mem_reachLe (hasEdge A) (Fintype.card Q) _ (ρ 0) (ρ i) u'.length
        hinit_mem (Nat.le_of_lt hulen) hu_edge
    cases hv' : v' with
    | nil => exact absurd hv' hv'ne
    | cons a w =>
      rw [hv'] at hv'path hv'len
      rcases hv'path with ⟨q₁, ha, hwpath⟩
      have hq₁ : q₁ ∈ stepFinset (hasEdge A) {ρ i} :=
        (mem_stepFinset (hasEdge A) {ρ i} q₁).mpr
          ⟨ρ i, Finset.mem_singleton_self _, by simp [hasEdge]; exact ⟨a, ha⟩⟩
      have hw_edge : EdgePath (hasEdge A) w.length q₁ (ρ i) :=
        (edgePath_hasEdge_iff_hasPath A w.length q₁ (ρ i)).mpr ⟨w, rfl, hwpath⟩
      have hcycle : ρ i ∈ reachPlus (hasEdge A) (Fintype.card Q) (ρ i) :=
        path_implies_mem_reachLe (hasEdge A) (Fintype.card Q) _ q₁ (ρ i) w.length
          hq₁ (by simp at hv'len; omega) hw_edge
      exact ⟨ρ i, hreach, hacci, hcycle⟩

end LassoAndEmptiness

/-! ## Section 2: Kripke Structures, Product Automaton, and Model Checking Decidability -/

section KripkeModelChecking

/-- Finite-state Kripke structure over atomic propositions `AP` and state type `S`. -/
structure Kripke (AP S : Type) where
  init : S → Bool
  trans : S → S → Bool
  label : S → Finset AP

/-- An infinite execution path in a Kripke structure `M`. -/
def Kripke.IsPath {AP S : Type} (M : Kripke AP S) (ρ : ℕ → S) : Prop :=
  M.init (ρ 0) = true ∧ ∀ n : ℕ, M.trans (ρ n) (ρ (n + 1)) = true

/-- The infinite trace induced by a state path `ρ` in `M`. -/
def Kripke.traceOf {AP S : Type} (M : Kripke AP S) (ρ : ℕ → S) : Trace AP :=
  fun n => M.label (ρ n)

/-- Set of all infinite computation traces generated by `M`. -/
def Kripke.traces {AP S : Type} (M : Kripke AP S) : Set (Trace AP) :=
  { π | ∃ ρ : ℕ → S, M.IsPath ρ ∧ M.traceOf ρ = π }

/-- Universal Kripke model-checking semantics `M ⊨ φ`: every trace of `M` satisfies `φ`. -/
def Kripke.Models {AP S : Type} (M : Kripke AP S) (φ : LTL AP) : Prop :=
  ∀ π ∈ M.traces, ltlSat π φ

/-- Constructive synchronous product automaton `M × A` over alphabet `Finset AP`. -/
def kripkeProductNBW {AP S Q : Type} [DecidableEq AP] (M : Kripke AP S)
    (A : NBW (Finset AP) Q) : NBW (Finset AP) (S × Q) where
  init := fun p => M.init p.1 && A.init p.2
  step := fun p σ p' => decide (σ = M.label p.1) && M.trans p.1 p'.1 && A.step p.2 σ p'.2
  acc := fun p => A.acc p.2

/-- Exact language intersection: `(M × A).lang = M.traces ∩ A.lang`. -/
theorem kripkeProductNBW_lang_eq {AP S Q : Type} [DecidableEq AP] (M : Kripke AP S)
    (A : NBW (Finset AP) Q) :
    (kripkeProductNBW M A).lang = M.traces ∩ A.lang := by
  ext π
  constructor
  · rintro ⟨ρ, ⟨hinit, hstep⟩, hinf⟩
    simp only [kripkeProductNBW, Bool.and_eq_true, decide_eq_true_eq] at hinit hstep hinf
    refine ⟨⟨fun n => (ρ n).1, ⟨hinit.1, fun n => (hstep n).1.2⟩, ?_⟩,
            ⟨fun n => (ρ n).2, ⟨hinit.2, fun n => (hstep n).2⟩, hinf⟩⟩
    funext n
    exact ((hstep n).1.1).symm
  · rintro ⟨⟨ρM, hMpath, hMtrace⟩, ⟨ρA, hArun, hAinf⟩⟩
    refine ⟨fun n => (ρM n, ρA n), ⟨?_, ?_⟩, hAinf⟩
    · simp [kripkeProductNBW, hMpath.1, hArun.1]
    · intro n
      have hlab : π n = M.label (ρM n) := congrFun hMtrace.symm n
      have hstepA : A.step (ρA n) (M.label (ρM n)) (ρA (n + 1)) = true := by
        rw [← hlab]; exact hArun.2 n
      simp [kripkeProductNBW, hlab, hMpath.2 n, hstepA]

/-- Unit-alphabet projection of `M × A`, avoiding exponential iteration over `Finset AP`. -/
def kripkeProductUnitNBW {AP S Q : Type} (M : Kripke AP S)
    (A : NBW (Finset AP) Q) : NBW Unit (S × Q) where
  init := fun p => M.init p.1 && A.init p.2
  step := fun p _ p' => M.trans p.1 p'.1 && A.step p.2 (M.label p.1) p'.2
  acc := fun p => A.acc p.2

/-- `kripkeProductUnitNBW M A` is nonempty iff `kripkeProductNBW M A` is nonempty. -/
theorem kripkeProductUnitNBW_nonempty_iff {AP S Q : Type} [DecidableEq AP] (M : Kripke AP S)
    (A : NBW (Finset AP) Q) :
    (kripkeProductUnitNBW M A).lang.Nonempty ↔ (kripkeProductNBW M A).lang.Nonempty := by
  constructor
  · rintro ⟨_, ρ, ⟨hinit, hstep⟩, hinf⟩
    refine ⟨fun n => M.label (ρ n).1, ρ, ⟨hinit, ?_⟩, hinf⟩
    intro n
    simp only [kripkeProductUnitNBW, Bool.and_eq_true] at hstep
    simp [kripkeProductNBW, (hstep n).1, (hstep n).2]
  · rintro ⟨π, ρ, ⟨hinit, hstep⟩, hinf⟩
    refine ⟨fun _ => (), ρ, ⟨hinit, ?_⟩, hinf⟩
    intro n
    have hs := hstep n
    simp only [kripkeProductNBW, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [kripkeProductUnitNBW, Bool.and_eq_true]
    exact ⟨hs.1.2, by rw [← hs.1.1]; exact hs.2⟩

/-- Constructive executable automata-theoretic LTL model checker:
`M ⊨ φ` iff `M × ltlToNBW (¬φ)` has empty language. -/
def kripkeModelCheck {AP S : Type} [DecidableEq AP] [Fintype S] [DecidableEq S]
    (M : Kripke AP S) (φ : LTL AP) : Bool :=
  !decideNBWNonempty (kripkeProductUnitNBW M (ltlToNBW (.neg φ)))

/-- **Automata-Theoretic Model Checking Characterization:**
`M ⊨ φ ↔ (M × ltlToNBW (¬φ)).lang = ∅`. -/
theorem kripke_models_iff_product_empty {AP S : Type} [DecidableEq AP]
    (M : Kripke AP S) (φ : LTL AP) :
    M.Models φ ↔ (kripkeProductNBW M (ltlToNBW (.neg φ))).lang = ∅ := by
  rw [kripkeProductNBW_lang_eq, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hmod π ⟨hM, hA⟩
    have hneg : ltlSat π (.neg φ) := (vw94_ltl_to_nbw_equiv (.neg φ) π).mp hA
    exact hneg (hmod π hM)
  · intro hempty π hM
    by_contra hnsat
    have hA : π ∈ (ltlToNBW (.neg φ)).lang := (vw94_ltl_to_nbw_equiv (.neg φ) π).mpr hnsat
    exact hempty π ⟨hM, hA⟩

/-- **Flagship Theorem 2a (Soundness & Completeness of Automata-Theoretic LTL Model Checking):**
`kripkeModelCheck M φ = true ↔ M ⊨ φ` (equivalently `(M × ltlToNBW (¬φ)).lang = ∅`). -/
theorem vw94_model_checking_decidable {AP S : Type} [DecidableEq AP] [Fintype S] [DecidableEq S]
    (M : Kripke AP S) (φ : LTL AP) :
    (kripkeModelCheck M φ = true ↔ M.Models φ) ∧
    (M.Models φ ↔ (kripkeProductNBW M (ltlToNBW (.neg φ))).lang = ∅) := by
  refine ⟨?_, kripke_models_iff_product_empty M φ⟩
  rw [kripke_models_iff_product_empty M φ]
  simp only [kripkeModelCheck, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decideNBWNonempty_iff, kripkeProductUnitNBW_nonempty_iff, Set.not_nonempty_iff_eq_empty]

end KripkeModelChecking

/-! ## Section 3: Executable LTL Satisfiability Decider (`decideLTLSat`) -/

section SatDecider

variable {AP : Type} [DecidableEq AP]

/-- Canonical letter `σ : Finset AP` matching all atomic propositions in an elementary set `A`. -/
def atomLetter (φ : LTL AP) (A : ElementarySet φ) : Finset AP :=
  ((subformulaList φ).filterMap fun χ =>
    match χ with
    | .atom p => if .atom p ∈ A.1 then some p else none
    | _ => none).toFinset

/-- `atomLetter φ A` always satisfies `ElemAtomMatch φ A`. -/
theorem elemAtomMatch_atomLetter (φ : LTL AP) (A : ElementarySet φ) :
    ElemAtomMatch φ A (atomLetter φ A) := by
  intro p hp
  have hsub : .atom p ∈ subformulas φ :=
    mem_subformulas_of_nonNeg_mem_flClosure hp (by intro χ hc; cases hc)
  have hmem : .atom p ∈ subformulaList φ := List.mem_toFinset.mp hsub
  simp only [atomLetter, List.mem_toFinset, List.mem_filterMap]
  constructor
  · intro hin
    exact ⟨.atom p, hmem, by simp [hin]⟩
  · rintro ⟨χ, _, hopt⟩
    cases χ with
    | atom q =>
      dsimp only at hopt
      split_ifs at hopt with hq
      cases hopt; exact hq
    | tt => cases hopt
    | neg _ => cases hopt
    | and _ _ => cases hopt
    | next _ => cases hopt
    | untilU _ _ => cases hopt

/-- Unit-alphabet projection of `ltlToNBW φ`, fixing each step letter to `atomLetter φ s.1`. -/
def ltlUnitNBW (φ : LTL AP) : NBW Unit (LTLNBWState φ) where
  init := (ltlToNBW φ).init
  step := fun s _ s' => (ltlToNBW φ).step s (atomLetter φ s.1) s'
  acc := (ltlToNBW φ).acc

/-- `ltlUnitNBW φ` is nonempty iff `(ltlToNBW φ).lang` is nonempty. -/
theorem ltlUnitNBW_nonempty_iff (φ : LTL AP) :
    (ltlUnitNBW φ).lang.Nonempty ↔ (ltlToNBW φ).lang.Nonempty := by
  constructor
  · rintro ⟨_, ρ, ⟨hinit, hstep⟩, hinf⟩
    exact ⟨fun n => atomLetter φ (ρ n).1, ρ, ⟨hinit, hstep⟩, hinf⟩
  · rintro ⟨π, ρ, ⟨hinit, hstep⟩, hinf⟩
    refine ⟨fun _ => (), ρ, ⟨hinit, ?_⟩, hinf⟩
    intro n
    have hs := hstep n
    simp only [ltlUnitNBW, ltlToNBW, gbaToNBW, ltlToGBA, Bool.and_eq_true] at hs ⊢
    refine ⟨⟨?_, hs.1.2⟩, hs.2⟩
    exact (elemAtomMatchBool_iff φ (ρ n).1 (atomLetter φ (ρ n).1)).mpr
      (elemAtomMatch_atomLetter φ (ρ n).1)

/-- Constructive executable LTL satisfiability decider for arbitrary `[DecidableEq AP]`. -/
def decideLTLSat (φ : LTL AP) : Bool :=
  decideNBWNonempty (ltlUnitNBW φ)

/-- **Flagship Theorem 2b (LTL Satisfiability Decidability):**
`decideLTLSat φ = true ↔ ∃ π : Trace AP, ltlSat π φ`. -/
theorem vw94_ltl_sat_decidable (φ : LTL AP) :
    decideLTLSat φ = true ↔ ∃ π : Trace AP, ltlSat π φ := by
  rw [decideLTLSat, decideNBWNonempty_iff, ltlUnitNBW_nonempty_iff]
  constructor
  · rintro ⟨π, hmem⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mp hmem⟩
  · rintro ⟨π, hsat⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mpr hsat⟩

/-- Direct equivalence with `decideNBWNonempty (ltlToNBW φ)` over any finite proposition alphabet. -/
theorem decideNBWNonempty_ltlToNBW_iff [Fintype AP] (φ : LTL AP) :
    decideNBWNonempty (ltlToNBW φ) = true ↔ ∃ π : Trace AP, ltlSat π φ := by
  rw [decideNBWNonempty_iff]
  constructor
  · rintro ⟨π, hmem⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mp hmem⟩
  · rintro ⟨π, hsat⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mpr hsat⟩

end SatDecider

/-! ## Section 4: Concrete `O(|φ|)`-Bit On-The-Fly `NPSPACE` Lasso Space Bound -/

section PSpaceBound

/-- Least-significant-first fixed-width `W`-bit binary encoding of a natural number. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | W + 1, n => (n % 2 == 1) :: natToBits W (n / 2)

/-- Decoding a least-significant-first bitstring back to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits W n` has exact length `W`. -/
@[simp] theorem natToBits_length (W n : ℕ) : (natToBits W n).length = W := by
  induction W generalizing n with
  | zero => rfl
  | succ W ih => simp [natToBits, ih]

/-- `bitsToNat (natToBits W n) = n % 2 ^ W`. -/
theorem bitsToNat_natToBits (W n : ℕ) : bitsToNat (natToBits W n) = n % 2 ^ W := by
  induction W generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ W ih =>
    simp only [natToBits, bitsToNat, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- `natToBits W` is left-inverted by `bitsToNat` on all `n < 2 ^ W`. -/
theorem bitsToNat_natToBits_of_lt {W n : ℕ} (h : n < 2 ^ W) :
    bitsToNat (natToBits W n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- `Nat.size n ≤ n` for all `n : ℕ`. -/
theorem nat_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

variable {AP : Type} [DecidableEq AP]

/-- Bitvector encoding of an elementary set `A : ElementarySet φ` along `basisList φ`. -/
def encodeElemSet (φ : LTL AP) (A : ElementarySet φ) : List Bool :=
  (basisList φ).map (fun ψ => decide (ψ ∈ A.1))

/-- Length of `encodeElemSet φ A` is `(basisList φ).length ≤ φ.size`. -/
theorem encodeElemSet_length (φ : LTL AP) (A : ElementarySet φ) :
    (encodeElemSet φ A).length = (basisList φ).length := by
  simp [encodeElemSet]

/-- `encodeElemSet φ` is injective: the basis bitvector uniquely determines `A`. -/
theorem encodeElemSet_injective (φ : LTL AP) : Function.Injective (encodeElemSet φ) := by
  intro A B heq
  have hinter : A.1 ∩ basisFormulas φ = B.1 ∩ basisFormulas φ := by
    ext ψ
    simp only [Finset.mem_inter, basisFormulas, List.mem_toFinset]
    constructor
    · rintro ⟨hA, hbas⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbas
      have hbit := congrArg (fun l => l[i]?) heq
      simp only [encodeElemSet, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        hget, Option.some.injEq] at hbit
      have hB : ψ ∈ B.1 :=
        decide_eq_true_eq.mp (hbit.symm.trans (decide_eq_true_eq.mpr hA))
      exact ⟨hB, hbas⟩
    · rintro ⟨hB, hbas⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbas
      have hbit := congrArg (fun l => l[i]?) heq
      simp only [encodeElemSet, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        hget, Option.some.injEq] at hbit
      have hA : ψ ∈ A.1 :=
        decide_eq_true_eq.mp (hbit.trans (decide_eq_true_eq.mpr hB))
      exact ⟨hA, hbas⟩
  apply Subtype.ext
  rw [← expandBasis_inter_eq A.2, ← expandBasis_inter_eq B.2, hinter]

/-- Fixed bit-width for encoding a single `LTLNBWState φ` state: `|basisList φ| + size(|φ| + 1)`. -/
def stateBitWidth (φ : LTL AP) : ℕ :=
  (basisList φ).length + Nat.size (φ.size + 1)

/-- Linear upper bound `stateBitWidth φ ≤ 2 * φ.size + 1`. -/
theorem stateBitWidth_le (φ : LTL AP) : stateBitWidth φ ≤ 2 * φ.size + 1 := by
  have h1 := basisList_length_le_size φ
  have h2 := nat_size_le_self (φ.size + 1)
  unfold stateBitWidth
  omega

/-- Concrete `O(|φ|)`-bit injective encoding of a state of `ltlToNBW φ`. -/
def encodeLTLNBWState (φ : LTL AP) (s : LTLNBWState φ) : List Bool :=
  encodeElemSet φ s.1 ++ natToBits (Nat.size (φ.size + 1)) s.2.1

/-- `encodeLTLNBWState φ s` has exact length `stateBitWidth φ`. -/
theorem encodeLTLNBWState_length (φ : LTL AP) (s : LTLNBWState φ) :
    (encodeLTLNBWState φ s).length = stateBitWidth φ := by
  simp [encodeLTLNBWState, encodeElemSet_length, stateBitWidth]

/-- `encodeLTLNBWState φ` is injective. -/
theorem encodeLTLNBWState_injective (φ : LTL AP) : Function.Injective (encodeLTLNBWState φ) := by
  intro s₁ s₂ heq
  have hlen : (encodeElemSet φ s₁.1).length = (encodeElemSet φ s₂.1).length := by
    simp [encodeElemSet_length]
  have hsplit := List.append_inj heq hlen
  have h1 : s₁.1 = s₂.1 := encodeElemSet_injective φ hsplit.1
  have hlt1 : s₁.2.1 < 2 ^ Nat.size (φ.size + 1) := by
    have hlt_max : s₁.2.1 < max (untilList φ).length 1 := s₁.2.2
    have hle : max (untilList φ).length 1 ≤ φ.size + 1 := by
      have := untilList_length_le_size φ; omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt_max hle) (le_of_lt (Nat.lt_size_self (φ.size + 1)))
  have hlt2 : s₂.2.1 < 2 ^ Nat.size (φ.size + 1) := by
    have hlt_max : s₂.2.1 < max (untilList φ).length 1 := s₂.2.2
    have hle : max (untilList φ).length 1 ≤ φ.size + 1 := by
      have := untilList_length_le_size φ; omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt_max hle) (le_of_lt (Nat.lt_size_self (φ.size + 1)))
  have h2val : s₁.2.1 = s₂.2.1 := by
    have := congrArg bitsToNat hsplit.2
    rwa [bitsToNat_natToBits_of_lt hlt1, bitsToNat_natToBits_of_lt hlt2] at this
  exact Prod.ext h1 (Fin.ext h2val)

/-- On-the-fly nondeterministic lasso search configuration for an arbitrary `NBW`:
- `start`: initial root before choosing an initial automaton state,
- `prefixState q`: currently at `q` while guessing the prefix to an accepting anchor,
- `cycleState anchor curr`: currently at `curr` while guessing a nonempty cycle back to `anchor`,
- `accept`: accepting terminal configuration reached upon closing the cycle. -/
inductive OnTheFlyLassoCfg (Q : Type) where
  | start : OnTheFlyLassoCfg Q
  | prefixState : Q → OnTheFlyLassoCfg Q
  | cycleState : Q → Q → OnTheFlyLassoCfg Q
  | accept : OnTheFlyLassoCfg Q
  deriving DecidableEq

/-- Explicit finite universe of `OnTheFlyLassoCfg Q`. -/
def onTheFlyLassoCfgList {Q : Type} [Fintype Q] [DecidableEq Q] : Finset (OnTheFlyLassoCfg Q) :=
  ({OnTheFlyLassoCfg.start, OnTheFlyLassoCfg.accept} ∪
    Finset.univ.image OnTheFlyLassoCfg.prefixState) ∪
    (Finset.univ ×ˢ Finset.univ).image (fun p => OnTheFlyLassoCfg.cycleState p.1 p.2)

instance onTheFlyLassoCfgFintype (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype (OnTheFlyLassoCfg Q) where
  elems := onTheFlyLassoCfgList
  complete c := by
    cases c with
    | start => simp [onTheFlyLassoCfgList]
    | accept => simp [onTheFlyLassoCfgList]
    | prefixState q => simp [onTheFlyLassoCfgList]
    | cycleState a c =>
      simp only [onTheFlyLassoCfgList, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_self, true_and]
      right
      exact ⟨(a, c), rfl⟩

/-- Exact cardinality bound `|OnTheFlyLassoCfg Q| ≤ |Q|² + |Q| + 2`. -/
theorem onTheFlyLassoCfg_card_le (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card (OnTheFlyLassoCfg Q) ≤ Fintype.card Q * Fintype.card Q + Fintype.card Q + 2 := by
  change (onTheFlyLassoCfgList (Q := Q)).card ≤ _
  have h1 : ({OnTheFlyLassoCfg.start, OnTheFlyLassoCfg.accept} :
      Finset (OnTheFlyLassoCfg Q)).card ≤ 2 := Finset.card_le_two
  have h2 : (Finset.univ.image (OnTheFlyLassoCfg.prefixState (Q := Q))).card ≤ Fintype.card Q :=
    le_trans Finset.card_image_le (by simp)
  have h3 : ((Finset.univ ×ˢ Finset.univ).image
      (fun p : Q × Q => OnTheFlyLassoCfg.cycleState p.1 p.2)).card ≤
      Fintype.card Q * Fintype.card Q :=
    le_trans Finset.card_image_le (by simp)
  have hu1 := Finset.card_union_le
    ({OnTheFlyLassoCfg.start, OnTheFlyLassoCfg.accept} ∪
      Finset.univ.image OnTheFlyLassoCfg.prefixState)
    ((Finset.univ ×ˢ Finset.univ).image (fun p : Q × Q => OnTheFlyLassoCfg.cycleState p.1 p.2))
  have hu2 := Finset.card_union_le
    ({OnTheFlyLassoCfg.start, OnTheFlyLassoCfg.accept} : Finset (OnTheFlyLassoCfg Q))
    (Finset.univ.image OnTheFlyLassoCfg.prefixState)
  unfold onTheFlyLassoCfgList
  omega

/-- On-the-fly nondeterministic lasso transition relation for an `NBW` `A` using `hasEdge A`. -/
def onTheFlyLassoStep {α Q : Type} [Fintype α] [DecidableEq Q] (A : NBW α Q) :
    OnTheFlyLassoCfg Q → OnTheFlyLassoCfg Q → Bool
  | .start, .prefixState q => A.init q
  | .prefixState q, .prefixState q' => hasEdge A q q'
  | .prefixState q, .cycleState a c => decide (a = q) && A.acc q && hasEdge A q c
  | .cycleState a c, .cycleState a' c' => decide (a' = a) && hasEdge A c c'
  | .cycleState a c, .accept => decide (c = a)
  | _, _ => false

/-- Prefix walk lemma inside `onTheFlyLassoStep`. -/
theorem onTheFlyLasso_prefix_path {α Q : Type} [Fintype α] [DecidableEq Q] (A : NBW α Q) :
    ∀ k q q', EdgePath (hasEdge A) k q q' →
      EdgePath (onTheFlyLassoStep A) k (.prefixState q) (.prefixState q') := by
  intro k
  induction k with
  | zero => intro q q' h; cases h; rfl
  | succ k ih =>
    rintro q q' ⟨q₁, he, hrest⟩
    exact ⟨.prefixState q₁, he, ih q₁ q' hrest⟩

/-- Cycle walk lemma inside `onTheFlyLassoStep`. -/
theorem onTheFlyLasso_cycle_path {α Q : Type} [Fintype α] [DecidableEq Q] (A : NBW α Q) (a : Q) :
    ∀ k c c', EdgePath (hasEdge A) k c c' →
      EdgePath (onTheFlyLassoStep A) k (.cycleState a c) (.cycleState a c') := by
  intro k
  induction k with
  | zero => intro c c' h; cases h; rfl
  | succ k ih =>
    rintro c c' ⟨c₁, he, hrest⟩
    exact ⟨.cycleState a c₁, by simp [onTheFlyLassoStep, he], ih c₁ c' hrest⟩

/-- Any path in `onTheFlyLassoStep A` from `.cycleState a c` to `.accept` witnesses an edge path
from `c` to `a`. -/
theorem onTheFlyLasso_cycle_sound {α Q : Type} [Fintype α] [DecidableEq Q] (A : NBW α Q) :
    ∀ k a c, EdgePath (onTheFlyLassoStep A) k (.cycleState a c) .accept →
      ∃ m, EdgePath (hasEdge A) m c a := by
  intro k
  induction k with
  | zero => intro a c h; cases h
  | succ k ih =>
    rintro a c ⟨mid, hstep, hrest⟩
    cases mid with
    | start => simp [onTheFlyLassoStep] at hstep
    | prefixState _ => simp [onTheFlyLassoStep] at hstep
    | accept =>
      simp only [onTheFlyLassoStep, decide_eq_true_eq] at hstep
      exact ⟨0, hstep⟩
    | cycleState a' c' =>
      simp only [onTheFlyLassoStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨rfl, he⟩ := hstep
      obtain ⟨m, hm⟩ := ih a' c' hrest
      exact ⟨m + 1, c', he, hm⟩

/-- Any path in `onTheFlyLassoStep A` from `.prefixState q₀` to `.accept` witnesses an accepting
lasso starting from `q₀`. -/
theorem onTheFlyLasso_prefix_sound {α Q : Type} [Fintype α] [DecidableEq Q] (A : NBW α Q) :
    ∀ k q₀, EdgePath (onTheFlyLassoStep A) k (.prefixState q₀) .accept →
      ∃ q m₁ m₂, EdgePath (hasEdge A) m₁ q₀ q ∧ A.acc q = true ∧
        EdgePath (hasEdge A) (m₂ + 1) q q := by
  intro k
  induction k with
  | zero => intro q₀ h; cases h
  | succ k ih =>
    rintro q₀ ⟨mid, hstep, hrest⟩
    cases mid with
    | start => simp [onTheFlyLassoStep] at hstep
    | accept => simp [onTheFlyLassoStep] at hstep
    | prefixState q₁ =>
      simp only [onTheFlyLassoStep] at hstep
      obtain ⟨q, m₁, m₂, hp₁, hacc, hp₂⟩ := ih q₁ hrest
      exact ⟨q, m₁ + 1, m₂, ⟨q₁, hstep, hp₁⟩, hacc, hp₂⟩
    | cycleState a c =>
      simp only [onTheFlyLassoStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
      obtain ⟨⟨rfl, hacc⟩, he⟩ := hstep
      obtain ⟨m₂, hm₂⟩ := onTheFlyLasso_cycle_sound A k a c hrest
      exact ⟨a, 0, m₂, rfl, hacc, c, he, hm₂⟩

/-- **Exact Equivalence of On-The-Fly Lasso Reachability and `NBW` Nonemptiness:**
`∃ k, EdgePath (onTheFlyLassoStep A) k .start .accept ↔ A.lang.Nonempty`. -/
theorem onTheFlyLasso_reach_iff_nonempty {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) :
    (∃ k, EdgePath (onTheFlyLassoStep A) k .start .accept) ↔ A.lang.Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => cases hk
    | succ k' =>
      rcases hk with ⟨mid, hstep, hrest⟩
      cases mid with
      | start => simp [onTheFlyLassoStep] at hstep
      | accept => simp [onTheFlyLassoStep] at hstep
      | cycleState _ _ => simp [onTheFlyLassoStep] at hstep
      | prefixState q₀ =>
        simp only [onTheFlyLassoStep] at hstep
        obtain ⟨q, m₁, m₂, hp₁, hacc, hp₂⟩ := onTheFlyLasso_prefix_sound A k' q₀ hrest
        obtain ⟨u, _, hu⟩ := (edgePath_hasEdge_iff_hasPath A m₁ q₀ q).mp hp₁
        obtain ⟨v, hvlen, hv⟩ := (edgePath_hasEdge_iff_hasPath A (m₂ + 1) q q).mp hp₂
        have hvne : v ≠ [] := by intro hnil; rw [hnil] at hvlen; simp at hvlen
        exact ⟨lassoWord u v hvne, nbw_lang_of_lasso A hvne hstep hu hacc hv⟩
  · rintro ⟨π, ρ, hacc⟩
    obtain ⟨i, j, hij, hacci, hrij⟩ := nbw_accepting_run_repeat A hacc
    obtain ⟨u, _, hupath⟩ := nbwHasPath_of_seq hacc.1.2 0 i
    obtain ⟨v, hvlen, hvpath⟩ := nbwHasPath_of_seq hacc.1.2 i (j - i)
    rw [Nat.zero_add] at hupath
    rw [Nat.add_sub_of_le (Nat.le_of_lt hij), ← hrij] at hvpath
    have hu_edge : EdgePath (hasEdge A) u.length (ρ 0) (ρ i) :=
      (edgePath_hasEdge_iff_hasPath A u.length (ρ 0) (ρ i)).mpr ⟨u, rfl, hupath⟩
    have hv_edge : EdgePath (hasEdge A) v.length (ρ i) (ρ i) :=
      (edgePath_hasEdge_iff_hasPath A v.length (ρ i) (ρ i)).mpr ⟨v, rfl, hvpath⟩
    cases hv : v with
    | nil => rw [hv] at hvlen; simp at hvlen; omega
    | cons a w =>
      rw [hv] at hv_edge
      rcases hv_edge with ⟨q₁, he1, hw_edge⟩
      have p1 : EdgePath (onTheFlyLassoStep A) u.length
          (.prefixState (ρ 0)) (.prefixState (ρ i)) :=
        onTheFlyLasso_prefix_path A u.length (ρ 0) (ρ i) hu_edge
      have p2 : EdgePath (onTheFlyLassoStep A) 1
          (.prefixState (ρ i)) (.cycleState (ρ i) q₁) :=
        ⟨.cycleState (ρ i) q₁, by simp [onTheFlyLassoStep, hacci, he1], rfl⟩
      have p3 : EdgePath (onTheFlyLassoStep A) w.length
          (.cycleState (ρ i) q₁) (.cycleState (ρ i) (ρ i)) :=
        onTheFlyLasso_cycle_path A (ρ i) w.length q₁ (ρ i) hw_edge
      have p4 : EdgePath (onTheFlyLassoStep A) 1
          (.cycleState (ρ i) (ρ i)) .accept :=
        ⟨.accept, by simp [onTheFlyLassoStep], rfl⟩
      have p0 : EdgePath (onTheFlyLassoStep A) 1 .start (.prefixState (ρ 0)) :=
        ⟨.prefixState (ρ 0), hacc.1.1, rfl⟩
      exact ⟨_, (((p0.trans p1).trans p2).trans p3).trans p4⟩

/-- Concrete `O(|φ|)`-bit encoding of an on-the-fly lasso configuration
`OnTheFlyLassoCfg (LTLNBWState φ)`. Uses 2 tag bits plus at most 2 encoded `LTLNBWState φ` states. -/
def encodeOnTheFlyCfg (φ : LTL AP) : OnTheFlyLassoCfg (LTLNBWState φ) → List Bool
  | .start => [false, false]
  | .accept => [false, true]
  | .prefixState q => true :: false :: encodeLTLNBWState φ q
  | .cycleState a c => true :: true :: (encodeLTLNBWState φ a ++ encodeLTLNBWState φ c)

/-- `encodeOnTheFlyCfg φ` is injective. -/
theorem encodeOnTheFlyCfg_injective (φ : LTL AP) : Function.Injective (encodeOnTheFlyCfg φ) := by
  intro c₁ c₂ heq
  cases c₁ with
  | start => cases c₂ <;> simp [encodeOnTheFlyCfg] at heq; rfl
  | accept => cases c₂ <;> simp [encodeOnTheFlyCfg] at heq; rfl
  | prefixState q₁ =>
    cases c₂ with
    | prefixState q₂ =>
      simp only [encodeOnTheFlyCfg, List.cons.injEq, true_and] at heq
      exact congrArg OnTheFlyLassoCfg.prefixState (encodeLTLNBWState_injective φ heq)
    | start => simp [encodeOnTheFlyCfg] at heq
    | accept => simp [encodeOnTheFlyCfg] at heq
    | cycleState _ _ => simp [encodeOnTheFlyCfg] at heq
  | cycleState a₁ b₁ =>
    cases c₂ with
    | cycleState a₂ b₂ =>
      simp only [encodeOnTheFlyCfg, List.cons.injEq, true_and] at heq
      have hlen : (encodeLTLNBWState φ a₁).length = (encodeLTLNBWState φ a₂).length := by
        simp [encodeLTLNBWState_length]
      have hsp := List.append_inj heq hlen
      exact congrArg₂ OnTheFlyLassoCfg.cycleState
        (encodeLTLNBWState_injective φ hsp.1) (encodeLTLNBWState_injective φ hsp.2)
    | start => simp [encodeOnTheFlyCfg] at heq
    | accept => simp [encodeOnTheFlyCfg] at heq
    | prefixState _ => simp [encodeOnTheFlyCfg] at heq

/-- Every on-the-fly lasso configuration fits in `≤ 4 * φ.size + 4` bits (`O(|φ|)` space). -/
theorem encodeOnTheFlyCfg_length_le (φ : LTL AP) (c : OnTheFlyLassoCfg (LTLNBWState φ)) :
    (encodeOnTheFlyCfg φ c).length ≤ 4 * φ.size + 4 := by
  have hbw := stateBitWidth_le φ
  cases c with
  | start => simp [encodeOnTheFlyCfg]
  | accept => simp [encodeOnTheFlyCfg]
  | prefixState q =>
    simp only [encodeOnTheFlyCfg, List.length_cons, encodeLTLNBWState_length]
    omega
  | cycleState a b =>
    simp only [encodeOnTheFlyCfg, List.length_cons, List.length_append, encodeLTLNBWState_length]
    omega

/-- Configuration-graph cardinality bound
`|OnTheFlyLassoCfg (LTLNBWState φ)| ≤ 2 ^ (4 * φ.size + 4)`. -/
theorem onTheFlyLassoCfg_ltl_card_le (φ : LTL AP) :
    Fintype.card (OnTheFlyLassoCfg (LTLNBWState φ)) ≤ 2 ^ (4 * φ.size + 4) := by
  have hQ : Fintype.card (LTLNBWState φ) ≤ (φ.size + 1) * 2 ^ φ.size :=
    vw94_ltl_to_nbw_card_le φ
  have hcfg := onTheFlyLassoCfg_card_le (LTLNBWState φ)
  have hpow_lin : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  have hlin : φ.size + 1 ≤ 2 ^ φ.size := hpow_lin φ.size
  have hQ2 : Fintype.card (LTLNBWState φ) ≤ 2 ^ (2 * φ.size) := by
    calc Fintype.card (LTLNBWState φ)
        ≤ (φ.size + 1) * 2 ^ φ.size := hQ
      _ ≤ 2 ^ φ.size * 2 ^ φ.size := Nat.mul_le_mul_right _ hlin
      _ = 2 ^ (2 * φ.size) := by rw [← pow_add, Nat.two_mul]
  have hsq : Fintype.card (LTLNBWState φ) * Fintype.card (LTLNBWState φ) ≤ 2 ^ (4 * φ.size) := by
    calc Fintype.card (LTLNBWState φ) * Fintype.card (LTLNBWState φ)
        ≤ 2 ^ (2 * φ.size) * 2 ^ (2 * φ.size) := Nat.mul_le_mul hQ2 hQ2
      _ = 2 ^ (4 * φ.size) := by rw [← pow_add]; congr 1; omega
  have hge1 : 1 ≤ 2 ^ (4 * φ.size) := Nat.one_le_two_pow
  have hmono : 2 ^ (2 * φ.size) ≤ 2 ^ (4 * φ.size) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow4 : 2 ^ (4 * φ.size + 4) = 16 * 2 ^ (4 * φ.size) := by
    rw [pow_add, Nat.mul_comm]
    rfl
  omega

/-- **Flagship Theorem 2c (Vardi–Wolper `O(|φ|)`-Bit On-The-Fly `NPSPACE` Lasso Bound):**
1. Every state of `ltlToNBW φ` encodes injectively in `≤ 2 · |φ| + 1` bits.
2. Every on-the-fly lasso search configuration encodes injectively in `≤ 4 · |φ| + 4` bits, with
   total configuration space `≤ 2 ^ (4 · |φ| + 4)`.
3. Reachability in the on-the-fly lasso graph is equivalent to `∃ π, ltlSat π φ`. -/
theorem vw94_ltl_sat_pspace_space_bound (φ : LTL AP) :
    (Function.Injective (encodeLTLNBWState φ) ∧
      ∀ s, (encodeLTLNBWState φ s).length ≤ 2 * φ.size + 1) ∧
    (Function.Injective (encodeOnTheFlyCfg φ) ∧
      (∀ c, (encodeOnTheFlyCfg φ c).length ≤ 4 * φ.size + 4) ∧
      Fintype.card (OnTheFlyLassoCfg (LTLNBWState φ)) ≤ 2 ^ (4 * φ.size + 4)) ∧
    ((∃ k, EdgePath (onTheFlyLassoStep (ltlUnitNBW φ)) k .start .accept) ↔
      ∃ π : Trace AP, ltlSat π φ) := by
  refine ⟨⟨encodeLTLNBWState_injective φ, fun s => by
            rw [encodeLTLNBWState_length]; exact stateBitWidth_le φ⟩,
          ⟨encodeOnTheFlyCfg_injective φ, encodeOnTheFlyCfg_length_le φ,
            onTheFlyLassoCfg_ltl_card_le φ⟩, ?_⟩
  rw [onTheFlyLasso_reach_iff_nonempty, ltlUnitNBW_nonempty_iff]
  constructor
  · rintro ⟨π, hmem⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mp hmem⟩
  · rintro ⟨π, hsat⟩
    exact ⟨π, (vw94_ltl_to_nbw_equiv φ π).mpr hsat⟩

end PSpaceBound

/-! ## Section 5: Flagship Theorem 3 — Wolper's `EVEN_p` Barrier & Stuttering Invariance -/

section Sharpness

/-- Wolper's (`1983`) periodic property `EVEN_p`: proposition `p` holds at every even position `2k`. -/
def evenP {AP : Type} (p : AP) (π : Trace AP) : Prop :=
  ∀ k : ℕ, p ∈ π (2 * k)

/-- Explicit 2-state `NBW` recognizing `EVEN_p` (`0` = even position, `1` = odd position). -/
def evenPNBW {AP : Type} [DecidableEq AP] (p : AP) : NBW (Finset AP) (Fin 2) where
  init := fun q => decide (q.1 = 0)
  step := fun q σ q' =>
    if q.1 = 0 then decide (p ∈ σ) && decide (q'.1 = 1)
    else decide (q'.1 = 0)
  acc := fun _ => true

/-- `evenPNBW p` has 2 states and recognizes `evenP p` exactly. -/
theorem evenPNBW_lang_eq {AP : Type} [DecidableEq AP] (p : AP) (π : Trace AP) :
    π ∈ (evenPNBW p).lang ↔ evenP p π := by
  constructor
  · rintro ⟨ρ, ⟨hinit, hstep⟩, _⟩
    have hpar : ∀ n, (ρ n).1 = n % 2 := by
      intro n
      induction n with
      | zero => simpa [evenPNBW] using hinit
      | succ n ih =>
        have hs := hstep n
        simp only [evenPNBW, ih] at hs
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
          rw [hs.2]; omega
        · have hne : n % 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, decide_eq_true_eq] at hs
          rw [hs]; omega
    intro k
    have hs := hstep (2 * k)
    have hp0 : (ρ (2 * k)).1 = 0 := by rw [hpar]; omega
    simp only [evenPNBW, hp0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1
  · intro heven
    refine ⟨fun n => ⟨n % 2, Nat.mod_lt n (by omega)⟩, ⟨by simp [evenPNBW], ?_⟩,
      fun N => ⟨N, le_rfl, rfl⟩⟩
    intro n
    simp only [evenPNBW]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, by omega⟩
      have heq : 2 * (n / 2) = n := by omega
      rw [← heq]
      exact heven (n / 2)
    · have hne : n % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, decide_eq_true_eq]
      omega

/-- Trace where `{p}` holds everywhere except at the single index `k`, where `∅` holds. -/
def singleFalse {AP : Type} (p : AP) (k : ℕ) : Trace AP :=
  fun n => if n = k then ∅ else {p}

/-- Constant all-`{p}` trace. -/
def allTrue {AP : Type} (p : AP) : Trace AP :=
  fun _ => {p}

/-- Suffix of `singleFalse p k` at `t ≤ k` is `singleFalse p (k - t)`. -/
theorem suffix_singleFalse_of_le {AP : Type} (p : AP) {k t : ℕ} (h : t ≤ k) :
    suffix (singleFalse p k) t = singleFalse p (k - t) := by
  funext n
  simp only [suffix, singleFalse]
  have hiff : t + n = k ↔ n = k - t := by omega
  simp [hiff]

/-- Suffix of `singleFalse p k` at `k < t` is `allTrue p`. -/
theorem suffix_singleFalse_of_gt {AP : Type} (p : AP) {k t : ℕ} (h : k < t) :
    suffix (singleFalse p k) t = allTrue p := by
  funext n
  simp only [suffix, singleFalse, allTrue]
  have hne : t + n ≠ k := by omega
  simp [hne]

/-- **Wolper (`1983`) Aperiodicity / Indistinguishability Lemma:**
Every full `LTL` formula `φ` (with arbitrary `X` and `U` nesting) assigns the same truth value to
`singleFalse p a` and `singleFalse p b` whenever `a, b ≥ φ.tempDepth + 1`. -/
theorem ltlSat_singleFalse_indistinguishable {AP : Type} (p : AP) (φ : LTL AP) :
    ∀ a b : ℕ, φ.tempDepth + 1 ≤ a → φ.tempDepth + 1 ≤ b →
      (ltlSat (singleFalse p a) φ ↔ ltlSat (singleFalse p b) φ) := by
  induction φ with
  | tt => intro _ _ _ _; rfl
  | atom q =>
    intro a b ha hb
    simp only [ltlSat, singleFalse]
    have ha0 : (0 : ℕ) ≠ a := by omega
    have hb0 : (0 : ℕ) ≠ b := by omega
    simp [ha0, hb0]
  | neg ψ ih =>
    intro a b ha hb
    exact not_congr (ih a b ha hb)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro a b ha hb
    simp only [LTL.tempDepth] at ha hb
    exact and_congr (ih₁ a b (by omega) (by omega)) (ih₂ a b (by omega) (by omega))
  | next ψ ih =>
    intro a b ha hb
    simp only [LTL.tempDepth] at ha hb
    simp only [ltlSat, suffix_singleFalse_of_le p (by omega : 1 ≤ a),
      suffix_singleFalse_of_le p (by omega : 1 ≤ b)]
    exact ih (a - 1) (b - 1) (by omega) (by omega)
  | untilU ψ₁ ψ₂ ih₁ ih₂ =>
    have hdir : ∀ a b : ℕ, (LTL.untilU ψ₁ ψ₂).tempDepth + 1 ≤ a →
        (LTL.untilU ψ₁ ψ₂).tempDepth + 1 ≤ b →
        ltlSat (singleFalse p a) (.untilU ψ₁ ψ₂) → ltlSat (singleFalse p b) (.untilU ψ₁ ψ₂) := by
      intro a b ha hb hsat
      simp only [LTL.tempDepth] at ha hb
      set M := max ψ₁.tempDepth ψ₂.tempDepth + 1 with hM_def
      rcases hsat with ⟨k, hk, hj⟩
      by_cases hksmall : k ≤ a - M
      · have hkle : k ≤ a := by omega
        rw [suffix_singleFalse_of_le p hkle] at hk
        refine ⟨0, ?_, fun j hj0 => by omega⟩
        rw [suffix_zero]
        exact (ih₂ (a - k) b (by omega) (by omega)).mp hk
      · have hkpos : 0 < k := by omega
        have hψ₁a : ltlSat (singleFalse p a) ψ₁ := by
          simpa [suffix_zero] using hj 0 hkpos
        by_cases hkle : k ≤ a
        · set r := a - k with hr_def
          have hrlt : r < M := by omega
          refine ⟨b - r, ?_, ?_⟩
          · rw [suffix_singleFalse_of_le p (by omega : b - r ≤ b),
              show b - (b - r) = a - k by omega, ← suffix_singleFalse_of_le p hkle]
            exact hk
          · intro j' hj'
            have hj'le : j' ≤ b := by omega
            rw [suffix_singleFalse_of_le p hj'le]
            by_cases hnear : b - j' < M
            · let j := a - (b - j')
              have hjle : j ≤ a := by omega
              have hjlt : j < k := by omega
              have heq : a - j = b - j' := by omega
              rw [← heq, ← suffix_singleFalse_of_le p hjle]
              exact hj j hjlt
            · exact (ih₁ a (b - j') (by omega) (by omega)).mp hψ₁a
        · have hagt : a < k := by omega
          refine ⟨b + (k - a), ?_, ?_⟩
          · rw [suffix_singleFalse_of_gt p (by omega : b < b + (k - a)),
              ← suffix_singleFalse_of_gt p hagt]
            exact hk
          · intro j' hj'
            by_cases hgtb : b < j'
            · let j := a + (j' - b)
              rw [suffix_singleFalse_of_gt p hgtb,
                ← suffix_singleFalse_of_gt p (by omega : a < j)]
              exact hj j (by omega)
            · have hj'le : j' ≤ b := by omega
              rw [suffix_singleFalse_of_le p hj'le]
              by_cases hnear : b - j' < M
              · let j := a - (b - j')
                have hjle : j ≤ a := by omega
                have heq : a - j = b - j' := by omega
                rw [← heq, ← suffix_singleFalse_of_le p hjle]
                exact hj j (by omega)
              · exact (ih₁ a (b - j') (by omega) (by omega)).mp hψ₁a
    intro a b ha hb
    exact ⟨hdir a b ha hb, hdir b a hb ha⟩

/-- **Wolper's (`1983`) Non-Expressibility Theorem:**
No full `LTL` formula defines `EVEN_p` (even with arbitrary `X` and `U` nesting). -/
theorem wolper83_evenP_not_ltl {AP : Type} (p : AP) :
    ¬ ∃ φ : LTL AP, ∀ π : Trace AP, ltlSat π φ ↔ evenP p π := by
  rintro ⟨φ, hφ⟩
  let m := φ.tempDepth + 1
  have hind := ltlSat_singleFalse_indistinguishable p φ (2 * m + 1) (2 * m + 2)
    (by omega) (by omega)
  have heven_odd : evenP p (singleFalse p (2 * m + 1)) := by
    intro k
    simp only [singleFalse]
    have hne : 2 * k ≠ 2 * m + 1 := by omega
    simp [hne]
  have hnot_even : ¬ evenP p (singleFalse p (2 * m + 2)) := by
    intro h
    have hbad := h (m + 1)
    simp only [singleFalse] at hbad
    have heq : 2 * (m + 1) = 2 * m + 2 := by omega
    simp [heq] at hbad
  have hsat1 : ltlSat (singleFalse p (2 * m + 1)) φ := (hφ _).mpr heven_odd
  have hsat2 : ltlSat (singleFalse p (2 * m + 2)) φ := hind.mp hsat1
  exact hnot_even ((hφ _).mp hsat2)

/-- A surjective, non-decreasing, unit-step time reindexing witnessing stuttering equivalence. -/
structure IsStutterMap (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  step : ∀ n : ℕ, f (n + 1) = f n ∨ f (n + 1) = f n + 1
  surj : Function.Surjective f

/-- Every stutter map is monotone. -/
theorem IsStutterMap.mono {f : ℕ → ℕ} (hf : IsStutterMap f) : Monotone f := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    change f a ≤ f (m + 1)
    rcases hf.step m with h | h <;> omega

/-- Shifting a stutter map by `k` yields another stutter map starting at `0`. -/
theorem IsStutterMap.shift {f : ℕ → ℕ} (hf : IsStutterMap f) (k : ℕ) :
    IsStutterMap (fun n => f (k + n) - f k) where
  zero := by simp
  step := fun n => by
    have hle1 : f k ≤ f (k + n) := hf.mono (Nat.le_add_right k n)
    have hadd : k + (n + 1) = (k + n) + 1 := by omega
    rcases hf.step (k + n) with h | h
    · left; rw [hadd, h]
    · right; rw [hadd, h]; omega
  surj := fun m => by
    obtain ⟨n, hn⟩ := hf.surj (f k + m)
    by_cases hkn : k ≤ n
    · refine ⟨n - k, ?_⟩
      dsimp only
      rw [Nat.add_sub_of_le hkn, hn]
      omega
    · have hle : f n ≤ f k := hf.mono (by omega)
      have hm0 : m = 0 := by omega
      exact ⟨0, by simp [hm0]⟩

/-- **Stuttering Invariance of `X`-Free `LTL`:**
Any `LTL` formula without the `next` (`X`) operator cannot distinguish stutter-equivalent traces. -/
theorem xFree_stutter_invariant {AP : Type} (φ : LTL AP) (hx : φ.isXFree = true) :
    ∀ (π : Trace AP) (f : ℕ → ℕ), IsStutterMap f →
      (ltlSat (fun n => π (f n)) φ ↔ ltlSat π φ) := by
  induction φ with
  | tt => intro _ _ _; rfl
  | atom p => intro π f hf; simp [ltlSat, hf.zero]
  | neg ψ ih =>
    intro π f hf
    exact not_congr (ih hx π f hf)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [LTL.isXFree, Bool.and_eq_true] at hx
    intro π f hf
    exact and_congr (ih₁ hx.1 π f hf) (ih₂ hx.2 π f hf)
  | next _ _ => simp [LTL.isXFree] at hx
  | untilU ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [LTL.isXFree, Bool.and_eq_true] at hx
    intro π f hf
    have hshift : ∀ k, suffix (fun n => π (f n)) k =
        (fun n => suffix π (f k) (f (k + n) - f k)) := by
      intro k
      funext n
      simp only [suffix]
      congr 1
      have hle := hf.mono (Nat.le_add_right k n)
      omega
    constructor
    · rintro ⟨k, hk, hj⟩
      rw [hshift k] at hk
      have hk' : ltlSat (suffix π (f k)) ψ₂ := (ih₂ hx.2 (suffix π (f k)) _ (hf.shift k)).mp hk
      refine ⟨f k, hk', ?_⟩
      intro m hm
      classical
      have hex : ∃ j, f j = m := hf.surj m
      let j := Nat.find hex
      have hfj : f j = m := Nat.find_spec hex
      have hjk : j < k := by
        by_contra hge
        have hle := hf.mono (by omega : k ≤ j)
        omega
      have hj' := hj j hjk
      rw [hshift j] at hj'
      have := (ih₁ hx.1 (suffix π (f j)) _ (hf.shift j)).mp hj'
      rwa [hfj] at this
    · rintro ⟨m, hm, hj⟩
      classical
      have hex : ∃ k, f k = m := hf.surj m
      let k := Nat.find hex
      have hfk : f k = m := Nat.find_spec hex
      refine ⟨k, ?_, ?_⟩
      · rw [hshift k]
        exact (ih₂ hx.2 (suffix π (f k)) _ (hf.shift k)).mpr (by rwa [hfk])
      · intro j hjk
        have hlt : f j < m := by
          have hle : f j ≤ f k := hf.mono (Nat.le_of_lt hjk)
          have hne : f j ≠ m := Nat.find_min hex hjk
          omega
        rw [hshift j]
        exact (ih₁ hx.1 (suffix π (f j)) _ (hf.shift j)).mpr (hj (f j) hlt)

/-- Strict separation `LTL \ {X} ⊊ LTL`: `X (atom p)` is not definable by any `X`-free `LTL`
formula. -/
theorem ltl_xfree_strict_subset {AP : Type} (p : AP) :
    ¬ ∃ φ : LTL AP, φ.isXFree = true ∧ ∀ π : Trace AP, ltlSat π φ ↔ ltlSat π (.next (.atom p)) := by
  rintro ⟨φ, hx, hφ⟩
  let π : Trace AP := fun n => if n = 0 then ∅ else {p}
  let f : ℕ → ℕ := fun n => match n with | 0 => 0 | n + 1 => n
  have hf : IsStutterMap f := by
    refine ⟨rfl, ?_, ?_⟩
    · intro n; cases n <;> simp [f]
    · intro m; exact ⟨m + 1, rfl⟩
  have h1 : ltlSat π (.next (.atom p)) := by simp [ltlSat, suffix, π]
  have h2 : ¬ ltlSat (fun n => π (f n)) (.next (.atom p)) := by simp [ltlSat, suffix, f, π]
  have hinv := xFree_stutter_invariant φ hx π f hf
  exact h2 ((hφ _).mp (hinv.mpr ((hφ _).mpr h1)))

/-- **Flagship Theorem 3 (Vardi–Wolper / Wolper Expressiveness Sharpness):**
1. `X`-free `LTL` is strictly less expressive than full `LTL` (`X p` separates them via stuttering
   invariance).
2. Full `LTL` is strictly less expressive than `NBW` (`ω`-regular languages): `evenP p` is
   recognized by a 2-state `NBW` (`evenPNBW p`) yet is undefinable by any `LTL` formula. -/
theorem vw94_flagship_expressiveness_sharpness {AP : Type} [DecidableEq AP] (p : AP) :
    (¬ ∃ φ : LTL AP, φ.isXFree = true ∧
        ∀ π : Trace AP, ltlSat π φ ↔ ltlSat π (.next (.atom p))) ∧
    ((∀ π : Trace AP, π ∈ (evenPNBW p).lang ↔ evenP p π) ∧
      Fintype.card (Fin 2) = 2 ∧
      ¬ ∃ φ : LTL AP, ∀ π : Trace AP, ltlSat π φ ↔ evenP p π) :=
  ⟨ltl_xfree_strict_subset p, ⟨evenPNBW_lang_eq p, Fintype.card_fin 2, wolper83_evenP_not_ltl p⟩⟩

end Sharpness

/-! ## Section 6: Kernel-Verified Concrete Witnesses (`decide` / `rfl`) -/

section KernelWitnesses

/-- Response formula `G (p → F q)` over `AP = Fin 2` (`p = 0`, `q = 1`). -/
def responseFormula : LTL (Fin 2) :=
  LTL.globally (LTL.imp (.atom 0) (LTL.eventually (.atom 1)))

/-- Until formula `p U q` over `AP = Fin 2`. -/
def untilFormula : LTL (Fin 2) :=
  .untilU (.atom 0) (.atom 1)

/-- Contradictory formula `G p ∧ F (¬p)` over `AP = Fin 2`. -/
def unsatFormula : LTL (Fin 2) :=
  .and (LTL.globally (.atom 0)) (LTL.eventually (.neg (.atom 0)))

/-- Kernel-verified satisfiability witness for `G (p → F q)`. -/
theorem witness_response_sat_bool : decideLTLSat responseFormula = true := by decide

/-- Semantic satisfiability of `G (p → F q)` deduced from the kernel witness. -/
theorem witness_response_sat : ∃ π : Trace (Fin 2), ltlSat π responseFormula :=
  (vw94_ltl_sat_decidable responseFormula).mp witness_response_sat_bool

/-- Kernel-verified satisfiability witness for `p U q`. -/
theorem witness_until_sat_bool : decideLTLSat untilFormula = true := by decide

/-- Semantic satisfiability of `p U q` deduced from the kernel witness. -/
theorem witness_until_sat : ∃ π : Trace (Fin 2), ltlSat π untilFormula :=
  (vw94_ltl_sat_decidable untilFormula).mp witness_until_sat_bool

/-- Kernel-verified unsatisfiability witness for `G p ∧ F (¬p)`. -/
theorem witness_unsat_bool : decideLTLSat unsatFormula = false := by decide

/-- Semantic unsatisfiability of `G p ∧ F (¬p)` deduced from the kernel witness. -/
theorem witness_unsat : ∀ π : Trace (Fin 2), ¬ ltlSat π unsatFormula := by
  intro π hsat
  have htrue : decideLTLSat unsatFormula = true :=
    (vw94_ltl_sat_decidable unsatFormula).mpr ⟨π, hsat⟩
  rw [witness_unsat_bool] at htrue
  cases htrue

/-- Concrete 2-state alternating Kripke structure: state `0` (`{p}`) alternates with state `1`
(`{q}`). -/
def witnessKripke : Kripke (Fin 2) (Fin 2) where
  init := fun s => decide (s.1 = 0)
  trans := fun s s' => decide (s.1 ≠ s'.1)
  label := fun s => if s.1 = 0 then {0} else {1}

/-- Kernel-verified model checking: `witnessKripke ⊨ G (p → F q)`. -/
theorem witness_kripke_models_response_bool :
    kripkeModelCheck witnessKripke responseFormula = true := by decide

/-- Semantic model checking `witnessKripke ⊨ G (p → F q)` deduced from the kernel witness. -/
theorem witness_kripke_models_response : witnessKripke.Models responseFormula :=
  (vw94_model_checking_decidable witnessKripke responseFormula).1.mp
    witness_kripke_models_response_bool

/-- Kernel-verified counterexample detection: `witnessKripke ⊭ G p`. -/
theorem witness_kripke_not_models_globally_p_bool :
    kripkeModelCheck witnessKripke (LTL.globally (.atom 0)) = false := by decide

/-- Semantic refutation `¬ (witnessKripke ⊨ G p)` deduced from the kernel witness. -/
theorem witness_kripke_not_models_globally_p :
    ¬ witnessKripke.Models (LTL.globally (.atom 0)) := by
  intro hmod
  have htrue : kripkeModelCheck witnessKripke (LTL.globally (.atom 0)) = true :=
    (vw94_model_checking_decidable witnessKripke (LTL.globally (.atom 0))).1.mpr hmod
  rw [witness_kripke_not_models_globally_p_bool] at htrue
  cases htrue

end KernelWitnesses

end PNP.VW94ModelCheckAndPSPACETheorem
