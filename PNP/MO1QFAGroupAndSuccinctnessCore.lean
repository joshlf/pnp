/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import PNP.OneWayQuantumAutomataCore
import PNP.Rabin63NonRegularAndStabilityTheorem
import PNP.Rabin63ProbAutomataCore
import PNP.SeparatingWordsPeriodsAndGroupAutomataCore

/-!
# Measure-Once `1QFA` Characterization (`GFA = MO-1QFA`) and Exponential `MOD_p` Succinctness

Mechanization of the Moore–Crutchfield (`doi:10.1016/S0304-3975(98)00191-1`) and
Brodsky–Pippenger (`doi:10.1137/S0097539799353443`) algebraic characterization of bounded-error
Measure-Once 1-way quantum finite automata (`MO-1QFA`), together with the Ambainis–Freivalds
(`doi:10.1109/SFCS.1998.743469`, see also Ambainis–Yakaryılmaz `doi:10.4171/AUTOMATA-2/17`)
`O_ε(log p)` vs `≥ p` exponential succinctness separation on prime divisibility `MOD_p`:

1. **Group Finite Automata (`GFA`) and `MO-1QFA = GFA` (`mo1qfa_iff_group_lang`):**
   Every permutation DFA embeds into a `0`-error `MO-1QFA` via `permUnitary`
   (`groupLang_implies_mo1qfa`). Conversely, starting from regularity (`mixed1qfa_iff_regular`)
   and forming the Myhill–Nerode quotient of reachable states (`exists_minimal_dfa`), quantum
   recurrence (`unitary_pow_close_one`) rules out merged states in any bounded-error `MO-1QFA`
   (`mo1qfa_implies_minimal_permDFA`).
2. **Closure properties of `MO-1QFA` (`mo1qfa_closures`):**
   Closure under complement, union, intersection, inverse homomorphism, and left/right word
   quotient inherited directly from `IsGroupLang`.
3. **Constructive `O_ε(log p)` `MO-1QFA` for `MOD_p` (`mo1qfa_modLang_succinct`):**
   Explicit real Householder state preparation (`householderPrepare`), `2`-state quantum rotation
   unitaries `rotUnitary (π k / p)`, tensor-power amplification `tensorPowerUnitary d`, and a
   deterministic product-moment existence argument selecting `m = 2 ⌊log₂ p⌋ + 2` frequencies
   with error at most `ε` for every prime `p`.
4. **Classical `≥ p` lower bound for `DFA` and isolated-cut-point `PFA` (`pfa_modLang_isolated_card_ge`):**
   Elementary finite-Markov component decomposition, Schur gcd return-time attainment, and
   coset-restricted Dobrushin `L₁`-contraction proving that every isolated-cut-point `n`-state
   `1PFA` recognizing `MOD_p` (`p` prime) satisfies `p ≤ n`, yielding the exponential `O(log p)`
   versus `≥ p` quantum succinctness separation (`mo1qfa_exponential_succinctness_separation`).
-/

set_option autoImplicit false

namespace PNP.MO1QFAGroupAndSuccinctness

open scoped BigOperators Matrix
open PNP.OneWayQuantumAutomata
open PNP.Rabin63ProbAutomataCore
open PNP.Rabin63NonRegularAndStabilityTheorem
open PNP.SeparatingWordsPeriodsAndGroupAutomataCore

/-! ## Section 1: Minimal Group Automata and `MO-1QFA = GFA` -/

/-- Concatenation law for `DFA.evalFrom`. -/
theorem dfa_evalFrom_append {α Q : Type*} (D : DFA α Q) (q : Q) (u v : List α) :
    D.evalFrom q (u ++ v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [DFA.evalFrom_cons, ih]

/-- A language is a group language (`GFA`) iff it is accepted by some finite permutation DFA. -/
def IsGroupLang {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), IsPermDFA D ∧ (D.accepts : Set (List α)) = L

/-- Bridge converting `(D.accepts : Set (List α)) = L` into pointwise `D.eval w ∈ D.accept ↔ w ∈ L`. -/
private theorem mem_dfa_accepts_iff_of_eq {α Q : Type*} {D : DFA α Q} {L : Set (List α)}
    (hacc : (D.accepts : Set (List α)) = L) (w : List α) :
    D.eval w ∈ D.accept ↔ w ∈ L := by
  rw [← @DFA.mem_accepts α Q D w, hacc]; rfl

/-- A `DFA` is reachable from `D.start` iff every state is hit by some input word. -/
def IsReachableDFA {α Q : Type*} (D : DFA α Q) : Prop :=
  ∀ q : Q, ∃ w : List α, D.evalFrom D.start w = q

/-- A `DFA` is reduced iff distinct states are distinguished by at least one suffix word. -/
def IsReducedDFA {α Q : Type*} (D : DFA α Q) : Prop :=
  ∀ q₁ q₂ : Q, q₁ ≠ q₂ →
    ∃ z : List α, (D.evalFrom q₁ z ∈ D.accept) ↔ (D.evalFrom q₂ z ∉ D.accept)

/-- Every regular language admits a finite reachable reduced `DFA`. -/
theorem exists_minimal_dfa {α : Type} {L : Language α} (hL : L.IsRegular) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
      D.accepts = L ∧ IsReachableDFA D ∧ IsReducedDFA D := by
  obtain ⟨Q₀, hfin₀, D₀, hacc₀⟩ := hL
  let _ : Fintype Q₀ := hfin₀
  classical
  let R : Type := { q : Q₀ // ∃ w : List α, D₀.evalFrom D₀.start w = q }
  let sim : R → R → Prop := fun x y =>
    ∀ z : List α, D₀.evalFrom x.1 z ∈ D₀.accept ↔ D₀.evalFrom y.1 z ∈ D₀.accept
  have heq : Equivalence sim :=
    ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h₁ h₂ z => (h₁ z).trans (h₂ z)⟩
  let S : Setoid R := ⟨sim, heq⟩
  let Q : Type := Quotient S
  have hfinQ : Fintype Q := Fintype.ofFinite Q
  let stepR : R → α → R := fun r a =>
    ⟨D₀.step r.1 a, let ⟨w, hw⟩ := r.2; ⟨w ++ [a], by rw [dfa_evalFrom_append, hw]; rfl⟩⟩
  let D : DFA α Q :=
    { start := Quotient.mk S ⟨D₀.start, ⟨[], rfl⟩⟩
      step := fun q a => Quotient.liftOn q (fun r => Quotient.mk S (stepR r a))
        fun _ _ h => Quotient.sound fun z => by simpa [stepR, DFA.evalFrom_cons] using h (a :: z)
      accept := { q : Q | Quotient.liftOn q (fun r => r.1 ∈ D₀.accept)
        fun _ _ h => propext (by simpa using h []) } }
  have heval : ∀ (r : R) (w : List α),
      D.evalFrom (Quotient.mk S r) w =
        Quotient.mk S ⟨D₀.evalFrom r.1 w,
          let ⟨u, hu⟩ := r.2; ⟨u ++ w, by rw [dfa_evalFrom_append, hu]⟩⟩ := by
    intro r w; induction w generalizing r with
    | nil => rfl
    | cons a w ih =>
        rw [DFA.evalFrom_cons]
        change D.evalFrom (Quotient.mk S (stepR r a)) w = _
        rw [ih (stepR r a)]
        rfl
  refine ⟨Q, hfinQ, D, ?_, ?_, ?_⟩
  · rw [← hacc₀]; ext w
    rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
    change D.evalFrom (Quotient.mk S ⟨D₀.start, ⟨[], rfl⟩⟩) w ∈ D.accept ↔ _
    rw [heval ⟨D₀.start, ⟨[], rfl⟩⟩ w]
    rfl
  · intro q; induction q using Quotient.inductionOn with | _ r =>
      obtain ⟨w, hw⟩ := r.2
      refine ⟨w, ?_⟩
      change D.evalFrom (Quotient.mk S ⟨D₀.start, ⟨[], rfl⟩⟩) w = Quotient.mk S r
      rw [heval ⟨D₀.start, ⟨[], rfl⟩⟩ w]
      exact congrArg (Quotient.mk S) (Subtype.ext hw)
  · intro q₁ q₂ hne
    induction q₁ using Quotient.inductionOn with | _ r₁ =>
      induction q₂ using Quotient.inductionOn with | _ r₂ =>
        have hnsim : ¬ sim r₁ r₂ := fun h => hne (Quotient.sound h)
        dsimp only [sim] at hnsim; push Not at hnsim
        obtain ⟨z, hz⟩ := hnsim
        refine ⟨z, ?_⟩
        rw [heval r₁ z, heval r₂ z]
        change (D₀.evalFrom r₁.1 z ∈ D₀.accept) ↔ ¬ (D₀.evalFrom r₂.1 z ∈ D₀.accept)
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun ha => absurd ha h1, fun hb => absurd h2 hb⟩

/-- Every finite permutation DFA embeds into a `0`-error `MO-1QFA`. -/
theorem groupLang_implies_mo1qfa {α : Type*} {L : Set (List α)} (h : IsGroupLang L) :
    InMO1QFA L := by
  obtain ⟨Q, hfin, D, hperm, hacc⟩ := h
  let _ : Fintype Q := hfin
  classical
  let step : TapeSymbol α → Matrix.unitaryGroup Q ℂ
    | Sum.inl a => permUnitary (letterPerm D hperm a)
    | Sum.inr _ => 1
  let M : OneWayQFA Q α := ⟨D.start, .measureOnce step (Finset.univ.filter (· ∈ D.accept))⟩
  have hrun : ∀ (q : Q) (w : List α),
      moRun step (basisKet q) (w.map Sum.inl) = basisKet (D.evalFrom q w) := by
    intro q w; induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
        simp only [List.map_cons, moRun, step]
        rw [permUnitary_mulVec_basis]
        exact ih (D.step q a)
  have hrun_mw : ∀ w : List α,
      moRun step (basisKet D.start) (markedWord w) = basisKet (D.eval w) := by
    intro w
    have hm : markedWord w = [Sum.inr false] ++ w.map Sum.inl ++ [Sum.inr true] := rfl
    have hs0 : (step (Sum.inr false)).val *ᵥ basisKet D.start = basisKet D.start := by
      simp [step]
    have hs1 : (step (Sum.inr true)).val *ᵥ basisKet (D.evalFrom D.start w) =
        basisKet (D.eval w) := by
      simp [step, DFA.eval]
    rw [hm, moRun_append, moRun_append]
    simp only [moRun]
    rw [hs0, hrun, hs1]
  have hsub_basis : ∀ (S : Finset Q) (q : Q),
      subsetWeight S (basisKet q) = if q ∈ S then 1 else 0 := by
    intro S q
    by_cases hq : q ∈ S
    · simp only [hq, ite_true]
      rw [subsetWeight, Finset.sum_eq_single_of_mem q hq]
      · simp [basisKet]
      · intro r _ hr; simp [basisKet, hr]
    · simp only [hq, ite_false, subsetWeight]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrq : r ≠ q := fun h => hq (h ▸ hr)
      simp [basisKet, hrq]
  have hmw : ∀ w : List α, M.acceptanceWeight w = if D.eval w ∈ D.accept then 1 else 0 := by
    intro w
    change subsetWeight (Finset.univ.filter (· ∈ D.accept))
      (moRun step (basisKet D.start) (markedWord w)) = _
    rw [hrun_mw, hsub_basis]
    simp
  refine inMO1QFA_of_fintype M ⟨_, _, rfl⟩ ⟨0, le_rfl, by norm_num, fun w hw => ?_, fun w hw => ?_⟩
  · have hd : D.eval w ∈ D.accept := (mem_dfa_accepts_iff_of_eq hacc w).mpr hw
    simp [hmw w, hd]
  · have hd : D.eval w ∉ D.accept := fun hmem =>
      hw ((mem_dfa_accepts_iff_of_eq hacc w).mp hmem)
    simp [hmw w, hd]

/-- Repeated application of a fixed symbol's unitary matrix under `moRun`. -/
theorem moRun_replicate_inl {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (a : α) (k : ℕ) (v : Q → ℂ) :
    moRun step v ((List.replicate k a).map Sum.inl) = ((step (Sum.inl a)).val ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp [moRun]
  | succ k ih =>
      rw [List.replicate_succ, List.map_cons, moRun, ih, pow_succ, Matrix.mulVec_mulVec]

/-- Unitary `moRun` preserves the squared Euclidean distance between any two vectors. -/
theorem vecNormSq_moRun_sub {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (xs : List (TapeSymbol α)) (u v : Q → ℂ) :
    vecNormSq (moRun step u xs - moRun step v xs) = vecNormSq (u - v) := by
  induction xs generalizing u v with
  | nil => rfl
  | cons x xs ih =>
      simp only [moRun]
      rw [ih, ← Matrix.mulVec_sub, unitary_mulVec_normSq]

/-- **Moore–Crutchfield reversibility criterion:** if a bounded-error `MO-1QFA` recognizes `L`,
every reachable reduced `DFA` for `L` must be a permutation automaton. -/
theorem mo1qfa_implies_minimal_permDFA {α Q : Type*} [Fintype Q]
    {L : Set (List α)} (hmo : InMO1QFA L)
    (D : DFA α Q) (hacc : (D.accepts : Set (List α)) = L)
    (hreach : IsReachableDFA D) (hred : IsReducedDFA D) :
    IsPermDFA D := by
  obtain ⟨n, M, ⟨step, accept, hd⟩, ε, hε0, hε1, hL, hLc⟩ := hmo
  intro a
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun q₁ q₂ hstep => ?_, rfl⟩
  by_contra hne
  obtain ⟨x, hx⟩ := hreach q₁
  obtain ⟨y, hy⟩ := hreach q₂
  obtain ⟨z, hz⟩ := hred q₁ q₂ hne
  have ηpos : 0 < (1 - 2 * ε) / 4 := by linarith
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · exact Fin.elim0 M.init
    · exact hp
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  obtain ⟨k, hkpos, hk⟩ := unitary_pow_close_one (step (Sum.inl a)) ηpos
  let η : ℝ := (1 - 2 * ε) / 4
  have hclose : ∀ u : List α,
      |M.acceptanceWeight (u ++ List.replicate k a ++ z) - M.acceptanceWeight (u ++ z)| ≤ 2 * η := by
    intro u
    let pre : List (TapeSymbol α) := Sum.inr false :: u.map Sum.inl
    let suf : List (TapeSymbol α) := z.map Sum.inl ++ [Sum.inr true]
    let ψ := moRun step (basisKet M.init) pre
    have hnormψ : vecNormSq ψ = 1 := by
      have hm := moRun_normSq step (basisKet M.init) pre
      rw [basisKet_normSq] at hm
      exact hm
    have hdiff_pow : Real.sqrt (vecNormSq (((step (Sum.inl a)).val ^ k) *ᵥ ψ - ψ)) < η := by
      have hsub : ((step (Sum.inl a)).val ^ k) *ᵥ ψ - ψ =
          ((step (Sum.inl a)).val ^ k - 1) *ᵥ ψ := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hmul : vecNormSq (((step (Sum.inl a)).val ^ k) *ᵥ ψ - ψ) < η ^ 2 := by
        rw [hsub]
        calc vecNormSq (((step (Sum.inl a)).val ^ k - 1) *ᵥ ψ)
            ≤ frobNormSq ((step (Sum.inl a)).val ^ k - 1) * vecNormSq ψ :=
              mulVec_normSq_le_frobNormSq _ _
          _ = frobNormSq ((step (Sum.inl a)).val ^ k - 1) := by rw [hnormψ, mul_one]
          _ < η ^ 2 := hk
      exact (Real.sqrt_lt' ηpos).mpr hmul
    have hrun1 : moRun step (basisKet M.init) (markedWord (u ++ List.replicate k a ++ z)) =
        moRun step (((step (Sum.inl a)).val ^ k) *ᵥ ψ) suf := by
      have hm : markedWord (u ++ List.replicate k a ++ z) =
          pre ++ ((List.replicate k a).map Sum.inl ++ suf) := by
        simp [markedWord, pre, suf, List.map_append, List.append_assoc]
      rw [hm, moRun_append, moRun_append, moRun_replicate_inl]
    have hrun2 : moRun step (basisKet M.init) (markedWord (u ++ z)) = moRun step ψ suf := by
      have hm : markedWord (u ++ z) = pre ++ suf := by
        simp [markedWord, pre, suf, List.map_append, List.append_assoc]
      rw [hm, moRun_append]
    have hmw1 : M.acceptanceWeight (u ++ List.replicate k a ++ z) =
        subsetWeight accept (moRun step (((step (Sum.inl a)).val ^ k) *ᵥ ψ) suf) := by
      simp only [OneWayQFA.acceptanceWeight, hd]
      rw [hrun1]
    have hmw2 : M.acceptanceWeight (u ++ z) = subsetWeight accept (moRun step ψ suf) := by
      simp only [OneWayQFA.acceptanceWeight, hd]
      rw [hrun2]
    have hn1 : vecNormSq (moRun step (((step (Sum.inl a)).val ^ k) *ᵥ ψ) suf) ≤ 1 := by
      rw [moRun_normSq, ← moRun_replicate_inl, moRun_normSq, hnormψ]
    have hn2 : vecNormSq (moRun step ψ suf) ≤ 1 := by
      rw [moRun_normSq, hnormψ]
    rw [hmw1, hmw2]
    refine (subsetWeight_diff_le_two_sqrt accept hn1 hn2).trans ?_
    rw [vecNormSq_moRun_sub]
    exact mul_le_mul_of_nonneg_left (le_of_lt hdiff_pow) (by norm_num)
  have heq_eval :
      D.eval (x ++ List.replicate k a ++ z) = D.eval (y ++ List.replicate k a ++ z) := by
    have hrep : List.replicate k a = a :: List.replicate (k - 1) a := by
      rw [← List.replicate_succ]; congr 1; omega
    simp only [DFA.eval, dfa_evalFrom_append, hx, hy, hrep, DFA.evalFrom_cons, hstep]
  have heqL :
      (x ++ List.replicate k a ++ z ∈ L) ↔ (y ++ List.replicate k a ++ z ∈ L) := by
    rw [← mem_dfa_accepts_iff_of_eq hacc, ← mem_dfa_accepts_iff_of_eq hacc, heq_eval]
  have hxz_iff : (x ++ z ∈ L) ↔ (y ++ z ∉ L) := by
    rw [← mem_dfa_accepts_iff_of_eq hacc, ← mem_dfa_accepts_iff_of_eq hacc]
    change D.evalFrom D.start (x ++ z) ∈ D.accept ↔ D.evalFrom D.start (y ++ z) ∉ D.accept
    rw [dfa_evalFrom_append, dfa_evalFrom_append, hx, hy]
    exact hz
  by_cases hxz : x ++ z ∈ L
  · have hyz : y ++ z ∉ L := hxz_iff.mp hxz
    by_cases hrepL : x ++ List.replicate k a ++ z ∈ L
    · have h1 := hL _ (heqL.mp hrepL)
      have h2 := hLc _ hyz
      have h3 := (abs_le.mp (hclose y)).2
      dsimp only [η] at h3; linarith
    · have h1 := hLc _ hrepL
      have h2 := hL _ hxz
      have h3 := (abs_le.mp (hclose x)).1
      dsimp only [η] at h3; linarith
  · have hyz : y ++ z ∈ L := hxz_iff.not_left.mp hxz
    by_cases hrepL : x ++ List.replicate k a ++ z ∈ L
    · have h1 := hL _ hrepL
      have h2 := hLc _ hxz
      have h3 := (abs_le.mp (hclose x)).2
      dsimp only [η] at h3; linarith
    · have h1 := hLc _ (mt heqL.mpr hrepL)
      have h2 := hL _ hyz
      have h3 := (abs_le.mp (hclose y)).1
      dsimp only [η] at h3; linarith

/-- **Exact characterization (`MO-1QFA = GFA`):** a language over `α` is recognized with bounded
error by an `MO-1QFA` if and only if it is recognized by a finite permutation DFA. -/
theorem mo1qfa_iff_group_lang {α : Type} (L : Language α) :
    InMO1QFA (L : Set (List α)) ↔ IsGroupLang (L : Set (List α)) := by
  constructor
  · intro hmo
    have hreg : L.IsRegular :=
      (mixed1qfa_iff_regular L).mp (mm_recognizes_implies_mixed (mo_recognizes_implies_mm hmo))
    obtain ⟨Q, hfin, D, hacc, hreach, hred⟩ := exists_minimal_dfa hreg
    exact ⟨Q, hfin, D, mo1qfa_implies_minimal_permDFA hmo D hacc hreach hred, hacc⟩
  · exact groupLang_implies_mo1qfa

/-- Group languages are closed under complement. -/
theorem groupLang_complement {α : Type*} {L : Set (List α)} (h : IsGroupLang L) :
    IsGroupLang Lᶜ := by
  obtain ⟨Q, hfin, D, hperm, hacc⟩ := h
  refine ⟨Q, hfin, ⟨D.step, D.start, D.acceptᶜ⟩, hperm, ?_⟩
  ext w
  change (D.eval w ∉ D.accept) ↔ w ∉ L
  exact not_congr (mem_dfa_accepts_iff_of_eq hacc w)

/-- Group languages are closed under finite intersection. -/
theorem groupLang_inter {α : Type*} {L₁ L₂ : Set (List α)}
    (h₁ : IsGroupLang L₁) (h₂ : IsGroupLang L₂) :
    IsGroupLang (L₁ ∩ L₂) := by
  obtain ⟨Q₁, hfin₁, D₁, hperm₁, hacc₁⟩ := h₁
  obtain ⟨Q₂, hfin₂, D₂, hperm₂, hacc₂⟩ := h₂
  let _ : Fintype Q₁ := hfin₁
  let _ : Fintype Q₂ := hfin₂
  let D : DFA α (Q₁ × Q₂) :=
    { step := fun q a => (D₁.step q.1 a, D₂.step q.2 a)
      start := (D₁.start, D₂.start)
      accept := { q | q.1 ∈ D₁.accept ∧ q.2 ∈ D₂.accept } }
  have hperm : IsPermDFA D := fun a => (hperm₁ a).prodMap (hperm₂ a)
  have heval : ∀ q₁ q₂ w, D.evalFrom (q₁, q₂) w = (D₁.evalFrom q₁ w, D₂.evalFrom q₂ w) := by
    intro q₁ q₂ w; induction w generalizing q₁ q₂ with
    | nil => rfl
    | cons a w ih => simp [DFA.evalFrom_cons, D, ih]
  refine ⟨Q₁ × Q₂, inferInstance, D, hperm, ?_⟩
  ext w
  change (D.evalFrom (D₁.start, D₂.start) w ∈ D.accept) ↔ (w ∈ L₁ ∧ w ∈ L₂)
  rw [heval]
  exact and_congr (mem_dfa_accepts_iff_of_eq hacc₁ w) (mem_dfa_accepts_iff_of_eq hacc₂ w)

/-- Group languages are closed under finite union. -/
theorem groupLang_union {α : Type*} {L₁ L₂ : Set (List α)}
    (h₁ : IsGroupLang L₁) (h₂ : IsGroupLang L₂) :
    IsGroupLang (L₁ ∪ L₂) := by
  have hcomp := groupLang_complement (groupLang_inter (groupLang_complement h₁) (groupLang_complement h₂))
  simpa [Set.compl_inter, compl_compl] using hcomp

/-- Group languages are closed under inverse monoid homomorphism `List.flatMap f`. -/
theorem groupLang_invHom {α β : Type*} (f : α → List β) {L : Set (List β)}
    (h : IsGroupLang L) : IsGroupLang (List.flatMap f ⁻¹' L) := by
  obtain ⟨Q, hfin, D, hperm, hacc⟩ := h
  let D' : DFA α Q :=
    { step := fun q a => D.evalFrom q (f a)
      start := D.start
      accept := D.accept }
  have hbijWord : ∀ w : List β, Function.Bijective (fun q : Q => D.evalFrom q w) := by
    intro w; induction w with
    | nil => exact Function.bijective_id
    | cons b w ih =>
        have hstep : (fun q : Q => D.evalFrom q (b :: w)) =
            (fun q => D.evalFrom q w) ∘ (fun q => D.step q b) := rfl
        rw [hstep]
        exact ih.comp (hperm b)
  have hperm' : IsPermDFA D' := fun a => hbijWord (f a)
  have heval : ∀ q w, D'.evalFrom q w = D.evalFrom q (w.flatMap f) := by
    intro q w; induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
        simp only [List.flatMap_cons, dfa_evalFrom_append]
        exact ih (D.evalFrom q (f a))
  refine ⟨Q, hfin, D', hperm', ?_⟩
  ext w
  change D'.eval w ∈ D.accept ↔ List.flatMap f w ∈ L
  rw [DFA.eval, heval]
  exact mem_dfa_accepts_iff_of_eq hacc (w.flatMap f)

/-- Group languages are closed under arbitrary two-sided word quotient `{ w | u ++ w ++ v ∈ L }`. -/
theorem groupLang_quotient {α : Type*} (u v : List α) {L : Set (List α)} (h : IsGroupLang L) :
    IsGroupLang { w : List α | u ++ w ++ v ∈ L } := by
  obtain ⟨Q, hfin, D, hperm, hacc⟩ := h
  let D' : DFA α Q :=
    { step := D.step
      start := D.evalFrom D.start u
      accept := { q : Q | D.evalFrom q v ∈ D.accept } }
  have heval : ∀ q w, D'.evalFrom q w = D.evalFrom q w := fun q w => by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (D.step q a)
  refine ⟨Q, hfin, D', hperm, ?_⟩
  ext w
  change D'.evalFrom (D.evalFrom D.start u) w ∈ D'.accept ↔ (u ++ w ++ v ∈ L)
  rw [heval, ← mem_dfa_accepts_iff_of_eq hacc (u ++ w ++ v)]
  change (D.evalFrom (D.evalFrom (D.evalFrom D.start u) w) v ∈ D.accept) ↔ _
  rw [← dfa_evalFrom_append, ← dfa_evalFrom_append]
  simp only [DFA.eval, List.append_assoc]

/-- **Structural closure of `MO-1QFA`:** `InMO1QFA` is closed under complement, union,
intersection, inverse homomorphism, and left/right word quotient. -/
theorem mo1qfa_closures :
    (∀ {α : Type} (L : Language α), InMO1QFA (L : Set (List α)) → InMO1QFA (L : Set (List α))ᶜ) ∧
    (∀ {α : Type} (L₁ L₂ : Language α), InMO1QFA (L₁ : Set (List α)) →
      InMO1QFA (L₂ : Set (List α)) → InMO1QFA ((L₁ : Set (List α)) ∪ (L₂ : Set (List α)))) ∧
    (∀ {α : Type} (L₁ L₂ : Language α), InMO1QFA (L₁ : Set (List α)) →
      InMO1QFA (L₂ : Set (List α)) → InMO1QFA ((L₁ : Set (List α)) ∩ (L₂ : Set (List α)))) ∧
    (∀ {α β : Type} (f : α → List β) (L : Language β),
      InMO1QFA (L : Set (List β)) → InMO1QFA (List.flatMap f ⁻¹' (L : Set (List β)))) ∧
    (∀ {α : Type} (u v : List α) (L : Language α),
      InMO1QFA (L : Set (List α)) → InMO1QFA { w : List α | u ++ w ++ v ∈ L }) :=
  ⟨fun L h => groupLang_implies_mo1qfa (groupLang_complement ((mo1qfa_iff_group_lang L).mp h)),
   fun L₁ L₂ h₁ h₂ => groupLang_implies_mo1qfa
     (groupLang_union ((mo1qfa_iff_group_lang L₁).mp h₁) ((mo1qfa_iff_group_lang L₂).mp h₂)),
   fun L₁ L₂ h₁ h₂ => groupLang_implies_mo1qfa
     (groupLang_inter ((mo1qfa_iff_group_lang L₁).mp h₁) ((mo1qfa_iff_group_lang L₂).mp h₂)),
   fun f L h => groupLang_implies_mo1qfa (groupLang_invHom f ((mo1qfa_iff_group_lang L).mp h)),
   fun u v L h => groupLang_implies_mo1qfa
     (groupLang_quotient u v ((mo1qfa_iff_group_lang L).mp h))⟩

/-! ## Section 2: Householder Preparation, Rotations, and Tensor Unitary Operators -/

/-- Explicit real Householder reflection preparing any nonnegative-start real unit vector `r`
from the computational basis ket `basisKet q₀` over an arbitrary finite state space `Q`. -/
noncomputable def householderPrepare {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (r : Q → ℝ) (hr0 : 0 ≤ r q₀) (hr1 : ∑ q : Q, r q ^ 2 = 1) :
    { U : Matrix.unitaryGroup Q ℂ // U.val *ᵥ basisKet q₀ = fun q => (r q : ℂ) } :=
  let c : ℝ := 1 + r q₀
  have hc : 1 ≤ c := by linarith
  have hcpos : 0 < 2 * c := by linarith
  let w : Q → ℂ := fun q => (((if q = q₀ then (1 : ℝ) else 0) + r q) / Real.sqrt (2 * c) : ℝ)
  have hwnorm : vecNormSq w = 1 := by
    have hterm : ∀ q : Q, Complex.normSq (w q) =
        (((if q = q₀ then (1 : ℝ) else 0) + 2 * (if q = q₀ then r q else 0) + r q ^ 2) / (2 * c)) := by
      intro q
      simp only [w, Complex.normSq_ofReal]
      have hsq : Real.sqrt (2 * c) * Real.sqrt (2 * c) = 2 * c := Real.mul_self_sqrt (by linarith)
      rw [div_mul_div_comm, hsq]
      by_cases hq : q = q₀ <;> simp [hq] <;> ring
    simp only [vecNormSq, hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr1]
    have hnum : 1 + 2 * r q₀ + 1 = 2 * c := by dsimp only [c]; ring
    rw [hnum, div_self (ne_of_gt hcpos)]
  let H : Matrix Q Q ℂ := (2 : ℂ) • pureMat w - 1
  have hH_herm : Hᴴ = H := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [H, pureMat, mul_comm]
    · have hji : j ≠ i := Ne.symm hij
      simp [H, pureMat, hij, hji, mul_comm]
  have hpp : pureMat w * pureMat w = pureMat w := by
    ext i j
    calc (pureMat w * pureMat w) i j
        = ∑ k : Q, (w i * star (w k)) * (w k * star (w j)) := by
            simp [Matrix.mul_apply, pureMat]
      _ = ∑ k : Q, (w i * star (w j)) * (w k * star (w k)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (w i * star (w j)) * ∑ k : Q, (Complex.normSq (w k) : ℂ) := by
            rw [← Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      _ = (w i * star (w j)) * (vecNormSq w : ℂ) := by simp [vecNormSq, Complex.ofReal_sum]
      _ = pureMat w i j := by rw [hwnorm, Complex.ofReal_one, mul_one]; rfl
  have hH_sq : H * H = 1 := by
    have hpow : H * H = (4 : ℂ) • (pureMat w * pureMat w) - (4 : ℂ) • pureMat w + 1 := by
      ext i j
      simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hpow, hpp]
    abel
  have hmem : H ∈ Matrix.unitaryGroup Q ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH_herm, hH_sq]
  ⟨⟨H, hmem⟩, by
    ext i
    have hmv : (H *ᵥ basisKet q₀) i = H i q₀ := by
      simp [Matrix.mulVec, dotProduct, basisKet]
    rw [hmv]
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      pureMat, Matrix.of_apply, w, Complex.star_def, Complex.conj_ofReal, ite_true]
    have hsq_c : (Real.sqrt (2 * c) : ℂ) * Real.sqrt (2 * c) = (2 * c : ℝ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    have hc_ne : ((2 * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hcpos
    have hterm : ∀ a : ℝ,
        (2 : ℂ) * (((a / Real.sqrt (2 * c) : ℝ) : ℂ) * ((c / Real.sqrt (2 * c) : ℝ) : ℂ)) =
        (a : ℂ) := by
      intro a
      push_cast
      have hrew : (2 : ℂ) * (((a : ℂ) / Real.sqrt (2 * c)) * ((c : ℂ) / Real.sqrt (2 * c))) =
          (a : ℂ) * (((2 * c : ℝ) : ℂ) / ((Real.sqrt (2 * c) : ℂ) * Real.sqrt (2 * c))) := by
        push_cast; ring
      rw [hrew, hsq_c, div_self hc_ne, mul_one]
    have hq0 : (1 : ℝ) + r q₀ = c := rfl
    rw [hq0, hterm]
    by_cases hi : i = q₀ <;> simp [hi]⟩

/-- Planar `2 × 2` real orthogonal rotation matrix embedded in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def rotUnitary (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq θ)
    · ring
    · ring
    · exact_mod_cast (by simpa [sq, add_comm] using Real.cos_sq_add_sin_sq θ)⟩

/-- Rotation by `0` is the identity unitary. -/
@[simp] theorem rotUnitary_zero : rotUnitary 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotUnitary]

/-- Composition of `rotUnitary` angles is additive. -/
theorem rotUnitary_add (θ φ : ℝ) : rotUnitary (θ + φ) = rotUnitary θ * rotUnitary φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotUnitary, Real.cos_add, Real.sin_add] <;> ring

/-- Integer powers of `rotUnitary θ` rotate by `j * θ`. -/
theorem rotUnitary_pow (θ : ℝ) (j : ℕ) : (rotUnitary θ) ^ j = rotUnitary (j * θ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, ih, ← rotUnitary_add]
      push_cast; ring_nf

/-- Zero-coordinate amplitude of `(rotUnitary φ).val *ᵥ basisKet 0` is `cos φ`. -/
theorem rotUnitary_mulVec_basis0 (φ : ℝ) :
    ((rotUnitary φ).val *ᵥ basisKet 0) 0 = (Real.cos φ : ℂ) := by
  simp [rotUnitary, Matrix.mulVec, dotProduct, basisKet]

/-- Explicit `d`-fold Kronecker tensor power matrix `U^{⊗ d}` acting on `Fin d → Fin 2`. -/
def tensorPowerMat (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i : Fin d, U (x i) (y i)

/-- Conjugate transpose commutes with `tensorPowerMat`. -/
theorem tensorPowerMat_conjTranspose (d : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPowerMat d U)ᴴ = tensorPowerMat d Uᴴ := by
  ext x y
  simp [tensorPowerMat, Matrix.conjTranspose_apply, star_prod]

/-- Matrix multiplication commutes with `tensorPowerMat`. -/
theorem tensorPowerMat_mul (d : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowerMat d U * tensorPowerMat d V = tensorPowerMat d (U * V) := by
  ext x y
  simp only [tensorPowerMat, Matrix.mul_apply, Matrix.of_apply]
  calc ∑ z : Fin d → Fin 2, (∏ i : Fin d, U (x i) (z i)) * (∏ i : Fin d, V (z i) (y i))
      = ∑ z : Fin d → Fin 2, ∏ i : Fin d, U (x i) (z i) * V (z i) (y i) := by
          refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin d, ∑ b : Fin 2, U (x i) b * V b (y i) := by
          exact (Fintype.prod_sum fun i b => U (x i) b * V b (y i)).symm

/-- Identity matrix under `tensorPowerMat`. -/
theorem tensorPowerMat_one (d : ℕ) :
    tensorPowerMat d (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [tensorPowerMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    simp only [hxy, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `d`-fold Kronecker tensor power `U^{⊗ d}` as a unitary group element on `Fin d → Fin 2`. -/
def tensorPowerUnitary (d : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin d → Fin 2) ℂ :=
  ⟨tensorPowerMat d U.val, by
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorPowerMat_conjTranspose,
      tensorPowerMat_mul, hU, tensorPowerMat_one]⟩

/-- Powers commute with `tensorPowerUnitary`. -/
theorem tensorPowerUnitary_pow (d : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) (j : ℕ) :
    (tensorPowerUnitary d U) ^ j = tensorPowerUnitary d (U ^ j) := by
  induction j with
  | zero =>
      ext x y
      exact congrArg (fun M : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℂ => M x y)
        (tensorPowerMat_one d).symm
  | succ j ih =>
      ext x y
      have hmul : ((tensorPowerUnitary d U) ^ (j + 1)).val =
          ((tensorPowerUnitary d U) ^ j).val * (tensorPowerUnitary d U).val := by
        simp [pow_succ]
      rw [hmul, ih]
      change (tensorPowerMat d (U ^ j).val * tensorPowerMat d U.val) x y =
        tensorPowerMat d (U ^ (j + 1)).val x y
      rw [tensorPowerMat_mul, pow_succ]
      rfl

/-- All-zero coordinate amplitude of `(tensorPowerUnitary d U) *ᵥ basisKet (fun _ => 0)`. -/
theorem tensorPowerUnitary_mulVec_zero (d : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ((tensorPowerUnitary d U).val *ᵥ basisKet (fun _ : Fin d => (0 : Fin 2)))
      (fun _ : Fin d => (0 : Fin 2)) = (U.val 0 0) ^ d := by
  simp only [tensorPowerUnitary, tensorPowerMat, Matrix.mulVec, dotProduct, Matrix.of_apply, basisKet]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Block-diagonal family of unitaries indexed by `I` over a shared block state space `Q`. -/
def blockDiagFamily {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (U : I → Matrix.unitaryGroup Q ℂ) : Matrix.unitaryGroup (I × Q) ℂ :=
  ⟨Matrix.of fun (i, q) (j, r) => if i = j then (U i).val q r else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨i, q⟩ ⟨j, r⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i
        (fun k _ hne => Finset.sum_eq_zero fun s _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp only [ite_true, true_and]
      have hUi : (U i).valᴴ * (U i).val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U i).prop
      have hu := congrArg (fun M : Matrix Q Q ℂ => M q r) hUi
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
    · simp only [hij, false_and, ite_false]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hk : k = i
      · subst hk; simp [hij]
      · simp [hk]⟩

/-- Block-diagonal families raise to powers coordinatewise. -/
theorem blockDiagFamily_pow {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (U : I → Matrix.unitaryGroup Q ℂ) (j : ℕ) :
    (blockDiagFamily U) ^ j = blockDiagFamily (fun i => (U i) ^ j) := by
  induction j with
  | zero =>
      ext ⟨i, q⟩ ⟨k, r⟩
      by_cases hik : i = k
      · subst hik; simp [blockDiagFamily, Matrix.one_apply]
      · simp [blockDiagFamily, Matrix.one_apply, hik]
  | succ j ih =>
      ext ⟨i, q⟩ ⟨k, r⟩
      have hmul : ((blockDiagFamily U) ^ (j + 1)).val =
          ((blockDiagFamily U) ^ j).val * (blockDiagFamily U).val := by
        simp [pow_succ]
      rw [hmul, ih]
      simp only [blockDiagFamily, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hik : i = k
      · subst hik
        have hsum : ∀ a : I,
            (∑ s : Q, (if i = a then ((U i) ^ j).val q s else 0) *
              (if a = i then (U a).val s r else 0)) =
            if a = i then ∑ s : Q, ((U i) ^ j).val q s * (U i).val s r else 0 := fun a => by
          by_cases ha : a = i
          · subst ha; simp
          · simp [ha, Ne.symm ha]
        simp_rw [hsum]
        simp [pow_succ, Matrix.mul_apply]
      · simp only [hik, ite_false]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases ha : a = i
        · subst ha; simp [hik]
        · simp [Ne.symm ha]

/-- Action of `blockDiagFamily U` on a block-separable vector `fun (i, q) => c i * v i q`. -/
theorem blockDiagFamily_mulVec {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (U : I → Matrix.unitaryGroup Q ℂ) (c : I → ℂ) (v : I → Q → ℂ) (i : I) (q : Q) :
    ((blockDiagFamily U).val *ᵥ (fun p : I × Q => c p.1 * v p.1 p.2)) (i, q) =
      c i * ((U i).val *ᵥ v i) q := by
  simp only [blockDiagFamily, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  have hsum : ∀ j : I,
      (∑ r : Q, (if i = j then (U i).val q r else 0) * (c j * v j r)) =
      if j = i then c i * ∑ r : Q, (U i).val q r * v i r else 0 := fun j => by
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; ring
    · simp [hj, Ne.symm hj]
  simp_rw [hsum]; simp

/-- Multi-step power action of `blockDiagFamily` on a block-separable vector. -/
theorem blockDiagFamily_pow_mulVec {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (U : I → Matrix.unitaryGroup Q ℂ) (j : ℕ) (c : I → ℂ) (v : I → Q → ℂ) (i : I) (q : Q) :
    (((blockDiagFamily U) ^ j).val *ᵥ (fun p : I × Q => c p.1 * v p.1 p.2)) (i, q) =
      c i * (((U i) ^ j).val *ᵥ v i) q := by
  rw [blockDiagFamily_pow, blockDiagFamily_mulVec]

/-! ## Section 3: Constructive `O_ε(log p)` `MO-1QFA` for `MOD_p` -/

/-- The unary prime-divisibility language `MOD_p = { ()^j | p ∣ j }`. -/
def modLang (p : ℕ) : Language Unit :=
  { w : List Unit | p ∣ w.length }

/-- Squaring `cos` makes `cos(x + m * π)^2` invariant under integer multiples of `π`. -/
theorem cos_sq_add_nat_mul_pi (m : ℕ) (x : ℝ) :
    Real.cos (x + (m : ℝ) * Real.pi) ^ 2 = Real.cos x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hrew : x + ((m + 1 : ℕ) : ℝ) * Real.pi = (x + (m : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [hrew, Real.cos_add, Real.cos_pi, Real.sin_pi]
      calc (Real.cos (x + (m : ℝ) * Real.pi) * (-1) - Real.sin (x + (m : ℝ) * Real.pi) * 0) ^ 2
          = Real.cos (x + (m : ℝ) * Real.pi) ^ 2 := by ring
        _ = Real.cos x ^ 2 := ih

/-- On `[φ₀, π - φ₀]` with `0 < φ₀ ≤ π / 2`, `|cos θ| ≤ cos φ₀`. -/
theorem cos_abs_le_of_mem_Icc {φ₀ θ : ℝ} (h0 : 0 < φ₀) (hpi : φ₀ ≤ Real.pi / 2)
    (hlo : φ₀ ≤ θ) (hhi : θ ≤ Real.pi - φ₀) :
    |Real.cos θ| ≤ Real.cos φ₀ := by
  have hcosφ_nn : 0 ≤ Real.cos φ₀ := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) hpi
  by_cases hmid : θ ≤ Real.pi / 2
  · have hcosθ_nn : 0 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (h0.le.trans hlo) (by linarith [Real.pi_pos]) hmid
    rw [abs_of_nonneg hcosθ_nn]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (hmid.trans (by linarith [Real.pi_pos])) hlo
  · let θ' : ℝ := Real.pi - θ
    have hθ'0 : φ₀ ≤ θ' := by dsimp [θ']; linarith
    have hθ'pi : θ' ≤ Real.pi / 2 := by dsimp [θ']; linarith
    have hcosθ'_nn : 0 ≤ Real.cos θ' := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (h0.le.trans hθ'0) (by linarith [Real.pi_pos]) hθ'pi
    have hcos_eq : Real.cos θ = -Real.cos θ' := by
      have h := Real.cos_pi_sub θ
      change Real.cos θ' = -Real.cos θ at h
      linarith
    rw [hcos_eq, abs_neg, abs_of_nonneg hcosθ'_nn]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (hθ'pi.trans (by linarith [Real.pi_pos])) hθ'0

/-- For `0 < φ₀ < π / 2`, we have `0 < cos φ₀ < 1`. -/
theorem cos_pos_lt_one_of_Ioo {φ₀ : ℝ} (h0 : 0 < φ₀) (hpi : φ₀ < Real.pi / 2) :
    0 < Real.cos φ₀ ∧ Real.cos φ₀ < 1 := by
  have hpos : 0 < Real.cos φ₀ := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨h0.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi
  have hlt1 : Real.cos φ₀ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨h0.le, hpi.le.trans (by linarith [Real.pi_pos])⟩ h0
  exact ⟨hpos, hlt1⟩

/-- Amplification exponent `d` (depending only on `ε ∈ (0, 1 / 2)`) for `MOD_p`. -/
noncomputable def modpAmplifyExp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : ℕ :=
  let K : ℕ := Nat.ceil (2 / ε) + 1
  let C : ℕ := 2 ^ K
  let δ : ℝ := 1 / (4 * (C : ℝ))
  let φ₀ : ℝ := Real.pi * δ / 8
  have hφ0 : 0 < φ₀ := by positivity
  have hφpi : φ₀ < Real.pi / 2 := by
    have hCpos : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.one_le_pow K 2 (by norm_num)
    have hδle : δ ≤ 1 / 4 := by
      dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith
    dsimp [φ₀]; nlinarith [Real.pi_pos]
  have hcos := cos_pos_lt_one_of_Ioo hφ0 hφpi
  have hsq_lt : Real.cos φ₀ ^ 2 < 1 := by nlinarith [hcos.1, hcos.2]
  Classical.choose (exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) hsq_lt)

/-- The `modpAmplifyExp ε` exponent satisfies `(cos φ₀)^(2 * d) ≤ ε / 2`. -/
theorem modpAmplifyExp_spec (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let K : ℕ := Nat.ceil (2 / ε) + 1
    let C : ℕ := 2 ^ K
    let δ : ℝ := 1 / (4 * (C : ℝ))
    let φ₀ : ℝ := Real.pi * δ / 8
    Real.cos φ₀ ^ (2 * modpAmplifyExp ε hε0 hε1) ≤ ε / 2 := by
  intro K C δ φ₀
  have hφ0 : 0 < φ₀ := by positivity
  have hφpi : φ₀ < Real.pi / 2 := by
    have hCpos : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.one_le_pow K 2 (by norm_num)
    have hδle : δ ≤ 1 / 4 := by
      dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith
    dsimp [φ₀]; nlinarith [Real.pi_pos]
  have hcos := cos_pos_lt_one_of_Ioo hφ0 hφpi
  have hsq_lt : Real.cos φ₀ ^ 2 < 1 := by nlinarith [hcos.1, hcos.2]
  have hspec := Classical.choose_spec
    (exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) hsq_lt)
  have hpow : Real.cos φ₀ ^ (2 * modpAmplifyExp ε hε0 hε1) =
      (Real.cos φ₀ ^ 2) ^ modpAmplifyExp ε hε0 hε1 := by
    rw [← pow_mul]
  rw [hpow]
  exact le_of_lt hspec

/-- Multiplication by `r ∈ [1, p)` is a bijection on `Finset.Ico 1 p` when `p` is prime. -/
theorem mul_mod_injOn_Ico {p r : ℕ} (hp : Nat.Prime p) (hr1 : 1 ≤ r) (hrp : r < p) :
    (∀ t ∈ Finset.Ico 1 p, (r * t) % p ∈ Finset.Ico 1 p) ∧
    Set.InjOn (fun t : ℕ => (r * t) % p) (Finset.Ico 1 p : Set ℕ) := by
  have hndvd_r : ¬ p ∣ r := fun h => by
    have := Nat.le_of_dvd hr1 h; omega
  constructor
  · intro t ht
    rw [Finset.mem_Ico] at ht ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hz : (r * t) % p = 0 := by omega
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with hr | ht0
    · exact hndvd_r hr
    · have := Nat.le_of_dvd ht.1 ht0; omega
  · have hmain : ∀ a b : ℕ, 1 ≤ a → a < p → 1 ≤ b → b < p →
        (r * a) % p = (r * b) % p → a ≤ b → a = b := by
      intro a b ha1 hap hb1 hbp heq' hle
      have hdvd : p ∣ r * (b - a) := by
        have h1 : r * a ≤ r * b := Nat.mul_le_mul_left r hle
        have hsub_eq : ((r * b - r * a : ℕ) : ℤ) =
            (p : ℤ) * ((r * b / p : ℕ) : ℤ) - (p : ℤ) * ((r * a / p : ℕ) : ℤ) := by
          have hm1 : (p : ℤ) * ((r * a / p : ℕ) : ℤ) + (((r * a) % p : ℕ) : ℤ) =
              (r : ℤ) * (a : ℤ) := by
            have h := Nat.div_add_mod (r * a) p
            have h' : ((p * (r * a / p) + (r * a) % p : ℕ) : ℤ) = ((r * a : ℕ) : ℤ) := by
              exact_mod_cast h
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h'
            exact h'
          have hm2 : (p : ℤ) * ((r * b / p : ℕ) : ℤ) + (((r * b) % p : ℕ) : ℤ) =
              (r : ℤ) * (b : ℤ) := by
            have h := Nat.div_add_mod (r * b) p
            have h' : ((p * (r * b / p) + (r * b) % p : ℕ) : ℤ) = ((r * b : ℕ) : ℤ) := by
              exact_mod_cast h
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h'
            exact h'
          have heq_z : (((r * a) % p : ℕ) : ℤ) = (((r * b) % p : ℕ) : ℤ) := by
            exact_mod_cast heq'
          rw [Int.natCast_sub h1, Nat.cast_mul, Nat.cast_mul]
          linarith only [hm1, hm2, heq_z]
        have hsub : ((r * b - r * a : ℕ) : ℤ) =
            (p : ℤ) * (((r * b / p : ℕ) : ℤ) - ((r * a / p : ℕ) : ℤ)) := by
          rw [hsub_eq]; ring
        rw [← Nat.mul_sub] at hsub
        exact Int.natCast_dvd_natCast.mp ⟨((r * b / p : ℕ) : ℤ) - ((r * a / p : ℕ) : ℤ), hsub⟩
      rcases hp.dvd_mul.mp hdvd with hr | hdiff
      · exact False.elim (hndvd_r hr)
      · by_cases heq_ab : a = b
        · exact heq_ab
        · have := Nat.le_of_dvd (by omega : 0 < b - a) hdiff; omega
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · exact hmain t₁ t₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2 heq hle
    · exact (hmain t₂ t₁ ht₂.1 ht₂.2 ht₁.1 ht₁.2 heq.symm hle).symm

/-- Upper bound on the number of boundary residues `u ∈ [1, p)` within `δ * p / 8` of `0` or `p`. -/
theorem card_bad_residues_le {p : ℕ} (hp : Nat.Prime p) {δ : ℝ} (hδ0 : 0 < δ)
    [DecidablePred (fun u : ℕ => (u : ℝ) < δ * p / 8 ∨ (p : ℝ) - δ * p / 8 < (u : ℝ))] :
    let S := Finset.Ico 1 p
    let badU : ℕ → Prop := fun u => (u : ℝ) < δ * p / 8 ∨ (p : ℝ) - δ * p / 8 < (u : ℝ)
    ((S.filter badU).card : ℝ) ≤ δ * (p - 1 : ℕ) := by
  classical
  intro S badU
  let S₁ := S.filter (fun u : ℕ => (u : ℝ) < δ * p / 8)
  let S₂ := S.filter (fun u : ℕ => (p : ℝ) - δ * p / 8 < (u : ℝ))
  have hsub : S.filter badU ⊆ S₁ ∪ S₂ := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, h2⟩)
  have hcard1 : (S₁.card : ℝ) ≤ δ * p / 8 := by
    by_cases hfl : Nat.floor (δ * p / 8) = 0
    · have hem : S₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu
        have hlt1 : δ * p / 8 < 1 := by
          by_contra hge; push Not at hge
          have : 1 ≤ Nat.floor (δ * p / 8) := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hge)
          omega
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1.1
        linarith
      rw [hem, Finset.card_empty, Nat.cast_zero]; positivity
    · have hsub1 : S₁ ⊆ Finset.Ico 1 (Nat.floor (δ * p / 8) + 1) := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu
        rw [Finset.mem_Ico]
        refine ⟨hu.1.1, Nat.lt_succ_of_le ?_⟩
        exact Nat.le_floor (le_of_lt hu.2)
      have hc := Finset.card_le_card hsub1
      rw [Nat.card_Ico, show Nat.floor (δ * ↑p / 8) + 1 - 1 = Nat.floor (δ * ↑p / 8) by omega] at hc
      have hcr : (S₁.card : ℝ) ≤ (Nat.floor (δ * p / 8) : ℝ) := by exact_mod_cast hc
      exact hcr.trans (Nat.floor_le (by positivity))
  have hcard2 : S₂.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun u => p - u) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
      rcases hu with ⟨⟨hu1, hup⟩, hu2⟩
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpu : ((p - u : ℕ) : ℝ) = (p : ℝ) - (u : ℝ) := by exact_mod_cast Nat.cast_sub hup.le
      rw [hpu]; linarith only [hu2]
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
      rcases hu₁ with ⟨⟨_, hu1p⟩, _⟩
      rcases hu₂ with ⟨⟨_, hu2p⟩, _⟩
      dsimp only at heq
      omega
  have hp2 : 2 ≤ p := hp.two_le
  have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
    have hsub_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
    rw [hsub_eq]
    have h2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith only [h2r]
  have htot : ((S.filter badU).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    exact_mod_cast this
  have hc2r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hcard2
  nlinarith only [htot, hc2r, hcard1, hp_le, hδ0]

/-- Deterministic existence of a tuple of `m = 2 ⌊log₂ p⌋ + 2` frequencies such that for every
nonzero residue `r ∈ [1, p)`, at most `ε / 2` fraction of coordinates land in the boundary set. -/
theorem exists_good_freq_tuple {p : ℕ} (hp : Nat.Prime p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let m : ℕ := 2 * Nat.log 2 p + 2
    let d : ℕ := modpAmplifyExp ε hε0 hε1
    ∃ k : Fin m → ℕ,
      (∀ i : Fin m, 1 ≤ k i ∧ k i < p) ∧
      ∀ r : ℕ, 1 ≤ r → r < p →
        ((1 : ℝ) / m) * ∑ i : Fin m, (Real.cos (Real.pi * (r : ℝ) * (k i : ℝ) / p)) ^ (2 * d) ≤ ε := by
  classical
  intro m d
  let K : ℕ := Nat.ceil (2 / ε) + 1
  let C : ℕ := 2 ^ K
  let δ : ℝ := 1 / (4 * (C : ℝ))
  let φ₀ : ℝ := Real.pi * δ / 8
  let S : Finset ℕ := Finset.Ico 1 p
  let badU : ℕ → Prop := fun u => (u : ℝ) < δ * p / 8 ∨ (p : ℝ) - δ * p / 8 < (u : ℝ)
  let W : ℕ → ℕ → ℝ := fun r t => if badU ((r * t) % p) then (C : ℝ) else 1
  have hp2 : 2 ≤ p := hp.two_le
  have hScard : S.card = p - 1 := by simp [S]
  have hSpos : 0 < S.card := by rw [hScard]; omega
  have hSpos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hCpos : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.one_le_pow K 2 (by norm_num)
  have hδpos : 0 < δ := by positivity
  have hW_nn : ∀ r' t : ℕ, 0 ≤ W r' t := fun r' t => by
    dsimp only [W]; split_ifs <;> positivity
  have havg_r : ∀ r ∈ S, (∑ t ∈ S, W r t) ≤ (S.card : ℝ) * (5 / 4 : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hinj := mul_mod_injOn_Ico hp hr.1 hr.2
    let B : Finset ℕ := S.filter (fun t => badU ((r * t) % p))
    have hB_card : B.card ≤ (S.filter badU).card := by
      refine Finset.card_le_card_of_injOn (fun t => (r * t) % p) (fun t ht => ?_) ?_
      · rw [Finset.mem_coe, Finset.mem_filter] at ht
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hinj.1 t ht.1, ht.2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        exact hinj.2 (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 heq
    have hB_le : (B.card : ℝ) ≤ δ * (S.card : ℝ) := by
      have h1 : (B.card : ℝ) ≤ ((S.filter badU).card : ℝ) := by exact_mod_cast hB_card
      rw [hScard]
      exact h1.trans (card_bad_residues_le hp hδpos)
    have hsum_eq : ∑ t ∈ S, W r t = (S.card : ℝ) + ((C : ℝ) - 1) * (B.card : ℝ) := by
      have hpt : ∀ t ∈ S, W r t = 1 + (if badU ((r * t) % p) then ((C : ℝ) - 1) else 0) := by
        intro t _; by_cases hbad : badU ((r * t) % p) <;> simp [W, hbad]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hCδ : ((C : ℝ) - 1) * δ ≤ 1 / 4 := by
      have hmul : (C : ℝ) * δ = 1 / 4 := by
        dsimp [δ]; have hCne : (C : ℝ) ≠ 0 := by positivity
        field_simp
      nlinarith only [hmul, hδpos]
    have hmul_B : ((C : ℝ) - 1) * (B.card : ℝ) ≤ (1 / 4 : ℝ) * (S.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_le (by linarith only [hCpos] : (0 : ℝ) ≤ (C : ℝ) - 1)
      have h2 : ((C : ℝ) - 1) * (δ * (S.card : ℝ)) = (((C : ℝ) - 1) * δ) * (S.card : ℝ) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCδ hSpos_r.le)
    linarith only [hsum_eq, hmul_B]
  have hlog_pow : ((p - 1 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ m < (2 : ℝ) ^ m := by
    have hp_lt : (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) p
    have hm1 : ((p - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) := by
      have : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.sub_lt hp.pos Nat.zero_lt_one
      exact this.trans hp_lt
    have hm2 : (2 : ℝ) ^ (Nat.log 2 p + 1) ≤ (8 / 5 : ℝ) ^ m := by
      have hm_eq : m = 2 * (Nat.log 2 p + 1) := by dsimp [m]; ring
      rw [hm_eq, pow_mul]
      refine pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (8 / 5 : ℝ) ^ 2) _
    have hm_lt : ((p - 1 : ℕ) : ℝ) < (8 / 5 : ℝ) ^ m := hm1.trans_le hm2
    calc ((p - 1 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ m
        < (8 / 5 : ℝ) ^ m * (5 / 4 : ℝ) ^ m := mul_lt_mul_of_pos_right hm_lt (by positivity)
      _ = ((8 / 5 : ℝ) * (5 / 4 : ℝ)) ^ m := (mul_pow _ _ m).symm
      _ = (2 : ℝ) ^ m := by norm_num
  let T : Type := { t : ℕ // t ∈ S }
  have hTcard : Fintype.card T = S.card := Fintype.card_coe S
  have hsum_all :
      (∑ k : Fin m → T, ∑ r ∈ S, ∏ i : Fin m, W r (k i).1) <
        ((Fintype.card (Fin m → T) : ℕ) : ℝ) * (2 : ℝ) ^ m := by
    rw [Finset.sum_comm]
    have hr_bound : ∀ r ∈ S,
        (∑ k : Fin m → T, ∏ i : Fin m, W r (k i).1) ≤ ((S.card : ℝ) * (5 / 4 : ℝ)) ^ m := by
      intro r hr
      have hprod : (∑ k : Fin m → T, ∏ i : Fin m, W r (k i).1) =
          ∏ _i : Fin m, ∑ t : T, W r t.1 :=
        (Fintype.prod_sum fun (_ : Fin m) (t : T) => W r t.1).symm
      rw [hprod]
      have htsum : (∑ t : T, W r t.1) = ∑ t ∈ S, W r t := Finset.sum_coe_sort S (fun t => W r t)
      rw [htsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hW_nn r t) (havg_r r hr) m
    have hsum1 := Finset.sum_le_sum hr_bound
    rw [Finset.sum_const, nsmul_eq_mul, hScard] at hsum1
    have hcard_fun : ((Fintype.card (Fin m → T) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, hTcard, hScard, Nat.cast_pow]
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by rw [← hScard]; exact hSpos_r
    calc (∑ r ∈ S, ∑ k : Fin m → T, ∏ i : Fin m, W r (k i).1)
        ≤ ((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * (5 / 4 : ℝ)) ^ m := hsum1
      _ = ((p - 1 : ℕ) : ℝ) ^ m * (((p - 1 : ℕ) : ℝ) * (5 / 4 : ℝ) ^ m) := by
            rw [mul_pow]; ring
      _ < ((p - 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ m :=
            mul_lt_mul_of_pos_left hlog_pow (pow_pos hp1_pos m)
      _ = ((Fintype.card (Fin m → T) : ℕ) : ℝ) * (2 : ℝ) ^ m := by rw [hcard_fun]
  have hex_k : ∃ k : Fin m → T, (∑ r ∈ S, ∏ i : Fin m, W r (k i).1) < (2 : ℝ) ^ m := by
    by_contra hall; push Not at hall
    have hge : ((Fintype.card (Fin m → T) : ℕ) : ℝ) * (2 : ℝ) ^ m ≤
        ∑ k : Fin m → T, ∑ r ∈ S, ∏ i : Fin m, W r (k i).1 := by
      calc ((Fintype.card (Fin m → T) : ℕ) : ℝ) * (2 : ℝ) ^ m
          = ∑ _k : Fin m → T, (2 : ℝ) ^ m := by simp
        _ ≤ ∑ k : Fin m → T, ∑ r ∈ S, ∏ i : Fin m, W r (k i).1 := Finset.sum_le_sum fun k _ => hall k
    linarith only [hge, hsum_all]
  obtain ⟨kT, hkT⟩ := hex_k
  refine ⟨fun i => (kT i).1, fun i => Finset.mem_Ico.mp (kT i).2, fun r hr1 hrp => ?_⟩
  have hrS : r ∈ S := Finset.mem_Ico.mpr ⟨hr1, hrp⟩
  have hsingle : (∏ i : Fin m, W r (kT i).1) ≤ ∑ r' ∈ S, ∏ i : Fin m, W r' (kT i).1 :=
    Finset.single_le_sum (fun r' _ => Finset.prod_nonneg fun i _ => hW_nn r' (kT i).1) hrS
  have hlt2m : (∏ i : Fin m, W r (kT i).1) < (2 : ℝ) ^ m := hsingle.trans_lt hkT
  let badIdx := (Finset.univ : Finset (Fin m)).filter (fun i => badU ((r * (kT i).1) % p))
  have hprod_eq : (∏ i : Fin m, W r (kT i).1) = (2 : ℝ) ^ (K * badIdx.card) := by
    have hpt : ∀ i : Fin m, W r (kT i).1 = if i ∈ badIdx then (C : ℝ) else 1 := fun i => by
      by_cases hi : badU ((r * (kT i).1) % p)
      · simp [W, badIdx, hi]
      · simp [W, badIdx, hi]
    rw [Finset.prod_congr rfl fun i _ => hpt i, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hCeq : (C : ℝ) = (2 : ℝ) ^ K := by dsimp [C]; norm_cast
    rw [hCeq, ← pow_mul]
  rw [hprod_eq] at hlt2m
  have hkm : K * badIdx.card < m := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (K * badIdx.card) :=
      pow_le_pow_right₀ (by norm_num) hge
    linarith only [hlt2m, this]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  have hfrac : (badIdx.card : ℝ) / (m : ℝ) ≤ ε / 2 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hKge : 2 / ε ≤ (K : ℝ) := (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith only [])
    have hKeps : 2 ≤ (K : ℝ) * ε := (div_le_iff₀ hε0).mp hKge
    have h1 : (K : ℝ) * (badIdx.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
    calc (badIdx.card : ℝ) / (m : ℝ)
        ≤ 1 / (K : ℝ) := by rw [div_le_div_iff₀ hm_pos hKpos]; nlinarith only [h1]
      _ ≤ ε / 2 := by rw [div_le_div_iff₀ hKpos (by norm_num)]; nlinarith only [hKeps]
  have hcos_spec := modpAmplifyExp_spec ε hε0 hε1
  have hδle : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hCpos]
  have hφpi : φ₀ ≤ Real.pi / 2 := by
    dsimp [φ₀]; nlinarith only [Real.pi_pos, hδle]
  have hgood_term : ∀ i : Fin m, i ∉ badIdx →
      (Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ (2 * d) ≤ ε / 2 := by
    intro i hi
    have hnot : ¬ badU ((r * (kT i).1) % p) := by
      simpa [badIdx] using hi
    dsimp [badU] at hnot; push Not at hnot
    let qdiv : ℕ := (r * (kT i).1) / p
    let u : ℕ := (r * (kT i).1) % p
    have hde : r * (kT i).1 = u + qdiv * p := by
      have := Nat.div_add_mod (r * (kT i).1) p
      dsimp [u, qdiv]; linarith only [this]
    have hang : Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p =
        Real.pi * (u : ℝ) / p + (qdiv : ℝ) * Real.pi := by
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hde_r : (r : ℝ) * ((kT i).1 : ℝ) = (u : ℝ) + (qdiv : ℝ) * (p : ℝ) := by
        exact_mod_cast hde
      calc Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p
          = Real.pi * ((r : ℝ) * ((kT i).1 : ℝ)) / p := by ring
        _ = Real.pi * ((u : ℝ) + (qdiv : ℝ) * (p : ℝ)) / p := by rw [hde_r]
        _ = Real.pi * (u : ℝ) / p + (qdiv : ℝ) * Real.pi := by field_simp
    have hsq_eq : (Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ 2 =
        (Real.cos (Real.pi * (u : ℝ) / p)) ^ 2 := by
      rw [hang, cos_sq_add_nat_mul_pi]
    have hφlo : φ₀ ≤ Real.pi * (u : ℝ) / p := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      dsimp [φ₀]; rw [le_div_iff₀ hp0]
      nlinarith only [Real.pi_pos, hnot.1]
    have hφhi : Real.pi * (u : ℝ) / p ≤ Real.pi - φ₀ := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      dsimp [φ₀]; rw [div_le_iff₀ hp0]
      nlinarith only [Real.pi_pos, hnot.2]
    have habs : |Real.cos (Real.pi * (u : ℝ) / p)| ≤ Real.cos φ₀ :=
      cos_abs_le_of_mem_Icc (by positivity) hφpi hφlo hφhi
    have hsq_le : (Real.cos (Real.pi * (u : ℝ) / p)) ^ 2 ≤ Real.cos φ₀ ^ 2 := by
      rw [← sq_abs (Real.cos (Real.pi * (u : ℝ) / p))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ (2 * d)
        = ((Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ 2) ^ d := by rw [← pow_mul]
      _ = ((Real.cos (Real.pi * (u : ℝ) / p)) ^ 2) ^ d := by rw [hsq_eq]
      _ ≤ (Real.cos φ₀ ^ 2) ^ d := pow_le_pow_left₀ (sq_nonneg _) hsq_le d
      _ = Real.cos φ₀ ^ (2 * d) := by rw [← pow_mul]
      _ ≤ ε / 2 := hcos_spec
  have hterm_le : ∀ i : Fin m,
      (Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ (2 * d) ≤
        if i ∈ badIdx then 1 else ε / 2 := by
    intro i; by_cases hi : i ∈ badIdx
    · simp only [hi, ite_true, pow_mul]
      have h1 : Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p) ^ 2 ≤ 1 :=
        Real.cos_sq_le_one _
      exact pow_le_one₀ (sq_nonneg _) h1
    · simp only [hi, ite_false]; exact hgood_term i hi
  calc ((1 : ℝ) / m) * ∑ i : Fin m, (Real.cos (Real.pi * (r : ℝ) * ((kT i).1 : ℝ) / p)) ^ (2 * d)
      ≤ ((1 : ℝ) / m) * ∑ i : Fin m, (if i ∈ badIdx then (1 : ℝ) else ε / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_le i) (by positivity)
    _ ≤ ((1 : ℝ) / m) * (badIdx.card + (m : ℝ) * (ε / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hite : ∀ i : Fin m, (if i ∈ badIdx then (1 : ℝ) else ε / 2) ≤
              (if i ∈ badIdx then 1 else 0) + ε / 2 := fun i => by
            by_cases hi : i ∈ badIdx <;> simp [hi]; linarith only [hε0]
          calc ∑ i : Fin m, (if i ∈ badIdx then (1 : ℝ) else ε / 2)
              ≤ ∑ i : Fin m, ((if i ∈ badIdx then (1 : ℝ) else 0) + ε / 2) :=
                  Finset.sum_le_sum fun i _ => hite i
            _ = (badIdx.card : ℝ) + (m : ℝ) * (ε / 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = (badIdx.card : ℝ) / (m : ℝ) + ε / 2 := by field_simp
    _ ≤ ε / 2 + ε / 2 := by linarith only [hfrac]
    _ = ε := by ring

/-- **Ambainis–Freivalds `MOD_p` `O_ε(log p)` succinctness:** for every error bound `ε ∈ (0, 1 / 2)`
there exists a constant `C` (independent of `p`) such that every prime language `MOD_p` is
recognized by an `MO-1QFA` with at most `C * (Nat.log 2 p + 1)` states, exact probability `1`
on `MOD_p`, and acceptance probability at most `ε` outside `MOD_p`. -/
theorem mo1qfa_modLang_succinct (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
      ∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
        M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
          (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
          (∀ w ∉ modLang p, M.acceptanceWeight w ≤ ε) ∧
          n ≤ C * (Nat.log 2 p + 1) := by
  let d : ℕ := modpAmplifyExp ε hε0 hε1
  refine ⟨2 * 2 ^ d, fun p hp => ?_⟩
  let m : ℕ := 2 * Nat.log 2 p + 2
  obtain ⟨k, _, hk_avg⟩ := exists_good_freq_tuple hp hε0 hε1
  let Q₀ : Type := Fin m × (Fin d → Fin 2)
  let zeroVec : Fin d → Fin 2 := fun _ => 0
  let q₀ : Q₀ := (⟨0, by dsimp [m]; omega⟩, zeroVec)
  have hm_pos : 0 < (m : ℝ) := by dsimp [m]; positivity
  let r₀ : Q₀ → ℝ := fun p => if p.2 = zeroVec then 1 / Real.sqrt m else 0
  have hr₀_0 : 0 ≤ r₀ q₀ := by dsimp [r₀, q₀]; simp only [ite_true]; positivity
  have hr₀_1 : ∑ x : Q₀, r₀ x ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m, (∑ x : Fin d → Fin 2, r₀ (i, x) ^ 2) = 1 / (m : ℝ) := by
      intro i
      rw [Finset.sum_eq_single zeroVec (fun x _ hx => by simp [r₀, hx]) (by simp)]
      simp [r₀, Real.sq_sqrt hm_pos.le]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let prep := householderPrepare q₀ r₀ hr₀_0 hr₀_1
  let rotBlock : Fin m → Matrix.unitaryGroup (Fin d → Fin 2) ℂ := fun i =>
    tensorPowerUnitary d (rotUnitary (Real.pi * (k i : ℝ) / p))
  let step : TapeSymbol Unit → Matrix.unitaryGroup Q₀ ℂ
    | Sum.inr false => prep.1
    | Sum.inl () => blockDiagFamily rotBlock
    | Sum.inr true => 1
  let accept : Finset Q₀ := Finset.univ.image (fun i : Fin m => (i, zeroVec))
  let M₀ : OneWayQFA Q₀ Unit := ⟨q₀, .measureOnce step accept⟩
  have hwt : ∀ w : List Unit, M₀.acceptanceWeight w =
      ((1 : ℝ) / m) *
        ∑ i : Fin m, (Real.cos (Real.pi * (w.length : ℝ) * (k i : ℝ) / p)) ^ (2 * d) := by
    intro w
    have hw_rep : w = List.replicate w.length () := by
      induction w with | nil => rfl | cons a w ih => cases a; simp [List.replicate_succ]; exact ih
    let j : ℕ := w.length
    have hmw : markedWord w = [Sum.inr false] ++ (List.replicate j ()).map Sum.inl ++ [Sum.inr true] := by
      conv_lhs => rw [hw_rep]
      simp [markedWord, j]
    have hstart : moRun step (basisKet q₀) [Sum.inr false] =
        fun p : Q₀ => ((if p.2 = zeroVec then (1 / Real.sqrt m : ℝ) else 0 : ℝ) : ℂ) := by
      change prep.1.val *ᵥ basisKet q₀ = _
      rw [prep.2]
    have hstart_sep : (fun p : Q₀ => ((if p.2 = zeroVec then (1 / Real.sqrt m : ℝ) else 0 : ℝ) : ℂ)) =
        fun p : Q₀ => ((1 / Real.sqrt m : ℝ) : ℂ) * basisKet zeroVec p.2 := by
      ext ⟨i, x⟩; by_cases hx : x = zeroVec <;> simp [basisKet, hx]
    have hmid : moRun step (basisKet q₀) ([Sum.inr false] ++ (List.replicate j ()).map Sum.inl) =
        fun p : Q₀ => ((1 / Real.sqrt m : ℝ) : ℂ) *
          (((rotBlock p.1 ^ j).val *ᵥ basisKet zeroVec) p.2) := by
      rw [moRun_append, hstart, hstart_sep, moRun_replicate_inl]
      ext ⟨i, x⟩
      exact blockDiagFamily_pow_mulVec rotBlock j (fun _ => ((1 / Real.sqrt m : ℝ) : ℂ))
        (fun _ => basisKet zeroVec) i x
    have hend : moRun step (basisKet q₀) (markedWord w) =
        fun p : Q₀ => ((1 / Real.sqrt m : ℝ) : ℂ) *
          (((rotBlock p.1 ^ j).val *ᵥ basisKet zeroVec) p.2) := by
      rw [hmw, moRun_append, hmid]
      simp [moRun, step]
    have hacc_eq : M₀.acceptanceWeight w =
        subsetWeight accept (moRun step (basisKet q₀) (markedWord w)) := rfl
    rw [hacc_eq, hend, subsetWeight]
    have hinj_img : Function.Injective (fun i : Fin m => (i, zeroVec)) := fun a b h => (Prod.ext_iff.mp h).1
    rw [Finset.sum_image (fun a _ b _ h => hinj_img h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : ((rotBlock i ^ j).val *ᵥ basisKet zeroVec) zeroVec =
        ((Real.cos (Real.pi * (j : ℝ) * (k i : ℝ) / p) ^ d : ℝ) : ℂ) := by
      change ((tensorPowerUnitary d (rotUnitary (Real.pi * (k i : ℝ) / p)) ^ j).val *ᵥ
        basisKet zeroVec) zeroVec = _
      rw [tensorPowerUnitary_pow, tensorPowerUnitary_mulVec_zero, rotUnitary_pow]
      simp only [rotUnitary, Matrix.of_apply, Matrix.cons_val_zero]
      norm_cast
      congr 2; ring
    have hcos_sq : (Real.cos (Real.pi * (j : ℝ) * (k i : ℝ) / p) ^ d) *
        (Real.cos (Real.pi * (j : ℝ) * (k i : ℝ) / p) ^ d) =
        Real.cos (Real.pi * (j : ℝ) * (k i : ℝ) / p) ^ (2 * d) := by
      rw [← pow_add, two_mul]
    rw [hcoord, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      div_mul_div_comm, Real.mul_self_sqrt hm_pos.le, hcos_sq]
    ring
  let e := Fintype.equivFin Q₀
  let n := Fintype.card Q₀
  let M := reindexOneWayQFA e M₀
  have hncard : n = m * 2 ^ d := by
    simp [n, Q₀, Fintype.card_prod, Fintype.card_fin]
  have hw_one : ∀ w : List Unit, w ∈ modLang p → M.acceptanceWeight w = 1 := by
    intro w hw
    have hdiv : p ∣ w.length := hw
    rw [reindexOneWayQFA_acceptanceWeight, hwt]
    obtain ⟨q, hq⟩ := hdiv
    have hterm : ∀ i : Fin m,
        (Real.cos (Real.pi * (w.length : ℝ) * (k i : ℝ) / p)) ^ (2 * d) = 1 := fun i => by
      have hang : Real.pi * (w.length : ℝ) * (k i : ℝ) / p =
          0 + ((q * k i : ℕ) : ℝ) * Real.pi := by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hqr : (w.length : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hqr]; push_cast; field_simp; ring
      rw [pow_mul, hang, cos_sq_add_nat_mul_pi, Real.cos_zero, one_pow, one_pow]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  have hw_out : ∀ w : List Unit, w ∉ modLang p → M.acceptanceWeight w ≤ ε := by
    intro w hw
    have hndiv : ¬ p ∣ w.length := hw
    rw [reindexOneWayQFA_acceptanceWeight, hwt]
    let r : ℕ := w.length % p
    have hr1 : 1 ≤ r := by
      by_contra h0; exact hndiv (Nat.dvd_of_mod_eq_zero (by omega))
    have hrp : r < p := Nat.mod_lt _ hp.pos
    have hde : w.length = r + (w.length / p) * p := by
      have := Nat.div_add_mod w.length p
      dsimp [r]; linarith
    have hcos_eq : ∀ i : Fin m,
        (Real.cos (Real.pi * (w.length : ℝ) * (k i : ℝ) / p)) ^ (2 * d) =
          (Real.cos (Real.pi * (r : ℝ) * (k i : ℝ) / p)) ^ (2 * d) := fun i => by
      have hang : Real.pi * (w.length : ℝ) * (k i : ℝ) / p =
          Real.pi * (r : ℝ) * (k i : ℝ) / p + (((w.length / p) * k i : ℕ) : ℝ) * Real.pi := by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hde_r : (w.length : ℝ) = (r : ℝ) + ((w.length / p : ℕ) : ℝ) * (p : ℝ) := by
          exact_mod_cast hde
        rw [hde_r]; push_cast; field_simp
      rw [pow_mul, hang, cos_sq_add_nat_mul_pi, ← pow_mul]
    simp_rw [hcos_eq]
    exact hk_avg r hr1 hrp
  refine ⟨n, M, reindexOneWayQFA_isMeasureOnce e M₀ ⟨_, _, rfl⟩,
    ⟨ε, hε0.le, hε1, fun w hw => by rw [hw_one w hw]; linarith, hw_out⟩,
    hw_one, hw_out, ?_⟩
  rw [hncard]
  calc m * 2 ^ d = (2 * 2 ^ d) * (Nat.log 2 p + 1) := by dsimp [m]; ring
    _ ≤ (2 * 2 ^ d) * (Nat.log 2 p + 1) := le_rfl

/-! ## Section 4: Classical `≥ p` Lower Bounds (`1DFA` and Isolated-Cut-Point `1PFA`) -/

/-- Any finite `DFA Unit Q` recognizing `modLang p` (`p > 0`) must have at least `p` states. -/
theorem dfa_modLang_card_ge {p : ℕ} (hp : 0 < p) {Q : Type*} [Fintype Q]
    (D : DFA Unit Q) (hacc : D.accepts = modLang p) :
    p ≤ Fintype.card Q := by
  let f : Fin p → Q := fun i => D.evalFrom D.start (List.replicate i.1 ())
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1
    · exact this hp D hacc hij.symm (Ne.symm hne) (by omega)
    let v : List Unit := List.replicate (p - i.1) ()
    have hi_mem : List.replicate i.1 () ++ v ∈ modLang p := by
      show p ∣ (List.replicate i.1 () ++ v).length
      simp [v, show i.1 + (p - i.1) = p by omega]
    have heval_eq : D.eval (List.replicate i.1 () ++ v) = D.eval (List.replicate j.1 () ++ v) := by
      simp only [DFA.eval, dfa_evalFrom_append]
      change D.evalFrom (f i) v = D.evalFrom (f j) v
      rw [hij]
    have hj_mem : List.replicate j.1 () ++ v ∈ modLang p := by
      rw [← hacc, DFA.mem_accepts, ← heval_eq, ← DFA.mem_accepts, hacc]
      exact hi_mem
    have hdvd : p ∣ j.1 + (p - i.1) := by
      have hp_dvd : p ∣ (List.replicate j.1 () ++ v).length := hj_mem
      simpa [v] using hp_dvd
    have hdiff : j.1 + (p - i.1) = p + (j.1 - i.1) := by omega
    rw [hdiff, Nat.dvd_add_self_left] at hdvd
    have := Nat.le_of_dvd (by omega : 0 < j.1 - i.1) hdvd
    omega
  simpa using Fintype.card_le_of_injective f hinj

/-- A prime `p` dividing `Nat.lcm a b` divides either `a` or `b`. -/
theorem prime_dvd_lcm {p a b : ℕ} (hp : Nat.Prime p) (h : p ∣ Nat.lcm a b) :
    p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp (h.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)))

/-- If `p` is prime and divides no element of `s : Finset ℕ`, then `p` does not divide `s.lcm id`. -/
theorem prime_not_dvd_finset_lcm {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (hs : ∀ x ∈ s, ¬ p ∣ x) : ¬ p ∣ s.lcm id := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert a s _ ih =>
      rw [Finset.lcm_insert]
      intro hdvd
      rcases prime_dvd_lcm hp hdvd with ha | hrest
      · exact hs a (Finset.mem_insert_self a s) ha
      · exact ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) hrest

/-- For any prime `p` and `n < p`, `p` does not divide `lcmUpTo n`. -/
theorem prime_not_dvd_lcmUpTo {p n : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    ¬ p ∣ lcmUpTo n := by
  refine prime_not_dvd_finset_lcm hp (Finset.Icc 1 n) fun x hx hdvd => ?_
  rw [Finset.mem_Icc] at hx
  have := Nat.le_of_dvd hx.1 hdvd
  omega

/-- Every integer in `[1, n]` divides `lcmUpTo n`. -/
theorem dvd_lcmUpTo {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) : d ∣ lcmUpTo n :=
  Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.mpr ⟨hd1, hdn⟩)

/-- `lcmUpTo n` is strictly positive for all `n`. -/
theorem lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [lcmUpTo, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨x, hx, hx0⟩ := h0
  rw [Finset.mem_Icc] at hx
  have : x = 0 := hx0
  omega

/-- Two-generator Schur lemma: any additively closed predicate holding at positive `a, b` holds for
all sufficiently large multiples of `Nat.gcd a b`. -/
theorem schur_two {P : ℕ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hPa : P a) (hPb : P b) :
    ∃ K : ℕ, ∀ m ≥ K, P (m * Nat.gcd a b) := by
  have hmul : ∀ c x : ℕ, P x → P (c * x) := fun c x hx => by
    induction c with
    | zero => simpa using h0
    | succ c ih => rw [Nat.succ_mul]; exact hadd _ _ ih hx
  let g := Nat.gcd a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  let b' := b / g
  have hbb' : b' * g = b := Nat.div_mul_cancel hgb
  have hb'pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hgb) hgpos
  let t : ℤ := |Int.gcdA a b| + |Int.gcdB a b| + 1
  have hua0 : 0 ≤ Int.gcdA a b + t * (b : ℤ) := by
    have h1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have h2 : |Int.gcdA a b| + 1 ≤ t := by dsimp [t]; linarith [abs_nonneg (Int.gcdB a b)]
    nlinarith [neg_le_abs (Int.gcdA a b), abs_nonneg (Int.gcdA a b)]
  have hvb0 : 0 ≤ t * (a : ℤ) - Int.gcdB a b := by
    have h1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have h2 : |Int.gcdB a b| + 1 ≤ t := by dsimp [t]; linarith [abs_nonneg (Int.gcdA a b)]
    nlinarith [le_abs_self (Int.gcdB a b), abs_nonneg (Int.gcdB a b)]
  let u : ℕ := (Int.gcdA a b + t * (b : ℤ)).toNat
  let v : ℕ := (t * (a : ℤ) - Int.gcdB a b).toNat
  have hbez : u * a = v * b + g := by
    have hu_eq : (u : ℤ) = Int.gcdA a b + t * (b : ℤ) := Int.toNat_of_nonneg hua0
    have hv_eq : (v : ℤ) = t * (a : ℤ) - Int.gcdB a b := Int.toNat_of_nonneg hvb0
    have hgcd := Int.gcd_eq_gcd_ab a b
    have hnat : ((a : ℤ).gcd (b : ℤ) : ℕ) = Nat.gcd a b := Int.gcd_natCast_natCast a b
    zify
    calc (u : ℤ) * (a : ℤ) = (Int.gcdA a b + t * (b : ℤ)) * (a : ℤ) := by rw [hu_eq]
      _ = (t * (a : ℤ) - Int.gcdB a b) * (b : ℤ) + ((a : ℤ) * Int.gcdA a b + (b : ℤ) * Int.gcdB a b) := by ring
      _ = (v : ℤ) * (b : ℤ) + (g : ℤ) := by
            dsimp only [g]; rw [hv_eq, ← hgcd, hnat]
  refine ⟨b' * b' * v, fun m hm => ?_⟩
  let q := m / b'
  let r := m % b'
  have hrlt : r < b' := Nat.mod_lt m hb'pos
  have hqv : b' * v ≤ q := (Nat.le_div_iff_mul_le hb'pos).mpr (by nlinarith)
  have hrv : r * v ≤ q := le_trans (Nat.mul_le_mul_right v hrlt.le) hqv
  have hmeq : m * g = (r * u) * a + (q - r * v) * b := by
    have hdm : q * b' + r = m := by rw [mul_comm]; exact Nat.div_add_mod m b'
    zify [hrv]
    have hbb'_z : (b' : ℤ) * (g : ℤ) = (b : ℤ) := by exact_mod_cast hbb'
    have hbez_z : (u : ℤ) * (a : ℤ) = (v : ℤ) * (b : ℤ) + (g : ℤ) := by exact_mod_cast hbez
    have hdm_z : (q : ℤ) * (b' : ℤ) + (r : ℤ) = (m : ℤ) := by exact_mod_cast hdm
    calc (m : ℤ) * (g : ℤ)
        = ((q : ℤ) * (b' : ℤ) + (r : ℤ)) * (g : ℤ) := by rw [hdm_z]
      _ = (q : ℤ) * ((b' : ℤ) * (g : ℤ)) + (r : ℤ) * (g : ℤ) := by ring
      _ = (q : ℤ) * (b : ℤ) + (r : ℤ) * ((u : ℤ) * (a : ℤ) - (v : ℤ) * (b : ℤ)) := by rw [hbb'_z, hbez_z]; ring
      _ = ((r : ℤ) * (u : ℤ)) * (a : ℤ) + ((q : ℤ) - (r : ℤ) * (v : ℤ)) * (b : ℤ) := by ring
  rw [hmeq]
  exact hadd _ _ (hmul (r * u) a hPa) (hmul (q - r * v) b hPb)

/-- Multi-generator Schur theorem: for any nonempty finite set `F` of positive integers satisfying
an additively closed predicate `P`, all sufficiently large multiples of `F.gcd id` satisfy `P`. -/
theorem schur_finset {P : ℕ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (F : Finset ℕ) (hne : F.Nonempty) (hF : ∀ x ∈ F, 0 < x ∧ P x) :
    ∃ K : ℕ, ∀ m ≥ K, P (m * F.gcd id) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a F ha ih =>
      by_cases hFe : F.Nonempty
      · obtain ⟨K_F, hK_F⟩ := ih hFe fun x hx => hF x (Finset.mem_insert_of_mem hx)
        have haF := hF a (Finset.mem_insert_self a F)
        let K' := K_F * a + 1
        have hK'_ge : K' ≥ K_F := by dsimp [K']; nlinarith [haF.1]
        have hPK' : P (K' * F.gcd id) := hK_F K' hK'_ge
        have hgcd_pos : 0 < F.gcd id := by
          rw [Nat.pos_iff_ne_zero]
          intro hz
          obtain ⟨y, hy⟩ := hFe
          have hypos := (hF y (Finset.mem_insert_of_mem hy)).1
          have hy0 : y = 0 := (Finset.gcd_eq_zero_iff.mp hz) y hy
          omega
        have hcop : Nat.Coprime a K' := by
          dsimp [K']
          exact Nat.coprime_of_dvd fun q hq hqa hqK => by
            have h1 : q ∣ K_F * a + 1 - K_F * a := Nat.dvd_sub hqK (dvd_mul_of_dvd_right hqa K_F)
            rw [Nat.add_sub_cancel_left] at h1
            exact hq.not_dvd_one h1
        have hgcd_eq : Nat.gcd a (K' * F.gcd id) = (insert a F).gcd id := by
          rw [Finset.gcd_insert]
          change Nat.gcd a (K' * F.gcd id) = Nat.gcd (id a) (F.gcd id)
          simp only [id_eq]
          rw [Nat.gcd_comm a (K' * F.gcd id), hcop.symm.gcd_mul_left_cancel (F.gcd id),
            Nat.gcd_comm]
        obtain ⟨K₂, hK₂⟩ := schur_two h0 hadd haF.1 (mul_pos (by dsimp [K']; omega) hgcd_pos)
          haF.2 hPK'
        refine ⟨K₂, fun m hm => ?_⟩
        rw [← hgcd_eq]
        exact hK₂ m hm
      · rw [Finset.not_nonempty_iff_eq_empty] at hFe
        subst hFe
        have haF := hF a (Finset.mem_insert_self a ∅)
        have hmul : ∀ k : ℕ, P (k * a) := fun k => by
          induction k with
          | zero => simpa using h0
          | succ k ihk => rw [Nat.succ_mul]; exact hadd _ _ ihk haF.2
        refine ⟨1, fun m _ => ?_⟩
        have heq : (insert a ∅ : Finset ℕ).gcd id = a := by simp
        rw [heq]
        exact hmul m

/-- Every power of a row-stochastic matrix is row-stochastic. -/
theorem stochastic_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M) (k : ℕ) :
    IsRowStochastic (M ^ k) := by
  induction k with
  | zero => simpa using stochastic_one n
  | succ k ih => rw [pow_succ]; exact stochastic_mul ih hM

/-- Product of `M^k` over `k = transWord (replicate k ())`. -/
theorem pfa_transWord_replicate_unit {n : ℕ} (A : PFA n Unit) (k : ℕ) :
    A.transWord (List.replicate k ()) = A.trans () ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, PFA.transWord_cons, ih, pow_succ']

/-- Positive-walk multiplication: `(M^a)_{i,r} > 0` and `(M^b)_{r,j} > 0` implies `(M^{a+b})_{i,j} > 0`. -/
theorem matrix_pow_pos_trans {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {a b : ℕ} {i r j : Fin n} (ha : 0 < (M ^ a) i r) (hb : 0 < (M ^ b) r j) :
    0 < (M ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  have hnonneg : ∀ t : Fin n, 0 ≤ (M ^ a) i t * (M ^ b) t j := fun t =>
    mul_nonneg ((stochastic_pow hM a).1 i t) ((stochastic_pow hM b).1 t j)
  exact lt_of_lt_of_le (mul_pos ha hb) (Finset.single_le_sum (fun t _ => hnonneg t) (Finset.mem_univ r))

/-- A subset `S ⊆ Fin n` is out-closed under `M` iff positive transitions from `S` land in `S`. -/
def OutClosed {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j : Fin n, 0 < M i j → j ∈ S

/-- Out-closedness is preserved by all matrix powers `M ^ k`. -/
theorem outClosed_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {S : Finset (Fin n)} (hS : OutClosed M S) (k : ℕ) :
    ∀ i ∈ S, ∀ j : Fin n, 0 < (M ^ k) i j → j ∈ S := by
  induction k with
  | zero =>
      intro i hi j hj
      by_cases hij : i = j
      · rwa [← hij]
      · simp [hij] at hj
  | succ k ih =>
      intro i hi j hj
      rw [pow_succ, Matrix.mul_apply] at hj
      have hnonneg : ∀ r : Fin n, 0 ≤ (M ^ k) i r * M r j := fun r =>
        mul_nonneg ((stochastic_pow hM k).1 i r) (hM.1 r j)
      have hex : ∃ r : Fin n, 0 < (M ^ k) i r * M r j := by
        by_contra hall; push Not at hall
        have : ∑ r : Fin n, (M ^ k) i r * M r j ≤ 0 := Finset.sum_nonpos fun r _ => hall r
        linarith
      obtain ⟨r, hr⟩ := hex
      have hkr : 0 < (M ^ k) i r := by
        by_contra hle
        have h0 : (M ^ k) i r = 0 := le_antisymm (not_lt.mp hle) ((stochastic_pow hM k).1 i r)
        rw [h0, zero_mul] at hr; exact lt_irrefl 0 hr
      have hrj : 0 < M r j := by
        by_contra hle
        have h0 : M r j = 0 := le_antisymm (not_lt.mp hle) (hM.1 r j)
        rw [h0, mul_zero] at hr; exact lt_irrefl 0 hr
      exact hS r (ih i hi r hkr) j hrj

/-- Out-closed sets retain unit row sums inside `S` for every power `M^k`. -/
theorem outClosed_sum_eq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {S : Finset (Fin n)} (hS : OutClosed M S) (k : ℕ) {i : Fin n} (hi : i ∈ S) :
    ∑ j ∈ S, (M ^ k) i j = 1 := by
  have hout : ∀ j ∉ S, (M ^ k) i j = 0 := fun j hj =>
    le_antisymm (not_lt.mp fun hpos => hj (outClosed_pow hM hS k i hi j hpos))
      ((stochastic_pow hM k).1 i j)
  calc ∑ j ∈ S, (M ^ k) i j
      = ∑ j ∈ S, (M ^ k) i j + ∑ j ∈ Sᶜ, (M ^ k) i j := by
          rw [Finset.sum_eq_zero (fun j hj => hout j (Finset.mem_compl.mp hj)), add_zero]
    _ = ∑ j : Fin n, (M ^ k) i j := Finset.sum_add_sum_compl S _
    _ = 1 := (stochastic_pow hM k).2 i

/-- Minimal nonempty out-closed subset (recurrent communicating class) of a finite Markov matrix. -/
def MinOC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ OutClosed M S ∧ ∀ T : Finset (Fin n), T.Nonempty → OutClosed M T → T ⊆ S → T = S

/-- Every nonempty out-closed subset contains a minimal nonempty out-closed subset. -/
theorem exists_minOC_subset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hS : OutClosed M S) :
    ∃ T : Finset (Fin n), MinOC M T ∧ T ⊆ S := by
  induction hk : S.card using Nat.strong_induction_on generalizing S with | _ c ih =>
    by_cases hmin : ∀ T : Finset (Fin n), T.Nonempty → OutClosed M T → T ⊆ S → T = S
    · exact ⟨S, ⟨hne, hS, hmin⟩, Finset.Subset.rfl⟩
    · push Not at hmin
      obtain ⟨T₀, hT₀ne, hT₀oc, hT₀sub, hT₀ne_eq⟩ := hmin
      have hss : T₀ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hT₀sub, hT₀ne_eq⟩
      have hlt : T₀.card < c := hk ▸ Finset.card_lt_card hss
      obtain ⟨T, hTmin, hTT₀⟩ := ih T₀.card hlt T₀ hT₀ne hT₀oc rfl
      exact ⟨T, hTmin, hTT₀.trans hT₀sub⟩

/-- Any two minimal nonempty out-closed sets are either equal or disjoint. -/
theorem minOC_eq_or_disjoint {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {T₁ T₂ : Finset (Fin n)} (h₁ : MinOC M T₁) (h₂ : MinOC M T₂) :
    T₁ = T₂ ∨ Disjoint T₁ T₂ := by
  by_cases hdisj : Disjoint T₁ T₂
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hx₁, hx₂⟩ := hdisj
    have hinter_oc : OutClosed M (T₁ ∩ T₂) := fun i hi j hij =>
      Finset.mem_inter.mpr ⟨h₁.2.1 i (Finset.mem_inter.mp hi).1 j hij,
        h₂.2.1 i (Finset.mem_inter.mp hi).2 j hij⟩
    have heq₁ : T₁ ∩ T₂ = T₁ :=
      h₁.2.2 (T₁ ∩ T₂) ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩ hinter_oc Finset.inter_subset_left
    have heq₂ : T₁ ∩ T₂ = T₂ :=
      h₂.2.2 (T₁ ∩ T₂) ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩ hinter_oc Finset.inter_subset_right
    exact heq₁.symm.trans heq₂

/-- Inside a minimal out-closed class, every state positively reaches every state in `≥ 1` step. -/
theorem minOC_strongly_connected {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {T : Finset (Fin n)} (hT : MinOC M T) {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < (M ^ k) i j := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun u => ∃ k : ℕ, 1 ≤ k ∧ 0 < (M ^ k) i u
  have hRne : R.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hem
    have hall0 : ∀ u : Fin n, M i u = 0 := fun u => by
      have hnot : ¬ (0 < M i u) := fun hpos => hem u (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, ⟨1, le_rfl, by simpa using hpos⟩⟩)
      exact le_antisymm (not_lt.mp hnot) (hM.1 i u)
    have hsum := hM.2 i
    simp [hall0] at hsum
  have hRoc : OutClosed M R := by
    intro u hu v huv
    rw [Finset.mem_filter] at hu ⊢
    obtain ⟨k, hk1, hkpos⟩ := hu.2
    exact ⟨Finset.mem_univ v, ⟨k + 1, by omega, matrix_pow_pos_trans hM hkpos (by simpa using huv)⟩⟩
  have hRsub : R ⊆ T := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨k, _, hkpos⟩ := hu.2
    exact outClosed_pow hM hT.2.1 k i hi u hkpos
  have hReq : R = T := hT.2.2 R hRne hRoc hRsub
  have hjR : j ∈ R := hReq.symm ▸ hj
  exact (Finset.mem_filter.mp hjR).2

/-- Reachability between states of a `Fin n` stochastic matrix is always witnessed in `< n` steps. -/
theorem reach_lt_card {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {u v : Fin n} (hreach : ∃ t : ℕ, 0 < (M ^ t) u v) :
    ∃ t : ℕ, t < n ∧ 0 < (M ^ t) u v := by
  classical
  let B : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun j => ∃ t ≤ k, 0 < (M ^ t) u j
  have hB0 : u ∈ B 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨0, le_rfl, by simp⟩⟩
  have hBmono : ∀ k, B k ⊆ B (k + 1) := fun k j hj => by
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨t, ht, hpos⟩ := hj.2
    exact ⟨Finset.mem_univ j, ⟨t, by omega, hpos⟩⟩
  have hex_sat : ∃ k < n, B (k + 1) = B k := by
    by_contra hno; push Not at hno
    have hcard_ge : ∀ k ≤ n, k + 1 ≤ (B k).card := by
      intro k hk; induction k with
      | zero => exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, hB0⟩)
      | succ k ih =>
          have hss : B k ⊂ B (k + 1) := Finset.ssubset_iff_subset_ne.mpr
            ⟨hBmono k, fun heq => hno k (by omega) heq.symm⟩
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card hss))
    have hle_n : (B n).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have := hcard_ge n le_rfl
    omega
  obtain ⟨k, hkn, hsat⟩ := hex_sat
  have hBoc : OutClosed M (B k) := by
    intro i hi w hiw
    rw [← hsat, Finset.mem_filter]
    obtain ⟨t, ht, hpos⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨Finset.mem_univ w, ⟨t + 1, by omega, matrix_pow_pos_trans hM hpos (by simpa using hiw)⟩⟩
  have hB_le : ∀ j : ℕ, B 0 ⊆ B j := fun j => by
    induction j with
    | zero => exact Finset.Subset.rfl
    | succ j ih => exact ih.trans (hBmono j)
  obtain ⟨t, ht⟩ := hreach
  have hvBk : v ∈ B k := outClosed_pow hM hBoc t u (hB_le k hB0) v ht
  obtain ⟨t', ht'le, ht'pos⟩ := (Finset.mem_filter.mp hvBk).2
  exact ⟨t', lt_of_le_of_lt ht'le hkn, ht'pos⟩

/-- Every minimal out-closed class has a positive period `d ∈ [1, n]` dividing all self-return
times and achieved for all sufficiently large multiples `m * d`. -/
theorem minOC_period_data {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsRowStochastic M)
    {T : Finset (Fin n)} (hT : MinOC M T) {i₀ : Fin n} (hi₀ : i₀ ∈ T) :
    ∃ d K₀ : ℕ, 1 ≤ d ∧ d ≤ n ∧
      (∀ k : ℕ, 0 < (M ^ k) i₀ i₀ → d ∣ k) ∧
      (∀ m ≥ K₀, 0 < (M ^ (m * d)) i₀ i₀) := by
  have hstep1 : ∃ w : Fin n, 0 < M i₀ w := by
    by_contra hall; push Not at hall
    have hz : ∀ w : Fin n, M i₀ w = 0 := fun w => le_antisymm (hall w) (hM.1 i₀ w)
    have hs := hM.2 i₀
    simp [hz] at hs
  obtain ⟨w, hw⟩ := hstep1
  have hwT : w ∈ T := hT.2.1 i₀ hi₀ w hw
  obtain ⟨k_w, _, hk_w⟩ := minOC_strongly_connected hM hT hwT hi₀
  obtain ⟨t_w, ht_w_lt, ht_w_pos⟩ := reach_lt_card hM ⟨k_w, hk_w⟩
  let k₀ : ℕ := 1 + t_w
  have hk₀_1 : 1 ≤ k₀ := by omega
  have hk₀_n : k₀ ≤ n := by omega
  have hk₀_pos : 0 < (M ^ k₀) i₀ i₀ :=
    matrix_pow_pos_trans hM (a := 1) (b := t_w) (by simpa using hw) ht_w_pos
  let P : ℕ → Prop := fun k => 0 < (M ^ k) i₀ i₀
  have hP0 : P 0 := by simp [P]
  have hPadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => matrix_pow_pos_trans hM ha hb
  let GoodG (g : ℕ) : Prop := ∃ F : Finset ℕ, k₀ ∈ F ∧ (∀ x ∈ F, 1 ≤ x ∧ P x) ∧ F.gcd id = g
  have hexG : ∃ g : ℕ, GoodG g := ⟨k₀, {k₀}, by simp, fun x hx => by
    simp only [Finset.mem_singleton] at hx; subst hx; exact ⟨hk₀_1, hk₀_pos⟩, by simp⟩
  classical
  let d := Nat.find hexG
  obtain ⟨F, hk₀F, hFprop, hFgcd⟩ := Nat.find_spec hexG
  have hd_dvd_k₀ : d ∣ k₀ := by
    dsimp only [d]; rw [← hFgcd]; exact Finset.gcd_dvd hk₀F
  have hd1 : 1 ≤ d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, zero_dvd_iff] at hd_dvd_k₀; omega
  have hdn : d ≤ n := (Nat.le_of_dvd hk₀_1 hd_dvd_k₀).trans hk₀_n
  have hd_dvd : ∀ k : ℕ, P k → d ∣ k := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let F' := insert k F
      have hGood' : GoodG (F'.gcd id) :=
        ⟨F', Finset.mem_insert_of_mem hk₀F, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · exact ⟨hk1, hk⟩
          · exact hFprop x hxF, rfl⟩
      have hge : d ≤ F'.gcd id := Nat.find_min' hexG hGood'
      have hdvd_d : F'.gcd id ∣ d := by
        rw [Finset.gcd_insert, hFgcd]; exact Nat.gcd_dvd_right k d
      have hgpos : 0 < F'.gcd id := by
        rw [Nat.pos_iff_ne_zero]; intro hz
        have := Finset.gcd_eq_zero_iff.mp hz k₀ (Finset.mem_insert_of_mem hk₀F); omega
      have heq : F'.gcd id = d := le_antisymm (Nat.le_of_dvd hd1 hdvd_d) hge
      rw [← heq]
      exact Finset.gcd_dvd (Finset.mem_insert_self k F)
  obtain ⟨K₀, hK₀⟩ := schur_finset hP0 hPadd F ⟨k₀, hk₀F⟩ hFprop
  rw [hFgcd] at hK₀
  exact ⟨d, K₀, hd1, hdn, hd_dvd, hK₀⟩

/-- Coset-restricted Dobrushin contraction: if a row-stochastic matrix `N` maps a nonempty finset
`C` into `C` with all entries on `C × C` at least `γ > 0`, then `vecMatMul · N` contracts `L₁`
distance on equal-sum nonnegative vectors supported on `C` by factor `1 - C.card * γ < 1`. -/
theorem coset_dobrushin_l1_contraction {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsRowStochastic N) {C : Finset (Fin n)} (hCne : C.Nonempty)
    (hCclosed : ∀ i ∈ C, ∀ j ∉ C, N i j = 0) {γ : ℝ} (hγ : ∀ i ∈ C, ∀ j ∈ C, γ ≤ N i j)
    (hγpos : 0 < γ) {u v : Fin n → ℝ}
    (hu_supp : ∀ i ∉ C, u i = 0) (hv_supp : ∀ i ∉ C, v i = 0)
    (hsum : ∑ i ∈ C, u i = ∑ i ∈ C, v i) :
    0 ≤ 1 - (C.card : ℝ) * γ ∧ 1 - (C.card : ℝ) * γ < 1 ∧
      l1Dist (vecMatMul u N) (vecMatMul v N) ≤
        (1 - (C.card : ℝ) * γ) * l1Dist u v := by
  let k := Fintype.card C
  have hk_eq : k = C.card := Fintype.card_coe C
  let e : C ≃ Fin k := Fintype.equivFin C
  let NC : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => N (e.symm a).1 (e.symm b).1
  have hNC_stoch : IsRowStochastic NC := by
    refine ⟨fun a b => hN.1 _ _, fun a => ?_⟩
    have hi := (e.symm a).2
    have hsum1 : ∑ j ∈ C, N (e.symm a).1 j = 1 := by
      have hc0 : ∑ j ∈ Cᶜ, N (e.symm a).1 j = 0 :=
        Finset.sum_eq_zero fun j hj => hCclosed _ hi j (Finset.mem_compl.mp hj)
      linarith [Finset.sum_add_sum_compl C (fun j => N (e.symm a).1 j), hN.2 (e.symm a).1]
    rw [← hsum1]
    simp only [NC, Matrix.of_apply]
    have hbij : (∑ b : Fin k, N (e.symm a).1 (e.symm b).1) = ∑ x : C, N (e.symm a).1 x.1 :=
      Equiv.sum_comp e.symm (fun x : C => N (e.symm a).1 x.1)
    rw [hbij, Finset.sum_coe_sort C (fun j => N (e.symm a).1 j)]
  have hNC_pos : ∀ a b : Fin k, γ ≤ NC a b := fun a b =>
    hγ _ (e.symm a).2 _ (e.symm b).2
  have hkpos : 0 < k := hk_eq ▸ Finset.card_pos.mpr hCne
  have hCcard_le : (C.card : ℝ) * γ ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := hCne
    have hs1 : ∑ j ∈ C, N i₀ j = 1 := by
      have hc0 : ∑ j ∈ Cᶜ, N i₀ j = 0 :=
        Finset.sum_eq_zero fun j hj => hCclosed i₀ hi₀ j (Finset.mem_compl.mp hj)
      linarith [Finset.sum_add_sum_compl C (fun j => N i₀ j), hN.2 i₀]
    calc (C.card : ℝ) * γ = ∑ _j ∈ C, γ := by simp
      _ ≤ ∑ j ∈ C, N i₀ j := Finset.sum_le_sum fun j hj => hγ i₀ hi₀ j hj
      _ = 1 := hs1
  have hα0 : 0 ≤ 1 - (C.card : ℝ) * γ := by linarith
  have hα1 : 1 - (C.card : ℝ) * γ < 1 := by
    have hk_r : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hCne)
    nlinarith
  let uC : Fin k → ℝ := fun a => u (e.symm a).1
  let vC : Fin k → ℝ := fun a => v (e.symm a).1
  have hsumC : ∑ a : Fin k, uC a = ∑ a : Fin k, vC a := by
    have hu_eq : ∑ a : Fin k, uC a = ∑ i ∈ C, u i :=
      (Equiv.sum_comp e.symm (fun x : C => u x.1)).trans (Finset.sum_coe_sort C u)
    have hv_eq : ∑ a : Fin k, vC a = ∑ i ∈ C, v i :=
      (Equiv.sum_comp e.symm (fun x : C => v x.1)).trans (Finset.sum_coe_sort C v)
    rw [hu_eq, hv_eq, hsum]
  have hdC := actual_matrix_dobrushin hNC_stoch hNC_pos
  have hcontr : l1Dist (vecMatMul uC NC) (vecMatMul vC NC) ≤
      (1 - (C.card : ℝ) * γ) * l1Dist uC vC := by
    simpa [hk_eq] using dobrushin_l1_contraction hdC hsumC
  have hl1_uv : l1Dist uC vC = l1Dist u v := by
    have hout : ∀ j ∉ C, |u j - v j| = 0 := fun j hj => by simp [hu_supp j hj, hv_supp j hj]
    calc l1Dist uC vC = ∑ x : C, |u x.1 - v x.1| :=
            Equiv.sum_comp e.symm (fun x : C => |u x.1 - v x.1|)
      _ = ∑ j ∈ C, |u j - v j| := Finset.sum_coe_sort C (fun j => |u j - v j|)
      _ = ∑ j ∈ C, |u j - v j| + ∑ j ∈ Cᶜ, |u j - v j| := by
            rw [Finset.sum_eq_zero (fun j hj => hout j (Finset.mem_compl.mp hj)), add_zero]
      _ = l1Dist u v := Finset.sum_add_sum_compl C (fun j => |u j - v j|)
  have hl1_N : l1Dist (vecMatMul uC NC) (vecMatMul vC NC) =
      l1Dist (vecMatMul u N) (vecMatMul v N) := by
    have hvec : ∀ (w : Fin n → ℝ) (wC : Fin k → ℝ), (∀ i ∉ C, w i = 0) →
        (∀ a : Fin k, wC a = w (e.symm a).1) →
        (∀ b : Fin k, vecMatMul wC NC b = vecMatMul w N (e.symm b).1) ∧
        (∀ j ∉ C, vecMatMul w N j = 0) := by
      intro w wC hw_supp hwC
      constructor
      · intro b
        have hcomp : vecMatMul wC NC b = ∑ x : C, w x.1 * N x.1 (e.symm b).1 := by
          dsimp only [vecMatMul, NC]
          simp only [Matrix.of_apply, hwC]
          exact Equiv.sum_comp e.symm (fun x : C => w x.1 * N x.1 (e.symm b).1)
        have hcoe : ∑ x : C, w x.1 * N x.1 (e.symm b).1 = ∑ i ∈ C, w i * N i (e.symm b).1 :=
          Finset.sum_coe_sort C (fun i => w i * N i (e.symm b).1)
        have hcompl0 : ∑ i ∈ Cᶜ, w i * N i (e.symm b).1 = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [hw_supp i (Finset.mem_compl.mp hi)]
        rw [hcomp, hcoe]
        calc ∑ i ∈ C, w i * N i (e.symm b).1
            = ∑ i ∈ C, w i * N i (e.symm b).1 + ∑ i ∈ Cᶜ, w i * N i (e.symm b).1 := by
                rw [hcompl0, add_zero]
          _ = vecMatMul w N (e.symm b).1 := Finset.sum_add_sum_compl C (fun i => w i * N i (e.symm b).1)
      · intro j hj
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ C
        · simp [hCclosed i hi j hj]
        · simp [hw_supp i hi]
    obtain ⟨hu1, hu2⟩ := hvec u uC hu_supp (fun _ => rfl)
    obtain ⟨hv1, hv2⟩ := hvec v vC hv_supp (fun _ => rfl)
    have hstep1 : l1Dist (vecMatMul uC NC) (vecMatMul vC NC) =
        ∑ x : C, |vecMatMul u N x.1 - vecMatMul v N x.1| := by
      have h1 : l1Dist (vecMatMul uC NC) (vecMatMul vC NC) =
          ∑ b : Fin k, |vecMatMul u N (e.symm b).1 - vecMatMul v N (e.symm b).1| :=
        Finset.sum_congr rfl fun b _ => by rw [hu1 b, hv1 b]
      exact h1.trans (Equiv.sum_comp e.symm (fun x : C => |vecMatMul u N x.1 - vecMatMul v N x.1|))
    have hstep2 : ∑ x : C, |vecMatMul u N x.1 - vecMatMul v N x.1| =
        ∑ j ∈ C, |vecMatMul u N j - vecMatMul v N j| :=
      Finset.sum_coe_sort C (fun j => |vecMatMul u N j - vecMatMul v N j|)
    have hcompl0 : ∑ j ∈ Cᶜ, |vecMatMul u N j - vecMatMul v N j| = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp [hu2 j (Finset.mem_compl.mp hj), hv2 j (Finset.mem_compl.mp hj)]
    rw [hstep1, hstep2]
    calc ∑ j ∈ C, |vecMatMul u N j - vecMatMul v N j|
        = ∑ j ∈ C, |vecMatMul u N j - vecMatMul v N j| +
            ∑ j ∈ Cᶜ, |vecMatMul u N j - vecMatMul v N j| := by rw [hcompl0, add_zero]
      _ = l1Dist (vecMatMul u N) (vecMatMul v N) := Finset.sum_add_sum_compl C _
  rw [hl1_N, hl1_uv] at hcontr
  exact ⟨hα0, hα1, hcontr⟩

/-- **Prime-`p` lower bound for isolated-cut-point `1PFA`:** every `n`-state `PFA` over `Unit`
recognizing `modLang p` (`p` prime) with an isolated cut-point satisfies `p ≤ n`. -/
theorem pfa_modLang_isolated_card_ge {p n : ℕ} (hp : Nat.Prime p) {lam δ : ℝ}
    (A : PFA n Unit) (hiso : IsIsolatedCutPoint A lam δ)
    (hlang : cutPointLang A lam = modLang p) :
    p ≤ n := by
  classical
  by_contra hlt
  have hnp : n < p := Nat.lt_of_not_ge hlt
  have hnpos : 0 < n := A.states_pos
  let M : Matrix (Fin n) (Fin n) ℝ := A.trans ()
  have hM : IsRowStochastic M := A.trans_stoch ()
  let D : ℕ := lcmUpTo n
  have hDpos : 0 < D := lcmUpTo_pos n
  have hDndvd : ¬ p ∣ D := prime_not_dvd_lcmUpTo hp hnp
  let TSet : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => MinOC M T)
  have hexT : ∀ T : Finset (Fin n), MinOC M T →
      ∃ i₀ ∈ T, ∃ d K₀ : ℕ, 1 ≤ d ∧ d ≤ n ∧
        (∀ k, 0 < (M ^ k) i₀ i₀ → d ∣ k) ∧ (∀ m ≥ K₀, 0 < (M ^ (m * d)) i₀ i₀) :=
    fun T hT => let ⟨i₀, hi₀⟩ := hT.1; ⟨i₀, hi₀, minOC_period_data hM hT hi₀⟩
  let baseOf : ∀ T ∈ TSet, Fin n := fun T hT =>
    Classical.choose (hexT T (Finset.mem_filter.mp hT).2)
  have hbase_mem : ∀ T (hT : T ∈ TSet), baseOf T hT ∈ T := fun T hT =>
    (Classical.choose_spec (hexT T (Finset.mem_filter.mp hT).2)).1
  let periodOf : ∀ T ∈ TSet, ℕ := fun T hT =>
    Classical.choose (Classical.choose_spec (hexT T (Finset.mem_filter.mp hT).2)).2
  let k0Of : ∀ T ∈ TSet, ℕ := fun T hT =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (hexT T (Finset.mem_filter.mp hT).2)).2)
  have hper_spec : ∀ T (hT : T ∈ TSet),
      1 ≤ periodOf T hT ∧ periodOf T hT ≤ n ∧
      (∀ k, 0 < (M ^ k) (baseOf T hT) (baseOf T hT) → periodOf T hT ∣ k) ∧
      (∀ m ≥ k0Of T hT, 0 < (M ^ (m * periodOf T hT)) (baseOf T hT) (baseOf T hT)) :=
    fun T hT => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hexT T (Finset.mem_filter.mp hT).2)).2)
  let R : Finset (Fin n) := Finset.univ.filter fun i => ∃ T ∈ TSet, i ∈ T
  have hRoc : OutClosed M R := by
    intro i hi j hij
    obtain ⟨T, hT, hiT⟩ := (Finset.mem_filter.mp hi).2
    have hTmin : MinOC M T := (Finset.mem_filter.mp hT).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨T, hT, hTmin.2.1 i hiT j hij⟩⟩
  have hR_reach : ∀ i : Fin n, ∃ k : ℕ, ∃ r ∈ R, 0 < (M ^ k) i r := by
    intro i
    let Si : Finset (Fin n) := Finset.univ.filter fun j => ∃ k : ℕ, 0 < (M ^ k) i j
    have hSine : Si.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨0, by simp⟩⟩⟩
    have hSioc : OutClosed M Si := fun u hu v huv => by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨k + 1, matrix_pow_pos_trans hM hk (by simpa using huv)⟩⟩
    obtain ⟨T, hTmin, hTSi⟩ := exists_minOC_subset M Si hSine hSioc
    obtain ⟨r, hrT⟩ := hTmin.1
    have hrSi := hTSi hrT
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hrSi).2
    exact ⟨k, r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTmin⟩, hrT⟩⟩, hk⟩
  have hRne : R.Nonempty := by
    obtain ⟨_, r, hr, _⟩ := hR_reach ⟨0, hnpos⟩
    exact ⟨r, hr⟩
  let stepToR : Fin n → ℕ := fun i => Classical.choose (hR_reach i)
  let K_tr : ℕ := Finset.univ.sup stepToR
  have htr_all : ∀ k ≥ K_tr, ∀ i : Fin n, ∃ r ∈ R, 0 < (M ^ k) i r := by
    intro k hk i
    obtain ⟨r₀, hr₀R, hpos0⟩ := Classical.choose_spec (hR_reach i)
    have hle : stepToR i ≤ k := (Finset.le_sup (Finset.mem_univ i)).trans hk
    have hsum1 : ∑ r ∈ R, (M ^ (k - stepToR i)) r₀ r = 1 :=
      outClosed_sum_eq_one hM hRoc (k - stepToR i) hr₀R
    have hexr : ∃ r ∈ R, 0 < (M ^ (k - stepToR i)) r₀ r := by
      by_contra hall; push Not at hall
      have hz : ∑ r ∈ R, (M ^ (k - stepToR i)) r₀ r ≤ 0 := Finset.sum_nonpos fun r hr => hall r hr
      linarith
    obtain ⟨r, hrR, hrpos⟩ := hexr
    have hadd : stepToR i + (k - stepToR i) = k := Nat.add_sub_of_le hle
    exact ⟨r, hrR, hadd ▸ matrix_pow_pos_trans hM hpos0 hrpos⟩
  let sameCoset : Fin n → Fin n → Prop := fun i j =>
    ∃ T, ∃ hT : T ∈ TSet, i ∈ T ∧ j ∈ T ∧
      ∃ r t₁ t₂ : ℕ, t₁ % periodOf T hT = r ∧ t₂ % periodOf T hT = r ∧
        0 < (M ^ t₁) (baseOf T hT) i ∧ 0 < (M ^ t₂) (baseOf T hT) j
  have hsc_refl : ∀ i ∈ R, sameCoset i i := fun i hi => by
    obtain ⟨T, hT, hiT⟩ := (Finset.mem_filter.mp hi).2
    have hTmin : MinOC M T := (Finset.mem_filter.mp hT).2
    obtain ⟨t, _, ht⟩ := minOC_strongly_connected hM hTmin hiT (hbase_mem T hT)
    obtain ⟨t', _, ht'⟩ := minOC_strongly_connected hM hTmin (hbase_mem T hT) hiT
    exact ⟨T, hT, hiT, hiT, t' % periodOf T hT, t', t', rfl, rfl, ht', ht'⟩
  have hsc_symm : ∀ {i j}, sameCoset i j → sameCoset j i :=
    fun ⟨T, hT, hiT, hjT, r, t₁, t₂, hr1, hr2, h1, h2⟩ =>
      ⟨T, hT, hjT, hiT, r, t₂, t₁, hr2, hr1, h2, h1⟩
  have hsc_trans : ∀ {i j k}, sameCoset i j → sameCoset j k → sameCoset i k := by
    intro i j k hij hjk
    rcases hij with ⟨T₁, hT₁, hiT₁, hjT₁, r₁, t₁, t₂, hr1, hr2, ht1, ht2⟩
    rcases hjk with ⟨T₂, hT₂, hjT₂, hkT₂, r₂, s₁, s₂, hs1, hs2, hs1pos, hs2pos⟩
    have hT12 : T₁ = T₂ := by
      rcases minOC_eq_or_disjoint (Finset.mem_filter.mp hT₁).2 (Finset.mem_filter.mp hT₂).2 with h | hd
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hd hjT₁ hjT₂)
    subst hT12
    have hTmin := (Finset.mem_filter.mp hT₁).2
    obtain ⟨ret, _, hret⟩ := minOC_strongly_connected hM hTmin hjT₁ (hbase_mem T₁ hT₁)
    have hd1 : periodOf T₁ hT₁ ∣ (t₂ + ret) :=
      (hper_spec T₁ hT₁).2.2.1 _ (matrix_pow_pos_trans hM ht2 hret)
    have hd2 : periodOf T₁ hT₁ ∣ (s₁ + ret) :=
      (hper_spec T₁ hT₁).2.2.1 _ (matrix_pow_pos_trans hM hs1pos hret)
    have hmod_eq : t₂ % periodOf T₁ hT₁ = s₁ % periodOf T₁ hT₁ := by
      have hd_pos : 0 < periodOf T₁ hT₁ := (hper_spec T₁ hT₁).1
      have h1 : (t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁) % periodOf T₁ hT₁ = 0 := by
        simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd hd1
      have h2 : (s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁) % periodOf T₁ hT₁ = 0 := by
        simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd hd2
      have hm1 := Nat.mod_lt t₂ hd_pos
      have hm2 := Nat.mod_lt s₁ hd_pos
      have hmr := Nat.mod_lt ret hd_pos
      by_cases hr0 : ret % periodOf T₁ hT₁ = 0
      · rw [hr0, add_zero, Nat.mod_eq_of_lt hm1] at h1
        rw [hr0, add_zero, Nat.mod_eq_of_lt hm2] at h2
        rw [h1, h2]
      · have hs1 : t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ = periodOf T₁ hT₁ := by
          by_contra hne
          have hlt1 : t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ < periodOf T₁ hT₁ ∨
              periodOf T₁ hT₁ < t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ := lt_or_gt_of_ne hne
          rcases hlt1 with ha | hb
          · rw [Nat.mod_eq_of_lt ha] at h1; omega
          · have hlt2 : t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ - periodOf T₁ hT₁ < periodOf T₁ hT₁ := by omega
            have hm : (t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁) % periodOf T₁ hT₁ =
                t₂ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ - periodOf T₁ hT₁ := by
              rw [Nat.mod_eq_sub_mod hb.le, Nat.mod_eq_of_lt hlt2]
            rw [hm] at h1; omega
        have hs2 : s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ = periodOf T₁ hT₁ := by
          by_contra hne
          have hlt1 : s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ < periodOf T₁ hT₁ ∨
              periodOf T₁ hT₁ < s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ := lt_or_gt_of_ne hne
          rcases hlt1 with ha | hb
          · rw [Nat.mod_eq_of_lt ha] at h2; omega
          · have hlt2 : s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ - periodOf T₁ hT₁ < periodOf T₁ hT₁ := by omega
            have hm : (s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁) % periodOf T₁ hT₁ =
                s₁ % periodOf T₁ hT₁ + ret % periodOf T₁ hT₁ - periodOf T₁ hT₁ := by
              rw [Nat.mod_eq_sub_mod hb.le, Nat.mod_eq_of_lt hlt2]
            rw [hm] at h2; omega
        omega
    exact ⟨T₁, hT₁, hiT₁, hkT₂, r₁, t₁, s₂, hr1, by rw [← hr2, hmod_eq, hs1, hs2], ht1, hs2pos⟩
  let cosetOf : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => sameCoset i j
  let Cosets : Finset (Finset (Fin n)) := R.image cosetOf
  have hcoset_mem_self : ∀ i ∈ R, i ∈ cosetOf i := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsc_refl i hi⟩
  have hcoset_sub_R : ∀ i ∈ R, cosetOf i ⊆ R := fun i _ j hj => by
    obtain ⟨T, hT, _, hjT, _⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨T, hT, hjT⟩⟩
  have hcosets_disj : ∀ C₁ ∈ Cosets, ∀ C₂ ∈ Cosets, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hs1 : sameCoset i₁ x := (Finset.mem_filter.mp hx₁).2
    have hs2 : sameCoset i₂ x := (Finset.mem_filter.mp hx₂).2
    ext y
    simp only [cosetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy => hsc_trans (hsc_trans hs2 (hsc_symm hs1)) hy,
      fun hy => hsc_trans (hsc_trans hs1 (hsc_symm hs2)) hy⟩
  have hcosets_biUnion : Cosets.biUnion id = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      exact hcoset_sub_R i hi hxC
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨cosetOf x, Finset.mem_image_of_mem cosetOf hx, hcoset_mem_self x hx⟩
  have hPair_bridge : ∀ i j : Fin n, sameCoset i j →
      ∃ Mij : ℕ, ∀ L : ℕ, D ∣ L → Mij ≤ L → 0 < (M ^ L) i j := by
    intro i j ⟨T, hT, hiT, hjT, r, t₁, t₂, hr1, hr2, ht1, ht2⟩
    have hTmin := (Finset.mem_filter.mp hT).2
    let d := periodOf T hT
    have hd1 : 1 ≤ d := (hper_spec T hT).1
    have hdn : d ≤ n := (hper_spec T hT).2.1
    have hdD : d ∣ D := dvd_lcmUpTo hd1 hdn
    obtain ⟨s, _, hs⟩ := minOC_strongly_connected hM hTmin hiT (hbase_mem T hT)
    have hret : d ∣ t₁ + s := (hper_spec T hT).2.2.1 _ (matrix_pow_pos_trans hM ht1 hs)
    have hd_st2 : d ∣ s + t₂ := by
      dsimp only [d] at hr1 hr2 hret ⊢
      rw [Nat.dvd_iff_mod_eq_zero] at hret ⊢
      rw [Nat.add_comm s t₂, Nat.add_mod,
        show t₂ % periodOf T hT = t₁ % periodOf T hT from hr2.trans hr1.symm,
        ← Nat.add_mod]
      exact hret
    refine ⟨k0Of T hT * d + (s + t₂), fun L hDL hLge => ?_⟩
    have hdL : d ∣ L := hdD.trans hDL
    rcases hd_st2 with ⟨q₀, hq₀⟩
    rcases hdL with ⟨q, hq⟩
    have hq_ge : k0Of T hT + q₀ ≤ q := by
      have h1 : (k0Of T hT + q₀) * d ≤ q * d := by
        rw [add_mul, mul_comm q₀ d, ← hq₀, mul_comm q d, ← hq]; exact hLge
      exact Nat.le_of_mul_le_mul_right h1 hd1
    have hmid_pos : 0 < (M ^ ((q - q₀) * d)) (hbase_mem T hT |> fun _ => baseOf T hT) (baseOf T hT) :=
      (hper_spec T hT).2.2.2 (q - q₀) (by omega)
    have hL_split : L = s + (q - q₀) * d + t₂ := by
      zify [show q₀ ≤ q by omega]
      have hq_z : (L : ℤ) = (q : ℤ) * (d : ℤ) := by exact_mod_cast (hq.trans (mul_comm d q))
      have hq₀_z : (s : ℤ) + (t₂ : ℤ) = (q₀ : ℤ) * (d : ℤ) := by exact_mod_cast (hq₀.trans (mul_comm d q₀))
      linarith only [hq_z, hq₀_z]
    rw [hL_split]
    exact matrix_pow_pos_trans hM (matrix_pow_pos_trans hM hs hmid_pos) ht2
  let samePairs := (R ×ˢ R).filter fun p : Fin n × Fin n => sameCoset p.1 p.2
  have hMij_fun : ∀ p ∈ samePairs, ∃ Mij : ℕ, ∀ L : ℕ, D ∣ L → Mij ≤ L → 0 < (M ^ L) p.1 p.2 :=
    fun p hp => hPair_bridge p.1 p.2 (Finset.mem_filter.mp hp).2
  let M₀ : ℕ := samePairs.attach.sup fun p => Classical.choose (hMij_fun p.1 p.2)
  let m₁ : ℕ := M₀ + K_tr + 1
  let m₀ : ℕ := if p ∣ m₁ then m₁ + 1 else m₁
  have hm₀_ge : M₀ + K_tr + 1 ≤ m₀ := by dsimp [m₀]; split_ifs <;> omega
  have hm₀_ndvd : ¬ p ∣ m₀ := by
    dsimp [m₀]; split_ifs with hdvd
    · intro hd1
      have h1 : p ∣ (m₁ + 1) - m₁ := Nat.dvd_sub hd1 hdvd
      rw [Nat.add_sub_cancel_left] at h1
      exact hp.not_dvd_one h1
    · exact hdvd
  let L : ℕ := m₀ * D
  have hL_pos : 0 < L := mul_pos (by omega) hDpos
  have hL_ndvd : ¬ p ∣ L := fun hdvd => by
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hm₀_ndvd h1
    · exact hDndvd h2
  let N : Matrix (Fin n) (Fin n) ℝ := M ^ L
  have hN : IsRowStochastic N := stochastic_pow hM L
  have hN_coset_pos : ∀ C ∈ Cosets, ∀ i ∈ C, ∀ j ∈ C, 0 < N i j := by
    intro C hC i hi j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hsij : sameCoset i j :=
      hsc_trans (hsc_symm (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
    have hmem : (i, j) ∈ samePairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hcoset_sub_R x hx hi, hcoset_sub_R x hx hj⟩, hsij⟩
    have hle : Classical.choose (hMij_fun (i, j) hmem) ≤ L := by
      have h1 : Classical.choose (hMij_fun (i, j) hmem) ≤ M₀ :=
        Finset.le_sup (f := fun p : { x // x ∈ samePairs } => Classical.choose (hMij_fun p.1 p.2))
          (Finset.mem_attach samePairs ⟨(i, j), hmem⟩)
      have h2 : M₀ ≤ m₀ := by omega
      exact h1.trans (h2.trans (Nat.le_mul_of_pos_right m₀ hDpos))
    exact (Classical.choose_spec (hMij_fun (i, j) hmem)) L ⟨m₀, mul_comm _ _⟩ hle
  have hN_coset_closed : ∀ C ∈ Cosets, ∀ i ∈ C, ∀ j ∉ C, N i j = 0 := by
    intro C hC i hi j hj
    by_contra hne0
    have hpos : 0 < N i j := lt_of_le_of_ne (hN.1 i j) (Ne.symm hne0)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hsxi : sameCoset x i := (Finset.mem_filter.mp hi).2
    obtain ⟨T, hT, hxT, hiT, r, t₁, t₂, hr1, hr2, ht1, ht2⟩ := hsxi
    have hTmin := (Finset.mem_filter.mp hT).2
    have hjT : j ∈ T := outClosed_pow hM hTmin.2.1 L i hiT j hpos
    have hpos_j : 0 < (M ^ (t₂ + L)) (baseOf T hT) j := matrix_pow_pos_trans hM ht2 hpos
    have hdD : periodOf T hT ∣ D := dvd_lcmUpTo (hper_spec T hT).1 (hper_spec T hT).2.1
    have hdL : periodOf T hT ∣ L := hdD.trans ⟨m₀, mul_comm _ _⟩
    have hmod_j : (t₂ + L) % periodOf T hT = r := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdL, add_zero, Nat.mod_mod, hr2]
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      ⟨T, hT, hxT, hjT, r, t₁, t₂ + L, hr1, hmod_j, ht1, hpos_j⟩⟩)
  have hN_reach_R : ∀ i : Fin n, ∃ r ∈ R, 0 < N i r := by
    have hL_ge : K_tr ≤ L := by
      have h1 : K_tr ≤ m₀ := by omega
      dsimp only [L]; exact h1.trans (Nat.le_mul_of_pos_right m₀ hDpos)
    exact htr_all L hL_ge
  let rSum : Fin n → ℝ := fun i => ∑ r ∈ R, N i r
  have hrSum_pos : ∀ i : Fin n, 0 < rSum i := fun i => by
    obtain ⟨r, hrR, hrpos⟩ := hN_reach_R i
    exact lt_of_lt_of_le hrpos (Finset.single_le_sum (fun r' _ => hN.1 i r') hrR)
  let iInit : Fin n := ⟨0, hnpos⟩
  let η_tr : ℝ := Finset.univ.inf' ⟨iInit, Finset.mem_univ iInit⟩ rSum
  have hη_pos : 0 < η_tr := (Finset.lt_inf'_iff _).mpr fun i _ => hrSum_pos i
  have hη_le1 : η_tr ≤ 1 := by
    have h1 := Finset.inf'_le rSum (Finset.mem_univ iInit)
    have h2 : rSum iInit ≤ ∑ j : Fin n, N iInit j :=
      Finset.sum_le_univ_sum_of_nonneg fun j => hN.1 iInit j
    linarith [hN.2 iInit]
  have h1mη_pos : 0 ≤ 1 - η_tr := by linarith
  have h1mη_lt1 : 1 - η_tr < 1 := by linarith
  have htrans_step : ∀ (v : Fin n → ℝ), (∀ i, 0 ≤ v i) →
      ∑ j ∈ Rᶜ, vecMatMul v N j ≤ (1 - η_tr) * ∑ i ∈ Rᶜ, v i := by
    intro v hv
    have hrow : ∀ i ∈ Rᶜ, ∑ j ∈ Rᶜ, N i j ≤ 1 - η_tr := fun i _ => by
      have h1 : ∑ j ∈ R, N i j + ∑ j ∈ Rᶜ, N i j = 1 :=
        (Finset.sum_add_sum_compl R (fun j => N i j)).trans (hN.2 i)
      have h2 : η_tr ≤ ∑ j ∈ R, N i j := Finset.inf'_le rSum (Finset.mem_univ i)
      linarith
    have hR0 : ∀ i ∈ R, ∑ j ∈ Rᶜ, N i j = 0 := fun i hi =>
      Finset.sum_eq_zero fun j hj =>
        le_antisymm (not_lt.mp fun hpos => (Finset.mem_compl.mp hj) (outClosed_pow hM hRoc L i hi j hpos))
          (hN.1 i j)
    calc ∑ j ∈ Rᶜ, vecMatMul v N j
        = ∑ i : Fin n, v i * ∑ j ∈ Rᶜ, N i j := by
            simp only [vecMatMul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i ∈ R, v i * ∑ j ∈ Rᶜ, N i j + ∑ i ∈ Rᶜ, v i * ∑ j ∈ Rᶜ, N i j :=
            (Finset.sum_add_sum_compl R _).symm
      _ = ∑ i ∈ Rᶜ, v i * ∑ j ∈ Rᶜ, N i j := by
            rw [Finset.sum_eq_zero (fun i hi => by simp [hR0 i hi]), zero_add]
      _ ≤ ∑ i ∈ Rᶜ, v i * (1 - η_tr) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hv i)
      _ = (1 - η_tr) * ∑ i ∈ Rᶜ, v i := by rw [← Finset.sum_mul, mul_comm]
  have htrans_pow : ∀ t : ℕ, ∑ j ∈ Rᶜ, vecMatMul A.init (N ^ t) j ≤ (1 - η_tr) ^ t := by
    intro t; induction t with
    | zero =>
        simp only [pow_zero, vecMatMul_one, pow_zero]
        exact (Finset.sum_le_univ_sum_of_nonneg A.init_stoch.1).trans_eq A.init_stoch.2
    | succ t ih =>
        rw [pow_succ, ← vecMatMul_assoc]
        have hv : IsStochasticVec (vecMatMul A.init (N ^ t)) :=
          stochastic_vecMatMul A.init_stoch (stochastic_pow hN t)
        calc ∑ j ∈ Rᶜ, vecMatMul (vecMatMul A.init (N ^ t)) N j
            ≤ (1 - η_tr) * ∑ i ∈ Rᶜ, vecMatMul A.init (N ^ t) i := htrans_step _ hv.1
          _ ≤ (1 - η_tr) * (1 - η_tr) ^ t := mul_le_mul_of_nonneg_left ih h1mη_pos
          _ = (1 - η_tr) ^ (t + 1) := by ring
  have hsamePairs_ne : samePairs.Nonempty := by
    obtain ⟨r, hr⟩ := hRne
    exact ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hr⟩, hsc_refl r hr⟩⟩
  let γ : ℝ := samePairs.inf' hsamePairs_ne (fun p => N p.1 p.2)
  have hγ_pos : 0 < γ := (Finset.lt_inf'_iff _).mpr fun p hp => by
    obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hp
    rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp).1) with ⟨hp1, hp2⟩
    exact hN_coset_pos (cosetOf p.1) (Finset.mem_image_of_mem cosetOf hp1) p.1
      (hcoset_mem_self p.1 hp1) p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  have hγ_le : ∀ C ∈ Cosets, ∀ i ∈ C, ∀ j ∈ C, γ ≤ N i j := by
    intro C hC i hi j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hsij : sameCoset i j :=
      hsc_trans (hsc_symm (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
    have hmem : (i, j) ∈ samePairs :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hcoset_sub_R x hx hi, hcoset_sub_R x hx hj⟩, hsij⟩
    exact Finset.inf'_le (fun q : Fin n × Fin n => N q.1 q.2) hmem
  have hγ_le1 : γ ≤ 1 := by
    obtain ⟨p₀, hp₀⟩ := hsamePairs_ne
    have h1 := Finset.inf'_le (fun p : Fin n × Fin n => N p.1 p.2) hp₀
    have h2 : N p₀.1 p₀.2 ≤ ∑ j : Fin n, N p₀.1 j :=
      Finset.single_le_sum (fun j _ => hN.1 p₀.1 j) (Finset.mem_univ p₀.2)
    linarith [hN.2 p₀.1]
  have h1mγ_nn : 0 ≤ 1 - γ := by linarith
  have h1mγ_lt1 : 1 - γ < 1 := by linarith
  have hδpos : 0 < δ := hiso.1
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by linarith) h1mη_lt1
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by linarith) h1mγ_lt1
  let t₁ : ℕ := t₀ * p
  have ht₁_ge : t₀ ≤ t₁ := Nat.le_mul_of_pos_right t₀ hp.pos
  let u : Fin n → ℝ := vecMatMul A.init (N ^ t₁)
  have hu_stoch : IsStochasticVec u := stochastic_vecMatMul A.init_stoch (stochastic_pow hN t₁)
  have hu_T_bound : ∑ j ∈ Rᶜ, u j < δ / 4 :=
    (htrans_pow t₁).trans_lt (lt_of_le_of_lt (pow_le_pow_of_le_one h1mη_pos h1mη_lt1.le ht₁_ge) ht₀)
  have hvec_add : ∀ (x y : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      vecMatMul (x + y) B = vecMatMul x B + vecMatMul y B := fun x y B => by
    funext j; simp [vecMatMul, add_mul, Finset.sum_add_distrib]
  have hvec_zero : ∀ B : Matrix (Fin n) (Fin n) ℝ, vecMatMul 0 B = 0 := fun B => by
    funext j; simp [vecMatMul]
  have hvec_sum : ∀ (s : Finset (Finset (Fin n))) (f : Finset (Fin n) → Fin n → ℝ)
      (B : Matrix (Fin n) (Fin n) ℝ),
      vecMatMul (∑ C ∈ s, f C) B = ∑ C ∈ s, vecMatMul (f C) B := fun s f B => by
    induction s using Finset.induction_on with
    | empty => simpa using hvec_zero B
    | @insert C s hC ih => rw [Finset.sum_insert hC, Finset.sum_insert hC, hvec_add, ih]
  have hl1_sum : ∀ (s : Finset (Finset (Fin n))) (f g : Finset (Fin n) → Fin n → ℝ),
      l1Dist (∑ C ∈ s, f C) (∑ C ∈ s, g C) ≤ ∑ C ∈ s, l1Dist (f C) (g C) := fun s f g => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert C s hC ih =>
        rw [Finset.sum_insert hC, Finset.sum_insert hC, Finset.sum_insert hC]
        refine (l1Dist_triangle _ (f C + ∑ C' ∈ s, g C') _).trans ?_
        have h1 : l1Dist (f C + ∑ C' ∈ s, f C') (f C + ∑ C' ∈ s, g C') =
            l1Dist (∑ C' ∈ s, f C') (∑ C' ∈ s, g C') := by
          simp [l1Dist, add_sub_add_left_eq_sub]
        have h2 : l1Dist (f C + ∑ C' ∈ s, g C') (g C + ∑ C' ∈ s, g C') = l1Dist (f C) (g C) := by
          simp [l1Dist, add_sub_add_right_eq_sub]
        rw [h1, h2, add_comm]
        exact add_le_add le_rfl ih
  let uT : Fin n → ℝ := fun i => if i ∈ R then 0 else u i
  let uC : Finset (Fin n) → Fin n → ℝ := fun C i => if i ∈ C then u i else 0
  have hu_split : u = uT + ∑ C ∈ Cosets, uC C := by
    funext i
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hiR : i ∈ R
    · have hiU : i ∈ Cosets.biUnion id := hcosets_biUnion.symm ▸ hiR
      obtain ⟨C₀, hC₀, hiC₀⟩ := Finset.mem_biUnion.mp hiU
      dsimp only [id_eq] at hiC₀
      have hsingle : (∑ C ∈ Cosets, uC C i) = u i := by
        rw [Finset.sum_eq_single C₀
          (fun C hC hne => by
            by_cases hiC : i ∈ C
            · exact absurd hiC₀ (Finset.disjoint_left.mp (hcosets_disj C hC C₀ hC₀ hne) hiC)
            · simp [uC, hiC])
          (fun h => absurd hC₀ h)]
        simp [uC, hiC₀]
      simp [uT, hiR, hsingle]
    · have hzero : (∑ C ∈ Cosets, uC C i) = 0 := Finset.sum_eq_zero fun C hC => by
        have hsub : C ⊆ R := fun x hx => hcosets_biUnion ▸ Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
        have hni : i ∉ C := fun hiC => hiR (hsub hiC)
        simp [uC, hni]
      simp [uT, hiR, hzero]
  let s₁ : ℕ := s₀ * p + 1
  let s₂ : ℕ := s₀ * p + p
  have hs_le : s₁ ≤ s₂ := by have := hp.two_le; dsimp [s₁, s₂]; omega
  have hs₀_le : s₀ ≤ s₁ := by
    have : 1 ≤ p := hp.pos
    dsimp [s₁]; nlinarith
  let a₁ : ℕ := t₁ + s₁
  let a₂ : ℕ := t₁ + s₂
  let m₁ : ℕ := a₁ * L
  let m₂ : ℕ := a₂ * L
  have hm₁_ndvd : ¬ p ∣ m₁ := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with ha | hL
    · have ha_mod : a₁ % p = 1 := by
        have hp1 : 1 < p := hp.one_lt
        have hrew : a₁ = 1 + (t₀ + s₀) * p := by dsimp [a₁, t₁, s₁]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1]
      rw [Nat.dvd_iff_mod_eq_zero] at ha; omega
    · exact hL_ndvd hL
  have hm₂_dvd : p ∣ m₂ := by
    refine ⟨(t₀ + s₀ + 1) * L, ?_⟩
    dsimp [m₂, a₂, t₁, s₂]; ring
  have hdist1 : A.dist (List.replicate m₁ ()) = vecMatMul u (N ^ s₁) := by
    rw [PFA.dist_eq_vecMatMul, pfa_transWord_replicate_unit]
    have hpow : M ^ m₁ = N ^ t₁ * N ^ s₁ := by
      dsimp only [m₁, a₁]
      rw [add_mul, pow_add]
      congr 1
      · rw [mul_comm t₁ L, pow_mul]
      · rw [mul_comm s₁ L, pow_mul]
    rw [hpow, ← vecMatMul_assoc]
  have hdist2 : A.dist (List.replicate m₂ ()) = vecMatMul u (N ^ s₂) := by
    rw [PFA.dist_eq_vecMatMul, pfa_transWord_replicate_unit]
    have hpow : M ^ m₂ = N ^ t₁ * N ^ s₂ := by
      dsimp only [m₂, a₂]
      rw [add_mul, pow_add]
      congr 1
      · rw [mul_comm t₁ L, pow_mul]
      · rw [mul_comm s₂ L, pow_mul]
    rw [hpow, ← vecMatMul_assoc]
  have hT_diff : l1Dist (vecMatMul uT (N ^ s₁)) (vecMatMul uT (N ^ s₂)) ≤ 2 * ∑ j ∈ Rᶜ, u j := by
    have huT_nn : ∀ i, 0 ≤ uT i := fun i => by dsimp [uT]; split_ifs <;> [exact le_rfl; exact hu_stoch.1 i]
    have hvm_nn : ∀ (s : ℕ) (j : Fin n), 0 ≤ vecMatMul uT (N ^ s) j := fun s j =>
      Finset.sum_nonneg fun i _ => mul_nonneg (huT_nn i) ((stochastic_pow hN s).1 i j)
    have hvm_sum : ∀ s : ℕ, ∑ j : Fin n, vecMatMul uT (N ^ s) j = ∑ i ∈ Rᶜ, u i := fun s => by
      simp only [vecMatMul]; rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ j : Fin n, uT i * (N ^ s) i j
          = ∑ i : Fin n, uT i * ∑ j : Fin n, (N ^ s) i j :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = ∑ i : Fin n, uT i := by simp [(stochastic_pow hN s).2]
        _ = ∑ i ∈ R, uT i + ∑ i ∈ Rᶜ, uT i := (Finset.sum_add_sum_compl R uT).symm
        _ = ∑ i ∈ Rᶜ, u i := by
              rw [Finset.sum_eq_zero (fun i hi => by simp [uT, hi]), zero_add]
              exact Finset.sum_congr rfl fun i hi => by simp [uT, Finset.mem_compl.mp hi]
    calc l1Dist (vecMatMul uT (N ^ s₁)) (vecMatMul uT (N ^ s₂))
        ≤ ∑ j : Fin n, (|vecMatMul uT (N ^ s₁) j| + |vecMatMul uT (N ^ s₂) j|) :=
            Finset.sum_le_sum fun j _ => abs_sub _ _
      _ = (∑ j : Fin n, vecMatMul uT (N ^ s₁) j) + ∑ j : Fin n, vecMatMul uT (N ^ s₂) j := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (hvm_nn _ j)
      _ = 2 * ∑ j ∈ Rᶜ, u j := by rw [hvm_sum s₁, hvm_sum s₂]; ring
  have hC_diff : ∀ C ∈ Cosets,
      l1Dist (vecMatMul (uC C) (N ^ s₁)) (vecMatMul (uC C) (N ^ s₂)) ≤
        (1 - γ) ^ s₀ * (2 * ∑ i ∈ C, u i) := by
    intro C hC
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hC
    have hCne : (cosetOf x₀).Nonempty := ⟨x₀, hcoset_mem_self x₀ hx₀⟩
    let C₀ := cosetOf x₀
    have hC₀_in : C₀ ∈ Cosets := Finset.mem_image_of_mem cosetOf hx₀
    have hNclosed : ∀ i ∈ C₀, ∀ j ∉ C₀, N i j = 0 := hN_coset_closed C₀ hC₀_in
    have hNpow_closed : ∀ (k : ℕ) (w : Fin n → ℝ), (∀ i ∉ C₀, w i = 0) →
        (∀ j ∉ C₀, vecMatMul w (N ^ k) j = 0) ∧
        (∑ j ∈ C₀, vecMatMul w (N ^ k) j = ∑ i ∈ C₀, w i) := by
      intro k; induction k with
      | zero =>
          intro w hw
          have h1 : ∀ j, vecMatMul w (N ^ 0) j = w j := fun j => by rw [pow_zero, vecMatMul_one]
          exact ⟨fun j hj => by rw [h1 j]; exact hw j hj, Finset.sum_congr rfl fun j _ => h1 j⟩
      | succ k ih =>
          intro w hw
          obtain ⟨hk_supp, hk_sum⟩ := ih w hw
          rw [pow_succ, ← vecMatMul_assoc]
          have hj_supp : ∀ j ∉ C₀, vecMatMul (vecMatMul w (N ^ k)) N j = 0 := fun j hj => by
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i ∈ C₀
            · simp [hNclosed i hi j hj]
            · simp [hk_supp i hi]
          refine ⟨hj_supp, ?_⟩
          have htot : ∑ j : Fin n, vecMatMul (vecMatMul w (N ^ k)) N j =
              ∑ i : Fin n, vecMatMul w (N ^ k) i := by
            simp only [vecMatMul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hN.2 i, mul_one]
          have hc1 : ∑ j ∈ C₀ᶜ, vecMatMul (vecMatMul w (N ^ k)) N j = 0 :=
            Finset.sum_eq_zero fun j hj => hj_supp j (Finset.mem_compl.mp hj)
          have hc2 : ∑ i ∈ C₀ᶜ, vecMatMul w (N ^ k) i = 0 :=
            Finset.sum_eq_zero fun i hi => hk_supp i (Finset.mem_compl.mp hi)
          have ha1 := Finset.sum_add_sum_compl C₀ (fun j => vecMatMul (vecMatMul w (N ^ k)) N j)
          have ha2 := Finset.sum_add_sum_compl C₀ (fun i => vecMatMul w (N ^ k) i)
          linarith
    let x := uC C₀
    let y := vecMatMul (uC C₀) (N ^ (s₂ - s₁))
    have hx_supp : ∀ i ∉ C₀, x i = 0 := fun i hi => by simp [x, uC, hi]
    have hx_nn : ∀ i, 0 ≤ x i := fun i => by dsimp [x, uC]; split_ifs <;> [exact hu_stoch.1 i; exact le_rfl]
    obtain ⟨hy_supp, hy_sum⟩ := hNpow_closed (s₂ - s₁) x hx_supp
    have hy_nn : ∀ i, 0 ≤ y i := fun i =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hx_nn j) ((stochastic_pow hN (s₂ - s₁)).1 j i)
    have hpow_contr : ∀ (k : ℕ) (a b : Fin n → ℝ),
        (∀ i ∉ C₀, a i = 0) → (∀ i ∉ C₀, b i = 0) → ∑ i ∈ C₀, a i = ∑ i ∈ C₀, b i →
        l1Dist (vecMatMul a (N ^ k)) (vecMatMul b (N ^ k)) ≤ (1 - γ) ^ k * l1Dist a b := by
      intro k; induction k with
      | zero => intro a b _ _ _; simp [vecMatMul_one]
      | succ k ih =>
          intro a b ha hb hsum
          rw [pow_succ, ← vecMatMul_assoc, ← vecMatMul_assoc]
          obtain ⟨ha_s, ha_sum⟩ := hNpow_closed k a ha
          obtain ⟨hb_s, hb_sum⟩ := hNpow_closed k b hb
          have hc := coset_dobrushin_l1_contraction hN hCne hNclosed (hγ_le C₀ hC₀_in) hγ_pos
            ha_s hb_s (by rw [ha_sum, hb_sum, hsum])
          have hC_ge1 : (1 : ℝ) ≤ (C₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hCne
          have hα_le : 1 - (C₀.card : ℝ) * γ ≤ 1 - γ := by nlinarith [hγ_pos]
          have hc1 : l1Dist (vecMatMul (vecMatMul a (N ^ k)) N) (vecMatMul (vecMatMul b (N ^ k)) N) ≤
              (1 - γ) * l1Dist (vecMatMul a (N ^ k)) (vecMatMul b (N ^ k)) :=
            hc.2.2.trans (mul_le_mul_of_nonneg_right hα_le (l1Dist_nonneg _ _))
          calc l1Dist (vecMatMul (vecMatMul a (N ^ k)) N) (vecMatMul (vecMatMul b (N ^ k)) N)
              ≤ (1 - γ) * l1Dist (vecMatMul a (N ^ k)) (vecMatMul b (N ^ k)) := hc1
            _ ≤ (1 - γ) * ((1 - γ) ^ k * l1Dist a b) :=
                  mul_le_mul_of_nonneg_left (ih a b ha hb hsum) h1mγ_nn
            _ = (1 - γ) ^ (k + 1) * l1Dist a b := by ring
    have hxy_l1 : l1Dist x y ≤ 2 * ∑ i ∈ C₀, u i := by
      have hxs : ∑ i : Fin n, |x i| = ∑ i ∈ C₀, u i := by
        calc ∑ i : Fin n, |x i| = ∑ i : Fin n, x i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hx_nn i)
          _ = ∑ i ∈ C₀, x i + ∑ i ∈ C₀ᶜ, x i := (Finset.sum_add_sum_compl C₀ x).symm
          _ = ∑ i ∈ C₀, u i := by
                rw [Finset.sum_eq_zero (fun i hi => hx_supp i (Finset.mem_compl.mp hi)), add_zero]
                exact Finset.sum_congr rfl fun i hi => by simp [x, uC, hi]
      have hys : ∑ i : Fin n, |y i| = ∑ i ∈ C₀, u i := by
        calc ∑ i : Fin n, |y i| = ∑ i : Fin n, y i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hy_nn i)
          _ = ∑ i ∈ C₀, y i + ∑ i ∈ C₀ᶜ, y i := (Finset.sum_add_sum_compl C₀ y).symm
          _ = ∑ i ∈ C₀, u i := by
                rw [Finset.sum_eq_zero (fun i hi => hy_supp i (Finset.mem_compl.mp hi)), add_zero, hy_sum]
                exact Finset.sum_congr rfl fun i hi => by simp [x, uC, hi]
      calc l1Dist x y ≤ ∑ i : Fin n, (|x i| + |y i|) := Finset.sum_le_sum fun i _ => abs_sub _ _
        _ = ∑ i : Fin n, |x i| + ∑ i : Fin n, |y i| := Finset.sum_add_distrib
        _ = 2 * ∑ i ∈ C₀, u i := by rw [hxs, hys]; ring
    have hpow_y : vecMatMul y (N ^ s₁) = vecMatMul x (N ^ s₂) := by
      dsimp [y]; rw [vecMatMul_assoc, ← pow_add, Nat.sub_add_cancel hs_le]
    have hstep := hpow_contr s₁ x y hx_supp hy_supp hy_sum.symm
    rw [hpow_y] at hstep
    have hpow_s₀ : (1 - γ) ^ s₁ ≤ (1 - γ) ^ s₀ := pow_le_pow_of_le_one h1mγ_nn h1mγ_lt1.le hs₀_le
    calc l1Dist (vecMatMul (uC C₀) (N ^ s₁)) (vecMatMul (uC C₀) (N ^ s₂))
        ≤ (1 - γ) ^ s₁ * l1Dist x y := hstep
      _ ≤ (1 - γ) ^ s₀ * (2 * ∑ i ∈ C₀, u i) :=
            mul_le_mul hpow_s₀ hxy_l1 (l1Dist_nonneg _ _) (pow_nonneg h1mγ_nn _)
  have hsum_R_le : (∑ C ∈ Cosets, ∑ i ∈ C, u i) ≤ 1 := by
    have hbi : (∑ C ∈ Cosets, ∑ i ∈ C, u i) = ∑ i ∈ Cosets.biUnion id, u i :=
      (Finset.sum_biUnion fun C₁ hC₁ C₂ hC₂ hne => hcosets_disj C₁ hC₁ C₂ hC₂ hne).symm
    rw [hbi, hcosets_biUnion]
    exact (Finset.sum_le_univ_sum_of_nonneg hu_stoch.1).trans_eq hu_stoch.2
  have hl1_total : l1Dist (A.dist (List.replicate m₁ ())) (A.dist (List.replicate m₂ ())) < δ := by
    rw [hdist1, hdist2]
    have hsplit1 : vecMatMul u (N ^ s₁) = vecMatMul uT (N ^ s₁) + ∑ C ∈ Cosets, vecMatMul (uC C) (N ^ s₁) := by
      conv_lhs => rw [hu_split, hvec_add, hvec_sum]
    have hsplit2 : vecMatMul u (N ^ s₂) = vecMatMul uT (N ^ s₂) + ∑ C ∈ Cosets, vecMatMul (uC C) (N ^ s₂) := by
      conv_lhs => rw [hu_split, hvec_add, hvec_sum]
    rw [hsplit1, hsplit2]
    have htri : l1Dist (vecMatMul uT (N ^ s₁) + ∑ C ∈ Cosets, vecMatMul (uC C) (N ^ s₁))
        (vecMatMul uT (N ^ s₂) + ∑ C ∈ Cosets, vecMatMul (uC C) (N ^ s₂)) ≤
        l1Dist (vecMatMul uT (N ^ s₁)) (vecMatMul uT (N ^ s₂)) +
          ∑ C ∈ Cosets, l1Dist (vecMatMul (uC C) (N ^ s₁)) (vecMatMul (uC C) (N ^ s₂)) := by
      refine (l1Dist_triangle _ (vecMatMul uT (N ^ s₂) + ∑ C ∈ Cosets, vecMatMul (uC C) (N ^ s₁)) _).trans
        (add_le_add ?_ ?_)
      · simp [l1Dist]
      · simpa [l1Dist] using hl1_sum Cosets (fun C => vecMatMul (uC C) (N ^ s₁))
          (fun C => vecMatMul (uC C) (N ^ s₂))
    have hC_sum_bound :
        (∑ C ∈ Cosets, l1Dist (vecMatMul (uC C) (N ^ s₁)) (vecMatMul (uC C) (N ^ s₂))) ≤
          (1 - γ) ^ s₀ * 2 := by
      calc (∑ C ∈ Cosets, l1Dist (vecMatMul (uC C) (N ^ s₁)) (vecMatMul (uC C) (N ^ s₂)))
          ≤ ∑ C ∈ Cosets, (1 - γ) ^ s₀ * (2 * ∑ i ∈ C, u i) :=
              Finset.sum_le_sum fun C hC => hC_diff C hC
        _ = ((1 - γ) ^ s₀ * 2) * ∑ C ∈ Cosets, ∑ i ∈ C, u i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by ring
        _ ≤ ((1 - γ) ^ s₀ * 2) * 1 := mul_le_mul_of_nonneg_left hsum_R_le (by positivity)
        _ = (1 - γ) ^ s₀ * 2 := mul_one _
    have h1 : l1Dist (vecMatMul uT (N ^ s₁)) (vecMatMul uT (N ^ s₂)) < δ / 2 :=
      hT_diff.trans_lt (by linarith)
    have h2 : (∑ C ∈ Cosets, l1Dist (vecMatMul (uC C) (N ^ s₁)) (vecMatMul (uC C) (N ^ s₂))) < δ / 2 :=
      hC_sum_bound.trans_lt (by linarith)
    linarith
  have hsum_dist : ∑ i : Fin n, A.dist (List.replicate m₁ ()) i =
      ∑ i : Fin n, A.dist (List.replicate m₂ ()) i := by
    rw [(A.dist_stoch (List.replicate m₁ ())).2, (A.dist_stoch (List.replicate m₂ ())).2]
  have haccept_diff : |A.acceptProb (List.replicate m₁ ()) - A.acceptProb (List.replicate m₂ ())| < δ / 2 := by
    have htv := abs_sum_sub_le_half_l1Dist hsum_dist A.accept
    change |A.acceptProb (List.replicate m₁ ()) - A.acceptProb (List.replicate m₂ ())| ≤
      (1 / 2 : ℝ) * l1Dist (A.dist (List.replicate m₁ ())) (A.dist (List.replicate m₂ ())) at htv
    linarith only [htv, hl1_total]
  have hm1_out : A.acceptProb (List.replicate m₁ ()) ≤ lam - δ := by
    have hnot : List.replicate m₁ () ∉ modLang p := by
      show ¬ p ∣ (List.replicate m₁ ()).length
      simpa using hm₁_ndvd
    rw [← hlang, mem_cutPointLang, not_lt] at hnot
    have hd := le_abs'.mp (hiso.2 (List.replicate m₁ ()))
    rcases hd with h1 | h2
    · linarith only [h1]
    · exfalso; linarith only [hδpos, h2, hnot]
  have hm2_in : lam + δ ≤ A.acceptProb (List.replicate m₂ ()) := by
    have hmem : List.replicate m₂ () ∈ modLang p := by
      show p ∣ (List.replicate m₂ ()).length
      simpa using hm₂_dvd
    rw [← hlang, mem_cutPointLang] at hmem
    have hd := le_abs'.mp (hiso.2 (List.replicate m₂ ()))
    rcases hd with h1 | h2
    · exfalso; linarith only [hδpos, h1, hmem]
    · linarith only [h2]
  have hbig : 2 * δ ≤ |A.acceptProb (List.replicate m₁ ()) - A.acceptProb (List.replicate m₂ ())| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hm1_out, hm2_in, hδpos])]
    linarith only [hm1_out, hm2_in]
  linarith only [hbig, haccept_diff, hδpos]

/-- **Exponential quantum-vs-classical succinctness separation (`O_ε(log p)` vs `≥ p`):**
for every bounded error `ε ∈ (0, 1 / 2)`, there exists a constant `C` such that for every prime `p`,
an `MO-1QFA` recognizes `MOD_p` with error at most `ε` using at most `C * (Nat.log 2 p + 1)` states,
whereas every `1DFA` and every isolated-cut-point `1PFA` recognizing `MOD_p` requires at least `p`
states. -/
theorem mo1qfa_exponential_succinctness_separation (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
      (∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
        M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
          (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
          (∀ w ∉ modLang p, M.acceptanceWeight w ≤ ε) ∧
          n ≤ C * (Nat.log 2 p + 1)) ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Unit Q), D.accepts = modLang p → p ≤ Fintype.card Q) ∧
      (∀ (n : ℕ) (A : PFA n Unit) (lam δ : ℝ),
        IsIsolatedCutPoint A lam δ → cutPointLang A lam = modLang p → p ≤ n) := by
  obtain ⟨C, hqfa⟩ := mo1qfa_modLang_succinct ε hε0 hε1
  exact ⟨C, fun p hp =>
    ⟨hqfa p hp, fun _ _ D hD => dfa_modLang_card_ge hp.pos D hD,
     fun _ A _ _ hiso hlang => pfa_modLang_isolated_card_ge hp A hiso hlang⟩⟩

end PNP.MO1QFAGroupAndSuccinctness
