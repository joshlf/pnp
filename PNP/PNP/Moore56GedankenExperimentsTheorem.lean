/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore

/-!
# Gedanken-Experiments on Sequential Machines: Flagship Theorems (Moore 1956)

Main flagship theorems and concrete sharpness witnesses for Edward F. Moore,
*"Gedanken-Experiments on Sequential Machines"*, in *Automata Studies* (C. E. Shannon and
J. McCarthy, eds., Annals of Mathematics Studies 34, Princeton University Press, 1956),
pp. 129–153, `doi:10.1515/9781400882618-006`.

## Flagship Theorems

1. **Flagship Theorem 1 (`moore56_blackbox_impossibility_theorem` — Moore's Theorem 1):**
   - Models arbitrary finite adaptive black-box experiments of depth `D` as decision trees
     `AdaptiveExp α Ω D` (subsuming preset words `AdaptiveExp.ofPreset`).
   - Proves unconditionally that for every finite machine `(M, s)` over a nonempty input alphabet
     and nontrivial output alphabet and every depth `D`, there exists a finite machine `M'` with
     `|Q'| = |Q| + D + 2` states that produces the exact same adaptive experiment transcript as
     `(M, s)` under every adaptive experiment of depth `≤ D`, yet disagrees with `(M, s)` on a
     word of length `D + 1`.
2. **Flagship Theorem 2 (`moore56_bounded_state_identification`):**
   - Conversely, under a known state-count upper bound `n`:
     - Any two `≤ n`-state machines are behaviorally equivalent iff they agree on all input words
       of length `≤ 2n - 1` (and reduced reachable machines are isomorphic iff they agree on all
       words of length `≤ 2n - 1`).
     - Over finite `α, Ω`, there exists a single preset experiment word `W` (requiring no machine
       resets) that identifies every reduced strongly connected `≤ n`-state machine up to
       isomorphism from any unknown initial state, and every such machine admits a preset homing
       sequence of length `≤ n(n - 1)/2` determining its final state.
3. **Flagship Theorem 3 (`moore56_sharpness_and_concrete_witnesses`):**
   - **Sharpness 1 (`chainMoore`, `chainMealy`):** Exact tightness of the `n - 2` input (`n - 1`
     output) Moore distinguishability bound and the `n - 1` input Mealy distinguishability bound.
   - **Sharpness 2 (`homingNoDistMealy`, `homingNoDistMoore`):** Explicit 3-state reduced Mealy
     machine and 4-state reduced Moore machine possessing preset homing sequences yet possessing no
     preset distinguishing sequence, together with a proof that every 3-state reduced Moore
     machine does possess a preset distinguishing sequence.
   - **Sharpness 3 (Černý Extremal Family `cernyMach` and Kernel-Verified Witnesses):**
     Explicit synchronizing word `cernySyncWord n` of exact length `(n - 1)²` for every `n ≥ 2`,
     plus kernel-verified (`decide`) exact shortest-synchronizing-word
     optimality `(n - 1)²` for `n = 2, 3, 4` (`1, 4, 9`), and verified `decideMooreEquiv` /
     `decideSynchronizable` witnesses.

## Honest Scope Note

Černý's Conjecture — that `(n - 1)²` is a universal upper bound for all synchronizable `n`-state
automata — remains an open problem. Here we prove the unconditional cubic upper bound
`(n - 1) * n * (n - 1) / 2` for all synchronizable machines (in `Moore56HomingAndSyncCore`), the
exact `(n - 1)²` upper bound on the Černý family for all `n ≥ 2`, and exact optimality for
`n = 2, 3, 4`.
-/

namespace PNP.Moore56GedankenExperimentsTheorem

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore

/-! ## Section 1: Adaptive Experiments and Moore's Theorem 1 (Black-Box Impossibility) -/

section BlackBoxImpossibility

/-- A finite adaptive black-box experiment decision tree of depth at most `D` over input
alphabet `α` and output alphabet `Ω`. At each node the experimenter observes the current state
output `ω : Ω` and either terminates (`choose ω = none`) or applies `choose ω = some a` and
continues with `cont ω` of depth at most `D'`. -/
inductive AdaptiveExp (α Ω : Type*) : ℕ → Type _ where
  -- Terminate the experiment immediately.
  | stop {D : ℕ} : AdaptiveExp α Ω D
  -- Inspect the current output `ω`; if `choose ω = some a`, apply `a` and continue with `cont ω`.
  | branch {D : ℕ} (choose : Ω → Option α) (cont : Ω → AdaptiveExp α Ω D) :
      AdaptiveExp α Ω (D + 1)

/-- Embeds any preset input word `w` as a non-branching adaptive experiment of depth `w.length`. -/
def AdaptiveExp.ofPreset {α Ω : Type*} : (w : List α) → AdaptiveExp α Ω w.length
  | [] => .stop
  | a :: w => .branch (fun _ => some a) (fun _ => AdaptiveExp.ofPreset w)

/-- The input word adaptively selected when executing experiment `T` on machine `M` starting
from state `s`. -/
def AdaptiveExp.chosenWord {Q α Ω : Type*} (M : MooreMach Q α Ω) :
    ∀ {D : ℕ}, AdaptiveExp α Ω D → Q → List α
  | _, .stop, _ => []
  | _, .branch choose cont, s =>
      match choose (M.out s) with
      | none => []
      | some a => a :: AdaptiveExp.chosenWord M (cont (M.out s)) (M.step s a)

/-- The output trace observed when executing adaptive experiment `T` on `(M, s)`. -/
def AdaptiveExp.observe {Q α Ω : Type*} (M : MooreMach Q α Ω) {D : ℕ}
    (T : AdaptiveExp α Ω D) (s : Q) : List Ω :=
  M.outTrace s (T.chosenWord M s)

/-- The word chosen by an adaptive experiment of depth `D` has length at most `D`. -/
theorem AdaptiveExp.chosenWord_length_le {Q α Ω : Type*} (M : MooreMach Q α Ω) :
    ∀ {D : ℕ} (T : AdaptiveExp α Ω D) (s : Q), (T.chosenWord M s).length ≤ D
  | _, .stop, _ => Nat.zero_le _
  | _, .branch choose cont, s => by
      dsimp only [AdaptiveExp.chosenWord]
      cases h : choose (M.out s) with
      | none => exact Nat.zero_le _
      | some a =>
        simp only [List.length_cons]
        exact Nat.succ_le_succ (AdaptiveExp.chosenWord_length_le M (cont (M.out s)) (M.step s a))

/-- Executing `AdaptiveExp.ofPreset w` always selects the exact preset word `w`. -/
theorem AdaptiveExp.chosenWord_ofPreset {Q α Ω : Type*} (M : MooreMach Q α Ω) :
    ∀ (w : List α) (s : Q), (AdaptiveExp.ofPreset (Ω := Ω) w).chosenWord M s = w
  | [], _ => rfl
  | a :: w, s => by
      simp only [AdaptiveExp.ofPreset, AdaptiveExp.chosenWord]
      exact congrArg (a :: ·) (AdaptiveExp.chosenWord_ofPreset M w (M.step s a))

/-- Any two machines agreeing on all words of length `≤ D` produce identical chosen words and
identical output traces under every adaptive experiment of depth `D`. -/
theorem AdaptiveExp.agree_of_machEquivK {Q₁ Q₂ α Ω : Type*}
    (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) :
    ∀ {D : ℕ} (T : AdaptiveExp α Ω D) (s₁ : Q₁) (s₂ : Q₂),
      MachEquivK M₁ s₁ M₂ s₂ D →
      T.chosenWord M₁ s₁ = T.chosenWord M₂ s₂ ∧ T.observe M₁ s₁ = T.observe M₂ s₂
  | _, .stop, s₁, s₂, heq => by
      have h0 := heq [] (Nat.zero_le _)
      exact ⟨rfl, h0⟩
  | D + 1, .branch choose cont, s₁, s₂, heq => by
      have hout : M₁.out s₁ = M₂.out s₂ := by
        have h0 := heq [] (Nat.zero_le _)
        simpa using h0
      unfold AdaptiveExp.observe
      dsimp only [AdaptiveExp.chosenWord]
      rw [hout]
      cases hf : choose (M₂.out s₂) with
      | none =>
        refine ⟨rfl, ?_⟩
        simpa [MooreMach.outTrace_nil] using hout
      | some a =>
        have hnext_eq : MachEquivK M₁ (M₁.step s₁ a) M₂ (M₂.step s₂ a) D := by
          intro w hw
          have ha := heq (a :: w) (by simp; omega)
          simp only [MooreMach.outTrace_cons, List.cons.injEq] at ha
          exact ha.2
        have ih := AdaptiveExp.agree_of_machEquivK M₁ M₂ (cont (M₂.out s₂)) (M₁.step s₁ a)
          (M₂.step s₂ a) hnext_eq
        refine ⟨congrArg (a :: ·) ih.1, ?_⟩
        simp only [MooreMach.outTrace_cons, hout, List.cons.injEq, true_and]
        exact ih.2

/-- Adversarial decoy machine extending `(M, s)` with a `(D + 2)`-state prefix chain along `a₀`
that mimics `M` for the first `D` steps and flips the output to `ω₁` at depth `D + 1`. -/
noncomputable def adversarialClone {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q)
    (D : ℕ) (a₀ : α) (ω₁ : Ω) : MooreMach (Q ⊕ Fin (D + 2)) α Ω := by
  classical
  exact {
    step := fun q a =>
      match q with
      | Sum.inl q₀ => Sum.inl (M.step q₀ a)
      | Sum.inr i =>
        if h : i.val < D + 1 ∧ a = a₀ then
          Sum.inr ⟨i.val + 1, by omega⟩
        else
          Sum.inl (M.step (M.run s (List.replicate i.val a₀)) a)
    out := fun q =>
      match q with
      | Sum.inl q₀ => M.out q₀
      | Sum.inr i =>
        if i.val < D + 1 then
          M.out (M.run s (List.replicate i.val a₀))
        else
          ω₁
  }

/-- On the `Sum.inl` copy of `Q`, `adversarialClone` reproduces `M.outTrace` identically. -/
theorem adversarialClone_outTrace_inl {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q)
    (D : ℕ) (a₀ : α) (ω₁ : Ω) (q : Q) (w : List α) :
    (adversarialClone M s D a₀ ω₁).outTrace (Sum.inl q) w = M.outTrace q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [MooreMach.outTrace_cons, MooreMach.outTrace_cons]
    exact congrArg (M.out q :: ·) (ih (M.step q a))

/-- Helper: stepping a replicated word `List.replicate k a₀` by `a₀` gives `k + 1` copies. -/
theorem run_replicate_succ {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q) (a₀ : α) (k : ℕ) :
    M.step (M.run s (List.replicate k a₀)) a₀ = M.run s (List.replicate (k + 1) a₀) := by
  rw [List.replicate_succ', MooreMach.run_append]
  rfl

/-- From decoy state `Sum.inr i`, `adversarialClone` agrees with `M` from
`M.run s (List.replicate i.val a₀)` on every word `w` with `i.val + w.length ≤ D`. -/
theorem adversarialClone_outTrace_inr_le {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q)
    (D : ℕ) (a₀ : α) (ω₁ : Ω) :
    ∀ (w : List α) (i : Fin (D + 2)), i.val + w.length ≤ D →
      (adversarialClone M s D a₀ ω₁).outTrace (Sum.inr i) w =
        M.outTrace (M.run s (List.replicate i.val a₀)) w := by
  intro w
  induction w with
  | nil =>
    intro i hi
    simp only [MooreMach.outTrace_nil, adversarialClone]
    have hlt : i.val < D + 1 := by omega
    simp [hlt]
  | cons a w ih =>
    intro i hi
    simp only [List.length_cons] at hi
    have hlt : i.val < D + 1 := by omega
    rw [MooreMach.outTrace_cons, MooreMach.outTrace_cons]
    have hout : (adversarialClone M s D a₀ ω₁).out (Sum.inr i) =
        M.out (M.run s (List.replicate i.val a₀)) := by
      simp [adversarialClone, hlt]
    rw [hout]
    apply congrArg (M.out (M.run s (List.replicate i.val a₀)) :: ·)
    by_cases ha : a = a₀
    · rw [ha]
      have hstep : (adversarialClone M s D a₀ ω₁).step (Sum.inr i) a₀ =
          Sum.inr ⟨i.val + 1, by omega⟩ := by
        simp [adversarialClone, hlt]
      rw [hstep, ih ⟨i.val + 1, by omega⟩ (by simp; omega), run_replicate_succ]
    · have hstep : (adversarialClone M s D a₀ ω₁).step (Sum.inr i) a =
          Sum.inl (M.step (M.run s (List.replicate i.val a₀)) a) := by
        simp [adversarialClone, ha]
      rw [hstep, adversarialClone_outTrace_inl]

/-- Running `List.replicate k a₀` on `adversarialClone` from `Sum.inr 0` reaches `Sum.inr k`
for every `k ≤ D + 1`. -/
theorem adversarialClone_run_replicate {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q)
    (D : ℕ) (a₀ : α) (ω₁ : Ω) :
    ∀ (k : ℕ) (hk : k ≤ D + 1),
      (adversarialClone M s D a₀ ω₁).run (Sum.inr ⟨0, by omega⟩) (List.replicate k a₀) =
        Sum.inr ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [List.replicate_succ', MooreMach.run_append, ih (by omega)]
    have hlt : k < D + 1 := by omega
    simp [adversarialClone, hlt]

/-- **Flagship Theorem 1 (`moore56_blackbox_impossibility_theorem` — Moore's Theorem 1):**
No finite black-box experiment (preset or adaptive, of any finite depth `D`) can determine the
behavior of an unknown sequential machine without an upper bound on its number of states:
for every `n`-state Moore machine `(M, s)` over a nonempty input alphabet `α` and nontrivial
output alphabet `Ω`, and every depth bound `D`, there exists a larger finite machine `M'` with
`n + D + 2` states and start state `s'` that yields identical chosen inputs and output traces as
`(M, s)` under **every** adaptive experiment `T : AdaptiveExp α Ω D`, yet differs from `(M, s)`
on an input word of length `D + 1`. -/
theorem moore56_blackbox_impossibility_theorem {Q α Ω : Type*} [Fintype Q]
    [Nonempty α] [Nontrivial Ω] (M : MooreMach Q α Ω) (s : Q) (D : ℕ) :
    ∃ (M' : MooreMach (Q ⊕ Fin (D + 2)) α Ω) (s' : Q ⊕ Fin (D + 2)),
      Fintype.card (Q ⊕ Fin (D + 2)) = Fintype.card Q + D + 2 ∧
      (∀ T : AdaptiveExp α Ω D,
        T.chosenWord M' s' = T.chosenWord M s ∧ T.observe M' s' = T.observe M s) ∧
      (∃ w : List α, w.length = D + 1 ∧ M'.outTrace s' w ≠ M.outTrace s w) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨ω₁, hne⟩ := exists_ne (M.out (M.run s (List.replicate (D + 1) a₀)))
  let M' := adversarialClone M s D a₀ ω₁
  let s' : Q ⊕ Fin (D + 2) := Sum.inr ⟨0, by omega⟩
  have hcard : Fintype.card (Q ⊕ Fin (D + 2)) = Fintype.card Q + D + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have heqK : MachEquivK M' s' M s D := by
    intro w hw
    simpa [M', s'] using adversarialClone_outTrace_inr_le M s D a₀ ω₁ w ⟨0, by omega⟩ (by simpa using hw)
  refine ⟨M', s', hcard, fun T => AdaptiveExp.agree_of_machEquivK M' M T s' s heqK, ?_⟩
  refine ⟨List.replicate (D + 1) a₀, List.length_replicate, ?_⟩
  intro htr
  have hlast := congrArg (fun l => l.getLast?) htr
  have h1 : (M'.outTrace s' (List.replicate (D + 1) a₀)).getLast? =
      some (M'.out (M'.run s' (List.replicate (D + 1) a₀))) := by
    rw [List.getLast?_eq_some_getLast (M'.outTrace_ne_nil _ _), M'.getLast_outTrace]
  have h2 : (M.outTrace s (List.replicate (D + 1) a₀)).getLast? =
      some (M.out (M.run s (List.replicate (D + 1) a₀))) := by
    rw [List.getLast?_eq_some_getLast (M.outTrace_ne_nil _ _), M.getLast_outTrace]
  rw [h1, h2, Option.some.injEq] at hlast
  have hrun : M'.run s' (List.replicate (D + 1) a₀) = Sum.inr ⟨D + 1, by omega⟩ :=
    adversarialClone_run_replicate M s D a₀ ω₁ (D + 1) le_rfl
  rw [hrun] at hlast
  have hout_flip : M'.out (Sum.inr ⟨D + 1, by omega⟩) = ω₁ := by
    simp [M', adversarialClone]
  rw [hout_flip] at hlast
  exact hne hlast

end BlackBoxImpossibility

/-! ## Section 2: Bounded-State Identification Theorem (Moore's Converse) -/

section BoundedStateIdentification

variable {Q Q₁ Q₂ α Ω : Type*}

/-- Every state of `M` is reachable from `s` along some finite input word. -/
def IsReachableFrom (M : MooreMach Q α Ω) (s : Q) : Prop :=
  ∀ q : Q, ∃ w : List α, M.run s w = q

/-- `M` is *strongly connected* if every state is reachable from every other state. -/
def IsStronglyConnected (M : MooreMach Q α Ω) : Prop :=
  ∀ s t : Q, ∃ w : List α, M.run s w = t

/-- If `M` is strongly connected, every state reaches all states. -/
theorem IsStronglyConnected.isReachableFrom {M : MooreMach Q α Ω}
    (hSC : IsStronglyConnected M) (s : Q) : IsReachableFrom M s :=
  hSC s

/-- Two reduced machines reachable from `s₁` and `s₂` are equivalent from `(s₁, s₂)` iff there
exists a Moore isomorphism sending `s₁` to `s₂`. -/
theorem moore56_pointed_reduced_unique_iso {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    {s₁ : Q₁} {s₂ : Q₂}
    (hRed₁ : IsReduced M₁) (hRed₂ : IsReduced M₂)
    (hReach₁ : IsReachableFrom M₁ s₁) (hReach₂ : IsReachableFrom M₂ s₂) :
    MachEquiv M₁ s₁ M₂ s₂ ↔ ∃ φ : MooreIso M₁ M₂, φ.toEquiv s₁ = s₂ := by
  constructor
  · intro heq
    have hset : StateSetEquiv M₁ M₂ := by
      constructor
      · intro q₁
        obtain ⟨u, rfl⟩ := hReach₁ q₁
        refine ⟨M₂.run s₂ u, fun v => ?_⟩
        exact ((MooreMach.outTrace_append_eq_iff (mooreDisjointUnion M₁ M₂)
          (Sum.inl s₁) (Sum.inr s₂) u v).mp (by
            rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
            exact heq (u ++ v))).2 |> fun h => by
              rwa [disjointUnion_run_inl, disjointUnion_run_inr,
                disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at h
      · intro q₂
        obtain ⟨u, rfl⟩ := hReach₂ q₂
        refine ⟨M₁.run s₁ u, fun v => ?_⟩
        exact ((MooreMach.outTrace_append_eq_iff (mooreDisjointUnion M₁ M₂)
          (Sum.inl s₁) (Sum.inr s₂) u v).mp (by
            rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
            exact heq (u ++ v))).2 |> fun h => by
              rwa [disjointUnion_run_inl, disjointUnion_run_inr,
                disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at h
    obtain ⟨φ⟩ := moore56_reduced_unique_iso hRed₁ hRed₂ hset
    refine ⟨φ, ?_⟩
    apply hRed₂
    intro w
    rw [φ.map_outTrace s₁ w]
    exact heq w
  · rintro ⟨φ, rfl⟩ w
    exact (φ.map_outTrace s₁ w).symm

/-- For any two `≤ n`-state machines, full equivalence is determined by words of length
`≤ 2 * n - 1`. -/
theorem moore56_bounded_state_equiv_bound [Fintype Q₁] [Fintype Q₂]
    (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂)
    {n : ℕ} (h₁ : Fintype.card Q₁ ≤ n) (h₂ : Fintype.card Q₂ ≤ n) :
    MachEquiv M₁ s₁ M₂ s₂ ↔ MachEquivK M₁ s₁ M₂ s₂ (2 * n - 1) := by
  rw [moore56_machine_equiv_bound M₁ s₁ M₂ s₂]
  constructor
  · intro h w hw
    exact ((moore56_machine_equiv_bound M₁ s₁ M₂ s₂).mpr h) w
  · intro h w hw
    exact h w (by omega)

/-- Transport a Moore machine along an equivalence `e : Q ≃ Q'` of state spaces. -/
def transportMoore {Q Q' α Ω : Type*} (M : MooreMach Q α Ω) (e : Q ≃ Q') :
    MooreMach Q' α Ω where
  step q' a := e (M.step (e.symm q') a)
  out q' := M.out (e.symm q')

/-- The canonical isomorphism between `M` and `transportMoore M e`. -/
def transportMooreIso {Q Q' α Ω : Type*} (M : MooreMach Q α Ω) (e : Q ≃ Q') :
    MooreIso M (transportMoore M e) where
  toEquiv := e
  map_step q a := by simp [transportMoore]
  map_out q := by simp [transportMoore]

/-- Transitivity of Moore machine isomorphisms. -/
def mooreIso_trans {Q₁ Q₂ Q₃ α Ω : Type*} {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    {M₃ : MooreMach Q₃ α Ω} (φ : MooreIso M₁ M₂) (ψ : MooreIso M₂ M₃) : MooreIso M₁ M₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_step q a := by
    simp only [Equiv.trans_apply]
    rw [φ.map_step, ψ.map_step]
  map_out q := by
    simp only [Equiv.trans_apply]
    rw [ψ.map_out, φ.map_out]

/-- `IsReduced` transfers across a Moore isomorphism. -/
theorem mooreIso_isReduced {Q₁ Q₂ α Ω : Type*} {M₁ : MooreMach Q₁ α Ω} {M₂ : MooreMach Q₂ α Ω}
    (φ : MooreIso M₁ M₂) (hRed : IsReduced M₁) : IsReduced M₂ := by
  intro s t hst
  have h1 : Indist M₁ (φ.toEquiv.symm s) (φ.toEquiv.symm t) := by
    intro w
    have h := hst w
    change M₁.outTrace (φ.symm.toEquiv s) w = M₁.outTrace (φ.symm.toEquiv t) w
    rw [φ.symm.map_outTrace s w, φ.symm.map_outTrace t w]
    exact h
  have heq := hRed _ _ h1
  exact φ.toEquiv.symm.injective heq

/-- `IsStronglyConnected` transfers across a Moore isomorphism. -/
theorem mooreIso_isStronglyConnected {Q₁ Q₂ α Ω : Type*} {M₁ : MooreMach Q₁ α Ω}
    {M₂ : MooreMach Q₂ α Ω} (φ : MooreIso M₁ M₂) (hSC : IsStronglyConnected M₁) :
    IsStronglyConnected M₂ := by
  intro s t
  obtain ⟨w, hw⟩ := hSC (φ.toEquiv.symm s) (φ.toEquiv.symm t)
  refine ⟨w, ?_⟩
  have hmap := φ.map_run (φ.toEquiv.symm s) w
  rw [hw, φ.toEquiv.apply_symm_apply, φ.toEquiv.apply_symm_apply] at hmap
  exact hmap.symm

/-- Canonical indexed representation of a pointed Moore machine with at most `n` states. -/
abbrev CanonPointed (α Ω : Type*) (n : ℕ) : Type _ :=
  Σ k : Fin (n + 1), (MooreMach (Fin k.val) α Ω × Fin k.val)

/-- Equivalence between `MooreMach (Fin k) α Ω` and `(Fin k → α → Fin k) × (Fin k → Ω)`. -/
def mooreMachEquivProd (k : ℕ) (α Ω : Type*) :
    MooreMach (Fin k) α Ω ≃ (Fin k → α → Fin k) × (Fin k → Ω) where
  toFun M := (M.step, M.out)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- `MooreMach (Fin k) α Ω` is finite whenever `α` and `Ω` are finite.
noncomputable instance fintypeMooreMachFin (k : ℕ) (α Ω : Type*) [Fintype α] [Fintype Ω] :
    Fintype (MooreMach (Fin k) α Ω) := by
  classical
  exact Fintype.ofEquiv _ (mooreMachEquivProd k α Ω).symm

/-- Helper: given any finite list of pairs of non-isomorphic reduced strongly connected canonical
machines, constructs a single preset word `W` whose output trace separates every pair in the
list. -/
theorem exists_preset_word_for_pairs {α Ω : Type*} {n : ℕ} :
    ∀ L : List (CanonPointed α Ω n × CanonPointed α Ω n),
      (∀ p ∈ L,
        IsReduced p.1.2.1 ∧ IsStronglyConnected p.1.2.1 ∧
        IsReduced p.2.2.1 ∧ IsStronglyConnected p.2.2.1 ∧
        ¬ Nonempty (MooreIso p.1.2.1 p.2.2.1)) →
      ∃ W : List α, ∀ p ∈ L,
        p.1.2.1.outTrace p.1.2.2 W ≠ p.2.2.1.outTrace p.2.2.2 W := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], by simp⟩
  | cons hd tl ih =>
    intro hL
    obtain ⟨W, hW⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem hd hp))
    obtain ⟨hR1, hSC1, hR2, hSC2, hNIso⟩ := hL hd (List.mem_cons_self ..)
    let M₁ := hd.1.2.1
    let s₁ := hd.1.2.2
    let M₂ := hd.2.2.1
    let s₂ := hd.2.2.2
    have hnotEq : ¬ MachEquiv M₁ (M₁.run s₁ W) M₂ (M₂.run s₂ W) := by
      intro heq
      have ⟨φ, _⟩ := (moore56_pointed_reduced_unique_iso hR1 hR2
        (hSC1.isReachableFrom _) (hSC2.isReachableFrom _)).mp heq
      exact hNIso ⟨φ⟩
    unfold MachEquiv at hnotEq
    push Not at hnotEq
    obtain ⟨v, hv⟩ := hnotEq
    refine ⟨W ++ v, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · intro hEq
      have h := ((MooreMach.outTrace_append_eq_iff (mooreDisjointUnion M₁ M₂)
        (Sum.inl s₁) (Sum.inr s₂) W v).mp (by
          rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
          exact hEq)).2
      rw [disjointUnion_run_inl, disjointUnion_run_inr,
        disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at h
      exact hv h
    · intro hEq
      have hpre := ((MooreMach.outTrace_append_eq_iff (mooreDisjointUnion p.1.2.1 p.2.2.1)
        (Sum.inl p.1.2.2) (Sum.inr p.2.2.2) W v).mp (by
          rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr]
          exact hEq)).1
      rw [disjointUnion_outTrace_inl, disjointUnion_outTrace_inr] at hpre
      exact hW p hmem hpre

/-- **Single-Experiment Preset Identification (`moore56_strongly_connected_single_experiment_ident`):**
Over finite input and output alphabets `α, Ω` and any state-count bound `n`, there exists a
**single** preset experiment word `W` (requiring no resets) such that for any two reduced
strongly connected Moore machines `M₁, M₂` with `≤ n` states and any unknown initial states
`s₁, s₂`, observing identical output traces on `W` guarantees `Nonempty (MooreIso M₁ M₂)`. -/
theorem moore56_strongly_connected_single_experiment_ident {α Ω : Type*}
    [Fintype α] [Fintype Ω] (n : ℕ) :
    ∃ W : List α,
      ∀ {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
        (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) (s₁ : Q₁) (s₂ : Q₂),
        Fintype.card Q₁ ≤ n → Fintype.card Q₂ ≤ n →
        IsReduced M₁ → IsStronglyConnected M₁ →
        IsReduced M₂ → IsStronglyConnected M₂ →
        M₁.outTrace s₁ W = M₂.outTrace s₂ W →
        Nonempty (MooreIso M₁ M₂) := by
  classical
  let badPairs : Finset (CanonPointed α Ω n × CanonPointed α Ω n) :=
    Finset.univ.filter (fun p =>
      IsReduced p.1.2.1 ∧ IsStronglyConnected p.1.2.1 ∧
      IsReduced p.2.2.1 ∧ IsStronglyConnected p.2.2.1 ∧
      ¬ Nonempty (MooreIso p.1.2.1 p.2.2.1))
  obtain ⟨W, hW⟩ := exists_preset_word_for_pairs badPairs.toList (by
    intro p hp
    rw [Finset.mem_toList] at hp
    exact (Finset.mem_filter.mp hp).2)
  refine ⟨W, ?_⟩
  intro Q₁ Q₂ _ _ M₁ M₂ s₁ s₂ hcard₁ hcard₂ hR₁ hSC₁ hR₂ hSC₂ htr
  let e₁ : Q₁ ≃ Fin (Fintype.card Q₁) := Fintype.equivFin Q₁
  let e₂ : Q₂ ≃ Fin (Fintype.card Q₂) := Fintype.equivFin Q₂
  let φ₁ := transportMooreIso M₁ e₁
  let φ₂ := transportMooreIso M₂ e₂
  let c₁ : CanonPointed α Ω n :=
    ⟨⟨Fintype.card Q₁, by omega⟩, (transportMoore M₁ e₁, e₁ s₁)⟩
  let c₂ : CanonPointed α Ω n :=
    ⟨⟨Fintype.card Q₂, by omega⟩, (transportMoore M₂ e₂, e₂ s₂)⟩
  by_contra hNIso
  have hNIsoC : ¬ Nonempty (MooreIso c₁.2.1 c₂.2.1) := by
    rintro ⟨ψ⟩
    exact hNIso ⟨mooreIso_trans (mooreIso_trans φ₁ ψ) φ₂.symm⟩
  have hmem : (c₁, c₂) ∈ badPairs.toList := by
    rw [Finset.mem_toList]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mooreIso_isReduced φ₁ hR₁, mooreIso_isStronglyConnected φ₁ hSC₁,
      mooreIso_isReduced φ₂ hR₂, mooreIso_isStronglyConnected φ₂ hSC₂, hNIsoC⟩
  have hneq := hW (c₁, c₂) hmem
  have htr₁ : c₁.2.1.outTrace c₁.2.2 W = M₁.outTrace s₁ W := φ₁.map_outTrace s₁ W
  have htr₂ : c₂.2.1.outTrace c₂.2.2 W = M₂.outTrace s₂ W := φ₂.map_outTrace s₂ W
  exact hneq (htr₁.trans (htr.trans htr₂.symm))

/-- **Flagship Theorem 2 (`moore56_bounded_state_identification`):**
Given a known state-count upper bound `n`:
1. Any two `≤ n`-state Moore machines are equivalent from `(s₁, s₂)` iff they agree on all words
   of length `≤ 2n - 1` (and if reduced & reachable, are isomorphic iff they agree up to length
   `2n - 1`).
2. Over finite `α, Ω`, there exists a single preset experiment word `W` identifying every reduced
   strongly connected `≤ n`-state machine up to isomorphism from any unknown initial state.
3. Every reduced `≤ n`-state machine admits a preset homing sequence of length `≤ n(n - 1)/2`. -/
theorem moore56_bounded_state_identification {α Ω : Type*} [Fintype α] [Fintype Ω] (n : ℕ) :
    (∀ {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
      (M₁ : MooreMach Q₁ α Ω) (s₁ : Q₁) (M₂ : MooreMach Q₂ α Ω) (s₂ : Q₂),
      Fintype.card Q₁ ≤ n → Fintype.card Q₂ ≤ n →
      (MachEquiv M₁ s₁ M₂ s₂ ↔ MachEquivK M₁ s₁ M₂ s₂ (2 * n - 1))) ∧
    (∃ W : List α,
      ∀ {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
        (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) (s₁ : Q₁) (s₂ : Q₂),
        Fintype.card Q₁ ≤ n → Fintype.card Q₂ ≤ n →
        IsReduced M₁ → IsStronglyConnected M₁ →
        IsReduced M₂ → IsStronglyConnected M₂ →
        M₁.outTrace s₁ W = M₂.outTrace s₂ W →
        Nonempty (MooreIso M₁ M₂)) ∧
    (∀ {Q : Type*} [Fintype Q] (M : MooreMach Q α Ω),
      Fintype.card Q ≤ n → IsReduced M →
      ∃ w : List α, IsHomingSeq M w ∧ w.length ≤ n * (n - 1) / 2) := by
  refine ⟨fun M₁ s₁ M₂ s₂ h₁ h₂ => moore56_bounded_state_equiv_bound M₁ s₁ M₂ s₂ h₁ h₂,
    moore56_strongly_connected_single_experiment_ident n, ?_⟩
  intro Q _ M hcard hRed
  obtain ⟨w, hhom, hlen⟩ := moore56_reduced_has_homing_seq M hRed
  refine ⟨w, hhom, le_trans hlen ?_⟩
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)

end BoundedStateIdentification

/-! ## Section 3: Sharpness Witnesses and Kernel-Verified Černý Optimality -/

section SharpnessWitnesses

/-! ### Sharpness 1: Tight `n - 2` Moore / `n - 1` Mealy Distinguishability Chains -/

/-- Unary `n`-state Moore chain where state `0` emits `true`, all states `i ≥ 1` emit `false`,
and every step decrements the state index toward `0`. -/
def chainMoore (n : ℕ) : MooreMach (Fin n) Unit Bool where
  step i _ := ⟨i.val - 1, by omega⟩
  out i := decide (i.val = 0)

/-- Running `w` on `chainMoore n` decrements the state index by `w.length` (saturating at `0`). -/
theorem chainMoore_run (n : ℕ) (i : Fin n) (w : List Unit) :
    ((chainMoore n).run i w).val = i.val - w.length := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    simp only [MooreMach.run_cons, List.length_cons]
    rw [ih]
    simp [chainMoore]
    omega

/-- States `n - 2` and `n - 1` of `chainMoore n` (`n ≥ 2`) agree on all input words of length
`< n - 2` yet differ on the word of length `n - 2` (trace length `n - 1`), proving sharpness of
`moore56_distinguishability_bound_n_sub_2`. -/
theorem chainMoore_sharp (n : ℕ) (hn : 2 ≤ n) :
    (∀ w : List Unit, w.length < n - 2 →
      (chainMoore n).outTrace ⟨n - 2, by omega⟩ w =
        (chainMoore n).outTrace ⟨n - 1, by omega⟩ w) ∧
    (chainMoore n).outTrace ⟨n - 2, by omega⟩ (List.replicate (n - 2) ()) ≠
      (chainMoore n).outTrace ⟨n - 1, by omega⟩ (List.replicate (n - 2) ()) := by
  have hagree : ∀ (w : List Unit) (i j : Fin n),
      w.length < i.val → w.length < j.val →
      (chainMoore n).outTrace i w = (chainMoore n).outTrace j w := by
    intro w
    induction w with
    | nil =>
      intro i j hi hj
      simp only [MooreMach.outTrace_nil, chainMoore]
      have h1 : i.val ≠ 0 := by omega
      have h2 : j.val ≠ 0 := by omega
      simp [h1, h2]
    | cons a w ih =>
      intro i j hi hj
      simp only [List.length_cons] at hi hj
      simp only [MooreMach.outTrace_cons]
      have hout : (chainMoore n).out i = (chainMoore n).out j := by
        simp only [chainMoore]
        have h1 : i.val ≠ 0 := by omega
        have h2 : j.val ≠ 0 := by omega
        simp [h1, h2]
      rw [hout]
      exact congrArg _ (ih ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega)
        (by simp; omega))
  refine ⟨fun w hw => hagree w ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega)
    (by simp; omega), ?_⟩
  intro hEq
  have hlast := congrArg List.getLast? hEq
  rw [List.getLast?_eq_some_getLast ((chainMoore n).outTrace_ne_nil _ _),
      List.getLast?_eq_some_getLast ((chainMoore n).outTrace_ne_nil _ _),
      MooreMach.getLast_outTrace, MooreMach.getLast_outTrace, Option.some.injEq] at hlast
  change decide (((chainMoore n).run ⟨n - 2, by omega⟩ (List.replicate (n - 2) ())).val = 0) =
    decide (((chainMoore n).run ⟨n - 1, by omega⟩ (List.replicate (n - 2) ())).val = 0) at hlast
  rw [chainMoore_run, chainMoore_run, List.length_replicate] at hlast
  simp only at hlast
  have h2 : n - 1 - (n - 2) ≠ 0 := by omega
  simp [h2] at hlast

/-- Unary `n`-state Mealy chain where state `0` emits `true`, all `i ≥ 1` emit `false`,
and every step decrements the state index toward `0`. -/
def chainMealy (n : ℕ) : MealyMach (Fin n) Unit Bool where
  step i _ := ⟨i.val - 1, by omega⟩
  out i _ := decide (i.val = 0)

/-- States `n - 2` and `n - 1` of `chainMealy n` (`n ≥ 2`) agree on all input words of length
`< n - 1` yet differ on the word of length `n - 1`, proving exact sharpness of
`mealy_distinguishability_bound_n_sub_1`. -/
theorem chainMealy_sharp (n : ℕ) (hn : 2 ≤ n) :
    (∀ w : List Unit, w.length < n - 1 →
      (chainMealy n).outTrace ⟨n - 2, by omega⟩ w =
        (chainMealy n).outTrace ⟨n - 1, by omega⟩ w) ∧
    (chainMealy n).outTrace ⟨n - 2, by omega⟩ (List.replicate (n - 1) ()) ≠
      (chainMealy n).outTrace ⟨n - 1, by omega⟩ (List.replicate (n - 1) ()) := by
  have hagree : ∀ (w : List Unit) (i j : Fin n),
      w.length ≤ i.val → w.length ≤ j.val →
      (chainMealy n).outTrace i w = (chainMealy n).outTrace j w := by
    intro w
    induction w with
    | nil => intro _ _ _ _; rfl
    | cons a w ih =>
      intro i j hi hj
      simp only [List.length_cons] at hi hj
      simp only [MealyMach.outTrace_cons]
      have hout : (chainMealy n).out i a = (chainMealy n).out j a := by
        simp only [chainMealy]
        have h1 : i.val ≠ 0 := by omega
        have h2 : j.val ≠ 0 := by omega
        simp [h1, h2]
      rw [hout]
      exact congrArg _ (ih ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega)
        (by simp; omega))
  have hdiff : ∀ (k : ℕ) (hk : k + 1 < n),
      (chainMealy n).outTrace ⟨k, by omega⟩ (List.replicate (k + 1) ()) ≠
        (chainMealy n).outTrace ⟨k + 1, hk⟩ (List.replicate (k + 1) ()) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [chainMealy]
    | succ k ih =>
      intro hk
      rw [List.replicate_succ, MealyMach.outTrace_cons, MealyMach.outTrace_cons]
      intro hEq
      have htail := (List.cons.inj hEq).2
      exact ih (by omega) htail
  refine ⟨fun w hw => hagree w ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega)
    (by simp; omega), ?_⟩
  have hsub : n - 2 + 1 = n - 1 := by omega
  have hd := hdiff (n - 2) (by omega)
  have hfin : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hsub
  have hrep : List.replicate (n - 2 + 1) () = List.replicate (n - 1) () :=
    congrArg (fun k => List.replicate k ()) hsub
  rwa [hfin, hrep] at hd

/-! ### Sharpness 2: Homing Sequences Strictly Generalize Distinguishing Sequences -/

/-- Explicit 3-state reduced Mealy machine admitting a preset homing sequence `[false]` yet
admitting no preset distinguishing sequence. -/
def homingNoDistMealy : MealyMach (Fin 3) Bool Bool where
  step
    | ⟨0, _⟩, false => ⟨2, by omega⟩
    | ⟨1, _⟩, false => ⟨2, by omega⟩
    | ⟨2, _⟩, false => ⟨1, by omega⟩
    | ⟨0, _⟩, true => ⟨0, by omega⟩
    | ⟨1, _⟩, true => ⟨1, by omega⟩
    | ⟨2, _⟩, true => ⟨0, by omega⟩
  out
    | ⟨0, _⟩, false => false
    | ⟨1, _⟩, false => false
    | ⟨2, _⟩, false => true
    | ⟨0, _⟩, true => false
    | ⟨1, _⟩, true => true
    | ⟨2, _⟩, true => false

/-- `homingNoDistMealy` is reduced, has preset homing sequence `[false]`, and has no preset
distinguishing sequence. -/
theorem homingNoDistMealy_separation :
    (∀ s t : Fin 3, MealyIndist homingNoDistMealy s t → s = t) ∧
    MealyIsHomingSeq homingNoDistMealy [false] ∧
    (∀ w : List Bool, ¬ MealyIsDistinguishingSeq homingNoDistMealy w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    fin_cases s <;> fin_cases t
    · rfl
    · exfalso; have h := hst [true]; simp [homingNoDistMealy] at h
    · exfalso; have h := hst [false]; simp [homingNoDistMealy] at h
    · exfalso; have h := hst [true]; simp [homingNoDistMealy] at h
    · rfl
    · exfalso; have h := hst [false]; simp [homingNoDistMealy] at h
    · exfalso; have h := hst [false]; simp [homingNoDistMealy] at h
    · exfalso; have h := hst [false]; simp [homingNoDistMealy] at h
    · rfl
  · intro s t htr
    fin_cases s <;> fin_cases t <;> simp [homingNoDistMealy] at htr ⊢
  · intro w hw
    cases w with
    | nil =>
      have h01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
      simp at h01
    | cons a w =>
      cases a with
      | false =>
        have h01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [homingNoDistMealy])
        simp at h01
      | true =>
        have h02 := hw ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [homingNoDistMealy])
        simp at h02

/-- Explicit 4-state reduced Moore machine admitting preset homing sequence `[false]` yet
admitting no preset distinguishing sequence. -/
def homingNoDistMoore : MooreMach (Fin 4) Bool Bool where
  step
    | ⟨0, _⟩, false => ⟨2, by omega⟩
    | ⟨1, _⟩, false => ⟨2, by omega⟩
    | ⟨2, _⟩, false => ⟨3, by omega⟩
    | ⟨3, _⟩, false => ⟨3, by omega⟩
    | ⟨0, _⟩, true => ⟨0, by omega⟩
    | ⟨1, _⟩, true => ⟨3, by omega⟩
    | ⟨2, _⟩, true => ⟨0, by omega⟩
    | ⟨3, _⟩, true => ⟨3, by omega⟩
  out
    | ⟨3, _⟩ => true
    | _ => false

/-- `homingNoDistMoore` is reduced, has preset homing sequence `[false]`, and admits no preset
distinguishing sequence. -/
theorem homingNoDistMoore_separation :
    IsReduced homingNoDistMoore ∧
    IsHomingSeq homingNoDistMoore [false] ∧
    (∀ w : List Bool, ¬ IsDistinguishingSeq homingNoDistMoore w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    fin_cases s <;> fin_cases t
    · rfl
    · exfalso; have h := hst [true]; simp [homingNoDistMoore] at h
    · exfalso; have h := hst [false]; simp [homingNoDistMoore] at h
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · exfalso; have h := hst [true]; simp [homingNoDistMoore] at h
    · rfl
    · exfalso; have h := hst [true]; simp [homingNoDistMoore] at h
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · exfalso; have h := hst [false]; simp [homingNoDistMoore] at h
    · exfalso; have h := hst [true]; simp [homingNoDistMoore] at h
    · rfl
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · exfalso; have h := hst []; simp [homingNoDistMoore] at h
    · rfl
  · intro s t htr
    fin_cases s <;> fin_cases t <;> simp [homingNoDistMoore] at htr ⊢
  · intro w hw
    cases w with
    | nil =>
      have h01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
      simp at h01
    | cons a w =>
      cases a with
      | false =>
        have h01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [homingNoDistMoore])
        simp at h01
      | true =>
        have h02 := hw ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [homingNoDistMoore])
        simp at h02

/-- Every 3-state reduced Moore machine DOES possess a preset distinguishing sequence of length
at most `1`, proving that 4 states is strictly minimal for the Moore homing-vs-distinguishing
separation. -/
theorem moore56_three_state_reduced_has_distinguishing_seq {Q α Ω : Type*} [Fintype Q]
    (M : MooreMach Q α Ω) (hcard : Fintype.card Q = 3) (hRed : IsReduced M) :
    ∃ w : List α, w.length ≤ 1 ∧ IsDistinguishingSeq M w := by
  classical
  by_cases hinj : Function.Injective M.out
  · refine ⟨[], Nat.zero_le 1, fun s t htr => hinj ?_⟩
    simpa using htr
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨s₀, t₀, hout_eq, hne⟩ := hinj
    have hdist : ¬ Indist M s₀ t₀ := fun h => hne (hRed s₀ t₀ h)
    obtain ⟨w, hwlen, hwsep⟩ := moore56_exists_distinguishing_word_sharp M hdist
    have hw1 : w.length ≤ 1 := by omega
    refine ⟨w, hw1, ?_⟩
    intro x y hxy
    have hthird : ∀ z : Q, z = s₀ ∨ z = t₀ ∨ M.out z ≠ M.out s₀ := by
      intro z
      by_cases hzs : z = s₀
      · exact Or.inl hzs
      · by_cases hzt : z = t₀
        · exact Or.inr (Or.inl hzt)
        · right; right
          intro hzo
          have hall : ∀ q : Q, M.out q = M.out s₀ := by
            intro q
            have h3 : ({s₀, t₀, z} : Finset Q).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · exact fun h => hzt h.symm
              · simp [hne, Ne.symm hzs]
            have huniv : ({s₀, t₀, z} : Finset Q) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [h3, hcard])
            have hq : q ∈ ({s₀, t₀, z} : Finset Q) := by rw [huniv]; exact Finset.mem_univ q
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · rfl
            · exact hout_eq.symm
            · exact hzo
          have hstab0 : ∀ a b, IndistK M 0 a b ↔ IndistK M 1 a b := by
            intro a b
            refine ⟨fun _ => (indistK_succ_iff M 0 a b).mpr
              ⟨(hall a).trans (hall b).symm, fun c =>
                (indistK_zero_iff M _ _).mpr ((hall _).trans (hall _).symm)⟩,
              indistK_mono_succ M 0⟩
          have h0 := moore56_partition_stabilization M 0 hstab0 s₀ t₀
          exact hdist (h0.mp ((indistK_zero_iff M s₀ t₀).mpr hout_eq))
    have hxy_out : M.out x = M.out y := by
      have hhead := congrArg List.head? hxy
      cases w <;> simpa using hhead
    rcases hthird x with rfl | rfl | hx_out <;> rcases hthird y with rfl | rfl | hy_out
    · rfl
    · exact False.elim (hwsep hxy)
    · exact False.elim (hy_out hxy_out.symm)
    · exact False.elim (hwsep hxy.symm)
    · rfl
    · exact False.elim (hy_out (hout_eq.trans hxy_out).symm)
    · exact False.elim (hx_out hxy_out)
    · exact False.elim (hx_out (hxy_out.trans hout_eq.symm))
    · by_contra hxy_ne
      have h4 : ({s₀, t₀, x, y} : Finset Q).card = 4 := by
        have hxs : x ≠ s₀ := fun h => hx_out (by rw [h])
        have hxt : x ≠ t₀ := fun h => hx_out (by rw [h, hout_eq])
        have hys : y ≠ s₀ := fun h => hy_out (by rw [h])
        have hyt : y ≠ t₀ := fun h => hy_out (by rw [h, hout_eq])
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hxy_ne
        · simp [Ne.symm hxt, Ne.symm hyt]
        · simp [hne, Ne.symm hxs, Ne.symm hys]
      have hle := Finset.card_le_univ ({s₀, t₀, x, y} : Finset Q)
      rw [h4, hcard] at hle
      omega

/-! ### Sharpness 3: Černý Extremal Family and Kernel-Verified Optimality (`n = 2, 3, 4`) -/

/-- The classic `n`-state Černý automaton (`n ≥ 2`) over `Bool`: `false` performs the cyclic
shift `i ↦ (i + 1) mod n`, while `true` sends `n - 1 ↦ 0` and fixes every `i < n - 1`. -/
def cernyMach (n : ℕ) (hn : 2 ≤ n) : MooreMach (Fin n) Bool Bool where
  step i a :=
    if a then
      if i.val = n - 1 then ⟨0, by omega⟩ else i
    else
      ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  out i := decide (i.val = 0)

/-- The classic Černý synchronizing word `b (a^{n-1} b)^{n-2}` of exact length `(n - 1)²`. -/
def cernySyncWord (n : ℕ) : List Bool :=
  true :: (List.replicate (n - 2) (List.replicate (n - 1) false ++ [true])).flatten

/-- `cernySyncWord n` has exact length `(n - 1)^2` for every `n ≥ 2`. -/
theorem cernySyncWord_length (n : ℕ) (hn : 2 ≤ n) :
    (cernySyncWord n).length = (n - 1) ^ 2 := by
  have hrep_flat : ∀ (k : ℕ) (l : List Bool), (List.replicate k l).flatten.length = k * l.length := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  have hlen : (cernySyncWord n).length = (n - 2) * (n - 1 + 1) + 1 := by
    simp only [cernySyncWord, List.length_cons, hrep_flat, List.length_append,
      List.length_replicate, List.length_nil, Nat.zero_add]
  rw [hlen]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : k + 2 - 2 = k := by omega
  have h2 : k + 2 - 1 = k + 1 := by omega
  rw [h1, h2]
  ring

/-- Running `k` copies of `false` on `cernyMach n` shifts the state by `+k mod n`. -/
theorem cernyMach_run_false_rep (n : ℕ) (hn : 2 ≤ n) :
    ∀ (k : ℕ) (i : Fin n),
      ((cernyMach n hn).run i (List.replicate k false)).val = (i.val + k) % n := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    intro i
    rw [List.replicate_succ, MooreMach.run_cons, ih]
    simp only [cernyMach, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- One Černý block `a^{n-1} b` shrinks the upper bound `m` (`2 ≤ m ≤ n - 1`) to `m - 1`. -/
theorem cernyMach_block_shrink (n : ℕ) (hn : 2 ≤ n) {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n - 1)
    (i : Fin n) (hi : i.val < m) :
    ((cernyMach n hn).run i (List.replicate (n - 1) false ++ [true])).val < m - 1 := by
  rw [MooreMach.run_append]
  set j := (cernyMach n hn).run i (List.replicate (n - 1) false)
  have hj : j.val = (i.val + (n - 1)) % n := cernyMach_run_false_rep n hn (n - 1) i
  simp only [MooreMach.run_cons, MooreMach.run_nil, cernyMach, ↓reduceIte]
  by_cases hi0 : i.val = 0
  · have hjval : j.val = n - 1 := by
      rw [hj, hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simp [hjval]
    omega
  · have hjval : j.val = i.val - 1 := by
      have hdiv : i.val + (n - 1) = n + (i.val - 1) := by omega
      rw [hj, hdiv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hjne : j.val ≠ n - 1 := by omega
    split_ifs with h
    · exact False.elim (hjne h)
    · rw [hjval]
      omega

/-- `cernySyncWord n` synchronizes `cernyMach n` to state `0` for every `n ≥ 2`. -/
theorem cernyMach_syncWord (n : ℕ) (hn : 2 ≤ n) :
    IsSyncWord (cernyMach n hn) (cernySyncWord n) := by
  have hblocks : ∀ (k : ℕ), k ≤ n - 2 → ∀ (i : Fin n), i.val < n - 1 →
      ((cernyMach n hn).run i
        ((List.replicate k (List.replicate (n - 1) false ++ [true])).flatten)).val < n - 1 - k := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      simpa using hi
    | succ k ih =>
      intro hk i hi
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, MooreMach.run_append]
      have hprev := ih (by omega) i hi
      have hsh := cernyMach_block_shrink n hn (m := n - 1 - k) (by omega) (by omega) _ hprev
      omega
  have hto0 : ∀ s : Fin n, (cernyMach n hn).run s (cernySyncWord n) = ⟨0, by omega⟩ := by
    intro s
    simp only [cernySyncWord, MooreMach.run_cons]
    have hafter_b : ((cernyMach n hn).step s true).val < n - 1 := by
      simp only [cernyMach, ↓reduceIte]
      split_ifs with h
      · simp; omega
      · omega
    have hlt := hblocks (n - 2) le_rfl ((cernyMach n hn).step s true) hafter_b
    exact Fin.ext (show ((cernyMach n hn).run ((cernyMach n hn).step s true)
      ((List.replicate (n - 2) (List.replicate (n - 1) false ++ [true])).flatten)).val = 0 by
      omega)
  intro s t
  rw [hto0 s, hto0 t]

/-! #### Bitmask Subset-Automaton BFS Verifier (Kernel `decide`) -/

/-- Encodes a subset of `Fin n` as a `Nat` bitmask by updating bit `j` under `step · a`. -/
def stepBitmask {n : ℕ} (step : Fin n → Bool → Fin n) (mask : ℕ) (a : Bool) : ℕ :=
  (List.finRange n).foldl (fun acc i =>
    if mask.testBit i.val then acc ||| (1 <<< (step i a).val) else acc) 0

/-- Bitmask with all `n` bits `0..n-1` set (`2^n - 1`). -/
def fullBitmask (n : ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc ||| (1 <<< i.val)) 0

/-- Returns `true` iff `mask` is a singleton bitmask `2^j` for some `j : Fin n`. -/
def isSingletonMask (n : ℕ) (mask : ℕ) : Bool :=
  (List.finRange n).any (fun j => mask == (1 <<< j.val))

/-- Deduplicates a list of natural-number bitmasks while keeping membership identical. -/
def dedupMasks : List ℕ → List ℕ
  | [] => []
  | m :: ms =>
      let rest := dedupMasks ms
      if m ∈ rest then rest else m :: rest

/-- One BFS frontier step over bitmasks under both Boolean input symbols. -/
def stepFrontier {n : ℕ} (step : Fin n → Bool → Fin n) (front : List ℕ) : List ℕ :=
  dedupMasks (front.flatMap (fun m => [stepBitmask step m false, stepBitmask step m true]))

/-- Checks whether no singleton bitmask is reachable within `d` steps from frontier `front`. -/
def noSingletonWithin {n : ℕ} (step : Fin n → Bool → Fin n) : ℕ → List ℕ → Bool
  | 0, front => front.all (fun m => !isSingletonMask n m)
  | d + 1, front =>
      front.all (fun m => !isSingletonMask n m) &&
        noSingletonWithin step d (stepFrontier step front)

/-- Bit `m` of `1` is `false` whenever `0 < m`. -/
theorem testBit_one_of_pos {m : ℕ} (hm : 0 < m) : Nat.testBit 1 m = false := by
  cases h : Nat.testBit 1 m with
  | false => rfl
  | true =>
    exfalso
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    omega

/-- Bitwise `foldl` OR sets bit `k` iff either the initial accumulator had bit `k` or some
element `i ∈ l` satisfies the predicate and maps to `k`. -/
theorem testBit_foldl_or {n : ℕ} (f : Fin n → Fin n) (p : Fin n → Bool) :
    ∀ (l : List (Fin n)) (acc k : ℕ),
      (l.foldl (fun a i => if p i then a ||| (1 <<< (f i).val) else a) acc).testBit k =
        (acc.testBit k || l.any (fun i => p i && decide ((f i).val = k))) := by
  intro l
  induction l with
  | nil => intro acc k; simp
  | cons x xs ih =>
    intro acc k
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hp : p x with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hkx : (f x).val = k
      · subst hkx
        simp
      · have hne : decide ((f x).val = k) = false := decide_eq_false hkx
        have hbit : (decide ((f x).val ≤ k) && Nat.testBit 1 (k - (f x).val)) = false := by
          by_cases hle : (f x).val ≤ k
          · have h1 : Nat.testBit 1 (k - (f x).val) = false := testBit_one_of_pos (by omega)
            simp [hle, h1]
          · simp [hle]
        rw [hbit, hne]
        simp

/-- Every bit `i < n` is set in `fullBitmask n`. -/
theorem testBit_fullBitmask (n : ℕ) (i : Fin n) : (fullBitmask n).testBit i.val = true := by
  unfold fullBitmask
  have h := testBit_foldl_or (n := n) id (fun _ => true) (List.finRange n) 0 i.val
  simp only [id_eq, ↓reduceIte] at h
  rw [h]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    Bool.true_and, decide_eq_true_eq]
  exact ⟨i, rfl⟩

/-- `stepBitmask` preserves the image-set invariant on bit `k`. -/
theorem testBit_stepBitmask {n : ℕ} (step : Fin n → Bool → Fin n) (mask : ℕ) (a : Bool)
    (i : Fin n) (hi : mask.testBit i.val = true) :
    (stepBitmask step mask a).testBit (step i a).val = true := by
  unfold stepBitmask
  rw [testBit_foldl_or (f := fun j => step j a) (p := fun j => mask.testBit j.val)]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨i, hi, rfl⟩

/-- Exact bitmask characterization of `stepBitmask`: bit `k` is set iff some `i` with bit `i`
set in `mask` transitions to `k` under `a`. -/
theorem testBit_stepBitmask_iff {n : ℕ} (step : Fin n → Bool → Fin n) (mask : ℕ) (a : Bool)
    (k : ℕ) :
    (stepBitmask step mask a).testBit k = true ↔
      ∃ i : Fin n, mask.testBit i.val = true ∧ (step i a).val = k := by
  unfold stepBitmask
  rw [testBit_foldl_or (f := fun j => step j a) (p := fun j => mask.testBit j.val)]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]

/-- `dedupMasks` preserves exact list membership. -/
theorem mem_dedupMasks (m : ℕ) (l : List ℕ) : m ∈ dedupMasks l ↔ m ∈ l := by
  induction l with
  | nil => simp [dedupMasks]
  | cons x xs ih =>
    simp only [dedupMasks]
    split_ifs with h
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun he => by subst he; exact ih.mp h) id⟩
    · simp [ih]

/-- Iterated bitmask evolution along a word `w`. -/
def runBitmask {n : ℕ} (step : Fin n → Bool → Fin n) : ℕ → List Bool → ℕ
  | mask, [] => mask
  | mask, a :: w => runBitmask step (stepBitmask step mask a) w

/-- Bit `k` is set in `runBitmask step (fullBitmask n) w` iff some `s : Fin n` lands at `k`
under `w`. -/
theorem testBit_runBitmask_full {n : ℕ} {Ω : Type*} (M : MooreMach (Fin n) Bool Ω) (w : List Bool) :
    ∀ (k : ℕ), (runBitmask M.step (fullBitmask n) w).testBit k = true ↔
      ∃ s : Fin n, (M.run s w).val = k := by
  have hlt_full : ∀ k, (fullBitmask n).testBit k = true → k < n := by
    intro k hk
    unfold fullBitmask at hk
    have h := testBit_foldl_or (n := n) id (fun _ => true) (List.finRange n) 0 k
    simp only [id_eq, ↓reduceIte] at h
    rw [h] at hk
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
      Bool.true_and, decide_eq_true_eq] at hk
    obtain ⟨i, rfl⟩ := hk
    exact i.isLt
  have hgen' : ∀ (w : List Bool) (mask : ℕ),
      (∀ k, mask.testBit k = true → k < n) →
      ∀ (k : ℕ), (runBitmask M.step mask w).testBit k = true ↔
        ∃ s : Fin n, mask.testBit s.val = true ∧ (M.run s w).val = k := by
    intro w
    induction w with
    | nil =>
      intro mask hlt k
      simp only [runBitmask, MooreMach.run_nil]
      constructor
      · intro hk
        exact ⟨⟨k, hlt k hk⟩, hk, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact hs
    | cons a w ih =>
      intro mask _ k
      simp only [runBitmask, MooreMach.run_cons]
      have hlt_step : ∀ j, (stepBitmask M.step mask a).testBit j = true → j < n := by
        intro j hj
        rw [testBit_stepBitmask_iff] at hj
        obtain ⟨i, _, rfl⟩ := hj
        exact (M.step i a).isLt
      rw [ih _ hlt_step]
      constructor
      · rintro ⟨q, hq, hrun⟩
        rw [testBit_stepBitmask_iff] at hq
        obtain ⟨s, hs, hsq⟩ := hq
        exact ⟨s, hs, by rw [Fin.ext hsq]; exact hrun⟩
      · rintro ⟨s, hs, hrun⟩
        exact ⟨M.step s a, testBit_stepBitmask M.step mask a s hs, hrun⟩
  intro k
  rw [hgen' w (fullBitmask n) hlt_full k]
  constructor
  · rintro ⟨s, _, hrun⟩; exact ⟨s, hrun⟩
  · rintro ⟨s, hrun⟩; exact ⟨s, testBit_fullBitmask n s, hrun⟩

/-- If `w` synchronizes `M` (on `Fin n`, `n ≥ 1`), then `runBitmask M.step (fullBitmask n) w`
is a singleton bitmask. -/
theorem isSingletonMask_of_isSyncWord {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    (M : MooreMach (Fin n) Bool Ω) {w : List Bool} (hsync : IsSyncWord M w) :
    isSingletonMask n (runBitmask M.step (fullBitmask n) w) = true := by
  let q₀ : Fin n := M.run ⟨0, hn⟩ w
  have heq_mask : runBitmask M.step (fullBitmask n) w = 1 <<< q₀.val := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hkq : k = q₀.val
    · subst hkq
      have hL : (runBitmask M.step (fullBitmask n) w).testBit q₀.val = true :=
        (testBit_runBitmask_full M w q₀.val).mpr ⟨⟨0, hn⟩, rfl⟩
      rw [hL]
      simp
    · have hL : (runBitmask M.step (fullBitmask n) w).testBit k = false := by
        by_contra hne
        have ht : (runBitmask M.step (fullBitmask n) w).testBit k = true := by
          cases h : (runBitmask M.step (fullBitmask n) w).testBit k <;> simp_all
        obtain ⟨s, hs⟩ := (testBit_runBitmask_full M w k).mp ht
        have hsq : M.run s w = q₀ := hsync s ⟨0, hn⟩
        rw [hsq] at hs
        exact hkq hs.symm
      have hR : (1 <<< q₀.val).testBit k = false := by
        simp only [Nat.testBit_shiftLeft, ge_iff_le]
        by_cases hle : q₀.val ≤ k
        · have h1 : Nat.testBit 1 (k - q₀.val) = false := testBit_one_of_pos (by omega)
          simp [hle, h1]
        · simp [hle]
      rw [hL, hR]
  rw [heq_mask]
  unfold isSingletonMask
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨q₀, rfl⟩

/-- Soundness of `noSingletonWithin`: if `noSingletonWithin M.step d [fullBitmask n] = true`,
then no word of length `≤ d` synchronizes `M`. -/
theorem noSingletonWithin_sound {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    (M : MooreMach (Fin n) Bool Ω) (d : ℕ)
    (hcheck : noSingletonWithin M.step d [fullBitmask n] = true) :
    ∀ w : List Bool, w.length ≤ d → ¬ IsSyncWord M w := by
  have hgen : ∀ (d : ℕ) (front : List ℕ),
      noSingletonWithin M.step d front = true →
      ∀ (m : ℕ), m ∈ front → ∀ (w : List Bool), w.length ≤ d →
        isSingletonMask n (runBitmask M.step m w) = false := by
    intro d
    induction d with
    | zero =>
      intro front hchk m hm w hw
      cases w with
      | nil =>
        simp only [noSingletonWithin, List.all_eq_true, Bool.not_eq_true'] at hchk
        exact hchk m hm
      | cons _ _ => simp at hw
    | succ d ih =>
      intro front hchk m hm w hw
      simp only [noSingletonWithin, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
      cases w with
      | nil => exact hchk.1 m hm
      | cons a w =>
        simp only [List.length_cons] at hw
        have hm' : stepBitmask M.step m a ∈ stepFrontier M.step front := by
          unfold stepFrontier
          rw [mem_dedupMasks, List.mem_flatMap]
          refine ⟨m, hm, ?_⟩
          cases a <;> simp
        exact ih (stepFrontier M.step front) hchk.2 (stepBitmask M.step m a) hm' w (by omega)
  intro w hw hsync
  have hfalse := hgen d [fullBitmask n] hcheck (fullBitmask n) (List.mem_cons_self ..) w hw
  have htrue := isSingletonMask_of_isSyncWord hn M hsync
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Exact optimality of `cernySyncWord` for `n = 2`: shortest synchronizing word length is
`1 = (2 - 1)²` (verified in-kernel by `decide`). -/
theorem cernyMach_2_exact_optimal :
    IsSyncWord (cernyMach 2 (by omega)) (cernySyncWord 2) ∧
    (cernySyncWord 2).length = 1 ∧
    (∀ w : List Bool, w.length < 1 → ¬ IsSyncWord (cernyMach 2 (by omega)) w) := by
  have hchk : noSingletonWithin (cernyMach 2 (by omega)).step 0 [fullBitmask 2] = true := by decide
  refine ⟨cernyMach_syncWord 2 (by omega), cernySyncWord_length 2 (by omega), ?_⟩
  intro w hw
  exact noSingletonWithin_sound (by omega) (cernyMach 2 (by omega)) 0 hchk w (by omega)

/-- Exact optimality of `cernySyncWord` for `n = 3`: shortest synchronizing word length is
`4 = (3 - 1)²` (verified in-kernel by `decide`). -/
theorem cernyMach_3_exact_optimal :
    IsSyncWord (cernyMach 3 (by omega)) (cernySyncWord 3) ∧
    (cernySyncWord 3).length = 4 ∧
    (∀ w : List Bool, w.length < 4 → ¬ IsSyncWord (cernyMach 3 (by omega)) w) := by
  have hchk : noSingletonWithin (cernyMach 3 (by omega)).step 3 [fullBitmask 3] = true := by decide
  refine ⟨cernyMach_syncWord 3 (by omega), cernySyncWord_length 3 (by omega), ?_⟩
  intro w hw
  exact noSingletonWithin_sound (by omega) (cernyMach 3 (by omega)) 3 hchk w (by omega)

/-- Exact optimality of `cernySyncWord` for `n = 4`: shortest synchronizing word length is
`9 = (4 - 1)²` (verified in-kernel by `decide`). -/
theorem cernyMach_4_exact_optimal :
    IsSyncWord (cernyMach 4 (by omega)) (cernySyncWord 4) ∧
    (cernySyncWord 4).length = 9 ∧
    (∀ w : List Bool, w.length < 9 → ¬ IsSyncWord (cernyMach 4 (by omega)) w) := by
  have hchk : noSingletonWithin (cernyMach 4 (by omega)).step 8 [fullBitmask 4] = true := by decide
  refine ⟨cernyMach_syncWord 4 (by omega), cernySyncWord_length 4 (by omega), ?_⟩
  intro w hw
  exact noSingletonWithin_sound (by omega) (cernyMach 4 (by omega)) 8 hchk w (by omega)

/-- Concrete 2-state parity-toggle machine for verified `decideMooreEquiv` witnesses. -/
def parityMach2 : MooreMach (Fin 2) Bool Bool where
  step q a := if a then ⟨1 - q.val, by omega⟩ else q
  out q := decide (q.val = 1)

/-- Redundant 4-state double-cover of `parityMach2` (states `0, 2` even; `1, 3` odd). -/
def parityMach4 : MooreMach (Fin 4) Bool Bool where
  step q a := if a then ⟨(q.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ else q
  out q := decide (q.val % 2 = 1)

/-- Kernel-verified decider witnesses: `parityMach2` and `parityMach4` are equivalent from `0`,
inequivalent from `(0, 1)`, `cernyMach 3` is synchronizable, and `parityMach2` is not
synchronizable (all verified in-kernel by `decide`). -/
theorem moore56_decider_witnesses :
    MachEquiv parityMach2 ⟨0, by omega⟩ parityMach4 ⟨0, by omega⟩ ∧
    ¬ MachEquiv parityMach2 ⟨0, by omega⟩ parityMach4 ⟨1, by omega⟩ ∧
    IsSynchronizable (cernyMach 3 (by omega)) ∧
    ¬ IsSynchronizable parityMach2 := by
  refine ⟨(decideMooreEquiv_iff _ _ _ _).mp (by decide),
    fun h => by
      have ht := (decideMooreEquiv_iff parityMach2 ⟨0, by omega⟩ parityMach4 ⟨1, by omega⟩).mpr h
      have hf : decideMooreEquiv parityMach2 ⟨0, by omega⟩ parityMach4 ⟨1, by omega⟩ = false := by
        decide
      rw [hf] at ht
      exact Bool.noConfusion ht,
    (decideSynchronizable_iff _).mp (by decide),
    fun h => by
      have ht := (decideSynchronizable_iff parityMach2).mpr h
      have hf : decideSynchronizable parityMach2 = false := by decide
      rw [hf] at ht
      exact Bool.noConfusion ht⟩

/-- **Flagship Theorem 3 (`moore56_sharpness_and_concrete_witnesses`):**
Collects all three sharpness pillars and kernel-verified concrete witnesses:
1. Tight `n - 2` Moore (`chainMoore n`) and `n - 1` Mealy (`chainMealy n`) distinguishability
   lower bounds for every `n ≥ 2`.
2. Strict separation between preset homing and preset distinguishing sequences (`homingNoDistMealy`
   with 3 states, `homingNoDistMoore` with 4 states, and optimality of 4 states for Moore machines).
3. Černý extremal family `cernyMach n` with explicit `(n - 1)²` synchronizing words for all `n ≥ 2`,
   kernel-verified exact shortest-length optimality `(n - 1)²` for `n = 2, 3, 4`, and verified
   `decideMooreEquiv` / `decideSynchronizable` witnesses. -/
theorem moore56_sharpness_and_concrete_witnesses :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ w : List Unit, w.length < n - 2 →
        (chainMoore n).outTrace ⟨n - 2, by omega⟩ w =
          (chainMoore n).outTrace ⟨n - 1, by omega⟩ w) ∧
      (chainMoore n).outTrace ⟨n - 2, by omega⟩ (List.replicate (n - 2) ()) ≠
        (chainMoore n).outTrace ⟨n - 1, by omega⟩ (List.replicate (n - 2) ()) ∧
      (∀ w : List Unit, w.length < n - 1 →
        (chainMealy n).outTrace ⟨n - 2, by omega⟩ w =
          (chainMealy n).outTrace ⟨n - 1, by omega⟩ w) ∧
      (chainMealy n).outTrace ⟨n - 2, by omega⟩ (List.replicate (n - 1) ()) ≠
        (chainMealy n).outTrace ⟨n - 1, by omega⟩ (List.replicate (n - 1) ())) ∧
    ((∀ s t : Fin 3, MealyIndist homingNoDistMealy s t → s = t) ∧
      MealyIsHomingSeq homingNoDistMealy [false] ∧
      (∀ w : List Bool, ¬ MealyIsDistinguishingSeq homingNoDistMealy w) ∧
      IsReduced homingNoDistMoore ∧
      IsHomingSeq homingNoDistMoore [false] ∧
      (∀ w : List Bool, ¬ IsDistinguishingSeq homingNoDistMoore w)) ∧
    ((∀ (n : ℕ) (hn : 2 ≤ n),
        IsSyncWord (cernyMach n hn) (cernySyncWord n) ∧
        (cernySyncWord n).length = (n - 1) ^ 2) ∧
      (∀ w : List Bool, w.length < 1 → ¬ IsSyncWord (cernyMach 2 (by omega)) w) ∧
      (∀ w : List Bool, w.length < 4 → ¬ IsSyncWord (cernyMach 3 (by omega)) w) ∧
      (∀ w : List Bool, w.length < 9 → ¬ IsSyncWord (cernyMach 4 (by omega)) w) ∧
      MachEquiv parityMach2 ⟨0, by omega⟩ parityMach4 ⟨0, by omega⟩ ∧
      ¬ MachEquiv parityMach2 ⟨0, by omega⟩ parityMach4 ⟨1, by omega⟩ ∧
      IsSynchronizable (cernyMach 3 (by omega)) ∧
      ¬ IsSynchronizable parityMach2) :=
  ⟨fun n hn => ⟨(chainMoore_sharp n hn).1, (chainMoore_sharp n hn).2,
      (chainMealy_sharp n hn).1, (chainMealy_sharp n hn).2⟩,
   ⟨homingNoDistMealy_separation.1, homingNoDistMealy_separation.2.1,
      homingNoDistMealy_separation.2.2, homingNoDistMoore_separation.1,
      homingNoDistMoore_separation.2.1, homingNoDistMoore_separation.2.2⟩,
   ⟨fun n hn => ⟨cernyMach_syncWord n hn, cernySyncWord_length n hn⟩,
      cernyMach_2_exact_optimal.2.2, cernyMach_3_exact_optimal.2.2,
      cernyMach_4_exact_optimal.2.2, moore56_decider_witnesses.1,
      moore56_decider_witnesses.2.1, moore56_decider_witnesses.2.2.1,
      moore56_decider_witnesses.2.2.2⟩⟩

end SharpnessWitnesses

end PNP.Moore56GedankenExperimentsTheorem
