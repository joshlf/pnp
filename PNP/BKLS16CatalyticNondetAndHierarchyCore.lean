/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Catalytic Computation (`BKLS '16/'18`): `CNL ⊆ ZPP` and Conditional `CNL = co-CNL`

This module formalizes the nondeterministic catalytic space results of Harry Buhrman, Michal
Koucký, Bruno Loff, and Florian Speelman, *Catalytic Space: Non-determinism and Hierarchy*,
*STACS 2016* (`doi:10.4230/LIPIcs.STACS.2016.24`) and *Theory of Computing Systems* 62:116–135
(2018, `doi:10.1007/s00224-017-9784-7`). Complementary Lean 4 machine definitions for basic
catalytic space appear in `https://github.com/cslib-community/cslib-frontier`
(`CatalyticSpace.lean`) and are credited without duplication.

## Main Components

1. **Nondeterministic Catalytic Machines & Every-Branch Restoration Guard (`Section 1`):**
   - Defines `CatNDMachine Clean Cat Inp` and bit-level `BitCatNDMachine s c Inp`.
   - Enforces the mandatory every-branch restoration guard `RestoresOnHalt` together with
     `CanReachHalt`: every halting configuration reachable from `(M.start, τ)` restores `τ`
     identically, and every reachable intermediate state can still reach a halting state.
2. **Disjoint Basins & Unconditional `CNL ⊆ ZPP` (`Section 2`):**
   - Proves `reachable_disjoint_of_restores`: distinct initial tapes `τ₁ ≠ τ₂` have pairwise
     disjoint reachable configuration basins (`sum_card_reachableFinset_le`).
   - Proves `good_tapes_strict_majority`: strictly more than `1/2` of initial catalytic tapes have
     reachable basin cardinality `≤ 2 * Fintype.card Clean`.
   - Implements the constructive bounded-BFS simulator `bfsRun` and proves zero-error soundness
     (`bfsRun_sound`), majority success (`bfsRun_majority_success`), and `bkls16_cnl_subset_zpp`
     (`InCNL L → InZPP L`).
3. **Negative Controls (`Section 3`):**
   - Concrete `ZMod 5` 4-register witness (`Fin 4 → ZMod 5`, `625` tapes): inverting every branch
     restores `625 / 625` catalytic tapes (`zmod5BranchStepInv_left`), while failing to invert a
     rejecting branch corrupts **`480 / 625`** catalytic tapes (`zmod5_uninverted_corrupts_480`).
   - Explicit leaky-reject machine witness `leakyRejectWitness` demonstrating basin collision and
     `RestoresOnHalt` failure when rejecting branches omit restoration.
4. **Conditional `CNL = co-CNL` via Hashed Immerman–Szelepcsényi (`Section 4`):**
   - Constructs the explicit hashed Immerman–Szelepcsényi machine `complementCatNDMachine` using a
     seed-indexed `(mask, hash)` pair family, proves unconditional `RestoresOnHalt` and
     `CanReachHalt` across all branches (aborting bad guesses only after restoring `τ`), and
     proves `bkls16_conditional_cnl_eq_cocnl` whenever a good-pair majority family exists (as
     furnished by a PRG against polynomial-size good-pair predicates, backed by the proved
     probabilistic density theorem `exists_good_pair_majority_bound`).
-/

namespace PNP.BKLS16CatalyticNondetAndHierarchyCore

open scoped BigOperators

/-! ## Section 1: Nondeterministic Catalytic Machines & Restoration Guards -/

/-- A nondeterministic catalytic machine with clean states `Clean`, catalytic tapes `Cat`, and
input type `Inp`. Each transition produces a finite list of successor configurations. -/
structure CatNDMachine (Clean Cat Inp : Type) where
  -- Nondeterministic transition relation represented as a finite successor list.
  step : Inp → Clean × Cat → List (Clean × Cat)
  -- Initial clean state.
  start : Clean
  -- Halting clean states.
  halted : Clean → Bool
  -- Accepting clean states.
  accept : Clean → Bool

/-- Bit-level nondeterministic catalytic machine with `s` clean bits and `c` catalytic bits. -/
abbrev BitCatNDMachine (s c : Nat) (Inp : Type) :=
  CatNDMachine (Fin (2 ^ s)) (Fin c → Bool) Inp

section MachineReach

variable {Clean Cat Inp : Type}

/-- Exact `k`-step reachability relation in `M` on input `x`. -/
inductive ReachStep (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    Nat → Clean × Cat → Clean × Cat → Prop where
  | refl (u : Clean × Cat) : ReachStep M x 0 u u
  | step {k : Nat} {u v w : Clean × Cat} :
      ReachStep M x k u v → w ∈ M.step x v → ReachStep M x (k + 1) u w

/-- Multi-step reachability in `M` on input `x`. -/
def Reach (M : CatNDMachine Clean Cat Inp) (x : Inp) (u v : Clean × Cat) : Prop :=
  ∃ k : Nat, ReachStep M x k u v

/-- Bounded-length reachability in at most `d` steps. -/
def ReachWithin (M : CatNDMachine Clean Cat Inp) (x : Inp) (d : Nat)
    (u v : Clean × Cat) : Prop :=
  ∃ k ≤ d, ReachStep M x k u v

/-- Transitivity of `ReachStep`. -/
theorem reachStep_add {M : CatNDMachine Clean Cat Inp} {x : Inp} {a b : Nat}
    {u v w : Clean × Cat} (h1 : ReachStep M x a u v) (h2 : ReachStep M x b v w) :
    ReachStep M x (a + b) u w := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih =>
    rw [← Nat.add_assoc]
    exact ReachStep.step (ih h1) hstep

private theorem reachStep_split {M : CatNDMachine Clean Cat Inp} {x : Inp} {k : Nat}
    {u w : Clean × Cat} (h : ReachStep M x k u w) :
    ∀ j ≤ k, ∃ v, ReachStep M x j u v ∧ ReachStep M x (k - j) v w := by
  induction h with
  | refl =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨_, ReachStep.refl _, ReachStep.refl _⟩
  | @step k' _ v' w' hrv hw ih =>
    intro j hj
    by_cases hjlt : j ≤ k'
    · obtain ⟨z, hz1, hz2⟩ := ih j hjlt
      have hstep : ReachStep M x (k' + 1 - j) z w' := by
        rw [show k' + 1 - j = (k' - j) + 1 by omega]
        exact ReachStep.step hz2 hw
      exact ⟨z, hz1, hstep⟩
    · have hjeq : j = k' + 1 := by omega
      subst hjeq
      rw [Nat.sub_self]
      exact ⟨w', ReachStep.step hrv hw, ReachStep.refl w'⟩

private theorem reachStep_closed_mem {M : CatNDMachine Clean Cat Inp} {x : Inp}
    {S : Set (Clean × Cat)} (hclosed : ∀ u ∈ S, ∀ w ∈ M.step x u, w ∈ S)
    {k : Nat} {u v : Clean × Cat} (h : ReachStep M x k u v) (hu : u ∈ S) : v ∈ S := by
  induction h with
  | refl => exact hu
  | step _ hstep ih => exact hclosed _ (ih hu) _ hstep

/-- Transitivity of `Reach`. -/
theorem reach_trans {M : CatNDMachine Clean Cat Inp} {x : Inp} {u v w : Clean × Cat}
    (h1 : Reach M x u v) (h2 : Reach M x v w) : Reach M x u w := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, reachStep_add ha hb⟩

/-- Reflexivity of `Reach`. -/
theorem reach_refl (M : CatNDMachine Clean Cat Inp) (x : Inp) (u : Clean × Cat) :
    Reach M x u u :=
  ⟨0, ReachStep.refl u⟩

/-- Single-step inclusion into `Reach`. -/
theorem reach_of_mem_step {M : CatNDMachine Clean Cat Inp} {x : Inp} {u v : Clean × Cat}
    (h : v ∈ M.step x u) : Reach M x u v :=
  ⟨1, ReachStep.step (ReachStep.refl u) h⟩

/-- Every `ReachWithin` path is also a `Reach` path. -/
theorem reach_of_reachWithin {M : CatNDMachine Clean Cat Inp} {x : Inp} {d : Nat}
    {u v : Clean × Cat} (h : ReachWithin M x d u v) : Reach M x u v :=
  ⟨h.choose, h.choose_spec.2⟩

/-- Monotonicity of `ReachWithin` in the step bound `d`. -/
theorem reachWithin_mono {M : CatNDMachine Clean Cat Inp} {x : Inp} {d₁ d₂ : Nat}
    (hd : d₁ ≤ d₂) {u v : Clean × Cat} (h : ReachWithin M x d₁ u v) :
    ReachWithin M x d₂ u v :=
  ⟨h.choose, le_trans h.choose_spec.1 hd, h.choose_spec.2⟩

/-- Extending a bounded walk by one transition step. -/
theorem reachWithin_step {M : CatNDMachine Clean Cat Inp} {x : Inp} {d : Nat}
    {u v w : Clean × Cat} (h : ReachWithin M x d u v) (hs : w ∈ M.step x v) :
    ReachWithin M x (d + 1) u w :=
  ⟨h.choose + 1, Nat.add_le_add_right h.choose_spec.1 1, ReachStep.step h.choose_spec.2 hs⟩

/-- Decomposing a `(d + 1)`-step bounded walk into either a `d`-step walk or a predecessor step. -/
theorem reachWithin_succ_iff {M : CatNDMachine Clean Cat Inp} {x : Inp} {d : Nat}
    {u w : Clean × Cat} :
    ReachWithin M x (d + 1) u w ↔
      ReachWithin M x d u w ∨ ∃ v, ReachWithin M x d u v ∧ w ∈ M.step x v := by
  constructor
  · rintro ⟨k, hk, hstep⟩
    cases hstep with
    | refl => exact Or.inl ⟨0, Nat.zero_le d, ReachStep.refl u⟩
    | @step k' _ v _ hkv hvw =>
      exact Or.inr ⟨v, ⟨k', by omega, hkv⟩, hvw⟩
  · rintro (h | ⟨v, hv, hvw⟩)
    · exact reachWithin_mono (Nat.le_succ d) h
    · exact reachWithin_step hv hvw

/-- **Every-branch restoration guard:** every halting configuration reachable from `(M.start, τ)`
has its catalytic tape restored identically to `τ`. -/
def RestoresOnHalt (M : CatNDMachine Clean Cat Inp) (x : Inp) : Prop :=
  ∀ (τ : Cat) (q : Clean) (τ' : Cat),
    M.halted q = true → Reach M x (M.start, τ) (q, τ') → τ' = τ

/-- **Halting reachability guard:** every configuration reachable from `(M.start, τ)` can still
reach at least one halting configuration. -/
def CanReachHalt (M : CatNDMachine Clean Cat Inp) (x : Inp) : Prop :=
  ∀ (τ : Cat) (u : Clean × Cat),
    Reach M x (M.start, τ) u → ∃ q τ', M.halted q = true ∧ Reach M x u (q, τ')

/-- Catalytic nondeterministic decision specification on input `x`. -/
def DecidesOn (M : CatNDMachine Clean Cat Inp) (x : Inp) (target : Bool) : Prop :=
  RestoresOnHalt M x ∧
  CanReachHalt M x ∧
  (target = true → ∀ τ : Cat,
    ∃ q : Clean, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
  (target = false → ∀ (τ : Cat) (q : Clean) (τ' : Cat),
    M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- Global nondeterministic catalytic decision of a predicate `L : Inp → Prop`. -/
def DecidesCatND (M : CatNDMachine Clean Cat Inp) (L : Inp → Prop) : Prop :=
  ∀ x : Inp,
    RestoresOnHalt M x ∧
    CanReachHalt M x ∧
    (L x → ∀ τ : Cat,
      ∃ q : Clean, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
    (¬ L x → ∀ (τ : Cat) (q : Clean) (τ' : Cat),
      M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

end MachineReach

/-- Word over `{false, true}` representing binary inputs. -/
abbrev Word := List Bool

/-- Language over binary words. -/
abbrev Lang := Word → Prop

/-- **Uniform Catalytic Nondeterministic Logspace (`CNL`):**
`L` is decided by a polynomial-size family of `BitCatNDMachine`s using `O(log n)` clean bits,
`poly(n)` catalytic bits, and satisfying both `RestoresOnHalt` and `CanReachHalt`. -/
def InCNL (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (s c : Nat) (M : BitCatNDMachine s c Word),
      s ≤ K * Nat.clog 2 (n + 2) ∧
      c ≤ (n + 2) ^ K ∧
      ∀ x : Word, x.length = n →
        RestoresOnHalt M x ∧
        CanReachHalt M x ∧
        (L x → ∀ τ : Fin c → Bool,
          ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
        (¬ L x → ∀ (τ : Fin c → Bool) q τ',
          M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- **Uniform Zero-Error Probabilistic Polynomial Time (`ZPP`):**
For every input length `n`, a finite coin space `Fin coins` with `coins ≥ 1` runs within
polynomial step budget `timeBound ≤ (n + 2) ^ K`, never errs (`some b → (b = true ↔ L x)`), and
succeeds (`isSome`) on strictly more than `1/2` of all coin strings. -/
def InZPP (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (coins timeBound : Nat) (run : Word → Fin coins → Option Bool),
      1 ≤ coins ∧
      timeBound ≤ (n + 2) ^ K ∧
      ∀ x : Word, x.length = n →
        (∀ r : Fin coins, ∀ b : Bool, run x r = some b → (b = true ↔ L x)) ∧
        coins < 2 * (Finset.univ.filter fun r : Fin coins => (run x r).isSome).card

/-! ## Section 2: Disjoint Basins, Average-Size Bound, & `CNL ⊆ ZPP` -/

section DisjointBasins

variable {Clean Cat Inp : Type}

/-- **Disjoint Basins Lemma (`BKLS '16`):**
Under `RestoresOnHalt` and `CanReachHalt`, no configuration can belong to the reachable basins
of two distinct initial catalytic tapes `τ₁ ≠ τ₂`. -/
theorem reachable_disjoint_of_restores (M : CatNDMachine Clean Cat Inp) (x : Inp)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    {τ₁ τ₂ : Cat} {u : Clean × Cat}
    (h1 : Reach M x (M.start, τ₁) u) (h2 : Reach M x (M.start, τ₂) u) :
    τ₁ = τ₂ := by
  obtain ⟨q, τ', hq, hru⟩ := hhalt τ₁ u h1
  have h1' : Reach M x (M.start, τ₁) (q, τ') := reach_trans h1 hru
  have h2' : Reach M x (M.start, τ₂) (q, τ') := reach_trans h2 hru
  have e1 := hres τ₁ q τ' hq h1'
  have e2 := hres τ₂ q τ' hq h2'
  exact e1.symm.trans e2

variable [Fintype Clean] [Fintype Cat]

/-- Finite set of configurations reachable from `(M.start, τ)` on input `x`. -/
noncomputable def reachableFinset (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) :
    Finset (Clean × Cat) := by
  classical
  exact Finset.univ.filter fun u => Reach M x (M.start, τ) u

/-- Finite set of configurations reachable from `(M.start, τ)` in at most `d` steps. -/
noncomputable def reachableWithinFinset (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat)
    (d : Nat) : Finset (Clean × Cat) := by
  classical
  exact Finset.univ.filter fun u => ReachWithin M x d (M.start, τ) u

/-- Membership characterization of `reachableFinset`. -/
theorem mem_reachableFinset {M : CatNDMachine Clean Cat Inp} {x : Inp} {τ : Cat}
    {u : Clean × Cat} :
    u ∈ reachableFinset M x τ ↔ Reach M x (M.start, τ) u := by
  classical
  simp [reachableFinset]

/-- Membership characterization of `reachableWithinFinset`. -/
theorem mem_reachableWithinFinset {M : CatNDMachine Clean Cat Inp} {x : Inp} {τ : Cat}
    {d : Nat} {u : Clean × Cat} :
    u ∈ reachableWithinFinset M x τ d ↔ ReachWithin M x d (M.start, τ) u := by
  classical
  simp [reachableWithinFinset]

/-- Every `d`-bounded basin is a subset of the full reachable basin. -/
theorem reachableWithinFinset_subset (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat)
    (d : Nat) :
    reachableWithinFinset M x τ d ⊆ reachableFinset M x τ := by
  intro u hu
  rw [mem_reachableWithinFinset] at hu
  rw [mem_reachableFinset]
  exact reach_of_reachWithin hu

/-- At `d = 0`, `reachableWithinFinset` is the singleton `{(M.start, τ)}`. -/
theorem reachableWithinFinset_zero (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) :
    reachableWithinFinset M x τ 0 = {(M.start, τ)} := by
  ext u
  rw [mem_reachableWithinFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, hstep⟩
    have hk0 : k = 0 := by omega
    subst hk0
    cases hstep
    rfl
  · rintro rfl
    exact ⟨0, le_rfl, ReachStep.refl _⟩

/-- The start configuration `(M.start, τ)` always belongs to `reachableFinset M x τ`. -/
theorem start_mem_reachableFinset (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) :
    (M.start, τ) ∈ reachableFinset M x τ :=
  mem_reachableFinset.mpr (reach_refl M x (M.start, τ))

/-- Every reachable basin is nonempty. -/
theorem card_reachableFinset_pos (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) :
    1 ≤ (reachableFinset M x τ).card :=
  Finset.card_pos.mpr ⟨(M.start, τ), start_mem_reachableFinset M x τ⟩

/-- **Total Configuration Counting Bound:**
Since `{reachableFinset M x τ | τ : Cat}` are pairwise disjoint subsets of `Clean × Cat`, the
sum of their cardinalities is at most `Fintype.card Clean * Fintype.card Cat`. -/
theorem sum_card_reachableFinset_le (M : CatNDMachine Clean Cat Inp) (x : Inp)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    ∑ τ : Cat, (reachableFinset M x τ).card ≤ Fintype.card Clean * Fintype.card Cat := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Cat) (reachableFinset M x) := by
    intro τ₁ _ τ₂ _ hne
    change Disjoint (reachableFinset M x τ₁) (reachableFinset M x τ₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (reachable_disjoint_of_restores M x hres hhalt
      (mem_reachableFinset.mp hu1) (mem_reachableFinset.mp hu2))
  have hcard :
      (∑ τ : Cat, (reachableFinset M x τ).card) =
        ((Finset.univ : Finset Cat).biUnion (reachableFinset M x)).card :=
    (Finset.card_biUnion hdisj).symm
  rw [hcard]
  calc
    ((Finset.univ : Finset Cat).biUnion (reachableFinset M x)).card
        ≤ (Finset.univ : Finset (Clean × Cat)).card :=
          Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card Clean * Fintype.card Cat := by
          rw [Finset.card_univ, Fintype.card_prod]

/-- **Generalized Markov Basin Density Lemma:**
For any multiplier `m ≥ 1`, the set of large-basin tapes
`{τ : Cat | m * Fintype.card Clean < (reachableFinset M x τ).card}` has strictly fewer than
`Fintype.card Cat / m` elements (`m * large.card < Fintype.card Cat` when `Nonempty Cat`). -/
theorem large_tapes_density_lt (M : CatNDMachine Clean Cat Inp) (x : Inp)
    [Nonempty Clean] [Nonempty Cat] (m : Nat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    let large := Finset.univ.filter fun τ : Cat =>
      m * Fintype.card Clean < (reachableFinset M x τ).card
    m * large.card < Fintype.card Cat := by
  classical
  intro large
  have hsum :
      large.card * (m * Fintype.card Clean + 1) ≤ ∑ τ : Cat, (reachableFinset M x τ).card := by
    calc
      large.card * (m * Fintype.card Clean + 1)
          = ∑ _τ ∈ large, (m * Fintype.card Clean + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ τ ∈ large, (reachableFinset M x τ).card := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          simp only [large, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          exact hτ
      _ ≤ ∑ τ : Cat, (reachableFinset M x τ).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hle : large.card * (m * Fintype.card Clean + 1) ≤
      Fintype.card Clean * Fintype.card Cat :=
    le_trans hsum (sum_card_reachableFinset_le M x hres hhalt)
  have hcat_pos : 0 < Fintype.card Cat := Fintype.card_pos
  have hclean_pos : 0 < Fintype.card Clean := Fintype.card_pos
  by_cases h0 : large.card = 0
  · rw [h0, Nat.mul_zero]
    exact hcat_pos
  · have hpos : 1 ≤ large.card := Nat.pos_of_ne_zero h0
    have hlt : (m * large.card) * Fintype.card Clean < Fintype.card Clean * Fintype.card Cat := by
      have hmul :
          large.card * (m * Fintype.card Clean + 1) =
            (m * large.card) * Fintype.card Clean + large.card := by
        ring
      omega
    by_contra hge
    have hge' : Fintype.card Cat ≤ m * large.card := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_right (Fintype.card Clean) hge'
    rw [Nat.mul_comm (Fintype.card Cat) (Fintype.card Clean)] at this
    omega

/-- **Markov Good-Tape Majority (`BKLS '16`):**
Strictly more than half of all initial catalytic tapes `τ : Cat` satisfy
`(reachableFinset M x τ).card ≤ 2 * Fintype.card Clean`. -/
theorem good_tapes_strict_majority (M : CatNDMachine Clean Cat Inp) (x : Inp)
    [Nonempty Clean] [Nonempty Cat]
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    let B := 2 * Fintype.card Clean
    let good := Finset.univ.filter fun τ : Cat => (reachableFinset M x τ).card ≤ B
    Fintype.card Cat < 2 * good.card := by
  classical
  intro B good
  let large := Finset.univ.filter fun τ : Cat => B < (reachableFinset M x τ).card
  have hpart : good.card + large.card = Fintype.card Cat := by
    have hdisj : Disjoint good large :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => Nat.not_lt_of_ge h1 h2
    have hunion : good ∪ large = Finset.univ := by
      ext τ
      simp only [good, large, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hB : (reachableFinset M x τ).card ≤ B <;> simp [hB]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hlt := large_tapes_density_lt M x 2 hres hhalt
  change 2 * large.card < Fintype.card Cat at hlt
  omega

/-- Any shortest path in a finite graph has length strictly less than `(reachableFinset M x τ).card`. -/
theorem reachWithin_of_reach (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat)
    {u : Clean × Cat} (hu : Reach M x (M.start, τ) u) :
    ReachWithin M x ((reachableFinset M x τ).card - 1) (M.start, τ) u := by
  classical
  let k0 := Nat.find hu
  have hk0 : ReachStep M x k0 (M.start, τ) u := Nat.find_spec hu
  have hpath : ∀ j ≤ k0, ∃ v, ReachStep M x j (M.start, τ) v ∧ ReachStep M x (k0 - j) v u :=
    fun j hj => reachStep_split hk0 j hj
  have hk_lt : k0 < (reachableFinset M x τ).card := by
    by_contra hge
    have hle : (reachableFinset M x τ).card ≤ k0 := Nat.le_of_not_lt hge
    let f : Fin (k0 + 1) → Clean × Cat :=
      fun j => (hpath j.val (Nat.lt_succ_iff.mp j.isLt)).choose
    have hf_mem : ∀ j ∈ (Finset.univ : Finset (Fin (k0 + 1))),
        f j ∈ reachableFinset M x τ := fun j _ =>
      mem_reachableFinset.mpr
        ⟨j.val, (hpath j.val (Nat.lt_succ_iff.mp j.isLt)).choose_spec.1⟩
    have hcard_lt : (reachableFinset M x τ).card < (Finset.univ : Finset (Fin (k0 + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, j, _, hij, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hf_mem
    have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hcontract : ∀ a b : Fin (k0 + 1), a.val < b.val → f a = f b → False := by
      intro a b hab hfab
      have ha1 : ReachStep M x a.val (M.start, τ) (f a) :=
        (hpath a.val (Nat.lt_succ_iff.mp a.isLt)).choose_spec.1
      have hb2 : ReachStep M x (k0 - b.val) (f b) u :=
        (hpath b.val (Nat.lt_succ_iff.mp b.isLt)).choose_spec.2
      rw [← hfab] at hb2
      have hshort : ReachStep M x (a.val + (k0 - b.val)) (M.start, τ) u :=
        reachStep_add ha1 hb2
      have hlt_k0 : a.val + (k0 - b.val) < k0 := by
        have hb_le : b.val ≤ k0 := Nat.lt_succ_iff.mp b.isLt
        omega
      exact Nat.find_min hu hlt_k0 hshort
    rcases Nat.lt_or_gt_of_ne hij_val with hlt | hlt
    · exact hcontract i j hlt hfeq
    · exact hcontract j i hlt hfeq.symm
  exact ⟨k0, by omega, hk0⟩

/-- If `(reachableFinset M x τ).card ≤ B`, every reachable node is reachable within `B` steps. -/
theorem reachableWithinFinset_eq_of_card_le (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat)
    {B : Nat} (hcard : (reachableFinset M x τ).card ≤ B) :
    reachableWithinFinset M x τ B = reachableFinset M x τ := by
  refine Finset.Subset.antisymm (reachableWithinFinset_subset M x τ B) ?_
  intro u hu
  rw [mem_reachableFinset] at hu
  rw [mem_reachableWithinFinset]
  exact reachWithin_mono (by omega) (reachWithin_of_reach M x τ hu)

end DisjointBasins

/-! ### Executable Bounded-BFS Simulator (`CNL ⊆ ZPP`) -/

section BoundedBFS

variable {Clean Cat Inp : Type} [DecidableEq Clean] [DecidableEq Cat]

/-- Deduplicate a list preserving first occurrences. -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupList as else a :: dedupList as

private theorem mem_dedupList {α : Type} [DecidableEq α] {a : α} {xs : List α} :
    a ∈ dedupList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons x xs ih =>
    simp only [dedupList]
    split_ifs with h
    · simp only [ih, List.mem_cons]
      exact ⟨fun hmem => Or.inr hmem, fun hx => hx.elim (fun heq => heq ▸ h) id⟩
    · simp only [List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => simp [dedupList]
  | cons x xs ih =>
    simp only [dedupList]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun hx => h (mem_dedupList.mp hx), ih⟩

/-- One step of bounded BFS maintaining `(processed, queue)`: pops the head `u` of `queue`,
pushes `u` onto `processed`, and appends freshly discovered successors not already in `processed`
or `queue`. -/
def bfsAux (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    Nat → List (Clean × Cat) → List (Clean × Cat) → Option Bool
  | _, processed, [] =>
      some (processed.any fun u => M.halted u.1 && M.accept u.1)
  | 0, _, _ :: _ => none
  | fuel + 1, processed, u :: rest =>
      let seen := u :: (processed ++ rest)
      let fresh := dedupList ((M.step x u).filter fun w => !seen.contains w)
      bfsAux M x fuel (u :: processed) (rest ++ fresh)

/-- Top-level bounded BFS simulator starting from `(M.start, τ)` with node-expansion budget
`budget`. Returns `none` if more than `budget` configurations are visited, `some true` if an
accepting halting configuration is found, and `some false` if the entire reachable component is
exhausted without finding an accepting halting configuration. -/
def bfsRun (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) (budget : Nat) : Option Bool :=
  bfsAux M x budget [] [(M.start, τ)]

private theorem bfsAux_invariant (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) :
    ∀ (fuel : Nat) (processed queue : List (Clean × Cat)),
      processed.Nodup →
      queue.Nodup →
      (∀ u ∈ processed, u ∉ queue) →
      (∀ u ∈ processed, Reach M x (M.start, τ) u) →
      (∀ u ∈ queue, Reach M x (M.start, τ) u) →
      (M.start, τ) ∈ processed ++ queue →
      (∀ u ∈ processed, ∀ w ∈ M.step x u, w ∈ processed ++ queue) →
      (∀ b : Bool, bfsAux M x fuel processed queue = some b →
        (b = true ↔ ∃ u, Reach M x (M.start, τ) u ∧ M.halted u.1 = true ∧ M.accept u.1 = true)) ∧
      (∀ [Fintype Clean] [Fintype Cat],
        (reachableFinset M x τ).card ≤ processed.length + fuel →
        (bfsAux M x fuel processed queue).isSome = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro processed queue hpnd hqnd hdisj hpreach hqreach hstart hclosed
    cases queue with
    | nil =>
      have hreach_all : ∀ u, Reach M x (M.start, τ) u → u ∈ processed := by
        rintro u ⟨k, hk⟩
        have hst : (M.start, τ) ∈ processed := by simpa using hstart
        have hcl : ∀ v ∈ processed, ∀ w ∈ M.step x v, w ∈ processed := fun v hv w hw => by
          simpa using hclosed v hv w hw
        exact reachStep_closed_mem (S := {v | v ∈ processed}) hcl hk hst
      refine ⟨fun b hb => ?_, fun _ => by simp [bfsAux]⟩
      simp only [bfsAux, Option.some.injEq] at hb
      subst hb
      simp only [List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨u, hu_mem, h1, h2⟩
        exact ⟨u, hpreach u hu_mem, h1, h2⟩
      · rintro ⟨u, hu_reach, h1, h2⟩
        exact ⟨u, hreach_all u hu_reach, h1, h2⟩
    | cons u rest =>
      refine ⟨fun b hb => by simp [bfsAux] at hb, ?_⟩
      intro _ _ hcard
      exfalso
      have hsub : (u :: processed).toFinset ⊆ reachableFinset M x τ := by
        intro v hv
        rw [List.mem_toFinset, List.mem_cons] at hv
        rw [mem_reachableFinset]
        rcases hv with rfl | hv'
        · exact hqreach v List.mem_cons_self
        · exact hpreach v hv'
      have hnd : (u :: processed).Nodup :=
        List.nodup_cons.mpr ⟨fun hu => hdisj u hu List.mem_cons_self, hpnd⟩
      have hlen : (u :: processed).length ≤ (reachableFinset M x τ).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card hsub
      simp only [List.length_cons, Nat.add_zero] at hlen hcard
      omega
  | succ fuel ih =>
    intro processed queue hpnd hqnd hdisj hpreach hqreach hstart hclosed
    cases queue with
    | nil =>
      have hreach_all : ∀ u, Reach M x (M.start, τ) u → u ∈ processed := by
        rintro u ⟨k, hk⟩
        have hst : (M.start, τ) ∈ processed := by simpa using hstart
        have hcl : ∀ v ∈ processed, ∀ w ∈ M.step x v, w ∈ processed := fun v hv w hw => by
          simpa using hclosed v hv w hw
        exact reachStep_closed_mem (S := {v | v ∈ processed}) hcl hk hst
      refine ⟨fun b hb => ?_, fun _ => by simp [bfsAux]⟩
      simp only [bfsAux, Option.some.injEq] at hb
      subst hb
      simp only [List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨u, hu_mem, h1, h2⟩
        exact ⟨u, hpreach u hu_mem, h1, h2⟩
      · rintro ⟨u, hu_reach, h1, h2⟩
        exact ⟨u, hreach_all u hu_reach, h1, h2⟩
    | cons u rest =>
      let seen := u :: (processed ++ rest)
      let fresh := dedupList ((M.step x u).filter fun w => !seen.contains w)
      have hfresh_spec : ∀ w, w ∈ fresh ↔ (w ∈ M.step x u ∧ w ∉ seen) := by
        intro w
        simp [fresh, mem_dedupList, List.mem_filter]
      have hu_not_proc : u ∉ processed := fun h => hdisj u h List.mem_cons_self
      have hpnd' : (u :: processed).Nodup := List.nodup_cons.mpr ⟨hu_not_proc, hpnd⟩
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hqnd).2
      have hfresh_nd : fresh.Nodup := nodup_dedupList _
      have hrf_disj : ∀ w ∈ rest, w ∉ fresh := by
        intro w hw hf
        have hns := (hfresh_spec w).mp hf |>.2
        exact hns (List.mem_cons_of_mem u (List.mem_append_right processed hw))
      have hqnd' : (rest ++ fresh).Nodup :=
        List.nodup_append.mpr ⟨hrest_nd, hfresh_nd, fun a ha b hb hab => hrf_disj a ha (hab ▸ hb)⟩
      have hdisj' : ∀ v ∈ u :: processed, v ∉ rest ++ fresh := by
        intro v hv hmem
        rcases List.mem_append.mp hmem with hr | hf
        · rcases List.mem_cons.mp hv with rfl | hvp
          · exact (List.nodup_cons.mp hqnd).1 hr
          · exact hdisj v hvp (List.mem_cons_of_mem u hr)
        · have hns := (hfresh_spec v).mp hf |>.2
          rcases List.mem_cons.mp hv with rfl | hvp
          · exact hns List.mem_cons_self
          · exact hns (List.mem_cons_of_mem u (List.mem_append_left rest hvp))
      have hpreach' : ∀ v ∈ u :: processed, Reach M x (M.start, τ) v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact hqreach v List.mem_cons_self
        · exact hpreach v hvp
      have hqreach' : ∀ v ∈ rest ++ fresh, Reach M x (M.start, τ) v := by
        intro v hv
        rcases List.mem_append.mp hv with hr | hf
        · exact hqreach v (List.mem_cons_of_mem u hr)
        · exact reach_trans (hqreach u List.mem_cons_self)
            (reach_of_mem_step ((hfresh_spec v).mp hf).1)
      have hstart' : (M.start, τ) ∈ (u :: processed) ++ (rest ++ fresh) := by
        simp only [List.mem_append, List.mem_cons] at hstart ⊢
        rcases hstart with hp | (rfl | hr)
        · exact Or.inl (Or.inr hp)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl hr)
      have hclosed' : ∀ v ∈ u :: processed, ∀ w ∈ M.step x v,
          w ∈ (u :: processed) ++ (rest ++ fresh) := by
        intro v hv w hw
        rcases List.mem_cons.mp hv with rfl | hvp
        · by_cases hseen : w ∈ seen
          · simp only [seen, List.mem_cons, List.mem_append] at hseen
            rcases hseen with rfl | hp | hr
            · exact List.mem_append_left _ List.mem_cons_self
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
            · exact List.mem_append_right _ (List.mem_append_left fresh hr)
          · exact List.mem_append_right _
              (List.mem_append_right rest ((hfresh_spec w).mpr ⟨hw, hseen⟩))
        · have hm := hclosed v hvp w hw
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with hp | (rfl | hr)
          · exact Or.inl (Or.inr hp)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl hr)
      have hrec := ih (u :: processed) (rest ++ fresh) hpnd' hqnd' hdisj'
        hpreach' hqreach' hstart' hclosed'
      refine ⟨fun b hb => ?_, fun hcard => ?_⟩
      · exact hrec.1 b hb
      · change (bfsAux M x fuel (u :: processed) (rest ++ fresh)).isSome = true
        exact hrec.2 (by simp only [List.length_cons] at hcard ⊢; omega)

/-- **Zero-Error Soundness of `bfsRun`:**
Whenever `bfsRun M x τ budget` returns `some b`, `b = true` holds iff an accepting halting
configuration is reachable from `(M.start, τ)`, which matches `target` under `DecidesOn`. -/
theorem bfsRun_sound (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) (budget : Nat)
    {target : Bool} (hdec : DecidesOn M x target) {b : Bool}
    (hb : bfsRun M x τ budget = some b) : b = target := by
  have hinv := (bfsAux_invariant M x τ budget [] [(M.start, τ)]
    List.nodup_nil (List.nodup_singleton _) (by simp) (by simp)
    (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact reach_refl _ _ _)
    (by simp) (by simp)).1 b hb
  rcases hdec with ⟨_, _, hpos, hneg⟩
  cases target with
  | true =>
    have hex : ∃ u, Reach M x (M.start, τ) u ∧ M.halted u.1 = true ∧ M.accept u.1 = true := by
      obtain ⟨q, hq, hacc, hr⟩ := hpos rfl τ
      exact ⟨(q, τ), hr, hq, hacc⟩
    exact hinv.mpr hex
  | false =>
    by_contra hbt
    have hbt' : b = true := by cases b <;> simp_all
    obtain ⟨u, hu, hq, hacc⟩ := hinv.mp hbt'
    have hfa := hneg rfl τ u.1 u.2 hq hu
    rw [hfa] at hacc
    cases hacc

/-- **Completeness on Small Basins:**
If `(reachableFinset M x τ).card ≤ budget`, `bfsRun M x τ budget` always returns `some _`. -/
theorem bfsRun_isSome_of_card_le [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat) (budget : Nat)
    (hcard : (reachableFinset M x τ).card ≤ budget) :
    (bfsRun M x τ budget).isSome = true := by
  have hinv := (bfsAux_invariant M x τ budget [] [(M.start, τ)]
    List.nodup_nil (List.nodup_singleton _) (by simp) (by simp)
    (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact reach_refl _ _ _)
    (by simp) (by simp)).2
  dsimp only [bfsRun]
  exact hinv (by simpa [List.length_nil] using hcard)

/-- **Majority-Success Zero-Error Lemma:**
For any `M` satisfying `DecidesOn M x target`, running `bfsRun M x τ (2 * Fintype.card Clean)` on
a uniform random tape `τ : Cat` produces zero errors and returns `some target` on strictly more
than half of all catalytic tapes. -/
theorem bfsRun_majority_success [Fintype Clean] [Fintype Cat] [Nonempty Clean] [Nonempty Cat]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) {target : Bool} (hdec : DecidesOn M x target) :
    let budget := 2 * Fintype.card Clean
    (∀ τ : Cat, ∀ b : Bool, bfsRun M x τ budget = some b → b = target) ∧
    Fintype.card Cat < 2 * (Finset.univ.filter fun τ : Cat => (bfsRun M x τ budget).isSome).card := by
  intro budget
  refine ⟨fun τ b hb => bfsRun_sound M x τ budget hdec hb, ?_⟩
  have hmaj := good_tapes_strict_majority M x hdec.1 hdec.2.1
  have hsub :
      (Finset.univ.filter fun τ : Cat => (reachableFinset M x τ).card ≤ 2 * Fintype.card Clean) ⊆
      (Finset.univ.filter fun τ : Cat => (bfsRun M x τ budget).isSome) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact bfsRun_isSome_of_card_le M x τ budget (by simpa [budget] using hτ)
  have hle := Finset.card_le_card hsub
  omega

end BoundedBFS

/-- Elementary ceiling-log power upper bound: `2 ^ Nat.clog 2 m ≤ 2 * m` for `m ≥ 1`. -/
theorem two_pow_clog_le_two_mul {m : Nat} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; decide
  · have hm2 : 1 < m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) hm2
    have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by omega) hm2
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos, Nat.pow_succ']
    omega

/-- **`BKLS '16/'18` Main Inclusion (`CNL ⊆ ZPP`):**
Every language in `InCNL` lies in `InZPP` via bounded-BFS simulation over random initial
catalytic tapes `τ : Fin c → Bool`, with zero-error soundness and strictly `> 1/2` success
probability at each input length `n`. -/
theorem bkls16_cnl_subset_zpp {L : Lang} (hL : InCNL L) : InZPP L := by
  classical
  obtain ⟨K, hK⟩ := hL
  refine ⟨2 * K + 2, fun n => ?_⟩
  obtain ⟨s, c, M, hs, _, hM⟩ := hK n
  let coins := 2 ^ c
  let budget := 2 * 2 ^ s
  let e : (Fin c → Bool) ≃ Fin coins := Fintype.equivFinOfCardEq (by simp [coins])
  let run : Word → Fin coins → Option Bool := fun x r => bfsRun M x (e.symm r) budget
  have hcoins_pos : 1 ≤ coins := Nat.one_le_pow _ _ (by omega)
  have h2pow_le : 2 ^ Nat.clog 2 (n + 2) ≤ (n + 2) ^ 2 := by
    have h1 := two_pow_clog_le_two_mul (m := n + 2) (by omega)
    nlinarith
  have hpow_le : 2 ^ s ≤ (n + 2) ^ (2 * K) := by
    calc
      2 ^ s ≤ 2 ^ (K * Nat.clog 2 (n + 2)) := Nat.pow_le_pow_right (by omega) hs
      _ = (2 ^ Nat.clog 2 (n + 2)) ^ K := by rw [mul_comm K _, pow_mul]
      _ ≤ ((n + 2) ^ 2) ^ K := Nat.pow_le_pow_left h2pow_le K
      _ = (n + 2) ^ (2 * K) := by rw [← pow_mul, Nat.mul_comm]
  have hbudget_le : budget ≤ (n + 2) ^ (2 * K + 2) := by
    have hn2_pos : 2 ≤ n + 2 := by omega
    have hn2 : 2 ≤ (n + 2) ^ 2 := by nlinarith
    calc
      budget = 2 * 2 ^ s := rfl
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * K) := Nat.mul_le_mul hn2 hpow_le
      _ = (n + 2) ^ (2 * K + 2) := by rw [← pow_add]; congr 1; omega
  refine ⟨coins, budget, run, hcoins_pos, hbudget_le, fun x hx => ?_⟩
  obtain ⟨hres, hhalt, hpos, hneg⟩ := hM x hx
  have hcard_clean : Fintype.card (Fin (2 ^ s)) = 2 ^ s := Fintype.card_fin _
  have hcard_cat : Fintype.card (Fin c → Bool) = coins := by simp [coins]
  have hbij :
      (Finset.univ.filter fun r : Fin coins => (run x r).isSome).card =
      (Finset.univ.filter fun τ : Fin c → Bool => (bfsRun M x τ budget).isSome).card := by
    refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, run] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h12
      exact e.symm.injective h12
    · intro τ hτ
      refine ⟨e τ, ?_, e.symm_apply_apply τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, run] at hτ ⊢
      simpa [e.symm_apply_apply] using hτ
  by_cases hLx : L x
  · have hdec : DecidesOn M x true := ⟨hres, hhalt, fun _ => hpos hLx, fun h => Bool.noConfusion h⟩
    have hmaj := bfsRun_majority_success M x hdec
    refine ⟨fun r b hb => ?_, ?_⟩
    · have hbt := hmaj.1 (e.symm r) b (by simpa [run, budget, hcard_clean] using hb)
      subst hbt
      exact iff_of_true rfl hLx
    · rw [hbij, ← hcard_cat]
      simpa [budget, hcard_clean] using hmaj.2
  · have hdec : DecidesOn M x false := ⟨hres, hhalt, fun h => Bool.noConfusion h, fun _ => hneg hLx⟩
    have hmaj := bfsRun_majority_success M x hdec
    refine ⟨fun r b hb => ?_, ?_⟩
    · have hbf := hmaj.1 (e.symm r) b (by simpa [run, budget, hcard_clean] using hb)
      subst hbf
      exact iff_of_false (by decide) hLx
    · rw [hbij, ← hcard_cat]
      simpa [budget, hcard_clean] using hmaj.2

/-! ## Section 3: Negative Controls (`ZMod 5` `480/625` Corruption & Leaky Reject) -/

/-- Four-register catalytic tape over `ZMod 5` (`625` total configurations). -/
abbrev ZMod5Tape := Fin 4 → ZMod 5

/-- Total number of `ZMod 5` 4-register catalytic tapes is `625`. -/
theorem zmod5Tape_card : Fintype.card ZMod5Tape = 625 := by
  simp [ZMod5Tape, Fintype.card_pi, ZMod.card]

/-- Forward reversible two-step register gadget on `ZMod5Tape`:
1. `r₂ ← r₂ + r₀ · r₁`,
2. `r₃ ← r₃ + r₀ · r₂'`. -/
def zmod5BranchStep (τ : ZMod5Tape) : ZMod5Tape :=
  let t2 := τ 2 + τ 0 * τ 1
  fun i => if i = 2 then t2 else if i = 3 then τ 3 + τ 0 * t2 else τ i

/-- Exact inverse register gadget undoing `zmod5BranchStep` in reverse instruction order. -/
def zmod5BranchStepInv (τ : ZMod5Tape) : ZMod5Tape :=
  fun i => if i = 3 then τ 3 - τ 0 * τ 2 else if i = 2 then τ 2 - τ 0 * τ 1 else τ i

/-- **Full Restoration When Every Branch Is Inverted:**
Running `zmod5BranchStepInv` after `zmod5BranchStep` restores all `625 / 625` `ZMod5Tape`
configurations identically. -/
theorem zmod5BranchStepInv_left (τ : ZMod5Tape) :
    zmod5BranchStepInv (zmod5BranchStep τ) = τ := by
  funext i
  fin_cases i <;> simp [zmod5BranchStep, zmod5BranchStepInv]

private def zmod5ProdEquiv : ZMod5Tape ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 where
  toFun τ := (τ 0, τ 1, τ 2, τ 3)
  invFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
  left_inv τ := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private theorem zmod5BranchStep_eq_iff (τ : ZMod5Tape) :
    zmod5BranchStep τ = τ ↔ τ 0 = 0 ∨ (τ 1 = 0 ∧ τ 2 = 0) := by
  constructor
  · intro heq
    have h2 : τ 2 + τ 0 * τ 1 = τ 2 := by simpa [zmod5BranchStep] using congrFun heq 2
    have h3 : τ 3 + τ 0 * (τ 2 + τ 0 * τ 1) = τ 3 := by
      simpa [zmod5BranchStep] using congrFun heq 3
    have h01 : τ 0 * τ 1 = 0 := by simpa using congrArg (fun z => z - τ 2) h2
    have h02 : τ 0 * τ 2 = 0 := by simpa [h2] using congrArg (fun z => z - τ 3) h3
    have hmul0 : ∀ a b : ZMod 5, a * b = 0 → a = 0 ∨ b = 0 := by decide
    rcases hmul0 (τ 0) (τ 1) h01 with h0 | h1
    · exact Or.inl h0
    · rcases hmul0 (τ 0) (τ 2) h02 with h0 | h2z
      · exact Or.inl h0
      · exact Or.inr ⟨h1, h2z⟩
  · intro h
    funext i
    rcases h with h0 | ⟨h1, h2⟩
    · fin_cases i <;> simp [zmod5BranchStep, h0]
    · fin_cases i <;> simp [zmod5BranchStep, h1, h2]

/-- **Concrete `ZMod 5` Negative Control (`480 / 625` Corruption):**
If a rejecting branch executes `zmod5BranchStep` and fails to apply `zmod5BranchStepInv`, it
leaves exactly `480` out of `625` initial catalytic tapes corrupted (`zmod5BranchStep τ ≠ τ`),
restoring only the `145` fixed points where `τ 0 = 0 ∨ (τ 1 = 0 ∧ τ 2 = 0)`. -/
theorem zmod5_uninverted_corrupts_480 :
    (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ ≠ τ).card = 480 ∧
    (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ = τ).card = 145 := by
  classical
  let A₁ : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
    ({0} : Finset (ZMod 5)) ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ
  let A₂ : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
    (Finset.univ.filter fun x : ZMod 5 => x ≠ 0) ×ˢ
      ({0} : Finset (ZMod 5)) ×ˢ ({0} : Finset (ZMod 5)) ×ˢ Finset.univ
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [A₁, A₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp1 hp2
    exact hp2.1 hp1.1
  have hcardA1 : A₁.card = 125 := by
    simp [A₁, ZMod.card]
  have hcardA2 : A₂.card = 20 := by
    have h4 : (Finset.univ.filter fun x : ZMod 5 => x ≠ 0).card = 4 := by decide
    simp [A₂, h4, ZMod.card]
  have hfix : (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ = τ).card = 145 := by
    have hbij :
        (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ = τ).card =
          (A₁ ∪ A₂).card := by
      refine Finset.card_bij (fun τ _ => zmod5ProdEquiv τ) ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod5BranchStep_eq_iff] at hτ
        simp only [Finset.mem_union, A₁, A₂, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true, zmod5ProdEquiv, Equiv.coe_fn_mk]
        by_cases h0 : τ 0 = 0
        · exact Or.inl h0
        · refine Or.inr ⟨h0, ?_, ?_⟩
          · rcases hτ with h | h; exact absurd h h0; exact h.1
          · rcases hτ with h | h; exact absurd h h0; exact h.2
      · intro τ₁ _ τ₂ _ h
        exact zmod5ProdEquiv.injective h
      · intro p hp
        refine ⟨zmod5ProdEquiv.symm p, ?_, zmod5ProdEquiv.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod5BranchStep_eq_iff]
        simp only [Finset.mem_union, A₁, A₂, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        rcases hp with h1 | ⟨_, h2, h3⟩
        · left; simpa [zmod5ProdEquiv] using h1
        · right; simpa [zmod5ProdEquiv] using And.intro h2 h3
    rw [hbij, Finset.card_union_of_disjoint hdisjA, hcardA1, hcardA2]
  have hpart :
      (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ ≠ τ).card +
      (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ = τ).card =
        (Finset.univ : Finset ZMod5Tape).card := by
    have huniv :
        (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ ≠ τ) ∪
        (Finset.univ.filter fun τ : ZMod5Tape => zmod5BranchStep τ = τ) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun τ =>
        Finset.mem_union.mpr (by by_cases h : zmod5BranchStep τ = τ <;> simp [h])
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2), huniv]
  rw [Finset.card_univ, zmod5Tape_card] at hpart
  exact ⟨by omega, hfix⟩

/-- Nondeterministic catalytic machine where the accepting branch restores `τ`, while the
rejecting branch halts after overwriting the catalytic bit to `false` without restoring `τ`. -/
def leakyRejectWitness : CatNDMachine Bool Bool Unit where
  step _ u :=
    if u.1 = false then [(true, u.2), (true, false)] else []
  start := false
  halted q := q
  accept q := q

/-- **Leaky-Reject Negative Control:**
Failing to enforce restoration on rejecting branches violates `RestoresOnHalt` and merges
distinct initial tapes `false ≠ true` into the shared halted configuration `(true, false)`,
breaking the disjoint-basins invariant. -/
theorem leakyRejectWitness_breaks_restores_and_disjointness :
    ¬ RestoresOnHalt leakyRejectWitness () ∧
    Reach leakyRejectWitness () (leakyRejectWitness.start, false) (true, false) ∧
    Reach leakyRejectWitness () (leakyRejectWitness.start, true) (true, false) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hr : Reach leakyRejectWitness () (leakyRejectWitness.start, true) (true, false) :=
      reach_of_mem_step (by simp [leakyRejectWitness])
    have heq := h true true false rfl hr
    cases heq
  · exact reach_of_mem_step (by simp [leakyRejectWitness])
  · exact reach_of_mem_step (by simp [leakyRejectWitness])

/-! ## Section 4: Conditional `CNL = co-CNL` via Hashed Immerman–Szelepcsényi -/

section ConditionalCoCNL

variable {Clean Cat Inp : Type}

/-- XOR on `Fin c → Bool`. -/
def xorCat {c : Nat} (a b : Fin c → Bool) : Fin c → Bool :=
  fun i => xor (a i) (b i)

/-- Bitwise XOR is self-inverse on catalytic tapes. -/
@[simp] theorem xorCat_xorCat {c : Nat} (a b : Fin c → Bool) :
    xorCat (xorCat a b) b = a := by
  funext i
  simp [xorCat]

/-- Pair `(mask, hash)` is good for `(M, x, τ, B)` under involution `xorFn` when the shifted
basin `xorFn τ mask` has cardinality `≤ B` and `hash` is injective on that basin. -/
def GoodPair [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ mask : Cat) (xorFn : Cat → Cat → Cat)
    {H : Nat} (hash : Clean × Cat → Fin H) (B : Nat) : Prop :=
  let τ' := xorFn τ mask
  (reachableFinset M x τ').card ≤ B ∧
  ∀ u ∈ reachableFinset M x τ', ∀ v ∈ reachableFinset M x τ', hash u = hash v → u = v

open Classical in
/-- **Probabilistic Existence of Good-Pair Majority (`BKLS '16`):**
For `B = 4 * Fintype.card Clean` and any universal hash family `{hashFam s}_{s : Fin S}`
separating distinct pairs with collision rate `≤ 1 / (4 * B ^ 2)`, strictly more than `9 / 16`
of all `(mask, s)` pairs satisfy `GoodPair`. -/
theorem exists_good_pair_majority_bound [Fintype Clean] [Fintype Cat] [Nonempty Clean] [Nonempty Cat]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (τ : Cat)
    (xorFn : Cat → Cat → Cat) (hxorBij : Function.Bijective (xorFn τ))
    {S H : Nat} (_hS : 1 ≤ S) (hashFam : Fin S → Clean × Cat → Fin H)
    (hUniv : ∀ u v : Clean × Cat, u ≠ v →
      (4 * (4 * Fintype.card Clean) ^ 2) *
        (Finset.univ.filter fun s : Fin S => hashFam s u = hashFam s v).card ≤ S)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    let B := 4 * Fintype.card Clean
    let goodPairs := (Finset.univ : Finset (Cat × Fin S)).filter fun p =>
      (reachableFinset M x (xorFn τ p.1)).card ≤ B ∧
      ∀ u ∈ reachableFinset M x (xorFn τ p.1),
        ∀ v ∈ reachableFinset M x (xorFn τ p.1), hashFam p.2 u = hashFam p.2 v → u = v
    9 * (Fintype.card Cat * S) ≤ 16 * goodPairs.card := by
  classical
  intro B goodPairs
  let goodMask := Finset.univ.filter fun m : Cat =>
    (reachableFinset M x (xorFn τ m)).card ≤ B
  let badMask := Finset.univ.filter fun m : Cat =>
    B < (reachableFinset M x (xorFn τ m)).card
  have hbad_lt : 4 * badMask.card < Fintype.card Cat := by
    have hlt := large_tapes_density_lt M x 4 hres hhalt
    have hbij :
        badMask.card =
        (Finset.univ.filter fun τ' : Cat => B < (reachableFinset M x τ').card).card := by
      refine Finset.card_bij (fun m _ => xorFn τ m) ?_ ?_ ?_
      · intro m hm
        simp only [badMask, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ heq
        exact hxorBij.injective heq
      · intro τ' hτ'
        obtain ⟨m, rfl⟩ := hxorBij.surjective τ'
        refine ⟨m, ?_, rfl⟩
        simp only [badMask, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
        exact hτ'
    rw [hbij]
    exact hlt
  have hgoodMask : 3 * Fintype.card Cat ≤ 4 * goodMask.card := by
    have hpart : goodMask.card + badMask.card = Fintype.card Cat := by
      have hdisj : Disjoint goodMask badMask :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => Nat.not_lt_of_ge h1 h2
      have hunion : goodMask ∪ badMask = Finset.univ := by
        ext m
        simp only [goodMask, badMask, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hB : (reachableFinset M x (xorFn τ m)).card ≤ B <;> simp [hB]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  let goodSeedsFor : Cat → Finset (Fin S) := fun m =>
    Finset.univ.filter fun s : Fin S =>
      ∀ u ∈ reachableFinset M x (xorFn τ m),
        ∀ v ∈ reachableFinset M x (xorFn τ m), hashFam s u = hashFam s v → u = v
  have hperMask : ∀ m ∈ goodMask, 3 * S ≤ 4 * (goodSeedsFor m).card := by
    intro m hm
    simp only [goodMask, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    let R := reachableFinset M x (xorFn τ m)
    let badSeeds := R.offDiag.biUnion fun p =>
      Finset.univ.filter fun s : Fin S => hashFam s p.1 = hashFam s p.2
    have hB_pos : 0 < B := by
      have hc : 0 < Fintype.card Clean := Fintype.card_pos
      dsimp [B]; omega
    have hB2_pos : 0 < B ^ 2 := Nat.pow_pos hB_pos
    have hbad_bound : 4 * B ^ 2 * badSeeds.card ≤ R.offDiag.card * S := by
      calc
        4 * B ^ 2 * badSeeds.card
            ≤ 4 * B ^ 2 * ∑ p ∈ R.offDiag,
                (Finset.univ.filter fun s : Fin S => hashFam s p.1 = hashFam s p.2).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ R.offDiag,
              (4 * B ^ 2) *
                (Finset.univ.filter fun s : Fin S => hashFam s p.1 = hashFam s p.2).card := by
              rw [Finset.mul_sum]
        _ ≤ ∑ _p ∈ R.offDiag, S := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_offDiag] at hp
              exact hUniv p.1 p.2 hp.2.2
        _ = R.offDiag.card * S := by rw [Finset.sum_const, smul_eq_mul]
    have hoff_le : R.offDiag.card ≤ B ^ 2 := by
      calc
        R.offDiag.card ≤ (R ×ˢ R).card :=
          Finset.card_le_card fun p hp =>
            Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
        _ = R.card * R.card := Finset.card_product R R
        _ ≤ B * B := Nat.mul_le_mul hm hm
        _ = B ^ 2 := (Nat.pow_two B).symm
    have hbad4 : 4 * badSeeds.card ≤ S := by
      have h1 : 4 * B ^ 2 * badSeeds.card ≤ B ^ 2 * S :=
        le_trans hbad_bound (Nat.mul_le_mul_right S hoff_le)
      have h2 : B ^ 2 * (4 * badSeeds.card) ≤ B ^ 2 * S := by
        calc
          B ^ 2 * (4 * badSeeds.card) = 4 * B ^ 2 * badSeeds.card := by ring
          _ ≤ B ^ 2 * S := h1
      exact Nat.le_of_mul_le_mul_left h2 hB2_pos
    have hpartS : (goodSeedsFor m).card + badSeeds.card = S := by
      have hdisj : Disjoint (goodSeedsFor m) badSeeds := by
        rw [Finset.disjoint_left]
        intro s hs hbad
        simp only [goodSeedsFor, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [badSeeds, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter,
          Finset.mem_univ, true_and] at hbad
        obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, heq⟩ := hbad
        exact huv (hs u hu v hv heq)
      have hunion : goodSeedsFor m ∪ badSeeds = Finset.univ := by
        ext s
        simp only [goodSeedsFor, badSeeds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_offDiag, iff_true]
        by_cases hs : ∀ u ∈ R, ∀ v ∈ R, hashFam s u = hashFam s v → u = v
        · exact Or.inl hs
        · push Not at hs
          obtain ⟨u, hu, v, hv, heq, hne⟩ := hs
          exact Or.inr ⟨(u, v), ⟨hu, hv, hne⟩, heq⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hsub_sigma :
      (goodMask.sigma goodSeedsFor).card ≤ goodPairs.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
    · rintro ⟨m, s⟩ hms
      rcases Finset.mem_sigma.mp hms with ⟨hm, hs⟩
      simp only [goodMask, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [goodSeedsFor, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (m, s), hm, hs⟩
    · rintro ⟨m₁, s₁⟩ _ ⟨m₂, s₂⟩ _ h
      cases h
      rfl
  have hsum_good :
      3 * S * goodMask.card ≤ 4 * goodPairs.card := by
    calc
      3 * S * goodMask.card
          = ∑ _m ∈ goodMask, 3 * S := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ m ∈ goodMask, 4 * (goodSeedsFor m).card :=
          Finset.sum_le_sum fun m hm => hperMask m hm
      _ = 4 * ∑ m ∈ goodMask, (goodSeedsFor m).card := by rw [Finset.mul_sum]
      _ = 4 * (goodMask.sigma goodSeedsFor).card := by rw [Finset.card_sigma]
      _ ≤ 4 * goodPairs.card := Nat.mul_le_mul_left 4 hsub_sigma
  calc
    9 * (Fintype.card Cat * S)
        = (3 * Fintype.card Cat) * (3 * S) := by ring
    _ ≤ (4 * goodMask.card) * (3 * S) := Nat.mul_le_mul_right _ hgoodMask
    _ = 4 * (3 * S * goodMask.card) := by ring
    _ ≤ 4 * (4 * goodPairs.card) := Nat.mul_le_mul_left 4 hsum_good
    _ = 16 * goodPairs.card := by ring

/-- Control phase tag for the hashed Immerman–Szelepcsényi complement machine. -/
inductive CompTag : Type where
  | init
  | seedStart
  | outerD
  | loopY
  | walkY
  | restoreY
  | loopZ
  | walkZ
  | restoreZ
  | done
  deriving DecidableEq

private def compTagEquiv : CompTag ≃ Fin 10 where
  toFun
    | .init => 0
    | .seedStart => 1
    | .outerD => 2
    | .loopY => 3
    | .walkY => 4
    | .restoreY => 5
    | .loopZ => 6
    | .walkZ => 7
    | .restoreZ => 8
    | .done => 9
  invFun i :=
    match i.val with
    | 0 => .init
    | 1 => .seedStart
    | 2 => .outerD
    | 3 => .loopY
    | 4 => .walkY
    | 5 => .restoreY
    | 6 => .loopZ
    | 7 => .walkZ
    | 8 => .restoreZ
    | _ => .done
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype CompTag := Fintype.ofEquiv (Fin 10) compTagEquiv.symm

/-- Bounded clean state of `complementCatNDMachine`, storing only bounded counters (`u`,
`accCount : Fin (K + 1)`, `d`, `nd`, `nNext`, `found : Fin (B + 1)`, `rem : Fin (B + 2)`,
`y`, `z : Fin (H + 1)`), flags, and one simulated state `mCfg : Clean`. -/
structure CompClean (Clean : Type) (B K H : Nat) : Type where
  tag : CompTag
  u : Fin (K + 1)
  accCount : Fin (K + 1)
  d : Fin (B + 1)
  nd : Fin (B + 1)
  y : Fin (H + 1)
  nNext : Fin (B + 1)
  z : Fin (H + 1)
  found : Fin (B + 1)
  rem : Fin (B + 2)
  isFinal : Bool
  flag : Bool
  mCfg : Clean
  deriving DecidableEq

/-- Explicit `Fintype` equivalence for `CompClean` certifying polynomial clean-state count. -/
def compCleanEquiv (Clean : Type) (B K H : Nat) :
    CompClean Clean B K H ≃
      CompTag × Fin (K + 1) × Fin (K + 1) × Fin (B + 1) × Fin (B + 1) ×
        Fin (H + 1) × Fin (B + 1) × Fin (H + 1) × Fin (B + 1) × Fin (B + 2) ×
        Bool × Bool × Clean where
  toFun q :=
    (q.tag, q.u, q.accCount, q.d, q.nd, q.y, q.nNext, q.z, q.found, q.rem,
      q.isFinal, q.flag, q.mCfg)
  invFun t :=
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv q := by cases q; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl

noncomputable instance [Fintype Clean] (B K H : Nat) : Fintype (CompClean Clean B K H) :=
  Fintype.ofEquiv _ (compCleanEquiv Clean B K H).symm

/-- Exact cardinality of `CompClean Clean B K H`: polynomial in `(K, B, H, |Clean|)`. -/
theorem card_compClean [Fintype Clean] (B K H : Nat) :
    Fintype.card (CompClean Clean B K H) =
      10 * (K + 1) ^ 2 * (B + 1) ^ 4 * (H + 1) ^ 2 * (B + 2) * 4 * Fintype.card Clean := by
  have htag : Fintype.card CompTag = 10 := by
    rw [Fintype.card_congr compTagEquiv, Fintype.card_fin]
  rw [Fintype.card_congr (compCleanEquiv Clean B K H)]
  simp only [Fintype.card_prod, htag, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Transition function of the hashed Immerman–Szelepcsényi complement machine. Every bad
nondeterministic guess completes `RestoreToHalt` inside `M` and undoes `mask u` before moving
to `u + 1`, so every branch restores `τ` identically. -/
def compStep (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) (q : CompClean Clean B K H) (σ : Cat) : List (CompClean Clean B K H × Cat) :=
  let abortSeed (σ_cur : Cat) : CompClean Clean B K H × Cat :=
    if hu : q.u.val < K then
      ({ q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩ },
        xorFn σ_cur (mask ⟨q.u.val, hu⟩))
    else
      ({ q with tag := .done, flag := false }, σ_cur)
  match q.tag with
  | .init =>
    [({ q with
        tag := .seedStart
        u := ⟨0, Nat.zero_lt_succ K⟩
        accCount := ⟨0, Nat.zero_lt_succ K⟩ }, σ)]
  | .seedStart =>
    if hu : q.u.val < K then
      [({ q with
          tag := .outerD
          d := ⟨0, Nat.zero_lt_succ B⟩
          nd := ⟨min 1 B, by omega⟩ }, xorFn σ (mask ⟨q.u.val, hu⟩))]
    else
      [({ q with tag := .done, flag := decide (K < 2 * q.accCount.val) }, σ)]
  | .outerD =>
    if q.d.val < B then
      [({ q with
          tag := .loopY
          y := ⟨0, Nat.zero_lt_succ H⟩
          nNext := ⟨0, Nat.zero_lt_succ B⟩ }, σ)]
    else
      [({ q with
          tag := .loopZ
          isFinal := true
          z := ⟨0, Nat.zero_lt_succ H⟩
          found := ⟨0, Nat.zero_lt_succ B⟩ }, σ)]
  | .loopY =>
    if hy : q.y.val < H then
      let bReach : CompClean Clean B K H × Cat :=
        ({ q with
            tag := .walkY
            rem := ⟨q.d.val + 1, by have := q.d.isLt; omega⟩
            mCfg := M.start }, σ)
      let bExclude : CompClean Clean B K H × Cat :=
        if hu : q.u.val < K then
          if (hash ⟨q.u.val, hu⟩ (M.start, σ)).val = q.y.val then
            abortSeed σ
          else
            ({ q with
                tag := .loopZ
                isFinal := false
                z := ⟨0, Nat.zero_lt_succ H⟩
                found := ⟨0, Nat.zero_lt_succ B⟩ }, σ)
        else
          abortSeed σ
      [bReach, bExclude]
    else if hd : q.d.val < B then
      [({ q with tag := .outerD, d := ⟨q.d.val + 1, by omega⟩, nd := q.nNext }, σ)]
    else
      [abortSeed σ]
  | .walkY =>
    let hitNow : Bool :=
      if hu : q.u.val < K then
        decide ((hash ⟨q.u.val, hu⟩ (q.mCfg, σ)).val = q.y.val)
      else false
    let stopBranch : CompClean Clean B K H × Cat :=
      ({ q with tag := .restoreY, flag := hitNow }, σ)
    if hrem : q.rem.val = 0 then
      [stopBranch]
    else
      stopBranch :: (M.step x (q.mCfg, σ)).map fun w =>
        ({ q with rem := ⟨q.rem.val - 1, by have := q.rem.isLt; omega⟩, mCfg := w.1 }, w.2)
  | .restoreY =>
    if M.halted q.mCfg then
      if q.flag then
        if hy : q.y.val < H then
          [({ q with
              tag := .loopY
              y := ⟨q.y.val + 1, by omega⟩
              nNext := ⟨min (q.nNext.val + 1) B, by omega⟩ }, σ)]
        else
          [abortSeed σ]
      else
        [abortSeed σ]
    else
      (M.step x (q.mCfg, σ)).map fun w => ({ q with mCfg := w.1 }, w.2)
  | .loopZ =>
    if hz : q.z.val < H then
      let bSkip : CompClean Clean B K H × Cat :=
        ({ q with z := ⟨q.z.val + 1, by omega⟩ }, σ)
      let bCheck : CompClean Clean B K H × Cat :=
        ({ q with
            tag := .walkZ
            rem := ⟨q.d.val, by have := q.d.isLt; omega⟩
            mCfg := M.start }, σ)
      [bSkip, bCheck]
    else if q.isFinal then
      if hu : q.u.val < K then
        let acc' : Fin (K + 1) :=
          if q.found.val = q.nd.val then ⟨min (q.accCount.val + 1) K, by omega⟩ else q.accCount
        [({ q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩, accCount := acc' },
          xorFn σ (mask ⟨q.u.val, hu⟩))]
      else
        [({ q with tag := .done, flag := false }, σ)]
    else if q.found.val = q.nd.val then
      if hy : q.y.val < H then
        [({ q with tag := .loopY, y := ⟨q.y.val + 1, by omega⟩ }, σ)]
      else
        [abortSeed σ]
    else
      [abortSeed σ]
  | .walkZ =>
    let okNow : Bool :=
      if hu : q.u.val < K then
        let hFn := hash ⟨q.u.val, hu⟩
        let hz := decide ((hFn (q.mCfg, σ)).val = q.z.val)
        if q.isFinal then
          hz && !(M.halted q.mCfg && M.accept q.mCfg)
        else
          hz && decide ((hFn (q.mCfg, σ)).val ≠ q.y.val) &&
            (M.step x (q.mCfg, σ)).all (fun w => decide ((hFn w).val ≠ q.y.val))
      else false
    let stopBranch : CompClean Clean B K H × Cat :=
      ({ q with tag := .restoreZ, flag := okNow }, σ)
    if hrem : q.rem.val = 0 then
      [stopBranch]
    else
      stopBranch :: (M.step x (q.mCfg, σ)).map fun w =>
        ({ q with rem := ⟨q.rem.val - 1, by have := q.rem.isLt; omega⟩, mCfg := w.1 }, w.2)
  | .restoreZ =>
    if M.halted q.mCfg then
      if q.flag then
        if hz : q.z.val < H then
          [({ q with
              tag := .loopZ
              z := ⟨q.z.val + 1, by omega⟩
              found := ⟨min (q.found.val + 1) B, by omega⟩ }, σ)]
        else
          [abortSeed σ]
      else
        [abortSeed σ]
    else
      (M.step x (q.mCfg, σ)).map fun w => ({ q with mCfg := w.1 }, w.2)
  | .done => []

/-- Constructive hashed Immerman–Szelepcsényi complement machine for `M`. -/
def complementCatNDMachine (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) :
    CatNDMachine (CompClean Clean B K H) Cat Inp where
  step x q := compStep M B K H mask xorFn hash x q.1 q.2
  start := {
    tag := .init
    u := ⟨0, Nat.zero_lt_succ K⟩
    accCount := ⟨0, Nat.zero_lt_succ K⟩
    d := ⟨0, Nat.zero_lt_succ B⟩
    nd := ⟨0, Nat.zero_lt_succ B⟩
    y := ⟨0, Nat.zero_lt_succ H⟩
    nNext := ⟨0, Nat.zero_lt_succ B⟩
    z := ⟨0, Nat.zero_lt_succ H⟩
    found := ⟨0, Nat.zero_lt_succ B⟩
    rem := ⟨0, Nat.zero_lt_succ (B + 1)⟩
    isFinal := false
    flag := false
    mCfg := M.start
  }
  halted q := decide (q.tag = .done)
  accept q := decide (q.tag = .done) && q.flag

/-- Global state invariant for `complementCatNDMachine` preserving catalytic restoration across
all branches and ensuring valid counter bounds. -/
def CompInv (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat) (x : Inp) (τ : Cat) :
    CompClean Clean B K H × Cat → Prop
  | (q, σ) =>
    match q.tag with
    | .init => σ = τ ∧ q.u.val = 0 ∧ q.accCount.val = 0
    | .seedStart => σ = τ
    | .outerD => ∃ hu : q.u.val < K, σ = xorFn τ (mask ⟨q.u.val, hu⟩)
    | .loopY => ∃ hu : q.u.val < K, σ = xorFn τ (mask ⟨q.u.val, hu⟩) ∧ q.d.val < B
    | .walkY =>
      ∃ hu : q.u.val < K,
        Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ) ∧
        q.d.val < B ∧ q.y.val < H
    | .restoreY =>
      ∃ hu : q.u.val < K,
        Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ) ∧
        q.d.val < B ∧ q.y.val < H
    | .loopZ =>
      ∃ hu : q.u.val < K,
        σ = xorFn τ (mask ⟨q.u.val, hu⟩) ∧
        (q.isFinal = false → q.d.val < B ∧ q.y.val < H)
    | .walkZ =>
      ∃ hu : q.u.val < K,
        Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ) ∧
        (q.isFinal = false → q.d.val < B ∧ q.y.val < H) ∧ q.z.val < H
    | .restoreZ =>
      ∃ hu : q.u.val < K,
        Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ) ∧
        (q.isFinal = false → q.d.val < B ∧ q.y.val < H) ∧ q.z.val < H
    | .done => σ = τ

private theorem compStep_preserves_compInv (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) (τ : Cat) (hres : RestoresOnHalt M x)
    {u v : CompClean Clean B K H × Cat}
    (hu : CompInv M B K H mask xorFn x τ u)
    (hstep : v ∈ compStep M B K H mask xorFn hash x u.1 u.2) :
    CompInv M B K H mask xorFn x τ v := by
  rcases u with ⟨q, σ⟩
  cases htag : q.tag <;> simp only [CompInv, htag] at hu
  · simp only [compStep, htag, List.mem_singleton] at hstep
    subst hstep; exact hu.1
  · subst hu; simp only [compStep, htag] at hstep
    by_cases hu_lt : q.u.val < K
    · rw [dite_eq_left hu_lt, List.mem_singleton] at hstep; subst hstep; exact ⟨hu_lt, rfl⟩
    · rw [dite_eq_right hu_lt, List.mem_singleton] at hstep; subst hstep; rfl
  · rcases hu with ⟨hu_lt, rfl⟩; simp only [compStep, htag] at hstep
    by_cases hd_lt : q.d.val < B
    · rw [ite_eq_left hd_lt, List.mem_singleton] at hstep; subst hstep; exact ⟨hu_lt, rfl, hd_lt⟩
    · rw [ite_eq_right hd_lt, List.mem_singleton] at hstep; subst hstep
      exact ⟨hu_lt, rfl, fun hf => Bool.noConfusion hf⟩
  · rcases hu with ⟨hu_lt, rfl, hd⟩; simp only [compStep, htag] at hstep
    by_cases hy_lt : q.y.val < H
    · rw [dite_eq_left hy_lt, List.mem_cons, List.mem_singleton] at hstep
      rcases hstep with rfl | rfl
      · exact ⟨hu_lt, reach_refl M x _, hd, hy_lt⟩
      · simp only [hu_lt, ↓reduceDIte]
        by_cases heq : (hash ⟨q.u.val, hu_lt⟩ (M.start, xorFn τ (mask ⟨q.u.val, hu_lt⟩))).val = q.y.val
        · rw [ite_eq_left heq]; simp [CompInv, hxorInv]
        · rw [ite_eq_right heq]; exact ⟨hu_lt, rfl, fun _ => ⟨hd, hy_lt⟩⟩
    · rw [dite_eq_right hy_lt, dite_eq_left hd, List.mem_singleton] at hstep; subst hstep
      exact ⟨hu_lt, rfl⟩
  · rcases hu with ⟨hu_lt, hr, hd, hy⟩; simp only [compStep, htag] at hstep
    by_cases hrem : q.rem.val = 0
    · rw [dite_eq_left hrem, List.mem_singleton] at hstep; subst hstep; exact ⟨hu_lt, hr, hd, hy⟩
    · rw [dite_eq_right hrem, List.mem_cons, List.mem_map] at hstep
      rcases hstep with rfl | ⟨w, hw, rfl⟩
      · exact ⟨hu_lt, hr, hd, hy⟩
      · exact ⟨hu_lt, reach_trans hr (reach_of_mem_step hw), hd, hy⟩
  · rcases hu with ⟨hu_lt, hr, hd, hy⟩; simp only [compStep, htag] at hstep
    by_cases hhalt : M.halted q.mCfg = true
    · rw [ite_eq_left hhalt] at hstep
      have hσ := hres (xorFn τ (mask ⟨q.u.val, hu_lt⟩)) q.mCfg σ hhalt hr
      by_cases hflag : q.flag = true
      · rw [ite_eq_left hflag, dite_eq_left hy, List.mem_singleton] at hstep; subst hstep
        exact ⟨hu_lt, hσ, hd⟩
      · rw [ite_eq_right hflag, List.mem_singleton] at hstep; subst hstep
        simp only [CompInv, hu_lt, ↓reduceDIte, hσ, hxorInv]
    · rw [ite_eq_right hhalt, List.mem_map] at hstep
      obtain ⟨w, hw, rfl⟩ := hstep
      exact ⟨hu_lt, reach_trans hr (reach_of_mem_step hw), hd, hy⟩
  · rcases hu with ⟨hu_lt, rfl, hfin⟩; simp only [compStep, htag] at hstep
    by_cases hz_lt : q.z.val < H
    · rw [dite_eq_left hz_lt, List.mem_cons, List.mem_singleton] at hstep
      rcases hstep with rfl | rfl
      · exact ⟨hu_lt, rfl, hfin⟩
      · exact ⟨hu_lt, reach_refl M x _, hfin, hz_lt⟩
    · rw [dite_eq_right hz_lt] at hstep
      by_cases hfin_t : q.isFinal = true
      · rw [ite_eq_left hfin_t, dite_eq_left hu_lt, List.mem_singleton] at hstep; subst hstep
        exact hxorInv τ _
      · have hff : q.isFinal = false := Bool.eq_false_iff.mpr hfin_t
        rw [ite_eq_right hfin_t] at hstep
        by_cases hfound : q.found.val = q.nd.val
        · rw [ite_eq_left hfound, dite_eq_left (hfin hff).2, List.mem_singleton] at hstep; subst hstep
          exact ⟨hu_lt, rfl, (hfin hff).1⟩
        · rw [ite_eq_right hfound, List.mem_singleton] at hstep; subst hstep
          simp only [CompInv, hu_lt, ↓reduceDIte, hxorInv]
  · rcases hu with ⟨hu_lt, hr, hfin, hz⟩; simp only [compStep, htag] at hstep
    by_cases hrem : q.rem.val = 0
    · rw [dite_eq_left hrem, List.mem_singleton] at hstep; subst hstep; exact ⟨hu_lt, hr, hfin, hz⟩
    · rw [dite_eq_right hrem, List.mem_cons, List.mem_map] at hstep
      rcases hstep with rfl | ⟨w, hw, rfl⟩
      · exact ⟨hu_lt, hr, hfin, hz⟩
      · exact ⟨hu_lt, reach_trans hr (reach_of_mem_step hw), hfin, hz⟩
  · rcases hu with ⟨hu_lt, hr, hfin, hz⟩; simp only [compStep, htag] at hstep
    by_cases hhalt : M.halted q.mCfg = true
    · rw [ite_eq_left hhalt] at hstep
      have hσ := hres (xorFn τ (mask ⟨q.u.val, hu_lt⟩)) q.mCfg σ hhalt hr
      by_cases hflag : q.flag = true
      · rw [ite_eq_left hflag, dite_eq_left hz, List.mem_singleton] at hstep; subst hstep
        exact ⟨hu_lt, hσ, hfin⟩
      · rw [ite_eq_right hflag, List.mem_singleton] at hstep; subst hstep
        simp only [CompInv, hu_lt, ↓reduceDIte, hσ, hxorInv]
    · rw [ite_eq_right hhalt, List.mem_map] at hstep
      obtain ⟨w, hw, rfl⟩ := hstep
      exact ⟨hu_lt, reach_trans hr (reach_of_mem_step hw), hfin, hz⟩
  · simp [compStep, htag] at hstep

private theorem compInv_of_reachStep (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) (τ : Cat) (hres : RestoresOnHalt M x) :
    ∀ {k : Nat} {a b : CompClean Clean B K H × Cat},
      CompInv M B K H mask xorFn x τ a →
      ReachStep (complementCatNDMachine M B K H mask xorFn hash) x k a b →
      CompInv M B K H mask xorFn x τ b := by
  intro k a b ha hk
  induction hk with
  | refl => exact ha
  | step _ hstep ih =>
    exact compStep_preserves_compInv M B K H mask xorFn hxorInv hash x τ hres (ih ha) hstep

private theorem compInv_of_reach (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) (τ : Cat) (hres : RestoresOnHalt M x)
    {u : CompClean Clean B K H × Cat}
    (hr : Reach (complementCatNDMachine M B K H mask xorFn hash) x
      ((complementCatNDMachine M B K H mask xorFn hash).start, τ) u) :
    CompInv M B K H mask xorFn x τ u := by
  obtain ⟨k, hk⟩ := hr
  exact compInv_of_reachStep M B K H mask xorFn hxorInv hash x τ hres
    (by simp [complementCatNDMachine, CompInv]) hk

/-- **Unconditional Every-Branch Restoration of `complementCatNDMachine`:**
Every branch of the hashed Immerman–Szelepcsényi complement machine restores `τ` identically
whenever `M` satisfies `RestoresOnHalt`. -/
theorem complement_restoresOnHalt (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (hres : RestoresOnHalt M x) :
    RestoresOnHalt (complementCatNDMachine M B K H mask xorFn hash) x := by
  intro τ q τ' hq hr
  have hinv := compInv_of_reach M B K H mask xorFn hxorInv hash x τ hres hr
  have htag : q.tag = .done := by simpa [complementCatNDMachine] using hq
  simpa [CompInv, htag] using hinv

/-- Reachability inside `restoreY` or `restoreZ` reaches a halting state of `M` keeping `q0`
template fields intact, restoring `τ'` by `RestoresOnHalt`. -/
private theorem comp_restore_to_halted (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (q0 : CompClean Clean B K H) (htag : q0.tag = .restoreY ∨ q0.tag = .restoreZ)
    (τ' σ : Cat) (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (hm : Reach M x (M.start, τ') (q0.mCfg, σ)) :
    ∃ qh : Clean, M.halted qh = true ∧
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        (q0, σ) ({ q0 with mCfg := qh }, τ') := by
  obtain ⟨qh, τh, hqh, ⟨k, hk⟩⟩ := hhalt τ' (q0.mCfg, σ) hm
  have hq0eq : ({ q0 with mCfg := q0.mCfg } : CompClean Clean B K H) = q0 := by cases q0; rfl
  have hstep : ∀ {k' : Nat} {a b : Clean × Cat}, ReachStep M x k' a b →
      Reach M x (M.start, τ') a →
      (∃ m1 : Clean, ∃ m2 : Cat, M.halted m1 = true ∧
        Reach M x (M.start, τ') (m1, m2) ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          ({ q0 with mCfg := a.1 }, a.2) ({ q0 with mCfg := m1 }, m2)) ∨
      (Reach M x (M.start, τ') b ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          ({ q0 with mCfg := a.1 }, a.2) ({ q0 with mCfg := b.1 }, b.2)) := by
    intro k' a b hrab hra
    induction hrab with
    | refl => exact Or.inr ⟨hra, reach_refl _ _ _⟩
    | @step _ _ u v _ huv ih =>
      rcases ih hra with hex | ⟨hru, hreach⟩
      · exact Or.inl hex
      · by_cases hu : M.halted u.1 = true
        · exact Or.inl ⟨u.1, u.2, hu, hru, hreach⟩
        · have hmem :
              ({ q0 with mCfg := v.1 }, v.2) ∈
              (complementCatNDMachine M B K H mask xorFn hash).step x
                ({ q0 with mCfg := u.1 }, u.2) := by
            rcases htag with hY | hZ
            · simp only [complementCatNDMachine, compStep, hY, ite_eq_right hu, List.mem_map]
              exact ⟨v, huv, rfl⟩
            · simp only [complementCatNDMachine, compStep, hZ, ite_eq_right hu, List.mem_map]
              exact ⟨v, huv, rfl⟩
          exact Or.inr ⟨reach_trans hru (reach_of_mem_step huv),
            reach_trans hreach (reach_of_mem_step hmem)⟩
  rcases hstep hk hm with ⟨m1, m2, hm1, hrm1, hr1⟩ | ⟨hrq, hr1⟩
  · have hm2 := hres τ' m1 m2 hm1 hrm1
    subst hm2
    exact ⟨m1, hm1, by simpa [hq0eq] using hr1⟩
  · have hτh := hres τ' qh τh hqh hrq
    subst hτh
    exact ⟨qh, hqh, by simpa [hq0eq] using hr1⟩

private theorem comp_restoreY_exits (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (q : CompClean Clean B K H) (σ : Cat)
    (htag : q.tag = .restoreY) (hu : q.u.val < K) (hy : q.y.val < H)
    (hm : Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ)) :
    (∃ q' : CompClean Clean B K H, q'.tag = .loopY ∧ q'.u = q.u ∧ q'.d = q.d ∧
        q'.y.val = q.y.val + 1 ∧ q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, σ) (q', xorFn τ (mask ⟨q.u.val, hu⟩))) ∨
    (∃ q' : CompClean Clean B K H, q'.tag = .seedStart ∧ q'.u.val = q.u.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x (q, σ) (q', τ)) := by
  let C := complementCatNDMachine M B K H mask xorFn hash
  let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
  obtain ⟨qh, hqh, hr1⟩ := comp_restore_to_halted M B K H mask xorFn hash x q
    (Or.inl htag) τ' σ hres hhalt hm
  by_cases hflag : q.flag = true
  · let q' : CompClean Clean B K H :=
      { q with
          tag := .loopY
          y := ⟨q.y.val + 1, by omega⟩
          nNext := ⟨min (q.nNext.val + 1) B, by omega⟩
          mCfg := qh }
    have hs : (q', τ') ∈ C.step x ({ q with mCfg := qh }, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hqh, hflag, hy, q']
    exact Or.inl ⟨q', rfl, rfl, rfl, rfl, le_rfl, reach_trans hr1 (reach_of_mem_step hs)⟩
  · have hff : q.flag = false := Bool.eq_false_iff.mpr hflag
    let q' : CompClean Clean B K H :=
      { q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩, mCfg := qh }
    have hs : (q', xorFn τ' (mask ⟨q.u.val, hu⟩)) ∈ C.step x ({ q with mCfg := qh }, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hqh, hff, hu, q']
    rw [hxorInv] at hs
    exact Or.inr ⟨q', rfl, rfl, le_rfl, reach_trans hr1 (reach_of_mem_step hs)⟩

private theorem comp_restoreZ_exits (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (q : CompClean Clean B K H) (σ : Cat)
    (htag : q.tag = .restoreZ) (hu : q.u.val < K) (hz : q.z.val < H)
    (hm : Reach M x (M.start, xorFn τ (mask ⟨q.u.val, hu⟩)) (q.mCfg, σ)) :
    (∃ q' : CompClean Clean B K H, q'.tag = .loopZ ∧ q'.u = q.u ∧ q'.d = q.d ∧
        q'.y = q.y ∧ q'.isFinal = q.isFinal ∧ q'.z.val = q.z.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, σ) (q', xorFn τ (mask ⟨q.u.val, hu⟩))) ∨
    (∃ q' : CompClean Clean B K H, q'.tag = .seedStart ∧ q'.u.val = q.u.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x (q, σ) (q', τ)) := by
  let C := complementCatNDMachine M B K H mask xorFn hash
  let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
  obtain ⟨qh, hqh, hr1⟩ := comp_restore_to_halted M B K H mask xorFn hash x q
    (Or.inr htag) τ' σ hres hhalt hm
  by_cases hflag : q.flag = true
  · let q' : CompClean Clean B K H :=
      { q with
          tag := .loopZ
          z := ⟨q.z.val + 1, by omega⟩
          found := ⟨min (q.found.val + 1) B, by omega⟩
          mCfg := qh }
    have hs : (q', τ') ∈ C.step x ({ q with mCfg := qh }, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hqh, hflag, hz, q']
    exact Or.inl ⟨q', rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, reach_trans hr1 (reach_of_mem_step hs)⟩
  · have hff : q.flag = false := Bool.eq_false_iff.mpr hflag
    let q' : CompClean Clean B K H :=
      { q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩, mCfg := qh }
    have hs : (q', xorFn τ' (mask ⟨q.u.val, hu⟩)) ∈ C.step x ({ q with mCfg := qh }, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hqh, hff, hu, q']
    rw [hxorInv] at hs
    exact Or.inr ⟨q', rfl, rfl, le_rfl, reach_trans hr1 (reach_of_mem_step hs)⟩

private theorem mem_compStep_walkY_stop (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (q : CompClean Clean B K H) (htag : q.tag = .walkY) (σ : Cat) :
    let hitNow : Bool :=
      if hu : q.u.val < K then decide ((hash ⟨q.u.val, hu⟩ (q.mCfg, σ)).val = q.y.val) else false
    ({ q with tag := .restoreY, flag := hitNow }, σ) ∈
      (complementCatNDMachine M B K H mask xorFn hash).step x (q, σ) := by
  dsimp only
  simp only [complementCatNDMachine, compStep, htag]
  split_ifs <;> simp

private theorem mem_compStep_walkZ_stop (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (q : CompClean Clean B K H) (htag : q.tag = .walkZ) (σ : Cat) :
    let okNow : Bool :=
      if hu : q.u.val < K then
        let hFn := hash ⟨q.u.val, hu⟩
        let hzv := decide ((hFn (q.mCfg, σ)).val = q.z.val)
        if q.isFinal then
          hzv && !(M.halted q.mCfg && M.accept q.mCfg)
        else
          hzv && decide ((hFn (q.mCfg, σ)).val ≠ q.y.val) &&
            (M.step x (q.mCfg, σ)).all (fun w => decide ((hFn w).val ≠ q.y.val))
      else false
    ({ q with tag := .restoreZ, flag := okNow }, σ) ∈
      (complementCatNDMachine M B K H mask xorFn hash).step x (q, σ) := by
  dsimp only
  simp only [complementCatNDMachine, compStep, htag]
  split_ifs <;> simp

private theorem comp_loopZ_exits (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat) :
    ∀ (remZ : Nat) (q : CompClean Clean B K H),
      q.tag = .loopZ → ∀ (hu : q.u.val < K),
      (q.isFinal = false → q.y.val < H) →
      H - q.z.val ≤ remZ →
      (q.isFinal = false ∧ ∃ q' : CompClean Clean B K H,
        q'.tag = .loopY ∧ q'.u = q.u ∧ q'.d = q.d ∧ q'.y.val = q.y.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (q', xorFn τ (mask ⟨q.u.val, hu⟩))) ∨
      (∃ q' : CompClean Clean B K H, q'.tag = .seedStart ∧ q'.u.val = q.u.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (q', τ)) := by
  intro remZ
  induction remZ with
  | zero =>
    intro q htag hu hfin hremZ
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    have hzH : ¬ (q.z.val < H) := by omega
    by_cases hfinT : q.isFinal = true
    · let acc' : Fin (K + 1) :=
        if q.found.val = q.nd.val then ⟨min (q.accCount.val + 1) K, by omega⟩ else q.accCount
      let q' : CompClean Clean B K H :=
        { q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩, accCount := acc' }
      have hacc_le : q.accCount.val ≤ q'.accCount.val := by
        dsimp [q', acc']
        split_ifs
        · have := q.accCount.isLt; simp only; omega
        · exact le_rfl
      have hs : (q', xorFn τ' (mask ⟨q.u.val, hu⟩)) ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hzH, hfinT, hu, q', acc']
      rw [hxorInv] at hs
      exact Or.inr ⟨q', rfl, rfl, hacc_le, reach_of_mem_step hs⟩
    · have hff : q.isFinal = false := Bool.eq_false_iff.mpr hfinT
      have hy := hfin hff
      by_cases hfound : q.found.val = q.nd.val
      · let q' : CompClean Clean B K H := { q with tag := .loopY, y := ⟨q.y.val + 1, by omega⟩ }
        have hs : (q', τ') ∈ C.step x (q, τ') := by
          simp [C, complementCatNDMachine, compStep, htag, hzH, hff, hfound, hy, q']
        exact Or.inl ⟨hff, q', rfl, rfl, rfl, rfl, le_rfl, reach_of_mem_step hs⟩
      · let q' : CompClean Clean B K H := { q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩ }
        have hs : (q', xorFn τ' (mask ⟨q.u.val, hu⟩)) ∈ C.step x (q, τ') := by
          simp [C, complementCatNDMachine, compStep, htag, hzH, hff, hfound, hu, q']
        rw [hxorInv] at hs
        exact Or.inr ⟨q', rfl, rfl, le_rfl, reach_of_mem_step hs⟩
  | succ remZ ihZ =>
    intro q htag hu hfin hremZ
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    by_cases hz : q.z.val < H
    · let q1 : CompClean Clean B K H := { q with z := ⟨q.z.val + 1, by omega⟩ }
      have hs : (q1, τ') ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hz, q1]
      rcases ihZ q1 (by simpa [q1] using htag) hu hfin (by simp [q1]; omega) with
        ⟨hff, q', h1, h2, h3, h4, hacc, hr'⟩ | ⟨q', h1, h2, hacc, hr'⟩
      · exact Or.inl ⟨hff, q', h1, h2, h3, h4, hacc, reach_trans (reach_of_mem_step hs) hr'⟩
      · exact Or.inr ⟨q', h1, h2, hacc, reach_trans (reach_of_mem_step hs) hr'⟩
    · exact ihZ q htag hu hfin (by omega)

private theorem comp_loopY_exits (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    ∀ (remY : Nat) (q : CompClean Clean B K H),
      q.tag = .loopY → ∀ (hu : q.u.val < K), q.d.val < B → H - q.y.val ≤ remY →
      (∃ q' : CompClean Clean B K H, q'.tag = .outerD ∧ q'.u = q.u ∧ q'.d.val = q.d.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (q', xorFn τ (mask ⟨q.u.val, hu⟩))) ∨
      (∃ q' : CompClean Clean B K H, q'.tag = .seedStart ∧ q'.u.val = q.u.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (q', τ)) := by
  intro remY
  induction remY with
  | zero =>
    intro q htag hu hd hremY
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    have hyH : ¬ (q.y.val < H) := by omega
    let q' : CompClean Clean B K H :=
      { q with tag := .outerD, d := ⟨q.d.val + 1, by omega⟩, nd := q.nNext }
    have hs : (q', τ') ∈ C.step x (q, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hyH, hd, q']
    exact Or.inl ⟨q', rfl, rfl, rfl, le_rfl, reach_of_mem_step hs⟩
  | succ remY ihY =>
    intro q htag hu hd hremY
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    by_cases hy : q.y.val < H
    · let qW : CompClean Clean B K H :=
        { q with tag := .walkY, rem := ⟨q.d.val + 1, by have := q.d.isLt; omega⟩, mCfg := M.start }
      have hsW : (qW, τ') ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hy, qW]
      let hitNow : Bool :=
        if hu' : qW.u.val < K then decide ((hash ⟨qW.u.val, hu'⟩ (qW.mCfg, τ')).val = qW.y.val)
        else false
      let qR : CompClean Clean B K H := { qW with tag := .restoreY, flag := hitNow }
      have hsR : (qR, τ') ∈ C.step x (qW, τ') :=
        mem_compStep_walkY_stop M B K H mask xorFn hash x qW rfl τ'
      rcases comp_restoreY_exits M B K H mask xorFn hxorInv hash x τ hres hhalt qR τ'
          rfl hu hy (reach_refl M x _) with
        ⟨qNext, hnt, hnu, hnd, hny, hacc1, hrNext⟩ | ⟨qExit, he1, he2, hacc1, hrExit⟩
      · have hremNext : H - qNext.y.val ≤ remY := by
          have hyR : qR.y.val = q.y.val := rfl
          omega
        have hdNext : qNext.d.val < B := by rw [hnd]; exact hd
        have huNext : qNext.u.val < K := by rw [hnu]; exact hu
        have hmEq : mask ⟨qNext.u.val, huNext⟩ = mask ⟨q.u.val, hu⟩ := by
          congr 1; exact Fin.ext (by simp [hnu, qR, qW])
        have hrec := ihY qNext hnt huNext hdNext hremNext
        have hreach_qNext : Reach C x (q, τ') (qNext, τ') :=
          reach_trans (reach_of_mem_step hsW) (reach_trans (reach_of_mem_step hsR) hrNext)
        rcases hrec with ⟨qOut, ho1, ho2, ho3, hacc2, hrOut⟩ | ⟨qEx, hx1, hx2, hacc2, hrEx⟩
        · rw [hmEq] at hrOut
          exact Or.inl ⟨qOut, ho1, ho2.trans hnu, by rw [ho3, hnd], le_trans hacc1 hacc2,
            reach_trans hreach_qNext hrOut⟩
        · rw [hmEq] at hrEx
          exact Or.inr ⟨qEx, hx1, by rw [hx2, hnu], le_trans hacc1 hacc2,
            reach_trans hreach_qNext hrEx⟩
      · exact Or.inr ⟨qExit, he1, he2, hacc1,
          reach_trans (reach_of_mem_step hsW) (reach_trans (reach_of_mem_step hsR) hrExit)⟩
    · exact ihY q htag hu hd (by omega)

private theorem comp_outerD_exits (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    ∀ (remD : Nat) (q : CompClean Clean B K H),
      q.tag = .outerD → ∀ (hu : q.u.val < K), B - q.d.val ≤ remD →
      ∃ q' : CompClean Clean B K H, q'.tag = .seedStart ∧ q'.u.val = q.u.val + 1 ∧
        q.accCount.val ≤ q'.accCount.val ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x
          (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (q', τ) := by
  intro remD
  induction remD with
  | zero =>
    intro q htag hu hremD
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    have hdB : ¬ (q.d.val < B) := by omega
    let qZ : CompClean Clean B K H :=
      { q with
          tag := .loopZ
          isFinal := true
          z := ⟨0, Nat.zero_lt_succ H⟩
          found := ⟨0, Nat.zero_lt_succ B⟩ }
    have hsZ : (qZ, τ') ∈ C.step x (q, τ') := by
      simp [C, complementCatNDMachine, compStep, htag, hdB, qZ]
    rcases comp_loopZ_exits M B K H mask xorFn hxorInv hash x τ H qZ rfl hu
        (fun hf => by simp [qZ] at hf) (by simp [qZ]) with
      ⟨hff, _⟩ | ⟨q', h1, h2, hacc, hr⟩
    · simp [qZ] at hff
    · exact ⟨q', h1, h2, hacc, reach_trans (reach_of_mem_step hsZ) hr⟩
  | succ remD ihD =>
    intro q htag hu hremD
    let C := complementCatNDMachine M B K H mask xorFn hash
    let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
    by_cases hd : q.d.val < B
    · let qY : CompClean Clean B K H :=
        { q with
            tag := .loopY
            y := ⟨0, Nat.zero_lt_succ H⟩
            nNext := ⟨0, Nat.zero_lt_succ B⟩ }
      have hsY : (qY, τ') ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hd, qY]
      rcases comp_loopY_exits M B K H mask xorFn hxorInv hash x τ hres hhalt
          H qY rfl hu hd (by simp [qY]) with
        ⟨qNext, hnt, hnu, hnd, hacc1, hrNext⟩ | ⟨qExit, he1, he2, hacc1, hrExit⟩
      · have huNext : qNext.u.val < K := by rw [hnu]; exact hu
        have hmEq : mask ⟨qNext.u.val, huNext⟩ = mask ⟨q.u.val, hu⟩ := by
          congr 1; exact Fin.ext (by simp [hnu, qY])
        have hremD' : B - qNext.d.val ≤ remD := by
          have hdY : qY.d.val = q.d.val := rfl
          omega
        obtain ⟨q', h1, h2, hacc2, hr'⟩ := ihD qNext hnt huNext hremD'
        rw [hmEq] at hr'
        exact ⟨q', h1, by rw [h2, hnu], le_trans hacc1 hacc2,
          reach_trans (reach_of_mem_step hsY) (reach_trans hrNext hr')⟩
      · exact ⟨qExit, he1, he2, hacc1, reach_trans (reach_of_mem_step hsY) hrExit⟩
    · exact ihD q htag hu (by omega)

private theorem comp_seedStart_reaches_done (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    ∀ (remU : Nat) (q : CompClean Clean B K H),
      q.tag = .seedStart → K - q.u.val ≤ remU →
      ∃ qd σd, (complementCatNDMachine M B K H mask xorFn hash).halted qd = true ∧
        Reach (complementCatNDMachine M B K H mask xorFn hash) x (q, τ) (qd, σd) := by
  intro remU
  induction remU with
  | zero =>
    intro q htag hremU
    let C := complementCatNDMachine M B K H mask xorFn hash
    have huK : ¬ (q.u.val < K) := by omega
    have hs : ({ q with tag := .done, flag := decide (K < 2 * q.accCount.val) }, τ) ∈
        C.step x (q, τ) := by
      simp [C, complementCatNDMachine, compStep, htag, huK]
    exact ⟨_, τ, by simp [complementCatNDMachine], reach_of_mem_step hs⟩
  | succ remU ihU =>
    intro q htag hremU
    let C := complementCatNDMachine M B K H mask xorFn hash
    by_cases hu : q.u.val < K
    · let τ' := xorFn τ (mask ⟨q.u.val, hu⟩)
      let qD : CompClean Clean B K H :=
        { q with tag := .outerD, d := ⟨0, Nat.zero_lt_succ B⟩, nd := ⟨min 1 B, by omega⟩ }
      have hsD : (qD, τ') ∈ C.step x (q, τ) := by
        simp [C, complementCatNDMachine, compStep, htag, hu, qD, τ']
      obtain ⟨qNext, hnt, hnu, _, hrNext⟩ := comp_outerD_exits M B K H mask xorFn hxorInv hash x τ
        hres hhalt B qD rfl hu (by simp [qD])
      have hremU' : K - qNext.u.val ≤ remU := by
        have huD : qD.u.val = q.u.val := rfl
        omega
      obtain ⟨qd, σd, hqd, hrd⟩ := ihU qNext hnt hremU'
      exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hsD) (reach_trans hrNext hrd)⟩
    · exact ihU q htag (by omega)

/-- Helper collapsing `loopY → outerD → seedStart → done` for `CanReachHalt`. -/
private theorem comp_from_loopY_reaches_done (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (q : CompClean Clean B K H) (htag : q.tag = .loopY)
    (hu : q.u.val < K) (hd : q.d.val < B) :
    ∃ qd σd, (complementCatNDMachine M B K H mask xorFn hash).halted qd = true ∧
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (qd, σd) := by
  rcases comp_loopY_exits M B K H mask xorFn hxorInv hash x τ hres hhalt
      H q htag hu hd (Nat.sub_le _ _) with
    ⟨qOut, ho1, ho2, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
  · have huOut : qOut.u.val < K := by rw [ho2]; exact hu
    have hmEq : mask ⟨qOut.u.val, huOut⟩ = mask ⟨q.u.val, hu⟩ := by
      congr 1; simp [ho2]
    obtain ⟨qNext, hnt, _, _, hr2⟩ := comp_outerD_exits M B K H mask xorFn hxorInv hash x τ
      hres hhalt B qOut ho1 huOut (Nat.sub_le _ _)
    rw [hmEq] at hr2
    obtain ⟨qd, σd, hqd, hr3⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
      hres hhalt K qNext hnt (Nat.sub_le _ _)
    exact ⟨qd, σd, hqd, reach_trans hr1 (reach_trans hr2 hr3)⟩
  · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
      hres hhalt K qNext hnt (Nat.sub_le _ _)
    exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩

/-- Helper collapsing `loopZ → (loopY/seedStart) → done` for `CanReachHalt`. -/
private theorem comp_from_loopZ_reaches_done (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (q : CompClean Clean B K H) (htag : q.tag = .loopZ)
    (hu : q.u.val < K) (hfin : q.isFinal = false → q.d.val < B ∧ q.y.val < H) :
    ∃ qd σd, (complementCatNDMachine M B K H mask xorFn hash).halted qd = true ∧
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        (q, xorFn τ (mask ⟨q.u.val, hu⟩)) (qd, σd) := by
  rcases comp_loopZ_exits M B K H mask xorFn hxorInv hash x τ H q htag hu
      (fun hf => (hfin hf).2) (Nat.sub_le _ _) with
    ⟨hff, qY, hy1, hy2, hy3, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
  · have huY : qY.u.val < K := by rw [hy2]; exact hu
    have hdY : qY.d.val < B := by rw [hy3]; exact (hfin hff).1
    have hmEq : mask ⟨qY.u.val, huY⟩ = mask ⟨q.u.val, hu⟩ := by
      congr 1; simp [hy2]
    obtain ⟨qd, σd, hqd, hr2⟩ := comp_from_loopY_reaches_done M B K H mask xorFn hxorInv hash x τ
      hres hhalt qY hy1 huY hdY
    rw [hmEq] at hr2
    exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
  · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
      hres hhalt K qNext hnt (Nat.sub_le _ _)
    exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩

/-- **Halting Reachability (`CanReachHalt`) of `complementCatNDMachine`:**
Every reachable state of `complementCatNDMachine` can still reach a `.done` configuration. -/
theorem complement_canReachHalt (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x) :
    CanReachHalt (complementCatNDMachine M B K H mask xorFn hash) x := by
  intro τ ⟨q, σ⟩ hr
  let C := complementCatNDMachine M B K H mask xorFn hash
  have hinv := compInv_of_reach M B K H mask xorFn hxorInv hash x τ hres hr
  cases htag : q.tag <;> simp only [CompInv, htag] at hinv
  · rcases hinv with ⟨rfl, _, _⟩
    let q1 : CompClean Clean B K H :=
      { q with tag := .seedStart, u := ⟨0, Nat.zero_lt_succ K⟩, accCount := ⟨0, Nat.zero_lt_succ K⟩ }
    have hs : (q1, σ) ∈ C.step x (q, σ) := by
      simp [C, complementCatNDMachine, compStep, htag, q1]
    obtain ⟨qd, σd, hqd, hrd⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x σ
      hres hhalt K q1 rfl (by simp [q1])
    exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hs) hrd⟩
  · subst hinv
    exact comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x σ
      hres hhalt K q htag (Nat.sub_le _ _)
  · rcases hinv with ⟨hu, rfl⟩
    obtain ⟨qNext, hnt, _, _, hr1⟩ := comp_outerD_exits M B K H mask xorFn hxorInv hash x τ
      hres hhalt B q htag hu (Nat.sub_le _ _)
    obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
      hres hhalt K qNext hnt (Nat.sub_le _ _)
    exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
  · rcases hinv with ⟨hu, rfl, hd⟩
    exact comp_from_loopY_reaches_done M B K H mask xorFn hxorInv hash x τ hres hhalt q htag hu hd
  · rcases hinv with ⟨hu, hm, hd, hy⟩
    let hitNow : Bool :=
      if hu' : q.u.val < K then decide ((hash ⟨q.u.val, hu'⟩ (q.mCfg, σ)).val = q.y.val) else false
    let qR : CompClean Clean B K H := { q with tag := .restoreY, flag := hitNow }
    have hsR : (qR, σ) ∈ C.step x (q, σ) :=
      mem_compStep_walkY_stop M B K H mask xorFn hash x q htag σ
    rcases comp_restoreY_exits M B K H mask xorFn hxorInv hash x τ hres hhalt qR σ
        rfl hu hy hm with
      ⟨qY, hy1, hy2, hy3, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
    · have huY : qY.u.val < K := by rw [hy2]; exact hu
      have hdY : qY.d.val < B := by rw [hy3]; exact hd
      have hmEq : mask ⟨qY.u.val, huY⟩ = mask ⟨qR.u.val, hu⟩ := by
        congr 1; simp [hy2]
      obtain ⟨qd, σd, hqd, hr2⟩ := comp_from_loopY_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt qY hy1 huY hdY
      rw [hmEq] at hr2
      exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hsR) (reach_trans hr1 hr2)⟩
    · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt K qNext hnt (Nat.sub_le _ _)
      exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hsR) (reach_trans hr1 hr2)⟩
  · rcases hinv with ⟨hu, hm, hd, hy⟩
    rcases comp_restoreY_exits M B K H mask xorFn hxorInv hash x τ hres hhalt q σ
        htag hu hy hm with
      ⟨qY, hy1, hy2, hy3, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
    · have huY : qY.u.val < K := by rw [hy2]; exact hu
      have hdY : qY.d.val < B := by rw [hy3]; exact hd
      have hmEq : mask ⟨qY.u.val, huY⟩ = mask ⟨q.u.val, hu⟩ := by
        congr 1; simp [hy2]
      obtain ⟨qd, σd, hqd, hr2⟩ := comp_from_loopY_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt qY hy1 huY hdY
      rw [hmEq] at hr2
      exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
    · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt K qNext hnt (Nat.sub_le _ _)
      exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
  · rcases hinv with ⟨hu, rfl, hfin⟩
    exact comp_from_loopZ_reaches_done M B K H mask xorFn hxorInv hash x τ hres hhalt q htag hu hfin
  · rcases hinv with ⟨hu, hm, hfin, hz⟩
    let okNow : Bool :=
      if hu' : q.u.val < K then
        let hFn := hash ⟨q.u.val, hu'⟩
        let hzv := decide ((hFn (q.mCfg, σ)).val = q.z.val)
        if q.isFinal then hzv && !(M.halted q.mCfg && M.accept q.mCfg)
        else hzv && decide ((hFn (q.mCfg, σ)).val ≠ q.y.val) &&
          (M.step x (q.mCfg, σ)).all (fun w => decide ((hFn w).val ≠ q.y.val))
      else false
    let qR : CompClean Clean B K H := { q with tag := .restoreZ, flag := okNow }
    have hsR : (qR, σ) ∈ C.step x (q, σ) :=
      mem_compStep_walkZ_stop M B K H mask xorFn hash x q htag σ
    rcases comp_restoreZ_exits M B K H mask xorFn hxorInv hash x τ hres hhalt qR σ
        rfl hu hz hm with
      ⟨qZ, hz1, hz2, hz3, hz4, hz5, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
    · have huZ : qZ.u.val < K := by rw [hz2]; exact hu
      have hfinZ : qZ.isFinal = false → qZ.d.val < B ∧ qZ.y.val < H := by
        rw [hz5, hz3, hz4]; exact hfin
      have hmEq : mask ⟨qZ.u.val, huZ⟩ = mask ⟨qR.u.val, hu⟩ := by
        congr 1; simp [hz2]
      obtain ⟨qd, σd, hqd, hr2⟩ := comp_from_loopZ_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt qZ hz1 huZ hfinZ
      rw [hmEq] at hr2
      exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hsR) (reach_trans hr1 hr2)⟩
    · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt K qNext hnt (Nat.sub_le _ _)
      exact ⟨qd, σd, hqd, reach_trans (reach_of_mem_step hsR) (reach_trans hr1 hr2)⟩
  · rcases hinv with ⟨hu, hm, hfin, hz⟩
    rcases comp_restoreZ_exits M B K H mask xorFn hxorInv hash x τ hres hhalt q σ
        htag hu hz hm with
      ⟨qZ, hz1, hz2, hz3, hz4, hz5, _, _, hr1⟩ | ⟨qNext, hnt, _, _, hr1⟩
    · have huZ : qZ.u.val < K := by rw [hz2]; exact hu
      have hfinZ : qZ.isFinal = false → qZ.d.val < B ∧ qZ.y.val < H := by
        rw [hz5, hz3, hz4]; exact hfin
      have hmEq : mask ⟨qZ.u.val, huZ⟩ = mask ⟨q.u.val, hu⟩ := by
        congr 1; simp [hz2]
      obtain ⟨qd, σd, hqd, hr2⟩ := comp_from_loopZ_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt qZ hz1 huZ hfinZ
      rw [hmEq] at hr2
      exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
    · obtain ⟨qd, σd, hqd, hr2⟩ := comp_seedStart_reaches_done M B K H mask xorFn hxorInv hash x τ
        hres hhalt K qNext hnt (Nat.sub_le _ _)
      exact ⟨qd, σd, hqd, reach_trans hr1 hr2⟩
  · exact ⟨q, σ, by simp [complementCatNDMachine, htag], reach_refl C x (q, σ)⟩

/-! ### Completeness and Soundness of `complementCatNDMachine` -/

private theorem comp_walk_exact (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) :
    ∀ {k : Nat} (u w : Clean × Cat) (q : CompClean Clean B K H),
      (q.tag = .walkY ∨ q.tag = .walkZ) → k ≤ q.rem.val → q.mCfg = u.1 →
      ReachStep M x k u w →
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        (q, u.2)
        ({ q with rem := ⟨q.rem.val - k, by have := q.rem.isLt; omega⟩, mCfg := w.1 }, w.2) := by
  intro k
  induction k with
  | zero =>
    intro u w q _ _ hm hk
    cases hk
    have hqeq : ({ q with rem := ⟨q.rem.val - 0, by have := q.rem.isLt; omega⟩, mCfg := u.1 } :
        CompClean Clean B K H) = q := by
      cases q; cases hm; simp
    rw [hqeq]
    exact reach_refl _ _ _
  | succ k ih =>
    intro u w q htag hk hm hstep
    cases hstep with
    | @step _ _ v _ huv hvw =>
      have hk1 : k ≤ q.rem.val := by omega
      have h1 := ih u v q htag hk1 hm huv
      let q1 : CompClean Clean B K H :=
        { q with rem := ⟨q.rem.val - k, by have := q.rem.isLt; omega⟩, mCfg := v.1 }
      have hrem_nz : q1.rem.val ≠ 0 := by simp [q1]; omega
      let q2 : CompClean Clean B K H :=
        { q1 with rem := ⟨q1.rem.val - 1, by have := q1.rem.isLt; omega⟩, mCfg := w.1 }
      have hs : (q2, w.2) ∈ (complementCatNDMachine M B K H mask xorFn hash).step x (q1, v.2) := by
        rcases htag with hY | hZ
        · simp only [complementCatNDMachine, compStep, q1, q2, hY, dite_eq_right hrem_nz,
            List.mem_cons, List.mem_map]
          exact Or.inr ⟨w, hvw, rfl⟩
        · simp only [complementCatNDMachine, compStep, q1, q2, hZ, dite_eq_right hrem_nz,
            List.mem_cons, List.mem_map]
          exact Or.inr ⟨w, hvw, rfl⟩
      have hq2_eq : q2 = { q with
          rem := ⟨q.rem.val - (k + 1), by have := q.rem.isLt; omega⟩, mCfg := w.1 } := by
        cases q; simp [q1, q2, Nat.sub_sub]
      rw [hq2_eq] at hs
      exact reach_trans h1 (reach_of_mem_step hs)

private theorem compStep_preserves_acc_le_u (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) {a b : CompClean Clean B K H × Cat}
    (hle : a.1.accCount.val ≤ a.1.u.val)
    (hs : b ∈ (complementCatNDMachine M B K H mask xorFn hash).step x a) :
    b.1.accCount.val ≤ b.1.u.val := by
  rcases a with ⟨q, σ⟩
  simp only at hle
  cases htag : q.tag <;> simp only [complementCatNDMachine, compStep, htag] at hs
  · simp only [List.mem_singleton] at hs; subst hs; simp
  · split_ifs at hs <;> simp only [List.mem_singleton] at hs <;> subst hs <;> exact hle
  · split_ifs at hs <;> simp only [List.mem_singleton] at hs <;> subst hs <;> exact hle
  · by_cases hy : q.y.val < H
    · rw [dite_eq_left hy, List.mem_cons, List.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hle
      · split_ifs <;> dsimp only <;> first | exact hle | omega
    · rw [dite_eq_right hy] at hs
      by_cases hd : q.d.val < B
      · rw [dite_eq_left hd, List.mem_singleton] at hs; subst hs; exact hle
      · rw [dite_eq_right hd, List.mem_singleton] at hs; subst hs
        split_ifs <;> dsimp only <;> omega
  · by_cases hr : q.rem.val = 0
    · rw [dite_eq_left hr, List.mem_singleton] at hs; subst hs; exact hle
    · rw [dite_eq_right hr, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨w, _, rfl⟩ <;> exact hle
  · by_cases hh : M.halted q.mCfg = true
    · rw [ite_eq_left hh] at hs
      by_cases hf : q.flag = true
      · rw [ite_eq_left hf] at hs
        by_cases hy : q.y.val < H
        · rw [dite_eq_left hy, List.mem_singleton] at hs; subst hs; exact hle
        · rw [dite_eq_right hy, List.mem_singleton] at hs; subst hs
          split_ifs <;> dsimp only <;> omega
      · rw [ite_eq_right hf, List.mem_singleton] at hs; subst hs
        split_ifs <;> dsimp only <;> omega
    · rw [ite_eq_right hh, List.mem_map] at hs; rcases hs with ⟨w, _, rfl⟩; exact hle
  · by_cases hz : q.z.val < H
    · rw [dite_eq_left hz, List.mem_cons, List.mem_singleton] at hs
      rcases hs with rfl | rfl <;> exact hle
    · rw [dite_eq_right hz] at hs
      by_cases hfin : q.isFinal = true
      · rw [ite_eq_left hfin] at hs
        by_cases hu : q.u.val < K
        · rw [dite_eq_left hu, List.mem_singleton] at hs; subst hs
          split_ifs <;> dsimp only <;> omega
        · rw [dite_eq_right hu, List.mem_singleton] at hs; subst hs; exact hle
      · rw [ite_eq_right hfin] at hs
        by_cases hfd : q.found.val = q.nd.val
        · rw [ite_eq_left hfd] at hs
          by_cases hy : q.y.val < H
          · rw [dite_eq_left hy, List.mem_singleton] at hs; subst hs; exact hle
          · rw [dite_eq_right hy, List.mem_singleton] at hs; subst hs
            split_ifs <;> dsimp only <;> omega
        · rw [ite_eq_right hfd, List.mem_singleton] at hs; subst hs
          split_ifs <;> dsimp only <;> omega
  · by_cases hr : q.rem.val = 0
    · rw [dite_eq_left hr, List.mem_singleton] at hs; subst hs; exact hle
    · rw [dite_eq_right hr, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨w, _, rfl⟩ <;> exact hle
  · by_cases hh : M.halted q.mCfg = true
    · rw [ite_eq_left hh] at hs
      by_cases hf : q.flag = true
      · rw [ite_eq_left hf] at hs
        by_cases hz : q.z.val < H
        · rw [dite_eq_left hz, List.mem_singleton] at hs; subst hs; exact hle
        · rw [dite_eq_right hz, List.mem_singleton] at hs; subst hs
          split_ifs <;> dsimp only <;> omega
      · rw [ite_eq_right hf, List.mem_singleton] at hs; subst hs
        split_ifs <;> dsimp only <;> omega
    · rw [ite_eq_right hh, List.mem_map] at hs; rcases hs with ⟨w, _, rfl⟩; exact hle
  · simp at hs

private theorem reach_acc_le_u (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H)
    (x : Inp) {a b : CompClean Clean B K H × Cat}
    (hle : a.1.accCount.val ≤ a.1.u.val)
    (hr : Reach (complementCatNDMachine M B K H mask xorFn hash) x a b) :
    b.1.accCount.val ≤ b.1.u.val := by
  obtain ⟨k, hk⟩ := hr
  induction hk with
  | refl => exact hle
  | step _ h ih =>
    exact compStep_preserves_acc_le_u M B K H mask xorFn hash x (ih hle) h

private theorem filter_lt_eq_self {α : Type*} (S : Finset α) (f : α → Nat) {H : Nat}
    (hH : ∀ w, f w < H) : S.filter (fun w => f w < H) = S := by
  ext w; simp [hH w]

private theorem card_filter_lt_succ_of_inj {α : Type*} [DecidableEq α]
    (S : Finset α) {H : Nat} (f : α → Fin H)
    (hinj : ∀ w ∈ S, ∀ v ∈ S, f w = f v → w = v)
    (v₀ : α) (hv₀ : v₀ ∈ S) (z : Nat) (hfv₀ : (f v₀).val = z) :
    (S.filter fun w => (f w).val < z + 1).card =
      (S.filter fun w => (f w).val < z).card + 1 := by
  have hins : (S.filter fun w => (f w).val < z + 1) =
      insert v₀ (S.filter fun w => (f w).val < z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, hlt⟩
      by_cases hwz : (f w).val = z
      · exact Or.inl (hinj w hw v₀ hv₀ (Fin.ext (hwz.trans hfv₀.symm)))
      · exact Or.inr ⟨hw, by omega⟩
    · rintro (rfl | ⟨hw, hlt⟩)
      · exact ⟨hv₀, by omega⟩
      · exact ⟨hw, by omega⟩
  have hv_not : v₀ ∉ S.filter fun w => (f w).val < z := by simp [hfv₀]
  rw [hins, Finset.card_insert_of_notMem hv_not]

open Classical in
private theorem comp_complete_of_false [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (hres : RestoresOnHalt M x) (hhalt : CanReachHalt M x)
    (hnoAcc : ∀ (τ' : Cat) (q : Clean) (σ : Cat),
      M.halted q = true → Reach M x (M.start, τ') (q, σ) → M.accept q = false)
    (τ : Cat)
    (hmaj : K < 2 * (Finset.univ.filter fun u : Fin K =>
      GoodPair M x τ (mask u) xorFn (hash u) B).card) :
    ∃ qd : CompClean Clean B K H,
      (complementCatNDMachine M B K H mask xorFn hash).halted qd = true ∧
      (complementCatNDMachine M B K H mask xorFn hash).accept qd = true ∧
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        ((complementCatNDMachine M B K H mask xorFn hash).start, τ) (qd, τ) := by
  classical
  let C := complementCatNDMachine M B K H mask xorFn hash
  let goodU := Finset.univ.filter fun u : Fin K =>
    GoodPair M x τ (mask u) xorFn (hash u) B
  have hGoodLoopZ : ∀ (u : Fin K) (hu_good : u ∈ goodU) (τ' : Cat) (hτ' : τ' = xorFn τ (mask u))
      (remZ : Nat) (q : CompClean Clean B K H),
      q.tag = .loopZ → q.u.val = u.val → q.nd.val = (reachableWithinFinset M x τ' q.d.val).card →
      q.found.val = ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
        (hash u v).val < q.z.val).card →
      H - q.z.val ≤ remZ →
      (q.isFinal = false → q.y.val < H ∧
        ∀ w ∈ reachableWithinFinset M x τ' (q.d.val + 1), (hash u w).val ≠ q.y.val) →
      (q.isFinal = true →
        ∀ v ∈ reachableWithinFinset M x τ' q.d.val, !(M.halted v.1 && M.accept v.1) = true) →
      ∃ q' : CompClean Clean B K H,
        (if q.isFinal then q'.tag = .seedStart ∧ q'.u.val = u.val + 1 ∧
          q'.accCount.val = min (q.accCount.val + 1) K
        else q'.tag = .loopY ∧ q'.u = q.u ∧ q'.d = q.d ∧ q'.nd = q.nd ∧ q'.y.val = q.y.val + 1 ∧
          q'.nNext = q.nNext ∧ q'.accCount = q.accCount) ∧
        Reach C x (q, τ') (q', if q.isFinal then τ else τ') := by
    intro u hu_good τ' hτ' remZ
    have hgood : GoodPair M x τ (mask u) xorFn (hash u) B := by simpa [goodU] using hu_good
    dsimp only [GoodPair] at hgood
    rw [← hτ'] at hgood
    induction remZ with
    | zero =>
      intro q htag hqu hnd hfound hremZ hfinF _
      have hzH : ¬ (q.z.val < H) := by omega
      have hcard_all : ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val).card = (reachableWithinFinset M x τ' q.d.val).card := by
        rw [filter_lt_eq_self _ _ fun v => by have := (hash u v).isLt; omega]
      have hfound_eq : q.found.val = q.nd.val := by rw [hfound, hcard_all, ← hnd]
      by_cases hfinT : q.isFinal = true
      · let q' : CompClean Clean B K H :=
          { q with tag := .seedStart, u := ⟨q.u.val + 1, by have := u.isLt; omega⟩,
                   accCount := ⟨min (q.accCount.val + 1) K, by omega⟩ }
        have hs : (q', τ) ∈ C.step x (q, τ') := by
          have huK : q.u.val < K := by rw [hqu]; exact u.isLt
          have hstep :
              ({ q with
                  tag := .seedStart
                  u := ⟨q.u.val + 1, by omega⟩
                  accCount := if q.found.val = q.nd.val
                    then ⟨min (q.accCount.val + 1) K, by omega⟩ else q.accCount },
                xorFn τ' (mask ⟨q.u.val, huK⟩)) ∈ C.step x (q, τ') := by
            simp [C, complementCatNDMachine, compStep, htag, hzH, hfinT, huK]
          have hmeq : mask ⟨q.u.val, huK⟩ = mask u := by congr 1; exact Fin.ext hqu
          have hτ'' : xorFn τ' (mask u) = τ := by rw [hτ', hxorInv]
          rw [hmeq, hτ''] at hstep
          simpa [q', hfound_eq] using hstep
        exact ⟨q', by simp [hfinT, q', hqu], by simpa [hfinT] using reach_of_mem_step hs⟩
      · have hff : q.isFinal = false := Bool.eq_false_iff.mpr hfinT
        have hy := (hfinF hff).1
        let q' : CompClean Clean B K H := { q with tag := .loopY, y := ⟨q.y.val + 1, by omega⟩ }
        have hs : (q', τ') ∈ C.step x (q, τ') := by
          simp [C, complementCatNDMachine, compStep, htag, hzH, hff, hfound_eq, hy, q']
        exact ⟨q', by simp [hff, q'], by simpa [hff] using reach_of_mem_step hs⟩
    | succ remZ ihZ =>
      intro q htag hqu hnd hfound hremZ hfinF hfinT
      by_cases hz : q.z.val < H
      · by_cases hex : ∃ v ∈ reachableWithinFinset M x τ' q.d.val, (hash u v).val = q.z.val
        · obtain ⟨v, hv_mem, hv_hash⟩ := hex
          have hv_rw : ReachWithin M x q.d.val (M.start, τ') v :=
            mem_reachableWithinFinset.mp hv_mem
          obtain ⟨kv, hkv_le, hkv_step⟩ := mem_reachableWithinFinset.mp hv_mem
          let qW : CompClean Clean B K H :=
            { q with tag := .walkZ, rem := ⟨q.d.val, by have := q.d.isLt; omega⟩, mCfg := M.start }
          have hsW : (qW, τ') ∈ C.step x (q, τ') := by
            simp [C, complementCatNDMachine, compStep, htag, hz, qW]
          have hrW : Reach C x (qW, τ')
              ({ qW with rem := ⟨qW.rem.val - kv, by have := qW.rem.isLt; omega⟩, mCfg := v.1 }, v.2) :=
            comp_walk_exact M B K H mask xorFn hash x (M.start, τ') v qW (Or.inr rfl)
              (by simpa [qW] using hkv_le) rfl hkv_step
          let qW' : CompClean Clean B K H :=
            { qW with rem := ⟨qW.rem.val - kv, by have := qW.rem.isLt; omega⟩, mCfg := v.1 }
          have hok_true :
              (if hu' : qW'.u.val < K then
                let hFn := hash ⟨qW'.u.val, hu'⟩
                let hzv := decide ((hFn (qW'.mCfg, v.2)).val = qW'.z.val)
                if qW'.isFinal then hzv && !(M.halted qW'.mCfg && M.accept qW'.mCfg)
                else hzv && decide ((hFn (qW'.mCfg, v.2)).val ≠ qW'.y.val) &&
                  (M.step x (qW'.mCfg, v.2)).all (fun w => decide ((hFn w).val ≠ qW'.y.val))
              else false) = true := by
            have huK : qW'.u.val < K := by simp [qW', qW, hqu]
            have hfn_eq : hash ⟨qW'.u.val, huK⟩ = hash u := by
              congr 1; exact Fin.ext (by simp [qW', qW, hqu])
            have hv_eq : (qW'.mCfg, v.2) = v := by ext <;> rfl
            have hzv : decide ((hash u v).val = qW'.z.val) = true := by simp [qW', qW, hv_hash]
            simp only [huK, ↓reduceDIte, hfn_eq, hv_eq]
            by_cases hft : qW'.isFinal = true
            · have hftq : q.isFinal = true := by simpa [qW', qW] using hft
              simp only [hft, ↓reduceIte, hzv, Bool.true_and]
              simpa [qW', qW] using hfinT hftq v hv_mem
            · have hff : q.isFinal = false := by
                have : qW'.isFinal = false := Bool.eq_false_iff.mpr hft
                simpa [qW', qW] using this
              have hne_y : decide ((hash u v).val ≠ qW'.y.val) = true := by
                simp only [decide_eq_true_eq, qW', qW]
                exact (hfinF hff).2 v (mem_reachableWithinFinset.mpr (reachWithin_mono (Nat.le_succ _) hv_rw))
              simp only [hft, Bool.false_eq_true, ↓reduceIte, hzv, hne_y, Bool.true_and,
                List.all_eq_true, decide_eq_true_eq]
              intro w hw; simp only [qW', qW]
              exact (hfinF hff).2 w (mem_reachableWithinFinset.mpr (reachWithin_step hv_rw hw))
          let qR : CompClean Clean B K H := { qW' with tag := .restoreZ, flag := true }
          have hsR : (qR, v.2) ∈ C.step x (qW', v.2) := by
            have hm := mem_compStep_walkZ_stop M B K H mask xorFn hash x qW' rfl v.2
            dsimp only at hm
            rwa [hok_true] at hm
          have hv_reach : Reach M x (M.start, τ') (qR.mCfg, v.2) := by
            have : (qR.mCfg, v.2) = v := by ext <;> rfl
            rw [this]; exact reach_of_reachWithin hv_rw
          obtain ⟨qh, hqh, hr_halt⟩ := comp_restore_to_halted M B K H mask xorFn hash x qR
            (Or.inr rfl) τ' v.2 hres hhalt hv_reach
          let qZ' : CompClean Clean B K H :=
            { qR with tag := .loopZ, z := ⟨q.z.val + 1, by omega⟩,
                      found := ⟨min (q.found.val + 1) B, by omega⟩, mCfg := qh }
          have hsZ' : (qZ', τ') ∈ C.step x ({ qR with mCfg := qh }, τ') := by
            have hzR : ({ qR with mCfg := qh } : CompClean Clean B K H).z.val < H := by simpa [qR] using hz
            simp only [C, complementCatNDMachine, compStep, qR, hqh, hzR, ↓reduceIte, ↓reduceDIte]
            simp [qZ', qR, qW', qW]
          have hcard_lt : (reachableWithinFinset M x τ' q.d.val).card ≤ B :=
            le_trans (Finset.card_le_card (reachableWithinFinset_subset M x τ' q.d.val)) hgood.1
          have hcard_step :
              ((reachableWithinFinset M x τ' q.d.val).filter fun w => (hash u w).val < q.z.val + 1).card =
              ((reachableWithinFinset M x τ' q.d.val).filter fun w => (hash u w).val < q.z.val).card + 1 :=
            card_filter_lt_succ_of_inj _ (hash u)
              (fun w hw w' hw' => hgood.2 w (reachableWithinFinset_subset M x τ' q.d.val hw)
                w' (reachableWithinFinset_subset M x τ' q.d.val hw')) v hv_mem q.z.val hv_hash
          have hfound_next : qZ'.found.val = ((reachableWithinFinset M x τ' qZ'.d.val).filter fun w =>
              (hash u w).val < qZ'.z.val).card := by
            have hle_b := le_trans
              (Finset.card_le_card (Finset.filter_subset (fun w => (hash u w).val < q.z.val + 1)
                (reachableWithinFinset M x τ' q.d.val)))
              hcard_lt
            have hfound_lt : q.found.val + 1 ≤ B := by rw [hfound, ← hcard_step]; exact hle_b
            simp only [qZ', qR, qW', qW, Nat.min_eq_left hfound_lt]; rw [hcard_step, hfound]
          have hnd' : qZ'.nd.val = (reachableWithinFinset M x τ' qZ'.d.val).card := by
            simpa [qZ', qR, qW', qW] using hnd
          obtain ⟨q', hq'_spec, hr'⟩ := ihZ qZ' rfl (by simpa [qZ', qR, qW', qW] using hqu)
            hnd' hfound_next (by simp [qZ']; omega)
            (by simpa [qZ', qR, qW', qW] using hfinF) (by simpa [qZ', qR, qW', qW] using hfinT)
          exact ⟨q', by simpa [qZ', qR, qW', qW] using hq'_spec,
            reach_trans (reach_of_mem_step hsW) (reach_trans hrW
              (reach_trans (reach_of_mem_step hsR)
                (reach_trans hr_halt (reach_trans (reach_of_mem_step hsZ') hr'))))⟩
        · let qZ' : CompClean Clean B K H := { q with z := ⟨q.z.val + 1, by omega⟩ }
          have hsZ' : (qZ', τ') ∈ C.step x (q, τ') := by
            simp [C, complementCatNDMachine, compStep, htag, hz, qZ']
          have hcard_same :
              ((reachableWithinFinset M x τ' q.d.val).filter fun w => (hash u w).val < q.z.val + 1) =
              ((reachableWithinFinset M x τ' q.d.val).filter fun w => (hash u w).val < q.z.val) := by
            ext w; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hw, _⟩ => ⟨hw, by have : (hash u w).val ≠ q.z.val := fun e => hex ⟨w, hw, e⟩; omega⟩,
              fun ⟨hw, _⟩ => ⟨hw, by omega⟩⟩
          have hfound_next : qZ'.found.val = ((reachableWithinFinset M x τ' qZ'.d.val).filter fun w =>
              (hash u w).val < qZ'.z.val).card := by simp only [qZ']; rw [hcard_same, hfound]
          obtain ⟨q', hq'_spec, hr'⟩ := ihZ qZ' htag (by simpa [qZ'] using hqu)
            (by simpa [qZ'] using hnd) hfound_next (by simp [qZ']; omega)
            (by simpa [qZ'] using hfinF) (by simpa [qZ'] using hfinT)
          exact ⟨q', by simpa [qZ'] using hq'_spec, reach_trans (reach_of_mem_step hsZ') hr'⟩
      · exact ihZ q htag hqu hnd hfound (by omega) hfinF hfinT
  have hGoodLoopY : ∀ (u : Fin K) (hu_good : u ∈ goodU) (τ' : Cat) (hτ' : τ' = xorFn τ (mask u))
      (remY : Nat) (q : CompClean Clean B K H),
      q.tag = .loopY → q.u.val = u.val → q.d.val < B →
      q.nd.val = (reachableWithinFinset M x τ' q.d.val).card →
      q.nNext.val = ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
        (hash u w).val < q.y.val).card →
      H - q.y.val ≤ remY →
      ∃ q' : CompClean Clean B K H,
        q'.tag = .outerD ∧ q'.u = q.u ∧ q'.d.val = q.d.val + 1 ∧
        q'.nd.val = (reachableWithinFinset M x τ' (q.d.val + 1)).card ∧
        q'.accCount = q.accCount ∧
        Reach C x (q, τ') (q', τ') := by
    intro u hu_good τ' hτ' remY
    have hgood : GoodPair M x τ (mask u) xorFn (hash u) B := by simpa [goodU] using hu_good
    dsimp only [GoodPair] at hgood
    rw [← hτ'] at hgood
    induction remY with
    | zero =>
      intro q htag hqu hd hnd hnNext hremY
      have hyH : ¬ (q.y.val < H) := by omega
      let q' : CompClean Clean B K H :=
        { q with tag := .outerD, d := ⟨q.d.val + 1, by omega⟩, nd := q.nNext }
      have hs : (q', τ') ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hyH, hd, q']
      have hcard_all : ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
          (hash u w).val < q.y.val).card = (reachableWithinFinset M x τ' (q.d.val + 1)).card := by
        rw [filter_lt_eq_self _ _ fun w => by have := (hash u w).isLt; omega]
      refine ⟨q', rfl, rfl, rfl, ?_, rfl, reach_of_mem_step hs⟩
      simpa [q', hnNext] using hcard_all
    | succ remY ihY =>
      intro q htag hqu hd hnd hnNext hremY
      by_cases hy : q.y.val < H
      · by_cases hex : ∃ w ∈ reachableWithinFinset M x τ' (q.d.val + 1), (hash u w).val = q.y.val
        · obtain ⟨w, hw_mem, hw_hash⟩ := hex
          have hw_rw : ReachWithin M x (q.d.val + 1) (M.start, τ') w :=
            mem_reachableWithinFinset.mp hw_mem
          obtain ⟨kw, hkw_le, hkw_step⟩ := mem_reachableWithinFinset.mp hw_mem
          let qW : CompClean Clean B K H :=
            { q with tag := .walkY, rem := ⟨q.d.val + 1, by have := q.d.isLt; omega⟩, mCfg := M.start }
          have hsW : (qW, τ') ∈ C.step x (q, τ') := by
            simp [C, complementCatNDMachine, compStep, htag, hy, qW]
          have hrW := comp_walk_exact M B K H mask xorFn hash x (M.start, τ') w qW (Or.inl rfl)
            (by simpa [qW] using hkw_le) rfl hkw_step
          let qW' : CompClean Clean B K H :=
            { qW with rem := ⟨qW.rem.val - kw, by have := qW.rem.isLt; omega⟩, mCfg := w.1 }
          have hhit_true : (if hu' : qW'.u.val < K then
              decide ((hash ⟨qW'.u.val, hu'⟩ (qW'.mCfg, w.2)).val = qW'.y.val) else false) = true := by
            have huK : qW'.u.val < K := by simp [qW', qW, hqu]
            have hfn_eq : hash ⟨qW'.u.val, huK⟩ = hash u := by
              congr 1; exact Fin.ext (by simp [qW', qW, hqu])
            have hw_eq : (qW'.mCfg, w.2) = w := by ext <;> rfl
            simp only [huK, ↓reduceDIte, hfn_eq, hw_eq, decide_eq_true_eq]
            simpa [qW', qW] using hw_hash
          let qR : CompClean Clean B K H := { qW' with tag := .restoreY, flag := true }
          have hsR : (qR, w.2) ∈ C.step x (qW', w.2) := by
            have hm := mem_compStep_walkY_stop M B K H mask xorFn hash x qW' rfl w.2
            dsimp only at hm
            rwa [hhit_true] at hm
          have hw_reach : Reach M x (M.start, τ') (qR.mCfg, w.2) := by
            have : (qR.mCfg, w.2) = w := by ext <;> rfl
            rw [this]; exact reach_of_reachWithin hw_rw
          obtain ⟨qh, hqh, hr_halt⟩ := comp_restore_to_halted M B K H mask xorFn hash x qR
            (Or.inl rfl) τ' w.2 hres hhalt hw_reach
          let qY' : CompClean Clean B K H :=
            { qR with tag := .loopY, y := ⟨q.y.val + 1, by omega⟩,
                      nNext := ⟨min (q.nNext.val + 1) B, by omega⟩, mCfg := qh }
          have hsY' : (qY', τ') ∈ C.step x ({ qR with mCfg := qh }, τ') := by
            have hyR : ({ qR with mCfg := qh } : CompClean Clean B K H).y.val < H := by simpa [qR] using hy
            simp only [C, complementCatNDMachine, compStep, qR, hqh, hyR, ↓reduceIte]
            simp [qY', qR, qW', qW]
          have hcard_lt : (reachableWithinFinset M x τ' (q.d.val + 1)).card ≤ B :=
            le_trans (Finset.card_le_card (reachableWithinFinset_subset M x τ' (q.d.val + 1))) hgood.1
          have hcard_step :
              ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun v => (hash u v).val < q.y.val + 1).card =
              ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun v => (hash u v).val < q.y.val).card + 1 :=
            card_filter_lt_succ_of_inj _ (hash u)
              (fun v hv v' hv' => hgood.2 v (reachableWithinFinset_subset M x τ' (q.d.val + 1) hv)
                v' (reachableWithinFinset_subset M x τ' (q.d.val + 1) hv')) w hw_mem q.y.val hw_hash
          have hnNext' : qY'.nNext.val = ((reachableWithinFinset M x τ' (qY'.d.val + 1)).filter fun v =>
              (hash u v).val < qY'.y.val).card := by
            have hle_b := le_trans
              (Finset.card_le_card (Finset.filter_subset (fun v => (hash u v).val < q.y.val + 1)
                (reachableWithinFinset M x τ' (q.d.val + 1))))
              hcard_lt
            have hn_lt : q.nNext.val + 1 ≤ B := by rw [hnNext, ← hcard_step]; exact hle_b
            simp only [qY', qR, qW', qW, Nat.min_eq_left hn_lt]; rw [hcard_step, hnNext]
          obtain ⟨qOut, ho1, ho2, ho3, ho4, ho5, hrOut⟩ :=
            ihY qY' rfl (by simpa [qY', qR, qW', qW] using hqu)
              (by simpa [qY', qR, qW', qW] using hd) (by simpa [qY', qR, qW', qW] using hnd)
              hnNext' (by simp [qY']; omega)
          refine ⟨qOut, ho1, by simpa [qY', qR, qW', qW] using ho2, by simpa [qY', qR, qW', qW] using ho3,
            by simpa [qY', qR, qW', qW] using ho4, by simpa [qY', qR, qW', qW] using ho5,
            reach_trans (reach_of_mem_step hsW) (reach_trans hrW
              (reach_trans (reach_of_mem_step hsR)
                (reach_trans hr_halt (reach_trans (reach_of_mem_step hsY') hrOut))))⟩
        · -- Exclude `y` via `bExclude -> loopZ`
          have hnot : ∀ w ∈ reachableWithinFinset M x τ' (q.d.val + 1), (hash u w).val ≠ q.y.val :=
            fun w hw heq => hex ⟨w, hw, heq⟩
          have hstart_mem : (M.start, τ') ∈ reachableWithinFinset M x τ' (q.d.val + 1) :=
            mem_reachableWithinFinset.mpr ⟨0, Nat.zero_le _, ReachStep.refl _⟩
          have hstart_ne : (hash u (M.start, τ')).val ≠ q.y.val := hnot _ hstart_mem
          let qZ : CompClean Clean B K H :=
            { q with
                tag := .loopZ
                isFinal := false
                z := ⟨0, Nat.zero_lt_succ H⟩
                found := ⟨0, Nat.zero_lt_succ B⟩ }
          have hsZ : (qZ, τ') ∈ C.step x (q, τ') := by
            have huK : q.u.val < K := by rw [hqu]; exact u.isLt
            have hfn_eq : hash ⟨q.u.val, huK⟩ = hash u := by
              congr 1; exact Fin.ext hqu
            simp [C, complementCatNDMachine, compStep, htag, hy, huK, hfn_eq, hstart_ne, qZ]
          obtain ⟨qY', hspec, hrZ⟩ := hGoodLoopZ u hu_good τ' hτ' H qZ rfl
            (by simpa [qZ] using hqu) (by simpa [qZ] using hnd)
            (by simp [qZ]) (by simp [qZ]) (fun _ => ⟨hy, hnot⟩)
            (fun hf => by simp [qZ] at hf)
          simp only [qZ, Bool.false_eq_true, ↓reduceIte] at hspec hrZ
          rcases hspec with ⟨hy1, hy2, hy3, hndY, hy4, hy5, hy6⟩
          have hnNext' :
              qY'.nNext.val = ((reachableWithinFinset M x τ' (qY'.d.val + 1)).filter fun w =>
                (hash u w).val < qY'.y.val).card := by
            rw [hy5, hy3]
            have hcard_same :
                ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
                  (hash u w).val < qY'.y.val) =
                ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
                  (hash u w).val < q.y.val) := by
              ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hw, hlt⟩
                have hne := hnot w hw
                exact ⟨hw, by rw [hy4] at hlt; omega⟩
              · rintro ⟨hw, hlt⟩
                exact ⟨hw, by rw [hy4]; omega⟩
            rw [hcard_same, ← hnNext]
          obtain ⟨qOut, ho1, ho2, ho3, ho4, ho5, hrOut⟩ :=
            ihY qY' hy1 (by rw [hy2]; exact hqu) (by rw [hy3]; exact hd)
              (by rw [hndY, hy3]; exact hnd) hnNext' (by rw [hy4]; omega)
          refine ⟨qOut, ho1, ?_, ?_, ?_, ?_,
            reach_trans (reach_of_mem_step hsZ) (reach_trans hrZ hrOut)⟩
          · exact ho2.trans hy2
          · rw [ho3, hy3]
          · rw [hy3] at ho4; exact ho4
          · exact ho5.trans hy6
      · exact ihY q htag hqu hd hnd hnNext (by omega)
  have hGoodOuterD : ∀ (u : Fin K) (hu_good : u ∈ goodU) (τ' : Cat) (hτ' : τ' = xorFn τ (mask u))
      (remD : Nat) (q : CompClean Clean B K H),
      q.tag = .outerD → q.u.val = u.val →
      q.nd.val = (reachableWithinFinset M x τ' q.d.val).card →
      B - q.d.val ≤ remD →
      ∃ q' : CompClean Clean B K H,
        q'.tag = .seedStart ∧ q'.u.val = u.val + 1 ∧
        q'.accCount.val = min (q.accCount.val + 1) K ∧
        Reach C x (q, τ') (q', τ) := by
    intro u hu_good τ' hτ' remD
    have hgood : GoodPair M x τ (mask u) xorFn (hash u) B := by
      simpa [goodU] using hu_good
    dsimp only [GoodPair] at hgood
    rw [← hτ'] at hgood
    induction remD with
    | zero =>
      intro q htag hqu hnd hremD
      have hdB : ¬ (q.d.val < B) := by omega
      let qZ : CompClean Clean B K H :=
        { q with
            tag := .loopZ
            isFinal := true
            z := ⟨0, Nat.zero_lt_succ H⟩
            found := ⟨0, Nat.zero_lt_succ B⟩ }
      have hsZ : (qZ, τ') ∈ C.step x (q, τ') := by
        simp [C, complementCatNDMachine, compStep, htag, hdB, qZ]
      have hno_acc : ∀ v ∈ reachableWithinFinset M x τ' qZ.d.val,
          !(M.halted v.1 && M.accept v.1) = true := by
        intro v hv
        by_cases hhv : M.halted v.1 = true
        · simp only [hhv, Bool.true_and, Bool.not_eq_true']
          rw [hnoAcc τ' v.1 v.2 hhv
            (mem_reachableFinset.mp (reachableWithinFinset_subset M x τ' qZ.d.val hv))]
          rfl
        · simp [hhv]
      obtain ⟨q', hspec, hrZ⟩ := hGoodLoopZ u hu_good τ' hτ' H qZ rfl
        (by simpa [qZ] using hqu) (by simpa [qZ] using hnd) (by simp [qZ]) (by simp [qZ])
        (fun hf => by simp [qZ] at hf) (fun _ => hno_acc)
      simp only [qZ, ↓reduceIte] at hspec hrZ
      exact ⟨q', hspec.1, hspec.2.1, hspec.2.2, reach_trans (reach_of_mem_step hsZ) hrZ⟩
    | succ remD ihD =>
      intro q htag hqu hnd hremD
      by_cases hd : q.d.val < B
      · let qY : CompClean Clean B K H :=
          { q with
              tag := .loopY
              y := ⟨0, Nat.zero_lt_succ H⟩
              nNext := ⟨0, Nat.zero_lt_succ B⟩ }
        have hsY : (qY, τ') ∈ C.step x (q, τ') := by
          simp [C, complementCatNDMachine, compStep, htag, hd, qY]
        obtain ⟨qD', hd1, hd2, hd3, hd4, hd5, hrY⟩ := hGoodLoopY u hu_good τ' hτ' H qY rfl
          (by simpa [qY] using hqu) (by simpa [qY] using hd) (by simpa [qY] using hnd)
          (by simp [qY]) (by simp [qY])
        obtain ⟨q', h1, h2, h3, hrD⟩ := ihD qD' hd1 (by rw [hd2]; exact hqu)
          (by rw [hd3]; exact hd4) (by rw [hd3]; simp [qY]; omega)
        refine ⟨q', h1, h2, ?_, reach_trans (reach_of_mem_step hsY) (reach_trans hrY hrD)⟩
        simpa [qY] using h3.trans (congrArg (fun a => min (a.val + 1) K) hd5)
      · exact ihD q htag hqu hnd (by omega)
  have hGoodSeeds : ∀ (remU : Nat) (q : CompClean Clean B K H),
      q.tag = .seedStart → K - q.u.val ≤ remU →
      q.accCount.val ≤ q.u.val →
      (Finset.univ.filter fun u : Fin K => u.val < q.u.val ∧ u ∈ goodU).card ≤ q.accCount.val →
      ∃ q' : CompClean Clean B K H,
        q'.tag = .seedStart ∧ q'.u.val = K ∧ goodU.card ≤ q'.accCount.val ∧
        Reach C x (q, τ) (q', τ) := by
    intro remU
    induction remU with
    | zero =>
      intro q htag hremU _ hcnt
      have huK : q.u.val = K := by have := q.u.isLt; omega
      have heq_good :
          (Finset.univ.filter fun u : Fin K => u.val < q.u.val ∧ u ∈ goodU) = goodU := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro _
        rw [huK]
        exact u.isLt
      rw [heq_good] at hcnt
      exact ⟨q, htag, huK, hcnt, reach_refl _ _ _⟩
    | succ remU ihU =>
      intro q htag hremU hleU hcnt
      by_cases hu : q.u.val < K
      · let u : Fin K := ⟨q.u.val, hu⟩
        let τ' := xorFn τ (mask u)
        by_cases hB0 : 1 ≤ B
        · let qD : CompClean Clean B K H :=
            { q with tag := .outerD, d := ⟨0, Nat.zero_lt_succ B⟩, nd := ⟨min 1 B, by omega⟩ }
          have hsD : (qD, τ') ∈ C.step x (q, τ) := by
            simp [C, complementCatNDMachine, compStep, htag, hu, qD, τ', u]
          by_cases hu_good : u ∈ goodU
          · have hnd0 : qD.nd.val = (reachableWithinFinset M x τ' qD.d.val).card := by
              simp only [qD, Nat.min_eq_left hB0, reachableWithinFinset_zero, Finset.card_singleton]
            obtain ⟨qNext, hn1, hn2, hn3, hrNext⟩ :=
              hGoodOuterD u hu_good τ' rfl B qD rfl rfl hnd0 (by simp [qD])
            have hle_next : qNext.accCount.val ≤ qNext.u.val := by
              rw [hn2, hn3]; simp [qD, u]; omega
            have hcnt_next :
                (Finset.univ.filter fun v : Fin K => v.val < qNext.u.val ∧ v ∈ goodU).card ≤
                  qNext.accCount.val := by
              have hsub :
                  (Finset.univ.filter fun v : Fin K => v.val < qNext.u.val ∧ v ∈ goodU) =
                  insert u (Finset.univ.filter fun v : Fin K => v.val < q.u.val ∧ v ∈ goodU) := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hn2]
                constructor
                · rintro ⟨hvlt, hvgood⟩
                  by_cases hvu : v.val = u.val
                  · left; exact Fin.ext hvu
                  · right; exact ⟨by simp [u] at hvlt hvu ⊢; omega, hvgood⟩
                · rintro (rfl | ⟨hvlt, hvgood⟩)
                  · exact ⟨by simp [u], hu_good⟩
                  · exact ⟨by simp [u]; omega, hvgood⟩
              have hunot : u ∉ Finset.univ.filter fun v : Fin K => v.val < q.u.val ∧ v ∈ goodU := by
                simp [u]
              rw [hsub, Finset.card_insert_of_notMem hunot, hn3]
              simp only [qD]
              have hmin : min (q.accCount.val + 1) K = q.accCount.val + 1 := by omega
              rw [hmin]
              omega
            obtain ⟨q', h1, h2, h3, hr'⟩ := ihU qNext hn1 (by rw [hn2]; simp [u]; omega)
              hle_next hcnt_next
            exact ⟨q', h1, h2, h3, reach_trans (reach_of_mem_step hsD) (reach_trans hrNext hr')⟩
          · -- `u ∉ goodU`: exit without losing `accCount`
            obtain ⟨qNext, hn1, hn2, hacc, hrNext⟩ := comp_outerD_exits M B K H mask xorFn
              hxorInv hash x τ hres hhalt B qD rfl hu (by simp [qD])
            have hle_next : qNext.accCount.val ≤ qNext.u.val :=
              reach_acc_le_u M B K H mask xorFn hash x (by simpa [qD] using hleU) hrNext
            have hcnt_next :
                (Finset.univ.filter fun v : Fin K => v.val < qNext.u.val ∧ v ∈ goodU).card ≤
                  qNext.accCount.val := by
              have hsub :
                  (Finset.univ.filter fun v : Fin K => v.val < qNext.u.val ∧ v ∈ goodU) =
                  Finset.univ.filter fun v : Fin K => v.val < q.u.val ∧ v ∈ goodU := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn2, qD]
                constructor
                · rintro ⟨hvlt, hvgood⟩
                  have hne : v.val ≠ q.u.val := fun heq => hu_good (by convert hvgood; exact Fin.ext heq.symm)
                  exact ⟨by omega, hvgood⟩
                · rintro ⟨hvlt, hvgood⟩
                  exact ⟨by omega, hvgood⟩
              rw [hsub]
              exact le_trans hcnt hacc
            obtain ⟨q', h1, h2, h3, hr'⟩ := ihU qNext hn1 (by rw [hn2]; dsimp [qD]; omega)
              hle_next hcnt_next
            exact ⟨q', h1, h2, h3, reach_trans (reach_of_mem_step hsD) (reach_trans hrNext hr')⟩
        · -- `B = 0` contradicts `goodU` nonempty (`K < 2 * goodU.card` and `1 ≤ |Reach|`)
          have hmaj' : K < 2 * goodU.card := hmaj
          have hgood_pos : 0 < goodU.card := by omega
          obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hgood_pos
          have hgp : GoodPair M x τ (mask u0) xorFn (hash u0) B := by simpa [goodU] using hu0
          have hpos := card_reachableFinset_pos M x (xorFn τ (mask u0))
          have hle := hgp.1
          omega
      · exact ihU q htag (by omega) hleU hcnt
  let qInit : CompClean Clean B K H := C.start
  let qSeed0 : CompClean Clean B K H :=
    { qInit with tag := .seedStart, u := ⟨0, Nat.zero_lt_succ K⟩, accCount := ⟨0, Nat.zero_lt_succ K⟩ }
  have hs0 : (qSeed0, τ) ∈ C.step x (qInit, τ) := by
    simp [C, complementCatNDMachine, compStep, qInit, qSeed0]
  obtain ⟨qK, hqK_tag, hqK_u, hqK_cnt, hrK⟩ :=
    hGoodSeeds K qSeed0 rfl (by simp [qSeed0]) (by simp [qSeed0]) (by simp [qSeed0])
  have hnot_u : ¬ (qK.u.val < K) := by rw [hqK_u]; exact Nat.lt_irrefl K
  let qDone : CompClean Clean B K H :=
    { qK with tag := .done, flag := decide (K < 2 * qK.accCount.val) }
  have hsDone : (qDone, τ) ∈ C.step x (qK, τ) := by
    simp [C, complementCatNDMachine, compStep, hqK_tag, hnot_u, qDone]
  have hflag : qDone.flag = true := by
    simp only [qDone, decide_eq_true_eq]
    have hmaj' : K < 2 * goodU.card := hmaj
    omega
  refine ⟨qDone, by simp [complementCatNDMachine, qDone],
    by simp only [complementCatNDMachine]; exact hflag,
    reach_trans (reach_of_mem_step hs0) (reach_trans hrK (reach_of_mem_step hsDone))⟩

private def CompSoundInv [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (goodU : Finset (Fin K)) (q : CompClean Clean B K H) (σ : Cat) : Prop :=
  q.accCount.val + (Finset.univ.filter fun u : Fin K => u.val < q.u.val ∧ u ∈ goodU).card ≤ q.u.val ∧
  (q.tag = .done → q.flag = true → q.u.val = K ∧ K < 2 * q.accCount.val) ∧
  match q.tag with
  | .init | .seedStart | .done => True
  | .outerD =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val ≤ B ∧ (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val
  | .loopY =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val < B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
        (hash u w).val < q.y.val).card ≤ q.nNext.val
  | .walkY =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val < B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
        (hash u w).val < q.y.val).card ≤ q.nNext.val ∧
      q.rem.val ≤ q.d.val + 1 ∧
      ReachWithin M x (q.d.val + 1 - q.rem.val) (M.start, τ') (q.mCfg, σ)
  | .restoreY =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val < B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
        (hash u w).val < q.y.val).card ≤ q.nNext.val ∧
      (q.flag = true → ∃ w ∈ reachableWithinFinset M x τ' (q.d.val + 1), (hash u w).val = q.y.val)
  | .loopZ =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val ≤ B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      (q.isFinal = true → q.d.val = B ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ !(M.halted v.1 && M.accept v.1)).card) ∧
      (q.isFinal = false → q.d.val < B ∧
        ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
          (hash u w).val < q.y.val).card ≤ q.nNext.val ∧
        (hash u (M.start, τ')).val ≠ q.y.val ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ (hash u v).val ≠ q.y.val ∧
            (M.step x v).all (fun w => decide ((hash u w).val ≠ q.y.val))).card)
  | .walkZ =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val ≤ B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      q.rem.val ≤ q.d.val ∧
      ReachWithin M x (q.d.val - q.rem.val) (M.start, τ') (q.mCfg, σ) ∧
      (q.isFinal = true → q.d.val = B ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ !(M.halted v.1 && M.accept v.1)).card) ∧
      (q.isFinal = false → q.d.val < B ∧
        ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
          (hash u w).val < q.y.val).card ≤ q.nNext.val ∧
        (hash u (M.start, τ')).val ≠ q.y.val ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ (hash u v).val ≠ q.y.val ∧
            (M.step x v).all (fun w => decide ((hash u w).val ≠ q.y.val))).card)
  | .restoreZ =>
    ∀ hu : q.u.val < K, let u : Fin K := ⟨q.u.val, hu⟩; u ∈ goodU →
      let τ' := xorFn τ (mask u)
      q.d.val ≤ B ∧
      (reachableWithinFinset M x τ' q.d.val).card ≤ q.nd.val ∧
      (q.isFinal = true → q.d.val = B ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ !(M.halted v.1 && M.accept v.1)).card ∧
        (q.flag = true → ∃ v ∈ reachableWithinFinset M x τ' q.d.val,
          (hash u v).val = q.z.val ∧ !(M.halted v.1 && M.accept v.1) = true)) ∧
      (q.isFinal = false → q.d.val < B ∧
        ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
          (hash u w).val < q.y.val).card ≤ q.nNext.val ∧
        (hash u (M.start, τ')).val ≠ q.y.val ∧
        q.found.val ≤ ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
          (hash u v).val < q.z.val ∧ (hash u v).val ≠ q.y.val ∧
            (M.step x v).all (fun w => decide ((hash u w).val ≠ q.y.val))).card ∧
        (q.flag = true → ∃ v ∈ reachableWithinFinset M x τ' q.d.val,
          (hash u v).val = q.z.val ∧ (hash u v).val ≠ q.y.val ∧
            (M.step x v).all (fun w => decide ((hash u w).val ≠ q.y.val)) = true))

private theorem compSound_step_goodBefore {K : Nat} (goodU : Finset (Fin K)) (uVal : Nat) :
    (Finset.univ.filter fun v : Fin K => v.val < uVal + 1 ∧ v ∈ goodU).card ≤
      (Finset.univ.filter fun v : Fin K => v.val < uVal ∧ v ∈ goodU).card + 1 := by
  by_cases hu : uVal < K
  · have hsub :
        (Finset.univ.filter fun v : Fin K => v.val < uVal + 1 ∧ v ∈ goodU) ⊆
        insert ⟨uVal, hu⟩ (Finset.univ.filter fun v : Fin K => v.val < uVal ∧ v ∈ goodU) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hv ⊢
      by_cases heq : v.val = uVal
      · left; exact Fin.ext heq
      · right; exact ⟨by omega, hv.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have heq :
        (Finset.univ.filter fun v : Fin K => v.val < uVal + 1 ∧ v ∈ goodU) =
        Finset.univ.filter fun v : Fin K => v.val < uVal ∧ v ∈ goodU := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := v.isLt
      constructor <;> rintro ⟨hlt, hg⟩ <;> exact ⟨by omega, hg⟩
    rw [heq]
    exact Nat.le_succ _

private theorem card_filter_lt_succ_min {α : Type*} [DecidableEq α]
    (S : Finset α) (h : α → Nat) (P : α → Prop) [DecidablePred P]
    (B z found : Nat) (v : α) (hvS : v ∈ S) (hvh : h v = z) (hvP : P v)
    (hcf : found ≤ (S.filter fun w => h w < z ∧ P w).card) :
    min (found + 1) B ≤ (S.filter fun w => h w < z + 1 ∧ P w).card := by
  have hsub : insert v (S.filter fun w => h w < z ∧ P w) ⊆
      S.filter fun w => h w < z + 1 ∧ P w := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_filter] at hw ⊢
    rcases hw with rfl | ⟨hw1, hw2, hw3⟩
    · exact ⟨hvS, by omega, hvP⟩
    · exact ⟨hw1, by omega, hw3⟩
  have hv_not : v ∉ S.filter fun w => h w < z ∧ P w := by simp [hvh]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not] at hc
  exact le_trans (Nat.min_le_left _ _) (by omega)

private theorem compStep_preserves_compSoundInv [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat)
    (hAcc : ∀ τ' : Cat, ∃ qa : Clean,
      M.halted qa = true ∧ M.accept qa = true ∧ Reach M x (M.start, τ') (qa, τ'))
    {goodU : Finset (Fin K)}
    (hgoodDef : ∀ u : Fin K, u ∈ goodU → GoodPair M x τ (mask u) xorFn (hash u) B)
    {q q' : CompClean Clean B K H} {σ σ' : Cat}
    (hinv : CompInv M B K H mask xorFn x τ (q, σ))
    (hsound : CompSoundInv M B K H mask xorFn hash x τ goodU q σ)
    (hstep : (q', σ') ∈ compStep M B K H mask xorFn hash x q σ) :
    CompSoundInv M B K H mask xorFn hash x τ goodU q' σ' := by
  classical
  rcases hsound with ⟨hcnt, hdone, htagInv⟩
  have hAbortInv : ∀ (hu : q.u.val < K) (σ_cur : Cat),
      CompSoundInv M B K H mask xorFn hash x τ goodU
        { q with tag := .seedStart, u := ⟨q.u.val + 1, by omega⟩ }
        (xorFn σ_cur (mask ⟨q.u.val, hu⟩)) := by
    intro hu σ_cur; refine ⟨?_, fun ht => CompTag.noConfusion ht, trivial⟩
    have := compSound_step_goodBefore goodU q.u.val
    simpa using Nat.le_trans (Nat.add_le_add_left this _) (Nat.add_le_add_right hcnt 1)
  cases htag : q.tag <;> simp only [CompInv, htag] at hinv <;>
      simp only [htag] at htagInv
  · simp only [compStep, htag, List.mem_singleton] at hstep; cases hstep
    exact ⟨by simp, fun ht => CompTag.noConfusion ht, trivial⟩
  · simp only [compStep, htag] at hstep
    by_cases hu : q.u.val < K
    · rw [dite_eq_left hu, List.mem_singleton] at hstep; cases hstep
      refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
      have hB1 : 1 ≤ B := le_trans (card_reachableFinset_pos M x (xorFn τ (mask ⟨q.u.val, hu'⟩)))
        (hgoodDef ⟨q.u.val, hu'⟩ hgu).1
      simp [Nat.min_eq_left hB1, reachableWithinFinset_zero]
    · rw [dite_eq_right hu, List.mem_singleton] at hstep; cases hstep
      refine ⟨hcnt, fun _ hf => ⟨?_, of_decide_eq_true hf⟩, trivial⟩
      have := q.u.isLt; simp; omega
  · rcases hinv with ⟨hu, rfl⟩; simp only [compStep, htag] at hstep
    by_cases hd : q.d.val < B
    · rw [ite_eq_left hd, List.mem_singleton] at hstep; cases hstep
      exact ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ⟨hd, (htagInv hu' hgu).2, by simp⟩⟩
    · rw [ite_eq_right hd, List.mem_singleton] at hstep; cases hstep
      refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
      have huD := htagInv hu' hgu
      have := q.d.isLt; dsimp only
      exact ⟨huD.1, huD.2, fun _ => ⟨by omega, by simp⟩, fun hf => Bool.noConfusion hf⟩
  · rcases hinv with ⟨hu, rfl, hd⟩; simp only [compStep, htag] at hstep
    by_cases hy : q.y.val < H
    · have hbReach : CompSoundInv M B K H mask xorFn hash x τ goodU
          { q with tag := .walkY, rem := ⟨q.d.val + 1, by have := q.d.isLt; omega⟩, mCfg := M.start }
          (xorFn τ (mask ⟨q.u.val, hu⟩)) := by
        refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
        have huY := htagInv hu'' hgu; dsimp only
        refine ⟨huY.1, huY.2.1, huY.2.2, by omega, ?_⟩
        rw [Nat.sub_self]
        rw [show (⟨q.u.val, hu''⟩ : Fin K) = ⟨q.u.val, hu⟩ from rfl]
        exact ⟨0, Nat.zero_le _, ReachStep.refl _⟩
      rw [dite_eq_left hy, List.mem_cons, List.mem_singleton] at hstep
      rcases hstep with h1 | h2
      · cases h1; exact hbReach
      · simp only [hu, ↓reduceDIte] at h2
        by_cases hhash : (hash ⟨q.u.val, hu⟩ (M.start, xorFn τ (mask ⟨q.u.val, hu⟩))).val = q.y.val
        · rw [ite_eq_left hhash] at h2
          simp only [Prod.ext_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩; exact hAbortInv hu _
        · rw [ite_eq_right hhash] at h2; cases h2
          refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
          have huY := htagInv hu'' hgu; dsimp only
          refine ⟨le_of_lt huY.1, huY.2.1, fun ht => Bool.noConfusion ht, fun _ => ?_⟩
          have hfn : hash ⟨q.u.val, hu⟩ = hash ⟨q.u.val, hu''⟩ := by congr 1
          exact ⟨huY.1, huY.2.2, by rw [← hfn]; exact hhash, by simp⟩
    · rw [dite_eq_right hy, dite_eq_left hd, List.mem_singleton] at hstep; cases hstep
      refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
      have huY := htagInv hu'' hgu; dsimp only
      have hyH : q.y.val = H := by have := q.y.isLt; omega
      have hall_y := filter_lt_eq_self (reachableWithinFinset M x (xorFn τ (mask ⟨q.u.val, hu''⟩)) (q.d.val + 1))
        (fun w => (hash ⟨q.u.val, hu''⟩ w).val) (fun w => by have := (hash ⟨q.u.val, hu''⟩ w).isLt; omega)
      refine ⟨huY.1, ?_⟩
      have huY2 := huY.2.2
      rw [hyH, hall_y] at huY2
      exact huY2
  · rcases hinv with ⟨hu, hr, hd, hy⟩; simp only [compStep, htag] at hstep
    let hitNow : Bool :=
      if hu' : q.u.val < K then decide ((hash ⟨q.u.val, hu'⟩ (q.mCfg, σ)).val = q.y.val) else false
    have hstop : CompSoundInv M B K H mask xorFn hash x τ goodU
        { q with tag := .restoreY, flag := hitNow } σ := by
      refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
      have huW := htagInv hu' hgu; dsimp only
      refine ⟨huW.1, huW.2.1, huW.2.2.1, fun hf => ?_⟩
      simp only [hitNow, hu', ↓reduceDIte, decide_eq_true_eq] at hf
      exact ⟨(q.mCfg, σ), mem_reachableWithinFinset.mpr
        (reachWithin_mono (by omega) huW.2.2.2.2), hf⟩
    by_cases hrem : q.rem.val = 0
    · rw [dite_eq_left hrem, List.mem_singleton] at hstep; cases hstep; exact hstop
    · rw [dite_eq_right hrem, List.mem_cons, List.mem_map] at hstep
      rcases hstep with h1 | ⟨w, hw, h2⟩
      · cases h1; exact hstop
      · cases h2; refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
        have huW := htagInv hu' hgu; dsimp only
        have hrem_pos : 1 ≤ q.rem.val := Nat.pos_of_ne_zero hrem
        refine ⟨huW.1, huW.2.1, huW.2.2.1, by omega, ?_⟩
        rw [show q.d.val + 1 - (q.rem.val - 1) = (q.d.val + 1 - q.rem.val) + 1 by omega]
        exact reachWithin_step huW.2.2.2.2 hw
  · rcases hinv with ⟨hu, hr, hd, hy⟩; simp only [compStep, htag] at hstep
    by_cases hhalt : M.halted q.mCfg = true
    · rw [ite_eq_left hhalt] at hstep
      by_cases hflag : q.flag = true
      · rw [ite_eq_left hflag, dite_eq_left hy, List.mem_singleton] at hstep; cases hstep
        refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
        let u : Fin K := ⟨q.u.val, hu'⟩; have huR := htagInv hu' hgu
        obtain ⟨w₀, hw₀_mem, hw₀_hash⟩ := huR.2.2.2 hflag
        let τ' := xorFn τ (mask u)
        have hgp := hgoodDef u hgu
        have hsub_f :
            ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w => (hash u w).val < q.y.val + 1) ⊆
            insert w₀ ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
              (hash u w).val < q.y.val) := by
          intro w hw; simp only [Finset.mem_filter, Finset.mem_insert] at hw ⊢
          by_cases hwy : (hash u w).val = q.y.val
          · left; exact hgp.2 w (reachableWithinFinset_subset M x τ' (q.d.val + 1) hw.1)
              w₀ (reachableWithinFinset_subset M x τ' (q.d.val + 1) hw₀_mem)
              (Fin.ext (hwy.trans hw₀_hash.symm))
          · right; exact ⟨hw.1, by omega⟩
        have hle1 : ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
              (hash u w).val < q.y.val + 1).card ≤ q.nNext.val + 1 :=
          le_trans (Finset.card_le_card hsub_f)
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right huR.2.2.1 1))
        have hleB : ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w =>
              (hash u w).val < q.y.val + 1).card ≤ B :=
          le_trans (Finset.card_le_card (Finset.filter_subset _ _))
            (le_trans (Finset.card_le_card (reachableWithinFinset_subset M x τ' (q.d.val + 1))) hgp.1)
        exact ⟨huR.1, huR.2.1, by simpa using Nat.le_min.mpr ⟨hle1, hleB⟩⟩
      · rw [ite_eq_right hflag] at hstep
        simp only [dite_eq_left hu, List.mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨rfl, rfl⟩; exact hAbortInv hu _
    · rw [ite_eq_right hhalt, List.mem_map] at hstep
      obtain ⟨w, _, h2⟩ := hstep; cases h2; exact ⟨hcnt, fun ht => CompTag.noConfusion ht, htagInv⟩
  · rcases hinv with ⟨hu, rfl, hfinInv⟩; simp only [compStep, htag] at hstep
    by_cases hz : q.z.val < H
    · rw [dite_eq_left hz, List.mem_cons, List.mem_singleton] at hstep
      rcases hstep with h1 | h2
      · cases h1; refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
        have huZ := htagInv hu'' hgu; dsimp only
        refine ⟨huZ.1, huZ.2.1, fun hf => ?_, fun hf => ?_⟩
        · obtain ⟨hdB, hcf⟩ := huZ.2.2.1 hf
          exact ⟨hdB, le_trans hcf (Finset.card_le_card fun v hv => by
            simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, by omega, hv.2.2⟩)⟩
        · obtain ⟨hdB, hny, hst, hcf⟩ := huZ.2.2.2 hf
          exact ⟨hdB, hny, hst, le_trans hcf (Finset.card_le_card fun v hv => by
            simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, by omega, hv.2.2⟩)⟩
      · cases h2; refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
        have huZ := htagInv hu'' hgu; dsimp only
        exact ⟨huZ.1, huZ.2.1, by simp, ⟨0, Nat.zero_le _, ReachStep.refl _⟩, huZ.2.2.1, huZ.2.2.2⟩
    · rw [dite_eq_right hz] at hstep
      by_cases hfin : q.isFinal = true
      · rw [ite_eq_left hfin, dite_eq_left hu, List.mem_singleton] at hstep; cases hstep
        refine ⟨?_, fun ht => CompTag.noConfusion ht, trivial⟩
        by_cases hu_good : (⟨q.u.val, hu⟩ : Fin K) ∈ goodU
        · let u : Fin K := ⟨q.u.val, hu⟩; let τ' := xorFn τ (mask u)
          have huZ := htagInv hu hu_good
          obtain ⟨hdB, hcf⟩ := huZ.2.2.1 hfin
          have hgp := hgoodDef u hu_good
          have hstab := reachableWithinFinset_eq_of_card_le M x τ' hgp.1
          obtain ⟨qa, hqa_h, hqa_a, hqa_r⟩ := hAcc τ'
          have hqa_mem : (qa, τ') ∈ reachableWithinFinset M x τ' q.d.val := by
            rw [hdB, hstab, mem_reachableFinset]; exact hqa_r
          have hlt_card :
              ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
                (hash u v).val < q.z.val ∧ !(M.halted v.1 && M.accept v.1)).card <
              (reachableWithinFinset M x τ' q.d.val).card := by
            refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
            have hmem_f := hsub hqa_mem; simp [hqa_h, hqa_a] at hmem_f
          have hne_found : q.found.val ≠ q.nd.val := by
            have hnd_le := huZ.2.1
            dsimp only [u, τ'] at hlt_card
            omega
          dsimp only; simp only [hne_found, ↓reduceIte]
          have := compSound_step_goodBefore goodU q.u.val
          simpa using Nat.le_trans (Nat.add_le_add_left this _) (Nat.add_le_add_right hcnt 1)
        · have hnot_mem :
              (Finset.univ.filter fun v : Fin K => v.val < q.u.val + 1 ∧ v ∈ goodU) =
              Finset.univ.filter fun v : Fin K => v.val < q.u.val ∧ v ∈ goodU := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hlt, hg⟩ => ⟨?_, hg⟩, fun ⟨hlt, hg⟩ => ⟨by omega, hg⟩⟩
            by_contra hge
            have hveq : v.val = q.u.val := by omega
            have hv_eq : (⟨q.u.val, hu⟩ : Fin K) = v := Fin.ext hveq.symm
            exact hu_good (hv_eq ▸ hg)
          dsimp only; rw [hnot_mem]; split_ifs <;> simp <;> omega
      · have hff : q.isFinal = false := Bool.eq_false_iff.mpr hfin
        rw [ite_eq_right hfin] at hstep
        by_cases hfound : q.found.val = q.nd.val
        · rw [ite_eq_left hfound, dite_eq_left (hfinInv hff).2, List.mem_singleton] at hstep; cases hstep
          refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu'' hgu => ?_⟩
          let u : Fin K := ⟨q.u.val, hu''⟩; have huZ := htagInv hu'' hgu
          obtain ⟨hdB, hny, hst, hcf⟩ := huZ.2.2.2 hff
          let τ' := xorFn τ (mask u)
          let Pexcl := fun v : Clean × Cat =>
            (hash u v).val ≠ q.y.val ∧
            (M.step x v).all (fun w => decide ((hash u w).val ≠ q.y.val)) = true
          have hle_filt :
              (reachableWithinFinset M x τ' q.d.val).card ≤
              ((reachableWithinFinset M x τ' q.d.val).filter fun v => Pexcl v).card := by
            have hsub : ((reachableWithinFinset M x τ' q.d.val).filter fun v =>
                  (hash u v).val < q.z.val ∧ Pexcl v) ⊆
                (reachableWithinFinset M x τ' q.d.val).filter fun v => Pexcl v :=
              fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.2⟩
            have h1 := le_trans hcf (Finset.card_le_card hsub)
            have h2 := huZ.2.1; dsimp only [u, τ'] at h1 ⊢; omega
          have hall_excl : (reachableWithinFinset M x τ' q.d.val).filter (fun v => Pexcl v) =
              reachableWithinFinset M x τ' q.d.val :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle_filt
          have hno_y : ∀ w ∈ reachableWithinFinset M x τ' (q.d.val + 1), (hash u w).val ≠ q.y.val := by
            intro w hw; obtain ⟨k, hk, hstepw⟩ := mem_reachableWithinFinset.mp hw
            cases k with
            | zero => cases hstepw; exact hst
            | succ k =>
              cases hstepw with
              | @step _ _ v _ hkv hvw =>
                have hv_mem : v ∈ reachableWithinFinset M x τ' q.d.val :=
                  mem_reachableWithinFinset.mpr ⟨k, by omega, hkv⟩
                rw [← hall_excl] at hv_mem
                exact of_decide_eq_true ((List.all_eq_true.mp (Finset.mem_filter.mp hv_mem).2.2) w hvw)
          have hsame :
              ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w => (hash u w).val < q.y.val + 1) =
              ((reachableWithinFinset M x τ' (q.d.val + 1)).filter fun w => (hash u w).val < q.y.val) := by
            ext w; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hw, _⟩ => ⟨hw, by have := hno_y w hw; omega⟩, fun ⟨hw, _⟩ => ⟨hw, by omega⟩⟩
          dsimp only
          refine ⟨hdB, huZ.2.1, ?_⟩
          dsimp only [u, τ'] at hsame
          rw [hsame]
          exact hny
        · rw [ite_eq_right hfound] at hstep
          simp only [dite_eq_left hu, List.mem_singleton, Prod.ext_iff] at hstep
          rcases hstep with ⟨rfl, rfl⟩; exact hAbortInv hu _
  · rcases hinv with ⟨hu, hr, hfinInv, hz⟩; simp only [compStep, htag] at hstep
    let okNow : Bool :=
      if hu' : q.u.val < K then
        let hFn := hash ⟨q.u.val, hu'⟩
        let hzv := decide ((hFn (q.mCfg, σ)).val = q.z.val)
        if q.isFinal then hzv && !(M.halted q.mCfg && M.accept q.mCfg)
        else hzv && decide ((hFn (q.mCfg, σ)).val ≠ q.y.val) &&
          (M.step x (q.mCfg, σ)).all (fun w => decide ((hFn w).val ≠ q.y.val))
      else false
    have hstop : CompSoundInv M B K H mask xorFn hash x τ goodU
        { q with tag := .restoreZ, flag := okNow } σ := by
      refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
      let u : Fin K := ⟨q.u.val, hu'⟩; have huW := htagInv hu' hgu
      have hv_mem : (q.mCfg, σ) ∈ reachableWithinFinset M x (xorFn τ (mask u)) q.d.val :=
        mem_reachableWithinFinset.mpr (reachWithin_mono (by omega) huW.2.2.2.1)
      refine ⟨huW.1, huW.2.1, fun hft => ?_, fun hff => ?_⟩
      · obtain ⟨hdB, hcf⟩ := huW.2.2.2.2.1 hft
        refine ⟨hdB, hcf, fun hf => ?_⟩
        dsimp only [okNow] at hf
        rw [dite_eq_left hu', ite_eq_left hft] at hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact ⟨(q.mCfg, σ), hv_mem, hf.1, by simpa using hf.2⟩
      · obtain ⟨hdB, hny, hst, hcf⟩ := huW.2.2.2.2.2 hff
        refine ⟨hdB, hny, hst, hcf, fun hf => ?_⟩
        have hft_f : q.isFinal = false := hff
        dsimp only [okNow] at hf
        rw [dite_eq_left hu', ite_eq_right (by simp [hft_f])] at hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact ⟨(q.mCfg, σ), hv_mem, hf.1.1, hf.1.2, hf.2⟩
    by_cases hrem : q.rem.val = 0
    · rw [dite_eq_left hrem, List.mem_singleton] at hstep; cases hstep; exact hstop
    · rw [dite_eq_right hrem, List.mem_cons, List.mem_map] at hstep
      rcases hstep with h1 | ⟨w, hw, h2⟩
      · cases h1; exact hstop
      · cases h2; refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
        have huW := htagInv hu' hgu; dsimp only
        have hrem_pos : 1 ≤ q.rem.val := Nat.pos_of_ne_zero hrem
        refine ⟨huW.1, huW.2.1, by omega, ?_, huW.2.2.2.2.1, huW.2.2.2.2.2⟩
        rw [show q.d.val - (q.rem.val - 1) = (q.d.val - q.rem.val) + 1 by omega]
        exact reachWithin_step huW.2.2.2.1 hw
  · rcases hinv with ⟨hu, hr, hfinInv, hz⟩; simp only [compStep, htag] at hstep
    by_cases hhalt : M.halted q.mCfg = true
    · rw [ite_eq_left hhalt] at hstep
      by_cases hflag : q.flag = true
      · rw [ite_eq_left hflag, dite_eq_left hz, List.mem_singleton] at hstep; cases hstep
        refine ⟨hcnt, fun ht => CompTag.noConfusion ht, fun hu' hgu => ?_⟩
        let u : Fin K := ⟨q.u.val, hu'⟩; have huR := htagInv hu' hgu
        let τ' := xorFn τ (mask u)
        dsimp only
        refine ⟨huR.1, huR.2.1, fun hft => ?_, fun hff => ?_⟩
        · obtain ⟨hdB, hcf, hw⟩ := huR.2.2.1 hft
          obtain ⟨v, hv_mem, hv_hash, hv_na⟩ := hw hflag
          have hv_na' : (!(M.halted v.1 && M.accept v.1)) = true := by
            cases hm : M.halted v.1 <;> cases ha : M.accept v.1 <;> simp_all
          have hres := card_filter_lt_succ_min (reachableWithinFinset M x τ' q.d.val)
            (fun w => (hash u w).val) (fun w => (!(M.halted w.1 && M.accept w.1)) = true)
            B q.z.val q.found.val v hv_mem hv_hash hv_na' (by simpa [u, τ'] using hcf)
          refine ⟨hdB, ?_⟩
          simpa [Nat.lt_succ_iff, u, τ'] using hres
        · obtain ⟨hdB, hny, hst, hcf, hw⟩ := huR.2.2.2 hff
          obtain ⟨v, hv_mem, hv_hash, hv_ny, hv_all⟩ := hw hflag
          have hres := card_filter_lt_succ_min (reachableWithinFinset M x τ' q.d.val)
            (fun w => (hash u w).val)
            (fun w => (hash u w).val ≠ q.y.val ∧
              (M.step x w).all (fun w' => decide ((hash u w').val ≠ q.y.val)) = true)
            B q.z.val q.found.val v hv_mem hv_hash ⟨hv_ny, hv_all⟩ (by simpa [u, τ'] using hcf)
          refine ⟨hdB, hny, hst, ?_⟩
          simpa [Nat.lt_succ_iff, u, τ'] using hres
      · rw [ite_eq_right hflag] at hstep
        simp only [dite_eq_left hu, List.mem_singleton, Prod.ext_iff] at hstep
        rcases hstep with ⟨rfl, rfl⟩; exact hAbortInv hu _
    · rw [ite_eq_right hhalt, List.mem_map] at hstep
      obtain ⟨w, _, h2⟩ := hstep; cases h2; exact ⟨hcnt, fun ht => CompTag.noConfusion ht, htagInv⟩
  · simp [compStep, htag] at hstep

private theorem compSoundInv_of_reachStep [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat) (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (τ : Cat) (hres : RestoresOnHalt M x)
    (hAcc : ∀ τ' : Cat, ∃ qa : Clean,
      M.halted qa = true ∧ M.accept qa = true ∧ Reach M x (M.start, τ') (qa, τ'))
    (goodU : Finset (Fin K))
    (hgoodDef : ∀ u : Fin K, u ∈ goodU → GoodPair M x τ (mask u) xorFn (hash u) B) :
    ∀ {k : Nat} {a b : CompClean Clean B K H × Cat},
      CompInv M B K H mask xorFn x τ a →
      CompSoundInv M B K H mask xorFn hash x τ goodU a.1 a.2 →
      ReachStep (complementCatNDMachine M B K H mask xorFn hash) x k a b →
      CompInv M B K H mask xorFn x τ b ∧ CompSoundInv M B K H mask xorFn hash x τ goodU b.1 b.2 := by
  intro k a b hia hsa hk
  induction hk with
  | refl => exact ⟨hia, hsa⟩
  | step _ hs ih =>
    exact ⟨compStep_preserves_compInv M B K H mask xorFn hxorInv hash x τ hres (ih hia hsa).1 hs,
      compStep_preserves_compSoundInv M B K H mask xorFn hash x τ hAcc hgoodDef
        (ih hia hsa).1 (ih hia hsa).2 hs⟩

open Classical in
private theorem comp_sound_of_true [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp)
    (hres : RestoresOnHalt M x)
    (hAcc : ∀ τ' : Cat, ∃ qa : Clean,
      M.halted qa = true ∧ M.accept qa = true ∧ Reach M x (M.start, τ') (qa, τ'))
    (τ : Cat)
    (hmaj : K < 2 * (Finset.univ.filter fun u : Fin K =>
      GoodPair M x τ (mask u) xorFn (hash u) B).card) :
    ∀ (qd : CompClean Clean B K H) (τ' : Cat),
      (complementCatNDMachine M B K H mask xorFn hash).halted qd = true →
      Reach (complementCatNDMachine M B K H mask xorFn hash) x
        ((complementCatNDMachine M B K H mask xorFn hash).start, τ) (qd, τ') →
      (complementCatNDMachine M B K H mask xorFn hash).accept qd = false := by
  classical
  let C := complementCatNDMachine M B K H mask xorFn hash
  let goodU := Finset.univ.filter fun u : Fin K => GoodPair M x τ (mask u) xorFn (hash u) B
  intro qd τ' hqd ⟨k, hk⟩
  have hvs := (compSoundInv_of_reachStep M B K H mask xorFn hxorInv hash x τ hres hAcc goodU
    (fun u hu => (Finset.mem_filter.mp hu).2)
    (by simp [complementCatNDMachine, CompInv])
    ⟨by simp [complementCatNDMachine], fun ht => CompTag.noConfusion ht,
      by simp [complementCatNDMachine]⟩
    hk).2
  have htag : qd.tag = .done := by simpa [C, complementCatNDMachine] using hqd
  cases hfl : qd.flag
  · simp [complementCatNDMachine, htag, hfl]
  · exfalso
    obtain ⟨huK, hlt⟩ := hvs.2.1 htag hfl
    have hcnt := hvs.1
    have hmaj' : K < 2 * goodU.card := hmaj
    have heq_good : (Finset.univ.filter fun u : Fin K => u.val < qd.u.val ∧ u ∈ goodU) = goodU := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro _; rw [huK]; exact u.isLt
    rw [heq_good, huK] at hcnt
    change K < 2 * goodU.card at hmaj'
    have hcnt' : qd.accCount.val + goodU.card ≤ K := hcnt
    omega

open Classical in
/-- **Hashed Immerman–Szelepcsényi Complement Theorem (`BKLS '16`):**
Given `(B, K, H, mask, xorFn, hash)` where `xorFn` is self-inverse and for every initial
catalytic tape `τ` strictly more than half of the `K` seeds `(mask u, hash u)` satisfy
`GoodPair`, `complementCatNDMachine` decides `!target` on `x` while restoring `τ` on every
halting branch and preserving `CanReachHalt`. -/
theorem bkls16_hashed_immerman_szelepcsenyi [Fintype Clean] [Fintype Cat]
    (M : CatNDMachine Clean Cat Inp) (B K H : Nat)
    (mask : Fin K → Cat) (xorFn : Cat → Cat → Cat)
    (hxorInv : ∀ a b : Cat, xorFn (xorFn a b) b = a)
    (hash : Fin K → Clean × Cat → Fin H) (x : Inp) (target : Bool)
    (hdec : DecidesOn M x target)
    (hmaj : ∀ τ : Cat, K < 2 * (Finset.univ.filter fun u : Fin K =>
      GoodPair M x τ (mask u) xorFn (hash u) B).card) :
    DecidesOn (complementCatNDMachine M B K H mask xorFn hash) x (!target) := by
  rcases hdec with ⟨hres, hhalt, hT, hF⟩
  refine ⟨complement_restoresOnHalt M B K H mask xorFn hxorInv hash x hres,
    complement_canReachHalt M B K H mask xorFn hxorInv hash x hres hhalt, ?_, ?_⟩
  · intro hnt τ
    have htf : target = false := by cases target <;> simp at hnt ⊢
    exact comp_complete_of_false M B K H mask xorFn hxorInv hash x hres hhalt (hF htf) τ (hmaj τ)
  · intro hnf τ qd τ' hqd hr
    have htt : target = true := by cases target <;> simp at hnf ⊢
    exact comp_sound_of_true M B K H mask xorFn hxorInv hash x hres (hT htt) τ (hmaj τ) qd τ' hqd hr

private noncomputable def cleanEnc [Fintype Clean] {s' : Nat} (hcard : Fintype.card Clean ≤ 2 ^ s')
    (q : Clean) : Fin (2 ^ s') :=
  ⟨(Fintype.equivFin Clean q).val, Nat.lt_of_lt_of_le (Fintype.equivFin Clean q).isLt hcard⟩

private noncomputable def cleanDec [Fintype Clean] {s' : Nat} (b : Fin (2 ^ s')) : Option Clean :=
  if h : b.val < Fintype.card Clean then some ((Fintype.equivFin Clean).symm ⟨b.val, h⟩) else none

private theorem cleanDec_cleanEnc [Fintype Clean] {s' : Nat} (hcard : Fintype.card Clean ≤ 2 ^ s')
    (q : Clean) : cleanDec (cleanEnc hcard q) = some q := by
  have hlt : (cleanEnc hcard q).val < Fintype.card Clean := (Fintype.equivFin Clean q).isLt
  simp only [cleanDec, dite_eq_left hlt]; congr 1
  apply (Fintype.equivFin Clean).injective; apply Fin.ext
  simp [cleanEnc]

/-- Transport a `CatNDMachine Clean` into a `BitCatNDMachine s' c` along an injection derived
from `Fintype.card Clean ≤ 2 ^ s'`. -/
noncomputable def embedCatNDMachine [Fintype Clean] {c s' : Nat} {Inp : Type}
    (hcard : Fintype.card Clean ≤ 2 ^ s') (M : CatNDMachine Clean (Fin c → Bool) Inp) :
    BitCatNDMachine s' c Inp :=
  { step := fun x w =>
      match cleanDec w.1 with
      | some q => (M.step x (q, w.2)).map fun p => (cleanEnc hcard p.1, p.2)
      | none => []
    start := cleanEnc hcard M.start
    halted := fun b => match cleanDec b with | some q => M.halted q | none => true
    accept := fun b => match cleanDec b with | some q => M.accept q | none => false }

private theorem embedCatNDMachine_reach_iff [Fintype Clean]
    {c s' : Nat} {Inp : Type} (hcard : Fintype.card Clean ≤ 2 ^ s')
    (M : CatNDMachine Clean (Fin c → Bool) Inp) (x : Inp) :
    ∀ (k : Nat) (q₀ : Clean) (σ₀ : Fin c → Bool) (w : Fin (2 ^ s') × (Fin c → Bool)),
      ReachStep (embedCatNDMachine hcard M) x k (cleanEnc hcard q₀, σ₀) w ↔
      ∃ q : Clean, w.1 = cleanEnc hcard q ∧ ReachStep M x k (q₀, σ₀) (q, w.2) := by
  intro k
  induction k with
  | zero =>
    intro q₀ σ₀ w; constructor
    · intro h; cases h; exact ⟨q₀, rfl, ReachStep.refl _⟩
    · rintro ⟨q, hw1, h⟩; cases h
      have hweq : w = (cleanEnc hcard q₀, w.2) := Prod.ext hw1 rfl
      rw [hweq]; exact ReachStep.refl _
  | succ k ih =>
    intro q₀ σ₀ w; constructor
    · intro h
      cases h with
      | @step _ _ v _ hkv hvw =>
        obtain ⟨qv, hv1, hrv⟩ := (ih q₀ σ₀ v).mp hkv
        have hv_eq : cleanDec v.1 = some qv := by rw [hv1]; exact cleanDec_cleanEnc hcard qv
        have hstep_v : w ∈ (M.step x (qv, v.2)).map fun p => (cleanEnc hcard p.1, p.2) := by
          simpa [embedCatNDMachine, hv_eq] using hvw
        rcases List.mem_map.mp hstep_v with ⟨p, hp, rfl⟩
        exact ⟨p.1, rfl, ReachStep.step hrv hp⟩
    · rintro ⟨q, hw1, h⟩
      cases h with
      | @step _ _ v _ hkv hvw =>
        have hvk := (ih q₀ σ₀ (cleanEnc hcard v.1, v.2)).mpr ⟨v.1, rfl, hkv⟩
        have hstep_v : w ∈ (embedCatNDMachine hcard M).step x (cleanEnc hcard v.1, v.2) := by
          have hweq : w = (cleanEnc hcard q, w.2) := Prod.ext hw1 rfl
          rw [hweq]
          simp only [embedCatNDMachine, cleanDec_cleanEnc hcard v.1, List.mem_map]
          exact ⟨(q, w.2), hvw, rfl⟩
        exact ReachStep.step hvk hstep_v

private theorem embedCatNDMachine_decidesOn [Fintype Clean]
    {c s' : Nat} {Inp : Type} (hcard : Fintype.card Clean ≤ 2 ^ s')
    (M : CatNDMachine Clean (Fin c → Bool) Inp) (x : Inp) (target : Bool)
    (hdec : DecidesOn M x target) :
    DecidesOn (embedCatNDMachine hcard M) x target := by
  let M' := embedCatNDMachine hcard M
  have hhalted_enc : ∀ q : Clean, M'.halted (cleanEnc hcard q) = M.halted q := fun q => by
    simp [M', embedCatNDMachine, cleanDec_cleanEnc hcard q]
  have haccept_enc : ∀ q : Clean, M'.accept (cleanEnc hcard q) = M.accept q := fun q => by
    simp [M', embedCatNDMachine, cleanDec_cleanEnc hcard q]
  rcases hdec with ⟨hres, hhalt, hT, hF⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ q' τ' hq' ⟨k, hk⟩
    obtain ⟨q, rfl, hstep⟩ := (embedCatNDMachine_reach_iff hcard M x k M.start τ (q', τ')).mp hk
    rw [hhalted_enc] at hq'; exact hres τ q τ' hq' ⟨k, hstep⟩
  · intro τ u ⟨k, hk⟩
    obtain ⟨qu, hu1, hstep⟩ := (embedCatNDMachine_reach_iff hcard M x k M.start τ u).mp hk
    obtain ⟨qh, τ', hqh, ⟨k2, hk2⟩⟩ := hhalt τ (qu, u.2) ⟨k, hstep⟩
    have hstep' := (embedCatNDMachine_reach_iff hcard M x k2 qu u.2 (cleanEnc hcard qh, τ')).mpr
      ⟨qh, rfl, hk2⟩
    have hueq : u = (cleanEnc hcard qu, u.2) := Prod.ext hu1 rfl
    refine ⟨cleanEnc hcard qh, τ', by rw [hhalted_enc]; exact hqh, k2, ?_⟩
    rwa [← hueq] at hstep'
  · intro ht τ
    obtain ⟨q, hq, hacc, ⟨k, hk⟩⟩ := hT ht τ
    exact ⟨cleanEnc hcard q, by rw [hhalted_enc]; exact hq, by rw [haccept_enc]; exact hacc, k,
      (embedCatNDMachine_reach_iff hcard M x k M.start τ (cleanEnc hcard q, τ)).mpr ⟨q, rfl, hk⟩⟩
  · intro hf τ q' τ' hq' ⟨k, hk⟩
    obtain ⟨q, rfl, hstep⟩ := (embedCatNDMachine_reach_iff hcard M x k M.start τ (q', τ')).mp hk
    rw [hhalted_enc] at hq'; rw [haccept_enc]; exact hF hf τ q τ' hq' ⟨k, hstep⟩

open Classical in
/-- **Conditional PRG Good-Pair Hitting-Set Hypothesis (`BKLS '16`):**
For every polynomial-bounded nondeterministic catalytic machine `M : BitCatNDMachine s c Word`,
there exists a polynomial seed-family bound `(mask, hash)` of size `K ≤ (n + 2) ^ K_prg` such
that for every length-`n` input `x` and initial tape `τ`, strictly more than half of seeds
are `GoodPair`s whenever `M` satisfies `RestoresOnHalt` and `CanReachHalt` on `x`. -/
def GoodPairPRGHypothesis : Prop :=
  ∀ K_M : Nat, ∃ K_prg : Nat, ∀ (n s c : Nat) (M : BitCatNDMachine s c Word),
    s ≤ K_M * Nat.clog 2 (n + 2) → c ≤ (n + 2) ^ K_M →
    ∃ (B K H : Nat) (mask : Fin K → Fin c → Bool)
      (hash : Fin K → Fin (2 ^ s) × (Fin c → Bool) → Fin H),
      B ≤ (n + 2) ^ K_prg ∧ K ≤ (n + 2) ^ K_prg ∧ H ≤ (n + 2) ^ K_prg ∧
      ∀ x : Word, x.length = n →
        RestoresOnHalt M x → CanReachHalt M x →
        ∀ τ : Fin c → Bool,
          K < 2 * (Finset.univ.filter fun u : Fin K =>
            GoodPair M x τ (mask u) xorCat (hash u) B).card

private theorem bkls16_conditional_cnl_compl (hPRG : GoodPairPRGHypothesis)
    {L : Lang} (hL : InCNL L) : InCNL (fun x => ¬ L x) := by
  classical
  obtain ⟨K_M, hM⟩ := hL
  obtain ⟨K_prg, hP⟩ := hPRG K_M
  let K_out := 9 * K_prg + 2 * K_M + 20
  refine ⟨K_out, fun n => ?_⟩
  obtain ⟨s, c, M, hs, hc, hMx⟩ := hM n
  obtain ⟨B, K, H, mask, hash, hB, hK, hH, hGood⟩ := hP n s c M hs hc
  let C := complementCatNDMachine M B K H mask xorCat hash
  let N := Fintype.card (CompClean (Fin (2 ^ s)) B K H)
  let s' := Nat.clog 2 N
  let n2 := n + 2
  have hn2 : 2 ≤ n2 := by omega
  have h1_pow : ∀ k : Nat, 1 ≤ n2 ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have h_add1 : ∀ X, X ≤ n2 ^ K_prg → X + 1 ≤ n2 ^ (K_prg + 1) := fun X hX => by
    calc X + 1 ≤ n2 ^ K_prg + n2 ^ K_prg := Nat.add_le_add hX (h1_pow K_prg)
      _ = 2 * n2 ^ K_prg := by ring
      _ ≤ n2 * n2 ^ K_prg := Nat.mul_le_mul_right _ hn2
      _ = n2 ^ (K_prg + 1) := by rw [pow_succ']
  have hK1 := h_add1 K hK
  have hH1 := h_add1 H hH
  have hB2 : B + 2 ≤ n2 ^ (K_prg + 2) := by
    calc B + 2 ≤ n2 ^ K_prg + 2 * n2 ^ K_prg := Nat.add_le_add hB (by have := h1_pow K_prg; omega)
      _ = 3 * n2 ^ K_prg := by ring
      _ ≤ n2 ^ 2 * n2 ^ K_prg :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = n2 ^ (K_prg + 2) := by rw [add_comm K_prg 2, pow_add]
  have hB1 : B + 1 ≤ n2 ^ (K_prg + 2) := le_trans (by omega) hB2
  have h40 : 40 ≤ n2 ^ 6 := by have : 2 ^ 6 ≤ n2 ^ 6 := Nat.pow_le_pow_left hn2 6; omega
  have h2s : 2 ^ s ≤ n2 ^ (2 * K_M) := by
    have hlog := two_pow_clog_le_two_mul (m := n2) (by omega)
    have h2n : 2 * n2 ≤ n2 ^ 2 := by nlinarith
    calc 2 ^ s ≤ 2 ^ (K_M * Nat.clog 2 n2) := Nat.pow_le_pow_right (by omega) hs
      _ = (2 ^ Nat.clog 2 n2) ^ K_M := by rw [mul_comm, pow_mul]
      _ ≤ (n2 ^ 2) ^ K_M := Nat.pow_le_pow_left (le_trans hlog h2n) K_M
      _ = n2 ^ (2 * K_M) := by rw [← pow_mul, mul_comm]
  have hN_le : N ≤ n2 ^ K_out := by
    have hcard := card_compClean (Clean := Fin (2 ^ s)) B K H
    have hcs : Fintype.card (Fin (2 ^ s)) = 2 ^ s := Fintype.card_fin _
    rw [hcs] at hcard
    have hN_eq : N = 40 * (K + 1) ^ 2 * (B + 1) ^ 4 * (H + 1) ^ 2 * (B + 2) * 2 ^ s := by
      dsimp [N]; rw [hcard]; ring
    rw [hN_eq]
    calc 40 * (K + 1) ^ 2 * (B + 1) ^ 4 * (H + 1) ^ 2 * (B + 2) * 2 ^ s
        ≤ n2 ^ 6 * (n2 ^ (K_prg + 1)) ^ 2 * (n2 ^ (K_prg + 2)) ^ 4 *
            (n2 ^ (K_prg + 1)) ^ 2 * n2 ^ (K_prg + 2) * n2 ^ (2 * K_M) := by gcongr
      _ = n2 ^ K_out := by simp only [← pow_mul, ← pow_add, K_out]; congr 1; ring
  have hs'_bound : s' ≤ K_out * Nat.clog 2 n2 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    calc N ≤ n2 ^ K_out := hN_le
      _ ≤ (2 ^ Nat.clog 2 n2) ^ K_out := Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) n2) K_out
      _ = 2 ^ (K_out * Nat.clog 2 n2) := by rw [← pow_mul, mul_comm]
  have hc'_bound : c ≤ n2 ^ K_out := le_trans hc (Nat.pow_le_pow_right (by omega) (by omega))
  have hN_pow : N ≤ 2 ^ s' := Nat.le_pow_clog (by omega) N
  let M' := embedCatNDMachine hN_pow C
  refine ⟨s', c, M', hs'_bound, hc'_bound, fun x hx => ?_⟩
  obtain ⟨hres, hhalt, hpos, hneg⟩ := hMx x hx
  have hdec_emb : DecidesOn M' x (!decide (L x)) := by
    refine embedCatNDMachine_decidesOn hN_pow C x (!decide (L x)) ?_
    refine bkls16_hashed_immerman_szelepcsenyi M B K H mask xorCat xorCat_xorCat hash x
      (decide (L x)) ?_ (hGood x hx hres hhalt)
    refine ⟨hres, hhalt, fun ht => hpos (of_decide_eq_true ht), fun hf => hneg (by simpa using hf)⟩
  rcases hdec_emb with ⟨hres', hhalt', hpos', hneg'⟩
  refine ⟨hres', hhalt', fun hnl τ => hpos' (by simp [hnl]) τ, fun hnnl τ q τ' hq hr => ?_⟩
  exact hneg' (by simp [Classical.byContradiction hnnl]) τ q τ' hq hr

/-- **Conditional `CNL = co-CNL` Theorem (`BKLS '16`):**
Under `GoodPairPRGHypothesis` (a polynomial-seed hitting-set generator for `GoodPair`), the
catalytic nondeterministic logspace class `CNL` is closed under complementation. -/
theorem bkls16_conditional_cnl_eq_cocnl (hPRG : GoodPairPRGHypothesis) (L : Lang) :
    InCNL L ↔ InCNL (fun x => ¬ L x) := by
  constructor
  · exact bkls16_conditional_cnl_compl hPRG
  · intro hnot
    have hnn := bkls16_conditional_cnl_compl hPRG hnot
    obtain ⟨K, hK⟩ := hnn
    refine ⟨K, fun n => ?_⟩
    obtain ⟨s, c, M, hs, hc, hMx⟩ := hK n
    refine ⟨s, c, M, hs, hc, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hMx x hx
    exact ⟨h1, h2, fun hlx => h3 (not_not.mpr hlx), fun hnlx => h4 (by simpa using hnlx)⟩

end ConditionalCoCNL

end PNP.BKLS16CatalyticNondetAndHierarchyCore

