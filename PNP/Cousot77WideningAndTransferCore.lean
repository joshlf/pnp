/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cousot77GaloisLatticeCore
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Widening & Narrowing Operators and Sound Convergence (Cousot & Cousot 1977)

This module formalizes the infinite-height convergence machinery of Cousot and Cousot (POPL '77,
`doi:10.1145/512950.512973`):

1. **Widening Operators (`Widening A`):**
   - A binary operator `∇ : A → A → A` that upper-bounds both operands (`x ≤ x ∇ y`,
     `y ≤ x ∇ y`) and enforces ultimate stabilization of every widened chain
     `w 0 = y 0`, `w (n + 1) = w n ∇ y (n + 1)`.
   - General potential-function stabilization criterion (`widenChain_stabilizes_of_potential`),
     finite-height join widening (`joinWidening`), pointwise lifting to finite variable maps
     (`piWidening`), and delayed widening (`delayedWidenIter`).
2. **Narrowing Operators (`Narrowing A`):**
   - A binary operator `Δ : A → A → A` bounded between `y` and `x` whenever `y ≤ x`
     (`y ≤ x Δ y ≤ x`), enforcing ultimate stabilization of every descending narrowed chain.
   - Potential-function stabilization criterion (`narrowChain_stabilizes_of_potential`),
     finite-DCC meet narrowing (`meetNarrowing`), and pointwise lifting (`piNarrowing`).
3. **Flagship Theorem 2 (Widening Sound Post-Fixpoint Convergence & Narrowing Refinement):**
   - `cousot77_widening_sound_termination`: starting from `⊥`, the widened Kleene iteration
     `w_{n+1} = w_n ∇ Fa(w_n)` stabilizes in finitely many steps at a sound abstract
     post-fixpoint `w*` (`Fa w* ≤ w*`), yielding `Fa.lfp ≤ w*`, `α F.lfp ≤ w*`, and
     `F.lfp ≤ γ w*` even on infinite-height complete lattices.
   - `cousot77_narrowing_sound_refinement`: starting from any sound post-fixpoint `w*`
     (in particular the widening limit), the narrowing iteration `u_{k+1} = u_k Δ Fa(u_k)`
     monotonically improves precision (`u_{k+1} ≤ u_k ≤ w*`), preserves post-fixpoint
     soundness at every step (`F.lfp ≤ γ (u k)`), and stabilizes in finitely many steps.
   - `cousot77_widen_then_narrow_sound`: combined two-phase ascending/descending convergence.
   - Computable fuel-bounded widening and narrowing drivers (`computeWidenFuel`,
     `computeNarrowFuel`) with soundness guarantees.

## References

- P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
  analysis of programs by construction or approximation of fixpoints*, POPL '77, pp. 238–252,
  1977, `doi:10.1145/512950.512973`.
- P. Cousot and R. Cousot, *Comparing the Galois connection and widening/narrowing approaches
  to abstract interpretation*, PLILP '92, LNCS 631, pp. 269–295, 1992.
-/

namespace PNP.Cousot77WideningAndTransferCore

open PNP.Cousot77GaloisLatticeCore

section WideningDefinitions

variable {A : Type*}

/-- The widened ascending chain generated from a sequence `y : ℕ → A` by a binary operator
`op : A → A → A`: `w 0 = y 0`, `w (n + 1) = op (w n) (y (n + 1))`. -/
def widenChain (op : A → A → A) (y : ℕ → A) : ℕ → A
  | 0 => y 0
  | n + 1 => op (widenChain op y n) (y (n + 1))

/-- Base equation of `widenChain`. -/
@[simp]
theorem widenChain_zero (op : A → A → A) (y : ℕ → A) :
    widenChain op y 0 = y 0 := rfl

/-- Step equation of `widenChain`. -/
@[simp]
theorem widenChain_succ (op : A → A → A) (y : ℕ → A) (n : ℕ) :
    widenChain op y (n + 1) = op (widenChain op y n) (y (n + 1)) := rfl

/-- A **widening operator** `∇` on a partial order `A` (Cousot & Cousot 1977):
an upper-bound operator (`x ≤ x ∇ y` and `y ≤ x ∇ y`) whose widened chains are eventually
stationary for every input sequence `y : ℕ → A`. -/
structure Widening (A : Type*) [PartialOrder A] where
  -- Binary widening operation `x ∇ y`.
  widen : A → A → A
  -- Upper bound on the left operand: `x ≤ x ∇ y`.
  le_left : ∀ x y : A, x ≤ widen x y
  -- Upper bound on the right operand: `y ≤ x ∇ y`.
  le_right : ∀ x y : A, y ≤ widen x y
  -- Chain stabilization: every widened chain eventually becomes permanently constant.
  chain_stabilizes :
    ∀ y : ℕ → A, ∃ N : ℕ, ∀ n ≥ N, widenChain widen y n = widenChain widen y N

/-- Potential-function criterion for widening chain stabilization: if `pot : A → ℕ` strictly
decreases whenever `op x y ≠ x`, then every `widenChain op y` is eventually stationary. -/
theorem widenChain_stabilizes_of_potential {op : A → A → A} (pot : A → ℕ)
    (hdec : ∀ x y : A, op x y ≠ x → pot (op x y) < pot x) (y : ℕ → A) :
    ∃ N : ℕ, ∀ n ≥ N, widenChain op y n = widenChain op y N := by
  classical
  have hEx : ∃ m : ℕ, ∃ n : ℕ, pot (widenChain op y n) = m :=
    ⟨pot (widenChain op y 0), 0, rfl⟩
  let m := Nat.find hEx
  have hm : ∃ n : ℕ, pot (widenChain op y n) = m := Nat.find_spec hEx
  rcases hm with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc]
      have hstep : widenChain op y (N + k + 1) = widenChain op y (N + k) := by
        by_contra hne
        have hlt : pot (widenChain op y (N + k + 1)) < pot (widenChain op y (N + k)) :=
          hdec _ _ hne
        rw [ih, hN] at hlt
        exact Nat.find_min hEx hlt ⟨N + k + 1, rfl⟩
      rw [hstep, ih]

/-- Widened Kleene iteration starting from `⊥`:
`w 0 = ⊥`, `w (n + 1) = W.widen (w n) (Fa (w n))`. -/
def widenIter [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) : ℕ → A
  | 0 => ⊥
  | n + 1 => W.widen (widenIter W Fa n) (Fa (widenIter W Fa n))

/-- Base equation of widened Kleene iteration. -/
@[simp]
theorem widenIter_zero [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) :
    widenIter W Fa 0 = ⊥ := rfl

/-- Step equation of widened Kleene iteration. -/
@[simp]
theorem widenIter_succ [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) (n : ℕ) :
    widenIter W Fa (n + 1) = W.widen (widenIter W Fa n) (Fa (widenIter W Fa n)) := rfl

/-- Each widened iterate is bounded above by the next widened iterate. -/
theorem widenIter_le_succ [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) (n : ℕ) :
    widenIter W Fa n ≤ widenIter W Fa (n + 1) :=
  W.le_left _ _

/-- Widened Kleene iterates form a monotone ascending sequence in `A`. -/
theorem widenIter_mono [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) :
    Monotone (widenIter W Fa) :=
  monotone_nat_of_le_succ (widenIter_le_succ W Fa)

/-- Widened Kleene iteration is an instance of `widenChain` on the induced sequence
`0 ↦ ⊥`, `k + 1 ↦ Fa (widenIter W Fa k)`. -/
theorem widenIter_eq_widenChain [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) :
    ∀ n : ℕ, widenIter W Fa n =
      widenChain W.widen (fun k => match k with | 0 => ⊥ | j + 1 => Fa (widenIter W Fa j)) n
  | 0 => rfl
  | n + 1 => by
      simp only [widenIter_succ, widenChain_succ]
      rw [widenIter_eq_widenChain W Fa n]

/-- Once widened Kleene iteration repeats (`w (N + 1) = w N`), it remains permanently constant
and `w N` is a post-fixpoint (`Fa (w N) ≤ w N`). -/
theorem widenIter_stationary_and_postfixpoint [PartialOrder A] [OrderBot A]
    (W : Widening A) (Fa : A → A) {N : ℕ}
    (heq : widenIter W Fa (N + 1) = widenIter W Fa N) :
    (∀ n ≥ N, widenIter W Fa n = widenIter W Fa N) ∧
      Fa (widenIter W Fa N) ≤ widenIter W Fa N := by
  have hconst : ∀ n ≥ N, widenIter W Fa n = widenIter W Fa N := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
        rw [← Nat.add_assoc, widenIter_succ, ih]
        exact heq
  refine ⟨hconst, ?_⟩
  calc
    Fa (widenIter W Fa N) ≤ W.widen (widenIter W Fa N) (Fa (widenIter W Fa N)) := W.le_right _ _
    _ = widenIter W Fa (N + 1) := rfl
    _ = widenIter W Fa N := heq

/-- Widened Kleene iteration always terminates in finitely many steps for any `Fa : A → A`. -/
theorem widenIter_stabilizes [PartialOrder A] [OrderBot A] (W : Widening A) (Fa : A → A) :
    ∃ N : ℕ, (∀ n ≥ N, widenIter W Fa n = widenIter W Fa N) ∧
      Fa (widenIter W Fa N) ≤ widenIter W Fa N := by
  let y : ℕ → A := fun k => match k with | 0 => ⊥ | j + 1 => Fa (widenIter W Fa j)
  rcases W.chain_stabilizes y with ⟨N, hN⟩
  have hstep : widenIter W Fa (N + 1) = widenIter W Fa N := by
    rw [widenIter_eq_widenChain, widenIter_eq_widenChain]
    exact hN (N + 1) (Nat.le_succ N)
  exact ⟨N, widenIter_stationary_and_postfixpoint W Fa hstep⟩

/-- When `W.widen` decreases a `ℕ`-valued potential `pot` on every strict step, widened Kleene
iteration from `⊥` terminates in at most `pot ⊥` steps. -/
theorem widenIter_stabilizes_within_potential [PartialOrder A] [OrderBot A]
    (W : Widening A) (Fa : A → A) (pot : A → ℕ)
    (hdec : ∀ x y : A, W.widen x y ≠ x → pot (W.widen x y) < pot x) :
    ∃ N ≤ pot ⊥, (∀ n ≥ N, widenIter W Fa n = widenIter W Fa N) ∧
      Fa (widenIter W Fa N) ≤ widenIter W Fa N := by
  by_contra hno
  push Not at hno
  have hne_all : ∀ k ≤ pot ⊥, widenIter W Fa (k + 1) ≠ widenIter W Fa k := by
    intro k hk heq
    have hsp := widenIter_stationary_and_postfixpoint W Fa heq
    have hcontra := hno k hk hsp.1
    exact hcontra hsp.2
  have hdrop : ∀ k ≤ pot ⊥ + 1, pot (widenIter W Fa k) + k ≤ pot ⊥ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hk' : k ≤ pot ⊥ := Nat.le_of_succ_le_succ hk
        have hprev : pot (widenIter W Fa k) + k ≤ pot ⊥ := ih (Nat.le_succ_of_le hk')
        have hlt : pot (widenIter W Fa (k + 1)) < pot (widenIter W Fa k) :=
          hdec _ _ (hne_all k hk')
        omega
  have hfinal := hdrop (pot ⊥ + 1) le_rfl
  omega

/-- **Join Widening on Finite-Height Lattices:**
On any complete lattice `A` of finite ascending chain height `H`, the exact join `x ⊔ y` is a
valid widening operator. -/
def joinWidening [CompleteLattice A] {H : ℕ} (hH : HasFiniteHeight A H) : Widening A where
  widen x y := x ⊔ y
  le_left _ _ := le_sup_left
  le_right _ _ := le_sup_right
  chain_stabilizes y := by
    have hmono : Monotone (widenChain (· ⊔ ·) y) :=
      monotone_nat_of_le_succ (fun n => le_sup_left)
    exact monotone_eventually_stationary_of_finiteHeight hH hmono

/-- **Pointwise Product Widening:**
Any widening operator `W` on `A` lifts pointwise to `V → A` whenever `V` is finite. -/
def piWidening {V : Type*} [Fintype V] [PartialOrder A] (W : Widening A) : Widening (V → A) where
  widen f g v := W.widen (f v) (g v)
  le_left _ _ _ := W.le_left _ _
  le_right _ _ _ := W.le_right _ _
  chain_stabilizes y := by
    classical
    have hcoord : ∀ v : V, ∀ n : ℕ,
        widenChain (fun f g w => W.widen (f w) (g w)) y n v =
          widenChain W.widen (fun k => y k v) n := by
      intro v n
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [widenChain_succ]
          rw [ih]
    have hex : ∀ v : V, ∃ Nv : ℕ, ∀ n ≥ Nv,
        widenChain W.widen (fun k => y k v) n = widenChain W.widen (fun k => y k v) Nv :=
      fun v => W.chain_stabilizes (fun k => y k v)
    choose Nv hNv using hex
    let N : ℕ := Finset.univ.sup Nv
    refine ⟨N, ?_⟩
    intro n hn
    funext v
    have hvN : Nv v ≤ N := Finset.le_sup (f := Nv) (Finset.mem_univ v)
    rw [hcoord v n, hcoord v N, hNv v n (hvN.trans hn), hNv v N hvN]

end WideningDefinitions

section NarrowingDefinitions

variable {A : Type*}

/-- The narrowed descending chain generated from an initial element `x₀ : A` and a sequence
`y : ℕ → A` by `op : A → A → A`: `u 0 = x₀`, `u (n + 1) = op (u n) (y (n + 1))`. -/
def narrowChain (op : A → A → A) (x₀ : A) (y : ℕ → A) : ℕ → A
  | 0 => x₀
  | n + 1 => op (narrowChain op x₀ y n) (y (n + 1))

/-- Base equation of `narrowChain`. -/
@[simp]
theorem narrowChain_zero (op : A → A → A) (x₀ : A) (y : ℕ → A) :
    narrowChain op x₀ y 0 = x₀ := rfl

/-- Step equation of `narrowChain`. -/
@[simp]
theorem narrowChain_succ (op : A → A → A) (x₀ : A) (y : ℕ → A) (n : ℕ) :
    narrowChain op x₀ y (n + 1) = op (narrowChain op x₀ y n) (y (n + 1)) := rfl

/-- A **narrowing operator** `Δ` on a partial order `A` (Cousot & Cousot 1977):
whenever `y ≤ x`, `x Δ y` lies between `y` and `x` (`y ≤ x Δ y ≤ x`), and every descending
narrowed chain is eventually stationary. -/
structure Narrowing (A : Type*) [PartialOrder A] where
  -- Binary narrowing operation `x Δ y`.
  narrow : A → A → A
  -- Soundness lower bound: `y ≤ x → y ≤ x Δ y`.
  le_narrow : ∀ {x y : A}, y ≤ x → y ≤ narrow x y
  -- Precision upper bound: `y ≤ x → x Δ y ≤ x`.
  narrow_le : ∀ {x y : A}, y ≤ x → narrow x y ≤ x
  -- Descending chain stabilization: every narrowed chain driven by below-iterates
  -- eventually becomes permanently constant.
  chain_stabilizes :
    ∀ (x₀ : A) (y : ℕ → A),
      (∀ n : ℕ, y (n + 1) ≤ narrowChain narrow x₀ y n) →
      ∃ N : ℕ, ∀ n ≥ N, narrowChain narrow x₀ y n = narrowChain narrow x₀ y N

/-- Potential-function criterion for narrowing chain stabilization: if `pot : A → ℕ` strictly
decreases whenever `y ≤ x` and `op x y ≠ x`, then every valid narrowed chain is eventually
stationary. -/
theorem narrowChain_stabilizes_of_potential [PartialOrder A] {op : A → A → A} (pot : A → ℕ)
    (hdec : ∀ {x y : A}, y ≤ x → op x y ≠ x → pot (op x y) < pot x)
    (x₀ : A) (y : ℕ → A) (hle : ∀ n : ℕ, y (n + 1) ≤ narrowChain op x₀ y n) :
    ∃ N : ℕ, ∀ n ≥ N, narrowChain op x₀ y n = narrowChain op x₀ y N := by
  classical
  have hEx : ∃ m : ℕ, ∃ n : ℕ, pot (narrowChain op x₀ y n) = m :=
    ⟨pot x₀, 0, rfl⟩
  let m := Nat.find hEx
  rcases Nat.find_spec hEx with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc]
      have hstep : narrowChain op x₀ y (N + k + 1) = narrowChain op x₀ y (N + k) := by
        by_contra hne
        have hlt : pot (narrowChain op x₀ y (N + k + 1)) < pot (narrowChain op x₀ y (N + k)) :=
          hdec (hle (N + k)) hne
        rw [ih, hN] at hlt
        exact Nat.find_min hEx hlt ⟨N + k + 1, rfl⟩
      rw [hstep, ih]

/-- Narrowing iteration starting from an initial post-fixpoint `x₀`:
`u 0 = x₀`, `u (k + 1) = N.narrow (u k) (Fa (u k))`. -/
def narrowIter [PartialOrder A] (N : Narrowing A) (Fa : A → A) (x₀ : A) : ℕ → A
  | 0 => x₀
  | k + 1 => N.narrow (narrowIter N Fa x₀ k) (Fa (narrowIter N Fa x₀ k))

/-- Base equation of narrowing iteration. -/
@[simp]
theorem narrowIter_zero [PartialOrder A] (N : Narrowing A) (Fa : A → A) (x₀ : A) :
    narrowIter N Fa x₀ 0 = x₀ := rfl

/-- Step equation of narrowing iteration. -/
@[simp]
theorem narrowIter_succ [PartialOrder A] (N : Narrowing A) (Fa : A → A) (x₀ : A) (k : ℕ) :
    narrowIter N Fa x₀ (k + 1) = N.narrow (narrowIter N Fa x₀ k) (Fa (narrowIter N Fa x₀ k)) := rfl

/-- Every narrowing iterate starting from a post-fixpoint `Fa x₀ ≤ x₀` remains a post-fixpoint
and descends monotonically below `x₀`. -/
theorem narrowIter_postfixpoint_and_antitone [PartialOrder A]
    (N : Narrowing A) (Fa : A →o A) {x₀ : A} (hpost : Fa x₀ ≤ x₀) :
    ∀ k : ℕ,
      Fa (narrowIter N Fa x₀ k) ≤ narrowIter N Fa x₀ k ∧
      narrowIter N Fa x₀ (k + 1) ≤ narrowIter N Fa x₀ k ∧
      narrowIter N Fa x₀ k ≤ x₀ := by
  intro k
  induction k with
  | zero =>
      refine ⟨hpost, N.narrow_le hpost, le_rfl⟩
  | succ k ih =>
      rcases ih with ⟨hk_post, hk_step, hk_le⟩
      have hFk_le : Fa (narrowIter N Fa x₀ k) ≤ narrowIter N Fa x₀ (k + 1) :=
        N.le_narrow hk_post
      have hnext_post : Fa (narrowIter N Fa x₀ (k + 1)) ≤ narrowIter N Fa x₀ (k + 1) :=
        (Fa.mono hk_step).trans hFk_le
      exact ⟨hnext_post, N.narrow_le hnext_post, hk_step.trans hk_le⟩

/-- Narrowing iterates starting from a post-fixpoint form an antitone sequence (`k₁ ≤ k₂ → u k₂ ≤ u k₁`). -/
theorem narrowIter_antitone [PartialOrder A]
    (N : Narrowing A) (Fa : A →o A) {x₀ : A} (hpost : Fa x₀ ≤ x₀) :
    Antitone (narrowIter N Fa x₀) :=
  antitone_nat_of_succ_le (fun k => (narrowIter_postfixpoint_and_antitone N Fa hpost k).2.1)

/-- Narrowing iteration equals `narrowChain` on the induced sequence `k + 1 ↦ Fa (u k)`. -/
theorem narrowIter_eq_narrowChain [PartialOrder A] (N : Narrowing A) (Fa : A → A) (x₀ : A) :
    ∀ k : ℕ, narrowIter N Fa x₀ k =
      narrowChain N.narrow x₀ (fun n => match n with | 0 => x₀ | j + 1 => Fa (narrowIter N Fa x₀ j)) k
  | 0 => rfl
  | k + 1 => by
      simp only [narrowIter_succ, narrowChain_succ]
      rw [narrowIter_eq_narrowChain N Fa x₀ k]

/-- Narrowing iteration starting from any post-fixpoint `Fa x₀ ≤ x₀` terminates in finitely
many steps. -/
theorem narrowIter_stabilizes [PartialOrder A]
    (N : Narrowing A) (Fa : A →o A) {x₀ : A} (hpost : Fa x₀ ≤ x₀) :
    ∃ K : ℕ, ∀ k ≥ K, narrowIter N Fa x₀ k = narrowIter N Fa x₀ K := by
  let y : ℕ → A := fun n => match n with | 0 => x₀ | j + 1 => Fa (narrowIter N Fa x₀ j)
  have hle : ∀ n : ℕ, y (n + 1) ≤ narrowChain N.narrow x₀ y n := by
    intro n
    rw [← narrowIter_eq_narrowChain N Fa x₀ n]
    exact (narrowIter_postfixpoint_and_antitone N Fa hpost n).1
  rcases N.chain_stabilizes x₀ y hle with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro k hk
  rw [narrowIter_eq_narrowChain, narrowIter_eq_narrowChain]
  exact hK k hk

/-- **Meet Narrowing on Finite-DCC Lattices:**
On any complete lattice `A` whose order dual has finite ascending chain height `H` (i.e. finite
descending chain height), exact meet `x ⊓ y` is a valid narrowing operator. -/
def meetNarrowing [CompleteLattice A] {H : ℕ} (hH : HasFiniteHeight Aᵒᵈ H) : Narrowing A where
  narrow x y := x ⊓ y
  le_narrow h := le_inf h le_rfl
  narrow_le _ := inf_le_left
  chain_stabilizes x₀ y _ := by
    have hmono : Monotone (fun n => OrderDual.toDual (narrowChain (· ⊓ ·) x₀ y n)) :=
      monotone_nat_of_le_succ (fun _ => inf_le_left)
    rcases monotone_eventually_stationary_of_finiteHeight hH hmono with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    exact OrderDual.toDual.injective (hN n hn)

/-- **Pointwise Product Narrowing:**
Any narrowing operator `N` on `A` lifts pointwise to `V → A` whenever `V` is finite. -/
def piNarrowing {V : Type*} [Fintype V] [PartialOrder A] (N : Narrowing A) : Narrowing (V → A) where
  narrow f g v := N.narrow (f v) (g v)
  le_narrow h v := N.le_narrow (h v)
  narrow_le h v := N.narrow_le (h v)
  chain_stabilizes x₀ y hle := by
    classical
    have hcoord : ∀ v : V, ∀ n : ℕ,
        narrowChain (fun f g w => N.narrow (f w) (g w)) x₀ y n v =
          narrowChain N.narrow (x₀ v) (fun k => y k v) n := by
      intro v n
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [narrowChain_succ]
          rw [ih]
    have hex : ∀ v : V, ∃ Nv : ℕ, ∀ n ≥ Nv,
        narrowChain N.narrow (x₀ v) (fun k => y k v) n =
          narrowChain N.narrow (x₀ v) (fun k => y k v) Nv := by
      intro v
      apply N.chain_stabilizes (x₀ v) (fun k => y k v)
      intro n
      have hnv := hle n v
      rwa [hcoord v n] at hnv
    choose Nv hNv using hex
    let M : ℕ := Finset.univ.sup Nv
    refine ⟨M, ?_⟩
    intro n hn
    funext v
    have hvM : Nv v ≤ M := Finset.le_sup (f := Nv) (Finset.mem_univ v)
    rw [hcoord v n, hcoord v M, hNv v n (hvM.trans hn), hNv v M hvM]

end NarrowingDefinitions

section FlagshipTheorem2

variable {C A : Type*} [CompleteLattice C] [CompleteLattice A]

/-- **Flagship Theorem 2a — Cousot–Cousot Widening Sound Termination Theorem (1977):**
For ANY Galois connection `α ⊣ γ` between complete lattices `C` and `A` (including
infinite-height lattices), ANY monotone concrete transformer `F : C →o C`, ANY sound abstract
transformer `Fa : A →o A`, and ANY widening operator `W : Widening A`, the widened Kleene
iteration from `⊥` terminates in finitely many steps at a sound post-fixpoint `w*` satisfying:
1. permanent stabilization (`∀ n ≥ N, widenIter W Fa n = w*`),
2. abstract post-fixpoint (`Fa w* ≤ w*`),
3. abstract least-fixpoint over-approximation (`Fa.lfp ≤ w*`),
4. concrete least-fixpoint soundness (`α F.lfp ≤ w*` and `F.lfp ≤ γ w*`). -/
theorem cousot77_widening_sound_termination {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) (W : Widening A) :
    ∃ N : ℕ,
      (∀ n ≥ N, widenIter W Fa n = widenIter W Fa N) ∧
      Fa (widenIter W Fa N) ≤ widenIter W Fa N ∧
      Fa.lfp ≤ widenIter W Fa N ∧
      α F.lfp ≤ widenIter W Fa N ∧
      F.lfp ≤ γ (widenIter W Fa N) := by
  rcases widenIter_stabilizes W Fa with ⟨N, hconst, hpost⟩
  have hlfpA : Fa.lfp ≤ widenIter W Fa N := Fa.lfp_le hpost
  have ⟨hα, hγ⟩ := cousot77_postfixpoint_soundness gc hsound hpost
  exact ⟨N, hconst, hpost, hlfpA, hα, hγ⟩

/-- **Flagship Theorem 2b — Cousot–Cousot Narrowing Sound Precision Refinement Theorem (1977):**
Starting from any sound abstract post-fixpoint `w*` (`Fa w* ≤ w*`, such as the widening
limit), finite narrowing iteration `u_{k+1} = u_k Δ Fa(u_k)`:
1. monotonically improves precision (`∀ k, u (k + 1) ≤ u k ∧ u k ≤ w*`),
2. preserves the post-fixpoint invariant (`∀ k, Fa (u k) ≤ u k`),
3. preserves soundness at every step (`∀ k, Fa.lfp ≤ u k ∧ α F.lfp ≤ u k ∧ F.lfp ≤ γ (u k)`),
4. stabilizes in finitely many steps (`∃ K, ∀ k ≥ K, u k = u K`). -/
theorem cousot77_narrowing_sound_refinement {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) (N : Narrowing A)
    {wStar : A} (hpost : Fa wStar ≤ wStar) :
    (∀ k : ℕ,
      narrowIter N Fa wStar (k + 1) ≤ narrowIter N Fa wStar k ∧
      narrowIter N Fa wStar k ≤ wStar ∧
      Fa (narrowIter N Fa wStar k) ≤ narrowIter N Fa wStar k ∧
      Fa.lfp ≤ narrowIter N Fa wStar k ∧
      α F.lfp ≤ narrowIter N Fa wStar k ∧
      F.lfp ≤ γ (narrowIter N Fa wStar k)) ∧
    (∃ K : ℕ, ∀ k ≥ K, narrowIter N Fa wStar k = narrowIter N Fa wStar K) := by
  constructor
  · intro k
    have ⟨hk_post, hk_step, hk_le⟩ := narrowIter_postfixpoint_and_antitone N Fa hpost k
    have hlfpA : Fa.lfp ≤ narrowIter N Fa wStar k := Fa.lfp_le hk_post
    have ⟨hα, hγ⟩ := cousot77_postfixpoint_soundness gc hsound hk_post
    exact ⟨hk_step, hk_le, hk_post, hlfpA, hα, hγ⟩
  · exact narrowIter_stabilizes N Fa hpost

/-- **Two-Phase Cousot–Cousot Widening-then-Narrowing Convergence Theorem:**
Running widening from `⊥` to a finite limit `w*` and then narrowing from `w*` to a finite
limit `u*` produces a sound, refined abstract post-fixpoint `u*` satisfying
`Fa.lfp ≤ u* ≤ w*`, `α F.lfp ≤ u* ≤ w*`, and `F.lfp ≤ γ u* ≤ γ w*`. -/
theorem cousot77_widen_then_narrow_sound {α : C → A} {γ : A → C}
    (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) (W : Widening A) (N : Narrowing A) :
    ∃ (Nw Kn : ℕ),
      let wStar := widenIter W Fa Nw
      let uStar := narrowIter N Fa wStar Kn
      (∀ n ≥ Nw, widenIter W Fa n = wStar) ∧
      (∀ k ≥ Kn, narrowIter N Fa wStar k = uStar) ∧
      Fa uStar ≤ uStar ∧
      uStar ≤ wStar ∧
      Fa.lfp ≤ uStar ∧
      α F.lfp ≤ uStar ∧
      F.lfp ≤ γ uStar ∧
      γ uStar ≤ γ wStar := by
  rcases cousot77_widening_sound_termination gc hsound W with
    ⟨Nw, hw_const, hw_post, _, _, _⟩
  rcases cousot77_narrowing_sound_refinement gc hsound N hw_post with
    ⟨hu_all, ⟨Kn, hu_const⟩⟩
  have ⟨_, hu_le, hu_post, hu_lfp, hu_α, hu_γ⟩ := hu_all Kn
  exact ⟨Nw, Kn, hw_const, hu_const, hu_post, hu_le, hu_lfp, hu_α, hu_γ, gc.monotone_u hu_le⟩

end FlagshipTheorem2

section DelayedWideningAndComputableDrivers

variable {C A : Type*}

/-- Delayed widening iteration: performs `d` exact Kleene join steps (`x ⊔ Fa x`) before
switching to the widening operator `W.widen` for all steps `n ≥ d`. -/
def delayedWidenIter [CompleteLattice A] (W : Widening A) (Fa : A → A) (d : ℕ) : ℕ → A
  | 0 => ⊥
  | n + 1 =>
      let prev := delayedWidenIter W Fa d n
      if n < d then prev ⊔ Fa prev else W.widen prev (Fa prev)

/-- Every delayed widening iterate is bounded above by the next iterate. -/
theorem delayedWidenIter_le_succ [CompleteLattice A] (W : Widening A) (Fa : A → A) (d n : ℕ) :
    delayedWidenIter W Fa d n ≤ delayedWidenIter W Fa d (n + 1) := by
  simp only [delayedWidenIter]
  split_ifs
  · exact le_sup_left
  · exact W.le_left _ _

/-- Delayed widening from step `d` onward coincides with `widenChain W.widen` starting at
`delayedWidenIter W Fa d d`. -/
theorem delayedWidenIter_tail_eq_widenChain [CompleteLattice A] (W : Widening A) (Fa : A → A)
    (d : ℕ) :
    ∀ k : ℕ, delayedWidenIter W Fa d (d + k) =
      widenChain W.widen
        (fun j => match j with
          | 0 => delayedWidenIter W Fa d d
          | i + 1 => Fa (delayedWidenIter W Fa d (d + i))) k
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc]
      have hnotlt : ¬ (d + k < d) := by omega
      simp only [delayedWidenIter, hnotlt, ↓reduceIte, widenChain_succ]
      rw [delayedWidenIter_tail_eq_widenChain W Fa d k]

/-- **Delayed Widening Sound Termination:**
Delaying widening by `d` exact Kleene steps still terminates in finitely many steps at a
sound post-fixpoint `w*` with `F.lfp ≤ γ w*`. -/
theorem cousot77_delayed_widening_sound [CompleteLattice C] [CompleteLattice A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) (W : Widening A) (d : ℕ) :
    ∃ N ≥ d,
      Fa (delayedWidenIter W Fa d N) ≤ delayedWidenIter W Fa d N ∧
      Fa.lfp ≤ delayedWidenIter W Fa d N ∧
      F.lfp ≤ γ (delayedWidenIter W Fa d N) := by
  let y : ℕ → A := fun j => match j with
    | 0 => delayedWidenIter W Fa d d
    | i + 1 => Fa (delayedWidenIter W Fa d (d + i))
  rcases W.chain_stabilizes y with ⟨K, hK⟩
  have heq : delayedWidenIter W Fa d (d + K + 1) = delayedWidenIter W Fa d (d + K) := by
    have h1 := delayedWidenIter_tail_eq_widenChain W Fa d (K + 1)
    have h2 := delayedWidenIter_tail_eq_widenChain W Fa d K
    rw [← Nat.add_assoc] at h1
    rw [h1, h2]
    exact hK (K + 1) (Nat.le_succ K)
  have hnotlt : ¬ (d + K < d) := by omega
  have hpost : Fa (delayedWidenIter W Fa d (d + K)) ≤ delayedWidenIter W Fa d (d + K) := by
    have hle : Fa (delayedWidenIter W Fa d (d + K)) ≤ delayedWidenIter W Fa d (d + K + 1) := by
      simp only [delayedWidenIter, hnotlt, ↓reduceIte]
      exact W.le_right _ _
    exact heq ▸ hle
  exact ⟨d + K, Nat.le_add_right d K, hpost, Fa.lfp_le hpost,
    (cousot77_postfixpoint_soundness gc hsound hpost).2⟩

/-- Computable fuel-bounded widening loop: stops early and returns `some w` as soon as
`W.widen w (Fa w) = w`; returns `none` if fuel is exhausted before stabilization. -/
def computeWidenFuel [PartialOrder A] [DecidableEq A]
    (W : Widening A) (Fa : A → A) : ℕ → A → Option A
  | 0, _ => none
  | fuel + 1, w =>
      let w' := W.widen w (Fa w)
      if w' = w then some w else computeWidenFuel W Fa fuel w'

/-- Whenever `computeWidenFuel` returns `some wStar`, `wStar` is guaranteed to be an abstract
post-fixpoint (`Fa wStar ≤ wStar`). -/
theorem computeWidenFuel_sound [PartialOrder A] [DecidableEq A]
    (W : Widening A) (Fa : A → A) :
    ∀ (fuel : ℕ) (w wStar : A),
      computeWidenFuel W Fa fuel w = some wStar → Fa wStar ≤ wStar
  | 0, _, _, h => by simp [computeWidenFuel] at h
  | fuel + 1, w, wStar, h => by
      simp only [computeWidenFuel] at h
      split_ifs at h with heq
      · cases h
        exact (W.le_right w (Fa w)).trans heq.le
      · exact computeWidenFuel_sound W Fa fuel (W.widen w (Fa w)) wStar h

/-- Computable fixed-step narrowing loop: performs `steps` narrowing refinements from `wStar`. -/
def computeNarrowSteps [PartialOrder A] (N : Narrowing A) (Fa : A → A) (steps : ℕ) (wStar : A) : A :=
  narrowIter N Fa wStar steps

/-- Every computable `computeNarrowSteps` refinement of a sound post-fixpoint remains a sound
over-approximation of the concrete least fixpoint `F.lfp`. -/
theorem computeNarrowSteps_sound [CompleteLattice C] [CompleteLattice A]
    {α : C → A} {γ : A → C} (gc : GaloisConnection α γ) {F : C →o C} {Fa : A →o A}
    (hsound : SoundAbstraction γ F Fa) (N : Narrowing A)
    {wStar : A} (hpost : Fa wStar ≤ wStar) (steps : ℕ) :
    computeNarrowSteps N Fa steps wStar ≤ wStar ∧
    F.lfp ≤ γ (computeNarrowSteps N Fa steps wStar) := by
  have hall := (cousot77_narrowing_sound_refinement gc hsound N hpost).1 steps
  exact ⟨hall.2.1, hall.2.2.2.2.2⟩

end DelayedWideningAndComputableDrivers

end PNP.Cousot77WideningAndTransferCore
