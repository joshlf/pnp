/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFT97ForwardImplicationDAGCore

/-!
# Oracle Separations and Chevalley–Warning for the Six Hypotheses

This module constructs the core relativized oracle separations accompanying Harry Buhrman, Lance
Fortnow, and Leen Torenvliet, *"Six Hypotheses in Search of a Theorem"* (*Proceedings of the Twelfth
Annual IEEE Conference on Computational Complexity (CCC '97)*, pp. 2–12,
`doi:10.1109/ccc.1997.612295`).

## Contents

1. **Multilinear Polynomials over `𝔽₂` and Chevalley–Warning (`Section 1`):**
   Represents `𝔽₂`-valued multilinear polynomials on `Fin M → Bool` via their finite sets of
   active monomials (`evalPoly`, `HasDegLe`), proves closure under constants, coordinates, `xor`,
   negation, conjunction, and finite lists, proves that every polynomial of degree strictly below
   `M` has an even number of roots/accepting inputs (`evalPoly_sum_even`), and derives the Boolean
   Chevalley–Warning theorem (`chevalley_warning_f2`).
2. **Oracle Separation `H6^A₁ ∧ ¬H5^A₁` (`Section 2`):**
   Constructs a well-founded parity-closure operator `parityClose T` answering `⊕SAT` on
   quadratically padded Tag-0 queries (`padSqTag0 w`), proves `H6Oracle (parityClose T)` for every
   Tag-1 table `T`, proves the linear `𝔽₂`-degree bound `HasDegLe M q.length` for every query `q`,
   and diagonalizes in stages against every `P-mc(O(log n))` machine via Chevalley–Warning
   (`bft97_exists_oracle_H6_not_H5`), establishing simultaneously `H6^A₁` and
   `¬H5^A₁ ∧ ¬H4^A₁ ∧ ¬H3^A₁ ∧ ¬H2^A₁ ∧ ¬H1^A₁`.
3. **Collapsing and All-Fail Oracles (`Section 3`):**
   Constructs a collapsing oracle `A_eq` via length-guarded Tag-0 `NP` coding (`padPolyTag0`) where
   all six hypotheses hold (`bft97_exists_oracle_all_six_hold`), and an all-fail oracle `A_sep`
   diagonalizing in alternating stages against both `PromiseUSAT ∈ P` and `SAT ∈ P-mc(O(log n))`
   where all six hypotheses fail (`bft97_exists_oracle_all_six_fail`).
-/

namespace PNP.BFT97OracleSeparationsCore

open PNP.BFT97SixHypothesesAndSauerCore
open PNP.BFT97SauerBinarySearchCore
open PNP.BFT97ForwardImplicationDAGCore

/-- `OracleProg` is nonempty (witnessed by the identity primitive `.prim .idOp`). -/
instance instNonemptyOracleProg : Nonempty OracleProg := ⟨.prim .idOp⟩

/-- Generic stage-wise oracle limit lemma: if `state : Nat → (Word → Bool) × Nat` has strictly
increasing frozen prefixes `(state s).2 < (state (s + 1)).2` and preserves values up to `(state s).2`,
then the diagonal limit `fun u => (state u.length).1 u` agrees with `(state s).1` on all words of
length `≤ (state s).2`. -/
theorem oracleDiagLimit (state : Nat → (Word → Bool) × Nat)
    (hstep : ∀ s : Nat,
      (state s).2 < (state (s + 1)).2 ∧
      (∀ u : Word, u.length ≤ (state s).2 → (state (s + 1)).1 u = (state s).1 u)) :
    ∀ s : Nat, ∀ u : Word, u.length ≤ (state s).2 →
      (state u.length).1 u = (state s).1 u := by
  have hbound : ∀ s : Nat, s ≤ (state s).2 := by
    intro s; induction s with
    | zero => exact Nat.zero_le _
    | succ s ih => have := (hstep s).1; omega
  have hmono : ∀ s t : Nat, s ≤ t → (state s).2 ≤ (state t).2 := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans ih (le_of_lt (hstep k).1)
  have hstable : ∀ s t : Nat, s ≤ t → ∀ u : Word, u.length ≤ (state s).2 →
      (state t).1 u = (state s).1 u := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => intro _ _; rfl
    | succ k hsk ih =>
        intro u hu
        exact ((hstep k).2 u (le_trans hu (hmono s k hsk))).trans (ih u hu)
  intro s u hu
  by_cases hle : u.length ≤ s
  · symm; exact hstable u.length s hle u (hbound u.length)
  · exact hstable s u.length (by omega) u hu

/-! ## Section 1: Multilinear Polynomials over `𝔽₂` and Chevalley–Warning -/

/-- Evaluates the Boolean monomial `∏_{i ∈ S} x_i` on `x : Fin M → Bool`. -/
def evalMono {M : Nat} (S : Finset (Fin M)) (x : Fin M → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

/-- Evaluates an `𝔽₂` multilinear polynomial given by its active monomial set `coeff` on `x`:
returns `true` iff an odd number of monomials `S ∈ coeff` evaluate to `true` at `x`. -/
def evalPoly {M : Nat} (coeff : Finset (Finset (Fin M))) (x : Fin M → Bool) : Bool :=
  decide (Odd (coeff.filter (fun S => evalMono S x = true)).card)

/-- Predicate stating that `f : (Fin M → Bool) → Bool` is represented by an `𝔽₂` multilinear
polynomial of degree at most `d`. -/
def HasDegLe (M d : Nat) (f : (Fin M → Bool) → Bool) : Prop :=
  ∃ coeff : Finset (Finset (Fin M)),
    (∀ S ∈ coeff, S.card ≤ d) ∧ ∀ x : Fin M → Bool, f x = evalPoly coeff x

/-- Degree monotonicity for `HasDegLe`. -/
theorem hasDegLe_mono {M d₁ d₂ : Nat} {f : (Fin M → Bool) → Bool}
    (h : d₁ ≤ d₂) (hf : HasDegLe M d₁ f) : HasDegLe M d₂ f := by
  rcases hf with ⟨c, hc, hev⟩
  exact ⟨c, fun S hS => le_trans (hc S hS) h, hev⟩

/-- Every constant Boolean function has `𝔽₂`-degree `0`. -/
theorem hasDegLe_const (M : Nat) (b : Bool) : HasDegLe M 0 (fun _ => b) := by
  cases b with
  | false =>
      refine ⟨∅, by simp, fun x => ?_⟩
      simp [evalPoly]
  | true =>
      refine ⟨{∅}, by simp, fun x => ?_⟩
      have h1 : ({∅} : Finset (Finset (Fin M))).filter (fun S => evalMono S x = true) = {∅} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_singleton, evalMono, decide_eq_true_eq]
        exact ⟨And.left, fun h => ⟨h, by simp [h]⟩⟩
      simp [evalPoly, h1]

/-- Every coordinate projection `x ↦ x i` has `𝔽₂`-degree at most `1`. -/
theorem hasDegLe_coord {M : Nat} (i : Fin M) : HasDegLe M 1 (fun x => x i) := by
  refine ⟨{{i}}, by simp, fun x => ?_⟩
  cases hxi : x i with
  | false =>
      have h1 : ({{i}} : Finset (Finset (Fin M))).filter (fun S => evalMono S x = true) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, evalMono, decide_eq_true_eq]
        rintro rfl hall; have := hall i (Finset.mem_singleton_self i); rw [hxi] at this; cases this
      simp [evalPoly, h1, hxi]
  | true =>
      have h1 : ({{i}} : Finset (Finset (Fin M))).filter (fun S => evalMono S x = true) = {{i}} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_singleton, evalMono, decide_eq_true_eq]
        exact ⟨And.left, fun h => ⟨h, by intro j hj; rw [h, Finset.mem_singleton] at hj; subst hj; exact hxi⟩⟩
      simp [evalPoly, h1, hxi]

/-- Symmetric difference of two finite sets `(A \ B) ∪ (B \ A)`. -/
def finsetXor {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

/-- Parity identity for `finsetXor`: `(finsetXor A B).card` is odd iff `A.card` and `B.card` have
opposite parities. -/
theorem odd_card_finsetXor {α : Type*} [DecidableEq α] (A B : Finset α) :
    Odd (finsetXor A B).card ↔ (Odd A.card ↔ ¬ Odd B.card) := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hcard : (finsetXor A B).card = (A \ B).card + (B \ A).card :=
    Finset.card_union_of_disjoint hdisj
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hsum : (finsetXor A B).card + 2 * (A ∩ B).card = A.card + B.card := by omega
  have hmod : (finsetXor A B).card % 2 = (A.card + B.card) % 2 := by omega
  simp only [Nat.odd_iff]
  omega

/-- `finsetXor` commutes with `Finset.filter`. -/
theorem filter_finsetXor {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (A B : Finset α) :
    (finsetXor A B).filter p = finsetXor (A.filter p) (B.filter p) := by
  ext x; simp only [finsetXor, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto

/-- `HasDegLe` is closed under Boolean `xor` with degree `max d₁ d₂`. -/
theorem hasDegLe_xor {M d₁ d₂ : Nat} {f g : (Fin M → Bool) → Bool}
    (hf : HasDegLe M d₁ f) (hg : HasDegLe M d₂ g) :
    HasDegLe M (max d₁ d₂) (fun x => xor (f x) (g x)) := by
  rcases hf with ⟨c₁, hc₁, hev₁⟩
  rcases hg with ⟨c₂, hc₂, hev₂⟩
  refine ⟨finsetXor c₁ c₂, fun S hS => ?_, fun x => ?_⟩
  · simp only [finsetXor, Finset.mem_union, Finset.mem_sdiff] at hS
    rcases hS with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact le_trans (hc₁ S h1) (le_max_left _ _)
    · exact le_trans (hc₂ S h2) (le_max_right _ _)
  · dsimp only; rw [hev₁ x, hev₂ x]
    apply Bool.eq_iff_iff.mpr
    simp only [evalPoly, filter_finsetXor, decide_eq_true_eq, odd_card_finsetXor]
    cases h1 : decide (Odd (c₁.filter (fun S => evalMono S x = true)).card) <;>
    cases h2 : decide (Odd (c₂.filter (fun S => evalMono S x = true)).card) <;>
      simp_all

/-- `HasDegLe` is closed under Boolean negation with unchanged degree. -/
theorem hasDegLe_not {M d : Nat} {f : (Fin M → Bool) → Bool}
    (hf : HasDegLe M d f) : HasDegLe M d (fun x => !f x) := by
  have h := hasDegLe_mono (by omega : max d 0 ≤ d) (hasDegLe_xor hf (hasDegLe_const M true))
  rcases h with ⟨c, hc, hev⟩
  exact ⟨c, hc, fun x => by simpa [Bool.xor_true] using hev x⟩

/-- Parity of a finite sum of natural numbers equals the parity of its count of odd summands. -/
theorem odd_sum_iff_odd_filter {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Nat) :
    Odd (∑ i ∈ s, f i) ↔ Odd (s.filter (fun i => Odd (f i))).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hodd : Odd (f a)
      · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (by simp [ha] : a ∉ s.filter _)]
        simp only [Nat.odd_iff] at hodd ih ⊢; omega
      · simp only [hodd, ↓reduceIte]
        simp only [Nat.odd_iff] at hodd ih ⊢; omega

/-- `HasDegLe` is closed under Boolean conjunction (`&&`) with degree `d₁ + d₂`. -/
theorem hasDegLe_and {M d₁ d₂ : Nat} {f g : (Fin M → Bool) → Bool}
    (hf : HasDegLe M d₁ f) (hg : HasDegLe M d₂ g) :
    HasDegLe M (d₁ + d₂) (fun x => f x && g x) := by
  rcases hf with ⟨c₁, hc₁, hev₁⟩
  rcases hg with ⟨c₂, hc₂, hev₂⟩
  let prodCoeff : Finset (Finset (Fin M)) :=
    Finset.univ.filter (fun S => Odd ((c₁ ×ˢ c₂).filter (fun p => p.1 ∪ p.2 = S)).card)
  refine ⟨prodCoeff, fun S hS => ?_, fun x => ?_⟩
  · simp only [prodCoeff, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hpos : 0 < ((c₁ ×ˢ c₂).filter (fun p => p.1 ∪ p.2 = S)).card := by
      rcases hS with ⟨k, hk⟩; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    calc S.card = (p.1 ∪ p.2).card := by rw [hp.2]
      _ ≤ p.1.card + p.2.card := Finset.card_union_le p.1 p.2
      _ ≤ d₁ + d₂ := Nat.add_le_add (hc₁ p.1 hp.1.1) (hc₂ p.2 hp.1.2)
  · dsimp only; rw [hev₁ x, hev₂ x]
    apply Bool.eq_iff_iff.mpr
    simp only [evalPoly, Bool.and_eq_true, decide_eq_true_eq]
    let A := c₁.filter (fun S => evalMono S x = true)
    let B := c₂.filter (fun S => evalMono S x = true)
    have hmul : (Odd A.card ∧ Odd B.card) ↔ Odd (A ×ˢ B).card := by
      rw [Finset.card_product, Nat.odd_mul]
    rw [hmul]
    let activeS := (Finset.univ : Finset (Finset (Fin M))).filter (fun S => evalMono S x = true)
    have hmaps : ∀ p ∈ A ×ˢ B, p.1 ∪ p.2 ∈ activeS := by
      intro p hp
      simp only [A, B, activeS, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, evalMono, decide_eq_true_eq] at hp ⊢
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact hp.1.2 i h1
      · exact hp.2.2 i h2
    have hfib : (A ×ˢ B).card =
        ∑ S ∈ activeS, ((A ×ˢ B).filter (fun p => p.1 ∪ p.2 = S)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfib_eq : ∀ S ∈ activeS,
        (A ×ˢ B).filter (fun p => p.1 ∪ p.2 = S) = (c₁ ×ˢ c₂).filter (fun p => p.1 ∪ p.2 = S) := by
      intro S hS; ext p
      simp only [A, B, activeS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, evalMono, decide_eq_true_eq] at hS ⊢
      constructor
      · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hu⟩; exact ⟨⟨h1, h2⟩, hu⟩
      · rintro ⟨⟨h1, h2⟩, hu⟩
        refine ⟨⟨⟨h1, fun i hi => hS i (hu ▸ Finset.mem_union_left _ hi)⟩,
          ⟨h2, fun i hi => hS i (hu ▸ Finset.mem_union_right _ hi)⟩⟩, hu⟩
    have hsum_eq : (A ×ˢ B).card =
        ∑ S ∈ activeS, ((c₁ ×ˢ c₂).filter (fun p => p.1 ∪ p.2 = S)).card := by
      rw [hfib]; exact Finset.sum_congr rfl fun S hS => by rw [hfib_eq S hS]
    rw [hsum_eq, odd_sum_iff_odd_filter]
    have hfilt : activeS.filter (fun S => Odd ((c₁ ×ˢ c₂).filter (fun p => p.1 ∪ p.2 = S)).card) =
        prodCoeff.filter (fun S => evalMono S x = true) := by
      ext S; simp only [activeS, prodCoeff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hfilt]

/-- `HasDegLe` for a list conjunction (`List.all`): degree is bounded by the sum of factor degrees. -/
theorem hasDegLe_list_all {α : Type*} {M : Nat} (xs : List α)
    (d : α → Nat) (f : α → (Fin M → Bool) → Bool)
    (h : ∀ a ∈ xs, HasDegLe M (d a) (f a)) :
    HasDegLe M (xs.map d).sum (fun x => xs.all (fun a => f a x)) := by
  induction xs with
  | nil =>
      simpa using hasDegLe_const M true
  | cons a tl ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simpa only [List.map_cons, List.sum_cons, List.all_cons] using hasDegLe_and h1 h2

/-- `HasDegLe` for a list XOR (`List.foldl xor false`): degree is bounded by the uniform degree `D`. -/
theorem hasDegLe_list_xor {α : Type*} {M D : Nat} (xs : List α)
    (f : α → (Fin M → Bool) → Bool)
    (h : ∀ a ∈ xs, HasDegLe M D (f a)) :
    HasDegLe M D (fun x => xs.foldl (fun acc a => xor acc (f a x)) false) := by
  have haux : ∀ (l : List α) (init : (Fin M → Bool) → Bool),
      HasDegLe M D init → (∀ a ∈ l, HasDegLe M D (f a)) →
      HasDegLe M D (fun x => l.foldl (fun acc a => xor acc (f a x)) (init x)) := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons a tl ih =>
        intro init hi hl
        have hstep := hasDegLe_xor hi (hl a (List.mem_cons_self ..))
        rw [max_self] at hstep
        simpa only [List.foldl_cons] using
          ih (fun x => xor (init x) (f a x)) hstep (fun b hb => hl b (List.mem_cons_of_mem a hb))
  exact haux xs (fun _ => false) (hasDegLe_mono (Nat.zero_le D) (hasDegLe_const M false)) h

/-- Every monomial `S` of degree strictly below `M` evaluates to `true` on an even number of
assignments `x : Fin M → Bool`. -/
theorem evalMono_sum_even {M : Nat} (S : Finset (Fin M)) (hS : S.card < M) :
    Even (Finset.univ.filter (fun x : Fin M → Bool => evalMono S x = true)).card := by
  have hex : ∃ j : Fin M, j ∉ S := by
    by_contra hall; push Not at hall
    have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ, Fintype.card_fin] at hS
    omega
  rcases hex with ⟨j, hj⟩
  let A := Finset.univ.filter (fun x : Fin M → Bool => evalMono S x = true)
  let A0 := A.filter (fun x => x j = false)
  let A1 := A.filter (fun x => x j = true)
  have hpart : A = A0 ∪ A1 := by
    ext x; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    cases hxj : x j <;> simp
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [A0, A1, Finset.mem_filter] at hx0 hx1
    rw [hx0.2] at hx1; cases hx1.2
  have hbij : A0.card = A1.card := by
    refine Finset.card_bij (fun x _ => Function.update x j true) ?_ ?_ ?_
    · intro x hx
      simp only [A0, A1, A, Finset.mem_filter, Finset.mem_univ, true_and, evalMono,
        decide_eq_true_eq] at hx ⊢
      refine ⟨fun i hi => ?_, by simp⟩
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hij]; exact hx.1 i hi
    · intro x hx y hy hxy
      simp only [A0, Finset.mem_filter] at hx hy
      funext i
      by_cases hi : i = j
      · subst hi; rw [hx.2, hy.2]
      · have := congrFun hxy i; simpa [Function.update_of_ne hi] using this
    · intro y hy
      refine ⟨Function.update y j false, ?_, ?_⟩
      · simp only [A0, A1, A, Finset.mem_filter, Finset.mem_univ, true_and, evalMono,
          decide_eq_true_eq] at hy ⊢
        refine ⟨fun i hi => ?_, by simp⟩
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hij]; exact hy.1 i hi
      · simp only [A1, Finset.mem_filter] at hy
        funext i
        by_cases hi : i = j
        · subst hi; simp [hy.2]
        · simp [Function.update_of_ne hi]
  change Even A.card
  rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨A1.card, rfl⟩

/-- Every `𝔽₂` multilinear polynomial of degree strictly below `M` evaluates to `true` on an even
number of assignments `x : Fin M → Bool`. -/
theorem evalPoly_sum_even {M : Nat} (coeff : Finset (Finset (Fin M)))
    (hdeg : ∀ S ∈ coeff, S.card < M) :
    Even (Finset.univ.filter (fun x : Fin M → Bool => evalPoly coeff x = true)).card := by
  have hswap :
      (∑ x : Fin M → Bool, (coeff.filter (fun S => evalMono S x = true)).card) =
      ∑ S ∈ coeff, (Finset.univ.filter (fun x : Fin M → Bool => evalMono S x = true)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have heven_total : Even (∑ x : Fin M → Bool, (coeff.filter (fun S => evalMono S x = true)).card) := by
    rw [hswap]; clear hswap
    induction coeff using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (evalMono_sum_even a (hdeg a (Finset.mem_insert_self a s))).add
          (ih (fun S hS => hdeg S (Finset.mem_insert_of_mem hS)))
  have hodd_iff :
      Odd (∑ x : Fin M → Bool, (coeff.filter (fun S => evalMono S x = true)).card) ↔
      Odd (Finset.univ.filter (fun x : Fin M → Bool => evalPoly coeff x = true)).card := by
    rw [odd_sum_iff_odd_filter]
    have heq : Finset.univ.filter (fun x : Fin M → Bool =>
        Odd (coeff.filter (fun S => evalMono S x = true)).card) =
        Finset.univ.filter (fun x : Fin M → Bool => evalPoly coeff x = true) := by
      ext x; simp [evalPoly]
    rw [heq]
  rw [← Nat.not_odd_iff_even] at heven_total ⊢
  exact fun hodd => heven_total (hodd_iff.mpr hodd)

/-- **Chevalley–Warning Theorem over `𝔽₂` (`chevalley_warning_f2`):**
Given `r` multilinear `𝔽₂` polynomials `P_0, …, P_{r-1}` in `M` Boolean variables with degrees
`d_0, …, d_{r-1}` summing strictly below `M`, if `0 = (false, …, false)` is a common root of all
`P_j`, then there exists a nonzero common root `x ≠ 0` satisfying `∀ j, P_j x = false`. -/
theorem chevalley_warning_f2 {M r : Nat} (d : Fin r → Nat)
    (P : Fin r → (Fin M → Bool) → Bool)
    (hdeg : ∀ j : Fin r, HasDegLe M (d j) (P j))
    (hsum : ∑ j : Fin r, d j < M)
    (hzero : ∀ j : Fin r, P j (fun _ => false) = false) :
    ∃ x : Fin M → Bool, x ≠ (fun _ => false) ∧ ∀ j : Fin r, P j x = false := by
  let Q : (Fin M → Bool) → Bool := fun x => (List.finRange r).all (fun j => !(P j x))
  have hQdeg : HasDegLe M ((List.finRange r).map d).sum Q :=
    hasDegLe_list_all (List.finRange r) d (fun j x => !(P j x))
      (fun j _ => hasDegLe_not (hdeg j))
  have hsum_eq : ((List.finRange r).map d).sum = ∑ j : Fin r, d j := by
    have haux : ∀ (l : List (Fin r)), l.Nodup → (l.map d).sum = ∑ j ∈ l.toFinset, d j := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
    have huniv : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
      ext j; simp
    rw [haux (List.finRange r) (List.nodup_finRange r), huniv]
  rw [hsum_eq] at hQdeg
  rcases hQdeg with ⟨coeff, hcoeff, hQev⟩
  have heven : Even (Finset.univ.filter (fun x : Fin M → Bool => Q x = true)).card := by
    have hfilt : Finset.univ.filter (fun x : Fin M → Bool => Q x = true) =
        Finset.univ.filter (fun x : Fin M → Bool => evalPoly coeff x = true) := by
      ext x; simp [hQev x]
    rw [hfilt]
    exact evalPoly_sum_even coeff (fun S hS => lt_of_le_of_lt (hcoeff S hS) hsum)
  have h0mem : (fun _ : Fin M => false) ∈ Finset.univ.filter (fun x : Fin M → Bool => Q x = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, List.all_eq_true]
    intro j _; simp [hzero j]
  have hpos : 0 < (Finset.univ.filter (fun x : Fin M → Bool => Q x = true)).card :=
    Finset.card_pos.mpr ⟨_, h0mem⟩
  have hgt1 : 1 < (Finset.univ.filter (fun x : Fin M → Bool => Q x = true)).card := by
    rcases heven with ⟨k, hk⟩; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt1
  by_cases hx1z : x₁ = (fun _ => false)
  · have hx2nz : x₂ ≠ (fun _ => false) := fun h => hne (hx1z.trans h.symm)
    refine ⟨x₂, hx2nz, fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, List.all_eq_true,
      Bool.not_eq_true'] at hx₂
    exact hx₂ j (List.mem_finRange j)
  · refine ⟨x₁, hx1z, fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, List.all_eq_true,
      Bool.not_eq_true'] at hx₁
    exact hx₁ j (List.mem_finRange j)

/-! ## Section 2: Parity-Closed Oracles and the `H6^A₁ ∧ ¬H5^A₁` Separation -/

/-- Decodes a quadratically padded Tag-0 query word `padSqTag0 w`, returning `some w` iff the word
has exact form `false :: encodePrefixed w ++ 0^{(|w| + 2)^2}`. -/
def decodePadSqTag0 (q : Word) : Option Word :=
  match q with
  | false :: rest =>
      match decodePrefixed rest with
      | some (w, tail) =>
          if tail = List.replicate ((w.length + 2) ^ 2) false then some w else none
      | none => none
  | _ => none

/-- `decodePadSqTag0` is an exact left inverse of `padSqTag0`. -/
@[simp] theorem decodePadSqTag0_padSqTag0 (w : Word) :
    decodePadSqTag0 (padSqTag0 w) = some w := by
  simp [decodePadSqTag0, padSqTag0]

/-- Every payload `w` decoded by `decodePadSqTag0 q` has length strictly smaller than `q`. -/
theorem decodePadSqTag0_length_lt {q w : Word} (h : decodePadSqTag0 q = some w) :
    w.length < q.length := by
  cases q with
  | nil => simp [decodePadSqTag0] at h
  | cons b rest =>
      cases b with
      | true => simp [decodePadSqTag0] at h
      | false =>
          simp only [decodePadSqTag0] at h
          cases hd : decodePrefixed rest with
          | none => rw [hd] at h; cases h
          | some pr =>
              rw [hd] at h; rcases pr with ⟨w', tail⟩; dsimp only at h
              split at h
              · simp only [Option.some.injEq] at h; subst h
                have hl := decodePrefixed_length_eq rest w' tail hd
                simp only [List.length_cons]; omega
              · cases h

/-- Guard query length bound for any `OracleCNF` decoded from `w`: every guard query has length
strictly smaller than `w.length`. -/
theorem decodeOracleCNF_guard_length_lt {w : Word} {φ : OracleCNF}
    (h : decodeOracleCNF w = some φ) :
    ∀ g ∈ φ.guards, g.query.length < w.length := by
  intro g hg
  have hsum := (decodeOracleCNF_size_bounds h).2
  have hmem : 2 * g.query.length + 2 ≤ (φ.guards.map (fun g => 2 * g.query.length + 2)).sum :=
    List.le_sum_of_mem (x := 2 * g.query.length + 2) (List.mem_map.mpr ⟨g, hg, rfl⟩)
  omega

/-- Relativized parity satisfiability `⊕SAT^A`: returns `true` iff `w` decodes to a well-formed
`OracleCNF` with an odd number of satisfying assignments in `allBitvecs φ.numVars`. -/
def paritySat (A : Oracle) (w : Word) : Bool :=
  match decodeOracleCNF w with
  | some φ =>
      if φ.isWellFormed then
        (allBitvecs φ.numVars).foldl (fun acc σ => xor acc (φ.evalWord A σ)) false
      else
        false
  | none => false

/-- Parity of `List.foldl (fun acc a => xor acc (p a)) false` equals `decide (Odd (l.countP p))`. -/
theorem foldl_xor_eq_odd_countP {α : Type*} (l : List α) (p : α → Bool) :
    l.foldl (fun acc a => xor acc (p a)) false = decide (Odd (l.countP p)) := by
  have haux : ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc a => xor acc (p a)) init = xor init (decide (Odd (xs.countP p))) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.countP_cons, ih]
        cases init <;> cases hpa : p a <;>
          cases hodd : decide (Odd (tl.countP p)) <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
            decide_eq_true_eq, decide_eq_false_iff_not, Nat.odd_iff] at hodd ⊢ <;>
          try rfl
        all_goals (apply Bool.eq_iff_iff.mpr; simp; omega)
  simpa using haux l false

/-- Structurally recursive length-indexed parity closure `parityCloseAux T L q`: answers Tag-1
queries `true :: u` via `T u` and Tag-0 queries `padSqTag0 w` via `paritySat (parityCloseAux T (L - 1)) w`. -/
def parityCloseAux (T : Word → Bool) : Nat → Word → Bool
  | 0, _ => false
  | L + 1, q =>
      match q with
      | [] => false
      | true :: rest => T rest
      | false :: _ =>
          match decodePadSqTag0 q with
          | none => false
          | some w =>
              match decodeOracleCNF w with
              | none => false
              | some φ =>
                  if φ.isWellFormed then
                    (allBitvecs φ.numVars).foldl
                      (fun acc σ => xor acc (φ.evalWord (parityCloseAux T L) σ)) false
                  else
                    false

/-- Length-stabilization of `parityCloseAux`: for any `L₁, L₂ ≥ q.length`,
`parityCloseAux T L₁ q = parityCloseAux T L₂ q`. -/
theorem parityCloseAux_eq_of_le (T : Word → Bool) :
    ∀ (L₁ L₂ : Nat) (q : Word), q.length ≤ L₁ → q.length ≤ L₂ →
      parityCloseAux T L₁ q = parityCloseAux T L₂ q := by
  have hall_eq : ∀ (gs : List OracleGuard) (f₁ f₂ : OracleGuard → Bool),
      (∀ g ∈ gs, f₁ g = f₂ g) → gs.all f₁ = gs.all f₂ := by
    intro gs f₁ f₂ h; induction gs with
    | nil => rfl
    | cons g tl ih =>
        simp only [List.all_cons, h g (List.mem_cons_self ..),
          ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
  intro L₁; induction L₁ with
  | zero =>
      intro L₂ q h1 _
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hq; cases L₂ <;> rfl
  | succ L₁ ih =>
      intro L₂ q h1 h2
      cases q with
      | nil => cases L₂ <;> rfl
      | cons b rest =>
          cases L₂ with
          | zero => simp at h2
          | succ L₂ =>
              cases b with
              | true => rfl
              | false =>
                  simp only [parityCloseAux]
                  cases hdp : decodePadSqTag0 (false :: rest) with
                  | none => rfl
                  | some w =>
                      dsimp only
                      cases hcnf : decodeOracleCNF w with
                      | none => rfl
                      | some φ =>
                          dsimp only
                          by_cases hwf : φ.isWellFormed = true
                          · simp only [hwf, ↓reduceIte]
                            have hwlt := decodePadSqTag0_length_lt hdp
                            have hfev : ∀ σ : Word,
                                φ.evalWord (parityCloseAux T L₁) σ = φ.evalWord (parityCloseAux T L₂) σ := by
                              intro σ; simp only [OracleCNF.evalWord]; congr 1
                              apply hall_eq; intro g hg
                              simp only [OracleGuard.evalWord]
                              split
                              · congr 1
                                have hglt := lt_trans (decodeOracleCNF_guard_length_lt hcnf g hg) hwlt
                                rw [← List.length_map (f := fun qb => qb.evalWord σ)] at hglt
                                simp only [List.length_cons] at h1 h2 hglt
                                exact ih L₂ _ (by omega) (by omega)
                              · rfl
                            congr 1; funext acc σ; rw [hfev σ]
                          · have hf : φ.isWellFormed = false := Bool.eq_false_iff.mpr hwf
                            simp [hf]

/-- Canonical parity-closed oracle `parityClose T q := parityCloseAux T q.length q`. -/
def parityClose (T : Word → Bool) (q : Word) : Bool :=
  parityCloseAux T q.length q

/-- Tag-1 evaluation of `parityClose T`. -/
@[simp] theorem parityClose_true (T : Word → Bool) (u : Word) :
    parityClose T (true :: u) = T u := rfl

/-- Empty-word evaluation of `parityClose T`. -/
@[simp] theorem parityClose_nil (T : Word → Bool) :
    parityClose T [] = false := rfl

/-- Unfolding identity for `parityClose T (false :: rest)`. -/
theorem parityClose_false (T : Word → Bool) (rest : Word) :
    parityClose T (false :: rest) =
      match decodePadSqTag0 (false :: rest) with
      | none => false
      | some w =>
          match decodeOracleCNF w with
          | none => false
          | some φ =>
              if φ.isWellFormed then
                (allBitvecs φ.numVars).foldl
                  (fun acc σ => xor acc (φ.evalWord (parityClose T) σ)) false
              else false := by
  have hall_eq : ∀ (gs : List OracleGuard) (f₁ f₂ : OracleGuard → Bool),
      (∀ g ∈ gs, f₁ g = f₂ g) → gs.all f₁ = gs.all f₂ := by
    intro gs f₁ f₂ h; induction gs with
    | nil => rfl
    | cons g tl ih =>
        simp only [List.all_cons, h g (List.mem_cons_self ..),
          ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
  simp only [parityClose, List.length_cons, parityCloseAux]
  cases hdp : decodePadSqTag0 (false :: rest) with
  | none => rfl
  | some w =>
      dsimp only
      cases hcnf : decodeOracleCNF w with
      | none => rfl
      | some φ =>
          dsimp only
          by_cases hwf : φ.isWellFormed = true
          · simp only [hwf, ↓reduceIte]
            have hwlt := decodePadSqTag0_length_lt hdp
            have hfev : ∀ σ : Word,
                φ.evalWord (parityCloseAux T rest.length) σ = φ.evalWord (parityClose T) σ := by
              intro σ; simp only [OracleCNF.evalWord]; congr 1
              apply hall_eq; intro g hg
              simp only [OracleGuard.evalWord]
              split
              · congr 1
                have hglt := lt_trans (decodeOracleCNF_guard_length_lt hcnf g hg) hwlt
                rw [← List.length_map (f := fun qb => qb.evalWord σ)] at hglt
                simp only [List.length_cons] at hglt
                exact parityCloseAux_eq_of_le T rest.length _ _ (by omega) le_rfl
              · rfl
            congr 1; funext acc σ; rw [hfev σ]
          · have hf : φ.isWellFormed = false := Bool.eq_false_iff.mpr hwf
            simp [hf]

/-- Tag-0 `padSqTag0` evaluation of `parityClose T` computes `paritySat (parityClose T)` exactly. -/
theorem parityClose_padSqTag0 (T : Word → Bool) (w : Word) :
    parityClose T (padSqTag0 w) = paritySat (parityClose T) w := by
  change parityClose T (false :: _) = _
  rw [parityClose_false]
  have hdp : decodePadSqTag0 (padSqTag0 w) = some w := decodePadSqTag0_padSqTag0 w
  change (match decodePadSqTag0 (padSqTag0 w) with | none => _ | some _ => _) = _
  rw [hdp]; dsimp only; unfold paritySat; cases decodeOracleCNF w <;> rfl

/-- Locality of `parityClose`: `parityClose T q` depends only on `T u` for words `u` strictly
shorter than `q`. -/
theorem parityClose_congr_lt {T₁ T₂ : Word → Bool} :
    ∀ (n : Nat) (q : Word), q.length ≤ n →
      (∀ u : Word, u.length < q.length → T₁ u = T₂ u) →
      parityClose T₁ q = parityClose T₂ q := by
  have hall_eq : ∀ (gs : List OracleGuard) (f₁ f₂ : OracleGuard → Bool),
      (∀ g ∈ gs, f₁ g = f₂ g) → gs.all f₁ = gs.all f₂ := by
    intro gs f₁ f₂ h; induction gs with
    | nil => rfl
    | cons g tl ih =>
        simp only [List.all_cons, h g (List.mem_cons_self ..),
          ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
  intro n; induction n with
  | zero =>
      intro q hlen _
      cases q with
      | nil => simp
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro q hlen hagree
      cases q with
      | nil => simp
      | cons b rest =>
          cases b with
          | true =>
              simp only [parityClose_true]
              exact hagree rest (by simp)
          | false =>
              rw [parityClose_false, parityClose_false]
              cases hdp : decodePadSqTag0 (false :: rest) with
              | none => rfl
              | some w =>
                  dsimp only
                  cases hcnf : decodeOracleCNF w with
                  | none => rfl
                  | some φ =>
                      dsimp only
                      by_cases hwf : φ.isWellFormed = true
                      · simp only [hwf, ↓reduceIte]
                        have hcongr_ev : ∀ σ : Word,
                            φ.evalWord (parityClose T₁) σ = φ.evalWord (parityClose T₂) σ := by
                          intro σ
                          simp only [OracleCNF.evalWord]
                          congr 1
                          apply hall_eq; intro g hg
                          simp only [OracleGuard.evalWord]
                          split
                          · congr 1
                            have hglt : (g.query.map (fun qb => qb.evalWord σ)).length < (false :: rest).length := by
                              rw [List.length_map]
                              exact lt_trans (decodeOracleCNF_guard_length_lt hcnf g hg)
                                (decodePadSqTag0_length_lt hdp)
                            exact ih _ (by omega) (fun u hu => hagree u (lt_trans hu hglt))
                          · rfl
                        congr 1; funext acc σ; rw [hcongr_ev σ]
                      · have hf : φ.isWellFormed = false := Bool.eq_false_iff.mpr hwf
                        simp [hf]

/-- Exact assignment-count characterization of `paritySat` on well-formed `OracleCNF` formulas
satisfying `isPromiseUSAT`: `paritySat A (encodeOracleCNF φ) = φ.satBool A`. -/
theorem paritySat_eq_satBool_of_promiseUSAT (A : Oracle) (φ : OracleCNF)
    (hwf : φ.isWellFormed = true) (hprom : φ.isPromiseUSAT A) :
    paritySat A (encodeOracleCNF φ) = φ.satBool A := by
  simp only [paritySat, decodeOracleCNF_encodeOracleCNF, hwf, ↓reduceIte, foldl_xor_eq_odd_countP]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, OracleCNF.satBool_eq_true_iff]
  rcases hprom with ⟨σStar, hσStar, huniq⟩ | hunsat
  · have hfilt : (allBitvecs φ.numVars).filter (fun w => φ.evalWord A w) = [assignToWord σStar] := by
      have hmem : assignToWord σStar ∈ (allBitvecs φ.numVars).filter (fun w => φ.evalWord A w) := by
        rw [List.mem_filter]
        exact ⟨mem_allBitvecs_iff.mpr (assignToWord_length σStar), hσStar⟩
      have hnd : ((allBitvecs φ.numVars).filter (fun w => φ.evalWord A w)).Nodup :=
        (allBitvecs_nodup φ.numVars).filter _
      have hall : ∀ w ∈ (allBitvecs φ.numVars).filter (fun w => φ.evalWord A w),
          w = assignToWord σStar := by
        intro w hw
        rw [List.mem_filter] at hw
        have hlen := mem_allBitvecs_iff.mp hw.1
        have hev : φ.eval A (wordToAssign φ.numVars w) = true := by
          rw [OracleCNF.eval_wordToAssign A φ hwf w]; exact hw.2
        have heq := huniq _ hev
        rw [← heq]
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi₁ hi₂
          simp only [assignToWord, wordToAssign, List.getElem_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi₁, Option.getD_some]
      cases hfl : (allBitvecs φ.numVars).filter (fun w => φ.evalWord A w) with
      | nil => rw [hfl] at hmem; cases hmem
      | cons x xs =>
          have hx : x = assignToWord σStar := hall x (by rw [hfl]; simp)
          subst hx
          cases xs with
          | nil => rfl
          | cons y ys =>
              have hy : y = assignToWord σStar := hall y (by rw [hfl]; simp)
              subst hy
              rw [hfl, List.nodup_cons] at hnd
              exact absurd (List.mem_cons_self ..) hnd.1
    have hcnt : (allBitvecs φ.numVars).countP (fun w => φ.evalWord A w) = 1 := by
      rw [List.countP_eq_length_filter, hfilt]; rfl
    rw [hcnt]
    exact ⟨fun _ => ⟨σStar, hσStar⟩, fun _ => ⟨0, rfl⟩⟩
  · have hcnt : (allBitvecs φ.numVars).countP (fun w => φ.evalWord A w) = 0 := by
      rw [List.countP_eq_zero]
      intro w hw hev
      have hsat : φ.sat A := ⟨wordToAssign φ.numVars w, by
        rw [OracleCNF.eval_wordToAssign A φ hwf w]; exact hev⟩
      exact hunsat hsat
    rw [hcnt]
    exact ⟨fun ⟨k, hk⟩ => by omega, fun hsat => absurd hsat hunsat⟩

/-- **Unconditional `H6` Closure (`H6Oracle_parityClose`):**
For every Tag-1 table `T : Word → Bool`, `PromiseUSAT^{parityClose T} ∈ P^{parityClose T}` holds
via a single Tag-0 query `padSqTag0`. -/
theorem H6Oracle_parityClose (T : Word → Bool) : H6Oracle (parityClose T) := by
  let P : OracleProg := .seq (.prim .padSqTag0Op) .oracleQuery
  refine ⟨P, 20, 2, fun φ hwf hprom => ?_⟩
  set w := encodeOracleCNF φ
  have hplen : (padSqTag0 w).length = 2 * w.length + 2 + (w.length + 2) ^ 2 := by
    simp [padSqTag0, encodePrefixed_length]; omega
  have hr1 : RunsTo (.prim .padSqTag0Op) (parityClose T) w
      ((padSqTag0 w).length + w.length + 1) (padSqTag0 w) :=
    RunsTo.prim_eq .padSqTag0Op (parityClose T) w (padSqTag0 w) rfl le_rfl
  have hr2 : RunsTo .oracleQuery (parityClose T) (padSqTag0 w)
      ((padSqTag0 w).length + 1) [parityClose T (padSqTag0 w)] := by
    refine ⟨⟨[parityClose T (padSqTag0 w)], 0, [padSqTag0 w]⟩, ?_, rfl⟩
    simp [OracleProg.run]
  have hfuel : ((padSqTag0 w).length + w.length + 1) + ((padSqTag0 w).length + 1) ≤
      20 * (w.length + 1) ^ 2 := by
    rw [hplen]; nlinarith
  obtain ⟨r, hr, ho⟩ := hr1.seq hr2 hfuel
  refine ⟨r, hr, ho.trans ?_⟩
  rw [parityClose_padSqTag0, paritySat_eq_satBool_of_promiseUSAT (parityClose T) φ hwf hprom]

/-- Flips Tag-1 oracle `T` on the injective finite family of words `B : Fin M → Word` selected by
bitvector `x : Fin M → Bool`. -/
def flipT (T : Word → Bool) {M : Nat} (B : Fin M → Word) (x : Fin M → Bool) (u : Word) : Bool :=
  xor (T u) (decide (∃ i : Fin M, B i = u ∧ x i = true))

/-- Evaluating `flipT` at the all-`false` vector recovers `T` identically. -/
@[simp] theorem flipT_zero (T : Word → Bool) {M : Nat} (B : Fin M → Word) :
    flipT T B (fun _ => false) = T := by
  funext u; simp [flipT]

/-- For an injective block `B : Fin M → Word`, `flipT T B · u` has `𝔽₂`-degree at most `1`. -/
theorem hasDegLe_flipT (T : Word → Bool) {M : Nat} (B : Fin M → Word)
    (hB : Function.Injective B) (u : Word) :
    HasDegLe M 1 (fun x => flipT T B x u) := by
  by_cases hex : ∃ i : Fin M, B i = u
  · rcases hex with ⟨i, rfl⟩
    have heq : (fun x : Fin M → Bool => flipT T B x (B i)) = fun x => xor (T (B i)) (x i) := by
      funext x; simp only [flipT]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hxj⟩; rw [hB hj] at hxj; exact hxj
      · intro hxi; exact ⟨i, rfl, hxi⟩
    rw [heq]
    have h := hasDegLe_xor (hasDegLe_const M (T (B i))) (hasDegLe_coord i)
    simpa using h
  · have heq : (fun x : Fin M → Bool => flipT T B x u) = fun _ => T u := by
      funext x; simp only [flipT]
      have hno : ¬ ∃ i : Fin M, B i = u ∧ x i = true := fun ⟨i, hi, _⟩ => hex ⟨i, hi⟩
      simp [hno]
    rw [heq]
    exact hasDegLe_mono (by omega) (hasDegLe_const M (T u))

/-- **Linear `𝔽₂`-Degree Bound for Parity-Closed Oracles (`parityClose_poly_deg`):**
For every base Tag-1 table `T`, injective block `B : Fin M → Word`, and query word `q`, the truth
value `x ↦ parityClose (flipT T B x) q` is represented by an `𝔽₂` multilinear polynomial of degree
at most `q.length`. -/
theorem parityClose_poly_deg (T : Word → Bool) {M : Nat} (B : Fin M → Word)
    (hB : Function.Injective B) :
    ∀ (n : Nat) (q : Word), q.length ≤ n →
      HasDegLe M q.length (fun x : Fin M → Bool => parityClose (flipT T B x) q) := by
  intro n; induction n with
  | zero =>
      intro q hlen
      cases q with
      | nil =>
          simpa using hasDegLe_const M false
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro q hlen
      cases q with
      | nil => simpa using hasDegLe_const M false
      | cons b rest =>
          cases b with
          | true =>
              simpa [parityClose_true] using
                hasDegLe_mono (by simp : 1 ≤ (true :: rest).length) (hasDegLe_flipT T B hB rest)
          | false =>
              cases hdp : decodePadSqTag0 (false :: rest) with
              | none =>
                  have heq : (fun x => parityClose (flipT T B x) (false :: rest)) = fun _ => false := by
                    funext x; rw [parityClose_false]; simp [hdp]
                  rw [heq]
                  exact hasDegLe_mono (Nat.zero_le _) (hasDegLe_const M false)
              | some w =>
                  cases hcnf : decodeOracleCNF w with
                  | none =>
                      have heq : (fun x => parityClose (flipT T B x) (false :: rest)) = fun _ => false := by
                        funext x; rw [parityClose_false]; simp [hdp, hcnf]
                      rw [heq]
                      exact hasDegLe_mono (Nat.zero_le _) (hasDegLe_const M false)
                  | some φ =>
                      by_cases hwf : φ.isWellFormed = true
                      · have hwlt : w.length < (false :: rest).length := decodePadSqTag0_length_lt hdp
                        have heq : (fun x => parityClose (flipT T B x) (false :: rest)) =
                            fun x => (allBitvecs φ.numVars).foldl
                              (fun acc σ => xor acc (φ.evalWord (parityClose (flipT T B x)) σ)) false := by
                          funext x
                          rw [parityClose_false]
                          simp only [hdp, hcnf, hwf, ↓reduceIte]
                        rw [heq]
                        apply hasDegLe_mono (le_of_lt hwlt)
                        apply hasDegLe_list_xor (allBitvecs φ.numVars)
                          (fun σ x => φ.evalWord (parityClose (flipT T B x)) σ)
                        intro σ _
                        have hsum_q : (φ.guards.map (fun g => g.query.length)).sum ≤ w.length := by
                          have hb := (decodeOracleCNF_size_bounds hcnf).2
                          have haux : ∀ gs : List OracleGuard,
                              2 * (gs.map (fun g => g.query.length)).sum ≤
                                (gs.map (fun g => 2 * g.query.length + 2)).sum := by
                            intro gs; induction gs with
                            | nil => simp
                            | cons g tl ihg => simp only [List.map_cons, List.sum_cons]; omega
                          have := haux φ.guards; omega
                        apply hasDegLe_mono hsum_q
                        have hcl_const : HasDegLe M 0 (fun _ => φ.clauses.all (fun c => c.evalWord σ)) :=
                          hasDegLe_const M _
                        have hgs : HasDegLe M (φ.guards.map (fun g => g.query.length)).sum
                            (fun x => φ.guards.all (fun g => g.evalWord (parityClose (flipT T B x)) σ)) := by
                          apply hasDegLe_list_all φ.guards (fun g => g.query.length)
                            (fun g x => g.evalWord (parityClose (flipT T B x)) σ)
                          intro g hg
                          by_cases hact : g.guardVars.all (fun v => σ.getD v false) = true
                          · have hglt : (g.query.map (fun qb => qb.evalWord σ)).length ≤ n := by
                              rw [List.length_map]
                              have := lt_trans (decodeOracleCNF_guard_length_lt hcnf g hg) hwlt
                              omega
                            have hdeg_q := ih (g.query.map (fun qb => qb.evalWord σ)) hglt
                            rw [List.length_map] at hdeg_q
                            cases hexp : g.expected with
                            | true =>
                                have hge : (fun x => g.evalWord (parityClose (flipT T B x)) σ) =
                                    fun x => parityClose (flipT T B x) (g.query.map (fun qb => qb.evalWord σ)) := by
                                  funext x
                                  simp only [OracleGuard.evalWord, hact, hexp, ↓reduceIte, beq_true]
                                rw [hge]; exact hdeg_q
                            | false =>
                                have hge : (fun x => g.evalWord (parityClose (flipT T B x)) σ) =
                                    fun x => !parityClose (flipT T B x) (g.query.map (fun qb => qb.evalWord σ)) := by
                                  funext x
                                  simp only [OracleGuard.evalWord, hact, hexp, ↓reduceIte, beq_false]
                                rw [hge]; exact hasDegLe_not hdeg_q
                          · have hactf : g.guardVars.all (fun v => σ.getD v false) = false :=
                              Bool.eq_false_iff.mpr hact
                            have hge : (fun x => g.evalWord (parityClose (flipT T B x)) σ) = fun _ => true := by
                              funext x
                              simp only [OracleGuard.evalWord, hactf, Bool.false_eq_true, ↓reduceIte]
                            rw [hge]; exact hasDegLe_mono (Nat.zero_le _) (hasDegLe_const M true)
                        have hcomb := hasDegLe_and hcl_const hgs
                        simpa [OracleCNF.evalWord] using hcomb
                      · have hf : φ.isWellFormed = false := Bool.eq_false_iff.mpr hwf
                        have heq : (fun x => parityClose (flipT T B x) (false :: rest)) = fun _ => false := by
                          funext x; rw [parityClose_false]; simp [hdp, hcnf, hf]
                        rw [heq]
                        exact hasDegLe_mono (Nat.zero_le _) (hasDegLe_const M false)

/-- Fixed-width `n`-bit binary encoding of a natural number `i` (least-significant bit first). -/
def bitsFixed : Nat → Nat → Word
  | 0, _ => []
  | n + 1, i => decide (i % 2 = 1) :: bitsFixed n (i / 2)

/-- `bitsFixed n i` always has exact length `n`. -/
@[simp] theorem bitsFixed_length (n i : Nat) : (bitsFixed n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bitsFixed, ih]

/-- `bitsFixed n` is injective on `{0, …, 2^n - 1}`. -/
theorem bitsFixed_inj {n i j : Nat} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : bitsFixed n i = bitsFixed n j) : i = j := by
  induction n generalizing i j with
  | zero => simp at hi hj; omega
  | succ n ih =>
      simp only [bitsFixed, List.cons.injEq] at h
      have hdiv : i / 2 = j / 2 := ih (by rw [pow_succ'] at hi; omega) (by rw [pow_succ'] at hj; omega) h.2
      have hmod : i % 2 = j % 2 := by
        have hm := congrArg (fun b => if b then 1 else 0) h.1
        rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;> simp_all
      omega

/-- Stage-`s` test formula `stageForm L n i`: has `n` variables `u ∈ {0, 1}^n`, zero clauses, and
one unconditional oracle guard asserting `A (true :: 0^L ++ bitsFixed n i ++ u) = true`. -/
def stageForm (L n i : Nat) : OracleCNF :=
  { numVars := n
    clauses := []
    guards := [{
      guardVars := []
      query := QueryBit.const true ::
        (List.replicate L (QueryBit.const false) ++
         (bitsFixed n i).map QueryBit.const ++
         (List.range n).map QueryBit.var)
      expected := true }] }

/-- `stageForm L n i` is always well-formed. -/
@[simp] theorem stageForm_isWellFormed (L n i : Nat) : (stageForm L n i).isWellFormed = true := by
  simp [stageForm, OracleCNF.isWellFormed]

/-- Tag-1 suffix word queried by `stageForm L n i` on assignment word `u`. -/
def stageSuffix (L n i : Nat) (u : Word) : Word :=
  List.replicate L false ++ bitsFixed n i ++ u

/-- Length of `stageSuffix L n i u` is `L + n + u.length`. -/
@[simp] theorem stageSuffix_length (L n i : Nat) (u : Word) :
    (stageSuffix L n i u).length = L + n + u.length := by
  simp [stageSuffix]; omega

/-- Exact satisfiability characterization of `stageForm L n i` under oracle `A`. -/
theorem stageForm_sat_iff (A : Oracle) (L n i : Nat) :
    (stageForm L n i).sat A ↔
      ∃ u : Word, u.length = n ∧ A (true :: stageSuffix L n i u) = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    set u := assignToWord σ
    have hulen : u.length = n := assignToWord_length σ
    refine ⟨u, hulen, ?_⟩
    simp only [OracleCNF.eval] at hσ
    change (stageForm L n i).evalWord A u = true at hσ
    simp only [OracleCNF.evalWord, stageForm, OracleGuard.evalWord,
      List.all_nil, List.all_cons, List.map_cons, List.map_append, List.map_map,
      Bool.true_and, Bool.and_true, ↓reduceIte, beq_iff_eq] at hσ
    have h1 : (List.replicate L (QueryBit.const false)).map (fun qb => qb.evalWord u) =
        List.replicate L false := by simp [QueryBit.evalWord]
    have h2 : (bitsFixed n i).map ((fun qb => qb.evalWord u) ∘ QueryBit.const) =
        bitsFixed n i := by simp [Function.comp_def, QueryBit.evalWord]
    have h3 : (List.range n).map ((fun qb => qb.evalWord u) ∘ QueryBit.var) = u := by
      apply List.ext_getElem
      · simp [hulen]
      · intro j hj₁ hj₂
        simp [Function.comp_def, QueryBit.evalWord, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj₂]
    rw [h1, h2, h3] at hσ
    simpa [stageSuffix, QueryBit.evalWord, List.append_assoc] using hσ
  · rintro ⟨u, hlen, hAu⟩
    refine ⟨wordToAssign n u, ?_⟩
    have haw : assignToWord (wordToAssign n u) = u := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj₁ hj₂
        simp only [assignToWord, wordToAssign, List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj₂, Option.getD_some]
    simp only [OracleCNF.eval, OracleCNF.evalWord, stageForm, OracleGuard.evalWord,
      List.all_nil, List.all_cons, List.map_cons, List.map_append, List.map_map,
      Bool.true_and, Bool.and_true, ↓reduceIte, beq_iff_eq]
    have h1 : (List.replicate L (QueryBit.const false)).map (fun qb => qb.evalWord u) =
        List.replicate L false := by simp [QueryBit.evalWord]
    have h2 : (bitsFixed n i).map ((fun qb => qb.evalWord u) ∘ QueryBit.const) =
        bitsFixed n i := by simp [Function.comp_def, QueryBit.evalWord]
    have h3 : (List.range n).map ((fun qb => qb.evalWord u) ∘ QueryBit.var) = u := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj₁ hj₂
        simp [Function.comp_def, QueryBit.evalWord, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj₂]
    rw [haw, h1, h2, h3]
    simpa [stageSuffix, QueryBit.evalWord, List.append_assoc] using hAu

/-- Exact encoded length of `encodeOracleCNF (stageForm L n i)` as an affine function of `L`
completely independent of the block index `i`. -/
theorem stageForm_encode_length (L n i : Nat) :
    (encodeOracleCNF (stageForm L n i)).length =
      (encodeOracleCNF (stageForm 0 n 0)).length + 24 * L := by
  let qList : Nat → Nat → List QueryBit := fun L' i' =>
    QueryBit.const true ::
      (List.replicate L' (QueryBit.const false) ++
       (bitsFixed n i').map QueryBit.const ++
       (List.range n).map QueryBit.var)
  have hq : ∀ (L' i' : Nat),
      (encodeWordList ((qList L' i').map encodeQueryBit)).length =
        (encodeWordList ((qList 0 0).map encodeQueryBit)).length + 6 * L' := by
    intro L' i'
    have hlen_bits : ∀ w : Word,
        (encodeWordList (w.map (fun b => encodeQueryBit (.const b)))).length = 6 * w.length + 1 := by
      intro w; induction w with
      | nil => rfl
      | cons b tl iht =>
          simp only [List.map_cons, encodeWordList, List.length_append, encodePrefixed_length,
            encodeQueryBit, List.length_cons, List.length_nil] at iht ⊢
          omega
    have hwl_app : ∀ (xs ys : List Word),
        (encodeWordList (xs ++ ys)).length + 1 =
          (encodeWordList xs).length + (encodeWordList ys).length := by
      intro xs ys; induction xs with
      | nil => simp [encodeWordList]; omega
      | cons x tl iht =>
          simp only [List.cons_append, encodeWordList, List.length_append, List.length_cons] at iht ⊢; omega
    have h1 := hwl_app
      ([encodeQueryBit (.const true)] ++ (List.replicate L' (QueryBit.const false)).map encodeQueryBit ++
        ((bitsFixed n i').map QueryBit.const).map encodeQueryBit)
      (((List.range n).map QueryBit.var).map encodeQueryBit)
    have h2 := hwl_app
      ([encodeQueryBit (.const true)] ++ (List.replicate 0 (QueryBit.const false)).map encodeQueryBit ++
        ((bitsFixed n 0).map QueryBit.const).map encodeQueryBit)
      (((List.range n).map QueryBit.var).map encodeQueryBit)
    have h3 : (encodeWordList ([encodeQueryBit (.const true)] ++
        (List.replicate L' (QueryBit.const false)).map encodeQueryBit ++
        ((bitsFixed n i').map QueryBit.const).map encodeQueryBit)).length =
        6 * (1 + L' + n) + 1 := by
      have hm : [encodeQueryBit (.const true)] ++
          (List.replicate L' (QueryBit.const false)).map encodeQueryBit ++
          ((bitsFixed n i').map QueryBit.const).map encodeQueryBit =
          (true :: (List.replicate L' false ++ bitsFixed n i')).map (fun b => encodeQueryBit (.const b)) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, hlen_bits]; simp; omega
    have h4 : (encodeWordList ([encodeQueryBit (.const true)] ++
        (List.replicate 0 (QueryBit.const false)).map encodeQueryBit ++
        ((bitsFixed n 0).map QueryBit.const).map encodeQueryBit)).length =
        6 * (1 + 0 + n) + 1 := by
      have hm : [encodeQueryBit (.const true)] ++
          (List.replicate 0 (QueryBit.const false)).map encodeQueryBit ++
          ((bitsFixed n 0).map QueryBit.const).map encodeQueryBit =
          (true :: (List.replicate 0 false ++ bitsFixed n 0)).map (fun b => encodeQueryBit (.const b)) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, hlen_bits]; simp; omega
    simp only [qList, List.map_cons, List.map_append] at h1 h2 ⊢
    rw [show encodeQueryBit (.const true) :: ((List.map encodeQueryBit (List.replicate L' (.const false)) ++
          List.map encodeQueryBit (List.map QueryBit.const (bitsFixed n i'))) ++
          List.map encodeQueryBit (List.map QueryBit.var (List.range n))) =
        ([encodeQueryBit (.const true)] ++ List.map encodeQueryBit (List.replicate L' (.const false)) ++
          List.map encodeQueryBit (List.map QueryBit.const (bitsFixed n i'))) ++
          List.map encodeQueryBit (List.map QueryBit.var (List.range n)) by simp]
    rw [show encodeQueryBit (.const true) :: ((List.map encodeQueryBit (List.replicate 0 (.const false)) ++
          List.map encodeQueryBit (List.map QueryBit.const (bitsFixed n 0))) ++
          List.map encodeQueryBit (List.map QueryBit.var (List.range n))) =
        ([encodeQueryBit (.const true)] ++ List.map encodeQueryBit (List.replicate 0 (.const false)) ++
          List.map encodeQueryBit (List.map QueryBit.const (bitsFixed n 0))) ++
          List.map encodeQueryBit (List.map QueryBit.var (List.range n)) by simp]
    omega
  have hqL := hq L i
  simp only [encodeOracleCNF, encodeOracleGuard, stageForm, qList, List.map_nil, List.map_cons,
    encodeWordList, pairWord_length, encodePrefixed_length, List.length_append,
    List.length_cons, List.length_nil] at hqL ⊢
  omega

/-- Encoded length of `encodeOracleCNF (stageForm 0 n 0)` is bounded quadratically by
`120 * (n + 1) ^ 2`. -/
theorem stageForm_zero_encode_le (n : Nat) :
    (encodeOracleCNF (stageForm 0 n 0)).length ≤ 120 * (n + 1) ^ 2 := by
  have hb := encodeOracleCNF_length_le_of_wellFormed (stageForm 0 n 0) (stageForm_isWellFormed 0 n 0)
  have hnum : (stageForm 0 n 0).numVars = n := rfl
  have hcl : (stageForm 0 n 0).clauses = [] := rfl
  have hgs : ((stageForm 0 n 0).guards.map (fun g => g.guardVars.length + g.query.length)).sum = 2 * n + 1 := by
    simp [stageForm]; omega
  have hglen : (stageForm 0 n 0).guards.length = 1 := rfl
  rw [hnum, hcl, hglen, hgs] at hb
  simp only [List.length_nil, List.map_nil, List.sum_nil] at hb
  nlinarith

/-- List of `m` encoded stage formulas `[encodeOracleCNF (stageForm L n 0), …, stageForm L n (m-1)]`. -/
def stageForms (L n m : Nat) : List Word :=
  (List.range m).map (fun i => encodeOracleCNF (stageForm L n i))

/-- Exact affine length formula for `encodeWordList (stageForms L n m)`: adding `1` to `L` adds
exactly `48 * m` bits. -/
theorem stageForms_encode_length (L n m : Nat) :
    (encodeWordList (stageForms L n m)).length =
      (encodeWordList (stageForms 0 n m)).length + 48 * m * L := by
  have haux : ∀ xs : List Nat,
      (encodeWordList (xs.map (fun i => encodeOracleCNF (stageForm L n i)))).length =
        (encodeWordList (xs.map (fun i => encodeOracleCNF (stageForm 0 n i)))).length +
          48 * xs.length * L := by
    intro xs; induction xs with
    | nil => simp [encodeWordList]
    | cons i tl iht =>
        simp only [List.map_cons, encodeWordList, List.length_append, encodePrefixed_length,
          List.length_cons, stageForm_encode_length L n i, stageForm_encode_length 0 n i] at iht ⊢
        have hm : 48 * (tl.length + 1) * L = 48 * tl.length * L + 48 * L := by ring
        omega
  simpa [stageForms] using haux (List.range m)

/-- Upper bound on `(encodeWordList (stageForms 0 n m)).length`. -/
theorem stageForms_zero_encode_le (n m : Nat) :
    (encodeWordList (stageForms 0 n m)).length ≤ m * (240 * (n + 1) ^ 2 + 2) + 1 := by
  have hu := encodeWordList_length_le_of_uniform (stageForms 0 n m) (120 * (n + 1) ^ 2) (by
    intro w hw; simp only [stageForms, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, _, rfl⟩
    rw [stageForm_encode_length 0 n i]; simpa using stageForm_zero_encode_le n)
  have hmul : 2 * (120 * (n + 1) ^ 2) + 2 = 240 * (n + 1) ^ 2 + 2 := by ring
  rw [hmul] at hu; simpa [stageForms] using hu

/-- Exponential dominates every polynomial of arbitrary degree `d`: for all `prevBound B d : Nat`,
there exists `n > prevBound` with `B * (n + 1) ^ d < 2 ^ n`. -/
theorem exists_exp_gt_poly (prevBound B d : Nat) :
    ∃ n : Nat, prevBound < n ∧ B * (n + 1) ^ d < 2 ^ n := by
  have h2k : ∀ k : Nat, 1 ≤ k → 2 * k ≤ 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
            have h1 := ih (by omega)
            rw [pow_succ']; omega
  let k := max 4 (B + d + prevBound + 3)
  let n := (d + 2) * 2 ^ k
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h2k_ge : 2 * k ≤ 2 ^ k := h2k k hk1
  have hn_gt : prevBound < n := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ (d + 2) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [n, k] at *; omega
  have hnp1 : n + 1 ≤ 2 ^ (2 * k) := by
    have hd_lt : d + 3 ≤ 2 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      dsimp only [k] at *; omega
    have h1 : n + 1 ≤ (d + 3) * 2 ^ k := by
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      dsimp only [n]; nlinarith only [hpos]
    calc n + 1 ≤ (d + 3) * 2 ^ k := h1
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hd_lt
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hB_lt : B < 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    dsimp only [k] at *; omega
  have hpow_le : k + 2 * k * d ≤ n := by
    calc k + 2 * k * d ≤ 2 * k + 2 * k * d := by omega
      _ = (d + 1) * (2 * k) := by ring
      _ ≤ (d + 2) * 2 ^ k := Nat.mul_le_mul (by omega) h2k_ge
      _ = n := rfl
  refine ⟨n, hn_gt, ?_⟩
  calc B * (n + 1) ^ d
      < 2 ^ k * (n + 1) ^ d := Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (Nat.succ_pos n))
    _ ≤ 2 ^ k * (2 ^ (2 * k)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnp1 d)
    _ = 2 ^ (k + 2 * k * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hpow_le

/-- Exponential dominates every degree-4 polynomial: for any `a b : Nat`, there exists `K ≥ 10` such
that `a * (K + 1) ^ 4 + b < 2 ^ K`. -/
theorem exists_exp_gt_poly4 (a b : Nat) : ∃ K : Nat, 10 ≤ K ∧ a * (K + 1) ^ 4 + b < 2 ^ K := by
  obtain ⟨K, hK10, hlt⟩ := exists_exp_gt_poly 10 (a + b + 1) 4
  refine ⟨K, by omega, ?_⟩
  have h1 : 1 ≤ (K + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos K)
  have hle : a * (K + 1) ^ 4 + b ≤ (a + b + 1) * (K + 1) ^ 4 := by nlinarith only [h1]
  exact lt_of_le_of_lt hle hlt

/-- Shared stage parameter calibration for `InPMcLogOracle` diagonalization (`stageH5DiagStep` and
`stagePlainH5DiagStep`): chooses `(K, L, m, n)` with `xs := stageForms L n m` of exact cardinality
`c₀ * Nat.log 2 (N + 2) + d₀ + 1`, padding `L ≥ prevBound + 2`, `m < 2 ^ n`, and
`T_s ^ 2 + T_s + 1 < 2 ^ n` where `T_s = c * (N + 1) ^ d`. -/
theorem stageForms_choose_params (prevBound c₀ d₀ c d : Nat) :
    ∃ L m n : Nat,
      let xs := stageForms L n m
      let N := (encodeWordList xs).length
      let T_s := c * (N + 1) ^ d
      1 ≤ m ∧ prevBound + 2 ≤ L ∧ xs.length = c₀ * Nat.log 2 (N + 2) + d₀ + 1 ∧
      m < 2 ^ n ∧ T_s ^ 2 + T_s + 1 < 2 ^ n := by
  let aPoly := (c₀ + d₀ + 2) * (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 48 * (prevBound + 4) + 100)
  obtain ⟨K, _, hKexp⟩ := exists_exp_gt_poly4 aPoly (c₀ + d₀ + 2 * c + 4 * d + prevBound + 100)
  let m := c₀ * K + d₀ + 1
  let n := (2 * d + 1) * K + 4 * d + 2 * c + 20
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hm_le : m ≤ (c₀ + d₀ + 2) * (K + 1) := by dsimp only [m]; nlinarith
  have hn_le : n + 1 ≤ (2 * d + 4 * d + 2 * c + 26) * (K + 1) := by dsimp only [n]; nlinarith
  have hN0_le : (encodeWordList (stageForms 0 n m)).length + 2 + 48 * m * (prevBound + 3) < 2 ^ K := by
    have h0 := stageForms_zero_encode_le n m
    have h1 : (n + 1) ^ 2 ≤ (2 * d + 4 * d + 2 * c + 26) ^ 2 * (K + 1) ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn_le 2
    have hK1 : 1 ≤ K + 1 := by omega
    have hK4 : (K + 1) ^ 3 ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right hK1 (by omega)
    have hterm1 : m * (240 * (n + 1) ^ 2 + 2) ≤
        (c₀ + d₀ + 2) * (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 4 := by
      have ha : 240 * (n + 1) ^ 2 + 2 ≤ (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 2 := by
        have := Nat.pow_pos (n := 2) hK1; nlinarith only [h1, this]
      calc m * (240 * (n + 1) ^ 2 + 2)
          ≤ ((c₀ + d₀ + 2) * (K + 1)) * ((240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 2) :=
            Nat.mul_le_mul hm_le ha
        _ = (c₀ + d₀ + 2) * (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 3 := by ring
        _ ≤ (c₀ + d₀ + 2) * (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 4 :=
            Nat.mul_le_mul_left _ hK4
    have hterm2 : 48 * m * (prevBound + 3) ≤
        (c₀ + d₀ + 2) * (48 * (prevBound + 4)) * (K + 1) ^ 4 := by
      have hK14 : K + 1 ≤ (K + 1) ^ 4 := Nat.le_self_pow (by omega) _
      calc 48 * m * (prevBound + 3)
          ≤ 48 * ((c₀ + d₀ + 2) * (K + 1)) * (prevBound + 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 48 hm_le) (by omega)
        _ = (c₀ + d₀ + 2) * (48 * (prevBound + 4)) * (K + 1) := by ring
        _ ≤ (c₀ + d₀ + 2) * (48 * (prevBound + 4)) * (K + 1) ^ 4 := Nat.mul_le_mul_left _ hK14
    have ha_eq : aPoly * (K + 1) ^ 4 =
        (c₀ + d₀ + 2) * (240 * (2 * d + 4 * d + 2 * c + 26) ^ 2 + 2) * (K + 1) ^ 4 +
        (c₀ + d₀ + 2) * (48 * (prevBound + 4)) * (K + 1) ^ 4 +
        (c₀ + d₀ + 2) * 98 * (K + 1) ^ 4 := by dsimp only [aPoly]; ring
    have hcomb : (encodeWordList (stageForms 0 n m)).length + 2 + 48 * m * (prevBound + 3) ≤
        aPoly * (K + 1) ^ 4 + 3 := by
      have h3 : (encodeWordList (stageForms 0 n m)).length ≤ m * (240 * (n + 1) ^ 2 + 2) + 1 := h0
      rw [ha_eq]; omega
    omega
  have h48m_lt : 48 * m < 2 ^ K := by
    have : 48 * m ≤ 48 * m * (prevBound + 3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set N0 := (encodeWordList (stageForms 0 n m)).length
  set S := 48 * m
  have hS_pos : 0 < S := by dsimp only [S]; omega
  set num := 2 ^ K - (N0 + 2) + S - 1
  set L := num / S
  set xs := stageForms L n m
  set N := (encodeWordList xs).length
  have hN_eq : N = N0 + S * L := stageForms_encode_length L n m
  have hL_ge : prevBound + 2 ≤ L := by
    have hmul : S * (prevBound + 2) ≤ num := by
      have h1 : S * (prevBound + 3) = S * (prevBound + 2) + S := by ring
      dsimp only [num, S] at *; omega
    exact (Nat.le_div_iff_mul_le hS_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hN_lo : 2 ^ K ≤ N + 2 := by
    have hdiv : S * L + num % S = num := Nat.div_add_mod num S
    have hmod : num % S < S := Nat.mod_lt num hS_pos
    have hnum : num = 2 ^ K - (N0 + 2) + S - 1 := rfl
    omega
  have hN_hi : N + 2 < 2 ^ (K + 1) := by
    have hdiv : S * L ≤ num := Nat.mul_div_le num S
    have hnum : num = 2 ^ K - (N0 + 2) + S - 1 := rfl
    rw [pow_succ']; omega
  have hlogN : Nat.log 2 (N + 2) = K :=
    (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hN_lo, hN_hi⟩
  have hxs_len : xs.length = c₀ * Nat.log 2 (N + 2) + d₀ + 1 := by
    simp [xs, stageForms, hlogN, m]
  have hm_lt_2n : m < 2 ^ n := by
    have hK_le : K ≤ n := by dsimp only [n]; nlinarith
    exact lt_of_lt_of_le (by omega : m < 2 ^ K) (Nat.pow_le_pow_right (by omega) hK_le)
  let T_s := c * (N + 1) ^ d
  have h2n_big : T_s ^ 2 + T_s + 1 < 2 ^ n := by
    have hc_le : c < 2 ^ c := Nat.lt_two_pow_self
    have hN1_le : N + 1 ≤ 2 ^ (K + 1) := by omega
    have hT_le : T_s ≤ 2 ^ (c + d * (K + 1)) := by
      calc T_s = c * (N + 1) ^ d := rfl
        _ ≤ 2 ^ c * (2 ^ (K + 1)) ^ d := Nat.mul_le_mul (le_of_lt hc_le) (Nat.pow_le_pow_left hN1_le d)
        _ = 2 ^ (c + d * (K + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm (K + 1) d]
    have hsq : T_s ^ 2 ≤ 2 ^ (2 * c + 2 * d * (K + 1)) := by
      calc T_s ^ 2 ≤ (2 ^ (c + d * (K + 1))) ^ 2 := Nat.pow_le_pow_left hT_le 2
        _ = 2 ^ (2 * c + 2 * d * (K + 1)) := by rw [← pow_mul]; congr 1; ring
    have h1 : T_s ≤ 2 ^ (2 * c + 2 * d * (K + 1)) :=
      le_trans hT_le (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h2 : 2 ^ (2 * c + 2 * d * (K + 1)) * 4 ≤ 2 ^ n := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp only [n]; nlinarith)
    have hpos : 1 ≤ 2 ^ (2 * c + 2 * d * (K + 1)) := Nat.pow_pos (by omega)
    omega
  exact ⟨L, m, n, hm_pos, hL_ge, hxs_len, hm_lt_2n, h2n_big⟩

/-- Single-stage diagonalization step against an `InPMcLogOracle` candidate `(G, c₀, d₀, c, d)` on
a parity-closed oracle `parityClose T`: uses Chevalley–Warning over `𝔽₂` to match every bit of
`G`'s output vector while preserving all oracle queries made by `G`. -/
theorem stageH5DiagStep (T : Word → Bool) (prevBound : Nat)
    (G : OracleProg) (c₀ d₀ c d : Nat) :
    ∃ (T' : Word → Bool) (nextBound : Nat),
      prevBound < nextBound ∧
      (∀ u : Word, u.length ≤ prevBound → T' u = T u) ∧
      ∃ xs : List Word,
        let N := (encodeWordList xs).length
        xs.length = c₀ * Nat.log 2 (N + 2) + d₀ + 1 ∧
        ∀ Tfin : Word → Bool, (∀ u : Word, u.length ≤ nextBound → Tfin u = T' u) →
          ¬ (∃ r : RunOut,
              G.run (parityClose Tfin) (encodeWordList xs) (c * (N + 1) ^ d) = some r ∧
              r.output.length = xs.length ∧
              r.output ≠ xs.map (SAT_Oracle (parityClose Tfin))) := by
  obtain ⟨L, m, n, _, hL_ge, hxs_len, hm_lt_2n, h2n_big⟩ :=
    stageForms_choose_params prevBound c₀ d₀ c d
  let xs := stageForms L n m
  let N := (encodeWordList xs).length
  let T_s := c * (N + 1) ^ d
  let suffLen := L + 2 * n
  let T0 : Word → Bool := fun u => if u.length = suffLen then false else T u
  have hT0_agree : ∀ u : Word, u.length ≤ prevBound → T0 u = T u := by
    intro u hu; simp [T0, show u.length ≠ suffLen by dsimp only [suffLen]; omega]
  let nextBound := max (suffLen + 1) T_s + 2
  have hnext_gt : prevBound < nextBound := by dsimp only [nextBound, suffLen]; omega
  cases hrun0 : G.run (parityClose T0) (encodeWordList xs) T_s with
  | none =>
      refine ⟨T0, nextBound, hnext_gt, hT0_agree, xs, hxs_len, fun Tfin hfin ⟨r, hr, _, _⟩ => ?_⟩
      have hback := OracleProg.run_congr G (parityClose Tfin) (parityClose T0)
        (encodeWordList xs) T_s r hr (fun q hq => by
          have hqlt : q.length < T_s := (OracleProg.run_bounds _ _ _ _ r hr).2.2 q hq
          exact parityClose_congr_lt q.length q le_rfl (fun u hu => hfin u (by dsimp only [nextBound]; omega)))
      rw [hrun0] at hback; cases hback
  | some r0 =>
      by_cases hlen0 : r0.output.length = m
      · let Q := r0.queries
        have hQlen : Q.length ≤ T_s := le_trans (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.1 (Nat.sub_le _ _)
        have hQlt : ∀ q ∈ Q, q.length < T_s := (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2
        have hstage_ind : ∀ (j : Nat) (_hj : j ≤ m), ∃ Tj : Word → Bool,
            (∀ u : Word, u.length ≠ suffLen → Tj u = T0 u) ∧
            (∀ i : Nat, j ≤ i → i < m → ∀ u : Word, u.length = n → Tj (stageSuffix L n i u) = false) ∧
            (∀ q ∈ Q, parityClose Tj q = parityClose T0 q) ∧
            (∀ (i : Nat) (hi : i < j),
              (stageForm L n i).sat (parityClose Tj) ↔ r0.output[i]'(by omega) = true) := by
          intro j hj_le; induction j with
          | zero =>
              refine ⟨T0, fun _ _ => rfl, fun i _ _ u hu => ?_, fun _ _ => rfl, fun i hi => by omega⟩
              simp [T0, show (stageSuffix L n i u).length = suffLen by simp [suffLen, hu]; omega]
          | succ j ih =>
              obtain ⟨Tj, hTj_out, hTj_zero, hTj_Q, hTj_sat⟩ := ih (by omega)
              cases hbit : r0.output[j]'(by omega) with
              | false =>
                  refine ⟨Tj, hTj_out, fun i hi1 hi2 u hu => hTj_zero i (by omega) hi2 u hu, hTj_Q,
                    fun i hi => ?_⟩
                  by_cases hij : i < j
                  · exact hTj_sat i hij
                  · have hieq : i = j := by omega
                    have hbi : r0.output[i]'(by omega) = false := by simpa [hieq] using hbit
                    rw [hbi, stageForm_sat_iff]
                    refine ⟨fun ⟨u, hu, hAu⟩ => ?_, fun h => by cases h⟩
                    rw [parityClose_true, hieq, hTj_zero j le_rfl (by omega) u hu] at hAu
                    cases hAu
              | true =>
                  let unq : List Word :=
                    (allBitvecs n).filter (fun u => decide ((true :: stageSuffix L n j u) ∉ Q))
                  have hunq_len : 2 ^ n - T_s ≤ unq.length := by
                    have hpart : (allBitvecs n).length =
                        unq.length +
                          ((allBitvecs n).filter (fun u => decide ((true :: stageSuffix L n j u) ∈ Q))).length := by
                      have haux : ∀ l : List Word,
                          l.length = (l.filter (fun u => decide ((true :: stageSuffix L n j u) ∉ Q))).length +
                            (l.filter (fun u => decide ((true :: stageSuffix L n j u) ∈ Q))).length := by
                        intro l; induction l with
                        | nil => simp
                        | cons a tl ihl =>
                            by_cases hmem : (true :: stageSuffix L n j a) ∈ Q
                            · have h1 : decide ((true :: stageSuffix L n j a) ∉ Q) = false :=
                                decide_eq_false (not_not.mpr hmem)
                              have h2 : decide ((true :: stageSuffix L n j a) ∈ Q) = true :=
                                decide_eq_true hmem
                              simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte,
                                List.length_cons]
                              omega
                            · have h1 : decide ((true :: stageSuffix L n j a) ∉ Q) = true :=
                                decide_eq_true hmem
                              have h2 : decide ((true :: stageSuffix L n j a) ∈ Q) = false :=
                                decide_eq_false hmem
                              simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte,
                                List.length_cons]
                              omega
                      exact haux (allBitvecs n)
                    have hq_le : ((allBitvecs n).filter
                        (fun u => decide ((true :: stageSuffix L n j u) ∈ Q))).length ≤ Q.length := by
                      let mapped := ((allBitvecs n).filter
                        (fun u => decide ((true :: stageSuffix L n j u) ∈ Q))).map
                          (fun u => true :: stageSuffix L n j u)
                      have hnd : mapped.Nodup := by
                        apply List.Nodup.map
                        · intro u₁ u₂ heq
                          simp only [List.cons.injEq, stageSuffix, List.append_assoc,
                            List.append_cancel_left_eq] at heq
                          exact heq.2
                        · exact (allBitvecs_nodup n).filter _
                      have hsub_fs : mapped.toFinset ⊆ Q.toFinset := by
                        intro w hw; rw [List.mem_toFinset] at hw ⊢
                        simp only [mapped, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
                        rcases hw with ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
                      have h1 : mapped.length = mapped.toFinset.card :=
                        (List.toFinset_card_of_nodup hnd).symm
                      have h2 : Q.toFinset.card ≤ Q.length := List.toFinset_card_le Q
                      have h3 : mapped.toFinset.card ≤ Q.toFinset.card := Finset.card_le_card hsub_fs
                      simpa [mapped] using le_trans (le_of_eq h1) (le_trans h3 h2)
                    rw [allBitvecs_length] at hpart; omega
                  let M := unq.length
                  let B : Fin M → Word := fun idx => stageSuffix L n j (unq[idx.val]'idx.isLt)
                  have hB_inj : Function.Injective B := by
                    intro a b hab
                    simp only [B, stageSuffix, List.append_assoc, List.append_cancel_left_eq] at hab
                    have hnd : unq.Nodup := (allBitvecs_nodup n).filter _
                    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
                  let dQ : Fin Q.length → Nat := fun t => (Q[t.val]'t.isLt).length
                  let PQ : Fin Q.length → (Fin M → Bool) → Bool := fun t x =>
                    xor (parityClose (flipT Tj B x) (Q[t.val]'t.isLt))
                      (parityClose Tj (Q[t.val]'t.isLt))
                  have hPQ_deg : ∀ t : Fin Q.length, HasDegLe M (dQ t) (PQ t) := by
                    intro t
                    have h1 := parityClose_poly_deg Tj B hB_inj (Q[t.val]'t.isLt).length _ le_rfl
                    have h2 := hasDegLe_const M (parityClose Tj (Q[t.val]'t.isLt))
                    exact hasDegLe_mono (by omega : max (dQ t) 0 ≤ dQ t) (hasDegLe_xor h1 h2)
                  have hPQ_sum : ∑ t : Fin Q.length, dQ t < M := by
                    have hle : ∑ t : Fin Q.length, dQ t ≤ ∑ _t : Fin Q.length, T_s :=
                      Finset.sum_le_sum fun t _ => le_of_lt (hQlt _ (List.getElem_mem t.isLt))
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hle
                    change ∑ t : Fin Q.length, dQ t ≤ Q.length * T_s at hle
                    have hsq : Q.length * T_s ≤ T_s ^ 2 := by
                      rw [sq]; exact Nat.mul_le_mul_right T_s hQlen
                    have h2n' : T_s ^ 2 + T_s + 1 < 2 ^ n := h2n_big
                    dsimp only [M]; omega
                  have hPQ_zero : ∀ t : Fin Q.length, PQ t (fun _ => false) = false := by
                    intro t; simp [PQ]
                  obtain ⟨xStar, hxnz, hxroots⟩ := chevalley_warning_f2 dQ PQ hPQ_deg hPQ_sum hPQ_zero
                  let Tj1 : Word → Bool := flipT Tj B xStar
                  have hB_in_block : ∀ idx : Fin M,
                      ∃ u : Word, u.length = n ∧ B idx = stageSuffix L n j u := by
                    intro idx
                    have hmem : unq[idx.val]'idx.isLt ∈ unq := List.getElem_mem idx.isLt
                    exact ⟨unq[idx.val]'idx.isLt, mem_allBitvecs_iff.mp (List.mem_filter.mp hmem).1, rfl⟩
                  have hB_other_block : ∀ i' : Nat, i' < m → i' ≠ j → ∀ u : Word, u.length = n →
                      ∀ idx : Fin M, B idx ≠ stageSuffix L n i' u := by
                    intro i' hi' hne u hu idx heq
                    obtain ⟨u0, _, hBeq⟩ := hB_in_block idx
                    rw [hBeq] at heq
                    simp only [stageSuffix, List.append_assoc, List.append_cancel_left_eq] at heq
                    have htake := congrArg (List.take n) heq
                    rw [List.take_left' (bitsFixed_length n j), List.take_left' (bitsFixed_length n i')] at htake
                    exact hne (bitsFixed_inj (lt_trans hi' hm_lt_2n) (lt_trans (by omega) hm_lt_2n) htake.symm)
                  refine ⟨Tj1, ?_, ?_, ?_, ?_⟩
                  · intro u hne
                    have hno : ¬ ∃ idx : Fin M, B idx = u ∧ xStar idx = true := by
                      rintro ⟨idx, rfl, _⟩
                      obtain ⟨u0, hu0, hBeq⟩ := hB_in_block idx
                      rw [hBeq, stageSuffix_length, hu0] at hne
                      exact hne (by dsimp only [suffLen]; omega)
                    simpa [Tj1, flipT, hno] using hTj_out u hne
                  · intro i' hi'1 hi'2 u hu
                    have hno : ¬ ∃ idx : Fin M, B idx = stageSuffix L n i' u ∧ xStar idx = true := by
                      rintro ⟨idx, heq, _⟩
                      exact hB_other_block i' hi'2 (by omega) u hu idx heq
                    simpa [Tj1, flipT, hno] using hTj_zero i' (by omega) hi'2 u hu
                  · intro q hq
                    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hq
                    have hrt := hxroots ⟨t, ht⟩
                    have heq : parityClose Tj1 (Q[t]'ht) = parityClose Tj (Q[t]'ht) := by
                      dsimp only [PQ, Tj1] at hrt
                      cases ha : parityClose (flipT Tj B xStar) (Q[t]'ht) <;>
                      cases hb : parityClose Tj (Q[t]'ht) <;> simp_all
                    exact heq.trans (hTj_Q _ hq)
                  · intro i' hi'
                    by_cases hij : i' < j
                    · have hsame : (stageForm L n i').sat (parityClose Tj1) ↔
                          (stageForm L n i').sat (parityClose Tj) := by
                        rw [stageForm_sat_iff, stageForm_sat_iff]
                        constructor
                        · rintro ⟨u, hu, hAu⟩
                          have hno : ¬ ∃ idx : Fin M, B idx = stageSuffix L n i' u ∧ xStar idx = true :=
                            fun ⟨idx, heq, _⟩ => hB_other_block i' (by omega) (by omega) u hu idx heq
                          simp only [parityClose_true, Tj1, flipT, hno, decide_false, Bool.xor_false] at hAu
                          exact ⟨u, hu, by simpa [parityClose_true] using hAu⟩
                        · rintro ⟨u, hu, hAu⟩
                          have hno : ¬ ∃ idx : Fin M, B idx = stageSuffix L n i' u ∧ xStar idx = true :=
                            fun ⟨idx, heq, _⟩ => hB_other_block i' (by omega) (by omega) u hu idx heq
                          refine ⟨u, hu, ?_⟩
                          simpa [parityClose_true, Tj1, flipT, hno] using hAu
                      exact hsame.trans (hTj_sat i' hij)
                    · have hieq : i' = j := by omega
                      have hbi : r0.output[i']'(by omega) = true := by simpa [hieq] using hbit
                      rw [hbi, hieq, stageForm_sat_iff]
                      refine ⟨fun _ => rfl, fun _ => ?_⟩
                      have hex1 : ∃ idx : Fin M, xStar idx = true := by
                        by_contra hall; push Not at hall
                        apply hxnz; funext idx
                        exact Bool.eq_false_iff.mpr (hall idx)
                      rcases hex1 with ⟨idx, hidx⟩
                      obtain ⟨u0, hu0, hBeq⟩ := hB_in_block idx
                      refine ⟨u0, hu0, ?_⟩
                      rw [parityClose_true]
                      have hzero0 : Tj (stageSuffix L n j u0) = false :=
                        hTj_zero j le_rfl (by omega) u0 hu0
                      have hexB : ∃ k : Fin M, B k = stageSuffix L n j u0 ∧ xStar k = true :=
                        ⟨idx, hBeq, hidx⟩
                      simp [Tj1, flipT, hzero0, hexB]
        obtain ⟨Tm, hTm_out, _, hTm_Q, hTm_sat⟩ := hstage_ind m le_rfl
        have hTm_agree : ∀ u : Word, u.length ≤ prevBound → Tm u = T u := fun u hu =>
          (hTm_out u (by dsimp only [suffLen]; omega)).trans (hT0_agree u hu)
        refine ⟨Tm, nextBound, hnext_gt, hTm_agree, xs, hxs_len, fun Tfin hfin ⟨r, hr, _, hrne⟩ => ?_⟩
        have hrunTm := OracleProg.run_congr G (parityClose T0) (parityClose Tm)
          (encodeWordList xs) T_s r0 hrun0 (fun q hq => (hTm_Q q hq).symm)
        have hrunFin := OracleProg.run_congr G (parityClose Tm) (parityClose Tfin)
          (encodeWordList xs) T_s r0 hrunTm (fun q hq => by
            have hqlt := (OracleProg.run_bounds _ _ _ _ r0 hrunTm).2.2 q hq
            exact parityClose_congr_lt q.length q le_rfl
              (fun u hu => (hfin u (by dsimp only [nextBound]; omega)).symm))
        rw [hrunFin] at hr; simp only [Option.some.injEq] at hr; subst hr
        apply hrne
        apply List.ext_getElem
        · simp [xs, stageForms, hlen0]
        · intro i hi₁ hi₂
          simp only [xs, stageForms, List.length_map, List.length_range] at hi₂
          simp only [xs, stageForms, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
          apply Bool.eq_iff_iff.mpr
          rw [sat_oracle_encodeOracleCNF (parityClose Tfin) _ (stageForm_isWellFormed L n i)]
          have hsame : (stageForm L n i).sat (parityClose Tfin) ↔ (stageForm L n i).sat (parityClose Tm) := by
            rw [stageForm_sat_iff, stageForm_sat_iff]
            constructor <;> rintro ⟨u, hu, hAu⟩ <;> refine ⟨u, hu, ?_⟩
            · have hle : (stageSuffix L n i u).length ≤ nextBound := by
                simp only [stageSuffix_length, hu, nextBound, suffLen]; omega
              simpa [parityClose_true, hfin _ hle] using hAu
            · have hle : (stageSuffix L n i u).length ≤ nextBound := by
                simp only [stageSuffix_length, hu, nextBound, suffLen]; omega
              simpa [parityClose_true, hfin _ hle] using hAu
          exact (hTm_sat i hi₂).symm.trans hsame.symm
      · refine ⟨T0, nextBound, hnext_gt, hT0_agree, xs, hxs_len, fun Tfin hfin ⟨r, hr, hrl, _⟩ => ?_⟩
        have hrunFin := OracleProg.run_congr G (parityClose T0) (parityClose Tfin)
          (encodeWordList xs) T_s r0 hrun0 (fun q hq => by
            have hqlt := (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2 q hq
            exact parityClose_congr_lt q.length q le_rfl
              (fun u hu => (hfin u (by dsimp only [nextBound]; omega)).symm))
        rw [hrunFin] at hr; simp only [Option.some.injEq] at hr; subst hr
        simp only [xs, stageForms, List.length_map, List.length_range] at hrl
        exact hlen0 hrl

/-- **Oracle Separation `H6^A₁ ∧ ¬H5^A₁` (`bft97_exists_oracle_H6_not_H5`):**
There exists a Boolean oracle `A₁` relative to which `PromiseUSAT^{A₁} ∈ P^{A₁}` (`H6^A₁`) holds,
while `SAT^{A₁} ∉ P^{A₁}-mc(O(log n))` (`¬H5^A₁`) and consequently `¬H4^A₁`, `¬H3^A₁`, `¬H2^A₁`,
and `¬H1^A₁` all fail simultaneously. -/
theorem bft97_exists_oracle_H6_not_H5 :
    ∃ A₁ : Oracle,
      H6Oracle A₁ ∧ ¬ H5Oracle A₁ ∧ ¬ H4Oracle A₁ ∧ ¬ H3Oracle A₁ ∧ ¬ H2Oracle A₁ ∧ ¬ H1Oracle A₁ := by
  have hsurj := exists_surjective_nat (OracleProg × Nat × Nat × Nat × Nat)
  let enum : Nat → OracleProg × Nat × Nat × Nat × Nat := Classical.choose hsurj
  have henum : Function.Surjective enum := Classical.choose_spec hsurj
  let step : Nat → (Word → Bool) × Nat → (Word → Bool) × Nat := fun s st =>
    let p := enum s
    let h := stageH5DiagStep st.1 st.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let state : Nat → (Word → Bool) × Nat := fun s => Nat.rec (fun _ => false, 0) step s
  have hstep_spec : ∀ s : Nat,
      (state s).2 < (state (s + 1)).2 ∧
      (∀ u : Word, u.length ≤ (state s).2 → (state (s + 1)).1 u = (state s).1 u) ∧
      ∃ xs : List Word,
        let p := enum s
        let N := (encodeWordList xs).length
        xs.length = p.2.1 * Nat.log 2 (N + 2) + p.2.2.1 + 1 ∧
        ∀ Tfin : Word → Bool, (∀ u : Word, u.length ≤ (state (s + 1)).2 → Tfin u = (state (s + 1)).1 u) →
          ¬ (∃ r : RunOut,
              p.1.run (parityClose Tfin) (encodeWordList xs) (p.2.2.2.1 * (N + 1) ^ p.2.2.2.2) = some r ∧
              r.output.length = xs.length ∧
              r.output ≠ xs.map (SAT_Oracle (parityClose Tfin))) := fun s =>
    Classical.choose_spec (Classical.choose_spec
      (stageH5DiagStep (state s).1 (state s).2 (enum s).1 (enum s).2.1 (enum s).2.2.1
        (enum s).2.2.2.1 (enum s).2.2.2.2))
  let Tfin : Word → Bool := fun u => (state u.length).1 u
  have hTfin_agree := oracleDiagLimit state (fun s => ⟨(hstep_spec s).1, (hstep_spec s).2.1⟩)
  let A₁ : Oracle := parityClose Tfin
  have hH6 : H6Oracle A₁ := H6Oracle_parityClose Tfin
  have hNotH5 : ¬ H5Oracle A₁ := by
    rintro ⟨G, c₀, d₀, c, d, hG⟩
    obtain ⟨s, hs⟩ := henum (G, c₀, d₀, c, d)
    obtain ⟨xs, hxslen, hdiag⟩ := (hstep_spec s).2.2
    rw [hs] at hxslen hdiag
    exact hdiag Tfin (hTfin_agree (s + 1)) (hG xs hxslen)
  have hdag := bft97_six_hypotheses_implication_dag A₁
  have hNotH4 : ¬ H4Oracle A₁ := fun h4 => hNotH5 (hdag.2.2.2.1 h4)
  have hNotH3 : ¬ H3Oracle A₁ := fun h3 => hNotH4 (hdag.2.2.1 h3)
  have hNotH2 : ¬ H2Oracle A₁ := fun h2 => hNotH3 (hdag.2.1 h2)
  have hNotH1 : ¬ H1Oracle A₁ := fun h1 => hNotH2 (hdag.1 h1)
  exact ⟨A₁, hH6, hNotH5, hNotH4, hNotH3, hNotH2, hNotH1⟩

/-! ## Section 3: Collapsing, All-Fail, and Tower-Sparse Oracles -/

/-- Decodes a polynomial-padded Tag-0 word `padPolyTag0 tag c k x` relative to an enumeration
`enumNP` giving `(V, c, k, cw, kw)` from `tag`. -/
def decodePadPolyTag0 (enumNP : Nat → OracleProg × Nat × Nat × Nat × Nat) (q : Word) :
    Option (Nat × Word) :=
  match q with
  | false :: rest =>
      match decodePrefixed rest with
      | some (tagW, rest1) =>
          let tag := decodeNat tagW
          let p := enumNP tag
          match decodePrefixed rest1 with
          | some (x, pad) =>
              if pad = List.replicate (p.2.1 * (x.length + 1) ^ p.2.2.1 + 1) false then
                some (tag, x)
              else none
          | none => none
      | none => none
  | _ => none

/-- `decodePadPolyTag0` is an exact left inverse of `padPolyTag0` whenever `enumNP tag` matches
`(c, k)`. -/
theorem decodePadPolyTag0_padPolyTag0 (enumNP : Nat → OracleProg × Nat × Nat × Nat × Nat)
    (tag : Nat) (x : Word) :
    decodePadPolyTag0 enumNP (padPolyTag0 tag (enumNP tag).2.1 (enumNP tag).2.2.1 x) = some (tag, x) := by
  simp [decodePadPolyTag0, padPolyTag0, List.append_assoc]

/-- The step budget `c * (|x| + 1)^k` of a decoded `padPolyTag0` query is strictly smaller than the
query length. -/
theorem decodePadPolyTag0_budget_lt (enumNP : Nat → OracleProg × Nat × Nat × Nat × Nat)
    {q : Word} {tag : Nat} {x : Word} (h : decodePadPolyTag0 enumNP q = some (tag, x)) :
    (enumNP tag).2.1 * (x.length + 1) ^ (enumNP tag).2.2.1 < q.length := by
  cases q with
  | nil => simp [decodePadPolyTag0] at h
  | cons b rest =>
      cases b with
      | true => simp [decodePadPolyTag0] at h
      | false =>
          simp only [decodePadPolyTag0] at h
          cases h1 : decodePrefixed rest with
          | none => rw [h1] at h; cases h
          | some pr1 =>
              rw [h1] at h; rcases pr1 with ⟨tagW, rest1⟩; dsimp only at h
              cases h2 : decodePrefixed rest1 with
              | none => rw [h2] at h; cases h
              | some pr2 =>
                  rw [h2] at h; rcases pr2 with ⟨x', pad⟩; dsimp only at h
                  split at h
                  · rename_i hpad
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hl1 := decodePrefixed_length_eq rest tagW rest1 h1
                    have hl2 := decodePrefixed_length_eq rest1 x' pad h2
                    have hpl : pad.length = (enumNP (decodeNat tagW)).2.1 *
                        (x'.length + 1) ^ (enumNP (decodeNat tagW)).2.2.1 + 1 := by
                      rw [hpad, List.length_replicate]
                    simp only [List.length_cons]; omega
                  · cases h

/-- Well-founded universal `NP`-collapsing oracle `collapsingOracle enumNP`: answers every
`padPolyTag0 tag c k x` query with whether verifier `V` (at `enumNP tag`) accepts `(x, w)` within
`c * (|x| + 1)^k` steps for some witness `w` of length `≤ cw * (|x| + 1)^kw`. -/
noncomputable def collapsingOracle (enumNP : Nat → OracleProg × Nat × Nat × Nat × Nat) (q : Word) :
    Bool :=
  match decodePadPolyTag0 enumNP q with
  | none => false
  | some (tag, x) =>
      let p := enumNP tag
      let truncA : Oracle := fun q' =>
        if _hlt : q'.length < q.length then collapsingOracle enumNP q' else false
      @decide (∃ w : Word, w.length ≤ p.2.2.2.1 * (x.length + 1) ^ p.2.2.2.2 ∧
        ∃ r : RunOut, p.1.run truncA (pairWord x w) (p.2.1 * (x.length + 1) ^ p.2.2.1) = some r ∧
          r.output = [true]) (Classical.propDecidable _)
termination_by q.length

/-- **Collapsing Oracle (`bft97_exists_oracle_all_six_hold`):**
There exists a Boolean oracle `A_eq` relative to which `P^{A_eq} = NP^{A_eq}` (`H1^{A_eq}`) and
consequently all six hypotheses `H1^{A_eq}` through `H6^{A_eq}` hold simultaneously. -/
theorem bft97_exists_oracle_all_six_hold :
    ∃ A_eq : Oracle,
      H1Oracle A_eq ∧ H2Oracle A_eq ∧ H3Oracle A_eq ∧
      H4Oracle A_eq ∧ H5Oracle A_eq ∧ H6Oracle A_eq := by
  have hsurj := exists_surjective_nat (OracleProg × Nat × Nat × Nat × Nat)
  let enumNP : Nat → OracleProg × Nat × Nat × Nat × Nat := Classical.choose hsurj
  have henumNP : Function.Surjective enumNP := Classical.choose_spec hsurj
  let A_eq : Oracle := collapsingOracle enumNP
  have hH1 : H1Oracle A_eq := by
    intro L ⟨V, c, k, cw, kw, hL⟩
    obtain ⟨tag, htag⟩ := henumNP (V, c, k, cw, kw)
    let P : OracleProg := .seq (.prim (.padPolyTag0Op tag c k)) .oracleQuery
    refine ⟨P, 20 * (c + tag + 4), max k 1, fun x => ?_⟩
    set q := padPolyTag0 tag c k x
    have hq_len : q.length = 2 * tag + 2 * x.length + c * (x.length + 1) ^ k + 4 := by
      simp [q, padPolyTag0, encodePrefixed_length, encodeNat_length]; omega
    have hpow1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 :=
      le_trans (by rw [pow_one]) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hpowk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h1m : 1 ≤ (x.length + 1) ^ max k 1 := Nat.pow_pos (Nat.succ_pos _)
    have hr1 : RunsTo (.prim (.padPolyTag0Op tag c k)) A_eq x (q.length + x.length + 1) q :=
      RunsTo.prim_eq (.padPolyTag0Op tag c k) A_eq x q rfl le_rfl
    have hr2 : RunsTo .oracleQuery A_eq q (q.length + 1) [A_eq q] := by
      refine ⟨⟨[A_eq q], 0, [q]⟩, ?_, rfl⟩; simp [OracleProg.run]
    have hfuel : (q.length + x.length + 1) + (q.length + 1) ≤
        20 * (c + tag + 4) * (x.length + 1) ^ max k 1 := by
      have hc1 : c * (x.length + 1) ^ k ≤ c * (x.length + 1) ^ max k 1 :=
        Nat.mul_le_mul_left c hpowk
      have htag1 : tag ≤ tag * (x.length + 1) ^ max k 1 := Nat.le_mul_of_pos_right tag h1m
      have hexp : 20 * (c + tag + 4) * (x.length + 1) ^ max k 1 =
          20 * (c * (x.length + 1) ^ max k 1) + 20 * (tag * (x.length + 1) ^ max k 1) +
          80 * (x.length + 1) ^ max k 1 := by ring
      rw [hexp, hq_len]; omega
    obtain ⟨r, hr, ho⟩ := hr1.seq hr2 hfuel
    refine ⟨r, hr, ho.trans ?_⟩
    congr 1; apply Bool.eq_iff_iff.mpr
    rw [hL x]
    have hdp : decodePadPolyTag0 enumNP q = some (tag, x) := by
      have hc_eq : (enumNP tag).2.1 = c := by rw [htag]
      have hk_eq : (enumNP tag).2.2.1 = k := by rw [htag]
      simpa [q, hc_eq, hk_eq] using decodePadPolyTag0_padPolyTag0 enumNP tag x
    have hA_unfold : A_eq q = @decide (∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        ∃ r : RunOut, V.run (fun q' => if q'.length < q.length then A_eq q' else false)
          (pairWord x w) (c * (x.length + 1) ^ k) = some r ∧ r.output = [true])
        (Classical.propDecidable _) := by
      dsimp only [A_eq]; rw [collapsingOracle]
      simp only [hdp, dite_eq_ite]
      rw [htag]
    rw [hA_unfold, @decide_eq_true_eq _ (Classical.propDecidable _)]
    have hlt_bud : c * (x.length + 1) ^ k < q.length := by rw [hq_len]; omega
    constructor
    · rintro ⟨w, hwl, rw', hrw', how'⟩
      refine ⟨w, hwl, rw', ?_, how'⟩
      exact OracleProg.run_congr V
        (fun q' => if q'.length < q.length then A_eq q' else false) A_eq
        (pairWord x w) (c * (x.length + 1) ^ k) rw' hrw' (fun q' hq' => by
          have hqlt := (OracleProg.run_bounds _ _ _ _ rw' hrw').2.2 q' hq'
          simp [lt_trans hqlt hlt_bud])
    · rintro ⟨w, hwl, rw', hrw', how'⟩
      refine ⟨w, hwl, rw', ?_, how'⟩
      exact OracleProg.run_congr V A_eq
        (fun q' => if q'.length < q.length then A_eq q' else false)
        (pairWord x w) (c * (x.length + 1) ^ k) rw' hrw' (fun q' hq' => by
          have hqlt := (OracleProg.run_bounds _ _ _ _ rw' hrw').2.2 q' hq'
          simp [lt_trans hqlt hlt_bud])
  have hdag := bft97_six_hypotheses_implication_dag A_eq
  have hH2 := hdag.1 hH1
  have hH3 := hdag.2.1 hH2
  have hH4 := hdag.2.2.1 hH3
  have hH5 := hdag.2.2.2.1 hH4
  have hH6 := hdag.2.2.2.2.1 hH4
  exact ⟨A_eq, hH1, hH2, hH3, hH4, hH5, hH6⟩

/-- Simple `n`-variable `OracleCNF` testing `∃ u ∈ {0, 1}^n, A u = true`. -/
def singletonExistForm (n : Nat) : OracleCNF :=
  { numVars := n
    clauses := []
    guards := [{ guardVars := [], query := (List.range n).map QueryBit.var, expected := true }] }

/-- `singletonExistForm n` is always well-formed. -/
@[simp] theorem singletonExistForm_isWellFormed (n : Nat) :
    (singletonExistForm n).isWellFormed = true := by
  simp only [singletonExistForm, OracleCNF.isWellFormed, List.all_nil, List.all_cons, List.all_map,
    Bool.true_and, Bool.and_true, List.all_eq_true, List.mem_range, Function.comp_apply]
  exact fun _ h => decide_eq_true h

/-- Exact evaluation of `singletonExistForm n`: `σ` satisfies `singletonExistForm n` under `A` iff
`A (assignToWord σ) = true`. -/
theorem singletonExistForm_eval_iff (A : Oracle) (n : Nat) (σ : Fin (singletonExistForm n).numVars → Bool) :
    (singletonExistForm n).eval A σ = A (assignToWord σ) := by
  simp only [OracleCNF.eval, OracleCNF.evalWord, singletonExistForm, OracleGuard.evalWord,
    List.all_nil, List.all_cons, List.map_map, Bool.true_and, Bool.and_true, ↓reduceIte, beq_true]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]; exact (assignToWord_length σ).symm
  · intro i _ hi₂
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, QueryBit.evalWord,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Quadratic encoded length bound on `encodeOracleCNF (singletonExistForm n)`. -/
theorem singletonExistForm_encode_le (n : Nat) :
    (encodeOracleCNF (singletonExistForm n)).length ≤ 100 * (n + 1) ^ 2 := by
  have hb := encodeOracleCNF_length_le_of_wellFormed (singletonExistForm n) (singletonExistForm_isWellFormed n)
  have hnum : (singletonExistForm n).numVars = n := rfl
  have hcl : (singletonExistForm n).clauses = [] := rfl
  have hglen : (singletonExistForm n).guards.length = 1 := rfl
  have hgs : ((singletonExistForm n).guards.map (fun g => g.guardVars.length + g.query.length)).sum = n := by
    simp [singletonExistForm]
  rw [hnum, hcl, hglen, hgs] at hb
  simp only [List.length_nil, List.map_nil, List.sum_nil] at hb
  nlinarith

/-- Single-stage diagonalization step against a `PromiseUSAT` decider `(P, c, k)` using at most
one witness word at length `n > prevBound`. -/
theorem stageH6DiagStep (A : Oracle) (prevBound : Nat) (P : OracleProg) (c k : Nat) :
    ∃ (A' : Oracle) (nextBound : Nat),
      prevBound < nextBound ∧
      (∀ q : Word, q.length ≤ prevBound → A' q = A q) ∧
      ∃ φ : OracleCNF,
        φ.isWellFormed = true ∧
        ∀ Afin : Oracle, (∀ q : Word, q.length ≤ nextBound → Afin q = A' q) →
          φ.isPromiseUSAT Afin ∧
          ¬ (∃ r : RunOut,
              P.run Afin (encodeOracleCNF φ) (c * ((encodeOracleCNF φ).length + 1) ^ k) = some r ∧
              r.output = [φ.satBool Afin]) := by
  obtain ⟨n, hn_gt, h2n⟩ := exists_exp_gt_poly prevBound (c * 101 ^ k + 1) (2 * k)
  let φ := singletonExistForm n
  let wφ := encodeOracleCNF φ
  let clk := c * (wφ.length + 1) ^ k
  have hclk_lt : clk < 2 ^ n := by
    have hlen := singletonExistForm_encode_le n
    have h1 : wφ.length + 1 ≤ 101 * (n + 1) ^ 2 := by
      have hpos : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
      dsimp only [wφ, φ]; nlinarith only [hlen, hpos]
    calc clk = c * (wφ.length + 1) ^ k := rfl
      _ ≤ c * (101 * (n + 1) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
      _ = (c * 101 ^ k) * (n + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c * 101 ^ k + 1) * (n + 1) ^ (2 * k) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ n := h2n
  let A0 : Oracle := fun q => if q.length = n then false else A q
  have hA0_agree : ∀ q : Word, q.length ≤ prevBound → A0 q = A q := by
    intro q hq; simp [A0, show q.length ≠ n by omega]
  let nextBound := max n clk + 2
  have hnext_gt : prevBound < nextBound := by dsimp only [nextBound]; omega
  cases hrun0 : P.run A0 wφ clk with
  | none =>
      refine ⟨A0, nextBound, hnext_gt, hA0_agree, φ, singletonExistForm_isWellFormed n,
        fun Afin hfin => ⟨?_, fun ⟨r, hr, _⟩ => ?_⟩⟩
      · right; rintro ⟨σ, hσ⟩
        have hlenσ : (assignToWord σ).length = n := assignToWord_length σ
        dsimp only [φ] at hσ
        rw [singletonExistForm_eval_iff, hfin (assignToWord σ) (by rw [hlenσ]; dsimp only [nextBound]; omega)] at hσ
        simp [A0, hlenσ] at hσ
      · have hback := OracleProg.run_congr P Afin A0 wφ clk r hr (fun q hq => by
          have hqlt : q.length < clk := (OracleProg.run_bounds _ _ _ _ r hr).2.2 q hq
          exact hfin q (by dsimp only [nextBound]; omega))
        rw [hrun0] at hback; cases hback
  | some r0 =>
      by_cases hout : r0.output = [true]
      · refine ⟨A0, nextBound, hnext_gt, hA0_agree, φ, singletonExistForm_isWellFormed n,
          fun Afin hfin => ⟨?_, fun ⟨r, hr, ho⟩ => ?_⟩⟩
        · right; rintro ⟨σ, hσ⟩
          have hlenσ : (assignToWord σ).length = n := assignToWord_length σ
          dsimp only [φ] at hσ
          rw [singletonExistForm_eval_iff, hfin (assignToWord σ) (by rw [hlenσ]; dsimp only [nextBound]; omega)] at hσ
          simp [A0, hlenσ] at hσ
        · have hrunF := OracleProg.run_congr P A0 Afin wφ clk r0 hrun0 (fun q hq =>
            (hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2 q hq)
              (by dsimp only [nextBound]; omega)))).symm)
          rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
          have hunsat : φ.satBool Afin = false := by
            apply Bool.eq_false_iff.mpr; intro hs
            rcases (OracleCNF.satBool_eq_true_iff Afin φ).mp hs with ⟨σ, hσ⟩
            have hlenσ : (assignToWord σ).length = n := assignToWord_length σ
            dsimp only [φ] at hσ
            rw [singletonExistForm_eval_iff, hfin (assignToWord σ) (by rw [hlenσ]; dsimp only [nextBound]; omega)] at hσ
            simp [A0, hlenσ] at hσ
          rw [hout, hunsat] at ho; cases ho
      · have hqlen : r0.queries.length < 2 ^ n :=
          lt_of_le_of_lt (le_trans (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.1 (Nat.sub_le _ _)) hclk_lt
        obtain ⟨uStar, _, hu_len, hu_not⟩ := lexFirstMissing_some_of_lt hqlen
        let A1 : Oracle := fun q => if q = uStar then true else A0 q
        have hA1_agree : ∀ q : Word, q.length ≤ prevBound → A1 q = A q := by
          intro q hq
          have hne : q ≠ uStar := fun h => by rw [h, hu_len] at hq; omega
          simp [A1, hne, hA0_agree q hq]
        have hA1_run : P.run A1 wφ clk = some r0 :=
          OracleProg.run_congr P A0 A1 wφ clk r0 hrun0 (fun q hq => by
            have hne : q ≠ uStar := fun h => hu_not (h ▸ hq)
            simp [A1, hne])
        refine ⟨A1, nextBound, hnext_gt, hA1_agree, φ, singletonExistForm_isWellFormed n,
          fun Afin hfin => ⟨?_, fun ⟨r, hr, ho⟩ => ?_⟩⟩
        · left
          refine ⟨wordToAssign n uStar, ?_, fun τ hτ => ?_⟩
          · have haw : assignToWord (wordToAssign n uStar) = uStar := by
              apply List.ext_getElem
              · simp [hu_len]
              · intro i hi₁ hi₂
                simp [assignToWord, wordToAssign, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi₂]
            exact (singletonExistForm_eval_iff Afin n (wordToAssign n uStar)).trans
              (by
                change Afin (assignToWord (wordToAssign n uStar)) = true
                rw [haw, hfin uStar (by dsimp only [nextBound]; omega)]; simp [A1])
          · have hlenτ : (assignToWord τ).length = n := assignToWord_length τ
            dsimp only [φ] at hτ
            rw [singletonExistForm_eval_iff, hfin (assignToWord τ) (by rw [hlenτ]; dsimp only [nextBound]; omega)] at hτ
            by_cases heq : assignToWord τ = uStar
            · funext i
              have hg := congrArg (fun l => l.getD i.val false) heq
              simpa [assignToWord, wordToAssign, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show i.val < (assignToWord τ).length by simp)] using hg
            · simp [A1, A0, heq, hlenτ] at hτ
        · have hrunF := OracleProg.run_congr P A1 Afin wφ clk r0 hA1_run (fun q hq =>
            (hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hA1_run).2.2 q hq)
              (by dsimp only [nextBound]; omega)))).symm)
          rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
          have hsat : φ.satBool Afin = true := by
            rw [OracleCNF.satBool_eq_true_iff]
            refine ⟨wordToAssign n uStar, ?_⟩
            have haw : assignToWord (wordToAssign n uStar) = uStar := by
              apply List.ext_getElem
              · simp [hu_len]
              · intro i hi₁ hi₂
                simp [assignToWord, wordToAssign, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi₂]
            exact (singletonExistForm_eval_iff Afin n (wordToAssign n uStar)).trans
              (by
                change Afin (assignToWord (wordToAssign n uStar)) = true
                rw [haw, hfin uStar (by dsimp only [nextBound]; omega)]; simp [A1])
          rw [hsat] at ho; exact hout ho

/-- Single-stage direct diagonalization step against an `InPMcLogOracle` candidate `(G, c₀, d₀, c, d)`
on a plain oracle `A` (without parity closure): sets at most one unqueried witness word per
predicted-true block so `G` outputs the exact true satisfiability vector. -/
theorem stagePlainH5DiagStep (A : Oracle) (prevBound : Nat)
    (G : OracleProg) (c₀ d₀ c d : Nat) :
    ∃ (A' : Oracle) (nextBound : Nat),
      prevBound < nextBound ∧
      (∀ q : Word, q.length ≤ prevBound → A' q = A q) ∧
      ∃ xs : List Word,
        let N := (encodeWordList xs).length
        xs.length = c₀ * Nat.log 2 (N + 2) + d₀ + 1 ∧
        ∀ Afin : Oracle, (∀ q : Word, q.length ≤ nextBound → Afin q = A' q) →
          ¬ (∃ r : RunOut,
              G.run Afin (encodeWordList xs) (c * (N + 1) ^ d) = some r ∧
              r.output.length = xs.length ∧
              r.output ≠ xs.map (SAT_Oracle Afin)) := by
  obtain ⟨L, m, n, _, hL_ge, hxs_len, hm_lt_2n, h2n_big⟩ :=
    stageForms_choose_params prevBound c₀ d₀ c d
  let xs := stageForms L n m
  let N := (encodeWordList xs).length
  let T_s := c * (N + 1) ^ d
  have hTs_lt : T_s < 2 ^ n := by
    have h2n' : T_s ^ 2 + T_s + 1 < 2 ^ n := h2n_big
    omega
  let wordLen := L + 2 * n + 1
  let A0 : Oracle := fun q => if q.length = wordLen then false else A q
  have hA0_agree : ∀ q : Word, q.length ≤ prevBound → A0 q = A q := by
    intro q hq; simp [A0, show q.length ≠ wordLen by dsimp only [wordLen]; omega]
  let nextBound := max wordLen T_s + 2
  have hnext_gt : prevBound < nextBound := by dsimp only [nextBound, wordLen]; omega
  cases hrun0 : G.run A0 (encodeWordList xs) T_s with
  | none =>
      refine ⟨A0, nextBound, hnext_gt, hA0_agree, xs, hxs_len, fun Afin hfin ⟨r, hr, _, _⟩ => ?_⟩
      have hback := OracleProg.run_congr G Afin A0 (encodeWordList xs) T_s r hr (fun q hq => by
        have hqlt : q.length < T_s := (OracleProg.run_bounds _ _ _ _ r hr).2.2 q hq
        exact hfin q (by dsimp only [nextBound]; omega))
      rw [hrun0] at hback; cases hback
  | some r0 =>
      by_cases hlen0 : r0.output.length = m
      · let Q := r0.queries
        have hQlen : Q.length < 2 ^ n :=
          lt_of_le_of_lt (le_trans (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.1 (Nat.sub_le _ _)) hTs_lt
        let pickU : Nat → Word := fun i =>
          let forb := Q.filterMap (fun q =>
            if q.length = wordLen ∧ q.take (1 + L + n) = true :: List.replicate L false ++ bitsFixed n i
            then some (q.drop (1 + L + n)) else none)
          match lexFirstMissing n forb with
          | some u => u
          | none => List.replicate n false
        have hpick_spec : ∀ i < m, (pickU i).length = n ∧ (true :: stageSuffix L n i (pickU i)) ∉ Q := by
          intro i _
          let forb := Q.filterMap (fun q =>
            if q.length = wordLen ∧ q.take (1 + L + n) = true :: List.replicate L false ++ bitsFixed n i
            then some (q.drop (1 + L + n)) else none)
          have hflt : forb.length < 2 ^ n := lt_of_le_of_lt (List.length_filterMap_le _ _) hQlen
          obtain ⟨u, hu_eq, hu_len, hu_not⟩ := lexFirstMissing_some_of_lt hflt
          have hp : pickU i = u := by dsimp only [pickU]; rw [hu_eq]
          rw [hp]; refine ⟨hu_len, fun hmem => hu_not ?_⟩
          rw [List.mem_filterMap]
          refine ⟨true :: stageSuffix L n i u, hmem, ?_⟩
          have hlen_w : (true :: stageSuffix L n i u).length = wordLen := by
            simp [stageSuffix_length, hu_len, wordLen]; omega
          have htk : (true :: stageSuffix L n i u).take (1 + L + n) =
              true :: List.replicate L false ++ bitsFixed n i := by
            have hpre_len : (true :: List.replicate L false ++ bitsFixed n i).length = 1 + L + n := by
              simp; omega
            have heq : true :: stageSuffix L n i u =
                (true :: List.replicate L false ++ bitsFixed n i) ++ u := by
              simp [stageSuffix, List.append_assoc]
            rw [heq, List.take_left' hpre_len]
          have hdr : (true :: stageSuffix L n i u).drop (1 + L + n) = u := by
            have hpre_len : (true :: List.replicate L false ++ bitsFixed n i).length = 1 + L + n := by
              simp; omega
            have heq : true :: stageSuffix L n i u =
                (true :: List.replicate L false ++ bitsFixed n i) ++ u := by
              simp [stageSuffix, List.append_assoc]
            rw [heq, List.drop_left' hpre_len]
          simp [hlen_w, htk, hdr]
        let A1 : Oracle := fun q =>
          if ∃ i : Nat, i < m ∧ r0.output.getD i false = true ∧ q = true :: stageSuffix L n i (pickU i)
          then true else A0 q
        have hA1_agree : ∀ q : Word, q.length ≤ prevBound → A1 q = A q := by
          intro q hq
          have hno : ¬ ∃ i : Nat, i < m ∧ r0.output.getD i false = true ∧
              q = true :: stageSuffix L n i (pickU i) := by
            rintro ⟨i, hi, _, rfl⟩
            have hu := (hpick_spec i hi).1
            simp only [List.length_cons, stageSuffix_length, hu] at hq; omega
          dsimp only [A1]; simp only [hno, ↓reduceIte]; exact hA0_agree q hq
        have hA1_run : G.run A1 (encodeWordList xs) T_s = some r0 :=
          OracleProg.run_congr G A0 A1 (encodeWordList xs) T_s r0 hrun0 (fun q hq => by
            have hno : ¬ ∃ i : Nat, i < m ∧ r0.output.getD i false = true ∧
                q = true :: stageSuffix L n i (pickU i) := by
              rintro ⟨i, hi, _, rfl⟩; exact (hpick_spec i hi).2 hq
            dsimp only [A1]; simp only [hno, ↓reduceIte])
        refine ⟨A1, nextBound, hnext_gt, hA1_agree, xs, hxs_len, fun Afin hfin ⟨r, hr, _, hrne⟩ => ?_⟩
        have hrunF := OracleProg.run_congr G A1 Afin (encodeWordList xs) T_s r0 hA1_run (fun q hq =>
          (hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hA1_run).2.2 q hq)
            (by dsimp only [nextBound]; omega)))).symm)
        rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
        apply hrne
        apply List.ext_getElem
        · simp [xs, stageForms, hlen0]
        · intro i hi₁ hi₂
          simp only [xs, stageForms, List.length_map, List.length_range] at hi₂
          simp only [xs, stageForms, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
          apply Bool.eq_iff_iff.mpr
          rw [sat_oracle_encodeOracleCNF Afin _ (stageForm_isWellFormed L n i), stageForm_sat_iff]
          constructor
          · intro hbit
            refine ⟨pickU i, (hpick_spec i hi₂).1, ?_⟩
            have hle : (true :: stageSuffix L n i (pickU i)).length ≤ nextBound := by
              simp [stageSuffix_length, (hpick_spec i hi₂).1, nextBound, wordLen]; omega
            rw [hfin _ hle]
            have hget : r0.output.getD i false = true := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]; exact hbit
            have hex : ∃ j : Nat, j < m ∧ r0.output.getD j false = true ∧
                true :: stageSuffix L n i (pickU i) = true :: stageSuffix L n j (pickU j) :=
              ⟨i, hi₂, hget, rfl⟩
            dsimp only [A1]; simp only [hex, ↓reduceIte]
          · rintro ⟨u, hu, hAu⟩
            have hle : (true :: stageSuffix L n i u).length ≤ nextBound := by
              simp [stageSuffix_length, hu, nextBound, wordLen]; omega
            rw [hfin _ hle] at hAu
            by_cases hex : ∃ j : Nat, j < m ∧ r0.output.getD j false = true ∧
                true :: stageSuffix L n i u = true :: stageSuffix L n j (pickU j)
            · rcases hex with ⟨j, hj, hbitj, heq⟩
              simp only [List.cons.injEq, stageSuffix, List.append_assoc,
                List.append_cancel_left_eq] at heq
              have htake := congrArg (List.take n) heq.2
              rw [List.take_left' (bitsFixed_length n i), List.take_left' (bitsFixed_length n j)] at htake
              have hij : i = j := bitsFixed_inj (lt_trans hi₂ hm_lt_2n) (lt_trans hj hm_lt_2n) htake
              subst hij
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁] at hbitj
              exact hbitj
            · simp only [A1, hex, ↓reduceIte, A0] at hAu
              have hl : (true :: stageSuffix L n i u).length = wordLen := by
                simp [stageSuffix_length, hu, wordLen]; omega
              simp [hl] at hAu
      · refine ⟨A0, nextBound, hnext_gt, hA0_agree, xs, hxs_len, fun Afin hfin ⟨r, hr, hrl, _⟩ => ?_⟩
        have hrunF := OracleProg.run_congr G A0 Afin (encodeWordList xs) T_s r0 hrun0 (fun q hq =>
          (hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2 q hq)
            (by dsimp only [nextBound]; omega)))).symm)
        rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
        simp only [xs, stageForms, List.length_map, List.length_range] at hrl
        exact hlen0 hrl

/-- **All-Fail Oracle (`bft97_exists_oracle_all_six_fail`):**
There exists a Boolean oracle `A_sep` relative to which all six Buhrman–Fortnow–Torenvliet
hypotheses `H1^{A_sep}` through `H6^{A_sep}` fail simultaneously. -/
theorem bft97_exists_oracle_all_six_fail :
    ∃ A_sep : Oracle,
      ¬ H1Oracle A_sep ∧ ¬ H2Oracle A_sep ∧ ¬ H3Oracle A_sep ∧
      ¬ H4Oracle A_sep ∧ ¬ H5Oracle A_sep ∧ ¬ H6Oracle A_sep := by
  have hsurj6 := exists_surjective_nat (OracleProg × Nat × Nat)
  let enum6 : Nat → OracleProg × Nat × Nat := Classical.choose hsurj6
  have henum6 : Function.Surjective enum6 := Classical.choose_spec hsurj6
  have hsurj5 := exists_surjective_nat (OracleProg × Nat × Nat × Nat × Nat)
  let enum5 : Nat → OracleProg × Nat × Nat × Nat × Nat := Classical.choose hsurj5
  have henum5 : Function.Surjective enum5 := Classical.choose_spec hsurj5
  let step : Nat → Oracle × Nat → Oracle × Nat := fun s st =>
    if s % 2 = 0 then
      let p := enum6 (s / 2)
      let h := stageH6DiagStep st.1 st.2 p.1 p.2.1 p.2.2
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else
      let p := enum5 (s / 2)
      let h := stagePlainH5DiagStep st.1 st.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let state : Nat → Oracle × Nat := fun s => Nat.rec (fun _ => false, 0) step s
  have hstep_basic : ∀ s : Nat,
      (state s).2 < (state (s + 1)).2 ∧
      (∀ q : Word, q.length ≤ (state s).2 → (state (s + 1)).1 q = (state s).1 q) := by
    intro s
    by_cases hev : s % 2 = 0
    · have hs := Classical.choose_spec (Classical.choose_spec
        (stageH6DiagStep (state s).1 (state s).2 (enum6 (s / 2)).1 (enum6 (s / 2)).2.1 (enum6 (s / 2)).2.2))
      change (state s).2 < (step s (state s)).2 ∧
        (∀ q : Word, q.length ≤ (state s).2 → (step s (state s)).1 q = (state s).1 q)
      simp only [step, hev, ↓reduceIte]
      exact ⟨hs.1, hs.2.1⟩
    · have hs := Classical.choose_spec (Classical.choose_spec
        (stagePlainH5DiagStep (state s).1 (state s).2 (enum5 (s / 2)).1 (enum5 (s / 2)).2.1
          (enum5 (s / 2)).2.2.1 (enum5 (s / 2)).2.2.2.1 (enum5 (s / 2)).2.2.2.2))
      change (state s).2 < (step s (state s)).2 ∧
        (∀ q : Word, q.length ≤ (state s).2 → (step s (state s)).1 q = (state s).1 q)
      simp only [step, hev, ↓reduceIte]
      exact ⟨hs.1, hs.2.1⟩
  let A_sep : Oracle := fun q => (state q.length).1 q
  have hAfin_agree := oracleDiagLimit state hstep_basic
  have hNotH6 : ¬ H6Oracle A_sep := by
    rintro ⟨P, c, k, hP⟩
    obtain ⟨t, ht⟩ := henum6 (P, c, k)
    let s := 2 * t
    have hev : s % 2 = 0 := by omega
    have hdiv : s / 2 = t := by omega
    have hs := Classical.choose_spec (Classical.choose_spec
      (stageH6DiagStep (state s).1 (state s).2 (enum6 (s / 2)).1 (enum6 (s / 2)).2.1 (enum6 (s / 2)).2.2))
    obtain ⟨φ, hwf, hdiag⟩ := hs.2.2
    have hagree : ∀ q : Word, q.length ≤ (state (s + 1)).2 → A_sep q = (state (s + 1)).1 q :=
      hAfin_agree (s + 1)
    have hst1 : state (s + 1) = (Classical.choose (stageH6DiagStep (state s).1 (state s).2
        (enum6 (s / 2)).1 (enum6 (s / 2)).2.1 (enum6 (s / 2)).2.2),
      Classical.choose (Classical.choose_spec (stageH6DiagStep (state s).1 (state s).2
        (enum6 (s / 2)).1 (enum6 (s / 2)).2.1 (enum6 (s / 2)).2.2))) := by
      change step s (state s) = _; simp [step, hev]
    rw [hst1] at hagree
    dsimp only at hagree
    obtain ⟨hprom, hnot⟩ := hdiag A_sep hagree
    rw [hdiv, ht] at hnot
    exact hnot (hP φ hwf hprom)
  have hNotH5 : ¬ H5Oracle A_sep := by
    rintro ⟨G, c₀, d₀, c, d, hG⟩
    obtain ⟨t, ht⟩ := henum5 (G, c₀, d₀, c, d)
    let s := 2 * t + 1
    have hodd : ¬ (s % 2 = 0) := by omega
    have hdiv : s / 2 = t := by omega
    have hs := Classical.choose_spec (Classical.choose_spec
      (stagePlainH5DiagStep (state s).1 (state s).2 (enum5 (s / 2)).1 (enum5 (s / 2)).2.1
        (enum5 (s / 2)).2.2.1 (enum5 (s / 2)).2.2.2.1 (enum5 (s / 2)).2.2.2.2))
    obtain ⟨xs, hxslen, hdiag⟩ := hs.2.2
    have hagree : ∀ q : Word, q.length ≤ (state (s + 1)).2 → A_sep q = (state (s + 1)).1 q :=
      hAfin_agree (s + 1)
    have hst1 : state (s + 1) = (Classical.choose (stagePlainH5DiagStep (state s).1 (state s).2
        (enum5 (s / 2)).1 (enum5 (s / 2)).2.1 (enum5 (s / 2)).2.2.1
        (enum5 (s / 2)).2.2.2.1 (enum5 (s / 2)).2.2.2.2),
      Classical.choose (Classical.choose_spec (stagePlainH5DiagStep (state s).1 (state s).2
        (enum5 (s / 2)).1 (enum5 (s / 2)).2.1 (enum5 (s / 2)).2.2.1
        (enum5 (s / 2)).2.2.2.1 (enum5 (s / 2)).2.2.2.2))) := by
      change step s (state s) = _; simp [step, hodd]
    rw [hst1] at hagree
    dsimp only at hagree
    rw [hdiv, ht] at hxslen hdiag hagree
    exact hdiag A_sep hagree (hG xs hxslen)
  have hdag := bft97_six_hypotheses_implication_dag A_sep
  have hNotH4 : ¬ H4Oracle A_sep := fun h4 => hNotH6 (hdag.2.2.2.2.1 h4)
  have hNotH3 : ¬ H3Oracle A_sep := fun h3 => hNotH4 (hdag.2.2.1 h3)
  have hNotH2 : ¬ H2Oracle A_sep := fun h2 => hNotH3 (hdag.2.1 h2)
  have hNotH1 : ¬ H1Oracle A_sep := fun h1 => hNotH2 (hdag.1 h1)
  exact ⟨A_sep, hNotH1, hNotH2, hNotH3, hNotH4, hNotH5, hNotH6⟩

end PNP.BFT97OracleSeparationsCore
