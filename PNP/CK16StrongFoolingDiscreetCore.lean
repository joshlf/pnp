/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import PNP.DeterministicQueryLiftingCore

/-!
# Strong Fooling Sets, Multi-Player Discreet Communication & `XCONN` (`CK16` §§2–3, §§5.1–5.2)

This module formalizes Sections 2, 3, 5.1 (`Theorem 5.1`), and 5.2 (`XCONN` + Gilbert–Varshamov)
of Amit Chakrabarti and Sagar Kale, *"Strong Fooling Sets for Multi-Player Communication with
Applications to Deterministic Estimation of Stream Statistics"*, *FOCS 2016*
(`https://doi.org/10.1109/FOCS.2016.14`), *ECCC TR16-111*
(`https://eccc.weizmann.ac.il/report/2016/111/`):

1. **Partial Functions & Prefix-Free Kraft Inequality (`Section 1`):**
   - Defines partial-function constancy (`IsConstantOn`, `IsNonconstantOn`) and correctness
     (`ComputesPartial`).
   - Proves Kraft's inequality inline in `ℕ` (`kraft_nat_bound`) and `ℝ` (`kraft_inequality`),
     yielding the exact `≤ 2^B` distinct-transcript bound (`prefixFree_card_le_two_pow`) for
     `B`-bounded prefix-free local transcripts.
2. **Blackboard Protocols, Rectangle Property, & Weak Fooling Sets (`Section 2`):**
   - Defines finite-depth `BlackboardProto t X Z`, proves `Lemma 2.1` (`lem_2_1_rectangle_property`)
     with an explicit 2-player bridge to `DeterministicQueryLiftingCore.MonoRect`, and proves
     `Lemma 2.2` (`lem_2_2_weak_fooling_set_bound`).
3. **Discreet Protocols, Neighborhoods, & Strong Fooling Set Bound (`Section 3`):**
   - Defines oblivious private-message `DiscreetProto t X Z` with prefix-free step messages,
     local transcripts `localTranscript`, and global transcripts `globalTranscript`.
   - Proves `Lemma 2.4` (`lem_2_4_iEquiv_update_equiv`), `Lemma 2.3`
     (`lem_2_3_generalized_rectangle_property`), `Observation 2.6`
     (`obs_2_6_small_blocks_card_lt`), `Lemma 2.5` (`lem_2_5_exists_smooth_neighborhood`),
     `Definition 2.7` (`IsStrongFoolingSet`), and `Lemma 2.8` (`lem_2_8_strong_fooling_set_bound`).
4. **Multi-Player Equality Bounds & `O(1)` vs `Ω(n)` Separation (`Section 4`):**
   - Proves `Observation 3.1`, `Theorem 3.2` (`EQ-DIST`), an explicit `⌈n/(t-1)⌉ + 1`-bit one-way
     blackboard protocol witnessing the `O(1)` blackboard vs `Ω(n)` discreet separation, a 5-line
     inline greedy `(r, s, n)`-packing proving `Lemma 3.5` with zero external packing black boxes,
     `Theorems 3.3–3.4` (`EQ-SPRD`), and `Theorem 5.1` (`EQ-DR`).
-/

set_option autoImplicit false

namespace PNP.CK16StrongFoolingDiscreetCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore

/-! ## Section 1: Partial Functions and Prefix-Free Kraft Inequality -/

/-- A partial function `f : X → Option Z` is constant on `A : Set X` if all defined values
on `A` agree (`|f(A) \ {?}| ≤ 1`). -/
def IsConstantOn {X Z : Type*} (f : X → Option Z) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z₁ z₂, f x = some z₁ → f y = some z₂ → z₁ = z₂

/-- A partial function `f : X → Option Z` is nonconstant on `A : Set X` if two points in `A`
receive distinct defined values. -/
def IsNonconstantOn {X Z : Type*} (f : X → Option Z) (A : Set X) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z₁ z₂, f x = some z₁ ∧ f y = some z₂ ∧ z₁ ≠ z₂

/-- `IsNonconstantOn` is equivalent to `¬ IsConstantOn`. -/
theorem isNonconstantOn_iff_not_isConstantOn {X Z : Type*} (f : X → Option Z) (A : Set X) :
    IsNonconstantOn f A ↔ ¬ IsConstantOn f A := by
  constructor
  · rintro ⟨x, hx, y, hy, z₁, z₂, hfx, hfy, hne⟩ hconst
    exact hne (hconst x hx y hy z₁ z₂ hfx hfy)
  · intro hnc
    by_contra h
    apply hnc
    intro x hx y hy z₁ z₂ hfx hfy
    by_contra hne
    exact h ⟨x, hx, y, hy, z₁, z₂, hfx, hfy, hne⟩

/-- A total evaluator `eval : X → Z` computes the partial function `f : X → Option Z` if it
agrees with `f` wherever `f` is defined. -/
def ComputesPartial {X Z : Type*} (eval : X → Z) (f : X → Option Z) : Prop :=
  ∀ x z, f x = some z → eval x = z

/-- A finite set of bitstrings `S` is prefix-free if no element is a prefix of a distinct
element. -/
def IsPrefixFree (S : Finset (List Bool)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v

/-- A function into bitstrings is prefix-free if its range is pairwise prefix-incomparable. -/
def IsPrefixFreeFun {α : Type*} (g : α → List Bool) : Prop :=
  ∀ a b, g a <+: g b → g a = g b

/-- If two prefix-free first segments satisfy `u₁ ++ u₂ <+: v₁ ++ v₂`, then `u₁ = v₁` and
`u₂ <+: v₂`. -/
theorem prefixFree_append_prefix {u₁ u₂ v₁ v₂ : List Bool}
    (h1 : u₁ <+: v₁ → u₁ = v₁) (h2 : v₁ <+: u₁ → v₁ = u₁)
    (hp : u₁ ++ u₂ <+: v₁ ++ v₂) : u₁ = v₁ ∧ u₂ <+: v₂ := by
  rcases List.prefix_or_prefix_of_prefix ((List.prefix_append u₁ u₂).trans hp)
      (List.prefix_append v₁ v₂) with huv | hvu
  · have heq := h1 huv
    subst heq
    rcases hp with ⟨t, ht⟩
    exact ⟨rfl, ⟨t, by simpa [List.append_assoc] using ht⟩⟩
  · have heq := h2 hvu
    subst heq
    rcases hp with ⟨t, ht⟩
    exact ⟨rfl, ⟨t, by simpa [List.append_assoc] using ht⟩⟩

/-- Set of all length-`B` bitstring extensions of `u` (when `u.length ≤ B`). -/
private def bitExtensions (B : Nat) (u : List Bool) : Finset (Fin B → Bool) :=
  Finset.univ.filter fun w => u <+: List.ofFn w

private lemma prefix_ofFn_iff {B : Nat} (u : List Bool) (hu : u.length ≤ B) (w : Fin B → Bool) :
    u <+: List.ofFn w ↔ ∀ (i : Fin u.length), w ⟨i.1, lt_of_lt_of_le i.2 hu⟩ = u[i.1] := by
  constructor
  · rintro ⟨t, ht⟩ i
    have hget := congrArg (fun l => l[i.1]?) ht
    simp only [List.getElem?_append_left i.2, List.getElem?_eq_getElem i.2,
      List.getElem?_ofFn] at hget
    have hiB : i.1 < B := lt_of_lt_of_le i.2 hu
    simp only [hiB, ↓reduceDIte, Option.some.injEq] at hget
    exact hget.symm
  · intro h
    refine ⟨(List.ofFn w).drop u.length, ?_⟩
    have htake : (List.ofFn w).take u.length = u := by
      apply List.ext_getElem
      · simp [hu]
      · intro i hi1 hi2
        have h' := h ⟨i, hi2⟩
        simp [h']
    simpa [htake] using List.take_append_drop u.length (List.ofFn w)

private lemma card_bitExtensions (B : Nat) (u : List Bool) (hu : u.length ≤ B) :
    (bitExtensions B u).card = 2 ^ (B - u.length) := by
  let e : (Fin (B - u.length) → Bool) ↪ (Fin B → Bool) :=
    { toFun := fun tail i =>
        if hi : i.1 < u.length then u[i.1]
        else tail ⟨i.1 - u.length, by omega⟩
      inj' := by
        intro t₁ t₂ h
        funext j
        have hj := congrFun h ⟨u.length + j.1, by omega⟩
        have hnot : ¬ (u.length + j.1 < u.length) := by omega
        simp only [hnot, ↓reduceDIte] at hj
        have hsub : (⟨u.length + j.1 - u.length, by omega⟩ : Fin (B - u.length)) = j :=
          Fin.ext (by simp)
        simpa [hsub] using hj }
  have himg : bitExtensions B u = Finset.univ.map e := by
    ext w
    simp only [bitExtensions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      prefix_ofFn_iff u hu w]
    constructor
    · intro hw
      refine ⟨fun j => w ⟨u.length + j.1, by omega⟩, ?_⟩
      funext i
      change (if hi : i.1 < u.length then u[i.1]
        else w ⟨u.length + (i.1 - u.length), by omega⟩) = w i
      split_ifs with hi
      · exact (hw ⟨i.1, hi⟩).symm
      · congr 1
        exact Fin.ext (by dsimp; omega)
    · rintro ⟨tail, rfl⟩ i
      change (if hi : i.1 < u.length then u[i.1]
        else tail ⟨i.1 - u.length, by omega⟩) = u[i.1]
      simp [i.2]
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma bitExtensions_disjoint {B : Nat} {u v : List Bool}
    (hne : u ≠ v) (huv : u <+: v → u = v) (hvu : v <+: u → v = u) :
    Disjoint (bitExtensions B u) (bitExtensions B v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  simp only [bitExtensions, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
  rcases List.prefix_or_prefix_of_prefix hwu hwv with h | h
  · exact hne (huv h)
  · exact hne (hvu h).symm

/-- **Inline Kraft Inequality (`ℕ` form):** For any prefix-free set `S` of bitstrings of length
at most `B`, `∑ u ∈ S, 2 ^ (B - u.length) ≤ 2 ^ B`. -/
theorem kraft_nat_bound (S : Finset (List Bool)) (B : Nat)
    (hpf : IsPrefixFree S) (hlen : ∀ u ∈ S, u.length ≤ B) :
    ∑ u ∈ S, 2 ^ (B - u.length) ≤ 2 ^ B := by
  have hdisj : (S : Set (List Bool)).PairwiseDisjoint (bitExtensions B) := by
    intro u hu v hv hne
    exact bitExtensions_disjoint hne (hpf u hu v hv) (hpf v hv u hu)
  have hcard : (S.biUnion (bitExtensions B)).card = ∑ u ∈ S, 2 ^ (B - u.length) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u hu => card_bitExtensions B u (hlen u hu)
  calc
    ∑ u ∈ S, 2 ^ (B - u.length) = (S.biUnion (bitExtensions B)).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin B → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ B := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Kraft's Inequality (`ℝ` form):** Every prefix-free set `S` of bitstrings satisfies
`∑ u ∈ S, 2 ^ (-u.length) ≤ 1`. -/
theorem kraft_inequality (S : Finset (List Bool)) (hpf : IsPrefixFree S) :
    ∑ u ∈ S, (2 : ℝ) ^ (-(u.length : ℤ)) ≤ 1 := by
  let B : Nat := S.sup List.length
  have hlen : ∀ u ∈ S, u.length ≤ B := fun u hu => Finset.le_sup (f := List.length) hu
  have hnat := kraft_nat_bound S B hpf hlen
  have hreal : (∑ u ∈ S, (2 : ℝ) ^ (B - u.length)) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [← mul_le_mul_iff_left₀ hpos, one_mul, Finset.sum_mul]
  calc
    ∑ u ∈ S, (2 : ℝ) ^ (-(u.length : ℤ)) * (2 : ℝ) ^ B
        = ∑ u ∈ S, (2 : ℝ) ^ (B - u.length) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hlu := hlen u hu
          rw [mul_comm, ← zpow_natCast (2 : ℝ) B, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hz : (B : ℤ) + -(u.length : ℤ) = ((B - u.length : Nat) : ℤ) := by omega
          rw [hz, zpow_natCast]
    _ ≤ (2 : ℝ) ^ B := hreal

/-- **Bounded Prefix-Free Cardinality Bound:** Every prefix-free set of bitstrings of length at
most `B` has cardinality at most `2 ^ B`. -/
theorem prefixFree_card_le_two_pow (S : Finset (List Bool)) (B : Nat)
    (hpf : IsPrefixFree S) (hlen : ∀ u ∈ S, u.length ≤ B) : S.card ≤ 2 ^ B := by
  calc
    S.card = ∑ _u ∈ S, 1 := by simp
    _ ≤ ∑ u ∈ S, 2 ^ (B - u.length) :=
      Finset.sum_le_sum fun u _ => Nat.one_le_two_pow
    _ ≤ 2 ^ B := kraft_nat_bound S B hpf hlen

/-! ## Section 2: Blackboard Protocols, Rectangle Property (`Lem 2.1`), and Weak Fooling Sets -/

/-- A deterministic `t`-player blackboard protocol over input space `(i : Fin t) → X i` with
output in `Z`, represented as a finite-depth binary decision tree where at each internal node a
single player writes one bit visible to all players. -/
inductive BlackboardProto (t : Nat) (X : Fin t → Type*) (Z : Type*) : Type _
  | leaf (out : Z) : BlackboardProto t X Z
  | write (player : Fin t) (bit : X player → Bool)
      (onFalse onTrue : BlackboardProto t X Z) : BlackboardProto t X Z

/-- Output produced by a blackboard protocol on input `x`. -/
def BlackboardProto.eval {t : Nat} {X : Fin t → Type*} {Z : Type*} :
    BlackboardProto t X Z → ((i : Fin t) → X i) → Z
  | .leaf out, _ => out
  | .write p bit l r, x => if bit (x p) then r.eval x else l.eval x

/-- Full bit-sequence written to the public blackboard on input `x`. -/
def BlackboardProto.transcript {t : Nat} {X : Fin t → Type*} {Z : Type*} :
    BlackboardProto t X Z → ((i : Fin t) → X i) → List Bool
  | .leaf _, _ => []
  | .write p bit l r, x =>
      if bit (x p) then true :: r.transcript x else false :: l.transcript x

/-- Concatenation `D_i^w(x)` of all bits written by player `i` during the run on `x`. -/
def BlackboardProto.writtenBits {t : Nat} {X : Fin t → Type*} {Z : Type*} :
    BlackboardProto t X Z → Fin t → ((i : Fin t) → X i) → List Bool
  | .leaf _, _, _ => []
  | .write p bit l r, i, x =>
      let b := bit (x p)
      let rest := if b then r.writtenBits i x else l.writtenBits i x
      if i = p then b :: rest else rest

/-- A blackboard protocol has max per-player cost at most `B` if every player writes at most `B`
bits on every input. -/
def BlackboardProto.IsMaxCostBounded {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) (B : Nat) : Prop :=
  ∀ i x, (D.writtenBits i x).length ≤ B

/-- A blackboard protocol has total cost at most `C` if the blackboard transcript has length at
most `C` on every input. -/
def BlackboardProto.IsTotCostBounded {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) (C : Nat) : Prop :=
  ∀ x, (D.transcript x).length ≤ C

/-- The blackboard transcript length equals the sum of bits written by all players. -/
theorem BlackboardProto.transcript_length_eq_sum_writtenBits
    {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) (x : (i : Fin t) → X i) :
    (D.transcript x).length = ∑ i : Fin t, (D.writtenBits i x).length := by
  induction D with
  | leaf _ => simp [BlackboardProto.transcript, BlackboardProto.writtenBits]
  | write p bit l r ihl ihr =>
      cases hb : bit (x p)
      · simp only [BlackboardProto.transcript, BlackboardProto.writtenBits, hb,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, ihl]
        have hstep : ∑ i : Fin t, (if i = p then (l.writtenBits i x).length + 1
            else (l.writtenBits i x).length) =
            (∑ i : Fin t, (l.writtenBits i x).length) + 1 := by
          calc
            ∑ i : Fin t, (if i = p then (l.writtenBits i x).length + 1
                else (l.writtenBits i x).length)
                = ∑ i : Fin t, ((l.writtenBits i x).length + if i = p then 1 else 0) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> omega
            _ = (∑ i : Fin t, (l.writtenBits i x).length) +
                  ∑ i : Fin t, (if i = p then 1 else 0) := Finset.sum_add_distrib
            _ = (∑ i : Fin t, (l.writtenBits i x).length) + 1 := by simp
        simpa [apply_ite List.length] using hstep.symm
      · simp only [BlackboardProto.transcript, BlackboardProto.writtenBits, hb,
          ↓reduceIte, List.length_cons, ihr]
        have hstep : ∑ i : Fin t, (if i = p then (r.writtenBits i x).length + 1
            else (r.writtenBits i x).length) =
            (∑ i : Fin t, (r.writtenBits i x).length) + 1 := by
          calc
            ∑ i : Fin t, (if i = p then (r.writtenBits i x).length + 1
                else (r.writtenBits i x).length)
                = ∑ i : Fin t, ((r.writtenBits i x).length + if i = p then 1 else 0) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> omega
            _ = (∑ i : Fin t, (r.writtenBits i x).length) +
                  ∑ i : Fin t, (if i = p then 1 else 0) := Finset.sum_add_distrib
            _ = (∑ i : Fin t, (r.writtenBits i x).length) + 1 := by simp
        simpa [apply_ite List.length] using hstep.symm

/-- Blackboard transcripts are prefix-free across all inputs. -/
theorem BlackboardProto.transcript_prefixFree {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) : IsPrefixFreeFun D.transcript := by
  induction D with
  | leaf _ => intro _ _ _; rfl
  | write p bit l r ihl ihr =>
      intro x y hp
      simp only [BlackboardProto.transcript] at hp ⊢
      cases hx : bit (x p) <;> cases hy : bit (y p) <;> simp only [hx, hy, Bool.false_eq_true,
        ↓reduceIte] at hp ⊢
      · rcases hp with ⟨t, ht⟩
        have htail : l.transcript x <+: l.transcript y := ⟨t, (List.cons.inj ht).2⟩
        rw [ihl x y htail]
      · rcases hp with ⟨_, ht⟩
        exact absurd (List.cons.inj ht).1 (by decide)
      · rcases hp with ⟨_, ht⟩
        exact absurd (List.cons.inj ht).1 (by decide)
      · rcases hp with ⟨t, ht⟩
        have htail : r.transcript x <+: r.transcript y := ⟨t, (List.cons.inj ht).2⟩
        rw [ihr x y htail]

/-- Equal blackboard transcripts force equal protocol outputs. -/
theorem BlackboardProto.eval_eq_of_transcript_eq {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) {x y : (i : Fin t) → X i}
    (h : D.transcript x = D.transcript y) : D.eval x = D.eval y := by
  induction D with
  | leaf _ => rfl
  | write p bit l r ihl ihr =>
      simp only [BlackboardProto.transcript, BlackboardProto.eval] at h ⊢
      cases hx : bit (x p) <;> cases hy : bit (y p) <;>
        simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact ihl (List.cons.inj h).2
      · exact absurd (List.cons.inj h).1 (by decide)
      · exact absurd (List.cons.inj h).1 (by decide)
      · exact ihr (List.cons.inj h).2

/-- The combinatorial span `span(P)` of a set `P` of `t`-player inputs is the minimal
combinatorial rectangle containing `P`. -/
def spanRect {t : Nat} {X : Fin t → Type*} (P : Set ((i : Fin t) → X i)) :
    Set ((i : Fin t) → X i) :=
  { y | ∀ i : Fin t, ∃ z ∈ P, z i = y i }

private lemma blackboard_transcript_rect {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) :
    ∀ (τ : List Bool) (y : (i : Fin t) → X i),
      (∃ z₀, D.transcript z₀ = τ) →
      (∀ i : Fin t, ∃ z, D.transcript z = τ ∧ z i = y i) →
      D.transcript y = τ := by
  induction D with
  | leaf out =>
      intro τ y ⟨z₀, hz₀⟩ _
      simpa [BlackboardProto.transcript] using hz₀
  | write p bit l r ihl ihr =>
      intro τ y _ h
      obtain ⟨zp, hzp, hzp_eq⟩ := h p
      simp only [BlackboardProto.transcript] at hzp ⊢
      cases hbp : bit (y p)
      · have hbpz : bit (zp p) = false := by rw [hzp_eq, hbp]
        simp only [hbpz, Bool.false_eq_true, ↓reduceIte] at hzp
        subst hzp
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply ihl (l.transcript zp) y ⟨zp, rfl⟩
        intro i
        obtain ⟨zi, hzi, hzi_eq⟩ := h i
        refine ⟨zi, ?_, hzi_eq⟩
        simp only [BlackboardProto.transcript] at hzi
        cases hbzi : bit (zi p) <;> simp only [hbzi, Bool.false_eq_true, ↓reduceIte] at hzi
        · exact (List.cons.inj hzi).2
        · exact absurd (List.cons.inj hzi).1 (by decide)
      · have hbpz : bit (zp p) = true := by rw [hzp_eq, hbp]
        simp only [hbpz, ↓reduceIte] at hzp
        subst hzp
        simp only [↓reduceIte]
        congr 1
        apply ihr (r.transcript zp) y ⟨zp, rfl⟩
        intro i
        obtain ⟨zi, hzi, hzi_eq⟩ := h i
        refine ⟨zi, ?_, hzi_eq⟩
        simp only [BlackboardProto.transcript] at hzi
        cases hbzi : bit (zi p) <;> simp only [hbzi, Bool.false_eq_true, ↓reduceIte] at hzi
        · exact absurd (List.cons.inj hzi).1 (by decide)
        · exact (List.cons.inj hzi).2

/-- **`CK16 Lemma 2.1` (Rectangle Property for Blackboard Protocols):**
Each nonempty transcript equivalence class of a deterministic `t`-player blackboard protocol is a
combinatorial rectangle. Consequently, if a nonempty `P` lies in a single equivalence class then so
does `spanRect P`, and if `D` computes `f` then `f` is constant on `spanRect P`. -/
theorem lem_2_1_rectangle_property {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : BlackboardProto t X Z) (τ : List Bool) (P : Set ((i : Fin t) → X i))
    (hPne : P.Nonempty) (hP : ∀ x ∈ P, D.transcript x = τ) :
    (∀ y ∈ spanRect P, D.transcript y = τ) ∧
    (∀ f : ((i : Fin t) → X i) → Option Z, ComputesPartial D.eval f →
      IsConstantOn f (spanRect P)) := by
  obtain ⟨x₀, hx₀⟩ := hPne
  have hspan : ∀ y ∈ spanRect P, D.transcript y = τ := by
    intro y hy
    exact blackboard_transcript_rect D τ y ⟨x₀, hP x₀ hx₀⟩ fun i =>
      let ⟨z, hzP, hzi⟩ := hy i
      ⟨z, hP z hzP, hzi⟩
  refine ⟨hspan, fun f hf y₁ hy₁ y₂ hy₂ z₁ z₂ hf1 hf2 => ?_⟩
  rw [← hf y₁ z₁ hf1, ← hf y₂ z₂ hf2]
  exact D.eval_eq_of_transcript_eq ((hspan y₁ hy₁).trans (hspan y₂ hy₂).symm)

/-- Anchor to `PNP.DeterministicQueryLiftingCore.MonoRect`: for `t = 2`, every nonempty
transcript equivalence class of a deterministic 2-player blackboard protocol yields a
monochromatic `MonoRect` over `X × Y`. -/
noncomputable def blackboard_two_player_monoRect {X Y Z : Type}
    (D : BlackboardProto 2 (fun i => if i.1 = 0 then X else Y) Z)
    (τ : List Bool) (x₀ : X) (y₀ : Y) : MonoRect X Y Z :=
  open Classical in
  let mkPair : X → Y → ((i : Fin 2) → if i.1 = 0 then X else Y) := fun x y i =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
  { A := fun x => decide (∃ y : Y, D.transcript (mkPair x y) = τ)
    B := fun y => decide (∃ x : X, D.transcript (mkPair x y) = τ)
    val := D.eval (mkPair x₀ y₀) }

/-- Exact semantic agreement of `blackboard_two_player_monoRect`: membership in the rectangle
equals achieving transcript `τ`, forcing constant output `val`. -/
theorem blackboard_two_player_monoRect_spec {X Y Z : Type}
    (D : BlackboardProto 2 (fun i => if i.1 = 0 then X else Y) Z)
    (τ : List Bool) (x₀ : X) (y₀ : Y)
    (h0 : D.transcript (fun i => match i with | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => y₀) = τ) :
    let mkPair : X → Y → ((i : Fin 2) → if i.1 = 0 then X else Y) := fun x y i =>
      match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
    let r := blackboard_two_player_monoRect D τ x₀ y₀
    (∀ x y, r.mem x y = true ↔ D.transcript (mkPair x y) = τ) ∧
    (∀ x y, r.mem x y = true → D.eval (mkPair x y) = r.val) := by
  open Classical in
  intro mkPair r
  have hmem : ∀ x y, r.mem x y = true ↔ D.transcript (mkPair x y) = τ := by
    intro x y
    simp only [r, blackboard_two_player_monoRect, MonoRect.mem, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩
      apply blackboard_transcript_rect D τ (mkPair x y) ⟨mkPair x₀ y₀, h0⟩
      intro i
      match i with
      | ⟨0, _⟩ => exact ⟨mkPair x y', hy', rfl⟩
      | ⟨1, _⟩ => exact ⟨mkPair x' y, hx', rfl⟩
    · intro hxy
      exact ⟨⟨y, hxy⟩, ⟨x, hxy⟩⟩
  refine ⟨hmem, fun x y hr => ?_⟩
  exact D.eval_eq_of_transcript_eq (((hmem x y).mp hr).trans h0.symm)

/-- A finite set `P` of inputs is a `K`-weak-fooling set for `f` if every subset `P₀ ⊆ P` of
cardinality strictly greater than `K` makes `f` nonconstant on `spanRect P₀`. -/
def IsWeakFoolingSet {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (f : ((i : Fin t) → X i) → Option Z) (K : Nat) (P : Finset ((i : Fin t) → X i)) : Prop :=
  ∀ P₀ : Finset ((i : Fin t) → X i), P₀ ⊆ P → K < P₀.card → IsNonconstantOn f (spanRect (P₀ : Set _))

/-- **`CK16 Lemma 2.2` (Weak Fooling Set Bound for Blackboard Protocols):**
If `f` admits a `K`-weak-fooling set `P`, then every deterministic blackboard protocol computing
`f` with total cost at most `C` satisfies `|P| ≤ K · 2^C`, and (for `K > 0`, `|P| > 0`)
`log₂(|P| / K) ≤ C`. -/
theorem lem_2_2_weak_fooling_set_bound {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (f : ((i : Fin t) → X i) → Option Z) (K C : Nat) (P : Finset ((i : Fin t) → X i))
    (hwf : IsWeakFoolingSet f K P)
    (D : BlackboardProto t X Z) (hcomp : ComputesPartial D.eval f)
    (hcost : D.IsTotCostBounded C) :
    P.card ≤ K * 2 ^ C ∧
    (0 < K → 0 < P.card → Real.logb 2 ((P.card : ℝ) / (K : ℝ)) ≤ (C : ℝ)) := by
  classical
  let T : Finset (List Bool) := P.image D.transcript
  have hTpf : IsPrefixFree T := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    exact D.transcript_prefixFree x y huv
  have hTlen : ∀ u ∈ T, u.length ≤ C := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact hcost x
  have hTcard : T.card ≤ 2 ^ C := prefixFree_card_le_two_pow T C hTpf hTlen
  have hfiber : ∀ τ ∈ T, (P.filter fun x => D.transcript x = τ).card ≤ K := by
    intro τ hτ
    by_contra hgt
    have hlt : K < (P.filter fun x => D.transcript x = τ).card := Nat.lt_of_not_ge hgt
    have hne : (↑(P.filter fun x => D.transcript x = τ) : Set ((i : Fin t) → X i)).Nonempty := by
      rcases Finset.mem_image.mp hτ with ⟨x, hxP, hxτ⟩
      exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxP, hxτ⟩)⟩
    have hconst := (lem_2_1_rectangle_property D τ
      (↑(P.filter fun x => D.transcript x = τ) : Set ((i : Fin t) → X i))
      hne fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2).2 f hcomp
    have hnc := hwf (P.filter fun x => D.transcript x = τ) (Finset.filter_subset _ P) hlt
    exact (isNonconstantOn_iff_not_isConstantOn _ _).mp hnc hconst
  have hcard : P.card ≤ K * 2 ^ C := by
    calc
      P.card = ∑ τ ∈ T, (P.filter fun x => D.transcript x = τ).card := by
        rw [Finset.card_eq_sum_card_image D.transcript P]
      _ ≤ ∑ _τ ∈ T, K := Finset.sum_le_sum hfiber
      _ = T.card * K := by simp
      _ = K * T.card := Nat.mul_comm _ _
      _ ≤ K * 2 ^ C := Nat.mul_le_mul_left K hTcard
  refine ⟨hcard, fun hK hP => ?_⟩
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
  rw [Real.rpow_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < K)]
  have hreal : (P.card : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ C := by exact_mod_cast hcard
  linarith

/-! ## Section 3: Discreet Protocols, Neighborhoods, and Strong Fooling Set Bound (`Lem 2.3–2.8`) -/

/-- One oblivious private-message step of a `t`-player discreet protocol: `sender` computes a
prefix-free message from its received history and local input, and sends it privately to
`receiver`. -/
structure DiscreetStep (t : Nat) (X : Fin t → Type*) : Type _ where
  -- Player sending the message in this step.
  sender : Fin t
  -- Player privately receiving the message in this step.
  receiver : Fin t
  -- Message function mapping the sender's received history and local input to a bitstring.
  msg : List Bool → X sender → List Bool
  -- Prefix-freeness of the message range (self-punctuating concatenation).
  prefixFree : ∀ h₁ x₁ h₂ x₂, msg h₁ x₁ <+: msg h₂ x₂ → msg h₁ x₁ = msg h₂ x₂

/-- An oblivious deterministic `t`-player discreet protocol over `(i : Fin t) → X i` outputting
in `Z`. The final step `outStep` sends a prefix-free output message from `outSender` to
`outReceiver`, decoded via `decode`. -/
structure DiscreetProto (t : Nat) (X : Fin t → Type*) (Z : Type*) : Type _ where
  -- Sequence of internal private-message steps.
  steps : List (DiscreetStep t X)
  -- Designated player producing the final output message.
  outSender : Fin t
  -- Receiver of the final output message (may be distinct from `outSender` when `t ≥ 2`).
  outReceiver : Fin t
  -- Final output message function.
  outMsg : List Bool → X outSender → List Bool
  -- Prefix-freeness of the final output message.
  outPrefixFree : ∀ h₁ x₁ h₂ x₂, outMsg h₁ x₁ <+: outMsg h₂ x₂ → outMsg h₁ x₁ = outMsg h₂ x₂
  -- Canonical map decoding the final output message into `Z`.
  decode : List Bool → Z

/-- Package the final output action of `D` as a `DiscreetStep`. -/
def DiscreetProto.outStep {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) : DiscreetStep t X where
  sender := D.outSender
  receiver := D.outReceiver
  msg := D.outMsg
  prefixFree := D.outPrefixFree

/-- Full step list of `D`, including the final output step. -/
def DiscreetProto.allSteps {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) : List (DiscreetStep t X) :=
  D.steps ++ [D.outStep]

/-- Running state of a discreet protocol: per-player received history `recv`, per-player local
transcript `loc` (sent and received messages in chronological order), and concatenated global
transcript `glob`. -/
structure DiscreetState (t : Nat) : Type where
  -- Messages received so far by each player.
  recv : Fin t → List Bool
  -- Local transcript (messages sent or received in order) of each player.
  loc : Fin t → List Bool
  -- Concatenation of all messages sent across all steps so far.
  glob : List Bool

/-- Initial empty state before step `0`. -/
def DiscreetState.init (t : Nat) : DiscreetState t where
  recv := fun _ => []
  loc := fun _ => []
  glob := []

/-- Execute one `DiscreetStep` on input `x` from state `s`. -/
def applyDiscreetStep {t : Nat} {X : Fin t → Type*} (st : DiscreetStep t X)
    (x : (i : Fin t) → X i) (s : DiscreetState t) : DiscreetState t :=
  let m := st.msg (s.recv st.sender) (x st.sender)
  { recv := fun p => if p = st.receiver then s.recv p ++ m else s.recv p
    loc := fun p => if p = st.sender ∨ p = st.receiver then s.loc p ++ m else s.loc p
    glob := s.glob ++ m }

/-- Execute a list of discreet steps sequentially from state `s`. -/
def runDiscreetSteps {t : Nat} {X : Fin t → Type*} :
    List (DiscreetStep t X) → ((i : Fin t) → X i) → DiscreetState t → DiscreetState t
  | [], _, s => s
  | st :: rest, x, s => runDiscreetSteps rest x (applyDiscreetStep st x s)

/-- Incremental local transcript suffix appended to player `i` during `steps` starting from `s`. -/
def deltaLoc {t : Nat} {X : Fin t → Type*} :
    List (DiscreetStep t X) → ((i : Fin t) → X i) → DiscreetState t → Fin t → List Bool
  | [], _, _, _ => []
  | st :: rest, x, s, i =>
      let m := st.msg (s.recv st.sender) (x st.sender)
      let tail := deltaLoc rest x (applyDiscreetStep st x s) i
      if i = st.sender ∨ i = st.receiver then m ++ tail else tail

/-- Incremental global transcript suffix appended during `steps` starting from `s`. -/
def deltaGlob {t : Nat} {X : Fin t → Type*} :
    List (DiscreetStep t X) → ((i : Fin t) → X i) → DiscreetState t → List Bool
  | [], _, _ => []
  | st :: rest, x, s =>
      let m := st.msg (s.recv st.sender) (x st.sender)
      m ++ deltaGlob rest x (applyDiscreetStep st x s)

private lemma runDiscreetSteps_append {t : Nat} {X : Fin t → Type*}
    (l₁ l₂ : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (s : DiscreetState t) :
    runDiscreetSteps (l₁ ++ l₂) x s = runDiscreetSteps l₂ x (runDiscreetSteps l₁ x s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons st rest ih => exact ih (applyDiscreetStep st x s)

private lemma runDiscreetSteps_loc_eq {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (s : DiscreetState t) (i : Fin t) :
    (runDiscreetSteps steps x s).loc i = s.loc i ++ deltaLoc steps x s i := by
  induction steps generalizing s with
  | nil => simp [runDiscreetSteps, deltaLoc]
  | cons st rest ih =>
      rw [runDiscreetSteps, deltaLoc, ih (applyDiscreetStep st x s)]
      dsimp only [applyDiscreetStep]
      split_ifs <;> simp [List.append_assoc]

private lemma runDiscreetSteps_glob_eq {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (s : DiscreetState t) :
    (runDiscreetSteps steps x s).glob = s.glob ++ deltaGlob steps x s := by
  induction steps generalizing s with
  | nil => simp [runDiscreetSteps, deltaGlob]
  | cons st rest ih =>
      rw [runDiscreetSteps, deltaGlob, ih (applyDiscreetStep st x s)]
      dsimp only [applyDiscreetStep]
      rw [List.append_assoc]

private lemma deltaLoc_append {t : Nat} {X : Fin t → Type*}
    (l₁ l₂ : List (DiscreetStep t X)) (x : (i : Fin t) → X i) (s : DiscreetState t) (i : Fin t) :
    deltaLoc (l₁ ++ l₂) x s i =
      deltaLoc l₁ x s i ++ deltaLoc l₂ x (runDiscreetSteps l₁ x s) i := by
  induction l₁ generalizing s with
  | nil => simp [deltaLoc, runDiscreetSteps]
  | cons st rest ih =>
      simp only [List.cons_append, deltaLoc, runDiscreetSteps, ih (applyDiscreetStep st x s)]
      split_ifs <;> simp [List.append_assoc]

/-- Local transcript `D_i(x)` of player `i` on input `x` (including the final output message if
player `i` sends or receives it). -/
def DiscreetProto.localTranscript {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (i : Fin t) (x : (i : Fin t) → X i) : List Bool :=
  (runDiscreetSteps D.allSteps x (DiscreetState.init t)).loc i

/-- Global transcript (concatenation of all step messages) of `D` on input `x`. -/
def DiscreetProto.globalTranscript {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (x : (i : Fin t) → X i) : List Bool :=
  (runDiscreetSteps D.allSteps x (DiscreetState.init t)).glob

/-- Final message sent by `D.outSender` on input `x`. -/
def DiscreetProto.finalMsg {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (x : (i : Fin t) → X i) : List Bool :=
  D.outMsg ((runDiscreetSteps D.steps x (DiscreetState.init t)).recv D.outSender) (x D.outSender)

/-- Output `D_o(x)` of discreet protocol `D` on input `x`. -/
def DiscreetProto.eval {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (x : (i : Fin t) → X i) : Z :=
  D.decode (D.finalMsg x)

/-- A discreet protocol is `B`-bounded if every player's local transcript has length at most `B`
on every input. -/
def DiscreetProto.IsBounded {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (B : Nat) : Prop :=
  ∀ i x, (D.localTranscript i x).length ≤ B

/-- A discreet protocol has no self-messages if every step (including the final output step)
has distinct sender and receiver. -/
def DiscreetProto.NoSelfMessages {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) : Prop :=
  ∀ st ∈ D.allSteps, st.sender ≠ st.receiver

private lemma deltaLoc_prefixFree {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) :
    ∀ (x y : (i : Fin t) → X i) (s₁ s₂ : DiscreetState t) (i : Fin t),
      deltaLoc steps x s₁ i <+: deltaLoc steps y s₂ i →
      deltaLoc steps x s₁ i = deltaLoc steps y s₂ i := by
  induction steps with
  | nil => intro _ _ _ _ _ _; rfl
  | cons st rest ih =>
      intro x y s₁ s₂ i hp
      simp only [deltaLoc] at hp ⊢
      by_cases hi : i = st.sender ∨ i = st.receiver
      · simp only [hi, ↓reduceIte] at hp ⊢
        have hstep := prefixFree_append_prefix
          (st.prefixFree (s₁.recv st.sender) (x st.sender) (s₂.recv st.sender) (y st.sender))
          (st.prefixFree (s₂.recv st.sender) (y st.sender) (s₁.recv st.sender) (x st.sender)) hp
        rw [hstep.1, ih x y (applyDiscreetStep st x s₁) (applyDiscreetStep st y s₂) i hstep.2]
      · simp only [hi, ↓reduceIte] at hp ⊢
        exact ih x y (applyDiscreetStep st x s₁) (applyDiscreetStep st y s₂) i hp

private lemma deltaGlob_prefixFree {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) :
    ∀ (x y : (i : Fin t) → X i) (s₁ s₂ : DiscreetState t),
      deltaGlob steps x s₁ <+: deltaGlob steps y s₂ →
      deltaGlob steps x s₁ = deltaGlob steps y s₂ := by
  induction steps with
  | nil => intro _ _ _ _ _; rfl
  | cons st rest ih =>
      intro x y s₁ s₂ hp
      simp only [deltaGlob] at hp ⊢
      have hstep := prefixFree_append_prefix
        (st.prefixFree (s₁.recv st.sender) (x st.sender) (s₂.recv st.sender) (y st.sender))
        (st.prefixFree (s₂.recv st.sender) (y st.sender) (s₁.recv st.sender) (x st.sender)) hp
      rw [hstep.1, ih x y (applyDiscreetStep st x s₁) (applyDiscreetStep st y s₂) hstep.2]

/-- Every player's local transcript function `D.localTranscript i` is prefix-free. -/
theorem DiscreetProto.localTranscript_prefixFree {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (i : Fin t) : IsPrefixFreeFun (D.localTranscript i) := by
  intro x y hp
  simp only [DiscreetProto.localTranscript, runDiscreetSteps_loc_eq, DiscreetState.init,
    List.nil_append] at hp ⊢
  exact deltaLoc_prefixFree D.allSteps x y (DiscreetState.init t) (DiscreetState.init t) i hp

/-- The global transcript function `D.globalTranscript` is prefix-free. -/
theorem DiscreetProto.globalTranscript_prefixFree {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) : IsPrefixFreeFun D.globalTranscript := by
  intro x y hp
  simp only [DiscreetProto.globalTranscript, runDiscreetSteps_glob_eq, DiscreetState.init,
    List.nil_append] at hp ⊢
  exact deltaGlob_prefixFree D.allSteps x y (DiscreetState.init t) (DiscreetState.init t) hp

/-- **`[CK16-E4]` Prefix-Free Local Transcript Cardinality Bound:**
For any `B`-bounded discreet protocol `D` and any finite subset `F` of inputs, player `i` has at
most `2 ^ B` distinct local transcripts on `F`. -/
theorem DiscreetProto.localTranscript_image_card_le {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (B : Nat) (hB : D.IsBounded B)
    (F : Finset ((i : Fin t) → X i)) (i : Fin t) :
    (F.image (D.localTranscript i)).card ≤ 2 ^ B := by
  apply prefixFree_card_le_two_pow _ B
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    exact D.localTranscript_prefixFree i x y huv
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact hB i x

/-- If two inputs produce the same local transcript for `D.outSender`, they produce the same
final output `D.eval`. -/
theorem DiscreetProto.eval_eq_of_outSender_localTranscript_eq
    {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) {x y : (i : Fin t) → X i}
    (h : D.localTranscript D.outSender x = D.localTranscript D.outSender y) :
    D.eval x = D.eval y := by
  simp only [DiscreetProto.localTranscript, DiscreetProto.allSteps, runDiscreetSteps_loc_eq,
    DiscreetState.init, List.nil_append, deltaLoc_append] at h
  have h1 := prefixFree_append_prefix
    (fun hp => deltaLoc_prefixFree D.steps x y _ _ D.outSender hp)
    (fun hp => deltaLoc_prefixFree D.steps y x _ _ D.outSender hp)
    ⟨[], by simpa using h⟩
  have h2 : deltaLoc [D.outStep] x (runDiscreetSteps D.steps x (DiscreetState.init t)) D.outSender =
      deltaLoc [D.outStep] y (runDiscreetSteps D.steps y (DiscreetState.init t)) D.outSender := by
    rw [h1.1] at h
    exact List.append_cancel_left h
  simp only [deltaLoc, DiscreetProto.outStep, true_or, ↓reduceIte, List.append_nil] at h2
  simp only [DiscreetProto.eval, DiscreetProto.finalMsg, h2]

private lemma sum_deltaLoc_length_eq_two_mul_deltaGlob {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) (hns : ∀ st ∈ steps, st.sender ≠ st.receiver)
    (x : (i : Fin t) → X i) (s : DiscreetState t) :
    ∑ i : Fin t, (deltaLoc steps x s i).length = 2 * (deltaGlob steps x s).length := by
  induction steps generalizing s with
  | nil => simp [deltaLoc, deltaGlob]
  | cons st rest ih =>
      have hne : st.sender ≠ st.receiver := hns st (List.mem_cons_self ..)
      have hrest : ∀ st' ∈ rest, st'.sender ≠ st'.receiver :=
        fun st' hmem => hns st' (List.mem_cons_of_mem st hmem)
      simp only [deltaLoc, deltaGlob, List.length_append]
      set m := st.msg (s.recv st.sender) (x st.sender)
      set s' := applyDiscreetStep st x s
      have hsplit : ∑ i : Fin t,
          (if i = st.sender ∨ i = st.receiver then m ++ deltaLoc rest x s' i
            else deltaLoc rest x s' i).length =
          ∑ i : Fin t, ((if i = st.sender ∨ i = st.receiver then m.length else 0) +
            (deltaLoc rest x s' i).length) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hsplit, Finset.sum_add_distrib, ih hrest s']
      have h2m : ∑ i : Fin t, (if i = st.sender ∨ i = st.receiver then m.length else 0) =
          2 * m.length := by
        have hpair : ∑ i : Fin t, (if i = st.sender ∨ i = st.receiver then m.length else 0) =
            ∑ i : Fin t, ((if i = st.sender then m.length else 0) +
              (if i = st.receiver then m.length else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : i = st.sender
          · subst h1
            simp [hne]
          · by_cases h2 : i = st.receiver
            · subst h2
              simp [h1]
            · simp [h1, h2]
        rw [hpair, Finset.sum_add_distrib]
        simp [two_mul]
      rw [h2m]
      omega

/-- For any `B`-bounded discreet protocol with no self-messages, the global transcript has
length at most `t * B / 2`. -/
theorem DiscreetProto.globalTranscript_length_le {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (B : Nat) (hB : D.IsBounded B) (hns : D.NoSelfMessages)
    (x : (i : Fin t) → X i) :
    2 * (D.globalTranscript x).length ≤ t * B := by
  have hsum : ∑ i : Fin t, (D.localTranscript i x).length = 2 * (D.globalTranscript x).length := by
    simp only [DiscreetProto.localTranscript, DiscreetProto.globalTranscript,
      runDiscreetSteps_loc_eq, runDiscreetSteps_glob_eq, DiscreetState.init, List.nil_append]
    exact sum_deltaLoc_length_eq_two_mul_deltaGlob D.allSteps hns x (DiscreetState.init t)
  rw [← hsum]
  calc
    ∑ i : Fin t, (D.localTranscript i x).length ≤ ∑ _i : Fin t, B :=
      Finset.sum_le_sum fun i _ => hB i x
    _ = t * B := by simp

private lemma runDiscreetSteps_update_equiv {t : Nat} {X : Fin t → Type*}
    (steps : List (DiscreetStep t X)) (i : Fin t) :
    ∀ (x y : (j : Fin t) → X j) (sx sy sz : DiscreetState t),
      (∀ j, j ≠ i → sz.recv j = sx.recv j ∧ sz.loc j = sx.loc j) →
      sz.recv i = sy.recv i →
      deltaLoc steps x sx i = deltaLoc steps y sy i →
      (∀ j, j ≠ i →
        (runDiscreetSteps steps (Function.update x i (y i)) sz).recv j =
          (runDiscreetSteps steps x sx).recv j ∧
        (runDiscreetSteps steps (Function.update x i (y i)) sz).loc j =
          (runDiscreetSteps steps x sx).loc j) ∧
      (runDiscreetSteps steps (Function.update x i (y i)) sz).recv i =
        (runDiscreetSteps steps y sy).recv i ∧
      deltaLoc steps (Function.update x i (y i)) sz i = deltaLoc steps y sy i := by
  induction steps with
  | nil =>
      intro x y sx sy sz hj hi _
      exact ⟨hj, hi, rfl⟩
  | cons st rest ih =>
      intro x y sx sy sz hj hi hloc
      set z := Function.update x i (y i)
      set mx := st.msg (sx.recv st.sender) (x st.sender)
      set my := st.msg (sy.recv st.sender) (y st.sender)
      set mz := st.msg (sz.recv st.sender) (z st.sender)
      have hmz_eq : (st.sender = i → mz = my) ∧ (st.sender ≠ i → mz = mx) := by
        constructor
        · intro hs
          subst hs
          simp only [mz, my, z, Function.update_self, hi]
        · intro hs
          simp only [mz, mx, z, Function.update_of_ne hs, (hj st.sender hs).1]
      have hmsg_and_tail :
          (i = st.sender ∨ i = st.receiver →
            mx = my ∧
            deltaLoc rest x (applyDiscreetStep st x sx) i =
              deltaLoc rest y (applyDiscreetStep st y sy) i) ∧
          (¬(i = st.sender ∨ i = st.receiver) →
            deltaLoc rest x (applyDiscreetStep st x sx) i =
              deltaLoc rest y (applyDiscreetStep st y sy) i) := by
        constructor
        · intro hinv
          simp only [deltaLoc, hinv, ↓reduceIte] at hloc
          have hp := prefixFree_append_prefix
            (st.prefixFree (sx.recv st.sender) (x st.sender) (sy.recv st.sender) (y st.sender))
            (st.prefixFree (sy.recv st.sender) (y st.sender) (sx.recv st.sender) (x st.sender))
            ⟨[], by simpa using hloc⟩
          have htail : deltaLoc rest x (applyDiscreetStep st x sx) i =
              deltaLoc rest y (applyDiscreetStep st y sy) i := by
            rw [hp.1] at hloc
            exact List.append_cancel_left hloc
          exact ⟨hp.1, htail⟩
        · intro hninv
          simp only [deltaLoc, hninv, ↓reduceIte] at hloc
          exact hloc
      have hmz_x : mz = mx := by
        by_cases hs : st.sender = i
        · have h1 := hmz_eq.1 hs
          have h2 := (hmsg_and_tail.1 (Or.inl hs.symm)).1
          exact h1.trans h2.symm
        · exact hmz_eq.2 hs
      have hmz_y : i = st.sender ∨ i = st.receiver → mz = my := fun hinv =>
        hmz_x.trans (hmsg_and_tail.1 hinv).1
      have htail_eq :
          deltaLoc rest x (applyDiscreetStep st x sx) i =
            deltaLoc rest y (applyDiscreetStep st y sy) i := by
        by_cases hinv : i = st.sender ∨ i = st.receiver
        · exact (hmsg_and_tail.1 hinv).2
        · exact hmsg_and_tail.2 hinv
      have hj' : ∀ j, j ≠ i →
          (applyDiscreetStep st z sz).recv j = (applyDiscreetStep st x sx).recv j ∧
          (applyDiscreetStep st z sz).loc j = (applyDiscreetStep st x sx).loc j := by
        intro j hji
        simp only [applyDiscreetStep]
        have hmz_x' : st.msg (sz.recv st.sender) (z st.sender) =
            st.msg (sx.recv st.sender) (x st.sender) := hmz_x
        constructor
        · split_ifs
          · rw [(hj j hji).1, hmz_x']
          · exact (hj j hji).1
        · split_ifs
          · rw [(hj j hji).2, hmz_x']
          · exact (hj j hji).2
      have hi' : (applyDiscreetStep st z sz).recv i = (applyDiscreetStep st y sy).recv i := by
        simp only [applyDiscreetStep]
        split_ifs with hrec
        · have hmz_y' : st.msg (sz.recv st.sender) (z st.sender) =
              st.msg (sy.recv st.sender) (y st.sender) := hmz_y (Or.inr hrec)
          rw [hi, hmz_y']
        · exact hi
      have hih := ih x y (applyDiscreetStep st x sx) (applyDiscreetStep st y sy)
        (applyDiscreetStep st z sz) hj' hi' htail_eq
      refine ⟨hih.1, hih.2.1, ?_⟩
      simp only [deltaLoc]
      split_ifs with hinv
      · have hmz_y' : st.msg (sz.recv st.sender) (z st.sender) =
            st.msg (sy.recv st.sender) (y st.sender) := hmz_y hinv
        rw [hmz_y', hih.2.2]
      · exact hih.2.2

/-- **`CK16 Lemma 2.4` (`i`-Equivalence Paste Lemma):**
If `x` and `y` have identical local transcripts for player `i` in a discreet protocol `D`, then
pasting `y i` into the `i`-th coordinate of `x` yields an input `Function.update x i (y i)` that
is fully equivalent to `x` (identical local transcript for every player and identical output). -/
theorem lem_2_4_iEquiv_update_equiv {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (i : Fin t) {x y : (j : Fin t) → X j}
    (hi : D.localTranscript i x = D.localTranscript i y) :
    (∀ j : Fin t, D.localTranscript j (Function.update x i (y i)) = D.localTranscript j x) ∧
    D.eval (Function.update x i (y i)) = D.eval x := by
  have hdelta : deltaLoc D.allSteps x (DiscreetState.init t) i =
      deltaLoc D.allSteps y (DiscreetState.init t) i := by
    simpa [DiscreetProto.localTranscript, runDiscreetSteps_loc_eq, DiscreetState.init] using hi
  have hrun := runDiscreetSteps_update_equiv D.allSteps i x y
    (DiscreetState.init t) (DiscreetState.init t) (DiscreetState.init t)
    (fun _ _ => ⟨rfl, rfl⟩) rfl hdelta
  have hloc : ∀ j : Fin t,
      D.localTranscript j (Function.update x i (y i)) = D.localTranscript j x := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [DiscreetProto.localTranscript, runDiscreetSteps_loc_eq, DiscreetState.init,
        List.nil_append]
      exact hrun.2.2.trans hdelta.symm
    · exact (hrun.1 j hji).2
  exact ⟨hloc, D.eval_eq_of_outSender_localTranscript_eq (hloc D.outSender)⟩

/-- A `t`-player neighborhood `N = (F₁, ..., F_t)` within a finite set `F` of inputs, with
nonempty `core(N) = ⋂_i F_i`. -/
structure Neighborhood {t : Nat} {X : Fin t → Type*} (F : Finset ((i : Fin t) → X i)) where
  -- Coordinate family `F_i ⊆ F` for each player `i`.
  part : Fin t → Finset ((i : Fin t) → X i)
  -- Each `F_i` is contained in `F`.
  sub : ∀ i, part i ⊆ F
  -- Nonemptiness of the intersection `core(N) = ⋂_i F_i`.
  core_nonempty : ∃ x₀, ∀ i, x₀ ∈ part i

/-- Width `wid(N) = min_i |F_i|` of a neighborhood `N` (with `0 < t`). -/
def Neighborhood.wid {t : Nat} {X : Fin t → Type*} {F : Finset ((i : Fin t) → X i)}
    (ht : 0 < t) (N : Neighborhood F) : Nat :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) fun i => (N.part i).card

/-- Every part of a neighborhood has cardinality at least `N.wid ht`. -/
theorem Neighborhood.wid_le {t : Nat} {X : Fin t → Type*} {F : Finset ((i : Fin t) → X i)}
    (ht : 0 < t) (N : Neighborhood F) (i : Fin t) : N.wid ht ≤ (N.part i).card :=
  Finset.inf'_le (f := fun j => (N.part j).card) (Finset.mem_univ i)

/-- If every part has cardinality at least `k`, then `k ≤ N.wid ht`. -/
theorem Neighborhood.le_wid {t : Nat} {X : Fin t → Type*} {F : Finset ((i : Fin t) → X i)}
    (ht : 0 < t) (N : Neighborhood F) (k : Nat) (hk : ∀ i, k ≤ (N.part i).card) :
    k ≤ N.wid ht :=
  (Finset.le_inf'_iff _ _).mpr fun i _ => hk i

/-- Span `span(N) = proj₁(F₁) × ... × proj_t(F_t)` of a neighborhood `N`. -/
def Neighborhood.span {t : Nat} {X : Fin t → Type*} {F : Finset ((i : Fin t) → X i)}
    (N : Neighborhood F) : Set ((i : Fin t) → X i) :=
  { y | ∀ i : Fin t, ∃ z ∈ N.part i, z i = y i }

/-- Every element in `core(N)` lies in `span(N)`. -/
theorem Neighborhood.core_mem_span {t : Nat} {X : Fin t → Type*}
    {F : Finset ((i : Fin t) → X i)} (N : Neighborhood F) {x : (i : Fin t) → X i}
    (hx : ∀ i, x ∈ N.part i) : x ∈ N.span :=
  fun i => ⟨x, hx i, rfl⟩

/-- A discreet protocol `D` is smooth on neighborhood `N` if each `N.part i` lies within a single
`i`-equivalence class of `D`. -/
def DiscreetProto.IsSmoothOn {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) {F : Finset ((i : Fin t) → X i)} (N : Neighborhood F) : Prop :=
  ∀ i : Fin t, ∀ x ∈ N.part i, ∀ y ∈ N.part i, D.localTranscript i x = D.localTranscript i y

/-- **`CK16 Lemma 2.3` (Generalized Rectangle Property):**
If a discreet protocol `D` is smooth on neighborhood `N`, then every input in `N.span` is
equivalent to every input in `core(N)`. Consequently, if `D` computes `f`, then `f` is constant
on `N.span`. -/
theorem lem_2_3_generalized_rectangle_property {t : Nat} {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) {F : Finset ((i : Fin t) → X i)} (N : Neighborhood F)
    (hsmooth : D.IsSmoothOn N) :
    (∀ x, (∀ i, x ∈ N.part i) → ∀ y ∈ N.span,
      (∀ j, D.localTranscript j y = D.localTranscript j x) ∧ D.eval y = D.eval x) ∧
    (∀ f : ((i : Fin t) → X i) → Option Z, ComputesPartial D.eval f → IsConstantOn f N.span) := by
  have hmain : ∀ x, (∀ i, x ∈ N.part i) → ∀ y ∈ N.span,
      (∀ j, D.localTranscript j y = D.localTranscript j x) ∧ D.eval y = D.eval x := by
    intro x hx y hy
    let hybrid : Nat → ((j : Fin t) → X j) := fun k j => if j.1 < k then y j else x j
    have hind : ∀ k ≤ t, ∀ j : Fin t, D.localTranscript j (hybrid k) = D.localTranscript j x := by
      intro k
      induction k with
      | zero =>
          intro _ j
          have h0 : hybrid 0 = x := by funext j; simp [hybrid]
          rw [h0]
      | succ k ih =>
          intro hk
          let idx : Fin t := ⟨k, hk⟩
          have hih := ih (Nat.le_of_succ_le hk)
          obtain ⟨z, hz, hzy⟩ := hy idx
          have hzx : D.localTranscript idx x = D.localTranscript idx z :=
            hsmooth idx x (hx idx) z hz
          have hx' := (lem_2_4_iEquiv_update_equiv D idx hzx).1
          have hxi_eq : D.localTranscript idx (hybrid k) =
              D.localTranscript idx (Function.update x idx (z idx)) := by
            rw [hih idx, hx' idx]
          have hstep := (lem_2_4_iEquiv_update_equiv D idx hxi_eq).1
          have hupd : Function.update (hybrid k) idx (Function.update x idx (z idx) idx) =
              hybrid (k + 1) := by
            funext j
            by_cases hje : j = idx
            · subst hje
              simp only [Function.update_self, hzy, hybrid, idx, Nat.lt_succ_self, ↓reduceIte]
            · simp only [Function.update_of_ne hje, hybrid]
              have hne : j.1 ≠ k := fun h => hje (Fin.ext h)
              have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
              simp [hiff]
          intro j
          rw [← hupd, hstep j, hih j]
    have hfin : hybrid t = y := by
      funext j
      simp [hybrid, j.2]
    have hloc : ∀ j, D.localTranscript j y = D.localTranscript j x := by
      intro j
      simpa [hfin] using hind t le_rfl j
    exact ⟨hloc, D.eval_eq_of_outSender_localTranscript_eq (hloc D.outSender)⟩
  refine ⟨hmain, fun f hf y₁ hy₁ y₂ hy₂ z₁ z₂ hf1 hf2 => ?_⟩
  obtain ⟨x₀, hx₀⟩ := N.core_nonempty
  rw [← hf y₁ z₁ hf1, ← hf y₂ z₂ hf2, (hmain x₀ hx₀ y₁ hy₁).2, (hmain x₀ hx₀ y₂ hy₂).2]

/-- **`CK16 Observation 2.6` (Small Partition Blocks Counting Bound):**
If a finite nonempty set `S` is partitioned by `c : α → β` into at most `L` blocks, then for any
real `A > 0` the number of elements lying in blocks of size strictly less than `|S| / (A · L)` is
strictly less than `|S| / A`. -/
theorem obs_2_6_small_blocks_card_lt {α β : Type*} [DecidableEq β]
    (S : Finset α) (hSne : S.Nonempty) (c : α → β) (L : Nat) (hL : (S.image c).card ≤ L)
    (A : ℝ) (hA : 0 < A) (hLpos : 0 < L) :
    ((S.filter fun x => ((S.filter fun y => c y = c x).card : ℝ) <
      (S.card : ℝ) / (A * (L : ℝ))).card : ℝ) < (S.card : ℝ) / A := by
  classical
  let thresh : ℝ := (S.card : ℝ) / (A * (L : ℝ))
  let Small : Finset α := S.filter fun x => ((S.filter fun y => c y = c x).card : ℝ) < thresh
  let Bsmall : Finset β := (S.image c).filter fun b => ((S.filter fun y => c y = b).card : ℝ) < thresh
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hpart : Small.card = ∑ b ∈ Bsmall, (S.filter fun y => c y = b).card := by
    have hbi : Small = Bsmall.biUnion fun b => S.filter fun y => c y = b := by
      ext x
      simp only [Small, Bsmall, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hxS, hxlt⟩
        exact ⟨c x, ⟨⟨x, hxS, rfl⟩, hxlt⟩, hxS, rfl⟩
      · rintro ⟨b, ⟨_, hblt⟩, hxS, hcx⟩
        subst hcx
        exact ⟨hxS, hblt⟩
    rw [hbi, Finset.card_biUnion]
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  by_cases hBne : Bsmall.Nonempty
  · have hsum_lt : (∑ b ∈ Bsmall, ((S.filter fun y => c y = b).card : ℝ)) <
        ∑ _b ∈ Bsmall, thresh :=
      Finset.sum_lt_sum_of_nonempty hBne fun b hb => (Finset.mem_filter.mp hb).2
    have hBcard : (Bsmall.card : ℝ) ≤ (L : ℝ) := by
      have hle : Bsmall.card ≤ (S.image c).card := Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast hle.trans hL
    have hthresh_nn : 0 ≤ thresh := by positivity
    calc
      (Small.card : ℝ) = ∑ b ∈ Bsmall, ((S.filter fun y => c y = b).card : ℝ) := by
        exact_mod_cast hpart
      _ < ∑ _b ∈ Bsmall, thresh := hsum_lt
      _ = (Bsmall.card : ℝ) * thresh := by simp
      _ ≤ (L : ℝ) * thresh := mul_le_mul_of_nonneg_right hBcard hthresh_nn
      _ = (S.card : ℝ) / A := by
        have hLne : (L : ℝ) ≠ 0 := by positivity
        dsimp only [thresh]
        field_simp [hLne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    have hzero : Small.card = 0 := by rw [hpart, hBne, Finset.sum_empty]
    rw [hzero, Nat.cast_zero]
    positivity

/-- **`CK16 Lemma 2.5` (Existence of Large-Width Smooth Neighborhood):**
For every `B`-bounded `t`-player discreet protocol `D` (`0 < t`) and every nonempty finite set
`F` of inputs, there exists a neighborhood `N` within `F` on which `D` is smooth and whose width
satisfies `|F| ≤ t · 2^B · wid(N)` (equivalently `|F| / (t · 2^B) ≤ wid(N)`). -/
theorem lem_2_5_exists_smooth_neighborhood {t : Nat} (ht : 0 < t) {X : Fin t → Type*} {Z : Type*}
    (D : DiscreetProto t X Z) (B : Nat) (hB : D.IsBounded B)
    (F : Finset ((i : Fin t) → X i)) (hFne : F.Nonempty) :
    ∃ N : Neighborhood F, D.IsSmoothOn N ∧
      F.card ≤ t * 2 ^ B * N.wid ht ∧
      (F.card : ℝ) / ((t : ℝ) * (2 : ℝ) ^ B) ≤ (N.wid ht : ℝ) := by
  classical
  let bad : Fin t → Finset ((i : Fin t) → X i) := fun i =>
    F.filter fun x => ((F.filter fun y => D.localTranscript i y = D.localTranscript i x).card : ℝ) <
      (F.card : ℝ) / ((t : ℝ) * ((2 ^ B : Nat) : ℝ))
  have hbad_lt : ∀ i : Fin t, ((bad i).card : ℝ) < (F.card : ℝ) / (t : ℝ) := fun i =>
    obs_2_6_small_blocks_card_lt F hFne (D.localTranscript i) (2 ^ B)
      (D.localTranscript_image_card_le B hB F i) (t : ℝ) (by positivity) (by positivity)
  have hunion_lt : (((Finset.univ.biUnion bad).card : ℝ)) < (F.card : ℝ) := by
    have hcard_le : (Finset.univ.biUnion bad).card ≤ ∑ i : Fin t, (bad i).card :=
      Finset.card_biUnion_le
    have hreal_le : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ i : Fin t, ((bad i).card : ℝ) := by
      exact_mod_cast hcard_le
    have hsum_lt : (∑ i : Fin t, ((bad i).card : ℝ)) < ∑ _i : Fin t, ((F.card : ℝ) / (t : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) fun i _ => hbad_lt i
    have htne : (t : ℝ) ≠ 0 := by positivity
    calc
      ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ i : Fin t, ((bad i).card : ℝ) := hreal_le
      _ < ∑ _i : Fin t, ((F.card : ℝ) / (t : ℝ)) := hsum_lt
      _ = (t : ℝ) * ((F.card : ℝ) / (t : ℝ)) := by simp
      _ = (F.card : ℝ) := mul_div_cancel₀ _ htne
  have hex : ∃ x ∈ F, x ∉ Finset.univ.biUnion bad := by
    by_contra hall
    push Not at hall
    have hsub : F ⊆ Finset.univ.biUnion bad := hall
    have hle : (F.card : ℝ) ≤ ((Finset.univ.biUnion bad).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  obtain ⟨x, hxF, hxnbad⟩ := hex
  let N : Neighborhood F :=
    { part := fun i => F.filter fun y => D.localTranscript i y = D.localTranscript i x
      sub := fun _ => Finset.filter_subset _ F
      core_nonempty := ⟨x, fun i => Finset.mem_filter.mpr ⟨hxF, rfl⟩⟩ }
  have hsmooth : D.IsSmoothOn N := by
    intro i u hu v hv
    exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  have hpart_ge : ∀ i : Fin t,
      (F.card : ℝ) / ((t : ℝ) * (2 : ℝ) ^ B) ≤ ((N.part i).card : ℝ) := by
    intro i
    have hxni : x ∉ bad i := fun hi => hxnbad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hnotlt : ¬ (((N.part i).card : ℝ) < (F.card : ℝ) / ((t : ℝ) * ((2 ^ B : Nat) : ℝ))) :=
      fun hlt => hxni (Finset.mem_filter.mpr ⟨hxF, hlt⟩)
    push Not at hnotlt
    simpa [Nat.cast_pow] using hnotlt
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) (fun i => (N.part i).card)
  have hwid_real : (F.card : ℝ) / ((t : ℝ) * (2 : ℝ) ^ B) ≤ (N.wid ht : ℝ) := by
    have hweq : N.wid ht = (N.part i₀).card := hi₀
    rw [hweq]
    exact hpart_ge i₀
  have hwid_nat : F.card ≤ t * 2 ^ B * N.wid ht := by
    have hpos : (0 : ℝ) < (t : ℝ) * (2 : ℝ) ^ B := by positivity
    have hmul : (F.card : ℝ) ≤ (N.wid ht : ℝ) * ((t : ℝ) * (2 : ℝ) ^ B) :=
      (div_le_iff₀ hpos).mp hwid_real
    have hmul' : (F.card : ℝ) ≤ ((t * 2 ^ B * N.wid ht : Nat) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hmul'
  exact ⟨N, hsmooth, hwid_nat, hwid_real⟩

/-- **`CK16 Lemma 2.2` (Discreet Weak Fooling Set Bound):**
If `f` admits a `K`-weak-fooling set `P`, then every `B`-bounded `t`-player discreet protocol
with no self-messages computing `f` satisfies `|P| ≤ K · 2^(t B / 2)` and
`(2 / t) · log₂(|P| / K) ≤ B`. -/
theorem lem_2_2_discreet_weak_fooling_bound {t : Nat} (ht : 0 < t) {X : Fin t → Type*} {Z : Type*}
    (f : ((i : Fin t) → X i) → Option Z) (K B : Nat) (P : Finset ((i : Fin t) → X i))
    (hwf : IsWeakFoolingSet f K P)
    (D : DiscreetProto t X Z) (hcomp : ComputesPartial D.eval f)
    (hB : D.IsBounded B) (hns : D.NoSelfMessages) :
    P.card ≤ K * 2 ^ (t * B / 2) ∧
    (0 < K → 0 < P.card → (2 : ℝ) / (t : ℝ) * Real.logb 2 ((P.card : ℝ) / (K : ℝ)) ≤ (B : ℝ)) := by
  classical
  let G : Finset (List Bool) := P.image D.globalTranscript
  have hGpf : IsPrefixFree G := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    exact D.globalTranscript_prefixFree x y huv
  have hGlen : ∀ u ∈ G, u.length ≤ t * B / 2 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    have h2 := D.globalTranscript_length_le B hB hns x
    omega
  have hGcard : G.card ≤ 2 ^ (t * B / 2) := prefixFree_card_le_two_pow G (t * B / 2) hGpf hGlen
  -- Same global transcript implies identical messages at every step, hence identical local
  -- transcripts for every player, so the fiber is a smooth neighborhood `(P_τ, ..., P_τ)`.
  have hglob_imp_loc : ∀ (steps : List (DiscreetStep t X)) (x y : (i : Fin t) → X i)
      (s₁ s₂ : DiscreetState t),
      deltaGlob steps x s₁ = deltaGlob steps y s₂ →
      ∀ i : Fin t, deltaLoc steps x s₁ i = deltaLoc steps y s₂ i := by
    intro steps
    induction steps with
    | nil => intro _ _ _ _ _ _; rfl
    | cons st rest ih =>
        intro x y s₁ s₂ hglob i
        simp only [deltaGlob] at hglob
        have hp := prefixFree_append_prefix
          (st.prefixFree (s₁.recv st.sender) (x st.sender) (s₂.recv st.sender) (y st.sender))
          (st.prefixFree (s₂.recv st.sender) (y st.sender) (s₁.recv st.sender) (x st.sender))
          ⟨[], by simpa using hglob⟩
        have htail : deltaGlob rest x (applyDiscreetStep st x s₁) =
            deltaGlob rest y (applyDiscreetStep st y s₂) := by
          rw [hp.1] at hglob
          exact List.append_cancel_left hglob
        simp only [deltaLoc]
        split_ifs
        · rw [hp.1, ih x y _ _ htail i]
        · exact ih x y _ _ htail i
  have hfiber : ∀ τ ∈ G, (P.filter fun x => D.globalTranscript x = τ).card ≤ K := by
    intro τ hτ
    by_contra hgt
    have hlt : K < (P.filter fun x => D.globalTranscript x = τ).card := Nat.lt_of_not_ge hgt
    rcases Finset.mem_image.mp hτ with ⟨x₀, hx₀P, hx₀τ⟩
    let Pτ := P.filter fun x => D.globalTranscript x = τ
    let N : Neighborhood P :=
      { part := fun _ => Pτ
        sub := fun _ => Finset.filter_subset _ P
        core_nonempty := ⟨x₀, fun _ => Finset.mem_filter.mpr ⟨hx₀P, hx₀τ⟩⟩ }
    have hsmooth : D.IsSmoothOn N := by
      intro i u hu v hv
      have hguv : D.globalTranscript u = D.globalTranscript v :=
        (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      simp only [DiscreetProto.localTranscript, DiscreetProto.globalTranscript,
        runDiscreetSteps_loc_eq, runDiscreetSteps_glob_eq, DiscreetState.init,
        List.nil_append] at hguv ⊢
      exact hglob_imp_loc D.allSteps u v _ _ hguv i
    have hconst := (lem_2_3_generalized_rectangle_property D N hsmooth).2 f hcomp
    have hspan_eq : N.span = spanRect (Pτ : Set _) := rfl
    rw [hspan_eq] at hconst
    exact (isNonconstantOn_iff_not_isConstantOn _ _).mp
      (hwf Pτ (Finset.filter_subset _ P) hlt) hconst
  have hcard : P.card ≤ K * 2 ^ (t * B / 2) := by
    calc
      P.card = ∑ τ ∈ G, (P.filter fun x => D.globalTranscript x = τ).card := by
        rw [Finset.card_eq_sum_card_image D.globalTranscript P]
      _ ≤ ∑ _τ ∈ G, K := Finset.sum_le_sum hfiber
      _ = G.card * K := by simp
      _ = K * G.card := Nat.mul_comm _ _
      _ ≤ K * 2 ^ (t * B / 2) := Nat.mul_le_mul_left K hGcard
  refine ⟨hcard, fun hK hP => ?_⟩
  have hlog : Real.logb 2 ((P.card : ℝ) / (K : ℝ)) ≤ ((t * B / 2 : Nat) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    rw [Real.rpow_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))]
    have hreal : (P.card : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (t * B / 2) := by exact_mod_cast hcard
    linarith
  have hdiv_le : ((t * B / 2 : Nat) : ℝ) ≤ (t : ℝ) * (B : ℝ) / 2 := by
    have h2 : 2 * (t * B / 2) ≤ t * B := Nat.mul_div_le (t * B) 2
    have h2r : (2 : ℝ) * ((t * B / 2 : Nat) : ℝ) ≤ (t : ℝ) * (B : ℝ) := by exact_mod_cast h2
    linarith
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  calc
    (2 : ℝ) / (t : ℝ) * Real.logb 2 ((P.card : ℝ) / (K : ℝ))
        ≤ (2 : ℝ) / (t : ℝ) * ((t : ℝ) * (B : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (hlog.trans hdiv_le) (by positivity)
    _ = (B : ℝ) := by field_simp [ne_of_gt htpos]

/-- **`CK16 Definition 2.7` (`K`-Strong-Fooling Set):**
A finite set `F` of inputs is a `K`-strong-fooling set for `f` if every neighborhood `N` within `F`
of width strictly greater than `K` makes `f` nonconstant on `N.span`. -/
def IsStrongFoolingSet {t : Nat} (ht : 0 < t) {X : Fin t → Type*} {Z : Type*}
    (f : ((i : Fin t) → X i) → Option Z) (K : Nat) (F : Finset ((i : Fin t) → X i)) : Prop :=
  ∀ N : Neighborhood F, K < N.wid ht → IsNonconstantOn f N.span

/-- **`CK16 Lemma 2.8` (Strong Fooling Set Bound):**
If `F` is a nonempty `K`-strong-fooling set for `f` (`0 < t`), then every `B`-bounded discreet
protocol computing `f` satisfies `|F| ≤ t · 2^B · K`, and (when `0 < K`)
`log₂(|F| / (t · K)) ≤ B`. -/
theorem lem_2_8_strong_fooling_set_bound {t : Nat} (ht : 0 < t) {X : Fin t → Type*} {Z : Type*}
    (f : ((i : Fin t) → X i) → Option Z) (K B : Nat) (F : Finset ((i : Fin t) → X i))
    (hFne : F.Nonempty) (hsfs : IsStrongFoolingSet ht f K F)
    (D : DiscreetProto t X Z) (hcomp : ComputesPartial D.eval f) (hB : D.IsBounded B) :
    F.card ≤ t * 2 ^ B * K ∧
    (0 < K → Real.logb 2 ((F.card : ℝ) / ((t : ℝ) * (K : ℝ))) ≤ (B : ℝ)) := by
  obtain ⟨N, hsmooth, hwid_nat, _⟩ := lem_2_5_exists_smooth_neighborhood ht D B hB F hFne
  have hconst := (lem_2_3_generalized_rectangle_property D N hsmooth).2 f hcomp
  have hwid_le : N.wid ht ≤ K := by
    by_contra hgt
    have hnc := hsfs N (Nat.lt_of_not_ge hgt)
    exact (isNonconstantOn_iff_not_isConstantOn _ _).mp hnc hconst
  have hnat : F.card ≤ t * 2 ^ B * K :=
    hwid_nat.trans (Nat.mul_le_mul_left (t * 2 ^ B) hwid_le)
  refine ⟨hnat, fun hK => ?_⟩
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFne.card_pos
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
  rw [Real.rpow_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) * (K : ℝ))]
  have hreal : (F.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ B * (K : ℝ) := by exact_mod_cast hnat
  linarith

/-! ## Section 4: Multi-Player Equality Lower Bounds and `O(1)` vs `Ω(n)` Separation -/

/-- **`CK16 Observation 3.1` (`ℕ` form):** For all `0 ≤ k ≤ ℓ ≤ n`,
`n^k · C(ℓ, k) ≤ ℓ^k · C(n, k)`. -/
theorem obs_3_1_choose_nat {k ℓ n : Nat} (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n) :
    n ^ k * ℓ.choose k ≤ ℓ ^ k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hih := ih (Nat.le_of_succ_le hkℓ)
      have hstep : n * (ℓ - k) ≤ ℓ * (n - k) := by
        zify [show k ≤ ℓ by omega, show k ≤ n by omega]
        nlinarith
      have hmul : (n ^ k * ℓ.choose k) * (n * (ℓ - k)) ≤
          (ℓ ^ k * n.choose k) * (ℓ * (n - k)) :=
        Nat.mul_le_mul hih hstep
      have h1 : (n ^ k * ℓ.choose k) * (n * (ℓ - k)) =
          (k + 1) * (n ^ (k + 1) * ℓ.choose (k + 1)) := by
        have hch : ℓ.choose (k + 1) * (k + 1) = ℓ.choose k * (ℓ - k) :=
          Nat.choose_succ_right_eq ℓ k
        calc
          (n ^ k * ℓ.choose k) * (n * (ℓ - k))
              = (n ^ k * n) * (ℓ.choose k * (ℓ - k)) := by ring
          _ = n ^ (k + 1) * (ℓ.choose (k + 1) * (k + 1)) := by rw [← pow_succ, ← hch]
          _ = (k + 1) * (n ^ (k + 1) * ℓ.choose (k + 1)) := by ring
      have h2 : (ℓ ^ k * n.choose k) * (ℓ * (n - k)) =
          (k + 1) * (ℓ ^ (k + 1) * n.choose (k + 1)) := by
        have hch : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
          Nat.choose_succ_right_eq n k
        calc
          (ℓ ^ k * n.choose k) * (ℓ * (n - k))
              = (ℓ ^ k * ℓ) * (n.choose k * (n - k)) := by ring
          _ = ℓ ^ (k + 1) * (n.choose (k + 1) * (k + 1)) := by rw [← pow_succ, ← hch]
          _ = (k + 1) * (ℓ ^ (k + 1) * n.choose (k + 1)) := by ring
      rw [h1, h2] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- **`CK16 Observation 3.1` (`ℝ` form):** For `0 ≤ k ≤ ℓ ≤ n` with `0 < ℓ`,
`(n / ℓ)^k ≤ C(n, k) / C(ℓ, k)`. -/
theorem obs_3_1_choose_ratio_ge_pow {k ℓ n : Nat} (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n) (hℓ : 0 < ℓ) :
    ((n : ℝ) / (ℓ : ℝ)) ^ k ≤ (n.choose k : ℝ) / (ℓ.choose k : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  have hchpos : (0 : ℝ) < (ℓ.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkℓ
  rw [div_pow, div_le_div_iff₀ hℓpos hchpos]
  have hnat : n ^ k * ℓ.choose k ≤ n.choose k * ℓ ^ k := by
    rw [Nat.mul_comm (n.choose k)]
    exact obs_3_1_choose_nat hkℓ hℓn
  exact_mod_cast hnat

/-- The `t`-player Equal-vs-Distinct promise problem `EQ-DIST_{n, t}` over `{0, 1}^n`. -/
def eqDistFn (n t : Nat) (x : Fin t → (Fin n → Bool)) : Option Bool :=
  open Classical in
  if ∀ i j : Fin t, x i = x j then some true
  else if ∀ i j : Fin t, i ≠ j → x i ≠ x j then some false
  else none

/-- Diagonal fooling set `{ x^{⊗ t} | x ∈ {0, 1}^n }` for `EQ-DIST_{n, t}`. -/
def eqDistFoolingSet (n t : Nat) : Finset (Fin t → (Fin n → Bool)) :=
  Finset.univ.image fun (v : Fin n → Bool) (_ : Fin t) => v

private lemma eqDistFoolingSet_card (n t : Nat) (ht : 0 < t) :
    (eqDistFoolingSet n t).card = 2 ^ n := by
  have hinj : Function.Injective (fun (v : Fin n → Bool) (_ : Fin t) => v) := by
    intro v₁ v₂ h
    exact congrFun h ⟨0, ht⟩
  rw [eqDistFoolingSet, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **`CK16 Theorem 3.2` (Lower Bound for `EQ-DIST_{n, t}`):**
For `2 ≤ t`, the diagonal set `{ x^{⊗ t} }` is a `(t - 1)`-strong-fooling set for `EQ-DIST_{n, t}`,
so every `B`-bounded discreet protocol computing `EQ-DIST_{n, t}` satisfies
`2^n ≤ t · (t - 1) · 2^B` and `n - 2 log₂ t ≤ B`. -/
theorem thm_3_2_eqDist_lb (n t B : Nat) (ht : 2 ≤ t)
    (D : DiscreetProto t (fun _ => Fin n → Bool) Bool)
    (hcomp : ComputesPartial D.eval (eqDistFn n t)) (hB : D.IsBounded B) :
    2 ^ n ≤ t * (t - 1) * 2 ^ B ∧ (n : ℝ) - 2 * Real.logb 2 (t : ℝ) ≤ (B : ℝ) := by
  classical
  have ht0 : 0 < t := by omega
  let F := eqDistFoolingSet n t
  have hFcard : F.card = 2 ^ n := eqDistFoolingSet_card n t ht0
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; positivity)
  have hsfs : IsStrongFoolingSet ht0 (eqDistFn n t) (t - 1) F := by
    intro N hwid
    obtain ⟨x₀, hx₀⟩ := N.core_nonempty
    have hx₀F : x₀ ∈ F := N.sub ⟨0, ht0⟩ (hx₀ ⟨0, ht0⟩)
    rcases Finset.mem_image.mp hx₀F with ⟨v₀, _, rfl⟩
    have hyes : eqDistFn n t (fun _ => v₀) = some true := by
      simp [eqDistFn]
    have hgreed : ∀ (k : Nat) (hkt : k ≤ t), ∃ f : Fin k → (Fin n → Bool),
        (∀ j : Fin k, (fun _ => f j) ∈ N.part ⟨j.1, lt_of_lt_of_le j.2 hkt⟩) ∧
        Function.Injective f := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ k ih =>
          intro hk
          obtain ⟨f, hfp, hfinj⟩ := ih (Nat.le_of_succ_le hk)
          let idx : Fin t := ⟨k, hk⟩
          let used : Finset (Fin t → (Fin n → Bool)) :=
            Finset.univ.image fun (j : Fin k) (_ : Fin t) => f j
          have hused_card : used.card ≤ k :=
            Finset.card_image_le.trans (by simp)
          have hlt : used.card < (N.part idx).card := by
            have hw := N.wid_le ht0 idx
            omega
          obtain ⟨z, hzpart, hznused⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hzF : z ∈ F := N.sub idx hzpart
          rcases Finset.mem_image.mp hzF with ⟨v, _, rfl⟩
          let f' : Fin (k + 1) → (Fin n → Bool) := fun j =>
            if hj : j.1 < k then f ⟨j.1, hj⟩ else v
          refine ⟨f', ?_, ?_⟩
          · intro j
            by_cases hj : j.1 < k
            · simp only [f', hj, ↓reduceDIte]
              exact hfp ⟨j.1, hj⟩
            · have hjk : j.1 = k := by omega
              simp only [f', hj, ↓reduceDIte]
              have hfin : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin t) = idx := Fin.ext hjk
              rw [hfin]
              exact hzpart
          · intro a b hab
            by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
            · simp only [f', ha, hb, ↓reduceDIte] at hab
              have hfin := congrArg Fin.val (hfinj hab)
              exact Fin.ext hfin
            · simp only [f', ha, hb, ↓reduceDIte] at hab
              exfalso
              apply hznused
              exact Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, by rw [hab]⟩
            · simp only [f', ha, hb, ↓reduceDIte] at hab
              exfalso
              apply hznused
              exact Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, by rw [← hab]⟩
            · exact Fin.ext (by omega)
    obtain ⟨y, hypart, hyinj⟩ := hgreed t le_rfl
    have hySpan : y ∈ N.span := fun i => ⟨fun _ => y i, hypart i, rfl⟩
    have hnotAllEq : ¬ (∀ i j : Fin t, y i = y j) := by
      intro hall
      have h01 : (0 : Nat) = 1 := congrArg Fin.val (hyinj (hall ⟨0, by omega⟩ ⟨1, by omega⟩))
      omega
    have hno : eqDistFn n t y = some false := by
      have hdist : ∀ i j : Fin t, i ≠ j → y i ≠ y j := fun i j hne h => hne (hyinj h)
      simp only [eqDistFn, hnotAllEq, eq_true hdist, ↓reduceIte]
    exact ⟨fun _ => v₀, N.core_mem_span hx₀, y, hySpan, true, false, hyes, hno, by decide⟩
  have hbound := lem_2_8_strong_fooling_set_bound ht0 (eqDistFn n t) (t - 1) B F hFne hsfs D hcomp hB
  have hnat : 2 ^ n ≤ t * (t - 1) * 2 ^ B := by
    rw [hFcard] at hbound
    have h := hbound.1
    calc
      2 ^ n ≤ t * 2 ^ B * (t - 1) := h
      _ = t * (t - 1) * 2 ^ B := by ring
  refine ⟨hnat, ?_⟩
  have hsq : 2 ^ n ≤ t ^ 2 * 2 ^ B := by
    calc
      2 ^ n ≤ t * (t - 1) * 2 ^ B := hnat
      _ ≤ t * t * 2 ^ B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le t 1))
      _ = t ^ 2 * 2 ^ B := by ring
  have hreal : (2 : ℝ) ^ n ≤ (t : ℝ) ^ 2 * (2 : ℝ) ^ B := by exact_mod_cast hsq
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  push_cast at hlog
  linarith

/-- Trivial `(n + 1)`-bounded discreet protocol for `EQ-DIST_{n, t}` (`2 ≤ t`): player `0` sends
its `n`-bit string to player `1`, who compares it with its own input and sends a `1`-bit result
back to player `0`, showing `Theorem 3.2` is tight up to `2 log₂ t + 1`. -/
def eqDistTrivialDiscreetProto (n t : Nat) (ht : 2 ≤ t) :
    DiscreetProto t (fun _ => Fin n → Bool) Bool where
  steps :=
    [{ sender := ⟨0, by omega⟩
       receiver := ⟨1, by omega⟩
       msg := fun _ x => List.ofFn x
       prefixFree := fun _ x₁ _ x₂ hp => by
         have hlen : (List.ofFn x₁).length = (List.ofFn x₂).length := by simp
         exact hp.eq_of_length hlen }]
  outSender := ⟨1, by omega⟩
  outReceiver := ⟨0, by omega⟩
  outMsg := fun h x => [decide (h = List.ofFn x)]
  outPrefixFree := fun _ _ _ _ hp => hp.eq_of_length (by simp)
  decode := fun b => b == [true]

/-- Correctness and `(n + 1)`-boundedness of `eqDistTrivialDiscreetProto`. -/
theorem eqDist_discreet_ub (n t : Nat) (ht : 2 ≤ t) :
    ComputesPartial (eqDistTrivialDiscreetProto n t ht).eval (eqDistFn n t) ∧
    (eqDistTrivialDiscreetProto n t ht).IsBounded (n + 1) ∧
    (eqDistTrivialDiscreetProto n t ht).NoSelfMessages := by
  have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x z hz
    simp only [DiscreetProto.eval, DiscreetProto.finalMsg, eqDistTrivialDiscreetProto,
      runDiscreetSteps, applyDiscreetStep, DiscreetState.init, ↓reduceIte, List.nil_append]
    have hof : (List.ofFn (x ⟨0, by omega⟩) = List.ofFn (x ⟨1, by omega⟩)) ↔
        x ⟨0, by omega⟩ = x ⟨1, by omega⟩ :=
      ⟨fun h => by
        funext j
        have := congrArg (fun l => l[j.1]?) h
        simpa using this, fun h => by rw [h]⟩
    simp only [eqDistFn] at hz
    split_ifs at hz with hall hdist
    · cases Option.some.inj hz
      have h01eq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := hall ⟨0, by omega⟩ ⟨1, by omega⟩
      simp [hof.mpr h01eq]
    · cases Option.some.inj hz
      have h01ne : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := hdist ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      have hne : List.ofFn (x ⟨0, by omega⟩) ≠ List.ofFn (x ⟨1, by omega⟩) :=
        fun h => h01ne (hof.mp h)
      simp [hne]
  · intro i x
    simp only [DiscreetProto.localTranscript, DiscreetProto.allSteps, DiscreetProto.outStep,
      eqDistTrivialDiscreetProto, runDiscreetSteps, applyDiscreetStep, DiscreetState.init,
      List.cons_append, List.nil_append]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      simp [h01]
    · by_cases hi1 : i = ⟨1, by omega⟩
      · subst hi1
        simp [h01.symm]
      · simp [hi0, hi1]
  · intro st hst
    simp only [DiscreetProto.allSteps, DiscreetProto.outStep, eqDistTrivialDiscreetProto,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact h01
    · exact h01.symm

/-- Helper building the one-way blackboard protocol that lets player `p` announce the bits at
indices `idxs`, accumulating the announced bits into `acc : Fin n → Bool` before continuing with
`cont`. -/
private def announceBlock {n t : Nat} (p : Fin t) :
    List (Fin n) → (Fin n → Bool) → ((Fin n → Bool) → BlackboardProto t (fun _ => Fin n → Bool) Bool) →
    BlackboardProto t (fun _ => Fin n → Bool) Bool
  | [], acc, cont => cont acc
  | j :: js, acc, cont =>
      .write p (fun x => x j)
        (announceBlock p js (Function.update acc j false) cont)
        (announceBlock p js (Function.update acc j true) cont)

private lemma announceBlock_eval {n t : Nat} (p : Fin t) (js : List (Fin n))
    (acc : Fin n → Bool)
    (cont : (Fin n → Bool) → BlackboardProto t (fun _ => Fin n → Bool) Bool)
    (x : Fin t → (Fin n → Bool)) :
    (announceBlock p js acc cont).eval x =
      (cont (fun k => if k ∈ js then x p k else acc k)).eval x := by
  induction js generalizing acc with
  | nil => simp [announceBlock]
  | cons j js ih =>
      simp only [announceBlock, BlackboardProto.eval]
      cases hxj : x p j <;> simp only [Bool.false_eq_true, ↓reduceIte, ih] <;>
        · congr 2
          funext k
          by_cases hk : k ∈ js
          · simp [hk]
          · by_cases hkj : k = j
            · subst hkj; simp [hk, hxj]
            · simp [hk, hkj]

private lemma announceBlock_writtenBits_len {n t : Nat} (p : Fin t) (js : List (Fin n))
    (acc : Fin n → Bool)
    (cont : (Fin n → Bool) → BlackboardProto t (fun _ => Fin n → Bool) Bool)
    (i : Fin t) (x : Fin t → (Fin n → Bool)) :
    ((announceBlock p js acc cont).writtenBits i x).length =
      (if i = p then js.length else 0) +
        ((cont (fun k => if k ∈ js then x p k else acc k)).writtenBits i x).length := by
  induction js generalizing acc with
  | nil => simp [announceBlock]
  | cons j js ih =>
      simp only [announceBlock, BlackboardProto.writtenBits]
      cases hxj : x p j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have h := ih (Function.update acc j false)
        have hfun : (fun k => if k ∈ js then x p k else Function.update acc j false k) =
            (fun k => if k ∈ j :: js then x p k else acc k) := by
          funext k
          by_cases hk : k ∈ js
          · simp [hk]
          · by_cases hkj : k = j
            · subst hkj; simp [hk, hxj]
            · simp [hk, hkj]
        rw [hfun] at h
        by_cases hip : i = p
        · subst hip; simp [h]; omega
        · simp [hip, h]
      · have h := ih (Function.update acc j true)
        have hfun : (fun k => if k ∈ js then x p k else Function.update acc j true k) =
            (fun k => if k ∈ j :: js then x p k else acc k) := by
          funext k
          by_cases hk : k ∈ js
          · simp [hk]
          · by_cases hkj : k = j
            · subst hkj; simp [hk, hxj]
            · simp [hk, hkj]
        rw [hfun] at h
        by_cases hip : i = p
        · subst hip; simp [h]; omega
        · simp [hip, h]

/-- Block `j` of coordinates in `Fin n` assigned to player `j < t - 1` (`k % (t - 1) = j`). -/
def blockIndices (n t j : Nat) : List (Fin n) :=
  (List.finRange n).filter fun k => k.1 % (t - 1) = j

private lemma blockIndices_length_le (n t j : Nat) (ht : 2 ≤ t) :
    (blockIndices n t j).length ≤ (n + t - 2) / (t - 1) := by
  have hd : 0 < t - 1 := by omega
  let m := t - 1
  have hlen : ∀ r : Nat, ((List.finRange r).filter fun k => k.1 % m = j).length ≤
      (r + m - 1) / m := by
    intro r
    have hcard : ((List.finRange r).filter fun k => k.1 % m = j).length =
        ((Finset.univ : Finset (Fin r)).filter fun k => k.1 % m = j).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      congr 1
      ext k
      simp
    rw [hcard]
    let f : Fin r → Fin ((r + m - 1) / m) := fun k =>
      ⟨k.1 / m, by
        have hk : k.1 < r := k.2
        have hq : k.1 / m * m ≤ k.1 := Nat.div_mul_le_self k.1 m
        have hlt : k.1 / m * m < r := lt_of_le_of_lt hq hk
        have hdiv : k.1 / m * m + m ≤ r + m - 1 := by omega
        exact Nat.lt_of_mul_lt_mul_right (show k.1 / m * m < ((r + m - 1) / m) * m by
          have hdm := Nat.div_add_mod (r + m - 1) m
          have hmod := Nat.mod_lt (r + m - 1) hd
          rw [Nat.mul_comm] at hdm
          linarith)⟩
    have hinj : Set.InjOn f { k : Fin r | k.1 % m = j } := by
      intro a ha b hb hab
      have hdiv : a.1 / m = b.1 / m := congrArg Fin.val hab
      have ha' : a.1 % m = j := ha
      have hb' : b.1 % m = j := hb
      exact Fin.ext (by
        have hda := Nat.div_add_mod a.1 m
        have hdb := Nat.div_add_mod b.1 m
        rw [hdiv, ha', ← hb'] at hda
        omega)
    calc
      ((Finset.univ : Finset (Fin r)).filter fun k => k.1 % m = j).card
          = (((Finset.univ : Finset (Fin r)).filter fun k => k.1 % m = j).image f).card := by
            rw [Finset.card_image_of_injOn (by
              intro a ha b hb hab
              exact hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)]
      _ ≤ (Finset.univ : Finset (Fin ((r + m - 1) / m))).card := Finset.card_le_univ _
      _ = (r + m - 1) / m := by simp
  have h := hlen n
  have hsub : n + m - 1 = n + t - 2 := by omega
  simpa [blockIndices, m, hsub] using h

/-- Recursive builder for the `O(n/t)`-cost one-way blackboard protocol for `EQ-DIST_{n, t}`
(`CK16 §3`, Separation Between Models): players `0, ..., t - 2` sequentially check agreement with
previously announced blocks and announce their own block, and player `t - 1` checks agreement
with the full reconstructed string. -/
def eqDistBlackboardAux (n t : Nat) (ht : 2 ≤ t) :
    (stage : Nat) → stage ≤ t - 1 → (Fin n → Bool) →
    BlackboardProto t (fun _ => Fin n → Bool) Bool
  | stage, hst, acc =>
      if hlt : stage < t - 1 then
        let p : Fin t := ⟨stage, by omega⟩
        let checkPrev : (Fin n → Bool) → Bool := fun xp =>
          decide (∀ k : Fin n, k.1 % (t - 1) < stage → xp k = acc k)
        .write p checkPrev (.leaf false)
          (announceBlock p (blockIndices n t stage) acc fun acc' =>
            eqDistBlackboardAux n t ht (stage + 1) (by omega) acc')
      else
        let last : Fin t := ⟨t - 1, by omega⟩
        .write last (fun xl => decide (xl = acc)) (.leaf false) (.leaf true)
termination_by stage => t - 1 - stage

/-- Explicit one-way blackboard protocol for `EQ-DIST_{n, t}` (`2 ≤ t`) achieving per-player cost
at most `⌈n / (t - 1)⌉ + 1`. -/
def eqDistBlackboardProto (n t : Nat) (ht : 2 ≤ t) :
    BlackboardProto t (fun _ => Fin n → Bool) Bool :=
  eqDistBlackboardAux n t ht 0 (Nat.zero_le _) (fun _ => false)

private lemma eqDistBlackboardAux_eval (n t : Nat) (ht : 2 ≤ t) (x : Fin t → (Fin n → Bool)) :
    ∀ (stage : Nat) (hst : stage ≤ t - 1) (acc : Fin n → Bool),
      ((eqDistBlackboardAux n t ht stage hst acc).eval x = true) ↔
        ((∀ s (_hs : s < stage), ∀ k : Fin n, k.1 % (t - 1) = s →
            x ⟨t - 1, by omega⟩ k = acc k) ∧
         (∀ s (_hs : stage ≤ s) (hs' : s < t - 1),
            (∀ k : Fin n, k.1 % (t - 1) < stage → x ⟨s, by omega⟩ k = acc k) ∧
            (∀ s' (_hs1 : stage ≤ s') (hs2 : s' < s), ∀ k : Fin n, k.1 % (t - 1) = s' →
              x ⟨s, by omega⟩ k = x ⟨s', by omega⟩ k)) ∧
         (∀ s (_hs : stage ≤ s) (hs' : s < t - 1), ∀ k : Fin n, k.1 % (t - 1) = s →
            x ⟨t - 1, by omega⟩ k = x ⟨s, by omega⟩ k)) := by
  intro stage
  induction hrem : (t - 1 - stage) generalizing stage with
  | zero =>
      intro hst acc
      have heq : stage = t - 1 := by omega
      subst heq
      rw [eqDistBlackboardAux]
      simp only [lt_irrefl, ↓reduceDIte, BlackboardProto.eval]
      cases hdec : decide (x ⟨t - 1, by omega⟩ = acc)
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨hprev, _, _⟩
        have hfun : x ⟨t - 1, by omega⟩ = acc := by
          funext k
          exact hprev (k.1 % (t - 1)) (Nat.mod_lt k.1 (by omega)) k rfl
        exact absurd (decide_eq_true_eq.mpr hfun) (by rw [hdec]; decide)
      · simp only [↓reduceIte, true_iff]
        have hfun : x ⟨t - 1, by omega⟩ = acc := decide_eq_true_eq.mp hdec
        refine ⟨fun _ _ k _ => by rw [hfun], fun s hs hs' => by omega, fun s hs hs' => by omega⟩
  | succ rem ih =>
      intro hst acc
      have hlt : stage < t - 1 := by omega
      rw [eqDistBlackboardAux]
      simp only [hlt, ↓reduceDIte, BlackboardProto.eval]
      set p : Fin t := ⟨stage, by omega⟩
      set acc' : Fin n → Bool := fun k =>
        if k ∈ blockIndices n t stage then x p k else acc k
      have hmem : ∀ k : Fin n, k ∈ blockIndices n t stage ↔ k.1 % (t - 1) = stage := by
        intro k
        simp [blockIndices, List.mem_finRange]
      have hih := ih (stage + 1) (by omega) (by omega) acc'
      cases hchk : decide (∀ k : Fin n, k.1 % (t - 1) < stage → x p k = acc k)
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨_, hmid, _⟩
        have hp := (hmid stage le_rfl hlt).1
        exact absurd (decide_eq_true_eq.mpr hp) (by rw [hchk]; decide)
      · have hp : ∀ k : Fin n, k.1 % (t - 1) < stage → x p k = acc k :=
          decide_eq_true_eq.mp hchk
        simp only [↓reduceIte, announceBlock_eval]
        change (eqDistBlackboardAux n t ht (stage + 1) _ acc').eval x = true ↔ _
        rw [hih]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro s hs k hk
            have hne : k.1 % (t - 1) ≠ stage := by omega
            have hres := h1 s (by omega) k hk
            simpa [acc', hmem, hne] using hres
          · intro s hs hs'
            by_cases hseq : s = stage
            · subst hseq
              exact ⟨hp, fun s' hs1 hs2 => by omega⟩
            · have hs1 : stage + 1 ≤ s := by omega
              refine ⟨fun k hk => ?_, fun s' hs'1 hs'2 k hk => ?_⟩
              · have hne : k.1 % (t - 1) ≠ stage := by omega
                have hres := (h2 s hs1 hs').1 k (by omega)
                simpa [acc', hmem, hne] using hres
              · by_cases hs'eq : s' = stage
                · subst hs'eq
                  have hres := (h2 s hs1 hs').1 k (by omega)
                  simpa [acc', hmem, hk] using hres
                · exact (h2 s hs1 hs').2 s' (by omega) hs'2 k hk
          · intro s hs hs' k hk
            by_cases hseq : s = stage
            · have hres := h1 s (by omega) k hk
              have hks : k.1 % (t - 1) = stage := hk.trans hseq
              have hsp : (⟨s, by omega⟩ : Fin t) = p := Fin.ext hseq
              simpa [acc', hmem, hks, hsp] using hres
            · exact h3 s (by omega) hs' k hk
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro s hs k hk
            by_cases hseq : s = stage
            · have hres := h3 s (by omega) (by omega) k hk
              have hks : k.1 % (t - 1) = stage := hk.trans hseq
              have hsp : (⟨s, by omega⟩ : Fin t) = p := Fin.ext hseq
              simpa [acc', hmem, hks, hsp] using hres
            · have hne : k.1 % (t - 1) ≠ stage := by omega
              simpa [acc', hmem, hne] using h1 s (by omega) k hk
          · intro s hs hs'
            refine ⟨fun k hk => ?_, fun s' hs'1 hs'2 k hk =>
              (h2 s (by omega) hs').2 s' (by omega) hs'2 k hk⟩
            by_cases hkeq : k.1 % (t - 1) = stage
            · simpa [acc', hmem, hkeq] using
                (h2 s (by omega) hs').2 stage le_rfl (by omega) k hkeq
            · simpa [acc', hmem, hkeq] using (h2 s (by omega) hs').1 k (by omega)
          · intro s hs hs' k hk
            exact h3 s (by omega) hs' k hk

private lemma eqDistBlackboardAux_writtenBits_len (n t : Nat) (ht : 2 ≤ t)
    (i : Fin t) (x : Fin t → (Fin n → Bool)) :
    ∀ (stage : Nat) (hst : stage ≤ t - 1) (acc : Fin n → Bool),
      ((eqDistBlackboardAux n t ht stage hst acc).writtenBits i x).length ≤
        if i.1 < stage then 0
        else if i.1 < t - 1 then (blockIndices n t i.1).length + 1
        else 1 := by
  intro stage
  induction hrem : (t - 1 - stage) generalizing stage with
  | zero =>
      intro hst acc
      have heq : stage = t - 1 := by omega
      subst heq
      rw [eqDistBlackboardAux]
      simp only [lt_irrefl, ↓reduceDIte, BlackboardProto.writtenBits]
      by_cases hi : i.1 < t - 1
      · have hne : i ≠ ⟨t - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hi, hne]
      · have hival : i.1 = t - 1 := by omega
        have heqi : i = ⟨t - 1, by omega⟩ := Fin.ext hival
        rw [heqi]
        cases decide (x ⟨t - 1, by omega⟩ = acc) <;> simp
  | succ rem ih =>
      intro hst acc
      have hlt : stage < t - 1 := by omega
      rw [eqDistBlackboardAux]
      simp only [hlt, ↓reduceDIte, BlackboardProto.writtenBits]
      set p : Fin t := ⟨stage, by omega⟩
      cases hchk : decide (∀ k : Fin n, k.1 % (t - 1) < stage → x p k = acc k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hip : i = p
        · subst hip
          simp [p, hlt]
        · simp [hip]
      · simp only [↓reduceIte]
        have htail := announceBlock_writtenBits_len p (blockIndices n t stage) acc
          (fun acc' => eqDistBlackboardAux n t ht (stage + 1) (by omega) acc') i x
        have hih := ih (stage + 1) (by omega) (by omega)
          (fun k => if k ∈ blockIndices n t stage then x p k else acc k)
        by_cases hip : i = p
        · subst hip
          simp only [↓reduceIte, List.length_cons, htail]
          have h0 : p.1 < stage + 1 := Nat.lt_succ_self stage
          have h1 : ¬ (p.1 < stage) := lt_irrefl stage
          simp only [h0, ↓reduceIte] at hih
          simp only [h1, ↓reduceIte]
          have hlt' : p.1 < t - 1 := hlt
          simp only [hlt', ↓reduceIte]
          have hpeq : p.1 = stage := rfl
          rw [hpeq]
          omega
        · simp only [hip, ↓reduceIte, htail, zero_add]
          have hne : i.1 ≠ stage := fun h => hip (Fin.ext h)
          by_cases hilt : i.1 < stage
          · have hilt' : i.1 < stage + 1 := by omega
            simp only [hilt', ↓reduceIte] at hih
            simpa [hilt] using hih
          · have hge : ¬ (i.1 < stage + 1) := by omega
            simp only [hge, ↓reduceIte] at hih
            simpa [hilt] using hih

/-- Correctness and `⌈n / (t - 1)⌉ + 1` per-player max-cost bound for `eqDistBlackboardProto`. -/
theorem eqDistBlackboardProto_correct_and_cost (n t : Nat) (ht : 2 ≤ t) :
    ComputesPartial (eqDistBlackboardProto n t ht).eval (eqDistFn n t) ∧
    (eqDistBlackboardProto n t ht).IsMaxCostBounded ((n + t - 2) / (t - 1) + 1) := by
  refine ⟨?_, ?_⟩
  · intro x z hz
    have hev := eqDistBlackboardAux_eval n t ht x 0 (Nat.zero_le _) (fun _ => false)
    simp only [eqDistBlackboardProto]
    simp only [eqDistFn] at hz
    split_ifs at hz with hall hdist
    · cases Option.some.inj hz
      apply hev.mpr
      refine ⟨fun _ hs => by omega, fun s _ _ => ⟨fun _ hk => by omega, fun s' _ _ k _ => by
        rw [hall ⟨s, by omega⟩ ⟨s', by omega⟩]⟩, fun s _ _ k _ => by
        rw [hall ⟨t - 1, by omega⟩ ⟨s, by omega⟩]⟩
    · cases Option.some.inj hz
      by_contra hne
      have htrue : (eqDistBlackboardAux n t ht 0 (Nat.zero_le _) (fun _ => false)).eval x = true := by
        cases h : (eqDistBlackboardAux n t ht 0 (Nat.zero_le _) (fun _ => false)).eval x
        · exact absurd h hne
        · rfl
      obtain ⟨_, hmid, hlast⟩ := hev.mp htrue
      have hsame : x ⟨t - 1, by omega⟩ = x ⟨t - 2, by omega⟩ := by
        funext k
        let r := k.1 % (t - 1)
        have hr : r < t - 1 := Nat.mod_lt k.1 (by omega)
        have h1 : x ⟨t - 1, by omega⟩ k = x ⟨r, by omega⟩ k := hlast r (Nat.zero_le _) hr k rfl
        by_cases hreq : r = t - 2
        · have hfin : (⟨r, by omega⟩ : Fin t) = ⟨t - 2, by omega⟩ := Fin.ext hreq
          simpa [hfin] using h1
        · have h2 : x ⟨t - 2, by omega⟩ k = x ⟨r, by omega⟩ k :=
            (hmid (t - 2) (Nat.zero_le _) (by omega)).2 r (Nat.zero_le _) (by omega) k rfl
          exact h1.trans h2.symm
      have hneIdx : (⟨t - 1, by omega⟩ : Fin t) ≠ ⟨t - 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact hdist ⟨t - 1, by omega⟩ ⟨t - 2, by omega⟩ hneIdx hsame
  · intro i x
    have h := eqDistBlackboardAux_writtenBits_len n t ht i x 0 (Nat.zero_le _) (fun _ => false)
    have h0 : ¬ (i.1 < 0) := Nat.not_lt_zero _
    simp only [eqDistBlackboardProto, h0, ↓reduceIte] at h ⊢
    split_ifs at h with hi
    · exact h.trans (Nat.add_le_add_right (blockIndices_length_le n t i.1 ht) 1)
    · exact h.trans (Nat.le_add_left 1 _)

/-- **`CK16 §3` `O(1)` One-Way Blackboard vs `Ω(n)` Discreet Separation:**
At `t = n + 1` (`1 ≤ n`), `EQ-DIST_{n, n + 1}` has a deterministic one-way blackboard protocol with
max per-player cost at most `2` bits, whereas every `B`-bounded discreet protocol satisfies
`n - 2 log₂(n + 1) ≤ B`. -/
theorem blackboard_vs_discreet_O1_vs_Omega_n_separation (n : Nat) (hn : 1 ≤ n) :
    (∃ P : BlackboardProto (n + 1) (fun _ => Fin n → Bool) Bool,
      ComputesPartial P.eval (eqDistFn n (n + 1)) ∧ P.IsMaxCostBounded 2) ∧
    (∀ (B : Nat) (D : DiscreetProto (n + 1) (fun _ => Fin n → Bool) Bool),
      ComputesPartial D.eval (eqDistFn n (n + 1)) → D.IsBounded B →
      (n : ℝ) - 2 * Real.logb 2 ((n + 1 : Nat) : ℝ) ≤ (B : ℝ)) := by
  have ht : 2 ≤ n + 1 := by omega
  refine ⟨⟨eqDistBlackboardProto n (n + 1) ht,
    (eqDistBlackboardProto_correct_and_cost n (n + 1) ht).1, ?_⟩,
    fun B D hcomp hB => (thm_3_2_eqDist_lb n (n + 1) B ht D hcomp hB).2⟩
  have hcost := (eqDistBlackboardProto_correct_and_cost n (n + 1) ht).2
  have hdiv : (n + (n + 1) - 2) / (n + 1 - 1) = 1 := by
    have h1 : n + (n + 1) - 2 = 2 * n - 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h1, h2]
    have hlo : 1 * n ≤ 2 * n - 1 := by omega
    have hhi : 2 * n - 1 < 2 * n := by omega
    have hge : 1 ≤ (2 * n - 1) / n := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
    have hlt : (2 * n - 1) / n < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
    omega
  intro i x
  have hc := hcost i x
  rw [hdiv] at hc
  exact hc

/-- The `t`-player Equal-vs-Spread promise problem `EQ-SPRD` parameterized by integer weight `w`
and spread threshold `g`: outputs `true` if all `t` subsets have cardinality `w` and are equal,
`false` if all have cardinality `w` and their union has cardinality at least `g`, and `none`
otherwise. -/
def eqSprdFn (n t w g : Nat) (x : Fin t → Finset (Fin n)) : Option Bool :=
  open Classical in
  if (∀ i : Fin t, (x i).card = w) ∧ (∀ i j : Fin t, x i = x j) then some true
  else if (∀ i : Fin t, (x i).card = w) ∧ g ≤ (Finset.univ.biUnion x).card then some false
  else none

/-- Real-parameter wrapper `EQ-SPRD_{n, t}^{β, γ}` with `w = ⌈β n⌉` and `g = ⌈γ n⌉`. -/
noncomputable def eqSprdRealFn (n t : Nat) (β γ : ℝ) (x : Fin t → Finset (Fin n)) : Option Bool :=
  eqSprdFn n t ⌈β * (n : ℝ)⌉₊ ⌈γ * (n : ℝ)⌉₊ x

/-- **`CK16 Theorem 3.3` (Large-`t` Lower Bound for `EQ-SPRD`, Integer Form):**
For `0 < w < g ≤ n` and `g ≤ t`, every `B`-bounded discreet protocol computing `eqSprdFn n t w g`
satisfies `C(n, w) ≤ t · 2^B · C(g - 1, w)` and `w · log₂(n / (g - 1)) - log₂ t ≤ B`. -/
theorem thm_3_3_eqSprd_nat_lb (n t w g B : Nat) (hw : 0 < w) (hwg : w < g) (hgn : g ≤ n)
    (hgt : g ≤ t)
    (D : DiscreetProto t (fun _ => Finset (Fin n)) Bool)
    (hcomp : ComputesPartial D.eval (eqSprdFn n t w g)) (hB : D.IsBounded B) :
    n.choose w ≤ t * 2 ^ B * (g - 1).choose w ∧
    (w : ℝ) * Real.logb 2 ((n : ℝ) / ((g - 1 : Nat) : ℝ)) - Real.logb 2 (t : ℝ) ≤ (B : ℝ) := by
  classical
  have ht0 : 0 < t := by omega
  let Wsets : Finset (Finset (Fin n)) := Finset.univ.powersetCard w
  let F : Finset (Fin t → Finset (Fin n)) := Wsets.image fun S (_ : Fin t) => S
  have hinj : Function.Injective (fun (S : Finset (Fin n)) (_ : Fin t) => S) :=
    fun S₁ S₂ h => congrFun h ⟨0, ht0⟩
  have hFcard : F.card = n.choose w := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact Nat.choose_pos (by omega))
  let K : Nat := (g - 1).choose w
  have hsfs : IsStrongFoolingSet ht0 (eqSprdFn n t w g) K F := by
    intro N hwid
    obtain ⟨x₀, hx₀⟩ := N.core_nonempty
    have hx₀F : x₀ ∈ F := N.sub ⟨0, ht0⟩ (hx₀ ⟨0, ht0⟩)
    rcases Finset.mem_image.mp hx₀F with ⟨S₀, hS₀, rfl⟩
    have hS₀card : S₀.card = w := (Finset.mem_powersetCard.mp hS₀).2
    have hyes : eqSprdFn n t w g (fun _ => S₀) = some true := by
      simp [eqSprdFn, hS₀card]
    have hgreed : ∀ (k : Nat) (hkt : k ≤ t), ∃ f : Fin k → Finset (Fin n),
        (∀ j : Fin k, (fun _ => f j) ∈ N.part ⟨j.1, lt_of_lt_of_le j.2 hkt⟩) ∧
        (∀ j : Fin k, (f j).card = w) ∧
        min g (Finset.univ.biUnion f).card ≥ min g k := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp⟩
      | succ k ih =>
          intro hk
          obtain ⟨f, hfp, hfcard, hmin⟩ := ih (Nat.le_of_succ_le hk)
          let idx : Fin t := ⟨k, hk⟩
          let U : Finset (Fin n) := Finset.univ.biUnion f
          have hexS : ∃ S : Finset (Fin n), (fun _ => S) ∈ N.part idx ∧ S.card = w ∧
              (U.card < g → ¬ (S ⊆ U)) := by
            by_cases hUg : U.card < g
            · let bad : Finset (Fin t → Finset (Fin n)) :=
                (U.powersetCard w).image fun S (_ : Fin t) => S
              have hbad_card : bad.card ≤ K := by
                calc
                  bad.card ≤ (U.powersetCard w).card := Finset.card_image_le
                  _ = U.card.choose w := Finset.card_powersetCard w U
                  _ ≤ (g - 1).choose w := Nat.choose_le_choose w (by omega)
              have hlt : bad.card < (N.part idx).card := by
                have hw' := N.wid_le ht0 idx
                omega
              obtain ⟨z, hzpart, hznbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              rcases Finset.mem_image.mp (N.sub idx hzpart) with ⟨S, hS, rfl⟩
              have hScard : S.card = w := (Finset.mem_powersetCard.mp hS).2
              refine ⟨S, hzpart, hScard, fun _ hsub => hznbad ?_⟩
              exact Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hsub, hScard⟩, rfl⟩
            · have hpos : 0 < (N.part idx).card := by
                have hw' := N.wid_le ht0 idx
                omega
              obtain ⟨z, hzpart⟩ := Finset.card_pos.mp hpos
              rcases Finset.mem_image.mp (N.sub idx hzpart) with ⟨S, hS, rfl⟩
              exact ⟨S, hzpart, (Finset.mem_powersetCard.mp hS).2, fun h => absurd h hUg⟩
          obtain ⟨S, hSpart, hScard, hSgrow⟩ := hexS
          let f' : Fin (k + 1) → Finset (Fin n) := fun j =>
            if hj : j.1 < k then f ⟨j.1, hj⟩ else S
          have hunion : Finset.univ.biUnion f' = U ∪ S := by
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U]
            constructor
            · rintro ⟨j, hj⟩
              by_cases hjk : j.1 < k
              · simp only [f', hjk, ↓reduceDIte] at hj
                exact Or.inl ⟨⟨j.1, hjk⟩, hj⟩
              · simp only [f', hjk, ↓reduceDIte] at hj
                exact Or.inr hj
            · rintro (⟨j, hj⟩ | hS)
              · refine ⟨⟨j.1, by omega⟩, ?_⟩
                simpa [f', j.2] using hj
              · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
                simpa [f'] using hS
          refine ⟨f', ?_, ?_, ?_⟩
          · intro j
            by_cases hj : j.1 < k
            · simpa [f', hj] using hfp ⟨j.1, hj⟩
            · have hjk : j.1 = k := by omega
              simp only [f', hj, ↓reduceDIte]
              have hfin : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin t) = idx := Fin.ext hjk
              rw [hfin]
              exact hSpart
          · intro j
            by_cases hj : j.1 < k
            · simpa [f', hj] using hfcard ⟨j.1, hj⟩
            · simpa [f', hj] using hScard
          · rw [hunion]
            change min g U.card ≥ min g k at hmin
            by_cases hUg : U.card < g
            · have hnsub : ¬ (S ⊆ U) := hSgrow hUg
              obtain ⟨a, haS, haU⟩ := Finset.not_subset.mp hnsub
              have hgrow : U.card + 1 ≤ (U ∪ S).card := by
                have hsub : insert a U ⊆ U ∪ S := Finset.insert_subset
                  (Finset.mem_union_right U haS) Finset.subset_union_left
                simpa [Finset.card_insert_of_notMem haU] using Finset.card_le_card hsub
              omega
            · have hle : U.card ≤ (U ∪ S).card := Finset.card_le_card Finset.subset_union_left
              omega
    obtain ⟨y, hypart, hycard, hymin⟩ := hgreed t le_rfl
    have hySpan : y ∈ N.span := fun i => ⟨fun _ => y i, hypart i, rfl⟩
    have hySpread : g ≤ (Finset.univ.biUnion y).card := by omega
    have hnotEq : ¬ (∀ i j : Fin t, y i = y j) := by
      intro hall
      have hunion_eq : Finset.univ.biUnion y = y ⟨0, ht0⟩ := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => by rwa [hall i ⟨0, ht0⟩] at hi, fun h => ⟨⟨0, ht0⟩, h⟩⟩
      rw [hunion_eq, hycard ⟨0, ht0⟩] at hySpread
      omega
    have hno : eqSprdFn n t w g y = some false := by
      simp [eqSprdFn, hycard, hnotEq, hySpread]
    exact ⟨fun _ => S₀, N.core_mem_span hx₀, y, hySpan, true, false, hyes, hno, by decide⟩
  have hKpos : 0 < K := Nat.choose_pos (by omega)
  have hbound := lem_2_8_strong_fooling_set_bound ht0 (eqSprdFn n t w g) K B F hFne hsfs D hcomp hB
  have hnat : n.choose w ≤ t * 2 ^ B * (g - 1).choose w := by simpa [hFcard, K] using hbound.1
  refine ⟨hnat, ?_⟩
  have hobs := obs_3_1_choose_ratio_ge_pow (k := w) (ℓ := g - 1) (n := n)
    (by omega) (by omega) (by omega)
  have hreal_bound := hbound.2 hKpos
  rw [hFcard] at hreal_bound
  have hratio_le : ((n : ℝ) / ((g - 1 : Nat) : ℝ)) ^ w / (t : ℝ) ≤
      (n.choose w : ℝ) / ((t : ℝ) * (K : ℝ)) := by
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    calc
      ((n : ℝ) / ((g - 1 : Nat) : ℝ)) ^ w / (t : ℝ)
          ≤ ((n.choose w : ℝ) / ((g - 1).choose w : ℝ)) / (t : ℝ) :=
            div_le_div_of_nonneg_right hobs (le_of_lt htpos)
      _ = (n.choose w : ℝ) / ((t : ℝ) * (K : ℝ)) := by
        dsimp only [K]; rw [div_div, mul_comm]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg1pos : (0 : ℝ) < ((g - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < g - 1 by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow] at hlog
  linarith

/-- **`CK16 Theorem 3.3` (`ℝ` parameter form):**
For `0 < β < γ ≤ 1`, `⌈β n⌉ < ⌈γ n⌉ ≤ n`, and `⌈γ n⌉ ≤ t`, every `B`-bounded discreet protocol
computing `eqSprdRealFn n t β γ` satisfies `(β log₂(1 / γ)) n - log₂ t ≤ B`. -/
theorem thm_3_3_eqSprd_lb (n t B : Nat) (β γ : ℝ)
    (hβ : 0 < β) (hγ1 : γ ≤ 1) (hn : 0 < n)
    (hwg : ⌈β * (n : ℝ)⌉₊ < ⌈γ * (n : ℝ)⌉₊) (hgn : ⌈γ * (n : ℝ)⌉₊ ≤ n)
    (hgt : ⌈γ * (n : ℝ)⌉₊ ≤ t)
    (D : DiscreetProto t (fun _ => Finset (Fin n)) Bool)
    (hcomp : ComputesPartial D.eval (eqSprdRealFn n t β γ)) (hB : D.IsBounded B) :
    (β * Real.logb 2 (1 / γ)) * (n : ℝ) - Real.logb 2 (t : ℝ) ≤ (B : ℝ) := by
  have hwpos : 0 < ⌈β * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hnat := (thm_3_3_eqSprd_nat_lb n t ⌈β * (n : ℝ)⌉₊ ⌈γ * (n : ℝ)⌉₊ B
    hwpos hwg hgn hgt D hcomp hB).2
  have hγpos : 0 < γ := by
    by_contra h
    push Not at h
    have h0 : ⌈γ * (n : ℝ)⌉₊ = 0 := Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
    omega
  have hg1_le : ((⌈γ * (n : ℝ)⌉₊ - 1 : Nat) : ℝ) ≤ γ * (n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hle : ⌈γ * (n : ℝ)⌉₊ ≤ ⌈γ * (n : ℝ)⌉₊ - 1 := Nat.ceil_le.mpr (le_of_lt hlt)
    omega
  have hratio : 1 / γ ≤ (n : ℝ) / ((⌈γ * (n : ℝ)⌉₊ - 1 : Nat) : ℝ) := by
    have hg1pos : (0 : ℝ) < ((⌈γ * (n : ℝ)⌉₊ - 1 : Nat) : ℝ) := by
      have : 1 ≤ ⌈γ * (n : ℝ)⌉₊ - 1 := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ hγpos hg1pos, one_mul]
    linarith
  have hlog : Real.logb 2 (1 / γ) ≤ Real.logb 2 ((n : ℝ) / ((⌈γ * (n : ℝ)⌉₊ - 1 : Nat) : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
  have hlog_nn : 0 ≤ Real.logb 2 (1 / γ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by rw [one_le_div hγpos]; exact hγ1)
  have hw_ge : β * (n : ℝ) ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  calc
    (β * Real.logb 2 (1 / γ)) * (n : ℝ) - Real.logb 2 (t : ℝ)
        = (β * (n : ℝ)) * Real.logb 2 (1 / γ) - Real.logb 2 (t : ℝ) := by ring
    _ ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) * Real.logb 2 (1 / γ) - Real.logb 2 (t : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hw_ge hlog_nn]
    _ ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) * Real.logb 2 ((n : ℝ) / ((⌈γ * (n : ℝ)⌉₊ - 1 : Nat) : ℝ)) -
          Real.logb 2 (t : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (⌈β * (n : ℝ)⌉₊))]
    _ ≤ (B : ℝ) := hnat

/-- An `(r, s, n)`-packing is a family `C` of `s`-element subsets of `Fin n` whose pairwise
intersections have cardinality at most `r`. -/
def IsPacking (n r s : Nat) (C : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ C, A.card = s) ∧ (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ r)

/-- Exact binomial absorption identity `C(n, s) · C(s, r) = C(n, r) · C(n - r, s - r)` for
`r ≤ s ≤ n`. -/
theorem choose_mul_choose_eq (n s r : Nat) (hrs : r ≤ s) (hsn : s ≤ n) :
    n.choose s * s.choose r = n.choose r * (n - r).choose (s - r) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hsn
  have h2 := Nat.choose_mul_factorial_mul_factorial hrs
  have h3 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show s - r ≤ n - r by omega)
  have hsub : n - r - (s - r) = n - s := by omega
  rw [hsub] at h4
  have hpos : 0 < r.factorial * (s - r).factorial * (n - s).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have lhs_eq : n.choose s * s.choose r * (r.factorial * (s - r).factorial * (n - s).factorial) =
      n.factorial := by
    calc
      n.choose s * s.choose r * (r.factorial * (s - r).factorial * (n - s).factorial)
          = n.choose s * (s.choose r * r.factorial * (s - r).factorial) * (n - s).factorial := by
            ring
      _ = n.choose s * s.factorial * (n - s).factorial := by rw [h2]
      _ = n.factorial := h1
  have rhs_eq : n.choose r * (n - r).choose (s - r) *
      (r.factorial * (s - r).factorial * (n - s).factorial) = n.factorial := by
    calc
      n.choose r * (n - r).choose (s - r) *
          (r.factorial * (s - r).factorial * (n - s).factorial)
          = n.choose r * r.factorial *
              ((n - r).choose (s - r) * (s - r).factorial * (n - s).factorial) := by ring
      _ = n.choose r * r.factorial * (n - r).factorial := by rw [h4]
      _ = n.factorial := h3
  exact lhs_eq.trans rhs_eq.symm

/-- **`CK16 Lemma 3.5` (`[CK16-E2]` Zero-Black-Box Inline Greedy Packing):**
For ALL `0 ≤ r ≤ s ≤ n`, there exists an `(r, s, n)`-packing `C` satisfying
`C(n, r) ≤ |C| · C(s, r)^2` (and `C(n, r) / C(s, r)^2 ≤ |C|`), proved completely inline via
greedy `< r`-intersection packing without invoking Erdős–Frankl–Füredi. -/
theorem lem_3_5_greedy_packing (n r s : Nat) (hrs : r ≤ s) (hsn : s ≤ n) :
    ∃ C : Finset (Finset (Fin n)), IsPacking n r s C ∧
      n.choose r ≤ C.card * (s.choose r) ^ 2 ∧
      (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 ≤ (C.card : ℝ) := by
  classical
  have hreal_of_nat : ∀ C : Finset (Finset (Fin n)),
      n.choose r ≤ C.card * (s.choose r) ^ 2 →
      (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 ≤ (C.card : ℝ) := fun C hnat => by
    have hpos : (0 : ℝ) < (s.choose r : ℝ) ^ 2 := by
      have : 0 < s.choose r := Nat.choose_pos hrs
      positivity
    rw [div_le_iff₀ hpos]
    exact_mod_cast hnat
  by_cases hr0 : r = 0
  · subst hr0
    have hne : (Finset.univ.powersetCard s : Finset (Finset (Fin n))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hsn
    obtain ⟨A₀, hA₀⟩ := hne
    refine ⟨{A₀}, ⟨fun A hA => by
        rw [Finset.mem_singleton.mp hA]; exact (Finset.mem_powersetCard.mp hA₀).2,
      fun A hA B hB hne' => absurd ((Finset.mem_singleton.mp hA).trans
        (Finset.mem_singleton.mp hB).symm) hne'⟩, by simp, ?_⟩
    exact hreal_of_nat {A₀} (by simp)
  · -- For `r ≥ 1`, take a maximum-cardinality family of `s`-subsets with pairwise intersections `< r`.
    let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard s
    let Good : Finset (Finset (Finset (Fin n))) :=
      U.powerset.filter fun C => ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card < r
    have hGne : Good.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      intro A hA; exact absurd hA (Finset.notMem_empty A)
    obtain ⟨C, hCG, hCmax⟩ := Finset.exists_max_image Good Finset.card hGne
    have hCU : C ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hCG).1
    have hCinter : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card < r := (Finset.mem_filter.mp hCG).2
    have hpack : IsPacking n r s C :=
      ⟨fun A hA => (Finset.mem_powersetCard.mp (hCU hA)).2,
       fun A hA B hB hne => Nat.le_of_lt (hCinter A hA B hB hne)⟩
    -- Every `X ∈ U` intersects some `A ∈ C` in at least `r` elements (by maximality of `C`).
    let cover : Finset (Fin n) → Finset (Finset (Fin n)) := fun A =>
      U.filter fun X => r ≤ (A ∩ X).card
    have hUsub : U ⊆ C.biUnion cover := by
      intro X hXU
      by_cases hXC : X ∈ C
      · refine Finset.mem_biUnion.mpr ⟨X, hXC, Finset.mem_filter.mpr ⟨hXU, ?_⟩⟩
        rw [Finset.inter_self, (Finset.mem_powersetCard.mp hXU).2]
        exact hrs
      · by_contra hncov
        have hlt : ∀ A ∈ C, (A ∩ X).card < r := by
          intro A hAC
          by_contra hge
          push Not at hge
          exact hncov (Finset.mem_biUnion.mpr ⟨A, hAC, Finset.mem_filter.mpr ⟨hXU, hge⟩⟩)
        have hinsG : insert X C ∈ Good := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hXU hCU), ?_⟩
          intro A hA B hB hne
          rcases Finset.mem_insert.mp hA with rfl | hAC <;>
            rcases Finset.mem_insert.mp hB with rfl | hBC
          · exact absurd rfl hne
          · rw [Finset.inter_comm]; exact hlt B hBC
          · exact hlt A hAC
          · exact hCinter A hAC B hBC hne
        have hle := hCmax (insert X C) hinsG
        rw [Finset.card_insert_of_notMem hXC] at hle
        omega
    -- For each `A ∈ C`, `|cover A| ≤ C(s, r) · C(n - r, s - r)`.
    have hcov_card : ∀ A ∈ C, (cover A).card ≤ s.choose r * (n - r).choose (s - r) := by
      intro A hAC
      have hAs : A.card = s := hpack.1 A hAC
      let extSet : Finset (Fin n) → Finset (Finset (Fin n)) := fun R =>
        ((Finset.univ \ R).powersetCard (s - r)).image fun T => R ∪ T
      have hsub : cover A ⊆ (A.powersetCard r).biUnion extSet := by
        intro X hX
        rcases Finset.mem_filter.mp hX with ⟨hXU, hge⟩
        have hXs : X.card = s := (Finset.mem_powersetCard.mp hXU).2
        obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge
        have hRA : R ⊆ A := hRsub.trans Finset.inter_subset_left
        have hRX : R ⊆ X := hRsub.trans Finset.inter_subset_right
        refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨hRA, hRcard⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨X \ R, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro a ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp ha).2⟩
        · rw [Finset.card_sdiff_of_subset hRX, hXs, hRcard]
        · exact Finset.union_sdiff_of_subset hRX
      calc
        (cover A).card ≤ ((A.powersetCard r).biUnion extSet).card := Finset.card_le_card hsub
        _ ≤ ∑ R ∈ A.powersetCard r, (extSet R).card := Finset.card_biUnion_le
        _ ≤ ∑ _R ∈ A.powersetCard r, (n - r).choose (s - r) := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
          calc
            (extSet R).card ≤ ((Finset.univ \ R).powersetCard (s - r)).card := Finset.card_image_le
            _ = (Finset.univ \ R).card.choose (s - r) := Finset.card_powersetCard _ _
            _ = (n - r).choose (s - r) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
                Fintype.card_fin, hRcard]
        _ = (A.powersetCard r).card * (n - r).choose (s - r) := by simp
        _ = s.choose r * (n - r).choose (s - r) := by rw [Finset.card_powersetCard, hAs]
    have hUcard : n.choose s ≤ C.card * (s.choose r * (n - r).choose (s - r)) := by
      calc
        n.choose s = U.card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ (C.biUnion cover).card := Finset.card_le_card hUsub
        _ ≤ ∑ A ∈ C, (cover A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ C, (s.choose r * (n - r).choose (s - r)) := Finset.sum_le_sum hcov_card
        _ = C.card * (s.choose r * (n - r).choose (s - r)) := by simp
    have hmul := Nat.mul_le_mul_right (s.choose r) hUcard
    rw [choose_mul_choose_eq n s r hrs hsn] at hmul
    have hrhs : C.card * (s.choose r * (n - r).choose (s - r)) * s.choose r =
        C.card * (s.choose r) ^ 2 * (n - r).choose (s - r) := by ring
    rw [hrhs] at hmul
    have hnat : n.choose r ≤ C.card * (s.choose r) ^ 2 :=
      Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos (by omega))
    exact ⟨C, hpack, hnat, hreal_of_nat C hnat⟩

/-- Elementary upper bound `C(s, r) ≤ (e · s / r)^r` for all `1 ≤ r ≤ s`. -/
theorem choose_le_exp_mul_div_pow (s r : Nat) (hr : 1 ≤ r) (_hrs : r ≤ s) :
    (s.choose r : ℝ) ≤ (Real.exp 1 * (s : ℝ) / (r : ℝ)) ^ r := by
  have h1 : s.choose r * r.factorial ≤ s ^ r := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow s r
  have h1r : (s.choose r : ℝ) * (r.factorial : ℝ) ≤ (s : ℝ) ^ r := by exact_mod_cast h1
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (r : ℝ)) (by positivity) (r + 1)
    have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
    exact hterm.trans hsum
  have hfacpos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hrpowpos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  have hexp_eq : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq, div_le_iff₀ hfacpos] at h2
  have hmul : (s.choose r : ℝ) * (r : ℝ) ^ r ≤ (Real.exp 1) ^ r * (s : ℝ) ^ r := by
    have hstep : (s.choose r : ℝ) * ((r : ℝ) ^ r) ≤
        (s.choose r : ℝ) * ((Real.exp 1) ^ r * (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    calc
      (s.choose r : ℝ) * (r : ℝ) ^ r
          ≤ (Real.exp 1) ^ r * ((s.choose r : ℝ) * (r.factorial : ℝ)) := by linarith
      _ ≤ (Real.exp 1) ^ r * (s : ℝ) ^ r := mul_le_mul_of_nonneg_left h1r (by positivity)
  rw [div_pow, mul_pow, le_div_iff₀ hrpowpos]
  exact hmul

/-- Bonferroni lower bound on the cardinality of a `t`-fold union of `s`-subsets whose pairwise
intersections have size at most `r`: `t · s ≤ |(⋃_i f i)| + (t · (t - 1) / 2) · r`. -/
theorem biUnion_card_ge_bonferroni {α : Type*} [DecidableEq α] {t s r : Nat}
    (f : Fin t → Finset α) (hcard : ∀ i, (f i).card = s)
    (hinter : ∀ i j, i ≠ j → (f i ∩ f j).card ≤ r) :
    t * s ≤ (Finset.univ.biUnion f).card + t.choose 2 * r := by
  induction t with
  | zero => simp
  | succ t ih =>
      let f' : Fin t → Finset α := fun j => f j.castSucc
      have hih := ih f' (fun j => hcard j.castSucc)
        (fun i j hne => hinter _ _ (fun h => hne (Fin.castSucc_inj.mp h)))
      let U : Finset α := Finset.univ.biUnion f'
      let last : Finset α := f (Fin.last t)
      have hunion : Finset.univ.biUnion f = U ∪ last := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U, last, f']
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.lastCases (fun hj' => Or.inr hj') (fun j' hj' => Or.inl ⟨j', hj'⟩) j hj
        · rintro (⟨j', hj'⟩ | hl)
          · exact ⟨j'.castSucc, hj'⟩
          · exact ⟨Fin.last t, hl⟩
      have hcap : (U ∩ last).card ≤ t * r := by
        have hsub : U ∩ last ⊆ Finset.univ.biUnion fun j : Fin t => f' j ∩ last := by
          intro a ha
          rcases Finset.mem_inter.mp ha with ⟨haU, hal⟩
          rcases Finset.mem_biUnion.mp haU with ⟨j, _, haj⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨haj, hal⟩⟩
        calc
          (U ∩ last).card ≤ (Finset.univ.biUnion fun j : Fin t => f' j ∩ last).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ j : Fin t, (f' j ∩ last).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin t, r := Finset.sum_le_sum fun j _ =>
            hinter j.castSucc (Fin.last t) (Fin.castSucc_ne_last j)
          _ = t * r := by simp
      have hadd := Finset.card_union_add_card_inter U last
      have hch : (t + 1).choose 2 = t.choose 2 + t := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      rw [hunion, hch]
      have hlcard : last.card = s := hcard (Fin.last t)
      have hadd2 : U.card + s = (U ∪ last).card + (U ∩ last).card := by
        simpa [hlcard] using hadd.symm
      have hmul : (t + 1) * s = t * s + s := by ring
      have hmul2 : (t.choose 2 + t) * r = t.choose 2 * r + t * r := by ring
      change t * s ≤ U.card + t.choose 2 * r at hih
      omega

/-- **`CK16 Theorem 3.4` (Small-`t` Lower Bound for `EQ-SPRD` via Inline Packing):**
For `t ≥ 2`, `β > 0`, `γ = β t (1 - e β t)` with `e β t < 1`, and explicit `n` with `1 ≤ β n`,
`r = 2 ⌈e β s⌉ ≤ s = ⌈β n⌉ ≤ n`, and `t (t - 1) ⌈e β s⌉ ≤ t^2 e β s`, every `B`-bounded discreet
protocol computing `eqSprdRealFn n t β γ` satisfies `2 e β^2 n - 2 log₂ t - 9 ≤ B` (using zero
external packing black boxes via `lem_3_5_greedy_packing`). -/
theorem thm_3_4_eqSprd_small_t_lb (n t B : Nat) (β : ℝ)
    (ht : 2 ≤ t) (hβ : 0 < β) (hβn : 1 ≤ β * (n : ℝ))
    (h_small : Real.exp 1 * β * (t : ℝ) < 1)
    (hs_le_n : ⌈β * (n : ℝ)⌉₊ ≤ n)
    (hr_le_s : 2 * ⌈Real.exp 1 * β * (⌈β * (n : ℝ)⌉₊ : ℝ)⌉₊ ≤ ⌈β * (n : ℝ)⌉₊)
    (h_slack_ceil : ((t * (t - 1) : Nat) : ℝ) *
        (⌈Real.exp 1 * β * (⌈β * (n : ℝ)⌉₊ : ℝ)⌉₊ : ℝ) ≤
      (t : ℝ) ^ 2 * Real.exp 1 * β * (⌈β * (n : ℝ)⌉₊ : ℝ))
    (D : DiscreetProto t (fun _ => Finset (Fin n)) Bool)
    (hcomp : ComputesPartial D.eval (eqSprdRealFn n t β (β * (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ)))))
    (hB : D.IsBounded B) :
    2 * Real.exp 1 * β ^ 2 * (n : ℝ) - 2 * Real.logb 2 (t : ℝ) - 9 ≤ (B : ℝ) := by
  classical
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hβn
    linarith
  set s : Nat := ⌈β * (n : ℝ)⌉₊
  set r0 : Nat := ⌈Real.exp 1 * β * (s : ℝ)⌉₊
  set r : Nat := 2 * r0
  set γ : ℝ := β * (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))
  have hspos : 1 ≤ s := Nat.ceil_pos.mpr (by positivity)
  have hr0pos : 1 ≤ r0 := Nat.ceil_pos.mpr (by positivity)
  have hrpos : 1 ≤ r := by change 1 ≤ 2 * r0; omega
  obtain ⟨C, hpack, _, hCreal⟩ := lem_3_5_greedy_packing n r s hr_le_s hs_le_n
  have hobs := obs_3_1_choose_ratio_ge_pow (k := r) (ℓ := s) (n := n) hr_le_s hs_le_n (by omega)
  have hch_ub := choose_le_exp_mul_div_pow s r hrpos hr_le_s
  have hC_ge_pow : (((n : ℝ) * (r : ℝ)) / (Real.exp 1 * (s : ℝ) ^ 2)) ^ r ≤ (C.card : ℝ) := by
    have hchpos : (0 : ℝ) < (s.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos hr_le_s
    have h1 : ((n : ℝ) / (s : ℝ)) ^ r / (s.choose r : ℝ) ≤ (C.card : ℝ) := by
      calc
        ((n : ℝ) / (s : ℝ)) ^ r / (s.choose r : ℝ)
            ≤ ((n.choose r : ℝ) / (s.choose r : ℝ)) / (s.choose r : ℝ) :=
              div_le_div_of_nonneg_right hobs (le_of_lt hchpos)
        _ = (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 := by rw [div_div, sq]
        _ ≤ (C.card : ℝ) := hCreal
    have h2 : (((n : ℝ) * (r : ℝ)) / (Real.exp 1 * (s : ℝ) ^ 2)) ^ r ≤
        ((n : ℝ) / (s : ℝ)) ^ r / (s.choose r : ℝ) := by
      have hbase : (((n : ℝ) * (r : ℝ)) / (Real.exp 1 * (s : ℝ) ^ 2)) ^ r =
          ((n : ℝ) / (s : ℝ)) ^ r / (Real.exp 1 * (s : ℝ) / (r : ℝ)) ^ r := by
        rw [← div_pow]
        congr 1
        have hsne : (s : ℝ) ≠ 0 := by positivity
        have hrne : (r : ℝ) ≠ 0 := by positivity
        have hene : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
        field_simp [hsne, hrne, hene]
      rw [hbase]
      exact div_le_div_of_nonneg_left (by positivity) hchpos hch_ub
    exact h2.trans h1
  have hr_ge : 2 * Real.exp 1 * β * (s : ℝ) ≤ (r : ℝ) := by
    have h : Real.exp 1 * β * (s : ℝ) ≤ (r0 : ℝ) := Nat.le_ceil _
    have hr_cast : (r : ℝ) = 2 * (r0 : ℝ) := by exact_mod_cast rfl
    linarith
  have hbase_ge : (2 : ℝ) * (β * (n : ℝ) / (s : ℝ)) ≤
      (n : ℝ) * (r : ℝ) / (Real.exp 1 * (s : ℝ) ^ 2) := by
    have hden : (0 : ℝ) < Real.exp 1 * (s : ℝ) ^ 2 := by positivity
    have hsposR : (0 : ℝ) < (s : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hr_ge (by positivity : (0 : ℝ) ≤ (n : ℝ))
    have hlhs : 2 * (β * (n : ℝ) / (s : ℝ)) * (Real.exp 1 * (s : ℝ) ^ 2) =
        (n : ℝ) * (2 * Real.exp 1 * β * (s : ℝ)) := by
      field_simp [ne_of_gt hsposR]
    linarith
  have hCpos : 1 ≤ C.card := by
    have hpos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_ge_pow
    exact_mod_cast (show (0 : Nat) < C.card by exact_mod_cast hpos)
  let N : Nat := Nat.floor (Real.logb 2 (C.card : ℝ))
  have hC_ge_2N : 2 ^ N ≤ C.card := by
    have hle : (N : ℝ) ≤ Real.logb 2 (C.card : ℝ) :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hCpos))
    have hrp := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hle
    rw [Real.rpow_natCast] at hrp
    exact_mod_cast hrp
  have hcard_eq : Fintype.card (Fin N → Bool) ≤ C.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hC_ge_2N
  have hcard_coe : Fintype.card (Fin N → Bool) ≤ Fintype.card { A : Finset (Fin n) // A ∈ C } := by
    simpa [Fintype.card_coe] using hcard_eq
  obtain ⟨encSub⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
  let enc : (Fin N → Bool) → Finset (Fin n) := fun v => (encSub v).1
  have henc_mem : ∀ v, enc v ∈ C := fun v => (encSub v).2
  have henc_inj : Function.Injective enc := fun v₁ v₂ h => encSub.injective (Subtype.ext h)
  let mapStep : DiscreetStep t (fun _ => Finset (Fin n)) → DiscreetStep t (fun _ => Fin N → Bool) :=
    fun st =>
      { sender := st.sender
        receiver := st.receiver
        msg := fun h v => st.msg h (enc v)
        prefixFree := fun h₁ v₁ h₂ v₂ hp => st.prefixFree h₁ (enc v₁) h₂ (enc v₂) hp }
  let D' : DiscreetProto t (fun _ => Fin N → Bool) Bool :=
    { steps := D.steps.map mapStep
      outSender := D.outSender
      outReceiver := D.outReceiver
      outMsg := fun h v => D.outMsg h (enc v)
      outPrefixFree := fun h₁ v₁ h₂ v₂ hp => D.outPrefixFree h₁ (enc v₁) h₂ (enc v₂) hp
      decode := D.decode }
  have hrun_map : ∀ (steps : List (DiscreetStep t (fun _ => Finset (Fin n))))
      (x : Fin t → (Fin N → Bool)) (st0 : DiscreetState t),
      runDiscreetSteps (steps.map mapStep) x st0 =
        runDiscreetSteps steps (fun i => enc (x i)) st0 := by
    intro steps
    induction steps with
    | nil => intro _ _; rfl
    | cons st rest ih =>
        intro x st0
        simp only [List.map_cons, runDiscreetSteps]
        exact ih x (applyDiscreetStep st (fun i => enc (x i)) st0)
  have hD'_loc : ∀ i x, D'.localTranscript i x = D.localTranscript i (fun j => enc (x j)) := by
    intro i x
    have hall : D'.allSteps = D.allSteps.map mapStep := by
      simp [DiscreetProto.allSteps, DiscreetProto.outStep, D', mapStep]
    simp only [DiscreetProto.localTranscript, hall, hrun_map]
  have hD'_eval : ∀ x, D'.eval x = D.eval (fun j => enc (x j)) := by
    intro x
    simp only [DiscreetProto.eval, DiscreetProto.finalMsg, D', hrun_map]
  have hD'_B : D'.IsBounded B := fun i x => by rw [hD'_loc]; exact hB i _
  have hD'_comp : ComputesPartial D'.eval (eqDistFn N t) := by
    intro x z hz
    rw [hD'_eval]
    simp only [eqDistFn] at hz
    split_ifs at hz with hall hdist
    · cases Option.some.inj hz
      apply hcomp (fun j => enc (x j)) true
      have heq : ∀ i j : Fin t, enc (x i) = enc (x j) := fun i j => by rw [hall i j]
      have hcard : ∀ i : Fin t, (enc (x i)).card = s := fun i => hpack.1 _ (henc_mem _)
      simp only [eqSprdRealFn, eqSprdFn]
      split_ifs with h1 _
      · rfl
      · exact absurd ⟨hcard, heq⟩ h1
      · exact absurd ⟨hcard, heq⟩ h1
    · cases Option.some.inj hz
      apply hcomp (fun j => enc (x j)) false
      have hcard : ∀ i : Fin t, (enc (x i)).card = s := fun i => hpack.1 _ (henc_mem _)
      have hnotEq : ¬ (∀ i j : Fin t, enc (x i) = enc (x j)) := by
        intro hall'
        have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        exact hdist ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (henc_inj (hall' ⟨0, by omega⟩ ⟨1, by omega⟩))
      have hbonf := biUnion_card_ge_bonferroni (fun i => enc (x i)) hcard fun i j hne =>
        hpack.2 _ (henc_mem _) _ (henc_mem _) (fun heq => hdist i j hne (henc_inj heq))
      have hch2 : t.choose 2 * r = t * (t - 1) * r0 := by
        have h2 : t.choose 2 = t * (t - 1) / 2 := Nat.choose_two_right t
        have heven : 2 ∣ t * (t - 1) := Nat.even_mul_pred_self t |>.two_dvd
        rw [h2, show r = 2 * r0 from rfl, ← Nat.mul_assoc, Nat.div_mul_cancel heven]
      have hspread_real : γ * (n : ℝ) ≤ ((Finset.univ.biUnion fun i => enc (x i)).card : ℝ) := by
        have hbonfR : (t : ℝ) * (s : ℝ) ≤
            ((Finset.univ.biUnion fun i => enc (x i)).card : ℝ) +
            ((t * (t - 1) : Nat) : ℝ) * (r0 : ℝ) := by
          rw [hch2] at hbonf
          have h : (t * s : Nat) ≤ (Finset.univ.biUnion fun i => enc (x i)).card +
              t * (t - 1) * r0 := hbonf
          exact_mod_cast h
        have hs_ge : β * (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
        have hfactor : 0 ≤ (t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ)) := by
          have : 0 ≤ 1 - Real.exp 1 * β * (t : ℝ) := by linarith
          positivity
        calc
          γ * (n : ℝ) = (β * (n : ℝ)) * ((t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))) := by
            dsimp only [γ]; ring
          _ ≤ (s : ℝ) * ((t : ℝ) * (1 - Real.exp 1 * β * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hs_ge hfactor
          _ = (t : ℝ) * (s : ℝ) - (t : ℝ) ^ 2 * Real.exp 1 * β * (s : ℝ) := by ring
          _ ≤ (t : ℝ) * (s : ℝ) - ((t * (t - 1) : Nat) : ℝ) * (r0 : ℝ) := by linarith
          _ ≤ ((Finset.univ.biUnion fun i => enc (x i)).card : ℝ) := by linarith
      have hspread : ⌈γ * (n : ℝ)⌉₊ ≤ (Finset.univ.biUnion fun i => enc (x i)).card :=
        Nat.ceil_le.mpr hspread_real
      simp only [eqSprdRealFn, eqSprdFn, γ]
      split_ifs with h1 h2
      · exact absurd h1.2 hnotEq
      · rfl
      · exact absurd ⟨hcard, hspread⟩ h2
  have h32 := (thm_3_2_eqDist_lb N t B ht D' hD'_comp hD'_B).2
  have hN_gt : Real.logb 2 (C.card : ℝ) - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (Real.logb 2 (C.card : ℝ))
    linarith
  have hbase_pos : (0 : ℝ) < (2 : ℝ) * (β * (n : ℝ) / (s : ℝ)) := by positivity
  have hC_ge_base : ((2 : ℝ) * (β * (n : ℝ) / (s : ℝ))) ^ r ≤ (C.card : ℝ) :=
    (pow_le_pow_left₀ (le_of_lt hbase_pos) hbase_ge r).trans hC_ge_pow
  have hlogC : (r : ℝ) * Real.logb 2 (2 * (β * (n : ℝ) / (s : ℝ))) ≤ Real.logb 2 (C.card : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hC_ge_base
    simpa [Real.logb_pow] using h
  have hlog2_split : Real.logb 2 (2 * (β * (n : ℝ) / (s : ℝ))) =
      1 - Real.logb 2 ((s : ℝ) / (β * (n : ℝ))) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Real.logb_div (by positivity) (by positivity),
      Real.logb_div (by positivity) (by positivity)]
    ring
  have hs_lt : (s : ℝ) < β * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs_le_2βn : (s : ℝ) ≤ 2 * β * (n : ℝ) := by linarith
  have h2eβ_lt1 : 2 * Real.exp 1 * β < 1 := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h1 : 2 * (Real.exp 1 * β) ≤ (t : ℝ) * (Real.exp 1 * β) :=
      mul_le_mul_of_nonneg_right ht2 (by positivity)
    linarith
  have hr_le_4βn : (r : ℝ) ≤ 4 * β * (n : ℝ) := by
    have hr0_lt : (r0 : ℝ) < Real.exp 1 * β * (s : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr_cast : (r : ℝ) = 2 * (r0 : ℝ) := by exact_mod_cast rfl
    have h1 : 2 * Real.exp 1 * β * (s : ℝ) ≤ (s : ℝ) := by nlinarith
    linarith
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h := Real.log_lt_log (Real.exp_pos 1) h4
      simpa [Real.log_exp] using h
    have h22 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_ratio_le : Real.logb 2 ((s : ℝ) / (β * (n : ℝ))) ≤ 2 / (β * (n : ℝ)) := by
    rw [Real.logb]
    have hln : Real.log ((s : ℝ) / (β * (n : ℝ))) ≤ 1 / (β * (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (x := (s : ℝ) / (β * (n : ℝ))) (by positivity)
      have h2 : (s : ℝ) / (β * (n : ℝ)) - 1 ≤ 1 / (β * (n : ℝ)) := by
        rw [div_sub_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        linarith
      exact h1.trans h2
    have hln_nn : 0 ≤ Real.log ((s : ℝ) / (β * (n : ℝ))) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      exact Nat.le_ceil _
    calc
      Real.log ((s : ℝ) / (β * (n : ℝ))) / Real.log 2
          ≤ (1 / (β * (n : ℝ))) / (1 / 2) :=
            div_le_div₀ (by positivity) hln (by norm_num) (le_of_lt hlog2_gt_half)
      _ = 2 / (β * (n : ℝ)) := by ring
  have hloss_le : (r : ℝ) * Real.logb 2 ((s : ℝ) / (β * (n : ℝ))) ≤ 8 := by
    calc
      (r : ℝ) * Real.logb 2 ((s : ℝ) / (β * (n : ℝ)))
          ≤ (4 * β * (n : ℝ)) * (2 / (β * (n : ℝ))) := by
            have hnn : 0 ≤ Real.logb 2 ((s : ℝ) / (β * (n : ℝ))) := by
              apply Real.logb_nonneg (by norm_num)
              rw [one_le_div (by positivity)]
              exact Nat.le_ceil _
            exact mul_le_mul hr_le_4βn hlog_ratio_le hnn (by positivity)
      _ = 8 := by
            have hne : β * (n : ℝ) ≠ 0 := ne_of_gt (by positivity)
            field_simp [hne]; ring
  have hr_ge_main : 2 * Real.exp 1 * β ^ 2 * (n : ℝ) ≤ (r : ℝ) := by
    have hs_ge : β * (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    calc
      2 * Real.exp 1 * β ^ 2 * (n : ℝ) = 2 * Real.exp 1 * β * (β * (n : ℝ)) := by ring
      _ ≤ 2 * Real.exp 1 * β * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge (by positivity)
      _ ≤ (r : ℝ) := hr_ge
  rw [hlog2_split] at hlogC
  linarith

/-- The `t`-player Equal-vs-Distinct-Representatives promise problem `EQ-DR_{n, t}` (`CK16 §5.1`):
outputs `true` if all `t` subsets have cardinality `w` and are equal, `false` if all have
cardinality `w` and admit a system of distinct representatives `g : Fin t → Fin n` injective with
`∀ i, g i ∈ x i`, and `none` otherwise. -/
def eqDRFn (n t w : Nat) (x : Fin t → Finset (Fin n)) : Option Bool :=
  open Classical in
  if (∀ i : Fin t, (x i).card = w) ∧ (∀ i j : Fin t, x i = x j) then some true
  else if (∀ i : Fin t, (x i).card = w) ∧
      (∃ g : Fin t → Fin n, Function.Injective g ∧ ∀ i : Fin t, g i ∈ x i) then some false
  else none

/-- **`CK16 Theorem 5.1` (Lower Bound for `EQ-DR_{n, t}`, Integer Form):**
For `0 < w < t ≤ n`, every `B`-bounded discreet protocol computing `eqDRFn n t w` satisfies
`C(n, w) ≤ t · 2^B · C(t - 1, w)` and `w · log₂(n / t) - log₂ t ≤ B`. -/
theorem thm_5_1_eqDR_nat_lb (n t w B : Nat) (hw : 0 < w) (hwt : w < t) (htn : t ≤ n)
    (D : DiscreetProto t (fun _ => Finset (Fin n)) Bool)
    (hcomp : ComputesPartial D.eval (eqDRFn n t w)) (hB : D.IsBounded B) :
    n.choose w ≤ t * 2 ^ B * (t - 1).choose w ∧
    (w : ℝ) * Real.logb 2 ((n : ℝ) / (t : ℝ)) - Real.logb 2 (t : ℝ) ≤ (B : ℝ) := by
  classical
  have ht0 : 0 < t := by omega
  let Wsets : Finset (Finset (Fin n)) := Finset.univ.powersetCard w
  let F : Finset (Fin t → Finset (Fin n)) := Wsets.image fun S (_ : Fin t) => S
  have hinj : Function.Injective (fun (S : Finset (Fin n)) (_ : Fin t) => S) :=
    fun S₁ S₂ h => congrFun h ⟨0, ht0⟩
  have hFcard : F.card = n.choose w := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact Nat.choose_pos (by omega))
  let K : Nat := (t - 1).choose w
  have hsfs : IsStrongFoolingSet ht0 (eqDRFn n t w) K F := by
    intro N hwid
    obtain ⟨x₀, hx₀⟩ := N.core_nonempty
    have hx₀F : x₀ ∈ F := N.sub ⟨0, ht0⟩ (hx₀ ⟨0, ht0⟩)
    rcases Finset.mem_image.mp hx₀F with ⟨S₀, hS₀, rfl⟩
    have hS₀card : S₀.card = w := (Finset.mem_powersetCard.mp hS₀).2
    have hyes : eqDRFn n t w (fun _ => S₀) = some true := by
      simp [eqDRFn, hS₀card]
    have hgreed : ∀ (k : Nat) (hkt : k ≤ t), ∃ (f : Fin k → Finset (Fin n)) (g : Fin k → Fin n),
        (∀ j : Fin k, (fun _ => f j) ∈ N.part ⟨j.1, lt_of_lt_of_le j.2 hkt⟩) ∧
        (∀ j : Fin k, (f j).card = w) ∧
        Function.Injective g ∧
        (∀ j : Fin k, g j ∈ f j) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
            fun j => Fin.elim0 j, fun j => Fin.elim0 j,
            fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ k ih =>
          intro hk
          obtain ⟨f, g, hfp, hfcard, hginj, hgmem⟩ := ih (Nat.le_of_succ_le hk)
          let idx : Fin t := ⟨k, hk⟩
          let U : Finset (Fin n) := Finset.univ.image g
          have hUcard : U.card ≤ k := Finset.card_image_le.trans (by simp)
          let bad : Finset (Fin t → Finset (Fin n)) :=
            (U.powersetCard w).image fun S (_ : Fin t) => S
          have hbad_card : bad.card ≤ K := by
            calc
              bad.card ≤ (U.powersetCard w).card := Finset.card_image_le
              _ = U.card.choose w := Finset.card_powersetCard w U
              _ ≤ (t - 1).choose w := Nat.choose_le_choose w (by omega)
          have hlt : bad.card < (N.part idx).card := by
            have hw' := N.wid_le ht0 idx
            omega
          obtain ⟨z, hzpart, hznbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          rcases Finset.mem_image.mp (N.sub idx hzpart) with ⟨S, hS, rfl⟩
          have hScard : S.card = w := (Finset.mem_powersetCard.mp hS).2
          have hnsub : ¬ (S ⊆ U) := fun hsub => hznbad
            (Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hsub, hScard⟩, rfl⟩)
          obtain ⟨a, haS, haU⟩ := Finset.not_subset.mp hnsub
          let f' : Fin (k + 1) → Finset (Fin n) := fun j =>
            if hj : j.1 < k then f ⟨j.1, hj⟩ else S
          let g' : Fin (k + 1) → Fin n := fun j =>
            if hj : j.1 < k then g ⟨j.1, hj⟩ else a
          refine ⟨f', g', ?_, ?_, ?_, ?_⟩
          · intro j
            by_cases hj : j.1 < k
            · simpa [f', hj] using hfp ⟨j.1, hj⟩
            · have hjk : j.1 = k := by omega
              simp only [f', hj, ↓reduceDIte]
              have hfin : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin t) = idx := Fin.ext hjk
              rw [hfin]
              exact hzpart
          · intro j
            by_cases hj : j.1 < k
            · simpa [f', hj] using hfcard ⟨j.1, hj⟩
            · simpa [f', hj] using hScard
          · intro i j hij
            by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
            · simp only [g', hi, hj, ↓reduceDIte] at hij
              have hval : (⟨i.1, hi⟩ : Fin k).val = (⟨j.1, hj⟩ : Fin k).val :=
                congrArg Fin.val (hginj hij)
              exact Fin.ext hval
            · simp only [g', hi, hj, ↓reduceDIte] at hij
              exfalso
              exact haU (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩)
            · simp only [g', hi, hj, ↓reduceDIte] at hij
              exfalso
              exact haU (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩)
            · exact Fin.ext (by omega)
          · intro j
            by_cases hj : j.1 < k
            · simpa [f', g', hj] using hgmem ⟨j.1, hj⟩
            · simpa [f', g', hj] using haS
    obtain ⟨y, g, hypart, hycard, hginj, hgmem⟩ := hgreed t le_rfl
    have hySpan : y ∈ N.span := fun i => ⟨fun _ => y i, hypart i, rfl⟩
    have hnotEq : ¬ (∀ i j : Fin t, y i = y j) := by
      intro hall
      have hsub : Finset.univ.image g ⊆ y ⟨0, ht0⟩ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rw [← hall i ⟨0, ht0⟩]
        exact hgmem i
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
        hycard ⟨0, ht0⟩] at hle
      omega
    have hno : eqDRFn n t w y = some false := by
      simp only [eqDRFn, hycard, hnotEq, and_false, ↓reduceIte]
      have hex : ∃ g' : Fin t → Fin n, Function.Injective g' ∧ ∀ i, g' i ∈ y i :=
        ⟨g, hginj, hgmem⟩
      simp [hex]
    exact ⟨fun _ => S₀, N.core_mem_span hx₀, y, hySpan, true, false, hyes, hno, by decide⟩
  have hKpos : 0 < K := Nat.choose_pos (by omega)
  have hbound := lem_2_8_strong_fooling_set_bound ht0 (eqDRFn n t w) K B F hFne hsfs D hcomp hB
  have hnat : n.choose w ≤ t * 2 ^ B * (t - 1).choose w := by simpa [hFcard, K] using hbound.1
  refine ⟨hnat, ?_⟩
  have hle_t : (t - 1).choose w ≤ t.choose w := Nat.choose_le_choose w (Nat.sub_le t 1)
  have hobs := obs_3_1_choose_ratio_ge_pow (k := w) (ℓ := t) (n := n) (by omega) htn ht0
  have hreal_bound := hbound.2 hKpos
  rw [hFcard] at hreal_bound
  have hratio_le : ((n : ℝ) / (t : ℝ)) ^ w / (t : ℝ) ≤
      (n.choose w : ℝ) / ((t : ℝ) * (K : ℝ)) := by
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hK_le : (K : ℝ) ≤ (t.choose w : ℝ) := by exact_mod_cast hle_t
    calc
      ((n : ℝ) / (t : ℝ)) ^ w / (t : ℝ)
          ≤ ((n.choose w : ℝ) / (t.choose w : ℝ)) / (t : ℝ) :=
            div_le_div_of_nonneg_right hobs (le_of_lt htpos)
      _ ≤ ((n.choose w : ℝ) / (K : ℝ)) / (t : ℝ) :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hKposR hK_le) (le_of_lt htpos)
      _ = (n.choose w : ℝ) / ((t : ℝ) * (K : ℝ)) := by rw [div_div, mul_comm]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow] at hlog
  linarith

/-- **`CK16 Theorem 5.1` (`ℝ` parameter form):**
For `0 < β < 1`, `⌈β n⌉ < t ≤ n`, every `B`-bounded discreet protocol computing
`eqDRFn n t ⌈β n⌉` satisfies `(β log₂(n / t)) n - log₂ t ≤ B`. -/
theorem thm_5_1_eqDR_lb (n t B : Nat) (β : ℝ) (hβ : 0 < β) (hn : 0 < n)
    (hwt : ⌈β * (n : ℝ)⌉₊ < t) (htn : t ≤ n)
    (D : DiscreetProto t (fun _ => Finset (Fin n)) Bool)
    (hcomp : ComputesPartial D.eval (eqDRFn n t ⌈β * (n : ℝ)⌉₊)) (hB : D.IsBounded B) :
    (β * Real.logb 2 ((n : ℝ) / (t : ℝ))) * (n : ℝ) - Real.logb 2 (t : ℝ) ≤ (B : ℝ) := by
  have hwpos : 0 < ⌈β * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hnat := (thm_5_1_eqDR_nat_lb n t ⌈β * (n : ℝ)⌉₊ B hwpos hwt htn D hcomp hB).2
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (t : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div htpos]
    exact_mod_cast htn
  have hw_ge : β * (n : ℝ) ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  calc
    (β * Real.logb 2 ((n : ℝ) / (t : ℝ))) * (n : ℝ) - Real.logb 2 (t : ℝ)
        = (β * (n : ℝ)) * Real.logb 2 ((n : ℝ) / (t : ℝ)) - Real.logb 2 (t : ℝ) := by ring
    _ ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) * Real.logb 2 ((n : ℝ) / (t : ℝ)) - Real.logb 2 (t : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hw_ge hlog_nn]
    _ ≤ (B : ℝ) := hnat

/-! ## Section 5: Two-Party Edge Connectivity (`XCONN`) & Inline Gilbert–Varshamov (`CK16` §5.2) -/

/-- Simple undirected graph on `m` vertices represented as a Boolean adjacency matrix. -/
abbrev UndirGraph (m : Nat) : Type := Fin m → Fin m → Bool

/-- Symmetric difference (XOR) of two undirected graphs on `m` vertices. -/
def xorGraph {m : Nat} (G₁ G₂ : UndirGraph m) : UndirGraph m :=
  fun u v => xor (G₁ u v) (G₂ u v)

/-- Remove a finite set `F` of undirected edges (either orientation) from graph `G`. -/
def removeEdges {m : Nat} (G : UndirGraph m) (F : Finset (Fin m × Fin m)) : UndirGraph m :=
  fun u v => G u v && !decide ((u, v) ∈ F ∨ (v, u) ∈ F)

/-- Reachability by a walk of edges in `G` (reflexive-transitive closure of `G u v = true`). -/
inductive IsReachable {m : Nat} (G : UndirGraph m) : Fin m → Fin m → Prop
  | refl (u : Fin m) : IsReachable G u u
  | step {u v w : Fin m} : G u v = true → IsReachable G v w → IsReachable G u w

private lemma IsReachable.trans {m : Nat} {G : UndirGraph m} {u v w : Fin m}
    (h1 : IsReachable G u v) (h2 : IsReachable G v w) : IsReachable G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact IsReachable.step hadj (ih h2)

/-- An undirected graph `G` is connected if every pair of vertices is mutually reachable. -/
def IsGraphConnected {m : Nat} (G : UndirGraph m) : Prop :=
  ∀ u v : Fin m, IsReachable G u v

/-- An undirected graph `G` is `k`-edge-connected if removing any `< k` edges leaves it connected. -/
def IsKEdgeConnected {m : Nat} (k : Nat) (G : UndirGraph m) : Prop :=
  ∀ F : Finset (Fin m × Fin m), F.card < k → IsGraphConnected (removeEdges G F)

/-- **Clique-Union `k`-Edge-Connectivity Lemma (`CK16 §5.2`):**
On `Fin (2 * h)` (`h ≥ 2`), if symmetric `G` contains complete cliques on `L = {u | u.1 < h}`
and `R = {u | h ≤ u.1}`, and at least `k` cross edges (`u.1 < h ∧ h ≤ v.1`) with `1 ≤ k ≤ h - 1`,
then `G` is `k`-edge-connected. -/
theorem clique_union_k_edge_connected {h k : Nat} (hh : 2 ≤ h) (_hk : 1 ≤ k) (hkh : k ≤ h - 1)
    (G : UndirGraph (2 * h)) (hsym : ∀ u v, G u v = G v u)
    (hL : ∀ u v : Fin (2 * h), u.1 < h → v.1 < h → u ≠ v → G u v = true)
    (hR : ∀ u v : Fin (2 * h), h ≤ u.1 → h ≤ v.1 → u ≠ v → G u v = true)
    (hcross : k ≤ (Finset.univ.filter fun p : Fin h × Fin h =>
      G ⟨p.1.1, by omega⟩ ⟨h + p.2.1, by omega⟩ = true).card) :
    IsKEdgeConnected k G := by
  intro F hF
  have hsame_side : ∀ (S : Finset (Fin (2 * h))),
      S.card = h → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = true) →
      ∀ u ∈ S, ∀ v ∈ S, IsReachable (removeEdges G F) u v := by
    intro S hScard hSclique u hu v hv
    by_cases huv : u = v
    · subst huv; exact IsReachable.refl u
    · by_cases hdir : removeEdges G F u v = true
      · exact IsReachable.step hdir (IsReachable.refl v)
      · have hhit_uv : (u, v) ∈ F ∨ (v, u) ∈ F := by
          unfold removeEdges at hdir
          have hadj : G u v = true := hSclique u hu v hv huv
          rw [hadj] at hdir
          by_contra hn; exact hdir (by simp [hn])
        let F' := F.filter fun e => e ≠ (u, v) ∧ e ≠ (v, u)
        have hF'_lt : F'.card < h - 2 := by
          have hsub : F' ⊂ F := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ F)]
            rcases hhit_uv with h1 | h2
            · exact ⟨(u, v), h1, by simp⟩
            · exact ⟨(v, u), h2, by simp⟩
          have := Finset.card_lt_card hsub; omega
        let mid := (S.erase u).erase v
        have hmid_card : mid.card = h - 2 := by
          have h1 : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hu, hScard]; omega
        let F_inc := F'.filter fun e => (e.1 = u ∨ e.1 = v) ∨ (e.2 = u ∨ e.2 = v)
        let badMid : Finset (Fin (2 * h)) :=
          F_inc.biUnion fun e => ({e.1, e.2} : Finset (Fin (2 * h))) ∩ mid
        have hbad_le : badMid.card ≤ F_inc.card := by
          calc
            badMid.card ≤ ∑ e ∈ F_inc, (({e.1, e.2} : Finset (Fin (2 * h))) ∩ mid).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _e ∈ F_inc, 1 := Finset.sum_le_sum fun e he => by
                have hinc := (Finset.mem_filter.mp he).2
                have hu_not : u ∉ mid := by simp [mid]
                have hv_not : v ∉ mid := by simp [mid]
                have hnotboth : ¬ (e.1 ∈ mid ∧ e.2 ∈ mid) := by
                  rintro ⟨h1, h2⟩
                  rcases hinc with (rfl | rfl) | (rfl | rfl) <;>
                    first | exact hu_not h1 | exact hv_not h1 | exact hu_not h2 | exact hv_not h2
                by_cases h1 : e.1 ∈ mid
                · have h2 : e.2 ∉ mid := fun h => hnotboth ⟨h1, h⟩
                  have hsub : ({e.1, e.2} : Finset (Fin (2 * h))) ∩ mid ⊆ {e.1} := by
                    intro z hz
                    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    exact hz.1.resolve_right fun h => h2 (h ▸ hz.2)
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hsub : ({e.1, e.2} : Finset (Fin (2 * h))) ∩ mid ⊆ {e.2} := by
                    intro z hz
                    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    exact hz.1.resolve_left fun h => h1 (h ▸ hz.2)
                  exact (Finset.card_le_card hsub).trans (by simp)
            _ = F_inc.card := by simp
        have hFinc_lt : badMid.card < mid.card := by
          have : F_inc.card ≤ F'.card := Finset.card_filter_le _ _; omega
        have hne : (mid \ badMid).Nonempty := Finset.sdiff_nonempty.mpr fun hsub => by
          have := Finset.card_le_card hsub; omega
        obtain ⟨w, hw⟩ := hne
        have hw_mid : w ∈ mid := (Finset.mem_sdiff.mp hw).1
        have hw_notbad : w ∉ badMid := (Finset.mem_sdiff.mp hw).2
        have hw_S : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mid)
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw_mid)).1
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_mid).1
        have hnot_F : ∀ a : Fin (2 * h), (a = u ∨ a = v) → (a, w) ∉ F ∧ (w, a) ∉ F := by
          intro a ha
          refine ⟨fun hmem => ?_, fun hmem => ?_⟩
          · have hmem' : (a, w) ∈ F' := Finset.mem_filter.mpr ⟨hmem,
              fun h => hwv (congrArg Prod.snd h), fun h => hwu (congrArg Prod.snd h)⟩
            have hinc : (a, w) ∈ F_inc := Finset.mem_filter.mpr ⟨hmem', Or.inl ha⟩
            exact hw_notbad (Finset.mem_biUnion.mpr ⟨(a, w), hinc,
              Finset.mem_inter.mpr ⟨by simp, hw_mid⟩⟩)
          · have hmem' : (w, a) ∈ F' := Finset.mem_filter.mpr ⟨hmem,
              fun h => hwu (congrArg Prod.fst h), fun h => hwv (congrArg Prod.fst h)⟩
            have hinc : (w, a) ∈ F_inc := Finset.mem_filter.mpr ⟨hmem', Or.inr ha⟩
            exact hw_notbad (Finset.mem_biUnion.mpr ⟨(w, a), hinc,
              Finset.mem_inter.mpr ⟨by simp, hw_mid⟩⟩)
        have huw : removeEdges G F u w = true := by
          unfold removeEdges; have h1 := hnot_F u (Or.inl rfl)
          simp [hSclique u hu w hw_S (Ne.symm hwu), h1.1, h1.2]
        have hwv_e : removeEdges G F w v = true := by
          unfold removeEdges; have h1 := hnot_F v (Or.inr rfl)
          simp [hSclique w hw_S v hv hwv, h1.1, h1.2]
        exact IsReachable.step huw (IsReachable.step hwv_e (IsReachable.refl v))
  let Lset : Finset (Fin (2 * h)) := Finset.univ.filter fun u => u.1 < h
  let Rset : Finset (Fin (2 * h)) := Finset.univ.filter fun u => h ≤ u.1
  have hLcard : Lset.card = h := by
    have hbij : Lset.card = (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h' => Fin.ext (congrArg (fun z : Fin h => z.1) h'))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    simpa using hbij
  have hRcard : Rset.card = h := by
    have hbij : Rset.card = (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_bij
        (fun u hu => ⟨u.1 - h, by have := (Finset.mem_filter.mp hu).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ h₁ _ h₂ h' => by
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
          have hv := congrArg (fun z : Fin h => z.1) h'; dsimp at hv; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨h + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right h i.1⟩,
          Fin.ext (by simp)⟩)
    simpa using hbij
  have hLreach := hsame_side Lset hLcard
    (fun u hu v hv => hL u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  have hRreach := hsame_side Rset hRcard
    (fun u hu v hv => hR u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  let crossGood := Finset.univ.filter fun p : Fin h × Fin h =>
    G ⟨p.1.1, by omega⟩ ⟨h + p.2.1, by omega⟩ = true
  let crossHit := crossGood.filter fun p : Fin h × Fin h =>
    (⟨p.1.1, by omega⟩, ⟨h + p.2.1, by omega⟩) ∈ F ∨
    (⟨h + p.2.1, by omega⟩, ⟨p.1.1, by omega⟩) ∈ F
  have hhit_le : crossHit.card ≤ F.card := by
    let pick : { p : Fin h × Fin h // p ∈ crossHit } →
        { e : Fin (2 * h) × Fin (2 * h) // e ∈ F } := fun p =>
      if h1 : (⟨p.1.1.1, by omega⟩, ⟨h + p.1.2.1, by omega⟩) ∈ F then ⟨_, h1⟩
      else ⟨(⟨h + p.1.2.1, by omega⟩, ⟨p.1.1.1, by omega⟩),
        ((Finset.mem_filter.mp p.2).2).resolve_left h1⟩
    have hinj : Function.Injective pick := by
      intro x y hxy
      have hval := congrArg Subtype.val hxy
      dsimp only [pick] at hval
      split_ifs at hval with hx hy hy
      · have h1 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.1.1) hval
        have h2 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.2.1) hval
        dsimp at h1 h2
        exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
      · have h1 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.1.1) hval
        dsimp at h1; omega
      · have h1 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.1.1) hval
        dsimp at h1; omega
      · have h1 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.1.1) hval
        have h2 := congrArg (fun e : Fin (2 * h) × Fin (2 * h) => e.2.1) hval
        dsimp at h1 h2
        exact Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext (by omega)))
    have hc := Fintype.card_le_of_injective pick hinj
    simpa [Fintype.card_subtype] using hc
  have hsurv_ne : (crossGood \ crossHit).Nonempty := Finset.sdiff_nonempty.mpr fun hsub => by
    have hcg : k ≤ crossGood.card := hcross
    have := Finset.card_le_card hsub; omega
  obtain ⟨⟨a, b⟩, hab⟩ := hsurv_ne
  let u₀ : Fin (2 * h) := ⟨a.1, by omega⟩
  let v₀ : Fin (2 * h) := ⟨h + b.1, by omega⟩
  have hu₀L : u₀ ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
  have hv₀R : v₀ ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v₀]; omega⟩
  have hab_G : G u₀ v₀ = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hab).1).2
  have hab_notF : ¬ ((u₀, v₀) ∈ F ∨ (v₀, u₀) ∈ F) := fun hmem =>
    (Finset.mem_sdiff.mp hab).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hab).1, hmem⟩)
  have hedge_LR : removeEdges G F u₀ v₀ = true := by unfold removeEdges; simp [hab_G, hab_notF]
  have hedge_RL : removeEdges G F v₀ u₀ = true := by
    unfold removeEdges; rw [hsym v₀ u₀]; simp [hab_G, not_or.mp hab_notF]
  intro u v
  by_cases hu : u.1 < h <;> by_cases hv : v.1 < h
  · exact hLreach u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · exact (hLreach u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) u₀ hu₀L).trans
      ((IsReachable.step hedge_LR (IsReachable.refl v₀)).trans
        (hRreach v₀ hv₀R v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)))
  · exact (hRreach u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) v₀ hv₀R).trans
      ((IsReachable.step hedge_RL (IsReachable.refl u₀)).trans
        (hLreach u₀ hu₀L v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))
  · exact hRreach u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

-- Shared clique-union cross-edge embedding for `XCONN` and strong-promise `XCONN`.
private def xconnMkA {h : Nat} (M : Fin h × Fin h → Bool) : UndirGraph (2 * h) := fun u v =>
  if hu : u.1 < h then
    if hv : v.1 < h then decide (u ≠ v) else M (⟨u.1, hu⟩, ⟨v.1 - h, by omega⟩)
  else
    if hv : v.1 < h then M (⟨v.1, hv⟩, ⟨u.1 - h, by omega⟩) else false

private def xconnMkB {h : Nat} (M : Fin h × Fin h → Bool) : UndirGraph (2 * h) := fun u v =>
  if hu : u.1 < h then
    if hv : v.1 < h then false else M (⟨u.1, hu⟩, ⟨v.1 - h, by omega⟩)
  else
    if hv : v.1 < h then M (⟨v.1, hv⟩, ⟨u.1 - h, by omega⟩) else decide (u ≠ v)

private lemma xconn_diag_disconn {h : Nat} (hh : 1 ≤ h) (M : Fin h × Fin h → Bool) :
    ¬ IsGraphConnected (xorGraph (xconnMkA M) (xconnMkB M)) := by
  intro hconn
  have hreach := hconn ⟨0, by omega⟩ ⟨h, by omega⟩
  have hstay : ∀ u v : Fin (2 * h),
      IsReachable (xorGraph (xconnMkA M) (xconnMkB M)) u v → u.1 < h → v.1 < h := by
    intro u v hr
    induction hr with
    | refl _ => exact id
    | step hadj _ ih =>
        intro hu
        apply ih
        by_contra hv
        simp only [xorGraph, xconnMkA, xconnMkB, hu, hv, ↓reduceDIte] at hadj
        cases M (⟨_, hu⟩, ⟨_, by omega⟩) <;> simp at hadj
  have := hstay ⟨0, by omega⟩ ⟨h, by omega⟩ hreach (by dsimp; omega)
  dsimp at this; omega

/-- **Two-Party Plain `XCONN` Lower Bound (`CK16 §5.2`, `n^2 / 4` bits):**
Every deterministic 2-player communication protocol deciding whether `xorGraph G_A G_B` is
connected on `n = 2 * h` vertices (`h ≥ 1`) requires total communication at least `h^2 = n^2 / 4`. -/
theorem xconn_plain_lb (h C : Nat) (hh : 1 ≤ h)
    (D : BlackboardProto 2 (fun _ => UndirGraph (2 * h)) Bool)
    (hcomp : ComputesPartial D.eval
      (fun G => open Classical in some (decide (IsGraphConnected (xorGraph (G 0) (G 1))))))
    (hC : D.IsTotCostBounded C) :
    h ^ 2 ≤ C := by
  classical
  let mkPair : (Fin h × Fin h → Bool) → (Fin 2 → UndirGraph (2 * h)) := fun M i =>
    if i.1 = 0 then xconnMkA M else xconnMkB M
  have hinj : Function.Injective mkPair := by
    intro M₁ M₂ hEq
    funext ⟨a, b⟩
    have h0 := congrFun (congrFun (congrFun hEq 0) ⟨a.1, by omega⟩) ⟨h + b.1, by omega⟩
    have ha : a.1 < h := a.2
    have hb : ¬ (h + b.1 < h) := by omega
    simp only [mkPair, Fin.val_zero, ↓reduceIte, xconnMkA, ha, hb, ↓reduceDIte] at h0
    have hsub : (⟨h + b.1 - h, by omega⟩ : Fin h) = b := Fin.ext (by simp)
    simpa [hsub] using h0
  let P : Finset (Fin 2 → UndirGraph (2 * h)) := Finset.univ.image mkPair
  have hPcard : P.card = 2 ^ (h ^ 2) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_prod, pow_two]
  have hconn_ne : ∀ M₁ M₂ : Fin h × Fin h → Bool, M₁ ≠ M₂ →
      IsGraphConnected (xorGraph (xconnMkA M₁) (xconnMkB M₂)) := by
    intro M₁ M₂ hne
    have hex : ∃ p : Fin h × Fin h, M₁ p ≠ M₂ p := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨⟨a, b⟩, hab⟩
    let G := xorGraph (xconnMkA M₁) (xconnMkB M₂)
    have hL : ∀ u v : Fin (2 * h), u.1 < h → v.1 < h → u ≠ v → G u v = true := fun u v hu hv hne' => by
      simp [G, xorGraph, xconnMkA, xconnMkB, hu, hv, hne']
    have hR : ∀ u v : Fin (2 * h), h ≤ u.1 → h ≤ v.1 → u ≠ v → G u v = true := fun u v hu hv hne' => by
      have hu' : ¬ (u.1 < h) := by omega
      have hv' : ¬ (v.1 < h) := by omega
      simp [G, xorGraph, xconnMkA, xconnMkB, hu', hv', hne']
    have hcross_LR : G ⟨a.1, by omega⟩ ⟨h + b.1, by omega⟩ = true := by
      have ha : a.1 < h := a.2; have hb : ¬ (h + b.1 < h) := by omega
      simp only [G, xorGraph, xconnMkA, xconnMkB, ha, hb, ↓reduceDIte]
      have hsub : (⟨h + b.1 - h, by omega⟩ : Fin h) = b := Fin.ext (by simp)
      rw [hsub]; cases h1 : M₁ (a, b) <;> cases h2 : M₂ (a, b) <;> simp_all
    have hcross_RL : G ⟨h + b.1, by omega⟩ ⟨a.1, by omega⟩ = true := by
      have ha : a.1 < h := a.2; have hb : ¬ (h + b.1 < h) := by omega
      simp only [G, xorGraph, xconnMkA, xconnMkB, ha, hb, ↓reduceDIte]
      have hsub : (⟨h + b.1 - h, by omega⟩ : Fin h) = b := Fin.ext (by simp)
      rw [hsub]; cases h1 : M₁ (a, b) <;> cases h2 : M₂ (a, b) <;> simp_all
    have hreachL : ∀ u v : Fin (2 * h), u.1 < h → v.1 < h → IsReachable G u v := fun u v hu hv => by
      by_cases huv : u = v
      · subst huv; exact IsReachable.refl u
      · exact IsReachable.step (hL u v hu hv huv) (IsReachable.refl v)
    have hreachR : ∀ u v : Fin (2 * h), h ≤ u.1 → h ≤ v.1 → IsReachable G u v := fun u v hu hv => by
      by_cases huv : u = v
      · subst huv; exact IsReachable.refl u
      · exact IsReachable.step (hR u v hu hv huv) (IsReachable.refl v)
    intro u v
    by_cases hu : u.1 < h <;> by_cases hv : v.1 < h
    · exact hreachL u v hu hv
    · exact (hreachL u ⟨a.1, by omega⟩ hu a.2).trans
        ((IsReachable.step hcross_LR (IsReachable.refl _)).trans
          (hreachR ⟨h + b.1, by omega⟩ v (by dsimp; omega) (by omega)))
    · exact (hreachR u ⟨h + b.1, by omega⟩ (by omega) (by dsimp; omega)).trans
        ((IsReachable.step hcross_RL (IsReachable.refl _)).trans (hreachL ⟨a.1, by omega⟩ v a.2 hv))
    · exact hreachR u v (by omega) (by omega)
  have hwf : IsWeakFoolingSet
      (fun G : Fin 2 → UndirGraph (2 * h) => some (decide (IsGraphConnected (xorGraph (G 0) (G 1)))))
      1 P := by
    intro Q hQsub hQcard
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hQcard
    rcases Finset.mem_image.mp (hQsub hx) with ⟨M₁, _, rfl⟩
    rcases Finset.mem_image.mp (hQsub hy) with ⟨M₂, _, rfl⟩
    have hMne : M₁ ≠ M₂ := fun h' => hxy (by rw [h'])
    let z : Fin 2 → UndirGraph (2 * h) := fun i => if i.1 = 0 then xconnMkA M₁ else xconnMkB M₂
    have hz_span : z ∈ spanRect (↑Q : Set (Fin 2 → UndirGraph (2 * h))) := by
      intro i; fin_cases i
      · exact ⟨mkPair M₁, hx, rfl⟩
      · exact ⟨mkPair M₂, hy, rfl⟩
    have hx_span : mkPair M₁ ∈ spanRect (↑Q : Set (Fin 2 → UndirGraph (2 * h))) :=
      fun _ => ⟨mkPair M₁, hx, rfl⟩
    refine ⟨mkPair M₁, hx_span, z, hz_span, false, true, ?_, ?_, by decide⟩
    · simp [mkPair, xconn_diag_disconn hh M₁]
    · simp [z, hconn_ne M₁ M₂ hMne]
  have hnat := (lem_2_2_weak_fooling_set_bound _ 1 C P hwf D hcomp hC).1
  rw [hPcard, one_mul] at hnat
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat

/-- Hamming distance between two binary strings in `Fin M → Bool`. -/
def hammingDist {M : Nat} (x y : Fin M → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin M => x i ≠ y i).card

/-- **Inline Greedy Gilbert–Varshamov Ball-Packing Bound (`0` External ECC Black Boxes):**
For every block length `M` and minimum distance `d ≥ 1`, there exists a binary code
`C : Finset (Fin M → Bool)` with pairwise Hamming distance `≥ d` satisfying
`2 ^ M ≤ C.card * (∑ j ∈ Finset.range d, M.choose j)`. -/
theorem gilbert_varshamov_code (M d : Nat) (hd : 1 ≤ d) :
    ∃ C : Finset (Fin M → Bool),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      2 ^ M ≤ C.card * (∑ j ∈ Finset.range d, M.choose j) := by
  classical
  let IsCode : Finset (Fin M → Bool) → Prop :=
    fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
  let Valid : Finset (Finset (Fin M → Bool)) := Finset.univ.filter IsCode
  have hne : Valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsCode]⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image Valid Finset.card hne
  have hCcode : IsCode C := (Finset.mem_filter.mp hCmem).2
  refine ⟨C, hCcode, ?_⟩
  let ball : (Fin M → Bool) → Finset (Fin M → Bool) := fun c =>
    Finset.univ.filter fun v => hammingDist c v < d
  have hcov : (Finset.univ : Finset (Fin M → Bool)) ⊆ C.biUnion ball := by
    intro v _
    by_contra hnot
    simp only [Finset.mem_biUnion, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    have hv_notC : v ∉ C := by
      intro hvC
      have h0 : hammingDist v v = 0 := by simp [hammingDist]
      have hge := hnot v hvC; omega
    have hCode' : IsCode (insert v C) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxC <;>
      rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact absurd rfl hxy
      · have := hnot y hyC
        have hsym : hammingDist y x = hammingDist x y := by
          unfold hammingDist; congr 1; ext i; simp [ne_comm]
        omega
      · exact hnot x hxC
      · exact hCcode x hxC y hyC hxy
    have hmem' : insert v C ∈ Valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCode'⟩
    have hle := hCmax (insert v C) hmem'
    rw [Finset.card_insert_of_notMem hv_notC] at hle; omega
  have hball_card : ∀ c : Fin M → Bool, (ball c).card = ∑ j ∈ Finset.range d, M.choose j := by
    intro c
    have hpart : ball c = (Finset.range d).biUnion fun j =>
        Finset.univ.filter fun v : Fin M → Bool => hammingDist c v = j := by
      ext v; simp [ball]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range d) : Set Nat)
        (fun j => Finset.univ.filter fun v : Fin M → Bool => hammingDist c v = j) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbij : (Finset.univ.filter fun v : Fin M → Bool => hammingDist c v = j).card =
        ((Finset.univ : Finset (Fin M)).powersetCard j).card := by
      refine Finset.card_bij (fun v _ => Finset.univ.filter fun i : Fin M => c i ≠ v i) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ hEq
        funext i
        have hi : (c i ≠ v₁ i) ↔ (c i ≠ v₂ i) := by simpa using Finset.ext_iff.mp hEq i
        cases hc : c i <;> cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
      · intro S hS
        let v : Fin M → Bool := fun i => if i ∈ S then !c i else c i
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hfilt : (Finset.univ.filter fun i : Fin M => c i ≠ v i) = S := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
            by_cases hi : i ∈ S <;> simp [hi]
          unfold hammingDist; rw [hfilt]; exact (Finset.mem_powersetCard.mp hS).2
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
          by_cases hi : i ∈ S <;> simp [hi]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have htot : 2 ^ M ≤ (C.biUnion ball).card := by
    have h1 := Finset.card_le_card hcov; simpa [Fintype.card_pi] using h1
  calc
    2 ^ M ≤ (C.biUnion ball).card := htot
    _ ≤ ∑ c ∈ C, (ball c).card := Finset.card_biUnion_le
    _ = ∑ _c ∈ C, ∑ j ∈ Finset.range d, M.choose j := Finset.sum_congr rfl fun c _ => hball_card c
    _ = C.card * (∑ j ∈ Finset.range d, M.choose j) := by rw [Finset.sum_const, smul_eq_mul]

/-- Partial promise function for **Strong-Promise `XCONN`** on `2 * h` vertices:
returns `some false` if `xorGraph G_A G_B` is disconnected, `some true` if it is
`(h - 1)`-edge-connected, and `none` otherwise. -/
noncomputable def xconnStrongPromiseFn (h : Nat) (G : Fin 2 → UndirGraph (2 * h)) : Option Bool :=
  open Classical in
  if ¬ IsGraphConnected (xorGraph (G 0) (G 1)) then some false
  else if IsKEdgeConnected (h - 1) (xorGraph (G 0) (G 1)) then some true
  else none

private lemma gv_ball_le_two_pow_half_sq {h : Nat} (hh : 16 ≤ h) :
    (∑ j ∈ Finset.range (h - 1), (h ^ 2).choose j) ≤ 2 ^ (h ^ 2 / 2) := by
  have hh4 : h ^ 4 ≤ 2 ^ h := by
    have hind : ∀ m : Nat, 16 ≤ m → m ^ 4 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
            have hk16 : 16 ≤ k := hk
            nlinarith [sq_nonneg k, sq_nonneg (k ^ 2)]
          calc
            (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := by ring
    exact hind h hh
  have hterm : ∀ j ∈ Finset.range (h - 1), (h ^ 2).choose j ≤ (h ^ 2) ^ (h - 2) := by
    intro j hj
    have hjlt : j < h - 1 := Finset.mem_range.mp hj
    have h1 : (h ^ 2).choose j ≤ (h ^ 2) ^ j := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow (h ^ 2) j)
    have h2 : (h ^ 2) ^ j ≤ (h ^ 2) ^ (h - 2) := Nat.pow_le_pow_right (by nlinarith) (by omega)
    exact h1.trans h2
  have hsum_le : (∑ j ∈ Finset.range (h - 1), (h ^ 2).choose j) ≤ h ^ (2 * h - 3) := by
    calc
      (∑ j ∈ Finset.range (h - 1), (h ^ 2).choose j)
          ≤ ∑ _j ∈ Finset.range (h - 1), (h ^ 2) ^ (h - 2) := Finset.sum_le_sum hterm
      _ = (h - 1) * (h ^ 2) ^ (h - 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ h * (h ^ 2) ^ (h - 2) := Nat.mul_le_mul_right _ (Nat.sub_le h 1)
      _ = h * h ^ (2 * (h - 2)) := by rw [← pow_mul]
      _ = h ^ (2 * (h - 2) + 1) := by rw [pow_succ']
      _ = h ^ (2 * h - 3) := by congr 1; omega
  have hpow4 : (h ^ (2 * h - 3)) ^ 2 ≤ (2 ^ (h ^ 2 / 2)) ^ 2 := by
    have h1 : (h ^ (2 * h - 3)) ^ 2 = h ^ (4 * h - 6) := by rw [← pow_mul]; congr 1; omega
    have h2 : h ^ (4 * h - 6) ≤ (h ^ 4) ^ (h - 1) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (h ^ 4) ^ (h - 1) ≤ (2 ^ h) ^ (h - 1) := Nat.pow_le_pow_left hh4 (h - 1)
    have h4 : (2 ^ h) ^ (h - 1) = 2 ^ (h * (h - 1)) := by rw [← pow_mul]
    have h5 : 2 ^ (h * (h - 1)) ≤ (2 ^ (h ^ 2 / 2)) ^ 2 := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have hsq : h ^ 2 = h * (h - 1) + h := by
        calc
          h ^ 2 = h * ((h - 1) + 1) := by rw [pow_two]; congr 1; omega
          _ = h * (h - 1) + h := by ring
      omega
    exact h1.le.trans (h2.trans (h3.trans (h4.le.trans h5)))
  have hle_base : h ^ (2 * h - 3) ≤ 2 ^ (h ^ 2 / 2) :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.zero_le _) hpow4
  exact hsum_le.trans hle_base

/-- **`CK16 §5.2` Strong-Promise `XCONN` `Ω(n^2)` Lower Bound (via Inline Gilbert–Varshamov):**
For every `h ≥ 16` (`n = 2 * h` vertices), every deterministic 2-player protocol deciding
strong-promise `XCONN` (`disconnected` vs `(h - 1)`-edge-connected) requires total communication
at least `h ^ 2 / 2 = n ^ 2 / 8` bits (`Ω(n^2)`). Zero external ECC black-box axioms. -/
theorem thm_5_2_xconn_strong_promise_lb (h C : Nat) (hh : 16 ≤ h)
    (D : BlackboardProto 2 (fun _ => UndirGraph (2 * h)) Bool)
    (hcomp : ComputesPartial D.eval (xconnStrongPromiseFn h))
    (hC : D.IsTotCostBounded C) :
    h ^ 2 / 2 ≤ C := by
  classical
  obtain ⟨Code, hdist, hgv⟩ := gilbert_varshamov_code (h ^ 2) (h - 1) (by omega)
  have hball := gv_ball_le_two_pow_half_sq hh
  have hCode_ge : 2 ^ (h ^ 2 / 2) ≤ Code.card := by
    have h1 : 2 ^ (h ^ 2) ≤ Code.card * 2 ^ (h ^ 2 / 2) :=
      hgv.trans (Nat.mul_le_mul_left _ hball)
    have h2 : 2 ^ (h ^ 2 / 2) * 2 ^ (h ^ 2 / 2) ≤ 2 ^ (h ^ 2) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.le_of_mul_le_mul_right (h2.trans h1) (by positivity)
  let toMat : (Fin (h ^ 2) → Bool) → (Fin h × Fin h → Bool) := fun c p =>
    c (finCongr (pow_two h).symm (finProdFinEquiv p))
  let mkPair : (Fin (h ^ 2) → Bool) → (Fin 2 → UndirGraph (2 * h)) := fun c i =>
    if i.1 = 0 then xconnMkA (toMat c) else xconnMkB (toMat c)
  have hinj : Function.Injective mkPair := by
    intro c₁ c₂ hEq
    funext idx
    let p : Fin h × Fin h := finProdFinEquiv.symm (finCongr (pow_two h) idx)
    have hp : finCongr (pow_two h).symm (finProdFinEquiv p) = idx := by
      dsimp only [p]; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    have h0 := congrFun (congrFun (congrFun hEq 0) ⟨p.1.1, by omega⟩) ⟨h + p.2.1, by omega⟩
    have ha : p.1.1 < h := p.1.2; have hb : ¬ (h + p.2.1 < h) := by omega
    simp only [mkPair, Fin.val_zero, ↓reduceIte, xconnMkA, ha, hb, ↓reduceDIte, toMat] at h0
    have hsub : (⟨h + p.2.1 - h, by omega⟩ : Fin h) = p.2 := Fin.ext (by simp)
    have hpeq : (⟨p.1.1, ha⟩, ⟨h + p.2.1 - h, by omega⟩) = p := Prod.ext rfl hsub
    rw [hpeq, hp] at h0; exact h0
  let P : Finset (Fin 2 → UndirGraph (2 * h)) := Code.image mkPair
  have hPcard : P.card = Code.card := Finset.card_image_of_injective _ hinj
  have hkconn : ∀ c₁ ∈ Code, ∀ c₂ ∈ Code, c₁ ≠ c₂ →
      IsKEdgeConnected (h - 1) (xorGraph (xconnMkA (toMat c₁)) (xconnMkB (toMat c₂))) := by
    intro c₁ h₁ c₂ h₂ hne
    let G := xorGraph (xconnMkA (toMat c₁)) (xconnMkB (toMat c₂))
    have hsym : ∀ u v, G u v = G v u := fun u v => by
      dsimp only [G, xorGraph, xconnMkA, xconnMkB]
      by_cases hu : u.1 < h <;> by_cases hv : v.1 < h <;> simp [hu, hv, ne_comm]
    have hL : ∀ u v : Fin (2 * h), u.1 < h → v.1 < h → u ≠ v → G u v = true := fun u v hu hv hne' => by
      simp [G, xorGraph, xconnMkA, xconnMkB, hu, hv, hne']
    have hR : ∀ u v : Fin (2 * h), h ≤ u.1 → h ≤ v.1 → u ≠ v → G u v = true := fun u v hu hv hne' => by
      have hu' : ¬ (u.1 < h) := by omega
      have hv' : ¬ (v.1 < h) := by omega
      simp [G, xorGraph, xconnMkA, xconnMkB, hu', hv', hne']
    have hcross : h - 1 ≤ (Finset.univ.filter fun p : Fin h × Fin h =>
        G ⟨p.1.1, by omega⟩ ⟨h + p.2.1, by omega⟩ = true).card := by
      have hbij : (Finset.univ.filter fun p : Fin h × Fin h =>
            G ⟨p.1.1, by omega⟩ ⟨h + p.2.1, by omega⟩ = true).card = hammingDist c₁ c₂ := by
        unfold hammingDist
        refine Finset.card_bij (fun p _ => finCongr (pow_two h).symm (finProdFinEquiv p)) ?_ ?_ ?_
        · intro p hp
          have hG := (Finset.mem_filter.mp hp).2
          have ha : p.1.1 < h := p.1.2; have hb : ¬ (h + p.2.1 < h) := by omega
          simp only [G, xorGraph, xconnMkA, xconnMkB, ha, hb, ↓reduceDIte, toMat] at hG
          have hsub : (⟨h + p.2.1 - h, by omega⟩ : Fin h) = p.2 := Fin.ext (by simp)
          have hpeq : (⟨p.1.1, ha⟩, ⟨h + p.2.1 - h, by omega⟩) = p := Prod.ext rfl hsub
          rw [hpeq] at hG
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases h1' : c₁ (finCongr (pow_two h).symm (finProdFinEquiv p)) <;>
          cases h2' : c₂ (finCongr (pow_two h).symm (finProdFinEquiv p)) <;> simp_all
        · intro p₁ _ p₂ _ hEq
          exact finProdFinEquiv.injective ((finCongr (pow_two h).symm).injective hEq)
        · intro idx hidx
          let p : Fin h × Fin h := finProdFinEquiv.symm (finCongr (pow_two h) idx)
          have hp : finCongr (pow_two h).symm (finProdFinEquiv p) = idx := by
            dsimp only [p]; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
          have ha : p.1.1 < h := p.1.2; have hb : ¬ (h + p.2.1 < h) := by omega
          simp only [G, xorGraph, xconnMkA, xconnMkB, ha, hb, ↓reduceDIte, toMat]
          have hsub : (⟨h + p.2.1 - h, by omega⟩ : Fin h) = p.2 := Fin.ext (by simp)
          have hpeq : (⟨p.1.1, ha⟩, ⟨h + p.2.1 - h, by omega⟩) = p := Prod.ext rfl hsub
          rw [hpeq, hp]
          have hne_i := (Finset.mem_filter.mp hidx).2
          cases h1' : c₁ idx <;> cases h2' : c₂ idx <;> simp_all
      rw [hbij]; exact hdist c₁ h₁ c₂ h₂ hne
    exact clique_union_k_edge_connected (by omega) (by omega) le_rfl G hsym hL hR hcross
  have hwf : IsWeakFoolingSet (xconnStrongPromiseFn h) 1 P := by
    intro Q hQsub hQcard
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hQcard
    rcases Finset.mem_image.mp (hQsub hx) with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp (hQsub hy) with ⟨c₂, hc₂, rfl⟩
    have hcne : c₁ ≠ c₂ := fun h' => hxy (by rw [h'])
    let z : Fin 2 → UndirGraph (2 * h) := fun i =>
      if i.1 = 0 then xconnMkA (toMat c₁) else xconnMkB (toMat c₂)
    have hz_span : z ∈ spanRect (↑Q : Set (Fin 2 → UndirGraph (2 * h))) := by
      intro i; fin_cases i
      · exact ⟨mkPair c₁, hx, rfl⟩
      · exact ⟨mkPair c₂, hy, rfl⟩
    have hx_span : mkPair c₁ ∈ spanRect (↑Q : Set (Fin 2 → UndirGraph (2 * h))) :=
      fun _ => ⟨mkPair c₁, hx, rfl⟩
    have hzk : IsKEdgeConnected (h - 1) (xorGraph (z 0) (z 1)) := hkconn c₁ hc₁ c₂ hc₂ hcne
    have hz_conn : IsGraphConnected (xorGraph (z 0) (z 1)) := by
      have h0 := hzk ∅ (by simp; omega)
      have heq : removeEdges (xorGraph (z 0) (z 1)) ∅ = xorGraph (z 0) (z 1) := by
        funext u v; simp [removeEdges]
      rwa [heq] at h0
    refine ⟨mkPair c₁, hx_span, z, hz_span, false, true, ?_, ?_, by decide⟩
    · unfold xconnStrongPromiseFn; simp [mkPair, xconn_diag_disconn (by omega) (toMat c₁)]
    · unfold xconnStrongPromiseFn; simp [hz_conn, hzk]
  have hnat := (lem_2_2_weak_fooling_set_bound (xconnStrongPromiseFn h) 1 C P hwf D hcomp hC).1
  rw [hPcard, one_mul] at hnat
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hCode_ge.trans hnat)

end PNP.CK16StrongFoolingDiscreetCore
