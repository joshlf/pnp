/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Circuit Lower Bounds in Bounded Arithmetic: Core Combinatorics (Pich 2015)

This module supplies the combinatorial engine behind Ján Pich, *Circuit lower bounds in bounded
arithmetics*, Annals of Pure and Applied Logic 166(1):29–45, 2015 (`doi:10.1016/j.apal.2014.08.004`).
Pich's unprovability results have two parts. Herbrand/KPT witnessing turns a proof of a circuit lower
bound into a constant-round student. A Nisan–Wigderson argument then turns a student that breaks
the truth-table generator `NW_f` into a small formula that approximates `f`. Everything in
Sections 1–4 below is proved outright. Section 5 connects the engine to the existing `V⁰` and
`VNC¹` KPT extraction theorems.

1. **Formulas (Section 1).** De Morgan formulas `BFormula` with evaluation, size, and substitution.
   The size bound for substitution is `size_subst_le`. Shannon expansion yields junta formulas of
   size `≤ 7 * 2 ^ a` on `a` relevant variables (`size_juntaFormula_le`).
2. **Hybrids and Yao's predictor (Section 2).** The hybrid argument (`exists_hybrid_gap`) and the
   exact next-bit predictor identity (`yaoPred_mass`). Both are counted over finite sample spaces,
   so no measure theory is involved.
3. **Nisan–Wigderson reconstruction (Section 3).** For an `(n, m, a)` design `σ`
   (`NWDesign`) and `NW_{f, σ}` (`nwGen`), `nw_reconstruction_abs` proves the following. A formula
   distinguisher of size `s` with advantage `ε` yields a formula of size
   `≤ 7 * 2 ^ a * (s + 1) + 1` that agrees with `f` on a `1 / 2 + ε / n` fraction of inputs.
4. **Explicit designs (Section 4).** `polyDesign R d` takes the graphs of polynomials of degree
   below `d` over a finite integral domain `R`. It gives `|R| ^ d` blocks of size `|R|` in `R × R`,
   pairwise meeting in at most `d - 1` points.
5. **Witnessing predicates (Section 5).** `FormulaApproxAdvantage`/`FormulaHard` express
   average-case formula approximation. `V0AC0Witness`/`TNC1Witness` express KPT student
   witnessing of `∀ C ∃ x, C(x) ≠ f(x)`. Proofs in `V⁰` and `VNC¹` yield these witnesses
   (`v0_proof_gives_v0AC0Witness`, `vnc1_proof_gives_tnc1Witness`).

Scope: `TNC¹` itself is not formalized as a separate proof system. `TNC1Witness` names the
`NC¹`-student witnessing property that Pich uses for `TNC¹`. Here it is derived from the formalized
`VNC¹` KPT extraction.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichBoundedArithCircuitLBCore

open Finset
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: De Morgan formulas -/

/-- De Morgan formulas over `n` input variables: constants, variables, negation, binary conjunction,
and binary disjunction. Over a fixed number of inputs, polynomial-size formulas are the
non-uniform counterpart of `NC¹`. -/
inductive BFormula (n : Nat) : Type
  | const : Bool → BFormula n
  | var : Fin n → BFormula n
  | neg : BFormula n → BFormula n
  | conj : BFormula n → BFormula n → BFormula n
  | disj : BFormula n → BFormula n → BFormula n

namespace BFormula

variable {n m : Nat}

/-- Evaluate a formula on an assignment of the `n` input variables. -/
def eval : BFormula n → (Fin n → Bool) → Bool
  | const b, _ => b
  | var i, x => x i
  | neg F, x => !(F.eval x)
  | conj F G, x => F.eval x && G.eval x
  | disj F G, x => F.eval x || G.eval x

/-- Formula size, counting every leaf and every gate once. -/
def size : BFormula n → Nat
  | const _ => 1
  | var _ => 1
  | neg F => F.size + 1
  | conj F G => F.size + G.size + 1
  | disj F G => F.size + G.size + 1

/-- Substitute the formula `τ i` for every occurrence of variable `i`. -/
def subst : BFormula n → (Fin n → BFormula m) → BFormula m
  | const b, _ => const b
  | var i, τ => τ i
  | neg F, τ => neg (F.subst τ)
  | conj F G, τ => conj (F.subst τ) (G.subst τ)
  | disj F G, τ => disj (F.subst τ) (G.subst τ)

/-- The set of variables that occur in a formula. -/
def vars : BFormula n → Finset (Fin n)
  | const _ => ∅
  | var i => {i}
  | neg F => F.vars
  | conj F G => F.vars ∪ G.vars
  | disj F G => F.vars ∪ G.vars

/-- Every formula has size at least one (each leaf counts once). -/
theorem size_pos (F : BFormula n) : 1 ≤ F.size := by
  cases F <;> simp [size]

/-- Evaluating a substituted formula equals evaluating the original formula on the values of the
substituted subformulas. -/
theorem eval_subst (F : BFormula n) (τ : Fin n → BFormula m) (x : Fin m → Bool) :
    (F.subst τ).eval x = F.eval (fun i => (τ i).eval x) := by
  induction F with
  | const b => rfl
  | var i => rfl
  | neg F ih => simp [subst, eval, ih]
  | conj F G ihF ihG => simp [subst, eval, ihF, ihG]
  | disj F G ihF ihG => simp [subst, eval, ihF, ihG]

/-- If every substituted subformula has size at most `B ≥ 1`, then substitution multiplies the size by
at most `B`: each leaf becomes a formula of size `≤ B` and each internal node keeps its single
gate. -/
theorem size_subst_le (F : BFormula n) (τ : Fin n → BFormula m) (B : Nat) (hB : 1 ≤ B)
    (hτ : ∀ i, (τ i).size ≤ B) : (F.subst τ).size ≤ B * F.size := by
  induction F with
  | const b => simpa [subst, size] using hB
  | var i => simpa [subst, size] using hτ i
  | neg F ih => simp only [subst, size]; nlinarith
  | conj F G ihF ihG => simp only [subst, size]; nlinarith
  | disj F G ihF ihG => simp only [subst, size]; nlinarith

/-- A formula reads at most `size` distinct variables, since every variable occurrence is a leaf. -/
theorem card_vars_le (F : BFormula n) : F.vars.card ≤ F.size := by
  induction F with
  | const b => simp [vars, size]
  | var i => simp [vars, size]
  | neg F ih => simp only [vars, size]; omega
  | conj F G ihF ihG =>
      simp only [vars, size]
      have := Finset.card_union_le F.vars G.vars
      omega
  | disj F G ihF ihG =>
      simp only [vars, size]
      have := Finset.card_union_le F.vars G.vars
      omega

/-- The value of a formula depends only on the variables that occur in it. -/
theorem eval_congr_vars (F : BFormula n) (x y : Fin n → Bool)
    (h : ∀ i ∈ F.vars, x i = y i) : F.eval x = F.eval y := by
  induction F with
  | const b => rfl
  | var i => simpa [vars, eval] using h i (by simp [vars])
  | neg F ih => simp [eval, ih (fun i hi => h i (by simpa [vars] using hi))]
  | conj F G ihF ihG =>
      simp [eval, ihF (fun i hi => h i (by simp [vars, hi])),
        ihG (fun i hi => h i (by simp [vars, hi]))]
  | disj F G ihF ihG =>
      simp [eval, ihF (fun i hi => h i (by simp [vars, hi])),
        ihG (fun i hi => h i (by simp [vars, hi]))]

/-- Shannon expansion of `h` along the variable list `L`: branch on each listed variable in turn and,
at the leaves, hard-wire the value of `h` on the corresponding completion of `base`. -/
def shannon (h : (Fin m → Bool) → Bool) : (Fin m → Bool) → List (Fin m) → BFormula m
  | base, [] => const (h base)
  | base, k :: L =>
      disj (conj (var k) (shannon h (Function.update base k true) L))
        (conj (neg (var k)) (shannon h (Function.update base k false) L))

/-- Semantics of the Shannon expansion: the formula `shannon h base L` reads the coordinates listed in
`L` from its input and takes every other coordinate from `base`. -/
theorem eval_shannon (h : (Fin m → Bool) → Bool) (L : List (Fin m)) :
    ∀ (base x : Fin m → Bool),
      (shannon h base L).eval x = h (fun t => if t ∈ L then x t else base t) := by
  induction L with
  | nil => intro base x; simp [shannon, eval]
  | cons k L ih =>
      intro base x
      cases hxk : x k with
      | true =>
          simp only [shannon, eval, hxk, ih, Bool.true_and, Bool.not_true, Bool.false_and,
            Bool.or_false]
          congr 1; funext t
          by_cases htk : t = k
          · subst htk; simp [hxk]
          · by_cases htL : t ∈ L <;> simp [htk, htL]
      | false =>
          simp only [shannon, eval, hxk, ih, Bool.false_and, Bool.not_false, Bool.true_and,
            Bool.false_or]
          congr 1; funext t
          by_cases htk : t = k
          · subst htk; simp [hxk]
          · by_cases htL : t ∈ L <;> simp [htk, htL]

/-- Exact size of the Shannon expansion along a list of `r` variables: `7 * 2 ^ r - 6`. -/
theorem size_shannon (h : (Fin m → Bool) → Bool) (L : List (Fin m)) :
    ∀ base : Fin m → Bool, (shannon h base L).size + 6 = 7 * 2 ^ L.length := by
  induction L with
  | nil => intro base; simp [shannon, size]
  | cons k L ih =>
      intro base
      have h1 := ih (Function.update base k true)
      have h2 := ih (Function.update base k false)
      simp only [shannon, size, List.length_cons, pow_succ]
      omega

/-- A Boolean function depends only on the coordinates in `J`. -/
def DependsOnly (h : (Fin m → Bool) → Bool) (J : Finset (Fin m)) : Prop :=
  ∀ x y : Fin m → Bool, (∀ t ∈ J, x t = y t) → h x = h y

/-- The formula obtained by Shannon expansion of `h` along the coordinates of `J`. It computes `h`
exactly when `h` depends only on `J` (`eval_juntaFormula`). -/
noncomputable def juntaFormula (h : (Fin m → Bool) → Bool) (J : Finset (Fin m)) : BFormula m :=
  shannon h (fun _ => false) J.toList

/-- The junta formula computes `h` exactly whenever `h` depends only on the coordinates in `J`. -/
theorem eval_juntaFormula (h : (Fin m → Bool) → Bool) (J : Finset (Fin m))
    (hJ : DependsOnly h J) (x : Fin m → Bool) : (juntaFormula h J).eval x = h x := by
  rw [juntaFormula, eval_shannon]
  exact hJ _ _ (fun t ht => by simp [Finset.mem_toList, ht])

/-- The junta formula on a coordinate set of size at most `a` has size at most `7 * 2 ^ a`. -/
theorem size_juntaFormula_le (h : (Fin m → Bool) → Bool) (J : Finset (Fin m)) (a : Nat)
    (ha : J.card ≤ a) : (juntaFormula h J).size ≤ 7 * 2 ^ a := by
  have h1 := size_shannon h J.toList (fun _ => false)
  rw [Finset.length_toList] at h1
  have h2 : 2 ^ J.card ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  rw [juntaFormula]; omega

end BFormula

/-! ## Section 2: Hybrids and next-bit predictors -/

/-- Real-valued indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The indicator of a Boolean is nonnegative. -/
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : Nat}

/-- The `i`-th hybrid string: the first `i` positions are generator bits `G z`, the rest are taken
from the uniform string `u`. -/
def hyb (G : (Λ → Bool) → (Fin n → Bool)) (i : Nat) (z : Λ → Bool) (u : Fin n → Bool) :
    Fin n → Bool :=
  fun j => if j.val < i then G z j else u j

/-- The number of pairs `(z, u)` on which `D` accepts the `i`-th hybrid. Masses are unnormalized sums
of indicators, so the combinatorial identities below hold exactly. -/
noncomputable def hybMass (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool))
    (i : Nat) : ℝ :=
  ∑ ω : (Λ → Bool) × (Fin n → Bool), ind (D (hyb G i ω.1 ω.2))

/-- The number of seeds `z` for which `D` accepts `G z`. -/
noncomputable def genMass (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) : ℝ :=
  ∑ z : Λ → Bool, ind (D (G z))

/-- The number of strings `u` that `D` accepts. -/
noncomputable def unifMass (D : (Fin n → Bool) → Bool) : ℝ :=
  ∑ u : Fin n → Bool, ind (D u)

/-- The number of seeds, `2 ^ |Λ|`, as a real number. -/
noncomputable def seedCard (Λ : Type) [Fintype Λ] [DecidableEq Λ] : ℝ := (Fintype.card (Λ → Bool) : ℝ)

/-- There is at least one seed. -/
theorem seedCard_pos : 0 < seedCard Λ := by
  unfold seedCard; exact_mod_cast Fintype.card_pos

/-- There are `2 ^ n` Boolean strings of length `n`. -/
theorem card_strings (n : Nat) : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
  simp

/-- The last hybrid uses generator bits in every position, so its mass is `2 ^ n` copies of the
generator mass (the unused uniform string contributes the factor `2 ^ n`). -/
theorem hybMass_top (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) :
    hybMass D G n = 2 ^ n * genMass D G := by
  have hh : ∀ z u, hyb G n z u = G z := fun z u => by
    funext j; simp [hyb, j.isLt]
  simp only [hybMass, genMass, hh, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_strings, Finset.mul_sum]

/-- The first hybrid uses uniform bits in every position, so its mass is one copy of the uniform mass
per seed. -/
theorem hybMass_zero (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) :
    hybMass D G 0 = seedCard Λ * unifMass D := by
  have hh : ∀ z u, hyb G 0 z u = u := fun z u => by
    funext j; simp [hyb]
  simp only [hybMass, unifMass, hh, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, seedCard]

/-- **The hybrid argument.** Some adjacent pair of hybrids accounts for at least a `1 / n` share of
the total gap between the generator and the uniform distribution. -/
theorem exists_hybrid_gap (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool))
    (hn : 0 < n) :
    ∃ i : Fin n, (hybMass D G n - hybMass D G 0) / n ≤
      hybMass D G (i.val + 1) - hybMass D G i.val := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have htel : ∑ i ∈ Finset.range n, (hybMass D G (i + 1) - hybMass D G i) =
      hybMass D G n - hybMass D G 0 := Finset.sum_range_sub (hybMass D G) n
  have hlt : ∑ i ∈ Finset.range n, (hybMass D G (i + 1) - hybMass D G i) <
      ∑ _i ∈ Finset.range n, (hybMass D G n - hybMass D G 0) / n := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.2 hn⟩
    · intro i hi
      exact hcon ⟨i, Finset.mem_range.1 hi⟩
  rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn'] at hlt
  exact lt_irrefl _ hlt

/-- The function that negates coordinate `i` of a Boolean string. -/
def flipFun (i : Fin n) (u : Fin n → Bool) : Fin n → Bool := Function.update u i (!u i)

/-- Flipping the same coordinate twice is the identity. -/
theorem flipFun_involutive (i : Fin n) : Function.Involutive (flipFun i) := fun u => by
  simp [flipFun, Function.update_idem]

/-- Negating coordinate `i`, packaged as an involutive permutation of the strings. -/
def flipAt (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (flipFun i) (flipFun_involutive i)

/-- `flipAt i` negates coordinate `i`. -/
theorem flipAt_apply_self (i : Fin n) (u : Fin n → Bool) : flipAt i u i = !u i := by
  show flipFun i u i = !u i
  simp [flipFun]

/-- `flipAt i` leaves every coordinate other than `i` unchanged. -/
theorem flipAt_apply_ne (i j : Fin n) (h : j ≠ i) (u : Fin n → Bool) : flipAt i u j = u j := by
  show flipFun i u j = u j
  simp [flipFun, Function.update_of_ne h]

/-- Yao's next-bit predictor for position `i`: run `D` on the `i`-th hybrid, whose bit `i` is the
random guess `u i`; keep the guess if `D` accepts and flip it otherwise. -/
def yaoPred (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) (i : Fin n)
    (z : Λ → Bool) (u : Fin n → Bool) : Bool :=
  if D (hyb G i.val z u) then u i else !(u i)

private theorem yao_pointwise (A B b g : Bool) (hAB : b = g → B = A) :
    ind ((if B then b else !b) == g) =
      ind (A && (b == g)) + ind (!(b == g)) - ind (B && !(b == g)) := by
  cases A <;> cases B <;> cases b <;> cases g <;> simp_all [ind]

private theorem split_ind (A e : Bool) : ind A = ind (A && e) + ind (A && !e) := by
  cases A <;> cases e <;> simp [ind]

private theorem ind_add_not (e : Bool) : ind e + ind (!e) = 1 := by
  cases e <;> simp [ind]

/-- Hybrid `i + 1` never reads uniform coordinate `i`, so flipping that coordinate does not change it. -/
theorem hyb_succ_flip (G : (Λ → Bool) → (Fin n → Bool)) (i : Fin n) (z : Λ → Bool)
    (u : Fin n → Bool) : hyb G (i.val + 1) z (flipAt i u) = hyb G (i.val + 1) z u := by
  funext j
  by_cases hj : j.val < i.val + 1
  · simp [hyb, hj]
  · have hne : j ≠ i := fun h => hj (by rw [h]; omega)
    simp [hyb, hj, flipAt_apply_ne i j hne]

/-- If the uniform bit in position `i` happens to equal the generator bit there, hybrids `i` and `i +
1` coincide. -/
theorem hyb_eq_succ (G : (Λ → Bool) → (Fin n → Bool)) (i : Fin n) (z : Λ → Bool)
    (u : Fin n → Bool) (h : u i = G z i) : hyb G i.val z u = hyb G (i.val + 1) z u := by
  funext j
  by_cases hj : j.val < i.val
  · simp [hyb, hj, show j.val < i.val + 1 by omega]
  · by_cases hji : j = i
    · subst hji; simp [hyb, h]
    · have : ¬ j.val < i.val + 1 := fun h' => hji (Fin.ext (by omega))
      simp [hyb, hj, this]

/-- **Yao's next-bit predictor identity.** Over all pairs `(z, u)`, the predictor's number of correct
guesses for bit `i` is half the total plus the gap between hybrids `i + 1` and `i`. The proof
pairs `(z, u)` with `(z, flipAt i u)`; this flip fixes hybrid `i + 1` and swaps correct and
incorrect guesses. -/
theorem yaoPred_mass (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) (i : Fin n) :
    2 * ∑ ω : (Λ → Bool) × (Fin n → Bool), ind (yaoPred D G i ω.1 ω.2 == G ω.1 i) =
      seedCard Λ * 2 ^ n + 2 * (hybMass D G (i.val + 1) - hybMass D G i.val) := by
  set A : (Λ → Bool) × (Fin n → Bool) → Bool := fun ω => D (hyb G (i.val + 1) ω.1 ω.2)
  set B : (Λ → Bool) × (Fin n → Bool) → Bool := fun ω => D (hyb G i.val ω.1 ω.2)
  set e : (Λ → Bool) × (Fin n → Bool) → Bool := fun ω => ω.2 i == G ω.1 i
  let φ : (Λ → Bool) × (Fin n → Bool) ≃ (Λ → Bool) × (Fin n → Bool) :=
    Equiv.prodCongr (Equiv.refl _) (flipAt i)
  have hAφ : ∀ ω, A (φ ω) = A ω := fun ω => by
    simp only [A, φ, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, id_eq, Prod.map_snd]
    rw [hyb_succ_flip]
  have heφ : ∀ ω, e (φ ω) = !(e ω) := fun ω => by
    simp only [e, φ, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, id_eq, Prod.map_snd,
      flipAt_apply_self]
    cases ω.2 i <;> cases G ω.1 i <;> rfl
  have hpt : ∀ ω, ind (yaoPred D G i ω.1 ω.2 == G ω.1 i) =
      ind (A ω && e ω) + ind (!(e ω)) - ind (B ω && !(e ω)) := fun ω =>
    yao_pointwise (A ω) (B ω) (ω.2 i) (G ω.1 i) (fun h => by
      simp only [A, B]; rw [hyb_eq_succ G i ω.1 ω.2 h])
  have hB : ∀ ω, ind (B ω) = ind (A ω && e ω) + ind (B ω && !(e ω)) := fun ω => by
    have := split_ind (B ω) (e ω)
    rcases Bool.eq_false_or_eq_true (e ω) with he | he
    · have hBA : B ω = A ω := by
        simp only [A, B]; rw [hyb_eq_succ G i ω.1 ω.2 (by simpa [e] using he)]
      rw [this, hBA]
    · rw [this, he]; simp
  have hsymA : ∑ ω, ind (A ω && e ω) = ∑ ω, ind (A ω && !(e ω)) := by
    rw [← Equiv.sum_comp φ (fun ω => ind (A ω && e ω))]
    simp only [hAφ, heφ]
  have hsyme : ∑ ω, ind (e ω) = ∑ ω, ind (!(e ω)) := by
    rw [← Equiv.sum_comp φ (fun ω => ind (e ω))]
    simp only [heφ]
  have hcard : ∑ _ω : (Λ → Bool) × (Fin n → Bool), (1 : ℝ) = seedCard Λ * 2 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
      Nat.cast_mul, card_strings]; rfl
  have htot : ∑ ω, ind (e ω) + ∑ ω, ind (!(e ω)) = seedCard Λ * 2 ^ n := by
    rw [← Finset.sum_add_distrib, ← hcard]
    exact Finset.sum_congr rfl (fun ω _ => ind_add_not (e ω))
  have hAm : hybMass D G (i.val + 1) = ∑ ω, ind (A ω && e ω) + ∑ ω, ind (A ω && !(e ω)) := by
    rw [hybMass, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => split_ind (A ω) (e ω))
  have hBm : hybMass D G i.val = ∑ ω, ind (A ω && e ω) + ∑ ω, ind (B ω && !(e ω)) := by
    rw [hybMass, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => hB ω)
  rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-! ## Section 3: Nisan–Wigderson designs, the generator, and reconstruction -/

/-- An `(n, m, a)` combinatorial design on the point set `Λ`: `n` blocks, each given by an injective
embedding `sets i : Fin m → Λ` (so each block has exactly `m` points), such that two distinct
blocks share at most `a` points. -/
structure NWDesign (Λ : Type) [Fintype Λ] [DecidableEq Λ] (n m a : Nat) where
  sets : Fin n → Fin m → Λ
  inj : ∀ i, Function.Injective (sets i)
  inter : ∀ i j, i ≠ j →
    (Finset.univ.image (sets i) ∩ Finset.univ.image (sets j)).card ≤ a

variable {m a : Nat}

/-- The Nisan–Wigderson generator `NW_{f, σ}`: output bit `j` is `f` applied to the seed restricted to
block `j`. -/
def nwGen (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (z : Λ → Bool) : Fin n → Bool :=
  fun j => f (fun k => z (σ.sets j k))

/-- Overwrite block `i` of the background seed `w` with the block input `x`. -/
noncomputable def merge (σ : NWDesign Λ n m a) (i : Fin n) (w : Λ → Bool) (x : Fin m → Bool) :
    Λ → Bool :=
  fun t => if h : ∃ k, σ.sets i k = t then x h.choose else w t

/-- On block `i`, the merged seed reads the block input `x`. -/
theorem merge_apply_sets (σ : NWDesign Λ n m a) (i : Fin n) (w : Λ → Bool) (x : Fin m → Bool)
    (k : Fin m) : merge σ i w x (σ.sets i k) = x k := by
  have h : ∃ k', σ.sets i k' = σ.sets i k := ⟨k, rfl⟩
  unfold merge
  split_ifs
  rw [σ.inj i h.choose_spec]

/-- Outside block `i`, the merged seed reads the background seed `w`. -/
theorem merge_apply_of_not (σ : NWDesign Λ n m a) (i : Fin n) (w : Λ → Bool) (x : Fin m → Bool)
    (t : Λ) (h : ¬ ∃ k, σ.sets i k = t) : merge σ i w x t = w t := by
  unfold merge
  split_ifs
  rfl

/-- Restricting a merged seed to block `i` recovers the block input. -/
theorem merge_restrict (σ : NWDesign Λ n m a) (i : Fin n) (w : Λ → Bool) (x : Fin m → Bool) :
    (fun k => merge σ i w x (σ.sets i k)) = x := by
  funext k; exact merge_apply_sets σ i w x k

/-- Re-merging a merged seed with the original block contents of `w` recovers `w`; this is the inverse
direction of `mergeEquiv`. -/
theorem merge_merge (σ : NWDesign Λ n m a) (i : Fin n) (w : Λ → Bool) (x : Fin m → Bool) :
    merge σ i (merge σ i w x) (fun k => w (σ.sets i k)) = w := by
  funext t
  by_cases h : ∃ k, σ.sets i k = t
  · obtain ⟨k, rfl⟩ := h
    rw [merge_apply_sets]
  · rw [merge_apply_of_not σ i _ _ t h, merge_apply_of_not σ i _ _ t h]

/-- Pairs `(block input, background seed)` are in bijection with pairs `(seed, block contents of the
background seed)`. -/
noncomputable def mergeEquiv (σ : NWDesign Λ n m a) (i : Fin n) :
    (Fin m → Bool) × (Λ → Bool) ≃ (Λ → Bool) × (Fin m → Bool) where
  toFun p := (merge σ i p.2 p.1, fun k => p.2 (σ.sets i k))
  invFun q := (fun k => q.1 (σ.sets i k), merge σ i q.1 q.2)
  left_inv p := by
    obtain ⟨x, w⟩ := p
    simp only [merge_restrict, merge_merge]
  right_inv q := by
    obtain ⟨z, v⟩ := q
    simp only [merge_restrict, merge_merge]

/-- Summing a seed function over all pairs `(block input, background seed)` counts every seed exactly
`2 ^ m` times. -/
theorem sum_merge (σ : NWDesign Λ n m a) (i : Fin n) (g : (Λ → Bool) → ℝ) :
    ∑ p : (Fin m → Bool) × (Λ → Bool), g (merge σ i p.2 p.1) = 2 ^ m * ∑ z, g z := by
  have h := Equiv.sum_comp (mergeEquiv σ i) (fun q => g q.1)
  simp only [mergeEquiv, Equiv.coe_fn_mk] at h
  rw [h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_strings, Finset.mul_sum]

/-- The coordinates `k'` of block `i` whose point `sets i k'` also lies in block `j`. -/
noncomputable def sharedCoords (σ : NWDesign Λ n m a) (i j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun k' => ∃ k, σ.sets j k = σ.sets i k')

/-- For distinct blocks, at most `a` coordinates of block `i` are shared with block `j`; this is where
the design's intersection bound enters the reconstruction. -/
theorem card_sharedCoords_le (σ : NWDesign Λ n m a) (i j : Fin n) (hij : j ≠ i) :
    (sharedCoords σ i j).card ≤ a := by
  have hsub : (sharedCoords σ i j).image (σ.sets i) ⊆
      Finset.univ.image (σ.sets i) ∩ Finset.univ.image (σ.sets j) := by
    intro t ht
    simp only [Finset.mem_image, sharedCoords, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht
    obtain ⟨k', ⟨k, hk⟩, rfl⟩ := ht
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨k', rfl⟩, ⟨k, hk⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (σ.inj i)] at h1
  exact h1.trans (σ.inter i j (Ne.symm hij))

/-- Generator bit `j` as a function of the block-`i` input `x`, with the rest of the seed fixed to
`w`. -/
noncomputable def blockFn (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (i j : Fin n)
    (w : Λ → Bool) (x : Fin m → Bool) : Bool :=
  f (fun k => merge σ i w x (σ.sets j k))

/-- Once the background seed is fixed, generator bit `j` depends on the block-`i` input only through
the coordinates shared with block `j`. -/
theorem blockFn_dependsOnly (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (i j : Fin n)
    (w : Λ → Bool) : BFormula.DependsOnly (blockFn f σ i j w) (sharedCoords σ i j) := by
  intro x y hxy
  unfold blockFn
  congr 1
  funext k
  by_cases h : ∃ k', σ.sets i k' = σ.sets j k
  · unfold merge
    split_ifs
    apply hxy
    simp only [sharedCoords, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, h.choose_spec.symm⟩
  · rw [merge_apply_of_not σ i _ _ _ h, merge_apply_of_not σ i _ _ _ h]

/-- The substitution used by the reconstruction. A position `j < i` gets the junta formula for
generator bit `j`; a position `j ≥ i` gets the constant `u j`. -/
noncomputable def reconSubst (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (i : Fin n)
    (w : Λ → Bool) (u : Fin n → Bool) (j : Fin n) : BFormula m :=
  if j.val < i.val then BFormula.juntaFormula (blockFn f σ i j w) (sharedCoords σ i j)
  else BFormula.const (u j)

/-- The reconstructed predictor for `f`: substitute into `D` and negate when the guess bit `u i` is
`false`. It computes Yao's predictor on the merged seed. -/
noncomputable def reconFormula (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (D : BFormula n) (i : Fin n) (w : Λ → Bool) (u : Fin n → Bool) : BFormula m :=
  if u i then D.subst (reconSubst f σ i w u) else BFormula.neg (D.subst (reconSubst f σ i w u))

/-- The reconstructed predictor has size at most `7 * 2 ^ a * size(D) + 1`: every leaf of `D` becomes
a junta formula on at most `a` variables or a constant, and one optional negation is added on top. -/
theorem reconFormula_size_le (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (D : BFormula n) (i : Fin n) (w : Λ → Bool) (u : Fin n → Bool) :
    (reconFormula f σ D i w u).size ≤ 7 * 2 ^ a * D.size + 1 := by
  have hB : 1 ≤ 7 * 2 ^ a := by have := Nat.one_le_two_pow (n := a); omega
  have hτ : ∀ j, (reconSubst f σ i w u j).size ≤ 7 * 2 ^ a := by
    intro j
    unfold reconSubst
    split_ifs with hj
    · exact BFormula.size_juntaFormula_le _ _ a
        (card_sharedCoords_le σ i j (fun h => by rw [h] at hj; omega))
    · simpa [BFormula.size] using hB
  have hs := BFormula.size_subst_le D (reconSubst f σ i w u) _ hB hτ
  unfold reconFormula
  split_ifs
  · omega
  · simp only [BFormula.size]; omega

/-- The reconstructed formula computes Yao's next-bit predictor on the merged seed. -/
theorem reconFormula_eval (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (D : BFormula n) (i : Fin n) (w : Λ → Bool) (u : Fin n → Bool) (x : Fin m → Bool) :
    (reconFormula f σ D i w u).eval x =
      yaoPred D.eval (nwGen f σ) i (merge σ i w x) u := by
  have hsub : (fun j => (reconSubst f σ i w u j).eval x) = hyb (nwGen f σ) i.val (merge σ i w x) u := by
    funext j
    unfold reconSubst hyb
    split_ifs with hj
    · rw [BFormula.eval_juntaFormula _ _ (blockFn_dependsOnly f σ i j w)]
      rfl
    · rfl
  unfold reconFormula yaoPred
  cases hu : u i <;>
    simp [BFormula.eval, BFormula.eval_subst, hsub]

/-- Generator bit `i` of the merged seed is `f` applied to the block input. -/
theorem nwGen_merge_self (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (i : Fin n)
    (w : Λ → Bool) (x : Fin m → Bool) : nwGen f σ (merge σ i w x) i = f x := by
  simp only [nwGen, merge_restrict]

/-- The distinguishing advantage `Pr_z[D(G z)] - Pr_u[D(u)]`. -/
noncomputable def adv (D : (Fin n → Bool) → Bool) (G : (Λ → Bool) → (Fin n → Bool)) : ℝ :=
  genMass D G / seedCard Λ - unifMass D / 2 ^ n

/-- The number of inputs on which the formula `F` agrees with `f`. -/
noncomputable def agreeMass (F : BFormula m) (f : (Fin m → Bool) → Bool) : ℝ :=
  ∑ x, ind (F.eval x == f x)

/-- **Nisan–Wigderson reconstruction (one-sided).** Let `D` be a formula on `n ≥ 1` variables whose
advantage in distinguishing `NW_{f, σ}` from uniform is at least `ε`. Then some formula of size at
most `7 * 2 ^ a * size(D) + 1` agrees with `f` on at least a `1 / 2 + ε / n` fraction of inputs.
The proof composes three steps. The hybrid argument (`exists_hybrid_gap`) finds a position `i`
with gap at least `ε / n`. Yao's identity (`yaoPred_mass`) turns that gap into a next-bit
predictor. Averaging over the background seed and the uniform bits fixes them; the earlier
generator bits then become `a`-juntas of the block input (`reconFormula`). -/
theorem nw_reconstruction (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (D : BFormula n)
    (hn : 0 < n) (ε : ℝ) (hε : ε ≤ adv D.eval (nwGen f σ)) :
    ∃ F : BFormula m, F.size ≤ 7 * 2 ^ a * D.size + 1 ∧
      (1 / 2 + ε / n) * 2 ^ m ≤ agreeMass F f := by
  set G := nwGen f σ
  have hS := seedCard_pos (Λ := Λ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hgap : seedCard Λ * 2 ^ n * ε ≤ hybMass D.eval G n - hybMass D.eval G 0 := by
    rw [hybMass_top, hybMass_zero]
    have : seedCard Λ * 2 ^ n * adv D.eval G = 2 ^ n * genMass D.eval G -
        seedCard Λ * unifMass D.eval := by
      unfold adv; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  obtain ⟨i, hi⟩ := exists_hybrid_gap D.eval G hn
  have hdiff : seedCard Λ * 2 ^ n * ε / n ≤
      hybMass D.eval G (i.val + 1) - hybMass D.eval G i.val :=
    le_trans (div_le_div_of_nonneg_right hgap hn'.le) hi
  have hyao := yaoPred_mass D.eval G i
  set c : (Λ → Bool) × (Fin n → Bool) → ℝ := fun ω => ind (yaoPred D.eval G i ω.1 ω.2 == G ω.1 i)
  have hcorr : seedCard Λ * 2 ^ n * (1 / 2 + ε / n) ≤ ∑ ω, c ω := by
    have : seedCard Λ * 2 ^ n * (1 / 2 + ε / n) =
        (seedCard Λ * 2 ^ n + 2 * (seedCard Λ * 2 ^ n * ε / n)) / 2 := by ring
    rw [this]; linarith
  set T : (Λ → Bool) × (Fin n → Bool) → ℝ := fun p =>
    ∑ x, c (merge σ i p.1 x, p.2)
  have hT : ∑ p, T p = 2 ^ m * ∑ ω, c ω := by
    have h1 : ∑ p, T p = ∑ u : Fin n → Bool, ∑ w : Λ → Bool, ∑ x, c (merge σ i w x, u) := by
      simp only [T]; rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    have h2 : ∑ ω, c ω = ∑ u : Fin n → Bool, ∑ z : Λ → Bool, c (z, u) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← sum_merge σ i (fun z => c (z, u)), Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hcard : ∑ _p : (Λ → Bool) × (Fin n → Bool), (2 ^ m * (1 / 2 + ε / n) : ℝ) =
      seedCard Λ * 2 ^ n * (2 ^ m * (1 / 2 + ε / n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      card_strings]; rfl
  obtain ⟨⟨w, u⟩, hwu⟩ : ∃ p, 2 ^ m * (1 / 2 + ε / n) ≤ T p := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hlt : ∑ p, T p < ∑ _p : (Λ → Bool) × (Fin n → Bool), (2 ^ m * (1 / 2 + ε / n) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hcon p)
    rw [hT, hcard] at hlt
    nlinarith
  refine ⟨reconFormula f σ D i w u, reconFormula_size_le f σ D i w u, ?_⟩
  have hagree : agreeMass (reconFormula f σ D i w u) f = T (w, u) := by
    unfold agreeMass
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [c, reconFormula_eval, G, nwGen_merge_self]
  rw [hagree]; linarith

/-- Negating the distinguisher complements its generator mass. -/
theorem genMass_neg (D : BFormula n) (G : (Λ → Bool) → (Fin n → Bool)) :
    genMass (BFormula.neg D).eval G = seedCard Λ - genMass D.eval G := by
  have h : ∀ z, ind ((BFormula.neg D).eval (G z)) = 1 - ind (D.eval (G z)) := fun z => by
    simp only [BFormula.eval]; cases D.eval (G z) <;> simp [ind]
  simp only [genMass, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, seedCard]

/-- Negating the distinguisher complements its uniform mass. -/
theorem unifMass_neg (D : BFormula n) :
    unifMass (BFormula.neg D).eval = 2 ^ n - unifMass D.eval := by
  have h : ∀ u, ind ((BFormula.neg D).eval u) = 1 - ind (D.eval u) := fun u => by
    simp only [BFormula.eval]; cases D.eval u <;> simp [ind]
  simp only [unifMass, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_strings]

/-- Negating the distinguisher negates its advantage. -/
theorem adv_neg (D : BFormula n) (G : (Λ → Bool) → (Fin n → Bool)) :
    adv (BFormula.neg D).eval G = - adv D.eval G := by
  have hS := seedCard_pos (Λ := Λ)
  unfold adv
  rw [genMass_neg, unifMass_neg]
  field_simp
  ring

/-- **Nisan–Wigderson reconstruction (two-sided).** If the absolute advantage of `D` is at least `ε`,
then the conclusion of `nw_reconstruction` holds with size bound `7 * 2 ^ a * (size(D) + 1) + 1`.
A negative advantage is handled by applying the one-sided theorem to `¬D`, which costs one extra
gate. -/
theorem nw_reconstruction_abs (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (D : BFormula n) (hn : 0 < n) (ε : ℝ) (hε : ε ≤ |adv D.eval (nwGen f σ)|) :
    ∃ F : BFormula m, F.size ≤ 7 * 2 ^ a * (D.size + 1) + 1 ∧
      (1 / 2 + ε / n) * 2 ^ m ≤ agreeMass F f := by
  rcases le_or_gt 0 (adv D.eval (nwGen f σ)) with h | h
  · rw [abs_of_nonneg h] at hε
    obtain ⟨F, hF, hagree⟩ := nw_reconstruction f σ D hn ε hε
    have hmul := Nat.mul_le_mul_left (7 * 2 ^ a) (Nat.le_add_right D.size 1)
    exact ⟨F, hF.trans (by omega), hagree⟩
  · rw [abs_of_neg h, ← adv_neg] at hε
    obtain ⟨F, hF, hagree⟩ := nw_reconstruction f σ (BFormula.neg D) hn ε hε
    exact ⟨F, by simpa [BFormula.size] using hF, hagree⟩

/-! ## Section 4: Explicit polynomial designs -/

section PolyDesign

open Polynomial

variable (R : Type) [CommRing R] [IsDomain R] [Fintype R] [DecidableEq R]

/-- The polynomial `∑ j < d, c j * X ^ j` with coefficient vector `c`. -/
noncomputable def polyOf {d : Nat} (c : Fin d → R) : R[X] := ∑ j : Fin d, C (c j) * X ^ (j : ℕ)

variable {R}

/-- The coefficients of `polyOf c` below degree `d` are the entries of `c`. -/
theorem polyOf_coeff {d : Nat} (c : Fin d → R) (i : Fin d) : (polyOf R c).coeff i = c i := by
  simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have : ∀ j : Fin d, (if (i : ℕ) = (j : ℕ) then c j else 0) = if i = j then c j else 0 :=
    fun j => by simp [Fin.val_inj]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Distinct coefficient vectors give distinct polynomials. -/
theorem polyOf_injective {d : Nat} : Function.Injective (polyOf R (d := d)) := by
  intro c c' h
  funext i
  rw [← polyOf_coeff c i, ← polyOf_coeff c' i, h]

/-- `polyOf c` has degree below `d`. -/
theorem polyOf_mem_degreeLT {d : Nat} (c : Fin d → R) : polyOf R c ∈ degreeLT R d := by
  unfold polyOf
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [mem_degreeLT]
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast j.isLt)

/-- Two distinct polynomials of degree below `d` agree on fewer than `d` points, because their nonzero
difference has fewer than `d` roots in the integral domain `R`. -/
theorem card_roots_polyOf_sub_lt {d : Nat} (c c' : Fin d → R) (h : c ≠ c') :
    (polyOf R c - polyOf R c').roots.toFinset.card < d := by
  have hne : polyOf R c - polyOf R c' ≠ 0 := sub_ne_zero.2 (fun h' => h (polyOf_injective h'))
  have hdeg : (polyOf R c - polyOf R c').degree < d :=
    mem_degreeLT.1 (Submodule.sub_mem _ (polyOf_mem_degreeLT c) (polyOf_mem_degreeLT c'))
  have hnat := (natDegree_lt_iff_degree_lt hne).2 hdeg
  exact lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_roots' _)) hnat

variable (R)

/-- The explicit polynomial design over a finite integral domain `R`. Blocks are indexed by
polynomials `q` of degree below `d`; the block of `q` is the graph `{(r, q r) : r ∈ R}`, which has
`|R|` points in `R × R`. Two distinct graphs meet in at most `d - 1` points. -/
noncomputable def polyDesign (d : Nat) :
    NWDesign (R × R) (Fintype.card (Fin d → R)) (Fintype.card R) (d - 1) where
  sets j k := ((Fintype.equivFin R).symm k,
    (polyOf R ((Fintype.equivFin (Fin d → R)).symm j)).eval ((Fintype.equivFin R).symm k))
  inj j k k' h := by
    have := congrArg Prod.fst h
    simpa using this
  inter j j' hjj' := by
    set c := (Fintype.equivFin (Fin d → R)).symm j
    set c' := (Fintype.equivFin (Fin d → R)).symm j'
    have hcc : c ≠ c' := fun h => hjj' (by simpa [c, c'] using congrArg (Fintype.equivFin _) h)
    have hsub : Finset.univ.image (fun k => ((Fintype.equivFin R).symm k,
          (polyOf R c).eval ((Fintype.equivFin R).symm k))) ∩
        Finset.univ.image (fun k => ((Fintype.equivFin R).symm k,
          (polyOf R c').eval ((Fintype.equivFin R).symm k))) ⊆
        (polyOf R c - polyOf R c').roots.toFinset.image (fun r => (r, (polyOf R c).eval r)) := by
      intro t ht
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨⟨k, rfl⟩, ⟨k', hk'⟩⟩ := ht
      have h1 := congrArg Prod.fst hk'
      have h2 := congrArg Prod.snd hk'
      simp only at h1 h2
      rw [h1] at h2
      have hne : polyOf R c - polyOf R c' ≠ 0 :=
        sub_ne_zero.2 (fun h' => hcc (polyOf_injective h'))
      simp only [Finset.mem_image, Multiset.mem_toFinset]
      refine ⟨(Fintype.equivFin R).symm k, ?_, rfl⟩
      rw [mem_roots hne, IsRoot.def, eval_sub, h2, sub_self]
    have hlt := card_roots_polyOf_sub_lt c c' hcc
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega

/-- The polynomial design over `R` with degree bound `d` has `|R| ^ d` blocks. -/
theorem card_polyDesign_outputs (d : Nat) :
    Fintype.card (Fin d → R) = Fintype.card R ^ d := by
  simp

end PolyDesign

/-! ## Section 5: Formula approximation and KPT witnessing predicates -/

/-- Some formula of size at most `S` agrees with `f` on at least a `1 / 2 + ε` fraction of inputs. -/
def FormulaApproxAdvantage (f : (Fin m → Bool) → Bool) (S : Nat) (ε : ℝ) : Prop :=
  ∃ F : BFormula m, F.size ≤ S ∧ (1 / 2 + ε) * 2 ^ m ≤ agreeMass F f

/-- Average-case hardness of `f`: no formula of size at most `S` reaches agreement `1 / 2 + ε`. -/
def FormulaHard (f : (Fin m → Bool) → Bool) (S : Nat) (ε : ℝ) : Prop :=
  ¬ FormulaApproxAdvantage f S ε

/-- The reconstruction size bound for a distinguisher of size `s` over an `a`-intersecting design: the
`+ 1` inside the product covers a possible negation of the distinguisher. -/
def reconSize (a s : Nat) : Nat := 7 * 2 ^ a * (s + 1) + 1

/-- Restatement of `nw_reconstruction_abs` in terms of `FormulaApproxAdvantage`. -/
theorem nw_breaks_give_approx (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (D : BFormula n) (hn : 0 < n) (ε : ℝ) (hε : ε ≤ |adv D.eval (nwGen f σ)|) :
    FormulaApproxAdvantage f (reconSize a D.size) (ε / n) := by
  obtain ⟨F, hF, hagree⟩ := nw_reconstruction_abs f σ D hn ε hε
  exact ⟨F, hF, hagree⟩

/-- The reconstruction size bound is monotone in the distinguisher size. -/
theorem reconSize_mono (a : Nat) {s t : Nat} (h : s ≤ t) : reconSize a s ≤ reconSize a t := by
  unfold reconSize
  have := Nat.mul_le_mul_left (7 * 2 ^ a) (Nat.add_le_add_right h 1)
  omega

/-- **NW pseudorandomness from average-case formula hardness.** Suppose no formula of size `reconSize
a s` agrees with `f` on a `1 / 2 + ε / n` fraction of inputs. Then every formula of size at most
`s` has absolute advantage below `ε` against `NW_{f, σ}`. This is the contrapositive of
`nw_breaks_give_approx`. -/
theorem nw_fools_of_formulaHard (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n)
    (s : Nat) (ε : ℝ) (hHard : FormulaHard f (reconSize a s) (ε / n)) (D : BFormula n)
    (hD : D.size ≤ s) : |adv D.eval (nwGen f σ)| < ε := by
  by_contra hcon
  simp only [not_lt] at hcon
  obtain ⟨F, hF, hagree⟩ := nw_breaks_give_approx f σ D hn ε hcon
  exact hHard ⟨F, hF.trans (reconSize_mono a hD), hagree⟩

/-- `V⁰` witnessing of the circuit lower bound for `f` at size `s`: some constant-round `AC⁰` KPT
student, interacting with the circuit-evaluation teacher, finds an input on which every
well-formed circuit of size at most `s n` disagrees with `f`. -/
def V0AC0Witness (f : Word → Bool) (s : Nat → Nat) : Prop :=
  ∃ (K : Nat) (S : AC0KPTStudent K (fun n => circuitGateStride n (s n) * s n) id s),
    ∀ (n : Nat) (C : BoolCircuitDAG),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      let C' := C.padToSize (s n)
      ∃ x : Word,
        runAdaptiveKPT K (S.evalRound n (encodeBoolCircuit C'))
          (circuitEvalTeacher C' f) = some x ∧
        x.length = n ∧ C.eval x ≠ f x

/-- `NC¹` witnessing of the circuit lower bound for `f` at size `s`: the analogue of `V0AC0Witness`
with a constant-round `NC¹` KPT student. This is the witnessing form Pich derives for `TNC¹`
proofs; here it is derived for `VNC¹` proofs (`vnc1_proof_gives_tnc1Witness`). -/
def TNC1Witness (f : Word → Bool) (s : Nat → Nat) : Prop :=
  ∃ (K : Nat) (S : NC1KPTStudent K (fun n => circuitGateStride n (s n) * s n) id s),
    ∀ (n : Nat) (C : BoolCircuitDAG),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      let C' := C.padToSize (s n)
      ∃ x : Word,
        runAdaptiveKPT K (S.evalRound n (encodeBoolCircuit C'))
          (circuitEvalTeacher C' f) = some x ∧
        x.length = n ∧ C.eval x ≠ f x

/-- `V⁰` witnessing of the lower bound is exactly the failure of `AC⁰` refutation resistance. -/
theorem v0AC0Witness_iff (f : Word → Bool) (s : Nat → Nat) :
    V0AC0Witness f s ↔ ¬ AC0RefutationResistant f s := by
  unfold V0AC0Witness AC0RefutationResistant
  constructor
  · rintro ⟨K, S, hS⟩ hRes
    exact hRes K S hS
  · intro h
    by_contra hcon
    exact h (fun K S hS => hcon ⟨K, S, hS⟩)

/-- `NC¹` witnessing of the lower bound is exactly the failure of `NC¹` refutation resistance. -/
theorem tnc1Witness_iff (f : Word → Bool) (s : Nat → Nat) :
    TNC1Witness f s ↔ ¬ NC1RefutationResistant f s := by
  unfold TNC1Witness NC1RefutationResistant
  constructor
  · rintro ⟨K, S, hS⟩ hRes
    exact hRes K S hS
  · intro h
    by_contra hcon
    exact h (fun K S hS => hcon ⟨K, S, hS⟩)

/-- **KPT student–teacher extraction in `V⁰`.** A `V⁰` KPT proof of the `∀ C ∃ x ∀ w` circuit
lower-bound sequent `circuitLBBodyS2` yields `V0AC0Witness f s`, i.e. a constant-round `AC⁰`
student. The extraction itself is `v0_circuitLB_extracts_ac0_kpt_student`; this theorem only
repackages its conclusion. -/
theorem v0_proof_gives_v0AC0Witness {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (π : SecondOrderKPTProof .v0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    V0AC0Witness f s :=
  ⟨π.kptRounds, v0_circuitLB_extracts_ac0_kpt_student hcx hcw hxw hcn hcs hxn hxs hwn hws
    f fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval π⟩

/-- **KPT student–teacher extraction in `VNC¹`.** A `VNC¹` KPT proof of the circuit lower-bound
sequent yields `TNC1Witness f s`, i.e. a constant-round `NC¹` student. The extraction itself is
`vnc1_circuitLB_extracts_nc1_kpt_student`. -/
theorem vnc1_proof_gives_tnc1Witness {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (π : SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    TNC1Witness f s :=
  ⟨π.kptRounds, vnc1_circuitLB_extracts_nc1_kpt_student hcx hcw hxw hcn hcs hxn hxs hwn hws
    f fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval π⟩

end PNP.PichBoundedArithCircuitLBCore
