/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blaser13NoncommAlgebraWedderburnCore
import PNP.ValiantPermanentSelfReduce
import PNP.CH89EnumerativeCountingAndSharpPCore
import PNP.CH90LucasBinomialAndModPCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Bläser's `#P` / `Mod_p P` / `⊕P` Cayley Determinant Hardness (`Theorem 4(1)` & `Theorem 5`)

This module formalizes Markus Bläser's characteristic-free hardness reduction from `#3SAT` (and
Cook–Levin tableaux / `Mod_p P` / `⊕P`) to the noncommutative Cayley determinant (*Noncommutativity
Makes Determinants Hard*, *ECCC* `TR12-142`, *ICALP '13* `doi:10.1007/978-3-642-39206-1_15`,
*Inf. Comput.* `doi:10.1016/j.ic.2014.12.010`) with zero external black boxes:

1. **Variable-Balancing & Paired Opposite-Literal Ordering (`Section 1`, `[Blaser13-E3, E5]`):**
   - Defines tautological variable-balancing clauses `balanceVarPosStep v = (x_v ∨ x_v ∨ ¬x_v)`
     (`pos - neg` `+1`) and `balanceVarNegStep v = (¬x_v ∨ ¬x_v ∨ x_v)` (`pos - neg` `-1`),
     building `balanceThreeCNF Φ` with `satCount3 (balanceThreeCNF Φ) = satCount3 Φ`, equal
     positive/negative occurrence counts `posCount v = negCount v ≥ 1` per variable, `2 ∣ m`, and
     an explicit decomposition of all `3 * m` literals into `3 * m / 2` opposite-polarity pairs.
2. **Ten-Vertex Clause Gadget, `(1 + 4k)`-Vertex Selector, & Block Matrices (`Section 2`, `[Blaser13-E4]`):**
   - Formalizes the no-double-edge ten-vertex clause gadget `clauseMat10` (`4 × 4` core plus `3`
     disjoint `2`-vertex bridges) and proves via `cayleyDet_pinEdge_addUnitBridge` and `Fin 4`
     decidability that its pinned determinant equals `-1` if at most two of the three track edges
     are forced and `0` when all three are forced (`evalClause3 = false`).
   - Formalizes the `(1 + 4 * k)`-vertex variable selector `selMat k` (`k ≥ 1`) with return weight
     `-1`, proving exact consistency filtering (`-1` on consistent tracks, `0` otherwise), plus
     block-diagonal `stackMatList` determinants over arbitrary associative rings `[Ring A]`.
3. **Universal Noncommutative `eqCore` Splicing (`Section 3`, `[Blaser13-E3, E4]`):**
   - Defines the `3 × 3` equality core `eqCore p q r s` with determinant `p * (r * q - q * r) * s`
     in every associative ring `A` (specializing to `-(1 - i * j * i⁻¹ * j⁻¹)` for unit pairs and
     to arbitrary additive sandwiches `l * (a * b - b * a) * r`), and proves the exact noncommutative
     splicing identity `cayleyDet_spliceEq`.
4. **`Theorem 4(1)` & Variable-Algebra `Theorem 5` (`Section 4`, `[Blaser13-E1, E2]`):**
   - Establishes exact `#P` / `Mod_p P` / `⊕P` hardness over **every** field `k` (`[Field k]` with
     no `[PerfectField k]` assumption, including `ZMod 2` `⊕P`) whenever `A / rad A` is
     noncommutative (`blaser_theorem4_part1_hardness`), together with `blaser_theorem5_variable_alg`
     under strict `(3 * m / 2 : WithTop Nat) < nilpotencyIndex (commIdeal A)`.
-/

set_option autoImplicit false

namespace PNP.Blaser13CayleyDetHardnessTheorem

open scoped BigOperators
open PNP.FiniteSearch
open PNP.IdealProofSystem (allAssignments)
open PNP.SATCertificate (tableauDAG)
open PNP.ValiantPermanentSelfReduce
open PNP.Blaser13NoncommAlgebraWedderburnCore

/-! ## Section 1: Variable-Balancing & Paired Opposite-Literal Ordering -/

section BalancedThreeCNF

private theorem ite_pos'' {α : Sort _} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  split_ifs
  rfl

private theorem ite_neg'' {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  split_ifs
  rfl

/-- Retrieve the `k`-th literal occurrence (`k : Fin (3 * Φ.length)`) of a `3-CNF` formula `Φ`. -/
def litAt {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * Φ.length)) : Lit3 n :=
  let c := Φ[k.val / 3]'(Nat.div_lt_of_lt_mul (by omega))
  match k.val % 3 with
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2

/-- Exact `litAt` formula under appending two `3-CNF` formulas `Φ ++ Ψ`. -/
theorem litAt_append_left {n : Nat} (Φ Ψ : ThreeCNF n) (k : Fin (3 * Φ.length)) :
    litAt (Φ ++ Ψ) ⟨k.val, by have := k.isLt; simp only [List.length_append]; omega⟩ = litAt Φ k := by
  have hkdiv : k.val / 3 < Φ.length := Nat.div_lt_of_lt_mul (by have := k.isLt; omega)
  dsimp only [litAt]; simp only [List.getElem_append_left hkdiv]

/-- Exact `litAt` formula on the right segment of `Φ ++ Ψ`. -/
theorem litAt_append_right {n : Nat} (Φ Ψ : ThreeCNF n) (k : Fin (3 * Ψ.length)) :
    litAt (Φ ++ Ψ) ⟨3 * Φ.length + k.val,
        by have := k.isLt; simp only [List.length_append]; omega⟩ = litAt Ψ k := by
  have hdiv : (3 * Φ.length + k.val) / 3 = Φ.length + k.val / 3 := by omega
  have hmod : (3 * Φ.length + k.val) % 3 = k.val % 3 := by omega
  dsimp only [litAt]; simp only [hdiv, hmod, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Ordered list of literal indices in `Φ` where variable `v` appears with polarity `pol`. -/
def litIndicesOf {n : Nat} (Φ : ThreeCNF n) (v : Fin n) (pol : Bool) : List (Fin (3 * Φ.length)) :=
  (List.finRange (3 * Φ.length)).filter fun k => litAt Φ k == (v, pol)

/-- Number of positive (`pol = true`) occurrences of variable `v` in `Φ`. -/
def posCount {n : Nat} (Φ : ThreeCNF n) (v : Fin n) : Nat := (litIndicesOf Φ v true).length

/-- Number of negative (`pol = false`) occurrences of variable `v` in `Φ`. -/
def negCount {n : Nat} (Φ : ThreeCNF n) (v : Fin n) : Nat := (litIndicesOf Φ v false).length

private theorem litIndicesOf_length_append {n : Nat} (Φ Ψ : ThreeCNF n) (v : Fin n) (pol : Bool) :
    (litIndicesOf (Φ ++ Ψ) v pol).length = (litIndicesOf Φ v pol).length + (litIndicesOf Ψ v pol).length := by
  unfold litIndicesOf
  have hmul : 3 * (Φ ++ Ψ).length = 3 * Φ.length + 3 * Ψ.length := by simp [Nat.mul_add]
  have hrw : (List.finRange (3 * (Φ ++ Ψ).length)).filter (fun k => litAt (Φ ++ Ψ) k == (v, pol)) =
      ((List.finRange (3 * Φ.length)).map
          (fun i : Fin (3 * Φ.length) => (⟨i.val, by rw [hmul]; omega⟩ : Fin (3 * (Φ ++ Ψ).length))) ++
       (List.finRange (3 * Ψ.length)).map
          (fun j : Fin (3 * Ψ.length) =>
            (⟨3 * Φ.length + j.val, by rw [hmul]; omega⟩ : Fin (3 * (Φ ++ Ψ).length)))).filter
        (fun k => litAt (Φ ++ Ψ) k == (v, pol)) := by
    congr 1; refine List.ext_get (by simp [Nat.mul_add]) fun i h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_finRange, List.getElem_append,
      List.getElem_map, List.length_append, List.length_map, List.length_finRange] at h1 h2 ⊢
    split_ifs with hlt; simp; simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
  rw [hrw, List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1 <;> congr 1 <;> refine List.filter_congr fun k _ => ?_
  · simp only [Function.comp_def, litAt_append_left]
  · simp only [Function.comp_def, litAt_append_right]

/-- `posCount` adds cleanly across `3-CNF` concatenation. -/
theorem posCount_append {n : Nat} (Φ Ψ : ThreeCNF n) (v : Fin n) :
    posCount (Φ ++ Ψ) v = posCount Φ v + posCount Ψ v := litIndicesOf_length_append Φ Ψ v true

/-- `negCount` adds cleanly across `3-CNF` concatenation. -/
theorem negCount_append {n : Nat} (Φ Ψ : ThreeCNF n) (v : Fin n) :
    negCount (Φ ++ Ψ) v = negCount Φ v + negCount Ψ v := litIndicesOf_length_append Φ Ψ v false

/-- Balancing tautology `(x_v ∨ x_v ∨ ¬x_v)` (`pos - neg` increases by `+1`). -/
def balanceVarPosStep {n : Nat} (v : Fin n) : Clause3 n := ((v, true), (v, true), (v, false))

/-- Balancing tautology `(¬x_v ∨ ¬x_v ∨ x_v)` (`pos - neg` decreases by `1`). -/
def balanceVarNegStep {n : Nat} (v : Fin n) : Clause3 n := ((v, false), (v, false), (v, true))

/-- Both balancing clauses evaluate to `true` under every truth assignment. -/
theorem evalClause3_balanceSteps {n : Nat} (v : Fin n) (a : Assignment n) :
    evalClause3 (balanceVarPosStep v) a = true ∧ evalClause3 (balanceVarNegStep v) a = true := by
  dsimp only [balanceVarPosStep, balanceVarNegStep, evalClause3, evalLit3]; cases a v <;> decide

private theorem litIndicesOf_replicate {n : Nat} (c : Clause3 n) (m : Nat) (v : Fin n) (pol : Bool) :
    (litIndicesOf (List.replicate m c) v pol).length = m * (litIndicesOf [c] v pol).length := by
  induction m with
  | zero => simp [litIndicesOf]
  | succ m ih =>
    calc (litIndicesOf (List.replicate (m + 1) c) v pol).length
        = (litIndicesOf ([c] ++ List.replicate m c) v pol).length := rfl
      _ = (litIndicesOf [c] v pol).length + (litIndicesOf (List.replicate m c) v pol).length :=
          litIndicesOf_length_append [c] (List.replicate m c) v pol
      _ = (litIndicesOf [c] v pol).length + m * (litIndicesOf [c] v pol).length := by rw [ih]
      _ = (m + 1) * (litIndicesOf [c] v pol).length := by ring

private theorem pos_neg_balanceStep {n : Nat} (v w : Fin n) (b₁ b₂ : Bool) (hne : b₁ ≠ b₂) :
    posCount [((v, b₁), (v, b₁), (v, b₂))] w = (if w = v then (if b₁ then 2 else 1) else 0) ∧
    negCount [((v, b₁), (v, b₁), (v, b₂))] w = (if w = v then (if b₁ then 1 else 2) else 0) := by
  let Φ : ThreeCNF n := [((v, b₁), (v, b₁), (v, b₂))]
  have hfin3 : List.finRange (3 * Φ.length) = [0, 1, 2] := by ext i x; simp [Φ, List.finRange_succ]
  have hf3 : ∀ {α : Type} (p : α → Bool) (a b c : α), (List.filter p [a, b, c]).length =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := fun p a b c => by
    simp only [List.filter_cons, List.filter_nil]; cases p a <;> cases p b <;> cases p c <;> rfl
  dsimp only [posCount, negCount, litIndicesOf]; rw [hfin3, hf3, hf3]
  have hlit : litAt Φ 0 = (v, b₁) ∧ litAt Φ 1 = (v, b₁) ∧ litAt Φ 2 = (v, b₂) := by simp [Φ, litAt]
  simp only [Φ, hlit.1, hlit.2.1, hlit.2.2]
  cases b₁ <;> cases b₂ <;> simp at hne <;> by_cases hw : w = v
  · subst hw; simp
  · simp [hw, Ne.symm hw]
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- Balancing clauses appended for a single variable `v` given current counts `(p, q)`. -/
def balanceVarClauses {n : Nat} (v : Fin n) (p q : Nat) : ThreeCNF n :=
  if p < q then List.replicate (q - p) (balanceVarPosStep v)
  else if q < p then List.replicate (p - q) (balanceVarNegStep v)
  else if p = 0 then [balanceVarPosStep v, balanceVarNegStep v]
  else []

private theorem evalThreeCNF_balanceVarClauses {n : Nat} (v : Fin n) (p q : Nat) (a : Assignment n) :
    evalThreeCNF (balanceVarClauses v p q) a = true := by
  dsimp only [balanceVarClauses, evalThreeCNF]; rw [List.all_eq_true]; intro c hc
  by_cases hlt : p < q
  · rw [ite_pos'' hlt] at hc; rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; exact (evalClause3_balanceSteps v a).1
  · by_cases hgt : q < p
    · rw [ite_neg'' hlt, ite_pos'' hgt] at hc; rcases List.mem_replicate.mp hc with ⟨_, rfl⟩
      exact (evalClause3_balanceSteps v a).2
    · by_cases hp0 : p = 0
      · rw [ite_neg'' hlt, ite_neg'' hgt, ite_pos'' hp0] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> [exact (evalClause3_balanceSteps v a).1; exact (evalClause3_balanceSteps v a).2]
      · rw [ite_neg'' hlt, ite_neg'' hgt, ite_neg'' hp0] at hc; simp at hc

private theorem balanceVarClauses_counts {n : Nat} (v w : Fin n) (p q : Nat) :
    (w ≠ v → posCount (balanceVarClauses v p q) w = 0 ∧ negCount (balanceVarClauses v p q) w = 0) ∧
    (p + posCount (balanceVarClauses v p q) v = q + negCount (balanceVarClauses v p q) v) ∧
    1 ≤ p + posCount (balanceVarClauses v p q) v := by
  have hp : ∀ u, posCount [balanceVarPosStep v] u = (if u = v then 2 else 0) ∧
      negCount [balanceVarPosStep v] u = (if u = v then 1 else 0) := fun u => by
    simpa [balanceVarPosStep] using pos_neg_balanceStep v u true false (by decide)
  have hn : ∀ u, posCount [balanceVarNegStep v] u = (if u = v then 1 else 0) ∧
      negCount [balanceVarNegStep v] u = (if u = v then 2 else 0) := fun u => by
    simpa [balanceVarNegStep] using pos_neg_balanceStep v u false true (by decide)
  dsimp only [posCount, negCount] at hp hn ⊢
  by_cases hlt : p < q
  · have hbal : balanceVarClauses v p q = List.replicate (q - p) (balanceVarPosStep v) := by
      unfold balanceVarClauses; exact ite_pos'' hlt
    rw [hbal]; refine ⟨fun hnw => ?_, ?_, ?_⟩
    · simp only [litIndicesOf_replicate, (hp w).1, (hp w).2, ite_neg'' hnw, mul_zero, and_self]
    · simp only [litIndicesOf_replicate, (hp v).1, (hp v).2, ite_true]; omega
    · simp only [litIndicesOf_replicate, (hp v).1, ite_true]; omega
  · by_cases hgt : q < p
    · have hbal : balanceVarClauses v p q = List.replicate (p - q) (balanceVarNegStep v) := by
        unfold balanceVarClauses; rw [ite_neg'' hlt, ite_pos'' hgt]
      rw [hbal]; refine ⟨fun hnw => ?_, ?_, ?_⟩
      · simp only [litIndicesOf_replicate, (hn w).1, (hn w).2, ite_neg'' hnw, mul_zero, and_self]
      · simp only [litIndicesOf_replicate, (hn v).1, (hn v).2, ite_true]; omega
      · simp only [litIndicesOf_replicate, (hn v).1, ite_true]; omega
    · by_cases hp0 : p = 0
      · have hbal : balanceVarClauses v p q = [balanceVarPosStep v, balanceVarNegStep v] := by
          unfold balanceVarClauses; rw [ite_neg'' hlt, ite_neg'' hgt, ite_pos'' hp0]
        change _ ∧ _ ∧ _; rw [hbal, show [balanceVarPosStep v, balanceVarNegStep v] =
          [balanceVarPosStep v] ++ [balanceVarNegStep v] from rfl]
        refine ⟨fun hnw => ?_, ?_, ?_⟩
        · simp only [litIndicesOf_length_append, (hp w).1, (hn w).1, (hp w).2, (hn w).2,
            ite_neg'' hnw, Nat.add_zero, and_self]
        · simp only [litIndicesOf_length_append, (hp v).1, (hn v).1, (hp v).2, (hn v).2, ite_true]; omega
        · simp only [litIndicesOf_length_append, (hp v).1, (hn v).1, ite_true]; omega
      · have hbal : balanceVarClauses v p q = [] := by
          unfold balanceVarClauses; rw [ite_neg'' hlt, ite_neg'' hgt, ite_neg'' hp0]
        rw [hbal]; refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩ <;> simp [litIndicesOf] <;> omega

private theorem balanceVarClauses_length_le {n : Nat} (v : Fin n) (p q : Nat) :
    (balanceVarClauses v p q).length ≤ (if p < q then q - p else if q < p then p - q else 2) := by
  dsimp only [balanceVarClauses]; split_ifs <;> simp

-- Inductive variable-by-variable balancing helper.
private def balanceThreeCNFAux {n : Nat} (Φ : ThreeCNF n) : Nat → ThreeCNF n
  | 0 => Φ
  | u + 1 =>
    let Ψ := balanceThreeCNFAux Φ u
    if hu : u < n then let v : Fin n := ⟨u, hu⟩; Ψ ++ balanceVarClauses v (posCount Ψ v) (negCount Ψ v) else Ψ

/-- Constructively balance any `3-CNF` formula `Φ : ThreeCNF n` by appending tautological
clauses so every variable has equal and positive occurrence counts `posCount v = negCount v ≥ 1`
and `2 ∣ (balanceThreeCNF Φ).length`. -/
def balanceThreeCNF {n : Nat} (Φ : ThreeCNF n) : ThreeCNF n := balanceThreeCNFAux Φ n

private theorem balanceThreeCNFAux_spec {n : Nat} (Φ : ThreeCNF n) (u : Nat) :
    (∀ a : Assignment n, evalThreeCNF (balanceThreeCNFAux Φ u) a = evalThreeCNF Φ a) ∧
    (∀ v : Fin n, v.val < u →
      posCount (balanceThreeCNFAux Φ u) v = negCount (balanceThreeCNFAux Φ u) v ∧
      1 ≤ posCount (balanceThreeCNFAux Φ u) v) := by
  induction u with
  | zero => exact ⟨fun _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  | succ u ih =>
    dsimp only [balanceThreeCNFAux]; split_ifs with hu
    · let Ψ := balanceThreeCNFAux Φ u; let v₀ : Fin n := ⟨u, hu⟩; have hc := balanceVarClauses_counts v₀
      constructor
      · intro a
        have hev : evalThreeCNF (Ψ ++ balanceVarClauses v₀ (posCount Ψ v₀) (negCount Ψ v₀)) a =
            (evalThreeCNF Ψ a && evalThreeCNF (balanceVarClauses v₀ (posCount Ψ v₀) (negCount Ψ v₀)) a) := by
          unfold evalThreeCNF; exact List.all_append
        change evalThreeCNF (Ψ ++ balanceVarClauses v₀ (posCount Ψ v₀) (negCount Ψ v₀)) a = evalThreeCNF Φ a
        rw [hev, evalThreeCNF_balanceVarClauses, Bool.and_true]; exact ih.1 a
      · intro v hv; by_cases hvv : v = v₀
        · rw [hvv, posCount_append, negCount_append]
          exact ⟨(hc v₀ (posCount Ψ v₀) (negCount Ψ v₀)).2.1, (hc v₀ (posCount Ψ v₀) (negCount Ψ v₀)).2.2⟩
        · have hv_lt : v.val < u := by have : v.val ≠ u := fun h => hvv (Fin.ext h); omega
          have h0 := (hc v (posCount Ψ v₀) (negCount Ψ v₀)).1 hvv
          rw [posCount_append, negCount_append, h0.1, h0.2, Nat.add_zero, Nat.add_zero]; exact ih.2 v hv_lt
    · exact ⟨ih.1, fun v hv => ih.2 v (by omega)⟩

/-- Balancing preserves truth evaluations identically and hence preserves `#SAT(Φ)`. -/
theorem balanceThreeCNF_satCount {n : Nat} (Φ : ThreeCNF n) :
    (∀ a : Assignment n, evalThreeCNF (balanceThreeCNF Φ) a = evalThreeCNF Φ a) ∧
    satCount3 (balanceThreeCNF Φ) = satCount3 Φ := by
  have hev := (balanceThreeCNFAux_spec Φ n).1; refine ⟨hev, ?_⟩
  unfold satCount3; congr 1; exact List.filter_congr fun a _ => hev a

/-- Every variable in `balanceThreeCNF Φ` has equal, nonzero positive and negative counts. -/
theorem balanceThreeCNF_counts {n : Nat} (Φ : ThreeCNF n) (v : Fin n) :
    posCount (balanceThreeCNF Φ) v = negCount (balanceThreeCNF Φ) v ∧
    1 ≤ posCount (balanceThreeCNF Φ) v := (balanceThreeCNFAux_spec Φ n).2 v v.isLt

private theorem list_filter_length_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hx : p x <;> simp [hx, ih, Nat.add_comm]

private theorem list_finRange_sum_eq_finset {m : Nat} (f : Fin m → Nat) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  rw [← List.sum_toFinset f (List.nodup_finRange m)]; congr 1; ext k; simp

/-- Total positive and negative literal counts over all variables sum to `3 * Ψ.length`. -/
theorem sum_pos_neg_eq {n : Nat} (Ψ : ThreeCNF n) :
    ∑ v : Fin n, (posCount Ψ v + negCount Ψ v) = 3 * Ψ.length := by
  have hpart : ∀ k : Fin (3 * Ψ.length), (∑ v : Fin n, (if litAt Ψ k == (v, true) then 1 else 0) +
       ∑ v : Fin n, (if litAt Ψ k == (v, false) then 1 else 0)) = 1 := fun k => by
    rcases hk : litAt Ψ k with ⟨v₀, pol₀⟩
    have ht : ∑ v : Fin n, (if (v₀, pol₀) == (v, true) then 1 else 0) = if pol₀ then 1 else 0 := by
      rw [Finset.sum_eq_single v₀]; (cases pol₀ <;> simp)
      · intro v _ hv
        have hne : ((v₀, pol₀) == (v, true)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]; exact fun he => absurd he.symm hv
        simp [hne]
      · exact fun h => absurd (Finset.mem_univ v₀) h
    have hf : ∑ v : Fin n, (if (v₀, pol₀) == (v, false) then 1 else 0) = if pol₀ then 0 else 1 := by
      rw [Finset.sum_eq_single v₀]; (cases pol₀ <;> simp)
      · intro v _ hv
        have hne : ((v₀, pol₀) == (v, false)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]; exact fun he => absurd he.symm hv
        simp [hne]
      · exact fun h => absurd (Finset.mem_univ v₀) h
    rw [ht, hf]; cases pol₀ <;> simp
  have hcnt : ∀ (v : Fin n) (pol : Bool), (litIndicesOf Ψ v pol).length =
        ∑ k : Fin (3 * Ψ.length), if litAt Ψ k == (v, pol) then 1 else 0 := fun v pol => by
    unfold litIndicesOf; rw [list_filter_length_eq_sum_ite, list_finRange_sum_eq_finset]
  change ∑ v : Fin n, ((litIndicesOf Ψ v true).length + (litIndicesOf Ψ v false).length) = _
  simp_rw [hcnt, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun _ k => if litAt Ψ k == (_, false) then 1 else 0),
    ← Finset.sum_add_distrib]
  simp_rw [hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Linear clause-count bound `(balanceThreeCNF Φ).length ≤ 4 * Φ.length + 2 * n`. -/
theorem balanceThreeCNF_length_le {n : Nat} (Φ : ThreeCNF n) :
    (balanceThreeCNF Φ).length ≤ 4 * Φ.length + 2 * n := by
  have hinv : ∀ u : Nat,
      (balanceThreeCNFAux Φ u).length ≤
        Φ.length + ∑ v : Fin n, (if v.val < u then posCount Φ v + negCount Φ v + 2 else 0) ∧
      (∀ v : Fin n, u ≤ v.val →
        posCount (balanceThreeCNFAux Φ u) v = posCount Φ v ∧
        negCount (balanceThreeCNFAux Φ u) v = negCount Φ v) := fun u => by
    induction u with
    | zero => refine ⟨by simp [balanceThreeCNFAux], fun _ _ => ⟨rfl, rfl⟩⟩
    | succ u ih =>
      dsimp only [balanceThreeCNFAux]; split_ifs with hu
      · let v₀ : Fin n := ⟨u, hu⟩; have hv₀ := ih.2 v₀ (le_refl u)
        have hlen := balanceVarClauses_length_le v₀
          (posCount (balanceThreeCNFAux Φ u) v₀) (negCount (balanceThreeCNFAux Φ u) v₀)
        rw [hv₀.1, hv₀.2] at hlen
        have hbound : (balanceVarClauses v₀ (posCount Φ v₀) (negCount Φ v₀)).length ≤
            posCount Φ v₀ + negCount Φ v₀ + 2 := by split_ifs at hlen <;> omega
        have hsum_step : (∑ v : Fin n, if v.val < u + 1 then posCount Φ v + negCount Φ v + 2 else 0) =
            (∑ v : Fin n, if v.val < u then posCount Φ v + negCount Φ v + 2 else 0) +
              (posCount Φ v₀ + negCount Φ v₀ + 2) := by
          have hpt : ∀ v : Fin n, (if v.val < u + 1 then posCount Φ v + negCount Φ v + 2 else 0) =
              (if v.val < u then posCount Φ v + negCount Φ v + 2 else 0) +
                (if v = v₀ then posCount Φ v₀ + negCount Φ v₀ + 2 else 0) := fun v => by
            by_cases hvv : v = v₀; (subst hvv; simp [v₀])
            · have hne : v.val ≠ u := fun h => hvv (Fin.ext h)
              simp [hvv, show (v.val < u + 1) ↔ (v.val < u) from by omega]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        refine ⟨?_, fun v hv => ?_⟩
        · rw [List.length_append, hsum_step]
          have hsame : (balanceVarClauses ⟨u, hu⟩ (posCount (balanceThreeCNFAux Φ u) ⟨u, hu⟩)
              (negCount (balanceThreeCNFAux Φ u) ⟨u, hu⟩)).length ≤ posCount Φ v₀ + negCount Φ v₀ + 2 := by
            change (balanceVarClauses v₀ (posCount (balanceThreeCNFAux Φ u) v₀)
              (negCount (balanceThreeCNFAux Φ u) v₀)).length ≤ _; rw [hv₀.1, hv₀.2]; exact hbound
          omega
        · have hnv : v ≠ v₀ := fun h => by have := congrArg Fin.val h; dsimp [v₀] at this; omega
          have h0 := (balanceVarClauses_counts v₀ v
            (posCount (balanceThreeCNFAux Φ u) v₀) (negCount (balanceThreeCNFAux Φ u) v₀)).1 hnv
          rw [posCount_append, negCount_append, h0.1, h0.2, Nat.add_zero, Nat.add_zero]; exact ih.2 v (by omega)
      · exact ⟨le_trans ih.1 (Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> omega) _),
          fun v hv => ih.2 v (by omega)⟩
  have hle := (hinv n).1; change (balanceThreeCNF Φ).length ≤ _ at hle
  have hsum : (∑ v : Fin n, if v.val < n then posCount Φ v + negCount Φ v + 2 else 0) =
      3 * Φ.length + 2 * n := by
    have hpt : ∀ v : Fin n,
        (if v.val < n then posCount Φ v + negCount Φ v + 2 else 0) = (posCount Φ v + negCount Φ v) + 2 :=
      fun v => ite_pos'' v.isLt
    simp only [hpt]
    rw [Finset.sum_add_distrib, sum_pos_neg_eq Φ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm n 2]
  rw [hsum] at hle; omega

/-- Because positive and negative counts match on every variable, `(balanceThreeCNF Φ).length` is
even (`2 ∣ (balanceThreeCNF Φ).length`). -/
theorem two_dvd_balanceThreeCNF_length {n : Nat} (Φ : ThreeCNF n) :
    2 ∣ (balanceThreeCNF Φ).length := by
  have hsum := sum_pos_neg_eq (balanceThreeCNF Φ)
  have heq : ∀ v : Fin n, posCount (balanceThreeCNF Φ) v + negCount (balanceThreeCNF Φ) v =
      2 * posCount (balanceThreeCNF Φ) v := fun v => by rw [(balanceThreeCNF_counts Φ v).1]; ring
  simp_rw [heq, ← Finset.mul_sum] at hsum; omega

/-- Explicit list of opposite-literal pairs `(k₊, k₋)` partitioning all `3 * m` literal
occurrences of `Φ` (`k₊` positive on variable `v`, `k₋` negative on the same variable `v`). -/
def litPairsList {n : Nat} (Φ : ThreeCNF n) : List (Fin (3 * Φ.length) × Fin (3 * Φ.length)) :=
  (List.finRange n).flatMap fun v => (litIndicesOf Φ v true).zip (litIndicesOf Φ v false)

/-- Exact specification of `litPairsList` for any balanced formula `Φ_bal := balanceThreeCNF Φ`. -/
theorem litPairsList_spec {n : Nat} (Φ : ThreeCNF n) :
    let Φb := balanceThreeCNF Φ
    (litPairsList Φb).length = 3 * Φb.length / 2 ∧
    (∀ p ∈ litPairsList Φb, (litAt Φb p.1).1 = (litAt Φb p.2).1 ∧
      (litAt Φb p.1).2 = true ∧ (litAt Φb p.2).2 = false) ∧
    ((litPairsList Φb).map Prod.fst ++ (litPairsList Φb).map Prod.snd).Perm
      (List.finRange (3 * Φb.length)) := by
  intro Φb
  have hc : ∀ v : Fin n, (litIndicesOf Φb v true).length = (litIndicesOf Φb v false).length :=
    fun v => (balanceThreeCNF_counts Φ v).1
  have hlen : (litPairsList Φb).length = ∑ v : Fin n, posCount Φb v := by
    unfold litPairsList; rw [List.length_flatMap, list_finRange_sum_eq_finset]
    exact Finset.sum_congr rfl fun v _ => by simp [hc v, posCount]
  have hsum := sum_pos_neg_eq Φb
  have heq : ∀ v : Fin n, posCount Φb v + negCount Φb v = 2 * posCount Φb v := fun v => by
    rw [(balanceThreeCNF_counts Φ v).1]; ring
  simp_rw [heq, ← Finset.mul_sum] at hsum; refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · intro p hp; unfold litPairsList at hp; rw [List.mem_flatMap] at hp
    rcases hp with ⟨v, _, hv⟩; have hmem := List.of_mem_zip hv
    have h1 : litAt Φb p.1 == (v, true) := (List.mem_filter.mp hmem.1).2
    have h2 : litAt Φb p.2 == (v, false) := (List.mem_filter.mp hmem.2).2
    simp only [beq_iff_eq] at h1 h2; rw [h1, h2]; exact ⟨rfl, rfl, rfl⟩
  · have hfst : (litPairsList Φb).map Prod.fst = (List.finRange n).flatMap fun v => litIndicesOf Φb v true := by
      unfold litPairsList; rw [List.map_flatMap]; congr 1; funext v; exact List.map_fst_zip (le_of_eq (hc v))
    have hsnd : (litPairsList Φb).map Prod.snd = (List.finRange n).flatMap fun v => litIndicesOf Φb v false := by
      unfold litPairsList; rw [List.map_flatMap]; congr 1; funext v; exact List.map_snd_zip (le_of_eq (hc v).symm)
    rw [hfst, hsnd]
    have hnd_pol : ∀ pol : Bool, ((List.finRange n).flatMap fun v => litIndicesOf Φb v pol).Nodup := fun pol => by
      rw [List.nodup_flatMap]; refine ⟨fun v _ => (List.nodup_finRange _).filter _, ?_⟩
      refine (List.nodup_finRange n).imp fun {v₁ v₂} hne k hk1 hk2 => ?_
      simp only [litIndicesOf, List.mem_filter] at hk1 hk2
      exact hne (congrArg Prod.fst ((by simpa using hk1.2 : litAt Φb k = (v₁, pol)).symm.trans
        (by simpa using hk2.2 : litAt Φb k = (v₂, pol))))
    have hnd : (((List.finRange n).flatMap fun v => litIndicesOf Φb v true) ++
        ((List.finRange n).flatMap fun v => litIndicesOf Φb v false)).Nodup := by
      rw [List.nodup_append]; refine ⟨hnd_pol true, hnd_pol false, fun k₁ hk1 k₂ hk2 hkeq => ?_⟩
      subst hkeq; rw [List.mem_flatMap] at hk1 hk2; rcases hk1 with ⟨v₁, _, hk1⟩; rcases hk2 with ⟨v₂, _, hk2⟩
      simp only [litIndicesOf, List.mem_filter] at hk1 hk2
      exact Bool.noConfusion (congrArg Prod.snd ((by simpa using hk1.2 : litAt Φb k₁ = (v₁, true)).symm.trans
        (by simpa using hk2.2 : litAt Φb k₁ = (v₂, false))))
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)]
    intro k; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      litIndicesOf, List.mem_filter, beq_iff_eq, iff_true]
    rcases hpol : (litAt Φb k).2 with _ | _
    · right; exact ⟨(litAt Φb k).1, by ext <;> simp [hpol]⟩
    · left; exact ⟨(litAt Φb k).1, by ext <;> simp [hpol]⟩

end BalancedThreeCNF

/-! ## Section 2: Ten-Vertex Clause Gadget, `(1 + 4k)`-Vertex Selector, & Block Matrices -/

section BaseGadgets

/-- Pin (`taken = true`, clearing row `u` except column `v`) or delete (`taken = false`, zeroing
entry `(u, v)`) edge `(u, v)` of a square matrix `B`. -/
def pinEdge {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A) (u v : Fin K)
    (taken : Bool) : Matrix (Fin K) (Fin K) A :=
  Matrix.of fun r c =>
    if taken then (if r = u then (if c = v then B r c else 0) else B r c)
    else (if r = u ∧ c = v then 0 else B r c)

/-- Pin operations on distinct rows `u₁ ≠ u₂` commute identically. -/
theorem pinEdge_comm {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    {u₁ u₂ : Fin K} (hne : u₁ ≠ u₂) (v₁ v₂ : Fin K) (b₁ b₂ : Bool) :
    pinEdge (pinEdge B u₁ v₁ b₁) u₂ v₂ b₂ = pinEdge (pinEdge B u₂ v₂ b₂) u₁ v₁ b₁ := by
  ext r c; dsimp only [pinEdge, Matrix.of_apply]; by_cases h1 : r = u₁
  · subst h1; by_cases h2 : r = u₂; exact absurd h2 hne; cases b₁ <;> cases b₂ <;> simp [h2]
  · cases b₁ <;> cases b₂ <;> simp [h1]

/-- Force both edges `(u, v)` and `(u', v')` simultaneously (`pinEdge ... true`). -/
def forceBoth {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A) (u v u' v' : Fin K) :
    Matrix (Fin K) (Fin K) A := pinEdge (pinEdge B u v true) u' v' true

/-- Delete both edges `(u, v)` and `(u', v')` simultaneously (`pinEdge ... false`). -/
def dropBoth {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A) (u v u' v' : Fin K) :
    Matrix (Fin K) (Fin K) A := pinEdge (pinEdge B u v false) u' v' false

/-- Row-sum `cayleyDet` reindexing across `Fin (K + d)` via `finSumFinEquiv : Fin K ⊕ Fin d ≃ Fin (K + d)`. -/
theorem cayleyDet_eq_sum_finSum {A : Type*} [Ring A] {K d : Nat}
    (M : Matrix (Fin (K + d)) (Fin (K + d)) A) :
    cayleyDet M =
      ∑ σ : Equiv.Perm (Fin K ⊕ Fin d), (Equiv.Perm.sign σ : ℤ) •
        (((List.finRange K).map fun k => M (finSumFinEquiv (.inl k)) (finSumFinEquiv (σ (.inl k)))).prod *
         ((List.finRange d).map fun a => M (finSumFinEquiv (.inr a)) (finSumFinEquiv (σ (.inr a)))).prod) := by
  unfold cayleyDet; symm; refine Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_
  rw [Equiv.Perm.sign_permCongr]; congr 2
  let g : Fin K ⊕ Fin d → A := fun x => M (finSumFinEquiv x) (finSumFinEquiv (σ x))
  have hfr : List.finRange (K + d) =
      ((List.finRange K).map Sum.inl ++ (List.finRange d).map Sum.inr).map finSumFinEquiv := by
    refine List.ext_get (by simp) fun i h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_finRange, List.getElem_map, List.getElem_append,
      List.length_append, List.length_map, List.length_finRange] at h1 h2 ⊢
    split_ifs with hlt; simp; simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
  have hmap : ((List.finRange K).map fun k => g (.inl k)) ++ ((List.finRange d).map fun a => g (.inr a)) =
      ((List.finRange K).map Sum.inl ++ (List.finRange d).map Sum.inr).map g := by
    rw [List.map_append, List.map_map, List.map_map]; rfl
  change (((List.finRange K).map fun k => g (.inl k)).prod *
    ((List.finRange d).map fun a => g (.inr a)).prod) = _
  rw [← List.prod_append, hmap]; congr 1; rw [hfr, List.map_map]
  exact List.map_congr_left fun x _ => by
    dsimp only [Function.comp_def, g, Equiv.permCongr_apply]; rw [Equiv.symm_apply_apply]

/-- Force edge `(a, d)` with unit weight `1` and clear all other entries in row `a`. -/
def forceUnitEdge {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d : Fin K) : Matrix (Fin K) (Fin K) ℤ :=
  Matrix.of fun r c => if r = a then (if c = d then 1 else 0) else B r c

/-- Adjoin a `2`-vertex unit bridge `a → x → y → d` (with self-loops `1` on `x, y`) to `B`. -/
def addUnitBridge {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d : Fin K) :
    Matrix (Fin (K + 2)) (Fin (K + 2)) ℤ :=
  Matrix.of fun r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl i, .inl j => B i j
    | .inl i, .inr 0 => if i = a then 1 else 0 | .inr 0, .inr 0 => 1 | .inr 0, .inr 1 => 1
    | .inr 1, .inl j => if j = d then 1 else 0 | .inr 1, .inr 1 => 1 | _, _ => 0

private def permLift {K d : Nat} (γ : Equiv.Perm (Fin K ⊕ Fin d)) (τ : Equiv.Perm (Fin K)) :
    Equiv.Perm (Fin K ⊕ Fin d) := γ * Equiv.Perm.sumCongr τ 1

private theorem permLift_inj {K d : Nat} (γ : Equiv.Perm (Fin K ⊕ Fin d)) :
    Function.Injective (permLift γ) := fun τ₁ τ₂ h => by
  have h' := mul_left_cancel h
  refine Equiv.ext fun k => @Sum.inl.inj (Fin K) (Fin d) _ _ ?_
  simpa [Equiv.Perm.sumCongr_apply] using Equiv.congr_fun h' (Sum.inl k)

private theorem list_finRange_two_prod {A : Type*} [Ring A] (g : Fin 2 → A) :
    ((List.finRange 2).map g).prod = g 0 * g 1 := by
  rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]; simp [Fin.succ]

private theorem exists_sumCongr_of_fix {K : Nat} (σ : Equiv.Perm (Fin K ⊕ Fin 2))
    (h0 : σ (.inr 0) = .inr 0) (h1 : σ (.inr 1) = .inr 1) :
    ∃ τ : Equiv.Perm (Fin K), σ = Equiv.Perm.sumCongr τ 1 := by
  have hleft : ∀ k : Fin K, ∃ k' : Fin K, σ (.inl k) = .inl k' := fun k => by
    rcases hs : σ (.inl k) with k' | b; exact ⟨k', rfl⟩
    · exfalso; fin_cases b
      · exact Sum.inl_ne_inr (σ.injective (hs.trans h0.symm))
      · exact Sum.inl_ne_inr (σ.injective (hs.trans h1.symm))
  have hleftInv : ∀ k : Fin K, ∃ k' : Fin K, σ.symm (.inl k) = .inl k' := fun k => by
    rcases hs : σ.symm (.inl k) with k' | b; exact ⟨k', rfl⟩
    · exfalso; have h' := congrArg σ hs; rw [σ.apply_symm_apply] at h'; fin_cases b <;> simp [h0, h1] at h'
  let τ : Equiv.Perm (Fin K) :=
    { toFun := fun k => (hleft k).choose, invFun := fun k => (hleftInv k).choose,
      left_inv := fun k => Sum.inl.inj <| by
        rw [← (hleftInv _).choose_spec, ← (hleft k).choose_spec, σ.symm_apply_apply],
      right_inv := fun k => Sum.inl.inj <| by
        rw [← (hleft _).choose_spec, ← (hleftInv k).choose_spec, σ.apply_symm_apply] }
  refine ⟨τ, Equiv.ext fun x => ?_⟩
  rcases x with k | b
  · rw [Equiv.Perm.sumCongr_apply, Sum.map_inl]; exact (hleft k).choose_spec
  · fin_cases b <;> simp [h0, h1]

private theorem addUnitBridge_sum {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d : Fin K)
    (x y : Fin K ⊕ Fin 2) :
    addUnitBridge B a d (finSumFinEquiv x) (finSumFinEquiv y) =
      match x, y with
      | .inl i, .inl j => B i j | .inl i, .inr 0 => if i = a then 1 else 0
      | .inr 0, .inr 0 => 1 | .inr 0, .inr 1 => 1
      | .inr 1, .inl j => if j = d then 1 else 0 | .inr 1, .inr 1 => 1 | _, _ => 0 := by
  simp only [addUnitBridge, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Peeling `pinEdge (addUnitBridge B a d) x y taken` collapses `x → y` identically to
`forceUnitEdge B a d` when `taken = true` and to `B` when `taken = false`. -/
theorem cayleyDet_pinEdge_addUnitBridge {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d : Fin K) (taken : Bool) :
    cayleyDet (pinEdge (addUnitBridge B a d) (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 1)) taken) =
      cayleyDet (if taken then forceUnitEdge B a d else B) := by
  let M := pinEdge (addUnitBridge B a d) (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 1)) taken
  let M' : Fin K ⊕ Fin 2 → Fin K ⊕ Fin 2 → ℤ := fun x y => M (finSumFinEquiv x) (finSumFinEquiv y)
  rw [cayleyDet_eq_sum_finSum M]
  let f : Equiv.Perm (Fin K ⊕ Fin 2) → ℤ := fun σ => (Equiv.Perm.sign σ : ℤ) •
    (((List.finRange K).map fun k => M' (.inl k) (σ (.inl k))).prod *
     ((List.finRange 2).map fun x => M' (.inr x) (σ (.inr x))).prod)
  change ∑ σ : Equiv.Perm (Fin K ⊕ Fin 2), f σ = _
  have hfac_of : ∀ {σ : Equiv.Perm (Fin K ⊕ Fin 2)}, f σ ≠ 0 → ∀ z, M' z (σ z) ≠ 0 :=
    fun hf_ne z hz => hf_ne <| by
      dsimp only [f]; rcases z with k | b
      · rw [List.prod_eq_zero (List.mem_map.mpr ⟨k, List.mem_finRange k, hz⟩), zero_mul, smul_zero]
      · rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, List.mem_finRange b, hz⟩), mul_zero, smul_zero]
  have hM'_false : taken = false → ∀ x y, M' x y = if x = .inr 0 ∧ y = .inr 1 then 0
      else addUnitBridge B a d (finSumFinEquiv x) (finSumFinEquiv y) := fun ht x y => by
    dsimp only [M', M, pinEdge, Matrix.of_apply]; simp only [ht, Bool.false_eq_true, ↓reduceIte, Equiv.apply_eq_iff_eq]
  have hM'_true : taken = true → ∀ x y, M' x y = if x = .inr 0 then (if y = .inr 1 then 1 else 0)
      else addUnitBridge B a d (finSumFinEquiv x) (finSumFinEquiv y) := fun ht x y => by
    dsimp only [M', M, pinEdge, Matrix.of_apply]; simp only [ht, ↓reduceIte, Equiv.apply_eq_iff_eq]
    split_ifs with hx hy; (subst hx hy; exact addUnitBridge_sum B a d (.inr 0) (.inr 1)); rfl; rfl
  cases ht : taken
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ σ, σ ∉ (Finset.univ : Finset (Equiv.Perm (Fin K))).image (permLift 1) → f σ = 0 :=
      fun σ hnot => by
      by_contra hf_ne; have hfac := hfac_of hf_ne
      have h0 : σ (.inr 0) = .inr 0 := by
        have hnz := hfac (.inr 0); rw [hM'_false ht] at hnz; rcases hs : σ (.inr 0) with _ | b
        · exact absurd (by rw [hs, ite_neg'' (by simp), addUnitBridge_sum]; rfl) hnz
        · fin_cases b; exact rfl; exact absurd (by rw [hs, ite_pos'' ⟨rfl, rfl⟩]) hnz
      have h1 : σ (.inr 1) = .inr 1 := by
        by_contra hne; have hz_ne : σ.symm (.inr 1) ≠ .inr 1 := fun h =>
          hne (by have := congrArg σ h; simp at this; exact this.symm)
        have hnz := hfac (σ.symm (.inr 1)); rw [σ.apply_symm_apply, hM'_false ht] at hnz
        rcases hs : σ.symm (.inr 1) with _ | b
        · apply hnz; rw [hs, ite_neg'' (by simp), addUnitBridge_sum]; rfl
        · fin_cases b; (apply hnz; rw [hs, ite_pos'' ⟨rfl, rfl⟩]); exact hz_ne hs
      obtain ⟨τ, rfl⟩ := exists_sumCongr_of_fix σ h0 h1
      exact hnot (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, by simp [permLift]⟩)
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ _ h => hzero σ h),
      Finset.sum_image (fun _ _ _ _ h => permLift_inj 1 h)]
    refine Finset.sum_congr rfl fun τ _ => ?_; dsimp only [f, permLift]
    rw [one_mul, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, list_finRange_two_prod]
    have hl : (List.finRange K).map (fun k => M' (.inl k) ((Equiv.Perm.sumCongr τ 1) (.inl k))) =
        (List.finRange K).map fun k => B k (τ k) := List.map_congr_left fun k _ => by
      rw [hM'_false ht, ite_neg'' (by simp), Equiv.Perm.sumCongr_apply, Sum.map_inl, addUnitBridge_sum]
    have hm0 : M' (.inr 0) ((Equiv.Perm.sumCongr τ 1) (.inr 0)) = 1 := by
      rw [hM'_false ht, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
        ite_neg'' (by simp), addUnitBridge_sum]; rfl
    have hm1 : M' (.inr 1) ((Equiv.Perm.sumCongr τ 1) (.inr 1)) = 1 := by
      rw [hM'_false ht, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
        ite_neg'' (by simp), addUnitBridge_sum]; rfl
    rw [hl, hm0, hm1, mul_one, mul_one]
  · simp only [↓reduceIte]
    let γ : Equiv.Perm (Fin K ⊕ Fin 2) := Equiv.swap (.inl d) (.inr 1) * Equiv.swap (.inl d) (.inr 0)
    have hγ_sign : Equiv.Perm.sign γ = 1 := by
      rw [show γ = _ from rfl, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp),
        Equiv.Perm.sign_swap (by simp)]; decide
    have hγ_d : γ (.inl d) = .inr 0 := by simp [γ, Equiv.swap_apply_def]
    have hγ_0 : γ (.inr 0) = .inr 1 := by simp [γ]
    have hγ_1 : γ (.inr 1) = .inl d := by simp [γ, Equiv.swap_apply_def]
    have hγ_other : ∀ k : Fin K, k ≠ d → γ (.inl k) = .inl k := fun k hk => by simp [γ, Equiv.swap_apply_def, hk]
    have hzero : ∀ σ, σ ∉ (Finset.univ : Finset (Equiv.Perm (Fin K))).image (permLift γ) → f σ = 0 :=
      fun σ hnot => by
      by_contra hf_ne; have hfac := hfac_of hf_ne
      have h0 : σ (.inr 0) = .inr 1 := by
        have hnz := hfac (.inr 0); rw [hM'_true ht] at hnz; by_contra hne; apply hnz; simp [hne]
      have ha : σ (.inl a) = .inr 0 := by
        have hz_eq : σ.symm (.inr 0) = .inl a := by
          have hnz := hfac (σ.symm (.inr 0)); rw [σ.apply_symm_apply, hM'_true ht] at hnz
          rcases hs : σ.symm (.inr 0) with i | b
          · by_cases hia : i = a; (subst hia; rfl)
            · exfalso; apply hnz; rw [hs, ite_neg'' (by simp), addUnitBridge_sum]; exact ite_neg'' hia
          · exfalso; fin_cases b; (rw [hs] at hnz; simp at hnz)
            · rw [hs, ite_neg'' (by simp), addUnitBridge_sum] at hnz; exact hnz rfl
        rw [← hz_eq, σ.apply_symm_apply]
      have h1 : σ (.inr 1) = .inl d := by
        have hnz := hfac (.inr 1); rw [hM'_true ht, ite_neg'' (by simp)] at hnz
        rcases hs : σ (.inr 1) with j | b
        · by_cases hjd : j = d; (subst hjd; rfl)
          · exfalso; apply hnz; rw [hs, addUnitBridge_sum]; exact ite_neg'' hjd
        · exfalso; fin_cases b; (rw [hs, addUnitBridge_sum] at hnz; exact hnz rfl)
          · exact absurd (Sum.inr.inj (σ.injective (hs.trans h0.symm))) (by decide : ¬ (1 : Fin 2) = 0)
      let σ' := γ⁻¹ * σ
      obtain ⟨τ, hτ⟩ := exists_sumCongr_of_fix σ'
        (by simp [σ', Equiv.Perm.mul_apply, h0, ← hγ_0]) (by simp [σ', Equiv.Perm.mul_apply, h1, ← hγ_1])
      exact hnot (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, by dsimp only [permLift]; rw [← hτ]; simp [σ']⟩)
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ _ h => hzero σ h),
      Finset.sum_image (fun _ _ _ _ h => permLift_inj γ h)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hsign : Equiv.Perm.sign (permLift γ τ) = Equiv.Perm.sign τ := by
      dsimp only [permLift]
      rw [Equiv.Perm.sign_mul, hγ_sign, one_mul, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]
    by_cases had : τ a = d
    · dsimp only [f]; rw [hsign, list_finRange_two_prod]
      have hl : (List.finRange K).map (fun k => M' (.inl k) (permLift γ τ (.inl k))) =
          (List.finRange K).map fun k => forceUnitEdge B a d k (τ k) := List.map_congr_left fun k _ => by
        dsimp only [permLift, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          forceUnitEdge, Matrix.of_apply]
        by_cases hka : k = a
        · subst hka; rw [had, hγ_d, hM'_true ht, ite_neg'' (by simp), addUnitBridge_sum]; simp
        · have hkd : τ k ≠ d := fun h => hka (τ.injective (h.trans had.symm))
          rw [hγ_other (τ k) hkd, hM'_true ht, ite_neg'' (by simp), addUnitBridge_sum]; simp [hka]
      have hm0 : M' (.inr 0) (permLift γ τ (.inr 0)) = 1 := by
        dsimp only [permLift, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply]
        rw [hγ_0, hM'_true ht]; simp
      have hm1 : M' (.inr 1) (permLift γ τ (.inr 1)) = 1 := by
        dsimp only [permLift, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply]
        rw [hγ_1, hM'_true ht, ite_neg'' (by simp), addUnitBridge_sum]; simp
      rw [hl, hm0, hm1, mul_one, mul_one]
    · have hzero_rhs : ((List.finRange K).map fun k => forceUnitEdge B a d k (τ k)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨a, List.mem_finRange a, by simp [forceUnitEdge, had]⟩)
      have hzero_lhs : ((List.finRange K).map fun k => M' (.inl k) (permLift γ τ (.inl k))).prod = 0 := by
        let k' := τ.symm d; have hk' : k' ≠ a := fun h => had (by rw [← h, τ.apply_symm_apply])
        refine List.prod_eq_zero (List.mem_map.mpr ⟨k', List.mem_finRange k', ?_⟩)
        dsimp only [permLift, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
        rw [τ.apply_symm_apply, hγ_d, hM'_true ht, ite_neg'' (by simp), addUnitBridge_sum]; simp [hk']
      dsimp only [f]; rw [hzero_lhs, hzero_rhs, zero_mul, smul_zero, smul_zero]

private theorem pinEdge_addUnitBridge {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d u v : Fin K)
    (hua : u ≠ a) (b : Bool) :
    pinEdge (addUnitBridge B a d) (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) b =
      addUnitBridge (pinEdge B u v b) a d := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  simp only [pinEdge, addUnitBridge, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases x with i | bx <;> rcases y with j | by_
  · cases b <;> simp
  · fin_cases by_; (cases b <;> by_cases hiu : i = u <;> simp [hiu, hua]); cases b <;> simp
  · fin_cases bx <;> cases b <;> simp
  · fin_cases bx <;> fin_cases by_ <;> cases b <;> simp

private theorem forceUnitEdge_addUnitBridge {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ) (a d u v : Fin K)
    (hua : u ≠ a) :
    forceUnitEdge (addUnitBridge B a d) (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) =
      addUnitBridge (forceUnitEdge B u v) a d := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  simp only [forceUnitEdge, addUnitBridge, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases x with i | bx <;> rcases y with j | by_
  · simp
  · fin_cases by_ <;> by_cases hiu : i = u <;> simp [hiu, hua]
  · fin_cases bx <;> simp
  · fin_cases bx <;> fin_cases by_ <;> simp

private theorem forceUnitEdge_pinEdge_comm {K : Nat} (B : Matrix (Fin K) (Fin K) ℤ)
    {a d u v : Fin K} (hau : a ≠ u) (t : Bool) :
    forceUnitEdge (pinEdge B u v t) a d = pinEdge (forceUnitEdge B a d) u v t := by
  ext r c; simp only [forceUnitEdge, pinEdge, Matrix.of_apply]
  by_cases hra : r = a <;> by_cases hru : r = u
  · subst hra; exact absurd hru hau
  · subst hra; cases t <;> simp [hru]
  · subst hru; cases t <;> simp [hra]
  · cases t <;> simp [hra, hru]

/-- Raw `4 × 4` `{0, 1}` core matrix underlying `clauseMat10`. -/
def rawClauseMat4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; 1, 0, 1, 1; 0, 1, 0, 1; 1, 1, 0, 1]

/-- Bläser's `10 × 10` no-double-edge clause gadget obtained from `rawClauseMat4` by adjoining
three disjoint `2`-vertex unit bridges `(0→2)` at `(4,5)`, `(3→0)` at `(6,7)`, and `(2→3)` at
`(8,9)`. -/
def clauseMat10 : Matrix (Fin 10) (Fin 10) ℤ :=
  addUnitBridge (addUnitBridge (addUnitBridge rawClauseMat4 0 2) 3 0) 2 3

/-- Bridge edge `(u_s, v_s)` inside `Fin 10` corresponding to literal slot `s : Fin 3` of a
clause block (`(4,5)`, `(6,7)`, `(8,9)`). -/
def clauseBridgeEdge : Fin 3 → Fin 10 × Fin 10 | 0 => (4, 5) | 1 => (6, 7) | 2 => (8, 9)

/-- Exact `10 × 10` clause gadget determinant: `-1` unless all three literal bridge edges are
forced (`t₀ = t₁ = t₂ = true`), in which case it is `0`. -/
theorem cayleyDet_clauseMat10_pinned (t₀ t₁ t₂ : Bool) :
    cayleyDet (pinEdge (pinEdge (pinEdge clauseMat10 4 5 t₀) 6 7 t₁) 8 9 t₂) =
      if t₀ && t₁ && t₂ then 0 else -1 := by
  let M4 := rawClauseMat4; let M6 := addUnitBridge M4 0 2; let M8 := addUnitBridge M6 3 0
  have h80 : (8 : Fin 10) = @finSumFinEquiv 8 2 (.inr 0) := rfl
  have h91 : (9 : Fin 10) = @finSumFinEquiv 8 2 (.inr 1) := rfl
  have h4_8 : (4 : Fin 10) = @finSumFinEquiv 8 2 (.inl 4) := rfl
  have h5_8 : (5 : Fin 10) = @finSumFinEquiv 8 2 (.inl 5) := rfl
  have h6_8 : (6 : Fin 10) = @finSumFinEquiv 8 2 (.inl 6) := rfl
  have h7_8 : (7 : Fin 10) = @finSumFinEquiv 8 2 (.inl 7) := rfl
  have h_step1 : pinEdge (pinEdge (pinEdge clauseMat10 4 5 t₀) 6 7 t₁) 8 9 t₂ =
      pinEdge (addUnitBridge (pinEdge (pinEdge M8 4 5 t₀) 6 7 t₁) 2 3)
        (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 1)) t₂ := by
    change pinEdge (pinEdge (pinEdge (addUnitBridge M8 2 3) 4 5 t₀) 6 7 t₁) 8 9 t₂ = _
    rw [h4_8, h5_8, h6_8, h7_8, h80, h91, pinEdge_addUnitBridge M8 2 3 4 5 (by decide) t₀,
      pinEdge_addUnitBridge (pinEdge M8 4 5 t₀) 2 3 6 7 (by decide) t₁]
  rw [h_step1, cayleyDet_pinEdge_addUnitBridge _ 2 3 t₂]
  have h60 : (6 : Fin 8) = @finSumFinEquiv 6 2 (.inr 0) := rfl
  have h71 : (7 : Fin 8) = @finSumFinEquiv 6 2 (.inr 1) := rfl
  have h4_6 : (4 : Fin 8) = @finSumFinEquiv 6 2 (.inl 4) := rfl
  have h5_6 : (5 : Fin 8) = @finSumFinEquiv 6 2 (.inl 5) := rfl
  have h2_8 : (2 : Fin 8) = @finSumFinEquiv 6 2 (.inl 2) := rfl
  have h3_8 : (3 : Fin 8) = @finSumFinEquiv 6 2 (.inl 3) := rfl
  have h_step2 :
      (if t₂ then forceUnitEdge (pinEdge (pinEdge M8 4 5 t₀) 6 7 t₁) 2 3
        else pinEdge (pinEdge M8 4 5 t₀) 6 7 t₁) =
      pinEdge (addUnitBridge (pinEdge (if t₂ then forceUnitEdge M6 2 3 else M6) 4 5 t₀) 3 0)
        (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 1)) t₁ := by
    have hp4 : pinEdge (addUnitBridge M6 3 0) 4 5 t₀ = addUnitBridge (pinEdge M6 4 5 t₀) 3 0 := by
      rw [h4_6, h5_6]; exact pinEdge_addUnitBridge M6 3 0 4 5 (by decide) t₀
    have hf4 : forceUnitEdge (pinEdge (addUnitBridge M6 3 0) 4 5 t₀) 2 3 =
        addUnitBridge (pinEdge (forceUnitEdge M6 2 3) 4 5 t₀) 3 0 := by
      rw [hp4, h2_8, h3_8, forceUnitEdge_addUnitBridge _ 3 0 2 3 (by decide),
        forceUnitEdge_pinEdge_comm M6 (by decide) t₀]
    cases t₂
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp4, h60, h71]
    · simp only [↓reduceIte]; rw [forceUnitEdge_pinEdge_comm _ (by decide) t₁, hf4, h60, h71]
  rw [h_step2, cayleyDet_pinEdge_addUnitBridge _ 3 0 t₁]
  have h40 : (4 : Fin 6) = @finSumFinEquiv 4 2 (.inr 0) := rfl
  have h51 : (5 : Fin 6) = @finSumFinEquiv 4 2 (.inr 1) := rfl
  have h3_6 : (3 : Fin 6) = @finSumFinEquiv 4 2 (.inl 3) := rfl
  have h0_6 : (0 : Fin 6) = @finSumFinEquiv 4 2 (.inl 0) := rfl
  have h2_6 : (2 : Fin 6) = @finSumFinEquiv 4 2 (.inl 2) := rfl
  let M4_2 := if t₂ then forceUnitEdge M4 2 3 else M4; let M4_1 := if t₁ then forceUnitEdge M4_2 3 0 else M4_2
  have h_step3 :
      (if t₁ then forceUnitEdge (pinEdge (if t₂ then forceUnitEdge M6 2 3 else M6) 4 5 t₀) 3 0
        else pinEdge (if t₂ then forceUnitEdge M6 2 3 else M6) 4 5 t₀) =
      pinEdge (addUnitBridge M4_1 0 2) (finSumFinEquiv (.inr 0)) (finSumFinEquiv (.inr 1)) t₀ := by
    have h6eq : (if t₂ then forceUnitEdge M6 2 3 else M6) = addUnitBridge M4_2 0 2 := by
      cases t₂; simp [M4_2, M6]
      · simp only [↓reduceIte, M4_2, M6]; rw [h2_6, h3_6, forceUnitEdge_addUnitBridge M4 0 2 2 3 (by decide)]
    rw [h6eq]; cases t₁; simp only [Bool.false_eq_true, ↓reduceIte, M4_1, h40, h51]
    · simp only [↓reduceIte, M4_1]
      rw [forceUnitEdge_pinEdge_comm _ (by decide) t₀, h3_6, h0_6,
        forceUnitEdge_addUnitBridge M4_2 0 2 3 0 (by decide), h40, h51]
  rw [h_step3, cayleyDet_pinEdge_addUnitBridge _ 0 2 t₀, cayleyDet_eq_det, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three]; fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;> decide

/-- General `(1 + 4 * k) × (1 + 4 * k)` Bläser variable selector matrix (`k ≥ 1`) with hub `0`,
true track `1..2k` (`(2k, 0) = -1`), false track `(2k+1)..4k` (`(4k, 0) = -1`), and unit
self-loops on `1..4k`. -/
def selMat (k : Nat) : Matrix (Fin (1 + 4 * k)) (Fin (1 + 4 * k)) ℤ :=
  Matrix.of fun r c =>
    if r = c then (if r.val = 0 then 0 else 1)
    else if r.val = 0 ∧ (c.val = 1 ∨ c.val = 1 + 2 * k) then 1
    else if 1 ≤ r.val ∧ r.val < 2 * k ∧ c.val = r.val + 1 then 1
    else if r.val = 2 * k ∧ c.val = 0 then -1
    else if 1 + 2 * k ≤ r.val ∧ r.val < 4 * k ∧ c.val = r.val + 1 then 1
    else if r.val = 4 * k ∧ c.val = 0 then -1 else 0

/-- Edge on the true track of `selMat k` (`1 + 2s → 2 + 2s`) attached to the `s`-th positive
literal of variable `v`. -/
def selPosEdge (k : Nat) (s : Fin k) : Fin (1 + 4 * k) × Fin (1 + 4 * k) :=
  (⟨1 + 2 * s.val, by have := s.isLt; omega⟩, ⟨2 + 2 * s.val, by have := s.isLt; omega⟩)

/-- Edge on the false track of `selMat k` (`1 + 2k + 2s → 2 + 2k + 2s`) attached to the `s`-th
negative literal of variable `v`. -/
def selNegEdge (k : Nat) (s : Fin k) : Fin (1 + 4 * k) × Fin (1 + 4 * k) :=
  (⟨1 + 2 * k + 2 * s.val, by have := s.isLt; omega⟩, ⟨2 + 2 * k + 2 * s.val, by have := s.isLt; omega⟩)

/-- Apply a list of `(edge, taken)` pins recursively to matrix `B`. -/
def pinEdgeList {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A) :
    List ((Fin K × Fin K) × Bool) → Matrix (Fin K) (Fin K) A
  | [] => B | (e, b) :: rest => pinEdge (pinEdgeList B rest) e.1 e.2 b

/-- Edge-pin list for `selMat k` driven by positive-track pins `b₁` and negative-track pins `b₂`. -/
def selPinPairs (k : Nat) (b₁ b₂ : Fin k → Bool) : List ((Fin (1 + 4 * k) × Fin (1 + 4 * k)) × Bool) :=
  (List.finRange k).flatMap fun s => [(selPosEdge k s, b₁ s), (selNegEdge k s, b₂ s)]

private theorem pinEdgeList_distinct_row {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (L : List ((Fin K × Fin K) × Bool)) {r : Fin K} (hmiss : ∀ x ∈ L, x.1.1 ≠ r) (c : Fin K) :
    pinEdgeList B L r c = B r c := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have hne : r ≠ hd.1.1 := (hmiss hd (List.mem_cons_self)).symm
    have htl : ∀ x ∈ tl, x.1.1 ≠ r := fun x hx => hmiss x (List.mem_cons_of_mem _ hx)
    dsimp only [pinEdgeList, pinEdge, Matrix.of_apply]
    cases hd.2; (simp only [Bool.false_eq_true, ↓reduceIte, hne, false_and]; exact ih htl)
    · simp only [↓reduceIte, hne]; exact ih htl

private theorem pinEdgeList_match_row {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (L : List ((Fin K × Fin K) × Bool)) (hnd : L.Pairwise fun x y => x.1.1 ≠ y.1.1)
    {e : Fin K × Fin K} {b : Bool} (hmem : (e, b) ∈ L) (c : Fin K) :
    pinEdgeList B L e.1 c = if b then (if c = e.2 then B e.1 e.2 else 0) else (if c = e.2 then 0 else B e.1 c) := by
  induction L with
  | nil => simp at hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hnd; rcases List.mem_cons.mp hmem with rfl | htl
    · have htl_val : ∀ y ∈ tl, y.1.1 ≠ e.1 := fun y hy => (hnd.1 y hy).symm
      dsimp only [pinEdgeList, pinEdge, Matrix.of_apply]; rw [pinEdgeList_distinct_row B tl htl_val]
      cases b; simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      · simp only [↓reduceIte]; by_cases hc : c = e.2 <;> simp [hc]
    · have hne : e.1 ≠ hd.1.1 := (hnd.1 (e, b) htl).symm
      dsimp only [pinEdgeList, pinEdge, Matrix.of_apply]; cases hd.2 <;> simp [hne, ih hnd.2 htl]

private theorem selPinPairs_pairwise_rows (k : Nat) (b₁ b₂ : Fin k → Bool) :
    (selPinPairs k b₁ b₂).Pairwise fun x y => x.1.1 ≠ y.1.1 := by
  unfold selPinPairs; rw [List.pairwise_flatMap]; refine ⟨fun s _ => ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨fun h => by have hv := congrArg Fin.val h; dsimp [selPosEdge, selNegEdge] at hv; omega,
      fun _ h => False.elim h⟩
  · refine (List.nodup_finRange k).imp fun {s₁ s₂} hne x hx y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hsne : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      intro h <;> have hv := congrArg Fin.val h <;> dsimp [selPosEdge, selNegEdge] at hv <;> omega

private theorem pinSelMat_row_aux {k : Nat} (b₁ b₂ : Fin k → Bool) {e : Fin (1 + 4 * k) × Fin (1 + 4 * k)}
    (bv : Bool) (hmem : (e, bv) ∈ selPinPairs k b₁ b₂) (hstep : selMat k e.1 e.2 = 1) (hne : e.1.val ≠ e.2.val)
    (hdiag : ∀ j ≠ e.2, selMat k e.1 j = if j.val = e.1.val then 1 else 0) (c : Fin (1 + 4 * k)) :
    pinEdgeList (selMat k) (selPinPairs k b₁ b₂) e.1 c =
      if bv then (if c.val = e.2.val then 1 else 0) else (if c.val = e.1.val then 1 else 0) := by
  rw [pinEdgeList_match_row _ _ (selPinPairs_pairwise_rows k b₁ b₂) hmem]; cases bv
  · simp only [Bool.false_eq_true, ↓reduceIte]; by_cases hc : c = e.2; (subst hc; simp [hne.symm])
    · simp only [hc, ↓reduceIte, hdiag c hc]
  · simp only [↓reduceIte, hstep]; by_cases hc : c = e.2; (subst hc; simp)
    · simp [hc, show c.val ≠ e.2.val from fun h => hc (Fin.ext h)]

private theorem pinSelMat_row_pos {k : Nat} (_hk : 1 ≤ k) (b₁ b₂ : Fin k → Bool) (s : Fin k) (c : Fin (1 + 4 * k)) :
    pinEdgeList (selMat k) (selPinPairs k b₁ b₂) (selPosEdge k s).1 c =
      if b₁ s then (if c.val = 2 + 2 * s.val then 1 else 0) else (if c.val = 1 + 2 * s.val then 1 else 0) :=
  pinSelMat_row_aux b₁ b₂ (b₁ s) (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp⟩)
    (by simp [selMat, selPosEdge]; omega) (by dsimp [selPosEdge]; omega) (fun j hj => by
      have hjv : j.val ≠ 2 + 2 * s.val := fun h => hj (Fin.ext h); have hs := s.isLt
      simp only [selMat, selPosEdge, Matrix.of_apply]; by_cases hself : j.val = 1 + 2 * s.val
      · simp [hself, show (⟨1 + 2 * s.val, by omega⟩ : Fin (1 + 4 * k)) = j from Fin.ext hself.symm]
      · simp [hself, show (⟨1 + 2 * s.val, by omega⟩ : Fin (1 + 4 * k)) ≠ j from
          fun h => hself (congrArg Fin.val h).symm]; omega) c

private theorem pinSelMat_row_neg {k : Nat} (_hk : 1 ≤ k) (b₁ b₂ : Fin k → Bool) (s : Fin k) (c : Fin (1 + 4 * k)) :
    pinEdgeList (selMat k) (selPinPairs k b₁ b₂) (selNegEdge k s).1 c =
      if b₂ s then (if c.val = 2 + 2 * k + 2 * s.val then 1 else 0)
      else (if c.val = 1 + 2 * k + 2 * s.val then 1 else 0) :=
  pinSelMat_row_aux b₁ b₂ (b₂ s) (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by simp⟩)
    (by simp [selMat, selNegEdge]; omega) (by dsimp [selNegEdge]; omega) (fun j hj => by
      have hjv : j.val ≠ 2 + 2 * k + 2 * s.val := fun h => hj (Fin.ext h); have hs := s.isLt
      simp only [selMat, selNegEdge, Matrix.of_apply]; by_cases hself : j.val = 1 + 2 * k + 2 * s.val
      · simp [hself, show (⟨1 + 2 * k + 2 * s.val, by omega⟩ : Fin (1 + 4 * k)) = j from Fin.ext hself.symm]
      · simp [hself, show (⟨1 + 2 * k + 2 * s.val, by omega⟩ : Fin (1 + 4 * k)) ≠ j from
          fun h => hself (congrArg Fin.val h).symm]; omega) c

private def cycleSwaps {N : Nat} (p : Nat → Fin N) : Nat → Equiv.Perm (Fin N)
  | 0 => 1
  | m + 1 => cycleSwaps p m * Equiv.swap (p m) (p (m + 1))

private theorem cycleSwaps_sign {N : Nat} (p : Nat → Fin N) (m : Nat)
    (hne : ∀ r < m, p r ≠ p (r + 1)) :
    Equiv.Perm.sign (cycleSwaps p m) = (-1) ^ m := by
  induction m with
  | zero => simp [cycleSwaps]
  | succ m ih =>
    rw [cycleSwaps, Equiv.Perm.sign_mul,
      ih (fun r hr => hne r (Nat.lt_succ_of_lt hr)),
      Equiv.Perm.sign_swap (hne m (Nat.lt_succ_self m)), pow_succ]

private theorem cycleSwaps_spec {N : Nat} (p : Nat → Fin N) (m : Nat)
    (hinj : ∀ i j, i ≤ m → j ≤ m → p i = p j → i = j) :
    (∀ t < m, cycleSwaps p m (p t) = p (t + 1)) ∧
    cycleSwaps p m (p m) = p 0 ∧
    (∀ z : Fin N, (∀ i ≤ m, z ≠ p i) → cycleSwaps p m z = z) := by
  induction m with
  | zero =>
    exact ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), rfl, fun z _ => rfl⟩
  | succ m ih =>
    obtain ⟨ih_lt, ih_last, ih_out⟩ := ih (fun i j hi hj h => hinj i j (by omega) (by omega) h)
    have hnot_m1 : ∀ i ≤ m, p (m + 1) ≠ p i := fun i hi h => by
      have := hinj (m + 1) i (by omega) (by omega) h; omega
    have hnot_m : ∀ t < m, p t ≠ p m ∧ p t ≠ p (m + 1) := fun t ht =>
      ⟨fun h => by have := hinj t m (by omega) (by omega) h; omega,
       fun h => by have := hinj t (m + 1) (by omega) (by omega) h; omega⟩
    have hm_ne : p m ≠ p (m + 1) := (hnot_m1 m (le_refl _)).symm
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [cycleSwaps, Equiv.Perm.mul_apply]
      by_cases htm : t = m
      · subst htm
        rw [Equiv.swap_apply_left, ih_out (p (t + 1)) hnot_m1]
      · have ht_lt : t < m := by omega
        obtain ⟨h1, h2⟩ := hnot_m t ht_lt
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ih_lt t ht_lt]
    · rw [cycleSwaps, Equiv.Perm.mul_apply, Equiv.swap_apply_right, ih_last]
    · intro z hz
      rw [cycleSwaps, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (hz m (by omega)) (hz (m + 1) (by omega))]
      exact ih_out z (fun i hi => hz i (by omega))

private theorem list_finRange_prod_eq_finset {A : Type*} [CommMonoid A] {m : Nat} (f : Fin m → A) :
    ((List.finRange m).map f).prod = ∏ k : Fin m, f k := by
  rw [← List.prod_toFinset f (List.nodup_finRange m)]
  congr 1
  ext k
  simp

private theorem selMat_apply_zero_true {k : Nat} (_hk : 1 ≤ k) {r c : Fin (1 + 4 * k)}
    (hr1 : 1 ≤ r.val) (hr2k : r.val ≤ 2 * k) (hrc : c.val ≠ r.val)
    (hnext : (r.val < 2 * k → c.val ≠ r.val + 1) ∧ (r.val = 2 * k → c.val ≠ 0)) :
    selMat k r c = 0 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ c := fun h => hrc (congrArg Fin.val h).symm
  rw [ite_neg'' hne]
  split_ifs with g1 g2 g3 g4 g5
  · omega
  · exact absurd g2.2.2 (hnext.1 g2.2.1)
  · exact absurd g3.2 (hnext.2 g3.1)
  · omega
  · omega
  · rfl

private theorem selMat_apply_zero_false {k : Nat} (_hk : 1 ≤ k) {r c : Fin (1 + 4 * k)}
    (hr1 : 1 + 2 * k ≤ r.val) (_hr4k : r.val ≤ 4 * k) (hrc : c.val ≠ r.val)
    (hnext : (r.val < 4 * k → c.val ≠ r.val + 1) ∧ (r.val = 4 * k → c.val ≠ 0)) :
    selMat k r c = 0 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ c := fun h => hrc (congrArg Fin.val h).symm
  rw [ite_neg'' hne]
  split_ifs with g1 g2 g3 g4 g5
  · omega
  · omega
  · omega
  · exact absurd g4.2.2 (hnext.1 g4.2.1)
  · exact absurd g5.2 (hnext.2 g5.1)
  · rfl

private theorem selMat_diag_one {k : Nat} {r : Fin (1 + 4 * k)} (hr0 : r.val ≠ 0) :
    selMat k r r = 1 := by
  dsimp only [selMat, Matrix.of_apply]
  rw [ite_pos'' rfl, ite_neg'' hr0]

private theorem selMat_true_next {k : Nat} {r c : Fin (1 + 4 * k)}
    (hr1 : 1 ≤ r.val) (hr2k : r.val < 2 * k) (hc : c.val = r.val + 1) :
    selMat k r c = 1 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ c := fun h => by have := congrArg Fin.val h; omega
  rw [ite_neg'' hne, ite_neg'' (by omega), ite_pos'' ⟨hr1, hr2k, hc⟩]

private theorem selMat_true_ret {k : Nat} (hk : 1 ≤ k) {r : Fin (1 + 4 * k)} (hr : r.val = 2 * k) :
    selMat k r 0 = -1 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ 0 := fun h => by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
  rw [ite_neg'' hne, ite_neg'' (by omega), ite_neg'' (by omega),
    ite_pos'' ⟨hr, Fin.val_zero _⟩]

private theorem selMat_false_next {k : Nat} {r c : Fin (1 + 4 * k)}
    (hr1 : 1 + 2 * k ≤ r.val) (hr4k : r.val < 4 * k) (hc : c.val = r.val + 1) :
    selMat k r c = 1 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ c := fun h => by have := congrArg Fin.val h; omega
  rw [ite_neg'' hne, ite_neg'' (by omega), ite_neg'' (by omega), ite_neg'' (by omega),
    ite_pos'' ⟨hr1, hr4k, hc⟩]

private theorem selMat_false_ret {k : Nat} (hk : 1 ≤ k) {r : Fin (1 + 4 * k)} (hr : r.val = 4 * k) :
    selMat k r 0 = -1 := by
  dsimp only [selMat, Matrix.of_apply]
  have hne : r ≠ 0 := fun h => by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
  rw [ite_neg'' hne, ite_neg'' (by omega), ite_neg'' (by omega), ite_neg'' (by omega),
    ite_neg'' (by omega), ite_pos'' ⟨hr, Fin.val_zero _⟩]

/-- Exact consistency determinant of `selMat k` (`k ≥ 1`): returns `-1` when one track has all
`true` and the other track has all `false`, and `0` otherwise. -/
theorem cayleyDet_selMat_pinned {k : Nat} (hk : 1 ≤ k) (b₁ b₂ : Fin k → Bool) :
    cayleyDet (pinEdgeList (selMat k) (selPinPairs k b₁ b₂)) =
      if (∀ s, b₁ s = true ∧ b₂ s = false) ∨ (∀ s, b₁ s = false ∧ b₂ s = true)
      then -1 else 0 := by
  let M := pinEdgeList (selMat k) (selPinPairs k b₁ b₂)
  have hrow0 : ∀ c, M 0 c = if c.val = 1 ∨ c.val = 1 + 2 * k then 1 else 0 := fun c => by
    have hmiss : ∀ x ∈ selPinPairs k b₁ b₂, x.1.1 ≠ 0 := by
      intro x hx; rw [selPinPairs, List.mem_flatMap] at hx
      rcases hx with ⟨s, _, hxs⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
      rcases hxs with rfl | rfl <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [selPosEdge, selNegEdge] at hv <;> omega
    dsimp only [M]; rw [pinEdgeList_distinct_row _ _ hmiss]; dsimp only [selMat, Matrix.of_apply]
    by_cases hc0 : c = 0
    · subst hc0; rw [ite_pos'' rfl, ite_pos'' (Fin.val_zero _), ite_neg'' (by simp only [Fin.val_zero]; omega)]
    have hc_ne : (0 : Fin (1 + 4 * k)) ≠ c := fun h => hc0 h.symm
    rw [ite_neg'' hc_ne]; by_cases h1 : c.val = 1 ∨ c.val = 1 + 2 * k
    · rw [ite_pos'' ⟨Fin.val_zero _, h1⟩, ite_pos'' h1]
    · rw [ite_neg'' (fun h => h1 h.2), ite_neg'' h1, ite_neg'' (by simp only [Fin.val_zero]; omega),
        ite_neg'' (by simp only [Fin.val_zero]; omega), ite_neg'' (by simp only [Fin.val_zero]; omega),
        ite_neg'' (by simp only [Fin.val_zero]; omega)]
  have hrow_pos_odd : ∀ s : Fin k, ∀ c, M (selPosEdge k s).1 c =
      if b₁ s then (if c.val = 2 + 2 * s.val then 1 else 0)
      else (if c.val = 1 + 2 * s.val then 1 else 0) := fun s c => pinSelMat_row_pos hk b₁ b₂ s c
  have hrow_neg_odd : ∀ s : Fin k, ∀ c, M (selNegEdge k s).1 c =
      if b₂ s then (if c.val = 2 + 2 * k + 2 * s.val then 1 else 0)
      else (if c.val = 1 + 2 * k + 2 * s.val then 1 else 0) := fun s c => pinSelMat_row_neg hk b₁ b₂ s c
  have hrow_even_unpinned : ∀ r : Fin (1 + 4 * k), r.val ≠ 0 →
      (∀ s : Fin k, r.val ≠ 1 + 2 * s.val) → (∀ s : Fin k, r.val ≠ 1 + 2 * k + 2 * s.val) →
      M r = selMat k r := fun r _ hno1 hno2 => funext fun c =>
    pinEdgeList_distinct_row _ _ (fun x hx => by
      rw [selPinPairs, List.mem_flatMap] at hx; rcases hx with ⟨s, _, hxs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
      rcases hxs with rfl | rfl <;> intro he
      · exact hno1 s (congrArg Fin.val he).symm
      · exact hno2 s (congrArg Fin.val he).symm) c
  let pTrue : Nat → Fin (1 + 4 * k) := fun t => ⟨t % (1 + 4 * k), Nat.mod_lt _ (by omega)⟩
  let pFalse : Nat → Fin (1 + 4 * k) :=
    fun t => if t = 0 then 0 else ⟨(2 * k + t) % (1 + 4 * k), Nat.mod_lt _ (by omega)⟩
  let σTrue := cycleSwaps pTrue (2 * k); let σFalse := cycleSwaps pFalse (2 * k)
  have hpT_val : ∀ t ≤ 2 * k, (pTrue t).val = t := fun t ht => by
    simp [pTrue, Nat.mod_eq_of_lt (by omega : t < 1 + 4 * k)]
  have hpF_val : ∀ t ≤ 2 * k, (pFalse t).val = if t = 0 then 0 else 2 * k + t := fun t ht => by
    by_cases ht0 : t = 0; (simp [pFalse, ht0])
    · simp [pFalse, ht0, Nat.mod_eq_of_lt (by omega : 2 * k + t < 1 + 4 * k)]
  have hT_spec := cycleSwaps_spec pTrue (2 * k) fun i j hi hj h => by
    have hv := congrArg Fin.val h; rw [hpT_val i hi, hpT_val j hj] at hv; exact hv
  have hF_spec := cycleSwaps_spec pFalse (2 * k) fun i j hi hj h => by
    have hv := congrArg Fin.val h; rw [hpF_val i hi, hpF_val j hj] at hv
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
      simp [hi0, hj0] at hv <;> first | exact hi0.trans hj0.symm | omega
  have hT_sign : Equiv.Perm.sign σTrue = 1 := by
    have hs := cycleSwaps_sign pTrue (2 * k) fun r hr h => by
      have hv := congrArg Fin.val h; rw [hpT_val r (by omega), hpT_val (r + 1) (by omega)] at hv; omega
    exact hs.trans (by rw [pow_mul]; simp)
  have hF_sign : Equiv.Perm.sign σFalse = 1 := by
    have hs := cycleSwaps_sign pFalse (2 * k) fun r hr h => by
      have hv := congrArg Fin.val h; rw [hpF_val r (by omega), hpF_val (r + 1) (by omega)] at hv
      by_cases hr0 : r = 0 <;> [rw [ite_pos'' hr0, ite_neg'' (by omega : r + 1 ≠ 0)] at hv;
        rw [ite_neg'' hr0, ite_neg'' (by omega : r + 1 ≠ 0)] at hv] <;> omega
    exact hs.trans (by rw [pow_mul]; simp)
  have hunique : ∀ σ : Equiv.Perm (Fin (1 + 4 * k)), (∀ r : Fin (1 + 4 * k), M r (σ r) ≠ 0) →
      (σ = σTrue ∧ ∀ s, b₁ s = true ∧ b₂ s = false) ∨
      (σ = σFalse ∧ ∀ s, b₁ s = false ∧ b₂ s = true) := fun σ hnz => by
    have h0 : (σ 0).val = 1 ∨ (σ 0).val = 1 + 2 * k := by
      have hz := hnz 0; rw [hrow0] at hz; by_contra hnot; exact hz (ite_neg'' hnot)
    rcases h0 with h01 | h02
    · left
      have hup : ∀ (t : Nat) (_ht : t ≤ 2 * k),
          (σ ⟨t, by omega⟩).val = if t < 2 * k then t + 1 else 0 := fun t ht => by
        induction t with
        | zero => rw [ite_pos'' (by omega : 0 < 2 * k)]; exact h01
        | succ t ih =>
          have ht_lt : t < 2 * k := by omega
          have hprev : (σ ⟨t, by omega⟩).val = t + 1 := by simpa [ht_lt] using ih (by omega)
          have hv_neq : (σ ⟨t + 1, by omega⟩).val ≠ t + 1 := fun h =>
            (σ.injective.ne (by simp [Fin.ext_iff])) (Fin.ext (h.trans hprev.symm))
          have hz := hnz ⟨t + 1, by omega⟩
          by_cases hpar : (t + 1) % 2 = 1
          · let s : Fin k := ⟨t / 2, by omega⟩
            have hs_eq : (⟨t + 1, by omega⟩ : Fin (1 + 4 * k)) = (selPosEdge k s).1 := by
              ext; dsimp [selPosEdge, s]; omega
            rw [hs_eq, hrow_pos_odd s] at hz; cases hb : b₁ s
            · rw [ite_neg'' (by simp [hb])] at hz; by_cases heq : (σ (selPosEdge k s).1).val = 1 + 2 * s.val
              · exfalso; apply hv_neq; dsimp [s] at heq; rw [← hs_eq] at heq; omega
              · exact absurd (ite_neg'' heq) hz
            · rw [ite_pos'' hb] at hz; by_cases heq : (σ (selPosEdge k s).1).val = 2 + 2 * s.val
              · rw [ite_pos'' (by omega : t + 1 < 2 * k), ← hs_eq] at *; dsimp [s] at heq; omega
              · exact absurd (ite_neg'' heq) hz
          · rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
            by_cases hlast : t + 1 = 2 * k
            · have hzero : (σ ⟨t + 1, by omega⟩).val = 0 := by
                by_contra hne0; exact hz (selMat_apply_zero_true hk (by dsimp; omega) (by dsimp; omega)
                  hv_neq ⟨fun h => absurd h (by dsimp; omega), fun _ => hne0⟩)
              rw [ite_neg'' (by omega : ¬ t + 1 < 2 * k), hzero]
            · have hlt2k : t + 1 < 2 * k := by omega
              have hnext : (σ ⟨t + 1, by omega⟩).val = t + 2 := by
                by_contra hne2; exact hz (selMat_apply_zero_true hk (by dsimp; omega) (by dsimp; omega)
                  hv_neq ⟨fun _ => hne2, fun h => absurd h (by dsimp at h; omega)⟩)
              rw [ite_pos'' hlt2k, hnext]
      have hdown : ∀ (m : Nat) (_hm : m < 2 * k), (σ ⟨4 * k - m, by omega⟩).val = 4 * k - m := fun m hm => by
        induction m with
        | zero =>
          have hz := hnz ⟨4 * k, by omega⟩
          rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
          have hne0 : (σ ⟨4 * k, by omega⟩).val ≠ 0 := fun h => by
            have h2k0 : (σ ⟨2 * k, by omega⟩).val = 0 := by simpa using hup (2 * k) (le_refl _)
            have hv := congrArg Fin.val (σ.injective (Fin.ext (h.trans h2k0.symm))); dsimp at hv; omega
          by_contra hnself; exact hz (selMat_apply_zero_false hk (by dsimp; omega) (by dsimp; omega)
            hnself ⟨fun h => absurd h (by dsimp; omega), fun _ => hne0⟩)
        | succ m ih =>
          have hprev := ih (by omega)
          have hv_neq : (σ ⟨4 * k - (m + 1), by omega⟩).val ≠ 4 * k - m := fun h =>
            (σ.injective.ne (by simp [Fin.ext_iff]; omega)) (Fin.ext (h.trans hprev.symm))
          have hz := hnz ⟨4 * k - (m + 1), by omega⟩
          by_cases hpar : (4 * k - (m + 1)) % 2 = 1
          · let s : Fin k := ⟨(4 * k - (m + 1) - (1 + 2 * k)) / 2, by omega⟩
            have hs_eq : (⟨4 * k - (m + 1), by omega⟩ : Fin (1 + 4 * k)) = (selNegEdge k s).1 := by
              ext; dsimp [selNegEdge, s]; omega
            rw [hs_eq, hrow_neg_odd s] at hz; cases hb : b₂ s
            · rw [ite_neg'' (by simp [hb])] at hz; by_contra hne; apply hz
              exact ite_neg'' (fun he => hne (by rw [← hs_eq] at he; dsimp [s] at he; omega))
            · rw [ite_pos'' hb] at hz; exfalso; apply hv_neq; by_contra heq; apply hz
              exact ite_neg'' (fun he => heq (by rw [← hs_eq] at he; dsimp [s] at he; omega))
          · rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
            by_contra hne; exact hz (selMat_apply_zero_false hk (by dsimp; omega) (by dsimp; omega) hne
              ⟨fun _ h2 => hv_neq (by dsimp at h2; omega), fun h => by dsimp at h; omega⟩)
      have hσeq : σ = σTrue := by
        ext r; by_cases hr : r.val ≤ 2 * k
        · have hp : pTrue r.val = r := Fin.ext (hpT_val r.val hr)
          have h1 := hup r.val hr; rw [show (⟨r.val, by omega⟩ : Fin (1 + 4 * k)) = r from rfl] at h1
          by_cases hlt : r.val < 2 * k
          · have hT : σTrue r = pTrue (r.val + 1) := by conv_lhs => rw [← hp]; exact hT_spec.1 r.val hlt
            rw [ite_pos'' hlt] at h1; rw [hT, hpT_val (r.val + 1) (by omega)]; exact h1
          · have hT : σTrue r = pTrue 0 := by conv_lhs => rw [← hp, show r.val = 2 * k by omega]; exact hT_spec.2.1
            rw [ite_neg'' hlt] at h1; rw [hT, hpT_val 0 (by omega)]; exact h1
        · have h1 := hdown (4 * k - r.val) (by omega)
          rw [show (⟨4 * k - (4 * k - r.val), by omega⟩ : Fin (1 + 4 * k)) = r from by ext; dsimp; omega] at h1
          have hmiss : ∀ i ≤ 2 * k, r ≠ pTrue i := fun i hi h => by
            have := congrArg Fin.val h; rw [hpT_val i hi] at this; omega
          rw [hT_spec.2.2 r hmiss]; omega
      refine ⟨hσeq, fun s => ⟨?_, ?_⟩⟩
      · have hs := s.isLt; have hz := hnz (selPosEdge k s).1; rw [hrow_pos_odd s] at hz
        have hval := hup (1 + 2 * s.val) (by omega); rw [ite_pos'' (by omega : 1 + 2 * s.val < 2 * k)] at hval
        rw [show (⟨1 + 2 * s.val, by omega⟩ : Fin (1 + 4 * k)) = (selPosEdge k s).1 from rfl] at hval
        cases hb : b₁ s; exact False.elim (hz (by rw [ite_neg'' (by simp [hb])]; exact ite_neg'' (by omega))); rfl
      · have hs := s.isLt; have hz := hnz (selNegEdge k s).1; rw [hrow_neg_odd s] at hz
        have hval := hdown (4 * k - (1 + 2 * k + 2 * s.val)) (by omega)
        have heq : (⟨4 * k - (4 * k - (1 + 2 * k + 2 * s.val)), by omega⟩ : Fin (1 + 4 * k)) =
            (selNegEdge k s).1 := by ext; dsimp [selNegEdge]; omega
        rw [heq] at hval; cases hb : b₂ s; rfl
        exact False.elim (hz (by rw [ite_pos'' hb]; apply ite_neg''; dsimp [selNegEdge] at hval ⊢; omega))
    · right
      have hup : ∀ (t : Nat) (_ht : t ≤ 2 * k),
          (σ (pFalse t)).val = if t < 2 * k then 2 * k + t + 1 else 0 := fun t ht => by
        induction t with
        | zero => rw [ite_pos'' (by omega : 0 < 2 * k)]; simpa [pFalse, add_comm, add_assoc] using h02
        | succ t ih =>
          have ht_lt : t < 2 * k := by omega
          have hprev : (σ (pFalse t)).val = 2 * k + t + 1 := by simpa [ht_lt] using ih (by omega)
          have hp_eq : pFalse (t + 1) = ⟨2 * k + t + 1, by omega⟩ := by ext; rw [hpF_val (t + 1) ht]; simp [add_assoc]
          have hneq_prev : σ (pFalse (t + 1)) ≠ σ (pFalse t) := σ.injective.ne fun h => by
            have hv := congrArg Fin.val h; rw [hpF_val (t + 1) ht, hpF_val t (by omega)] at hv
            by_cases ht0 : t = 0 <;> simp [ht0] at hv
          have hv_neq : (σ ⟨2 * k + t + 1, by omega⟩).val ≠ 2 * k + t + 1 := fun h =>
            hneq_prev (Fin.ext (by rw [hp_eq]; exact h.trans hprev.symm))
          have hz := hnz ⟨2 * k + t + 1, by omega⟩; rw [hp_eq]
          by_cases hpar : t % 2 = 0
          · let s : Fin k := ⟨t / 2, by omega⟩
            have hs_eq : (⟨2 * k + t + 1, by omega⟩ : Fin (1 + 4 * k)) = (selNegEdge k s).1 := by
              ext; dsimp [selNegEdge, s]; omega
            rw [hs_eq, hrow_neg_odd s] at hz; cases hb : b₂ s
            · rw [ite_neg'' (by simp [hb])] at hz; exfalso; apply hv_neq
              have h1 : (σ (selNegEdge k s).1).val = 1 + 2 * k + 2 * s.val := by
                by_contra h0; exact absurd (ite_neg'' h0) hz
              rw [← hs_eq] at h1; dsimp [s] at h1; omega
            · rw [ite_pos'' hb] at hz
              have h1 : (σ (selNegEdge k s).1).val = 2 + 2 * k + 2 * s.val := by
                by_contra h0; exact absurd (ite_neg'' h0) hz
              rw [← hs_eq] at h1; dsimp [s] at h1; rw [ite_pos'' (by omega : t + 1 < 2 * k)]; omega
          · rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
            by_cases hlast : t + 1 = 2 * k
            · have hzero : (σ ⟨2 * k + t + 1, by omega⟩).val = 0 := by
                by_contra hne0; exact hz (selMat_apply_zero_false hk (by dsimp; omega) (by dsimp; omega)
                  hv_neq ⟨fun h => absurd h (by dsimp at h; omega), fun _ => hne0⟩)
              rw [ite_neg'' (by omega : ¬ t + 1 < 2 * k), hzero]
            · have hlt2k : t + 1 < 2 * k := by omega
              have hnext : (σ ⟨2 * k + t + 1, by omega⟩).val = 2 * k + t + 2 := by
                by_contra hne2; exact hz (selMat_apply_zero_false hk (by dsimp; omega) (by dsimp; omega)
                  hv_neq ⟨fun _ h => hne2 (by dsimp at h; omega), fun h => absurd h (by dsimp at h; omega)⟩)
              rw [ite_pos'' hlt2k, hnext]; omega
      have hdown : ∀ (m : Nat) (_hm : m < 2 * k), (σ ⟨2 * k - m, by omega⟩).val = 2 * k - m := fun m hm => by
        induction m with
        | zero =>
          have hz := hnz ⟨2 * k, by omega⟩
          rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
          have hne0 : (σ ⟨2 * k, by omega⟩).val ≠ 0 := fun h => by
            have h4k0 : (σ (pFalse (2 * k))).val = 0 := by simpa using hup (2 * k) (le_refl _)
            have hp4k : pFalse (2 * k) = ⟨4 * k, by omega⟩ := by
              ext; dsimp; rw [hpF_val (2 * k) (le_refl _), ite_neg'' (by omega : 2 * k ≠ 0)]; omega
            rw [hp4k] at h4k0; have hv := congrArg Fin.val (σ.injective (Fin.ext (h.trans h4k0.symm)))
            dsimp at hv; omega
          by_contra hnself; exact hz (selMat_apply_zero_true hk (by dsimp; omega) (by dsimp; omega)
            hnself ⟨fun h => absurd h (by dsimp at h; omega), fun _ => hne0⟩)
        | succ m ih =>
          have hprev := ih (by omega)
          have hv_neq : (σ ⟨2 * k - (m + 1), by omega⟩).val ≠ 2 * k - m := fun h =>
            (σ.injective.ne (by simp [Fin.ext_iff]; omega)) (Fin.ext (h.trans hprev.symm))
          have hz := hnz ⟨2 * k - (m + 1), by omega⟩
          by_cases hpar : (2 * k - (m + 1)) % 2 = 1
          · let s : Fin k := ⟨(2 * k - (m + 1) - 1) / 2, by omega⟩
            have hs_eq : (⟨2 * k - (m + 1), by omega⟩ : Fin (1 + 4 * k)) = (selPosEdge k s).1 := by
              ext; dsimp [selPosEdge, s]; omega
            rw [hs_eq, hrow_pos_odd s] at hz; cases hb : b₁ s
            · rw [ite_neg'' (by simp [hb])] at hz; by_contra hne; apply hz
              exact ite_neg'' (fun he => hne (by rw [← hs_eq] at he; dsimp [s] at he; omega))
            · rw [ite_pos'' hb] at hz; exfalso; apply hv_neq; by_contra heq; apply hz
              exact ite_neg'' (fun he => heq (by rw [← hs_eq] at he; dsimp [s] at he; omega))
          · rw [hrow_even_unpinned _ (by dsimp; omega) (fun s => by dsimp; omega) (fun s => by dsimp; omega)] at hz
            by_contra hne; exact hz (selMat_apply_zero_true hk (by dsimp; omega) (by dsimp; omega) hne
              ⟨fun _ h2 => hv_neq (by dsimp at h2; omega), fun h => by dsimp at h; omega⟩)
      have hσeq : σ = σFalse := by
        ext r; by_cases hr : r.val = 0 ∨ 2 * k < r.val
        · rcases hr with hr0 | hrgt
          · rw [show r = 0 from Fin.ext hr0]
            conv_rhs => rw [show (0 : Fin (1 + 4 * k)) = pFalse 0 from rfl, hF_spec.1 0 (by omega)]
            rw [hpF_val 1 (by omega), ite_neg'' (by omega : 1 ≠ 0), h02]; omega
          · let t := r.val - 2 * k; have ht_le : t ≤ 2 * k := by omega
            have hp : r = pFalse t := by ext; rw [hpF_val t ht_le, ite_neg'' (show t ≠ 0 by omega)]; omega
            have h1 := hup t ht_le; (conv_lhs => rw [hp]); (conv_rhs => rw [hp])
            by_cases hlt : t < 2 * k
            · rw [ite_pos'' hlt] at h1
              rw [hF_spec.1 t hlt, hpF_val (t + 1) (by omega), ite_neg'' (by omega : t + 1 ≠ 0)]; omega
            · have hteq : t = 2 * k := by omega
              rw [ite_neg'' hlt] at h1; rw [hteq, hF_spec.2.1, hpF_val 0 (by omega)]; simpa [hteq] using h1
        · have h1 := hdown (2 * k - r.val) (by omega)
          rw [show (⟨2 * k - (2 * k - r.val), by omega⟩ : Fin (1 + 4 * k)) = r from by ext; dsimp; omega] at h1
          have hmiss : ∀ i ≤ 2 * k, r ≠ pFalse i := fun i hi h => by
            have hv := congrArg Fin.val h; rw [hpF_val i hi] at hv
            by_cases hi0 : i = 0; (rw [ite_pos'' hi0] at hv; omega); (rw [ite_neg'' hi0] at hv; omega)
          rw [hF_spec.2.2 r hmiss]; omega
      refine ⟨hσeq, fun s => ⟨?_, ?_⟩⟩
      · have hs := s.isLt; have hz := hnz (selPosEdge k s).1; rw [hrow_pos_odd s] at hz
        have hval := hdown (2 * k - (1 + 2 * s.val)) (by omega)
        have heq : (⟨2 * k - (2 * k - (1 + 2 * s.val)), by omega⟩ : Fin (1 + 4 * k)) =
            (selPosEdge k s).1 := by ext; dsimp [selPosEdge]; omega
        rw [heq] at hval; cases hb : b₁ s; rfl
        exact False.elim (hz (by rw [ite_pos'' hb]; apply ite_neg''; dsimp [selPosEdge] at hval ⊢; omega))
      · have hs := s.isLt; have hz := hnz (selNegEdge k s).1; rw [hrow_neg_odd s] at hz
        have hval := hup (1 + 2 * s.val) (by omega)
        have heq : pFalse (1 + 2 * s.val) = (selNegEdge k s).1 := by
          ext; rw [hpF_val (1 + 2 * s.val) (by omega), ite_neg'' (by omega)]; dsimp [selNegEdge]; omega
        rw [heq, ite_pos'' (by omega : 1 + 2 * s.val < 2 * k)] at hval; cases hb : b₂ s
        exact False.elim (hz (by rw [ite_neg'' (by simp [hb])]; apply ite_neg''; dsimp [selNegEdge] at hval ⊢; omega))
        rfl
  have hprodTrue : (∀ s, b₁ s = true ∧ b₂ s = false) → (Equiv.Perm.sign σTrue : ℤ) •
      ((List.finRange (1 + 4 * k)).map fun r => M r (σTrue r)).prod = -1 := fun hall => by
    rw [hT_sign, Units.val_one, one_smul]
    have hl : (List.finRange (1 + 4 * k)).map (fun r => M r (σTrue r)) =
        (List.finRange (1 + 4 * k)).map fun r => if r.val = 2 * k then (-1 : ℤ) else 1 :=
      List.map_congr_left fun r _ => by
        by_cases hr : r.val ≤ 2 * k
        · have hp : r = pTrue r.val := Fin.ext (hpT_val r.val hr).symm
          by_cases hlast : r.val = 2 * k
          · have hσ : σTrue r = 0 := by rw [hp, hlast, hT_spec.2.1]; ext; simp [hpT_val 0 (by omega)]
            rw [hσ, congrFun (hrow_even_unpinned r (by omega) (fun s => by omega) (fun s => by omega)) 0,
              selMat_true_ret hk hlast, ite_pos'' hlast]
          · have hlt : r.val < 2 * k := by omega
            have hσ : σTrue r = ⟨r.val + 1, by omega⟩ := by
              ext; dsimp; rw [show σTrue r = pTrue (r.val + 1) from by conv_lhs => rw [hp]; exact hT_spec.1 r.val hlt,
                hpT_val (r.val + 1) (by omega)]
            rw [hσ, ite_neg'' hlast]
            by_cases hr0 : r.val = 0
            · rw [show M r ⟨r.val + 1, by omega⟩ = M 0 ⟨r.val + 1, by omega⟩ from
                congrArg (fun x => M x _) (Fin.ext hr0), hrow0]; exact ite_pos'' (Or.inl (by dsimp; omega))
            · by_cases hpar : r.val % 2 = 1
              · let s : Fin k := ⟨(r.val - 1) / 2, by omega⟩
                have hrs : r = (selPosEdge k s).1 := by ext; dsimp [selPosEdge, s]; omega
                rw [show M r ⟨r.val + 1, by omega⟩ = M (selPosEdge k s).1 ⟨r.val + 1, by omega⟩ from
                  congrArg (fun x => M x _) hrs, hrow_pos_odd s, ite_pos'' (hall s).1]
                exact ite_pos'' (by dsimp [s]; omega)
              · rw [congrFun (hrow_even_unpinned r hr0 (fun s => by omega) (fun s => by omega)) _,
                  selMat_true_next (by omega) hlt rfl]
        · have hmiss : ∀ i ≤ 2 * k, r ≠ pTrue i := fun i hi h => by
            have := congrArg Fin.val h; rw [hpT_val i hi] at this; omega
          rw [hT_spec.2.2 r hmiss, ite_neg'' (by omega : r.val ≠ 2 * k)]
          by_cases hpar : (r.val - (1 + 2 * k)) % 2 = 0
          · let s : Fin k := ⟨(r.val - (1 + 2 * k)) / 2, by omega⟩
            have hrs : r = (selNegEdge k s).1 := by ext; dsimp [selNegEdge, s]; omega
            rw [show M r r = M (selNegEdge k s).1 r from congrArg (fun x => M x r) hrs, hrow_neg_odd s,
              ite_neg'' (by simp [(hall s).2])]; exact ite_pos'' (by rw [hrs]; rfl)
          · rw [congrFun (hrow_even_unpinned r (by omega) (fun s => by omega) (fun s => by omega)) r,
              selMat_diag_one (by omega)]
    rw [hl, list_finRange_prod_eq_finset, Finset.prod_eq_single ⟨2 * k, by omega⟩]
    · simp
    · intro b _ hb; exact ite_neg'' (fun h => hb (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprodFalse : (∀ s, b₁ s = false ∧ b₂ s = true) → (Equiv.Perm.sign σFalse : ℤ) •
      ((List.finRange (1 + 4 * k)).map fun r => M r (σFalse r)).prod = -1 := fun hall => by
    rw [hF_sign, Units.val_one, one_smul]
    have hl : (List.finRange (1 + 4 * k)).map (fun r => M r (σFalse r)) =
        (List.finRange (1 + 4 * k)).map fun r => if r.val = 4 * k then (-1 : ℤ) else 1 :=
      List.map_congr_left fun r _ => by
        by_cases hr : r.val = 0 ∨ 2 * k < r.val
        · rcases hr with hr0 | hrgt
          · have hσ : σFalse 0 = ⟨2 * k + 1, by omega⟩ := by
              rw [show (0 : Fin (1 + 4 * k)) = pFalse 0 from rfl, hF_spec.1 0 (by omega)]
              ext; simp [hpF_val 1 (by omega)]
            rw [show r = 0 from Fin.ext hr0, hσ, hrow0, ite_pos'' (Or.inr (by dsimp; omega)),
              ite_neg'' (by simp only [Fin.val_zero]; omega)]
          · let t := r.val - 2 * k
            have hp : r = pFalse t := by ext; rw [hpF_val t (by omega), ite_neg'' (show t ≠ 0 by omega)]; omega
            by_cases hlast : r.val = 4 * k
            · have hσ : σFalse r = 0 := by rw [hp, show t = 2 * k by omega, hF_spec.2.1]; rfl
              rw [hσ, congrFun (hrow_even_unpinned r (by omega) (fun s => by omega) (fun s => by omega)) 0,
                selMat_false_ret hk hlast, ite_pos'' hlast]
            · have hlt : t < 2 * k := by omega
              have hσ : σFalse r = ⟨r.val + 1, by omega⟩ := by
                ext; dsimp; rw [show σFalse r = pFalse (t + 1) from by rw [hp, hF_spec.1 t hlt],
                  hpF_val (t + 1) (by omega), ite_neg'' (by omega : t + 1 ≠ 0)]; dsimp [t]; omega
              rw [hσ, ite_neg'' hlast]
              by_cases hpar : (r.val - (1 + 2 * k)) % 2 = 0
              · let s : Fin k := ⟨(r.val - (1 + 2 * k)) / 2, by omega⟩
                have hrs : r = (selNegEdge k s).1 := by ext; dsimp [selNegEdge, s]; omega
                rw [show M r ⟨r.val + 1, by omega⟩ = M (selNegEdge k s).1 ⟨r.val + 1, by omega⟩ from
                  congrArg (fun x => M x _) hrs, hrow_neg_odd s, ite_pos'' (hall s).2]
                exact ite_pos'' (by dsimp [s]; omega)
              · rw [congrFun (hrow_even_unpinned r (by omega) (fun s => by omega) (fun s => by omega)) _,
                  selMat_false_next (by omega) (by omega) rfl]
        · have hmiss : ∀ i ≤ 2 * k, r ≠ pFalse i := fun i hi h => by
            have hv := congrArg Fin.val h; rw [hpF_val i hi] at hv
            by_cases hi0 : i = 0; (rw [ite_pos'' hi0] at hv; omega); (rw [ite_neg'' hi0] at hv; omega)
          rw [hF_spec.2.2 r hmiss, ite_neg'' (by omega : r.val ≠ 4 * k)]
          by_cases hpar : r.val % 2 = 1
          · let s : Fin k := ⟨(r.val - 1) / 2, by omega⟩
            have hrs : r = (selPosEdge k s).1 := by ext; dsimp [selPosEdge, s]; omega
            rw [show M r r = M (selPosEdge k s).1 r from congrArg (fun x => M x r) hrs, hrow_pos_odd s,
              ite_neg'' (by simp [(hall s).1])]; exact ite_pos'' (by rw [hrs]; rfl)
          · rw [congrFun (hrow_even_unpinned r (by omega) (fun s => by omega) (fun s => by omega)) r,
              selMat_diag_one (by omega)]
    rw [hl, list_finRange_prod_eq_finset, Finset.prod_eq_single ⟨4 * k, by omega⟩]
    · simp
    · intro b _ hb; exact ite_neg'' (fun h => hb (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hperm_zero : ∀ (σ : Equiv.Perm (Fin (1 + 4 * k)))
      (hf : (∀ s, b₁ s = true ∧ b₂ s = false) → σ ≠ σTrue) (hg : (∀ s, b₁ s = false ∧ b₂ s = true) → σ ≠ σFalse),
      (Equiv.Perm.sign σ : ℤ) • ((List.finRange (1 + 4 * k)).map fun r => M r (σ r)).prod = 0 := fun σ hf hg => by
    by_contra hz
    have hfac : ∀ r, M r (σ r) ≠ 0 := fun r hr =>
      hz <| by rw [List.prod_eq_zero (List.mem_map.mpr ⟨r, List.mem_finRange r, hr⟩), smul_zero]
    rcases hunique σ hfac with ⟨rfl, h1⟩ | ⟨rfl, h2⟩; exact hf h1 rfl; exact hg h2 rfl
  unfold cayleyDet
  change ∑ σ : Equiv.Perm (Fin (1 + 4 * k)),
      (Equiv.Perm.sign σ : ℤ) • ((List.finRange (1 + 4 * k)).map fun r => M r (σ r)).prod = _
  by_cases h1 : ∀ s, b₁ s = true ∧ b₂ s = false
  · have hnot2 : ¬ ∀ s, b₁ s = false ∧ b₂ s = true := fun h => by
      have a := (h1 ⟨0, hk⟩).1; have b := (h ⟨0, hk⟩).1; rw [a] at b; cases b
    rw [ite_pos'' (Or.inl h1), Finset.sum_eq_single σTrue]; exact hprodTrue h1
    · exact fun σ _ hne => hperm_zero σ (fun _ => hne) (fun h => absurd h hnot2)
    · exact fun h => absurd (Finset.mem_univ _) h
  · by_cases h2 : ∀ s, b₁ s = false ∧ b₂ s = true
    · rw [ite_pos'' (Or.inr h2), Finset.sum_eq_single σFalse]; exact hprodFalse h2
      · exact fun σ _ hne => hperm_zero σ (fun h => absurd h h1) (fun _ => hne)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [ite_neg'' (fun h => h.elim h1 h2)]
      exact Finset.sum_eq_zero fun σ _ => hperm_zero σ (fun h => absurd h h1) (fun h => absurd h h2)

/-- Block-diagonal stacking of two square matrices `M₁` (`n₁ × n₁`) and `M₂` (`n₂ × n₂`) over any
associative ring `A`. -/
def blockDiag {A : Type*} [Zero A] {n₁ n₂ : Nat}
    (M₁ : Matrix (Fin n₁) (Fin n₁) A) (M₂ : Matrix (Fin n₂) (Fin n₂) A) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) A :=
  Matrix.of fun r c => match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl i, .inl j => M₁ i j | .inr i, .inr j => M₂ i j | _, _ => 0

private theorem exists_sumCongr_pair_of_left {n₁ n₂ : Nat} (σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂))
    (hleft : ∀ i : Fin n₁, ∃ j : Fin n₁, σ (.inl i) = .inl j) :
    ∃ p : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂), Equiv.Perm.sumCongr p.1 p.2 = σ := by
  classical
  let q : Fin n₁ → Fin n₁ := fun i => (hleft i).choose
  have hq : ∀ i, σ (.inl i) = .inl (q i) := fun i => (hleft i).choose_spec
  have hq_inj : Function.Injective q := fun _ _ h => Sum.inl.inj (σ.injective (by rw [hq _, hq _, h]))
  have hq_surj : Function.Surjective q := fun y => by
    have huniv : Finset.univ.image q = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective Finset.univ hq_inj, Finset.card_univ])
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ y); exact ⟨x, hx⟩
  let p₁ : Equiv.Perm (Fin n₁) := Equiv.ofBijective q ⟨hq_inj, hq_surj⟩
  have hright : ∀ i : Fin n₂, ∃ j : Fin n₂, σ (.inr i) = .inr j := fun i => by
    rcases hs : σ (.inr i) with j | j
    · obtain ⟨i', hi'⟩ := p₁.surjective j
      exact False.elim (Sum.inl_ne_inr (σ.injective ((hq i' ▸ congrArg Sum.inl hi').symm ▸ hs.symm)))
    · exact ⟨j, rfl⟩
  let r : Fin n₂ → Fin n₂ := fun i => (hright i).choose
  have hr : ∀ i, σ (.inr i) = .inr (r i) := fun i => (hright i).choose_spec
  have hr_inj : Function.Injective r := fun _ _ h => Sum.inr.inj (σ.injective (by rw [hr _, hr _, h]))
  have hr_surj : Function.Surjective r := fun y => by
    have huniv : Finset.univ.image r = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective Finset.univ hr_inj, Finset.card_univ])
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ y); exact ⟨x, hx⟩
  refine ⟨(p₁, Equiv.ofBijective r ⟨hr_inj, hr_surj⟩), Equiv.ext fun x => ?_⟩
  rcases x with i | i; exact (hq i).symm; exact (hr i).symm

/-- Noncommutative Cayley determinant of a `2 × 2` block-diagonal matrix equals `cayleyDet M₁ *
cayleyDet M₂` in every associative ring `A` (`[Ring A]`). -/
theorem cayleyDet_blockDiag {A : Type*} [Ring A] {n₁ n₂ : Nat}
    (M₁ : Matrix (Fin n₁) (Fin n₁) A) (M₂ : Matrix (Fin n₂) (Fin n₂) A) :
    cayleyDet (blockDiag M₁ M₂) = cayleyDet M₁ * cayleyDet M₂ := by
  rw [cayleyDet_eq_sum_finSum (blockDiag M₁ M₂)]
  let emb : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) → Equiv.Perm (Fin n₁ ⊕ Fin n₂) :=
    fun p => Equiv.Perm.sumCongr p.1 p.2
  have hemb_inj : Function.Injective emb := fun _ _ h => Prod.ext
    (Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun h (.inl i)))
    (Equiv.ext fun j => Sum.inr.inj (Equiv.congr_fun h (.inr j)))
  let f : Equiv.Perm (Fin n₁ ⊕ Fin n₂) → A := fun σ => (Equiv.Perm.sign σ : ℤ) •
    (((List.finRange n₁).map fun k => blockDiag M₁ M₂ (finSumFinEquiv (.inl k)) (finSumFinEquiv (σ (.inl k)))).prod *
     ((List.finRange n₂).map fun a => blockDiag M₁ M₂ (finSumFinEquiv (.inr a)) (finSumFinEquiv (σ (.inr a)))).prod)
  change ∑ σ : Equiv.Perm (Fin n₁ ⊕ Fin n₂), f σ = _
  have hzero : ∀ σ, σ ∉ (Finset.univ : Finset _).image emb → f σ = 0 := fun σ hnot => by
    by_contra hf_ne
    have hleft : ∀ i : Fin n₁, ∃ j : Fin n₁, σ (.inl i) = .inl j := fun i => by
      rcases hs : σ (.inl i) with j | _
      · exact ⟨j, rfl⟩
      · exfalso; apply hf_ne; dsimp only [f]
        have hmem : 0 ∈ (List.finRange n₁).map fun k =>
            blockDiag M₁ M₂ (finSumFinEquiv (.inl k)) (finSumFinEquiv (σ (.inl k))) :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [blockDiag, hs]⟩
        rw [List.prod_eq_zero hmem, zero_mul, smul_zero]
    obtain ⟨p, hp⟩ := exists_sumCongr_pair_of_left σ hleft; exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ _ h => hzero σ h),
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Fintype.sum_prod_type]
  have hterm : ∀ (p₁ : Equiv.Perm (Fin n₁)) (p₂ : Equiv.Perm (Fin n₂)), f (emb (p₁, p₂)) =
      ((Equiv.Perm.sign p₁ : ℤ) • ((List.finRange n₁).map fun i => M₁ i (p₁ i)).prod) *
      ((Equiv.Perm.sign p₂ : ℤ) • ((List.finRange n₂).map fun j => M₂ j (p₂ j)).prod) := fun p₁ p₂ => by
    have hl1 : (List.finRange n₁).map (fun k => blockDiag M₁ M₂ (finSumFinEquiv (.inl k))
        (finSumFinEquiv ((Equiv.Perm.sumCongr p₁ p₂) (.inl k)))) =
        (List.finRange n₁).map fun i => M₁ i (p₁ i) := List.map_congr_left fun k _ => by simp [blockDiag]
    have hl2 : (List.finRange n₂).map (fun a => blockDiag M₁ M₂ (finSumFinEquiv (.inr a))
        (finSumFinEquiv ((Equiv.Perm.sumCongr p₁ p₂) (.inr a)))) =
        (List.finRange n₂).map fun j => M₂ j (p₂ j) := List.map_congr_left fun a _ => by simp [blockDiag]
    dsimp only [f, emb]
    rw [hl1, hl2, Equiv.Perm.sign_sumCongr, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]
  simp_rw [hterm, ← Finset.sum_mul_sum]; rfl

/-- Variable-dimension matrix block over `A`. -/
abbrev MatBlock (A : Type*) := Σ n : Nat, Matrix (Fin n) (Fin n) A

/-- Total dimension of a list of square blocks `Ms : List (MatBlock A)`. -/
def stackDim {A : Type*} : List (MatBlock A) → Nat | [] => 0 | b :: bs => b.1 + stackDim bs

/-- Block-diagonal concatenation of `Ms : List (MatBlock A)`. -/
def stackMatList {A : Type*} [Zero A] :
    (Ms : List (MatBlock A)) → Matrix (Fin (stackDim Ms)) (Fin (stackDim Ms)) A
  | [] => Matrix.of fun i _ => i.elim0 | b :: bs => blockDiag b.2 (stackMatList bs)

/-- Multiplicativity of `cayleyDet` across `stackMatList` over every associative ring `A`. -/
theorem cayleyDet_stackMatList {A : Type*} [Ring A] (Ms : List (MatBlock A)) :
    cayleyDet (stackMatList Ms) = (Ms.map fun b => cayleyDet b.2).prod := by
  induction Ms with
  | nil =>
    change cayleyDet (Matrix.of (fun (i : Fin 0) (_ : Fin 0) => i.elim0) : Matrix (Fin 0) (Fin 0) A) =
      (([] : List (MatBlock A)).map fun b => cayleyDet b.2).prod
    unfold cayleyDet; rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
    · rw [Equiv.Perm.sign_one, Units.val_one, one_smul, List.finRange_zero,
        List.map_nil, List.prod_nil, List.map_nil, List.prod_nil]
    · exact fun x _ hx => absurd (Subsingleton.elim x 1) hx
    · exact fun h => absurd (Finset.mem_univ _) h
  | cons b bs ih =>
    dsimp only [stackMatList, List.map_cons, List.prod_cons, stackDim]; rw [cayleyDet_blockDiag, ih]; rfl

end BaseGadgets

/-! ## Section 3: Universal Noncommutative `eqCore` Splicing -/

section NoncommSplicing

/-- Bläser's `3 × 3` equality core matrix `eqCore p q r s` over an associative ring `A`, whose
determinant equals `p * (r * q - q * r) * s` (`cayleyDet_eqCore`) and whose four `2 × 2` crossing
minors vanish identically in row order even in characteristic `2`. -/
def eqCore {A : Type*} [Ring A] (p q r s : A) : Matrix (Fin 3) (Fin 3) A :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => p * q | 0, 1 => p | 0, 2 => p * r
    | 1, 0 => q     | 1, 1 => 1 | 1, 2 => r
    | 2, 0 => q * s | 2, 1 => s | 2, 2 => r * s

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

private def permFin3Fun : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 1 2 | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2 | 4 => Equiv.swap 1 2 * Equiv.swap 0 1 | 5 => Equiv.swap 0 2

private def permFin3Inv (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  match (σ 0).val, (σ 1).val with | 0, 1 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | _, 0 => 4 | _, _ => 5

private theorem permFin3Equiv_right_inv (σ : Equiv.Perm (Fin 3)) : permFin3Fun (permFin3Inv σ) = σ := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;> rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) h01 | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (refine Equiv.ext fun x => ?_; dsimp only [permFin3Inv]; rw [h0, h1]
       rcases fin3_cases x with rfl | rfl | rfl <;> [rw [h0]; rw [h1]; rw [h2]] <;> decide)

private theorem sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) + f (Equiv.swap 0 2) := by
  let e : Fin 6 ≃ Equiv.Perm (Fin 3) :=
    ⟨permFin3Fun, permFin3Inv, fun i => by fin_cases i <;> decide, permFin3Equiv_right_inv⟩
  rw [← Fintype.sum_equiv e (fun i => f (permFin3Fun i)) f (fun _ => rfl), Fin.sum_univ_six]
  simp only [permFin3Fun, add_assoc]

/-- Exact row-ordered Cayley determinant of `eqCore p q r s` in any associative ring `A`:
`cayleyDet (eqCore p q r s) = p * (r * q - q * r) * s`. -/
theorem cayleyDet_eqCore {A : Type*} [Ring A] (p q r s : A) :
    cayleyDet (eqCore p q r s) = p * (r * q - q * r) * s := by
  unfold cayleyDet; rw [sum_perm_fin3]
  have hs0 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) = 1 := rfl
  have hs1 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) = -1 := by rw [Equiv.Perm.sign_swap (by decide)]; rfl
  have hs2 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 := by rw [Equiv.Perm.sign_swap (by decide)]; rfl
  have hs3 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : ℤ) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  have hs4 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : ℤ) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  have hs5 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) = -1 := by rw [Equiv.Perm.sign_swap (by decide)]; rfl
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  have ha : (Equiv.swap (1 : Fin 3) 2 0 = 0) ∧ (Equiv.swap (1 : Fin 3) 2 1 = 2) ∧
      (Equiv.swap (1 : Fin 3) 2 2 = 1) := by decide
  have hb : (Equiv.swap (0 : Fin 3) 1 0 = 1) ∧ (Equiv.swap (0 : Fin 3) 1 1 = 0) ∧
      (Equiv.swap (0 : Fin 3) 1 2 = 2) := by decide
  have hc : (Equiv.swap (0 : Fin 3) 2 0 = 2) ∧ (Equiv.swap (0 : Fin 3) 2 1 = 1) ∧
      (Equiv.swap (0 : Fin 3) 2 2 = 0) := by decide
  simp only [hs0, hs1, hs2, hs3, hs4, hs5, hfin3, one_smul, neg_smul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, eqCore,
    Matrix.of_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hc.1, hc.2.1, hc.2.2]
  noncomm_ring

/-- Structural invariants required of a `3 × 3` equality core matrix `C` for universal
noncommutative splicing (`C 1 1 = 1` plus vanishing of all four row-ordered `2 × 2` crossing
minors). -/
def IsEqCoreMatrix {A : Type*} [Ring A] (C : Matrix (Fin 3) (Fin 3) A) : Prop :=
  C 1 1 = 1 ∧ C 1 1 * C 2 2 = C 1 2 * C 2 1 ∧ C 0 1 * C 1 2 = C 0 2 * C 1 1 ∧
  C 1 0 * C 2 1 = C 1 1 * C 2 0 ∧ C 0 0 * C 1 1 = C 0 1 * C 1 0

/-- Every `eqCore p q r s` satisfies `IsEqCoreMatrix`. -/
theorem isEqCoreMatrix_eqCore {A : Type*} [Ring A] (p q r s : A) : IsEqCoreMatrix (eqCore p q r s) :=
  ⟨rfl, by simp [eqCore], by simp [eqCore], by simp [eqCore], by simp [eqCore]⟩

/-- Splice a `3 × 3` equality core `C` across base edges `(u, v)` and `(u', v')` inside `B`,
replacing `(u, v)` by `(u → inr 0, inr 0 → v)` and `(u', v')` by `(u' → inr 2, inr 2 → v')`. -/
def spliceEq {A : Type*} [Zero A] [One A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (C : Matrix (Fin 3) (Fin 3) A) : Matrix (Fin (K + 3)) (Fin (K + 3)) A :=
  Matrix.of fun r c => match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl i, .inl j => if (i = u ∧ j = v) ∨ (i = u' ∧ j = v') then 0 else B i j
    | .inl i, .inr 0 => if i = u then 1 else 0 | .inl i, .inr 2 => if i = u' then 1 else 0
    | .inr 0, .inl j => if j = v then 1 else 0 | .inr 2, .inl j => if j = v' then 1 else 0
    | .inr a, .inr b => C a b | _, _ => 0

private def spliceCrossSig {K : Nat} (u u' : Fin K) (σ : Equiv.Perm (Fin K ⊕ Fin 3)) :
    Bool × Bool × Bool × Bool :=
  (decide (σ (.inl u) = .inr 0), decide (σ (.inl u') = .inr 2),
   decide ((σ (.inr 0)).isLeft), decide ((σ (.inr 2)).isLeft))

private theorem splice_crossing_count {K : Nat} (σ : Equiv.Perm (Fin K ⊕ Fin 3)) :
    (∑ i : Fin K, if (σ (.inl i)).isRight then (1 : Nat) else 0) =
      ∑ a : Fin 3, if (σ (.inr a)).isLeft then (1 : Nat) else 0 := by
  have hbij := Fintype.sum_equiv σ _ (fun y => if y.isRight then (1 : Nat) else 0) (fun _ => rfl)
  have hr : (∑ _a : Fin 3, if (Sum.inr _a : Fin K ⊕ Fin 3).isRight then (1 : Nat) else 0) = 3 := by simp
  have hl : (∑ _i : Fin K, if (Sum.inl _i : Fin K ⊕ Fin 3).isRight then (1 : Nat) else 0) = 0 := by simp
  have hsplit : (∑ _a : Fin 3, (1 : Nat)) = (∑ a : Fin 3, if (σ (.inr a)).isLeft then 1 else 0) +
      (∑ a : Fin 3, if (σ (.inr a)).isRight then 1 else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by cases σ (.inr a) <;> simp
  have h3 : (∑ _a : Fin 3, (1 : Nat)) = 3 := by simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hl, hr, Nat.zero_add] at hbij; rw [h3] at hsplit; omega

private theorem spliceEq_slice_involution_zero {A : Type*} [Ring A] {K : Nat}
    (Q : Equiv.Perm (Fin K ⊕ Fin 3) → Prop) [DecidablePred Q] (a₀ a₁ : Fin 3) (hne : a₀ ≠ a₁)
    (f : Equiv.Perm (Fin K ⊕ Fin 3) → A) (hclosed : ∀ σ, Q σ → Q (Equiv.swap (.inr a₀) (.inr a₁) * σ))
    (hcover : ∀ σ, Q σ → σ (.inr 1) = .inr a₀ ∨ σ (.inr 1) = .inr a₁)
    (hpair : ∀ σ, Q σ → σ (.inr 1) = .inr a₀ → f σ + f (Equiv.swap (.inr a₀) (.inr a₁) * σ) = 0) :
    (∑ σ ∈ Finset.univ.filter Q, f σ) = 0 := by
  let ι : Equiv.Perm (Fin K ⊕ Fin 3) := Equiv.swap (.inr a₀) (.inr a₁)
  let R : Equiv.Perm (Fin K ⊕ Fin 3) → Prop := fun σ => σ (.inr 1) = .inr a₀
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Q) R]
  have hbij : ∑ σ ∈ (Finset.univ.filter Q).filter (fun σ => ¬ R σ), f σ =
      ∑ σ ∈ (Finset.univ.filter Q).filter R, f (ι * σ) := by
    symm; refine Finset.sum_bij (fun σ _ => ι * σ) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_ fun _ _ => rfl
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨hclosed σ hσ.1, ?_⟩; dsimp only [R, ι, Equiv.Perm.mul_apply]; rw [hσ.2, Equiv.swap_apply_left]
      exact fun h => hne (Sum.inr.inj h).symm
    · intro σ' hσ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      have h1 : σ' (.inr 1) = .inr a₁ := (hcover σ' hσ'.1).resolve_left hσ'.2
      refine ⟨ι * σ', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hclosed σ' hσ'.1⟩, ?_⟩, by rw [← mul_assoc]; simp [ι]⟩
      dsimp only [R, ι, Equiv.Perm.mul_apply]; rw [h1, Equiv.swap_apply_right]
  rw [hbij, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ hσ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; exact hpair σ hσ.1 hσ.2

private def spliceGamma {K : Nat} (v v' : Fin K) : Equiv.Perm (Fin K ⊕ Fin 3) :=
  Equiv.swap (Sum.inl v) (Sum.inr 0) * Equiv.swap (Sum.inl v') (Sum.inr 2)

private theorem spliceGamma_v {K : Nat} {v v' : Fin K} (hv : v ≠ v') : spliceGamma v v' (.inl v) = .inr 0 := by
  simp [spliceGamma, Equiv.swap_apply_def, hv]
private theorem spliceGamma_v' {K : Nat} (v v' : Fin K) : spliceGamma v v' (.inl v') = .inr 2 := by
  simp [spliceGamma, Equiv.swap_apply_def]
private theorem spliceGamma_0 {K : Nat} (v v' : Fin K) : spliceGamma v v' (.inr 0) = .inl v := by
  simp [spliceGamma, Equiv.swap_apply_def]
private theorem spliceGamma_1 {K : Nat} (v v' : Fin K) : spliceGamma v v' (.inr 1) = .inr 1 := by
  simp [spliceGamma, Equiv.swap_apply_def]
private theorem spliceGamma_2 {K : Nat} {v v' : Fin K} (hv : v ≠ v') : spliceGamma v v' (.inr 2) = .inl v' := by
  simp [spliceGamma, Equiv.swap_apply_def, hv.symm]
private theorem spliceGamma_other {K : Nat} {v v' : Fin K} (j : Fin K) (hjv : j ≠ v) (hjv' : j ≠ v') :
    spliceGamma v v' (.inl j) = .inl j := by simp [spliceGamma, Equiv.swap_apply_def, hjv, hjv']

private theorem spliceGamma_inv {K : Nat} {v v' : Fin K} (hv : v ≠ v') :
    spliceGamma v v' * spliceGamma v v' = 1 := by
  ext x; change spliceGamma v v' (spliceGamma v v' x) = x; rcases x with j | b
  · by_cases hjv : j = v; (subst hjv; rw [spliceGamma_v hv, spliceGamma_0])
    · by_cases hjv' : j = v'; (subst hjv'; rw [spliceGamma_v', spliceGamma_2 hv])
      · rw [spliceGamma_other j hjv hjv', spliceGamma_other j hjv hjv']
  · rcases fin3_cases b with rfl | rfl | rfl; rw [spliceGamma_0, spliceGamma_v hv]
    · rw [spliceGamma_1, spliceGamma_1]
    · rw [spliceGamma_2 hv, spliceGamma_v']

private theorem spliceGamma_sign {K : Nat} (v v' : Fin K) : Equiv.Perm.sign (spliceGamma v v') = 1 := by
  rw [spliceGamma, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp)]; decide

private theorem exists_splicePerm_TT {K : Nat} (u v u' v' : Fin K) (_hu : u ≠ u') (hv : v ≠ v')
    (σ : Equiv.Perm (Fin K ⊕ Fin 3)) (hleft : ∀ i : Fin K, i ≠ u → i ≠ u' → (σ (.inl i)).isLeft = true)
    (hu_to : σ (.inl u) = .inr 0) (hu'_to : σ (.inl u') = .inr 2)
    (h0_to : σ (.inr 0) = .inl v) (h1_to : σ (.inr 1) = .inr 1) (h2_to : σ (.inr 2) = .inl v') :
    ∃ τ : Equiv.Perm (Fin K), τ u = v ∧ τ u' = v' ∧ spliceGamma v v' * Equiv.Perm.sumCongr τ 1 = σ := by
  classical
  let σ' : Equiv.Perm (Fin K ⊕ Fin 3) := spliceGamma v v' * σ
  have hσ'_fix : σ' (.inr 0) = .inr 0 ∧ σ' (.inr 1) = .inr 1 ∧ σ' (.inr 2) = .inr 2 :=
    ⟨by dsimp [σ']; rw [h0_to, spliceGamma_v hv], by dsimp [σ']; rw [h1_to, spliceGamma_1],
     by dsimp [σ']; rw [h2_to, spliceGamma_v']⟩
  have hσ'_left : ∀ i : Fin K, ∃ j : Fin K, σ' (.inl i) = .inl j := fun i => by
    by_cases hiu : i = u; (subst hiu; exact ⟨v, by dsimp [σ']; rw [hu_to, spliceGamma_0]⟩)
    · by_cases hiu' : i = u'; (subst hiu'; exact ⟨v', by dsimp [σ']; rw [hu'_to, spliceGamma_2 hv]⟩)
      · have hLi := hleft i hiu hiu'; rcases hs : σ (.inl i) with j | _
        · have hjv : j ≠ v := fun h => Sum.inl_ne_inr (σ.injective (hs.trans (by rw [h, h0_to])))
          have hjv' : j ≠ v' := fun h => Sum.inl_ne_inr (σ.injective (hs.trans (by rw [h, h2_to])))
          exact ⟨j, by dsimp [σ']; rw [hs, spliceGamma_other j hjv hjv']⟩
        · simp [hs] at hLi
  obtain ⟨⟨τ, ρ⟩, hsum⟩ := exists_sumCongr_pair_of_left σ' hσ'_left; dsimp only at hsum
  have hρ : ρ = 1 := by
    ext a; have ha := Equiv.congr_fun hsum (.inr a); rw [Equiv.Perm.sumCongr_apply, Sum.map_inr] at ha
    rcases fin3_cases a with rfl | rfl | rfl
    · rw [hσ'_fix.1] at ha; exact congrArg Fin.val (Sum.inr.inj ha)
    · rw [hσ'_fix.2.1] at ha; exact congrArg Fin.val (Sum.inr.inj ha)
    · rw [hσ'_fix.2.2] at ha; exact congrArg Fin.val (Sum.inr.inj ha)
  have hτu : τ u = v := by
    have h1 := Equiv.congr_fun hsum (.inl u); rw [Equiv.Perm.sumCongr_apply, Sum.map_inl] at h1
    have hσ'u : σ' (.inl u) = .inl v := by dsimp [σ']; rw [hu_to, spliceGamma_0]
    rw [hσ'u] at h1; exact Sum.inl.inj h1
  have hτu' : τ u' = v' := by
    have h1 := Equiv.congr_fun hsum (.inl u'); rw [Equiv.Perm.sumCongr_apply, Sum.map_inl] at h1
    have hσ'u' : σ' (.inl u') = .inl v' := by dsimp [σ']; rw [hu'_to, spliceGamma_2 hv]
    rw [hσ'u'] at h1; exact Sum.inl.inj h1
  refine ⟨τ, hτu, hτu', ?_⟩; rw [hρ] at hsum; rw [hsum]
  calc spliceGamma v v' * σ' = (spliceGamma v v' * spliceGamma v v') * σ := (mul_assoc _ _ _).symm
    _ = σ := by rw [spliceGamma_inv hv, one_mul]

private def spliceM' {A : Type*} [Zero A] [One A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (C : Matrix (Fin 3) (Fin 3) A) : Fin K ⊕ Fin 3 → Fin K ⊕ Fin 3 → A :=
  fun x y => spliceEq B u v u' v' C (finSumFinEquiv x) (finSumFinEquiv y)

private theorem spliceM'_def {A : Type*} [Zero A] [One A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (C : Matrix (Fin 3) (Fin 3) A) (x y : Fin K ⊕ Fin 3) :
    spliceM' B u v u' v' C x y = match x, y with
      | .inl i, .inl j => if (i = u ∧ j = v) ∨ (i = u' ∧ j = v') then 0 else B i j
      | .inl i, .inr 0 => if i = u then 1 else 0 | .inl i, .inr 2 => if i = u' then 1 else 0
      | .inr 0, .inl j => if j = v then 1 else 0 | .inr 2, .inl j => if j = v' then 1 else 0
      | .inr a, .inr b => C a b | _, _ => 0 := by
  simp only [spliceM', spliceEq, Matrix.of_apply, Equiv.symm_apply_apply]

private def spliceWeightFn {A : Type*} [Ring A] {K : Nat}
    (M' : Fin K ⊕ Fin 3 → Fin K ⊕ Fin 3 → A) (σ : Equiv.Perm (Fin K ⊕ Fin 3)) : A :=
  (Equiv.Perm.sign σ : ℤ) • (((List.finRange K).map fun k => M' (.inl k) (σ (.inl k))).prod *
    ((List.finRange 3).map fun a => M' (.inr a) (σ (.inr a))).prod)

private def spliceValidPerm {K : Nat} (u v u' v' : Fin K) (σ : Equiv.Perm (Fin K ⊕ Fin 3)) : Prop :=
  (∀ i : Fin K, i ≠ u → i ≠ u' → (σ (.inl i)).isLeft = true) ∧
  (σ (.inl u) = .inr 0 ∨ (σ (.inl u)).isLeft = true) ∧ (σ (.inl u') = .inr 2 ∨ (σ (.inl u')).isLeft = true) ∧
  ((σ (.inr 0)).isRight = true ∨ σ (.inr 0) = .inl v) ∧ (σ (.inr 1)).isRight = true ∧
  ((σ (.inr 2)).isRight = true ∨ σ (.inr 2) = .inl v')

private theorem splice_inv_preserve {K : Nat} (u v u' v' : Fin K) (a₀ a₁ : Fin 3)
    (σ : Equiv.Perm (Fin K ⊕ Fin 3)) (hV : spliceValidPerm u v u' v' σ)
    (havoid : ∀ i : Fin K, σ (.inl i) ≠ .inr a₀ ∧ σ (.inl i) ≠ .inr a₁) :
    spliceValidPerm u v u' v' (Equiv.swap (.inr a₀) (.inr a₁) * σ) ∧
    spliceCrossSig u u' (Equiv.swap (.inr a₀) (.inr a₁) * σ) = spliceCrossSig u u' σ := by
  let ι : Equiv.Perm (Fin K ⊕ Fin 3) := Equiv.swap (.inr a₀) (.inr a₁)
  have hι_inl : ∀ i : Fin K, (ι * σ) (.inl i) = σ (.inl i) := fun i => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (havoid i).1 (havoid i).2]
  have hι_lr : ∀ x, (ι x).isLeft = x.isLeft ∧ (ι x).isRight = x.isRight := fun x => by
    rcases x with _ | a; exact ⟨rfl, rfl⟩
    · rcases fin3_cases a with rfl | rfl | rfl <;> simp [ι, Equiv.swap_apply_def] <;> split_ifs <;> simp
  refine ⟨⟨fun i hi1 hi2 => by rw [hι_inl i]; exact hV.1 i hi1 hi2,
    by rw [hι_inl u]; exact hV.2.1, by rw [hι_inl u']; exact hV.2.2.1, ?_,
    by rw [Equiv.Perm.mul_apply, (hι_lr _).2, hV.2.2.2.2.1], ?_⟩, ?_⟩
  · rcases hV.2.2.2.1 with hR | hL
    · exact Or.inl (by rw [Equiv.Perm.mul_apply, (hι_lr _).2, hR])
    · exact Or.inr (by rw [Equiv.Perm.mul_apply, hL]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  · rcases hV.2.2.2.2.2 with hR | hL
    · exact Or.inl (by rw [Equiv.Perm.mul_apply, (hι_lr _).2, hR])
    · exact Or.inr (by rw [Equiv.Perm.mul_apply, hL]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  · refine Prod.ext (congrArg (fun x : Fin K ⊕ Fin 3 => decide (x = .inr 0)) (hι_inl u))
      (Prod.ext (congrArg (fun x : Fin K ⊕ Fin 3 => decide (x = .inr 2)) (hι_inl u'))
        (Prod.ext (congrArg (fun b => decide (b = true)) (hι_lr (σ (.inr 0))).1)
          (congrArg (fun b => decide (b = true)) (hι_lr (σ (.inr 2))).1)))

private theorem splice_inv_avoid {K : Nat} {u v u' v' : Fin K} {σ : Equiv.Perm (Fin K ⊕ Fin 3)}
    (hV : spliceValidPerm u v u' v' σ) (a₀ a₁ : Fin 3)
    (hu_avoid : σ (.inl u) ≠ .inr a₀ ∧ σ (.inl u) ≠ .inr a₁)
    (hu'_avoid : σ (.inl u') ≠ .inr a₀ ∧ σ (.inl u') ≠ .inr a₁) :
    ∀ i : Fin K, σ (.inl i) ≠ .inr a₀ ∧ σ (.inl i) ≠ .inr a₁ := fun i => by
  by_cases hiu : i = u; (subst hiu; exact hu_avoid)
  · by_cases hiu' : i = u'; (subst hiu'; exact hu'_avoid)
    · have hLi := hV.1 i hiu hiu'; constructor <;> intro h <;> rw [h] at hLi <;> cases hLi

private theorem spliceWeightFn_cancel_swap {A : Type*} [Ring A] {K : Nat}
    (M' : Fin K ⊕ Fin 3 → Fin K ⊕ Fin 3 → A) (a₀ a₁ : Fin 3) (hne : a₀ ≠ a₁)
    (σ : Equiv.Perm (Fin K ⊕ Fin 3)) (havoid : ∀ i : Fin K, σ (.inl i) ≠ .inr a₀ ∧ σ (.inl i) ≠ .inr a₁)
    {X Y : A} (h3a : ((List.finRange 3).map fun a => M' (.inr a) (σ (.inr a))).prod = X)
    (h3b : ((List.finRange 3).map fun a =>
        M' (.inr a) ((Equiv.swap (Sum.inr a₀ : Fin K ⊕ Fin 3) (Sum.inr a₁) * σ) (.inr a))).prod = Y)
    (hXY : X = Y) :
    spliceWeightFn M' σ + spliceWeightFn M' (Equiv.swap (Sum.inr a₀ : Fin K ⊕ Fin 3) (Sum.inr a₁) * σ) = 0 := by
  have hsign : (Equiv.Perm.sign (Equiv.swap (Sum.inr a₀ : Fin K ⊕ Fin 3) (Sum.inr a₁) * σ) : ℤ) =
      -(Equiv.Perm.sign σ : ℤ) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (fun h => hne (Sum.inr.inj h)), Units.val_mul,
      show ((-1 : ℤˣ) : ℤ) = -1 from rfl, neg_one_mul]
  have hK : ((List.finRange K).map fun k =>
        M' (.inl k) ((Equiv.swap (Sum.inr a₀ : Fin K ⊕ Fin 3) (Sum.inr a₁) * σ) (.inl k))) =
      ((List.finRange K).map fun k => M' (.inl k) (σ (.inl k))) :=
    List.map_congr_left fun k _ => by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (havoid k).1 (havoid k).2]
  dsimp only [spliceWeightFn]; rw [hK, hsign, h3a, h3b, hXY, neg_smul, add_neg_cancel]

private theorem isLeft_ne_isRight {α β : Type*} {x : α ⊕ β} (hl : x.isLeft = true) (hr : x.isRight = true) :
    False := by cases x <;> simp_all

open Classical in
private theorem spliceEq_pair_sum_zero {A : Type*} [Ring A] {K : Nat}
    (B : Matrix (Fin K) (Fin K) A) (u v u' v' : Fin K)
    {C : Matrix (Fin 3) (Fin 3) A} (hC : IsEqCoreMatrix C) (p b₀ : Bool) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K ⊕ Fin 3) =>
        spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = (p, !p, b₀, !b₀)),
      spliceWeightFn (spliceM' B u v u' v' C) σ) = 0 := by
  let M' := spliceM' B u v u' v' C
  let a₀ : Fin 3 := if p then 1 else 0
  let a₁ : Fin 3 := if p then 2 else 1
  let a₂ : Fin 3 := if p then 0 else 2
  have ha_ne : a₀ ≠ a₁ := by cases p <;> decide
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  have ha_step : ∀ σ, spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = (p, !p, b₀, !b₀) →
      (∀ i : Fin K, σ (.inl i) ≠ .inr a₀ ∧ σ (.inl i) ≠ .inr a₁) ∧
      σ (.inl (if p then u else u')) = .inr a₂ := fun σ ⟨hV, hsig⟩ => by
    simp only [spliceCrossSig, Prod.mk.injEq] at hsig
    cases p
    · have h0 : σ (.inl u) ≠ .inr 0 := fun h => by simp [h] at hsig
      have h2 : σ (.inl u') = .inr 2 := of_decide_eq_true hsig.2.1
      have hL0 : (σ (.inl u)).isLeft = true := hV.2.1.resolve_left h0
      exact ⟨splice_inv_avoid hV 0 1
        ⟨fun h => Bool.noConfusion (h ▸ hL0), fun h => Bool.noConfusion (h ▸ hL0)⟩
        (by rw [h2]; constructor <;> simp), h2⟩
    · have h0 : σ (.inl u) = .inr 0 := of_decide_eq_true hsig.1
      have h2 : σ (.inl u') ≠ .inr 2 := fun h => by simp [h] at hsig
      have hL2 : (σ (.inl u')).isLeft = true := hV.2.2.1.resolve_left h2
      exact ⟨splice_inv_avoid hV 1 2 (by rw [h0]; constructor <;> simp)
        ⟨fun h => Bool.noConfusion (h ▸ hL2), fun h => Bool.noConfusion (h ▸ hL2)⟩, h0⟩
  have hpick_a1 : ∀ (σ : Equiv.Perm (Fin K ⊕ Fin 3)),
      σ (.inl (if p then u else u')) = .inr a₂ → σ (.inr 1) = .inr a₀ →
      ∀ {a : Fin 3}, a ≠ 1 → (σ (.inr a)).isRight = true → σ (.inr a) = .inr a₁ :=
    fun σ hw h1 a ha hr => by
      rcases hs : σ (.inr a) with _ | b
      · simp [hs] at hr
      · have hb0 : b ≠ a₀ := fun he => ha (Sum.inr.inj (σ.injective (hs.trans (he ▸ h1.symm))))
        have hb2 : b ≠ a₂ := fun he => Sum.inr_ne_inl (σ.injective (hs.trans (he ▸ hw.symm)))
        cases p <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          first | exact absurd rfl hb0 | exact absurd rfl hb2 | rfl
  refine spliceEq_slice_involution_zero _ a₀ a₁ ha_ne (spliceWeightFn M')
    (fun σ h => by have hp := splice_inv_preserve u v u' v' a₀ a₁ σ h.1 (ha_step σ h).1
                   exact ⟨hp.1, hp.2.trans h.2⟩)
    (fun σ h => by
      have hr := h.1.2.2.2.2.1; have hw := (ha_step σ h).2
      rcases hs : σ (.inr 1) with _ | b
      · simp [hs] at hr
      · have hne2 : b ≠ a₂ := fun he => Sum.inr_ne_inl (σ.injective (hs.trans (he ▸ hw).symm))
        cases p <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne2)
    (fun σ h h1 => by
      have hav := (ha_step σ h).1; have hw := (ha_step σ h).2
      rcases h with ⟨hV, hsig⟩; simp only [spliceCrossSig, Prod.mk.injEq] at hsig
      cases b₀
      · have h2_eq : σ (.inr 2) = .inl v' :=
          (hV.2.2.2.2.2).resolve_left (fun hr => isLeft_ne_isRight (by simpa using hsig.2.2.2) hr)
        have h0_eq : σ (.inr 0) = .inr a₁ := hpick_a1 σ hw h1 (by decide)
          ((hV.2.2.2.1).resolve_right (fun h0 => by rw [h0] at hsig; simp at hsig))
        have hXY : C 0 a₁ * C 1 a₀ = C 0 a₀ * C 1 a₁ := by
          cases p <;> [exact hC.2.2.2.2.symm; exact hC.2.2.1.symm]
        refine spliceWeightFn_cancel_swap M' a₀ a₁ ha_ne σ hav (X := C 0 a₁ * C 1 a₀) (Y := C 0 a₀ * C 1 a₁) ?_ ?_ hXY
        · rw [hfin3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [h0_eq, h1, h2_eq]; simp [M', spliceM'_def]
        · rw [hfin3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          simp only [Equiv.Perm.mul_apply, h0_eq, h1, h2_eq, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
          simp [M', spliceM'_def]
      · have h0_eq : σ (.inr 0) = .inl v :=
          (hV.2.2.2.1).resolve_left (fun hr => isLeft_ne_isRight (by simpa using hsig.2.2.1) hr)
        have h2_eq : σ (.inr 2) = .inr a₁ := hpick_a1 σ hw h1 (by decide)
          ((hV.2.2.2.2.2).resolve_right (fun h2 => by rw [h2] at hsig; simp at hsig))
        have hXY : C 1 a₀ * C 2 a₁ = C 1 a₁ * C 2 a₀ := by cases p <;> [exact hC.2.2.2.1; exact hC.2.1]
        refine spliceWeightFn_cancel_swap M' a₀ a₁ ha_ne σ hav (X := C 1 a₀ * C 2 a₁) (Y := C 1 a₁ * C 2 a₀) ?_ ?_ hXY
        · rw [hfin3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [h0_eq, h1, h2_eq]; simp [M', spliceM'_def]
        · rw [hfin3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          simp only [Equiv.Perm.mul_apply, h0_eq, h1, h2_eq, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
          simp [M', spliceM'_def])

open Classical in
private theorem spliceEq_TTTT_sum {A : Type*} [Ring A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (hu : u ≠ u') (hv : v ≠ v') (hBu : B u v = 1) (hBu' : B u' v' = 1)
    {C : Matrix (Fin 3) (Fin 3) A} (hC : IsEqCoreMatrix C) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K ⊕ Fin 3) =>
        spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = (true, true, true, true)),
      spliceWeightFn (spliceM' B u v u' v' C) σ) = cayleyDet (forceBoth B u v u' v') := by
  let M' := spliceM' B u v u' v' C; let f := spliceWeightFn M'
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  let emb : Equiv.Perm (Fin K) → Equiv.Perm (Fin K ⊕ Fin 3) := fun τ => spliceGamma v v' * Equiv.Perm.sumCongr τ 1
  have hemb_inj : Function.Injective emb := fun _ _ h => by
    have h' := mul_left_cancel h
    refine Equiv.ext fun k => @Sum.inl.inj (Fin K) (Fin 3) _ _ ?_
    simpa [Equiv.Perm.sumCongr_apply] using Equiv.congr_fun h' (.inl k)
  let S_good := (Finset.univ.filter fun τ : Equiv.Perm (Fin K) => τ u = v ∧ τ u' = v').map ⟨emb, hemb_inj⟩
  have hset : Finset.univ.filter (fun σ => spliceValidPerm u v u' v' σ ∧
        spliceCrossSig u u' σ = (true, true, true, true)) = S_good := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_good, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hV, hsig⟩; simp only [spliceCrossSig, Prod.mk.injEq, decide_eq_true_eq] at hsig
      have h0_eq : σ (.inr 0) = .inl v := (hV.2.2.2.1).resolve_left (by simp [hsig.2.2.1])
      have h2_eq : σ (.inr 2) = .inl v' := (hV.2.2.2.2.2).resolve_left (by simp [hsig.2.2.2])
      have h1_eq : σ (.inr 1) = .inr 1 := by
        have hr1 := hV.2.2.2.2.1; rcases hs : σ (.inr 1) with _ | b
        · simp [hs] at hr1
        · rcases fin3_cases b with rfl | rfl | rfl
          · exact absurd (σ.injective (hs.trans hsig.1.symm)) (by simp)
          · rfl
          · exact absurd (σ.injective (hs.trans hsig.2.1.symm)) (by simp)
      obtain ⟨τ, htu, htu', hσ⟩ := exists_splicePerm_TT u v u' v' hu hv σ hV.1 hsig.1 hsig.2.1 h0_eq h1_eq h2_eq
      exact ⟨τ, ⟨htu, htu'⟩, hσ⟩
    · rintro ⟨τ, ⟨htu, htu'⟩, rfl⟩
      have hτ_avoid : ∀ i : Fin K, i ≠ u → i ≠ u' → τ i ≠ v ∧ τ i ≠ v' := fun i hi1 hi2 =>
        ⟨fun h => hi1 (τ.injective (h.trans htu.symm)), fun h => hi2 (τ.injective (h.trans htu'.symm))⟩
      have hu_val : emb τ (.inl u) = .inr 0 := by
        dsimp only [emb, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]; rw [htu, spliceGamma_v hv]
      have hu'_val : emb τ (.inl u') = .inr 2 := by
        dsimp only [emb, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]; rw [htu', spliceGamma_v']
      have h0_val : emb τ (.inr 0) = .inl v := by dsimp [emb]; exact spliceGamma_0 v v'
      have h1_val : emb τ (.inr 1) = .inr 1 := by dsimp [emb]; exact spliceGamma_1 v v'
      have h2_val : emb τ (.inr 2) = .inl v' := by dsimp [emb]; exact spliceGamma_2 hv
      refine ⟨⟨fun i hi1 hi2 => ?_, Or.inl hu_val, Or.inl hu'_val, Or.inr h0_val,
          by rw [h1_val]; rfl, Or.inr h2_val⟩, ?_⟩
      · dsimp only [emb, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
        rw [spliceGamma_other (τ i) (hτ_avoid i hi1 hi2).1 (hτ_avoid i hi1 hi2).2]; rfl
      · simp only [spliceCrossSig, hu_val, hu'_val, h0_val, h2_val, Sum.isLeft_inl, decide_true]
  rw [hset, Finset.sum_map, Finset.sum_filter]; unfold cayleyDet; refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hgood : τ u = v ∧ τ u' = v'
  · rw [ite_pos'' hgood]
    have hsign : (Equiv.Perm.sign (emb τ) : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
      dsimp only [emb]
      rw [Equiv.Perm.sign_mul, spliceGamma_sign, one_mul, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]
    have hK : (List.finRange K).map (fun k => M' (.inl k) (emb τ (.inl k))) =
        (List.finRange K).map fun k => forceBoth B u v u' v' k (τ k) := List.map_congr_left fun k _ => by
      dsimp only [M', emb, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        forceBoth, pinEdge, Matrix.of_apply]
      by_cases hku : k = u
      · subst hku; rw [hgood.1, spliceGamma_v hv, spliceM'_def, ite_pos'' rfl, ite_neg'' hu, ite_pos'' rfl, hBu]; simp
      · by_cases hku' : k = u'
        · subst hku'
          rw [hgood.2, spliceGamma_v', spliceM'_def, ite_pos'' rfl, ite_pos'' rfl, ite_neg'' hu.symm, hBu']; simp
        · have hτk1 : τ k ≠ v := fun h => hku (τ.injective (h.trans hgood.1.symm))
          have hτk2 : τ k ≠ v' := fun h => hku' (τ.injective (h.trans hgood.2.symm))
          rw [spliceGamma_other (τ k) hτk1 hτk2, spliceM'_def]; simp [hku, hku']
    have h3 : ((List.finRange 3).map fun a => M' (.inr a) (emb τ (.inr a))).prod = 1 := by
      rw [hfin3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        M', emb, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply]
      rw [spliceGamma_0, spliceGamma_1, spliceGamma_2 hv, spliceM'_def, spliceM'_def, spliceM'_def]; simp [hC.1]
    dsimp only [f, spliceWeightFn, Function.Embedding.coeFn_mk]; rw [hsign, hK, h3, mul_one]
  · rw [ite_neg'' hgood]; symm
    have hzero_row : ∃ k : Fin K, forceBoth B u v u' v' k (τ k) = 0 := by
      by_cases h1 : τ u = v; exact ⟨u', by have h2 : τ u' ≠ v' := fun h => hgood ⟨h1, h⟩; simp [forceBoth, pinEdge, h2]⟩
      · exact ⟨u, by simp [forceBoth, pinEdge, h1, hu]⟩
    rcases hzero_row with ⟨k, hk0⟩; rw [List.prod_eq_zero (List.mem_map.mpr ⟨k, List.mem_finRange k, hk0⟩), smul_zero]

open Classical in
private theorem spliceEq_FFFF_sum {A : Type*} [Ring A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (C : Matrix (Fin 3) (Fin 3) A) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K ⊕ Fin 3) =>
        spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = (false, false, false, false)),
      spliceWeightFn (spliceM' B u v u' v' C) σ) = cayleyDet (dropBoth B u v u' v') * cayleyDet C := by
  let M' := spliceM' B u v u' v' C; let f := spliceWeightFn M'
  let emb : Equiv.Perm (Fin K) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin K ⊕ Fin 3) :=
    fun p => Equiv.Perm.sumCongr p.1 p.2
  have hemb_inj : Function.Injective emb := fun _ _ h => Prod.ext
    (Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun h (.inl i)))
    (Equiv.ext fun j => Sum.inr.inj (Equiv.congr_fun h (.inr j)))
  have hset : Finset.univ.filter (fun σ => spliceValidPerm u v u' v' σ ∧
        spliceCrossSig u u' σ = (false, false, false, false)) = Finset.univ.map ⟨emb, hemb_inj⟩ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hV, hsig⟩; simp only [spliceCrossSig, Prod.mk.injEq, decide_eq_false_iff_not] at hsig
      have hleft : ∀ i : Fin K, ∃ j : Fin K, σ (.inl i) = .inl j := fun i => by
        by_cases hiu : i = u
        · subst hiu; have hL0 := (hV.2.1).resolve_left hsig.1
          rcases hs : σ (.inl i) with j | _; exact ⟨j, rfl⟩; simp [hs] at hL0
        · by_cases hiu' : i = u'
          · subst hiu'; have hL2 := (hV.2.2.1).resolve_left hsig.2.1
            rcases hs : σ (.inl i) with j | _; exact ⟨j, rfl⟩; simp [hs] at hL2
          · have hLi := hV.1 i hiu hiu'; rcases hs : σ (.inl i) with j | _; exact ⟨j, rfl⟩; simp [hs] at hLi
      exact exists_sumCongr_pair_of_left σ hleft
    · rintro ⟨⟨τ, ρ⟩, rfl⟩
      refine ⟨⟨fun _ _ _ => rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl, rfl, Or.inl rfl⟩, ?_⟩
      simp [spliceCrossSig, emb]
  rw [hset, Finset.sum_map, Fintype.sum_prod_type]
  have hterm : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 3)), f (emb (τ, ρ)) =
      ((Equiv.Perm.sign τ : ℤ) • ((List.finRange K).map fun k => dropBoth B u v u' v' k (τ k)).prod) *
      ((Equiv.Perm.sign ρ : ℤ) • ((List.finRange 3).map fun a => C a (ρ a)).prod) := fun τ ρ => by
    have hK : (List.finRange K).map (fun k => M' (.inl k) (emb (τ, ρ) (.inl k))) =
        (List.finRange K).map fun k => dropBoth B u v u' v' k (τ k) := List.map_congr_left fun k _ => by
      dsimp only [M', emb, Equiv.Perm.sumCongr_apply, Sum.map_inl, dropBoth, pinEdge, Matrix.of_apply]
      rw [spliceM'_def]; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hku : k = u ∧ τ k = v; (rcases hku with ⟨rfl, hk1⟩; simp [hk1])
      · by_cases hku' : k = u' ∧ τ k = v'; (rcases hku' with ⟨rfl, hk2⟩; simp [hk2]); simp [hku, hku']
    have h3 : (List.finRange 3).map (fun a => M' (.inr a) (emb (τ, ρ) (.inr a))) =
        (List.finRange 3).map fun a => C a (ρ a) := List.map_congr_left fun a _ => by
      dsimp only [M', emb, Equiv.Perm.sumCongr_apply, Sum.map_inr]; rw [spliceM'_def]
      rcases fin3_cases (ρ a) with hr | hr | hr <;> rw [hr] <;> rcases fin3_cases a with rfl | rfl | rfl <;> rfl
    dsimp only [f, spliceWeightFn, emb]
    rw [hK, h3, Equiv.Perm.sign_sumCongr, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]
  change ∑ τ, ∑ ρ, f (emb (τ, ρ)) = _; simp_rw [hterm, ← Finset.sum_mul_sum]; rfl

open Classical in
/-- Universal noncommutative equality-gadget splicing identity over any associative ring `A`
(including characteristic `2`): splicing an `IsEqCoreMatrix` gadget `C` across distinct edges
`(u, v)` and `(u', v')` with `B u v = 1` and `B u' v' = 1` evaluates to
`cayleyDet (forceBoth B u v u' v') + cayleyDet (dropBoth B u v u' v') * cayleyDet C`. -/
theorem cayleyDet_spliceEq {A : Type*} [Ring A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (hu : u ≠ u') (hv : v ≠ v') (hBu : B u v = 1) (hBu' : B u' v' = 1)
    {C : Matrix (Fin 3) (Fin 3) A} (hC : IsEqCoreMatrix C) :
    cayleyDet (spliceEq B u v u' v' C) =
      cayleyDet (forceBoth B u v u' v') + cayleyDet (dropBoth B u v u' v') * cayleyDet C := by
  let M := spliceEq B u v u' v' C; let M' := spliceM' B u v u' v' C; let f := spliceWeightFn M'
  rw [cayleyDet_eq_sum_finSum M]; change ∑ σ : Equiv.Perm (Fin K ⊕ Fin 3), f σ = _
  have hV_supp : ∀ σ : Equiv.Perm (Fin K ⊕ Fin 3), ¬ spliceValidPerm u v u' v' σ → f σ = 0 := fun σ hnV => by
    by_contra hf_ne
    have hfac : ∀ z, M' z (σ z) ≠ 0 := fun z hz => hf_ne <| by
      dsimp only [f, spliceWeightFn]; rcases z with i | a
      · rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, hz⟩), zero_mul, smul_zero]
      · rw [List.prod_eq_zero (List.mem_map.mpr ⟨a, List.mem_finRange a, hz⟩), mul_zero, smul_zero]
    apply hnV; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hiu hiu'; have hz := hfac (.inl i); rcases hs : σ (.inl i) with _ | b; rfl
      · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]
        rcases fin3_cases b with rfl | rfl | rfl <;> [exact ite_neg'' hiu; rfl; exact ite_neg'' hiu']
    · have hz := hfac (.inl u); rcases hs : σ (.inl u) with _ | b; exact Or.inr rfl
      · rcases fin3_cases b with rfl | rfl | rfl; exact Or.inl rfl
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; rfl
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; exact ite_neg'' hu
    · have hz := hfac (.inl u'); rcases hs : σ (.inl u') with _ | b; exact Or.inr rfl
      · rcases fin3_cases b with rfl | rfl | rfl
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; exact ite_neg'' hu.symm
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; rfl
        · exact Or.inl rfl
    · have hz := hfac (.inr 0); rcases hs : σ (.inr 0) with j | _
      · by_cases hjv : j = v; exact Or.inr (congrArg Sum.inl hjv)
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; exact ite_neg'' hjv
      · exact Or.inl rfl
    · have hz := hfac (.inr 1); rcases hs : σ (.inr 1) with j | _
      · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; rfl
      · rfl
    · have hz := hfac (.inr 2); rcases hs : σ (.inr 2) with j | _
      · by_cases hjv' : j = v'; exact Or.inr (congrArg Sum.inl hjv')
        · exfalso; apply hz; dsimp only [M']; rw [spliceM'_def, hs]; exact ite_neg'' hjv'
      · exact Or.inl rfl
  have hpart : ∑ σ : Equiv.Perm (Fin K ⊕ Fin 3), f σ = ∑ s : Bool × Bool × Bool × Bool,
      ∑ σ ∈ Finset.univ.filter (fun σ => spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = s), f σ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (spliceValidPerm u v u' v')))
      (fun σ _ h => hV_supp σ (by simpa using h)), ← Finset.sum_biUnion]
    · apply Finset.sum_congr _ fun _ _ => rfl; ext σ; simp [and_comm]
    · intro s₁ _ s₂ _ hne t ht1 ht2 σ hσ
      exact False.elim (hne ((Finset.mem_filter.mp (ht1 hσ)).2.2.symm.trans (Finset.mem_filter.mp (ht2 hσ)).2.2))
  rw [hpart]
  have hunbal : ∀ s : Bool × Bool × Bool × Bool, (if s.1 then (1 : Nat) else 0) + (if s.2.1 then 1 else 0) ≠
        (if s.2.2.1 then 1 else 0) + (if s.2.2.2 then 1 else 0) →
      (∑ σ ∈ Finset.univ.filter (fun σ => spliceValidPerm u v u' v' σ ∧ spliceCrossSig u u' σ = s), f σ) = 0 :=
    fun s hs => Finset.sum_eq_zero fun σ hσ => by
      obtain ⟨hV, hsig⟩ := (Finset.mem_filter.mp hσ).2; exfalso; apply hs; have hcnt := splice_crossing_count σ
      have hpt_L : ∀ i : Fin K, (if (σ (.inl i)).isRight then (1 : Nat) else 0) =
          (if i = u then (if decide (σ (.inl u) = .inr 0) then 1 else 0) else 0) +
          (if i = u' then (if decide (σ (.inl u') = .inr 2) then 1 else 0) else 0) := fun i => by
        by_cases hiu : i = u
        · subst hiu; simp only [ite_true, ite_neg'' hu]
          rcases hV.2.1 with h0 | hL0; simp [h0]; rcases hsi : σ (.inl i) with _ | _ <;> simp_all
        · by_cases hiu' : i = u'
          · subst hiu'; simp only [ite_true, ite_neg'' hiu]
            rcases hV.2.2.1 with h2 | hL2; simp [h2]; rcases hsi : σ (.inl i) with _ | _ <;> simp_all
          · have hLi := hV.1 i hiu hiu'; rcases hsi : σ (.inl i) with _ | _ <;> simp_all
      have hL : (∑ i : Fin K, if (σ (.inl i)).isRight then (1 : Nat) else 0) =
          (if decide (σ (.inl u) = .inr 0) then 1 else 0) + (if decide (σ (.inl u') = .inr 2) then 1 else 0) := by
        rw [Finset.sum_congr rfl (fun i _ => hpt_L i), Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ u _, Finset.sum_ite_eq' Finset.univ u' _]; simp
      have hR : (∑ a : Fin 3, if (σ (.inr a)).isLeft then (1 : Nat) else 0) =
          (if decide ((σ (.inr 0)).isLeft) then 1 else 0) + (if decide ((σ (.inr 2)).isLeft) then 1 else 0) := by
        rw [Fin.sum_univ_three]
        have hnr1 : (σ (.inr 1)).isLeft = false := by
          have h1 := hV.2.2.2.2.1; rcases hs1 : σ (.inr 1) with _ | _ <;> simp_all
        simp [hnr1]
      rw [hL, hR] at hcnt; rw [← hsig]; exact hcnt
  have h12f := spliceEq_pair_sum_zero B u v u' v' hC true false
  have h12t := spliceEq_pair_sum_zero B u v u' v' hC true true
  have h01f := spliceEq_pair_sum_zero B u v u' v' hC false false
  have h01t := spliceEq_pair_sum_zero B u v u' v' hC false true
  simp only [Bool.not_false, Bool.not_true] at h12f h12t h01f h01t
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hunbal (false, false, false, true) (by decide), hunbal (false, false, true, false) (by decide),
    hunbal (false, false, true, true) (by decide), hunbal (false, true, false, false) (by decide),
    hunbal (false, true, true, true) (by decide), hunbal (true, false, false, false) (by decide),
    hunbal (true, false, true, true) (by decide), hunbal (true, true, false, false) (by decide),
    hunbal (true, true, false, true) (by decide), hunbal (true, true, true, false) (by decide),
    h12f, h12t, h01f, h01t, spliceEq_TTTT_sum B u v u' v' hu hv hBu hBu' hC,
    spliceEq_FFFF_sum B u v u' v' C]
  simp only [add_zero, zero_add]

/-- Stage dimension after `k` iterative `3`-vertex equality splices onto base dimension `B₀`. -/
def stageDim3 (B₀ : Nat) : Nat → Nat | 0 => B₀ | k + 1 => stageDim3 B₀ k + 3

/-- Canonical embedding `Fin B₀ → Fin (stageDim3 B₀ k)` preserving base vertex coordinates
across `k` outer splices. -/
def liftIdx3 (B₀ : Nat) : (k : Nat) → Fin B₀ → Fin (stageDim3 B₀ k)
  | 0, i => i
  | k + 1, i => finSumFinEquiv (.inl (liftIdx3 B₀ k i))

private theorem liftIdx3_injective (B₀ k : Nat) : Function.Injective (liftIdx3 B₀ k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => intro i j h; exact ih (Sum.inl.inj (finSumFinEquiv.injective h))

/-- Specification of a single equality splice on base dimension `B₀` connecting `(u, v)` and
`(u', v')` through a `3 × 3` equality core matrix `C`. -/
structure SpliceSpec (A : Type*) (B₀ : Nat) where
  u : Fin B₀
  v : Fin B₀
  u' : Fin B₀
  v' : Fin B₀
  C : Matrix (Fin 3) (Fin 3) A

/-- Iteratively splice a list `L : List (SpliceSpec A B₀)` onto base matrix `B` (`L.head` sits
outermost). -/
def splicePrefixList {A : Type*} [Zero A] [One A] {B₀ : Nat} (B : Matrix (Fin B₀) (Fin B₀) A) :
    (L : List (SpliceSpec A B₀)) → Matrix (Fin (stageDim3 B₀ L.length)) (Fin (stageDim3 B₀ L.length)) A
  | [] => B
  | s :: rest => spliceEq (splicePrefixList B rest)
      (liftIdx3 B₀ rest.length s.u) (liftIdx3 B₀ rest.length s.v)
      (liftIdx3 B₀ rest.length s.u') (liftIdx3 B₀ rest.length s.v') s.C

private theorem pinEdge_spliceEq {A : Type*} [Zero A] [One A] {K : Nat} (M : Matrix (Fin K) (Fin K) A)
    (u v u' v' u₁ v₁ : Fin K) (h1 : u₁ ≠ u) (h2 : u₁ ≠ u') (C : Matrix (Fin 3) (Fin 3) A) (taken : Bool) :
    pinEdge (spliceEq M u v u' v' C) (finSumFinEquiv (.inl u₁)) (finSumFinEquiv (.inl v₁)) taken =
      spliceEq (pinEdge M u₁ v₁ taken) u v u' v' C := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  simp only [pinEdge, spliceEq, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases x with i | a <;> rcases y with j | b
  · cases taken <;> by_cases hiu₁ : i = u₁ <;> by_cases hjv₁ : j = v₁ <;> simp [hiu₁, hjv₁, h1, h2]
  · fin_cases b <;> cases taken <;> by_cases hiu₁ : i = u₁ <;> simp [hiu₁, h1, h2]
  · fin_cases a <;> cases taken <;> simp
  · fin_cases a <;> fin_cases b <;> cases taken <;> simp

private theorem pinEdge_splicePrefixList {A : Type*} [Zero A] [One A] {B₀ : Nat}
    (B : Matrix (Fin B₀) (Fin B₀) A) (L : List (SpliceSpec A B₀))
    (u₁ v₁ : Fin B₀) (hdisj : ∀ s ∈ L, u₁ ≠ s.u ∧ u₁ ≠ s.u') (taken : Bool) :
    pinEdge (splicePrefixList B L) (liftIdx3 B₀ L.length u₁) (liftIdx3 B₀ L.length v₁) taken =
      splicePrefixList (pinEdge B u₁ v₁ taken) L := by
  induction L generalizing B with
  | nil => rfl
  | cons s rest ih =>
    have hs := hdisj s List.mem_cons_self
    have hrest : ∀ s' ∈ rest, u₁ ≠ s'.u ∧ u₁ ≠ s'.u' := fun s' hs' => hdisj s' (List.mem_cons_of_mem _ hs')
    have hn1 : liftIdx3 B₀ rest.length u₁ ≠ liftIdx3 B₀ rest.length s.u :=
      fun h => hs.1 (liftIdx3_injective B₀ rest.length h)
    have hn2 : liftIdx3 B₀ rest.length u₁ ≠ liftIdx3 B₀ rest.length s.u' :=
      fun h => hs.2 (liftIdx3_injective B₀ rest.length h)
    let K := stageDim3 B₀ rest.length
    change pinEdge
        (spliceEq (splicePrefixList B rest) (liftIdx3 B₀ rest.length s.u) (liftIdx3 B₀ rest.length s.v)
          (liftIdx3 B₀ rest.length s.u') (liftIdx3 B₀ rest.length s.v') s.C :
            Matrix (Fin (K + 3)) (Fin (K + 3)) A)
        (finSumFinEquiv (.inl (liftIdx3 B₀ rest.length u₁)))
        (finSumFinEquiv (.inl (liftIdx3 B₀ rest.length v₁))) taken =
      (spliceEq (splicePrefixList (pinEdge B u₁ v₁ taken) rest)
          (liftIdx3 B₀ rest.length s.u) (liftIdx3 B₀ rest.length s.v)
          (liftIdx3 B₀ rest.length s.u') (liftIdx3 B₀ rest.length s.v') s.C : Matrix (Fin (K + 3)) (Fin (K + 3)) A)
    rw [pinEdge_spliceEq _ _ _ _ _ _ _ hn1 hn2 _ taken, ih B hrest]

private theorem forceBoth_splicePrefixList {A : Type*} [Zero A] [One A] {B₀ : Nat}
    (B : Matrix (Fin B₀) (Fin B₀) A) (L : List (SpliceSpec A B₀)) (u v u' v' : Fin B₀)
    (h1 : ∀ s ∈ L, u ≠ s.u ∧ u ≠ s.u') (h2 : ∀ s ∈ L, u' ≠ s.u ∧ u' ≠ s.u') :
    forceBoth (splicePrefixList B L) (liftIdx3 B₀ L.length u) (liftIdx3 B₀ L.length v)
        (liftIdx3 B₀ L.length u') (liftIdx3 B₀ L.length v') = splicePrefixList (forceBoth B u v u' v') L := by
  dsimp only [forceBoth]; rw [pinEdge_splicePrefixList B L u v h1 true,
    pinEdge_splicePrefixList (pinEdge B u v true) L u' v' h2 true]

private theorem dropBoth_splicePrefixList {A : Type*} [Zero A] [One A] {B₀ : Nat}
    (B : Matrix (Fin B₀) (Fin B₀) A) (L : List (SpliceSpec A B₀)) (u v u' v' : Fin B₀)
    (h1 : ∀ s ∈ L, u ≠ s.u ∧ u ≠ s.u') (h2 : ∀ s ∈ L, u' ≠ s.u ∧ u' ≠ s.u') :
    dropBoth (splicePrefixList B L) (liftIdx3 B₀ L.length u) (liftIdx3 B₀ L.length v)
        (liftIdx3 B₀ L.length u') (liftIdx3 B₀ L.length v') = splicePrefixList (dropBoth B u v u' v') L := by
  dsimp only [dropBoth]; rw [pinEdge_splicePrefixList B L u v h1 false,
    pinEdge_splicePrefixList (pinEdge B u v false) L u' v' h2 false]

/-- Pin-pair list `pinPairList L b` applying `forceBoth` (`b i = true`) or `dropBoth`
(`b i = false`) for every step in `L`. -/
def pinPairList {A : Type*} [Zero A] {B₀ : Nat} (B : Matrix (Fin B₀) (Fin B₀) A) :
    (L : List (SpliceSpec A B₀)) → (Fin L.length → Bool) → Matrix (Fin B₀) (Fin B₀) A
  | [], _ => B
  | s :: rest, b =>
    pinPairList (if b 0 then forceBoth B s.u s.v s.u' s.v' else dropBoth B s.u s.v s.u' s.v') rest (fun i => b i.succ)

private theorem splicePrefixList_entry {A : Type*} [Zero A] [One A] {B₀ : Nat} (B : Matrix (Fin B₀) (Fin B₀) A) :
    ∀ (L : List (SpliceSpec A B₀)) (u₁ v₁ : Fin B₀), (∀ s ∈ L, u₁ ≠ s.u ∧ u₁ ≠ s.u') →
      splicePrefixList B L (liftIdx3 B₀ L.length u₁) (liftIdx3 B₀ L.length v₁) = B u₁ v₁
  | [], _, _, _ => rfl
  | s :: rest, u₁, v₁, h => by
    have hs := h s List.mem_cons_self
    have hrest : ∀ s' ∈ rest, u₁ ≠ s'.u ∧ u₁ ≠ s'.u' := fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have hn1 : liftIdx3 B₀ rest.length u₁ ≠ liftIdx3 B₀ rest.length s.u :=
      fun he => hs.1 (liftIdx3_injective B₀ rest.length he)
    have hn2 : liftIdx3 B₀ rest.length u₁ ≠ liftIdx3 B₀ rest.length s.u' :=
      fun he => hs.2 (liftIdx3_injective B₀ rest.length he)
    dsimp only [splicePrefixList, List.length_cons, liftIdx3, spliceEq, Matrix.of_apply]
    simp only [Equiv.symm_apply_apply]
    rw [ite_neg'' (by rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> [exact hn1 h1; exact hn2 h2])]
    exact splicePrefixList_entry B rest u₁ v₁ hrest

/-- Ordered product of `cayleyDet s.C` factors for every `false` (`NEITHER`) branch in
`pinPairList`, ordered from innermost (`L.reverse.head`) to outermost (`L.head`) so that every
satisfying assignment preserves exact commutator multiplication order. -/
def spliceWeightProd {A : Type*} [Ring A] {B₀ : Nat} :
    (L : List (SpliceSpec A B₀)) → (Fin L.length → Bool) → A
  | [], _ => 1
  | s :: rest, b =>
    let tail := spliceWeightProd rest (fun i => b i.succ); if b 0 then tail else tail * cayleyDet s.C

private theorem pinPair_entry_preserved {A : Type*} [Zero A] {B₀ : Nat} (B : Matrix (Fin B₀) (Fin B₀) A)
    (u v u' v' u₁ v₁ : Fin B₀) (h1 : u₁ ≠ u) (h2 : u₁ ≠ u') (taken : Bool) :
    (if taken then forceBoth B u v u' v' else dropBoth B u v u' v') u₁ v₁ = B u₁ v₁ := by
  cases taken <;> simp [forceBoth, dropBoth, pinEdge, h1, h2]

/-- Exact recursive expansion of `cayleyDet (splicePrefixList B L)` across all `2^{|L|}` branch
choices `b : Fin L.length → Bool` over an arbitrary associative ring `A`. -/
theorem cayleyDet_splicePrefixList {A : Type*} [Ring A] {B₀ : Nat} :
    ∀ (L : List (SpliceSpec A B₀)) (B : Matrix (Fin B₀) (Fin B₀) A),
      L.Pairwise (fun s₁ s₂ => s₁.u ≠ s₂.u ∧ s₁.u ≠ s₂.u' ∧ s₁.u' ≠ s₂.u ∧ s₁.u' ≠ s₂.u') →
      (∀ s ∈ L, s.u ≠ s.u' ∧ s.v ≠ s.v' ∧ B s.u s.v = 1 ∧ B s.u' s.v' = 1 ∧ IsEqCoreMatrix s.C) →
      cayleyDet (splicePrefixList B L) =
        ∑ b : Fin L.length → Bool, cayleyDet (pinPairList B L b) * spliceWeightProd L b
  | [], B, _, _ => by
    change cayleyDet B = ∑ _b : Fin 0 → Bool, cayleyDet B * 1; rw [Fintype.sum_unique]; exact (mul_one _).symm
  | s :: rest, B, hpw, hall => by
    rw [List.pairwise_cons] at hpw; have hs := hall s List.mem_cons_self
    have hrest : ∀ s' ∈ rest, s'.u ≠ s'.u' ∧ s'.v ≠ s'.v' ∧ B s'.u s'.v = 1 ∧
        B s'.u' s'.v' = 1 ∧ IsEqCoreMatrix s'.C := fun s' hs' => hall s' (List.mem_cons_of_mem _ hs')
    have h1_disj : ∀ s' ∈ rest, s.u ≠ s'.u ∧ s.u ≠ s'.u' := fun s' hs' => ⟨(hpw.1 s' hs').1, (hpw.1 s' hs').2.1⟩
    have h2_disj : ∀ s' ∈ rest, s.u' ≠ s'.u ∧ s.u' ≠ s'.u' :=
      fun s' hs' => ⟨(hpw.1 s' hs').2.2.1, (hpw.1 s' hs').2.2.2⟩
    have hBu : splicePrefixList B rest (liftIdx3 B₀ rest.length s.u) (liftIdx3 B₀ rest.length s.v) = 1 := by
      rw [splicePrefixList_entry B rest s.u s.v h1_disj]; exact hs.2.2.1
    have hBu' : splicePrefixList B rest (liftIdx3 B₀ rest.length s.u') (liftIdx3 B₀ rest.length s.v') = 1 := by
      rw [splicePrefixList_entry B rest s.u' s.v' h2_disj]; exact hs.2.2.2.1
    have hu_lift : liftIdx3 B₀ rest.length s.u ≠ liftIdx3 B₀ rest.length s.u' :=
      fun h => hs.1 (liftIdx3_injective B₀ rest.length h)
    have hv_lift : liftIdx3 B₀ rest.length s.v ≠ liftIdx3 B₀ rest.length s.v' :=
      fun h => hs.2.1 (liftIdx3_injective B₀ rest.length h)
    let K := stageDim3 B₀ rest.length
    change cayleyDet (spliceEq (splicePrefixList B rest) (liftIdx3 B₀ rest.length s.u) (liftIdx3 B₀ rest.length s.v)
      (liftIdx3 B₀ rest.length s.u') (liftIdx3 B₀ rest.length s.v') s.C : Matrix (Fin (K + 3)) (Fin (K + 3)) A) = _
    rw [cayleyDet_spliceEq _ _ _ _ _ hu_lift hv_lift hBu hBu' hs.2.2.2.2,
      forceBoth_splicePrefixList B rest s.u s.v s.u' s.v' h1_disj h2_disj,
      dropBoth_splicePrefixList B rest s.u s.v s.u' s.v' h1_disj h2_disj]
    have hpres : ∀ (taken : Bool), ∀ s' ∈ rest, s'.u ≠ s'.u' ∧ s'.v ≠ s'.v' ∧
        (if taken then forceBoth B s.u s.v s.u' s.v' else dropBoth B s.u s.v s.u' s.v') s'.u s'.v = 1 ∧
        (if taken then forceBoth B s.u s.v s.u' s.v' else dropBoth B s.u s.v s.u' s.v') s'.u' s'.v' = 1 ∧
        IsEqCoreMatrix s'.C := fun taken s' hs' => by
      have h' := hrest s' hs'; have hp := hpw.1 s' hs'
      refine ⟨h'.1, h'.2.1, ?_, ?_, h'.2.2.2.2⟩
      · rw [pinPair_entry_preserved _ _ _ _ _ _ _ hp.1.symm hp.2.2.1.symm taken]; exact h'.2.2.1
      · rw [pinPair_entry_preserved _ _ _ _ _ _ _ hp.2.1.symm hp.2.2.2.symm taken]; exact h'.2.2.2.1
    rw [cayleyDet_splicePrefixList rest (forceBoth B s.u s.v s.u' s.v') hpw.2 (hpres true),
      cayleyDet_splicePrefixList rest (dropBoth B s.u s.v s.u' s.v') hpw.2 (hpres false)]
    let eSplit : Bool × (Fin rest.length → Bool) ≃ (Fin (s :: rest).length → Bool) :=
      { toFun := fun p => Fin.cases p.1 p.2, invFun := fun b => (b 0, fun i => b i.succ),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun b => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.sum_equiv eSplit _ (fun b => cayleyDet (pinPairList B (s :: rest) b) *
      spliceWeightProd (s :: rest) b) (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [eSplit, Equiv.coe_fn_mk, pinPairList, spliceWeightProd, Fin.cases_zero, Fin.cases_succ]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_assoc]

end NoncommSplicing

/-! ## Section 4: Paired Opposite-Literal Ordering, `Theorem 4(1)`, & `Theorem 5` -/

section GlobalHardness

/-- Total side dimension of `N` square matrix blocks with side lengths `d : Fin N → Nat`. -/
def blocksDim : {N : Nat} → (Fin N → Nat) → Nat
  | 0, _ => 0
  | _ + 1, d => d 0 + blocksDim (fun i => d i.succ)

/-- Block-diagonal concatenation of `M : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) A`. -/
def blocksMat {A : Type*} [Zero A] :
    {N : Nat} → (d : Fin N → Nat) → ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) A) →
    Matrix (Fin (blocksDim d)) (Fin (blocksDim d)) A
  | 0, _, _ => Matrix.of fun i _ => i.elim0
  | _ + 1, d, M => blockDiag (M 0) (blocksMat (fun i => d i.succ) (fun i => M i.succ))

/-- Embed block `i : Fin N` and local coordinate `r : Fin (d i)` into `Fin (blocksDim d)`. -/
def blockIdx : {N : Nat} → (d : Fin N → Nat) → (i : Fin N) → Fin (d i) → Fin (blocksDim d)
  | 0, _, i, _ => i.elim0
  | _ + 1, _, ⟨0, _⟩, r => finSumFinEquiv (.inl r)
  | _ + 1, d, ⟨i + 1, hi⟩, r =>
      finSumFinEquiv (.inr (blockIdx (fun j => d j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ r))

private theorem blockIdx_fst_inj : ∀ {N : Nat} {d : Fin N → Nat} {i₁ i₂ : Fin N}
    {r₁ : Fin (d i₁)} {r₂ : Fin (d i₂)}, blockIdx d i₁ r₁ = blockIdx d i₂ r₂ → i₁ = i₂
  | 0, _, i₁, _, _, _, _ => i₁.elim0
  | _ + 1, _, ⟨0, _⟩, ⟨0, _⟩, _, _, _ => rfl
  | _ + 1, _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _, h =>
      False.elim (Sum.inl_ne_inr (finSumFinEquiv.injective h))
  | _ + 1, _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, h =>
      False.elim (Sum.inr_ne_inl (finSumFinEquiv.injective h))
  | _ + 1, d, ⟨i₁ + 1, _⟩, ⟨i₂ + 1, _⟩, _, _, h => by
      have hi := blockIdx_fst_inj (Sum.inr.inj (finSumFinEquiv.injective h))
      exact Fin.ext (congrArg (fun x : Fin _ => x.val + 1) hi)

private theorem blockIdx_snd_inj : ∀ {N : Nat} {_d : Fin N → Nat} (i : Fin N)
    {r₁ r₂ : Fin (_d i)}, blockIdx _d i r₁ = blockIdx _d i r₂ → r₁ = r₂
  | 0, _, i, _, _, _ => i.elim0
  | _ + 1, _, ⟨0, _⟩, _, _, h => Sum.inl.inj (finSumFinEquiv.injective h)
  | _ + 1, _d, ⟨i + 1, hi⟩, _, _, h =>
      blockIdx_snd_inj ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (Sum.inr.inj (finSumFinEquiv.injective h))

private theorem blocksMat_entry {A : Type*} [Zero A] :
    ∀ {N : Nat} (d : Fin N → Nat) (M : ∀ i : Fin N, Matrix (Fin (d i)) (Fin (d i)) A)
      (i : Fin N) (r c : Fin (d i)), blocksMat d M (blockIdx d i r) (blockIdx d i c) = M i r c
  | 0, _, _, i, _, _ => i.elim0
  | _ + 1, _, _, ⟨0, _⟩, _, _ => by simp [blocksMat, blockIdx, blockDiag]
  | _ + 1, d, M, ⟨i + 1, hi⟩, r, c => by
      simpa [blocksMat, blockIdx, blockDiag] using
        blocksMat_entry (fun j => d j.succ) (fun j => M j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ r c

private theorem blockDiag_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {n₁ n₂ : Nat}
    (M₁ : Matrix (Fin n₁) (Fin n₁) A) (M₂ : Matrix (Fin n₂) (Fin n₂) A) :
    (blockDiag M₁ M₂).map φ = blockDiag (M₁.map φ) (M₂.map φ) := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [blockDiag, φ.map_zero]

private theorem blocksMat_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) :
    ∀ {N : Nat} (d : Fin N → Nat) (M : ∀ i : Fin N, Matrix (Fin (d i)) (Fin (d i)) A),
      (blocksMat d M).map φ = blocksMat d (fun i => (M i).map φ)
  | 0, _, _ => by ext i; exact i.elim0
  | _ + 1, d, M => by
      change (blockDiag (M 0) (blocksMat (fun i => d i.succ) (fun i => M i.succ))).map φ = _
      rw [blockDiag_map, blocksMat_map φ (fun i => d i.succ) (fun i => M i.succ)]; rfl

private theorem cayleyDet_blocksMat {A : Type*} [Ring A] :
    ∀ {N : Nat} (d : Fin N → Nat) (M : ∀ i : Fin N, Matrix (Fin (d i)) (Fin (d i)) A),
      cayleyDet (blocksMat d M) = ((List.finRange N).map fun i => cayleyDet (M i)).prod
  | 0, _, _ => by
      change cayleyDet (Matrix.of (fun (i : Fin 0) (_ : Fin 0) => i.elim0) : Matrix (Fin 0) (Fin 0) A) = 1
      unfold cayleyDet; rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
      · simp
      · intro x _ hx; exact absurd (Subsingleton.elim x 1) hx
      · intro h; exact absurd (Finset.mem_univ _) h
  | _ + 1, d, M => by
      change cayleyDet (blockDiag (M 0) (blocksMat (fun i => d i.succ) (fun i => M i.succ))) = _
      rw [cayleyDet_blockDiag, cayleyDet_blocksMat (fun i => d i.succ) (fun i => M i.succ),
        List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]; rfl

private theorem pinEdge_blockDiag_inl {A : Type*} [Zero A] {n₁ n₂ : Nat}
    (B₁ : Matrix (Fin n₁) (Fin n₁) A) (B₂ : Matrix (Fin n₂) (Fin n₂) A) (u v : Fin n₁) (b : Bool) :
    pinEdge (blockDiag B₁ B₂) (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) b =
      blockDiag (pinEdge B₁ u v b) B₂ := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  dsimp only [blockDiag, pinEdge, Matrix.of_apply]; simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases x with _ | _ <;> rcases y with _ | _ <;> cases b <;> simp

private theorem pinEdge_blockDiag_inr {A : Type*} [Zero A] {n₁ n₂ : Nat}
    (B₁ : Matrix (Fin n₁) (Fin n₁) A) (B₂ : Matrix (Fin n₂) (Fin n₂) A) (u v : Fin n₂) (b : Bool) :
    pinEdge (blockDiag B₁ B₂) (finSumFinEquiv (.inr u)) (finSumFinEquiv (.inr v)) b =
      blockDiag B₁ (pinEdge B₂ u v b) := by
  ext r c; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
  dsimp only [blockDiag, pinEdge, Matrix.of_apply]; simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rcases x with _ | _ <;> rcases y with _ | _ <;> cases b <;> simp

private theorem pinEdge_blocksMat {A : Type*} [Zero A] :
    ∀ {N : Nat} (d : Fin N → Nat) (M : ∀ i : Fin N, Matrix (Fin (d i)) (Fin (d i)) A)
      (i : Fin N) (u v : Fin (d i)) (b : Bool),
      pinEdge (blocksMat d M) (blockIdx d i u) (blockIdx d i v) b =
        blocksMat d (Function.update M i (pinEdge (M i) u v b))
  | 0, _, _, i, _, _, _ => i.elim0
  | n + 1, d, M, i, u, v, b => by
      revert u v; refine Fin.cases ?_ (fun (i' : Fin n) u v => ?_) i
      · intro u v; change pinEdge (blockDiag (M 0) (blocksMat (fun j => d j.succ) (fun j => M j.succ)))
          (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) b = _
        rw [pinEdge_blockDiag_inl]; dsimp only [blocksMat]
        have h0 : Function.update M 0 (pinEdge (M 0) u v b) 0 = pinEdge (M 0) u v b := Function.update_self 0 _ M
        have hS : (fun j : Fin n => Function.update M 0 (pinEdge (M 0) u v b) j.succ) = fun j : Fin n => M j.succ :=
          funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ M
        rw [h0, hS]
      · change pinEdge (blockDiag (M 0) (blocksMat (fun j => d j.succ) (fun j => M j.succ)))
          (finSumFinEquiv (.inr (blockIdx (fun j => d j.succ) i' u)))
          (finSumFinEquiv (.inr (blockIdx (fun j => d j.succ) i' v))) b = _
        rw [pinEdge_blockDiag_inr, pinEdge_blocksMat (fun j => d j.succ) (fun j => M j.succ) i' u v b]
        dsimp only [blocksMat]
        have h0 : Function.update M i'.succ (pinEdge (M i'.succ) u v b) 0 = M 0 :=
          Function.update_of_ne (Fin.succ_ne_zero i').symm _ M
        have hS : (fun j : Fin n => Function.update M i'.succ (pinEdge (M i'.succ) u v b) j.succ) =
            Function.update (fun j => M j.succ) i' (pinEdge (M i'.succ) u v b) := by
          funext j; by_cases hj : j = i'
          · subst hj; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hj), Function.update_of_ne hj]
        rw [h0, hS]

private theorem pinEdgeList_append {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    (xs ys : List ((Fin K × Fin K) × Bool)) : pinEdgeList B (xs ++ ys) = pinEdgeList (pinEdgeList B ys) xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [pinEdgeList, ih]

private def pinEdgeListRev {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A) :
    List ((Fin K × Fin K) × Bool) → Matrix (Fin K) (Fin K) A
  | [] => B | (e, b) :: rest => pinEdgeListRev (pinEdge B e.1 e.2 b) rest

private theorem pinEdgeListRev_eq_pinEdgeList {A : Type*} [Zero A] {K : Nat}
    (B : Matrix (Fin K) (Fin K) A) (L : List ((Fin K × Fin K) × Bool)) :
    pinEdgeListRev B L = pinEdgeList B L.reverse := by
  induction L generalizing B with
  | nil => rfl | cons hd _ ih => rcases hd with ⟨e, b⟩; simp [pinEdgeListRev, pinEdgeList_append, ih, pinEdgeList]

private theorem pinEdgeList_perm_eq {A : Type*} [Zero A] {K : Nat} (B : Matrix (Fin K) (Fin K) A)
    {L₁ L₂ : List ((Fin K × Fin K) × Bool)} (hpw : L₁.Pairwise fun x y => x.1.1 ≠ y.1.1) (hperm : L₁.Perm L₂) :
    pinEdgeList B L₁ = pinEdgeList B L₂ := by
  induction hperm generalizing B with
  | nil => rfl
  | cons _ _ ih => rw [List.pairwise_cons] at hpw; simp [pinEdgeList, ih B hpw.2]
  | swap _ _ _ =>
      rw [List.pairwise_cons] at hpw; have hxy := (hpw.1 _ List.mem_cons_self).symm
      dsimp [pinEdgeList]; rw [pinEdge_comm _ hxy]
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ B hpw).trans (ih₂ B (hpw.perm h₁ fun h => h.symm))

private abbrev varBlockDim {n : Nat} (Φ : ThreeCNF n) (v : Fin n) : Nat := 1 + 4 * posCount (balanceThreeCNF Φ) v
private abbrev clBlockDim {n : Nat} (Φ : ThreeCNF n) (_ : Fin (balanceThreeCNF Φ).length) : Nat := 10

/-- Base vertex dimension `blaserBaseDim Φ` stacking all `n` balanced variable selector gadgets
and `(balanceThreeCNF Φ).length` ten-vertex clause gadgets. -/
@[reducible] def blaserBaseDim {n : Nat} (Φ : ThreeCNF n) : Nat := blocksDim (varBlockDim Φ) + blocksDim (clBlockDim Φ)

private def varIdx {n : Nat} (Φ : ThreeCNF n) (v : Fin n) (r : Fin (varBlockDim Φ v)) : Fin (blaserBaseDim Φ) :=
  finSumFinEquiv (.inl (blockIdx (varBlockDim Φ) v r))

private def clauseIdx {n : Nat} (Φ : ThreeCNF n) (c : Fin (balanceThreeCNF Φ).length) (r : Fin 10) :
    Fin (blaserBaseDim Φ) := finSumFinEquiv (.inr (blockIdx (clBlockDim Φ) c r))

private def blaserIntBaseMat {n : Nat} (Φ : ThreeCNF n) :
    Matrix (Fin (blaserBaseDim Φ)) (Fin (blaserBaseDim Φ)) ℤ :=
  blockDiag (blocksMat (varBlockDim Φ) fun v => selMat (posCount (balanceThreeCNF Φ) v))
    (blocksMat (clBlockDim Φ) fun _ => clauseMat10)

/-- Base block-diagonal matrix over `A` before splicing the `3 * (balanceThreeCNF Φ).length`
paired equality gadgets. -/
def blaserBaseMat (A : Type*) [Ring A] {n : Nat} (Φ : ThreeCNF n) :
    Matrix (Fin (blaserBaseDim Φ)) (Fin (blaserBaseDim Φ)) A := (blaserIntBaseMat Φ).map (Int.castRingHom A)

private abbrev LitSlot {n : Nat} (Φ : ThreeCNF n) := Σ v : Fin n, Fin (posCount (balanceThreeCNF Φ) v)

private def litSlotList {n : Nat} (Φ : ThreeCNF n) : List (LitSlot Φ) :=
  (List.finRange n).flatMap fun v => (List.finRange (posCount (balanceThreeCNF Φ) v)).map fun s => ⟨v, s⟩

private theorem litSlotList_length {n : Nat} (Φ : ThreeCNF n) :
    (litSlotList Φ).length = 3 * (balanceThreeCNF Φ).length / 2 := by
  let Φb := balanceThreeCNF Φ; have hsum := sum_pos_neg_eq Φb
  have heq : ∀ v : Fin n, posCount Φb v + negCount Φb v = 2 * posCount Φb v :=
    fun v => by rw [(balanceThreeCNF_counts Φ v).1]; ring
  simp_rw [heq, ← Finset.mul_sum] at hsum; unfold litSlotList
  rw [List.length_flatMap, list_finRange_sum_eq_finset]
  have hm : ∑ v : Fin n, (List.map (fun s : Fin (posCount Φb v) => (⟨v, s⟩ : LitSlot Φ))
      (List.finRange (posCount Φb v))).length = ∑ v : Fin n, posCount Φb v :=
    Finset.sum_congr rfl fun v _ => by simp
  have h2 : ∑ v : Fin n, posCount Φb v = 3 * Φb.length / 2 := by
    calc ∑ v : Fin n, posCount Φb v = (2 * ∑ v : Fin n, posCount Φb v) / 2 := (Nat.mul_div_right _ (by decide)).symm
      _ = 3 * Φb.length / 2 := by rw [hsum]
  rw [hm, h2]

private theorem litSlotList_nodup {n : Nat} (Φ : ThreeCNF n) : (litSlotList Φ).Nodup := by
  unfold litSlotList; rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (fun s₁ s₂ h => by cases h; rfl), ?_⟩
  refine (List.nodup_finRange n).imp fun {v₁ v₂} hne p hp1 hp2 => ?_
  simp only [List.mem_map] at hp1 hp2; rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h2⟩
  exact hne (congrArg Sigma.fst h2).symm

private theorem mem_litSlotList {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) : p ∈ litSlotList Φ :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private def slotAt {n : Nat} (Φ : ThreeCNF n) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) : LitSlot Φ :=
  let l := litSlotList Φ; l[μ.val]'(by rw [litSlotList_length]; exact μ.isLt)

private def slotIdx {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) : Fin (3 * (balanceThreeCNF Φ).length / 2) :=
  ⟨(litSlotList Φ).idxOf p, by rw [← litSlotList_length]; exact List.idxOf_lt_length_of_mem (mem_litSlotList Φ p)⟩

private theorem slotAt_slotIdx {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) : slotAt Φ (slotIdx Φ p) = p := by
  unfold slotAt slotIdx; dsimp only; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_litSlotList Φ p))

private theorem slotIdx_slotAt {n : Nat} (Φ : ThreeCNF n) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) :
    slotIdx Φ (slotAt Φ μ) = μ :=
  Fin.ext ((litSlotList_nodup Φ).idxOf_getElem (i := μ.val) (by rw [litSlotList_length]; exact μ.isLt))

private theorem slotAt_inj {n : Nat} (Φ : ThreeCNF n) {μ₁ μ₂ : Fin (3 * (balanceThreeCNF Φ).length / 2)}
    (h : slotAt Φ μ₁ = slotAt Φ μ₂) : μ₁ = μ₂ := by rw [← slotIdx_slotAt Φ μ₁, ← slotIdx_slotAt Φ μ₂, h]

private def slotPosLit {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) : Fin (3 * (balanceThreeCNF Φ).length) :=
  let l := litIndicesOf (balanceThreeCNF Φ) p.1 true; l[p.2.val]'p.2.isLt

private def slotNegLit {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) : Fin (3 * (balanceThreeCNF Φ).length) :=
  let l := litIndicesOf (balanceThreeCNF Φ) p.1 false
  l[p.2.val]'(by change _ < negCount (balanceThreeCNF Φ) p.1; rw [← (balanceThreeCNF_counts Φ p.1).1]; exact p.2.isLt)

private theorem litAt_slotPosLit {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) :
    litAt (balanceThreeCNF Φ) (slotPosLit Φ p) = (p.1, true) := by
  have h := (List.mem_filter.mp (List.getElem_mem (l := litIndicesOf (balanceThreeCNF Φ) p.1 true)
    (n := p.2.val) p.2.isLt)).2
  dsimp only [slotPosLit]; simpa using h

private theorem litAt_slotNegLit {n : Nat} (Φ : ThreeCNF n) (p : LitSlot Φ) :
    litAt (balanceThreeCNF Φ) (slotNegLit Φ p) = (p.1, false) := by
  have hlt : p.2.val < (litIndicesOf (balanceThreeCNF Φ) p.1 false).length := by
    change _ < negCount (balanceThreeCNF Φ) p.1; rw [← (balanceThreeCNF_counts Φ p.1).1]; exact p.2.isLt
  have h := (List.mem_filter.mp (List.getElem_mem (l := litIndicesOf (balanceThreeCNF Φ) p.1 false)
    (n := p.2.val) hlt)).2
  dsimp only [slotNegLit]; simpa using h

private theorem slotPosLit_inj {n : Nat} (Φ : ThreeCNF n) {p₁ p₂ : LitSlot Φ}
    (h : slotPosLit Φ p₁ = slotPosLit Φ p₂) : p₁ = p₂ := by
  have hv := congrArg (fun k => (litAt (balanceThreeCNF Φ) k).1) h
  rw [litAt_slotPosLit, litAt_slotPosLit] at hv
  rcases p₁ with ⟨v, s₁⟩; rcases p₂ with ⟨w, s₂⟩; dsimp only at hv; subst hv
  have hnd : (litIndicesOf (balanceThreeCNF Φ) v true).Nodup := (List.nodup_finRange _).filter _
  dsimp only [slotPosLit] at h; exact congrArg (Sigma.mk v) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))

private theorem slotNegLit_inj {n : Nat} (Φ : ThreeCNF n) {p₁ p₂ : LitSlot Φ}
    (h : slotNegLit Φ p₁ = slotNegLit Φ p₂) : p₁ = p₂ := by
  have hv := congrArg (fun k => (litAt (balanceThreeCNF Φ) k).1) h
  rw [litAt_slotNegLit, litAt_slotNegLit] at hv
  rcases p₁ with ⟨v, s₁⟩; rcases p₂ with ⟨w, s₂⟩; dsimp only at hv; subst hv
  have hnd : (litIndicesOf (balanceThreeCNF Φ) v false).Nodup := (List.nodup_finRange _).filter _
  dsimp only [slotNegLit] at h; exact congrArg (Sigma.mk v) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))

private theorem slotPosLit_ne_slotNegLit {n : Nat} (Φ : ThreeCNF n) (p₁ p₂ : LitSlot Φ) :
    slotPosLit Φ p₁ ≠ slotNegLit Φ p₂ := fun h => by
  have hp := congrArg (fun k => (litAt (balanceThreeCNF Φ) k).2) h
  rw [litAt_slotPosLit, litAt_slotNegLit] at hp; cases hp

private theorem exists_slot_of_lit {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * (balanceThreeCNF Φ).length)) :
    (∃ p : LitSlot Φ, k = slotPosLit Φ p) ∨ (∃ p : LitSlot Φ, k = slotNegLit Φ p) := by
  let v := (litAt (balanceThreeCNF Φ) k).1; cases hpol : (litAt (balanceThreeCNF Φ) k).2
  · right; have hkmem : k ∈ litIndicesOf (balanceThreeCNF Φ) v false :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [beq_iff_eq]; exact Prod.ext rfl hpol⟩
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hkmem
    have hlt' : idx < posCount (balanceThreeCNF Φ) v := by
      change idx < negCount (balanceThreeCNF Φ) v at hlt; rw [← (balanceThreeCNF_counts Φ v).1] at hlt; exact hlt
    exact ⟨⟨v, ⟨idx, hlt'⟩⟩, by dsimp [slotNegLit]; exact hget.symm⟩
  · left; have hkmem : k ∈ litIndicesOf (balanceThreeCNF Φ) v true :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [beq_iff_eq]; exact Prod.ext rfl hpol⟩
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hkmem
    exact ⟨⟨v, ⟨idx, hlt⟩⟩, by dsimp [slotPosLit]; exact hget.symm⟩

private def clOf {m : Nat} (k : Fin (3 * m)) : Fin m := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
private def clSlotOf {m : Nat} (k : Fin (3 * m)) : Fin 3 := ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem clauseBridgeEdge_inj {s₁ s₂ : Fin 3}
    (h : (clauseBridgeEdge s₁).1 = (clauseBridgeEdge s₂).1) : s₁ = s₂ := by
  fin_cases s₁ <;> fin_cases s₂ <;> first | rfl | cases h

private theorem clauseIdx_bridge_inj {n : Nat} (Φ : ThreeCNF n) {k₁ k₂ : Fin (3 * (balanceThreeCNF Φ).length)}
    (h : clauseIdx Φ (clOf k₁) (clauseBridgeEdge (clSlotOf k₁)).1 =
         clauseIdx Φ (clOf k₂) (clauseBridgeEdge (clSlotOf k₂)).1) : k₁ = k₂ := by
  have hc := blockIdx_fst_inj (Sum.inr.inj (finSumFinEquiv.injective h))
  have hs := blockIdx_snd_inj (clOf k₂) (hc ▸ Sum.inr.inj (finSumFinEquiv.injective h))
  have hslot : clSlotOf k₁ = clSlotOf k₂ := clauseBridgeEdge_inj hs
  have hv1 : k₁.val = 3 * (clOf k₁).val + (clSlotOf k₁).val := by dsimp [clOf, clSlotOf]; omega
  have hv2 : k₂.val = 3 * (clOf k₂).val + (clSlotOf k₂).val := by dsimp [clOf, clSlotOf]; omega
  exact Fin.ext (by rw [hv1, hv2, hc, hslot])

private def posSpec {A : Type*} {n : Nat} (Φ : ThreeCNF n) (C : Matrix (Fin 3) (Fin 3) A)
    (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) : SpliceSpec A (blaserBaseDim Φ) :=
  let p := slotAt Φ μ; let se := selPosEdge (posCount (balanceThreeCNF Φ) p.1) p.2; let k := slotNegLit Φ p
  ⟨varIdx Φ p.1 se.1, varIdx Φ p.1 se.2,
   clauseIdx Φ (clOf k) (clauseBridgeEdge (clSlotOf k)).1, clauseIdx Φ (clOf k) (clauseBridgeEdge (clSlotOf k)).2, C⟩

private def negSpec {A : Type*} {n : Nat} (Φ : ThreeCNF n) (C : Matrix (Fin 3) (Fin 3) A)
    (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) : SpliceSpec A (blaserBaseDim Φ) :=
  let p := slotAt Φ μ; let se := selNegEdge (posCount (balanceThreeCNF Φ) p.1) p.2; let k := slotPosLit Φ p
  ⟨varIdx Φ p.1 se.1, varIdx Φ p.1 se.2,
   clauseIdx Φ (clOf k) (clauseBridgeEdge (clSlotOf k)).1, clauseIdx Φ (clOf k) (clauseBridgeEdge (clSlotOf k)).2, C⟩

private def blaserSpecsAux {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    List (Fin (3 * (balanceThreeCNF Φ).length / 2)) → List (SpliceSpec A (blaserBaseDim Φ))
  | [] => [] | μ :: rest => posSpec Φ (cs μ) μ :: negSpec Φ (cs μ) μ :: blaserSpecsAux Φ cs rest

/-- Ordered paired equality-splice list of length `3 * (balanceThreeCNF Φ).length` assigning the
same commutator core `cs μ` to both `(μ_+, μ_-)` of opposite-literal pair `μ` (`[Blaser13-E3]`). -/
def blaserSplices {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    List (SpliceSpec A (blaserBaseDim Φ)) :=
  blaserSpecsAux Φ cs (List.finRange (3 * (balanceThreeCNF Φ).length / 2)).reverse

/-- Full Bläser Cayley-determinant reduction matrix for `Φ : ThreeCNF n` with slot gadgets `cs`. -/
def blaserMatrix {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    Matrix (Fin (stageDim3 (blaserBaseDim Φ) (blaserSplices Φ cs).length))
           (Fin (stageDim3 (blaserBaseDim Φ) (blaserSplices Φ cs).length)) A :=
  splicePrefixList (blaserBaseMat A Φ) (blaserSplices Φ cs)

private theorem blaser_var_row_ne_clause {n : Nat} (Φ : ThreeCNF n) (v : Fin n)
    (r₁ : Fin (varBlockDim Φ v)) (c : Fin (balanceThreeCNF Φ).length) (r₂ : Fin 10) :
    varIdx Φ v r₁ ≠ clauseIdx Φ c r₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)

private theorem mem_blaserSpecsAux {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) {s : SpliceSpec A (blaserBaseDim Φ)} :
    ∀ {ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))},
      s ∈ blaserSpecsAux Φ cs ts ↔ ∃ μ ∈ ts, s = posSpec Φ (cs μ) μ ∨ s = negSpec Φ (cs μ) μ
  | [] => ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩
  | μ :: rest => by
      simp only [blaserSpecsAux, List.mem_cons]; constructor
      · rintro (rfl | rfl | h)
        · exact ⟨μ, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨μ, Or.inl rfl, Or.inr rfl⟩
        · obtain ⟨μ', hm, ho⟩ := (mem_blaserSpecsAux Φ cs).mp h; exact ⟨μ', Or.inr hm, ho⟩
      · rintro ⟨μ', rfl | hm, rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((mem_blaserSpecsAux Φ cs).mpr ⟨μ', hm, Or.inl rfl⟩))
        · exact Or.inr (Or.inr ((mem_blaserSpecsAux Φ cs).mpr ⟨μ', hm, Or.inr rfl⟩))

private theorem varIdx_slot_eq {n : Nat} (Φ : ThreeCNF n) (μ₁ μ₂ : Fin (3 * (balanceThreeCNF Φ).length / 2))
    (f₁ f₂ : (p : LitSlot Φ) → Fin (varBlockDim Φ p.1))
    (h : varIdx Φ (slotAt Φ μ₁).1 (f₁ (slotAt Φ μ₁)) = varIdx Φ (slotAt Φ μ₂).1 (f₂ (slotAt Φ μ₂))) :
    ∃ _ : (slotAt Φ μ₁).1 = (slotAt Φ μ₂).1, (f₁ (slotAt Φ μ₁)).val = (f₂ (slotAt Φ μ₂)).val := by
  have hv := blockIdx_fst_inj (Sum.inl.inj (finSumFinEquiv.injective h)); refine ⟨hv, ?_⟩
  rcases h1 : slotAt Φ μ₁ with ⟨v₁, s₁⟩; rcases h2 : slotAt Φ μ₂ with ⟨v₂, s₂⟩
  rw [h1, h2] at h hv; dsimp only at hv; subst hv
  exact congrArg Fin.val (blockIdx_snd_inj v₁ (Sum.inl.inj (finSumFinEquiv.injective h)))

private theorem blaserSpecsAux_pairwise {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    ∀ (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))), ts.Nodup →
      (blaserSpecsAux Φ cs ts).Pairwise fun s₁ s₂ =>
        s₁.u ≠ s₂.u ∧ s₁.u ≠ s₂.u' ∧ s₁.u' ≠ s₂.u ∧ s₁.u' ≠ s₂.u'
  | [], _ => List.Pairwise.nil
  | μ :: rest, ht => by
      rw [List.nodup_cons] at ht
      have hpn_u : ∀ μ₁ μ₂, (posSpec Φ (cs μ₁) μ₁).u ≠ (negSpec Φ (cs μ₂) μ₂).u := fun μ₁ μ₂ h => by
        obtain ⟨hv1, hv2⟩ := varIdx_slot_eq Φ μ₁ μ₂ (fun p => (selPosEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1)
          (fun p => (selNegEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1) h
        rcases h1 : slotAt Φ μ₁ with ⟨v₁, _⟩; rcases h2 : slotAt Φ μ₂ with ⟨v₂, _⟩
        rw [h1, h2] at hv1 hv2; dsimp only at hv1 hv2; subst hv1; dsimp [selPosEdge, selNegEdge] at hv2; omega
      have hpn_u' : ∀ μ₁ μ₂, (posSpec Φ (cs μ₁) μ₁).u' ≠ (negSpec Φ (cs μ₂) μ₂).u' := fun μ₁ μ₂ h =>
        slotPosLit_ne_slotNegLit Φ (slotAt Φ μ₂) (slotAt Φ μ₁) (clauseIdx_bridge_inj Φ h).symm
      have hself_ne : ∀ (pol : Bool) {μ₁ μ₂}, μ₁ ≠ μ₂ →
          (if pol then posSpec Φ (cs μ₁) μ₁ else negSpec Φ (cs μ₁) μ₁).u ≠
          (if pol then posSpec Φ (cs μ₂) μ₂ else negSpec Φ (cs μ₂) μ₂).u := fun pol μ₁ μ₂ hne h => by
        apply hne (slotAt_inj Φ ?_); cases pol
        · obtain ⟨hv1, hv2⟩ := varIdx_slot_eq Φ μ₁ μ₂
            (fun p => (selNegEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1)
            (fun p => (selNegEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1) h
          rcases h1 : slotAt Φ μ₁ with ⟨v₁, _⟩; rcases h2 : slotAt Φ μ₂ with ⟨v₂, _⟩
          rw [h1, h2] at hv1 hv2; dsimp only at hv1 hv2; subst hv1
          dsimp [selNegEdge] at hv2; exact congrArg (Sigma.mk v₁) (Fin.ext (by omega))
        · obtain ⟨hv1, hv2⟩ := varIdx_slot_eq Φ μ₁ μ₂
            (fun p => (selPosEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1)
            (fun p => (selPosEdge (posCount (balanceThreeCNF Φ) p.1) p.2).1) h
          rcases h1 : slotAt Φ μ₁ with ⟨v₁, _⟩; rcases h2 : slotAt Φ μ₂ with ⟨v₂, _⟩
          rw [h1, h2] at hv1 hv2; dsimp only at hv1 hv2; subst hv1
          dsimp [selPosEdge] at hv2; exact congrArg (Sigma.mk v₁) (Fin.ext (by omega))
      have hsep : ∀ {μ'} (_ : μ' ∈ rest) (b₁ b₂ : Bool),
          let s₁ := if b₁ then posSpec Φ (cs μ) μ else negSpec Φ (cs μ) μ
          let s₂ := if b₂ then posSpec Φ (cs μ') μ' else negSpec Φ (cs μ') μ'
          s₁.u ≠ s₂.u ∧ s₁.u ≠ s₂.u' ∧ s₁.u' ≠ s₂.u ∧ s₁.u' ≠ s₂.u' := fun {μ'} hm b₁ b₂ => by
        have hne : μ ≠ μ' := fun h => ht.1 (h ▸ hm)
        cases b₁ <;> cases b₂ <;> refine ⟨?_, blaser_var_row_ne_clause _ _ _ _ _,
            (blaser_var_row_ne_clause _ _ _ _ _).symm, ?_⟩
        · exact hself_ne false hne
        · exact fun h => hne (slotAt_inj Φ (slotPosLit_inj Φ (clauseIdx_bridge_inj Φ h)))
        · exact (hpn_u μ' μ).symm
        · exact (hpn_u' μ' μ).symm
        · exact hpn_u μ μ'
        · exact hpn_u' μ μ'
        · exact hself_ne true hne
        · exact fun h => hne (slotAt_inj Φ (slotNegLit_inj Φ (clauseIdx_bridge_inj Φ h)))
      refine List.pairwise_cons.mpr ⟨fun s' hs' => ?_, List.pairwise_cons.mpr ⟨fun s' hs' => ?_,
          blaserSpecsAux_pairwise Φ cs rest ht.2⟩⟩
      · rcases List.mem_cons.mp hs' with rfl | hrest
        · exact ⟨hpn_u μ μ, blaser_var_row_ne_clause _ _ _ _ _, (blaser_var_row_ne_clause _ _ _ _ _).symm, hpn_u' μ μ⟩
        · obtain ⟨μ', hm, rfl | rfl⟩ := (mem_blaserSpecsAux Φ cs).mp hrest
          exact hsep hm true true; exact hsep hm true false
      · obtain ⟨μ', hm, rfl | rfl⟩ := (mem_blaserSpecsAux Φ cs).mp hs'
        exact hsep hm false true; exact hsep hm false false

private theorem blaserSpecsAux_valid {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (hC : ∀ μ, IsEqCoreMatrix (cs μ)) (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))) :
    ∀ s ∈ blaserSpecsAux Φ cs ts, s.u ≠ s.u' ∧ s.v ≠ s.v' ∧
      blaserBaseMat A Φ s.u s.v = 1 ∧ blaserBaseMat A Φ s.u' s.v' = 1 ∧ IsEqCoreMatrix s.C := by
  intro s hs; obtain ⟨μ, _, hsm⟩ := (mem_blaserSpecsAux Φ cs).mp hs
  have hcl : ∀ t : Fin 3, clauseMat10 (clauseBridgeEdge t).1 (clauseBridgeEdge t).2 = 1 :=
    fun t => by fin_cases t <;> decide
  have hbase_v : ∀ (v : Fin n) (r c : Fin (varBlockDim Φ v)),
      blaserBaseMat A Φ (varIdx Φ v r) (varIdx Φ v c) = ((selMat (posCount (balanceThreeCNF Φ) v) r c : ℤ) : A) :=
    fun v r c => by
      change (Int.castRingHom A) (blaserIntBaseMat Φ (varIdx Φ v r) (varIdx Φ v c)) =
        (Int.castRingHom A) (selMat (posCount (balanceThreeCNF Φ) v) r c)
      congr 1; dsimp only [blaserIntBaseMat, varIdx, blockDiag, Matrix.of_apply]; simp only [Equiv.symm_apply_apply]
      exact blocksMat_entry (varBlockDim Φ) (fun v => selMat (posCount (balanceThreeCNF Φ) v)) v r c
  have hbase_c : ∀ (c : Fin (balanceThreeCNF Φ).length) (r c' : Fin 10),
      blaserBaseMat A Φ (clauseIdx Φ c r) (clauseIdx Φ c c') = ((clauseMat10 r c' : ℤ) : A) :=
    fun c r c' => by
      change (Int.castRingHom A) (blaserIntBaseMat Φ (clauseIdx Φ c r) (clauseIdx Φ c c')) =
        (Int.castRingHom A) (clauseMat10 r c')
      congr 1; dsimp only [blaserIntBaseMat, clauseIdx, blockDiag, Matrix.of_apply]; simp only [Equiv.symm_apply_apply]
      exact blocksMat_entry (clBlockDim Φ) (fun _ => clauseMat10) c r c'
  rcases hsm with rfl | rfl <;> dsimp only [posSpec, negSpec]
  · refine ⟨blaser_var_row_ne_clause _ _ _ _ _, blaser_var_row_ne_clause _ _ _ _ _, ?_, ?_, hC μ⟩
    · rw [hbase_v]; simp [selMat, selPosEdge]; omega
    · rw [hbase_c, hcl, Int.cast_one]
  · refine ⟨blaser_var_row_ne_clause _ _ _ _ _, blaser_var_row_ne_clause _ _ _ _ _, ?_, ?_, hC μ⟩
    · rw [hbase_v]; simp [selMat, selNegEdge]; omega
    · rw [hbase_c, hcl, Int.cast_one]

private def varPinsAux {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) :
    List (Fin (3 * (balanceThreeCNF Φ).length / 2)) →
    (v : Fin n) → List ((Fin (varBlockDim Φ v) × Fin (varBlockDim Φ v)) × Bool)
  | [], _ => []
  | μ :: rest, v =>
      let p := slotAt Φ μ
      let tail := varPinsAux Φ f rest v
      if h : p.1 = v then
        (h ▸ selPosEdge (posCount (balanceThreeCNF Φ) p.1) p.2, (f μ).1) ::
        (h ▸ selNegEdge (posCount (balanceThreeCNF Φ) p.1) p.2, (f μ).2) :: tail
      else tail

private def clPinsAux {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) :
    List (Fin (3 * (balanceThreeCNF Φ).length / 2)) →
    Fin (balanceThreeCNF Φ).length → List ((Fin 10 × Fin 10) × Bool)
  | [], _ => []
  | μ :: rest, c =>
      let p := slotAt Φ μ
      let kNeg := slotNegLit Φ p
      let kPos := slotPosLit Φ p
      let t1 := clPinsAux Φ f rest c
      let t2 := if clOf kPos = c then (clauseBridgeEdge (clSlotOf kPos), (f μ).2) :: t1 else t1
      if clOf kNeg = c then (clauseBridgeEdge (clSlotOf kNeg), (f μ).1) :: t2 else t2

private def buildPairBits {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) :
    (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))) →
    Fin (blaserSpecsAux Φ cs ts).length → Bool
  | [], i => i.elim0
  | μ :: rest, ⟨0, _⟩ => (f μ).1
  | μ :: rest, ⟨1, _⟩ => (f μ).2
  | _ :: rest, ⟨k + 2, hk⟩ => buildPairBits Φ cs f rest ⟨k, by
      dsimp only [blaserSpecsAux, List.length_cons] at hk; omega⟩

private def extractPairBits {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))) →
    (Fin (blaserSpecsAux Φ cs ts).length → Bool) →
    (Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
  | [], _, _ => (false, false)
  | μ :: rest, b, μ' =>
      if μ' = μ then (b ⟨0, by dsimp [blaserSpecsAux]; omega⟩, b ⟨1, by dsimp [blaserSpecsAux]; omega⟩)
      else extractPairBits Φ cs rest (fun i => b ⟨i.val + 2, by dsimp [blaserSpecsAux]; omega⟩) μ'

private theorem buildPairBits_congr {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    {f₁ f₂ : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool} :
    ∀ (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))),
      (∀ μ ∈ ts, f₁ μ = f₂ μ) → buildPairBits Φ cs f₁ ts = buildPairBits Φ cs f₂ ts
  | [], _ => funext fun i => i.elim0
  | μ :: rest, h => funext fun ⟨m, hm⟩ => by
      have hμ := h μ List.mem_cons_self
      rcases m with _ | _ | m
      · exact congrArg Prod.fst hμ
      · exact congrArg Prod.snd hμ
      · exact congrFun (buildPairBits_congr Φ cs rest fun μ' hμ' => h μ' (List.mem_cons_of_mem _ hμ')) _

private theorem buildPairBits_extractPairBits {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) :
    ∀ (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))), ts.Nodup →
      ∀ (b : Fin (blaserSpecsAux Φ cs ts).length → Bool),
        buildPairBits Φ cs (extractPairBits Φ cs ts b) ts = b
  | [], _, _ => funext fun i => i.elim0
  | μ :: rest, hnd, b => funext fun ⟨m, hm⟩ => by
      rw [List.nodup_cons] at hnd
      rcases m with _ | _ | m
      · simp [buildPairBits, extractPairBits]
      · simp [buildPairBits, extractPairBits]
      · have hcongr : buildPairBits Φ cs (extractPairBits Φ cs (μ :: rest) b) rest =
            buildPairBits Φ cs (extractPairBits Φ cs rest
              fun k => b ⟨k.val + 2, by dsimp [blaserSpecsAux]; omega⟩) rest :=
          buildPairBits_congr Φ cs rest fun μ' hμ' => by
            have hne : μ' ≠ μ := fun h => hnd.1 (h ▸ hμ'); simp [extractPairBits, hne]
        exact congrFun (hcongr.trans (buildPairBits_extractPairBits Φ cs rest hnd.2 _))
          ⟨m, by dsimp only [blaserSpecsAux, List.length_cons] at hm; omega⟩

private theorem extractPairBits_buildPairBits {A : Type*} {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) :
    ∀ (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))) {μ},
      μ ∈ ts → extractPairBits Φ cs ts (buildPairBits Φ cs f ts) μ = f μ
  | [], _, h => False.elim (List.not_mem_nil h)
  | μ' :: rest, μ, h => by
      dsimp only [extractPairBits]; by_cases hμ : μ = μ'; (subst hμ; simp [buildPairBits])
      · rw [ite_neg'' hμ]
        have hsub : (fun k : Fin (blaserSpecsAux Φ cs rest).length =>
            buildPairBits Φ cs f (μ' :: rest) ⟨k.val + 2, by dsimp [blaserSpecsAux]; omega⟩) =
            buildPairBits Φ cs f rest := funext fun _ => rfl
        rw [hsub]; exact extractPairBits_buildPairBits Φ cs f rest ((List.mem_cons.mp h).resolve_left hμ)

private theorem cayleyDet_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {K : Nat}
    (M : Matrix (Fin K) (Fin K) A) : cayleyDet (M.map φ) = φ (cayleyDet M) := by
  unfold cayleyDet; rw [map_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_list_prod, List.map_map]; rfl

private theorem pinEdge_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {K : Nat}
    (M : Matrix (Fin K) (Fin K) A) (u v : Fin K) (b : Bool) :
    pinEdge (M.map φ) u v b = (pinEdge M u v b).map φ := by
  ext r c; cases b <;> by_cases h1 : r = u <;> by_cases h2 : c = v <;> simp [pinEdge, h1, h2]

private theorem forceOrDrop_eq {A : Type*} [Zero A] {K : Nat} (M : Matrix (Fin K) (Fin K) A)
    (u v u' v' : Fin K) (bit : Bool) :
    (if bit then forceBoth M u v u' v' else dropBoth M u v u' v') = pinEdge (pinEdge M u v bit) u' v' bit := by
  cases bit <;> rfl

private theorem posSpec_rw {A : Type*} {n : Nat} (Φ : ThreeCNF n) (C : Matrix (Fin 3) (Fin 3) A)
    {μ : Fin (3 * (balanceThreeCNF Φ).length / 2)} {v₀ : Fin n} {s₀ : Fin (posCount (balanceThreeCNF Φ) v₀)}
    (hp : slotAt Φ μ = ⟨v₀, s₀⟩) :
    posSpec Φ C μ = ⟨varIdx Φ v₀ (selPosEdge (posCount (balanceThreeCNF Φ) v₀) s₀).1,
      varIdx Φ v₀ (selPosEdge (posCount (balanceThreeCNF Φ) v₀) s₀).2,
      clauseIdx Φ (clOf (slotNegLit Φ ⟨v₀, s₀⟩)) (clauseBridgeEdge (clSlotOf (slotNegLit Φ ⟨v₀, s₀⟩))).1,
      clauseIdx Φ (clOf (slotNegLit Φ ⟨v₀, s₀⟩)) (clauseBridgeEdge (clSlotOf (slotNegLit Φ ⟨v₀, s₀⟩))).2, C⟩ := by
  dsimp only [posSpec]; rw [hp]

private theorem negSpec_rw {A : Type*} {n : Nat} (Φ : ThreeCNF n) (C : Matrix (Fin 3) (Fin 3) A)
    {μ : Fin (3 * (balanceThreeCNF Φ).length / 2)} {v₀ : Fin n} {s₀ : Fin (posCount (balanceThreeCNF Φ) v₀)}
    (hp : slotAt Φ μ = ⟨v₀, s₀⟩) :
    negSpec Φ C μ = ⟨varIdx Φ v₀ (selNegEdge (posCount (balanceThreeCNF Φ) v₀) s₀).1,
      varIdx Φ v₀ (selNegEdge (posCount (balanceThreeCNF Φ) v₀) s₀).2,
      clauseIdx Φ (clOf (slotPosLit Φ ⟨v₀, s₀⟩)) (clauseBridgeEdge (clSlotOf (slotPosLit Φ ⟨v₀, s₀⟩))).1,
      clauseIdx Φ (clOf (slotPosLit Φ ⟨v₀, s₀⟩)) (clauseBridgeEdge (clSlotOf (slotPosLit Φ ⟨v₀, s₀⟩))).2, C⟩ := by
  dsimp only [negSpec]; rw [hp]

private theorem pinPairList_blaser_cons {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
    (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) (rest : List (Fin (3 * (balanceThreeCNF Φ).length / 2)))
    (B : Matrix (Fin (blaserBaseDim Φ)) (Fin (blaserBaseDim Φ)) A) :
    pinPairList B (blaserSpecsAux Φ cs (μ :: rest)) (buildPairBits Φ cs f (μ :: rest)) =
      pinPairList
        (pinEdge (pinEdge (pinEdge (pinEdge B
          (posSpec Φ (cs μ) μ).u (posSpec Φ (cs μ) μ).v (f μ).1)
          (posSpec Φ (cs μ) μ).u' (posSpec Φ (cs μ) μ).v' (f μ).1)
          (negSpec Φ (cs μ) μ).u (negSpec Φ (cs μ) μ).v (f μ).2)
          (negSpec Φ (cs μ) μ).u' (negSpec Φ (cs μ) μ).v' (f μ).2)
        (blaserSpecsAux Φ cs rest) (buildPairBits Φ cs f rest) := by
  let B₁ := if (f μ).1 then forceBoth B (posSpec Φ (cs μ) μ).u (posSpec Φ (cs μ) μ).v
      (posSpec Φ (cs μ) μ).u' (posSpec Φ (cs μ) μ).v'
    else dropBoth B (posSpec Φ (cs μ) μ).u (posSpec Φ (cs μ) μ).v
      (posSpec Φ (cs μ) μ).u' (posSpec Φ (cs μ) μ).v'
  let B₂ := if (f μ).2 then forceBoth B₁ (negSpec Φ (cs μ) μ).u (negSpec Φ (cs μ) μ).v
      (negSpec Φ (cs μ) μ).u' (negSpec Φ (cs μ) μ).v'
    else dropBoth B₁ (negSpec Φ (cs μ) μ).u (negSpec Φ (cs μ) μ).v
      (negSpec Φ (cs μ) μ).u' (negSpec Φ (cs μ) μ).v'
  have hstep : pinPairList B (blaserSpecsAux Φ cs (μ :: rest)) (buildPairBits Φ cs f (μ :: rest)) =
      pinPairList B₂ (blaserSpecsAux Φ cs rest) (buildPairBits Φ cs f rest) := rfl
  rw [hstep]; dsimp only [B₂, B₁]; rw [forceOrDrop_eq, forceOrDrop_eq]

private theorem varPinsAux_cons_pos {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2))
    (rest) {v : Fin n} {s : Fin (posCount (balanceThreeCNF Φ) v)} (hp : slotAt Φ μ = ⟨v, s⟩) :
    varPinsAux Φ f (μ :: rest) v = (selPosEdge (posCount (balanceThreeCNF Φ) v) s, (f μ).1) ::
      (selNegEdge (posCount (balanceThreeCNF Φ) v) s, (f μ).2) :: varPinsAux Φ f rest v := by
  rw [varPinsAux]; split_ifs with h1; (revert h1; rw [hp]; intro; rfl); exact absurd (by rw [hp]) h1

private theorem varPinsAux_cons_neg {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2))
    (rest) {v : Fin n} (hne : (slotAt Φ μ).1 ≠ v) : varPinsAux Φ f (μ :: rest) v = varPinsAux Φ f rest v := by
  rw [varPinsAux]; split_ifs with h1; exact absurd h1 hne; rfl

private theorem pinPairList_blaser_aux {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) :
    ∀ (ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2)))
      (Bv : ∀ v : Fin n, Matrix (Fin (varBlockDim Φ v)) (Fin (varBlockDim Φ v)) ℤ)
      (Bc : Fin (balanceThreeCNF Φ).length → Matrix (Fin 10) (Fin 10) ℤ),
      pinPairList ((blockDiag (blocksMat (varBlockDim Φ) Bv) (blocksMat (clBlockDim Φ) Bc)).map (Int.castRingHom A))
        (blaserSpecsAux Φ cs ts) (buildPairBits Φ cs f ts) =
        (blockDiag (blocksMat (varBlockDim Φ) fun v => pinEdgeListRev (Bv v) (varPinsAux Φ f ts v))
          (blocksMat (clBlockDim Φ) fun c => pinEdgeListRev (Bc c) (clPinsAux Φ f ts c))).map (Int.castRingHom A)
  | [], _, _ => by simp [pinPairList, blaserSpecsAux, varPinsAux, clPinsAux, pinEdgeListRev]
  | μ :: rest, Bv, Bc => by
      rcases hp : slotAt Φ μ with ⟨v₀, s₀⟩
      let B0 : Matrix (Fin (blaserBaseDim Φ)) (Fin (blaserBaseDim Φ)) A :=
        (blockDiag (blocksMat (varBlockDim Φ) Bv) (blocksMat (clBlockDim Φ) Bc)).map (Int.castRingHom A)
      change pinPairList B0 (blaserSpecsAux Φ cs (μ :: rest)) (buildPairBits Φ cs f (μ :: rest)) = _
      rw [pinPairList_blaser_cons, posSpec_rw Φ (cs μ) hp, negSpec_rw Φ (cs μ) hp]
      dsimp only [B0, varIdx, clauseIdx]; rw [pinEdge_map, pinEdge_blockDiag_inl, pinEdge_blocksMat,
        pinEdge_map, pinEdge_blockDiag_inr, pinEdge_blocksMat,
        pinEdge_map, pinEdge_blockDiag_inl, pinEdge_blocksMat,
        pinEdge_map, pinEdge_blockDiag_inr, pinEdge_blocksMat, pinPairList_blaser_aux Φ cs f rest]
      refine congrArg (fun M => M.map (Int.castRingHom A))
        (congrArg₂ blockDiag (congrArg (blocksMat (varBlockDim Φ)) ?_) (congrArg (blocksMat (clBlockDim Φ)) ?_))
      · funext v; by_cases hv : v = v₀
        · subst hv; rw [varPinsAux_cons_pos Φ f μ rest hp, pinEdgeListRev, pinEdgeListRev]
          simp [Function.update_self]
        · rw [varPinsAux_cons_neg Φ f μ rest (by rw [hp]; exact Ne.symm hv)]; simp [Function.update_of_ne hv]
      · funext c; dsimp only [clPinsAux]; rw [hp]
        set kNeg := slotNegLit Φ ⟨v₀, s₀⟩
        set kPos := slotPosLit Φ ⟨v₀, s₀⟩
        by_cases hneg : clOf kNeg = c <;> by_cases hpos : clOf kPos = c
        · rw [ite_pos'' hneg, ite_pos'' hpos, pinEdgeListRev, pinEdgeListRev, hneg, hpos]
          simp [Function.update_self]
        · rw [ite_pos'' hneg, ite_neg'' hpos, pinEdgeListRev, hneg]
          simp [Function.update_of_ne (Ne.symm hpos), Function.update_self]
        · rw [ite_neg'' hneg, ite_pos'' hpos, pinEdgeListRev, hpos]
          simp [Function.update_self, Function.update_of_ne (Ne.symm hneg)]
        · rw [ite_neg'' hneg, ite_neg'' hpos]
          simp [Function.update_of_ne (Ne.symm hneg), Function.update_of_ne (Ne.symm hpos)]

private theorem mem_varPinsAux {n : Nat} (Φ : ThreeCNF n) (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
    {ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))} {v : Fin n}
    {x : (Fin (varBlockDim Φ v) × Fin (varBlockDim Φ v)) × Bool} :
    x ∈ varPinsAux Φ f ts v ↔ ∃ s : Fin (posCount (balanceThreeCNF Φ) v), slotIdx Φ ⟨v, s⟩ ∈ ts ∧
      (x = (selPosEdge (posCount (balanceThreeCNF Φ) v) s, (f (slotIdx Φ ⟨v, s⟩)).1) ∨
       x = (selNegEdge (posCount (balanceThreeCNF Φ) v) s, (f (slotIdx Φ ⟨v, s⟩)).2)) := by
  induction ts with
  | nil => simp [varPinsAux]
  | cons μ rest ih =>
      rcases hp : slotAt Φ μ with ⟨w, s₀⟩; by_cases hw : w = v
      · subst hw; rw [varPinsAux_cons_pos Φ f μ rest hp]
        have hμ : μ = slotIdx Φ ⟨w, s₀⟩ := by rw [← hp, slotIdx_slotAt]
        simp only [List.mem_cons, ih]; constructor
        · rintro (rfl | rfl | ⟨s, hm, hx⟩); exact ⟨s₀, Or.inl hμ.symm, Or.inl (by rw [← hμ])⟩
          · exact ⟨s₀, Or.inl hμ.symm, Or.inr (by rw [← hμ])⟩
          · exact ⟨s, Or.inr hm, hx⟩
        · rintro ⟨s, hμs | hm, hx⟩
          · have hs : s = s₀ := by
              have h := congrArg (slotAt Φ) hμs; rw [slotAt_slotIdx, hp] at h; cases h; rfl
            subst hs; rw [← hμ] at hx; rcases hx with rfl | rfl <;> simp
          · exact Or.inr (Or.inr ⟨s, hm, hx⟩)
      · rw [varPinsAux_cons_neg Φ f μ rest (by rw [hp]; exact hw), ih]
        refine ⟨fun ⟨s, hm, hx⟩ => ⟨s, List.mem_cons_of_mem _ hm, hx⟩, fun ⟨s, hm, hx⟩ => ?_⟩
        rcases List.mem_cons.mp hm with hμs | hm'
        · exfalso; apply hw
          have h := congrArg (slotAt Φ) hμs; rw [slotAt_slotIdx, hp] at h; exact (congrArg Sigma.fst h).symm
        · exact ⟨s, hm', hx⟩

private theorem varPinsAux_pairwise {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (v : Fin n) :
    ∀ {ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))}, ts.Nodup →
      (varPinsAux Φ f ts v).Pairwise fun x y => x.1.1 ≠ y.1.1
  | [], _ => List.Pairwise.nil
  | μ :: rest, ht => by
      rw [List.nodup_cons] at ht; rcases hp : slotAt Φ μ with ⟨w, s⟩; by_cases hw : w = v
      · subst hw; rw [varPinsAux_cons_pos Φ f μ rest hp]
        have hrest_ne : ∀ {y}, y ∈ varPinsAux Φ f rest w →
            y.1.1 ≠ (selPosEdge (posCount (balanceThreeCNF Φ) w) s).1 ∧
            y.1.1 ≠ (selNegEdge (posCount (balanceThreeCNF Φ) w) s).1 := fun {y} hy => by
          obtain ⟨s', hm', hy_eq⟩ := (mem_varPinsAux Φ f).mp hy
          have hsne : s'.val ≠ s.val := fun h => ht.1 <| by
            have hss : s' = s := Fin.ext h; subst hss
            have hμ : slotIdx Φ ⟨w, s'⟩ = μ := by rw [← hp, slotIdx_slotAt]
            exact hμ ▸ hm'
          rcases hy_eq with rfl | rfl <;> constructor <;> intro h <;>
            have hv := congrArg Fin.val h <;> dsimp [selPosEdge, selNegEdge] at hv <;> omega
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr
            ⟨fun y hy => (hrest_ne hy).2.symm, varPinsAux_pairwise Φ f w ht.2⟩⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · intro h; have hv := congrArg Fin.val h; dsimp [selPosEdge, selNegEdge] at hv; omega
        · exact (hrest_ne hy').1.symm
      · rw [varPinsAux_cons_neg Φ f μ rest (by rw [hp]; exact hw)]; exact varPinsAux_pairwise Φ f v ht.2

private theorem varPinsAux_perm_selPinPairs {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (v : Fin n) :
    (varPinsAux Φ f (List.finRange (3 * (balanceThreeCNF Φ).length / 2)).reverse v).reverse.Perm
      (selPinPairs (posCount (balanceThreeCNF Φ) v)
        (fun s => (f (slotIdx Φ ⟨v, s⟩)).1) (fun s => (f (slotIdx Φ ⟨v, s⟩)).2)) := by
  let ts₀ := (List.finRange (3 * (balanceThreeCNF Φ).length / 2)).reverse
  have hnd₁ : (varPinsAux Φ f ts₀ v).reverse.Nodup :=
    List.nodup_reverse.mpr ((varPinsAux_pairwise Φ f v (List.nodup_reverse.mpr (List.nodup_finRange _))).imp
      fun h heq => h (congrArg (fun p => p.1.1) heq))
  have hnd₂ : (selPinPairs (posCount (balanceThreeCNF Φ) v)
      (fun s => (f (slotIdx Φ ⟨v, s⟩)).1) (fun s => (f (slotIdx Φ ⟨v, s⟩)).2)).Nodup :=
    (selPinPairs_pairwise_rows _ _ _).imp fun h heq => h (congrArg (fun p => p.1.1) heq)
  rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]; intro x
  dsimp only [ts₀]; rw [List.mem_reverse, mem_varPinsAux, selPinPairs, List.mem_flatMap]
  simp only [List.mem_reverse, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]

private def litPairIdx {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * (balanceThreeCNF Φ).length)) :
    Fin (3 * (balanceThreeCNF Φ).length / 2) :=
  let Φb := balanceThreeCNF Φ; let l := litAt Φb k; let idx := (litIndicesOf Φb l.1 l.2).idxOf k
  let hlt : idx < posCount Φb l.1 := by
    have hm : k ∈ litIndicesOf Φb l.1 l.2 := List.mem_filter.mpr ⟨List.mem_finRange k, by simp [l]⟩
    cases hp : l.2
    · rw [hp] at hm; have hl := List.idxOf_lt_length_of_mem hm
      change (litIndicesOf Φb l.1 false).idxOf k < negCount Φb l.1 at hl
      rw [← (balanceThreeCNF_counts Φ l.1).1] at hl; simpa [idx, hp] using hl
    · rw [hp] at hm; simpa [idx, hp, posCount] using List.idxOf_lt_length_of_mem hm
  slotIdx Φ ⟨l.1, ⟨idx, hlt⟩⟩

private def litSlotBit {n : Nat} (Φ : ThreeCNF n) (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
    (k : Fin (3 * (balanceThreeCNF Φ).length)) : Bool :=
  if (litAt (balanceThreeCNF Φ) k).2 then (f (litPairIdx Φ k)).2 else (f (litPairIdx Φ k)).1

private theorem litSlot_mk_eq {n : Nat} (Φ : ThreeCNF n) {v₁ v₂ : Fin n} (hv : v₁ = v₂)
    {i : Nat} (hi : i < posCount (balanceThreeCNF Φ) v₁)
    {s₂ : Fin (posCount (balanceThreeCNF Φ) v₂)} (hs : i = s₂.val) :
    (⟨v₁, ⟨i, hi⟩⟩ : LitSlot Φ) = ⟨v₂, s₂⟩ := by
  subst hv; exact congrArg (Sigma.mk v₁) (Fin.ext hs)

private theorem litPairIdx_eq_of {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * (balanceThreeCNF Φ).length))
    (p : LitSlot Φ) (pol : Bool) (hl : litAt (balanceThreeCNF Φ) k = (p.1, pol))
    (hidx : (litIndicesOf (balanceThreeCNF Φ) p.1 pol).idxOf k = p.2.val) :
    litPairIdx Φ k = slotIdx Φ p := by
  dsimp only [litPairIdx]; rcases p with ⟨v₀, s₀⟩; apply congrArg (slotIdx Φ)
  refine litSlot_mk_eq Φ (congrArg Prod.fst hl) _ ?_
  rw [← hidx, congrArg Prod.fst hl, congrArg Prod.snd hl]

private theorem litPairIdx_slotPosLit {n : Nat} (Φ : ThreeCNF n) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) :
    litPairIdx Φ (slotPosLit Φ (slotAt Φ μ)) = μ := by
  have hnd : (litIndicesOf (balanceThreeCNF Φ) (slotAt Φ μ).1 true).Nodup := (List.nodup_finRange _).filter _
  exact (litPairIdx_eq_of Φ _ (slotAt Φ μ) true (litAt_slotPosLit Φ (slotAt Φ μ))
    (hnd.idxOf_getElem (slotAt Φ μ).2.val (slotAt Φ μ).2.isLt)).trans (slotIdx_slotAt Φ μ)

private theorem litPairIdx_slotNegLit {n : Nat} (Φ : ThreeCNF n) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) :
    litPairIdx Φ (slotNegLit Φ (slotAt Φ μ)) = μ := by
  have hnd : (litIndicesOf (balanceThreeCNF Φ) (slotAt Φ μ).1 false).Nodup := (List.nodup_finRange _).filter _
  have hlt : (slotAt Φ μ).2.val < (litIndicesOf (balanceThreeCNF Φ) (slotAt Φ μ).1 false).length := by
    change _ < negCount (balanceThreeCNF Φ) _; rw [← (balanceThreeCNF_counts Φ _).1]; exact (slotAt Φ μ).2.isLt
  exact (litPairIdx_eq_of Φ _ (slotAt Φ μ) false (litAt_slotNegLit Φ (slotAt Φ μ))
    (hnd.idxOf_getElem (slotAt Φ μ).2.val hlt)).trans (slotIdx_slotAt Φ μ)

private theorem slotLit_litPairIdx {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * (balanceThreeCNF Φ).length)) :
    ((litAt (balanceThreeCNF Φ) k).2 = true ∧ slotPosLit Φ (slotAt Φ (litPairIdx Φ k)) = k) ∨
    ((litAt (balanceThreeCNF Φ) k).2 = false ∧ slotNegLit Φ (slotAt Φ (litPairIdx Φ k)) = k) := by
  rcases hl : litAt (balanceThreeCNF Φ) k with ⟨v, pol⟩
  let L := litIndicesOf (balanceThreeCNF Φ) v pol
  have hm : k ∈ L := List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hl]⟩
  have hget : L[L.idxOf k]'(List.idxOf_lt_length_of_mem hm) = k := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
  cases pol
  · right; refine ⟨rfl, ?_⟩
    dsimp only [litPairIdx, slotNegLit]; rw [slotAt_slotIdx]; simp only [hl]; dsimp only [L] at hget; exact hget
  · left; refine ⟨rfl, ?_⟩
    dsimp only [litPairIdx, slotPosLit]; rw [slotAt_slotIdx]; simp only [hl]; dsimp only [L] at hget; exact hget

private theorem litSlotBit_slotPosLit {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) :
    litSlotBit Φ f (slotPosLit Φ (slotAt Φ μ)) = (f μ).2 := by
  simp [litSlotBit, litAt_slotPosLit, litPairIdx_slotPosLit]

private theorem litSlotBit_slotNegLit {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (μ : Fin (3 * (balanceThreeCNF Φ).length / 2)) :
    litSlotBit Φ f (slotNegLit Φ (slotAt Φ μ)) = (f μ).1 := by
  simp [litSlotBit, litAt_slotNegLit, litPairIdx_slotNegLit]

private theorem mem_clPinsAux {n : Nat} (Φ : ThreeCNF n) (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
    {ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))} {c : Fin (balanceThreeCNF Φ).length}
    {x : (Fin 10 × Fin 10) × Bool} :
    x ∈ clPinsAux Φ f ts c ↔ ∃ j : Fin 3,
      let k : Fin (3 * (balanceThreeCNF Φ).length) := ⟨3 * c.val + j.val, by omega⟩
      litPairIdx Φ k ∈ ts ∧ x = (clauseBridgeEdge j, litSlotBit Φ f k) := by
  induction ts with
  | nil => simp [clPinsAux]
  | cons μ rest ih =>
      dsimp only [clPinsAux]; let p := slotAt Φ μ; let kNeg := slotNegLit Φ p; let kPos := slotPosLit Φ p
      have hk_mk : ∀ (k : Fin (3 * (balanceThreeCNF Φ).length)), clOf k = c →
          (⟨3 * c.val + (clSlotOf k).val, by have := (clSlotOf k).isLt; omega⟩ :
            Fin (3 * (balanceThreeCNF Φ).length)) = k := fun k h => Fin.ext <| by
        have hv := congrArg Fin.val h; dsimp [clOf, clSlotOf] at hv ⊢; omega
      have hsub : x ∈ clPinsAux Φ f rest c →
          ∃ j : Fin 3, litPairIdx Φ ⟨3 * c.val + j.val, by omega⟩ ∈ μ :: rest ∧
            x = (clauseBridgeEdge j, litSlotBit Φ f ⟨3 * c.val + j.val, by omega⟩) := fun hx => by
        obtain ⟨j, hm, hx'⟩ := ih.mp hx; exact ⟨j, List.mem_cons_of_mem _ hm, hx'⟩
      constructor
      · intro hx; by_cases hneg : clOf kNeg = c <;> by_cases hpos : clOf kPos = c
        · rw [ite_pos'' hneg, ite_pos'' hpos] at hx; rcases List.mem_cons.mp hx with rfl | hr
          · refine ⟨clSlotOf kNeg, ?_, ?_⟩
            · rw [hk_mk kNeg hneg]; change litPairIdx Φ (slotNegLit Φ (slotAt Φ μ)) ∈ μ :: rest
              rw [litPairIdx_slotNegLit]; exact List.mem_cons_self
            · rw [hk_mk kNeg hneg]
              change _ = (clauseBridgeEdge (clSlotOf kNeg), litSlotBit Φ f (slotNegLit Φ (slotAt Φ μ)))
              rw [litSlotBit_slotNegLit]
          · rcases List.mem_cons.mp hr with rfl | hr'
            · refine ⟨clSlotOf kPos, ?_, ?_⟩
              · rw [hk_mk kPos hpos]; change litPairIdx Φ (slotPosLit Φ (slotAt Φ μ)) ∈ μ :: rest
                rw [litPairIdx_slotPosLit]; exact List.mem_cons_self
              · rw [hk_mk kPos hpos]
                change _ = (clauseBridgeEdge (clSlotOf kPos), litSlotBit Φ f (slotPosLit Φ (slotAt Φ μ)))
                rw [litSlotBit_slotPosLit]
            · exact hsub hr'
        · rw [ite_pos'' hneg, ite_neg'' hpos] at hx; rcases List.mem_cons.mp hx with rfl | hr
          · refine ⟨clSlotOf kNeg, ?_, ?_⟩
            · rw [hk_mk kNeg hneg]; change litPairIdx Φ (slotNegLit Φ (slotAt Φ μ)) ∈ μ :: rest
              rw [litPairIdx_slotNegLit]; exact List.mem_cons_self
            · rw [hk_mk kNeg hneg]
              change _ = (clauseBridgeEdge (clSlotOf kNeg), litSlotBit Φ f (slotNegLit Φ (slotAt Φ μ)))
              rw [litSlotBit_slotNegLit]
          · exact hsub hr
        · rw [ite_neg'' hneg, ite_pos'' hpos] at hx; rcases List.mem_cons.mp hx with rfl | hr
          · refine ⟨clSlotOf kPos, ?_, ?_⟩
            · rw [hk_mk kPos hpos]; change litPairIdx Φ (slotPosLit Φ (slotAt Φ μ)) ∈ μ :: rest
              rw [litPairIdx_slotPosLit]; exact List.mem_cons_self
            · rw [hk_mk kPos hpos]
              change _ = (clauseBridgeEdge (clSlotOf kPos), litSlotBit Φ f (slotPosLit Φ (slotAt Φ μ)))
              rw [litSlotBit_slotPosLit]
          · exact hsub hr
        · rw [ite_neg'' hneg, ite_neg'' hpos] at hx; exact hsub hx
      · rintro ⟨j, hm, rfl⟩
        let k : Fin (3 * (balanceThreeCNF Φ).length) := ⟨3 * c.val + j.val, by omega⟩
        have hkc : clOf k = c := Fin.ext (by dsimp [clOf, k]; omega)
        have hkj : clSlotOf k = j := Fin.ext (by dsimp [clSlotOf, k]; omega)
        rcases List.mem_cons.mp hm with hμ | hm'
        · rcases slotLit_litPairIdx Φ k with ⟨_, hsp⟩ | ⟨_, hsn⟩
          · have hpos_eq : kPos = k := by dsimp [kPos, p]; rw [← hμ, hsp]
            have hpos_c : clOf kPos = c := hpos_eq ▸ hkc
            have hx2 : (clauseBridgeEdge j, litSlotBit Φ f k) ∈
                if clOf kPos = c then (clauseBridgeEdge (clSlotOf kPos), (f μ).2) :: clPinsAux Φ f rest c
                else clPinsAux Φ f rest c := by
              rw [ite_pos'' hpos_c, List.mem_cons]; left
              rw [hpos_eq, hkj]
              exact Prod.ext rfl (by rw [← hpos_eq]; exact litSlotBit_slotPosLit Φ f μ)
            by_cases hneg : clOf kNeg = c; (rw [ite_pos'' hneg]; exact List.mem_cons_of_mem _ hx2)
            · rw [ite_neg'' hneg]; exact hx2
          · have hneg_eq : kNeg = k := by dsimp [kNeg, p]; rw [← hμ, hsn]
            have hneg_c : clOf kNeg = c := hneg_eq ▸ hkc
            rw [ite_pos'' hneg_c, List.mem_cons]; left
            change (clauseBridgeEdge j, litSlotBit Φ f k) = (clauseBridgeEdge (clSlotOf kNeg), (f μ).1)
            rw [hneg_eq, hkj]
            exact Prod.ext rfl (by rw [← hneg_eq]; exact litSlotBit_slotNegLit Φ f μ)
        · have hin : (clauseBridgeEdge j, litSlotBit Φ f k) ∈ clPinsAux Φ f rest c := ih.mpr ⟨j, hm', rfl⟩
          by_cases h1 : clOf kNeg = c <;> by_cases h2 : clOf kPos = c
          · rw [ite_pos'' h1, ite_pos'' h2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin)
          · rw [ite_pos'' h1, ite_neg'' h2]; exact List.mem_cons_of_mem _ hin
          · rw [ite_neg'' h1, ite_pos'' h2]; exact List.mem_cons_of_mem _ hin
          · rw [ite_neg'' h1, ite_neg'' h2]; exact hin

private theorem clPinsAux_pairwise {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (c : Fin (balanceThreeCNF Φ).length) :
    ∀ {ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2))}, ts.Nodup →
      (clPinsAux Φ f ts c).Pairwise fun x y => x.1.1 ≠ y.1.1
  | [], _ => List.Pairwise.nil
  | μ :: rest, ht => by
      rw [List.nodup_cons] at ht; dsimp only [clPinsAux]
      let p := slotAt Φ μ; let kNeg := slotNegLit Φ p; let kPos := slotPosLit Φ p
      have hrest_ne : ∀ (k₀ : Fin (3 * (balanceThreeCNF Φ).length)), litPairIdx Φ k₀ = μ → clOf k₀ = c →
          ∀ y ∈ clPinsAux Φ f rest c, y.1.1 ≠ (clauseBridgeEdge (clSlotOf k₀)).1 := fun k₀ hk₀ hc₀ y hy => by
        obtain ⟨j, hm', hy_eq⟩ := (mem_clPinsAux Φ f).mp hy; rw [hy_eq]; dsimp only; intro hrow
        have hj := clauseBridgeEdge_inj hrow
        let k' : Fin (3 * (balanceThreeCNF Φ).length) := ⟨3 * c.val + j.val, by omega⟩
        have hk'_eq : k' = k₀ := Fin.ext <| by
          have hk₀v : k₀.val = 3 * (clOf k₀).val + (clSlotOf k₀).val := by dsimp [clOf, clSlotOf]; omega
          rw [hk₀v, hc₀, ← hj]
        exact ht.1 (hk₀ ▸ hk'_eq ▸ hm')
      have ih_pw := clPinsAux_pairwise Φ f c ht.2
      by_cases hneg : clOf kNeg = c <;> by_cases hpos : clOf kPos = c
      · rw [ite_pos'' hneg, ite_pos'' hpos]
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr
            ⟨fun y hy => (hrest_ne kPos (litPairIdx_slotPosLit Φ μ) hpos y hy).symm, ih_pw⟩⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · intro hrow; have hslot := clauseBridgeEdge_inj hrow
          have hkeq : kNeg = kPos := Fin.ext <| by
            have hn : kNeg.val = 3 * (clOf kNeg).val + (clSlotOf kNeg).val := by dsimp [clOf, clSlotOf]; omega
            have hp' : kPos.val = 3 * (clOf kPos).val + (clSlotOf kPos).val := by dsimp [clOf, clSlotOf]; omega
            rw [hn, hp', hneg, hpos, hslot]
          exact (slotPosLit_ne_slotNegLit Φ p p).symm hkeq
        · exact (hrest_ne kNeg (litPairIdx_slotNegLit Φ μ) hneg y hy').symm
      · rw [ite_pos'' hneg, ite_neg'' hpos]
        exact List.pairwise_cons.mpr ⟨fun y hy => (hrest_ne kNeg (litPairIdx_slotNegLit Φ μ) hneg y hy).symm, ih_pw⟩
      · rw [ite_neg'' hneg, ite_pos'' hpos]
        exact List.pairwise_cons.mpr ⟨fun y hy => (hrest_ne kPos (litPairIdx_slotPosLit Φ μ) hpos y hy).symm, ih_pw⟩
      · rw [ite_neg'' hneg, ite_neg'' hpos]; exact ih_pw

private def clPinPairs {n : Nat} (Φ : ThreeCNF n) (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool)
    (c : Fin (balanceThreeCNF Φ).length) : List ((Fin 10 × Fin 10) × Bool) :=
  let mk (j : Fin 3) : (Fin 10 × Fin 10) × Bool :=
    (clauseBridgeEdge j, litSlotBit Φ f ⟨3 * c.val + j.val, by omega⟩)
  [mk 2, mk 1, mk 0]

private theorem clPinsAux_perm_clPinPairs {n : Nat} (Φ : ThreeCNF n)
    (f : Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool) (c : Fin (balanceThreeCNF Φ).length) :
    (clPinsAux Φ f (List.finRange (3 * (balanceThreeCNF Φ).length / 2)).reverse c).reverse.Perm (clPinPairs Φ f c) := by
  let ts₀ := (List.finRange (3 * (balanceThreeCNF Φ).length / 2)).reverse
  have hnd₁ : (clPinsAux Φ f ts₀ c).reverse.Nodup :=
    List.nodup_reverse.mpr ((clPinsAux_pairwise Φ f c (List.nodup_reverse.mpr (List.nodup_finRange _))).imp
      fun h heq => h (congrArg (fun p => p.1.1) heq))
  have hpw₂ : (clPinPairs Φ f c).Pairwise fun x y => x.1.1 ≠ y.1.1 := by simp [clPinPairs, clauseBridgeEdge]
  have hnd₂ : (clPinPairs Φ f c).Nodup := hpw₂.imp fun h heq => h (congrArg (fun p => p.1.1) heq)
  rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]; intro x; dsimp only [ts₀]; rw [List.mem_reverse, mem_clPinsAux]
  simp only [clPinPairs, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rcases fin3_cases j with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]

private def pairOfAssign {n : Nat} (Φ : ThreeCNF n) (a : Assignment n) :
    Fin (3 * (balanceThreeCNF Φ).length / 2) → Bool × Bool := fun μ => (a (slotAt Φ μ).1, !(a (slotAt Φ μ).1))

private theorem pairOfAssign_inj {n : Nat} (Φ : ThreeCNF n) : Function.Injective (pairOfAssign Φ) :=
  fun _ _ h => funext fun v => by
    let μ := slotIdx Φ ⟨v, ⟨0, (balanceThreeCNF_counts Φ v).2⟩⟩
    have hμ := congrArg Prod.fst (congrFun h μ); dsimp only [pairOfAssign] at hμ; rw [slotAt_slotIdx] at hμ; exact hμ

private theorem litSlotBit_pairOfAssign {n : Nat} (Φ : ThreeCNF n) (a : Assignment n)
    (k : Fin (3 * (balanceThreeCNF Φ).length)) :
    litSlotBit Φ (pairOfAssign Φ a) k = !(evalLit3 (litAt (balanceThreeCNF Φ) k) a) := by
  dsimp only [litSlotBit, pairOfAssign]
  have h1 : (slotAt Φ (litPairIdx Φ k)).1 = (litAt (balanceThreeCNF Φ) k).1 := by
    dsimp only [litPairIdx]; rw [slotAt_slotIdx]
  rw [h1]; rcases litAt (balanceThreeCNF Φ) k with ⟨v, pol⟩
  cases pol <;> cases ha : a v <;> simp [evalLit3, ha]

private theorem spliceWeightProd_pairOfAssign_aux {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) (a : Assignment n) :
    ∀ ts : List (Fin (3 * (balanceThreeCNF Φ).length / 2)),
      spliceWeightProd (blaserSpecsAux Φ cs ts) (buildPairBits Φ cs (pairOfAssign Φ a) ts) =
        (ts.reverse.map fun μ => cayleyDet (cs μ)).prod
  | [] => rfl
  | μ :: rest => by
      let t₀ := spliceWeightProd (blaserSpecsAux Φ cs rest) (buildPairBits Φ cs (pairOfAssign Φ a) rest)
      let t₁ := if (pairOfAssign Φ a μ).2 then t₀ else t₀ * cayleyDet (cs μ)
      let t₂ := if (pairOfAssign Φ a μ).1 then t₁ else t₁ * cayleyDet (cs μ)
      have hstep : spliceWeightProd (blaserSpecsAux Φ cs (μ :: rest))
          (buildPairBits Φ cs (pairOfAssign Φ a) (μ :: rest)) = t₂ := rfl
      rw [hstep]; dsimp only [t₂, t₁, t₀]
      rw [spliceWeightProd_pairOfAssign_aux Φ cs a rest, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
      dsimp only [pairOfAssign]; by_cases ha : a (slotAt Φ μ).1 = true <;> simp [ha]

/-- **Exact Characteristic-Free Bläser 3-CNF Cayley-Determinant Identity (`[Blaser13-E4]`):**
Over **every** associative ring `A` (`[Ring A]`), `cayleyDet (blaserMatrix Φ cs)` equals
`(-1)^(n + m) * #SAT(Φ)` times the ordered product of the `3m/2` commutator gadgets `cayleyDet (cs μ)`. -/
theorem blaser_threeCNF_cayleyDet {A : Type*} [Ring A] {n : Nat} (Φ : ThreeCNF n)
    (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A)
    (hC : ∀ μ, IsEqCoreMatrix (cs μ)) :
    cayleyDet (blaserMatrix Φ cs) =
      ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length) * (satCount3 Φ : ℤ)) •
        ((List.finRange (3 * (balanceThreeCNF Φ).length / 2)).map fun μ =>
          cayleyDet (cs μ)).prod := by
  let Φb := balanceThreeCNF Φ; let P := 3 * Φb.length / 2; let ts₀ : List (Fin P) := (List.finRange P).reverse
  have hts₀_nd : ts₀.Nodup := List.nodup_reverse.mpr (List.nodup_finRange P)
  unfold blaserMatrix
  rw [cayleyDet_splicePrefixList (blaserSplices Φ cs) (blaserBaseMat A Φ)
    (blaserSpecsAux_pairwise Φ cs ts₀ hts₀_nd) (blaserSpecsAux_valid Φ cs hC ts₀)]
  let ePairs : (Fin P → Bool × Bool) ≃ (Fin (blaserSplices Φ cs).length → Bool) :=
    ⟨fun f => buildPairBits Φ cs f ts₀, extractPairBits Φ cs ts₀,
      fun f => funext fun μ => extractPairBits_buildPairBits Φ cs f ts₀ (List.mem_reverse.mpr (List.mem_finRange μ)),
      buildPairBits_extractPairBits Φ cs ts₀ hts₀_nd⟩
  rw [← Fintype.sum_equiv ePairs _ (fun b => cayleyDet (pinPairList (blaserBaseMat A Φ) (blaserSplices Φ cs) b) *
    spliceWeightProd (blaserSplices Φ cs) b) (fun _ => rfl)]
  have hdet_f : ∀ f : Fin P → Bool × Bool,
      cayleyDet (pinPairList (blaserBaseMat A Φ) (blaserSplices Φ cs) (buildPairBits Φ cs f ts₀)) =
        (((∏ v : Fin n, if (∀ s, (f (slotIdx Φ ⟨v, s⟩)).1 = true ∧ (f (slotIdx Φ ⟨v, s⟩)).2 = false) ∨
               (∀ s, (f (slotIdx Φ ⟨v, s⟩)).1 = false ∧ (f (slotIdx Φ ⟨v, s⟩)).2 = true) then (-1 : ℤ) else 0) *
          (∏ c : Fin Φb.length,
            if litSlotBit Φ f ⟨3 * c.val, by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
               litSlotBit Φ f ⟨3 * c.val + 1, by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
               litSlotBit Φ f ⟨3 * c.val + 2, by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩
            then (0 : ℤ) else -1) : ℤ) : A) := fun f => by
    have hbl := pinPairList_blaser_aux Φ cs f ts₀ (fun v => selMat (posCount Φb v)) (fun _ => clauseMat10)
    change cayleyDet (pinPairList
        ((blockDiag (blocksMat (varBlockDim Φ) fun v => selMat (posCount Φb v))
          (blocksMat (clBlockDim Φ) fun _ => clauseMat10)).map (Int.castRingHom A))
        (blaserSpecsAux Φ cs ts₀) (buildPairBits Φ cs f ts₀)) = _
    rw [hbl, cayleyDet_map, show (Int.castRingHom A : ℤ → A) = Int.cast from rfl,
      cayleyDet_blockDiag, cayleyDet_blocksMat, cayleyDet_blocksMat,
      list_finRange_prod_eq_finset, list_finRange_prod_eq_finset]; congr 1; congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [ts₀, P, Φb]
      rw [pinEdgeListRev_eq_pinEdgeList,
        ← pinEdgeList_perm_eq _ (selPinPairs_pairwise_rows _ _ _) (varPinsAux_perm_selPinPairs Φ f v).symm,
        cayleyDet_selMat_pinned (balanceThreeCNF_counts Φ v).2]
    · refine Finset.prod_congr rfl fun c _ => ?_
      have hpwc : (clPinPairs Φ f c).Pairwise fun x y => x.1.1 ≠ y.1.1 := by simp [clPinPairs, clauseBridgeEdge]
      dsimp only [ts₀, P, Φb]
      rw [pinEdgeListRev_eq_pinEdgeList, ← pinEdgeList_perm_eq _ hpwc (clPinsAux_perm_clPinPairs Φ f c).symm]
      exact cayleyDet_clauseMat10_pinned _ _ _
  let gTerm : (Fin P → Bool × Bool) → A := fun f =>
    cayleyDet (pinPairList (blaserBaseMat A Φ) (blaserSplices Φ cs) (ePairs f)) *
      spliceWeightProd (blaserSplices Φ cs) (ePairs f)
  have hzero_outside : ∀ f : Fin P → Bool × Bool, f ∉ Set.range (pairOfAssign Φ) → gTerm f = 0 := fun f hnot => by
    have hbad : ∃ v : Fin n, ¬ ((∀ s, (f (slotIdx Φ ⟨v, s⟩)).1 = true ∧ (f (slotIdx Φ ⟨v, s⟩)).2 = false) ∨
        (∀ s, (f (slotIdx Φ ⟨v, s⟩)).1 = false ∧ (f (slotIdx Φ ⟨v, s⟩)).2 = true)) := by
      by_contra hok; push Not at hok; apply hnot
      let a : Assignment n := fun v => (f (slotIdx Φ ⟨v, ⟨0, (balanceThreeCNF_counts Φ v).2⟩⟩)).1
      refine ⟨a, funext fun μ => ?_⟩; rcases hp : slotAt Φ μ with ⟨v, s⟩
      have h1 : (slotAt Φ μ).1 = v := by rw [hp]
      have hμ : μ = slotIdx Φ ⟨v, s⟩ := by rw [← hp, slotIdx_slotAt]
      dsimp only [pairOfAssign]; rw [h1, hμ]; refine Prod.ext ?_ ?_
      · dsimp only [a]; rcases hok v with hT | hF
        · exact (hT _).1.trans (hT s).1.symm
        · exact (hF _).1.trans (hF s).1.symm
      · dsimp only [a]; rcases hok v with hT | hF
        · rw [(hT _).1, (hT s).2]; rfl
        · rw [(hF _).1, (hF s).2]; rfl
    obtain ⟨v, hv⟩ := hbad
    have hz : (∏ w : Fin n, if (∀ s, (f (slotIdx Φ ⟨w, s⟩)).1 = true ∧ (f (slotIdx Φ ⟨w, s⟩)).2 = false) ∨
           (∀ s, (f (slotIdx Φ ⟨w, s⟩)).1 = false ∧ (f (slotIdx Φ ⟨w, s⟩)).2 = true) then (-1 : ℤ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_neg'' hv)
    change cayleyDet (pinPairList (blaserBaseMat A Φ) (blaserSplices Φ cs) (buildPairBits Φ cs f ts₀)) *
      spliceWeightProd (blaserSplices Φ cs) (buildPairBits Φ cs f ts₀) = 0
    rw [hdet_f f, hz, zero_mul, Int.cast_zero, zero_mul]
  have hval_a : ∀ a : Assignment n, gTerm (pairOfAssign Φ a) =
      if evalThreeCNF Φ a then ((-1 : ℤ) ^ (n + Φb.length) : A) *
        ((List.finRange P).map fun μ => cayleyDet (cs μ)).prod else 0 := fun a => by
    change cayleyDet (pinPairList (blaserBaseMat A Φ) (blaserSplices Φ cs)
        (buildPairBits Φ cs (pairOfAssign Φ a) ts₀)) *
      spliceWeightProd (blaserSpecsAux Φ cs ts₀) (buildPairBits Φ cs (pairOfAssign Φ a) ts₀) = _
    rw [hdet_f, spliceWeightProd_pairOfAssign_aux Φ cs a ts₀]
    have hv : (∏ v : Fin n, if (∀ s, (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).1 = true ∧
                 (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).2 = false) ∨
           (∀ s, (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).1 = false ∧
                 (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).2 = true) then (-1 : ℤ) else 0) = (-1 : ℤ) ^ n := by
      have hall : ∀ v : Fin n, (if (∀ s, (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).1 = true ∧
                   (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).2 = false) ∨
             (∀ s, (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).1 = false ∧
                   (pairOfAssign Φ a (slotIdx Φ ⟨v, s⟩)).2 = true)
             then (-1 : ℤ) else 0) = -1 := fun v => ite_pos'' <| by
        cases ha : a v <;> [right; left] <;> intro s <;> simp [pairOfAssign, slotAt_slotIdx, ha]
      simp [hall]
    have hc : (∏ c : Fin Φb.length,
        if litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val,
              by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
           litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val + 1,
              by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
           litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val + 2,
              by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩
        then (0 : ℤ) else -1) =
        if evalThreeCNF Φ a then (-1 : ℤ) ^ Φb.length else 0 := by
      have hev := (balanceThreeCNF_satCount Φ).1 a; change evalThreeCNF Φb a = evalThreeCNF Φ a at hev
      have hfac : ∀ c : Fin Φb.length,
          (if litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val,
                by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
              litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val + 1,
                by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩ &&
              litSlotBit Φ (pairOfAssign Φ a) ⟨3 * c.val + 2,
                by have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt; omega⟩
           then (0 : ℤ) else -1) = if evalClause3 Φb[c.val] a then (-1 : ℤ) else 0 := fun c => by
        rw [litSlotBit_pairOfAssign, litSlotBit_pairOfAssign, litSlotBit_pairOfAssign]
        have hclt : c.val < (balanceThreeCNF Φ).length := c.isLt
        have h0 : litAt Φb ⟨3 * c.val, by omega⟩ = Φb[c.val].1 := by simp [litAt]
        have h1 : litAt Φb ⟨3 * c.val + 1, by omega⟩ = Φb[c.val].2.1 := by
          dsimp [litAt]; simp [show (3 * c.val + 1) / 3 = c.val by omega, show (3 * c.val + 1) % 3 = 1 by omega]
        have h2 : litAt Φb ⟨3 * c.val + 2, by omega⟩ = Φb[c.val].2.2 := by
          dsimp [litAt]; simp [show (3 * c.val + 2) / 3 = c.val by omega, show (3 * c.val + 2) % 3 = 2 by omega]
        rw [h0, h1, h2]; dsimp only [evalClause3]
        have hbool : ∀ x y z : Bool,
            (if (!x && !y && !z) = true then (0 : ℤ) else -1) = if (x || y || z) = true then -1 else 0 := by decide
        exact hbool _ _ _
      rw [Finset.prod_congr rfl (fun c _ => hfac c)]
      by_cases hsat : evalThreeCNF Φ a = true
      · rw [ite_pos'' hsat]; rw [← hev] at hsat
        change Φb.all (fun cl => evalClause3 cl a) = true at hsat
        have hall : ∀ c : Fin Φb.length, evalClause3 Φb[c.val] a = true := fun c =>
          List.all_eq_true.mp hsat Φb[c.val] (List.getElem_mem c.isLt)
        simp [hall]
      · have hsatb : ¬ evalThreeCNF Φb a = true := by rw [← hev] at hsat; exact hsat
        have hfalse : ∃ c : Fin Φb.length, evalClause3 Φb[c.val] a = false := by
          have : ¬ ∀ cl ∈ Φb, evalClause3 cl a = true := fun h => hsatb (List.all_eq_true.mpr h)
          push Not at this; rcases this with ⟨cl, hmem, hcl⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; exact ⟨⟨i, hi⟩, Bool.eq_false_iff.mpr hcl⟩
        obtain ⟨c₀, hc₀⟩ := hfalse; rw [ite_neg'' hsat]
        exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [hc₀])
    rw [hv, hc, List.reverse_reverse]; by_cases hsat : evalThreeCNF Φ a = true
    · rw [ite_pos'' hsat, ite_pos'' hsat, ← pow_add, Int.cast_pow, Int.cast_neg, Int.cast_one]
    · rw [ite_neg'' hsat, ite_neg'' hsat, mul_zero, Int.cast_zero, zero_mul]
  let S_range := (Finset.univ : Finset (Assignment n)).image (pairOfAssign Φ)
  have hsub : ∑ f : Fin P → Bool × Bool, gTerm f = ∑ f ∈ S_range, gTerm f := by
    symm; refine Finset.sum_subset (Finset.subset_univ S_range) fun f _ hf => hzero_outside f ?_
    rintro ⟨a, rfl⟩; exact hf (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  change ∑ f : Fin P → Bool × Bool, gTerm f = _
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => pairOfAssign_inj Φ h)]; simp_rw [hval_a]; rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter fun a : Assignment n => evalThreeCNF Φ a = true).card = satCount3 Φ := by
    unfold satCount3; rw [← List.toFinset_card_of_nodup ((mem_and_nodup_allAssignments n).2.filter _)]
    congr 1; ext a; simp [(mem_and_nodup_allAssignments n).1 a]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc]
  have hpow : ((-1 : ℤ) ^ (n + Φb.length) : A) = (((-1 : ℤ) ^ (n + Φb.length) : ℤ) : A) := by simp
  rw [hpow, ← Int.cast_natCast (satCount3 Φ), ← Int.cast_mul, mul_comm (satCount3 Φ : ℤ) _, zsmul_eq_mul]

/-- Specialization of `blaser_threeCNF_cayleyDet` to uniform unit commutators
`C_unit := eqCore 1 j i (i⁻¹ * j⁻¹)` giving `-(1 - i * j * i⁻¹ * j⁻¹)` per slot. -/
theorem blaser_threeCNF_unitComm_cayleyDet {A : Type*} [Ring A] (i j : Aˣ) {n : Nat} (Φ : ThreeCNF n) :
    let c : A := 1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)
    let C_unit : Matrix (Fin 3) (Fin 3) A := eqCore 1 (j : A) (i : A) (((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A))
    let P := 3 * (balanceThreeCNF Φ).length / 2
    cayleyDet (blaserMatrix Φ fun _ => C_unit) =
      ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length + P) * (satCount3 Φ : ℤ)) • (c ^ P) := by
  intro c C_unit P
  have hdetC : cayleyDet C_unit = -c := by
    dsimp only [C_unit, c]
    rw [cayleyDet_eqCore, one_mul, sub_mul, mul_assoc (i : A) (j : A) _, mul_assoc (j : A) (i : A) _,
      ← mul_assoc (i : A) ((i⁻¹ : Aˣ) : A) _, Units.mul_inv, one_mul, Units.mul_inv]; simp only [mul_assoc, neg_sub]
  rw [blaser_threeCNF_cayleyDet Φ (fun _ => C_unit) (fun _ => isEqCoreMatrix_eqCore _ _ _ _)]
  have hlist : ((List.finRange P).map fun _ => cayleyDet C_unit).prod = (-1 : ℤ) ^ P • (c ^ P) := by
    rw [List.map_const', List.length_finRange, List.prod_replicate, hdetC]
    have heq : (-c) ^ P = ((-1 : ℤ) : A) ^ P * c ^ P := by
      induction P with | zero => simp | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; simp [mul_assoc]
    rw [heq, ← Int.cast_pow, ← zsmul_eq_mul]
  rw [hlist, smul_smul, pow_add ((-1 : ℤ)) (n + (balanceThreeCNF Φ).length) P]; congr 1; ring

private theorem int_cast_smul_eq_zsmul (k A : Type*) [Field k] [Ring A] [Algebra k A] (z : ℤ) (x : A) :
    ((z : ℤ) : k) • x = z • x := by rw [Algebra.smul_def, map_intCast, ← zsmul_eq_mul]

/-- **`Theorem 4(1)` Characteristic-Free Hardness (`[Blaser13-E1]`):**
For **every** field `k` (`[Field k]`, with no `[PerfectField k]` assumption—explicitly covering
`[CharZero k]` `#P`, `[CharP k p]` `Mod_p P`, and `ZMod 2` `⊕P`) and finite-dimensional algebra `A`
whose quotient `A / rad A` is noncommutative, `blaserMatrix` embeds `#3SAT`, `Formula` `#SAT`, and
Cook–Levin `tableauDAG` witness counts into `cayleyDet` over `A`. -/
theorem blaser_theorem4_part1_hardness (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (hnc : ∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) :
    ∃ (C_unit : Matrix (Fin 3) (Fin 3) A) (c : A),
      (∀ m : Nat, c ^ m ≠ 0) ∧
      (∀ {n : Nat} (Φ : ThreeCNF n),
        let P := 3 * (balanceThreeCNF Φ).length / 2
        cayleyDet (blaserMatrix Φ fun _ => C_unit) =
          ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length + P) * (satCount3 Φ : ℤ)) • (c ^ P) ∧
        (cayleyDet (blaserMatrix Φ fun _ => C_unit) = 0 ↔ (satCount3 Φ : k) = 0)) ∧
      (∀ {n : Nat} (f : Formula n),
        let Φ := formulaTo3CNF f
        let P := 3 * (balanceThreeCNF Φ).length / 2
        cayleyDet (blaserMatrix Φ fun _ => C_unit) =
          ((-1 : ℤ) ^ (formula3CNFVars f + (balanceThreeCNF Φ).length + P) *
            (((allAssignments n).filter fun a => f.eval a).length : ℤ)) • (c ^ P)) ∧
      (∀ (p : BinaryMachine.Program) (x : SATCertificate.Word) (m T : Nat),
        let dag := tableauDAG p x m T
        let Φ := dagTo3CNF m dag.1 dag.2
        let P := 3 * (balanceThreeCNF Φ).length / 2
        cayleyDet (blaserMatrix Φ fun _ => C_unit) =
          ((-1 : ℤ) ^ (m + dag.1.length + 1 + (balanceThreeCNF Φ).length + P) *
            (((allAssignments m).filter fun a =>
              decide (BinaryMachine.evaluate p (x ++ assignToWord a) T = some true)).length : ℤ)) •
            (c ^ P)) := by
  obtain ⟨i, j, hpow⟩ := (blaser_lemma3_explicit k A).mp hnc
  let c : A := 1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)
  let C_unit : Matrix (Fin 3) (Fin 3) A := eqCore 1 (j : A) (i : A) (((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A))
  refine ⟨C_unit, c, hpow, fun {n} Φ => ?_, fun f => ?_, fun p x m T => ?_⟩
  · have hdet := blaser_threeCNF_unitComm_cayleyDet i j Φ; refine ⟨hdet, ?_⟩
    rw [hdet, ← int_cast_smul_eq_zsmul k A, smul_eq_zero]
    have hc_ne : (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)) ^
        (3 * (balanceThreeCNF Φ).length / 2) ≠ 0 := hpow _
    have hpow_ne : (((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length +
        3 * (balanceThreeCNF Φ).length / 2) : ℤ) : k) ≠ 0 := by simp
    rw [or_iff_left hc_ne, Int.cast_mul, mul_eq_zero, or_iff_right hpow_ne, Int.cast_natCast]
  · have h := blaser_threeCNF_unitComm_cayleyDet i j (formulaTo3CNF f); rwa [formulaTo3CNF_satCount] at h
  · have h := blaser_threeCNF_unitComm_cayleyDet i j (dagTo3CNF m (tableauDAG p x m T).1 (tableauDAG p x m T).2)
    rwa [tableauDAG_to3CNF_satCount] at h

/-- Characteristic-`p` modular specialization (`Mod_p P`, including `k = ZMod 2` `⊕P`): over every
field `[CharP k p]` (`[Fact (Nat.Prime p)]` for `ZMod p`), `cayleyDet ≠ 0 ↔ satCount3 Φ % p ≠ 0`. -/
theorem blaser_theorem4_part1_modp (k A : Type*) [Field k] (p : Nat) [CharP k p] [Ring A] [Algebra k A]
    [Module.Finite k A] (hnc : ∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) :
    ∃ C_unit : Matrix (Fin 3) (Fin 3) A, ∀ {n : Nat} (Φ : ThreeCNF n),
      cayleyDet (blaserMatrix Φ fun _ => C_unit) ≠ 0 ↔ satCount3 Φ % p ≠ 0 := by
  obtain ⟨C_unit, _, _, hΦ, _, _⟩ := blaser_theorem4_part1_hardness k A hnc
  refine ⟨C_unit, fun Φ => ?_⟩; rw [not_iff_not, (hΦ Φ).2, CharP.cast_eq_zero_iff k p, Nat.dvd_iff_mod_eq_zero]

/-- Explicit `ZMod 2` (`⊕P`) instantiation of `Theorem 4(1)` (`[Blaser13-E1]`, no `[PerfectField]`!). -/
theorem blaser_theorem4_part1_parityp (A : Type*) [Ring A] [Algebra (ZMod 2) A] [Module.Finite (ZMod 2) A]
    (hnc : ∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) :
    ∃ C_unit : Matrix (Fin 3) (Fin 3) A, ∀ {n : Nat} (Φ : ThreeCNF n),
      cayleyDet (blaserMatrix Φ fun _ => C_unit) ≠ 0 ↔ Odd (satCount3 Φ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C_unit, h⟩ := blaser_theorem4_part1_modp (ZMod 2) A 2 hnc
  exact ⟨C_unit, fun Φ => (h Φ).trans (by rw [Nat.odd_iff]; omega)⟩

private theorem exists_choice_sandwiches_aux {A : Type*} [Ring A] :
    ∀ (L : List (List A)) (l : A), l * (L.map List.sum).prod ≠ 0 →
      ∃ g : Fin L.length → A, (∀ i, g i ∈ L[i.val]) ∧ l * ((List.finRange L.length).map g).prod ≠ 0
  | [], l, hl => ⟨Fin.elim0, fun i => i.elim0, by simpa using hl⟩
  | ts :: rest, l, hl => by
      rw [List.map_cons, List.prod_cons, ← mul_assoc] at hl
      have hsum : (ts.map fun x => l * x).sum * (rest.map List.sum).prod ≠ 0 := by
        have hm : (ts.map fun x => l * x).sum = l * ts.sum := by
          clear hl; induction ts with | nil => simp | cons y ys ih => simp [mul_add, ih]
        rwa [hm]
      have hex : ∃ x ∈ ts, (l * x) * (rest.map List.sum).prod ≠ 0 := by
        by_contra hall; push Not at hall; apply hsum
        have hz : (ts.map fun x => (l * x) * (rest.map List.sum).prod).sum = 0 := by
          clear hsum hl; induction ts with
          | nil => simp
          | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [hall y List.mem_cons_self, zero_add]; exact ih fun z hz => hall z (List.mem_cons_of_mem _ hz)
        have hmul : (ts.map fun x => l * x).sum * (rest.map List.sum).prod =
            (ts.map fun x => (l * x) * (rest.map List.sum).prod).sum := by
          clear hall hsum hl hz; induction ts with | nil => simp | cons y ys ih => simp [add_mul, ih]
        rw [hmul, hz]
      obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex
      obtain ⟨g', hg'_mem, hg'_prod⟩ := exists_choice_sandwiches_aux rest (l * x₀) hx₀_ne
      refine ⟨Fin.cases x₀ g', fun i => Fin.cases hx₀ hg'_mem i, ?_⟩
      change l * ((List.finRange (rest.length + 1)).map (Fin.cases x₀ g')).prod ≠ 0
      rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.cases_zero, List.map_map, ← mul_assoc]
      exact hg'_prod

/-- **`Theorem 5` Variable-Algebra Hardness (`[Blaser13-E2, E3]`):**
Whenever the commutator ideal `commIdeal A` of `[Field k] [Ring A] [Algebra k A] [Nontrivial A]`
has nilpotency index strictly exceeding `3 * (balanceThreeCNF Φ).length / 2`, there exists an
explicit `(3 * m / 2)`-tuple of equality-core commutator gadgets `cs` over `A` whose nonzero
ordered product `W ≠ 0` embeds `satCount3 Φ` into `cayleyDet (blaserMatrix Φ cs)` over every
field `k` (contrasted by `ut3_nilpotencyIndex_eq_three` vs `ut4_commIdeal_cube_ne_bot`). -/
theorem blaser_theorem5_variable_alg (k A : Type*) [Field k] [Ring A] [Algebra k A] [Nontrivial A]
    {n : Nat} (Φ : ThreeCNF n)
    (hnilp : ((3 * (balanceThreeCNF Φ).length / 2 : Nat) : WithTop Nat) < nilpotencyIndex (commIdeal A)) :
    ∃ (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) (W : A),
      (∀ μ, IsEqCoreMatrix (cs μ)) ∧ W ≠ 0 ∧
      cayleyDet (blaserMatrix Φ cs) = ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length) * (satCount3 Φ : ℤ)) • W ∧
      (cayleyDet (blaserMatrix Φ cs) = 0 ↔ (satCount3 Φ : k) = 0) := by
  let P := 3 * (balanceThreeCNF Φ).length / 2
  have hpow_ne : (commIdeal A) ^ P ≠ ⊥ := (lt_nilpotencyIndex_iff_pow_ne_bot (commIdeal A) P).mp hnilp
  obtain ⟨xs, hxs_mem, hxs_prod⟩ := exists_tuple_prod_ne_zero_of_ideal_pow_ne_bot (commIdeal A) P hpow_ne
  let tsOf : Fin P → List (A × A × A × A) := fun μ => (commIdeal_mem_iff_sum_sandwiches.mp (hxs_mem μ)).choose
  let evalSw : A × A × A × A → A := fun p => p.1 * (p.2.1 * p.2.2.1 - p.2.2.1 * p.2.1) * p.2.2.2
  have htsOf_eq : ∀ μ : Fin P, ((tsOf μ).map evalSw).sum = xs μ := fun μ =>
    ((commIdeal_mem_iff_sum_sandwiches.mp (hxs_mem μ)).choose_spec).symm
  let L : List (List A) := (List.finRange P).map fun μ => (tsOf μ).map evalSw
  have hL_prod : 1 * (L.map List.sum).prod ≠ 0 := by
    have heq : L.map List.sum = (List.finRange P).map xs := by
      dsimp only [L]; rw [List.map_map]; exact List.map_congr_left fun μ _ => htsOf_eq μ
    rw [one_mul, heq]; exact hxs_prod
  obtain ⟨g, hg_mem, hg_prod⟩ := exists_choice_sandwiches_aux L 1 hL_prod
  rw [one_mul] at hg_prod
  have hpick : ∀ μ : Fin P, ∃ p ∈ tsOf μ, evalSw p = g ⟨μ.val, by simp [L]⟩ := fun μ => by
    have hm' : g ⟨μ.val, by simp [L]⟩ ∈ (tsOf μ).map evalSw := by
      simpa [L, List.getElem_map] using hg_mem ⟨μ.val, by simp [L]⟩
    exact List.mem_map.mp hm'
  let ps : Fin P → A × A × A × A := fun μ => (hpick μ).choose
  let cs : Fin P → Matrix (Fin 3) (Fin 3) A := fun μ => eqCore (ps μ).1 (ps μ).2.2.1 (ps μ).2.1 (ps μ).2.2.2
  let W : A := ((List.finRange P).map fun μ => cayleyDet (cs μ)).prod
  have hW_eq : W = ((List.finRange L.length).map g).prod := by
    dsimp only [W, cs]; simp only [cayleyDet_eqCore]
    have hfin : (List.finRange P).map (fun μ : Fin P => evalSw (ps μ)) = (List.finRange L.length).map g := by
      have hlen : L.length = P := by simp [L]
      refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange] at h1 h2 ⊢
      exact (hpick ⟨i, by simp [List.length_map] at h1; exact h1⟩).choose_spec.2
    exact congrArg List.prod hfin
  have hW_ne : W ≠ 0 := hW_eq ▸ hg_prod
  have hdet := blaser_threeCNF_cayleyDet Φ cs (fun μ => isEqCoreMatrix_eqCore _ _ _ _)
  refine ⟨cs, W, fun μ => isEqCoreMatrix_eqCore _ _ _ _, hW_ne, hdet, ?_⟩
  rw [hdet, ← int_cast_smul_eq_zsmul k A, smul_eq_zero]
  have hW_ne' : ((List.finRange (3 * (balanceThreeCNF Φ).length / 2)).map fun μ => cayleyDet (cs μ)).prod ≠ 0 :=
    hW_ne
  have hpow_k : (((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length) : ℤ) : k) ≠ 0 := by simp
  rw [or_iff_left hW_ne', Int.cast_mul, mul_eq_zero, or_iff_right hpow_k, Int.cast_natCast]

end GlobalHardness

end PNP.Blaser13CayleyDetHardnessTheorem
