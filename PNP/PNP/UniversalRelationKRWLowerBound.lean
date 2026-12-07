/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRWBlockCompositionCore
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Universal-Relation KRW Composition Lower Bounds and Khrapchenko Bounds

This module proves unconditional non-monotone De Morgan formula and Karchmer–Wigderson
communication lower bounds culminating in the Gavinsky–Meir–Weinstein–Wigderson
(`GMWW18`) direct-sum composition theorem for the universal relation:

1. **Khrapchenko's Lower Bound & Exact Parity Composition (`Section 1`):**
   - Formalizes bipartite Hamming-edge counting `khrapchenkoEdges A B` and proves
     Khrapchenko's formula-size lower bound `khrapchenko_leafSize_lb`: for every
     `DeMorganFormula n` separating `A` and `B`,
     `(khrapchenkoEdges A B).card ^ 2 ≤ φ.leafSize * A.card * B.card`.
   - Derives quadratic formula size (`n ^ 2 ≤ minDeMorganLeafSize (parityFn n)`),
     logarithmic depth (`2 * Nat.log2 n ≤ minDeMorganDepth (parityFn n)`), and exact
     additive depth `2 * (k₁ + k₂)` for `blockComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂))`.
2. **Protocol Traces, Rectangles & the Universal Relation (`Section 2`):**
   - Formalizes binary protocol leaf paths (`leafPath`, `allLeafPaths`), combinatorial
     rectangles (`leafPath_rect`), protocol specialization/pruning (`pruneProtocol`),
     and bit-transmission gadgets (`aliceSendBits`, `bobSendBits`).
   - Defines both total `UnivRel n` (with `none` rejection on `x = y`) and promise
     `UnivRelProm n` (`x ≠ y`), proving `2 ^ n ≤ minLeafCount`, `n ≤ minDepth ≤ n + clog 2 (n + 1)`
     for `UnivRel n`, `n - 1 ≤ minDepth` for `UnivRelProm n`, and the 2-bit reduction
     `univRel_reduces_to_univRelProm`.
3. **Unconditional `GMWW18` Lower Bound for `R_g ⋄ U_n` (`Section 3`):**
   - Defines `compUnivRel g n` (`R_g ⋄ U_n`), embeds `KW(g ⋄ f)`, `KW(g)`, and `U_n` into
     `compUnivRel g n` with zero communication overhead, and proves `1`-agreement (`ZMod`)
     and `t`-agreement (`GaloisField 2 n` polynomial root bound) upper bounds on
     agreeing matrix families.
   - Proves `gmww_leafCount_lower_bound` and `kw_comp_univRel_lower_bound`:
     `minDeMorganLeafSize g * 2 ^ n ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6))`
     and `CC(R_g ⋄ U_n) ≥ log₂ L(g) + n - O((1 + m / n) log m)` (and via Spira balancing,
     `(1 / 6) * D(g) + n - O((1 + m / n) log m)`).
4. **Shannon Counting & Unconditional `U_m ⋄ U_n` Lower Bound (`Section 4`):**
   - Constructs a prefix-free self-delimiting binary encoding (`encodeDeMorgan`,
     `decodeDeMorganAux`) of `DeMorganFormula m`, proving Shannon's counting lower bound
     `exists_hard_deMorgan_leafSize` (`L(g) ≥ 2 ^ m / (Nat.clog 2 (m + 1) + 6)`).
   - Combines Shannon counting with `GMWW18` to prove both the upper bound
     `univCompRel_depth_ub` and unconditional composition lower bound
     `univCompRel_depth_lb` (`CC(U_m ⋄ U_n) ≥ m + n - O((1 + m / n) log m)`).

## Literature Attribution & Prior Art

- Khrapchenko (*Math. Notes Acad. Sci. USSR* 11:276–281, 1972) proved the quadratic
  `E(A, B)² ≤ L(φ) · |A| · |B|` lower bound for Boolean formulas.
- Karchmer, Raz, & Wigderson (*Comput. Complex.* 5(3–4):191–204, 1995) and Håstad &
  Wigderson (1993) studied the universal relation `U_n` and composition `U_m ⋄ U_n`.
- Edmonds, Impagliazzo, Rudich, & Sgall (*Comput. Complex.* 10(3):210–246, 2001) proved
  `CC(R_g ⋄ U_n) ≥ Ω(D(g)) + n` for balanced/sublinear error regimes via communication
  protocols for `U_m ⋄ U_n`.
- Gavinsky, Meir, Weinstein, & Wigderson (*SIAM J. Comput.* 46(1):114–131, 2017/2018)
  established the direct-sum lower bound `log L(R_g ⋄ U_n) ≥ log L(g) + n - O((1 + m/n) log m)`
  and `CC(U_m ⋄ U_n) ≥ m + n - O((1 + m/n) log m)` via `t`-agreeing matrix bounds.
- Shannon (1949) introduced formula-counting lower bounds for random Boolean functions.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniversalRelationKRWLowerBound

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments parityFn parityFn_update_not)
open PNP.KRWBlockCompositionCore

/-! ## Section 1: Khrapchenko's Lower Bound and Exact Parity Composition -/

/-- Bipartite Hamming-1 edges from `A` to `B`: pairs `(x, i)` with `x ∈ A` and
`Function.update x i (!x i) ∈ B`. -/
def khrapchenkoEdges {n : Nat} (A B : Finset (Assignment n)) :
    Finset (Assignment n × Fin n) :=
  (A ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => Function.update p.1 p.2 (!p.1 p.2) ∈ B)

private theorem nat_four_mul_le_add_sq (x y : Nat) : 4 * x * y ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : Int) - (y : Int))]

private theorem khrapchenko_combine {u₁ u₂ L₁ L₂ a₁ a₂ b : Nat}
    (h₁ : u₁ ^ 2 ≤ L₁ * a₁ * b) (h₂ : u₂ ^ 2 ≤ L₂ * a₂ * b) :
    (u₁ + u₂) ^ 2 ≤ (L₁ + L₂) * (a₁ + a₂) * b := by
  have hprod : (2 * u₁ * u₂) ^ 2 ≤ (L₁ * a₂ * b + L₂ * a₁ * b) ^ 2 := by
    calc
      (2 * u₁ * u₂) ^ 2 = 4 * (u₁ ^ 2) * (u₂ ^ 2) := by ring
      _ ≤ 4 * (L₁ * a₁ * b) * (L₂ * a₂ * b) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h₁) h₂
      _ = 4 * (L₁ * a₂ * b) * (L₂ * a₁ * b) := by ring
      _ ≤ (L₁ * a₂ * b + L₂ * a₁ * b) ^ 2 := nat_four_mul_le_add_sq _ _
  have hcross : 2 * u₁ * u₂ ≤ L₁ * a₂ * b + L₂ * a₁ * b :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hprod
  calc
    (u₁ + u₂) ^ 2 = u₁ ^ 2 + u₂ ^ 2 + 2 * u₁ * u₂ := by ring
    _ ≤ L₁ * a₁ * b + L₂ * a₂ * b + (L₁ * a₂ * b + L₂ * a₁ * b) := by
        exact Nat.add_le_add (Nat.add_le_add h₁ h₂) hcross
    _ = (L₁ + L₂) * (a₁ + a₂) * b := by ring

private theorem khrapchenkoEdges_card_swap {n : Nat} (A B : Finset (Assignment n)) :
    (khrapchenkoEdges A B).card = (khrapchenkoEdges B A).card := by
  refine Finset.card_bij (fun p _ => (Function.update p.1 p.2 (!p.1 p.2), p.2)) ?_ ?_ ?_
  · intro ⟨x, i⟩ hp
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hp ⊢
    refine ⟨hp.2, ?_⟩
    have hinv : Function.update (Function.update x i (!x i)) i
        (!(Function.update x i (!x i) i)) = x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [hinv]
    exact hp.1
  · intro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
    have hi : i₁ = i₂ := congrArg Prod.snd heq
    subst hi
    have hf : Function.update x₁ i₁ (!x₁ i₁) = Function.update x₂ i₁ (!x₂ i₁) :=
      congrArg Prod.fst heq
    ext1
    · funext j
      by_cases hj : j = i₁
      · subst hj
        have hval := congrFun hf j
        simp only [Function.update_self] at hval
        cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
      · have hval := congrFun hf j
        simpa [Function.update_of_ne hj] using hval
    · rfl
  · intro ⟨y, i⟩ hy
    simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hy
    refine ⟨⟨Function.update y i (!y i), i⟩, ?_, ?_⟩
    · simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true]
      refine ⟨hy.2, ?_⟩
      have hinv : Function.update (Function.update y i (!y i)) i
          (!(Function.update y i (!y i) i)) = y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [hinv]
      exact hy.1
    · ext1
      · funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · rfl

/-- **Khrapchenko's Theorem (1972):** For any `DeMorganFormula n` separating `A` from `B`
(`φ.eval = true` on `A` and `φ.eval = false` on `B`),
`(khrapchenkoEdges A B).card ^ 2 ≤ φ.leafSize * A.card * B.card`. -/
theorem khrapchenko_leafSize_lb {n : Nat} :
    ∀ (φ : DeMorganFormula n) (A B : Finset (Assignment n)),
      (∀ x ∈ A, φ.eval x = true) →
      (∀ y ∈ B, φ.eval y = false) →
      (khrapchenkoEdges A B).card ^ 2 ≤ φ.leafSize * A.card * B.card
  | .const b, A, B, hA, hB => by
      cases b
      · have hAe : A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have := hA x hx
          cases this
        subst hAe
        simp [khrapchenkoEdges]
      · have hBe : B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have := hB y hy
          cases this
        subst hBe
        simp [khrapchenkoEdges]
  | .atom v pos, A, B, hA, hB => by
      have hcoord : ∀ p ∈ khrapchenkoEdges A B, p.2 = v := by
        intro ⟨x, i⟩ hp
        simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hp
        have hx := hA x hp.1
        have hy := hB _ hp.2
        by_contra hne
        have hne' : i ≠ v := hne
        have hsame : Function.update x i (!x i) v = x v := by simp [Function.update_of_ne hne'.symm]
        dsimp only [DeMorganFormula.eval] at hx hy
        rw [hsame, hx] at hy
        cases hy
      have hleA : (khrapchenkoEdges A B).card ≤ A.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro ⟨x, i⟩ hp
          simp only [Finset.mem_coe, khrapchenkoEdges, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true] at hp
          exact hp.1
        · intro ⟨x₁, i₁⟩ hp₁ ⟨x₂, i₂⟩ hp₂ hfst
          have h1 := hcoord _ (Finset.mem_coe.mp hp₁)
          have h2 := hcoord _ (Finset.mem_coe.mp hp₂)
          dsimp only at hfst
          ext1 <;> [exact hfst; exact h1.trans h2.symm]
      have hleB : (khrapchenkoEdges A B).card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun p => Function.update p.1 p.2 (!p.1 p.2)) ?_ ?_
        · intro ⟨x, i⟩ hp
          simp only [Finset.mem_coe, khrapchenkoEdges, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true] at hp
          exact hp.2
        · intro p₁ hp₁ p₂ hp₂ hupd
          have h1 : p₁.2 = v := hcoord p₁ (Finset.mem_coe.mp hp₁)
          have h2 : p₂.2 = v := hcoord p₂ (Finset.mem_coe.mp hp₂)
          have h12 : p₁.2 = p₂.2 := h1.trans h2.symm
          ext1
          · funext j
            by_cases hj : j = p₁.2
            · have hval := congrFun hupd j
              dsimp only at hval
              rw [hj, h12] at hval
              simp only [Function.update_self] at hval
              cases hx1 : p₁.1 j <;> cases hx2 : p₂.1 j <;> simp_all
            · have hj2 : j ≠ p₂.2 := fun h => hj (h.trans h12.symm)
              have hval := congrFun hupd j
              dsimp only at hval
              rw [Function.update_of_ne hj, Function.update_of_ne hj2] at hval
              exact hval
          · exact h12
      calc
        (khrapchenkoEdges A B).card ^ 2
            = (khrapchenkoEdges A B).card * (khrapchenkoEdges A B).card := Nat.pow_two _
        _ ≤ A.card * B.card := Nat.mul_le_mul hleA hleB
        _ = DeMorganFormula.leafSize (.atom v pos) * A.card * B.card := by
            simp [DeMorganFormula.leafSize, Nat.one_mul]
  | .or l r, A, B, hA, hB => by
      let A₁ := A.filter (fun x => l.eval x = true)
      let A₂ := A.filter (fun x => l.eval x = false)
      have hA₁ : ∀ x ∈ A₁, l.eval x = true := fun x hx => (Finset.mem_filter.mp hx).2
      have hA₂ : ∀ x ∈ A₂, r.eval x = true := by
        intro x hx
        have ⟨hxA, hxf⟩ := Finset.mem_filter.mp hx
        have hor := hA x hxA
        dsimp only [DeMorganFormula.eval] at hor
        rw [hxf, Bool.false_or] at hor
        exact hor
      have hBl : ∀ y ∈ B, l.eval y = false := by
        intro y hy
        have h := hB y hy
        dsimp only [DeMorganFormula.eval] at h
        exact (Bool.or_eq_false_iff.mp h).1
      have hBr : ∀ y ∈ B, r.eval y = false := by
        intro y hy
        have h := hB y hy
        dsimp only [DeMorganFormula.eval] at h
        exact (Bool.or_eq_false_iff.mp h).2
      have ih₁ := khrapchenko_leafSize_lb l A₁ B hA₁ hBl
      have ih₂ := khrapchenko_leafSize_lb r A₂ B hA₂ hBr
      have hcardA : A₁.card + A₂.card = A.card := by
        have hsub : A = A₁ ∪ A₂ := by
          ext x
          simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hxA; cases hlx : l.eval x <;> simp [hxA, hlx]
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hdisj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          have hl1 := (Finset.mem_filter.mp h1).2
          have hl2 := (Finset.mem_filter.mp h2).2
          rw [hl1] at hl2
          cases hl2
        rw [hsub, Finset.card_union_of_disjoint hdisj]
      have hEsub : khrapchenkoEdges A B ⊆ khrapchenkoEdges A₁ B ∪ khrapchenkoEdges A₂ B := by
        intro ⟨x, i⟩ hp
        simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hp
        rw [Finset.mem_union]
        cases hlx : l.eval x with
        | true =>
            left
            simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              and_true, A₁]
            exact ⟨⟨hp.1, hlx⟩, hp.2⟩
        | false =>
            right
            simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              and_true, A₂]
            exact ⟨⟨hp.1, hlx⟩, hp.2⟩
      have hEcard : (khrapchenkoEdges A B).card ≤
          (khrapchenkoEdges A₁ B).card + (khrapchenkoEdges A₂ B).card :=
        Nat.le_trans (Finset.card_le_card hEsub) (Finset.card_union_le _ _)
      have hcomb := khrapchenko_combine ih₁ ih₂
      rw [hcardA] at hcomb
      have hpow : (khrapchenkoEdges A B).card ^ 2 ≤
          ((khrapchenkoEdges A₁ B).card + (khrapchenkoEdges A₂ B).card) ^ 2 :=
        Nat.pow_le_pow_left hEcard 2
      dsimp only [DeMorganFormula.leafSize]
      exact Nat.le_trans hpow hcomb
  | .and l r, A, B, hA, hB => by
      let B₁ := B.filter (fun y => l.eval y = false)
      let B₂ := B.filter (fun y => l.eval y = true)
      have hAl : ∀ x ∈ A, l.eval x = true := by
        intro x hx
        have h := hA x hx
        dsimp only [DeMorganFormula.eval] at h
        exact (Bool.and_eq_true_iff.mp h).1
      have hAr : ∀ x ∈ A, r.eval x = true := by
        intro x hx
        have h := hA x hx
        dsimp only [DeMorganFormula.eval] at h
        exact (Bool.and_eq_true_iff.mp h).2
      have hB₁ : ∀ y ∈ B₁, l.eval y = false := fun y hy => (Finset.mem_filter.mp hy).2
      have hB₂ : ∀ y ∈ B₂, r.eval y = false := by
        intro y hy
        have ⟨hyB, hyt⟩ := Finset.mem_filter.mp hy
        have hand := hB y hyB
        dsimp only [DeMorganFormula.eval] at hand
        rw [hyt, Bool.true_and] at hand
        exact hand
      have ih₁ := khrapchenko_leafSize_lb l A B₁ hAl hB₁
      have ih₂ := khrapchenko_leafSize_lb r A B₂ hAr hB₂
      rw [khrapchenkoEdges_card_swap A B₁, Nat.mul_right_comm l.leafSize A.card B₁.card] at ih₁
      have ih₁' : (khrapchenkoEdges B₁ A).card ^ 2 ≤ l.leafSize * B₁.card * A.card := ih₁
      rw [khrapchenkoEdges_card_swap A B₂, Nat.mul_right_comm r.leafSize A.card B₂.card] at ih₂
      have ih₂' : (khrapchenkoEdges B₂ A).card ^ 2 ≤ r.leafSize * B₂.card * A.card := ih₂
      have hcardB : B₁.card + B₂.card = B.card := by
        have hsub : B = B₁ ∪ B₂ := by
          ext y
          simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hyB; cases hly : l.eval y <;> simp [hyB, hly]
          · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        have hdisj : Disjoint B₁ B₂ := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          have hl1 := (Finset.mem_filter.mp h1).2
          have hl2 := (Finset.mem_filter.mp h2).2
          rw [hl1] at hl2
          cases hl2
        rw [hsub, Finset.card_union_of_disjoint hdisj]
      have hEsub : khrapchenkoEdges B A ⊆ khrapchenkoEdges B₁ A ∪ khrapchenkoEdges B₂ A := by
        intro ⟨y, i⟩ hp
        simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hp
        rw [Finset.mem_union]
        cases hly : l.eval y with
        | false =>
            left
            simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              and_true, B₁]
            exact ⟨⟨hp.1, hly⟩, hp.2⟩
        | true =>
            right
            simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              and_true, B₂]
            exact ⟨⟨hp.1, hly⟩, hp.2⟩
      have hEcard : (khrapchenkoEdges B A).card ≤
          (khrapchenkoEdges B₁ A).card + (khrapchenkoEdges B₂ A).card :=
        Nat.le_trans (Finset.card_le_card hEsub) (Finset.card_union_le _ _)
      have hcomb := khrapchenko_combine ih₁' ih₂'
      rw [hcardB] at hcomb
      have hpow : (khrapchenkoEdges B A).card ^ 2 ≤
          ((khrapchenkoEdges B₁ A).card + (khrapchenkoEdges B₂ A).card) ^ 2 :=
        Nat.pow_le_pow_left hEcard 2
      have hres := Nat.le_trans hpow hcomb
      rw [← khrapchenkoEdges_card_swap A B] at hres
      dsimp only [DeMorganFormula.leafSize]
      simpa [Nat.mul_assoc, Nat.mul_comm (B.card) (A.card)] using hres

private theorem khrapchenko_all_flip_lb {n : Nat} {f : Assignment n → Bool}
    (hflip : ∀ (x : Assignment n) (i : Fin n), f (Function.update x i (!x i)) = !(f x))
    (φ : DeMorganFormula n) (hev : ∀ x, φ.eval x = f x) :
    n ^ 2 ≤ φ.leafSize := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    let i0 : Fin n := ⟨0, hn0⟩
    let U : Finset (Assignment n) := (allAssignments n).toFinset
    let A := U.filter (fun x => f x = true)
    let B := U.filter (fun x => f x = false)
    have hAB : A.card = B.card := by
      refine Finset.card_bij (fun x _ => Function.update x i0 (!x i0)) ?_ ?_ ?_
      · intro x hx
        have ⟨_, hfx⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_allAssignments _), ?_⟩
        rw [hflip x i0, hfx]
        rfl
      · intro x₁ _ x₂ _ hupd
        funext j
        by_cases hj : j = i0
        · subst hj
          have hval := congrFun hupd i0
          simp only [Function.update_self] at hval
          cases hx1 : x₁ i0 <;> cases hx2 : x₂ i0 <;> simp_all
        · have hval := congrFun hupd j
          rw [Function.update_of_ne hj, Function.update_of_ne hj] at hval
          exact hval
      · intro y hy
        have ⟨_, hfy⟩ := Finset.mem_filter.mp hy
        refine ⟨Function.update y i0 (!y i0), Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (mem_allAssignments _), ?_⟩, ?_⟩
        · rw [hflip y i0, hfy]; rfl
        · funext j
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Function.update_of_ne hj]
    have hAne : 0 < A.card := by
      let x0 : Assignment n := fun _ => false
      cases hx0 : f x0 with
      | true => exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (mem_allAssignments _), hx0⟩⟩
      | false =>
          rw [hAB]
          exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (mem_allAssignments _), hx0⟩⟩
    have hEall : khrapchenkoEdges A B = A ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨x, i⟩
      simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true]
      constructor
      · intro h; exact h.1
      · intro hxA
        refine ⟨hxA, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (mem_allAssignments _), ?_⟩⟩
        rw [hflip x i, (Finset.mem_filter.mp hxA).2]
        rfl
    have hEcard : (khrapchenkoEdges A B).card = A.card * n := by
      rw [hEall, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hlb := khrapchenko_leafSize_lb φ A B
      (fun x hx => (hev x).trans (Finset.mem_filter.mp hx).2)
      (fun y hy => (hev y).trans (Finset.mem_filter.mp hy).2)
    rw [hEcard, ← hAB] at hlb
    have hmul : A.card ^ 2 * n ^ 2 ≤ A.card ^ 2 * φ.leafSize := by
      calc
        A.card ^ 2 * n ^ 2 = (A.card * n) ^ 2 := by ring
        _ ≤ φ.leafSize * A.card * A.card := hlb
        _ = A.card ^ 2 * φ.leafSize := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hAne)

/-- **Khrapchenko's Quadratic Parity Lower Bound:** any `DeMorganFormula n` computing
`parityFn n` has leaf size at least `n ^ 2`. -/
theorem parity_leafSize_lb (n : Nat) : n ^ 2 ≤ minDeMorganLeafSize (parityFn n) := by
  obtain ⟨φ, hφs, hφev⟩ := minDeMorganLeafSize_achievable (parityFn n)
  exact Nat.le_trans (khrapchenko_all_flip_lb (fun x i => parityFn_update_not x i) φ hφev) hφs

/-- **Khrapchenko's Parity Depth Lower Bound:** `2 * Nat.log2 n ≤ minDeMorganDepth (parityFn n)`
for every `n ≥ 1`. -/
theorem parity_depth_lb {n : Nat} (hn : 0 < n) :
    2 * Nat.log2 n ≤ minDeMorganDepth (parityFn n) := by
  have hlog : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 (by omega)).mp le_rfl
  have hpow : 2 ^ (2 * Nat.log2 n) ≤ n ^ 2 := by
    rw [Nat.mul_comm, Nat.pow_mul, Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul hlog hlog
  have hsz : n ^ 2 ≤ 2 ^ minDeMorganDepth (parityFn n) :=
    Nat.le_trans (parity_leafSize_lb n) (minDeMorganLeafSize_le_two_pow_depth (parityFn n))
  have hpow_le : 2 ^ (2 * Nat.log2 n) ≤ 2 ^ minDeMorganDepth (parityFn n) :=
    Nat.le_trans hpow hsz
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le

private theorem blockComp_parity_flip {m k : Nat} (hk : 0 < k)
    (x : Assignment (m * k)) (e : Fin (m * k)) :
    blockComp (parityFn m) (parityFn k) (Function.update x e (!x e)) =
      !(blockComp (parityFn m) (parityFn k) x) := by
  let i0 := blockIdx hk e
  let j0 := blockOff hk e
  have he_eq : blockCoord i0 j0 = e := blockCoord_blockIdx_blockOff hk e
  have hslice_upd :
      (fun i => parityFn k (blockSlice (Function.update x e (!x e)) i)) =
        Function.update (fun i => parityFn k (blockSlice x i)) i0
          (!(parityFn k (blockSlice x i0))) := by
    funext i
    by_cases hi : i = i0
    · subst hi
      rw [Function.update_self]
      have hs : blockSlice (Function.update x e (!x e)) i0 =
          Function.update (blockSlice x i0) j0 (!(blockSlice x i0 j0)) := by
        funext j
        dsimp only [blockSlice]
        by_cases hj : j = j0
        · subst hj
          rw [he_eq, Function.update_self, Function.update_self]
        · have hne : blockCoord i0 j ≠ e := by
            intro heq
            have h1 : blockOff hk (blockCoord i0 j) = blockOff hk e := congrArg (blockOff hk) heq
            rw [blockOff_blockCoord] at h1
            exact hj h1
          rw [Function.update_of_ne hne, Function.update_of_ne hj]
          rfl
      rw [hs, parityFn_update_not]
    · rw [Function.update_of_ne hi]
      have hs : blockSlice (Function.update x e (!x e)) i = blockSlice x i := by
        funext j
        dsimp only [blockSlice]
        have hne : blockCoord i j ≠ e := by
          intro heq
          have h1 : blockIdx hk (blockCoord i j) = blockIdx hk e := congrArg (blockIdx hk) heq
          rw [blockIdx_blockCoord] at h1
          exact hi h1
        rw [Function.update_of_ne hne]
      rw [hs]
  dsimp only [blockComp]
  rw [hslice_upd, parityFn_update_not]

/-- **Exact Quadratic Leaf-Size on Composed Parity:**
`(m * k) ^ 2 ≤ minDeMorganLeafSize (blockComp (parityFn m) (parityFn k))`. -/
theorem parity_blockComp_leafSize_lb {m k : Nat} (hk : 0 < k) :
    (m * k) ^ 2 ≤ minDeMorganLeafSize (blockComp (parityFn m) (parityFn k)) := by
  obtain ⟨φ, hφs, hφev⟩ :=
    minDeMorganLeafSize_achievable (blockComp (parityFn m) (parityFn k))
  exact Nat.le_trans (khrapchenko_all_flip_lb (fun x e => blockComp_parity_flip hk x e) φ hφev) hφs

/-- Exact additive formula depth lower bound `2 * (k₁ + k₂)` for `parityFn (2 ^ k₁) ⋄ parityFn (2 ^ k₂)`. -/
theorem parity_blockComp_additive_depth_lb (k₁ k₂ : Nat) :
    2 * (k₁ + k₂) ≤
      minDeMorganDepth (blockComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂))) := by
  have hkpos : 0 < 2 ^ k₂ := Nat.pow_pos (by decide)
  have hlb := parity_blockComp_leafSize_lb (m := 2 ^ k₁) hkpos
  have hup := minDeMorganLeafSize_le_two_pow_depth
    (blockComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂)))
  have hpow : (2 ^ k₁ * 2 ^ k₂) ^ 2 = 2 ^ (2 * (k₁ + k₂)) := by
    rw [← Nat.pow_add, Nat.mul_comm 2 (k₁ + k₂), Nat.pow_mul, Nat.pow_two]
  rw [hpow] at hlb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans hlb hup)

/-! ## Section 2: Protocol Leaf Paths, Rectangles, Pruning, and the Universal Relation -/

/-- The binary transcript path taken by protocol `p` on input pair `(x, y)`. -/
def leafPath {X Y Out : Type} : CommProtocol X Y Out → X → Y → List Bool
  | .leaf _, _, _ => []
  | .alice f l r, x, y => if f x then true :: leafPath r x y else false :: leafPath l x y
  | .bob g l r, x, y => if g y then true :: leafPath r x y else false :: leafPath l x y

/-- Choice-free enumeration of all leaf transcript paths of `p : CommProtocol X Y Out`. -/
def allLeafPaths {X Y Out : Type} : CommProtocol X Y Out → List (List Bool)
  | .leaf _ => [[]]
  | .alice _ l r => (allLeafPaths l).map (false :: ·) ++ (allLeafPaths r).map (true :: ·)
  | .bob _ l r => (allLeafPaths l).map (false :: ·) ++ (allLeafPaths r).map (true :: ·)

/-- `(allLeafPaths p).length = p.leafCount`. -/
@[simp] theorem allLeafPaths_length {X Y Out : Type} (p : CommProtocol X Y Out) :
    (allLeafPaths p).length = p.leafCount := by
  induction p with
  | leaf _ => rfl
  | alice _ l r ihl ihr => simp [allLeafPaths, CommProtocol.leafCount, ihl, ihr]
  | bob _ l r ihl ihr => simp [allLeafPaths, CommProtocol.leafCount, ihl, ihr]

/-- Every protocol's `allLeafPaths` list has no duplicate paths. -/
theorem allLeafPaths_nodup {X Y Out : Type} (p : CommProtocol X Y Out) :
    (allLeafPaths p).Nodup := by
  induction p with
  | leaf _ => simp [allLeafPaths]
  | alice _ l r ihl ihr =>
      dsimp only [allLeafPaths]
      rw [List.nodup_append]
      refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
              ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      cases hxy
  | bob _ l r ihl ihr =>
      dsimp only [allLeafPaths]
      rw [List.nodup_append]
      refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
              ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      cases hxy

/-- Every transcript `leafPath p x y` belongs to `allLeafPaths p`. -/
theorem leafPath_mem_allLeafPaths {X Y Out : Type} (p : CommProtocol X Y Out)
    (x : X) (y : Y) : leafPath p x y ∈ allLeafPaths p := by
  induction p with
  | leaf _ => simp [leafPath, allLeafPaths]
  | alice f l r ihl ihr =>
      dsimp only [leafPath, allLeafPaths]
      cases f x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [leafPath, allLeafPaths]
      cases g y <;> simp [ihl, ihr]

/-- Two input pairs reaching the same leaf transcript produce the same protocol output. -/
theorem run_eq_of_leafPath_eq {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) {x x' : X} {y y' : Y},
      leafPath p x y = leafPath p x' y' → p.run x y = p.run x' y'
  | .leaf _, _, _, _, _, _ => rfl
  | .alice f l r, x, x', y, y', h => by
      dsimp only [leafPath] at h
      dsimp only [CommProtocol.run]
      cases hx : f x <;> cases hx' : f x' <;> simp [hx, hx'] at h
      · exact run_eq_of_leafPath_eq l h
      · exact run_eq_of_leafPath_eq r h
  | .bob g l r, x, x', y, y', h => by
      dsimp only [leafPath] at h
      dsimp only [CommProtocol.run]
      cases hy : g y <;> cases hy' : g y' <;> simp [hy, hy'] at h
      · exact run_eq_of_leafPath_eq l h
      · exact run_eq_of_leafPath_eq r h

/-- **Combinatorial Rectangle Property:** if `(x, y)` and `(x', y')` reach the same leaf path,
then `(x, y')` and `(x', y)` also reach that exact same leaf path. -/
theorem leafPath_rect {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) {x x' : X} {y y' : Y},
      leafPath p x y = leafPath p x' y' →
      leafPath p x y' = leafPath p x y ∧ leafPath p x' y = leafPath p x y
  | .leaf _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .alice f l r, x, x', y, y', h => by
      dsimp only [leafPath] at h ⊢
      cases hx : f x <;> cases hx' : f x' <;> simp [hx, hx'] at h
      · have ih := leafPath_rect l h
        exact ⟨congrArg (false :: ·) ih.1, congrArg (false :: ·) ih.2⟩
      · have ih := leafPath_rect r h
        exact ⟨congrArg (true :: ·) ih.1, congrArg (true :: ·) ih.2⟩
  | .bob g l r, x, x', y, y', h => by
      dsimp only [leafPath] at h ⊢
      cases hy : g y <;> cases hy' : g y' <;> simp [hy, hy'] at h
      · have ih := leafPath_rect l h
        exact ⟨congrArg (false :: ·) ih.1, congrArg (false :: ·) ih.2⟩
      · have ih := leafPath_rect r h
        exact ⟨congrArg (true :: ·) ih.1, congrArg (true :: ·) ih.2⟩

/-- Alice's combinatorial projection of leaf `ℓ`: `x` can reach `ℓ` for some `y`. -/
def AliceAt {X Y Out : Type} (p : CommProtocol X Y Out) (ℓ : List Bool) (x : X) : Prop :=
  ∃ y : Y, leafPath p x y = ℓ

/-- Bob's combinatorial projection of leaf `ℓ`: `y` can reach `ℓ` for some `x`. -/
def BobAt {X Y Out : Type} (p : CommProtocol X Y Out) (ℓ : List Bool) (y : Y) : Prop :=
  ∃ x : X, leafPath p x y = ℓ

/-- Rectangle characterization of `leafPath`: `(x, y)` reaches `ℓ` iff `AliceAt p ℓ x` and
`BobAt p ℓ y`. -/
theorem leafPath_eq_iff_aliceAt_bobAt {X Y Out : Type} (p : CommProtocol X Y Out)
    (ℓ : List Bool) (x : X) (y : Y) :
    leafPath p x y = ℓ ↔ AliceAt p ℓ x ∧ BobAt p ℓ y := by
  constructor
  · intro h
    exact ⟨⟨y, h⟩, ⟨x, h⟩⟩
  · rintro ⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩
    have hrect := (leafPath_rect p (hy'.trans hx'.symm)).1
    exact hrect.trans hy'

/-- Transform each leaf of `p` into a continuation protocol `k o`, composing communication trees. -/
def bindProtocol {X Y O₁ O₂ : Type} :
    CommProtocol X Y O₁ → (O₁ → CommProtocol X Y O₂) → CommProtocol X Y O₂
  | .leaf o, k => k o
  | .alice f l r, k => .alice f (bindProtocol l k) (bindProtocol r k)
  | .bob g l r, k => .bob g (bindProtocol l k) (bindProtocol r k)

/-- `bindProtocol` evaluates `p` then runs `k` on the output. -/
@[simp] theorem bindProtocol_run {X Y O₁ O₂ : Type}
    (p : CommProtocol X Y O₁) (k : O₁ → CommProtocol X Y O₂) (x : X) (y : Y) :
    (bindProtocol p k).run x y = (k (p.run x y)).run x y := by
  induction p with
  | leaf o => rfl
  | alice f l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.run]
      cases f x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.run]
      cases g y <;> simp [ihl, ihr]

/-- Depth of `bindProtocol p k` is at most `p.depth + d` when every continuation has depth `≤ d`. -/
theorem bindProtocol_depth_le {X Y O₁ O₂ : Type}
    (p : CommProtocol X Y O₁) (k : O₁ → CommProtocol X Y O₂)
    {d : Nat} (hd : ∀ o, (k o).depth ≤ d) :
    (bindProtocol p k).depth ≤ p.depth + d := by
  induction p with
  | leaf o => simpa [bindProtocol, CommProtocol.depth] using hd o
  | alice _ l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.depth]
      omega
  | bob _ l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.depth]
      omega

/-- Leaf count of `bindProtocol p k` is at most `p.leafCount * L` when every continuation
has `≤ L` leaves. -/
theorem bindProtocol_leafCount_le {X Y O₁ O₂ : Type}
    (p : CommProtocol X Y O₁) (k : O₁ → CommProtocol X Y O₂)
    {L : Nat} (hL : ∀ o, (k o).leafCount ≤ L) :
    (bindProtocol p k).leafCount ≤ p.leafCount * L := by
  induction p with
  | leaf o => simpa [bindProtocol, CommProtocol.leafCount] using hL o
  | alice _ l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.leafCount]
      rw [Nat.add_mul]
      exact Nat.add_le_add ihl ihr
  | bob _ l r ihl ihr =>
      dsimp only [bindProtocol, CommProtocol.leafCount]
      rw [Nat.add_mul]
      exact Nat.add_le_add ihl ihr

private def leafTraceAux {X Y Out : Type} :
    CommProtocol X Y Out → List Bool → CommProtocol X Y (List Bool)
  | .leaf _, acc => .leaf acc.reverse
  | .alice f l r, acc => .alice f (leafTraceAux l (false :: acc)) (leafTraceAux r (true :: acc))
  | .bob g l r, acc => .bob g (leafTraceAux l (false :: acc)) (leafTraceAux r (true :: acc))

/-- Protocol with the exact same decision tree as `p` that outputs the leaf transcript `leafPath p x y`. -/
def leafTraceProtocol {X Y Out : Type} (p : CommProtocol X Y Out) :
    CommProtocol X Y (List Bool) :=
  leafTraceAux p []

private theorem leafTraceAux_run {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (acc : List Bool) (x : X) (y : Y),
      (leafTraceAux p acc).run x y = acc.reverse ++ leafPath p x y
  | .leaf _, acc, _, _ => by simp [leafTraceAux, CommProtocol.run, leafPath]
  | .alice f l r, acc, x, y => by
      dsimp only [leafTraceAux, CommProtocol.run, leafPath]
      cases hfx : f x <;> simp [hfx, leafTraceAux_run, List.reverse_cons]
  | .bob g l r, acc, x, y => by
      dsimp only [leafTraceAux, CommProtocol.run, leafPath]
      cases hgy : g y <;> simp [hgy, leafTraceAux_run, List.reverse_cons]

/-- Running `leafTraceProtocol p` on `(x, y)` returns `leafPath p x y`. -/
@[simp] theorem leafTraceProtocol_run {X Y Out : Type}
    (p : CommProtocol X Y Out) (x : X) (y : Y) :
    (leafTraceProtocol p).run x y = leafPath p x y := by
  simpa [leafTraceProtocol] using leafTraceAux_run p [] x y

private theorem leafTraceAux_leafPath {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (acc : List Bool) (x : X) (y : Y),
      leafPath (leafTraceAux p acc) x y = leafPath p x y
  | .leaf _, _, _, _ => rfl
  | .alice f l r, acc, x, y => by
      dsimp only [leafTraceAux, leafPath]
      cases hfx : f x <;> simp [hfx, leafTraceAux_leafPath]
  | .bob g l r, acc, x, y => by
      dsimp only [leafTraceAux, leafPath]
      cases hgy : g y <;> simp [hgy, leafTraceAux_leafPath]

private theorem leafTraceAux_allLeafPaths {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (acc : List Bool),
      allLeafPaths (leafTraceAux p acc) = allLeafPaths p
  | .leaf _, _ => rfl
  | .alice _ l r, acc => by
      simp [leafTraceAux, allLeafPaths, leafTraceAux_allLeafPaths]
  | .bob _ l r, acc => by
      simp [leafTraceAux, allLeafPaths, leafTraceAux_allLeafPaths]

/-- Prune dead subtrees of `p` relative to candidate domain lists `As : List X` and `Bs : List Y`. -/
def pruneProtocol {X Y Out : Type} :
    CommProtocol X Y Out → List X → List Y → CommProtocol X Y Out
  | .leaf o, _, _ => .leaf o
  | .alice f l r, As, Bs =>
      let AsT := As.filter f
      let AsF := As.filter (fun x => !f x)
      if AsT.isEmpty then pruneProtocol l AsF Bs
      else if AsF.isEmpty then pruneProtocol r AsT Bs
      else .alice f (pruneProtocol l AsF Bs) (pruneProtocol r AsT Bs)
  | .bob g l r, As, Bs =>
      let BsT := Bs.filter g
      let BsF := Bs.filter (fun y => !g y)
      if BsT.isEmpty then pruneProtocol l As BsF
      else if BsF.isEmpty then pruneProtocol r As BsT
      else .bob g (pruneProtocol l As BsF) (pruneProtocol r As BsT)

private theorem isEmpty_eq_false_mem {α : Type} {xs : List α} (h : xs.isEmpty = false) :
    xs ≠ [] := by
  intro he; rw [he] at h; cases h

private theorem list_filter_nonempty_forall {α : Type} (xs : List α) (f : α → Bool)
    (h : (xs.filter f).isEmpty = true) : ∀ x ∈ xs, f x = false := by
  intro x hx
  by_contra hne
  have ht : f x = true := Bool.eq_true_of_not_eq_false hne
  have hmem : x ∈ xs.filter f := List.mem_filter.mpr ⟨hx, ht⟩
  cases heq : xs.filter f with
  | nil => rw [heq] at hmem; simp at hmem
  | cons a t => rw [heq] at h; simp at h

private theorem list_filter_not_nonempty_forall {α : Type} (xs : List α) (f : α → Bool)
    (h : (xs.filter (fun x => !f x)).isEmpty = true) : ∀ x ∈ xs, f x = true := by
  intro x hx
  by_contra hne
  have hf : f x = false := Bool.eq_false_iff.mpr hne
  have hmem : x ∈ xs.filter (fun x => !f x) := List.mem_filter.mpr ⟨hx, by simp [hf]⟩
  cases heq : xs.filter (fun x => !f x) with
  | nil => rw [heq] at hmem; simp at hmem
  | cons a t => rw [heq] at h; simp at h

/-- `pruneProtocol p As Bs` preserves `p.run x y` for every `(x, y) ∈ As × Bs`. -/
theorem pruneProtocol_run {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (As : List X) (Bs : List Y)
      (x : X) (y : Y), x ∈ As → y ∈ Bs →
      (pruneProtocol p As Bs).run x y = p.run x y
  | .leaf _, _, _, _, _, _, _ => rfl
  | .alice f l r, As, Bs, x, y, hx, hy => by
      dsimp only [pruneProtocol]
      split_ifs with hT hF
      · have hfx := list_filter_nonempty_forall As f hT x hx
        dsimp only [CommProtocol.run]
        simp only [hfx, Bool.false_eq_true, ↓reduceIte]
        exact pruneProtocol_run l (As.filter (fun x => !f x)) Bs x y
          (List.mem_filter.mpr ⟨hx, by simp [hfx]⟩) hy
      · have hfx := list_filter_not_nonempty_forall As f hF x hx
        dsimp only [CommProtocol.run]
        simp only [hfx, ↓reduceIte]
        exact pruneProtocol_run r (As.filter f) Bs x y
          (List.mem_filter.mpr ⟨hx, hfx⟩) hy
      · dsimp only [CommProtocol.run]
        cases hfx : f x with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact pruneProtocol_run l (As.filter (fun x => !f x)) Bs x y
              (List.mem_filter.mpr ⟨hx, by simp [hfx]⟩) hy
        | true =>
            simp only [↓reduceIte]
            exact pruneProtocol_run r (As.filter f) Bs x y
              (List.mem_filter.mpr ⟨hx, hfx⟩) hy
  | .bob g l r, As, Bs, x, y, hx, hy => by
      dsimp only [pruneProtocol]
      split_ifs with hT hF
      · have hgy := list_filter_nonempty_forall Bs g hT y hy
        dsimp only [CommProtocol.run]
        simp only [hgy, Bool.false_eq_true, ↓reduceIte]
        exact pruneProtocol_run l As (Bs.filter (fun y => !g y)) x y hx
          (List.mem_filter.mpr ⟨hy, by simp [hgy]⟩)
      · have hgy := list_filter_not_nonempty_forall Bs g hF y hy
        dsimp only [CommProtocol.run]
        simp only [hgy, ↓reduceIte]
        exact pruneProtocol_run r As (Bs.filter g) x y hx
          (List.mem_filter.mpr ⟨hy, hgy⟩)
      · dsimp only [CommProtocol.run]
        cases hgy : g y with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact pruneProtocol_run l As (Bs.filter (fun y => !g y)) x y hx
              (List.mem_filter.mpr ⟨hy, by simp [hgy]⟩)
        | true =>
            simp only [↓reduceIte]
            exact pruneProtocol_run r As (Bs.filter g) x y hx
              (List.mem_filter.mpr ⟨hy, hgy⟩)

/-- Leaf count of `pruneProtocol p As Bs` is at most the number of leaves `ℓ ∈ allLeafPaths p`
reached by some `(x, y) ∈ As × Bs` whenever `As ≠ []` and `Bs ≠ []`. -/
theorem pruneProtocol_leafCount_le {X Y Out : Type} :
    ∀ (p : CommProtocol X Y Out) (As : List X) (Bs : List Y),
      As ≠ [] → Bs ≠ [] →
      (pruneProtocol p As Bs).leafCount ≤
        ((allLeafPaths p).filter (fun ℓ =>
          As.any (fun x => Bs.any (fun y => decide (leafPath p x y = ℓ))))).length
  | .leaf out, As, Bs, hA, hB => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil As hA
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Bs hB
      have hdec : As.any (fun x => Bs.any (fun y => decide (leafPath (.leaf out) x y = []))) = true := by
        rw [List.any_eq_true]
        refine ⟨x, hx, List.any_eq_true.mpr ⟨y, hy, ?_⟩⟩
        simp [leafPath]
      rw [allLeafPaths, List.filter_cons, hdec]
      simp [pruneProtocol, CommProtocol.leafCount]
  | .alice f l r, As, Bs, hA, hB => by
      let AsT := As.filter f
      let AsF := As.filter (fun x => !f x)
      let P : List Bool → Bool := fun ℓ =>
        As.any (fun x => Bs.any (fun y => decide (leafPath (.alice f l r) x y = ℓ)))
      let PL : List Bool → Bool := fun ℓ =>
        AsF.any (fun x => Bs.any (fun y => decide (leafPath l x y = ℓ)))
      let PR : List Bool → Bool := fun ℓ =>
        AsT.any (fun x => Bs.any (fun y => decide (leafPath r x y = ℓ)))
      have hlen_split : ((allLeafPaths (.alice f l r)).filter P).length =
          ((allLeafPaths l).filter PL).length + ((allLeafPaths r).filter PR).length := by
        rw [allLeafPaths, List.filter_append, List.length_append, List.filter_map, List.length_map,
          List.filter_map, List.length_map]
        congr 1
        · congr 1
          refine List.filter_congr fun ℓ _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.any_eq_true, decide_eq_true_eq, P, PL, AsF]
          constructor
          · rintro ⟨x, hx, y, hy, hlp⟩
            dsimp only [leafPath] at hlp
            cases hfx : f x <;> simp [hfx] at hlp
            exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [hfx]⟩, y, hy, hlp⟩
          · rintro ⟨x, hx, y, hy, hlp⟩
            have ⟨hxA, hfx⟩ := List.mem_filter.mp hx
            have hfxf : f x = false := by cases h : f x <;> simp_all
            exact ⟨x, hxA, y, hy, by simp [leafPath, hfxf, hlp]⟩
        · congr 1
          refine List.filter_congr fun ℓ _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.any_eq_true, decide_eq_true_eq, P, PR, AsT]
          constructor
          · rintro ⟨x, hx, y, hy, hlp⟩
            dsimp only [leafPath] at hlp
            cases hfx : f x <;> simp [hfx] at hlp
            exact ⟨x, List.mem_filter.mpr ⟨hx, hfx⟩, y, hy, hlp⟩
          · rintro ⟨x, hx, y, hy, hlp⟩
            have ⟨hxA, hfx⟩ := List.mem_filter.mp hx
            exact ⟨x, hxA, y, hy, by simp [leafPath, hfx, hlp]⟩
      rw [hlen_split]
      dsimp only [pruneProtocol]
      by_cases hT : AsT.isEmpty = true
      · have hFne : AsF ≠ [] := by
          intro hFe
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil As hA
          have hfx := list_filter_nonempty_forall As f hT x hx
          have hmem : x ∈ AsF := List.mem_filter.mpr ⟨hx, by simp [hfx]⟩
          rw [hFe] at hmem
          simp at hmem
        have hT' : (As.filter f).isEmpty = true := hT
        simp only [hT', ↓reduceIte]
        exact Nat.le_trans (pruneProtocol_leafCount_le l AsF Bs hFne hB) (Nat.le_add_right _ _)
      · have hTne : AsT ≠ [] := isEmpty_eq_false_mem (Bool.eq_false_iff.mpr hT)
        have hTf : (As.filter f).isEmpty = false := Bool.eq_false_iff.mpr hT
        simp only [hTf, Bool.false_eq_true, ↓reduceIte]
        by_cases hF : AsF.isEmpty = true
        · have hF' : (As.filter (fun x => !f x)).isEmpty = true := hF
          simp only [hF', ↓reduceIte]
          exact Nat.le_trans (pruneProtocol_leafCount_le r AsT Bs hTne hB) (Nat.le_add_left _ _)
        · have hFne : AsF ≠ [] := isEmpty_eq_false_mem (Bool.eq_false_iff.mpr hF)
          have hFf : (As.filter (fun x => !f x)).isEmpty = false := Bool.eq_false_iff.mpr hF
          simp only [hFf, Bool.false_eq_true, ↓reduceIte, CommProtocol.leafCount]
          exact Nat.add_le_add (pruneProtocol_leafCount_le l AsF Bs hFne hB)
            (pruneProtocol_leafCount_le r AsT Bs hTne hB)
  | .bob g l r, As, Bs, hA, hB => by
      let BsT := Bs.filter g
      let BsF := Bs.filter (fun y => !g y)
      let P : List Bool → Bool := fun ℓ =>
        As.any (fun x => Bs.any (fun y => decide (leafPath (.bob g l r) x y = ℓ)))
      let PL : List Bool → Bool := fun ℓ =>
        As.any (fun x => BsF.any (fun y => decide (leafPath l x y = ℓ)))
      let PR : List Bool → Bool := fun ℓ =>
        As.any (fun x => BsT.any (fun y => decide (leafPath r x y = ℓ)))
      have hlen_split : ((allLeafPaths (.bob g l r)).filter P).length =
          ((allLeafPaths l).filter PL).length + ((allLeafPaths r).filter PR).length := by
        rw [allLeafPaths, List.filter_append, List.length_append, List.filter_map, List.length_map,
          List.filter_map, List.length_map]
        congr 1
        · congr 1
          refine List.filter_congr fun ℓ _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.any_eq_true, decide_eq_true_eq, P, PL, BsF]
          constructor
          · rintro ⟨x, hx, y, hy, hlp⟩
            dsimp only [leafPath] at hlp
            cases hgy : g y <;> simp [hgy] at hlp
            exact ⟨x, hx, y, List.mem_filter.mpr ⟨hy, by simp [hgy]⟩, hlp⟩
          · rintro ⟨x, hx, y, hy, hlp⟩
            have ⟨hyB, hgy⟩ := List.mem_filter.mp hy
            have hgyf : g y = false := by cases h : g y <;> simp_all
            exact ⟨x, hx, y, hyB, by simp [leafPath, hgyf, hlp]⟩
        · congr 1
          refine List.filter_congr fun ℓ _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.any_eq_true, decide_eq_true_eq, P, PR, BsT]
          constructor
          · rintro ⟨x, hx, y, hy, hlp⟩
            dsimp only [leafPath] at hlp
            cases hgy : g y <;> simp [hgy] at hlp
            exact ⟨x, hx, y, List.mem_filter.mpr ⟨hy, hgy⟩, hlp⟩
          · rintro ⟨x, hx, y, hy, hlp⟩
            have ⟨hyB, hgy⟩ := List.mem_filter.mp hy
            exact ⟨x, hx, y, hyB, by simp [leafPath, hgy, hlp]⟩
      rw [hlen_split]
      dsimp only [pruneProtocol]
      by_cases hT : BsT.isEmpty = true
      · have hFne : BsF ≠ [] := by
          intro hFe
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Bs hB
          have hgy := list_filter_nonempty_forall Bs g hT y hy
          have hmem : y ∈ BsF := List.mem_filter.mpr ⟨hy, by simp [hgy]⟩
          rw [hFe] at hmem
          simp at hmem
        have hT' : (Bs.filter g).isEmpty = true := hT
        simp only [hT', ↓reduceIte]
        exact Nat.le_trans (pruneProtocol_leafCount_le l As BsF hA hFne) (Nat.le_add_right _ _)
      · have hTne : BsT ≠ [] := isEmpty_eq_false_mem (Bool.eq_false_iff.mpr hT)
        have hTf : (Bs.filter g).isEmpty = false := Bool.eq_false_iff.mpr hT
        simp only [hTf, Bool.false_eq_true, ↓reduceIte]
        by_cases hF : BsF.isEmpty = true
        · have hF' : (Bs.filter (fun y => !g y)).isEmpty = true := hF
          simp only [hF', ↓reduceIte]
          exact Nat.le_trans (pruneProtocol_leafCount_le r As BsT hA hTne) (Nat.le_add_left _ _)
        · have hFne : BsF ≠ [] := isEmpty_eq_false_mem (Bool.eq_false_iff.mpr hF)
          have hFf : (Bs.filter (fun y => !g y)).isEmpty = false := Bool.eq_false_iff.mpr hF
          simp only [hFf, Bool.false_eq_true, ↓reduceIte, CommProtocol.leafCount]
          exact Nat.add_le_add (pruneProtocol_leafCount_le l As BsF hA hFne)
            (pruneProtocol_leafCount_le r As BsT hA hTne)

/-- Helper: Alice transmits `k` low bits of `val x`, branching into `cont (val x)`. -/
def aliceSendBits {α β Out : Type} :
    (k : Nat) → (α → Nat) → (Nat → CommProtocol α β Out) → CommProtocol α β Out
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      .alice (fun x => val x % 2 == 1)
        (aliceSendBits k (fun x => val x / 2) (fun acc => cont (2 * acc)))
        (aliceSendBits k (fun x => val x / 2) (fun acc => cont (2 * acc + 1)))

/-- Helper: Bob transmits `k` low bits of `val y`, branching into `cont (val y)`. -/
def bobSendBits {α β Out : Type} :
    (k : Nat) → (β → Nat) → (Nat → CommProtocol α β Out) → CommProtocol α β Out
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      .bob (fun y => val y % 2 == 1)
        (bobSendBits k (fun y => val y / 2) (fun acc => cont (2 * acc)))
        (bobSendBits k (fun y => val y / 2) (fun acc => cont (2 * acc + 1)))

/-- Depth bound for `aliceSendBits`. -/
theorem aliceSendBits_depth_le {α β Out : Type} :
    ∀ (k : Nat) (val : α → Nat) (cont : Nat → CommProtocol α β Out) (d : Nat),
      (∀ v, (cont v).depth ≤ d) →
      (aliceSendBits k val cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendBits] using hd 0
  | k + 1, val, cont, d, hd => by
      dsimp only [aliceSendBits, CommProtocol.depth]
      have h0 := aliceSendBits_depth_le k (fun x => val x / 2)
        (fun acc => cont (2 * acc)) d (fun _ => hd _)
      have h1 := aliceSendBits_depth_le k (fun x => val x / 2)
        (fun acc => cont (2 * acc + 1)) d (fun _ => hd _)
      omega

/-- Depth bound for `bobSendBits`. -/
theorem bobSendBits_depth_le {α β Out : Type} :
    ∀ (k : Nat) (val : β → Nat) (cont : Nat → CommProtocol α β Out) (d : Nat),
      (∀ v, (cont v).depth ≤ d) →
      (bobSendBits k val cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [bobSendBits] using hd 0
  | k + 1, val, cont, d, hd => by
      dsimp only [bobSendBits, CommProtocol.depth]
      have h0 := bobSendBits_depth_le k (fun y => val y / 2)
        (fun acc => cont (2 * acc)) d (fun _ => hd _)
      have h1 := bobSendBits_depth_le k (fun y => val y / 2)
        (fun acc => cont (2 * acc + 1)) d (fun _ => hd _)
      omega

/-- Leaf-count bound for `aliceSendBits`. -/
theorem aliceSendBits_leafCount_le {α β Out : Type} :
    ∀ (k : Nat) (val : α → Nat) (cont : Nat → CommProtocol α β Out) (L : Nat),
      (∀ v, (cont v).leafCount ≤ L) →
      (aliceSendBits k val cont).leafCount ≤ 2 ^ k * L
  | 0, _, cont, L, hL => by simpa [aliceSendBits] using hL 0
  | k + 1, val, cont, L, hL => by
      dsimp only [aliceSendBits, CommProtocol.leafCount]
      have h0 := aliceSendBits_leafCount_le k (fun x => val x / 2)
        (fun acc => cont (2 * acc)) L (fun _ => hL _)
      have h1 := aliceSendBits_leafCount_le k (fun x => val x / 2)
        (fun acc => cont (2 * acc + 1)) L (fun _ => hL _)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul]
      exact Nat.add_le_add h0 h1

/-- Leaf-count bound for `bobSendBits`. -/
theorem bobSendBits_leafCount_le {α β Out : Type} :
    ∀ (k : Nat) (val : β → Nat) (cont : Nat → CommProtocol α β Out) (L : Nat),
      (∀ v, (cont v).leafCount ≤ L) →
      (bobSendBits k val cont).leafCount ≤ 2 ^ k * L
  | 0, _, cont, L, hL => by simpa [bobSendBits] using hL 0
  | k + 1, val, cont, L, hL => by
      dsimp only [bobSendBits, CommProtocol.leafCount]
      have h0 := bobSendBits_leafCount_le k (fun y => val y / 2)
        (fun acc => cont (2 * acc)) L (fun _ => hL _)
      have h1 := bobSendBits_leafCount_le k (fun y => val y / 2)
        (fun acc => cont (2 * acc + 1)) L (fun _ => hL _)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul]
      exact Nat.add_le_add h0 h1

/-- Evaluation of `aliceSendBits` when `val x < 2 ^ k`. -/
theorem aliceSendBits_run {α β Out : Type} :
    ∀ (k : Nat) (val : α → Nat) (cont : Nat → CommProtocol α β Out)
      (x : α) (y : β), val x < 2 ^ k →
      (aliceSendBits k val cont).run x y = (cont (val x)).run x y
  | 0, val, cont, x, y, hlt => by
      have hv : val x = 0 := Nat.lt_one_iff.mp hlt
      simp [aliceSendBits, hv]
  | k + 1, val, cont, x, y, hlt => by
      dsimp only [aliceSendBits, CommProtocol.run]
      have hdiv : val x / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      by_cases hmod : val x % 2 = 1
      · have hb : (val x % 2 == 1) = true := by simp [hmod]
        simp only [hb, ↓reduceIte]
        rw [aliceSendBits_run k (fun x => val x / 2) (fun acc => cont (2 * acc + 1)) x y hdiv]
        have hrec : 2 * (val x / 2) + 1 = val x := by omega
        rw [hrec]
      · have hmod0 : val x % 2 = 0 := by omega
        have hb : (val x % 2 == 1) = false := by simp [hmod0]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_run k (fun x => val x / 2) (fun acc => cont (2 * acc)) x y hdiv]
        have hrec : 2 * (val x / 2) = val x := by omega
        rw [hrec]

/-- Evaluation of `bobSendBits` when `val y < 2 ^ k`. -/
theorem bobSendBits_run {α β Out : Type} :
    ∀ (k : Nat) (val : β → Nat) (cont : Nat → CommProtocol α β Out)
      (x : α) (y : β), val y < 2 ^ k →
      (bobSendBits k val cont).run x y = (cont (val y)).run x y
  | 0, val, cont, x, y, hlt => by
      have hv : val y = 0 := Nat.lt_one_iff.mp hlt
      simp [bobSendBits, hv]
  | k + 1, val, cont, x, y, hlt => by
      dsimp only [bobSendBits, CommProtocol.run]
      have hdiv : val y / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      by_cases hmod : val y % 2 = 1
      · have hb : (val y % 2 == 1) = true := by simp [hmod]
        simp only [hb, ↓reduceIte]
        rw [bobSendBits_run k (fun y => val y / 2) (fun acc => cont (2 * acc + 1)) x y hdiv]
        have hrec : 2 * (val y / 2) + 1 = val y := by omega
        rw [hrec]
      · have hmod0 : val y % 2 = 0 := by omega
        have hb : (val y % 2 == 1) = false := by simp [hmod0]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBits_run k (fun y => val y / 2) (fun acc => cont (2 * acc)) x y hdiv]
        have hrec : 2 * (val y / 2) = val y := by omega
        rw [hrec]

/-- Helper: Alice transmits an assignment `f x : Assignment k` bit-by-bit in `k` bits. -/
def aliceSendAssign {α β Out : Type} :
    (k : Nat) → (α → Assignment k) → (Assignment k → CommProtocol α β Out) → CommProtocol α β Out
  | 0, _, cont => cont (fun i => i.elim0)
  | k + 1, proj, cont =>
      .alice (fun x => (proj x) (Fin.last k))
        (aliceSendAssign k (fun x i => proj x i.castSucc) (fun p => cont (Fin.snoc p false)))
        (aliceSendAssign k (fun x i => proj x i.castSucc) (fun p => cont (Fin.snoc p true)))

/-- Depth bound for `aliceSendAssign`. -/
theorem aliceSendAssign_depth_le {α β Out : Type} :
    ∀ (k : Nat) (proj : α → Assignment k) (cont : Assignment k → CommProtocol α β Out) (d : Nat),
      (∀ p, (cont p).depth ≤ d) →
      (aliceSendAssign k proj cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendAssign] using hd _
  | k + 1, proj, cont, d, hd => by
      dsimp only [aliceSendAssign, CommProtocol.depth]
      have hF := aliceSendAssign_depth_le k (fun x i => proj x i.castSucc)
        (fun p => cont (Fin.snoc p false)) d (fun _ => hd _)
      have hT := aliceSendAssign_depth_le k (fun x i => proj x i.castSucc)
        (fun p => cont (Fin.snoc p true)) d (fun _ => hd _)
      omega

/-- Leaf-count bound for `aliceSendAssign`. -/
theorem aliceSendAssign_leafCount_le {α β Out : Type} :
    ∀ (k : Nat) (proj : α → Assignment k) (cont : Assignment k → CommProtocol α β Out) (L : Nat),
      (∀ p, (cont p).leafCount ≤ L) →
      (aliceSendAssign k proj cont).leafCount ≤ 2 ^ k * L
  | 0, _, cont, L, hL => by simpa [aliceSendAssign] using hL _
  | k + 1, proj, cont, L, hL => by
      dsimp only [aliceSendAssign, CommProtocol.leafCount]
      have hF := aliceSendAssign_leafCount_le k (fun x i => proj x i.castSucc)
        (fun p => cont (Fin.snoc p false)) L (fun _ => hL _)
      have hT := aliceSendAssign_leafCount_le k (fun x i => proj x i.castSucc)
        (fun p => cont (Fin.snoc p true)) L (fun _ => hL _)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul]
      exact Nat.add_le_add hF hT

/-- Evaluation of `aliceSendAssign`. -/
theorem aliceSendAssign_run {α β Out : Type} :
    ∀ (k : Nat) (proj : α → Assignment k) (cont : Assignment k → CommProtocol α β Out)
      (x : α) (y : β),
      (aliceSendAssign k proj cont).run x y = (cont (proj x)).run x y
  | 0, proj, cont, x, y => by
      dsimp only [aliceSendAssign]
      have heq : (fun i : Fin 0 => i.elim0) = proj x := funext fun i => i.elim0
      rw [heq]
  | k + 1, proj, cont, x, y => by
      dsimp only [aliceSendAssign, CommProtocol.run]
      by_cases hlast : proj x (Fin.last k) = true
      · simp only [hlast, ↓reduceIte]
        rw [aliceSendAssign_run k _ _ x y]
        congr 2; funext i
        refine Fin.lastCases (by simp [hlast]) (fun j => by simp) i
      · have hlf : proj x (Fin.last k) = false := Bool.eq_false_iff.mpr hlast
        simp only [hlf, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendAssign_run k _ _ x y]
        congr 2; funext i
        refine Fin.lastCases (by simp [hlf]) (fun j => by simp) i

/-- **Total Universal Relation `U_n` (Håstad–Wigderson 1993):** given `x, y : Assignment n`,
valid outputs are `some i` when `x i ≠ y i`, or `none` (`⊥`) iff `x = y`. -/
def UnivRel (n : Nat) (x y : Assignment n) : Option (Fin n) → Prop
  | some i => x i ≠ y i
  | none => x = y

/-- **Promise Universal Relation `U_n^{prom}`:** on inputs promised `x ≠ y`, find `i : Fin n`
with `x i ≠ y i`. -/
def SolvesUnivRelProm {n : Nat}
    (p : CommProtocol (Assignment n) (Assignment n) (Fin n)) : Prop :=
  p.SolvesRel (fun x y => x ≠ y) (fun x y i => x i ≠ y i)

/-- Every protocol solving total `UnivRel n` satisfies `2 ^ n ≤ p.leafCount`. -/
theorem univRel_leafCount_lb {n : Nat}
    (p : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)))
    (hp : ∀ x y, UnivRel n x y (p.run x y)) :
    2 ^ n ≤ p.leafCount := by
  have hinj : Function.Injective (fun x : Assignment n => leafPath p x x) := by
    intro x y hxy
    have hrect := (leafPath_rect p hxy).1
    have hrun : p.run x y = p.run x x := run_eq_of_leafPath_eq p hrect
    have hxx := hp x x
    cases hrx : p.run x x with
    | some i =>
        rw [hrx] at hxx
        exact False.elim (hxx rfl)
    | none =>
        have hrel := hp x y
        rw [hrun, hrx] at hrel
        exact hrel
  have hle_list : Fintype.card (Assignment n) ≤ (allLeafPaths p).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun x => leafPath p x x) ?_ ?_
    · intro x _
      exact List.mem_toFinset.mpr (leafPath_mem_allLeafPaths p x x)
    · intro x _ y _ h
      exact hinj h
  have hcardA : Fintype.card (Assignment n) = 2 ^ n := by simp [Assignment]
  rw [hcardA] at hle_list
  exact Nat.le_trans hle_list (Nat.le_trans (List.toFinset_card_le _) (by simp))

/-- Every protocol solving total `UnivRel n` has communication depth `n ≤ p.depth`. -/
theorem univRel_depth_lb {n : Nat}
    (p : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)))
    (hp : ∀ x y, UnivRel n x y (p.run x y)) :
    n ≤ p.depth := by
  have h := Nat.le_trans (univRel_leafCount_lb p hp) p.leafCount_le_two_pow_depth
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private def firstDiffCoord : (n : Nat) → Assignment n → Assignment n → Option (Fin n)
  | 0, _, _ => none
  | m + 1, x, y =>
      match firstDiffCoord m (fun i => x i.castSucc) (fun i => y i.castSucc) with
      | some i => some i.castSucc
      | none => if x (Fin.last m) ≠ y (Fin.last m) then some (Fin.last m) else none

private theorem firstDiffCoord_spec :
    ∀ (n : Nat) (x y : Assignment n), UnivRel n x y (firstDiffCoord n x y)
  | 0, x, y => by
      dsimp only [firstDiffCoord, UnivRel]
      funext i; exact i.elim0
  | m + 1, x, y => by
      dsimp only [firstDiffCoord]
      have ih := firstDiffCoord_spec m (fun i => x i.castSucc) (fun i => y i.castSucc)
      cases h : firstDiffCoord m (fun i => x i.castSucc) (fun i => y i.castSucc) with
      | some i =>
          rw [h] at ih
          exact ih
      | none =>
          rw [h] at ih
          by_cases hlast : x (Fin.last m) ≠ y (Fin.last m)
          · dsimp only [UnivRel]
            split_ifs
            exact hlast
          · dsimp only [UnivRel]
            split_ifs
            have hlast_eq : x (Fin.last m) = y (Fin.last m) := not_not.mp hlast
            funext i
            refine Fin.lastCases hlast_eq (fun j => congrFun ih j) i

private def encodeOptFin {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some i => i.val + 1

private def decodeOptFin (n : Nat) : Nat → Option (Fin n)
  | 0 => none
  | k + 1 => if h : k < n then some ⟨k, h⟩ else none

private theorem decodeOptFin_encode {n : Nat} (o : Option (Fin n)) :
    decodeOptFin n (encodeOptFin o) = o := by
  cases o with
  | none => rfl
  | some i => simp [encodeOptFin, decodeOptFin, i.isLt]

private theorem encodeOptFin_lt {n : Nat} (o : Option (Fin n)) :
    encodeOptFin o < n + 1 := by
  cases o with
  | none => exact Nat.succ_pos n
  | some i => exact Nat.succ_lt_succ i.isLt

/-- **Upper Bound for Total `UnivRel n`:** Alice transmits `x` (`n` bits) and Bob outputs
`firstDiffCoord n x y` in `Nat.clog 2 (n + 1)` bits, solving `UnivRel n` in depth
`≤ n + Nat.clog 2 (n + 1)`. -/
theorem univRel_upper_bound (n : Nat) :
    ∃ p : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)),
      p.depth ≤ n + Nat.clog 2 (n + 1) ∧
      p.leafCount ≤ 2 ^ (n + Nat.clog 2 (n + 1)) ∧
      ∀ x y, UnivRel n x y (p.run x y) := by
  let k := Nat.clog 2 (n + 1)
  let p : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)) :=
    aliceSendAssign n id fun x =>
      bobSendBits k (fun y => encodeOptFin (firstDiffCoord n x y)) fun code =>
        .leaf (decodeOptFin n code)
  refine ⟨p, ?_, ?_, ?_⟩
  · refine aliceSendAssign_depth_le n id _ k fun x => ?_
    exact bobSendBits_depth_le k _ _ 0 fun _ => Nat.le_refl 0
  · rw [Nat.pow_add]
    refine aliceSendAssign_leafCount_le n id _ (2 ^ k) fun x => ?_
    simpa using bobSendBits_leafCount_le k _ _ 1 fun _ => by simp [CommProtocol.leafCount]
  · intro x y
    dsimp only [p]
    rw [aliceSendAssign_run]
    have hlt : encodeOptFin (firstDiffCoord n x y) < 2 ^ k :=
      Nat.lt_of_lt_of_le (encodeOptFin_lt _) (Nat.le_pow_clog (by decide) _)
    rw [bobSendBits_run k _ _ x y hlt]
    dsimp only [CommProtocol.run]
    rw [decodeOptFin_encode]
    exact firstDiffCoord_spec n x y

/-- **Promise Universal Relation Lower Bound:** any protocol solving `UnivRelProm n` (`n ≥ 1`)
has `2 ^ (n - 1) ≤ p.leafCount` and `n - 1 ≤ p.depth`. -/
theorem univRelProm_leafCount_lb {n : Nat} (hn : 0 < n)
    (p : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (hp : SolvesUnivRelProm p) :
    2 ^ (n - 1) ≤ p.leafCount := by
  let L : Finset (List Bool) := (allLeafPaths p).toFinset
  let U : Finset (Assignment n) := (allAssignments n).toFinset
  have hfiber : ∀ ℓ ∈ L, (U.filter (fun x => leafPath p x x = ℓ)).card ≤ 2 := by
    intro ℓ _
    let S := U.filter (fun x => leafPath p x x = ℓ)
    by_cases hS : S = ∅
    · simp [S, hS]
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hx₀_lp : leafPath p x₀ x₀ = ℓ := (Finset.mem_filter.mp hx₀).2
      let i₀ : Fin n := p.run x₀ x₀
      have hinj : ∀ a ∈ (S : Set (Assignment n)), ∀ b ∈ (S : Set (Assignment n)),
          a i₀ = b i₀ → a = b := by
        intro a ha b hb heq
        by_contra hne
        have ha_lp : leafPath p a a = ℓ := (Finset.mem_filter.mp ha).2
        have hb_lp : leafPath p b b = ℓ := (Finset.mem_filter.mp hb).2
        have hab_lp : leafPath p a b = ℓ := (leafPath_eq_iff_aliceAt_bobAt p ℓ a b).mpr
          ⟨⟨a, ha_lp⟩, ⟨b, hb_lp⟩⟩
        have hrun_eq : p.run a b = i₀ :=
          run_eq_of_leafPath_eq p (hab_lp.trans hx₀_lp.symm)
        have hdiff := hp a b hne
        rw [hrun_eq] at hdiff
        exact hdiff heq
      have hcard_le : S.card ≤ Fintype.card Bool :=
        Finset.card_le_card_of_injOn (fun a => a i₀) (fun _ _ => by simp) hinj
      simpa using hcard_le
  have hU_eq : U = L.biUnion (fun ℓ => U.filter (fun x => leafPath p x x = ℓ)) := by
    ext x
    simp only [U, L, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
    constructor
    · intro hx
      exact ⟨leafPath p x x, leafPath_mem_allLeafPaths p x x, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hcard_sum : U.card ≤ L.card * 2 := by
    rw [hU_eq]
    calc
      (L.biUnion (fun ℓ => U.filter (fun x => leafPath p x x = ℓ))).card
          ≤ ∑ ℓ ∈ L, (U.filter (fun x => leafPath p x x = ℓ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ L, 2 := Finset.sum_le_sum hfiber
      _ = L.card * 2 := by simp
  have hU_card : U.card = 2 ^ n := by
    have hsub : U = Finset.univ := by
      ext x; simp [U, mem_allAssignments]
    rw [hsub, Finset.card_univ]
    simp [Assignment]
  have hL_le : L.card ≤ p.leafCount :=
    Nat.le_trans (List.toFinset_card_le _) (by simp)
  rw [hU_card] at hcard_sum
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [Nat.pow_succ]
  rw [hpow] at hcard_sum
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right hcard_sum (by decide : 0 < 2)) hL_le

/-- Promise `UnivRelProm n` (`n ≥ 1`) requires communication depth at least `n - 1`. -/
theorem univRelProm_depth_lb {n : Nat} (hn : 0 < n)
    (p : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (hp : SolvesUnivRelProm p) :
    n - 1 ≤ p.depth := by
  have h := Nat.le_trans (univRelProm_leafCount_lb hn p hp) p.leafCount_le_two_pow_depth
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Any `UnivRelProm n` protocol yields a `UnivRel n` protocol in `+2` bits (`* 4` leaves). -/
theorem univRel_reduces_to_univRelProm {n : Nat}
    (p : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (hp : SolvesUnivRelProm p) :
    ∃ p' : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)),
      p'.depth ≤ p.depth + 2 ∧ p'.leafCount ≤ 4 * p.leafCount ∧
      ∀ x y, UnivRel n x y (p'.run x y) := by
  let check : Fin n → CommProtocol (Assignment n) (Assignment n) (Option (Fin n)) :=
    fun i =>
      .alice (fun x => x i)
        (.bob (fun y => y i) (.leaf none) (.leaf (some i)))
        (.bob (fun y => y i) (.leaf (some i)) (.leaf none))
  refine ⟨bindProtocol p check, bindProtocol_depth_le p check (fun _ => Nat.le_refl 2), ?_, ?_⟩
  · rw [Nat.mul_comm 4 p.leafCount]
    exact bindProtocol_leafCount_le p check (fun _ => Nat.le_refl 4)
  · intro x y
    rw [bindProtocol_run]
    by_cases hxy : x = y
    · subst hxy
      dsimp only [check, CommProtocol.run]
      by_cases hx : x (p.run x x) = true
      · simp [hx, UnivRel]
      · have hxf : x (p.run x x) = false := Bool.eq_false_iff.mpr hx
        simp [hxf, UnivRel]
    · have hne := hp x y hxy
      dsimp only [check, CommProtocol.run]
      by_cases hx : x (p.run x y) = true <;> by_cases hy : y (p.run x y) = true
      · exact False.elim (hne (hx.trans hy.symm))
      · have hyf : y (p.run x y) = false := Bool.eq_false_iff.mpr hy
        simp [UnivRel, hx, hyf]
      · have hxf : x (p.run x y) = false := Bool.eq_false_iff.mpr hx
        simp [UnivRel, hxf, hy]
      · have hxf : x (p.run x y) = false := Bool.eq_false_iff.mpr hx
        have hyf : y (p.run x y) = false := Bool.eq_false_iff.mpr hy
        exact False.elim (hne (hxf.trans hyf.symm))

/-! ## Section 3: Unconditional `GMWW18` Lower Bound for `R_g ⋄ U_n` -/

/-- **Composed Universal Relation `R_g ⋄ U_n` (GMWW18 Definition 3.1):**
Alice receives `(X, a)` with `g a = true`; Bob receives `(Y, b)` with `g b = false`.
Valid outputs are `some (j, i)` where `X j i ≠ Y j i`, or `none` (`⊥`) iff
`∃ j, a j ≠ b j ∧ X j = Y j`. -/
def compUnivRel {m : Nat} (n : Nat) (ax by_ : (Fin m → Assignment n) × Assignment m) :
    Option (Fin m × Fin n) → Prop
  | some (j, i) => ax.1 j i ≠ by_.1 j i
  | none => ∃ j : Fin m, ax.2 j ≠ by_.2 j ∧ ax.1 j = by_.1 j

/-- Promise condition for `compUnivRel`: `g ax.2 = true ∧ g by_.2 = false`. -/
def compUnivPromise {m n : Nat} (g : Assignment m → Bool)
    (ax by_ : (Fin m → Assignment n) × Assignment m) : Prop :=
  g ax.2 = true ∧ g by_.2 = false

/-- Correctness predicate for deterministic protocols solving `R_g ⋄ U_n`. -/
def SolvesCompUnivRel {m : Nat} (g : Assignment m → Bool) (n : Nat)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n))) : Prop :=
  p.SolvesRel (compUnivPromise g) (compUnivRel n)

/-- Zero-bit reduction from `KW(blockComp g f)` to `compUnivRel g n`:
setting `a_j = f (X_j)` and `b_j = f (Y_j)` precludes rejection `none`. -/
theorem kw_blockComp_reduces_to_compUnivRel {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (g : Assignment m → Bool) (f : Assignment n → Bool)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : SolvesCompUnivRel g n p) :
    ∃ p' : CommProtocol (Assignment (m * n)) (Assignment (m * n)) (Fin (m * n)),
      p'.depth = p.depth ∧ p'.leafCount = p.leafCount ∧ SolvesKW p' (blockComp g f) := by
  let lift : Assignment (m * n) → (Fin m → Assignment n) × Assignment m :=
    fun x => (blockSlice x, fun i => f (blockSlice x i))
  let dflt : Fin (m * n) := blockCoord ⟨0, hm⟩ ⟨0, hn⟩
  let p' := (p.pullback lift lift).mapOut
    (fun o : Option (Fin m × Fin n) => o.elim dflt (fun q => blockCoord q.1 q.2))
  refine ⟨p', by simp [p'], by simp [p'], fun x y hx hy => ?_⟩
  have hyf : blockComp g f y = false := by cases h : blockComp g f y <;> simp_all
  have hrel := hp (lift x) (lift y) ⟨hx, hyf⟩
  simp only [p', CommProtocol.run_mapOut, CommProtocol.run_pullback]
  cases hrun : p.run (lift x) (lift y) with
  | none =>
      rw [hrun] at hrel
      obtain ⟨j, hne, heq⟩ := hrel
      dsimp only [lift] at hne heq
      exact False.elim (hne (congrArg f heq))
  | some q =>
      rw [hrun] at hrel
      exact hrel

/-- Zero-bit reduction from `KW(g)` to `compUnivRel g n` for `0 < n`:
repeating `a` across columns in every row (`X j _ = a j`) precludes `none`. -/
theorem kw_reduces_to_compUnivRel {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (g : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : SolvesCompUnivRel g n p) :
    minDeMorganLeafSize g ≤ p.leafCount ∧ minDeMorganDepth g ≤ p.depth := by
  let lift : Assignment m → (Fin m → Assignment n) × Assignment m :=
    fun a => (fun j _ => a j, a)
  let dflt : Fin m := ⟨0, hm⟩
  let p' : CommProtocol (Assignment m) (Assignment m) (Fin m) :=
    (p.pullback lift lift).mapOut (fun o : Option (Fin m × Fin n) => o.elim dflt Prod.fst)
  have hkw : SolvesKW p' g := by
    intro a b ha hb
    have hbf : g b = false := by cases h : g b <;> simp_all
    have hrel := hp (lift a) (lift b) ⟨ha, hbf⟩
    simp only [p', CommProtocol.run_mapOut, CommProtocol.run_pullback]
    cases hrun : p.run (lift a) (lift b) with
    | none =>
        rw [hrun] at hrel
        obtain ⟨j, hne, heq⟩ := hrel
        have hbit : (lift a).1 j ⟨0, hn⟩ = (lift b).1 j ⟨0, hn⟩ := congrFun heq ⟨0, hn⟩
        exact False.elim (hne hbit)
    | some q =>
        rw [hrun] at hrel
        exact hrel
  have hl : minDeMorganLeafSize g ≤ p'.leafCount :=
    (kw_min_leafCount_eq_deMorganLeafSize hm g).2 p' hkw
  have hd : minDeMorganDepth g ≤ p'.depth :=
    (kw_min_depth_eq_deMorganDepth hm g).2 p' hkw
  simp only [p', CommProtocol.leafCount_mapOut, CommProtocol.leafCount_pullback,
    CommProtocol.depth_mapOut, CommProtocol.depth_pullback] at hl hd
  exact ⟨hl, hd⟩

/-- Zero-bit reduction from `UnivRel n` to `compUnivRel g n` for any `NonConstant g`:
Alice supplies constant-row matrix `(fun _ => x, a₀)` and Bob supplies `(fun _ => y, b₀)`. -/
theorem univRel_reduces_to_compUnivRel {m n : Nat}
    (g : Assignment m → Bool) (hg : NonConstant g)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : SolvesCompUnivRel g n p) :
    2 ^ n ≤ p.leafCount ∧ n ≤ p.depth := by
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hg
  let p' : CommProtocol (Assignment n) (Assignment n) (Option (Fin n)) :=
    (p.pullback (fun x => (fun _ => x, a₀)) (fun y => (fun _ => y, b₀))).mapOut
      (Option.map Prod.snd)
  have hu : ∀ x y, UnivRel n x y (p'.run x y) := by
    intro x y
    have hrel := hp (fun _ => x, a₀) (fun _ => y, b₀) ⟨ha₀, hb₀⟩
    simp only [p', CommProtocol.run_mapOut, CommProtocol.run_pullback]
    cases hrun : p.run (fun _ => x, a₀) (fun _ => y, b₀) with
    | none =>
        rw [hrun] at hrel
        obtain ⟨j, _, heq⟩ := hrel
        dsimp only [Option.map, UnivRel]
        exact heq
    | some q =>
        rw [hrun] at hrel
        dsimp only [Option.map, UnivRel]
        exact hrel
  have hl := univRel_leafCount_lb p' hu
  have hd := univRel_depth_lb p' hu
  simp only [p', CommProtocol.leafCount_mapOut, CommProtocol.leafCount_pullback,
    CommProtocol.depth_mapOut, CommProtocol.depth_pullback] at hl hd
  exact ⟨hl, hd⟩

/-- Pairwise `t`-agreement property on a family of matrices `S : Finset (Fin m → Assignment n)`:
any two distinct matrices in `S` agree on at least `t` rows. -/
def AgreeingAt (t : Nat) {m n : Nat} (S : Finset (Fin m → Assignment n)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
    t ≤ (Finset.univ.filter (fun i : Fin m => X i = Y i)).card

/-- **GMWW18 Lemma 3.3 / Lemma 2.23 (`1`-Agreement Bound):**
Any `1`-agreeing family of `m × n` Boolean matrices (`m ≥ 1`) has size at most `2 ^ ((m - 1) * n)`. -/
theorem one_agreement_card_le {m n : Nat} (hm : 1 ≤ m)
    (S : Finset (Fin m → Assignment n)) (h1 : AgreeingAt 1 S) :
    S.card ≤ 2 ^ ((m - 1) * n) := by
  let e : Assignment n ≃ ZMod (2 ^ n) :=
    Fintype.equivOfCardEq (by simp [Assignment, ZMod.card])
  let φ : {X // X ∈ S} × ZMod (2 ^ n) → (Fin m → ZMod (2 ^ n)) :=
    fun ⟨⟨X, _⟩, c⟩ i => e (X i) + c
  have hinj : Function.Injective φ := by
    intro ⟨⟨X, hX⟩, c⟩ ⟨⟨Y, hY⟩, d⟩ heq
    have hc_eq : c = d := by
      by_cases hXY : X = Y
      · subst hXY
        have h0 := congrFun heq ⟨0, hm⟩
        dsimp only [φ] at h0
        exact add_left_cancel h0
      · have hfilt := h1 X hX Y hY hXY
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hfilt)
        have hXi : X i = Y i := (Finset.mem_filter.mp hi).2
        have hi_eq := congrFun heq i
        dsimp only [φ] at hi_eq
        rw [hXi] at hi_eq
        exact add_left_cancel hi_eq
    subst hc_eq
    have hXY : X = Y := by
      funext i
      have hi_eq := congrFun heq i
      dsimp only [φ] at hi_eq
      exact e.injective (add_right_cancel hi_eq)
    subst hXY
    rfl
  have hle := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] at hle
  have hpow : (2 ^ n) ^ m = 2 ^ ((m - 1) * n) * 2 ^ n := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.pow_succ, Nat.succ_sub_one, Nat.mul_comm, Nat.pow_mul]
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by decide : 0 < 2))

/-- **GMWW18 Lemma 2.24 (`t`-Agreement Bound via Finite-Field Polynomials):**
When `0 < n`, `t ≤ m`, and `m ≤ 2 ^ n`, any `t`-agreeing family of `m × n` Boolean matrices
has size at most `2 ^ ((m - t) * n)`. -/
theorem t_agreement_card_le {t m n : Nat} (hn : 0 < n) (htm : t ≤ m) (hm : m ≤ 2 ^ n)
    (S : Finset (Fin m → Assignment n)) (ht : AgreeingAt t S) :
    S.card ≤ 2 ^ ((m - t) * n) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hle : S.card ≤ Fintype.card (Fin m → Assignment n) := by
      simpa using Finset.card_le_univ S
    have hcard : Fintype.card (Fin m → Assignment n) = 2 ^ (m * n) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      simp [Assignment, ← Nat.pow_mul, Nat.mul_comm]
    rw [Nat.sub_zero]
    exact hle.trans hcard.le
  · classical
    have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 n
    let _ : Fintype F := Fintype.ofFinite F
    have hFcard : Fintype.card F = 2 ^ n :=
      Fintype.card_eq_nat_card.trans (GaloisField.card 2 n (by omega))
    let e : Assignment n ≃ F :=
      Fintype.equivOfCardEq (by simp [Assignment, hFcard])
    let idx : Fin m → F := fun i =>
      (Fintype.equivFin F).symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [hFcard]; exact hm)⟩
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ heq
      have h1 := (Fintype.equivFin F).symm.injective heq
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    let poly : (Fin t → F) → Polynomial F := fun c =>
      ∑ j : Fin t, Polynomial.C (c j) * Polynomial.X ^ (j : Nat)
    have hpoly_zero_of_roots : ∀ (c : Fin t → F) (J : Finset (Fin m)),
        t ≤ J.card → (∀ i ∈ J, (poly c).eval (idx i) = 0) → c = 0 := by
      intro c J hJ hroots
      have hp0 : poly c = 0 := by
        by_contra hne
        have hdeg : (poly c).natDegree < t := by
          have hle_sum : (poly c).natDegree ≤ t - 1 := by
            refine Nat.le_trans (Polynomial.natDegree_sum_le Finset.univ _) ?_
            simp only [Function.comp_apply, Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun j _ => ?_⟩
            calc
              (Polynomial.C (c j) * Polynomial.X ^ (j : Nat)).natDegree
                  ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ (j : Nat)).natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ 0 + (j : Nat) := by
                  rw [Polynomial.natDegree_C (c j)]
                  exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le (j : Nat)) 0
              _ ≤ t - 1 := by omega
          omega
        have hsub : J.image idx ⊆ (poly c).roots.toFinset := by
          intro z hz
          obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hroots i hiJ
        have hcard_roots : t ≤ (poly c).roots.card := by
          calc
            t ≤ J.card := hJ
            _ = (J.image idx).card := (Finset.card_image_of_injective J hidx_inj).symm
            _ ≤ (poly c).roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ (poly c).roots.card := Multiset.toFinset_card_le _
        have hcard_le := Polynomial.card_roots' (poly c)
        omega
      funext j
      have hcoeff : (poly c).coeff (j : Nat) = c j := by
        dsimp only [poly]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp
        · intro j' _ hjne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with heq
          · exact False.elim (hjne (Fin.ext (by omega)))
          · simp
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      rw [← hcoeff, hp0, Polynomial.coeff_zero]
      rfl
    let φ : {X // X ∈ S} × (Fin t → F) → (Fin m → F) :=
      fun ⟨⟨X, _⟩, c⟩ i => e (X i) + (poly c).eval (idx i)
    have hinj : Function.Injective φ := by
      intro ⟨⟨X, hX⟩, c⟩ ⟨⟨Y, hY⟩, d⟩ heq
      have hdiff_eval : ∀ i : Fin m,
          (poly (c - d)).eval (idx i) = e (Y i) - e (X i) := by
        intro i
        have hi := congrFun heq i
        dsimp only [φ] at hi
        have hsub_poly : poly (c - d) = poly c - poly d := by
          dsimp only [poly]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Pi.sub_apply, Polynomial.C_sub, sub_mul]
        rw [hsub_poly, Polynomial.eval_sub, sub_eq_sub_iff_add_eq_add]
        calc
          (poly c).eval (idx i) + e (X i) = e (X i) + (poly c).eval (idx i) := add_comm _ _
          _ = e (Y i) + (poly d).eval (idx i) := hi
          _ = e (Y i) + (poly d).eval (idx i) := rfl
      have hcd : c = d := by
        by_cases hXY : X = Y
        · subst hXY
          have hz := hpoly_zero_of_roots (c - d) Finset.univ (by simpa using htm)
            (fun i _ => by rw [hdiff_eval i, sub_self])
          exact sub_eq_zero.mp hz
        · let J := Finset.univ.filter (fun i : Fin m => X i = Y i)
          have hJ := ht X hX Y hY hXY
          have hz := hpoly_zero_of_roots (c - d) J hJ fun i hi => by
            have hXi : X i = Y i := (Finset.mem_filter.mp hi).2
            rw [hdiff_eval i, hXi, sub_self]
          exact sub_eq_zero.mp hz
      subst hcd
      have hXY : X = Y := by
        funext i
        have hi := congrFun heq i
        dsimp only [φ] at hi
        exact e.injective (add_right_cancel hi)
      subst hXY
      rfl
    have hle := Fintype.card_le_of_injective φ hinj
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
      hFcard] at hle
    have hpow : (2 ^ n) ^ m = 2 ^ ((m - t) * n) * (2 ^ n) ^ t := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      rw [Nat.mul_comm n m, Nat.mul_comm n t, ← Nat.add_mul, Nat.sub_add_cancel htm]
    rw [hpow] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))

private def listsLe (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | k + 1 => [[]] ++ (List.finRange m).flatMap (fun x => (listsLe m k).map (x :: ·))

private theorem mem_listsLe_of_length_le {m : Nat} :
    ∀ {k : Nat} (xs : List (Fin m)), xs.length ≤ k → xs ∈ listsLe m k
  | 0, [], _ => by simp [listsLe]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by simp [listsLe]
  | k + 1, x :: xs, h => by
      dsimp only [listsLe]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_map.mpr ?_⟩
      exact ⟨xs, mem_listsLe_of_length_le xs (by simpa using h), rfl⟩

private theorem length_le_of_mem_listsLe {m : Nat} :
    ∀ {k : Nat} {xs : List (Fin m)}, xs ∈ listsLe m k → xs.length ≤ k
  | 0, xs, h => by
      simp only [listsLe, List.mem_singleton] at h
      subst h; exact Nat.le_refl 0
  | k + 1, xs, h => by
      dsimp only [listsLe] at h
      rcases List.mem_append.mp h with h0 | h1
      · simp only [List.mem_singleton] at h0
        subst h0; exact Nat.zero_le _
      · rcases List.mem_flatMap.mp h1 with ⟨x, _, hx⟩
        rcases List.mem_map.mp hx with ⟨ys, hys, rfl⟩
        have ih := length_le_of_mem_listsLe hys
        simpa using Nat.succ_le_succ ih

private def sendCoords {m : Nat} (hm : 0 < m) :
    (r : Nat) → (Assignment m → List (Fin m)) →
    (List (Fin m × Bool × Bool) → CommProtocol (Assignment m) (Assignment m) (Fin m)) →
    CommProtocol (Assignment m) (Assignment m) (Fin m)
  | 0, _, cont => cont []
  | r + 1, coords, cont =>
      aliceSendBits (Nat.clog 2 m) (fun a => ((coords a).headD ⟨0, hm⟩).val) fun jval =>
        let j : Fin m := if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩
        .alice (fun a => a j)
          (.bob (fun b => b j)
            (sendCoords hm r (fun a => (coords a).tail)
              (fun acc => cont ((j, false, false) :: acc)))
            (sendCoords hm r (fun a => (coords a).tail)
              (fun acc => cont ((j, false, true) :: acc))))
          (.bob (fun b => b j)
            (sendCoords hm r (fun a => (coords a).tail)
              (fun acc => cont ((j, true, false) :: acc)))
            (sendCoords hm r (fun a => (coords a).tail)
              (fun acc => cont ((j, true, true) :: acc))))

private theorem sendCoords_leafCount_le {m : Nat} (hm : 0 < m) :
    ∀ (r : Nat) (coords : Assignment m → List (Fin m))
      (cont : List (Fin m × Bool × Bool) → CommProtocol (Assignment m) (Assignment m) (Fin m)),
      (∀ acc, (cont acc).leafCount = 1) →
      (sendCoords hm r coords cont).leafCount ≤ 2 ^ (r * (Nat.clog 2 m + 2))
  | 0, _, cont, h1 => by simpa [sendCoords] using (h1 []).le
  | r + 1, coords, cont, h1 => by
      dsimp only [sendCoords]
      have hstep : ∀ jval : Nat,
          let j : Fin m := if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩
          (CommProtocol.alice (fun a => a j)
            (.bob (fun b => b j)
              (sendCoords hm r (fun a => (coords a).tail)
                (fun acc => cont ((j, false, false) :: acc)))
              (sendCoords hm r (fun a => (coords a).tail)
                (fun acc => cont ((j, false, true) :: acc))))
            (.bob (fun b => b j)
              (sendCoords hm r (fun a => (coords a).tail)
                (fun acc => cont ((j, true, false) :: acc)))
              (sendCoords hm r (fun a => (coords a).tail)
                (fun acc => cont ((j, true, true) :: acc))))).leafCount ≤
            4 * 2 ^ (r * (Nat.clog 2 m + 2)) := by
        intro jval
        dsimp only [CommProtocol.leafCount]
        have ha := sendCoords_leafCount_le hm r (fun a => (coords a).tail)
          (fun acc => cont ((if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩, false, false) :: acc))
          (fun acc => h1 _)
        have hb := sendCoords_leafCount_le hm r (fun a => (coords a).tail)
          (fun acc => cont ((if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩, false, true) :: acc))
          (fun acc => h1 _)
        have hc := sendCoords_leafCount_le hm r (fun a => (coords a).tail)
          (fun acc => cont ((if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩, true, false) :: acc))
          (fun acc => h1 _)
        have hd := sendCoords_leafCount_le hm r (fun a => (coords a).tail)
          (fun acc => cont ((if hj : jval < m then ⟨jval, hj⟩ else ⟨0, hm⟩, true, true) :: acc))
          (fun acc => h1 _)
        omega
      have hbits := aliceSendBits_leafCount_le (Nat.clog 2 m)
        (fun a => ((coords a).headD ⟨0, hm⟩).val) _ (4 * 2 ^ (r * (Nat.clog 2 m + 2))) hstep
      have hpow : 2 ^ Nat.clog 2 m * (4 * 2 ^ (r * (Nat.clog 2 m + 2))) =
          2 ^ ((r + 1) * (Nat.clog 2 m + 2)) := by
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h4, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.pow_add]
        ac_rfl
      exact hbits.trans hpow.le

private theorem sendCoords_run_inv {m : Nat} (hm : 0 < m) :
    ∀ (r : Nat) (coords : Assignment m → List (Fin m))
      (cont : List (Fin m × Bool × Bool) → CommProtocol (Assignment m) (Assignment m) (Fin m))
      (a b : Assignment m) (pHasDiff : Bool),
      (coords a).length ≤ r →
      (pHasDiff = true ∨ ∃ j ∈ coords a, a j ≠ b j) →
      (∀ acc, (∀ e ∈ acc, e.2.1 = a e.1 ∧ e.2.2 = b e.1) →
        (pHasDiff = true ∨ ∃ e ∈ acc, e.2.1 ≠ e.2.2) →
        a ((cont acc).run a b) ≠ b ((cont acc).run a b)) →
      a ((sendCoords hm r coords cont).run a b) ≠ b ((sendCoords hm r coords cont).run a b)
  | 0, coords, cont, a, b, pHasDiff, hlen, hor, hcont => by
      have hc0 : coords a = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      rw [hc0] at hor
      rcases hor with hp | ⟨j, hj, _⟩
      · exact hcont [] (fun _ h => by simp at h) (Or.inl hp)
      · simp at hj
  | r + 1, coords, cont, a, b, pHasDiff, hlen, hor, hcont => by
      dsimp only [sendCoords]
      have hlt : ((coords a).headD ⟨0, hm⟩).val < 2 ^ Nat.clog 2 m :=
        Nat.lt_of_lt_of_le ((coords a).headD ⟨0, hm⟩).isLt (Nat.le_pow_clog (by decide) _)
      rw [aliceSendBits_run (Nat.clog 2 m) _ _ a b hlt]
      have hj0_lt : ((coords a).headD ⟨0, hm⟩).val < m := ((coords a).headD ⟨0, hm⟩).isLt
      simp only [hj0_lt, ↓reduceDIte]
      set j0 : Fin m := ⟨((coords a).headD ⟨0, hm⟩).val, hj0_lt⟩
      have hj0_eq : j0 = (coords a).headD ⟨0, hm⟩ := by ext; rfl
      have htail_len : (coords a).tail.length ≤ r := by
        cases h : coords a <;> simp_all [Nat.le_of_lt_succ]
      have hstep : ∀ (va vb : Bool), a j0 = va → b j0 = vb →
          a ((sendCoords hm r (fun a' => (coords a').tail)
              (fun acc => cont ((j0, va, vb) :: acc))).run a b) ≠
            b ((sendCoords hm r (fun a' => (coords a').tail)
              (fun acc => cont ((j0, va, vb) :: acc))).run a b) := by
        intro va vb hva hvb
        let pNext : Bool := pHasDiff || (va != vb)
        have hor' : pNext = true ∨ ∃ j ∈ (coords a).tail, a j ≠ b j := by
          rcases hor with hp | ⟨j, hj, hne⟩
          · left; simp [pNext, hp]
          · cases hc : coords a with
            | nil => rw [hc] at hj; simp at hj
            | cons hd tl =>
                rw [hc] at hj
                rcases List.mem_cons.mp hj with rfl | hjtl
                · have hdj : j = j0 := by rw [hj0_eq, hc]; rfl
                  subst hdj
                  left
                  have hne_v : va ≠ vb := by rw [← hva, ← hvb]; exact hne
                  simp [pNext, hne_v]
                · right; exact ⟨j, hjtl, by simpa [hc] using hne⟩
        refine sendCoords_run_inv hm r (fun a' => (coords a').tail)
          (fun acc => cont ((j0, va, vb) :: acc)) a b pNext htail_len hor' ?_
        intro acc hacc hor_acc
        apply hcont ((j0, va, vb) :: acc)
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hva.symm, hvb.symm⟩
          · exact hacc e he'
        · rcases hor_acc with hpN | ⟨e, he, hne⟩
          · dsimp only [pNext] at hpN
            rcases Bool.or_eq_true_iff.mp hpN with hp | hvb'
            · exact Or.inl hp
            · right
              exact ⟨(j0, va, vb), List.mem_cons_self, by simpa using hvb'⟩
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hne⟩
      by_cases ha0 : a j0 = true <;> by_cases hb0 : b j0 = true
      · simp only [CommProtocol.run, ha0, hb0, ↓reduceIte]
        exact hstep true true ha0 hb0
      · have hb0f : b j0 = false := Bool.eq_false_iff.mpr hb0
        simp only [CommProtocol.run, ha0, hb0f, Bool.false_eq_true, ↓reduceIte]
        exact hstep true false ha0 hb0f
      · have ha0f : a j0 = false := Bool.eq_false_iff.mpr ha0
        simp only [CommProtocol.run, ha0f, hb0, Bool.false_eq_true, ↓reduceIte]
        exact hstep false true ha0f hb0
      · have ha0f : a j0 = false := Bool.eq_false_iff.mpr ha0
        have hb0f : b j0 = false := Bool.eq_false_iff.mpr hb0
        simp only [CommProtocol.run, ha0f, hb0f, Bool.false_eq_true, ↓reduceIte]
        exact hstep false false ha0f hb0f

/-- **GMWW18 Theorem 1.6 (Main Leaf-Count Lower Bound for `R_g ⋄ U_n`):**
For every `m ≥ 1`, `n ≥ 1`, non-constant `g : Assignment m → Bool`, and protocol `p`
solving `compUnivRel g n` (`R_g ⋄ U_n`),
`minDeMorganLeafSize g * 2 ^ n ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6))`. -/
theorem gmww_leafCount_lower_bound {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (g : Assignment m → Bool) (hg : NonConstant g)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : SolvesCompUnivRel g n p) :
    minDeMorganLeafSize g * 2 ^ n ≤
      p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) := by
  -- Boundary case 1: `p` already has at least `2 ^ (2 * m + n)` leaves
  by_cases hbig : 2 ^ (2 * m + n) ≤ p.leafCount
  · have hdepth : minDeMorganDepth g ≤ 2 * m :=
      minDeMorganDepth_le_depth g (canonicalDeMorganFormula_eval g) |>.trans
        (canonicalDeMorganFormula_depth_le g)
    have hleaf_ub : minDeMorganLeafSize g ≤ 2 ^ (2 * m) :=
      Nat.le_trans (minDeMorganLeafSize_le_two_pow_depth g)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hdepth)
    calc
      minDeMorganLeafSize g * 2 ^ n ≤ 2 ^ (2 * m) * 2 ^ n := Nat.mul_le_mul_right _ hleaf_ub
      _ = 2 ^ (2 * m + n) := (Nat.pow_add 2 (2 * m) n).symm
      _ ≤ p.leafCount := hbig
      _ ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  -- Boundary case 2: `n < 5`, `m < 3`, or `2 ^ n < m` (direct 0-bit reductions suffice)
  have hlt_big : p.leafCount < 2 ^ (2 * m + n) := Nat.lt_of_not_ge hbig
  by_cases hsmall : n < 5 ∨ m < 3 ∨ 2 ^ n < m
  · have hkw := (kw_reduces_to_compUnivRel hm hn g p hp).1
    have hu := (univRel_reduces_to_compUnivRel g hg p hp).1
    rcases hsmall with hn5 | hm3 | hmn
    · have h2n : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hexp : 4 ≤ (3 * (m / n) + 3) * (Nat.clog 2 m + 6) := by
        have : 3 ≤ 3 * (m / n) + 3 := by omega
        have : 6 ≤ Nat.clog 2 m + 6 := by omega
        nlinarith
      calc
        minDeMorganLeafSize g * 2 ^ n ≤ p.leafCount * 2 ^ 4 := Nat.mul_le_mul hkw h2n
        _ ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
    · have hdepth : minDeMorganDepth g ≤ 2 * m :=
        minDeMorganDepth_le_depth g (canonicalDeMorganFormula_eval g) |>.trans
          (canonicalDeMorganFormula_depth_le g)
      have hleaf_ub : minDeMorganLeafSize g ≤ 2 ^ 4 :=
        Nat.le_trans (minDeMorganLeafSize_le_two_pow_depth g)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hexp : 4 ≤ (3 * (m / n) + 3) * (Nat.clog 2 m + 6) := by
        have : 3 ≤ 3 * (m / n) + 3 := by omega
        have : 6 ≤ Nat.clog 2 m + 6 := by omega
        nlinarith
      calc
        minDeMorganLeafSize g * 2 ^ n ≤ 2 ^ 4 * p.leafCount := Nat.mul_le_mul hleaf_ub hu
        _ = p.leafCount * 2 ^ 4 := Nat.mul_comm _ _
        _ ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
    · have hn_lt : n ≤ Nat.clog 2 m := by
        by_contra hge
        have h1 : Nat.clog 2 m + 1 ≤ n := by omega
        have h2 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
        have h3 : 2 ^ Nat.clog 2 m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hexp : n ≤ (3 * (m / n) + 3) * (Nat.clog 2 m + 6) := by
        have h3 : 3 ≤ 3 * (m / n) + 3 := by omega
        have h6 : Nat.clog 2 m ≤ Nat.clog 2 m + 6 := by omega
        nlinarith
      calc
        minDeMorganLeafSize g * 2 ^ n ≤ p.leafCount * 2 ^ n := Nat.mul_le_mul_right _ hkw
        _ ≤ p.leafCount * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  -- Main GMWW18 regime: `5 ≤ n`, `3 ≤ m`, `m ≤ 2 ^ n`, `p.leafCount < 2 ^ (2 * m + n)`
  have hn5 : 5 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  have hm_pow : m ≤ 2 ^ n := by omega
  let t : Nat := (3 * m) / n + 2
  have ht_pos : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  have ht_le_m : t ≤ m := by
    have hdiv : (3 * m) / n ≤ (3 * m) / 5 := Nat.div_le_div_left hn5 (by decide)
    have h3m5 : (3 * m) / 5 + 2 ≤ m := by omega
    dsimp only [t]
    omega
  have ht_mul_n : 3 * m + n + 1 ≤ t * n := by
    have hmod := Nat.div_add_mod (3 * m) n
    have hrem : (3 * m) % n < n := Nat.mod_lt _ hn
    dsimp only [t]
    rw [Nat.add_mul]
    nlinarith
  have ht_le_bound : t - 1 ≤ 3 * (m / n) + 3 := by
    have h3 : (3 * m) / n ≤ 3 * (m / n) + 2 := by
      have hmod := Nat.div_add_mod m n
      have hrem : m % n < n := Nat.mod_lt _ hn
      have hsub : 3 * m < (3 * (m / n) + 3) * n := by nlinarith
      have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub)
      omega
    omega
  -- Decidable Boolean wrappers over finite `allAssignments m`
  let As : List (Assignment m) := (allAssignments m).filter (fun a => g a)
  let Bs : List (Assignment m) := (allAssignments m).filter (fun b => !g b)
  have hAs_ne : As ≠ [] := by
    obtain ⟨a₀, _, ha₀, _⟩ := hg
    intro he
    have hmem : a₀ ∈ As := List.mem_filter.mpr ⟨mem_allAssignments a₀, ha₀⟩
    rw [he] at hmem
    simp at hmem
  have hBs_ne : Bs ≠ [] := by
    obtain ⟨_, b₀, _, hb₀⟩ := hg
    intro he
    have hmem : b₀ ∈ Bs := List.mem_filter.mpr ⟨mem_allAssignments b₀, by simp [hb₀]⟩
    rw [he] at hmem
    simp at hmem
  let allMats : Finset (Fin m → Assignment n) := Finset.univ
  let allLeaves : Finset (List Bool) := (allLeafPaths p).toFinset
  let allAs : Finset (Assignment m) := (allAssignments m).toFinset
  have h_double_count :
      ∃ (goodMats : Finset (Fin m → Assignment n)) (pairs : Finset (List Bool × (Fin m → Assignment n))),
        2 ^ (m * n - 1) ≤ goodMats.card ∧
        pairs.card ≤ p.leafCount * 2 ^ ((m - 1) * n) ∧
        (∀ X ∈ goodMats, minDeMorganLeafSize g ≤
          (pairs.filter (fun q => q.2 = X)).card * 2 ^ ((t - 1) * (Nat.clog 2 m + 2))) := by
    classical
    let supportsLeaf (ℓ : List Bool) (X : Fin m → Assignment n) : Prop :=
      ∃ a ∈ As, ∃ b ∈ Bs, leafPath p (X, a) (X, b) = ℓ
    let badPair (ℓ : List Bool) (a : Assignment m) (X : Fin m → Assignment n) : Prop :=
      g a = true ∧ AliceAt p ℓ (X, a) ∧
      ∀ J : Finset (Fin m), J.card < t →
        ∃ b : Assignment m, g b = false ∧ BobAt p ℓ (X, b) ∧ ∀ j ∈ J, a j = b j
    let badMats : Finset (Fin m → Assignment n) :=
      allMats.filter (fun X => ∃ ℓ ∈ allLeaves, ∃ a ∈ allAs, badPair ℓ a X)
    let goodMats : Finset (Fin m → Assignment n) := allMats \ badMats
    have hbad_agree : ∀ ℓ ∈ allLeaves, ∀ a ∈ allAs,
        AgreeingAt t (allMats.filter (fun X => badPair ℓ a X)) := by
      intro ℓ _ a _ X hX X' hX' _
      have hbadX := (Finset.mem_filter.mp hX).2
      have hbadX' := (Finset.mem_filter.mp hX').2
      by_contra hlt
      let J := Finset.univ.filter (fun j : Fin m => X j = X' j)
      have hJlt : J.card < t := Nat.lt_of_not_ge hlt
      obtain ⟨b, hgb, hbob, hagree⟩ := hbadX.2.2 J hJlt
      have halice : AliceAt p ℓ (X', a) := hbadX'.2.1
      have hlp : leafPath p (X', a) (X, b) = ℓ :=
        (leafPath_eq_iff_aliceAt_bobAt p ℓ (X', a) (X, b)).mpr ⟨halice, hbob⟩
      -- Also leaf `ℓ` outputs `none` since `((X, a), (X, b))` reaches `ℓ`!
      have hlp_same : leafPath p (X, a) (X, b) = ℓ :=
        (leafPath_eq_iff_aliceAt_bobAt p ℓ (X, a) (X, b)).mpr ⟨hbadX.2.1, hbob⟩
      have hrun_none : p.run (X, a) (X, b) = none := by
        have hrel := hp (X, a) (X, b) ⟨hbadX.1, hgb⟩
        cases hr : p.run (X, a) (X, b) with
        | none => rfl
        | some q =>
            rw [hr] at hrel
            exact False.elim (hrel rfl)
      have hrun' : p.run (X', a) (X, b) = none :=
        (run_eq_of_leafPath_eq p (hlp.trans hlp_same.symm)).trans hrun_none
      have hrel' := hp (X', a) (X, b) ⟨hbadX'.1, hgb⟩
      rw [hrun'] at hrel'
      obtain ⟨j, hne, heq⟩ := hrel'
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩
      exact hne (hagree j hjJ)
    have hbad_bucket : ∀ ℓ ∈ allLeaves, ∀ a ∈ allAs,
        (allMats.filter (fun X => badPair ℓ a X)).card ≤ 2 ^ ((m - t) * n) := by
      intro ℓ hℓ a ha
      exact t_agreement_card_le hn ht_le_m hm_pow _ (hbad_agree ℓ hℓ a ha)
    have hbad_sub : badMats ⊆
        (allLeaves ×ˢ allAs).biUnion (fun q => allMats.filter (fun X => badPair q.1 q.2 X)) := by
      intro X hX
      obtain ⟨_, ℓ, hℓ, a, ha, hbad⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_biUnion.mpr ⟨(ℓ, a), Finset.mem_product.mpr ⟨hℓ, ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ X, hbad⟩⟩
    have hbad_card : badMats.card ≤ 2 ^ (m * n - 1) := by
      have h1 : badMats.card ≤ (allLeaves ×ˢ allAs).card * 2 ^ ((m - t) * n) := by
        calc
          badMats.card
              ≤ ((allLeaves ×ˢ allAs).biUnion
                  (fun q => allMats.filter (fun X => badPair q.1 q.2 X))).card :=
                Finset.card_le_card hbad_sub
          _ ≤ ∑ q ∈ allLeaves ×ˢ allAs,
                (allMats.filter (fun X => badPair q.1 q.2 X)).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ allLeaves ×ˢ allAs, 2 ^ ((m - t) * n) :=
              Finset.sum_le_sum (fun q hq => by
                have ⟨h1, h2⟩ := Finset.mem_product.mp hq
                exact hbad_bucket q.1 h1 q.2 h2)
          _ = (allLeaves ×ˢ allAs).card * 2 ^ ((m - t) * n) := by simp
      have hleaves_card : allLeaves.card ≤ p.leafCount :=
        Nat.le_trans (List.toFinset_card_le _) (by simp)
      have hAs_card : allAs.card = 2 ^ m := by
        have hsub : allAs = Finset.univ := by ext a; simp [allAs, mem_allAssignments]
        rw [hsub, Finset.card_univ]; simp [Assignment]
      have hpair_card : (allLeaves ×ˢ allAs).card ≤ 2 ^ (3 * m + n) := by
        rw [Finset.card_product, hAs_card]
        have hmul := Nat.mul_le_mul_right (2 ^ m) (Nat.le_trans hleaves_card hlt_big.le)
        rw [← Nat.pow_add] at hmul
        have heq : 2 * m + n + m = 3 * m + n := by omega
        rwa [heq] at hmul
      have hexp : 3 * m + n + (m - t) * n ≤ m * n - 1 := by
        have : (m - t) * n = m * n - t * n := Nat.sub_mul m t n
        rw [this]
        have : t * n ≤ m * n := Nat.mul_le_mul_right n ht_le_m
        omega
      calc
        badMats.card ≤ 2 ^ (3 * m + n) * 2 ^ ((m - t) * n) :=
            Nat.le_trans h1 (Nat.mul_le_mul_right _ hpair_card)
        _ = 2 ^ (3 * m + n + (m - t) * n) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (m * n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have hgood_card : 2 ^ (m * n - 1) ≤ goodMats.card := by
      have hall_card : allMats.card = 2 ^ (m * n) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp [Assignment, ← Nat.pow_mul, Nat.mul_comm]
      have hsub : badMats ⊆ allMats := Finset.filter_subset _ _
      have hdiff : goodMats.card = allMats.card - badMats.card :=
        Finset.card_sdiff_of_subset hsub
      have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
      have hpow2 : 2 ^ (m * n) = 2 ^ (m * n - 1) + 2 ^ (m * n - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m * n ≠ 0)
        rw [hk, Nat.succ_sub_one, Nat.pow_succ, Nat.mul_two]
      omega
    let pairs : Finset (List Bool × (Fin m → Assignment n)) :=
      (allLeaves ×ˢ allMats).filter (fun q => supportsLeaf q.1 q.2)
    have hpairs_agree : ∀ ℓ ∈ allLeaves,
        AgreeingAt 1 (allMats.filter (fun X => supportsLeaf ℓ X)) := by
      intro ℓ _ X hX X' hX' _
      obtain ⟨_, a, ha, b, hb, hlp⟩ := Finset.mem_filter.mp hX
      obtain ⟨_, a', ha', b', hb', hlp'⟩ := Finset.mem_filter.mp hX'
      have hga : g a = true := (List.mem_filter.mp ha).2
      have hgb' : g b' = false := by
        have h := (List.mem_filter.mp hb').2
        cases hg : g b' <;> simp_all
      have hal : AliceAt p ℓ (X, a) := (leafPath_eq_iff_aliceAt_bobAt p ℓ (X, a) (X, b)).mp hlp |>.1
      have hbob : BobAt p ℓ (X', b') :=
        (leafPath_eq_iff_aliceAt_bobAt p ℓ (X', a') (X', b')).mp hlp' |>.2
      have hlp_cross : leafPath p (X, a) (X', b') = ℓ :=
        (leafPath_eq_iff_aliceAt_bobAt p ℓ (X, a) (X', b')).mpr ⟨hal, hbob⟩
      have hrun_none : p.run (X, a) (X, b) = none := by
        have hgb : g b = false := by
          have h := (List.mem_filter.mp hb).2
          cases hg : g b <;> simp_all
        have hrel := hp (X, a) (X, b) ⟨hga, hgb⟩
        cases hr : p.run (X, a) (X, b) with
        | none => rfl
        | some q => rw [hr] at hrel; exact False.elim (hrel rfl)
      have hrun_cross : p.run (X, a) (X', b') = none :=
        (run_eq_of_leafPath_eq p (hlp_cross.trans hlp.symm)).trans hrun_none
      have hrel_cross := hp (X, a) (X', b') ⟨hga, hgb'⟩
      rw [hrun_cross] at hrel_cross
      obtain ⟨j, _, heq⟩ := hrel_cross
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩⟩
    have hpairs_card : pairs.card ≤ p.leafCount * 2 ^ ((m - 1) * n) := by
      have hsub : pairs ⊆
          allLeaves.biUnion (fun ℓ => (allMats.filter (fun X => supportsLeaf ℓ X)).map
            ⟨fun X => (ℓ, X), fun _ _ h => congrArg Prod.snd h⟩) := by
        intro ⟨ℓ, X⟩ hq
        have ⟨hmem, hsup⟩ := Finset.mem_filter.mp hq
        have ⟨hℓ, hX⟩ := Finset.mem_product.mp hmem
        refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_map.mpr ?_⟩
        exact ⟨X, Finset.mem_filter.mpr ⟨hX, hsup⟩, rfl⟩
      have h1 : pairs.card ≤ ∑ ℓ ∈ allLeaves, (allMats.filter (fun X => supportsLeaf ℓ X)).card := by
        calc
          pairs.card ≤ (allLeaves.biUnion _).card := Finset.card_le_card hsub
          _ ≤ ∑ ℓ ∈ allLeaves, ((allMats.filter (fun X => supportsLeaf ℓ X)).map _).card :=
              Finset.card_biUnion_le
          _ = ∑ ℓ ∈ allLeaves, (allMats.filter (fun X => supportsLeaf ℓ X)).card := by
              refine Finset.sum_congr rfl (fun _ _ => Finset.card_map _)
      have h2 : ∑ ℓ ∈ allLeaves, (allMats.filter (fun X => supportsLeaf ℓ X)).card ≤
          allLeaves.card * 2 ^ ((m - 1) * n) := by
        calc
          ∑ ℓ ∈ allLeaves, (allMats.filter (fun X => supportsLeaf ℓ X)).card
              ≤ ∑ _ℓ ∈ allLeaves, 2 ^ ((m - 1) * n) :=
                Finset.sum_le_sum (fun ℓ hℓ => one_agreement_card_le hm _ (hpairs_agree ℓ hℓ))
          _ = allLeaves.card * 2 ^ ((m - 1) * n) := by simp
      have hleaves_card : allLeaves.card ≤ p.leafCount :=
        Nat.le_trans (List.toFinset_card_le _) (by simp)
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_right _ hleaves_card)
    refine ⟨goodMats, pairs, hgood_card, hpairs_card, fun X hX => ?_⟩
    have hnot_bad : ¬ ∃ ℓ ∈ allLeaves, ∃ a ∈ allAs, badPair ℓ a X := by
      intro hex
      have hmem : X ∈ badMats := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hex⟩
      exact (Finset.mem_sdiff.mp hX).2 hmem
    let pX := pruneProtocol ((leafTraceProtocol p).pullback (fun a => (X, a)) (fun b => (X, b)))
      As Bs
    let coordsFor (ℓ : List Bool) (a : Assignment m) : List (Fin m) :=
      ((listsLe m (t - 1)).find? (fun L =>
        Bs.all (fun b => !(decide (BobAt p ℓ (X, b))) || L.any (fun j => a j != b j)))).getD []
    let finishLeaf (acc : List (Fin m × Bool × Bool)) :
        CommProtocol (Assignment m) (Assignment m) (Fin m) :=
      match acc.find? (fun e => e.2.1 != e.2.2) with
      | some e => .leaf e.1
      | none => .leaf ⟨0, hm⟩
    let proto := bindProtocol pX (fun ℓ => sendCoords hm (t - 1) (coordsFor ℓ) finishLeaf)
    have hkw : SolvesKW proto g := by
      intro a b ha hb
      have hbf : g b = false := by cases h : g b <;> simp_all
      have haAs : a ∈ As := List.mem_filter.mpr ⟨mem_allAssignments a, ha⟩
      have hbBs : b ∈ Bs := List.mem_filter.mpr ⟨mem_allAssignments b, by simp [hbf]⟩
      dsimp only [proto]
      rw [bindProtocol_run]
      have hpX_run : pX.run a b = leafPath p (X, a) (X, b) := by
        dsimp only [pX]
        rw [pruneProtocol_run _ As Bs a b haAs hbBs, CommProtocol.run_pullback,
          leafTraceProtocol_run]
      rw [hpX_run]
      let ℓ := leafPath p (X, a) (X, b)
      have hℓ_mem : ℓ ∈ allLeaves := List.mem_toFinset.mpr (leafPath_mem_allLeafPaths p _ _)
      have ha_mem : a ∈ allAs := List.mem_toFinset.mpr (mem_allAssignments a)
      have hgood_a : ∃ J : Finset (Fin m), J.card < t ∧
          ∀ b' : Assignment m, g b' = false → BobAt p ℓ (X, b') → ∃ j ∈ J, a j ≠ b' j := by
        by_contra hno
        apply hnot_bad
        refine ⟨ℓ, hℓ_mem, a, ha_mem, ha, (leafPath_eq_iff_aliceAt_bobAt p ℓ (X, a) (X, b)).mp rfl |>.1, ?_⟩
        intro J hJt
        by_contra hnone
        apply hno
        refine ⟨J, hJt, fun b' hb' hbob => ?_⟩
        by_contra hneg
        exact hnone ⟨b', hb', hbob, fun j hj => not_not.mp (fun hne => hneg ⟨j, hj, hne⟩)⟩
      obtain ⟨J, hJt, hJsep⟩ := hgood_a
      let L₀ := J.toList
      have hL₀_len : L₀.length ≤ t - 1 := by
        rw [Finset.length_toList]; omega
      have hL₀_mem : L₀ ∈ listsLe m (t - 1) := mem_listsLe_of_length_le L₀ hL₀_len
      have hL₀_pred : Bs.all (fun b' =>
          !(decide (BobAt p ℓ (X, b'))) || L₀.any (fun j => a j != b' j)) = true := by
        rw [List.all_eq_true]
        intro b' hb'
        by_cases hbob : BobAt p ℓ (X, b')
        · have hgb' : g b' = false := by
            have h := (List.mem_filter.mp hb').2
            cases hg : g b' <;> simp_all
          obtain ⟨j, hjJ, hne⟩ := hJsep b' hgb' hbob
          have hjL : j ∈ L₀ := Finset.mem_toList.mpr hjJ
          have hany : L₀.any (fun j => a j != b' j) = true :=
            List.any_eq_true.mpr ⟨j, hjL, by simp [hne]⟩
          simp [hany]
        · simp [hbob]
      have hfind_ex : ∃ L,
          (listsLe m (t - 1)).find? (fun L =>
            Bs.all (fun b' => !(decide (BobAt p ℓ (X, b'))) || L.any (fun j => a j != b' j))) =
            some L := by
        cases hf : (listsLe m (t - 1)).find? (fun L =>
            Bs.all (fun b' => !(decide (BobAt p ℓ (X, b'))) || L.any (fun j => a j != b' j))) with
        | some L => exact ⟨L, rfl⟩
        | none =>
            have hfalse := List.find?_eq_none.mp hf L₀ hL₀_mem
            rw [hL₀_pred] at hfalse
            exact False.elim (hfalse rfl)
      obtain ⟨L, hfind⟩ := hfind_ex
      have hL_eq : coordsFor ℓ a = L := by dsimp only [coordsFor]; rw [hfind]; rfl
      have hL_mem : L ∈ listsLe m (t - 1) := List.mem_of_find?_eq_some hfind
      have hL_len : L.length ≤ t - 1 := length_le_of_mem_listsLe hL_mem
      have hL_pred : Bs.all (fun b' =>
          !(decide (BobAt p ℓ (X, b'))) || L.any (fun j => a j != b' j)) = true :=
        List.find?_some (p := fun L : List (Fin m) =>
          Bs.all (fun b' => !(decide (BobAt p ℓ (X, b'))) || L.any (fun j => a j != b' j))) hfind
      have hbob_b : BobAt p ℓ (X, b) :=
        (leafPath_eq_iff_aliceAt_bobAt p ℓ (X, a) (X, b)).mp rfl |>.2
      have hpred_b := (List.all_eq_true.mp hL_pred) b hbBs
      simp only [hbob_b, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true] at hpred_b
      obtain ⟨j, hjL, hne_b⟩ := hpred_b
      refine sendCoords_run_inv hm (t - 1) (coordsFor ℓ) finishLeaf a b false
        (by rw [hL_eq]; exact hL_len)
        (Or.inr ⟨j, by rw [hL_eq]; exact hjL, by simpa using hne_b⟩) ?_
      intro acc hacc hor_acc
      rcases hor_acc with htf | ⟨e₀, he₀, hne₀⟩
      · cases htf
      · have hex_find : ∃ e, acc.find? (fun e => e.2.1 != e.2.2) = some e := by
          cases hf : acc.find? (fun e => e.2.1 != e.2.2) with
          | some e => exact ⟨e, rfl⟩
          | none =>
              have hfalse := List.find?_eq_none.mp hf e₀ he₀
              simp [hne₀] at hfalse
        obtain ⟨e, he_find⟩ := hex_find
        have he_mem : e ∈ acc := List.mem_of_find?_eq_some he_find
        have he_diff : (e.2.1 != e.2.2) = true :=
          List.find?_some (p := fun e : Fin m × Bool × Bool => e.2.1 != e.2.2) he_find
        have he_vals := hacc e he_mem
        dsimp only [finishLeaf]
        rw [he_find]
        dsimp only [CommProtocol.run]
        rw [← he_vals.1, ← he_vals.2]
        simpa using he_diff
    have hleaf_kw : minDeMorganLeafSize g ≤ proto.leafCount :=
      (kw_min_leafCount_eq_deMorganLeafSize hm g).2 proto hkw
    have hpX_leaves : pX.leafCount ≤ (pairs.filter (fun q => q.2 = X)).card := by
      let pSub := (leafTraceProtocol p).pullback (fun a => (X, a)) (fun b => (X, b))
      have hpr := pruneProtocol_leafCount_le pSub As Bs hAs_ne hBs_ne
      have hsub_all : allLeafPaths pSub = allLeafPaths p := by
        dsimp only [pSub, leafTraceProtocol]
        clear hpr
        have h1 : ∀ {A B Out : Type} (q : CommProtocol A B Out) (f1 : Assignment m → A)
            (f2 : Assignment m → B), allLeafPaths (q.pullback f1 f2) = allLeafPaths q := by
          intro A B Out q f1 f2
          induction q with
          | leaf _ => rfl
          | alice _ l r ihl ihr => simp [CommProtocol.pullback, allLeafPaths, ihl, ihr]
          | bob _ l r ihl ihr => simp [CommProtocol.pullback, allLeafPaths, ihl, ihr]
        rw [h1, leafTraceAux_allLeafPaths]
      have hlp_eq : ∀ a b, leafPath pSub a b = leafPath p (X, a) (X, b) := by
        intro a b
        dsimp only [pSub, leafTraceProtocol]
        have h1 : ∀ {A B Out : Type} (q : CommProtocol A B Out) (f1 : Assignment m → A)
            (f2 : Assignment m → B) (a : Assignment m) (b : Assignment m),
            leafPath (q.pullback f1 f2) a b = leafPath q (f1 a) (f2 b) := by
          intro A B Out q f1 f2 a b
          induction q with
          | leaf _ => rfl
          | alice bit l r ihl ihr =>
              dsimp only [CommProtocol.pullback, leafPath]
              by_cases hfa : bit (f1 a) = true
              · simp [hfa, ihr]
              · have hfaf : bit (f1 a) = false := Bool.eq_false_iff.mpr hfa
                simp [hfaf, ihl]
          | bob bit l r ihl ihr =>
              dsimp only [CommProtocol.pullback, leafPath]
              by_cases hfb : bit (f2 b) = true
              · simp [hfb, ihr]
              · have hfbf : bit (f2 b) = false := Bool.eq_false_iff.mpr hfb
                simp [hfbf, ihl]
        rw [h1, leafTraceAux_leafPath]
      have hfilt_le :
          ((allLeafPaths pSub).filter (fun ℓ =>
            As.any (fun a => Bs.any (fun b => decide (leafPath pSub a b = ℓ))))).length ≤
          (pairs.filter (fun q => q.2 = X)).card := by
        rw [hsub_all]
        have hnodup_f : ((allLeafPaths p).filter (fun ℓ =>
            As.any (fun a => Bs.any (fun b => decide (leafPath pSub a b = ℓ))))).Nodup :=
          (allLeafPaths_nodup p).filter _
        rw [← List.toFinset_card_of_nodup hnodup_f]
        refine Finset.card_le_card_of_injOn (fun ℓ => (ℓ, X)) ?_ ?_
        · intro ℓ hℓ
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.any_eq_true,
            decide_eq_true_eq] at hℓ
          obtain ⟨hℓ_mem, a, ha, b, hb, hlp⟩ := hℓ
          rw [hlp_eq] at hlp
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hℓ_mem, Finset.mem_univ X⟩,
             ⟨a, ha, b, hb, hlp⟩⟩, rfl⟩
        · intro ℓ₁ _ ℓ₂ _ heq; exact congrArg Prod.fst heq
      exact Nat.le_trans hpr hfilt_le
    have hproto_leaves : proto.leafCount ≤ pX.leafCount * 2 ^ ((t - 1) * (Nat.clog 2 m + 2)) := by
      refine bindProtocol_leafCount_le pX _ fun ℓ => ?_
      refine sendCoords_leafCount_le hm (t - 1) (coordsFor ℓ) finishLeaf fun acc => ?_
      dsimp only [finishLeaf]
      cases acc.find? (fun e => e.2.1 != e.2.2) <;> rfl
    exact Nat.le_trans hleaf_kw (Nat.le_trans hproto_leaves (Nat.mul_le_mul_right _ hpX_leaves))
  obtain ⟨goodMats, pairs, hgood_card, hpairs_card, hgood_lb⟩ := h_double_count
  let K := 2 ^ ((t - 1) * (Nat.clog 2 m + 2))
  have hsum1 : 2 ^ (m * n - 1) * minDeMorganLeafSize g ≤ pairs.card * K := by
    have hcard_sum : ∑ X ∈ goodMats, (pairs.filter (fun q => q.2 = X)).card ≤ pairs.card := by
      have hdisj : (goodMats.biUnion (fun X => pairs.filter (fun q => q.2 = X))) ⊆ pairs := by
        intro q hq
        obtain ⟨X, _, hq'⟩ := Finset.mem_biUnion.mp hq
        exact (Finset.mem_filter.mp hq').1
      have hcard_eq : (goodMats.biUnion (fun X => pairs.filter (fun q => q.2 = X))).card =
          ∑ X ∈ goodMats, (pairs.filter (fun q => q.2 = X)).card := by
        refine Finset.card_biUnion ?_
        intro X _ Y _ hXY
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hqX hqY
        exact hXY ((Finset.mem_filter.mp hqX).2.symm.trans (Finset.mem_filter.mp hqY).2)
      rw [← hcard_eq]
      exact Finset.card_le_card hdisj
    calc
      2 ^ (m * n - 1) * minDeMorganLeafSize g
          ≤ goodMats.card * minDeMorganLeafSize g := Nat.mul_le_mul_right _ hgood_card
      _ = ∑ _X ∈ goodMats, minDeMorganLeafSize g := by simp
      _ ≤ ∑ X ∈ goodMats, (pairs.filter (fun q => q.2 = X)).card * K :=
          Finset.sum_le_sum (fun X hX => hgood_lb X hX)
      _ = (∑ X ∈ goodMats, (pairs.filter (fun q => q.2 = X)).card) * K :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ pairs.card * K := Nat.mul_le_mul_right K hcard_sum
  have hmul2 : 2 ^ ((m - 1) * n) * (minDeMorganLeafSize g * 2 ^ n) ≤
      2 ^ ((m - 1) * n) * (p.leafCount * (K * 2)) := by
    have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
    have h2mn : 2 ^ (m * n - 1) * 2 = 2 ^ ((m - 1) * n) * 2 ^ n := by
      have hsub1 : m * n - 1 + 1 = m * n := Nat.sub_add_cancel hmn_pos
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, hsub1, ← Nat.pow_add, Nat.sub_mul, Nat.one_mul]
      have : n ≤ m * n := Nat.le_mul_of_pos_left n hm
      rw [Nat.sub_add_cancel this]
    calc
      2 ^ ((m - 1) * n) * (minDeMorganLeafSize g * 2 ^ n)
          = (2 ^ ((m - 1) * n) * 2 ^ n) * minDeMorganLeafSize g := by ring
      _ = (2 ^ (m * n - 1) * 2) * minDeMorganLeafSize g := by rw [← h2mn]
      _ = (2 ^ (m * n - 1) * minDeMorganLeafSize g) * 2 := by ring
      _ ≤ (pairs.card * K) * 2 := Nat.mul_le_mul_right 2 hsum1
      _ ≤ (p.leafCount * 2 ^ ((m - 1) * n) * K) * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right K hpairs_card)
      _ = 2 ^ ((m - 1) * n) * (p.leafCount * (K * 2)) := by ring
  have hdiv : minDeMorganLeafSize g * 2 ^ n ≤ p.leafCount * (K * 2) :=
    Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by decide : 0 < 2))
  have hK2 : K * 2 ≤ 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) := by
    dsimp only [K]
    rw [← Nat.pow_succ]
    refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
    have hmul_le : (t - 1) * (Nat.clog 2 m + 2) ≤ (3 * (m / n) + 3) * (Nat.clog 2 m + 2) :=
      Nat.mul_le_mul_right _ ht_le_bound
    have h3 : 3 ≤ 3 * (m / n) + 3 := by omega
    have h4 : (3 * (m / n) + 3) * (Nat.clog 2 m + 2) + 4 ≤
        (3 * (m / n) + 3) * (Nat.clog 2 m + 6) := by
      rw [Nat.mul_add (3 * (m / n) + 3) (Nat.clog 2 m + 2) 4]
      nlinarith
    omega
  exact Nat.le_trans hdiv (Nat.mul_le_mul_left _ hK2)

/-- **GMWW18 Theorem 1.6 (Communication-Depth & Spira Formula-Depth Bounds for `R_g ⋄ U_n`):**
Any protocol `p` solving `compUnivRel g n` (`m, n ≥ 1`, `NonConstant g`) satisfies:
- `Nat.log2 (minDeMorganLeafSize g) + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1`, and
- `minDeMorganDepth g ≤ 6 * p.depth + 6 * (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 22 - 6 * n`
  (equivalently `minDeMorganDepth g + 6 * n ≤ 6 * p.depth + 6 * ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) + 28`). -/
theorem kw_comp_univRel_lower_bound {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (g : Assignment m → Bool) (hg : NonConstant g)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : SolvesCompUnivRel g n p) :
    Nat.log2 (minDeMorganLeafSize g) + n ≤
      p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1 ∧
    minDeMorganDepth g + 6 * n ≤
      6 * p.depth + 6 * ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) + 28 := by
  have hgmww := gmww_leafCount_lower_bound hm hn g hg p hp
  have hleaf := Nat.le_trans hgmww (Nat.mul_le_mul_right _ p.leafCount_le_two_pow_depth)
  rw [← Nat.pow_add] at hleaf
  have hlogL : 2 ^ Nat.log2 (minDeMorganLeafSize g) ≤ minDeMorganLeafSize g :=
    (Nat.le_log2 (by have := minDeMorganLeafSize_pos g; omega)).mp le_rfl
  have h1 : 2 ^ (Nat.log2 (minDeMorganLeafSize g) + n) ≤
      2 ^ (p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1) := by
    calc
      2 ^ (Nat.log2 (minDeMorganLeafSize g) + n)
          = 2 ^ Nat.log2 (minDeMorganLeafSize g) * 2 ^ n := Nat.pow_add _ _ _
      _ ≤ minDeMorganLeafSize g * 2 ^ n := Nat.mul_le_mul_right _ hlogL
      _ ≤ 2 ^ (p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6)) := hleaf
      _ ≤ 2 ^ (p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)
  have hlog_bound : Nat.log2 (minDeMorganLeafSize g) + n ≤
      p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  refine ⟨hlog_bound, ?_⟩
  have hspira := deMorganDepth_le_spira_log_leafSize g
  have h3L : 3 * minDeMorganLeafSize g + 2 < 2 ^ (Nat.log2 (minDeMorganLeafSize g) + 4) := by
    have hlt : minDeMorganLeafSize g < 2 ^ (Nat.log2 (minDeMorganLeafSize g) + 1) :=
      Nat.lt_log2_self
    have : 2 ^ (Nat.log2 (minDeMorganLeafSize g) + 4) =
        8 * 2 ^ (Nat.log2 (minDeMorganLeafSize g) + 1) := by
      rw [Nat.pow_add]; norm_num; ring
    omega
  have hlog3 : Nat.log2 (3 * minDeMorganLeafSize g + 2) ≤
      Nat.log2 (minDeMorganLeafSize g) + 3 := by
    by_contra hge
    have h1' : Nat.log2 (minDeMorganLeafSize g) + 4 ≤ Nat.log2 (3 * minDeMorganLeafSize g + 2) :=
      by omega
    have h2' : 2 ^ (Nat.log2 (minDeMorganLeafSize g) + 4) ≤ 3 * minDeMorganLeafSize g + 2 := by
      have hp := (Nat.le_log2 (by omega : 3 * minDeMorganLeafSize g + 2 ≠ 0)).mp le_rfl
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h1') hp
    omega
  omega

/-! ## Section 4: Shannon Counting and Unconditional `U_m ⋄ U_n` Lower Bound -/

private def encodeNatBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, k => (k % 2 == 1) :: encodeNatBits w (k / 2)

private def decodeNatBits : Nat → List Bool → Option (Nat × List Bool)
  | 0, rest => some (0, rest)
  | _ + 1, [] => none
  | w + 1, b :: rest =>
      match decodeNatBits w rest with
      | some (acc, r') => some (2 * acc + (if b then 1 else 0), r')
      | none => none

private theorem encodeNatBits_length :
    ∀ (w k : Nat), (encodeNatBits w k).length = w
  | 0, _ => rfl
  | w + 1, k => by simp [encodeNatBits, encodeNatBits_length w (k / 2)]

private theorem decodeNatBits_encode :
    ∀ (w k : Nat) (rest : List Bool), k < 2 ^ w →
      decodeNatBits w (encodeNatBits w k ++ rest) = some (k, rest)
  | 0, k, rest, hk => by
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rfl
  | w + 1, k, rest, hk => by
      have hdiv : k / 2 < 2 ^ w := by rw [Nat.pow_succ] at hk; omega
      dsimp only [encodeNatBits, List.cons_append, decodeNatBits]
      rw [decodeNatBits_encode w (k / 2) rest hdiv]
      by_cases hmod : k % 2 = 1
      · have hb : (k % 2 == 1) = true := by simp [hmod]
        simp [hb]; omega
      · have hmod0 : k % 2 = 0 := by omega
        have hb : (k % 2 == 1) = false := by simp [hmod0]
        simp [hb]; omega

/-- Prefix-free binary encoding of a `DeMorganFormula m`. -/
def encodeDeMorgan (m : Nat) : DeMorganFormula m → List Bool
  | .const b => [false, false, b]
  | .atom v pos => [false, true, pos] ++ encodeNatBits (Nat.clog 2 (m + 1)) v.val
  | .and l r => [true, false] ++ encodeDeMorgan m l ++ encodeDeMorgan m r
  | .or l r => [true, true] ++ encodeDeMorgan m l ++ encodeDeMorgan m r

private theorem encodeDeMorgan_length_le (m : Nat) :
    ∀ φ : DeMorganFormula m,
      (encodeDeMorgan m φ).length + 2 ≤ φ.leafSize * (Nat.clog 2 (m + 1) + 5)
  | .const _ => by simp [encodeDeMorgan, DeMorganFormula.leafSize]
  | .atom v pos => by
      have hlen : (encodeNatBits (Nat.clog 2 (m + 1)) v.val).length = Nat.clog 2 (m + 1) :=
        encodeNatBits_length _ _
      simp [encodeDeMorgan, DeMorganFormula.leafSize, hlen]
  | .and l r => by
      have ihl := encodeDeMorgan_length_le m l
      have ihr := encodeDeMorgan_length_le m r
      dsimp only [encodeDeMorgan, DeMorganFormula.leafSize]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [Nat.add_mul]
      omega
  | .or l r => by
      have ihl := encodeDeMorgan_length_le m l
      have ihr := encodeDeMorgan_length_le m r
      dsimp only [encodeDeMorgan, DeMorganFormula.leafSize]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [Nat.add_mul]
      omega

private def decodeDeMorganAux (m : Nat) : Nat → List Bool → Option (DeMorganFormula m × List Bool)
  | 0, _ => none
  | _, false :: false :: b :: rest => some (.const b, rest)
  | _, false :: true :: pos :: rest =>
      match decodeNatBits (Nat.clog 2 (m + 1)) rest with
      | some (v, r') => if h : v < m then some (.atom ⟨v, h⟩ pos, r') else none
      | none => none
  | fuel + 1, true :: false :: rest =>
      match decodeDeMorganAux m fuel rest with
      | some (l, r1) =>
          match decodeDeMorganAux m fuel r1 with
          | some (r, r2) => some (.and l r, r2)
          | none => none
      | none => none
  | fuel + 1, true :: true :: rest =>
      match decodeDeMorganAux m fuel rest with
      | some (l, r1) =>
          match decodeDeMorganAux m fuel r1 with
          | some (r, r2) => some (.or l r, r2)
          | none => none
      | none => none
  | _ + 1, _ => none

private theorem decodeDeMorganAux_encode (m : Nat) :
    ∀ (φ : DeMorganFormula m) (fuel : Nat) (rest : List Bool),
      (encodeDeMorgan m φ).length ≤ fuel →
      decodeDeMorganAux m fuel (encodeDeMorgan m φ ++ rest) = some (φ, rest)
  | .const b, 0, _, h => by simp [encodeDeMorgan] at h
  | .const b, _ + 1, rest, _ => rfl
  | .atom v pos, 0, _, h => by simp [encodeDeMorgan] at h
  | .atom v pos, _ + 1, rest, _ => by
      have hlt : v.val < 2 ^ Nat.clog 2 (m + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt v.isLt) (Nat.le_pow_clog (by decide) _)
      dsimp only [encodeDeMorgan, List.append_assoc, List.cons_append, List.nil_append,
        decodeDeMorganAux]
      rw [decodeNatBits_encode (Nat.clog 2 (m + 1)) v.val rest hlt]
      simp [v.isLt]
  | .and l r, 0, _, h => by simp [encodeDeMorgan] at h
  | .and l r, fuel + 1, rest, h => by
      have hlen : (encodeDeMorgan m l).length + (encodeDeMorgan m r).length + 2 ≤ fuel + 1 := by
        simpa [encodeDeMorgan, List.length_append] using h
      dsimp only [encodeDeMorgan]
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append, decodeDeMorganAux]
      rw [decodeDeMorganAux_encode m l fuel (encodeDeMorgan m r ++ rest) (by omega)]
      dsimp only
      rw [decodeDeMorganAux_encode m r fuel rest (by omega)]
  | .or l r, 0, _, h => by simp [encodeDeMorgan] at h
  | .or l r, fuel + 1, rest, h => by
      have hlen : (encodeDeMorgan m l).length + (encodeDeMorgan m r).length + 2 ≤ fuel + 1 := by
        simpa [encodeDeMorgan, List.length_append] using h
      dsimp only [encodeDeMorgan]
      rw [List.append_assoc, List.append_assoc]
      dsimp only [List.cons_append, List.nil_append, decodeDeMorganAux]
      rw [decodeDeMorganAux_encode m l fuel (encodeDeMorgan m r ++ rest) (by omega)]
      dsimp only
      rw [decodeDeMorganAux_encode m r fuel rest (by omega)]

/-- **Shannon (1949) Formula-Size Counting Lower Bound:**
Whenever `S * (Nat.clog 2 (m + 1) + 5) < 2 ^ m`, there exists a Boolean function
`g : Assignment m → Bool` requiring `S < minDeMorganLeafSize g`. -/
theorem exists_hard_deMorgan_leafSize (m S : Nat)
    (hS : S * (Nat.clog 2 (m + 1) + 5) < 2 ^ m) :
    ∃ g : Assignment m → Bool, S < minDeMorganLeafSize g := by
  by_contra hall
  have hall' : ∀ g : Assignment m → Bool, minDeMorganLeafSize g ≤ S := by
    intro g
    by_contra hgt
    exact hall ⟨g, Nat.lt_of_not_ge hgt⟩
  let B := S * (Nat.clog 2 (m + 1) + 5)
  let pick : (Assignment m → Bool) → DeMorganFormula m := fun g =>
    Classical.choose (minDeMorganLeafSize_achievable g)
  let padEnc : DeMorganFormula m → Assignment B := fun φ i =>
    (encodeDeMorgan m φ).getD i.val false
  have hpad_inj : ∀ φ₁ φ₂ : DeMorganFormula m,
      φ₁.leafSize ≤ S → φ₂.leafSize ≤ S → padEnc φ₁ = padEnc φ₂ → φ₁ = φ₂ := by
    intro φ₁ φ₂ h1 h2 heq
    have hl1 : (encodeDeMorgan m φ₁).length ≤ B :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 2) (encodeDeMorgan_length_le m φ₁))
        (Nat.mul_le_mul_right _ h1)
    have hl2 : (encodeDeMorgan m φ₂).length ≤ B :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 2) (encodeDeMorgan_length_le m φ₂))
        (Nat.mul_le_mul_right _ h2)
    have hlist_eq : ∀ φ : DeMorganFormula m, (encodeDeMorgan m φ).length ≤ B →
        List.ofFn (padEnc φ) =
          encodeDeMorgan m φ ++ List.replicate (B - (encodeDeMorgan m φ).length) false := by
      intro φ hl
      apply List.ext_getElem
      · simp [hl]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, padEnc]
        by_cases hlt : i < (encodeDeMorgan m φ).length
        · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
        · have hge : (encodeDeMorgan m φ).length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hge, List.getElem_replicate, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge, Option.getD_none]
    have hfn : List.ofFn (padEnc φ₁) = List.ofFn (padEnc φ₂) := congrArg List.ofFn heq
    have hdec1 := decodeDeMorganAux_encode m φ₁ B
      (List.replicate (B - (encodeDeMorgan m φ₁).length) false) hl1
    have hdec2 := decodeDeMorganAux_encode m φ₂ B
      (List.replicate (B - (encodeDeMorgan m φ₂).length) false) hl2
    rw [← hlist_eq φ₁ hl1, hfn, hlist_eq φ₂ hl2, hdec2] at hdec1
    exact (Prod.ext_iff.mp (Option.some.inj hdec1)).1.symm
  let F : (Assignment m → Bool) → Assignment B := fun g => padEnc (pick g)
  have hFinj : Function.Injective F := by
    intro g₁ g₂ heq
    have hs1 := Classical.choose_spec (minDeMorganLeafSize_achievable g₁)
    have hs2 := Classical.choose_spec (minDeMorganLeafSize_achievable g₂)
    change (pick g₁).leafSize ≤ minDeMorganLeafSize g₁ ∧
      ∀ x, (pick g₁).eval x = g₁ x at hs1
    change (pick g₂).leafSize ≤ minDeMorganLeafSize g₂ ∧
      ∀ x, (pick g₂).eval x = g₂ x at hs2
    have hpick : pick g₁ = pick g₂ :=
      hpad_inj (pick g₁) (pick g₂) (Nat.le_trans hs1.1 (hall' g₁))
        (Nat.le_trans hs2.1 (hall' g₂)) heq
    funext x
    rw [← hs1.2 x, hpick, hs2.2 x]
  have hcard := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Assignment] at hcard
  have hexp : 2 ^ m ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  omega

/-- **Composed Universal Relation `U_m ⋄ U_n`:**
Alice gets `(X, a)` and Bob gets `(Y, b)`; valid outputs are `some (j, i)` where
`X j i ≠ Y j i`, or `none` iff `a = b ∨ ∃ j, a j ≠ b j ∧ X j = Y j`. -/
def univCompRel {m : Nat} (n : Nat) (ax by_ : (Fin m → Assignment n) × Assignment m) :
    Option (Fin m × Fin n) → Prop
  | some (j, i) => ax.1 j i ≠ by_.1 j i
  | none => ax.2 = by_.2 ∨ ∃ j : Fin m, ax.2 j ≠ by_.2 j ∧ ax.1 j = by_.1 j

/-- Any protocol solving `univCompRel n` on all input pairs immediately solves
`compUnivRel g n` (`R_g ⋄ U_n`) for every `g : Assignment m → Bool`. -/
theorem solvesCompUnivRel_of_univCompRel {m n : Nat} (g : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : ∀ ax by_, univCompRel n ax by_ (p.run ax by_)) :
    SolvesCompUnivRel g n p := by
  intro ax by_ ⟨ha, hb⟩
  have h := hp ax by_
  cases hrun : p.run ax by_ with
  | some q =>
      rw [hrun] at h
      exact h
  | none =>
      rw [hrun] at h
      rcases h with heq | hex
      · rw [heq, hb] at ha; cases ha
      · exact hex

/-- **Upper Bound for `U_m ⋄ U_n`:**
Alice transmits `a` (`m` bits), Bob responds with a differing coordinate `j` (or `none` if
`a = b`), Alice sends row `X j` (`n` bits), and Bob outputs a differing entry `(j, i)`
(or `none` if `X j = Y j`), taking depth `≤ m + Nat.clog 2 (m + 1) + n + Nat.clog 2 (n + 1)`. -/
theorem univCompRel_depth_ub (m n : Nat) :
    ∃ p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                       ((Fin m → Assignment n) × Assignment m)
                       (Option (Fin m × Fin n)),
      p.depth ≤ m + Nat.clog 2 (m + 1) + n + Nat.clog 2 (n + 1) ∧
      ∀ ax by_, univCompRel n ax by_ (p.run ax by_) := by
  let km := Nat.clog 2 (m + 1)
  let kn := Nat.clog 2 (n + 1)
  let p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                       ((Fin m → Assignment n) × Assignment m)
                       (Option (Fin m × Fin n)) :=
    aliceSendAssign m Prod.snd fun a =>
      bobSendBits km (fun by_ => encodeOptFin (firstDiffCoord m a by_.2)) fun codeM =>
        match decodeOptFin m codeM with
        | none => .leaf none
        | some j =>
            aliceSendAssign n (fun ax => ax.1 j) fun rowX =>
              bobSendBits kn (fun by_ => encodeOptFin (firstDiffCoord n rowX (by_.1 j))) fun codeN =>
                .leaf ((decodeOptFin n codeN).map (j, ·))
  refine ⟨p, ?_, ?_⟩
  · dsimp only [p]
    refine Nat.le_trans (aliceSendAssign_depth_le m Prod.snd _ (km + (n + kn)) fun a => ?_)
      (by omega)
    refine bobSendBits_depth_le km _ _ (n + kn) fun codeM => ?_
    cases decodeOptFin m codeM with
    | none => exact Nat.zero_le _
    | some j =>
        refine aliceSendAssign_depth_le n _ _ kn fun _ => ?_
        exact bobSendBits_depth_le kn _ _ 0 fun _ => Nat.le_refl 0
  · intro ax by_
    dsimp only [p]
    rw [aliceSendAssign_run]
    have hltM : encodeOptFin (firstDiffCoord m ax.2 by_.2) < 2 ^ km :=
      Nat.lt_of_lt_of_le (encodeOptFin_lt _) (Nat.le_pow_clog (by decide) _)
    rw [bobSendBits_run km _ _ ax by_ hltM]
    rw [decodeOptFin_encode]
    have hspecM := firstDiffCoord_spec m ax.2 by_.2
    cases hdm : firstDiffCoord m ax.2 by_.2 with
    | none =>
        rw [hdm] at hspecM
        exact Or.inl hspecM
    | some j =>
        rw [hdm] at hspecM
        rw [aliceSendAssign_run]
        have hltN : encodeOptFin (firstDiffCoord n (ax.1 j) (by_.1 j)) < 2 ^ kn :=
          Nat.lt_of_lt_of_le (encodeOptFin_lt _) (Nat.le_pow_clog (by decide) _)
        rw [bobSendBits_run kn _ _ ax by_ hltN]
        dsimp only [CommProtocol.run]
        rw [decodeOptFin_encode]
        have hspecN := firstDiffCoord_spec n (ax.1 j) (by_.1 j)
        cases hdn : firstDiffCoord n (ax.1 j) (by_.1 j) with
        | none =>
            rw [hdn] at hspecN
            exact Or.inr ⟨j, hspecM, hspecN⟩
        | some i =>
            rw [hdn] at hspecN
            exact hspecN

/-- **GMWW18 Unconditional Lower Bound for `U_m ⋄ U_n`:**
For every `m ≥ 3` and `n ≥ 1`, any deterministic protocol solving `U_m ⋄ U_n` (`univCompRel n`)
requires communication depth at least
`m + n - O((1 + m / n) log m)` (specifically
`m + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + Nat.clog 2 (Nat.clog 2 (m + 1) + 6) + 2`). -/
theorem univCompRel_depth_lb {m n : Nat} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
                      ((Fin m → Assignment n) × Assignment m)
                      (Option (Fin m × Fin n)))
    (hp : ∀ ax by_, univCompRel n ax by_ (p.run ax by_)) :
    m + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) +
      Nat.clog 2 (Nat.clog 2 (m + 1) + 6) + 2 := by
  let d := Nat.clog 2 (m + 1) + 6
  let S := 2 ^ m / d
  have hS_pos : 1 ≤ S := by
    have hlog : Nat.clog 2 (m + 1) ≤ m := by
      refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
      have : ∀ k ≥ 3, k + 1 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [Nat.pow_succ]; omega
      exact this m hm
    have hpow3 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hd_le : d ≤ 2 ^ m := by
      by_cases hm3 : m = 3
      · subst hm3; decide
      · have hm4 : 4 ≤ m := by omega
        have h4pow : ∀ k ≥ 4, k + 6 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => decide
          | succ k hk ih => rw [Nat.pow_succ]; omega
        have hmk := h4pow m hm4
        omega
    exact Nat.div_pos hd_le (by omega)
  have hS_lt : S * (Nat.clog 2 (m + 1) + 5) < 2 ^ m := by
    have hdiv : S * d ≤ 2 ^ m := Nat.div_mul_le_self (2 ^ m) d
    have hstep : S * (Nat.clog 2 (m + 1) + 5) < S * d := by
      dsimp only [d]; nlinarith
    exact Nat.lt_of_lt_of_le hstep hdiv
  obtain ⟨g, hg_lb⟩ := exists_hard_deMorgan_leafSize m S hS_lt
  have hg_nc : NonConstant g := by
    by_contra hnc
    have hconst : (∀ x, g x = true) ∨ (∀ x, g x = false) := by
      by_cases hexT : ∃ x, g x = true
      · left
        intro y
        by_contra hyf
        exact hnc ⟨hexT.choose, y, hexT.choose_spec, Bool.eq_false_iff.mpr hyf⟩
      · right
        intro y
        by_contra hyt
        exact hexT ⟨y, Bool.eq_true_of_not_eq_false hyt⟩
    rcases hconst with hT | hF
    · have h2 := minDeMorganLeafSize_le_leafSize g (φ := .const true) (fun x => (hT x).symm)
      dsimp only [DeMorganFormula.leafSize] at h2
      omega
    · have h2 := minDeMorganLeafSize_le_leafSize g (φ := .const false) (fun x => (hF x).symm)
      dsimp only [DeMorganFormula.leafSize] at h2
      omega
  have hgmww := gmww_leafCount_lower_bound (by omega : 0 < m) hn g hg_nc p
    (solvesCompUnivRel_of_univCompRel g p hp)
  have hleaf := Nat.le_trans hgmww (Nat.mul_le_mul_right _ p.leafCount_le_two_pow_depth)
  have hpow_2m : 2 ^ m ≤ 2 * S * d := by
    have hmod := Nat.div_add_mod (2 ^ m) d
    have hrem : (2 ^ m) % d < d := Nat.mod_lt _ (by omega)
    have h1 : 2 ^ m < (S + 1) * d := by
      dsimp only [S]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m / d) d]
      omega
    have h2 : S + 1 ≤ 2 * S := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d h2) |>.le
  have hd_pow : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
  have hcomb : 2 ^ (m + n) ≤
      2 ^ (p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + Nat.clog 2 d + 2) := by
    calc
      2 ^ (m + n) = 2 ^ m * 2 ^ n := Nat.pow_add 2 m n
      _ ≤ (2 * S * d) * 2 ^ n := Nat.mul_le_mul_right _ hpow_2m
      _ ≤ (2 * minDeMorganLeafSize g * d) * 2 ^ n := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hg_lb.le))
      _ = 2 * d * (minDeMorganLeafSize g * 2 ^ n) := by ring
      _ ≤ 2 * 2 ^ Nat.clog 2 d *
            (2 ^ p.depth * 2 ^ ((3 * (m / n) + 3) * (Nat.clog 2 m + 6))) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_pow) hleaf
      _ ≤ 2 ^ (p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + Nat.clog 2 d + 2) := by
          have h2eq : 2 * 2 ^ Nat.clog 2 d = 2 ^ (Nat.clog 2 d + 1) := by
            rw [Nat.pow_succ]; ring
          rw [h2eq, ← Nat.pow_add, ← Nat.pow_add]
          refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
          omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcomb

end PNP.UniversalRelationKRWLowerBound