/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ16ConicalJuntaCompositionCore
import PNP.RandomizedQueryAndCommCore
import PNP.SW86GameTreeLowerBoundTheorem

/-!
# Göös–Jayram (2016) Module 2: Recursive `NAND` & `Maj₃` Dual Certificates (`Theorems 2.1 & 2.2`)

This module mechanizes Section 6, Figure 2, Figure 3, Table 1, Theorem 2.1, and Theorem 2.2 of
Mika Göös and T. S. Jayram, *"A Composition Theorem for Conical Juntas"*, *31st Conference on
Computational Complexity (CCC 2016)*, LIPIcs Vol. 50, Art. 5, pp. 5:1–5:16,
`https://doi.org/10.4230/LIPIcs.CCC.2016.5`, connected directly to Saks and Wigderson's game-tree
constants (*27th IEEE FOCS*, 1986, pp. 29–38, `https://doi.org/10.1109/SFCS.1986.44`):

1. **Randomized Decision Trees to Approximate Conical Juntas (`Section 1`):**
   - Compiles any bounded-error randomized decision tree `T : RandDT n Bool` (`HasRandDTDepth f ε d`)
     into a width-`≤ d` `ε`-approximate conical junta (`randDT_to_approxConicalDeg`).
2. **Figure 2 `NAND` Certificate, Exact `γ_k < 4 · 2^k` Thresholds, & Theorem 2.1 (`Section 2`):**
   - Proves the general `(2 b₁, b₀ + b₁ / 2; b₀, b₁; b₁)`-certificate for `NAND₂` (`gj16_fig2_nand2_cert`).
   - Iterates Theorem 6.2 from `(1, 1; 1, 1; 0)` at `k = 0` (`gj16_nandEval_cert`), matching
     `(nandAlpha k, nandBeta k)` to `(swCost0 k, swCost1 k)`, proving `nandBeta k ≤ (7 / 4)^k` and
     `nandGamma k ≤ 4 · 2^k - 4 · (7 / 4)^k < 4 · 2^k`, exhibiting the exact `k = 1, 2, 3` and
     `3^k` (`1 ≤ k ≤ 12`) threshold failures alongside the sharp `k ≥ 4` threshold
     `nandGamma k / 2^k ≤ nandBeta k / 4`, the left-eigenvector bound
     `(5 / 6) · swAlpha^k ≤ nandBeta k`, and **Theorem 2.1** (`gj16_thm2_1_nand_approx_deg`).
3. **Table 1 `Maj_3^{∘1, 2, 3}` Certificates via 18-Point Pareto Compression (`Section 3`):**
   - Builds the `S₃`-symmetrized 3-block product combinator `symmBlock3` and verifies the exact
     Table 1 certificates for `Maj_3^{∘1}` `(5 / 2, 5 / 2; 1, 1; 1)`, `Maj_3^{∘2}`
     `(20 / 3, 20 / 3; 1, 1; 14 / 3)`, and `Maj_3^{∘3}` `(35 / 2, 35 / 2; 1, 1; 19)` via a
     division-free `s₁ = 0` polynomial bound and an exact 18-point Pareto frontier over the `1,000`
     middle-gate triples (verified solely by kernel `decide`, zero `native_decide`).
4. **Arbitrary-Depth `Maj_3^{∘k}` Composition (`3 ∣ k` & `3 ∤ k`), Theorem 2.2, & `R_{1/3}^{dt}` (`Section 4`):**
   - Composes `Maj_3^{∘3}` with base certificates `Maj_3^{∘0, 1, 2}` to obtain `(maj3Alpha k, maj3Alpha k;
     1, 1; maj3Gamma k)`-certificates for **every** `k : Nat`, proves the exact closed-form identity
     `maj3Gamma k = 2 · (3^k - maj3Alpha k) < 2 · 3^k`, proves **Theorem 2.2**
     (`gj16_thm2_2_maj3_approx_deg`, `deg_ε(Maj_3^{∘k}) ≥ (19 / 100) · 2.596^k` for all `k ≥ 2`,
     `ε ≤ 1 / 3^k`), and derives bounded-error randomized query corollaries (`R_{1/3}^{dt}`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.GJ16NandAndMaj3CertsCore

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT HasRandDTDepth randDT_majority_amplify)
open PNP.SW86GameTreeDecisionCore (nandEval leftHalf rightHalf leftIdx rightIdx)
open PNP.SW86RandomizedAlphaBetaUBCore (swAlpha swAlpha_sq swAlpha_gt_three_halves swAlpha_pos
  swCost0 swCost1 swCost1_le_swCost0_and_ratio)
open PNP.GJ16ConicalJuntaCompositionCore

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  simp [hc]

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (hnc : ¬c) :
    (if c then a else b) = b := by
  simp [hnc]

/-- Triangle inequality `|a - b| ≤ a + b` for nonnegative rationals `0 ≤ a, b`. -/
theorem abs_sub_le_add_of_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b := by
  calc |a - b| ≤ |a| + |b| := abs_sub a b
    _ = a + b := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- Linear inequality characterization `max x 0 + y ≤ z ↔ x + y ≤ z ∧ y ≤ z`. -/
theorem max_zero_add_le_iff {F : Type} [AddCommGroup F] [LinearOrder F] [IsOrderedAddMonoid F]
    {x y z : F} : max x 0 + y ≤ z ↔ (x + y ≤ z ∧ y ≤ z) :=
  posPart_add_le_iff x y z

/-- Disjunctive case split on `Bool` avoiding dependent `generalize`. -/
theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Disjunctive case split on `Option Bool` avoiding dependent `generalize`. -/
theorem optBool_cases (o : Option Bool) : o = none ∨ o = some false ∨ o = some true := by
  cases o with
  | none => exact Or.inl rfl
  | some b =>
      cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-! ## Section 1: Randomized Decision Trees Compile to Approximate Conical Juntas -/

/-- Compile a randomized decision tree `T : RandDT n Bool` into a real conical junta by taking
the probability-weighted convex combination of `queryDT_to_conicalJunta ℝ t` across
`(w, t) ∈ T.entries`. -/
def randDT_to_conicalJunta {n : Nat} (T : RandDT n Bool) : ConicalJunta n ℝ where
  terms := T.entries.flatMap fun e =>
    (queryDT_to_conicalJunta ℝ e.2).terms.map fun ct => ⟨e.1 * ct.weight, ct.cube⟩
  nonneg ct hct := by
    obtain ⟨e, he, hmap⟩ := List.mem_flatMap.mp hct
    obtain ⟨ct₀, hct₀, rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (T.nonneg e he) ((queryDT_to_conicalJunta ℝ e.2).nonneg ct₀ hct₀)

private theorem listSum_flatMap {α β F : Type} [AddCommMonoid F]
    (l : List α) (g : α → List β) (f : β → F) :
    listSum (l.flatMap g) f = listSum l (fun a => listSum (g a) f) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, listSum_append, listSum_cons, ih]

private theorem listSum_eq_sum_map {α : Type} (l : List α) (f : α → ℝ) :
    listSum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [listSum_cons, List.map_cons, List.sum_cons, ih]

/-- Pointwise evaluation of `randDT_to_conicalJunta T` equals `T.prob (fun t => t.eval z)`. -/
theorem randDT_to_conicalJunta_eval {n : Nat} (T : RandDT n Bool) (z : Assignment n) :
    (randDT_to_conicalJunta T).eval z = T.prob (fun t => t.eval z) := by
  dsimp only [ConicalJunta.eval, randDT_to_conicalJunta, FinDist.prob, FinDist.expect]
  rw [listSum_flatMap, listSum_eq_sum_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [listSum_map]
  have h1 : listSum (queryDT_to_conicalJunta ℝ e.2).terms
        (fun ct => e.1 * ct.weight * ct.cube.ind ℝ z) =
      e.1 * (queryDT_to_conicalJunta ℝ e.2).eval z := by
    dsimp only [ConicalJunta.eval]
    rw [← listSum_mul_left]
    exact listSum_congr fun ct _ => mul_assoc _ _ _
  rw [h1]
  have hcomp := (queryDT_to_conicalJunta_spec ℝ e.2 (f := fun w => e.2.eval w) (fun _ => rfl)).2 z
  rw [hcomp]
  rfl

/-- Every bounded-error randomized decision tree of depth `≤ d` and error `≤ ε` for `f` yields an
`ε`-approximate conical junta of width `≤ d` (`deg_ε(f) ≤ R_ε^{dt}(f)`). -/
theorem randDT_to_approxConicalDeg {n d : Nat} {f : Assignment n → Bool} {ε : ℝ}
    (hdt : HasRandDTDepth f ε d) :
    HasApproxConicalDeg f ε d := by
  obtain ⟨T, hdep, herr⟩ := hdt
  refine ⟨randDT_to_conicalJunta T, ?_, fun z => ?_⟩
  · refine ConicalJunta.width_le_of_all _ d fun ct hct => ?_
    obtain ⟨e, he, hmap⟩ := List.mem_flatMap.mp hct
    obtain ⟨ct₀, hct₀, rfl⟩ := List.mem_map.mp hmap
    have hw1 := (queryDT_to_conicalJunta ℝ e.2).term_width_le hct₀
    have hw2 := (queryDT_to_conicalJunta_spec ℝ e.2 (f := fun w => e.2.eval w) (fun _ => rfl)).1
    exact Nat.le_trans hw1 (Nat.le_trans hw2 (Nat.le_trans (T.dtDepth_le_depth e he) hdep))
  · rw [randDT_to_conicalJunta_eval]
    obtain ⟨hp0, hp1⟩ := T.prob_bounds (fun t => t.eval z)
    have hadd : ∀ (g₁ g₂ : QueryDT n Bool → ℝ),
        T.expect (fun t => g₁ t + g₂ t) = T.expect g₁ + T.expect g₂ := by
      intro g₁ g₂
      dsimp only [FinDist.expect]
      induction T.entries with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hpart : T.prob (fun t => t.eval z) + T.prob (fun t => !(t.eval z)) = 1 := by
      dsimp only [FinDist.prob]
      rw [← hadd]
      have h1 : T.expect (fun t =>
          (if t.eval z = true then (1 : ℝ) else 0) +
          (if (!t.eval z) = true then 1 else 0)) = T.expect (fun _ => 1) :=
        T.expect_congr fun e _ => by cases e.2.eval z <;> norm_num
      rw [h1, T.expect_const]
    have herr_z := herr z
    dsimp only [boolInd]
    cases hfz : f z with
    | false =>
        have hfn : T.fnErrProb f z = T.prob (fun t => t.eval z) := by
          dsimp only [RandDT.fnErrProb, FinDist.prob]
          refine T.expect_congr fun e _ => ?_
          rw [hfz]; rcases bool_cases (e.2.eval z) with hev | hev <;> simp [hev]
        rw [ite_neg Bool.false_ne_true, sub_zero, abs_of_nonneg hp0, ← hfn]
        exact herr_z
    | true =>
        have hfn : T.fnErrProb f z = T.prob (fun t => !(t.eval z)) := by
          dsimp only [RandDT.fnErrProb, FinDist.prob]
          refine T.expect_congr fun e _ => ?_
          rw [hfz]; rcases bool_cases (e.2.eval z) with hev | hev <;> simp [hev]
        rw [ite_pos rfl]
        have habs : |T.prob (fun t => t.eval z) - 1| = T.prob (fun t => !(t.eval z)) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        rw [habs, ← hfn]
        exact herr_z

/-! ## Section 2: Figure 2 `NAND` Certificate, `[GJ16-E1]` Recurrence, and Theorem 2.1 -/

/-- Two-bit Boolean `NAND₂(x₀, x₁) = ¬(x₀ ∧ x₁)`. -/
def nand2Fn (x : Assignment 2) : Bool :=
  !(x ⟨0, by decide⟩ && x ⟨1, by decide⟩)

/-- Explicit `2`-bit assignment constructor `(b0, b1) ↦ Assignment 2`. -/
def mkAssign2 (b0 b1 : Bool) : Assignment 2 :=
  fun i => match i.val with | 0 => b0 | _ => b1

/-- Four-term expansion of `∑ z : Assignment 2, g z`. -/
theorem sum_assign2 {F : Type} [AddCommMonoid F] (g : Assignment 2 → F) :
    (∑ z : Assignment 2, g z) =
      g (mkAssign2 false false) + g (mkAssign2 false true) +
      g (mkAssign2 true false) + g (mkAssign2 true true) := by
  let e : (Bool × Bool) ≃ Assignment 2 :=
    { toFun := fun ⟨b0, b1⟩ => mkAssign2 b0 b1
      invFun := fun z => (z 0, z 1)
      left_inv := fun ⟨b0, b1⟩ => rfl
      right_inv := fun z => by
        funext ⟨k, hk⟩
        match k with | 0 => rfl | 1 => rfl | k + 2 => omega }
  rw [← Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl), Fintype.sum_prod_type]
  have hb : ∀ f : Bool → F, (∑ b : Bool, f b) = f false + f true := fun f => by
    have hu : (univ : Finset Bool) = {false, true} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hb, e, Equiv.coe_fn_mk, add_assoc]

/-- **Göös–Jayram Figure 2 `NAND` Certificate (`gj16_fig2_nand2_cert`):**
For any `0 ≤ b₀` and `0 ≤ b₁` in a linearly ordered field `F`, `nand2Fn` admits an explicit
`(2 * b₁, b₀ + b₁ / 2; b₀, b₁; b₁)`-certificate. -/
def gj16_fig2_nand2_cert {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b₀ b₁ : F) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    NormedConicalDualCert nand2Fn (2 * b₁) (b₀ + b₁ / 2) b₀ b₁ b₁ where
  D v z :=
    match v, z 0, z 1 with
    | false, true, true => 1
    | false, _, _ => 0
    | true, false, true => 1 / 2
    | true, true, false => 1 / 2
    | true, _, _ => 0
  ΨHat v z :=
    match v, z 0, z 1 with
    | false, _, _ => 0
    | true, false, false => -(b₁ / 2)
    | true, false, true => b₁ / 4
    | true, true, false => b₁ / 4
    | true, true, true => 0
  ha₀ := by linarith
  ha₁ := by linarith
  hb₀ := hb₀
  hb₁ := hb₁
  hc := hb₁
  dist_valid v := by
    refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
    · cases v <;> cases z 0 <;> cases z 1 <;> norm_num
    · rw [sum_assign2]
      cases v <;> (simp only [mkAssign2, Fin.val_zero, Fin.val_one]; norm_num)
    · dsimp only [nand2Fn] at hz
      have h0eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [h0eq, h1eq] at hz
      cases v <;> cases h0 : z 0 <;> cases h1 : z 1 <;> simp_all
  hat_balanced v := by
    dsimp only [IsBalanced]
    rw [sum_assign2]
    cases v <;> (simp only [mkAssign2, Fin.val_zero, Fin.val_one]; ring)
  hat_support v z hz := by
    dsimp only [nand2Fn] at hz
    have h0eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [h0eq, h1eq] at hz
    cases v <;> cases h0 : z 0 <;> cases h1 : z 1 <;> simp_all
  feasible v C := by
    dsimp only [adegDistCube, Cube.weightedWidth]
    rw [← C.toPat_zerosCount, ← C.toPat_onesCount]
    simp only [dotAssign_eq_sum, Cube.ind, ← C.toPat_mem, sum_assign2]
    have hz0_eq : C.toPat.zerosCount =
        (if C.toPat 0 = some false then 1 else 0) + (if C.toPat 1 = some false then 1 else 0) := by
      dsimp only [PatCube.zerosCount]
      have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [Finset.card_filter, hu, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hz1_eq : C.toPat.onesCount =
        (if C.toPat 0 = some true then 1 else 0) + (if C.toPat 1 = some true then 1 else 0) := by
      dsimp only [PatCube.onesCount]
      have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [Finset.card_filter, hu, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hmem_eq : ∀ b0 b1 : Bool, C.toPat.mem (mkAssign2 b0 b1) =
        ((match C.toPat 0 with | none => true | some b => b0 == b) &&
         (match C.toPat 1 with | none => true | some b => b1 == b)) := by
      intro b0 b1
      dsimp only [PatCube.mem]
      have hfr : List.finRange 2 = [0, 1] := by decide
      rw [hfr]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rfl
    rw [hz0_eq, hz1_eq, posPart_add_le_iff]
    simp only [hmem_eq]
    dsimp only [mkAssign2]
    rcases bool_cases v with hv | hv <;>
      rcases optBool_cases (C.toPat 0) with hp0 | hp0 | hp0 <;>
      rcases optBool_cases (C.toPat 1) with hp1 | hp1 | hp1 <;>
      (rw [hv, hp0, hp1]; constructor <;> (norm_num; try linarith))
  hat_l1_le v := by
    rw [l1NormAssign_eq_sum, sum_assign2]
    cases v with
    | false => simp [mkAssign2, hb₁]
    | true =>
        simp only [mkAssign2, Fin.val_zero, Fin.val_one]
        rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ / 2),
          abs_of_nonneg (by linarith : 0 ≤ b₁ / 4), abs_zero]
        linarith

/-- Coupled rational Saks–Wigderson / Göös–Jayram triple `(α_k, β_k, γ_k)` for `NAND^{∘k}` starting
at `(1, 1, 0)` for `k = 0`: `α_{k+1} = 2 β_k`, `β_{k+1} = α_k + β_k / 2`, `γ_{k+1} = β_k + 2 γ_k`. -/
def nandTriple : Nat → ℚ × ℚ × ℚ
  | 0 => (1, 1, 0)
  | k + 1 =>
      let (a, b, g) := nandTriple k
      (2 * b, a + b / 2, b + 2 * g)

/-- Rational `0`-cost certificate parameter `α_k` for `NAND^{∘k}` (`α_0 = 1`, `α_{k+1} = 2 β_k`). -/
def nandAlpha (k : Nat) : ℚ := (nandTriple k).1

/-- Rational `1`-cost certificate parameter `β_k` for `NAND^{∘k}` (`β_0 = 1`, `β_{k+1} = α_k + β_k / 2`). -/
def nandBeta (k : Nat) : ℚ := (nandTriple k).2.1

/-- Rational `ℓ₁`-error parameter `γ_k` for `NAND^{∘k}` (`γ_0 = 0`, `γ_{k+1} = β_k + 2 γ_k`). -/
def nandGamma (k : Nat) : ℚ := (nandTriple k).2.2

@[simp] private theorem nandAlpha_zero : nandAlpha 0 = 1 := rfl
@[simp] private theorem nandBeta_zero : nandBeta 0 = 1 := rfl
@[simp] private theorem nandGamma_zero : nandGamma 0 = 0 := rfl
@[simp] private theorem nandAlpha_succ (k : Nat) : nandAlpha (k + 1) = 2 * nandBeta k := rfl
@[simp] private theorem nandBeta_succ (k : Nat) :
    nandBeta (k + 1) = nandAlpha k + nandBeta k / 2 := rfl
@[simp] private theorem nandGamma_succ (k : Nat) :
    nandGamma (k + 1) = nandBeta k + 2 * nandGamma k := rfl

/-- Nonnegativity and positivity of `(nandAlpha k, nandBeta k, nandGamma k)`. -/
theorem nandTriple_pos_nonneg :
    ∀ k : Nat, 0 < nandAlpha k ∧ 0 < nandBeta k ∧ 0 ≤ nandGamma k
  | 0 => by simp
  | k + 1 => by
      obtain ⟨ha, hb, hg⟩ := nandTriple_pos_nonneg k
      exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩

/-- Ratio bounds `nandBeta k ≤ nandAlpha k ≤ (3 / 2) * nandBeta k` and step growth
`(3 / 2) * nandBeta k ≤ nandBeta (k + 1)` for every `k : Nat`. -/
theorem nandBeta_ratio_bounds (k : Nat) :
    nandBeta k ≤ nandAlpha k ∧
    nandAlpha k ≤ (3 / 2 : ℚ) * nandBeta k ∧
    (3 / 2 : ℚ) * nandBeta k ≤ nandBeta (k + 1) := by
  have hmain : ∀ m : Nat, nandBeta m ≤ nandAlpha m ∧ nandAlpha m ≤ (3 / 2 : ℚ) * nandBeta m := by
    intro m
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        exact ⟨by simp; linarith, by simp; linarith⟩
  obtain ⟨h1, h2⟩ := hmain k
  refine ⟨h1, h2, ?_⟩
  simp only [nandBeta_succ]
  linarith

/-- Exact agreement between rational `(nandAlpha k, nandBeta k)` and real `(swCost0 k, swCost1 k)`
from `PNP.SW86RandomizedAlphaBetaUBCore`. -/
theorem nandAlpha_nandBeta_eq_swCost :
    ∀ k : Nat, (nandAlpha k : ℝ) = swCost0 k ∧ (nandBeta k : ℝ) = swCost1 k
  | 0 => by simp
  | k + 1 => by
      obtain ⟨ha, hb⟩ := nandAlpha_nandBeta_eq_swCost k
      constructor
      · simp only [nandAlpha_succ, Rat.cast_mul, Rat.cast_ofNat, hb]; rfl
      · simp only [nandBeta_succ, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, ha, hb]
        change swCost0 k + swCost1 k / 2 = swCost0 k + (1 / 2) * swCost1 k
        ring

/-- Recursive `(nandAlpha k, nandBeta k; 1, 1; nandGamma k)`-certificate for `nandEval k` over `ℚ`
obtained by iterating `gj16_thm6_2_normed_composition` and `gj16_fig2_nand2_cert` (GJ '16 §6.2). -/
noncomputable def gj16_nandEval_cert :
    ∀ k : Nat, NormedConicalDualCert (nandEval k) (nandAlpha k) (nandBeta k) 1 1 (nandGamma k)
  | 0 =>
      (id1NormedCert ℚ).reindex (Equiv.refl (Fin 1)) (fun _ => rfl)
  | k + 1 =>
      let inner := gj16_nandEval_cert k
      let outer := gj16_fig2_nand2_cert (nandAlpha k) (nandBeta k) inner.ha₀ inner.ha₁
      let comp := gj16_thm6_2_normed_composition outer inner
      let hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have hgamma : nandBeta k + (2 : ℚ) * nandGamma k = nandGamma (k + 1) := rfl
      (hgamma ▸ comp).reindex (finCongr hpow) (fun z => by
        dsimp only [nandEval, composeFn, nand2Fn]
        have hL : splitBlocks (n := 2) (m := 2 ^ k) (fun idx => z (finCongr hpow idx))
            ⟨0, by decide⟩ = leftHalf z := by
          funext j
          dsimp only [splitBlocks, leftHalf, leftIdx, blockFinIdx, finCongr_apply]
          congr 1; apply Fin.ext; simp
        have hR : splitBlocks (n := 2) (m := 2 ^ k) (fun idx => z (finCongr hpow idx))
            ⟨1, by decide⟩ = rightHalf z := by
          funext j
          dsimp only [splitBlocks, rightHalf, rightIdx, blockFinIdx, finCongr_apply]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hL, hR])

/-- Two-step inductive upper bound `nandBeta k ≤ (7 / 4) ^ k` for all `k : Nat`. -/
theorem nandBeta_le_seven_fourths_pow (k : Nat) :
    nandBeta k ≤ (7 / 4 : ℚ) ^ k := by
  have hpair : ∀ m : Nat,
      nandBeta m ≤ (7 / 4 : ℚ) ^ m ∧ nandBeta (m + 1) ≤ (7 / 4 : ℚ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
        obtain ⟨hm0, hm1⟩ := ih
        refine ⟨hm1, ?_⟩
        have hrec : nandBeta (m + 2) = 2 * nandBeta m + (1 / 2 : ℚ) * nandBeta (m + 1) := by
          simp only [nandBeta_succ, nandAlpha_succ]; ring
        rw [hrec]
        have hp : (0 : ℚ) ≤ (7 / 4 : ℚ) ^ m := by positivity
        calc 2 * nandBeta m + (1 / 2 : ℚ) * nandBeta (m + 1)
            ≤ 2 * (7 / 4 : ℚ) ^ m + (1 / 2 : ℚ) * (7 / 4 : ℚ) ^ (m + 1) := by linarith
          _ = (7 / 4 : ℚ) ^ m * (23 / 8 : ℚ) := by rw [pow_succ]; ring
          _ ≤ (7 / 4 : ℚ) ^ m * (49 / 16 : ℚ) := by nlinarith
          _ = (7 / 4 : ℚ) ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
  exact (hpair k).1

/-- Exact geometric bound `nandGamma k ≤ 4 * 2 ^ k - 4 * (7 / 4) ^ k` for all `k : Nat`. -/
theorem nandGamma_le_closed :
    ∀ k : Nat, nandGamma k ≤ 4 * (2 : ℚ) ^ k - 4 * (7 / 4 : ℚ) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := nandGamma_le_closed k
      have hb := nandBeta_le_seven_fourths_pow k
      calc nandGamma (k + 1)
          = nandBeta k + 2 * nandGamma k := rfl
        _ ≤ (7 / 4 : ℚ) ^ k + 2 * (4 * (2 : ℚ) ^ k - 4 * (7 / 4 : ℚ) ^ k) := by linarith
        _ = 4 * (2 : ℚ) ^ (k + 1) - 4 * (7 / 4 : ℚ) ^ (k + 1) := by
            rw [pow_succ, pow_succ]; ring

/-- Strict `4 · 2^k` bound `nandGamma k < 4 * 2 ^ k` for every `k : Nat` (`[GJ16-E1]`). -/
theorem nandGamma_lt_four_mul_two_pow (k : Nat) :
    nandGamma k < 4 * (2 : ℚ) ^ k := by
  have h1 := nandGamma_le_closed k
  have hpos : (0 : ℚ) < 4 * (7 / 4 : ℚ) ^ k := by positivity
  linarith

/-- Exact counterexamples at `k = 1, 2, 3` (`[GJ16-E1]`): at `ε = 1 / 2^k`, the Lemma 6.1
hypothesis `nandGamma k * (1 / 2^k) ≤ nandBeta k / 4` fails for `k ∈ {1, 2, 3}`. -/
theorem nand_inv2k_fails_k1_k2_k3 :
    nandBeta 1 / 4 < nandGamma 1 / (2 : ℚ) ^ 1 ∧
    nandBeta 2 / 4 < nandGamma 2 / (2 : ℚ) ^ 2 ∧
    nandBeta 3 / 4 < nandGamma 3 / (2 : ℚ) ^ 3 := by
  dsimp only [nandBeta, nandGamma, nandTriple]
  norm_num

/-- Counterexample to the paper's loose `3^k` bound (`[GJ16-E1]`): `(3^k : ℚ) / 2^k > nandBeta k / 4`
for every `1 ≤ k ≤ 12`. -/
theorem gj16_three_pow_fails_le_12 :
    ∀ k : Nat, 1 ≤ k → k ≤ 12 → nandBeta k / 4 < (3 : ℚ) ^ k / (2 : ℚ) ^ k := by
  intro k hk1 hk12
  have h12 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
             k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [nandBeta, nandAlpha, nandTriple]; norm_num)

/-- **Sharp `k ≥ 4` Lemma 6.1 Threshold for `NAND^{∘k}` (`nandGamma_div_two_pow_le_quarter_beta`):**
For every `k ≥ 4`, `4 * nandGamma k ≤ 2 ^ k * nandBeta k` (equivalently
`nandGamma k / 2 ^ k ≤ nandBeta k / 4`), enabling `ε = 1 / 2 ^ k` in Lemma 6.1 (`[GJ16-E1]`). -/
theorem nandGamma_div_two_pow_le_quarter_beta :
    ∀ {k : Nat}, 4 ≤ k → 4 * nandGamma k ≤ (2 : ℚ) ^ k * nandBeta k ∧
      nandGamma k / (2 : ℚ) ^ k ≤ nandBeta k / 4 := by
  have hmul : ∀ m : Nat, 4 * nandGamma (m + 4) ≤ (2 : ℚ) ^ (m + 4) * nandBeta (m + 4) := by
    intro m
    induction m with
    | zero => dsimp only [nandGamma, nandBeta, nandTriple]; norm_num
    | succ m ih =>
        set k := m + 4
        have hk_pow : (4 : ℚ) ≤ (2 : ℚ) ^ k := by
          calc (4 : ℚ) ≤ (2 : ℚ) ^ 4 := by norm_num
            _ ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hb_pos : 0 < nandBeta k := (nandTriple_pos_nonneg k).2.1
        have hstep := (nandBeta_ratio_bounds k).2.2
        calc 4 * nandGamma (k + 1)
            = 4 * nandBeta k + 2 * (4 * nandGamma k) := by rw [nandGamma_succ]; ring
          _ ≤ (2 : ℚ) ^ k * nandBeta k + 2 * ((2 : ℚ) ^ k * nandBeta k) := by nlinarith
          _ = (2 : ℚ) ^ (k + 1) * ((3 / 2 : ℚ) * nandBeta k) := by rw [pow_succ]; ring
          _ ≤ (2 : ℚ) ^ (k + 1) * nandBeta (k + 1) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hm := hmul m
  refine ⟨hm, ?_⟩
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (m + 4) := by positivity
  rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℚ) < 4)]
  linarith

/-- Left-eigenvector lower bound `(5 / 6) * swAlpha ^ k ≤ (nandBeta k : ℝ)` (and in particular
`(3 / 4) * swAlpha ^ k ≤ (nandBeta k : ℝ)`) for every `k : Nat`. -/
theorem nandBeta_ge_swAlpha_pow (k : Nat) :
    (5 / 6 : ℝ) * swAlpha ^ k ≤ (nandBeta k : ℝ) ∧
    (3 / 4 : ℝ) * swAlpha ^ k ≤ (nandBeta k : ℝ) := by
  have heig : ∀ m : Nat,
      (nandAlpha m : ℝ) + swAlpha * (nandBeta m : ℝ) = (1 + swAlpha) * swAlpha ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        simp only [nandAlpha_succ, nandBeta_succ, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
          Rat.cast_ofNat]
        calc 2 * (nandBeta m : ℝ) + swAlpha * ((nandAlpha m : ℝ) + (nandBeta m : ℝ) / 2)
            = swAlpha * (nandAlpha m : ℝ) + ((1 / 2) * swAlpha + 2) * (nandBeta m : ℝ) := by ring
          _ = swAlpha * ((nandAlpha m : ℝ) + swAlpha * (nandBeta m : ℝ)) := by
              rw [← swAlpha_sq]; ring
          _ = (1 + swAlpha) * swAlpha ^ (m + 1) := by rw [ih, pow_succ]; ring
  have hrat_le : (nandAlpha k : ℝ) ≤ (3 / 2 : ℝ) * (nandBeta k : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr (nandBeta_ratio_bounds k).2.1
    push_cast at hq
    exact hq
  have hE := heig k
  have hbound : (1 + swAlpha) * swAlpha ^ k ≤ (3 / 2 + swAlpha) * (nandBeta k : ℝ) := by
    nlinarith
  have hα := swAlpha_gt_three_halves
  have hpow_nn : (0 : ℝ) ≤ swAlpha ^ k := pow_nonneg (le_of_lt swAlpha_pos) k
  have h56 : (5 / 6 : ℝ) * (3 / 2 + swAlpha) ≤ 1 + swAlpha := by linarith
  have hmain : (5 / 6 : ℝ) * swAlpha ^ k ≤ (nandBeta k : ℝ) := by
    have h1 : (5 / 6 : ℝ) * (3 / 2 + swAlpha) * swAlpha ^ k ≤
        (3 / 2 + swAlpha) * (nandBeta k : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h56 hpow_nn) hbound
    have hden_pos : (0 : ℝ) < 3 / 2 + swAlpha := by linarith
    nlinarith
  exact ⟨hmain, by nlinarith⟩

/-- **Göös–Jayram Theorem 2.1 (`gj16_thm2_1_nand_approx_deg`):**
For every `k : Nat`, every `0 ≤ ε ≤ 1 / 4` satisfying `(nandGamma k : ℝ) * ε ≤ (nandBeta k : ℝ) / 4`,
and every `d` with `HasApproxConicalDeg (nandEval k) ε d`, we have
`(nandBeta k : ℝ) / 5 ≤ (d : ℝ)` and `(1 / 6 : ℝ) * swAlpha ^ k ≤ (d : ℝ)`. -/
theorem gj16_thm2_1_nand_approx_deg {k d : Nat} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_quarter : ε ≤ 1 / 4)
    (hcε : (nandGamma k : ℝ) * ε ≤ (nandBeta k : ℝ) / 4)
    (happrox : HasApproxConicalDeg (nandEval k) ε d) :
    (nandBeta k : ℝ) / 5 ≤ (d : ℝ) ∧ (1 / 6 : ℝ) * swAlpha ^ k ≤ (d : ℝ) := by
  let certℝ := (gj16_nandEval_cert k).castField ℝ
  have hcert : NormedConicalDualCert (nandEval k)
      (nandAlpha k : ℝ) (nandBeta k : ℝ) 1 1 (nandGamma k : ℝ) := by
    simpa using certℝ
  have hlb := (gj16_lemma6_1_approx_deg_lb hcert hε0 hε_quarter hcε happrox).2
  have heig := (nandBeta_ge_swAlpha_pow k).1
  exact ⟨hlb, by linarith⟩

/-- **Göös–Jayram Theorem 2.1 at `ε ≤ 1 / 2^k` (`gj16_thm2_1_nand_inv2k`):**
For all `k ≥ 4` and `0 ≤ ε ≤ 1 / 2 ^ k`, every `ε`-approximate conical junta of width `≤ d` for
`nandEval k` (`N = 2 ^ k` variables) satisfies `(1 / 6) * swAlpha ^ k ≤ d` and
`(3 / 20) * swAlpha ^ k ≤ d` (`deg_{1/N}(NAND^{∘k}) = Ω(N^{log_2((1 + √33)/4)})`). -/
theorem gj16_thm2_1_nand_inv2k {k d : Nat} {ε : ℝ}
    (hk : 4 ≤ k) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (2 : ℝ) ^ k)
    (happrox : HasApproxConicalDeg (nandEval k) ε d) :
    (nandBeta k : ℝ) / 5 ≤ (d : ℝ) ∧
    (1 / 6 : ℝ) * swAlpha ^ k ≤ (d : ℝ) ∧
    (3 / 20 : ℝ) * swAlpha ^ k ≤ (d : ℝ) := by
  have hpow_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hε_q : ε ≤ 1 / 4 := by
    refine le_trans hε ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hgamma_nn : (0 : ℝ) ≤ (nandGamma k : ℝ) :=
    Rat.cast_nonneg.mpr (nandTriple_pos_nonneg k).2.2
  have hthresh : (nandGamma k : ℝ) / (2 : ℝ) ^ k ≤ (nandBeta k : ℝ) / 4 := by
    have hq := (nandGamma_div_two_pow_le_quarter_beta hk).2
    exact_mod_cast hq
  have hcε : (nandGamma k : ℝ) * ε ≤ (nandBeta k : ℝ) / 4 := by
    calc (nandGamma k : ℝ) * ε
        ≤ (nandGamma k : ℝ) * (1 / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hε hgamma_nn
      _ = (nandGamma k : ℝ) / (2 : ℝ) ^ k := by ring
      _ ≤ (nandBeta k : ℝ) / 4 := hthresh
  obtain ⟨h1, h2⟩ := gj16_thm2_1_nand_approx_deg hε0 hε_q hcε happrox
  have hpow_nn : (0 : ℝ) ≤ swAlpha ^ k := pow_nonneg (le_of_lt swAlpha_pos) k
  exact ⟨h1, h2, by linarith⟩

/-! ## Section 3: Table 1 `Maj_3^{∘1, 2, 3}` Certificates via 18-Point Pareto Compression -/

/-- Uniform ternary `Maj_3^{∘k}` tree evaluation on `3 ^ k` Boolean leaves (`k = 0` is `id1Fn`). -/
def maj3Eval : ∀ k : Nat, Assignment (3 ^ k) → Bool
  | 0, x => id1Fn x
  | k + 1, x =>
      let hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      composeFn maj3Fn (maj3Eval k) (fun idx => x (finCongr hpow idx))

/-- Explicit Boolean expansion of `maj3Fn` on `0, 1, 2 : Fin 3`. -/
theorem maj3Fn_eq (y : Assignment 3) :
    maj3Fn y = ((y 0 && y 1) || (y 1 && y 2) || (y 0 && y 2)) := rfl

/-- Self-duality of `maj3Fn`: `maj3Fn (negAssign y) = !(maj3Fn y)`. -/
theorem maj3Fn_negAssign (y : Assignment 3) : maj3Fn (negAssign y) = !(maj3Fn y) := by
  rw [maj3Fn_eq, maj3Fn_eq]
  dsimp only [negAssign]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> rfl

/-- Self-duality of `maj3Eval k`: `maj3Eval k (negAssign x) = !(maj3Eval k x)` for all `k`. -/
theorem maj3Eval_negAssign :
    ∀ (k : Nat) (x : Assignment (3 ^ k)), maj3Eval k (negAssign x) = !(maj3Eval k x)
  | 0, x => by dsimp only [maj3Eval, id1Fn, negAssign]
  | k + 1, x => by
      let hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      change composeFn maj3Fn (maj3Eval k) (fun idx => (negAssign x) (finCongr hpow idx)) =
        !(composeFn maj3Fn (maj3Eval k) (fun idx => x (finCongr hpow idx)))
      dsimp only [composeFn]
      have hsub : (fun j : Fin 3 =>
            maj3Eval k (splitBlocks (fun idx => (negAssign x) (finCongr hpow idx)) j)) =
          negAssign (fun j : Fin 3 =>
            maj3Eval k (splitBlocks (fun idx => x (finCongr hpow idx)) j)) := by
        funext j
        have hblk : splitBlocks (fun idx => (negAssign x) (finCongr hpow idx)) j =
            negAssign (splitBlocks (fun idx => x (finCongr hpow idx)) j) := rfl
        rw [hblk, maj3Eval_negAssign k]
        rfl
      rw [hsub, maj3Fn_negAssign]

/-- `3`-block product `(μ₀ ⊗ μ₁ ⊗ μ₂)(x) := μ₀(x_0) · μ₁(x_1) · μ₂(x_2)` on `Assignment (3 * m)`. -/
def blockProd3 {m : Nat} (μ₀ μ₁ μ₂ : Assignment m → ℚ) (x : Assignment (3 * m)) : ℚ :=
  μ₀ (splitBlocks x 0) * μ₁ (splitBlocks x 1) * μ₂ (splitBlocks x 2)

/-- `S₃`-symmetrized `3`-block distribution averaging `blockProd3` over all `6` permutations of
`(μ₀, μ₁, μ₂)` on `Assignment (3 * m)`. -/
def symmBlock3 {m : Nat} (μ₀ μ₁ μ₂ : Assignment m → ℚ) (x : Assignment (3 * m)) : ℚ :=
  (blockProd3 μ₀ μ₁ μ₂ x + blockProd3 μ₀ μ₂ μ₁ x +
   blockProd3 μ₁ μ₀ μ₂ x + blockProd3 μ₁ μ₂ μ₀ x +
   blockProd3 μ₂ μ₀ μ₁ x + blockProd3 μ₂ μ₁ μ₀ x) / 6

private theorem blockProd3_sum {m : Nat} (μ₀ μ₁ μ₂ : Assignment m → ℚ) :
    (∑ x : Assignment (3 * m), blockProd3 μ₀ μ₁ μ₂ x) =
      (∑ u : Assignment m, μ₀ u) * (∑ u : Assignment m, μ₁ u) * (∑ u : Assignment m, μ₂ u) := by
  let f : Fin 3 → Assignment m → ℚ := fun i => match i.val with | 0 => μ₀ | 1 => μ₁ | _ => μ₂
  have hpt : ∀ x : Assignment (3 * m),
      blockProd3 μ₀ μ₁ μ₂ x = ∏ i : Fin 3, f i (splitBlocks x i) := fun x => by
    have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hu, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [blockProd3, f, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  simp only [hpt]
  rw [Fintype.sum_equiv (blocksEquiv 3 m)
    (fun x => ∏ i : Fin 3, f i (splitBlocks x i))
    (fun xs : Fin 3 → Assignment m => ∏ i : Fin 3, f i (xs i)) (fun _ => rfl)]
  rw [← Fintype.prod_sum]
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private theorem blockProd3_dot_cube {m : Nat} (μ₀ μ₁ μ₂ : Assignment m → ℚ)
    (C : Cube (3 * m)) :
    dotAssign (blockProd3 μ₀ μ₁ μ₂) (C.ind ℚ) =
      dotAssign μ₀ ((sliceCube C 0).ind ℚ) *
      dotAssign μ₁ ((sliceCube C 1).ind ℚ) *
      dotAssign μ₂ ((sliceCube C 2).ind ℚ) := by
  simp only [dotAssign_eq_sum]
  have hpt : ∀ x : Assignment (3 * m),
      blockProd3 μ₀ μ₁ μ₂ x * C.ind ℚ x =
      blockProd3 (fun u => μ₀ u * (sliceCube C 0).ind ℚ u)
        (fun u => μ₁ u * (sliceCube C 1).ind ℚ u)
        (fun u => μ₂ u * (sliceCube C 2).ind ℚ u) x := fun x => by
    rw [sliceCube_ind_prod]
    have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hu, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [blockProd3]; ring
  simp only [hpt]
  exact blockProd3_sum _ _ _

/-- Key structural properties of `symmBlock3`: nonnegativity, unit sum, `ℓ₁` norm `1`, negation
pushforward, composed `Maj₃` support, and exact `Cube (3 * m)` slice factorization. -/
theorem symmBlock3_props {m : Nat} {μ₀ μ₁ μ₂ : Assignment m → ℚ}
    (hnn₀ : ∀ u, 0 ≤ μ₀ u) (hnn₁ : ∀ u, 0 ≤ μ₁ u) (hnn₂ : ∀ u, 0 ≤ μ₂ u)
    (hsum₀ : (∑ u, μ₀ u) = 1) (hsum₁ : (∑ u, μ₁ u) = 1) (hsum₂ : (∑ u, μ₂ u) = 1) :
    (∀ x, 0 ≤ symmBlock3 μ₀ μ₁ μ₂ x) ∧
    (∑ x, symmBlock3 μ₀ μ₁ μ₂ x) = 1 ∧
    l1NormAssign (symmBlock3 μ₀ μ₁ μ₂) = 1 ∧
    (∀ x, symmBlock3 μ₀ μ₁ μ₂ (negAssign x) =
      symmBlock3 (fun u => μ₀ (negAssign u)) (fun u => μ₁ (negAssign u))
        (fun u => μ₂ (negAssign u)) x) ∧
    (∀ C : Cube (3 * m), dotAssign (symmBlock3 μ₀ μ₁ μ₂) (C.ind ℚ) =
      let c0 := (sliceCube C 0).ind ℚ
      let c1 := (sliceCube C 1).ind ℚ
      let c2 := (sliceCube C 2).ind ℚ
      (dotAssign μ₀ c0 * dotAssign μ₁ c1 * dotAssign μ₂ c2 +
       dotAssign μ₀ c0 * dotAssign μ₂ c1 * dotAssign μ₁ c2 +
       dotAssign μ₁ c0 * dotAssign μ₀ c1 * dotAssign μ₂ c2 +
       dotAssign μ₁ c0 * dotAssign μ₂ c1 * dotAssign μ₀ c2 +
       dotAssign μ₂ c0 * dotAssign μ₀ c1 * dotAssign μ₁ c2 +
       dotAssign μ₂ c0 * dotAssign μ₁ c1 * dotAssign μ₀ c2) / 6) := by
  have hbp_nn : ∀ (a b c : Assignment m → ℚ),
      (∀ u, 0 ≤ a u) → (∀ u, 0 ≤ b u) → (∀ u, 0 ≤ c u) → ∀ x, 0 ≤ blockProd3 a b c x :=
    fun a b c ha hb hc x => mul_nonneg (mul_nonneg (ha _) (hb _)) (hc _)
  have hnn : ∀ x, 0 ≤ symmBlock3 μ₀ μ₁ μ₂ x := fun x => by
    dsimp only [symmBlock3]
    have h0 := hbp_nn μ₀ μ₁ μ₂ hnn₀ hnn₁ hnn₂ x
    have h1 := hbp_nn μ₀ μ₂ μ₁ hnn₀ hnn₂ hnn₁ x
    have h2 := hbp_nn μ₁ μ₀ μ₂ hnn₁ hnn₀ hnn₂ x
    have h3 := hbp_nn μ₁ μ₂ μ₀ hnn₁ hnn₂ hnn₀ x
    have h4 := hbp_nn μ₂ μ₀ μ₁ hnn₂ hnn₀ hnn₁ x
    have h5 := hbp_nn μ₂ μ₁ μ₀ hnn₂ hnn₁ hnn₀ x
    linarith
  have hsum : (∑ x, symmBlock3 μ₀ μ₁ μ₂ x) = 1 := by
    dsimp only [symmBlock3]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, blockProd3_sum,
      hsum₀, hsum₁, hsum₂]
    norm_num
  refine ⟨hnn, hsum, ?_, fun x => rfl, fun C => ?_⟩
  · rw [l1NormAssign_eq_sum]
    have habs : ∀ x, |symmBlock3 μ₀ μ₁ μ₂ x| = symmBlock3 μ₀ μ₁ μ₂ x :=
      fun x => abs_of_nonneg (hnn x)
    simp only [habs, hsum]
  · simp only [dotAssign_eq_sum]
    have hlin : ∀ x : Assignment (3 * m),
        symmBlock3 μ₀ μ₁ μ₂ x * C.ind ℚ x =
        (blockProd3 μ₀ μ₁ μ₂ x * C.ind ℚ x + blockProd3 μ₀ μ₂ μ₁ x * C.ind ℚ x +
         blockProd3 μ₁ μ₀ μ₂ x * C.ind ℚ x + blockProd3 μ₁ μ₂ μ₀ x * C.ind ℚ x +
         blockProd3 μ₂ μ₀ μ₁ x * C.ind ℚ x + blockProd3 μ₂ μ₁ μ₀ x * C.ind ℚ x) / 6 :=
      fun x => by dsimp only [symmBlock3]; ring
    simp only [hlin, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    simp only [← dotAssign_eq_sum, blockProd3_dot_cube]

/-- Support transfer for `symmBlock3` under `composeFn maj3Fn g`. -/
theorem symmBlock3_support_maj3 {m : Nat} {g : Assignment m → Bool}
    {μ₀ μ₁ μ₂ : Assignment m → ℚ} {b₀ b₁ b₂ : Bool}
    (hs₀ : ∀ u, g u ≠ b₀ → μ₀ u = 0)
    (hs₁ : ∀ u, g u ≠ b₁ → μ₁ u = 0)
    (hs₂ : ∀ u, g u ≠ b₂ → μ₂ u = 0)
    (hmaj : ((b₀ && b₁) || (b₁ && b₂) || (b₀ && b₂)) = true) :
    ∀ x : Assignment (3 * m), composeFn maj3Fn g x ≠ true → symmBlock3 μ₀ μ₁ μ₂ x = 0 := by
  intro x hx
  have hbp : ∀ (a b c : Assignment m → ℚ) (va vb vc : Bool),
      (∀ u, g u ≠ va → a u = 0) → (∀ u, g u ≠ vb → b u = 0) → (∀ u, g u ≠ vc → c u = 0) →
      ((va && vb) || (vb && vc) || (va && vc)) = true → blockProd3 a b c x = 0 := by
    intro a b c va vb vc ha hb hc hmv
    by_cases h0 : g (splitBlocks x 0) = va
    · by_cases h1 : g (splitBlocks x 1) = vb
      · by_cases h2 : g (splitBlocks x 2) = vc
        · exfalso; apply hx
          dsimp only [composeFn]
          rw [maj3Fn_eq, h0, h1, h2]; exact hmv
        · dsimp only [blockProd3]; rw [hc _ h2]; ring
      · dsimp only [blockProd3]; rw [hb _ h1]; ring
    · dsimp only [blockProd3]; rw [ha _ h0]; ring
  have hm021 : ((b₀ && b₂) || (b₂ && b₁) || (b₀ && b₁)) = true := by
    revert hmaj; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  have hm102 : ((b₁ && b₀) || (b₀ && b₂) || (b₁ && b₂)) = true := by
    revert hmaj; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  have hm120 : ((b₁ && b₂) || (b₂ && b₀) || (b₁ && b₀)) = true := by
    revert hmaj; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  have hm201 : ((b₂ && b₀) || (b₀ && b₁) || (b₂ && b₁)) = true := by
    revert hmaj; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  have hm210 : ((b₂ && b₁) || (b₁ && b₀) || (b₂ && b₀)) = true := by
    revert hmaj; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  dsimp only [symmBlock3]
  rw [hbp μ₀ μ₁ μ₂ b₀ b₁ b₂ hs₀ hs₁ hs₂ hmaj,
      hbp μ₀ μ₂ μ₁ b₀ b₂ b₁ hs₀ hs₂ hs₁ hm021,
      hbp μ₁ μ₀ μ₂ b₁ b₀ b₂ hs₁ hs₀ hs₂ hm102,
      hbp μ₁ μ₂ μ₀ b₁ b₂ b₀ hs₁ hs₂ hs₀ hm120,
      hbp μ₂ μ₀ μ₁ b₂ b₀ b₁ hs₂ hs₀ hs₁ hm201,
      hbp μ₂ μ₁ μ₀ b₂ b₁ b₀ hs₂ hs₁ hs₀ hm210]
  norm_num

/-- Hamming weight `0..3` of a `3`-bit assignment `y : Assignment 3`. -/
def wt3 (y : Assignment 3) : Nat :=
  (if y 0 then 1 else 0) + (if y 1 then 1 else 0) + (if y 2 then 1 else 0)

/-- Uniform probability distribution on the `3`-bit Hamming-weight slice `{y : wt3 y = h}`
(`h ∈ {0, 1, 2, 3}`). -/
def unifWt3 (h : Nat) (y : Assignment 3) : ℚ :=
  if wt3 y = h then (if h = 1 ∨ h = 2 then (1 / 3 : ℚ) else 1) else 0

private def mkAssign3 (b0 b1 b2 : Bool) : Assignment 3 :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2

private theorem sum_assign3 {F : Type} [AddCommMonoid F] (g : Assignment 3 → F) :
    (∑ y : Assignment 3, g y) =
      g (mkAssign3 false false false) + g (mkAssign3 false false true) +
      g (mkAssign3 false true false) + g (mkAssign3 false true true) +
      g (mkAssign3 true false false) + g (mkAssign3 true false true) +
      g (mkAssign3 true true false) + g (mkAssign3 true true true) := by
  let e : (Bool × Bool × Bool) ≃ Assignment 3 :=
    { toFun := fun ⟨b0, b1, b2⟩ => mkAssign3 b0 b1 b2
      invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun ⟨b0, b1, b2⟩ => rfl
      right_inv := fun y => by
        funext ⟨k, hk⟩
        match k with | 0 => rfl | 1 => rfl | 2 => rfl | k + 3 => omega }
  rw [← Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl)]
  have hb : ∀ f : Bool → F, (∑ b : Bool, f b) = f false + f true := fun f => by
    have hu : (univ : Finset Bool) = {false, true} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fintype.sum_prod_type, hb, e, Equiv.coe_fn_mk, add_assoc]

/-- Basic probability, negation, and `Maj₃`-support properties of `unifWt3 h`. -/
theorem unifWt3_props (h : Nat) (hh : h ≤ 3) :
    (∀ y, 0 ≤ unifWt3 h y) ∧
    (∑ y, unifWt3 h y) = 1 ∧
    (∀ y, unifWt3 h (negAssign y) = unifWt3 (3 - h) y) ∧
    (∀ y, maj3Fn y ≠ decide (2 ≤ h) → unifWt3 h y = 0) := by
  have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  refine ⟨fun y => ?_, ?_, fun y => ?_, fun y hy => ?_⟩
  · dsimp only [unifWt3]; split_ifs <;> norm_num
  · rw [sum_assign3]
    rcases hcases with rfl | rfl | rfl | rfl <;>
      (simp only [unifWt3, wt3, mkAssign3, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
  · rcases hcases with rfl | rfl | rfl | rfl <;>
      (dsimp only [unifWt3, wt3, negAssign];
       rcases bool_cases (y 0) with h0 | h0 <;>
         rcases bool_cases (y 1) with h1 | h1 <;>
         rcases bool_cases (y 2) with h2 | h2 <;>
         (simp only [h0, h1, h2]; norm_num))
  · rw [maj3Fn_eq] at hy
    rcases hcases with rfl | rfl | rfl | rfl <;>
      (rcases bool_cases (y 0) with h0 | h0 <;>
         rcases bool_cases (y 1) with h1 | h1 <;>
         rcases bool_cases (y 2) with h2 | h2 <;>
         simp [unifWt3, wt3, h0, h1, h2] at hy ⊢)

/-- Scaled integer conditional acceptance `3 · ⟨unifWt3 h, C⟩ ∈ {0, 1, 2, 3}` for a 3-bit pattern
with `z0` zero-literals and `z1` one-literals (`z0 + z1 ≤ 3`, `h ∈ {0, 1, 2, 3}`). -/
def q3Scaled (z0 z1 h : Nat) : Int :=
  if h = 0 then (if z1 = 0 then 3 else 0)
  else if h = 1 then (if z1 = 0 then 3 - (z0 : Int) else if z1 = 1 then 1 else 0)
  else if h = 2 then (if z0 = 0 then 3 - (z1 : Int) else if z0 = 1 then 1 else 0)
  else if z0 = 0 then 3 else 0

/-- The `10` feasible literal-count pairs `(z0, z1)` with `z0 + z1 ≤ 3` for a `3`-bit conjunction. -/
def pats3 : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)]

/-- Literal counts `(zerosCount3, onesCount3)` of any `C : Cube 3` belong to `pats3` and sum to `C.width`. -/
theorem cube3_counts_mem_pats3 (C : Cube 3) :
    (zerosCount3 C.toPat, onesCount3 C.toPat) ∈ pats3 ∧
    C.width = zerosCount3 C.toPat + onesCount3 C.toPat := by
  rw [← C.toPat_width]
  dsimp only [zerosCount3, onesCount3, PatCube.width]
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [Finset.card_filter, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rcases h0 : C.toPat 0 with _ | ⟨_ | _⟩ <;>
  rcases h1 : C.toPat 1 with _ | ⟨_ | _⟩ <;>
  rcases h2 : C.toPat 2 with _ | ⟨_ | _⟩ <;>
  decide

private def optMatch3 (o : Option Bool) (b : Bool) : Bool :=
  match o with | none => true | some v => b == v

private def term3Int (h : Nat) (o0 o1 o2 : Option Bool) (b0 b1 b2 : Bool) : Int :=
  let w := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)
  if w = h then
    (if h = 1 ∨ h = 2 then (1 : Int) else 3) *
      (if optMatch3 o0 b0 && optMatch3 o1 b1 && optMatch3 o2 b2 then 1 else 0)
  else 0

private def sumTerm3Int (h : Nat) (o0 o1 o2 : Option Bool) : Int :=
  term3Int h o0 o1 o2 false false false + term3Int h o0 o1 o2 false false true +
  term3Int h o0 o1 o2 false true false + term3Int h o0 o1 o2 false true true +
  term3Int h o0 o1 o2 true false false + term3Int h o0 o1 o2 true false true +
  term3Int h o0 o1 o2 true true false + term3Int h o0 o1 o2 true true true

private theorem sumTerm3Int_eq_q3Scaled :
    ∀ h : Nat, h ≤ 3 → ∀ o0 o1 o2 : Option Bool,
      sumTerm3Int h o0 o1 o2 =
        q3Scaled
          ((if o0 == some false then 1 else 0) + (if o1 == some false then 1 else 0) +
            (if o2 == some false then 1 else 0))
          ((if o0 == some true then 1 else 0) + (if o1 == some true then 1 else 0) +
            (if o2 == some true then 1 else 0)) h := by
  intro h hh o0 o1 o2
  have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    rcases o0 with _ | ⟨_ | _⟩ <;>
    rcases o1 with _ | ⟨_ | _⟩ <;>
    rcases o2 with _ | ⟨_ | _⟩ <;>
    decide

/-- Exact inner product `⟨unifWt3 h, C⟩ = q3Scaled z0 z1 h / 3` on any `3`-bit conjunction `C`. -/
theorem dotAssign_unifWt3_eq (h : Nat) (hh : h ≤ 3) (C : Cube 3) :
    dotAssign (unifWt3 h) (C.ind ℚ) =
      (q3Scaled (zerosCount3 C.toPat) (onesCount3 C.toPat) h : ℚ) / 3 := by
  rw [dotAssign_eq_sum, sum_assign3]
  have hterm : ∀ b0 b1 b2 : Bool,
      unifWt3 h (mkAssign3 b0 b1 b2) * C.ind ℚ (mkAssign3 b0 b1 b2) =
        (term3Int h (C.toPat 0) (C.toPat 1) (C.toPat 2) b0 b1 b2 : ℚ) / 3 := by
    intro b0 b1 b2
    have hm : C.toPat.mem (mkAssign3 b0 b1 b2) =
        (optMatch3 (C.toPat 0) b0 && optMatch3 (C.toPat 1) b1 && optMatch3 (C.toPat 2) b2) := by
      dsimp only [PatCube.mem, optMatch3]
      have hfr : List.finRange 3 = [0, 1, 2] := by decide
      rw [hfr]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
      rfl
    dsimp only [Cube.ind, unifWt3, term3Int]
    rw [← C.toPat_mem, hm]
    have hw : wt3 (mkAssign3 b0 b1 b2) =
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) := rfl
    rw [hw]
    set W := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)
    set M := optMatch3 (C.toPat 0) b0 && optMatch3 (C.toPat 1) b1 && optMatch3 (C.toPat 2) b2
    by_cases hW : W = h <;> by_cases h12 : h = 1 ∨ h = 2 <;> by_cases hM : M = true <;>
      (simp [hW, h12, hM]; try norm_num)
  simp only [hterm]
  have hsum : (sumTerm3Int h (C.toPat 0) (C.toPat 1) (C.toPat 2) : ℚ) / 3 =
      (q3Scaled (zerosCount3 C.toPat) (onesCount3 C.toPat) h : ℚ) / 3 := by
    rw [sumTerm3Int_eq_q3Scaled h hh (C.toPat 0) (C.toPat 1) (C.toPat 2)]
    rfl
  rw [← hsum]
  dsimp only [sumTerm3Int]
  push_cast
  ring

/-- **Göös–Jayram Table 1 / Figure 3 Certificate for `Maj_3^{∘1}` (`gj16_table1_maj3_1_cert`):**
`maj3Eval 1` admits an explicit `(5 / 2, 5 / 2; 1, 1; 1)`-certificate over `ℚ`. -/
noncomputable def gj16_table1_maj3_1_cert :
    NormedConicalDualCert (maj3Eval 1) (5 / 2 : ℚ) (5 / 2) 1 1 1 :=
  let cert3 : NormedConicalDualCert maj3Fn (5 / 2 : ℚ) (5 / 2) 1 1 1 :=
    NormedConicalDualCert.ofSelfDual maj3Fn_negAssign
      (unifWt3 2)
      (fun y => (1 / 2 : ℚ) * unifWt3 2 y - (1 / 2 : ℚ) * unifWt3 3 y)
      (5 / 2) 1 1 (by norm_num) (by norm_num) (by norm_num)
      ⟨(unifWt3_props 2 (by omega)).1, (unifWt3_props 2 (by omega)).2.1,
       (unifWt3_props 2 (by omega)).2.2.2⟩
      (by
        dsimp only [IsBalanced]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, (unifWt3_props 2 (by omega)).2.1, (unifWt3_props 3 (by omega)).2.1]
        norm_num)
      (fun y hy => by
        rw [(unifWt3_props 2 (by omega)).2.2.2 y hy,
            (unifWt3_props 3 (by omega)).2.2.2 y hy]
        norm_num)
      (fun C => by
        dsimp only [adegDistCube]
        rw [Cube.weightedWidth_one_one]
        obtain ⟨hmem, hw⟩ := cube3_counts_mem_pats3 C
        have hneg : (fun z => (5 / 2 : ℚ) * (unifWt3 2 z - unifWt3 2 (negAssign z))) =
            (fun z => (5 / 2 : ℚ) * unifWt3 2 z - (5 / 2 : ℚ) * unifWt3 1 z) := by
          funext z; rw [(unifWt3_props 2 (by omega)).2.2.1 z]; ring
        have hlin : ∀ (c₁ c₂ : ℚ) (g₁ g₂ : Assignment 3 → ℚ),
            dotAssign (fun z => c₁ * g₁ z - c₂ * g₂ z) (C.ind ℚ) =
            c₁ * dotAssign g₁ (C.ind ℚ) - c₂ * dotAssign g₂ (C.ind ℚ) := fun c₁ c₂ g₁ g₂ => by
          simp only [dotAssign_eq_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hneg, hlin, hlin, dotAssign_unifWt3_eq 2 (by omega), dotAssign_unifWt3_eq 1 (by omega),
          dotAssign_unifWt3_eq 3 (by omega), hw]
        have hcheck : pats3.all (fun p =>
            let q1 := q3Scaled p.1 p.2 1
            let q2 := q3Scaled p.1 p.2 2
            let q3 := q3Scaled p.1 p.2 3
            decide (max (5 * (q2 - q1)) 0 + (q2 - q3) ≤ 2 * ((p.1 + p.2 : Nat) : Int) * q2)) =
            true := by decide
        have hp := of_decide_eq_true ((List.all_eq_true.mp hcheck) _ hmem)
        obtain ⟨hp1, hp2⟩ := max_zero_add_le_iff.mp hp
        have hp1Q := Int.cast_le (R := ℚ).mpr hp1
        have hp2Q := Int.cast_le (R := ℚ).mpr hp2
        push_cast at hp1Q hp2Q ⊢
        rw [posPart_add_le_iff]
        exact ⟨by linarith, by linarith⟩)
      (by
        rw [l1NormAssign_eq_sum]
        calc ∑ y : Assignment 3, |(1 / 2 : ℚ) * unifWt3 2 y - (1 / 2 : ℚ) * unifWt3 3 y|
            ≤ ∑ y : Assignment 3, ((1 / 2 : ℚ) * unifWt3 2 y + (1 / 2 : ℚ) * unifWt3 3 y) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have h2 := (unifWt3_props 2 (by omega)).1 y
              have h3 := (unifWt3_props 3 (by omega)).1 y
              exact abs_sub_le_add_of_nonneg (by linarith) (by linarith)
          _ = 1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                (unifWt3_props 2 (by omega)).2.1, (unifWt3_props 3 (by omega)).2.1]
              norm_num)
  cert3.reindex (Equiv.refl (Fin 3)) (fun x => by
    dsimp only [maj3Eval, composeFn, id1Fn, splitBlocks, blockFinIdx, finCongr_apply]
    rfl)

/-- Integer `S₃`-symmetrized product `S_M(a, b, c) ∈ {0 .. 162}` for a 3-block middle gate
`M = (p₀, p₁, p₂) ∈ pats3^3`. -/
def midGateS (p0 p1 p2 : Nat × Nat) (a b c : Nat) : Int :=
  let q0 := q3Scaled p0.1 p0.2
  let q1 := q3Scaled p1.1 p1.2
  let q2 := q3Scaled p2.1 p2.2
  q0 a * q1 b * q2 c + q0 a * q2 b * q1 c +
  q1 a * q0 b * q2 c + q1 a * q2 b * q0 c +
  q2 a * q0 b * q1 c + q2 a * q1 b * q0 c

/-- Factorization of `⟨symmBlock3 (unifWt3 a) (unifWt3 b) (unifWt3 c), C⟩` on `C : Cube (3 * 3)`. -/
theorem dotAssign_symm_unifWt3 (a b c : Nat) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (C : Cube (3 * 3)) :
    dotAssign (symmBlock3 (unifWt3 a) (unifWt3 b) (unifWt3 c)) (C.ind ℚ) =
      (midGateS (zerosCount3 (sliceCube (n := 3) (m := 3) C 0).toPat,
                  onesCount3 (sliceCube (n := 3) (m := 3) C 0).toPat)
                (zerosCount3 (sliceCube (n := 3) (m := 3) C 1).toPat,
                  onesCount3 (sliceCube (n := 3) (m := 3) C 1).toPat)
                (zerosCount3 (sliceCube (n := 3) (m := 3) C 2).toPat,
                  onesCount3 (sliceCube (n := 3) (m := 3) C 2).toPat) a b c : ℚ) /
        162 := by
  have h := (symmBlock3_props (unifWt3_props a ha).1 (unifWt3_props b hb).1 (unifWt3_props c hc).1
    (unifWt3_props a ha).2.1 (unifWt3_props b hb).2.1 (unifWt3_props c hc).2.1).2.2.2.2 C
  dsimp only at h
  rw [h, dotAssign_unifWt3_eq a ha, dotAssign_unifWt3_eq b hb, dotAssign_unifWt3_eq c hc,
    dotAssign_unifWt3_eq a ha, dotAssign_unifWt3_eq b hb, dotAssign_unifWt3_eq c hc,
    dotAssign_unifWt3_eq a ha, dotAssign_unifWt3_eq b hb, dotAssign_unifWt3_eq c hc]
  dsimp only [midGateS]
  push_cast
  ring

/-- Kernel `decide` check of all `10^3 = 1,000` reduced block triples for `Maj_3^{∘2}`. -/
theorem maj3_2_triple_check :
    (pats3.all fun p0 => pats3.all fun p1 => pats3.all fun p2 =>
      let s122 := midGateS p0 p1 p2 1 2 2
      let s112 := midGateS p0 p1 p2 1 1 2
      let s022 := midGateS p0 p1 p2 0 2 2
      let s123 := midGateS p0 p1 p2 1 2 3
      let s222 := midGateS p0 p1 p2 2 2 2
      let w : Int := ((p0.1 + p0.2) + (p1.1 + p1.2) + (p2.1 + p2.2) : Nat)
      decide (max (20 * (s122 - s112)) 0 + (7 * s122 - s022 - 2 * s123 - 4 * s222) ≤
        3 * w * s122)) = true := by decide

/-- **Göös–Jayram Table 1 Certificate for `Maj_3^{∘2}` (`gj16_table1_maj3_2_cert`):**
`maj3Eval 2` (`9` variables) admits an explicit `(20 / 3, 20 / 3; 1, 1; 14 / 3)`-certificate
over `ℚ`, verified across all `10^3 = 1,000` reduced block-pattern triples via kernel `decide`. -/
noncomputable def gj16_table1_maj3_2_cert :
    NormedConicalDualCert (maj3Eval 2) (20 / 3 : ℚ) (20 / 3) 1 1 (14 / 3) :=
  let g112 := symmBlock3 (unifWt3 1) (unifWt3 1) (unifWt3 2)
  let g122 := symmBlock3 (unifWt3 1) (unifWt3 2) (unifWt3 2)
  let g022 := symmBlock3 (unifWt3 0) (unifWt3 2) (unifWt3 2)
  let g123 := symmBlock3 (unifWt3 1) (unifWt3 2) (unifWt3 3)
  let g222 := symmBlock3 (unifWt3 2) (unifWt3 2) (unifWt3 2)
  let f2 := composeFn maj3Fn maj3Fn
  have hsd2 : ∀ x : Assignment (3 * 3), f2 (negAssign x) = !(f2 x) := fun x => by
    dsimp only [f2, composeFn]
    have h1 : (fun i : Fin 3 => maj3Fn (splitBlocks (n := 3) (m := 3) (negAssign x) i)) =
        negAssign (fun i : Fin 3 => maj3Fn (splitBlocks (n := 3) (m := 3) x i)) := by
      funext i
      have hb : splitBlocks (n := 3) (m := 3) (negAssign x) i =
          negAssign (splitBlocks (n := 3) (m := 3) x i) := rfl
      rw [hb, maj3Fn_negAssign]; rfl
    rw [h1, maj3Fn_negAssign]
  have hu0 := unifWt3_props 0 (by omega)
  have hu1 := unifWt3_props 1 (by omega)
  have hu2 := unifWt3_props 2 (by omega)
  have hu3 := unifWt3_props 3 (by omega)
  have hp122 := symmBlock3_props hu1.1 hu2.1 hu2.1 hu1.2.1 hu2.2.1 hu2.2.1
  have hp022 := symmBlock3_props hu0.1 hu2.1 hu2.1 hu0.2.1 hu2.2.1 hu2.2.1
  have hp123 := symmBlock3_props hu1.1 hu2.1 hu3.1 hu1.2.1 hu2.2.1 hu3.2.1
  have hp222 := symmBlock3_props hu2.1 hu2.1 hu2.1 hu2.2.1 hu2.2.1 hu2.2.1
  have hs122 : ∀ x, f2 x ≠ true → g122 x = 0 :=
    symmBlock3_support_maj3 hu1.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  have hs022 : ∀ x, f2 x ≠ true → g022 x = 0 :=
    symmBlock3_support_maj3 hu0.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  have hs123 : ∀ x, f2 x ≠ true → g123 x = 0 :=
    symmBlock3_support_maj3 hu1.2.2.2 hu2.2.2.2 hu3.2.2.2 (by decide)
  have hs222 : ∀ x, f2 x ≠ true → g222 x = 0 :=
    symmBlock3_support_maj3 hu2.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  let ΨHat₁ : Assignment (3 * 3) → ℚ := fun x =>
    (7 / 3 : ℚ) * g122 x - (1 / 3 : ℚ) * g022 x - (2 / 3 : ℚ) * g123 x - (4 / 3 : ℚ) * g222 x
  let cert9 : NormedConicalDualCert f2 (20 / 3 : ℚ) (20 / 3) 1 1 (14 / 3) :=
    NormedConicalDualCert.ofSelfDual hsd2 g122 ΨHat₁ (20 / 3) 1 (14 / 3)
      (by norm_num) (by norm_num) (by norm_num)
      ⟨hp122.1, hp122.2.1, hs122⟩
      (by
        dsimp only [IsBalanced, ΨHat₁, g122, g022, g123, g222]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, hp122.2.1, hp022.2.1, hp123.2.1, hp222.2.1]
        norm_num)
      (fun x hx => by
        dsimp only [ΨHat₁]
        rw [hs122 x hx, hs022 x hx, hs123 x hx, hs222 x hx]; norm_num)
      (fun C => by
        dsimp only [adegDistCube]
        rw [Cube.weightedWidth_one_one]
        have hneg : ∀ x, g122 (negAssign x) = g112 x := fun x => by
          have h := hp122.2.2.2.1 x
          simp only [hu1.2.2.1, hu2.2.2.1] at h
          dsimp only [g122, g112]; rw [h]; dsimp only [symmBlock3]; ring
        have hdot1 : dotAssign (fun z => (20 / 3 : ℚ) * (g122 z - g122 (negAssign z))) (C.ind ℚ) =
            (20 / 3 : ℚ) * dotAssign g122 (C.ind ℚ) - (20 / 3 : ℚ) * dotAssign g112 (C.ind ℚ) := by
          simp only [hneg, dotAssign_eq_sum, mul_sub, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum]
        have hdot2 : dotAssign ΨHat₁ (C.ind ℚ) =
            (7 / 3 : ℚ) * dotAssign g122 (C.ind ℚ) - (1 / 3 : ℚ) * dotAssign g022 (C.ind ℚ) -
            (2 / 3 : ℚ) * dotAssign g123 (C.ind ℚ) - (4 / 3 : ℚ) * dotAssign g222 (C.ind ℚ) := by
          dsimp only [ΨHat₁]
          simp only [dotAssign_eq_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hdot1, hdot2]
        dsimp only [g122, g112, g022, g123, g222]
        rw [dotAssign_symm_unifWt3 1 2 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 1 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 0 2 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 2 3 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 2 2 2 (by omega) (by omega) (by omega)]
        obtain ⟨hm0, hw0⟩ := cube3_counts_mem_pats3 (sliceCube (n := 3) (m := 3) C 0)
        obtain ⟨hm1, hw1⟩ := cube3_counts_mem_pats3 (sliceCube (n := 3) (m := 3) C 1)
        obtain ⟨hm2, hw2⟩ := cube3_counts_mem_pats3 (sliceCube (n := 3) (m := 3) C 2)
        have hCw : C.width =
            (zerosCount3 (sliceCube (n := 3) (m := 3) C 0).toPat +
              onesCount3 (sliceCube (n := 3) (m := 3) C 0).toPat) +
            (zerosCount3 (sliceCube (n := 3) (m := 3) C 1).toPat +
              onesCount3 (sliceCube (n := 3) (m := 3) C 1).toPat) +
            (zerosCount3 (sliceCube (n := 3) (m := 3) C 2).toPat +
              onesCount3 (sliceCube (n := 3) (m := 3) C 2).toPat) := by
          have hs := sliceCube_width_sum (n := 3) (m := 3) C
          have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
          rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at hs
          omega
        rw [hCw]
        have h0 := (List.all_eq_true.mp maj3_2_triple_check) _ hm0
        have h1 := (List.all_eq_true.mp h0) _ hm1
        have h2 := of_decide_eq_true ((List.all_eq_true.mp h1) _ hm2)
        obtain ⟨h2a, h2b⟩ := max_zero_add_le_iff.mp h2
        have hQa := Int.cast_le (R := ℚ).mpr h2a
        have hQb := Int.cast_le (R := ℚ).mpr h2b
        push_cast at hQa hQb ⊢
        rw [posPart_add_le_iff]
        exact ⟨by linarith, by linarith⟩)
      (by
        rw [l1NormAssign_eq_sum]
        calc ∑ x : Assignment (3 * 3), |ΨHat₁ x|
            ≤ ∑ x : Assignment (3 * 3),
                ((7 / 3 : ℚ) * g122 x + (1 / 3 : ℚ) * g022 x +
                 (2 / 3 : ℚ) * g123 x + (4 / 3 : ℚ) * g222 x) := by
              refine Finset.sum_le_sum fun x _ => ?_
              dsimp only [ΨHat₁]
              have a1 := hp122.1 x; have a2 := hp022.1 x; have a3 := hp123.1 x; have a4 := hp222.1 x
              set A := (7 / 3 : ℚ) * g122 x
              set B := (1 / 3 : ℚ) * g022 x + (2 / 3 : ℚ) * g123 x + (4 / 3 : ℚ) * g222 x
              have hAB : (7 / 3 : ℚ) * g122 x - (1 / 3 : ℚ) * g022 x -
                  (2 / 3 : ℚ) * g123 x - (4 / 3 : ℚ) * g222 x = A - B := by
                dsimp only [A, B]; ring
              rw [hAB]
              exact le_trans
                (abs_sub_le_add_of_nonneg (a := A) (b := B)
                  (by dsimp only [A]; linarith) (by dsimp only [B]; linarith))
                (le_of_eq (by dsimp only [A, B]; ring))
          _ = 14 / 3 := by
              dsimp only [g122, g022, g123, g222]
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
                hp122.2.1, hp022.2.1, hp123.2.1, hp222.2.1]
              norm_num)
  cert9.reindex (Equiv.refl (Fin 9)) (fun x => by
    dsimp only [maj3Eval, f2, composeFn, id1Fn, splitBlocks, blockFinIdx, finCongr_apply]
    rfl)

/-- `5`-tuple integer summary `(s0, s1, a6, b6, w)` of a `Maj_3^{∘2}` middle-gate pattern triple
`M = (p0, p1, p2) ∈ pats3^3`:
`v0 = s0 / 162`, `v1 = s1 / 162`, `A = a6 / 972`, `B = b6 / 972`, `width = w`. -/
structure MidSummary where
  s0 : Int
  s1 : Int
  a6 : Int
  b6 : Int
  w : Int

/-- Compute the exact `MidSummary` of `(p0, p1, p2) ∈ pats3^3`. -/
def mkMidSummary (p0 p1 p2 : Nat × Nat) : MidSummary where
  s0 := midGateS p0 p1 p2 1 1 2
  s1 := midGateS p0 p1 p2 1 2 2
  a6 := 12 * midGateS p0 p1 p2 2 2 2 + 8 * midGateS p0 p1 p2 1 2 3 + 4 * midGateS p0 p1 p2 0 2 2
  b6 := 5 * midGateS p0 p1 p2 1 1 1 + 3 * midGateS p0 p1 p2 1 1 3 + 4 * midGateS p0 p1 p2 0 1 2
  w := ((p0.1 + p0.2) + (p1.1 + p1.2) + (p2.1 + p2.2) : Nat)

/-- The exact 18-point Pareto frontier `(120 · x, 180 · U, 180 · V)` compressing all `s1 > 0`
middle-gate summaries for `Maj_3^{∘3}` (`[GJ16-E3]`). -/
def pareto18 : List (Int × Int × Int) :=
  [(0, 1620, 0), (30, 1530, 225), (40, 1200, 260), (48, 1260, 396),
   (60, 930, 330), (75, 825, 390), (80, 1020, 580), (90, 930, 630),
   (96, 588, 396), (120, 360, 360), (150, 480, 720), (160, 820, 1240),
   (180, 870, 1545), (192, 600, 1272), (240, 660, 1830), (300, 990, 3150),
   (360, 780, 3480), (480, 900, 5760)]

private theorem midSummary_bounds_check :
    (pats3.all fun p0 => pats3.all fun p1 => pats3.all fun p2 =>
      let m := mkMidSummary p0 p1 p2
      decide (0 ≤ m.s0 ∧ 0 ≤ m.s1 ∧ 0 ≤ m.a6 ∧ 0 ≤ m.b6 ∧ 0 ≤ m.w ∧
        24 * m.s1 ≤ 12 * m.w * m.s1 + m.a6 ∧
        108 * m.s1 ≤ 12 * m.w * m.s1 + m.a6 + 210 * m.s0 ∧
        (m.s1 = 0 → 54 * m.s0 ≤ 6 * m.w * m.s0 + m.b6)) &&
      (if m.s1 == 0 then true
       else pareto18.any fun q =>
         decide (120 * m.s0 = q.1 * m.s1 ∧
           q.2.1 * m.s1 ≤ 180 * m.w * m.s1 + 15 * m.a6 ∧
           q.2.2 * m.s1 ≤ 180 * m.w * m.s0 + 30 * m.b6))) = true := by decide

private theorem pareto18_nonneg_check :
    (pareto18.all fun q => decide (0 ≤ q.1)) = true := by decide

private theorem pareto18_triple_check :
    (pareto18.all fun q0 => pareto18.all fun q1 => pareto18.all fun q2 =>
      let X0 := q0.1; let U0 := q0.2.1; let V0 := q0.2.2
      let X1 := q1.1; let U1 := q1.2.1; let V1 := q1.2.2
      let X2 := q2.1; let U2 := q2.2.1; let V2 := q2.2.2
      decide (max (105 * (120 * (X0 + X1 + X2) - (X0 * X1 + X1 * X2 + X2 * X0))) 0 ≤
        4 * ((X1 + X2) * U0 + (X0 + X2) * U1 + (X0 + X1) * U2) +
        480 * (V0 + V1 + V2) + 907200 - 6840 * (X0 + X1 + X2))) = true := by decide

/-- Dual feasibility predicate for a triple `(m0, m1, m2)` of `Maj_3^{∘2}` middle-gate summaries. -/
def maj3_3_gateIneq (m0 m1 m2 : MidSummary) : Prop :=
  let v0_0 : ℚ := (m0.s0 : ℚ) / 162; let v1_0 : ℚ := (m0.s1 : ℚ) / 162
  let A0 : ℚ := (m0.a6 : ℚ) / 972;   let B0 : ℚ := (m0.b6 : ℚ) / 972; let w0 : ℚ := m0.w
  let v0_1 : ℚ := (m1.s0 : ℚ) / 162; let v1_1 : ℚ := (m1.s1 : ℚ) / 162
  let A1 : ℚ := (m1.a6 : ℚ) / 972;   let B1 : ℚ := (m1.b6 : ℚ) / 972; let w1 : ℚ := m1.w
  let v0_2 : ℚ := (m2.s0 : ℚ) / 162; let v1_2 : ℚ := (m2.s1 : ℚ) / 162
  let A2 : ℚ := (m2.a6 : ℚ) / 972;   let B2 : ℚ := (m2.b6 : ℚ) / 972; let w2 : ℚ := m2.w
  let d1 := (v0_0 * v1_1 * v1_2 + v1_0 * v0_1 * v1_2 + v1_0 * v1_1 * v0_2) / 3
  let d0 := (v0_0 * v0_1 * v1_2 + v0_0 * v1_1 * v0_2 + v1_0 * v0_1 * v0_2) / 3
  let hat := (19 / 2 : ℚ) * d1 - (7 / 2 : ℚ) * (v1_0 * v1_1 * v1_2) -
    ((v0_1 * v1_2 + v1_1 * v0_2) * A0 +
     (v0_0 * v1_2 + v1_0 * v0_2) * A1 +
     (v0_0 * v1_1 + v1_0 * v0_1) * A2) / 6 -
    (B0 * v1_1 * v1_2 + v1_0 * B1 * v1_2 + v1_0 * v1_1 * B2) / 3
  GJ16ConicalJuntaCompositionCore.posPart ((35 / 2 : ℚ) * (d1 - d0)) + hat ≤ (w0 + w1 + w2) * d1

private theorem maj3_3_gateIneq_swap02 {m0 m1 m2 : MidSummary}
    (h : maj3_3_gateIneq m2 m1 m0) : maj3_3_gateIneq m0 m1 m2 := by
  dsimp only [maj3_3_gateIneq] at h ⊢
  rw [posPart_add_le_iff] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem maj3_3_gateIneq_swap12 {m0 m1 m2 : MidSummary}
    (h : maj3_3_gateIneq m0 m2 m1) : maj3_3_gateIneq m0 m1 m2 := by
  dsimp only [maj3_3_gateIneq] at h ⊢
  rw [posPart_add_le_iff] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Structural validity invariants and 18-point Pareto dominance for a `MidSummary`. -/
structure ValidMid (m : MidSummary) : Prop where
  hs0 : 0 ≤ m.s0
  hs1 : 0 ≤ m.s1
  ha6 : 0 ≤ m.a6
  hb6 : 0 ≤ m.b6
  hw  : 0 ≤ m.w
  hu2 : 24 * m.s1 ≤ 12 * m.w * m.s1 + m.a6
  hu9 : 108 * m.s1 ≤ 12 * m.w * m.s1 + m.a6 + 210 * m.s0
  hz0 : m.s1 = 0 → 54 * m.s0 ≤ 6 * m.w * m.s0 + m.b6
  hpar : m.s1 ≠ 0 → ∃ q ∈ pareto18,
    120 * m.s0 = q.1 * m.s1 ∧
    q.2.1 * m.s1 ≤ 180 * m.w * m.s1 + 15 * m.a6 ∧
    q.2.2 * m.s1 ≤ 180 * m.w * m.s0 + 30 * m.b6

/-- Every pattern triple `(p0, p1, p2) ∈ pats3^3` produces a `ValidMid` summary. -/
theorem mkMidSummary_valid {p0 p1 p2 : Nat × Nat}
    (h0 : p0 ∈ pats3) (h1 : p1 ∈ pats3) (h2 : p2 ∈ pats3) :
    ValidMid (mkMidSummary p0 p1 p2) := by
  have c0 := (List.all_eq_true.mp midSummary_bounds_check) p0 h0
  have c1 := (List.all_eq_true.mp c0) p1 h1
  have c2 := (List.all_eq_true.mp c1) p2 h2
  obtain ⟨hb, hp⟩ := Bool.and_eq_true_iff.mp c2
  obtain ⟨s0, s1, a6, b6, hw, u2, u9, z0⟩ := of_decide_eq_true hb
  refine ⟨s0, s1, a6, b6, hw, u2, u9, z0, fun hne => ?_⟩
  have hne_b : ((mkMidSummary p0 p1 p2).s1 == 0) = false := beq_false_of_ne hne
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hp
  obtain ⟨q, hqm, hqd⟩ := hp
  exact ⟨q, hqm, of_decide_eq_true hqd⟩

private theorem maj3_3_gateIneq_of_s1_zero {m0 m1 m2 : MidSummary}
    (v0 : ValidMid m0) (v1 : ValidMid m1) (v2 : ValidMid m2) (hz : m2.s1 = 0) :
    maj3_3_gateIneq m0 m1 m2 := by
  dsimp only [maj3_3_gateIneq, GJ16ConicalJuntaCompositionCore.posPart]
  rw [hz, Int.cast_zero, zero_div]
  have hs0_0 : (0 : ℚ) ≤ (m0.s0 : ℚ) / 162 := div_nonneg (by exact_mod_cast v0.hs0) (by norm_num)
  have hs1_0 : (0 : ℚ) ≤ (m0.s1 : ℚ) / 162 := div_nonneg (by exact_mod_cast v0.hs1) (by norm_num)
  have hs0_1 : (0 : ℚ) ≤ (m1.s0 : ℚ) / 162 := div_nonneg (by exact_mod_cast v1.hs0) (by norm_num)
  have hs1_1 : (0 : ℚ) ≤ (m1.s1 : ℚ) / 162 := div_nonneg (by exact_mod_cast v1.hs1) (by norm_num)
  have hs0_2 : (0 : ℚ) ≤ (m2.s0 : ℚ) / 162 := div_nonneg (by exact_mod_cast v2.hs0) (by norm_num)
  have hA2_nn : (0 : ℚ) ≤ (m2.a6 : ℚ) / 972 := div_nonneg (by exact_mod_cast v2.ha6) (by norm_num)
  have hu2_0 : 2 * ((m0.s1 : ℚ) / 162) ≤
      (m0.w : ℚ) * ((m0.s1 : ℚ) / 162) + ((m0.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr v0.hu2; push_cast at hq; linarith
  have hu2_1 : 2 * ((m1.s1 : ℚ) / 162) ≤
      (m1.w : ℚ) * ((m1.s1 : ℚ) / 162) + ((m1.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr v1.hu2; push_cast at hq; linarith
  have hu9_0 : 9 * ((m0.s1 : ℚ) / 162) - (35 / 2 : ℚ) * ((m0.s0 : ℚ) / 162) ≤
      (m0.w : ℚ) * ((m0.s1 : ℚ) / 162) + ((m0.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr v0.hu9; push_cast at hq; linarith
  have hu9_1 : 9 * ((m1.s1 : ℚ) / 162) - (35 / 2 : ℚ) * ((m1.s0 : ℚ) / 162) ≤
      (m1.w : ℚ) * ((m1.s1 : ℚ) / 162) + ((m1.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr v1.hu9; push_cast at hq; linarith
  have hz2 : 9 * ((m2.s0 : ℚ) / 162) ≤
      (m2.w : ℚ) * ((m2.s0 : ℚ) / 162) + ((m2.b6 : ℚ) / 972) := by
    have hq := Int.cast_le (R := ℚ).mpr (v2.hz0 hz); push_cast at hq; linarith
  have hdropA2 : 0 ≤ (((m0.s0 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) +
      ((m0.s1 : ℚ) / 162) * ((m1.s0 : ℚ) / 162)) * ((m2.a6 : ℚ) / 972) :=
    mul_nonneg (add_nonneg (mul_nonneg hs0_0 hs1_1) (mul_nonneg hs1_0 hs0_1)) hA2_nn
  have hm01 : 0 ≤ ((m1.s1 : ℚ) / 162) * ((m2.s0 : ℚ) / 162) := mul_nonneg hs1_1 hs0_2
  have hm02 : 0 ≤ ((m0.s1 : ℚ) / 162) * ((m2.s0 : ℚ) / 162) := mul_nonneg hs1_0 hs0_2
  have hm12 : 0 ≤ ((m0.s1 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) := mul_nonneg hs1_0 hs1_1
  have hp_tri : 0 ≤ ((m0.s1 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) * ((m2.s0 : ℚ) / 162) :=
    mul_nonneg hm12 hs0_2
  rw [max_zero_add_le_iff]
  constructor
  · have b0 := mul_le_mul_of_nonneg_right hu9_0 hm01
    have b1 := mul_le_mul_of_nonneg_right hu9_1 hm02
    have b2 := mul_le_mul_of_nonneg_right hz2 hm12
    linarith
  · have b0 := mul_le_mul_of_nonneg_right hu2_0 hm01
    have b1 := mul_le_mul_of_nonneg_right hu2_1 hm02
    have b2 := mul_le_mul_of_nonneg_right hz2 hm12
    linarith

/-- Every triple `(m0, m1, m2)` of `ValidMid` summaries satisfies `maj3_3_gateIneq m0 m1 m2`. -/
theorem maj3_3_gateIneq_all {m0 m1 m2 : MidSummary}
    (v0 : ValidMid m0) (v1 : ValidMid m1) (v2 : ValidMid m2) :
    maj3_3_gateIneq m0 m1 m2 := by
  by_cases hz2 : m2.s1 = 0
  · exact maj3_3_gateIneq_of_s1_zero v0 v1 v2 hz2
  by_cases hz1 : m1.s1 = 0
  · exact maj3_3_gateIneq_swap12 (maj3_3_gateIneq_of_s1_zero v0 v2 v1 hz1)
  by_cases hz0 : m0.s1 = 0
  · exact maj3_3_gateIneq_swap02 (maj3_3_gateIneq_of_s1_zero v2 v1 v0 hz0)
  obtain ⟨q0, hq0m, hx0, hU0, hV0⟩ := v0.hpar hz0
  obtain ⟨q1, hq1m, hx1, hU1, hV1⟩ := v1.hpar hz1
  obtain ⟨q2, hq2m, hx2, hU2, hV2⟩ := v2.hpar hz2
  have hp1_0 : (0 : ℚ) < (m0.s1 : ℚ) / 162 :=
    div_pos (by exact_mod_cast lt_of_le_of_ne v0.hs1 (Ne.symm hz0)) (by norm_num)
  have hp1_1 : (0 : ℚ) < (m1.s1 : ℚ) / 162 :=
    div_pos (by exact_mod_cast lt_of_le_of_ne v1.hs1 (Ne.symm hz1)) (by norm_num)
  have hp1_2 : (0 : ℚ) < (m2.s1 : ℚ) / 162 :=
    div_pos (by exact_mod_cast lt_of_le_of_ne v2.hs1 (Ne.symm hz2)) (by norm_num)
  have hv0_0 : ((m0.s0 : ℚ) / 162) = ((q0.1 : ℚ) / 120) * ((m0.s1 : ℚ) / 162) := by
    have hq := congrArg (Int.cast (R := ℚ)) hx0; push_cast at hq; linarith
  have hv0_1 : ((m1.s0 : ℚ) / 162) = ((q1.1 : ℚ) / 120) * ((m1.s1 : ℚ) / 162) := by
    have hq := congrArg (Int.cast (R := ℚ)) hx1; push_cast at hq; linarith
  have hv0_2 : ((m2.s0 : ℚ) / 162) = ((q2.1 : ℚ) / 120) * ((m2.s1 : ℚ) / 162) := by
    have hq := congrArg (Int.cast (R := ℚ)) hx2; push_cast at hq; linarith
  have hu0Q : ((q0.2.1 : ℚ) / 180) * ((m0.s1 : ℚ) / 162) ≤
      (m0.w : ℚ) * ((m0.s1 : ℚ) / 162) + ((m0.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr hU0; push_cast at hq; linarith
  have hu1Q : ((q1.2.1 : ℚ) / 180) * ((m1.s1 : ℚ) / 162) ≤
      (m1.w : ℚ) * ((m1.s1 : ℚ) / 162) + ((m1.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr hU1; push_cast at hq; linarith
  have hu2Q : ((q2.2.1 : ℚ) / 180) * ((m2.s1 : ℚ) / 162) ≤
      (m2.w : ℚ) * ((m2.s1 : ℚ) / 162) + ((m2.a6 : ℚ) / 972) / 2 := by
    have hq := Int.cast_le (R := ℚ).mpr hU2; push_cast at hq; linarith
  have hv0Q : ((q0.2.2 : ℚ) / 180) * ((m0.s1 : ℚ) / 162) ≤
      (m0.w : ℚ) * ((m0.s0 : ℚ) / 162) + ((m0.b6 : ℚ) / 972) := by
    have hq := Int.cast_le (R := ℚ).mpr hV0; push_cast at hq; linarith
  have hv1Q : ((q1.2.2 : ℚ) / 180) * ((m1.s1 : ℚ) / 162) ≤
      (m1.w : ℚ) * ((m1.s0 : ℚ) / 162) + ((m1.b6 : ℚ) / 972) := by
    have hq := Int.cast_le (R := ℚ).mpr hV1; push_cast at hq; linarith
  have hv2Q : ((q2.2.2 : ℚ) / 180) * ((m2.s1 : ℚ) / 162) ≤
      (m2.w : ℚ) * ((m2.s0 : ℚ) / 162) + ((m2.b6 : ℚ) / 972) := by
    have hq := Int.cast_le (R := ℚ).mpr hV2; push_cast at hq; linarith
  have hX0_nn : (0 : ℚ) ≤ (q0.1 : ℚ) :=
    by exact_mod_cast of_decide_eq_true ((List.all_eq_true.mp pareto18_nonneg_check) q0 hq0m)
  have hX1_nn : (0 : ℚ) ≤ (q1.1 : ℚ) :=
    by exact_mod_cast of_decide_eq_true ((List.all_eq_true.mp pareto18_nonneg_check) q1 hq1m)
  have hX2_nn : (0 : ℚ) ≤ (q2.1 : ℚ) :=
    by exact_mod_cast of_decide_eq_true ((List.all_eq_true.mp pareto18_nonneg_check) q2 hq2m)
  have ht0 := (List.all_eq_true.mp pareto18_triple_check) q0 hq0m
  have ht1 := (List.all_eq_true.mp ht0) q1 hq1m
  obtain ⟨ht2aI, ht2bI⟩ := max_le_iff.mp (of_decide_eq_true ((List.all_eq_true.mp ht1) q2 hq2m))
  have ht2a := Int.cast_le (R := ℚ).mpr ht2aI
  have ht2b := Int.cast_le (R := ℚ).mpr ht2bI
  push_cast at ht2a ht2b
  set P := ((m0.s1 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) * ((m2.s1 : ℚ) / 162)
  have hP : 0 < P := mul_pos (mul_pos hp1_0 hp1_1) hp1_2
  have mu0 := mul_le_mul_of_nonneg_right hu0Q
    (show 0 ≤ (((q1.1 : ℚ) + (q2.1 : ℚ)) / 120) * ((m1.s1 : ℚ) / 162) * ((m2.s1 : ℚ) / 162) by
      positivity)
  have mu1 := mul_le_mul_of_nonneg_right hu1Q
    (show 0 ≤ (((q0.1 : ℚ) + (q2.1 : ℚ)) / 120) * ((m0.s1 : ℚ) / 162) * ((m2.s1 : ℚ) / 162) by
      positivity)
  have mu2 := mul_le_mul_of_nonneg_right hu2Q
    (show 0 ≤ (((q0.1 : ℚ) + (q1.1 : ℚ)) / 120) * ((m0.s1 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) by
      positivity)
  have mv0 := mul_le_mul_of_nonneg_right hv0Q
    (show 0 ≤ ((m1.s1 : ℚ) / 162) * ((m2.s1 : ℚ) / 162) by positivity)
  have mv1 := mul_le_mul_of_nonneg_right hv1Q
    (show 0 ≤ ((m0.s1 : ℚ) / 162) * ((m2.s1 : ℚ) / 162) by positivity)
  have mv2 := mul_le_mul_of_nonneg_right hv2Q
    (show 0 ≤ ((m0.s1 : ℚ) / 162) * ((m1.s1 : ℚ) / 162) by positivity)
  have mp1 := mul_le_mul_of_nonneg_right ht2a (le_of_lt hP)
  have mp2 := mul_le_mul_of_nonneg_right ht2b (le_of_lt hP)
  dsimp only [maj3_3_gateIneq]
  simp only [hv0_0, hv0_1, hv0_2] at mv0 mv1 mv2 ⊢
  rw [posPart_add_le_iff]
  dsimp only [P] at mp1 mp2
  exact ⟨by linarith, by linarith⟩

/-- **Göös–Jayram Table 1 Certificate for `Maj_3^{∘3}` (`gj16_table1_maj3_3_cert`):**
`maj3Eval 3` (`27` variables) admits an explicit `(35 / 2, 35 / 2; 1, 1; 19)`-certificate over `ℚ`,
verified via `symmBlock3` factorization, division-free `s₁ = 0` reduction, and the 18-point Pareto
frontier (`[GJ16-E3]`, zero `native_decide`). -/
noncomputable def gj16_table1_maj3_3_cert :
    NormedConicalDualCert (maj3Eval 3) (35 / 2 : ℚ) (35 / 2) 1 1 19 :=
  let g0 := symmBlock3 (unifWt3 1) (unifWt3 1) (unifWt3 2)
  let g1 := symmBlock3 (unifWt3 1) (unifWt3 2) (unifWt3 2)
  let g2 := symmBlock3 (unifWt3 2) (unifWt3 2) (unifWt3 2)
  let g3 := symmBlock3 (unifWt3 1) (unifWt3 2) (unifWt3 3)
  let g4 := symmBlock3 (unifWt3 0) (unifWt3 2) (unifWt3 2)
  let g5 := symmBlock3 (unifWt3 1) (unifWt3 1) (unifWt3 1)
  let g6 := symmBlock3 (unifWt3 1) (unifWt3 1) (unifWt3 3)
  let g7 := symmBlock3 (unifWt3 0) (unifWt3 1) (unifWt3 2)
  let f2 := composeFn maj3Fn maj3Fn
  let f3 := composeFn maj3Fn f2
  have hu0 := unifWt3_props 0 (by omega)
  have hu1 := unifWt3_props 1 (by omega)
  have hu2 := unifWt3_props 2 (by omega)
  have hu3 := unifWt3_props 3 (by omega)
  have pg0 := symmBlock3_props hu1.1 hu1.1 hu2.1 hu1.2.1 hu1.2.1 hu2.2.1
  have pg1 := symmBlock3_props hu1.1 hu2.1 hu2.1 hu1.2.1 hu2.2.1 hu2.2.1
  have pg2 := symmBlock3_props hu2.1 hu2.1 hu2.1 hu2.2.1 hu2.2.1 hu2.2.1
  have pg3 := symmBlock3_props hu1.1 hu2.1 hu3.1 hu1.2.1 hu2.2.1 hu3.2.1
  have pg4 := symmBlock3_props hu0.1 hu2.1 hu2.1 hu0.2.1 hu2.2.1 hu2.2.1
  have pg5 := symmBlock3_props hu1.1 hu1.1 hu1.1 hu1.2.1 hu1.2.1 hu1.2.1
  have pg6 := symmBlock3_props hu1.1 hu1.1 hu3.1 hu1.2.1 hu1.2.1 hu3.2.1
  have pg7 := symmBlock3_props hu0.1 hu1.1 hu2.1 hu0.2.1 hu1.2.1 hu2.2.1
  have sg1 : ∀ u : Assignment 9, f2 u ≠ true → g1 u = 0 :=
    symmBlock3_support_maj3 hu1.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  have sg2 : ∀ u : Assignment 9, f2 u ≠ true → g2 u = 0 :=
    symmBlock3_support_maj3 hu2.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  have sg3 : ∀ u : Assignment 9, f2 u ≠ true → g3 u = 0 :=
    symmBlock3_support_maj3 hu1.2.2.2 hu2.2.2.2 hu3.2.2.2 (by decide)
  have sg4 : ∀ u : Assignment 9, f2 u ≠ true → g4 u = 0 :=
    symmBlock3_support_maj3 hu0.2.2.2 hu2.2.2.2 hu2.2.2.2 (by decide)
  have htriv : ∀ (g : Assignment 9 → ℚ) (u : Assignment 9), f2 u ≠ f2 u → g u = 0 :=
    fun _ _ h => False.elim (h rfl)
  -- Wait: for `symmBlock3_support_maj3` on `(g0, g1, g1)` etc., two blocks have `f2 = true`!
  -- Whenever two of the three distributions vanish outside `f2 = true`, `Maj₃(b₀, true, true) = true`
  -- for BOTH `b₀ = false` and `b₀ = true`! Let's prove a 6-line helper right inline:
  have hsupp_two1 : ∀ (μ ν₁ ν₂ : Assignment (3 * 3) → ℚ),
      (∀ u, f2 u ≠ true → ν₁ u = 0) → (∀ u, f2 u ≠ true → ν₂ u = 0) →
      ∀ x : Assignment (3 * (3 * 3)), f3 x ≠ true → symmBlock3 μ ν₁ ν₂ x = 0 := by
    intro μ ν₁ ν₂ hν₁ hν₂ x hx
    have hbp : ∀ (a b c : Assignment (3 * 3) → ℚ),
        ((∀ u, f2 u ≠ true → a u = 0) ∧ (∀ u, f2 u ≠ true → b u = 0) ∨
         (∀ u, f2 u ≠ true → a u = 0) ∧ (∀ u, f2 u ≠ true → c u = 0) ∨
         (∀ u, f2 u ≠ true → b u = 0) ∧ (∀ u, f2 u ≠ true → c u = 0)) →
        blockProd3 a b c x = 0 := by
      intro a b c hor
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · by_cases h0 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 0) = true
        · by_cases h1 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 1) = true
          · exfalso; apply hx; dsimp only [f3, composeFn]; rw [maj3Fn_eq, h0, h1]; simp
          · dsimp only [blockProd3]; rw [hb _ h1]; ring
        · dsimp only [blockProd3]; rw [ha _ h0]; ring
      · by_cases h0 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 0) = true
        · by_cases h2 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 2) = true
          · exfalso; apply hx; dsimp only [f3, composeFn]; rw [maj3Fn_eq, h0, h2]
            cases f2 (splitBlocks (n := 3) (m := 3 * 3) x 1) <;> rfl
          · dsimp only [blockProd3]; rw [hc _ h2]; ring
        · dsimp only [blockProd3]; rw [ha _ h0]; ring
      · by_cases h1 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 1) = true
        · by_cases h2 : f2 (splitBlocks (n := 3) (m := 3 * 3) x 2) = true
          · exfalso; apply hx; dsimp only [f3, composeFn]; rw [maj3Fn_eq, h1, h2]
            cases f2 (splitBlocks (n := 3) (m := 3 * 3) x 0) <;> rfl
          · dsimp only [blockProd3]; rw [hc _ h2]; ring
        · dsimp only [blockProd3]; rw [hb _ h1]; ring
    dsimp only [symmBlock3]
    rw [hbp μ ν₁ ν₂ (Or.inr (Or.inr ⟨hν₁, hν₂⟩)),
        hbp μ ν₂ ν₁ (Or.inr (Or.inr ⟨hν₂, hν₁⟩)),
        hbp ν₁ μ ν₂ (Or.inr (Or.inl ⟨hν₁, hν₂⟩)),
        hbp ν₁ ν₂ μ (Or.inl ⟨hν₁, hν₂⟩),
        hbp ν₂ μ ν₁ (Or.inr (Or.inl ⟨hν₂, hν₁⟩)),
        hbp ν₂ ν₁ μ (Or.inl ⟨hν₂, hν₁⟩)]
    norm_num
  let T011 := symmBlock3 g0 g1 g1
  let T001 := symmBlock3 g0 g0 g1
  let T111 := symmBlock3 g1 g1 g1
  let T012 := symmBlock3 g0 g1 g2
  let T013 := symmBlock3 g0 g1 g3
  let T014 := symmBlock3 g0 g1 g4
  let T511 := symmBlock3 g5 g1 g1
  let T611 := symmBlock3 g6 g1 g1
  let T711 := symmBlock3 g7 g1 g1
  have pT011 := symmBlock3_props pg0.1 pg1.1 pg1.1 pg0.2.1 pg1.2.1 pg1.2.1
  have pT001 := symmBlock3_props pg0.1 pg0.1 pg1.1 pg0.2.1 pg0.2.1 pg1.2.1
  have pT111 := symmBlock3_props pg1.1 pg1.1 pg1.1 pg1.2.1 pg1.2.1 pg1.2.1
  have pT012 := symmBlock3_props pg0.1 pg1.1 pg2.1 pg0.2.1 pg1.2.1 pg2.2.1
  have pT013 := symmBlock3_props pg0.1 pg1.1 pg3.1 pg0.2.1 pg1.2.1 pg3.2.1
  have pT014 := symmBlock3_props pg0.1 pg1.1 pg4.1 pg0.2.1 pg1.2.1 pg4.2.1
  have pT511 := symmBlock3_props pg5.1 pg1.1 pg1.1 pg5.2.1 pg1.2.1 pg1.2.1
  have pT611 := symmBlock3_props pg6.1 pg1.1 pg1.1 pg6.2.1 pg1.2.1 pg1.2.1
  have pT711 := symmBlock3_props pg7.1 pg1.1 pg1.1 pg7.2.1 pg1.2.1 pg1.2.1
  have hsd2 : ∀ u : Assignment (3 * 3), f2 (negAssign u) = !(f2 u) := fun u => by
    dsimp only [f2, composeFn]
    have h1 : (fun i : Fin 3 => maj3Fn (splitBlocks (n := 3) (m := 3) (negAssign u) i)) =
        negAssign (fun i : Fin 3 => maj3Fn (splitBlocks (n := 3) (m := 3) u i)) := by
      funext i; exact maj3Fn_negAssign (splitBlocks (n := 3) (m := 3) u i)
    rw [h1, maj3Fn_negAssign]
  have hsd3 : ∀ x : Assignment (3 * (3 * 3)), f3 (negAssign x) = !(f3 x) := fun x => by
    dsimp only [f3, composeFn]
    have h1 : (fun i : Fin 3 => f2 (splitBlocks (n := 3) (m := 3 * 3) (negAssign x) i)) =
        negAssign (fun i : Fin 3 => f2 (splitBlocks (n := 3) (m := 3 * 3) x i)) := by
      funext i; exact hsd2 (splitBlocks (n := 3) (m := 3 * 3) x i)
    rw [h1, maj3Fn_negAssign]
  let ΨHat₁ : Assignment (3 * (3 * 3)) → ℚ := fun x =>
    (19 / 2 : ℚ) * T011 x - (7 / 2 : ℚ) * T111 x -
    2 * T012 x - (4 / 3 : ℚ) * T013 x - (2 / 3 : ℚ) * T014 x -
    (5 / 6 : ℚ) * T511 x - (1 / 2 : ℚ) * T611 x - (2 / 3 : ℚ) * T711 x
  let cert27 : NormedConicalDualCert f3 (35 / 2 : ℚ) (35 / 2) 1 1 19 :=
    NormedConicalDualCert.ofSelfDual hsd3 T011 ΨHat₁ (35 / 2) 1 19
      (by norm_num) (by norm_num) (by norm_num)
      ⟨pT011.1, pT011.2.1, hsupp_two1 g0 g1 g1 sg1 sg1⟩
      (by
        dsimp only [IsBalanced, ΨHat₁, T011, T111, T012, T013, T014, T511, T611, T711,
          g0, g1, g2, g3, g4, g5, g6, g7]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          pT011.2.1, pT111.2.1, pT012.2.1, pT013.2.1, pT014.2.1, pT511.2.1, pT611.2.1, pT711.2.1]
        norm_num)
      (fun x hx => by
        dsimp only [ΨHat₁, T011, T111, T012, T013, T014, T511, T611, T711]
        rw [hsupp_two1 g0 g1 g1 sg1 sg1 x hx, hsupp_two1 g1 g1 g1 sg1 sg1 x hx,
            hsupp_two1 g0 g1 g2 sg1 sg2 x hx, hsupp_two1 g0 g1 g3 sg1 sg3 x hx,
            hsupp_two1 g0 g1 g4 sg1 sg4 x hx, hsupp_two1 g5 g1 g1 sg1 sg1 x hx,
            hsupp_two1 g6 g1 g1 sg1 sg1 x hx, hsupp_two1 g7 g1 g1 sg1 sg1 x hx]
        norm_num)
      (fun C => by
        dsimp only [adegDistCube]
        rw [Cube.weightedWidth_one_one]
        have hg0_neg : (fun u => g0 (negAssign u)) = g1 := by
          funext u; have h := pg0.2.2.2.1 u
          simp only [hu1.2.2.1, hu2.2.2.1] at h
          dsimp only [g0, g1]; rw [h]; dsimp only [symmBlock3]; ring
        have hg1_neg : (fun u => g1 (negAssign u)) = g0 := by
          funext u; have h := pg1.2.2.2.1 u
          simp only [hu1.2.2.1, hu2.2.2.1] at h
          dsimp only [g1, g0]; rw [h]; dsimp only [symmBlock3]; ring
        have hT011_neg : ∀ x, T011 (negAssign x) = T001 x := fun x => by
          have h := pT011.2.2.2.1 x
          rw [hg0_neg, hg1_neg] at h
          dsimp only [T011, T001]; rw [h]; dsimp only [symmBlock3]; ring
        let C0 : Cube (3 * 3) := sliceCube (n := 3) (m := 3 * 3) C 0
        let C1 : Cube (3 * 3) := sliceCube (n := 3) (m := 3 * 3) C 1
        let C2 : Cube (3 * 3) := sliceCube (n := 3) (m := 3 * 3) C 2
        let sc3 := sliceCube (n := 3) (m := 3)
        let m0 := mkMidSummary (zerosCount3 (sc3 C0 0).toPat, onesCount3 (sc3 C0 0).toPat)
                               (zerosCount3 (sc3 C0 1).toPat, onesCount3 (sc3 C0 1).toPat)
                               (zerosCount3 (sc3 C0 2).toPat, onesCount3 (sc3 C0 2).toPat)
        let m1 := mkMidSummary (zerosCount3 (sc3 C1 0).toPat, onesCount3 (sc3 C1 0).toPat)
                               (zerosCount3 (sc3 C1 1).toPat, onesCount3 (sc3 C1 1).toPat)
                               (zerosCount3 (sc3 C1 2).toPat, onesCount3 (sc3 C1 2).toPat)
        let m2 := mkMidSummary (zerosCount3 (sc3 C2 0).toPat, onesCount3 (sc3 C2 0).toPat)
                               (zerosCount3 (sc3 C2 1).toPat, onesCount3 (sc3 C2 1).toPat)
                               (zerosCount3 (sc3 C2 2).toPat, onesCount3 (sc3 C2 2).toPat)
        have hvm : ∀ D : Cube (3 * 3),
            ValidMid (mkMidSummary
              (zerosCount3 (sc3 D 0).toPat, onesCount3 (sc3 D 0).toPat)
              (zerosCount3 (sc3 D 1).toPat, onesCount3 (sc3 D 1).toPat)
              (zerosCount3 (sc3 D 2).toPat, onesCount3 (sc3 D 2).toPat)) ∧
            (D.width : ℚ) = ((mkMidSummary
              (zerosCount3 (sc3 D 0).toPat, onesCount3 (sc3 D 0).toPat)
              (zerosCount3 (sc3 D 1).toPat, onesCount3 (sc3 D 1).toPat)
              (zerosCount3 (sc3 D 2).toPat, onesCount3 (sc3 D 2).toPat)).w : ℚ) := by
          intro D
          obtain ⟨p0m, w0⟩ := cube3_counts_mem_pats3 (sc3 D 0)
          obtain ⟨p1m, w1⟩ := cube3_counts_mem_pats3 (sc3 D 1)
          obtain ⟨p2m, w2⟩ := cube3_counts_mem_pats3 (sc3 D 2)
          refine ⟨mkMidSummary_valid p0m p1m p2m, ?_⟩
          have hs := sliceCube_width_sum (n := 3) (m := 3) D
          have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
          rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at hs
          dsimp only [mkMidSummary]
          have hw_eq : D.width =
              (zerosCount3 (sc3 D 0).toPat + onesCount3 (sc3 D 0).toPat) +
              (zerosCount3 (sc3 D 1).toPat + onesCount3 (sc3 D 1).toPat) +
              (zerosCount3 (sc3 D 2).toPat + onesCount3 (sc3 D 2).toPat) := by
            dsimp only [sc3] at w0 w1 w2 ⊢; omega
          rw [hw_eq]; push_cast; rfl
        have hineq := maj3_3_gateIneq_all (hvm C0).1 (hvm C1).1 (hvm C2).1
        have hCw : (C.width : ℚ) = (m0.w : ℚ) + (m1.w : ℚ) + (m2.w : ℚ) := by
          have hs := sliceCube_width_sum (n := 3) (m := 3 * 3) C
          have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
          rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at hs
          rw [hs]; push_cast
          rw [(hvm C0).2, (hvm C1).2, (hvm C2).2]; ring
        have hdot1 : dotAssign (fun z => (35 / 2 : ℚ) * (T011 z - T011 (negAssign z))) (C.ind ℚ) =
            (35 / 2 : ℚ) * (dotAssign T011 (C.ind ℚ) - dotAssign T001 (C.ind ℚ)) := by
          simp only [hT011_neg, dotAssign_eq_sum, mul_sub, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum]
        have hdot2 : dotAssign ΨHat₁ (C.ind ℚ) =
            (19 / 2 : ℚ) * dotAssign T011 (C.ind ℚ) - (7 / 2 : ℚ) * dotAssign T111 (C.ind ℚ) -
            2 * dotAssign T012 (C.ind ℚ) - (4 / 3 : ℚ) * dotAssign T013 (C.ind ℚ) -
            (2 / 3 : ℚ) * dotAssign T014 (C.ind ℚ) - (5 / 6 : ℚ) * dotAssign T511 (C.ind ℚ) -
            (1 / 2 : ℚ) * dotAssign T611 (C.ind ℚ) - (2 / 3 : ℚ) * dotAssign T711 (C.ind ℚ) := by
          dsimp only [ΨHat₁]
          simp only [dotAssign_eq_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hdot1, hdot2, hCw,
          pT011.2.2.2.2 C, pT001.2.2.2.2 C, pT111.2.2.2.2 C,
          pT012.2.2.2.2 C, pT013.2.2.2.2 C, pT014.2.2.2.2 C,
          pT511.2.2.2.2 C, pT611.2.2.2.2 C, pT711.2.2.2.2 C]
        dsimp only [g0, g1, g2, g3, g4, g5, g6, g7]
        simp only [dotAssign_symm_unifWt3 1 1 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 2 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 2 2 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 2 3 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 0 2 2 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 1 1 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 1 1 3 (by omega) (by omega) (by omega),
          dotAssign_symm_unifWt3 0 1 2 (by omega) (by omega) (by omega)]
        dsimp only [maj3_3_gateIneq, m0, m1, m2, C0, C1, C2, sc3, mkMidSummary] at hineq ⊢
        push_cast at hineq ⊢
        rw [posPart_add_le_iff] at hineq ⊢
        exact ⟨by linarith [hineq.1], by linarith [hineq.2]⟩)
      (by
        rw [l1NormAssign_eq_sum]
        have htri_pt : ∀ x : Assignment (3 * (3 * 3)),
            |ΨHat₁ x| ≤ (19 / 2 : ℚ) * T011 x + (7 / 2 : ℚ) * T111 x +
              2 * T012 x + (4 / 3 : ℚ) * T013 x + (2 / 3 : ℚ) * T014 x +
              (5 / 6 : ℚ) * T511 x + (1 / 2 : ℚ) * T611 x + (2 / 3 : ℚ) * T711 x := by
          intro x
          dsimp only [ΨHat₁]
          have n0 := pT011.1 x; have n1 := pT111.1 x; have n2 := pT012.1 x; have n3 := pT013.1 x
          have n4 := pT014.1 x; have n5 := pT511.1 x; have n6 := pT611.1 x; have n7 := pT711.1 x
          set A := (19 / 2 : ℚ) * T011 x
          set B := (7 / 2 : ℚ) * T111 x + 2 * T012 x + (4 / 3 : ℚ) * T013 x +
            (2 / 3 : ℚ) * T014 x + (5 / 6 : ℚ) * T511 x + (1 / 2 : ℚ) * T611 x +
            (2 / 3 : ℚ) * T711 x
          have hAB : (19 / 2 : ℚ) * T011 x - (7 / 2 : ℚ) * T111 x -
              2 * T012 x - (4 / 3 : ℚ) * T013 x - (2 / 3 : ℚ) * T014 x -
              (5 / 6 : ℚ) * T511 x - (1 / 2 : ℚ) * T611 x - (2 / 3 : ℚ) * T711 x = A - B := by
            dsimp only [A, B]; ring
          rw [hAB]
          exact le_trans
            (abs_sub_le_add_of_nonneg (a := A) (b := B)
              (by dsimp only [A]; linarith) (by dsimp only [B]; linarith))
            (le_of_eq (by dsimp only [A, B]; ring))
        refine le_trans (Finset.sum_le_sum fun x _ => htri_pt x) ?_
        dsimp only [T011, T111, T012, T013, T014, T511, T611, T711,
          g0, g1, g2, g3, g4, g5, g6, g7]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          pT011.2.1, pT111.2.1, pT012.2.1, pT013.2.1, pT014.2.1,
          pT511.2.1, pT611.2.1, pT711.2.1]
        norm_num)
  cert27.reindex (Equiv.refl (Fin 27)) (fun x => by
    dsimp only [maj3Eval, f3, f2, composeFn, id1Fn, splitBlocks, blockFinIdx, finCongr_apply]
    rfl)

/-! ## Section 4: Arbitrary-Depth `Maj_3^{∘k}` Composition (`[GJ16-E2]`), Theorem 2.2, & `R_{1/3}^{dt}` -/

/-- Certificate parameter `α_k` for `Maj_3^{∘k}` across **all** `k : Nat` (`3 ∣ k` and `3 ∤ k`):
`α_0 = 1`, `α_1 = 5 / 2`, `α_2 = 20 / 3`, and `α_{k + 3} = (35 / 2) · α_k`. -/
def maj3Alpha : Nat → ℚ
  | 0 => 1
  | 1 => 5 / 2
  | 2 => 20 / 3
  | k + 3 => (35 / 2 : ℚ) * maj3Alpha k

/-- Certificate `ℓ₁`-error parameter `γ_k` for `Maj_3^{∘k}` across **all** `k : Nat`:
`γ_0 = 0`, `γ_1 = 1`, `γ_2 = 14 / 3`, and `γ_{k + 3} = 19 · α_k + 27 · γ_k`. -/
def maj3Gamma : Nat → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 14 / 3
  | k + 3 => 19 * maj3Alpha k + 27 * maj3Gamma k

/-- Positivity of `maj3Alpha k` (`1 ≤ maj3Alpha k`) and nonnegativity of `maj3Gamma k`. -/
theorem maj3Alpha_pos_gamma_nonneg :
    ∀ k : Nat, 1 ≤ maj3Alpha k ∧ 0 ≤ maj3Gamma k
  | 0 => by simp [maj3Alpha, maj3Gamma]
  | 1 => by simp [maj3Alpha, maj3Gamma]; norm_num
  | 2 => by simp [maj3Alpha, maj3Gamma]; norm_num
  | k + 3 => by
      obtain ⟨ha, hg⟩ := maj3Alpha_pos_gamma_nonneg k
      dsimp only [maj3Alpha, maj3Gamma]
      exact ⟨by linarith, by linarith⟩

/-- **Exact Closed-Form `Maj_3^{∘k}` `ℓ₁`-Norm Identity (`maj3Gamma_eq_exact`, `[GJ16-E2]`):**
For **every** `k : Nat` (both `3 ∣ k` and `3 ∤ k`), `maj3Gamma k = 2 * (3 ^ k - maj3Alpha k)`.
In particular, at `k = 3 * j`, `maj3Alpha (3 * j) = (35 / 2) ^ j` and
`maj3Gamma (3 * j) = 2 * (27 ^ j - (35 / 2) ^ j) < 2 * 27 ^ j`. -/
theorem maj3Gamma_eq_exact :
    ∀ k : Nat, maj3Gamma k = 2 * ((3 : ℚ) ^ k - maj3Alpha k)
  | 0 => by simp [maj3Gamma, maj3Alpha]
  | 1 => by dsimp only [maj3Gamma, maj3Alpha]; norm_num
  | 2 => by dsimp only [maj3Gamma, maj3Alpha]; norm_num
  | k + 3 => by
      have ih := maj3Gamma_eq_exact k
      dsimp only [maj3Gamma, maj3Alpha]
      rw [ih, pow_add]
      norm_num
      ring

/-- Strict `2 · 3^k` upper bound `maj3Gamma k < 2 * 3 ^ k` and sharp Lemma 6.1 threshold
`4 * maj3Gamma k ≤ 3 ^ k * maj3Alpha k` (`maj3Gamma k / 3 ^ k ≤ maj3Alpha k / 4`) for all `k ≥ 1`. -/
theorem maj3Gamma_bounds (k : Nat) :
    maj3Gamma k < 2 * (3 : ℚ) ^ k ∧
    (1 ≤ k → 4 * maj3Gamma k ≤ (3 : ℚ) ^ k * maj3Alpha k ∧
      maj3Gamma k / (3 : ℚ) ^ k ≤ maj3Alpha k / 4) := by
  have ha1 := (maj3Alpha_pos_gamma_nonneg k).1
  rw [maj3Gamma_eq_exact]
  refine ⟨by linarith, fun hk => ?_⟩
  have hmul : 4 * (2 * ((3 : ℚ) ^ k - maj3Alpha k)) ≤ (3 : ℚ) ^ k * maj3Alpha k := by
    match k with
    | 0 => omega
    | 1 => dsimp only [maj3Alpha]; norm_num
    | 2 => dsimp only [maj3Alpha]; norm_num
    | m + 3 =>
        have ha_ge8 : (8 : ℚ) ≤ maj3Alpha (m + 3) := by
          have hm1 := (maj3Alpha_pos_gamma_nonneg m).1
          dsimp only [maj3Alpha]; linarith
        have h3pos : (0 : ℚ) ≤ (3 : ℚ) ^ (m + 3) := by positivity
        nlinarith
  refine ⟨hmul, ?_⟩
  have h3pos : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  rw [div_le_div_iff₀ h3pos (by norm_num : (0 : ℚ) < 4)]
  linarith

/-- Associativity identity `maj3Eval (k + 3) = maj3Eval 3 ∘ (maj3Eval k)^27`. -/
theorem maj3Eval_add3 (k : Nat) (x : Assignment (3 ^ (k + 3))) :
    maj3Eval (k + 3) x =
      composeFn (maj3Eval 3) (maj3Eval k)
        (fun idx => x (finCongr (by rw [pow_add]; ring : 27 * 3 ^ k = 3 ^ (k + 3)) idx)) := by
  let hp1 : 3 * 3 ^ (k + 2) = 3 ^ (k + 3) := by rw [Nat.pow_succ]; ring
  let hp2 : 3 * 3 ^ (k + 1) = 3 ^ (k + 2) := by rw [Nat.pow_succ]; ring
  let hp3 : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ]; ring
  let hp27 : 27 * 3 ^ k = 3 ^ (k + 3) := by rw [pow_add]; ring
  change composeFn maj3Fn (maj3Eval (k + 2)) (fun idx => x (finCongr hp1 idx)) =
    composeFn (maj3Eval 3) (maj3Eval k) (fun idx => x (finCongr hp27 idx))
  dsimp only [composeFn, maj3Eval, id1Fn]
  congr 1; funext i₀
  congr 1; funext i₁
  congr 1; funext i₂
  congr 1; funext j
  dsimp only [splitBlocks, blockFinIdx, finCongr_apply]
  congr 1; apply Fin.ext; dsimp
  ring

/-- Recursive `(maj3Alpha k, maj3Alpha k; 1, 1; maj3Gamma k)`-certificate for `maj3Eval k` across
**all** `k : Nat` (`k = 3 j`, `3 j + 1`, `3 j + 2`), composing `gj16_table1_maj3_3_cert` (rescaled
by `maj3Alpha k`) with `gj16_maj3Eval_cert k` via Theorem 6.2 (`[GJ16-E2]`). -/
noncomputable def gj16_maj3Eval_cert :
    ∀ k : Nat, NormedConicalDualCert (maj3Eval k) (maj3Alpha k) (maj3Alpha k) 1 1 (maj3Gamma k)
  | 0 => (id1NormedCert ℚ).reindex (Equiv.refl (Fin 1)) (fun _ => rfl)
  | 1 => gj16_table1_maj3_1_cert
  | 2 => gj16_table1_maj3_2_cert
  | k + 3 =>
      let inner := gj16_maj3Eval_cert k
      let outer := gj16_table1_maj3_3_cert.scale (maj3Alpha k) inner.ha₀
      let comp := gj16_thm6_2_normed_composition outer inner
      have ha : maj3Alpha k * (35 / 2 : ℚ) = maj3Alpha (k + 3) := by
        dsimp only [maj3Alpha]; ring
      have hc : maj3Alpha k * 19 + (27 : ℚ) * maj3Gamma k = maj3Gamma (k + 3) := by
        dsimp only [maj3Gamma]; ring
      let comp' : NormedConicalDualCert (composeFn (maj3Eval 3) (maj3Eval k))
          (maj3Alpha (k + 3)) (maj3Alpha (k + 3)) 1 1 (maj3Gamma (k + 3)) :=
        ha ▸ hc ▸ comp
      comp'.reindex (finCongr (by rw [pow_add]; ring : 27 * 3 ^ k = 3 ^ (k + 3)))
        (maj3Eval_add3 k)

/-- Explicit rational base comparison `(2596 / 1000)^3 < 35 / 2` and uniform exponential lower bound
`(19 / 20) * (2596 / 1000)^k ≤ maj3Alpha k` and `(25 / 28) * (35 / 2)^k ≤ maj3Alpha k ^ 3`
for every `k : Nat`. -/
theorem maj3Alpha_exp_lower_bounds :
    (2596 / 1000 : ℚ) ^ 3 < 35 / 2 ∧
    ∀ k : Nat,
      (19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ k ≤ maj3Alpha k ∧
      (25 / 28 : ℚ) * (35 / 2 : ℚ) ^ k ≤ maj3Alpha k ^ 3 := by
  have hbase : (2596 / 1000 : ℚ) ^ 3 < 35 / 2 := by norm_num
  refine ⟨hbase, ?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => dsimp only [maj3Alpha]; constructor <;> norm_num
      | 1 => dsimp only [maj3Alpha]; constructor <;> norm_num
      | 2 => dsimp only [maj3Alpha]; constructor <;> norm_num
      | m + 3 =>
          obtain ⟨h1, h2⟩ := ih m (by omega)
          dsimp only [maj3Alpha]
          constructor
          · calc (19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ (m + 3)
                = (2596 / 1000 : ℚ) ^ 3 * ((19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ m) := by
                  rw [pow_add]; ring
              _ ≤ (35 / 2 : ℚ) * ((19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ m) := by
                  have hp : (0 : ℚ) ≤ (19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ m := by positivity
                  nlinarith
              _ ≤ (35 / 2 : ℚ) * maj3Alpha m := by linarith
          · calc (25 / 28 : ℚ) * (35 / 2 : ℚ) ^ (m + 3)
                = (35 / 2 : ℚ) ^ 3 * ((25 / 28 : ℚ) * (35 / 2 : ℚ) ^ m) := by
                  rw [pow_add]; ring
              _ ≤ (35 / 2 : ℚ) ^ 3 * maj3Alpha m ^ 3 := by linarith
              _ = ((35 / 2 : ℚ) * maj3Alpha m) ^ 3 := by ring

/-- **Göös–Jayram Theorem 2.2 (`gj16_thm2_2_maj3_approx_deg`):**
For every `k : Nat`, every `0 ≤ ε ≤ 1 / 4` satisfying `(maj3Gamma k : ℝ) * ε ≤ (maj3Alpha k : ℝ) / 4`,
and every `d` with `HasApproxConicalDeg (maj3Eval k) ε d`, we have
`(maj3Alpha k : ℝ) / 5 ≤ (d : ℝ)` and `(19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k ≤ (d : ℝ)`. -/
theorem gj16_thm2_2_maj3_approx_deg {k d : Nat} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_quarter : ε ≤ 1 / 4)
    (hcε : (maj3Gamma k : ℝ) * ε ≤ (maj3Alpha k : ℝ) / 4)
    (happrox : HasApproxConicalDeg (maj3Eval k) ε d) :
    (maj3Alpha k : ℝ) / 5 ≤ (d : ℝ) ∧
    (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k ≤ (d : ℝ) := by
  let certℝ := (gj16_maj3Eval_cert k).castField ℝ
  have hcert : NormedConicalDualCert (maj3Eval k)
      (maj3Alpha k : ℝ) (maj3Alpha k : ℝ) 1 1 (maj3Gamma k : ℝ) := by
    simpa using certℝ
  have hlb := (gj16_lemma6_1_approx_deg_lb hcert hε0 hε_quarter hcε happrox).2
  have hexp : (((19 / 20 : ℚ) * (2596 / 1000 : ℚ) ^ k : ℚ) : ℝ) ≤ (maj3Alpha k : ℝ) :=
    Rat.cast_le.mpr (maj3Alpha_exp_lower_bounds.2 k).1
  push_cast at hexp
  exact ⟨hlb, by linarith⟩

/-- **Göös–Jayram Theorem 2.2 at `ε ≤ 1 / 3^k` (`gj16_thm2_2_maj3_inv3k`):**
For every `k ≥ 2` (including all `k ≥ 3`, whether `3 ∣ k` or `3 ∤ k`) and `0 ≤ ε ≤ 1 / 3 ^ k`,
every `ε`-approximate conical junta of width `≤ d` for `maj3Eval k` (`N = 3 ^ k` variables)
satisfies `(maj3Alpha k : ℝ) / 5 ≤ d` and `(19 / 100) * 2.596 ^ k ≤ d`. -/
theorem gj16_thm2_2_maj3_inv3k {k d : Nat} {ε : ℝ}
    (hk : 2 ≤ k) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (3 : ℝ) ^ k)
    (happrox : HasApproxConicalDeg (maj3Eval k) ε d) :
    (maj3Alpha k : ℝ) / 5 ≤ (d : ℝ) ∧
    (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k ≤ (d : ℝ) := by
  have hpow_ge9 : (9 : ℝ) ≤ (3 : ℝ) ^ k := by
    calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hε_q : ε ≤ 1 / 4 := by
    refine le_trans hε ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hg_nn : (0 : ℝ) ≤ (maj3Gamma k : ℝ) :=
    Rat.cast_nonneg.mpr (maj3Alpha_pos_gamma_nonneg k).2
  have hthresh : (maj3Gamma k : ℝ) / (3 : ℝ) ^ k ≤ (maj3Alpha k : ℝ) / 4 := by
    have hq := ((maj3Gamma_bounds k).2 (by omega)).2
    exact_mod_cast hq
  have hcε : (maj3Gamma k : ℝ) * ε ≤ (maj3Alpha k : ℝ) / 4 := by
    calc (maj3Gamma k : ℝ) * ε
        ≤ (maj3Gamma k : ℝ) * (1 / (3 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hε hg_nn
      _ = (maj3Gamma k : ℝ) / (3 : ℝ) ^ k := by ring
      _ ≤ (maj3Alpha k : ℝ) / 4 := hthresh
  exact gj16_thm2_2_maj3_approx_deg hε0 hε_q hcε happrox

/-- **Randomized Decision-Tree Corollary for `NAND^{∘k}` (`gj16_cor_nand_randDT_lb`):**
For all `k ≥ 4`, any randomized decision tree of depth `≤ d` computing `nandEval k` with error
`≤ 1 / 3` satisfies `(1 / 6) * swAlpha ^ k ≤ (12 * k + 1) * d`
(`R_{1/3}^{dt}(NAND^{∘k}) = Ω(swAlpha^k / k)`, while `R_{1/2^k}^{dt}(NAND^{∘k}) ≥ (1 / 6) * swAlpha^k`). -/
theorem gj16_cor_nand_randDT_lb {k d : Nat} (hk : 4 ≤ k) :
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / (2 : ℝ) ^ k → HasRandDTDepth (nandEval k) ε d →
      (1 / 6 : ℝ) * swAlpha ^ k ≤ (d : ℝ)) ∧
    (HasRandDTDepth (nandEval k) (1 / 3) d →
      (1 / 6 : ℝ) * swAlpha ^ k ≤ ((12 * k + 1 : Nat) : ℝ) * (d : ℝ)) := by
  refine ⟨fun hε0 hε hdt => (gj16_thm2_1_nand_inv2k hk hε0 hε (randDT_to_approxConicalDeg hdt)).2.1,
    fun hdt => ?_⟩
  have hamp := randDT_majority_amplify (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1 / 2) hdt (6 * k)
  have herr_le : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * k) ≤ 1 / (2 : ℝ) ^ k := by
    have hbase : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 6 ≤ (1 / 2 : ℝ) := by norm_num
    calc (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * k)
        = ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 6) ^ k := pow_mul _ 6 k
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = 1 / (2 : ℝ) ^ k := one_div_pow 2 k
  have herr_nn : (0 : ℝ) ≤ (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * k) := by positivity
  have hdeg := (gj16_thm2_1_nand_inv2k hk herr_nn herr_le (randDT_to_approxConicalDeg hamp)).2.1
  have hcast : (((2 * (6 * k) + 1) * d : Nat) : ℝ) = ((12 * k + 1 : Nat) : ℝ) * (d : ℝ) := by
    have hnat : (2 * (6 * k) + 1) * d = (12 * k + 1) * d := by ring
    rw [hnat]; push_cast; rfl
  rwa [hcast] at hdeg

/-- **Randomized Decision-Tree Corollary for `Maj_3^{∘k}` (`gj16_cor_maj3_randDT_lb`):**
For all `k ≥ 2` (including all `k ≥ 3`, both `3 ∣ k` and `3 ∤ k`),
`R_{1/3^k}^{dt}(Maj_3^{∘k}) ≥ (19 / 100) * 2.596 ^ k` and
`(19 / 100) * 2.596 ^ k ≤ (20 * k + 1) * R_{1/3}^{dt}(Maj_3^{∘k})`. -/
theorem gj16_cor_maj3_randDT_lb {k d : Nat} (hk : 2 ≤ k) :
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / (3 : ℝ) ^ k → HasRandDTDepth (maj3Eval k) ε d →
      (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k ≤ (d : ℝ)) ∧
    (HasRandDTDepth (maj3Eval k) (1 / 3) d →
      (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k ≤ ((20 * k + 1 : Nat) : ℝ) * (d : ℝ)) := by
  refine ⟨fun hε0 hε hdt => (gj16_thm2_2_maj3_inv3k hk hε0 hε (randDT_to_approxConicalDeg hdt)).2,
    fun hdt => ?_⟩
  have hamp := randDT_majority_amplify (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1 / 2) hdt (10 * k)
  have herr_le : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (10 * k) ≤ 1 / (3 : ℝ) ^ k := by
    have hbase : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 10 ≤ (1 / 3 : ℝ) := by norm_num
    calc (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (10 * k)
        = ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 10) ^ k := pow_mul _ 10 k
      _ ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = 1 / (3 : ℝ) ^ k := one_div_pow 3 k
  have herr_nn : (0 : ℝ) ≤ (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (10 * k) := by positivity
  have hdeg := (gj16_thm2_2_maj3_inv3k hk herr_nn herr_le (randDT_to_approxConicalDeg hamp)).2
  have hcast : (((2 * (10 * k) + 1) * d : Nat) : ℝ) = ((20 * k + 1 : Nat) : ℝ) * (d : ℝ) := by
    have hnat : (2 * (10 * k) + 1) * d = (20 * k + 1) * d := by ring
    rw [hnat]; push_cast; rfl
  rwa [hcast] at hdeg

end PNP.GJ16NandAndMaj3CertsCore
