/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Urquhart87ResolutionClauseWidthCore

/-!
# Urquhart (1987) Exponential Resolution Lower Bound, Expander Existence, & Sharpness Contrasts

This module proves the flagship theorems of Alasdair Urquhart, *Hard examples for resolution*,
Journal of the ACM 34(1):209–219 (1987), `doi:10.1145/7531.8928`, together with unconditional
existence of constant-degree linear expanders and matching sharpness contrasts:

1. **Urquhart (1987) Theorem 1 (`urquhart87_expander_tseitin_exp_res_lb`):**
   - For every connected bounded-degree (`≤ d`, `1 ≤ d`) `α`-edge-expander (`0 < α`) `G` on `n`
     vertices with odd charge `σ`, every general DAG Resolution refutation `π` of `tseitinCNF G σ`
     has clause width `≥ α * n / 3` and size `≥ 2 ^ ((α ^ 2 / (288 * d)) * n)` (for all `n` above
     the explicit threshold `max (6 * (d + 2) / α) (288 * d / α ^ 2)`).
2. **Unconditional Existence of Constant-Degree Linear Expanders
   (`urquhart87_exists_linear_expander_family`):**
   - Proves via elementary `Finset` / permutation counting over `8`-tuples in `Equiv.Perm (Fin m)`
     (Pinsker 1973 / Urquhart 1987 Section 5) that for EVERY `m ≥ 80`, there exists a connected
     `8`-regular bipartite multigraph `G` on `2 * m` vertices with exact linear edge-expansion
     `α = 1 / 80` (`HasEdgeExpansion G (1 / 80)`).
   - Combines with Theorem 1 to yield **`urquhart87_infinite_hard_cnf_family`**: an unconditional
     infinite family of constant-width (`≤ 8`), linear-size (`≤ 128 * n` clauses over `4 * n`
     variables) unsatisfiable CNFs requiring `Ω(n)` Resolution width and `2 ^ Ω(n)` general DAG
     Resolution size.
3. **Concrete Small-Graph Witnesses (`C_4`, `K_4`, `K_{3,3}`):**
   - Verifies exact odd-charge unsatisfiability, even-charge satisfiability, regularity,
     connectivity, and an explicit 15-step width-2 general DAG Resolution refutation on `C_4`.
4. **Path-Graph Sharpness Contrast (`pathGraph_linear_width2_res_refutation`):**
   - On the path graph `P_n` (`n ≥ 2`, max degree `≤ 2`, Urquhart expansion `e(P_n) = 1`), every
     odd-charge Tseitin formula `tseitinCNF (pathGraph n hn) σ` admits an explicit `(2 * n - 1)`-
     step, width-`≤ 2` general DAG Resolution refutation, proving that linear expansion is strictly
     necessary for superlinear Resolution size and width.
5. **Gaussian Elimination / `Res(⊕)` Contrast (`urquhart87_gaussian_elim_linear_refutation`):**
   - Formalizes `LinearResProof` (`𝔽₂`-linear equation addition over edge variables), proves
     soundness, and constructs an explicit `(2 * |V| - 1)`-step refutation for EVERY odd-charge
     Tseitin graph (including the hard `8`-regular expanders), giving an unconditional exponential
     separation between general DAG Resolution (`2 ^ Ω(n)`) and `Res(⊕)` (`O(n)`).
-/

set_option autoImplicit false

namespace PNP.Urquhart87TseitinExpResLBTheorem

open PNP.Urquhart87ExpanderTseitinCore
open PNP.Urquhart87ResolutionClauseWidthCore

/-! ## Section 1: Urquhart (1987) Main Exponential Lower Bound Theorem -/

/-- Any connected graph with at least `2` vertices has at least `1` edge. -/
theorem one_le_numE_of_connected {G : UrqGraph} (hconn : G.IsConnected)
    (hn : 2 ≤ G.numV) : 1 ≤ G.numE := by
  have hwalk : ∀ {a b : Fin G.numV}, EdgeWalk G a b → a ≠ b → 1 ≤ G.numE := by
    intro a b p hne
    cases p with
    | nil _ => exact absurd rfl hne
    | cons e _ _ => have := e.isLt; omega
  let v0 : Fin G.numV := ⟨0, by omega⟩
  let v1 : Fin G.numV := ⟨1, by omega⟩
  have hne : v0 ≠ v1 := by
    intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  obtain ⟨p⟩ := hconn v0 v1
  exact hwalk p hne

/-- **Urquhart (1987) Theorem 1 (`urquhart87_expander_tseitin_exp_res_lb`):**
For every connected bounded-degree (`≤ d`, `1 ≤ d`) `α`-edge-expander (`0 < α`) `G` on `n = G.numV`
vertices (`3 ≤ n`) with odd charge `σ`, every general DAG Resolution refutation `π` of
`tseitinCNF G σ` satisfies:
1. **Linear width:** `α * n / 3 ≤ π.width`.
2. **Exponential size:** whenever `6 * (d + 2 : ℝ) ≤ α * n` and `288 * d ≤ α ^ 2 * n`,
   `(2 : ℝ) ^ ((α ^ 2 / (288 * d)) * n) ≤ π.size`. -/
theorem urquhart87_expander_tseitin_exp_res_lb (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) {d : ℕ} (hd : 1 ≤ d) (hdeg : G.IsBoundedDeg d)
    {α : ℝ} (hα : 0 < α) (hexp : HasEdgeExpansion G α)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ)
    (π : ResProof (tseitinCNF G σ)) :
    α * (G.numV : ℝ) / 3 ≤ (π.width : ℝ) ∧
      (6 * ((d + 2 : ℕ) : ℝ) ≤ α * (G.numV : ℝ) →
        288 * (d : ℝ) ≤ α ^ 2 * (G.numV : ℝ) →
        (2 : ℝ) ^ ((α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ)) ≤ (π.size : ℝ)) := by
  have hwid : α * (G.numV : ℝ) / 3 ≤ (π.width : ℝ) :=
    urquhart87_res_width_ge_alpha_div_three G hconn hn σ hodd hα.le hexp π
  refine ⟨hwid, fun hthresh1 hthresh2 => ?_⟩
  set W : ℕ := Nat.ceil (α * (G.numV : ℝ) / 3)
  have hW_all : ∀ π' : ResProof (tseitinCNF G σ), W ≤ π'.width := fun π' =>
    Nat.ceil_le.mpr (urquhart87_res_width_ge_alpha_div_three G hconn hn σ hodd hα.le hexp π')
  have hsize_nat : 2 ^ (((W - d - 1) / 2) ^ 2 / (2 * G.numE)) ≤ π.size :=
    dag_res_size_ge_two_pow_of_width_lb
      (fun _ hC => tseitinCNF_clause_width_le hdeg hC) hW_all π
  set b : ℕ := (W - d - 1) / 2
  set q : ℕ := b ^ 2 / (2 * G.numE)
  have hW_ge : α * (G.numV : ℝ) / 3 ≤ (W : ℝ) := Nat.le_ceil _
  have hW_gt : d + 2 ≤ W := by
    have : ((d + 2 : ℕ) : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hb_real : α * (G.numV : ℝ) / 12 ≤ (b : ℝ) := by
    have h2b : W - d - 1 ≤ 2 * b + 1 := by omega
    have h2br : ((W - d - 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast h2b
    have hsub : ((W - d - 1 : ℕ) : ℝ) = (W : ℝ) - (d : ℝ) - 1 := by
      have h1 : d + 1 ≤ W := by omega
      have h2 : d ≤ W := by omega
      rw [Nat.cast_sub (by omega : 1 ≤ W - d), Nat.cast_sub h2]
      push_cast
      ring
    have hd2 : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
    linarith
  have hE_pos : 0 < 2 * G.numE := by
    have := one_le_numE_of_connected hconn (by omega)
    omega
  have hE_le : (2 * G.numE : ℝ) ≤ (d : ℝ) * (G.numV : ℝ) := by
    have h := G.two_mul_numE_le_of_isBoundedDeg hdeg
    exact_mod_cast h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (G.numV : ℝ) := by exact_mod_cast (by omega : 0 < G.numV)
  have h2E_pos : (0 : ℝ) < (2 * G.numE : ℝ) := by exact_mod_cast hE_pos
  have hq_real : (α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ) ≤ (q : ℝ) := by
    have hdiv_real : (b : ℝ) ^ 2 / (2 * G.numE : ℝ) ≤ (q : ℝ) + 1 := by
      have hnat : b ^ 2 ≤ (q + 1) * (2 * G.numE) := by
        have hmod := Nat.mod_lt (b ^ 2) hE_pos
        have hdm := Nat.div_add_mod (b ^ 2) (2 * G.numE)
        have hmul : q * (2 * G.numE) = (2 * G.numE) * (b ^ 2 / (2 * G.numE)) := by
          simp [q, mul_comm]
        nlinarith
      have hnatr : (b : ℝ) ^ 2 ≤ ((q : ℝ) + 1) * (2 * G.numE : ℝ) := by exact_mod_cast hnat
      exact (div_le_iff₀ h2E_pos).mpr hnatr
    have hfrac : (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) ≤ (b : ℝ) ^ 2 / (2 * G.numE : ℝ) := by
      rw [le_div_iff₀ h2E_pos]
      have hsq : (α * (G.numV : ℝ) / 12) ^ 2 ≤ (b : ℝ) ^ 2 := by
        have hnn : 0 ≤ α * (G.numV : ℝ) / 12 := by positivity
        nlinarith
      have hmul :
          (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) * (2 * G.numE : ℝ) ≤
            (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) * ((d : ℝ) * (G.numV : ℝ)) := by
        have hnn : 0 ≤ (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hE_le hnn
      have hsimp :
          (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) * ((d : ℝ) * (G.numV : ℝ)) =
            (α * (G.numV : ℝ) / 12) ^ 2 := by
        field_simp
        ring
      linarith
    have hge1 : (1 : ℝ) ≤ (α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ) := by
      have hden : (0 : ℝ) < 288 * (d : ℝ) := by positivity
      rw [show (α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ) =
        (α ^ 2 * (G.numV : ℝ)) / (288 * (d : ℝ)) by ring]
      exact (one_le_div hden).mpr hthresh2
    have hhalf :
        (α ^ 2 / (144 * (d : ℝ))) * (G.numV : ℝ) =
          2 * ((α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ)) := by ring
    linarith
  have hpow_le : (2 : ℝ) ^ ((α ^ 2 / (288 * (d : ℝ))) * (G.numV : ℝ)) ≤ ((2 ^ q : ℕ) : ℝ) := by
    have hcast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ (q : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [hcast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq_real
  have hsize_real : ((2 ^ q : ℕ) : ℝ) ≤ (π.size : ℝ) := by exact_mod_cast hsize_nat
  exact hpow_le.trans hsize_real

/-! ## Section 2: Unconditional Existence of Constant-Degree Linear Expanders -/

/-- `8`-regular bipartite multigraph on `2 * m` vertices generated by an `8`-tuple of permutations
`πs : Fin 8 → Equiv.Perm (Fin m)`. Edge `i * m + u` connects left vertex `u` to right vertex
`m + πs i u`. -/
def bipartitePermGraph (m : ℕ) (hm : 0 < m) (πs : Fin 8 → Equiv.Perm (Fin m)) : UrqGraph where
  numV := 2 * m
  numE := 8 * m
  endpoints := fun e =>
    let i : Fin 8 := ⟨e.val / m, Nat.div_lt_of_lt_mul (by have := e.isLt; omega)⟩
    let u : Fin m := ⟨e.val % m, Nat.mod_lt e.val hm⟩
    (⟨u.val, by omega⟩, ⟨m + (πs i u).val, by omega⟩)
  no_loop := fun e => by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have hlt := Nat.mod_lt e.val hm
    omega

/-- Every `bipartitePermGraph m hm πs` is strictly `8`-regular. -/
theorem bipartitePermGraph_isRegular (m : ℕ) (hm : 0 < m) (πs : Fin 8 → Equiv.Perm (Fin m)) :
    (bipartitePermGraph m hm πs).IsRegular 8 := by
  intro v
  unfold UrqGraph.degree
  by_cases hv : v.val < m
  · have hcard : (Finset.univ : Finset (Fin 8)).card =
        ((bipartitePermGraph m hm πs).incEdges v).card := by
      refine Finset.card_bij (fun (i : Fin 8) _ => ⟨i.val * m + v.val, by
          dsimp [bipartitePermGraph]; have hi : i.val + 1 ≤ 8 := i.isLt; nlinarith⟩) ?_ ?_ ?_
      · intro i _
        rw [UrqGraph.mem_incEdges]
        left
        apply Fin.ext
        dsimp only [bipartitePermGraph]
        rw [Nat.mul_add_mod_of_lt hv]
      · intro i₁ _ i₂ _ h
        have hval := congrArg Fin.val h
        dsimp only at hval
        apply Fin.ext
        have hdiv : (m * i₁.val + v.val) / m = (m * i₂.val + v.val) / m := by
          rw [mul_comm m i₁.val, mul_comm m i₂.val]
          exact congrArg (· / m) hval
        rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hv] at hdiv
        omega
      · intro e he
        rw [UrqGraph.mem_incEdges] at he
        rcases he with h1 | h2
        · have h1v := congrArg Fin.val h1
          dsimp only [bipartitePermGraph] at h1v
          let i : Fin 8 := ⟨e.val / m, Nat.div_lt_of_lt_mul (by
            have hlt : e.val < 8 * m := e.isLt; omega)⟩
          refine ⟨i, Finset.mem_univ i, Fin.ext ?_⟩
          dsimp only [i]
          have hdm := Nat.div_add_mod e.val m
          rw [h1v] at hdm
          linarith
        · exfalso
          have h2v := congrArg Fin.val h2
          dsimp only [bipartitePermGraph] at h2v
          omega
    rw [← hcard, Finset.card_univ, Fintype.card_fin]
  · have hvm : m ≤ v.val := by omega
    have hlt : v.val - m < m := by
      have hvlt : v.val < 2 * m := v.isLt
      omega
    let w : Fin m := ⟨v.val - m, hlt⟩
    have hcard : (Finset.univ : Finset (Fin 8)).card =
        ((bipartitePermGraph m hm πs).incEdges v).card := by
      refine Finset.card_bij
        (fun (i : Fin 8) _ => ⟨i.val * m + ((πs i).symm w).val, by
          dsimp [bipartitePermGraph]
          have hi : i.val + 1 ≤ 8 := i.isLt
          have hu := ((πs i).symm w).isLt
          nlinarith⟩) ?_ ?_ ?_
      · intro i _
        rw [UrqGraph.mem_incEdges]
        right
        apply Fin.ext
        dsimp only [bipartitePermGraph]
        have hu : ((πs i).symm w).val < m := ((πs i).symm w).isLt
        have hdiv : (i.val * m + ((πs i).symm w).val) / m = i.val := by
          rw [mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hu, add_zero]
        have hmod : (i.val * m + ((πs i).symm w).val) % m = ((πs i).symm w).val :=
          Nat.mul_add_mod_of_lt hu
        have hi_eq : (⟨(i.val * m + ((πs i).symm w).val) / m,
            Nat.div_lt_of_lt_mul (by
              have hi : i.val + 1 ≤ 8 := i.isLt; nlinarith)⟩ : Fin 8) = i :=
          Fin.ext hdiv
        have hu_eq : (⟨(i.val * m + ((πs i).symm w).val) % m,
            Nat.mod_lt _ hm⟩ : Fin m) = (πs i).symm w := Fin.ext hmod
        rw [hi_eq, hu_eq, Equiv.apply_symm_apply]
        dsimp only [w]
        omega
      · intro i₁ _ i₂ _ h
        have hval := congrArg Fin.val h
        dsimp only at hval
        apply Fin.ext
        have hdiv : (m * i₁.val + ((πs i₁).symm w).val) / m =
            (m * i₂.val + ((πs i₂).symm w).val) / m := by
          rw [mul_comm m i₁.val, mul_comm m i₂.val]
          exact congrArg (· / m) hval
        rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
          Nat.div_eq_of_lt ((πs i₁).symm w).isLt, Nat.div_eq_of_lt ((πs i₂).symm w).isLt] at hdiv
        omega
      · intro e he
        rw [UrqGraph.mem_incEdges] at he
        rcases he with h1 | h2
        · exfalso
          have h1v := congrArg Fin.val h1
          dsimp only [bipartitePermGraph] at h1v
          have := Nat.mod_lt e.val hm
          omega
        · have h2v := congrArg Fin.val h2
          dsimp only [bipartitePermGraph] at h2v
          let i : Fin 8 := ⟨e.val / m, Nat.div_lt_of_lt_mul (by
            have hlt : e.val < 8 * m := e.isLt; omega)⟩
          let u : Fin m := ⟨e.val % m, Nat.mod_lt e.val hm⟩
          have hpi : πs i u = w := Fin.ext (by
            dsimp only [w, i, u]
            omega)
          have hu_eq : (πs i).symm w = u := by rw [← hpi, Equiv.symm_apply_apply]
          refine ⟨i, Finset.mem_univ i, Fin.ext ?_⟩
          rw [hu_eq]
          dsimp only [i, u]
          linarith [Nat.div_add_mod e.val m]
    rw [← hcard, Finset.card_univ, Fintype.card_fin]

/-- Left projection of a vertex subset `U ⊆ Fin (2 * m)` onto `Fin m`. -/
def leftPart (m : ℕ) (U : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun u => (⟨u.val, by omega⟩ : Fin (2 * m)) ∈ U

/-- Right projection of a vertex subset `U ⊆ Fin (2 * m)` onto `Fin m`. -/
def rightPart (m : ℕ) (U : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun v => (⟨m + v.val, by omega⟩ : Fin (2 * m)) ∈ U

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Cardinality splits additively between left and right bipartition halves. -/
theorem card_eq_leftPart_add_rightPart (m : ℕ) (U : Finset (Fin (2 * m))) :
    U.card = (leftPart m U).card + (rightPart m U).card := by
  let U_L := U.filter fun x => x.val < m
  let U_R := U.filter fun x => ¬ (x.val < m)
  have hsplit : U.card = U_L.card + U_R.card := (card_filter_add_not U (fun x => x.val < m)).symm
  have hL : (leftPart m U).card = U_L.card := by
    refine Finset.card_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
    · intro u hu
      simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_filter.mpr ⟨hu, u.isLt⟩
    · intro u₁ _ u₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro x hx
      obtain ⟨hxU, hxm⟩ := Finset.mem_filter.mp hx
      refine ⟨⟨x.val, hxm⟩, ?_, Fin.ext rfl⟩
      simp [leftPart, hxU]
  have hR : (rightPart m U).card = U_R.card := by
    refine Finset.card_bij (fun v _ => (⟨m + v.val, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
    · intro v hv
      simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_filter.mpr ⟨hv, ?_⟩
      dsimp only; omega
    · intro v₁ _ v₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro x hx
      obtain ⟨hxU, hxm⟩ := Finset.mem_filter.mp hx
      have hlt : x.val - m < m := by have := x.isLt; omega
      have hge : m ≤ x.val := by omega
      refine ⟨⟨x.val - m, hlt⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxEq : (⟨m + (x.val - m), by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp only; omega)
      rwa [hxEq]
  omega

/-- Exact boundary count of `bipartitePermGraph m hm πs` as the sum over all `8` permutations of
forward (`A → Bᶜ`) and backward (`Aᶜ → B`) escapes. -/
theorem bipartitePermGraph_edgeBoundary_card (m : ℕ) (hm : 0 < m)
    (πs : Fin 8 → Equiv.Perm (Fin m)) (U : Finset (Fin (2 * m))) :
    ((bipartitePermGraph m hm πs).edgeBoundary U).card =
      ∑ i : Fin 8,
        (((leftPart m U).filter fun u => πs i u ∉ rightPart m U).card +
          ((leftPart m U)ᶜ.filter fun u => πs i u ∈ rightPart m U).card) := by
  let A := leftPart m U
  let B := rightPart m U
  let S : Finset (Fin 8 × Fin m) :=
    Finset.univ.filter fun p => (p.2 ∈ A ∧ πs p.1 p.2 ∉ B) ∨ (p.2 ∉ A ∧ πs p.1 p.2 ∈ B)
  have hbij : ((bipartitePermGraph m hm πs).edgeBoundary U).card = S.card := by
    refine Finset.card_bij
      (fun e _ =>
        (⟨e.val / m, Nat.div_lt_of_lt_mul (by have hlt : e.val < 8 * m := e.isLt; omega)⟩,
         ⟨e.val % m, Nat.mod_lt e.val hm⟩)) ?_ ?_ ?_
    · intro e he
      have he' := (UrqGraph.mem_edgeBoundary (bipartitePermGraph m hm πs) U e).mp he
      dsimp only [bipartitePermGraph] at he'
      simp only [S, A, B, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he'
    · intro e₁ _ e₂ _ h
      have h1 := congrArg (fun p : Fin 8 × Fin m => p.1.val) h
      have h2 := congrArg (fun p : Fin 8 × Fin m => p.2.val) h
      dsimp only at h1 h2
      apply Fin.ext
      rw [← Nat.div_add_mod e₁.val m, ← Nat.div_add_mod e₂.val m, h1, h2]
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let e : Fin (8 * m) := ⟨p.1.val * m + p.2.val, by
        have hi : p.1.val + 1 ≤ 8 := p.1.isLt; have := p.2.isLt; nlinarith⟩
      have hdiv : e.val / m = p.1.val := by
        dsimp only [e]
        rw [mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, add_zero]
      have hmod : e.val % m = p.2.val := Nat.mul_add_mod_of_lt p.2.isLt
      have hp1 : (⟨e.val / m, Nat.div_lt_of_lt_mul (by
          have hlt : e.val < 8 * m := e.isLt; omega)⟩ : Fin 8) = p.1 :=
        Fin.ext hdiv
      have hp2 : (⟨e.val % m, Nat.mod_lt e.val hm⟩ : Fin m) = p.2 := Fin.ext hmod
      refine ⟨e, ?_, Prod.ext hp1 hp2⟩
      apply (UrqGraph.mem_edgeBoundary (bipartitePermGraph m hm πs) U e).mpr
      have he1 : ((bipartitePermGraph m hm πs).endpoints e).1 =
          (⟨p.2.val, show p.2.val < 2 * m by omega⟩ : Fin (2 * m)) :=
        Fin.ext hmod
      have he2 : ((bipartitePermGraph m hm πs).endpoints e).2 =
          (⟨m + (πs p.1 p.2).val, show m + (πs p.1 p.2).val < 2 * m by omega⟩ : Fin (2 * m)) := by
        apply Fin.ext
        dsimp only [bipartitePermGraph]
        rw [hp1, hp2]
      rw [he1, he2]
      simp only [A, B, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
  rw [hbij]
  have hS : S.card =
      ∑ i : Fin 8, (Finset.univ.filter fun u : Fin m =>
        (u ∈ A ∧ πs i u ∉ B) ∨ (u ∉ A ∧ πs i u ∈ B)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdisj : Disjoint
      (A.filter fun u => πs i u ∉ B)
      (Aᶜ.filter fun u => πs i u ∈ B) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hu2).1) (Finset.mem_filter.mp hu1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]

/-- Deterministic imbalance lower bound for a single permutation `σ`: at least `|A| - |B|` elements
of `A` map outside `B`. -/
theorem card_perm_escape_ge_sub {m : ℕ} (σ : Equiv.Perm (Fin m)) (A B : Finset (Fin m)) :
    A.card - B.card ≤ (A.filter fun u => σ u ∉ B).card := by
  have hsplit : (A.filter fun u => σ u ∈ B).card + (A.filter fun u => σ u ∉ B).card = A.card :=
    card_filter_add_not A (fun u => σ u ∈ B)
  have hle : (A.filter fun u => σ u ∈ B).card ≤ B.card := by
    calc
      (A.filter fun u => σ u ∈ B).card
          = ((A.filter fun u => σ u ∈ B).image σ).card :=
            (Finset.card_image_of_injective _ σ.injective).symm
      _ ≤ B.card := Finset.card_le_card fun y hy => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_filter.mp hu).2
  omega

/-- Deterministic reverse-imbalance lower bound: at least `|B| - |A|` elements outside `A` map
into `B`. -/
theorem card_perm_reverse_escape_ge_sub {m : ℕ} (σ : Equiv.Perm (Fin m)) (A B : Finset (Fin m)) :
    B.card - A.card ≤ (Aᶜ.filter fun u => σ u ∈ B).card := by
  have heq : (Aᶜ.filter fun u => σ u ∈ B).card = (B.filter fun v => σ.symm v ∉ A).card := by
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huA, hσB⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hσB, by simpa using Finset.mem_compl.mp huA⟩
    · intro u₁ _ u₂ _ h; exact σ.injective h
    · intro v hv
      obtain ⟨hvB, hsym⟩ := Finset.mem_filter.mp hv
      exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hsym, by simpa using hvB⟩,
        Equiv.apply_symm_apply σ v⟩
  rw [heq]
  exact card_perm_escape_ge_sub σ.symm B A

/-- Exact counting bound on permutations `σ ∈ Perm (Fin m)` mapping all but at most `r` elements of
`A` into `B`:
`m.choose a * |{σ | |{u ∈ A | σ u ∉ B}| ≤ r}| ≤ m! * ∑_{t ≤ r} b.choose (a - t) * (m - b).choose t`. -/
theorem card_perm_small_escape_le {m : ℕ} (A B : Finset (Fin m)) (r : ℕ) :
    m.choose A.card *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          (A.filter fun u => σ u ∉ B).card ≤ r).card ≤
      m.factorial *
        ∑ t ∈ Finset.range (r + 1), B.card.choose (A.card - t) * (m - B.card).choose t := by
  classical
  set a := A.card
  set b := B.card
  let GoodS : Finset (Finset (Fin m)) :=
    (Finset.powersetCard a Finset.univ).filter fun S => (S \ B).card ≤ r
  -- Every `σ` with small escape maps `A` to some `S ∈ GoodS`, and each fiber has size `≤ a! * (m - a)!`.
  have hfiber : ∀ S ∈ GoodS,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => A.image σ = S).card ≤
        a.factorial * (m - a).factorial := by
    intro S hS
    have hScard : S.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hAc_card : Aᶜ.card = m - a := by rw [Finset.card_compl, Fintype.card_fin]
    have hSc_card : Sᶜ.card = m - a := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    -- Map each `σ` with `A.image σ = S` injectively to `Perm (Fin a) × Perm (Fin (m - a))`.
    let Ac : Finset (Fin m) := Aᶜ
    let Sc : Finset (Fin m) := Sᶜ
    let eA : A ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a])
    let eS : S ≃ Fin a := Fintype.equivFinOfCardEq (by simp [hScard])
    let eAc : Ac ≃ Fin (m - a) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hAc_card)
    let eSc : Sc ≃ Fin (m - a) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hSc_card)
    let toPermPair :
        {σ : Equiv.Perm (Fin m) // A.image σ = S} →
          Equiv.Perm (Fin a) × Equiv.Perm (Fin (m - a)) := fun ⟨σ, hσ⟩ =>
      let fA : A ≃ S :=
        { toFun := fun x => ⟨σ x.1, hσ ▸ Finset.mem_image_of_mem σ x.2⟩
          invFun := fun y => ⟨σ.symm y.1, by
            have hy : y.1 ∈ A.image σ := hσ.symm ▸ y.2
            obtain ⟨x, hxA, hxy⟩ := Finset.mem_image.mp hy
            have : σ.symm y.1 = x := by rw [← hxy, Equiv.symm_apply_apply]
            exact this ▸ hxA⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }
      let fAc : Ac ≃ Sc :=
        { toFun := fun x => ⟨σ x.1, Finset.mem_compl.mpr fun hyS => by
            have hy : σ x.1 ∈ A.image σ := hσ ▸ hyS
            obtain ⟨z, hzA, hzx⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_compl.mp x.2) (σ.injective hzx ▸ hzA)⟩
          invFun := fun y => ⟨σ.symm y.1, Finset.mem_compl.mpr fun hxA => by
            have hyS : y.1 ∈ S := by
              rw [← hσ]
              exact Finset.mem_image.mpr ⟨σ.symm y.1, hxA, Equiv.apply_symm_apply σ y.1⟩
            exact (Finset.mem_compl.mp y.2) hyS⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }
      ((eA.symm.trans fA).trans eS, (eAc.symm.trans fAc).trans eSc)
    have hinj : Function.Injective toPermPair := by
      intro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ A
      · have hp1 := congrArg (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin (m - a)) =>
            eS.symm (p.1 (eA ⟨x, hx⟩))) hEq
        simp only [toPermPair, Equiv.trans_apply, Equiv.symm_apply_apply] at hp1
        simpa [Equiv.coe_fn_mk] using congrArg Subtype.val hp1
      · have hp2 := congrArg (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin (m - a)) =>
            eSc.symm (p.2 (eAc ⟨x, Finset.mem_compl.mpr hx⟩))) hEq
        simp only [toPermPair, Equiv.trans_apply, Equiv.symm_apply_apply] at hp2
        simpa [Equiv.coe_fn_mk] using congrArg Subtype.val hp2
    have hcard_le :
        Fintype.card {σ : Equiv.Perm (Fin m) // A.image σ = S} ≤
          Fintype.card (Equiv.Perm (Fin a) × Equiv.Perm (Fin (m - a))) :=
      Fintype.card_le_of_injective toPermPair hinj
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin] at hcard_le
    simpa [Fintype.card_subtype] using hcard_le
  -- Bound `GoodS.card` by splitting on `t = (S \ B).card ∈ range (r + 1)`.
  have hGoodS :
      GoodS.card ≤ ∑ t ∈ Finset.range (r + 1), b.choose (a - t) * (m - b).choose t := by
    have hsub : GoodS ⊆ (Finset.range (r + 1)).biUnion fun t =>
        GoodS.filter fun S => (S \ B).card = t := by
      intro S hS
      exact Finset.mem_biUnion.mpr
        ⟨(S \ B).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2),
          Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
    calc
      GoodS.card ≤ ((Finset.range (r + 1)).biUnion fun t =>
          GoodS.filter fun S => (S \ B).card = t).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Finset.range (r + 1), (GoodS.filter fun S => (S \ B).card = t).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.range (r + 1), b.choose (a - t) * (m - b).choose t := by
          refine Finset.sum_le_sum fun t _ => ?_
          let target := Finset.powersetCard (a - t) B ×ˢ Finset.powersetCard t Bᶜ
          have hcard_t : target.card = b.choose (a - t) * (m - b).choose t := by
            simp only [target, Finset.card_product, Finset.card_powersetCard, Finset.card_compl,
              Fintype.card_fin, b]
          rw [← hcard_t]
          refine Finset.card_le_card_of_injOn (fun S => (S ∩ B, S \ B)) ?_ ?_
          · intro S hS
            obtain ⟨hSG, ht⟩ := Finset.mem_filter.mp hS
            have hScard : S.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSG).1).2
            have hinter_card : (S ∩ B).card = a - t := by
              have := Finset.card_sdiff_add_card_inter S B
              omega
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hinter_card⟩
            · exact Finset.mem_powersetCard.mpr
                ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ht⟩
          · intro S₁ _ S₂ _ hEq
            have h1 : S₁ ∩ B = S₂ ∩ B := congrArg Prod.fst hEq
            have h2 : S₁ \ B = S₂ \ B := congrArg Prod.snd hEq
            rw [← Finset.sdiff_union_inter S₁ B, ← Finset.sdiff_union_inter S₂ B, h1, h2]
  -- Partition small-escape permutations by `S = A.image σ ∈ GoodS`.
  have hpart :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          (A.filter fun u => σ u ∉ B).card ≤ r).card ≤
        GoodS.card * (a.factorial * (m - a).factorial) := by
    have hsub :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            (A.filter fun u => σ u ∉ B).card ≤ r) ⊆
          GoodS.biUnion fun S => Finset.univ.filter fun σ : Equiv.Perm (Fin m) => A.image σ = S := by
      intro σ hσ
      have hr : (A.filter fun u => σ u ∉ B).card ≤ r := (Finset.mem_filter.mp hσ).2
      have hSmem : A.image σ ∈ GoodS := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_image_of_injective A σ.injective⟩, ?_⟩
        have hsd : (A.image σ \ B).card = (A.filter fun u => σ u ∉ B).card := by
          refine Finset.card_bij (fun y _ => σ.symm y) ?_ ?_ ?_
          · intro y hy
            obtain ⟨hyim, hyB⟩ := Finset.mem_sdiff.mp hy
            obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hyim
            exact Finset.mem_filter.mpr ⟨by simpa using huA, by simpa using hyB⟩
          · intro y₁ _ y₂ _ h; exact σ.symm.injective h
          · intro u hu
            obtain ⟨huA, huB⟩ := Finset.mem_filter.mp hu
            exact ⟨σ u, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem σ huA, huB⟩,
              Equiv.symm_apply_apply σ u⟩
        rw [hsd]; exact hr
      exact Finset.mem_biUnion.mpr ⟨A.image σ, hSmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          (A.filter fun u => σ u ∉ B).card ≤ r).card
          ≤ (GoodS.biUnion fun S =>
              Finset.univ.filter fun σ : Equiv.Perm (Fin m) => A.image σ = S).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ S ∈ GoodS, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => A.image σ = S).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ GoodS, (a.factorial * (m - a).factorial) :=
            Finset.sum_le_sum fun S hS => hfiber S hS
      _ = GoodS.card * (a.factorial * (m - a).factorial) := by simp
  have hfact : m.choose a * (a.factorial * (m - a).factorial) = m.factorial := by
    have ha_le : a ≤ m := by simpa [a] using Finset.card_le_univ A
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial ha_le
  calc
    m.choose a *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          (A.filter fun u => σ u ∉ B).card ≤ r).card
        ≤ m.choose a * (GoodS.card * (a.factorial * (m - a).factorial)) :=
          Nat.mul_le_mul_left _ hpart
    _ = GoodS.card * (m.choose a * (a.factorial * (m - a).factorial)) := by ring
    _ = m.factorial * GoodS.card := by rw [hfact, mul_comm]
    _ ≤ m.factorial *
          ∑ t ∈ Finset.range (r + 1), b.choose (a - t) * (m - b).choose t :=
        Nat.mul_le_mul_left _ hGoodS

/-- Monotonicity of `m.choose k` for `k ≤ m / 2`: `k₁ ≤ k₂ ≤ m / 2 → m.choose k₁ ≤ m.choose k₂`. -/
private theorem choose_mono_le_half {m k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : 2 * k₂ ≤ m) :
    m.choose k₁ ≤ m.choose k₂ := by
  induction h12 with
  | refl => exact le_refl _
  | @step j h1j ih =>
      have hj : 2 * j ≤ m := by omega
      have hstep : m.choose j ≤ m.choose (j + 1) := by
        have hmul : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
          have := Nat.add_one_mul_choose_eq m j
          -- `Nat.choose_succ_right_eq`: `m.choose (j + 1) * (j + 1) = m.choose j * (m - j)`
          have h2 := Nat.choose_succ_right_eq m j
          linarith
        have hle : j + 1 ≤ m - j := by omega
        have : (j + 1) * m.choose j ≤ (j + 1) * m.choose (j + 1) := by
          rw [hmul]
          exact Nat.mul_le_mul_right _ hle
        exact Nat.le_of_mul_le_mul_left this (by omega)
      exact (ih hj).trans hstep

/-- Symmetry-unimodality: if `b ≤ a` and `a + b ≤ m`, then `m.choose b ≤ m.choose a`. -/
private theorem choose_le_choose_of_add_le {m a b : ℕ} (hba : b ≤ a) (hab : a + b ≤ m) :
    m.choose b ≤ m.choose a := by
  by_cases ha : 2 * a ≤ m
  · exact choose_mono_le_half hba ha
  · rw [← Nat.choose_symm (by omega : a ≤ m)]
    exact choose_mono_le_half (by omega) (by omega)

/-- Elementary `ℕ` binomial scaling: `m.choose r ≤ 2 ^ r * (m - k).choose r` whenever
`2 * k + r ≤ m`. -/
private theorem choose_le_two_pow_mul_choose_sub {m k r : ℕ} (h : 2 * k + r ≤ m) :
    m.choose r ≤ 2 ^ r * (m - k).choose r := by
  have hdesc : ∀ j ≤ r, m.descFactorial j ≤ 2 ^ j * (m - k).descFactorial j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        have hfac : m - j ≤ 2 * (m - k - j) := by omega
        have ih' := ih (by omega)
        calc
          (m - j) * m.descFactorial j ≤ (2 * (m - k - j)) * (2 ^ j * (m - k).descFactorial j) :=
            Nat.mul_le_mul hfac ih'
          _ = 2 ^ j * 2 * ((m - k - j) * (m - k).descFactorial j) := by ring
  have hmul : r.factorial * m.choose r ≤ r.factorial * (2 ^ r * (m - k).choose r) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose,
      show r.factorial * (2 ^ r * (m - k).choose r) =
        2 ^ r * (r.factorial * (m - k).choose r) by ring,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc r (le_refl r)
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos r)

/-- Elementary binomial subset-product identity:
`n.choose k * k.choose s = n.choose s * (n - s).choose (k - s)` for `s ≤ k ≤ n`. -/
private theorem choose_mul_step {n k s : ℕ} (hkn : k ≤ n) (hsk : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  have hpos : 0 < s.factorial * (k - s).factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have h1 : (n.choose k * k.choose s) * (s.factorial * (k - s).factorial * (n - k).factorial) =
      n.factorial := by
    calc
      (n.choose k * k.choose s) * (s.factorial * (k - s).factorial * (n - k).factorial)
          = n.choose k * (k.choose s * s.factorial * (k - s).factorial) * (n - k).factorial := by
            ring
      _ = n.choose k * k.factorial * (n - k).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial hsk]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn
  have h2 : (n.choose s * (n - s).choose (k - s)) *
        (s.factorial * (k - s).factorial * (n - k).factorial) = n.factorial := by
    have hsub : n - s - (k - s) = n - k := by omega
    calc
      (n.choose s * (n - s).choose (k - s)) *
          (s.factorial * (k - s).factorial * (n - k).factorial)
          = n.choose s * s.factorial *
              ((n - s).choose (k - s) * (k - s).factorial * (n - s - (k - s)).factorial) := by
            rw [hsub]; ring
      _ = n.choose s * s.factorial * (n - s).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega : k - s ≤ n - s)]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (hsk.trans hkn)
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

/-- Exact four-fold binomial product identity:
`m.choose r * (m - r).choose r * (m - 2*r).choose r * (m - 3*r).choose r =
  (4*r).choose r * (3*r).choose r * (2*r).choose r * m.choose (4*r)`. -/
private theorem choose_four_step_identity (m r : ℕ) (h4r : 4 * r ≤ m) :
    m.choose r * (m - r).choose r * (m - 2 * r).choose r * (m - 3 * r).choose r =
      (4 * r).choose r * (3 * r).choose r * (2 * r).choose r * m.choose (4 * r) := by
  have h1 : m.choose (4 * r) * (4 * r).choose r = m.choose r * (m - r).choose (3 * r) := by
    simpa [show 4 * r - r = 3 * r by omega] using choose_mul_step (n := m) (k := 4 * r) (s := r)
      (by omega) (by omega)
  have h2 : (m - r).choose (3 * r) * (3 * r).choose r =
      (m - r).choose r * (m - 2 * r).choose (2 * r) := by
    simpa [show m - r - r = m - 2 * r by omega, show 3 * r - r = 2 * r by omega] using
      choose_mul_step (n := m - r) (k := 3 * r) (s := r) (by omega) (by omega)
  have h3 : (m - 2 * r).choose (2 * r) * (2 * r).choose r =
      (m - 2 * r).choose r * (m - 3 * r).choose r := by
    simpa [show m - 2 * r - r = m - 3 * r by omega, show 2 * r - r = r by omega] using
      choose_mul_step (n := m - 2 * r) (k := 2 * r) (s := r) (by omega) (by omega)
  calc
    m.choose r * (m - r).choose r * (m - 2 * r).choose r * (m - 3 * r).choose r
        = m.choose r * (m - r).choose r * ((m - 2 * r).choose r * (m - 3 * r).choose r) := by ring
    _ = m.choose r * (m - r).choose r * ((m - 2 * r).choose (2 * r) * (2 * r).choose r) := by
        rw [← h3]
    _ = m.choose r * ((m - r).choose r * (m - 2 * r).choose (2 * r)) * (2 * r).choose r := by ring
    _ = m.choose r * ((m - r).choose (3 * r) * (3 * r).choose r) * (2 * r).choose r := by
        rw [← h2]
    _ = (m.choose r * (m - r).choose (3 * r)) * (3 * r).choose r * (2 * r).choose r := by ring
    _ = (m.choose (4 * r) * (4 * r).choose r) * (3 * r).choose r * (2 * r).choose r := by
        rw [← h1]
    _ = (4 * r).choose r * (3 * r).choose r * (2 * r).choose r * m.choose (4 * r) := by ring

/-- Rapid exponential growth of `m.choose j` from `j = 4 * r` to `j = 12 * r` when `60 * r ≤ m`:
`65536 ^ r * m.choose (4 * r) ≤ m.choose (12 * r)`. -/
private theorem choose_twelve_ge_pow_choose_four (m r : ℕ) (hm : 60 * r ≤ m) :
    65536 ^ r * m.choose (4 * r) ≤ m.choose (12 * r) := by
  have hstep : ∀ t ≤ 8 * r, 4 ^ t * m.choose (4 * r) ≤ m.choose (4 * r + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        have h1 : 4 * m.choose (4 * r + t) ≤ m.choose (4 * r + t + 1) := by
          have hmul : (4 * r + t + 1) * m.choose (4 * r + t + 1) =
              (m - (4 * r + t)) * m.choose (4 * r + t) := by
            have := Nat.choose_succ_right_eq m (4 * r + t)
            linarith
          have hge : 4 * (4 * r + t + 1) ≤ m - (4 * r + t) := by omega
          have : (4 * r + t + 1) * (4 * m.choose (4 * r + t)) ≤
              (4 * r + t + 1) * m.choose (4 * r + t + 1) := by
            rw [hmul]
            calc
              (4 * r + t + 1) * (4 * m.choose (4 * r + t))
                  = (4 * (4 * r + t + 1)) * m.choose (4 * r + t) := by ring
              _ ≤ (m - (4 * r + t)) * m.choose (4 * r + t) := Nat.mul_le_mul_right _ hge
          exact Nat.le_of_mul_le_mul_left this (by omega)
        calc
          4 ^ (t + 1) * m.choose (4 * r) = 4 * (4 ^ t * m.choose (4 * r)) := by rw [pow_succ]; ring
          _ ≤ 4 * m.choose (4 * r + t) := Nat.mul_le_mul_left 4 (ih (by omega))
          _ ≤ m.choose (4 * r + (t + 1)) := by simpa [add_assoc] using h1
  have h8 := hstep (8 * r) (le_refl _)
  have hpow : 4 ^ (8 * r) = 65536 ^ r := by
    rw [pow_mul]
    norm_num
  simpa [hpow, show 4 * r + 8 * r = 12 * r by omega] using h8

/-- Core elementary binomial-ratio bound for `8`-regular expander existence:
for `m ≥ 80`, `1 ≤ b ≤ a`, `a + b ≤ m`, `8 * (a - b) < a + b`, and `r = a / 40`,
the small-escape binomial sum `N = ∑_{t ≤ r} b.choose (a - t) * (m - b).choose t` satisfies
`4 * m ^ 2 * (m.choose a) ^ 2 * N ^ 8 < (m.choose a) ^ 8`. -/
private theorem small_escape_binomial_bound {m a b : ℕ} (hm : 80 ≤ m)
    (hbpos : 1 ≤ b) (hba : b ≤ a) (hab : a + b ≤ m) (hbal : 8 * (a - b) < a + b) :
    let r := a / 40
    let N := ∑ t ∈ Finset.range (r + 1), b.choose (a - t) * (m - b).choose t
    4 * m ^ 2 * (m.choose a) ^ 2 * N ^ 8 < (m.choose a) ^ 8 := by
  intro r N
  -- Note `7 * a < 9 * b` and `16 * a < 9 * m`.
  have h7a : 7 * a < 9 * b := by omega
  have h16a : 16 * a < 9 * m := by omega
  set a' := min a (m - a)
  have ha'_eq : m.choose a = m.choose a' := by
    by_cases h : a ≤ m - a
    · simp [a', min_eq_left h]
    · simp [a', min_eq_right (by omega : m - a ≤ a)]
      exact (Nat.choose_symm (by omega : a ≤ m)).symm
  have ha'_half : 2 * a' ≤ m := by omega
  by_cases hr0 : r = 0
  · -- When `r = 0`, `N = b.choose a ≤ 1` and `m ≤ m.choose a`.
    have hNle : N ≤ 1 := by
      simp only [N, hr0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        Nat.choose_zero_right, mul_one]
      by_cases heq : a = b
      · subst heq; simp
      · have hgt : b < a := by omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    have hN8 : N ^ 8 ≤ 1 := by
      calc N ^ 8 ≤ 1 ^ 8 := Nat.pow_le_pow_left hNle 8
        _ = 1 := by norm_num
    have hchoose_ge : m ≤ m.choose a := by
      rw [ha'_eq]
      have h1 : 1 ≤ a' := by omega
      calc
        m = m.choose 1 := (Nat.choose_one_right m).symm
        _ ≤ m.choose a' := choose_mono_le_half h1 ha'_half
    have hpow6 : 4 * m ^ 2 < (m.choose a) ^ 6 := by
      have h1 : m ^ 6 ≤ (m.choose a) ^ 6 := Nat.pow_le_pow_left hchoose_ge 6
      have h2 : 4 * m ^ 2 < m ^ 6 := by
        have hm2 : 4 < m ^ 4 := by
          have : 80 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
          omega
        nlinarith
      omega
    have hpos2 : 0 < (m.choose a) ^ 2 := Nat.pow_pos (by omega)
    calc
      4 * m ^ 2 * (m.choose a) ^ 2 * N ^ 8
          ≤ 4 * m ^ 2 * (m.choose a) ^ 2 * 1 := Nat.mul_le_mul_left _ hN8
      _ = 4 * m ^ 2 * (m.choose a) ^ 2 := by ring
      _ < (m.choose a) ^ 6 * (m.choose a) ^ 2 := Nat.mul_lt_mul_of_pos_right hpow6 hpos2
      _ = (m.choose a) ^ 8 := by ring
  · -- When `r ≥ 1`, prove `N ^ 2 ≤ m.choose a` and `4 * m ^ 2 < (m.choose a) ^ 2`.
    have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have h60r : 60 * r ≤ m := by omega
    have h12r : 12 * r ≤ a' := by omega
    -- Bound each summand by `(m.choose r) ^ 2`.
    have hterm : ∀ t ∈ Finset.range (r + 1),
        b.choose (a - t) * (m - b).choose t ≤ (m.choose r) ^ 2 := by
      intro t ht
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : b.choose (a - t) ≤ m.choose r := by
        by_cases hle : a - t ≤ b
        · rw [← Nat.choose_symm hle]
          have hsub_le : b - (a - t) ≤ t := by omega
          have ht_half : 2 * t ≤ b := by omega
          calc
            b.choose (b - (a - t)) ≤ b.choose t := choose_mono_le_half hsub_le ht_half
            _ ≤ m.choose t := Nat.choose_le_choose t (by omega)
            _ ≤ m.choose r := choose_mono_le_half htr (by omega)
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      have h2 : (m - b).choose t ≤ m.choose r := by
        calc
          (m - b).choose t ≤ m.choose t := Nat.choose_le_choose t (Nat.sub_le m b)
          _ ≤ m.choose r := choose_mono_le_half htr (by omega)
      calc
        b.choose (a - t) * (m - b).choose t ≤ m.choose r * m.choose r := Nat.mul_le_mul h1 h2
        _ = (m.choose r) ^ 2 := by ring
    have hN_le : N ≤ (r + 1) * (m.choose r) ^ 2 := by
      calc
        N ≤ ∑ _t ∈ Finset.range (r + 1), (m.choose r) ^ 2 := Finset.sum_le_sum hterm
        _ = (r + 1) * (m.choose r) ^ 2 := by simp
    -- Step 2: `m.choose r ^ 4 ≤ 4096 ^ r * m.choose (4 * r)`.
    have h4pow : (m.choose r) ^ 4 ≤ 4096 ^ r * m.choose (4 * r) := by
      have hs1 : m.choose r ≤ 2 ^ r * (m - r).choose r :=
        choose_le_two_pow_mul_choose_sub (by omega)
      have hs2 : m.choose r ≤ 2 ^ r * (m - 2 * r).choose r :=
        choose_le_two_pow_mul_choose_sub (by omega)
      have hs3 : m.choose r ≤ 2 ^ r * (m - 3 * r).choose r :=
        choose_le_two_pow_mul_choose_sub (by omega)
      have hprod : (m.choose r) ^ 4 ≤
          8 ^ r * (m.choose r * (m - r).choose r * (m - 2 * r).choose r * (m - 3 * r).choose r) := by
        have hmul3 := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
        have hmul4 := Nat.mul_le_mul_left (m.choose r) hmul3
        have hpow8 : 2 ^ r * 2 ^ r * 2 ^ r = 8 ^ r := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc
          (m.choose r) ^ 4 = m.choose r * (m.choose r * m.choose r * m.choose r) := by ring
          _ ≤ m.choose r * ((2 ^ r * (m - r).choose r) * (2 ^ r * (m - 2 * r).choose r) *
                (2 ^ r * (m - 3 * r).choose r)) := hmul4
          _ = (2 ^ r * 2 ^ r * 2 ^ r) *
                (m.choose r * (m - r).choose r * (m - 2 * r).choose r * (m - 3 * r).choose r) := by
              ring
          _ = 8 ^ r *
                (m.choose r * (m - r).choose r * (m - 2 * r).choose r * (m - 3 * r).choose r) := by
              rw [hpow8]
      rw [choose_four_step_identity m r (by omega)] at hprod
      have hc4 : (4 * r).choose r ≤ 2 ^ (4 * r) := Nat.choose_le_two_pow (4 * r) r
      have hc3 : (3 * r).choose r ≤ 2 ^ (3 * r) := Nat.choose_le_two_pow (3 * r) r
      have hc2 : (2 * r).choose r ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow (2 * r) r
      have hcoeff : (4 * r).choose r * (3 * r).choose r * (2 * r).choose r ≤ 512 ^ r := by
        calc
          (4 * r).choose r * (3 * r).choose r * (2 * r).choose r
              ≤ 2 ^ (4 * r) * 2 ^ (3 * r) * 2 ^ (2 * r) :=
                Nat.mul_le_mul (Nat.mul_le_mul hc4 hc3) hc2
          _ = 2 ^ (4 * r + 3 * r + 2 * r) := by rw [← pow_add, ← pow_add]
          _ = 2 ^ (9 * r) := by congr 1; omega
          _ = 512 ^ r := by rw [pow_mul]; norm_num
      calc
        (m.choose r) ^ 4
            ≤ 8 ^ r * ((4 * r).choose r * (3 * r).choose r * (2 * r).choose r * m.choose (4 * r)) :=
              hprod
        _ ≤ 8 ^ r * (512 ^ r * m.choose (4 * r)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcoeff)
        _ = (8 * 512) ^ r * m.choose (4 * r) := by rw [mul_pow]; ring
        _ = 4096 ^ r * m.choose (4 * r) := by norm_num
    -- Step 3: `N ^ 2 ≤ m.choose a`.
    have hr1_le : (r + 1) ^ 2 ≤ 16 ^ r := by
      have h2r_gen : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ 2 ^ t := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ k ih =>
            intro _
            by_cases hk : k = 0
            · subst hk; norm_num
            · have := ih (by omega)
              rw [pow_succ]; omega
      have h2r : r + 1 ≤ 2 ^ r := h2r_gen r hrpos
      calc
        (r + 1) ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left h2r 2
        _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ 16 ^ r := Nat.pow_le_pow_left (by omega) r
    have hN2_le : N ^ 2 ≤ m.choose a := by
      rw [ha'_eq]
      calc
        N ^ 2 ≤ ((r + 1) * (m.choose r) ^ 2) ^ 2 := Nat.pow_le_pow_left hN_le 2
        _ = (r + 1) ^ 2 * (m.choose r) ^ 4 := by ring
        _ ≤ 16 ^ r * (4096 ^ r * m.choose (4 * r)) := Nat.mul_le_mul hr1_le h4pow
        _ = (16 * 4096) ^ r * m.choose (4 * r) := by rw [mul_pow]; ring
        _ = 65536 ^ r * m.choose (4 * r) := by norm_num
        _ ≤ m.choose (12 * r) := choose_twelve_ge_pow_choose_four m r h60r
        _ ≤ m.choose a' := choose_mono_le_half h12r ha'_half
    have hN8_le : N ^ 8 ≤ (m.choose a) ^ 4 := by
      calc
        N ^ 8 = (N ^ 2) ^ 4 := by ring
        _ ≤ (m.choose a) ^ 4 := Nat.pow_le_pow_left hN2_le 4
    have hchoose2 : m.choose 2 ≤ m.choose a := by
      rw [ha'_eq]
      exact choose_mono_le_half (by omega) ha'_half
    have h2m_lt : 2 * m < m.choose 2 := by
      rw [Nat.choose_two_right]
      have hprod : 4 * m + 2 ≤ m * (m - 1) := by
        have hm1 : 79 ≤ m - 1 := by omega
        calc
          4 * m + 2 ≤ 5 * m := by omega
          _ ≤ m * 79 := by omega
          _ ≤ m * (m - 1) := Nat.mul_le_mul_left m hm1
      omega
    have h4m2_lt : 4 * m ^ 2 < (m.choose a) ^ 2 := by
      have h1 : 2 * m < m.choose a := lt_of_lt_of_le h2m_lt hchoose2
      nlinarith
    have hpos6 : 0 < (m.choose a) ^ 6 := Nat.pow_pos (by omega)
    calc
      4 * m ^ 2 * (m.choose a) ^ 2 * N ^ 8
          ≤ 4 * m ^ 2 * (m.choose a) ^ 2 * (m.choose a) ^ 4 := Nat.mul_le_mul_left _ hN8_le
      _ = 4 * m ^ 2 * (m.choose a) ^ 6 := by ring
      _ < (m.choose a) ^ 2 * (m.choose a) ^ 6 := Nat.mul_lt_mul_of_pos_right h4m2_lt hpos6
      _ = (m.choose a) ^ 8 := by ring

/-- **Unconditional Existence of Constant-Degree Linear Expanders (Pinsker 1973 / Urquhart 1987):**
For every `m ≥ 80`, there exists a connected `8`-regular graph `G` on `2 * m` vertices (`8 * m`
edges) with linear edge-expansion `HasEdgeExpansion G (1 / 80)`. -/
theorem urquhart87_exists_linear_expander_family (m : ℕ) (hm : 80 ≤ m) :
    ∃ G : UrqGraph,
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      G.IsRegular 8 ∧
      G.IsConnected ∧
      HasEdgeExpansion G (1 / 80 : ℝ) := by
  classical
  have hmpos : 0 < m := by omega
  let Ω := Fin 8 → Equiv.Perm (Fin m)
  have hΩcard : (Finset.univ : Finset Ω).card = m.factorial ^ 8 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  -- A tuple `πs` is bad if some nonempty `U` with `U.card ≤ m` violates `80 * |∂(U)| ≥ |U|`.
  let isBadLeft : Ω → Prop := fun πs =>
    ∃ (A B : Finset (Fin m)),
      1 ≤ B.card ∧ B.card ≤ A.card ∧ A.card + B.card ≤ m ∧
      8 * (A.card - B.card) < A.card + B.card ∧
      ∀ i : Fin 8, (A.filter fun u => πs i u ∉ B).card ≤ A.card / 40
  let isBadRight : Ω → Prop := fun πs =>
    isBadLeft (fun i => (πs i).symm)
  let BadL : Finset Ω := Finset.univ.filter isBadLeft
  let BadR : Finset Ω := Finset.univ.filter isBadRight
  -- Symmetry bijection: `BadR.card = BadL.card`.
  have hsymCard : BadR.card = BadL.card := by
    refine Finset.card_bij (fun πs _ => fun i => (πs i).symm) ?_ ?_ ?_
    · intro πs hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h
      funext i
      exact Equiv.symm_bijective.injective (congrFun h i)
    · intro πs hπ
      refine ⟨fun i => (πs i).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [isBadRight, Equiv.symm_symm]
        exact (Finset.mem_filter.mp hπ).2
      · funext i; exact Equiv.symm_symm (πs i)
  -- Bound `4 * m ^ 2 * BadL.card < m ^ 2 * (m!) ^ 8` by union-bounding over `(a, b)` pairs.
  let Pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p =>
      p.2 ≤ p.1 ∧ p.1 + p.2 ≤ m ∧ 8 * (p.1 - p.2) < p.1 + p.2
  have hPairsCard : Pairs.card ≤ m ^ 2 := by
    calc
      Pairs.card ≤ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).card := Finset.card_filter_le _ _
      _ = m * m := by simp [Finset.card_product]
      _ = m ^ 2 := by ring
  let BadPair (p : ℕ × ℕ) : Finset Ω :=
    Finset.univ.filter fun πs =>
      ∃ (A B : Finset (Fin m)), A.card = p.1 ∧ B.card = p.2 ∧
        ∀ i : Fin 8, (A.filter fun u => πs i u ∉ B).card ≤ p.1 / 40
  have hBadL_sub : BadL ⊆ Pairs.biUnion BadPair := by
    intro πs hπ
    obtain ⟨A, B, hbpos, hba, hab, hbal, hall⟩ := (Finset.mem_filter.mp hπ).2
    have ha_le : A.card ≤ m := by omega
    have hb_le : B.card ≤ m := by omega
    have hpMem : (A.card, B.card) ∈ Pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hba, hab, hbal⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, ha_le⟩
      · exact Finset.mem_Icc.mpr ⟨hbpos, hb_le⟩
    exact Finset.mem_biUnion.mpr ⟨(A.card, B.card), hpMem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, rfl, rfl, hall⟩⟩
  have hBadPair_bound : ∀ p ∈ Pairs, 4 * m ^ 2 * (BadPair p).card < m.factorial ^ 8 := by
    intro p hp
    obtain ⟨hprod, hba, hab, hbal⟩ := Finset.mem_filter.mp hp
    obtain ⟨haIcc, hbIcc⟩ := Finset.mem_product.mp hprod
    have hbpos : 1 ≤ p.2 := (Finset.mem_Icc.mp hbIcc).1
    set a := p.1
    set b := p.2
    set r := a / 40
    set N := ∑ t ∈ Finset.range (r + 1), b.choose (a - t) * (m - b).choose t
    -- Union bound over all `(A, B)` of sizes `(a, b)`.
    let ABs := Finset.powersetCard a (Finset.univ : Finset (Fin m)) ×ˢ
      Finset.powersetCard b (Finset.univ : Finset (Fin m))
    have hAB_sub : BadPair p ⊆ ABs.biUnion fun q =>
        Finset.univ.filter fun πs : Ω =>
          ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r := by
      intro πs hπ
      obtain ⟨A, B, hA, hB, hall⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_biUnion.mpr ⟨(A, B), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩
    have hAB_card : ABs.card = m.choose a * m.choose b := by
      simp [ABs, Finset.card_product, Finset.card_powersetCard]
    have hfiber_le : ∀ q ∈ ABs,
        m.choose a ^ 8 *
            (Finset.univ.filter fun πs : Ω =>
              ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r).card ≤
          m.factorial ^ 8 * N ^ 8 := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hq1c : q.1.card = a := (Finset.mem_powersetCard.mp hq1).2
      have hq2c : q.2.card = b := (Finset.mem_powersetCard.mp hq2).2
      let K : Finset (Equiv.Perm (Fin m)) :=
        Finset.univ.filter fun σ => (q.1.filter fun u => σ u ∉ q.2).card ≤ r
      have hK8 :
          (Finset.univ.filter fun πs : Ω =>
              ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r).card = K.card ^ 8 := by
        let S8 : Finset Ω := Fintype.piFinset fun _ : Fin 8 => K
        have hEq :
            (Finset.univ.filter fun πs : Ω =>
                ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r) = S8 := by
          ext πs
          rw [Finset.mem_filter]
          change (πs ∈ Finset.univ ∧ ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r) ↔
            πs ∈ Fintype.piFinset (fun _ : Fin 8 => K)
          rw [Fintype.mem_piFinset]
          simp [K]
        rw [hEq, Fintype.card_piFinset]
        simp
      rw [hK8]
      have h1 := card_perm_small_escape_le q.1 q.2 r
      rw [hq1c, hq2c] at h1
      have h8 := Nat.pow_le_pow_left h1 8
      simpa [mul_pow] using h8
    have hBP_mul : m.choose a ^ 8 * (BadPair p).card ≤
        (m.choose a * m.choose b) * (m.factorial ^ 8 * N ^ 8) := by
      calc
        m.choose a ^ 8 * (BadPair p).card
            ≤ m.choose a ^ 8 * (ABs.biUnion fun q =>
                Finset.univ.filter fun πs : Ω =>
                  ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hAB_sub)
        _ ≤ m.choose a ^ 8 * ∑ q ∈ ABs,
                (Finset.univ.filter fun πs : Ω =>
                  ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ q ∈ ABs, m.choose a ^ 8 *
                (Finset.univ.filter fun πs : Ω =>
                  ∀ i : Fin 8, (q.1.filter fun u => πs i u ∉ q.2).card ≤ r).card :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ _q ∈ ABs, (m.factorial ^ 8 * N ^ 8) := Finset.sum_le_sum hfiber_le
        _ = (m.choose a * m.choose b) * (m.factorial ^ 8 * N ^ 8) := by simp [hAB_card]
    have hchoose_ba : m.choose b ≤ m.choose a := choose_le_choose_of_add_le hba hab
    have hchoose_pos : 0 < m.choose a := Nat.choose_pos (by omega)
    have hbin := small_escape_binomial_bound hm hbpos hba hab hbal
    have hfact_pos : 0 < m.factorial ^ 8 := Nat.pow_pos (Nat.factorial_pos m)
    have hstrict : m.choose a ^ 8 * (4 * m ^ 2 * (BadPair p).card) <
        m.choose a ^ 8 * m.factorial ^ 8 := by
      calc
        m.choose a ^ 8 * (4 * m ^ 2 * (BadPair p).card)
            = 4 * m ^ 2 * (m.choose a ^ 8 * (BadPair p).card) := by ring
        _ ≤ 4 * m ^ 2 * ((m.choose a * m.choose b) * (m.factorial ^ 8 * N ^ 8)) :=
            Nat.mul_le_mul_left _ hBP_mul
        _ ≤ 4 * m ^ 2 * ((m.choose a * m.choose a) * (m.factorial ^ 8 * N ^ 8)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose_ba))
        _ = (4 * m ^ 2 * (m.choose a) ^ 2 * N ^ 8) * m.factorial ^ 8 := by ring
        _ < (m.choose a) ^ 8 * m.factorial ^ 8 := Nat.mul_lt_mul_of_pos_right hbin hfact_pos
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have hBadL_strict : 4 * m ^ 2 * BadL.card ≤ m ^ 2 * m.factorial ^ 8 := by
    calc
      4 * m ^ 2 * BadL.card
          ≤ 4 * m ^ 2 * (Pairs.biUnion BadPair).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hBadL_sub)
      _ ≤ 4 * m ^ 2 * ∑ p ∈ Pairs, (BadPair p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ Pairs, 4 * m ^ 2 * (BadPair p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ Pairs, m.factorial ^ 8 :=
            Finset.sum_le_sum fun p hp => (hBadPair_bound p hp).le
      _ = Pairs.card * m.factorial ^ 8 := by simp
      _ ≤ m ^ 2 * m.factorial ^ 8 := Nat.mul_le_mul_right _ hPairsCard
  have hUnion_lt : (BadL ∪ BadR).card < (Finset.univ : Finset Ω).card := by
    have h4 : 4 * m ^ 2 * (BadL ∪ BadR).card ≤ 2 * m ^ 2 * m.factorial ^ 8 := by
      have hu := Finset.card_union_le BadL BadR
      rw [hsymCard] at hu
      have hmul := Nat.mul_le_mul_left (4 * m ^ 2) hu
      linarith
    have hm2_pos : 0 < m ^ 2 := by nlinarith
    have hfact_pos : 0 < m.factorial ^ 8 := Nat.pow_pos (Nat.factorial_pos m)
    rw [hΩcard]
    nlinarith
  have hnot_all : (Finset.univ \ (BadL ∪ BadR)).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_univ]
      omega)
  obtain ⟨πs, hπs⟩ := hnot_all
  have hnotL : ¬ isBadLeft πs := fun h =>
    (Finset.mem_sdiff.mp hπs).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hnotR : ¬ isBadRight πs := fun h =>
    (Finset.mem_sdiff.mp hπs).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  let G := bipartitePermGraph m hmpos πs
  -- Prove the key expansion property: for every `U` with `U.card ≤ m`, `U.card ≤ 80 * |∂(U)|`.
  have hexp_nat : ∀ U : Finset (Fin G.numV), U.card ≤ m → U.card ≤ 80 * (G.edgeBoundary U).card := by
    intro U hUm
    by_cases hU0 : U.card = 0
    · omega
    let U' : Finset (Fin (2 * m)) := U
    set A := leftPart m U'
    set B := rightPart m U'
    have hUcard : U.card = A.card + B.card := card_eq_leftPart_add_rightPart m U'
    have hbd : (G.edgeBoundary U).card =
        ∑ i : Fin 8, ((A.filter fun u => πs i u ∉ B).card +
          (Aᶜ.filter fun u => πs i u ∈ B).card) :=
      bipartitePermGraph_edgeBoundary_card m hmpos πs U'
    by_cases hAB : B.card ≤ A.card
    · by_cases himb : A.card + B.card ≤ 8 * (A.card - B.card)
      · have hge : 8 * (A.card - B.card) ≤ (G.edgeBoundary U).card := by
          rw [hbd]
          calc
            8 * (A.card - B.card) = ∑ _i : Fin 8, (A.card - B.card) := by simp
            _ ≤ ∑ i : Fin 8, ((A.filter fun u => πs i u ∉ B).card +
                  (Aᶜ.filter fun u => πs i u ∈ B).card) :=
                Finset.sum_le_sum fun i _ =>
                  (card_perm_escape_ge_sub (πs i) A B).trans (Nat.le_add_right _ _)
        omega
      · have hbpos : 1 ≤ B.card := by omega
        have hbal : 8 * (A.card - B.card) < A.card + B.card := by omega
        have hex : ∃ i : Fin 8, A.card / 40 < (A.filter fun u => πs i u ∉ B).card := by
          by_contra hall
          push Not at hall
          exact hnotL ⟨A, B, hbpos, hAB, by omega, hbal, hall⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have hge : (A.filter fun u => πs i₀ u ∉ B).card ≤ (G.edgeBoundary U).card := by
          rw [hbd]
          have h1 : (A.filter fun u => πs i₀ u ∉ B).card +
              (Aᶜ.filter fun u => πs i₀ u ∈ B).card ≤
              ∑ i : Fin 8, ((A.filter fun u => πs i u ∉ B).card +
                (Aᶜ.filter fun u => πs i u ∈ B).card) :=
            Finset.single_le_sum (f := fun i => (A.filter fun u => πs i u ∉ B).card +
              (Aᶜ.filter fun u => πs i u ∈ B).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        omega
    · have hBA : A.card ≤ B.card := by omega
      by_cases himb : A.card + B.card ≤ 8 * (B.card - A.card)
      · have hge : 8 * (B.card - A.card) ≤ (G.edgeBoundary U).card := by
          rw [hbd]
          calc
            8 * (B.card - A.card) = ∑ _i : Fin 8, (B.card - A.card) := by simp
            _ ≤ ∑ i : Fin 8, ((A.filter fun u => πs i u ∉ B).card +
                  (Aᶜ.filter fun u => πs i u ∈ B).card) :=
                Finset.sum_le_sum fun i _ =>
                  (card_perm_reverse_escape_ge_sub (πs i) A B).trans (Nat.le_add_left _ _)
        omega
      · have hapos : 1 ≤ A.card := by omega
        have hbal : 8 * (B.card - A.card) < B.card + A.card := by omega
        have hex : ∃ i : Fin 8, B.card / 40 < (B.filter fun v => (πs i).symm v ∉ A).card := by
          by_contra hall
          push Not at hall
          exact hnotR ⟨B, A, hapos, hBA, by omega, hbal, hall⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have hrev_eq : (Aᶜ.filter fun u => πs i₀ u ∈ B).card =
            (B.filter fun v => (πs i₀).symm v ∉ A).card := by
          refine Finset.card_bij (fun u _ => πs i₀ u) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huA, hσB⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hσB, by simpa using Finset.mem_compl.mp huA⟩
          · intro u₁ _ u₂ _ h; exact (πs i₀).injective h
          · intro v hv
            obtain ⟨hvB, hsym⟩ := Finset.mem_filter.mp hv
            exact ⟨(πs i₀).symm v, Finset.mem_filter.mpr
              ⟨Finset.mem_compl.mpr hsym, by simpa using hvB⟩, Equiv.apply_symm_apply (πs i₀) v⟩
        have hge : (B.filter fun v => (πs i₀).symm v ∉ A).card ≤ (G.edgeBoundary U).card := by
          rw [hbd, ← hrev_eq]
          have h1 : (A.filter fun u => πs i₀ u ∉ B).card +
              (Aᶜ.filter fun u => πs i₀ u ∈ B).card ≤
              ∑ i : Fin 8, ((A.filter fun u => πs i u ∉ B).card +
                (Aᶜ.filter fun u => πs i u ∈ B).card) :=
            Finset.single_le_sum (f := fun i => (A.filter fun u => πs i u ∉ B).card +
              (Aᶜ.filter fun u => πs i u ∈ B).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        omega
  have hconn : G.IsConnected := by
    apply UrqGraph.isConnected_of_pos_edgeBoundary
    intro U hne hproper
    have hUpos : 0 < U.card := Finset.card_pos.mpr hne
    have hU_lt : U.card < 2 * m := by
      have hle : U.card ≤ 2 * m := by simpa [G, bipartitePermGraph] using Finset.card_le_univ U
      by_contra hge
      have heq : U.card = 2 * m := by omega
      exact hproper (Finset.eq_univ_of_card U (by simpa [G, bipartitePermGraph] using heq))
    by_cases hhalf : U.card ≤ m
    · have h1 := hexp_nat U hhalf
      exact Finset.card_pos.mp (by omega)
    · have hcompl : Uᶜ.card = 2 * m - U.card := by
        rw [Finset.card_compl, Fintype.card_fin]; rfl
      have h1 := hexp_nat Uᶜ (by omega)
      rw [G.edgeBoundary_compl] at h1
      exact Finset.card_pos.mp (by omega)
  have hexp : HasEdgeExpansion G (1 / 80 : ℝ) := by
    intro U hhalf
    have hhalf' : 2 * U.card ≤ 2 * m := hhalf
    have h1 := hexp_nat U (by omega)
    have h1r : (U.card : ℝ) ≤ 80 * ((G.edgeBoundary U).card : ℝ) := by exact_mod_cast h1
    linarith
  exact ⟨G, rfl, rfl, bipartitePermGraph_isRegular m hmpos πs, hconn, hexp⟩

/-- Standard canonical odd charge on any nonempty graph: charge `1` at vertex `0`, `0` elsewhere. -/
def canonicalOddCharge (n : ℕ) (hn : 0 < n) : VertexCharge n :=
  fun v => if v = ⟨0, hn⟩ then 1 else 0

/-- `canonicalOddCharge` always has odd total charge `1`. -/
theorem canonicalOddCharge_isOdd (G : UrqGraph) (hn : 0 < G.numV) :
    IsOddCharge G (canonicalOddCharge G.numV hn) := by
  unfold IsOddCharge totalCharge canonicalOddCharge
  simp

/-- **Unconditional Infinite Hard Tseitin CNF Family (Urquhart 1987):**
For every `m ≥ 7372800` (in fact every `n = 2 * m` with `m ≥ 7372800`), there exists a connected
`8`-regular graph `G` on `n = 2 * m` vertices and an odd charge `σ` such that `tseitinCNF G σ`
is an unsatisfiable width-`≤ 8`, linear-size (`≤ 128 * n` clauses over `4 * n` variables) CNF
requiring clause width `≥ n / 240` and general DAG Resolution size `≥ 2 ^ (n / 14745600)`. -/
theorem urquhart87_infinite_hard_cnf_family (m : ℕ) (hm : 7372800 ≤ m) :
    ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      G.IsRegular 8 ∧
      (∀ C ∈ tseitinCNF G σ, C.width ≤ 8) ∧
      (tseitinCNF G σ).card ≤ 128 * G.numV ∧
      (tseitinCNF G σ).Unsat ∧
      ∀ π : ResProof (tseitinCNF G σ),
        (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ) := by
  obtain ⟨G, hV, hE, hreg, hconn, hexp⟩ :=
    urquhart87_exists_linear_expander_family m (by omega)
  have hnpos : 0 < G.numV := by omega
  let σ := canonicalOddCharge G.numV hnpos
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G hnpos
  refine ⟨G, σ, hV, hE, hreg,
    fun C hC => tseitinCNF_clause_width_le hreg.isBoundedDeg hC,
    ?_,
    tseitin_unsat_of_odd_charge G σ hodd,
    fun π => ?_⟩
  · calc
      (tseitinCNF G σ).card ≤ G.numV * 2 ^ (8 - 1) := tseitinCNF_card_le hreg.isBoundedDeg
      _ = 128 * G.numV := by ring
  · have hmain := urquhart87_expander_tseitin_exp_res_lb G hconn (by omega) (d := 8) (by omega)
      hreg.isBoundedDeg (α := (1 / 80 : ℝ)) (by norm_num) hexp σ hodd π
    have hVreal : (14745600 : ℝ) ≤ (G.numV : ℝ) := by
      have : 14745600 ≤ G.numV := by omega
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · have hw := hmain.1
      linarith
    · have hs := hmain.2 (by push_cast; linarith) (by linarith)
      have hexp_eq :
          ((1 / 80 : ℝ) ^ 2 / (288 * (8 : ℕ))) * (G.numV : ℝ) = (G.numV : ℝ) / 14745600 := by
        push_cast; ring
      rwa [hexp_eq] at hs

/-! ## Section 3: Concrete Small-Graph Witnesses (`C_4`, `K_4`, `K_{3,3}`) -/

/-- The `4`-cycle graph `C_4` (`4` vertices, `4` edges, `2`-regular). -/
def cycleC4Graph : UrqGraph where
  numV := 4
  numE := 4
  endpoints := fun e =>
    match e.val with
    | 0 => (⟨0, by omega⟩, ⟨1, by omega⟩)
    | 1 => (⟨1, by omega⟩, ⟨2, by omega⟩)
    | 2 => (⟨2, by omega⟩, ⟨3, by omega⟩)
    | _ => (⟨3, by omega⟩, ⟨0, by omega⟩)
  no_loop := by
    intro e; fin_cases e <;> decide

/-- The complete graph `K_4` (`4` vertices, `6` edges, `3`-regular). -/
def completeK4Graph : UrqGraph where
  numV := 4
  numE := 6
  endpoints := fun e =>
    match e.val with
    | 0 => (⟨0, by omega⟩, ⟨1, by omega⟩)
    | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
    | 2 => (⟨0, by omega⟩, ⟨3, by omega⟩)
    | 3 => (⟨1, by omega⟩, ⟨2, by omega⟩)
    | 4 => (⟨1, by omega⟩, ⟨3, by omega⟩)
    | _ => (⟨2, by omega⟩, ⟨3, by omega⟩)
  no_loop := by
    intro e; fin_cases e <;> decide

/-- The complete bipartite graph `K_{3,3}` (`6` vertices, `9` edges, `3`-regular). -/
def completeBipartiteK33Graph : UrqGraph where
  numV := 6
  numE := 9
  endpoints := fun e =>
    (⟨e.val / 3, by omega⟩, ⟨3 + e.val % 3, by omega⟩)
  no_loop := by
    intro e; fin_cases e <;> decide

/-- `C_4` is `2`-regular, `K_4` is `3`-regular, and `K_{3,3}` is `3`-regular. -/
theorem small_graphs_regular :
    cycleC4Graph.IsRegular 2 ∧
    completeK4Graph.IsRegular 3 ∧
    completeBipartiteK33Graph.IsRegular 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide

/-- Odd-charge Tseitin UNSAT and even-charge Tseitin SAT witnesses for `C_4`, `K_4`, and `K_{3,3}`. -/
theorem small_graphs_odd_unsat_even_sat :
    (tseitinCNF cycleC4Graph (canonicalOddCharge 4 (by omega))).Unsat ∧
    (tseitinCNF completeK4Graph (canonicalOddCharge 4 (by omega))).Unsat ∧
    (tseitinCNF completeBipartiteK33Graph (canonicalOddCharge 6 (by omega))).Unsat ∧
    (∃ α, (tseitinCNF cycleC4Graph 0).eval α) ∧
    (∃ α, (tseitinCNF completeK4Graph 0).eval α) ∧
    (∃ α, (tseitinCNF completeBipartiteK33Graph 0).eval α) := by
  refine ⟨tseitin_unsat_of_odd_charge _ _ (canonicalOddCharge_isOdd _ _),
    tseitin_unsat_of_odd_charge _ _ (canonicalOddCharge_isOdd _ _),
    tseitin_unsat_of_odd_charge _ _ (canonicalOddCharge_isOdd _ _),
    ⟨0, (tseitinCNF_eval_iff _ _ _).mpr fun v => vertexParity_zero _ v⟩,
    ⟨0, (tseitinCNF_eval_iff _ _ _).mpr fun v => vertexParity_zero _ v⟩,
    ⟨0, (tseitinCNF_eval_iff _ _ _).mpr fun v => vertexParity_zero _ v⟩⟩

/-- Generic Tseitin axiom membership for a degree-1 vertex (`G.incEdges v = {e}`). -/
theorem mem_tseitinCNF_of_incEdges_singleton (G : UrqGraph) (σ : VertexCharge G.numV)
    (v : Fin G.numV) (e : Fin G.numE) (hinc : G.incEdges v = {e}) :
    ({⟨e, σ v⟩} : Clause G.numE) ∈ tseitinCNF G σ := by
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩
  refine Finset.mem_image.mpr ?_
  let β : G.incEdges v → ZMod 2 := fun _ => σ v + 1
  refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, ?_⟩, ?_⟩
  · have hcard : (G.incEdges v).card = 1 := by rw [hinc, Finset.card_singleton]
    have hsum : (∑ x : G.incEdges v, β x) = σ v + 1 := by simp [β, hcard]
    rw [hsum]
    exact zmod2_add_one_ne _
  · ext l
    simp only [localParityClause, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, β, zmod2_add_one_add_one]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x.1 = e := Finset.mem_singleton.mp (hinc ▸ x.2)
      simp [hx]
    · rintro rfl
      exact ⟨⟨e, hinc ▸ Finset.mem_singleton_self e⟩, rfl⟩

/-- Generic Tseitin axiom membership for a degree-2 vertex (`G.incEdges v = {ea, eb}`). -/
theorem mem_tseitinCNF_of_incEdges_pair (G : UrqGraph) (σ : VertexCharge G.numV)
    (v : Fin G.numV) (ea eb : Fin G.numE) (ba bb : ZMod 2)
    (hinc : G.incEdges v = {ea, eb}) (hne : ea ≠ eb) (hsum : ba + bb ≠ σ v) :
    ({⟨ea, ba + 1⟩, ⟨eb, bb + 1⟩} : Clause G.numE) ∈ tseitinCNF G σ := by
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩
  refine Finset.mem_image.mpr ?_
  let β : G.incEdges v → ZMod 2 := fun x => if x.1 = ea then ba else bb
  refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, ?_⟩, ?_⟩
  · let xa : G.incEdges v := ⟨ea, hinc ▸ Finset.mem_insert_self _ _⟩
    let xb : G.incEdges v :=
      ⟨eb, hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have huniv : (Finset.univ : Finset (G.incEdges v)) = {xa, xb} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx : x.1 ∈ ({ea, eb} : Finset (Fin G.numE)) := hinc ▸ x.2
      rcases Finset.mem_insert.mp hx with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext (Finset.mem_singleton.mp h)
    have hxne : xa ≠ xb := fun h => hne (congrArg Subtype.val h)
    rw [huniv, Finset.sum_pair hxne]
    simpa [β, xa, xb, hne.symm] using hsum
  · ext l
    simp only [localParityClause, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x.1 ∈ ({ea, eb} : Finset (Fin G.numE)) := hinc ▸ x.2
      rcases Finset.mem_insert.mp hx with h | h
      · left; simp [β, h]
      · right; simp [β, Finset.mem_singleton.mp h, hne.symm]
    · rintro (rfl | rfl)
      · exact ⟨⟨ea, hinc ▸ Finset.mem_insert_self _ _⟩, by simp [β]⟩
      · exact ⟨⟨eb, hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
          by simp [β, hne.symm]⟩

/-- Explicit 15-step width-2 DAG Resolution refutation steps for odd-charge `C_4`. -/
private def cycleC4RefutationSteps : List (ResStep 4) :=
  let e0 : Fin 4 := 0
  let e1 : Fin 4 := 1
  let e2 : Fin 4 := 2
  let e3 : Fin 4 := 3
  [ .axiom_ {⟨e0, 0⟩, ⟨e1, 1⟩},
    .axiom_ {⟨e1, 0⟩, ⟨e2, 1⟩},
    .resolve 0 1 e1 {⟨e0, 0⟩, ⟨e2, 1⟩},
    .axiom_ {⟨e2, 0⟩, ⟨e3, 1⟩},
    .resolve 2 3 e2 {⟨e0, 0⟩, ⟨e3, 1⟩},
    .axiom_ {⟨e0, 1⟩, ⟨e3, 1⟩},
    .resolve 5 4 e0 {⟨e3, 1⟩},
    .axiom_ {⟨e0, 1⟩, ⟨e1, 0⟩},
    .axiom_ {⟨e1, 1⟩, ⟨e2, 0⟩},
    .resolve 8 7 e1 {⟨e0, 1⟩, ⟨e2, 0⟩},
    .axiom_ {⟨e2, 1⟩, ⟨e3, 0⟩},
    .resolve 10 9 e2 {⟨e0, 1⟩, ⟨e3, 0⟩},
    .axiom_ {⟨e0, 0⟩, ⟨e3, 0⟩},
    .resolve 11 12 e0 {⟨e3, 0⟩},
    .resolve 6 13 e3 ∅ ]

/-- Concrete non-vacuity witness: explicit 15-step width-2 DAG Resolution refutation of
`tseitinCNF cycleC4Graph (canonicalOddCharge 4 _)`. -/
theorem cycleC4_explicit_res_refutation :
    ∃ π : ResProof (tseitinCNF cycleC4Graph (canonicalOddCharge 4 (by omega))),
      π.size = 15 ∧ π.width ≤ 2 := by
  let F : CNF 4 := tseitinCNF cycleC4Graph (canonicalOddCharge 4 (by omega))
  let e0 : Fin 4 := 0
  let e1 : Fin 4 := 1
  let e2 : Fin 4 := 2
  let e3 : Fin 4 := 3
  have hinc0 : cycleC4Graph.incEdges (0 : Fin 4) = {e0, e3} := by
    ext e; fin_cases e <;> decide
  have hinc1 : cycleC4Graph.incEdges (1 : Fin 4) = {e0, e1} := by
    ext e; fin_cases e <;> decide
  have hinc2 : cycleC4Graph.incEdges (2 : Fin 4) = {e1, e2} := by
    ext e; fin_cases e <;> decide
  have hinc3 : cycleC4Graph.incEdges (3 : Fin 4) = {e2, e3} := by
    ext e; fin_cases e <;> decide
  have h01 : e0 ≠ e1 := by simp [e0, e1]
  have h12 : e1 ≠ e2 := by simp [e1, e2]
  have h23 : e2 ≠ e3 := by simp [e2, e3]
  have h03 : e0 ≠ e3 := by simp [e0, e3]
  have hvalid : ∀ k (hk : k < cycleC4RefutationSteps.length),
      ResStepValid F cycleC4RefutationSteps k hk := by
    intro k hk
    have hk15 : k < 15 := hk
    interval_cases k
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (1 : Fin 4) e0 e1 1 0 hinc1 h01 (by decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (2 : Fin 4) e1 e2 1 0 hinc2 h12 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (3 : Fin 4) e2 e3 1 0 hinc3 h23 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (0 : Fin 4) e0 e3 0 0 hinc0 h03 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (1 : Fin 4) e0 e1 0 1 hinc1 h01 (by decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (2 : Fin 4) e1 e2 0 1 hinc2 h12 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (3 : Fin 4) e2 e3 0 1 hinc3 h23 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · exact mem_tseitinCNF_of_incEdges_pair cycleC4Graph (canonicalOddCharge 4 (by omega))
        (0 : Fin 4) e0 e3 1 1 hinc0 h03 (by decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
    · refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;>
        (simp only [cycleC4RefutationSteps, ResStep.clause, List.getElem_cons_zero,
          List.getElem_cons_succ]; decide)
  refine ⟨⟨⟨cycleC4RefutationSteps, List.cons_ne_nil _ _, hvalid⟩, rfl⟩, rfl, ?_⟩
  change stepsWidth cycleC4RefutationSteps ≤ 2
  decide

/-! ## Section 4: Path Graph `P_n` Sharpness Contrast (`e(P_n) = 1`, Size `O(n)`, Width `≤ 2`) -/

/-- The path graph `P_n` on `n ≥ 2` vertices and `n - 1` edges, where edge `i` connects `i` and
`i + 1`. -/
def pathGraph (n : ℕ) (hn : 2 ≤ n) : UrqGraph where
  numV := n
  numE := n - 1
  endpoints := fun e => (⟨e.val, by omega⟩, ⟨e.val + 1, by omega⟩)
  no_loop := fun e => by
    intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- Every path graph `P_n` (`n ≥ 2`) is connected. -/
theorem pathGraph_isConnected (n : ℕ) (hn : 2 ≤ n) : (pathGraph n hn).IsConnected := by
  -- First build a walk from `0` to any vertex `k < n`.
  have hfrom0 : ∀ k (hk : k < n),
      Nonempty (EdgeWalk (pathGraph n hn) ⟨0, show 0 < n by omega⟩ ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨.nil ⟨0, hk⟩⟩
    | succ k ih =>
        intro hk
        obtain ⟨p⟩ := ih (by omega)
        let e : Fin (pathGraph n hn).numE := ⟨k, show k < n - 1 by omega⟩
        exact ⟨p.append (.cons e (Or.inl ⟨rfl, rfl⟩) (.nil ⟨k + 1, hk⟩))⟩
  intro u v
  obtain ⟨pu⟩ := hfrom0 u.val u.isLt
  obtain ⟨pv⟩ := hfrom0 v.val v.isLt
  exact ⟨pu.reverse.append pv⟩

/-- Incident edges of vertex `0` in `P_n` (`n ≥ 2`) is strictly `{0}`. -/
theorem pathGraph_incEdges_zero (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n hn).incEdges ⟨0, show 0 < n by omega⟩ = {⟨0, show 0 < n - 1 by omega⟩} := by
  ext e
  rw [UrqGraph.mem_incEdges, Finset.mem_singleton]
  dsimp only [pathGraph]
  constructor
  · rintro (h | h)
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
  · rintro rfl; left; rfl

/-- Incident edges of vertex `n - 1` in `P_n` (`n ≥ 2`) is strictly `{n - 2}`. -/
theorem pathGraph_incEdges_last (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n hn).incEdges ⟨n - 1, show n - 1 < n by omega⟩ =
      {⟨n - 2, show n - 2 < n - 1 by omega⟩} := by
  ext e
  rw [UrqGraph.mem_incEdges, Finset.mem_singleton]
  dsimp only [pathGraph]
  constructor
  · rintro (h | h)
    · exfalso; have := congrArg Fin.val h; dsimp at this; have := e.isLt; omega
    · apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
  · rintro rfl; right; apply Fin.ext; dsimp; omega

/-- Incident edges of an interior vertex `k` (`1 ≤ k`, `k + 1 < n`) in `P_n` is `{k - 1, k}`. -/
theorem pathGraph_incEdges_mid (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    (pathGraph n hn).incEdges ⟨k, show k < n by omega⟩ =
      {⟨k - 1, show k - 1 < n - 1 by omega⟩, ⟨k, show k < n - 1 by omega⟩} := by
  ext e
  rw [UrqGraph.mem_incEdges, Finset.mem_insert, Finset.mem_singleton]
  dsimp only [pathGraph]
  constructor
  · rintro (h | h)
    · right; exact Fin.ext (by simpa using congrArg Fin.val h)
    · left; apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
  · rintro (rfl | rfl)
    · right; apply Fin.ext; dsimp; omega
    · left; rfl

/-- Every path graph `P_n` (`n ≥ 2`) has maximum degree at most `2`. -/
theorem pathGraph_isBoundedDeg_two (n : ℕ) (hn : 2 ≤ n) : (pathGraph n hn).IsBoundedDeg 2 := by
  intro v
  unfold UrqGraph.degree
  have hvlt : v.val < n := v.isLt
  by_cases h0 : v.val = 0
  · have hv : v = ⟨0, show 0 < n by omega⟩ := Fin.ext h0
    rw [hv, pathGraph_incEdges_zero]; simp
  · by_cases hl : v.val = n - 1
    · have hv : v = ⟨n - 1, show n - 1 < n by omega⟩ := Fin.ext hl
      rw [hv, pathGraph_incEdges_last]; simp
    · have hv : v = ⟨v.val, show v.val < n by omega⟩ := rfl
      rw [hv, pathGraph_incEdges_mid n hn v.val (by omega) (by omega)]
      exact Finset.card_le_two

/-- Every path graph `P_n` (`3 ≤ n`) has Urquhart expansion `urquhartExpansion (pathGraph n hn) = 1`. -/
theorem pathGraph_urquhartExpansion_eq_one (n : ℕ) (hn : 3 ≤ n) :
    urquhartExpansion (pathGraph n (by omega)) = 1 := by
  let G := pathGraph n (by omega)
  let U : Finset (Fin G.numV) := Finset.univ.filter fun v => v.val < n / 2
  have hUcard : U.card = n / 2 := by
    have hbij : (Finset.univ : Finset (Fin (n / 2))).card = U.card := by
      refine Finset.card_bij (fun x _ => ⟨x.val, show x.val < n by omega⟩) ?_ ?_ ?_
      · intro x _; simp [U, x.isLt]
      · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro v hv
        have hlt : v.val < n / 2 := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hbal : IsBalancedSubset G U := by
    refine ⟨?_, ?_⟩
    · change n / 3 ≤ U.card; omega
    · change U.card ≤ 2 * n / 3; omega
  have hmemU : ∀ v : Fin G.numV, v ∈ U ↔ v.val < n / 2 := by
    intro v; simp [U]
  have hbd_eq : G.edgeBoundary U = {⟨n / 2 - 1, show n / 2 - 1 < n - 1 by omega⟩} := by
    ext e
    rw [UrqGraph.mem_edgeBoundary, Finset.mem_singleton, hmemU, hmemU]
    have he1 : (G.endpoints e).1.val = e.val := rfl
    have he2 : (G.endpoints e).2.val = e.val + 1 := rfl
    rw [he1, he2]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply Fin.ext; dsimp; omega
      · omega
    · rintro rfl
      left; dsimp; omega
  have hle1 : urquhartExpansion G ≤ 1 := by
    calc
      urquhartExpansion G ≤ (G.edgeBoundary U).card := urquhartExpansion_le_boundary hbal
      _ = 1 := by rw [hbd_eq, Finset.card_singleton]
  have hge1 : 1 ≤ urquhartExpansion G := by
    obtain ⟨U₀, hbal₀, hcard₀⟩ := exists_balanced_attaining_urquhartExpansion (G := G) (by dsimp [G, pathGraph]; omega)
    rw [← hcard₀]
    have hbal₀' : n / 3 ≤ U₀.card ∧ U₀.card ≤ 2 * n / 3 := hbal₀
    have hU0ne : U₀.Nonempty := Finset.card_pos.mp (by omega)
    have hU0neU : U₀ ≠ Finset.univ := by
      intro h
      have hc : U₀.card = n := by rw [h, Finset.card_univ, Fintype.card_fin]; rfl
      omega
    obtain ⟨u, hu⟩ := hU0ne
    have hex_out : ∃ v : Fin n, v ∉ U₀ := by
      by_contra hall
      push Not at hall
      exact hU0neU (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hex_out
    obtain ⟨p⟩ := pathGraph_isConnected n (by omega) u v
    -- Any walk from `u ∈ U₀` to `v ∉ U₀` must cross `∂(U₀)`.
    have hcross : ∀ {a b : Fin G.numV} (q : EdgeWalk G a b), a ∈ U₀ → b ∉ U₀ → (G.edgeBoundary U₀).Nonempty := by
      intro a b q
      induction q with
      | nil x => intro h1 h2; exact absurd h1 h2
      | @cons a' w' b' e he rest ih =>
          intro ha hb
          by_cases hw : w' ∈ U₀
          · exact ih hw hb
          · refine ⟨e, (G.mem_edgeBoundary U₀ e).mpr ?_⟩
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h1, h2]; exact ⟨ha, hw⟩
            · right; rw [h1, h2]; exact ⟨hw, ha⟩
    exact Finset.card_pos.mpr (hcross p hu hv)
  exact Nat.le_antisymm hle1 hge1

private theorem resStepValid_append_local {m : ℕ} {F : CNF m} {xs : List (ResStep m)}
    {s : ResStep m} {p : ℕ} (hp : p < xs.length)
    (hv : ResStepValid F xs p hp) :
    ResStepValid F (xs ++ [s]) p (Nat.lt_trans hp (by simp)) := by
  unfold ResStepValid at hv ⊢
  have hget : (xs ++ [s])[p]'(Nat.lt_trans hp (by simp)) = xs[p]'hp :=
    List.getElem_append_left hp
  rw [hget]
  cases hsp : xs[p]'hp with
  | axiom_ C => rw [hsp] at hv; exact hv
  | resolve i j e C =>
      rw [hsp] at hv
      obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_left (Nat.lt_trans hi hp)] using h1
      · simpa [List.getElem_append_left (Nat.lt_trans hj hp)] using h2
      · simpa [List.getElem_append_left (Nat.lt_trans hi hp),
          List.getElem_append_left (Nat.lt_trans hj hp)] using hC

/-- **Path-Graph Sharpness Contrast (`pathGraph_linear_width2_res_refutation`):**
For every `n ≥ 2` and every odd charge `σ` on `P_n`, `tseitinCNF (pathGraph n hn) σ` admits an
explicit general DAG Resolution refutation of linear size `2 * n - 1` and width `≤ 2`. -/
theorem pathGraph_linear_width2_res_refutation (n : ℕ) (hn : 2 ≤ n)
    (σ : VertexCharge n) (hodd : IsOddCharge (pathGraph n hn) σ) :
    ∃ π : ResProof (tseitinCNF (pathGraph n hn) σ), π.size = 2 * n - 1 ∧ π.width ≤ 2 := by
  let G := pathGraph n hn
  let F : CNF (n - 1) := tseitinCNF G σ
  -- Prefix charge sum `pref k = ∑_{j < k} σ(j)`.
  let pref : ℕ → ZMod 2 := fun k => ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (·.val < k), σ j
  have hpref0 : pref 1 = σ ⟨0, by omega⟩ := by
    have hset : (Finset.univ : Finset (Fin n)).filter (·.val < 1) = {⟨0, by omega⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; simp⟩
    dsimp only [pref]
    rw [hset, Finset.sum_singleton]
  have hpref_succ : ∀ k (hk : k < n), pref (k + 1) = pref k + σ ⟨k, hk⟩ := by
    intro k hk
    have hset : (Finset.univ : Finset (Fin n)).filter (·.val < k + 1) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin n)).filter (·.val < k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : v.val = k
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h)
        · dsimp; omega
        · omega
    have hnot : (⟨k, hk⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (·.val < k) := by
      simp
    simp only [pref, hset, Finset.sum_insert hnot, add_comm]
  have hpref_last : pref (n - 1) + σ ⟨n - 1, by omega⟩ = 1 := by
    have h1 := hpref_succ (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h1
    rw [← h1]
    have hall : (Finset.univ : Finset (Fin n)).filter (·.val < n) = Finset.univ := by
      ext v; simp
    dsimp only [pref]
    rw [hall]
    exact hodd
  -- Helper: axiom at vertex `0` gives the unit clause `{⟨0, σ 0⟩}`.
  have hax0 : ({⟨⟨0, by omega⟩, σ ⟨0, by omega⟩⟩} : Clause (n - 1)) ∈ F :=
    mem_tseitinCNF_of_incEdges_singleton G σ (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin (n - 1))
      (pathGraph_incEdges_zero n hn)
  -- Helper: axiom at interior vertex `k` (`1 ≤ k`, `k + 1 < n`) for any `b : ZMod 2` gives
  -- `{⟨k - 1, b + 1⟩, ⟨k, b + σ k⟩}`.
  have hax_mid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (b : ZMod 2),
      ({⟨⟨k - 1, by omega⟩, b + 1⟩, ⟨⟨k, by omega⟩, b + σ ⟨k, by omega⟩⟩} : Clause (n - 1)) ∈ F := by
    intro k hk1 hk2 b
    have hsum : b + (b + σ ⟨k, by omega⟩ + 1) ≠ σ ⟨k, by omega⟩ := by
      have hcalc : b + (b + σ ⟨k, by omega⟩ + 1) = σ ⟨k, by omega⟩ + 1 := by
        rw [← add_assoc, ← add_assoc, zmod2_add_self, zero_add]
      rw [hcalc]
      exact zmod2_add_one_ne _
    have hne : (⟨k - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨k, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hmem :
        ({⟨⟨k - 1, by omega⟩, b + 1⟩, ⟨⟨k, by omega⟩, b + σ ⟨k, by omega⟩ + 1 + 1⟩} :
          Clause (n - 1)) ∈ F :=
      mem_tseitinCNF_of_incEdges_pair G σ (⟨k, by omega⟩ : Fin n)
        (⟨k - 1, by omega⟩ : Fin (n - 1)) (⟨k, by omega⟩ : Fin (n - 1)) b (b + σ ⟨k, by omega⟩ + 1)
        (pathGraph_incEdges_mid n hn k hk1 hk2) hne hsum
    simpa [zmod2_add_one_add_one] using hmem
  -- Helper: axiom at last vertex `n - 1` gives `{⟨n - 2, σ (n - 1)⟩}`.
  have hax_last : ({⟨⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩⟩} : Clause (n - 1)) ∈ F :=
    mem_tseitinCNF_of_incEdges_singleton G σ (⟨n - 1, by omega⟩ : Fin n)
      (⟨n - 2, by omega⟩ : Fin (n - 1)) (pathGraph_incEdges_last n hn)
  -- Build a derivation of `{⟨k, pref (k + 1)⟩}` in `2 * k + 1` steps of width `≤ 2` for `k < n - 1`.
  have hchain : ∀ k (hk : k < n - 1),
      ∃ d : ResDeriv F,
        d.steps.length = 2 * k + 1 ∧
        d.width ≤ 2 ∧
        d.conclusion = {⟨⟨k, hk⟩, pref (k + 1)⟩} := by
    intro k
    induction k with
    | zero =>
        intro hk
        let s0 : ResStep (n - 1) := .axiom_ {⟨⟨0, hk⟩, pref 1⟩}
        have hmem : {⟨⟨0, hk⟩, pref 1⟩} ∈ F := by rw [hpref0]; exact hax0
        refine ⟨⟨[s0], List.cons_ne_nil _ _, fun p hp => ?_⟩, rfl, ?_, ?_⟩
        · have hp0 : p = 0 := by simp at hp; omega
          subst hp0; exact hmem
        · apply stepsWidth_le_of_all
          intro s hs; rw [List.mem_singleton.mp hs]; simp [s0, ResStep.clause, Clause.width]
        · simp [ResDeriv.conclusion, s0, ResStep.clause]
    | succ k ih =>
        intro hk
        obtain ⟨d, hdlen, hdwid, hdconc⟩ := ih (by omega)
        let eL : Fin (n - 1) := ⟨k, by omega⟩
        let eR : Fin (n - 1) := ⟨k + 1, hk⟩
        have hne : eL ≠ eR := by intro h; have := congrArg Fin.val h; dsimp [eL, eR] at this; omega
        let b := pref (k + 1)
        let A : Clause (n - 1) := {⟨eL, b + 1⟩, ⟨eR, b + σ ⟨k + 1, by omega⟩⟩}
        have hAF : A ∈ F := by
          simpa [A, eL, eR, b, Nat.add_sub_cancel] using hax_mid (k + 1) (by omega) (by omega) b
        have hbnext : b + σ ⟨k + 1, by omega⟩ = pref (k + 2) := (hpref_succ (k + 1) (by omega)).symm
        let idxPrev := d.steps.length - 1
        have hidx_lt : idxPrev < d.steps.length := by omega
        have hidx_eq : (d.steps[idxPrev]'hidx_lt).clause = {⟨eL, b⟩} := by
          rw [← List.getLast_eq_getElem d.nonempty]; exact hdconc
        let out1 := d.steps ++ [.axiom_ A]
        have hval1 : ∀ p (hp : p < out1.length), ResStepValid F out1 p hp := by
          intro p hp
          by_cases hp0 : p < d.steps.length
          · exact resStepValid_append_local hp0 (d.valid p hp0)
          · have hpeq : p = d.steps.length := by simp [out1] at hp; omega
            subst hpeq
            unfold ResStepValid
            simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            exact hAF
        have hstep_res : ∃ s : ResStep (n - 1),
            s.clause = {⟨eR, pref (k + 2)⟩} ∧
            ResStepValid F (out1 ++ [s]) out1.length (by simp) := by
          have hlne : (⟨eR, pref (k + 2)⟩ : Lit (n - 1)) ≠ ⟨eL, b + 1⟩ := fun h =>
            hne (congrArg Lit.var h).symm
          rcases zmod2_eq_zero_or_one b with hb0 | hb1
          · have hb1' : b + 1 = 1 := by rw [hb0]; decide
            refine ⟨.resolve d.steps.length idxPrev eL {⟨eR, pref (k + 2)⟩}, rfl, ?_⟩
            unfold ResStepValid
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            have ha1 : d.steps.length < out1.length := by simp [out1]
            have hi1 : idxPrev < out1.length := Nat.lt_trans hidx_lt (by simp [out1])
            refine ⟨ha1, hi1, ?_, ?_, ?_⟩
            · rw [List.getElem_append_left ha1]
              simp [out1, ResStep.clause, A, hb1']
            · rw [List.getElem_append_left hi1, List.getElem_append_left hidx_lt, hidx_eq, hb0]
              exact Finset.mem_singleton_self _
            · rw [List.getElem_append_left ha1, List.getElem_append_left hi1,
                List.getElem_append_left hidx_lt, hidx_eq]
              simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero, ResStep.clause, A]
              rw [hbnext, hb1', hb0]
              ext x
              simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
                Finset.mem_insert]
              constructor
              · rintro rfl; left; exact ⟨by rw [← hb1']; exact hlne, Or.inr rfl⟩
              · rintro (⟨h1, rfl | rfl⟩ | ⟨h2, rfl⟩)
                · exact absurd rfl h1
                · rfl
                · exact absurd rfl h2
          · have hb0' : b + 1 = 0 := by rw [hb1]; decide
            refine ⟨.resolve idxPrev d.steps.length eL {⟨eR, pref (k + 2)⟩}, rfl, ?_⟩
            unfold ResStepValid
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            have ha1 : d.steps.length < out1.length := by simp [out1]
            have hi1 : idxPrev < out1.length := Nat.lt_trans hidx_lt (by simp [out1])
            refine ⟨hi1, ha1, ?_, ?_, ?_⟩
            · rw [List.getElem_append_left hi1, List.getElem_append_left hidx_lt, hidx_eq, hb1]
              exact Finset.mem_singleton_self _
            · rw [List.getElem_append_left ha1]
              simp [out1, ResStep.clause, A, hb0']
            · rw [List.getElem_append_left ha1, List.getElem_append_left hi1,
                List.getElem_append_left hidx_lt, hidx_eq]
              simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero, ResStep.clause, A]
              rw [hbnext, hb0', hb1]
              ext x
              simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
                Finset.mem_insert]
              constructor
              · rintro rfl; right; exact ⟨by rw [← hb0']; exact hlne, Or.inr rfl⟩
              · rintro (⟨h1, rfl⟩ | ⟨h2, rfl | rfl⟩)
                · exact absurd rfl h1
                · exact absurd rfl h2
                · rfl
        obtain ⟨sres, hsres_c, hsres_v⟩ := hstep_res
        let out2 := out1 ++ [sres]
        have hne2 : out2 ≠ [] := by simp [out2]
        have hval2 : ∀ p (hp : p < out2.length), ResStepValid F out2 p hp := by
          intro p hp
          by_cases hp1 : p < out1.length
          · exact resStepValid_append_local hp1 (hval1 p hp1)
          · have hpeq : p = out1.length := by simp [out2] at hp; omega
            subst hpeq; exact hsres_v
        refine ⟨⟨out2, hne2, hval2⟩, by simp [out2, out1, hdlen]; omega, ?_, ?_⟩
        · apply stepsWidth_le_of_all
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases List.mem_append.mp hx1 with hx0 | hxA
            · exact (clause_width_le_stepsWidth hx0).trans hdwid
            · rw [List.mem_singleton.mp hxA]; simp only [ResStep.clause, A, Clause.width]
              exact Finset.card_le_two
          · rw [List.mem_singleton.mp hx2, hsres_c]; simp [Clause.width]
        · simp [ResDeriv.conclusion, out2, hsres_c, eR]
  -- Finish by resolving `{⟨n - 2, pref (n - 1)⟩}` with the last-vertex axiom `{⟨n - 2, σ (n - 1)⟩}`.
  obtain ⟨d, hdlen, hdwid, hdconc⟩ := hchain (n - 2) (by omega)
  let eLast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hconc_eq : d.conclusion = {⟨eLast, pref (n - 1)⟩} := by
    simpa [eLast, show n - 2 + 1 = n - 1 by omega] using hdconc
  let idxPrev := d.steps.length - 1
  have hidx_lt : idxPrev < d.steps.length := by omega
  have hidx_eq : (d.steps[idxPrev]'hidx_lt).clause = {⟨eLast, pref (n - 1)⟩} := by
    rw [← List.getLast_eq_getElem d.nonempty]; exact hconc_eq
  let A_last : Clause (n - 1) := {⟨eLast, σ ⟨n - 1, by omega⟩⟩}
  let out1 := d.steps ++ [.axiom_ A_last]
  have hval1 : ∀ p (hp : p < out1.length), ResStepValid F out1 p hp := by
    intro p hp
    by_cases hp0 : p < d.steps.length
    · exact resStepValid_append_local hp0 (d.valid p hp0)
    · have hpeq : p = d.steps.length := by simp [out1] at hp; omega
      subst hpeq
      unfold ResStepValid
      simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact hax_last
  have hstep_bot : ∃ s : ResStep (n - 1),
      s.clause = ∅ ∧ ResStepValid F (out1 ++ [s]) out1.length (by simp) := by
    have hopp : σ ⟨n - 1, by omega⟩ = pref (n - 1) + 1 := by
      calc
        σ ⟨n - 1, by omega⟩ = pref (n - 1) + (pref (n - 1) + σ ⟨n - 1, by omega⟩) := by
          rw [← add_assoc, zmod2_add_self, zero_add]
        _ = pref (n - 1) + 1 := by rw [hpref_last]
    rcases zmod2_eq_zero_or_one (pref (n - 1)) with hp0 | hp1
    · have hs1 : σ ⟨n - 1, by omega⟩ = 1 := by rw [hopp, hp0]; decide
      refine ⟨.resolve d.steps.length idxPrev eLast ∅, rfl, ?_⟩
      unfold ResStepValid
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have ha1 : d.steps.length < out1.length := by simp [out1]
      have hi1 : idxPrev < out1.length := Nat.lt_trans hidx_lt (by simp [out1])
      refine ⟨ha1, hi1, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left ha1]; simp [out1, ResStep.clause, A_last, hs1]
      · rw [List.getElem_append_left hi1, List.getElem_append_left hidx_lt, hidx_eq, hp0]
        exact Finset.mem_singleton_self _
      · rw [List.getElem_append_left ha1, List.getElem_append_left hi1,
          List.getElem_append_left hidx_lt, hidx_eq]
        simp [out1, ResStep.clause, A_last, hs1, hp0]
    · have hs0 : σ ⟨n - 1, by omega⟩ = 0 := by rw [hopp, hp1]; decide
      refine ⟨.resolve idxPrev d.steps.length eLast ∅, rfl, ?_⟩
      unfold ResStepValid
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have ha1 : d.steps.length < out1.length := by simp [out1]
      have hi1 : idxPrev < out1.length := Nat.lt_trans hidx_lt (by simp [out1])
      refine ⟨hi1, ha1, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hi1, List.getElem_append_left hidx_lt, hidx_eq, hp1]
        exact Finset.mem_singleton_self _
      · rw [List.getElem_append_left ha1]; simp [out1, ResStep.clause, A_last, hs0]
      · rw [List.getElem_append_left ha1, List.getElem_append_left hi1,
          List.getElem_append_left hidx_lt, hidx_eq]
        simp [out1, ResStep.clause, A_last, hs0, hp1]
  obtain ⟨sbot, hsbot_c, hsbot_v⟩ := hstep_bot
  let out2 := out1 ++ [sbot]
  have hne2 : out2 ≠ [] := by simp [out2]
  have hval2 : ∀ p (hp : p < out2.length), ResStepValid F out2 p hp := by
    intro p hp
    by_cases hp1 : p < out1.length
    · exact resStepValid_append_local hp1 (hval1 p hp1)
    · have hpeq : p = out1.length := by simp [out2] at hp; omega
      subst hpeq; exact hsbot_v
  have href2 : (out2.getLast hne2).clause = ∅ := by simp [out2, hsbot_c]
  refine ⟨⟨⟨out2, hne2, hval2⟩, href2⟩, ?_, ?_⟩
  · change out2.length = 2 * n - 1
    simp only [out2, out1, List.length_append, List.length_singleton, hdlen]
    omega
  · apply stepsWidth_le_of_all
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_append.mp hx1 with hx0 | hxA
      · exact (clause_width_le_stepsWidth hx0).trans hdwid
      · rw [List.mem_singleton.mp hxA]
        change A_last.width ≤ 2
        simp [A_last, Clause.width]
    · rw [List.mem_singleton.mp hx2]
      change sbot.clause.width ≤ 2
      rw [hsbot_c]
      simp [Clause.width]

/-! ## Section 5: Gaussian Elimination (`𝔽₂`-Linear / `Res(⊕)`) Contrast -/

/-- A linear `𝔽₂` parity equation `∑_{e ∈ lhs} x_e = rhs` over `m` edge variables. -/
structure LinearEq (m : ℕ) where
  -- Set of edge variables summed on the left-hand side.
  lhs : Finset (Fin m)
  -- Target parity value on the right-hand side.
  rhs : ZMod 2
deriving DecidableEq

/-- Semantics of a linear `𝔽₂` parity equation under an edge assignment `α`. -/
def LinearEq.eval {m : ℕ} (α : EdgeAssign m) (eq : LinearEq m) : Prop :=
  (∑ e ∈ eq.lhs, α e) = eq.rhs

/-- Mod-2 addition of two linear equations (symmetric difference of variable sets, sum of RHS). -/
def LinearEq.add {m : ℕ} (eq₁ eq₂ : LinearEq m) : LinearEq m :=
  ⟨symmDiff eq₁.lhs eq₂.lhs, eq₁.rhs + eq₂.rhs⟩

/-- Mod-2 equation addition is sound over `ZMod 2`. -/
theorem LinearEq.eval_add {m : ℕ} {α : EdgeAssign m} {eq₁ eq₂ : LinearEq m}
    (h₁ : eq₁.eval α) (h₂ : eq₂.eval α) : (eq₁.add eq₂).eval α := by
  unfold LinearEq.eval at h₁ h₂ ⊢
  unfold LinearEq.add
  have hsum : ∑ e ∈ symmDiff eq₁.lhs eq₂.lhs, α e =
      (∑ e ∈ eq₁.lhs, α e) + (∑ e ∈ eq₂.lhs, α e) := by
    have h1 : ∀ s : Finset (Fin m), ∑ e ∈ s, α e = ∑ e : Fin m, if e ∈ s then α e else 0 :=
      fun s => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, h1, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1e : e ∈ eq₁.lhs <;> by_cases h2e : e ∈ eq₂.lhs <;>
      simp [Finset.mem_symmDiff, h1e, h2e, zmod2_add_self]
  rw [hsum, h₁, h₂]

/-- A single step in an `𝔽₂`-linear (`Res(⊕)` / Gaussian elimination) refutation of `(G, σ)`. -/
inductive LinearResStep (G : UrqGraph) where
  -- Introduce the parity equation of vertex `v`: `∑_{e ∈ incEdges v} x_e = σ v`.
  | vertexAxiom (v : Fin G.numV) : LinearResStep G
  -- Add earlier equations `i` and `j` mod 2.
  | addEq (i j : ℕ) (eq : LinearEq G.numE) : LinearResStep G

/-- The linear equation derived by a `LinearResStep`. -/
def LinearResStep.equation {G : UrqGraph} (σ : VertexCharge G.numV) :
    LinearResStep G → LinearEq G.numE
  | .vertexAxiom v => ⟨G.incEdges v, σ v⟩
  | .addEq _ _ eq => eq

/-- Validity of step `k` in an `𝔽₂`-linear refutation. -/
def LinearResStepValid (G : UrqGraph) (σ : VertexCharge G.numV)
    (steps : List (LinearResStep G)) (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .vertexAxiom _ => True
  | .addEq i j eq =>
      ∃ (hi : i < k) (hj : j < k),
        eq = ((steps[i]'(Nat.lt_trans hi hk)).equation σ).add
          ((steps[j]'(Nat.lt_trans hj hk)).equation σ)

/-- A complete `𝔽₂`-linear (`Res(⊕)` / Gaussian elimination) refutation of `tseitinCNF G σ`,
deriving the contradiction `0 = 1` (`⟨∅, 1⟩`). -/
structure LinearResProof (G : UrqGraph) (σ : VertexCharge G.numV) where
  -- Ordered list of linear proof steps.
  steps : List (LinearResStep G)
  -- Nonempty step list.
  nonempty : steps ≠ []
  -- Every step is valid.
  valid : ∀ k (hk : k < steps.length), LinearResStepValid G σ steps k hk
  -- Final derived equation is the contradiction `0 = 1`.
  refutes : (steps.getLast nonempty).equation σ = ⟨∅, 1⟩

/-- Proof size of a `LinearResProof`. -/
def LinearResProof.size {G : UrqGraph} {σ : VertexCharge G.numV} (π : LinearResProof G σ) : ℕ :=
  π.steps.length

/-- **Soundness of `LinearResProof`:** any `LinearResProof G σ` certifies that `tseitinCNF G σ` is
unsatisfiable. -/
theorem linearResProof_sound {G : UrqGraph} {σ : VertexCharge G.numV}
    (π : LinearResProof G σ) : (tseitinCNF G σ).Unsat := by
  intro α hsat
  have hall := (tseitinCNF_eval_iff G σ α).mp hsat
  have hstep : ∀ k (hk : k < π.steps.length), ((π.steps[k]'hk).equation σ).eval α := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hv := π.valid k hk
      unfold LinearResStepValid at hv
      cases hsk : π.steps[k]'hk with
      | vertexAxiom v =>
          exact hall v
      | addEq i j eq =>
          rw [hsk] at hv
          obtain ⟨hi, hj, rfl⟩ := hv
          exact LinearEq.eval_add (ih i hi (Nat.lt_trans hi hk)) (ih j hj (Nat.lt_trans hj hk))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := hstep (π.steps.length - 1) (Nat.sub_lt hpos (by omega))
  rw [← List.getLast_eq_getElem π.nonempty, π.refutes] at hlast
  simp only [LinearEq.eval, Finset.sum_empty] at hlast
  exact absurd hlast (by decide)

/-- Helper: adding a vertex's incident edges to `G.edgeBoundary U` via symmetric difference yields
`G.edgeBoundary (insert v U)` when `v ∉ U`. -/
private theorem symmDiff_edgeBoundary_incEdges (G : UrqGraph)
    (U : Finset (Fin G.numV)) {v : Fin G.numV} (hv : v ∉ U) :
    symmDiff (G.edgeBoundary U) (G.incEdges v) = G.edgeBoundary (insert v U) := by
  ext e
  simp only [Finset.mem_symmDiff, UrqGraph.mem_edgeBoundary, UrqGraph.mem_incEdges,
    Finset.mem_insert]
  have hne := G.no_loop e
  set u := (G.endpoints e).1
  set w := (G.endpoints e).2
  by_cases hu : u ∈ U <;> by_cases hw : w ∈ U <;>
    by_cases huv : u = v <;> by_cases hwv : w = v
  all_goals
    first
    | (rw [huv] at hu; exact absurd hu hv)
    | (rw [hwv] at hw; exact absurd hw hv)
    | (have : u = w := huv.trans hwv.symm; exact absurd this hne)
    | simp [hu, hw, huv, hwv, hv]

/-- **Gaussian Elimination (`Res(⊕)`) Linear-Size Upper Bound:**
For EVERY graph `G` with `1 ≤ |V|` and EVERY odd vertex charge `σ` (including the hard `8`-regular
expanders requiring `2 ^ Ω(n)` general DAG Resolution size!), there exists a `LinearResProof G σ`
of linear size `2 * G.numV - 1`. -/
theorem urquhart87_gaussian_elim_linear_refutation (G : UrqGraph) (hn : 1 ≤ G.numV)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) :
    ∃ π : LinearResProof G σ, π.size = 2 * G.numV - 1 := by
  -- Prefix vertex sets `U_k = {v | v.val < k}`.
  let U : ℕ → Finset (Fin G.numV) := fun k => Finset.univ.filter fun v => v.val < k
  have hU1 : U 1 = {⟨0, by omega⟩} := by
    ext v; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; simp⟩
  have hUsucc : ∀ k (hk : k < G.numV), U (k + 1) = insert ⟨k, hk⟩ (U k) := by
    intro k hk
    ext v
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases heq : v.val = k
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h)
      · dsimp; omega
      · omega
  have hUall : U G.numV = Finset.univ := by ext v; simp [U]
  -- Inductively derive `⟨G.edgeBoundary (U (k + 1)), ∑ v ∈ U (k + 1), σ v⟩` in `2 * k + 1` steps.
  have hbuild : ∀ k (hk : k < G.numV),
      ∃ (steps : List (LinearResStep G)) (hne : steps ≠ []),
        steps.length = 2 * k + 1 ∧
        (∀ p (hp : p < steps.length), LinearResStepValid G σ steps p hp) ∧
        (steps.getLast hne).equation σ =
          ⟨G.edgeBoundary (U (k + 1)), ∑ v ∈ U (k + 1), σ v⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨[.vertexAxiom ⟨0, hk⟩], List.cons_ne_nil _ _, rfl, fun p hp => by
          have hp0 : p = 0 := by simp at hp; omega
          subst hp0; trivial, ?_⟩
        simp only [List.getLast_singleton, LinearResStep.equation, hU1,
          UrqGraph.edgeBoundary_singleton, Finset.sum_singleton]
    | succ k ih =>
        intro hk
        obtain ⟨steps, hne, hlen, hval, hlast⟩ := ih (by omega)
        let vk : Fin G.numV := ⟨k + 1, hk⟩
        have hnot : vk ∉ U (k + 1) := by simp [U, vk]
        let eqNext : LinearEq G.numE :=
          ⟨G.edgeBoundary (U (k + 2)), ∑ v ∈ U (k + 2), σ v⟩
        let out1 := steps ++ [.vertexAxiom vk]
        let out2 := out1 ++ [.addEq (steps.length - 1) steps.length eqNext]
        have hvalid_app : ∀ (xs : List (LinearResStep G)) (s : LinearResStep G) (p : ℕ)
            (hp : p < xs.length),
            LinearResStepValid G σ xs p hp →
            LinearResStepValid G σ (xs ++ [s]) p (Nat.lt_trans hp (by simp)) := by
          intro xs s p hp hv
          unfold LinearResStepValid at hv ⊢
          rw [List.getElem_append_left hp]
          cases hsp : xs[p]'hp with
          | vertexAxiom _ => trivial
          | addEq i j eq =>
              rw [hsp] at hv
              obtain ⟨hi, hj, hEq⟩ := hv
              exact ⟨hi, hj, by
                simpa [List.getElem_append_left (Nat.lt_trans hi hp),
                  List.getElem_append_left (Nat.lt_trans hj hp)] using hEq⟩
        have hval1 : ∀ p (hp : p < out1.length), LinearResStepValid G σ out1 p hp := by
          intro p hp
          by_cases hp0 : p < steps.length
          · exact hvalid_app steps _ p hp0 (hval p hp0)
          · have hpeq : p = steps.length := by simp [out1] at hp; omega
            subst hpeq
            unfold LinearResStepValid
            simp [out1]
        have hval2 : ∀ p (hp : p < out2.length), LinearResStepValid G σ out2 p hp := by
          intro p hp
          by_cases hp1 : p < out1.length
          · exact hvalid_app out1 _ p hp1 (hval1 p hp1)
          · have hpeq : p = out1.length := by simp [out2] at hp; omega
            subst hpeq
            unfold LinearResStepValid
            simp only [out2, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            have hi1 : steps.length - 1 < out1.length := by
              dsimp only [out1]; rw [List.length_append, List.length_singleton]; omega
            have hj1 : steps.length < out1.length := by simp [out1]
            refine ⟨hi1, hj1, ?_⟩
            have hprev_lt : steps.length - 1 < steps.length := by omega
            rw [List.getElem_append_left hi1, List.getElem_append_left hprev_lt,
              List.getElem_append_left hj1]
            have hgetLast : (steps[steps.length - 1]'hprev_lt).equation σ =
                ⟨G.edgeBoundary (U (k + 1)), ∑ v ∈ U (k + 1), σ v⟩ := by
              rw [← List.getLast_eq_getElem hne]; exact hlast
            rw [hgetLast]
            simp only [out1, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero, LinearResStep.equation, LinearEq.add, eqNext]
            congr 1
            · rw [hUsucc (k + 1) hk]
              exact (symmDiff_edgeBoundary_incEdges G (U (k + 1)) hnot).symm
            · rw [hUsucc (k + 1) hk, Finset.sum_insert hnot, add_comm]
        refine ⟨out2, by simp [out2], by simp [out2, out1, hlen]; omega, hval2, ?_⟩
        simp [out2, LinearResStep.equation, eqNext]
  obtain ⟨steps, hne, hlen, hval, hlast⟩ := hbuild (G.numV - 1) (by omega)
  have hlast_eq : (steps.getLast hne).equation σ = ⟨∅, 1⟩ := by
    rw [hlast, show G.numV - 1 + 1 = G.numV by omega, hUall, G.edgeBoundary_univ]
    exact congrArg (LinearEq.mk ∅) hodd
  refine ⟨⟨steps, hne, hval, hlast_eq⟩, ?_⟩
  change steps.length = 2 * G.numV - 1
  omega

end PNP.Urquhart87TseitinExpResLBTheorem
