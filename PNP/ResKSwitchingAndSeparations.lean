/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKSwitchingCore
import PNP.AC0FregePHPLowerBound
import PNP.OrderingPrincipleSeparation

/-!
# `k`-DNF Switching Separations: `PHP_n` Lower Bounds & Strict `Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰-Frege`

Proves exponential lower bounds for Krajíček's `k`-DNF Resolution calculus `Res(k)` (`PHP_n` and
`(k + 1)`-XOR lifted one-way 3-CNF ordering contradictions `e3OrdXorCNF n k`) and establishes the
Segerlind–Buss–Impagliazzo strict infinite `k`-DNF hierarchy (`Res(k) ⊊_p Res(k + 1)` for every
`k ≥ 1`, *FOCS 2002* / *SIAM J. Comput.* 2004; Esteban–Galesi–Messner *CCC 2002*) together with
strict domination by bounded-depth `AC⁰`-Frege, `TC⁰`-Frege, and unrestricted Frege.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResKSwitchingAndSeparations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore

export PNP.ResKSwitchingCore
  (resK_switching_lemma resK_switching_family_exists_good_outcome resK_dt_height_to_dagRes_width)

/-! ## Section 1: Unconditional Exponential & Superpolynomial `Res(k)` Lower Bounds on `PHP_n` -/

private theorem succ_le_two_pow_pos : ∀ u : Nat, 1 ≤ u → u + 1 ≤ 2 ^ u
  | 0, h => by omega
  | 1, _ => by decide
  | u + 2, _ => by
      have ih := succ_le_two_pow_pos (u + 1) (by omega)
      rw [Nat.pow_succ 2 (u + 1)]
      omega

private theorem le_of_pow4_le_pow4 {a b : Nat} (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  if hle : a ≤ b then
    exact hle
  else
    exfalso
    have hlt : b + 1 ≤ a := by omega
    have hp := Nat.pow_le_pow_left hlt 4
    have hgt : b ^ 4 < (b + 1) ^ 4 := by
      have h1 : b < b + 1 := Nat.lt_succ_self b
      calc b ^ 4 ≤ (b + 1) ^ 3 * b := by
            have : b ^ 3 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ b) 3
            simpa [Nat.pow_succ] using Nat.mul_le_mul_right b this
        _ < (b + 1) ^ 3 * (b + 1) :=
            Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (Nat.succ_pos b))
        _ = (b + 1) ^ 4 := (Nat.pow_succ (b + 1) 3).symm
    omega

/-- **Superpolynomial `Res(k)` Lower Bound on `PHP_n`:**
For every `k`, degree `deg`, and constant `C`, there exists `n ≥ 2` such that every `Res(k)`
refutation `π : ResKProof k (phpCNF n)` satisfies `C * (n + 2) ^ deg < π.symbolSize`. -/
theorem resK_php_superpoly_lower_bound (k deg C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ π : ResKProof k (phpCNF n), C * (n + 2) ^ deg < π.symbolSize := by
  let D := max deg 3
  let deg' := 4 * D
  let C' := 200 * (C + 6) ^ 4
  obtain ⟨n, hn2, hlb⟩ := ac0_frege_php_superpoly_lower_bound 1 deg' C'
  refine ⟨n, hn2, fun π => ?_⟩
  if hgt : C * (n + 2) ^ deg < π.symbolSize then
    exact hgt
  else
    exfalso
    have hle_sz : π.symbolSize ≤ C * (n + 2) ^ deg := Nat.le_of_not_lt hgt
    obtain ⟨π', hπ'⟩ := resK_to_ac0Frege (d := 1) (Nat.le_refl 1) π
    let N := n + 2
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have h1 : π.symbolSize ≤ C * N ^ D :=
      Nat.le_trans hle_sz (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN1 (Nat.le_max_left deg 3)))
    have h2 : cnfSize (phpCNF n) ≤ 4 * N ^ D :=
      Nat.le_trans (cnfSize_phpCNF_le n)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hN1 (Nat.le_max_right deg 3)))
    have h3 : 2 ≤ 2 * N ^ D := by
      have hpow1 : 1 ≤ N ^ D := Nat.one_le_pow D N hN1
      omega
    have hsum : π.symbolSize + cnfSize (phpCNF n) + 2 ≤ (C + 6) * N ^ D := by
      calc π.symbolSize + cnfSize (phpCNF n) + 2
          ≤ C * N ^ D + 4 * N ^ D + 2 * N ^ D := Nat.add_le_add (Nat.add_le_add h1 h2) h3
        _ = (C + 6) * N ^ D := by
            rw [← Nat.add_mul, ← Nat.add_mul]
    have hub : π'.symbolSize ≤ C' * N ^ deg' := by
      calc π'.symbolSize
          ≤ 200 * (π.symbolSize + cnfSize (phpCNF n) + 2) ^ 4 := hπ'
        _ ≤ 200 * ((C + 6) * N ^ D) ^ 4 := Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hsum 4)
        _ = C' * N ^ deg' := by
            dsimp only [C', deg']
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D 4, Nat.mul_assoc]
    exact absurd hub (Nat.not_le_of_lt (hlb π'))

/-- **Unconditional Exponential `Res(k)` Lower Bound on `PHP_n`:**
For every `k : Nat` and every `n ≥ (2 ^ 17) ^ 125`, every `Res(k)` refutation
`π : ResKProof k (phpCNF n)` satisfies `2 ^ (natRoot 125 n / 8) ≤ π.symbolSize`. -/
theorem resK_php_exp_lower_bound (k n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n)
    (π : ResKProof k (phpCNF n)) :
    2 ^ (natRoot 125 n / 8) ≤ π.symbolSize := by
  let r := natRoot 125 n
  have hr_ge : 2 ^ 17 ≤ r := natRoot_ge_of_pow_le (by decide : 1 ≤ 125) hn
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege (d := 1) (Nat.le_refl 1) π
  have hac0 : 2 ^ r ≤ π'.symbolSize := by
    have hbase := ac0_frege_php_exponential_lower_bound 1 n
      (Nat.le_trans (Nat.pow_le_pow_left (by decide : 4 ≤ 2 ^ 17) 125) hn) π'
    exact hbase.2
  let X := π.symbolSize + cnfSize (phpCNF n) + 2
  let t := r / 8
  have ht_ge : 16384 ≤ t := by dsimp only [t]; omega
  have hpow4 : (2 ^ (2 * t)) ^ 4 ≤ (4 * X) ^ 4 := by
    calc (2 ^ (2 * t)) ^ 4
        = 2 ^ (2 * t * 4) := (Nat.pow_mul 2 (2 * t) 4).symm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by dsimp only [t]; omega)
      _ ≤ π'.symbolSize := hac0
      _ ≤ 200 * X ^ 4 := hπ'
      _ ≤ 256 * X ^ 4 := Nat.mul_le_mul_right (X ^ 4) (by decide)
      _ = (4 * X) ^ 4 := by rw [Nat.mul_pow]
  have h2t_le : 2 ^ (2 * t) ≤ 4 * X := le_of_pow4_le_pow4 hpow4
  let u := t / 256
  have hu_ge : 64 ≤ u := by dsimp only [u]; omega
  have h2r_le : 2 * r ≤ 2 ^ (u + 13) := by
    have hr_u : 2 * r ≤ 2 ^ 13 * (u + 1) := by dsimp only [u, t]; omega
    calc 2 * r ≤ 2 ^ 13 * (u + 1) := hr_u
      _ ≤ 2 ^ 13 * 2 ^ u := Nat.mul_le_mul_left _ (succ_le_two_pow_pos u (by omega))
      _ = 2 ^ (u + 13) := by rw [← Nat.pow_add, Nat.add_comm 13 u]
  have hn_lt : n < (r + 1) ^ 125 := lt_succ_natRoot_pow 125 n (by decide)
  have hN_le : n + 2 ≤ (2 * r) ^ 126 := by
    have hr1 : r + 1 ≤ 2 * r := by omega
    have hp1 : (r + 1) ^ 125 ≤ (2 * r) ^ 125 := Nat.pow_le_pow_left hr1 125
    have h2r_ge2 : 2 ≤ 2 * r := by omega
    have hp2 : 2 * (2 * r) ^ 125 ≤ (2 * r) ^ 126 := by
      rw [Nat.pow_succ (2 * r) 125, Nat.mul_comm 2 _]
      exact Nat.mul_le_mul_left _ h2r_ge2
    have hpos : 2 ≤ (2 * r) ^ 125 := by
      calc 2 ≤ 2 * r := h2r_ge2
        _ = (2 * r) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (2 * r) ^ 125 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hcnf_le : 4 * (cnfSize (phpCNF n) + 2) ≤ 2 ^ (2 * t - 1) := by
    have hcsz := cnfSize_phpCNF_le n
    have h2r_ge32 : 32 ≤ (2 * r) ^ 6 := by
      calc 32 ≤ 2 ^ 6 := by decide
        _ ≤ (2 * r) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have hc1 : 4 * (cnfSize (phpCNF n) + 2) ≤ 32 * (n + 2) ^ 3 := by
      have h1pos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      omega
    have hN_pow2 : n + 2 ≤ 2 ^ ((u + 13) * 126) := by
      calc n + 2 ≤ (2 * r) ^ 126 := hN_le
        _ ≤ (2 ^ (u + 13)) ^ 126 := Nat.pow_le_pow_left h2r_le 126
        _ = 2 ^ ((u + 13) * 126) := (Nat.pow_mul 2 (u + 13) 126).symm
    have h2r6_pow2 : (2 * r) ^ 6 ≤ 2 ^ ((u + 13) * 6) := by
      calc (2 * r) ^ 6 ≤ (2 ^ (u + 13)) ^ 6 := Nat.pow_le_pow_left h2r_le 6
        _ = 2 ^ ((u + 13) * 6) := (Nat.pow_mul 2 (u + 13) 6).symm
    calc 4 * (cnfSize (phpCNF n) + 2)
        ≤ 32 * (n + 2) ^ 3 := hc1
      _ ≤ (2 * r) ^ 6 * (2 ^ ((u + 13) * 126)) ^ 3 :=
          Nat.mul_le_mul h2r_ge32 (Nat.pow_le_pow_left hN_pow2 3)
      _ ≤ 2 ^ ((u + 13) * 6) * 2 ^ (((u + 13) * 126) * 3) := by
          rw [← Nat.pow_mul 2 ((u + 13) * 126) 3]
          exact Nat.mul_le_mul_right _ h2r6_pow2
      _ = 2 ^ ((u + 13) * 6 + ((u + 13) * 126) * 3) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * t - 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [u]; omega)
  have hsz4 : 2 ^ (2 * t - 1) ≤ 4 * π.symbolSize := by
    have hsplit : 2 ^ (2 * t) = 2 ^ (2 * t - 1) + 2 ^ (2 * t - 1) := by
      calc 2 ^ (2 * t) = 2 ^ ((2 * t - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (2 * t - 1) + 2 ^ (2 * t - 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hX : 4 * X = 4 * π.symbolSize + 4 * (cnfSize (phpCNF n) + 2) := by
      dsimp only [X]; omega
    omega
  have h2t_sub3 : 4 * 2 ^ (2 * t - 3) = 2 ^ (2 * t - 1) := by
    calc 4 * 2 ^ (2 * t - 3)
        = 2 ^ (2 * t - 3) * 2 ^ 2 := Nat.mul_comm 4 _
      _ = 2 ^ ((2 * t - 3) + 2) := (Nat.pow_add 2 (2 * t - 3) 2).symm
      _ = 2 ^ (2 * t - 1) := congrArg (2 ^ ·) (by omega)
  have hle_sub3 : 2 ^ (2 * t - 3) ≤ π.symbolSize := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ 2 * t - 3)) hle_sub3

/-! ## Section 2: One-Way 3-CNF Ordering Principle `e3OrdCNF n` (Poly `DAGRes` Size vs `Ω(n)` Width) -/

/-- Total number of Boolean variables `n * n + n * (n + 1)` in `e3OrdCNF n`. -/
def ordVarCount (n : Nat) : Nat :=
  n * n + n * (n + 1)

/-- Order comparison variable `x_{i, j}` (`i, j : Fin n`) in `e3OrdCNF n`. -/
def ordVarX (n : Nat) (i j : Fin n) : Fin (ordVarCount n) :=
  ⟨i.val * n + j.val, by
    dsimp only [ordVarCount]
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Running chain-disjunction variable `y_{i, t}` (`i : Fin n`, `t : Fin (n + 1)`) in `e3OrdCNF n`. -/
def ordVarY (n : Nat) (i : Fin n) (t : Fin (n + 1)) : Fin (ordVarCount n) :=
  ⟨n * n + (i.val * (n + 1) + t.val), by
    dsimp only [ordVarCount]
    have h1 : (i.val + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem ordVarX_ne_ordVarY {n : Nat} (i j : Fin n) (i' : Fin n) (t : Fin (n + 1)) :
    ordVarX n i j ≠ ordVarY n i' t := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [ordVarX, ordVarY] at hv
  have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem ordVarX_inj {n : Nat} {i₁ j₁ i₂ j₂ : Fin n}
    (h : ordVarX n i₁ j₁ = ordVarX n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [ordVarX] at hv
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hi : i₁.val = i₂.val := by
    have hd1 : (n * i₁.val + j₁.val) / n = i₁.val := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have hd2 : (n * i₂.val + j₂.val) / n = i₂.val := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [Nat.mul_comm i₁.val n, Nat.mul_comm i₂.val n] at hv
    rw [← hd1, hv, hd2]
  exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; omega)⟩

private theorem ordVarY_inj {n : Nat} {i₁ i₂ : Fin n} {t₁ t₂ : Fin (n + 1)}
    (h : ordVarY n i₁ t₁ = ordVarY n i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hv := congrArg Fin.val h
  dsimp only [ordVarY] at hv
  have hv' : i₁.val * (n + 1) + t₁.val = i₂.val * (n + 1) + t₂.val := by omega
  have hi : i₁.val = i₂.val := by
    have hd1 : ((n + 1) * i₁.val + t₁.val) / (n + 1) = i₁.val := by
      rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt t₁.isLt, Nat.add_zero]
    have hd2 : ((n + 1) * i₂.val + t₂.val) / (n + 1) = i₂.val := by
      rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt t₂.isLt, Nat.add_zero]
    rw [Nat.mul_comm i₁.val (n + 1), Nat.mul_comm i₂.val (n + 1)] at hv'
    rw [← hd1, hv', hd2]
  exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv'; omega)⟩

/-- Asymmetry clause `¬x_{i, j} ∨ ¬x_{j, i}` in `e3OrdCNF n`. -/
def e3AsymClause (n : Nat) (i j : Fin n) : Clause (ordVarCount n) :=
  [⟨ordVarX n i j, false⟩, ⟨ordVarX n j i, false⟩]

/-- Transitivity clause `¬x_{i, j} ∨ ¬x_{j, m} ∨ x_{i, m}` in `e3OrdCNF n`. -/
def e3TransClause (n : Nat) (i j m : Fin n) : Clause (ordVarCount n) :=
  [⟨ordVarX n i j, false⟩, ⟨ordVarX n j m, false⟩, ⟨ordVarX n i m, true⟩]

/-- Chain start unit clause `y_{i, 0}` in `e3OrdCNF n`. -/
def e3ChainStart (n : Nat) (i : Fin n) : Clause (ordVarCount n) :=
  [⟨ordVarY n i ⟨0, Nat.succ_pos n⟩, true⟩]

/-- Chain end unit clause `¬y_{i, n}` in `e3OrdCNF n`. -/
def e3ChainEnd (n : Nat) (i : Fin n) : Clause (ordVarCount n) :=
  [⟨ordVarY n i ⟨n, Nat.lt_succ_self n⟩, false⟩]

/-- One-way chain step clause for element `i` at step `t : Fin n`:
`¬y_{i, i} ∨ y_{i, i + 1}` when `t = i`, and `¬y_{i, t} ∨ x_{i, t} ∨ y_{i, t + 1}` when `t ≠ i`. -/
def e3ChainStep (n : Nat) (i t : Fin n) : Clause (ordVarCount n) :=
  let y_curr : Lit (ordVarCount n) := ⟨ordVarY n i ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, false⟩
  let y_next : Lit (ordVarCount n) := ⟨ordVarY n i ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩, true⟩
  if t = i then
    [y_curr, y_next]
  else
    [y_curr, ⟨ordVarX n i t, true⟩, y_next]

/-- All asymmetry clauses of `e3OrdCNF n`. -/
def e3AsymClauses (n : Nat) : CNF (ordVarCount n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).map fun j => e3AsymClause n i j

/-- All transitivity clauses of `e3OrdCNF n`. -/
def e3TransClauses (n : Nat) : CNF (ordVarCount n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
      ((List.finRange n).filter (fun m => decide (m ≠ i) && decide (m ≠ j))).map fun m =>
        e3TransClause n i j m

/-- All one-way chain clauses for element `i` (`n + 2` clauses of width `≤ 3`). -/
def e3ChainClausesFor (n : Nat) (i : Fin n) : CNF (ordVarCount n) :=
  e3ChainStart n i :: e3ChainEnd n i :: (List.finRange n).map (e3ChainStep n i)

/-- The One-Way 3-CNF Ordering Principle `e3OrdCNF n` over `ordVarCount n` variables. -/
def e3OrdCNF (n : Nat) : CNF (ordVarCount n) :=
  e3AsymClauses n ++ e3TransClauses n ++ (List.finRange n).flatMap (e3ChainClausesFor n)

/-- Every clause in `e3OrdCNF n` has length at most `3`. -/
theorem length_le_three_of_mem_e3OrdCNF {n : Nat} {c : Clause (ordVarCount n)}
    (hc : c ∈ e3OrdCNF n) : c.length ≤ 3 := by
  dsimp only [e3OrdCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
      simp [e3AsymClause]
    · obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp h2
      obtain ⟨j, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm2
      simp [e3TransClause]
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp h3
    dsimp only [e3ChainClausesFor] at hci
    rcases List.mem_cons.mp hci with rfl | hci'
    · simp [e3ChainStart]
    · rcases List.mem_cons.mp hci' with rfl | hstep
      · simp [e3ChainEnd]
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hstep
        dsimp only [e3ChainStep]
        split_ifs <;> simp

/-- `cnfWidth (e3OrdCNF n) ≤ 3` for all `n`. -/
theorem cnfWidth_e3OrdCNF_le (n : Nat) : cnfWidth (e3OrdCNF n) ≤ 3 :=
  cnfWidth_le_of_all fun c hc =>
    Nat.le_trans (length_dedupLits_le c) (length_le_three_of_mem_e3OrdCNF hc)

private theorem flatMap_length_le_const {α β : Type} (B : Nat) :
    ∀ (xs : List α) (f : α → List β), (∀ x ∈ xs, (f x).length ≤ B) →
      (xs.flatMap f).length ≤ xs.length * B
  | [], _, _ => by simp
  | x :: xs, f, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := flatMap_length_le_const B xs f fun y hy => h y (List.mem_cons_of_mem x hy)
      omega

private theorem e3OrdCNF_length_le (n : Nat) : (e3OrdCNF n).length ≤ 2 * (n + 2) ^ 3 := by
  have h1 : (e3AsymClauses n).length ≤ n * n := by
    dsimp only [e3AsymClauses]
    calc ((List.finRange n).flatMap _).length
        ≤ (List.finRange n).length * n :=
          flatMap_length_le_const n _ _ fun i _ => by
            rw [List.length_map]
            exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      _ = n * n := by rw [List.length_finRange]
  have h2 : (e3TransClauses n).length ≤ n * (n * n) := by
    dsimp only [e3TransClauses]
    calc ((List.finRange n).flatMap _).length
        ≤ (List.finRange n).length * (n * n) :=
          flatMap_length_le_const (n * n) _ _ fun i _ => by
            calc (((List.finRange n).filter _).flatMap _).length
                ≤ ((List.finRange n).filter _).length * n :=
                  flatMap_length_le_const n _ _ fun j _ => by
                    rw [List.length_map]
                    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
              _ ≤ n * n := Nat.mul_le_mul_right n
                  (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
      _ = n * (n * n) := by rw [List.length_finRange]
  have h3 : ((List.finRange n).flatMap (e3ChainClausesFor n)).length ≤ n * (n + 2) := by
    calc ((List.finRange n).flatMap (e3ChainClausesFor n)).length
        ≤ (List.finRange n).length * (n + 2) :=
          flatMap_length_le_const (n + 2) _ _ fun i _ => by simp [e3ChainClausesFor]
      _ = n * (n + 2) := by rw [List.length_finRange]
  dsimp only [e3OrdCNF]
  rw [List.length_append, List.length_append]
  have hp3 : (n + 2) ^ 3 = (n + 2) * ((n + 2) * (n + 2)) := by
    rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
  have ha : n * (n * n) ≤ (n + 2) ^ 3 := by
    rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have hb : n * n + n * (n + 2) ≤ (n + 2) ^ 3 := by
    rw [hp3]
    calc n * n + n * (n + 2) = n * (n + (n + 2)) := (Nat.mul_add n n (n + 2)).symm
      _ ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (n + 2) * ((n + 2) * (n + 2)) :=
          Nat.mul_le_mul_left (n + 2) (Nat.mul_le_mul_right (n + 2) (by omega))
  omega

/-- Explicit cubic CNF size bound `cnfSize (e3OrdCNF n) ≤ 8 * (n + 2) ^ 3`. -/
theorem cnfSize_e3OrdCNF_le (n : Nat) : cnfSize (e3OrdCNF n) ≤ 8 * (n + 2) ^ 3 := by
  calc cnfSize (e3OrdCNF n)
      ≤ (e3OrdCNF n).length * 4 := cnfSize_le 4 (e3OrdCNF n) fun c hc => by
          have := length_le_three_of_mem_e3OrdCNF hc; omega
    _ ≤ (2 * (n + 2) ^ 3) * 4 := Nat.mul_le_mul_right 4 (e3OrdCNF_length_le n)
    _ = 8 * (n + 2) ^ 3 := by omega

/-! ### Part 2A: Polynomial `O(n ^ 3)` DAG Resolution Refutation of `e3OrdCNF n` -/

private theorem dagStepsValid_append {N : Nat} {cnf : CNF N} :
    ∀ (s₁ s₂ : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ &&
         dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | [], s₂, prev => by simp [dagStepsValid]
  | s :: ss, s₂, prev => by
      simp only [List.cons_append, dagStepsValid, List.map_cons]
      rw [dagStepsValid_append ss s₂ (prev ++ [s.clause]), Bool.and_assoc]
      simp [List.append_assoc]

/-- Composable incremental builder for `DAGResStep` derivations. -/
private structure DAGBuilder {N : Nat} (cnf : CNF N) where
  steps : List (DAGResStep N)
  valid : dagStepsValid cnf [] steps = true

private def DAGBuilder.derived {N : Nat} {cnf : CNF N} (b : DAGBuilder cnf) : List (Clause N) :=
  b.steps.map DAGResStep.clause

private def DAGBuilder.push {N : Nat} {cnf : CNF N} (b : DAGBuilder cnf) (s : DAGResStep N)
    (hv : s.isValid cnf b.derived = true) :
    { p : DAGBuilder cnf × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      p.1.derived[p.2]? = some s.clause } := by
  let b' : DAGBuilder cnf :=
    { steps := b.steps ++ [s]
      valid := by
        rw [dagStepsValid_append, b.valid, Bool.true_and, List.nil_append]
        dsimp only [dagStepsValid]
        dsimp only [DAGBuilder.derived] at hv
        rw [hv]; rfl }
  refine ⟨(b', b.steps.length), rfl, rfl, ?_⟩
  dsimp only [DAGBuilder.derived, b']
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

private theorem DAGBuilder.get_mono {N : Nat} {cnf : CNF N} {b₁ b₂ : DAGBuilder cnf}
    {ext : List (DAGResStep N)} (hext : b₂.steps = b₁.steps ++ ext)
    {i : Nat} {c : Clause N} (h : b₁.derived[i]? = some c) :
    b₂.derived[i]? = some c := by
  dsimp only [DAGBuilder.derived] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [hext, List.map_append, List.getElem?_append_left hi, h]

/-- Lift a variable of `gtCNF n` (`Fin (n * n)`) into `Fin (ordVarCount n)`. -/
def liftGtVar (n : Nat) (v : Fin (n * n)) : Fin (ordVarCount n) :=
  ⟨v.val, by dsimp only [ordVarCount]; omega⟩

/-- Lift a literal of `gtCNF n` into `Lit (ordVarCount n)`. -/
def liftGtLit (n : Nat) (l : Lit (n * n)) : Lit (ordVarCount n) :=
  ⟨liftGtVar n l.var, l.sign⟩

/-- Lift a clause of `gtCNF n` into `Clause (ordVarCount n)`. -/
def liftGtClause (n : Nat) (c : Clause (n * n)) : Clause (ordVarCount n) :=
  c.map (liftGtLit n)

private def chainPrefLits (n : Nat) (i : Fin n) : Nat → Clause (ordVarCount n)
  | 0 => []
  | t + 1 =>
      if ht : t < n then
        if (⟨t, ht⟩ : Fin n) = i then chainPrefLits n i t
        else chainPrefLits n i t ++ [⟨ordVarX n i ⟨t, ht⟩, true⟩]
      else chainPrefLits n i t

private theorem mem_chainPrefLits_sub_gtNoMax {n : Nat} (i : Fin n) :
    ∀ (t : Nat) {l : Lit (ordVarCount n)},
      l ∈ chainPrefLits n i t → l ∈ liftGtClause n (gtNoMaxClause n i)
  | 0, _, h => by cases h
  | t + 1, l, h => by
      dsimp only [chainPrefLits] at h
      by_cases ht : t < n
      · simp only [ht, ↓reduceDIte] at h
        by_cases hti : (⟨t, ht⟩ : Fin n) = i
        · simp only [hti, ↓reduceIte] at h
          exact mem_chainPrefLits_sub_gtNoMax i t h
        · simp only [hti, ↓reduceIte] at h
          rcases List.mem_append.mp h with hp | hlast
          · exact mem_chainPrefLits_sub_gtNoMax i t hp
          · obtain rfl := List.mem_singleton.mp hlast
            dsimp only [liftGtClause, gtNoMaxClause]
            rw [List.mem_map]
            refine ⟨⟨gtVar n i ⟨t, ht⟩, true⟩, ?_, rfl⟩
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hti⟩)
      · simp only [ht, ↓reduceDIte] at h
        exact mem_chainPrefLits_sub_gtNoMax i t h

private theorem buildNoMaxFor (n : Nat) (i : Fin n) (b₀ : DAGBuilder (e3OrdCNF n)) :
    ∃ (b_fin : DAGBuilder (e3OrdCNF n)) (idx_fin : Nat) (ext : List (DAGResStep (ordVarCount n))),
      b_fin.steps = b₀.steps ++ ext ∧
      ext.length = 2 * n + 3 ∧
      b_fin.derived[idx_fin]? = some (liftGtClause n (gtNoMaxClause n i)) := by
  have hmem_start : e3ChainStart n i ∈ e3OrdCNF n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩)
  obtain ⟨⟨b_start, idx₀⟩, hst_eq, _, hget₀⟩ :=
    b₀.push (.axiomClause (e3ChainStart n i)) (by simp [DAGResStep.isValid, hmem_start])
  have hloop : ∀ (t : Nat) (ht : t ≤ n),
      ∃ (b_t : DAGBuilder (e3OrdCNF n)) (idx_t : Nat) (ext_t : List (DAGResStep (ordVarCount n))),
        b_t.steps = b₀.steps ++ ext_t ∧
        ext_t.length = 2 * t + 1 ∧
        b_t.derived[idx_t]? =
          some (chainPrefLits n i t ++ [⟨ordVarY n i ⟨t, Nat.lt_succ_of_le ht⟩, true⟩]) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨b_start, idx₀, [.axiomClause (e3ChainStart n i)], hst_eq, rfl, hget₀⟩
    | succ t ih =>
        intro ht_le
        obtain ⟨b_t, idx_t, ext_t, hext_t, hlen_t, hget_t⟩ := ih (by omega)
        let tFin : Fin n := ⟨t, ht_le⟩
        have hmem_step : e3ChainStep n i tFin ∈ e3OrdCNF n :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map_of_mem (List.mem_finRange tFin)))⟩)
        obtain ⟨⟨b_ax, idx_ax⟩, hext_ax, _, hget_ax⟩ :=
          b_t.push (.axiomClause (e3ChainStep n i tFin)) (by simp [DAGResStep.isValid, hmem_step])
        have hget_t' := DAGBuilder.get_mono hext_ax hget_t
        let y_curr := ordVarY n i ⟨t, Nat.lt_succ_of_lt ht_le⟩
        let nextCl := chainPrefLits n i (t + 1) ++
          [⟨ordVarY n i ⟨t + 1, Nat.succ_lt_succ ht_le⟩, true⟩]
        have hres_valid : (DAGResStep.resolve y_curr idx_t idx_ax nextCl).isValid
            (e3OrdCNF n) b_ax.derived = true := by
          dsimp only [DAGResStep.isValid]
          rw [hget_t', hget_ax]
          dsimp only [DAGResStep.clause]
          refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
            ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact decide_eq_true (List.mem_append_right _ List.mem_cons_self)
          · dsimp only [e3ChainStep, tFin]
            split_ifs <;> exact decide_eq_true List.mem_cons_self
          · rw [List.all_eq_true]
            intro lt hlt
            rcases List.mem_append.mp hlt with hp | hy
            · refine (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (List.mem_append_left _ ?_)))
              have ht_lt : t < n := ht_le
              dsimp only [chainPrefLits]
              simp only [ht_lt, ↓reduceDIte]
              split_ifs
              · exact hp
              · exact List.mem_append_left _ hp
            · obtain rfl := List.mem_singleton.mp hy
              exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
          · rw [List.all_eq_true]
            intro lt hlt
            dsimp only [e3ChainStep, tFin] at hlt
            by_cases hti : (⟨t, ht_le⟩ : Fin n) = i
            · simp only [hti, ↓reduceIte] at hlt
              rcases List.mem_cons.mp hlt with rfl | h2
              · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
              · obtain rfl := List.mem_singleton.mp h2
                exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true
                  (List.mem_append_right _ List.mem_cons_self)))
            · simp only [hti, ↓reduceIte] at hlt
              rcases List.mem_cons.mp hlt with rfl | h2
              · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · refine (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (List.mem_append_left _ ?_)))
                  have ht_lt : t < n := ht_le
                  dsimp only [chainPrefLits]
                  simp only [ht_lt, ↓reduceDIte, hti, ↓reduceIte]
                  exact List.mem_append_right _ List.mem_cons_self
                · obtain rfl := List.mem_singleton.mp h3
                  exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true
                    (List.mem_append_right _ List.mem_cons_self)))
        obtain ⟨⟨b_res, idx_res⟩, hext_res, _, hget_res⟩ :=
          b_ax.push (.resolve y_curr idx_t idx_ax nextCl) hres_valid
        refine ⟨b_res, idx_res,
          ext_t ++ [.axiomClause (e3ChainStep n i tFin), .resolve y_curr idx_t idx_ax nextCl], ?_,
          by rw [List.length_append, hlen_t]; dsimp only [List.length]; omega, hget_res⟩
        rw [hext_res, hext_ax, hext_t, List.append_assoc, List.append_assoc]
        simp only [List.cons_append, List.nil_append]
  obtain ⟨b_n, idx_n, ext_n, hext_n, hlen_n, hget_n⟩ := hloop n (Nat.le_refl n)
  have hmem_end : e3ChainEnd n i ∈ e3OrdCNF n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  obtain ⟨⟨b_end, idx_end⟩, hext_end, _, hget_end⟩ :=
    b_n.push (.axiomClause (e3ChainEnd n i)) (by simp [DAGResStep.isValid, hmem_end])
  have hget_n' := DAGBuilder.get_mono hext_end hget_n
  let y_n := ordVarY n i ⟨n, Nat.lt_succ_self n⟩
  have hfin_valid : (DAGResStep.resolve y_n idx_n idx_end (liftGtClause n (gtNoMaxClause n i))).isValid
      (e3OrdCNF n) b_end.derived = true := by
    dsimp only [DAGResStep.isValid]
    rw [hget_n', hget_end]
    dsimp only [DAGResStep.clause, e3ChainEnd]
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨?_, decide_eq_true List.mem_cons_self⟩, ?_⟩, ?_⟩
    · exact decide_eq_true (List.mem_append_right _ List.mem_cons_self)
    · rw [List.all_eq_true]
      intro lt hlt
      rcases List.mem_append.mp hlt with hp | hy
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (mem_chainPrefLits_sub_gtNoMax i n hp)))
      · obtain rfl := List.mem_singleton.mp hy
        exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
    · rw [List.all_eq_true]
      intro lt hlt
      obtain rfl := List.mem_singleton.mp hlt
      exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
  obtain ⟨⟨b_fin, idx_fin⟩, hext_fin, _, hget_fin⟩ :=
    b_end.push (.resolve y_n idx_n idx_end (liftGtClause n (gtNoMaxClause n i))) hfin_valid
  refine ⟨b_fin, idx_fin,
    ext_n ++ [.axiomClause (e3ChainEnd n i),
      .resolve y_n idx_n idx_end (liftGtClause n (gtNoMaxClause n i))], ?_,
    by rw [List.length_append, hlen_n]; dsimp only [List.length], hget_fin⟩
  rw [hext_fin, hext_end, hext_n, List.append_assoc, List.append_assoc]
  simp only [List.cons_append, List.nil_append]

private theorem buildAllNoMax (n : Nat) :
    ∀ (is : List (Fin n)) (b₀ : DAGBuilder (e3OrdCNF n)),
      ∃ (b : DAGBuilder (e3OrdCNF n)) (ext : List (DAGResStep (ordVarCount n))),
        b.steps = b₀.steps ++ ext ∧
        ext.length = is.length * (2 * n + 3) ∧
        (∀ i ∈ is, ∃ idx : Nat, b.derived[idx]? = some (liftGtClause n (gtNoMaxClause n i)))
  | [], b₀ => ⟨b₀, [], by simp, by simp, fun _ h => by cases h⟩
  | i :: is, b₀ => by
      obtain ⟨b₁, idx_i, ext₁, hext₁, hlen₁, hget_i⟩ := buildNoMaxFor n i b₀
      obtain ⟨b₂, ext₂, hext₂, hlen₂, hall_is⟩ := buildAllNoMax n is b₁
      refine ⟨b₂, ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc], ?_, fun x hx => ?_⟩
      · rw [List.length_append, hlen₁, hlen₂, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · rcases List.mem_cons.mp hx with rfl | hxis
        · exact ⟨idx_i, DAGBuilder.get_mono hext₂ hget_i⟩
        · exact hall_is x hxis

/-- **Polynomial `O(n ^ 3)` DAG Resolution Refutation of `e3OrdCNF n`:**
For every `n ≥ 1`, `e3OrdCNF n` admits a `DAGResProof` of size at most `3 * n ^ 3 + 2 * n ^ 2 + 4 * n`. -/
theorem e3OrdCNF_dagRes_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ δ : DAGResProof (e3OrdCNF n), δ.size ≤ 3 * n ^ 3 + 2 * n ^ 2 + 4 * n := by
  obtain ⟨π_reg, hsz_reg⟩ := gtCNF_regularRes_poly_refutation n hn
  let δ₀ := regularRes_to_dagRes π_reg
  have hδ₀_sz : δ₀.size ≤ 3 * n ^ 3 + n := by rwa [regularRes_to_dagRes_size]
  let b_init : DAGBuilder (e3OrdCNF n) := ⟨[], rfl⟩
  obtain ⟨b₁, ext₁, hext₁, hlen₁, hnoMax⟩ := buildAllNoMax n (List.finRange n) b_init
  rw [List.length_finRange] at hlen₁
  have hb₁_len : b₁.steps.length = n * (2 * n + 3) := by
    dsimp only [b_init] at hext₁
    rw [hext₁, List.nil_append, hlen₁]
  have hsim : ∀ (ss : List (DAGResStep (n * n))) (prev₀ : List (Clause (n * n)))
      (b_cur : DAGBuilder (e3OrdCNF n)),
      dagStepsValid (gtCNF n) prev₀ ss = true →
      b_cur.derived = b₁.derived ++ prev₀.map (liftGtClause n) →
      (∃ ext₀, b_cur.steps = b₁.steps ++ ext₀) →
      ∃ (b_out : DAGBuilder (e3OrdCNF n)) (ext : List (DAGResStep (ordVarCount n))),
        b_out.steps = b_cur.steps ++ ext ∧
        ext.map DAGResStep.clause = ss.map (fun s => liftGtClause n s.clause) := by
    intro ss
    induction ss with
    | nil =>
        intro _ b_cur _ _ _
        exact ⟨b_cur, [], by simp, rfl⟩
    | cons s ss' ih =>
        intro prev₀ b_cur hv hder ⟨ext₀, hext₀⟩
        dsimp only [dagStepsValid] at hv
        obtain ⟨hsv, hss'⟩ := (Bool.and_eq_true _ _).mp hv
        have hstep : ∃ (b_nx : DAGBuilder (e3OrdCNF n)) (st : DAGResStep (ordVarCount n)),
            b_nx.steps = b_cur.steps ++ [st] ∧ st.clause = liftGtClause n s.clause := by
          cases s with
          | axiomClause c =>
              dsimp only [DAGResStep.isValid] at hsv
              have hc : c ∈ gtCNF n := of_decide_eq_true hsv
              dsimp only [gtCNF] at hc
              rcases List.mem_append.mp hc with h12 | h3
              · have hmem_e3 : liftGtClause n c ∈ e3OrdCNF n := by
                  rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h1
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
                    exact List.mem_append_left _ (List.mem_append_left _
                      (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩))
                  · obtain ⟨i, hi, hm1⟩ := List.mem_flatMap.mp h2
                    obtain ⟨j, hj, hm2⟩ := List.mem_flatMap.mp hm1
                    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm2
                    exact List.mem_append_left _ (List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr
                        ⟨j, hj, List.mem_map.mpr ⟨m, hm, rfl⟩⟩⟩))
                obtain ⟨⟨b_nx, _⟩, heq, _, _⟩ := b_cur.push (.axiomClause (liftGtClause n c))
                  (by simp [DAGResStep.isValid, hmem_e3])
                exact ⟨b_nx, _, heq, rfl⟩
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3
                obtain ⟨idx_i, hget_i⟩ := hnoMax i (List.mem_finRange i)
                have hget_cur := DAGBuilder.get_mono hext₀ hget_i
                have hw_valid : (DAGResStep.weaken idx_i (liftGtClause n (gtNoMaxClause n i))).isValid
                    (e3OrdCNF n) b_cur.derived = true := by
                  dsimp only [DAGResStep.isValid]
                  rw [hget_cur, List.all_eq_true]
                  exact fun lt hlt => decide_eq_true hlt
                obtain ⟨⟨b_nx, _⟩, heq, _, _⟩ :=
                  b_cur.push (.weaken idx_i (liftGtClause n (gtNoMaxClause n i))) hw_valid
                exact ⟨b_nx, _, heq, rfl⟩
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hsv
              cases hget : prev₀[idx]? with
              | none => rw [hget] at hsv; cases hsv
              | some c₀ =>
                  rw [hget] at hsv
                  obtain ⟨hlt_idx, _⟩ := List.getElem?_eq_some_iff.mp hget
                  have hget_cur : b_cur.derived[b₁.derived.length + idx]? =
                      some (liftGtClause n c₀) := by
                    rw [hder, List.getElem?_append_right (Nat.le_add_right _ _),
                      Nat.add_sub_cancel_left, List.getElem?_map, hget, Option.map_some]
                  have hw_valid : (DAGResStep.weaken (b₁.derived.length + idx) (liftGtClause n c)).isValid
                      (e3OrdCNF n) b_cur.derived = true := by
                    dsimp only [DAGResStep.isValid]
                    rw [hget_cur, List.all_eq_true]
                    intro lt' hlt'
                    obtain ⟨lt, hlt_c₀, rfl⟩ := List.mem_map.mp hlt'
                    have hlt_c : lt ∈ c := of_decide_eq_true (List.all_eq_true.mp hsv lt hlt_c₀)
                    exact decide_eq_true (List.mem_map_of_mem hlt_c)
                  obtain ⟨⟨b_nx, _⟩, heq, _, _⟩ :=
                    b_cur.push (.weaken (b₁.derived.length + idx) (liftGtClause n c)) hw_valid
                  exact ⟨b_nx, _, heq, rfl⟩
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hsv
              cases hL : prev₀[iL]? with
              | none => rw [hL] at hsv; cases hsv
              | some cL =>
                  cases hR : prev₀[iR]? with
                  | none => rw [hL, hR] at hsv; cases hsv
                  | some cR =>
                      rw [hL, hR] at hsv
                      simp only [Bool.and_eq_true] at hsv
                      obtain ⟨⟨⟨hvL_d, hvR_d⟩, hallL⟩, hallR⟩ := hsv
                      have hvL := of_decide_eq_true hvL_d
                      have hvR := of_decide_eq_true hvR_d
                      have hgetL : b_cur.derived[b₁.derived.length + iL]? =
                          some (liftGtClause n cL) := by
                        rw [hder, List.getElem?_append_right (Nat.le_add_right _ _),
                          Nat.add_sub_cancel_left, List.getElem?_map, hL, Option.map_some]
                      have hgetR : b_cur.derived[b₁.derived.length + iR]? =
                          some (liftGtClause n cR) := by
                        rw [hder, List.getElem?_append_right (Nat.le_add_right _ _),
                          Nat.add_sub_cancel_left, List.getElem?_map, hR, Option.map_some]
                      have hr_valid : (DAGResStep.resolve (liftGtVar n v)
                          (b₁.derived.length + iL) (b₁.derived.length + iR)
                          (liftGtClause n c)).isValid (e3OrdCNF n) b_cur.derived = true := by
                        dsimp only [DAGResStep.isValid]
                        rw [hgetL, hgetR]
                        refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
                          ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
                        · exact decide_eq_true (List.mem_map.mpr ⟨⟨v, true⟩, hvL, rfl⟩)
                        · exact decide_eq_true (List.mem_map.mpr ⟨⟨v, false⟩, hvR, rfl⟩)
                        · rw [List.all_eq_true]
                          intro lt' hlt'
                          obtain ⟨lt, hlt_cL, rfl⟩ := List.mem_map.mp hlt'
                          rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hallL lt hlt_cL) with hpiv | hin
                          · obtain rfl := of_decide_eq_true hpiv
                            exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
                          · exact (Bool.or_eq_true _ _).mpr (Or.inr
                              (decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hin))))
                        · rw [List.all_eq_true]
                          intro lt' hlt'
                          obtain ⟨lt, hlt_cR, rfl⟩ := List.mem_map.mp hlt'
                          rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hallR lt hlt_cR) with hpiv | hin
                          · obtain rfl := of_decide_eq_true hpiv
                            exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
                          · exact (Bool.or_eq_true _ _).mpr (Or.inr
                              (decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hin))))
                      obtain ⟨⟨b_nx, _⟩, heq, _, _⟩ :=
                        b_cur.push (.resolve (liftGtVar n v)
                          (b₁.derived.length + iL) (b₁.derived.length + iR)
                          (liftGtClause n c)) hr_valid
                      exact ⟨b_nx, _, heq, rfl⟩
        obtain ⟨b_nx, st, hnx_steps, hst_cl⟩ := hstep
        have hnx_der : b_nx.derived = b₁.derived ++ (prev₀ ++ [s.clause]).map (liftGtClause n) := by
          have hcur : b_nx.derived = b_cur.derived ++ [liftGtClause n s.clause] := by
            dsimp only [DAGBuilder.derived]
            rw [hnx_steps, List.map_append, List.map_singleton, hst_cl]
          rw [hcur, hder, List.map_append, List.map_singleton, List.append_assoc]
        obtain ⟨b_out, ext', hout_steps, hext'_cl⟩ :=
          ih (prev₀ ++ [s.clause]) b_nx hss' hnx_der
            ⟨ext₀ ++ [st], by rw [hnx_steps, hext₀, List.append_assoc]⟩
        refine ⟨b_out, st :: ext', ?_, ?_⟩
        · rw [hout_steps, hnx_steps, List.append_assoc]; rfl
        · simp only [List.map_cons, hst_cl, hext'_cl]
  obtain ⟨b_out, ext_f, hout_steps, hext_cl⟩ :=
    hsim δ₀.steps [] b₁ δ₀.valid (by simp) ⟨[], by simp⟩
  have hext_len : ext_f.length = δ₀.steps.length := by
    have h := congrArg List.length hext_cl
    simpa [List.length_map] using h
  have hext_ne : ext_f ≠ [] := by
    intro hemp
    rw [hemp] at hext_len
    exact δ₀.nonempty (List.eq_nil_of_length_eq_zero hext_len.symm)
  have hout_ne : b_out.steps ≠ [] := by
    rw [hout_steps]
    exact List.append_ne_nil_of_right_ne_nil _ hext_ne
  have hgl_map : ∀ {α β : Type} (f : α → β) (xs : List α) (h1 : xs ≠ []) (h2 : xs.map f ≠ []),
      (xs.map f).getLast h2 = f (xs.getLast h1) := by
    intro α β f xs
    induction xs with
    | nil => intro h1; exact False.elim (h1 rfl)
    | cons x xs ih =>
        intro _ _
        cases xs with
        | nil => rfl
        | cons y ys => exact ih (List.cons_ne_nil y ys) (List.cons_ne_nil _ _)
  have hlast_nil : (b_out.steps.getLast hout_ne).clause = [] := by
    have hgl_app : b_out.steps.getLast hout_ne = ext_f.getLast hext_ne := by
      simp [hout_steps, List.getLast_append_of_ne_nil _ hext_ne]
    have hm_ne : ext_f.map DAGResStep.clause ≠ [] := by
      intro h; simp at h; exact hext_ne h
    have hm2_ne : (δ₀.steps.map fun s => liftGtClause n s.clause) ≠ [] := by
      intro h; simp at h; exact δ₀.nonempty h
    rw [hgl_app, ← hgl_map DAGResStep.clause ext_f hext_ne hm_ne]
    have hcongr : (ext_f.map DAGResStep.clause).getLast hm_ne =
        (δ₀.steps.map fun s => liftGtClause n s.clause).getLast hm2_ne := by
      congr 1
    rw [hcongr, hgl_map _ δ₀.steps δ₀.nonempty hm2_ne, δ₀.last_nil]
    rfl
  let δ : DAGResProof (e3OrdCNF n) :=
    { steps := b_out.steps
      valid := b_out.valid
      nonempty := hout_ne
      last_nil := hlast_nil }
  refine ⟨δ, ?_⟩
  dsimp only [DAGResProof.size, δ]
  rw [hout_steps, List.length_append, hb₁_len, hext_len]
  have hexp : n * (2 * n + 3) = 2 * n ^ 2 + 3 * n := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc, ← Nat.pow_two, Nat.mul_comm n 3]
  have hsz_steps : δ₀.steps.length ≤ 3 * n ^ 3 + n := hδ₀_sz
  calc n * (2 * n + 3) + δ₀.steps.length
      = (2 * n ^ 2 + 3 * n) + δ₀.steps.length := by rw [hexp]
    _ ≤ (2 * n ^ 2 + 3 * n) + (3 * n ^ 3 + n) := Nat.add_le_add_left hsz_steps _
    _ ≤ 3 * n ^ 3 + 2 * n ^ 2 + 4 * n := by omega

/-! ### Part 2B: Linear `n / 6` DAG Resolution Width Lower Bound on `e3OrdCNF n` -/

/-- Partial-theory satisfaction predicate `satOrdSub n U α`: assignment `α` satisfies all
asymmetry and transitivity clauses on `Fin n` plus all one-way chain clauses for elements in `U`. -/
def satOrdSub (n : Nat) (U : List (Fin n)) (α : Assignment (ordVarCount n)) : Prop :=
  (∀ i j : Fin n, i ≠ j → (e3AsymClause n i j).eval α = true) ∧
  (∀ i j m : Fin n, i ≠ j → m ≠ i → m ≠ j → (e3TransClause n i j m).eval α = true) ∧
  (∀ i ∈ U, (e3ChainStart n i).eval α = true ∧
            (e3ChainEnd n i).eval α = true ∧
            (∀ t : Fin n, (e3ChainStep n i t).eval α = true))

/-- Semantic witness predicate: `U` is a duplicate-free subset of `Fin n` such that
`satOrdSub n U` semantically entails clause `C`. -/
def SemWitness (n : Nat) (U : List (Fin n)) (C : Clause (ordVarCount n)) : Prop :=
  U.Nodup ∧ ∀ α : Assignment (ordVarCount n), satOrdSub n U α → C.eval α = true

private theorem satOrdSub_anti {n : Nat} {U₁ U₂ : List (Fin n)} (hsub : ∀ x ∈ U₁, x ∈ U₂)
    {α : Assignment (ordVarCount n)} (h : satOrdSub n U₂ α) : satOrdSub n U₁ α :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (hsub i hi)⟩

private theorem semWitness_axiom {n : Nat} {c : Clause (ordVarCount n)} (hc : c ∈ e3OrdCNF n) :
    ∃ U : List (Fin n), U.length ≤ 1 ∧ SemWitness n U c := by
  dsimp only [e3OrdCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hm
      have hne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hjf).2
      exact ⟨[], Nat.zero_le 1, List.nodup_nil, fun α hα => hα.1 i j hne.symm⟩
    · obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp h2
      obtain ⟨j, hjf, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨m, hmf, rfl⟩ := List.mem_map.mp hm2
      have hji : j ≠ i := of_decide_eq_true (List.mem_filter.mp hjf).2
      obtain ⟨hmi, hmj⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmf).2
      exact ⟨[], Nat.zero_le 1, List.nodup_nil,
        fun α hα => hα.2.1 i j m hji.symm (of_decide_eq_true hmi) (of_decide_eq_true hmj)⟩
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp h3
    refine ⟨[i], Nat.le_refl 1, List.nodup_singleton i, fun α hα => ?_⟩
    obtain ⟨hstart, hend, hstep⟩ := hα.2.2 i List.mem_cons_self
    dsimp only [e3ChainClausesFor] at hci
    rcases List.mem_cons.mp hci with rfl | hci'
    · exact hstart
    · rcases List.mem_cons.mp hci' with rfl | hst
      · exact hend
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hst
        exact hstep t

private def topAssign (n : Nat) (b : Fin n) : Assignment (ordVarCount n) :=
  fun v =>
    if hv : v.val < n * n then
      let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
      let i : Fin n := ⟨v.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hv⟩
      let j : Fin n := ⟨v.val % n, Nat.mod_lt v.val hn⟩
      let rki := if i = b then n else i.val
      let rkj := if j = b then n else j.val
      decide (rki < rkj)
    else
      let rem := v.val - n * n
      let t_val := rem % (n + 1)
      decide (t_val ≤ b.val)

private theorem topAssign_varX {n : Nat} (b i j : Fin n) :
    topAssign n b (ordVarX n i j) =
      decide ((if i = b then n else i.val) < (if j = b then n else j.val)) := by
  dsimp only [topAssign]
  have hv : (ordVarX n i j).val < n * n := by
    dsimp only [ordVarX]
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hv, ↓reduceDIte]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hdiv : (ordVarX n i j).val / n = i.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (ordVarX n i j).val % n = j.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [Fin.ext_iff, hdiv, hmod]

private theorem topAssign_varY {n : Nat} (b i : Fin n) (t : Fin (n + 1)) :
    topAssign n b (ordVarY n i t) = decide (t.val ≤ b.val) := by
  dsimp only [topAssign]
  have hnv : ¬ ((ordVarY n i t).val < n * n) := by dsimp only [ordVarY]; omega
  simp only [hnv, ↓reduceDIte]
  have hrem : (ordVarY n i t).val - n * n = i.val * (n + 1) + t.val := by
    dsimp only [ordVarY]; omega
  rw [hrem, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

private theorem not_semWitness_nil_of_lt {n : Nat} {U : List (Fin n)} (hlt : U.length < n) :
    ¬ SemWitness n U [] := by
  rintro ⟨_, hsem⟩
  have hex_b : ∃ b : Fin n, b ∉ U := by
    by_contra hall
    have hsub : ∀ x ∈ List.finRange n, x ∈ U := fun x _ => by
      by_cases hx : x ∈ U
      · exact hx
      · exact False.elim (hall ⟨x, hx⟩)
    have hle := nodup_length_le_of_subset (List.finRange n) U (List.nodup_finRange n) hsub
    rw [List.length_finRange] at hle
    omega
  obtain ⟨b, hb_nin⟩ := hex_b
  let α := topAssign n b
  have hsat : satOrdSub n U α := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      apply (Clause.eval_eq_true_iff _ α).mpr
      dsimp only [e3AsymClause, α]
      let rki := if i = b then n else i.val
      let rkj := if j = b then n else j.val
      by_cases hlt_rk : rki < rkj
      · refine ⟨⟨ordVarX n j i, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]; rw [topAssign_varX]
        change (decide (rkj < rki) == false) = true
        simp [show ¬ (rkj < rki) by omega]
      · refine ⟨⟨ordVarX n i j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]; rw [topAssign_varX]
        change (decide (rki < rkj) == false) = true
        simp [hlt_rk]
    · intro i j m _ _ _
      apply (Clause.eval_eq_true_iff _ α).mpr
      dsimp only [e3TransClause, α]
      let rki := if i = b then n else i.val
      let rkj := if j = b then n else j.val
      let rkm := if m = b then n else m.val
      by_cases h1 : rki < rkj
      · by_cases h2 : rkj < rkm
        · refine ⟨⟨ordVarX n i m, true⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          dsimp only [Lit.eval]; rw [topAssign_varX]
          change (decide (rki < rkm) == true) = true
          simp [show rki < rkm by omega]
        · refine ⟨⟨ordVarX n j m, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval]; rw [topAssign_varX]
          change (decide (rkj < rkm) == false) = true
          simp [h2]
      · refine ⟨⟨ordVarX n i j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]; rw [topAssign_varX]
        change (decide (rki < rkj) == false) = true
        simp [h1]
    · intro i hiU
      have hib : i ≠ b := fun heq => hb_nin (heq ▸ hiU)
      refine ⟨?_, ?_, fun t => ?_⟩
      · apply (Clause.eval_eq_true_iff _ α).mpr
        refine ⟨_, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, α]; rw [topAssign_varY]; simp
      · apply (Clause.eval_eq_true_iff _ α).mpr
        refine ⟨_, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, α]; rw [topAssign_varY]
        simp [show ¬ (n ≤ b.val) by omega]
      · apply (Clause.eval_eq_true_iff _ α).mpr
        dsimp only [e3ChainStep, α]
        by_cases htb : t.val < b.val
        · split_ifs
          · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            dsimp only [Lit.eval]; rw [topAssign_varY]; simp [show t.val + 1 ≤ b.val by omega]
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            dsimp only [Lit.eval]; rw [topAssign_varY]; simp [show t.val + 1 ≤ b.val by omega]
        · by_cases hgt_tb : b.val < t.val
          · split_ifs <;>
            · refine ⟨_, List.mem_cons_self, ?_⟩
              dsimp only [Lit.eval]; rw [topAssign_varY]; simp [show ¬ (t.val ≤ b.val) by omega]
          · have hteq : t = b := Fin.ext (by omega)
            subst hteq
            rw [ite_eq_right_iff.mpr fun h => absurd h hib.symm]
            refine ⟨⟨ordVarX n i t, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            dsimp only [Lit.eval]; rw [topAssign_varX]
            simp [hib, t.isLt]
  have hnil := hsem α hsat
  cases hnil

/-- Element support of a clause `C` in `e3OrdCNF n` (`≤ 2 * clauseWidth C` elements). -/
def elemSupp {n : Nat} (C : Clause (ordVarCount n)) : List (Fin n) :=
  (dedupLits C).flatMap fun l =>
    if hv : l.var.val < n * n then
      let hn : 0 < n := Nat.pos_of_ne_zero (by intro hz; subst hz; omega)
      [⟨l.var.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hv⟩,
       ⟨l.var.val % n, Nat.mod_lt l.var.val hn⟩]
    else
      let rem := l.var.val - n * n
      have hrem : rem < n * (n + 1) := by have := l.var.isLt; dsimp only [ordVarCount] at this; omega
      [⟨rem / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hrem⟩]

private theorem elemSupp_length_le {n : Nat} (C : Clause (ordVarCount n)) :
    (elemSupp C).length ≤ 2 * clauseWidth C := by
  dsimp only [elemSupp, clauseWidth]
  rw [Nat.mul_comm 2 _]
  refine flatMap_length_le_const 2 (dedupLits C) _ fun l _ => ?_
  split_ifs <;> simp

private theorem mem_elemSupp_varX {n : Nat} {C : Clause (ordVarCount n)} {i j : Fin n} {sgn : Bool}
    (hmem : ⟨ordVarX n i j, sgn⟩ ∈ C) : i ∈ elemSupp C ∧ j ∈ elemSupp C := by
  have hd : (⟨ordVarX n i j, sgn⟩ : Lit (ordVarCount n)) ∈ dedupLits C := mem_dedupLits.mpr hmem
  have hv : (ordVarX n i j).val < n * n := by
    dsimp only [ordVarX]
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hdiv : (ordVarX n i j).val / n = i.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (ordVarX n i j).val % n = j.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  constructor
  · dsimp only [elemSupp]
    refine List.mem_flatMap.mpr ⟨⟨ordVarX n i j, sgn⟩, hd, ?_⟩
    simp only [hv, ↓reduceDIte]
    exact List.mem_cons.mpr (Or.inl (Fin.ext hdiv.symm))
  · dsimp only [elemSupp]
    refine List.mem_flatMap.mpr ⟨⟨ordVarX n i j, sgn⟩, hd, ?_⟩
    simp only [hv, ↓reduceDIte]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext hmod.symm))

private theorem mem_elemSupp_varY {n : Nat} {C : Clause (ordVarCount n)} {i : Fin n}
    {t : Fin (n + 1)} {sgn : Bool} (hmem : ⟨ordVarY n i t, sgn⟩ ∈ C) : i ∈ elemSupp C := by
  have hd : (⟨ordVarY n i t, sgn⟩ : Lit (ordVarCount n)) ∈ dedupLits C := mem_dedupLits.mpr hmem
  have hnv : ¬ ((ordVarY n i t).val < n * n) := by dsimp only [ordVarY]; omega
  dsimp only [elemSupp]
  refine List.mem_flatMap.mpr ⟨⟨ordVarY n i t, sgn⟩, hd, ?_⟩
  simp only [hnv, ↓reduceDIte]
  have hdiv : ((ordVarY n i t).val - n * n) / (n + 1) = i.val := by
    dsimp only [ordVarY]
    have hsub : n * n + (i.val * (n + 1) + t.val) - n * n = (n + 1) * i.val + t.val := by
      rw [Nat.mul_comm i.val (n + 1)]; omega
    rw [hsub, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  exact List.mem_singleton.mpr (Fin.ext hdiv.symm)

private def patchOrdAssign (n : Nat) (a b : Fin n)
    (α : Assignment (ordVarCount n)) : Assignment (ordVarCount n) :=
  fun v =>
    if hv : v.val < n * n then
      let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      let i : Fin n := ⟨v.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hv⟩
      let j : Fin n := ⟨v.val % n, Nat.mod_lt v.val hn⟩
      if i = b then false
      else if j = b then true
      else α v
    else
      let rem := v.val - n * n
      have hrem : rem < n * (n + 1) := by have := v.isLt; dsimp only [ordVarCount] at this; omega
      let i : Fin n := ⟨rem / (n + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hrem⟩
      let t_val := rem % (n + 1)
      if i = a then decide (t_val ≤ b.val)
      else α v

private theorem patchOrdAssign_varX {n : Nat} (a b i j : Fin n) (α : Assignment (ordVarCount n)) :
    patchOrdAssign n a b α (ordVarX n i j) =
      (if i = b then false else if j = b then true else α (ordVarX n i j)) := by
  dsimp only [patchOrdAssign]
  have hv : (ordVarX n i j).val < n * n := by
    dsimp only [ordVarX]
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hv, ↓reduceDIte]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hdiv : (ordVarX n i j).val / n = i.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (ordVarX n i j).val % n = j.val := by
    dsimp only [ordVarX]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [Fin.ext_iff, hdiv, hmod]

private theorem patchOrdAssign_varY {n : Nat} (a b i : Fin n) (t : Fin (n + 1))
    (α : Assignment (ordVarCount n)) :
    patchOrdAssign n a b α (ordVarY n i t) =
      (if i = a then decide (t.val ≤ b.val) else α (ordVarY n i t)) := by
  dsimp only [patchOrdAssign]
  have hnv : ¬ ((ordVarY n i t).val < n * n) := by dsimp only [ordVarY]; omega
  simp only [hnv, ↓reduceDIte]
  have hdiv : ((ordVarY n i t).val - n * n) / (n + 1) = i.val := by
    dsimp only [ordVarY]
    have hsub : n * n + (i.val * (n + 1) + t.val) - n * n = (n + 1) * i.val + t.val := by
      rw [Nat.mul_comm i.val (n + 1)]; omega
    rw [hsub, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  have ht_eq : ((ordVarY n i t).val - n * n) % (n + 1) = t.val := by
    dsimp only [ordVarY]
    have hsub : n * n + (i.val * (n + 1) + t.val) - n * n = (n + 1) * i.val + t.val := by
      rw [Nat.mul_comm i.val (n + 1)]; omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  simp only [Fin.ext_iff, hdiv, ht_eq]

private theorem exists_minimal_semWitness {n : Nat} {C : Clause (ordVarCount n)} :
    ∀ (m : Nat) {U₀ : List (Fin n)}, U₀.length ≤ m → SemWitness n U₀ C →
      ∃ U : List (Fin n), U.length ≤ U₀.length ∧ SemWitness n U C ∧
        (∀ U' : List (Fin n), U'.length < U.length → ¬ SemWitness n U' C)
  | 0, U₀, hm0, hsem =>
      ⟨U₀, Nat.le_refl _, hsem, fun _ hlt => by omega⟩
  | m + 1, U₀, hm, hsem => by
      by_cases hex : ∃ U' : List (Fin n), U'.length < U₀.length ∧ SemWitness n U' C
      · obtain ⟨U₁, hlt₁, hsem₁⟩ := hex
        obtain ⟨U, hle, hsemU, hmin⟩ :=
          exists_minimal_semWitness m (show U₁.length ≤ m by omega) hsem₁
        exact ⟨U, Nat.le_trans hle (Nat.le_of_lt hlt₁), hsemU, hmin⟩
      · exact ⟨U₀, Nat.le_refl _, hsem, fun U' hlt h' => hex ⟨U', hlt, h'⟩⟩

private theorem filter_len_lt_local {α : Type} (p : α → Bool) {xs : List α} {x₀ : α}
    (hm : x₀ ∈ xs) (hp : p x₀ = false) : (xs.filter p).length + 1 ≤ xs.length := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
      rcases List.mem_cons.mp hm with rfl | hxs
      · rw [List.filter_cons, hp]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.add_le_add_right (List.length_filter_le p xs) 1
      · have ih' : (xs.filter p).length + 1 ≤ xs.length := ih hxs
        rw [List.filter_cons, List.length_cons]
        cases hpx : p x with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_succ_of_le ih'
        | true => simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih'

private theorem width_ge_of_medium_witness {n : Nat} (hn6 : 6 ≤ n)
    {C : Clause (ordVarCount n)} {U₀ : List (Fin n)}
    (hsem₀ : SemWitness n U₀ C)
    (hub₀ : U₀.length ≤ 2 * (n / 3) - 2)
    (hnolow : ∀ U' : List (Fin n), U'.length < n / 3 → ¬ SemWitness n U' C) :
    n / 6 ≤ clauseWidth C := by
  by_contra hlt_w
  obtain ⟨U, hU_le, hU_sem, hU_min⟩ := exists_minimal_semWitness U₀.length (Nat.le_refl _) hsem₀
  have hU_ge : n / 3 ≤ U.length := by
    by_contra hlt3
    exact hnolow U (Nat.lt_of_not_ge hlt3) hU_sem
  have hU_ub : U.length ≤ 2 * (n / 3) - 2 := Nat.le_trans hU_le hub₀
  have hsupp_len : (elemSupp C).length < n / 3 := by
    have h1 := elemSupp_length_le C
    omega
  have hex_a : ∃ a ∈ U, a ∉ elemSupp C := by
    by_contra hall_a
    have hsub : ∀ x ∈ U, x ∈ elemSupp C := fun x hx => by
      by_cases hxe : x ∈ elemSupp C
      · exact hxe
      · exact False.elim (hall_a ⟨x, hx, hxe⟩)
    have hle := nodup_length_le_of_subset U (elemSupp C) hU_sem.1 hsub
    omega
  obtain ⟨a, ha_U, ha_nsupp⟩ := hex_a
  let U_comp := (List.finRange n).filter (fun x => decide (x ∉ U))
  have hcomp_nd : U_comp.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hcomp_len : n ≤ U.length + U_comp.length := by
    have hsub : ∀ x ∈ List.finRange n, x ∈ U ++ U_comp := fun x hx => by
      by_cases hxU : x ∈ U
      · exact List.mem_append_left _ hxU
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true hxU⟩)
    have hle := nodup_length_le_of_subset (List.finRange n) (U ++ U_comp)
      (List.nodup_finRange n) hsub
    rwa [List.length_finRange, List.length_append] at hle
  have hex_b : ∃ b ∈ U_comp, b ∉ elemSupp C := by
    by_contra hall_b
    have hsub : ∀ x ∈ U_comp, x ∈ elemSupp C := fun x hx => by
      by_cases hxe : x ∈ elemSupp C
      · exact hxe
      · exact False.elim (hall_b ⟨x, hx, hxe⟩)
    have hle := nodup_length_le_of_subset U_comp (elemSupp C) hcomp_nd hsub
    omega
  obtain ⟨b, hb_comp, hb_nsupp⟩ := hex_b
  have hb_nin_U : b ∉ U := of_decide_eq_true (List.mem_filter.mp hb_comp).2
  have hab_ne : a ≠ b := fun heq => hb_nin_U (heq ▸ ha_U)
  let U' := U.filter (fun x => decide (x ≠ a))
  have hU'_nd : U'.Nodup := List.Nodup.filter _ hU_sem.1
  have hU'_lt : U'.length < U.length := by
    have h1 := filter_len_lt_local (fun x => decide (x ≠ a)) ha_U (by simp)
    dsimp only [U']
    omega
  have hnot_U' : ¬ SemWitness n U' C := hU_min U' hU'_lt
  have hex_α : ∃ α : Assignment (ordVarCount n), satOrdSub n U' α ∧ C.eval α = false := by
    by_contra hall
    apply hnot_U'
    refine ⟨hU'_nd, fun α hsat => ?_⟩
    cases hce : C.eval α with
    | true => rfl
    | false => exact False.elim (hall ⟨α, hsat, hce⟩)
  obtain ⟨α, hsat_α, hfal_α⟩ := hex_α
  let α' := patchOrdAssign n a b α
  have hC_eq : C.eval α' = C.eval α := by
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    have hvar_eq : ∀ l ∈ C, α' l.var = α l.var := by
      intro l hl
      by_cases hv : l.var.val < n * n
      · have hn : 0 < n := by omega
        let i : Fin n := ⟨l.var.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hv⟩
        let j : Fin n := ⟨l.var.val % n, Nat.mod_lt l.var.val hn⟩
        have hl_eq : l = ⟨ordVarX n i j, l.sign⟩ := by
          rcases l with ⟨v, sgn⟩
          congr 1; apply Fin.ext; dsimp only [ordVarX, i, j]
          rw [Nat.mul_comm]; exact (Nat.div_add_mod v.val n).symm
        rw [hl_eq] at hl
        obtain ⟨hi_s, hj_s⟩ := mem_elemSupp_varX hl
        have hib : i ≠ b := fun heq => hb_nsupp (heq ▸ hi_s)
        have hjb : j ≠ b := fun heq => hb_nsupp (heq ▸ hj_s)
        have hv_eq : l.var = ordVarX n i j := congrArg Lit.var hl_eq
        rw [hv_eq]
        dsimp only [α']
        rw [patchOrdAssign_varX]
        simp [hib, hjb]
      · have hrem : l.var.val - n * n < n * (n + 1) := by
          have := l.var.isLt; dsimp only [ordVarCount] at this; omega
        let i : Fin n := ⟨(l.var.val - n * n) / (n + 1),
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hrem⟩
        let t : Fin (n + 1) := ⟨(l.var.val - n * n) % (n + 1),
          Nat.mod_lt (l.var.val - n * n) (Nat.succ_pos n)⟩
        have hl_eq : l = ⟨ordVarY n i t, l.sign⟩ := by
          rcases l with ⟨v, sgn⟩
          congr 1; apply Fin.ext; dsimp only [ordVarY, i, t] at hv ⊢
          have hdiv := Nat.div_add_mod (v.val - n * n) (n + 1)
          rw [Nat.mul_comm] at hdiv
          omega
        rw [hl_eq] at hl
        have hi_s := mem_elemSupp_varY hl
        have hia : i ≠ a := fun heq => ha_nsupp (heq ▸ hi_s)
        have hv_eq : l.var = ordVarY n i t := congrArg Lit.var hl_eq
        rw [hv_eq]
        dsimp only [α']
        rw [patchOrdAssign_varY]
        simp [hia]
    exact ⟨fun ⟨l, hl, hev⟩ => ⟨l, hl, by dsimp only [Lit.eval] at hev ⊢; rwa [← hvar_eq l hl]⟩,
           fun ⟨l, hl, hev⟩ => ⟨l, hl, by dsimp only [Lit.eval] at hev ⊢; rwa [hvar_eq l hl]⟩⟩
  have hsat_α' : satOrdSub n U α' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases hib : i = b
      · subst hib
        apply (Clause.eval_eq_true_iff _ α').mpr
        refine ⟨⟨ordVarX n i j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, α']; rw [patchOrdAssign_varX]; simp
      · by_cases hjb : j = b
        · subst hjb
          apply (Clause.eval_eq_true_iff _ α').mpr
          refine ⟨⟨ordVarX n j i, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α']; rw [patchOrdAssign_varX]; simp
        · have h := hsat_α.1 i j hij
          obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp h
          refine (Clause.eval_eq_true_iff _ α').mpr ⟨l, hl, ?_⟩
          rcases List.mem_cons.mp hl with rfl | h2
          · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hib, hjb, hev]
          · obtain rfl := List.mem_singleton.mp h2
            dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hib, hjb, hev]
    · intro i j m hij hmi hmj
      by_cases hib : i = b
      · subst hib
        apply (Clause.eval_eq_true_iff _ α').mpr
        refine ⟨⟨ordVarX n i j, false⟩, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval, α']; rw [patchOrdAssign_varX]; simp
      · by_cases hjb : j = b
        · subst hjb
          apply (Clause.eval_eq_true_iff _ α').mpr
          refine ⟨⟨ordVarX n j m, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α']; rw [patchOrdAssign_varX]; simp
        · by_cases hmb : m = b
          · subst hmb
            apply (Clause.eval_eq_true_iff _ α').mpr
            refine ⟨⟨ordVarX n i m, true⟩,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            dsimp only [Lit.eval, α']; rw [patchOrdAssign_varX]; simp [hib]
          · have h := hsat_α.2.1 i j m hij hmi hmj
            obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp h
            refine (Clause.eval_eq_true_iff _ α').mpr ⟨l, hl, ?_⟩
            rcases List.mem_cons.mp hl with rfl | h2
            · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hib, hjb, hev]
            · rcases List.mem_cons.mp h2 with rfl | h3
              · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hjb, hmb, hev]
              · obtain rfl := List.mem_singleton.mp h3
                dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hib, hmb, hev]
    · intro i hiU
      by_cases hia : i = a
      · subst hia
        refine ⟨?_, ?_, fun t => ?_⟩
        · apply (Clause.eval_eq_true_iff _ α').mpr
          refine ⟨_, List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α']; rw [patchOrdAssign_varY]; simp
        · apply (Clause.eval_eq_true_iff _ α').mpr
          refine ⟨_, List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α']; rw [patchOrdAssign_varY]
          simp [show ¬ (n ≤ b.val) by omega]
        · apply (Clause.eval_eq_true_iff _ α').mpr
          dsimp only [e3ChainStep, α']
          by_cases htb : t.val < b.val
          · split_ifs
            · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              dsimp only [Lit.eval]; rw [patchOrdAssign_varY]
              simp [show t.val + 1 ≤ b.val by omega]
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
              dsimp only [Lit.eval]; rw [patchOrdAssign_varY]
              simp [show t.val + 1 ≤ b.val by omega]
          · by_cases hgt_tb : b.val < t.val
            · split_ifs <;>
              · refine ⟨_, List.mem_cons_self, ?_⟩
                dsimp only [Lit.eval]; rw [patchOrdAssign_varY]
                simp [show ¬ (t.val ≤ b.val) by omega]
            · have hteq : t = b := Fin.ext (by omega)
              subst hteq
              rw [ite_eq_right_iff.mpr fun h => absurd h hab_ne.symm]
              refine ⟨⟨ordVarX n i t, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              dsimp only [Lit.eval]; rw [patchOrdAssign_varX]
              simp [hab_ne]
      · have hiU' : i ∈ U' := List.mem_filter.mpr ⟨hiU, decide_eq_true hia⟩
        have hib : i ≠ b := fun heq => hb_nin_U (heq ▸ hiU)
        obtain ⟨hstart, hend, hstep⟩ := hsat_α.2.2 i hiU'
        refine ⟨?_, ?_, fun t => ?_⟩
        · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp hstart
          obtain rfl := List.mem_singleton.mp hl
          refine (Clause.eval_eq_true_iff _ α').mpr ⟨_, List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α'] at hev ⊢
          rw [patchOrdAssign_varY, ite_eq_right_iff.mpr fun h => absurd h hia]
          exact hev
        · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp hend
          obtain rfl := List.mem_singleton.mp hl
          refine (Clause.eval_eq_true_iff _ α').mpr ⟨_, List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, α'] at hev ⊢
          rw [patchOrdAssign_varY, ite_eq_right_iff.mpr fun h => absurd h hia]
          exact hev
        · by_cases hti : t = i
          · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp (hstep t)
            dsimp only [e3ChainStep] at hl ⊢
            rw [ite_eq_left_iff.mpr fun hn => absurd hti hn] at hl ⊢
            refine (Clause.eval_eq_true_iff _ α').mpr ⟨l, hl, ?_⟩
            rcases List.mem_cons.mp hl with rfl | h2
            · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varY]; simp [hia, hev]
            · obtain rfl := List.mem_singleton.mp h2
              dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varY]; simp [hia, hev]
          · by_cases htb : t = b
            · subst htb
              apply (Clause.eval_eq_true_iff _ α').mpr
              dsimp only [e3ChainStep, α']
              rw [ite_eq_right_iff.mpr fun h => absurd h hti]
              refine ⟨⟨ordVarX n i t, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              dsimp only [Lit.eval]; rw [patchOrdAssign_varX]; simp [hib]
            · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp (hstep t)
              dsimp only [e3ChainStep] at hl ⊢
              rw [ite_eq_right_iff.mpr fun h => absurd h hti] at hl ⊢
              refine (Clause.eval_eq_true_iff _ α').mpr ⟨l, hl, ?_⟩
              rcases List.mem_cons.mp hl with rfl | h2
              · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varY]; simp [hia, hev]
              · rcases List.mem_cons.mp h2 with rfl | h3
                · dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varX]; simp [hib, htb, hev]
                · obtain rfl := List.mem_singleton.mp h3
                  dsimp only [Lit.eval, α'] at hev ⊢; rw [patchOrdAssign_varY]; simp [hia, hev]
  have hC_true := hU_sem.2 α' hsat_α'
  rw [hC_eq, hfal_α] at hC_true
  cases hC_true

/-- **Linear `n / 6` DAG Resolution Width Lower Bound on `e3OrdCNF n`:**
For every `n ≥ 6` and every `DAGResProof` refutation `δ : DAGResProof (e3OrdCNF n)`,
`n / 6 ≤ δ.width`. -/
theorem e3OrdCNF_dagRes_width_lb (n : Nat) (hn6 : 6 ≤ n) (δ : DAGResProof (e3OrdCNF n)) :
    n / 6 ≤ δ.width := by
  let HasSmall (c : Clause (ordVarCount n)) : Prop :=
    ∃ U : List (Fin n), U.length < n / 3 ∧ SemWitness n U c
  have hwalk : ∀ (ss : List (DAGResStep (ordVarCount n))) (prev : List (Clause (ordVarCount n))),
      dagStepsValid (e3OrdCNF n) prev ss = true →
      (∀ c ∈ prev, HasSmall c) →
      (∃ s ∈ ss, ¬ HasSmall s.clause) →
      ∃ s ∈ ss, n / 6 ≤ clauseWidth s.clause := by
    intro ss
    induction ss with
    | nil =>
        intro _ _ _ ⟨_, hs, _⟩
        cases hs
    | cons s ss' ih =>
        intro prev hv hprev ⟨s_bad, hs_bad, hnbad⟩
        dsimp only [dagStepsValid] at hv
        obtain ⟨hsv, hss'⟩ := (Bool.and_eq_true _ _).mp hv
        by_cases hs_ok : HasSmall s.clause
        · rcases List.mem_cons.mp hs_bad with rfl | hs_in_ss'
          · exact False.elim (hnbad hs_ok)
          · obtain ⟨s_star, hs_star_mem, hw_ge⟩ := ih (prev ++ [s.clause]) hss'
              (fun c hc => by
                rcases List.mem_append.mp hc with hp | hs1
                · exact hprev c hp
                · obtain rfl := List.mem_singleton.mp hs1; exact hs_ok)
              ⟨s_bad, hs_in_ss', hnbad⟩
            exact ⟨s_star, List.mem_cons_of_mem s hs_star_mem, hw_ge⟩
        · refine ⟨s, List.mem_cons_self, ?_⟩
          cases s with
          | axiomClause c =>
              dsimp only [DAGResStep.isValid] at hsv
              obtain ⟨U, hU1, hsem⟩ := semWitness_axiom (of_decide_eq_true hsv)
              exact False.elim (hs_ok ⟨U, by omega, hsem⟩)
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hsv
              cases hg : prev[idx]? with
              | none => rw [hg] at hsv; cases hsv
              | some c₀ =>
                  rw [hg] at hsv
                  obtain ⟨U, hU_lt, hU_nd, hU_sem⟩ := hprev c₀ (List.mem_of_getElem? hg)
                  refine False.elim (hs_ok ⟨U, hU_lt, hU_nd, fun α hsat => ?_⟩)
                  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ α).mp (hU_sem α hsat)
                  have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hsv l hl)
                  exact (Clause.eval_eq_true_iff _ α).mpr ⟨l, hlc, hev⟩
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hsv
              cases hL : prev[iL]? with
              | none => rw [hL] at hsv; cases hsv
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hsv; cases hsv
                  | some cR =>
                      rw [hL, hR] at hsv
                      simp only [Bool.and_eq_true] at hsv
                      obtain ⟨⟨⟨_, _⟩, hallL⟩, hallR⟩ := hsv
                      obtain ⟨U_L, hUL_lt, _, hUL_sem⟩ := hprev cL (List.mem_of_getElem? hL)
                      obtain ⟨U_R, hUR_lt, _, hUR_sem⟩ := hprev cR (List.mem_of_getElem? hR)
                      let U₀ := dedupLits (U_L ++ U_R)
                      have hU₀_sem : SemWitness n U₀ c := by
                        refine ⟨nodup_dedupLits _, fun α hsat => ?_⟩
                        have hcL := hUL_sem α (satOrdSub_anti
                          (fun x hx => mem_dedupLits.mpr (List.mem_append_left _ hx)) hsat)
                        have hcR := hUR_sem α (satOrdSub_anti
                          (fun x hx => mem_dedupLits.mpr (List.mem_append_right _ hx)) hsat)
                        cases hav : α v with
                        | false =>
                            obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff _ α).mp hcL
                            rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hallL lt hlt) with hp | hc
                            · obtain rfl := of_decide_eq_true hp
                              dsimp only [Lit.eval] at hev; rw [hav] at hev; cases hev
                            · exact (Clause.eval_eq_true_iff _ α).mpr ⟨lt, of_decide_eq_true hc, hev⟩
                        | true =>
                            obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff _ α).mp hcR
                            rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hallR lt hlt) with hp | hc
                            · obtain rfl := of_decide_eq_true hp
                              dsimp only [Lit.eval] at hev; rw [hav] at hev; cases hev
                            · exact (Clause.eval_eq_true_iff _ α).mpr ⟨lt, of_decide_eq_true hc, hev⟩
                      have hU₀_ub : U₀.length ≤ 2 * (n / 3) - 2 := by
                        have hd := length_dedupLits_le (U_L ++ U_R)
                        rw [List.length_append] at hd
                        dsimp only [U₀]
                        omega
                      exact width_ge_of_medium_witness hn6 hU₀_sem hU₀_ub
                        (fun U' hlt h' => hs_ok ⟨U', hlt, h'⟩)
  have hex_bad : ∃ s ∈ δ.steps, ¬ HasSmall s.clause := by
    refine ⟨δ.steps.getLast δ.nonempty, List.getLast_mem δ.nonempty, ?_⟩
    rw [δ.last_nil]
    rintro ⟨U, hU_lt, hsem⟩
    exact not_semWitness_nil_of_lt (by omega : U.length < n) hsem
  obtain ⟨s, hs, hw⟩ := hwalk δ.steps [] δ.valid (fun _ h => by cases h) hex_bad
  exact Nat.le_trans hw (clauseWidth_le_dagStepsWidth hs)

/-! ## Section 3: `(k + 1)`-XOR Lifted Ordering Principle `e3OrdXorCNF n k` -/

/-! ### Part 3A: `(k + 1)`-Coordinate XOR Block Clauses, DNF Terms, & Formula Size -/

/-- List of the `k + 1` variables `(u, 0), ..., (u, k)` in block `u : Fin M`. -/
def blockVarsList (M k : Nat) (u : Fin M) : List (Fin (M * (k + 1))) :=
  (List.finRange (k + 1)).map (blockVar M k u)

private theorem blockVarsList_length (M k : Nat) (u : Fin M) :
    (blockVarsList M k u).length = k + 1 := by
  simp [blockVarsList]

/-- CNF clauses over variable list `zs` asserting `⊕_{z ∈ zs} z = sgn`. -/
def xorBlockClauses {N : Nat} : List (Fin N) → Bool → CNF N
  | [], false => []
  | [], true => [[]]
  | [z], sgn => [[⟨z, sgn⟩]]
  | z :: z₂ :: zs, sgn =>
      (xorBlockClauses (z₂ :: zs) sgn).map (⟨z, true⟩ :: ·) ++
      (xorBlockClauses (z₂ :: zs) (!sgn)).map (⟨z, false⟩ :: ·)

/-- DNF terms over variable list `zs` asserting `⊕_{z ∈ zs} z = sgn`. -/
def xorTermsDNF {N : Nat} : List (Fin N) → Bool → ResKDNF N
  | [], false => [[]]
  | [], true => []
  | [z], sgn => [[⟨z, sgn⟩]]
  | z :: z₂ :: zs, sgn =>
      (xorTermsDNF (z₂ :: zs) sgn).map (⟨z, false⟩ :: ·) ++
      (xorTermsDNF (z₂ :: zs) (!sgn)).map (⟨z, true⟩ :: ·)

/-- Clause-count and clause-width bounds for `xorBlockClauses zs sgn`. -/
theorem xorBlockClauses_spec {N : Nat} :
    ∀ (zs : List (Fin N)) (sgn : Bool),
      (xorBlockClauses zs sgn).length ≤ 2 ^ zs.length ∧
      ∀ c ∈ xorBlockClauses zs sgn, c.length = zs.length
  | [], false => ⟨by simp [xorBlockClauses], fun _ h => by cases h⟩
  | [], true => ⟨by simp [xorBlockClauses], fun c hc => by
      obtain rfl := List.mem_singleton.mp hc; rfl⟩
  | [z], sgn => ⟨by simp [xorBlockClauses], fun c hc => by
      obtain rfl := List.mem_singleton.mp hc; rfl⟩
  | z :: z₂ :: zs, sgn => by
      obtain ⟨hl1, hc1⟩ := xorBlockClauses_spec (z₂ :: zs) sgn
      obtain ⟨hl2, hc2⟩ := xorBlockClauses_spec (z₂ :: zs) (!sgn)
      refine ⟨?_, fun c hc => ?_⟩
      · dsimp only [xorBlockClauses]
        rw [List.length_append, List.length_map, List.length_map, List.length_cons, Nat.pow_succ]
        omega
      · dsimp only [xorBlockClauses] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
          simp [hc1 c' hc']
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
          simp [hc2 c' hc']

private theorem xorTermsDNF_spec {N : Nat} :
    ∀ (zs : List (Fin N)) (sgn : Bool),
      (xorTermsDNF zs sgn).length ≤ 2 ^ zs.length ∧
      ∀ t ∈ xorTermsDNF zs sgn, t.length = zs.length
  | [], false => ⟨by simp [xorTermsDNF], fun t ht => by
      obtain rfl := List.mem_singleton.mp ht; rfl⟩
  | [], true => ⟨by simp [xorTermsDNF], fun _ h => by cases h⟩
  | [z], sgn => ⟨by simp [xorTermsDNF], fun t ht => by
      obtain rfl := List.mem_singleton.mp ht; rfl⟩
  | z :: z₂ :: zs, sgn => by
      obtain ⟨hl1, ht1⟩ := xorTermsDNF_spec (z₂ :: zs) sgn
      obtain ⟨hl2, ht2⟩ := xorTermsDNF_spec (z₂ :: zs) (!sgn)
      refine ⟨?_, fun t ht => ?_⟩
      · dsimp only [xorTermsDNF]
        rw [List.length_append, List.length_map, List.length_map, List.length_cons, Nat.pow_succ]
        omega
      · dsimp only [xorTermsDNF] at ht
        rcases List.mem_append.mp ht with h1 | h2
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h1
          simp [ht1 t' ht']
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h2
          simp [ht2 t' ht']

private theorem neg_term_mem_xorBlockClauses {N : Nat} :
    ∀ (zs : List (Fin N)), zs ≠ [] → ∀ (sgn : Bool) {t : ResKTerm N},
      t ∈ xorTermsDNF zs (!sgn) → t.map negLit ∈ xorBlockClauses zs sgn
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [z], _, sgn, t, ht => by
      obtain rfl := List.mem_singleton.mp ht
      simp [xorBlockClauses, negLit]
  | z :: z₂ :: zs, _, sgn, t, ht => by
      dsimp only [xorTermsDNF] at ht
      dsimp only [xorBlockClauses]
      rcases List.mem_append.mp ht with h1 | h2
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h1
        have ih := neg_term_mem_xorBlockClauses (z₂ :: zs) (List.cons_ne_nil _ _) sgn ht'
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t'.map negLit, ih, rfl⟩)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h2
        have ih := neg_term_mem_xorBlockClauses (z₂ :: zs) (List.cons_ne_nil _ _) (!sgn) ht'
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t'.map negLit, ih, rfl⟩)

private theorem opposite_xorTermsDNF_conflict {N : Nat} :
    ∀ (zs : List (Fin N)), zs ≠ [] → ∀ {b₁ b₂ : Bool}, b₁ ≠ b₂ →
      ∀ {t₁ t₂ : ResKTerm N},
        t₁ ∈ xorTermsDNF zs b₁ → t₂ ∈ xorTermsDNF zs b₂ →
        ∃ l ∈ t₁, negLit l ∈ t₂
  | [], hne, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [z], _, b₁, b₂, hne, t₁, t₂, ht₁, ht₂ => by
      obtain rfl := List.mem_singleton.mp ht₁
      obtain rfl := List.mem_singleton.mp ht₂
      refine ⟨⟨z, b₁⟩, List.mem_cons_self, ?_⟩
      cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | simp [negLit]
  | z :: z₂ :: zs, _, b₁, b₂, hne, t₁, t₂, ht₁, ht₂ => by
      dsimp only [xorTermsDNF] at ht₁ ht₂
      rcases List.mem_append.mp ht₁ with h1L | h1R <;>
        rcases List.mem_append.mp ht₂ with h2L | h2R
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp h1L
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp h2L
        obtain ⟨l, hl₁, hl₂⟩ :=
          opposite_xorTermsDNF_conflict (z₂ :: zs) (List.cons_ne_nil _ _) hne hs₁ hs₂
        exact ⟨l, List.mem_cons_of_mem _ hl₁, List.mem_cons_of_mem _ hl₂⟩
      · obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp h1L
        obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp h2R
        exact ⟨⟨z, false⟩, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp h1R
        obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp h2L
        exact ⟨⟨z, true⟩, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp h1R
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp h2R
        have hne' : (!b₁) ≠ (!b₂) := by
          cases b₁ <;> cases b₂ <;> intro h <;> cases h <;> exact hne rfl
        obtain ⟨l, hl₁, hl₂⟩ :=
          opposite_xorTermsDNF_conflict (z₂ :: zs) (List.cons_ne_nil _ _) hne' hs₁ hs₂
        exact ⟨l, List.mem_cons_of_mem _ hl₁, List.mem_cons_of_mem _ hl₂⟩

/-- Lift a base clause `C : Clause M` by expanding each literal into its `(k + 1)`-coordinate
XOR clause family and taking all Cartesian clause concatenations. -/
def liftXorClause (M k : Nat) : Clause M → CNF (M * (k + 1))
  | [] => [[]]
  | l :: ls =>
      (xorBlockClauses (blockVarsList M k l.var) l.sign).flatMap fun c₁ =>
        (liftXorClause M k ls).map fun c₂ => c₁ ++ c₂

/-- Clause-count and clause-width bounds for `liftXorClause M k C`. -/
theorem liftXorClause_spec (M k : Nat) :
    ∀ C : Clause M,
      (liftXorClause M k C).length ≤ (2 ^ (k + 1)) ^ C.length ∧
      ∀ c ∈ liftXorClause M k C, c.length = C.length * (k + 1)
  | [] => ⟨by simp [liftXorClause], fun c hc => by
      obtain rfl := List.mem_singleton.mp hc; simp⟩
  | l :: ls => by
      obtain ⟨hl_rest, hc_rest⟩ := liftXorClause_spec M k ls
      obtain ⟨hl_blk, hc_blk⟩ := xorBlockClauses_spec (blockVarsList M k l.var) l.sign
      rw [blockVarsList_length] at hl_blk hc_blk
      refine ⟨?_, fun c hc => ?_⟩
      · dsimp only [liftXorClause]
        calc ((xorBlockClauses _ _).flatMap _).length
            ≤ (xorBlockClauses (blockVarsList M k l.var) l.sign).length *
                (2 ^ (k + 1)) ^ ls.length :=
              flatMap_length_le_const _ _ _ fun c₁ _ => by rw [List.length_map]; exact hl_rest
          _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1)) ^ ls.length := Nat.mul_le_mul_right _ hl_blk
          _ = (2 ^ (k + 1)) ^ (l :: ls).length := by
              rw [List.length_cons, Nat.pow_succ]; exact Nat.mul_comm _ _
      · dsimp only [liftXorClause] at hc
        obtain ⟨c₁, hc₁, hmap⟩ := List.mem_flatMap.mp hc
        obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hmap
        rw [List.length_append, hc_blk c₁ hc₁, hc_rest c₂ hc₂, List.length_cons,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The `(k + 1)`-XOR Lifted One-Way Ordering Principle `e3OrdXorCNF n k` over
`ordVarCount n * (k + 1)` variables. -/
def e3OrdXorCNF (n k : Nat) : CNF (ordVarCount n * (k + 1)) :=
  (e3OrdCNF n).flatMap (liftXorClause (ordVarCount n) k)

/-- Explicit cubic CNF size bound (at fixed `k`) for `e3OrdXorCNF n k`. -/
theorem cnfSize_e3OrdXorCNF_le (n k : Nat) :
    cnfSize (e3OrdXorCNF n k) ≤ 8 * (k + 1) * (2 ^ (k + 1)) ^ 3 * (n + 2) ^ 3 := by
  have hlen_xor : (e3OrdXorCNF n k).length ≤ 2 * (n + 2) ^ 3 * (2 ^ (k + 1)) ^ 3 := by
    dsimp only [e3OrdXorCNF]
    calc ((e3OrdCNF n).flatMap _).length
        ≤ (e3OrdCNF n).length * (2 ^ (k + 1)) ^ 3 :=
          flatMap_length_le_const _ _ _ fun C hC =>
            Nat.le_trans (liftXorClause_spec (ordVarCount n) k C).1
              (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide))
                (length_le_three_of_mem_e3OrdCNF hC))
      _ ≤ 2 * (n + 2) ^ 3 * (2 ^ (k + 1)) ^ 3 := Nat.mul_le_mul_right _ (e3OrdCNF_length_le n)
  calc cnfSize (e3OrdXorCNF n k)
      ≤ (e3OrdXorCNF n k).length * (4 * (k + 1)) :=
        cnfSize_le (4 * (k + 1)) (e3OrdXorCNF n k) fun c hc => by
          obtain ⟨C, hC, hc_mem⟩ := List.mem_flatMap.mp hc
          have hcl := (liftXorClause_spec (ordVarCount n) k C).2 c hc_mem
          have hC3 := length_le_three_of_mem_e3OrdCNF hC
          have hmul : C.length * (k + 1) ≤ 3 * (k + 1) := Nat.mul_le_mul_right (k + 1) hC3
          omega
    _ ≤ (2 * (n + 2) ^ 3 * (2 ^ (k + 1)) ^ 3) * (4 * (k + 1)) :=
        Nat.mul_le_mul_right _ hlen_xor
    _ = (2 * 4) * ((k + 1) * (2 ^ (k + 1)) ^ 3 * (n + 2) ^ 3) := by ac_rfl
    _ = 8 * (k + 1) * (2 ^ (k + 1)) ^ 3 * (n + 2) ^ 3 := by
        have h24 : (2 : Nat) * 4 = 8 := rfl
        rw [h24]; ac_rfl

/-! ### Part 3B: Polynomial `Res(k + 1)` Refutation of `e3OrdXorCNF n k` -/

/-- Lifted `(k + 1)`-DNF representation of a base clause `C : Clause M`: disjunction of
`xorTermsDNF (blockVarsList M k l.var) l.sign` across `l ∈ C`. -/
def liftClauseDNF (M k : Nat) (C : Clause M) : ResKDNF (M * (k + 1)) :=
  C.flatMap fun l => xorTermsDNF (blockVarsList M k l.var) l.sign

private theorem isKDNF_append_iff {N r : Nat} (F₁ F₂ : ResKDNF N) :
    isKDNF r (F₁ ++ F₂) = true ↔ isKDNF r F₁ = true ∧ isKDNF r F₂ = true := by
  rw [isKDNF_eq_true_iff, isKDNF_eq_true_iff, isKDNF_eq_true_iff]
  exact ⟨fun h => ⟨fun t ht => h t (List.mem_append_left _ ht),
                   fun t ht => h t (List.mem_append_right _ ht)⟩,
         fun ⟨h1, h2⟩ t ht => by
           rcases List.mem_append.mp ht with hl | hr
           · exact h1 t hl
           · exact h2 t hr⟩

private theorem isKDNF_xorTermsDNF {N r : Nat} {zs : List (Fin N)} (hle : zs.length ≤ r)
    (sgn : Bool) : isKDNF r (xorTermsDNF zs sgn) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rw [(xorTermsDNF_spec zs sgn).2 t ht]
  exact hle

private theorem isKDNF_liftClauseDNF (M k : Nat) (C : Clause M) :
    isKDNF (k + 1) (liftClauseDNF M k C) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  obtain ⟨l, _, htl⟩ := List.mem_flatMap.mp ht
  rw [(xorTermsDNF_spec _ l.sign).2 t htl, blockVarsList_length]

private theorem liftClauseDNF_length_le (M k : Nat) (C : Clause M) :
    (liftClauseDNF M k C).length ≤ C.length * 2 ^ (k + 1) := by
  dsimp only [liftClauseDNF]
  refine flatMap_length_le_const (2 ^ (k + 1)) C _ fun l _ => ?_
  have h := (xorTermsDNF_spec (blockVarsList M k l.var) l.sign).1
  rwa [blockVarsList_length] at h

private theorem dnfSize_le_of_isKDNF {N r : Nat} :
    ∀ {F : ResKDNF N}, isKDNF r F = true → dnfSize F ≤ F.length * (r + 1) + 1
  | [], _ => by simp [dnfSize]
  | t :: ts, h => by
      have ht : t.length ≤ r := isKDNF_eq_true_iff.mp h t List.mem_cons_self
      have hts : isKDNF r ts = true :=
        isKDNF_eq_true_iff.mpr fun s hs => isKDNF_eq_true_iff.mp h s (List.mem_cons_of_mem t hs)
      have ih := dnfSize_le_of_isKDNF hts
      dsimp only [dnfSize, termSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private structure BoundedBuilder (r : Nat) {N : Nat} (cnf : CNF N) (maxTerms : Nat) where
  b : ResKBuilder r cnf
  terms_le : ∀ s ∈ b.steps, s.dnf.length ≤ maxTerms

private theorem resKStepsSymbolSize_of_bounded {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) :
    resKStepsSymbolSize B.b.steps ≤ B.b.steps.length * (maxTerms * (r + 1) + 1) := by
  have hall : ∀ s ∈ B.b.steps, dnfSize s.dnf ≤ maxTerms * (r + 1) + 1 := fun s hs => by
    have hk : isKDNF r s.dnf = true := resKStepsValid_isKDNF_inv r cnf B.b.steps [] B.b.valid s hs
    exact Nat.le_trans (dnfSize_le_of_isKDNF hk)
      (Nat.add_le_add_right (Nat.mul_le_mul_right (r + 1) (B.terms_le s hs)) 1)
  have hsum : ∀ ss : List (ResKStep N),
      (∀ s ∈ ss, dnfSize s.dnf ≤ maxTerms * (r + 1) + 1) →
      resKStepsSymbolSize ss ≤ ss.length * (maxTerms * (r + 1) + 1) := by
    intro ss
    induction ss with
    | nil => intro _; simp [resKStepsSymbolSize]
    | cons s ss ih =>
        intro h
        dsimp only [resKStepsSymbolSize, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        have h1 := h s List.mem_cons_self
        have h2 := ih fun x hx => h x (List.mem_cons_of_mem s hx)
        omega
  exact hsum B.b.steps hall

private def BDerives {N : Nat} (r maxTerms : Nat) (cnf : CNF N)
    (B : BoundedBuilder r cnf maxTerms) (F : ResKDNF N) (bound : Nat) : Prop :=
  ∃ (B' : BoundedBuilder r cnf maxTerms) (idx : Nat) (ext : List (ResKStep N)),
    B'.b.steps = B.b.steps ++ ext ∧
    ext.length ≤ bound ∧
    B'.b.derived[idx]? = some F

private theorem bDerives_push {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) (s : ResKStep N)
    (hv : s.isValid r cnf B.b.derived = true) (hlen : s.dnf.length ≤ maxTerms) :
    BDerives r maxTerms cnf B s.dnf 1 := by
  obtain ⟨⟨b', idx⟩, heq, _, hget⟩ := B.b.push s hv
  let B' : BoundedBuilder r cnf maxTerms :=
    { b := b'
      terms_le := fun x hx => by
        rw [heq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact B.terms_le x h1
        · obtain rfl := List.mem_singleton.mp h2; exact hlen }
  exact ⟨B', idx, [s], heq, Nat.le_refl 1, hget⟩

private theorem bDerives_weaken {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) {idx : Nat} {G F : ResKDNF N}
    (hG : B.b.derived[idx]? = some G)
    (hk : isKDNF r F = true) (hlen : F.length ≤ maxTerms)
    (hsub : ∀ t ∈ G, ∃ s ∈ F, ∀ l ∈ s, l ∈ t) :
    BDerives r maxTerms cnf B F 1 := by
  refine bDerives_push B (.weaken idx F) ?_ hlen
  dsimp only [ResKStep.isValid]
  rw [hG]
  refine (Bool.and_eq_true _ _).mpr ⟨hk, List.all_eq_true.mpr fun t ht => ?_⟩
  obtain ⟨s, hsF, hsl⟩ := hsub t ht
  exact List.any_eq_true.mpr ⟨s, hsF, termSubBool_eq_true_iff.mpr hsl⟩

private theorem bDerives_sub {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) {idx : Nat} {G F : ResKDNF N}
    (hG : B.b.derived[idx]? = some G)
    (hk : isKDNF r F = true) (hlen : F.length ≤ maxTerms)
    (hsub : ∀ t ∈ G, t ∈ F) :
    BDerives r maxTerms cnf B F 1 :=
  bDerives_weaken B hG hk hlen fun t ht => ⟨t, hsub t ht, fun _ hl => hl⟩

private theorem bDerives_andIntro {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) {i₁ i₂ : Nat} {G₁ G₂ F : ResKDNF N}
    {t₁ t₂ t : ResKTerm N}
    (hG₁ : B.b.derived[i₁]? = some G₁) (hG₂ : B.b.derived[i₂]? = some G₂)
    (hk : isKDNF r F = true) (hlen : F.length ≤ maxTerms)
    (ht₁ : t₁ ∈ G₁) (ht₂ : t₂ ∈ G₂) (ht : t ∈ F)
    (hlits : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂)
    (hsub₁ : ∀ s ∈ G₁, s = t₁ ∨ s ∈ F)
    (hsub₂ : ∀ s ∈ G₂, s = t₂ ∨ s ∈ F) :
    BDerives r maxTerms cnf B F 1 := by
  refine bDerives_push B (.andIntro i₁ i₂ t₁ t₂ t F) ?_ hlen
  dsimp only [ResKStep.isValid]
  rw [hG₁, hG₂]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hk, ht₁⟩, ht₂⟩, ht⟩, hlits⟩, hsub₁⟩, hsub₂⟩

private theorem bDerives_cut {r N maxTerms : Nat} {cnf : CNF N}
    (B : BoundedBuilder r cnf maxTerms) {i₁ i₂ : Nat} {G₁ G₂ F : ResKDNF N}
    {t : ResKTerm N}
    (hG₁ : B.b.derived[i₁]? = some G₁) (hG₂ : B.b.derived[i₂]? = some G₂)
    (hk : isKDNF r F = true) (htlen : t.length ≤ r) (hlen : F.length ≤ maxTerms)
    (hsub₁ : ∀ s ∈ G₁, s = t ∨ s ∈ F)
    (hsub₂ : ∀ s ∈ G₂, (∃ l ∈ t, s = [negLit l]) ∨ s ∈ F) :
    BDerives r maxTerms cnf B F 1 := by
  refine bDerives_push B (.cut i₁ i₂ t F) ?_ hlen
  dsimp only [ResKStep.isValid]
  rw [hG₁, hG₂]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true]
  exact ⟨⟨⟨hk, htlen⟩, hsub₁⟩, hsub₂⟩

private theorem elimTermsByAxiomCuts {N k maxTerms : Nat} {cnf : CNF N}
    (z : Fin N) (A : ResKDNF N) (hA : isKDNF (k + 1) A = true) :
    ∀ (ts : ResKDNF N) (B : BoundedBuilder (k + 1) cnf maxTerms) (idx_cur : Nat),
      (∀ t ∈ ts, t.length ≤ k + 1) →
      A.length + 2 + ts.length ≤ maxTerms →
      B.b.derived[idx_cur]? = some ((A ++ [[⟨z, false⟩], [⟨z, true⟩]]) ++ ts) →
      (∀ t ∈ ts, ∃ j : Nat,
        B.b.derived[j]? = some ((A ++ [[⟨z, true⟩]]) ++ clauseToDNF (t.map negLit))) →
      BDerives (k + 1) maxTerms cnf B (A ++ [[⟨z, false⟩], [⟨z, true⟩]]) ts.length
  | [], B, idx_cur, _, _, hcur, _ =>
      ⟨B, idx_cur, [], (List.append_nil _).symm, Nat.le_refl 0, by simpa using hcur⟩
  | t :: ts, B, idx_cur, hts_len, hmax, hcur, hax => by
      let P := A ++ [[⟨z, false⟩], [⟨z, true⟩]]
      have hP_k : isKDNF (k + 1) P = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          rcases List.mem_cons.mp hs with rfl | h2
          · exact Nat.le_add_left 1 k
          · obtain rfl := List.mem_singleton.mp h2; exact Nat.le_add_left 1 k⟩
      have hts_k : isKDNF (k + 1) ts = true :=
        isKDNF_eq_true_iff.mpr fun s hs => hts_len s (List.mem_cons_of_mem t hs)
      obtain ⟨j_ax, hj_ax⟩ := hax t List.mem_cons_self
      obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ :=
        bDerives_cut B hcur hj_ax
          ((isKDNF_append_iff P ts).mpr ⟨hP_k, hts_k⟩)
          (hts_len t List.mem_cons_self)
          (by dsimp only [P]; rw [List.length_append, List.length_append]; simp only [List.length] at hmax ⊢; omega)
          (fun s hs => by
            rcases List.mem_append.mp hs with hP | hcons
            · exact Or.inr (List.mem_append_left _ hP)
            · rcases List.mem_cons.mp hcons with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hrest))
          (fun s hs => by
            rcases List.mem_append.mp hs with hAt | hcl
            · right
              refine List.mem_append_left _ ?_
              rcases List.mem_append.mp hAt with hAm | hzT
              · exact List.mem_append_left _ hAm
              · obtain rfl := List.mem_singleton.mp hzT
                exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · left
              obtain ⟨ln, hln, rfl⟩ := List.mem_map.mp hcl
              obtain ⟨l, hlt, rfl⟩ := List.mem_map.mp hln
              exact ⟨l, hlt, rfl⟩)
      obtain ⟨B₂, idx₂, ext₂, heq₂, hlen₂, hget₂⟩ :=
        elimTermsByAxiomCuts z A hA ts B₁ idx₁
          (fun s hs => hts_len s (List.mem_cons_of_mem t hs))
          (by simp only [List.length_cons] at hmax; omega)
          hget₁
          (fun s hs => by
            obtain ⟨j, hj⟩ := hax s (List.mem_cons_of_mem t hs)
            exact ⟨j, ResKBuilder.get_mono heq₁ hj⟩)
      exact ⟨B₂, idx₂, ext₁ ++ ext₂, by rw [heq₂, heq₁, List.append_assoc],
        by rw [List.length_append, List.length_cons]; omega, hget₂⟩

private theorem prependLitToTerms {N k maxTerms : Nat} {cnf : CNF N}
    (A Z_taut : ResKDNF N) (lit_keep lit_add : Lit N)
    (hA : isKDNF (k + 1) A = true)
    (hadd_Z : [lit_add] ∈ Z_taut)
    (hZ_sub : ∀ s ∈ Z_taut, s = [lit_add] ∨ s ∈ A ++ [[lit_keep]]) :
    ∀ (todo done : ResKDNF N) (B : BoundedBuilder (k + 1) cnf maxTerms) (idx_cur idx_Z : Nat),
      (∀ t ∈ todo, t.length ≤ k) →
      isKDNF (k + 1) done = true →
      A.length + 1 + done.length + todo.length ≤ maxTerms →
      B.b.derived[idx_Z]? = some Z_taut →
      B.b.derived[idx_cur]? = some (((A ++ [[lit_keep]]) ++ done) ++ todo) →
      BDerives (k + 1) maxTerms cnf B
        ((A ++ [[lit_keep]]) ++ (done ++ todo.map (lit_add :: ·))) todo.length
  | [], done, B, idx_cur, _, _, _, _, _, hcur =>
      ⟨B, idx_cur, [], (List.append_nil _).symm, Nat.le_refl 0, by simpa using hcur⟩
  | t :: todo, done, B, idx_cur, idx_Z, htodo_len, hdone_k, hmax, hZ, hcur => by
      let Ak := A ++ [[lit_keep]]
      have hAk_k : isKDNF (k + 1) Ak = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          obtain rfl := List.mem_singleton.mp hs; exact Nat.le_add_left 1 k⟩
      let nextF := (Ak ++ (done ++ [lit_add :: t])) ++ todo
      have hnew_len : (lit_add :: t).length ≤ k + 1 := by
        rw [List.length_cons]; exact Nat.succ_le_succ (htodo_len t List.mem_cons_self)
      have hdone'_k : isKDNF (k + 1) (done ++ [lit_add :: t]) = true :=
        (isKDNF_append_iff done _).mpr ⟨hdone_k, isKDNF_eq_true_iff.mpr fun s hs => by
          obtain rfl := List.mem_singleton.mp hs; exact hnew_len⟩
      have htodo_k : isKDNF (k + 1) todo = true :=
        isKDNF_eq_true_iff.mpr fun s hs =>
          Nat.le_trans (htodo_len s (List.mem_cons_of_mem t hs)) (Nat.le_succ k)
      have hnext_k : isKDNF (k + 1) nextF = true :=
        (isKDNF_append_iff _ todo).mpr ⟨(isKDNF_append_iff Ak _).mpr ⟨hAk_k, hdone'_k⟩, htodo_k⟩
      have hnext_len : nextF.length ≤ maxTerms := by
        dsimp only [nextF, Ak]
        simp only [List.length_append, List.length_cons, List.length_nil] at hmax ⊢
        omega
      obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ :=
        bDerives_andIntro B hcur hZ hnext_k hnext_len
          (List.mem_append_right _ List.mem_cons_self)
          hadd_Z
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_right _ List.mem_cons_self)))
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hlt
            · exact Or.inr List.mem_cons_self
            · exact Or.inl hlt)
          (fun s hs => by
            rcases List.mem_append.mp hs with hAkd | hcons
            · right
              rcases List.mem_append.mp hAkd with hAkm | hdm
              · exact List.mem_append_left _ (List.mem_append_left _ hAkm)
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hdm))
            · rcases List.mem_cons.mp hcons with rfl | htm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ htm))
          (fun s hs => by
            rcases hZ_sub s hs with rfl | hAkm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hAkm)))
      obtain ⟨B₂, idx₂, ext₂, heq₂, hlen₂, hget₂⟩ :=
        prependLitToTerms A Z_taut lit_keep lit_add hA hadd_Z hZ_sub todo (done ++ [lit_add :: t])
          B₁ idx₁ idx_Z
          (fun s hs => htodo_len s (List.mem_cons_of_mem t hs))
          hdone'_k
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hmax ⊢; omega)
          (ResKBuilder.get_mono heq₁ hZ)
          hget₁
      refine ⟨B₂, idx₂, ext₁ ++ ext₂, by rw [heq₂, heq₁, List.append_assoc],
        by rw [List.length_append, List.length_cons]; omega, ?_⟩
      simpa [List.append_assoc] using hget₂

private def xorConvSteps : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 2 => 2 * xorConvSteps (r + 1) + 3 * 2 ^ (r + 1) + 3

private theorem derives_xorTermsDNF {N k maxTerms : Nat} {cnf : CNF N} :
    ∀ (zs : List (Fin N)) (sgn : Bool) (A : ResKDNF N)
      (B : BoundedBuilder (k + 1) cnf maxTerms),
      1 ≤ zs.length →
      zs.length ≤ k + 1 →
      isKDNF (k + 1) A = true →
      A.length + zs.length + 2 * 2 ^ zs.length + 2 ≤ maxTerms →
      (∀ d ∈ xorBlockClauses zs sgn,
        ∃ idx : Nat, B.b.derived[idx]? = some (A ++ clauseToDNF d)) →
      BDerives (k + 1) maxTerms cnf B (A ++ xorTermsDNF zs sgn) (xorConvSteps zs.length)
  | [], _, _, _, h1, _, _, _, _ => by simp at h1
  | [z], sgn, A, B, _, _, _, _, hclauses => by
      obtain ⟨idx, hidx⟩ := hclauses [⟨z, sgn⟩] List.mem_cons_self
      exact ⟨B, idx, [], (List.append_nil _).symm, Nat.le_refl 0, hidx⟩
  | z :: z₂ :: zs', sgn, A, B, _, hlen_le, hA, hmax, hclauses => by
      let tail := z₂ :: zs'
      have htail_pos : 1 ≤ tail.length := by simp [tail]
      have htail_le_k : tail.length ≤ k := by simp [tail] at hlen_le ⊢; omega
      let AzT := A ++ [[⟨z, true⟩]]
      let AzF := A ++ [[⟨z, false⟩]]
      have hAzT_k : isKDNF (k + 1) AzT = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          obtain rfl := List.mem_singleton.mp hs; exact Nat.le_add_left 1 k⟩
      have hAzF_k : isKDNF (k + 1) AzF = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          obtain rfl := List.mem_singleton.mp hs; exact Nat.le_add_left 1 k⟩
      have hmax_subT : AzT.length + tail.length + 2 * 2 ^ tail.length + 2 ≤ maxTerms := by
        dsimp only [AzT, tail] at hmax ⊢
        rw [List.length_append, List.length_singleton]
        have hlen_z : (z :: z₂ :: zs').length = (z₂ :: zs').length + 1 := rfl
        have : 2 * 2 ^ (z₂ :: zs').length ≤ 2 * 2 ^ (z :: z₂ :: zs').length :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hmax_subF : AzF.length + tail.length + 2 * 2 ^ tail.length + 2 ≤ maxTerms := by
        dsimp only [AzF, tail] at hmax ⊢
        rw [List.length_append, List.length_singleton]
        have hlen_z : (z :: z₂ :: zs').length = (z₂ :: zs').length + 1 := rfl
        have : 2 * 2 ^ (z₂ :: zs').length ≤ 2 * 2 ^ (z :: z₂ :: zs').length :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      obtain ⟨B₁, idx_L₀, ext₁, heq₁, hlen₁, hget_L₀⟩ :=
        derives_xorTermsDNF tail sgn AzT B htail_pos (Nat.le_succ_of_le htail_le_k) hAzT_k hmax_subT
          (fun d hd => by
            have hmem : (⟨z, true⟩ :: d) ∈ xorBlockClauses (z :: tail) sgn :=
              List.mem_append_left _ (List.mem_map_of_mem hd)
            obtain ⟨j, hj⟩ := hclauses _ hmem
            refine ⟨j, ?_⟩
            simpa [AzT, clauseToDNF, List.append_assoc] using hj)
      obtain ⟨B₂, idx_L₁, ext₂, heq₂, hlen₂, hget_L₁⟩ :=
        derives_xorTermsDNF tail (!sgn) AzF B₁ htail_pos (Nat.le_succ_of_le htail_le_k) hAzF_k
          hmax_subF
          (fun d hd => by
            have hmem : (⟨z, false⟩ :: d) ∈ xorBlockClauses (z :: tail) sgn :=
              List.mem_append_right _ (List.mem_map_of_mem hd)
            obtain ⟨j, hj⟩ := hclauses _ hmem
            refine ⟨j, ?_⟩
            have hj' := ResKBuilder.get_mono heq₁ hj
            simpa [AzF, clauseToDNF, List.append_assoc] using hj')
      let T₀ := xorTermsDNF tail sgn
      let T₁ := xorTermsDNF tail (!sgn)
      obtain ⟨hT₀_len, hT₀_w⟩ := xorTermsDNF_spec tail sgn
      obtain ⟨hT₁_len, hT₁_w⟩ := xorTermsDNF_spec tail (!sgn)
      let P := A ++ [[⟨z, false⟩], [⟨z, true⟩]]
      have hP_k : isKDNF (k + 1) P = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          rcases List.mem_cons.mp hs with rfl | h2
          · exact Nat.le_add_left 1 k
          · obtain rfl := List.mem_singleton.mp h2; exact Nat.le_add_left 1 k⟩
      have hT₁_k : isKDNF (k + 1) T₁ = true :=
        isKDNF_xorTermsDNF (Nat.le_succ_of_le htail_le_k) (!sgn)
      obtain ⟨B₃, idx_P₁, ext₃, heq₃, hlen₃, hget_P₁⟩ :=
        bDerives_sub B₂ hget_L₁
          ((isKDNF_append_iff P T₁).mpr ⟨hP_k, hT₁_k⟩)
          (by
            have hpow2 : 2 ^ (z₂ :: zs').length ≤ 2 ^ (z :: z₂ :: zs').length :=
              Nat.pow_le_pow_right (by decide) (by simp)
            have hPlen : P.length = A.length + 2 := by
              dsimp only [P]; rw [List.length_append]; rfl
            rw [List.length_append, hPlen]
            dsimp only [T₁, tail] at hT₁_len ⊢
            omega)
          (fun s hs => by
            rcases List.mem_append.mp hs with hAz | hT
            · refine List.mem_append_left _ ?_
              rcases List.mem_append.mp hAz with hAm | hzf
              · exact List.mem_append_left _ hAm
              · obtain rfl := List.mem_singleton.mp hzf
                exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_right _ hT)
      obtain ⟨B₄, idx_Z, ext₄, heq₄, hlen₄, hget_Z⟩ :=
        elimTermsByAxiomCuts z A hA T₁ B₃ idx_P₁
          (fun t ht => by rw [hT₁_w t ht]; exact Nat.le_succ_of_le htail_le_k)
          (by
            dsimp only [T₁, tail] at hmax hT₁_len ⊢
            have : 2 ^ (z₂ :: zs').length ≤ 2 ^ (z :: z₂ :: zs').length :=
              Nat.pow_le_pow_right (by decide) (by simp)
            omega)
          hget_P₁
          (fun t ht => by
            have hd : t.map negLit ∈ xorBlockClauses tail sgn :=
              neg_term_mem_xorBlockClauses tail (List.cons_ne_nil _ _) sgn ht
            have hmem : (⟨z, true⟩ :: t.map negLit) ∈ xorBlockClauses (z :: tail) sgn :=
              List.mem_append_left _ (List.mem_map_of_mem hd)
            obtain ⟨j, hj⟩ := hclauses _ hmem
            have hj1 := ResKBuilder.get_mono heq₁ hj
            have hj2 := ResKBuilder.get_mono heq₂ hj1
            have hj3 := ResKBuilder.get_mono heq₃ hj2
            refine ⟨j, ?_⟩
            simpa [clauseToDNF, List.append_assoc] using hj3)
      have hL₀_B₄ : B₄.b.derived[idx_L₀]? = some ((AzT ++ []) ++ T₀) := by
        rw [List.append_nil]
        exact ResKBuilder.get_mono heq₄ (ResKBuilder.get_mono heq₃ (ResKBuilder.get_mono heq₂ hget_L₀))
      obtain ⟨B₅, idx_L₀', ext₅, heq₅, hlen₅, hget_L₀'⟩ :=
        prependLitToTerms A P ⟨z, true⟩ ⟨z, false⟩ hA
          (List.mem_append_right _ List.mem_cons_self)
          (fun s hs => by
            rcases List.mem_append.mp hs with hAm | hz2
            · exact Or.inr (List.mem_append_left _ hAm)
            · rcases List.mem_cons.mp hz2 with rfl | hzt
              · exact Or.inl rfl
              · obtain rfl := List.mem_singleton.mp hzt
                exact Or.inr (List.mem_append_right _ List.mem_cons_self))
          T₀ [] B₄ idx_L₀ idx_Z
          (fun t ht => by rw [hT₀_w t ht]; exact htail_le_k)
          (isKDNF_nil _)
          (by
            dsimp only [T₀, tail] at hmax hT₀_len ⊢
            simp only [List.length_nil]
            have : 2 ^ (z₂ :: zs').length ≤ 2 ^ (z :: z₂ :: zs').length :=
              Nat.pow_le_pow_right (by decide) (by simp)
            omega)
          hget_Z
          hL₀_B₄
      have hL₁_B₅ : B₅.b.derived[idx_L₁]? = some ((AzF ++ []) ++ T₁) := by
        rw [List.append_nil]
        exact ResKBuilder.get_mono heq₅ (ResKBuilder.get_mono heq₄ (ResKBuilder.get_mono heq₃ hget_L₁))
      have hZ_B₅ : B₅.b.derived[idx_Z]? = some P := ResKBuilder.get_mono heq₅ hget_Z
      obtain ⟨B₆, idx_L₁', ext₆, heq₆, hlen₆, hget_L₁'⟩ :=
        prependLitToTerms A P ⟨z, false⟩ ⟨z, true⟩ hA
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun s hs => by
            rcases List.mem_append.mp hs with hAm | hz2
            · exact Or.inr (List.mem_append_left _ hAm)
            · rcases List.mem_cons.mp hz2 with rfl | hzt
              · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
              · obtain rfl := List.mem_singleton.mp hzt
                exact Or.inl rfl)
          T₁ [] B₅ idx_L₁ idx_Z
          (fun t ht => by rw [hT₁_w t ht]; exact htail_le_k)
          (isKDNF_nil _)
          (by
            dsimp only [T₁, tail] at hmax hT₁_len ⊢
            simp only [List.length_nil]
            have : 2 ^ (z₂ :: zs').length ≤ 2 ^ (z :: z₂ :: zs').length :=
              Nat.pow_le_pow_right (by decide) (by simp)
            omega)
          hZ_B₅
          hL₁_B₅
      have hL₀'_B₆ : B₆.b.derived[idx_L₀']? = some (AzT ++ T₀.map (⟨z, false⟩ :: ·)) := by
        have h := ResKBuilder.get_mono heq₆ hget_L₀'
        rwa [List.nil_append] at h
      have hL₁'_clean : B₆.b.derived[idx_L₁']? = some (AzF ++ T₁.map (⟨z, true⟩ :: ·)) := by
        rwa [List.nil_append] at hget_L₁'
      let target := A ++ xorTermsDNF (z :: tail) sgn
      have htar_k : isKDNF (k + 1) target = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_xorTermsDNF hlen_le sgn⟩
      have htar_len : target.length ≤ maxTerms := by
        dsimp only [target]
        rw [List.length_append]
        have h := (xorTermsDNF_spec (z :: tail) sgn).1
        dsimp only [tail] at hmax h ⊢
        omega
      obtain ⟨B₇, idx_fin, ext₇, heq₇, hlen₇, hget_fin⟩ :=
        bDerives_cut (t := [⟨z, true⟩]) B₆ hL₀'_B₆ hL₁'_clean htar_k (Nat.le_add_left 1 k) htar_len
          (fun s hs => by
            rcases List.mem_append.mp hs with hAz | hT0m
            · rcases List.mem_append.mp hAz with hAm | hzt
              · exact Or.inr (List.mem_append_left _ hAm)
              · obtain rfl := List.mem_singleton.mp hzt; exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ (List.mem_append_left _ hT0m)))
          (fun s hs => by
            rcases List.mem_append.mp hs with hAz | hT1m
            · rcases List.mem_append.mp hAz with hAm | hzf
              · exact Or.inr (List.mem_append_left _ hAm)
              · obtain rfl := List.mem_singleton.mp hzf
                exact Or.inl ⟨⟨z, true⟩, List.mem_cons_self, rfl⟩
            · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ hT1m)))
      refine ⟨B₇, idx_fin, ext₁ ++ ext₂ ++ ext₃ ++ ext₄ ++ ext₅ ++ ext₆ ++ ext₇, ?_, ?_, hget_fin⟩
      · rw [heq₇, heq₆, heq₅, heq₄, heq₃, heq₂, heq₁]
        simp only [List.append_assoc]
      · simp only [List.length_append]
        have hcs : xorConvSteps (z :: tail).length =
            2 * xorConvSteps tail.length + 3 * 2 ^ tail.length + 3 := by
          dsimp only [tail, List.length_cons, xorConvSteps]
        rw [hcs]
        dsimp only [T₀, T₁] at hlen₄ hlen₅ hlen₆ hT₀_len hT₁_len
        omega

private def liftConvSteps (k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (k + 1) * (liftConvSteps k d + 1) + xorConvSteps (k + 1) + 1

private theorem liftConvSteps_mono (k : Nat) : ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ →
    liftConvSteps k d₁ ≤ liftConvSteps k d₂
  | 0, _, _ => Nat.zero_le _
  | d₁ + 1, 0, h => by omega
  | d₁ + 1, d₂ + 1, h => by
      dsimp only [liftConvSteps]
      have ih := liftConvSteps_mono k (Nat.le_of_succ_le_succ h)
      have hmul : 2 ^ (k + 1) * (liftConvSteps k d₁ + 1) ≤
          2 ^ (k + 1) * (liftConvSteps k d₂ + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ ih)
      omega

private theorem derives_liftClauseDNF {M k maxTerms : Nat} {cnf : CNF (M * (k + 1))} :
    ∀ (C : Clause M) (A : ResKDNF (M * (k + 1)))
      (B : BoundedBuilder (k + 1) cnf maxTerms),
      isKDNF (k + 1) A = true →
      A.length + C.length * (k + 1 + 2 ^ (k + 1)) + (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤ maxTerms →
      (∀ c ∈ liftXorClause M k C,
        ∃ idx : Nat, B.b.derived[idx]? = some (A ++ clauseToDNF c)) →
      BDerives (k + 1) maxTerms cnf B (A ++ liftClauseDNF M k C) (liftConvSteps k C.length)
  | [], A, B, _, _, hcl => by
      obtain ⟨idx, hidx⟩ := hcl [] List.mem_cons_self
      exact ⟨B, idx, [], (List.append_nil _).symm, Nat.le_refl 0,
        by simpa [clauseToDNF, liftClauseDNF] using hidx⟩
  | l :: ls, A, B, hA, hmax, hcl => by
      let cs₁ := xorBlockClauses (blockVarsList M k l.var) l.sign
      obtain ⟨hcs₁_len, hcs₁_w⟩ := xorBlockClauses_spec (blockVarsList M k l.var) l.sign
      rw [blockVarsList_length] at hcs₁_len hcs₁_w
      let R_ls := liftClauseDNF M k ls
      have hR_ls_k : isKDNF (k + 1) R_ls = true := isKDNF_liftClauseDNF M k ls
      have hR_ls_len : R_ls.length ≤ ls.length * 2 ^ (k + 1) := liftClauseDNF_length_le M k ls
      have hexp_hmax : A.length + (ls.length * (k + 1) + ls.length * 2 ^ (k + 1) +
          (k + 1 + 2 ^ (k + 1))) + (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤ maxTerms := by
        have h1 : (l :: ls).length * (k + 1 + 2 ^ (k + 1)) =
            ls.length * (k + 1) + ls.length * 2 ^ (k + 1) + (k + 1 + 2 ^ (k + 1)) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      have hloop : ∀ (todo : CNF (M * (k + 1))) (B_cur : BoundedBuilder (k + 1) cnf maxTerms),
          (∀ c₁ ∈ todo, c₁ ∈ cs₁) →
          (∀ c ∈ liftXorClause M k (l :: ls),
            ∃ idx : Nat, B_cur.b.derived[idx]? = some (A ++ clauseToDNF c)) →
          ∃ (B_out : BoundedBuilder (k + 1) cnf maxTerms) (ext : List (ResKStep (M * (k + 1)))),
            B_out.b.steps = B_cur.b.steps ++ ext ∧
            ext.length ≤ todo.length * (liftConvSteps k ls.length + 1) ∧
            (∀ c₁ ∈ todo, ∃ j : Nat,
              B_out.b.derived[j]? = some ((A ++ R_ls) ++ clauseToDNF c₁)) := by
        intro todo
        induction todo with
        | nil =>
            intro B_cur _ _
            exact ⟨B_cur, [], (List.append_nil _).symm, Nat.zero_le _, fun _ h => by cases h⟩
        | cons c₁ todo' ih =>
            intro B_cur hsub hcl_cur
            have hc₁_len : c₁.length = k + 1 := hcs₁_w c₁ (hsub c₁ List.mem_cons_self)
            let A₁ := A ++ clauseToDNF c₁
            have hA₁_k : isKDNF (k + 1) A₁ = true :=
              (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_clauseToDNF (Nat.le_add_left 1 k) c₁⟩
            have hA₁_len : A₁.length = A.length + (k + 1) := by
              dsimp only [A₁, clauseToDNF]; rw [List.length_append, List.length_map, hc₁_len]
            have hmax₁ : A₁.length + ls.length * (k + 1 + 2 ^ (k + 1)) +
                (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤ maxTerms := by
              rw [hA₁_len]
              have hmul : ls.length * (k + 1 + 2 ^ (k + 1)) =
                  ls.length * (k + 1) + ls.length * 2 ^ (k + 1) := Nat.mul_add _ _ _
              omega
            obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ :=
              derives_liftClauseDNF ls A₁ B_cur hA₁_k hmax₁ fun c₂ hc₂ => by
                have hmem : c₁ ++ c₂ ∈ liftXorClause M k (l :: ls) :=
                  List.mem_flatMap.mpr ⟨c₁, hsub c₁ List.mem_cons_self, List.mem_map_of_mem hc₂⟩
                obtain ⟨j, hj⟩ := hcl_cur _ hmem
                refine ⟨j, ?_⟩
                simpa [A₁, clauseToDNF, List.append_assoc] using hj
            have hreord_k : isKDNF (k + 1) ((A ++ R_ls) ++ clauseToDNF c₁) = true :=
              (isKDNF_append_iff _ _).mpr ⟨(isKDNF_append_iff A R_ls).mpr ⟨hA, hR_ls_k⟩,
                isKDNF_clauseToDNF (Nat.le_add_left 1 k) c₁⟩
            have hreord_len : ((A ++ R_ls) ++ clauseToDNF c₁).length ≤ maxTerms := by
              simp only [clauseToDNF, List.length_append, List.length_map, hc₁_len]
              dsimp only [R_ls] at hR_ls_len ⊢
              omega
            obtain ⟨B₂, idx₂, ext₂, heq₂, hlen₂, hget₂⟩ :=
              bDerives_sub B₁ hget₁ hreord_k hreord_len fun s hs => by
                rcases List.mem_append.mp hs with hA₁m | hRm
                · rcases List.mem_append.mp hA₁m with hAm | hc₁m
                  · exact List.mem_append_left _ (List.mem_append_left _ hAm)
                  · exact List.mem_append_right _ hc₁m
                · exact List.mem_append_left _ (List.mem_append_right _ hRm)
            obtain ⟨B₃, ext₃, heq₃, hlen₃, hall₃⟩ :=
              ih B₂ (fun x hx => hsub x (List.mem_cons_of_mem c₁ hx))
                (fun c hc => by
                  obtain ⟨j, hj⟩ := hcl_cur c hc
                  exact ⟨j, ResKBuilder.get_mono heq₂ (ResKBuilder.get_mono heq₁ hj)⟩)
            refine ⟨B₃, ext₁ ++ ext₂ ++ ext₃, ?_, ?_, fun x hx => ?_⟩
            · rw [heq₃, heq₂, heq₁]; simp only [List.append_assoc]
            · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
            · rcases List.mem_cons.mp hx with rfl | hxt
              · exact ⟨idx₂, ResKBuilder.get_mono heq₃ hget₂⟩
              · exact hall₃ x hxt
      obtain ⟨B_mid, ext_m, heq_m, hlen_m, hall_m⟩ := hloop cs₁ B (fun _ h => h) hcl
      have hAR_k : isKDNF (k + 1) (A ++ R_ls) = true :=
        (isKDNF_append_iff A R_ls).mpr ⟨hA, hR_ls_k⟩
      have hmax_xor : (A ++ R_ls).length + (blockVarsList M k l.var).length +
          2 * 2 ^ (blockVarsList M k l.var).length + 2 ≤ maxTerms := by
        rw [List.length_append, blockVarsList_length]
        dsimp only [R_ls] at hR_ls_len ⊢
        omega
      obtain ⟨B_x, idx_x, ext_x, heq_x, hlen_x, hget_x⟩ :=
        derives_xorTermsDNF (blockVarsList M k l.var) l.sign (A ++ R_ls) B_mid
          (by rw [blockVarsList_length]; omega)
          (by rw [blockVarsList_length])
          hAR_k hmax_xor hall_m
      let target := A ++ liftClauseDNF M k (l :: ls)
      have htar_k : isKDNF (k + 1) target = true :=
        (isKDNF_append_iff A _).mpr ⟨hA, isKDNF_liftClauseDNF M k (l :: ls)⟩
      have htar_len : target.length ≤ maxTerms := by
        dsimp only [target]
        rw [List.length_append]
        have hl := liftClauseDNF_length_le M k (l :: ls)
        have hl_exp : (l :: ls).length * 2 ^ (k + 1) = ls.length * 2 ^ (k + 1) + 2 ^ (k + 1) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨B_f, idx_f, ext_f, heq_f, hlen_f, hget_f⟩ :=
        bDerives_sub B_x hget_x htar_k htar_len fun s hs => by
          rcases List.mem_append.mp hs with hAR | hTl
          · rcases List.mem_append.mp hAR with hAm | hRm
              <;> [exact List.mem_append_left _ hAm;
                   exact List.mem_append_right _ (List.mem_append_right _ hRm)]
          · exact List.mem_append_right _ (List.mem_append_left _ hTl)
      refine ⟨B_f, idx_f, ext_m ++ ext_x ++ ext_f, ?_, ?_, hget_f⟩
      · rw [heq_f, heq_x, heq_m]; simp only [List.append_assoc]
      · simp only [List.length_append, List.length_cons, liftConvSteps]
        have hmul : cs₁.length * (liftConvSteps k ls.length + 1) ≤
            2 ^ (k + 1) * (liftConvSteps k ls.length + 1) :=
          Nat.mul_le_mul_right _ hcs₁_len
        rw [blockVarsList_length] at hlen_x
        omega

private theorem pushAllAxioms {N k maxTerms : Nat} {cnf : CNF N} :
    ∀ (cs : CNF N) (B : BoundedBuilder (k + 1) cnf maxTerms),
      (∀ c ∈ cs, c ∈ cnf ∧ c.length ≤ maxTerms) →
      ∃ (B' : BoundedBuilder (k + 1) cnf maxTerms) (ext : List (ResKStep N)),
        B'.b.steps = B.b.steps ++ ext ∧
        ext.length ≤ cs.length ∧
        (∀ c ∈ cs, ∃ idx : Nat, B'.b.derived[idx]? = some (clauseToDNF c))
  | [], B, _ => ⟨B, [], (List.append_nil _).symm, Nat.le_refl 0, fun _ h => by cases h⟩
  | c :: cs, B, hcs => by
      obtain ⟨hc_mem, hc_len⟩ := hcs c List.mem_cons_self
      have hv : (ResKStep.axiomClause c).isValid (k + 1) cnf B.b.derived = true := by
        dsimp only [ResKStep.isValid]
        exact (Bool.and_eq_true _ _).mpr
          ⟨decide_eq_true (Nat.le_add_left 1 k), decide_eq_true hc_mem⟩
      obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ :=
        bDerives_push B (.axiomClause c) hv
          (by dsimp only [ResKStep.dnf, clauseToDNF]; rw [List.length_map]; exact hc_len)
      obtain ⟨B₂, ext₂, heq₂, hlen₂, hall₂⟩ :=
        pushAllAxioms cs B₁ fun x hx => hcs x (List.mem_cons_of_mem c hx)
      refine ⟨B₂, ext₁ ++ ext₂, by rw [heq₂, heq₁, List.append_assoc],
        by rw [List.length_append, List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨idx₁, ResKBuilder.get_mono heq₂ hget₁⟩
      · exact hall₂ x hrest

private theorem elimResolveTerms {N k maxTerms : Nat} {cnf : CNF N}
    (A T_false : ResKDNF N) (hA : isKDNF (k + 1) A = true) :
    ∀ (ts_T : ResKDNF N) (B : BoundedBuilder (k + 1) cnf maxTerms) (idx_T idx_F : Nat),
      (∀ t ∈ ts_T, t.length ≤ k + 1) →
      (∀ t_T ∈ ts_T, ∀ t_F ∈ T_false, ∃ l ∈ t_T, negLit l ∈ t_F) →
      A.length + (k + 1) + ts_T.length ≤ maxTerms →
      B.b.derived[idx_F]? = some (A ++ T_false) →
      B.b.derived[idx_T]? = some (A ++ ts_T) →
      BDerives (k + 1) maxTerms cnf B A (2 * ts_T.length)
  | [], B, idx_T, _, _, _, _, _, hT =>
      ⟨B, idx_T, [], (List.append_nil _).symm, Nat.le_refl 0, by simpa using hT⟩
  | t_T :: rest, B, idx_T, idx_F, hts_len, hconf, hmax, hF, hT => by
      let negs : ResKDNF N := t_T.map (fun l => [negLit l])
      have ht_len : t_T.length ≤ k + 1 := hts_len t_T List.mem_cons_self
      have hnegs_k : isKDNF (k + 1) (A ++ negs) = true :=
        (isKDNF_append_iff A negs).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_add_left 1 k⟩
      have hnegs_len : (A ++ negs).length ≤ maxTerms := by
        dsimp only [negs]; rw [List.length_append, List.length_map]
        rw [List.length_cons] at hmax; omega
      obtain ⟨B₁, idx_N, ext₁, heq₁, hlen₁, hget_N⟩ :=
        bDerives_weaken B hF hnegs_k hnegs_len fun s hs => by
          rcases List.mem_append.mp hs with hAm | hFm
          · exact ⟨s, List.mem_append_left _ hAm, fun _ hl => hl⟩
          · obtain ⟨l, hlt, hneg_in⟩ := hconf t_T List.mem_cons_self s hFm
            exact ⟨[negLit l], List.mem_append_right _ (List.mem_map_of_mem hlt),
              fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hneg_in⟩
      have hrest_k : isKDNF (k + 1) (A ++ rest) = true :=
        (isKDNF_append_iff A rest).mpr ⟨hA, isKDNF_eq_true_iff.mpr fun s hs =>
          hts_len s (List.mem_cons_of_mem t_T hs)⟩
      have hrest_len : (A ++ rest).length ≤ maxTerms := by
        rw [List.length_append]; rw [List.length_cons] at hmax; omega
      obtain ⟨B₂, idx_R, ext₂, heq₂, hlen₂, hget_R⟩ :=
        bDerives_cut B₁ (ResKBuilder.get_mono heq₁ hT) hget_N hrest_k ht_len hrest_len
          (fun s hs => by
            rcases List.mem_append.mp hs with hAm | hcons
            · exact Or.inr (List.mem_append_left _ hAm)
            · rcases List.mem_cons.mp hcons with rfl | hrm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hrm))
          (fun s hs => by
            rcases List.mem_append.mp hs with hAm | hnm
            · exact Or.inr (List.mem_append_left _ hAm)
            · obtain ⟨l, hlt, rfl⟩ := List.mem_map.mp hnm
              exact Or.inl ⟨l, hlt, rfl⟩)
      obtain ⟨B₃, idx_fin, ext₃, heq₃, hlen₃, hget_fin⟩ :=
        elimResolveTerms A T_false hA rest B₂ idx_R idx_F
          (fun s hs => hts_len s (List.mem_cons_of_mem t_T hs))
          (fun t ht => hconf t (List.mem_cons_of_mem t_T ht))
          (by rw [List.length_cons] at hmax; omega)
          (ResKBuilder.get_mono heq₂ (ResKBuilder.get_mono heq₁ hF))
          hget_R
      refine ⟨B₃, idx_fin, ext₁ ++ ext₂ ++ ext₃, ?_, ?_, hget_fin⟩
      · rw [heq₃, heq₂, heq₁]; simp only [List.append_assoc]
      · simp only [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega

private theorem dedupClause_length_le {M : Nat} (C : Clause M) :
    (dedupLits C).length ≤ 2 * M := by
  let U : List (Lit M) :=
    (List.finRange M).map (⟨·, false⟩) ++ (List.finRange M).map (⟨·, true⟩)
  have hsub : ∀ l ∈ dedupLits C, l ∈ U := fun l _ => by
    rcases l with ⟨v, (_ | _)⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange v))
  have hle := nodup_length_le_of_subset (dedupLits C) U (nodup_dedupLits C) hsub
  have hU_len : U.length = 2 * M := by
    dsimp only [U]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange, Nat.two_mul]
  rwa [hU_len] at hle

/-- Per-step `Res(k + 1)` step blowup when simulating a `DAGResProof` of `e3OrdCNF n`. -/
def dagSimStepBound (k : Nat) : Nat :=
  (2 ^ (k + 1)) ^ 3 + liftConvSteps k 3 + 2 * 2 ^ (k + 1) + 4

/-- Explicit constant factor `C_k` in the `O_k(n ^ 5)` `Res(k + 1)` refutation size bound for
`e3OrdXorCNF n k`. -/
def resKSuccRefutConst (k : Nat) : Nat :=
  80 * dagSimStepBound k * (k + 4) * (k + 2) * 2 ^ (k + 1)

private theorem simOrdDAGStep (n k : Nat)
    (prev : List (Clause (ordVarCount n))) (s : DAGResStep (ordVarCount n))
    (B : BoundedBuilder (k + 1) (e3OrdXorCNF n k) ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)))
    (hsv : s.isValid (e3OrdCNF n) prev = true)
    (hprev : ∀ (i : Nat) (C : Clause (ordVarCount n)), GetElem?.getElem? prev i = some C →
      ∃ j : Nat, B.b.derived[j]? = some (liftClauseDNF (ordVarCount n) k (dedupLits C))) :
    BDerives (k + 1) ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) (e3OrdXorCNF n k)
      B (liftClauseDNF (ordVarCount n) k (dedupLits s.clause)) (dagSimStepBound k) := by
  let M := ordVarCount n
  let cnf := e3OrdXorCNF n k
  let maxTerms := (2 * M + 8) * (k + 4) * 2 ^ (k + 1)
  have h2k_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  cases s with
  | axiomClause C =>
      dsimp only [DAGResStep.isValid] at hsv
      have hC_mem : C ∈ e3OrdCNF n := of_decide_eq_true hsv
      have hC3 : C.length ≤ 3 := length_le_three_of_mem_e3OrdCNF hC_mem
      let cs := liftXorClause M k C
      obtain ⟨hcs_len, hcs_w⟩ := liftXorClause_spec M k C
      have hcs_ub : cs.length ≤ (2 ^ (k + 1)) ^ 3 :=
        Nat.le_trans hcs_len (Nat.pow_le_pow_right h2k_pos hC3)
      obtain ⟨B₁, ext₁, heq₁, hlen₁, hall₁⟩ :=
        pushAllAxioms cs B fun c hc => ⟨List.mem_flatMap.mpr ⟨C, hC_mem, hc⟩, by
          rw [hcs_w c hc]
          have h1 : C.length * (k + 1) ≤ 3 * (k + 4) := Nat.mul_le_mul hC3 (by omega)
          have h2 : 3 * (k + 4) * 1 ≤ (2 * M + 8) * (k + 4) * 2 ^ (k + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right (k + 4) (by omega)) h2k_pos
          dsimp only [M] at h2; omega⟩
      have hmax_conv : ([] : ResKDNF (M * (k + 1))).length + C.length * (k + 1 + 2 ^ (k + 1)) +
          (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤ maxTerms := by
        simp only [List.length_nil, Nat.zero_add]
        have h1 : C.length * (k + 1 + 2 ^ (k + 1)) ≤ 3 * (k + 1 + 2 ^ (k + 1)) :=
          Nat.mul_le_mul_right _ hC3
        have h2 : k + 1 + 2 ^ (k + 1) ≤ (k + 2) * 2 ^ (k + 1) := by
          have hk1 : k + 1 ≤ (k + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ h2k_pos
          calc k + 1 + 2 ^ (k + 1)
              ≤ (k + 1) * 2 ^ (k + 1) + 1 * 2 ^ (k + 1) := by rw [Nat.one_mul]; omega
            _ = (k + 2) * 2 ^ (k + 1) := by rw [← Nat.add_mul]
        have h3 : 3 * (k + 1 + 2 ^ (k + 1)) + (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤
            8 * (k + 4) * 2 ^ (k + 1) := by
          have hk3 : k + 1 + 2 ≤ (k + 3) * 2 ^ (k + 1) :=
            Nat.le_trans (by omega : k + 1 + 2 ≤ k + 3)
              (Nat.le_mul_of_pos_right (k + 3) h2k_pos)
          calc 3 * (k + 1 + 2 ^ (k + 1)) + (k + 1) + 2 * 2 ^ (k + 1) + 2
              ≤ 3 * ((k + 2) * 2 ^ (k + 1)) + (k + 3) * 2 ^ (k + 1) + 2 * 2 ^ (k + 1) := by omega
            _ = (3 * (k + 2) + (k + 3) + 2) * 2 ^ (k + 1) := by
                rw [← Nat.mul_assoc 3 (k + 2), ← Nat.add_mul, ← Nat.add_mul]
            _ ≤ (8 * (k + 4)) * 2 ^ (k + 1) :=
                Nat.mul_le_mul_right _ (by omega)
        have h1' : C.length * (k + 1 + 2 ^ (k + 1)) + (k + 1) + 2 * 2 ^ (k + 1) + 2 ≤
            3 * (k + 1 + 2 ^ (k + 1)) + (k + 1) + 2 * 2 ^ (k + 1) + 2 := by omega
        exact Nat.le_trans h1' (Nat.le_trans h3
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 8 ≤ 2 * ordVarCount n + 8))))
      obtain ⟨B₂, idx₂, ext₂, heq₂, hlen₂, hget₂⟩ :=
        derives_liftClauseDNF C [] B₁ (isKDNF_nil _) hmax_conv
          (fun c hc => by obtain ⟨j, hj⟩ := hall₁ c hc; exact ⟨j, by simpa using hj⟩)
      have hget₂' : B₂.b.derived[idx₂]? = some (liftClauseDNF M k C) := by simpa using hget₂
      have hded_len : (liftClauseDNF M k (dedupLits C)).length ≤ maxTerms := by
        refine Nat.le_trans (liftClauseDNF_length_le M k (dedupLits C)) ?_
        have hd := dedupClause_length_le C
        calc (dedupLits C).length * 2 ^ (k + 1)
            ≤ (2 * M + 8) * (1 * 2 ^ (k + 1)) :=
              Nat.mul_le_mul (by omega) (by rw [Nat.one_mul])
          _ ≤ (2 * M + 8) * ((k + 4) * 2 ^ (k + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = maxTerms := (Nat.mul_assoc _ _ _).symm
      obtain ⟨B₃, idx₃, ext₃, heq₃, hlen₃, hget₃⟩ :=
        bDerives_sub B₂ hget₂' (isKDNF_liftClauseDNF M k (dedupLits C)) hded_len
          (fun s hs => by
            obtain ⟨l, hlC, hst⟩ := List.mem_flatMap.mp hs
            exact List.mem_flatMap.mpr ⟨l, mem_dedupLits.mpr hlC, hst⟩)
      refine ⟨B₃, idx₃, ext₁ ++ ext₂ ++ ext₃, ?_, ?_, hget₃⟩
      · rw [heq₃, heq₂, heq₁]; simp only [List.append_assoc]
      · simp only [List.length_append, dagSimStepBound]
        have hm := liftConvSteps_mono k hC3
        dsimp only [cs] at hlen₁ hcs_ub
        omega
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hsv
      cases hg : prev[idx]? with
      | none => rw [hg] at hsv; cases hsv
      | some c₀ =>
          rw [hg] at hsv
          obtain ⟨j₀, hj₀⟩ := hprev idx c₀ hg
          have hded_len : (liftClauseDNF M k (dedupLits c)).length ≤ maxTerms := by
            refine Nat.le_trans (liftClauseDNF_length_le M k (dedupLits c)) ?_
            have hd := dedupClause_length_le c
            calc (dedupLits c).length * 2 ^ (k + 1)
                ≤ (2 * M + 8) * (1 * 2 ^ (k + 1)) :=
                  Nat.mul_le_mul (by omega) (by rw [Nat.one_mul])
              _ ≤ (2 * M + 8) * ((k + 4) * 2 ^ (k + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
              _ = maxTerms := (Nat.mul_assoc _ _ _).symm
          obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ :=
            bDerives_sub B hj₀ (isKDNF_liftClauseDNF M k (dedupLits c)) hded_len
              (fun s hs => by
                obtain ⟨l, hlc₀, hst⟩ := List.mem_flatMap.mp hs
                have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hsv l (mem_dedupLits.mp hlc₀))
                exact List.mem_flatMap.mpr ⟨l, mem_dedupLits.mpr hlc, hst⟩)
          exact ⟨B₁, idx₁, ext₁, heq₁,
            Nat.le_trans hlen₁ (by dsimp only [dagSimStepBound]; omega), hget₁⟩
  | resolve u iL iR c =>
      dsimp only [DAGResStep.isValid] at hsv
      cases hL : prev[iL]? with
      | none => rw [hL] at hsv; cases hsv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hsv; cases hsv
          | some cR =>
              rw [hL, hR] at hsv
              simp only [Bool.and_eq_true] at hsv
              obtain ⟨⟨⟨_, _⟩, hallL⟩, hallR⟩ := hsv
              obtain ⟨jL, hjL⟩ := hprev iL cL hL
              obtain ⟨jR, hjR⟩ := hprev iR cR hR
              let A := liftClauseDNF M k (dedupLits c)
              let T_true := xorTermsDNF (blockVarsList M k u) true
              let T_false := xorTermsDNF (blockVarsList M k u) false
              have hA_k : isKDNF (k + 1) A = true := isKDNF_liftClauseDNF M k (dedupLits c)
              have hA_len : A.length ≤ 2 * M * 2 ^ (k + 1) :=
                Nat.le_trans (liftClauseDNF_length_le M k (dedupLits c))
                  (Nat.mul_le_mul_right _ (dedupClause_length_le c))
              obtain ⟨hTT_len, hTT_w⟩ := xorTermsDNF_spec (blockVarsList M k u) true
              obtain ⟨hTF_len, _⟩ := xorTermsDNF_spec (blockVarsList M k u) false
              rw [blockVarsList_length] at hTT_len hTT_w hTF_len
              have hmax_AT : A.length + (k + 1) + T_true.length ≤ maxTerms := by
                have hk1 : k + 1 ≤ (k + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ h2k_pos
                dsimp only [A, T_true] at hA_len hTT_len ⊢
                calc (liftClauseDNF M k (dedupLits c)).length + (k + 1) +
                      (xorTermsDNF (blockVarsList M k u) true).length
                    ≤ 2 * M * 2 ^ (k + 1) + (k + 1) * 2 ^ (k + 1) + 1 * 2 ^ (k + 1) := by omega
                  _ = (2 * M + (k + 1) + 1) * 2 ^ (k + 1) := by rw [← Nat.add_mul, ← Nat.add_mul]
                  _ ≤ ((2 * M + 8) * (k + 4)) * 2 ^ (k + 1) :=
                      Nat.mul_le_mul_right _ (by
                        calc 2 * M + (k + 1) + 1 ≤ (2 * M + 8) + (k + 3) := by omega
                          _ ≤ (2 * M + 8) * 1 + (2 * M + 8) * (k + 3) :=
                              Nat.add_le_add (by rw [Nat.mul_one])
                                (Nat.le_mul_of_pos_left _ (by omega))
                          _ = (2 * M + 8) * (k + 4) := by rw [← Nat.mul_add]; congr 1; omega)
              obtain ⟨B₁, idx_AT, ext₁, heq₁, hlen₁, hget_AT⟩ :=
                bDerives_sub B hjL
                  ((isKDNF_append_iff A T_true).mpr
                    ⟨hA_k, isKDNF_xorTermsDNF (by rw [blockVarsList_length]) true⟩)
                  (by
                    rw [List.length_append]
                    exact Nat.le_trans (by omega : A.length + T_true.length ≤ A.length + (k + 1) + T_true.length)
                      hmax_AT)
                  (fun s hs => by
                    obtain ⟨l, hlcL, hst⟩ := List.mem_flatMap.mp hs
                    rcases (Bool.or_eq_true _ _).mp
                        (List.all_eq_true.mp hallL l (mem_dedupLits.mp hlcL)) with hp | hc
                    · obtain rfl := of_decide_eq_true hp
                      exact List.mem_append_right _ hst
                    · exact List.mem_append_left _
                        (List.mem_flatMap.mpr ⟨l, mem_dedupLits.mpr (of_decide_eq_true hc), hst⟩))
              have hmax_AF : (A ++ T_false).length ≤ maxTerms := by
                rw [List.length_append]
                dsimp only [A, T_false] at hA_len hTF_len ⊢
                calc (liftClauseDNF M k (dedupLits c)).length +
                      (xorTermsDNF (blockVarsList M k u) false).length
                    ≤ 2 * M * 2 ^ (k + 1) + 1 * 2 ^ (k + 1) := by omega
                  _ = (2 * M + 1) * 2 ^ (k + 1) := by rw [← Nat.add_mul]
                  _ ≤ ((2 * M + 8) * (k + 4)) * 2 ^ (k + 1) :=
                      Nat.mul_le_mul_right _
                        (Nat.le_trans (by omega : 2 * M + 1 ≤ 2 * M + 8)
                          (Nat.le_mul_of_pos_right _ (by omega)))
              obtain ⟨B₂, idx_AF, ext₂, heq₂, hlen₂, hget_AF⟩ :=
                bDerives_sub B₁ (ResKBuilder.get_mono heq₁ hjR)
                  ((isKDNF_append_iff A T_false).mpr
                    ⟨hA_k, isKDNF_xorTermsDNF (by rw [blockVarsList_length]) false⟩)
                  hmax_AF
                  (fun s hs => by
                    obtain ⟨l, hlcR, hst⟩ := List.mem_flatMap.mp hs
                    rcases (Bool.or_eq_true _ _).mp
                        (List.all_eq_true.mp hallR l (mem_dedupLits.mp hlcR)) with hp | hc
                    · obtain rfl := of_decide_eq_true hp
                      exact List.mem_append_right _ hst
                    · exact List.mem_append_left _
                        (List.mem_flatMap.mpr ⟨l, mem_dedupLits.mpr (of_decide_eq_true hc), hst⟩))
              have hblk_ne : blockVarsList M k u ≠ [] := by
                intro hemp
                have := congrArg List.length hemp
                rw [blockVarsList_length] at this
                simp at this
              obtain ⟨B₃, idx_fin, ext₃, heq₃, hlen₃, hget_fin⟩ :=
                elimResolveTerms A T_false hA_k T_true B₂ idx_AT idx_AF
                  (fun t ht => by rw [hTT_w t ht])
                  (fun t_T htT t_F htF =>
                    opposite_xorTermsDNF_conflict _ hblk_ne (by decide) htT htF)
                  hmax_AT
                  hget_AF
                  (ResKBuilder.get_mono heq₂ hget_AT)
              refine ⟨B₃, idx_fin, ext₁ ++ ext₂ ++ ext₃, ?_, ?_, hget_fin⟩
              · rw [heq₃, heq₂, heq₁]; simp only [List.append_assoc]
              · simp only [List.length_append, dagSimStepBound]
                have hmul : 2 * T_true.length ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 hTT_len
                dsimp only [T_true] at hlen₃ hmul
                omega

private theorem ordXorSizeAlgebra (n k L S D : Nat)
    (hD_pos : 1 ≤ D)
    (hL : L ≤ 3 * n ^ 3 + 2 * n ^ 2 + 4 * n)
    (hS : S ≤ L * D + 1) :
    S * (((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2) + 1) + 1 ≤
      (80 * D * (k + 4) * (k + 2) * 2 ^ (k + 1)) * (n + 2) ^ 5 := by
  let N2 := n + 2
  have h2k_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hL_ub : L ≤ 9 * N2 ^ 3 := by
    have hn_le : n ≤ N2 := by dsimp only [N2]; omega
    have h1 : 3 * n ^ 3 ≤ 3 * N2 ^ 3 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hn_le 3)
    have h2 : 2 * n ^ 2 ≤ 2 * N2 ^ 3 :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.pow_le_pow_left hn_le 2)
        (Nat.pow_le_pow_right (by dsimp only [N2]; omega) (by decide : 2 ≤ 3)))
    have h3 : 4 * n ≤ 4 * N2 ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.le_trans hn_le (Nat.le_self_pow (by decide : 3 ≠ 0) N2))
    omega
  have hS_ub : S ≤ 10 * D * N2 ^ 3 := by
    have hN2_3 : 1 ≤ N2 ^ 3 := Nat.one_le_pow 3 N2 (by dsimp only [N2]; omega)
    have h1 : L * D ≤ 9 * (D * N2 ^ 3) := by
      calc L * D ≤ (9 * N2 ^ 3) * D := Nat.mul_le_mul_right D hL_ub
        _ = 9 * (D * N2 ^ 3) := by ring
    have h2 : 1 ≤ D * N2 ^ 3 := Nat.mul_le_mul hD_pos hN2_3
    have h10 : 10 * D * N2 ^ 3 = 9 * (D * N2 ^ 3) + D * N2 ^ 3 := by ring
    omega
  have hM_ub : 2 * ordVarCount n + 8 ≤ 6 * N2 ^ 2 := by
    dsimp only [ordVarCount, N2]
    have hnn : n * (n + 1) = n * n + n := Nat.mul_add_one n n
    have hp2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have hline_ub : ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2) + 1 ≤
      7 * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2 := by
    have h1 : ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2) ≤
        6 * ((k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2) := by
      calc ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2)
          = (2 * ordVarCount n + 8) * ((k + 4) * 2 ^ (k + 1) * (k + 2)) := by ring
        _ ≤ (6 * N2 ^ 2) * ((k + 4) * 2 ^ (k + 1) * (k + 2)) := Nat.mul_le_mul_right _ hM_ub
        _ = 6 * ((k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2) := by ring
    have hk4_pos : 1 ≤ k + 4 := by omega
    have hk2_pos : 1 ≤ k + 2 := by omega
    have hN2_pos : 1 ≤ N2 ^ 2 := Nat.one_le_pow 2 N2 (by dsimp only [N2]; omega)
    have h2 : 1 ≤ (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hk4_pos hk2_pos) h2k_pos) hN2_pos
    have h7 : 7 * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2 =
        6 * ((k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2) +
          (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2 := by ring
    omega
  have hprod : S * (((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2) + 1) ≤
      70 * (D * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 5) := by
    calc S * (((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) * (k + 2) + 1)
        ≤ (10 * D * N2 ^ 3) * (7 * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 2) :=
          Nat.mul_le_mul hS_ub hline_ub
      _ = 70 * (D * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 5) := by ring
  have h1_ub : 1 ≤ D * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 5 :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD_pos (by omega : 0 < k + 4)) (by omega : 0 < k + 2))
        h2k_pos)
      (Nat.pow_pos (by dsimp only [N2]; omega))
  have h80 : (80 * D * (k + 4) * (k + 2) * 2 ^ (k + 1)) * N2 ^ 5 =
      70 * (D * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 5) +
      10 * (D * (k + 4) * (k + 2) * 2 ^ (k + 1) * N2 ^ 5) := by ring
  dsimp only [N2] at hprod h1_ub h80
  omega

/-- **Polynomial-Size `O_k(n ^ 5)` `Res(k + 1)` Refutation of `e3OrdXorCNF n k`:**
For every `n ≥ 1` and every `k : Nat`, `e3OrdXorCNF n k` admits a `Res(k + 1)` refutation of
symbol size at most `resKSuccRefutConst k * (n + 2) ^ 5`. -/
theorem e3OrdXorCNF_resKSucc_poly_refutation (n k : Nat) (hn : 1 ≤ n) :
    ∃ π : ResKProof (k + 1) (e3OrdXorCNF n k),
      π.symbolSize ≤ resKSuccRefutConst k * (n + 2) ^ 5 := by
  obtain ⟨δ, hδ_sz⟩ := e3OrdCNF_dagRes_poly_refutation n hn
  have hsim_all : ∀ (ss : List (DAGResStep (ordVarCount n))) (prev : List (Clause (ordVarCount n)))
      (B : BoundedBuilder (k + 1) (e3OrdXorCNF n k)
        ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1))),
      dagStepsValid (e3OrdCNF n) prev ss = true →
      (∀ (i : Nat) (C : Clause (ordVarCount n)), GetElem?.getElem? prev i = some C →
        ∃ j : Nat, B.b.derived[j]? = some (liftClauseDNF (ordVarCount n) k (dedupLits C))) →
      ∃ (B' : BoundedBuilder (k + 1) (e3OrdXorCNF n k)
          ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)))
        (ext : List (ResKStep (ordVarCount n * (k + 1)))),
        B'.b.steps = B.b.steps ++ ext ∧
        ext.length ≤ ss.length * dagSimStepBound k ∧
        (∀ (i : Nat) (C : Clause (ordVarCount n)),
          GetElem?.getElem? (prev ++ ss.map DAGResStep.clause) i = some C →
          ∃ j : Nat, B'.b.derived[j]? = some (liftClauseDNF (ordVarCount n) k (dedupLits C))) := by
    intro ss
    induction ss with
    | nil =>
        intro prev B _ hprev
        exact ⟨B, [], (List.append_nil _).symm, Nat.zero_le _, by simpa using hprev⟩
    | cons s ss ih =>
        intro prev B hv hprev
        obtain ⟨hsv, hss⟩ := (Bool.and_eq_true _ _).mp hv
        obtain ⟨B₁, idx₁, ext₁, heq₁, hlen₁, hget₁⟩ := simOrdDAGStep n k prev s B hsv hprev
        have hprev₁ : ∀ (i : Nat) (C : Clause (ordVarCount n)),
            GetElem?.getElem? (prev ++ [s.clause]) i = some C →
            ∃ j : Nat, B₁.b.derived[j]? = some (liftClauseDNF (ordVarCount n) k (dedupLits C)) := by
          intro i C hi
          by_cases hlt : i < prev.length
          · rw [List.getElem?_append_left hlt] at hi
            obtain ⟨j, hj⟩ := hprev i C hi
            exact ⟨j, ResKBuilder.get_mono heq₁ hj⟩
          · obtain ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hi
            rw [List.length_append, List.length_singleton] at hlt'
            have hieq : i = prev.length := by omega
            subst hieq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at hi
            injection hi with hCeq; subst hCeq
            exact ⟨idx₁, hget₁⟩
        obtain ⟨B₂, ext₂, heq₂, hlen₂, hall₂⟩ := ih (prev ++ [s.clause]) B₁ hss hprev₁
        refine ⟨B₂, ext₁ ++ ext₂, by rw [heq₂, heq₁, List.append_assoc],
          by rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
        simpa [List.append_assoc] using hall₂
  let B₀ : BoundedBuilder (k + 1) (e3OrdXorCNF n k)
      ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) :=
    { b := ResKBuilder.empty (k + 1) (e3OrdXorCNF n k)
      terms_le := fun _ h => by cases h }
  obtain ⟨B_sim, ext_sim, heq_sim, hlen_sim, hall_sim⟩ :=
    hsim_all δ.steps [] B₀ δ.valid (fun _ _ h => by simp at h)
  have hlast_mem : [] ∈ δ.steps.map DAGResStep.clause := by
    rw [← δ.last_nil]
    exact List.mem_map_of_mem (List.getLast_mem δ.nonempty)
  obtain ⟨i_nil, hi_nil⟩ := List.mem_iff_getElem?.mp hlast_mem
  obtain ⟨j_nil, hj_nil⟩ := hall_sim i_nil [] (by simpa using hi_nil)
  have hj_empty : B_sim.b.derived[j_nil]? = some [] := by
    simpa [dedupLits, liftClauseDNF] using hj_nil
  have hw_nil : (ResKStep.weaken j_nil []).isValid (k + 1) (e3OrdXorCNF n k) B_sim.b.derived = true := by
    dsimp only [ResKStep.isValid]; rw [hj_empty]; rfl
  obtain ⟨⟨b_end, _⟩, heq_end, _, _⟩ := B_sim.b.push (.weaken j_nil []) hw_nil
  let B_end : BoundedBuilder (k + 1) (e3OrdXorCNF n k)
      ((2 * ordVarCount n + 8) * (k + 4) * 2 ^ (k + 1)) :=
    { b := b_end
      terms_le := fun x hx => by
        rw [heq_end] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact B_sim.terms_le x h1
        · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le _ }
  have hne_end : B_end.b.steps ≠ [] := by
    dsimp only [B_end]
    rw [heq_end]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast_end : (B_end.b.steps.getLast hne_end).dnf = [] := by
    have hget : b_end.steps.getLast hne_end = ResKStep.weaken j_nil [] := by
      have heq_b : b_end.steps = B_sim.b.steps ++ [ResKStep.weaken j_nil []] := heq_end
      have hcon : (B_sim.b.steps ++ [ResKStep.weaken j_nil []]).getLast
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
          ResKStep.weaken j_nil [] := List.getLast_concat
      simp only [heq_b, hcon]
    change (b_end.steps.getLast hne_end).dnf = []
    rw [hget]
    rfl
  refine ⟨B_end.b.toProof hne_end hlast_end, ?_⟩
  have hS_le : B_end.b.steps.length ≤ δ.steps.length * dagSimStepBound k + 1 := by
    dsimp only [B_end]
    rw [heq_end, List.length_append, List.length_singleton]
    have hsim_len : B_sim.b.steps.length ≤ δ.steps.length * dagSimStepBound k := by
      dsimp only [B₀, ResKBuilder.empty] at heq_sim
      rw [heq_sim, List.nil_append]
      exact hlen_sim
    exact Nat.succ_le_succ hsim_len
  have hds_pos : 1 ≤ dagSimStepBound k := by dsimp only [dagSimStepBound]; omega
  have hsym := resKStepsSymbolSize_of_bounded B_end
  exact Nat.le_trans (Nat.succ_le_succ hsym)
    (ordXorSizeAlgebra n k δ.steps.length B_end.b.steps.length (dagSimStepBound k) hds_pos hδ_sz hS_le)

/-! ### Part 3C: Exponential `Res(k)` Lower Bound on `e3OrdXorCNF n k` via `k`-DNF Switching -/

private theorem varBlock_blockVar_eq (M k : Nat) (u : Fin M) (j : Fin (k + 1)) :
    varBlock (blockVar M k u j) = u := by
  apply Fin.ext
  dsimp only [varBlock, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem varCoord_blockVar_eq (M k : Nat) (u : Fin M) (j : Fin (k + 1)) :
    varCoord (blockVar M k u j) = j := by
  apply Fin.ext
  dsimp only [varCoord, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem restrictedOutcomesFrom_elem_len (M k : Nat) :
    ∀ (rem : Nat) {ω : List (SingleBlockOutcome k)},
      ω ∈ restrictedOutcomesFrom M k (fun _ => none) rem → ω.length = rem
  | 0, ω, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | rem + 1, ω, h => by
      dsimp only [restrictedOutcomesFrom] at h
      obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨ω', hω', rfl⟩ := List.mem_map.mp hmap
      simp [restrictedOutcomesFrom_elem_len M k rem hω']

private def parNonStarAux {k : Nat} (o : SingleBlockOutcome k) : List (Fin (k + 1)) → Bool
  | [] => false
  | j :: js =>
      if j = o.1 then parNonStarAux o js
      else bne (o.2.getD j.val false) (parNonStarAux o js)

/-- Non-star XOR parity of block `u` under block outcome list `ω`. -/
def parBlock {k : Nat} (ω : List (SingleBlockOutcome k)) (u : Nat) : Bool :=
  match GetElem?.getElem? ω u with
  | some o => parNonStarAux o (List.finRange (k + 1))
  | none => false

/-- Project a literal `L : Lit (M * (k + 1))` onto its base block `varBlock L.var : Fin M`,
twisting its polarity by `parBlock ω`. -/
def projXorLit {M k : Nat} (ω : List (SingleBlockOutcome k)) (L : Lit (M * (k + 1))) : Lit M :=
  ⟨varBlock L.var, bne L.sign (parBlock ω (varBlock L.var).val)⟩

private theorem xorBlockClauses_filter_of_unsat {M k : Nat}
    {ω : List (SingleBlockOutcome k)} {u : Fin M} {o : SingleBlockOutcome k}
    (hωu : GetElem?.getElem? ω u.val = some o) :
    ∀ (js : List (Fin (k + 1))), js ≠ [] → js.Nodup →
      ∀ (sgn : Bool) {c : Clause (M * (k + 1))},
        c ∈ xorBlockClauses (js.map (blockVar M k u)) sgn →
        c.any (litSatBy (outcomeToRes M k ω)) = false →
        if o.1 ∈ js then
          c.filter (fun L => !(litKilledBy (outcomeToRes M k ω) L)) =
            [⟨blockVar M k u o.1, bne sgn (parNonStarAux o js)⟩]
        else
          c.filter (fun L => !(litKilledBy (outcomeToRes M k ω) L)) = [] ∧
          parNonStarAux o js = !sgn
  | [], hne, _, _, _, _, _ => False.elim (hne rfl)
  | [j], _, _, sgn, c, hc, hns => by
      simp only [List.map_cons, List.map_nil, xorBlockClauses] at hc
      obtain rfl := List.mem_singleton.mp hc
      have hρ : outcomeToRes M k ω (blockVar M k u j) = evalSingleOutcome o j := by
        dsimp only [outcomeToRes]; rw [varBlock_blockVar_eq, hωu, varCoord_blockVar_eq]
      by_cases hjo : j = o.1
      · have hmem : o.1 ∈ [o.1] := List.mem_cons_self
        have hp_one : parNonStarAux o [o.1] = false := by simp [parNonStarAux]
        have hnk : litKilledBy (outcomeToRes M k ω) ⟨blockVar M k u o.1, sgn⟩ = false := by
          rw [← hjo]; dsimp only [litKilledBy]; rw [hρ]; simp [evalSingleOutcome, hjo]
        rw [hjo]
        simp only [hmem, ↓reduceIte, hp_one, List.filter_cons, hnk, Bool.not_false, List.filter_nil]
        cases sgn <;> rfl
      · have hnin : o.1 ∉ [j] := fun hm => hjo (List.mem_singleton.mp hm).symm
        have hp_one : parNonStarAux o [j] = bne (o.2.getD j.val false) false := by
          simp [parNonStarAux, hjo]
        have hsat_f : litSatBy (outcomeToRes M k ω) ⟨blockVar M k u j, sgn⟩ = false := by
          simpa [List.any_cons] using hns
        have hev_j : evalSingleOutcome o j = some (o.2.getD j.val false) := by
          dsimp only [evalSingleOutcome]; simp only [hjo, ↓reduceIte]
        have hbit : o.2.getD j.val false = !sgn := by
          dsimp only [litSatBy] at hsat_f
          rw [hρ, hev_j] at hsat_f
          cases hb0 : o.2.getD j.val false <;> cases sgn <;> simp_all
        have hkill : litKilledBy (outcomeToRes M k ω) ⟨blockVar M k u j, sgn⟩ = true := by
          dsimp only [litKilledBy]; rw [hρ, hev_j, hbit]; cases sgn <;> rfl
        simp only [hnin, ↓reduceIte, hp_one, hbit, List.filter_cons, hkill, Bool.not_true,
          Bool.false_eq_true, List.filter_nil, true_and]
        cases sgn <;> rfl
  | j :: j₂ :: js', _, hnd, sgn, c, hc, hns => by
      obtain ⟨hj_nin, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, xorBlockClauses] at hc
      have hex_b : ∃ (b : Bool) (c' : Clause (M * (k + 1))),
          c = ⟨blockVar M k u j, b⟩ :: c' ∧
          c' ∈ xorBlockClauses ((j₂ :: js').map (blockVar M k u)) (if b then sgn else !sgn) := by
        rcases List.mem_append.mp hc with hL | hR
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hL
          exact ⟨true, c', rfl, by simpa using hc'⟩
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hR
          exact ⟨false, c', rfl, by simpa using hc'⟩
      obtain ⟨b, c', rfl, hc'⟩ := hex_b
      rw [List.any_cons, Bool.or_eq_false_iff] at hns
      obtain ⟨hs_hd, hs_tl⟩ := hns
      have ih := xorBlockClauses_filter_of_unsat hωu (j₂ :: js') (List.cons_ne_nil _ _) hnd_tl
        (if b then sgn else !sgn) hc' hs_tl
      have hρ : outcomeToRes M k ω (blockVar M k u j) = evalSingleOutcome o j := by
        dsimp only [outcomeToRes]; rw [varBlock_blockVar_eq, hωu, varCoord_blockVar_eq]
      by_cases hjo : j = o.1
      · have hnin_tl : o.1 ∉ j₂ :: js' := hjo ▸ hj_nin
        simp only [hnin_tl, ↓reduceIte] at ih
        have hmem_all : o.1 ∈ o.1 :: j₂ :: js' := List.mem_cons_self
        have hp_cons : parNonStarAux o (o.1 :: j₂ :: js') = parNonStarAux o (j₂ :: js') := by
          dsimp only [parNonStarAux]; simp only [↓reduceIte]
        have hnk : litKilledBy (outcomeToRes M k ω) ⟨blockVar M k u o.1, b⟩ = false := by
          rw [← hjo]; dsimp only [litKilledBy]; rw [hρ]; simp [evalSingleOutcome, hjo]
        rw [hjo]
        simp only [hmem_all, ↓reduceIte, hp_cons, List.filter_cons, hnk, Bool.not_false,
          ih.1, ih.2]
        cases b <;> cases sgn <;> rfl
      · have hev_j : evalSingleOutcome o j = some (o.2.getD j.val false) := by
          dsimp only [evalSingleOutcome]; simp only [hjo, ↓reduceIte]
        have hbit : o.2.getD j.val false = !b := by
          dsimp only [litSatBy] at hs_hd
          rw [hρ, hev_j] at hs_hd
          cases hb0 : o.2.getD j.val false <;> cases b <;> simp_all
        have hkill : litKilledBy (outcomeToRes M k ω) ⟨blockVar M k u j, b⟩ = true := by
          dsimp only [litKilledBy]; rw [hρ, hev_j, hbit]; cases b <;> rfl
        have hp_cons : parNonStarAux o (j :: j₂ :: js') =
            bne (!b) (parNonStarAux o (j₂ :: js')) := by
          dsimp only [parNonStarAux]; simp only [hjo, ↓reduceIte, hbit]
        rw [List.filter_cons, hkill]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hin_tl : o.1 ∈ j₂ :: js'
        · have hin_all : o.1 ∈ j :: j₂ :: js' := List.mem_cons_of_mem j hin_tl
          simp only [hin_tl, ↓reduceIte] at ih
          simp only [hin_all, ↓reduceIte]
          rw [ih, hp_cons]
          cases b <;> cases sgn <;> cases parNonStarAux o (j₂ :: js') <;> rfl
        · have hnin_all : o.1 ∉ j :: j₂ :: js' := fun hm => by
            rcases List.mem_cons.mp hm with heq | htl
            · exact hjo heq.symm
            · exact hin_tl htl
          simp only [hin_tl, ↓reduceIte] at ih
          simp only [hnin_all, ↓reduceIte]
          rw [ih.1, hp_cons, ih.2]
          refine ⟨rfl, ?_⟩
          cases b <;> cases sgn <;> rfl

private theorem applyResClause_liftXorClause {M k : Nat}
    {ω : List (SingleBlockOutcome k)} (hω_len : ω.length = M) :
    ∀ (C : Clause M) {c c' : Clause (M * (k + 1))},
      c ∈ liftXorClause M k C →
      applyResClause (outcomeToRes M k ω) c = some c' →
      c'.length = C.length ∧ c'.map (projXorLit ω) = C
  | [], c, c', hc, hrc => by
      obtain rfl := List.mem_singleton.mp hc
      dsimp only [applyResClause] at hrc
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        Option.some.injEq] at hrc
      subst hrc
      exact ⟨rfl, rfl⟩
  | l :: ls, c, c', hc, hrc => by
      let ρ := outcomeToRes M k ω
      obtain ⟨c₁, hc₁, hmap⟩ := List.mem_flatMap.mp hc
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hmap
      dsimp only [applyResClause] at hrc
      by_cases hany : (c₁ ++ c₂).any (litSatBy ρ) = true
      · rw [ite_eq_left_iff.mpr fun hn => absurd hany hn] at hrc; cases hrc
      · have hany_f : (c₁ ++ c₂).any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hany
        rw [hany_f] at hrc
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc
        subst hrc
        rw [List.any_append, Bool.or_eq_false_iff] at hany_f
        obtain ⟨hs1, hs2⟩ := hany_f
        have hrc₂ : applyResClause ρ c₂ = some (c₂.filter (fun L => !(litKilledBy ρ L))) := by
          dsimp only [applyResClause, ρ]; rw [hs2]; rfl
        obtain ⟨hlen₂, hmap₂⟩ := applyResClause_liftXorClause hω_len ls hc₂ hrc₂
        have hu_lt : l.var.val < ω.length := hω_len ▸ l.var.isLt
        let o := ω[l.var.val]'hu_lt
        have hωu : GetElem?.getElem? ω l.var.val = some o := List.getElem?_eq_getElem hu_lt
        have hjs_ne : List.finRange (k + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this
        have hflt₁ := xorBlockClauses_filter_of_unsat hωu (List.finRange (k + 1)) hjs_ne
          (List.nodup_finRange (k + 1)) l.sign hc₁ hs1
        simp only [List.mem_finRange o.1, ↓reduceIte] at hflt₁
        rw [List.filter_append, hflt₁, List.singleton_append, List.length_cons, List.length_cons,
          hlen₂, List.map_cons, hmap₂]
        refine ⟨rfl, congrArg (· :: ls) ?_⟩
        dsimp only [projXorLit, parBlock]
        rw [varBlock_blockVar_eq, hωu]
        rcases l with ⟨u, sgn⟩
        dsimp only
        congr 1
        cases sgn <;> cases parNonStarAux o (List.finRange (k + 1)) <;> rfl

private theorem clauseWidth_filter_map_le {A B : Nat} (p : Lit A → Bool) (f : Lit A → Lit B)
    (D : Clause A) : clauseWidth ((D.filter p).map f) ≤ clauseWidth D := by
  dsimp only [clauseWidth]
  have hsub : ∀ y ∈ dedupLits ((D.filter p).map f), y ∈ (dedupLits D).map f := by
    intro y hy
    obtain ⟨x, hx_flt, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hy)
    exact List.mem_map_of_mem (mem_dedupLits.mpr (List.mem_filter.mp hx_flt).1)
  calc (dedupLits ((D.filter p).map f)).length
      ≤ ((dedupLits D).map f).length :=
        nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
    _ = (dedupLits D).length := List.length_map _

private structure OrdWidthTrace (n W : Nat) where
  steps : List (DAGResStep (ordVarCount n))
  valid : dagStepsValid (e3OrdCNF n) [] steps = true
  width_le : dagStepsWidth steps ≤ W

private theorem dagStepsValid_append_ord {n : Nat} :
    ∀ (prev : List (Clause (ordVarCount n))) (s₁ s₂ : List (DAGResStep (ordVarCount n))),
      dagStepsValid (e3OrdCNF n) prev (s₁ ++ s₂) =
        (dagStepsValid (e3OrdCNF n) prev s₁ &&
          dagStepsValid (e3OrdCNF n) (prev ++ s₁.map DAGResStep.clause) s₂)
  | _, [], _ => by simp [dagStepsValid]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [dagStepsValid_append_ord (prev ++ [s.clause]) ss s₂, List.append_assoc]
      rfl

private theorem ordTrace_push {n W : Nat} (tr : OrdWidthTrace n W)
    (s : DAGResStep (ordVarCount n))
    (hv : s.isValid (e3OrdCNF n) (tr.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ W) :
    ∃ (tr' : OrdWidthTrace n W) (idx : Nat),
      (∃ ext, tr'.steps = tr.steps ++ ext) ∧
      GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some s.clause := by
  let tr' : OrdWidthTrace n W :=
    { steps := tr.steps ++ [s]
      valid := by
        rw [dagStepsValid_append_ord, List.nil_append, Bool.and_eq_true]
        exact ⟨tr.valid, by dsimp only [dagStepsValid]; rw [hv]; rfl⟩
      width_le := dagStepsWidth_le_of_all fun st hst => by
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr.width_le
        · obtain rfl := List.mem_singleton.mp h2; exact hw }
  refine ⟨tr', tr.steps.length, ⟨[s], rfl⟩, ?_⟩
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

private theorem ordTrace_mono {n W : Nat} {tr₁ tr₂ : OrdWidthTrace n W}
    (hext : ∃ ext, tr₂.steps = tr₁.steps ++ ext) {idx : Nat} {E : Clause (ordVarCount n)}
    (hget : GetElem?.getElem? (tr₁.steps.map DAGResStep.clause) idx = some E) :
    GetElem?.getElem? (tr₂.steps.map DAGResStep.clause) idx = some E := by
  obtain ⟨ext, heq⟩ := hext
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  rw [heq, List.map_append, List.getElem?_append_left hlt]
  exact hget

private theorem projectRestrictedDAGProof {n k : Nat}
    {ω : List (SingleBlockOutcome k)} (hω_len : ω.length = ordVarCount n)
    (δ_res : DAGResProof (applyResCNF (outcomeToRes (ordVarCount n) k ω) (e3OrdXorCNF n k))) :
    ∃ δ_ord : DAGResProof (e3OrdCNF n), δ_ord.width ≤ δ_res.width := by
  let M := ordVarCount n
  let ρ := outcomeToRes M k ω
  let W := δ_res.width
  let projC : Clause (M * (k + 1)) → Clause M := fun D =>
    (D.filter (fun L => !(litKilledBy ρ L))).map (projXorLit ω)
  have hstep : ∀ (ss : List (DAGResStep (M * (k + 1)))) (prev : List (Clause (M * (k + 1))))
      (tr : OrdWidthTrace n W),
      (∀ s ∈ ss, clauseWidth s.clause ≤ W) →
      dagStepsValid (applyResCNF ρ (e3OrdXorCNF n k)) prev ss = true →
      (∀ D ∈ prev, D.any (litSatBy ρ) = true ∨
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some (projC D)) →
      ∃ tr' : OrdWidthTrace n W,
        (∃ ext, tr'.steps = tr.steps ++ ext) ∧
        (∀ D ∈ prev ++ ss.map DAGResStep.clause, D.any (litSatBy ρ) = true ∨
          ∃ idx : Nat,
            GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some (projC D)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev tr _ _ hprev
        exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, by simpa using hprev⟩
    | cons s ss ih =>
        intro prev tr hw_all hv hprev
        obtain ⟨hsv, hss⟩ := (Bool.and_eq_true _ _).mp hv
        have hw_s : clauseWidth (projC s.clause) ≤ W :=
          Nat.le_trans (clauseWidth_filter_map_le _ _ s.clause) (hw_all s List.mem_cons_self)
        have hone : ∃ tr₁ : OrdWidthTrace n W,
            (∃ ext₁, tr₁.steps = tr.steps ++ ext₁) ∧
            (s.clause.any (litSatBy ρ) = true ∨
              ∃ idx : Nat,
                GetElem?.getElem? (tr₁.steps.map DAGResStep.clause) idx =
                  some (projC s.clause)) := by
          by_cases hsat_D : s.clause.any (litSatBy ρ) = true
          · exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, Or.inl hsat_D⟩
          · have hsat_Df : s.clause.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hsat_D
            cases s with
            | axiomClause c' =>
                dsimp only [DAGResStep.isValid] at hsv
                have hc'_mem : c' ∈ applyResCNF ρ (e3OrdXorCNF n k) := of_decide_eq_true hsv
                obtain ⟨c, hc_xor, hrc⟩ := List.mem_filterMap.mp hc'_mem
                obtain ⟨C, hC_ord, hc_lift⟩ := List.mem_flatMap.mp hc_xor
                obtain ⟨_, hmap_C⟩ := applyResClause_liftXorClause hω_len C hc_lift hrc
                have hc'_nk : c'.filter (fun L => !(litKilledBy ρ L)) = c' := by
                  dsimp only [applyResClause] at hrc
                  by_cases ha : c.any (litSatBy ρ) = true
                  · rw [ite_eq_left_iff.mpr fun hn => absurd ha hn] at hrc; cases hrc
                  · have haf : c.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr ha
                    rw [haf] at hrc
                    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc
                    subst hrc
                    exact List.filter_filter.trans (List.filter_congr fun L _ => by simp)
                have hproj_eq : projC c' = C := by
                  dsimp only [projC]; rw [hc'_nk]; exact hmap_C
                have hax_v : (DAGResStep.axiomClause (projC c')).isValid (e3OrdCNF n)
                    (tr.steps.map DAGResStep.clause) = true := by
                  dsimp only [DAGResStep.isValid]; rw [hproj_eq]; exact decide_eq_true hC_ord
                obtain ⟨tr₁, idx₁, e₁, hg₁⟩ := ordTrace_push tr (.axiomClause (projC c')) hax_v hw_s
                exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
            | weaken idx D =>
                dsimp only [DAGResStep.isValid] at hsv
                cases hg : prev[idx]? with
                | none => rw [hg] at hsv; cases hsv
                | some D₀ =>
                    rw [hg] at hsv
                    rcases hprev D₀ (List.mem_of_getElem? hg) with hD₀_sat | ⟨idx₀, hj₀⟩
                    · obtain ⟨L, hLD₀, hLsat⟩ := List.any_eq_true.mp hD₀_sat
                      have hLD : L ∈ D := of_decide_eq_true (List.all_eq_true.mp hsv L hLD₀)
                      exact False.elim (hsat_D (List.any_eq_true.mpr ⟨L, hLD, hLsat⟩))
                    · have hw_v : (DAGResStep.weaken idx₀ (projC D)).isValid (e3OrdCNF n)
                          (tr.steps.map DAGResStep.clause) = true := by
                        dsimp only [DAGResStep.isValid]
                        rw [hj₀, List.all_eq_true]
                        intro lt' hlt'
                        obtain ⟨L, hL_flt, rfl⟩ := List.mem_map.mp hlt'
                        obtain ⟨hLD₀, hnk⟩ := List.mem_filter.mp hL_flt
                        have hLD : L ∈ D := of_decide_eq_true (List.all_eq_true.mp hsv L hLD₀)
                        exact decide_eq_true (List.mem_map_of_mem (List.mem_filter.mpr ⟨hLD, hnk⟩))
                      obtain ⟨tr₁, idx₁, e₁, hg₁⟩ := ordTrace_push tr (.weaken idx₀ (projC D)) hw_v hw_s
                      exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
            | resolve v iL iR D =>
                dsimp only [DAGResStep.isValid] at hsv
                cases hL : prev[iL]? with
                | none => rw [hL] at hsv; cases hsv
                | some D_L =>
                    cases hR : prev[iR]? with
                    | none => rw [hL, hR] at hsv; cases hsv
                    | some D_R =>
                        rw [hL, hR] at hsv
                        simp only [Bool.and_eq_true] at hsv
                        obtain ⟨⟨⟨hvL_d, hvR_d⟩, hallL⟩, hallR⟩ := hsv
                        have hvL := of_decide_eq_true hvL_d
                        have hvR := of_decide_eq_true hvR_d
                        cases hρv : ρ v with
                        | some b =>
                            cases b with
                            | true =>
                                have hDR_nsat : D_R.any (litSatBy ρ) = false :=
                                  Bool.eq_false_iff.mpr fun ht => by
                                    obtain ⟨L, hLR, hLs⟩ := List.any_eq_true.mp ht
                                    rcases (Bool.or_eq_true _ _).mp
                                        (List.all_eq_true.mp hallR L hLR) with hp | hD
                                    · obtain rfl := of_decide_eq_true hp
                                      dsimp only [litSatBy] at hLs; rw [hρv] at hLs; cases hLs
                                    · exact hsat_D (List.any_eq_true.mpr
                                        ⟨L, of_decide_eq_true hD, hLs⟩)
                                rcases hprev D_R (List.mem_of_getElem? hR) with hsatR | ⟨idxR, hjR⟩
                                · rw [hDR_nsat] at hsatR; cases hsatR
                                · have hw_v : (DAGResStep.weaken idxR (projC D)).isValid (e3OrdCNF n)
                                      (tr.steps.map DAGResStep.clause) = true := by
                                    dsimp only [DAGResStep.isValid]; rw [hjR, List.all_eq_true]
                                    intro lt' hlt'
                                    obtain ⟨L, hL_flt, rfl⟩ := List.mem_map.mp hlt'
                                    obtain ⟨hLR, hnk⟩ := List.mem_filter.mp hL_flt
                                    rcases (Bool.or_eq_true _ _).mp
                                        (List.all_eq_true.mp hallR L hLR) with hp | hD
                                    · obtain rfl := of_decide_eq_true hp
                                      dsimp only [litKilledBy] at hnk; rw [hρv] at hnk; cases hnk
                                    · exact decide_eq_true (List.mem_map_of_mem
                                        (List.mem_filter.mpr ⟨of_decide_eq_true hD, hnk⟩))
                                  obtain ⟨tr₁, idx₁, e₁, hg₁⟩ :=
                                    ordTrace_push tr (.weaken idxR (projC D)) hw_v hw_s
                                  exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
                            | false =>
                                have hDL_nsat : D_L.any (litSatBy ρ) = false :=
                                  Bool.eq_false_iff.mpr fun ht => by
                                    obtain ⟨L, hLL, hLs⟩ := List.any_eq_true.mp ht
                                    rcases (Bool.or_eq_true _ _).mp
                                        (List.all_eq_true.mp hallL L hLL) with hp | hD
                                    · obtain rfl := of_decide_eq_true hp
                                      dsimp only [litSatBy] at hLs; rw [hρv] at hLs; cases hLs
                                    · exact hsat_D (List.any_eq_true.mpr
                                        ⟨L, of_decide_eq_true hD, hLs⟩)
                                rcases hprev D_L (List.mem_of_getElem? hL) with hsatL | ⟨idxL, hjL⟩
                                · rw [hDL_nsat] at hsatL; cases hsatL
                                · have hw_v : (DAGResStep.weaken idxL (projC D)).isValid (e3OrdCNF n)
                                      (tr.steps.map DAGResStep.clause) = true := by
                                    dsimp only [DAGResStep.isValid]; rw [hjL, List.all_eq_true]
                                    intro lt' hlt'
                                    obtain ⟨L, hL_flt, rfl⟩ := List.mem_map.mp hlt'
                                    obtain ⟨hLL, hnk⟩ := List.mem_filter.mp hL_flt
                                    rcases (Bool.or_eq_true _ _).mp
                                        (List.all_eq_true.mp hallL L hLL) with hp | hD
                                    · obtain rfl := of_decide_eq_true hp
                                      dsimp only [litKilledBy] at hnk; rw [hρv] at hnk; cases hnk
                                    · exact decide_eq_true (List.mem_map_of_mem
                                        (List.mem_filter.mpr ⟨of_decide_eq_true hD, hnk⟩))
                                  obtain ⟨tr₁, idx₁, e₁, hg₁⟩ :=
                                    ordTrace_push tr (.weaken idxL (projC D)) hw_v hw_s
                                  exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
                        | none =>
                            have hDL_nsat : D_L.any (litSatBy ρ) = false :=
                              Bool.eq_false_iff.mpr fun ht => by
                                obtain ⟨L, hLL, hLs⟩ := List.any_eq_true.mp ht
                                rcases (Bool.or_eq_true _ _).mp
                                    (List.all_eq_true.mp hallL L hLL) with hp | hD
                                · obtain rfl := of_decide_eq_true hp
                                  dsimp only [litSatBy] at hLs; rw [hρv] at hLs; cases hLs
                                · exact hsat_D (List.any_eq_true.mpr
                                    ⟨L, of_decide_eq_true hD, hLs⟩)
                            have hDR_nsat : D_R.any (litSatBy ρ) = false :=
                              Bool.eq_false_iff.mpr fun ht => by
                                obtain ⟨L, hLR, hLs⟩ := List.any_eq_true.mp ht
                                rcases (Bool.or_eq_true _ _).mp
                                    (List.all_eq_true.mp hallR L hLR) with hp | hD
                                · obtain rfl := of_decide_eq_true hp
                                  dsimp only [litSatBy] at hLs; rw [hρv] at hLs; cases hLs
                                · exact hsat_D (List.any_eq_true.mpr
                                    ⟨L, of_decide_eq_true hD, hLs⟩)
                            rcases hprev D_L (List.mem_of_getElem? hL) with hsatL | ⟨idxL, hjL⟩
                            · rw [hDL_nsat] at hsatL; cases hsatL
                            · rcases hprev D_R (List.mem_of_getElem? hR) with hsatR | ⟨idxR, hjR⟩
                              · rw [hDR_nsat] at hsatR; cases hsatR
                              · let u := varBlock v
                                have hvL_flt : ⟨v, true⟩ ∈ D_L.filter (fun L => !(litKilledBy ρ L)) :=
                                  List.mem_filter.mpr ⟨hvL, by dsimp only [litKilledBy]; rw [hρv]; rfl⟩
                                have hvR_flt : ⟨v, false⟩ ∈ D_R.filter (fun L => !(litKilledBy ρ L)) :=
                                  List.mem_filter.mpr ⟨hvR, by dsimp only [litKilledBy]; rw [hρv]; rfl⟩
                                have hsub_side : ∀ (D_S : Clause (M * (k + 1))) (bS : Bool),
                                    D_S.all (fun x => decide (x = ⟨v, bS⟩) || decide (x ∈ D)) = true →
                                    (projC D_S).all (fun x =>
                                      decide (x = ⟨u, bne bS (parBlock ω u.val)⟩) ||
                                        decide (x ∈ projC D)) = true := by
                                  intro D_S bS hallS
                                  rw [List.all_eq_true]
                                  intro lt' hlt'
                                  obtain ⟨L, hLf, rfl⟩ := List.mem_map.mp hlt'
                                  obtain ⟨hLS, hnk⟩ := List.mem_filter.mp hLf
                                  rcases (Bool.or_eq_true _ _).mp
                                      (List.all_eq_true.mp hallS L hLS) with hpv | hD
                                  · obtain rfl := of_decide_eq_true hpv
                                    exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
                                  · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true
                                      (List.mem_map_of_mem
                                        (List.mem_filter.mpr ⟨of_decide_eq_true hD, hnk⟩))))
                                cases hp : parBlock ω u.val with
                                | false =>
                                    have hres_v : (DAGResStep.resolve u idxL idxR (projC D)).isValid
                                        (e3OrdCNF n) (tr.steps.map DAGResStep.clause) = true := by
                                      dsimp only [DAGResStep.isValid]; rw [hjL, hjR]
                                      refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
                                        ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
                                      · refine decide_eq_true (List.mem_map.mpr ⟨⟨v, true⟩, hvL_flt, ?_⟩)
                                        dsimp only [projXorLit, u]; rw [hp]; rfl
                                      · refine decide_eq_true (List.mem_map.mpr ⟨⟨v, false⟩, hvR_flt, ?_⟩)
                                        dsimp only [projXorLit, u]; rw [hp]; rfl
                                      · simpa [hp] using hsub_side D_L true hallL
                                      · simpa [hp] using hsub_side D_R false hallR
                                    obtain ⟨tr₁, idx₁, e₁, hg₁⟩ :=
                                      ordTrace_push tr (.resolve u idxL idxR (projC D)) hres_v hw_s
                                    exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
                                | true =>
                                    have hres_v : (DAGResStep.resolve u idxR idxL (projC D)).isValid
                                        (e3OrdCNF n) (tr.steps.map DAGResStep.clause) = true := by
                                      dsimp only [DAGResStep.isValid]; rw [hjR, hjL]
                                      refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
                                        ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
                                      · refine decide_eq_true (List.mem_map.mpr ⟨⟨v, false⟩, hvR_flt, ?_⟩)
                                        dsimp only [projXorLit, u]; rw [hp]; rfl
                                      · refine decide_eq_true (List.mem_map.mpr ⟨⟨v, true⟩, hvL_flt, ?_⟩)
                                        dsimp only [projXorLit, u]; rw [hp]; rfl
                                      · simpa [hp] using hsub_side D_R false hallR
                                      · simpa [hp] using hsub_side D_L true hallL
                                    obtain ⟨tr₁, idx₁, e₁, hg₁⟩ :=
                                      ordTrace_push tr (.resolve u idxR idxL (projC D)) hres_v hw_s
                                    exact ⟨tr₁, e₁, Or.inr ⟨idx₁, hg₁⟩⟩
        obtain ⟨tr₁, ⟨ext₁, hext₁⟩, hs_out⟩ := hone
        have hprev₁ : ∀ D ∈ prev ++ [s.clause], D.any (litSatBy ρ) = true ∨
            ∃ idx : Nat, GetElem?.getElem? (tr₁.steps.map DAGResStep.clause) idx = some (projC D) := by
          intro D hD
          rcases List.mem_append.mp hD with hp | hs1
          · rcases hprev D hp with hsat | ⟨idx, hj⟩
            · exact Or.inl hsat
            · exact Or.inr ⟨idx, ordTrace_mono ⟨ext₁, hext₁⟩ hj⟩
          · obtain rfl := List.mem_singleton.mp hs1
            exact hs_out
        obtain ⟨tr₂, ⟨ext₂, hext₂⟩, hall₂⟩ :=
          ih (prev ++ [s.clause]) tr₁
            (fun x hx => hw_all x (List.mem_cons_of_mem s hx)) hss hprev₁
        exact ⟨tr₂, ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩,
          by simpa [List.append_assoc] using hall₂⟩
  let tr₀ : OrdWidthTrace n W := ⟨[], rfl, Nat.zero_le W⟩
  obtain ⟨tr_f, _, hall_f⟩ := hstep δ_res.steps [] tr₀
    (fun s hs => clauseWidth_le_dagStepsWidth hs)
    δ_res.valid (fun _ h => by cases h)
  have hnil_mem : ([] : Clause (M * (k + 1))) ∈ [] ++ δ_res.steps.map DAGResStep.clause := by
    rw [List.nil_append, ← δ_res.last_nil]
    exact List.mem_map_of_mem (List.getLast_mem δ_res.nonempty)
  rcases hall_f [] hnil_mem with hsat_nil | ⟨idx_nil, hj_nil⟩
  · cases hsat_nil
  · have hj_empty : GetElem?.getElem? (tr_f.steps.map DAGResStep.clause) idx_nil = some [] := by
      simpa [projC] using hj_nil
    have hw_nil : (DAGResStep.weaken idx_nil []).isValid (e3OrdCNF n)
        (tr_f.steps.map DAGResStep.clause) = true := by
      dsimp only [DAGResStep.isValid]; rw [hj_empty]; rfl
    let steps_end := tr_f.steps ++ [DAGResStep.weaken idx_nil []]
    have hvalid_end : dagStepsValid (e3OrdCNF n) [] steps_end = true := by
      rw [dagStepsValid_append_ord, List.nil_append, Bool.and_eq_true]
      exact ⟨tr_f.valid, by dsimp only [dagStepsValid]; rw [hw_nil]; rfl⟩
    have hw_end : dagStepsWidth steps_end ≤ W :=
      dagStepsWidth_le_of_all fun st hst => by
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr_f.width_le
        · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le W
    have hne : steps_end ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast : (steps_end.getLast hne).clause = [] := by
      have hl : (tr_f.steps ++ [DAGResStep.weaken idx_nil []]).getLast hne =
          DAGResStep.weaken idx_nil [] := List.getLast_concat
      simp only [steps_end, hl, DAGResStep.clause]
    exact ⟨⟨steps_end, hvalid_end, hne, hlast⟩, hw_end⟩

/-- **Unconditional Exponential `Res(k)` Lower Bound on `(k + 1)`-XOR Lifted Ordering Principle:**
For every `k : Nat`, every `n ≥ 24 * (resKSwitchConst k k + 1)`, and every `Res(k)` refutation
`π : ResKProof k (e3OrdXorCNF n k)`, `2 ^ (n / (24 * (resKSwitchConst k k + 1))) < π.symbolSize`. -/
theorem resK_lifted_pebbling_exp_lb (k n : Nat)
    (hn : 24 * (resKSwitchConst k k + 1) ≤ n)
    (π : ResKProof k (e3OrdXorCNF n k)) :
    2 ^ (n / (24 * (resKSwitchConst k k + 1))) < π.symbolSize := by
  let K := 24 * (resKSwitchConst k k + 1)
  let s := n / K
  if hgt : 2 ^ s < π.symbolSize then
    exact hgt
  else
    exfalso
    have hle_sz : π.symbolSize ≤ 2 ^ s := Nat.le_of_not_lt hgt
    have hlt_lines : (π.steps.map ResKStep.dnf).length < 2 ^ s := by
      rw [List.length_map]
      exact Nat.lt_of_lt_of_le π.lineCount_lt_symbolSize hle_sz
    let M := ordVarCount n
    obtain ⟨ω, hω_mem, hω_good⟩ :=
      resK_switching_family_exists_good_outcome M k s (π.steps.map ResKStep.dnf)
        (fun F hF => by
          obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hF
          exact π.step_isKDNF hst)
        hlt_lines
    let ρ := outcomeToRes M k ω
    let H := resKSwitchConst k k * s
    have hDT : ∀ st ∈ π.steps, ∃ T : ResKDT (M * (k + 1)),
        T.height ≤ H ∧ ∀ a : Assignment (M * (k + 1)), T.eval a = (applyResDNF ρ st.dnf).eval a := by
      intro st hst
      exact exists_dt_of_hasDTBool H (hω_good st.dnf (List.mem_map_of_mem hst))
    obtain ⟨δ_res, hδ_res_w⟩ := resK_dt_height_to_dagRes_width ρ H π hDT
    have hω_len : ω.length = M := restrictedOutcomesFrom_elem_len M k M hω_mem
    have hcnf_w : cnfWidth (applyResCNF ρ (e3OrdXorCNF n k)) ≤ 3 := by
      refine cnfWidth_le_of_all fun c' hc' => ?_
      obtain ⟨c, hc_xor, hrc⟩ := List.mem_filterMap.mp hc'
      obtain ⟨C, hC_ord, hc_lift⟩ := List.mem_flatMap.mp hc_xor
      obtain ⟨hlen_c', _⟩ := applyResClause_liftXorClause hω_len C hc_lift hrc
      exact Nat.le_trans (length_dedupLits_le c')
        (hlen_c' ▸ length_le_three_of_mem_e3OrdCNF hC_ord)
    obtain ⟨δ_ord, hδ_ord_w⟩ := projectRestrictedDAGProof hω_len δ_res
    have hn6 : 6 ≤ n := by omega
    have hw_lb : n / 6 ≤ δ_ord.width := e3OrdCNF_dagRes_width_lb n hn6 δ_ord
    have hw_ub : δ_ord.width ≤ max 3 (3 * H) :=
      Nat.le_trans hδ_ord_w (Nat.le_trans hδ_res_w (Nat.max_le.mpr
        ⟨Nat.le_trans hcnf_w (Nat.le_max_left _ _), Nat.le_max_right _ _⟩))
    have hs_ge1 : 1 ≤ s := by
      dsimp only [s]
      exact (Nat.le_div_iff_mul_le (by dsimp only [K]; omega)).mpr (by rw [Nat.one_mul]; exact hn)
    have hKs_le : K * s ≤ n := Nat.mul_div_le n K
    have h3H_lt : 3 * H < n / 6 := by
      dsimp only [H, K] at hKs_le ⊢
      have h1 : 6 * (3 * (resKSwitchConst k k * s) + 1) ≤
          24 * (resKSwitchConst k k + 1) * s := by
        calc 6 * (3 * (resKSwitchConst k k * s) + 1)
            = 18 * resKSwitchConst k k * s + 6 := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
          _ ≤ 24 * resKSwitchConst k k * s + 24 * s :=
                Nat.add_le_add
                  (Nat.mul_le_mul_right s (Nat.mul_le_mul_right _ (by decide)))
                  (by omega)
          _ = 24 * (resKSwitchConst k k + 1) * s := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have h2 : 6 * (3 * (resKSwitchConst k k * s) + 1) ≤ n := Nat.le_trans h1 hKs_le
      omega
    have h3_lt : 3 < n / 6 := by omega
    have hmax_lt : max 3 (3 * H) < n / 6 := Nat.max_lt.mpr ⟨h3_lt, h3H_lt⟩
    omega

/-! ## Section 4: Strict Infinite `Res(k)` Hierarchy & Constant-Depth Frege Separations -/

private theorem exists_poly_le_two_pow (C D : Nat) :
    ∃ t : Nat, 1 ≤ t ∧ C * t ^ D ≤ 2 ^ t := by
  let m := C + D + 4
  let t := 2 ^ m
  have ht1 : 1 ≤ t := Nat.one_le_pow m 2 (by decide)
  refine ⟨t, ht1, ?_⟩
  have hsq_ge4 : ∀ k : Nat, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        let u := k + 4
        have hu4 : 4 ≤ u := by dsimp only [u]; omega
        have hlin : 2 * u + 1 ≤ u * u := by
          have h4u : 4 * u ≤ u * u := Nat.mul_le_mul_right u hu4
          omega
        calc (u + 1) * (u + 1)
            = u * u + (2 * u + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ ≤ u * u + u * u := Nat.add_le_add_left hlin _
          _ = 2 * (u * u) := (Nat.two_mul _).symm
          _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (u + 1) := by rw [Nat.pow_succ 2 u, Nat.mul_comm]
  have hself_le : ∀ c : Nat, c ≤ 2 ^ c := by
    intro c
    induction c with
    | zero => exact Nat.zero_le 1
    | succ c ih =>
        have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
        rw [Nat.pow_succ]; omega
  have hsq : m * m ≤ 2 ^ m := hsq_ge4 (C + D)
  have hexp_le : C + m * D ≤ 2 ^ m := by
    have h1 : C + m * D ≤ m * m := by
      calc C + m * D ≤ m + m * D := Nat.add_le_add_right (by dsimp only [m]; omega) _
        _ = m * (1 + D) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ m * m := Nat.mul_le_mul_left m (by dsimp only [m]; omega)
    exact Nat.le_trans h1 hsq
  calc C * t ^ D
      ≤ 2 ^ C * (2 ^ m) ^ D := Nat.mul_le_mul_right _ (hself_le C)
    _ = 2 ^ C * 2 ^ (m * D) := by rw [Nat.pow_mul]
    _ = 2 ^ (C + m * D) := (Nat.pow_add 2 C (m * D)).symm
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hexp_le

/-- **`Res(k)` Does NOT `p`-Simulate `Res(k + 1)` for Any `k : Nat`:**
Every level `k` fails to polynomially simulate level `k + 1`, witnessed unconditionally on
`e3OrdXorCNF n k`. -/
theorem resK_not_p_simulates_succ (k : Nat) :
    ¬ PSimulates (resKSystem k) (resKSystem (k + 1)) := by
  rintro ⟨c, deg, hsim⟩
  let K := 24 * (resKSwitchConst k k + 1)
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  let A_pi := resKSuccRefutConst k
  let A_cnf := 8 * (k + 1) * (2 ^ (k + 1)) ^ 3
  let A_var := 2 * (k + 1)
  let B_base := A_pi + A_cnf + A_var + 2
  let D_tot := 5 * deg
  let C_tot := c * (B_base * (K + 2) ^ 5) ^ deg
  obtain ⟨t, ht1, hpoly⟩ := exists_poly_le_two_pow C_tot D_tot
  let n := K * t
  have hn_ge_K : K ≤ n := by
    dsimp only [n]
    exact Nat.le_mul_of_pos_right K ht1
  have hn1 : 1 ≤ n := Nat.le_trans hK1 hn_ge_K
  obtain ⟨π_succ, hπ_succ⟩ := e3OrdXorCNF_resKSucc_poly_refutation n k hn1
  obtain ⟨π_k, hπ_k⟩ := hsim π_succ
  dsimp only [resKSystem] at hπ_k
  have hlb : 2 ^ t < π_k.symbolSize := by
    have hdiv : n / K = t := by
      dsimp only [n]
      rw [Nat.mul_comm K t, Nat.mul_div_cancel _ hK1]
    have hraw := resK_lifted_pebbling_exp_lb k n hn_ge_K π_k
    rwa [hdiv] at hraw
  let N2 := n + 2
  have hN2_ge1 : 1 ≤ N2 := by dsimp only [N2]; omega
  have hN2_ub : N2 ≤ (K + 2) * t := by
    dsimp only [N2, n]
    rw [Nat.add_mul]
    have h2t : 2 ≤ 2 * t := Nat.le_mul_of_pos_right 2 ht1
    omega
  have h1_5 : 1 ≤ N2 ^ 5 := Nat.one_le_pow 5 N2 hN2_ge1
  have hc_5 : cnfSize (e3OrdXorCNF n k) ≤ A_cnf * N2 ^ 5 :=
    Nat.le_trans (cnfSize_e3OrdXorCNF_le n k)
      (Nat.mul_le_mul_left A_cnf (Nat.pow_le_pow_right hN2_ge1 (by decide : 3 ≤ 5)))
  have hv_5 : ordVarCount n * (k + 1) ≤ A_var * N2 ^ 5 := by
    have hM2 : ordVarCount n ≤ 2 * N2 ^ 2 := by
      dsimp only [ordVarCount, N2]
      have hnn : n * (n + 1) = n * n + n := Nat.mul_add_one n n
      have hp2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    calc ordVarCount n * (k + 1)
        ≤ (2 * N2 ^ 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) hM2
      _ = A_var * N2 ^ 2 := by dsimp only [A_var]; ac_rfl
      _ ≤ A_var * N2 ^ 5 :=
          Nat.mul_le_mul_left A_var (Nat.pow_le_pow_right hN2_ge1 (by decide : 2 ≤ 5))
  have h2_5 : 2 ≤ 2 * N2 ^ 5 := by omega
  have hsum_ub : π_succ.symbolSize + cnfSize (e3OrdXorCNF n k) +
      ordVarCount n * (k + 1) + 2 ≤ B_base * N2 ^ 5 := by
    calc π_succ.symbolSize + cnfSize (e3OrdXorCNF n k) + ordVarCount n * (k + 1) + 2
        ≤ A_pi * N2 ^ 5 + A_cnf * N2 ^ 5 + A_var * N2 ^ 5 + 2 * N2 ^ 5 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hπ_succ hc_5) hv_5) h2_5
      _ = B_base * N2 ^ 5 := by
          dsimp only [B_base]
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  have hbase_t : B_base * N2 ^ 5 ≤ (B_base * (K + 2) ^ 5) * t ^ 5 := by
    calc B_base * N2 ^ 5
        ≤ B_base * ((K + 2) * t) ^ 5 := Nat.mul_le_mul_left B_base (Nat.pow_le_pow_left hN2_ub 5)
      _ = (B_base * (K + 2) ^ 5) * t ^ 5 := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hub : π_k.symbolSize ≤ 2 ^ t := by
    calc π_k.symbolSize
        ≤ c * (π_succ.symbolSize + cnfSize (e3OrdXorCNF n k) +
            ordVarCount n * (k + 1) + 2) ^ deg := hπ_k
      _ ≤ c * ((B_base * (K + 2) ^ 5) * t ^ 5) ^ deg :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_trans hsum_ub hbase_t) deg)
      _ = C_tot * t ^ D_tot := by
          dsimp only [C_tot, D_tot]
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ 2 ^ t := hpoly
  omega

/-- **Segerlind–Buss–Impagliazzo Strict Infinite `k`-DNF Hierarchy (`Res(k) ⊊_p Res(k + 1)`):**
For every `k ≥ 1`, `Res(k + 1)` polynomially simulates `Res(k)` while `Res(k)` does NOT
polynomially simulate `Res(k + 1)`. -/
theorem resK_strictly_p_dominated_by_succ (k : Nat) (_hk : 1 ≤ k) :
    PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) (resKSystem (k + 1)) :=
  ⟨resK_p_simulates_in_succ k, resK_not_p_simulates_succ k⟩

/-- **Strict Separation `Res(k) ⊊_p AC⁰`-Frege:**
For every `k ≥ 1` and depth `d ≥ 1`, depth-`d` `AC⁰`-Frege polynomially simulates `Res(k)` while
`Res(k)` does NOT polynomially simulate depth-`d` `AC⁰`-Frege. -/
theorem resK_strictly_p_dominated_by_ac0Frege (k d : Nat) (_hk : 1 ≤ k) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) (ac0PKFregeSystem d) :=
  ⟨resK_p_simulates_in_ac0Frege k d hd, fun hrev =>
    resK_not_p_simulates_succ k (PSimulates.trans hrev (resK_p_simulates_in_ac0Frege (k + 1) d hd))⟩

/-- **Strict Separation `Res(k) ⊊_p TC⁰`-Frege:**
For every `k ≥ 1` and depth `d ≥ 1`, depth-`d` `TC⁰`-Frege polynomially simulates `Res(k)` while
`Res(k)` does NOT polynomially simulate depth-`d` `TC⁰`-Frege. -/
theorem resK_strictly_p_dominated_by_tc0Frege (k d : Nat) (_hk : 1 ≤ k) (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) (tc0PKFregeSystem d) :=
  ⟨resK_p_simulates_in_tc0Frege k d hd, fun hrev =>
    resK_not_p_simulates_succ k (PSimulates.trans hrev (resK_p_simulates_in_tc0Frege (k + 1) d hd))⟩

/-- **Strict Separation `Res(k) ⊊_p Frege` (`PK`):**
For every `k ≥ 1`, unrestricted propositional Frege (`PK`) polynomially simulates `Res(k)` while
`Res(k)` does NOT polynomially simulate Frege. -/
theorem resK_strictly_p_dominated_by_frege (k : Nat) (_hk : 1 ≤ k) :
    PSimulates pkFregeSystem (resKSystem k) ∧
    ¬ PSimulates (resKSystem k) pkFregeSystem :=
  ⟨resK_p_simulates_in_frege k, fun hrev =>
    resK_not_p_simulates_succ k (PSimulates.trans hrev (resK_p_simulates_in_frege (k + 1)))⟩

end PNP.ResKSwitchingAndSeparations

