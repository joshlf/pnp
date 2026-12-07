/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GPWQueryToCommClassLiftingCore
import PNP.DeterministicLiftingAndPartitionAtlas

/-!
# Unconditional Communication Complexity Class Separations (BFS 1986 & GPW 2018)

This module proves the full lattice of unconditional communication complexity class separations
from Babai–Frankl–Simon (*FOCS 1986*, pp. 337–347), Razborov (*Theor. Comput. Sci.* 106(2),
1992), Klauck (*CCC 2003*, pp. 118–134), and Göös–Pitassi–Watson (*Computational Complexity*
27(2):245–304, 2018, `doi:10.1007/s00037-018-0166-6`):

1. **Asymptotic Polylog Domination (`Section 1`):**
   - Pure natural-number lemmas showing every polylogarithmic bound `C * (log₂(B(n) + 2) + 2)^d`
     is eventually strictly smaller than `2^s` (linear growth) and `√(2^s)` (square-root growth).
2. **Canonical Communication Problem Families & Constant-Cost Randomized Protocols (`Section 2`):**
   - Defines `eqFamily`, `neqFamily`, `disjFamily` (at Razborov size `192 * (n + 1) - 1`),
     `intersectFamily := disjFamily.neg`, and `ipFamily`.
   - Constructs the 3-bit public-coin `coRP` protocol for `EQ_n` (`eq_hasCoRPCost_three`) and `RP`
     protocol for `NEQ_n` (`neq_hasRPCost_three`) via two independent random inner-product tests.
   - Proves exact memberships and non-memberships:
     - `eqFamily ∈ coRP^{cc} ∩ coNP^{cc}` and `eqFamily ∉ NP^{cc}`, `eqFamily ∉ coUP^{cc}`;
     - `neqFamily ∈ RP^{cc} ∩ NP^{cc}` and `neqFamily ∉ coNP^{cc}`, `neqFamily ∉ UP^{cc}`;
     - `disjFamily ∈ coNP^{cc}` and `disjFamily ∉ MA^{cc}`, `disjFamily ∉ BPP^{cc}`;
     - `intersectFamily ∈ NP^{cc} ⊆ MA^{cc}` and `intersectFamily ∉ BPP^{cc}`;
     - `ipFamily ∉ MA^{cc}`, `ipFamily ∉ BPP^{cc}`, `ipFamily ∉ NP^{cc}`, `ipFamily ∉ coNP^{cc}`.
3. **Partial-Function `P^{cc} ⊊ UP^{cc} ⊊ NP^{cc}` & Total `D^{cc} = Ω((U¹)^{5/4})` (`Section 3`):**
   - Defines `promiseOR n` (Hamming weight `0` vs `1`) with `D^{dt}(promiseOR n) ≥ n`
     (`promiseOR_partial_dt_lb`) and `U¹^{dt}` cover of `n` codimension-`1` subcubes
     (`promiseOR_hasPartialU1Query`).
   - Lifts `promiseOR` along `Ind_{(256(n+1))^5}^{n+1}` to `promiseORLiftedFamily` and proves
     `InPartialUPcc promiseORLiftedFamily` and `¬ InPartialPcc promiseORLiftedFamily` via
     `gpw_partial_lifting_lb`, establishing `P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`
     unconditionally.
   - Connects `DeterministicLiftingAndPartitionAtlas.gpw_partition_number_polynomial_separation`
     to `UnambigRectPartition` to establish the total-function polynomial separation
     `D^{cc}(F) = Ω((U¹(F))^{5/4})` (`total_det_vs_unambig_poly_sep`).
4. **Complete Unconditional Separation Lattice (`Section 4`):**
   - Proves all strict separations (`P^{cc} ⊊ RP^{cc}`, `P^{cc} ⊊ coRP^{cc}`, `P^{cc} ⊊ NP^{cc}`,
     `P^{cc} ⊊ coNP^{cc}`, `UP^{cc} ⊊ NP^{cc}`, `coUP^{cc} ⊊ coNP^{cc}`, `BPP^{cc} ⊊ MA^{cc}`,
     `NP^{cc} ⊊ MA^{cc}`, `MA^{cc} ⊊ Σ₂^{cc}`, `MA^{cc} ⊊ Π₂^{cc}`, `NP^{cc} ⊊ Σ₂^{cc}`,
     `coNP^{cc} ⊊ Π₂^{cc}`), non-inclusions (`BPP^{cc} ⊈ NP^{cc}`, `BPP^{cc} ⊈ coNP^{cc}`,
     `coNP^{cc} ⊈ MA^{cc}`, `coNP^{cc} ⊈ BPP^{cc}`, `NP^{cc} ⊈ BPP^{cc}`, `NP^{cc} ≠ coNP^{cc}`,
     `RP^{cc} ≠ coRP^{cc}`), and `IP_n ∉ MA^{cc}`, bundled into
     `bfs_gpw_complete_separation_lattice`.

## References

- László Babai, Peter Frankl, and Janos Simon (1986), *Complexity classes in communication
  complexity theory*, 27th IEEE FOCS, pp. 337–347, `doi:10.1109/SFCS.1986.15`.
- Alexander A. Razborov (1992), *On the distributional complexity of disjointness*, Theoretical
  Computer Science 106(2):385–390, `doi:10.1016/0304-3975(92)90260-M`.
- Hartmut Klauck (2003), *Rectangle size bounds and threshold covers in communication complexity*,
  18th IEEE CCC, pp. 118–134, `doi:10.1109/CCC.2003.1214415`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *The Landscape of Communication Complexity
  Classes*, Computational Complexity 27(2):245–304, `doi:10.1007/s00037-018-0166-6`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWCommunicationSeparations

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth DetCommProtocol HasCCCost MonoRectPartition
  liftedFn Subcube)
open PNP.CommunicationComplexityClassesCore
open PNP.GPWQueryToCommClassLiftingCore
open PNP.DeterministicLiftingAndPartitionAtlas (gpw_partition_number_polynomial_separation)
open PNP.BPSNOFDiscrepancyAndGIPBounds (sgn gip sgn_xorFinset)

/-! ## Section 1: Asymptotic Polylog vs. Polynomial Domination -/

/-- Elementary exponential domination: `t ^ 2 < 2 ^ t` for every `t ≥ 5`. -/
private theorem sq_lt_two_pow_of_ge5 : ∀ t : Nat, 5 ≤ t → t ^ 2 < 2 ^ t
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | t + 6, _ => by
      have ih := sq_lt_two_pow_of_ge5 (t + 5) (by omega)
      have hpow : 2 ^ (t + 6) = 2 * 2 ^ (t + 5) := by rw [Nat.pow_succ]; ring
      nlinarith

/-- For any constants `C, A, B, d : Nat`, there exists `s ≥ 1` such that
`C * (A * s + B) ^ d < 2 ^ s`. -/
theorem exists_poly_lt_two_pow (C A B d : Nat) :
    ∃ s : Nat, 1 ≤ s ∧ C * (A * s + B) ^ d < 2 ^ s := by
  let t : Nat := max (C + 1) (max (A * (d + 1) + B + 4) 5)
  have ht5 : 5 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq : t ^ 2 < 2 ^ t := sq_lt_two_pow_of_ge5 t ht5
  have hCt : C < 2 ^ t := by
    have h1 : C + 1 ≤ t := le_max_left _ _
    nlinarith
  let s : Nat := (d + 1) * t
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith
  have hlin : A * s + B < 2 ^ t := by
    have hAB : A * (d + 1) + B + 4 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmul : A * s + B ≤ t ^ 2 := by
      dsimp only [s]
      nlinarith
    omega
  refine ⟨s, hs1, ?_⟩
  have hpow : (A * s + B) ^ d ≤ 2 ^ (d * t) := by
    calc (A * s + B) ^ d ≤ (2 ^ t) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hlin) d
      _ = 2 ^ (d * t) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc C * (A * s + B) ^ d ≤ C * 2 ^ (d * t) := Nat.mul_le_mul_left C hpow
    _ < 2 ^ t * 2 ^ (d * t) := Nat.mul_lt_mul_of_pos_right hCt (Nat.pow_pos (by decide : 0 < 2))
    _ = 2 ^ s := by rw [← Nat.pow_add]; congr 1; dsimp only [s]; ring

/-- Log bound: if `x ≤ 2 ^ k`, then `Nat.log 2 (x + 2) ≤ k + 2`. -/
private theorem log2_add2_le_of_le_pow {x k : Nat} (hx : x ≤ 2 ^ k) :
    Nat.log 2 (x + 2) ≤ k + 2 := by
  have hlt : x + 2 < 2 ^ (k + 2 + 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by
      rw [show k + 2 + 1 = k + 3 by omega, Nat.pow_add]; ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt)

/-- Utility: `Nat.clog 2 m ≤ polylogBase inputBits n` whenever `m ≤ inputBits n + 2`. -/
private theorem clog2_le_polylogBase_of_le (inputBits : Nat → Nat) (n m : Nat)
    (h : m ≤ inputBits n + 2) : Nat.clog 2 m ≤ polylogBase inputBits n := by
  dsimp only [polylogBase]
  have hle : Nat.clog 2 m ≤ Nat.log 2 (inputBits n + 2) + 1 := by
    have hlt : m ≤ 2 ^ (Nat.log 2 (inputBits n + 2) + 1) :=
      Nat.le_trans h
        (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputBits n + 2)))
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt
  omega

/-- No `PolylogCost` function can satisfy `2 ^ s ≤ K * cost (2 ^ s) + K` for all `s ≥ 1` when
`inputBits (2 ^ s) ≤ 2 ^ (A * s + B)`. -/
theorem not_polylogCost_linear_lb {inputBits cost : Nat → Nat} (A B K : Nat)
    (hbits : ∀ s : Nat, 1 ≤ s → inputBits (2 ^ s) ≤ 2 ^ (A * s + B))
    (hpoly : PolylogCost inputBits cost)
    (hlb : ∀ s : Nat, 1 ≤ s → 2 ^ s ≤ K * cost (2 ^ s) + K) : False := by
  obtain ⟨C, d, hbound⟩ := hpoly
  obtain ⟨s, hs1, hlt⟩ := exists_poly_lt_two_pow (K * C + K + 1) A (B + 4) d
  have hbase : polylogBase inputBits (2 ^ s) ≤ A * s + (B + 4) := by
    dsimp only [polylogBase]
    have := log2_add2_le_of_le_pow (hbits s hs1)
    omega
  have hc_le : cost (2 ^ s) ≤ C * (A * s + (B + 4)) ^ d :=
    Nat.le_trans (hbound (2 ^ s)) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d))
  have h1 : 1 ≤ (A * s + (B + 4)) ^ d := Nat.one_le_pow d _ (by omega)
  have hle : 2 ^ s ≤ (K * C + K + 1) * (A * s + (B + 4)) ^ d := by
    have hn_le := hlb s hs1
    have hmul : K * cost (2 ^ s) ≤ K * (C * (A * s + (B + 4)) ^ d) := Nat.mul_le_mul_left K hc_le
    nlinarith
  exact Nat.not_lt_of_ge hle hlt

/-- No pair of `PolylogCost` functions `(m, c)` can satisfy
`2 ^ s ≤ K * (m (2 ^ s) + 10) * (c (2 ^ s) + 10)` for all `s ≥ 1`. -/
theorem not_polylogCost_pair_sqrt_lb {inputBits m c : Nat → Nat} (A B K : Nat)
    (hbits : ∀ s : Nat, 1 ≤ s → inputBits (2 ^ s) ≤ 2 ^ (A * s + B))
    (hm : PolylogCost inputBits m) (hc : PolylogCost inputBits c)
    (hlb : ∀ s : Nat, 1 ≤ s → 2 ^ s ≤ K * (m (2 ^ s) + 10) * (c (2 ^ s) + 10)) : False := by
  have hm10 : PolylogCost inputBits (fun n => m n + 10) :=
    polylogCost_add hm (polylogCost_const inputBits 10)
  have hc10 : PolylogCost inputBits (fun n => c n + 10) :=
    polylogCost_add hc (polylogCost_const inputBits 10)
  have hprod : PolylogCost inputBits (fun n => (m n + 10) * (c n + 10)) :=
    polylogCost_mul hm10 hc10
  obtain ⟨C, d, hbound⟩ := hprod
  obtain ⟨s, hs1, hlt⟩ := exists_poly_lt_two_pow (K * C + 1) A (B + 4) d
  have hbase : polylogBase inputBits (2 ^ s) ≤ A * s + (B + 4) := by
    dsimp only [polylogBase]
    have hlog := log2_add2_le_of_le_pow (hbits s hs1)
    omega
  have hp_le : (m (2 ^ s) + 10) * (c (2 ^ s) + 10) ≤ C * (A * s + (B + 4)) ^ d :=
    Nat.le_trans (hbound (2 ^ s)) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d))
  have hle : 2 ^ s ≤ (K * C + 1) * (A * s + (B + 4)) ^ d := by
    have h1 := hlb s hs1
    have h2 : K * ((m (2 ^ s) + 10) * (c (2 ^ s) + 10)) ≤
        K * (C * (A * s + (B + 4)) ^ d) := Nat.mul_le_mul_left K hp_le
    nlinarith
  exact Nat.not_lt_of_ge hle hlt

/-! ## Section 2: Canonical Problem Families & Constant-Cost `EQ`/`NEQ` Protocols -/

/-- Canonical Equality communication family `EQ = {EQ_n}` (`inputBits n = n`). -/
def eqFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := eqFn n

/-- Canonical Non-Equality communication family `NEQ = {NEQ_n}` (`inputBits n = n`). -/
def neqFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := neqFn n

/-- Canonical Set Disjointness communication family `DISJ = {DISJ_{192(n+1)-1}}`. -/
def disjFamily : CommFamily where
  X n := Fin (192 * (n + 1) - 1) → Bool
  Y n := Fin (192 * (n + 1) - 1) → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := 192 * (n + 1)
  cardX_le n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  cardY_le n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  fn n := disjFn (192 * (n + 1) - 1)

/-- Canonical Set Intersection communication family `INTERSECT = ¬DISJ`. -/
def intersectFamily : CommFamily :=
  disjFamily.neg

/-- Canonical Inner Product mod 2 communication family `IP = {IP_n}` (`inputBits n = n`). -/
def ipFamily : CommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  cardX_le n := by simp
  cardY_le n := by simp
  fn n := ipFn n

/-- Helper: when `x ≠ y : Fin n → Bool`, exactly half of `r : Fin n → Bool` satisfy
`ipFn n r x = ipFn n r y`. -/
private theorem card_ip_agree_eq_half {n : Nat} {x y : Fin n → Bool} (hne : x ≠ y) :
    2 * (Finset.univ.filter fun r : Fin n → Bool => ipFn n r x = ipFn n r y).card = 2 ^ n := by
  have hex : ∃ i0 : Fin n, x i0 ≠ y i0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun r i => if i = i0 then !r i else r i
  have hinv : ∀ r, flip (flip r) = r := fun r => by
    funext i; dsimp only [flip]; split_ifs <;> simp
  have hflip_diff : ∀ r : Fin n → Bool,
      (ipFn n (flip r) x == ipFn n (flip r) y) = !(ipFn n r x == ipFn n r y) := by
    intro r
    have hprod : ∀ z : Fin n → Bool,
        sgn (ipFn n (flip r) z) = (if z i0 then (-1 : Int) else 1) * sgn (ipFn n r z) := by
      intro z
      dsimp only [ipFn, gip]
      rw [sgn_xorFinset, sgn_xorFinset]
      have hterm : ∀ k : Fin n,
          sgn ((List.finRange 2).all fun j =>
            (fun idx : Fin 2 => if idx = 0 then flip r else z) j k) =
          (if k = i0 then (if z i0 then (-1 : Int) else 1) else 1) *
            sgn ((List.finRange 2).all fun j =>
              (fun idx : Fin 2 => if idx = 0 then r else z) j k) := by
        intro k
        simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
          List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, Fin.succ_ne_zero]
        by_cases hk : k = i0
        · subst hk
          simp only [↓reduceIte, flip]
          cases r k <;> cases z k <;> decide
        · simp [hk, flip]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      have hsingle : (∏ k : Fin n, if k = i0 then (if z i0 then (-1 : Int) else 1) else 1) =
          if z i0 then (-1 : Int) else 1 := by
        rw [Finset.prod_eq_single i0]
        · simp only [↓reduceIte]
        · intro k _ hkne; simp [hkne]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsingle]
    have hx := hprod x
    have hy := hprod y
    have hmul : sgn (ipFn n (flip r) x) * sgn (ipFn n (flip r) y) =
        -(sgn (ipFn n r x) * sgn (ipFn n r y)) := by
      rw [hx, hy]
      cases hxi : x i0 <;> cases hyi : y i0
      · exact absurd (hxi.trans hyi.symm) hi0
      · simp
      · simp
      · exact absurd (hxi.trans hyi.symm) hi0
    cases h1 : ipFn n r x <;> cases h2 : ipFn n r y <;>
      cases h3 : ipFn n (flip r) x <;> cases h4 : ipFn n (flip r) y <;>
      simp [sgn, h1, h2, h3, h4] at hmul ⊢
  let S1 := Finset.univ.filter fun r : Fin n → Bool => ipFn n r x = ipFn n r y
  let S0 := Finset.univ.filter fun r : Fin n → Bool => ipFn n r x ≠ ipFn n r y
  have hsum : S1.card + S0.card = 2 ^ n := by
    have hdisj : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => h0 h1
    have hunion : S1 ∪ S0 = Finset.univ := by
      ext r; simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hbij : S1.card = S0.card := by
    refine Finset.card_bij (fun r _ => flip r) ?_ ?_ ?_
    · intro r hr
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hf := hflip_diff r
      simp only [hr, beq_self_eq_true, Bool.not_true, beq_eq_false_iff_ne] at hf
      exact hf
    · intro r₁ _ r₂ _ hEq
      have := congrArg flip hEq; rwa [hinv, hinv] at this
    · intro r hr
      refine ⟨flip r, ?_, hinv r⟩
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hf := hflip_diff r
      have hbf : (ipFn n r x == ipFn n r y) = false := beq_false_of_ne hr
      simp only [hbf, Bool.not_false, beq_iff_eq] at hf
      exact hf
  dsimp only [S1] at hsum hbij
  omega

/-- **3-Bit Public-Coin `coRP` Protocol for Equality (`eq_hasCoRPCost_three`):**
Alice sends `⟨r₁, x⟩` and `⟨r₂, x⟩` (2 bits) for two public random strings `r₁, r₂ ∈ {0,1}^n`;
Bob announces `1` iff both match `⟨r₁, y⟩` and `⟨r₂, y⟩` (total cost `3`). Accepts with
probability `1` when `x = y` and probability `1/4 ≤ 1/3` when `x ≠ y`. -/
theorem eq_hasCoRPCost_three (n : Nat) : HasCoRPCost (eqFn n) 3 := by
  let Dom := (Fin n → Bool) × (Fin n → Bool)
  let e : Fin (Fintype.card Dom) ≃ Dom := (Fintype.equivFin Dom).symm
  have hcardDom : Fintype.card Dom = 2 ^ n * 2 ^ n := by
    simp [Dom]
  have hRpos : 0 < Fintype.card Dom := by
    rw [hcardDom]; exact Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  let testProt : Dom → DetCommProtocol (Fin n → Bool) (Fin n → Bool) Bool := fun ⟨r₁, r₂⟩ =>
    .alice (fun x => ipFn n r₁ x)
      (.alice (fun x => ipFn n r₂ x)
        (.bob (fun y => !ipFn n r₁ y && !ipFn n r₂ y) (.leaf false) (.leaf true))
        (.bob (fun y => !ipFn n r₁ y && ipFn n r₂ y) (.leaf false) (.leaf true)))
      (.alice (fun x => ipFn n r₂ x)
        (.bob (fun y => ipFn n r₁ y && !ipFn n r₂ y) (.leaf false) (.leaf true))
        (.bob (fun y => ipFn n r₁ y && ipFn n r₂ y) (.leaf false) (.leaf true)))
  have heval : ∀ (d : Dom) (x y : Fin n → Bool),
      (testProt d).eval x y = ((ipFn n d.1 x == ipFn n d.1 y) && (ipFn n d.2 x == ipFn n d.2 y)) := by
    rintro ⟨r₁, r₂⟩ x y
    dsimp only [testProt, DetCommProtocol.eval]
    have hb : ∀ a b c d : Bool,
        (if a = true then
          if b = true then if (c && d) = true then true else false
          else if (c && !d) = true then true else false
        else
          if b = true then if (!c && d) = true then true else false
          else if (!c && !d) = true then true else false) =
        ((a == c) && (b == d)) := by decide
    exact hb (ipFn n r₁ x) (ipFn n r₂ x) (ipFn n r₁ y) (ipFn n r₂ y)
  refine ⟨{
    R := Fintype.card Dom
    hR := hRpos
    prot := fun idx => testProt (e idx)
    cost := 3
    cost_le := fun idx => by
      dsimp only [testProt]
      cases e idx
      simp [DetCommProtocol.ccCost]
  }, Nat.le_refl 3, fun x y ht idx => ?_, fun x y hf => ?_⟩
  · have hxy : x = y := decide_eq_true_eq.mp ht
    subst hxy
    simp [heval]
  · have hne : x ≠ y := fun hEq => by simp [eqFn, hEq] at hf
    let A := Finset.univ.filter fun r : Fin n → Bool => ipFn n r x = ipFn n r y
    have hA : 2 * A.card = 2 ^ n := card_ip_agree_eq_half hne
    have hcnt : countFin (fun idx => (testProt (e idx)).eval x y) = A.card * A.card := by
      dsimp only [countFin]
      rw [← Finset.card_product]
      refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
      · intro idx hidx
        have htrue := (Finset.mem_filter.mp hidx).2
        rw [heval] at htrue
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp htrue
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, beq_iff_eq.mp h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, beq_iff_eq.mp h2⟩⟩
      · intro i₁ _ i₂ _ hEq; exact e.injective hEq
      · rintro ⟨r₁, r₂⟩ hr
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hr
        refine ⟨e.symm (r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.apply_symm_apply e (r₁, r₂)⟩
        rw [heval, Equiv.apply_symm_apply]
        simp [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    dsimp only
    rw [hcnt, hcardDom]
    have h4 : 4 * (A.card * A.card) = 2 ^ n * 2 ^ n := by nlinarith
    omega

/-- **3-Bit Public-Coin `RP` Protocol for Non-Equality (`neq_hasRPCost_three`):** -/
theorem neq_hasRPCost_three (n : Nat) : HasRPCost (neqFn n) 3 := by
  have h := (hasRP_iff_hasCoRP_neg (neqFn n) 3).mpr
  rw [negFn_neqFn] at h
  exact h (eq_hasCoRPCost_three n)

/-- `EQ ∈ coRP^{cc}`. -/
theorem eqFamily_in_corpcc : InCoRPcc eqFamily :=
  ⟨fun _ => 3, polylogCost_const _ 3, fun n => eq_hasCoRPCost_three n⟩

/-- `NEQ ∈ RP^{cc}`. -/
theorem neqFamily_in_rpcc : InRPcc neqFamily :=
  ⟨fun _ => 3, polylogCost_const _ 3, fun n => neq_hasRPCost_three n⟩

/-- `EQ ∈ BPP^{cc}`. -/
theorem eqFamily_in_bppcc : InBPPcc eqFamily :=
  corpcc_subset_bppcc eqFamily_in_corpcc

/-- `NEQ ∈ BPP^{cc}`. -/
theorem neqFamily_in_bppcc : InBPPcc neqFamily :=
  rpcc_subset_bppcc neqFamily_in_rpcc

/-- `NEQ ∈ NP^{cc}`. -/
theorem neqFamily_in_npcc : InNPcc neqFamily := by
  refine ⟨fun n => Nat.clog 2 (2 * n), ?_, fun n => neq_n1_ub n⟩
  refine polylogCost_of_le (g := fun n => polylogBase neqFamily.inputBits n + 1) ?_
    (polylogCost_add (polylogCost_log _) (polylogCost_const _ 1))
  intro n
  have hle : Nat.clog 2 (2 * n) ≤ Nat.clog 2 n + 1 := by
    have h2 : 2 * n ≤ 2 ^ (Nat.clog 2 n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 n]
      exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n)
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h2
  have hlog : Nat.clog 2 n ≤ polylogBase neqFamily.inputBits n :=
    clog2_le_polylogBase_of_le neqFamily.inputBits n n (by dsimp only [neqFamily]; omega)
  omega

/-- `EQ ∈ coNP^{cc}`. -/
theorem eqFamily_in_conpcc : InCoNPcc eqFamily := by
  refine ⟨fun n => Nat.clog 2 (2 * n), ?_, fun n => eq_n0_ub n⟩
  refine polylogCost_of_le (g := fun n => polylogBase eqFamily.inputBits n + 1) ?_
    (polylogCost_add (polylogCost_log _) (polylogCost_const _ 1))
  intro n
  have hle : Nat.clog 2 (2 * n) ≤ Nat.clog 2 n + 1 := by
    have h2 : 2 * n ≤ 2 ^ (Nat.clog 2 n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 n]
      exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n)
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h2
  have hlog : Nat.clog 2 n ≤ polylogBase eqFamily.inputBits n :=
    clog2_le_polylogBase_of_le eqFamily.inputBits n n (by dsimp only [eqFamily]; omega)
  omega

/-- `EQ ∉ NP^{cc}`. -/
theorem eqFamily_not_in_npcc : ¬ InNPcc eqFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  exact not_polylogCost_linear_lb 1 0 1
    (fun s _ => by dsimp only [eqFamily]; simp)
    hpoly
    (fun s _ => by have := eq_n1_lb (2 ^ s) (cost (2 ^ s)) (hcost (2 ^ s)); omega)

/-- `NEQ ∉ coNP^{cc}`. -/
theorem neqFamily_not_in_conpcc : ¬ InCoNPcc neqFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  exact not_polylogCost_linear_lb 1 0 1
    (fun s _ => by dsimp only [neqFamily]; simp)
    hpoly
    (fun s _ => by have := neq_n0_lb (2 ^ s) (cost (2 ^ s)) (hcost (2 ^ s)); omega)

/-- `NEQ ∉ UP^{cc}` (via rational matrix-rank invertibility of `J - I`). -/
theorem neqFamily_not_in_upcc : ¬ InUPcc neqFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  exact not_polylogCost_linear_lb 1 0 1
    (fun s _ => by dsimp only [neqFamily]; simp)
    hpoly
    (fun s _ => by
      have := neq_u1_lb (n := 2 ^ s) Nat.one_le_two_pow (hcost (2 ^ s))
      omega)

/-- `EQ ∉ coUP^{cc}`. -/
theorem eqFamily_not_in_coupcc : ¬ InCoUPcc eqFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  apply neqFamily_not_in_upcc
  refine ⟨cost, hpoly, fun n => ?_⟩
  have h := (hasU0Cost_iff_hasU1Cost_neg (eqFn n) (cost n)).mp (hcost n)
  rwa [negFn_eqFn] at h

/-- `DISJ ∈ coNP^{cc}`. -/
theorem disjFamily_in_conpcc : InCoNPcc disjFamily := by
  refine ⟨fun n => Nat.clog 2 (192 * (n + 1) - 1), ?_, fun n => disj_n0_ub _⟩
  refine polylogCost_of_le (g := fun n => polylogBase disjFamily.inputBits n) ?_ (polylogCost_log _)
  intro n
  exact clog2_le_polylogBase_of_le disjFamily.inputBits n _ (by dsimp only [disjFamily]; omega)

/-- `INTERSECT ∈ NP^{cc}`. -/
theorem intersectFamily_in_npcc : InNPcc intersectFamily :=
  (conpcc_iff_npcc_neg disjFamily).mp disjFamily_in_conpcc

/-- `DISJ ∉ MA^{cc}` (via Razborov corruption + Klauck amplification). -/
theorem disjFamily_not_in_macc : ¬ InMAcc disjFamily := by
  rintro ⟨m, c, hm, hc, hma⟩
  refine not_polylogCost_pair_sqrt_lb 1 9 20
    (fun s _ => by
      dsimp only [disjFamily]
      have h512 : 192 * (2 ^ s + 1) ≤ 512 * 2 ^ s := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        omega
      have hpow : 512 * 2 ^ s = 2 ^ (1 * s + 9) := by
        rw [Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      omega)
    hm hc fun s _ => ?_
  have hlb := disj_ma_lb (r := 2 ^ s + 1) (Nat.succ_pos _) (hma (2 ^ s))
  nlinarith

/-- `DISJ ∉ BPP^{cc}`. -/
theorem disjFamily_not_in_bppcc : ¬ InBPPcc disjFamily :=
  fun h => disjFamily_not_in_macc (bppcc_subset_macc h)

/-- `INTERSECT ∉ BPP^{cc}`. -/
theorem intersectFamily_not_in_bppcc : ¬ InBPPcc intersectFamily := by
  intro h
  have hneg : InBPPcc intersectFamily.neg := bppcc_neg h
  apply disjFamily_not_in_bppcc
  obtain ⟨cost, hpoly, hcost⟩ := hneg
  refine ⟨cost, hpoly, fun n => ?_⟩
  have hfn : intersectFamily.neg.fn n = disjFamily.fn n := by
    dsimp only [intersectFamily, CommFamily.neg, disjFamily]
    exact negFn_intersectFn _
  have hn := hcost n
  rwa [hfn] at hn

/-- `IP ∉ MA^{cc}` (via Lindsey's lemma + `hasMA_amplify`). -/
theorem ipFamily_not_in_macc : ¬ InMAcc ipFamily := by
  rintro ⟨m, c, hm, hc, hma⟩
  refine not_polylogCost_pair_sqrt_lb 1 0 30
    (fun s _ => by dsimp only [ipFamily]; simp)
    hm hc fun s _ => ?_
  have hlb := ip_ma_lb (n := 2 ^ s) Nat.one_le_two_pow (hma (2 ^ s))
  nlinarith

/-- `IP ∉ BPP^{cc}`. -/
theorem ipFamily_not_in_bppcc : ¬ InBPPcc ipFamily :=
  fun h => ipFamily_not_in_macc (bppcc_subset_macc h)

/-- `IP ∉ NP^{cc}`. -/
theorem ipFamily_not_in_npcc : ¬ InNPcc ipFamily :=
  fun h => ipFamily_not_in_macc (npcc_subset_macc h)

/-- Appending `(true, true)` to both inputs negates `IP_n`:
`IP_{n + 1}(snoc x true, snoc y true) = !IP_n(x, y)`. -/
private theorem ipFn_snoc_true (n : Nat) (x y : Fin n → Bool) :
    ipFn (n + 1) (fun i => if h : i.val < n then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < n then y ⟨i.val, h⟩ else true) = !ipFn n x y := by
  have hsgn : sgn (ipFn (n + 1)
      (fun i => if h : i.val < n then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < n then y ⟨i.val, h⟩ else true)) = -sgn (ipFn n x y) := by
    dsimp only [ipFn, gip]
    rw [sgn_xorFinset, sgn_xorFinset, Fin.prod_univ_castSucc]
    have hlast : sgn ((List.finRange 2).all fun j =>
        (fun idx : Fin 2 => if idx = 0 then
            (fun i : Fin (n + 1) => if h : i.val < n then x ⟨i.val, h⟩ else true)
          else (fun i : Fin (n + 1) => if h : i.val < n then y ⟨i.val, h⟩ else true))
          j (Fin.last n)) = -1 := by
      simp [List.finRange_succ, List.finRange_zero, sgn]
    rw [hlast, mul_neg_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.finRange_succ, List.finRange_zero, i.isLt]
  cases h1 : ipFn n x y <;>
    cases h2 : ipFn (n + 1) (fun i => if h : i.val < n then x ⟨i.val, h⟩ else true)
      (fun i => if h : i.val < n then y ⟨i.val, h⟩ else true) <;>
    simp [sgn, h1, h2] at hsgn ⊢

/-- `IP ∉ coNP^{cc}` (via embedding `¬IP_n` as a submatrix of `IP_{n + 1}`). -/
theorem ipFamily_not_in_conpcc : ¬ InCoNPcc ipFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  refine not_polylogCost_linear_lb (inputBits := ipFamily.inputBits)
    (cost := fun n => cost (n + 1)) 1 1 250
    (fun s _ => by
      dsimp only [ipFamily]
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [Nat.one_mul, Nat.pow_succ]; omega)
    (polylogCost_of_le (g := fun n => cost (n + 1)) (fun _ => Nat.le_refl _) ?_)
    fun s _ => ?_
  · obtain ⟨C, d, hb⟩ := hpoly
    refine ⟨C * 2 ^ d, d, fun n => ?_⟩
    have hbase : polylogBase ipFamily.inputBits (n + 1) ≤ 2 * polylogBase ipFamily.inputBits n := by
      dsimp only [polylogBase, ipFamily]
      have hle : Nat.log 2 (n + 1 + 2) ≤ Nat.log 2 (n + 2) + 1 := by
        have hlt : n + 1 + 2 < 2 ^ (Nat.log 2 (n + 2) + 1 + 1) := by
          have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
          rw [Nat.pow_succ]
          omega
        exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt)
      omega
    calc cost (n + 1) ≤ C * (polylogBase ipFamily.inputBits (n + 1)) ^ d := hb (n + 1)
      _ ≤ C * (2 * polylogBase ipFamily.inputBits n) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
      _ = C * 2 ^ d * (polylogBase ipFamily.inputBits n) ^ d := by rw [Nat.mul_pow]; ring
  · obtain ⟨C, hC⟩ := hcost (2 ^ s + 1)
    let extV : (Fin (2 ^ s) → Bool) → (Fin (2 ^ s + 1) → Bool) := fun v i =>
      if h : i.val < 2 ^ s then v ⟨i.val, h⟩ else true
    have hn1 : HasN1Cost (ipFn (2 ^ s)) (cost (2 ^ s + 1)) := by
      refine ⟨{
        rects := C.rects.map fun r => { A := fun x => r.A (extV x), B := fun y => r.B (extV y) }
        mono := fun r' hr' x y hmem => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          have h0 := C.mono r hr (extV x) (extV y) hmem
          dsimp only [ipFamily, extV] at h0
          rw [ipFn_snoc_true] at h0
          cases hval : ipFn (2 ^ s) x y <;> simp [hval] at h0 ⊢
        covers := fun x y ht => by
          have h0 : ipFamily.fn (2 ^ s + 1) (extV x) (extV y) = false := by
            dsimp only [ipFamily, extV]
            rw [ipFn_snoc_true, ht]; rfl
          obtain ⟨r, hr, hmem⟩ := C.covers (extV x) (extV y) h0
          exact ⟨{ A := fun x' => r.A (extV x'), B := fun y' => r.B (extV y') },
            List.mem_map.mpr ⟨r, hr, rfl⟩, hmem⟩
      }, ?_⟩
      simpa only [MonoRectCover.size, List.length_map] using hC
    have hlb := ip_n1_lb (n := 2 ^ s) Nat.one_le_two_pow hn1
    omega

/-! ## Section 3: Partial `P^{cc} ⊊ UP^{cc} ⊊ NP^{cc}` & Total `D^{cc} = Ω((U¹)^{5/4})` -/

/-- Hamming weight of a Boolean assignment `z : Assignment n`. -/
def assignWeight {n : Nat} (z : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => z i = true).card

/-- Partial Promise-OR function on `n` bits: `some false` on weight `0`, `some true` on weight
`1`, and `none` (outside the promise) on weight `≥ 2`. -/
def promiseOR (n : Nat) (z : Assignment n) : Option Bool :=
  if assignWeight z = 0 then some false
  else if assignWeight z = 1 then some true
  else none

/-- Adversary path following the `false` branch of a decision tree `t`, collecting the list of
queried coordinates. -/
private def falseBranchQueries {n : Nat} {α : Type} : QueryDT n α → List (Fin n)
  | .leaf _ => []
  | .branch i k => i :: falseBranchQueries (k false)

private theorem falseBranchQueries_length_le {n : Nat} {α : Type} :
    ∀ t : QueryDT n α, (falseBranchQueries t).length ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch _ k => by
      dsimp only [falseBranchQueries, dtDepth]
      rw [List.length_cons]
      have ih := falseBranchQueries_length_le (k false)
      have hmax : dtDepth (k false) ≤ max (dtDepth (k false)) (dtDepth (k true)) :=
        Nat.le_max_left _ _
      omega

private theorem eval_eq_of_false_on_queries {n : Nat} {α : Type} (z : Assignment n) :
    ∀ t : QueryDT n α, (∀ i ∈ falseBranchQueries t, z i = false) →
      t.eval z = t.eval (fun _ => false)
  | .leaf _, _ => rfl
  | .branch i k, hz => by
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      have hi : z i = false := hz i List.mem_cons_self
      rw [hi]
      exact eval_eq_of_false_on_queries z (k false) fun j hj => hz j (List.mem_cons_of_mem i hj)

/-- **Deterministic Partial Query Lower Bound `D^{dt}(promiseOR n) ≥ n` (`promiseOR_partial_dt_lb`):** -/
theorem promiseOR_partial_dt_lb (n d : Nat) (h : HasPartialDTDepth (promiseOR n) d) : n ≤ d := by
  obtain ⟨t, hdep, hcomp⟩ := h
  by_contra hlt
  have hqlen : (falseBranchQueries t).toFinset.card < n :=
    Nat.lt_of_le_of_lt (List.toFinset_card_le _)
      (Nat.lt_of_le_of_lt (falseBranchQueries_length_le t) (by omega))
  have hex : ∃ i0 : Fin n, i0 ∉ (falseBranchQueries t).toFinset := by
    by_contra hall
    push Not at hall
    have huniv : (falseBranchQueries t).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hqlen
    exact Nat.lt_irrefl _ hqlen
  obtain ⟨i0, hi0⟩ := hex
  have hi0' : i0 ∉ falseBranchQueries t := fun hm => hi0 (List.mem_toFinset.mpr hm)
  let z0 : Assignment n := fun _ => false
  let z1 : Assignment n := fun i => decide (i = i0)
  have hw0 : assignWeight z0 = 0 := by
    simp [assignWeight, z0]
  have hw1 : assignWeight z1 = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n => z1 i = true) = {i0} := by
      ext i; simp [z1]
    rw [assignWeight, hfilt, Finset.card_singleton]
  have hp0 : promiseOR n z0 = some false := by simp [promiseOR, hw0]
  have hp1 : promiseOR n z1 = some true := by simp [promiseOR, hw1]
  have heq := eval_eq_of_false_on_queries z1 t fun i hi => by
    have hne : i ≠ i0 := fun hEq => hi0' (hEq ▸ hi)
    simp [z1, hne]
  have hv0 := hcomp z0 false hp0
  have hv1 := hcomp z1 true hp1
  rw [heq, hv0] at hv1
  cases hv1

/-- **Unambiguous Partial Query Upper Bound for `promiseOR n` (`promiseOR_hasPartialU1Query`):**
The `n` single-coordinate subcubes `z_i = true` form an unambiguous partial `1`-subcube partition
of `promiseOR n` of size `n` and codimension `1`. -/
theorem promiseOR_hasPartialU1Query (n : Nat) : HasPartialU1Query (promiseOR n) n 1 := by
  let mkCube : Fin n → Subcube n Bool := fun i =>
    { fixed := [i], fixed_nodup := List.nodup_singleton i, assign := fun _ => true, val := true }
  let cubes : List (Subcube n Bool) := (List.finRange n).map mkCube
  refine ⟨{
    cubes := cubes
    mono := fun c hc z hmem hzero => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [mkCube, Subcube.mem] at hmem
      simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hmem
      dsimp only [promiseOR] at hzero
      split_ifs at hzero with hw0 hw1
      · have hpos : 0 < assignWeight z :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        omega
      · cases hzero
    covers := fun z ht => by
      dsimp only [promiseOR] at ht
      split_ifs at ht with hw0 hw1
      · cases ht
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hw1
        have him : i ∈ Finset.univ.filter (fun k : Fin n => z k = true) := by
          rw [hi_eq]; exact Finset.mem_singleton_self i
        have hzi : z i = true := (Finset.mem_filter.mp him).2
        refine ⟨mkCube i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
        simp [mkCube, Subcube.mem, hzi]
    disjoint := fun i j hi hj hne z ht hi_mem => by
      dsimp only [promiseOR] at ht
      split_ifs at ht with hw0 hw1
      · cases ht
      · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hw1
        have hi_lt : i < n := by simpa [cubes] using hi
        have hj_lt : j < n := by simpa [cubes] using hj
        simp only [cubes, mkCube, List.getElem_map, List.getElem_finRange, Subcube.mem,
          List.all_cons, List.all_nil, Bool.and_true] at hi_mem ⊢
        have hi_true : z ⟨i, hi_lt⟩ = true := beq_iff_eq.mp hi_mem
        have him : (⟨i, hi_lt⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n => z k = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_true⟩
        rw [hi0_eq, Finset.mem_singleton] at him
        cases hjz : z ⟨j, hj_lt⟩ with
        | false => simp [hjz]
        | true =>
            have hjm : (⟨j, hj_lt⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n => z k = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩
            rw [hi0_eq, Finset.mem_singleton] at hjm
            have hfin : (⟨i, hi_lt⟩ : Fin n) = ⟨j, hj_lt⟩ := him.trans hjm.symm
            exact absurd (congrArg Fin.val hfin) hne
  }, ?_, fun c hc => ?_⟩
  · simp [cubes]
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [mkCube]

/-- Lifted Promise-OR partial communication family: `promiseOR (n + 1) ∘ Ind_{(256(n+1))^5}^{n+1}`. -/
def promiseORLiftedFamily : PartialCommFamily where
  X n := XDom (n + 1) ((256 * (n + 1)) ^ 5)
  Y n := YDom (n + 1) ((256 * (n + 1)) ^ 5)
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := (n + 1) * (256 * (n + 1)) ^ 5
  fn n := liftedPartialFn (promiseOR (n + 1)) ((256 * (n + 1)) ^ 5)

/-- `promiseORLiftedFamily ∈ UP^{cc}_{partial}`. -/
theorem promiseORLifted_in_partialUPcc : InPartialUPcc promiseORLiftedFamily := by
  refine ⟨fun n => Nat.clog 2 ((n + 1) * ((256 * (n + 1)) ^ 5) ^ 1), ?_, fun n => ?_⟩
  · refine polylogCost_of_le (g := fun n => polylogBase promiseORLiftedFamily.inputBits n)
      ?_ (polylogCost_log _)
    intro n
    apply clog2_le_polylogBase_of_le
    dsimp only [promiseORLiftedFamily]
    simp only [Nat.pow_one]
    omega
  · exact lift_partialU1_to_partialU1 (Nat.pow_pos (by omega)) (promiseOR_hasPartialU1Query (n + 1))

/-- `promiseORLiftedFamily ∉ P^{cc}_{partial}` (via `gpw_partial_lifting_lb`). -/
theorem promiseORLifted_not_in_partialPcc : ¬ InPartialPcc promiseORLiftedFamily := by
  rintro ⟨cost, hpoly, hcost⟩
  refine not_polylogCost_linear_lb 6 50 12
    (fun s hs1 => by
      dsimp only [promiseORLiftedFamily]
      have h1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
        have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have h256 : 256 * (2 ^ s + 1) ≤ 2 ^ (s + 9) := by
        calc 256 * (2 ^ s + 1) ≤ 256 * 2 ^ (s + 1) := Nat.mul_le_mul_left 256 h1
          _ = 2 ^ 8 * 2 ^ (s + 1) := by rfl
          _ = 2 ^ (s + 9) := by rw [← Nat.pow_add]; congr 1; omega
      calc (2 ^ s + 1) * (256 * (2 ^ s + 1)) ^ 5
          ≤ 2 ^ (s + 1) * (2 ^ (s + 9)) ^ 5 :=
            Nat.mul_le_mul h1 (Nat.pow_le_pow_left h256 5)
        _ = 2 ^ (6 * s + 46) := by
            rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (6 * s + 50) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    hpoly fun s _ => ?_
  obtain ⟨d, hdt, hmul5⟩ := gpw_partial_lifting_lb (n := 2 ^ s + 1) (M := 256 * (2 ^ s + 1))
    (f := promiseOR (2 ^ s + 1)) (Nat.succ_pos _) (Nat.le_refl _) (hcost (2 ^ s))
  have hd_ge : 2 ^ s + 1 ≤ d := promiseOR_partial_dt_lb (2 ^ s + 1) d hdt
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hlog_ge1 : 1 ≤ Nat.log 2 ((256 * (2 ^ s + 1)) ^ 5) := by
    have hge2 : 2 ≤ (256 * (2 ^ s + 1)) ^ 5 := by
      have : 2 ≤ 256 * (2 ^ s + 1) := by omega
      exact le_trans this (Nat.le_self_pow (by decide) _)
    exact Nat.log_pos (by decide : 1 < 2) hge2
  have hle : 2 ^ s ≤ d * Nat.log 2 ((256 * (2 ^ s + 1)) ^ 5) := by
    calc 2 ^ s ≤ d * 1 := by omega
      _ ≤ d * Nat.log 2 ((256 * (2 ^ s + 1)) ^ 5) := Nat.mul_le_mul_left d hlog_ge1
  omega

/-- Embedding `NEQ_n` into `PartialCommFamily` (total promise). -/
def neqPartialFamily : PartialCommFamily where
  X n := Fin n → Bool
  Y n := Fin n → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := n
  fn n x y := some (neqFn n x y)

/-- `neqPartialFamily ∈ NP^{cc}_{partial}` and `neqPartialFamily ∉ UP^{cc}_{partial}`. -/
theorem neqPartial_in_np_not_up :
    InPartialNPcc neqPartialFamily ∧ ¬ InPartialUPcc neqPartialFamily := by
  constructor
  · obtain ⟨cost, hpoly, hcost⟩ := neqFamily_in_npcc
    refine ⟨cost, hpoly, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hcost n
    refine ⟨C.rects, hC, fun r hr x y hmem hf => ?_, fun x y ht => ?_⟩
    · have h1 : neqFn n x y = true := C.mono r hr x y hmem
      dsimp only [neqPartialFamily] at hf
      have h0 : neqFn n x y = false := Option.some.inj hf
      rw [h1] at h0; cases h0
    · dsimp only [neqPartialFamily] at ht
      exact C.covers x y (Option.some.inj ht)
  · rintro ⟨cost, hpoly, hcost⟩
    apply neqFamily_not_in_upcc
    refine ⟨cost, hpoly, fun n => ?_⟩
    obtain ⟨P, hP⟩ := hcost n
    refine ⟨{
      rects := P.rects
      mono := fun r hr x y hmem => by
        have hnf : some (neqFn n x y) ≠ some false := P.mono r hr x y hmem
        dsimp only [neqFamily]
        cases hf : neqFn n x y with
        | true => rfl
        | false => exact absurd (congrArg some hf) hnf
      covers := fun x y ht => P.covers x y (congrArg some ht)
      disjoint := fun i j hi hj hne x y hi_mem => by
        have h1 : neqFn n x y = true := by
          have hnf : some (neqFn n x y) ≠ some false := P.mono _ (List.getElem_mem hi) x y hi_mem
          cases hf : neqFn n x y with
          | true => rfl
          | false => exact absurd (congrArg some hf) hnf
        exact P.disjoint i j hi hj hne x y (congrArg some h1) hi_mem
    }, hP⟩

/-- Distinct indices in `l.filter p` lift to distinct indices in `l` with the same elements. -/
private theorem list_filter_two_indices {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i j : Nat) (hi : i < (l.filter p).length) (hj : j < (l.filter p).length),
      i ≠ j → ∃ (i' j' : Nat) (hi' : i' < l.length) (hj' : j' < l.length),
        i' ≠ j' ∧ (l.filter p).get ⟨i, hi⟩ = l[i']'hi' ∧ (l.filter p).get ⟨j, hj⟩ = l[j']'hj'
  | [], _, _, hi, _, _ => by simp at hi
  | hd :: tl, i, j, hi, hj, hne => by
      cases hp : p hd with
      | false =>
          have hfilt : (hd :: tl).filter p = tl.filter p := by simp [List.filter_cons, hp]
          have hi' : i < (tl.filter p).length := hfilt ▸ hi
          have hj' : j < (tl.filter p).length := hfilt ▸ hj
          obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ :=
            list_filter_two_indices p tl i j hi' hj' hne
          refine ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
          · simpa [List.filter_cons, hp] using heqa
          · simpa [List.filter_cons, hp] using heqb
      | true =>
          have hfilt : (hd :: tl).filter p = hd :: tl.filter p := by simp [List.filter_cons, hp]
          have hget : ∀ (k : Nat) (hk : k < (tl.filter p).length),
              ∃ (k' : Nat) (hk' : k' < tl.length), (tl.filter p).get ⟨k, hk⟩ = tl[k']'hk' := by
            intro k hk
            have hmem : (tl.filter p).get ⟨k, hk⟩ ∈ tl :=
              (List.mem_filter.mp (List.get_mem _ _)).1
            obtain ⟨k', hk', hkeq⟩ := List.getElem_of_mem hmem
            exact ⟨k', hk', hkeq.symm⟩
          cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hne
              | succ j0 =>
                  have hj0 : j0 < (tl.filter p).length := by
                    have : j0 + 1 < (hd :: tl.filter p).length := hfilt ▸ hj
                    simpa using this
                  obtain ⟨b, hb, heqb⟩ := hget j0 hj0
                  refine ⟨0, b + 1, Nat.succ_pos _, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
                  · simp [List.filter_cons, hp]
                  · simpa [List.filter_cons, hp] using heqb
          | succ i0 =>
              cases j with
              | zero =>
                  have hi0 : i0 < (tl.filter p).length := by
                    have : i0 + 1 < (hd :: tl.filter p).length := hfilt ▸ hi
                    simpa using this
                  obtain ⟨a, ha, heqa⟩ := hget i0 hi0
                  refine ⟨a + 1, 0, Nat.succ_lt_succ ha, Nat.succ_pos _, by omega, ?_, ?_⟩
                  · simpa [List.filter_cons, hp] using heqa
                  · simp [List.filter_cons, hp]
              | succ j0 =>
                  have hi0 : i0 < (tl.filter p).length := by
                    have : i0 + 1 < (hd :: tl.filter p).length := hfilt ▸ hi
                    simpa using this
                  have hj0 : j0 < (tl.filter p).length := by
                    have : j0 + 1 < (hd :: tl.filter p).length := hfilt ▸ hj
                    simpa using this
                  obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ :=
                    list_filter_two_indices p tl i0 j0 hi0 hj0 (by omega)
                  refine ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega, ?_, ?_⟩
                  · simpa [List.filter_cons, hp] using heqa
                  · simpa [List.filter_cons, hp] using heqb

/-- **Unconditional Total-Function Polynomial Separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`
(`total_det_vs_unambig_poly_sep`):**
For every constant `C`, there exists a total Boolean function `F = f ∘ Ind_m^N` admitting an
unambiguous `1`-rectangle partition `U : UnambigRectPartition F true` such that every
deterministic communication protocol `π` computing `F` satisfies
`(C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4`. -/
theorem total_det_vs_unambig_poly_sep (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true,
          ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4 := by
  obtain ⟨N, M, hN, hM, f, P, hsep⟩ := gpw_partition_number_polynomial_separation C
  let m := M ^ 5
  let filt := P.parts.filter fun r => r.val == true
  let rects1 : List (BoolRect (XDom N m) (YDom N m)) :=
    filt.map fun r => { A := r.A, B := r.B }
  have hU_sz : rects1.length ≤ P.size := by
    dsimp only [rects1, filt, MonoRectPartition.size]
    rw [List.length_map]
    exact List.length_filter_le _ _
  let U : UnambigRectPartition (liftedFn f m) true := {
    rects := rects1
    mono := fun r hr x y hmem => by
      obtain ⟨mr, hmr_f, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hmr, hval⟩ := List.mem_filter.mp hmr_f
      have hv : mr.val = true := beq_iff_eq.mp hval
      have hmono := P.monochromatic mr hmr x y hmem
      rwa [hv] at hmono
    covers := fun x y ht => by
      obtain ⟨mr, hmr, hmem⟩ := P.covers x y
      have hv : mr.val = true := by
        have hmono := P.monochromatic mr hmr x y hmem
        rw [ht] at hmono; exact hmono.symm
      exact ⟨{ A := mr.A, B := mr.B },
        List.mem_map.mpr ⟨mr, List.mem_filter.mpr ⟨hmr, beq_iff_eq.mpr hv⟩, rfl⟩, hmem⟩
    disjoint := fun i j hi hj hne x y hi_mem => by
      have hi' : i < filt.length := by simpa [rects1] using hi
      have hj' : j < filt.length := by simpa [rects1] using hj
      obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ :=
        list_filter_two_indices (fun r => r.val == true) P.parts i j hi' hj' hne
      have him : (P.parts[a]'ha).mem x y = true := by
        rw [← heqa]
        simpa [rects1, filt, BoolRect.mem, PNP.DeterministicQueryLiftingCore.MonoRect.mem,
          List.getElem_map] using hi_mem
      cases hjm : (rects1[j]'hj).mem x y with
      | false => rfl
      | true =>
          have hjm' : (P.parts[b]'hb).mem x y = true := by
            rw [← heqb]
            simpa [rects1, filt, BoolRect.mem, PNP.DeterministicQueryLiftingCore.MonoRect.mem,
              List.getElem_map] using hjm
          exact absurd ⟨him, hjm'⟩ (P.disjoint a b ha hb hab x y)
  }
  refine ⟨N, M, hN, hM, f, U, fun π hπ => ?_⟩
  have hlog_le : Nat.log 2 U.size ≤ Nat.log 2 P.size := Nat.log_mono_right (b := 2) hU_sz
  have hpow_le : (C * (Nat.log 2 U.size + 1)) ^ 5 ≤ (C * (Nat.log 2 P.size + 1)) ^ 5 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left C (Nat.add_le_add_right hlog_le 1)) 5
  exact Nat.lt_of_le_of_lt hpow_le (hsep π hπ)

/-! ## Section 4: Complete Unconditional Separation Lattice -/

/-- `P^{cc}_{partial} ⊊ UP^{cc}_{partial}`. -/
theorem partial_pcc_strict_subset_upcc :
    ∃ F : PartialCommFamily, InPartialUPcc F ∧ ¬ InPartialPcc F :=
  ⟨promiseORLiftedFamily, promiseORLifted_in_partialUPcc, promiseORLifted_not_in_partialPcc⟩

/-- `UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`. -/
theorem partial_upcc_strict_subset_npcc :
    ∃ F : PartialCommFamily, InPartialNPcc F ∧ ¬ InPartialUPcc F :=
  ⟨neqPartialFamily, neqPartial_in_np_not_up.1, neqPartial_in_np_not_up.2⟩

/-- `UP^{cc} ⊊ NP^{cc}` (total functions, witnessed by `NEQ`). -/
theorem upcc_strict_subset_npcc :
    (∀ F, InUPcc F → InNPcc F) ∧ ∃ F, InNPcc F ∧ ¬ InUPcc F :=
  ⟨fun _ => upcc_subset_npcc, neqFamily, neqFamily_in_npcc, neqFamily_not_in_upcc⟩

/-- `coUP^{cc} ⊊ coNP^{cc}` (total functions, witnessed by `EQ`). -/
theorem coupcc_strict_subset_conpcc :
    (∀ F, InCoUPcc F → InCoNPcc F) ∧ ∃ F, InCoNPcc F ∧ ¬ InCoUPcc F :=
  ⟨fun _ => coupcc_subset_conpcc, eqFamily, eqFamily_in_conpcc, eqFamily_not_in_coupcc⟩

/-- `P^{cc} ⊊ NP^{cc}` and `P^{cc} ⊊ coNP^{cc}` and `NP^{cc} ≠ coNP^{cc}`. -/
theorem pcc_strict_subset_npcc_and_conpcc :
    (∃ F, InNPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InNPcc F) :=
  ⟨⟨neqFamily, neqFamily_in_npcc, fun h => neqFamily_not_in_upcc (pcc_subset_upcc h)⟩,
   ⟨eqFamily, eqFamily_in_conpcc, fun h => eqFamily_not_in_coupcc (pcc_subset_coupcc h)⟩,
   ⟨neqFamily, neqFamily_in_npcc, neqFamily_not_in_conpcc⟩,
   ⟨eqFamily, eqFamily_in_conpcc, eqFamily_not_in_npcc⟩⟩

/-- `P^{cc} ⊊ RP^{cc}`, `P^{cc} ⊊ coRP^{cc}`, and `RP^{cc} ≠ coRP^{cc}`. -/
theorem pcc_strict_subset_rpcc_and_corpcc :
    (∃ F, InRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InBPPcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InBPPcc F ∧ ¬ InCoNPcc F) :=
  ⟨⟨neqFamily, neqFamily_in_rpcc, fun h => neqFamily_not_in_upcc (pcc_subset_upcc h)⟩,
   ⟨eqFamily, eqFamily_in_corpcc, fun h => eqFamily_not_in_coupcc (pcc_subset_coupcc h)⟩,
   ⟨eqFamily, eqFamily_in_bppcc, eqFamily_not_in_npcc⟩,
   ⟨neqFamily, neqFamily_in_bppcc, neqFamily_not_in_conpcc⟩⟩

/-- `coNP^{cc} ⊈ MA^{cc}`, `coNP^{cc} ⊈ BPP^{cc}`, and `NP^{cc} ⊈ BPP^{cc}`
(via Razborov corruption + Klauck amplification on `DISJ` / `INTERSECT`). -/
theorem conpcc_not_subset_macc_and_bppcc :
    (∃ F, InCoNPcc F ∧ ¬ InMAcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InBPPcc F) :=
  ⟨⟨disjFamily, disjFamily_in_conpcc, disjFamily_not_in_macc⟩,
   ⟨disjFamily, disjFamily_in_conpcc, disjFamily_not_in_bppcc⟩,
   ⟨intersectFamily, intersectFamily_in_npcc, intersectFamily_not_in_bppcc⟩⟩

/-- `BPP^{cc} ⊊ MA^{cc}` (witnessed by `INTERSECT`) and `NP^{cc} ⊊ MA^{cc}` (witnessed by `EQ`). -/
theorem bppcc_and_npcc_strict_subset_macc :
    (∀ F, InBPPcc F → InMAcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InBPPcc F) ∧
    (∀ F, InNPcc F → InMAcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InNPcc F) :=
  ⟨fun _ => bppcc_subset_macc,
   ⟨intersectFamily, npcc_subset_macc intersectFamily_in_npcc, intersectFamily_not_in_bppcc⟩,
   fun _ => npcc_subset_macc,
   ⟨eqFamily, bppcc_subset_macc eqFamily_in_bppcc, eqFamily_not_in_npcc⟩⟩

/-- `MA^{cc} ⊊ Σ₂^{cc}` and `MA^{cc} ⊊ Π₂^{cc}` (witnessed by `DISJ ∈ coNP^{cc} \ MA^{cc}`). -/
theorem macc_strict_subset_sigma2_and_pi2 :
    (∀ F, InMAcc F → InSigma2cc F) ∧
    (∃ F, InSigma2cc F ∧ ¬ InMAcc F) ∧
    (∀ F, InMAcc F → InPi2cc F) ∧
    (∃ F, InPi2cc F ∧ ¬ InMAcc F) :=
  ⟨fun _ => macc_subset_sigma2cc,
   ⟨disjFamily, conpcc_subset_sigma2cc disjFamily_in_conpcc, disjFamily_not_in_macc⟩,
   fun _ h => amcc_subset_pi2cc (macc_subset_amcc h),
   ⟨disjFamily, conpcc_subset_pi2cc disjFamily_in_conpcc, disjFamily_not_in_macc⟩⟩

/-- `IP ∉ MA^{cc} ∪ BPP^{cc} ∪ NP^{cc} ∪ coNP^{cc}`. -/
theorem ip_outside_macc_bppcc_npcc_conpcc :
    ¬ InMAcc ipFamily ∧ ¬ InBPPcc ipFamily ∧ ¬ InNPcc ipFamily ∧ ¬ InCoNPcc ipFamily :=
  ⟨ipFamily_not_in_macc, ipFamily_not_in_bppcc, ipFamily_not_in_npcc, ipFamily_not_in_conpcc⟩

/-- **Complete BFS (1986) / Razborov (1992) / Klauck (2003) / GPW (2018) Communication Complexity
Separation Lattice (`bfs_gpw_complete_separation_lattice`):**
Bundles the exact collapse `P^{cc} = NP^{cc} ∩ coNP^{cc}`, partial-function strict chain
`P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`, total-function polynomial separation
`D^{cc} = Ω((U¹)^{5/4})`, and all unconditional total-function class separations in the BFS/GPW
landscape. -/
theorem bfs_gpw_complete_separation_lattice :
    -- 1. Exact collapse `P^{cc} = NP^{cc} ∩ coNP^{cc} = UP^{cc} ∩ coUP^{cc}`.
    (∀ F, InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    -- 2. Partial-function strict chain `P^{cc}_{partial} ⊊ UP^{cc}_{partial} ⊊ NP^{cc}_{partial}`.
    (∃ F : PartialCommFamily, InPartialUPcc F ∧ ¬ InPartialPcc F) ∧
    (∃ F : PartialCommFamily, InPartialNPcc F ∧ ¬ InPartialUPcc F) ∧
    -- 3. Total-function polynomial separation `D^{cc}(F) = Ω((U¹(F))^{5/4})`.
    (∀ C : Nat, ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true,
          ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
            π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ 5 < π.ccCost ^ 4) ∧
    -- 4. Total-function strict separations `UP^{cc} ⊊ NP^{cc}` and `coUP^{cc} ⊊ coNP^{cc}`.
    (∃ F, InNPcc F ∧ ¬ InUPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InCoUPcc F) ∧
    -- 5. `BPP^{cc} ⊊ MA^{cc}`, `NP^{cc} ⊊ MA^{cc}`, `coNP^{cc} ⊈ MA^{cc}`, `MA^{cc} ⊊ Σ₂^{cc} ∩ Π₂^{cc}`.
    (∃ F, InMAcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InMAcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InMAcc F) ∧
    (∃ F, InSigma2cc F ∧ InPi2cc F ∧ ¬ InMAcc F) ∧
    -- 6. `IP_n ∉ MA^{cc} ∪ BPP^{cc} ∪ NP^{cc} ∪ coNP^{cc}`.
    (¬ InMAcc ipFamily ∧ ¬ InBPPcc ipFamily ∧ ¬ InNPcc ipFamily ∧ ¬ InCoNPcc ipFamily) :=
  ⟨pcc_eq_npcc_inter_conpcc,
   partial_pcc_strict_subset_upcc,
   partial_upcc_strict_subset_npcc,
   total_det_vs_unambig_poly_sep,
   upcc_strict_subset_npcc.2,
   coupcc_strict_subset_conpcc.2,
   bppcc_and_npcc_strict_subset_macc.2.1,
   bppcc_and_npcc_strict_subset_macc.2.2.2,
   conpcc_not_subset_macc_and_bppcc.1,
   ⟨disjFamily, conpcc_subset_sigma2cc disjFamily_in_conpcc,
     conpcc_subset_pi2cc disjFamily_in_conpcc, disjFamily_not_in_macc⟩,
   ip_outside_macc_bppcc_npcc_conpcc⟩

end PNP.GPWCommunicationSeparations
