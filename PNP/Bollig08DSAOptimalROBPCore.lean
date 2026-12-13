/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SavickySielingRestrictedBPModelCore

/-!
# Direct Storage Access Function, Optimal OBDD, & Non-Redundant Pruning (Bollig '07/'08)

This core module develops the foundational definitions, optimal explicit OBDD construction, and
non-redundant branching-program normalization for Beate Bollig, *The Optimal Read-Once Branching
Program Complexity for the Direct Storage Access Function*, ECCC Report No. 110 (2007,
`https://eccc.weizmann.ac.il/report/2007/110/`) and *Information Processing Letters* **106**(4),
pp. 165–169 (2008, `https://doi.org/10.1016/j.ipl.2007.11.009`):

1. **Direct Storage Access Function (`dsaFn`, Section 1):**
   - Partitions the `k + 2^k` Boolean variables into `k` address variables `addrVar k j`
     (`j : Fin k`) and `2^k` data variables `dataVar k i` (`i : Fin (2^k)`).
   - Defines `addrPrefixVal`, `dsaAddr`, `dsaFn k`, the binary address-bit view `binBit k i j`,
     and the bijection `finBitsEquiv k : Fin (2 ^ k) ≃ (Fin k → Bool)`.
2. **Explicit `(2 * 2^k + 1)`-Node Optimal OBDD (`dsaOBDD`, Section 2):**
   - Constructs a binary-heap deterministic branching program `dsaOBDD k : DetBP (k + 2 ^ k)` of
     exact node count `2 * 2^k + 1` for every `k : Nat` (including the `k = 0`, `3`-node base case
     `DSA_1(x_0) = x_0`), proves it is an `IsOBDD (Equiv.refl _)` (hence `SyntacticROBP`), and
     verifies `(dsaOBDD k).eval x = dsaFn k x` on all inputs `x`.
3. **Non-Redundant `SyntacticROBP` Pruning (`trimRedundant`, Section 3):**
   - Forwards every node `u` whose `0`- and `1`-subfunctions coincide identically (`evalFrom lo =
     evalFrom hi`) directly to its canonical representative `canonIdx`, preserving `eval`,
     `IsReadOnce`, and `size`, while ensuring every reachable branch node `u` satisfies
     `∃ x, evalFrom x lo ≠ evalFrom x hi`. This allows the lower bound to operate directly on
     `trimRedundant P` without invoking `completeROBP_exists`.
-/

set_option autoImplicit false

namespace PNP.Bollig08DSAOptimalROBPCore

open PNP.SavickySielingRestrictedBPModelCore

/-! ## Section 1: Direct Storage Access Function `DSA_{2^k}` -/

/-- The `j`-th address variable (`0 ≤ j < k`, most-significant-first `a_{k-1}, ..., a_0`) inside
`Fin (k + 2 ^ k)`. -/
def addrVar (k : Nat) (j : Fin k) : Fin (k + 2 ^ k) :=
  ⟨j.1, Nat.lt_add_right (2 ^ k) j.isLt⟩

/-- The `i`-th data variable (`0 ≤ i < 2^k`) inside `Fin (k + 2 ^ k)`. -/
def dataVar (k : Nat) (i : Fin (2 ^ k)) : Fin (k + 2 ^ k) :=
  ⟨k + i.1, by omega⟩

/-- Injectivity of `addrVar k`. -/
theorem addrVar_inj (k : Nat) : Function.Injective (addrVar k) := by
  intro a b h
  exact Fin.ext (congrArg (fun z : Fin (k + 2 ^ k) => z.val) h)

/-- Injectivity of `dataVar k`. -/
theorem dataVar_inj (k : Nat) : Function.Injective (dataVar k) := by
  intro a b h
  ext
  have hv := congrArg Fin.val h
  simp only [dataVar] at hv
  omega

/-- Address variables and data variables are always distinct. -/
theorem addrVar_ne_dataVar (k : Nat) (j : Fin k) (i : Fin (2 ^ k)) :
    addrVar k j ≠ dataVar k i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [addrVar, dataVar] at hv
  omega

/-- Every variable `v : Fin (k + 2 ^ k)` is either an address variable or a data variable. -/
theorem var_eq_addrVar_or_dataVar (k : Nat) (v : Fin (k + 2 ^ k)) :
    (∃ j : Fin k, v = addrVar k j) ∨ (∃ i : Fin (2 ^ k), v = dataVar k i) := by
  by_cases h : v.1 < k
  · exact Or.inl ⟨⟨v.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.1 - k, by omega⟩, Fin.ext (by simp [dataVar]; omega)⟩

/-- Big-endian integer value of the first `d` address bits `0, ..., d - 1` of `x`. -/
def addrPrefixVal (k : Nat) (x : Fin (k + 2 ^ k) → Bool) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      2 * addrPrefixVal k x d +
        if h : d < k then (if x ⟨d, Nat.lt_add_right (2 ^ k) h⟩ then 1 else 0) else 0

/-- `addrPrefixVal k x d < 2 ^ d` for all `d`. -/
theorem addrPrefixVal_lt (k : Nat) (x : Fin (k + 2 ^ k) → Bool) :
    ∀ d : Nat, addrPrefixVal k x d < 2 ^ d
  | 0 => by simp [addrPrefixVal]
  | d + 1 => by
      have ih := addrPrefixVal_lt k x d
      simp only [addrPrefixVal, Nat.pow_succ]
      split_ifs <;> omega

/-- Decoded `k`-bit address `|a| < 2 ^ k` for assignment `x : Fin (k + 2 ^ k) → Bool`. -/
def dsaAddr (k : Nat) (x : Fin (k + 2 ^ k) → Bool) : Fin (2 ^ k) :=
  ⟨addrPrefixVal k x k, addrPrefixVal_lt k x k⟩

/-- The Direct Storage Access function `DSA_{2^k}` on `k + 2 ^ k` Boolean variables:
`dsaFn k x = x (dataVar k (dsaAddr k x))`. -/
def dsaFn (k : Nat) (x : Fin (k + 2 ^ k) → Bool) : Bool :=
  x (dataVar k (dsaAddr k x))

/-- The bit of `i : Fin (2 ^ k)` corresponding to address coordinate `j : Fin k` (big-endian). -/
def binBit (k : Nat) (i : Fin (2 ^ k)) (j : Fin k) : Bool :=
  Nat.testBit i.1 (k - 1 - j.1)

private theorem nat_div_pow_step (m r : Nat) :
    m / 2 ^ r = 2 * (m / 2 ^ (r + 1)) + (if Nat.testBit m r then 1 else 0) := by
  have hdiv : m / 2 ^ r = 2 * ((m / 2 ^ r) / 2) + (m / 2 ^ r) % 2 := by omega
  have hpow : (m / 2 ^ r) / 2 = m / 2 ^ (r + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hbit : Nat.testBit m r = decide ((m / 2 ^ r) % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  rw [hpow] at hdiv
  rw [hbit]
  cases Nat.mod_two_eq_zero_or_one (m / 2 ^ r) with
  | inl h0 => simp [h0] at hdiv ⊢; omega
  | inr h1 => simp [h1] at hdiv ⊢; omega

private theorem addrPrefixVal_eq_div_iff (k : Nat) (x : Fin (k + 2 ^ k) → Bool) (m : Nat)
    (hm : m < 2 ^ k) :
    ∀ d : Nat, d ≤ k →
      (addrPrefixVal k x d = m / 2 ^ (k - d) ↔
        ∀ j : Fin k, j.1 < d → x (addrVar k j) = Nat.testBit m (k - 1 - j.1))
  | 0, _ => by
      simp only [addrPrefixVal, Nat.sub_zero, Nat.div_eq_of_lt hm, true_iff]
      intro j hj
      omega
  | d + 1, hd => by
      have ih := addrPrefixVal_eq_div_iff k x m hm d (Nat.le_of_lt hd)
      have hpow_step : m / 2 ^ (k - (d + 1)) =
          2 * (m / 2 ^ (k - d)) + (if Nat.testBit m (k - 1 - d) then 1 else 0) := by
        have heq1 : k - (d + 1) = k - 1 - d := by omega
        have heq2 : (k - 1 - d) + 1 = k - d := by omega
        rw [heq1, nat_div_pow_step m (k - 1 - d), heq2]
      simp only [addrPrefixVal, Nat.lt_of_succ_le hd, ↓reduceDIte]
      rw [hpow_step]
      constructor
      · intro heq j hj
        have hlt2a : (if x ⟨d, by omega⟩ then 1 else 0) < 2 := by split_ifs <;> omega
        have hlt2b : (if Nat.testBit m (k - 1 - d) then 1 else 0) < 2 := by split_ifs <;> omega
        have hq : addrPrefixVal k x d = m / 2 ^ (k - d) := by omega
        have hr : (if x ⟨d, by omega⟩ then 1 else 0) =
            (if Nat.testBit m (k - 1 - d) then 1 else 0) := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_eq hj rfl) with hjlt | hjeq
        · exact (ih.mp hq) j hjlt
        · have hje : j = ⟨d, Nat.lt_of_succ_le hd⟩ := Fin.ext hjeq
          subst hje
          cases hx : x ⟨d, by omega⟩ <;> cases hb : Nat.testBit m (k - 1 - d) <;>
            simp_all [addrVar]
      · intro hall
        have hq : addrPrefixVal k x d = m / 2 ^ (k - d) :=
          ih.mpr fun j hj => hall j (Nat.lt_succ_of_lt hj)
        have hd_eq : x ⟨d, Nat.lt_add_right (2 ^ k) (Nat.lt_of_succ_le hd)⟩ =
            Nat.testBit m (k - 1 - d) :=
          hall (⟨d, Nat.lt_of_succ_le hd⟩ : Fin k) (Nat.lt_succ_self d)
        rw [hq, hd_eq]

/-- Exact bit-by-bit characterization of `dsaAddr k x = i`. -/
theorem dsaAddr_eq_iff (k : Nat) (x : Fin (k + 2 ^ k) → Bool) (i : Fin (2 ^ k)) :
    dsaAddr k x = i ↔ ∀ j : Fin k, x (addrVar k j) = binBit k i j := by
  have h := addrPrefixVal_eq_div_iff k x i.1 i.isLt k le_rfl
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at h
  constructor
  · intro heq j
    exact (h.mp (congrArg Fin.val heq)) j j.isLt
  · intro hall
    exact Fin.ext (h.mpr fun j _ => hall j)

/-- If `x` matches `binBit k i` on all address variables, `dsaFn k x = x (dataVar k i)`. -/
theorem dsaFn_eq_of_addr (k : Nat) {x : Fin (k + 2 ^ k) → Bool} {i : Fin (2 ^ k)}
    (haddr : ∀ j : Fin k, x (addrVar k j) = binBit k i j) :
    dsaFn k x = x (dataVar k i) := by
  unfold dsaFn
  rw [(dsaAddr_eq_iff k x i).mpr haddr]

/-- Explicit equivalence between `Fin (2 ^ k)` and `k`-bit Boolean address vectors `Fin k → Bool`. -/
def finBitsEquiv (k : Nat) : Fin (2 ^ k) ≃ (Fin k → Bool) where
  toFun i := binBit k i
  invFun f := dsaAddr k (fun v => if h : v.1 < k then f ⟨v.1, h⟩ else false)
  left_inv i := (dsaAddr_eq_iff k _ i).mpr fun j => by simp [addrVar, j.isLt]
  right_inv f := by
    ext j
    have h := (dsaAddr_eq_iff k
      (fun v => if h : v.1 < k then f ⟨v.1, h⟩ else false)
      (dsaAddr k (fun v => if h : v.1 < k then f ⟨v.1, h⟩ else false))).mp rfl j
    simpa [addrVar, j.isLt] using h.symm

/-! ## Section 2: Explicit `(2 * 2^k + 1)`-Node Optimal OBDD for `DSA_{2^k}` -/

/-- Depth of heap node index `u` (`0` at root, `heapDepth (2*u + 1) = heapDepth (2*u + 2) =
heapDepth u + 1`). -/
def heapDepth : Nat → Nat
  | 0 => 0
  | u + 1 => heapDepth (u / 2) + 1

/-- Lower and upper level bounds `2^d - 1 ≤ u < 2^(d+1) - 1` for `d = heapDepth u`. -/
theorem heapDepth_bounds : ∀ u : Nat,
    2 ^ heapDepth u - 1 ≤ u ∧ u < 2 ^ (heapDepth u + 1) - 1
  | 0 => by simp [heapDepth]
  | u + 1 => by
      have ih := heapDepth_bounds (u / 2)
      simp only [heapDepth, Nat.pow_succ]
      omega

/-- Exact heap depth of `2^d - 1 + acc` whenever `acc < 2^d`. -/
theorem heapDepth_add_pow : ∀ (d acc : Nat), acc < 2 ^ d →
    heapDepth (2 ^ d - 1 + acc) = d
  | 0, 0, _ => by simp [heapDepth]
  | 0, acc + 1, hacc => by simp at hacc
  | d + 1, acc, hacc => by
      have hpos : 0 < 2 ^ (d + 1) - 1 + acc := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        simp only [Nat.pow_succ]
        omega
      have hdiv : (2 ^ (d + 1) - 1 + acc - 1) / 2 = 2 ^ d - 1 + acc / 2 := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        simp only [Nat.pow_succ]
        omega
      have hsub : 2 ^ (d + 1) - 1 + acc = (2 ^ (d + 1) - 1 + acc - 1) + 1 := by omega
      rw [hsub, heapDepth, hdiv, heapDepth_add_pow d (acc / 2) (by
        rw [Nat.pow_succ] at hacc; omega)]

/-- Explicit node specification for the `(2 * 2^k + 1)`-node OBDD computing `DSA_{2^k}`.
Indices `< 2^k - 1` form the complete binary address tree; indices `2^k - 1 .. 2*2^k - 2` query
`dataVar k` and branch directly to the two sinks `2 * 2^k - 1` (`false`) and `2 * 2^k` (`true`).
Note that for `k = 0`, `2^0 - 1 = 0`, so node `0` tests `x_0` and leads to sinks `1` and `2`
(`size = 3`). -/
def dsaOBDDNode (k u : Nat) : ROBPNode (k + 2 ^ k) :=
  if hu1 : u < 2 ^ k - 1 then
    let d := heapDepth u
    have hd : d < k := by
      have hb : 2 ^ d - 1 ≤ u := (heapDepth_bounds u).1
      by_contra hge
      have hle : k ≤ d := Nat.le_of_not_lt hge
      have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hle
      omega
    .branch (addrVar k ⟨d, hd⟩) (2 * u + 1) (2 * u + 2)
  else if hu2 : u < 2 * 2 ^ k - 1 then
    .branch (dataVar k ⟨u - (2 ^ k - 1), by omega⟩) (2 * 2 ^ k - 1) (2 * 2 ^ k)
  else if u = 2 * 2 ^ k - 1 then
    .sink false
  else
    .sink true

/-- Explicit `(2 * 2^k + 1)`-node deterministic branching program computing `DSA_{2^k}` for all
`k : Nat` (including `k = 0`). -/
def dsaOBDD (k : Nat) : DetBP (k + 2 ^ k) where
  nodes := List.ofFn (fun u : Fin (2 * 2 ^ k + 1) => dsaOBDDNode k u.1)
  start := 0
  start_lt := by simp [List.length_ofFn]
  children_lt u hu v lo hi hnd := by
    simp only [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    unfold dsaOBDDNode at hnd
    split_ifs at hnd with h1 h2 h3
    · injection hnd with _ hlo hhi
      subst hlo hhi
      rw [List.length_ofFn]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    · injection hnd with _ hlo hhi
      subst hlo hhi
      rw [List.length_ofFn]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
  rank u := u
  rank_lt u hu v lo hi hnd := by
    simp only [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    unfold dsaOBDDNode at hnd
    split_ifs at hnd with h1 h2 h3
    · injection hnd with _ hlo hhi
      subst hlo hhi
      omega
    · injection hnd with _ hlo hhi
      subst hlo hhi
      omega

/-- Exact node count of `dsaOBDD k`: `2 * 2 ^ k + 1` for every `k : Nat`. -/
theorem dsaOBDD_size (k : Nat) : (dsaOBDD k).size = 2 * 2 ^ k + 1 := by
  simp [DetBP.size, dsaOBDD, List.length_ofFn]

private theorem heapDepth_children (u : Nat) :
    heapDepth (2 * u + 1) = heapDepth u + 1 ∧
    heapDepth (2 * u + 2) = heapDepth u + 1 := by
  have h1 : 2 * u + 1 = (2 * u) + 1 := rfl
  have h2 : 2 * u + 2 = (2 * u + 1) + 1 := rfl
  constructor
  · rw [h1, heapDepth]
    have hd : (2 * u) / 2 = u := by omega
    rw [hd]
  · rw [h2, heapDepth]
    have hd : (2 * u + 1) / 2 = u := by omega
    rw [hd]

/-- `dsaOBDD k` is an OBDD under the identity variable order `Equiv.refl (Fin (k + 2 ^ k))`. -/
theorem dsaOBDD_isOBDD (k : Nat) :
    (dsaOBDD k).IsOBDD (Equiv.refl (Fin (k + 2 ^ k))) := by
  intro u hu v lo hi hnd
  simp only [dsaOBDD, List.length_ofFn] at hu
  change (dsaOBDD k).nodes[u] = .branch v lo hi at hnd
  simp only [dsaOBDD, List.getElem_ofFn] at hnd
  unfold dsaOBDDNode at hnd
  split_ifs at hnd with h1 h2 h3
  · injection hnd with hv hlo hhi
    subst hv hlo hhi
    have hchild : ∀ c : Nat, c = 2 * u + 1 ∨ c = 2 * u + 2 →
        ∀ v' lo' hi', (dsaOBDD k).nodes[c]? = some (.branch v' lo' hi') →
          (addrVar k ⟨heapDepth u, by
            let d := heapDepth u
            have hb : 2 ^ d - 1 ≤ u := (heapDepth_bounds u).1
            by_contra hge
            have hle : k ≤ d := Nat.le_of_not_lt hge
            have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hle
            omega⟩).1 < v'.1 := by
      intro c hc v' lo' hi' hnc
      have hclt : c < 2 * 2 ^ k + 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      have hnc' : dsaOBDDNode k c = .branch v' lo' hi' := by
        rw [List.getElem?_eq_getElem (by simpa [dsaOBDD, List.length_ofFn] using hclt)] at hnc
        simp only [dsaOBDD, List.getElem_ofFn, Option.some.injEq] at hnc
        exact hnc
      have hdc : heapDepth c = heapDepth u + 1 := by
        rcases hc with rfl | rfl
        · exact (heapDepth_children u).1
        · exact (heapDepth_children u).2
      unfold dsaOBDDNode at hnc'
      split_ifs at hnc' with hc1 hc2 hc3
      · injection hnc' with hv' _ _
        subst hv'
        simp [addrVar, hdc]
      · injection hnc' with hv' _ _
        subst hv'
        let d := heapDepth u
        have hb : 2 ^ d - 1 ≤ u := (heapDepth_bounds u).1
        have hlt : d < k := by
          by_contra hge
          have hle : k ≤ d := Nat.le_of_not_lt hge
          have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hle
          omega
        simp only [addrVar, dataVar]
        omega
    exact ⟨fun v' lo' hi' h => by
        simpa [Equiv.refl] using hchild (2 * u + 1) (Or.inl rfl) v' lo' hi' h,
      fun v' lo' hi' h => by
        simpa [Equiv.refl] using hchild (2 * u + 2) (Or.inr rfl) v' lo' hi' h⟩
  · injection hnd with _ hlo hhi
    subst hlo hhi
    have hs1 : (dsaOBDD k).nodes[2 * 2 ^ k - 1]? = some (.sink false) := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      rw [List.getElem?_eq_getElem (by simp [dsaOBDD, List.length_ofFn])]
      simp only [dsaOBDD, List.getElem_ofFn, Option.some.injEq]
      unfold dsaOBDDNode
      split_ifs <;> try omega
      rfl
    have hs2 : (dsaOBDD k).nodes[2 * 2 ^ k]? = some (.sink true) := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      rw [List.getElem?_eq_getElem (by simp [dsaOBDD, List.length_ofFn])]
      simp only [dsaOBDD, List.getElem_ofFn, Option.some.injEq]
      unfold dsaOBDDNode
      split_ifs <;> try omega
      rfl
    constructor
    · intro v' lo' hi' h; rw [hs1] at h; cases h
    · intro v' lo' hi' h; rw [hs2] at h; cases h

private theorem dsaOBDD_evalFrom_layer (k : Nat) (x : Fin (k + 2 ^ k) → Bool) :
    ∀ d : Nat, (hd : d ≤ k) →
      let u := 2 ^ d - 1 + addrPrefixVal k x d
      have hu : u < (dsaOBDD k).nodes.length := by
        have hlt := addrPrefixVal_lt k x d
        have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hd
        simp only [dsaOBDD, List.length_ofFn]; omega
      (dsaOBDD k).evalFrom x u hu = dsaFn k x := by
  intro d hd
  have hr : ∀ (t d : Nat), t ≤ k → d = k - t → (hd : d ≤ k) →
      let u := 2 ^ d - 1 + addrPrefixVal k x d
      have hu : u < (dsaOBDD k).nodes.length := by
        have hlt := addrPrefixVal_lt k x d
        have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hd
        simp only [dsaOBDD, List.length_ofFn]; omega
      (dsaOBDD k).evalFrom x u hu = dsaFn k x := by
    intro t
    induction t with
    | zero =>
        intro d _ hdk hd
        rw [Nat.sub_zero] at hdk
        subst d
        have hu : 2 ^ k - 1 + addrPrefixVal k x k < (dsaOBDD k).nodes.length := by
          have hlt := addrPrefixVal_lt k x k
          simp only [dsaOBDD, List.length_ofFn]; omega
        have hbr : (dsaOBDD k).nodes[2 ^ k - 1 + addrPrefixVal k x k] =
            .branch (dataVar k (dsaAddr k x)) (2 * 2 ^ k - 1) (2 * 2 ^ k) := by
          simp only [dsaOBDD, List.getElem_ofFn]
          unfold dsaOBDDNode
          have hlt := addrPrefixVal_lt k x k
          split_ifs with h1 h2
          · omega
          · congr 1
            ext
            simp [dataVar, dsaAddr]
          · omega
          · omega
        dsimp only
        rw [DetBP.evalFrom_branch (dsaOBDD k) x hu hbr]
        have hch := (dsaOBDD k).children_lt _ hu _ _ _ hbr
        have hs0 : (dsaOBDD k).nodes[2 * 2 ^ k - 1]'(hch.1) = .sink false := by
          simp only [dsaOBDD, List.getElem_ofFn]
          unfold dsaOBDDNode
          have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          split_ifs <;> try omega
          rfl
        have hs1 : (dsaOBDD k).nodes[2 * 2 ^ k]'(hch.2) = .sink true := by
          simp only [dsaOBDD, List.getElem_ofFn]
          unfold dsaOBDDNode
          have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          split_ifs <;> try omega
          rfl
        rw [DetBP.evalFrom_sink (dsaOBDD k) x hch.1 hs0,
          DetBP.evalFrom_sink (dsaOBDD k) x hch.2 hs1]
        unfold dsaFn
        cases x (dataVar k (dsaAddr k x)) <;> rfl
    | succ t' ih =>
        intro d' htle hd'_eq hd'_le
        have hlt_k : d' < k := by omega
        have hsucc : d' + 1 = k - t' := by omega
        have hacc := addrPrefixVal_lt k x d'
        set u := 2 ^ d' - 1 + addrPrefixVal k x d' with hu_def
        have hu : u < (dsaOBDD k).nodes.length := by
          have hpow : 2 ^ d' ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt_k)
          simp only [dsaOBDD, List.length_ofFn]; omega
        have hu_lt1 : u < 2 ^ k - 1 := by
          have hpow : 2 ^ (d' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt_k
          rw [Nat.pow_succ] at hpow
          omega
        have hdep : heapDepth u = d' := heapDepth_add_pow d' _ hacc
        have hbr : (dsaOBDD k).nodes[u] =
            .branch (addrVar k ⟨d', hlt_k⟩) (2 * u + 1) (2 * u + 2) := by
          simp only [dsaOBDD, List.getElem_ofFn]
          unfold dsaOBDDNode
          simp only [hu_lt1, ↓reduceDIte, hdep, addrVar]
        dsimp only
        rw [DetBP.evalFrom_branch (dsaOBDD k) x hu hbr]
        have hih := ih (d' + 1) (by omega) hsucc (by omega)
        dsimp only at hih
        have hlo_eq : 2 * u + 1 =
            2 ^ (d' + 1) - 1 + (2 * addrPrefixVal k x d' + 0) := by
          have h1 : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by omega)
          rw [Nat.pow_succ]
          omega
        have hhi_eq : 2 * u + 2 =
            2 ^ (d' + 1) - 1 + (2 * addrPrefixVal k x d' + 1) := by
          have h1 : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by omega)
          rw [Nat.pow_succ]
          omega
        have hnxt_lt : 2 ^ (d' + 1) - 1 + addrPrefixVal k x (d' + 1) < (dsaOBDD k).nodes.length := by
          have hlt := addrPrefixVal_lt k x (d' + 1)
          have hpow : 2 ^ (d' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt_k
          simp only [dsaOBDD, List.length_ofFn]; omega
        cases hxv : x (addrVar k ⟨d', hlt_k⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hval : addrPrefixVal k x (d' + 1) = 2 * addrPrefixVal k x d' + 0 := by
            simp only [addrPrefixVal, hlt_k, ↓reduceDIte]
            change 2 * addrPrefixVal k x d' + (if x (addrVar k ⟨d', hlt_k⟩) then 1 else 0) = _
            rw [hxv]
            simp
          rw [← hval] at hlo_eq
          have hch := (dsaOBDD k).children_lt u hu (addrVar k ⟨d', hlt_k⟩) (2 * u + 1) (2 * u + 2) hbr
          have harg : (dsaOBDD k).evalFrom x (2 * u + 1) hch.1 =
              (dsaOBDD k).evalFrom x (2 ^ (d' + 1) - 1 + addrPrefixVal k x (d' + 1)) hnxt_lt := by
            congr 1
          exact harg.trans hih
        · simp only [↓reduceIte]
          have hval : addrPrefixVal k x (d' + 1) = 2 * addrPrefixVal k x d' + 1 := by
            simp only [addrPrefixVal, hlt_k, ↓reduceDIte]
            change 2 * addrPrefixVal k x d' + (if x (addrVar k ⟨d', hlt_k⟩) then 1 else 0) = _
            rw [hxv]
            simp
          rw [← hval] at hhi_eq
          have hch := (dsaOBDD k).children_lt u hu (addrVar k ⟨d', hlt_k⟩) (2 * u + 1) (2 * u + 2) hbr
          have harg : (dsaOBDD k).evalFrom x (2 * u + 2) hch.2 =
              (dsaOBDD k).evalFrom x (2 ^ (d' + 1) - 1 + addrPrefixVal k x (d' + 1)) hnxt_lt := by
            congr 1
          exact harg.trans hih
  exact hr (k - d) d (Nat.sub_le k d) (by omega) hd

/-- `dsaOBDD k` computes `dsaFn k` on every Boolean input `x`. -/
theorem dsaOBDD_eval (k : Nat) (x : Fin (k + 2 ^ k) → Bool) :
    (dsaOBDD k).eval x = dsaFn k x := by
  have h := dsaOBDD_evalFrom_layer k x 0 (Nat.zero_le k)
  simpa [DetBP.eval, dsaOBDD, addrPrefixVal] using h

/-- Explicit `(2 * 2^k + 1)`-node `SyntacticROBP` computing `DSA_{2^k}` (for all `k : Nat`). -/
def dsaSyntacticROBP (k : Nat) : SyntacticROBP (k + 2 ^ k) where
  toDetBP := dsaOBDD k
  readOnce := DetBP.isReadOnce_of_isOBDD (dsaOBDD_isOBDD k)

/-- Exact size, OBDD order witness, and functional correctness of `dsaSyntacticROBP k`. -/
theorem dsaSyntacticROBP_spec (k : Nat) :
    (dsaSyntacticROBP k).size = 2 * 2 ^ k + 1 ∧
    (dsaSyntacticROBP k).toDetBP.IsOBDD (Equiv.refl (Fin (k + 2 ^ k))) ∧
    ∀ x : Fin (k + 2 ^ k) → Bool, (dsaSyntacticROBP k).eval x = dsaFn k x :=
  ⟨dsaOBDD_size k, dsaOBDD_isOBDD k, dsaOBDD_eval k⟩

/-- **Upper Bound (`Theorem 1` upper half, Wegener 2000 / Bollig '07/'08):**
For every `k : Nat`, there exists a syntactic read-once branching program (indeed an `id`-OBDD)
computing `dsaFn k` in exact size `2 * 2 ^ k + 1`. -/
theorem bollig08_dsa_robp_upper_bound (k : Nat) :
    ∃ P : SyntacticROBP (k + 2 ^ k),
      P.toDetBP.IsOBDD (Equiv.refl (Fin (k + 2 ^ k))) ∧
      P.size = 2 * 2 ^ k + 1 ∧
      ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x :=
  ⟨dsaSyntacticROBP k, (dsaSyntacticROBP_spec k).2.1,
    (dsaSyntacticROBP_spec k).1, (dsaSyntacticROBP_spec k).2.2⟩

/-! ## Section 3: Non-Redundant Pruning (`trimRedundant`) -/

section TrimRedundant

open Classical

private noncomputable def canonIdx {n : Nat} (P : DetBP n) (u : Nat)
    (hu : u < P.nodes.length) : Nat :=
  match hnd : P.nodes[u] with
  | .sink _ => u
  | .branch _ lo hi =>
      have hch := P.children_lt u hu _ lo hi hnd
      have hrk := P.rank_lt u hu _ lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      if ∀ x : Fin n → Bool, P.evalFrom x lo hch.1 = P.evalFrom x hi hch.2 then
        canonIdx P lo hch.1
      else
        u
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

private theorem canonIdx_sink {n : Nat} (P : DetBP n) {u : Nat} (hu : u < P.nodes.length)
    {b : Bool} (hb : P.nodes[u] = .sink b) : canonIdx P u hu = u := by
  rw [canonIdx]
  split
  · rfl
  · next heq => rw [hb] at heq; cases heq

private theorem canonIdx_branch {n : Nat} (P : DetBP n) {u : Nat} (hu : u < P.nodes.length)
    {v : Fin n} {lo hi : Nat} (hbr : P.nodes[u] = .branch v lo hi) :
    let hch := P.children_lt u hu v lo hi hbr
    canonIdx P u hu =
      if ∀ x : Fin n → Bool, P.evalFrom x lo hch.1 = P.evalFrom x hi hch.2 then
        canonIdx P lo hch.1
      else u := by
  dsimp only
  conv_lhs => rw [canonIdx]
  split
  · next heq => rw [hbr] at heq; cases heq
  · next v' lo' hi' heq =>
      rw [hbr] at heq
      injection heq with hv hlo hhi
      subst hv hlo hhi
      rfl

private theorem canonIdx_lt {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    canonIdx P u hu < P.nodes.length := by
  match hnd : P.nodes[u] with
  | .sink b => rw [canonIdx_sink P hu hnd]; exact hu
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      rw [canonIdx_branch P hu hnd]
      split_ifs
      · exact canonIdx_lt P lo hch.1
      · exact hu
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private theorem canonIdx_rank_le {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    P.rank u ≤ P.rank (canonIdx P u hu) := by
  match hnd : P.nodes[u] with
  | .sink b => rw [canonIdx_sink P hu hnd]
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      rw [canonIdx_branch P hu hnd]
      split_ifs
      · have ih := canonIdx_rank_le P lo hch.1
        omega
      · exact le_rfl
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private theorem canonIdx_congr {n : Nat} (P : DetBP n) {u v : Nat} (h : u = v)
    (hu : u < P.nodes.length) (hv : v < P.nodes.length) :
    canonIdx P u hu = canonIdx P v hv := by
  subst h
  rfl

private theorem canonIdx_idem {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    canonIdx P (canonIdx P u hu) (canonIdx_lt P u hu) = canonIdx P u hu := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hs : canonIdx P u hu = u := canonIdx_sink P hu hnd
      exact canonIdx_congr P hs _ hu
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have hbr := canonIdx_branch P hu hnd
      by_cases heq : ∀ x : Fin n → Bool, P.evalFrom x lo hch.1 = P.evalFrom x hi hch.2
      · have hstep : canonIdx P u hu = canonIdx P lo hch.1 := by
          rw [hbr]; split_ifs with h'
          · rfl
          · exact absurd heq h'
        exact (canonIdx_congr P hstep _ (canonIdx_lt P lo hch.1)).trans
          ((canonIdx_idem P lo hch.1).trans hstep.symm)
      · have hstep : canonIdx P u hu = u := by
          rw [hbr]; split_ifs with h'
          · exact absurd h' heq
          · rfl
        exact canonIdx_congr P hstep _ hu
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private theorem canonIdx_not_redundant {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length)
    {v : Fin n} {lo hi : Nat} (hbr : P.nodes[canonIdx P u hu]'(canonIdx_lt P u hu) = .branch v lo hi) :
    let hch := P.children_lt (canonIdx P u hu) (canonIdx_lt P u hu) v lo hi hbr
    ∃ x : Fin n → Bool, P.evalFrom x lo hch.1 ≠ P.evalFrom x hi hch.2 := by
  have hid := canonIdx_idem P u hu
  rw [canonIdx_branch P (canonIdx_lt P u hu) hbr] at hid
  by_contra hnone
  have hall : ∀ x : Fin n → Bool,
      P.evalFrom x lo (P.children_lt (canonIdx P u hu) (canonIdx_lt P u hu) v lo hi hbr).1 =
      P.evalFrom x hi (P.children_lt (canonIdx P u hu) (canonIdx_lt P u hu) v lo hi hbr).2 :=
    fun x => not_not.mp fun hne => hnone ⟨x, hne⟩
  split_ifs at hid
  have hrk := (P.rank_lt (canonIdx P u hu) (canonIdx_lt P u hu) v lo hi hbr).1
  have hle := canonIdx_rank_le P lo (P.children_lt _ (canonIdx_lt P u hu) v lo hi hbr).1
  rw [hid] at hle
  omega

private theorem canonIdx_evalFrom {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) :
    P.evalFrom x (canonIdx P u hu) (canonIdx_lt P u hu) = P.evalFrom x u hu := by
  match hnd : P.nodes[u] with
  | .sink b => simp only [canonIdx_sink P hu hnd]
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have hlt := canonIdx_lt P u hu
      have hbr' : canonIdx P u hu = _ := canonIdx_branch P hu hnd
      by_cases heq : ∀ y : Fin n → Bool, P.evalFrom y lo hch.1 = P.evalFrom y hi hch.2
      · have ih := canonIdx_evalFrom P x lo hch.1
        have hstep : canonIdx P u hu = canonIdx P lo hch.1 := by
          rw [hbr']; split_ifs with h'
          · rfl
          · exact absurd heq h'
        have heval : P.evalFrom x (canonIdx P u hu) hlt =
            P.evalFrom x (canonIdx P lo hch.1) (canonIdx_lt P lo hch.1) := by
          congr 1
        rw [heval, ih, P.evalFrom_branch x hu hnd]
        cases x v <;> simp [heq x]
      · have hstep : canonIdx P u hu = u := by
          rw [hbr']; split_ifs with h'
          · exact absurd h' heq
          · rfl
        congr 1
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private noncomputable def canonWalk {n : Nat} (P : DetBP n) (u : Nat)
    (hu : u < P.nodes.length) : List (Nat × Fin n × Bool) :=
  match hnd : P.nodes[u] with
  | .sink _ => []
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      if ∀ x : Fin n → Bool, P.evalFrom x lo hch.1 = P.evalFrom x hi hch.2 then
        (u, v, false) :: canonWalk P lo hch.1
      else
        []
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private theorem canonWalk_spec {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length) :
    P.Walk u (canonIdx P u hu) (canonWalk P u hu) := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hc : canonWalk P u hu = [] := by
        rw [canonWalk]; split <;> [rfl; next heq => rw [hnd] at heq; cases heq]
      rw [hc, canonIdx_sink P hu hnd]
      exact ⟨rfl, hu⟩
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have hc : canonWalk P u hu =
          if ∀ x : Fin n → Bool, P.evalFrom x lo hch.1 = P.evalFrom x hi hch.2 then
            (u, v, false) :: canonWalk P lo hch.1
          else [] := by
        conv_lhs => rw [canonWalk]
        split
        · next heq => rw [hnd] at heq; cases heq
        · next v' lo' hi' heq =>
            rw [hnd] at heq; injection heq with hv hlo hhi; subst hv hlo hhi; rfl
      rw [hc, canonIdx_branch P hu hnd]
      split_ifs with heq
      · exact ⟨rfl, hu, lo, hi, hnd, canonWalk_spec P lo hch.1⟩
      · exact ⟨rfl, hu⟩
termination_by P.maxRank - P.rank u
decreasing_by
  omega

private noncomputable def trimDetBP {n : Nat} (P : DetBP n) : DetBP n where
  nodes := List.ofFn fun u : Fin P.nodes.length =>
    match hnd : P.nodes[u.1] with
    | .sink b => .sink b
    | .branch v lo hi =>
        have hch := P.children_lt u.1 u.isLt v lo hi hnd
        .branch v (canonIdx P lo hch.1) (canonIdx P hi hch.2)
  start := canonIdx P P.start P.start_lt
  start_lt := by rw [List.length_ofFn]; exact canonIdx_lt P P.start P.start_lt
  children_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split at hnd
    · cases hnd
    · next v' lo' hi' hbr =>
        injection hnd with _ hlo hhi
        subst hlo hhi
        rw [List.length_ofFn]
        exact ⟨canonIdx_lt P lo' _, canonIdx_lt P hi' _⟩
  rank := P.rank
  rank_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split at hnd
    · cases hnd
    · next v' lo' hi' hbr =>
        injection hnd with _ hlo hhi
        subst hlo hhi
        have hrk := P.rank_lt u hu v' lo' hi' hbr
        have h1 := canonIdx_rank_le P lo' (P.children_lt u hu v' lo' hi' hbr).1
        have h2 := canonIdx_rank_le P hi' (P.children_lt u hu v' lo' hi' hbr).2
        omega

private theorem trimDetBP_evalFrom {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu : u < P.nodes.length) :
    let cu := canonIdx P u hu
    have hcu : cu < (trimDetBP P).nodes.length := by
      simpa [trimDetBP, List.length_ofFn] using canonIdx_lt P u hu
    (trimDetBP P).evalFrom x cu hcu = P.evalFrom x u hu := by
  intro cu hcu
  have hcult : cu < P.nodes.length := canonIdx_lt P u hu
  match hnd : P.nodes[cu] with
  | .sink b =>
      have hnd' : (trimDetBP P).nodes[cu] = .sink b := by
        simp only [trimDetBP, List.getElem_ofFn]
        split
        · next b' heq => rw [hnd] at heq; injection heq with hb; subst hb; rfl
        · next v lo hi heq => rw [hnd] at heq; cases heq
      rw [DetBP.evalFrom_sink (trimDetBP P) x hcu hnd',
        ← canonIdx_evalFrom P x u hu,
        DetBP.evalFrom_sink P x hcult hnd]
  | .branch v lo hi =>
      have hch := P.children_lt cu hcult v lo hi hnd
      have hrk := P.rank_lt cu hcult v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have _hrm2 := P.rank_le_maxRank hch.2
      have hnd' : (trimDetBP P).nodes[cu] =
          .branch v (canonIdx P lo hch.1) (canonIdx P hi hch.2) := by
        simp only [trimDetBP, List.getElem_ofFn]
        split
        · next b heq => rw [hnd] at heq; cases heq
        · next v' lo' hi' heq =>
            rw [hnd] at heq; injection heq with hv hlo hhi; subst hv hlo hhi; rfl
      rw [DetBP.evalFrom_branch (trimDetBP P) x hcu hnd']
      rw [← canonIdx_evalFrom P x u hu, DetBP.evalFrom_branch P x hcult hnd]
      have hrk_cu : P.rank u ≤ P.rank cu := canonIdx_rank_le P u hu
      have hih_lo := trimDetBP_evalFrom P x lo hch.1
      have hih_hi := trimDetBP_evalFrom P x hi hch.2
      cases x v
      · exact hih_lo
      · exact hih_hi
termination_by P.maxRank - P.rank u
decreasing_by
  all_goals omega

private theorem trimDetBP_walk_lift {n : Nat} (P : DetBP n) :
    ∀ (p : List (Nat × Fin n × Bool)) (u v : Nat) (hu : u < P.nodes.length),
      (trimDetBP P).Walk (canonIdx P u hu) v p →
      ∃ p' : List (Nat × Fin n × Bool),
        P.Walk u v p' ∧
        (p.map (fun s => s.2.1)).Sublist (p'.map (fun s => s.2.1)) ∧
        ∃ hv : v < P.nodes.length, canonIdx P v hv = v := by
  intro p
  induction p with
  | nil =>
      intro u v hu hw
      rcases hw with ⟨rfl, _⟩
      exact ⟨canonWalk P u hu, canonWalk_spec P u hu, List.nil_sublist _,
        canonIdx_lt P u hu, canonIdx_idem P u hu⟩
  | cons s rest ih =>
      intro u v hu hw
      rcases hw with ⟨hsu, hcu_len, lo', hi', hbr', hrest⟩
      have hcu_lt : canonIdx P u hu < P.nodes.length := canonIdx_lt P u hu
      simp only [trimDetBP, List.getElem_ofFn] at hbr'
      split at hbr'
      · cases hbr'
      · next v0 lo0 hi0 hnd0 =>
          injection hbr' with hv0 hlo0 hhi0
          subst hv0 hlo0 hhi0
          have hch0 := P.children_lt (canonIdx P u hu) hcu_lt s.2.1 lo0 hi0 hnd0
          have hstep_walk : P.Walk (canonIdx P u hu) (if s.2.2 then hi0 else lo0)
              [(canonIdx P u hu, s.2.1, s.2.2)] :=
            ⟨rfl, hcu_lt, lo0, hi0, hnd0,
              ⟨rfl, by cases s.2.2 <;> [exact hch0.1; exact hch0.2]⟩⟩
          have hrest' : (trimDetBP P).Walk
              (canonIdx P (if s.2.2 then hi0 else lo0)
                (by cases s.2.2 <;> [exact hch0.1; exact hch0.2]))
              v rest := by
            cases hdir : s.2.2 <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            · exact hrest
            · exact hrest
          obtain ⟨p_rest, hwr, hsub, hv_lt, hvid⟩ :=
            ih (if s.2.2 then hi0 else lo0) v (by cases s.2.2 <;> [exact hch0.1; exact hch0.2])
              hrest'
          refine ⟨(canonWalk P u hu ++ [(canonIdx P u hu, s.2.1, s.2.2)]) ++ p_rest,
            ((canonWalk_spec P u hu).append hstep_walk).append hwr, ?_, hv_lt, hvid⟩
          simp only [List.map_cons, List.map_append]
          have hs_sub : [s.2.1].Sublist
              ((canonWalk P u hu).map (fun t => t.2.1) ++ [s.2.1]) :=
            List.sublist_append_right _ _
          have hcomb := List.Sublist.append hs_sub hsub
          simpa [List.singleton_append] using hcomb

/-- Non-redundant pruning of `P : SyntacticROBP n`: preserves `eval`, `IsReadOnce`, and `size`
(`= P.size`), while ensuring every reachable branch node `u` has distinct `0`- and `1`-subfunctions. -/
noncomputable def trimRedundant {n : Nat} (P : SyntacticROBP n) : SyntacticROBP n where
  toDetBP := trimDetBP P.toDetBP
  readOnce v p hw := by
    obtain ⟨p', hw', hsub, _, _⟩ :=
      trimDetBP_walk_lift P.toDetBP p P.toDetBP.start v P.toDetBP.start_lt hw
    exact hsub.nodup (P.readOnce v p' hw')

/-- Complete specification of `trimRedundant P`:
1. `(trimRedundant P).size ≤ P.size` (in fact equal),
2. `(trimRedundant P).eval x = P.eval x` for all `x`,
3. For every node `u` reachable from `start` in `trimRedundant P` that is a `.branch v lo hi`,
   there exists `x` with `(trimRedundant P).toDetBP.evalFrom x lo ≠ evalFrom x hi`. -/
theorem trimRedundant_spec {n : Nat} (P : SyntacticROBP n) :
    (trimRedundant P).size ≤ P.size ∧
    (∀ x : Fin n → Bool, (trimRedundant P).eval x = P.eval x) ∧
    (∀ u p, (trimRedundant P).toDetBP.Walk (trimRedundant P).toDetBP.start u p →
      ∀ hu : u < (trimRedundant P).toDetBP.nodes.length,
        ∀ v lo hi, (hbr : (trimRedundant P).toDetBP.nodes[u] = .branch v lo hi) →
          have hch := (trimRedundant P).toDetBP.children_lt u hu v lo hi hbr
          ∃ x : Fin n → Bool,
            (trimRedundant P).toDetBP.evalFrom x lo hch.1 ≠
            (trimRedundant P).toDetBP.evalFrom x hi hch.2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [trimRedundant, SyntacticROBP.size, DetBP.size, trimDetBP, List.length_ofFn]
  · intro x
    exact trimDetBP_evalFrom P.toDetBP x P.toDetBP.start P.toDetBP.start_lt
  · intro u p hw hu v lo hi hbr
    obtain ⟨_, _, _, hu_orig, huid⟩ :=
      trimDetBP_walk_lift P.toDetBP p P.toDetBP.start u P.toDetBP.start_lt hw
    have hbr_orig := hbr
    simp only [trimRedundant, trimDetBP, List.getElem_ofFn] at hbr_orig
    split at hbr_orig
    · cases hbr_orig
    · next v0 lo0 hi0 hnd0 =>
        injection hbr_orig with hv0 hlo0 hhi0
        rw [hv0] at hnd0
        subst hlo0 hhi0
        have hget : P.toDetBP.nodes[canonIdx P.toDetBP u hu_orig]? = some (.branch v lo0 hi0) := by
          rw [huid, List.getElem?_eq_getElem hu_orig, hnd0]
        have hnd_canon : P.toDetBP.nodes[canonIdx P.toDetBP u hu_orig]'(canonIdx_lt P.toDetBP u hu_orig) =
            .branch v lo0 hi0 :=
          Option.some.inj ((List.getElem?_eq_getElem (canonIdx_lt P.toDetBP u hu_orig)).symm.trans hget)
        obtain ⟨x, hx⟩ := canonIdx_not_redundant P.toDetBP u hu_orig hnd_canon
        refine ⟨x, ?_⟩
        have hch0 := P.toDetBP.children_lt (canonIdx P.toDetBP u hu_orig)
          (canonIdx_lt P.toDetBP u hu_orig) v lo0 hi0 hnd_canon
        have hev_lo := trimDetBP_evalFrom P.toDetBP x lo0 hch0.1
        have hev_hi := trimDetBP_evalFrom P.toDetBP x hi0 hch0.2
        have h1 : (trimRedundant P).toDetBP.evalFrom x (canonIdx P.toDetBP lo0 _)
            ((trimRedundant P).toDetBP.children_lt u hu v (canonIdx P.toDetBP lo0 _)
              (canonIdx P.toDetBP hi0 _) hbr).1 =
            P.toDetBP.evalFrom x lo0 (P.toDetBP.children_lt (canonIdx P.toDetBP u hu_orig)
              (canonIdx_lt P.toDetBP u hu_orig) v lo0 hi0 hnd_canon).1 := by
          change (trimDetBP P.toDetBP).evalFrom x _ _ = _
          convert hev_lo
        have h2 : (trimRedundant P).toDetBP.evalFrom x (canonIdx P.toDetBP hi0 _)
            ((trimRedundant P).toDetBP.children_lt u hu v (canonIdx P.toDetBP lo0 _)
              (canonIdx P.toDetBP hi0 _) hbr).2 =
            P.toDetBP.evalFrom x hi0 (P.toDetBP.children_lt (canonIdx P.toDetBP u hu_orig)
              (canonIdx_lt P.toDetBP u hu_orig) v lo0 hi0 hnd_canon).2 := by
          change (trimDetBP P.toDetBP).evalFrom x _ _ = _
          convert hev_hi
        rw [h1, h2]
        exact hx

end TrimRedundant

end PNP.Bollig08DSAOptimalROBPCore
