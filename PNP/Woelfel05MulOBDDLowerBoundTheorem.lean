/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Woelfel05UniversalHashSpreadCore

/-!
# Woelfel (`2005`) Order-Independent OBDD Lower Bounds for Integer Multiplication

This module proves the complete order-independent OBDD lower-bound suite of Philipp Woelfel,
*"New Bounds on the OBDD-Size of Integer Multiplication via Universal Hashing"* (*ECCC TR00-046*,
2000; *STACS 2001*, LNCS 2010, `doi:10.1007/3-540-44693-1_49`; *Journal of Computer and System
Sciences* 71(4):520–534, 2005, `doi:10.1016/j.jcss.2005.05.004`), directly over concrete
`PNP.Bryant86OBDDCore.OBDD` DAGs with zero external black boxes.

## Main Components

1. **Binary Arithmetic & Multiplication Bit Functions (`Definition 2`):**
   - `bitsToNat`, `natToBits`, `natBit`, `mulBit k n` (`MUL_{k,n}`), and fixed-multiplicand
     `mulFixed k n a` (`MUL^a_{k,n}`), together with exact `bddRestrict` single-bit restriction
     bridges (`bddRestrict_mulBit_eval`).
2. **Non-Constant Cut-Width Lower Bound (`2 * |S| + 1`, `[W05-E3]`) & Exact Sub-OBDD Restriction:**
   - `obdd_size_ge_two_mul_nonconst_cofactors_add_one`: for any well-ordered `OBDD n`, if `S` is a
     nonempty family of prefix assignments at cut `c` yielding pairwise distinct **non-constant**
     cofactors, then `2 * S.card + 1 ≤ G.size` (explicitly guarding against sink double-counting).
   - `restrictSubOBDD`: exact restriction of any `WellOrdered π G` along an injective variable
     embedding `emb : Fin M → Fin N` fixing all other variables, preserving `WellOrdered` under the
     induced relative ordering `π'` with exact vertex count equal to `keptBranchNodes + sinkNodes`.
3. **Carry Isolation (`Eq. (3)`), Repaired Mod-`2^k` `N'`, & `[W05-E2/E3]` Refutations:**
   - `woelfel05_eq3_carry_isolation`: exact carry isolation `[f(p) + f(q)]_{k-1} = [a(p+q)]_{n-1}`
     for even `f(p), f(q)` and **`k ≥ 2`**.
   - `woelfel05_e2_k1_carry_refutation`: explicit refutation at `n = 2, k = 1, a = 1, p = 1, q = 1`
     showing `Eq. (3)` fails when `k = 1` (`n ∈ {14, 15}`).
   - `woelfel05_e2_zero_Nprime_refutation`: explicit refutation at `k = 3` showing the printed
     `2 ^ k - f(p)` definition loses `0 ∈ f(M')`, repaired via `(2 ^ k - f(p)) % 2 ^ k`.
4. **Main Lower-Bound Theorems (`Theorem 4`, `Theorem 1`, `Corollary 1`, `[W05-E4]`):**
   - `woelfel05_theorem4_mulFixed_obdd_lb`: for every `n ≥ 1` and every variable ordering `π`, there
     exists `a < 2 ^ n` such that every `π`-OBDD `G` computing `MUL^a_{n-1,n}` satisfies
     `2 ^ (n / 2) ≤ 192 * (G.size - 1)` and `2 ^ (n / 2) / 192 + 1 ≤ G.size` (uniformly covering
     both even and odd `n ≥ 16` via single-bit zero-fixing, and discharging `1 ≤ n ≤ 15` directly
     by `G.size ≥ 3`).
   - `woelfel05_theorem1_mul_obdd_lb`: for every `n ≥ 1`, every variable ordering `π`, and every
     `π`-OBDD `G` computing `MUL_{n-1,n}`, `2 ^ (n / 2) ≤ 96 * G.size` and
     `2 ^ (n / 2) / 96 ≤ G.size` via exact disjoint `V_x / V_y` internal-node decomposition.
   - `woelfel05_corollary1_low_bit_obdd_lb` & `woelfel05_corollary1_high_bit_obdd_lb`: for all
     `1 ≤ k ≤ n`, every OBDD computing `MUL_{k-1,n}` or `MUL_{2*n-k-1,n}` satisfies
     `2 ^ (k / 2) ≤ 96 * G.size` and `2 ^ (k / 2) / 96 ≤ G.size`.
-/

set_option autoImplicit false

namespace PNP.Woelfel05MulOBDDLowerBoundTheorem

open scoped BigOperators
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Woelfel05UniversalHashSpreadCore

/-! ## Section 1: Binary Representation & Multiplication Bit Functions (`Definition 2`) -/

/-- Decodes an `n`-bit LSB-first Boolean vector `x : Fin n → Bool` into a natural number `< 2 ^ n`. -/
def bitsToNat {n : Nat} (x : Fin n → Bool) : Nat :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Encodes a natural number `m` into its `n` least significant bits (`Fin n → Bool`, LSB-first). -/
def natToBits (n m : Nat) : Fin n → Bool :=
  fun i => m.testBit i.val

/-- Extracts bit `j` (`[m]_j`, `0`-indexed from LSB) of natural number `m`. -/
def natBit (m j : Nat) : Bool :=
  m.testBit j

/-- Bit extraction via division and modulo: `natBit m j = decide ((m / 2 ^ j) % 2 = 1)`. -/
theorem natBit_eq_decide (m j : Nat) : natBit m j = decide ((m / 2 ^ j) % 2 = 1) := by
  unfold natBit
  rw [Nat.testBit_eq_decide_div_mod_eq]

/-- Exact upper bound `bitsToNat x < 2 ^ n`. -/
theorem bitsToNat_lt {n : Nat} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i : Fin m => x i.castSucc)
    unfold bitsToNat at hlt
    dsimp only [Fin.val_castSucc, Fin.val_last] at hlt ⊢
    rw [pow_succ]
    cases x (Fin.last m) <;> simp <;> omega

/-- Splitting `bitsToNat` on `n + 1` bits into low `n` bits plus `x (Fin.last n) * 2 ^ n`. -/
theorem bitsToNat_succ {n : Nat} (x : Fin (n + 1) → Bool) :
    bitsToNat x = bitsToNat (fun i : Fin n => x i.castSucc) +
      if x (Fin.last n) then 2 ^ n else 0 := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  rfl

/-- `bitsToNat (natToBits n m) = m % 2 ^ n`. -/
theorem bitsToNat_natToBits_mod (n m : Nat) : bitsToNat (natToBits n m) = m % 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ k ih =>
    rw [bitsToNat_succ]
    have hlow : (fun i : Fin k => natToBits (k + 1) m i.castSucc) = natToBits k m := by
      funext i; rfl
    rw [hlow, ih]
    have hbit : natToBits (k + 1) m (Fin.last k) = decide ((m / 2 ^ k) % 2 = 1) :=
      natBit_eq_decide m k
    rw [hbit]
    have hdiv : m % 2 ^ (k + 1) = (m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k := by
      have h1 : m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := by
        have := Nat.div_add_mod m (2 ^ k); linarith
      have h2 : m / 2 ^ k = 2 * ((m / 2 ^ k) / 2) + (m / 2 ^ k) % 2 := by
        have := Nat.div_add_mod (m / 2 ^ k) 2; linarith
      have h3 : m = ((m / 2 ^ k) / 2) * 2 ^ (k + 1) + ((m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k) := by
        calc m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := h1
          _ = (2 * ((m / 2 ^ k) / 2) + (m / 2 ^ k) % 2) * 2 ^ k + m % 2 ^ k := by
              conv_lhs => rw [h2]
          _ = ((m / 2 ^ k) / 2) * 2 ^ (k + 1) + ((m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k) := by
              rw [pow_succ]; ring
      have hlt : (m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k < 2 ^ (k + 1) := by
        have hlt1 : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hlt2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [pow_succ]
        have : (m / 2 ^ k) % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hdiv]
    have hmod2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (m / 2 ^ k) % 2 = 1
    · simp [h1]; omega
    · have h0 : (m / 2 ^ k) % 2 = 0 := by omega
      simp [h0]

/-- Exact round-trip `bitsToNat (natToBits n m) = m` for `m < 2 ^ n`. -/
theorem bitsToNat_natToBits {n m : Nat} (hm : m < 2 ^ n) : bitsToNat (natToBits n m) = m := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hm]

/-- Exact inverse `natToBits n (bitsToNat x) = x`. -/
theorem natToBits_bitsToNat {n : Nat} (x : Fin n → Bool) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    rw [bitsToNat_succ]
    set low := bitsToNat (fun j : Fin k => x j.castSucc)
    have hlow_lt : low < 2 ^ k := bitsToNat_lt _
    refine Fin.lastCases ?_ ?_ i
    · change natBit (low + if x (Fin.last k) then 2 ^ k else 0) k = x (Fin.last k)
      rw [natBit_eq_decide]
      cases hx : x (Fin.last k)
      · simp [Nat.div_eq_of_lt hlow_lt]
      · simp only [↓reduceIte]
        have hdiv : (low + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow_lt]
        rw [hdiv]; decide
    · intro j
      have hmod : (low + if x (Fin.last k) then 2 ^ k else 0) % 2 ^ k = low := by
        cases x (Fin.last k)
        · simp [Nat.mod_eq_of_lt hlow_lt]
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlow_lt]
      have hbit_eq : natBit (low + if x (Fin.last k) then 2 ^ k else 0) j.val = natBit low j.val := by
        unfold natBit
        have h1 := Nat.testBit_mod_two_pow (low + if x (Fin.last k) then 2 ^ k else 0) k j.val
        rw [hmod] at h1
        have h2 : decide (j.val < k) = true := decide_eq_true j.isLt
        rw [h2, Bool.true_and] at h1
        exact h1.symm
      change natBit (low + if x (Fin.last k) then 2 ^ k else 0) j.val = x j.castSucc
      rw [hbit_eq]
      exact congrFun (ih (fun r : Fin k => x r.castSucc)) j

/-- `bitsToNat` is injective on `Fin n → Bool`. -/
theorem bitsToNat_injective {n : Nat} : Function.Injective (@bitsToNat n) := by
  intro x y heq
  rw [← natToBits_bitsToNat x, ← natToBits_bitsToNat y, heq]

/-- Disjoint bit-support addition: if `x` and `y` never share a `true` coordinate, then
`bitsToNat (x || y) = bitsToNat x + bitsToNat y`. -/
theorem bitsToNat_or_of_disjoint {n : Nat} {x y : Fin n → Bool}
    (hdisj : ∀ i : Fin n, ¬ (x i = true ∧ y i = true)) :
    bitsToNat (fun i => x i || y i) = bitsToNat x + bitsToNat y := by
  unfold bitsToNat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := hdisj i
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- The `k`-th output bit of `n`-bit integer multiplication (`MUL_{k,n}`): inputs `z 0 .. z (n-1)`
encode `x` (LSB-first) and `z n .. z (2n-1)` encode `y` (LSB-first). -/
def mulBit (k n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  let x := bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩)
  let y := bitsToNat (fun i : Fin n => z ⟨n + i.val, by omega⟩)
  natBit (x * y) k

/-- Fixed-multiplicand multiplication bit (`MUL^a_{k,n}(x) = [a * x]_k`). -/
def mulFixed (k n a : Nat) (x : Fin n → Bool) : Bool :=
  natBit (a * bitsToNat x) k

/-- Exact compatibility of `Bryant86CanonicityAndApplyCore.bddRestrict` with fixing a single
input bit of any well-ordered OBDD computing `mulBit k n`. -/
theorem bddRestrict_mulBit_eval {k n : Nat} {π : Equiv.Perm (Fin (2 * n))} {G : OBDD (2 * n)}
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = mulBit k n z)
    (v : Fin (2 * n)) (val : Bool) (z : Fin (2 * n) → Bool) :
    evalOBDD (bddRestrict G v val) z = mulBit k n (Function.update z v val) ∧
    (bddRestrict G v val).size ≤ G.size :=
  ⟨by rw [bddRestrict_eval hwo v val z, heval], (bddRestrict_linear_size hwo v val).1⟩

/-- For `n ≥ 1`, `mulFixed (n - 1) n 1` is non-constant (`0 ↦ false`, `2 ^ (n - 1) ↦ true`). -/
theorem mulFixed_one_nonconst {n : Nat} (hn : 1 ≤ n) :
    mulFixed (n - 1) n 1 (fun _ => false) = false ∧
    mulFixed (n - 1) n 1 (natToBits n (2 ^ (n - 1))) = true := by
  constructor
  · unfold mulFixed bitsToNat
    simp [natBit]
  · unfold mulFixed
    have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [bitsToNat_natToBits hlt, Nat.one_mul, natBit_eq_decide,
        Nat.div_self (Nat.pow_pos (by decide))]
    decide

/-- For `n ≥ 1`, `mulBit (n - 1) n` is non-constant. -/
theorem mulBit_middle_nonconst {n : Nat} (hn : 1 ≤ n) :
    mulBit (n - 1) n (fun _ => false) = false ∧
    mulBit (n - 1) n (fun j => decide (j.val = 0 ∨ j.val = n + (n - 1))) = true := by
  constructor
  · unfold mulBit bitsToNat
    simp [natBit]
  · unfold mulBit
    have hx : bitsToNat (fun i : Fin n =>
        decide (i.val = 0 ∨ i.val = n + (n - 1))) = 1 := by
      have heq : (fun i : Fin n => decide (i.val = 0 ∨ i.val = n + (n - 1))) = natToBits n 1 := by
        funext i
        change decide (i.val = 0 ∨ i.val = n + (n - 1)) = natBit 1 i.val
        rw [natBit_eq_decide]
        by_cases hi : i.val = 0
        · simp [hi]
        · have hge : 2 ≤ 2 ^ i.val := by
            have : 2 ^ 1 ≤ 2 ^ i.val := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have hdiv0 : 1 / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega)
          have hne2 : i.val ≠ n + (n - 1) := by omega
          simp [hi, hne2, hdiv0]
      rw [heq, bitsToNat_natToBits (by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; omega)]
    have hy : bitsToNat (fun i : Fin n =>
        decide (n + i.val = 0 ∨ n + i.val = n + (n - 1))) = 2 ^ (n - 1) := by
      have heq : (fun i : Fin n => decide (n + i.val = 0 ∨ n + i.val = n + (n - 1))) =
          natToBits n (2 ^ (n - 1)) := by
        funext i
        unfold natToBits
        rw [Nat.testBit_two_pow]
        have hne0 : n + i.val ≠ 0 := by omega
        by_cases hi : i.val = n - 1
        · simp [hi]
        · have hi' : n - 1 ≠ i.val := fun h => hi h.symm
          simp [hi']
          omega
      rw [heq, bitsToNat_natToBits (Nat.pow_lt_pow_right (by decide) (by omega))]
    change natBit (bitsToNat (fun i : Fin n => decide (i.val = 0 ∨ i.val = n + (n - 1))) *
      bitsToNat (fun i : Fin n => decide (n + i.val = 0 ∨ n + i.val = n + (n - 1)))) (n - 1) = true
    rw [hx, hy, Nat.one_mul, natBit_eq_decide, Nat.div_self (Nat.pow_pos (by decide))]
    decide

/-! ## Section 2: Non-Constant Cut-Width Bound (`2 * |S| + 1`, `[W05-E3]`) & Exact Sub-OBDD Restriction -/

/-- Evaluating a well-ordered node `u` on input `x` always reaches a terminal sink labeled
`evalNode nodes u x`. -/
theorem exists_sink_of_evalNode {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) :
    ∀ (k u : Nat) (_hu : u < nodes.length) (x : Fin n → Bool),
      n - idxRank π nodes u ≤ k →
      ∃ s : Fin nodes.length, nodes[s.val] = .sink (evalNode nodes u x)
  | 0, u, hu, x, hk => by
    have hle := idxRank_le π nodes u
    have hrk : idxRank π nodes u = n := by omega
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      exact ⟨⟨u, hu⟩, by rw [evalNode_sink nodes u b hget x, hnd]⟩
    | branch v lo hi =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrk
      have hlt := (π.symm v).isLt
      simp [nodeRank] at hrk
      omega
  | k + 1, u, hu, x, hk => by
    cases hnd : nodes[u] with
    | sink b =>
      have hget : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      exact ⟨⟨u, hu⟩, by rw [evalNode_sink nodes u b hget x, hnd]⟩
    | branch v lo hi =>
      have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hc := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk
      simp only [nodeRank] at hk
      rw [evalNode_branch hwo hget x]
      cases x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact exists_sink_of_evalNode hwo k lo hc.1 x (by omega)
      · simp only [↓reduceIte]
        exact exists_sink_of_evalNode hwo k hi hc.2.1 x (by omega)

/-- Any well-ordered OBDD computing a non-constant Boolean function has at least `2` sink nodes and
at least `3` total nodes. -/
theorem obdd_sinks_and_size_of_nonconst {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {x₀ x₁ : Fin n → Bool}
    (h0 : evalOBDD G x₀ = false) (h1 : evalOBDD G x₁ = true) :
    2 ≤ (sinkNodes G).card ∧ 3 ≤ G.size := by
  obtain ⟨s₀, hs₀⟩ := exists_sink_of_evalNode hwo.nodes_wo n G.root hwo.root_lt x₀ (by omega)
  obtain ⟨s₁, hs₁⟩ := exists_sink_of_evalNode hwo.nodes_wo n G.root hwo.root_lt x₁ (by omega)
  have hs₀_get : G.nodes[s₀.val]? = some (.sink false) := by
    rw [List.getElem?_eq_getElem s₀.isLt, hs₀]; exact congrArg (some ∘ BDDNode.sink) h0
  have hs₁_get : G.nodes[s₁.val]? = some (.sink true) := by
    rw [List.getElem?_eq_getElem s₁.isLt, hs₁]; exact congrArg (some ∘ BDDNode.sink) h1
  let s₀' : Fin G.size := ⟨s₀.val, s₀.isLt⟩
  let s₁' : Fin G.size := ⟨s₁.val, s₁.isLt⟩
  have hne01 : s₀' ≠ s₁' := by
    intro heq
    have hv : s₀.val = s₁.val := congrArg Fin.val heq
    rw [hv, hs₁_get] at hs₀_get; cases hs₀_get
  have hs₀_mem : s₀' ∈ sinkNodes G := by
    unfold sinkNodes; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp only [s₀']; rw [hs₀_get]⟩
  have hs₁_mem : s₁' ∈ sinkNodes G := by
    unfold sinkNodes; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp only [s₁']; rw [hs₁_get]⟩
  have htwo_sinks : 2 ≤ (sinkNodes G).card := by
    have hsub : ({s₀', s₁'} : Finset (Fin G.size)) ⊆ sinkNodes G := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    calc 2 = ({s₀', s₁'} : Finset (Fin G.size)).card := (Finset.card_pair hne01).symm
      _ ≤ (sinkNodes G).card := Finset.card_le_card hsub
  let rFin : Fin G.size := ⟨G.root, hwo.root_lt⟩
  have hr_ne0 : rFin ≠ s₀' := by
    intro heq
    have hv : G.root = s₀.val := congrArg Fin.val heq
    have hget : G.nodes[G.root]? = some (.sink false) := by rw [hv]; exact hs₀_get
    have := evalNode_sink G.nodes G.root false hget x₁
    change evalOBDD G x₁ = false at this
    rw [h1] at this; cases this
  have hr_ne1 : rFin ≠ s₁' := by
    intro heq
    have hv : G.root = s₁.val := congrArg Fin.val heq
    have hget : G.nodes[G.root]? = some (.sink true) := by rw [hv]; exact hs₁_get
    have := evalNode_sink G.nodes G.root true hget x₀
    change evalOBDD G x₀ = true at this
    rw [h0] at this; cases this
  have hthree : 3 ≤ G.size := by
    have hnotmem : rFin ∉ ({s₀', s₁'} : Finset (Fin G.size)) := by
      simp [hr_ne0, hr_ne1]
    have hcard3 : ({rFin, s₀', s₁'} : Finset (Fin G.size)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hne01]
    calc 3 = ({rFin, s₀', s₁'} : Finset (Fin G.size)).card := hcard3.symm
      _ ≤ (Finset.univ : Finset (Fin G.size)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.size := Fintype.card_fin G.size
  exact ⟨htwo_sinks, hthree⟩

/-- In a reduced OBDD (`NoDuplicate`), there are at most `2` terminal sink vertices. -/
theorem robdd_sinkNodes_card_le_two {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) : (sinkNodes G).card ≤ 2 := by
  let lbl : Fin G.size → Bool := fun u =>
    match G.nodes[u.val]? with
    | some (.sink b) => b
    | _ => false
  have hinj : Set.InjOn lbl (sinkNodes G) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe] at hu₁ hu₂
    simp only [sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rw [List.getElem?_eq_getElem u₁.isLt] at hu₁
    rw [List.getElem?_eq_getElem u₂.isLt] at hu₂
    cases h1 : G.nodes[u₁.val]'u₁.isLt with
    | branch _ _ _ => rw [h1] at hu₁; simp at hu₁
    | sink b₁ =>
      cases h2 : G.nodes[u₂.val]'u₂.isLt with
      | branch _ _ _ => rw [h2] at hu₂; simp at hu₂
      | sink b₂ =>
        have hb : b₁ = b₂ := by
          dsimp only [lbl] at heq
          rw [List.getElem?_eq_getElem u₁.isLt, h1, List.getElem?_eq_getElem u₂.isLt, h2] at heq
          exact heq
        subst hb
        exact Fin.ext (hred.noDuplicate u₁.val u₂.val u₁.isLt u₂.isLt (by rw [h1, h2]))
  calc (sinkNodes G).card
      = ((sinkNodes G).image lbl).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

/-- If `walkPrefixFuel` starts from a vertex `u` with `idxRank < cut`, then its terminal cut vertex
has a direct parent `p` with `idxRank p < cut` (`Step nodes p w`). -/
theorem walkPrefixFuel_has_parent_in_top {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) {cut : Nat} (hcut : cut ≤ n)
    (α : Fin cut → Bool) :
    ∀ (fuel u : Nat) (_hu : u < nodes.length),
      n - idxRank π nodes u ≤ fuel →
      idxRank π nodes u < cut →
      ∃ p : Fin nodes.length, idxRank π nodes p.val < cut ∧
        Step nodes p.val (walkPrefixFuel π nodes cut α fuel u)
  | 0, u, _, hfuel, hlt => by omega
  | fuel + 1, u, hu, hfuel, hlt => by
    unfold walkPrefixFuel
    rw [List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b =>
      rw [idxRank_getElem π nodes u hu, hnd] at hlt
      simp [nodeRank] at hlt; omega
    | branch v lo hi =>
      have hv_lt : (π.symm v).val < cut := by
        rw [idxRank_getElem π nodes u hu, hnd] at hlt
        simpa [nodeRank] using hlt
      have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hc := hwo u hu v lo hi hnd
      simp only [hv_lt, ↓reduceDIte]
      set nxt := if α ⟨(π.symm v).val, hv_lt⟩ then hi else lo
      have hnxt_lt : nxt < nodes.length := by
        dsimp only [nxt]; cases α ⟨(π.symm v).val, hv_lt⟩ <;> [exact hc.1; exact hc.2.1]
      have hnxt_rk : idxRank π nodes u < idxRank π nodes nxt := by
        rw [idxRank_getElem π nodes u hu, hnd]
        dsimp only [nxt, nodeRank]
        cases α ⟨(π.symm v).val, hv_lt⟩ <;> [exact hc.2.2.1; exact hc.2.2.2]
      have hstep : Step nodes u nxt := by
        cases hα : α ⟨(π.symm v).val, hv_lt⟩
        · simpa [nxt, hα] using Step.lo hget
        · simpa [nxt, hα] using Step.hi hget
      by_cases hnxt_top : idxRank π nodes nxt < cut
      · exact walkPrefixFuel_has_parent_in_top hwo hcut α fuel nxt hnxt_lt (by omega) hnxt_top
      · have hstay : walkPrefixFuel π nodes cut α fuel nxt = nxt := by
          cases fuel with
          | zero => rfl
          | succ f' =>
            unfold walkPrefixFuel
            rw [List.getElem?_eq_getElem hnxt_lt]
            cases hnd2 : nodes[nxt]'hnxt_lt with
            | sink _ => rfl
            | branch v2 lo2 hi2 =>
              have hge2 : ¬ (π.symm v2).val < cut := by
                rw [idxRank_getElem π nodes nxt hnxt_lt, hnd2] at hnxt_top
                simpa [nodeRank] using hnxt_top
              simp [hge2]
        rw [hstay]
        exact ⟨⟨u, hu⟩, hlt, hstep⟩

/-- **Woelfel (`2005`) Cut-Width Lower Bound with `[W05-E3]` Non-Constancy Guard:**
For any well-ordered `OBDD n`, cut `cut ≤ n`, and nonempty set `S` of prefix assignments whose
cofactors are pairwise distinct and **all non-constant**, we have `2 * S.card + 1 ≤ G.size`. -/
theorem obdd_size_ge_two_mul_nonconst_cofactors_add_one {n : Nat} {π : Equiv.Perm (Fin n)}
    {G : OBDD n} (hwo : WellOrdered π G) {cut : Nat} (hcut : cut ≤ n)
    (S : Finset (Fin cut → Bool)) (hS_ne : S.Nonempty)
    (hdist : ∀ α ∈ S, ∀ β ∈ S, α ≠ β →
      cofactor π (evalOBDD G) cut α ≠ cofactor π (evalOBDD G) cut β)
    (hnc : ∀ α ∈ S, (∃ x₀, cofactor π (evalOBDD G) cut α x₀ = false) ∧
      (∃ x₁, cofactor π (evalOBDD G) cut α x₁ = true)) :
    2 * S.card + 1 ≤ G.size := by
  classical
  -- Reduce `G` first so `IsReduced π G'` holds and `G'.size ≤ G.size`.
  let G' := reduceOBDD π G
  have hred : IsReduced π G' := reduceOBDD_isReduced hwo
  have hev : evalOBDD G' = evalOBDD G := funext (reduceOBDD_eval hwo)
  have hsz_le : G'.size ≤ G.size := reduceOBDD_size_le hwo
  suffices hred_bound : 2 * S.card + 1 ≤ G'.size by omega
  let Top : Finset (Fin G'.size) := Finset.univ.filter (fun u => idxRank π G'.nodes u.val < cut)
  let walkFin : (Fin cut → Bool) → Fin G'.size :=
    fun α => ⟨walkPrefix π G' cut α, (walkPrefix_spec hred.wellOrdered hcut α).1⟩
  let Cut : Finset (Fin G'.size) := S.image walkFin
  let Sinks : Finset (Fin G'.size) := sinkNodes G'
  -- Step 1: `Cut.card = S.card`.
  have hCut_card : Cut.card = S.card := by
    apply Finset.card_image_of_injOn
    intro α hα β hβ heq
    rw [Finset.mem_coe] at hα hβ
    by_contra hne
    have hval : walkPrefix π G' cut α = walkPrefix π G' cut β := congrArg Fin.val heq
    have hcα := (walkPrefix_spec hred.wellOrdered hcut α).2.2
    have hcβ := (walkPrefix_spec hred.wellOrdered hcut β).2.2
    rw [hev] at hcα hcβ
    exact hdist α hα β hβ hne (hcα.symm.trans (by rw [hval]; exact hcβ))
  -- Step 2: `2 ≤ Sinks.card` from any `α₀ ∈ S`.
  have hSinks_ge2 : 2 ≤ Sinks.card := by
    obtain ⟨α₀, hα₀⟩ := hS_ne
    obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hnc α₀ hα₀
    have hev0 : evalOBDD G' (patchPrefix π cut α₀ x₀) = false := by rw [hev]; exact hx₀
    have hev1 : evalOBDD G' (patchPrefix π cut α₀ x₁) = true := by rw [hev]; exact hx₁
    exact (obdd_sinks_and_size_of_nonconst hred.wellOrdered hev0 hev1).1
  -- Step 3: Pairwise disjointness of `Top`, `Cut`, and `Sinks`.
  have hdisj_TC : Disjoint Top Cut := by
    rw [Finset.disjoint_left]
    intro u huT huC
    simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at huT
    simp only [Cut, Finset.mem_image] at huC
    obtain ⟨α, _, rfl⟩ := huC
    have hge := (walkPrefix_spec hred.wellOrdered hcut α).2.1
    dsimp only [walkFin] at huT
    omega
  have hdisj_TS : Disjoint Top Sinks := by
    rw [Finset.disjoint_left]
    intro u huT huS
    simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at huT
    simp only [Sinks, sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getElem?_eq_getElem u.isLt] at huS
    cases hnd : G'.nodes[u.val]'u.isLt with
    | branch _ _ _ => rw [hnd] at huS; simp at huS
    | sink b =>
      rw [idxRank_getElem π G'.nodes u.val u.isLt, hnd] at huT
      simp [nodeRank] at huT; omega
  have hdisj_CS : Disjoint Cut Sinks := by
    rw [Finset.disjoint_left]
    intro u huC huS
    simp only [Cut, Finset.mem_image] at huC
    obtain ⟨α, hα, rfl⟩ := huC
    simp only [Sinks, sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getElem?_eq_getElem (walkFin α).isLt] at huS
    cases hnd : G'.nodes[(walkFin α).val]'(walkFin α).isLt with
    | branch _ _ _ => rw [hnd] at huS; simp at huS
    | sink b =>
      have hget : G'.nodes[(walkFin α).val]? = some (.sink b) := by
        rw [List.getElem?_eq_getElem (walkFin α).isLt, hnd]
      have hspec := (walkPrefix_spec hred.wellOrdered hcut α).2.2
      rw [hev] at hspec
      obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hnc α hα
      have hb0 : b = false := by
        have := congrFun hspec x₀
        rw [evalNode_sink G'.nodes _ b hget x₀, hx₀] at this
        exact this
      have hb1 : b = true := by
        have := congrFun hspec x₁
        rw [evalNode_sink G'.nodes _ b hget x₁, hx₁] at this
        exact this
      rw [hb0] at hb1; cases hb1
  -- Step 4: `Cut.card ≤ Top.card + 1` via outgoing-edge count from `Top`.
  have hCut_le_Top : Cut.card ≤ Top.card + 1 := by
    by_cases hroot_top : idxRank π G'.nodes G'.root < cut
    · let rootFin : Fin G'.size := ⟨G'.root, hred.wellOrdered.root_lt⟩
      have hroot_mem : rootFin ∈ Top := by
        simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, rootFin]
        exact hroot_top
      let childOf : Fin G'.size × Bool → Nat := fun pb =>
        match G'.nodes[pb.1.val]? with
        | some (.branch _ lo hi) => if pb.2 then hi else lo
        | _ => pb.1.val
      have hsub_img : ((Top.erase rootFin) ∪ Cut).image Fin.val ⊆
          (Top ×ˢ (Finset.univ : Finset Bool)).image childOf := by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        rw [Finset.mem_union] at hv
        rcases hv with hvT | hvC
        · have hv_ne : v ≠ rootFin := (Finset.mem_erase.mp hvT).1
          have hv_inT : v ∈ Top := (Finset.mem_erase.mp hvT).2
          have hv_rk : idxRank π G'.nodes v.val < cut := by
            simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hv_inT; exact hv_inT
          have hreach := hred.allReachable v.val v.isLt
          rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨p, _, hpv⟩
          · exact False.elim (hv_ne (Fin.ext heq))
          · have hst := step_lt_and_rank hred.wellOrdered.nodes_wo hpv
            have hpT : (⟨p, hst.1⟩ : Fin G'.size) ∈ Top := by
              simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            cases hpv with
            | lo hget =>
              exact Finset.mem_image.mpr ⟨(⟨p, hst.1⟩, false),
                Finset.mem_product.mpr ⟨hpT, Finset.mem_univ _⟩, by simp [childOf, hget]⟩
            | hi hget =>
              exact Finset.mem_image.mpr ⟨(⟨p, hst.1⟩, true),
                Finset.mem_product.mpr ⟨hpT, Finset.mem_univ _⟩, by simp [childOf, hget]⟩
        · simp only [Cut, Finset.mem_image] at hvC
          obtain ⟨α, _, rfl⟩ := hvC
          obtain ⟨p, hp_rk, hstep⟩ := walkPrefixFuel_has_parent_in_top hred.wellOrdered.nodes_wo
            hcut α (n + 1) G'.root hred.wellOrdered.root_lt (by omega) hroot_top
          let pFin : Fin G'.size := p
          have hpT : pFin ∈ Top := by
            unfold Top
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hp_rk⟩
          cases hstep with
          | lo hget =>
            exact Finset.mem_image.mpr ⟨(pFin, false),
              Finset.mem_product.mpr ⟨hpT, Finset.mem_univ _⟩,
              by dsimp only [childOf, pFin]; rw [hget]; rfl⟩
          | hi hget =>
            exact Finset.mem_image.mpr ⟨(pFin, true),
              Finset.mem_product.mpr ⟨hpT, Finset.mem_univ _⟩,
              by dsimp only [childOf, pFin]; rw [hget]; rfl⟩
      have hdisj_eTC : Disjoint (Top.erase rootFin) Cut :=
        Disjoint.mono_left (Finset.erase_subset _ _) hdisj_TC
      have hcard_lhs : (((Top.erase rootFin) ∪ Cut).image Fin.val).card =
          (Top.card - 1) + Cut.card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_union_of_disjoint hdisj_eTC, Finset.card_erase_of_mem hroot_mem]
      have hcard_rhs : ((Top ×ˢ (Finset.univ : Finset Bool)).image childOf).card ≤ 2 * Top.card := by
        calc ((Top ×ˢ (Finset.univ : Finset Bool)).image childOf).card
            ≤ (Top ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
          _ = Top.card * (Finset.univ : Finset Bool).card := Finset.card_product _ _
          _ = 2 * Top.card := by simp [Nat.mul_comm]
      have hle := Finset.card_le_card hsub_img
      have hTop_pos : 1 ≤ Top.card := Finset.card_pos.mpr ⟨rootFin, hroot_mem⟩
      omega
    · -- `cut ≤ idxRank π G'.nodes G'.root`: every `walkPrefix` stays at `G'.root`, so `Cut.card ≤ 1`.
      have hstay : ∀ α : Fin cut → Bool, walkFin α = ⟨G'.root, hred.wellOrdered.root_lt⟩ := by
        intro α
        apply Fin.ext
        change walkPrefixFuel π G'.nodes cut α (n + 1) G'.root = G'.root
        unfold walkPrefixFuel
        rw [List.getElem?_eq_getElem hred.wellOrdered.root_lt]
        cases hnd : G'.nodes[G'.root]'hred.wellOrdered.root_lt with
        | sink _ => rfl
        | branch v lo hi =>
          have hge : ¬ (π.symm v).val < cut := by
            rw [idxRank_getElem π G'.nodes G'.root hred.wellOrdered.root_lt, hnd] at hroot_top
            simpa [nodeRank] using hroot_top
          simp [hge]
      have hsub1 : Cut ⊆ ({⟨G'.root, hred.wellOrdered.root_lt⟩} : Finset (Fin G'.size)) := by
        intro u hu
        simp only [Cut, Finset.mem_image] at hu
        obtain ⟨α, _, rfl⟩ := hu
        rw [hstay α]; simp
      have hle1 : Cut.card ≤ 1 := by
        calc Cut.card ≤ ({⟨G'.root, hred.wellOrdered.root_lt⟩} : Finset (Fin G'.size)).card :=
              Finset.card_le_card hsub1
          _ = 1 := Finset.card_singleton _
      omega
  -- Step 5: Sum cardinalities of the three pairwise disjoint subsets of `Fin G'.size`.
  have hdisj_TC_S : Disjoint (Top ∪ Cut) Sinks := Finset.disjoint_union_left.mpr ⟨hdisj_TS, hdisj_CS⟩
  have hsum : Top.card + Cut.card + Sinks.card ≤ G'.size := by
    calc Top.card + Cut.card + Sinks.card
        = (Top ∪ Cut).card + Sinks.card := by rw [Finset.card_union_of_disjoint hdisj_TC]
      _ = ((Top ∪ Cut) ∪ Sinks).card := (Finset.card_union_of_disjoint hdisj_TC_S).symm
      _ ≤ (Finset.univ : Finset (Fin G'.size)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G'.size := Fintype.card_fin G'.size
  have hCut_pos : 1 ≤ Cut.card := by rw [hCut_card]; exact Finset.card_pos.mpr hS_ne
  omega

/-- Induced relative variable ordering `π' : Equiv.Perm (Fin M)` extracted from `π : Equiv.Perm (Fin N)`
along an injective variable embedding `emb : Fin M → Fin N`: preserves relative `π`-rank order
strictly. -/
noncomputable def inducedPerm {N M : Nat} (π : Equiv.Perm (Fin N)) (emb : Fin M → Fin N)
    (hemb : Function.Injective emb) : Equiv.Perm (Fin M) := by
  classical
  let f : Fin M → Fin N := fun i => π.symm (emb i)
  have hf_inj : Function.Injective f := π.symm.injective.comp hemb
  let S : Finset (Fin N) := Finset.univ.image f
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let ordEmb : Fin M ↪o Fin N := S.orderEmbOfFin hS_card
  have hex : ∀ k : Fin M, ∃ i : Fin M, f i = ordEmb k := by
    intro k
    have hmem : ordEmb k ∈ S := Finset.orderEmbOfFin_mem S hS_card k
    simpa [S] using hmem
  let toFun : Fin M → Fin M := fun k => Classical.choose (hex k)
  have htoFun : ∀ k, f (toFun k) = ordEmb k := fun k => Classical.choose_spec (hex k)
  have hbij : Function.Bijective toFun := by
    refine (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨?_, rfl⟩
    intro k₁ k₂ h
    exact ordEmb.injective (by rw [← htoFun k₁, ← htoFun k₂, h])
  exact Equiv.ofBijective toFun hbij

/-- Strict order-preservation of `inducedPerm`: `(π'.symm i).val < (π'.symm j).val ↔
(π.symm (emb i)).val < (π.symm (emb j)).val`. -/
theorem inducedPerm_symm_lt_iff {N M : Nat} (π : Equiv.Perm (Fin N)) (emb : Fin M → Fin N)
    (hemb : Function.Injective emb) (i j : Fin M) :
    ((inducedPerm π emb hemb).symm i).val < ((inducedPerm π emb hemb).symm j).val ↔
      (π.symm (emb i)).val < (π.symm (emb j)).val := by
  classical
  let f : Fin M → Fin N := fun r => π.symm (emb r)
  have hf_inj : Function.Injective f := π.symm.injective.comp hemb
  let S : Finset (Fin N) := Finset.univ.image f
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let ordEmb : Fin M ↪o Fin N := S.orderEmbOfFin hS_card
  have hord : ∀ k : Fin M, f (inducedPerm π emb hemb k) = ordEmb k := by
    intro k
    unfold inducedPerm
    exact Classical.choose_spec (by
      have hmem : ordEmb k ∈ S := Finset.orderEmbOfFin_mem S hS_card k
      simpa [S] using hmem : ∃ r : Fin M, f r = ordEmb k)
  have hi : f i = ordEmb ((inducedPerm π emb hemb).symm i) := by
    have := hord ((inducedPerm π emb hemb).symm i)
    simpa using this
  have hj : f j = ordEmb ((inducedPerm π emb hemb).symm j) := by
    have := hord ((inducedPerm π emb hemb).symm j)
    simpa using this
  change ((inducedPerm π emb hemb).symm i) < ((inducedPerm π emb hemb).symm j) ↔ f i < f j
  rw [hi, hj]
  exact ordEmb.lt_iff_lt.symm

/-- Follows fixed-variable branches (those outside `range emb`) according to `fixVal` until landing
on a sink or a branch testing an embedded variable `emb i`. -/
def skipFixedFuel {N M : Nat} (nodes : List (BDDNode N)) (emb : Fin M → Fin N)
    (fixVal : Fin N → Bool) : Nat → Nat → Nat
  | 0, u => u
  | fuel' + 1, u =>
    match nodes[u]? with
    | some (.branch v lo hi) =>
      if ∃ i : Fin M, emb i = v then u
      else skipFixedFuel nodes emb fixVal fuel' (if fixVal v then hi else lo)
    | _ => u

/-- Specification of `skipFixedFuel`: lands in bounds at rank `≥ idxRank u`, at either a sink or an
embedded branch variable, preserving evaluation on every assignment agreeing with `fixVal` off
`range emb`. -/
theorem skipFixedFuel_spec {N M : Nat} {π : Equiv.Perm (Fin N)} {nodes : List (BDDNode N)}
    (hwo : WellOrderedNodes π nodes) (emb : Fin M → Fin N) (fixVal : Fin N → Bool) :
    ∀ (fuel u : Nat) (_hu : u < nodes.length),
      N - idxRank π nodes u ≤ fuel →
      let w := skipFixedFuel nodes emb fixVal fuel u
      w < nodes.length ∧
      idxRank π nodes u ≤ idxRank π nodes w ∧
      (∀ v lo hi, nodes[w]? = some (.branch v lo hi) → ∃ i : Fin M, emb i = v) ∧
      (∀ x : Fin N → Bool, (∀ v, (¬ ∃ i : Fin M, emb i = v) → x v = fixVal v) →
        evalNode nodes w x = evalNode nodes u x)
  | 0, u, hu, hfuel => by
    have hle := idxRank_le π nodes u
    have hrk : idxRank π nodes u = N := by omega
    refine ⟨hu, Nat.le_refl _, ?_, fun _ _ => rfl⟩
    intro v lo hi hget
    unfold skipFixedFuel at hget
    rw [List.getElem?_eq_getElem hu] at hget
    have hnd := Option.some.inj hget
    rw [idxRank_getElem π nodes u hu, hnd] at hrk
    have hlt := (π.symm v).isLt
    simp [nodeRank] at hrk; omega
  | fuel + 1, u, hu, hfuel => by
    unfold skipFixedFuel
    rw [List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b =>
      refine ⟨hu, Nat.le_refl _, ?_, fun _ _ => rfl⟩
      intro v lo hi hget
      rw [List.getElem?_eq_getElem hu, hnd] at hget
      cases hget
    | branch v lo hi =>
      have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hc := hwo u hu v lo hi hnd
      by_cases hex : ∃ i : Fin M, emb i = v
      · simp only [hex, ↓reduceIte]
        refine ⟨hu, Nat.le_refl _, ?_, fun _ _ => trivial⟩
        intro v' lo' hi' hget'
        rw [hget] at hget'
        have hbr := Option.some.inj hget'
        cases hbr
        exact hex
      · simp only [hex, ↓reduceIte]
        set nxt := if fixVal v then hi else lo
        have hnxt_lt : nxt < nodes.length := by
          dsimp only [nxt]; cases fixVal v <;> [exact hc.1; exact hc.2.1]
        have hnxt_rk : idxRank π nodes u < idxRank π nodes nxt := by
          rw [idxRank_getElem π nodes u hu, hnd]
          dsimp only [nxt, nodeRank]
          cases fixVal v <;> [exact hc.2.2.1; exact hc.2.2.2]
        have ih := skipFixedFuel_spec hwo emb fixVal fuel nxt hnxt_lt (by omega)
        refine ⟨ih.1, le_trans (Nat.le_of_lt hnxt_rk) ih.2.1, ih.2.2.1, ?_⟩
        intro x hx
        rw [ih.2.2.2 x hx, evalNode_branch hwo hget x, hx v hex]
        dsimp only [nxt]
        cases fixVal v <;> rfl

/-- Exact Sub-OBDD Restriction Theorem: restricting a `WellOrdered π G` (`OBDD N`) along any
injective embedding `emb : Fin M → Fin N` with fixed constants `fixVal` off `range emb` produces a
`WellOrdered (inducedPerm π emb hemb) G'` (`OBDD M`) computing `evalOBDD G ∘ liftAssign`, whose
exact node count equals the number of vertices of `G` that are either terminal sinks or branch
nodes testing a variable in `range emb`. -/
theorem exists_restrictSubOBDD {N M : Nat} {π : Equiv.Perm (Fin N)} {G : OBDD N}
    (hwo : WellOrdered π G) (emb : Fin M → Fin N) (hemb : Function.Injective emb)
    (fixVal : Fin N → Bool) :
    ∃ G' : OBDD M,
      WellOrdered (inducedPerm π emb hemb) G' ∧
      (∀ x : Fin M → Bool,
        evalOBDD G' x = evalOBDD G (fun v =>
          if h : ∃ i : Fin M, emb i = v then x (Classical.choose h) else fixVal v)) ∧
      G'.size = (Finset.univ.filter (fun u : Fin G.size =>
        (match G.nodes[u.val]? with
        | some (.branch v _ _) => decide (∃ i : Fin M, emb i = v)
        | _ => true) = true)).card := by
  classical
  let π' := inducedPerm π emb hemb
  let keepPred : Nat → Bool := fun u =>
    match G.nodes[u]? with
    | some (.branch v _ _) => decide (∃ i : Fin M, emb i = v)
    | _ => true
  let kept : List Nat := (List.range G.size).filter keepPred
  have hkept_nodup : kept.Nodup := (List.nodup_range).filter _
  have hkept_mem_iff : ∀ u, u ∈ kept ↔ u < G.size ∧ keepPred u = true := by
    intro u; simp [kept, List.mem_filter, List.mem_range]
  let skip : Nat → Nat := skipFixedFuel G.nodes emb fixVal (N + 1)
  have hskip_mem : ∀ u, u < G.size → skip u ∈ kept := by
    intro u hu
    have hsp := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) u hu (by omega)
    rw [hkept_mem_iff]
    refine ⟨hsp.1, ?_⟩
    unfold keepPred
    cases hget : G.nodes[skip u]? with
    | none => rfl
    | some nd =>
      cases nd with
      | sink _ => rfl
      | branch v lo hi => exact decide_eq_true (hsp.2.2.1 v lo hi hget)
  let transNode : Nat → BDDNode M := fun u =>
    match G.nodes[u]? with
    | some (.sink b) => .sink b
    | some (.branch v lo hi) =>
      if h : ∃ i : Fin M, emb i = v then
        .branch (Classical.choose h) (kept.idxOf (skip lo)) (kept.idxOf (skip hi))
      else .sink false
    | none => .sink false
  let nodes' : List (BDDNode M) := List.ofFn (fun j : Fin kept.length => transNode (kept[j.val]'j.isLt))
  let root' : Nat := kept.idxOf (skip G.root)
  let G' : OBDD M := ⟨nodes', root'⟩
  have hlen' : nodes'.length = kept.length := List.length_ofFn
  have hroot_mem : skip G.root ∈ kept := hskip_mem G.root hwo.root_lt
  have hroot_lt' : G'.root < G'.nodes.length := by
    rw [hlen']; exact List.idxOf_lt_length_of_mem hroot_mem
  have hget_idxOf : ∀ u (hu : u ∈ kept),
      nodes'[kept.idxOf u]'(by rw [hlen']; exact List.idxOf_lt_length_of_mem hu) = transNode u := by
    intro u hu
    have hlt := List.idxOf_lt_length_of_mem hu
    simp only [nodes', List.getElem_ofFn]
    congr 1
    exact List.getElem_idxOf hlt
  have hrank_lt_of_lt : ∀ {u w : Nat}, u ∈ kept → w ∈ kept →
      idxRank π G.nodes u < idxRank π G.nodes w →
      idxRank π' nodes' (kept.idxOf u) < idxRank π' nodes' (kept.idxOf w) := by
    intro u w hu hw hlt
    have hu_lt : u < G.size := (hkept_mem_iff u).mp hu |>.1
    have hw_lt : w < G.size := (hkept_mem_iff w).mp hw |>.1
    have hu_kp : keepPred u = true := (hkept_mem_iff u).mp hu |>.2
    have hw_kp : keepPred w = true := (hkept_mem_iff w).mp hw |>.2
    have hiu : kept.idxOf u < nodes'.length := by rw [hlen']; exact List.idxOf_lt_length_of_mem hu
    have hiw : kept.idxOf w < nodes'.length := by rw [hlen']; exact List.idxOf_lt_length_of_mem hw
    rw [idxRank_getElem π' nodes' _ hiu, idxRank_getElem π' nodes' _ hiw,
        hget_idxOf u hu, hget_idxOf w hw]
    rw [idxRank_getElem π G.nodes u hu_lt, idxRank_getElem π G.nodes w hw_lt] at hlt
    change nodeRank π (G.nodes[u]'hu_lt) < nodeRank π (G.nodes[w]'hw_lt) at hlt
    cases hnu : G.nodes[u]'hu_lt with
    | sink _ =>
      rw [hnu] at hlt; simp only [nodeRank] at hlt
      exact absurd hlt (not_lt.mpr (nodeRank_le π (G.nodes[w]'hw_lt)))
    | branch vu lou hiu' =>
      have hgu : G.nodes[u]? = some (.branch vu lou hiu') := by rw [List.getElem?_eq_getElem hu_lt, hnu]
      have hexu : ∃ i : Fin M, emb i = vu := by
        simpa [keepPred, hgu] using hu_kp
      have htu : transNode u = .branch (Classical.choose hexu) (kept.idxOf (skip lou))
          (kept.idxOf (skip hiu')) := by simp [transNode, hgu, hexu]
      rw [htu]
      cases hnw : G.nodes[w]'hw_lt with
      | sink b =>
        have hgw : G.nodes[w]? = some (.sink b) := by rw [List.getElem?_eq_getElem hw_lt, hnw]
        have htw : transNode w = .sink b := by simp [transNode, hgw]
        rw [htw]; simp [nodeRank]
      | branch vw low hiw' =>
        have hgw : G.nodes[w]? = some (.branch vw low hiw') := by rw [List.getElem?_eq_getElem hw_lt, hnw]
        have hexw : ∃ i : Fin M, emb i = vw := by
          simpa [keepPred, hgw] using hw_kp
        have htw : transNode w = .branch (Classical.choose hexw) (kept.idxOf (skip low))
            (kept.idxOf (skip hiw')) := by simp [transNode, hgw, hexw]
        rw [htw]
        simp only [nodeRank]
        rw [inducedPerm_symm_lt_iff π emb hemb, Classical.choose_spec hexu, Classical.choose_spec hexw]
        rw [hnu, hnw] at hlt
        simpa [nodeRank] using hlt
  have hwo' : WellOrdered π' G' := by
    refine ⟨hroot_lt', ?_⟩
    intro j hj v lo' hi' hnd'
    have hj_k : j < kept.length := by rw [← hlen']; exact hj
    set u := kept[j]'hj_k
    have hu_mem : u ∈ kept := List.getElem_mem hj_k
    have hj_eq : kept.idxOf u = j := hkept_nodup.idxOf_getElem j hj_k
    have hu_lt : u < G.size := (hkept_mem_iff u).mp hu_mem |>.1
    have hu_kp : keepPred u = true := (hkept_mem_iff u).mp hu_mem |>.2
    have hnd_u : transNode u = .branch v lo' hi' := by
      change nodes'[j] = .branch v lo' hi' at hnd'
      simpa [nodes', List.getElem_ofFn, u] using hnd'
    cases hgu_n : G.nodes[u]'hu_lt with
    | sink b =>
      have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu_lt, hgu_n]
      simp [transNode, hgu] at hnd_u
    | branch vu lou hiu' =>
      have hgu : G.nodes[u]? = some (.branch vu lou hiu') := by rw [List.getElem?_eq_getElem hu_lt, hgu_n]
      have hexu : ∃ i : Fin M, emb i = vu := by simpa [keepPred, hgu] using hu_kp
      simp only [transNode, hgu, hexu, ↓reduceDIte, BDDNode.branch.injEq] at hnd_u
      rcases hnd_u with ⟨rfl, rfl, rfl⟩
      have hc := hwo.nodes_wo u hu_lt vu lou hiu' hgu_n
      have hsp_lo := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) lou hc.1 (by omega)
      have hsp_hi := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) hiu' hc.2.1 (by omega)
      have hlo_mem : skip lou ∈ kept := hskip_mem lou hc.1
      have hhi_mem : skip hiu' ∈ kept := hskip_mem hiu' hc.2.1
      have hrk_u : idxRank π G.nodes u = (π.symm vu).val := by
        rw [idxRank_getElem π G.nodes u hu_lt, hgu_n]; rfl
      have hlt_lo : idxRank π G.nodes u < idxRank π G.nodes (skip lou) :=
        lt_of_lt_of_le (by rw [hrk_u]; exact hc.2.2.1) hsp_lo.2.1
      have hlt_hi : idxRank π G.nodes u < idxRank π G.nodes (skip hiu') :=
        lt_of_lt_of_le (by rw [hrk_u]; exact hc.2.2.2) hsp_hi.2.1
      have hrk_lo' := hrank_lt_of_lt hu_mem hlo_mem hlt_lo
      have hrk_hi' := hrank_lt_of_lt hu_mem hhi_mem hlt_hi
      have hru' : idxRank π' nodes' (kept.idxOf u) = (π'.symm (Classical.choose hexu)).val := by
        rw [hj_eq, idxRank_getElem π' nodes' j hj, hnd']; rfl
      rw [hru'] at hrk_lo' hrk_hi'
      exact ⟨by rw [hlen']; exact List.idxOf_lt_length_of_mem hlo_mem,
             by rw [hlen']; exact List.idxOf_lt_length_of_mem hhi_mem, hrk_lo', hrk_hi'⟩
  -- Semantic equivalence by induction on `N - idxRank π G.nodes u`.
  have heval_node : ∀ (x : Fin M → Bool),
      let z : Fin N → Bool := fun v =>
        if h : ∃ i : Fin M, emb i = v then x (Classical.choose h) else fixVal v
      ∀ (k u : Nat) (hu : u ∈ kept),
        N - idxRank π G.nodes u ≤ k →
        evalNode nodes' (kept.idxOf u) x = evalNode G.nodes u z := by
    intro x z k
    induction k with
    | zero =>
      intro u hu hk
      have hu_lt : u < G.size := (hkept_mem_iff u).mp hu |>.1
      have hle := idxRank_le π G.nodes u
      have hrk : idxRank π G.nodes u = N := by omega
      cases hnu : G.nodes[u]'hu_lt with
      | sink b =>
        have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu_lt, hnu]
        have hgu' : nodes'[kept.idxOf u]? = some (.sink b) := by
          have hlt' : kept.idxOf u < nodes'.length := by rw [hlen']; exact List.idxOf_lt_length_of_mem hu
          rw [List.getElem?_eq_getElem hlt', hget_idxOf u hu]
          simp [transNode, hgu]
        rw [evalNode_sink nodes' _ b hgu' x, evalNode_sink G.nodes u b hgu z]
      | branch v lo hi =>
        rw [idxRank_getElem π G.nodes u hu_lt, hnu] at hrk
        have := (π.symm v).isLt; simp [nodeRank] at hrk; omega
    | succ k ih =>
      intro u hu hk
      have hu_lt : u < G.size := (hkept_mem_iff u).mp hu |>.1
      have hu_kp : keepPred u = true := (hkept_mem_iff u).mp hu |>.2
      cases hnu : G.nodes[u]'hu_lt with
      | sink b =>
        have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu_lt, hnu]
        have hgu' : nodes'[kept.idxOf u]? = some (.sink b) := by
          have hlt' : kept.idxOf u < nodes'.length := by rw [hlen']; exact List.idxOf_lt_length_of_mem hu
          rw [List.getElem?_eq_getElem hlt', hget_idxOf u hu]
          simp [transNode, hgu]
        rw [evalNode_sink nodes' _ b hgu' x, evalNode_sink G.nodes u b hgu z]
      | branch v lo hi =>
        have hgu : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu_lt, hnu]
        have hex : ∃ i : Fin M, emb i = v := by simpa [keepPred, hgu] using hu_kp
        have hlt' : kept.idxOf u < nodes'.length := by rw [hlen']; exact List.idxOf_lt_length_of_mem hu
        have hgu' : nodes'[kept.idxOf u]? =
            some (.branch (Classical.choose hex) (kept.idxOf (skip lo)) (kept.idxOf (skip hi))) := by
          rw [List.getElem?_eq_getElem hlt', hget_idxOf u hu]
          simp [transNode, hgu, hex]
        rw [evalNode_branch hwo'.nodes_wo hgu' x, evalNode_branch hwo.nodes_wo hgu z]
        have hzv : z v = x (Classical.choose hex) := by simp [z, hex]
        rw [hzv]
        have hc := hwo.nodes_wo u hu_lt v lo hi hnu
        have hz_fix : ∀ w, (¬ ∃ i : Fin M, emb i = w) → z w = fixVal w := fun w hw => by simp [z, hw]
        have hru : idxRank π G.nodes u = (π.symm v).val := by
          rw [idxRank_getElem π G.nodes u hu_lt, hnu]; rfl
        cases x (Classical.choose hex)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) lo hc.1 (by omega)
          have hlt_lo : idxRank π G.nodes u < idxRank π G.nodes (skip lo) :=
            lt_of_lt_of_le (by rw [hru]; exact hc.2.2.1) hsp.2.1
          rw [ih (skip lo) (hskip_mem lo hc.1) (by omega), hsp.2.2.2 z hz_fix]
        · simp only [↓reduceIte]
          have hsp := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) hi hc.2.1 (by omega)
          have hlt_hi : idxRank π G.nodes u < idxRank π G.nodes (skip hi) :=
            lt_of_lt_of_le (by rw [hru]; exact hc.2.2.2) hsp.2.1
          rw [ih (skip hi) (hskip_mem hi hc.2.1) (by omega), hsp.2.2.2 z hz_fix]
  refine ⟨G', hwo', ?_, ?_⟩
  · intro x
    let z : Fin N → Bool := fun v =>
      if h : ∃ i : Fin M, emb i = v then x (Classical.choose h) else fixVal v
    have hsp := skipFixedFuel_spec hwo.nodes_wo emb fixVal (N + 1) G.root hwo.root_lt (by omega)
    have hz_fix : ∀ w, (¬ ∃ i : Fin M, emb i = w) → z w = fixVal w := fun w hw => by simp [z, hw]
    change evalNode nodes' (kept.idxOf (skip G.root)) x = evalNode G.nodes G.root z
    rw [heval_node x N (skip G.root) hroot_mem (by omega), hsp.2.2.2 z hz_fix]
  · change nodes'.length = _
    rw [hlen']
    have hcard_eq : kept.length = kept.toFinset.card := (List.toFinset_card_of_nodup hkept_nodup).symm
    rw [hcard_eq]
    refine Finset.card_bij
      (fun u hu => (⟨u, (hkept_mem_iff u).mp (List.mem_toFinset.mp hu) |>.1⟩ : Fin G.size)) ?_ ?_ ?_
    · intro u hu
      have hkp := (hkept_mem_iff u).mp (List.mem_toFinset.mp hu) |>.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkp
    · intro u₁ _ u₂ _ h; exact congrArg Fin.val h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u.val, List.mem_toFinset.mpr ((hkept_mem_iff u.val).mpr ⟨u.isLt, hu⟩), Fin.ext rfl⟩

/-! ## Section 3: Carry Isolation (`Eq. (3)`), Repaired Mod-`2^k` `N'`, & `[W05-E2]` Refutations -/

/-- **Woelfel (`2005`) `Eq. (3)` Carry Isolation (`k ≥ 2`, `[W05-E2b]`):**
When `2 ≤ k ≤ n` and `f^k_a(p)` and `f^k_a(q)` are both even, the `(k - 1)`-th bit of
`f^k_a(p) + f^k_a(q)` equals the `(n - 1)`-th bit of `a * (p + q)`. -/
theorem woelfel05_eq3_carry_isolation {n k a p q : Nat} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hp_ev : mulHashNoAdd n k a p % 2 = 0) (hq_ev : mulHashNoAdd n k a q % 2 = 0) :
    natBit (mulHashNoAdd n k a p + mulHashNoAdd n k a q) (k - 1) =
      natBit (a * (p + q)) (n - 1) := by
  set s := n - k
  set S := 2 ^ s
  set N := 2 ^ n
  set fp := mulHashNoAdd n k a p
  set fq := mulHashNoAdd n k a q
  have hS_pos : 0 < S := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_split : N = 2 * 2 ^ (n - 1) := by
    have hn1 : 1 ≤ n := by omega
    have hne : n = (n - 1) + 1 := by omega
    change 2 ^ n = 2 * 2 ^ (n - 1)
    conv_lhs => rw [hne, pow_succ, Nat.mul_comm]
  have h2n1_split : 2 ^ (n - 1) = 2 ^ (k - 2) * (2 * S) := by
    have : 2 * S = 2 ^ (s + 1) := by change 2 * 2 ^ s = 2 ^ (s + 1); rw [pow_succ, Nat.mul_comm]
    rw [this, ← Nat.pow_add]
    congr 1; omega
  have h2k1_split : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk_eq : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, Nat.mul_comm]
  set up := (a * p) % N
  set uq := (a * q) % N
  set rp := up % S
  set rq := uq % S
  have hrp_lt : rp < S := Nat.mod_lt _ hS_pos
  have hrq_lt : rq < S := Nat.mod_lt _ hS_pos
  have hup_decomp : up = fp * S + rp := by
    have h := (Nat.div_add_mod up S).symm
    rw [Nat.mul_comm] at h
    exact h
  have huq_decomp : uq = fq * S + rq := by
    have h := (Nat.div_add_mod uq S).symm
    rw [Nat.mul_comm] at h
    exact h
  have hap : a * p = (a * p / N) * N + up := by
    have h := (Nat.div_add_mod (a * p) N).symm
    rw [Nat.mul_comm N] at h; exact h
  have haq : a * q = (a * q / N) * N + uq := by
    have h := (Nat.div_add_mod (a * q) N).symm
    rw [Nat.mul_comm N] at h; exact h
  set c := (fp + fq) / 2
  have hc_eq : fp + fq = 2 * c := by omega
  have hsum_prod : a * (p + q) =
      ((a * p / N + a * q / N) * 2) * 2 ^ (n - 1) + (c * (2 * S) + (rp + rq)) := by
    have h1 : a * (p + q) = a * p + a * q := Nat.mul_add a p q
    have h2 : (fp + fq) * S = c * (2 * S) := by rw [hc_eq]; ring
    have h3 : (a * p / N + a * q / N) * N = ((a * p / N + a * q / N) * 2) * 2 ^ (n - 1) := by
      rw [hN_split]; ring
    have h4 : up + uq = (fp + fq) * S + (rp + rq) := by
      calc up + uq = (fp * S + rp) + (fq * S + rq) := by rw [hup_decomp, huq_decomp]
        _ = (fp + fq) * S + (rp + rq) := by ring
    calc a * (p + q) = a * p + a * q := h1
      _ = ((a * p / N) * N + up) + ((a * q / N) * N + uq) := by conv_lhs => rw [hap, haq]
      _ = (a * p / N + a * q / N) * N + (up + uq) := by ring
      _ = ((a * p / N + a * q / N) * 2) * 2 ^ (n - 1) + (c * (2 * S) + (rp + rq)) := by
          rw [h3, h4, h2]
  have hdiv_big : (a * (p + q)) / 2 ^ (n - 1) =
      (a * p / N + a * q / N) * 2 + (c * (2 * S) + (rp + rq)) / 2 ^ (n - 1) := by
    rw [hsum_prod, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_comm]
  have hdiv_mid : (c * (2 * S) + (rp + rq)) / 2 ^ (n - 1) = c / 2 ^ (k - 2) := by
    rw [h2n1_split, Nat.mul_comm (2 ^ (k - 2)) (2 * S), ← Nat.div_div_eq_div_mul]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * S),
        Nat.div_eq_of_lt (by omega : rp + rq < 2 * S), Nat.zero_add]
  have hdiv_lhs : (fp + fq) / 2 ^ (k - 1) = c / 2 ^ (k - 2) := by
    rw [hc_eq, h2k1_split, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  rw [natBit_eq_decide, natBit_eq_decide, hdiv_big, hdiv_mid, hdiv_lhs]
  have hmod_even : ((a * p / N + a * q / N) * 2 + c / 2 ^ (k - 2)) % 2 = (c / 2 ^ (k - 2)) % 2 := by
    rw [Nat.mul_add_mod_self_right]
  rw [hmod_even]

/-- **`[W05-E2b]` Refutation (`Eq. (3)` Fails at `k = 1`, i.e., `n = 14, 15`):**
At `n = 2, k = 1, a = 1, p = 1, q = 1`, `f^1_1(1) = 0` is even, yet
`[f^1_1(1) + f^1_1(1)]_0 = false ≠ true = [1 * (1 + 1)]_1`. -/
theorem woelfel05_e2_k1_carry_refutation :
    mulHashNoAdd 2 1 1 1 = 0 ∧
    mulHashNoAdd 2 1 1 1 % 2 = 0 ∧
    natBit (mulHashNoAdd 2 1 1 1 + mulHashNoAdd 2 1 1 1) 0 = false ∧
    natBit (1 * (1 + 1)) 1 = true := by
  decide

/-- **`[W05-E2a]` Refutation (Printed `2 ^ k - f(p)` Definition of `N'` Loses `0 ∈ f(M')`):**
At `k = 3`, with `f(M') = {0, 2, 4}` and `f(N*) = {0, 2, 6}` (each containing `3 ≥ ⌈(2/3)*4⌉` even
elements of `R_3`), the printed set `{z ∈ f(N*) | ∃ y ∈ f(M'), z = 8 - y}` has cardinality only
`1 < 4 / 3`, whereas the repaired mod-`2^k` set `{z ∈ f(N*) | ∃ y ∈ f(M'), z = (8 - y) % 8}` has
cardinality `2 ≥ ⌈(1/3)*4⌉`. -/
theorem woelfel05_e2_zero_Nprime_refutation :
    let eM : Finset Nat := {0, 2, 4}
    let eN : Finset Nat := {0, 2, 6}
    (eN.filter (fun z => ∃ y ∈ eM, z = 8 - y)).card = 1 ∧
    (eN.filter (fun z => ∃ y ∈ eM, z = (8 - y) % 8)).card = 2 := by
  decide

/-- Number of even elements in `Finset.range (2 ^ k)` (`k ≥ 1`) is `2 ^ (k - 1)`. -/
theorem card_even_range_pow {k : Nat} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 0)).card = 2 ^ (k - 1) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq]
  exact card_even_range_pow_succ (k - 1)

/-- Number of odd elements in `Finset.range (2 ^ k)` (`k ≥ 1`) is `2 ^ (k - 1)`. -/
theorem card_odd_range_pow {k : Nat} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 1)).card = 2 ^ (k - 1) := by
  have hpart : (Finset.range (2 ^ k)).card =
      ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 0)).card +
      ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 1)).card := by
    have hunion : Finset.range (2 ^ k) =
        (Finset.range (2 ^ k)).filter (fun z => z % 2 = 0) ∪
        (Finset.range (2 ^ k)).filter (fun z => z % 2 = 1) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 0))
        ((Finset.range (2 ^ k)).filter (fun z => z % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  rw [Finset.card_range, card_even_range_pow hk] at hpart
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, Nat.mul_comm]
  omega

/-- Bit `k - 1` of `z` equals `true` iff `2 ^ (k - 1) ≤ z % 2 ^ k` (`k ≥ 1`). -/
theorem natBit_pred_iff_mod_ge {k z : Nat} (hk : 1 ≤ k) :
    natBit z (k - 1) = true ↔ 2 ^ (k - 1) ≤ z % 2 ^ k := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hdiv_mod : (z / 2 ^ (k - 1)) % 2 = (z % 2 ^ k) / 2 ^ (k - 1) := by
    have h1 : z = (z / 2 ^ k) * 2 ^ k + z % 2 ^ k := by
      have := Nat.div_add_mod z (2 ^ k); linarith
    have h2 : z / 2 ^ (k - 1) = (z / 2 ^ k) * 2 + (z % 2 ^ k) / 2 ^ (k - 1) := by
      have : (z / 2 ^ k) * 2 ^ k = ((z / 2 ^ k) * 2) * 2 ^ (k - 1) := by rw [hpow]; ring
      conv_lhs => rw [h1, this, Nat.add_comm]
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [natBit_eq_decide, decide_eq_true_eq, hdiv_mod]
  have hlt : z % 2 ^ k < 2 * 2 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  constructor
  · intro h1
    have := Nat.div_mul_le_self (z % 2 ^ k) (2 ^ (k - 1))
    rw [h1, Nat.one_mul] at this
    exact this
  · intro hge
    have hle1 : 1 ≤ (z % 2 ^ k) / 2 ^ (k - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have hlt2 : (z % 2 ^ k) / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

/-! ## Section 4: `Theorem 4`, `Theorem 1`, and `Corollary 1` (`[W05-E2..E4]`) -/

/-- **Woelfel (`2005`) `Theorem 4` (Fixed-Multiplicand Order-Independent OBDD Lower Bound):**
For every `n ≥ 1` and every variable ordering `π : Equiv.Perm (Fin n)`, there exists a multiplier
`a < 2 ^ n` such that every well-ordered `π`-OBDD `G` computing `MUL^a_{n-1,n}` satisfies
`2 ^ (n / 2) ≤ 192 * (G.size - 1)` and `2 ^ (n / 2) / 192 + 1 ≤ G.size`. -/
theorem woelfel05_theorem4_mulFixed_obdd_lb {n : Nat} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    ∃ a : Nat, a < 2 ^ n ∧
      ∀ G : OBDD n, WellOrdered π G → (∀ x, evalOBDD G x = mulFixed (n - 1) n a x) →
        2 ^ (n / 2) ≤ 192 * (G.size - 1) ∧ 2 ^ (n / 2) / 192 + 1 ≤ G.size := by
  classical
  -- Small-`n` branch (`1 ≤ n ≤ 15`): take `a = 1`, where `MUL^1_{n-1,n}` is non-constant (`G.size ≥ 3`).
  by_cases hsmall : n < 16
  · refine ⟨1, by have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; omega, ?_⟩
    intro G hwo heval
    obtain ⟨h0, h1⟩ := mulFixed_one_nonconst hn
    have hG0 : evalOBDD G (fun _ => false) = false := by rw [heval]; exact h0
    have hG1 : evalOBDD G (natToBits n (2 ^ (n - 1))) = true := by rw [heval]; exact h1
    have hsz3 : 3 ≤ G.size := (obdd_sinks_and_size_of_nonconst hwo hG0 hG1).2
    have hpow_le : 2 ^ (n / 2) ≤ 128 := by
      have hdiv : n / 2 ≤ 7 := by omega
      calc 2 ^ (n / 2) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hdiv
        _ = 128 := by decide
    exact ⟨by omega, by omega⟩
  -- Main hashing branch (`n ≥ 16`, uniformly covering even and odd `n` via `[W05-E4]`).
  have hn16 : 16 ≤ n := by omega
  set m := n / 2
  have hm8 : 8 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  set k := m - 6
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hkn1 : k + 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  -- Construct `N` (top `m` variables in `π`) and `M` (next `m` variables in `π`), fixing any odd-`n`
  -- leftover bit to `false`.
  let topVec : (Fin m → Bool) → Fin n → Bool := fun α j =>
    if h : (π.symm j).val < m then α ⟨(π.symm j).val, h⟩ else false
  let botVec : (Fin m → Bool) → Fin n → Bool := fun β j =>
    if h : m ≤ (π.symm j).val ∧ (π.symm j).val < 2 * m then
      β ⟨(π.symm j).val - m, by omega⟩
    else false
  let encTop : (Fin m → Bool) → Fin (2 ^ n) := fun α => ⟨bitsToNat (topVec α), bitsToNat_lt _⟩
  let encBot : (Fin m → Bool) → Fin (2 ^ n) := fun β => ⟨bitsToNat (botVec β), bitsToNat_lt _⟩
  have hencTop_inj : Function.Injective encTop := by
    intro α₁ α₂ heq
    have hv : topVec α₁ = topVec α₂ := bitsToNat_injective (congrArg Fin.val heq)
    funext i
    have h := congrFun hv (π ⟨i.val, by omega⟩)
    simp only [topVec, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte] at h
    exact h
  have hencBot_inj : Function.Injective encBot := by
    intro β₁ β₂ heq
    have hv : botVec β₁ = botVec β₂ := bitsToNat_injective (congrArg Fin.val heq)
    funext i
    have h := congrFun hv (π ⟨m + i.val, by omega⟩)
    have hcond : m ≤ m + i.val ∧ m + i.val < 2 * m := ⟨by omega, by omega⟩
    simp only [botVec, Equiv.symm_apply_apply, hcond, and_self, ↓reduceDIte] at h
    have hidx : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    simpa [hidx] using h
  let Nset : Finset (Fin (2 ^ n)) := Finset.univ.image encTop
  let Mset : Finset (Fin (2 ^ n)) := Finset.univ.image encBot
  have hN_card : Nset.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hencTop_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hM_card : Mset.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hencBot_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- Apply repaired `Lemma 2` with `ε = 11/12` (`eNum = 11, eDen = 12`).
  have hsize_lem2 : 2 * (2 ^ (k + 1) - 1) * 11 < (12 - 11) * Mset.card := by
    rw [hM_card]
    have hpow : 2 ^ m = 32 * 2 ^ (k + 1) := by
      have : 32 = 2 ^ 5 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  obtain ⟨a, ha_lt, _, hM_img, hN_img⟩ :=
    woelfel05_lemma2_nat hk1 hkn1 (hM_card.trans hN_card.symm) (eNum := 11) (eDen := 12)
      (by decide) (by decide) hsize_lem2
  refine ⟨a, ha_lt, ?_⟩
  -- Fix `f = f^k_a` and restrict to even image values (`3 * |E_M| > 2 * 2^(k-1)`, same for `E_N`).
  let f : Nat → Nat := mulHashNoAdd n k a
  let Evens : Finset Nat := (Finset.range (2 ^ k)).filter (fun z => z % 2 = 0)
  let Odds : Finset Nat := (Finset.range (2 ^ k)).filter (fun z => z % 2 = 1)
  have hEvens_card : Evens.card = 2 ^ (k - 1) := card_even_range_pow hk1
  have hOdds_card : Odds.card = 2 ^ (k - 1) := card_odd_range_pow hk1
  have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, Nat.mul_comm]
  let EM : Finset Nat := (Mset.image (fun x => f x.val)).filter (fun z => z % 2 = 0)
  let EN : Finset Nat := (Nset.image (fun x => f x.val)).filter (fun z => z % 2 = 0)
  have hEM_sub : EM ⊆ Evens := by
    intro z hz
    simp only [EM, Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨x, _, rfl⟩, hev⟩ := hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mulHash_lt hkn a 0 x.val), hev⟩
  have hEN_sub : EN ⊆ Evens := by
    intro z hz
    simp only [EN, Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨x, _, rfl⟩, hev⟩ := hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mulHash_lt hkn a 0 x.val), hev⟩
  have hfilter_even_ge : ∀ A : Finset (Fin (2 ^ n)),
      (A.image (fun x => f x.val)).card ≤
        ((A.image (fun x => f x.val)).filter (fun z => z % 2 = 0)).card + 2 ^ (k - 1) := by
    intro A
    set S := A.image (fun x => f x.val)
    set Se := S.filter (fun z => z % 2 = 0)
    set So := S.filter (fun z => z % 2 = 1)
    have hunion : S = Se ∪ So := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, Se, So]
      constructor
      · intro hz; by_cases h : z % 2 = 0
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj : Disjoint Se So := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_filter, Se, So] at h1 h2; omega
    have hSo_sub : So ⊆ Odds := by
      intro z hz
      simp only [So, S, Finset.mem_filter, Finset.mem_image] at hz
      obtain ⟨⟨x, _, rfl⟩, hodd⟩ := hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mulHash_lt hkn a 0 x.val), hodd⟩
    have hSo_le : So.card ≤ 2 ^ (k - 1) := hOdds_card ▸ Finset.card_le_card hSo_sub
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hEM_lb : 2 * 2 ^ (k - 1) < 3 * EM.card := by
    have h1 : (Mset.image (fun x => f x.val)).card ≤ EM.card + 2 ^ (k - 1) := hfilter_even_ge Mset
    have h2 : 10 * 2 ^ k < 12 * (Mset.image (fun x => f x.val)).card := hM_img
    omega
  have hEN_lb : 2 * 2 ^ (k - 1) < 3 * EN.card := by
    have h1 : (Nset.image (fun x => f x.val)).card ≤ EN.card + 2 ^ (k - 1) := hfilter_even_ge Nset
    have h2 : 10 * 2 ^ k < 12 * (Nset.image (fun x => f x.val)).card := hN_img
    omega
  -- Repaired mod-`2^k` negation involution on `Evens` (`[W05-E2a]`).
  let invMod : Nat → Nat := fun z => (2 ^ k - z) % 2 ^ k
  have hinv_mem : ∀ z ∈ Evens, invMod z ∈ Evens := by
    intro z hz
    simp only [Evens, Finset.mem_filter, Finset.mem_range] at hz ⊢
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    by_cases hz0 : z = 0
    · simp [invMod, hz0]
    · have hlt : 2 ^ k - z < 2 ^ k := by omega
      rw [show invMod z = 2 ^ k - z by simp [invMod, Nat.mod_eq_of_lt hlt]]
      omega
  have hinv_invol : ∀ z ∈ Evens, invMod (invMod z) = z := by
    intro z hz
    simp only [Evens, Finset.mem_filter, Finset.mem_range] at hz
    by_cases hz0 : z = 0
    · simp [invMod, hz0]
    · have h1 : 2 ^ k - z < 2 ^ k := by omega
      have h2 : 0 < 2 ^ k - z := by omega
      have h3 : 2 ^ k - (2 ^ k - z) = z := by omega
      simp [invMod, Nat.mod_eq_of_lt h1, h3, Nat.mod_eq_of_lt hz.1]
  have hinv_inj : Set.InjOn invMod EM := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_coe] at hz₁ hz₂
    have h1 := hinv_invol z₁ (hEM_sub hz₁)
    have h2 := hinv_invol z₂ (hEM_sub hz₂)
    rw [← h1, ← h2, heq]
  let EM_inv : Finset Nat := EM.image invMod
  have hEM_inv_sub : EM_inv ⊆ Evens := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact hinv_mem z (hEM_sub hz)
  have hEM_inv_card : EM_inv.card = EM.card := Finset.card_image_of_injOn hinv_inj
  -- Target intersection `E' := EN ∩ EM_inv` has `3 * E'.card > 2 ^ (k - 1)`.
  let E' : Finset Nat := EN ∩ EM_inv
  have hE'_lb : 2 ^ (k - 1) < 3 * E'.card := by
    have hunion_sub : EN ∪ EM_inv ⊆ Evens := Finset.union_subset hEN_sub hEM_inv_sub
    have hunion_le : (EN ∪ EM_inv).card ≤ 2 ^ (k - 1) := hEvens_card ▸ Finset.card_le_card hunion_sub
    have hinc : (EN ∪ EM_inv).card + E'.card = EN.card + EM_inv.card :=
      Finset.card_union_add_card_inter EN EM_inv
    omega
  have hE'_ne : E'.Nonempty := by
    have hpos : 0 < E'.card := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
    exact Finset.card_pos.mp hpos
  -- Choose one `α_z : Fin m → Bool` for each `z ∈ E'` (`f (encTop α_z) = z`), and one `β_y` for
  -- each `y ∈ EM` (`f (encBot β_y) = y`).
  have hex_top : ∀ z ∈ E', ∃ α : Fin m → Bool, f (encTop α).val = z := by
    intro z hz
    have hzN : z ∈ EN := (Finset.mem_inter.mp hz).1
    have hz_img : z ∈ Nset.image (fun x => f x.val) := (Finset.mem_filter.mp hzN).1
    obtain ⟨x, hxN, hfx⟩ := Finset.mem_image.mp hz_img
    obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hxN
    exact ⟨α, by rw [hα, hfx]⟩
  have hex_bot : ∀ y ∈ EM, ∃ β : Fin m → Bool, f (encBot β).val = y := by
    intro y hy
    have hy_img : y ∈ Mset.image (fun x => f x.val) := (Finset.mem_filter.mp hy).1
    obtain ⟨x, hxM, hfx⟩ := Finset.mem_image.mp hy_img
    obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hxM
    exact ⟨β, by rw [hβ, hfx]⟩
  let pickTop : Nat → Fin m → Bool := fun z =>
    if h : z ∈ E' then Classical.choose (hex_top z h) else fun _ => false
  have hpickTop_f : ∀ z (hz : z ∈ E'), f (encTop (pickTop z)).val = z := by
    intro z hz; simp only [pickTop, hz, ↓reduceDIte]; exact Classical.choose_spec (hex_top z hz)
  have hpickTop_inj : Set.InjOn pickTop E' := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_coe] at hz₁ hz₂
    rw [← hpickTop_f z₁ hz₁, ← hpickTop_f z₂ hz₂, heq]
  let S : Finset (Fin m → Bool) := E'.image pickTop
  have hS_card : S.card = E'.card := Finset.card_image_of_injOn hpickTop_inj
  have hS_ne : S.Nonempty := hE'_ne.image pickTop
  -- Key evaluation bridge: `patchPrefix π m α (botVec β)` has `bitsToNat = encBot β + encTop α`.
  have hpatch_bits : ∀ (α β : Fin m → Bool),
      bitsToNat (patchPrefix π m α (botVec β)) = (encBot β).val + (encTop α).val := by
    intro α β
    have hdisj : ∀ j : Fin n, ¬ (botVec β j = true ∧ topVec α j = true) := by
      intro j ⟨h1, h2⟩
      unfold botVec at h1; unfold topVec at h2
      by_cases hlt : (π.symm j).val < m
      · have hnot : ¬ (m ≤ (π.symm j).val ∧ (π.symm j).val < 2 * m) := by omega
        simp [hnot] at h1
      · simp [hlt] at h2
    have hor : patchPrefix π m α (botVec β) = fun j => botVec β j || topVec α j := by
      funext j
      unfold patchPrefix topVec botVec
      by_cases hlt : (π.symm j).val < m
      · have hnot : ¬ (m ≤ (π.symm j).val ∧ (π.symm j).val < 2 * m) := by omega
        simp [hlt, hnot]
      · simp [hlt]
    rw [hor, bitsToNat_or_of_disjoint hdisj]
  -- Now prove the bound for every `WellOrdered π G` computing `mulFixed (n - 1) n a`.
  intro G hwo heval
  have hcof_eq : ∀ (α β : Fin m → Bool),
      cofactor π (evalOBDD G) m α (botVec β) =
        natBit (a * ((encBot β).val + (encTop α).val)) (n - 1) := by
    intro α β
    unfold cofactor
    rw [heval, mulFixed, hpatch_bits]
  -- Pairwise distinctness of cofactors on `S`.
  have hdist : ∀ α₁ ∈ S, ∀ α₂ ∈ S, α₁ ≠ α₂ →
      cofactor π (evalOBDD G) m α₁ ≠ cofactor π (evalOBDD G) m α₂ := by
    intro α₁ hα₁ α₂ hα₂ hne
    rw [Finset.mem_image] at hα₁ hα₂
    obtain ⟨z₁, hz₁, rfl⟩ := hα₁
    obtain ⟨z₂, hz₂, rfl⟩ := hα₂
    have hz_ne : z₁ ≠ z₂ := fun h => hne (by rw [h])
    have hz₁_ev : z₁ ∈ Evens := hEN_sub (Finset.mem_inter.mp hz₁).1
    have hz₂_ev : z₂ ∈ Evens := hEN_sub (Finset.mem_inter.mp hz₂).1
    have hz₁_lt : z₁ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hz₁_ev).1
    have hz₂_lt : z₂ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hz₂_ev).1
    -- Helper: if `0 < (u + 2^k - v) % 2^k ≤ 2^(k-1)` with `u, v ∈ E'`, then their cofactors differ.
    have hsep : ∀ u ∈ E', ∀ v ∈ E',
        0 < (u + 2 ^ k - v) % 2 ^ k → (u + 2 ^ k - v) % 2 ^ k ≤ 2 ^ (k - 1) →
        cofactor π (evalOBDD G) m (pickTop u) ≠ cofactor π (evalOBDD G) m (pickTop v) := by
      intro u hu v hv hd_pos hd_le heq
      have hu_ev : u ∈ Evens := hEN_sub (Finset.mem_inter.mp hu).1
      have hv_ev : v ∈ Evens := hEN_sub (Finset.mem_inter.mp hv).1
      have hu_lt : u < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu_ev).1
      have hv_lt : v < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hv_ev).1
      have hu_inv : u ∈ EM_inv := (Finset.mem_inter.mp hu).2
      rw [Finset.mem_image] at hu_inv
      obtain ⟨y, hyM, hyu⟩ := hu_inv
      have hy_ev : y ∈ Evens := hEM_sub hyM
      have hy_lt : y < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy_ev).1
      obtain ⟨β, hβ⟩ := hex_bot y hyM
      have hval := congrFun heq (botVec β)
      rw [hcof_eq, hcof_eq] at hval
      have hfu := hpickTop_f u hu
      have hfv := hpickTop_f v hv
      have hcar_u := woelfel05_eq3_carry_isolation (a := a) (p := (encBot β).val)
        (q := (encTop (pickTop u)).val) hk2 hkn
        (by change f (encBot β).val % 2 = 0; rw [hβ]; exact (Finset.mem_filter.mp hy_ev).2)
        (by change f (encTop (pickTop u)).val % 2 = 0; rw [hfu]; exact (Finset.mem_filter.mp hu_ev).2)
      have hcar_v := woelfel05_eq3_carry_isolation (a := a) (p := (encBot β).val)
        (q := (encTop (pickTop v)).val) hk2 hkn
        (by change f (encBot β).val % 2 = 0; rw [hβ]; exact (Finset.mem_filter.mp hy_ev).2)
        (by change f (encTop (pickTop v)).val % 2 = 0; rw [hfv]; exact (Finset.mem_filter.mp hv_ev).2)
      rw [← hcar_u, ← hcar_v] at hval
      change natBit (f (encBot β).val + f (encTop (pickTop u)).val) (k - 1) =
        natBit (f (encBot β).val + f (encTop (pickTop v)).val) (k - 1) at hval
      rw [hβ, hfu, hfv] at hval
      -- `(y + u) % 2^k = 0`, so bit `k - 1` of `y + u` is `false`.
      have hyu_mod : (y + u) % 2 ^ k = 0 := by
        rw [← hyu]
        by_cases hy0 : y = 0
        · simp [invMod, hy0]
        · have hsub : 2 ^ k - y < 2 ^ k := by omega
          simp only [invMod, Nat.mod_eq_of_lt hsub]
          have : y + (2 ^ k - y) = 2 ^ k := by omega
          rw [this, Nat.mod_self]
      have hbit_u : natBit (y + u) (k - 1) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        have hge := (natBit_pred_iff_mod_ge hk1).mp htrue
        rw [hyu_mod] at hge
        have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
      -- `(y + v) % 2^k = 2^k - d ≥ 2^(k-1)`, so bit `k - 1` of `y + v` is `true`.
      set d := (u + 2 ^ k - v) % 2 ^ k
      have hyv_mod : (y + v) % 2 ^ k = 2 ^ k - d := by
        have hsum_mod : (y + v + d) % 2 ^ k = 0 := by
          have hd_mod : (v + d) % 2 ^ k = u := by
            have h1 : (v + d) % 2 ^ k = (v + (u + 2 ^ k - v)) % 2 ^ k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : v + (u + 2 ^ k - v) = u + 2 ^ k := by omega
            rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
          calc (y + v + d) % 2 ^ k
              = (y + (v + d)) % 2 ^ k := by ring_nf
            _ = (y + (v + d) % 2 ^ k) % 2 ^ k := by
                symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (y + u) % 2 ^ k := by rw [hd_mod]
            _ = 0 := hyu_mod
        have hlt_yv : (y + v) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hlt_d : d < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hsum2 : ((y + v) % 2 ^ k + d) % 2 ^ k = 0 := by
          rw [Nat.mod_add_mod]; exact hsum_mod
        by_cases hlt : (y + v) % 2 ^ k + d < 2 ^ k
        · rw [Nat.mod_eq_of_lt hlt] at hsum2; omega
        · have hlt2 : (y + v) % 2 ^ k + d - 2 ^ k < 2 ^ k := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hsum2
          omega
      have hbit_v : natBit (y + v) (k - 1) = true := by
        rw [natBit_pred_iff_mod_ge hk1, hyv_mod]
        omega
      rw [hbit_u, hbit_v] at hval
      cases hval
    set d₁ := (z₁ + 2 ^ k - z₂) % 2 ^ k
    set d₂ := (z₂ + 2 ^ k - z₁) % 2 ^ k
    have hd_sum : d₁ + d₂ = 2 ^ k ∧ 0 < d₁ ∧ 0 < d₂ := by
      rcases Nat.lt_or_gt_of_ne hz_ne with hlt | hgt
      · have h1 : d₁ = 2 ^ k - (z₂ - z₁) := by
          have : z₁ + 2 ^ k - z₂ = 2 ^ k - (z₂ - z₁) := by omega
          rw [show d₁ = (z₁ + 2 ^ k - z₂) % 2 ^ k from rfl, this, Nat.mod_eq_of_lt (by omega)]
        have h2 : d₂ = z₂ - z₁ := by
          have : z₂ + 2 ^ k - z₁ = (z₂ - z₁) + 2 ^ k := by omega
          rw [show d₂ = (z₂ + 2 ^ k - z₁) % 2 ^ k from rfl, this, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : d₁ = z₁ - z₂ := by
          have : z₁ + 2 ^ k - z₂ = (z₁ - z₂) + 2 ^ k := by omega
          rw [show d₁ = (z₁ + 2 ^ k - z₂) % 2 ^ k from rfl, this, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        have h2 : d₂ = 2 ^ k - (z₁ - z₂) := by
          have : z₂ + 2 ^ k - z₁ = 2 ^ k - (z₁ - z₂) := by omega
          rw [show d₂ = (z₂ + 2 ^ k - z₁) % 2 ^ k from rfl, this, Nat.mod_eq_of_lt (by omega)]
        omega
    by_cases hle1 : d₁ ≤ 2 ^ (k - 1)
    · exact hsep z₁ hz₁ z₂ hz₂ hd_sum.2.1 hle1
    · exact (hsep z₂ hz₂ z₁ hz₁ hd_sum.2.2 (by omega)).symm
  -- Non-constancy of EVERY cofactor in `S` (`[W05-E3]`).
  have hnc : ∀ α ∈ S, (∃ x₀, cofactor π (evalOBDD G) m α x₀ = false) ∧
      (∃ x₁, cofactor π (evalOBDD G) m α x₁ = true) := by
    intro α hα
    rw [Finset.mem_image] at hα
    obtain ⟨u, hu, rfl⟩ := hα
    have hu_ev : u ∈ Evens := hEN_sub (Finset.mem_inter.mp hu).1
    have hu_lt : u < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu_ev).1
    have hu_mod2 : u % 2 = 0 := (Finset.mem_filter.mp hu_ev).2
    have hfu := hpickTop_f u hu
    constructor
    · -- Witness `false`: use `y ∈ EM` with `(y + u) % 2^k = 0`.
      have hu_inv : u ∈ EM_inv := (Finset.mem_inter.mp hu).2
      rw [Finset.mem_image] at hu_inv
      obtain ⟨y, hyM, hyu⟩ := hu_inv
      have hy_ev : y ∈ Evens := hEM_sub hyM
      have hy_lt : y < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy_ev).1
      obtain ⟨β, hβ⟩ := hex_bot y hyM
      refine ⟨botVec β, ?_⟩
      rw [hcof_eq]
      have hcar := woelfel05_eq3_carry_isolation (a := a) (p := (encBot β).val)
        (q := (encTop (pickTop u)).val) hk2 hkn
        (by change f (encBot β).val % 2 = 0; rw [hβ]; exact (Finset.mem_filter.mp hy_ev).2)
        (by change f (encTop (pickTop u)).val % 2 = 0; rw [hfu]; exact hu_mod2)
      rw [← hcar]
      change natBit (f (encBot β).val + f (encTop (pickTop u)).val) (k - 1) = false
      rw [hβ, hfu, Bool.eq_false_iff]
      intro htrue
      have hge := (natBit_pred_iff_mod_ge hk1).mp htrue
      have hyu_mod : (y + u) % 2 ^ k = 0 := by
        rw [← hyu]
        by_cases hy0 : y = 0
        · simp [invMod, hy0]
        · have hsub : 2 ^ k - y < 2 ^ k := by omega
          simp only [invMod, Nat.mod_eq_of_lt hsub]
          have : y + (2 ^ k - y) = 2 ^ k := by omega
          rw [this, Nat.mod_self]
      rw [hyu_mod] at hge
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
    · -- Witness `true`: `|EM| > (2/3) * 2^(k-1) > 2^(k-2) = |even values in [0, 2^(k-1))|`, so some
      -- `y ∈ EM` satisfies `(y + u) % 2^k ≥ 2^(k-1)`.
      let shiftU : Nat → Nat := fun y => (y + u) % 2 ^ k
      have hsh_inj : Set.InjOn shiftU EM := by
        intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe] at hy₁ hy₂
        have hy₁_lt : y₁ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp (hEM_sub hy₁)).1
        have hy₂_lt : y₂ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp (hEM_sub hy₂)).1
        have h1 : y₁ = ((y₁ + u) % 2 ^ k + (2 ^ k - u)) % 2 ^ k := by
          rw [Nat.mod_add_mod]
          have : y₁ + u + (2 ^ k - u) = y₁ + 2 ^ k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy₁_lt]
        have h2 : y₂ = ((y₂ + u) % 2 ^ k + (2 ^ k - u)) % 2 ^ k := by
          rw [Nat.mod_add_mod]
          have : y₂ + u + (2 ^ k - u) = y₂ + 2 ^ k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy₂_lt]
        rw [h1, h2]
        exact congrArg (fun t => (t + (2 ^ k - u)) % 2 ^ k) heq
      let LowEvens : Finset Nat := (Finset.range (2 ^ (k - 1))).filter (fun z => z % 2 = 0)
      have hLow_card : LowEvens.card = 2 ^ (k - 2) := card_even_range_pow (by omega)
      have h2k1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk_eq : k - 1 = (k - 2) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ, Nat.mul_comm]
      have hnot_sub : ¬ (EM.image shiftU ⊆ LowEvens) := by
        intro hsub
        have hcard_le : EM.card ≤ 2 ^ (k - 2) := by
          calc EM.card = (EM.image shiftU).card := (Finset.card_image_of_injOn hsh_inj).symm
            _ ≤ LowEvens.card := Finset.card_le_card hsub
            _ = 2 ^ (k - 2) := hLow_card
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨w, hw_img, hw_not⟩ := hnot_sub
      rw [Finset.mem_image] at hw_img
      obtain ⟨y, hyM, rfl⟩ := hw_img
      have hy_ev : y ∈ Evens := hEM_sub hyM
      have hy_mod2 : y % 2 = 0 := (Finset.mem_filter.mp hy_ev).2
      have hsh_mod2 : shiftU y % 2 = 0 := by
        have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        unfold shiftU
        rw [Nat.mod_mod_of_dvd _ hdvd]
        omega
      have hsh_ge : 2 ^ (k - 1) ≤ (y + u) % 2 ^ k := by
        by_contra hlt
        have hlt' : (y + u) % 2 ^ k < 2 ^ (k - 1) := by omega
        exact hw_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hsh_mod2⟩)
      obtain ⟨β, hβ⟩ := hex_bot y hyM
      refine ⟨botVec β, ?_⟩
      rw [hcof_eq]
      have hcar := woelfel05_eq3_carry_isolation (a := a) (p := (encBot β).val)
        (q := (encTop (pickTop u)).val) hk2 hkn
        (by change f (encBot β).val % 2 = 0; rw [hβ]; exact hy_mod2)
        (by change f (encTop (pickTop u)).val % 2 = 0; rw [hfu]; exact hu_mod2)
      rw [← hcar]
      change natBit (f (encBot β).val + f (encTop (pickTop u)).val) (k - 1) = true
      rw [hβ, hfu, natBit_pred_iff_mod_ge hk1]
      exact hsh_ge
  -- Combine `2 * |S| + 1 ≤ G.size` with `3 * |S| > 2 ^ (k - 1)` and `2 ^ m = 64 * 2 ^ k`.
  have hG_lb : 2 * S.card + 1 ≤ G.size :=
    obdd_size_ge_two_mul_nonconst_cofactors_add_one hwo (by omega : m ≤ n) S hS_ne hdist hnc
  have hpow_m : 2 ^ m = 128 * 2 ^ (k - 1) := by
    have : 128 = 2 ^ 7 := by decide
    rw [this, ← Nat.pow_add]; congr 1; omega
  have hdenom_free : 2 ^ m ≤ 192 * (G.size - 1) := by
    rw [hS_card] at hG_lb
    have h1 : 3 * (G.size - 1) ≥ 2 * (3 * E'.card) := by omega
    have h2 : 192 * (G.size - 1) = 64 * (3 * (G.size - 1)) := by ring
    omega
  exact ⟨hdenom_free, by omega⟩

/-- **Woelfel (`2005`) `Theorem 1` (Order-Independent OBDD Lower Bound for `MUL_{n-1,n}`):**
For every `n ≥ 1`, every variable ordering `π : Equiv.Perm (Fin (2 * n))`, and every well-ordered
`π`-OBDD `G` computing `MUL_{n-1,n}`, we have `2 ^ (n / 2) ≤ 96 * G.size` and
`2 ^ (n / 2) / 96 ≤ G.size`. -/
theorem woelfel05_theorem1_mul_obdd_lb {n : Nat} (hn : 1 ≤ n) (π : Equiv.Perm (Fin (2 * n)))
    (G : OBDD (2 * n)) (hwo : WellOrdered π G)
    (heval : ∀ z, evalOBDD G z = mulBit (n - 1) n z) :
    2 ^ (n / 2) ≤ 96 * G.size ∧ 2 ^ (n / 2) / 96 ≤ G.size := by
  classical
  -- Reduce `G` first so `sinkNodes G'.card = 2` and `G'.size ≤ G.size`.
  let G' := reduceOBDD π G
  have hred : IsReduced π G' := reduceOBDD_isReduced hwo
  have hev' : ∀ z, evalOBDD G' z = mulBit (n - 1) n z := fun z => by
    rw [reduceOBDD_eval hwo z, heval z]
  have hsz_le : G'.size ≤ G.size := reduceOBDD_size_le hwo
  obtain ⟨hnc0, hnc1⟩ := mulBit_middle_nonconst hn
  have hsinks_ge2 : 2 ≤ (sinkNodes G').card :=
    (obdd_sinks_and_size_of_nonconst hred.wellOrdered (by rw [hev']; exact hnc0)
      (by rw [hev']; exact hnc1)).1
  have hsinks_le2 : (sinkNodes G').card ≤ 2 := robdd_sinkNodes_card_le_two hred
  have hsinks_eq2 : (sinkNodes G').card = 2 := by omega
  -- Define the `x`-embedding and `y`-embedding into `Fin (2 * n)`.
  let embX : Fin n → Fin (2 * n) := fun i => ⟨i.val, by omega⟩
  let embY : Fin n → Fin (2 * n) := fun i => ⟨n + i.val, by omega⟩
  have hembX : Function.Injective embX := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [embX] at this; exact this)
  have hembY : Function.Injective embY := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [embY] at this; omega)
  let πX := inducedPerm π embX hembX
  let πY := inducedPerm π embY hembY
  obtain ⟨aX, haX_lt, hlbX⟩ := woelfel05_theorem4_mulFixed_obdd_lb hn πX
  obtain ⟨aY, haY_lt, hlbY⟩ := woelfel05_theorem4_mulFixed_obdd_lb hn πY
  -- Fix `y := aX` to obtain a `πX`-OBDD `GX` computing `MUL^{aX}_{n-1,n}`.
  let fixY : Fin (2 * n) → Bool := fun v =>
    if h : n ≤ v.val then natToBits n aX ⟨v.val - n, by omega⟩ else false
  obtain ⟨GX, hwoX, hevX, hszX⟩ := exists_restrictSubOBDD hred.wellOrdered embX hembX fixY
  have hevalGX : ∀ x : Fin n → Bool, evalOBDD GX x = mulFixed (n - 1) n aX x := by
    intro x
    rw [hevX x, hev']
    unfold mulBit mulFixed
    have hx_part : (fun i : Fin n =>
        (if h : ∃ r : Fin n, embX r = ⟨i.val, by omega⟩ then x (Classical.choose h)
         else fixY ⟨i.val, by omega⟩)) = x := by
      funext i
      have hex : ∃ r : Fin n, embX r = ⟨i.val, by omega⟩ := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      congr 1
      exact hembX (Classical.choose_spec hex)
    have hy_part : (fun i : Fin n =>
        (if h : ∃ r : Fin n, embX r = ⟨n + i.val, by omega⟩ then x (Classical.choose h)
         else fixY ⟨n + i.val, by omega⟩)) = natToBits n aX := by
      funext i
      have hnot : ¬ ∃ r : Fin n, embX r = ⟨n + i.val, by omega⟩ := by
        rintro ⟨r, hr⟩; have := congrArg Fin.val hr; dsimp only [embX] at this; omega
      simp only [hnot, ↓reduceDIte, fixY, show n ≤ n + i.val by omega]
      congr 1; exact Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hx_part, hy_part, bitsToNat_natToBits haX_lt, Nat.mul_comm]
  -- Fix `x := aY` to obtain a `πY`-OBDD `GY` computing `MUL^{aY}_{n-1,n}`.
  let fixX : Fin (2 * n) → Bool := fun v =>
    if h : v.val < n then natToBits n aY ⟨v.val, h⟩ else false
  obtain ⟨GY, hwoY, hevY, hszY⟩ := exists_restrictSubOBDD hred.wellOrdered embY hembY fixX
  have hevalGY : ∀ y : Fin n → Bool, evalOBDD GY y = mulFixed (n - 1) n aY y := by
    intro y
    rw [hevY y, hev']
    unfold mulBit mulFixed
    have hx_part : (fun i : Fin n =>
        (if h : ∃ r : Fin n, embY r = ⟨i.val, by omega⟩ then y (Classical.choose h)
         else fixX ⟨i.val, by omega⟩)) = natToBits n aY := by
      funext i
      have hnot : ¬ ∃ r : Fin n, embY r = ⟨i.val, by omega⟩ := by
        rintro ⟨r, hr⟩; have := congrArg Fin.val hr; dsimp only [embY] at this; omega
      simp only [hnot, ↓reduceDIte, fixX, i.isLt]
    have hy_part : (fun i : Fin n =>
        (if h : ∃ r : Fin n, embY r = ⟨n + i.val, by omega⟩ then y (Classical.choose h)
         else fixX ⟨n + i.val, by omega⟩)) = y := by
      funext i
      have hex : ∃ r : Fin n, embY r = ⟨n + i.val, by omega⟩ := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      congr 1
      exact hembY (Classical.choose_spec hex)
    dsimp only
    rw [hx_part, hy_part, bitsToNat_natToBits haY_lt]
  -- Disjoint vertex accounting: `GX.size + GY.size = G'.size + (sinkNodes G').card = G'.size + 2`.
  let SX : Finset (Fin G'.size) := Finset.univ.filter fun u =>
    (match G'.nodes[u.val]? with
    | some (.branch v _ _) => decide (∃ i : Fin n, embX i = v)
    | _ => true) = true
  let SY : Finset (Fin G'.size) := Finset.univ.filter fun u =>
    (match G'.nodes[u.val]? with
    | some (.branch v _ _) => decide (∃ i : Fin n, embY i = v)
    | _ => true) = true
  have hunion : SX ∪ SY = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, SX, SY, Finset.mem_filter, true_and]
    cases hget : G'.nodes[u.val]? with
    | none => left; rfl
    | some nd =>
      cases nd with
      | sink _ => left; rfl
      | branch v lo hi =>
        by_cases hv : v.val < n
        · left; exact decide_eq_true ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
        · right; exact decide_eq_true ⟨⟨v.val - n, by omega⟩, Fin.ext (by dsimp only [embY]; omega)⟩
  have hinter : SX ∩ SY = sinkNodes G' := by
    ext u
    simp only [Finset.mem_inter, SX, SY, sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getElem?_eq_getElem u.isLt]
    cases hnd : G'.nodes[u.val]'u.isLt with
    | sink _ => simp
    | branch v lo hi =>
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false, not_and]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have h1 := congrArg Fin.val hi
      have h2 := congrArg Fin.val hj
      dsimp only [embX, embY] at h1 h2
      omega
  have hsum_sizes : GX.size + GY.size = G'.size + 2 := by
    have hinc := Finset.card_union_add_card_inter SX SY
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, hsinks_eq2] at hinc
    have hXeq : GX.size = SX.card := by
      rw [hszX]; congr 1; ext u; simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and]
      cases G'.nodes[u.val]? with
      | none => rfl
      | some nd => cases nd <;> simp
    have hYeq : GY.size = SY.card := by
      rw [hszY]; congr 1; ext u; simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and]
      cases G'.nodes[u.val]? with
      | none => rfl
      | some nd => cases nd <;> simp
    rw [hXeq, hYeq]
    exact hinc.symm
  have hX_bound := (hlbX GX hwoX hevalGX).1
  have hY_bound := (hlbY GY hwoY hevalGY).1
  have hGX_pos : 1 ≤ GX.size := hwoX.size_pos
  have hGY_pos : 1 ≤ GY.size := hwoY.size_pos
  have hG'_bound : 2 ^ (n / 2) ≤ 96 * G'.size := by
    have h2x : 2 * 2 ^ (n / 2) ≤ 192 * ((GX.size - 1) + (GY.size - 1)) := by
      rw [Nat.mul_add]; omega
    have hsum1 : (GX.size - 1) + (GY.size - 1) = G'.size := by omega
    rw [hsum1] at h2x
    omega
  exact ⟨by omega, by omega⟩

/-- Rewrites `bitsToNat x` as a `Finset.range n` sum. -/
theorem bitsToNat_eq_sum_range {n : Nat} (x : Fin n → Bool) :
    bitsToNat x = ∑ j ∈ Finset.range n, if h : j < n then if x ⟨j, h⟩ then 2 ^ j else 0 else 0 := by
  unfold bitsToNat
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then if x ⟨j, h⟩ then 2 ^ j else 0 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- **Woelfel (`2005`) `Corollary 1a` (Lower Output Bits `MUL_{k-1, n}`, `[W05-E4]`):**
For all `1 ≤ k ≤ n`, every variable ordering `π : Equiv.Perm (Fin (2 * n))`, and every `π`-OBDD `G`
computing `MUL_{k-1, n}`, we have `2 ^ (k / 2) ≤ 96 * G.size` and `2 ^ (k / 2) / 96 ≤ G.size`. -/
theorem woelfel05_corollary1_low_bit_obdd_lb {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = mulBit (k - 1) n z) :
    2 ^ (k / 2) ≤ 96 * G.size ∧ 2 ^ (k / 2) / 96 ≤ G.size := by
  classical
  -- Zero-pad top `n - k` bits of both `x` and `y`.
  let emb : Fin (2 * k) → Fin (2 * n) := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩ else ⟨n + (i.val - k), by omega⟩
  have hemb : Function.Injective emb := by
    intro i j heq
    have hv := congrArg Fin.val heq
    have hi := i.isLt; have hj := j.isLt
    unfold emb at hv
    split_ifs at hv with h1 h2 h3 <;> (dsimp only at hv; exact Fin.ext (by omega))
  obtain ⟨G', hwo', hev', hsz'⟩ := exists_restrictSubOBDD hwo emb hemb (fun _ => false)
  have hsz_le : G'.size ≤ G.size := by
    rw [hsz']
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin G.size)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = G.size := Fintype.card_fin G.size
  have hev_mul : ∀ w : Fin (2 * k) → Bool, evalOBDD G' w = mulBit (k - 1) k w := by
    intro w
    rw [hev' w, heval]
    unfold mulBit
    let z : Fin (2 * n) → Bool := fun v =>
      if h : ∃ i : Fin (2 * k), emb i = v then w (Classical.choose h) else false
    have hx_eq : bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩) =
        bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩) := by
      rw [bitsToNat_eq_sum_range, bitsToNat_eq_sum_range]
      have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhi0 : ∑ j ∈ Finset.Ico k n,
          (if h : j < n then if z ⟨j, by omega⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        have hnot : ¬ ∃ i : Fin (2 * k), emb i = ⟨j, by omega⟩ := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          have hi_lt := i.isLt
          unfold emb at hv
          split_ifs at hv with h1 <;> (dsimp only at hv; omega)
        simp [hj.2, z, hnot]
      rw [hhi0, Nat.add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      have hex : ∃ i : Fin (2 * k), emb i = ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp [emb, hjk]⟩
      have hch : Classical.choose hex = ⟨j, by omega⟩ :=
        hemb (by rw [Classical.choose_spec hex]; simp [emb, hjk])
      simp [hjn, hjk, z, hex, hch]
    have hy_eq : bitsToNat (fun i : Fin n => z ⟨n + i.val, by omega⟩) =
        bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩) := by
      rw [bitsToNat_eq_sum_range, bitsToNat_eq_sum_range]
      have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhi0 : ∑ j ∈ Finset.Ico k n,
          (if h : j < n then if z ⟨n + j, by omega⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        have hnot : ¬ ∃ i : Fin (2 * k), emb i = ⟨n + j, by omega⟩ := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          have hi_lt := i.isLt
          unfold emb at hv
          split_ifs at hv with h1 <;> (dsimp only at hv; omega)
        simp [hj.2, z, hnot]
      rw [hhi0, Nat.add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      have hnot_lt : ¬ k + j < k := by omega
      have hex : ∃ i : Fin (2 * k), emb i = ⟨n + j, by omega⟩ :=
        ⟨⟨k + j, by omega⟩, Fin.ext (by simp [emb, hnot_lt])⟩
      have hch : Classical.choose hex = ⟨k + j, by omega⟩ :=
        hemb (by rw [Classical.choose_spec hex]; exact Fin.ext (by simp [emb, hnot_lt]))
      simp [hjn, hjk, z, hex, hch]
    change natBit (bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin n => z ⟨n + i.val, by omega⟩)) (k - 1) =
      natBit (bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩)) (k - 1)
    rw [hx_eq, hy_eq]
  have hlb := woelfel05_theorem1_mul_obdd_lb hk1 (inducedPerm π emb hemb) G' hwo' hev_mul
  exact ⟨le_trans hlb.1 (Nat.mul_le_mul_left 96 hsz_le), le_trans hlb.2 hsz_le⟩

/-- **Woelfel (`2005`) `Corollary 1b` (Upper Output Bits `MUL_{2*n - k - 1, n}`, `[W05-E4]`):**
For all `1 ≤ k ≤ n`, every variable ordering `π : Equiv.Perm (Fin (2 * n))`, and every `π`-OBDD `G`
computing `MUL_{2*n - k - 1, n}`, we have `2 ^ (k / 2) ≤ 96 * G.size` and
`2 ^ (k / 2) / 96 ≤ G.size`. -/
theorem woelfel05_corollary1_high_bit_obdd_lb {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = mulBit (2 * n - k - 1) n z) :
    2 ^ (k / 2) ≤ 96 * G.size ∧ 2 ^ (k / 2) / 96 ≤ G.size := by
  classical
  -- Left-shift both `x` and `y` by `d = n - k` bits (`(x * 2^d) * (y * 2^d) = (x * y) * 2^(2d)`).
  set d := n - k
  let emb : Fin (2 * k) → Fin (2 * n) := fun i =>
    if h : i.val < k then ⟨d + i.val, by omega⟩ else ⟨n + d + (i.val - k), by omega⟩
  have hemb : Function.Injective emb := by
    intro i j heq
    have hv := congrArg Fin.val heq
    have hi := i.isLt; have hj := j.isLt
    unfold emb at hv
    split_ifs at hv with h1 h2 h3 <;> (dsimp only at hv; exact Fin.ext (by omega))
  obtain ⟨G', hwo', hev', hsz'⟩ := exists_restrictSubOBDD hwo emb hemb (fun _ => false)
  have hsz_le : G'.size ≤ G.size := by
    rw [hsz']
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin G.size)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = G.size := Fintype.card_fin G.size
  have hev_mul : ∀ w : Fin (2 * k) → Bool, evalOBDD G' w = mulBit (k - 1) k w := by
    intro w
    rw [hev' w, heval]
    unfold mulBit
    let z : Fin (2 * n) → Bool := fun v =>
      if h : ∃ i : Fin (2 * k), emb i = v then w (Classical.choose h) else false
    have hx_eq : bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩) =
        2 ^ d * bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩) := by
      rw [bitsToNat_eq_sum_range, bitsToNat_eq_sum_range]
      have hsplit : Finset.range n = Finset.range d ∪ Finset.Ico d n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range d) (Finset.Ico d n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlo0 : ∑ j ∈ Finset.range d,
          (if h : j < n then if z ⟨j, by omega⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have hnot : ¬ ∃ i : Fin (2 * k), emb i = ⟨j, by omega⟩ := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          have hi_lt := i.isLt
          unfold emb at hv
          split_ifs at hv with h1 <;> (dsimp only at hv; omega)
        simp [show j < n by omega, z, hnot]
      rw [hlo0, Nat.zero_add, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - d) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨d + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        set r := j - d
        have hrk : r < k := by omega
        have hj_eq : j = d + r := by omega
        have hex : ∃ i : Fin (2 * k), emb i = ⟨j, by omega⟩ :=
          ⟨⟨r, by omega⟩, Fin.ext (by simp [emb, hrk, hj_eq])⟩
        have hch : Classical.choose hex = ⟨r, by omega⟩ :=
          hemb (by rw [Classical.choose_spec hex]; exact Fin.ext (by simp [emb, hrk, hj_eq]))
        simp only [hj.2, ↓reduceDIte, z, hex, hch, hrk]
        cases w ⟨r, by omega⟩
        · simp
        · simp [hj_eq, Nat.pow_add]
    have hy_eq : bitsToNat (fun i : Fin n => z ⟨n + i.val, by omega⟩) =
        2 ^ d * bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩) := by
      rw [bitsToNat_eq_sum_range, bitsToNat_eq_sum_range]
      have hsplit : Finset.range n = Finset.range d ∪ Finset.Ico d n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range d) (Finset.Ico d n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlo0 : ∑ j ∈ Finset.range d,
          (if h : j < n then if z ⟨n + j, by omega⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have hnot : ¬ ∃ i : Fin (2 * k), emb i = ⟨n + j, by omega⟩ := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          have hi_lt := i.isLt
          unfold emb at hv
          split_ifs at hv with h1 <;> (dsimp only at hv; omega)
        simp [show j < n by omega, z, hnot]
      rw [hlo0, Nat.zero_add, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - d) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨d + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        set r := j - d
        have hrk : r < k := by omega
        have hj_eq : j = d + r := by omega
        have hnot_lt : ¬ k + r < k := by omega
        have hex : ∃ i : Fin (2 * k), emb i = ⟨n + j, by omega⟩ :=
          ⟨⟨k + r, by omega⟩, Fin.ext (by simp [emb, hnot_lt, hj_eq]; omega)⟩
        have hch : Classical.choose hex = ⟨k + r, by omega⟩ :=
          hemb (by rw [Classical.choose_spec hex]; exact Fin.ext (by simp [emb, hnot_lt, hj_eq]; omega))
        simp only [hj.2, ↓reduceDIte, z, hex, hch, hrk]
        cases w ⟨k + r, by omega⟩
        · simp
        · simp [hj_eq, Nat.pow_add]
    change natBit (bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin n => z ⟨n + i.val, by omega⟩)) (2 * n - k - 1) =
      natBit (bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩)) (k - 1)
    rw [hx_eq, hy_eq, natBit_eq_decide, natBit_eq_decide]
    have hprod : (2 ^ d * bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩)) *
        (2 ^ d * bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩)) =
        2 ^ (2 * d) * (bitsToNat (fun i : Fin k => w ⟨i.val, by omega⟩) *
          bitsToNat (fun i : Fin k => w ⟨k + i.val, by omega⟩)) := by
      rw [show 2 * d = d + d by omega, Nat.pow_add]; ring
    have hbit_pow : 2 ^ (2 * n - k - 1) = 2 ^ (2 * d) * 2 ^ (k - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hprod, hbit_pow, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
  have hlb := woelfel05_theorem1_mul_obdd_lb hk1 (inducedPerm π emb hemb) G' hwo' hev_mul
  exact ⟨le_trans hlb.1 (Nat.mul_le_mul_left 96 hsz_le), le_trans hlb.2 hsz_le⟩

end PNP.Woelfel05MulOBDDLowerBoundTheorem
