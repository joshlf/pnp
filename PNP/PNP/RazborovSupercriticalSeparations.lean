/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovHardnessCompressionCore
import PNP.ALNWidthSizeTightnessAndHierarchy
import PNP.PebblingSubstitutionTimeSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Supercritical Width–Depth Trade-Offs for Tree-Like Resolution

This module instantiates the parity-chain machinery of `SupercriticalResolutionCore` and
`RazborovHardnessCompressionCore` with an explicit block design built from low-degree
polynomials (Reed–Solomon style), and derives a **supercritical** width–depth trade-off in the
sense of Razborov (*A New Kind of Tradeoffs in Propositional Proof Complexity*, J. ACM 63(2),
2016): restricting the width forces depth far above the depth `N` that suffices for *every*
unsatisfiable formula on `N` variables.

## The construction (`polyDesign k q lam`)

* Variables: triples `(pool, i, y)` with `pool < 2`, `i < k`, `y < q` (`N = 2kq` variables),
  `q` prime and `k ≤ q`.
* Block `t` (for `t ≤ L = 2 q^(lam+1) - 1`) lives in pool `t mod 2` and is the graph
  `{(t mod 2, i, f(i)) : i < k}` of the polynomial `f` over `ZMod q` whose coefficients are the
  base-`q` digits of `t / 2` (degree `≤ lam`).
* Consecutive blocks lie in different pools, hence are disjoint; two distinct blocks in the same
  pool are graphs of distinct polynomials of degree `≤ lam`, hence share `≤ lam` points
  (`polyDesign_sparseOverlap`).

## Main results

* `polyChain_width_depth_tradeoff`: for `5 lam + s + 2 ≤ k ≤ q`, the formula on `N = 2kq`
  variables is unsatisfiable, refutable in width `2k`, refutable without width bound in depth
  `≤ N`, and every refutation of width `≤ 2k + s` has depth `≥ q^(lam+1) - 1`.
* `razborov_supercritical_width_depth_tradeoff`: for every `c ≥ 1` and every prime
  `q ≥ (12c + 4)^c + 2` (there are infinitely many, `exists_supercritical_prime`), the formula
  `supercritCNF c q` on `N = (12c + 4) q` variables is refutable in width `12c + 4` and in
  unconstrained depth `≤ N`, but every refutation of width `≤ 13c + 4` has depth `> N ^ c`.
* `supercritCNF_supercriticalDepth`: in particular these formulas are `SupercriticalDepth` at
  width `13c + 4`.
* Section 6 contrasts this with the classical (sub-critical) trade-offs already in the library:
  the Ben-Sasson–Wigderson tree bound can never exceed `2 ^ N` (`bsw_tree_subcritical`), the
  Atserias–Lauria–Nordström size bound is attained by refutations of polynomial size
  (`aln_subcritical`), and the pebbling time–space trade-off lives inside polynomial length
  (`pebbling_time_space_subcritical`).

**Scope.** Only the width–depth trade-off is supercritical here. The width–size consequence
proved below (`supercritCNF_width_leaves_lb`) is a polynomial bound `> N ^ c`; the
doubly-exponential width–size trade-off `exp(N^{Ω(c)})` of Razborov's paper is not formalized.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovSupercriticalSeparations

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.SupercriticalResolutionCore PNP.RazborovHardnessCompressionCore
open Polynomial

/-! ## Section 1: Base-`q` digits -/

/-- Base-`q` digit `j` of `m`. -/
def digit (q m j : Nat) : Nat := m / q ^ j % q

/-- Two numbers below `q ^ m` with the same first `m` base-`q` digits are equal. -/
theorem eq_of_digit_eq {q : Nat} (hq : 0 < q) :
    ∀ m a b, a < q ^ m → b < q ^ m → (∀ j < m, digit q a j = digit q b j) → a = b := by
  intro m
  induction m with
  | zero =>
      intro a b ha hb _
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ m ih =>
      intro a b ha hb hd
      have h0 : a % q = b % q := by simpa [digit] using hd 0 (Nat.succ_pos m)
      have hdiv : a / q = b / q := by
        refine ih (a / q) (b / q) ?_ ?_ (fun j hj => ?_)
        · rw [Nat.div_lt_iff_lt_mul hq, ← Nat.pow_succ]; exact ha
        · rw [Nat.div_lt_iff_lt_mul hq, ← Nat.pow_succ]; exact hb
        · have := hd (j + 1) (Nat.succ_lt_succ hj)
          simp only [digit, Nat.div_div_eq_div_mul, Nat.pow_succ] at this ⊢
          rw [Nat.mul_comm q (q ^ j)] at *
          exact this
      rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hdiv, h0]

/-- Digits are below `q`. -/
theorem digit_lt {q : Nat} (hq : 0 < q) (m j : Nat) : digit q m j < q := Nat.mod_lt _ hq

/-! ## Section 2: Low-degree polynomials agree on few points -/

/-- Value at `i` (reduced mod `q`) of the polynomial whose coefficients are the base-`q` digits
of `m`, of degree `≤ lam`. -/
def polyVal (q lam m i : Nat) : Nat :=
  (∑ j ∈ Finset.range (lam + 1), digit q m j * i ^ j) % q

/-- `polyVal` is already reduced mod `q`. -/
theorem polyVal_mod (q lam m i : Nat) : polyVal q lam m i % q = polyVal q lam m i :=
  Nat.mod_mod _ _

/-- **Agreement bound.** If `m ≠ m'` are below `q ^ (lam + 1)` (`q` prime, `k ≤ q`), the two
digit polynomials agree on at most `lam` points of `{0, …, k - 1}`. -/
theorem card_agree_le {q lam k : Nat} (hq : q.Prime) (hk : k ≤ q) {m m' : Nat}
    (hm : m < q ^ (lam + 1)) (hm' : m' < q ^ (lam + 1)) (hne : m ≠ m') :
    ((Finset.range k).filter fun i => polyVal q lam m i = polyVal q lam m' i).card ≤ lam := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : 0 < q := hq.pos
  -- the difference polynomial
  let g : Polynomial (ZMod q) := ∑ j ∈ Finset.range (lam + 1),
    C ((digit q m j : ZMod q) - (digit q m' j : ZMod q)) * X ^ j
  have hcoeff : ∀ j, j < lam + 1 →
      g.coeff j = (digit q m j : ZMod q) - (digit q m' j : ZMod q) := by
    intro j hj
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  have hg0 : g ≠ 0 := by
    intro h0
    apply hne
    refine eq_of_digit_eq hq0 (lam + 1) m m' hm hm' (fun j hj => ?_)
    have := hcoeff j hj
    rw [h0, coeff_zero] at this
    have h2 : (digit q m j : ZMod q) = (digit q m' j : ZMod q) := sub_eq_zero.mp this.symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (digit_lt hq0 _ _),
      Nat.mod_eq_of_lt (digit_lt hq0 _ _)] at h2
    exact h2
  have hdeg : g.natDegree ≤ lam := by
    refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    exact Nat.le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hroot : ∀ i ∈ (Finset.range k).filter (fun i => polyVal q lam m i = polyVal q lam m' i),
      (i : ZMod q) ∈ g.roots.toFinset := by
    intro i hi
    obtain ⟨_, hag⟩ := Finset.mem_filter.mp hi
    rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def]
    have hcast : ((∑ j ∈ Finset.range (lam + 1), digit q m j * i ^ j : Nat) : ZMod q) =
        ((∑ j ∈ Finset.range (lam + 1), digit q m' j * i ^ j : Nat) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hag
    push_cast at hcast
    simp only [g, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
      Finset.sum_sub_distrib]
    rw [hcast, sub_self]
  have hinj : Set.InjOn (fun i : Nat => (i : ZMod q))
      ((Finset.range k).filter fun i => polyVal q lam m i = polyVal q lam m' i) := by
    intro i hi i' hi' h
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hik' := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    have := (ZMod.natCast_eq_natCast_iff' i i' q).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  calc ((Finset.range k).filter fun i => polyVal q lam m i = polyVal q lam m' i).card
      ≤ g.roots.toFinset.card := Finset.card_le_card_of_injOn _ hroot hinj
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ ≤ lam := hdeg

/-! ## Section 3: The polynomial block design -/

/-- The variable `(pool, i, y)` (value reduced mod `q`). -/
def polyVar (k q : Nat) (hq : 0 < q) (pool : Fin 2) (i : Fin k) (y : Nat) : Fin (2 * k * q) :=
  ⟨(pool.val * k + i.val) * q + y % q, by
    have h1 : y % q < q := Nat.mod_lt _ hq
    have h2 : pool.val * k + i.val + 1 ≤ 2 * k := by
      have hp := pool.isLt; have hi := i.isLt
      have h3 : pool.val * k + k ≤ 2 * k := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp
      omega
    have h4 : (pool.val * k + i.val + 1) * q ≤ 2 * k * q := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at h4
    omega⟩

/-- Decoding a variable: it determines its pool, its position, and its value mod `q`. -/
theorem polyVar_inj {k q : Nat} (hq : 0 < q) {p p' : Fin 2} {i i' : Fin k} {y y' : Nat}
    (h : polyVar k q hq p i y = polyVar k q hq p' i' y') :
    p = p' ∧ i = i' ∧ y % q = y' % q := by
  have hv := congrArg Fin.val h
  simp only [polyVar] at hv
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hq1 : ((p.val * k + i.val) * q + y % q) / q = p.val * k + i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq),
      Nat.zero_add]
  have hq2 : ((p'.val * k + i'.val) * q + y' % q) / q = p'.val * k + i'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq),
      Nat.zero_add]
  have hm1 : ((p.val * k + i.val) * q + y % q) % q = y % q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hm2 : ((p'.val * k + i'.val) * q + y' % q) % q = y' % q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hA : p.val * k + i.val = p'.val * k + i'.val := by rw [← hq1, ← hq2, hv]
  have hB : y % q = y' % q := by rw [← hm1, ← hm2, hv]
  have hi1 : (p.val * k + i.val) % k = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hi2 : (p'.val * k + i'.val) % k = i'.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i'.isLt]
  have hp1 : (p.val * k + i.val) / k = p.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hp2 : (p'.val * k + i'.val) / k = p'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i'.isLt, Nat.zero_add]
  refine ⟨Fin.ext ?_, Fin.ext ?_, hB⟩
  · rw [← hp1, ← hp2, hA]
  · rw [← hi1, ← hi2, hA]

/-- Decoding the position of a variable. -/
theorem polyVar_pos {k q : Nat} (hq : 0 < q) (p : Fin 2) (i : Fin k) (y : Nat) :
    (polyVar k q hq p i y).val / q % k = i.val := by
  simp only [polyVar]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq),
    Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- The pool of block `t`. -/
def poolOf (t : Nat) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by decide)⟩

/-- Block `t` of the polynomial design: the graph of the digit polynomial of `t / 2` in pool
`t mod 2`. -/
def polyBlock (k q lam : Nat) (hq : 0 < q) (t : Nat) : List (Fin (2 * k * q)) :=
  (List.finRange k).map fun i => polyVar k q hq (poolOf t) i (polyVal q lam (t / 2) i.val)

/-- **The polynomial block design** with `N = 2kq` variables and `L + 1 = 2 q ^ (lam + 1)`
blocks of size `k`. -/
def polyDesign (k q lam : Nat) (hq : 0 < q) : ParityChainDesign where
  n := 2 * k * q
  k := k
  L := 2 * q ^ (lam + 1) - 1
  block := polyBlock k q lam hq
  nodup t := by
    refine List.Nodup.map (fun i i' h => (polyVar_inj hq h).2.1) (List.nodup_finRange k)
  length_eq t := by simp [polyBlock]
  consec_disjoint t := by
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i', _, h⟩ := List.mem_map.mp hv'
    have := congrArg Fin.val (polyVar_inj hq h).1
    simp only [poolOf] at this
    omega

/-- Membership in a block of the polynomial design. -/
theorem mem_polyBlock {k q lam : Nat} {hq : 0 < q} {t : Nat} {v : Fin (2 * k * q)} :
    v ∈ polyBlock k q lam hq t ↔
      ∃ i : Fin k, v = polyVar k q hq (poolOf t) i (polyVal q lam (t / 2) i.val) := by
  simp only [polyBlock, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

/-- **Sparse overlaps of the polynomial design.** -/
theorem polyDesign_sparseOverlap {k q lam s : Nat} (hq : q.Prime) (hkq : k ≤ q)
    (hk : 5 * lam + s + 2 ≤ k) : SparseOverlap (polyDesign k q lam hq.pos) lam s := by
  have hq0 : 0 < q := hq.pos
  refine ⟨fun t u ht hu htu => ?_, hk⟩
  simp only [polyDesign] at ht hu
  by_cases hpool : t % 2 = u % 2
  · have hdiv : t / 2 ≠ u / 2 := by omega
    have hQ : 0 < q ^ (lam + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hq0))
    have hts : t / 2 < q ^ (lam + 1) := by omega
    have hus : u / 2 < q ^ (lam + 1) := by omega
    refine Nat.le_trans ?_ (card_agree_le hq hkq hts hus hdiv)
    refine Finset.card_le_card_of_injOn (fun v => v.val / q % k) (fun v hv => ?_) ?_
    · obtain ⟨hvt, hvu⟩ := Finset.mem_inter.mp hv
      obtain ⟨i, rfl⟩ := mem_polyBlock.mp (mem_blk.mp hvt)
      obtain ⟨i', hi'⟩ := mem_polyBlock.mp (mem_blk.mp hvu)
      obtain ⟨-, hii, hy⟩ := polyVar_inj hq0 hi'
      subst hii
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      show (polyVar k q hq0 (poolOf t) i (polyVal q lam (t / 2) i.val)).val / q % k < k ∧
        polyVal q lam (t / 2) ((polyVar k q hq0 (poolOf t) i (polyVal q lam (t / 2) i.val)).val
          / q % k) = polyVal q lam (u / 2)
          ((polyVar k q hq0 (poolOf t) i (polyVal q lam (t / 2) i.val)).val / q % k)
      rw [polyVar_pos]
      refine ⟨i.isLt, ?_⟩
      rwa [polyVal_mod, polyVal_mod] at hy
    · intro v hv v' hv' h
      obtain ⟨i, rfl⟩ := mem_polyBlock.mp (mem_blk.mp (Finset.mem_inter.mp hv).1)
      obtain ⟨i', rfl⟩ := mem_polyBlock.mp (mem_blk.mp (Finset.mem_inter.mp hv').1)
      simp only [polyVar_pos] at h
      have : i = i' := Fin.ext h
      subst this
      rfl
  · have hempty : blk (polyDesign k q lam hq0) t ∩ blk (polyDesign k q lam hq0) u = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨hvt, hvu⟩ := Finset.mem_inter.mp hv
      obtain ⟨i, rfl⟩ := mem_polyBlock.mp (mem_blk.mp hvt)
      obtain ⟨i', hi'⟩ := mem_polyBlock.mp (mem_blk.mp hvu)
      have := congrArg Fin.val (polyVar_inj hq0 hi').1
      simp only [poolOf] at this
      exact hpool this
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Section 4: The width–depth trade-off for polynomial chains -/

/-- The parity chain CNF over the polynomial design (`2kq` variables). -/
def polyChainCNF (k q lam : Nat) (hq : 0 < q) : CNF (2 * k * q) := (polyDesign k q lam hq).cnf

/-- The chain budget of the polynomial design is `q ^ (lam + 1) - 1`. -/
theorem budget_polyDesign (k q lam : Nat) (hq : 0 < q) :
    budget (polyDesign k q lam hq) = q ^ (lam + 1) - 1 := by
  have hQ : 0 < q ^ (lam + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hq))
  simp only [budget, polyDesign]
  omega

/-- A tree has more leaves than its depth. -/
theorem resDepth_lt_leaves {n : Nat} (t : TreeResTree n) : resDepth t < t.leaves := by
  induction t with
  | leaf c => exact Nat.zero_lt_one
  | resolve v c l r ihL ihR =>
      simp only [resDepth, TreeResTree.leaves]
      have h1 := TreeResTree.one_le_leaves l
      have h2 := TreeResTree.one_le_leaves r
      rcases Nat.le_total (resDepth l) (resDepth r) with h | h
      · rw [Nat.max_eq_right h]; omega
      · rw [Nat.max_eq_left h]; omega

/-- **Width–depth trade-off for polynomial parity chains.** For a prime `q`, `k ≤ q`, and
`5 lam + s + 2 ≤ k`, the formula on `N = 2kq` variables is unsatisfiable, has a refutation of
width `2k`, has a refutation of depth `≤ N` (without width bound), and every refutation of
width `≤ 2k + s` has depth `≥ q ^ (lam + 1) - 1`. -/
theorem polyChain_width_depth_tradeoff {k q lam s : Nat} (hq : q.Prime) (hkq : k ≤ q)
    (hk : 5 * lam + s + 2 ≤ k) :
    CNF.Unsatisfiable (polyChainCNF k q lam hq.pos) ∧
    TreeRefutableWD (polyChainCNF k q lam hq.pos) (2 * k) (2 * q ^ (lam + 1) * k) ∧
    TreeRefutableWD (polyChainCNF k q lam hq.pos) (2 * k * q) (2 * k * q) ∧
    ∀ t : TreeResProof (polyChainCNF k q lam hq.pos), resWidth t.tree ≤ 2 * k + s →
      q ^ (lam + 1) - 1 ≤ resDepth t.tree := by
  have H := polyDesign_sparseOverlap (s := s) hq hkq hk
  have hQ : 0 < q ^ (lam + 1) :=
    Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hq.pos))
  obtain ⟨hu, hnarrow, hlb⟩ := parityChain_width_depth_tradeoff H
  refine ⟨hu, ?_, ?_, fun t hw => ?_⟩
  · obtain ⟨t, hw, hd⟩ := hnarrow
    refine ⟨t, hw, ?_⟩
    have e : (polyDesign k q lam hq.pos).L + 1 = 2 * q ^ (lam + 1) := by
      simp only [polyDesign]; omega
    have : (polyDesign k q lam hq.pos).k = k := rfl
    rw [e, this] at hd
    exact hd
  · obtain ⟨t, hd, hw, -⟩ := treeRes_critical_upper_bound hu
    exact ⟨t, hw, hd⟩
  · have := hlb t hw
    have e : ((polyDesign k q lam hq.pos).L - 1) / 2 = q ^ (lam + 1) - 1 := by
      simpa [budget] using budget_polyDesign k q lam hq.pos
    rw [e] at this
    exact this

/-! ## Section 5: Supercritical depth above `N ^ c` -/

/-- Block size used for exponent `c`: `k = 6c + 2` (so `5c + c + 2 ≤ k`). -/
def supercritK (c : Nat) : Nat := 6 * c + 2

/-- **The supercritical family** `supercritCNF c q`: the polynomial parity chain with block
size `6c + 2`, degree `≤ c`, over `ZMod q`; it has `N = (12c + 4) q` variables. -/
def supercritCNF (c q : Nat) (hq : 0 < q) : CNF (2 * supercritK c * q) :=
  polyChainCNF (supercritK c) q c hq

/-- Arithmetic heart of supercriticality: `q ≥ A + 2` forces `q ^ (c+1) - 1 > A ^ c`-scaled. -/
theorem pow_succ_sub_one_gt {A q c : Nat} (hq : A ^ c + 2 ≤ q) :
    (A * q) ^ c < q ^ (c + 1) - 1 := by
  have hQ : 0 < q ^ c := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have h1 : (A * q) ^ c = A ^ c * q ^ c := Nat.mul_pow A q c
  have h2 : q ^ (c + 1) = q ^ c * q := Nat.pow_succ q c
  have h3 : q ^ c * (A ^ c + 2) ≤ q ^ c * q := Nat.mul_le_mul_left _ hq
  rw [Nat.mul_add, Nat.mul_comm (q ^ c) (A ^ c)] at h3
  rw [h1, h2]
  omega

/-- **Supercritical width–depth trade-off (Razborov-style hardness compression).** For every
`c ≥ 0` and every prime `q ≥ (12c + 4) ^ c + 2`, the formula `supercritCNF c q` on
`N = (12c + 4) q` variables

1. is unsatisfiable,
2. has a tree-like refutation of width `≤ 12c + 4`,
3. has a tree-like refutation of depth `≤ N` (the critical bound, valid for every formula),
4. yet every tree-like refutation of width `≤ 13c + 4` has depth `> N ^ c`. -/
theorem razborov_supercritical_width_depth_tradeoff (c q : Nat) (hq : q.Prime)
    (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    CNF.Unsatisfiable (supercritCNF c q hq.pos) ∧
    TreeRefutableWD (supercritCNF c q hq.pos) (12 * c + 4)
      (2 * q ^ (c + 1) * supercritK c) ∧
    TreeRefutableWD (supercritCNF c q hq.pos) (2 * supercritK c * q) (2 * supercritK c * q) ∧
    ∀ t : TreeResProof (supercritCNF c q hq.pos), resWidth t.tree ≤ 13 * c + 4 →
      (2 * supercritK c * q) ^ c < resDepth t.tree := by
  have hkq : supercritK c ≤ q := by
    unfold supercritK
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp at hqc; omega
    · have := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hc) (12 * c + 4)
      omega
  have hk : 5 * c + c + 2 ≤ supercritK c := by unfold supercritK; omega
  obtain ⟨hu, hn, hcrit, hlb⟩ := polyChain_width_depth_tradeoff (s := c) hq hkq hk
  have hw : 2 * supercritK c = 12 * c + 4 := by unfold supercritK; omega
  refine ⟨hu, ?_, hcrit, fun t ht => ?_⟩
  · rw [← hw]; exact hn
  · have h1 := hlb t (by unfold supercritK at ht ⊢; omega)
    have h2 : (2 * supercritK c * q) ^ c < q ^ (c + 1) - 1 := by
      rw [hw]; exact pow_succ_sub_one_gt hqc
    omega

/-- There are arbitrarily large primes satisfying the hypothesis of the supercritical
trade-off. -/
theorem exists_supercritical_prime (c m : Nat) :
    ∃ q, m ≤ q ∧ q.Prime ∧ (12 * c + 4) ^ c + 2 ≤ q := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max m ((12 * c + 4) ^ c + 2))
  exact ⟨q, le_trans (le_max_left _ _) hq, hp, le_trans (le_max_right _ _) hq⟩

/-- For `c ≥ 1` the family is **supercritical** at width `13c + 4`: every refutation of that
width is deeper than `N`, the depth sufficient for every `N`-variable formula. -/
theorem supercritCNF_supercriticalDepth (c q : Nat) (hc : 1 ≤ c) (hq : q.Prime)
    (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    SupercriticalDepth (supercritCNF c q hq.pos) (13 * c + 4) := by
  obtain ⟨hu, -, -, hlb⟩ := razborov_supercritical_width_depth_tradeoff c q hq hqc
  refine ⟨hu, fun t ht => ?_⟩
  have h1 := hlb t ht
  have h2 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hc) (2 * supercritK c * q)
  omega

/-- Width–size consequence. Every refutation of width `≤ 13c + 4` also has more than `N ^ c`
leaves. This is a polynomial bound, far below the critical size threshold `2 ^ N`; it is
**not** a supercritical size trade-off. -/
theorem supercritCNF_width_leaves_lb (c q : Nat) (hq : q.Prime)
    (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    WidthTreeSizeLB (supercritCNF c q hq.pos) (13 * c + 4) ((2 * supercritK c * q) ^ c) := by
  intro t ht
  have h1 := (razborov_supercritical_width_depth_tradeoff c q hq hqc).2.2.2 t ht
  have h2 := resDepth_lt_leaves t.tree
  omega

/-! ## Section 6: Contrast with classical sub-critical trade-offs -/

/-- `resWidth` coincides with the library's `treeResWidth`. -/
theorem resWidth_eq_treeResWidth {n : Nat} (t : TreeResTree n) : resWidth t = treeResWidth t := by
  induction t with
  | leaf c => rfl
  | resolve v c l r ihL ihR => simp only [resWidth, treeResWidth, ihL, ihR]

/-- **Ben-Sasson–Wigderson is sub-critical.** Whatever minimum tree width `w` a formula on `n`
variables needs, the tree-like size bound `2 ^ (w - w₀)` never exceeds the critical threshold
`2 ^ n`, because a tree-like refutation with at most `2 ^ n` leaves always exists. -/
theorem bsw_tree_subcritical {n : Nat} {cnf : CNF n} (hu : CNF.Unsatisfiable cnf) {w : Nat}
    (hmin : ∀ t' : TreeResProof cnf, w ≤ treeResWidth t'.tree) :
    2 ^ (w - cnfWidth cnf) ≤ 2 ^ n := by
  obtain ⟨t, -, -, hl⟩ := treeRes_critical_upper_bound hu
  exact Nat.le_trans (bsw_tree_width_to_size hmin t).1 hl

/-- **Atserias–Lauria–Nordström is sub-critical.** The narrow-proofs-are-long bound
`m ^ (k - 1) ≤ k · size` for `alnFamily k m` is matched by a refutation of polynomial size
`(2N + 1) ^ (3k + 2)` (width `≤ 3k + 1`). -/
theorem aln_subcritical {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    m ^ (k - 1) ≤ k * (2 * PNP.ALNWidthSizeTightnessAndHierarchy.alnVars k m + 1) ^ (3 * k + 2) := by
  obtain ⟨-, -, ⟨π, -, hsz⟩, -, hlb, -⟩ :=
    PNP.ALNWidthSizeTightnessAndHierarchy.aln_narrow_proofs_maximally_long hk hm
  exact Nat.le_trans (hlb π) (Nat.mul_le_mul_left k hsz)

/-- **Pebbling time–space trade-offs are sub-critical.** On the XOR-substituted pebbling
formulas of `csTradeoffDAG`, short refutations have length linear in the number of vertices,
so the length lower bound for small clause space stays far below `2 ^ N`. -/
theorem pebbling_time_space_subcritical (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    ∃ p1 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof
        (PNP.pebXorCNF (PNP.csTradeoffDAG k L m hk hL hm)),
      p1.length ≤ 26 * (PNP.csTradeoffDAG k L m hk hL hm).numVerts + 5 ∧ p1.maxWidth ≤ 6 :=
  (PNP.pebbling_resolution_time_space_tradeoff k L m hk hL hm).2.2.1

/-- **Supercritical versus classical.** For `c ≥ 1` and admissible primes `q`, the family
`supercritCNF c q` on `N` variables: without a width bound every formula on `N` variables
(this one included) is refutable in depth `≤ N` with `≤ 2 ^ N` leaves, and every classical BSW
tree bound is `≤ 2 ^ N`; with width `≤ 13c + 4` the depth exceeds `N ^ c ≥ N`. -/
theorem supercritical_vs_classical (c q : Nat) (hc : 1 ≤ c) (hq : q.Prime)
    (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    (∃ t : TreeResProof (supercritCNF c q hq.pos),
      resDepth t.tree ≤ 2 * supercritK c * q ∧ t.tree.leaves ≤ 2 ^ (2 * supercritK c * q)) ∧
    (∀ w, (∀ t' : TreeResProof (supercritCNF c q hq.pos), w ≤ treeResWidth t'.tree) →
      2 ^ (w - cnfWidth (supercritCNF c q hq.pos)) ≤ 2 ^ (2 * supercritK c * q)) ∧
    (∀ t : TreeResProof (supercritCNF c q hq.pos), resWidth t.tree ≤ 13 * c + 4 →
      2 * supercritK c * q ≤ (2 * supercritK c * q) ^ c ∧
      (2 * supercritK c * q) ^ c < resDepth t.tree) := by
  obtain ⟨hu, -, -, hlb⟩ := razborov_supercritical_width_depth_tradeoff c q hq hqc
  refine ⟨?_, fun w hmin => bsw_tree_subcritical hu hmin, fun t ht =>
    ⟨Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hc) _, hlb t ht⟩⟩
  obtain ⟨t, hd, -, hl⟩ := treeRes_critical_upper_bound hu
  exact ⟨t, hd, hl⟩

end PNP.RazborovSupercriticalSeparations
