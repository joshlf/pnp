/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALNRandomRestrictionCliqueLB
import Mathlib.Tactic.Ring

/-!
# Narrow Proofs May Be Maximally Long: Tightness, Non-Reversibility, and Automation

This module assembles the upper bounds of `ALNRelativizedCliqueCNFCore` and the lower bounds of
`ALNRandomRestrictionCliqueLB` into the theorem of Atserias, Lauria, and Nordström that the
counting bound "width `w` implies size `N^{O(w)}`" is tight up to a constant factor in the
exponent, and derives its consequences for the Ben-Sasson–Wigderson size–width relation and
for width-bounded proof search.

Throughout, `alnFamily k m = alnCNF k m (k - 1)` is the layered relativized pigeonhole formula
with `k` slots, blocks of `m` pigeons, and `k - 1` holes, over `N = alnN k m (k - 1)
= k * (m * (k + 1))` variables, with initial clauses of width at most `max 4 k`.

## Main results

* `aln_narrow_proofs_maximally_long` — for `1 ≤ k` and `1 ≤ m`: `alnFamily k m` is
  unsatisfiable, has a refutation of width `≤ 3k + 1` and size `≤ (2N + 1) ^ (3k + 2)`, every
  refutation has width `≥ k - 1`, and every refutation has size `≥ m ^ (k - 1) / k`,
  equivalently `N ^ (k - 1) ≤ k * (k * (k + 1)) ^ (k - 1) * size`. Both size exponents are
  `Θ(k)`.
* `aln_growing_k_lower_bound` — when `k * (k + 1) ≤ m` (so `k` may grow like `N^{1/3}`),
  every refutation has size `≥ N^{(k-1)/2} / k`, stated as `N ^ (k - 1) ≤ (k * size) ^ 2`.
* `aln_min_width_sandwich` — the minimum refutation width lies in `[k - 1, 3k + 1]`.
* `no_fixed_degree_size_bound` / `bsw_tradeoff_not_reversible` — for every degree `d` and
  constant `C`, there is no bound `size ≤ C * N ^ d` valid for all formulas refutable in
  width `3d + 7`: the Ben-Sasson–Wigderson implication "short ⇒ narrow" cannot be reversed
  into "narrow ⇒ short" with any fixed polynomial.
* `bsw_bound_trivial_on_aln` — on `alnFamily k m`, whenever `(3k + 1)^2 < 8N`, the
  Ben-Sasson–Wigderson width-to-size lower bound `2 ^ ((w - w₀)^2 / (8N))` evaluates to `1`,
  while the true minimum size is `≥ m ^ (k - 1) / k`.
* `width_bounded_search_tight` — the width-bounded saturation search at width `3k + 1`
  succeeds on `alnFamily k m` with output size `≤ (2N + 1) ^ (3k + 2)`, and every output (indeed
  every refutation) has size `≥ m ^ (k - 1) / k`, so the `N^{O(w)}` guarantee of width-bounded
  search cannot be improved beyond a constant factor in the exponent. (Informally, the same
  applies to the Atserias–Fichte–Thurley `N^{O(w)}` running-time bound for CDCL solvers, whose
  traces are Resolution refutations; that CDCL model is not formalized here.)

## References

* Albert Atserias, Massimo Lauria, and Jakob Nordström, *Narrow proofs may be maximally long*,
  ACM Transactions on Computational Logic 17(3), Article 19, 2016.
* Eli Ben-Sasson and Avi Wigderson, *Short proofs are narrow — resolution made simple*,
  Journal of the ACM 48(2):149–169, 2001.
* Albert Atserias, Johannes Klaus Fichte, and Marc Thurley, *Clause-learning algorithms with
  many restarts and bounded-width resolution*, Journal of Artificial Intelligence Research
  40:353–373, 2011.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ALNWidthSizeTightnessAndHierarchy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BSWWidthBoundedResAutomator
open PNP.ALNRelativizedCliqueCNFCore
open PNP.ALNRandomRestrictionCliqueLB

/-! ## Section 1: The ALN family -/

/-- Number of variables of the ALN family: `alnN k m (k - 1)`. -/
abbrev alnVars (k m : Nat) : Nat := alnN k m (k - 1)

/-- The ALN family `alnCNF k m (k - 1)`: `k` slots, blocks of `m` pigeons, `k - 1` holes. -/
abbrev alnFamily (k m : Nat) : CNF (alnVars k m) := alnCNF k m (k - 1)

/-- For `1 ≤ k`, the ALN family has exactly `k * (m * (k + 1))` variables. -/
theorem alnVars_eq {k m : Nat} (hk : 1 ≤ k) : alnVars k m = k * (m * (k + 1)) := by
  simp only [alnVars, alnN]
  congr 2
  omega

/-- `N ^ (k - 1) = (k * (k + 1)) ^ (k - 1) * m ^ (k - 1)` for the ALN family. -/
theorem alnVars_pow {k m : Nat} (hk : 1 ≤ k) :
    alnVars k m ^ (k - 1) = (k * (k + 1)) ^ (k - 1) * m ^ (k - 1) := by
  rw [alnVars_eq hk, ← Nat.mul_pow]
  congr 1
  ring

/-! ## Section 2: The main tightness theorem -/

/-- **Narrow proofs may be maximally long (`aln_narrow_proofs_maximally_long`).** For
`1 ≤ k` and `1 ≤ m`, with `N = alnVars k m`:

1. `alnFamily k m` is unsatisfiable and its initial clauses have width `≤ max 4 k`;
2. it has a refutation of width `≤ 3k + 1` and size `≤ (2N + 1) ^ (3k + 2)`;
3. every refutation has width `≥ k - 1`;
4. every refutation `π` satisfies `m ^ (k - 1) ≤ k * π.size`;
5. every refutation `π` satisfies `N ^ (k - 1) ≤ k * (k * (k + 1)) ^ (k - 1) * π.size`. -/
theorem aln_narrow_proofs_maximally_long {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    CNF.Unsatisfiable (alnFamily k m) ∧
    cnfWidth (alnFamily k m) ≤ max 4 k ∧
    (∃ π : DAGResProof (alnFamily k m),
      π.width ≤ 3 * k + 1 ∧ π.size ≤ (2 * alnVars k m + 1) ^ (3 * k + 2)) ∧
    (∀ π : DAGResProof (alnFamily k m), k - 1 ≤ π.width) ∧
    (∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size) ∧
    (∀ π : DAGResProof (alnFamily k m),
      alnVars k m ^ (k - 1) ≤ k * (k * (k + 1)) ^ (k - 1) * π.size) := by
  have hhk : k - 1 < k := by omega
  refine ⟨alnCNF_unsat_of_lt hm hhk, ?_, ?_, fun π => aln_dagRes_width_lower_bound hm π,
    fun π => aln_dagRes_size_lower_bound_pred hk π, fun π => ?_⟩
  · have h := cnfWidth_alnCNF_le k m (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rwa [hk1] at h
  · obtain ⟨π, hw, hs⟩ := alnCNF_narrow_and_short_refutation hm hhk
    refine ⟨π, by omega, ?_⟩
    have he : 2 * k + (k - 1) + 3 = 3 * k + 2 := by omega
    rwa [he] at hs
  · rw [alnVars_pow hk]
    have := aln_dagRes_size_lower_bound_pred hk π
    calc (k * (k + 1)) ^ (k - 1) * m ^ (k - 1) ≤ (k * (k + 1)) ^ (k - 1) * (k * π.size) :=
          Nat.mul_le_mul_left _ this
      _ = k * (k * (k + 1)) ^ (k - 1) * π.size := by ring

/-- **Growing-`k` form (`aln_growing_k_lower_bound`):** if `k * (k + 1) ≤ m` (so `N ≤ m ^ 2`
and `k` may be as large as about `N^{1/3}`), every refutation `π` of `alnFamily k m` satisfies
`N ^ (k - 1) ≤ (k * π.size) ^ 2`, i.e. `π.size ≥ N^{(k-1)/2} / k`. -/
theorem aln_growing_k_lower_bound {k m : Nat} (hk : 1 ≤ k) (hkm : k * (k + 1) ≤ m)
    (π : DAGResProof (alnFamily k m)) : alnVars k m ^ (k - 1) ≤ (k * π.size) ^ 2 := by
  have hN : alnVars k m ≤ m ^ 2 := by
    rw [alnVars_eq hk]
    calc k * (m * (k + 1)) = (k * (k + 1)) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hkm
      _ = m ^ 2 := (Nat.pow_two m).symm
  have hlb := aln_dagRes_size_lower_bound_pred hk π
  calc alnVars k m ^ (k - 1) ≤ (m ^ 2) ^ (k - 1) := Nat.pow_le_pow_left hN _
    _ = (m ^ (k - 1)) ^ 2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (k * π.size) ^ 2 := Nat.pow_le_pow_left hlb 2

/-! ## Section 3: Minimum width -/

/-- `minDAGResWidth` is attained whenever some refutation exists. -/
theorem exists_width_eq_minDAGResWidth {n : Nat} {F : CNF n} (π : DAGResProof F) :
    ∃ π' : DAGResProof F, π'.width = minDAGResWidth F := by
  classical
  have hex : ∃ w : Nat, ∃ π' : DAGResProof F, π'.width = w := ⟨π.width, π, rfl⟩
  have hdef : minDAGResWidth F = Nat.find hex := by
    dsimp only [minDAGResWidth]
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  exact Nat.find_spec hex

/-- **Width sandwich (`aln_min_width_sandwich`):** for `1 ≤ k` and `1 ≤ m`, the minimum
refutation width of `alnFamily k m` lies between `k - 1` and `3k + 1`. -/
theorem aln_min_width_sandwich {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    k - 1 ≤ minDAGResWidth (alnFamily k m) ∧ minDAGResWidth (alnFamily k m) ≤ 3 * k + 1 := by
  obtain ⟨-, -, ⟨π, hw, -⟩, hwl, -, -⟩ := aln_narrow_proofs_maximally_long hk hm
  obtain ⟨π', hπ'⟩ := exists_width_eq_minDAGResWidth π
  exact ⟨hπ' ▸ hwl π', Nat.le_trans (minDAGResWidth_le π) hw⟩

/-! ## Section 4: Ben-Sasson–Wigderson non-reversibility -/

/-- **Fixed-degree counterexample (`aln_beats_fixed_degree`):** for all `d C : Nat`, the ALN
family with `k = d + 2` slots and block size `m = (d + 2) * C * ((d + 2) * (d + 3)) ^ d + 1` has
a refutation of width `≤ 3d + 7`, yet every refutation has size `> C * N ^ d`. -/
theorem aln_beats_fixed_degree (d C : Nat) :
    let k := d + 2
    let m := (d + 2) * C * ((d + 2) * (d + 3)) ^ d + 1
    (∃ π : DAGResProof (alnFamily k m), π.width ≤ 3 * d + 7) ∧
    ∀ π : DAGResProof (alnFamily k m), C * alnVars k m ^ d < π.size := by
  intro k m
  have hk : 1 ≤ k := by omega
  have hm : 1 ≤ m := by omega
  obtain ⟨-, -, ⟨π, hw, -⟩, -, hlb, -⟩ := aln_narrow_proofs_maximally_long hk hm
  refine ⟨⟨π, by omega⟩, fun π' => ?_⟩
  have hsz := hlb π'
  have hk1 : k - 1 = d + 1 := by omega
  rw [hk1] at hsz
  have hN : alnVars k m ^ d = ((d + 2) * (d + 3)) ^ d * m ^ d := by
    rw [alnVars_eq hk, ← Nat.mul_pow]
    congr 1
    simp only [k]
    ring
  set A := ((d + 2) * (d + 3)) ^ d with hA
  have hmA : (d + 2) * C * A < m := Nat.lt_succ_self _
  have hmd : 0 < m ^ d := pow_pos hm d
  have hkey : (d + 2) * (C * alnVars k m ^ d) < (d + 2) * π'.size := by
    rw [hN]
    calc (d + 2) * (C * (A * m ^ d)) = ((d + 2) * C * A) * m ^ d := by ring
      _ < m * m ^ d := Nat.mul_lt_mul_of_pos_right hmA hmd
      _ = m ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ k * π'.size := hsz
      _ = (d + 2) * π'.size := rfl
  exact Nat.lt_of_mul_lt_mul_left hkey

/-- **No fixed-degree size bound for narrow refutations (`no_fixed_degree_size_bound`):** for
every degree `d` and constant `C`, it is false that every formula over `n` variables with a
refutation of width `≤ 3d + 7` has a refutation of size `≤ C * n ^ d`. -/
theorem no_fixed_degree_size_bound (d C : Nat) :
    ¬ ∀ (n : Nat) (F : CNF n), (∃ π : DAGResProof F, π.width ≤ 3 * d + 7) →
      ∃ π : DAGResProof F, π.size ≤ C * n ^ d := by
  intro hall
  obtain ⟨hnarrow, hlong⟩ := aln_beats_fixed_degree d C
  obtain ⟨π, hπ⟩ := hall _ _ hnarrow
  exact absurd hπ (Nat.not_le.mpr (hlong π))

/-- **The Ben-Sasson–Wigderson trade-off is not reversible (`bsw_tradeoff_not_reversible`).**
Ben-Sasson–Wigderson: every refutation has size `≥ 2 ^ ((w - w₀)^2 / (8N))` where `w` is the
minimum refutation width ("short proofs are narrow"). Atserias–Lauria–Nordström: the converse
"narrow proofs are short" fails maximally, since for every fixed `d` and `C` some formula
refutable in width `3d + 7` needs size `> C * N ^ d`. -/
theorem bsw_tradeoff_not_reversible :
    (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
      2 ^ ((minDAGResWidth F - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ d C : Nat, ¬ ∀ (n : Nat) (F : CNF n), (∃ π : DAGResProof F, π.width ≤ 3 * d + 7) →
      ∃ π : DAGResProof F, π.size ≤ C * n ^ d) :=
  ⟨fun F π => (bsw_general_width_size_tradeoff F).2.1 π, no_fixed_degree_size_bound⟩

/-- **BSW is trivial on the ALN family (`bsw_bound_trivial_on_aln`):** for `1 ≤ k`, `1 ≤ m`,
and `(3k + 1)^2 < 8N`, the Ben-Sasson–Wigderson lower bound on `alnFamily k m` equals `1`, while
every refutation has size `≥ m ^ (k - 1) / k`. -/
theorem bsw_bound_trivial_on_aln {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsmall : (3 * k + 1) ^ 2 < 8 * alnVars k m) :
    2 ^ ((minDAGResWidth (alnFamily k m) - cnfWidth (alnFamily k m)) ^ 2 /
      (8 * alnVars k m)) = 1 ∧
    ∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size := by
  refine ⟨?_, (aln_narrow_proofs_maximally_long hk hm).2.2.2.2.1⟩
  have hw := (aln_min_width_sandwich hk hm).2
  have hsq : (minDAGResWidth (alnFamily k m) - cnfWidth (alnFamily k m)) ^ 2 ≤ (3 * k + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ _) hw) 2
  have hdiv : (minDAGResWidth (alnFamily k m) - cnfWidth (alnFamily k m)) ^ 2 /
      (8 * alnVars k m) = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hsq hsmall)
  rw [hdiv, Nat.pow_zero]

/-! ## Section 5: Tightness of width-bounded proof search -/

/-- **Width-bounded search is tight (`width_bounded_search_tight`):** for `1 ≤ k` and `1 ≤ m`,
the width-bounded saturation search at width `3k + 1` succeeds on `alnFamily k m`, its output has
width `≤ 3k + 1` and size `≤ (2N + 1) ^ (3k + 2)`, and every output, like every refutation, has
size `≥ m ^ (k - 1) / k`. -/
theorem width_bounded_search_tight {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (∃ π : DAGResProof (alnFamily k m),
      widthBoundedResSearch (alnFamily k m) (3 * k + 1) = some π ∧
      π.width ≤ 3 * k + 1 ∧ π.size ≤ (2 * alnVars k m + 1) ^ (3 * k + 2)) ∧
    (∀ π : DAGResProof (alnFamily k m),
      widthBoundedResSearch (alnFamily k m) (3 * k + 1) = some π → m ^ (k - 1) ≤ k * π.size) := by
  obtain ⟨-, -, ⟨π, hw, -⟩, -, hlb, -⟩ := aln_narrow_proofs_maximally_long hk hm
  obtain ⟨π', hsearch, hw', hs'⟩ := widthBoundedResSearch_complete_of_width π hw
  refine ⟨⟨π', hsearch, hw', Nat.le_trans hs' (Nat.pow_le_pow_right (by omega) ?_)⟩,
    fun π'' _ => hlb π''⟩
  have := Nat.min_le_left (3 * k + 1) (2 * alnVars k m)
  omega

/-- **Exponent tightness (`aln_size_exponent_theta_k`):** for `1 ≤ k` and `1 ≤ m`, the minimum
refutation size `S` of `alnFamily k m` satisfies `m ^ (k - 1) ≤ k * S` and
`S ≤ (2N + 1) ^ (3k + 2)` with `N = k * (m * (k + 1))`; in particular `log S = Θ(k log m)`
whenever `k ≤ m^{o(1)}`. -/
theorem aln_size_exponent_theta_k {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ S : Nat, (∃ π : DAGResProof (alnFamily k m), π.size = S) ∧
      (∀ π : DAGResProof (alnFamily k m), S ≤ π.size) ∧
      m ^ (k - 1) ≤ k * S ∧ S ≤ (2 * (k * (m * (k + 1))) + 1) ^ (3 * k + 2) := by
  classical
  obtain ⟨-, -, ⟨π, -, hs⟩, -, hlb, -⟩ := aln_narrow_proofs_maximally_long hk hm
  have hex : ∃ S : Nat, ∃ π : DAGResProof (alnFamily k m), π.size = S := ⟨π.size, π, rfl⟩
  obtain ⟨πS, hπS⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨πS, hπS⟩, fun π' => Nat.find_min' hex ⟨π', rfl⟩, ?_, ?_⟩
  · rw [← hπS]
    exact hlb πS
  · rw [← alnVars_eq hk]
    exact Nat.le_trans (Nat.find_min' hex ⟨π, rfl⟩) hs

end PNP.ALNWidthSizeTightnessAndHierarchy
