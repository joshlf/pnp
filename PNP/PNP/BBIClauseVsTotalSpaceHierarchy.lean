/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBISuperlinearSpaceLowerBound
import PNP.BonacinaTotalSpaceLowerBounds
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Clause Space versus Total Space: The Resolution Time–Space Regime Map

This module places the explicit trade-offs of `PNP.BBISuperlinearSpaceLowerBound` within the
complete landscape of Resolution length–space behaviour, separating what is proved from what
is not.

**Ceilings.** Every unsatisfiable CNF on `N` variables has a refutation of clause space `≤ N + 2`
and hence total literal space `≤ 2 N (N + 2)` (`res_universal_space_ceilings`). So clause space
is never superlinear in `N` for space-optimal proofs, and total space is at most quadratic.

**Floors.** Pigeonhole formulas `phpCNF n` (on `N = (n + 1) n` variables) need total space
`≥ n ^ 2 / 4` in every refutation (`php_total_space_floor`, from the Bonacina–Galesi–Thapen
style bound in `PNP.BonacinaTotalSpaceLowerBounds`). This is quadratic in the number of holes `n`
and *linear* in `N`.

**Three regimes.**
1. *No short proofs at all.* The expander parity formulas `expanderMod2CNF n` require
   length `≥ 2 ^ (n / C) - 1` in every refutation, whatever its clause or total space
   (`expander_exp_length_at_every_space`): exponential length even for superlinear total space,
   but this is a size lower bound, not a trade-off.
2. *Sublinear-space trade-off (proved).* `bbiFormula n c` has linear-length proofs and
   constant-space proofs, yet clause space `s ≤ n / 4` (or total space `ts < n / 4`) forces length
   `> n ^ (2 c + 1) / (16 s)` (`sublinear_space_superlinear_length_tradeoff`).
3. *Superlinear-space trade-off (structure proved, hardness not).* For any refutation of total
   space `ts`, however large (including `ts = N ^ (1 + ε)`), and any `T` with
   `(T + 1)(ts + 1) ≤ 2 ^ k`, a three-valued restriction makes all `T + 1` slice-boundary snapshots
   narrow, of width `< 2 k + 2 = O(log (T · ts))` (`bbi_superlinear_total_space_narrow_chain`).
   Thus a formula for which no such narrow slice chain exists has every total-space-`ts` refutation
   of length `> T · ℓ` (`bbi_superlinear_total_space_length_lb_of_no_narrow_chain`). The
   Beame–Beck–Impagliazzo theorem supplies exactly this hardness hypothesis for Tseitin formulas on
   grid-like graphs with `T` superpolynomial; that formula-specific step is *not* formalized here,
   so no unconditional superpolynomial bound for superlinear space is claimed.

**Parameters.** BBI's superlinear space bound is a bound on clause space `s` and total space
measured against the number of variables `N`; since every refutation's clause space is at most
`ts + 1`, our total-space statements follow from clause-space ones, and every narrow-chain
statement here is phrased with `s = ts + 1`.
-/

namespace PNP.BBIClauseVsTotalSpaceHierarchy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BBIKWaySubspaceAndTotalSpaceCore
open PNP.BBISuperlinearSpaceLowerBound

/-! ## Section 1: Ceilings and Floors -/

/-- **Universal ceilings (`res_universal_space_ceilings`).** Every unsatisfiable CNF on `N`
variables has a refutation of clause space `≤ N + 2` and total space `≤ 2 N (N + 2)`. -/
theorem res_universal_space_ceilings {N : Nat} {cnf : CNF N} (h : cnf.Unsatisfiable) :
    ∃ π : ResConfigProof cnf, π.clauseSpace ≤ N + 2 ∧ π.totalSpace ≤ 2 * N * (N + 2) := by
  obtain ⟨π, hπ⟩ := every_unsat_cnf_refutable_in_linear_clause_space h
  exact ⟨π, hπ, le_trans (resConfig_totalSpace_le_mul_clauseSpace π) (Nat.mul_le_mul_left _ hπ)⟩

/-- Total space never falls below clause space minus one. -/
theorem clauseSpace_le_totalSpace_succ {N : Nat} {cnf : CNF N} (π : ResConfigProof cnf) :
    π.clauseSpace ≤ π.totalSpace + 1 :=
  resConfig_clauseSpace_le_total_add_one π

/-- **Pigeonhole total-space floor (`php_total_space_floor`).** Every refutation of `phpCNF n`
(on `(n + 1) n` variables) has total space `≥ n ^ 2 / 4`; together with the ceiling this pins the
total space of `phpCNF n` between `n ^ 2 / 4` and `2 N (N + 2)` for `N = (n + 1) n`. -/
theorem php_total_space_floor (n : Nat) :
    (∀ π : ResConfigProof (phpCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∃ π : ResConfigProof (phpCNF n), π.totalSpace ≤ 2 * ((n + 1) * n) * ((n + 1) * n + 2)) := by
  refine ⟨PNP.BonacinaTotalSpaceLowerBounds.php_totalSpace_sharp_lb n, ?_⟩
  obtain ⟨π, -, hπ⟩ := res_universal_space_ceilings (phpCNF_unsat n)
  exact ⟨π, hπ⟩

/-! ## Section 2: Regime 1 — Exponential Length at Every Space -/

/-- **Exponential length at every space (`expander_exp_length_at_every_space`).** There is a
constant `C ≥ 1` such that for all `n ≥ C`, the unsatisfiable expander parity CNF
`expanderMod2CNF n` has refutations (of clause space `≤ n + 2`), but every refutation, of any
clause or total space, has length `≥ 2 ^ (n / C) - 1`. -/
theorem expander_exp_length_at_every_space :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      (∃ π : ResConfigProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        π.clauseSpace ≤ n + 2) ∧
      ∀ π : ResConfigProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 ^ (n / C) ≤ π.length + 1 := by
  obtain ⟨C, hC, hall⟩ := PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb
  refine ⟨C, hC, fun n hn => ⟨?_, fun π => ?_⟩⟩
  · obtain ⟨π, hπ⟩ := every_unsat_cnf_refutable_in_linear_clause_space
      (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF_unsat n)
    exact ⟨π, hπ⟩
  · obtain ⟨h2, -, -⟩ := hall n hn
    exact le_trans (h2 (resConfig_to_dagRes π)).2 (resConfig_to_dagRes_spec π).1

/-! ## Section 3: Regime 2 — Sublinear Space, Superlinear Length -/

/-- **Sublinear-space trade-off (`sublinear_space_superlinear_length_tradeoff`).** For every
`c ≥ 1` and `n ≥ 2`, `bbiFormula n c` (on `N ≤ 8 n ^ (c + 1)` variables) has a refutation of
length `O(N)` and one of clause space `≤ 34`, while every refutation with clause space
`s ≤ n / 4` has length `> n ^ (2 c + 1) / (16 s)`, and every refutation with total space
`ts + 1 ≤ n / 4` has length `> n ^ (2 c + 1) / (16 (ts + 1))`. -/
theorem sublinear_space_superlinear_length_tradeoff (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    bbiNumVars n c hn ≤ 8 * n ^ (c + 1) ∧
    (∃ π : ResConfigProof (bbiFormula n c hn),
      π.length ≤ 13 * bbiNumVars n c hn + 5 ∧ π.maxWidth ≤ 6) ∧
    (∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34) ∧
    (∀ π : ResConfigProof (bbiFormula n c hn), 4 * π.clauseSpace ≤ n →
      n ^ (2 * c + 1) / (16 * π.clauseSpace) < π.length) ∧
    (∀ π : ResConfigProof (bbiFormula n c hn), 4 * (π.totalSpace + 1) ≤ n →
      n ^ (2 * c + 1) / (16 * (π.totalSpace + 1)) < π.length) := by
  obtain ⟨p₁, -, hw₁, hl₁⟩ := bbiFormula_poly_length_ub n c hn
  obtain ⟨p₂, hs₂, -⟩ := bbiFormula_const_space_ub n c hn
  refine ⟨(bbiFormula_numVars_bounds n c hn).2, ⟨p₁, hl₁, hw₁⟩, ⟨p₂, hs₂⟩,
    fun π hs => bbi_res_length_lb_div n c hc hn π hs, fun π hts => ?_⟩
  have h := bbi_res_length_totalSpace_tradeoff n c hc hn π hts
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  calc n ^ (2 * c + 1) < 16 * (π.totalSpace + 1) * π.length := h
    _ = π.length * (16 * (π.totalSpace + 1)) := by ring

/-! ## Section 4: Regime 3 — Superlinear Space -/

/-- Logarithmic width suffices for the three-valued union bound:
if `X ≤ 2 ^ k` then `X · 2 ^ (2 k + 2) < 3 ^ (2 k + 2)`. -/
theorem log_width_suffices {X k : Nat} (hX : X ≤ 2 ^ k) : X * 2 ^ (2 * k + 2) < 3 ^ (2 * k + 2) := by
  have h1 : X * 2 ^ (2 * k + 2) ≤ 2 ^ k * 2 ^ (2 * k + 2) := Nat.mul_le_mul_right _ hX
  have h2 : 2 ^ k * 2 ^ (2 * k + 2) = 4 * 8 ^ k := by
    rw [← pow_add, show k + (2 * k + 2) = 3 * k + 2 by ring, pow_add, pow_mul]; norm_num; ring
  have h3 : 3 ^ (2 * k + 2) = 9 * 9 ^ k := by
    rw [pow_add, pow_mul]; norm_num; ring
  have h4 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h5 : 0 < 9 ^ k := Nat.pow_pos (by norm_num)
  omega

/-- **Narrow snapshots in the superlinear regime (`bbi_superlinear_total_space_narrow_chain`).**
For every refutation `π` of every CNF, of arbitrary (in particular superlinear) total space
`ts = π.totalSpace`, every `T ≥ 1` and `k` with `(T + 1)(ts + 1) ≤ 2 ^ k`, some three-valued
restriction `ρ` yields a narrow slice chain: `T` slices of `≤ ⌈L / T⌉` axioms each, between
`T + 1` snapshots of `≤ ts + 1` clauses all satisfied by `ρ` or of width `< 2 k + 2`. -/
theorem bbi_superlinear_total_space_narrow_chain {N : Nat} {cnf : CNF N} (π : ResConfigProof cnf)
    {T k : Nat} (hT : 1 ≤ T) (hk : (T + 1) * (π.totalSpace + 1) ≤ 2 ^ k) :
    ∃ ρ : Fin N → Option Bool,
      Nonempty (NarrowSliceChain stdDec cnf ρ T (sliceLen π.length T) (π.totalSpace + 1)
        (2 * k + 2)) := by
  have hcs := resConfig_clauseSpace_le_total_add_one π
  have hcount : (T + 1) * π.clauseSpace * 2 ^ (2 * k + 2) < 3 ^ (2 * k + 2) := by
    have := log_width_suffices (X := (T + 1) * π.clauseSpace) (k := k)
      (le_trans (Nat.mul_le_mul_left _ hcs) hk)
    exact this
  obtain ⟨ρ, ⟨C⟩⟩ := bbi_narrow_slice_chain stdDec π hT 1 (2 * k + 2) one_le_symbolsFor_stdDec
    (by simp) (by simp) (by simpa using hcount)
  exact ⟨ρ, ⟨{ M := C.M
               start := C.start
               finish := C.finish
               space := fun i hi => le_trans (C.space i hi) hcs
               narrow := C.narrow
               link := C.link }⟩⟩

/-- **Superlinear-space length bound from narrow-chain hardness
(`bbi_superlinear_total_space_length_lb_of_no_narrow_chain`).** Let `S` be any total-space budget
(e.g. `S = N ^ (1 + ε)`), `T ≥ 1`, and `k` with `(T + 1)(S + 1) ≤ 2 ^ k`. If no three-valued
restriction has a narrow slice chain with `T` slices of `≤ ℓ` axioms, memories of `≤ S + 1`
clauses, and width `< 2 k + 2`, then every refutation of total space `≤ S` has length `> T · ℓ`.
(The hypothesis is the formula-specific step that Beame–Beck–Impagliazzo establish for Tseitin
formulas on grid-like graphs; it is not formalized here.) -/
theorem bbi_superlinear_total_space_length_lb_of_no_narrow_chain {N : Nat} {cnf : CNF N}
    {S T k ℓ : Nat} (hT : 1 ≤ T) (hk : (T + 1) * (S + 1) ≤ 2 ^ k)
    (hno : ∀ ρ : Fin N → Option Bool,
      IsEmpty (NarrowSliceChain stdDec cnf ρ T ℓ (S + 1) (2 * k + 2)))
    (π : ResConfigProof cnf) (hS : π.totalSpace ≤ S) :
    T * ℓ < π.length := by
  have hcs : π.clauseSpace ≤ S + 1 := le_trans (resConfig_clauseSpace_le_total_add_one π) (by omega)
  exact bbi_length_lb_of_no_chain stdDec (a := 1) hT one_le_symbolsFor_stdDec (by simp) (by simp)
    (by simpa using log_width_suffices hk) hno π hcs

/-- Exponential form of the conditional bound: with `T = 2 ^ t` slices and per-slice axiom budget
`ℓ`, narrow-chain hardness at width `< 2 (t + u + 1) + 2` (where `S + 1 ≤ 2 ^ u`) forces length
`> 2 ^ t · ℓ` for every refutation of total space `≤ S`. -/
theorem bbi_superlinear_total_space_exp_length_lb_of_no_narrow_chain {N : Nat} {cnf : CNF N}
    {S t u ℓ : Nat} (hu : S + 1 ≤ 2 ^ u)
    (hno : ∀ ρ : Fin N → Option Bool,
      IsEmpty (NarrowSliceChain stdDec cnf ρ (2 ^ t) ℓ (S + 1) (2 * (t + u + 1) + 2)))
    (π : ResConfigProof cnf) (hS : π.totalSpace ≤ S) :
    2 ^ t * ℓ < π.length := by
  have hT : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hk : (2 ^ t + 1) * (S + 1) ≤ 2 ^ (t + u + 1) := by
    have h1 : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
    calc (2 ^ t + 1) * (S + 1) ≤ 2 ^ (t + 1) * 2 ^ u := Nat.mul_le_mul h1 hu
      _ = 2 ^ (t + u + 1) := by rw [← pow_add]; congr 1; ring
  exact bbi_superlinear_total_space_length_lb_of_no_narrow_chain hT hk hno π hS

/-! ## Section 5: The Regime Map -/

/-- **Resolution time–space regime map (`res_time_space_regime_map`).**
1. ceilings: clause space `≤ N + 2`, total space `≤ 2 N (N + 2)`, for every unsatisfiable CNF;
2. pigeonhole floor: total space `≥ n ^ 2 / 4` for `phpCNF n`;
3. exponential length at every space for `expanderMod2CNF n`, `n ≥ C`;
4. sublinear-space superlinear-length trade-off for `bbiFormula n c`;
5. narrow slice chains at width `O(log (T · ts))` for every refutation, however large its total
   space. -/
theorem res_time_space_regime_map :
    (∀ {N : Nat} {cnf : CNF N}, cnf.Unsatisfiable →
      ∃ π : ResConfigProof cnf, π.clauseSpace ≤ N + 2 ∧ π.totalSpace ≤ 2 * N * (N + 2)) ∧
    (∀ (n : Nat) (π : ResConfigProof (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : ResConfigProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        2 ^ (n / C) ≤ π.length + 1) ∧
    (∀ (n c : Nat), 1 ≤ c → ∀ (hn : 2 ≤ n),
      (∃ π : ResConfigProof (bbiFormula n c hn), π.length ≤ 13 * bbiNumVars n c hn + 5) ∧
      (∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34) ∧
      ∀ π : ResConfigProof (bbiFormula n c hn), 4 * π.clauseSpace ≤ n →
        n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length) ∧
    (∀ {N : Nat} {cnf : CNF N} (π : ResConfigProof cnf) {T k : Nat}, 1 ≤ T →
      (T + 1) * (π.totalSpace + 1) ≤ 2 ^ k →
      ∃ ρ : Fin N → Option Bool,
        Nonempty (NarrowSliceChain stdDec cnf ρ T (sliceLen π.length T) (π.totalSpace + 1)
          (2 * k + 2))) := by
  refine ⟨fun h => res_universal_space_ceilings h, fun n => (php_total_space_floor n).1, ?_,
    fun n c hc hn => ?_, fun π _ _ hT hk => bbi_superlinear_total_space_narrow_chain π hT hk⟩
  · obtain ⟨C, hC, h⟩ := expander_exp_length_at_every_space
    exact ⟨C, hC, fun n hn => (h n hn).2⟩
  · obtain ⟨p₁, -, -, hl₁⟩ := bbiFormula_poly_length_ub n c hn
    obtain ⟨p₂, hs₂, -⟩ := bbiFormula_const_space_ub n c hn
    exact ⟨⟨p₁, hl₁⟩, ⟨p₂, hs₂⟩, fun π hs => bbi_res_length_space_tradeoff n c hc hn π hs⟩

end PNP.BBIClauseVsTotalSpaceHierarchy
