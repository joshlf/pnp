/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGHMPChvatalGomoryProtectionCore

/-!
# Chvátal–Gomory Rank Lower Bounds: Wide CNFs, Hypercube & Parity, and Expander Tseitin

This module turns the half-integral Prover–Adversary game of Buresh-Oppenheim, Galesi, Hoory,
Magen, and Pitassi (Theory of Computing 2 (2006), 65–90) into statements about the exact
Chvátal–Gomory rank `cnfCGRank` of `PNP.BGHMPChvatalGomoryProtectionCore`. By the rank = minimum
depth theorem of that module, each bound is also a bound on the division depth of every
Cutting Planes refutation.

1. **CNFs of large minimum clause width (`minWidth_cgRank_lb`).**
   Suppose every clause of an unsatisfiable CNF mentions at least `W ≥ 2` distinct variables.
   Then the all-`1/2` point survives `W - 2` closure rounds, so the rank is at least `W - 1`.
   The Prover strategy is simple: a half-integral point with at most `W - 2 - m` non-half
   coordinates satisfies every clause fractionally (each clause still has two `1/2`
   literals), and each Adversary flip uses up one coordinate (`minWidth_proverWin`). The
   strategy is stated as a `ProverWin` certificate, so later modules can reuse it for the
   Lovász–Schrijver hierarchies.
2. **Exact rank values for the hypercube and parity CNFs.**
   The bounds for `allCubeCNF n` and `unsatParityCNF n` in `PNP.ChvatalGomoryRankBounds`
   pin down the exact rank: `cnfCGRank = n - 1` for `n ≥ 2` (`allCubeCNF_cnfCGRank_eq`,
   `unsatParityCNF_cnfCGRank_eq`).
3. **Expander Tseitin formulas (`tseitin_cnfCGRank_ge`).**
   On a `(r, 2 + p/q)`-edge-expander, the Prover wins `m` rounds from the all-`1/2` point
   whenever `q · m < p · r` (BGHMP Theorem 4.7, formalized in `PNP.ChvatalGomoryRankBounds`).
   This module exposes that win as a reusable certificate (`tseitin_halfPoint_proverWin`) and
   converts it into `m + 1 ≤ cnfCGRank`. Since the rank never exceeds the number of
   variables, the complete-graph instance is sandwiched between `(n/2 - 2)(n/2)` and the
   number of edges (`completeGraphTseitin_cnfCGRank_sandwich`), so it is linear in the number
   of variables up to a constant factor.

## Scope

- The minimum-width bound is only as strong as the clause width. For `k`-CNFs with constant
  `k`, it gives rank at least `k - 1`. The `Ω(n)` bound for random `k`-CNFs in BGHMP uses the
  expansion of random formulas and a closure argument, and it is not formalized here.
- The explicit expander instance is the complete graph `K_n`. Its Tseitin CNF has clauses of
  width `n - 1`, so its size is exponential in `n`. No explicit constant-degree edge expander
  with expansion above `2` is constructed here; the theorem `tseitin_cnfCGRank_ge` applies to
  any graph that comes with an `EdgeExpander` proof.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGHMPTseitinAndKCnfRankLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.BGHMPChvatalGomoryProtectionCore

/-! ## Section 1: Counting Non-Half Coordinates -/

/-- The set of coordinates of `x` that are not equal to `1/2`. -/
def nonHalfSet {n : Nat} (x : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ (1 : ℚ) / 2)

/-- The number of coordinates of `x` that are not equal to `1/2`. -/
def numNonHalves {n : Nat} (x : Fin n → ℚ) : Nat :=
  (nonHalfSet x).card

/-- The all-`1/2` point has no non-half coordinates. -/
theorem numNonHalves_allHalf {n : Nat} : numNonHalves (fun _ : Fin n => (1 : ℚ) / 2) = 0 := by
  simp [numNonHalves, nonHalfSet]

/-- Flipping a `1/2` coordinate to a value other than `1/2` adds one non-half coordinate. -/
theorem numNonHalves_update {n : Nat} {x : Fin n → ℚ} {i : Fin n} (hi : x i = (1 : ℚ) / 2)
    {v : ℚ} (hv : v ≠ (1 : ℚ) / 2) :
    numNonHalves (updatePoint x i v) = numNonHalves x + 1 := by
  have hset : nonHalfSet (updatePoint x i v) = insert i (nonHalfSet x) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [nonHalfSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        updatePoint_self, true_or, iff_true]
      exact hv
    · simp [nonHalfSet, updatePoint_ne x hj, hj]
  have hnot : i ∉ nonHalfSet x := by simp [nonHalfSet, hi]
  rw [numNonHalves, hset, Finset.card_insert_of_notMem hnot]
  rfl

/-- The all-`1/2` point is half-integral. -/
theorem halfIntegral_allHalf {n : Nat} : HalfIntegral (fun _ : Fin n => (1 : ℚ) / 2) :=
  fun _ => Or.inr (Or.inl rfl)

/-! ## Section 2: CNFs of Large Minimum Clause Width -/

/-- The set of distinct variables mentioned by a clause. -/
def clauseVarSet {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Every clause of `cnf` mentions at least `W` distinct variables. -/
def MinClauseWidth {n : Nat} (W : Nat) (cnf : CNF n) : Prop :=
  ∀ c ∈ cnf, W ≤ (clauseVarSet c).card

/-- If a clause mentions at least `W` distinct variables and `x` has at most `W - 2` non-half
coordinates, then at least two literals of the clause sit on `1/2` coordinates. -/
theorem two_halves_of_few_nonHalves {n W : Nat} {c : Clause n} {x : Fin n → ℚ}
    (hW : W ≤ (clauseVarSet c).card) (hfew : numNonHalves x + 2 ≤ W) :
    2 ≤ (c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := clauseVarSet c) (fun v => x v = (1 : ℚ) / 2)
  have hneg : ((clauseVarSet c).filter (fun v => ¬ x v = (1 : ℚ) / 2)).card ≤ numNonHalves x := by
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter] at hv
    simp only [nonHalfSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv.2
  have hH : 2 ≤ ((clauseVarSet c).filter (fun v => x v = (1 : ℚ) / 2)).card := by omega
  have hsub : (clauseVarSet c).filter (fun v => x v = (1 : ℚ) / 2) ⊆
      ((c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).map Lit.var).toFinset := by
    intro v hv
    simp only [Finset.mem_filter, clauseVarSet, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨⟨l, hl, rfl⟩, hx⟩ := hv
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hx⟩, rfl⟩
  calc 2 ≤ _ := hH
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).map Lit.var).length :=
        List.toFinset_card_le _
    _ = _ := List.length_map _

/-- A half-integral point with at most `W - 2` non-half coordinates satisfies the LP relaxation
of every CNF of minimum clause width `W`. -/
theorem minWidth_fracSol {n W : Nat} {cnf : CNF n} (hW : MinClauseWidth W cnf)
    {x : Fin n → ℚ} (hx : HalfIntegral x) (hfew : numNonHalves x + 2 ≤ W) :
    FracSol (cnfToPolySystem cnf) x := by
  refine ⟨halfIntegral_inUnitCube hx, ?_⟩
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  exact clause_holdsQ_of_two_halves c (halfIntegral_inUnitCube hx)
    (two_halves_of_few_nonHalves (hW c hc) hfew)

/-- **Prover strategy for wide CNFs.** On a CNF of minimum clause width `W`, the Prover wins `m`
Adversary moves from any half-integral point with at most `W - 2 - m` non-half coordinates. -/
theorem minWidth_proverWin {n W : Nat} {cnf : CNF n} (hW : MinClauseWidth W cnf) :
    ∀ (m : Nat) (x : Fin n → ℚ), HalfIntegral x → numNonHalves x + m + 2 ≤ W →
      ProverWin (cnfToPolySystem cnf) x m := by
  intro m
  induction m with
  | zero =>
      intro x hx hfew
      exact .base (minWidth_fracSol hW hx (by omega))
  | succ m ih =>
      intro x hx hfew
      refine .advMove hx (ih x hx (by omega)) (fun i hi => ?_) (fun i hi => ?_)
      · refine ih _ (halfIntegral_update_zero hx i) ?_
        rw [numNonHalves_update hi (by norm_num)]
        omega
      · refine ih _ (halfIntegral_update_one hx i) ?_
        rw [numNonHalves_update hi (by norm_num)]
        omega

/-- The all-`1/2` point is a Prover win of length `W - 2` on every CNF of minimum clause width
`W`. -/
theorem minWidth_halfPoint_proverWin {n W : Nat} {cnf : CNF n} (hW : MinClauseWidth W cnf)
    (hW2 : 2 ≤ W) : ProverWin (cnfToPolySystem cnf) (fun _ => (1 : ℚ) / 2) (W - 2) :=
  minWidth_proverWin hW (W - 2) _ halfIntegral_allHalf (by rw [numNonHalves_allHalf]; omega)

/-- **Minimum-width rank lower bound.** For an unsatisfiable CNF in which every clause mentions
at least `W ≥ 2` distinct variables, the all-`1/2` point survives `W - 2` Chvátal–Gomory rounds,
the rank is at least `W - 1`, and every Cutting Planes refutation has division depth at least
`W - 1`. -/
theorem minWidth_cgRank_lb {n W : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (hW2 : 2 ≤ W) (hW : MinClauseWidth W cnf) :
    CGPolytope (W - 2) (cnfToPolySystem cnf) (fun _ => (1 : ℚ) / 2) ∧
      W - 1 ≤ cnfCGRank cnf hunsat ∧
      ∀ π : CPProof cnf, W - 1 ≤ cpDivisionDepth π := by
  have hwin := minWidth_halfPoint_proverWin hW hW2
  have hpoly := proverWin_implies_cgPolytope hwin
  have hlt := lt_cnfCGRank_of_cgPolytope hunsat hpoly
  refine ⟨hpoly, by omega, fun π => ?_⟩
  have hle := cnfCGRank_le_cpDivisionDepth hunsat π
  omega

/-- A clause whose variable list has no repetitions mentions exactly as many distinct variables
as it has literals. -/
theorem clauseVarSet_card_of_nodup {n : Nat} {c : Clause n} (hnd : (c.map Lit.var).Nodup) :
    (clauseVarSet c).card = c.length := by
  rw [clauseVarSet, List.toFinset_card_of_nodup hnd, List.length_map]

/-! ## Section 3: Exact Rank of the Hypercube and Parity CNFs -/

/-- If a system is refuted after `k` rounds and has rank at least `k`, its exact rank is `k`. -/
theorem cgRank_eq_of_bounds {n k : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    (hup : HasCGRefutation k P) (hlow : CGRankAtLeast k P) : cgRank P h = k :=
  le_antisymm (cgRank_le_of_hasCGRefutation h hup) ((cgRankAtLeast_iff_le_cgRank h).mp hlow)

/-- **Exact rank of the complete hypercube CNF.** For `n ≥ 2`, `cnfCGRank (allCubeCNF n) = n - 1`. -/
theorem allCubeCNF_cnfCGRank_eq {n : Nat} (hn : 2 ≤ n) :
    cnfCGRank (allCubeCNF n) (allCubeCNF_unsat n) = n - 1 := by
  obtain ⟨hup, hlow, _⟩ := allCubeCNF_cgRank_exact hn
  exact cgRank_eq_of_bounds _ hup hlow

/-- **Exact rank of the parity CNF.** For `n ≥ 2`, `cnfCGRank (unsatParityCNF n) = n - 1`. -/
theorem unsatParityCNF_cnfCGRank_eq {n : Nat} (hn : 2 ≤ n) :
    cnfCGRank (unsatParityCNF n) (unsatParityCNF_unsat n) = n - 1 := by
  obtain ⟨hup, hlow, _⟩ := unsatParityCNF_cgRank_exact hn
  exact cgRank_eq_of_bounds _ hup hlow

/-! ## Section 4: Expander Tseitin Formulas -/

/-- **Reusable Tseitin Prover win.** On an `(r, 2 + p/q)`-edge-expander with `r ≥ 1`, the
all-`1/2` point is a Prover win of length `m` for every `m` with `q · m < p · r`
(BGHMP Theorem 4.7). -/
theorem tseitin_halfPoint_proverWin (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {r p q : Nat} (hr : 1 ≤ r) (hexp : EdgeExpander G r p q) {m : Nat} (hm : q * m < p * r) :
    ProverWin (cnfToPolySystem (tseitinCNF G charge)) (fun _ => (1 : ℚ) / 2) m := by
  have hinv0 : TseitinGameInv G charge r (fun _ => (1 : ℚ) / 2) [] [] :=
    { half := fun _ => Or.inr (Or.inl rfl)
      S_nd := List.nodup_nil
      Eadv_nd := List.nodup_nil
      S_lt := hr
      nonhalf_iff := fun _ => ⟨fun h => absurd rfl h, fun h => by
        rcases h with h1 | h2 | h3
        · cases h1
        · cases h2
        · cases h3⟩
      S_sat := fun _ h => nomatch h
      cut_bound := by simp [cutEdges, memBool]
      rem_exp := fun R hRnd _ hR1 hRle => by
        have hcut := hexp.2.2 R hRnd hR1 (by simpa using hRle)
        have hact : actCut G (fun _ => (1 : ℚ) / 2) R = cutEdges G R :=
          List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl)
        rw [hact]
        have hp := hexp.1
        have hq := hexp.2.1
        have hpr_pos : 0 < p * R.length := Nat.mul_pos hp hR1
        have hq_lt : q * (2 * R.length) < q * (cutEdges G R).length := by
          have heq1 : (2 * q + p) * R.length = q * (2 * R.length) + p * R.length := by
            rw [Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc]
          omega
        exact Nat.lt_of_mul_lt_mul_left hq_lt }
  exact tseitin_proverWin_of_expansion G charge hexp m (fun _ => (1 : ℚ) / 2) [] []
    hinv0 (by simpa using hm)

/-- **Expander Tseitin rank lower bound.** For an odd-charge Tseitin CNF on an
`(r, 2 + p/q)`-edge-expander with `r ≥ 1`, the exact Chvátal–Gomory rank exceeds every `m` with
`q · m < p · r`. -/
theorem tseitin_cnfCGRank_ge (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {r p q : Nat} (hr : 1 ≤ r)
    (hexp : EdgeExpander G r p q) {m : Nat} (hm : q * m < p * r) :
    m + 1 ≤ cnfCGRank (tseitinCNF G charge) (tseitinCNF_unsat G charge hodd) :=
  lt_cgRank_of_proverWin _ (tseitin_halfPoint_proverWin G charge hr hexp hm)

/-- The rank of any unsatisfiable Tseitin CNF is at most the number of edges (its variables). -/
theorem tseitin_cnfCGRank_le_numE (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    cnfCGRank (tseitinCNF G charge) (tseitinCNF_unsat G charge hodd) ≤ G.numE :=
  cnfCGRank_le_numVars _

/-- The all-`1/2` point is a Prover win of length `(n/2 - 2)(n/2) - 1` on the odd-charge Tseitin
CNF of the complete graph `K_n`, `n ≥ 6`. -/
theorem completeGraphTseitin_halfPoint_proverWin {n : Nat} (hn : 6 ≤ n) :
    ProverWin (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n)))
      (fun _ => (1 : ℚ) / 2) ((n / 2 - 2) * (n / 2) - 1) := by
  have hpos : 1 ≤ (n / 2 - 2) * (n / 2) := Nat.mul_pos (by omega) (by omega)
  exact tseitin_halfPoint_proverWin (completeGraph n) (completeOddCharge n) (by omega)
    (completeGraph_edgeExpander hn) (by omega)

/-- **Complete-graph Tseitin rank sandwich.** For `n ≥ 6`, the exact Chvátal–Gomory rank of the
odd-charge Tseitin CNF of `K_n` lies between `(n/2 - 2)(n/2)` and the number of edges. -/
theorem completeGraphTseitin_cnfCGRank_sandwich {n : Nat} (hn : 6 ≤ n) :
    (n / 2 - 2) * (n / 2) ≤
        cnfCGRank (tseitinCNF (completeGraph n) (completeOddCharge n))
          (tseitinCNF_unsat _ _ (completeOddCharge_total (by omega))) ∧
      cnfCGRank (tseitinCNF (completeGraph n) (completeOddCharge n))
          (tseitinCNF_unsat _ _ (completeOddCharge_total (by omega))) ≤
        (completeGraph n).numE := by
  have hpos : 1 ≤ (n / 2 - 2) * (n / 2) := Nat.mul_pos (by omega) (by omega)
  have hlt := lt_cgRank_of_proverWin
    (emptyIntHull_of_unsat (tseitinCNF_unsat _ _ (completeOddCharge_total (by omega))))
    (completeGraphTseitin_halfPoint_proverWin hn)
  refine ⟨?_, cnfCGRank_le_numVars _⟩
  change (n / 2 - 2) * (n / 2) ≤ cgRank _ _
  omega

end PNP.BGHMPTseitinAndKCnfRankLB
