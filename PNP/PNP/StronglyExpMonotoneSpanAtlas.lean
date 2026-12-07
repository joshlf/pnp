/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PitassiRobereStronglyExpMonoLB
import PNP.MonotoneVsNonMonotoneGapAtlas
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.BGIPDistinctPrimesLinearGapAndSizeLB

/-!
# Atlas: Nullstellensatz Lifting and Strongly Exponential Monotone Span Program Bounds

This atlas collects the mechanization of Pitassi and Robere, *Strongly exponential lower bounds
for monotone computation* (STOC 2017), and of Robere, Pitassi, Rossman, and Cook, *Exponential
lower bounds for monotone span programs* (FOCS 2016). It spans four modules:
`PNP.MonotoneSpanProgramAndKWCore`, `PNP.PitassiRobereNSLiftingCore`,
`PNP.PitassiRobereStronglyExpMonoLB`, and this one. It also connects them to the existing
Karchmer–Wigderson, `P/poly`, and Tseitin developments.

1. **Karchmer–Wigderson depth (Section 1).** A `KW` protocol of depth `t` for `f` forces
   `rank A ≤ 2 ^ t * ρ` under the rank measure hypotheses (`rank_le_two_pow_kw_depth_mul`). For
   lifted functions with an algebraic gap witness this becomes
   `q ^ D ≤ 2 ^ t * (B * (M * (q + 1) ^ d))` (`gap_lifting_kw_depth`). The bridge is
   `kw_monotone_depth_iff` from `PNP.MonotoneKWAndRazborovBarrier`.
2. **`P/poly` (Section 2).** After column reduction, the Gaussian elimination compiler
   `mspToGeneralCircuit` of `PNP.TardosNonMonotonePolyCircuitAndGap` turns every span program over
   `𝔽₂` with `r` rows into a general circuit with `O(r ^ 3)` gates (`f2_msp_general_circuit`).
3. **Explicit expanders (Section 3).** On the explicit degree-`22` expanders
   `explicitTseitinGraph n` used for Grigoriev's bound in `PNP.GrigorievTseitinAlgebraicAtlas`,
   lifted Tseitin with the three-symbol index gadget has a span program over `𝔽₂` with at most
   `numV * 23 * 3 ^ 23` rows. Its function is in `P/poly`. Over every field with `2 ≠ 0`, Tseitin
   needs Nullstellensatz degree greater than `n / 200`. Every algebraic gap witness over a field
   `F` makes every program over `F` for the same function have size at least
   `2 ^ (D - 2 * d) / (2 ^ 22 * M)` (`explicit_expander_lifted_tseitin`).
4. **The atlas (Section 4).** `pitassi_robere_atlas` packages the main theorems of all four
   modules.

## Exponents

With the index gadget `Ind_{q+1}`, a gap witness of degree `D` gives span program size at least
`q ^ D / (B * M * (q + 1) ^ d)` on `n = ∑_c (q + 1) ^ |scope c|` input variables. With `q = 2`,
constant width `w`, and `|C|` constraints, this is `2 ^ (D - 2 * d) / (B * M)` on at most
`|C| * 3 ^ w` variables. A gap of degree linear in `|C|` therefore gives the strongly exponential
bound `2 ^ Ω(n)`. Separately, a counting argument shows that over every finite field most monotone
functions on `n` inputs need `2 ^ Ω(n)` rows (`exists_monotone_msp_size_gt_of_le`).

## Scope

The step of Pitassi and Robere that converts a Nullstellensatz degree lower bound into an
algebraic gap witness is not mechanized. Nor is any bridge between the multilinear
`NSRefutation` used here and the polynomial encodings of `PNP.GrigorievLinearNSAndPCLowerBound`.
Consequently the explicit lower bounds above are conditional on a gap witness, or on the
hypothesis `NSGapStep`. The atlas does not claim an unconditional exponential lower bound for an
explicit monotone function, nor an unconditional separation of span programs over `𝔽₂` and over
`𝔽₃`. The unconditional results are the rank measure, the formula simulation, the lifting
reduction, the degree-to-rank lifting of the index gadget, the gap lifting theorem relative to a
given witness, the Nullstellensatz upper bound and the `𝔽₂` Tseitin results, the `P/poly` bridge,
and the counting lower bound.

## References

- Toniann Pitassi and Robert Robere, *Strongly exponential lower bounds for monotone computation*,
  STOC 2017, 1246–1255, `doi:10.1145/3055399.3055478`.
- Robert Robere, Toniann Pitassi, Benjamin Rossman, and Stephen A. Cook, *Exponential lower bounds
  for monotone span programs*, FOCS 2016, 406–415, `doi:10.1109/focs.2016.51`.
- Mauricio Karchmer and Avi Wigderson, *On span programs*, Proceedings of the 8th Annual Structure
  in Complexity Theory Conference (1993), 102–111, `doi:10.1109/SCT.1993.336536`.
-/

namespace PNP.StronglyExpMonotoneSpanAtlas

open PNP.FiniteSearch
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspEvalBool
  mspEvalBool_eq_true_iff)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula KWProtocol kw_monotone_depth_iff)
open PNP.BoundedDepthFregeAndInterpolation (InterpCircuit)
open PNP.TardosNonMonotonePolyCircuitAndGap (mspToGeneralCircuit mspToGeneralCircuit_spec)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge xorList)
open PNP.MonotoneSpanProgramAndKWCore
open PNP.PitassiRobereNSLiftingCore
open PNP.PitassiRobereStronglyExpMonoLB

/-! ## Section 1: Karchmer–Wigderson protocols -/

section KWBridge

variable {F : Type} [Field F] {n : Nat}

/-- **Rank measure for Karchmer–Wigderson protocols.** If a protocol of depth `t` solves the
monotone `KW` game of `f`, then every matrix `A` satisfying the rank measure hypotheses has
`rank A ≤ 2 ^ t * ρ`. The protocol is converted to a monotone formula of depth at most `t`
(`kw_monotone_depth_iff`), which is simulated by a monotone span program. -/
theorem rank_le_two_pow_kw_depth_mul {X Y : Type} [Fintype X] [Fintype Y] (hn : 0 < n)
    {f : Assignment n → Bool} (π : KWProtocol n) (hπ : π.SolvesMonoKW f)
    (xs : X → Assignment n) (ys : Y → Assignment n) (hxs : ∀ x, f (xs x) = true)
    (hys : ∀ y, f (ys y) = false) (A : Matrix X Y F) {ρ : Nat}
    (hρ : ∀ i, (kwRestrict xs ys A i).rank ≤ ρ) : A.rank ≤ 2 ^ π.depth * ρ := by
  obtain ⟨φ, hdepth, hφ⟩ := (kw_monotone_depth_iff hn f π.depth).mp ⟨π, le_rfl, hπ⟩
  exact (rank_le_two_pow_depth_mul φ hφ xs ys hxs hys A hρ).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdepth))

/-- **Gap lifting for Karchmer–Wigderson depth.** If `Φ` is unsatisfiable with an algebraic gap
witness `(D, d, M)` and at most `B` bad scope assignments per constraint, then every protocol
solving the monotone `KW` game of the lifted function `f_{Φ, Fin (q + 1)}` has depth `t` with
`q ^ D ≤ 2 ^ t * (B * (M * (q + 1) ^ d))`. -/
theorem gap_lifting_kw_depth {N : Nat} {C : Type} [Fintype C] {Φ : LocalCSP N C}
    (hU : Φ.Unsat) {D d M : Nat} (W : AlgebraicGapWitness F Φ D d M) {B : Nat}
    (hB : ∀ c, (badPatterns Φ c).card ≤ B) (q : Nat) (hn : 0 < liftNumVars Φ (Fin (q + 1)))
    (π : KWProtocol (liftNumVars Φ (Fin (q + 1)))) (hπ : π.SolvesMonoKW (liftedFn Φ (Fin (q + 1)))) :
    q ^ D ≤ 2 ^ π.depth * (B * (M * (q + 1) ^ d)) := by
  obtain ⟨φ, hdepth, hφ⟩ := (kw_monotone_depth_iff hn _ π.depth).mp ⟨π, le_rfl, hπ⟩
  exact (gap_lifting_depth hU W hB q φ hφ).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdepth))

end KWBridge

/-! ## Section 2: Span programs over `𝔽₂` are small general circuits -/

section PPoly

variable {n : Nat}

/-- **Span programs over `𝔽₂` lie in `P/poly`.** Every monotone span program over `𝔽₂` with `r`
rows computes the same function as a well-formed general circuit with at most
`(r + 2) * (9 * (r + 1) ^ 2 + 6 * (r + 1)) + r + 2` gates. First reduce to at most `r + 1`
columns (`exists_msp_cols_le`), then apply the Gaussian elimination compiler
`mspToGeneralCircuit`. -/
theorem f2_msp_general_circuit (P : MonotoneSpanProgram (ZMod 2) n) :
    ∃ Cg : InterpCircuit n, Cg.WellFormed ∧
      Cg.size ≤ (P.rows + 2) * (9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1)) + P.rows + 2 ∧
      ∀ u, Cg.eval u = mspEvalBool P u := by
  obtain ⟨Q, hQr, hQc, hQ⟩ := exists_msp_cols_le P
  obtain ⟨hwf, hsize, heval⟩ := mspToGeneralCircuit_spec Q
  refine ⟨mspToGeneralCircuit Q, hwf, hsize.trans ?_, fun u => ?_⟩
  · rw [hQr] at *
    have h1 : 9 * Q.cols ^ 2 + 6 * Q.cols ≤ 9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQc 2))
        (Nat.mul_le_mul_left _ hQc)
    have h2 : (P.rows + 1) * (9 * Q.cols ^ 2 + 6 * Q.cols) ≤
        (P.rows + 2) * (9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1)) :=
      Nat.mul_le_mul (by omega) h1
    omega
  · rw [heval u]
    have := hQ u
    cases hP : mspEvalBool P u with
    | true =>
        exact (mspEvalBool_eq_true_iff Q u).mpr (this.mpr ((mspEvalBool_eq_true_iff P u).mp hP))
    | false =>
        cases hQb : mspEvalBool Q u with
        | false => rfl
        | true =>
            have := this.mp ((mspEvalBool_eq_true_iff Q u).mp hQb)
            rw [(mspEvalBool_eq_true_iff P u).mpr this] at hP
            exact absurd hP Bool.noConfusion

end PPoly

/-! ## Section 3: Lifted Tseitin on explicit expanders -/

section Expander

open PNP.GrigorievLinearNSAndPCLowerBound (explicitTseitinGraph grigoriev_explicit_tseitin_degree_lb_linear)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (explicitTseitinGraph_deg_and_edges)

/-- Summing the charge indicators in `𝔽₂` computes the `xor` of the charges. -/
theorem sum_ite_eq_xorList {α : Type} (χ : α → Bool) (l : List α) :
    (l.map fun v => if χ v then (1 : ZMod 2) else 0).sum = if xorList χ l then 1 else 0 := by
  induction l with
  | nil => simp [xorList]
  | cons x xs ih =>
      have hab : ∀ a b : Bool, ((if a then (1 : ZMod 2) else 0) + if b then 1 else 0) =
          if (a ^^ b) then 1 else 0 := by decide
      simp only [List.map_cons, List.sum_cons, ih, xorList]
      exact hab _ _

/-- Odd total charge in the sense of `totalCharge` is odd total charge in `𝔽₂`. -/
theorem zmod2_charge_of_totalCharge (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (h : totalCharge G χ = true) : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1 := by
  have key := sum_ite_eq_xorList χ (List.finRange G.numV)
  rw [show totalCharge G χ = xorList χ (List.finRange G.numV) from rfl] at h
  simp only [h, ↓reduceIte] at key
  rw [Fin.sum_univ_def]
  exact key

/-- The incident-edge set has at most as many elements as the incident-edge list. -/
theorem card_incident_le (G : TseitinGraph) (v : Fin G.numV) :
    (incident G v).card ≤ (incEdges G v).length := by
  classical
  calc (incident G v).card ≤ (incEdges G v).toFinset.card := by
        refine Finset.card_le_card fun e he => ?_
        simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp [incEdges, he]
    _ ≤ (incEdges G v).length := List.toFinset_card_le _

/-- **Lifted Tseitin on the explicit expanders.** For `n ≥ 4200` and every odd charge on
`explicitTseitinGraph n`, the following hold.

1. The lifted Tseitin search problem with the three-symbol index gadget has a monotone span
   program over `𝔽₂` with at most `numV * (23 * 3 ^ 23)` rows. This is linear in the number of
   vertices.
2. The monotone function computed by that program has a general circuit of polynomial size.
3. Over every field with `2 ≠ 0`, Grigoriev's theorem gives every Nullstellensatz refutation of the
   `{0,1}` Tseitin polynomial system degree greater than `n / 200`. This uses the polynomial
   encoding of `PNP.GrigorievLinearNSAndPCLowerBound`.
4. For every field `F` and every algebraic gap witness over `F`, any program over `F` computing the
   function of item 1 has size at least `2 ^ (D - 2 * d) / (2 ^ 22 * M)`.

Turning item 3 into a gap witness for item 4 is the step that is not mechanized. -/
theorem explicit_expander_lifted_tseitin (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    ∃ P₂ : MonotoneSpanProgram (ZMod 2) (liftNumVars (tseitinCSP (explicitTseitinGraph n) χ) (Fin 3)),
      MSPSeparatesLift (tseitinCSP (explicitTseitinGraph n) χ) (indexGadget 2) P₂ ∧
      P₂.size ≤ (explicitTseitinGraph n).numV * (23 * 3 ^ 23) ∧
      (∃ Cg : InterpCircuit (liftNumVars (tseitinCSP (explicitTseitinGraph n) χ) (Fin 3)),
        Cg.WellFormed ∧
        Cg.size ≤ (P₂.rows + 2) * (9 * (P₂.rows + 1) ^ 2 + 6 * (P₂.rows + 1)) + P₂.rows + 2 ∧
        ∀ u, Cg.eval u = mspEvalBool P₂ u) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        ∀ π : PNP.AlgebraicProofCore.AlgNSRefutation F
          (PNP.GrigorievTseitinFourierCosetCore.tseitinPolySys F (explicitTseitinGraph n) χ),
          n / 200 < π.deg) ∧
      (∀ (F : Type) [Field F] (D d M : Nat)
        (_ : AlgebraicGapWitness F (tseitinCSP (explicitTseitinGraph n) χ) D d M)
        (Q : MonotoneSpanProgram F (liftNumVars (tseitinCSP (explicitTseitinGraph n) χ) (Fin 3))),
        (∀ u, mspAccepts Q u ↔ mspAccepts P₂ u) → 2 ^ (D - 2 * d) ≤ Q.size * (2 ^ 22 * M)) := by
  have hχ := zmod2_charge_of_totalCharge _ χ hodd
  have hΔ : ∀ v, (incident (explicitTseitinGraph n) v).card ≤ 22 := fun v =>
    (card_incident_le _ v).trans ((explicitTseitinGraph_deg_and_edges n (by omega)).1 v)
  obtain ⟨P₂, hsep, hsize⟩ := tseitin_f2_upper_bound _ χ hχ hΔ (indexGadget 2) (by simp)
  obtain ⟨Cg, hCg⟩ := f2_msp_general_circuit P₂
  refine ⟨P₂, hsep, by simpa using hsize, ⟨Cg, hCg⟩, fun F _ h2 π => ?_, ?_⟩
  · exact (grigoriev_explicit_tseitin_degree_lb_linear h2 n hn χ hodd).2.1 π
  · intro F _ D d M W Q hQ
    have hQsep : MSPSeparatesLift (tseitinCSP (explicitTseitinGraph n) χ) (indexGadget 2) Q :=
      ⟨fun x => (hQ _).mpr (hsep.1 x), fun y h => hsep.2 y ((hQ _).mp h)⟩
    exact gap_lifting_ind3 W (tseitin_badPatterns_card_le _ χ hΔ) hQsep

end Expander

/-! ## Section 4: The atlas -/

/-- The **Pitassi–Robere atlas**: the mechanized results of the four modules, as one proposition.
Each field is the statement of the named theorem. -/
structure PitassiRobereAtlas : Prop where
  -- Razborov's rank measure for monotone span programs over every field.
  rank_measure : type_of% @rank_le_size_mul_of_computes
  -- Monotone formulas are simulated by monotone span programs over every field.
  formula_simulation : type_of% @formula_to_msp
  -- The rank measure bounds monotone formula depth.
  formula_depth : type_of% @rank_le_two_pow_depth_mul
  -- The rank measure bounds Karchmer–Wigderson protocol depth.
  kw_depth : type_of% @rank_le_two_pow_kw_depth_mul
  -- Karchmer–Wigderson answers solve the lifted search problem.
  kw_lifted_search : type_of% @kw_answer_solves_lifted_search
  -- The lifting reduction from pattern matrices to restriction ranks.
  lifting_reduction : type_of% @rank_pattern_le_size_mul_of_separates
  -- The index gadget lifts degree to rank over every field.
  index_degree_to_rank : type_of% @rank_pattern_index_ge
  -- The algebraic-gap lifting theorem.
  gap_lifting : type_of% @gap_lifting_of_separates
  -- Algebraic gaps have degree at most Nullstellensatz degree plus width terms.
  gap_degree_le_ns : type_of% @gap_degree_le_of_nsRefutation
  -- Nullstellensatz certificates give small separating span programs.
  ns_upper_bound : type_of% @ns_upper_bound
  -- Lifted Tseitin has small span programs over `𝔽₂`.
  tseitin_f2_upper : type_of% @tseitin_f2_upper_bound
  -- Strongly exponential lower bounds from linear algebraic gaps.
  strongly_exponential : type_of% @strongly_exponential_of_gap
  -- The characteristic contrast for lifted Tseitin, relative to a gap witness.
  characteristic_contrast : type_of% @tseitin_characteristic_contrast
  -- Nullstellensatz lower bounds lift, given the Nullstellensatz-to-gap step.
  ns_lifting_conditional : type_of% @msp_lb_of_ns_degree
  -- The counting lower bound over every finite field.
  counting : type_of% @exists_monotone_msp_size_gt_of_le
  -- Span programs over `𝔽₂` are small general circuits.
  f2_ppoly : type_of% @f2_msp_general_circuit
  -- Lifted Tseitin on the explicit expanders.
  explicit_expander : type_of% @explicit_expander_lifted_tseitin

/-- The Pitassi–Robere atlas holds. -/
theorem pitassi_robere_atlas : PitassiRobereAtlas where
  rank_measure := @rank_le_size_mul_of_computes
  formula_simulation := @formula_to_msp
  formula_depth := @rank_le_two_pow_depth_mul
  kw_depth := @rank_le_two_pow_kw_depth_mul
  kw_lifted_search := @kw_answer_solves_lifted_search
  lifting_reduction := @rank_pattern_le_size_mul_of_separates
  index_degree_to_rank := @rank_pattern_index_ge
  gap_lifting := @gap_lifting_of_separates
  gap_degree_le_ns := @gap_degree_le_of_nsRefutation
  ns_upper_bound := @ns_upper_bound
  tseitin_f2_upper := @tseitin_f2_upper_bound
  strongly_exponential := @strongly_exponential_of_gap
  characteristic_contrast := @tseitin_characteristic_contrast
  ns_lifting_conditional := @msp_lb_of_ns_degree
  counting := @exists_monotone_msp_size_gt_of_le
  f2_ppoly := @f2_msp_general_circuit
  explicit_expander := @explicit_expander_lifted_tseitin

end PNP.StronglyExpMonotoneSpanAtlas
