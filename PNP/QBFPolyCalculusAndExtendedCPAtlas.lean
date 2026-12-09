/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHKS24QBFPolyCalculusPDL
import PNP.QBFPolynomialCalculusDegreeCore
import PNP.QBFPolynomialCalculusDegreeLB
import PNP.BCMS16QBFExtendedCPForallRed
import PNP.BCMS16QBFCPMonotoneInterpolation
import PNP.BCMS16QBFCPHierarchySeparations
import PNP.CuttingPlanesRobustnessAndThresholdAtlas
import PNP.HigherQBFProofComplexityAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Quantified Algebraic & Cutting-Planes Proof Complexity Atlas (`BHKS '24` & `BCMS '16`)

This zero-Mathlib synthesis module completes the quantified algebraic and Cutting-Planes QBF proof
complexity suite, uniting Beyersdorff, Hoffmann, Kasche, and Spachmann (*MFCS 2024*, LIPIcs 306,
pp. 27:1–27:18, https://doi.org/10.4230/LIPIcs.MFCS.2024.27 ) with Beyersdorff, Chew, Mahajan, and
Shukla (*FSTTCS 2016*, LIPIcs 65, pp. 40:1–40:15, https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 ):

1. **Incomparability Between `CP+∀red` / `semCP+∀red` and `∀Exp+Res` (Section 1):**
   - **BCMS Theorem 18 & Corollary 21(2) (`forallExpRes_cannot_p_simulate_qcp_and_semQCP`,
     `forallExpRes_qNandCircuit_linear_refutation`,
     `bcms16_thm18_cor21_forallExpRes_incomparability`):** unconditional `O(n ^ 2)` `CP+∀red` vs.
     `≥ 2 ^ n` `∀Exp+Res` separation on `jmsPCNF n`, paired with an explicit `O(n + |C|)`
     `∀Exp+Res` refutation of `qNandCircuitPCNF C` proving conditional non-simulation in the
     reverse direction for any polynomial-size circuit family computing `L ∉ InTC0`.

2. **Master `Q-PC(F) ↔ PDL` + `CP+∀red` / `semCP+∀red` & Four-Barrier Atlas (Section 2):**
   - Unifies `BHKS '24` (`Q-PC(F) ↔ PDL`, `exp(Ω(k^2 / (d^3 n)))` size-degree tradeoff, `Q-maj` /
     `Q-par` / `Q-mod` / `sqm` / `balance`, Smolensky field-characteristic incomparability
     `Q-PC(F) ⋈_p Q-PC(G)`, and `tree-Q-C-Frege ↔ C-UDL`), `BCMS '16` (`CP+∀red` and `semCP+∀red`),
     the algebraic-vs-semi-algebraic QBF contrast, the four Peano-free classical barriers, and a
     single strictly isolated Peano-conditional grand capstone.

## References

- Olaf Beyersdorff, Tim Hoffmann, Jonathan Kasche, and Lutz Spachmann (2024), *Quantified
  Polynomial Calculus: Lifting Size-Degree Tradeoffs to QBF*, Proc. 49th MFCS, LIPIcs 306,
  pp. 27:1–27:18, https://doi.org/10.4230/LIPIcs.MFCS.2024.27 .
- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla (2016), *Understanding Cutting
  Planes for QBFs*, Proc. 36th FSTTCS, LIPIcs 65, pp. 40:1–40:15,
  https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 .
- Olaf Beyersdorff, Ilario Bonacina, Leroy Chew, and Ján Pich (2020), *Frege Systems for
  Quantified Boolean Logic*, Journal of the ACM 67(2):9:1–9:36, https://doi.org/10.1145/3381881 .
-/

set_option autoImplicit false

namespace PNP.QBFPolyCalculusAndExtendedCPAtlas

open PNP.OracleCircuit (Word)
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.BCMS16QBFExtendedCPForallRed
open PNP.BCMS16QBFCPMonotoneInterpolation
open PNP.BCMS16QBFCPHierarchySeparations
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth
  tc0Depths InTC0)
open PNP.DAGResolutionWidthSize (DAGResStep DAGResProof dagStepsValid)
open PNP.ConstructiveKarpLipton (wordsOfLen wordAssignment mem_wordsOfLen_iff)
open PNP.QBFPolynomialCalculusDegreeCore (NandCircuit nandCircuit_allWires_spec)

/-! ## Section 1: BCMS Theorem 18 & Corollary 21(2) (`CP+∀red` / `semCP+∀red` vs. `∀Exp+Res`) -/

private theorem jmsPCNF_qprefix_length (n : Nat) : (jmsPCNF n).qprefix.length = 3 * n := by
  dsimp only [jmsPCNF, jmsPrefix]
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; omega

/-- **BCMS Theorem 18 (Unconditional Half, `forallExpRes_cannot_p_simulate_qcp_and_semQCP`):**
`∀Exp+Res` cannot polynomially simulate `CP+∀red` or `semCP+∀red`: on `jmsPCNF n`, both
`CP+∀red` and `semCP+∀red` admit quadratic `≤ (9 * n + 2) * (7 * n + 1)`-line refutations (via
`Q-Res ≤_p CP+∀red`), whereas every `∀Exp+Res` refutation requires at least `2 ^ n` steps. -/
theorem forallExpRes_cannot_p_simulate_qcp_and_semQCP (n : Nat) :
    (∃ π : QCPProof (pcnfToQCP (jmsPCNF n)), π.size ≤ (9 * n + 2) * (7 * n + 1)) ∧
    (∃ π : SemQCPProof (pcnfToQCP (jmsPCNF n)), π.size ≤ (9 * n + 2) * (7 * n + 1)) ∧
    (∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size) := by
  obtain ⟨πq, hqsz⟩ := qres_jms_poly_refutation n
  obtain ⟨πcp, hcpsz⟩ := qcp_p_simulates_qRes πq
  have hlen := jmsPCNF_qprefix_length n
  have hbd : πcp.size ≤ (9 * n + 2) * (7 * n + 1) := by
    have hmul : (3 * (jmsPCNF n).qprefix.length + 2) * πq.size ≤ (9 * n + 2) * (7 * n + 1) := by
      have h3 : 3 * (3 * n) + 2 = 9 * n + 2 := by omega
      rw [hlen, h3]; exact Nat.mul_le_mul_left _ hqsz
    exact Nat.le_trans hcpsz hmul
  refine ⟨⟨πcp, hbd⟩, ⟨qcp_to_semQCP πcp, by rw [qcp_to_semQCP_size]; exact hbd⟩,
    forallExpRes_jms_exp_lower_bound n⟩

/-! ### Truncating `TC⁰` Input Width Without Increasing Size, Depth, or Weights -/

private def truncTC0GateOp (n : Nat) : TC0GateOp → TC0GateOp
  | .input idx => if idx < n then .input idx else .const false
  | g => g

/-- Truncate a `TC0Circuit` to `varCount = n` by replacing `.input idx` for `idx ≥ n` with
`.const false`, preserving gate count, threshold depth, maximum absolute weight, and evaluation
on all words of length `n`. -/
def truncateTC0Inputs (n : Nat) (C : TC0Circuit) : TC0Circuit where
  varCount := n
  gates := C.gates.map (truncTC0GateOp n)
  output := C.output

private theorem truncateTC0Inputs_spec (n : Nat) (C : TC0Circuit) (hwf : C.WellFormed) :
    (truncateTC0Inputs n C).WellFormed ∧
    (truncateTC0Inputs n C).varCount = n ∧
    (truncateTC0Inputs n C).depth = C.depth ∧
    (truncateTC0Inputs n C).gates.length = C.gates.length ∧
    (truncateTC0Inputs n C).maxAbsWeight = C.maxAbsWeight ∧
    (∀ w ∈ wordsOfLen n, (truncateTC0Inputs n C).eval w = C.eval w) := by
  have hlen : (truncateTC0Inputs n C).gates.length = C.gates.length := List.length_map _
  have hwf' : (truncateTC0Inputs n C).WellFormed := by
    refine ⟨by rw [hlen]; exact hwf.1, fun i => ?_⟩
    have hi : i.val < C.gates.length := by rw [← hlen]; exact i.isLt
    have hgi := hwf.2 ⟨i.val, hi⟩
    simp only [truncateTC0Inputs, List.getElem_map]
    cases hg : C.gates[i.val]'hi with
    | const b => rfl
    | input idx =>
        dsimp only [truncTC0GateOp]
        by_cases hlt : idx < n
        · simp [hlt, TC0GateOp.valid]
        · simp [hlt, TC0GateOp.valid]
    | neg s => rw [hg] at hgi; exact hgi
    | maj srcs => rw [hg] at hgi; exact hgi
    | ltf srcs ws thr => rw [hg] at hgi; exact hgi
  have hdep_aux : ∀ (gs : List TC0GateOp) (ds : List Nat),
      (gs.map (truncTC0GateOp n)).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
        gs.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
        intro ds
        simp only [List.map_cons, List.foldl_cons]
        have heq : tc0GateDepth ds (truncTC0GateOp n g) = tc0GateDepth ds g := by
          cases g with
          | input idx => dsimp only [truncTC0GateOp]; split_ifs <;> rfl
          | const _ | neg _ | maj _ | ltf _ _ _ => rfl
        rw [heq]; exact ih _
  have hdep : (truncateTC0Inputs n C).depth = C.depth := by
    dsimp only [TC0Circuit.depth, tc0Depths, truncateTC0Inputs]
    rw [hdep_aux]
  have hwt_aux : ∀ (gs : List TC0GateOp) (acc : Nat),
      (gs.map (truncTC0GateOp n)).foldl
        (fun a g => match g with
          | .ltf _ ws _ => max a (ws.foldl (fun m (w : Int) => max m w.natAbs) 0) | _ => a)
        acc =
      gs.foldl
        (fun a g => match g with
          | .ltf _ ws _ => max a (ws.foldl (fun m (w : Int) => max m w.natAbs) 0) | _ => a)
        acc := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        have heq : (match truncTC0GateOp n g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m (w : Int) => max m w.natAbs) 0) | _ => acc) =
          (match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m (w : Int) => max m w.natAbs) 0) | _ => acc) := by
          cases g with
          | input idx => dsimp only [truncTC0GateOp]; split_ifs <;> rfl
          | const _ | neg _ | maj _ | ltf _ _ _ => rfl
        rw [heq]; exact ih _
  have hwt : (truncateTC0Inputs n C).maxAbsWeight = C.maxAbsWeight := by
    dsimp only [TC0Circuit.maxAbsWeight, truncateTC0Inputs]
    exact hwt_aux C.gates 0
  have hev : ∀ w ∈ wordsOfLen n, (truncateTC0Inputs n C).eval w = C.eval w := by
    intro w hw
    have hwlen : w.length = n := (mem_wordsOfLen_iff n w).mp hw
    have hev_aux : ∀ (gs : List TC0GateOp) (prev : List Bool),
        tc0EvalGates w (gs.map (truncTC0GateOp n)) prev = tc0EvalGates w gs prev := by
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons g rest ih =>
          intro prev
          simp only [List.map_cons, tc0EvalGates, List.foldl_cons] at ih ⊢
          have heq : (truncTC0GateOp n g).eval w prev = g.eval w prev := by
            cases g with
            | input idx =>
                dsimp only [truncTC0GateOp]
                by_cases hlt : idx < n
                · simp [hlt]
                · simp only [hlt, ↓reduceIte, TC0GateOp.eval, OracleCircuit.lookup]
                  have hge : w.length ≤ idx := by omega
                  rw [List.getElem?_eq_none hge]; rfl
            | const _ | neg _ | maj _ | ltf _ _ _ => rfl
          rw [heq]; exact ih _
    dsimp only [TC0Circuit.eval, truncateTC0Inputs]
    rw [hev_aux]
  exact ⟨hwf', rfl, hdep, hlen, hwt, hev⟩

/-! ### Conditional Separation (`∀Exp+Res` vs. `semCP+∀red` / `CP+∀red`, BCMS Thm 18 & Cor 21(2)) -/

/-- `∃ x_0 … x_{n-1} ∀ z ∃ y_0 … y_{W-1}` prefix for the circuit-evaluation QBF `qNandCircuitPCNF`. -/
def qNandCircuitPrefix (n W : Nat) : Prefix :=
  ((List.range n).map fun i => (.exist, i)) ++
  [(.univ, n)] ++
  ((List.range W).map fun w => (.exist, n + 1 + w))

/-- Matrix of the Tseitin-encoded circuit-evaluation QBF `qNandCircuitPCNF C` (`y_i ↔ x_i` for
inputs, NAND gate Tseitin clauses, and `y_{out} ↔ ¬z` output falsification clauses). -/
def qNandCircuitMatrix {n : Nat} (C : NandCircuit n) : List QClause :=
  let copyClauses : List QClause :=
    (List.range n).flatMap fun i =>
      [ [⟨n + 1 + i, false⟩, ⟨i, true⟩],
        [⟨n + 1 + i, true⟩, ⟨i, false⟩] ]
  let gateClauses : List QClause :=
    (List.finRange C.gates.length).flatMap fun k =>
      let g := C.gates[k.val]'k.isLt
      let w := n + k.val
      [ [⟨n + 1 + w, false⟩, ⟨n + 1 + g.1, false⟩, ⟨n + 1 + g.2, false⟩],
        [⟨n + 1 + w, true⟩, ⟨n + 1 + g.1, true⟩],
        [⟨n + 1 + w, true⟩, ⟨n + 1 + g.2, true⟩] ]
  let outClauses : List QClause :=
    [ [⟨n + 1 + C.outWire, true⟩, ⟨n, true⟩],
      [⟨n + 1 + C.outWire, false⟩, ⟨n, false⟩] ]
  copyClauses ++ gateClauses ++ outClauses

private theorem qNandCircuitPrefix_length (n W : Nat) :
    (qNandCircuitPrefix n W).length = n + 1 + W := by
  simp [qNandCircuitPrefix]; omega

private theorem qNandCircuitPrefix_vars (n W : Nat) :
    prefixVars (qNandCircuitPrefix n W) = List.range (n + 1 + W) := by
  dsimp only [prefixVars, qNandCircuitPrefix]
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.map_id']
  rw [List.range_add, List.range_succ]

private theorem qNandCircuitPrefix_nodup (n W : Nat) :
    (prefixVars (qNandCircuitPrefix n W)).Nodup := by
  rw [qNandCircuitPrefix_vars]; exact List.nodup_range

/-- Closed `Σ_3` QBF encoding of a Boolean NAND circuit `C : NandCircuit n` whose unique winning
universal response at `z` is `C.eval x` (BCMS Theorem 18 & Corollary 21(2)). -/
def qNandCircuitPCNF {n : Nat} (C : NandCircuit n) (hout : C.outWire < n + C.gates.length) :
    PCNF where
  qprefix := qNandCircuitPrefix n (n + C.gates.length)
  matrix := qNandCircuitMatrix C
  wf_prefix := qNandCircuitPrefix_nodup n (n + C.gates.length)
  wf_matrix := by
    intro c hc l hl
    change l.var ∈ prefixVars (qNandCircuitPrefix n (n + C.gates.length))
    rw [qNandCircuitPrefix_vars, List.mem_range]
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨i, hi, hcl⟩
        rw [List.mem_range] at hi
        rcases List.mem_cons.mp hcl with rfl | hcl2
        · rcases List.mem_cons.mp hl with rfl | hl2
          · dsimp only; omega
          · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega
        · obtain rfl := List.mem_singleton.mp hcl2
          rcases List.mem_cons.mp hl with rfl | hl2
          · dsimp only; omega
          · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega
      · rcases List.mem_flatMap.mp h2 with ⟨k, _, hcl⟩
        have hwf_k := C.wf k.val k.isLt
        rcases List.mem_cons.mp hcl with rfl | hcl2
        · rcases List.mem_cons.mp hl with rfl | hl2
          · dsimp only; omega
          · rcases List.mem_cons.mp hl2 with rfl | hl3
            · dsimp only; omega
            · obtain rfl := List.mem_singleton.mp hl3; dsimp only; omega
        · rcases List.mem_cons.mp hcl2 with rfl | hcl3
          · rcases List.mem_cons.mp hl with rfl | hl2
            · dsimp only; omega
            · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega
          · obtain rfl := List.mem_singleton.mp hcl3
            rcases List.mem_cons.mp hl with rfl | hl2
            · dsimp only; omega
            · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega
    · rcases List.mem_cons.mp h3 with rfl | h3'
      · rcases List.mem_cons.mp hl with rfl | hl2
        · dsimp only; omega
        · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega
      · obtain rfl := List.mem_singleton.mp h3'
        rcases List.mem_cons.mp hl with rfl | hl2
        · dsimp only; omega
        · obtain rfl := List.mem_singleton.mp hl2; dsimp only; omega

private theorem qNandCircuitPCNF_qprefix_length {n : Nat} (C : NandCircuit n)
    (hout : C.outWire < n + C.gates.length) :
    (qNandCircuitPCNF C hout).qprefix.length = n + 1 + (n + C.gates.length) :=
  qNandCircuitPrefix_length n (n + C.gates.length)

private theorem levelOf_prefix_of_vars_range {P : Prefix} {m v : Nat}
    (hv : prefixVars P = List.range m) (hvm : v < m) : levelOf P v = v := by
  have hlen : P.length = m := by
    have h1 : (prefixVars P).length = P.length := List.length_map _
    rw [← h1, hv, List.length_range]
  have hmem : v ∈ prefixVars P := by rw [hv]; exact List.mem_range.mpr hvm
  have hlt : levelOf P v < P.length := levelOf_lt_length_iff_mem_vars.mpr hmem
  let pv := prefixVars P
  have hget : pv[levelOf P v]'(by dsimp only [pv]; rw [List.length_map]; exact hlt) = v := by
    dsimp only [pv, prefixVars]; rw [List.getElem_map]
    have hAux : ∀ (Q : Prefix) (x : Nat) (hx : levelOf Q x < Q.length),
        (Q[levelOf Q x]'hx).2 = x := by
      intro Q; induction Q with
      | nil => intro _ hx; exact False.elim (Nat.not_lt_zero _ hx)
      | cons hd tl ih =>
          intro x hx; dsimp only [levelOf] at hx ⊢
          by_cases h : x = hd.2
          · subst h; simp
          · simp only [h, ↓reduceIte] at hx ⊢
            have hlt' : levelOf tl x < tl.length := by simp at hx; omega
            have hs : 1 + levelOf tl x = levelOf tl x + 1 := Nat.add_comm _ _
            simp only [hs, List.getElem_cons_succ]
            exact ih x hlt'
    exact hAux P v hlt
  let rg := List.range m
  have hget2 : rg[levelOf P v]'(by dsimp only [rg]; rw [List.length_range]; omega) = v := by
    simpa [rg, pv, hv] using hget
  simpa [rg, List.getElem_range] using hget2

private theorem quantOf_qNandCircuitPrefix (n W v : Nat) (hv : v < n + 1 + W) :
    quantOf (qNandCircuitPrefix n W) v = if v = n then some .univ else some .exist := by
  let P1 := (List.range n).map fun i => (Quant.exist, i)
  let P2 := [(Quant.univ, n)]
  let P3 := (List.range W).map fun w => (Quant.exist, n + 1 + w)
  change quantOf ((P1 ++ P2) ++ P3) v = _
  have hp1 : prefixVars P1 = List.range n := by simp [prefixVars, P1]
  have hp2 : prefixVars P2 = [n] := rfl
  by_cases hvn : v < n
  · have hne : v ≠ n := by omega
    rw [quantOf_append_left (by simp [prefixVars, P1, hvn]),
      quantOf_append_left (by rw [hp1]; exact List.mem_range.mpr hvn)]
    simp only [hne, ↓reduceIte]
    have hq1 : ∀ m, v < m → quantOf ((List.range m).map fun i => (Quant.exist, i)) v = some .exist := by
      intro m; induction m with
      | zero => intro h; omega
      | succ k ih =>
          intro hlt
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
          by_cases hvk : v < k
          · rw [quantOf_append_left (by simp [prefixVars, hvk])]; exact ih hvk
          · have hveq : v = k := by omega
            subst hveq
            rw [quantOf_append_right (by simp [prefixVars])]
            simp [quantOf]
    exact hq1 n hvn
  · by_cases hveq : v = n
    · subst hveq
      rw [quantOf_append_left (by simp [prefixVars, P2]),
        quantOf_append_right (by rw [hp1]; simp)]
      simp [P2, quantOf]
    · have hvgt : n + 1 ≤ v := by omega
      have hne : v ≠ n := hveq
      rw [quantOf_append_right (by simp [prefixVars, P1, P2]; omega)]
      simp only [hne, ↓reduceIte]
      have hq3 : ∀ m (j : Nat), j < m →
          quantOf ((List.range m).map fun w => (Quant.exist, n + 1 + w)) (n + 1 + j) =
            some .exist := by
        intro m; induction m with
        | zero => intro _ h; omega
        | succ k ih =>
            intro j hj
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
            by_cases hjk : j < k
            · rw [quantOf_append_left (by
                simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map, List.mem_range]
                exact ⟨j, hjk, rfl⟩)]
              exact ih j hjk
            · have hjeq : j = k := by omega
              subst hjeq
              rw [quantOf_append_right (by
                simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map, List.mem_range]
                rintro ⟨w, hw, heq⟩; omega)]
              simp [quantOf]
      have hv_eq : n + 1 + (v - (n + 1)) = v := by omega
      rw [← hv_eq]
      exact hq3 W (v - (n + 1)) (by omega)

private theorem precUnivVars_qNandCircuitPrefix_lt (n W i : Nat) (hi : i < n) :
    precUnivVars (qNandCircuitPrefix n W) i = [] := by
  let f : Quant × Nat → Bool := fun p =>
    (p.1 == .univ) && decide (levelOf (qNandCircuitPrefix n W) p.2 <
      levelOf (qNandCircuitPrefix n W) i)
  change ((qNandCircuitPrefix n W).filter f).map Prod.snd = []
  have hl_n : levelOf (qNandCircuitPrefix n W) n = n :=
    levelOf_prefix_of_vars_range (qNandCircuitPrefix_vars n W) (by omega)
  have hl_i : levelOf (qNandCircuitPrefix n W) i = i :=
    levelOf_prefix_of_vars_range (qNandCircuitPrefix_vars n W) (by omega)
  have hfilt1 : (((List.range n).map fun j => (Quant.exist, j)).filter f) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp [f]
  have hfilt3 : (((List.range W).map fun w => (Quant.exist, n + 1 + w)).filter f) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; simp [f]
  dsimp only [qNandCircuitPrefix]
  rw [List.filter_append, List.filter_append, hfilt1, hfilt3]
  have hnot : ¬ (n < i) := by omega
  simp [f, hl_n, hl_i, hnot]

private theorem precUnivVars_qNandCircuitPrefix_gt (n W w : Nat) (hw : w < W) :
    precUnivVars (qNandCircuitPrefix n W) (n + 1 + w) = [n] := by
  let f : Quant × Nat → Bool := fun p =>
    (p.1 == .univ) && decide (levelOf (qNandCircuitPrefix n W) p.2 <
      levelOf (qNandCircuitPrefix n W) (n + 1 + w))
  change ((qNandCircuitPrefix n W).filter f).map Prod.snd = [n]
  have hl_n : levelOf (qNandCircuitPrefix n W) n = n :=
    levelOf_prefix_of_vars_range (qNandCircuitPrefix_vars n W) (by omega)
  have hl_w : levelOf (qNandCircuitPrefix n W) (n + 1 + w) = n + 1 + w :=
    levelOf_prefix_of_vars_range (qNandCircuitPrefix_vars n W) (by omega)
  have hfilt1 : (((List.range n).map fun j => (Quant.exist, j)).filter f) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp [f]
  have hfilt3 : (((List.range W).map fun w' => (Quant.exist, n + 1 + w')).filter f) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    rcases List.mem_map.mp hp with ⟨w', _, rfl⟩; simp [f]
  dsimp only [qNandCircuitPrefix]
  rw [List.filter_append, List.filter_append, hfilt1, hfilt3]
  have hlt : n < n + 1 + w := by omega
  simp [f, hl_n, hl_w, hlt]

private def qNandCircuitAnnVars (n W : Nat) : List AnnVar :=
  ((List.range n).map fun i => ⟨i, []⟩) ++
  ((List.range W).map fun w => ⟨n + 1 + w, [(n, false)]⟩) ++
  ((List.range W).map fun w => ⟨n + 1 + w, [(n, true)]⟩)

private theorem qNandCircuitAnnVars_length (n W : Nat) :
    (qNandCircuitAnnVars n W).length = n + W + W := by
  simp [qNandCircuitAnnVars]; omega

private theorem indexOfAnnVar?_getElem_of_nodup {L : List AnnVar} (hnd : L.Nodup)
    (idx : Fin L.length) : indexOfAnnVar? L (L[idx.val]'idx.isLt) = some idx := by
  induction L with
  | nil => exact False.elim (Nat.not_lt_zero _ idx.isLt)
  | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rcases idx with ⟨k, hk⟩
      cases k with
      | zero => simp [indexOfAnnVar?]
      | succ k' =>
          dsimp only [List.getElem_cons_succ, indexOfAnnVar?]
          have hne : a ≠ tl[k']'(Nat.lt_of_succ_lt_succ hk) := fun h =>
            hnd.1 (h ▸ List.getElem_mem _)
          simp only [hne, ↓reduceIte]
          rw [ih hnd.2 ⟨k', Nat.lt_of_succ_lt_succ hk⟩]
          rfl

private theorem qNandCircuitAnnVars_nodup (n W : Nat) : (qNandCircuitAnnVars n W).Nodup := by
  dsimp only [qNandCircuitAnnVars]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => by injection h) List.nodup_range
  · exact List.Nodup.map (fun a b h => by injection h with h1; omega) List.nodup_range
  · intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
    rw [List.mem_range] at hi; injection hxy with h1; omega
  · exact List.Nodup.map (fun a b h => by injection h with h1; omega) List.nodup_range
  · intro x hx y hy hxy
    rcases List.mem_map.mp hy with ⟨w', _, rfl⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_map.mp hx1 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; injection hxy with h1; omega
    · rcases List.mem_map.mp hx2 with ⟨w, _, rfl⟩
      injection hxy with _ h2; cases h2

private def qnVarX (n W i : Nat) (hi : i < n) : Fin (qNandCircuitAnnVars n W).length :=
  ⟨i, by rw [qNandCircuitAnnVars_length]; omega⟩

private def qnVarY0 (n W w : Nat) (hw : w < W) : Fin (qNandCircuitAnnVars n W).length :=
  ⟨n + w, by rw [qNandCircuitAnnVars_length]; omega⟩

private def qnVarY1 (n W w : Nat) (hw : w < W) : Fin (qNandCircuitAnnVars n W).length :=
  ⟨n + W + w, by rw [qNandCircuitAnnVars_length]; omega⟩

private theorem qnVarX_index (n W i : Nat) (hi : i < n) :
    indexOfAnnVar? (qNandCircuitAnnVars n W) ⟨i, []⟩ = some (qnVarX n W i hi) := by
  let L := qNandCircuitAnnVars n W
  have hget? : L[(qnVarX n W i hi).val]? = some ⟨i, []⟩ := by
    dsimp only [L, qNandCircuitAnnVars, qnVarX]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [hi]
  rw [List.getElem?_eq_getElem (qnVarX n W i hi).isLt, Option.some.injEq] at hget?
  rw [← hget?]; exact indexOfAnnVar?_getElem_of_nodup (qNandCircuitAnnVars_nodup n W) _

private theorem qnVarY0_index (n W w : Nat) (hw : w < W) :
    indexOfAnnVar? (qNandCircuitAnnVars n W) ⟨n + 1 + w, [(n, false)]⟩ = some (qnVarY0 n W w hw) := by
  let L := qNandCircuitAnnVars n W
  have hget? : L[(qnVarY0 n W w hw).val]? = some ⟨n + 1 + w, [(n, false)]⟩ := by
    dsimp only [L, qNandCircuitAnnVars, qnVarY0]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp [hw]
  rw [List.getElem?_eq_getElem (qnVarY0 n W w hw).isLt, Option.some.injEq] at hget?
  rw [← hget?]; exact indexOfAnnVar?_getElem_of_nodup (qNandCircuitAnnVars_nodup n W) _

private theorem qnVarY1_index (n W w : Nat) (hw : w < W) :
    indexOfAnnVar? (qNandCircuitAnnVars n W) ⟨n + 1 + w, [(n, true)]⟩ = some (qnVarY1 n W w hw) := by
  let L := qNandCircuitAnnVars n W
  have hget? : L[(qnVarY1 n W w hw).val]? = some ⟨n + 1 + w, [(n, true)]⟩ := by
    dsimp only [L, qNandCircuitAnnVars, qnVarY1]
    rw [List.getElem?_append_right (by simp)]
    simp [hw]
  rw [List.getElem?_eq_getElem (qnVarY1 n W w hw).isLt, Option.some.injEq] at hget?
  rw [← hget?]; exact indexOfAnnVar?_getElem_of_nodup (qNandCircuitAnnVars_nodup n W) _

private theorem dagStepsValid_append_local {N : Nat} {cnf : CNF N}
    (prev : List (Clause N)) (s₁ s₂ : List (DAGResStep N)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s rest ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.nil_append]

private def qnIdx01 (n u : Nat) : Nat :=
  if u < n then 6 * u + 2 else 6 * n + 14 * (u - n) + 6

private def qnIdx10 (n u : Nat) : Nat :=
  if u < n then 6 * u + 5 else 6 * n + 14 * (u - n) + 13

/-- **BCMS Theorem 18 (Explicit Linear-Size `∀Exp+Res` Refutation of Circuit-Evaluation QBFs):**
For every `C : NandCircuit n` with `C.outWire < n + C.gates.length`, `qNandCircuitPCNF C hout`
admits an explicit `ForallExpResProof` of linear size `6 * n + 14 * C.gates.length + 4`. -/
theorem forallExpRes_qNandCircuit_linear_refutation {n : Nat} (C : NandCircuit n)
    (hout : C.outWire < n + C.gates.length) :
    ∃ π : ForallExpResProof (qNandCircuitPCNF C hout),
      π.size ≤ 6 * n + 14 * C.gates.length + 4 := by
  let W := n + C.gates.length
  let Φ := qNandCircuitPCNF C hout
  let avs := qNandCircuitAnnVars n W
  let insts : List (QClause × List (Nat × Bool)) :=
    (Φ.matrix.map fun c => (c, [(n, false)])) ++ (Φ.matrix.map fun c => (c, [(n, true)]))
  let cnf := expandedCNF Φ avs insts
  let vX (i : Nat) (hi : i < n) : Fin avs.length := qnVarX n W i hi
  let vY0 (w : Nat) (hw : w < W) : Fin avs.length := qnVarY0 n W w hw
  let vY1 (w : Nat) (hw : w < W) : Fin avs.length := qnVarY1 n W w hw
  let vY (b : Bool) (w : Nat) (hw : w < W) : Fin avs.length := if b then vY1 w hw else vY0 w hw
  have hexp_x : ∀ (i : Nat) (hi : i < n) (b : Bool),
      quantOf Φ.qprefix i = some .exist ∧
      indexOfAnnVar? avs (annotOf Φ.qprefix i [(n, b)]) = some (vX i hi) := by
    intro i hi b
    have hq := quantOf_qNandCircuitPrefix n W i (by omega)
    have hne : i ≠ n := by omega
    simp only [hne, ↓reduceIte] at hq
    refine ⟨hq, ?_⟩
    dsimp only [Φ, qNandCircuitPCNF, annotOf]
    rw [precUnivVars_qNandCircuitPrefix_lt n W i hi]
    exact qnVarX_index n W i hi
  have hexp_y : ∀ (w : Nat) (hw : w < W) (b : Bool),
      quantOf Φ.qprefix (n + 1 + w) = some .exist ∧
      indexOfAnnVar? avs (annotOf Φ.qprefix (n + 1 + w) [(n, b)]) = some (vY b w hw) := by
    intro w hw b
    have hq := quantOf_qNandCircuitPrefix n W (n + 1 + w) (by omega)
    have hne : n + 1 + w ≠ n := by omega
    simp only [hne, ↓reduceIte] at hq
    refine ⟨hq, ?_⟩
    dsimp only [Φ, qNandCircuitPCNF, annotOf]
    rw [precUnivVars_qNandCircuitPrefix_gt n W w hw]
    simp only [List.map_cons, List.map_nil, lookupUAssign, List.find?_cons, beq_self_eq_true]
    cases b
    · exact qnVarY0_index n W w hw
    · exact qnVarY1_index n W w hw
  have hmem_inst : ∀ (c : QClause) (b : Bool), c ∈ Φ.matrix → (c, [(n, b)]) ∈ insts := by
    intro c b hc
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem hc)
    · exact List.mem_append_right _ (List.mem_map_of_mem hc)
  have hax_copy1 : ∀ (i : Nat) (hi : i < n) (b : Bool),
      ([⟨vY b i (by omega), false⟩, ⟨vX i hi, true⟩] : Clause avs.length) ∈ cnf := by
    intro i hi b
    let c : QClause := [⟨n + 1 + i, false⟩, ⟨i, true⟩]
    have hc : c ∈ Φ.matrix :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩))
    refine List.mem_filterMap.mpr ⟨(c, [(n, b)]), hmem_inst c b hc, ?_⟩
    have h1 := hexp_y i (by omega) b
    have h2 := hexp_x i hi b
    simp [expandAxiom, hc, univLitsFalsified, c, h1.1, h2.1, expandExistLits, h1.2, h2.2]
  have hax_copy2 : ∀ (i : Nat) (hi : i < n) (b : Bool),
      ([⟨vY b i (by omega), true⟩, ⟨vX i hi, false⟩] : Clause avs.length) ∈ cnf := by
    intro i hi b
    let c : QClause := [⟨n + 1 + i, true⟩, ⟨i, false⟩]
    have hc : c ∈ Φ.matrix :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    refine List.mem_filterMap.mpr ⟨(c, [(n, b)]), hmem_inst c b hc, ?_⟩
    have h1 := hexp_y i (by omega) b
    have h2 := hexp_x i hi b
    simp [expandAxiom, hc, univLitsFalsified, c, h1.1, h2.1, expandExistLits, h1.2, h2.2]
  have hax_gate : ∀ (k : Nat) (hk : k < C.gates.length) (b : Bool),
      let g := C.gates[k]'hk
      let ha : g.1 < W := by have := (C.wf k hk).1; dsimp only [g, W]; omega
      let hb : g.2 < W := by have := (C.wf k hk).2; dsimp only [g, W]; omega
      let hw : n + k < W := by dsimp only [W]; omega
      ([⟨vY b (n + k) hw, false⟩, ⟨vY b g.1 ha, false⟩, ⟨vY b g.2 hb, false⟩] ∈ cnf) ∧
      ([⟨vY b (n + k) hw, true⟩, ⟨vY b g.1 ha, true⟩] ∈ cnf) ∧
      ([⟨vY b (n + k) hw, true⟩, ⟨vY b g.2 hb, true⟩] ∈ cnf) := by
    intro k hk b
    let g := C.gates[k]'hk
    have ha : g.1 < W := by have := (C.wf k hk).1; dsimp only [g, W]; omega
    have hb : g.2 < W := by have := (C.wf k hk).2; dsimp only [g, W]; omega
    have hw : n + k < W := by dsimp only [W]; omega
    have h1 := hexp_y (n + k) hw b
    have h2 := hexp_y g.1 ha b
    have h3 := hexp_y g.2 hb b
    have hmem_g : ∀ c ∈
        ([[⟨n + 1 + (n + k), false⟩, ⟨n + 1 + g.1, false⟩, ⟨n + 1 + g.2, false⟩],
          [⟨n + 1 + (n + k), true⟩, ⟨n + 1 + g.1, true⟩],
          [⟨n + 1 + (n + k), true⟩, ⟨n + 1 + g.2, true⟩]] : List QClause), c ∈ Φ.matrix := by
      intro c hc
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ?_))
      exact ⟨⟨k, hk⟩, List.mem_finRange _, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · have hc := hmem_g _ List.mem_cons_self
      refine List.mem_filterMap.mpr ⟨(_, [(n, b)]), hmem_inst _ b hc, ?_⟩
      simp [expandAxiom, hc, univLitsFalsified, h1.1, h2.1, h3.1, expandExistLits, h1.2, h2.2, h3.2, g]
    · have hc := hmem_g _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine List.mem_filterMap.mpr ⟨(_, [(n, b)]), hmem_inst _ b hc, ?_⟩
      simp [expandAxiom, hc, univLitsFalsified, h1.1, h2.1, expandExistLits, h1.2, h2.2, g]
    · have hc := hmem_g _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine List.mem_filterMap.mpr ⟨(_, [(n, b)]), hmem_inst _ b hc, ?_⟩
      simp [expandAxiom, hc, univLitsFalsified, h1.1, h3.1, expandExistLits, h1.2, h3.2, g]
  have hax_out0 : ([⟨vY0 C.outWire hout, true⟩] : Clause avs.length) ∈ cnf := by
    let c : QClause := [⟨n + 1 + C.outWire, true⟩, ⟨n, true⟩]
    have hc : c ∈ Φ.matrix := List.mem_append_right _ List.mem_cons_self
    have hq_z : quantOf Φ.qprefix n = some .univ := by
      simpa [Φ, qNandCircuitPCNF] using quantOf_qNandCircuitPrefix n W n (by omega)
    have h1 := hexp_y C.outWire hout false
    refine List.mem_filterMap.mpr ⟨(c, [(n, false)]), hmem_inst c false hc, ?_⟩
    simp [expandAxiom, hc, univLitsFalsified, c, hq_z, h1.1, lookupUAssign,
      expandExistLits, h1.2, vY]
  have hax_out1 : ([⟨vY1 C.outWire hout, false⟩] : Clause avs.length) ∈ cnf := by
    let c : QClause := [⟨n + 1 + C.outWire, false⟩, ⟨n, false⟩]
    have hc : c ∈ Φ.matrix := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hq_z : quantOf Φ.qprefix n = some .univ := by
      simpa [Φ, qNandCircuitPCNF] using quantOf_qNandCircuitPrefix n W n (by omega)
    have h1 := hexp_y C.outWire hout true
    refine List.mem_filterMap.mpr ⟨(c, [(n, true)]), hmem_inst c true hc, ?_⟩
    simp [expandAxiom, hc, univLitsFalsified, c, hq_z, h1.1, lookupUAssign,
      expandExistLits, h1.2, vY]
  -- Stage A: derive `[¬y_i^0, y_i^1]` and `[y_i^0, ¬y_i^1]` for all input wires `i < n`.
  have hstageA : ∀ (m : Nat) (hm : m ≤ n), ∃ ss : List (DAGResStep avs.length),
      ss.length = 6 * m ∧
      dagStepsValid cnf [] ss = true ∧
      (∀ u (hu : u < m),
        let cls := ss.map DAGResStep.clause
        cls[qnIdx01 n u]? =
          some [⟨vY0 u (by dsimp only [W]; omega), false⟩,
                ⟨vY1 u (by dsimp only [W]; omega), true⟩] ∧
        cls[qnIdx10 n u]? =
          some [⟨vY0 u (by dsimp only [W]; omega), true⟩,
                ⟨vY1 u (by dsimp only [W]; omega), false⟩]) := by
    intro m; induction m with
    | zero =>
        intro _; exact ⟨[], rfl, rfl, fun _ hu => False.elim (Nat.not_lt_zero _ hu)⟩
    | succ k ih =>
        intro hk
        obtain ⟨ss, hlen, hval, hinv⟩ := ih (by omega)
        let B := ss.length
        let xi := vX k (by omega)
        let y0 := vY0 k (by omega)
        let y1 := vY1 k (by omega)
        let blk : List (DAGResStep avs.length) :=
          [ .axiomClause [⟨y0, false⟩, ⟨xi, true⟩],
            .axiomClause [⟨y1, true⟩, ⟨xi, false⟩],
            .resolve xi B (B + 1) [⟨y0, false⟩, ⟨y1, true⟩],
            .axiomClause [⟨y0, true⟩, ⟨xi, false⟩],
            .axiomClause [⟨y1, false⟩, ⟨xi, true⟩],
            .resolve xi (B + 4) (B + 3) [⟨y0, true⟩, ⟨y1, false⟩] ]
        have hblk_val : dagStepsValid cnf (ss.map DAGResStep.clause) blk = true := by
          have ha0 : [⟨y0, false⟩, ⟨xi, true⟩] ∈ cnf := hax_copy1 k (by omega) false
          have ha1 : [⟨y1, true⟩, ⟨xi, false⟩] ∈ cnf := hax_copy2 k (by omega) true
          have ha3 : [⟨y0, true⟩, ⟨xi, false⟩] ∈ cnf := hax_copy2 k (by omega) false
          have ha4 : [⟨y1, false⟩, ⟨xi, true⟩] ∈ cnf := hax_copy1 k (by omega) true
          dsimp only [blk, B]
          simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
            List.append_assoc, List.cons_append, List.nil_append]
          simp [ha0, ha1, ha3, ha4]
        refine ⟨ss ++ blk, by simp [blk, hlen]; omega, ?_, fun u hu => ?_⟩
        · rw [dagStepsValid_append_local, hval, List.nil_append, hblk_val]; rfl
        · by_cases huk : u < k
          · have hlt01 : qnIdx01 n u < (ss.map DAGResStep.clause).length := by
              rw [List.length_map, hlen]; dsimp only [qnIdx01]
              have : u < n := by omega
              simp only [this, ↓reduceIte]; omega
            have hlt10 : qnIdx10 n u < (ss.map DAGResStep.clause).length := by
              rw [List.length_map, hlen]; dsimp only [qnIdx10]
              have : u < n := by omega
              simp only [this, ↓reduceIte]; omega
            dsimp only
            rw [List.map_append, List.getElem?_append_left hlt01, List.getElem?_append_left hlt10]
            exact hinv u huk
          · have hueq : u = k := by omega
            subst hueq
            have hkn : u < n := by omega
            have h01 : qnIdx01 n u = B + 2 := by simp [qnIdx01, hkn, B, hlen]
            have h10 : qnIdx10 n u = B + 5 := by simp [qnIdx10, hkn, B, hlen]
            have hBlen : (ss.map DAGResStep.clause).length = B := List.length_map _
            have hle1 : (ss.map DAGResStep.clause).length ≤ B + 2 := by rw [hBlen]; omega
            have hle2 : (ss.map DAGResStep.clause).length ≤ B + 5 := by rw [hBlen]; omega
            dsimp only
            rw [h01, h10, List.map_append,
              List.getElem?_append_right hle1, List.getElem?_append_right hle2, hBlen]
            simp [blk, DAGResStep.clause, y0, y1]
  -- Stage B: extend across all NAND gates `k < C.gates.length`.
  have hstageB : ∀ (m : Nat) (hm : m ≤ C.gates.length), ∃ ss : List (DAGResStep avs.length),
      ss.length = 6 * n + 14 * m ∧
      dagStepsValid cnf [] ss = true ∧
      (∀ u (hu : u < n + m),
        let cls := ss.map DAGResStep.clause
        cls[qnIdx01 n u]? =
          some [⟨vY0 u (by dsimp only [W]; omega), false⟩,
                ⟨vY1 u (by dsimp only [W]; omega), true⟩] ∧
        cls[qnIdx10 n u]? =
          some [⟨vY0 u (by dsimp only [W]; omega), true⟩,
                ⟨vY1 u (by dsimp only [W]; omega), false⟩]) := by
    intro m; induction m with
    | zero =>
        intro _
        obtain ⟨ss, hlen, hval, hinv⟩ := hstageA n (Nat.le_refl n)
        exact ⟨ss, by omega, hval, fun u hu => hinv u (by omega)⟩
    | succ k ih =>
        intro hk
        obtain ⟨ss, hlen, hval, hinv⟩ := ih (by omega)
        let B := ss.length
        let g := C.gates[k]'(by omega)
        have ha_lt : g.1 < n + k := (C.wf k (by omega)).1
        have hb_lt : g.2 < n + k := (C.wf k (by omega)).2
        let yw0 := vY0 (n + k) (by omega)
        let yw1 := vY1 (n + k) (by omega)
        let ya0 := vY0 g.1 (by omega)
        let ya1 := vY1 g.1 (by omega)
        let yb0 := vY0 g.2 (by omega)
        let yb1 := vY1 g.2 (by omega)
        let blk : List (DAGResStep avs.length) :=
          [ .axiomClause [⟨yw1, true⟩, ⟨ya1, true⟩],
            .resolve ya1 B (qnIdx10 n g.1) [⟨yw1, true⟩, ⟨ya0, true⟩],
            .axiomClause [⟨yw1, true⟩, ⟨yb1, true⟩],
            .resolve yb1 (B + 2) (qnIdx10 n g.2) [⟨yw1, true⟩, ⟨yb0, true⟩],
            .axiomClause [⟨yw0, false⟩, ⟨ya0, false⟩, ⟨yb0, false⟩],
            .resolve ya0 (B + 1) (B + 4) [⟨yw0, false⟩, ⟨yb0, false⟩, ⟨yw1, true⟩],
            .resolve yb0 (B + 3) (B + 5) [⟨yw0, false⟩, ⟨yw1, true⟩],
            .axiomClause [⟨yw0, true⟩, ⟨ya0, true⟩],
            .resolve ya0 (B + 7) (qnIdx01 n g.1) [⟨yw0, true⟩, ⟨ya1, true⟩],
            .axiomClause [⟨yw0, true⟩, ⟨yb0, true⟩],
            .resolve yb0 (B + 9) (qnIdx01 n g.2) [⟨yw0, true⟩, ⟨yb1, true⟩],
            .axiomClause [⟨yw1, false⟩, ⟨ya1, false⟩, ⟨yb1, false⟩],
            .resolve ya1 (B + 8) (B + 11) [⟨yw1, false⟩, ⟨yb1, false⟩, ⟨yw0, true⟩],
            .resolve yb1 (B + 10) (B + 12) [⟨yw0, true⟩, ⟨yw1, false⟩] ]
        have hblk_val : dagStepsValid cnf (ss.map DAGResStep.clause) blk = true := by
          have hg0 := hax_gate k (by omega) false
          have hg1 := hax_gate k (by omega) true
          have h0a : [⟨yw0, false⟩, ⟨ya0, false⟩, ⟨yb0, false⟩] ∈ cnf := hg0.1
          have h0b : [⟨yw0, true⟩, ⟨ya0, true⟩] ∈ cnf := hg0.2.1
          have h0c : [⟨yw0, true⟩, ⟨yb0, true⟩] ∈ cnf := hg0.2.2
          have h1a : [⟨yw1, false⟩, ⟨ya1, false⟩, ⟨yb1, false⟩] ∈ cnf := hg1.1
          have h1b : [⟨yw1, true⟩, ⟨ya1, true⟩] ∈ cnf := hg1.2.1
          have h1c : [⟨yw1, true⟩, ⟨yb1, true⟩] ∈ cnf := hg1.2.2
          have hBlen : (ss.map DAGResStep.clause).length = B := List.length_map _
          have hlt_a01 : qnIdx01 n g.1 < B := by
            dsimp only [qnIdx01, B]; rw [hlen]; split_ifs <;> omega
          have hlt_a10 : qnIdx10 n g.1 < B := by
            dsimp only [qnIdx10, B]; rw [hlen]; split_ifs <;> omega
          have hlt_b01 : qnIdx01 n g.2 < B := by
            dsimp only [qnIdx01, B]; rw [hlen]; split_ifs <;> omega
          have hlt_b10 : qnIdx10 n g.2 < B := by
            dsimp only [qnIdx10, B]; rw [hlen]; split_ifs <;> omega
          have ha01 := (hinv g.1 ha_lt).1
          have ha10 := (hinv g.1 ha_lt).2
          have hb01 := (hinv g.2 hb_lt).1
          have hb10 := (hinv g.2 hb_lt).2
          dsimp only [blk, B]
          simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
            List.append_assoc, List.cons_append, List.nil_append,
            List.getElem?_append_left (by rw [hBlen]; exact hlt_a01),
            List.getElem?_append_left (by rw [hBlen]; exact hlt_a10),
            List.getElem?_append_left (by rw [hBlen]; exact hlt_b01),
            List.getElem?_append_left (by rw [hBlen]; exact hlt_b10),
            ha01, ha10, hb01, hb10]
          simp [h0a, h0b, h0c, h1a, h1b, h1c, ya0, ya1, yb0, yb1]
        refine ⟨ss ++ blk, by simp [blk, hlen]; omega, ?_, fun u hu => ?_⟩
        · rw [dagStepsValid_append_local, hval, List.nil_append, hblk_val]; rfl
        · by_cases huk : u < n + k
          · have hlt01 : qnIdx01 n u < (ss.map DAGResStep.clause).length := by
              rw [List.length_map, hlen]; dsimp only [qnIdx01]; split_ifs <;> omega
            have hlt10 : qnIdx10 n u < (ss.map DAGResStep.clause).length := by
              rw [List.length_map, hlen]; dsimp only [qnIdx10]; split_ifs <;> omega
            dsimp only
            rw [List.map_append, List.getElem?_append_left hlt01, List.getElem?_append_left hlt10]
            exact hinv u huk
          · have hueq : u = n + k := by omega
            subst hueq
            have hnot : ¬ (n + k < n) := by omega
            have h01 : qnIdx01 n (n + k) = B + 6 := by
              simp [qnIdx01, hnot, B, hlen]
            have h10 : qnIdx10 n (n + k) = B + 13 := by
              simp [qnIdx10, hnot, B, hlen]
            have hBlen : (ss.map DAGResStep.clause).length = B := List.length_map _
            have hle1 : (ss.map DAGResStep.clause).length ≤ B + 6 := by rw [hBlen]; omega
            have hle2 : (ss.map DAGResStep.clause).length ≤ B + 13 := by rw [hBlen]; omega
            dsimp only
            rw [h01, h10, List.map_append,
              List.getElem?_append_right hle1, List.getElem?_append_right hle2, hBlen]
            simp [blk, DAGResStep.clause, yw0, yw1]
  -- Stage C: finish with the 4-step output contradiction.
  obtain ⟨ss, hlen, hval, hinv⟩ := hstageB C.gates.length (Nat.le_refl _)
  let E := ss.length
  let yo0 := vY0 C.outWire hout
  let yo1 := vY1 C.outWire hout
  let tail : List (DAGResStep avs.length) :=
    [ .axiomClause [⟨yo0, true⟩],
      .resolve yo0 E (qnIdx01 n C.outWire) [⟨yo1, true⟩],
      .axiomClause [⟨yo1, false⟩],
      .resolve yo1 (E + 1) (E + 2) [] ]
  have htail_val : dagStepsValid cnf (ss.map DAGResStep.clause) tail = true := by
    have hElen : (ss.map DAGResStep.clause).length = E := List.length_map _
    have hlt_o : qnIdx01 n C.outWire < E := by
      dsimp only [qnIdx01, E]; rw [hlen]; split_ifs <;> omega
    have ho01 := (hinv C.outWire hout).1
    dsimp only [tail, E]
    simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
      List.append_assoc, List.cons_append, List.nil_append,
      List.getElem?_append_left (by rw [hElen]; exact hlt_o), ho01]
    simp [yo0, yo1, hax_out0, hax_out1]
  have hne : ss ++ tail ≠ [] := by simp [tail]
  refine ⟨{
    annVars := avs
    instantiations := insts
    dagProof := {
      steps := ss ++ tail
      valid := by rw [dagStepsValid_append_local, hval, List.nil_append, htail_val]; rfl
      nonempty := hne
      last_nil := by
        rw [List.getLast_append_of_ne_nil _ (by simp [tail] : tail ≠ [])]
        rfl
    }
  }, ?_⟩
  dsimp only [ForallExpResProof.size, DAGResProof.size]
  simp [tail, hlen]

/-- Every winning round-by-round universal strategy `S` on `pcnfToQCP (qNandCircuitPCNF C hout)` must
respond at universal variable `z = ⟨n, _⟩` with `C.eval (fun i => OracleCircuit.lookup w i.val)`. -/
theorem qNandCircuit_unique_winning_strategy {n : Nat} (C : NandCircuit n)
    (hout : C.outWire < n + C.gates.length)
    (S : QCPRoundStrategy (pcnfToQCP (qNandCircuitPCNF C hout))) (hS : S.falsifies) (w : Word) :
    let uZ : Fin (qNandCircuitPCNF C hout).qprefix.length :=
      ⟨n, by rw [qNandCircuitPCNF_qprefix_length]; omega⟩
    S.resp uZ (wordAssignment w) = C.eval (fun i : Fin n => OracleCircuit.lookup w i.val) := by
  intro uZ
  let Φ := qNandCircuitPCNF C hout
  let W := n + C.gates.length
  let α : Fin n → Bool := fun i => OracleCircuit.lookup w i.val
  let e : Assignment Φ.qprefix.length := fun j =>
    if hj : j.val < n then α ⟨j.val, hj⟩
    else if j.val = n then false
    else (C.allWires α).getD (j.val - (n + 1)) false
  let a : Assignment Φ.qprefix.length := S.playAssign e
  have hspec := fun i : Fin Φ.qprefix.length =>
    S.playAux_spec e Φ.qprefix.length 0 (Nat.zero_add _) (fun _ => false) i (Nat.zero_le _)
  have hq_eq : ∀ j : Fin Φ.qprefix.length,
      (pcnfToQCP Φ).quant j = if j.val = n then .univ else .exist := by
    intro j
    have hlt : j.val < n + 1 + W := by
      have := j.isLt; dsimp only [Φ] at this
      have hlen := qNandCircuitPCNF_qprefix_length C hout; omega
    dsimp only [pcnfToQCP, Φ, qNandCircuitPCNF, qNandCircuitPrefix]
    by_cases h1 : j.val < n
    · have hne : j.val ≠ n := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases h2 : j.val = n
      · simp only [h2, ↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · simp only [h2, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp
  have ha_lt : ∀ j : Fin Φ.qprefix.length, j.val < n → a j = wordAssignment w j := by
    intro j hj
    have hsp := hspec j
    have hne : j.val ≠ n := by omega
    rw [hq_eq j] at hsp; simp only [hne, ↓reduceIte] at hsp
    dsimp only [a, QCPRoundStrategy.playAssign]
    rw [hsp]; dsimp only [e, α, wordAssignment]; simp [hj]
  have ha_z : a uZ = S.resp uZ (wordAssignment w) := by
    have hsp := hspec uZ
    have hqz : (pcnfToQCP Φ).quant uZ = .univ := by rw [hq_eq uZ]; simp [uZ]
    rw [hqz] at hsp
    dsimp only [a, QCPRoundStrategy.playAssign]
    rw [hsp]
    exact S.causal uZ a (wordAssignment w) hqz (fun v hv => ha_lt v hv)
  have ha_y : ∀ (v : Nat) (hv : v < W),
      a ⟨n + 1 + v, by rw [qNandCircuitPCNF_qprefix_length]; omega⟩ =
        (C.allWires α).getD v false := by
    intro v hv
    let idx : Fin Φ.qprefix.length :=
      ⟨n + 1 + v, by rw [qNandCircuitPCNF_qprefix_length]; omega⟩
    have hsp := hspec idx
    have hne : idx.val ≠ n := by dsimp [idx]; omega
    rw [hq_eq idx] at hsp; simp only [hne, ↓reduceIte] at hsp
    dsimp only [a, QCPRoundStrategy.playAssign]
    rw [hsp]; dsimp only [e, idx]
    have h1 : ¬ (n + 1 + v < n) := by omega
    have h2 : n + 1 + v ≠ n := by omega
    simp [h1, h2]
  have hlift : ∀ (v : Nat) (hv : v < Φ.qprefix.length),
      liftPrefixAssign Φ a v = a ⟨v, hv⟩ := by
    intro v hv
    have hlt_m : v < n + 1 + W := by rwa [qNandCircuitPCNF_qprefix_length] at hv
    have hl : levelOf Φ.qprefix v = v :=
      levelOf_prefix_of_vars_range (qNandCircuitPrefix_vars n W) hlt_m
    dsimp only [liftPrefixAssign]
    simp [hl, hv]
  by_contra hne_eval
  have hne_α : S.resp uZ (wordAssignment w) ≠ C.eval α := hne_eval
  have hall_sat : evalCPLineqList (pcnfToQCP Φ).ineqs a = true := by
    rw [evalCPLineqList_eq_true_iff]
    intro I hI
    rcases List.mem_map.mp hI with ⟨c, hc, rfl⟩
    rw [qclauseToCPLineq_eval_iff Φ.wf_prefix (Φ.wf_matrix c hc) a]
    have hws := nandCircuit_allWires_spec C α
    have hlenΦ : Φ.qprefix.length = n + 1 + W := qNandCircuitPCNF_qprefix_length C hout
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨i, hi, hcl⟩
        rw [List.mem_range] at hi
        have hxi : liftPrefixAssign Φ a i = α ⟨i, hi⟩ := by
          rw [hlift i (by omega), ha_lt ⟨i, by omega⟩ hi]
        have hyi : liftPrefixAssign Φ a (n + 1 + i) = α ⟨i, hi⟩ := by
          rw [hlift (n + 1 + i) (by omega), ha_y i (by omega), hws.2.1 ⟨i, hi⟩]
        rcases List.mem_cons.mp hcl with rfl | hcl2
        · simp [QClause.eval, QLit.eval, hxi, hyi]
        · obtain rfl := List.mem_singleton.mp hcl2
          simp [QClause.eval, QLit.eval, hxi, hyi]
      · rcases List.mem_flatMap.mp h2 with ⟨k, _, hcl⟩
        have hwf_k := C.wf k.val k.isLt
        have hyw : liftPrefixAssign Φ a (n + 1 + (n + k.val)) =
            !((C.allWires α).getD (C.gates[k.val]'k.isLt).1 false &&
              (C.allWires α).getD (C.gates[k.val]'k.isLt).2 false) := by
          rw [hlift (n + 1 + (n + k.val)) (by omega), ha_y (n + k.val) (by omega),
            hws.2.2 k.val k.isLt]
        have hya : liftPrefixAssign Φ a (n + 1 + (C.gates[k.val]'k.isLt).1) =
            (C.allWires α).getD (C.gates[k.val]'k.isLt).1 false := by
          rw [hlift _ (by omega), ha_y _ (by omega)]
        have hyb : liftPrefixAssign Φ a (n + 1 + (C.gates[k.val]'k.isLt).2) =
            (C.allWires α).getD (C.gates[k.val]'k.isLt).2 false := by
          rw [hlift _ (by omega), ha_y _ (by omega)]
        rcases List.mem_cons.mp hcl with rfl | hcl2
        · simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
            hyw, hya, hyb]
          cases (C.allWires α).getD (C.gates[k.val]'k.isLt).1 false <;>
            cases (C.allWires α).getD (C.gates[k.val]'k.isLt).2 false <;> rfl
        · rcases List.mem_cons.mp hcl2 with rfl | hcl3
          · simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
              hyw, hya]
            cases (C.allWires α).getD (C.gates[k.val]'k.isLt).1 false <;>
              cases (C.allWires α).getD (C.gates[k.val]'k.isLt).2 false <;> rfl
          · obtain rfl := List.mem_singleton.mp hcl3
            simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
              hyw, hyb]
            cases (C.allWires α).getD (C.gates[k.val]'k.isLt).1 false <;>
              cases (C.allWires α).getD (C.gates[k.val]'k.isLt).2 false <;> rfl
    · have hyo : liftPrefixAssign Φ a (n + 1 + C.outWire) = C.eval α := by
        rw [hlift _ (by omega), ha_y C.outWire hout]; rfl
      have hzv : liftPrefixAssign Φ a n = S.resp uZ (wordAssignment w) := by
        rw [hlift n (by omega)]; exact ha_z
      rcases List.mem_cons.mp h3 with rfl | h3'
      · simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false, hyo, hzv]
        cases h1 : C.eval α <;> cases h2 : S.resp uZ (wordAssignment w)
        · exact False.elim (hne_α (by rw [h1, h2]))
        · rfl
        · rfl
        · rfl
      · obtain rfl := List.mem_singleton.mp h3'
        simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false, hyo, hzv]
        cases h1 : C.eval α <;> cases h2 : S.resp uZ (wordAssignment w)
        · rfl
        · rfl
        · rfl
        · exact False.elim (hne_α (by rw [h1, h2]))
  have hfals := hS e
  change evalCPLineqList (pcnfToQCP Φ).ineqs a = false at hfals
  rw [hall_sat] at hfals; cases hfals

/-- **BCMS Theorem 18 & Corollary 21(2) (`bcms16_thm18_cor21_forallExpRes_incomparability`):**
Complete incomparability between `CP+∀red` / `semCP+∀red` and `∀Exp+Res`:
1. **Unconditional direction:** `CP+∀red` and `semCP+∀red` refute `jmsPCNF n` in quadratic
   `≤ (9 * n + 2) * (7 * n + 1)` lines, while `∀Exp+Res` requires `≥ 2 ^ n` steps.
2. **Conditional reverse direction (`P/poly ⊈ TC⁰`):** for any language `L : Word → Bool`
   computed by a polynomial-size `NandCircuit` family `C`, the QBF family
   `qNandCircuitPCNF (C n) (hout n)` admits linear-in-circuit `∀Exp+Res` refutations, while any
   polynomial-size, polynomially-weighted normal-form `semCP+∀red` refutation family places
   `L ∈ InTC0`. -/
theorem bcms16_thm18_cor21_forallExpRes_incomparability :
    (∀ n : Nat,
      (∃ π : QCPProof (pcnfToQCP (jmsPCNF n)), π.size ≤ (9 * n + 2) * (7 * n + 1)) ∧
      (∃ π : SemQCPProof (pcnfToQCP (jmsPCNF n)), π.size ≤ (9 * n + 2) * (7 * n + 1)) ∧
      (∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)) ∧
    (∀ (L : Word → Bool) (P q : Nat) (C : ∀ n : Nat, NandCircuit n)
      (hout : ∀ n, (C n).outWire < n + (C n).gates.length),
      (∀ n, (C n).gates.length ≤ P * (n + 2) ^ q) →
      (∀ n, ∀ w ∈ wordsOfLen n, (C n).eval (fun i : Fin n => OracleCircuit.lookup w i.val) = L w) →
      (∀ n, ∃ π : ForallExpResProof (qNandCircuitPCNF (C n) (hout n)),
        π.size ≤ 6 * n + 14 * P * (n + 2) ^ q + 4) ∧
      ((∃ (A k : Nat) (π : ∀ n, NormalSemQCPProof (pcnfToQCP (qNandCircuitPCNF (C n) (hout n)))),
        (∀ n, (π n).size ≤ A * (n + 2) ^ k) ∧
        (∀ n, (extractSemQCPDL
          ⟨n, by rw [qNandCircuitPCNF_qprefix_length]; omega⟩
          [] (π n).steps).maxAbsCoeff ≤ A * (n + 2) ^ k)) →
        InTC0 L)) := by
  refine ⟨forallExpRes_cannot_p_simulate_qcp_and_semQCP, fun L P q C hout hsz hcomp => ⟨?_, ?_⟩⟩
  · intro n
    obtain ⟨π, hπ⟩ := forallExpRes_qNandCircuit_linear_refutation (C n) (hout n)
    have h14 : 14 * (C n).gates.length ≤ 14 * P * (n + 2) ^ q := by
      calc 14 * (C n).gates.length ≤ 14 * (P * (n + 2) ^ q) := Nat.mul_le_mul_left 14 (hsz n)
        _ = 14 * P * (n + 2) ^ q := by ring
    exact ⟨π, by omega⟩
  · rintro ⟨A, k, π, hπsz, hπwt⟩
    let uZ : ∀ n : Nat, Fin (qNandCircuitPCNF (C n) (hout n)).qprefix.length := fun n =>
      ⟨n, by rw [qNandCircuitPCNF_qprefix_length]; omega⟩
    have huZ : ∀ n, (pcnfToQCP (qNandCircuitPCNF (C n) (hout n))).quant (uZ n) = .univ := by
      intro n
      dsimp only [pcnfToQCP, qNandCircuitPCNF, qNandCircuitPrefix, uZ]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    choose S hSwin hSC using fun n => semQCP_extracts_tc0_circuit (π n)
    choose T hTwf hTvc hTdep hTgl hTwt hTev using fun n => hSC n (uZ n) (huZ n)
    let K := max q k + 1
    let B := P + 2 * A + 3
    refine ⟨3, B, K, fun n => truncateTC0Inputs n (T n), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact (truncateTC0Inputs_spec n (T n) (hTwf n)).1
    · intro n; exact (truncateTC0Inputs_spec n (T n) (hTwf n)).2.1
    · intro n; rw [(truncateTC0Inputs_spec n (T n) (hTwf n)).2.2.1]; exact hTdep n
    · intro n
      rw [(truncateTC0Inputs_spec n (T n) (hTwf n)).2.2.2.1]
      have h1 := hTgl n
      have hlen_n := qNandCircuitPCNF_qprefix_length (C n) (hout n)
      have h2 := hsz n
      have h3 := hπsz n
      have hpow_q : (n + 2) ^ q ≤ (n + 2) ^ K :=
        Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
      have hpow_k : (n + 2) ^ k ≤ (n + 2) ^ K :=
        Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
      have hlin : 2 * n + 2 ≤ 3 * (n + 2) ^ K := by
        have h1K : n + 2 ≤ (n + 2) ^ K := by
          calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
        omega
      have hP : P * (n + 2) ^ q ≤ P * (n + 2) ^ K := Nat.mul_le_mul_left P hpow_q
      have hA : 2 * (A * (n + 2) ^ k) ≤ 2 * A * (n + 2) ^ K := by
        calc 2 * (A * (n + 2) ^ k) = 2 * A * (n + 2) ^ k := by ring
          _ ≤ 2 * A * (n + 2) ^ K := Nat.mul_le_mul_left _ hpow_k
      have hB : B * (n + 2) ^ K = P * (n + 2) ^ K + 2 * A * (n + 2) ^ K + 3 * (n + 2) ^ K := by
        dsimp only [B]; ring
      omega
    · intro n
      rw [(truncateTC0Inputs_spec n (T n) (hTwf n)).2.2.2.2.1]
      have h1 := hTwt n
      have h2 := hπwt n
      have hpow_k : (n + 2) ^ k ≤ (n + 2) ^ K :=
        Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
      have hge1 : 1 ≤ (n + 2) ^ K := Nat.pow_pos (by omega)
      have hmax : max 1 (extractSemQCPDL (uZ n) [] (π n).steps).maxAbsCoeff ≤
          max 1 (A * (n + 2) ^ k) := max_le_max_left 1 h2
      have hBge : A * (n + 2) ^ k ≤ B * (n + 2) ^ K :=
        Nat.mul_le_mul (by dsimp [B]; omega) hpow_k
      have h1B : 1 ≤ B * (n + 2) ^ K :=
        Nat.le_trans hge1 (Nat.le_mul_of_pos_left _ (by dsimp [B]; omega))
      exact Nat.le_trans h1 (Nat.le_trans hmax (max_le h1B hBge))
    · intro n w hw
      rw [(truncateTC0Inputs_spec n (T n) (hTwf n)).2.2.2.2.2 w hw, hTev n w,
        qNandCircuit_unique_winning_strategy (C n) (hout n) (S n) (hSwin n) w, hcomp n w hw]

/-! ## Section 2: Master `Q-PC(F) ↔ PDL` + `CP+∀red` / `semCP+∀red` & Four-Barrier Atlas -/

/-- **BHKS '24 Quantified Polynomial Calculus & Polynomial Decision List Atlas:**
Collects the complete Beyersdorff–Hoffmann–Kasche–Spachmann (*MFCS 2024*, LIPIcs 306,
https://doi.org/10.4230/LIPIcs.MFCS.2024.27 ) theorem suite:
1. Normal-form reduction and two-way polynomial/degree equivalence `Q-PC(F) ↔ PDL(F)` over every
   field `F` (`qpc_to_normal_form`, `qpc_equiv_pdl`).
2. Exponential size-degree tradeoffs `exp(Ω(k^2 / (d^3 n)))` for both `PDL` and `Q-PC(F)`
   (`pdl_size_degree_tradeoff`, `qpc_size_degree_tradeoff`).
3. Explicit exponential `Q-PC(F)` and `PDL` lower bounds on `Q-maj`, `sqm`, and subfields of `ℂ`
   for `Q-par` and `Q-mod_k`, plus the size-degree limitation separation between `disjConj` and
   `sqm` (`pdl_and_qpc_maj_exp_size_lb`, `pdl_sqm_deg_and_exp_size_lb`,
   `pdl_size_degree_method_limitation`, `qpc_par_and_modK_exp_size_lb_complex`).
4. Full Smolensky field-characteristic incomparability `Q-PC(F) ⋈_p Q-PC(G)` across distinct prime
   characteristics and finite vs. characteristic-`0` subfields of `ℂ`
   (`qpc_finite_field_char_incomparability`, `qpc_finite_vs_charZero_incomparability`,
   `bhks24_thm25_qpc_field_incomparability`).
5. Generalized bounded-alternation characterization `tree-Q-C-Frege ↔ C-UDL`
   (`treeQCFrege_equiv_cudl`). -/
theorem bhks24_qbf_poly_calculus_pdl_atlas :
    (type_of% @PNP.BHKS24QBFPolyCalculusPDL.qpc_to_normal_form) ∧
    (type_of% @PNP.BHKS24QBFPolyCalculusPDL.qpc_equiv_pdl) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.pdl_size_degree_tradeoff) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.qpc_size_degree_tradeoff) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.pdl_and_qpc_maj_exp_size_lb) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.pdl_sqm_deg_and_exp_size_lb) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.pdl_size_degree_method_limitation) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeCore.qpc_par_and_modK_exp_size_lb_complex) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeLB.qpc_finite_field_char_incomparability) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeLB.qpc_finite_vs_charZero_incomparability) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeLB.bhks24_thm25_qpc_field_incomparability) ∧
    (type_of% @PNP.QBFPolynomialCalculusDegreeLB.treeQCFrege_equiv_cudl) :=
  ⟨@PNP.BHKS24QBFPolyCalculusPDL.qpc_to_normal_form,
   @PNP.BHKS24QBFPolyCalculusPDL.qpc_equiv_pdl,
   @PNP.QBFPolynomialCalculusDegreeCore.pdl_size_degree_tradeoff,
   @PNP.QBFPolynomialCalculusDegreeCore.qpc_size_degree_tradeoff,
   @PNP.QBFPolynomialCalculusDegreeCore.pdl_and_qpc_maj_exp_size_lb,
   @PNP.QBFPolynomialCalculusDegreeCore.pdl_sqm_deg_and_exp_size_lb,
   @PNP.QBFPolynomialCalculusDegreeCore.pdl_size_degree_method_limitation,
   @PNP.QBFPolynomialCalculusDegreeCore.qpc_par_and_modK_exp_size_lb_complex,
   @PNP.QBFPolynomialCalculusDegreeLB.qpc_finite_field_char_incomparability,
   @PNP.QBFPolynomialCalculusDegreeLB.qpc_finite_vs_charZero_incomparability,
   @PNP.QBFPolynomialCalculusDegreeLB.bhks24_thm25_qpc_field_incomparability,
   @PNP.QBFPolynomialCalculusDegreeLB.treeQCFrege_equiv_cudl⟩

/-- **BCMS '16 Quantified Cutting Planes (`CP+∀red` & `semCP+∀red`) Atlas:**
Collects the complete Beyersdorff–Chew–Mahajan–Shukla (*FSTTCS 2016*, LIPIcs 65,
https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 ) theorem suite alongside the propositional Cutting
Planes and higher QBF Frege atlases:
1. Soundness, completeness, normal-form conversion, `TC⁰` strategy extraction, and conditional
   `⊈ TC⁰` lower bounds (`qcp_sound_and_complete`, `qcp_to_normal_form`, `semQCP_to_normal_form`,
   `semQCP_extracts_tc0_circuit`, `qcp_extracts_tc0_circuit`, `semQCP_and_qcp_conditional_tc0_lb`).
2. Exact propositional embedding, monotone real feasible interpolation, unconditional genuine-QBF
   `CliqueCoClique` exponential lower bounds `2 ^ Ω((n / log^2 n) ^ {1/6})`, and exponential
   separation of `semCP+∀red` from syntactic `CP+∀red` (`existCNFToQCP_equiv_pcnfToQCP_embed`,
   `semQCP_ineq_monotone_real_interpolation`, `qcp_ineq_monotone_real_interpolation`,
   `semQCP_cliqueCoClique_tight_exp_lb`, `qcp_cliqueCoClique_tight_exp_lb`,
   `semQCP_exponentially_separates_from_qcp`).
3. Proof-system hierarchy: `QU-Res / Q-Res ≤_p CP+∀red` with exponential `PHP` separation,
   `CliqueCoClique` witness and `Frege+∀red` exponential separation over `semCP+∀red` and
   `CP+∀red`, incomparability with `∀Exp+Res`, plus the propositional Cutting Planes threshold
   atlas and higher QBF Frege dichotomy atlas. -/
theorem bcms16_qbf_extended_cp_atlas :
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.qcp_sound_and_complete) ∧
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.qcp_to_normal_form) ∧
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.semQCP_to_normal_form) ∧
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.semQCP_extracts_tc0_circuit) ∧
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.qcp_extracts_tc0_circuit) ∧
    (type_of% @PNP.BCMS16QBFExtendedCPForallRed.semQCP_and_qcp_conditional_tc0_lb) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.existCNFToQCP_equiv_pcnfToQCP_embed) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_ineq_monotone_real_interpolation) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.qcp_ineq_monotone_real_interpolation) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_cliqueCoClique_tight_exp_lb) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.qcp_cliqueCoClique_tight_exp_lb) ∧
    (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_exponentially_separates_from_qcp) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qcp_p_simulates_quRes) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qcp_p_simulates_qRes) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qcp_exponentially_stronger_than_quRes_and_qRes) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.cliqueCoCliqueSplitQCP_in_class) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.cliqueCoCliquePCNF_tight_exp_lb) ∧
    (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qfrege_exponentially_separates_from_semQCP_and_qcp) ∧
    (type_of% @bcms16_thm18_cor21_forallExpRes_incomparability) ∧
    (type_of% @PNP.CuttingPlanesRobustnessAndThresholdAtlas.cutting_planes_robustness_and_threshold_atlas) ∧
    (type_of% @PNP.HigherQBFProofComplexityAtlas.higher_qbf_frege_dichotomy_grand_atlas) :=
  ⟨@PNP.BCMS16QBFExtendedCPForallRed.qcp_sound_and_complete,
   @PNP.BCMS16QBFExtendedCPForallRed.qcp_to_normal_form,
   @PNP.BCMS16QBFExtendedCPForallRed.semQCP_to_normal_form,
   @PNP.BCMS16QBFExtendedCPForallRed.semQCP_extracts_tc0_circuit,
   @PNP.BCMS16QBFExtendedCPForallRed.qcp_extracts_tc0_circuit,
   @PNP.BCMS16QBFExtendedCPForallRed.semQCP_and_qcp_conditional_tc0_lb,
   @PNP.BCMS16QBFCPMonotoneInterpolation.existCNFToQCP_equiv_pcnfToQCP_embed,
   @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_ineq_monotone_real_interpolation,
   @PNP.BCMS16QBFCPMonotoneInterpolation.qcp_ineq_monotone_real_interpolation,
   @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_cliqueCoClique_tight_exp_lb,
   @PNP.BCMS16QBFCPMonotoneInterpolation.qcp_cliqueCoClique_tight_exp_lb,
   @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_exponentially_separates_from_qcp,
   @PNP.BCMS16QBFCPHierarchySeparations.qcp_p_simulates_quRes,
   @PNP.BCMS16QBFCPHierarchySeparations.qcp_p_simulates_qRes,
   @PNP.BCMS16QBFCPHierarchySeparations.qcp_exponentially_stronger_than_quRes_and_qRes,
   @PNP.BCMS16QBFCPHierarchySeparations.cliqueCoCliqueSplitQCP_in_class,
   @PNP.BCMS16QBFCPHierarchySeparations.cliqueCoCliquePCNF_tight_exp_lb,
   @PNP.BCMS16QBFCPHierarchySeparations.qfrege_exponentially_separates_from_semQCP_and_qcp,
   @bcms16_thm18_cor21_forallExpRes_incomparability,
   @PNP.CuttingPlanesRobustnessAndThresholdAtlas.cutting_planes_robustness_and_threshold_atlas,
   @PNP.HigherQBFProofComplexityAtlas.higher_qbf_frege_dichotomy_grand_atlas⟩

/-- **Algebraic vs. Semi-Algebraic QBF Proof-Complexity Structural Contrast:**
Places the two quantified non-Frege paradigms directly side by side:
1. **Field-sensitive algebraic `Q-PC(F)` (`BHKS '24`):** governed by polynomial decision lists
   `PDL(F)` with an exponential size-degree tradeoff `exp(Ω(k^2 / (d^3 n)))`, rendering
   `Q-PC(F)` and `Q-PC(G)` pairwise `p`-incomparable across distinct prime characteristics and
   between finite fields and characteristic-`0` subfields of `ℂ`.
2. **Characteristic-free integer semi-algebraic `CP+∀red` / `semCP+∀red` (`BCMS '16`):** governed
   by depth-`≤ 3` `TC⁰` threshold decision-list strategy extraction and monotone real feasible
   interpolation, yielding unconditional genuine-QBF exponential lower bounds on `CliqueCoClique`,
   a strict exponential semantic-vs-syntactic gap, exponential superiority over `QU-Res` / `Q-Res`,
   incomparability with `∀Exp+Res`, and exponential separation below `Frege+∀red`. -/
theorem algebraic_vs_semialgebraic_qbf_contrast :
    ((type_of% @PNP.BHKS24QBFPolyCalculusPDL.qpc_equiv_pdl) ∧
     (type_of% @PNP.QBFPolynomialCalculusDegreeCore.qpc_size_degree_tradeoff) ∧
     (type_of% @PNP.QBFPolynomialCalculusDegreeLB.bhks24_thm25_qpc_field_incomparability)) ∧
    ((type_of% @PNP.BCMS16QBFExtendedCPForallRed.semQCP_extracts_tc0_circuit) ∧
     (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_ineq_monotone_real_interpolation) ∧
     (type_of% @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_exponentially_separates_from_qcp) ∧
     (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qcp_exponentially_stronger_than_quRes_and_qRes) ∧
     (type_of% @PNP.BCMS16QBFCPHierarchySeparations.qfrege_exponentially_separates_from_semQCP_and_qcp) ∧
     (type_of% @bcms16_thm18_cor21_forallExpRes_incomparability)) :=
  ⟨⟨@PNP.BHKS24QBFPolyCalculusPDL.qpc_equiv_pdl,
    @PNP.QBFPolynomialCalculusDegreeCore.qpc_size_degree_tradeoff,
    @PNP.QBFPolynomialCalculusDegreeLB.bhks24_thm25_qpc_field_incomparability⟩,
   ⟨@PNP.BCMS16QBFExtendedCPForallRed.semQCP_extracts_tc0_circuit,
    @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_ineq_monotone_real_interpolation,
    @PNP.BCMS16QBFCPMonotoneInterpolation.semQCP_exponentially_separates_from_qcp,
    @PNP.BCMS16QBFCPHierarchySeparations.qcp_exponentially_stronger_than_quRes_and_qRes,
    @PNP.BCMS16QBFCPHierarchySeparations.qfrege_exponentially_separates_from_semQCP_and_qcp,
    @bcms16_thm18_cor21_forallExpRes_incomparability⟩⟩

/-- **Peano-Free Four-Barrier Fence for Quantified Algebraic & Cutting-Planes Proof Complexity:**
Pairs the relativization/algebrization synthesis, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰` / `VNC¹` bounded-arithmetic unprovability and witnessing contrast, and choice-free
constructive separations with zero Peano consistency assumption. -/
theorem qbf_algebraic_cp_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Peano-Free Master Atlas (`qbf_poly_calculus_and_extended_cp_peano_free_master_atlas`):**
Unites the entire `BHKS '24` quantified polynomial calculus (`Q-PC(F) ↔ PDL`), `BCMS '16`
quantified Cutting Planes (`CP+∀red` and `semCP+∀red`), algebraic-vs-semi-algebraic contrast, and
four-barrier Peano-free fence without any Peano consistency assumption. -/
theorem qbf_poly_calculus_and_extended_cp_peano_free_master_atlas :
    (type_of% @bhks24_qbf_poly_calculus_pdl_atlas) ∧
    (type_of% @bcms16_qbf_extended_cp_atlas) ∧
    (type_of% @algebraic_vs_semialgebraic_qbf_contrast) ∧
    (type_of% @qbf_algebraic_cp_four_barriers_peano_free) :=
  ⟨@bhks24_qbf_poly_calculus_pdl_atlas,
   @bcms16_qbf_extended_cp_atlas,
   @algebraic_vs_semialgebraic_qbf_contrast,
   @qbf_algebraic_cp_four_barriers_peano_free⟩

/-- **Isolated Peano-Conditional Grand Capstone:**
The sole theorem in the quantified algebraic and Cutting-Planes suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the full four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem qbf_poly_calculus_and_extended_cp_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @qbf_poly_calculus_and_extended_cp_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@qbf_poly_calculus_and_extended_cp_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.QBFPolyCalculusAndExtendedCPAtlas
