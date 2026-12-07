/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BranchAndCutSlabGeometryCore

/-!
# Dadush–Tiwari / FGIPRTW Quasipolynomial Simulation of Bounded-Coefficient `SP` by `CP` & Tseitin

Proves the Dadush–Tiwari (*IPCO 2020* / *CCC 2020*) and Fleming–Göös–Impagliazzo–Pitassi–Robere–
Tan–Wigderson (*CCC 2021*, `doi:10.4230/LIPIcs.CCC.2021.6`) quasipolynomial simulation of
bounded-coefficient Stabbing Planes (`SP*` / `SP_W`) and Branch-and-Cut by Cutting Planes (`CP`),
together with its landmark consequence: **unconditional quasipolynomial Cutting Planes refutations
of Tseitin formulas and general unsatisfiable bounded-width `𝔽_2` linear systems**!

1. **Discrete Level-Sweep Gadgets & Step Remapping (`Section 1`):**
   - Defines `remapCPStep` to replay Cutting Planes cut steps across an arbitrary trace-embedding
     `CtxMapped prev ctx ctxMap`.
   - Proves symmetric downward (`cpSweepDown`) and upward (`cpSweepUp`) discrete integer
     level-sweep theorems iterating `cp_deduction_step` across at most `lineqL1Norm q ≤ W * n`
     hyperplane levels, deriving `negSlab q` (or `q`) from box bounds without any rounding loss.

2. **Simultaneous Heavy-Light & Depth-Bounded Compiler (`Section 2`):**
   - Compiles any valid `BranchAndCutTree` (and cut-free `StabbingPlanesTree`) with query `L_1`
     bound `M` into a `CPDeriv cnf prev (cpContraIneq n)` by sweeping the strictly smaller child
     (`l.leaves ≤ r.leaves` vs `r.leaves < l.leaves`) and recursing once into the larger child.
   - Because the smaller child has at most half the leaves (`Nat.log 2 small.leaves + 1 ≤
     Nat.log 2 t.leaves`) AND strictly smaller depth (`small.branchDepth + 1 ≤ t.branchDepth`), the
     exact same compiler simultaneously satisfies BOTH:
     - **Quasipolynomial leaf-balancing bound:** `O((F + M·L) · (3(M+1))^{log₂ L})`, and
     - **Sharp depth-`d` bound:** `O((F + M·L) · (3(M+1))^d)`.
   - Handles the degenerate `n = 0` case constructively via `cpProof_of_zero_vars_unsat`.

3. **Headline Simulation Theorems (`Section 3`):**
   - `branchAndCut_to_cp_exact` and `spStar_to_cp_exact`: simultaneous `min depth (log₂ leaves)`
     bounds for Branch-and-Cut and bounded-coefficient Stabbing Planes.
   - `spStar_quasipoly_simulated_by_cp`: explicit quasipolynomial `CP` size bound
     `(S + 2) · (20 (W n + n + 2))^{log₂ L + 1}` for any `SP` refutation of max query coeff `≤ W`.
   - `spStar_depth_simulated_by_cp` and `spStar_const_depth_poly_simulated_by_cp`: polynomial `CP`
     simulation whenever `spDepth π = O(1)` and quasipolynomial whenever `spDepth π = O(log n)`.
   - Defines `qpBound` and `QPSimulates`, proving `cp_quasipoly_simulates_unarySP`
     (`QPSimulates cuttingPlanesSystem unarySPSystem`, explicit `c = 4` across all `n, cnf, π`)
     and `psimulates_to_qpSimulates`.

4. **Quasipolynomial `CP` Upper Bounds for Tseitin Formulas & `𝔽_2` Linear Systems (`Section 4`):**
   - `cp_tseitin_quasipoly_ub`: compiles `StabbingPlanesTseitinAndPHP.sp_refutes_tseitin_quasipoly`
     into an unconditional quasipolynomial `CPProof (tseitinCNF G charge)` for every odd-charged
     bounded-degree multigraph `(G, charge)`.
   - `cp_gridTseitin_quasipoly_ub`: explicit `2 ^ (6000000 * (t + 1) ^ 4)` Cutting Planes refutation
     of `gridTseitinCNF (64 * 2 ^ t)`, contrasting exponentially with the `2 ^ (2 ^ (2 * t))`
     `DAGRes` lower bound (`gridTseitin_dag_resolution_lower_bound`).
   - `cp_f2_linear_system_quasipoly_ub`: direct `SP*` refutation (`spQueryL1Max ≤ max 1 (k · D)`)
     and compiled quasipolynomial `CPProof` for any bounded-width unsatisfiable `𝔽_2` parity system
     witnessed by an odd-sum equation subset.

## References

- Daniel Dadush and Samarth Tiwari, *On the Complexity of Branching Proofs*, IPCO 2020 /
  *On the Proof Complexity of Stabbing Planes*, CCC 2020.
- Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, and
  Avi Wigderson, *On the Power and Limitations of Branch and Cut*, 36th Computational Complexity
  Conference (CCC 2021), LIPIcs vol. 200, Art. 6, pp. 6:1–6:30, 2021
  (`doi:10.4230/LIPIcs.CCC.2021.6`).
- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere, *Stabbing Planes*, ITCS 2018 / J. ACM 69(5), 2022.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGIPRTWStabbingToCuttingPlanesSim

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.PudlakRealMonotoneCore
open PNP.StabbingPlanes
open PNP.CuttingPlanesFixedDivisorCore
open PNP.BranchAndCutSlabGeometryCore
open PNP.TC0Frege
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Step Remapping & Discrete Level-Sweep Gadgets (`cpSweepDown`, `cpSweepUp`) -/

/-- Remap index references inside a `CPStep n` along `ctxMap`. -/
def remapCPStep {n : Nat} (ctxMap : List Nat) : CPStep n → CPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add (ctxMap.getD i 0) (ctxMap.getD j 0)
  | .scale k i => .scale k (ctxMap.getD i 0)
  | .div d i => .div d (ctxMap.getD i 0)

/-- A valid `CPStep` against `(cnf, ctx)` remaps to a valid `CPStep` against `(cnf, prev)`
producing the exact same inequality whenever `CtxMapped prev ctx ctxMap`. -/
theorem remapCPStep_spec {n : Nat} {cnf : CNF n} {prev ctx : List (CPLineq n)}
    {ctxMap : List Nat} (hmap : CtxMapped prev ctx ctxMap) {s : CPStep n}
    (hs : s.isValid cnf ctx = true) :
    (remapCPStep ctxMap s).isValid cnf prev = true ∧
    (remapCPStep ctxMap s).ineq prev = s.ineq ctx := by
  cases s with
  | axiomNonneg v => exact ⟨rfl, rfl⟩
  | axiomUpper v => exact ⟨rfl, rfl⟩
  | axiomClause c => exact ⟨hs, rfl⟩
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hi_lt, hi_eq⟩ := hmap.2 i hs.1
      obtain ⟨hj_lt, hj_eq⟩ := hmap.2 j hs.2
      refine ⟨by simp only [remapCPStep, CPStep.isValid, decide_eq_true hi_lt,
        decide_eq_true hj_lt, Bool.and_self], ?_⟩
      dsimp only [remapCPStep, CPStep.ineq]
      rw [hi_eq, hj_eq]
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq] at hs
      obtain ⟨hi_lt, hi_eq⟩ := hmap.2 i hs
      refine ⟨by simp only [remapCPStep, CPStep.isValid, decide_eq_true hi_lt], ?_⟩
      dsimp only [remapCPStep, CPStep.ineq]
      rw [hi_eq]
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      obtain ⟨hi_lt, hi_eq⟩ := hmap.2 i hs.1.1
      refine ⟨?_, ?_⟩
      · simp only [remapCPStep, CPStep.isValid, Bool.and_eq_true, decide_eq_true hi_lt,
          decide_eq_true hs.1.2, List.all_eq_true, beq_iff_eq, true_and]
        intro v hv
        rw [hi_eq]
        exact hs.2 v hv
      · dsimp only [remapCPStep, CPStep.ineq]
        rw [hi_eq]

/-- Downward integer level sweep (`cpSweepDown`): given `⟨-a, -cTop⟩` already derived in `prev`
and a refuter `refuteQ` that refutes `ctx ++ [q]` in `≤ S_sub` steps from any `CtxMapped` trace,
sweeps `k` integer levels downward (`c = cTop, cTop - 1, ..., cTop - k + 1`, all `≥ q.rhs`) to
derive `⟨-a, -(cTop - k)⟩` in `≤ k * (3 * S_sub + 17)` `CP` steps. -/
theorem cpSweepDown {n : Nat} (hn : 0 < n) {cnf : CNF n} {ctx : List (CPLineq n)}
    {ctxMap : List Nat} (q : CPLineq n) (S_sub : Nat)
    (refuteQ : ∀ (prev' : List (CPLineq n)) (idxQ : Nat),
      CtxMapped prev' (ctx ++ [q]) (ctxMap ++ [idxQ]) →
      ∃ d : CPDeriv cnf prev' (cpContraIneq n), d.steps.length ≤ S_sub) :
    ∀ (k : Nat) (cTop : Int) (prev : List (CPLineq n)) (idxTop : Nat),
      CtxMapped prev ctx ctxMap →
      idxTop < prev.length →
      prev.getD idxTop (.zero n) = ⟨fun v => -q.coeffs v, -cTop⟩ →
      q.rhs ≤ cTop - (k : Int) + 1 →
      ∃ d : CPDeriv cnf prev ⟨fun v => -q.coeffs v, -(cTop - (k : Int))⟩,
        d.steps.length ≤ k * (3 * S_sub + 17) := by
  intro k
  induction k with
  | zero =>
      intro cTop prev idxTop _ hidx htop _
      refine ⟨(CPDeriv.ofIndex idxTop hidx).cast ?_, by simp [CPDeriv.cast, CPDeriv.ofIndex]⟩
      rw [htop]
      apply cplineq_ext
      · intro _; rfl
      · dsimp only; omega
  | succ k ih =>
      intro cTop prev idxTop hmap hidx htop hge
      let qC : CPLineq n := ⟨q.coeffs, cTop⟩
      have hneg_eq : prev.getD idxTop (.zero n) = negEq qC := htop
      let prevC := prev ++ [qC]
      have hlast_lt : prev.length < prevC.length := by
        dsimp only [prevC]; rw [List.length_append, List.length_singleton]; omega
      have hlast_eq : prevC.getD prev.length (.zero n) = qC := by
        dsimp only [prevC]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hq_le_c : q.rhs ≤ (prevC.getD prev.length (.zero n)).rhs := by
        rw [hlast_eq]; dsimp only [qC]; push_cast at hge; omega
      let dW := cpDerivWeakenRhs hn cnf prevC prev.length hlast_lt q.rhs hq_le_c
      have hdW_len : dW.steps.length ≤ 5 :=
        cpDerivWeakenRhs_len hn cnf prevC prev.length hlast_lt q.rhs hq_le_c
      let prevW := cpRun prevC dW.steps
      have hmap_prevC : CtxMapped prevC ctx ctxMap := by
        refine ⟨hmap.1, fun i hi => ?_⟩
        obtain ⟨hlt, heq⟩ := hmap.2 i hi
        refine ⟨by dsimp only [prevC]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
        dsimp only [prevC]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
          heq]
      have hmapW_base : CtxMapped prevW ctx ctxMap := hmap_prevC.mono_cpRun dW.steps
      have hq_at_W : prevW.getD dW.targetIdx (.zero n) = q := by
        dsimp only [prevW]
        rw [dW.target_eq]
        apply cplineq_ext
        · intro v; rw [hlast_eq]
        · rfl
      have hmapW : CtxMapped prevW (ctx ++ [q]) (ctxMap ++ [dW.targetIdx]) :=
        hmapW_base.snoc q dW.targetIdx dW.target_lt hq_at_W
      obtain ⟨dSub, hdSub_len⟩ := refuteQ prevW dW.targetIdx hmapW
      let dCond : CPDeriv cnf (prev ++ [qC]) (cpContraIneq n) := dW.bind dSub
      have hdCond_len : dCond.steps.length ≤ S_sub + 5 := by
        dsimp only [dCond, CPDeriv.bind]; rw [List.length_append]; omega
      obtain ⟨dStep, hdStep_len⟩ := cp_deduction_step prev qC idxTop hidx hneg_eq dCond
      let prev1 := cpRun prev dStep.steps
      have hmap1 : CtxMapped prev1 ctx ctxMap := hmap.mono_cpRun dStep.steps
      have htop1 : prev1.getD dStep.targetIdx (.zero n) =
          ⟨fun v => -q.coeffs v, -(cTop - 1)⟩ := by
        dsimp only [prev1]
        rw [dStep.target_eq]
        apply cplineq_ext
        · intro _; rfl
        · dsimp only [negSlab, qC]; omega
      have hge1 : q.rhs ≤ (cTop - 1) - (k : Int) + 1 := by
        push_cast at hge; omega
      obtain ⟨dRest, hdRest_len⟩ :=
        ih (cTop - 1) prev1 dStep.targetIdx hmap1 dStep.target_lt htop1 hge1
      refine ⟨(dStep.bind dRest).cast ?_, ?_⟩
      · apply cplineq_ext
        · intro _; rfl
        · dsimp only; push_cast; omega
      · dsimp only [CPDeriv.cast, CPDeriv.bind]
        rw [List.length_append, Nat.succ_mul]
        omega

/-- Upward integer level sweep (`cpSweepUp`): given `⟨a, cBot⟩` already derived in `prev` and a
refuter `refuteNegQ` that refutes `ctx ++ [negSlab q]` in `≤ S_sub` steps from any `CtxMapped`
trace, sweeps `k` integer levels upward (`c = cBot, cBot + 1, ..., cBot + k - 1`, all `≤ q.rhs - 1`)
to derive `⟨a, cBot + k⟩` in `≤ k * (3 * S_sub + 17)` `CP` steps. -/
theorem cpSweepUp {n : Nat} (hn : 0 < n) {cnf : CNF n} {ctx : List (CPLineq n)}
    {ctxMap : List Nat} (q : CPLineq n) (S_sub : Nat)
    (refuteNegQ : ∀ (prev' : List (CPLineq n)) (idxNQ : Nat),
      CtxMapped prev' (ctx ++ [negSlab q]) (ctxMap ++ [idxNQ]) →
      ∃ d : CPDeriv cnf prev' (cpContraIneq n), d.steps.length ≤ S_sub) :
    ∀ (k : Nat) (cBot : Int) (prev : List (CPLineq n)) (idxBot : Nat),
      CtxMapped prev ctx ctxMap →
      idxBot < prev.length →
      prev.getD idxBot (.zero n) = ⟨q.coeffs, cBot⟩ →
      cBot + (k : Int) ≤ q.rhs →
      ∃ d : CPDeriv cnf prev ⟨q.coeffs, cBot + (k : Int)⟩,
        d.steps.length ≤ k * (3 * S_sub + 17) := by
  intro k
  induction k with
  | zero =>
      intro cBot prev idxBot _ hidx hbot _
      refine ⟨(CPDeriv.ofIndex idxBot hidx).cast ?_, by simp [CPDeriv.cast, CPDeriv.ofIndex]⟩
      rw [hbot]
      apply cplineq_ext
      · intro _; rfl
      · dsimp only; omega
  | succ k ih =>
      intro cBot prev idxBot hmap hidx hbot hle
      let qC : CPLineq n := ⟨fun v => -q.coeffs v, -cBot⟩
      have hneg_eq : prev.getD idxBot (.zero n) = negEq qC := by
        rw [hbot]
        apply cplineq_ext
        · intro v; dsimp only [negEq, qC]; omega
        · dsimp only [negEq, qC]; omega
      let prevC := prev ++ [qC]
      have hlast_lt : prev.length < prevC.length := by
        dsimp only [prevC]; rw [List.length_append, List.length_singleton]; omega
      have hlast_eq : prevC.getD prev.length (.zero n) = qC := by
        dsimp only [prevC]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hnq_le_c : (negSlab q).rhs ≤ (prevC.getD prev.length (.zero n)).rhs := by
        rw [hlast_eq]; dsimp only [negSlab, qC]; push_cast at hle; omega
      let dW := cpDerivWeakenRhs hn cnf prevC prev.length hlast_lt (negSlab q).rhs hnq_le_c
      have hdW_len : dW.steps.length ≤ 5 :=
        cpDerivWeakenRhs_len hn cnf prevC prev.length hlast_lt (negSlab q).rhs hnq_le_c
      let prevW := cpRun prevC dW.steps
      have hmap_prevC : CtxMapped prevC ctx ctxMap := by
        refine ⟨hmap.1, fun i hi => ?_⟩
        obtain ⟨hlt, heq⟩ := hmap.2 i hi
        refine ⟨by dsimp only [prevC]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
        dsimp only [prevC]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
          heq]
      have hmapW_base : CtxMapped prevW ctx ctxMap := hmap_prevC.mono_cpRun dW.steps
      have hnq_at_W : prevW.getD dW.targetIdx (.zero n) = negSlab q := by
        dsimp only [prevW]
        rw [dW.target_eq]
        apply cplineq_ext
        · intro v; rw [hlast_eq]; rfl
        · rfl
      have hmapW : CtxMapped prevW (ctx ++ [negSlab q]) (ctxMap ++ [dW.targetIdx]) :=
        hmapW_base.snoc (negSlab q) dW.targetIdx dW.target_lt hnq_at_W
      obtain ⟨dSub, hdSub_len⟩ := refuteNegQ prevW dW.targetIdx hmapW
      let dCond : CPDeriv cnf (prev ++ [qC]) (cpContraIneq n) := dW.bind dSub
      have hdCond_len : dCond.steps.length ≤ S_sub + 5 := by
        dsimp only [dCond, CPDeriv.bind]; rw [List.length_append]; omega
      obtain ⟨dStep, hdStep_len⟩ := cp_deduction_step prev qC idxBot hidx hneg_eq dCond
      let prev1 := cpRun prev dStep.steps
      have hmap1 : CtxMapped prev1 ctx ctxMap := hmap.mono_cpRun dStep.steps
      have hbot1 : prev1.getD dStep.targetIdx (.zero n) = ⟨q.coeffs, cBot + 1⟩ := by
        dsimp only [prev1]
        rw [dStep.target_eq]
        apply cplineq_ext
        · intro v; dsimp only [negSlab, qC]; omega
        · dsimp only [negSlab, qC]; omega
      have hle1 : (cBot + 1) + (k : Int) ≤ q.rhs := by
        push_cast at hle; omega
      obtain ⟨dRest, hdRest_len⟩ :=
        ih (cBot + 1) prev1 dStep.targetIdx hmap1 dStep.target_lt hbot1 hle1
      refine ⟨(dStep.bind dRest).cast ?_, ?_⟩
      · apply cplineq_ext
        · intro _; rfl
        · dsimp only; push_cast; omega
      · dsimp only [CPDeriv.cast, CPDeriv.bind]
        rw [List.length_append, Nat.succ_mul]
        omega

/-! ## Section 2: Simultaneous Heavy-Light & Depth-Bounded Compiler (`bcTreeToCP`) -/

/-- Branching base factor `3 * (M + 1)` for simulating a query with `L_1` norm `≤ M`. -/
def bcSimBase (M : Nat) : Nat := 3 * (M + 1)

/-- Additive per-node overhead offset `17 * (M + 1) + 3 * n + 10`. -/
def bcSimOffset (n M : Nat) : Nat := 17 * (M + 1) + 3 * n + 10

/-- Linear tree potential `3 * totalFarkasTerms + cutCount + (bcSimOffset n M + 3) * leaves`
that is strictly additive across `.branch` nodes and increments by `1` across `.cut` nodes. -/
def bcSimPotential (n M : Nat) (t : BranchAndCutTree n) : Nat :=
  3 * t.totalFarkasTerms + t.cutCount + (bcSimOffset n M + 3) * t.leaves

private theorem nat_log2_double_le {a b : Nat} (ha : 1 ≤ a) (hle : 2 * a ≤ b) :
    Nat.log 2 a + 1 ≤ Nat.log 2 b := by
  have hb : b ≠ 0 := by omega
  rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) hb, Nat.pow_succ, Nat.mul_comm]
  have hp : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem bcSim_heavy_light_combine {n M : Nat} (l r : BranchAndCutTree n)
    (hl_le_r : l.leaves ≤ r.leaves) (costL costR steps : Nat)
    (hL : costL + bcSimOffset n M ≤
      bcSimPotential n M l * (bcSimBase M) ^ (min l.branchDepth (Nat.log 2 l.leaves)))
    (hR : costR + bcSimOffset n M ≤
      bcSimPotential n M r * (bcSimBase M) ^ (min r.branchDepth (Nat.log 2 r.leaves)))
    (hsteps : steps ≤ bcSimBase M * costL + costR + bcSimOffset n M) :
    steps + bcSimOffset n M ≤
      (bcSimPotential n M l + bcSimPotential n M r) *
        (bcSimBase M) ^ (min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves))) := by
  set B := bcSimBase M
  set A := bcSimOffset n M
  have hB3 : 3 ≤ B := by dsimp only [B, bcSimBase]; omega
  have hB1 : 1 ≤ B := by omega
  have hcomb : steps + A ≤ B * (costL + A) + (costR + A) := by
    rw [Nat.mul_add]
    have h2A : 2 * A ≤ B * A + A := by
      have : A ≤ B * A := Nat.le_mul_of_pos_left A (by omega)
      omega
    omega
  have hl_pos : 1 ≤ l.leaves := l.leaves_pos
  have heL : min l.branchDepth (Nat.log 2 l.leaves) + 1 ≤
      min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves)) := by
    have hlog : Nat.log 2 l.leaves + 1 ≤ Nat.log 2 (l.leaves + r.leaves) :=
      nat_log2_double_le hl_pos (by omega)
    omega
  have heR : min r.branchDepth (Nat.log 2 r.leaves) ≤
      min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves)) := by
    have hlog : Nat.log 2 r.leaves ≤ Nat.log 2 (l.leaves + r.leaves) :=
      Nat.log_mono_right (by omega)
    omega
  set eT := min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves))
  have htermL : B * (costL + A) ≤ bcSimPotential n M l * B ^ eT := by
    have h1 := Nat.mul_le_mul_left B hL
    have h2 : B * (bcSimPotential n M l * B ^ min l.branchDepth (Nat.log 2 l.leaves)) =
        bcSimPotential n M l * B ^ (min l.branchDepth (Nat.log 2 l.leaves) + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm B (B ^ _)]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 heL))
  have htermR : costR + A ≤ bcSimPotential n M r * B ^ eT :=
    Nat.le_trans hR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 heR))
  rw [Nat.add_mul]
  exact Nat.le_trans hcomb (Nat.add_le_add htermL htermR)

/-- **Core Heavy-Light & Depth-Bounded Compiler (`bcTreeToCP`):**
Compiles any valid `BranchAndCutTree n` (`0 < n`, `t.queryL1Max ≤ M`) into a Cutting Planes
refutation `CPDeriv cnf prev (cpContraIneq n)` simultaneously achieving BOTH the quasipolynomial
leaf-balanced bound `O(Ψ(t) · (3(M+1))^{log₂ L})` and the sharp depth-`d` bound
`O(Ψ(t) · (3(M+1))^d)`. -/
theorem bcTreeToCP {n : Nat} (hn : 0 < n) (cnf : CNF n) (M : Nat) :
    ∀ (t : BranchAndCutTree n) (ctx : List (CPLineq n)) (prev : List (CPLineq n))
      (ctxMap : List Nat),
      t.isValid cnf ctx = true →
      t.queryL1Max ≤ M →
      CtxMapped prev ctx ctxMap →
      ∃ d : CPDeriv cnf prev (cpContraIneq n),
        d.steps.length + bcSimOffset n M ≤
          bcSimPotential n M t *
            (bcSimBase M) ^ (min t.branchDepth (Nat.log 2 t.leaves)) := by
  intro t
  induction t with
  | leaf cert =>
      intro ctx prev ctxMap hv _ hmap
      obtain ⟨d, hlen⟩ := cpDerivFarkasCert hn cnf prev ctx ctxMap hmap cert hv
      refine ⟨d, ?_⟩
      dsimp only [BranchAndCutTree.branchDepth, BranchAndCutTree.leaves, bcSimPotential,
        BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount]
      simp only [Nat.zero_min, Nat.pow_zero, Nat.mul_one]
      omega
  | cut s next ih =>
      intro ctx prev ctxMap hv hM hmap
      have hv' : s.isValid cnf ctx = true ∧ next.isValid cnf (ctx ++ [s.ineq ctx]) = true := by
        simpa only [BranchAndCutTree.isValid, Bool.and_eq_true] using hv
      have ⟨hs_val, hs_eq⟩ := remapCPStep_spec hmap hv'.1
      let d1 := CPDeriv.pushStep (cnf := cnf) prev (remapCPStep ctxMap s) hs_val
      let prev1 := cpRun prev d1.steps
      have hmap1 : CtxMapped prev1 (ctx ++ [s.ineq ctx]) (ctxMap ++ [d1.targetIdx]) :=
        (hmap.mono_cpRun d1.steps).snoc (s.ineq ctx) d1.targetIdx d1.target_lt
          (by rw [d1.target_eq, hs_eq])
      obtain ⟨d2, hlen2⟩ := ih (ctx ++ [s.ineq ctx]) prev1 (ctxMap ++ [d1.targetIdx]) hv'.2 hM hmap1
      refine ⟨d1.bind d2, ?_⟩
      dsimp only [CPDeriv.bind, BranchAndCutTree.branchDepth, BranchAndCutTree.leaves,
        bcSimPotential, BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount]
      have hlen1 : d1.steps.length = 1 := rfl
      rw [List.length_append, hlen1]
      have hpow_pos : 1 ≤ (bcSimBase M) ^ (min next.branchDepth (Nat.log 2 next.leaves)) :=
        Nat.pow_pos (by dsimp only [bcSimBase]; omega)
      have hpot : 3 * next.totalFarkasTerms + (1 + next.cutCount) +
          (bcSimOffset n M + 3) * next.leaves = bcSimPotential n M next + 1 := by
        dsimp only [bcSimPotential]; omega
      rw [hpot, Nat.add_mul, Nat.one_mul]
      omega
  | branch q l r ihl ihr =>
      intro ctx prev ctxMap hv hM hmap
      have hv' : l.isValid cnf (ctx ++ [q]) = true ∧
          r.isValid cnf (ctx ++ [negSlab q]) = true := by
        simpa only [BranchAndCutTree.isValid, Bool.and_eq_true] using hv
      dsimp only [BranchAndCutTree.queryL1Max] at hM
      have hqM : lineqL1Norm q ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
      have hlM : l.queryL1Max ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hM
      have hrM : r.queryL1Max ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hM
      have hpot_split : bcSimPotential n M (.branch q l r) =
          bcSimPotential n M l + bcSimPotential n M r := by
        dsimp only [bcSimPotential, BranchAndCutTree.totalFarkasTerms, BranchAndCutTree.cutCount,
          BranchAndCutTree.leaves]
        rw [Nat.mul_add, Nat.mul_add]; omega
      have hsum_q : lineqPosSum q + lineqNegSum q = lineqL1Norm q :=
        lineqPosSum_add_negSum_eq_l1Norm q
      have hpos_eq : lineqPosSum ⟨q.coeffs, 0⟩ = lineqPosSum q := rfl
      have hneg_eq : lineqNegSum ⟨q.coeffs, 0⟩ = lineqNegSum q := rfl
      by_cases hhi : (lineqPosSum q : Int) < q.rhs
      · let dBox := cpDerivBoxUpper hn cnf prev q.coeffs
        have hdBox_len : dBox.steps.length = 3 * n + 2 := cpDerivBoxUpper_len hn cnf prev q.coeffs
        let prev1 := cpRun prev dBox.steps
        have hle_rhs : (negSlab q).rhs ≤ (prev1.getD dBox.targetIdx (.zero n)).rhs := by
          dsimp only [prev1]; rw [dBox.target_eq]; dsimp only [negSlab]; rw [hpos_eq]; omega
        let dW := cpDerivWeakenRhs hn cnf prev1 dBox.targetIdx dBox.target_lt (negSlab q).rhs
          hle_rhs
        have hdW_len : dW.steps.length ≤ 5 :=
          cpDerivWeakenRhs_len hn cnf prev1 dBox.targetIdx dBox.target_lt (negSlab q).rhs hle_rhs
        let dPrep := dBox.bind dW
        let prev2 := cpRun prev dPrep.steps
        have hnq_eq : prev2.getD dPrep.targetIdx (.zero n) = negSlab q := by
          dsimp only [prev2, dPrep, CPDeriv.bind]
          rw [cpRun_append, dW.target_eq]
          apply cplineq_ext
          · intro v; dsimp only [prev1]; rw [dBox.target_eq]; rfl
          · rfl
        have hmap2 : CtxMapped prev2 (ctx ++ [negSlab q]) (ctxMap ++ [dPrep.targetIdx]) :=
          (hmap.mono_cpRun dPrep.steps).snoc (negSlab q) dPrep.targetIdx dPrep.target_lt hnq_eq
        obtain ⟨dR, hlenR⟩ := ihr (ctx ++ [negSlab q]) prev2 (ctxMap ++ [dPrep.targetIdx])
          hv'.2 hrM hmap2
        refine ⟨dPrep.bind dR, ?_⟩
        rw [hpot_split]
        dsimp only [dPrep, CPDeriv.bind, BranchAndCutTree.branchDepth, BranchAndCutTree.leaves]
        rw [List.length_append, List.length_append, hdBox_len]
        have hB1 : 1 ≤ bcSimBase M := by dsimp only [bcSimBase]; omega
        have heR : min r.branchDepth (Nat.log 2 r.leaves) ≤
            min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves)) := by
          have := Nat.log_mono_right (b := 2) (show r.leaves ≤ l.leaves + r.leaves by omega)
          omega
        have hR' : dR.steps.length + bcSimOffset n M ≤
            bcSimPotential n M r *
              (bcSimBase M) ^ min (1 + max l.branchDepth r.branchDepth)
                (Nat.log 2 (l.leaves + r.leaves)) :=
          Nat.le_trans hlenR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 heR))
        have hL_ge : 3 * n + 7 ≤ bcSimPotential n M l := by
          have hl1 := l.leaves_pos
          have hmul : bcSimOffset n M + 3 ≤ (bcSimOffset n M + 3) * l.leaves :=
            Nat.le_mul_of_pos_right _ hl1
          dsimp only [bcSimPotential, bcSimOffset] at hmul ⊢; omega
        have hL' : 3 * n + 7 ≤ bcSimPotential n M l *
            (bcSimBase M) ^ min (1 + max l.branchDepth r.branchDepth)
              (Nat.log 2 (l.leaves + r.leaves)) :=
          Nat.le_trans hL_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
        rw [Nat.add_mul]
        omega
      · by_cases hlo : q.rhs ≤ -(lineqNegSum q : Int)
        · let dBox := cpDerivBoxLower hn cnf prev q.coeffs
          have hdBox_len : dBox.steps.length = 3 * n + 2 := cpDerivBoxLower_len hn cnf prev q.coeffs
          let prev1 := cpRun prev dBox.steps
          have hle_rhs : q.rhs ≤ (prev1.getD dBox.targetIdx (.zero n)).rhs := by
            dsimp only [prev1]; rw [dBox.target_eq]; rw [hneg_eq]; omega
          let dW := cpDerivWeakenRhs hn cnf prev1 dBox.targetIdx dBox.target_lt q.rhs hle_rhs
          have hdW_len : dW.steps.length ≤ 5 :=
            cpDerivWeakenRhs_len hn cnf prev1 dBox.targetIdx dBox.target_lt q.rhs hle_rhs
          let dPrep := dBox.bind dW
          let prev2 := cpRun prev dPrep.steps
          have hq_eq : prev2.getD dPrep.targetIdx (.zero n) = q := by
            dsimp only [prev2, dPrep, CPDeriv.bind]
            rw [cpRun_append, dW.target_eq]
            apply cplineq_ext
            · intro v; dsimp only [prev1]; rw [dBox.target_eq]
            · rfl
          have hmap2 : CtxMapped prev2 (ctx ++ [q]) (ctxMap ++ [dPrep.targetIdx]) :=
            (hmap.mono_cpRun dPrep.steps).snoc q dPrep.targetIdx dPrep.target_lt hq_eq
          obtain ⟨dL, hlenL⟩ := ihl (ctx ++ [q]) prev2 (ctxMap ++ [dPrep.targetIdx]) hv'.1 hlM hmap2
          refine ⟨dPrep.bind dL, ?_⟩
          rw [hpot_split]
          dsimp only [dPrep, CPDeriv.bind, BranchAndCutTree.branchDepth, BranchAndCutTree.leaves]
          rw [List.length_append, List.length_append, hdBox_len]
          have hB1 : 1 ≤ bcSimBase M := by dsimp only [bcSimBase]; omega
          have heL : min l.branchDepth (Nat.log 2 l.leaves) ≤
              min (1 + max l.branchDepth r.branchDepth) (Nat.log 2 (l.leaves + r.leaves)) := by
            have := Nat.log_mono_right (b := 2) (show l.leaves ≤ l.leaves + r.leaves by omega)
            omega
          have hL' : dL.steps.length + bcSimOffset n M ≤
              bcSimPotential n M l *
                (bcSimBase M) ^ min (1 + max l.branchDepth r.branchDepth)
                  (Nat.log 2 (l.leaves + r.leaves)) :=
            Nat.le_trans hlenL (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 heL))
          have hR_ge : 3 * n + 7 ≤ bcSimPotential n M r := by
            have hr1 := r.leaves_pos
            have hmul : bcSimOffset n M + 3 ≤ (bcSimOffset n M + 3) * r.leaves :=
              Nat.le_mul_of_pos_right _ hr1
            dsimp only [bcSimPotential, bcSimOffset] at hmul ⊢; omega
          have hR' : 3 * n + 7 ≤ bcSimPotential n M r *
              (bcSimBase M) ^ min (1 + max l.branchDepth r.branchDepth)
                (Nat.log 2 (l.leaves + r.leaves)) :=
            Nat.le_trans hR_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
          rw [Nat.add_mul]
          omega
        · let S_l := bcSimPotential n M l *
            (bcSimBase M) ^ (min l.branchDepth (Nat.log 2 l.leaves)) - bcSimOffset n M
          let S_r := bcSimPotential n M r *
            (bcSimBase M) ^ (min r.branchDepth (Nat.log 2 r.leaves)) - bcSimOffset n M
          have hSl_bd : S_l + bcSimOffset n M ≤
              bcSimPotential n M l * (bcSimBase M) ^ (min l.branchDepth (Nat.log 2 l.leaves)) := by
            have hl1 := l.leaves_pos
            have hB1 : 1 ≤ bcSimBase M := by dsimp only [bcSimBase]; omega
            have hge : bcSimOffset n M ≤ bcSimPotential n M l := by
              dsimp only [bcSimPotential]
              have : bcSimOffset n M + 3 ≤ (bcSimOffset n M + 3) * l.leaves :=
                Nat.le_mul_of_pos_right _ hl1
              omega
            have hge' : bcSimOffset n M ≤ bcSimPotential n M l *
                (bcSimBase M) ^ (min l.branchDepth (Nat.log 2 l.leaves)) :=
              Nat.le_trans hge (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
            dsimp only [S_l]; omega
          have hSr_bd : S_r + bcSimOffset n M ≤
              bcSimPotential n M r * (bcSimBase M) ^ (min r.branchDepth (Nat.log 2 r.leaves)) := by
            have hr1 := r.leaves_pos
            have hB1 : 1 ≤ bcSimBase M := by dsimp only [bcSimBase]; omega
            have hge : bcSimOffset n M ≤ bcSimPotential n M r := by
              dsimp only [bcSimPotential]
              have : bcSimOffset n M + 3 ≤ (bcSimOffset n M + 3) * r.leaves :=
                Nat.le_mul_of_pos_right _ hr1
              omega
            have hge' : bcSimOffset n M ≤ bcSimPotential n M r *
                (bcSimBase M) ^ (min r.branchDepth (Nat.log 2 r.leaves)) :=
              Nat.le_trans hge (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
            dsimp only [S_r]; omega
          by_cases hlr : l.leaves ≤ r.leaves
          · let dBox := cpDerivBoxUpper hn cnf prev q.coeffs
            have hdBox_len : dBox.steps.length = 3 * n + 2 :=
              cpDerivBoxUpper_len hn cnf prev q.coeffs
            let prev1 := cpRun prev dBox.steps
            have hmap1 : CtxMapped prev1 ctx ctxMap := hmap.mono_cpRun dBox.steps
            have htop1 : prev1.getD dBox.targetIdx (.zero n) =
                ⟨fun v => -q.coeffs v, -(lineqPosSum q : Int)⟩ := by
              dsimp only [prev1]; rw [dBox.target_eq]; rw [hpos_eq]
            let K : Nat := ((lineqPosSum q : Int) - q.rhs).toNat + 1
            have hK_le : K ≤ M + 1 := by dsimp only [K]; omega
            have hK_eq : (lineqPosSum q : Int) - (K : Int) = q.rhs - 1 := by
              dsimp only [K]; push_cast; omega
            have refuteL : ∀ (prev' : List (CPLineq n)) (idxQ : Nat),
                CtxMapped prev' (ctx ++ [q]) (ctxMap ++ [idxQ]) →
                ∃ d : CPDeriv cnf prev' (cpContraIneq n), d.steps.length ≤ S_l := by
              intro prev' idxQ hmap'
              obtain ⟨d, hd⟩ := ihl (ctx ++ [q]) prev' (ctxMap ++ [idxQ]) hv'.1 hlM hmap'
              exact ⟨d, by dsimp only [S_l]; omega⟩
            obtain ⟨dSw, hdSw_len⟩ := cpSweepDown hn q S_l refuteL K (lineqPosSum q : Int)
              prev1 dBox.targetIdx hmap1 dBox.target_lt htop1 (by omega)
            let dPrep := dBox.bind dSw
            let prev2 := cpRun prev dPrep.steps
            have hnq_eq : prev2.getD dPrep.targetIdx (.zero n) = negSlab q := by
              dsimp only [prev2, dPrep, CPDeriv.bind]
              rw [cpRun_append, dSw.target_eq]
              apply cplineq_ext
              · intro _; rfl
              · dsimp only [negSlab]; rw [hK_eq]; omega
            have hmap2 : CtxMapped prev2 (ctx ++ [negSlab q]) (ctxMap ++ [dPrep.targetIdx]) :=
              (hmap.mono_cpRun dPrep.steps).snoc (negSlab q) dPrep.targetIdx dPrep.target_lt hnq_eq
            obtain ⟨dR, hlenR⟩ := ihr (ctx ++ [negSlab q]) prev2 (ctxMap ++ [dPrep.targetIdx])
              hv'.2 hrM hmap2
            refine ⟨dPrep.bind dR, ?_⟩
            rw [hpot_split]
            dsimp only [BranchAndCutTree.branchDepth, BranchAndCutTree.leaves]
            have hsteps_le : (dPrep.bind dR).steps.length ≤
                bcSimBase M * S_l + dR.steps.length + bcSimOffset n M := by
              dsimp only [dPrep, CPDeriv.bind]
              rw [List.length_append, List.length_append, hdBox_len]
              have hKmul : K * (3 * S_l + 17) ≤ (M + 1) * (3 * S_l + 17) :=
                Nat.mul_le_mul_right _ hK_le
              have hmul_eq : (M + 1) * (3 * S_l + 17) = bcSimBase M * S_l + 17 * (M + 1) := by
                dsimp only [bcSimBase]; ring
              dsimp only [bcSimOffset]
              omega
            exact bcSim_heavy_light_combine l r hlr S_l dR.steps.length _ hSl_bd hlenR hsteps_le
          · have hrl : r.leaves ≤ l.leaves := by omega
            let dBox := cpDerivBoxLower hn cnf prev q.coeffs
            have hdBox_len : dBox.steps.length = 3 * n + 2 :=
              cpDerivBoxLower_len hn cnf prev q.coeffs
            let prev1 := cpRun prev dBox.steps
            have hmap1 : CtxMapped prev1 ctx ctxMap := hmap.mono_cpRun dBox.steps
            have hbot1 : prev1.getD dBox.targetIdx (.zero n) =
                ⟨q.coeffs, -(lineqNegSum q : Int)⟩ := by
              dsimp only [prev1]; rw [dBox.target_eq]; rw [hneg_eq]
            let K : Nat := (q.rhs + (lineqNegSum q : Int)).toNat
            have hK_le : K ≤ M + 1 := by dsimp only [K]; omega
            have hK_eq : -(lineqNegSum q : Int) + (K : Int) = q.rhs := by
              dsimp only [K]; omega
            have refuteR : ∀ (prev' : List (CPLineq n)) (idxNQ : Nat),
                CtxMapped prev' (ctx ++ [negSlab q]) (ctxMap ++ [idxNQ]) →
                ∃ d : CPDeriv cnf prev' (cpContraIneq n), d.steps.length ≤ S_r := by
              intro prev' idxNQ hmap'
              obtain ⟨d, hd⟩ := ihr (ctx ++ [negSlab q]) prev' (ctxMap ++ [idxNQ]) hv'.2 hrM hmap'
              exact ⟨d, by dsimp only [S_r]; omega⟩
            obtain ⟨dSw, hdSw_len⟩ := cpSweepUp hn q S_r refuteR K (-(lineqNegSum q : Int))
              prev1 dBox.targetIdx hmap1 dBox.target_lt hbot1 (by omega)
            let dPrep := dBox.bind dSw
            let prev2 := cpRun prev dPrep.steps
            have hq_eq : prev2.getD dPrep.targetIdx (.zero n) = q := by
              dsimp only [prev2, dPrep, CPDeriv.bind]
              rw [cpRun_append, dSw.target_eq]
              apply cplineq_ext
              · intro _; rfl
              · exact hK_eq
            have hmap2 : CtxMapped prev2 (ctx ++ [q]) (ctxMap ++ [dPrep.targetIdx]) :=
              (hmap.mono_cpRun dPrep.steps).snoc q dPrep.targetIdx dPrep.target_lt hq_eq
            obtain ⟨dL, hlenL⟩ := ihl (ctx ++ [q]) prev2 (ctxMap ++ [dPrep.targetIdx])
              hv'.1 hlM hmap2
            refine ⟨dPrep.bind dL, ?_⟩
            rw [hpot_split]
            dsimp only [BranchAndCutTree.branchDepth, BranchAndCutTree.leaves]
            have hsteps_le : (dPrep.bind dL).steps.length ≤
                bcSimBase M * S_r + dL.steps.length + bcSimOffset n M := by
              dsimp only [dPrep, CPDeriv.bind]
              rw [List.length_append, List.length_append, hdBox_len]
              have hKmul : K * (3 * S_r + 17) ≤ (M + 1) * (3 * S_r + 17) :=
                Nat.mul_le_mul_right _ hK_le
              have hmul_eq : (M + 1) * (3 * S_r + 17) = bcSimBase M * S_r + 17 * (M + 1) := by
                dsimp only [bcSimBase]; ring
              dsimp only [bcSimOffset]
              omega
            have hcomb := bcSim_heavy_light_combine r l hrl S_r dL.steps.length _ hSr_bd hlenL
              hsteps_le
            rw [Nat.add_comm (bcSimPotential n M r), Nat.max_comm r.branchDepth l.branchDepth,
              Nat.add_comm r.leaves l.leaves] at hcomb
            exact hcomb

/-- Constructive `1`-step `CPProof` for any unsatisfiable `0`-variable CNF (since `[] ∈ cnf`). -/
theorem cpProof_of_zero_vars_unsat {cnf : CNF 0} (hunsat : cnf.Unsatisfiable) :
    ∃ π : CPProof cnf, π.size = 1 := by
  have hmem : ([] : Clause 0) ∈ cnf := by
    have haux : ∀ cs : CNF 0, cs.eval (fun v => v.elim0) = false → ([] : Clause 0) ∈ cs := by
      intro cs
      induction cs with
      | nil => intro h; cases h
      | cons c cs ih =>
          intro h
          cases c with
          | nil => exact List.mem_cons_self
          | cons l _ => exact l.var.elim0
    exact haux cnf (hunsat (fun v => v.elim0))
  refine ⟨{
    steps := [.axiomClause []]
    valid := by simp only [cpStepsValid, CPStep.isValid, decide_eq_true hmem, Bool.and_true]
    nonempty := List.cons_ne_nil _ _
    last_contra := by decide
  }, rfl⟩

/-! ## Section 3: Headline Dadush–Tiwari / FGIPRTW Simulation Theorems -/

/-- Explicit quasipolynomial growth function `qpBound c S := (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)`. -/
def qpBound (c S : Nat) : Nat :=
  (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)

/-- **Quasipolynomial Simulation (`QPSimulates S₁ S₂`):** proof system `S₁` simulates `S₂` with
quasipolynomial size overhead `qpBound c (S₂.size π + cnfSize cnf + n)`. -/
def QPSimulates (S₁ S₂ : CNFProofSystem) : Prop :=
  ∃ c : Nat, ∀ {n : Nat} {cnf : CNF n} (π : S₂.Proof cnf),
    ∃ π' : S₁.Proof cnf, S₁.size π' ≤ qpBound c (S₂.size π + cnfSize cnf + n)

/-- **Exact Simultaneous Branch-and-Cut → Cutting Planes Compilation (`branchAndCut_to_cp_exact`):**
Every `BranchAndCutProof cnf` with query `L_1` bound `M` (`bcQueryL1Max π ≤ M`) compiles into a
valid `CPProof cnf` simultaneously obeying BOTH the quasipolynomial leaf-balanced bound and the
sharp `branchDepth` bound:
`π_cp.size ≤ bcSimPotential n M π.tree * (3 * (M + 1)) ^ (min (bcBranchDepth π) (Nat.log 2 (bcLeaves π))) + 1`. -/
theorem branchAndCut_to_cp_exact {n : Nat} {cnf : CNF n} (π : BranchAndCutProof cnf) {M : Nat}
    (hM : bcQueryL1Max π ≤ M) :
    ∃ π_cp : CPProof cnf,
      π_cp.size ≤
        bcSimPotential n M π.tree *
          (3 * (M + 1)) ^ (min (bcBranchDepth π) (Nat.log 2 (bcLeaves π))) + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨π_cp, hsz⟩ := cpProof_of_zero_vars_unsat (bc_sound π)
    exact ⟨π_cp, by omega⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hmap0 : CtxMapped (n := n) [] [] [] := ⟨rfl, fun _ hi => by cases hi⟩
    obtain ⟨d, hlen⟩ := bcTreeToCP hn cnf M π.tree [] [] [] π.valid hM hmap0
    refine ⟨d.toCPProof, ?_⟩
    rw [d.toCPProof_size]
    dsimp only [bcSimBase, bcBranchDepth, bcLeaves] at hlen ⊢
    omega

/-- **Exact Simultaneous Bounded-`L_1` `SP` → `CP` Compilation (`spStar_to_cp_exact`):**
Every `StabbingPlanesProof cnf` with `spQueryL1Max π ≤ M` compiles into a valid `CPProof cnf` of
size `≤ (3 * π.tree.totalFarkasTerms + (17 * (M + 1) + 3 * n + 13) * spLeaves π) *
(3 * (M + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) + 1`. -/
theorem spStar_to_cp_exact {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) {M : Nat}
    (hM : spQueryL1Max π ≤ M) :
    ∃ π_cp : CPProof cnf,
      π_cp.size ≤
        (3 * π.tree.totalFarkasTerms + (17 * (M + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (M + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) + 1 := by
  let π_bc := spToBranchAndCut π
  have hspec := spTreeToBC_spec (cnf := cnf) π.tree
  have hM_bc : bcQueryL1Max π_bc ≤ M := by
    dsimp only [bcQueryL1Max, π_bc, spToBranchAndCut]
    rw [hspec.2.2.2.2.2.2.2]; exact hM
  obtain ⟨π_cp, hsz⟩ := branchAndCut_to_cp_exact π_bc hM_bc
  refine ⟨π_cp, ?_⟩
  dsimp only [bcSimPotential, bcSimOffset, bcBranchDepth, bcLeaves, π_bc, spToBranchAndCut] at hsz
  rw [hspec.2.2.2.2.2.1, hspec.2.2.2.1, hspec.2.2.1, hspec.2.2.2.2.1] at hsz
  dsimp only [spDepth, spLeaves]
  simpa only [Nat.add_zero] using hsz

/-- **Dadush–Tiwari / FGIPRTW Quasipolynomial Simulation of Bounded-Coefficient `SP` by `CP`
(`spStar_quasipoly_simulated_by_cp`):**
Any `StabbingPlanesProof cnf` of size `S = spProofSize π` and query coefficient bound
`spQueryMaxCoeff π ≤ W` translates unconditionally into a `CPProof cnf` of size
`≤ (3 * S + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) * (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) + 1`
(and cleanly `≤ (S + 2) * (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π) + 1)`), which is
quasipolynomial in `S` whenever `W = poly(n)`. -/
theorem spStar_quasipoly_simulated_by_cp {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf)
    {W : Nat} (hW : spQueryMaxCoeff π ≤ W) :
    ∃ π_cp : CPProof cnf,
      π_cp.size ≤
        (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) + 1 ∧
      π_cp.size ≤
        (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π) + 1) := by
  have hM : spQueryL1Max π ≤ W * n := by
    have h1 := spQueryL1Max_le_mul_queryMaxCoeff π
    have h2 := Nat.mul_le_mul_left n hW
    rw [Nat.mul_comm n W] at h2
    exact Nat.le_trans h1 h2
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  have htf_le : π.tree.totalFarkasTerms ≤ spProofSize π := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize]; omega
  have hlv_le : spLeaves π ≤ spProofSize π := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves]; omega
  have hmin_le : min (spDepth π) (Nat.log 2 (spLeaves π)) ≤ Nat.log 2 (spLeaves π) :=
    Nat.min_le_right _ _
  have hpow_le := Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (W * n + 1)) hmin_le
  have h1 : π_cp.size ≤
      (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
        (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) + 1 := by
    refine Nat.le_trans hsz (Nat.add_le_add_right ?_ 1)
    exact Nat.mul_le_mul (by omega) hpow_le
  refine ⟨π_cp, h1, ?_⟩
  have hcoef_le : 3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1 ≤
      (spProofSize π + 2) * (20 * (W * n + n + 2)) := by
    have h1' : (17 * (W * n + 1) + 3 * n + 13) * spLeaves π ≤
        (17 * (W * n + 1) + 3 * n + 13) * spProofSize π := Nat.mul_le_mul_left _ hlv_le
    have h2' : 3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spProofSize π =
        (17 * (W * n + 1) + 3 * n + 16) * spProofSize π := by ring
    have h3' : 17 * (W * n + 1) + 3 * n + 16 ≤ 20 * (W * n + n + 2) := by omega
    have h4' : (17 * (W * n + 1) + 3 * n + 16) * spProofSize π ≤
        20 * (W * n + n + 2) * spProofSize π := Nat.mul_le_mul_right _ h3'
    have h5' : (spProofSize π + 2) * (20 * (W * n + n + 2)) =
        20 * (W * n + n + 2) * spProofSize π + 40 * (W * n + n + 2) := by ring
    omega
  have hpow_base : (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) ≤
      (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π)) :=
    Nat.pow_le_pow_left (by omega) _
  have hpow_pos : 1 ≤ (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) := Nat.pow_pos (by omega)
  calc π_cp.size
      ≤ (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) + 1 := h1
    _ ≤ (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1) *
          (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) := by
        have hdist : (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1) *
            (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) =
            (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
              (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) +
              (3 * (W * n + 1)) ^ (Nat.log 2 (spLeaves π)) := by ring
        omega
    _ ≤ ((spProofSize π + 2) * (20 * (W * n + n + 2))) *
          (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π)) :=
        Nat.mul_le_mul hcoef_le hpow_base
    _ = (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (Nat.log 2 (spLeaves π) + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (20 * (W * n + n + 2)) _]

/-- **Sharp Depth-`d` Simulation of Bounded-Coefficient `SP` by `CP`
(`spStar_depth_simulated_by_cp`):**
Any `StabbingPlanesProof cnf` of depth `d = spDepth π` and max query coefficient `≤ W` compiles
into a `CPProof cnf` of size `≤ (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (d + 1)`, which is
polynomial whenever `d = O(1)` and quasipolynomial whenever `d = O(log n)`. -/
theorem spStar_depth_simulated_by_cp {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf)
    {W : Nat} (hW : spQueryMaxCoeff π ≤ W) :
    ∃ π_cp : CPProof cnf,
      π_cp.size ≤
        (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (W * n + 1)) ^ (spDepth π) + 1 ∧
      π_cp.size ≤ (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (spDepth π + 1) := by
  have hM : spQueryL1Max π ≤ W * n := by
    have h1 := spQueryL1Max_le_mul_queryMaxCoeff π
    have h2 := Nat.mul_le_mul_left n hW
    rw [Nat.mul_comm n W] at h2
    exact Nat.le_trans h1 h2
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  have htf_le : π.tree.totalFarkasTerms ≤ spProofSize π := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize]; omega
  have hlv_le : spLeaves π ≤ spProofSize π := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves]; omega
  have hmin_le : min (spDepth π) (Nat.log 2 (spLeaves π)) ≤ spDepth π := Nat.min_le_left _ _
  have hpow_le := Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (W * n + 1)) hmin_le
  have h1 : π_cp.size ≤
      (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
        (3 * (W * n + 1)) ^ (spDepth π) + 1 := by
    refine Nat.le_trans hsz (Nat.add_le_add_right ?_ 1)
    exact Nat.mul_le_mul (by omega) hpow_le
  refine ⟨π_cp, h1, ?_⟩
  have hcoef_le : 3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1 ≤
      (spProofSize π + 2) * (20 * (W * n + n + 2)) := by
    have h1' : (17 * (W * n + 1) + 3 * n + 13) * spLeaves π ≤
        (17 * (W * n + 1) + 3 * n + 13) * spProofSize π := Nat.mul_le_mul_left _ hlv_le
    have h2' : 3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spProofSize π =
        (17 * (W * n + 1) + 3 * n + 16) * spProofSize π := by ring
    have h3' : 17 * (W * n + 1) + 3 * n + 16 ≤ 20 * (W * n + n + 2) := by omega
    have h4' : (17 * (W * n + 1) + 3 * n + 16) * spProofSize π ≤
        20 * (W * n + n + 2) * spProofSize π := Nat.mul_le_mul_right _ h3'
    have h5' : (spProofSize π + 2) * (20 * (W * n + n + 2)) =
        20 * (W * n + n + 2) * spProofSize π + 40 * (W * n + n + 2) := by ring
    omega
  have hpow_base : (3 * (W * n + 1)) ^ (spDepth π) ≤ (20 * (W * n + n + 2)) ^ (spDepth π) :=
    Nat.pow_le_pow_left (by omega) _
  have hpow_pos : 1 ≤ (3 * (W * n + 1)) ^ (spDepth π) := Nat.pow_pos (by omega)
  calc π_cp.size
      ≤ (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (W * n + 1)) ^ (spDepth π) + 1 := h1
    _ ≤ (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1) *
          (3 * (W * n + 1)) ^ (spDepth π) := by
        have hdist : (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π + 1) *
            (3 * (W * n + 1)) ^ (spDepth π) =
            (3 * spProofSize π + (17 * (W * n + 1) + 3 * n + 13) * spLeaves π) *
              (3 * (W * n + 1)) ^ (spDepth π) + (3 * (W * n + 1)) ^ (spDepth π) := by ring
        omega
    _ ≤ ((spProofSize π + 2) * (20 * (W * n + n + 2))) *
          (20 * (W * n + n + 2)) ^ (spDepth π) :=
        Nat.mul_le_mul hcoef_le hpow_base
    _ = (spProofSize π + 2) * (20 * (W * n + n + 2)) ^ (spDepth π + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (20 * (W * n + n + 2)) _]

/-- **Polynomial `CP` Simulation of Constant-Depth Unary-Weight `SP`
(`spStar_const_depth_poly_simulated_by_cp`):**
For any fixed depth `d : Nat`, every depth-`≤ d` `SP` refutation `π` compiles into a `CPProof` of
size `≤ 20 ^ (d + 1) * (spUnarySize π + n + 2) ^ (d + 2)`. -/
theorem spStar_const_depth_poly_simulated_by_cp (d : Nat) {n : Nat} {cnf : CNF n}
    (π : StabbingPlanesProof cnf) (hd : spDepth π ≤ d) :
    ∃ π_cp : CPProof cnf,
      π_cp.size ≤ 20 ^ (d + 1) * (spUnarySize π + n + 2) ^ (d + 2) := by
  have hM : spQueryL1Max π ≤ spUnarySize π := spQueryL1Max_le_unarySize π
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  set U := spUnarySize π
  set N := U + n + 2
  have hpf : spProofSize π ≤ U := spProofSize_le_spUnarySize π
  have htf : π.tree.totalFarkasTerms ≤ U := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize] at hpf; omega
  have hlv : spLeaves π ≤ U := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves] at hpf ⊢; omega
  have hexp : min (spDepth π) (Nat.log 2 (spLeaves π)) ≤ d := Nat.le_trans (Nat.min_le_left _ _) hd
  have hbase : 3 * (U + 1) ≤ 20 * N := by dsimp only [N]; omega
  have hpow : (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) ≤ (20 * N) ^ d :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (U + 1)) hexp)
      (Nat.pow_le_pow_left hbase d)
  have hcoef : 3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1 ≤
      20 * N * N := by
    have h1 : (17 * (U + 1) + 3 * n + 13) * spLeaves π ≤ (17 * (U + 1) + 3 * n + 13) * U :=
      Nat.mul_le_mul_left _ hlv
    have h2 : 17 * (U + 1) + 3 * n + 13 ≤ 17 * N := by dsimp only [N]; omega
    have h3 : (17 * (U + 1) + 3 * n + 13) * U ≤ (17 * N) * N :=
      Nat.mul_le_mul h2 (by dsimp only [N]; omega)
    have h4 : 3 * π.tree.totalFarkasTerms + 1 ≤ 3 * N * N := by
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hNN : N ≤ N * N := Nat.le_mul_of_pos_right N hN1
      have : 3 * U + 1 ≤ 3 * N := by dsimp only [N]; omega
      have : 3 * N ≤ 3 * (N * N) := Nat.mul_le_mul_left 3 hNN
      have : 3 * (N * N) = 3 * N * N := (Nat.mul_assoc 3 N N).symm
      omega
    have h5 : 17 * N * N + 3 * N * N = 20 * N * N := by ring
    omega
  have hpow_pos : 1 ≤ (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) :=
    Nat.pow_pos (by omega)
  refine ⟨π_cp, ?_⟩
  calc π_cp.size
      ≤ (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) + 1 := hsz
    _ ≤ (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1) *
          (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) := by
        have hdist : (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1) *
            (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) =
            (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π) *
              (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) +
              (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) := by ring
        omega
    _ ≤ (20 * N * N) * (20 * N) ^ d := Nat.mul_le_mul hcoef hpow
    _ = 20 ^ (d + 1) * N ^ (d + 2) := by
        rw [Nat.mul_pow, Nat.pow_succ 20 d, Nat.pow_succ N (d + 1), Nat.pow_succ N d]; ring

/-- **Proof-System Quasipolynomial Simulation (`cp_quasipoly_simulates_unarySP`):**
Cutting Planes quasipolynomially simulates Unary-Weight Stabbing Planes (`Unary-SP ≤_{qp} CP`)
unconditionally across all `n, cnf, π` with explicit exponent parameter `c = 4`. -/
theorem cp_quasipoly_simulates_unarySP : QPSimulates cuttingPlanesSystem unarySPSystem := by
  refine ⟨4, fun {n cnf} π => ?_⟩
  have hM : spQueryL1Max π ≤ spUnarySize π := spQueryL1Max_le_unarySize π
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  refine ⟨π_cp, ?_⟩
  set U := spUnarySize π
  set S_in := U + cnfSize cnf + n
  set B := S_in + 2
  set L := Nat.log 2 B + 1
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 B :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : B ≠ 0)).mpr (by omega)
    dsimp only [L]; omega
  have hpf : spProofSize π ≤ U := spProofSize_le_spUnarySize π
  have htf : π.tree.totalFarkasTerms ≤ U := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize] at hpf; omega
  have hlv : spLeaves π ≤ U := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves] at hpf ⊢; omega
  have hlog_lv : min (spDepth π) (Nat.log 2 (spLeaves π)) ≤ Nat.log 2 B :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_mono_right (by dsimp only [B, S_in]; omega))
  have h3U : 3 * (U + 1) ≤ B ^ 3 := by
    have hU : U + 1 ≤ B := by dsimp only [B, S_in]; omega
    have h3 : 3 ≤ B ^ 2 := by
      have : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB2 2
      omega
    calc 3 * (U + 1) ≤ B ^ 2 * B := Nat.mul_le_mul h3 hU
      _ = B ^ 3 := by ring
  have hcoef : 3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1 ≤
      B ^ 7 := by
    have h1 : (17 * (U + 1) + 3 * n + 13) * spLeaves π ≤ (17 * (U + 1) + 3 * n + 13) * U :=
      Nat.mul_le_mul_left _ hlv
    have h2 : 17 * (U + 1) + 3 * n + 13 ≤ 17 * B := by dsimp only [B, S_in]; omega
    have h3 : (17 * (U + 1) + 3 * n + 13) * U ≤ 17 * B * B :=
      Nat.mul_le_mul h2 (show U ≤ B by dsimp only [B, S_in]; omega)
    have h4 : 3 * π.tree.totalFarkasTerms + 1 ≤ 3 * B * B := by
      have hBB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
      have : 3 * U + 1 ≤ 3 * B := by dsimp only [B, S_in]; omega
      have : 3 * B ≤ 3 * (B * B) := Nat.mul_le_mul_left 3 hBB
      have : 3 * (B * B) = 3 * B * B := (Nat.mul_assoc 3 B B).symm
      omega
    have h20 : 20 ≤ B ^ 5 :=
      Nat.le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_left hB2 5)
    have hsum : 3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1 ≤
        20 * (B * B) := by
      have : 17 * B * B + 3 * B * B = 20 * (B * B) := by ring
      omega
    calc 3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1
        ≤ 20 * (B * B) := hsum
      _ ≤ B ^ 5 * (B * B) := Nat.mul_le_mul_right _ h20
      _ = B ^ 7 := by ring
  have hpow : (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) ≤ B ^ (3 * Nat.log 2 B) := by
    calc (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π)))
        ≤ (3 * (U + 1)) ^ (Nat.log 2 B) :=
          Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (U + 1)) hlog_lv
      _ ≤ (B ^ 3) ^ (Nat.log 2 B) := Nat.pow_le_pow_left h3U _
      _ = B ^ (3 * Nat.log 2 B) := by rw [← Nat.pow_mul]
  have hexp_le : 7 + 3 * Nat.log 2 B ≤ L ^ 4 := by
    have h8 : 8 ≤ L ^ 3 := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hL2 3)
    have hL4 : 8 * L ≤ L ^ 4 := by
      calc 8 * L ≤ L ^ 3 * L := Nat.mul_le_mul_right L h8
        _ = L ^ 4 := by ring
    dsimp only [L] at hL4 ⊢
    omega
  have hpow_pos : 1 ≤ (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) :=
    Nat.pow_pos (by omega)
  show π_cp.size ≤ qpBound 4 S_in
  dsimp only [qpBound]
  calc π_cp.size
      ≤ (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π) *
          (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) + 1 := hsz
    _ ≤ (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1) *
          (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) := by
        have hdist : (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π + 1) *
            (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) =
            (3 * π.tree.totalFarkasTerms + (17 * (U + 1) + 3 * n + 13) * spLeaves π) *
              (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) +
              (3 * (U + 1)) ^ (min (spDepth π) (Nat.log 2 (spLeaves π))) := by ring
        omega
    _ ≤ B ^ 7 * B ^ (3 * Nat.log 2 B) := Nat.mul_le_mul hcoef hpow
    _ = B ^ (7 + 3 * Nat.log 2 B) := (Nat.pow_add B _ _).symm
    _ ≤ B ^ (L ^ 4) := Nat.pow_le_pow_right (by omega : 1 ≤ B) hexp_le

/-- Every polynomial simulation `PSimulates S₁ S₂` implies a quasipolynomial simulation
`QPSimulates S₁ S₂`. -/
theorem psimulates_to_qpSimulates {S₁ S₂ : CNFProofSystem} (h : PSimulates S₁ S₂) :
    QPSimulates S₁ S₂ := by
  obtain ⟨c, k, hsim⟩ := h
  refine ⟨c + k + 2, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := hsim π
  refine ⟨π', ?_⟩
  set M := S₂.size π + cnfSize cnf + n
  set B := M + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hL2 : 2 ≤ Nat.log 2 B + 1 := by
    have : 1 ≤ Nat.log 2 B :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : B ≠ 0)).mpr (by omega)
    omega
  have hc_pow : c ≤ B ^ c :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hB2 c)
  have hexp_le : c + k ≤ (Nat.log 2 B + 1) ^ (c + k + 2) := by
    have h1 : c + k ≤ 2 ^ (c + k + 2) := by
      have := Nat.lt_two_pow_self (n := c + k + 2); omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_left hL2 (c + k + 2))
  dsimp only [qpBound]
  calc S₁.size π'
      ≤ c * B ^ k := hsz
    _ ≤ B ^ c * B ^ k := Nat.mul_le_mul_right _ hc_pow
    _ = B ^ (c + k) := (Nat.pow_add B c k).symm
    _ ≤ B ^ ((Nat.log 2 B + 1) ^ (c + k + 2)) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ B) hexp_le

/-! ## Section 4: Quasipolynomial `CP` Upper Bounds for Tseitin Formulas & `𝔽_2` Systems -/

private theorem qp4_of_exact_bound (U L E C sz : Nat) (hL : L ≤ U)
    (hsz : sz ≤ (3 * U + (17 * (U + 1) + 3 * E + 13) * L) * (3 * (U + 1)) ^ (Nat.log 2 L) + 1) :
    sz ≤ qpBound 4 (U + C + E) := by
  set S_in := U + C + E
  set M0 := S_in + 2
  set L0 := Nat.log 2 M0 + 1
  have hM02 : 2 ≤ M0 := by dsimp only [M0]; omega
  have hL02 : 2 ≤ L0 := by
    have : 1 ≤ Nat.log 2 M0 :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : M0 ≠ 0)).mpr (by omega)
    dsimp only [L0]; omega
  have hlogL : Nat.log 2 L ≤ Nat.log 2 M0 :=
    Nat.log_mono_right (by dsimp only [M0, S_in]; omega)
  have h3U : 3 * (U + 1) ≤ M0 ^ 3 := by
    have h1 : U + 1 ≤ M0 := by dsimp only [M0, S_in]; omega
    have h2 : 3 ≤ M0 ^ 2 := by
      have := Nat.pow_le_pow_left hM02 2; omega
    calc 3 * (U + 1) ≤ M0 ^ 2 * M0 := Nat.mul_le_mul h2 h1
      _ = M0 ^ 3 := by ring
  have hcoef : 3 * U + (17 * (U + 1) + 3 * E + 13) * L + 1 ≤ M0 ^ 7 := by
    have h1 : (17 * (U + 1) + 3 * E + 13) * L ≤ (17 * (U + 1) + 3 * E + 13) * U :=
      Nat.mul_le_mul_left _ hL
    have h2 : 17 * (U + 1) + 3 * E + 13 ≤ 17 * M0 := by dsimp only [M0, S_in]; omega
    have h3 : (17 * (U + 1) + 3 * E + 13) * U ≤ 17 * M0 * M0 :=
      Nat.mul_le_mul h2 (show U ≤ M0 by dsimp only [M0, S_in]; omega)
    have h4 : 3 * U + 1 ≤ 3 * M0 * M0 := by
      have hMM : M0 ≤ M0 * M0 := Nat.le_mul_of_pos_right M0 (by omega)
      have : 3 * U + 1 ≤ 3 * M0 := by dsimp only [M0, S_in]; omega
      have : 3 * M0 ≤ 3 * (M0 * M0) := Nat.mul_le_mul_left 3 hMM
      have : 3 * (M0 * M0) = 3 * M0 * M0 := (Nat.mul_assoc 3 M0 M0).symm
      omega
    have h20 : 20 ≤ M0 ^ 5 :=
      Nat.le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_left hM02 5)
    have hsum : 3 * U + (17 * (U + 1) + 3 * E + 13) * L + 1 ≤ 20 * (M0 * M0) := by
      have : 17 * M0 * M0 + 3 * M0 * M0 = 20 * (M0 * M0) := by ring
      omega
    calc 3 * U + (17 * (U + 1) + 3 * E + 13) * L + 1
        ≤ 20 * (M0 * M0) := hsum
      _ ≤ M0 ^ 5 * (M0 * M0) := Nat.mul_le_mul_right _ h20
      _ = M0 ^ 7 := by ring
  have hpow : (3 * (U + 1)) ^ (Nat.log 2 L) ≤ M0 ^ (3 * Nat.log 2 M0) := by
    calc (3 * (U + 1)) ^ (Nat.log 2 L)
        ≤ (3 * (U + 1)) ^ (Nat.log 2 M0) :=
          Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (U + 1)) hlogL
      _ ≤ (M0 ^ 3) ^ (Nat.log 2 M0) := Nat.pow_le_pow_left h3U _
      _ = M0 ^ (3 * Nat.log 2 M0) := by rw [← Nat.pow_mul]
  have hexp : 7 + 3 * Nat.log 2 M0 ≤ L0 ^ 4 := by
    have h8 : 8 ≤ L0 ^ 3 := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hL02 3)
    have h8L : 8 * L0 ≤ L0 ^ 4 := by
      calc 8 * L0 ≤ L0 ^ 3 * L0 := Nat.mul_le_mul_right L0 h8
        _ = L0 ^ 4 := by ring
    dsimp only [L0] at h8L ⊢; omega
  have hpow_pos : 1 ≤ (3 * (U + 1)) ^ (Nat.log 2 L) := Nat.pow_pos (by omega)
  dsimp only [qpBound]
  calc sz
      ≤ (3 * U + (17 * (U + 1) + 3 * E + 13) * L) * (3 * (U + 1)) ^ (Nat.log 2 L) + 1 := hsz
    _ ≤ (3 * U + (17 * (U + 1) + 3 * E + 13) * L + 1) * (3 * (U + 1)) ^ (Nat.log 2 L) := by
        have hdist : (3 * U + (17 * (U + 1) + 3 * E + 13) * L + 1) *
            (3 * (U + 1)) ^ (Nat.log 2 L) =
            (3 * U + (17 * (U + 1) + 3 * E + 13) * L) * (3 * (U + 1)) ^ (Nat.log 2 L) +
              (3 * (U + 1)) ^ (Nat.log 2 L) := by ring
        omega
    _ ≤ M0 ^ 7 * M0 ^ (3 * Nat.log 2 M0) := Nat.mul_le_mul hcoef hpow
    _ = M0 ^ (7 + 3 * Nat.log 2 M0) := (Nat.pow_add M0 _ _).symm
    _ ≤ M0 ^ (L0 ^ 4) := Nat.pow_le_pow_right (by omega : 1 ≤ M0) hexp

/-- **Dadush–Tiwari / FGIPRTW Quasipolynomial Cutting Planes Upper Bound for Tseitin Formulas
(`cp_tseitin_quasipoly_ub`):**
Every loopless multigraph `G` of maximum degree `≤ D` with odd total charge `charge` admits an
explicit Cutting Planes refutation `π_cp : CPProof (tseitinCNF G charge)` of quasipolynomial size
`qpBound 4 (U + cnfSize (tseitinCNF G charge) + G.numE)` (where `U` is the explicit
quasipolynomial `Unary-SP` size from `sp_refutes_tseitin_quasipoly`), refuting the longstanding
conjecture that Tseitin formulas require exponential-size Cutting Planes proofs. -/
theorem cp_tseitin_quasipoly_ub (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (D : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) :
    let B := 2 * G.numE * D + 6 * G.numE + 4 * D + 8
    let L := (2 * G.numE + 1) ^ (Nat.log 2 (G.numV + 1) + 2) * 2 ^ D
    let T := (G.numE + 1) * (Nat.log 2 (G.numV + 1) + 2) + D
    let U := (2 * L) * ((T + 1) * (3 * (B + 1) + 1) + 2 * B + 2)
    ∃ π_cp : CPProof (tseitinCNF G charge),
      π_cp.size ≤
        (3 * U + (17 * (U + 1) + 3 * G.numE + 13) * L) *
          (3 * (U + 1)) ^ (Nat.log 2 L) + 1 ∧
      π_cp.size ≤ qpBound 4 (U + cnfSize (tseitinCNF G charge) + G.numE) := by
  intro B L T U
  obtain ⟨π_sp, _, hlv, _, hu⟩ := sp_refutes_tseitin_quasipoly G charge hodd D hdeg
  have hM : spQueryL1Max π_sp ≤ U := Nat.le_trans (spQueryL1Max_le_unarySize π_sp) hu
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π_sp hM
  have hpf : spProofSize π_sp ≤ U := Nat.le_trans (spProofSize_le_spUnarySize π_sp) hu
  have htf : π_sp.tree.totalFarkasTerms ≤ U := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize] at hpf; omega
  have hmin : min (spDepth π_sp) (Nat.log 2 (spLeaves π_sp)) ≤ Nat.log 2 L :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_mono_right hlv)
  have hbd1 : π_cp.size ≤
      (3 * U + (17 * (U + 1) + 3 * G.numE + 13) * L) * (3 * (U + 1)) ^ (Nat.log 2 L) + 1 := by
    refine Nat.le_trans hsz (Nat.add_le_add_right ?_ 1)
    have hmul1 : 3 * π_sp.tree.totalFarkasTerms ≤ 3 * U := Nat.mul_le_mul_left 3 htf
    have hmul2 : (17 * (U + 1) + 3 * G.numE + 13) * spLeaves π_sp ≤
        (17 * (U + 1) + 3 * G.numE + 13) * L := Nat.mul_le_mul_left _ hlv
    exact Nat.mul_le_mul (Nat.add_le_add hmul1 hmul2)
      (Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (U + 1)) hmin)
  have hL_le_U : L ≤ U := by
    have hpos : 1 ≤ (T + 1) * (3 * (B + 1) + 1) + 2 * B + 2 := by omega
    calc L ≤ 2 * L := by omega
      _ ≤ (2 * L) * ((T + 1) * (3 * (B + 1) + 1) + 2 * B + 2) :=
          Nat.le_mul_of_pos_right _ hpos
  exact ⟨π_cp, hbd1, qp4_of_exact_bound U L G.numE (cnfSize (tseitinCNF G charge)) π_cp.size
    hL_le_U hbd1⟩

private theorem gridTseitin_cp_arith (t K U C E sz lv tf e : Nat)
    (hK : K = 1300 * (t + 1) ^ 2)
    (hUCE : U + C + E + 2 ≤ 2 ^ K) (htf : tf ≤ U) (hlv : lv ≤ U) (he : e ≤ Nat.log 2 lv)
    (hsz : sz ≤ (3 * tf + (17 * (U + 1) + 3 * E + 13) * lv) * (3 * (U + 1)) ^ e + 1) :
    sz + C + E + 2 ≤ 2 ^ (6000000 * (t + 1) ^ 4) := by
  have hlog : e ≤ K := by
    refine Nat.le_trans he ?_
    have h1 : lv ≤ 2 ^ K := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rwa [Nat.log_pow (by decide : 1 < 2)] at h2
  have h3U : 3 * (U + 1) ≤ 2 ^ (K + 2) := by
    have h4 : 4 * 2 ^ K = 2 ^ (K + 2) := by
      have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add, Nat.add_comm]
    omega
  have hcoef : 3 * tf + (17 * (U + 1) + 3 * E + 13) * lv + 1 ≤ 2 ^ (2 * K + 5) := by
    have h1 : (17 * (U + 1) + 3 * E + 13) * lv ≤ (17 * 2 ^ K) * 2 ^ K :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 3 * tf + 1 ≤ 3 * (2 ^ K * 2 ^ K) := by
      have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have hsq : 2 ^ K ≤ 2 ^ K * 2 ^ K := Nat.le_mul_of_pos_right _ hpos
      omega
    have h3 : (17 * 2 ^ K) * 2 ^ K = 17 * (2 ^ K * 2 ^ K) := by ring
    have h4 : 20 * (2 ^ K * 2 ^ K) ≤ 2 ^ (2 * K + 5) := by
      have h2k : 2 ^ K * 2 ^ K = 2 ^ (2 * K) := by rw [← Nat.pow_add, Nat.two_mul]
      have h32 : 32 * 2 ^ (2 * K) = 2 ^ (2 * K + 5) := by
        have : 32 = 2 ^ 5 := rfl; rw [this, ← Nat.pow_add, Nat.add_comm]
      rw [h2k]
      calc 20 * 2 ^ (2 * K) ≤ 32 * 2 ^ (2 * K) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (2 * K + 5) := h32
    omega
  have hpow : (3 * (U + 1)) ^ e ≤ 2 ^ ((K + 2) * K) := by
    calc (3 * (U + 1)) ^ e
        ≤ (3 * (U + 1)) ^ K := Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (U + 1)) hlog
      _ ≤ (2 ^ (K + 2)) ^ K := Nat.pow_le_pow_left h3U K
      _ = 2 ^ ((K + 2) * K) := by rw [← Nat.pow_mul]
  have hpow_pos : 1 ≤ (3 * (U + 1)) ^ e := Nat.pow_pos (by omega)
  have hcp_le : sz ≤ 2 ^ ((2 * K + 5) + (K + 2) * K) := by
    calc sz
        ≤ (3 * tf + (17 * (U + 1) + 3 * E + 13) * lv) * (3 * (U + 1)) ^ e + 1 := hsz
      _ ≤ (3 * tf + (17 * (U + 1) + 3 * E + 13) * lv + 1) * (3 * (U + 1)) ^ e := by
          have hdist : (3 * tf + (17 * (U + 1) + 3 * E + 13) * lv + 1) * (3 * (U + 1)) ^ e =
              (3 * tf + (17 * (U + 1) + 3 * E + 13) * lv) * (3 * (U + 1)) ^ e +
                (3 * (U + 1)) ^ e := by ring
          omega
      _ ≤ 2 ^ (2 * K + 5) * 2 ^ ((K + 2) * K) := Nat.mul_le_mul hcoef hpow
      _ = 2 ^ ((2 * K + 5) + (K + 2) * K) := (Nat.pow_add 2 _ _).symm
  have htot : sz + C + E + 2 ≤ 2 ^ ((2 * K + 5) + (K + 2) * K + 1) := by
    have hce : C + E + 2 ≤ 2 ^ ((2 * K + 5) + (K + 2) * K) :=
      Nat.le_trans (by omega : C + E + 2 ≤ 2 ^ K)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have h2 : 2 ^ ((2 * K + 5) + (K + 2) * K) + 2 ^ ((2 * K + 5) + (K + 2) * K) =
        2 ^ ((2 * K + 5) + (K + 2) * K + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hexp_le : (2 * K + 5) + (K + 2) * K + 1 ≤ 6000000 * (t + 1) ^ 4 := by
    have hK_ge1 : 1 ≤ (t + 1) ^ 2 := Nat.pow_pos (by omega)
    have hK_sq : K * K = 1690000 * (t + 1) ^ 4 := by rw [hK]; ring
    have hK_le4 : (t + 1) ^ 2 ≤ (t + 1) ^ 4 := by
      have hpow2 : (t + 1) ^ 4 = (t + 1) ^ 2 * (t + 1) ^ 2 := by ring
      rw [hpow2]; exact Nat.le_mul_of_pos_right _ hK_ge1
    have hK_bd : K ≤ 1300 * (t + 1) ^ 4 := by rw [hK]; exact Nat.mul_le_mul_left 1300 hK_le4
    have h1_bd : 1 ≤ (t + 1) ^ 4 := Nat.pow_pos (by omega)
    have hexp : (2 * K + 5) + (K + 2) * K + 1 = K * K + 4 * K + 6 := by ring
    omega
  exact Nat.le_trans htot (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le)

/-- **Quasipolynomial `CP` Upper Bound on 4D Grid Tseitin (`cp_gridTseitin_quasipoly_ub`):**
At `m = 64 * 2 ^ t` (`t ≥ 1`), `gridTseitinCNF m hm` admits a `CPProof` of size
`≤ 2 ^ (6000000 * (t + 1) ^ 4)` (`2 ^ (O(log^4 m))`), whereas every `DAGRes` refutation requires
size `≥ 2 ^ (m ^ 2 / 4096) = 2 ^ (2 ^ (2 * t))`. -/
theorem cp_gridTseitin_quasipoly_ub (t : Nat) (ht : 1 ≤ t) :
    let m := 64 * 2 ^ t
    have hm : 2 ≤ m := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
    ∃ π_cp : CPProof (gridTseitinCNF m hm),
      π_cp.size + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
        2 ^ (6000000 * (t + 1) ^ 4) := by
  intro m hm
  obtain ⟨π_sp, hsp⟩ := gridTseitin_sp_quasipoly t ht
  have hM : spQueryL1Max π_sp ≤ spUnarySize π_sp := spQueryL1Max_le_unarySize π_sp
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π_sp hM
  have hpf : spProofSize π_sp ≤ spUnarySize π_sp := spProofSize_le_spUnarySize π_sp
  have htf : π_sp.tree.totalFarkasTerms ≤ spUnarySize π_sp := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize] at hpf; omega
  have hlv : spLeaves π_sp ≤ spUnarySize π_sp := by
    have hnc := π_sp.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves] at hpf ⊢; omega
  exact ⟨π_cp, gridTseitin_cp_arith t (1300 * (t + 1) ^ 2) (spUnarySize π_sp)
    (cnfSize (gridTseitinCNF m hm)) (grid4Graph m hm).numE π_cp.size (spLeaves π_sp)
    π_sp.tree.totalFarkasTerms (min (spDepth π_sp) (Nat.log 2 (spLeaves π_sp)))
    rfl hsp htf hlv (Nat.min_le_right _ _) hsz⟩

/-! ### Part 4B: General Unsatisfiable Bounded-Width `𝔽_2` Parity Systems in `SP*` & `CP` -/

/-- A single `𝔽_2` parity equation `∑_{v ∈ vars} x_v ≡ rhs (mod 2)` over `Fin n`. -/
structure F2ParityEq (n : Nat) where
  vars : List (Fin n)
  nodup : vars.Nodup
  rhs : Bool

/-- CNF encoding of a list of `𝔽_2` parity equations via `parityClausesAux`. -/
def f2ParityCNF {n : Nat} (eqs : List (F2ParityEq n)) : CNF n :=
  eqs.flatMap fun e => parityClausesAux e.vars e.rhs

/-- Count how many times variable `v` appears across a subset of parity equations. -/
def eqVarCount {n : Nat} (eqs : List (F2ParityEq n)) (v : Fin n) : Nat :=
  eqs.foldl (fun acc e => acc + if v ∈ e.vars then 1 else 0) 0

/-- Linear coefficient vector summing the indicator vectors of a list of parity equations. -/
def eqSumCoeffs {n : Nat} (eqs : List (F2ParityEq n)) : Fin n → Int :=
  fun v => (eqVarCount eqs v : Int)

/-- Number of equations with `rhs = true` in a list of parity equations. -/
def eqTrueCount {n : Nat} : List (F2ParityEq n) → Nat
  | [] => 0
  | e :: es => (if e.rhs then 1 else 0) + eqTrueCount es

private theorem eqVarCount_append {n : Nat} (s₁ s₂ : List (F2ParityEq n)) (v : Fin n) :
    eqVarCount (s₁ ++ s₂) v = eqVarCount s₁ v + eqVarCount s₂ v := by
  dsimp only [eqVarCount]
  rw [List.foldl_append]
  have hshift : ∀ (xs : List (F2ParityEq n)) (init : Nat),
      xs.foldl (fun acc e => acc + if v ∈ e.vars then 1 else 0) init =
        init + xs.foldl (fun acc e => acc + if v ∈ e.vars then 1 else 0) 0 := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + if v ∈ x.vars then 1 else 0), ih (if v ∈ x.vars then 1 else 0)]
        omega
  exact hshift s₂ _

private theorem eqTrueCount_append {n : Nat} (s₁ s₂ : List (F2ParityEq n)) :
    eqTrueCount (s₁ ++ s₂) = eqTrueCount s₁ + eqTrueCount s₂ := by
  induction s₁ with
  | nil => simp [eqTrueCount]
  | cons e es ih => simp only [List.cons_append, eqTrueCount, ih]; omega

private theorem finNatSum_eqVarCount_le {n D : Nat} (s : List (F2ParityEq n))
    (hD : ∀ e ∈ s, e.vars.length ≤ D) :
    finNatSum (eqVarCount s) (List.finRange n) ≤ s.length * D := by
  induction s with
  | nil =>
      suffices ∀ vs : List (Fin n), finNatSum (eqVarCount []) vs = 0 by
        rw [this]; simp
      intro vs
      induction vs with
      | nil => rfl
      | cons _ _ ih => rw [finNatSum, ih]; rfl
  | cons e es ih =>
      have hadd : ∀ vs : List (Fin n),
          finNatSum (eqVarCount (e :: es)) vs =
            finNatSum (eqVarCount [e]) vs + finNatSum (eqVarCount es) vs := by
        intro vs
        induction vs with
        | nil => rfl
        | cons v vs ihv =>
            have hc := eqVarCount_append [e] es v
            simp only [List.singleton_append] at hc
            rw [finNatSum, finNatSum, finNatSum, hc, ihv]; omega
      rw [hadd, List.length_cons, Nat.succ_mul]
      have hes := ih (fun e' he' => hD e' (List.mem_cons_of_mem _ he'))
      have he1 : finNatSum (eqVarCount [e]) (List.finRange n) ≤ e.vars.length := by
        have hstep : ∀ vs : List (Fin n),
            finNatSum (eqVarCount [e]) vs = (vs.filter (fun v => decide (v ∈ e.vars))).length := by
          intro vs
          induction vs with
          | nil => rfl
          | cons v vs ihv =>
              rw [finNatSum, List.filter_cons, ihv]
              have hv : eqVarCount [e] v = if v ∈ e.vars then 1 else 0 := by
                dsimp only [eqVarCount]; simp
              rw [hv]
              by_cases hmem : v ∈ e.vars
              · simp [hmem]; omega
              · simp [hmem]
        rw [hstep]
        have hnd : ((List.finRange n).filter (fun v => decide (v ∈ e.vars))).Nodup :=
          (List.nodup_finRange n).filter _
        have hsub : ∀ v ∈ (List.finRange n).filter (fun v => decide (v ∈ e.vars)), v ∈ e.vars :=
          fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
        exact nodup_length_le_of_subset _ _ hnd hsub
      have hDe := hD e List.mem_cons_self
      omega

private theorem foldl_nat_add_cons_m2 {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 = f x + xs.foldl (fun acc y => acc + f y) 0 := by
  have hsh : ∀ (ys : List α) (init : Nat),
      ys.foldl (fun acc y => acc + f y) init = init + ys.foldl (fun acc y => acc + f y) 0 := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + f y), ih (f y)]; omega
  rw [List.foldl_cons, Nat.zero_add, hsh]

private def litNegIneq {n : Nat} (l : Lit n) : CPLineq n :=
  if l.sign then ⟨fun w => if w == l.var then -1 else 0, 0⟩
  else ⟨fun w => if w == l.var then 1 else 0, 1⟩

private theorem closeChosenFarkas {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) :
    ∀ (ls : List (Lit n)),
      (∀ l ∈ ls, ∃ idx < ctx.length, ctx.getD idx (.zero n) = litNegIneq l) →
      Nonempty (FarkasDeriv cnf ctx
        ⟨fun v => -(clauseToCPLineq ls).coeffs v, -((clauseToCPLineq ls).rhs - 1)⟩) := by
  intro ls
  induction ls with
  | nil =>
      intro _
      refine ⟨(FarkasDeriv.zero cnf ctx).cast ?_⟩
      apply cplineq_ext
      · intro v; dsimp only [CPLineq.zero, clauseToCPLineq]; rw [intSum_nil]; rfl
      · dsimp only [CPLineq.zero, clauseToCPLineq]; rw [intSum_nil]; omega
  | cons l ls ih =>
      intro hls
      obtain ⟨idx, hidx, heq⟩ := hls l List.mem_cons_self
      obtain ⟨dRest⟩ := ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl'))
      let dL : FarkasDeriv cnf ctx
          ⟨fun v => if l.var == v then (if l.sign then -1 else 1) else 0,
           if l.sign then 0 else 1⟩ :=
        (FarkasDeriv.path cnf ctx hidx).cast (by
          rw [heq]
          dsimp only [litNegIneq]
          cases l.sign
          · apply cplineq_ext
            · intro v
              by_cases hv : v = l.var
              · subst hv; simp
              · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
                have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
            · rfl
          · apply cplineq_ext
            · intro v
              by_cases hv : v = l.var
              · subst hv; simp
              · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
                have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
            · rfl)
      refine ⟨(dL.add dRest).cast ?_⟩
      apply cplineq_ext
      · intro v
        dsimp only [CPLineq.add, clauseToCPLineq]
        rw [intSum_cons]
        by_cases hv : v = l.var
        · subst hv; cases l.sign <;> simp <;> omega
        · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
          have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
          cases l.sign <;> simp [h1, h2]
      · dsimp only [CPLineq.add, clauseToCPLineq]
        rw [intSum_cons]
        cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem lineqL1Norm_unit_var {n : Nat} (v : Fin n) :
    lineqL1Norm (⟨fun w => if w == v then 1 else 0, 1⟩ : CPLineq n) ≤ 1 := by
  have h1 : ∀ ws : List (Fin n), ws.Nodup →
      ws.foldl (fun acc w => acc + (if w == v then (1 : Int) else 0).natAbs) 0 ≤ 1 := by
    intro ws
    induction ws with
    | nil => intro _; exact Nat.zero_le 1
    | cons w ws ih =>
        intro hndw
        obtain ⟨hw_not, hndw'⟩ := List.nodup_cons.mp hndw
        rw [foldl_nat_add_cons_m2 (fun u => (if u == v then (1 : Int) else 0).natAbs)]
        by_cases hwv : w = v
        · subst hwv
          have hzero : ∀ xs : List (Fin n), (∀ u ∈ xs, u ≠ w) →
              xs.foldl (fun acc u => acc + (if u == w then (1 : Int) else 0).natAbs) 0 = 0 := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons x xs ihx =>
                intro hne
                have hxne : (x == w) = false := decide_eq_false (hne x List.mem_cons_self)
                simp only [List.foldl_cons, hxne, Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero,
                  Nat.add_zero]
                exact ihx (fun u hu => hne u (List.mem_cons_of_mem _ hu))
          rw [hzero ws (fun u hu heq => hw_not (heq ▸ hu))]; simp
        · have hbf : (w == v) = false := decide_eq_false hwv
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Nat.zero_add]
          exact ih hndw'
  exact h1 (List.finRange n) (List.nodup_finRange n)

private theorem spRefuteParityEq {n : Nat} (cnf : CNF n) :
    ∀ (rem : List (Fin n)) (chosen : List (Lit n)) (ctx : List (CPLineq n))
      (r : Int) (target : Bool),
      rem.Nodup →
      (∀ c ∈ parityClausesAux rem target, chosen ++ c ∈ cnf) →
      FarkasDeriv cnf ctx ⟨fun v => if v ∈ rem then 1 else 0, r⟩ →
      FarkasDeriv cnf ctx ⟨fun v => if v ∈ rem then -1 else 0, -r⟩ →
      (∀ l ∈ chosen, ∃ idx < ctx.length, ctx.getD idx (.zero n) = litNegIneq l) →
      r % 2 ≠ (if target then 1 else 0) →
      ∃ t : StabbingPlanesTree n,
        t.isValid cnf ctx = true ∧
        t.depth ≤ rem.length ∧
        t.leaves ≤ 2 ^ rem.length ∧
        spTreeQueryL1Max t ≤ 1 := by
  intro rem
  induction rem with
  | nil =>
      intro chosen ctx r target _ hcl dLo dHi hch hpar
      by_cases hr0 : r = 0
      · subst hr0
        have ht : target = true := by
          cases target
          · exact False.elim (hpar rfl)
          · rfl
        subst ht
        have hc_mem : chosen ∈ cnf := by
          have := hcl [] (by simp [parityClausesAux])
          rwa [List.append_nil] at this
        obtain ⟨dCh⟩ := closeChosenFarkas cnf ctx chosen hch
        let dClose := (FarkasDeriv.clause ctx hc_mem).add dCh
        have hcon : ((clauseToCPLineq chosen).add
            ⟨fun v => -(clauseToCPLineq chosen).coeffs v,
             -((clauseToCPLineq chosen).rhs - 1)⟩).isContradiction = true := by
          dsimp only [CPLineq.isContradiction, CPLineq.add]
          rw [Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr (by omega),
            decide_eq_true (by omega)⟩
        exact ⟨dClose.toLeaf, dClose.toLeaf_valid hcon, Nat.le_refl 0, Nat.le_refl 1, Nat.zero_le 1⟩
      · by_cases hrp : 0 < r
        · have hcon : (⟨fun v : Fin n => if v ∈ ([] : List (Fin n)) then (1 : Int) else 0,
              r⟩ : CPLineq n).isContradiction = true := by
            dsimp only [CPLineq.isContradiction]
            rw [Bool.and_eq_true]
            exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
          exact ⟨dLo.toLeaf, dLo.toLeaf_valid hcon, Nat.le_refl 0, Nat.le_refl 1, Nat.zero_le 1⟩
        · have hcon : (⟨fun v : Fin n => if v ∈ ([] : List (Fin n)) then (-1 : Int) else 0,
              -r⟩ : CPLineq n).isContradiction = true := by
            dsimp only [CPLineq.isContradiction]
            rw [Bool.and_eq_true]
            exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
          exact ⟨dHi.toLeaf, dHi.toLeaf_valid hcon, Nat.le_refl 0, Nat.le_refl 1, Nat.zero_le 1⟩
  | cons v vs ih =>
      intro chosen ctx r target hnd hcl dLo dHi hch hpar
      obtain ⟨hv_not, hnd'⟩ := List.nodup_cons.mp hnd
      let q : CPLineq n := ⟨fun w => if w == v then 1 else 0, 1⟩
      have hq_l1 : lineqL1Norm q ≤ 1 := lineqL1Norm_unit_var v
      let ctxL := ctx ++ [q]
      have hLoL : FarkasDeriv cnf ctxL ⟨fun w => if w ∈ vs then 1 else 0, r - 1⟩ :=
        ((dLo.weaken [q]).add (FarkasDeriv.boxUpper cnf ctxL v)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, spBoxUpper]
            by_cases hwv : w = v
            · subst hwv; simp [hv_not]
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp [List.mem_cons, hwv, hbf]
          · dsimp only [CPLineq.add, spBoxUpper]; omega)
      have hHiL : FarkasDeriv cnf ctxL ⟨fun w => if w ∈ vs then -1 else 0, -(r - 1)⟩ :=
        ((dHi.weaken [q]).add (FarkasDeriv.pathLast cnf ctx q)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, q]
            by_cases hwv : w = v
            · subst hwv; simp [hv_not]
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp [List.mem_cons, hwv, hbf]
          · dsimp only [CPLineq.add, q]; omega)
      have hclL : ∀ c ∈ parityClausesAux vs (!target), (chosen ++ [⟨v, false⟩]) ++ c ∈ cnf := by
        intro c hc
        rw [List.append_assoc, List.singleton_append]
        exact hcl (⟨v, false⟩ :: c) (List.mem_append_left _ (List.mem_map_of_mem hc))
      have hchL : ∀ l ∈ chosen ++ [⟨v, false⟩], ∃ idx < ctxL.length,
          ctxL.getD idx (.zero n) = litNegIneq l := by
        intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · obtain ⟨idx, hidx, heq⟩ := hch l h1
          refine ⟨idx, by dsimp only [ctxL]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
          dsimp only [ctxL]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
            ← List.getD_eq_getElem?_getD, heq]
        · rw [List.mem_singleton.mp h2]
          refine ⟨ctx.length, by dsimp only [ctxL]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
          dsimp only [ctxL]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rfl
      have hparL : (r - 1) % 2 ≠ (if (!target) then 1 else 0) := by
        cases target <;>
          simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hpar ⊢ <;>
          omega
      obtain ⟨tL, hvL, hdL, hlL, hqL⟩ :=
        ih (chosen ++ [⟨v, false⟩]) ctxL (r - 1) (!target) hnd' hclL hLoL hHiL hchL hparL
      let ctxR := ctx ++ [negSlab q]
      have hLoR : FarkasDeriv cnf ctxR ⟨fun w => if w ∈ vs then 1 else 0, r⟩ :=
        ((dLo.weaken [negSlab q]).add (FarkasDeriv.pathLast cnf ctx (negSlab q))).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, negSlab, q]
            by_cases hwv : w = v
            · subst hwv; simp [hv_not]
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp [List.mem_cons, hwv, hbf]
          · dsimp only [CPLineq.add, negSlab, q]; omega)
      have hHiR : FarkasDeriv cnf ctxR ⟨fun w => if w ∈ vs then -1 else 0, -r⟩ :=
        ((dHi.weaken [negSlab q]).add (FarkasDeriv.boxNonneg cnf ctxR v)).cast (by
          apply cplineq_ext
          · intro w
            dsimp only [CPLineq.add, spBoxNonneg]
            by_cases hwv : w = v
            · subst hwv; simp [hv_not]
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp [List.mem_cons, hwv, hbf]
          · dsimp only [CPLineq.add, spBoxNonneg]; omega)
      have hclR : ∀ c ∈ parityClausesAux vs target, (chosen ++ [⟨v, true⟩]) ++ c ∈ cnf := by
        intro c hc
        rw [List.append_assoc, List.singleton_append]
        exact hcl (⟨v, true⟩ :: c) (List.mem_append_right _ (List.mem_map_of_mem hc))
      have hchR : ∀ l ∈ chosen ++ [⟨v, true⟩], ∃ idx < ctxR.length,
          ctxR.getD idx (.zero n) = litNegIneq l := by
        intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · obtain ⟨idx, hidx, heq⟩ := hch l h1
          refine ⟨idx, by dsimp only [ctxR]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
          dsimp only [ctxR]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
            ← List.getD_eq_getElem?_getD, heq]
        · rw [List.mem_singleton.mp h2]
          refine ⟨ctx.length, by dsimp only [ctxR]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
          dsimp only [ctxR]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          apply cplineq_ext
          · intro w; dsimp only [negSlab, q, litNegIneq]; simp only [↓reduceIte]; split <;> omega
          · dsimp only [negSlab, q, litNegIneq]; simp only [↓reduceIte]; omega
      obtain ⟨tR, hvR, hdR, hlR, hqR⟩ :=
        ih (chosen ++ [⟨v, true⟩]) ctxR r target hnd' hclR hLoR hHiR hchR hpar
      refine ⟨.branch q tL tR, ?_, ?_, ?_, ?_⟩
      · dsimp only [ctxL] at hvL
        dsimp only [ctxR] at hvR
        simp only [StabbingPlanesTree.isValid, hvL, hvR, Bool.and_self]
      · dsimp only [StabbingPlanesTree.depth, List.length_cons]; omega
      · dsimp only [StabbingPlanesTree.leaves, List.length_cons]
        rw [Nat.pow_succ, Nat.mul_two]; omega
      · dsimp only [spTreeQueryL1Max]
        exact Nat.max_le.mpr ⟨hq_l1, Nat.max_le.mpr ⟨hqL, hqR⟩⟩

private theorem spBinarySearch_l1 {n : Nat} {cnf : CNF n} (a : Fin n → Int)
    (D_sub L_sub Q_sub : Nat) (ctx0 : List (CPLineq n))
    (lo hi : Int)
    (hcont : ∀ (extra : List (CPLineq n)) (r : Int), lo ≤ r → r ≤ hi →
      FarkasDeriv cnf (ctx0 ++ extra) ⟨a, r⟩ →
      FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -r⟩ →
      ∃ t : StabbingPlanesTree n,
        t.isValid cnf (ctx0 ++ extra) = true ∧
        t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ spTreeQueryL1Max t ≤ Q_sub) :
    ∀ (span : Nat) (lo' : Int) (extra : List (CPLineq n)),
      lo ≤ lo' → lo' + (span : Int) ≤ hi →
      FarkasDeriv cnf (ctx0 ++ extra) ⟨a, lo'⟩ →
      FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -(lo' + (span : Int))⟩ →
      ∃ t : StabbingPlanesTree n,
        t.isValid cnf (ctx0 ++ extra) = true ∧
        t.depth ≤ (if span = 0 then 0 else Nat.log 2 span + 1) + D_sub ∧
        t.leaves ≤ (span + 1) * L_sub ∧
        spTreeQueryL1Max t ≤ max (lineqL1Norm ⟨a, 0⟩) Q_sub := by
  intro span
  induction span using Nat.strong_induction_on with
  | h span ih =>
      intro lo' extra hlo hhi dLo dHi
      if h0 : span = 0 then
        subst h0
        have dHi' : FarkasDeriv cnf (ctx0 ++ extra) ⟨fun v => -a v, -lo'⟩ :=
          dHi.cast (by apply cplineq_ext; intro _; rfl; dsimp only; omega)
        obtain ⟨t, hv, hd, hl, hq⟩ := hcont extra lo' hlo (by omega) dLo dHi'
        refine ⟨t, hv, ?_, ?_, Nat.le_trans hq (Nat.le_max_right _ _)⟩
        · simp only [↓reduceIte, Nat.zero_add]; exact hd
        · simp only [Nat.zero_add, Nat.one_mul]; exact hl
      else
        let mid : Nat := span / 2
        let midVal : Int := lo' + (mid : Int) + 1
        let q : CPLineq n := ⟨a, midVal⟩
        have hq_l1 : lineqL1Norm q = lineqL1Norm ⟨a, 0⟩ := rfl
        have hspanR : span - (mid + 1) < span := by dsimp only [mid]; omega
        have hspanL : mid < span := by dsimp only [mid]; omega
        have hctxL : (ctx0 ++ extra) ++ [q] = ctx0 ++ (extra ++ [q]) := List.append_assoc _ _ _
        have hctxR : (ctx0 ++ extra) ++ [negSlab q] = ctx0 ++ (extra ++ [negSlab q]) :=
          List.append_assoc _ _ _
        let dLoL : FarkasDeriv cnf (ctx0 ++ (extra ++ [q])) ⟨a, midVal⟩ :=
          (FarkasDeriv.pathLast cnf (ctx0 ++ extra) q).castCtx hctxL
        let dHiL : FarkasDeriv cnf (ctx0 ++ (extra ++ [q]))
            ⟨fun v => -a v, -(midVal + ((span - (mid + 1) : Nat) : Int))⟩ :=
          ((dHi.weaken [q]).cast (by
            apply cplineq_ext
            · intro _; rfl
            · dsimp only [midVal, mid]; omega)).castCtx hctxL
        obtain ⟨tL, hvL, hdL, hlL, hqL⟩ :=
          ih (span - (mid + 1)) hspanR midVal (extra ++ [q])
            (by dsimp only [midVal, mid]; omega) (by dsimp only [midVal, mid]; omega) dLoL dHiL
        let dLoR : FarkasDeriv cnf (ctx0 ++ (extra ++ [negSlab q])) ⟨a, lo'⟩ :=
          (dLo.weaken [negSlab q]).castCtx hctxR
        let dHiR : FarkasDeriv cnf (ctx0 ++ (extra ++ [negSlab q]))
            ⟨fun v => -a v, -(lo' + (mid : Int))⟩ :=
          ((FarkasDeriv.pathLast cnf (ctx0 ++ extra) (negSlab q)).cast (by
            apply cplineq_ext
            · intro _; rfl
            · dsimp only [negSlab, q, midVal]; omega)).castCtx hctxR
        obtain ⟨tR, hvR, hdR, hlR, hqR⟩ :=
          ih mid hspanL lo' (extra ++ [negSlab q]) hlo (by dsimp only [mid]; omega) dLoR dHiR
        rw [← hctxL] at hvL
        rw [← hctxR] at hvR
        have hlog_step : ∀ s : Nat, s < span → 2 * s ≤ span →
            (if s = 0 then 0 else Nat.log 2 s + 1) + 1 ≤ Nat.log 2 span + 1 := by
          intro s _ h2s
          split
          · omega
          · have : Nat.log 2 s + 1 ≤ Nat.log 2 span := nat_log2_double_le (by omega) h2s
            omega
        have hd1 := hlog_step (span - (mid + 1)) hspanR (by dsimp only [mid]; omega)
        have hd2 := hlog_step mid hspanL (by dsimp only [mid]; omega)
        refine ⟨.branch q tL tR, ?_, ?_, ?_, ?_⟩
        · simp only [StabbingPlanesTree.isValid, hvL, hvR, Bool.and_self]
        · simp only [StabbingPlanesTree.depth, h0, ↓reduceIte]; omega
        · dsimp only [StabbingPlanesTree.leaves]
          have hadd : (span - (mid + 1) + 1) * L_sub + (mid + 1) * L_sub = (span + 1) * L_sub := by
            rw [← Nat.add_mul]; congr 1; dsimp only [mid]; omega
          omega
        · dsimp only [spTreeQueryL1Max]
          rw [hq_l1]
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨hqL, hqR⟩⟩

private theorem spRefuteParitySubset {n D : Nat} (cnf : CNF n) (eqs : List (F2ParityEq n))
    (heqs_sub : ∀ e ∈ eqs, ∀ c ∈ parityClausesAux e.vars e.rhs, c ∈ cnf)
    (heqs_deg : ∀ e ∈ eqs, e.vars.length ≤ D) :
    ∀ (k : Nat) (S : List (F2ParityEq n)),
      S.length = k →
      (∀ e ∈ S, e ∈ eqs) →
      ∀ (M_val : Int) (ctx : List (CPLineq n)),
        FarkasDeriv cnf ctx ⟨eqSumCoeffs S, M_val⟩ →
        FarkasDeriv cnf ctx ⟨fun v => -eqSumCoeffs S v, -M_val⟩ →
        M_val % 2 ≠ (eqTrueCount S % 2 : Int) →
        let steps := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
        ∃ t : StabbingPlanesTree n,
          t.isValid cnf ctx = true ∧
          t.depth ≤ steps * (Nat.log 2 (k * D + 1) + 1) + D ∧
          t.leaves ≤ (k * D + 1) ^ steps * 2 ^ D ∧
          spTreeQueryL1Max t ≤ max 1 (k * D) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hk hsub M_val ctx dLo dHi hpar
      if hk0 : k = 0 then
        have hSnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hSnil
        have hMne : M_val ≠ 0 := by
          intro h0; subst h0; simp [eqTrueCount] at hpar
        by_cases hMp : 0 < M_val
        · have hcon : (⟨eqSumCoeffs ([] : List (F2ParityEq n)), M_val⟩ : CPLineq n).isContradiction =
              true := by
            dsimp only [CPLineq.isContradiction, eqSumCoeffs, eqVarCount]
            rw [Bool.and_eq_true]
            exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
          exact ⟨dLo.toLeaf, dLo.toLeaf_valid hcon, Nat.zero_le _, by
            dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.leaves]
            simp only [show k ≤ 1 by omega, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
            exact Nat.one_le_two_pow, Nat.zero_le _⟩
        · have hcon : (⟨fun v => -eqSumCoeffs ([] : List (F2ParityEq n)) v,
              -M_val⟩ : CPLineq n).isContradiction = true := by
            dsimp only [CPLineq.isContradiction, eqSumCoeffs, eqVarCount]
            rw [Bool.and_eq_true]
            exact ⟨List.all_eq_true.mpr fun _ _ => rfl, decide_eq_true (by omega)⟩
          exact ⟨dHi.toLeaf, dHi.toLeaf_valid hcon, Nat.zero_le _, by
            dsimp only [FarkasDeriv.toLeaf, StabbingPlanesTree.leaves]
            simp only [show k ≤ 1 by omega, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
            exact Nat.one_le_two_pow, Nat.zero_le _⟩
      else if hk1 : k = 1 then
        rcases S with _ | ⟨e, rest⟩
        · simp at hk; omega
        · have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hk; omega)
          subst hrest
          have he_in : e ∈ eqs := hsub e List.mem_cons_self
          have he_sub := heqs_sub e he_in
          have he_deg := heqs_deg e he_in
          have hcoef_eq : ∀ v : Fin n, eqSumCoeffs [e] v = if v ∈ e.vars then 1 else 0 := by
            intro v; dsimp only [eqSumCoeffs, eqVarCount]
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]; split <;> rfl
          let dLo' : FarkasDeriv cnf ctx ⟨fun v => if v ∈ e.vars then 1 else 0, M_val⟩ :=
            dLo.cast (by apply cplineq_ext; intro v; exact hcoef_eq v; rfl)
          let dHi' : FarkasDeriv cnf ctx ⟨fun v => if v ∈ e.vars then -1 else 0, -M_val⟩ :=
            dHi.cast (by
              apply cplineq_ext
              · intro v; dsimp only; rw [hcoef_eq v]; split <;> rfl
              · rfl)
          have hpar' : M_val % 2 ≠ (if e.rhs then 1 else 0) := by
            dsimp only [eqTrueCount] at hpar
            cases hrhs : e.rhs
            · simp only [hrhs, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
                ↓reduceIte] at hpar ⊢
              omega
            · simp only [hrhs, List.foldl_cons, List.foldl_nil, ↓reduceIte] at hpar ⊢
              omega
          obtain ⟨t, hv, hd, hl, hq⟩ := spRefuteParityEq cnf e.vars [] ctx M_val e.rhs e.nodup
            (fun c hc => by simpa using he_sub c hc) dLo' dHi' (fun _ h => by cases h) hpar'
          refine ⟨t, hv, ?_, ?_, Nat.le_trans hq (Nat.le_max_left _ _)⟩
          · simp only [show k ≤ 1 by omega, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            exact Nat.le_trans hd he_deg
          · simp only [show k ≤ 1 by omega, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
            exact Nat.le_trans hl (Nat.pow_le_pow_right (by decide : 1 ≤ 2) he_deg)
      else
        let half := k / 2
        let S₁ := S.take half
        let S₂ := S.drop half
        have hS_app : S₁ ++ S₂ = S := List.take_append_drop half S
        have hlen1 : S₁.length = half := by
          rw [List.length_take, hk]; exact Nat.min_eq_left (by omega)
        have hlen2 : S₂.length = k - half := by rw [List.length_drop, hk]
        have hsub1 : ∀ e ∈ S₁, e ∈ eqs := fun e he => hsub e (hS_app ▸ List.mem_append_left _ he)
        have hsub2 : ∀ e ∈ S₂, e ∈ eqs := fun e he => hsub e (hS_app ▸ List.mem_append_right _ he)
        let width := finNatSum (eqVarCount S₁) (List.finRange n)
        have hw_le : width ≤ k * D := by
          have h1 := finNatSum_eqVarCount_le S₁ (fun e he => heqs_deg e (hsub1 e he))
          rw [hlen1] at h1
          exact Nat.le_trans h1 (Nat.mul_le_mul_right D (by omega))
        have hL1_S1 : lineqL1Norm ⟨eqSumCoeffs S₁, 0⟩ ≤ k * D := by
          have heq : lineqL1Norm ⟨eqSumCoeffs S₁, 0⟩ = width := by
            dsimp only [lineqL1Norm, width, eqSumCoeffs]
            suffices ∀ vs : List (Fin n),
                vs.foldl (fun acc v => acc + (eqVarCount S₁ v : Int).natAbs) 0 =
                  finNatSum (eqVarCount S₁) vs from this (List.finRange n)
            intro vs
            induction vs with
            | nil => rfl
            | cons v vs ihv =>
                rw [foldl_nat_add_cons_m2 (fun u => (eqVarCount S₁ u : Int).natAbs),
                  finNatSum, Int.natAbs_natCast, ihv]
          rw [heq]; exact hw_le
        let subSteps := if k - half ≤ 1 then 0 else Nat.log 2 (k - half - 1) + 1
        have hsub1_steps : (if half ≤ 1 then 0 else Nat.log 2 (half - 1) + 1) ≤ subSteps := by
          dsimp only [subSteps]
          split
          · exact Nat.zero_le _
          · split
            · omega
            · have := Nat.log_mono_right (b := 2)
                (show half - 1 ≤ k - half - 1 by dsimp only [half]; omega)
              omega
        have hsub_lt : subSteps + 1 ≤ Nat.log 2 (k - 1) + 1 := by
          dsimp only [subSteps]
          split
          · omega
          · have : Nat.log 2 (k - half - 1) + 1 ≤ Nat.log 2 (k - 1) :=
              nat_log2_double_le (by dsimp only [half]; omega) (by dsimp only [half]; omega)
            omega
        let D_sub := subSteps * (Nat.log 2 (k * D + 1) + 1) + D
        let L_sub := (k * D + 1) ^ subSteps * 2 ^ D
        let Q_sub := max 1 (k * D)
        have hcont : ∀ (extra : List (CPLineq n)) (r : Int), 0 ≤ r → r ≤ (width : Int) →
            FarkasDeriv cnf (ctx ++ extra) ⟨eqSumCoeffs S₁, r⟩ →
            FarkasDeriv cnf (ctx ++ extra) ⟨fun v => -eqSumCoeffs S₁ v, -r⟩ →
            ∃ t : StabbingPlanesTree n,
              t.isValid cnf (ctx ++ extra) = true ∧
              t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ spTreeQueryL1Max t ≤ Q_sub := by
          intro extra r _ _ dLo1 dHi1
          if hp1 : r % 2 ≠ (eqTrueCount S₁ % 2 : Int) then
            obtain ⟨t, hv, hd, hl, hq⟩ :=
              ih half (by dsimp only [half]; omega) S₁ hlen1 hsub1 r (ctx ++ extra) dLo1 dHi1 hp1
            refine ⟨t, hv, ?_, ?_, ?_⟩
            · have hm1 := Nat.mul_le_mul hsub1_steps
                (Nat.add_le_add_right (Nat.log_mono_right (b := 2) (show half * D + 1 ≤ k * D + 1 by
                  have := Nat.mul_le_mul_right D (show half ≤ k by dsimp only [half]; omega)
                  omega)) 1)
              dsimp only [D_sub]; omega
            · have hpow1 := Nat.le_trans
                (Nat.pow_le_pow_left (show half * D + 1 ≤ k * D + 1 by
                  have := Nat.mul_le_mul_right D (show half ≤ k by dsimp only [half]; omega)
                  omega) _)
                (Nat.pow_le_pow_right (by omega : 1 ≤ k * D + 1) hsub1_steps)
              exact Nat.le_trans hl (Nat.mul_le_mul_right _ hpow1)
            · exact Nat.le_trans hq (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (Nat.mul_le_mul_right D (by dsimp only [half]; omega))
                  (Nat.le_max_right _ _)⟩)
          else
            have hp2 : (M_val - r) % 2 ≠ (eqTrueCount S₂ % 2 : Int) := by
              have htc : eqTrueCount S = eqTrueCount S₁ + eqTrueCount S₂ := by
                rw [← hS_app, eqTrueCount_append]
              rw [htc] at hpar; omega
            let dLo2 : FarkasDeriv cnf (ctx ++ extra) ⟨eqSumCoeffs S₂, M_val - r⟩ :=
              ((dLo.weaken extra).add dHi1).cast (by
                apply cplineq_ext
                · intro v
                  dsimp only [CPLineq.add, eqSumCoeffs]
                  have hc := eqVarCount_append S₁ S₂ v
                  rw [hS_app] at hc; rw [hc]; push_cast; omega
                · dsimp only [CPLineq.add]; omega)
            let dHi2 : FarkasDeriv cnf (ctx ++ extra)
                ⟨fun v => -eqSumCoeffs S₂ v, -(M_val - r)⟩ :=
              ((dHi.weaken extra).add dLo1).cast (by
                apply cplineq_ext
                · intro v
                  dsimp only [CPLineq.add, eqSumCoeffs]
                  have hc := eqVarCount_append S₁ S₂ v
                  rw [hS_app] at hc; rw [hc]; push_cast; omega
                · dsimp only [CPLineq.add]; omega)
            obtain ⟨t, hv, hd, hl, hq⟩ :=
              ih (k - half) (by dsimp only [half]; omega) S₂ hlen2 hsub2 (M_val - r) (ctx ++ extra)
                dLo2 dHi2 hp2
            refine ⟨t, hv, ?_, ?_, ?_⟩
            · have hm2 := Nat.mul_le_mul (Nat.le_refl subSteps)
                (Nat.add_le_add_right (Nat.log_mono_right (b := 2) (show (k - half) * D + 1 ≤ k * D + 1 by
                  have := Nat.mul_le_mul_right D (show k - half ≤ k by omega); omega)) 1)
              dsimp only [D_sub, subSteps] at hm2 ⊢; omega
            · have hpow2 := Nat.pow_le_pow_left (show (k - half) * D + 1 ≤ k * D + 1 by
                have := Nat.mul_le_mul_right D (show k - half ≤ k by omega); omega) subSteps
              exact Nat.le_trans hl (Nat.mul_le_mul_right _ hpow2)
            · exact Nat.le_trans hq (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (Nat.mul_le_mul_right D (by omega)) (Nat.le_max_right _ _)⟩)
        let dLo0 : FarkasDeriv cnf (ctx ++ []) ⟨eqSumCoeffs S₁, 0⟩ :=
          (farkasBoxLower cnf ctx (eqVarCount S₁)).castCtx (List.append_nil ctx).symm
        let dHi0 : FarkasDeriv cnf (ctx ++ [])
            ⟨fun v => -eqSumCoeffs S₁ v, -(0 + (width : Int))⟩ :=
          ((farkasBoxUpper cnf ctx (eqVarCount S₁)).cast (by
            apply cplineq_ext; intro _; rfl; dsimp only [width]; omega)).castCtx
            (List.append_nil ctx).symm
        obtain ⟨t, hv, hd, hl, hq⟩ := spBinarySearch_l1 (eqSumCoeffs S₁) D_sub L_sub Q_sub ctx
          0 (width : Int) hcont width 0 [] (Int.le_refl 0) (by omega) dLo0 dHi0
        rw [List.append_nil] at hv
        have hnk1 : ¬ k ≤ 1 := by omega
        refine ⟨t, hv, ?_, ?_, ?_⟩
        · simp only [hnk1, ↓reduceIte]
          have hlogw : (if width = 0 then 0 else Nat.log 2 width + 1) ≤
              Nat.log 2 (k * D + 1) + 1 := by
            split
            · exact Nat.zero_le _
            · have := Nat.log_mono_right (b := 2) (show width ≤ k * D + 1 by omega); omega
          have hm := Nat.mul_le_mul_right (Nat.log 2 (k * D + 1) + 1) hsub_lt
          rw [Nat.succ_mul] at hm
          dsimp only [D_sub] at hd; omega
        · simp only [hnk1, ↓reduceIte]
          have h1 : (width + 1) * L_sub ≤ (k * D + 1) ^ (subSteps + 1) * 2 ^ D := by
            have hm : (width + 1) * L_sub ≤ (k * D + 1) * L_sub :=
              Nat.mul_le_mul_right L_sub (by omega)
            calc (width + 1) * L_sub ≤ (k * D + 1) * L_sub := hm
              _ = (k * D + 1) ^ (subSteps + 1) * 2 ^ D := by
                dsimp only [L_sub]; rw [Nat.pow_succ]; ring
          have h2 := Nat.mul_le_mul_right (2 ^ D)
            (Nat.pow_le_pow_right (by omega : 1 ≤ k * D + 1) hsub_lt)
          exact Nat.le_trans hl (Nat.le_trans h1 h2)
        · exact Nat.le_trans hq (Nat.max_le.mpr ⟨Nat.le_trans hL1_S1 (Nat.le_max_right _ _),
            Nat.le_refl _⟩)

/-- **General Bounded-Width `𝔽_2` Linear System `SP*` Refutation (`spStar_refutes_f2_parity_system`):**
Any bounded-width (`≤ D`) `𝔽_2` parity system `eqs` witnessed unsatisfiable by a subset `S` of
`k` equations in which every variable has even multiplicity and the RHS count is odd admits an
explicit `SP*` refutation of `f2ParityCNF eqs` with `spQueryL1Max ≤ max 1 (k * D)`,
depth `≤ (Nat.log 2 (k + 1) + 2) * (Nat.log 2 (k * D + 1) + 1) + D`, and
leaves `≤ (k * D + 1) ^ (Nat.log 2 (k + 1) + 2) * 2 ^ D`. -/
theorem spStar_refutes_f2_parity_system {n D : Nat} (eqs S : List (F2ParityEq n))
    (hsub : ∀ e ∈ S, e ∈ eqs)
    (hdeg : ∀ e ∈ eqs, e.vars.length ≤ D)
    (heven : ∀ v : Fin n, eqVarCount S v % 2 = 0)
    (hodd : eqTrueCount S % 2 = 1) :
    let k := S.length
    let M := max 1 (k * D)
    let L := (k * D + 1) ^ (Nat.log 2 (k + 1) + 2) * 2 ^ D
    ∃ π : StabbingPlanesProof (f2ParityCNF eqs),
      spDepth π ≤ (Nat.log 2 (k + 1) + 2) * (Nat.log 2 (k * D + 1) + 1) + D ∧
      spLeaves π ≤ L ∧
      spQueryL1Max π ≤ M := by
  intro k M L
  let halfCount : Fin n → Nat := fun v => eqVarCount S v / 2
  let aHalf : Fin n → Int := fun v => (halfCount v : Int)
  let widthHalf := finNatSum halfCount (List.finRange n)
  have h2half : ∀ v : Fin n, 2 * halfCount v = eqVarCount S v := fun v => by
    have := Nat.div_add_mod (eqVarCount S v) 2
    rw [heven v, Nat.add_zero] at this
    exact this
  have hW_half : widthHalf ≤ k * D := by
    have hsum_le : widthHalf ≤ finNatSum (eqVarCount S) (List.finRange n) := by
      suffices ∀ vs : List (Fin n), finNatSum halfCount vs ≤ finNatSum (eqVarCount S) vs from
        this (List.finRange n)
      intro vs
      induction vs with
      | nil => exact Nat.le_refl 0
      | cons v vs ih =>
          rw [finNatSum, finNatSum]
          have : halfCount v ≤ eqVarCount S v := Nat.div_le_self _ 2
          omega
    have hfin := finNatSum_eqVarCount_le S (fun e he => hdeg e (hsub e he))
    exact Nat.le_trans hsum_le hfin
  have hL1_half : lineqL1Norm ⟨aHalf, 0⟩ ≤ k * D := by
    have heq : lineqL1Norm ⟨aHalf, 0⟩ = widthHalf := by
      dsimp only [lineqL1Norm, widthHalf, aHalf]
      suffices ∀ vs : List (Fin n),
          vs.foldl (fun acc v => acc + (halfCount v : Int).natAbs) 0 = finNatSum halfCount vs
          from this (List.finRange n)
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih =>
          rw [foldl_nat_add_cons_m2 (fun u => (halfCount u : Int).natAbs),
            finNatSum, Int.natAbs_natCast, ih]
    rw [heq]; exact hW_half
  have heqs_sub : ∀ e ∈ eqs, ∀ c ∈ parityClausesAux e.vars e.rhs, c ∈ f2ParityCNF eqs :=
    fun e he c hc => List.mem_flatMap.mpr ⟨e, he, hc⟩
  let stepsS := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
  have hsteps_le : stepsS + 1 ≤ Nat.log 2 (k + 1) + 2 := by
    dsimp only [stepsS]
    split
    · omega
    · have := Nat.log_mono_right (b := 2) (show k - 1 ≤ k + 1 by omega); omega
  let D_sub := stepsS * (Nat.log 2 (k * D + 1) + 1) + D
  let L_sub := (k * D + 1) ^ stepsS * 2 ^ D
  have hcont : ∀ (extra : List (CPLineq n)) (r : Int), 0 ≤ r → r ≤ (widthHalf : Int) →
      FarkasDeriv (f2ParityCNF eqs) ([] ++ extra) ⟨aHalf, r⟩ →
      FarkasDeriv (f2ParityCNF eqs) ([] ++ extra) ⟨fun v => -aHalf v, -r⟩ →
      ∃ t : StabbingPlanesTree n,
        t.isValid (f2ParityCNF eqs) ([] ++ extra) = true ∧
        t.depth ≤ D_sub ∧ t.leaves ≤ L_sub ∧ spTreeQueryL1Max t ≤ M := by
    intro extra r _ _ dLo dHi
    let dLo2 : FarkasDeriv (f2ParityCNF eqs) ([] ++ extra) ⟨eqSumCoeffs S, 2 * r⟩ :=
      (dLo.scale 2).cast (by
        apply cplineq_ext
        · intro v; dsimp only [CPLineq.scale, aHalf, eqSumCoeffs]
          have := h2half v; exact_mod_cast this
        · dsimp only [CPLineq.scale]; omega)
    let dHi2 : FarkasDeriv (f2ParityCNF eqs) ([] ++ extra)
        ⟨fun v => -eqSumCoeffs S v, -(2 * r)⟩ :=
      (dHi.scale 2).cast (by
        apply cplineq_ext
        · intro v; dsimp only [CPLineq.scale, aHalf, eqSumCoeffs]
          have hZ : ((2 : Nat) : Int) * (halfCount v : Int) = (eqVarCount S v : Int) := by
            exact_mod_cast h2half v
          rw [Int.mul_neg, hZ]
        · dsimp only [CPLineq.scale]; omega)
    have hpar2 : (2 * r) % 2 ≠ (eqTrueCount S % 2 : Int) := by
      have hoddZ : (eqTrueCount S : Int) % 2 = 1 := by exact_mod_cast hodd
      omega
    exact spRefuteParitySubset (f2ParityCNF eqs) eqs heqs_sub hdeg k S rfl hsub (2 * r)
      ([] ++ extra) dLo2 dHi2 hpar2
  let dLo0 : FarkasDeriv (f2ParityCNF eqs) ([] ++ []) ⟨aHalf, 0⟩ :=
    farkasBoxLower (f2ParityCNF eqs) [] halfCount
  let dHi0 : FarkasDeriv (f2ParityCNF eqs) ([] ++ [])
      ⟨fun v => -aHalf v, -(0 + (widthHalf : Int))⟩ :=
    (farkasBoxUpper (f2ParityCNF eqs) [] halfCount).cast (by
      apply cplineq_ext; intro _; rfl; dsimp only [widthHalf]; omega)
  obtain ⟨t, hv, hd, hl, hq⟩ := spBinarySearch_l1 aHalf D_sub L_sub M [] 0 (widthHalf : Int) hcont
    widthHalf 0 [] (Int.le_refl 0) (by omega) dLo0 dHi0
  refine ⟨⟨t, hv⟩, ?_, ?_, ?_⟩
  · dsimp only [spDepth]
    have hlogw : (if widthHalf = 0 then 0 else Nat.log 2 widthHalf + 1) ≤
        Nat.log 2 (k * D + 1) + 1 := by
      split
      · exact Nat.zero_le _
      · have := Nat.log_mono_right (b := 2) (show widthHalf ≤ k * D + 1 by omega); omega
    have hm := Nat.mul_le_mul_right (Nat.log 2 (k * D + 1) + 1) hsteps_le
    rw [Nat.succ_mul] at hm
    dsimp only [D_sub] at hd; omega
  · dsimp only [spLeaves, L]
    have h1 : (widthHalf + 1) * L_sub ≤ (k * D + 1) ^ (stepsS + 1) * 2 ^ D := by
      have hm : (widthHalf + 1) * L_sub ≤ (k * D + 1) * L_sub :=
        Nat.mul_le_mul_right L_sub (by omega)
      calc (widthHalf + 1) * L_sub ≤ (k * D + 1) * L_sub := hm
        _ = (k * D + 1) ^ (stepsS + 1) * 2 ^ D := by
          dsimp only [L_sub]; rw [Nat.pow_succ]; ring
    have h2 := Nat.mul_le_mul_right (2 ^ D)
      (Nat.pow_le_pow_right (by omega : 1 ≤ k * D + 1) hsteps_le)
    exact Nat.le_trans hl (Nat.le_trans h1 h2)
  · dsimp only [spQueryL1Max]
    exact Nat.le_trans hq (Nat.max_le.mpr ⟨Nat.le_trans hL1_half (Nat.le_max_right _ _),
      Nat.le_refl _⟩)

/-- **General Unsatisfiable Bounded-Width `𝔽_2` Linear System Quasipolynomial `CP` Upper Bound
(`cp_f2_linear_system_quasipoly_ub`):**
Compiling `spStar_refutes_f2_parity_system` through `spStar_to_cp_exact` yields a sharp
quasipolynomial Cutting Planes refutation of ANY unsatisfiable bounded-width (`≤ D`) `𝔽_2` parity
system `f2ParityCNF eqs` witnessed by an odd-sum subset `S` of `k` equations, with base `3(k D + 2)`
and exponent `≤ (Nat.log 2 (k + 1) + 2) * (Nat.log 2 (k * D + 1) + 1) + D`. -/
theorem cp_f2_linear_system_quasipoly_ub {n D : Nat} (eqs S : List (F2ParityEq n))
    (hsub : ∀ e ∈ S, e ∈ eqs)
    (hdeg : ∀ e ∈ eqs, e.vars.length ≤ D)
    (heven : ∀ v : Fin n, eqVarCount S v % 2 = 0)
    (hodd : eqTrueCount S % 2 = 1) :
    let k := S.length
    let M := max 1 (k * D)
    let L := (k * D + 1) ^ (Nat.log 2 (k + 1) + 2) * 2 ^ D
    let dp := (Nat.log 2 (k + 1) + 2) * (Nat.log 2 (k * D + 1) + 1) + D
    ∃ π_cp : CPProof (f2ParityCNF eqs),
      ∃ π_sp : StabbingPlanesProof (f2ParityCNF eqs),
        spLeaves π_sp ≤ L ∧
        spDepth π_sp ≤ dp ∧
        spQueryL1Max π_sp ≤ M ∧
        π_cp.size ≤
          (3 * π_sp.tree.totalFarkasTerms + (17 * (M + 1) + 3 * n + 13) * L) *
            (3 * (M + 1)) ^ (min dp (Nat.log 2 L)) + 1 := by
  intro k M L dp
  obtain ⟨π_sp, hdp, hlv, hqM⟩ := spStar_refutes_f2_parity_system eqs S hsub hdeg heven hodd
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π_sp hqM
  refine ⟨π_cp, π_sp, hlv, hdp, hqM, ?_⟩
  have hlog : Nat.log 2 (spLeaves π_sp) ≤ Nat.log 2 L := Nat.log_mono_right hlv
  have hmin : min (spDepth π_sp) (Nat.log 2 (spLeaves π_sp)) ≤ min dp (Nat.log 2 L) :=
    min_le_min hdp hlog
  refine Nat.le_trans hsz (Nat.add_le_add_right ?_ 1)
  exact Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul_left (17 * (M + 1) + 3 * n + 13) hlv) _)
    (Nat.pow_le_pow_right (by omega : 1 ≤ 3 * (M + 1)) hmin)

end PNP.FGIPRTWStabbingToCuttingPlanesSim
