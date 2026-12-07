/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.MonotoneUnsatCertificateCore

/-!
# Cutting Planes Monotone Real Interpolation, `UnsatCert`, & Weighted Real Approximators

This module develops the core monotone real-circuit interpolation, duality, threshold-cut
decomposition, clause-selector `UnsatCert`, and generic weighted real-approximator machinery
supporting Pudlák (1997), Haken–Cook (1999), and Hrubeš–Pudlák (2017 / 2018):

1. **Complement-Dual Monotone Real Circuits & Threshold-Cut Decomposition:**
   - `dualMRC`: constructs the exact size-preserving complement-dual `C*` of any
     `MonotoneRealCircuit n` satisfying `(dualMRC C).eval x = 1 - C.eval (fun v => !x v)`
     while preserving `WellFormed` and `AllBinaryMRC` (`dualMRC_spec`).
   - `mrc_gate_threshold_cut`: proves the Pudlák / Haken–Cook real-gate quantile threshold-cut
     lemma: any monotone non-decreasing binary gate `g(u, v)` separating finite sets `A` and `B`
     splits along any threshold `θ : ℚ` into sub-pairs `(A_L, B_L)` separated by `u` and
     `(A_R, B_R)` separated by `v`, with `A = A_L ∪ A_R` and `B = B_L ∪ B_R`.
   - `mrc_threshold_monotone_bool`: every threshold cut `x ↦ decide (θ ≤ C.eval x)` of a
     `MonotoneRealCircuit` is a monotone Boolean function.

2. **Symmetric Cutting Planes Real Feasible Interpolation (`cp_to_monotone_real_interpolant`):**
   - Formalizes `SplitCNF.zNegOnlyInB` (shared variables appearing only negatively in `clausesB`)
     and the exact 1-to-1 size-preserving variable-flip duality `flipDualSplitCNF` /
     `cp_flipDualSplit` on Cutting Planes proofs (`CPLineq`, `CPStep`, `CPProof`).
   - Unifies both polarity regimes (`S.zPosOnlyInA` and `S.zNegOnlyInB`) into
     `cp_to_monotone_real_interpolant`: any `CPProof S.toCNF` yields an explicit `WellFormed`,
     `AllBinaryMRC` `MonotoneRealCircuit nZ` of size
     `≤ max 1 (maxZLiterals ...) * π.size + 1` separating `Sat(A)` from `Sat(B)`.

3. **Monotone Unsatisfiability Certificate Problems (`UnsatCert_n`) & `CP` Extraction:**
   - **Global Clause-Selector `UnsatCert`:** defines `selectClauses U s`, `IsUnsatSelector U s`
     (proved monotone in `isUnsatSelector_monotone`), `IsSatSelector U s` (proved antitone in
     `isSatSelector_antitone`), and `IsClauseSelectorUnsatCert U sF C`. Proves
     `cp_to_clause_selector_unsatCert`: any `CPProof (selectClauses U sF)` yields an explicit
     `AllBinaryMRC` `MonotoneRealCircuit U.length` of size
     `≤ π.size + 3 * (selectClauses U sF).length + 2` outputting `≥ 1` on `sF` (and every
     superset) and `≤ 0` on every satisfiable clause subset `s`.
   - **Partitioned `(X₀, X₁)`-`UnsatCert`:** proves `cp_to_monotone_real_unsatCert`, extracting
     an `AllBinaryMRC` `IsRealUnsatCertificate cnf C` of size `≤ π.size + 3 * cnf.length + 2`
     for arbitrary non-split `cnf : CNF (n₀ + n₁)`, together with `hp_unsatCert_subcnf_projection`
     for promise-restricted sub-CNFs.

4. **Generic Weighted `RealApprox` & Erdős–Rado Sunflower-Plucking Engine (`GenRealApprox`):**
   - Parameterized over an arbitrary finite index type `ι` (`[DecidableEq ι]`), providing
     `GenRealApprox ι`, `ValidGenRealApprox`, `GenRealPluckChain`, `exists_genRealPluckChain`,
     and the gate-by-gate circuit approximation induction `gen_mrc_approx_circuit` shared by both
     graph-level and random-CNF lower bounds.

## Prior Art & Attribution

- External Lean 4 formalizations of Cutting Planes and monotone circuit lower bounds include
  `cslib-community/cslib-frontier` (`Logics/Propositional/CuttingPlanes/Interpolation.lean` for
  Boolean/monotone Cutting Planes interpolation and
  `Computability/Circuit/Monotone/Clique/Approximator.lean` for Boolean Clique monotone circuit
  lower bounds) and `open-goat/pequalnp-proofs` (`Search/Helpers/CP/TriDag.lean` for Cutting
  Planes `BPHP` lower bounds).
- Within this repository, this module builds directly on `PNP.PudlakRealMonotoneCore`,
  `PNP.PudlakCuttingPlanesLowerBound`, and `PNP.MonotoneUnsatCertificateCore`.

## References

- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, Journal of Symbolic Logic 62(3):981–998.
- Armin Haken and Stephen A. Cook (1999), *An exponential lower bound for the size of monotone
  real circuits*, Journal of Computer and System Sciences 58(2):326–335 / SIAM J. Comput.
  29(1):64–87.
- Pavel Hrubeš and Pavel Pudlák (2017 / 2018), *Random formulas, monotone circuits, and
  interpolation*, Proc. 58th IEEE FOCS, pp. 121–131 (2017) / J. ACM 65(4), Article 24 (2018).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CuttingPlanesRealInterpolationCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Complement-Dual Monotone Real Circuits & Threshold-Cut Decomposition -/

/-- Complement a Boolean assignment pointwise. -/
def flipAssign {n : Nat} (x : Assignment n) : Assignment n :=
  fun v => !(x v)

/-- `flipAssign` is an involution. -/
@[simp] theorem flipAssign_invol {n : Nat} (x : Assignment n) :
    flipAssign (flipAssign x) = x := by
  funext v; simp [flipAssign]

/-- `boolToRat (!b) = 1 - boolToRat b`. -/
theorem boolToRat_not (b : Bool) : boolToRat (!b) = 1 - boolToRat b := by
  cases b <;> norm_num [boolToRat]

/-- Complement-dual of an `MRCWire n`: maps constant `c` to `1 - c` and preserves variable and
gate references. -/
def dualMRCWire {n : Nat} : MRCWire n → MRCWire n
  | .const c => .const (1 - c)
  | .var v => .var v
  | .gate idx => .gate idx

/-- Complement-dual of an `MRCGate n`: conjugates each monotone operation `f` by `a ↦ 1 - a`,
preserving monotonicity (`a ≤ a' → 1 - a' ≤ 1 - a → 1 - f (1 - a) ≤ 1 - f (1 - a')`). -/
def dualMRCGate {n : Nat} : MRCGate n → MRCGate n
  | .unary f hf w =>
      .unary (fun a => 1 - f (1 - a))
        (fun _ _ h => sub_le_sub_left (hf _ _ (sub_le_sub_left h 1)) 1)
        (dualMRCWire w)
  | .binary g hg wL wR =>
      .binary (fun a b => 1 - g (1 - a) (1 - b))
        (fun _ _ _ _ ha hb =>
          sub_le_sub_left (hg _ _ _ _ (sub_le_sub_left ha 1) (sub_le_sub_left hb 1)) 1)
        (dualMRCWire wL) (dualMRCWire wR)

/-- Exact size-preserving complement-dual of a `MonotoneRealCircuit n`. -/
def dualMRC {n : Nat} (C : MonotoneRealCircuit n) : MonotoneRealCircuit n :=
  { gates := C.gates.map dualMRCGate
    output := dualMRCWire C.output }

private theorem dualMRCWire_valid {n bound : Nat} {w : MRCWire n} (hw : w.valid bound = true) :
    (dualMRCWire w).valid bound = true := by
  cases w <;> exact hw

private theorem dualMRCGate_valid {n bound : Nat} {g : MRCGate n} (hg : g.valid bound = true) :
    (dualMRCGate g).valid bound = true := by
  cases g with
  | unary _ _ w => exact dualMRCWire_valid hg
  | binary _ _ wL wR =>
      simp only [dualMRCGate, MRCGate.valid, Bool.and_eq_true] at hg ⊢
      exact ⟨dualMRCWire_valid hg.1, dualMRCWire_valid hg.2⟩

private theorem dualMRCWire_eval {n : Nat} (x : Assignment n) (vals : List ℚ)
    {w : MRCWire n} (hw : w.valid vals.length = true) :
    (dualMRCWire w).eval x (vals.map (fun q => 1 - q)) = 1 - w.eval (flipAssign x) vals := by
  cases w with
  | const c => simp [dualMRCWire, MRCWire.eval]
  | var v =>
      dsimp only [dualMRCWire, MRCWire.eval, flipAssign]
      rw [boolToRat_not]; ring
  | gate idx =>
      have hlt : idx < vals.length := of_decide_eq_true hw
      have hlt' : idx < (vals.map (fun q => 1 - q)).length := by rw [List.length_map]; exact hlt
      dsimp only [dualMRCWire, MRCWire.eval]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem hlt', List.getElem_map, Option.getD_some]

private theorem evalMRCGates_dual {n : Nat} (x : Assignment n) :
    ∀ (gs : List (MRCGate n)) (acc : List ℚ),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid (acc.length + i) = true) →
      evalMRCGates x (gs.map dualMRCGate) (acc.map (fun q => 1 - q)) =
        (evalMRCGates (flipAssign x) gs acc).map (fun q => 1 - q) := by
  intro gs
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
      intro acc hval
      have hg0 : g.valid acc.length = true := by
        simpa using hval 0 (Nat.zero_lt_succ _)
      have hstep : (dualMRCGate g).eval x (acc.map (fun q => 1 - q)) =
          1 - g.eval (flipAssign x) acc := by
        cases g with
        | unary f _ w =>
            dsimp only [dualMRCGate, MRCGate.eval]
            rw [dualMRCWire_eval x acc hg0]
            have h1 : 1 - (1 - w.eval (flipAssign x) acc) = w.eval (flipAssign x) acc := by ring
            rw [h1]
        | binary fn _ wL wR =>
            dsimp only [dualMRCGate, MRCGate.eval]
            simp only [MRCGate.valid, Bool.and_eq_true] at hg0
            rw [dualMRCWire_eval x acc hg0.1, dualMRCWire_eval x acc hg0.2]
            have h1 : 1 - (1 - wL.eval (flipAssign x) acc) = wL.eval (flipAssign x) acc := by ring
            have h2 : 1 - (1 - wR.eval (flipAssign x) acc) = wR.eval (flipAssign x) acc := by ring
            rw [h1, h2]
      simp only [List.map_cons, evalMRCGates, hstep]
      have hacc_eq :
          acc.map (fun q => 1 - q) ++ [1 - g.eval (flipAssign x) acc] =
            (acc ++ [g.eval (flipAssign x) acc]).map (fun q => 1 - q) := by
        simp [List.map_append]
      rw [hacc_eq]
      apply ih (acc ++ [g.eval (flipAssign x) acc])
      intro i hi
      have h1 := hval (i + 1) (Nat.succ_lt_succ hi)
      have hlen : (acc ++ [g.eval (flipAssign x) acc]).length + i = acc.length + (i + 1) := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [hlen]
      exact h1

/-- **Complement-Dual Monotone Real Circuit Specification:**
`dualMRC C` preserves `size`, `WellFormed`, and `AllBinaryMRC`, and computes
`(dualMRC C).eval x = 1 - C.eval (flipAssign x)` for every well-formed `C` and input `x`. -/
theorem dualMRC_spec {n : Nat} (C : MonotoneRealCircuit n) :
    (dualMRC C).size = C.size ∧
    (C.WellFormed → (dualMRC C).WellFormed) ∧
    (AllBinaryMRC C → AllBinaryMRC (dualMRC C)) ∧
    (C.WellFormed → ∀ x : Assignment n, (dualMRC C).eval x = 1 - C.eval (flipAssign x)) := by
  refine ⟨List.length_map _, fun hwf => ?_, fun hbin => ?_, fun hwf x => ?_⟩
  · refine ⟨?_, fun i hi => ?_⟩
    · dsimp only [dualMRC]; rw [List.length_map]; exact dualMRCWire_valid hwf.1
    · dsimp only [dualMRC] at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact dualMRCGate_valid (hwf.2 i hi)
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨fn, hmono, wL, wR, rfl⟩ := hbin g₀ hg₀
    exact ⟨_, _, dualMRCWire wL, dualMRCWire wR, rfl⟩
  · dsimp only [dualMRC, MonotoneRealCircuit.eval]
    have hgates := evalMRCGates_dual x C.gates [] (fun i hi => by
      simpa only [List.length_nil, Nat.zero_add] using hwf.2 i hi)
    simp only [List.map_nil] at hgates
    rw [hgates]
    have hlen : (evalMRCGates (flipAssign x) C.gates []).length = C.gates.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
    exact dualMRCWire_eval x _ (hlen.symm ▸ hwf.1)

/-- **Pudlák (1997) / Haken–Cook (1999) Real-Gate Threshold-Cut Lemma:**
For any monotone non-decreasing binary real gate `g : ℚ → ℚ → ℚ`, any two functions
`u v : α → ℚ`, any finite sets `A B : Finset α` strictly separated by `g (u ·) (v ·)`,
and any quantile threshold `θ : ℚ`, splitting `A` into `A_L = {x ∈ A | θ ≤ u x}`,
`A_R = {x ∈ A | u x ≤ θ}` and `B` into `B_L = {y ∈ B | u y < θ}`, `B_R = {y ∈ B | θ ≤ u y}`
covers `A = A_L ∪ A_R`, partitions `B = B_L ∪ B_R` (disjointly), strictly separates `(A_L, B_L)`
via `u`, and strictly separates `(A_R, B_R)` via `v`. -/
theorem mrc_gate_threshold_cut {α : Type*} [DecidableEq α]
    (g : ℚ → ℚ → ℚ) (hg : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    (u v : α → ℚ) (A B : Finset α)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, g (u y) (v y) < g (u x) (v x))
    (θ : ℚ) :
    let A_L := A.filter (fun x => θ ≤ u x)
    let A_R := A.filter (fun x => u x ≤ θ)
    let B_L := B.filter (fun y => u y < θ)
    let B_R := B.filter (fun y => θ ≤ u y)
    A = A_L ∪ A_R ∧
    B = B_L ∪ B_R ∧
    Disjoint B_L B_R ∧
    (∀ x ∈ A_L, ∀ y ∈ B_L, u y < u x) ∧
    (∀ x ∈ A_R, ∀ y ∈ B_R, v y < v x) := by
  intro A_L A_R B_L B_R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [A_L, A_R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases le_total θ (u x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · ext y
    simp only [B_L, B_R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      rcases lt_or_ge (u y) θ with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  · rw [Finset.disjoint_left]
    intro y hyL hyR
    have h1 := (Finset.mem_filter.mp hyL).2
    have h2 := (Finset.mem_filter.mp hyR).2
    exact not_lt_of_ge h2 h1
  · intro x hx y hy
    exact lt_of_lt_of_le (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  · intro x hx y hy
    have hxA := (Finset.mem_filter.mp hx).1
    have hux := (Finset.mem_filter.mp hx).2
    have hyB := (Finset.mem_filter.mp hy).1
    have huy := (Finset.mem_filter.mp hy).2
    have hux_le_uy : u x ≤ u y := le_trans hux huy
    by_contra hnot
    have hvx_le_vy : v x ≤ v y := le_of_not_gt hnot
    have hg_le : g (u x) (v x) ≤ g (u y) (v y) := hg _ _ _ _ hux_le_uy hvx_le_vy
    exact not_lt_of_ge hg_le (hsep x hxA y hyB)

/-- Every threshold cut `x ↦ decide (θ ≤ C.eval x)` of a `MonotoneRealCircuit n` is a monotone
Boolean function on `Assignment n`. -/
theorem mrc_threshold_monotone_bool {n : Nat} (C : MonotoneRealCircuit n) (θ : ℚ)
    {x y : Assignment n} (hxy : ∀ v, x v = true → y v = true)
    (hx : decide (θ ≤ C.eval x) = true) :
    decide (θ ≤ C.eval y) = true := by
  rw [decide_eq_true_eq] at hx ⊢
  exact le_trans hx (C.eval_monotone hxy)

/-! ## Section 2: Symmetric Cutting Planes Duality & Unified `CP` Real Interpolation -/

/-- Dual monotonicity hypothesis: every shared `z`-variable occurs only negatively in
`S.clausesB`. -/
def SplitCNF.zNegOnlyInB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesB, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = false

/-- Swap `X` (`nA`) and `Y` (`nB`) variable indices while fixing `Z` (`nZ`). -/
def flipDualVar {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) : Fin (nB + nA + nZ) :=
  if h1 : v.val < nA then
    ⟨nB + v.val, by omega⟩
  else if h2 : v.val < nA + nB then
    ⟨v.val - nA, by omega⟩
  else
    ⟨v.val, by omega⟩

/-- Dual literal map: swaps `X` and `Y` variable blocks and negates the sign of every shared
`Z`-literal. -/
def flipDualLit {nA nB nZ : Nat} (l : Lit (nA + nB + nZ)) : Lit (nB + nA + nZ) :=
  ⟨flipDualVar l.var, if isVarZ nA nB nZ l.var then !l.sign else l.sign⟩

/-- Apply `flipDualLit` across a clause. -/
def flipDualClause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) : Clause (nB + nA + nZ) :=
  c.map flipDualLit

private theorem flipDualVar_varX {nA nB nZ : Nat} (i : Fin nA) :
    flipDualVar (splitVarX nA nB nZ i) = splitVarY nB nA nZ i := by
  apply Fin.ext
  dsimp only [flipDualVar, splitVarX, splitVarY]
  simp only [i.isLt, ↓reduceDIte]

private theorem flipDualVar_varY {nA nB nZ : Nat} (j : Fin nB) :
    flipDualVar (splitVarY nA nB nZ j) = splitVarX nB nA nZ j := by
  apply Fin.ext
  dsimp only [flipDualVar, splitVarY, splitVarX]
  have h1 : ¬ (nA + j.val < nA) := by omega
  have h2 : nA + j.val < nA + nB := by omega
  simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem flipDualVar_varZ {nA nB nZ : Nat} (k : Fin nZ) :
    flipDualVar (splitVarZ nA nB nZ k) = splitVarZ nB nA nZ k := by
  apply Fin.ext
  dsimp only [flipDualVar, splitVarZ]
  have h1 : ¬ (nA + nB + k.val < nA) := by omega
  have h2 : ¬ (nA + nB + k.val < nA + nB) := by omega
  simp only [h1, h2, ↓reduceDIte]
  omega

private theorem flipDualVar_invol {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualVar (nA := nB) (nB := nA) (nZ := nZ) (flipDualVar v) = v := by
  apply Fin.ext
  dsimp only [flipDualVar]
  by_cases h1 : v.val < nA
  · have h1' : ¬ (nB + v.val < nB) := by omega
    have h2' : nB + v.val < nB + nA := by omega
    simp only [h1, ↓reduceDIte, h1', h2']
    omega
  · by_cases h2 : v.val < nA + nB
    · have h1' : v.val - nA < nB := by omega
      simp only [h1, h2, ↓reduceDIte, h1']
      omega
    · have h1' : ¬ (v.val < nB) := by omega
      have h2' : ¬ (v.val < nB + nA) := by omega
      simp only [h1, h2, ↓reduceDIte, h1', h2']

private theorem flipDualClause_isAClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hb : isBClause nA nB nZ c = true) :
    isAClause nB nA nZ (flipDualClause c) = true := by
  dsimp only [isAClause, flipDualClause]
  rw [List.all_map, List.all_eq_true]
  intro l hl
  have hl' := List.all_eq_true.mp hb l hl
  dsimp only [Function.comp, flipDualLit, isVarY, flipDualVar]
  dsimp only [isVarX] at hl'
  have hnotX : ¬ (l.var.val < nA) := by
    intro hlt; rw [decide_eq_true hlt] at hl'; cases hl'
  simp only [hnotX, ↓reduceDIte]
  split_ifs with h2
  · have hlt : ¬ (nB ≤ l.var.val - nA) := by omega
    simp only [hlt, decide_false, Bool.false_and, Bool.not_false]
  · have hge : ¬ (l.var.val < nB + nA) := by omega
    simp only [hge, decide_false, Bool.and_false, Bool.not_false]

private theorem flipDualClause_isBClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (ha : isAClause nA nB nZ c = true) :
    isBClause nB nA nZ (flipDualClause c) = true := by
  dsimp only [isBClause, flipDualClause]
  rw [List.all_map, List.all_eq_true]
  intro l hl
  have hl' := List.all_eq_true.mp ha l hl
  dsimp only [Function.comp, flipDualLit, isVarX, flipDualVar]
  dsimp only [isVarY] at hl'
  have hnotY : ¬ (nA ≤ l.var.val ∧ l.var.val < nA + nB) := by
    intro ⟨h1, h2⟩
    rw [decide_eq_true h1, decide_eq_true h2] at hl'; cases hl'
  split_ifs with h1 h2
  · have hge : ¬ (nB + l.var.val < nB) := by omega
    simp only [hge, decide_false, Bool.not_false]
  · exact False.elim (hnotY ⟨Nat.le_of_not_lt h1, h2⟩)
  · have hge : ¬ (l.var.val < nB) := by omega
    simp only [hge, decide_false, Bool.not_false]

/-- Dual `SplitCNF`: swaps `A` and `B` and flips the polarity of all shared `z`-variables. -/
def flipDualSplitCNF {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : SplitCNF nB nA nZ where
  clausesA := S.clausesB.map flipDualClause
  clausesB := S.clausesA.map flipDualClause
  onlyXZ := fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact flipDualClause_isAClause (S.onlyYZ c₀ hc₀)
  onlyYZ := fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact flipDualClause_isBClause (S.onlyXZ c₀ hc₀)

/-- If `SplitCNF.zNegOnlyInB S`, then `(flipDualSplitCNF S).zPosOnlyInA`. -/
theorem flipDualSplitCNF_zPosOnlyInA {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hneg : SplitCNF.zNegOnlyInB S) : (flipDualSplitCNF S).zPosOnlyInA := by
  intro c hc l hl hZ
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  have hZ₀ : isVarZ nA nB nZ l₀.var = true := by
    dsimp only [flipDualLit, flipDualVar, isVarZ] at hZ ⊢
    split_ifs at hZ with h1 h2
    · rw [decide_eq_true_eq] at hZ; simp at hZ; omega
    · rw [decide_eq_true_eq] at hZ; simp at hZ; omega
    · rw [decide_eq_true_eq] at hZ ⊢; simp at hZ ⊢; omega
  have hsign := hneg c₀ hc₀ l₀ hl₀ hZ₀
  dsimp only [flipDualLit]
  rw [hZ₀, hsign]; rfl

private theorem flipDualLit_eval {nA nB nZ : Nat} (l : Lit (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    (flipDualLit l).eval (splitAssign y x (flipAssign z)) =
      l.eval (splitAssign x y z) := by
  dsimp only [Lit.eval, flipDualLit, flipDualVar, isVarZ, splitAssign, flipAssign]
  by_cases h1 : l.var.val < nA
  · have hZ1 : decide (nA + nB ≤ l.var.val) = false := decide_eq_false (by omega)
    have h1' : ¬ (nB + l.var.val < nB) := by omega
    have h2' : nB + l.var.val < nB + nA := by omega
    simp only [h1, hZ1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, h1', h2',
      Nat.add_sub_cancel_left, Fin.eta]
  · by_cases h2 : l.var.val < nA + nB
    · have hZ1 : decide (nA + nB ≤ l.var.val) = false := decide_eq_false (by omega)
      have h1' : l.var.val - nA < nB := by omega
      simp only [h1, h2, hZ1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, h1', Fin.eta]
    · have hZ1 : decide (nA + nB ≤ l.var.val) = true := decide_eq_true (by omega)
      have h1' : ¬ (l.var.val < nB) := by omega
      have h2' : ¬ (l.var.val < nB + nA) := by omega
      simp only [h1, h2, hZ1, ↓reduceIte, ↓reduceDIte, h1', h2']
      have hsub : (⟨l.var.val - (nB + nA), by omega⟩ : Fin nZ) =
          ⟨l.var.val - (nA + nB), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hsub]
      cases l.sign <;> cases z ⟨l.var.val - (nA + nB), by omega⟩ <;> rfl

private theorem flipDualClause_eval {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    (flipDualClause c).eval (splitAssign y x (flipAssign z)) =
      c.eval (splitAssign x y z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [flipDualClause, List.map_cons, Clause.eval, List.any_cons] at ih ⊢
      rw [flipDualLit_eval, ih]

/-- Semantic equivalence of `(flipDualSplitCNF S).evalA` with `S.evalB` under `flipAssign z`. -/
theorem flipDualSplitCNF_evalA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (y : Assignment nB) (z : Assignment nZ) :
    (flipDualSplitCNF S).evalA y (flipAssign z) = S.evalB y z := by
  dsimp only [SplitCNF.evalA, SplitCNF.evalB, flipDualSplitCNF]
  suffices h : ∀ cs : CNF (nA + nB + nZ),
      CNF.eval (cs.map flipDualClause) (splitAssign y (fun _ => false) (flipAssign z)) =
        CNF.eval cs (splitAssign (fun _ => false) y z) from h S.clausesB
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      rw [flipDualClause_eval, ih]

/-- Semantic equivalence of `(flipDualSplitCNF S).evalB` with `S.evalA` under `flipAssign z`. -/
theorem flipDualSplitCNF_evalB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (z : Assignment nZ) :
    (flipDualSplitCNF S).evalB x (flipAssign z) = S.evalA x z := by
  dsimp only [SplitCNF.evalA, SplitCNF.evalB, flipDualSplitCNF]
  suffices h : ∀ cs : CNF (nA + nB + nZ),
      CNF.eval (cs.map flipDualClause) (splitAssign (fun _ => false) x (flipAssign z)) =
        CNF.eval cs (splitAssign x (fun _ => false) z) from h S.clausesA
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      rw [flipDualClause_eval, ih]

/-- Dual `CPLineq` under swapping `X ↔ Y` and substituting `z_k ↦ 1 - z'_k`:
transforms `∑ c_x x + ∑ c_y y + ∑ c_z z ≥ b` into
`∑ c_y y + ∑ c_x x + ∑ (-c_z) z' ≥ b - ∑ c_z`. -/
def flipDualLineq {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) : CPLineq (nB + nA + nZ) where
  coeffs := fun w =>
    if isVarZ nB nA nZ w then -(l.coeffs (flipDualVar w)) else l.coeffs (flipDualVar w)
  rhs := l.rhs - intSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k))

private theorem cplineq_ext_local {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr; funext v; exact hc v

private theorem intSum_zero_local {α : Type} :
    ∀ {l : List α} {f : α → Int}, (∀ a ∈ l, f a = 0) → intSum l f = 0
  | [], _, _ => intSum_nil _
  | a :: xs, f, h => by
      rw [intSum_cons, h a List.mem_cons_self,
        intSum_zero_local (fun x hx => h x (List.mem_cons_of_mem _ hx)), Int.zero_add]

private theorem intSum_single_finRange {n : Nat} (k₀ : Fin n) (val : Int) :
    intSum (List.finRange n) (fun k => if k = k₀ then val else 0) = val := by
  have hgo : ∀ (l : List (Fin n)), l.Nodup → k₀ ∈ l →
      intSum l (fun k => if k = k₀ then val else 0) = val := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a xs ih =>
        intro hnd hmem
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · simp only [↓reduceIte]
          have hz : intSum xs (fun k => if k = k₀ then val else 0) = 0 :=
            intSum_zero_local fun w hw => by
              have hne : w ≠ k₀ := fun h => hnot (h ▸ hw)
              simp [hne]
          rw [hz, Int.add_zero]
        · have hne : a ≠ k₀ := fun h => hnot (h ▸ hxs)
          simp only [hne, ↓reduceIte, Int.zero_add]
          exact ih hnd' hxs
  exact hgo (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k₀)

private theorem flipDualLineq_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) :
    flipDualLineq (l₁.add l₂) = (flipDualLineq l₁).add (flipDualLineq l₂) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, CPLineq.add]
    split_ifs <;> omega
  · dsimp only [flipDualLineq, CPLineq.add]
    rw [intSum_add]
    omega

private theorem flipDualLineq_scale {nA nB nZ : Nat} (c : Nat) (l : CPLineq (nA + nB + nZ)) :
    flipDualLineq (l.scale c) = (flipDualLineq l).scale c := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, CPLineq.scale]
    split_ifs with hz
    · rw [Int.mul_neg]
    · rfl
  · dsimp only [flipDualLineq, CPLineq.scale]
    rw [← intSum_mul_left, Int.mul_sub]

private theorem int_neg_ediv_of_emod_zero {a d : Int} (h : a % d = 0) :
    (-a) / d = -(a / d) := by
  have hd : a = d * (a / d) := by
    have := Int.mul_ediv_add_emod a d; omega
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hneg : -a = d * (-(a / d)) := by rw [Int.mul_neg, ← hd]
    rw [hneg, Int.mul_ediv_cancel_left _ hd0]

private theorem ceilDiv_sub_mul {b q : Int} {d : Nat} (hd : 0 < d) :
    ceilDiv (b - (d : Int) * q) d = ceilDiv b d - q := by
  dsimp only [ceilDiv]
  have hd0 : (d : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  have h1 : -(b - (d : Int) * q) = (-b) + (d : Int) * q := by omega
  rw [h1, Int.add_mul_ediv_left (-b) q hd0]
  omega

private theorem flipDualLineq_div {nA nB nZ : Nat} (d : Nat) (hd : 0 < d)
    (l : CPLineq (nA + nB + nZ)) (hdiv : ∀ v, l.coeffs v % (d : Int) = 0) :
    flipDualLineq (l.div d) = (flipDualLineq l).div d := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, CPLineq.div]
    split_ifs with hz
    · exact (int_neg_ediv_of_emod_zero (hdiv (flipDualVar w))).symm
    · rfl
  · dsimp only [flipDualLineq, CPLineq.div]
    have hsum_eq :
        intSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) =
          (d : Int) * intSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k) / (d : Int)) := by
      rw [intSum_mul_left]
      exact intSum_congr fun k _ => by
        have hmod := hdiv (splitVarZ nA nB nZ k)
        have h := Int.mul_ediv_add_emod (l.coeffs (splitVarZ nA nB nZ k)) (d : Int)
        omega
    rw [hsum_eq, ceilDiv_sub_mul hd]

private theorem flipDualLineq_clause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    flipDualLineq (clauseToCPLineq c) = clauseToCPLineq (flipDualClause c) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, clauseToCPLineq, flipDualClause]
    rw [intSum_map]
    by_cases hZ : isVarZ nB nA nZ w = true
    · simp only [hZ, ↓reduceIte]
      rw [← intSum_neg]
      apply intSum_congr
      intro l _
      have heq_iff : (l.var == flipDualVar w) = (flipDualVar l.var == w) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h; rw [h, flipDualVar_invol]
        · intro h; rw [← h, flipDualVar_invol]
      rw [heq_iff]
      by_cases hvar : flipDualVar l.var = w
      · have hZl : isVarZ nA nB nZ l.var = true := by
          have : l.var = flipDualVar w := by rw [← hvar, flipDualVar_invol]
          rw [this]
          dsimp only [flipDualVar, isVarZ] at hZ ⊢
          rw [decide_eq_true_eq] at hZ ⊢
          have h1 : ¬ (w.val < nB) := by omega
          have h2 : ¬ (w.val < nB + nA) := by omega
          simp only [h1, h2, ↓reduceDIte]
          omega
        simp only [flipDualLit, hZl, ↓reduceIte, hvar, beq_self_eq_true]
        cases l.sign <;> rfl
      · simp only [flipDualLit, beq_iff_eq, hvar, ↓reduceIte, Int.neg_zero]
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      apply intSum_congr
      intro l _
      have heq_iff : (l.var == flipDualVar w) = (flipDualVar l.var == w) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h; rw [h, flipDualVar_invol]
        · intro h; rw [← h, flipDualVar_invol]
      rw [heq_iff]
      by_cases hvar : flipDualVar l.var = w
      · have hnotZl : isVarZ nA nB nZ l.var = false := by
          have : l.var = flipDualVar w := by rw [← hvar, flipDualVar_invol]
          rw [this]
          dsimp only [flipDualVar, isVarZ] at hZ ⊢
          have hlt : w.val < nB + nA := by
            by_contra hge
            exact hZ (decide_eq_true (Nat.le_of_not_lt hge))
          by_cases h1 : w.val < nB
          · have hlt' : ¬ (nA + nB ≤ nA + w.val) := by omega
            simp only [h1, ↓reduceDIte, hlt', decide_false]
          · have hlt' : ¬ (nA + nB ≤ w.val - nB) := by omega
            simp only [h1, hlt, ↓reduceDIte, hlt', decide_false]
        simp only [flipDualLit, hnotZl, Bool.false_eq_true, ↓reduceIte, hvar, beq_self_eq_true]
      · simp only [flipDualLit, beq_iff_eq, hvar, ↓reduceIte]
  · dsimp only [flipDualLineq, clauseToCPLineq, flipDualClause]
    rw [intSum_map]
    have hswap :
        intSum (List.finRange nZ)
          (fun k => intSum c (fun l => if l.var == splitVarZ nA nB nZ k then
            (if l.sign then 1 else -1) else 0)) =
        intSum c (fun l => intSum (List.finRange nZ) (fun k =>
          if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)) := by
      induction c with
      | nil => simp [intSum_zero_local]
      | cons l ls ih =>
          simp only [intSum_cons]
          rw [intSum_add, ih]
    rw [hswap]
    have hinner :
        intSum c (fun l => intSum (List.finRange nZ) (fun k =>
          if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)) =
        intSum c (fun l => if isVarZ nA nB nZ l.var then (if l.sign then 1 else -1) else 0) := by
      apply intSum_congr
      intro l _
      by_cases hZ : isVarZ nA nB nZ l.var = true
      · simp only [hZ, ↓reduceIte]
        have hge : nA + nB ≤ l.var.val := of_decide_eq_true hZ
        let k₀ : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
        have heq :
            intSum (List.finRange nZ) (fun k =>
              if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) =
            intSum (List.finRange nZ) (fun k => if k = k₀ then (if l.sign then 1 else -1) else 0) := by
          apply intSum_congr
          intro k _
          have hiff : (l.var == splitVarZ nA nB nZ k) = decide (k = k₀) := by
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff, splitVarZ, Fin.val_mk, k₀]
            omega
          rw [hiff]
          by_cases hk : k = k₀ <;> simp [hk]
        rw [heq, intSum_single_finRange]
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
        apply intSum_zero_local
        intro k _
        have hne : (l.var == splitVarZ nA nB nZ k) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          apply hZ
          rw [heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
        simp [hne]
    rw [hinner]
    have hcomb :
        intSum c (fun l => if (flipDualLit l).sign then 0 else 1) =
        intSum c (fun l => if l.sign then 0 else 1) +
        intSum c (fun l => if isVarZ nA nB nZ l.var then (if l.sign then 1 else -1) else 0) := by
      rw [← intSum_add]
      apply intSum_congr
      intro l _
      dsimp only [flipDualLit]
      by_cases hZl : isVarZ nA nB nZ l.var = true
      · simp only [hZl, ↓reduceIte]; cases l.sign <;> rfl
      · have hZlf : isVarZ nA nB nZ l.var = false := Bool.eq_false_iff.mpr hZl
        simp only [hZlf, Bool.false_eq_true, ↓reduceIte]; cases l.sign <;> rfl
    omega

/-- Dual `CPStep` corresponding to `flipDualLineq` (swaps `axiomNonneg ↔ axiomUpper` on `Z`
variables, preserves step indices 1-to-1). -/
def flipDualCPStep {nA nB nZ : Nat} : CPStep (nA + nB + nZ) → CPStep (nB + nA + nZ)
  | .axiomNonneg v =>
      if isVarZ nA nB nZ v then .axiomUpper (flipDualVar v) else .axiomNonneg (flipDualVar v)
  | .axiomUpper v =>
      if isVarZ nA nB nZ v then .axiomNonneg (flipDualVar v) else .axiomUpper (flipDualVar v)
  | .axiomClause c => .axiomClause (flipDualClause c)
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

private theorem isVarZ_flipDualVar {nA nB nZ : Nat} (w : Fin (nB + nA + nZ)) :
    isVarZ nA nB nZ (flipDualVar w) = isVarZ nB nA nZ w := by
  dsimp only [isVarZ, flipDualVar]
  by_cases h1 : w.val < nB
  · simp only [h1, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · by_cases h2 : w.val < nB + nA
    · simp only [h1, h2, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · simp only [h1, h2, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem flipDualVar_beq_iff {nA nB nZ : Nat} (w : Fin (nB + nA + nZ))
    (v : Fin (nA + nB + nZ)) :
    (flipDualVar w == v) = (w == flipDualVar v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; rw [← h, flipDualVar_invol]
  · intro h; rw [h, flipDualVar_invol]

private theorem flipDualLineq_axiomNonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ))
    (prev : List (CPLineq (nA + nB + nZ))) (prev' : List (CPLineq (nB + nA + nZ))) :
    flipDualLineq (CPStep.ineq prev (.axiomNonneg v)) =
      CPStep.ineq prev' (flipDualCPStep (.axiomNonneg v)) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, flipDualCPStep, CPStep.ineq]
    have hZeq := isVarZ_flipDualVar (nA := nA) (nB := nB) (nZ := nZ) w
    rw [flipDualVar_beq_iff]
    by_cases hZ : isVarZ nA nB nZ v = true <;> by_cases hwZ : isVarZ nB nA nZ w = true
    · simp only [hZ, hwZ, ↓reduceIte]; split_ifs <;> rfl
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
      have hne : w ≠ flipDualVar v := by
        intro heq; rw [heq] at hwZ
        have hfv := isVarZ_flipDualVar (nA := nB) (nB := nA) (nZ := nZ) v
        rw [hfv, hZ] at hwZ; exact hwZ rfl
      simp [hne]
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
      have hne : w ≠ flipDualVar v := by
        intro heq; rw [heq] at hwZ
        have hfv := isVarZ_flipDualVar (nA := nB) (nB := nA) (nZ := nZ) v
        rw [hfv] at hwZ; exact hZ hwZ
      simp [hne]
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [flipDualLineq, flipDualCPStep, CPStep.ineq]
    by_cases hZ : isVarZ nA nB nZ v = true
    · simp only [hZ, ↓reduceIte]
      have hge : nA + nB ≤ v.val := of_decide_eq_true hZ
      let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
      have heq :
          intSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k == v then (1 : Int) else 0) =
          intSum (List.finRange nZ) (fun k => if k = k₀ then (1 : Int) else 0) := by
        apply intSum_congr; intro k _
        have hiff : (splitVarZ nA nB nZ k == v) = decide (k = k₀) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff, splitVarZ, Fin.val_mk, k₀]
          omega
        rw [hiff]
        by_cases hk : k = k₀ <;> simp [hk]
      rw [heq, intSum_single_finRange]; rfl
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      have hz :
          intSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k == v then (1 : Int) else 0) = 0 := by
        apply intSum_zero_local; intro k _
        have hne : (splitVarZ nA nB nZ k == v) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; apply hZ
          rw [← heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
        simp [hne]
      rw [hz]; rfl

private theorem flipDualLineq_axiomUpper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ))
    (prev : List (CPLineq (nA + nB + nZ))) (prev' : List (CPLineq (nB + nA + nZ))) :
    flipDualLineq (CPStep.ineq prev (.axiomUpper v)) =
      CPStep.ineq prev' (flipDualCPStep (.axiomUpper v)) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [flipDualLineq, flipDualCPStep, CPStep.ineq]
    rw [flipDualVar_beq_iff]
    by_cases hZ : isVarZ nA nB nZ v = true <;> by_cases hwZ : isVarZ nB nA nZ w = true
    · simp only [hZ, hwZ, ↓reduceIte]; split_ifs <;> rfl
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
      have hne : w ≠ flipDualVar v := by
        intro heq; rw [heq] at hwZ
        have hfv := isVarZ_flipDualVar (nA := nB) (nB := nA) (nZ := nZ) v
        rw [hfv, hZ] at hwZ; exact hwZ rfl
      simp [hne]
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
      have hne : w ≠ flipDualVar v := by
        intro heq; rw [heq] at hwZ
        have hfv := isVarZ_flipDualVar (nA := nB) (nB := nA) (nZ := nZ) v
        rw [hfv] at hwZ; exact hZ hwZ
      simp [hne]
    · simp only [hZ, hwZ, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [flipDualLineq, flipDualCPStep, CPStep.ineq]
    by_cases hZ : isVarZ nA nB nZ v = true
    · simp only [hZ, ↓reduceIte]
      have hge : nA + nB ≤ v.val := of_decide_eq_true hZ
      let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
      have heq :
          intSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k == v then (-1 : Int) else 0) =
          intSum (List.finRange nZ) (fun k => if k = k₀ then (-1 : Int) else 0) := by
        apply intSum_congr; intro k _
        have hiff : (splitVarZ nA nB nZ k == v) = decide (k = k₀) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff, splitVarZ, Fin.val_mk, k₀]
          omega
        rw [hiff]
        by_cases hk : k = k₀ <;> simp [hk]
      rw [heq, intSum_single_finRange]; rfl
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      have hz :
          intSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k == v then (-1 : Int) else 0) = 0 := by
        apply intSum_zero_local; intro k _
        have hne : (splitVarZ nA nB nZ k == v) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; apply hZ
          rw [← heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
        simp [hne]
      rw [hz]; rfl

private theorem flipDualLineq_zero {nA nB nZ : Nat} :
    flipDualLineq (CPLineq.zero (nA + nB + nZ)) = CPLineq.zero (nB + nA + nZ) := by
  apply cplineq_ext_local
  · intro w; dsimp only [flipDualLineq, CPLineq.zero]; split_ifs <;> rfl
  · dsimp only [flipDualLineq, CPLineq.zero]
    rw [intSum_zero_local (fun _ _ => rfl)]; rfl

private theorem getD_map_flipDualLineq {nA nB nZ : Nat}
    (prev : List (CPLineq (nA + nB + nZ))) (i : Nat) :
    (prev.map flipDualLineq).getD i (.zero _) = flipDualLineq (prev.getD i (.zero _)) := by
  by_cases hi : i < prev.length
  · have hi' : i < (prev.map flipDualLineq).length := by rw [List.length_map]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · have hge : prev.length ≤ i := Nat.le_of_not_lt hi
    have hge' : (prev.map flipDualLineq).length ≤ i := by rw [List.length_map]; exact hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge',
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    exact flipDualLineq_zero.symm

private theorem flipDualSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (ss : List (CPStep (nA + nB + nZ))) (prev : List (CPLineq (nA + nB + nZ))),
      cpStepsValid S.toCNF prev ss = true →
      cpStepsValid (flipDualSplitCNF S).toCNF (prev.map flipDualLineq) (ss.map flipDualCPStep) = true ∧
      cpRun (prev.map flipDualLineq) (ss.map flipDualCPStep) =
        (cpRun prev ss).map flipDualLineq := by
  intro ss
  induction ss with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have hstep_val : (flipDualCPStep s).isValid (flipDualSplitCNF S).toCNF
          (prev.map flipDualLineq) = true := by
        cases s with
        | axiomNonneg v =>
            dsimp only [flipDualCPStep]; split_ifs <;> rfl
        | axiomUpper v =>
            dsimp only [flipDualCPStep]; split_ifs <;> rfl
        | axiomClause c =>
            dsimp only [flipDualCPStep, CPStep.isValid] at hs_val ⊢
            rw [decide_eq_true_eq] at hs_val ⊢
            dsimp only [SplitCNF.toCNF, flipDualSplitCNF] at hs_val ⊢
            rcases List.mem_append.mp hs_val with hA | hB
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hA, rfl⟩)
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hB, rfl⟩)
        | add i j =>
            dsimp only [flipDualCPStep, CPStep.isValid] at hs_val ⊢
            rw [List.length_map]; exact hs_val
        | scale k i =>
            dsimp only [flipDualCPStep, CPStep.isValid] at hs_val ⊢
            rw [List.length_map]; exact hs_val
        | div d i =>
            simp only [flipDualCPStep, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hs_val ⊢
            refine ⟨⟨by rw [List.length_map]; exact hs_val.1.1, hs_val.1.2⟩, fun w _ => ?_⟩
            rw [getD_map_flipDualLineq]
            dsimp only [flipDualLineq]
            have hmod := hs_val.2 (flipDualVar w) (List.mem_finRange _)
            split_ifs with hZ
            · have hd : (prev.getD i (.zero _)).coeffs (flipDualVar w) =
                  (d : Int) * ((prev.getD i (.zero _)).coeffs (flipDualVar w) / (d : Int)) := by
                have := Int.mul_ediv_add_emod ((prev.getD i (.zero _)).coeffs (flipDualVar w)) (d : Int)
                omega
              have hneg : -((prev.getD i (.zero _)).coeffs (flipDualVar w)) =
                  (d : Int) * (-((prev.getD i (.zero _)).coeffs (flipDualVar w) / (d : Int))) := by
                rw [Int.mul_neg, ← hd]
              rw [hneg, Int.mul_emod_right]
            · exact hmod
      have hstep_ineq : (flipDualCPStep s).ineq (prev.map flipDualLineq) =
          flipDualLineq (s.ineq prev) := by
        cases s with
        | axiomNonneg v =>
            exact (flipDualLineq_axiomNonneg v prev (prev.map flipDualLineq)).symm
        | axiomUpper v =>
            exact (flipDualLineq_axiomUpper v prev (prev.map flipDualLineq)).symm
        | axiomClause c =>
            change (flipDualCPStep (.axiomClause c)).ineq [] =
              flipDualLineq ((CPStep.axiomClause c).ineq [])
            exact (flipDualLineq_clause c).symm
        | add i j =>
            dsimp only [flipDualCPStep, CPStep.ineq]
            rw [getD_map_flipDualLineq, getD_map_flipDualLineq, flipDualLineq_add]
        | scale k i =>
            dsimp only [flipDualCPStep, CPStep.ineq]
            rw [getD_map_flipDualLineq, flipDualLineq_scale]
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hs_val
            dsimp only [flipDualCPStep, CPStep.ineq]
            rw [getD_map_flipDualLineq,
              ← flipDualLineq_div d hs_val.1.2 _ (fun v => hs_val.2 v (List.mem_finRange v))]
      simp only [List.map_cons, cpStepsValid, cpRun, hstep_val, Bool.true_and, hstep_ineq]
      have hmap_snoc :
          prev.map flipDualLineq ++ [flipDualLineq (s.ineq prev)] =
            (prev ++ [s.ineq prev]).map flipDualLineq := by
        simp [List.map_append]
      rw [hmap_snoc]
      exact ih (prev ++ [s.ineq prev]) hss_val

/-- **Exact Size-Preserving Cutting Planes Split-Duality Theorem:**
Every `CPProof S.toCNF` transforms 1-to-1 into a `CPProof (flipDualSplitCNF S).toCNF` of
identical proof size. -/
def cp_flipDualSplit {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (π : CPProof S.toCNF) :
    CPProof (flipDualSplitCNF S).toCNF :=
  have hinv := flipDualSteps_inv S π.steps [] π.valid
  { steps := π.steps.map flipDualCPStep
    valid := hinv.1
    nonempty := by simp [π.nonempty]
    last_contra := by
      have hrun := hinv.2
      rw [List.map_nil] at hrun
      rw [List.length_map, hrun, getD_map_flipDualLineq]
      have hpi := π.last_contra
      dsimp only [CPLineq.isContradiction] at hpi ⊢
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpi ⊢
      refine ⟨fun w _ => ?_, ?_⟩
      · dsimp only [flipDualLineq]
        have h0 := hpi.1 (flipDualVar w) (List.mem_finRange _)
        rw [List.getD_eq_getElem?_getD] at h0
        split_ifs <;> simp [h0]
      · dsimp only [flipDualLineq]
        have hz : intSum (List.finRange nZ)
            (fun k => ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero _)).coeffs
              (splitVarZ nA nB nZ k)) = 0 :=
          intSum_zero_local fun k _ => hpi.1 _ (List.mem_finRange _)
        rw [hz, Int.sub_zero]; exact hpi.2 }

/-- Exact size preservation of `cp_flipDualSplit`. -/
theorem cp_flipDualSplit_size {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (π : CPProof S.toCNF) :
    (cp_flipDualSplit S π).size = π.size :=
  List.length_map _

/-- **Unified Pudlák (1997) `CP` → All-Binary Monotone Real Interpolant (`zPosOnlyInA ∨ zNegOnlyInB`):**
For ANY `S : SplitCNF nA nB nZ` whose shared variables `z` occur either only positively in
`S.clausesA` or only negatively in `S.clausesB`, any Cutting Planes refutation `π : CPProof S.toCNF`
constructively yields an explicit `WellFormed`, `AllBinaryMRC` `MonotoneRealCircuit nZ` of size
`≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1` (and
`≤ max 1 (maxZLiterals S.clausesA) * π.size + 1` in the `zPosOnlyInA` case) separating
`Sat(A(·, z))` (`≥ 1`) from `Sat(B(·, z))` (`≤ 0`). -/
theorem cp_to_monotone_real_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : CPProof S.toCNF) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧
      AllBinaryMRC I ∧
      I.size ≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  rcases hmono with hposA | hnegB
  · have hinterp := cp_extracts_monotone_real_interpolant S hposA π
    obtain ⟨hwf, hsz, hsep⟩ := hinterp
    let I0 := extractCPRealInterpolant S π
    let I := normalizeToBinaryMRC I0
    obtain ⟨hIsz, hIbin, hIwf, hIeval⟩ := normalizeToBinaryMRC_spec I0
    refine ⟨I, hIwf hwf, hIbin, ?_, ?_⟩
    · have hmax : max 1 (maxZLiterals S.clausesA) ≤
          max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) :=
        max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hmul := Nat.mul_le_mul_right π.size hmax
      change I0.size ≤ _ at hsz
      rw [hIsz]
      omega
    · refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [hIeval]; exact hsep.1 z hz
      · rw [hIeval]; exact hsep.2 z hz
  · let S' := flipDualSplitCNF S
    let π' := cp_flipDualSplit S π
    have hposA' : S'.zPosOnlyInA := flipDualSplitCNF_zPosOnlyInA hnegB
    have hinterp := cp_extracts_monotone_real_interpolant S' hposA' π'
    obtain ⟨hwf', hsz', hsep'⟩ := hinterp
    let I0 := normalizeToBinaryMRC (extractCPRealInterpolant S' π')
    obtain ⟨h0sz, h0bin, h0wf, h0eval⟩ := normalizeToBinaryMRC_spec (extractCPRealInterpolant S' π')
    let I := dualMRC I0
    obtain ⟨hIsz, hIwf, hIbin, hIeval⟩ := dualMRC_spec I0
    have hmaxZ_eq : maxZLiterals S'.clausesA = maxZLiterals S.clausesB := by
      have hz_len : ∀ c : Clause (nA + nB + nZ),
          (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c)).length =
            (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length := by
        intro c
        induction c with
        | nil => rfl
        | cons l ls ih =>
            rw [flipDualClause, List.map_cons]
            dsimp only [zVarsOfClause, flipDualLit, flipDualVar]
            by_cases h1 : l.var.val < nA
            · have hnot1 : ¬ (nA + nB ≤ l.var.val) := by omega
              have hnot2 : ¬ (nB + nA ≤ nB + l.var.val) := by omega
              simp only [h1, hnot1, hnot2, ↓reduceDIte]
              exact ih
            · by_cases h2 : l.var.val < nA + nB
              · have hnot1 : ¬ (nA + nB ≤ l.var.val) := by omega
                have hnot2 : ¬ (nB + nA ≤ l.var.val - nA) := by omega
                simp only [h1, h2, hnot1, hnot2, ↓reduceDIte]
                exact ih
              · have hge1 : nA + nB ≤ l.var.val := Nat.le_of_not_lt h2
                have hge2 : nB + nA ≤ l.var.val := by omega
                simp only [h1, h2, hge1, hge2, ↓reduceDIte, List.length_cons]
                exact congrArg Nat.succ ih
      dsimp only [maxZLiterals, S', flipDualSplitCNF]
      rw [List.foldl_map]
      suffices hfold : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
          cs.foldl (fun m c => max m (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c)).length) init =
          cs.foldl (fun m c => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) init from
        hfold S.clausesB 0
      intro cs
      induction cs with
      | nil => intro init; rfl
      | cons c cs ih =>
          intro init; simp only [List.foldl_cons, hz_len c, ih]
    refine ⟨I, hIwf (h0wf hwf'), hIbin h0bin, ?_, ?_⟩
    · have hmax : max 1 (maxZLiterals S'.clausesA) ≤
          max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) := by
        rw [hmaxZ_eq]
        exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hmul := Nat.mul_le_mul_right π.size hmax
      have hpisz : π'.size = π.size := cp_flipDualSplit_size S π
      rw [hpisz] at hsz'
      change (extractCPRealInterpolant S' π').size ≤ _ at hsz'
      rw [hIsz, h0sz]
      omega
    · refine ⟨fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ => ?_⟩
      · rw [hIeval (h0wf hwf') z, h0eval (flipAssign z)]
        have hB' : S'.evalB x (flipAssign z) = true := by
          rw [flipDualSplitCNF_evalB]; exact hx
        have hle0 := hsep'.2 (flipAssign z) ⟨x, hB'⟩
        linarith
      · rw [hIeval (h0wf hwf') z, h0eval (flipAssign z)]
        have hA' : S'.evalA y (flipAssign z) = true := by
          rw [flipDualSplitCNF_evalA]; exact hy
        have hge1 := hsep'.1 (flipAssign z) ⟨y, hA'⟩
        linarith

/-! ## Section 3: Monotone `UnsatCert_n` (Global Clause-Selector & Partitioned `(X₀, X₁)`) -/

/-- Select the sub-CNF of an ambient clause universe `U : List (Clause N)` active under
indicator vector `s : Assignment U.length`. -/
def selectClauses {N : Nat} (U : List (Clause N)) (s : Assignment U.length) : CNF N :=
  ((List.finRange U.length).filter (fun i => s i)).map (fun i => U[i.val]'i.isLt)

/-- Membership characterization for `selectClauses U s`. -/
theorem mem_selectClauses_iff {N : Nat} (U : List (Clause N)) (s : Assignment U.length)
    (c : Clause N) :
    c ∈ selectClauses U s ↔ ∃ i : Fin U.length, s i = true ∧ U[i.val]'i.isLt = c := by
  dsimp only [selectClauses]
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (List.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hsi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hsi⟩, rfl⟩

/-- Exact evaluation characterization for `selectClauses U s`. -/
theorem selectClauses_eval_iff {N : Nat} (U : List (Clause N)) (s : Assignment U.length)
    (α : Assignment N) :
    (selectClauses U s).eval α = true ↔
      ∀ i : Fin U.length, s i = true → (U[i.val]'i.isLt).eval α = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i hsi
    exact h _ ((mem_selectClauses_iff U s _).mpr ⟨i, hsi, rfl⟩)
  · intro h c hc
    obtain ⟨i, hsi, rfl⟩ := (mem_selectClauses_iff U s c).mp hc
    exact h i hsi

/-- Global monotone unsatisfiability predicate over clause-selector vectors `s` in universe `U`. -/
def IsUnsatSelector {N : Nat} (U : List (Clause N)) (s : Assignment U.length) : Prop :=
  (selectClauses U s).Unsatisfiable

/-- Satisfiability predicate over clause-selector vectors `s` in universe `U`. -/
def IsSatSelector {N : Nat} (U : List (Clause N)) (s : Assignment U.length) : Prop :=
  ∃ α : Assignment N, (selectClauses U s).eval α = true

/-- **Monotonicity of `UnsatCert`:** adding clauses preserves unsatisfiability. -/
theorem isUnsatSelector_monotone {N : Nat} (U : List (Clause N))
    {s₁ s₂ : Assignment U.length} (hle : ∀ i, s₁ i = true → s₂ i = true)
    (hU : IsUnsatSelector U s₁) : IsUnsatSelector U s₂ := by
  intro α
  cases h : (selectClauses U s₂).eval α with
  | false => rfl
  | true =>
      exfalso
      have hsat1 : (selectClauses U s₁).eval α = true :=
        (selectClauses_eval_iff U s₁ α).mpr fun i hi =>
          (selectClauses_eval_iff U s₂ α).mp h i (hle i hi)
      have hf := hU α
      rw [hsat1] at hf; cases hf

/-- **Anti-monotonicity of satisfiability:** removing clauses preserves satisfiability. -/
theorem isSatSelector_antitone {N : Nat} (U : List (Clause N))
    {s₁ s₂ : Assignment U.length} (hle : ∀ i, s₁ i = true → s₂ i = true)
    (hS : IsSatSelector U s₂) : IsSatSelector U s₁ := by
  obtain ⟨α, hα⟩ := hS
  exact ⟨α, (selectClauses_eval_iff U s₁ α).mpr fun i hi =>
    (selectClauses_eval_iff U s₂ α).mp hα i (hle i hi)⟩

/-- **Clause-Selector Monotone Real `UnsatCert(F)`:**
A well-formed, all-binary `MonotoneRealCircuit U.length` that outputs `≥ 1` on `sF` (and every
superset `s ≥ sF`) and `≤ 0` on every satisfiable clause subset `s`. -/
def IsClauseSelectorUnsatCert {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) (C : MonotoneRealCircuit U.length) : Prop :=
  C.WellFormed ∧
  AllBinaryMRC C ∧
  SeparatesMRC C (fun s => ∀ i, sF i = true → s i = true) (IsSatSelector U)

/-- SplitCNF encoding the clause-selector `UnsatCert` problem for active subset `sF` of `U`:
`clausesA` asserts `z_i` for every active `i` (`sF i = true`), and `clausesB` asserts
`U[i](α) ∨ ¬z_i` for every `i : Fin U.length`. -/
def selectorSplitCNF {N : Nat} (U : List (Clause N)) (sF : Assignment U.length) :
    SplitCNF 0 N U.length where
  clausesA := ((List.finRange U.length).filter (fun i => sF i)).map
    (fun i => [⟨splitVarZ 0 N U.length i, true⟩])
  clausesB := (List.finRange U.length).map
    (fun i => (U[i.val]'i.isLt).map (fun l => ⟨splitVarY 0 N U.length l.var, l.sign⟩) ++
      [⟨splitVarZ 0 N U.length i, false⟩])
  onlyXZ := fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [isAClause, isVarY, splitVarZ]
    have hnot : ¬ (0 + N + i.val < 0 + N) := by omega
    simp [hnot]
  onlyYZ := fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [isBClause]
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun l hl => ?_, ?_⟩
    · obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl
      dsimp only [isVarX, splitVarY]; simp
    · dsimp only [isVarX, splitVarZ]; simp

private theorem selectorSplitCNF_zPosOnlyInA {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) : (selectorSplitCNF U sF).zPosOnlyInA := by
  intro c hc l hl _
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hl]

private theorem selectorSplitCNF_maxZ_le_one {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) :
    maxZLiterals (nA := 0) (nB := N) (nZ := U.length) (selectorSplitCNF U sF).clausesA ≤ 1 := by
  refine maxZLiterals_le_of_all fun c hc => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  dsimp only [zVarsOfClause, splitVarZ]
  have hge : 0 + N ≤ 0 + N + i.val := by omega
  simp [hge]

private theorem selectorSplitCNF_evalA_iff {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) (x : Assignment 0) (z : Assignment U.length) :
    (selectorSplitCNF U sF).evalA x z = true ↔ ∀ i : Fin U.length, sF i = true → z i = true := by
  dsimp only [SplitCNF.evalA, selectorSplitCNF]
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i hsi
    have hmem : ([⟨splitVarZ 0 N U.length i, true⟩] : Clause (0 + N + U.length)) ∈
        ((List.finRange U.length).filter (fun i => sF i)).map
          (fun i => ([⟨splitVarZ 0 N U.length i, true⟩] : Clause (0 + N + U.length))) :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hsi⟩, rfl⟩
    have hc := h _ hmem
    simpa [Clause.eval, Lit.eval, splitAssign, splitVarZ] using hc
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hsi := (List.mem_filter.mp hi).2
    simpa [Clause.eval, Lit.eval, splitAssign, splitVarZ] using h i hsi

private theorem selectorSplitCNF_evalB_iff {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) (α : Assignment N) (z : Assignment U.length) :
    (selectorSplitCNF U sF).evalB α z = true ↔ (selectClauses U z).eval α = true := by
  dsimp only [SplitCNF.evalB, selectorSplitCNF]
  rw [CNF.eval_eq_true_iff, selectClauses_eval_iff]
  have hfun : ∀ l : Lit N,
      (⟨splitVarY 0 N U.length l.var, l.sign⟩ : Lit (0 + N + U.length)).eval
        (splitAssign (fun _ => false) α z) = l.eval α := fun l => by
    dsimp only [Lit.eval, splitAssign, splitVarY]
    simp [l.var.isLt]
  constructor
  · intro h i hzi
    have hmem :
        ((U[i.val]'i.isLt).map (fun l => (⟨splitVarY 0 N U.length l.var, l.sign⟩ : Lit (0 + N + U.length))) ++
          [⟨splitVarZ 0 N U.length i, false⟩]) ∈
        (List.finRange U.length).map
          (fun i => (U[i.val]'i.isLt).map (fun l => ⟨splitVarY 0 N U.length l.var, l.sign⟩) ++
            [⟨splitVarZ 0 N U.length i, false⟩]) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hc := h _ hmem
    rw [Clause.eval, List.any_append, Bool.or_eq_true] at hc
    rcases hc with h1 | h2
    · rw [List.any_map, List.any_eq_true] at h1
      rw [Clause.eval, List.any_eq_true]
      obtain ⟨l, hl, hlev⟩ := h1
      exact ⟨l, hl, by simpa [hfun l] using hlev⟩
    · exfalso
      have hfalse : ([⟨splitVarZ 0 N U.length i, false⟩] : Clause (0 + N + U.length)).any
          (fun l => l.eval (splitAssign (fun _ => false) α z)) = false := by
        simp [Lit.eval, splitAssign, splitVarZ, hzi]
      rw [hfalse] at h2; cases h2
  · intro h c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    rw [Clause.eval, List.any_append, Bool.or_eq_true]
    cases hzi : z i with
    | false =>
        right
        simp [Lit.eval, splitAssign, splitVarZ, hzi]
    | true =>
        left
        rw [List.any_map, List.any_eq_true]
        have hev := h i hzi
        rw [Clause.eval, List.any_eq_true] at hev
        obtain ⟨l, hl, hlev⟩ := hev
        exact ⟨l, hl, by simpa [hfun l] using hlev⟩

/-- Embed a `CPLineq N` into the `Y`-variables of `CPLineq (0 + N + M)` (with zero `Z`-coeffs). -/
private def embedSelectorLineq {N M : Nat} (l : CPLineq N) : CPLineq (0 + N + M) where
  coeffs := fun w => if h : w.val < N then l.coeffs ⟨w.val, h⟩ else 0
  rhs := l.rhs

private theorem embedSelectorLineq_zero {N M : Nat} :
    embedSelectorLineq (M := M) (CPLineq.zero N) = CPLineq.zero (0 + N + M) := by
  apply cplineq_ext_local
  · intro w; dsimp only [embedSelectorLineq, CPLineq.zero]; split_ifs <;> rfl
  · rfl

private theorem embedSelectorLineq_clause_eq_add {N : Nat} (U : List (Clause N)) (i : Fin U.length) :
    (clauseToCPLineq ([⟨splitVarZ 0 N U.length i, true⟩] : Clause (0 + N + U.length))).add
      (clauseToCPLineq ((U[i.val]'i.isLt).map (fun l => ⟨splitVarY 0 N U.length l.var, l.sign⟩) ++
        [⟨splitVarZ 0 N U.length i, false⟩])) =
      embedSelectorLineq (M := U.length) (clauseToCPLineq (U[i.val]'i.isLt)) := by
  apply cplineq_ext_local
  · intro w
    dsimp only [CPLineq.add, clauseToCPLineq, embedSelectorLineq]
    rw [intSum_append, intSum_map]
    simp only [intSum_cons, intSum_nil, Int.add_zero, ↓reduceIte, Bool.false_eq_true]
    have hsplit :
        (if splitVarZ 0 N U.length i == w then (1 : Int) else 0) +
        (intSum (U[i.val]'i.isLt) (fun l =>
          if splitVarY 0 N U.length l.var == w then (if l.sign then 1 else -1) else 0) +
          if splitVarZ 0 N U.length i == w then -1 else 0) =
        intSum (U[i.val]'i.isLt) (fun l =>
          if splitVarY 0 N U.length l.var == w then (if l.sign then 1 else -1) else 0) := by
      split_ifs <;> omega
    rw [hsplit]
    split_ifs with hw
    · apply intSum_congr
      intro l _
      have heq : (splitVarY 0 N U.length l.var == w) = (l.var == ⟨w.val, hw⟩) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, Fin.ext_iff, splitVarY, Fin.val_mk]; omega
      rw [heq]
    · apply intSum_zero_local
      intro l _
      have hne : (splitVarY 0 N U.length l.var == w) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have hlt := l.var.isLt
        have hval : 0 + l.var.val = w.val := congrArg Fin.val heq
        omega
      simp [hne]
  · dsimp only [CPLineq.add, clauseToCPLineq, embedSelectorLineq]
    rw [intSum_append, intSum_map]
    simp only [intSum_cons, intSum_nil, Int.add_zero, ↓reduceIte, Bool.false_eq_true]
    omega

private structure SelTrace {N : Nat} (U : List (Clause N)) (sF : Assignment U.length) where
  steps : List (CPStep (0 + N + U.length))
  valid : cpStepsValid (selectorSplitCNF U sF).toCNF [] steps = true

private def SelTrace.push {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr : SelTrace U sF) (s : CPStep (0 + N + U.length))
    (hs : s.isValid (selectorSplitCNF U sF).toCNF (cpRun [] tr.steps) = true) : SelTrace U sF where
  steps := tr.steps ++ [s]
  valid := by
    have hgo : ∀ (ss : List (CPStep (0 + N + U.length))) (prev : List (CPLineq (0 + N + U.length))),
        cpStepsValid (selectorSplitCNF U sF).toCNF prev ss = true →
        s.isValid (selectorSplitCNF U sF).toCNF (cpRun prev ss) = true →
        cpStepsValid (selectorSplitCNF U sF).toCNF prev (ss ++ [s]) = true := by
      intro ss
      induction ss with
      | nil => intro prev _ h; dsimp only [cpRun] at h; simp [cpStepsValid, h]
      | cons a rest ih =>
          intro prev hv hs'
          simp only [List.cons_append, cpStepsValid, Bool.and_eq_true] at hv ⊢
          exact ⟨hv.1, ih _ hv.2 hs'⟩
    exact hgo tr.steps [] tr.valid hs

private theorem cpRun_snoc_local {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n))
    (s : CPStep n) :
    cpRun prev (ss ++ [s]) = cpRun prev ss ++ [s.ineq (cpRun prev ss)] := by
  induction ss generalizing prev with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, cpRun, ih]

private theorem SelTrace.push_getD {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr : SelTrace U sF) (s : CPStep (0 + N + U.length))
    (hs : s.isValid (selectorSplitCNF U sF).toCNF (cpRun [] tr.steps) = true) :
    (cpRun [] (tr.push s hs).steps).getD tr.steps.length (.zero _) =
      s.ineq (cpRun [] tr.steps) := by
  dsimp only [SelTrace.push]
  rw [cpRun_snoc_local]
  have hlen : (cpRun [] tr.steps).length = tr.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

private theorem SelTrace.push_prefix {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr : SelTrace U sF) (s : CPStep (0 + N + U.length))
    (hs : s.isValid (selectorSplitCNF U sF).toCNF (cpRun [] tr.steps) = true)
    (k : Nat) (hk : k < tr.steps.length) :
    (cpRun [] (tr.push s hs).steps).getD k (.zero _) =
      (cpRun [] tr.steps).getD k (.zero _) := by
  dsimp only [SelTrace.push]
  rw [cpRun_snoc_local]
  have hk' : k < (cpRun [] tr.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']

private def SelExtends {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr₁ tr₂ : SelTrace U sF) : Prop :=
  tr₁.steps.length ≤ tr₂.steps.length ∧
  ∀ k < tr₁.steps.length,
    (cpRun [] tr₂.steps).getD k (.zero _) = (cpRun [] tr₁.steps).getD k (.zero _)

private theorem SelExtends.refl {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr : SelTrace U sF) : SelExtends tr tr := ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem SelExtends.trans {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    {tr₁ tr₂ tr₃ : SelTrace U sF} (h12 : SelExtends tr₁ tr₂) (h23 : SelExtends tr₂ tr₃) :
    SelExtends tr₁ tr₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun k hk =>
    (h23.2 k (Nat.lt_of_lt_of_le hk h12.1)).trans (h12.2 k hk)⟩

private theorem SelTrace.push_extends {N : Nat} {U : List (Clause N)} {sF : Assignment U.length}
    (tr : SelTrace U sF) (s : CPStep (0 + N + U.length))
    (hs : s.isValid (selectorSplitCNF U sF).toCNF (cpRun [] tr.steps) = true) :
    SelExtends tr (tr.push s hs) :=
  ⟨by dsimp only [SelTrace.push]; simp, fun k hk => tr.push_prefix s hs k hk⟩

private theorem deriveActiveSelectorClauses {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) :
    ∀ (is : List (Fin U.length)),
      (∀ i ∈ is, sF i = true) →
      ∃ (tr : SelTrace U sF) (idxOf : Fin U.length → Nat),
        tr.steps.length ≤ 3 * is.length ∧
        ∀ i ∈ is,
          idxOf i < tr.steps.length ∧
          (cpRun [] tr.steps).getD (idxOf i) (.zero _) =
            embedSelectorLineq (M := U.length) (clauseToCPLineq (U[i.val]'i.isLt)) := by
  intro is
  induction is with
  | nil =>
      intro _
      exact ⟨⟨[], rfl⟩, fun _ => 0, Nat.zero_le _, fun _ h => by cases h⟩
  | cons i rest ih =>
      intro hall
      obtain ⟨tr0, idx0, hlen0, hmap0⟩ := ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      have hsi : sF i = true := hall i List.mem_cons_self
      let cA : Clause (0 + N + U.length) := [⟨splitVarZ 0 N U.length i, true⟩]
      let cB : Clause (0 + N + U.length) :=
        (U[i.val]'i.isLt).map (fun l => ⟨splitVarY 0 N U.length l.var, l.sign⟩) ++
          [⟨splitVarZ 0 N U.length i, false⟩]
      have hA_val : (CPStep.axiomClause cA).isValid (selectorSplitCNF U sF).toCNF
          (cpRun [] tr0.steps) = true := by
        dsimp only [CPStep.isValid, SplitCNF.toCNF, selectorSplitCNF]
        exact decide_eq_true (List.mem_append_left _ (List.mem_map.mpr
          ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hsi⟩, rfl⟩))
      let tr1 := tr0.push (.axiomClause cA) hA_val
      let pA := tr0.steps.length
      have hB_val : (CPStep.axiomClause cB).isValid (selectorSplitCNF U sF).toCNF
          (cpRun [] tr1.steps) = true := by
        dsimp only [CPStep.isValid, SplitCNF.toCNF, selectorSplitCNF]
        exact decide_eq_true (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      let tr2 := tr1.push (.axiomClause cB) hB_val
      let pB := tr1.steps.length
      have hadd_val : (CPStep.add pA pB).isValid (selectorSplitCNF U sF).toCNF
          (cpRun [] tr2.steps) = true := by
        have hlen2 : (cpRun [] tr2.steps).length = tr2.steps.length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]
        simp only [CPStep.isValid, hlen2, Bool.and_eq_true, decide_eq_true_eq]
        dsimp only [tr2, tr1, SelTrace.push, pA, pB]
        simp only [List.length_append, List.length_singleton]
        omega
      let tr3 := tr2.push (.add pA pB) hadd_val
      let pSum := tr2.steps.length
      have hext03 : SelExtends tr0 tr3 :=
        SelExtends.trans (tr0.push_extends _ _)
          (SelExtends.trans (tr1.push_extends _ _) (tr2.push_extends _ _))
      have hsum_eq :
          (cpRun [] tr3.steps).getD pSum (.zero _) =
            embedSelectorLineq (M := U.length) (clauseToCPLineq (U[i.val]'i.isLt)) := by
        dsimp only [tr3, pSum]
        rw [tr2.push_getD _ hadd_val]
        dsimp only [CPStep.ineq]
        have hpA : (cpRun [] tr2.steps).getD pA (.zero _) = clauseToCPLineq cA := by
          have hlt1 : pA < tr1.steps.length := by dsimp only [tr1, SelTrace.push, pA]; simp
          rw [tr1.push_prefix _ hB_val pA hlt1, tr0.push_getD _ hA_val]; rfl
        have hpB : (cpRun [] tr2.steps).getD pB (.zero _) = clauseToCPLineq cB := by
          rw [tr1.push_getD _ hB_val]; rfl
        rw [hpA, hpB]
        exact embedSelectorLineq_clause_eq_add U i
      refine ⟨tr3, fun j => if j = i then pSum else idx0 j, ?_, ?_⟩
      · dsimp only [tr3, tr2, tr1, SelTrace.push]
        simp only [List.length_append, List.length_singleton]
        rw [List.length_cons]
        omega
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          exact ⟨by dsimp only [tr3, SelTrace.push, pSum]; simp, hsum_eq⟩
        · simp only [hji, ↓reduceIte]
          have hjr : j ∈ rest := by
            rcases List.mem_cons.mp hj with rfl | hr
            · exact False.elim (hji rfl)
            · exact hr
          obtain ⟨hlt, heq⟩ := hmap0 j hjr
          exact ⟨Nat.lt_of_lt_of_le hlt hext03.1, by rw [hext03.2 _ hlt, heq]⟩

private theorem cpSteps_lift_selector {N : Nat} (U : List (Clause N)) (sF : Assignment U.length)
    (base : SelTrace U sF) (idxOf : Fin U.length → Nat)
    (hbase : ∀ i : Fin U.length, sF i = true →
      idxOf i < base.steps.length ∧
      (cpRun [] base.steps).getD (idxOf i) (.zero _) =
        embedSelectorLineq (M := U.length) (clauseToCPLineq (U[i.val]'i.isLt))) :
    ∀ (ss : List (CPStep N)) (prev : List (CPLineq N))
      (tr : SelTrace U sF) (stepMap : List Nat),
      SelExtends base tr →
      stepMap.length = prev.length →
      (∀ k < prev.length,
        stepMap.getD k 0 < tr.steps.length ∧
        (cpRun [] tr.steps).getD (stepMap.getD k 0) (.zero _) =
          embedSelectorLineq (M := U.length) (prev.getD k (.zero N))) →
      cpStepsValid (selectClauses U sF) prev ss = true →
      ∃ (tr' : SelTrace U sF) (stepMap' : List Nat),
        SelExtends tr tr' ∧
        tr'.steps.length ≤ tr.steps.length + ss.length ∧
        stepMap'.length = prev.length + ss.length ∧
        ∀ k < (cpRun prev ss).length,
          stepMap'.getD k 0 < tr'.steps.length ∧
          (cpRun [] tr'.steps).getD (stepMap'.getD k 0) (.zero _) =
            embedSelectorLineq (M := U.length) ((cpRun prev ss).getD k (.zero N)) := by
  intro ss
  induction ss with
  | nil =>
      intro prev tr stepMap _ hmlen hinv _
      exact ⟨tr, stepMap, SelExtends.refl tr, Nat.le_refl _, by simp [hmlen], hinv⟩
  | cons s ss ih =>
      intro prev tr stepMap hext hmlen hinv hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have hstep : ∃ (tr1 : SelTrace U sF) (idx1 : Nat),
          SelExtends tr tr1 ∧
          tr1.steps.length ≤ tr.steps.length + 1 ∧
          idx1 < tr1.steps.length ∧
          (cpRun [] tr1.steps).getD idx1 (.zero _) =
            embedSelectorLineq (M := U.length) (s.ineq prev) := by
        cases s with
        | axiomNonneg v =>
            let w : Fin (0 + N + U.length) := splitVarY 0 N U.length v
            let tr1 := tr.push (.axiomNonneg w) rfl
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by dsimp [tr1, SelTrace.push]; simp,
              by dsimp [tr1, SelTrace.push]; simp, ?_⟩
            rw [tr.push_getD _ rfl]
            apply cplineq_ext_local
            · intro u
              dsimp only [CPStep.ineq, embedSelectorLineq, w, splitVarY]
              by_cases hu : u.val < N
              · have heq : (u == ⟨0 + v.val, by omega⟩) = (⟨u.val, hu⟩ == v) := by
                  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Fin.ext_iff]; omega
                simp only [hu, ↓reduceDIte, heq]
              · have hne : (u == ⟨0 + v.val, by omega⟩) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq
                  have hlt := v.isLt
                  have hval : u.val = v.val := by simpa using congrArg Fin.val heq
                  omega
                simp only [hu, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
            · rfl
        | axiomUpper v =>
            let w : Fin (0 + N + U.length) := splitVarY 0 N U.length v
            let tr1 := tr.push (.axiomUpper w) rfl
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by dsimp [tr1, SelTrace.push]; simp,
              by dsimp [tr1, SelTrace.push]; simp, ?_⟩
            rw [tr.push_getD _ rfl]
            apply cplineq_ext_local
            · intro u
              dsimp only [CPStep.ineq, embedSelectorLineq, w, splitVarY]
              by_cases hu : u.val < N
              · have heq : (u == ⟨0 + v.val, by omega⟩) = (⟨u.val, hu⟩ == v) := by
                  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Fin.ext_iff]; omega
                simp only [hu, ↓reduceDIte, heq]
              · have hne : (u == ⟨0 + v.val, by omega⟩) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq
                  have hlt := v.isLt
                  have hval : u.val = v.val := by simpa using congrArg Fin.val heq
                  omega
                simp only [hu, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
            · rfl
        | axiomClause c =>
            have hc : c ∈ selectClauses U sF := of_decide_eq_true hs_val
            obtain ⟨i, hsi, rfl⟩ := (mem_selectClauses_iff U sF c).mp hc
            obtain ⟨hlt, heq⟩ := hbase i hsi
            refine ⟨tr, idxOf i, SelExtends.refl tr, Nat.le_succ _,
              Nat.lt_of_lt_of_le hlt hext.1, by rw [hext.2 _ hlt, heq]; rfl⟩
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨hi_lt, hi_eq⟩ := hinv i hs_val.1
            obtain ⟨hj_lt, hj_eq⟩ := hinv j hs_val.2
            let i' := stepMap.getD i 0
            let j' := stepMap.getD j 0
            have hadd_val : (CPStep.add i' j').isValid (selectorSplitCNF U sF).toCNF
                (cpRun [] tr.steps) = true := by
              dsimp only [CPStep.isValid]
              rw [cpRun_length, List.length_nil, Nat.zero_add,
                decide_eq_true hi_lt, decide_eq_true hj_lt]; rfl
            let tr1 := tr.push (.add i' j') hadd_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by dsimp [tr1, SelTrace.push]; simp,
              by dsimp [tr1, SelTrace.push]; simp, ?_⟩
            rw [tr.push_getD _ hadd_val]
            dsimp only [CPStep.ineq]
            rw [hi_eq, hj_eq]
            apply cplineq_ext_local
            · intro u; dsimp only [CPLineq.add, embedSelectorLineq]; split_ifs <;> omega
            · rfl
        | scale k i =>
            have hi : i < prev.length := of_decide_eq_true hs_val
            obtain ⟨hi_lt, hi_eq⟩ := hinv i hi
            let i' := stepMap.getD i 0
            have hsc_val : (CPStep.scale k i').isValid (selectorSplitCNF U sF).toCNF
                (cpRun [] tr.steps) = true := by
              dsimp only [CPStep.isValid]
              rw [cpRun_length, List.length_nil, Nat.zero_add]; exact decide_eq_true hi_lt
            let tr1 := tr.push (.scale k i') hsc_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by dsimp [tr1, SelTrace.push]; simp,
              by dsimp [tr1, SelTrace.push]; simp, ?_⟩
            rw [tr.push_getD _ hsc_val]
            dsimp only [CPStep.ineq]
            rw [hi_eq]
            apply cplineq_ext_local
            · intro u; dsimp only [CPLineq.scale, embedSelectorLineq]; split_ifs <;> simp
            · rfl
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hs_val
            obtain ⟨hi_lt, hi_eq⟩ := hinv i hs_val.1.1
            let i' := stepMap.getD i 0
            have hdiv_val : (CPStep.div d i').isValid (selectorSplitCNF U sF).toCNF
                (cpRun [] tr.steps) = true := by
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, beq_iff_eq]
              rw [cpRun_length, List.length_nil, Nat.zero_add]
              refine ⟨⟨hi_lt, hs_val.1.2⟩, fun u _ => ?_⟩
              rw [hi_eq]; dsimp only [embedSelectorLineq]
              split_ifs with hu
              · exact hs_val.2 ⟨u.val, hu⟩ (List.mem_finRange _)
              · exact Int.zero_emod _
            let tr1 := tr.push (.div d i') hdiv_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by dsimp [tr1, SelTrace.push]; simp,
              by dsimp [tr1, SelTrace.push]; simp, ?_⟩
            rw [tr.push_getD _ hdiv_val]
            dsimp only [CPStep.ineq]
            rw [hi_eq]
            apply cplineq_ext_local
            · intro u; dsimp only [CPLineq.div, embedSelectorLineq]; split_ifs <;> simp
            · rfl
      obtain ⟨tr1, idx1, hext1, hlen1, hidx1_lt, hidx1_eq⟩ := hstep
      let prev1 := prev ++ [s.ineq prev]
      let stepMap1 := stepMap ++ [idx1]
      have hinv1 : ∀ k < prev1.length,
          stepMap1.getD k 0 < tr1.steps.length ∧
          (cpRun [] tr1.steps).getD (stepMap1.getD k 0) (.zero _) =
            embedSelectorLineq (M := U.length) (prev1.getD k (.zero N)) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have h1 : stepMap1.getD k 0 = stepMap.getD k 0 := by
            dsimp only [stepMap1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hmlen ▸ hlt),
              ← List.getD_eq_getElem?_getD]
          have h2 : prev1.getD k (.zero N) = prev.getD k (.zero N) := by
            dsimp only [prev1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD]
          rw [h1, h2]
          obtain ⟨h_lt, h_eq⟩ := hinv k hlt
          exact ⟨Nat.lt_of_lt_of_le h_lt hext1.1, by rw [hext1.2 _ h_lt, h_eq]⟩
        · have heq : k = prev.length := by omega
          subst heq
          have h1 : stepMap1.getD prev.length 0 = idx1 := by
            dsimp only [stepMap1]; rw [← hmlen]; simp [List.getD_eq_getElem?_getD]
          have h2 : prev1.getD prev.length (.zero N) = s.ineq prev := by
            dsimp only [prev1]; simp [List.getD_eq_getElem?_getD]
          rw [h1, h2]
          exact ⟨hidx1_lt, hidx1_eq⟩
      obtain ⟨tr', stepMap', hext', hlen', hmlen', hinv'⟩ :=
        ih prev1 tr1 stepMap1 (SelExtends.trans hext hext1) (by simp [stepMap1, prev1, hmlen])
          hinv1 hss_val
      refine ⟨tr', stepMap', SelExtends.trans hext1 hext', ?_, ?_, hinv'⟩
      · calc tr'.steps.length ≤ tr1.steps.length + ss.length := hlen'
          _ ≤ (tr.steps.length + 1) + ss.length := Nat.add_le_add_right hlen1 ss.length
          _ = tr.steps.length + (s :: ss).length := by simp; omega
      · rw [hmlen']; simp [prev1]; omega

/-- **Cutting Planes → Global Clause-Selector Monotone Real `UnsatCert(F)` Extraction:**
Given any ambient clause universe `U : List (Clause N)`, any active clause-subset indicator
`sF : Assignment U.length`, and any Cutting Planes refutation `π : CPProof (selectClauses U sF)`,
constructively extracts an explicit `WellFormed`, `AllBinaryMRC` `MonotoneRealCircuit U.length`
of size `≤ π.size + 3 * (selectClauses U sF).length + 2` outputting `≥ 1` on `sF` (and every
superset `s ≥ sF`) and `≤ 0` on every satisfiable clause subset `s`. -/
theorem cp_to_clause_selector_unsatCert {N : Nat} (U : List (Clause N))
    (sF : Assignment U.length) (π : CPProof (selectClauses U sF)) :
    ∃ C : MonotoneRealCircuit U.length,
      C.size ≤ π.size + 3 * (selectClauses U sF).length + 2 ∧
      IsClauseSelectorUnsatCert U sF C := by
  let active := (List.finRange U.length).filter (fun i => sF i)
  have hact_len : active.length = (selectClauses U sF).length := (List.length_map _).symm
  obtain ⟨base, idxOf, hbase_len, hbase⟩ := deriveActiveSelectorClauses U sF active
    (fun i hi => (List.mem_filter.mp hi).2)
  have hbase' : ∀ i : Fin U.length, sF i = true →
      idxOf i < base.steps.length ∧
      (cpRun [] base.steps).getD (idxOf i) (.zero _) =
        embedSelectorLineq (M := U.length) (clauseToCPLineq (U[i.val]'i.isLt)) := fun i hsi =>
    hbase i (List.mem_filter.mpr ⟨List.mem_finRange i, hsi⟩)
  obtain ⟨tr', stepMap', _, hlen', _, hinv'⟩ :=
    cpSteps_lift_selector U sF base idxOf hbase' π.steps [] base []
      (SelExtends.refl base) rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
  obtain ⟨hidx_lt, hidx_eq⟩ := hinv' (π.steps.length - 1) hlast_lt
  let lastIdx := stepMap'.getD (π.steps.length - 1) 0
  have hsc_val : (CPStep.scale 1 lastIdx).isValid (selectorSplitCNF U sF).toCNF
      (cpRun [] tr'.steps) = true := by
    dsimp only [CPStep.isValid]
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact decide_eq_true hidx_lt
  let trFin := tr'.push (.scale 1 lastIdx) hsc_val
  have hcontra : ((cpRun [] trFin.steps).getD (trFin.steps.length - 1) (.zero _)).isContradiction = true := by
    have hsub : trFin.steps.length - 1 = tr'.steps.length := by
      dsimp only [trFin, SelTrace.push]; simp
    rw [hsub, tr'.push_getD _ hsc_val]
    dsimp only [CPStep.ineq]
    change (CPLineq.scale 1 ((cpRun [] tr'.steps).getD lastIdx (.zero _))).isContradiction = true
    rw [hidx_eq]
    have hpi := π.last_contra
    dsimp only [CPLineq.isContradiction] at hpi ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpi ⊢
    refine ⟨fun u _ => ?_, ?_⟩
    · dsimp only [CPLineq.scale, embedSelectorLineq]
      rw [Int.natCast_one, Int.one_mul]
      split_ifs with hu
      · exact hpi.1 ⟨u.val, hu⟩ (List.mem_finRange _)
      · rfl
    · dsimp only [CPLineq.scale, embedSelectorLineq]
      rw [Int.natCast_one, Int.one_mul]; exact hpi.2
  let ρ : CPProof (selectorSplitCNF U sF).toCNF :=
    { steps := trFin.steps
      valid := trFin.valid
      nonempty := by
        dsimp only [trFin, SelTrace.push]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_contra := hcontra }
  have hρ_sz : ρ.size ≤ π.size + 3 * (selectClauses U sF).length + 1 := by
    dsimp only [ρ, CPProof.size, trFin, SelTrace.push]
    rw [List.length_append, List.length_singleton]
    omega
  have hinterp := cp_extracts_monotone_real_interpolant (selectorSplitCNF U sF)
    (selectorSplitCNF_zPosOnlyInA U sF) ρ
  obtain ⟨hwf, hsz, hsep⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals (nA := 0) (nB := N) (nZ := U.length)
      (selectorSplitCNF U sF).clausesA) = 1 :=
    Nat.max_eq_left (selectorSplitCNF_maxZ_le_one U sF)
  rw [hmax1, Nat.one_mul] at hsz
  let C := normalizeToBinaryMRC (extractCPRealInterpolant (selectorSplitCNF U sF) ρ)
  obtain ⟨hCsz, hCbin, hCwf, hCeval⟩ :=
    normalizeToBinaryMRC_spec (extractCPRealInterpolant (selectorSplitCNF U sF) ρ)
  refine ⟨C, ?_, hCwf hwf, hCbin, ?_⟩
  · change (extractCPRealInterpolant (selectorSplitCNF U sF) ρ).size ≤ ρ.size + 1 at hsz
    rw [hCsz]
    omega
  · refine ⟨fun z hz => ?_, fun z ⟨α, hα⟩ => ?_⟩
    · rw [hCeval]
      exact hsep.1 z ⟨fun i => Fin.elim0 i, (selectorSplitCNF_evalA_iff U sF _ z).mpr hz⟩
    · rw [hCeval]
      exact hsep.2 z ⟨α, (selectorSplitCNF_evalB_iff U sF α z).mpr hα⟩

/-- **Hrubeš–Pudlák (2017 / 2018) Partitioned `CP` → All-Binary Monotone Real `UnsatCert` Extraction:**
Every Cutting Planes refutation `π : CPProof cnf` of an arbitrary non-split `cnf : CNF (n₀ + n₁)`
constructively yields an explicit `AllBinaryMRC`, `WellFormed` `MonotoneRealCircuit cnf.length`
of size `≤ π.size + 3 * cnf.length + 2` serving as an `X₀, X₁`-unsatisfiability certificate. -/
theorem cp_to_monotone_real_unsatCert {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (π : CPProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.size ≤ π.size + 3 * cnf.length + 2 ∧
      AllBinaryMRC C ∧
      IsRealUnsatCertificate cnf C := by
  obtain ⟨C0, hC0sz, hC0cert⟩ := cp_extracts_monotone_real_unsat_certificate cnf π
  let C := normalizeToBinaryMRC C0
  obtain ⟨hCsz, hCbin, hCwf, hCeval⟩ := normalizeToBinaryMRC_spec C0
  refine ⟨C, by rw [hCsz]; omega, hCbin, ?_⟩
  dsimp only [IsRealUnsatCertificate] at hC0cert ⊢
  rw [isRealGammaCertificate_iff_vecs] at hC0cert ⊢
  refine ⟨hCwf hC0cert.1, fun α₁ h1 => ?_, fun α₀ h0 => ?_⟩
  · rw [hCeval]; exact hC0cert.2.1 α₁ h1
  · rw [hCeval]; exact hC0cert.2.2 α₀ h0

/-- **Hrubeš–Pudlák Promise Projection Preserving `AllBinaryMRC`:**
Projects any `AllBinaryMRC` `IsRealUnsatCertificate cnf C` onto a sub-CNF `cnf₀` under promise sets
`(Γ₀, Γ₁)` whenever every dropped clause is satisfied on `Γ₀ × Γ₁`, preserving `AllBinaryMRC` and
circuit size `≤ C.size`. -/
theorem hp_unsatCert_subcnf_projection {n₀ n₁ : Nat}
    {cnf cnf₀ : CNF (n₀ + n₁)}
    {Γ₀ : Assignment n₀ → Prop} {Γ₁ : Assignment n₁ → Prop}
    {C : MonotoneRealCircuit cnf.length}
    (hbin : AllBinaryMRC C) (hcert : IsRealUnsatCertificate cnf C)
    (idxMap : Fin cnf.length → Option (Fin cnf₀.length))
    (hmap_clause : ∀ (i : Fin cnf.length) (j : Fin cnf₀.length),
      idxMap i = some j → cnf[i.val]'i.isLt = cnf₀[j.val]'j.isLt)
    (hdropped : ∀ i : Fin cnf.length, idxMap i = none →
      ∀ α₀ α₁, Γ₀ α₀ → Γ₁ α₁ → (cnf[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true) :
    ∃ C' : MonotoneRealCircuit cnf₀.length,
      C'.size ≤ C.size ∧ AllBinaryMRC C' ∧ IsRealGammaCertificate cnf₀ Γ₀ Γ₁ C' := by
  have hproj := unsatCertificate_projection_to_gammaCertificate hcert idxMap hmap_clause hdropped
  let C' := restrictMRC (projWireMapHP9 cnf Γ₀ idxMap) C
  refine ⟨C', hproj.1, ?_, hproj.2⟩
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨fn, hmono, wL, wR, rfl⟩ := hbin g₀ hg₀
  exact ⟨fn, hmono, restrictMRCWire _ wL, restrictMRCWire _ wR, rfl⟩

/-! ## Section 4: Generic Weighted `RealApprox` & Erdős–Rado Sunflower-Plucking Engine -/

/-- Generic weighted real approximator over an arbitrary finite index type `ι`. -/
structure GenRealApprox (ι : Type*) where
  base : ℚ
  supp : Finset (Finset ι)
  weight : Finset ι → ℚ

/-- Evaluate a `GenRealApprox ι` against a Boolean test predicate `ok : Finset ι → Bool`. -/
def GenRealApprox.evalOn {ι : Type*} [DecidableEq ι] (Φ : GenRealApprox ι)
    (ok : Finset ι → Bool) : ℚ :=
  evalMax Φ.base Φ.weight (Φ.supp.filter (fun X => ok X = true))

/-- Validity of a `GenRealApprox ι`: support cardinality `≤ sunflowerThreshold ℓ (p + 1)` and
every supported set has cardinality `≤ ℓ`. -/
def ValidGenRealApprox {ι : Type*} (ℓ p : Nat) (Φ : GenRealApprox ι) : Prop :=
  Φ.supp.card ≤ sunflowerThreshold ℓ (p + 1) ∧ ∀ X ∈ Φ.supp, X.card ≤ ℓ

/-- Integer termination potential `∑ X ∈ F, (X.card + 1)` for generic weighted sunflower plucking. -/
def genApproxPotential {ι : Type*} (F : Finset (Finset ι)) : Nat :=
  ∑ X ∈ F, (X.card + 1)

/-- Potential bound `genApproxPotential F ≤ F.card * (k + 1)` when every `X ∈ F` has `X.card ≤ k`. -/
theorem genApproxPotential_le {ι : Type*} {F : Finset (Finset ι)} :
    ∀ {k : Nat}, (∀ X ∈ F, X.card ≤ k) → genApproxPotential F ≤ F.card * (k + 1) := by
  intro k hsize
  dsimp only [genApproxPotential]
  calc ∑ X ∈ F, (X.card + 1) ≤ ∑ _X ∈ F, (k + 1) :=
        Finset.sum_le_sum fun X hX => Nat.succ_le_succ (hsize X hX)
    _ = F.card * (k + 1) := by simp

/-- Single generic weighted plucking update: replace minimum-weight petal `Xmin` by `core` with
weight `max (old weight core) (weight Xmin)` (or `weight Xmin` if `core ∉ Φ.supp`). -/
def genPluckUpdate {ι : Type*} [DecidableEq ι] (Φ : GenRealApprox ι)
    (core Xmin : Finset ι) : GenRealApprox ι :=
  { base := Φ.base
    supp := insert core (Φ.supp.erase Xmin)
    weight := fun Z =>
      if Z = core then
        if core ∈ Φ.supp then max (Φ.weight core) (Φ.weight Xmin) else Φ.weight Xmin
      else Φ.weight Z }

/-- Single generic pluck step never decreases `evalOn ok` when `ok` is downward-closed
(`core ⊆ Xmin → ok Xmin = true → ok core = true`). -/
theorem genPluckUpdate_pos_mono {ι : Type*} [DecidableEq ι] {Φ : GenRealApprox ι}
    {core Xmin : Finset ι} (hcoreSub : core ⊆ Xmin) (ok : Finset ι → Bool)
    (hanti : ∀ {A B : Finset ι}, A ⊆ B → ok B = true → ok A = true) :
    Φ.evalOn ok ≤ (genPluckUpdate Φ core Xmin).evalOn ok := by
  dsimp only [GenRealApprox.evalOn]
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base _ _ _, fun X hX => ?_⟩
  have ⟨hXsupp, hXok⟩ := Finset.mem_filter.mp hX
  by_cases hXeq : X = Xmin
  · subst hXeq
    have hcore_mem : core ∈ (genPluckUpdate Φ core X).supp.filter (fun Z => ok Z = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self core _, hanti hcoreSub hXok⟩
    have hw_le : Φ.weight X ≤ (genPluckUpdate Φ core X).weight core := by
      dsimp only [genPluckUpdate]; simp only [↓reduceIte]
      split_ifs
      · exact le_max_right _ _
      · exact le_refl _
    exact le_trans hw_le (le_evalMax_of_mem _ _ hcore_mem)
  · have hXmem : X ∈ (genPluckUpdate Φ core Xmin).supp.filter (fun Z => ok Z = true) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXeq, hXsupp⟩), hXok⟩
    have hw_le : Φ.weight X ≤ (genPluckUpdate Φ core Xmin).weight X := by
      dsimp only [genPluckUpdate]
      split_ifs with hc1 hc2
      · subst hc1; exact le_max_left _ _
      · subst hc1; exact False.elim (hc2 hXsupp)
      · exact le_refl _
    exact le_trans hw_le (le_evalMax_of_mem _ _ hXmem)

/-- Single generic pluck step does not increase `evalOn ok` whenever `ok core = true` implies
some petal `A ∈ T` has `ok A = true` (since `Φ.weight Xmin ≤ Φ.weight A`). -/
theorem genPluckUpdate_neg_le {ι : Type*} [DecidableEq ι] {Φ : GenRealApprox ι}
    {T : Finset (Finset ι)} {core Xmin : Finset ι}
    (hTF : T ⊆ Φ.supp) (hmin : ∀ X ∈ T, Φ.weight Xmin ≤ Φ.weight X)
    (ok : Finset ι → Bool) (hgood : ok core = true → ∃ A ∈ T, ok A = true) :
    (genPluckUpdate Φ core Xmin).evalOn ok ≤ Φ.evalOn ok := by
  dsimp only [GenRealApprox.evalOn]
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base _ _ _, fun X hX => ?_⟩
  have ⟨hXsupp, hXok⟩ := Finset.mem_filter.mp hX
  by_cases hXcore : X = core
  · subst hXcore
    dsimp only [genPluckUpdate]; simp only [↓reduceIte]
    obtain ⟨A, hAT, hAok⟩ := hgood hXok
    have hAmin : Φ.weight Xmin ≤ Φ.evalOn ok :=
      le_trans (hmin A hAT) (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hTF hAT, hAok⟩))
    split_ifs with hcIn
    · exact max_le (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hcIn, hXok⟩)) hAmin
    · exact hAmin
  · dsimp only [genPluckUpdate] at hXsupp ⊢
    simp only [hXcore, ↓reduceIte]
    rcases Finset.mem_insert.mp hXsupp with rfl | hXe
    · exact False.elim (hXcore rfl)
    · exact le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hXe).2, hXok⟩)

/-- Witness trace of generic weighted sunflower plucking accumulating per-step bad negative
inputs via an abstract callback `badOfPluck T core`. -/
inductive GenRealPluckChain {ι Neg : Type*} [DecidableEq ι] [DecidableEq Neg]
    (ℓ p : Nat) (badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg) :
    GenRealApprox ι → GenRealApprox ι → Nat → Finset Neg → Prop where
  | refl (Φ : GenRealApprox ι) : GenRealPluckChain ℓ p badOfPluck Φ Φ 0 ∅
  | step {Φ Φ' : GenRealApprox ι} {T : Finset (Finset ι)}
      {core Xmin : Finset ι} {steps : Nat} {bads : Finset Neg}
      (hTF : T ⊆ Φ.supp) (hTcard : T.card = p) (hsun : IsSunflower T core)
      (hcoreNotT : core ∉ T) (hXminT : Xmin ∈ T)
      (hmin : ∀ X ∈ T, Φ.weight Xmin ≤ Φ.weight X)
      (hrest : GenRealPluckChain ℓ p badOfPluck (genPluckUpdate Φ core Xmin) Φ' steps bads) :
      GenRealPluckChain ℓ p badOfPluck Φ Φ' (steps + 1) (badOfPluck T core ∪ bads)

private theorem gen_core_subset_of_isSunflower {ι : Type*} [DecidableEq ι]
    {T : Finset (Finset ι)} {core : Finset ι} (hcard : 2 ≤ T.card)
    (hsun : IsSunflower T core) {X : Finset ι} (hX : X ∈ T) : core ⊆ X := by
  have hne : (T.erase X).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := Finset.card_erase_of_mem hX
    rw [hemp, Finset.card_empty] at h1; omega
  obtain ⟨Y, hY⟩ := hne
  have hXY : X ≠ Y := (Finset.mem_erase.mp hY).1.symm
  have hYT : Y ∈ T := (Finset.mem_erase.mp hY).2
  rw [← hsun X hX Y hYT hXY]
  exact Finset.inter_subset_left

private theorem gen_finset_exists_subset_card_eq {α : Type*} [DecidableEq α] :
    ∀ (S : Finset α) (p : Nat), p ≤ S.card → ∃ T ⊆ S, T.card = p := by
  intro S
  induction S using Finset.induction with
  | empty =>
      intro p hp
      have : p = 0 := Nat.eq_zero_of_le_zero (by simpa using hp)
      subst this; exact ⟨∅, Finset.Subset.refl _, rfl⟩
  | insert a s ha ih =>
      intro p hp
      rw [Finset.card_insert_of_notMem ha] at hp
      cases p with
      | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
      | succ p' =>
          obtain ⟨T, hTs, hTcard⟩ := ih p' (by omega)
          have haT : a ∉ T := fun h => ha (hTs h)
          exact ⟨insert a T, Finset.insert_subset_insert a hTs,
            by rw [Finset.card_insert_of_notMem haT, hTcard]⟩

/-- Generic plucking preserves `evalOn ok` upward on downward-closed predicates. -/
theorem GenRealPluckChain.pos_mono {ι Neg : Type*} [DecidableEq ι] [DecidableEq Neg]
    {ℓ p steps : Nat} {badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg}
    {Φ Φ' : GenRealApprox ι} {bads : Finset Neg}
    (hp : 2 ≤ p) (hch : GenRealPluckChain ℓ p badOfPluck Φ Φ' steps bads)
    (ok : Finset ι → Bool) (hanti : ∀ {A B : Finset ι}, A ⊆ B → ok B = true → ok A = true) :
    Φ.evalOn ok ≤ Φ'.evalOn ok := by
  induction hch with
  | refl => exact le_refl _
  | @step _ _ T core Xmin _ _ _ hTcard hsun _ hXminT _ _ ih =>
      have hcoreSub : core ⊆ Xmin := gen_core_subset_of_isSunflower (by omega) hsun hXminT
      exact le_trans (genPluckUpdate_pos_mono hcoreSub ok hanti) ih

/-- Generic plucking preserves `evalOn (negOk y)` downward for every `y ∉ bads`, provided
`badOfPluck T core` contains every `y` failing all petals of `T`. -/
theorem GenRealPluckChain.neg_le {ι Neg : Type*} [DecidableEq ι] [DecidableEq Neg]
    {ℓ p steps : Nat} {badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg}
    {Φ Φ' : GenRealApprox ι} {bads : Finset Neg}
    (hch : GenRealPluckChain ℓ p badOfPluck Φ Φ' steps bads)
    (negOk : Neg → Finset ι → Bool)
    (hbad_spec : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) →
      ∀ y : Neg, y ∉ badOfPluck T core → negOk y core = true → ∃ A ∈ T, negOk y A = true)
    (hsize : ∀ X ∈ Φ.supp, X.card ≤ ℓ) (hp : 2 ≤ p)
    {y : Neg} (hy : y ∉ bads) :
    Φ'.evalOn (negOk y) ≤ Φ.evalOn (negOk y) := by
  induction hch with
  | refl => exact le_refl _
  | @step Φcur _ T core Xmin _ _ hTF hTcard hsun hcoreNotT hXminT hmin _ ih =>
      have hy1 : y ∉ badOfPluck T core := fun h => hy (Finset.mem_union_left _ h)
      have hy2 : y ∉ _ := fun h => hy (Finset.mem_union_right _ h)
      have hTsize : ∀ X ∈ T, X.card ≤ ℓ := fun X hX => hsize X (hTF hX)
      have hgood : negOk y core = true → ∃ A ∈ T, negOk y A = true :=
        hbad_spec T core hTcard hsun hcoreNotT hTsize y hy1
      have hcoreSub := gen_core_subset_of_isSunflower (by omega) hsun hXminT
      have hsize' : ∀ X ∈ (genPluckUpdate Φcur core Xmin).supp, X.card ≤ ℓ := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXe
        · exact Nat.le_trans (Finset.card_le_card hcoreSub) (hsize Xmin (hTF hXminT))
        · exact hsize X (Finset.mem_erase.mp hXe).2
      exact le_trans (ih hsize' hy2) (genPluckUpdate_neg_le hTF hmin (negOk y) hgood)

/-- Generic bad-set cardinality bound along a `GenRealPluckChain`: if every single pluck step's
`badOfPluck T core` has cardinality `≤ stepBound`, then `bads.card ≤ steps * stepBound`. -/
theorem GenRealPluckChain.card_bads_le {ι Neg : Type*} [DecidableEq ι] [DecidableEq Neg]
    {ℓ p steps stepBound : Nat} {badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg}
    {Φ Φ' : GenRealApprox ι} {bads : Finset Neg}
    (hp : 2 ≤ p) (hch : GenRealPluckChain ℓ p badOfPluck Φ Φ' steps bads)
    (hsize : ∀ X ∈ Φ.supp, X.card ≤ ℓ)
    (hstep : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) → (badOfPluck T core).card ≤ stepBound) :
    bads.card ≤ steps * stepBound := by
  induction hch with
  | refl => simp
  | @step Φcur _ T core Xmin steps' bads' hTF hTcard hsun hcoreNotT hXminT _ _ ih =>
      have hTsize : ∀ X ∈ T, X.card ≤ ℓ := fun X hX => hsize X (hTF hX)
      have h1 := hstep T core hTcard hsun hcoreNotT hTsize
      have hcoreSub := gen_core_subset_of_isSunflower (by omega) hsun hXminT
      have hsize' : ∀ X ∈ (genPluckUpdate Φcur core Xmin).supp, X.card ≤ ℓ := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXe
        · exact Nat.le_trans (Finset.card_le_card hcoreSub) (hsize Xmin (hTF hXminT))
        · exact hsize X (Finset.mem_erase.mp hXe).2
      have h2 := ih hsize'
      calc (badOfPluck T core ∪ bads').card ≤ (badOfPluck T core).card + bads'.card :=
            Finset.card_union_le _ _
        _ ≤ stepBound + steps' * stepBound := Nat.add_le_add h1 h2
        _ = (steps' + 1) * stepBound := by ring

/-- Generic termination of weighted sunflower plucking in at most `genApproxPotential Φ.supp` steps. -/
theorem exists_genRealPluckChain {ι Neg : Type*} [DecidableEq ι] [DecidableEq Neg]
    (ℓ p : Nat) (hp : 2 ≤ p)
    (badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg) :
    ∀ (k : Nat) (Φ : GenRealApprox ι),
      genApproxPotential Φ.supp ≤ k →
      (∀ X ∈ Φ.supp, X.card ≤ ℓ) →
      ∃ (Φ' : GenRealApprox ι) (steps : Nat) (bads : Finset Neg),
        GenRealPluckChain ℓ p badOfPluck Φ Φ' steps bads ∧
        ValidGenRealApprox ℓ p Φ' ∧
        steps ≤ genApproxPotential Φ.supp := by
  intro k
  induction k with
  | zero =>
      intro Φ hpot hFsize
      have hempty : Φ.supp = ∅ := by
        by_contra hne
        obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 : X.card + 1 ≤ genApproxPotential Φ.supp :=
          Finset.single_le_sum (f := fun Z : Finset ι => Z.card + 1) (fun _ _ => Nat.zero_le _) hX
        omega
      exact ⟨Φ, 0, ∅, GenRealPluckChain.refl Φ, ⟨by rw [hempty]; exact Nat.zero_le _, hFsize⟩,
        Nat.zero_le _⟩
  | succ k ih =>
      intro Φ hpot hFsize
      by_cases hle : Φ.supp.card ≤ sunflowerThreshold ℓ (p + 1)
      · exact ⟨Φ, 0, ∅, GenRealPluckChain.refl Φ, ⟨hle, hFsize⟩, Nat.zero_le _⟩
      · have hgt : sunflowerThreshold ℓ (p + 1) < Φ.supp.card := Nat.lt_of_not_ge hle
        obtain ⟨S, hSF, core, hScard, hsun⟩ :=
          erdos_rado_sunflower ℓ (p + 1) (by omega) Φ.supp hFsize hgt
        let S' := S.erase core
        have hS'card : p ≤ S'.card := by
          dsimp only [S']
          by_cases hcS : core ∈ S
          · rw [Finset.card_erase_of_mem hcS, hScard]; omega
          · rw [Finset.erase_eq_of_notMem hcS, hScard]; omega
        obtain ⟨T, hTS', hTcard⟩ := gen_finset_exists_subset_card_eq S' p hS'card
        have hTS : T ⊆ S := Finset.Subset.trans hTS' (Finset.erase_subset _ _)
        have hTF : T ⊆ Φ.supp := Finset.Subset.trans hTS hSF
        have hTsun : IsSunflower T core := fun A hA B hB hAB => hsun A (hTS hA) B (hTS hB) hAB
        have hcoreNotT : core ∉ T := fun h => (Finset.mem_erase.mp (hTS' h)).1 rfl
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨Xmin, hXminT, hmin⟩ := finset_exists_min_weight T hTne Φ.weight
        have hcoreSub := gen_core_subset_of_isSunflower (by omega) hTsun hXminT
        have hcoreNe : core ≠ Xmin := fun h => hcoreNotT (h ▸ hXminT)
        have hcoreLt : core.card < Xmin.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcoreSub, hcoreNe⟩)
        let Φ₁ := genPluckUpdate Φ core Xmin
        have hXminF : Xmin ∈ Φ.supp := hTF hXminT
        have hpot_split : genApproxPotential Φ.supp =
            (Xmin.card + 1) + genApproxPotential (Φ.supp.erase Xmin) := by
          dsimp only [genApproxPotential]
          rw [← Finset.add_sum_erase Φ.supp (fun X => X.card + 1) hXminF]
        have hpot_lt : genApproxPotential Φ₁.supp + 1 ≤ genApproxPotential Φ.supp := by
          dsimp only [Φ₁, genPluckUpdate, genApproxPotential]
          by_cases hcIn : core ∈ Φ.supp.erase Xmin
          · rw [Finset.insert_eq_of_mem hcIn]
            dsimp only [genApproxPotential] at hpot_split; omega
          · rw [Finset.sum_insert hcIn]
            dsimp only [genApproxPotential] at hpot_split; omega
        have hΦ₁size : ∀ X ∈ Φ₁.supp, X.card ≤ ℓ := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hXe
          · exact Nat.le_trans (Nat.le_of_lt hcoreLt) (hFsize Xmin hXminF)
          · exact hFsize X (Finset.mem_erase.mp hXe).2
        obtain ⟨Φ', steps, bads, hch, hval, hsteps⟩ := ih Φ₁ (by omega) hΦ₁size
        exact ⟨Φ', steps + 1, badOfPluck T core ∪ bads,
          GenRealPluckChain.step hTF hTcard hTsun hcoreNotT hXminT hmin hch, hval, by omega⟩

/-- **Generic Binary Monotone Real-Gate Approximation Theorem:**
Given two valid `GenRealApprox ι` approximators `Φ₁, Φ₂`, a monotone binary gate `g : ℚ → ℚ → ℚ`,
positive domain `posDom : Finset Pos`, positive/negative set predicates `posOk` and `negOk`
(where `posOk` is downward-closed and union-closed, `negOk` is downward-closed and `ok ∅ = true`),
produces a valid `Φ' : GenRealApprox ι` and error sets `posErr ⊆ posDom`, `negErr` satisfying
explicit `Nat` cardinality bounds in terms of the per-set positive bound `posSetBound` and
per-pluck-step negative bound `negStepBound`. -/
theorem gen_mrc_approx_binary_gate {ι Pos Neg : Type*}
    [DecidableEq ι] [DecidableEq Pos] [DecidableEq Neg]
    {ℓ p posSetBound negStepBound : Nat} (hp : 2 ≤ p)
    (posDom : Finset Pos)
    (posOk : Pos → Finset ι → Bool)
    (hpos_empty : ∀ x ∈ posDom, posOk x ∅ = true)
    (hpos_anti : ∀ x ∈ posDom, ∀ {A B : Finset ι}, A ⊆ B → posOk x B = true → posOk x A = true)
    (hpos_union : ∀ x ∈ posDom, ∀ A B : Finset ι,
      posOk x A = true → posOk x B = true → posOk x (A ∪ B) = true)
    (hpos_big : ∀ Z : Finset ι, ℓ < Z.card →
      (posDom.filter (fun x => posOk x Z = true)).card ≤ posSetBound)
    (negOk : Neg → Finset ι → Bool)
    (hneg_anti : ∀ y : Neg, ∀ {A B : Finset ι}, A ⊆ B → negOk y B = true → negOk y A = true)
    (badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg)
    (hbad_spec : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) →
      ∀ y : Neg, y ∉ badOfPluck T core → negOk y core = true → ∃ A ∈ T, negOk y A = true)
    (hbad_card : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) → (badOfPluck T core).card ≤ negStepBound)
    {Φ₁ Φ₂ : GenRealApprox ι}
    (h₁ : ValidGenRealApprox ℓ p Φ₁) (h₂ : ValidGenRealApprox ℓ p Φ₂)
    (g : ℚ → ℚ → ℚ) (hg : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b') :
    let m' := sunflowerThreshold ℓ (p + 1)
    ∃ (Φ' : GenRealApprox ι) (posErr : Finset Pos) (negErr : Finset Neg),
      ValidGenRealApprox ℓ p Φ' ∧
      posErr.card ≤ (m' + 1) ^ 2 * posSetBound ∧
      negErr.card ≤ (ℓ + 1) * (m' + 1) ^ 2 * negStepBound ∧
      (∀ x ∈ posDom, x ∉ posErr →
        g (Φ₁.evalOn (posOk x)) (Φ₂.evalOn (posOk x)) ≤ Φ'.evalOn (posOk x)) ∧
      (∀ y : Neg, y ∉ negErr →
        Φ'.evalOn (negOk y) ≤ g (Φ₁.evalOn (negOk y)) (Φ₂.evalOn (negOk y))) := by
  intro m'
  let F₁' : Finset (Finset ι) := insert ∅ Φ₁.supp
  let F₂' : Finset (Finset ι) := insert ∅ Φ₂.supp
  let w₁' : Finset ι → ℚ := fun X => if X ∈ Φ₁.supp then max Φ₁.base (Φ₁.weight X) else Φ₁.base
  let w₂' : Finset ι → ℚ := fun Y => if Y ∈ Φ₂.supp then max Φ₂.base (Φ₂.weight Y) else Φ₂.base
  have hF₁'_card : F₁'.card ≤ m' + 1 :=
    Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h₁.1)
  have hF₂'_card : F₂'.card ≤ m' + 1 :=
    Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h₂.1)
  let W : Finset (Finset ι) := (F₁' ×ˢ F₂').image (fun pq => pq.1 ∪ pq.2)
  have hWcard : W.card ≤ (m' + 1) ^ 2 := by
    calc W.card ≤ (F₁' ×ˢ F₂').card := Finset.card_image_le
      _ = F₁'.card * F₂'.card := Finset.card_product _ _
      _ ≤ (m' + 1) * (m' + 1) := Nat.mul_le_mul hF₁'_card hF₂'_card
      _ = (m' + 1) ^ 2 := (Nat.pow_two _).symm
  let Wsmall := W.filter (fun Z => Z.card ≤ ℓ)
  let Wbig := W.filter (fun Z => ℓ < Z.card)
  have hWsmall_size : ∀ Z ∈ Wsmall, Z.card ≤ ℓ := fun Z hZ => (Finset.mem_filter.mp hZ).2
  have hWsmall_card : Wsmall.card ≤ (m' + 1) ^ 2 := Nat.le_trans (Finset.card_filter_le _ _) hWcard
  have hWbig_card : Wbig.card ≤ (m' + 1) ^ 2 := Nat.le_trans (Finset.card_filter_le _ _) hWcard
  let Ψ : GenRealApprox ι :=
    { base := g Φ₁.base Φ₂.base
      supp := Wsmall
      weight := fun Z =>
        evalMax (g Φ₁.base Φ₂.base) (fun pq => g (w₁' pq.1) (w₂' pq.2))
          ((F₁' ×ˢ F₂').filter (fun pq => pq.1 ∪ pq.2 = Z)) }
  have hpot_le : genApproxPotential Ψ.supp ≤ (ℓ + 1) * (m' + 1) ^ 2 := by
    calc genApproxPotential Wsmall ≤ Wsmall.card * (ℓ + 1) :=
          genApproxPotential_le hWsmall_size
      _ ≤ (m' + 1) ^ 2 * (ℓ + 1) := Nat.mul_le_mul_right _ hWsmall_card
      _ = (ℓ + 1) * (m' + 1) ^ 2 := Nat.mul_comm _ _
  obtain ⟨Φ', steps, bads, hch, hval, hsteps⟩ :=
    exists_genRealPluckChain ℓ p hp badOfPluck (genApproxPotential Ψ.supp) Ψ (Nat.le_refl _)
      hWsmall_size
  let posErr : Finset Pos := Wbig.biUnion (fun Z => posDom.filter (fun x => posOk x Z = true))
  refine ⟨Φ', posErr, bads, hval, ?_, ?_, ?_, ?_⟩
  · calc posErr.card ≤ ∑ Z ∈ Wbig, (posDom.filter (fun x => posOk x Z = true)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _Z ∈ Wbig, posSetBound :=
          Finset.sum_le_sum fun Z hZ => hpos_big Z (Finset.mem_filter.mp hZ).2
      _ = Wbig.card * posSetBound := by simp
      _ ≤ (m' + 1) ^ 2 * posSetBound := Nat.mul_le_mul_right _ hWbig_card
  · calc bads.card ≤ steps * negStepBound :=
          hch.card_bads_le hp hWsmall_size hbad_card
      _ ≤ genApproxPotential Ψ.supp * negStepBound := Nat.mul_le_mul_right _ hsteps
      _ ≤ (ℓ + 1) * (m' + 1) ^ 2 * negStepBound := Nat.mul_le_mul_right _ hpot_le
  · intro x hxDom hxNot
    have h1_ex : ∃ X ∈ F₁', posOk x X = true ∧ Φ₁.evalOn (posOk x) ≤ w₁' X := by
      rcases evalMax_attained Φ₁.base Φ₁.weight (Φ₁.supp.filter (fun X => posOk x X = true)) with
        hbase | ⟨X, hXf, hXeq⟩
      · refine ⟨∅, Finset.mem_insert_self _ _, hpos_empty x hxDom, ?_⟩
        dsimp only [GenRealApprox.evalOn, w₁']; rw [hbase]
        split_ifs
        · exact le_max_left _ _
        · exact le_refl _
      · have ⟨hXs, hXok⟩ := Finset.mem_filter.mp hXf
        refine ⟨X, Finset.mem_insert_of_mem hXs, hXok, ?_⟩
        dsimp only [GenRealApprox.evalOn, w₁']
        rw [hXeq]; simp only [hXs, ↓reduceIte]; exact le_max_right _ _
    have h2_ex : ∃ Y ∈ F₂', posOk x Y = true ∧ Φ₂.evalOn (posOk x) ≤ w₂' Y := by
      rcases evalMax_attained Φ₂.base Φ₂.weight (Φ₂.supp.filter (fun Y => posOk x Y = true)) with
        hbase | ⟨Y, hYf, hYeq⟩
      · refine ⟨∅, Finset.mem_insert_self _ _, hpos_empty x hxDom, ?_⟩
        dsimp only [GenRealApprox.evalOn, w₂']; rw [hbase]
        split_ifs
        · exact le_max_left _ _
        · exact le_refl _
      · have ⟨hYs, hYok⟩ := Finset.mem_filter.mp hYf
        refine ⟨Y, Finset.mem_insert_of_mem hYs, hYok, ?_⟩
        dsimp only [GenRealApprox.evalOn, w₂']
        rw [hYeq]; simp only [hYs, ↓reduceIte]; exact le_max_right _ _
    obtain ⟨X, hXF, hXok, hXw⟩ := h1_ex
    obtain ⟨Y, hYF, hYok, hYw⟩ := h2_ex
    have hXYok : posOk x (X ∪ Y) = true := hpos_union x hxDom X Y hXok hYok
    have hXYW : X ∪ Y ∈ W :=
      Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXF, hYF⟩, rfl⟩
    have hXYle : (X ∪ Y).card ≤ ℓ := by
      by_contra hgt
      have hbig : X ∪ Y ∈ Wbig := Finset.mem_filter.mpr ⟨hXYW, Nat.lt_of_not_ge hgt⟩
      exact hxNot (Finset.mem_biUnion.mpr ⟨X ∪ Y, hbig, Finset.mem_filter.mpr ⟨hxDom, hXYok⟩⟩)
    have hXYsmall : X ∪ Y ∈ Wsmall := Finset.mem_filter.mpr ⟨hXYW, hXYle⟩
    have hpair_mem : (X, Y) ∈ (F₁' ×ˢ F₂').filter (fun pq => pq.1 ∪ pq.2 = X ∪ Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hXF, hYF⟩, rfl⟩
    have hgw_le : g (w₁' X) (w₂' Y) ≤ Ψ.weight (X ∪ Y) :=
      le_evalMax_of_mem _ _ hpair_mem
    have hΨ_le : Ψ.weight (X ∪ Y) ≤ Ψ.evalOn (posOk x) :=
      le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hXYsmall, hXYok⟩)
    exact le_trans (hg _ _ _ _ hXw hYw)
      (le_trans hgw_le (le_trans hΨ_le (hch.pos_mono hp (posOk x) (hpos_anti x hxDom))))
  · intro y hyNot
    have hpluck := hch.neg_le negOk hbad_spec hWsmall_size hp hyNot
    have hΨ_le : Ψ.evalOn (negOk y) ≤ g (Φ₁.evalOn (negOk y)) (Φ₂.evalOn (negOk y)) := by
      dsimp only [GenRealApprox.evalOn, Ψ]
      rw [evalMax_le_iff]
      refine ⟨hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _), fun Z hZ => ?_⟩
      have ⟨_, hZok⟩ := Finset.mem_filter.mp hZ
      rw [evalMax_le_iff]
      refine ⟨hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _), fun pq hpq => ?_⟩
      have ⟨_, heqZ⟩ := Finset.mem_filter.mp hpq
      have h1ok : negOk y pq.1 = true :=
        hneg_anti y (heqZ ▸ Finset.subset_union_left) hZok
      have h2ok : negOk y pq.2 = true :=
        hneg_anti y (heqZ ▸ Finset.subset_union_right) hZok
      have hw1 : w₁' pq.1 ≤ Φ₁.evalOn (negOk y) := by
        dsimp only [w₁']
        split_ifs with h1s
        · exact max_le (le_evalMax_base _ _ _)
            (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨h1s, h1ok⟩))
        · exact le_evalMax_base _ _ _
      have hw2 : w₂' pq.2 ≤ Φ₂.evalOn (negOk y) := by
        dsimp only [w₂']
        split_ifs with h2s
        · exact max_le (le_evalMax_base _ _ _)
            (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨h2s, h2ok⟩))
        · exact le_evalMax_base _ _ _
      exact hg _ _ _ _ hw1 hw2
    exact le_trans hpluck hΨ_le

/-- Resolve a wire `w : MRCWire n` into a `GenRealApprox ι` given input-variable approximators
`varApprox : Fin n → GenRealApprox ι` and previously computed gate approximators `approxes`. -/
def genApproxOfWire {n : Nat} {ι : Type*} (varApprox : Fin n → GenRealApprox ι)
    (approxes : List (GenRealApprox ι)) : MRCWire n → GenRealApprox ι
  | .const c => { base := c, supp := ∅, weight := fun _ => c }
  | .var v => varApprox v
  | .gate idx => approxes.getD idx { base := 0, supp := ∅, weight := fun _ => 0 }

/-- Wire validity for `genApproxOfWire`. -/
theorem genApproxOfWire_valid {n ℓ p : Nat} {ι : Type*}
    (varApprox : Fin n → GenRealApprox ι)
    (hvar : ∀ v, ValidGenRealApprox ℓ p (varApprox v))
    (approxes : List (GenRealApprox ι)) (happrox : ∀ Φ ∈ approxes, ValidGenRealApprox ℓ p Φ)
    (w : MRCWire n) : ValidGenRealApprox ℓ p (genApproxOfWire varApprox approxes w) := by
  cases w with
  | const c => exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
  | var v => exact hvar v
  | gate idx =>
      dsimp only [genApproxOfWire]
      by_cases hlt : idx < approxes.length
      · have hget : approxes.getD idx { base := 0, supp := ∅, weight := fun _ => 0 } = approxes[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hget]; exact happrox approxes[idx] (List.getElem_mem hlt)
      · have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩

/-- **Generic Gate-by-Gate `MonotoneRealCircuit` Approximation Induction:**
Approximates an entire `MonotoneRealCircuit n` gate-by-gate using `gen_mrc_approx_binary_gate`
(unary gates introduce zero error; binary gates introduce at most `(m' + 1)^2 * posSetBound`
positive errors and `(ℓ + 1) * (m' + 1)^2 * negStepBound` negative errors). -/
theorem gen_mrc_approx_circuit {n ℓ p posSetBound negStepBound : Nat} {ι Pos Neg : Type*}
    [DecidableEq ι] [DecidableEq Pos] [DecidableEq Neg]
    (hp : 2 ≤ p)
    (posDom : Finset Pos)
    (posAssign : Pos → Assignment n)
    (posOk : Pos → Finset ι → Bool)
    (hpos_empty : ∀ x ∈ posDom, posOk x ∅ = true)
    (hpos_anti : ∀ x ∈ posDom, ∀ {A B : Finset ι}, A ⊆ B → posOk x B = true → posOk x A = true)
    (hpos_union : ∀ x ∈ posDom, ∀ A B : Finset ι,
      posOk x A = true → posOk x B = true → posOk x (A ∪ B) = true)
    (hpos_big : ∀ Z : Finset ι, ℓ < Z.card →
      (posDom.filter (fun x => posOk x Z = true)).card ≤ posSetBound)
    (negAssign : Neg → Assignment n)
    (negOk : Neg → Finset ι → Bool)
    (hneg_anti : ∀ y : Neg, ∀ {A B : Finset ι}, A ⊆ B → negOk y B = true → negOk y A = true)
    (badOfPluck : Finset (Finset ι) → Finset ι → Finset Neg)
    (hbad_spec : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) →
      ∀ y : Neg, y ∉ badOfPluck T core → negOk y core = true → ∃ A ∈ T, negOk y A = true)
    (hbad_card : ∀ (T : Finset (Finset ι)) (core : Finset ι),
      T.card = p → IsSunflower T core → core ∉ T →
      (∀ X ∈ T, X.card ≤ ℓ) → (badOfPluck T core).card ≤ negStepBound)
    (varApprox : Fin n → GenRealApprox ι)
    (hvar_val : ∀ v, ValidGenRealApprox ℓ p (varApprox v))
    (hvar_pos : ∀ x ∈ posDom, ∀ v, boolToRat (posAssign x v) ≤ (varApprox v).evalOn (posOk x))
    (hvar_neg : ∀ y : Neg, ∀ v, (varApprox v).evalOn (negOk y) ≤ boolToRat (negAssign y v))
    (C : MonotoneRealCircuit n) :
    let m' := sunflowerThreshold ℓ (p + 1)
    ∃ (Φout : GenRealApprox ι) (posErr : Finset Pos) (negErr : Finset Neg),
      ValidGenRealApprox ℓ p Φout ∧
      posErr.card ≤ C.size * ((m' + 1) ^ 2 * posSetBound) ∧
      negErr.card ≤ C.size * ((ℓ + 1) * (m' + 1) ^ 2 * negStepBound) ∧
      (∀ x ∈ posDom, x ∉ posErr → C.eval (posAssign x) ≤ Φout.evalOn (posOk x)) ∧
      (∀ y : Neg, y ∉ negErr → Φout.evalOn (negOk y) ≤ C.eval (negAssign y)) := by
  intro m'
  have hwire_pos : ∀ (approxes : List (GenRealApprox ι)) (vals : List ℚ) (x : Pos),
      x ∈ posDom → vals.length = approxes.length →
      (∀ i < vals.length, vals.getD i 0 ≤
        (approxes.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (posOk x)) →
      ∀ w : MRCWire n,
        w.eval (posAssign x) vals ≤ (genApproxOfWire varApprox approxes w).evalOn (posOk x) := by
    intro approxes vals x hx hlen hgate w
    cases w with
    | const c => simp [MRCWire.eval, genApproxOfWire, GenRealApprox.evalOn]
    | var v => exact hvar_pos x hx v
    | gate idx =>
        by_cases hlt : idx < vals.length
        · exact hgate idx hlt
        · have hge1 : vals.length ≤ idx := Nat.le_of_not_lt hlt
          have hge2 : approxes.length ≤ idx := hlen ▸ hge1
          dsimp only [MRCWire.eval, genApproxOfWire, GenRealApprox.evalOn]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have hwire_neg : ∀ (approxes : List (GenRealApprox ι)) (vals : List ℚ) (y : Neg),
      vals.length = approxes.length →
      (∀ i < vals.length,
        (approxes.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (negOk y) ≤
          vals.getD i 0) →
      ∀ w : MRCWire n,
        (genApproxOfWire varApprox approxes w).evalOn (negOk y) ≤ w.eval (negAssign y) vals := by
    intro approxes vals y hlen hgate w
    cases w with
    | const c => simp [MRCWire.eval, genApproxOfWire, GenRealApprox.evalOn]
    | var v => exact hvar_neg y v
    | gate idx =>
        by_cases hlt : idx < vals.length
        · exact hgate idx hlt
        · have hge1 : vals.length ≤ idx := Nat.le_of_not_lt hlt
          have hge2 : approxes.length ≤ idx := hlen ▸ hge1
          dsimp only [MRCWire.eval, genApproxOfWire, GenRealApprox.evalOn]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have hgo : ∀ (gs : List (MRCGate n)) (acc : List (GenRealApprox ι))
      (posErr₀ : Finset Pos) (negErr₀ : Finset Neg),
      (∀ Φ ∈ acc, ValidGenRealApprox ℓ p Φ) →
      ∃ (res : List (GenRealApprox ι)) (posErr : Finset Pos) (negErr : Finset Neg),
        res.length = acc.length + gs.length ∧
        posErr₀ ⊆ posErr ∧
        negErr₀ ⊆ negErr ∧
        (∀ Φ ∈ res, ValidGenRealApprox ℓ p Φ) ∧
        posErr.card ≤ posErr₀.card + gs.length * ((m' + 1) ^ 2 * posSetBound) ∧
        negErr.card ≤ negErr₀.card + gs.length * ((ℓ + 1) * (m' + 1) ^ 2 * negStepBound) ∧
        (∀ x ∈ posDom, x ∉ posErr → ∀ vals : List ℚ, vals.length = acc.length →
          (∀ i < vals.length, vals.getD i 0 ≤
            (acc.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (posOk x)) →
          ∀ i < (evalMRCGates (posAssign x) gs vals).length,
            (evalMRCGates (posAssign x) gs vals).getD i 0 ≤
              (res.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (posOk x)) ∧
        (∀ y : Neg, y ∉ negErr → ∀ vals : List ℚ, vals.length = acc.length →
          (∀ i < vals.length,
            (acc.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (negOk y) ≤
              vals.getD i 0) →
          ∀ i < (evalMRCGates (negAssign y) gs vals).length,
            (res.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (negOk y) ≤
              (evalMRCGates (negAssign y) gs vals).getD i 0) := by
    intro gs
    induction gs with
    | nil =>
        intro acc pe ne hacc
        exact ⟨acc, pe, ne, rfl, Finset.Subset.refl _, Finset.Subset.refl _, hacc,
          by simp, by simp, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩
    | cons g gs ih =>
        intro acc pe ne hacc
        have hstep : ∃ (Φnew : GenRealApprox ι) (pe1 : Finset Pos) (ne1 : Finset Neg),
            ValidGenRealApprox ℓ p Φnew ∧
            pe1.card ≤ (m' + 1) ^ 2 * posSetBound ∧
            ne1.card ≤ (ℓ + 1) * (m' + 1) ^ 2 * negStepBound ∧
            (∀ x ∈ posDom, x ∉ pe1 → ∀ vals : List ℚ, vals.length = acc.length →
              (∀ i < vals.length, vals.getD i 0 ≤
                (acc.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (posOk x)) →
              g.eval (posAssign x) vals ≤ Φnew.evalOn (posOk x)) ∧
            (∀ y : Neg, y ∉ ne1 → ∀ vals : List ℚ, vals.length = acc.length →
              (∀ i < vals.length,
                (acc.getD i { base := 0, supp := ∅, weight := fun _ => 0 }).evalOn (negOk y) ≤
                  vals.getD i 0) →
              Φnew.evalOn (negOk y) ≤ g.eval (negAssign y) vals) := by
          cases g with
          | unary f hf w =>
              let Φw := genApproxOfWire varApprox acc w
              have hΦw := genApproxOfWire_valid varApprox hvar_val acc hacc w
              let Φnew : GenRealApprox ι :=
                { base := f Φw.base, supp := Φw.supp, weight := fun X => f (Φw.weight X) }
              refine ⟨Φnew, ∅, ∅, hΦw, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
              · intro x hx _ vals hlen hgate
                dsimp only [MRCGate.eval, Φnew, GenRealApprox.evalOn]
                rw [evalMax_map_mono f hf]
                exact hf _ _ (hwire_pos acc vals x hx hlen hgate w)
              · intro y _ vals hlen hgate
                dsimp only [MRCGate.eval, Φnew, GenRealApprox.evalOn]
                rw [evalMax_map_mono f hf]
                exact hf _ _ (hwire_neg acc vals y hlen hgate w)
          | binary fn hfn wL wR =>
              let ΦL := genApproxOfWire varApprox acc wL
              let ΦR := genApproxOfWire varApprox acc wR
              have hΦL := genApproxOfWire_valid varApprox hvar_val acc hacc wL
              have hΦR := genApproxOfWire_valid varApprox hvar_val acc hacc wR
              obtain ⟨Φnew, pe1, ne1, hval', hpe1, hne1, hpos1, hneg1⟩ :=
                gen_mrc_approx_binary_gate hp posDom posOk hpos_empty hpos_anti hpos_union hpos_big
                  negOk hneg_anti badOfPluck hbad_spec hbad_card hΦL hΦR fn hfn
              refine ⟨Φnew, pe1, ne1, hval', hpe1, hne1, ?_, ?_⟩
              · intro x hx hxnot vals hlen hgate
                dsimp only [MRCGate.eval]
                exact le_trans
                  (hfn _ _ _ _ (hwire_pos acc vals x hx hlen hgate wL)
                    (hwire_pos acc vals x hx hlen hgate wR))
                  (hpos1 x hx hxnot)
              · intro y hynot vals hlen hgate
                dsimp only [MRCGate.eval]
                exact le_trans (hneg1 y hynot)
                  (hfn _ _ _ _ (hwire_neg acc vals y hlen hgate wL)
                    (hwire_neg acc vals y hlen hgate wR))
        obtain ⟨Φnew, pe1, ne1, hval', hpe1, hne1, hpos1, hneg1⟩ := hstep
        have hacc' : ∀ Φ ∈ acc ++ [Φnew], ValidGenRealApprox ℓ p Φ := by
          intro Φ hΦ
          rcases List.mem_append.mp hΦ with h1 | h2
          · exact hacc Φ h1
          · rw [List.mem_singleton.mp h2]; exact hval'
        obtain ⟨res, pe', ne', hlen', hpe_sub, hne_sub, hres_val, hpe_card, hne_card, hpos', hneg'⟩ :=
          ih (acc ++ [Φnew]) (pe ∪ pe1) (ne ∪ ne1) hacc'
        refine ⟨res, pe', ne', ?_, Finset.Subset.trans Finset.subset_union_left hpe_sub,
          Finset.Subset.trans Finset.subset_union_left hne_sub, hres_val, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton] at hlen'
          simp only [List.length_cons]; omega
        · have hu := Finset.card_union_le pe pe1
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · have hu := Finset.card_union_le ne ne1
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · intro x hx hxnot vals hlen hgate i hi
          have hxnot1 : x ∉ pe1 := fun h => hxnot (hpe_sub (Finset.mem_union_right _ h))
          apply hpos' x hx hxnot (vals ++ [g.eval (posAssign x) vals])
            (by simp [hlen]) _ i hi
          intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < vals.length
          · have hltA : k < acc.length := hlen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              List.getElem?_append_left hltA]
            exact hgate k hlt
          · have heq : k = vals.length := by omega
            subst heq
            have hgeA : acc.length ≤ vals.length := Nat.le_of_eq hlen.symm
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_append_right hgeA, ← hlen]
            exact hpos1 x hx hxnot1 vals hlen hgate
        · intro y hynot vals hlen hgate i hi
          have hynot1 : y ∉ ne1 := fun h => hynot (hne_sub (Finset.mem_union_right _ h))
          apply hneg' y hynot (vals ++ [g.eval (negAssign y) vals])
            (by simp [hlen]) _ i hi
          intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < vals.length
          · have hltA : k < acc.length := hlen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              List.getElem?_append_left hltA]
            exact hgate k hlt
          · have heq : k = vals.length := by omega
            subst heq
            have hgeA : acc.length ≤ vals.length := Nat.le_of_eq hlen.symm
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_append_right hgeA, ← hlen]
            exact hneg1 y hynot1 vals hlen hgate
  obtain ⟨res, posErr, negErr, hres_len, _, _, hres_val, hpe_card, hne_card, hpos_inv, hneg_inv⟩ :=
    hgo C.gates [] ∅ ∅ (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hres_len hpe_card hne_card
  let Φout := genApproxOfWire varApprox res C.output
  refine ⟨Φout, posErr, negErr, genApproxOfWire_valid varApprox hvar_val res hres_val C.output,
    hpe_card, hne_card, ?_, ?_⟩
  · intro x hx hxnot
    have hlen : (evalMRCGates (posAssign x) C.gates []).length = res.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hres_len]
    exact hwire_pos res (evalMRCGates (posAssign x) C.gates []) x hx hlen
      (hpos_inv x hx hxnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))) C.output
  · intro y hynot
    have hlen : (evalMRCGates (negAssign y) C.gates []).length = res.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hres_len]
    exact hwire_neg res (evalMRCGates (negAssign y) C.gates []) y hlen
      (hneg_inv y hynot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))) C.output

end PNP.CuttingPlanesRealInterpolationCore
