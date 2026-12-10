/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.ABO84RandomizedAC0CollapseTheorem
import PNP.RegularFormulaCriticalityRossman19Atlas
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Separation of `AC⁰[⊕]` Formulas and Circuits Atlas (Rossman–Srinivasan '17)

This zero-Mathlib-import synthesis atlas completes the four-module formalization of
Benjamin Rossman & Srikanth Srinivasan, *Separation of `AC⁰[⊕]` Formulas and Circuits*
(ICALP 2017, `doi:10.4230/LIPIcs.ICALP.2017.50`; ECCC TR17-022):

`RS17ProbPolyFormulaCore` → `RS17ApproxMajFormulaLBTheorem` →
`RS17MonotoneApproxMajCircuitCore` → `AC0XorFormulaVsCircuitRS17Atlas`

## Main Results

1. **Projection, Zero-Padding, Formula Restriction, & Circuit Embedding (`Section 1`):**
   - Defines prefix projection `projPrefix hk`, zero-padding `padFalse hk`, `RS17Formula`
     trailing-coordinate restriction `restrictTrailingFalse` preserving exact `depth`,
     `leafSize`, and zero-padded evaluation, and `embedVarsMono` lifting monotone
     `k`-input circuits to `n`-input circuits (`k ≤ n`) without increasing depth or gate count.
2. **Flagship Theorems `Theorem 1(i)` & `Theorem 1(ii)` (`Section 2`):**
   - **`rs17_theorem1_i_optimal_formula_vs_circuit_sep` (`Theorem 1(i)`):**
     For `n ≥ ⌈exp(2^42)⌉` and `2 ≤ d ≤ (1 / 10^5) · (ln n / ln ln n)`, constructs an explicit
     depth-`≤ d` monotone `AC⁰` circuit `C : MonoAC0Circuit n` (`C.numGates ≤ n`) and pure
     `AC0Circuit` `Ca = C.toAC0Circuit` (`Ca.gates.length ≤ 2 * n`) such that every depth-`≤ d`
     `AC⁰[⊕]` formula computing `C.eval` (or any `(1 / 4)`-Approximate Majority on the fixed
     `k`-coordinate projection slice) requires leaf size at least `n ^ ((1 / 10^8) · d)`.
   - **`rs17_theorem1_ii_ac0xor_formula_ssub_circuit` (`Theorem 1(ii)`):**
     For every depth schedule `d : Nat → Nat` with `ω(1) ≤ d(n) ≤ o(log n)`, exhibits a single
     fixed language `L : Word → Bool` decided at every length `n` by depth-`≤ d(n)` linear-size
     monotone and pure `AC⁰` circuits (`numGates ≤ n`, `Ca.gates.length ≤ 2 * n` for `n ≥ 1`),
     yet requiring strictly super-polynomial leaf size in depth-`≤ d(n)` `AC⁰[⊕]` formulas.
3. **Complete Paper Ledger & `[RS17-E1]`–`[RS17-E6]` Errata Atlas (`Section 3`):**
   - Packages `Lemma 8`, `Lemma 9`, `Theorem 10` (with `[RS17-E6]` depth-2 step), `Corollary 5`,
     `Corollary 11`, generalized `Lemma 12` (`[RS17-E1, E2]`), `Theorem 13` (with `[RS17-E3]`
     depth-2 construction and Stirling-free central binomial bounds), and `PARITY ∉ AC⁰[MOD_p]`
     below `Ω(log n)` depth (`p ≠ 2`).
4. **Live Cross-Module `AC⁰` & Criticality Bridges (`Section 4`):**
   - Contrasts RS17's monotone `AC⁰` construction vs. `AC⁰[⊕]` formula lower bounds against
     `ABO84` (`RAC⁰ = AC⁰` constant-depth poly-size Approximate Majority), `HRST17` +
     Smolensky '93 (`AC⁰` depth hierarchy vs. `AC⁰[MOD_p]` formulas), and Rossman '19 criticality
     (`IsCritical`, exponential Fourier LMN tails, and average sensitivity).
5. **Peano-Free Complexity-Barrier Atlas, Concrete Witnesses, & Isolated Peano Capstone (`Section 5`):**
   - Connects the unconditional RS17 frontier to relativization, natural proofs, algebrization, and
     bounded arithmetic without any Peano hypothesis, verifies concrete `decide` witnesses, and
     isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
     capstone `rs17_peano_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.AC0XorFormulaVsCircuitRS17Atlas

open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.RS17ProbPolyFormulaCore
open PNP.RS17ApproxMajFormulaLBTheorem
open PNP.RS17MonotoneApproxMajCircuitCore

/-! ## Section 1: Prefix Projection, Zero-Padding, Formula Restriction, & Circuit Embedding -/

/-- Project `x : Cube n` onto its first `k` coordinates (`k ≤ n`). -/
def projPrefix {k n : Nat} (hk : k ≤ n) (x : Cube n) : Cube k :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Pad `y : Cube k` with `false` on coordinates `i ≥ k` to obtain a point in `Cube n`. -/
def padFalse {k n : Nat} (_hk : k ≤ n) (y : Cube k) : Cube n :=
  fun i => if h : i.val < k then y ⟨i.val, h⟩ else false

/-- Prefix projection recovers `y` exactly from its zero-padded extension `padFalse hk y`. -/
theorem projPrefix_padFalse {k n : Nat} (hk : k ≤ n) (y : Cube k) :
    projPrefix hk (padFalse hk y) = y := by
  funext i
  unfold projPrefix padFalse
  simp [i.isLt]

/-- Convert a binary `Word` of length `n` to `Cube n` using `OracleCircuit.lookup`. -/
def wordToCube (n : Nat) (w : PNP.OracleCircuit.Word) : Cube n :=
  fun i => PNP.OracleCircuit.lookup w i.val

/-- `wordOfFun (wordToCube n w)` recovers `w` whenever `w.length = n`. -/
theorem wordOfFun_wordToCube {n : Nat} {w : PNP.OracleCircuit.Word} (hw : w.length = n) :
    PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun (wordToCube n w) = w := by
  apply List.ext_getElem
  · simp [PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun, hw]
  · intro i _ h2
    simp only [PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun, wordToCube,
      PNP.OracleCircuit.lookup, List.getElem_ofFn]
    rw [List.getElem?_eq_getElem h2, Option.getD_some]

/-- `wordToCube n (wordOfFun x)` recovers `x` identically for every `x : Cube n`. -/
theorem wordToCube_wordOfFun {n : Nat} (x : Cube n) :
    wordToCube n (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = x := by
  funext i
  exact PNP.AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x i

mutual
  /-- Restrict an `RS17Formula n p` by substituting `false` for all variables `i ≥ k` (`k ≤ n`). -/
  def restrictTrailingFalse {k n p : Nat} (hk : k ≤ n) :
      RS17Formula n p → RS17Formula k p
    | .const b => .const b
    | .var i => if h : i.val < k then .var ⟨i.val, h⟩ else .const false
    | .not G => .not (restrictTrailingFalse hk G)
    | .bigAnd cs => .bigAnd (restrictTrailingFalseList hk cs)
    | .bigOr cs => .bigOr (restrictTrailingFalseList hk cs)
    | .modP cs => .modP (restrictTrailingFalseList hk cs)

  /-- Restrict a list of `RS17Formula n p` children by substituting `false` on coordinates `i ≥ k`. -/
  def restrictTrailingFalseList {k n p : Nat} (hk : k ≤ n) :
      List (RS17Formula n p) → List (RS17Formula k p)
    | [] => []
    | g :: gs =>
        restrictTrailingFalse hk g ::
          restrictTrailingFalseList hk gs
end

/-- `restrictTrailingFalse` evaluates on `y : Cube k` identically to the original formula on
`padFalse hk y`. -/
theorem restrictTrailingFalse_eval {k n p : Nat} (hk : k ≤ n)
    (F : RS17Formula n p) (y : Cube k) :
    (restrictTrailingFalse hk F).eval y = F.eval (padFalse hk y) := by
  induction F using RS17Formula.ind with
  | hconst b => rfl
  | hvar i =>
      unfold restrictTrailingFalse padFalse
      by_cases hi : i.val < k <;> simp [RS17Formula.eval, hi]
  | hnot G ih =>
      simp only [restrictTrailingFalse, RS17Formula.eval, ih]
  | hbigAnd cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.eval]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).eval y = g.eval (padFalse hk y)) →
          RS17Formula.evalAll (restrictTrailingFalseList hk l) y =
            RS17Formula.evalAll l (padFalse hk y) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.evalAll]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      exact hlist cs ih
  | hbigOr cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.eval]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).eval y = g.eval (padFalse hk y)) →
          RS17Formula.evalAny (restrictTrailingFalseList hk l) y =
            RS17Formula.evalAny l (padFalse hk y) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.evalAny]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      exact hlist cs ih
  | hmodP cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.eval]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).eval y = g.eval (padFalse hk y)) →
          RS17Formula.evalCount (restrictTrailingFalseList hk l) y =
            RS17Formula.evalCount l (padFalse hk y) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.evalCount]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]

/-- `restrictTrailingFalse` preserves formula depth exactly. -/
theorem restrictTrailingFalse_depth {k n p : Nat} (hk : k ≤ n)
    (F : RS17Formula n p) : (restrictTrailingFalse hk F).depth = F.depth := by
  induction F using RS17Formula.ind with
  | hconst _ => rfl
  | hvar i =>
      unfold restrictTrailingFalse
      by_cases hi : i.val < k <;> simp [RS17Formula.depth, hi]
  | hnot G ih =>
      simp only [restrictTrailingFalse, RS17Formula.depth, ih]
  | hbigAnd cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.depth]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).depth = g.depth) →
          RS17Formula.depthMax (restrictTrailingFalseList hk l) =
            RS17Formula.depthMax l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.depthMax]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]
  | hbigOr cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.depth]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).depth = g.depth) →
          RS17Formula.depthMax (restrictTrailingFalseList hk l) =
            RS17Formula.depthMax l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.depthMax]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]
  | hmodP cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.depth]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).depth = g.depth) →
          RS17Formula.depthMax (restrictTrailingFalseList hk l) =
            RS17Formula.depthMax l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.depthMax]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]

/-- `restrictTrailingFalse` preserves formula leaf size exactly. -/
theorem restrictTrailingFalse_leafSize {k n p : Nat} (hk : k ≤ n)
    (F : RS17Formula n p) : (restrictTrailingFalse hk F).leafSize = F.leafSize := by
  induction F using RS17Formula.ind with
  | hconst _ => rfl
  | hvar i =>
      unfold restrictTrailingFalse
      by_cases hi : i.val < k <;> simp [RS17Formula.leafSize, hi]
  | hnot G ih =>
      simp only [restrictTrailingFalse, RS17Formula.leafSize, ih]
  | hbigAnd cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.leafSize]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).leafSize = g.leafSize) →
          RS17Formula.leafSizeSum (restrictTrailingFalseList hk l) =
            RS17Formula.leafSizeSum l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.leafSizeSum]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]
  | hbigOr cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.leafSize]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).leafSize = g.leafSize) →
          RS17Formula.leafSizeSum (restrictTrailingFalseList hk l) =
            RS17Formula.leafSizeSum l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.leafSizeSum]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]
  | hmodP cs ih =>
      simp only [restrictTrailingFalse, RS17Formula.leafSize]
      have hlist : ∀ l : List (RS17Formula n p),
          (∀ g ∈ l, (restrictTrailingFalse hk g).leafSize = g.leafSize) →
          RS17Formula.leafSizeSum (restrictTrailingFalseList hk l) =
            RS17Formula.leafSizeSum l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons g gs ihs =>
            simp only [restrictTrailingFalseList, RS17Formula.leafSizeSum]
            rw [hl g List.mem_cons_self,
              ihs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))]
      rw [hlist cs ih]

/-- Map wire indices from a `k`-input `MonoAC0Circuit` with `b` prior gates into `n` inputs
(`k ≤ n`), fixing input wires `< k` and shifting internal gate indices by `n - k`. -/
def mapEmbedWire {k n : Nat} (hk : k ≤ n) (b : Nat) (u : Fin (k + b)) : Fin (n + b) :=
  if h : u.val < k then
    ⟨u.val, Nat.lt_of_lt_of_le h (Nat.le_add_right_of_le hk)⟩
  else
    ⟨u.val + (n - k), by omega⟩

/-- Lift a monotone gate operator from `k + i` prior wires to `n + i` prior wires (`k ≤ n`). -/
def mapMonoGateOp {k n i : Nat} (hk : k ≤ n) : MonoGateOp (k + i) → MonoGateOp (n + i)
  | .const c => .const c
  | .bigOr ws => .bigOr (ws.map (mapEmbedWire hk i))
  | .bigAnd ws => .bigAnd (ws.map (mapEmbedWire hk i))

/-- Embed a `MonoAC0Circuit k` into `MonoAC0Circuit n` (`k ≤ n`), keeping identical gate count,
evaluating on `x : Cube n` as `C.eval (projPrefix hk x)`, and preserving depth bounds. -/
def embedVarsMono {k n : Nat} (hk : k ≤ n) (C : MonoAC0Circuit k) :
    MonoAC0Circuit n where
  numGates := C.numGates
  gates := fun i => mapMonoGateOp hk (C.gates i)
  output := mapEmbedWire hk C.numGates C.output

private theorem mapEmbedWire_lt_add {k n b₁ b₂ : Nat} (hk : k ≤ n)
    (u : Fin (k + b₁)) (h : u.val < k + b₂) :
    (mapEmbedWire hk b₁ u).val < n + b₂ := by
  unfold mapEmbedWire
  by_cases hu : u.val < k
  · simp only [hu, ↓reduceDIte]; omega
  · simp only [hu, ↓reduceDIte]; omega

private theorem mapEmbedWire_val_lt {k n b₁ b₂ : Nat} (hk : k ≤ n)
    (u : Fin (k + b₁)) (h : u.val < k + b₂) :
    (⟨(mapEmbedWire hk b₁ u).val, mapEmbedWire_lt_add hk u h⟩ : Fin (n + b₂)) =
      mapEmbedWire hk b₂ ⟨u.val, h⟩ := by
  ext
  unfold mapEmbedWire
  by_cases hu : u.val < k <;> simp [hu]

private theorem evalMonoWire_at_gate {n numGates : Nat}
    (g : (i : Fin numGates) → MonoGateOp (n + i.val))
    (x : Cube n) (i : Fin numGates) (w : Fin (n + numGates))
    (hw : w.val = n + i.val) :
    evalMonoWire n numGates g x w =
      match g i with
      | .const c => c
      | .bigOr ws => ws.any (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)
      | .bigAnd ws => ws.all (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩) := by
  have hge : ¬ w.val < n := by omega
  have hj : (⟨w.val - n, by omega⟩ : Fin numGates) = i :=
    Fin.ext (show w.val - n = i.val by omega)
  have hcongr : ∀ {j : Fin numGates}, j = i →
      (match g j with
      | .const c => c
      | .bigOr ws => ws.any (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left j.isLt n)⟩)
      | .bigAnd ws => ws.all (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left j.isLt n)⟩)) =
      (match g i with
      | .const c => c
      | .bigOr ws => ws.any (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)
      | .bigAnd ws => ws.all (fun u =>
          evalMonoWire n numGates g x ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)) := by
    rintro j rfl; rfl
  conv_lhs => unfold evalMonoWire; simp only [hge, ↓reduceDIte]
  exact hcongr hj

private theorem monoWireDepth_at_gate {n numGates : Nat}
    (g : (i : Fin numGates) → MonoGateOp (n + i.val))
    (i : Fin numGates) (w : Fin (n + numGates)) (hw : w.val = n + i.val) :
    monoWireDepth n numGates g w =
      match g i with
      | .const _ => 0
      | .bigOr ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + i.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)) 0
      | .bigAnd ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + i.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)) 0 := by
  have hge : ¬ w.val < n := by omega
  have hj : (⟨w.val - n, by omega⟩ : Fin numGates) = i :=
    Fin.ext (show w.val - n = i.val by omega)
  have hcongr : ∀ {j : Fin numGates}, j = i →
      (match g j with
      | .const _ => 0
      | .bigOr ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + j.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left j.isLt n)⟩)) 0
      | .bigAnd ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + j.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left j.isLt n)⟩)) 0) =
      (match g i with
      | .const _ => 0
      | .bigOr ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + i.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)) 0
      | .bigAnd ws => 1 + ws.foldl (fun (acc : Nat) (u : Fin (n + i.val)) => max acc
          (monoWireDepth n numGates g
            ⟨u.val, Nat.lt_trans u.isLt (Nat.add_lt_add_left i.isLt n)⟩)) 0) := by
    rintro j rfl; rfl
  conv_lhs => unfold monoWireDepth; simp only [hge, ↓reduceDIte]
  exact hcongr hj

private theorem embedVarsMono_wire_eval_and_depth {k n : Nat} (hk : k ≤ n)
    (C : MonoAC0Circuit k) (x : Cube n) (w : Fin (k + C.numGates)) :
    (embedVarsMono hk C).evalWire x (mapEmbedWire hk C.numGates w) =
      C.evalWire (projPrefix hk x) w ∧
    (embedVarsMono hk C).wireDepth (mapEmbedWire hk C.numGates w) = C.wireDepth w := by
  suffices h : ∀ (m : Nat) (w : Fin (k + C.numGates)), w.val = m →
      (embedVarsMono hk C).evalWire x (mapEmbedWire hk C.numGates w) =
        C.evalWire (projPrefix hk x) w ∧
      (embedVarsMono hk C).wireDepth (mapEmbedWire hk C.numGates w) = C.wireDepth w from
    h w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro w hwm
      subst hwm
      by_cases hlt : w.val < k
      · have hval : (mapEmbedWire hk C.numGates w).val = w.val := by
          simp [mapEmbedWire, hlt]
        have hlt_n : (mapEmbedWire hk C.numGates w).val < n := by omega
        constructor
        · unfold MonoAC0Circuit.evalWire
          dsimp only [embedVarsMono]
          unfold evalMonoWire
          simp only [hlt_n, hlt, ↓reduceDIte]
          change x ⟨(mapEmbedWire hk C.numGates w).val, hlt_n⟩ = projPrefix hk x ⟨w.val, hlt⟩
          unfold projPrefix
          congr 1; ext; exact hval
        · unfold MonoAC0Circuit.wireDepth
          dsimp only [embedVarsMono]
          unfold monoWireDepth
          simp only [hlt_n, hlt, ↓reduceDIte]
      · have hval : (mapEmbedWire hk C.numGates w).val = w.val + (n - k) := by
          simp [mapEmbedWire, hlt]
        let i : Fin C.numGates := ⟨w.val - k, by omega⟩
        have hw_k : w.val = k + i.val := by dsimp [i]; omega
        have hw_n : (mapEmbedWire hk C.numGates w).val = n + i.val := by
          dsimp [i]; rw [hval]; omega
        unfold MonoAC0Circuit.evalWire MonoAC0Circuit.wireDepth
        dsimp only [embedVarsMono]
        rw [evalMonoWire_at_gate _ x i _ hw_n, evalMonoWire_at_gate C.gates (projPrefix hk x) i w hw_k,
          monoWireDepth_at_gate _ i _ hw_n, monoWireDepth_at_gate C.gates i w hw_k]
        dsimp only [mapMonoGateOp]
        have hfold_congr : ∀ {α : Type} (l : List α) (f₁ f₂ : α → Nat) (init : Nat),
            (∀ a ∈ l, f₁ a = f₂ a) →
            l.foldl (fun acc a => max acc (f₁ a)) init =
              l.foldl (fun acc a => max acc (f₂ a)) init := by
          intro α l f₁ f₂ init hf
          induction l generalizing init with
          | nil => rfl
          | cons a rest ihr =>
              simp only [List.foldl_cons, hf a List.mem_cons_self]
              exact ihr _ (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        cases hg : C.gates i with
        | const c => exact ⟨rfl, rfl⟩
        | bigOr ws =>
            simp only [List.any_map, List.foldl_map]
            constructor
            · congr 1
              funext u
              have hu_lt : u.val < w.val := by
                have := u.isLt; dsimp [i] at this; omega
              have hmap := mapEmbedWire_val_lt hk u (by omega : u.val < k + C.numGates)
              have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1
              simpa [MonoAC0Circuit.evalWire, embedVarsMono, mapMonoGateOp,
                Function.comp_def, hmap] using ihu
            · congr 1
              refine hfold_congr ws _ _ 0 fun u _ => ?_
              have hu_lt : u.val < w.val := by
                have := u.isLt; dsimp [i] at this; omega
              have hmap := mapEmbedWire_val_lt hk u (by omega : u.val < k + C.numGates)
              have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
              simpa [MonoAC0Circuit.wireDepth, embedVarsMono, mapMonoGateOp, hmap] using ihu
        | bigAnd ws =>
            simp only [List.all_map, List.foldl_map]
            constructor
            · congr 1
              funext u
              have hu_lt : u.val < w.val := by
                have := u.isLt; dsimp [i] at this; omega
              have hmap := mapEmbedWire_val_lt hk u (by omega : u.val < k + C.numGates)
              have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1
              simpa [MonoAC0Circuit.evalWire, embedVarsMono, mapMonoGateOp,
                Function.comp_def, hmap] using ihu
            · congr 1
              refine hfold_congr ws _ _ 0 fun u _ => ?_
              have hu_lt : u.val < w.val := by
                have := u.isLt; dsimp [i] at this; omega
              have hmap := mapEmbedWire_val_lt hk u (by omega : u.val < k + C.numGates)
              have ihu := (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
              simpa [MonoAC0Circuit.wireDepth, embedVarsMono, mapMonoGateOp, hmap] using ihu

/-- `embedVarsMono` preserves circuit evaluation under `projPrefix hk`. -/
theorem embedVarsMono_eval {k n : Nat} (hk : k ≤ n) (C : MonoAC0Circuit k)
    (x : Cube n) :
    (embedVarsMono hk C).eval x = C.eval (projPrefix hk x) :=
  (embedVarsMono_wire_eval_and_depth hk C x C.output).1

/-- `embedVarsMono` never increases circuit depth. -/
theorem embedVarsMono_depth_le {k n : Nat} (hk : k ≤ n) (C : MonoAC0Circuit k) :
    (embedVarsMono hk C).depth ≤ C.depth := by
  change (Finset.univ : Finset (Fin (n + C.numGates))).sup
    (fun v : Fin (n + C.numGates) =>
      monoWireDepth n C.numGates (fun i => mapMonoGateOp hk (C.gates i)) v) ≤
    C.depth
  apply Finset.sup_le
  intro v _
  by_cases hlt : v.val < n
  · conv_lhs => unfold monoWireDepth
    simp only [hlt, ↓reduceDIte, Nat.zero_le]
  · let w : Fin (k + C.numGates) := ⟨k + (v.val - n), by omega⟩
    have hw_not_lt : ¬ w.val < k := by dsimp [w]; omega
    have hv_eq : v = mapEmbedWire hk C.numGates w := by
      ext
      dsimp only [mapEmbedWire]
      simp only [hw_not_lt, ↓reduceDIte]
      dsimp only [w]
      omega
    have hdepth := (embedVarsMono_wire_eval_and_depth hk C (fun _ => false) w).2
    dsimp only [MonoAC0Circuit.wireDepth, embedVarsMono] at hdepth
    change monoWireDepth n C.numGates (fun i => mapMonoGateOp hk (C.gates i)) v ≤ C.depth
    rw [hv_eq, hdepth]
    exact Finset.le_sup (Finset.mem_univ w)

/-- Fallback constant-`false` `MonoAC0Circuit n` with `1` gate and depth `0` for non-asymptotic
base cases (`n < N₀` or `d n < 4`). -/
def trivialFalseMonoAC0 (n : Nat) : MonoAC0Circuit n where
  numGates := 1
  gates := fun _ => .const false
  output := ⟨n, Nat.lt_succ_self n⟩

/-- `trivialFalseMonoAC0 n` has depth `0` and evaluates to `false` on all inputs. -/
theorem trivialFalseMonoAC0_spec (n : Nat) :
    (trivialFalseMonoAC0 n).depth = 0 ∧
    (trivialFalseMonoAC0 n).numGates = 1 ∧
    ∀ x : Cube n, (trivialFalseMonoAC0 n).eval x = false := by
  refine ⟨?_, rfl, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    unfold MonoAC0Circuit.depth
    apply Finset.sup_le
    intro v _
    unfold MonoAC0Circuit.wireDepth monoWireDepth trivialFalseMonoAC0
    by_cases hv : v.val < n <;> simp [hv]
  · intro x
    unfold MonoAC0Circuit.eval MonoAC0Circuit.evalWire evalMonoWire trivialFalseMonoAC0
    simp

private theorem circuitFamily_eval_word_eq {F : ∀ m : Nat, MonoAC0Circuit m}
    {n : Nat} {w : PNP.OracleCircuit.Word} (hw : w.length = n) :
    (F w.length).eval (wordToCube w.length w) = (F n).eval (wordToCube n w) := by
  subst hw; rfl

/-! ## Section 2: Main Separations — `Theorem 1(i)` and `Theorem 1(ii)` (RS17 §1 & §5) -/

/-- **`Theorem 1(i)` (Rossman–Srinivasan, ICALP 2017, Optimal Depth-`d` Separation):**
For every `n ≥ ⌈exp(2^42)⌉` and every depth `2 ≤ d ≤ (1 / 10^5) · (ln n / ln ln n)`:
1. There exists a monotone `AC⁰` circuit `C : MonoAC0Circuit n` of depth `≤ d` and `C.numGates ≤ n`,
   together with its compiled pure `AC0Circuit` `Ca = C.toAC0Circuit` (`Ca.WellFormed`, `isPureAC0`,
   `Ca.varCount = n`, `Ca.depth ≤ d`, `Ca.gates.length ≤ 2 * n`), computing `C.eval`;
2. There exists a projection arity `11 ≤ k ≤ n` whose zero-padded slice `padFalse hk` witnesses
   `(1 / 4, k)`-Approximate Majority (`IsApproxMaj` and `IsApproxMajStrict`);
3. Every depth-`≤ d` `AC⁰[⊕]` formula `F : RS17Formula n 2` computing `C.eval` (or any
   `(1 / 4)`-Approximate Majority on the `padFalse hk` slice) has leaf size at least
   `n ^ ((1 / 10^8) · d)`. -/
theorem rs17_theorem1_i_optimal_formula_vs_circuit_sep {n d : Nat}
    (hn : Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n) (hd : 2 ≤ d)
    (hd_log : (d : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :
    ∃ (C : MonoAC0Circuit n) (k : Nat) (hk : k ≤ n),
      C.depth ≤ d ∧ C.numGates ≤ n ∧
      C.toAC0Circuit.WellFormed ∧
      PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 C.toAC0Circuit ∧
      C.toAC0Circuit.varCount = n ∧
      C.toAC0Circuit.depth ≤ d ∧
      C.toAC0Circuit.gates.length ≤ 2 * n ∧
      (∀ x : Cube n, C.toAC0Circuit.eval (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = C.eval x) ∧
      11 ≤ k ∧
      IsApproxMaj ((1 : ℚ) / 4) (fun y : Cube k => C.eval (padFalse hk y)) ∧
      IsApproxMajStrict ((1 : ℚ) / 4) (fun y : Cube k => C.eval (padFalse hk y)) ∧
      (∀ F : RS17Formula n 2, F.depth ≤ d →
        IsApproxMaj ((1 : ℚ) / 4) (fun y : Cube k => F.eval (padFalse hk y)) →
        (n : ℝ) ^ ((1 / 10 ^ 8 : ℝ) * (d : ℝ)) ≤ (F.leafSize : ℝ)) ∧
      (∀ F : RS17Formula n 2, F.depth ≤ d → (∀ x : Cube n, F.eval x = C.eval x) →
        (n : ℝ) ^ ((1 / 10 ^ 8 : ℝ) * (d : ℝ)) ≤ (F.leafSize : ℝ)) := by
  obtain ⟨k, C_k, hk11, hk_le_n, hCk_dep, hCk_num, hCk_maj, hCk_smaj, hLB⟩ :=
    rs17_proj_circuit_regime_k hn hd hd_log
  let C : MonoAC0Circuit n := embedVarsMono hk_le_n C_k
  obtain ⟨hwf, hpure, hvc, hlen, hdep_eq, heval⟩ := C.toAC0Circuit_spec
  have hC_dep : C.depth ≤ d := (embedVarsMono_depth_le hk_le_n C_k).trans hCk_dep
  have hC_num : C.numGates ≤ n := hCk_num
  have hpad : (fun y : Cube k => C.eval (padFalse hk_le_n y)) = C_k.eval := by
    funext y
    exact (embedVarsMono_eval hk_le_n C_k (padFalse hk_le_n y)).trans
      (by rw [projPrefix_padFalse])
  refine ⟨C, k, hk_le_n, hC_dep, hC_num, hwf, hpure, hvc, by rw [hdep_eq]; exact hC_dep,
    by rw [hlen]; omega, heval, hk11,
    by rw [hpad]; exact hCk_maj, by rw [hpad]; exact hCk_smaj, ?_, ?_⟩
  · intro F hF_dep hF_maj
    let F_k : RS17Formula k 2 := restrictTrailingFalse hk_le_n F
    have hFk_eval : F_k.eval = fun y : Cube k => F.eval (padFalse hk_le_n y) :=
      funext (restrictTrailingFalse_eval hk_le_n F)
    have hlb_k := hLB F_k
      (by simpa [F_k, restrictTrailingFalse_depth hk_le_n F] using hF_dep)
      (by simpa [hFk_eval] using hF_maj)
    simpa [F_k, restrictTrailingFalse_leafSize hk_le_n F] using hlb_k
  · intro F hF_dep hF_eq
    let F_k : RS17Formula k 2 := restrictTrailingFalse hk_le_n F
    have hFk_eval : F_k.eval = C_k.eval := by
      funext y
      exact (restrictTrailingFalse_eval hk_le_n F y).trans
        ((hF_eq (padFalse hk_le_n y)).trans (congrFun hpad y))
    have hlb_k := hLB F_k
      (by simpa [F_k, restrictTrailingFalse_depth hk_le_n F] using hF_dep)
      (by simpa [hFk_eval] using hCk_maj)
    simpa [F_k, restrictTrailingFalse_leafSize hk_le_n F] using hlb_k

/-- **`Theorem 1(ii)` (Rossman–Srinivasan, ICALP 2017, Sub-Logarithmic Super-Polynomial Separation):**
For any depth schedule `d : Nat → Nat` satisfying `ω(1) ≤ d(n) ≤ o(log n)`, there exists a single
fixed Boolean language `L : Word → Bool` such that:
1. At every input length `n`, `L` is decided by an explicit depth-`≤ d(n)` monotone `AC⁰` circuit
   `Cm : MonoAC0Circuit n` (`Cm.numGates ≤ n` for `n ≥ 1`) and well-formed pure `AC0Circuit`
   `Ca = Cm.toAC0Circuit` (`Ca.depth ≤ d(n)` and `Ca.gates.length ≤ 2 * n` for `n ≥ 1`);
2. For every polynomial leaf-size bound `(A_sz, p_exp)` with `1 ≤ A_sz`, every sufficiently large `n`
   refutes all depth-`≤ d(n)` `AC⁰[⊕]` formulas computing `L` on `Cube n` (`A_sz * (n + 2)^p_exp < F.leafSize`),
   and consequently no polynomial-size `AC⁰[⊕]` formula family of depth `≤ d(n)` decides `L`. -/
theorem rs17_theorem1_ii_ac0xor_formula_ssub_circuit (d : Nat → Nat)
    (h_omega : ∀ M : Nat, ∃ N₁ : Nat, ∀ n ≥ N₁, M ≤ d n)
    (h_littleo : ∀ eps : ℝ, 0 < eps → ∃ N₂ : Nat, ∀ n ≥ N₂, (d n : ℝ) ≤ eps * Real.log (n : ℝ)) :
    ∃ L : PNP.OracleCircuit.Word → Bool,
      (∀ n : Nat, ∃ Cm : MonoAC0Circuit n,
        Cm.depth ≤ d n ∧ Cm.numGates ≤ max 1 n ∧ (1 ≤ n → Cm.numGates ≤ n) ∧
        Cm.toAC0Circuit.WellFormed ∧
        PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 Cm.toAC0Circuit ∧
        Cm.toAC0Circuit.varCount = n ∧ Cm.toAC0Circuit.depth ≤ d n ∧
        Cm.toAC0Circuit.gates.length ≤ 2 * n + 1 ∧
        (1 ≤ n → Cm.toAC0Circuit.gates.length ≤ 2 * n) ∧
        (∀ x : Cube n, Cm.eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) ∧
        (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, Cm.toAC0Circuit.eval w = L w)) ∧
      (∀ (A_sz p_exp : Nat), 1 ≤ A_sz → ∃ N_A : Nat, ∀ n ≥ N_A,
        ∀ F : RS17Formula n 2, F.depth ≤ d n →
          (∀ x : Cube n, F.eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) →
          A_sz * (n + 2) ^ p_exp < F.leafSize) ∧
      ¬ ∃ (A_sz p_exp : Nat) (F : ∀ n : Nat, RS17Formula n 2), 1 ≤ A_sz ∧
        (∀ n, (F n).depth ≤ d n) ∧ (∀ n, (F n).leafSize ≤ A_sz * (n + 2) ^ p_exp) ∧
        (∀ n (x : Cube n), (F n).eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) := by
  classical
  have hreg := rs17_sublog_effective_depth_regime d
  let N₀ : Nat := Classical.choose hreg
  have hN₀ := Classical.choose_spec hreg
  let CmFn : ∀ n : Nat, MonoAC0Circuit n := fun n =>
    if h : N₀ ≤ n ∧ 4 ≤ d n then
      let hpair := hN₀ n h.1 h.2
      let _k : Nat := Classical.choose hpair
      let Ck := Classical.choose (Classical.choose_spec hpair)
      let hk_spec := Classical.choose_spec (Classical.choose_spec hpair)
      embedVarsMono hk_spec.2.1 Ck
    else
      trivialFalseMonoAC0 n
  let L : PNP.OracleCircuit.Word → Bool := fun w => (CmFn w.length).eval (wordToCube w.length w)
  have hCm_props : ∀ n : Nat,
      (CmFn n).depth ≤ d n ∧ (CmFn n).numGates ≤ max 1 n ∧ (1 ≤ n → (CmFn n).numGates ≤ n) := by
    intro n
    dsimp only [CmFn]
    split_ifs with h
    · set hpair := hN₀ n h.1 h.2
      set k := Classical.choose hpair
      set Ck := Classical.choose (Classical.choose_spec hpair)
      have hk_spec := Classical.choose_spec (Classical.choose_spec hpair)
      refine ⟨(embedVarsMono_depth_le hk_spec.2.1 Ck).trans hk_spec.2.2.1, ?_, fun _ => hk_spec.2.2.2.1⟩
      exact hk_spec.2.2.2.1.trans (le_max_right 1 n)
    · obtain ⟨hd0, hn1, _⟩ := trivialFalseMonoAC0_spec n
      refine ⟨by rw [hd0]; exact Nat.zero_le _, by rw [hn1]; exact le_max_left 1 n, fun hn => ?_⟩
      rw [hn1]; exact hn
  have hLB : ∀ (A_sz p_exp : Nat), 1 ≤ A_sz → ∃ N_A : Nat, ∀ n ≥ N_A,
      ∀ F : RS17Formula n 2, F.depth ≤ d n →
        (∀ x : Cube n, F.eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) →
        A_sz * (n + 2) ^ p_exp < F.leafSize := by
    intro A_sz p_exp hA
    obtain ⟨N₁, hN₁⟩ := h_omega (max 4 (10 ^ 9 * (p_exp + A_sz + 10)))
    let eta : ℝ := (1 / 10 ^ 18 : ℝ) / ((p_exp + A_sz + 10 : Nat) : ℝ)
    have heta_pos : 0 < eta := by
      dsimp only [eta]
      exact div_pos (div_pos one_pos (pow_pos (by norm_num) 18)) (Nat.cast_pos.mpr (Nat.succ_pos _))
    obtain ⟨N₂, hN₂⟩ := h_littleo eta heta_pos
    refine ⟨max N₀ (max N₁ N₂), fun n hn F hF_dep hF_eq => ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hm1 := hN₁ n hn1
    have hd4 : 4 ≤ d n := le_trans (le_max_left _ _) hm1
    have hd_lo : 10 ^ 9 * (p_exp + A_sz + 10) ≤ d n := le_trans (le_max_right _ _) hm1
    have hd_hi : (d n : ℝ) ≤ eta * Real.log (n : ℝ) := hN₂ n hn2
    have hpair_pos : N₀ ≤ n ∧ 4 ≤ d n := ⟨hn0, hd4⟩
    set hpair := hN₀ n hn0 hd4
    set k := Classical.choose hpair
    set Ck := Classical.choose (Classical.choose_spec hpair)
    have hk_spec := Classical.choose_spec (Classical.choose_spec hpair)
    have hk_le_n : k ≤ n := hk_spec.2.1
    have hCk_maj : IsApproxMaj ((1 : ℚ) / 4) Ck.eval := hk_spec.2.2.2.2.1
    have hLB_k := hk_spec.2.2.2.2.2.2 A_sz p_exp hA hd_lo hd_hi
    let F_k : RS17Formula k 2 := restrictTrailingFalse hk_le_n F
    have hFk_eval : F_k.eval = Ck.eval := by
      funext y
      rw [restrictTrailingFalse_eval hk_le_n F y, hF_eq (padFalse hk_le_n y)]
      dsimp only [L]
      have hpad_len : (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun (padFalse hk_le_n y)).length = n := by
        simp [PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun]
      rw [circuitFamily_eval_word_eq hpad_len, wordToCube_wordOfFun]
      dsimp only [CmFn]
      split_ifs
      exact (embedVarsMono_eval hk_le_n Ck (padFalse hk_le_n y)).trans
        (by rw [projPrefix_padFalse])
    have hlb_fk := hLB_k F_k
      (by simpa [F_k, restrictTrailingFalse_depth hk_le_n F] using hF_dep)
      (by simpa [hFk_eval] using hCk_maj)
    simpa [F_k, restrictTrailingFalse_leafSize hk_le_n F] using hlb_fk
  refine ⟨L, fun n => ?_, hLB, ?_⟩
  · obtain ⟨hwf, hpure, hvc, hlen, hdep_eq, heval⟩ := (CmFn n).toAC0Circuit_spec
    obtain ⟨hdep, hnum_max, hnum_n⟩ := hCm_props n
    refine ⟨CmFn n, hdep, hnum_max, hnum_n, hwf, hpure, hvc,
      by rw [hdep_eq]; exact hdep, by rw [hlen]; omega, fun hn1 => by rw [hlen]; have := hnum_n hn1; omega,
      fun x => ?_, fun w hw => ?_⟩
    · dsimp only [L]
      have hlen_w : (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x).length = n := by
        simp [PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun]
      rw [circuitFamily_eval_word_eq hlen_w, wordToCube_wordOfFun]
    · have hw_len : w.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
      have hre : PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun (wordToCube n w) = w :=
        wordOfFun_wordToCube hw_len
      conv_lhs => rw [← hre, heval (wordToCube n w)]
      dsimp only [L]
      exact (circuitFamily_eval_word_eq hw_len).symm
  · rintro ⟨A_sz, p_exp, F, hA, hdep, hsz, heval⟩
    obtain ⟨N_A, hN_A⟩ := hLB A_sz p_exp hA
    have hlt := hN_A N_A le_rfl (F N_A) (hdep N_A) (heval N_A)
    have hle := hsz N_A
    omega

/-! ## Section 3: Complete Rossman–Srinivasan '17 Analytical Atlas & `[RS17-E1..E6]` Ledger -/

/-- **Unified Rossman–Srinivasan '17 Analytical & Errata Atlas (`rs17_analytical_and_errata_atlas`):**
packages every core theorem across the three prerequisite modules and all six paper errata repairs:
1. `Lemma 8` (`rs17_or_and_prob_poly`), `Lemma 9` (`rs17_prob_poly_error_amp`), and `Theorem 10`
   including `[RS17-E6]` depth-2 (`d = 1`) specialization (`rs17_ac0p_formula_prob_poly`,
   `rs17_ac0p_formula_prob_poly_depth2`);
2. `Corollary 5` (`rs17_approx_maj_poly_lb`) and `Corollary 11` (`rs17_approx_maj_formula_exp_lb`,
   `rs17_approx_maj_ac0xor_formula_exp_lb`, `rs17_approx_maj_formula_depth1_impossible`, plus
   `PARITY ∉ AC⁰[MOD_p]` below `Ω(log n)` depth `rs17_parity_ac0modp_formula_depth_lb`);
3. Generalized `Lemma 12` (`rs17_general_sampler_lemma`, `rs17_general_sampler_lemma_and` for
   `[RS17-E1, E2]`), dedicated `d = 2` (`[RS17-E3]`, `rs17_d2_monotone_ac0_ub`), `Theorem 13`
   (`rs17_monotone_ac0_approx_maj_ub`, `rs17_monotone_ac0_approx_maj_pure_ac0`), and
   `Theorem 1(i)` (`rs17_theorem1_i_optimal_formula_vs_circuit_sep`). -/
theorem rs17_analytical_and_errata_atlas :
    (∀ {p m : Nat} [Fact p.Prime] {eps : ℚ}, 0 < eps → eps ≤ 1 / 2 →
      let ℓ := Nat.clog 2 (Nat.ceil (1 / eps))
      HasProbPolyError (orProbPoly p m ℓ) (orCube m) eps ∧
      HasProbPolyError (andProbPoly p m ℓ) (andCube m) eps ∧ 1 ≤ ℓ) ∧
    (∀ {n p : Nat} [Fact p.Prime] (d : Nat) (F : RS17Formula n p), F.depth ≤ d + 1 →
      (probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) : ℝ) ≤
        3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1) * ((1 / (d : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)) ^ d) ∧
    (∀ {n p : Nat} [Fact p.Prime] (F : RS17Formula n p), F.depth ≤ 2 →
      (probPolyDeg (ZMod p) F.eval ((1 : ℚ) / 8) : ℝ) ≤
        3 * ((p : ℝ) - 1) * (60 * ((p : ℝ) - 1) * (Real.logb 2 (F.leafSize : ℝ) + 1))) ∧
    (∀ {n d : Nat}, 2 ≤ d → (d : ℝ) ≤ ((1 : ℝ) / 26) * Real.logb 2 (n : ℝ) →
      ∀ (F : RS17Formula n 2), F.depth ≤ d → IsApproxMaj ((1 : ℚ) / 4) F.eval →
        Real.exp ((Real.log 2 / 10800) * (d : ℝ) * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
          (F.leafSize : ℝ)) ∧
    (∀ {p A k : Nat} [Fact p.Prime], p ≠ 2 → 1 ≤ A →
      ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ n ≥ N₀, ∀ F : RS17Formula n p,
        (∀ x : Cube n, F.eval x = parityBool n x) → F.leafSize ≤ A * (n + 2) ^ k →
        c * Real.log (n : ℝ) ≤ (F.depth : ℝ)) ∧
    (∀ {M n : Nat}, 1 ≤ M → 11 ≤ n → ∀ {ρ s γ : ℝ}, 0 < ρ → ρ ≤ 1 / (n : ℝ) ^ 3 →
      1 ≤ s → 1 / (n : ℝ) ≤ γ → γ ≤ 1 / 10 → ∀ y : Fin M → Bool,
      let t := Nat.ceil (s / ρ)
      let p_all_false : ℝ :=
        ((Finset.univ.filter (fun S : Fin t → Fin M => ∀ k : Fin t, y (S k) = false)).card : ℝ) / (M : ℝ) ^ t
      (((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) ≤ ρ * (1 - γ) * (M : ℝ) →
        Real.exp (-s) * Real.exp (s * γ / 2) ≤ p_all_false) ∧
      (ρ * (1 + γ) * (M : ℝ) ≤ ((Finset.univ.filter (fun j : Fin M => y j = true)).card : ℝ) →
        p_all_false ≤ Real.exp (-s) * Real.exp (-(s * γ)))) ∧
    (∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : MonoAC0Circuit n, C.depth ≤ d ∧
          (C.numGates : ℝ) ≤ Real.exp (c_sz * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) *
            Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          IsApproxMaj eps C.eval ∧ IsApproxMajStrict eps C.eval) :=
  ⟨fun h0 h1 => rs17_or_and_prob_poly h0 h1,
   fun d F hdep => rs17_ac0p_formula_prob_poly d F hdep,
   fun F hdep => rs17_ac0p_formula_prob_poly_depth2 F hdep,
   fun hd hd_log F hdep hf => rs17_approx_maj_ac0xor_formula_exp_lb hd hd_log F hdep hf,
   fun hne hA => rs17_parity_ac0modp_formula_depth_lb hne hA,
   fun {_ _} hM hn {_ _ _} hρ0 hρ1 hs hγ0 hγ1 y =>
     let h := rs17_general_sampler_lemma hM hn hρ0 hρ1 hs hγ0 hγ1 y
     ⟨fun hI => (h.1 hI).1, fun hI => (h.2 hI).1⟩,
   rs17_monotone_ac0_approx_maj_ub⟩

/-! ## Section 4: Live Cross-Module `AC⁰` & Criticality Bridges (Peano-Free) -/

private theorem isPureAC0_to_boppana {C : PNP.AC0ParityLowerBound.AC0Circuit}
    (hp : PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 C) :
    PNP.AC0AverageSensitivityBoppana97Atlas.IsPureAC0 C := by
  unfold PNP.AC0AverageSensitivityBoppana97Atlas.IsPureAC0
  rw [List.all_eq_true]
  intro g hg
  cases g with
  | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
  | mod3 srcs => exact absurd rfl (hp (.mod3 srcs) hg srcs)

/-- **RS17 vs. Ajtai–Ben-Or '84 Bridge (`rs17_vs_abo84_approx_maj_bridge`):**
pairs:
1. `ABO84` (`abo84_approx_majority_in_ac0`): non-monotone `AC⁰` computes `(1/2 + γ, 1/2 - γ)`-Promise
   Approximate Majority in fixed depth `≤ 7` and polynomial size `≤ A · (n + 2)^5` for every
   constant `0 < γ ≤ 1 / 2`;
2. `RS17 Theorem 13` (`rs17_monotone_ac0_approx_maj_pure_ac0`): monotone pure `AC⁰` achieves
   average-case `(eps, n)`-Approximate Majority at depth `d` and size
   `n + exp(c_sz · n^{1/(2(d-1))} · ln(1/eps) / eps)` up to `d ≤ c_d · log n / log log n`;
3. `RS17 Corollary 11` (`rs17_approx_maj_ac0xor_formula_exp_lb`): `AC⁰[⊕]` formulas require
   `exp(Ω(d · n^{1/(2(d-1))}))` leaves even for `(1 / 4, n)`-Approximate Majority. -/
theorem rs17_vs_abo84_approx_maj_bridge :
    (∀ {γ : ℚ}, 0 < γ → γ ≤ (1 : ℚ) / 2 →
      ∃ A : Nat, 1 ≤ A ∧ ∀ n : Nat, 1 ≤ n →
        ∃ C : PNP.ABO84ProbAC0CircuitCore.AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ 5 ∧
          (∀ x : Fin n → Bool, PNP.ABO84RandomizedAC0CollapseTheorem.HasMajorFraction γ x → C.eval x = true) ∧
          (∀ x : Fin n → Bool, PNP.ABO84RandomizedAC0CollapseTheorem.HasMinorFraction γ x → C.eval x = false)) ∧
    (∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : PNP.AC0ParityLowerBound.AC0Circuit,
          C.WellFormed ∧ PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 C ∧
          C.varCount = n ∧ C.depth ≤ d ∧
          (C.gates.length : ℝ) ≤ (n : ℝ) + Real.exp (c_sz *
            (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) * Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          IsApproxMaj eps (fun x : Cube n => C.eval (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) ∧
          IsApproxMajStrict eps (fun x : Cube n => C.eval (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x))) ∧
    (∀ {n d : Nat}, 2 ≤ d → (d : ℝ) ≤ ((1 : ℝ) / 26) * Real.logb 2 (n : ℝ) →
      ∀ (F : RS17Formula n 2), F.depth ≤ d → IsApproxMaj ((1 : ℚ) / 4) F.eval →
        Real.exp ((Real.log 2 / 10800) * (d : ℝ) * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
          (F.leafSize : ℝ)) :=
  ⟨fun h0 h1 => PNP.ABO84RandomizedAC0CollapseTheorem.abo84_approx_majority_in_ac0 h0 h1,
   rs17_monotone_ac0_approx_maj_pure_ac0,
   fun hd hd_log F hdep hf => rs17_approx_maj_ac0xor_formula_exp_lb hd hd_log F hdep hf⟩

/-- **RS17 vs. `HRST17` & Smolensky '93 Bridge (`rs17_vs_hrst17_and_smol93_bridge`):**
connects:
1. Exact `AC⁰[MOD_p]` formula-to-DAG compilation (`RS17Formula.toAC0pDagCircuit_eval`, `_depth`);
2. Odd-prime `PARITY ∉ AC⁰[MOD_p]` polynomial-size formula depth lower bound (`Ω(log n)` depth);
3. `HRST17` worst-case and average-case pure `AC⁰` circuit depth hierarchy
   (`AC⁰_{d-1} ⊊ AC⁰_d` via `hrst17_live_ac0circuit_worst_case_sep` and
   `hrst17_live_ac0circuit_avg_sep`). -/
theorem rs17_vs_hrst17_and_smol93_bridge :
    (∀ {n p : Nat} (F : RS17Formula n p),
      (∀ x : Cube n, F.toAC0pDagCircuit.eval x = F.eval x) ∧
      F.toAC0pDagCircuit.depth = F.depth) ∧
    (∀ {p A k : Nat} [Fact p.Prime], p ≠ 2 → 1 ≤ A →
      ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ n ≥ N₀, ∀ F : RS17Formula n p,
        (∀ x : Cube n, F.eval x = parityBool n x) → F.leafSize ≤ A * (n + 2) ^ k →
        c * Real.log (n : ℝ) ≤ (F.depth : ℝ)) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      let h := max 6 (d + 10)
      let m := 2 * h
      let S := PNP.AC0DepthHierarchyHRST17Atlas.sipserToAC0Circuit d m hd (by omega)
      S.WellFormed ∧ PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 S ∧ S.depth = d ∧
      S.gates.length ≤ 2 * S.varCount ∧
      ∀ C : PNP.AC0ParityLowerBound.AC0Circuit,
        C.WellFormed → PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 C → C.varCount = S.varCount →
        C.depth ≤ d - 1 → (2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1)) →
        ∃ x : Fin S.varCount → Bool,
          C.eval (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) ≠
            S.eval (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x)) :=
  ⟨fun F => ⟨F.toAC0pDagCircuit_eval, F.toAC0pDagCircuit_depth⟩,
   fun hne hA => rs17_parity_ac0modp_formula_depth_lb hne hA,
   PNP.AC0DepthHierarchyHRST17Atlas.hrst17_live_ac0circuit_worst_case_sep⟩

/-- **RS17 `Theorem 13` vs. Rossman (2019) Criticality & Fourier Bridge
(`rs17_vs_rossman19_criticality_fourier_bridge`):**
Every monotone `AC⁰` Approximate Majority witness `C : MonoAC0Circuit n` from `Theorem 13`
compiles into a pure `AC0Circuit` feeding directly into Rossman (2019)'s
`ac0Circuit_criticality_bound` and `rossman19_theorem14_fourier_tail_lmn`, certifying its
criticality parameter `λ_R`, average sensitivity `≤ λ_R`, and exponential Fourier LMN tail
`W^{≥ t}[C] ≤ 2 exp(-t / (e λ_R))`. -/
theorem rs17_vs_rossman19_criticality_fourier_bridge :
    ∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : MonoAC0Circuit n, C.depth ≤ d ∧
          (C.numGates : ℝ) ≤ Real.exp (c_sz * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) *
            Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          IsApproxMaj eps C.eval ∧ IsApproxMajStrict eps C.eval ∧
          let s := n + C.numGates
          let lamR : ℝ := 8 * (8 * Real.exp 1 ^ 2) ^ (d - 1) * (Real.log ((2 * s : ℕ) : ℝ) + 1) ^ (d - 1)
          PNP.Rossman19CriticalityCore.IsCritical C.eval lamR ∧
          PNP.Boppana97AverageSensitivityCore.avgSens C.eval ≤ lamR ∧
          ∀ t : ℕ, PNP.Boppana97AverageSensitivityCore.fourierTailWeightGe C.eval t ≤
            2 * Real.exp (-(t : ℝ) / (Real.exp 1 * lamR)) := by
  obtain ⟨c_d, c_sz, N₀, hc_d, hc_sz, hmain⟩ := rs17_monotone_ac0_approx_maj_ub
  refine ⟨c_d, c_sz, N₀, hc_d, hc_sz, fun n d eps hn hd hd_log heps_pos heps_hi heps_n => ?_⟩
  obtain ⟨C, hdep, hnum, hm1, hm2⟩ := hmain n d eps hn hd hd_log heps_pos heps_hi heps_n
  obtain ⟨hwf, hpure, hvc, hlen, hdep_eq, heval⟩ := C.toAC0Circuit_spec
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    norm_num at heps_n
    have hsq : (eps : ℝ) ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul heps_hi heps_hi heps_pos.le (by norm_num)
      linarith
    linarith
  have hs1 : 1 ≤ n + C.numGates := by omega
  have hcrit_raw := PNP.RegularFormulaCriticalityRossman19Atlas.ac0Circuit_criticality_bound
    (n := n) (d := d - 1) (s := n + C.numGates) hs1 C.toAC0Circuit hwf hvc
    (isPureAC0_to_boppana hpure) (by rw [hdep_eq]; exact le_trans hdep (by omega)) (by rw [hlen])
  have heval_fn : (fun x : Cube n => C.toAC0Circuit.eval (List.ofFn x)) = C.eval := by
    funext x
    exact heval x
  have hcrit : PNP.Rossman19CriticalityCore.IsCritical C.eval
      (8 * (8 * Real.exp 1 ^ 2) ^ (d - 1) *
        (Real.log ((2 * (n + C.numGates) : ℕ) : ℝ) + 1) ^ (d - 1)) := by
    simpa [heval_fn] using hcrit_raw
  exact ⟨C, hdep, hnum, hm1, hm2, hcrit,
    PNP.Rossman19CriticalityCore.avgSens_le_criticality hcrit,
    fun t => (PNP.Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn hcrit t).1⟩

/-! ## Section 5: Peano-Free Complexity-Barrier Atlas, Witnesses, & Isolated Peano Capstone -/

/-- **Peano-Free Unconditional `AC⁰[⊕]` Separation & Barrier Atlas (`rs17_unconditional_atlas`):**
unites without any Peano consistency assumption:
1. Rossman–Srinivasan '17 `Theorem 1(i)` optimal depth-`d` `AC⁰[⊕]` formula vs. monotone `AC⁰`
   circuit separation (`rs17_theorem1_i_optimal_formula_vs_circuit_sep`);
2. `Theorem 1(ii)` fixed-language sub-logarithmic separation (`rs17_theorem1_ii_ac0xor_formula_ssub_circuit`);
3. `Theorem 13` pure-`AC⁰` Approximate Majority + `Corollary 11` `AC⁰[⊕]` formula lower bound
   and Rossman '19 criticality / Fourier tail bridge;
4. Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs, Aaronson–Wigderson
   algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`), and Pich's `V⁰`/`VTC⁰`/`VNC¹`
   unconditional witnessing contrast (`PichVTC0AndVNC1Unprovability`). -/
theorem rs17_unconditional_atlas :
    (∀ {n d : Nat}, Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n → 2 ≤ d →
      (d : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
      ∃ (C : MonoAC0Circuit n) (k : Nat), k ≤ n ∧
        C.depth ≤ d ∧ C.numGates ≤ n ∧ C.toAC0Circuit.gates.length ≤ 2 * n ∧
        ∀ F : RS17Formula n 2, F.depth ≤ d → (∀ x : Cube n, F.eval x = C.eval x) →
          (n : ℝ) ^ ((1 / 10 ^ 8 : ℝ) * (d : ℝ)) ≤ (F.leafSize : ℝ)) ∧
    (∀ d : Nat → Nat, (∀ M : Nat, ∃ N₁ : Nat, ∀ n ≥ N₁, M ≤ d n) →
      (∀ eps : ℝ, 0 < eps → ∃ N₂ : Nat, ∀ n ≥ N₂, (d n : ℝ) ≤ eps * Real.log (n : ℝ)) →
      ∃ L : PNP.OracleCircuit.Word → Bool,
        (∀ n : Nat, ∃ Cm : MonoAC0Circuit n,
          Cm.depth ≤ d n ∧ (1 ≤ n → Cm.numGates ≤ n) ∧
          Cm.toAC0Circuit.WellFormed ∧
          PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 Cm.toAC0Circuit ∧
          Cm.toAC0Circuit.depth ≤ d n ∧ (1 ≤ n → Cm.toAC0Circuit.gates.length ≤ 2 * n) ∧
          (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, Cm.toAC0Circuit.eval w = L w)) ∧
        ¬ ∃ (A_sz p_exp : Nat) (F : ∀ n : Nat, RS17Formula n 2), 1 ≤ A_sz ∧
          (∀ n, (F n).depth ≤ d n) ∧ (∀ n, (F n).leafSize ≤ A_sz * (n + 2) ^ p_exp) ∧
          (∀ n (x : Cube n), (F n).eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x))) ∧
    ((∀ {n d : Nat}, 2 ≤ d → (d : ℝ) ≤ ((1 : ℝ) / 26) * Real.logb 2 (n : ℝ) →
      ∀ (F : RS17Formula n 2), F.depth ≤ d → IsApproxMaj ((1 : ℚ) / 4) F.eval →
        Real.exp ((Real.log 2 / 10800) * (d : ℝ) * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
          (F.leafSize : ℝ)) ∧
      (∀ {p A k : Nat} [Fact p.Prime], p ≠ 2 → 1 ≤ A →
        ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧ ∀ n ≥ N₀, ∀ F : RS17Formula n p,
          (∀ x : Cube n, F.eval x = parityBool n x) → F.leafSize ≤ A * (n + 2) ^ k →
          c * Real.log (n : ℝ) ≤ (F.depth : ℝ))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) := by
  refine ⟨fun hn hd hd_log => ?_, fun d hω ho => ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, k, _, hCdep, hCnum, _, _, _, _, hlen, _, _, _, _, _, hF⟩ :=
      rs17_theorem1_i_optimal_formula_vs_circuit_sep hn hd hd_log
    exact ⟨C, k, ‹_›, hCdep, hCnum, hlen, hF⟩
  · obtain ⟨L, hUB, _, hnot⟩ := rs17_theorem1_ii_ac0xor_formula_ssub_circuit d hω ho
    refine ⟨L, fun n => ?_, hnot⟩
    obtain ⟨Cm, hdep, _, hnum, hwf, hpure, _, hdepC, _, hlen, _, hevW⟩ := hUB n
    exact ⟨Cm, hdep, hnum, hwf, hpure, hdepC, hlen, hevW⟩
  · exact ⟨fun hd hd_log F hdep hf => rs17_approx_maj_ac0xor_formula_exp_lb hd hd_log F hdep hf,
      fun hne hA => rs17_parity_ac0modp_formula_depth_lb hne hA⟩
  · have hbar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
    exact ⟨hbar.2.1.1, hbar.2.2.2.2.2⟩
  · exact PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2

/-- Exact 3-bit monotone depth-2 `MAJ_3` witness circuit (`(x₀ ∧ x₁) ∨ (x₀ ∧ x₂) ∨ (x₁ ∧ x₂)`). -/
def maj3MonoCircuit : MonoAC0Circuit 3 where
  numGates := 4
  gates := fun ⟨v, hv⟩ =>
    match v with
    | 0 => .bigAnd [⟨0, by change 0 < 3 + 0; decide⟩, ⟨1, by change 1 < 3 + 0; decide⟩]
    | 1 => .bigAnd [⟨0, by change 0 < 3 + 1; decide⟩, ⟨2, by change 2 < 3 + 1; decide⟩]
    | 2 => .bigAnd [⟨1, by change 1 < 3 + 2; decide⟩, ⟨2, by change 2 < 3 + 2; decide⟩]
    | 3 => .bigOr [⟨3, by change 3 < 3 + 3; decide⟩, ⟨4, by change 4 < 3 + 3; decide⟩,
        ⟨5, by change 5 < 3 + 3; decide⟩]
    | _ + 4 => absurd hv (by omega)
  output := ⟨6, by decide⟩

/-- `maj3MonoCircuit` computes exact 3-bit Majority (`majBool 3 x`) for every `x : Cube 3`. -/
theorem maj3MonoCircuit_eval (x : Cube 3) :
    maj3MonoCircuit.eval x = majBool 3 x := by
  have hg3 : maj3MonoCircuit.gates ⟨3, by decide⟩ =
      .bigOr [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := rfl
  have hg0 : maj3MonoCircuit.gates ⟨0, by decide⟩ =
      .bigAnd [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hg1 : maj3MonoCircuit.gates ⟨1, by decide⟩ =
      .bigAnd [⟨0, by decide⟩, ⟨2, by decide⟩] := rfl
  have hg2 : maj3MonoCircuit.gates ⟨2, by decide⟩ =
      .bigAnd [⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  unfold MonoAC0Circuit.eval MonoAC0Circuit.evalWire
  rw [evalMonoWire_at_gate _ x ⟨3, by decide⟩ _ rfl, hg3]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalMonoWire_at_gate _ x ⟨0, by decide⟩ _ rfl, hg0,
    evalMonoWire_at_gate _ x ⟨1, by decide⟩ _ rfl, hg1,
    evalMonoWire_at_gate _ x ⟨2, by decide⟩ _ rfl, hg2]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have hx0 : evalMonoWire 3 maj3MonoCircuit.numGates maj3MonoCircuit.gates x ⟨0, by decide⟩ = x ⟨0, by decide⟩ := by
    unfold evalMonoWire; rfl
  have hx1 : evalMonoWire 3 maj3MonoCircuit.numGates maj3MonoCircuit.gates x ⟨1, by decide⟩ = x ⟨1, by decide⟩ := by
    unfold evalMonoWire; rfl
  have hx2 : evalMonoWire 3 maj3MonoCircuit.numGates maj3MonoCircuit.gates x ⟨2, by decide⟩ = x ⟨2, by decide⟩ := by
    unfold evalMonoWire; rfl
  rw [hx0, hx1, hx2]
  have hw : hammingWeight x =
      (if x ⟨0, by decide⟩ then 1 else 0) +
      (if x ⟨1, by decide⟩ then 1 else 0) +
      (if x ⟨2, by decide⟩ then 1 else 0) := by
    unfold hammingWeight
    have hu : (Finset.univ : Finset (Fin 3)) = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hm0 : (⟨0, by decide⟩ : Fin 3) ∉ ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 3)) := by decide
    have hm1 : (⟨1, by decide⟩ : Fin 3) ∉ ({⟨2, by decide⟩} : Finset (Fin 3)) := by decide
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, hu,
      Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_singleton]
    ring_nf
  unfold majBool
  rw [hw]
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl

/-- Exact depth-1 `RS17Formula 3 2` witness computing `PARITY_3`. -/
def parity3Formula : RS17Formula 3 2 :=
  .modP [.var 0, .var 1, .var 2]

/-- Concrete `decide` witnesses certifying `maj3MonoCircuit` gate counts, `parity3Formula`
(`depth = 1`, `leafSize = 3`, exact `PARITY_3` evaluation), and `restrictTrailingFalse`. -/
theorem rs17_concrete_witnesses_decide :
    maj3MonoCircuit.numGates = 4 ∧
    maj3MonoCircuit.toAC0Circuit.gates.length = 7 ∧
    parity3Formula.depth = 1 ∧
    parity3Formula.leafSize = 3 ∧
    parity3Formula.eval (fun _ => true) = true ∧
    parity3Formula.eval (fun i : Fin 3 => decide (i.val < 2)) = false ∧
    (restrictTrailingFalse (by decide : 2 ≤ 3) parity3Formula).eval (fun _ => true) = false := by
  decide

/-- **Isolated Peano-Consistency Grand-Barrier Capstone (`rs17_peano_grand_barrier_capstone`):**
the *sole* theorem across all four Rossman–Srinivasan '17 modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`AC⁰[⊕]` formula vs. monotone `AC⁰` circuit separations (`Theorem 1(i)`, `Theorem 1(ii)`,
`Theorem 13`, and `Corollary 11`) with the four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem rs17_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n d : Nat}, Nat.ceil (Real.exp ((2 : ℝ) ^ 42)) ≤ n → 2 ≤ d →
      (d : ℝ) ≤ (1 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
      ∃ (C : MonoAC0Circuit n) (k : Nat), k ≤ n ∧
        C.depth ≤ d ∧ C.numGates ≤ n ∧ C.toAC0Circuit.gates.length ≤ 2 * n ∧
        ∀ F : RS17Formula n 2, F.depth ≤ d → (∀ x : Cube n, F.eval x = C.eval x) →
          (n : ℝ) ^ ((1 / 10 ^ 8 : ℝ) * (d : ℝ)) ≤ (F.leafSize : ℝ)) ∧
    (∀ d : Nat → Nat, (∀ M : Nat, ∃ N₁ : Nat, ∀ n ≥ N₁, M ≤ d n) →
      (∀ eps : ℝ, 0 < eps → ∃ N₂ : Nat, ∀ n ≥ N₂, (d n : ℝ) ≤ eps * Real.log (n : ℝ)) →
      ∃ L : PNP.OracleCircuit.Word → Bool,
        (∀ n : Nat, ∃ Cm : MonoAC0Circuit n,
          Cm.depth ≤ d n ∧ (1 ≤ n → Cm.numGates ≤ n) ∧
          Cm.toAC0Circuit.WellFormed ∧
          PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 Cm.toAC0Circuit ∧
          Cm.toAC0Circuit.depth ≤ d n ∧ (1 ≤ n → Cm.toAC0Circuit.gates.length ≤ 2 * n) ∧
          (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, Cm.toAC0Circuit.eval w = L w)) ∧
        ¬ ∃ (A_sz p_exp : Nat) (F : ∀ n : Nat, RS17Formula n 2), 1 ≤ A_sz ∧
          (∀ n, (F n).depth ≤ d n) ∧ (∀ n, (F n).leafSize ≤ A_sz * (n + 2) ^ p_exp) ∧
          (∀ n (x : Cube n), (F n).eval x = L (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x))) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := rs17_unconditional_atlas
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

end PNP.AC0XorFormulaVsCircuitRS17Atlas
