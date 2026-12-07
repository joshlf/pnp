/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakCuttingPlanesLowerBound

/-!
# Hrubeš–Pudlák (2017) Non-Split Monotone Real `X₀, X₁`-Unsatisfiability Certificates

This module formalizes the core framework of generalized unsatisfiability certificates for
arbitrary (non-split) CNFs from Hrubeš and Pudlák (*Proc. 58th IEEE FOCS*, pp. 121–131, 2017,
`ECCC TR17-042`), together with fan-in-2 monotone real circuit normalization (*Information
Processing Letters* 131:15–19, 2018, `ECCC TR17-048`).

## Scope & Prior-Art Attribution

- `cslib-frontier` (`CslibFrontier/Logics/Propositional/CuttingPlanes/{Interpolation,Pigeonhole,
  Separation}.lean`) formalizes Pudlák's 1997 split Clique–Coloring lower bound and the unary
  `PHP` polynomial-size Cutting Planes upper bound.
- `PNP.PudlakRealMonotoneCore` and `PNP.PudlakCuttingPlanesLowerBound` formalize Pudlák's
  split-CNF monotone real feasible interpolation (`SplitCNF`) and `2^Ω(n^(1/8))` `Clique–Coloring`
  lower bound.
- This module extends feasible interpolation to **non-split** CNFs `cnf : CNF (n₀ + n₁)`, where
  each clause `C_i = C_i⁰(X₀) ∨ C_i¹(X₁)` may contain literals from **both** variable blocks
  `X₀` and `X₁`.

## Main Components

1. **Variable-Partitioned CNFs & `X₀, X₁`-Unsatisfiability Certificates (`UnsatCertificate`,
   `GammaCertificate`):**
   - `splitClauseOnPartition`: splits every clause `c ∈ cnf` into its `X₀`-part `c⁰` and `X₁`-part
     `c¹`, preserving semantic evaluation (`clause_eval_joinAssign`).
   - `IsRealUnsatCertificate`: a `MonotoneRealCircuit cnf.length` strictly separating rejecting
     vectors `A ∈ {0, 1}^m` (where `{c_i⁰ : i ∈ A}` is satisfiable on `X₀`, `eval ≤ 0`) from
     accepting vectors `A ∈ {0, 1}^m` (where `{c_i¹ : i ∉ A}` is satisfiable on `X₁`, `eval ≥ 1`),
     equivalently characterized via assignment vectors `(C_i⁰(α₀))` and `(¬C_i¹(α₁))`.
   - `IsRealGammaCertificate`: promise-restricted `(Γ₀, Γ₁)`-unsatisfiability certificate over
     `Γ₀ ⊆ Assignment n₀`, `Γ₁ ⊆ Assignment n₁`, together with **HP17 Lemma 9**
     (`unsatCertificate_projection_to_gammaCertificate`): if every clause in `cnf \ cnf₀` is
     satisfied on `Γ₀ × Γ₁`, then restricting the certificate to `cnf₀` (setting dropped clause
     inputs to `0`) yields a `(Γ₀, Γ₁)`-certificate for `cnf₀` with no increase in circuit size.

2. **Bridge-Variable Split Reduction & Extraction from Cutting Planes:**
   - Given `cnf : CNF (n₀ + n₁)` of length `m`, introduces fresh bridge variables `z₀, ..., z_{m-1}`
     and constructs `bridgeSplitCNF cnf : SplitCNF n₀ n₁ m` with clauses
     `c_i⁰(X₀) ∨ z_i` in `clausesA` (monotone positive in `z`, at most `1` `z`-literal per clause)
     and `c_i¹(X₁) ∨ ¬z_i` in `clausesB`.
   - `cp_nonSplit_to_bridge_split`: lifts any `CPProof cnf` of size `S` constructively to a
     `CPProof (bridgeSplitCNF cnf).toCNF` of size `≤ S + 16 * (n₀ + n₁ + m + 1) * m + 4` by adding
     `c_i⁰ ∨ z_i` and `c_i¹ ∨ ¬z_i` (via one `CPLineq.add` step per clause!) and simulating every
     original step in `cnf`.
   - `cp_extracts_monotone_real_unsat_certificate`: composes `cp_nonSplit_to_bridge_split` with
     `cp_extracts_monotone_real_interpolant` to extract an explicit `MonotoneRealCircuit cnf.length`
     serving as an `X₀, X₁`-unsatisfiability certificate for `cnf` of size
     `≤ π.size + 16 * (n₀ + n₁ + cnf.length + 1) * cnf.length + 5`.

3. **Fan-In-2 Monotone Real Circuit Normalization (`TR17-048` / `IPL 2018` context):**
   - `MonotoneRealCircuit.IsFanInTwo`: every gate in `PudlakRealMonotoneCore.MonotoneRealCircuit`
     already has arity `1` or `2` (`MRCGate.unary` / `MRCGate.binary`), and unary gates can be
     eliminated into binary gates with `const 0` dummy inputs (`normalizeToBinaryMRCGates`),
     providing a uniform binary-gate interface.

## References

- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*, in
  Proc. 58th IEEE FOCS, pp. 121–131, 2017 (`ECCC TR17-042`).
- Pavel Hrubeš and Pavel Pudlák, *A note on monotone real circuits*, Information Processing
  Letters 131:15–19, 2018 (`ECCC TR17-048`).
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  Journal of Symbolic Logic 62(3), 981–998, 1997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneUnsatCertificateCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PudlakRealMonotoneCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Clause Partitioning, Joins, & `X₀, X₁`-Unsatisfiability Certificates -/

/-- Join a left assignment `α₀ : Assignment n₀` on `X₀` and a right assignment
`α₁ : Assignment n₁` on `X₁` into `Assignment (n₀ + n₁)`. -/
def joinAssign {n₀ n₁ : Nat} (α₀ : Assignment n₀) (α₁ : Assignment n₁) :
    Assignment (n₀ + n₁) :=
  fun v => if h : v.val < n₀ then α₀ ⟨v.val, h⟩ else α₁ ⟨v.val - n₀, by omega⟩

/-- Left embedding of `X₀`-variables into `Fin (n₀ + n₁)`. -/
def leftVar {n₀ n₁ : Nat} (i : Fin n₀) : Fin (n₀ + n₁) :=
  ⟨i.val, by omega⟩

/-- Right embedding of `X₁`-variables into `Fin (n₀ + n₁)`. -/
def rightVar {n₀ n₁ : Nat} (j : Fin n₁) : Fin (n₀ + n₁) :=
  ⟨n₀ + j.val, by omega⟩

/-- Evaluating `joinAssign α₀ α₁` at `leftVar i` yields `α₀ i`. -/
@[simp] theorem joinAssign_left {n₀ n₁ : Nat} (α₀ : Assignment n₀) (α₁ : Assignment n₁)
    (i : Fin n₀) : joinAssign α₀ α₁ (leftVar i) = α₀ i := by
  dsimp only [joinAssign, leftVar]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- Evaluating `joinAssign α₀ α₁` at `rightVar j` yields `α₁ j`. -/
@[simp] theorem joinAssign_right {n₀ n₁ : Nat} (α₀ : Assignment n₀) (α₁ : Assignment n₁)
    (j : Fin n₁) : joinAssign α₀ α₁ (rightVar j) = α₁ j := by
  dsimp only [joinAssign, rightVar]
  have hnot : ¬ (n₀ + j.val < n₀) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Extract the `X₀`-part `c⁰` of a clause `c : Clause (n₀ + n₁)` as a `Clause n₀`. -/
def clausePart0 {n₀ n₁ : Nat} : Clause (n₀ + n₁) → Clause n₀
  | [] => []
  | l :: ls =>
      if h : l.var.val < n₀ then
        ⟨⟨l.var.val, h⟩, l.sign⟩ :: clausePart0 ls
      else
        clausePart0 ls

/-- Extract the `X₁`-part `c¹` of a clause `c : Clause (n₀ + n₁)` as a `Clause n₁`. -/
def clausePart1 {n₀ n₁ : Nat} : Clause (n₀ + n₁) → Clause n₁
  | [] => []
  | l :: ls =>
      if h : l.var.val < n₀ then
        clausePart1 ls
      else
        ⟨⟨l.var.val - n₀, by omega⟩, l.sign⟩ :: clausePart1 ls

/-- Every clause `c` evaluates under `joinAssign α₀ α₁` to `(clausePart0 c).eval α₀ || (clausePart1 c).eval α₁`. -/
theorem clause_eval_joinAssign {n₀ n₁ : Nat} (c : Clause (n₀ + n₁))
    (α₀ : Assignment n₀) (α₁ : Assignment n₁) :
    c.eval (joinAssign α₀ α₁) = ((clausePart0 c).eval α₀ || (clausePart1 c).eval α₁) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval_cons, ih]
      dsimp only [clausePart0, clausePart1]
      by_cases h : l.var.val < n₀
      · simp only [h, ↓reduceDIte, Clause.eval_cons]
        have hlit : l.eval (joinAssign α₀ α₁) =
            (⟨⟨l.var.val, h⟩, l.sign⟩ : Lit n₀).eval α₀ := by
          dsimp only [Lit.eval, joinAssign]
          simp only [h, ↓reduceDIte]
        rw [hlit, Bool.or_assoc]
      · simp only [h, ↓reduceDIte, Clause.eval_cons]
        have hlit : l.eval (joinAssign α₀ α₁) =
            (⟨⟨l.var.val - n₀, by omega⟩, l.sign⟩ : Lit n₁).eval α₁ := by
          dsimp only [Lit.eval, joinAssign]
          simp only [h, ↓reduceDIte]
        rw [hlit]
        cases (⟨⟨l.var.val - n₀, by omega⟩, l.sign⟩ : Lit n₁).eval α₁ <;>
          cases (clausePart0 ls).eval α₀ <;>
          cases (clausePart1 ls).eval α₁ <;> rfl

/-- Extract the list of clauses `{ c_i⁰ : i ∈ A }` for a subset selector `A : Assignment cnf.length`. -/
def selectPart0 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (A : Assignment cnf.length) : CNF n₀ :=
  ((List.finRange cnf.length).filter (fun i => A i)).map
    (fun i => clausePart0 (cnf[i.val]'i.isLt))

/-- Extract the list of clauses `{ c_i¹ : i ∉ A }` for a subset selector `A : Assignment cnf.length`. -/
def selectPart1 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (A : Assignment cnf.length) : CNF n₁ :=
  ((List.finRange cnf.length).filter (fun i => !A i)).map
    (fun i => clausePart1 (cnf[i.val]'i.isLt))

private theorem mem_selectPart0_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (A : Assignment cnf.length) (d : Clause n₀) :
    d ∈ selectPart0 cnf A ↔
      ∃ (i : Fin cnf.length), A i = true ∧ clausePart0 (cnf[i.val]'i.isLt) = d := by
  dsimp only [selectPart0]
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (List.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hAi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hAi⟩, rfl⟩

private theorem mem_selectPart1_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (A : Assignment cnf.length) (d : Clause n₁) :
    d ∈ selectPart1 cnf A ↔
      ∃ (i : Fin cnf.length), A i = false ∧ clausePart1 (cnf[i.val]'i.isLt) = d := by
  dsimp only [selectPart1]
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hnot := (List.mem_filter.mp hi).2
    exact ⟨i, by cases h : A i <;> simp_all, rfl⟩
  · rintro ⟨i, hAi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hAi]⟩, rfl⟩

/-- A subset-indexed CNF `(selectPart0 cnf A)` is satisfied by `α₀` iff every selected clause
`i` with `A i = true` has `(clausePart0 cnf[i]).eval α₀ = true`. -/
theorem selectPart0_eval_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (A : Assignment cnf.length) (α₀ : Assignment n₀) :
    (selectPart0 cnf A).eval α₀ = true ↔
      ∀ i : Fin cnf.length, A i = true → (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i hAi
    exact h _ ((mem_selectPart0_iff cnf A _).mpr ⟨i, hAi, rfl⟩)
  · intro h d hd
    obtain ⟨i, hAi, rfl⟩ := (mem_selectPart0_iff cnf A d).mp hd
    exact h i hAi

/-- A subset-indexed CNF `(selectPart1 cnf A)` is satisfied by `α₁` iff every deselected clause
`i` with `A i = false` has `(clausePart1 cnf[i]).eval α₁ = true`. -/
theorem selectPart1_eval_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (A : Assignment cnf.length) (α₁ : Assignment n₁) :
    (selectPart1 cnf A).eval α₁ = true ↔
      ∀ i : Fin cnf.length, A i = false → (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i hAi
    exact h _ ((mem_selectPart1_iff cnf A _).mpr ⟨i, hAi, rfl⟩)
  · intro h d hd
    obtain ⟨i, hAi, rfl⟩ := (mem_selectPart1_iff cnf A d).mp hd
    exact h i hAi

/-- **Hrubeš–Pudlák (2017) `Γ₀, Γ₁`-Unsatisfiability Certificate (Real Threshold Variant):**
A well-formed `MonotoneRealCircuit cnf.length` `C` is a monotone real `(Γ₀, Γ₁)`-unsatisfiability
certificate for `cnf : CNF (n₀ + n₁)` if for every `A : Assignment cnf.length`:
- whenever `{ c_i⁰ : i ∈ A }` is `Γ₀`-satisfiable, `C.eval A ≤ 0`;
- whenever `{ c_i¹ : i ∉ A }` is `Γ₁`-satisfiable, `1 ≤ C.eval A`. -/
def IsRealGammaCertificate {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (Γ₀ : Assignment n₀ → Prop) (Γ₁ : Assignment n₁ → Prop)
    (C : MonotoneRealCircuit cnf.length) : Prop :=
  C.WellFormed ∧
  SeparatesMRC C
    (fun A => ∃ α₁ : Assignment n₁, Γ₁ α₁ ∧ (selectPart1 cnf A).eval α₁ = true)
    (fun A => ∃ α₀ : Assignment n₀, Γ₀ α₀ ∧ (selectPart0 cnf A).eval α₀ = true)

/-- **Hrubeš–Pudlák (2017) Unconditional `X₀, X₁`-Unsatisfiability Certificate:**
Specialization of `IsRealGammaCertificate` to all assignments `Γ₀ = True`, `Γ₁ = True`. -/
def IsRealUnsatCertificate {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (C : MonotoneRealCircuit cnf.length) : Prop :=
  IsRealGammaCertificate cnf (fun _ => True) (fun _ => True) C

/-- Canonical characteristic vector `vec0 cnf α₀` recording which `c_i⁰` are satisfied by `α₀`. -/
def certVec0 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₀ : Assignment n₀) :
    Assignment cnf.length :=
  fun i => (clausePart0 (cnf[i.val]'i.isLt)).eval α₀

/-- Canonical characteristic vector `vec1 cnf α₁` recording which `c_i¹` are falsified by `α₁`. -/
def certVec1 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₁ : Assignment n₁) :
    Assignment cnf.length :=
  fun i => !((clausePart1 (cnf[i.val]'i.isLt)).eval α₁)

/-- Evaluating `{ c_i⁰ : i ∈ certVec0 cnf α₀ }` on `α₀` is always `true`. -/
theorem selectPart0_certVec0_eval {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₀ : Assignment n₀) :
    (selectPart0 cnf (certVec0 cnf α₀)).eval α₀ = true := by
  rw [selectPart0_eval_iff]
  intro i hAi
  exact hAi

/-- Evaluating `{ c_i¹ : i ∉ certVec1 cnf α₁ }` on `α₁` is always `true`. -/
theorem selectPart1_certVec1_eval {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₁ : Assignment n₁) :
    (selectPart1 cnf (certVec1 cnf α₁)).eval α₁ = true := by
  rw [selectPart1_eval_iff]
  intro i hAi
  dsimp only [certVec1] at hAi
  cases hev : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ with
  | true => rfl
  | false => rw [hev] at hAi; cases hAi

/-- **Equivalent `(certVec0, certVec1)` Characterization (HP17 Eq. (5)):**
A monotone real circuit `C` is a `(Γ₀, Γ₁)`-certificate iff `C.eval (certVec0 cnf α₀) ≤ 0`
for all `α₀ ∈ Γ₀` and `1 ≤ C.eval (certVec1 cnf α₁)` for all `α₁ ∈ Γ₁`. -/
theorem isRealGammaCertificate_iff_vecs {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (Γ₀ : Assignment n₀ → Prop) (Γ₁ : Assignment n₁ → Prop)
    (C : MonotoneRealCircuit cnf.length) :
    IsRealGammaCertificate cnf Γ₀ Γ₁ C ↔
      C.WellFormed ∧
      (∀ α₁, Γ₁ α₁ → (1 : ℚ) ≤ C.eval (certVec1 cnf α₁)) ∧
      (∀ α₀, Γ₀ α₀ → C.eval (certVec0 cnf α₀) ≤ 0) := by
  constructor
  · rintro ⟨hwf, h1, h0⟩
    refine ⟨hwf, fun α₁ hΓ₁ => h1 _ ⟨α₁, hΓ₁, selectPart1_certVec1_eval cnf α₁⟩,
      fun α₀ hΓ₀ => h0 _ ⟨α₀, hΓ₀, selectPart0_certVec0_eval cnf α₀⟩⟩
  · rintro ⟨hwf, h1, h0⟩
    refine ⟨hwf, fun A ⟨α₁, hΓ₁, hev⟩ => ?_, fun A ⟨α₀, hΓ₀, hev⟩ => ?_⟩
    · have hle : ∀ i : Fin cnf.length, certVec1 cnf α₁ i = true → A i = true := by
        intro i hi
        dsimp only [certVec1] at hi
        by_contra hnot
        have hAf : A i = false := Bool.eq_false_iff.mpr hnot
        have hsat := (selectPart1_eval_iff cnf A α₁).mp hev i hAf
        rw [hsat] at hi
        cases hi
      exact le_trans (h1 α₁ hΓ₁) (C.eval_monotone hle)
    · have hle : ∀ i : Fin cnf.length, A i = true → certVec0 cnf α₀ i = true := by
        intro i hi
        exact (selectPart0_eval_iff cnf A α₀).mp hev i hi
      exact le_trans (C.eval_monotone hle) (h0 α₀ hΓ₀)

/-- Existence of any `MonotoneRealCircuit` `(Γ₀, Γ₁)`-certificate implies `(Γ₀ × Γ₁)`-unsatisfiability
of `cnf`. -/
theorem unsat_on_gamma_of_realGammaCertificate {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    {Γ₀ : Assignment n₀ → Prop} {Γ₁ : Assignment n₁ → Prop}
    {C : MonotoneRealCircuit cnf.length} (hcert : IsRealGammaCertificate cnf Γ₀ Γ₁ C) :
    ∀ α₀ α₁, Γ₀ α₀ → Γ₁ α₁ → cnf.eval (joinAssign α₀ α₁) = false := by
  obtain ⟨_, h1, h0⟩ := (isRealGammaCertificate_iff_vecs cnf Γ₀ Γ₁ C).mp hcert
  intro α₀ α₁ hΓ₀ hΓ₁
  cases hev : cnf.eval (joinAssign α₀ α₁) with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff cnf _).mp hev
      have hsub : ∀ i : Fin cnf.length, certVec1 cnf α₁ i = true → certVec0 cnf α₀ i = true := by
        intro i hi
        dsimp only [certVec1, certVec0] at hi ⊢
        have hc := hall (cnf[i.val]'i.isLt) (List.getElem_mem i.isLt)
        rw [clause_eval_joinAssign] at hc
        cases h1ev : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ with
        | true => rw [h1ev] at hi; cases hi
        | false =>
            rw [h1ev, Bool.or_false] at hc
            exact hc
      have hmono := C.eval_monotone hsub
      have hge1 := h1 α₁ hΓ₁
      have hle0 := h0 α₀ hΓ₀
      linarith

/-- **Monotone Real Circuit Variable Restriction (Projection):**
Given a wire map `f : Fin m₂ → MRCWire m₁` (substituting constants `0`/`1` or variables from
`Fin m₁` for each input of `C : MonotoneRealCircuit m₂`), remap `C` to a `MonotoneRealCircuit m₁`
of identical gate count. -/
def restrictMRCWire {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁) : MRCWire m₂ → MRCWire m₁
  | .const c => .const c
  | .var v => f v
  | .gate idx => .gate idx

/-- Remap an `MRCGate m₂` along wire substitution `f : Fin m₂ → MRCWire m₁`. -/
def restrictMRCGate {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁) : MRCGate m₂ → MRCGate m₁
  | .unary g hg w => .unary g hg (restrictMRCWire f w)
  | .binary g hg wL wR => .binary g hg (restrictMRCWire f wL) (restrictMRCWire f wR)

/-- Restrict a `MonotoneRealCircuit m₂` along `f : Fin m₂ → MRCWire m₁`. -/
def restrictMRC {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁) (C : MonotoneRealCircuit m₂) :
    MonotoneRealCircuit m₁ :=
  { gates := C.gates.map (restrictMRCGate f)
    output := restrictMRCWire f C.output }

/-- `restrictMRC` preserves circuit size exactly. -/
theorem restrictMRC_size {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁) (C : MonotoneRealCircuit m₂) :
    (restrictMRC f C).size = C.size :=
  List.length_map _

private theorem restrictMRCWire_valid {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) {bound : Nat} {w : MRCWire m₂}
    (hw : w.valid bound = true) : (restrictMRCWire f w).valid bound = true := by
  cases w with
  | const _ => rfl
  | var v => exact MRCWire.valid_mono (Nat.zero_le _) (hf v)
  | gate idx => exact hw

private theorem restrictMRCGate_valid {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) {bound : Nat} {g : MRCGate m₂}
    (hg : g.valid bound = true) : (restrictMRCGate f g).valid bound = true := by
  cases g with
  | unary _ _ w => exact restrictMRCWire_valid f hf hg
  | binary _ _ wL wR =>
      simp only [restrictMRCGate, MRCGate.valid, Bool.and_eq_true] at hg ⊢
      exact ⟨restrictMRCWire_valid f hf hg.1, restrictMRCWire_valid f hf hg.2⟩

/-- `restrictMRC` preserves `WellFormed` whenever `f` maps variables to constants or inputs (`valid 0`). -/
theorem restrictMRC_wellFormed {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) {C : MonotoneRealCircuit m₂}
    (hwf : C.WellFormed) : (restrictMRC f C).WellFormed := by
  refine ⟨?_, fun i hi => ?_⟩
  · dsimp only [restrictMRC]
    rw [List.length_map]
    exact restrictMRCWire_valid f hf hwf.1
  · dsimp only [restrictMRC] at hi ⊢
    rw [List.length_map] at hi
    rw [List.getElem_map]
    exact restrictMRCGate_valid f hf (hwf.2 i hi)

private theorem restrictMRCWire_eval {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) (x : Assignment m₁) (assign : Assignment m₂)
    (hassign : ∀ v, (f v).eval x [] = boolToRat (assign v))
    (vals₁ vals₂ : List ℚ) (hlen : vals₁.length = vals₂.length)
    (hvals : ∀ i < vals₁.length, vals₁.getD i 0 = vals₂.getD i 0)
    (w : MRCWire m₂) :
    (restrictMRCWire f w).eval x vals₁ = w.eval assign vals₂ := by
  cases w with
  | const _ => rfl
  | var v =>
      dsimp only [restrictMRCWire, MRCWire.eval]
      have hv0 := hf v
      have hav := hassign v
      cases hfv : f v with
      | const c => rw [hfv] at hav; exact hav
      | var u => rw [hfv] at hav; exact hav
      | gate idx => rw [hfv] at hv0; simp [MRCWire.valid] at hv0
  | gate idx =>
      dsimp only [restrictMRCWire, MRCWire.eval]
      by_cases hlt : idx < vals₁.length
      · exact hvals idx hlt
      · have h1 : vals₁.length ≤ idx := Nat.le_of_not_lt hlt
        have h2 : vals₂.length ≤ idx := hlen ▸ h1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2,
          Option.getD_none]

private theorem evalMRCGates_restrict {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) (x : Assignment m₁) (assign : Assignment m₂)
    (hassign : ∀ v, (f v).eval x [] = boolToRat (assign v)) :
    ∀ (gs : List (MRCGate m₂)) (acc₁ acc₂ : List ℚ),
      acc₁.length = acc₂.length →
      (∀ i < acc₁.length, acc₁.getD i 0 = acc₂.getD i 0) →
      (∀ i < (evalMRCGates x (gs.map (restrictMRCGate f)) acc₁).length,
        (evalMRCGates x (gs.map (restrictMRCGate f)) acc₁).getD i 0 =
        (evalMRCGates assign gs acc₂).getD i 0) ∧
      (evalMRCGates x (gs.map (restrictMRCGate f)) acc₁).length =
        (evalMRCGates assign gs acc₂).length := by
  intro gs
  induction gs with
  | nil =>
      intro acc₁ acc₂ hlen hacc
      exact ⟨hacc, hlen⟩
  | cons g gs ih =>
      intro acc₁ acc₂ hlen hacc
      have hgeval : (restrictMRCGate f g).eval x acc₁ = g.eval assign acc₂ := by
        cases g with
        | unary fn _ w =>
            dsimp only [restrictMRCGate, MRCGate.eval]
            rw [restrictMRCWire_eval f hf x assign hassign acc₁ acc₂ hlen hacc w]
        | binary fn _ wL wR =>
            dsimp only [restrictMRCGate, MRCGate.eval]
            rw [restrictMRCWire_eval f hf x assign hassign acc₁ acc₂ hlen hacc wL,
              restrictMRCWire_eval f hf x assign hassign acc₁ acc₂ hlen hacc wR]
      simp only [List.map_cons, evalMRCGates, hgeval]
      refine ih (acc₁ ++ [g.eval assign acc₂]) (acc₂ ++ [g.eval assign acc₂])
        (by simp [hlen]) fun i hi => ?_
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < acc₁.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_append_left (hlen ▸ hlt)]
        exact hacc i hlt
      · have heq : i = acc₁.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          List.getElem?_append_right (Nat.le_of_eq hlen.symm), ← hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]

/-- Exact evaluation semantics of `restrictMRC f C`. -/
theorem restrictMRC_eval {m₁ m₂ : Nat} (f : Fin m₂ → MRCWire m₁)
    (hf : ∀ v, (f v).valid 0 = true) (C : MonotoneRealCircuit m₂)
    (x : Assignment m₁) (assign : Assignment m₂)
    (hassign : ∀ v, (f v).eval x [] = boolToRat (assign v)) :
    (restrictMRC f C).eval x = C.eval assign := by
  dsimp only [restrictMRC, MonotoneRealCircuit.eval]
  have hgs := evalMRCGates_restrict f hf x assign hassign C.gates [] [] rfl
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact restrictMRCWire_eval f hf x assign hassign _ _ hgs.2 hgs.1 C.output

/-- Projection wire map from `cnf : CNF (n₀ + n₁)` to sub-CNF `cnf₀` given index map
`idxMap : Fin cnf.length → Option (Fin cnf₀.length)`: mapped coordinates pass through `.var j`,
while dropped coordinates `idxMap i = none` are fixed to `1` when `(clausePart0 cnf[i])` holds on
all of `Γ₀`, and `0` otherwise (Hrubeš–Pudlák 2017, Lemma 9). -/
noncomputable def projWireMapHP9 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (Γ₀ : Assignment n₀ → Prop)
    {m₀ : Nat} (idxMap : Fin cnf.length → Option (Fin m₀)) : Fin cnf.length → MRCWire m₀ :=
  fun i =>
    match idxMap i with
    | some j => .var j
    | none =>
        @ite _ (∀ α₀ : Assignment n₀, Γ₀ α₀ → (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = true)
          (Classical.propDecidable _) (.const 1) (.const 0)

/-- **Hrubeš–Pudlák (2017) Lemma 9 (Certificate Projection under Promise Sets `Γ₀ × Γ₁`):**
Let `C` be a monotone real `X₀, X₁`-unsatisfiability certificate for `cnf : CNF (n₀ + n₁)`, and let
`cnf₀` be a sub-CNF such that every dropped clause `cnf[i]` (`idxMap i = none`) is satisfied by
every assignment in `Γ₀ × Γ₁`. Then the projection `restrictMRC (projWireMapHP9 cnf Γ₀ idxMap) C`
has size `≤ C.size` and is a monotone real `(Γ₀, Γ₁)`-unsatisfiability certificate for `cnf₀`. -/
theorem unsatCertificate_projection_to_gammaCertificate {n₀ n₁ : Nat}
    {cnf cnf₀ : CNF (n₀ + n₁)}
    {Γ₀ : Assignment n₀ → Prop} {Γ₁ : Assignment n₁ → Prop}
    {C : MonotoneRealCircuit cnf.length}
    (hcert : IsRealUnsatCertificate cnf C)
    (idxMap : Fin cnf.length → Option (Fin cnf₀.length))
    (hmap_clause : ∀ (i : Fin cnf.length) (j : Fin cnf₀.length),
      idxMap i = some j → cnf[i.val]'i.isLt = cnf₀[j.val]'j.isLt)
    (hdropped : ∀ i : Fin cnf.length, idxMap i = none →
      ∀ α₀ α₁, Γ₀ α₀ → Γ₁ α₁ → (cnf[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true) :
    let C' := restrictMRC (projWireMapHP9 cnf Γ₀ idxMap) C
    C'.size ≤ C.size ∧ IsRealGammaCertificate cnf₀ Γ₀ Γ₁ C' := by
  intro C'
  classical
  have hf : ∀ v : Fin cnf.length, (projWireMapHP9 cnf Γ₀ idxMap v).valid 0 = true := fun v => by
    dsimp only [projWireMapHP9]
    cases idxMap v with
    | some _ => rfl
    | none => split_ifs <;> rfl
  refine ⟨Nat.le_of_eq (restrictMRC_size _ _), ?_⟩
  rw [isRealGammaCertificate_iff_vecs]
  obtain ⟨hwf, h1, h0⟩ := (isRealGammaCertificate_iff_vecs cnf _ _ C).mp hcert
  refine ⟨restrictMRC_wellFormed _ hf hwf, fun α₁ hΓ₁ => ?_, fun α₀ hΓ₀ => ?_⟩
  · let ext1 : Assignment cnf.length := fun i =>
      match idxMap i with
      | some j => certVec1 cnf₀ α₁ j
      | none =>
          if ∀ α₀ : Assignment n₀, Γ₀ α₀ → (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = true
          then true else false
    have hassign : ∀ i : Fin cnf.length,
        (projWireMapHP9 cnf Γ₀ idxMap i).eval (certVec1 cnf₀ α₁) [] = boolToRat (ext1 i) := by
      intro i
      dsimp only [projWireMapHP9, ext1]
      cases idxMap i with
      | some _ => rfl
      | none => split_ifs <;> rfl
    rw [restrictMRC_eval (projWireMapHP9 cnf Γ₀ idxMap) hf C (certVec1 cnf₀ α₁) ext1 hassign]
    have hle : ∀ i : Fin cnf.length, certVec1 cnf α₁ i = true → ext1 i = true := by
      intro i hi
      dsimp only [certVec1] at hi
      dsimp only [ext1]
      cases hmi : idxMap i with
      | some j =>
          dsimp only [certVec1]
          rw [← hmap_clause i j hmi]
          exact hi
      | none =>
          have hall0 : ∀ α₀ : Assignment n₀, Γ₀ α₀ →
              (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = true := by
            intro α₀ hΓ₀
            have hsat := hdropped i hmi α₀ α₁ hΓ₀ hΓ₁
            rw [clause_eval_joinAssign] at hsat
            have h1f : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ = false := by
              cases h : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ with
              | false => rfl
              | true => rw [h] at hi; cases hi
            rw [h1f, Bool.or_false] at hsat
            exact hsat
          split_ifs
          rfl
    exact le_trans (h1 α₁ trivial) (C.eval_monotone hle)
  · let ext0 : Assignment cnf.length := fun i =>
      match idxMap i with
      | some j => certVec0 cnf₀ α₀ j
      | none =>
          if ∀ α₀ : Assignment n₀, Γ₀ α₀ → (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = true
          then true else false
    have hassign : ∀ i : Fin cnf.length,
        (projWireMapHP9 cnf Γ₀ idxMap i).eval (certVec0 cnf₀ α₀) [] = boolToRat (ext0 i) := by
      intro i
      dsimp only [projWireMapHP9, ext0]
      cases idxMap i with
      | some _ => rfl
      | none => split_ifs <;> rfl
    rw [restrictMRC_eval (projWireMapHP9 cnf Γ₀ idxMap) hf C (certVec0 cnf₀ α₀) ext0 hassign]
    have hle : ∀ i : Fin cnf.length, ext0 i = true → certVec0 cnf α₀ i = true := by
      intro i hi
      dsimp only [ext0] at hi
      dsimp only [certVec0]
      cases hmi : idxMap i with
      | some j =>
          rw [hmi] at hi
          dsimp only [certVec0] at hi
          rw [hmap_clause i j hmi]
          exact hi
      | none =>
          rw [hmi] at hi
          split_ifs at hi with hall0
          exact hall0 α₀ hΓ₀
    exact le_trans (C.eval_monotone hle) (h0 α₀ trivial)

/-! ## Section 2: Bridge-Variable Split Reduction & Extraction from Cutting Planes -/

/-- Lift a clause over `n₁` variables (`X₁`) into `SplitCNF n₁ n₀ m` with positive bridge
variable `z_idx` (`c_idx¹(X₁) ∨ z_idx`). -/
def bridgeAClause {n₀ n₁ m : Nat} (idx : Fin m) (c : Clause (n₀ + n₁)) :
    Clause (n₁ + n₀ + m) :=
  (clausePart1 c).map (fun l => ⟨splitVarX n₁ n₀ m l.var, l.sign⟩) ++
    [⟨splitVarZ n₁ n₀ m idx, true⟩]

/-- Lift a clause over `n₀` variables (`X₀`) into `SplitCNF n₁ n₀ m` with negative bridge
variable `¬z_idx` (`c_idx⁰(X₀) ∨ ¬z_idx`). -/
def bridgeBClause {n₀ n₁ m : Nat} (idx : Fin m) (c : Clause (n₀ + n₁)) :
    Clause (n₁ + n₀ + m) :=
  (clausePart0 c).map (fun l => ⟨splitVarY n₁ n₀ m l.var, l.sign⟩) ++
    [⟨splitVarZ n₁ n₀ m idx, false⟩]

private theorem bridgeAClause_isAClause {n₀ n₁ m : Nat} (idx : Fin m) (c : Clause (n₀ + n₁)) :
    isAClause n₁ n₀ m (bridgeAClause idx c) = true := by
  dsimp only [isAClause, bridgeAClause]
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun l hl => ?_, ?_⟩
  · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    dsimp only [isVarY, splitVarX]
    have hnot : ¬ (n₁ ≤ l'.var.val) := Nat.not_le_of_lt l'.var.isLt
    simp only [hnot, decide_false, Bool.false_and, Bool.not_false]
  · simp only [List.all_cons, List.all_nil, Bool.and_true]
    dsimp only [isVarY, splitVarZ]
    have hnot : ¬ (n₁ + n₀ + idx.val < n₁ + n₀) := by omega
    simp only [hnot, decide_false, Bool.and_false, Bool.not_false]

private theorem bridgeBClause_isBClause {n₀ n₁ m : Nat} (idx : Fin m) (c : Clause (n₀ + n₁)) :
    isBClause n₁ n₀ m (bridgeBClause idx c) = true := by
  dsimp only [isBClause, bridgeBClause]
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun l hl => ?_, ?_⟩
  · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    dsimp only [isVarX, splitVarY]
    have hnot : ¬ (n₁ + l'.var.val < n₁) := by omega
    simp only [hnot, decide_false, Bool.not_false]
  · simp only [List.all_cons, List.all_nil, Bool.and_true]
    dsimp only [isVarX, splitVarZ]
    have hnot : ¬ (n₁ + n₀ + idx.val < n₁) := by omega
    simp only [hnot, decide_false, Bool.not_false]

/-- Hrubeš–Pudlák bridge-variable `SplitCNF` associated to a non-split `cnf : CNF (n₀ + n₁)`:
`clausesA` contains `c_i¹(X₁) ∨ z_i` (monotone positive in `z`, at most `1` `z`-literal per
clause), and `clausesB` contains `c_i⁰(X₀) ∨ ¬z_i`. -/
def bridgeSplitCNF {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) : SplitCNF n₁ n₀ cnf.length where
  clausesA := (List.finRange cnf.length).map fun i => bridgeAClause i (cnf[i.val]'i.isLt)
  clausesB := (List.finRange cnf.length).map fun i => bridgeBClause i (cnf[i.val]'i.isLt)
  onlyXZ := fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact bridgeAClause_isAClause i _
  onlyYZ := fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact bridgeBClause_isBClause i _

/-- Every shared `z`-variable occurs only positively in `(bridgeSplitCNF cnf).clausesA`. -/
theorem bridgeSplitCNF_zPosOnlyInA {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    (bridgeSplitCNF cnf).zPosOnlyInA := by
  intro c hc l hl hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  dsimp only [bridgeAClause] at hl
  rcases List.mem_append.mp hl with h1 | h2
  · obtain ⟨l', _, rfl⟩ := List.mem_map.mp h1
    dsimp only [isVarZ, splitVarX] at hz
    have hnot : ¬ (n₁ + n₀ ≤ l'.var.val) := by have := l'.var.isLt; omega
    rw [decide_eq_false hnot] at hz
    cases hz
  · rw [List.mem_singleton.mp h2]

/-- Every clause in `(bridgeSplitCNF cnf).clausesA` contains at most `1` shared `z`-literal. -/
theorem bridgeSplitCNF_maxZLiterals_le_one {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    maxZLiterals (nA := n₁) (nB := n₀) (nZ := cnf.length)
      (bridgeSplitCNF cnf).clausesA ≤ 1 := by
  refine maxZLiterals_le_of_all fun c hc => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  suffices hpart : ∀ (d : Clause n₁),
      zVarsOfClause (nA := n₁) (nB := n₀) (nZ := cnf.length)
        (d.map (fun l => ⟨splitVarX n₁ n₀ cnf.length l.var, l.sign⟩) ++
          [⟨splitVarZ n₁ n₀ cnf.length i, true⟩]) = [i] by
    dsimp only [bridgeAClause]
    rw [hpart]; exact Nat.le_refl 1
  intro d
  induction d with
  | nil =>
      simp only [List.map_nil, List.nil_append, zVarsOfClause]
      have hle : n₁ + n₀ ≤ (splitVarZ n₁ n₀ cnf.length i).val := by
        dsimp only [splitVarZ]; omega
      simp only [hle, ↓reduceDIte]
      congr 1
      ext
      dsimp only [splitVarZ]
      omega
  | cons l ls ih =>
      simp only [List.map_cons, List.cons_append, zVarsOfClause]
      have hnot : ¬ (n₁ + n₀ ≤ (splitVarX n₁ n₀ cnf.length l.var).val) := by
        dsimp only [splitVarX]; have := l.var.isLt; omega
      simp only [hnot, ↓reduceDIte, ih]

private theorem clause_eval_append {m : Nat} (c₁ c₂ : Clause m) (α : Assignment m) :
    (c₁ ++ c₂).eval α = (c₁.eval α || c₂.eval α) := by
  induction c₁ with
  | nil => simp [Clause.eval_nil]
  | cons l ls ih => simp [Clause.eval_cons, ih, Bool.or_assoc]

private theorem bridgeAClause_eval_split {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (i : Fin cnf.length) (α₁ : Assignment n₁) (z : Assignment cnf.length) :
    (bridgeAClause i (cnf[i.val]'i.isLt)).eval (splitAssign α₁ (fun _ => false) z) =
      ((clausePart1 (cnf[i.val]'i.isLt)).eval α₁ || z i) := by
  dsimp only [bridgeAClause]
  rw [clause_eval_append, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
  have hz : (⟨splitVarZ n₁ n₀ cnf.length i, true⟩ : Lit (n₁ + n₀ + cnf.length)).eval
      (splitAssign α₁ (fun _ => false) z) = z i := by
    dsimp only [Lit.eval]
    rw [splitAssign_varZ]
    cases z i <;> rfl
  rw [hz]
  congr 1
  induction (clausePart1 (cnf[i.val]'i.isLt)) with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Clause.eval_cons, ih]
      have hl : (⟨splitVarX n₁ n₀ cnf.length l.var, l.sign⟩ : Lit (n₁ + n₀ + cnf.length)).eval
          (splitAssign α₁ (fun _ => false) z) = l.eval α₁ := by
        dsimp only [Lit.eval]
        rw [splitAssign_varX]
      rw [hl]

private theorem bridgeBClause_eval_split {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (i : Fin cnf.length) (α₀ : Assignment n₀) (z : Assignment cnf.length) :
    (bridgeBClause i (cnf[i.val]'i.isLt)).eval (splitAssign (fun _ => false) α₀ z) =
      ((clausePart0 (cnf[i.val]'i.isLt)).eval α₀ || !z i) := by
  dsimp only [bridgeBClause]
  rw [clause_eval_append, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
  have hz : (⟨splitVarZ n₁ n₀ cnf.length i, false⟩ : Lit (n₁ + n₀ + cnf.length)).eval
      (splitAssign (fun _ => false) α₀ z) = !z i := by
    dsimp only [Lit.eval]
    rw [splitAssign_varZ]
    cases z i <;> rfl
  rw [hz]
  congr 1
  induction (clausePart0 (cnf[i.val]'i.isLt)) with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Clause.eval_cons, ih]
      have hl : (⟨splitVarY n₁ n₀ cnf.length l.var, l.sign⟩ : Lit (n₁ + n₀ + cnf.length)).eval
          (splitAssign (fun _ => false) α₀ z) = l.eval α₀ := by
        dsimp only [Lit.eval]
        rw [splitAssign_varY]
      rw [hl]

/-- On `certVec1 cnf α₁`, `bridgeSplitCNF` satisfies `evalA α₁ (certVec1 cnf α₁) = true`. -/
theorem bridgeSplitCNF_evalA_certVec1 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (α₁ : Assignment n₁) :
    (bridgeSplitCNF cnf).evalA α₁ (certVec1 cnf α₁) = true := by
  dsimp only [SplitCNF.evalA, bridgeSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  rw [bridgeAClause_eval_split]
  dsimp only [certVec1]
  cases (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ <;> rfl

/-- On `certVec0 cnf α₀`, `bridgeSplitCNF` satisfies `evalB α₀ (certVec0 cnf α₀) = true`. -/
theorem bridgeSplitCNF_evalB_certVec0 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (α₀ : Assignment n₀) :
    (bridgeSplitCNF cnf).evalB α₀ (certVec0 cnf α₀) = true := by
  dsimp only [SplitCNF.evalB, bridgeSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  rw [bridgeBClause_eval_split]
  dsimp only [certVec0]
  cases (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ <;> rfl

/-- Map a variable in `Fin (n₀ + n₁)` (`X₀ ⊔ X₁`) into `Fin (n₁ + n₀ + m)` (`X₁ ⊔ X₀ ⊔ Z`). -/
def embedSplitVar {n₀ n₁ m : Nat} (v : Fin (n₀ + n₁)) : Fin (n₁ + n₀ + m) :=
  if h : v.val < n₀ then
    splitVarY n₁ n₀ m ⟨v.val, h⟩
  else
    splitVarX n₁ n₀ m ⟨v.val - n₀, by omega⟩

private theorem embedSplitVar_left {n₀ n₁ m : Nat} (i : Fin n₀) :
    embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := m) (leftVar i) = splitVarY n₁ n₀ m i := by
  dsimp only [embedSplitVar, leftVar]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

private theorem embedSplitVar_right {n₀ n₁ m : Nat} (j : Fin n₁) :
    embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := m) (rightVar j) = splitVarX n₁ n₀ m j := by
  dsimp only [embedSplitVar, rightVar]
  have hnot : ¬ (n₀ + j.val < n₀) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem embedSplitVar_inj {n₀ n₁ m : Nat} :
    Function.Injective (embedSplitVar (n₀ := n₀) (n₁ := n₁) (m := m)) := by
  intro u v huv
  dsimp only [embedSplitVar] at huv
  by_cases hu : u.val < n₀ <;> by_cases hv : v.val < n₀
  · simp only [hu, hv, ↓reduceDIte] at huv
    have h := congrArg Fin.val huv
    dsimp only [splitVarY] at h
    exact Fin.ext (by omega)
  · simp only [hu, hv, ↓reduceDIte] at huv
    have h := congrArg Fin.val huv
    dsimp only [splitVarY, splitVarX] at h
    omega
  · simp only [hu, hv, ↓reduceDIte] at huv
    have h := congrArg Fin.val huv
    dsimp only [splitVarY, splitVarX] at h
    omega
  · simp only [hu, hv, ↓reduceDIte] at huv
    have h := congrArg Fin.val huv
    dsimp only [splitVarX] at h
    exact Fin.ext (by omega)

/-- Map a literal `l : Lit (n₀ + n₁)` into `Lit (n₁ + n₀ + m)`. -/
def embedSplitLit {n₀ n₁ m : Nat} (l : Lit (n₀ + n₁)) : Lit (n₁ + n₀ + m) :=
  ⟨embedSplitVar l.var, l.sign⟩

/-- Map a clause `c : Clause (n₀ + n₁)` into `Clause (n₁ + n₀ + m)`. -/
def embedSplitClause {n₀ n₁ m : Nat} (c : Clause (n₀ + n₁)) : Clause (n₁ + n₀ + m) :=
  c.map embedSplitLit

private theorem clauseToCPLineq_bridge_sum {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (i : Fin cnf.length) :
    let lA := clauseToCPLineq (bridgeAClause i (cnf[i.val]'i.isLt))
    let lB := clauseToCPLineq (bridgeBClause i (cnf[i.val]'i.isLt))
    let lC := clauseToCPLineq (embedSplitClause (m := cnf.length) (cnf[i.val]'i.isLt))
    (∀ w : Fin (n₁ + n₀ + cnf.length), lA.coeffs w + lB.coeffs w = lC.coeffs w) ∧
    lA.rhs + lB.rhs = lC.rhs := by
  dsimp only [clauseToCPLineq, bridgeAClause, bridgeBClause, embedSplitClause]
  let c := cnf[i.val]'i.isLt
  let m := cnf.length
  have hc_split_coeffs : ∀ w : Fin (n₁ + n₀ + m),
      intSum ((clausePart1 c).map (fun l => (⟨splitVarX n₁ n₀ m l.var, l.sign⟩ : Lit (n₁ + n₀ + m))))
        (fun l => if l.var == w then (if l.sign then (1 : Int) else -1) else 0) +
      intSum ((clausePart0 c).map (fun l => (⟨splitVarY n₁ n₀ m l.var, l.sign⟩ : Lit (n₁ + n₀ + m))))
        (fun l => if l.var == w then (if l.sign then (1 : Int) else -1) else 0) =
      intSum (c.map embedSplitLit)
        (fun l => if l.var == w then (if l.sign then (1 : Int) else -1) else 0) := by
    intro w
    induction c with
    | nil => simp [clausePart0, clausePart1, intSum_nil]
    | cons l ls ih =>
        dsimp only [clausePart0, clausePart1, embedSplitLit]
        by_cases hl : l.var.val < n₀
        · simp only [hl, ↓reduceDIte, List.map_cons, intSum_cons]
          have hvar : splitVarY n₁ n₀ m ⟨l.var.val, hl⟩ = embedSplitVar (m := m) l.var := by
            dsimp only [embedSplitVar]
            simp only [hl, ↓reduceDIte]
          rw [hvar]
          have hterm : ∀ a x y : Int, x + (a + y) = a + (x + y) := by intro a x y; omega
          rw [hterm, ih]
          rfl
        · simp only [hl, ↓reduceDIte, List.map_cons, intSum_cons]
          have hvar : splitVarX n₁ n₀ m ⟨l.var.val - n₀, by omega⟩ =
              embedSplitVar (m := m) l.var := by
            dsimp only [embedSplitVar]
            simp only [hl, ↓reduceDIte]
          rw [hvar, Int.add_assoc, ih]
          rfl
  have hc_split_neg :
      intSum ((clausePart1 c).map (fun l => (⟨splitVarX n₁ n₀ m l.var, l.sign⟩ : Lit (n₁ + n₀ + m))))
        (fun l => if l.sign then (0 : Int) else 1) +
      intSum ((clausePart0 c).map (fun l => (⟨splitVarY n₁ n₀ m l.var, l.sign⟩ : Lit (n₁ + n₀ + m))))
        (fun l => if l.sign then (0 : Int) else 1) =
      intSum (c.map (embedSplitLit (m := m))) (fun l => if l.sign then (0 : Int) else 1) := by
    induction c with
    | nil => simp [clausePart0, clausePart1, intSum_nil]
    | cons l ls ih =>
        dsimp only [clausePart0, clausePart1]
        by_cases hl : l.var.val < n₀
        · simp only [hl, ↓reduceDIte, List.map_cons, intSum_cons, embedSplitLit]
          have hterm : ∀ a x y : Int, x + (a + y) = a + (x + y) := by intro a x y; omega
          rw [hterm, ih]
        · simp only [hl, ↓reduceDIte, List.map_cons, intSum_cons, embedSplitLit]
          rw [Int.add_assoc, ih]
  refine ⟨fun w => ?_, ?_⟩
  · rw [intSum_append, intSum_append, intSum_cons, intSum_nil, Int.add_zero,
      intSum_cons, intSum_nil, Int.add_zero]
    have hz : (if splitVarZ n₁ n₀ m i == w then (1 : Int) else 0) +
        (if splitVarZ n₁ n₀ m i == w then (-1 : Int) else 0) = 0 := by
      split_ifs <;> rfl
    have hcc := hc_split_coeffs w
    dsimp only [c, m] at hcc
    have hre : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := by intro a b c d; omega
    dsimp only
    rw [hre, hcc]
    have ht : (if (true = true) then (1 : Int) else -1) = 1 := by decide
    have hf : (if (false = true) then (1 : Int) else -1) = -1 := by decide
    rw [ht, hf]
    have hz' : (if (splitVarZ n₁ n₀ (List.length cnf) i == w) = true then (1 : Int) else 0) +
        (if (splitVarZ n₁ n₀ (List.length cnf) i == w) = true then (-1 : Int) else 0) = 0 := hz
    rw [hz', Int.add_zero]
  · rw [intSum_append, intSum_append, intSum_cons, intSum_nil, Int.add_zero,
      intSum_cons, intSum_nil, Int.add_zero]
    dsimp only
    have hbf : (if (false = true) then (0 : Int) else 1) = 1 := by decide
    have hbt : (if (true = true) then (0 : Int) else 1) = 0 := by decide
    rw [hbf, hbt]
    have hneg := hc_split_neg
    dsimp only [c, m] at hneg
    have hre : ∀ a b : Int, (1 - (a + 0)) + (1 - (b + 1)) = 1 - (a + b) := by intro a b; omega
    rw [hre, hneg]

private theorem mem_cnf_exists_fin {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    ∃ i : Fin cnf.length, cnf[i.val]'i.isLt = c := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨k, hk⟩, heq⟩

private theorem clauseToCPLineq_embed {n₀ n₁ m : Nat} (c : Clause (n₀ + n₁)) :
    let l := clauseToCPLineq c
    let l' := clauseToCPLineq (embedSplitClause (m := m) c)
    (∀ i : Fin (n₀ + n₁), l'.coeffs (embedSplitVar i) = l.coeffs i) ∧
    (∀ w : Fin (n₁ + n₀ + m), (∀ i : Fin (n₀ + n₁), w ≠ embedSplitVar i) → l'.coeffs w = 0) ∧
    l'.rhs = l.rhs := by
  dsimp only [clauseToCPLineq, embedSplitClause]
  refine ⟨fun i => ?_, fun w hw => ?_, ?_⟩
  · rw [intSum_map]
    refine intSum_congr fun l _ => ?_
    dsimp only [embedSplitLit]
    have heq : (embedSplitVar (m := m) l.var == embedSplitVar (m := m) i) = (l.var == i) := by
      by_cases h : l.var = i
      · subst h; simp
      · have hne : embedSplitVar (m := m) l.var ≠ embedSplitVar (m := m) i :=
          fun h' => h (embedSplitVar_inj h')
        simp [h, hne]
    simp only [heq]
    rfl
  · rw [intSum_map]
    have hzero : intSum c (fun _ => (0 : Int)) = 0 := by
      induction c with
      | nil => exact intSum_nil _
      | cons _ _ ih => rw [intSum_cons, Int.zero_add, ih]
    refine (intSum_congr fun l _ => ?_).trans hzero
    have hbf : ((embedSplitLit (m := m) l).var == w) = false :=
      decide_eq_false (fun h => hw l.var h.symm)
    rw [ite_eq_right_iff.mpr (fun h => absurd (hbf ▸ h) (by decide))]
  · rw [intSum_map]
    rfl

/-- Lift a `CPLineq (n₀ + n₁)` into `CPLineq (n₁ + n₀ + m)` via `embedSplitVar`, placing
coefficient `0` on the `m` bridge variables `z`. -/
def embedCPLineq {n₀ n₁ m : Nat} (l : CPLineq (n₀ + n₁)) : CPLineq (n₁ + n₀ + m) where
  coeffs := fun w =>
    if hw : w.val < n₁ then
      l.coeffs (rightVar ⟨w.val, hw⟩)
    else if hw2 : w.val < n₁ + n₀ then
      l.coeffs (leftVar ⟨w.val - n₁, by omega⟩)
    else
      0
  rhs := l.rhs

private theorem embedCPLineq_at_embedVar {n₀ n₁ m : Nat} (l : CPLineq (n₀ + n₁))
    (v : Fin (n₀ + n₁)) :
    (embedCPLineq (m := m) l).coeffs (embedSplitVar v) = l.coeffs v := by
  dsimp only [embedCPLineq, embedSplitVar]
  by_cases hv : v.val < n₀
  · simp only [hv, ↓reduceDIte, splitVarY]
    have h1 : ¬ (n₁ + v.val < n₁) := by omega
    have h2 : n₁ + v.val < n₁ + n₀ := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only [leftVar]
    omega
  · simp only [hv, ↓reduceDIte, splitVarX]
    have h1 : v.val - n₀ < n₁ := by omega
    simp only [h1, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only [rightVar]
    omega

private theorem embedCPLineq_at_z {n₀ n₁ m : Nat} (l : CPLineq (n₀ + n₁)) (k : Fin m) :
    (embedCPLineq (m := m) l).coeffs (splitVarZ n₁ n₀ m k) = 0 := by
  dsimp only [embedCPLineq, splitVarZ]
  have h1 : ¬ (n₁ + n₀ + k.val < n₁) := by omega
  have h2 : ¬ (n₁ + n₀ + k.val < n₁ + n₀) := by omega
  simp only [h1, h2, ↓reduceDIte]

private theorem embedCPLineq_eq_zero_of_not_range {n₀ n₁ m : Nat} (l : CPLineq (n₀ + n₁))
    (w : Fin (n₁ + n₀ + m)) (hw : ∀ i : Fin (n₀ + n₁), w ≠ embedSplitVar i) :
    (embedCPLineq (m := m) l).coeffs w = 0 := by
  by_cases h1 : w.val < n₁
  · exfalso; exact hw (rightVar ⟨w.val, h1⟩) (Fin.ext (by
      rw [embedSplitVar_right]; rfl))
  · by_cases h2 : w.val < n₁ + n₀
    · exfalso; exact hw (leftVar ⟨w.val - n₁, by omega⟩) (Fin.ext (by
        rw [embedSplitVar_left]; dsimp only [splitVarY]; omega))
    · dsimp only [embedCPLineq]; simp only [h1, h2, ↓reduceDIte]

private theorem cpLineq_ext {n : Nat} {a b : CPLineq n}
    (hc : a.coeffs = b.coeffs) (hr : a.rhs = b.rhs) : a = b := by
  cases a; cases b; cases hc; cases hr; rfl

private theorem embedCPLineq_clause {n₀ n₁ m : Nat} (c : Clause (n₀ + n₁)) :
    embedCPLineq (m := m) (clauseToCPLineq c) =
      clauseToCPLineq (embedSplitClause (m := m) c) := by
  obtain ⟨h1, h2, h3⟩ := clauseToCPLineq_embed (m := m) c
  refine cpLineq_ext (funext fun w => ?_) h3.symm
  by_cases hw1 : w.val < n₁
  · have hw_eq : w = embedSplitVar (m := m) (rightVar ⟨w.val, hw1⟩) :=
      Fin.ext (by rw [embedSplitVar_right]; rfl)
    rw [hw_eq, embedCPLineq_at_embedVar]
    exact (h1 (rightVar ⟨w.val, hw1⟩)).symm
  · by_cases hw2 : w.val < n₁ + n₀
    · have hw_eq : w = embedSplitVar (m := m) (leftVar ⟨w.val - n₁, by omega⟩) :=
        Fin.ext (by rw [embedSplitVar_left]; dsimp only [splitVarY]; omega)
      rw [hw_eq, embedCPLineq_at_embedVar]
      exact (h1 (leftVar ⟨w.val - n₁, by omega⟩)).symm
    · have hw_not : ∀ i : Fin (n₀ + n₁), w ≠ embedSplitVar i := by
        intro i heq
        have hv := congrArg Fin.val heq
        dsimp only [embedSplitVar] at hv
        split_ifs at hv with hi
        · dsimp only [splitVarY] at hv; omega
        · dsimp only [splitVarX] at hv; omega
      rw [embedCPLineq_eq_zero_of_not_range _ w hw_not]
      exact (h2 w hw_not).symm

private structure BridgeTrace {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) where
  steps : List (CPStep (n₁ + n₀ + cnf.length))
  valid : cpStepsValid (bridgeSplitCNF cnf).toCNF [] steps = true

private def BridgeTrace.push {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t : BridgeTrace cnf)
    (s : CPStep (n₁ + n₀ + cnf.length))
    (hs : s.isValid (bridgeSplitCNF cnf).toCNF (cpRun [] t.steps) = true) : BridgeTrace cnf where
  steps := t.steps ++ [s]
  valid := by
    rw [cpStepsValid_append, t.valid, Bool.true_and]
    simp only [cpStepsValid, Bool.and_true]
    exact hs

private theorem BridgeTrace.push_len {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t : BridgeTrace cnf)
    (s : CPStep (n₁ + n₀ + cnf.length))
    (hs : s.isValid (bridgeSplitCNF cnf).toCNF (cpRun [] t.steps) = true) :
    (t.push s hs).steps.length = t.steps.length + 1 := by
  simp only [BridgeTrace.push, List.length_append, List.length_singleton]

private theorem BridgeTrace.push_getD {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t : BridgeTrace cnf)
    (s : CPStep (n₁ + n₀ + cnf.length))
    (hs : s.isValid (bridgeSplitCNF cnf).toCNF (cpRun [] t.steps) = true) :
    (cpRun [] (t.push s hs).steps).getD t.steps.length (.zero _) = s.ineq (cpRun [] t.steps) := by
  dsimp only [BridgeTrace.push]
  rw [cpRun_append]
  dsimp only [cpRun]
  have hlen : (cpRun [] t.steps).length = t.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def BridgeExtends {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t₁ t₂ : BridgeTrace cnf) : Prop :=
  t₁.steps.length ≤ t₂.steps.length ∧
  ∀ k < t₁.steps.length, (cpRun [] t₂.steps).getD k (.zero _) = (cpRun [] t₁.steps).getD k (.zero _)

private theorem BridgeExtends.refl {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t : BridgeTrace cnf) :
    BridgeExtends t t :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem BridgeExtends.trans {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} {t₁ t₂ t₃ : BridgeTrace cnf}
    (h₁₂ : BridgeExtends t₁ t₂) (h₂₃ : BridgeExtends t₂ t₃) : BridgeExtends t₁ t₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun k hk => by
    rw [h₂₃.2 k (Nat.lt_of_lt_of_le hk h₁₂.1), h₁₂.2 k hk]⟩

private theorem BridgeTrace.push_extends {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (t : BridgeTrace cnf)
    (s : CPStep (n₁ + n₀ + cnf.length))
    (hs : s.isValid (bridgeSplitCNF cnf).toCNF (cpRun [] t.steps) = true) :
    BridgeExtends t (t.push s hs) := by
  refine ⟨by rw [t.push_len]; exact Nat.le_succ _, fun k hk => ?_⟩
  dsimp only [BridgeTrace.push]
  rw [cpRun_append]
  have hk' : k < (cpRun [] t.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hk
  exact cpRun_prefix_getD (cpRun [] t.steps) [s] hk'

private theorem deriveAllBridgeClauses {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    ∀ (k : Nat) (hk : k ≤ cnf.length),
      ∃ (tr : BridgeTrace cnf) (idxMap : List Nat),
        tr.steps.length = 3 * k ∧
        idxMap.length = k ∧
        ∀ (i : Nat) (hi : i < k),
          idxMap.getD i 0 < tr.steps.length ∧
          (cpRun [] tr.steps).getD (idxMap.getD i 0) (.zero _) =
            embedCPLineq (m := cnf.length) (clauseToCPLineq (cnf[i]'(Nat.lt_of_lt_of_le hi hk))) := by
  intro k hk
  induction k with
  | zero =>
      exact ⟨⟨[], rfl⟩, [], rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k' ih =>
      obtain ⟨tr, idxMap, hlen, hmlen, hinv⟩ := ih (Nat.le_of_succ_le hk)
      let idxFin : Fin cnf.length := ⟨k', hk⟩
      let cA := bridgeAClause idxFin (cnf[idxFin.val]'idxFin.isLt)
      let cB := bridgeBClause idxFin (cnf[idxFin.val]'idxFin.isLt)
      have hcA_mem : cA ∈ (bridgeSplitCNF cnf).toCNF :=
        List.mem_append_left _ (List.mem_map.mpr ⟨idxFin, List.mem_finRange _, rfl⟩)
      have hcB_mem : cB ∈ (bridgeSplitCNF cnf).toCNF :=
        List.mem_append_right _ (List.mem_map.mpr ⟨idxFin, List.mem_finRange _, rfl⟩)
      have hcA_val : (CPStep.axiomClause cA).isValid (bridgeSplitCNF cnf).toCNF (cpRun [] tr.steps) = true :=
        decide_eq_true hcA_mem
      let tr1 := tr.push (.axiomClause cA) hcA_val
      have hcB_val : (CPStep.axiomClause cB).isValid (bridgeSplitCNF cnf).toCNF (cpRun [] tr1.steps) = true :=
        decide_eq_true hcB_mem
      let tr2 := tr1.push (.axiomClause cB) hcB_val
      let iA := tr.steps.length
      let iB := tr1.steps.length
      have hiA_lt : iA < (cpRun [] tr2.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add, tr1.push_len, tr.push_len]; omega
      have hiB_lt : iB < (cpRun [] tr2.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add, tr1.push_len]; omega
      have hadd_val : (CPStep.add iA iB).isValid (bridgeSplitCNF cnf).toCNF (cpRun [] tr2.steps) = true := by
        dsimp only [CPStep.isValid]; rw [decide_eq_true hiA_lt, decide_eq_true hiB_lt]; rfl
      let tr3 := tr2.push (.add iA iB) hadd_val
      let iNew := tr2.steps.length
      refine ⟨tr3, idxMap ++ [iNew], by rw [tr2.push_len, tr1.push_len, tr.push_len, hlen]; omega,
        by simp [hmlen], fun i hi => ?_⟩
      by_cases hlt : i < k'
      · have hlt_m : i < idxMap.length := hmlen ▸ hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_m, ← List.getD_eq_getElem?_getD]
        obtain ⟨h_lt, h_eq⟩ := hinv i hlt
        have hext : BridgeExtends tr tr3 :=
          BridgeExtends.trans (tr.push_extends _ _) (BridgeExtends.trans (tr1.push_extends _ _) (tr2.push_extends _ _))
        exact ⟨Nat.lt_of_lt_of_le h_lt hext.1, by rw [hext.2 _ h_lt, h_eq]⟩
      · have heq : i = k' := by omega
        subst heq
        have hlast : (idxMap ++ [iNew]).getD i 0 = iNew := by
          rw [← hmlen]
          simp [List.getD_eq_getElem?_getD]
        rw [hlast]
        refine ⟨by rw [tr2.push_len]; exact Nat.lt_succ_self _, ?_⟩
        rw [tr2.push_getD _ hadd_val]
        dsimp only [CPStep.ineq, CPLineq.add]
        have hiA_eq : (cpRun [] tr2.steps).getD iA (.zero _) = clauseToCPLineq cA := by
          rw [(tr1.push_extends _ _).2 iA (by rw [tr.push_len]; omega),
            tr.push_getD _ hcA_val]
          rfl
        have hiB_eq : (cpRun [] tr2.steps).getD iB (.zero _) = clauseToCPLineq cB := by
          rw [tr1.push_getD _ hcB_val]
          rfl
        rw [hiA_eq, hiB_eq]
        obtain ⟨hc, hr⟩ := clauseToCPLineq_bridge_sum cnf idxFin
        rw [embedCPLineq_clause]
        cases hc_l : clauseToCPLineq (embedSplitClause (m := cnf.length) (cnf[idxFin.val]'idxFin.isLt)) with
        | mk coeffs' rhs' =>
            congr 1
            · funext w; have hw := hc w; rw [hc_l] at hw; exact hw
            · rw [hc_l] at hr; exact hr

private theorem cpSteps_lift_to_bridge {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (clauseMap : List Nat)
    (_hclauseMap_len : clauseMap.length = cnf.length)
    (base : BridgeTrace cnf)
    (hclauseMap : ∀ (i : Nat) (hi : i < cnf.length),
      clauseMap.getD i 0 < base.steps.length ∧
      (cpRun [] base.steps).getD (clauseMap.getD i 0) (.zero _) =
        embedCPLineq (m := cnf.length) (clauseToCPLineq (cnf[i]'hi)))
    (ss : List (CPStep (n₀ + n₁))) :
    ∀ (prev : List (CPLineq (n₀ + n₁))) (tr : BridgeTrace cnf) (stepMap : List Nat),
      BridgeExtends base tr →
      stepMap.length = prev.length →
      (∀ (i : Nat), i < prev.length →
        stepMap.getD i 0 < tr.steps.length ∧
        (cpRun [] tr.steps).getD (stepMap.getD i 0) (.zero _) =
          embedCPLineq (m := cnf.length) (prev.getD i (.zero _))) →
      cpStepsValid cnf prev ss = true →
      ∃ (tr' : BridgeTrace cnf) (stepMap' : List Nat),
        BridgeExtends tr tr' ∧
        tr'.steps.length ≤ tr.steps.length + ss.length ∧
        stepMap'.length = prev.length + ss.length ∧
        (∀ (i : Nat), i < (cpRun prev ss).length →
          stepMap'.getD i 0 < tr'.steps.length ∧
          (cpRun [] tr'.steps).getD (stepMap'.getD i 0) (.zero _) =
            embedCPLineq (m := cnf.length) ((cpRun prev ss).getD i (.zero _))) := by
  induction ss with
  | nil =>
      intro prev tr stepMap _ hlen hinv _
      refine ⟨tr, stepMap, BridgeExtends.refl tr, by simp, by simp [hlen], fun i hi => ?_⟩
      exact hinv i hi
  | cons s ss ih =>
      intro prev tr stepMap hext hlen hinv hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have hstep : ∃ (tr1 : BridgeTrace cnf) (idx1 : Nat),
          BridgeExtends tr tr1 ∧
          tr1.steps.length ≤ tr.steps.length + 1 ∧
          idx1 < tr1.steps.length ∧
          (cpRun [] tr1.steps).getD idx1 (.zero _) =
            embedCPLineq (m := cnf.length) (s.ineq prev) := by
        cases s with
        | axiomNonneg v =>
            let w := embedSplitVar (m := cnf.length) v
            let st : CPStep (n₁ + n₀ + cnf.length) := .axiomNonneg w
            let tr1 := tr.push st rfl
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _,
              by dsimp only [tr1, BridgeTrace.push]; simp,
              by dsimp only [tr1, BridgeTrace.push]; simp, ?_⟩
            dsimp only [tr1]
            rw [tr.push_getD _ rfl]
            dsimp only [st, CPStep.ineq, embedCPLineq]
            congr 1
            funext u
            dsimp only [w, embedSplitVar]
            by_cases hu1 : u.val < n₁
            · by_cases hv0 : v.val < n₀
              · have hne : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                  decide_eq_false (fun h => by
                    have hv' := congrArg Fin.val h
                    dsimp only [splitVarY] at hv'; omega)
                have hne2 : (rightVar ⟨u.val, hu1⟩ == v) = false :=
                  decide_eq_false (fun h => by
                    have hv' := congrArg Fin.val h
                    dsimp only [rightVar] at hv'; omega)
                simp only [hv0, ↓reduceDIte, hu1, hne, hne2]
              · simp only [hv0, ↓reduceDIte, hu1]
                by_cases heq : u.val = v.val - n₀
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = true :=
                    decide_eq_true (Fin.ext (by dsimp only [splitVarX]; exact heq))
                  have h2 : (rightVar ⟨u.val, hu1⟩ == v) = true :=
                    decide_eq_true (Fin.ext (by dsimp only [rightVar]; omega))
                  simp only [h1, h2]
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => heq (by simpa [splitVarX] using congrArg Fin.val h))
                  have h2 : (rightVar ⟨u.val, hu1⟩ == v) = false :=
                    decide_eq_false (fun h => heq (by
                      have := congrArg Fin.val h; dsimp only [rightVar] at this; omega))
                  simp only [h1, h2]
            · by_cases hu2 : u.val < n₁ + n₀
              · by_cases hv0 : v.val < n₀
                · simp only [hv0, ↓reduceDIte, hu1, hu2]
                  by_cases heq : u.val - n₁ = v.val
                  · have h1 : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = true :=
                      decide_eq_true (Fin.ext (by dsimp only [splitVarY]; omega))
                    have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = true :=
                      decide_eq_true (Fin.ext (by dsimp only [leftVar]; exact heq))
                    simp only [h1, h2]
                  · have h1 : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                      decide_eq_false (fun h => heq (by
                        have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega))
                    have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = false :=
                      decide_eq_false (fun h => heq (by
                        have := congrArg Fin.val h; dsimp only [leftVar] at this; exact this))
                    simp only [h1, h2]
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => by
                      have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega)
                  have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = false :=
                    decide_eq_false (fun h => by
                      have := congrArg Fin.val h; dsimp only [leftVar] at this; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, h1, h2]
              · by_cases hv0 : v.val < n₀
                · have hnot : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                    decide_eq_false (fun h => by
                      have hv' := congrArg Fin.val h; dsimp only [splitVarY] at hv'; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, hnot, Bool.false_eq_true, ↓reduceIte]
                · have hnot : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => by
                      have hv' := congrArg Fin.val h; dsimp only [splitVarX] at hv'; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, hnot, Bool.false_eq_true, ↓reduceIte]
        | axiomUpper v =>
            let w := embedSplitVar (m := cnf.length) v
            let st : CPStep (n₁ + n₀ + cnf.length) := .axiomUpper w
            let tr1 := tr.push st rfl
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _,
              by dsimp only [tr1, BridgeTrace.push]; simp,
              by dsimp only [tr1, BridgeTrace.push]; simp, ?_⟩
            dsimp only [tr1]
            rw [tr.push_getD _ rfl]
            dsimp only [st, CPStep.ineq, embedCPLineq]
            congr 1
            funext u
            dsimp only [w, embedSplitVar]
            by_cases hu1 : u.val < n₁
            · by_cases hv0 : v.val < n₀
              · have hne : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                  decide_eq_false (fun h => by
                    have hv' := congrArg Fin.val h
                    dsimp only [splitVarY] at hv'; omega)
                have hne2 : (rightVar ⟨u.val, hu1⟩ == v) = false :=
                  decide_eq_false (fun h => by
                    have hv' := congrArg Fin.val h
                    dsimp only [rightVar] at hv'; omega)
                simp only [hv0, ↓reduceDIte, hu1, hne, hne2]
              · simp only [hv0, ↓reduceDIte, hu1]
                by_cases heq : u.val = v.val - n₀
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = true :=
                    decide_eq_true (Fin.ext (by dsimp only [splitVarX]; exact heq))
                  have h2 : (rightVar ⟨u.val, hu1⟩ == v) = true :=
                    decide_eq_true (Fin.ext (by dsimp only [rightVar]; omega))
                  simp only [h1, h2]
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => heq (by simpa [splitVarX] using congrArg Fin.val h))
                  have h2 : (rightVar ⟨u.val, hu1⟩ == v) = false :=
                    decide_eq_false (fun h => heq (by
                      have := congrArg Fin.val h; dsimp only [rightVar] at this; omega))
                  simp only [h1, h2]
            · by_cases hu2 : u.val < n₁ + n₀
              · by_cases hv0 : v.val < n₀
                · simp only [hv0, ↓reduceDIte, hu1, hu2]
                  by_cases heq : u.val - n₁ = v.val
                  · have h1 : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = true :=
                      decide_eq_true (Fin.ext (by dsimp only [splitVarY]; omega))
                    have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = true :=
                      decide_eq_true (Fin.ext (by dsimp only [leftVar]; exact heq))
                    simp only [h1, h2]
                  · have h1 : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                      decide_eq_false (fun h => heq (by
                        have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega))
                    have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = false :=
                      decide_eq_false (fun h => heq (by
                        have := congrArg Fin.val h; dsimp only [leftVar] at this; exact this))
                    simp only [h1, h2]
                · have h1 : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => by
                      have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega)
                  have h2 : (leftVar ⟨u.val - n₁, by omega⟩ == v) = false :=
                    decide_eq_false (fun h => by
                      have := congrArg Fin.val h; dsimp only [leftVar] at this; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, h1, h2]
              · by_cases hv0 : v.val < n₀
                · have hnot : (u == splitVarY n₁ n₀ cnf.length ⟨v.val, hv0⟩) = false :=
                    decide_eq_false (fun h => by
                      have hv' := congrArg Fin.val h; dsimp only [splitVarY] at hv'; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, hnot, Bool.false_eq_true, ↓reduceIte]
                · have hnot : (u == splitVarX n₁ n₀ cnf.length ⟨v.val - n₀, by omega⟩) = false :=
                    decide_eq_false (fun h => by
                      have hv' := congrArg Fin.val h; dsimp only [splitVarX] at hv'; omega)
                  simp only [hv0, ↓reduceDIte, hu1, hu2, hnot, Bool.false_eq_true, ↓reduceIte]
        | axiomClause c =>
            have hc_mem : c ∈ cnf := of_decide_eq_true hs_val
            obtain ⟨i, hi_eq⟩ := mem_cnf_exists_fin hc_mem
            obtain ⟨hlt, heq⟩ := hclauseMap i.val i.isLt
            refine ⟨tr, clauseMap.getD i.val 0, BridgeExtends.refl tr, Nat.le_succ _,
              Nat.lt_of_lt_of_le hlt hext.1, ?_⟩
            rw [hext.2 _ hlt, heq, hi_eq]
            rfl
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            have hi := hinv i hs_val.1
            have hj := hinv j hs_val.2
            let i' := stepMap.getD i 0
            let j' := stepMap.getD j 0
            have hi'_len : i' < (cpRun [] tr.steps).length := by
              rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hi.1
            have hj'_len : j' < (cpRun [] tr.steps).length := by
              rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hj.1
            have hadd_val : (CPStep.add i' j').isValid (bridgeSplitCNF cnf).toCNF
                (cpRun [] tr.steps) = true := by
              dsimp only [CPStep.isValid]
              rw [decide_eq_true hi'_len, decide_eq_true hj'_len]; rfl
            let tr1 := tr.push (.add i' j') hadd_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by rw [tr.push_len],
              by rw [tr.push_len]; exact Nat.lt_succ_self _, ?_⟩
            rw [tr.push_getD _ hadd_val]
            dsimp only [CPStep.ineq, CPLineq.add]
            rw [hi.2, hj.2]
            dsimp only [embedCPLineq]
            congr 1
            funext u
            split_ifs <;> rfl
        | scale k i =>
            have hi_lt : i < prev.length := of_decide_eq_true hs_val
            have hi := hinv i hi_lt
            let i' := stepMap.getD i 0
            have hi'_len : i' < (cpRun [] tr.steps).length := by
              rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hi.1
            have hsc_val : (CPStep.scale k i').isValid (bridgeSplitCNF cnf).toCNF
                (cpRun [] tr.steps) = true := decide_eq_true hi'_len
            let tr1 := tr.push (.scale k i') hsc_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by rw [tr.push_len],
              by rw [tr.push_len]; exact Nat.lt_succ_self _, ?_⟩
            rw [tr.push_getD _ hsc_val]
            dsimp only [CPStep.ineq, CPLineq.scale]
            rw [hi.2]
            dsimp only [embedCPLineq]
            congr 1
            funext u
            split_ifs <;> simp
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              beq_iff_eq] at hs_val
            have hi := hinv i hs_val.1.1
            let i' := stepMap.getD i 0
            have hi'_len : i' < (cpRun [] tr.steps).length := by
              rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hi.1
            have hdiv_all : (List.finRange (n₁ + n₀ + cnf.length)).all
                (fun w => ((cpRun [] tr.steps).getD i' (.zero _)).coeffs w % (d : Int) == 0) = true := by
              rw [List.all_eq_true]
              intro w _
              rw [hi.2, beq_iff_eq]
              dsimp only [embedCPLineq]
              split_ifs with h1 h2
              · exact hs_val.2 (rightVar ⟨w.val, h1⟩) (List.mem_finRange _)
              · exact hs_val.2 (leftVar ⟨w.val - n₁, by omega⟩) (List.mem_finRange _)
              · exact Int.zero_emod _
            have hdiv_val : (CPStep.div d i').isValid (bridgeSplitCNF cnf).toCNF
                (cpRun [] tr.steps) = true := by
              dsimp only [CPStep.isValid]
              rw [decide_eq_true hi'_len, decide_eq_true hs_val.1.2, hdiv_all]; rfl
            let tr1 := tr.push (.div d i') hdiv_val
            refine ⟨tr1, tr.steps.length, tr.push_extends _ _, by rw [tr.push_len],
              by rw [tr.push_len]; exact Nat.lt_succ_self _, ?_⟩
            rw [tr.push_getD _ hdiv_val]
            dsimp only [CPStep.ineq, CPLineq.div]
            rw [hi.2]
            dsimp only [embedCPLineq]
            congr 1
            funext u
            split_ifs <;> simp
      obtain ⟨tr1, idx1, hext1, hlen1, hidx1_lt, hidx1_eq⟩ := hstep
      let prev1 := prev ++ [s.ineq prev]
      let stepMap1 := stepMap ++ [idx1]
      have hinv1 : ∀ k < prev1.length,
          stepMap1.getD k 0 < tr1.steps.length ∧
          (cpRun [] tr1.steps).getD (stepMap1.getD k 0) (.zero _) =
            embedCPLineq (m := cnf.length) (prev1.getD k (.zero _)) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have hlt_m : k < stepMap.length := hlen ▸ hlt
          have h1 : stepMap1.getD k 0 = stepMap.getD k 0 := by
            dsimp only [stepMap1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_m, ← List.getD_eq_getElem?_getD]
          have h2 : prev1.getD k (.zero _) = prev.getD k (.zero _) := by
            dsimp only [prev1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          rw [h1, h2]
          obtain ⟨h_lt, h_eq⟩ := hinv k hlt
          exact ⟨Nat.lt_of_lt_of_le h_lt hext1.1, by rw [hext1.2 _ h_lt, h_eq]⟩
        · have heq : k = prev.length := by omega
          subst heq
          have hlast_m : stepMap1.getD prev.length 0 = idx1 := by
            dsimp only [stepMap1]; rw [← hlen]
            simp [List.getD_eq_getElem?_getD]
          have hlast_p : prev1.getD prev.length (.zero _) = s.ineq prev := by
            dsimp only [prev1]; simp [List.getD_eq_getElem?_getD]
          rw [hlast_m, hlast_p]
          exact ⟨hidx1_lt, hidx1_eq⟩
      obtain ⟨tr', stepMap', hext', hlen', hmlen', hinv'⟩ :=
        ih prev1 tr1 stepMap1 (BridgeExtends.trans hext hext1) (by simp [stepMap1, prev1, hlen])
          hinv1 hss_val
      refine ⟨tr', stepMap', BridgeExtends.trans hext1 hext', ?_, ?_, hinv'⟩
      · calc
          tr'.steps.length ≤ tr1.steps.length + ss.length := hlen'
          _ ≤ (tr.steps.length + 1) + ss.length := Nat.add_le_add_right hlen1 ss.length
          _ = tr.steps.length + (s :: ss).length := by
            rw [List.length_cons]
            omega
      · rw [hmlen']
        simp only [prev1, List.length_append, List.length_singleton, List.length_cons,
          List.length_nil, Nat.zero_add]
        exact (Nat.add_assoc _ _ _).trans (congrArg (prev.length + ·) (Nat.add_comm 1 ss.length))

/-- **Hrubeš–Pudlák (2017) Non-Split to Bridge-Split Lifting Theorem (`[propext, Quot.sound]`):**
Any Cutting Planes refutation `π : CPProof cnf` of a non-split `cnf : CNF (n₀ + n₁)` lifts
constructively to a Cutting Planes refutation `ρ : CPProof (bridgeSplitCNF cnf).toCNF` of size
`≤ π.size + 3 * cnf.length + 1`! -/
theorem cp_nonSplit_to_bridge_split {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (π : CPProof cnf) :
    ∃ ρ : CPProof (bridgeSplitCNF cnf).toCNF, ρ.size ≤ π.size + 3 * cnf.length + 1 := by
  obtain ⟨base, clauseMap, hbase_len, hcmap_len, hcmap⟩ :=
    deriveAllBridgeClauses cnf cnf.length (Nat.le_refl _)
  obtain ⟨tr', stepMap', hext', hlen', hmlen', hinv'⟩ :=
    cpSteps_lift_to_bridge cnf clauseMap hcmap_len base hcmap π.steps [] base []
      (BridgeExtends.refl base) rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) π.valid
  simp only [List.length_nil, Nat.zero_add] at hmlen'
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  obtain ⟨hidx_lt, hidx_eq⟩ := hinv' (π.steps.length - 1) hlast_lt
  let lastIdx := stepMap'.getD (π.steps.length - 1) 0
  have hsc_val : (CPStep.scale 1 lastIdx).isValid (bridgeSplitCNF cnf).toCNF
      (cpRun [] tr'.steps) = true := by
    dsimp only [CPStep.isValid]
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact decide_eq_true hidx_lt
  let trFin := tr'.push (.scale 1 lastIdx) hsc_val
  have hcontra : ((cpRun [] trFin.steps).getD (trFin.steps.length - 1) (.zero _)).isContradiction = true := by
    have hsub : trFin.steps.length - 1 = tr'.steps.length := by
      rw [tr'.push_len, Nat.add_sub_cancel]
    rw [hsub, tr'.push_getD _ hsc_val]
    dsimp only [CPStep.ineq, CPLineq.scale]
    change (CPLineq.scale 1 ((cpRun [] tr'.steps).getD lastIdx (.zero _))).isContradiction = true
    rw [hidx_eq]
    have hpi := π.last_contra
    dsimp only [CPLineq.isContradiction] at hpi ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpi ⊢
    refine ⟨fun w _ => ?_, ?_⟩
    · dsimp only [CPLineq.scale, embedCPLineq]
      rw [Int.natCast_one, Int.one_mul]
      split_ifs with h1 h2
      · exact hpi.1 _ (List.mem_finRange _)
      · exact hpi.1 _ (List.mem_finRange _)
      · rfl
    · dsimp only [CPLineq.scale, embedCPLineq]
      rw [Int.natCast_one, Int.one_mul]
      exact hpi.2
  refine ⟨{
    steps := trFin.steps
    valid := trFin.valid
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_contra := hcontra
  }, ?_⟩
  dsimp only [CPProof.size]
  rw [tr'.push_len]
  have hbase_le : base.steps.length ≤ 3 * cnf.length := by omega
  have hlen_le : tr'.steps.length ≤ base.steps.length + π.steps.length := hlen'
  omega

/-- **Hrubeš–Pudlák (2017) Theorem 8 (Monotone Real `X₀, X₁`-Unsatisfiability Certificates from
Cutting Planes):**
Every Cutting Planes refutation `π : CPProof cnf` of an arbitrary (non-split) `cnf : CNF (n₀ + n₁)`
constructively yields a monotone real `X₀, X₁`-unsatisfiability certificate
`C : MonotoneRealCircuit cnf.length` of size `≤ π.size + 3 * cnf.length + 2`. -/
theorem cp_extracts_monotone_real_unsat_certificate {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (π : CPProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.size ≤ π.size + 3 * cnf.length + 2 ∧
      IsRealUnsatCertificate cnf C := by
  obtain ⟨ρ, hρ⟩ := cp_nonSplit_to_bridge_split cnf π
  let S := bridgeSplitCNF cnf
  have hinterp := cp_extracts_monotone_real_interpolant S (bridgeSplitCNF_zPosOnlyInA cnf) ρ
  obtain ⟨hWF, hsz, hA, hB⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (bridgeSplitCNF_maxZLiterals_le_one cnf)
  rw [hmax1, Nat.one_mul] at hsz
  let C := extractCPRealInterpolant S ρ
  refine ⟨C, ?_, ?_⟩
  · change C.size ≤ ρ.size + 1 at hsz
    omega
  dsimp only [IsRealUnsatCertificate]
  rw [isRealGammaCertificate_iff_vecs]
  refine ⟨hWF, fun α₁ _ => hA (certVec1 cnf α₁) ⟨α₁, bridgeSplitCNF_evalA_certVec1 cnf α₁⟩,
    fun α₀ _ => hB (certVec0 cnf α₀) ⟨α₀, bridgeSplitCNF_evalB_certVec0 cnf α₀⟩⟩

/-! ## Section 3: Fan-In-2 Monotone Real Circuit Normalization (`TR17-048` / `IPL 2018` Context) -/

/-- Predicate checking that every gate in a `MonotoneRealCircuit n` is a binary gate
(matching the standard fan-in-2 monotone real circuit model of Pudlák 1997 and
Hrubeš–Pudlák *IPL* 2018 / `ECCC TR17-048`). -/
def AllBinaryMRC {n : Nat} (C : MonotoneRealCircuit n) : Prop :=
  ∀ g ∈ C.gates, ∃ (fn : ℚ → ℚ → ℚ)
    (hmono : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → fn a b ≤ fn a' b')
    (wL wR : MRCWire n), g = .binary fn hmono wL wR

/-- Normalize a single `MRCGate n` to a binary gate by padding unary gates `f(w)` with a dummy
second wire `.const 0` (`(a, _) ↦ f a`). -/
def normalizeGateToBinary {n : Nat} : MRCGate n → MRCGate n
  | .unary f hf w =>
      .binary (fun a _ => f a) (fun _ _ _ _ ha _ => hf _ _ ha) w (.const 0)
  | .binary g hg wL wR => .binary g hg wL wR

/-- Normalize a `MonotoneRealCircuit n` into an equivalent all-binary (`AllBinaryMRC`)
`MonotoneRealCircuit n` of identical gate count and identical evaluation on all assignments. -/
def normalizeToBinaryMRC {n : Nat} (C : MonotoneRealCircuit n) : MonotoneRealCircuit n :=
  { gates := C.gates.map normalizeGateToBinary
    output := C.output }

private theorem normalizeGateToBinary_valid {n bound : Nat} {g : MRCGate n}
    (hg : g.valid bound = true) : (normalizeGateToBinary g).valid bound = true := by
  cases g with
  | unary _ _ w =>
      dsimp only [normalizeGateToBinary, MRCGate.valid]
      dsimp only [MRCGate.valid] at hg
      rw [hg]; rfl
  | binary _ _ wL wR => exact hg

private theorem evalMRCGates_normalize {n : Nat} (x : Assignment n) :
    ∀ (gs : List (MRCGate n)) (acc : List ℚ),
      evalMRCGates x (gs.map normalizeGateToBinary) acc = evalMRCGates x gs acc := by
  intro gs
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
      intro acc
      have hgeval : (normalizeGateToBinary g).eval x acc = g.eval x acc := by
        cases g <;> rfl
      simp only [List.map_cons, evalMRCGates, hgeval, ih]

/-- **Binary-Gate Normalization (`[propext, Quot.sound]`):**
`normalizeToBinaryMRC C` preserves `size`, `WellFormed`, and exact rational evaluation `eval`
on every assignment, while satisfying `AllBinaryMRC`. -/
theorem normalizeToBinaryMRC_spec {n : Nat} (C : MonotoneRealCircuit n) :
    (normalizeToBinaryMRC C).size = C.size ∧
    AllBinaryMRC (normalizeToBinaryMRC C) ∧
    (C.WellFormed → (normalizeToBinaryMRC C).WellFormed) ∧
    (∀ x : Assignment n, (normalizeToBinaryMRC C).eval x = C.eval x) := by
  refine ⟨List.length_map _, fun g hg => ?_, fun hwf => ?_, fun x => ?_⟩
  · obtain ⟨g₀, _, hge⟩ := List.mem_map.mp hg
    subst hge
    cases g₀ with
    | unary f hf w => exact ⟨_, _, w, .const 0, rfl⟩
    | binary g₁ hg₁ wL wR => exact ⟨g₁, hg₁, wL, wR, rfl⟩
  · refine ⟨?_, fun i hi => ?_⟩
    · dsimp only [normalizeToBinaryMRC]; rw [List.length_map]; exact hwf.1
    · dsimp only [normalizeToBinaryMRC] at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact normalizeGateToBinary_valid (hwf.2 i hi)
  · dsimp only [normalizeToBinaryMRC, MonotoneRealCircuit.eval]
    rw [evalMRCGates_normalize]

end PNP.MonotoneUnsatCertificateCore
