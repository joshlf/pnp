/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDM13TamenessAndUnboundedInputCore
import PNP.VSBRMainTheorem
import PNP.MultDisjointCircuitEquivCore
import PNP.WeaklySkewAndABPEquivCore
import PNP.StrassenHomogenizationCore
import PNP.IdealProofSystemAndValiant

/-!
# CDM '13 `VP` Capture (`Proposition 7`, Repaired `Lemma 8`, & `Theorem 6`)

This module formalizes the complete `VP` characterization by tensor-contraction formulas from:

- Florent Capelli, Arnaud Durand, and Stefan Mengel, *The Arithmetic Complexity of Tensor
  Contractions*, *STACS 2013*, LIPIcs Vol. 20, pp. 365–376,
  `https://doi.org/10.4230/LIPIcs.STACS.2013.365` (journal version: *Theory of Computing Systems*
  58(4), pp. 506–527, 2016, `https://doi.org/10.1007/s00224-015-9630-8`),

uniformly over every commutative ring `[CommRing R]`.

## Core Components & Verified Errata Repairs

1. **`VSBR`-Backed Common-Tree Compilation (`Proposition 7`):**
   Compiles any `InVP R` family via `inVP_subset_inVPmd`, Strassen homogenization (`k = 0..D`),
   `VSBRMainTheorem.vsbr_log_depth_reduction`, and closed-form `(m, a)` tower padding `padDAG`
   into polynomial-size `ArithDAG`s whose parse trees all share `commonTree B h B` of exact
   polynomial node count `(B + 1) * (2 ^ (h + 1) - 1)`.
2. **Repaired `Lemma 8` & `Theorem 6` (With Formalized Counterexamples):**
   Constructs `lem8MatrixFormula` (`maxdim ≤ 3`, size `≤ 9 r^3 |T|`) with repaired
   duplicate-child `+`-gate multiplicity `M[a, i, j] = δ_{i,j} (1[u = a] + 1[w = a])` and
   repaired root selector `(e_out * F_root) * E` (`dim = 0` scalar). Formalizes both
   counterexamples to the published `E * F_root * E` and indicator-`M` definitions over every
   nontrivial commutative ring (including `ZMod 2`).
3. **Companion Reverse Compilation & Vector-Free Dichotomy (`PNP.CDM13VectorDichotomyCore`):**
   `Proposition 9`, `Corollary 10`, `Theorems 15, 17, 20`, `cdm13_vp_characterization`, sharpened
   `Proposition 18`, and `Theorem 19` (`InTensorVectorFree R P ↔ InVPws R P ↔ InVBP R P`) are
   completed in `PNP.CDM13VectorDichotomyCore`.
-/

set_option autoImplicit false

namespace PNP.CDM13VPCaptureCore

open scoped BigOperators
open PNP.CDM13TensorContractionCore
open PNP.CDM13TamenessAndUnboundedInputCore
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRMainTheorem
open PNP.MultDisjointCircuitEquivCore
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Tensor-Contraction Complexity Classes over Arbitrary `[CommRing R]` -/

/-- A scalar tensor formula `F` computes `P : PolyFamily R` at index `n` if it is well-formed,
has output dimension `0` (`F.dims = []`), and agrees with `P.evalHom` across all commutative
`R`-algebras. -/
def FormulaComputesPolyAt {R : Type} [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R)
    (n : Nat) (F : GenTensorFormula R (P.numVars n)) : Prop :=
  F.WellFormed = true ∧ F.dims = [] ∧
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
    F.evalScalar ι x = P.evalHom ι n x

/-- Polynomial families computed by polynomial-size standard `{*}`-formulas of `maxdim ≤ k`. -/
def InTensorStdMaxDim (R : Type) [CommRing R] (k : Nat)
    (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (cs ks : Nat),
    (∀ n, (F n).IsStdFormula = true) ∧
    (∀ n, (F n).maxdim ≤ k) ∧
    (∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks) ∧
    (∀ n, FormulaComputesPolyAt P n (F n))

/-- Polynomial families computed by polynomial-size standard `{*}`-formulas of `inputDim ≤ p`. -/
def InTensorStdInputDim (R : Type) [CommRing R] (p : Nat)
    (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (cs ks : Nat),
    (∀ n, (F n).IsStdFormula = true) ∧
    (∀ n, (F n).inputDim ≤ p) ∧
    (∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks) ∧
    (∀ n, FormulaComputesPolyAt P n (F n))

/-- Polynomial families computed by unrestricted polynomial-`repSize` standard `{*}`-formulas. -/
def InTensorStd (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (cs ks : Nat),
    (∀ n, (F n).IsStdFormula = true) ∧
    (∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks) ∧
    (∀ n, FormulaComputesPolyAt P n (F n))

/-- Polynomial families computed by unrestricted polynomial-`repSize` `{*_{i,j}}`-formulas. -/
def InTensorGen (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (cs ks : Nat),
    (∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks) ∧
    (∀ n, FormulaComputesPolyAt P n (F n))

/-- Polynomial families computed as a designated valid output entry `e_n` of a polynomial-size
vector-free `{*}`-formula (CDM '13 Section 5). -/
def InTensorVectorFree (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → GenTensorFormula R (P.numVars n)) (e : Nat → List Nat) (cs ks : Nat),
    (∀ n, (F n).IsVectorFree = true) ∧
    (∀ n, ValidIdx (F n).dims (e n)) ∧
    (∀ n, (F n).repSize ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      ((F n).eval ι x).entry (e n) = P.evalHom ι n x)

/-! ## Section 2: Shared `ArithDAG` Wire-Step Helpers & `Proposition 7` (`padDAG`) -/

/-- Characterize `ArithDAG.gatesValidFrom idx gs = true` pointwise across gate indices. -/
theorem gatesValidFrom_iff_all {R : Type} {v : Nat} :
    ∀ (gs : List (ArithGate R v)) (idx : Nat),
      ArithDAG.gatesValidFrom idx gs = true ↔
        ∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid (idx + k) = true
  | [], idx => by simp [ArithDAG.gatesValidFrom]
  | g :: gs, idx => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true, gatesValidFrom_iff_all gs (idx + 1)]
      constructor
      · rintro ⟨hg, hrest⟩ k hk
        cases k with
        | zero => simpa using hg
        | succ k' =>
            have h1 := hrest k' (Nat.lt_of_succ_lt_succ hk)
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h1
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.succ_pos _), fun k hk => ?_⟩
        have h1 := hall (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem foldl_snoc_getD_step {α β : Type} (step : List β → α → β) (d : β)
    (gs : List α) {k : Nat} (hk : k < gs.length) :
    let run (xs : List α) : List β := xs.foldl (fun vs g => vs ++ [step vs g]) []
    (run gs).getD k d = step (run (gs.take k)) (gs[k]'hk) ∧
    (∀ u < k, (run (gs.take k)).getD u d = (run gs).getD u d) := by
  have hlen : ∀ (xs : List α) (acc : List β),
      (xs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  have hext : ∀ (xs : List α) (acc : List β),
      ∃ ext, xs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext := by
    intro xs; induction xs with
    | nil => intro acc; exact ⟨[], by simp⟩
    | cons a xs ih =>
        intro acc; obtain ⟨ext, he⟩ := ih (acc ++ [step acc a])
        exact ⟨step acc a :: ext, by simpa [List.append_assoc] using he⟩
  have hpref : ∀ (xs ys : List α) {u : Nat}, u < xs.length →
      ((xs ++ ys).foldl (fun vs g => vs ++ [step vs g]) []).getD u d =
        (xs.foldl (fun vs g => vs ++ [step vs g]) []).getD u d := by
    intro xs ys u hu
    rw [List.foldl_append]
    obtain ⟨ext, he⟩ := hext ys _
    rw [he]
    have hl : (xs.foldl (fun vs g => vs ++ [step vs g]) []).length = xs.length := by
      rw [hlen]; simp
    rw [list_getD_eq_getElem _ _ (by rw [List.length_append, hl]; omega),
      List.getElem_append_left (by omega), ← list_getD_eq_getElem _ _ (by omega)]
  have htake : gs = (gs.take k ++ [gs[k]'hk]) ++ gs.drop (k + 1) := by
    have h1 := List.take_append_drop k gs
    have h2 : gs.drop k = gs[k]'hk :: gs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1; rw [List.append_assoc]; exact h1.symm
  have hlen_t : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  constructor
  · have h1 : (gs.foldl (fun vs g => vs ++ [step vs g]) []).getD k d =
        ((gs.take k ++ [gs[k]'hk]).foldl (fun vs g => vs ++ [step vs g]) []).getD k d := by
      conv_lhs => rw [htake]
      exact hpref (gs.take k ++ [gs[k]'hk]) (gs.drop (k + 1))
        (by rw [List.length_append, List.length_singleton, hlen_t]; omega)
    rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl : ((gs.take k).foldl (fun vs g => vs ++ [step vs g]) []).length = k := by
      rw [hlen, List.length_nil, Nat.zero_add, hlen_t]
    rw [list_getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hl]; omega),
      List.getElem_append_right (by omega)]
    simp [hl]
  · intro u hu
    conv_rhs => rw [show gs = gs.take k ++ gs.drop k from (List.take_append_drop k gs).symm]
    exact (hpref (gs.take k) (gs.drop k) (by rw [hlen_t]; exact hu)).symm

/-- Recursive step equation for `ArithDAG.evalWires` at any valid gate index `k`. -/
theorem evalWires_getD_eq_step {R S : Type} [CommSemiring R] [CommSemiring S] {v : Nat}
    (φ : R →+* S) (x : Fin v → S) (gs : List (ArithGate R v))
    (hval : ArithDAG.gatesValidFrom 0 gs = true) {k : Nat} (hk : k < gs.length) :
    (ArithDAG.evalWires φ x gs).getD k 0 =
      (gs[k]'hk).evalStep φ x (ArithDAG.evalWires φ x gs) := by
  obtain ⟨hstep, hleft⟩ := foldl_snoc_getD_step (fun vs g => g.evalStep φ x vs) 0 gs hk
  change (ArithDAG.evalWires φ x gs).getD k 0 =
    (gs[k]'hk).evalStep φ x (ArithDAG.evalWires φ x (gs.take k)) at hstep
  change ∀ u < k, (ArithDAG.evalWires φ x (gs.take k)).getD u 0 =
    (ArithDAG.evalWires φ x gs).getD u 0 at hleft
  rw [hstep]
  have hgv := (gatesValidFrom_iff_all gs 0).mp hval k hk
  rw [Nat.zero_add] at hgv
  cases hg : gs[k]'hk with
  | const _ | var _ => rfl
  | add u w | mul u w =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      simp only [ArithGate.evalStep, hleft u hgv.1, hleft w hgv.2]

private theorem multDepthWires_getD_eq_step {R : Type} {v : Nat}
    (gs : List (ArithGate R v)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {k : Nat} (hk : k < gs.length) :
    (multDepthWires gs).getD k 0 = arithGateMultDepthStep (multDepthWires gs) (gs[k]'hk) := by
  obtain ⟨hstep, hleft⟩ := foldl_snoc_getD_step arithGateMultDepthStep 0 gs hk
  change (multDepthWires gs).getD k 0 =
    arithGateMultDepthStep (multDepthWires (gs.take k)) (gs[k]'hk) at hstep
  change ∀ u < k, (multDepthWires (gs.take k)).getD u 0 = (multDepthWires gs).getD u 0 at hleft
  rw [hstep]
  have hgv := (gatesValidFrom_iff_all gs 0).mp hval k hk
  rw [Nat.zero_add] at hgv
  cases hg : gs[k]'hk with
  | const _ | var _ => rfl
  | add u w | mul u w =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      simp only [arithGateMultDepthStep, hleft u hgv.1, hleft w hgv.2]

private theorem binDepthWires_getD_eq_step {R : Type} {v : Nat}
    (gs : List (ArithGate R v)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {k : Nat} (hk : k < gs.length) :
    (binDepthWires gs).getD k 0 = arithGateBinDepthStep (binDepthWires gs) (gs[k]'hk) := by
  obtain ⟨hstep, hleft⟩ := foldl_snoc_getD_step arithGateBinDepthStep 0 gs hk
  change (binDepthWires gs).getD k 0 =
    arithGateBinDepthStep (binDepthWires (gs.take k)) (gs[k]'hk) at hstep
  change ∀ u < k, (binDepthWires (gs.take k)).getD u 0 = (binDepthWires gs).getD u 0 at hleft
  rw [hstep]
  have hgv := (gatesValidFrom_iff_all gs 0).mp hval k hk
  rw [Nat.zero_add] at hgv
  cases hg : gs[k]'hk with
  | const _ | var _ => rfl
  | add u w | mul u w =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      simp only [arithGateBinDepthStep, hleft u hgv.1, hleft w hgv.2]

/-- Every wire `k < C.gates.length` of a well-formed `ArithDAG` has binary depth `≤ k`. -/
theorem binDepthWires_le_idx {R : Type} {v : Nat} (C : ArithDAG R v) (hWF : C.WellFormed) :
    ∀ k < C.gates.length, (binDepthWires C.gates).getD k 0 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [binDepthWires_getD_eq_step C.gates hWF.1 hk]
      have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 k hk
      rw [Nat.zero_add] at hgv
      cases hg : C.gates[k]'hk with
      | const _ | var _ => simp [arithGateBinDepthStep]
      | add u w | mul u w =>
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have ihu := ih u hgv.1 (by omega)
          have ihw := ih w hgv.2 (by omega)
          simp only [arithGateBinDepthStep]; omega

/-- Skeleton of a parse tree for an `ArithDAG`:
`leaf` (input), `unary t` (`+`-gate with both children of shape `t`), `binary t₁ t₂` (`×`-gate). -/
inductive ParseTreeShape where
  | leaf : ParseTreeShape
  | unary : ParseTreeShape → ParseTreeShape
  | binary : ParseTreeShape → ParseTreeShape → ParseTreeShape
  deriving DecidableEq, Repr

/-- Number of nodes `|T|` of a `ParseTreeShape`. -/
def ParseTreeShape.size : ParseTreeShape → Nat
  | .leaf => 1
  | .unary t => t.size + 1
  | .binary t₁ t₂ => t₁.size + t₂.size + 1

/-- Uniform common parse tree `T_{m, a}` parameterized by additive budget `B`. -/
def commonTree (B : Nat) : Nat → Nat → ParseTreeShape
  | 0, 0 => .leaf
  | m + 1, 0 => .binary (commonTree B m B) (commonTree B m B)
  | m, a + 1 => .unary (commonTree B m a)

/-- Exact node count `(commonTree B m B).size = (B + 1) * (2 ^ (m + 1) - 1)`. -/
theorem commonTree_size_B (B : Nat) :
    ∀ m : Nat, (commonTree B m B).size = (B + 1) * (2 ^ (m + 1) - 1) := by
  have hadd : ∀ m a : Nat, (commonTree B m a).size = (commonTree B m 0).size + a := by
    intro m a; induction a with
    | zero => simp
    | succ a ih => simp [commonTree, ParseTreeShape.size, ih]; omega
  intro m; induction m with
  | zero => rw [hadd 0 B]; simp [commonTree, ParseTreeShape.size]; omega
  | succ m ih =>
      rw [hadd (m + 1) B]; simp only [commonTree, ParseTreeShape.size, ih]
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [h2]; ring

/-- Predicate asserting that every parse tree of `C : ArithDAG R v` rooted at `w` has shape `t`. -/
def HasShape {R : Type} {v : Nat} (C : ArithDAG R v) : Nat → ParseTreeShape → Prop
  | w, .leaf => (∃ c, C.gates[w]? = some (.const c)) ∨ (∃ i, C.gates[w]? = some (.var i))
  | w, .unary t₁ =>
      ∃ u₁ u₂, C.gates[w]? = some (.add u₁ u₂) ∧ HasShape C u₁ t₁ ∧ HasShape C u₂ t₁
  | w, .binary t₁ t₂ =>
      ∃ u₁ u₂, C.gates[w]? = some (.mul u₁ u₂) ∧ HasShape C u₁ t₁ ∧ HasShape C u₂ t₂

/-- Linear slot index `m * (B + 1) + a` in `[0, (h + 1) * (B + 1))`. -/
def padSlot (B m a : Nat) : Nat := m * (B + 1) + a

/-- Wire index in block `b` (`0` = zero tower, `1` = one tower, `u + 2` = tower for gate `u`). -/
def padWire (h B b m a : Nat) : Nat :=
  b * ((h + 1) * (B + 1)) + padSlot B m a

private def padGateAt {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v)
    (h B b s m a : Nat) : ArithGate R v :=
  if b = 0 then
    if a = 0 then
      if m = 0 then .const 0
      else .mul (padWire h B 0 (m - 1) B) (padWire h B 0 (m - 1) B)
    else .add (padWire h B 0 m (a - 1)) (padWire h B 0 m (a - 1))
  else if b = 1 then
    if a = 0 then
      if m = 0 then .const 1
      else .mul (padWire h B 1 (m - 1) B) (padWire h B 1 (m - 1) B)
    else .add (padWire h B 1 m (a - 1)) (padWire h B 0 m (a - 1))
  else
    let u := b - 2
    let m_u := (multDepthWires C.gates).getD u 0
    let b_u := (binDepthWires C.gates).getD u 0
    let g_u := C.gates.getD u (.const 0)
    let a_u := match g_u with | .mul _ _ => 0 | _ => b_u
    let s_u := padSlot B m_u a_u
    if ¬ (m_u ≤ h ∧ b_u ≤ B) ∨ s < s_u then
      if a = 0 then
        if m = 0 then .const 0
        else .mul (padWire h B 0 (m - 1) B) (padWire h B 0 (m - 1) B)
      else .add (padWire h B 0 m (a - 1)) (padWire h B 0 m (a - 1))
    else if s = s_u then
      match g_u with
      | .const c => .const c
      | .var i => .var i
      | .add x y => .add (padWire h B (x + 2) m (a - 1)) (padWire h B (y + 2) m (a - 1))
      | .mul x y => .mul (padWire h B (x + 2) (m - 1) B) (padWire h B (y + 2) (m - 1) B)
    else
      if a = 0 then .mul (padWire h B b (m - 1) B) (padWire h B 1 (m - 1) B)
      else .add (padWire h B b m (a - 1)) (padWire h B 0 m (a - 1))

/-- Single closed-form gate definition for the padded circuit `padDAG C h B` at wire `idx`. -/
def padGate {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v) (h B idx : Nat) :
    ArithGate R v :=
  let N := (h + 1) * (B + 1)
  let s := idx % N
  padGateAt C h B (idx / N) s (s / (B + 1)) (s % (B + 1))

/-- **Common-Tree Padding Compiler (`padDAG`):**
Pads any well-formed `ArithDAG R v` of multiplicative depth `≤ h` and binary depth `≤ B` into
an equivalent `ArithDAG R v` of size `(C.size + 2) * (h + 1) * (B + 1)` whose output wire has
parse-tree shape `commonTree B h B`. -/
def padDAG {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v) (h B : Nat) : ArithDAG R v :=
  let N := (h + 1) * (B + 1)
  { gates := (List.range ((C.size + 2) * N)).map (padGate C h B)
    output := padWire h B (C.output + 2) h B }

private theorem padWire_div_mod (h B b m a : Nat) (hm : m ≤ h) (ha : a ≤ B) :
    let N := (h + 1) * (B + 1)
    padWire h B b m a / N = b ∧
    padWire h B b m a % N = padSlot B m a ∧
    padSlot B m a < N ∧
    padSlot B m a / (B + 1) = m ∧
    padSlot B m a % (B + 1) = a := by
  have hB : 0 < B + 1 := Nat.succ_pos B
  have hslot_lt : padSlot B m a < (h + 1) * (B + 1) := by
    unfold padSlot
    have hmul : (m + 1) * (B + 1) ≤ (h + 1) * (B + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hN : 0 < (h + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos h) hB
  refine ⟨?_, ?_, hslot_lt, ?_, ?_⟩
  · unfold padWire
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hslot_lt, Nat.add_zero]
  · unfold padWire
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hslot_lt]
  · unfold padSlot
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.lt_succ_of_le ha), Nat.add_zero]
  · unfold padSlot
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]

private theorem slot_pred_mul (B s : Nat) (hm : s / (B + 1) ≠ 0) (ha : s % (B + 1) = 0) :
    padSlot B (s / (B + 1) - 1) B + 1 = s := by
  have hdiv := Nat.div_add_mod s (B + 1)
  unfold padSlot
  cases hm' : s / (B + 1) with
  | zero => exact absurd hm' hm
  | succ m' =>
      rw [hm', ha, Nat.add_zero] at hdiv
      simp only [Nat.add_sub_cancel]; nlinarith

/-- Complete specification of `padDAG`. -/
theorem padDAG_spec {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v) (hWF : C.WellFormed)
    (h B : Nat) (hh : arithDAGMultDepth C ≤ h) (hB : arithDAGBinaryDepth C ≤ B) :
    let P := padDAG C h B
    P.WellFormed ∧
    P.size = (C.size + 2) * ((h + 1) * (B + 1)) ∧
    HasShape P P.output (commonTree B h B) ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
      P.evalRing φ x = C.evalRing φ x := by
  unfold arithDAGMultDepth at hh; unfold arithDAGBinaryDepth at hB
  let N := (h + 1) * (B + 1)
  have hN_def : (h + 1) * (B + 1) = N := rfl
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos h) (Nat.succ_pos B)
  have hP_len : (padDAG C h B).gates.length = (C.size + 2) * N := by simp [padDAG, N]
  have hP_get : ∀ idx (hidx : idx < (C.size + 2) * N),
      (padDAG C h B).gates[idx]'(hP_len.symm ▸ hidx) = padGate C h B idx := fun idx _ => by
    simp [padDAG]
  have hP_get? : ∀ idx < (C.size + 2) * N,
      (padDAG C h B).gates[idx]? = some (padGate C h B idx) := fun idx hidx => by
    rw [List.getElem?_eq_getElem (by omega), hP_get idx hidx]
  have hslot_lt : ∀ m a, m ≤ h → a ≤ B → padSlot B m a < N := fun m a hm ha =>
    (padWire_div_mod h B 0 m a hm ha).2.2.1
  have hwire_lt : ∀ b m a, b < C.size + 2 → m ≤ h → a ≤ B →
      padWire h B b m a < (C.size + 2) * N := by
    intro b m a hb hm ha
    have hsl := hslot_lt m a hm ha
    have hmul : (b + 1) * N ≤ (C.size + 2) * N := Nat.mul_le_mul_right N hb
    rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [padWire, N] at hmul ⊢; omega
  have hval : ArithDAG.gatesValidFrom 0 (padDAG C h B).gates = true := by
    rw [gatesValidFrom_iff_all]; intro idx hidx
    have hidx' : idx < (C.size + 2) * N := hP_len ▸ hidx
    rw [Nat.zero_add, hP_get idx hidx']
    let b := idx / N; let s := idx % N; let m := s / (B + 1); let a := s % (B + 1)
    have hs_lt : s < N := Nat.mod_lt idx hN_pos
    have hb_lt : b < C.size + 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ha_le : a ≤ B := Nat.le_of_lt_succ (Nat.mod_lt s (Nat.succ_pos B))
    have hm_le : m ≤ h := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      simpa [N, Nat.mul_comm] using hs_lt))
    have hidx_eq : idx = b * N + s := by
      have := Nat.div_add_mod idx N; rw [Nat.mul_comm] at this; exact this.symm
    have hs_eq : s = padSlot B m a := by
      unfold padSlot; have := Nat.div_add_mod s (B + 1); rw [Nat.mul_comm] at this; exact this.symm
    change (padGateAt C h B b s m a).valid idx = true
    unfold padGateAt
    have hzero_gate :
        (if a = 0 then
          if m = 0 then (.const 0 : ArithGate R v)
          else .mul (padWire h B 0 (m - 1) B) (padWire h B 0 (m - 1) B)
        else .add (padWire h B 0 m (a - 1)) (padWire h B 0 m (a - 1))).valid idx = true := by
      by_cases ha0 : a = 0
      · by_cases hm0 : m = 0
        · simp [ha0, hm0, ArithGate.valid]
        · have hp := slot_pred_mul B s hm0 ha0
          simp [ha0, hm0, ArithGate.valid, padWire]; dsimp only [m, N] at hidx_eq hp ⊢; omega
      · simp [ha0, ArithGate.valid, padWire]; dsimp only [padSlot, N] at hs_eq hidx_eq ⊢; omega
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]; exact hzero_gate
    · simp only [hb0, ↓reduceIte]
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte]
        have hidx1 : idx = N + s := by rw [hidx_eq, hb1, Nat.one_mul]
        by_cases ha0 : a = 0
        · by_cases hm0 : m = 0
          · simp [ha0, hm0, ArithGate.valid]
          · have hp := slot_pred_mul B s hm0 ha0
            have hsl := hslot_lt (m - 1) B (by omega) (le_refl B)
            simp [ha0, hm0, ArithGate.valid, padWire]; dsimp only [m, N] at hidx1 hp hsl ⊢; omega
        · have hsl := hslot_lt m (a - 1) hm_le (by omega)
          simp [ha0, ArithGate.valid, padWire]; dsimp only [padSlot, N] at hs_eq hidx1 hsl ⊢; omega
      · simp only [hb1, ↓reduceIte]
        by_cases hcond : ¬ ((multDepthWires C.gates).getD (b - 2) 0 ≤ h ∧
            (binDepthWires C.gates).getD (b - 2) 0 ≤ B) ∨ s < padSlot B
              ((multDepthWires C.gates).getD (b - 2) 0)
              (match C.gates.getD (b - 2) (.const 0) with
                | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD (b - 2) 0)
        · simp only [hcond, ↓reduceIte]; exact hzero_gate
        · simp only [hcond, ↓reduceIte]
          by_cases hseq : s = padSlot B ((multDepthWires C.gates).getD (b - 2) 0)
              (match C.gates.getD (b - 2) (.const 0) with
                | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD (b - 2) 0)
          · simp only [hseq, ↓reduceIte]
            have hb_ge2 : 2 ≤ b :=
              match b, hb0, hb1 with
              | 0, h0, _ => absurd rfl h0
              | 1, _, h1 => absurd rfl h1
              | n + 2, _, _ => Nat.le_add_left 2 n
            have hu_lt : b - 2 < C.gates.length := by
              rcases Nat.exists_eq_add_of_le hb_ge2 with ⟨d, hd⟩
              have h1 : 2 + d < C.gates.length + 2 := hd ▸ hb_lt
              rw [hd]; omega
            have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 (b - 2) hu_lt
            rw [Nat.zero_add] at hgv; rw [list_getD_eq_getElem C.gates (.const 0) hu_lt]
            cases hg : C.gates[b - 2]'hu_lt with
            | const _ | var _ => rfl
            | add x y | mul x y =>
                simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv ⊢
                have hxm : (x + 2) * N + N ≤ b * N := by
                  have hxb : x + 2 + 1 ≤ b := by
                    rcases Nat.exists_eq_add_of_le hb_ge2 with ⟨d, hd⟩
                    have hx : x < b - 2 := hgv.1; rw [hd] at hx ⊢; omega
                  have := Nat.mul_le_mul_right N hxb
                  rw [Nat.add_mul, Nat.one_mul] at this; exact this
                have hym : (y + 2) * N + N ≤ b * N := by
                  have hyb : y + 2 + 1 ≤ b := by
                    rcases Nat.exists_eq_add_of_le hb_ge2 with ⟨d, hd⟩
                    have hy : y < b - 2 := hgv.2; rw [hd] at hy ⊢; omega
                  have := Nat.mul_le_mul_right N hyb
                  rw [Nat.add_mul, Nat.one_mul] at this; exact this
                have h1 := hslot_lt m (a - 1) hm_le (by omega)
                have h2 := hslot_lt (m - 1) B (by omega) (le_refl B)
                dsimp only [padWire, N] at hidx_eq hxm hym h1 h2 ⊢; omega
          · simp only [hseq, ↓reduceIte]
            have hb_ge2 : 2 ≤ b :=
              match b, hb0, hb1 with
              | 0, h0, _ => absurd rfl h0
              | 1, _, h1 => absurd rfl h1
              | n + 2, _, _ => Nat.le_add_left 2 n
            have h2N : 2 * N ≤ b * N := Nat.mul_le_mul_right N hb_ge2
            by_cases ha0 : a = 0
            · have hm_ne : m ≠ 0 := fun hm0_eq => by
                have : s = 0 := by rw [hs_eq, hm0_eq, ha0]; simp [padSlot]
                omega
              have hp := slot_pred_mul B s hm_ne ha0
              have hsl := hslot_lt (m - 1) B (by omega) (le_refl B)
              simp [ha0, ArithGate.valid, padWire]; dsimp only [m, N] at hidx_eq hp hsl h2N ⊢; omega
            · have hsl := hslot_lt m (a - 1) hm_le (by omega)
              simp [ha0, ArithGate.valid, padWire]; dsimp only [padSlot, N] at hs_eq hidx_eq hsl h2N ⊢; omega
  have hout_lt : (padDAG C h B).output < (padDAG C h B).gates.length := by
    rw [hP_len]
    exact hwire_lt (C.output + 2) h B (by unfold ArithDAG.size; exact Nat.add_lt_add_right hWF.2 2)
      (le_refl h) (le_refl B)
  have hshape : ∀ s < N, ∀ b < C.size + 2,
      HasShape (padDAG C h B) (b * N + s) (commonTree B (s / (B + 1)) (s % (B + 1))) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro hs b hb
        let m := s / (B + 1); let a := s % (B + 1)
        have ha_le : a ≤ B := Nat.le_of_lt_succ (Nat.mod_lt s (Nat.succ_pos B))
        have hm_le : m ≤ h := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
          simpa [N, Nat.mul_comm] using hs))
        have hs_eq : s = padSlot B m a := by
          unfold padSlot; have := Nat.div_add_mod s (B + 1); rw [Nat.mul_comm] at this; exact this.symm
        have hdm := padWire_div_mod h B b m a hm_le ha_le
        have hw_eq : padWire h B b m a = b * N + s := by unfold padWire; rw [← hs_eq]
        have hidx_lt : b * N + s < (C.size + 2) * N := by rw [← hw_eq]; exact hwire_lt b m a hb hm_le ha_le
        have hgate := hP_get? (b * N + s) hidx_lt
        have hdiv : (b * N + s) / N = b := by rw [← hw_eq]; exact hdm.1
        have hmod : (b * N + s) % N = s := by rw [← hw_eq, hs_eq]; exact hdm.2.1
        have hprev_a : ∀ ha0 : a ≠ 0, ∀ b' < C.size + 2,
            HasShape (padDAG C h B) (padWire h B b' m (a - 1)) (commonTree B m (a - 1)) := by
          intro ha0 b' hb'
          have hs' : padSlot B m (a - 1) < s := by rw [hs_eq]; unfold padSlot; omega
          have hdm' := padWire_div_mod h B b' m (a - 1) hm_le (by omega)
          have hih := ih (padSlot B m (a - 1)) hs' (by omega) b' hb'
          rwa [hdm'.2.2.2.1, hdm'.2.2.2.2] at hih
        have hprev_m : ∀ hm0 : m ≠ 0, a = 0 → ∀ b' < C.size + 2,
            HasShape (padDAG C h B) (padWire h B b' (m - 1) B) (commonTree B (m - 1) B) := by
          intro hm0 ha0 b' hb'
          have hs' : padSlot B (m - 1) B < s := by
            have hp := slot_pred_mul B s hm0 ha0; dsimp only [m] at hp ⊢; omega
          have hdm' := padWire_div_mod h B b' (m - 1) B (by omega) (le_refl B)
          have hih := ih (padSlot B (m - 1) B) hs' (by omega) b' hb'
          rwa [hdm'.2.2.2.1, hdm'.2.2.2.2] at hih
        have htree_a : ∀ ha0 : a ≠ 0, commonTree B m a = .unary (commonTree B m (a - 1)) := fun ha0 => by
          cases hca : a with | zero => exact absurd hca ha0 | succ a' => simp [commonTree]
        have htree_m : ∀ hm0 : m ≠ 0, a = 0 →
            commonTree B m a = .binary (commonTree B (m - 1) B) (commonTree B (m - 1) B) := fun hm0 ha0 => by
          rw [ha0]; cases hcm : m with | zero => exact absurd hcm hm0 | succ m' => simp [commonTree]
        have htree_0 : m = 0 → a = 0 → commonTree B m a = .leaf := fun hm0 ha0 => by
          rw [hm0, ha0]; simp [commonTree]
        have hgate' : (padDAG C h B).gates[b * N + s]? = some (padGate C h B (b * N + s)) := hgate
        unfold padGate at hgate'; dsimp only at hgate'
        simp only [hN_def, hdiv, hmod] at hgate'
        change (padDAG C h B).gates[b * N + s]? = some (padGateAt C h B b s m a) at hgate'
        unfold padGateAt at hgate'
        have hzero_sh : ∀ w : Nat,
            (padDAG C h B).gates[w]? = some
              (if a = 0 then
                if m = 0 then (.const 0 : ArithGate R v)
                else .mul (padWire h B 0 (m - 1) B) (padWire h B 0 (m - 1) B)
              else .add (padWire h B 0 m (a - 1)) (padWire h B 0 m (a - 1))) →
            HasShape (padDAG C h B) w (commonTree B m a) := fun w hg0 => by
          by_cases ha0 : a = 0
          · by_cases hm0 : m = 0
            · simp only [ha0, hm0, ↓reduceIte] at hg0
              rw [htree_0 hm0 ha0]; exact Or.inl ⟨0, hg0⟩
            · simp only [ha0, hm0, ↓reduceIte] at hg0
              rw [htree_m hm0 ha0]
              exact ⟨_, _, hg0, hprev_m hm0 ha0 0 (by omega), hprev_m hm0 ha0 0 (by omega)⟩
          · simp only [ha0, ↓reduceIte] at hg0
            rw [htree_a ha0]
            exact ⟨_, _, hg0, hprev_a ha0 0 (by omega), hprev_a ha0 0 (by omega)⟩
        by_cases hb0 : b = 0
        · simp only [hb0, ↓reduceIte] at hgate' ⊢; exact hzero_sh _ hgate'
        · simp only [hb0, ↓reduceIte] at hgate'
          by_cases hb1 : b = 1
          · simp only [hb1, ↓reduceIte] at hgate' ⊢
            by_cases ha0 : a = 0
            · by_cases hm0 : m = 0
              · simp only [ha0, hm0, ↓reduceIte] at hgate'
                rw [htree_0 hm0 ha0]; exact Or.inl ⟨1, hgate'⟩
              · simp only [ha0, hm0, ↓reduceIte] at hgate'
                rw [htree_m hm0 ha0]
                exact ⟨_, _, hgate', hprev_m hm0 ha0 1 (by omega), hprev_m hm0 ha0 1 (by omega)⟩
            · simp only [ha0, ↓reduceIte] at hgate'
              rw [htree_a ha0]
              exact ⟨_, _, hgate', hprev_a ha0 1 (by omega), hprev_a ha0 0 (by omega)⟩
          · simp only [hb1, ↓reduceIte] at hgate'
            by_cases hcond : ¬ ((multDepthWires C.gates).getD (b - 2) 0 ≤ h ∧
                (binDepthWires C.gates).getD (b - 2) 0 ≤ B) ∨ s < padSlot B
                  ((multDepthWires C.gates).getD (b - 2) 0)
                  (match C.gates.getD (b - 2) (.const 0) with
                    | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD (b - 2) 0)
            · simp only [hcond, ↓reduceIte] at hgate'; exact hzero_sh _ hgate'
            · simp only [hcond, ↓reduceIte] at hgate'
              by_cases hseq : s = padSlot B ((multDepthWires C.gates).getD (b - 2) 0)
                  (match C.gates.getD (b - 2) (.const 0) with
                    | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD (b - 2) 0)
              · have hite : ∀ {α : Type} (c : Prop) [Decidable c] (t e : α), c →
                    (if c then t else e) = t := fun _ _ _ _ hc => by split_ifs; rfl
                rw [hite _ _ _ hseq] at hgate'
                have hu_lt : b - 2 < C.gates.length := by unfold ArithDAG.size at hb; omega
                have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 (b - 2) hu_lt
                rw [Nat.zero_add] at hgv
                have hmu_eq := multDepthWires_getD_eq_step C.gates hWF.1 hu_lt
                have hbu_eq := binDepthWires_getD_eq_step C.gates hWF.1 hu_lt
                have hrange : (multDepthWires C.gates).getD (b - 2) 0 ≤ h ∧
                    (binDepthWires C.gates).getD (b - 2) 0 ≤ B := by
                  by_contra hc; exact hcond (Or.inl hc)
                rw [list_getD_eq_getElem C.gates (.const 0) hu_lt] at hgate' hseq
                cases hg : C.gates[b - 2]'hu_lt with
                | const c =>
                    rw [hg] at hgate' hseq hmu_eq hbu_eq
                    simp only [arithGateMultDepthStep, arithGateBinDepthStep] at hmu_eq hbu_eq
                    have hs0 : s = 0 := by rw [hseq, hmu_eq, hbu_eq]; simp [padSlot]
                    rw [htree_0 (by dsimp only [m]; rw [hs0]; simp) (by dsimp only [a]; rw [hs0]; simp)]
                    exact Or.inl ⟨c, hgate'⟩
                | var i =>
                    rw [hg] at hgate' hseq hmu_eq hbu_eq
                    simp only [arithGateMultDepthStep, arithGateBinDepthStep] at hmu_eq hbu_eq
                    have hs0 : s = 0 := by rw [hseq, hmu_eq, hbu_eq]; simp [padSlot]
                    rw [htree_0 (by dsimp only [m]; rw [hs0]; simp) (by dsimp only [a]; rw [hs0]; simp)]
                    exact Or.inr ⟨i, hgate'⟩
                | add x y =>
                    rw [hg] at hgate' hseq hmu_eq hbu_eq
                    simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
                    have hdm_u := padWire_div_mod h B 0 ((multDepthWires C.gates).getD (b - 2) 0)
                      ((binDepthWires C.gates).getD (b - 2) 0) hrange.1 hrange.2
                    have ha_eq : a = (binDepthWires C.gates).getD (b - 2) 0 := by
                      dsimp only [a]; rw [hseq]; exact hdm_u.2.2.2.2
                    have ha_pos : a ≠ 0 := by rw [ha_eq, hbu_eq]; simp [arithGateBinDepthStep]
                    rw [htree_a ha_pos]
                    exact ⟨_, _, hgate', hprev_a ha_pos (x + 2) (by unfold ArithDAG.size; omega),
                      hprev_a ha_pos (y + 2) (by unfold ArithDAG.size; omega)⟩
                | mul x y =>
                    rw [hg] at hgate' hseq hmu_eq hbu_eq
                    simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
                    have hdm_u := padWire_div_mod h B 0 ((multDepthWires C.gates).getD (b - 2) 0) 0
                      hrange.1 (Nat.zero_le B)
                    have hm_eq : m = (multDepthWires C.gates).getD (b - 2) 0 := by
                      dsimp only [m]; rw [hseq]; exact hdm_u.2.2.2.1
                    have ha_eq : a = 0 := by dsimp only [a]; rw [hseq]; exact hdm_u.2.2.2.2
                    have hm_pos : m ≠ 0 := by rw [hm_eq, hmu_eq]; simp [arithGateMultDepthStep]
                    rw [htree_m hm_pos ha_eq]
                    exact ⟨_, _, hgate', hprev_m hm_pos ha_eq (x + 2) (by unfold ArithDAG.size; omega),
                      hprev_m hm_pos ha_eq (y + 2) (by unfold ArithDAG.size; omega)⟩
              · simp only [hseq, ↓reduceIte] at hgate'
                by_cases ha0 : a = 0
                · simp only [ha0, ↓reduceIte] at hgate'
                  have hm_pos : m ≠ 0 := fun hm0_eq => by
                    have : s = 0 := by rw [hs_eq, hm0_eq, ha0]; simp [padSlot]
                    omega
                  rw [htree_m hm_pos ha0]
                  exact ⟨_, _, hgate', hprev_m hm_pos ha0 b hb, hprev_m hm_pos ha0 1 (by omega)⟩
                · simp only [ha0, ↓reduceIte] at hgate'
                  rw [htree_a ha0]
                  exact ⟨_, _, hgate', hprev_a ha0 b hb, hprev_a ha0 0 (by omega)⟩
  refine ⟨⟨hval, hout_lt⟩, hP_len, ?_, ?_⟩
  · have hdm := padWire_div_mod h B (C.output + 2) h B (le_refl h) (le_refl B)
    have hs := hshape (padSlot B h B) hdm.2.2.1 (C.output + 2)
      (by unfold ArithDAG.size; exact Nat.add_lt_add_right hWF.2 2)
    rwa [hdm.2.2.2.1, hdm.2.2.2.2] at hs
  · intro S _ φ x
    have hzero : ∀ s < N, (ArithDAG.evalWires φ x (padDAG C h B).gates).getD s 0 = 0 := by
      intro s; induction s using Nat.strong_induction_on with
      | h s ih =>
          intro hs
          let m := s / (B + 1); let a := s % (B + 1)
          have hs_eq : s = padSlot B m a := by
            unfold padSlot; have := Nat.div_add_mod s (B + 1); rw [Nat.mul_comm] at this; exact this.symm
          have hlt : s < (padDAG C h B).gates.length := by
            rw [hP_len]; exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left N (by omega))
          rw [evalWires_getD_eq_step φ x _ hval hlt, hP_get s (hP_len ▸ hlt)]
          unfold padGate; dsimp only
          simp only [hN_def, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]
          change (padGateAt C h B 0 s m a).evalStep φ x _ = 0
          unfold padGateAt; simp only [↓reduceIte]
          split_ifs with ha0 hm0
          · simp [ArithGate.evalStep]
          · have hs' := slot_pred_mul B s hm0 ha0
            have hlt1 : padSlot B (m - 1) B < s := by dsimp only [m] at hs' ⊢; omega
            simp only [ArithGate.evalStep, padWire, Nat.zero_mul, Nat.zero_add,
              ih (padSlot B (m - 1) B) hlt1 (by omega), mul_zero]
          · have hs' : padSlot B m (a - 1) < s := by rw [hs_eq]; unfold padSlot; omega
            simp only [ArithGate.evalStep, padWire, Nat.zero_mul, Nat.zero_add,
              ih (padSlot B m (a - 1)) hs' (by omega), add_zero]
    have hone : ∀ s < N, (ArithDAG.evalWires φ x (padDAG C h B).gates).getD (N + s) 0 = 1 := by
      intro s; induction s using Nat.strong_induction_on with
      | h s ih =>
          intro hs
          let m := s / (B + 1); let a := s % (B + 1)
          have hs_eq : s = padSlot B m a := by
            unfold padSlot; have := Nat.div_add_mod s (B + 1); rw [Nat.mul_comm] at this; exact this.symm
          have hlt : N + s < (padDAG C h B).gates.length := by
            rw [hP_len]; have : 2 * N ≤ (C.size + 2) * N := Nat.mul_le_mul_right N (by omega); omega
          rw [evalWires_getD_eq_step φ x _ hval hlt, hP_get (N + s) (hP_len ▸ hlt)]
          have hdiv1 : (N + s) / N = 1 := by
            rw [show N + s = N * 1 + s by ring, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hs, Nat.add_zero]
          have hmod1 : (N + s) % N = s := by
            rw [show N + s = N * 1 + s by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
          unfold padGate; dsimp only; simp only [hN_def, hdiv1, hmod1]
          change (padGateAt C h B 1 s m a).evalStep φ x _ = 1
          unfold padGateAt; simp only [Nat.one_ne_zero, ↓reduceIte]
          split_ifs with ha0 hm0
          · simp [ArithGate.evalStep]
          · have hs' := slot_pred_mul B s hm0 ha0
            have hlt1 : padSlot B (m - 1) B < s := by dsimp only [m] at hs' ⊢; omega
            simp only [ArithGate.evalStep, padWire, Nat.one_mul, hN_def,
              ih (padSlot B (m - 1) B) hlt1 (by omega), mul_one]
          · have hs' : padSlot B m (a - 1) < s := by rw [hs_eq]; unfold padSlot; omega
            simp only [ArithGate.evalStep, padWire, Nat.one_mul, Nat.zero_mul, Nat.zero_add, hN_def,
              ih (padSlot B m (a - 1)) hs' (by omega), hzero (padSlot B m (a - 1)) (by omega), add_zero]
    have hu_ev : ∀ u < C.gates.length,
        (multDepthWires C.gates).getD u 0 ≤ h → (binDepthWires C.gates).getD u 0 ≤ B →
        ∀ s < N,
          padSlot B ((multDepthWires C.gates).getD u 0)
            (match C.gates.getD u (.const 0) with
              | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD u 0) ≤ s →
          (ArithDAG.evalWires φ x (padDAG C h B).gates).getD ((u + 2) * N + s) 0 =
            (ArithDAG.evalWires φ x C.gates).getD u 0 := by
      intro u; induction u using Nat.strong_induction_on with
      | h u ihu =>
          intro hu hmu hbu s; induction s using Nat.strong_induction_on with
          | h s ihs =>
              intro hs hsge
              let m := s / (B + 1); let a := s % (B + 1)
              have ha_le : a ≤ B := Nat.le_of_lt_succ (Nat.mod_lt s (Nat.succ_pos B))
              have hm_le : m ≤ h := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
                simpa [N, Nat.mul_comm] using hs))
              have hs_eq : s = padSlot B m a := by
                unfold padSlot; have := Nat.div_add_mod s (B + 1); rw [Nat.mul_comm] at this; exact this.symm
              have hlt : (u + 2) * N + s < (padDAG C h B).gates.length := by
                rw [hP_len]
                have := Nat.mul_le_mul_right N (show (u + 2) + 1 ≤ C.size + 2 by unfold ArithDAG.size; omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              rw [evalWires_getD_eq_step φ x _ hval hlt, hP_get ((u + 2) * N + s) (hP_len ▸ hlt)]
              have hdivu : ((u + 2) * N + s) / N = u + 2 := by
                rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hs, Nat.add_zero]
              have hmodu : ((u + 2) * N + s) % N = s := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
              set s_u := padSlot B ((multDepthWires C.gates).getD u 0)
                (match C.gates.getD u (.const 0) with
                  | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD u 0)
              have hnot_cond : ¬ (¬ ((multDepthWires C.gates).getD u 0 ≤ h ∧
                  (binDepthWires C.gates).getD u 0 ≤ B) ∨ s < s_u) := by omega
              have hne0 : u + 2 ≠ 0 := by omega
              have hne1 : u + 2 ≠ 1 := by omega
              have hsub2 : u + 2 - 2 = u := by omega
              have hs_u_def : padSlot B ((multDepthWires C.gates).getD u 0)
                (match C.gates.getD u (.const 0) with
                  | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD u 0) = s_u := rfl
              unfold padGate; dsimp only; simp only [hN_def, hdivu, hmodu]
              change (padGateAt C h B (u + 2) s m a).evalStep φ x _ = _
              unfold padGateAt; dsimp only
              simp only [hne0, hne1, ↓reduceIte, hsub2, hs_u_def, hnot_cond]
              split_ifs with hseq ha0
              · rw [evalWires_getD_eq_step φ x C.gates hWF.1 hu]
                have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 u hu
                rw [Nat.zero_add] at hgv
                have hmu_st := multDepthWires_getD_eq_step C.gates hWF.1 hu
                have hbu_st := binDepthWires_getD_eq_step C.gates hWF.1 hu
                rw [list_getD_eq_getElem C.gates (.const 0) hu]
                cases hg : C.gates[u]'hu with
                | const c => rfl
                | var i => rfl
                | add p q =>
                    simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
                    rw [hg] at hmu_st hbu_st
                    simp only [arithGateMultDepthStep, arithGateBinDepthStep] at hmu_st hbu_st
                    have hdm_u := padWire_div_mod h B 0 ((multDepthWires C.gates).getD u 0)
                      ((binDepthWires C.gates).getD u 0) hmu hbu
                    have hs_u_eq : s_u = padSlot B ((multDepthWires C.gates).getD u 0)
                        ((binDepthWires C.gates).getD u 0) := by
                      dsimp only [s_u]; rw [list_getD_eq_getElem C.gates (.const 0) hu, hg]
                    have hm_eq : m = (multDepthWires C.gates).getD u 0 := by
                      dsimp only [m]; rw [hseq, hs_u_eq]; exact hdm_u.2.2.2.1
                    have ha_eq : a = (binDepthWires C.gates).getD u 0 := by
                      dsimp only [a]; rw [hseq, hs_u_eq]; exact hdm_u.2.2.2.2
                    have hslot_le_c : ∀ w, (multDepthWires C.gates).getD w 0 ≤ m →
                        (binDepthWires C.gates).getD w 0 ≤ a - 1 →
                        padSlot B ((multDepthWires C.gates).getD w 0)
                          (match C.gates.getD w (.const 0) with
                            | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD w 0) ≤
                          padSlot B m (a - 1) := by
                      intro w hmw hbw
                      have hab : a - 1 ≤ B := le_trans (Nat.sub_le a 1) ha_le
                      have ha_w : (match C.gates.getD w (.const 0) with
                          | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD w 0) ≤ a - 1 := by
                        cases C.gates.getD w (.const 0) <;> first | exact Nat.zero_le _ | exact hbw
                      unfold padSlot
                      rcases Nat.eq_or_lt_of_le hmw with heq | hltm
                      · rw [heq]; exact Nat.add_le_add_left ha_w _
                      · have hmul := Nat.mul_le_mul_right (B + 1) hltm
                        rw [Nat.succ_mul] at hmul
                        have ha_B : (match C.gates.getD w (.const 0) with
                            | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD w 0) ≤ B :=
                          le_trans ha_w hab
                        omega
                    have ha_pos_u : 1 ≤ a := by rw [ha_eq, hbu_st]; omega
                    have hp_ev := ihu p hgv.1 (by omega) (by omega) (by omega)
                      (padSlot B m (a - 1)) (hslot_lt m (a - 1) hm_le (le_trans (Nat.sub_le a 1) ha_le))
                      (hslot_le_c p (by omega) (by omega))
                    have hq_ev := ihu q hgv.2 (by omega) (by omega) (by omega)
                      (padSlot B m (a - 1)) (hslot_lt m (a - 1) hm_le (le_trans (Nat.sub_le a 1) ha_le))
                      (hslot_le_c q (by omega) (by omega))
                    simp only [ArithGate.evalStep, padWire, hN_def, hp_ev, hq_ev]
                | mul p q =>
                    simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
                    rw [hg] at hmu_st hbu_st
                    simp only [arithGateMultDepthStep, arithGateBinDepthStep] at hmu_st hbu_st
                    have hdm_u := padWire_div_mod h B 0 ((multDepthWires C.gates).getD u 0) 0
                      hmu (Nat.zero_le B)
                    have hs_u_eq : s_u = padSlot B ((multDepthWires C.gates).getD u 0) 0 := by
                      dsimp only [s_u]; rw [list_getD_eq_getElem C.gates (.const 0) hu, hg]
                    have hm_eq : m = (multDepthWires C.gates).getD u 0 := by
                      dsimp only [m]; rw [hseq, hs_u_eq]; exact hdm_u.2.2.2.1
                    have hslot_le_c : ∀ w, (multDepthWires C.gates).getD w 0 ≤ m - 1 →
                        (binDepthWires C.gates).getD w 0 ≤ B →
                        padSlot B ((multDepthWires C.gates).getD w 0)
                          (match C.gates.getD w (.const 0) with
                            | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD w 0) ≤
                          padSlot B (m - 1) B := by
                      intro w hmw hbw
                      have ha_w : (match C.gates.getD w (.const 0) with
                          | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD w 0) ≤ B := by
                        cases C.gates.getD w (.const 0) <;> first | exact Nat.zero_le _ | exact hbw
                      unfold padSlot; have := Nat.mul_le_mul_right (B + 1) hmw; omega
                    have hp_ev := ihu p hgv.1 (by omega) (by omega) (by omega)
                      (padSlot B (m - 1) B) (hslot_lt (m - 1) B (by omega) (le_refl B))
                      (hslot_le_c p (by omega) (by omega))
                    have hq_ev := ihu q hgv.2 (by omega) (by omega) (by omega)
                      (padSlot B (m - 1) B) (hslot_lt (m - 1) B (by omega) (le_refl B))
                      (hslot_le_c q (by omega) (by omega))
                    simp only [ArithGate.evalStep, padWire, hN_def, hp_ev, hq_ev]
              · have hm_pos : m ≠ 0 := fun hm0_eq => by
                  have : s = 0 := by rw [hs_eq, hm0_eq, ha0]; simp [padSlot]
                  omega
                have hs_prev := slot_pred_mul B s hm_pos ha0
                change padSlot B (m - 1) B + 1 = s at hs_prev
                have hih := ihs (padSlot B (m - 1) B) (by omega) (by omega) (by omega)
                have h1 := hone (padSlot B (m - 1) B) (by omega)
                simp only [ArithGate.evalStep, padWire, hN_def, Nat.one_mul, hih, h1, mul_one]
              · have hs_prev : padSlot B m (a - 1) + 1 = s := by rw [hs_eq]; unfold padSlot; omega
                have hih := ihs (padSlot B m (a - 1)) (by omega) (by omega) (by omega)
                have h0 := hzero (padSlot B m (a - 1)) (by omega)
                simp only [ArithGate.evalStep, padWire, hN_def, Nat.zero_mul, Nat.zero_add, hih, h0, add_zero]
    have hdm := padWire_div_mod h B (C.output + 2) h B (le_refl h) (le_refl B)
    have hsu_le : padSlot B ((multDepthWires C.gates).getD C.output 0)
        (match C.gates.getD C.output (.const 0) with
          | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD C.output 0) ≤ padSlot B h B := by
      have ha_o : (match C.gates.getD C.output (.const 0) with
          | .mul _ _ => 0 | _ => (binDepthWires C.gates).getD C.output 0) ≤ B := by
        cases C.gates.getD C.output (.const 0) <;> first | exact Nat.zero_le B | exact hB
      unfold padSlot; have := Nat.mul_le_mul_right (B + 1) hh; omega
    exact hu_ev C.output hWF.2 hh hB (padSlot B h B) hdm.2.2.1 hsu_le

/-- Power-of-two upper bound `2 ^ ceilLog2 d ≤ 2 * (d + 1)`. -/
theorem two_pow_ceilLog2_le (d : Nat) : 2 ^ ceilLog2 d ≤ 2 * (d + 1) := by
  unfold ceilLog2
  split_ifs with h
  · simp; omega
  · have hlog : 2 ^ Nat.log 2 (d - 1) ≤ d - 1 := Nat.pow_log_le_self 2 (by omega)
    rw [Nat.pow_succ]; omega

/-- Combine a list of well-formed `ArithDAG`s into a single well-formed `ArithDAG` computing their
sum without increasing multiplicative depth. -/
def sumWellFormedDAGs {R : Type} [Zero R] {v : Nat} : List (ArithDAG R v) → ArithDAG R v
  | [] => ⟨[.const 0], 0⟩
  | [d] => d
  | d :: ds => appendSumDAG d (sumWellFormedDAGs ds)

private theorem arithDAG_evalRing_of_toMvPoly_eq' {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} {n : Nat} (D : ArithDAG R (P.numVars n))
    (h : D.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X) :
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
      D.evalRing ι x = P.evalHom ι n x := by
  intro S _ ι x
  have h1 := D.map_evalRing (MvPolynomial.eval₂Hom ι x) MvPolynomial.C MvPolynomial.X
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by ext r; simp
  have hx : ⇑(MvPolynomial.eval₂Hom ι x) ∘ MvPolynomial.X = x := by funext i; simp
  have hx' : (fun i => MvPolynomial.eval₂Hom ι x (MvPolynomial.X i)) = x := by funext i; simp
  have hD : (MvPolynomial.eval₂Hom ι x) D.toMvPoly = D.evalRing ι x := by
    dsimp only [ArithDAG.toMvPoly]; rw [h1, hc, hx]
  have h2 := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
  rw [hc, hx'] at h2; rw [← hD, h, ← h2]

private theorem appendSumDAG_wf_depth {R : Type} [CommRing R] {v : Nat}
    (d₁ d₂ : ArithDAG R v) (h1 : d₁.WellFormed) (h2 : d₂.WellFormed) :
    (appendSumDAG d₁ d₂).WellFormed ∧
    (appendSumDAG d₁ d₂).size = d₁.size + d₂.size + 1 ∧
    arithDAGMultDepth (appendSumDAG d₁ d₂) = max (arithDAGMultDepth d₁) (arithDAGMultDepth d₂) ∧
    (appendSumDAG d₁ d₂).toMvPoly = d₁.toMvPoly + d₂.toMvPoly := by
  let off := d₁.gates.length
  let sh := d₂.gates.map (shiftArithGate off)
  let top : ArithGate R v := .add d₁.output (off + d₂.output)
  let total := (d₁.gates ++ sh) ++ [top]
  have hsh_len : sh.length = d₂.gates.length := List.length_map _
  have htot_len : total.length = off + d₂.gates.length + 1 := by
    rw [List.length_append, List.length_singleton, List.length_append, hsh_len]
  have hval : ArithDAG.gatesValidFrom 0 total = true := by
    rw [gatesValidFrom_iff_all]; intro k hk; rw [Nat.zero_add]
    by_cases hk1 : k < off
    · have hget : total[k]'hk = d₁.gates[k]'hk1 := by
        simp only [total]
        rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hk1]
      rw [hget]; simpa using (gatesValidFrom_iff_all d₁.gates 0).mp h1.1 k hk1
    · by_cases hk2 : k < off + d₂.gates.length
      · have hj : k - off < d₂.gates.length := by omega
        have hget : total[k]'hk = shiftArithGate off (d₂.gates[k - off]'hj) := by
          simp only [total]
          rw [List.getElem_append_left (by rw [List.length_append, hsh_len]; omega),
            List.getElem_append_right (by omega)]; simp [sh, off]
        rw [hget]
        have hgv2 := (gatesValidFrom_iff_all d₂.gates 0).mp h2.1 (k - off) hj
        rw [Nat.zero_add] at hgv2
        cases hg : d₂.gates[k - off]'hj with
        | const _ | var _ => rfl
        | add a b | mul a b =>
            simp only [shiftArithGate, ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv2 ⊢
            omega
      · have hkeq : k = off + d₂.gates.length := by omega
        have hget : total[k]'hk = top := by
          simp only [total]
          rw [List.getElem_append_right (by rw [List.length_append, hsh_len]; omega)]
          simp [hkeq, hsh_len, off]
        rw [hget]; simp only [top, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        have ho1 := h1.2; have ho2 := h2.2; omega
  have hwf : (appendSumDAG d₁ d₂).WellFormed := ⟨hval, by change off + d₂.gates.length < total.length; omega⟩
  have hmd1 : ∀ k < off, (multDepthWires total).getD k 0 = (multDepthWires d₁.gates).getD k 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk; have hkt : k < total.length := by omega
        have hget : total[k]'hkt = d₁.gates[k]'hk := by
          simp only [total]
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hk]
        rw [multDepthWires_getD_eq_step total hval hkt, multDepthWires_getD_eq_step d₁.gates h1.1 hk, hget]
        have hgv := (gatesValidFrom_iff_all d₁.gates 0).mp h1.1 k hk; rw [Nat.zero_add] at hgv
        cases hg : d₁.gates[k]'hk with
        | const _ | var _ => rfl
        | add a b | mul a b =>
            simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
            simp only [arithGateMultDepthStep, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]
  have hmd2 : ∀ j < d₂.gates.length,
      (multDepthWires total).getD (off + j) 0 = (multDepthWires d₂.gates).getD j 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj; have hkt : off + j < total.length := by omega
        have hget : total[off + j]'hkt = shiftArithGate off (d₂.gates[j]'hj) := by
          simp only [total]
          rw [List.getElem_append_left (by rw [List.length_append, hsh_len]; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]; simp [sh, off]
        rw [multDepthWires_getD_eq_step total hval hkt, multDepthWires_getD_eq_step d₂.gates h2.1 hj, hget]
        have hgv := (gatesValidFrom_iff_all d₂.gates 0).mp h2.1 j hj; rw [Nat.zero_add] at hgv
        cases hg : d₂.gates[j]'hj with
        | const _ | var _ => rfl
        | add a b | mul a b =>
            simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
            simp only [shiftArithGate, arithGateMultDepthStep]
            rw [Nat.add_comm a off, Nat.add_comm b off, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]
  have hmd_top : arithDAGMultDepth (appendSumDAG d₁ d₂) =
      max (arithDAGMultDepth d₁) (arithDAGMultDepth d₂) := by
    have hkt : off + d₂.gates.length < total.length := by omega
    have hget : total[off + d₂.gates.length]'hkt = top := by
      simp only [total]; rw [List.getElem_append_right (by rw [List.length_append, hsh_len])]
      simp [hsh_len, off]
    change (multDepthWires total).getD (off + d₂.gates.length) 0 = _
    rw [multDepthWires_getD_eq_step total hval hkt, hget]
    simp only [top, arithGateMultDepthStep, hmd1 d₁.output h1.2, hmd2 d₂.output h2.2, arithDAGMultDepth]
  have hev1 : ∀ k < off,
      (ArithDAG.evalWires (R := MvPolynomial (Fin v) R) MvPolynomial.C MvPolynomial.X total).getD k 0 =
        (ArithDAG.evalWires (R := MvPolynomial (Fin v) R) MvPolynomial.C MvPolynomial.X d₁.gates).getD k 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk; have hkt : k < total.length := by omega
        have hget : total[k]'hkt = d₁.gates[k]'hk := by
          simp only [total]
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hk]
        rw [evalWires_getD_eq_step _ _ total hval hkt, evalWires_getD_eq_step _ _ d₁.gates h1.1 hk, hget]
        have hgv := (gatesValidFrom_iff_all d₁.gates 0).mp h1.1 k hk; rw [Nat.zero_add] at hgv
        cases hg : d₁.gates[k]'hk with
        | const _ | var _ => rfl
        | add a b | mul a b =>
            simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
            simp only [ArithGate.evalStep, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]
  have hev2 : ∀ j < d₂.gates.length,
      (ArithDAG.evalWires (R := MvPolynomial (Fin v) R) MvPolynomial.C MvPolynomial.X total).getD (off + j) 0 =
        (ArithDAG.evalWires (R := MvPolynomial (Fin v) R) MvPolynomial.C MvPolynomial.X d₂.gates).getD j 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj; have hkt : off + j < total.length := by omega
        have hget : total[off + j]'hkt = shiftArithGate off (d₂.gates[j]'hj) := by
          simp only [total]
          rw [List.getElem_append_left (by rw [List.length_append, hsh_len]; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]; simp [sh, off]
        rw [evalWires_getD_eq_step _ _ total hval hkt, evalWires_getD_eq_step _ _ d₂.gates h2.1 hj, hget]
        have hgv := (gatesValidFrom_iff_all d₂.gates 0).mp h2.1 j hj; rw [Nat.zero_add] at hgv
        cases hg : d₂.gates[j]'hj with
        | const _ | var _ => rfl
        | add a b | mul a b =>
            simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
            simp only [shiftArithGate, ArithGate.evalStep]
            rw [Nat.add_comm a off, Nat.add_comm b off, ih a hgv.1 (by omega), ih b hgv.2 (by omega)]
  have hpol : (appendSumDAG d₁ d₂).toMvPoly = d₁.toMvPoly + d₂.toMvPoly := by
    have hkt : off + d₂.gates.length < total.length := by omega
    have hget : total[off + d₂.gates.length]'hkt = top := by
      simp only [total]; rw [List.getElem_append_right (by rw [List.length_append, hsh_len])]
      simp [hsh_len, off]
    change (ArithDAG.evalWires (R := MvPolynomial (Fin v) R) MvPolynomial.C MvPolynomial.X total).getD
      (off + d₂.gates.length) 0 = _
    rw [evalWires_getD_eq_step _ _ total hval hkt, hget]
    simp only [top, ArithGate.evalStep, hev1 d₁.output h1.2, hev2 d₂.output h2.2,
      ArithDAG.toMvPoly, ArithDAG.evalRing]
  exact ⟨hwf, htot_len, hmd_top, hpol⟩

private theorem sumWellFormedDAGs_spec {R : Type} [CommRing R] {v : Nat}
    (ds : List (ArithDAG R v)) (H : Nat)
    (hall : ∀ d ∈ ds, d.WellFormed ∧ arithDAGMultDepth d ≤ H) :
    (sumWellFormedDAGs ds).WellFormed ∧
    (sumWellFormedDAGs ds).size ≤ (ds.map ArithDAG.size).sum + ds.length + 1 ∧
    arithDAGMultDepth (sumWellFormedDAGs ds) ≤ H ∧
    (sumWellFormedDAGs ds).toMvPoly = (ds.map ArithDAG.toMvPoly).sum := by
  induction ds with
  | nil =>
      exact ⟨⟨rfl, Nat.zero_lt_one⟩, by simp [sumWellFormedDAGs, ArithDAG.size],
       by simp [sumWellFormedDAGs, arithDAGMultDepth, multDepthWires, arithGateMultDepthStep],
       by simp [sumWellFormedDAGs, ArithDAG.toMvPoly, ArithDAG.evalRing, ArithDAG.evalWires,
         ArithGate.evalStep]⟩
  | cons d ds ih =>
      have hd := hall d List.mem_cons_self
      cases ds with
      | nil =>
          exact ⟨hd.1, by simp [sumWellFormedDAGs]; omega, hd.2, by simp [sumWellFormedDAGs]⟩
      | cons d' ds' =>
          have htl := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          have happ := appendSumDAG_wf_depth d (sumWellFormedDAGs (d' :: ds')) hd.1 htl.1
          refine ⟨happ.1, ?_, ?_, ?_⟩
          · simp only [sumWellFormedDAGs, happ.2.1, List.map_cons, List.sum_cons, List.length_cons]
            have := htl.2.1; simp only [List.map_cons, List.sum_cons, List.length_cons] at this; omega
          · simp only [sumWellFormedDAGs, happ.2.2.1]; exact max_le hd.2 htl.2.2.1
          · simp only [sumWellFormedDAGs, happ.2.2.2, htl.2.2.2, List.map_cons, List.sum_cons]

/-- **CDM '13 Proposition 7 (`VSBR`-Backed Common-Tree Compilation for `InVP R`):**
Every polynomial family `P ∈ InVP R` compiles via `inVP_subset_inVPmd`, Strassen homogenization
(`k = 0..D`), `VSBRMainTheorem.vsbr_log_depth_reduction`, and `padDAG` into polynomial-size
well-formed `ArithDAG`s `C'_n` and polynomial-size common parse trees `T_n` such that
`HasShape (C'_n) (C'_n).output (T_n)` and `(C'_n).evalRing = P.evalHom`. -/
theorem cdm13_prop_7_vp_common_tree {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (hVP : PNP.IdealProofSystem.InVP R P) :
    ∃ (C' : (n : Nat) → ArithDAG R (P.numVars n)) (T : Nat → ParseTreeShape)
      (cC kC cT kT : Nat),
      (∀ n, (C' n).WellFormed) ∧
      (∀ n, HasShape (C' n) (C' n).output (T n)) ∧
      (∀ n, (C' n).size ≤ cC * (n + 2) ^ kC) ∧
      (∀ n, (T n).size ≤ cT * (n + 2) ^ kT) ∧
      (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
        (C' n).evalRing ι x = P.evalHom ι n x) := by
  obtain ⟨_, A, cs, ks, hmdA, hszA, hevA⟩ := inVP_subset_inVPmd hVP
  let Ddeg : Nat → Nat := fun n => cs * (n + 2) ^ ks
  let mkPart : (n : Nat) → Nat → ArithDAG R (P.numVars n) := fun n k =>
    PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
      (vsbrCompile (strassenHomogenizeAt (A n) (Ddeg n) k))
  let Sdag : (n : Nat) → ArithDAG R (P.numVars n) := fun n =>
    sumWellFormedDAGs ((List.range (Ddeg n + 1)).map (mkPart n))
  let Hn : Nat → Nat := fun n => 3 * ceilLog2 (Ddeg n) + 1
  let Bn : Nat → Nat := fun n => (Sdag n).size
  let C' : (n : Nat) → ArithDAG R (P.numVars n) := fun n => padDAG (Sdag n) (Hn n) (Bn n)
  let T : Nat → ParseTreeShape := fun n => commonTree (Bn n) (Hn n) (Bn n)
  let cH := (cs + 2) * (cs + 1) ^ 2
  let kH := 3 * ks
  let cPart := 100 * cH ^ 6 + 100
  let kPart := 6 * kH
  let cS := (cs + 1) * (cPart + 2)
  let kS := ks + kPart
  have hS_spec : ∀ n, (Sdag n).WellFormed ∧
      arithDAGMultDepth (Sdag n) ≤ Hn n ∧
      (Sdag n).size ≤ cS * (n + 2) ^ kS ∧
      (Sdag n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := by
    intro n
    have hA_wf : (A n).WellFormed := ((isMultDisjoint_iff (A n)).mp (hmdA n)).1
    have hA_deg : (A n).degree ≤ Ddeg n :=
      (dagDegree_le_size_of_isMultDisjoint (A n) (hmdA n)).trans (hszA n)
    have hA_mv : (A n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X :=
      hevA MvPolynomial.C n MvPolynomial.X
    have htot : (A n).toMvPoly.totalDegree ≤ Ddeg n :=
      (A n).totalDegree_toMvPoly_le.trans hA_deg
    have hstr := (strassen_homogenization (A n) hA_wf (Ddeg n)).1
    have hD1_bound : Ddeg n + 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      dsimp only [Ddeg]; have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hA_sz1 : (A n).size ≤ (cs + 1) * (n + 2) ^ ks := by
      have := hszA n; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpart_props : ∀ k < Ddeg n + 1,
        (mkPart n k).WellFormed ∧
        arithDAGMultDepth (mkPart n k) ≤ Hn n ∧
        (mkPart n k).size ≤ cPart * (n + 2) ^ kPart ∧
        (mkPart n k).toMvPoly = MvPolynomial.homogeneousComponent k (A n).toMvPoly := by
      intro k hk
      have hk_le : k ≤ Ddeg n := Nat.lt_succ_iff.mp hk
      obtain ⟨hHw, hHsz, hHdeg, hHpol⟩ := hstr k hk_le
      obtain ⟨hDw, hDsz, hDmd, _, hDpol⟩ := vsbr_log_depth_reduction _ hHw
      have hH_le : (strassenHomogenizeAt (A n) (Ddeg n) k).size ≤ cH * (n + 2) ^ kH := by
        have hp1 : 1 ≤ (n + 2) ^ kH := Nat.one_le_pow _ _ (by omega)
        have hcd2 : 1 ≤ (cs + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        calc (strassenHomogenizeAt (A n) (Ddeg n) k).size
            ≤ (A n).size * (Ddeg n + 1) ^ 2 + 1 := hHsz
          _ ≤ ((cs + 1) * (n + 2) ^ ks) * ((cs + 1) * (n + 2) ^ ks) ^ 2 + (n + 2) ^ kH :=
            Nat.add_le_add (Nat.mul_le_mul hA_sz1 (Nat.pow_le_pow_left hD1_bound 2)) hp1
          _ = ((cs + 1) * (cs + 1) ^ 2 + 1) * (n + 2) ^ kH := by
            dsimp only [kH]; rw [mul_pow, ← pow_mul, show 3 * ks = ks + 2 * ks by omega, pow_add]
            ring
          _ ≤ cH * (n + 2) ^ kH := by dsimp only [cH]; gcongr; nlinarith
      have hD_le : (mkPart n k).size ≤ cPart * (n + 2) ^ kPart := by
        set Hsz := (strassenHomogenizeAt (A n) (Ddeg n) k).size
        set B_H := cH * (n + 2) ^ kH
        have hHB : Hsz ≤ B_H := hH_le
        have hB1 : 1 ≤ B_H := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_pow _ _ (by omega))
        have hpoly : (Hsz + Hsz ^ 2) * (9 * (Hsz ^ 4 + Hsz ^ 2 + Hsz + 1) + 9) ≤
            100 * B_H ^ 6 + 100 := by
          have h1 : Hsz + Hsz ^ 2 ≤ 2 * B_H ^ 2 := by nlinarith
          have h2 : Hsz ^ 4 + Hsz ^ 2 + Hsz + 1 ≤ 4 * B_H ^ 4 := by
            have hb2 : Hsz ^ 2 ≤ B_H ^ 2 := Nat.pow_le_pow_left hHB 2
            have hb4 : Hsz ^ 4 ≤ B_H ^ 4 := Nat.pow_le_pow_left hHB 4
            have hb24 : B_H ^ 2 ≤ B_H ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
            have hb14 : B_H ≤ B_H ^ 4 := by
              have := Nat.pow_le_pow_right hB1 (by omega : 1 ≤ 4); simpa using this
            have h14 : 1 ≤ B_H ^ 4 := Nat.one_le_pow 4 _ hB1
            omega
          have h3 : 9 * (Hsz ^ 4 + Hsz ^ 2 + Hsz + 1) + 9 ≤ 45 * B_H ^ 4 := by
            have h14 : 1 ≤ B_H ^ 4 := Nat.one_le_pow 4 _ hB1; omega
          have hmul : (Hsz + Hsz ^ 2) * (9 * (Hsz ^ 4 + Hsz ^ 2 + Hsz + 1) + 9) ≤
              (2 * B_H ^ 2) * (45 * B_H ^ 4) := Nat.mul_le_mul h1 h3
          have heq : (2 * B_H ^ 2) * (45 * B_H ^ 4) = 90 * B_H ^ 6 := by ring
          omega
        have hBpow : B_H ^ 6 = cH ^ 6 * (n + 2) ^ kPart := by
          dsimp only [B_H, kPart]; rw [mul_pow, ← pow_mul]; ring_nf
        have hp6 : 1 ≤ (n + 2) ^ kPart := Nat.one_le_pow _ _ (by omega)
        calc (mkPart n k).size
            ≤ (Hsz + Hsz ^ 2) * (9 * (Hsz ^ 4 + Hsz ^ 2 + Hsz + 1) + 9) := hDsz
          _ ≤ 100 * B_H ^ 6 + 100 := hpoly
          _ = 100 * cH ^ 6 * (n + 2) ^ kPart + 100 := by rw [hBpow]; ring
          _ ≤ 100 * cH ^ 6 * (n + 2) ^ kPart + 100 * (n + 2) ^ kPart := by omega
          _ = cPart * (n + 2) ^ kPart := by dsimp only [cPart]; ring
      have hmd_le : arithDAGMultDepth (mkPart n k) ≤ Hn n := by
        rw [hHdeg] at hDmd
        exact hDmd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (ceilLog2_mono hk_le)) 1)
      exact ⟨hDw, hmd_le, hD_le, hDpol.trans hHpol⟩
    have hsum := sumWellFormedDAGs_spec ((List.range (Ddeg n + 1)).map (mkPart n)) (Hn n) (by
      intro d hd; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
      exact ⟨(hpart_props k (List.mem_range.mp hk)).1, (hpart_props k (List.mem_range.mp hk)).2.1⟩)
    refine ⟨hsum.1, hsum.2.2.1, ?_, ?_⟩
    · have hsum_sz : (((List.range (Ddeg n + 1)).map (mkPart n)).map ArithDAG.size).sum ≤
          (Ddeg n + 1) * (cPart * (n + 2) ^ kPart) := by
        rw [List.map_map]
        have hgen : ∀ (m : Nat) (f : Nat → Nat) (B_val : Nat),
            (∀ i < m, f i ≤ B_val) → ((List.range m).map f).sum ≤ m * B_val := by
          intro m f B_val hf; induction m with
          | zero => simp
          | succ m ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton]
              have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
              have h2 := hf m (Nat.lt_succ_self m)
              rw [Nat.add_mul, Nat.one_mul]; omega
        exact hgen (Ddeg n + 1) (fun k => (mkPart n k).size) (cPart * (n + 2) ^ kPart)
          (fun k hk => (hpart_props k hk).2.2.1)
      have hlen_m : ((List.range (Ddeg n + 1)).map (mkPart n)).length = Ddeg n + 1 := by simp
      have hp_k : 1 ≤ (n + 2) ^ kPart := Nat.one_le_pow _ _ (by omega)
      calc (Sdag n).size
          ≤ (((List.range (Ddeg n + 1)).map (mkPart n)).map ArithDAG.size).sum +
              ((List.range (Ddeg n + 1)).map (mkPart n)).length + 1 := hsum.2.1
        _ ≤ (Ddeg n + 1) * (cPart * (n + 2) ^ kPart) + (Ddeg n + 1) + 1 := by omega
        _ ≤ (Ddeg n + 1) * ((cPart + 2) * (n + 2) ^ kPart) := by
            have : (Ddeg n + 1) + 1 ≤ (Ddeg n + 1) * (2 * (n + 2) ^ kPart) := by nlinarith
            nlinarith
        _ ≤ ((cs + 1) * (n + 2) ^ ks) * ((cPart + 2) * (n + 2) ^ kPart) :=
            Nat.mul_le_mul_right _ hD1_bound
        _ = cS * (n + 2) ^ kS := by dsimp only [cS, kS]; rw [pow_add]; ring
    · rw [hsum.2.2.2, List.map_map]
      have hcongr : (List.range (Ddeg n + 1)).map (ArithDAG.toMvPoly ∘ mkPart n) =
          (List.range (Ddeg n + 1)).map
            (fun k => PNP.StrassenHomogenizationCore.homogComp k (A n).toMvPoly) := by
        refine List.map_congr_left fun k hk => (hpart_props k (List.mem_range.mp hk)).2.2.2
      rw [hcongr]
      have hlist_fin : ∀ (m : Nat) (f : Nat → MvPolynomial (Fin (P.numVars n)) R),
          ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
        intro m f; induction m with
        | zero => simp
        | succ m ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hlist_fin, PNP.StrassenHomogenizationCore.sum_homogComp_range_eq htot, hA_mv]
  have hpad : ∀ n, (C' n).WellFormed ∧
      HasShape (C' n) (C' n).output (T n) ∧
      (C' n).size = ((Sdag n).size + 2) * ((Hn n + 1) * (Bn n + 1)) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
        (C' n).evalRing ι x = P.evalHom ι n x := by
    intro n
    obtain ⟨hSw, hSmd, _, hSpol⟩ := hS_spec n
    have hSbd : arithDAGBinaryDepth (Sdag n) ≤ Bn n := by
      unfold arithDAGBinaryDepth Bn ArithDAG.size
      exact le_trans (binDepthWires_le_idx (Sdag n) hSw (Sdag n).output hSw.2) (Nat.le_of_lt hSw.2)
    have hp := padDAG_spec (Sdag n) hSw (Hn n) (Bn n) hSmd hSbd
    refine ⟨hp.1, hp.2.2.1, hp.2.1, fun ι x => ?_⟩
    rw [hp.2.2.2 ι x]; exact arithDAG_evalRing_of_toMvPoly_eq' (Sdag n) hSpol ι x
  refine ⟨C', T, (cS + 2) * (3 * cs + 5) * (cS + 1), 2 * kS + ks,
    32 * (cS + 1) * (cs + 1) ^ 3, kS + 3 * ks,
    fun n => (hpad n).1, fun n => (hpad n).2.1, ?_, ?_, fun ι n x => (hpad n).2.2.2 ι x⟩
  · intro n
    have hSsz := (hS_spec n).2.2.1
    have hpkS : 1 ≤ (n + 2) ^ kS := Nat.one_le_pow _ _ (by omega)
    have hpks : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have h1 : (Sdag n).size + 2 ≤ (cS + 2) * (n + 2) ^ kS := by rw [Nat.add_mul]; nlinarith
    have h2 : Bn n + 1 ≤ (cS + 1) * (n + 2) ^ kS := by dsimp only [Bn]; rw [Nat.add_mul]; nlinarith
    have h3 : Hn n + 1 ≤ (3 * cs + 5) * (n + 2) ^ ks := by
      have hc := ceilLog2_le_self (Ddeg n); dsimp only [Hn, Ddeg] at hc ⊢; rw [Nat.add_mul]; nlinarith
    rw [(hpad n).2.2.1]
    calc ((Sdag n).size + 2) * ((Hn n + 1) * (Bn n + 1))
        ≤ ((cS + 2) * (n + 2) ^ kS) * (((3 * cs + 5) * (n + 2) ^ ks) * ((cS + 1) * (n + 2) ^ kS)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h2)
      _ = (cS + 2) * (3 * cs + 5) * (cS + 1) * (n + 2) ^ (2 * kS + ks) := by
          rw [pow_add, show 2 * kS = kS + kS by omega, pow_add]; ring
  · intro n
    have hSsz := (hS_spec n).2.2.1
    have hpkS : 1 ≤ (n + 2) ^ kS := Nat.one_le_pow _ _ (by omega)
    have hpks : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hB1 : Bn n + 1 ≤ (cS + 1) * (n + 2) ^ kS := by dsimp only [Bn]; rw [Nat.add_mul]; nlinarith
    have hD1 : Ddeg n + 1 ≤ (cs + 1) * (n + 2) ^ ks := by dsimp only [Ddeg]; rw [Nat.add_mul]; nlinarith
    have hpow : 2 ^ (Hn n + 1) ≤ 32 * ((cs + 1) * (n + 2) ^ ks) ^ 3 := by
      have hlog := two_pow_ceilLog2_le (Ddeg n)
      have heq : 2 ^ (Hn n + 1) = 4 * (2 ^ ceilLog2 (Ddeg n)) ^ 3 := by
        dsimp only [Hn]
        rw [show 3 * ceilLog2 (Ddeg n) + 1 + 1 = 3 * ceilLog2 (Ddeg n) + 2 by omega,
          pow_add, Nat.mul_comm 3, pow_mul]; ring
      rw [heq]
      calc 4 * (2 ^ ceilLog2 (Ddeg n)) ^ 3
          ≤ 4 * (2 * (Ddeg n + 1)) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hlog 3)
        _ = 32 * (Ddeg n + 1) ^ 3 := by ring
        _ ≤ 32 * ((cs + 1) * (n + 2) ^ ks) ^ 3 :=
            Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hD1 3)
    dsimp only [T]; rw [commonTree_size_B]
    calc (Bn n + 1) * (2 ^ (Hn n + 1) - 1)
        ≤ (Bn n + 1) * 2 ^ (Hn n + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      _ ≤ ((cS + 1) * (n + 2) ^ kS) * (32 * ((cs + 1) * (n + 2) ^ ks) ^ 3) :=
          Nat.mul_le_mul hB1 hpow
      _ = 32 * (cS + 1) * (cs + 1) ^ 3 * (n + 2) ^ (kS + 3 * ks) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring

/-! ## Section 3: Repaired `Lemma 8`, Counterexamples, & `Theorem 6` -/

/-- All-ones vector `E` of length `r` for `Lemma 8`. -/
def lem8VecE (R : Type) [One R] (v r : Nat) : InputTensor R v where
  dims := [r]
  entry := fun _ => .const 1

/-- Standard basis vector `e_out` (`1` at `out`, `0` elsewhere) repairing Lemma 8's root selector. -/
def lem8VecEOut (R : Type) [Zero R] [One R] (v r out : Nat) : InputTensor R v where
  dims := [r]
  entry := fun idx => if idx = [out] then .const 1 else .const 0

/-- Diagonal leaf matrix `I[i, j] = δ_{i,j} * label(v_i)` for `Lemma 8`. -/
def lem8LeafMat {R : Type} [Zero R] {v : Nat} (C : ArithDAG R v) : InputTensor R v where
  dims := [C.size, C.size]
  entry := fun idx =>
    match idx with
    | [i, j] =>
        if i = j then
          match C.gates[i]? with
          | some (.const c) => .const c
          | some (.var x) => .var x
          | _ => .const 0
        else .const 0
    | _ => .const 0

/-- Repaired 3D `+`-gate transition tensor `M[a, i, j] = δ_{i,j} * (1[u = a] + 1[w = a])`,
preserving duplicate-child multiplicity `2` when `v_i = v_a + v_a`. -/
def lem8AddTensor {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v) : InputTensor R v where
  dims := [C.size, C.size, C.size]
  entry := fun idx =>
    match idx with
    | [a, i, j] =>
        if i = j then
          match C.gates[i]? with
          | some (.add u w) =>
              .const ((if u = a then (1 : R) else 0) + (if w = a then (1 : R) else 0))
          | _ => .const 0
        else .const 0
    | _ => .const 0

/-- Left-child 3D `×`-gate transition tensor `M_L[a, i, j]`. -/
def lem8MulLeftTensor {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v) : InputTensor R v where
  dims := [C.size, C.size, C.size]
  entry := fun idx =>
    match idx with
    | [a, i, j] =>
        if i = j then
          match C.gates[i]? with
          | some (.mul u _) => if u = a then .const 1 else .const 0
          | _ => .const 0
        else .const 0
    | _ => .const 0

/-- Right-child 3D `×`-gate transition tensor `M_R[a, i, j]`. -/
def lem8MulRightTensor {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v) : InputTensor R v where
  dims := [C.size, C.size, C.size]
  entry := fun idx =>
    match idx with
    | [a, i, j] =>
        if i = j then
          match C.gates[i]? with
          | some (.mul _ w) => if w = a then .const 1 else .const 0
          | _ => .const 0
        else .const 0
    | _ => .const 0

/-- Inductive `r × r` diagonal matrix `{*}`-formula `F_t` for `Lemma 8` along `t : ParseTreeShape`. -/
def lem8MatrixFormula {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v) :
    ParseTreeShape → GenTensorFormula R v
  | .leaf => .leaf (lem8LeafMat C)
  | .unary t₁ =>
      GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
        (GenTensorFormula.stdContract (lem8MatrixFormula C t₁) (.leaf (lem8AddTensor C)))
  | .binary t₁ t₂ =>
      GenTensorFormula.stdContract
        (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
          (GenTensorFormula.stdContract (lem8MatrixFormula C t₁) (.leaf (lem8MulLeftTensor C))))
        (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
          (GenTensorFormula.stdContract (lem8MatrixFormula C t₂) (.leaf (lem8MulRightTensor C))))

/-- Repaired scalar (`dim = 0`) `{*}`-formula `(e_out * F_t) * E` for `Lemma 8`. -/
def lem8ScalarFormula {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v) (t : ParseTreeShape) :
    GenTensorFormula R v :=
  GenTensorFormula.stdContract
    (GenTensorFormula.stdContract (.leaf (lem8VecEOut R v C.size C.output)) (lem8MatrixFormula C t))
    (.leaf (lem8VecE R v C.size))

private theorem lem8MatrixFormula_spec {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v)
    (hWF : C.WellFormed) :
    ∀ t : ParseTreeShape,
      let F := lem8MatrixFormula C t
      F.WellFormed = true ∧
      F.IsStdFormula = true ∧
      F.dims = [C.size, C.size] ∧
      F.maxdim ≤ 3 ∧
      F.rawSize ≤ 9 * C.size ^ 3 * t.size ∧
      ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S) (i j : Nat),
        i < C.size → j < C.size →
        (i ≠ j → (F.eval φ x).entry [i, j] = 0) ∧
        (HasShape C i t → (F.eval φ x).entry [i, i] = (ArithDAG.evalWires φ x C.gates).getD i 0) := by
  have hr : 1 ≤ C.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2
  have hE_wf : (lem8VecE R v C.size).WellFormed = true := by
    simp only [lem8VecE, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]; omega
  have hM_wf : (lem8AddTensor C).WellFormed = true := by
    simp only [lem8AddTensor, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega, by omega⟩
  have hML_wf : (lem8MulLeftTensor C).WellFormed = true := by
    simp only [lem8MulLeftTensor, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega, by omega⟩
  have hMR_wf : (lem8MulRightTensor C).WellFormed = true := by
    simp only [lem8MulRightTensor, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega, by omega⟩
  have hstep_helper : ∀ (F₁ : GenTensorFormula R v) (M : InputTensor R v),
      F₁.WellFormed = true → F₁.IsStdFormula = true → F₁.dims = [C.size, C.size] →
      F₁.maxdim ≤ 3 → M.WellFormed = true → M.dims = [C.size, C.size, C.size] →
      let G := GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
        (GenTensorFormula.stdContract F₁ (.leaf M))
      G.WellFormed = true ∧ G.IsStdFormula = true ∧ G.dims = [C.size, C.size] ∧ G.maxdim ≤ 3 ∧
      G.rawSize = C.size + F₁.rawSize + C.size ^ 3 + 2 ∧
      ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S) (i j : Nat),
        i < C.size → j < C.size →
        (∀ a b, a < C.size → b < C.size → a ≠ b → (F₁.eval φ x).entry [a, b] = 0) →
        (G.eval φ x).entry [i, j] =
          ∑ a ∈ Finset.range C.size, (F₁.eval φ x).entry [a, a] * (M.eval φ x).entry [a, i, j] := by
    intro F₁ M h1w h1s h1d h1m hMw hMd
    set FM := GenTensorFormula.stdContract F₁ (.leaf M)
    have hFM_d : FM.dims = [C.size, C.size, C.size] := by
      simp [FM, GenTensorFormula.stdContract, GenTensorFormula.dims, GenTensorFormula.dim, h1d, hMd]
    have hFM_w : FM.WellFormed = true := by
      simp only [FM, GenTensorFormula.stdContract, GenTensorFormula.WellFormed, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨⟨h1w, hMw⟩, by simp [GenTensorFormula.dim, h1d]⟩,
        by simp [GenTensorFormula.dim, GenTensorFormula.dims, hMd]⟩,
        by simp [GenTensorFormula.dim, h1d, GenTensorFormula.dims, hMd]⟩
    have hFM_s : FM.IsStdFormula = true := by
      simp [FM, GenTensorFormula.stdContract, GenTensorFormula.IsStdFormula, h1s]
    have hFM_m : FM.maxdim ≤ 3 := by
      simp only [FM, GenTensorFormula.stdContract, GenTensorFormula.maxdim]
      have hlen : (F₁.dims.eraseIdx (F₁.dim - 1) ++ M.dims.eraseIdx 0).length = 3 := by
        simp [GenTensorFormula.dim, h1d, hMd]
      change max (F₁.dims.eraseIdx (F₁.dim - 1) ++ M.dims.eraseIdx 0).length
        (max F₁.maxdim M.dims.length) ≤ 3
      rw [hlen, hMd]; simp; omega
    have hG_d : (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size)) FM).dims =
        [C.size, C.size] := by
      rw [GenTensorFormula.stdContract]
      simp [GenTensorFormula.dims, GenTensorFormula.dim, lem8VecE, hFM_d]
    have hG_w : (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size)) FM).WellFormed = true := by
      rw [GenTensorFormula.stdContract]
      simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hE_wf, hFM_w⟩, by simp [GenTensorFormula.dim, GenTensorFormula.dims, lem8VecE]⟩,
        by simp [GenTensorFormula.dim, hFM_d]⟩,
        by simp [GenTensorFormula.dim, GenTensorFormula.dims, lem8VecE, hFM_d]⟩
    have hG_s : (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size)) FM).IsStdFormula = true := by
      rw [GenTensorFormula.stdContract]; simp [GenTensorFormula.IsStdFormula, hFM_s]
    have hG_m : (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size)) FM).maxdim ≤ 3 := by
      rw [GenTensorFormula.stdContract]; simp only [GenTensorFormula.maxdim, GenTensorFormula.dim,
        GenTensorFormula.dims, lem8VecE, hFM_d]
      change max ([].eraseIdx 0 ++ [C.size, C.size]).length (max 1 FM.maxdim) ≤ 3
      simp; omega
    have hG_sz : (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size)) FM).rawSize =
        C.size + F₁.rawSize + C.size ^ 3 + 2 := by
      simp only [FM, GenTensorFormula.stdContract, GenTensorFormula.rawSize, lem8VecE, hMd,
        List.prod_cons, List.prod_nil]; ring
    refine ⟨hG_w, hG_s, hG_d, hG_m, hG_sz, ?_⟩
    intro S _ φ x i j hi hj hdiag
    have hEvalStd : ∀ A B : GenTensorFormula R v,
        (GenTensorFormula.stdContract A B).eval φ x = contractStd (A.eval φ x) (B.eval φ x) := by
      intro A B; simp [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd]
    rw [hEvalStd]
    have hE_d1 : 1 ≤ ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).dim := by
      simp [GenTensorFormula.eval_dim, GenTensorFormula.dim, GenTensorFormula.dims, lem8VecE]
    have hEL : ValidIdx ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).dims.dropLast [] := by
      simp [GenTensorFormula.eval_dims, GenTensorFormula.dims, lem8VecE]
    have hFMR : ValidIdx ((GenTensorFormula.stdContract F₁ (.leaf M)).eval φ x).dims.tail [i, j] := by
      rw [GenTensorFormula.eval_dims, hFM_d]; exact ⟨hi, hj, trivial⟩
    have hce1 := contractStd_entry_append hE_d1 hEL hFMR
    have hij_app : [i, j] = [] ++ [i, j] := rfl
    rw [hij_app, hce1]
    have hElast : ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).dims.getD
        (((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).dim - 1) 0 = C.size := rfl
    rw [hElast]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < C.size := Finset.mem_range.mp ha
    have hEv : ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).entry ([] ++ [a]) = 1 := by
      simp [GenTensorFormula.eval, InputTensor.eval, lem8VecE, TensorAtom.eval, ha_lt]
    rw [hEv, one_mul, hEvalStd]
    have hF1_d1 : 1 ≤ (F₁.eval φ x).dim := by rw [GenTensorFormula.eval_dim, GenTensorFormula.dim, h1d]; simp
    have hF1L : ValidIdx (F₁.eval φ x).dims.dropLast [a] := by
      rw [GenTensorFormula.eval_dims, h1d]; exact ⟨ha_lt, trivial⟩
    have hMRv : ValidIdx ((GenTensorFormula.leaf M).eval φ x).dims.tail [i, j] := by
      rw [GenTensorFormula.eval_dims, GenTensorFormula.dims, hMd]; exact ⟨hi, hj, trivial⟩
    have hce2 := contractStd_entry_append hF1_d1 hF1L hMRv
    have ha_ij : a :: [i, j] = [a] ++ [i, j] := rfl
    rw [ha_ij, hce2]
    have hF1last : (F₁.eval φ x).dims.getD ((F₁.eval φ x).dim - 1) 0 = C.size := by
      rw [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim, GenTensorFormula.dim, h1d]; rfl
    rw [hF1last]
    have hcollapse : ∀ p ∈ Finset.range C.size,
        (F₁.eval φ x).entry ([a] ++ [p]) * ((GenTensorFormula.leaf M).eval φ x).entry (p :: [i, j]) =
        if p = a then (F₁.eval φ x).entry [a, a] * (M.eval φ x).entry [a, i, j] else 0 := by
      intro p hp
      have hp_lt : p < C.size := Finset.mem_range.mp hp
      by_cases hpa : p = a
      · subst hpa; simp [GenTensorFormula.eval]
      · simp [hpa, hdiag a p ha_lt hp_lt (Ne.symm hpa)]
    rw [Finset.sum_congr rfl hcollapse]
    simp [Finset.mem_range.mpr ha_lt]
  intro t
  induction t with
  | leaf =>
      have hIw : (lem8LeafMat C).WellFormed = true := by
        simp only [lem8LeafMat, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
      have hsz : (lem8MatrixFormula C .leaf).rawSize ≤ 9 * C.size ^ 3 * ParseTreeShape.leaf.size := by
        simp only [lem8MatrixFormula, GenTensorFormula.rawSize, lem8LeafMat, List.prod_cons,
          List.prod_nil, ParseTreeShape.size]
        have hpow : C.size ^ 3 = C.size * C.size * C.size := by ring
        rw [hpow]; nlinarith
      refine ⟨hIw, rfl, rfl, by simp [lem8MatrixFormula, GenTensorFormula.maxdim, lem8LeafMat], hsz, ?_⟩
      intro S _ φ x i j hi hj
      constructor
      · intro hne
        have hv : ValidIdx [C.size, C.size] [i, j] := ⟨hi, hj, trivial⟩
        simp [lem8MatrixFormula, GenTensorFormula.eval, InputTensor.eval, lem8LeafMat, hv, hne,
          TensorAtom.eval]
      · intro hsh
        have hv : ValidIdx [C.size, C.size] [i, i] := ⟨hi, hi, trivial⟩
        have hlt : i < C.gates.length := hi
        rw [evalWires_getD_eq_step φ x C.gates hWF.1 hlt]
        simp only [lem8MatrixFormula, GenTensorFormula.eval, InputTensor.eval, lem8LeafMat,
          Tensor.mkNorm_entry_of_valid _ _ hv, ↓reduceIte, List.getElem?_eq_getElem hlt]
        rcases hsh with ⟨c, hc⟩ | ⟨vidx, hvidx⟩
        · rw [List.getElem?_eq_getElem hlt] at hc; rw [Option.some.inj hc]; rfl
        · rw [List.getElem?_eq_getElem hlt] at hvidx; rw [Option.some.inj hvidx]; rfl
  | unary t₁ ih =>
      obtain ⟨h1w, h1s, h1d, h1m, h1sz, h1ev⟩ := ih
      have hst := hstep_helper (lem8MatrixFormula C t₁) (lem8AddTensor C) h1w h1s h1d h1m hM_wf rfl
      have hsz : (lem8MatrixFormula C (.unary t₁)).rawSize ≤
          9 * C.size ^ 3 * (ParseTreeShape.unary t₁).size := by
        change (GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
          (GenTensorFormula.stdContract (lem8MatrixFormula C t₁) (.leaf (lem8AddTensor C)))).rawSize ≤ _
        rw [hst.2.2.2.2.1, ParseTreeShape.size]
        have h3 : C.size ≤ C.size ^ 3 := Nat.le_self_pow (by decide) C.size
        have h1 : 1 ≤ C.size ^ 3 := Nat.one_le_pow 3 C.size hr
        rw [Nat.mul_add]; omega
      refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hsz, ?_⟩
      intro S _ φ x i j hi hj
      have hev := hst.2.2.2.2.2 φ x i j hi hj (fun a b ha hb hne => (h1ev φ x a b ha hb).1 hne)
      dsimp only [lem8MatrixFormula]
      constructor
      · intro hne; rw [hev]
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha_lt : a < C.size := Finset.mem_range.mp ha
        have hv : ValidIdx [C.size, C.size, C.size] [a, i, j] := ⟨ha_lt, hi, hj, trivial⟩
        simp [InputTensor.eval, lem8AddTensor, hv, hne, TensorAtom.eval]
      · intro hsh
        obtain ⟨u, w, hgate, hshu, hshw⟩ := hsh
        have hlt : i < C.gates.length := hi
        have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 i hlt
        rw [Nat.zero_add] at hgv; rw [List.getElem?_eq_getElem hlt] at hgate
        have hge := Option.some.inj hgate; rw [hge] at hgv
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
        have hu_lt : u < C.size := by change u < C.gates.length; omega
        have hw_lt : w < C.size := by change w < C.gates.length; omega
        rw [evalWires_getD_eq_step φ x C.gates hWF.1 hlt, hge, ArithGate.evalStep]
        have hev_ii := hst.2.2.2.2.2 φ x i i hi hi (fun a b ha hb hne => (h1ev φ x a b ha hb).1 hne)
        rw [hev_ii]
        have hterm : ∀ a ∈ Finset.range C.size,
            ((lem8MatrixFormula C t₁).eval φ x).entry [a, a] *
              ((lem8AddTensor C).eval φ x).entry [a, i, i] =
            (if a = u then ((lem8MatrixFormula C t₁).eval φ x).entry [a, a] else 0) +
            (if a = w then ((lem8MatrixFormula C t₁).eval φ x).entry [a, a] else 0) := by
          intro a ha
          have ha_lt : a < C.size := Finset.mem_range.mp ha
          have hv : ValidIdx [C.size, C.size, C.size] [a, i, i] := ⟨ha_lt, hi, hi, trivial⟩
          simp only [InputTensor.eval, lem8AddTensor, Tensor.mkNorm_entry_of_valid _ _ hv,
            ↓reduceIte, List.getElem?_eq_getElem hlt, hge, TensorAtom.eval, map_add]
          rw [mul_add]; congr 1
          · by_cases h : a = u
            · subst h; simp
            · have h' : u ≠ a := Ne.symm h; simp [h, h']
          · by_cases h : a = w
            · subst h; simp
            · have h' : w ≠ a := Ne.symm h; simp [h, h']
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hu_lt, Finset.mem_range.mpr hw_lt,
          ↓reduceIte]
        rw [(h1ev φ x u u hu_lt hu_lt).2 hshu, (h1ev φ x w w hw_lt hw_lt).2 hshw]
  | binary t₁ t₂ ih1 ih2 =>
      obtain ⟨h1w, h1s, h1d, h1m, h1sz, h1ev⟩ := ih1
      obtain ⟨h2w, h2s, h2d, h2m, h2sz, h2ev⟩ := ih2
      have hst1 := hstep_helper (lem8MatrixFormula C t₁) (lem8MulLeftTensor C) h1w h1s h1d h1m hML_wf rfl
      have hst2 := hstep_helper (lem8MatrixFormula C t₂) (lem8MulRightTensor C) h2w h2s h2d h2m hMR_wf rfl
      set G₁ := GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
        (GenTensorFormula.stdContract (lem8MatrixFormula C t₁) (.leaf (lem8MulLeftTensor C)))
      set G₂ := GenTensorFormula.stdContract (.leaf (lem8VecE R v C.size))
        (GenTensorFormula.stdContract (lem8MatrixFormula C t₂) (.leaf (lem8MulRightTensor C)))
      have hGw : (GenTensorFormula.stdContract G₁ G₂).WellFormed = true := by
        simp only [GenTensorFormula.stdContract, GenTensorFormula.WellFormed, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨⟨hst1.1, hst2.1⟩, by simp [GenTensorFormula.dim, hst1.2.2.1]⟩,
          by simp [GenTensorFormula.dim, hst2.2.2.1]⟩,
          by simp [GenTensorFormula.dim, hst1.2.2.1, hst2.2.2.1]⟩
      have hGs : (GenTensorFormula.stdContract G₁ G₂).IsStdFormula = true := by
        simp [GenTensorFormula.stdContract, GenTensorFormula.IsStdFormula, hst1.2.1, hst2.2.1]
      have hGd : (GenTensorFormula.stdContract G₁ G₂).dims = [C.size, C.size] := by
        simp [GenTensorFormula.stdContract, GenTensorFormula.dims, GenTensorFormula.dim,
          hst1.2.2.1, hst2.2.2.1]
      have hGm : (GenTensorFormula.stdContract G₁ G₂).maxdim ≤ 3 := by
        simp only [GenTensorFormula.stdContract, GenTensorFormula.maxdim]
        have hlen : (G₁.dims.eraseIdx (G₁.dim - 1) ++ G₂.dims.eraseIdx 0).length = 2 := by
          simp [GenTensorFormula.dim, hst1.2.2.1, hst2.2.2.1]
        rw [hlen]; have hm1 := hst1.2.2.2.1; have hm2 := hst2.2.2.2.1; omega
      have hGsz : (GenTensorFormula.stdContract G₁ G₂).rawSize ≤
          9 * C.size ^ 3 * (ParseTreeShape.binary t₁ t₂).size := by
        simp only [GenTensorFormula.stdContract, GenTensorFormula.rawSize,
          hst1.2.2.2.2.1, hst2.2.2.2.2.1, ParseTreeShape.size]
        have h3 : C.size ≤ C.size ^ 3 := Nat.le_self_pow (by decide) C.size
        have h1 : 1 ≤ C.size ^ 3 := Nat.one_le_pow 3 C.size hr
        rw [Nat.mul_add, Nat.mul_add]; omega
      refine ⟨hGw, hGs, hGd, hGm, hGsz, ?_⟩
      intro S _ φ x i j hi hj
      have hG1_diag : ∀ a b, a < C.size → b < C.size → a ≠ b → (G₁.eval φ x).entry [a, b] = 0 := by
        intro a b ha hb hne
        rw [hst1.2.2.2.2.2 φ x a b ha hb (fun p q hp hq hnp => (h1ev φ x p q hp hq).1 hnp)]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_lt : p < C.size := Finset.mem_range.mp hp
        have hv : ValidIdx [C.size, C.size, C.size] [p, a, b] := ⟨hp_lt, ha, hb, trivial⟩
        simp [InputTensor.eval, lem8MulLeftTensor, hv, hne, TensorAtom.eval]
      have hG2_diag : ∀ a b, a < C.size → b < C.size → a ≠ b → (G₂.eval φ x).entry [a, b] = 0 := by
        intro a b ha hb hne
        rw [hst2.2.2.2.2.2 φ x a b ha hb (fun p q hp hq hnp => (h2ev φ x p q hp hq).1 hnp)]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_lt : p < C.size := Finset.mem_range.mp hp
        have hv : ValidIdx [C.size, C.size, C.size] [p, a, b] := ⟨hp_lt, ha, hb, trivial⟩
        simp [InputTensor.eval, lem8MulRightTensor, hv, hne, TensorAtom.eval]
      have hprod : ∀ i' j', i' < C.size → j' < C.size →
          ((GenTensorFormula.stdContract G₁ G₂).eval φ x).entry [i', j'] =
            if i' = j' then (G₁.eval φ x).entry [i', i'] * (G₂.eval φ x).entry [i', i'] else 0 := by
        intro i' j' hi' hj'
        have hG1_d1 : 1 ≤ (G₁.eval φ x).dim := by
          rw [GenTensorFormula.eval_dim, GenTensorFormula.dim, hst1.2.2.1]; simp
        have hL_v : ValidIdx (G₁.eval φ x).dims.dropLast [i'] := by
          rw [GenTensorFormula.eval_dims, hst1.2.2.1]; exact ⟨hi', trivial⟩
        have hR_v : ValidIdx (G₂.eval φ x).dims.tail [j'] := by
          rw [GenTensorFormula.eval_dims, hst2.2.2.1]; exact ⟨hj', trivial⟩
        have hce := contractStd_entry_append hG1_d1 hL_v hR_v
        have hG1last : (G₁.eval φ x).dims.getD ((G₁.eval φ x).dim - 1) 0 = C.size := by
          rw [GenTensorFormula.eval_dims, GenTensorFormula.eval_dim, GenTensorFormula.dim, hst1.2.2.1]; rfl
        have hstd_ev : (GenTensorFormula.stdContract G₁ G₂).eval φ x =
            contractStd (G₁.eval φ x) (G₂.eval φ x) := by
          simp [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd]
        have hij_app : [i', j'] = [i'] ++ [j'] := rfl
        rw [hstd_ev, hij_app, hce, hG1last]
        have hcol : ∀ k ∈ Finset.range C.size,
            (G₁.eval φ x).entry ([i'] ++ [k]) * (G₂.eval φ x).entry (k :: [j']) =
            if k = i' ∧ i' = j' then (G₁.eval φ x).entry [i', i'] * (G₂.eval φ x).entry [i', i']
            else 0 := by
          intro k hk; have hk_lt : k < C.size := Finset.mem_range.mp hk
          by_cases hki : k = i'
          · subst hki; by_cases hij : k = j'
            · subst hij; simp
            · simp [hij, hG2_diag k j' hk_lt hj' hij]
          · simp [hki, hG1_diag i' k hi' hk_lt (Ne.symm hki)]
        rw [Finset.sum_congr rfl hcol]
        by_cases hij : i' = j'
        · subst hij; simp [Finset.mem_range.mpr hi']
        · simp [hij]
      change (i ≠ j → ((GenTensorFormula.stdContract G₁ G₂).eval φ x).entry [i, j] = 0) ∧
        (HasShape C i (.binary t₁ t₂) →
          ((GenTensorFormula.stdContract G₁ G₂).eval φ x).entry [i, i] = _)
      constructor
      · intro hne; rw [hprod i j hi hj]; simp [hne]
      · intro hsh
        obtain ⟨u, w, hgate, hshu, hshw⟩ := hsh
        have hlt : i < C.gates.length := hi
        have hgv := (gatesValidFrom_iff_all C.gates 0).mp hWF.1 i hlt
        rw [Nat.zero_add] at hgv; rw [List.getElem?_eq_getElem hlt] at hgate
        have hge := Option.some.inj hgate; rw [hge] at hgv
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
        have hu_lt : u < C.size := by change u < C.gates.length; omega
        have hw_lt : w < C.size := by change w < C.gates.length; omega
        rw [evalWires_getD_eq_step φ x C.gates hWF.1 hlt, hge, ArithGate.evalStep, hprod i i hi hi]
        simp only [↓reduceIte]
        have hG1_ii : (G₁.eval φ x).entry [i, i] = (ArithDAG.evalWires φ x C.gates).getD u 0 := by
          rw [hst1.2.2.2.2.2 φ x i i hi hi (fun a b ha hb hne => (h1ev φ x a b ha hb).1 hne)]
          have ht : ∀ a ∈ Finset.range C.size,
              ((lem8MatrixFormula C t₁).eval φ x).entry [a, a] *
                ((lem8MulLeftTensor C).eval φ x).entry [a, i, i] =
              if a = u then ((lem8MatrixFormula C t₁).eval φ x).entry [a, a] else 0 := by
            intro a ha; have ha_lt : a < C.size := Finset.mem_range.mp ha
            have hv : ValidIdx [C.size, C.size, C.size] [a, i, i] := ⟨ha_lt, hi, hi, trivial⟩
            simp only [InputTensor.eval, lem8MulLeftTensor, Tensor.mkNorm_entry_of_valid _ _ hv,
              ↓reduceIte, List.getElem?_eq_getElem hlt, hge]
            by_cases h : a = u
            · subst h; simp [TensorAtom.eval]
            · have h' : u ≠ a := Ne.symm h; simp [h, h', TensorAtom.eval]
          rw [Finset.sum_congr rfl ht]
          simp [Finset.mem_range.mpr hu_lt, (h1ev φ x u u hu_lt hu_lt).2 hshu]
        have hG2_ii : (G₂.eval φ x).entry [i, i] = (ArithDAG.evalWires φ x C.gates).getD w 0 := by
          rw [hst2.2.2.2.2.2 φ x i i hi hi (fun a b ha hb hne => (h2ev φ x a b ha hb).1 hne)]
          have ht : ∀ a ∈ Finset.range C.size,
              ((lem8MatrixFormula C t₂).eval φ x).entry [a, a] *
                ((lem8MulRightTensor C).eval φ x).entry [a, i, i] =
              if a = w then ((lem8MatrixFormula C t₂).eval φ x).entry [a, a] else 0 := by
            intro a ha; have ha_lt : a < C.size := Finset.mem_range.mp ha
            have hv : ValidIdx [C.size, C.size, C.size] [a, i, i] := ⟨ha_lt, hi, hi, trivial⟩
            simp only [InputTensor.eval, lem8MulRightTensor, Tensor.mkNorm_entry_of_valid _ _ hv,
              ↓reduceIte, List.getElem?_eq_getElem hlt, hge]
            by_cases h : a = w
            · subst h; simp [TensorAtom.eval]
            · have h' : w ≠ a := Ne.symm h; simp [h, h', TensorAtom.eval]
          rw [Finset.sum_congr rfl ht]
          simp [Finset.mem_range.mpr hw_lt, (h2ev φ x w w hw_lt hw_lt).2 hshw]
        rw [hG1_ii, hG2_ii]

/-- **CDM '13 Repaired Lemma 8 (Circuit With Common Parse Tree `→` `maxdim ≤ 3` `{*}`-Formula):**
Given any well-formed `ArithDAG R v` whose output wire has parse-tree shape `t`, the scalar
`{*}`-formula `lem8ScalarFormula C t = (e_out * F_t) * E` has `dims = []` (`dim = 0`),
`maxdim ≤ 3`, `rawSize ≤ 9 * C.size ^ 3 * t.size + 2 * C.size + 2`, and computes `C.evalRing`
across every commutative `R`-algebra. -/
theorem cdm13_lem_8 {R : Type} [CommRing R] {v : Nat} (C : ArithDAG R v) (hWF : C.WellFormed)
    (t : ParseTreeShape) (hsh : HasShape C C.output t) :
    let F := lem8ScalarFormula C t
    F.WellFormed = true ∧
    F.IsStdFormula = true ∧
    F.dims = [] ∧
    F.maxdim ≤ 3 ∧
    F.rawSize ≤ 9 * C.size ^ 3 * t.size + 2 * C.size + 2 ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : Fin v → S),
      F.evalScalar φ x = C.evalRing φ x := by
  have hr : 1 ≤ C.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2
  obtain ⟨hMw, hMs, hMd, hMm, hMsz, hMev⟩ := lem8MatrixFormula_spec C hWF t
  have hE_wf : (lem8VecE R v C.size).WellFormed = true := by
    simp only [lem8VecE, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]; omega
  have hEo_wf : (lem8VecEOut R v C.size C.output).WellFormed = true := by
    simp only [lem8VecEOut, InputTensor.WellFormed, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]; omega
  set M := lem8MatrixFormula C t
  set L1 := GenTensorFormula.stdContract (.leaf (lem8VecEOut R v C.size C.output)) M
  have hL1_d : L1.dims = [C.size] := by
    simp [L1, GenTensorFormula.stdContract, GenTensorFormula.dims, GenTensorFormula.dim,
      lem8VecEOut, hMd]
  have hL1_w : L1.WellFormed = true := by
    simp only [L1, GenTensorFormula.stdContract, GenTensorFormula.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨hEo_wf, hMw⟩, by simp [GenTensorFormula.dim, GenTensorFormula.dims, lem8VecEOut]⟩,
      by simp [GenTensorFormula.dim, hMd]⟩,
      by simp [GenTensorFormula.dim, GenTensorFormula.dims, lem8VecEOut, hMd]⟩
  have hL1_m : L1.maxdim ≤ 3 := by
    simp only [L1, GenTensorFormula.stdContract, GenTensorFormula.maxdim, GenTensorFormula.dim,
      GenTensorFormula.dims, lem8VecEOut, hMd]
    change max ([].eraseIdx 0 ++ [C.size]).length (max 1 M.maxdim) ≤ 3
    simp; omega
  have hL1_s : L1.IsStdFormula = true := by
    simp [L1, GenTensorFormula.stdContract, GenTensorFormula.IsStdFormula, hMs]
  have hF_w : (lem8ScalarFormula C t).WellFormed = true := by
    change (GenTensorFormula.stdContract L1 (.leaf (lem8VecE R v C.size))).WellFormed = true
    rw [GenTensorFormula.stdContract]
    simp only [GenTensorFormula.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hL1_w, hE_wf⟩, by simp [GenTensorFormula.dim, hL1_d]⟩,
      by simp [GenTensorFormula.dim, GenTensorFormula.dims, lem8VecE]⟩,
      by simp [GenTensorFormula.dim, hL1_d, GenTensorFormula.dims, lem8VecE]⟩
  have hF_s : (lem8ScalarFormula C t).IsStdFormula = true := by
    change (GenTensorFormula.stdContract L1 (.leaf (lem8VecE R v C.size))).IsStdFormula = true
    rw [GenTensorFormula.stdContract]; simp [GenTensorFormula.IsStdFormula, hL1_s]
  have hF_d : (lem8ScalarFormula C t).dims = [] := by
    change (GenTensorFormula.stdContract L1 (.leaf (lem8VecE R v C.size))).dims = []
    rw [GenTensorFormula.stdContract]
    simp [GenTensorFormula.dims, GenTensorFormula.dim, hL1_d, lem8VecE]
  have hF_m : (lem8ScalarFormula C t).maxdim ≤ 3 := by
    change (GenTensorFormula.stdContract L1 (.leaf (lem8VecE R v C.size))).maxdim ≤ 3
    rw [GenTensorFormula.stdContract]
    simp only [GenTensorFormula.maxdim, GenTensorFormula.dim, GenTensorFormula.dims, hL1_d, lem8VecE]
    change max ([].eraseIdx 0 ++ []).length (max L1.maxdim 1) ≤ 3
    simp; omega
  have hF_sz : (lem8ScalarFormula C t).rawSize ≤ 9 * C.size ^ 3 * t.size + 2 * C.size + 2 := by
    simp only [lem8ScalarFormula, GenTensorFormula.stdContract, GenTensorFormula.rawSize,
      lem8VecEOut, lem8VecE, List.prod_cons, List.prod_nil]
    dsimp only [M] at hMsz; omega
  refine ⟨hF_w, hF_s, hF_d, hF_m, hF_sz, ?_⟩
  intro S _ φ x
  have hEvalStd : ∀ A B : GenTensorFormula R v,
      (GenTensorFormula.stdContract A B).eval φ x = contractStd (A.eval φ x) (B.eval φ x) := by
    intro A B; simp [GenTensorFormula.stdContract, GenTensorFormula.eval, contractStd]
  unfold GenTensorFormula.evalScalar
  change ((GenTensorFormula.stdContract L1 (.leaf (lem8VecE R v C.size))).eval φ x).scalarVal = _
  rw [hEvalStd]
  have hvv := contractStd_vec_vec
    (T := L1.eval φ x) (G := (GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x)
    (by rw [GenTensorFormula.eval_dims, hL1_d])
    (by simp [GenTensorFormula.eval_dims, GenTensorFormula.dims, lem8VecE])
  rw [hvv.2]
  have hL1_ev : ∀ j < C.size, (L1.eval φ x).entry [j] = (M.eval φ x).entry [C.output, j] := by
    intro j hj
    dsimp only [L1]; rw [hEvalStd]
    have hEo_d1 : 1 ≤ ((GenTensorFormula.leaf (lem8VecEOut R v C.size C.output)).eval φ x).dim := by
      simp [GenTensorFormula.eval_dim, GenTensorFormula.dim, GenTensorFormula.dims, lem8VecEOut]
    have hEL : ValidIdx ((GenTensorFormula.leaf (lem8VecEOut R v C.size C.output)).eval φ x).dims.dropLast [] := by
      simp [GenTensorFormula.eval_dims, GenTensorFormula.dims, lem8VecEOut]
    have hMR : ValidIdx (M.eval φ x).dims.tail [j] := by
      rw [GenTensorFormula.eval_dims, hMd]; exact ⟨hj, trivial⟩
    have hce := contractStd_entry_append hEo_d1 hEL hMR
    have hj_app : [j] = [] ++ [j] := rfl
    rw [hj_app, hce]
    have hlast : ((GenTensorFormula.leaf (lem8VecEOut R v C.size C.output)).eval φ x).dims.getD
        (((GenTensorFormula.leaf (lem8VecEOut R v C.size C.output)).eval φ x).dim - 1) 0 = C.size := rfl
    rw [hlast]
    have ht : ∀ i ∈ Finset.range C.size,
        ((GenTensorFormula.leaf (lem8VecEOut R v C.size C.output)).eval φ x).entry ([] ++ [i]) *
          (M.eval φ x).entry (i :: [j]) =
        if i = C.output then (M.eval φ x).entry [C.output, j] else 0 := by
      intro i hi; have hi_lt : i < C.size := Finset.mem_range.mp hi
      have hv : ValidIdx [C.size] [i] := ⟨hi_lt, trivial⟩
      simp only [List.nil_append, GenTensorFormula.eval, InputTensor.eval, lem8VecEOut,
        Tensor.mkNorm_entry_of_valid _ _ hv]
      by_cases hio : i = C.output
      · subst hio; simp [TensorAtom.eval]
      · simp [hio, TensorAtom.eval]
    have hout_sz : C.output < C.size := hWF.2
    rw [Finset.sum_congr rfl ht]; simp [Finset.mem_range.mpr hout_sz]
  have hcol : ∀ j ∈ Finset.range C.size,
      (L1.eval φ x).entry [j] * ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).entry [j] =
      if j = C.output then (M.eval φ x).entry [C.output, C.output] else 0 := by
    intro j hj; have hj_lt : j < C.size := Finset.mem_range.mp hj
    have hEv : ((GenTensorFormula.leaf (lem8VecE R v C.size)).eval φ x).entry [j] = 1 := by
      simp [GenTensorFormula.eval, InputTensor.eval, lem8VecE, TensorAtom.eval, hj_lt]
    rw [hL1_ev j hj_lt, hEv, mul_one]
    by_cases hjo : j = C.output
    · subst hjo; simp
    · simp [hjo, (hMev φ x C.output j hWF.2 hj_lt).1 (Ne.symm hjo)]
  have hout_sz : C.output < C.size := hWF.2
  rw [Finset.sum_congr rfl hcol]
  simp [Finset.mem_range.mpr hout_sz, (hMev φ x C.output C.output hout_sz hout_sz).2 hsh,
    ArithDAG.evalRing]

/-- **Formalized Counterexample to Published `Lemma 8` Root Selector `E * F_root * E`:**
On `C = ⟨[.var 0, .var 1], 1⟩` computing `x₁`, the published contraction `(E * F_leaf) * E`
evaluates to `x₀ + x₁`, giving `1 ≠ 0` at `(1, 0)` over every nontrivial commutative ring `R`. -/
theorem cdm13_lem_8_root_selector_counterexample (R : Type) [CommRing R] [Nontrivial R] :
    let C : ArithDAG R 2 := ⟨[.var 0, .var 1], 1⟩
    let F_pub := GenTensorFormula.stdContract
      (GenTensorFormula.stdContract (.leaf (lem8VecE R 2 2)) (lem8MatrixFormula C .leaf))
      (.leaf (lem8VecE R 2 2))
    let F_rep := lem8ScalarFormula C .leaf
    let x : Fin 2 → R := fun i => if i.val = 0 then 1 else 0
    F_pub.evalScalar (RingHom.id R) x = 1 ∧
    F_rep.evalScalar (RingHom.id R) x = 0 ∧
    C.evalRing (RingHom.id R) x = 0 ∧
    F_pub.evalScalar (RingHom.id R) x ≠ C.evalRing (RingHom.id R) x := by
  intro C F_pub F_rep x
  have hC : C.evalRing (RingHom.id R) x = 0 := by
    simp [C, x, ArithDAG.evalRing, ArithDAG.evalWires, ArithGate.evalStep]
  have hrep : F_rep.evalScalar (RingHom.id R) x = 0 := by
    have h8 := (cdm13_lem_8 C ⟨rfl, by simp [C]⟩ .leaf (Or.inr ⟨1, rfl⟩)).2.2.2.2.2 (RingHom.id R) x
    exact h8.trans hC
  have hpub : F_pub.evalScalar (RingHom.id R) x = 1 := by
    let E := (GenTensorFormula.leaf (lem8VecE R 2 2)).eval (RingHom.id R) x
    let I := (lem8MatrixFormula C .leaf).eval (RingHom.id R) x
    have hEd : E.dims = [2] := rfl
    have hId : I.dims = [2, 2] := rfl
    have hEId : (contractStd E I).dims = [2] := rfl
    have h1 : F_pub.eval (RingHom.id R) x = contractStd (contractStd E I) E := rfl
    unfold GenTensorFormula.evalScalar; rw [h1]
    rw [(contractStd_vec_vec (T := contractStd E I) (G := E) hEId hEd).2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : 0 < C.size := Nat.zero_lt_succ 1
    have hc1 : 1 < C.size := Nat.lt_succ_self 1
    have hEd1 : 1 ≤ E.dim := by simp [Tensor.dim, hEd]
    have hEL : ValidIdx E.dims.dropLast [] := trivial
    have he0 : (contractStd E I).entry ([] ++ [0]) =
        ∑ k ∈ Finset.range 2, E.entry ([] ++ [k]) * I.entry (k :: [0]) :=
      contractStd_entry_append hEd1 hEL ⟨hc0, trivial⟩
    have he1 : (contractStd E I).entry ([] ++ [1]) =
        ∑ k ∈ Finset.range 2, E.entry ([] ++ [k]) * I.entry (k :: [1]) :=
      contractStd_entry_append hEd1 hEL ⟨hc1, trivial⟩
    simp only [List.nil_append] at he0 he1
    simp only [he0, he1, Finset.sum_range_succ, Finset.sum_range_zero]
    have hE0 : E.entry [0] = 1 := Tensor.mkNorm_entry_of_valid _ _ ⟨by decide, trivial⟩
    have hE1 : E.entry [1] = 1 := Tensor.mkNorm_entry_of_valid _ _ ⟨by decide, trivial⟩
    have hI00 : I.entry [0, 0] = 1 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc0, trivial⟩
    have hI10 : I.entry [1, 0] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc1, hc0, trivial⟩
    have hI01 : I.entry [0, 1] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc1, trivial⟩
    have hI11 : I.entry [1, 1] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc1, hc1, trivial⟩
    rw [hE0, hE1, hI00, hI10, hI01, hI11]; ring
  exact ⟨hpub, hrep, hC, by rw [hpub, hC]; exact one_ne_zero⟩

/-- Published indicator `+`-gate tensor `M_pub[a, i, j] = δ_{i,j} * 1[u = a ∨ w = a]` that
collapses duplicate children `v_i = v_a + v_a` to multiplicity `1`. -/
def lem8PubAddTensor {R : Type} [Zero R] [One R] {v : Nat} (C : ArithDAG R v) : InputTensor R v where
  dims := [C.size, C.size, C.size]
  entry := fun idx =>
    match idx with
    | [a, i, j] =>
        if i = j then
          match C.gates[i]? with
          | some (.add u w) => if u = a ∨ w = a then .const 1 else .const 0
          | _ => .const 0
        else .const 0
    | _ => .const 0

/-- **Formalized Counterexample to Published `Lemma 8` Duplicate-Child `+`-Gate Tensor `M_pub`:**
On `C = ⟨[.var 0, .add 0 0], 1⟩` computing `x₀ + x₀ = 2 x₀`, `lem8PubAddTensor` evaluates to `1`
at `x₀ = 1` while `C` and `lem8ScalarFormula` evaluate to `1 + 1`, refuting `M_pub` over every
nontrivial commutative ring `R` (including `ZMod 2`, where `1 + 1 = 0 ≠ 1`). -/
theorem cdm13_lem_8_dup_add_counterexample (R : Type) [CommRing R] [Nontrivial R] :
    let C : ArithDAG R 1 := ⟨[.var 0, .add 0 0], 1⟩
    let F_pub_mat := GenTensorFormula.stdContract (.leaf (lem8VecE R 1 2))
      (GenTensorFormula.stdContract (lem8MatrixFormula C .leaf) (.leaf (lem8PubAddTensor C)))
    let F_pub := GenTensorFormula.stdContract
      (GenTensorFormula.stdContract (.leaf (lem8VecEOut R 1 2 1)) F_pub_mat)
      (.leaf (lem8VecE R 1 2))
    let F_rep := lem8ScalarFormula C (.unary .leaf)
    let x : Fin 1 → R := fun _ => 1
    F_pub.evalScalar (RingHom.id R) x = 1 ∧
    F_rep.evalScalar (RingHom.id R) x = 1 + 1 ∧
    C.evalRing (RingHom.id R) x = 1 + 1 ∧
    F_pub.evalScalar (RingHom.id R) x ≠ C.evalRing (RingHom.id R) x := by
  intro C F_pub_mat F_pub F_rep x
  have hC : C.evalRing (RingHom.id R) x = 1 + 1 := by
    simp [C, x, ArithDAG.evalRing, ArithDAG.evalWires, ArithGate.evalStep]
  have hrep : F_rep.evalScalar (RingHom.id R) x = 1 + 1 := by
    have hsh : HasShape C C.output (.unary .leaf) := ⟨0, 0, rfl, Or.inr ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩⟩
    exact ((cdm13_lem_8 C ⟨rfl, by simp [C]⟩ (.unary .leaf) hsh).2.2.2.2.2 (RingHom.id R) x).trans hC
  have hpub : F_pub.evalScalar (RingHom.id R) x = 1 := by
    let E := (GenTensorFormula.leaf (lem8VecE R 1 2)).eval (RingHom.id R) x
    let Eo := (GenTensorFormula.leaf (lem8VecEOut R 1 2 1)).eval (RingHom.id R) x
    let I := (lem8MatrixFormula C .leaf).eval (RingHom.id R) x
    let Mp := (GenTensorFormula.leaf (lem8PubAddTensor C)).eval (RingHom.id R) x
    let IM := contractStd I Mp
    let PM := contractStd E IM
    have hEd : E.dims = [2] := rfl
    have hEod : Eo.dims = [2] := rfl
    have hId : I.dims = [2, 2] := rfl
    have hMpd : Mp.dims = [2, 2, 2] := rfl
    have hIMd : IM.dims = [2, 2, 2] := rfl
    have hPMd : PM.dims = [2, 2] := rfl
    have hEoPMd : (contractStd Eo PM).dims = [2] := rfl
    have h1 : F_pub.eval (RingHom.id R) x = contractStd (contractStd Eo PM) E := rfl
    unfold GenTensorFormula.evalScalar; rw [h1]
    rw [(contractStd_vec_vec (T := contractStd Eo PM) (G := E) hEoPMd hEd).2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hL : ∀ j : Nat, j < 2 → (contractStd Eo PM).entry [j] = PM.entry [1, j] := fun j hj => by
      have hv : ValidIdx PM.dims.tail [j] := by rw [hPMd]; exact ⟨hj, trivial⟩
      have hce : (contractStd Eo PM).entry ([] ++ [j]) =
          ∑ k ∈ Finset.range 2, Eo.entry ([] ++ [k]) * PM.entry (k :: [j]) :=
        contractStd_entry_append (by simp [Tensor.dim, hEod]) trivial hv
      simp only [List.nil_append] at hce
      rw [hce, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : Eo.entry [0] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨by decide, trivial⟩
      have h1' : Eo.entry [1] = 1 := Tensor.mkNorm_entry_of_valid _ _ ⟨by decide, trivial⟩
      rw [h0, h1']; ring
    have hE : ∀ j : Nat, j < 2 → E.entry [j] = 1 := fun j hj =>
      Tensor.mkNorm_entry_of_valid _ _ ⟨hj, trivial⟩
    rw [hL 0 (by decide), hL 1 (by decide), hE 0 (by decide), hE 1 (by decide)]
    have hc0 : 0 < C.size := Nat.zero_lt_succ 1
    have hc1 : 1 < C.size := Nat.lt_succ_self 1
    have hEd1 : 1 ≤ E.dim := by simp [Tensor.dim, hEd]
    have hEL : ValidIdx E.dims.dropLast [] := trivial
    have hPM0 : PM.entry ([] ++ [1, 0]) =
        ∑ a ∈ Finset.range 2, E.entry ([] ++ [a]) * IM.entry (a :: [1, 0]) :=
      contractStd_entry_append hEd1 hEL ⟨hc1, hc0, trivial⟩
    have hPM1 : PM.entry ([] ++ [1, 1]) =
        ∑ a ∈ Finset.range 2, E.entry ([] ++ [a]) * IM.entry (a :: [1, 1]) :=
      contractStd_entry_append hEd1 hEL ⟨hc1, hc1, trivial⟩
    simp only [List.nil_append] at hPM0 hPM1
    simp only [hPM0, hPM1, Finset.sum_range_succ, Finset.sum_range_zero,
      hE 0 (by decide), hE 1 (by decide)]
    have hIM : ∀ a j : Nat, a < 2 → j < 2 →
        IM.entry [a, 1, j] = I.entry [a, 0] * Mp.entry [0, 1, j] +
          I.entry [a, 1] * Mp.entry [1, 1, j] := fun a j ha hj => by
      have ha' : a < C.size := ha
      have hj' : j < C.size := hj
      have hce : IM.entry ([a] ++ [1, j]) =
          ∑ p ∈ Finset.range 2, I.entry ([a] ++ [p]) * Mp.entry (p :: [1, j]) :=
        contractStd_entry_append (by simp [Tensor.dim, hId]) ⟨ha', trivial⟩ ⟨hc1, hj', trivial⟩
      simp only [List.singleton_append] at hce
      have hId0 : I.dims.getD (I.dim - 1) 0 = 2 := rfl
      rw [hce, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hIM 0 0 (by decide) (by decide), hIM 1 0 (by decide) (by decide),
      hIM 0 1 (by decide) (by decide), hIM 1 1 (by decide) (by decide)]
    have hI00 : I.entry [0, 0] = 1 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc0, trivial⟩
    have hI01 : I.entry [0, 1] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc1, trivial⟩
    have hI10 : I.entry [1, 0] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc1, hc0, trivial⟩
    have hI11 : I.entry [1, 1] = 0 := Tensor.mkNorm_entry_of_valid _ _ ⟨hc1, hc1, trivial⟩
    have hM010 : Mp.entry [0, 1, 0] = 0 :=
      Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc1, hc0, trivial⟩
    have hM011 : Mp.entry [0, 1, 1] = 1 :=
      Tensor.mkNorm_entry_of_valid _ _ ⟨hc0, hc1, hc1, trivial⟩
    rw [hI00, hI01, hI10, hI11, hM010, hM011]; ring
  refine ⟨hpub, hrep, hC, ?_⟩
  rw [hpub, hC]; intro heq
  have hsub : (1 : R) - 1 = (1 + 1) - 1 := congrArg (fun a : R => a - 1) heq
  rw [sub_self, add_sub_cancel_right] at hsub
  exact one_ne_zero hsub.symm

/-- **CDM '13 Theorem 6 (`VP ⊆ TensorStd(maxdim ≤ 3)`):**
Every polynomial family `P ∈ InVP R` is computed by polynomial-size standard `{*}`-formulas of
maximal dimension at most `3`. -/
theorem cdm13_thm_6 {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (hVP : PNP.IdealProofSystem.InVP R P) : InTensorStdMaxDim R 3 P := by
  obtain ⟨C', T, cC, kC, cT, kT, hwf, hsh, hCsz, hTsz, hev⟩ := cdm13_prop_7_vp_common_tree hVP
  refine ⟨hVP.1, fun n => lem8ScalarFormula (C' n) (T n),
    4 * (9 * cC ^ 3 * cT + 2 * cC + 2), 3 * kC + kT, ?_, ?_, ?_, ?_⟩
  · intro n; exact (cdm13_lem_8 (C' n) (hwf n) (T n) (hsh n)).2.1
  · intro n; exact (cdm13_lem_8 (C' n) (hwf n) (T n) (hsh n)).2.2.2.1
  · intro n
    have h8 := cdm13_lem_8 (C' n) (hwf n) (T n) (hsh n)
    have hin : (lem8ScalarFormula (C' n) (T n)).inputDim ≤ 3 :=
      le_trans (GenTensorFormula.inputDim_le_maxdim _) h8.2.2.2.1
    have hrep := GenTensorFormula.repSize_le_of_inputDim_le h8.1 hin
    have hpow : 1 ≤ (n + 2) ^ (3 * kC + kT) := Nat.one_le_pow _ _ (by omega)
    have hraw_b : 9 * (C' n).size ^ 3 * (T n).size + 2 * (C' n).size + 2 ≤
        (9 * cC ^ 3 * cT + 2 * cC + 2) * (n + 2) ^ (3 * kC + kT) := by
      have h1 : 9 * (C' n).size ^ 3 * (T n).size ≤
          9 * cC ^ 3 * cT * (n + 2) ^ (3 * kC + kT) := by
        calc 9 * (C' n).size ^ 3 * (T n).size
            ≤ 9 * (cC * (n + 2) ^ kC) ^ 3 * (cT * (n + 2) ^ kT) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (hCsz n) 3)) (hTsz n)
          _ = 9 * cC ^ 3 * cT * (n + 2) ^ (3 * kC + kT) := by
              rw [mul_pow, ← pow_mul, pow_add]; ring
      have h2 : 2 * (C' n).size ≤ 2 * cC * (n + 2) ^ (3 * kC + kT) := by
        calc 2 * (C' n).size ≤ 2 * (cC * (n + 2) ^ kC) := Nat.mul_le_mul_left 2 (hCsz n)
          _ ≤ 2 * (cC * (n + 2) ^ (3 * kC + kT)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cC
                (Nat.pow_le_pow_right (by omega) (by omega)))
          _ = 2 * cC * (n + 2) ^ (3 * kC + kT) := by ring
      have h3 : 2 ≤ 2 * (n + 2) ^ (3 * kC + kT) := by omega
      rw [Nat.add_mul, Nat.add_mul]; omega
    calc (lem8ScalarFormula (C' n) (T n)).repSize
        ≤ 4 * (lem8ScalarFormula (C' n) (T n)).rawSize := hrep
      _ ≤ 4 * ((9 * cC ^ 3 * cT + 2 * cC + 2) * (n + 2) ^ (3 * kC + kT)) :=
          Nat.mul_le_mul_left 4 (le_trans h8.2.2.2.2.1 hraw_b)
      _ = 4 * (9 * cC ^ 3 * cT + 2 * cC + 2) * (n + 2) ^ (3 * kC + kT) := by ring
  · intro n
    have h8 := cdm13_lem_8 (C' n) (hwf n) (T n) (hsh n)
    exact ⟨h8.1, h8.2.2.1, fun ι x => (h8.2.2.2.2.2 ι x).trans (hev ι n x)⟩

/-! ## Section 4: Shared Multi-Output Circuit Lowering Helpers -/

/-- Convert a `TensorAtom R v` to an input `ArithGate R v`. -/
def atomToGate {R : Type} {v : Nat} : TensorAtom R v → ArithGate R v
  | .const c => .const c
  | .var i => .var i

/-- Uniform fixed-stride `flatMap` length and indexing helper. -/
theorem flatMap_range_uniform {α : Type} (blk : Nat → List α) (step : Nat)
    (hlen : ∀ p, (blk p).length = step) :
    (∀ q, ((List.range q).flatMap blk).length = q * step) ∧
    (∀ q p t (hp : p < q) (ht : t < step),
      GetElem.getElem ((List.range q).flatMap blk) (p * step + t) (by
        have hfl : ((List.range q).flatMap blk).length = q * step := by
          clear hp; induction q with
          | zero => rw [Nat.zero_mul]; rfl
          | succ q ih =>
              rw [List.range_succ, List.flatMap_append, List.length_append, ih,
                List.flatMap_singleton, hlen, Nat.add_mul, Nat.one_mul]
        rw [hfl]; have : (p + 1) * step ≤ q * step := Nat.mul_le_mul_right step hp
        rw [Nat.add_mul, Nat.one_mul] at this; omega) =
      GetElem.getElem (blk p) t (by rw [hlen]; exact ht)) := by
  have hfl : ∀ q, ((List.range q).flatMap blk).length = q * step := by
    intro q; induction q with
    | zero => rw [Nat.zero_mul]; rfl
    | succ q ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
          hlen, Nat.add_mul, Nat.one_mul]
  have hget? : ∀ q p t, p < q → t < step →
      GetElem?.getElem? ((List.range q).flatMap blk) (p * step + t) =
        GetElem?.getElem? (blk p) t := by
    intro q; induction q with
    | zero => intro p _ hp; exact absurd hp (Nat.not_lt_zero _)
    | succ q ih =>
        intro p t hp ht
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
        · have hlt_i : p * step + t < ((List.range q).flatMap blk).length := by
            rw [hfl]; have : (p + 1) * step ≤ q * step := Nat.mul_le_mul_right step hlt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [List.getElem?_append_left hlt_i]; exact ih p t hlt ht
        · rw [List.getElem?_append_right (by rw [hfl]; omega)]; simp [hfl]
  refine ⟨hfl, fun q p t hp ht => ?_⟩
  have h1 : p * step + t < ((List.range q).flatMap blk).length := by
    rw [hfl]; have : (p + 1) * step ≤ q * step := Nat.mul_le_mul_right step hp
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : t < (blk p).length := by rw [hlen]; exact ht
  have hq := hget? q p t hp ht
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hq
  exact Option.some.inj hq

end PNP.CDM13VPCaptureCore
