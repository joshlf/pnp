/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS16QBFExtendedCPForallRed
import PNP.BCMS16QBFCPMonotoneInterpolation
import PNP.HigherQBFProofComplexityAtlas
import PNP.QBFFregeHierarchySim

/-!
# Quantified Cutting Planes Hierarchy Separations (`BCMS '16`, Part 3)

This zero-Mathlib module establishes the proof-system simulations and unconditional QBF hierarchy
separations for `CP+∀red` and `semCP+∀red` from Beyersdorff, Chew, Mahajan, and Shukla
(*FSTTCS 2016*, LIPIcs 65, pp. 40:1–40:15, https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 ):

1. **Polynomial Simulation of `QU-Res` / `Q-Res` & Exponential `PHP` Separation (Section 1):**
   - **BCMS Lemma 7 (`qcp_p_simulates_quRes`, `qcp_p_simulates_qRes`):** every `QU-Res` and `Q-Res`
     refutation of a closed `PCNF Φ` compiles into `CP+∀red` in size `≤ (3 * |Φ.qprefix| + 2) * |π|`.
   - **BCMS Theorem 17 (`qcp_exponentially_stronger_than_quRes_and_qRes`):** `CP+∀red` is
     exponentially stronger than `QU-Res` and `Q-Res` via `PHP_n`.

2. **`CliqueCoClique` Witness & `Frege+∀red` Exponential Separation (Section 2):**
   - **BCMS Definition 14 Witness (`cliqueCoCliqueSplitQCP_in_class`,
     `cliqueCoCliquePCNF_tight_exp_lb`):** proves that `cliqueCoCliqueSplitQCP n k` inhabits
     `InCliqueCoCliqueClass n k` and yields `2 ^ Ω((n / log^2 n) ^ {1/6})` lower bounds directly on
     the closed genuine-QBF `PCNF` `cliqueCoCliquePCNF n (t ^ 2 + 1)`.
   - **BCMS Theorems 19 & 20 (`qfrege_cliqueCoClique_poly_refutation`,
     `qfrege_exponentially_separates_from_semQCP_and_qcp`):** explicit polynomial-size
     `Frege + ∀-red` refutation of `cliqueCoCliquePCNF n k` via the copycat formula strategy
     `r_{i, u} := q_{i, u}`, separating `Frege + ∀-red` exponentially from both `CP+∀red` and
     `semCP+∀red` on genuine QBFs alongside `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`.

## References

- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla (2016), *Understanding Cutting
  Planes for QBFs*, Proc. 36th FSTTCS, LIPIcs 65, pp. 40:1–40:15,
  https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 .
- Olaf Beyersdorff, Ilario Bonacina, Leroy Chew, and Ján Pich (2020), *Frege Systems for
  Quantified Boolean Logic*, Journal of the ACM 67(2):9:1–9:36, https://doi.org/10.1145/3381881 .
-/

set_option autoImplicit false

namespace PNP.BCMS16QBFCPHierarchySeparations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BrokenMosquitoScreenRealLB
open PNP.CuttingPlanesRealInterpolationCore
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.FHL16SeparationAndKSemCP
open PNP.TreeCPCommunicationCore
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.BCMS16QBFExtendedCPForallRed
open PNP.BCMS16QBFCPMonotoneInterpolation
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeGenuineTransfer
open PNP.FregeAndEFForallRedCore
open PNP.BBCPFregeForallRedDichotomy
open PNP.QBFFregeAC0Compile (schemaMaxTree)
open PNP.QParityFregeForallRedUpperBound (formSize_qClauseToPForm_le quRes_p_simulates_in_qFrege)
open PNP.QBFFregeHierarchySim (qTC0Frege_p_simulates_in_qFrege)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: BCMS Lemma 7 (`QU-Res ≤_p CP+∀red`) & Theorem 17 (`PHP` Separation) -/

/-! ### BCMS Lemma 7: `CP+∀red` `p`-Simulates `QU-Res` and `Q-Res` -/

/-- Canonical `{ -1, 0, +1 }` literal coefficient of prefix slot `i` in a clause `c`. -/
def canonLitCoeff (Φ : PCNF) (c : QClause) (i : Fin Φ.qprefix.length) : Int :=
  let v := (Φ.qprefix[i.val]'i.isLt).2
  if ({ var := v, sign := true } : QLit) ∈ c then 1
  else if ({ var := v, sign := false } : QLit) ∈ c then -1
  else 0

/-- Canonical deduplicated linear inequality associated to a clause `c` over `Φ.qprefix`. -/
def canonClauseIneq (Φ : PCNF) (c : QClause) : CPLineq Φ.qprefix.length where
  coeffs := canonLitCoeff Φ c
  rhs := 1 - intSum (List.finRange Φ.qprefix.length) (fun i =>
    if canonLitCoeff Φ c i < 0 then 1 else 0)

/-- Every canonical literal coefficient `canonLitCoeff Φ c i` takes values in `{ -1, 0, +1 }`. -/
theorem canonLitCoeff_bounds (Φ : PCNF) (c : QClause) (i : Fin Φ.qprefix.length) :
    canonLitCoeff Φ c i = 1 ∨ canonLitCoeff Φ c i = -1 ∨ canonLitCoeff Φ c i = 0 := by
  dsimp only [canonLitCoeff]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem pos_mem_of_canonLitCoeff_eq_one {Φ : PCNF} {c : QClause}
    {i : Fin Φ.qprefix.length} (h : canonLitCoeff Φ c i = 1) :
    ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∈ c := by
  dsimp only [canonLitCoeff] at h
  by_cases hp : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∈ c
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    by_cases hn : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∈ c
    · simp only [hn, ↓reduceIte] at h; omega
    · simp only [hn, ↓reduceIte] at h; omega

private theorem neg_mem_of_canonLitCoeff_eq_neg_one {Φ : PCNF} {c : QClause}
    {i : Fin Φ.qprefix.length} (h : canonLitCoeff Φ c i = -1) :
    ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∈ c := by
  dsimp only [canonLitCoeff] at h
  by_cases hp : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∈ c
  · simp only [hp, ↓reduceIte] at h; omega
  · simp only [hp, ↓reduceIte] at h
    by_cases hn : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∈ c
    · exact hn
    · simp only [hn, ↓reduceIte] at h; omega

private theorem canonLitCoeff_eq_zero_iff {Φ : PCNF} {c : QClause}
    (i : Fin Φ.qprefix.length) :
    canonLitCoeff Φ c i = 0 ↔
      ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∉ c ∧
      ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∉ c := by
  dsimp only [canonLitCoeff]
  by_cases hp : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∈ c
  · simp [hp]
  · by_cases hn : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∈ c
    · simp [hp, hn]
    · simp [hp, hn]

private theorem intSum_eq_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  calc intSum xs f = intSum xs (fun _ => (0 : Int)) := intSum_congr h
    _ = 0 := by rw [intSum_const, Int.mul_zero]

/-- The canonical clause inequality of the empty clause `[]` is a Cutting Planes contradiction (`0 ≥ 1`). -/
theorem canonClauseIneq_nil_isContradiction (Φ : PCNF) :
    (canonClauseIneq Φ []).isContradiction = true := by
  have hc0 : ∀ i : Fin Φ.qprefix.length, canonLitCoeff Φ [] i = 0 := by
    intro i; simp [canonLitCoeff]
  dsimp only [CPLineq.isContradiction, canonClauseIneq]
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun i _ => by simp [hc0 i], ?_⟩
  have hsum0 : intSum (List.finRange Φ.qprefix.length)
      (fun i => if canonLitCoeff Φ [] i < 0 then (1 : Int) else 0) = 0 :=
    intSum_eq_zero fun i _ => by rw [hc0 i]; rfl
  rw [hsum0]
  omega

/-- Ceiling division identity `⌈(1 - M · K) / M⌉ = 1 - K` for every integer `K` and `M ≥ 1`. -/
private theorem ceilDiv_one_sub_mul {M : Nat} (hM : 1 ≤ M) (K : Int) :
    ceilDiv (1 - (M : Int) * K) M = 1 - K := by
  dsimp only [ceilDiv]
  have hnum : -(1 - (M : Int) * K) = ((M : Int) - 1) + (M : Int) * (K - 1) := by ring
  have hne : (M : Int) ≠ 0 := by omega
  have h0 : (0 : Int) ≤ (M : Int) - 1 := by omega
  have hlt : (M : Int) - 1 < (M : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left ((M : Int) - 1) (K - 1) hne,
    Int.ediv_eq_zero_of_lt h0 hlt]
  omega

/-- Universal normalization gadget for BCMS Lemma 7: if line `curIdx = prev.length - 1` (`cur`)
has coefficients sign-consistent with `t = canonClauseIneq Φ c` bounded in magnitude by `M ≥ 1`
and `cur.rhs = 1 + ∑_{cur.coeffs i < 0} cur.coeffs i`, then `≤ 3 * n + 1` syntactic `CP` steps
derive `canonClauseIneq Φ c` at the last position. -/
private theorem normalizeToCanonClauseIneq (Φ : PCNF) (c : QClause) (M : Nat) (hM : 1 ≤ M)
    (prev : List (CPLineq Φ.qprefix.length)) (curIdx : Nat)
    (hidx : curIdx = prev.length - 1) (hpos : 0 < prev.length)
    (hsign : ∀ i : Fin Φ.qprefix.length,
      let t := canonLitCoeff Φ c i
      let a := (prev.getD curIdx (.zero Φ.qprefix.length)).coeffs i
      (t = 1 → 0 ≤ a ∧ a ≤ (M : Int)) ∧
      (t = -1 → -(M : Int) ≤ a ∧ a ≤ 0) ∧
      (t = 0 → a = 0))
    (hrhs : (prev.getD curIdx (.zero Φ.qprefix.length)).rhs =
      1 + intSum (List.finRange Φ.qprefix.length) (fun i =>
        let a := (prev.getD curIdx (.zero Φ.qprefix.length)).coeffs i
        if a < 0 then a else 0)) :
    ∃ ss : List (QCPStep Φ.qprefix.length),
      ss.length ≤ 3 * Φ.qprefix.length + 1 ∧
      qcpStepsValid false (pcnfToQCP Φ) prev ss ∧
      (qcpRun prev ss).getD (prev.length + ss.length - 1) (.zero Φ.qprefix.length) =
        canonClauseIneq Φ c := by
  let n := Φ.qprefix.length
  let cur := prev.getD curIdx (.zero n)
  let δ : Fin n → Int := fun i => (M : Int) * canonLitCoeff Φ c i - cur.coeffs i
  let adj := emitAdjustCoeffs δ curIdx (List.finRange n)
  have hadj := emitAdjustCoeffs_spec false (pcnfToQCP Φ) δ (List.finRange n) prev curIdx
    hidx hpos (List.nodup_finRange n)
  let prev1 := qcpRun prev adj
  let idx1 := prev.length + adj.length - 1
  have hprev1_len : prev1.length = prev.length + adj.length := qcpRun_length prev adj
  have hidx1_lt : idx1 < prev1.length := by omega
  let out1 := prev1.getD idx1 (.zero n)
  have hout1_c : ∀ i : Fin n, out1.coeffs i = (M : Int) * canonLitCoeff Φ c i := by
    intro i
    have h1 := hadj.2.2.1 i
    simp only [List.mem_finRange, ↓reduceIte] at h1
    change out1.coeffs i = cur.coeffs i + ((M : Int) * canonLitCoeff Φ c i - cur.coeffs i) at h1
    omega
  have hout1_r : out1.rhs =
      1 - (M : Int) * intSum (List.finRange n) (fun i =>
        if canonLitCoeff Φ c i < 0 then 1 else 0) := by
    have h2 := hadj.2.2.2
    change out1.rhs = cur.rhs + intSum (List.finRange n) (fun i => if δ i < 0 then δ i else 0) at h2
    have hrhs' : cur.rhs =
        1 + intSum (List.finRange n) (fun i => if cur.coeffs i < 0 then cur.coeffs i else 0) := hrhs
    rw [h2, hrhs', Int.add_assoc, ← intSum_add]
    have hterm : intSum (List.finRange n)
        (fun i => (if cur.coeffs i < 0 then cur.coeffs i else 0) + (if δ i < 0 then δ i else 0)) =
        intSum (List.finRange n)
          (fun i => -((M : Int) * (if canonLitCoeff Φ c i < 0 then 1 else 0))) := by
      refine intSum_congr fun i _ => ?_
      have hs : (canonLitCoeff Φ c i = 1 → 0 ≤ cur.coeffs i ∧ cur.coeffs i ≤ (M : Int)) ∧
          (canonLitCoeff Φ c i = -1 → -(M : Int) ≤ cur.coeffs i ∧ cur.coeffs i ≤ 0) ∧
          (canonLitCoeff Φ c i = 0 → cur.coeffs i = 0) := hsign i
      change (if cur.coeffs i < 0 then cur.coeffs i else 0) +
          (if (M : Int) * canonLitCoeff Φ c i - cur.coeffs i < 0 then
            (M : Int) * canonLitCoeff Φ c i - cur.coeffs i else 0) =
        -((M : Int) * (if canonLitCoeff Φ c i < 0 then 1 else 0))
      rcases canonLitCoeff_bounds Φ c i with ht1 | htneg | ht0
      · obtain ⟨ha0, haM⟩ := hs.1 ht1
        rw [ht1]
        split_ifs <;> omega
      · obtain ⟨haM, ha0⟩ := hs.2.1 htneg
        rw [htneg]
        split_ifs <;> omega
      · have ha0 := hs.2.2 ht0
        rw [ht0, ha0]
        split_ifs <;> omega
    rw [hterm, intSum_neg, intSum_mul_left]
    omega
  -- Emit one final `.div M idx1` step
  have hdiv_val : (QCPStep.div M idx1).Valid false (pcnfToQCP Φ) prev1 := by
    refine ⟨hidx1_lt, by omega, fun i => ?_⟩
    change out1.coeffs i % (M : Int) = 0
    rw [hout1_c i, Int.mul_emod_right]
  have hdiv_eq : out1.div M = canonClauseIneq Φ c := by
    have hc_eq : (fun i : Fin n => out1.coeffs i / (M : Int)) = canonLitCoeff Φ c := by
      funext i
      rw [hout1_c i, Int.mul_ediv_cancel_left _ (by omega : (M : Int) ≠ 0)]
    have hr_eq : ceilDiv out1.rhs M = (canonClauseIneq Φ c).rhs := by
      rw [hout1_r]
      exact ceilDiv_one_sub_mul hM _
    dsimp only [CPLineq.div]
    rw [hc_eq, hr_eq]
    rfl
  refine ⟨adj ++ [.div M idx1], ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    have hlen_adj : adj.length ≤ 3 * n := by
      simpa [adj, List.length_finRange] using hadj.1
    omega
  · rw [qcpStepsValid_append]
    exact ⟨hadj.2.1, hdiv_val, trivial⟩
  · rw [qcpRun_append]
    dsimp only [qcpRun, QCPStep.ineq]
    have hlast_idx : prev.length + (adj ++ [QCPStep.div M idx1]).length - 1 = prev1.length := by
      rw [List.length_append, List.length_singleton, hprev1_len]; omega
    rw [hlast_idx]
    change (prev1 ++ [out1.div M]).getD prev1.length (.zero n) = canonClauseIneq Φ c
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hdiv_eq]

/-- Helper lookup: every variable `v ∈ prefixVars Φ.qprefix` sits at a unique index
`i : Fin Φ.qprefix.length` with `(Φ.qprefix[i.val]).2 = v`, `levelOf Φ.qprefix v = i.val`, and
`quantOf Φ.qprefix v = some (Φ.qprefix[i.val]).1`. -/
private theorem prefix_slot_of_mem (Φ : PCNF) {v : Nat} (hv : v ∈ prefixVars Φ.qprefix) :
    ∃ i : Fin Φ.qprefix.length,
      (Φ.qprefix[i.val]'i.isLt).2 = v ∧
      levelOf Φ.qprefix v = i.val ∧
      quantOf Φ.qprefix v = some (Φ.qprefix[i.val]'i.isLt).1 := by
  have haux : ∀ (P : Prefix), (P.map Prod.snd).Nodup → v ∈ P.map Prod.snd →
      ∃ i : Fin P.length,
        (P[i.val]'i.isLt).2 = v ∧
        levelOf P v = i.val ∧
        quantOf P v = some (P[i.val]'i.isLt).1 := by
    intro P
    induction P with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
        intro hnd hm
        rcases hd with ⟨q, w⟩
        rcases List.nodup_cons.mp hnd with ⟨hwnot, hnd'⟩
        rcases List.mem_cons.mp hm with hvw | hrest
        · dsimp only at hvw; subst hvw
          refine ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, ?_, ?_⟩
          · simp [levelOf]
          · simp [quantOf]
        · have hne : v ≠ w := fun h => hwnot (h ▸ hrest)
          obtain ⟨j, hj2, hjlev, hjq⟩ := ih hnd' hrest
          refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj2, ?_, ?_⟩
          · dsimp only [levelOf]; simp [hne, hjlev]; omega
          · dsimp only [quantOf]; simp [hne, hjq]
  exact haux Φ.qprefix Φ.wf_prefix hv

private theorem prefix_slot_unique (Φ : PCNF) (i j : Fin Φ.qprefix.length)
    (heq : (Φ.qprefix[i.val]'i.isLt).2 = (Φ.qprefix[j.val]'j.isLt).2) : i = j := by
  let vs := Φ.qprefix.map Prod.snd
  have hnd := List.nodup_iff_injective_getElem.mp Φ.wf_prefix
  have hi_lt : i.val < vs.length := by simp [vs, i.isLt]
  have hj_lt : j.val < vs.length := by simp [vs, j.isLt]
  have h1 : vs[i.val]'hi_lt = vs[j.val]'hj_lt := by simp [vs, heq]
  have hfin : (⟨i.val, hi_lt⟩ : Fin vs.length) = ⟨j.val, hj_lt⟩ := hnd h1
  exact Fin.ext (congrArg (fun x : Fin vs.length => x.val) hfin)

/-- Decompose `qclauseToCPLineq Φ c` on a non-tautological closed clause `c`: coefficients are
bounded in magnitude by `c.length` with exact sign agreement with `canonLitCoeff Φ c`, and
`rhs = 1 + ∑_{coeffs i < 0} coeffs i`. -/
private theorem qclauseToCPLineq_nonTaut_props (Φ : PCNF) (c : QClause)
    (hnt : isNonTaut c = true) (hcov : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) :
    let lq := qclauseToCPLineq Φ c
    (∀ i : Fin Φ.qprefix.length,
      let t := canonLitCoeff Φ c i
      (t = 1 → 0 ≤ lq.coeffs i ∧ lq.coeffs i ≤ (c.length + 1 : Nat)) ∧
      (t = -1 → -((c.length + 1 : Nat) : Int) ≤ lq.coeffs i ∧ lq.coeffs i ≤ 0) ∧
      (t = 0 → lq.coeffs i = 0)) ∧
    lq.rhs = 1 + intSum (List.finRange Φ.qprefix.length) (fun i =>
      if lq.coeffs i < 0 then lq.coeffs i else 0) := by
  intro lq
  have hcnt : ∀ (xs : List QLit) (v : Nat),
      intSum xs (fun l : QLit => if l.var == v then (1 : Int) else 0) ≤ (xs.length : Int) := by
    intro xs v
    induction xs with
    | nil => simp [intSum_nil]
    | cons x rest ih =>
        rw [intSum_cons, List.length_cons]
        have := ih
        split_ifs <;> omega
  have hpos_sum : ∀ (v : Nat),
      (∀ l ∈ c, l.var = v → l.sign = true) →
      intSum c (fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0) =
        intSum c (fun l => if l.var == v then (1 : Int) else 0) := by
    intro v hall
    refine intSum_congr fun l hl => ?_
    by_cases hv : l.var = v
    · simp [hv, hall l hl hv]
    · simp [hv]
  have hneg_sum : ∀ (v : Nat),
      (∀ l ∈ c, l.var = v → l.sign = false) →
      intSum c (fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0) =
        -intSum c (fun l => if l.var == v then (1 : Int) else 0) := by
    intro v hall
    rw [← intSum_neg]
    refine intSum_congr fun l hl => ?_
    by_cases hv : l.var = v
    · simp [hv, hall l hl hv]
    · simp [hv]
  have hmem_ge1 : ∀ (xs : List QLit) {l₀ : QLit}, l₀ ∈ xs →
      1 ≤ intSum xs (fun l => if l.var == l₀.var then (1 : Int) else 0) := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
        intro l₀ hl₀
        rw [intSum_cons]
        have htl_nn : 0 ≤ intSum tl (fun l => if l.var == l₀.var then (1 : Int) else 0) := by
          clear ih hl₀
          induction tl with
          | nil => simp [intSum_nil]
          | cons y ys ihy => rw [intSum_cons]; split_ifs <;> omega
        rcases List.mem_cons.mp hl₀ with rfl | hrest
        · simp only [beq_self_eq_true, ↓reduceIte]; omega
        · have h1 := ih hrest
          split_ifs <;> omega
  have hsign : ∀ i : Fin Φ.qprefix.length,
      let t := canonLitCoeff Φ c i
      (t = 1 → 0 ≤ lq.coeffs i ∧ lq.coeffs i ≤ (c.length + 1 : Nat)) ∧
      (t = -1 → -((c.length + 1 : Nat) : Int) ≤ lq.coeffs i ∧ lq.coeffs i ≤ 0) ∧
      (t = 0 → lq.coeffs i = 0) := by
    intro i
    let v := (Φ.qprefix[i.val]'i.isLt).2
    have hcoeff_def : lq.coeffs i =
        intSum c (fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0) := rfl
    refine ⟨fun ht1 => ?_, fun htneg => ?_, fun ht0 => ?_⟩
    · have hpos_mem := pos_mem_of_canonLitCoeff_eq_one ht1
      have hall_pos : ∀ l ∈ c, l.var = v → l.sign = true := by
        intro l hl hlv
        cases hls : l.sign
        · exfalso
          have hneg_mem : ({ var := v, sign := false } : QLit) ∈ c := by
            have : l = ⟨v, false⟩ := by cases l; simp_all
            rwa [← this]
          exact nonTaut_no_complementary hnt hpos_mem hneg_mem
        · rfl
      rw [hcoeff_def, hpos_sum v hall_pos]
      have hge1 : 1 ≤ intSum c (fun l => if l.var == v then (1 : Int) else 0) := hmem_ge1 c hpos_mem
      have hle := hcnt c v
      omega
    · have hneg_mem := neg_mem_of_canonLitCoeff_eq_neg_one htneg
      have hall_neg : ∀ l ∈ c, l.var = v → l.sign = false := by
        intro l hl hlv
        cases hls : l.sign
        · rfl
        · exfalso
          have hpos_mem : ({ var := v, sign := true } : QLit) ∈ c := by
            have : l = ⟨v, true⟩ := by cases l; simp_all
            rwa [← this]
          exact nonTaut_no_complementary hnt hpos_mem hneg_mem
      rw [hcoeff_def, hneg_sum v hall_neg]
      have hge1 : 1 ≤ intSum c (fun l => if l.var == v then (1 : Int) else 0) := hmem_ge1 c hneg_mem
      have hle := hcnt c v
      omega
    · obtain ⟨hp_not, hn_not⟩ := (canonLitCoeff_eq_zero_iff i).mp ht0
      have hnone : ∀ l ∈ c, l.var ≠ v := by
        intro l hl hlv
        cases hls : l.sign
        · apply hn_not; have : l = ⟨v, false⟩ := by cases l; simp_all
          rwa [← this]
        · apply hp_not; have : l = ⟨v, true⟩ := by cases l; simp_all
          rwa [← this]
      rw [hcoeff_def]
      exact intSum_eq_zero fun l hl => by simp [hnone l hl]
  refine ⟨hsign, ?_⟩
  -- Prove `lq.rhs = 1 + ∑_i (if lq.coeffs i < 0 then lq.coeffs i else 0)` via `intSum_comm`
  have hslot_neg : ∀ i : Fin Φ.qprefix.length,
      (if lq.coeffs i < 0 then lq.coeffs i else 0) =
        intSum c (fun l =>
          if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then 0 else -1) else 0) := by
    intro i
    let v := (Φ.qprefix[i.val]'i.isLt).2
    by_cases hn : ({ var := v, sign := false } : QLit) ∈ c
    · have hp_not : ({ var := v, sign := true } : QLit) ∉ c :=
        fun hp => nonTaut_no_complementary hnt hp hn
      have hall_neg : ∀ l ∈ c, l.var = v → l.sign = false := by
        intro l hl hlv
        cases hls : l.sign
        · rfl
        · exfalso; apply hp_not
          have : l = ⟨v, true⟩ := by cases l; simp_all
          rwa [← this]
      have hge1 := hmem_ge1 c hn
      dsimp only at hge1
      have hce : lq.coeffs i = -intSum c (fun l => if l.var == v then (1 : Int) else 0) :=
        hneg_sum v hall_neg
      have hlt0 : lq.coeffs i < 0 := by omega
      simp only [hlt0, ↓reduceIte]
      rw [hce, ← intSum_neg]
      refine intSum_congr fun l hl => ?_
      change _ = if l.var == v then (if l.sign then 0 else -1) else 0
      by_cases hv : l.var = v
      · simp [hv, hall_neg l hl hv]
      · simp [hv]
    · have hall_pos : ∀ l ∈ c, l.var = v → l.sign = true := by
        intro l hl hlv
        cases hls : l.sign
        · exfalso; apply hn
          have : l = ⟨v, false⟩ := by cases l; simp_all
          rwa [← this]
        · rfl
      have hce : lq.coeffs i = intSum c (fun l => if l.var == v then (1 : Int) else 0) :=
        hpos_sum v hall_pos
      have hnn : 0 ≤ intSum c (fun l => if l.var == v then (1 : Int) else 0) := by
        clear * -
        induction c with
        | nil => simp [intSum_nil]
        | cons x xs ih => rw [intSum_cons]; split_ifs <;> omega
      have hnlt : ¬(lq.coeffs i < 0) := by omega
      simp only [hnlt, ↓reduceIte]
      refine (intSum_eq_zero fun l hl => ?_).symm
      change (if l.var == v then (if l.sign then (0 : Int) else -1) else 0) = 0
      by_cases hv : l.var = v
      · simp [hv, hall_pos l hl hv]
      · simp [hv]
  have hsum_eq : intSum (List.finRange Φ.qprefix.length)
      (fun i => if lq.coeffs i < 0 then lq.coeffs i else 0) =
      -intSum c (fun l => if l.sign then (0 : Int) else 1) := by
    have h1 : intSum (List.finRange Φ.qprefix.length)
        (fun i => if lq.coeffs i < 0 then lq.coeffs i else 0) =
        intSum (List.finRange Φ.qprefix.length) (fun i =>
          intSum c (fun l =>
            if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then 0 else -1) else 0)) :=
      intSum_congr fun i _ => hslot_neg i
    rw [h1, intSum_comm, ← intSum_neg]
    refine intSum_congr fun l hl => ?_
    obtain ⟨i₀, hi₀_var, _, _⟩ := prefix_slot_of_mem Φ (hcov l hl)
    have hsingle : ∀ (xs : List (Fin Φ.qprefix.length)), xs.Nodup → i₀ ∈ xs →
        intSum xs (fun i =>
          if l.var == (Φ.qprefix[i.val]'i.isLt).2 then (if l.sign then (0 : Int) else -1) else 0) =
          (if l.sign then 0 else -1) := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons x rest ih =>
          intro hnd hm
          rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
          rw [intSum_cons]
          rcases List.mem_cons.mp hm with rfl | hrest
          · have hrest0 : intSum rest (fun i =>
                if l.var == (Φ.qprefix[i.val]'i.isLt).2 then
                  (if l.sign then (0 : Int) else -1) else 0) = 0 := by
              refine intSum_eq_zero fun j hj => ?_
              have hne : l.var ≠ (Φ.qprefix[j.val]'j.isLt).2 := by
                intro heq
                have hij : i₀ = j := prefix_slot_unique Φ i₀ j (hi₀_var.trans heq)
                exact hxnot (hij ▸ hj)
              simp [hne]
            rw [hrest0, Int.add_zero]
            simp [hi₀_var]
          · have hx_ne : l.var ≠ (Φ.qprefix[x.val]'x.isLt).2 := by
              intro heq
              have hij : i₀ = x := prefix_slot_unique Φ i₀ x (hi₀_var.trans heq)
              exact hxnot (hij ▸ hrest)
            have hbf : (l.var == (Φ.qprefix[x.val]'x.isLt).2) = false := decide_eq_false hx_ne
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
            exact ih hnd' hrest
    rw [hsingle (List.finRange Φ.qprefix.length) (List.nodup_finRange _) (List.mem_finRange i₀)]
    cases l.sign <;> rfl
  change lq.rhs = 1 + intSum (List.finRange Φ.qprefix.length)
    (fun i => if lq.coeffs i < 0 then lq.coeffs i else 0)
  rw [hsum_eq]
  dsimp only [lq, qclauseToCPLineq]
  omega

/-- Helper: split `intSum (List.finRange n) f` into `f u` plus `∑_{i ≠ u} f i`. -/
private theorem intSum_finRange_split {n : Nat} (f : Fin n → Int) (u : Fin n) :
    intSum (List.finRange n) f =
      f u + intSum (List.finRange n) (fun i => if i == u then 0 else f i) := by
  have hsplit : intSum (List.finRange n) f =
      intSum (List.finRange n) (fun i => if i == u then f u else 0) +
      intSum (List.finRange n) (fun i => if i == u then 0 else f i) := by
    rw [← intSum_add]
    refine intSum_congr fun i _ => ?_
    by_cases h : i = u
    · subst h; simp
    · simp [h]
  have hsingle : ∀ (xs : List (Fin n)), xs.Nodup → u ∈ xs →
      intSum xs (fun i => if i == u then f u else 0) = f u := by
    intro xs
    induction xs with
    | nil => intro _ hm; cases hm
    | cons x rest ih =>
        intro hnd hm
        rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
        rw [intSum_cons]
        rcases List.mem_cons.mp hm with hxu | hrest
        · subst hxu
          have hz : intSum rest (fun i => if i == u then f u else 0) = 0 :=
            intSum_eq_zero fun y hy => by
              have hne : y ≠ u := fun h => hxnot (h ▸ hy)
              simp [hne]
          rw [hz, Int.add_zero]; simp
        · have hne : x ≠ u := fun h => hxnot (h ▸ hrest)
          have hbf : (x == u) = false := decide_eq_false hne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
          exact ih hnd' hrest
  rw [hsplit, hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)]

/-- Valid `QBFResStep` preserves non-tautologicality and prefix-variable coverage. -/
private theorem quresStep_preserves_wf {allow : Bool} {Φ : PCNF} {prev : List QClause}
    {s : QBFResStep}
    (hprev : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix)
    (hv : s.isValid allow Φ prev = true) :
    isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.2, Φ.wf_matrix c hv.1⟩
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨_, _⟩, hc_sub⟩, hnt⟩ := hv
        have hc₀_wf := hprev c₀ (List.mem_of_getElem? hget)
        exact ⟨hnt, fun l hl => hc₀_wf.2 l (hc_sub l hl).1⟩
  | resolve pivot iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hc_sub⟩, hnt⟩ := hv
          have hL_wf := hprev cL (List.mem_of_getElem? hL)
          have hR_wf := hprev cR (List.mem_of_getElem? hR)
          refine ⟨hnt, fun l hl => ?_⟩
          rcases hc_sub l hl with h1 | h2
          · exact hL_wf.2 l h1.1
          · exact hR_wf.2 l h2.1

/-- Single-step compilation of a valid `QU-Res` step into at least `1` and at most
`3 * Φ.qprefix.length + 2` valid `CP+∀red` steps whose final line is `canonClauseIneq Φ s.clause`. -/
private theorem simulateQUResStep (Φ : PCNF) (prevCl : List QClause)
    (qcpPrev : List (CPLineq Φ.qprefix.length)) (lineMap : Nat → Nat)
    (hprev_wf : ∀ d ∈ prevCl, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix)
    (hmap : ∀ (k : Nat) (hk : k < prevCl.length),
      lineMap k < qcpPrev.length ∧
      qcpPrev.getD (lineMap k) (.zero Φ.qprefix.length) = canonClauseIneq Φ (prevCl[k]'hk))
    (s : QBFResStep) (hv : s.isValid true Φ prevCl = true) :
    ∃ ss : List (QCPStep Φ.qprefix.length),
      1 ≤ ss.length ∧
      ss.length ≤ 3 * Φ.qprefix.length + 2 ∧
      qcpStepsValid false (pcnfToQCP Φ) qcpPrev ss ∧
      (qcpRun qcpPrev ss).getD (qcpPrev.length + ss.length - 1) (.zero Φ.qprefix.length) =
        canonClauseIneq Φ s.clause := by
  let n := Φ.qprefix.length
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hc_mem, hc_nt⟩ := hv
      let s0 : QCPStep n := .axiomIneq (qclauseToCPLineq Φ c)
      have hs0_val : s0.Valid false (pcnfToQCP Φ) qcpPrev := List.mem_map_of_mem hc_mem
      let prev1 := qcpPrev ++ [qclauseToCPLineq Φ c]
      have hget1 : prev1.getD qcpPrev.length (.zero n) = qclauseToCPLineq Φ c := by
        simp [prev1, List.getD_eq_getElem?_getD]
      have hprops := qclauseToCPLineq_nonTaut_props Φ c hc_nt (Φ.wf_matrix c hc_mem)
      obtain ⟨ss1, hlen1, hval1, hout1⟩ := normalizeToCanonClauseIneq Φ c (c.length + 1)
        (by omega) prev1 qcpPrev.length (by simp [prev1]) (by simp [prev1])
        (by rw [hget1]; exact hprops.1) (by rw [hget1]; exact hprops.2)
      refine ⟨s0 :: ss1, by simp, by simp; omega, ⟨hs0_val, hval1⟩, ?_⟩
      dsimp only [qcpRun, s0, QCPStep.ineq]
      have hidx : qcpPrev.length + (s0 :: ss1).length - 1 = prev1.length + ss1.length - 1 := by
        simp [prev1]
      rw [hidx]
      exact hout1
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hget : prevCl[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        have hidx_lt : idx < prevCl.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        have hc₀_eq : prevCl[idx]'hidx_lt = c₀ := by
          have := List.getElem?_eq_getElem hidx_lt
          rw [hget] at this; exact Option.some.inj this.symm
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨hu_univ, hlev⟩, hc₀_sub⟩, hc_sub⟩, hc_nt⟩ := hv
        have hu_mem : u ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu_univ
        obtain ⟨u_fin, hu_var, hu_lev, hu_q⟩ := prefix_slot_of_mem Φ hu_mem
        have hu_q_univ : (pcnfToQCP Φ).quant u_fin = .univ := by
          dsimp only [pcnfToQCP]
          rw [hu_univ] at hu_q
          exact Option.some.inj hu_q.symm
        obtain ⟨hqIdx_lt, hqIdx_line⟩ := hmap idx hidx_lt
        rw [hc₀_eq] at hqIdx_line
        have hstep_val : (QCPStep.univRed (lineMap idx) u_fin).Valid false (pcnfToQCP Φ) qcpPrev := by
          refine ⟨hqIdx_lt, hu_q_univ, fun x hx hex => ?_, fun h => by cases h⟩
          rw [hqIdx_line] at hx
          dsimp only [canonClauseIneq] at hx
          let vx := (Φ.qprefix[x.val]'x.isLt).2
          have hmem_c₀ : ∃ l ∈ c₀, l.var = vx := by
            rcases canonLitCoeff_bounds Φ c₀ x with h1 | hn1 | h0
            · exact ⟨⟨vx, true⟩, pos_mem_of_canonLitCoeff_eq_one h1, rfl⟩
            · exact ⟨⟨vx, false⟩, neg_mem_of_canonLitCoeff_eq_neg_one hn1, rfl⟩
            · exact (hx h0).elim
          obtain ⟨l, hl_c₀, hlv⟩ := hmem_c₀
          obtain ⟨x', hx'_var, hx'_lev, hx'_q⟩ :=
            prefix_slot_of_mem Φ ((hprev_wf c₀ (List.mem_of_getElem? hget)).2 l hl_c₀)
          have hxx' : x = x' := prefix_slot_unique Φ x x' (hlv.symm.trans hx'_var.symm)
          subst hxx'
          have hq_ex : quantOf Φ.qprefix l.var = some .exist := by
            rw [hx'_q]; dsimp only [pcnfToQCP] at hex; rw [hex]
          rcases hlev l hl_c₀ with hnot | hlt_lev
          · rw [hq_ex] at hnot; simp at hnot
          · rw [hx'_lev, hu_lev] at hlt_lev; exact hlt_lev
        -- Show `cpUnivRed (canonClauseIneq Φ c₀) u_fin = canonClauseIneq Φ c` directly!
        have hout_eq : cpUnivRed (canonClauseIneq Φ c₀) u_fin = canonClauseIneq Φ c := by
          have hc_lit_iff : ∀ (i : Fin n) (hi_ne : i ≠ u_fin) (b : Bool),
              (({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := b } : QLit) ∈ c₀ ↔
               ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := b } : QLit) ∈ c) := by
            intro i hi_ne b
            have hv_ne : (Φ.qprefix[i.val]'i.isLt).2 ≠ u := fun heq =>
              hi_ne (prefix_slot_unique Φ i u_fin (heq.trans hu_var.symm))
            constructor
            · intro hm0
              rcases hc₀_sub _ hm0 with heq | hmc
              · exact (hv_ne heq).elim
              · exact hmc
            · intro hmc
              exact (hc_sub _ hmc).1
          have hu_not_c : ∀ b : Bool,
              ({ var := (Φ.qprefix[u_fin.val]'u_fin.isLt).2, sign := b } : QLit) ∉ c := by
            intro b hmc
            exact (hc_sub _ hmc).2 hu_var
          have hcoeff_eq : ∀ i : Fin n,
              (cpUnivRed (canonClauseIneq Φ c₀) u_fin).coeffs i = canonLitCoeff Φ c i := by
            intro i
            dsimp only [cpUnivRed, canonClauseIneq]
            by_cases hiu : i = u_fin
            · subst hiu
              simp only [↓reduceIte]
              dsimp only [canonLitCoeff]
              simp [hu_not_c true, hu_not_c false]
            · simp only [hiu, ↓reduceIte]
              dsimp only [canonLitCoeff]
              by_cases hp : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∈ c₀
              · have hpc := (hc_lit_iff i hiu true).mp hp
                simp [hp, hpc]
              · have hpnc : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := true } : QLit) ∉ c :=
                  fun h => hp ((hc_lit_iff i hiu true).mpr h)
                by_cases hn : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∈ c₀
                · have hnc := (hc_lit_iff i hiu false).mp hn
                  simp [hp, hpnc, hn, hnc]
                · have hnnc : ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := false } : QLit) ∉ c :=
                    fun h => hn ((hc_lit_iff i hiu false).mpr h)
                  simp [hp, hpnc, hn, hnnc]
          have hrhs_eq : (cpUnivRed (canonClauseIneq Φ c₀) u_fin).rhs =
              (canonClauseIneq Φ c).rhs := by
            change (if canonLitCoeff Φ c₀ u_fin < 0 then
                (1 - intSum (List.finRange Φ.qprefix.length)
                  (fun i => if canonLitCoeff Φ c₀ i < 0 then 1 else 0)) - canonLitCoeff Φ c₀ u_fin
              else
                1 - intSum (List.finRange Φ.qprefix.length)
                  (fun i => if canonLitCoeff Φ c₀ i < 0 then 1 else 0)) =
              1 - intSum (List.finRange Φ.qprefix.length)
                (fun i => if canonLitCoeff Φ c i < 0 then 1 else 0)
            rw [intSum_finRange_split (fun i => if canonLitCoeff Φ c₀ i < 0 then 1 else 0) u_fin,
              intSum_finRange_split (fun i => if canonLitCoeff Φ c i < 0 then 1 else 0) u_fin]
            have hu_c0 : canonLitCoeff Φ c u_fin = 0 := by
              rw [← hcoeff_eq u_fin]; simp [cpUnivRed]
            have hrest_eq : intSum (List.finRange Φ.qprefix.length)
                (fun i => if i == u_fin then 0 else if canonLitCoeff Φ c₀ i < 0 then (1 : Int) else 0) =
                intSum (List.finRange Φ.qprefix.length)
                (fun i => if i == u_fin then 0 else if canonLitCoeff Φ c i < 0 then (1 : Int) else 0) := by
              refine intSum_congr fun i _ => ?_
              by_cases hiu : i = u_fin
              · subst hiu; simp
              · have hce : canonLitCoeff Φ c₀ i = canonLitCoeff Φ c i := by
                  have h1 := hcoeff_eq i
                  dsimp only [cpUnivRed, canonClauseIneq] at h1
                  simpa [hiu] using h1
                simp [hiu, hce]
            rw [hrest_eq, hu_c0]
            rcases canonLitCoeff_bounds Φ c₀ u_fin with h1 | hneg | h0
            · rw [h1]; split_ifs <;> omega
            · rw [hneg]; split_ifs <;> omega
            · rw [h0]; split_ifs <;> omega
          cases h1 : cpUnivRed (canonClauseIneq Φ c₀) u_fin with | mk c1 r1 =>
          cases h2 : canonClauseIneq Φ c with | mk c2 r2 =>
          have hc_f : c1 = c2 := funext fun i => by
            have hci : (cpUnivRed (canonClauseIneq Φ c₀) u_fin).coeffs i =
                (canonClauseIneq Φ c).coeffs i := hcoeff_eq i
            rw [h1, h2] at hci; exact hci
          have hr_f : r1 = r2 := by rw [h1, h2] at hrhs_eq; exact hrhs_eq
          subst hc_f; subst hr_f; rfl
        refine ⟨[.univRed (lineMap idx) u_fin], by simp, by simp, ⟨hstep_val, trivial⟩, ?_⟩
        dsimp only [qcpRun, QCPStep.ineq]
        rw [hqIdx_line, hout_eq]
        have hidx : qcpPrev.length + 1 - 1 = qcpPrev.length := by omega
        simp [hidx, List.getD_eq_getElem?_getD]
  | resolve pivot iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hL : prevCl[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prevCl[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          have hiL_lt : iL < prevCl.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
          have hiR_lt : iR < prevCl.length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
          have hcL_eq : prevCl[iL]'hiL_lt = cL :=
            Option.some.inj ((List.getElem?_eq_getElem hiL_lt).symm.trans hL)
          have hcR_eq : prevCl[iR]'hiR_lt = cR :=
            Option.some.inj ((List.getElem?_eq_getElem hiR_lt).symm.trans hR)
          simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hv
          obtain ⟨⟨⟨⟨⟨⟨hpiv_mem, hp_in_L⟩, hnp_in_R⟩, hsL⟩, hsR⟩, hc_sub⟩, hc_nt⟩ := hv
          have hcL_nt : isNonTaut cL = true := (hprev_wf cL (List.mem_of_getElem? hL)).1
          have hcR_nt : isNonTaut cR = true := (hprev_wf cR (List.mem_of_getElem? hR)).1
          obtain ⟨p_fin, hp_var, _, _⟩ := prefix_slot_of_mem Φ hpiv_mem
          obtain ⟨hqL_lt, hqL_line⟩ := hmap iL hiL_lt
          obtain ⟨hqR_lt, hqR_line⟩ := hmap iR hiR_lt
          rw [hcL_eq] at hqL_line
          rw [hcR_eq] at hqR_line
          let curL := canonClauseIneq Φ cL
          let curR := canonClauseIneq Φ cR
          let sumLine := curL.add curR
          let s0 : QCPStep n := .add (lineMap iL) (lineMap iR)
          have hs0_val : s0.Valid false (pcnfToQCP Φ) qcpPrev := ⟨hqL_lt, hqR_lt⟩
          have hs0_ineq : s0.ineq qcpPrev = sumLine := by
            dsimp only [s0, QCPStep.ineq, sumLine]
            rw [hqL_line, hqR_line]
          let prev1 := qcpPrev ++ [sumLine]
          have hget1 : prev1.getD qcpPrev.length (.zero n) = sumLine := by
            simp [prev1, List.getD_eq_getElem?_getD]
          -- Verify pivot properties and sign-consistency of `sumLine` with `canonClauseIneq Φ c`!
          have hp_coeffL : canonLitCoeff Φ cL p_fin = 1 := by
            dsimp only [canonLitCoeff]; rw [hp_var]; simp [hp_in_L]
          have hp_coeffR : canonLitCoeff Φ cR p_fin = -1 := by
            have hp_not_R : ({ var := pivot, sign := true } : QLit) ∉ cR :=
              fun hp => nonTaut_no_complementary hcR_nt hp hnp_in_R
            dsimp only [canonLitCoeff]; rw [hp_var]
            simp [hp_not_R, hnp_in_R]
          have hp_not_c : ∀ b : Bool, ({ var := pivot, sign := b } : QLit) ∉ c := by
            intro b hmc
            rcases hc_sub _ hmc with ⟨hmL, hneL⟩ | ⟨hmR, hneR⟩
            · cases b with
              | true => exact hneL rfl
              | false => exact nonTaut_no_complementary hcL_nt hp_in_L hmL
            · cases b with
              | true => exact nonTaut_no_complementary hcR_nt hmR hnp_in_R
              | false => exact hneR rfl
          have hp_coeff_c : canonLitCoeff Φ c p_fin = 0 := by
            dsimp only [canonLitCoeff]; rw [hp_var]
            simp [hp_not_c true, hp_not_c false]
          have hlit_ne_p : ∀ (i : Fin n), i ≠ p_fin → ∀ b : Bool,
              (({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := b } : QLit) ∈ c ↔
               (({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := b } : QLit) ∈ cL ∨
                ({ var := (Φ.qprefix[i.val]'i.isLt).2, sign := b } : QLit) ∈ cR)) := by
            intro i hip b
            let v := (Φ.qprefix[i.val]'i.isLt).2
            have hv_ne : v ≠ pivot := fun heq =>
              hip (prefix_slot_unique Φ i p_fin (heq.trans hp_var.symm))
            constructor
            · intro hmc
              rcases hc_sub _ hmc with ⟨hmL, _⟩ | ⟨hmR, _⟩
              · exact Or.inl hmL
              · exact Or.inr hmR
            · intro hLR
              rcases hLR with hmL | hmR
              · rcases hsL _ hmL with heq | hmc
                · exfalso; exact hv_ne (congrArg QLit.var heq)
                · exact hmc
              · rcases hsR _ hmR with heq | hmc
                · exfalso; exact hv_ne (congrArg QLit.var heq)
                · exact hmc
          have hsign_sum : ∀ i : Fin n,
              let t := canonLitCoeff Φ c i
              let a := sumLine.coeffs i
              (t = 1 → 0 ≤ a ∧ a ≤ (2 : Nat)) ∧
              (t = -1 → -((2 : Nat) : Int) ≤ a ∧ a ≤ 0) ∧
              (t = 0 → a = 0) := by
            intro i
            by_cases hip : i = p_fin
            · rw [hip]
              have ha0 : sumLine.coeffs p_fin = 0 := by
                dsimp only [sumLine, CPLineq.add, curL, curR, canonClauseIneq]
                rw [hp_coeffL, hp_coeffR]; omega
              rw [hp_coeff_c, ha0]
              refine ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩
            · let v := (Φ.qprefix[i.val]'i.isLt).2
              have hiff_pos := hlit_ne_p i hip true
              have hiff_neg := hlit_ne_p i hip false
              refine ⟨fun ht1 => ?_, fun htneg => ?_, fun ht0 => ?_⟩
              · have hpos_c := pos_mem_of_canonLitCoeff_eq_one ht1
                have hneg_not_c : ({ var := v, sign := false } : QLit) ∉ c :=
                  fun hn => nonTaut_no_complementary hc_nt hpos_c hn
                have hneg_not_L : ({ var := v, sign := false } : QLit) ∉ cL :=
                  fun hn => hneg_not_c (hiff_neg.mpr (Or.inl hn))
                have hneg_not_R : ({ var := v, sign := false } : QLit) ∉ cR :=
                  fun hn => hneg_not_c (hiff_neg.mpr (Or.inr hn))
                have hL_b : 0 ≤ canonLitCoeff Φ cL i ∧ canonLitCoeff Φ cL i ≤ 1 := by
                  rcases canonLitCoeff_bounds Φ cL i with h1 | hn1 | h0
                  · rw [h1]; omega
                  · exact (hneg_not_L (neg_mem_of_canonLitCoeff_eq_neg_one hn1)).elim
                  · rw [h0]; omega
                have hR_b : 0 ≤ canonLitCoeff Φ cR i ∧ canonLitCoeff Φ cR i ≤ 1 := by
                  rcases canonLitCoeff_bounds Φ cR i with h1 | hn1 | h0
                  · rw [h1]; omega
                  · exact (hneg_not_R (neg_mem_of_canonLitCoeff_eq_neg_one hn1)).elim
                  · rw [h0]; omega
                dsimp only [sumLine, CPLineq.add, curL, curR, canonClauseIneq]
                omega
              · have hneg_c := neg_mem_of_canonLitCoeff_eq_neg_one htneg
                have hpos_not_c : ({ var := v, sign := true } : QLit) ∉ c :=
                  fun hp => nonTaut_no_complementary hc_nt hp hneg_c
                have hpos_not_L : ({ var := v, sign := true } : QLit) ∉ cL :=
                  fun hp => hpos_not_c (hiff_pos.mpr (Or.inl hp))
                have hpos_not_R : ({ var := v, sign := true } : QLit) ∉ cR :=
                  fun hp => hpos_not_c (hiff_pos.mpr (Or.inr hp))
                have hL_b : -1 ≤ canonLitCoeff Φ cL i ∧ canonLitCoeff Φ cL i ≤ 0 := by
                  rcases canonLitCoeff_bounds Φ cL i with h1 | hn1 | h0
                  · exact (hpos_not_L (pos_mem_of_canonLitCoeff_eq_one h1)).elim
                  · rw [hn1]; omega
                  · rw [h0]; omega
                have hR_b : -1 ≤ canonLitCoeff Φ cR i ∧ canonLitCoeff Φ cR i ≤ 0 := by
                  rcases canonLitCoeff_bounds Φ cR i with h1 | hn1 | h0
                  · exact (hpos_not_R (pos_mem_of_canonLitCoeff_eq_one h1)).elim
                  · rw [hn1]; omega
                  · rw [h0]; omega
                dsimp only [sumLine, CPLineq.add, curL, curR, canonClauseIneq]
                omega
              · obtain ⟨hpos_not_c, hneg_not_c⟩ := (canonLitCoeff_eq_zero_iff i).mp ht0
                have hL0 : canonLitCoeff Φ cL i = 0 :=
                  (canonLitCoeff_eq_zero_iff i).mpr
                    ⟨fun h => hpos_not_c (hiff_pos.mpr (Or.inl h)),
                     fun h => hneg_not_c (hiff_neg.mpr (Or.inl h))⟩
                have hR0 : canonLitCoeff Φ cR i = 0 :=
                  (canonLitCoeff_eq_zero_iff i).mpr
                    ⟨fun h => hpos_not_c (hiff_pos.mpr (Or.inr h)),
                     fun h => hneg_not_c (hiff_neg.mpr (Or.inr h))⟩
                dsimp only [sumLine, CPLineq.add, curL, curR, canonClauseIneq]
                rw [hL0, hR0]; omega
          have hrhs_sum : sumLine.rhs =
              1 + intSum (List.finRange Φ.qprefix.length) (fun i =>
                if sumLine.coeffs i < 0 then sumLine.coeffs i else 0) := by
            change (1 - intSum (List.finRange Φ.qprefix.length)
                (fun i => if canonLitCoeff Φ cL i < 0 then 1 else 0)) +
                (1 - intSum (List.finRange Φ.qprefix.length)
                (fun i => if canonLitCoeff Φ cR i < 0 then 1 else 0)) =
              1 + intSum (List.finRange Φ.qprefix.length) (fun i =>
                if canonLitCoeff Φ cL i + canonLitCoeff Φ cR i < 0 then
                  canonLitCoeff Φ cL i + canonLitCoeff Φ cR i else 0)
            rw [intSum_finRange_split (fun i => if canonLitCoeff Φ cL i < 0 then 1 else 0) p_fin,
              intSum_finRange_split (fun i => if canonLitCoeff Φ cR i < 0 then 1 else 0) p_fin,
              intSum_finRange_split
                (fun i => if canonLitCoeff Φ cL i + canonLitCoeff Φ cR i < 0 then
                  canonLitCoeff Φ cL i + canonLitCoeff Φ cR i else 0) p_fin]
            rw [hp_coeffL, hp_coeffR]
            have hrest : intSum (List.finRange Φ.qprefix.length) (fun i =>
                if i == p_fin then 0
                else if canonLitCoeff Φ cL i + canonLitCoeff Φ cR i < 0 then
                  canonLitCoeff Φ cL i + canonLitCoeff Φ cR i else 0) =
                -(intSum (List.finRange Φ.qprefix.length)
                    (fun i => if i == p_fin then 0 else if canonLitCoeff Φ cL i < 0 then 1 else 0) +
                  intSum (List.finRange Φ.qprefix.length)
                    (fun i => if i == p_fin then 0 else if canonLitCoeff Φ cR i < 0 then 1 else 0)) := by
              rw [← intSum_add, ← intSum_neg]
              refine intSum_congr fun i _ => ?_
              by_cases hip : i = p_fin
              · subst hip; simp
              · simp only [beq_iff_eq, hip, ↓reduceIte]
                rcases canonLitCoeff_bounds Φ c i with ht1 | htneg | ht0
                · have hp_c := pos_mem_of_canonLitCoeff_eq_one ht1
                  have hno_negL : canonLitCoeff Φ cL i ≠ -1 := fun hn1 =>
                    nonTaut_no_complementary hc_nt hp_c
                      ((hlit_ne_p i hip false).mpr (Or.inl (neg_mem_of_canonLitCoeff_eq_neg_one hn1)))
                  have hno_negR : canonLitCoeff Φ cR i ≠ -1 := fun hn1 =>
                    nonTaut_no_complementary hc_nt hp_c
                      ((hlit_ne_p i hip false).mpr (Or.inr (neg_mem_of_canonLitCoeff_eq_neg_one hn1)))
                  rcases canonLitCoeff_bounds Φ cL i with hL1 | hLn | hL0
                  · rcases canonLitCoeff_bounds Φ cR i with hR1 | hRn | hR0
                    · rw [hL1, hR1]; omega
                    · exact (hno_negR hRn).elim
                    · rw [hL1, hR0]; omega
                  · exact (hno_negL hLn).elim
                  · rcases canonLitCoeff_bounds Φ cR i with hR1 | hRn | hR0
                    · rw [hL0, hR1]; omega
                    · exact (hno_negR hRn).elim
                    · rw [hL0, hR0]; omega
                · have hn_c := neg_mem_of_canonLitCoeff_eq_neg_one htneg
                  have hno_posL : canonLitCoeff Φ cL i ≠ 1 := fun h1 =>
                    nonTaut_no_complementary hc_nt
                      ((hlit_ne_p i hip true).mpr (Or.inl (pos_mem_of_canonLitCoeff_eq_one h1))) hn_c
                  have hno_posR : canonLitCoeff Φ cR i ≠ 1 := fun h1 =>
                    nonTaut_no_complementary hc_nt
                      ((hlit_ne_p i hip true).mpr (Or.inr (pos_mem_of_canonLitCoeff_eq_one h1))) hn_c
                  rcases canonLitCoeff_bounds Φ cL i with hL1 | hLn | hL0
                  · exact (hno_posL hL1).elim
                  · rcases canonLitCoeff_bounds Φ cR i with hR1 | hRn | hR0
                    · exact (hno_posR hR1).elim
                    · rw [hLn, hRn]; omega
                    · rw [hLn, hR0]; omega
                  · rcases canonLitCoeff_bounds Φ cR i with hR1 | hRn | hR0
                    · exact (hno_posR hR1).elim
                    · rw [hL0, hRn]; omega
                    · rw [hL0, hR0]; omega
                · obtain ⟨hpos_not_c, hneg_not_c⟩ := (canonLitCoeff_eq_zero_iff i).mp ht0
                  have hL0 : canonLitCoeff Φ cL i = 0 :=
                    (canonLitCoeff_eq_zero_iff i).mpr
                      ⟨fun h => hpos_not_c (hlit_ne_p i hip true |>.mpr (Or.inl h)),
                       fun h => hneg_not_c (hlit_ne_p i hip false |>.mpr (Or.inl h))⟩
                  have hR0 : canonLitCoeff Φ cR i = 0 :=
                    (canonLitCoeff_eq_zero_iff i).mpr
                      ⟨fun h => hpos_not_c (hlit_ne_p i hip true |>.mpr (Or.inr h)),
                       fun h => hneg_not_c (hlit_ne_p i hip false |>.mpr (Or.inr h))⟩
                  rw [hL0, hR0]; omega
            rw [hrest]
            split_ifs <;> omega
          obtain ⟨ss1, hlen1, hval1, hout1⟩ := normalizeToCanonClauseIneq Φ c 2 (by omega)
            prev1 qcpPrev.length (by simp [prev1]) (by simp [prev1])
            (by rw [hget1]; exact hsign_sum) (by rw [hget1]; exact hrhs_sum)
          refine ⟨s0 :: ss1, by simp, by simp; omega, ⟨hs0_val, ?_⟩, ?_⟩
          · dsimp only [prev1] at hval1; rwa [hs0_ineq]
          · dsimp only [qcpRun]
            rw [hs0_ineq]
            have hidx : qcpPrev.length + (s0 :: ss1).length - 1 = prev1.length + ss1.length - 1 := by
              simp [prev1]
            rw [hidx]; exact hout1

/-- **BCMS Lemma 7 (`qcp_p_simulates_quRes`):**
`CP+∀red` polynomially simulates `QU-Res` on every closed `PCNF Φ`: every `π : QUResProof Φ`
compiles into a valid `QCPProof (pcnfToQCP Φ)` of size `≤ (3 * Φ.qprefix.length + 2) * π.size`. -/
theorem qcp_p_simulates_quRes {Φ : PCNF} (π : QUResProof Φ) :
    ∃ qπ : QCPProof (pcnfToQCP Φ),
      qπ.size ≤ (3 * Φ.qprefix.length + 2) * π.size := by
  let n := Φ.qprefix.length
  have hsim : ∀ (steps : List QBFResStep) (prevCl : List QClause)
      (qcpPrev : List (CPLineq n)) (lineMap : Nat → Nat),
      (∀ d ∈ prevCl, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      (∀ (k : Nat) (hk : k < prevCl.length),
        lineMap k < qcpPrev.length ∧
        qcpPrev.getD (lineMap k) (.zero n) = canonClauseIneq Φ (prevCl[k]'hk)) →
      qbfStepsValid true Φ prevCl steps = true →
      ∃ ss : List (QCPStep n),
        ss.length ≤ (3 * n + 2) * steps.length ∧
        qcpStepsValid false (pcnfToQCP Φ) qcpPrev ss ∧
        (∀ hne : steps ≠ [],
          1 ≤ ss.length ∧
          (qcpRun qcpPrev ss).getD (qcpPrev.length + ss.length - 1) (.zero n) =
            canonClauseIneq Φ (steps.getLast hne).clause) := by
    intro steps
    induction steps with
    | nil =>
        intro _ _ _ _ _ _
        exact ⟨[], by simp, trivial, fun hne => (hne rfl).elim⟩
    | cons s rest ih =>
        intro prevCl qcpPrev lineMap hprev_wf hmap hv
        simp only [qbfStepsValid, Bool.and_eq_true] at hv
        obtain ⟨ss0, hpos0, hlen0, hval0, hout0⟩ :=
          simulateQUResStep Φ prevCl qcpPrev lineMap hprev_wf hmap s hv.1
        let qcpPrev1 := qcpRun qcpPrev ss0
        let newIdx := qcpPrev.length + ss0.length - 1
        let lineMap1 : Nat → Nat := fun k => if k = prevCl.length then newIdx else lineMap k
        have hprev1_len : qcpPrev1.length = qcpPrev.length + ss0.length := qcpRun_length _ _
        have hwf1 : ∀ d ∈ prevCl ++ [s.clause],
            isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
          intro d hd
          rcases List.mem_append.mp hd with hm | hs_eq
          · exact hprev_wf d hm
          · obtain rfl := List.mem_singleton.mp hs_eq
            exact quresStep_preserves_wf hprev_wf hv.1
        let prevCl1 := prevCl ++ [s.clause]
        have hmap1 : ∀ (k : Nat) (hk : k < prevCl1.length),
            lineMap1 k < qcpPrev1.length ∧
            qcpPrev1.getD (lineMap1 k) (.zero n) =
              canonClauseIneq Φ (prevCl1[k]'hk) := by
          intro k hk
          dsimp only [prevCl1] at hk ⊢
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < prevCl.length
          · have hne_k : k ≠ prevCl.length := Nat.ne_of_lt hlt
            dsimp only [lineMap1]
            simp only [hne_k, ↓reduceIte]
            obtain ⟨hmk_lt, hmk_eq⟩ := hmap k hlt
            refine ⟨by omega, ?_⟩
            rw [qcpRun_prefix_getD qcpPrev ss0 hmk_lt, hmk_eq, List.getElem_append_left hlt]
          · have heq_k : k = prevCl.length := by omega
            subst heq_k
            dsimp only [lineMap1]
            simp only [↓reduceIte, List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem_singleton]
            exact ⟨by omega, hout0⟩
        obtain ⟨ssRest, hlenR, hvalR, hlastR⟩ :=
          ih prevCl1 qcpPrev1 lineMap1 hwf1 hmap1 hv.2
        refine ⟨ss0 ++ ssRest, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_cons, Nat.mul_succ]
          omega
        · rw [qcpStepsValid_append]
          exact ⟨hval0, hvalR⟩
        · cases rest with
          | nil =>
              intro _
              have hnil : ssRest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenR)
              subst hnil
              simp only [List.append_nil, List.getLast_singleton]
              exact ⟨hpos0, hout0⟩
          | cons s2 tl =>
              intro hne
              have hneR : s2 :: tl ≠ [] := List.cons_ne_nil _ _
              obtain ⟨hposR, houtR⟩ := hlastR hneR
              refine ⟨by rw [List.length_append]; omega, ?_⟩
              rw [qcpRun_append]
              have hidx : qcpPrev.length + (ss0 ++ ssRest).length - 1 =
                  qcpPrev1.length + ssRest.length - 1 := by
                rw [List.length_append, hprev1_len]; omega
              rw [hidx, houtR]
              have hgl : (s :: s2 :: tl).getLast hne = (s2 :: tl).getLast hneR :=
                List.getLast_cons hneR
              rw [hgl]
  obtain ⟨ss, hlen, hval, hlast⟩ := hsim π.steps [] [] (fun _ => 0)
    (fun _ h => by cases h) (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  obtain ⟨hpos, hout⟩ := hlast π.nonempty
  rw [List.length_nil, Nat.zero_add, π.last_nil] at hout
  refine ⟨{
    steps := ss
    valid := hval
    nonempty := fun h => by rw [h, List.length_nil] at hpos; omega
    last_contra := by rw [hout]; exact canonClauseIneq_nil_isContradiction Φ
  }, hlen⟩

/-- **BCMS Lemma 7 Corollary (`qcp_p_simulates_qRes`):**
`CP+∀red` polynomially simulates `Q-Res` on every closed `PCNF Φ` with the same `O(n · |π|)`
line bound. -/
theorem qcp_p_simulates_qRes {Φ : PCNF} (π : QResProof Φ) :
    ∃ qπ : QCPProof (pcnfToQCP Φ),
      qπ.size ≤ (3 * Φ.qprefix.length + 2) * π.size :=
  qcp_p_simulates_quRes π.toQURes

/-! ### BCMS Theorem 17: `CP+∀red` Is Exponentially Stronger Than `QU-Res` and `Q-Res` -/

/-- **BCMS Theorem 17 (`qcp_exponentially_stronger_than_quRes_and_qRes`):**
`CP+∀red` is exponentially stronger than `QU-Res` and `Q-Res`:
1. **Polynomial Simulation (`Lemma 7`):** every `QUResProof Φ` (and every `QResProof Φ`) of any
   closed `PCNF Φ` compiles into a `QCPProof (pcnfToQCP Φ)` of size
   `≤ (3 * Φ.qprefix.length + 2) * π.size`.
2. **Polynomial `O(n ^ 3)` `CP+∀red` Refutation of `PHP_n`:** on
   `Φ_n = embedExistentialCNF (phpCNF n)`, `CP+∀red` refutes `pcnfToQCP Φ_n` in normal form in
   `≤ 3 * (n + 1) ^ 3` lines.
3. **Exponential `QU-Res` & `Q-Res` Lower Bounds on `PHP_n`:** for every `n ≥ 4 ^ 125`, every
   `QUResProof Φ_n` and every `QResProof Φ_n` requires exponential size
   `2 ^ (natRoot 125 n) ≤ (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1`, and
   for every polynomial `(C, K)` there exists `n ≥ 2` where every `QUResProof Φ_n` and every
   `QResProof Φ_n` exceeds `C * (n + 2) ^ K`. -/
theorem qcp_exponentially_stronger_than_quRes_and_qRes :
    (∀ (Φ : PCNF) (π : QUResProof Φ),
      ∃ qπ : QCPProof (pcnfToQCP Φ), qπ.size ≤ (3 * Φ.qprefix.length + 2) * π.size) ∧
    (∀ n : Nat,
      ∃ qπ : NormalQCPProof (pcnfToQCP (embedExistentialCNF (phpCNF n))),
        qπ.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ (n : Nat), 4 ^ 125 ≤ n →
      (∀ uπ : QUResProof (embedExistentialCNF (phpCNF n)),
        4 ≤ PNP.AC0FregePHPLowerBound.natRoot 125 n ∧
        2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
          (uπ.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
      (∀ qπ : QResProof (embedExistentialCNF (phpCNF n)),
        4 ≤ PNP.AC0FregePHPLowerBound.natRoot 125 n ∧
        2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
          (qπ.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1)) ∧
    (∀ K C : Nat, ∃ n : Nat, 2 ≤ n ∧
      (∀ uπ : QUResProof (embedExistentialCNF (phpCNF n)), C * (n + 2) ^ K < uπ.size) ∧
      (∀ qπ : QResProof (embedExistentialCNF (phpCNF n)), C * (n + 2) ^ K < qπ.size)) := by
  refine ⟨fun Φ π => qcp_p_simulates_quRes π, fun n => ?_, fun n hn => ?_, fun K C => ?_⟩
  · obtain ⟨πcp, hsz⟩ := cutting_planes_proves_php_poly_size n
    obtain ⟨qπ, hqsz⟩ := (existCNFToQCP_equiv_pcnfToQCP_embed (phpCNF n)).1 πcp
    exact ⟨qπ, by omega⟩
  · have hprop := propositional_embedding_qres_qures_forallExpRes (phpCNF n)
    refine ⟨fun uπ => ?_, fun qπ => ?_⟩
    · obtain ⟨dπ, hle⟩ := (hprop.2.2.2.1 uπ).2
      obtain ⟨h4, hlb⟩ := dagRes_php_exp_lower_bound n hn dπ
      refine ⟨h4, le_trans hlb ?_⟩
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)) 1
    · obtain ⟨dπ, hle⟩ := hprop.2.2.1 qπ
      obtain ⟨h4, hlb⟩ := dagRes_php_exp_lower_bound n hn dπ
      refine ⟨h4, le_trans hlb ?_⟩
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)) 1
  · obtain ⟨n, hn2, hlb⟩ := dagRes_php_superpoly_lower_bound K C
    have hprop := propositional_embedding_qres_qures_forallExpRes (phpCNF n)
    refine ⟨n, hn2, fun uπ => ?_, fun qπ => ?_⟩
    · obtain ⟨dπ, hle⟩ := (hprop.2.2.2.1 uπ).2
      exact lt_of_lt_of_le (hlb dπ) hle
    · obtain ⟨dπ, hle⟩ := hprop.2.2.1 qπ
      exact lt_of_lt_of_le (hlb dπ) hle


/-! ## Section 2: CliqueCoClique Witness & Frege+forall-red Separation (BCMS Def 14, Thms 19-20) -/

private theorem qcp_eval_of_all_exist {m : Nat} {G : QCPInstance m}
    (hq : ∀ j : Fin m, G.quant j = .exist) {y : Assignment m}
    (hy : evalCPLineqList G.ineqs y = true) : G.eval = true := by
  have haux : ∀ (rem k : Nat), k + rem = m → ∀ cur : Assignment m,
      (∀ i : Fin m, i.val < k → cur i = y i) → G.evalAux k cur = true := by
    intro rem
    induction rem with
    | zero =>
        intro k hk cur hcur
        have hnot : ¬(k < m) := by omega
        unfold QCPInstance.evalAux
        simp only [hnot, ↓reduceDIte]
        have heq : cur = y := funext fun i => hcur i (by have := i.isLt; omega)
        rwa [heq]
    | succ r ih =>
        intro k hk cur hcur
        have hk_lt : k < m := by omega
        unfold QCPInstance.evalAux
        simp only [hk_lt, ↓reduceDIte, hq ⟨k, hk_lt⟩]
        have hstep : G.evalAux (k + 1)
            (BCMS16QBFExtendedCPForallRed.updateAssign cur ⟨k, hk_lt⟩ (y ⟨k, hk_lt⟩)) = true := by
          apply ih (k + 1) (by omega)
          intro i hi
          by_cases hik : i = ⟨k, hk_lt⟩
          · subst hik; simp [BCMS16QBFExtendedCPForallRed.updateAssign]
          · have hilt : i.val < k := by
              have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
              omega
            simp [BCMS16QBFExtendedCPForallRed.updateAssign, hik, hcur i hilt]
        cases hyk : y ⟨k, hk_lt⟩ with
        | false => rw [hyk] at hstep; simp [hstep]
        | true => rw [hyk] at hstep; simp [hstep]
  exact haux m 0 (Nat.zero_add m) (fun _ => false) (fun _ h => False.elim (Nat.not_lt_zero _ h))

private theorem qcp_eval_of_univ_then_exist {m : Nat} {G : QCPInstance m} (m1 : Nat)
    (hm1 : m1 ≤ m)
    (hpre : ∀ j : Fin m, j.val < m1 →
      G.quant j = .univ ∨ (G.quant j = .exist ∧ ∀ l ∈ G.ineqs, l.coeffs j = 0))
    (hpost : ∀ j : Fin m, m1 ≤ j.val → G.quant j = .exist)
    (hwit : ∀ α : Assignment m, ∃ z : Assignment m,
      (∀ j : Fin m, G.quant j = .univ → z j = α j) ∧ evalCPLineqList G.ineqs z = true) :
    G.eval = true := by
  have hineq_congr : ∀ z1 z2 : Assignment m,
      (∀ j : Fin m, (G.quant j = .univ ∨ m1 ≤ j.val) → z1 j = z2 j) →
      evalCPLineqList G.ineqs z1 = evalCPLineqList G.ineqs z2 := by
    intro z1 z2 hagree
    suffices hiff : evalCPLineqList G.ineqs z1 = true ↔ evalCPLineqList G.ineqs z2 = true by
      cases h1 : evalCPLineqList G.ineqs z1 <;> cases h2 : evalCPLineqList G.ineqs z2 <;>
        simp_all
    rw [evalCPLineqList_eq_true_iff, evalCPLineqList_eq_true_iff]
    have hlhs : ∀ l ∈ G.ineqs, l.lhs z1 = l.lhs z2 := by
      intro l hl
      dsimp only [CPLineq.lhs]
      refine intSum_congr fun j _ => ?_
      by_cases hjm : m1 ≤ j.val
      · rw [hagree j (Or.inr hjm)]
      · rcases hpre j (by omega) with hu | ⟨_, hc0⟩
        · rw [hagree j (Or.inl hu)]
        · rw [hc0 l hl]; cases z1 j <;> cases z2 j <;> rfl
    exact ⟨fun h l hl => by
        rw [CPLineq.eval_eq_true_iff, ← hlhs l hl]
        exact (CPLineq.eval_eq_true_iff l z1).mp (h l hl),
      fun h l hl => by
        rw [CPLineq.eval_eq_true_iff, hlhs l hl]
        exact (CPLineq.eval_eq_true_iff l z2).mp (h l hl)⟩
  -- Phase 2 (`k ≥ m1`): purely existential completion from a witness `z` agreeing on `< k`
  have hphase2 : ∀ (rem k : Nat), k + rem = m → m1 ≤ k → ∀ (cur z : Assignment m),
      (∀ j : Fin m, j.val < k → (G.quant j = .univ ∨ m1 ≤ j.val) → cur j = z j) →
      evalCPLineqList G.ineqs z = true → G.evalAux k cur = true := by
    intro rem
    induction rem with
    | zero =>
        intro k hk hmk cur z hcz hz
        have hnot : ¬(k < m) := by omega
        unfold QCPInstance.evalAux
        simp only [hnot, ↓reduceDIte]
        rw [hineq_congr cur z (fun j hj => hcz j (by have := j.isLt; omega) hj)]
        exact hz
    | succ r ih =>
        intro k hk hmk cur z hcz hz
        have hk_lt : k < m := by omega
        unfold QCPInstance.evalAux
        simp only [hk_lt, ↓reduceDIte, hpost ⟨k, hk_lt⟩ hmk]
        have hstep : G.evalAux (k + 1)
            (BCMS16QBFExtendedCPForallRed.updateAssign cur ⟨k, hk_lt⟩ (z ⟨k, hk_lt⟩)) = true := by
          refine ih (k + 1) (by omega) (by omega) _ z (fun j hj hcond => ?_) hz
          by_cases hjk : j = ⟨k, hk_lt⟩
          · subst hjk; simp [BCMS16QBFExtendedCPForallRed.updateAssign]
          · have hjlt : j.val < k := by
              have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
              omega
            simp [BCMS16QBFExtendedCPForallRed.updateAssign, hjk, hcz j hjlt hcond]
        cases hzk : z ⟨k, hk_lt⟩ with
        | false => rw [hzk] at hstep; simp [hstep]
        | true => rw [hzk] at hstep; simp [hstep]
  -- Phase 1 (`k ≤ m1`): universal/dummy-existential prefix up to `m1`
  have hphase1 : ∀ (rem1 k : Nat), k + rem1 = m1 → ∀ cur : Assignment m,
      G.evalAux k cur = true := by
    intro rem1
    induction rem1 with
    | zero =>
        intro k hk cur
        subst hk
        obtain ⟨z, hzu, hz⟩ := hwit cur
        exact hphase2 (m - k) k (by omega) (le_refl k) cur z
          (fun j hj hcond => by
            rcases hcond with hu | hge
            · exact (hzu j hu).symm
            · omega) hz
    | succ r1 ih1 =>
        intro k hk cur
        have hk_lt : k < m := by omega
        unfold QCPInstance.evalAux
        simp only [hk_lt, ↓reduceDIte]
        cases G.quant ⟨k, hk_lt⟩ with
        | exist =>
            dsimp only
            rw [ih1 (k + 1) (by omega) _]; simp
        | univ =>
            dsimp only
            rw [ih1 (k + 1) (by omega) _, ih1 (k + 1) (by omega) _]; rfl
  exact hphase1 m1 0 (Nat.zero_add m1) (fun _ => false)

private theorem evalCPLineqList_left_eq_cnf {nP m : Nat} (S : SplitQCPInstance nP m)
    (clausesA : CNF (nP + m)) (hA : S.ineqsA = clausesA.map clauseToCPLineq)
    (a : Assignment nP) (y : Assignment m) :
    evalCPLineqList (S.leftQCP a).ineqs y = true ↔ clausesA.eval (joinPPriv a y) = true := by
  rw [evalCPLineqList_leftQCP_iff, CNF.eval_eq_true_iff]
  constructor
  · intro hall c hc
    have hl : clauseToCPLineq c ∈ S.ineqsA := hA ▸ List.mem_map_of_mem hc
    have hineq := hall _ hl
    have hR0 : lhsR S (clauseToCPLineq c) y = 0 :=
      intSum_eq_zero fun j _ => by
        cases hside : S.isRight j with
        | false => simp
        | true => rw [S.wf_A _ hl j hside]; simp
    have hev : (clauseToCPLineq c).eval (joinPPriv a y) = true := by
      rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S (clauseToCPLineq c) a y, hR0]
      omega
    rwa [clauseToCPLineq_eval_eq] at hev
  · intro hall l hl
    rw [hA] at hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hev : (clauseToCPLineq c).eval (joinPPriv a y) = true := by
      rw [clauseToCPLineq_eval_eq]; exact hall c hc
    rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S (clauseToCPLineq c) a y] at hev
    have hR0 : lhsR S (clauseToCPLineq c) y = 0 :=
      intSum_eq_zero fun j _ => by
        cases hside : S.isRight j with
        | false => simp
        | true => rw [S.wf_A _ (hA ▸ List.mem_map_of_mem hc) j hside]; simp
    omega

private theorem evalCPLineqList_right_eq_cnf {nP m : Nat} (S : SplitQCPInstance nP m)
    (clausesB : CNF (nP + m)) (hB : S.ineqsB = clausesB.map clauseToCPLineq)
    (a : Assignment nP) (z : Assignment m) :
    evalCPLineqList (S.rightQCP a).ineqs z = true ↔ clausesB.eval (joinPPriv a z) = true := by
  rw [evalCPLineqList_rightQCP_iff, CNF.eval_eq_true_iff]
  constructor
  · intro hall c hc
    have hl : clauseToCPLineq c ∈ S.ineqsB := hB ▸ List.mem_map_of_mem hc
    have hineq := hall _ hl
    have hQ0 : lhsQ S (clauseToCPLineq c) z = 0 :=
      intSum_eq_zero fun j _ => by
        cases hside : S.isRight j with
        | true => simp
        | false => rw [S.wf_B _ hl j hside]; simp
    have hev : (clauseToCPLineq c).eval (joinPPriv a z) = true := by
      rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S (clauseToCPLineq c) a z, hQ0]
      omega
    rwa [clauseToCPLineq_eval_eq] at hev
  · intro hall l hl
    rw [hB] at hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hev : (clauseToCPLineq c).eval (joinPPriv a z) = true := by
      rw [clauseToCPLineq_eval_eq]; exact hall c hc
    rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S (clauseToCPLineq c) a z] at hev
    have hQ0 : lhsQ S (clauseToCPLineq c) z = 0 :=
      intSum_eq_zero fun j _ => by
        cases hside : S.isRight j with
        | true => simp
        | false => rw [S.wf_B _ (hB ▸ List.mem_map_of_mem hc) j hside]; simp
    omega

/-- **BCMS Definition 14 Witness (`cliqueCoCliqueSplitQCP_in_class`):**
For all `n, k : Nat`, `cliqueCoCliqueSplitQCP n k` belongs to `InCliqueCoCliqueClass n k`. -/
theorem cliqueCoCliqueSplitQCP_in_class (n k : Nat) :
    InCliqueCoCliqueClass n k (cliqueCoCliqueSplitQCP n k) := by
  let S := cliqueCoCliqueSplitQCP n k
  refine ⟨Or.inl (cliqueCoCliqueSplitQCP_monotone_both n k).1, fun p => ⟨?_, ?_⟩⟩
  · -- Left QBF: `(S.leftQCP p).eval = true ↔ hasClique n k p`
    rw [← exists_isCliqueMatrix_iff_hasClique n k p]
    constructor
    · intro hL
      let y := qcpWinPlay (S.leftQCP p) (fun _ => false)
      have hy_cnf : (ccQBFClausesA n k).eval (joinPPriv p y) = true :=
        (evalCPLineqList_left_eq_cnf S (ccQBFClausesA n k) rfl p y).mp
          (qcpWinPlay_sound hL (fun _ => false))
      rw [CNF.eval_eq_true_iff] at hy_cnf
      let M : Fin k → Fin n → Bool := fun i u => joinPPriv p y (ccQBFVarQ n k i u)
      refine ⟨M, fun i => ?_, fun i j hij u => ?_, fun i j hij u v huv hMi hMj => ?_⟩
      · have hc : ((List.finRange n).map fun u => (⟨ccQBFVarQ n k i u, true⟩ : Lit _)) ∈
            ccQBFClausesA n k :=
          List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp (hy_cnf _ hc)
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨u, by simpa [M, Lit.eval] using hlev⟩
      · have hc : [⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j u, false⟩] ∈
            ccQBFClausesA n k := by
          dsimp only [ccQBFClausesA]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨j, List.mem_finRange j, ?_⟩
          simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        have hev := (Clause.eval_eq_true_iff _ _).mp (hy_cnf _ hc)
        rintro ⟨h1, h2⟩
        dsimp only [M] at h1 h2
        obtain ⟨l, hl, hlev⟩ := hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · dsimp only [Lit.eval] at hlev; rw [h1] at hlev; cases hlev
        · dsimp only [Lit.eval] at hlev; rw [h2] at hlev; cases hlev
      · have hc : [⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j v, false⟩,
            ⟨ccQBFVarP n k u v, true⟩] ∈ ccQBFClausesA n k := by
          dsimp only [ccQBFClausesA]
          refine List.mem_append_right _ ?_
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨j, List.mem_finRange j, ?_⟩
          simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, List.mem_flatMap]
          refine ⟨u, List.mem_finRange u, v, List.mem_finRange v, ?_⟩
          simp [huv]
        dsimp only [M] at hMi hMj
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp (hy_cnf _ hc)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · dsimp only [Lit.eval] at hlev; rw [hMi] at hlev; cases hlev
        · dsimp only [Lit.eval] at hlev; rw [hMj] at hlev; cases hlev
        · dsimp only [Lit.eval, ccQBFVarP] at hlev
          rw [joinPPriv_pVar] at hlev
          exact beq_iff_eq.mp hlev
    · rintro ⟨M, hrow, hcol, hedge⟩
      let y : Assignment (ccPrivCount n k) := fun j =>
        if hj : j.val < k * n then
          let p0 : Fin (k * n) := ⟨j.val, hj⟩
          M (ccUnpairFst p0) (ccUnpairSnd p0)
        else false
      have hy_at : ∀ (i : Fin k) (u : Fin n),
          joinPPriv p y (ccQBFVarQ n k i u) = M i u := by
        intro i u
        dsimp only [ccQBFVarQ]
        rw [joinPPriv_privVar]
        have hlt := (ccPairIdx i u).isLt
        dsimp only [y]
        simp only [hlt, ↓reduceDIte]
        have hp0 : (⟨(ccPairIdx i u).val, hlt⟩ : Fin (k * n)) = ccPairIdx i u := Fin.ext rfl
        rw [hp0, ccUnpairFst_pairIdx, ccUnpairSnd_pairIdx]
      have hq_all : ∀ j : Fin (ccPrivCount n k), (S.leftQCP p).quant j = .exist := by
        intro j
        dsimp only [SplitQCPInstance.leftQCP, S, cliqueCoCliqueSplitQCP]
        by_cases hj : k * n ≤ j.val
        · simp [decide_eq_true hj]
        · simp [decide_eq_false hj]
      refine qcp_eval_of_all_exist hq_all
        ((evalCPLineqList_left_eq_cnf S (ccQBFClausesA n k) rfl p y).mpr ?_)
      rw [CNF.eval_eq_true_iff]
      intro c hc
      dsimp only [ccQBFClausesA] at hc
      rcases List.mem_append.mp hc with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨u, huM⟩ := hrow i
          rw [Clause.eval_eq_true_iff]
          exact ⟨⟨ccQBFVarQ n k i u, true⟩, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩,
            by simp [Lit.eval, hy_at, huM]⟩
        · simp only [List.mem_flatMap] at h2
          obtain ⟨i, _, j, _, hm⟩ := h2
          split_ifs at hm with hij
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
            rw [Clause.eval_eq_true_iff]
            cases hMi : M i u with
            | false =>
                exact ⟨⟨ccQBFVarQ n k i u, false⟩, List.mem_cons_self,
                  by simp [Lit.eval, hy_at, hMi]⟩
            | true =>
                have hMj : M j u = false := by
                  cases h : M j u
                  · rfl
                  · exact False.elim (hcol i j hij u ⟨hMi, h⟩)
                exact ⟨⟨ccQBFVarQ n k j u, false⟩,
                  List.mem_cons_of_mem _ List.mem_cons_self,
                  by simp [Lit.eval, hy_at, hMj]⟩
          · cases hm
      · simp only [List.mem_flatMap] at h3
        obtain ⟨i, _, j, _, hm1⟩ := h3
        split_ifs at hm1 with hij
        · simp only [List.mem_flatMap] at hm1
          obtain ⟨u, _, v, _, hm2⟩ := hm1
          split_ifs at hm2 with huv
          · obtain rfl := List.mem_singleton.mp hm2
            rw [Clause.eval_eq_true_iff]
            cases hMi : M i u with
            | false =>
                exact ⟨⟨ccQBFVarQ n k i u, false⟩, List.mem_cons_self,
                  by simp [Lit.eval, hy_at, hMi]⟩
            | true =>
                cases hMj : M j v with
                | false =>
                    exact ⟨⟨ccQBFVarQ n k j v, false⟩,
                      List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [Lit.eval, hy_at, hMj]⟩
                | true =>
                    have hpuv := hedge i j hij u v huv hMi hMj
                    exact ⟨⟨ccQBFVarP n k u v, true⟩,
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      by simp [Lit.eval, ccQBFVarP, hpuv]⟩
          · cases hm2
        · cases hm1
  · -- Right QBF: `(S.rightQCP p).eval = true ↔ ¬ hasClique n k p`
    rw [← exists_isCliqueMatrix_iff_hasClique n k p]
    constructor
    · intro hR ⟨M, hrow, hcol, hedge⟩
      let α : Assignment (ccPrivCount n k) := fun j =>
        if h1 : k * n ≤ j.val then
          if h2 : j.val < k * n + k * n then
            let r0 : Fin (k * n) := ⟨j.val - k * n, by omega⟩
            M (ccUnpairFst r0) (ccUnpairSnd r0)
          else false
        else false
      let z := qcpWinPlay (S.rightQCP p) α
      have hz_R : ∀ (i : Fin k) (u : Fin n),
          joinPPriv p z (ccQBFVarR n k i u) = M i u := by
        intro i u
        let jR : Fin (ccPrivCount n k) :=
          ⟨k * n + (ccPairIdx i u).val, by
            have := (ccPairIdx i u).isLt; dsimp only [ccPrivCount]; omega⟩
        have hqu : (S.rightQCP p).quant jR = .univ := by
          have hlt := (ccPairIdx i u).isLt
          simp [SplitQCPInstance.rightQCP, S, cliqueCoCliqueSplitQCP, jR, hlt]
        change joinPPriv p z (splitPrivVar (n * n) (ccPrivCount n k) jR) = M i u
        rw [joinPPriv_privVar]
        dsimp only [z]
        rw [qcpWinPlay_univ (S.rightQCP p) α hqu]
        dsimp only [α, jR]
        have h1 : k * n ≤ k * n + (ccPairIdx i u).val := Nat.le_add_right _ _
        have h2 : k * n + (ccPairIdx i u).val < k * n + k * n := by
          have := (ccPairIdx i u).isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have hr0 : (⟨k * n + (ccPairIdx i u).val - k * n, by omega⟩ : Fin (k * n)) =
            ccPairIdx i u := Fin.ext (by simp)
        rw [hr0, ccUnpairFst_pairIdx, ccUnpairSnd_pairIdx]
      have hz_cnf : (ccQBFClausesB n k).eval (joinPPriv p z) = true :=
        (evalCPLineqList_right_eq_cnf S (ccQBFClausesB n k) rfl p z).mp (qcpWinPlay_sound hR α)
      rw [CNF.eval_eq_true_iff] at hz_cnf
      -- Inspect the master witness disjunction to find which `wIdx` is `true`!
      have hmaster : ((List.finRange (ccNumW n k)).map
          fun wIdx => (⟨ccQBFVarW n k wIdx, true⟩ : Lit _)) ∈ ccQBFClausesB n k :=
        List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨lM, hlM, hlM_ev⟩ := (Clause.eval_eq_true_iff _ _).mp (hz_cnf _ hmaster)
      obtain ⟨wIdx, _, rfl⟩ := List.mem_map.mp hlM
      have hw_true : joinPPriv p z (ccQBFVarW n k wIdx) = true := by
        simpa [Lit.eval] using hlM_ev
      -- Helper extracting `l₂.eval = true` from any satisfied `[⟨w, false⟩, l₂] ∈ ccQBFClausesB`
      have hbin : ∀ {w : Fin (ccTotalQBFVars n k)} {l₂ : Lit (ccTotalQBFVars n k)},
          joinPPriv p z w = true → [⟨w, false⟩, l₂] ∈ ccQBFClausesB n k →
          l₂.eval (joinPPriv p z) = true := by
        intro w l₂ hw hc
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp (hz_cnf _ hc)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · dsimp only [Lit.eval] at hlev; rw [hw] at hlev; cases hlev
        · exact hlev
      have hunit : ∀ {w : Fin (ccTotalQBFVars n k)},
          joinPPriv p z w = true → [⟨w, false⟩] ∈ ccQBFClausesB n k → False := by
        intro w hw hc
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp (hz_cnf _ hc)
        obtain rfl := List.mem_singleton.mp hl
        dsimp only [Lit.eval] at hlev; rw [hw] at hlev; cases hlev
      -- Decode `wIdx : Fin (ccNumW n k)` into `W1`, `W2`, or `W3`!
      by_cases hw1 : wIdx.val < k
      · let i : Fin k := ⟨wIdx.val, hw1⟩
        have hw_eq : wIdx = ccW1Idx n k i := Fin.ext rfl
        rw [hw_eq] at hw_true
        obtain ⟨u, huM⟩ := hrow i
        have hc : [⟨ccQBFVarW n k (ccW1Idx n k i), false⟩, ⟨ccQBFVarR n k i u, false⟩] ∈
            ccQBFClausesB n k := by
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩
        have hrf := hbin hw_true hc
        dsimp only [Lit.eval] at hrf
        rw [hz_R i u, huM] at hrf; cases hrf
      · by_cases hw2 : wIdx.val < k + (k * n) * k
        · let p2 : Fin ((k * n) * k) := ⟨wIdx.val - k, by omega⟩
          let iu := ccUnpairFst p2
          let j := ccUnpairSnd p2
          let i := ccUnpairFst iu
          let u := ccUnpairSnd iu
          have hw_eq : wIdx = ccW2Idx n k i j u := by
            apply Fin.ext
            have h1 : ccPairIdx (ccPairIdx i u) j = p2 := by
              dsimp only [i, u, iu, j]; rw [ccPairIdx_unpair, ccPairIdx_unpair]
            dsimp only [ccW2Idx]; rw [h1]; dsimp only [p2]; omega
          rw [hw_eq] at hw_true
          by_cases hij : i = j
          · refine hunit hw_true ?_
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            simp only [List.mem_flatMap]
            exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
              by simp [hij]⟩
          · have hc1 : [⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩,
                ⟨ccQBFVarR n k i u, true⟩] ∈ ccQBFClausesB n k := by
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
              simp only [List.mem_flatMap]
              exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                by simp [hij]⟩
            have hc2 : [⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩,
                ⟨ccQBFVarR n k j u, true⟩] ∈ ccQBFClausesB n k := by
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
              simp only [List.mem_flatMap]
              exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                by simp [hij]⟩
            have hMi : M i u = true := by
              have h := hbin hw_true hc1; dsimp only [Lit.eval] at h; rw [hz_R] at h
              exact beq_iff_eq.mp h
            have hMj : M j u = true := by
              have h := hbin hw_true hc2; dsimp only [Lit.eval] at h; rw [hz_R] at h
              exact beq_iff_eq.mp h
            exact hcol i j hij u ⟨hMi, hMj⟩
        · let p3 : Fin ((k * n) * (k * n)) :=
            ⟨wIdx.val - (k + (k * n) * k), by have := wIdx.isLt; dsimp only [ccNumW] at this; omega⟩
          let iu := ccUnpairFst p3
          let jv := ccUnpairSnd p3
          let i := ccUnpairFst iu
          let u := ccUnpairSnd iu
          let j := ccUnpairFst jv
          let v := ccUnpairSnd jv
          have hw_eq : wIdx = ccW3Idx n k i j u v := by
            apply Fin.ext
            have h1 : ccPairIdx (ccPairIdx i u) (ccPairIdx j v) = p3 := by
              dsimp only [i, u, j, v, iu, jv]
              rw [ccPairIdx_unpair, ccPairIdx_unpair, ccPairIdx_unpair]
            dsimp only [ccW3Idx]; rw [h1]; dsimp only [p3]; omega
          rw [hw_eq] at hw_true
          by_cases hdiag : i = j ∨ u = v
          · refine hunit hw_true ?_
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            simp only [List.mem_flatMap]
            exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
              v, List.mem_finRange v, by simp [hdiag]⟩
          · have hij : i ≠ j := fun h => hdiag (Or.inl h)
            have huv : u ≠ v := fun h => hdiag (Or.inr h)
            have hmem3 : ∀ c ∈
                ([[⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarR n k i u, true⟩],
                  [⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarR n k j v, true⟩],
                  [⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarP n k u v, false⟩]] :
                  List (Clause _)),
                c ∈ ccQBFClausesB n k := by
              intro c hc
              refine List.mem_append_left _ (List.mem_append_right _ ?_)
              simp only [List.mem_flatMap]
              refine ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                v, List.mem_finRange v, ?_⟩
              have hnd : ¬(i = j ∨ u = v) := by tauto
              simpa [hnd] using hc
            have hMi : M i u = true := by
              have h := hbin hw_true (hmem3 _ List.mem_cons_self)
              dsimp only [Lit.eval] at h; rw [hz_R] at h; exact beq_iff_eq.mp h
            have hMj : M j v = true := by
              have h := hbin hw_true (hmem3 _ (List.mem_cons_of_mem _ List.mem_cons_self))
              dsimp only [Lit.eval] at h; rw [hz_R] at h; exact beq_iff_eq.mp h
            have hp_f : p (edgeVar n u v) = false := by
              have h := hbin hw_true
                (hmem3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              dsimp only [Lit.eval, ccQBFVarP] at h
              rw [joinPPriv_pVar] at h
              exact beq_iff_eq.mp h
            have hp_t := hedge i j hij u v huv hMi hMj
            rw [hp_t] at hp_f; cases hp_f
    · intro hnotM
      refine qcp_eval_of_univ_then_exist (k * n + k * n)
        (by dsimp only [ccPrivCount]; omega)
        (fun j hj => ?_) (fun j hj => ?_) (fun α => ?_)
      · by_cases hj1 : k * n ≤ j.val
        · left
          dsimp only [SplitQCPInstance.rightQCP, S, cliqueCoCliqueSplitQCP]
          simp [decide_eq_true hj1, hj]
        · right
          have hnot : decide (k * n ≤ j.val) = false := decide_eq_false hj1
          refine ⟨by dsimp only [SplitQCPInstance.rightQCP, S, cliqueCoCliqueSplitQCP]; simp [hnot],
            fun l' hl' => ?_⟩
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl'
          dsimp only [S, cliqueCoCliqueSplitQCP]
          simp [hnot]
      · dsimp only [SplitQCPInstance.rightQCP, S, cliqueCoCliqueSplitQCP]
        have h1 : decide (k * n ≤ j.val) = true := decide_eq_true (by omega)
        have h2 : ¬(j.val < k * n + k * n) := by omega
        simp [h1, h2]
      · -- Given universal play `α`, extract `R : Fin k → Fin n → Bool` and pick a single `wIdx0`!
        let R : Fin k → Fin n → Bool := fun i u =>
          α ⟨k * n + (ccPairIdx i u).val, by
            have := (ccPairIdx i u).isLt; dsimp only [ccPrivCount]; omega⟩
        have hnotR : ¬ IsCliqueMatrix n k p R := fun hR => hnotM ⟨R, hR⟩
        -- Because `Fin k` and `Fin n` are finite, `IsCliqueMatrix n k p R` fails on `W1`, `W2`, or `W3`!
        have hexW : ∃ wIdx0 : Fin (ccNumW n k),
            (∃ i : Fin k, wIdx0 = ccW1Idx n k i ∧ ∀ u : Fin n, R i u = false) ∨
            (∃ i j : Fin k, ∃ u : Fin n, wIdx0 = ccW2Idx n k i j u ∧ i ≠ j ∧
              R i u = true ∧ R j u = true) ∨
            (∃ i j : Fin k, ∃ u v : Fin n, wIdx0 = ccW3Idx n k i j u v ∧ i ≠ j ∧ u ≠ v ∧
              R i u = true ∧ R j v = true ∧ p (edgeVar n u v) = false) := by
          by_contra hno
          apply hnotR
          refine ⟨fun i => ?_, fun i j hij u ⟨h1, h2⟩ => ?_,
            fun i j hij u v huv h1 h2 => ?_⟩
          · by_contra hallF
            exact hno ⟨ccW1Idx n k i, Or.inl ⟨i, rfl, fun u => by
              cases h : R i u
              · rfl
              · exact False.elim (hallF ⟨u, h⟩)⟩⟩
          · exact hno ⟨ccW2Idx n k i j u, Or.inr (Or.inl ⟨i, j, u, rfl, hij, h1, h2⟩)⟩
          · cases hpuv : p (edgeVar n u v) with
            | true => rfl
            | false =>
                exact False.elim (hno ⟨ccW3Idx n k i j u v,
                  Or.inr (Or.inr ⟨i, j, u, v, rfl, hij, huv, h1, h2, hpuv⟩)⟩)
        obtain ⟨wIdx0, hwSpec⟩ := hexW
        let z : Assignment (ccPrivCount n k) := fun j =>
          if h1 : j.val < k * n + k * n then α j
          else decide (j.val - (k * n + k * n) = wIdx0.val)
        have hzu : ∀ j : Fin (ccPrivCount n k), (S.rightQCP p).quant j = .univ → z j = α j := by
          intro j hqu
          have hlt2 : j.val < k * n + k * n := by
            by_contra hge
            dsimp only [SplitQCPInstance.rightQCP, S, cliqueCoCliqueSplitQCP] at hqu
            simp [hge] at hqu
          dsimp only [z]; simp [hlt2]
        have hz_R : ∀ (i : Fin k) (u : Fin n),
            joinPPriv p z (ccQBFVarR n k i u) = R i u := by
          intro i u
          dsimp only [ccQBFVarR]
          rw [joinPPriv_privVar]
          have hlt2 : k * n + (ccPairIdx i u).val < k * n + k * n := by
            have := (ccPairIdx i u).isLt; omega
          dsimp only [z]; simp only [hlt2, ↓reduceDIte]; rfl
        have hz_W : ∀ wIdx : Fin (ccNumW n k),
            joinPPriv p z (ccQBFVarW n k wIdx) = decide (wIdx = wIdx0) := by
          intro wIdx
          dsimp only [ccQBFVarW]
          rw [joinPPriv_privVar]
          have hnot2 : ¬(k * n + (k * n + wIdx.val) < k * n + k * n) := by omega
          dsimp only [z]; simp only [hnot2, ↓reduceDIte]
          have hsub : k * n + (k * n + wIdx.val) - (k * n + k * n) = wIdx.val := by omega
          rw [hsub]
          by_cases heq : wIdx = wIdx0
          · subst heq; simp
          · have hne_val : wIdx.val ≠ wIdx0.val := fun h => heq (Fin.ext h)
            simp [heq, hne_val]
        refine ⟨z, hzu, (evalCPLineqList_right_eq_cnf S (ccQBFClausesB n k) rfl p z).mpr ?_⟩
        rw [CNF.eval_eq_true_iff]
        intro c hc
        dsimp only [ccQBFClausesB] at hc
        rcases List.mem_append.mp hc with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · simp only [List.mem_flatMap] at h1
              obtain ⟨i, _, hm⟩ := h1
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
              rw [Clause.eval_eq_true_iff]
              by_cases hw : ccW1Idx n k i = wIdx0
              · rcases hwSpec with ⟨i', hi'_eq, hR_f⟩ | ⟨i', j', u', h2_eq, _⟩ |
                    ⟨i', j', u', v', h3_eq, _⟩
                · have hii : i = i' := Fin.ext (by
                    have := congrArg Fin.val (hw.trans hi'_eq); dsimp [ccW1Idx] at this; omega)
                  subst hii
                  exact ⟨⟨ccQBFVarR n k i u, false⟩,
                    List.mem_cons_of_mem _ List.mem_cons_self,
                    by simp [Lit.eval, hz_R, hR_f u]⟩
                · exfalso
                  have := congrArg Fin.val (hw.trans h2_eq)
                  have hi_lt := i.isLt
                  dsimp only [ccW1Idx, ccW2Idx] at this; omega
                · exfalso
                  have := congrArg Fin.val (hw.trans h3_eq)
                  have hi_lt := i.isLt
                  dsimp only [ccW1Idx, ccW3Idx] at this; omega
              · exact ⟨⟨ccQBFVarW n k (ccW1Idx n k i), false⟩, List.mem_cons_self,
                  by simp [Lit.eval, hz_W, hw]⟩
            · simp only [List.mem_flatMap] at h2
              obtain ⟨i, _, j, _, u, _, hm⟩ := h2
              by_cases hw : ccW2Idx n k i j u = wIdx0
              · rcases hwSpec with ⟨i', hi'_eq, _⟩ | ⟨i', j', u', h2_eq, hij', hRi, hRj⟩ |
                    ⟨i', j', u', v', h3_eq, _⟩
                · exfalso
                  have := congrArg Fin.val (hw.trans hi'_eq)
                  have hi_lt := i'.isLt
                  dsimp only [ccW1Idx, ccW2Idx] at this; omega
                · have hp_eq : ccPairIdx (ccPairIdx i u) j = ccPairIdx (ccPairIdx i' u') j' :=
                    Fin.ext (by
                      have := congrArg Fin.val (hw.trans h2_eq)
                      dsimp only [ccW2Idx] at this; omega)
                  have hiu_eq : ccPairIdx i u = ccPairIdx i' u' := by
                    have := congrArg ccUnpairFst hp_eq
                    simpa only [ccUnpairFst_pairIdx] using this
                  have hj_eq : j = j' := by
                    have := congrArg ccUnpairSnd hp_eq
                    simpa only [ccUnpairSnd_pairIdx] using this
                  have hi_eq : i = i' := by
                    have := congrArg ccUnpairFst hiu_eq
                    simpa only [ccUnpairFst_pairIdx] using this
                  have hu_eq : u = u' := by
                    have := congrArg ccUnpairSnd hiu_eq
                    simpa only [ccUnpairSnd_pairIdx] using this
                  subst hi_eq; subst hj_eq; subst hu_eq
                  simp only [hij', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl
                  · rw [Clause.eval_eq_true_iff]
                    exact ⟨⟨ccQBFVarR n k i u, true⟩,
                      List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [Lit.eval, hz_R, hRi]⟩
                  · rw [Clause.eval_eq_true_iff]
                    exact ⟨⟨ccQBFVarR n k j u, true⟩,
                      List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [Lit.eval, hz_R, hRj]⟩
                · exfalso
                  have := congrArg Fin.val (hw.trans h3_eq)
                  have hp_lt := (ccPairIdx (ccPairIdx i u) j).isLt
                  dsimp only [ccW2Idx, ccW3Idx] at this; omega
              · split_ifs at hm with hij
                · obtain rfl := List.mem_singleton.mp hm
                  rw [Clause.eval_eq_true_iff]
                  exact ⟨⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩, List.mem_cons_self,
                    by simp [Lit.eval, hz_W, hw]⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl <;>
                  · rw [Clause.eval_eq_true_iff]
                    exact ⟨⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩, List.mem_cons_self,
                      by simp [Lit.eval, hz_W, hw]⟩
          · simp only [List.mem_flatMap] at h3
            obtain ⟨i, _, j, _, u, _, v, _, hm⟩ := h3
            by_cases hw : ccW3Idx n k i j u v = wIdx0
            · rcases hwSpec with ⟨i', hi'_eq, _⟩ | ⟨i', j', u', h2_eq, _⟩ |
                  ⟨i', j', u', v', h3_eq, hij', huv', hRi, hRj, hp_f⟩
              · exfalso
                have := congrArg Fin.val (hw.trans hi'_eq)
                have hi_lt := i'.isLt
                dsimp only [ccW1Idx, ccW3Idx] at this; omega
              · exfalso
                have := congrArg Fin.val (hw.trans h2_eq)
                have hp_lt := (ccPairIdx (ccPairIdx i' u') j').isLt
                dsimp only [ccW2Idx, ccW3Idx] at this; omega
              · have hp_eq : ccPairIdx (ccPairIdx i u) (ccPairIdx j v) =
                    ccPairIdx (ccPairIdx i' u') (ccPairIdx j' v') :=
                  Fin.ext (by
                    have := congrArg Fin.val (hw.trans h3_eq)
                    dsimp only [ccW3Idx] at this; omega)
                have hiu_eq : ccPairIdx i u = ccPairIdx i' u' := by
                  have := congrArg ccUnpairFst hp_eq
                  simpa only [ccUnpairFst_pairIdx] using this
                have hjv_eq : ccPairIdx j v = ccPairIdx j' v' := by
                  have := congrArg ccUnpairSnd hp_eq
                  simpa only [ccUnpairSnd_pairIdx] using this
                have hi_eq : i = i' := by
                  have := congrArg ccUnpairFst hiu_eq; simpa only [ccUnpairFst_pairIdx] using this
                have hu_eq : u = u' := by
                  have := congrArg ccUnpairSnd hiu_eq; simpa only [ccUnpairSnd_pairIdx] using this
                have hj_eq : j = j' := by
                  have := congrArg ccUnpairFst hjv_eq; simpa only [ccUnpairFst_pairIdx] using this
                have hv_eq : v = v' := by
                  have := congrArg ccUnpairSnd hjv_eq; simpa only [ccUnpairSnd_pairIdx] using this
                subst hi_eq; subst hu_eq; subst hj_eq; subst hv_eq
                have hnd : ¬(i = j ∨ u = v) := by tauto
                simp only [hnd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · rw [Clause.eval_eq_true_iff]
                  exact ⟨⟨ccQBFVarR n k i u, true⟩,
                    List.mem_cons_of_mem _ List.mem_cons_self,
                    by simp [Lit.eval, hz_R, hRi]⟩
                · rw [Clause.eval_eq_true_iff]
                  exact ⟨⟨ccQBFVarR n k j v, true⟩,
                    List.mem_cons_of_mem _ List.mem_cons_self,
                    by simp [Lit.eval, hz_R, hRj]⟩
                · rw [Clause.eval_eq_true_iff]
                  exact ⟨⟨ccQBFVarP n k u v, false⟩,
                    List.mem_cons_of_mem _ List.mem_cons_self,
                    by simp [Lit.eval, ccQBFVarP, hp_f]⟩
            · split_ifs at hm with hdiag
              · obtain rfl := List.mem_singleton.mp hm
                rw [Clause.eval_eq_true_iff]
                exact ⟨⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, List.mem_cons_self,
                  by simp [Lit.eval, hz_W, hw]⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;>
                · rw [Clause.eval_eq_true_iff]
                  exact ⟨⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, List.mem_cons_self,
                    by simp [Lit.eval, hz_W, hw]⟩
        · obtain rfl := List.mem_singleton.mp h4
          rw [Clause.eval_eq_true_iff]
          exact ⟨⟨ccQBFVarW n k wIdx0, true⟩,
            List.mem_map.mpr ⟨wIdx0, List.mem_finRange wIdx0, rfl⟩,
            by simp [Lit.eval, hz_W]⟩

/-- Unconditional tightened `2 ^ Ω((n / log^2 n) ^ {1/6})` exponential lower bound directly on the
closed genuine-QBF `PCNF` `cliqueCoCliquePCNF n (t ^ 2 + 1)` in both `semCP+∀red` and `CP+∀red`. -/
theorem cliqueCoCliquePCNF_tight_exp_lb {t n : Nat} (ht : 2 ≤ t)
    (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n) :
    (∀ π : SemQCPProof (pcnfToQCP (cliqueCoCliquePCNF n (t ^ 2 + 1))),
      2 ^ t ≤ (n * n + 1) * π.size + 1) ∧
    (∀ π : QCPProof (pcnfToQCP (cliqueCoCliquePCNF n (t ^ 2 + 1))),
      2 ^ t ≤ (n * n + 1) * π.size + 1) := by
  let k := t ^ 2 + 1
  let S := cliqueCoCliqueSplitQCP n k
  have heqG : ({ quant := S.toQCP.quant
                 ineqs := (ccQBFClausesA n k ++ ccQBFClausesB n k).map clauseToCPLineq } :
      QCPInstance (ccTotalQBFVars n k)) = S.toQCP := by
    dsimp only [SplitQCPInstance.toQCP, S, cliqueCoCliqueSplitQCP]
    rw [List.map_append]
  have htr := pcnfToQCP_indexedCNFToPCNF_equiv S.toQCP.quant
    (ccQBFClausesA n k ++ ccQBFClausesB n k)
  have hS := cliqueCoCliqueSplitQCP_in_class n k
  have hcastSem : ∀ {G1 G2 : QCPInstance (ccTotalQBFVars n k)} (h : G1 = G2)
      (p1 : SemQCPProof G1), (h ▸ p1).size = p1.size := by
    intro _ _ h _; subst h; rfl
  have hcastSyn : ∀ {G1 G2 : QCPInstance (ccTotalQBFVars n k)} (h : G1 = G2)
      (p1 : QCPProof G1), (h ▸ p1).size = p1.size := by
    intro _ _ h _; subst h; rfl
  constructor
  · intro π
    obtain ⟨π', hsz⟩ := htr.1 π
    have hlb := semQCP_cliqueCoClique_tight_exp_lb ht hn hS (heqG ▸ π')
    rw [hcastSem heqG π', hsz] at hlb
    exact hlb
  · intro π
    obtain ⟨π', hsz⟩ := htr.2 π
    have hlb := qcp_cliqueCoClique_tight_exp_lb ht hn hS (heqG ▸ π')
    rw [hcastSyn heqG π', hsz] at hlb
    exact hlb

/-! ### BCMS Theorems 19 & 20: Polynomial-Size `Frege+∀red` Refutation of `CliqueCoClique` -/

private theorem indexedCNFToPCNF_levelOf {N : Nat} (quant : Fin N → Quant) (cnf : CNF N)
    (v : Fin N) : levelOf (indexedCNFToPCNF quant cnf).qprefix v.val = v.val ∧
      quantOf (indexedCNFToPCNF quant cnf).qprefix v.val = some (quant v) := by
  let Φ := indexedCNFToPCNF quant cnf
  have hget : ∀ (k : Nat) (hk : k < Φ.qprefix.length),
      Φ.qprefix[k]'hk = (quant ⟨k, by simpa [Φ, indexedCNFToPCNF] using hk⟩, k) := by
    intro k hk
    dsimp only [Φ, indexedCNFToPCNF] at hk ⊢
    simp [List.getElem_map, List.getElem_finRange]
  have hmem : v.val ∈ prefixVars Φ.qprefix := by
    dsimp only [Φ, indexedCNFToPCNF, prefixVars]
    rw [List.map_map]
    exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  have hlt : levelOf Φ.qprefix v.val < Φ.qprefix.length :=
    levelOf_lt_length_iff_mem_vars.mpr hmem
  have hp : ∀ (P : Prefix) (w : Nat) (h : levelOf P w < P.length),
      (P[levelOf P w]'h).2 = w ∧ quantOf P w = some (P[levelOf P w]'h).1 := by
    intro P
    induction P with
    | nil => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | cons hd tl ih =>
        intro w h; rcases hd with ⟨q0, w0⟩
        dsimp only [levelOf, quantOf] at h ⊢
        by_cases hww : w = w0
        · subst hww; simp
        · simp only [hww, ↓reduceIte] at h ⊢
          have hlt' : levelOf tl w < tl.length := by simp at h; omega
          have hs : 1 + levelOf tl w = levelOf tl w + 1 := Nat.add_comm _ _
          simp only [hs, List.getElem_cons_succ]
          exact ih w hlt'
  obtain ⟨hsnd, hqo⟩ := hp Φ.qprefix v.val hlt
  have hgk := hget (levelOf Φ.qprefix v.val) hlt
  have hlvl : levelOf Φ.qprefix v.val = v.val := by
    have := congrArg Prod.snd hgk; omega
  refine ⟨hlvl, ?_⟩
  rw [hqo, hgk]
  dsimp only
  exact congrArg (fun x => some (quant x)) (Fin.ext hlvl)

/-- Copycat formula strategy `r_{i, u} := PForm.var q_{i, u}` (`u ↦ PForm.var (u - k * n)`) for
`cliqueCoCliquePCNF n k` (BCMS Theorem 20). -/
def ccCopycatStrategy (n k : Nat) : FormulaUnivStrategy (cliqueCoCliquePCNF n k) where
  resp := fun u => PForm.var (u - k * n)
  resp_causal := by
    intro u hu v hv
    dsimp only [PForm.occursIn] at hv
    have hvu : v = u - k * n := of_decide_eq_true hv
    subst hvu
    let Φ := cliqueCoCliquePCNF n k
    have hmem : u ∈ prefixVars Φ.qprefix := by
      by_contra hnm
      rw [quantOf_eq_none_iff_not_mem.mpr hnm] at hu
      cases hu
    have hu_lt : u < ccTotalQBFVars n k := by
      dsimp only [Φ, cliqueCoCliquePCNF, indexedCNFToPCNF, prefixVars] at hmem
      rw [List.map_map] at hmem
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hmem
      exact w.isLt
    have ⟨hlvl_u, hqo_u⟩ := indexedCNFToPCNF_levelOf
      (cliqueCoCliqueSplitQCP n k).toQCP.quant (ccQBFClausesA n k ++ ccQBFClausesB n k)
      ⟨u, hu_lt⟩
    have hqo_u' : quantOf Φ.qprefix u =
        some ((cliqueCoCliqueSplitQCP n k).toQCP.quant ⟨u, hu_lt⟩) := hqo_u
    change levelOf Φ.qprefix (u - k * n) < levelOf Φ.qprefix u
    rw [hqo_u'] at hu
    injection hu with hq_eq
    have hu_range : n * n + k * n ≤ u ∧ u < n * n + (k * n + k * n) := by
      dsimp only [SplitQCPInstance.toQCP, cliqueCoCliqueSplitQCP] at hq_eq
      by_cases h1 : u < n * n
      · simp only [h1, ↓reduceDIte] at hq_eq; cases hq_eq
      · simp only [h1, ↓reduceDIte] at hq_eq
        by_cases h2 : (k * n ≤ u - n * n && u - n * n < k * n + k * n) = true
        · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h2
          have ha' := of_decide_eq_true ha
          have hb' := of_decide_eq_true hb
          omega
        · have hf := Bool.eq_false_iff.mpr h2
          rw [hf] at hq_eq; cases hq_eq
    have hsub_lt : u - k * n < ccTotalQBFVars n k := by omega
    have ⟨hlvl_v, _⟩ := indexedCNFToPCNF_levelOf
      (cliqueCoCliqueSplitQCP n k).toQCP.quant (ccQBFClausesA n k ++ ccQBFClausesB n k)
      ⟨u - k * n, hsub_lt⟩
    change levelOf Φ.qprefix u = u at hlvl_u
    change levelOf Φ.qprefix (u - k * n) = u - k * n at hlvl_v
    omega

/-- Formula size of `ccCopycatStrategy n k` is at most `ccTotalQBFVars n k`. -/
theorem ccCopycatStrategy_size_le (n k : Nat) :
    (ccCopycatStrategy n k).size ≤ ccTotalQBFVars n k := by
  dsimp only [FormulaUnivStrategy.size, ccCopycatStrategy]
  have h1 : ∀ us : List Nat,
      PForm.listFormSize (us.map fun u => PForm.var (u - k * n)) = us.length := by
    intro us
    induction us with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, PForm.listFormSize, List.sum_cons, List.length_cons] at ih ⊢
        have hfs : (PForm.var (x - k * n)).formSize = 1 := rfl
        omega
  rw [h1]
  exact Nat.le_trans (univVarsRev_length_le (cliqueCoCliquePCNF n k))
    (by simp [cliqueCoCliquePCNF])

@[irreducible] private def ccDisjCutSchema : FDeriv []
    (PForm.wrapImp [PForm.or (PForm.var 0) (PForm.var 1), (PForm.var 0).neg] (PForm.var 1)) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> rfl)

@[irreducible] private def ccOrIntroNegSchema : FDeriv []
    (PForm.wrapImp [PForm.var 1] (PForm.or (PForm.var 0).neg (PForm.var 1))) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> rfl)

@[irreducible] private def ccUnitNegSchema : FDeriv []
    (PForm.wrapImp [PForm.or (PForm.var 0).neg PForm.bot] (PForm.var 0).neg) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> rfl)

@[irreducible] private def ccW1StepSchema : FDeriv []
    (PForm.wrapImp
      [PForm.or (PForm.var 0).neg (PForm.or (PForm.var 1) (PForm.var 3)),
       (PForm.var 2).iff (PForm.var 1),
       PForm.or (PForm.var 0).neg (PForm.or (PForm.var 2).neg PForm.bot)]
      (PForm.or (PForm.var 0).neg (PForm.var 3))) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg,
      PForm.eval_iff]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl)

@[irreducible] private def ccPosGuardImpSchema : FDeriv []
    (PForm.wrapImp
      [(PForm.var 1).iff (PForm.var 2),
       PForm.or (PForm.var 0).neg (PForm.or (PForm.var 1) PForm.bot)]
      ((PForm.var 0).imp (PForm.var 2))) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg,
      PForm.eval_iff]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl)

@[irreducible] private def ccW2KillSchema : FDeriv []
    (PForm.wrapImp
      [(PForm.var 0).imp (PForm.var 1),
       (PForm.var 0).imp (PForm.var 2),
       PForm.or (PForm.var 1).neg (PForm.or (PForm.var 2).neg PForm.bot)]
      (PForm.var 0).neg) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl)

@[irreducible] private def ccW3MidSchema : FDeriv []
    (PForm.wrapImp
      [(PForm.var 0).imp (PForm.var 1),
       (PForm.var 0).imp (PForm.var 2),
       PForm.or (PForm.var 1).neg (PForm.or (PForm.var 2).neg
         (PForm.or (PForm.var 3) PForm.bot))]
      ((PForm.var 0).imp (PForm.var 3))) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl)

@[irreducible] private def ccW3EndSchema : FDeriv []
    (PForm.wrapImp
      [(PForm.var 0).imp (PForm.var 1),
       PForm.or (PForm.var 0).neg (PForm.or (PForm.var 1).neg PForm.bot)]
      (PForm.var 0).neg) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval, PForm.eval_or, PForm.eval_neg]
    cases ρ 0 <;> cases ρ 1 <;> rfl)

private def ccSchemaSizeSum (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) : Nat :=
  1 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

private theorem ccSchemaSizeSum_bounds (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    1 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a1 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a2 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a3 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a4 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a5 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a6 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a7 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 ∧
    a8 ≤ ccSchemaSizeSum a1 a2 a3 a4 a5 a6 a7 a8 := by
  unfold ccSchemaSizeSum; omega

/-- Fixed closed natural-number schema-tree budget for the `CliqueCoClique` `Frege+∀red` refutation. -/
@[irreducible] def ccSchemaConst : Nat :=
  ccSchemaSizeSum ccDisjCutSchema.treeSize ccOrIntroNegSchema.treeSize ccUnitNegSchema.treeSize
    ccW1StepSchema.treeSize ccPosGuardImpSchema.treeSize ccW2KillSchema.treeSize
    ccW3MidSchema.treeSize ccW3EndSchema.treeSize

private theorem ccSchemaConst_eq :
    ccSchemaConst =
      ccSchemaSizeSum ccDisjCutSchema.treeSize ccOrIntroNegSchema.treeSize ccUnitNegSchema.treeSize
        ccW1StepSchema.treeSize ccPosGuardImpSchema.treeSize ccW2KillSchema.treeSize
        ccW3MidSchema.treeSize ccW3EndSchema.treeSize := by
  unfold ccSchemaConst; rfl

private theorem ccSchemaConst_bounds :
    1 ≤ ccSchemaConst ∧
    ccDisjCutSchema.treeSize ≤ ccSchemaConst ∧
    ccOrIntroNegSchema.treeSize ≤ ccSchemaConst ∧
    ccUnitNegSchema.treeSize ≤ ccSchemaConst ∧
    ccW1StepSchema.treeSize ≤ ccSchemaConst ∧
    ccPosGuardImpSchema.treeSize ≤ ccSchemaConst ∧
    ccW2KillSchema.treeSize ≤ ccSchemaConst ∧
    ccW3MidSchema.treeSize ≤ ccSchemaConst ∧
    ccW3EndSchema.treeSize ≤ ccSchemaConst := by
  rw [ccSchemaConst_eq]
  exact ccSchemaSizeSum_bounds _ _ _ _ _ _ _ _

private theorem gf_schema1 {hyps avail : List PForm} {P1 Q : PForm}
    (d : FDeriv [] (PForm.wrapImp [P1] Q)) (hd : d.treeSize ≤ ccSchemaConst)
    (fs : List PForm) {M : Nat} (hM : 1 ≤ M) (hfs : ∀ f ∈ fs, f.formSize ≤ M)
    {φ1 : PForm} (h1 : GFDerives hyps avail φ1 M) (heq1 : P1.subst (listSubst fs) = φ1) :
    GFDerives hyps avail (Q.subst (listSubst fs)) ((4 * ccSchemaConst + 1) * M) := by
  have hsch : GFDerives hyps (φ1 :: avail) (Q.subst (listSubst fs)) (4 * (ccSchemaConst * M)) :=
    GFDerives.schemaApply d hd fs hM hfs
      (fun P hP => by obtain rfl := List.mem_singleton.mp hP; rw [heq1]; exact List.mem_cons_self)
      (by simp)
  refine (GFDerives.chain h1 hsch).mono (fun _ h => h) ?_
  exact Nat.le_of_eq (by ring)

private theorem gf_schema2 {hyps avail : List PForm} {P1 P2 Q : PForm}
    (d : FDeriv [] (PForm.wrapImp [P1, P2] Q)) (hd : d.treeSize ≤ ccSchemaConst)
    (fs : List PForm) {M c1 c2 : Nat} (hM : 1 ≤ M) (hfs : ∀ f ∈ fs, f.formSize ≤ M)
    {φ1 φ2 : PForm} (h1 : GFDerives hyps avail φ1 c1) (h2 : GFDerives hyps avail φ2 c2)
    (heq1 : P1.subst (listSubst fs) = φ1) (heq2 : P2.subst (listSubst fs) = φ2) :
    GFDerives hyps avail (Q.subst (listSubst fs)) (c1 + c2 + 4 * (ccSchemaConst * M)) := by
  have h2w : GFDerives hyps (φ1 :: avail) φ2 c2 :=
    h2.mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _)
  have hsch : GFDerives hyps (φ2 :: φ1 :: avail) (Q.subst (listSubst fs))
      (4 * (ccSchemaConst * M)) :=
    GFDerives.schemaApply d hd fs hM hfs
      (fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · rw [heq1]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [heq2]; exact List.mem_cons_self)
      (by simp)
  exact (GFDerives.chain h1 (GFDerives.chain h2w hsch)).mono (fun _ h => h) (by omega)

private theorem gf_schema3 {hyps avail : List PForm} {P1 P2 P3 Q : PForm}
    (d : FDeriv [] (PForm.wrapImp [P1, P2, P3] Q)) (hd : d.treeSize ≤ ccSchemaConst)
    (fs : List PForm) {M c1 c2 c3 : Nat} (hM : 1 ≤ M) (hfs : ∀ f ∈ fs, f.formSize ≤ M)
    {φ1 φ2 φ3 : PForm} (h1 : GFDerives hyps avail φ1 c1) (h2 : GFDerives hyps avail φ2 c2)
    (h3 : GFDerives hyps avail φ3 c3)
    (heq1 : P1.subst (listSubst fs) = φ1) (heq2 : P2.subst (listSubst fs) = φ2)
    (heq3 : P3.subst (listSubst fs) = φ3) :
    GFDerives hyps avail (Q.subst (listSubst fs)) (c1 + c2 + c3 + 4 * (ccSchemaConst * M)) := by
  have h2w : GFDerives hyps (φ1 :: avail) φ2 c2 :=
    h2.mono (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _)
  have h3w : GFDerives hyps (φ2 :: φ1 :: avail) φ3 c3 :=
    h3.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (Nat.le_refl _)
  have hsch : GFDerives hyps (φ3 :: φ2 :: φ1 :: avail) (Q.subst (listSubst fs))
      (4 * (ccSchemaConst * M)) :=
    GFDerives.schemaApply d hd fs hM hfs
      (fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl
        · rw [heq1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [heq2]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [heq3]; exact List.mem_cons_self)
      (by simp)
  exact (GFDerives.chain h1 (GFDerives.chain h2w (GFDerives.chain h3w hsch))).mono
    (fun _ h => h) (by omega)

-- Fast pure-Nat budget helpers (zero `nlinarith` overhead!)
private theorem ccBudget_w1_step {K Mw r c0 : Nat} (hK : 1 ≤ K) :
    c0 + Mw + Mw + 4 * (K * Mw) + r * (6 * K * Mw) ≤ c0 + (r + 1) * (6 * K * Mw) := by
  have h2 : Mw + Mw ≤ 2 * (K * Mw) := by
    calc Mw + Mw = 2 * (1 * Mw) := by ring
      _ ≤ 2 * (K * Mw) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Mw hK)
  have hring : 4 * (K * Mw) + 2 * (K * Mw) + r * (6 * K * Mw) = (r + 1) * (6 * K * Mw) := by ring
  omega

private theorem ccBudget_w1_end {K n Mw : Nat} (hK : 1 ≤ K) (hM : 1 ≤ Mw) :
    (4 * K + 1) * Mw + n * (6 * K * Mw) + 4 * (K * 1) ≤ 20 * K * (n + 2) * Mw := by
  have h1 : 1 * Mw ≤ K * Mw := by simpa using Nat.mul_le_mul_right Mw hK
  have h2 : 4 * (K * 1) ≤ 4 * (K * Mw) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left K hM)
  have hring : 4 * (K * Mw) + K * Mw + n * (6 * K * Mw) + 4 * (K * Mw) ≤
      20 * K * (n + 2) * Mw := by
    calc 4 * (K * Mw) + K * Mw + n * (6 * K * Mw) + 4 * (K * Mw)
        = (9 + 6 * n) * (K * Mw) := by ring
      _ ≤ (20 * (n + 2)) * (K * Mw) := Nat.mul_le_mul_right _ (by omega)
      _ = 20 * K * (n + 2) * Mw := by ring
  have hl : (4 * K + 1) * Mw = 4 * (K * Mw) + 1 * Mw := by ring
  omega

private theorem ccBudget_unit {K n Mw : Nat} (hK : 1 ≤ K) :
    (4 * K + 1) * Mw ≤ 20 * K * (n + 2) * Mw := by
  have h1 : 4 * K + 1 ≤ 20 * K * (n + 2) := by
    calc 4 * K + 1 ≤ 4 * K + K := Nat.add_le_add_left hK _
      _ = 5 * K * 1 := by ring
      _ ≤ 20 * K * (n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right K (by decide)) (by omega)
  calc (4 * K + 1) * Mw ≤ (20 * K * (n + 2)) * Mw := Nat.mul_le_mul_right Mw h1
    _ = 20 * K * (n + 2) * Mw := by ring

private theorem ccBudget_w3 {K n Mw : Nat} (hK : 1 ≤ K) (hM : 20 ≤ Mw) :
    let cImp := Mw + Mw + 4 * (K * 1)
    (cImp + cImp + Mw + 4 * (K * 1)) + Mw + 4 * (K * 1) ≤ 20 * K * (n + 2) * Mw := by
  intro cImp
  have hK1 : 4 * (K * 1) ≤ 4 * (K * Mw) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left K (by omega))
  have hMK : Mw ≤ K * Mw := by simpa using Nat.mul_le_mul_right Mw hK
  calc (cImp + cImp + Mw + 4 * (K * 1)) + Mw + 4 * (K * 1)
      = 6 * Mw + 4 * (4 * (K * 1)) := by dsimp [cImp]; ring
    _ ≤ 6 * (K * Mw) + 4 * (4 * (K * Mw)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 hMK) (Nat.mul_le_mul_left 4 hK1)
    _ = 22 * K * 1 * Mw := by ring
    _ ≤ 20 * K * (n + 2) * Mw := by
        have h22 : 22 * K * 1 ≤ 20 * K * (n + 2) := by
          calc 22 * K * 1 ≤ 40 * K := by omega
            _ = 20 * K * 2 := by ring
            _ ≤ 20 * K * (n + 2) := Nat.mul_le_mul_left _ (by omega)
        exact Nat.mul_le_mul_right Mw h22

private theorem ccBudget_master_step {K n Mw Mmaster r c0 : Nat}
    (hMm : 20 * (n + 2) * Mw ≤ Mmaster) :
    c0 + 20 * K * (n + 2) * Mw + 4 * (K * Mmaster) + r * (24 * K * Mmaster) ≤
      c0 + (r + 1) * (24 * K * Mmaster) := by
  have h1 : 20 * K * (n + 2) * Mw ≤ 20 * (K * Mmaster) := by
    calc 20 * K * (n + 2) * Mw = K * (20 * (n + 2) * Mw) := by ring
      _ ≤ K * Mmaster := Nat.mul_le_mul_left K hMm
      _ = 1 * (K * Mmaster) := by ring
      _ ≤ 20 * (K * Mmaster) := Nat.mul_le_mul_right _ (by decide)
  have hring : 20 * (K * Mmaster) + 4 * (K * Mmaster) + r * (24 * K * Mmaster) =
      (r + 1) * (24 * K * Mmaster) := by ring
  omega

private theorem ccFormSize_iff_vars (a b : Nat) {M : Nat} (hM : 20 ≤ M) :
    ((PForm.var a).iff (PForm.var b)).formSize ≤ M := by
  have h11 : ((PForm.var a).iff (PForm.var b)).formSize = 11 := rfl
  omega

private theorem ccFormSize_clause3 {N : Nat} (c : Clause N) (hc : c.length ≤ 3)
    {M : Nat} (hM : 20 ≤ M) :
    (qClauseToPForm (clauseToQClause c)).formSize ≤ M := by
  have h1 := formSize_qClauseToPForm_le (clauseToQClause c)
  have hl : (clauseToQClause c).length = c.length := by simp [clauseToQClause]
  rw [hl] at h1; omega

private theorem ccRefutationPolyBound (n k : Nat) {K Ssz Psz : Nat}
    (hK : 1 ≤ K) (hS : Ssz ≤ ccTotalQBFVars n k)
    (hP : Psz ≤ (6 * ccNumW n k + 20 * (n + 2) * (6 * n + 20) + 1) +
      ccNumW n k * (24 * K * (6 * ccNumW n k + 20 * (n + 2) * (6 * n + 20) + 1))) :
    ccTotalQBFVars n k + Ssz + Psz + 2 ≤ 25000 * K * (n + k + 2) ^ 8 := by
  let D := n + k + 2
  let Mw := 6 * n + 20
  let Mmaster := 6 * ccNumW n k + 20 * (n + 2) * Mw + 1
  have hnD : n ≤ D := by dsimp [D]; omega
  have hkD : k ≤ D := by dsimp [D]; omega
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  have hkn_D2 : k * n ≤ D ^ 2 := by
    calc k * n ≤ D * D := Nat.mul_le_mul hkD hnD
      _ = D ^ 2 := (Nat.pow_two D).symm
  have hW_le : ccNumW n k ≤ 3 * D ^ 4 := by
    have hk_le : k ≤ D ^ 4 :=
      Nat.le_trans hkD (by simpa using Nat.pow_le_pow_right hD_pos (by decide : 1 ≤ 4))
    have hk2 : k ≤ D ^ 2 :=
      Nat.le_trans hkD (by simpa using Nat.pow_le_pow_right hD_pos (by decide : 1 ≤ 2))
    have h2_le : (k * n) * k ≤ D ^ 4 := by
      calc (k * n) * k ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul hkn_D2 hk2
        _ = D ^ 4 := by ring
    have h3_le : (k * n) * (k * n) ≤ D ^ 4 := by
      calc (k * n) * (k * n) ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul hkn_D2 hkn_D2
        _ = D ^ 4 := by ring
    dsimp only [ccNumW]; omega
  have hTot_le : ccTotalQBFVars n k ≤ 6 * D ^ 4 := by
    have hn2_D4 : n * n ≤ D ^ 4 := by
      calc n * n ≤ D * D := Nat.mul_le_mul hnD hnD
        _ = D ^ 2 := (Nat.pow_two D).symm
        _ ≤ D ^ 4 := Nat.pow_le_pow_right hD_pos (by decide)
    have hkn_D4 : k * n ≤ D ^ 4 :=
      Nat.le_trans hkn_D2 (Nat.pow_le_pow_right hD_pos (by decide))
    dsimp only [ccTotalQBFVars, ccPrivCount]; omega
  have hMm_le : Mmaster ≤ 340 * D ^ 4 := by
    have hMw_le : Mw ≤ 16 * D := by dsimp [Mw, D]; omega
    have hn2 : n + 2 ≤ D := by dsimp [D]; omega
    have h2 : 20 * (n + 2) * Mw ≤ 320 * D ^ 4 := by
      calc 20 * (n + 2) * Mw ≤ 20 * D * (16 * D) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 hn2) hMw_le
        _ = 320 * D ^ 2 := by ring
        _ ≤ 320 * D ^ 4 := Nat.mul_le_mul_left 320 (Nat.pow_le_pow_right hD_pos (by decide))
    have h1_D4 : 1 ≤ D ^ 4 := Nat.pow_pos hD_pos
    have h6W : 6 * ccNumW n k ≤ 18 * D ^ 4 := by omega
    dsimp only [Mmaster]; omega
  have hD48 : D ^ 4 ≤ D ^ 8 := Nat.pow_le_pow_right hD_pos (by decide)
  have hD1 : 1 ≤ D ^ 8 := Nat.pow_pos hD_pos
  have hPsz_le : Psz ≤ 24820 * K * D ^ 8 := by
    refine Nat.le_trans hP ?_
    calc Mmaster + ccNumW n k * (24 * K * Mmaster)
        ≤ (340 * D ^ 4) + (3 * D ^ 4) * (24 * K * (340 * D ^ 4)) :=
          Nat.add_le_add hMm_le (Nat.mul_le_mul hW_le (Nat.mul_le_mul_left _ hMm_le))
      _ ≤ (340 * D ^ 8) + 24480 * K * D ^ 8 := by
          have hr : (3 * D ^ 4) * (24 * K * (340 * D ^ 4)) = 24480 * K * D ^ 8 := by ring
          rw [hr]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 340 hD48) _
      _ ≤ 340 * K * D ^ 8 + 24480 * K * D ^ 8 := by
          have h340 : 340 * D ^ 8 ≤ 340 * K * D ^ 8 := by
            calc 340 * D ^ 8 = 340 * 1 * D ^ 8 := by ring
              _ ≤ 340 * K * D ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 340 hK)
          exact Nat.add_le_add_right h340 _
      _ = 24820 * K * D ^ 8 := by ring
  have hTot_D8 : ccTotalQBFVars n k ≤ 6 * K * D ^ 8 := by
    calc ccTotalQBFVars n k ≤ 6 * D ^ 4 := hTot_le
      _ ≤ 6 * D ^ 8 := Nat.mul_le_mul_left 6 hD48
      _ = 6 * 1 * D ^ 8 := by ring
      _ ≤ 6 * K * D ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hK)
  have h2_D8 : 2 ≤ 2 * K * D ^ 8 := by
    calc 2 = 2 * 1 * 1 := by omega
      _ ≤ 2 * K * D ^ 8 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hD1
  calc ccTotalQBFVars n k + Ssz + Psz + 2
      ≤ 6 * K * D ^ 8 + 6 * K * D ^ 8 + 24820 * K * D ^ 8 + 2 * K * D ^ 8 :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add hTot_D8 (Nat.le_trans hS hTot_D8)) hPsz_le) h2_D8
    _ = 24834 * K * D ^ 8 := by ring
    _ ≤ 25000 * K * D ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (by decide))

/-- **BCMS Theorem 20 (`qfrege_cliqueCoClique_poly_refutation`):**
`Frege + ∀-red` refutes the genuine QBF `cliqueCoCliquePCNF n k` in polynomial size
`≤ 1000 * forwardSchemaConst * (25000 * ccSchemaConst * (n + k + 2) ^ 8) ^ 2` via the copycat
formula strategy `r_{i, u} := q_{i, u}`. -/
theorem qfrege_cliqueCoClique_poly_refutation (n k : Nat) :
    ∃ π : QFregeProof (cliqueCoCliquePCNF n k),
      π.proofSize ≤
        1000 * forwardSchemaConst * (25000 * ccSchemaConst * (n + k + 2) ^ 8) ^ 2 := by
  let Φ := cliqueCoCliquePCNF n k
  let S := ccCopycatStrategy n k
  let hyps := formulaSubstHyps Φ S
  have hB := ccSchemaConst_bounds
  let Mw : Nat := 6 * n + 20
  have hMw20 : 20 ≤ Mw := by dsimp only [Mw]; omega
  have hMw1 : 1 ≤ Mw := by omega
  have hcl_hyp : ∀ c : Clause (ccTotalQBFVars n k),
      c ∈ ccQBFClausesA n k ∨ c ∈ ccQBFClausesB n k →
      qClauseToPForm (clauseToQClause c) ∈ hyps := by
    intro c hc
    have hmem_cnf : c ∈ ccQBFClausesA n k ++ ccQBFClausesB n k := List.mem_append.mpr hc
    have hmem_mat : clauseToQClause c ∈ Φ.matrix := List.mem_map_of_mem hmem_cnf
    exact List.mem_append_right _ (List.mem_map_of_mem hmem_mat)
  have hcl3_d : ∀ c : Clause (ccTotalQBFVars n k),
      (c ∈ ccQBFClausesA n k ∨ c ∈ ccQBFClausesB n k) → c.length ≤ 3 →
      GFDerives hyps [] (qClauseToPForm (clauseToQClause c)) Mw := fun c hc hlen =>
    (GFDerives.of_hyp (hcl_hyp c hc)).mono (fun _ h => h) (ccFormSize_clause3 c hlen hMw20)
  have heq_d : ∀ (i : Fin k) (u : Fin n),
      GFDerives hyps []
        ((PForm.var (ccQBFVarR n k i u).val).iff (PForm.var (ccQBFVarQ n k i u).val)) Mw := by
    intro i u
    have hqo := (indexedCNFToPCNF_levelOf
      (cliqueCoCliqueSplitQCP n k).toQCP.quant (ccQBFClausesA n k ++ ccQBFClausesB n k)
      (ccQBFVarR n k i u)).2
    have hqu : (cliqueCoCliqueSplitQCP n k).toQCP.quant (ccQBFVarR n k i u) = .univ := by
      dsimp only [SplitQCPInstance.toQCP, cliqueCoCliqueSplitQCP, ccQBFVarR, splitPrivVar]
      have hnot : ¬(n * n + (k * n + (ccPairIdx i u).val) < n * n) := by omega
      simp only [hnot, ↓reduceDIte]
      have hlt := (ccPairIdx i u).isLt
      simp [hlt]
    rw [hqu] at hqo
    have hur : (ccQBFVarR n k i u).val ∈ univVarsRev Φ := mem_univVarsRev_iff.mpr hqo
    have hresp : S.resp (ccQBFVarR n k i u).val = PForm.var (ccQBFVarQ n k i u).val := by
      dsimp only [S, ccCopycatStrategy, ccQBFVarR, ccQBFVarQ, splitPrivVar]
      congr 1; omega
    have hmem : ((PForm.var (ccQBFVarR n k i u).val).iff
        (PForm.var (ccQBFVarQ n k i u).val)) ∈ hyps := by
      rw [← hresp]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(ccQBFVarR n k i u).val, hur, rfl⟩)
    exact (GFDerives.of_hyp hmem).mono (fun _ h => h) (ccFormSize_iff_vars _ _ hMw20)
  have hkill_w : ∀ wIdx : Fin (ccNumW n k),
      GFDerives hyps [] (PForm.var (ccQBFVarW n k wIdx).val).neg
        (20 * ccSchemaConst * (n + 2) * Mw) := by
    intro wIdx
    by_cases hw1 : wIdx.val < k
    · let i : Fin k := ⟨wIdx.val, hw1⟩
      have hw_eq : wIdx = ccW1Idx n k i := Fin.ext rfl
      rw [hw_eq]
      let wv := (ccQBFVarW n k (ccW1Idx n k i)).val
      let rowLits : List (Lit (ccTotalQBFVars n k)) :=
        (List.finRange n).map fun u => ⟨ccQBFVarQ n k i u, true⟩
      have hrow_hyp : qClauseToPForm (clauseToQClause rowLits) ∈ hyps :=
        hcl_hyp rowLits (Or.inl (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
      have hrow_sz : (qClauseToPForm (clauseToQClause rowLits)).formSize ≤ Mw := by
        have h1 := formSize_qClauseToPForm_le (clauseToQClause rowLits)
        have hlen : (clauseToQClause rowLits).length = n := by simp [clauseToQClause, rowLits]
        rw [hlen] at h1; dsimp only [Mw]; omega
      have hrow_der : GFDerives hyps [] (qClauseToPForm (clauseToQClause rowLits)) Mw :=
        (GFDerives.of_hyp hrow_hyp).mono (fun _ h => h) hrow_sz
      have hinit : GFDerives hyps []
          (PForm.or (PForm.var wv).neg (qClauseToPForm (clauseToQClause rowLits)))
          ((4 * ccSchemaConst + 1) * Mw) := by
        refine gf_schema1 ccOrIntroNegSchema hB.2.2.1
          [PForm.var wv, qClauseToPForm (clauseToQClause rowLits)] hMw1 ?_ hrow_der rfl
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hMw1
        · exact hrow_sz
      have hpeel : ∀ (us : List (Fin n)),
          us.length ≤ n →
          ∀ {c0 : Nat},
          GFDerives hyps []
            (PForm.or (PForm.var wv).neg
              (qClauseToPForm (clauseToQClause (us.map fun u => ⟨ccQBFVarQ n k i u, true⟩)))) c0 →
          GFDerives hyps [] (PForm.or (PForm.var wv).neg PForm.bot)
            (c0 + us.length * (6 * ccSchemaConst * Mw)) := by
        intro us
        induction us with
        | nil =>
            intro _ c0 h0
            simpa [clauseToQClause, qClauseToPForm] using h0
        | cons u rest ih =>
            intro hlen_le c0 h0
            let restForm := qClauseToPForm
              (clauseToQClause (rest.map fun u' => ⟨ccQBFVarQ n k i u', true⟩))
            have hrest_sz : restForm.formSize ≤ Mw := by
              have h1 := formSize_qClauseToPForm_le
                (clauseToQClause (rest.map fun u' => ⟨ccQBFVarQ n k i u', true⟩))
              have hl : (clauseToQClause (rest.map fun u' => ⟨ccQBFVarQ n k i u', true⟩)).length =
                  rest.length := by simp [clauseToQClause]
              rw [hl] at h1
              simp only [List.length_cons] at hlen_le
              dsimp only [restForm, Mw]; omega
            have hguard_d : GFDerives hyps []
                (PForm.or (PForm.var wv).neg
                  (PForm.or (PForm.var (ccQBFVarR n k i u).val).neg PForm.bot)) Mw :=
              hcl3_d [⟨ccQBFVarW n k (ccW1Idx n k i), false⟩, ⟨ccQBFVarR n k i u, false⟩]
                (Or.inr (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (by
                    rw [List.mem_flatMap]
                    exact ⟨i, List.mem_finRange i,
                      List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩)))))
                (by simp)
            have hstep : GFDerives hyps [] (PForm.or (PForm.var wv).neg restForm)
                (c0 + Mw + Mw + 4 * (ccSchemaConst * Mw)) := by
              refine gf_schema3 ccW1StepSchema hB.2.2.2.2.1
                [PForm.var wv, PForm.var (ccQBFVarQ n k i u).val,
                 PForm.var (ccQBFVarR n k i u).val, restForm]
                hMw1 ?_ h0 (heq_d i u) hguard_d rfl rfl rfl
              intro f hf
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl
              · exact hMw1
              · exact hMw1
              · exact hMw1
              · exact hrest_sz
            have hih := ih (by simp at hlen_le; omega) hstep
            exact hih.mono (fun _ h => h) (ccBudget_w1_step hB.1)
      have hpeeled := hpeel (List.finRange n) (by simp) hinit
      rw [List.length_finRange] at hpeeled
      have hunit : GFDerives hyps [PForm.or (PForm.var wv).neg PForm.bot]
          (PForm.var wv).neg (4 * (ccSchemaConst * 1)) :=
        GFDerives.schemaApply ccUnitNegSchema hB.2.2.2.1 [PForm.var wv] (Nat.le_refl 1)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact Nat.le_refl 1)
          (fun P hP => by obtain rfl := List.mem_singleton.mp hP; exact List.mem_cons_self)
          (by decide)
      exact (GFDerives.chain hpeeled hunit).mono (fun _ h => h) (ccBudget_w1_end hB.1 hMw1)
    · by_cases hw2 : wIdx.val < k + (k * n) * k
      · let p2 : Fin ((k * n) * k) := ⟨wIdx.val - k, by omega⟩
        let iu := ccUnpairFst p2
        let j := ccUnpairSnd p2
        let i := ccUnpairFst iu
        let u := ccUnpairSnd iu
        have hw_eq : wIdx = ccW2Idx n k i j u := by
          apply Fin.ext
          have h1 : ccPairIdx (ccPairIdx i u) j = p2 := by
            dsimp only [i, u, iu, j]; rw [ccPairIdx_unpair, ccPairIdx_unpair]
          dsimp only [ccW2Idx]; rw [h1]; dsimp only [p2]; omega
        rw [hw_eq]
        let wv := (ccQBFVarW n k (ccW2Idx n k i j u)).val
        by_cases hij : i = j
        · have hd0 : GFDerives hyps [] (PForm.or (PForm.var wv).neg PForm.bot) Mw :=
            hcl3_d [⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩]
              (Or.inr (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (by
                  simp only [List.mem_flatMap]
                  exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                    by simp [hij]⟩)))))
              (by simp)
          have hd1 := gf_schema1 ccUnitNegSchema hB.2.2.2.1 [PForm.var wv] hMw1
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hMw1) hd0 rfl
          exact hd1.mono (fun _ h => h) (ccBudget_unit hB.1)
        · have hg1_d : GFDerives hyps []
              (PForm.or (PForm.var wv).neg
                (PForm.or (PForm.var (ccQBFVarR n k i u).val) PForm.bot)) Mw :=
            hcl3_d [⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩, ⟨ccQBFVarR n k i u, true⟩]
              (Or.inr (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (by
                  simp only [List.mem_flatMap]
                  exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                    by simp [hij]⟩)))))
              (by simp)
          have hg2_d : GFDerives hyps []
              (PForm.or (PForm.var wv).neg
                (PForm.or (PForm.var (ccQBFVarR n k j u).val) PForm.bot)) Mw :=
            hcl3_d [⟨ccQBFVarW n k (ccW2Idx n k i j u), false⟩, ⟨ccQBFVarR n k j u, true⟩]
              (Or.inr (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (by
                  simp only [List.mem_flatMap]
                  exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                    by simp [hij]⟩)))))
              (by simp)
          have hcol_d : GFDerives hyps []
              (PForm.or (PForm.var (ccQBFVarQ n k i u).val).neg
                (PForm.or (PForm.var (ccQBFVarQ n k j u).val).neg PForm.bot)) Mw :=
            hcl3_d [⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j u, false⟩]
              (Or.inl (List.mem_append_left _ (List.mem_append_right _ (by
                simp only [List.mem_flatMap]
                refine ⟨i, List.mem_finRange i, j, List.mem_finRange j, ?_⟩
                simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
                exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))))
              (by simp)
          have himp1 := gf_schema2 ccPosGuardImpSchema hB.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarR n k i u).val,
             PForm.var (ccQBFVarQ n k i u).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
            (heq_d i u) hg1_d rfl rfl
          have himp2 := gf_schema2 ccPosGuardImpSchema hB.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarR n k j u).val,
             PForm.var (ccQBFVarQ n k j u).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
            (heq_d j u) hg2_d rfl rfl
          have hkill := gf_schema3 ccW2KillSchema hB.2.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarQ n k i u).val,
             PForm.var (ccQBFVarQ n k j u).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
            himp1 himp2 hcol_d rfl rfl rfl
          exact hkill.mono (fun _ h => h)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (ccBudget_w3 (n := n) hB.1 hMw20)))
      · let p3 : Fin ((k * n) * (k * n)) :=
          ⟨wIdx.val - (k + (k * n) * k), by have := wIdx.isLt; dsimp only [ccNumW] at this; omega⟩
        let iu := ccUnpairFst p3
        let jv := ccUnpairSnd p3
        let i := ccUnpairFst iu
        let u := ccUnpairSnd iu
        let j := ccUnpairFst jv
        let v := ccUnpairSnd jv
        have hw_eq : wIdx = ccW3Idx n k i j u v := by
          apply Fin.ext
          have h1 : ccPairIdx (ccPairIdx i u) (ccPairIdx j v) = p3 := by
            dsimp only [i, u, j, v, iu, jv]
            rw [ccPairIdx_unpair, ccPairIdx_unpair, ccPairIdx_unpair]
          dsimp only [ccW3Idx]; rw [h1]; dsimp only [p3]; omega
        rw [hw_eq]
        let wv := (ccQBFVarW n k (ccW3Idx n k i j u v)).val
        by_cases hdiag : i = j ∨ u = v
        · have hd0 : GFDerives hyps [] (PForm.or (PForm.var wv).neg PForm.bot) Mw :=
            hcl3_d [⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩]
              (Or.inr (List.mem_append_left _ (List.mem_append_right _ (by
                simp only [List.mem_flatMap]
                exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
                  v, List.mem_finRange v, by simp [hdiag]⟩))))
              (by simp)
          have hd1 := gf_schema1 ccUnitNegSchema hB.2.2.2.1 [PForm.var wv] hMw1
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hMw1) hd0 rfl
          exact hd1.mono (fun _ h => h) (ccBudget_unit hB.1)
        · have hij : i ≠ j := fun h => hdiag (Or.inl h)
          have huv : u ≠ v := fun h => hdiag (Or.inr h)
          have hmem3 : ∀ c ∈
              ([[⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarR n k i u, true⟩],
                [⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarR n k j v, true⟩],
                [⟨ccQBFVarW n k (ccW3Idx n k i j u v), false⟩, ⟨ccQBFVarP n k u v, false⟩]] :
                List (Clause _)),
              c ∈ ccQBFClausesB n k := by
            intro c hc
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            simp only [List.mem_flatMap]
            refine ⟨i, List.mem_finRange i, j, List.mem_finRange j, u, List.mem_finRange u,
              v, List.mem_finRange v, ?_⟩
            simpa [hdiag] using hc
          have hg1_d : GFDerives hyps []
              (PForm.or (PForm.var wv).neg
                (PForm.or (PForm.var (ccQBFVarR n k i u).val) PForm.bot)) Mw :=
            hcl3_d _ (Or.inr (hmem3 _ List.mem_cons_self)) (by simp)
          have hg2_d : GFDerives hyps []
              (PForm.or (PForm.var wv).neg
                (PForm.or (PForm.var (ccQBFVarR n k j v).val) PForm.bot)) Mw :=
            hcl3_d _ (Or.inr (hmem3 _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by simp)
          have hg3_d : GFDerives hyps []
              (PForm.or (PForm.var wv).neg
                (PForm.or (PForm.var (ccQBFVarP n k u v).val).neg PForm.bot)) Mw :=
            hcl3_d _
              (Or.inr (hmem3 _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              (by simp)
          have hedge_d : GFDerives hyps []
              (PForm.or (PForm.var (ccQBFVarQ n k i u).val).neg
                (PForm.or (PForm.var (ccQBFVarQ n k j v).val).neg
                  (PForm.or (PForm.var (ccQBFVarP n k u v).val) PForm.bot))) Mw :=
            hcl3_d [⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j v, false⟩,
                ⟨ccQBFVarP n k u v, true⟩]
              (Or.inl (List.mem_append_right _ (by
                simp only [List.mem_flatMap]
                refine ⟨i, List.mem_finRange i, j, List.mem_finRange j, ?_⟩
                simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, List.mem_flatMap]
                refine ⟨u, List.mem_finRange u, v, List.mem_finRange v, ?_⟩
                simp [huv])))
              (by simp)
          have himp1 := gf_schema2 ccPosGuardImpSchema hB.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarR n k i u).val,
             PForm.var (ccQBFVarQ n k i u).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
            (heq_d i u) hg1_d rfl rfl
          have himp2 := gf_schema2 ccPosGuardImpSchema hB.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarR n k j v).val,
             PForm.var (ccQBFVarQ n k j v).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
            (heq_d j v) hg2_d rfl rfl
          have himpP := gf_schema3 ccW3MidSchema hB.2.2.2.2.2.2.2.1
            [PForm.var wv, PForm.var (ccQBFVarQ n k i u).val,
             PForm.var (ccQBFVarQ n k j v).val, PForm.var (ccQBFVarP n k u v).val]
            (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 1)
            himp1 himp2 hedge_d rfl rfl rfl
          have hkill := gf_schema2 ccW3EndSchema hB.2.2.2.2.2.2.2.2
            [PForm.var wv, PForm.var (ccQBFVarP n k u v).val] (Nat.le_refl 1)
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl <;> exact Nat.le_refl 1)
            himpP hg3_d rfl rfl
          exact hkill.mono (fun _ h => h) (ccBudget_w3 hB.1 hMw20)
  let Mmaster : Nat := 6 * ccNumW n k + 20 * (n + 2) * Mw + 1
  have hMm1 : 1 ≤ Mmaster := by dsimp only [Mmaster]; omega
  let masterLits : List (Lit (ccTotalQBFVars n k)) :=
    (List.finRange (ccNumW n k)).map fun wIdx => ⟨ccQBFVarW n k wIdx, true⟩
  have hmaster_hyp : qClauseToPForm (clauseToQClause masterLits) ∈ hyps :=
    hcl_hyp masterLits (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
  have hmaster_sz : (qClauseToPForm (clauseToQClause masterLits)).formSize ≤ Mmaster := by
    have h1 := formSize_qClauseToPForm_le (clauseToQClause masterLits)
    have hl : (clauseToQClause masterLits).length = ccNumW n k := by
      simp [clauseToQClause, masterLits]
    rw [hl] at h1; dsimp only [Mmaster]; omega
  have hmaster_d : GFDerives hyps [] (qClauseToPForm (clauseToQClause masterLits)) Mmaster :=
    (GFDerives.of_hyp hmaster_hyp).mono (fun _ h => h) hmaster_sz
  have hcut_all : ∀ (ws : List (Fin (ccNumW n k))),
      ws.length ≤ ccNumW n k →
      ∀ {c0 : Nat},
      GFDerives hyps []
        (qClauseToPForm (clauseToQClause (ws.map fun wIdx => ⟨ccQBFVarW n k wIdx, true⟩))) c0 →
      GFDerives hyps [] PForm.bot
        (c0 + ws.length * (24 * ccSchemaConst * Mmaster)) := by
    intro ws
    induction ws with
    | nil =>
        intro _ c0 h0
        simpa [clauseToQClause, qClauseToPForm] using h0
    | cons wIdx rest ih =>
        intro hlen_le c0 h0
        let restForm := qClauseToPForm
          (clauseToQClause (rest.map fun w' => ⟨ccQBFVarW n k w', true⟩))
        have hrest_sz : restForm.formSize ≤ Mmaster := by
          have h1 := formSize_qClauseToPForm_le
            (clauseToQClause (rest.map fun w' => ⟨ccQBFVarW n k w', true⟩))
          have hl : (clauseToQClause (rest.map fun w' => ⟨ccQBFVarW n k w', true⟩)).length =
              rest.length := by simp [clauseToQClause]
          rw [hl] at h1
          simp only [List.length_cons] at hlen_le
          dsimp only [restForm, Mmaster]; omega
        have hstep : GFDerives hyps [] restForm
            (c0 + 20 * ccSchemaConst * (n + 2) * Mw + 4 * (ccSchemaConst * Mmaster)) :=
          gf_schema2 ccDisjCutSchema hB.2.1
            [PForm.var (ccQBFVarW n k wIdx).val, restForm] hMm1
            (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl
              · exact hMm1
              · exact hrest_sz)
            h0 (hkill_w wIdx) rfl rfl
        have hih := ih (by simp at hlen_le; omega) hstep
        exact hih.mono (fun _ h => h)
          (ccBudget_master_step (by dsimp only [Mmaster]; omega))
  have hbot := hcut_all (List.finRange (ccNumW n k)) (by simp) hmaster_d
  rw [List.length_finRange] at hbot
  obtain ⟨π_f, hπ_f⟩ := exists_genFregeDeriv_of_gfDerives_bot hbot
  obtain ⟨π_qf, hπ_qf⟩ := qfrege_from_formula_strategy_and_frege S π_f
  refine ⟨π_qf, Nat.le_trans hπ_qf ?_⟩
  have hlen_Φ : Φ.qprefix.length = ccTotalQBFVars n k := by simp [Φ, cliqueCoCliquePCNF]
  have hsum_le : Φ.qprefix.length + S.size + π_f.proofSize + 2 ≤
      25000 * ccSchemaConst * (n + k + 2) ^ 8 := by
    rw [hlen_Φ]
    exact ccRefutationPolyBound n k hB.1 (ccCopycatStrategy_size_le n k) hπ_f
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_le 2)

/-- **BCMS Theorems 19 & 20 (`qfrege_exponentially_separates_from_semQCP_and_qcp`):**
Unconditional genuine-QBF exponential separation of `Frege + ∀-red` from both semantic
`semCP + ∀-red` and syntactic `CP + ∀-red` on `cliqueCoCliquePCNF n (t ^ 2 + 1)`, paired with
`TC⁰-Frege + ∀-red ≤_p Frege + ∀-red` (`qTC0Frege_p_simulates_in_qFrege`) and propositional
`CP* ≤_p TC⁰-Frege ≤_p Frege`. -/
theorem qfrege_exponentially_separates_from_semQCP_and_qcp :
    (∀ {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ),
      ∃ π' : QFregeProof Φ,
        π'.proofSize ≤
          2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      (∃ π_qf : QFregeProof (cliqueCoCliquePCNF n (t ^ 2 + 1)),
        π_qf.proofSize ≤
          1000 * forwardSchemaConst *
            (25000 * ccSchemaConst * (n + (t ^ 2 + 1) + 2) ^ 8) ^ 2) ∧
      (∀ π_sem : SemQCPProof (pcnfToQCP (cliqueCoCliquePCNF n (t ^ 2 + 1))),
        2 ^ t ≤ (n * n + 1) * π_sem.size + 1) ∧
      (∀ π_cp : QCPProof (pcnfToQCP (cliqueCoCliquePCNF n (t ^ 2 + 1))),
        2 ^ t ≤ (n * n + 1) * π_cp.size + 1)) := by
  refine ⟨fun π => qTC0Frege_p_simulates_in_qFrege π, fun {t n} ht hn => ?_⟩
  have hlb := cliqueCoCliquePCNF_tight_exp_lb ht hn
  exact ⟨qfrege_cliqueCoClique_poly_refutation n (t ^ 2 + 1), hlb.1, hlb.2⟩


end PNP.BCMS16QBFCPHierarchySeparations
