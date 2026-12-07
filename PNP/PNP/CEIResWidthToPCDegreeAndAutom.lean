/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.BSWWidthBoundedResAutomator
import PNP.TreeResBeamePitassiAutomator
import PNP.PCRSizeDegreeTradeoff
import PNP.StaticVsDynamicAlgebraicAtlas

/-!
# CEI Resolution Width-to-Degree Simulation, Sub-Exponential `PC_F`/`PCR_F` Automation, & `NS_F` Contrast

This module bridges the Clegg–Edmonds–Impagliazzo (*STOC '96*) degree-bounded Gröbner proof-search
algorithm (`PNP.CEIDegreeBoundedGroebnerAlg`) to Resolution width/size bounds, Ben-Sasson–Wigderson
(`BSW`) / Impagliazzo–Pudlák–Sgall (`IPS99`) size–degree tradeoffs, and static-vs-dynamic algebraic
proof separations:

1. **Exact CEI Width-to-Degree Simulation (`dagRes_width_to_pcr_and_pc_degree`):**
   - Constructively compiles any `DAGResProof cnf` of width `w` over any `[Field F]` into both a
     `PCRProof F cnf` and a `PCProof F (cnf.map (clausePoly F))` of degree
     `≤ max (w + 1) (cnfMaxLen cnf)` (and exact `≤ w + 1` whenever input clauses are `Nodup`),
     with explicit linear step-length growth `O(π.size · (w + cnfMaxLen cnf + 1))`.
2. **Constructive `TreeRes` `O(log S)` & `DAGRes` `O(√(n log S))` Degree Bounds:**
   - Combines `bsw_tree_width_to_size` and `bsw_subexp_automates_dagRes` with Section 1 to convert
     any `TreeResProof cnf` of size `S` into `PC_F`/`PCR_F` refutations of degree
     `≤ cnfWidth cnf + Nat.log2 S + 1` (for `Nodup` CNFs) and any `DAGResProof cnf` of size `S`
     into `PC_F`/`PCR_F` refutations of degree
     `≤ min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 S + 1))) (2 * n) + 1`.
3. **Sub-Exponential `n ^ {O(√(n log S))}` `PCR_F` & `PC_F` Size Automators (`ceiPCRSizeAutomate`):**
   - Uses iterative degree-deepening CEI Gröbner search together with the IPS99 `PCR_F` size–degree
     bound (`pcr_degree_to_monomial_size_lb`) to automate `PCR_F` directly in time
     `n ^ {O(√(n log S) + k)}` over every `[Field F] [DecidableEq F]`, and likewise automates
     `PC_F` in quasi-polynomial time `n ^ {O(log S + k)}` on `TreeRes`-refutable CNFs and
     sub-exponential time `n ^ {O(√(n log S) + k)}` on `DAGRes`-refutable CNFs.
4. **Sharp Contrast with Static `AlgNS_F` (`chainIndCNF` & `pyrLiftCNF`):**
   - On `chainIndCNF n` (`n ≥ 1`), constant-degree CEI at `d = 2` is guaranteed to find a
     degree-`≤ 2` `PC_F` refutation in polynomial time (`≤ poly(n)`), whereas every static
     `AlgNS_F` refutation requires super-constant logarithmic degree `Nat.log 2 n + 1`.
   - On `pyrLiftCNF h` (`h ≥ 1`), constant-degree CEI at `d = 6` finds a degree-`≤ 6` `PC_F`
     refutation in polynomial time in `tri h`, whereas every static `AlgNS_F` refutation requires
     linear height degree `≥ h` and exponential monomial size `≥ 2 ^ ((h - 3) / 3)`.

## References

- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *Using the Groebner Basis
  Algorithm to Find Proofs of Unsatisfiability*, *STOC '96*, pp. 174–183.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower Bounds for Using the Polynomial
  Calculus to Prove the Pigeonhole Principle*, *Comput. Complex.* 8(2):127–144.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short Proofs Are Narrow — Resolution Made Simple*,
  *J. ACM* 48(2):149–169.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CEIResWidthToPCDegreeAndAutom

open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthBoundedResAutomator
open PNP.TreeResBeamePitassiAutomator
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen cnfMaxLen_eq_cnfWidth_of_nodup)
open PNP.PCRSizeDegreeTradeoff (pcr_degree_to_monomial_size_lb)
open PNP.NullstellensatzInductionBoundsCore (chainIndCNF)
open PNP.TreeCPDensityCore (tri)
open PNP.BCIPPebblingNSVsPCExponentialSep (pyrLiftCNF)
open PNP.StaticVsDynamicAlgebraicAtlas (chainInd_static_vs_dynamic_summary
  bcip_static_vs_dynamic_algebraic_sep)

section PCRClauseAlgebra

/-- Map a literal `l : Lit n` to its `PCR` twin variable index `pcrVar l.var (!l.sign)`. -/
def pcrLitVar {n : Nat} (l : Lit n) : Fin (2 * n) :=
  pcrVar l.var (!l.sign)

/-- Monomial exponent vector corresponding to `pcrClausePoly F c`. -/
noncomputable def pcrClauseMono {n : Nat} (c : Clause n) : Fin (2 * n) →₀ Nat :=
  c.foldr (fun l acc => acc + Finsupp.single (pcrLitVar l) 1) 0

/-- `pcrClausePoly F c` equals `MvPolynomial.monomial (pcrClauseMono c) 1`. -/
theorem pcrClausePoly_eq_monomial {F : Type} [Field F] {n : Nat} (c : Clause n) :
    pcrClausePoly F c = MvPolynomial.monomial (pcrClauseMono c) 1 := by
  induction c with
  | nil => simp [pcrClausePoly, pcrClauseMono]
  | cons l ls ih =>
      have hX : (MvPolynomial.X (pcrLitVar l) : MvPolynomial (Fin (2 * n)) F) =
          MvPolynomial.monomial (Finsupp.single (pcrLitVar l) 1) 1 := by
        rw [← pow_one (MvPolynomial.X (pcrLitVar l)), MvPolynomial.X_pow_eq_monomial]
      dsimp only [pcrClausePoly, pcrClauseMono] at ih ⊢
      rw [List.map_cons, List.prod_cons, ih, List.foldr_cons]
      change MvPolynomial.X (pcrLitVar l) * MvPolynomial.monomial (pcrClauseMono ls) 1 = _
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
      rfl

/-- `pcrClausePoly F c` is nonzero over every field `F`. -/
theorem pcrClausePoly_ne_zero {F : Type} [Field F] {n : Nat} (c : Clause n) :
    pcrClausePoly F c ≠ 0 := by
  rw [pcrClausePoly_eq_monomial]
  intro h0
  have := congrArg (fun p => p.coeff (pcrClauseMono c)) h0
  simp [MvPolynomial.coeff_monomial] at this

/-- Total degree of `pcrClauseMono c` equals `c.length`. -/
theorem monoDeg_pcrClauseMono {n : Nat} (c : Clause n) :
    monoDeg (pcrClauseMono c) = c.length := by
  induction c with
  | nil => simp [pcrClauseMono]
  | cons l ls ih =>
      simp only [pcrClauseMono, List.foldr_cons, monoDeg_add, monoDeg_single, List.length_cons]
      dsimp only [pcrClauseMono] at ih
      omega

/-- Exact total degree of `pcrClausePoly F c` over any field `F` is `c.length`. -/
theorem polyDeg_pcrClausePoly {F : Type} [Field F] {n : Nat} (c : Clause n) :
    polyDeg (pcrClausePoly F c) = c.length := by
  rw [← monoDeg_LM_eq_polyDeg, pcrClausePoly_eq_monomial, LM_monomial _ one_ne_zero,
    monoDeg_pcrClauseMono]

/-- Coordinatewise multiplicity of `pcrClauseMono c` counts occurrences of literals mapping to `idx`. -/
theorem pcrClauseMono_apply {n : Nat} (c : Clause n) (idx : Fin (2 * n)) :
    pcrClauseMono c idx = c.countP (fun l => decide (pcrLitVar l = idx)) := by
  induction c with
  | nil => simp [pcrClauseMono]
  | cons l ls ih =>
      simp only [pcrClauseMono, List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply,
        List.countP_cons]
      dsimp only [pcrClauseMono] at ih
      rw [ih]
      by_cases h : pcrLitVar l = idx
      · simp [h]
      · simp [h]

/-- `pcrLitVar` is injective on literals `Lit n`. -/
theorem pcrLitVar_injective {n : Nat} : Function.Injective (@pcrLitVar n) := by
  intro l₁ l₂ h
  have hv : l₁.var = l₂.var := by
    have := congrArg pcrUnvar h
    simpa [pcrLitVar] using this
  have hs : !l₁.sign = !l₂.sign := by
    have := congrArg pcrPol h
    simpa [pcrLitVar] using this
  cases l₁ with
  | mk v₁ s₁ =>
      cases l₂ with
      | mk v₂ s₂ =>
          dsimp at hv hs
          subst hv
          cases s₁ <;> cases s₂ <;> simp_all

/-- Permuting a clause preserves `pcrClausePoly F`. -/
theorem pcrClausePoly_perm {F : Type} [Field F] {n : Nat} {c₁ c₂ : Clause n}
    (h : c₁.Perm c₂) : pcrClausePoly F c₁ = pcrClausePoly F c₂ := by
  dsimp only [pcrClausePoly]
  exact (h.map _).prod_eq

/-- Two duplicate-free clauses with the same literal membership have identical `pcrClausePoly`. -/
theorem pcrClausePoly_eq_of_nodup_equiv {F : Type} [Field F] {n : Nat} {c₁ c₂ : Clause n}
    (h1 : c₁.Nodup) (h2 : c₂.Nodup) (heq : ∀ l : Lit n, l ∈ c₁ ↔ l ∈ c₂) :
    pcrClausePoly F c₁ = pcrClausePoly F c₂ :=
  pcrClausePoly_perm ((List.perm_ext_iff_of_nodup h1 h2).mpr heq)

/-- Clamping `pcrClauseMono c` yields `pcrClauseMono (dedupLits c)`. -/
theorem clampMono_pcrClauseMono {n : Nat} (c : Clause n) :
    clampMono (pcrClauseMono c) = pcrClauseMono (dedupLits c) := by
  ext idx
  rw [clampMono_apply, pcrClauseMono_apply, pcrClauseMono_apply]
  have hnd := nodup_dedupLits c
  have hle1 : ∀ (l : Clause n), l.Nodup → l.countP (fun x => decide (pcrLitVar x = idx)) ≤ 1 := by
    intro l hnd_l
    induction l with
    | nil => simp
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd_l
        rw [List.countP_cons]
        by_cases h : pcrLitVar a = idx
        · simp only [h, decide_true, ↓reduceIte]
          have h0 : as.countP (fun x => decide (pcrLitVar x = idx)) = 0 := by
            rw [List.countP_eq_zero]
            intro b hb hpb
            have hb_eq : pcrLitVar b = idx := of_decide_eq_true hpb
            have hab : b = a := pcrLitVar_injective (hb_eq.trans h.symm)
            subst hab
            exact ha_nin hb
          omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih has_nd
  have hpos_iff : ∀ (xs : Clause n),
      0 < xs.countP (fun l => decide (pcrLitVar l = idx)) ↔
        ∃ l ∈ xs, pcrLitVar l = idx := by
    intro xs
    rw [List.countP_pos_iff]
    simp only [decide_eq_true_eq]
  by_cases h0 : c.countP (fun l => decide (pcrLitVar l = idx)) = 0
  · simp only [h0, ↓reduceIte]
    symm
    rw [List.countP_eq_zero]
    intro l hl hpl
    have hc_mem : l ∈ c := mem_dedupLits.mp hl
    have hpos : 0 < c.countP (fun x => decide (pcrLitVar x = idx)) :=
      (hpos_iff c).mpr ⟨l, hc_mem, of_decide_eq_true hpl⟩
    omega
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < c.countP (fun l => decide (pcrLitVar l = idx)) := Nat.pos_of_ne_zero h0
    obtain ⟨l, hl_mem, hl_eq⟩ := (hpos_iff c).mp hpos
    have hd_pos : 0 < (dedupLits c).countP (fun x => decide (pcrLitVar x = idx)) :=
      (hpos_iff (dedupLits c)).mpr ⟨l, mem_dedupLits.mpr hl_mem, hl_eq⟩
    have hd_le := hle1 (dedupLits c) hnd
    omega

/-- Multiplicative subset decomposition for duplicate-free clauses: if `c₁ ⊆ c₂` are both `Nodup`,
then multiplying `pcrClausePoly F c₁` by the variables in `c₂ \ c₁` yields `pcrClausePoly F c₂`. -/
theorem pcrClausePoly_subset_mul {F : Type} [Field F] {n : Nat} {c₁ c₂ : Clause n}
    (h1 : c₁.Nodup) (h2 : c₂.Nodup) (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    let diff := c₂.filter fun l => !memBool l c₁
    ((diff.map pcrLitVar).map (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
        pcrClausePoly F c₁ = pcrClausePoly F c₂ := by
  intro diff
  have hmem_bool : ∀ (l : Lit n), memBool l c₁ = true ↔ l ∈ c₁ := by
    intro l
    dsimp only [memBool]
    rw [List.any_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hl; exact ⟨l, hl, rfl⟩
  have hnd_diff : diff.Nodup := h2.filter _
  have hdisj : ∀ l ∈ diff, l ∉ c₁ := by
    intro l hl hlc1
    have hf := (List.mem_filter.mp hl).2
    have hm : memBool l c₁ = true := (hmem_bool l).mpr hlc1
    rw [hm] at hf
    cases hf
  have hnd_app : (diff ++ c₁).Nodup :=
    List.nodup_append.mpr ⟨hnd_diff, h1, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hperm : (diff ++ c₁).Perm c₂ := by
    rw [List.perm_ext_iff_of_nodup hnd_app h2]
    intro l
    rw [List.mem_append, List.mem_filter]
    constructor
    · rintro (⟨hl2, _⟩ | hl1)
      · exact hl2
      · exact hsub l hl1
    · intro hl2
      by_cases hl1 : l ∈ c₁
      · exact Or.inr hl1
      · refine Or.inl ⟨hl2, ?_⟩
        cases hm : memBool l c₁
        · rfl
        · exact False.elim (hl1 ((hmem_bool l).mp hm))
  have hprod : ((diff.map pcrLitVar).map
      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
      pcrClausePoly F diff := by
    simp [pcrClausePoly, pcrLitVar, List.map_map, Function.comp_def]
  rw [hprod]
  have happ : pcrClausePoly F (diff ++ c₁) = pcrClausePoly F diff * pcrClausePoly F c₁ := by
    simp [pcrClausePoly, List.map_append, List.prod_append]
  rw [← happ]
  exact pcrClausePoly_perm hperm

/-- Emit `PC_F` steps reducing a monomial `MvPolynomial.monomial μ 1` (at `curIdx`) down to its
multilinearization `MvPolynomial.monomial (clampMono μ) 1` using Boolean axioms `X i ^ 2 - X i`,
without ever exceeding degree `monoDeg μ`. -/
noncomputable def emitReduceMonoClamp {F : Type} [Field F] {m : Nat}
    (steps : List (PCStep F m)) (curIdx : Nat) (μ : Fin m →₀ Nat) :
    List (PCStep F m) × Nat :=
  match hfind : (List.finRange m).find? (fun i => decide (2 ≤ μ i)) with
  | none => (steps, curIdx)
  | some i =>
      let idxBool := steps.length
      let steps1 := steps ++ [.boolStep i]
      let rem := μ - Finsupp.single i 2
      let mulRes := emitMulMono steps1 idxBool rem
      let idxNext := mulRes.1.length
      let steps2 := mulRes.1 ++ [.lincomb 1 curIdx (-1) mulRes.2]
      let μ' := rem + Finsupp.single i 1
      emitReduceMonoClamp steps2 idxNext μ'
termination_by monoDeg μ
decreasing_by
  have hi2 : 2 ≤ μ i := by
    have hp := List.find?_some hfind
    simpa only [decide_eq_true_eq] using hp
  have hdiv : monoDivides (Finsupp.single i 2) μ := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hi2
    · simp [Finsupp.single_apply, Ne.symm hji]
  have hadd : (μ - Finsupp.single i 2) + Finsupp.single i 2 = μ := monoDivides_tsub_add hdiv
  have hdeg := congrArg monoDeg hadd
  simp only [monoDeg_add, monoDeg_single] at hdeg ⊢
  omega

/-- Specification of `emitReduceMonoClamp`: derives `MvPolynomial.monomial (clampMono μ) 1`,
preserves `StepsDegLe axioms d` whenever `monoDeg μ ≤ d`, and appends at most
`monoDeg μ * (monoDeg μ + 2)` steps. -/
theorem emitReduceMonoClamp_spec {F : Type} [Field F] {m d : Nat}
    (axioms : List (MvPolynomial (Fin m) F))
    (steps : List (PCStep F m)) (curIdx : Nat) (μ : Fin m →₀ Nat)
    (hs : StepsDegLe axioms d steps)
    (hidx : curIdx < steps.length)
    (hval : (pcLines axioms steps).getD curIdx 0 = MvPolynomial.monomial μ (1 : F))
    (hdeg : monoDeg μ ≤ d) :
    let res := emitReduceMonoClamp steps curIdx μ
    res.1.length ≤ steps.length + monoDeg μ * (monoDeg μ + 2) ∧
    (∃ extra : List (PCStep F m), res.1 = steps ++ extra) ∧
    StepsDegLe axioms d res.1 ∧
    res.2 < res.1.length ∧
    (pcLines axioms res.1).getD res.2 0 = MvPolynomial.monomial (clampMono μ) (1 : F) := by
  induction hμ_deg : monoDeg μ using Nat.strong_induction_on generalizing steps curIdx μ with
  | _ k ih =>
      rw [emitReduceMonoClamp]
      split
      · rename_i hnone
        have hml : ∀ i : Fin m, μ i ≤ 1 := by
          intro i
          have hf := List.find?_eq_none.mp hnone i (List.mem_finRange i)
          simp only [decide_eq_true_eq] at hf
          omega
        have hclamp : clampMono μ = μ := by
          ext i
          rw [clampMono_apply]
          have hi := hml i
          by_cases h0 : μ i = 0
          · simp [h0]
          · simp [h0]; omega
        rw [hclamp]
        exact ⟨by dsimp; omega, ⟨[], by simp⟩, hs, hidx, hval⟩
      · rename_i i hfind
        have hi2 : 2 ≤ μ i := by
          have hp := List.find?_some hfind
          simpa only [decide_eq_true_eq] using hp
        have hdiv : monoDivides (Finsupp.single i 2) μ := by
          intro j
          by_cases hji : j = i
          · subst hji; simpa using hi2
          · simp [Finsupp.single_apply, Ne.symm hji]
        let rem := μ - Finsupp.single i 2
        have hrem_add : rem + Finsupp.single i 2 = μ := monoDivides_tsub_add hdiv
        have hrem_deg : monoDeg rem + 2 = monoDeg μ := by
          have h := congrArg monoDeg hrem_add
          simpa only [monoDeg_add, monoDeg_single] using h
        have hd2 : 2 ≤ d := by omega
        let steps1 := steps ++ [.boolStep i]
        have hs1 : StepsDegLe axioms d steps1 :=
          stepsDegLe_append_singleton hs (.boolStep i)
            (by dsimp only [pcEvalStep]; rw [polyDeg_boolAx i]; exact hd2)
        have hidx1 : steps.length < steps1.length := by simp [steps1]
        have hval1 : (pcLines axioms steps1).getD steps.length 0 =
            MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
          dsimp only [steps1]
          rw [pcLines_append_singleton_getD]
          rfl
        have hprod_eq : MvPolynomial.monomial rem (1 : F) *
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
            MvPolynomial.monomial μ 1 - MvPolynomial.monomial (rem + Finsupp.single i 1) 1 := by
          have hX2 : (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ 2 =
              MvPolynomial.monomial (Finsupp.single i 2) 1 := MvPolynomial.X_pow_eq_monomial
          have hX1 : (MvPolynomial.X i : MvPolynomial (Fin m) F) =
              MvPolynomial.monomial (Finsupp.single i 1) 1 := by
            rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
          rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, hrem_add]
        have hprod_deg : polyDeg (MvPolynomial.monomial rem (1 : F) *
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) ≤ d := by
          have hm_ne : MvPolynomial.monomial rem (1 : F) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff rem) h0
            simp [MvPolynomial.coeff_monomial] at this
          rw [← monoDeg_LM_eq_polyDeg, LM_mul hm_ne (boolAx_ne_zero i),
            LM_monomial _ one_ne_zero, LM_boolAx i, hrem_add]
          exact hdeg
        obtain ⟨hm_len, ⟨ex1, hex1⟩, hs_mul, hm_idx, hm_val⟩ :=
          emitMulMono_spec axioms d steps1 steps.length rem
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i) hs1 hidx1 hval1 hprod_deg
        let mulRes := emitMulMono steps1 steps.length rem
        let steps2 := mulRes.1 ++ [.lincomb 1 curIdx (-1) mulRes.2]
        let μ' := rem + Finsupp.single i 1
        have hcur_val2 : (pcLines axioms mulRes.1).getD curIdx 0 = MvPolynomial.monomial μ 1 := by
          have hex_all : mulRes.1 = steps ++ (.boolStep i :: ex1) := by
            dsimp only [mulRes]; rw [hex1]; simp [steps1, List.append_assoc]
          rw [hex_all, pcLines_append_getD_lt axioms steps _ hidx, hval]
        have heval2 : pcEvalStep axioms (pcLines axioms mulRes.1)
            (.lincomb 1 curIdx (-1) mulRes.2) = MvPolynomial.monomial μ' 1 := by
          dsimp only [pcEvalStep]
          rw [hcur_val2, hm_val, one_smul, neg_smul, one_smul, hprod_eq]
          ring
        have hμ'_deg : monoDeg μ' = monoDeg μ - 1 := by
          dsimp only [μ']; rw [monoDeg_add, monoDeg_single]; omega
        have hμ'_polyDeg : polyDeg (MvPolynomial.monomial μ' (1 : F)) ≤ d := by
          rw [← monoDeg_LM_eq_polyDeg, LM_monomial _ one_ne_zero]; omega
        have hs2 : StepsDegLe axioms d steps2 :=
          stepsDegLe_append_singleton hs_mul _ (by rw [heval2]; exact hμ'_polyDeg)
        have hidx2 : mulRes.1.length < steps2.length := by simp [steps2]
        have hval2 : (pcLines axioms steps2).getD mulRes.1.length 0 = MvPolynomial.monomial μ' 1 := by
          dsimp only [steps2]; rw [pcLines_append_singleton_getD, heval2]
        have hclamp_eq : clampMono μ' = clampMono μ := by
          rw [← hrem_add]
          exact (clampMono_add_two_single rem i).symm
        obtain ⟨hlen_rec, ⟨ex2, hex2⟩, hs_rec, hidx_rec, hval_rec⟩ :=
          ih (monoDeg μ') (by omega) steps2 mulRes.1.length μ' hs2 hidx2 hval2 (by omega) rfl
        have hlen_steps2 : steps2.length ≤ steps.length + (monoDeg μ + 2) := by
          dsimp only [steps2, mulRes]
          rw [List.length_append, List.length_singleton, hm_len]
          have h1 : steps1.length = steps.length + 1 := by simp [steps1]
          omega
        refine ⟨?_, ⟨.boolStep i :: (ex1 ++ [.lincomb 1 curIdx (-1) mulRes.2] ++ ex2), ?_⟩,
          hs_rec, hidx_rec, ?_⟩
        · have hmul_step : monoDeg μ' * (monoDeg μ' + 2) + (monoDeg μ + 2) ≤
              monoDeg μ * (monoDeg μ + 2) := by
            have h1 : monoDeg μ' + 2 ≤ monoDeg μ + 2 := by omega
            have h2 : monoDeg μ' * (monoDeg μ' + 2) ≤ monoDeg μ' * (monoDeg μ + 2) :=
              Nat.mul_le_mul_left _ h1
            have h3 : monoDeg μ' * (monoDeg μ + 2) + (monoDeg μ + 2) =
                (monoDeg μ' + 1) * (monoDeg μ + 2) := by ring
            have h4 : monoDeg μ' + 1 = monoDeg μ := by omega
            rw [h4] at h3
            omega
          calc (emitReduceMonoClamp steps2 mulRes.1.length μ').1.length
              ≤ steps2.length + monoDeg μ' * (monoDeg μ' + 2) := hlen_rec
            _ ≤ (steps.length + (monoDeg μ + 2)) + monoDeg μ' * (monoDeg μ' + 2) :=
                Nat.add_le_add_right hlen_steps2 _
            _ ≤ steps.length + monoDeg μ * (monoDeg μ + 2) := by omega
            _ = steps.length + k * (k + 2) := by rw [hμ_deg]
        · rw [hex2]
          dsimp only [steps2, mulRes]
          rw [hex1]
          simp [steps1, List.append_assoc]
        · rwa [hclamp_eq] at hval_rec

end PCRClauseAlgebra

section WidthToDegreeSimulation

/-- Compiler state translating a `DAGResProof cnf` step-by-step into a `PCRProof F cnf`:
`steps` holds the emitted `PCR` steps and `clauseIdx` records the `PCR` line index of
`pcrClausePoly F (dedupLits c)` for each previously derived resolution clause `c`. -/
structure DAGToPCRState (F : Type) (n : Nat) where
  steps : List (PCStep F (2 * n))
  clauseIdx : List Nat

/-- Find the first index `j` in `cnf` equal to `c`. -/
def findClauseIdx {n : Nat} (cnf : CNF n) (c : Clause n) : Nat :=
  (List.finRange cnf.length).find? (fun j => decide (cnf[j.val] = c)) |>.map Fin.val |>.getD 0

/-- If `c ∈ cnf`, then `findClauseIdx cnf c < cnf.length` and `cnf[findClauseIdx cnf c] = c`. -/
theorem findClauseIdx_spec {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    ∃ hlt : findClauseIdx cnf c < cnf.length, cnf[findClauseIdx cnf c]'hlt = c := by
  dsimp only [findClauseIdx]
  cases hfind : (List.finRange cnf.length).find? (fun j => decide (cnf[j.val] = c)) with
  | none =>
      exfalso
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnone := List.find?_eq_none.mp hfind ⟨j, hj⟩ (List.mem_finRange _)
      simp at hnone
  | some j =>
      simp only [Option.map_some, Option.getD_some]
      have hp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hp
      exact ⟨j.isLt, hp⟩

/-- Compile a single `DAGResStep` into `PCR` steps deriving `pcrClausePoly F (dedupLits s.clause)`. -/
noncomputable def compileDAGStepToPCR {F : Type} [Field F] {n : Nat}
    (cnf : CNF n) (prevClauses : List (Clause n)) (st : DAGToPCRState F n)
    (s : DAGResStep n) : DAGToPCRState F n :=
  match s with
  | .axiomClause c =>
      let j := findClauseIdx cnf c
      let idx0 := st.steps.length
      let steps1 := st.steps ++ [.axiomStep j]
      let redRes := emitReduceMonoClamp steps1 idx0 (pcrClauseMono c)
      ⟨redRes.1, st.clauseIdx ++ [redRes.2]⟩
  | .weaken idx c =>
      let c₀ := prevClauses.getD idx []
      let d₀ := dedupLits c₀
      let dC := dedupLits c
      let diff := dC.filter fun l => !memBool l d₀
      let idx₀ := st.clauseIdx.getD idx 0
      let mulRes := emitMulVars st.steps idx₀ (diff.map pcrLitVar)
      ⟨mulRes.1, st.clauseIdx ++ [mulRes.2]⟩
  | .resolve v iL iR c =>
      let cL := prevClauses.getD iL []
      let cR := prevClauses.getD iR []
      let dL := dedupLits cL
      let dR := dedupLits cR
      let dC := dedupLits c
      let idxL := st.clauseIdx.getD iL 0
      let idxR := st.clauseIdx.getD iR 0
      if memBool ⟨v, true⟩ dC then
        let diff := dC.filter fun l => !memBool l dL
        let mulRes := emitMulVars st.steps idxL (diff.map pcrLitVar)
        ⟨mulRes.1, st.clauseIdx ++ [mulRes.2]⟩
      else if memBool ⟨v, false⟩ dC then
        let diff := dC.filter fun l => !memBool l dR
        let mulRes := emitMulVars st.steps idxR (diff.map pcrLitVar)
        ⟨mulRes.1, st.clauseIdx ++ [mulRes.2]⟩
      else
        let targetL := (⟨v, true⟩ : Lit n) :: dC
        let targetR := (⟨v, false⟩ : Lit n) :: dC
        let diffL := targetL.filter fun l => !memBool l dL
        let diffR := targetR.filter fun l => !memBool l dR
        let resL := emitMulVars st.steps idxL (diffL.map pcrLitVar)
        let resR := emitMulVars resL.1 idxR (diffR.map pcrLitVar)
        let idxTwin := resR.1.length
        let stepsTwin := resR.1 ++ [.axiomStep (cnf.length + v.val)]
        let resTwin := emitMulVars stepsTwin idxTwin (dC.map pcrLitVar)
        let idxSum := resTwin.1.length
        let stepsSum := resTwin.1 ++ [.lincomb 1 resL.2 1 resR.2]
        let idxOut := stepsSum.length
        let stepsOut := stepsSum ++ [.lincomb 1 idxSum (-1) resTwin.2]
        ⟨stepsOut, st.clauseIdx ++ [idxOut]⟩

private theorem memBool_iff_mem {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- Specification of `compileDAGStepToPCR`: preserves `StepsDegLe (pcrAxioms F cnf) D`, appends
the new clause's `PCR` line deriving `pcrClausePoly F (dedupLits s.clause)`, and keeps every
intermediate line of degree at most `D` whenever `clauseWidth s.clause + 1 ≤ D` (and for axiom
steps, `s.clause.length ≤ D`). -/
theorem compileDAGStepToPCR_spec {F : Type} [Field F] {n D : Nat}
    (cnf : CNF n) (prevClauses : List (Clause n)) (st : DAGToPCRState F n)
    (s : DAGResStep n)
    (hval : s.isValid cnf prevClauses = true)
    (hs : StepsDegLe (pcrAxioms F cnf) D st.steps)
    (hlen : st.clauseIdx.length = prevClauses.length)
    (hprev : ∀ i < prevClauses.length,
      st.clauseIdx.getD i 0 < st.steps.length ∧
      (pcLines (pcrAxioms F cnf) st.steps).getD (st.clauseIdx.getD i 0) 0 =
        pcrClausePoly F (dedupLits (prevClauses.getD i [])))
    (hD_step : clauseWidth s.clause + 1 ≤ D)
    (hD_ax : ∀ c, s = .axiomClause c → c.length ≤ D) :
    let st' := compileDAGStepToPCR cnf prevClauses st s
    StepsDegLe (pcrAxioms F cnf) D st'.steps ∧
    st'.clauseIdx.length = (prevClauses ++ [s.clause]).length ∧
    (∀ i < (prevClauses ++ [s.clause]).length,
      st'.clauseIdx.getD i 0 < st'.steps.length ∧
      (pcLines (pcrAxioms F cnf) st'.steps).getD (st'.clauseIdx.getD i 0) 0 =
        pcrClausePoly F (dedupLits ((prevClauses ++ [s.clause]).getD i []))) ∧
    st'.steps.length ≤ st.steps.length +
      max (s.clause.length * (s.clause.length + 2) + 1) (3 * clauseWidth s.clause + 6) := by
  let ax := pcrAxioms F cnf
  have hcarry : ∀ (stepsOut : List (PCStep F (2 * n))) (outIdx : Nat)
      (extra : List (PCStep F (2 * n))),
      stepsOut = st.steps ++ extra →
      outIdx < stepsOut.length →
      (pcLines ax stepsOut).getD outIdx 0 = pcrClausePoly F (dedupLits s.clause) →
      (st.clauseIdx ++ [outIdx]).length = (prevClauses ++ [s.clause]).length ∧
      ∀ i < (prevClauses ++ [s.clause]).length,
        (st.clauseIdx ++ [outIdx]).getD i 0 < stepsOut.length ∧
        (pcLines ax stepsOut).getD ((st.clauseIdx ++ [outIdx]).getD i 0) 0 =
          pcrClausePoly F (dedupLits ((prevClauses ++ [s.clause]).getD i [])) := by
    intro stepsOut outIdx extra hex hout_lt hout_val
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < prevClauses.length
    · have hi_c : i < st.clauseIdx.length := by omega
      have hget_idx : (st.clauseIdx ++ [outIdx]).getD i 0 = st.clauseIdx.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_c, ← List.getD_eq_getElem?_getD]
      have hget_cl : (prevClauses ++ [s.clause]).getD i [] = prevClauses.getD i [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt, ← List.getD_eq_getElem?_getD]
      obtain ⟨hprev_lt, hprev_val⟩ := hprev i hilt
      rw [hget_idx, hget_cl]
      refine ⟨by rw [hex, List.length_append]; omega, ?_⟩
      rw [hex, pcLines_append_getD_lt ax st.steps extra hprev_lt, hprev_val]
    · have hieq : i = prevClauses.length := by omega
      subst hieq
      have hget_idx : (st.clauseIdx ++ [outIdx]).getD prevClauses.length 0 = outIdx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      have hget_cl : (prevClauses ++ [s.clause]).getD prevClauses.length [] = s.clause := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      rw [hget_idx, hget_cl]
      exact ⟨hout_lt, hout_val⟩
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.isValid] at hval
      dsimp only [DAGResStep.clause] at hD_step ⊢
      have hcD : c.length ≤ D := hD_ax c rfl
      obtain ⟨hj_lt, hj_eq⟩ := findClauseIdx_spec (of_decide_eq_true hval)
      let j := findClauseIdx cnf c
      have hax_j : ax.getD j 0 = pcrClausePoly F c := by
        dsimp only [ax, pcrAxioms]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j, hj_lt]),
          List.getElem?_map, List.getElem?_eq_getElem hj_lt]
        simp [hj_eq]
      let steps1 := st.steps ++ [.axiomStep j]
      have hs1 : StepsDegLe ax D steps1 :=
        stepsDegLe_append_singleton hs (.axiomStep j)
          (by dsimp only [pcEvalStep]; rw [hax_j, polyDeg_pcrClausePoly]; exact hcD)
      have hidx0 : st.steps.length < steps1.length := by simp [steps1]
      have hval0 : (pcLines ax steps1).getD st.steps.length 0 =
          MvPolynomial.monomial (pcrClauseMono c) 1 := by
        dsimp only [steps1]
        rw [pcLines_append_singleton_getD, pcEvalStep, hax_j, pcrClausePoly_eq_monomial]
      have hdeg0 : monoDeg (pcrClauseMono c) ≤ D := by rw [monoDeg_pcrClauseMono]; exact hcD
      obtain ⟨hred_len, ⟨ex_red, hex_red⟩, hs_red, hidx_red, hval_red⟩ :=
        emitReduceMonoClamp_spec ax steps1 st.steps.length (pcrClauseMono c) hs1 hidx0 hval0 hdeg0
      have hval_out : (pcLines ax (emitReduceMonoClamp steps1 st.steps.length (pcrClauseMono c)).1).getD
          (emitReduceMonoClamp steps1 st.steps.length (pcrClauseMono c)).2 0 =
          pcrClausePoly F (dedupLits c) := by
        rw [hval_red, clampMono_pcrClauseMono, pcrClausePoly_eq_monomial]
      have hex_full : (emitReduceMonoClamp steps1 st.steps.length (pcrClauseMono c)).1 =
          st.steps ++ (.axiomStep j :: ex_red) := by
        rw [hex_red]; simp [steps1, List.append_assoc]
      obtain ⟨hc_len, hc_inv⟩ := hcarry _ _ _ hex_full hidx_red hval_out
      refine ⟨hs_red, hc_len, hc_inv, ?_⟩
      dsimp only [compileDAGStepToPCR]
      have hs1_len : steps1.length = st.steps.length + 1 := by simp [steps1]
      rw [monoDeg_pcrClauseMono] at hred_len
      dsimp only [steps1, j] at hred_len hs1_len
      have hmax : c.length * (c.length + 2) + 1 ≤
          max (c.length * (c.length + 2) + 1) (3 * clauseWidth c + 6) := le_max_left _ _
      omega
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hget : prevClauses[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          rw [hget] at hval
          have hidx_lt : idx < prevClauses.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
            cases hget
          have hc₀_eq : prevClauses.getD idx [] = c₀ := by
            rw [List.getD_eq_getElem?_getD, hget]; rfl
          have hsub : ∀ l ∈ dedupLits c₀, l ∈ dedupLits c := by
            intro l hl
            have hl0 : l ∈ c₀ := mem_dedupLits.mp hl
            have hall := List.all_eq_true.mp hval l hl0
            exact mem_dedupLits.mpr (of_decide_eq_true hall)
          obtain ⟨hprev_lt, hprev_val⟩ := hprev idx hidx_lt
          rw [hc₀_eq] at hprev_val
          let diff := (dedupLits c).filter fun l => !memBool l (dedupLits c₀)
          have hmul_eq := pcrClausePoly_subset_mul (F := F) (nodup_dedupLits c₀) (nodup_dedupLits c)
            hsub
          have hprod_deg : polyDeg (((diff.map pcrLitVar).map
              (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
              pcrClausePoly F (dedupLits c₀)) ≤ D := by
            rw [hmul_eq, polyDeg_pcrClausePoly]
            dsimp only [DAGResStep.clause, clauseWidth] at hD_step ⊢
            omega
          obtain ⟨hm_len, ⟨ex_m, hex_m⟩, hs_m, hm_idx, hm_val⟩ :=
            emitMulVars_spec ax D st.steps (st.clauseIdx.getD idx 0) (diff.map pcrLitVar)
              (pcrClausePoly F (dedupLits c₀)) hs hprev_lt hprev_val hprod_deg
          rw [hmul_eq] at hm_val
          obtain ⟨hc_len, hc_inv⟩ := hcarry _ _ ex_m hex_m hm_idx hm_val
          dsimp only [compileDAGStepToPCR]
          rw [hc₀_eq]
          refine ⟨hs_m, hc_len, hc_inv, ?_⟩
          have hdiff_le : (diff.map pcrLitVar).length ≤ clauseWidth c := by
            rw [List.length_map]
            exact List.length_filter_le _ _
          have hmax : 3 * clauseWidth c + 6 ≤
              max (c.length * (c.length + 2) + 1) (3 * clauseWidth c + 6) := le_max_right _ _
          dsimp only [DAGResStep.clause]
          rw [hm_len]
          omega
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hgetL : prevClauses[iL]? with
      | none => rw [hgetL] at hval; cases hval
      | some cL =>
          cases hgetR : prevClauses[iR]? with
          | none => rw [hgetL, hgetR] at hval; cases hval
          | some cR =>
              rw [hgetL, hgetR] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hval
              obtain ⟨⟨⟨hvL, hvR⟩, hallL⟩, hallR⟩ := hval
              have hiL_lt : iL < prevClauses.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetL; cases hgetL
              have hiR_lt : iR < prevClauses.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetR; cases hgetR
              have hcL_eq : prevClauses.getD iL [] = cL := by
                rw [List.getD_eq_getElem?_getD, hgetL]; rfl
              have hcR_eq : prevClauses.getD iR [] = cR := by
                rw [List.getD_eq_getElem?_getD, hgetR]; rfl
              obtain ⟨hL_lt, hL_val⟩ := hprev iL hiL_lt
              obtain ⟨hR_lt, hR_val⟩ := hprev iR hiR_lt
              rw [hcL_eq] at hL_val
              rw [hcR_eq] at hR_val
              dsimp only [compileDAGStepToPCR]
              rw [hcL_eq, hcR_eq]
              dsimp only [DAGResStep.clause] at hD_step ⊢
              by_cases hposC : memBool ⟨v, true⟩ (dedupLits c) = true
              · simp only [hposC, ↓reduceIte]
                have hv_in_c : (⟨v, true⟩ : Lit n) ∈ dedupLits c := (memBool_iff_mem _ _).mp hposC
                have hsubL : ∀ l ∈ dedupLits cL, l ∈ dedupLits c := by
                  intro l hl
                  rcases hallL l (mem_dedupLits.mp hl) with rfl | hlc
                  · exact hv_in_c
                  · exact mem_dedupLits.mpr hlc
                let diff := (dedupLits c).filter fun l => !memBool l (dedupLits cL)
                have hmul_eq := pcrClausePoly_subset_mul (F := F) (nodup_dedupLits cL)
                  (nodup_dedupLits c) hsubL
                have hprod_deg : polyDeg (((diff.map pcrLitVar).map
                    (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
                    pcrClausePoly F (dedupLits cL)) ≤ D := by
                  rw [hmul_eq, polyDeg_pcrClausePoly]; dsimp only [clauseWidth] at hD_step; omega
                obtain ⟨hm_len, ⟨ex_m, hex_m⟩, hs_m, hm_idx, hm_val⟩ :=
                  emitMulVars_spec ax D st.steps (st.clauseIdx.getD iL 0) (diff.map pcrLitVar)
                    (pcrClausePoly F (dedupLits cL)) hs hL_lt hL_val hprod_deg
                rw [hmul_eq] at hm_val
                obtain ⟨hc_len, hc_inv⟩ := hcarry _ _ ex_m hex_m hm_idx hm_val
                refine ⟨hs_m, hc_len, hc_inv, ?_⟩
                have hdiff_le : (diff.map pcrLitVar).length ≤ clauseWidth c := by
                  rw [List.length_map]; exact List.length_filter_le _ _
                have hmax : 3 * clauseWidth c + 6 ≤
                    max (c.length * (c.length + 2) + 1) (3 * clauseWidth c + 6) := le_max_right _ _
                rw [hm_len]
                omega
              · simp only [hposC, Bool.false_eq_true, ↓reduceIte]
                by_cases hnegC : memBool ⟨v, false⟩ (dedupLits c) = true
                · simp only [hnegC, ↓reduceIte]
                  have hv_in_c : (⟨v, false⟩ : Lit n) ∈ dedupLits c := (memBool_iff_mem _ _).mp hnegC
                  have hsubR : ∀ l ∈ dedupLits cR, l ∈ dedupLits c := by
                    intro l hl
                    rcases hallR l (mem_dedupLits.mp hl) with rfl | hlc
                    · exact hv_in_c
                    · exact mem_dedupLits.mpr hlc
                  let diff := (dedupLits c).filter fun l => !memBool l (dedupLits cR)
                  have hmul_eq := pcrClausePoly_subset_mul (F := F) (nodup_dedupLits cR)
                    (nodup_dedupLits c) hsubR
                  have hprod_deg : polyDeg (((diff.map pcrLitVar).map
                      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
                      pcrClausePoly F (dedupLits cR)) ≤ D := by
                    rw [hmul_eq, polyDeg_pcrClausePoly]; dsimp only [clauseWidth] at hD_step; omega
                  obtain ⟨hm_len, ⟨ex_m, hex_m⟩, hs_m, hm_idx, hm_val⟩ :=
                    emitMulVars_spec ax D st.steps (st.clauseIdx.getD iR 0) (diff.map pcrLitVar)
                      (pcrClausePoly F (dedupLits cR)) hs hR_lt hR_val hprod_deg
                  rw [hmul_eq] at hm_val
                  obtain ⟨hc_len, hc_inv⟩ := hcarry _ _ ex_m hex_m hm_idx hm_val
                  refine ⟨hs_m, hc_len, hc_inv, ?_⟩
                  have hdiff_le : (diff.map pcrLitVar).length ≤ clauseWidth c := by
                    rw [List.length_map]; exact List.length_filter_le _ _
                  have hmax : 3 * clauseWidth c + 6 ≤
                      max (c.length * (c.length + 2) + 1) (3 * clauseWidth c + 6) := le_max_right _ _
                  rw [hm_len]
                  omega
                · simp only [hnegC, Bool.false_eq_true, ↓reduceIte]
                  have hpos_nin : (⟨v, true⟩ : Lit n) ∉ dedupLits c := fun hm =>
                    hposC ((memBool_iff_mem _ _).mpr hm)
                  have hneg_nin : (⟨v, false⟩ : Lit n) ∉ dedupLits c := fun hm =>
                    hnegC ((memBool_iff_mem _ _).mpr hm)
                  let dC := dedupLits c
                  let targetL : Clause n := ⟨v, true⟩ :: dC
                  let targetR : Clause n := ⟨v, false⟩ :: dC
                  have hnd_tL : targetL.Nodup := List.nodup_cons.mpr ⟨hpos_nin, nodup_dedupLits c⟩
                  have hnd_tR : targetR.Nodup := List.nodup_cons.mpr ⟨hneg_nin, nodup_dedupLits c⟩
                  have hsubL : ∀ l ∈ dedupLits cL, l ∈ targetL := by
                    intro l hl
                    rcases hallL l (mem_dedupLits.mp hl) with rfl | hlc
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr hlc)
                  have hsubR : ∀ l ∈ dedupLits cR, l ∈ targetR := by
                    intro l hl
                    rcases hallR l (mem_dedupLits.mp hl) with rfl | hlc
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr hlc)
                  let diffL := targetL.filter fun l => !memBool l (dedupLits cL)
                  let diffR := targetR.filter fun l => !memBool l (dedupLits cR)
                  have hmulL := pcrClausePoly_subset_mul (F := F) (nodup_dedupLits cL) hnd_tL hsubL
                  have hmulR := pcrClausePoly_subset_mul (F := F) (nodup_dedupLits cR) hnd_tR hsubR
                  have hdegL : polyDeg (((diffL.map pcrLitVar).map
                      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
                      pcrClausePoly F (dedupLits cL)) ≤ D := by
                    rw [hmulL, polyDeg_pcrClausePoly]
                    simpa [targetL, dC, clauseWidth] using hD_step
                  obtain ⟨hL_len, ⟨exL, hexL⟩, hsL, hrL_idx, hrL_val⟩ :=
                    emitMulVars_spec ax D st.steps (st.clauseIdx.getD iL 0) (diffL.map pcrLitVar)
                      (pcrClausePoly F (dedupLits cL)) hs hL_lt hL_val hdegL
                  rw [hmulL] at hrL_val
                  let resL := emitMulVars st.steps (st.clauseIdx.getD iL 0) (diffL.map pcrLitVar)
                  have hR_lt1 : st.clauseIdx.getD iR 0 < resL.1.length := by
                    dsimp only [resL]; rw [hexL, List.length_append]; omega
                  have hR_val1 : (pcLines ax resL.1).getD (st.clauseIdx.getD iR 0) 0 =
                      pcrClausePoly F (dedupLits cR) := by
                    dsimp only [resL]; rw [hexL, pcLines_append_getD_lt ax st.steps exL hR_lt, hR_val]
                  have hdegR : polyDeg (((diffR.map pcrLitVar).map
                      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
                      pcrClausePoly F (dedupLits cR)) ≤ D := by
                    rw [hmulR, polyDeg_pcrClausePoly]
                    simpa [targetR, dC, clauseWidth] using hD_step
                  obtain ⟨hR_len, ⟨exR, hexR⟩, hsR, hrR_idx, hrR_val⟩ :=
                    emitMulVars_spec ax D resL.1 (st.clauseIdx.getD iR 0) (diffR.map pcrLitVar)
                      (pcrClausePoly F (dedupLits cR)) hsL hR_lt1 hR_val1 hdegR
                  rw [hmulR] at hrR_val
                  let resR := emitMulVars resL.1 (st.clauseIdx.getD iR 0) (diffR.map pcrLitVar)
                  have htwin_ax : ax.getD (cnf.length + v.val) 0 = twinBoolAx F v := by
                    dsimp only [ax, pcrAxioms]
                    have hlen_c : (cnf.map (pcrClausePoly F)).length = cnf.length := List.length_map _
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                      hlen_c, Nat.add_sub_cancel_left, List.getElem?_map,
                      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact v.isLt),
                      List.getElem_finRange]
                    rfl
                  have htwin_deg : polyDeg (twinBoolAx F v) ≤ 1 := by
                    dsimp only [twinBoolAx]
                    rw [sub_eq_add_neg]
                    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
                    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
                      · exact polyDeg_X_le (pcrVar v true)
                      · exact polyDeg_X_le (pcrVar v false)
                    · change polyDeg (-1 : MvPolynomial (Fin (2 * n)) F) ≤ 1
                      rw [polyDeg_neg]; simp [polyDeg]
                  let stepsTwin := resR.1 ++ [.axiomStep (cnf.length + v.val)]
                  have hsTwin : StepsDegLe ax D stepsTwin :=
                    stepsDegLe_append_singleton hsR (.axiomStep (cnf.length + v.val))
                      (by dsimp only [pcEvalStep]; rw [htwin_ax]; omega)
                  have hidxTwin : resR.1.length < stepsTwin.length := by simp [stepsTwin]
                  have hvalTwin : (pcLines ax stepsTwin).getD resR.1.length 0 = twinBoolAx F v := by
                    dsimp only [stepsTwin]; rw [pcLines_append_singleton_getD, pcEvalStep, htwin_ax]
                  have hprod_dC : ((dC.map pcrLitVar).map
                      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
                      pcrClausePoly F dC := by
                    simp [pcrClausePoly, pcrLitVar, List.map_map, Function.comp_def]
                  have htwin_mul_deg : polyDeg (((dC.map pcrLitVar).map
                      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod *
                      twinBoolAx F v) ≤ D := by
                    rw [hprod_dC]
                    have hm := MvPolynomial.totalDegree_mul (pcrClausePoly F dC) (twinBoolAx F v)
                    have hd1 : polyDeg (pcrClausePoly F dC) = clauseWidth c := polyDeg_pcrClausePoly dC
                    dsimp only [polyDeg] at hd1 htwin_deg ⊢
                    omega
                  obtain ⟨hT_len, ⟨exT, hexT⟩, hsT, hrT_idx, hrT_val⟩ :=
                    emitMulVars_spec ax D stepsTwin resR.1.length (dC.map pcrLitVar)
                      (twinBoolAx F v) hsTwin hidxTwin hvalTwin htwin_mul_deg
                  rw [hprod_dC] at hrT_val
                  let resTwin := emitMulVars stepsTwin resR.1.length (dC.map pcrLitVar)
                  have hL_valT : (pcLines ax resTwin.1).getD resL.2 0 =
                      MvPolynomial.X (pcrVar v false) * pcrClausePoly F dC := by
                    have hex : resTwin.1 = resL.1 ++ (exR ++ [.axiomStep (cnf.length + v.val)] ++ exT) := by
                      dsimp only [resTwin]; rw [hexT]; dsimp only [stepsTwin]; rw [hexR]
                      simp [List.append_assoc]
                    rw [hex, pcLines_append_getD_lt ax resL.1 _ hrL_idx, hrL_val]
                    simp [targetL, pcrClausePoly]
                  have hR_valT : (pcLines ax resTwin.1).getD resR.2 0 =
                      MvPolynomial.X (pcrVar v true) * pcrClausePoly F dC := by
                    have hex : resTwin.1 = resR.1 ++ (.axiomStep (cnf.length + v.val) :: exT) := by
                      dsimp only [resTwin]; rw [hexT]; simp [stepsTwin, List.append_assoc]
                    rw [hex, pcLines_append_getD_lt ax resR.1 _ hrR_idx, hrR_val]
                    simp [targetR, pcrClausePoly]
                  let stepsSum := resTwin.1 ++ [.lincomb 1 resL.2 1 resR.2]
                  have hevalSum : pcEvalStep ax (pcLines ax resTwin.1) (.lincomb 1 resL.2 1 resR.2) =
                      (MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false)) *
                        pcrClausePoly F dC := by
                    dsimp only [pcEvalStep]
                    rw [hL_valT, hR_valT, one_smul, one_smul]
                    ring
                  have hdegSum : polyDeg ((MvPolynomial.X (pcrVar v true) +
                      MvPolynomial.X (pcrVar v false)) * pcrClausePoly F dC) ≤ D := by
                    have hadd : (MvPolynomial.X (pcrVar v true) +
                        MvPolynomial.X (pcrVar v false)) * pcrClausePoly F dC =
                        pcrClausePoly F targetR + pcrClausePoly F targetL := by
                      simp [targetL, targetR, pcrClausePoly]; ring
                    rw [hadd]
                    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
                    · change polyDeg (pcrClausePoly F targetR) ≤ D
                      rw [polyDeg_pcrClausePoly]; simpa [targetR, dC, clauseWidth] using hD_step
                    · change polyDeg (pcrClausePoly F targetL) ≤ D
                      rw [polyDeg_pcrClausePoly]; simpa [targetL, dC, clauseWidth] using hD_step
                  have hsSum : StepsDegLe ax D stepsSum :=
                    stepsDegLe_append_singleton hsT _ (by rw [hevalSum]; exact hdegSum)
                  have hsum_val : (pcLines ax stepsSum).getD resTwin.1.length 0 =
                      (MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false)) *
                        pcrClausePoly F dC := by
                    dsimp only [stepsSum]; rw [pcLines_append_singleton_getD, hevalSum]
                  have hT_valSum : (pcLines ax stepsSum).getD resTwin.2 0 =
                      pcrClausePoly F dC * twinBoolAx F v := by
                    dsimp only [stepsSum]
                    rw [pcLines_append_getD_lt ax resTwin.1 _ hrT_idx, hrT_val]
                  let stepsOut := stepsSum ++ [.lincomb 1 resTwin.1.length (-1) resTwin.2]
                  have hevalOut : pcEvalStep ax (pcLines ax stepsSum)
                      (.lincomb 1 resTwin.1.length (-1) resTwin.2) = pcrClausePoly F dC := by
                    dsimp only [pcEvalStep]
                    rw [hsum_val, hT_valSum, one_smul, neg_smul, one_smul, twinBoolAx]
                    ring
                  have hsOut : StepsDegLe ax D stepsOut :=
                    stepsDegLe_append_singleton hsSum _
                      (by rw [hevalOut, polyDeg_pcrClausePoly]; dsimp only [dC, clauseWidth] at hD_step ⊢; omega)
                  have hout_lt : stepsSum.length < stepsOut.length := by simp [stepsOut]
                  have hout_val : (pcLines ax stepsOut).getD stepsSum.length 0 = pcrClausePoly F dC := by
                    dsimp only [stepsOut]; rw [pcLines_append_singleton_getD, hevalOut]
                  have hex_full : stepsOut = st.steps ++
                      (exL ++ exR ++ [.axiomStep (cnf.length + v.val)] ++ exT ++
                        [.lincomb 1 resL.2 1 resR.2, .lincomb 1 resTwin.1.length (-1) resTwin.2]) := by
                    dsimp only [stepsOut, stepsSum]
                    have hT1 : resTwin.1 = stepsTwin ++ exT := hexT
                    have hR1 : resR.1 = resL.1 ++ exR := hexR
                    have hL1 : resL.1 = st.steps ++ exL := hexL
                    nth_rw 1 [hT1]
                    dsimp only [stepsTwin]
                    nth_rw 1 [hR1]
                    nth_rw 1 [hL1]
                    simp [List.append_assoc]
                  obtain ⟨hc_len, hc_inv⟩ := hcarry stepsOut stepsSum.length _ hex_full hout_lt hout_val
                  refine ⟨hsOut, hc_len, hc_inv, ?_⟩
                  have hdL_le : (diffL.map pcrLitVar).length ≤ clauseWidth c + 1 := by
                    rw [List.length_map]
                    exact le_trans (List.length_filter_le _ _) (by simp [targetL, dC, clauseWidth])
                  have hdR_le : (diffR.map pcrLitVar).length ≤ clauseWidth c + 1 := by
                    rw [List.length_map]
                    exact le_trans (List.length_filter_le _ _) (by simp [targetR, dC, clauseWidth])
                  have hdC_le : (dC.map pcrLitVar).length = clauseWidth c := by
                    rw [List.length_map]; rfl
                  have hlen_out : stepsOut.length =
                      st.steps.length + (diffL.map pcrLitVar).length + (diffR.map pcrLitVar).length +
                        1 + (dC.map pcrLitVar).length + 2 := by
                    dsimp only [stepsOut, stepsSum, resTwin, stepsTwin, resR, resL]
                    rw [List.length_append, List.length_singleton, List.length_append,
                      List.length_singleton, hT_len, List.length_append, List.length_singleton,
                      hR_len, hL_len]
                  have hmax : 3 * clauseWidth c + 6 ≤
                      max (c.length * (c.length + 2) + 1) (3 * clauseWidth c + 6) := le_max_right _ _
                  change stepsOut.length ≤ _
                  rw [hlen_out]
                  omega

/-- Compile an entire sequence of `DAGResStep`s into `PCR` steps. -/
noncomputable def compileDAGStepsToPCR {F : Type} [Field F] {n : Nat}
    (cnf : CNF n) : List (Clause n) → DAGToPCRState F n → List (DAGResStep n) → DAGToPCRState F n
  | _, st, [] => st
  | prev, st, s :: ss =>
      compileDAGStepsToPCR cnf (prev ++ [s.clause]) (compileDAGStepToPCR cnf prev st s) ss

/-- **Exact CEI Width-to-Degree Simulation (`dagRes_width_to_pcr_and_pc_degree`):**
Over every `[Field F]`, any `DAGResProof cnf` of width `w` compiles into:
1. a `PCRProof F cnf` of degree `≤ max (w + 1) (cnfMaxLen cnf)` (and exact `≤ w + 1` whenever
   every clause of `cnf` is `Nodup`), with step length linear in `π.size`, and
2. a `PCProof F (cnf.map (clausePoly F))` of at most the same degree (via `pcr_to_pc`). -/
theorem dagRes_width_to_pcr_and_pc_degree (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) :
    let D := max (π.width + 1) (cnfMaxLen cnf)
    (∃ π_pcr : PCRProof F cnf,
      π_pcr.deg ≤ D ∧
      π_pcr.steps.length ≤
        π.size * max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6) + 1) ∧
    (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ D) ∧
    ((∀ c ∈ cnf, c.Nodup) →
      (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ π.width + 1) ∧
      (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ π.width + 1)) := by
  let ax := pcrAxioms F cnf
  have hcompile : ∀ (D : Nat) (ss : List (DAGResStep n)) (prev : List (Clause n))
      (st : DAGToPCRState F n),
      dagStepsValid cnf prev ss = true →
      StepsDegLe ax D st.steps →
      st.clauseIdx.length = prev.length →
      (∀ i < prev.length,
        st.clauseIdx.getD i 0 < st.steps.length ∧
        (pcLines ax st.steps).getD (st.clauseIdx.getD i 0) 0 =
          pcrClausePoly F (dedupLits (prev.getD i []))) →
      (∀ s ∈ ss, clauseWidth s.clause + 1 ≤ D ∧ (∀ c, s = .axiomClause c → c.length ≤ D)) →
      let stF := compileDAGStepsToPCR cnf prev st ss
      StepsDegLe ax D stF.steps ∧
      stF.clauseIdx.length = (prev ++ ss.map DAGResStep.clause).length ∧
      (∀ i < (prev ++ ss.map DAGResStep.clause).length,
        stF.clauseIdx.getD i 0 < stF.steps.length ∧
        (pcLines ax stF.steps).getD (stF.clauseIdx.getD i 0) 0 =
          pcrClausePoly F (dedupLits ((prev ++ ss.map DAGResStep.clause).getD i []))) := by
    intro D ss
    induction ss with
    | nil =>
        intro prev st _ hs hlen hprev _
        dsimp only [compileDAGStepsToPCR]
        refine ⟨hs, by simpa using hlen, by simpa using hprev⟩
    | cons s rest ih =>
        intro prev st hval hs hlen hprev hD
        dsimp only [dagStepsValid] at hval
        rw [Bool.and_eq_true] at hval
        obtain ⟨hs_val, hrest_val⟩ := hval
        obtain ⟨hs_D, hs_ax⟩ := hD s List.mem_cons_self
        obtain ⟨hs1, hlen1, hprev1, _⟩ :=
          compileDAGStepToPCR_spec cnf prev st s hs_val hs hlen hprev hs_D hs_ax
        obtain ⟨hsF, hlenF, hprevF⟩ :=
          ih (prev ++ [s.clause]) (compileDAGStepToPCR cnf prev st s) hrest_val hs1 hlen1 hprev1
            (fun x hx => hD x (List.mem_cons_of_mem s hx))
        have hcat : prev ++ [s.clause] ++ rest.map DAGResStep.clause =
            prev ++ (s :: rest).map DAGResStep.clause := by
          simp [List.append_assoc]
        rw [hcat] at hlenF hprevF
        exact ⟨hsF, hlenF, hprevF⟩
  -- Helper: from any valid `D` covering every step in `π.steps`, extract a `PCRProof` of deg `≤ D`.
  have hextract : ∀ (D : Nat),
      (∀ s ∈ π.steps, clauseWidth s.clause + 1 ≤ D ∧ (∀ c, s = .axiomClause c → c.length ≤ D)) →
      ∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ D := by
    intro D hD
    obtain ⟨hsF, _, hprevF⟩ :=
      hcompile D π.steps [] ⟨[], []⟩ π.valid (stepsDegLe_nil ax D) rfl
        (fun _ h => by cases h) hD
    let stF := compileDAGStepsToPCR (F := F) cnf [] ⟨[], []⟩ π.steps
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let lastPos := π.steps.length - 1
    have hlast_lt : lastPos < ([] ++ π.steps.map DAGResStep.clause).length := by
      simp [lastPos]; omega
    obtain ⟨_, hval_last⟩ := hprevF lastPos hlast_lt
    have hlast_clause : ([] ++ π.steps.map DAGResStep.clause).getD lastPos [] = [] := by
      rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by dsimp only [lastPos]; omega)]
      have hgl : π.steps[lastPos]'(by dsimp only [lastPos]; omega) = π.steps.getLast π.nonempty :=
        (List.getLast_eq_getElem π.nonempty).symm
      rw [hgl]
      simp [π.last_nil]
    rw [hlast_clause] at hval_last
    have hval1 : (pcLines ax stF.steps).getD (stF.clauseIdx.getD lastPos 0) 0 = 1 := by
      simpa [dedupLits, pcrClausePoly] using hval_last
    let finalSteps := stF.steps ++ [.lincomb 1 (stF.clauseIdx.getD lastPos 0) 0 0]
    have hlast_eval : pcEvalStep ax (pcLines ax stF.steps)
        (.lincomb 1 (stF.clauseIdx.getD lastPos 0) 0 0) = 1 := by
      dsimp only [pcEvalStep]; rw [hval1]; simp
    let π_pcr : PCRProof F cnf :=
      { steps := finalSteps
        last_one := by
          dsimp only [finalSteps]
          rw [pcLines_append_singleton_getLast?, hlast_eval] }
    have hdeg_pcr : π_pcr.deg ≤ D := by
      dsimp only [PCProof.deg, π_pcr, finalSteps]
      rw [pcLines_deg_le_iff]
      apply stepsDegLe_append_singleton hsF
      rw [hlast_eval]; simp [polyDeg]
    exact ⟨π_pcr, hdeg_pcr⟩
  -- Instantiate for `D = max (π.width + 1) (cnfMaxLen cnf)` and also for the `Nodup` case `π.width + 1`.
  have hstep_valid : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true → ∀ s ∈ ss, ∀ c, s = .axiomClause c → c ∈ cnf := by
    intro ss
    induction ss with
    | nil => intro _ _ _ h; cases h
    | cons a rest ih =>
        intro prev hv s hs c heq
        dsimp only [dagStepsValid] at hv
        rw [Bool.and_eq_true] at hv
        rcases List.mem_cons.mp hs with rfl | htl
        · subst heq
          simpa [DAGResStep.isValid] using hv.1
        · exact ih (prev ++ [a.clause]) hv.2 s htl c heq
  have hD_gen : ∀ s ∈ π.steps,
      clauseWidth s.clause + 1 ≤ max (π.width + 1) (cnfMaxLen cnf) ∧
      (∀ c, s = .axiomClause c → c.length ≤ max (π.width + 1) (cnfMaxLen cnf)) := by
    intro s hs
    have hcw : clauseWidth s.clause ≤ π.width := clauseWidth_le_dagStepsWidth hs
    refine ⟨le_trans (Nat.add_le_add_right hcw 1) (le_max_left _ _), fun c heq => ?_⟩
    have hmem := hstep_valid π.steps [] π.valid s hs c heq
    exact le_trans (length_le_cnfMaxLen hmem) (le_max_right _ _)
  obtain ⟨π_pcr, hdeg_pcr⟩ := hextract (max (π.width + 1) (cnfMaxLen cnf)) hD_gen
  -- Note: for non-axiom steps `s.clause.length` could exceed `cnfMaxLen cnf`, so we instead derive
  -- the clean length bound for `π` directly from `compileDAGStepToPCR` on `axiomClause` vs `weaken`/`resolve`.
  have hstep_deg_pcr : ∃ π_pcr' : PCRProof F cnf,
      π_pcr'.deg ≤ max (π.width + 1) (cnfMaxLen cnf) ∧
      π_pcr'.steps.length ≤
        π.size * max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6) + 1 := by
    -- Re-verify step-length bound directly by noting only `axiomClause` uses `s.clause.length`.
    have hlen_direct : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n))
        (st : DAGToPCRState F n),
        dagStepsValid cnf prev ss = true →
        (∀ s ∈ ss, clauseWidth s.clause ≤ π.width) →
        (compileDAGStepsToPCR (F := F) cnf prev st ss).steps.length ≤
          st.steps.length +
            ss.length * max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6) := by
      intro ss
      induction ss with
      | nil => intro _ _ _ _; simp [compileDAGStepsToPCR]
      | cons s rest ih =>
          intro prev st hval hw
          dsimp only [dagStepsValid] at hval
          rw [Bool.and_eq_true] at hval
          have hcw : clauseWidth s.clause ≤ π.width := hw s List.mem_cons_self
          have h1 : (compileDAGStepToPCR (F := F) cnf prev st s).steps.length ≤
              st.steps.length + max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6) := by
            cases s with
            | axiomClause c =>
                have hc_mem : c ∈ cnf := by simpa [DAGResStep.isValid] using hval.1
                have hc_len : c.length ≤ cnfMaxLen cnf := length_le_cnfMaxLen hc_mem
                dsimp only [compileDAGStepToPCR]
                -- Direct structural length bound on `emitReduceMonoClamp`:
                have hgen_red : ∀ (k : Nat) (steps : List (PCStep F (2 * n))) (ci : Nat)
                    (μ : Fin (2 * n) →₀ Nat), monoDeg μ = k →
                    (emitReduceMonoClamp steps ci μ).1.length ≤
                      steps.length + monoDeg μ * (monoDeg μ + 2) := by
                  intro k
                  induction k using Nat.strong_induction_on with
                  | _ k ihk =>
                      intro steps ci μ hmk
                      rw [emitReduceMonoClamp]
                      split
                      · exact Nat.le_add_right _ _
                      · rename_i i hfind
                        have hi2 : 2 ≤ μ i := by
                          have hp := List.find?_some hfind
                          simpa only [decide_eq_true_eq] using hp
                        have hdiv : monoDivides (Finsupp.single i 2) μ := by
                          intro j; by_cases hji : j = i
                          · subst hji; simpa using hi2
                          · simp [Finsupp.single_apply, Ne.symm hji]
                        let rem := μ - Finsupp.single i 2
                        have hrem_add : rem + Finsupp.single i 2 = μ := monoDivides_tsub_add hdiv
                        have hrem_deg : monoDeg rem + 2 = monoDeg μ := by
                          have h := congrArg monoDeg hrem_add
                          simpa only [monoDeg_add, monoDeg_single] using h
                        let μ' := rem + Finsupp.single i 1
                        have hμ'_deg : monoDeg μ' = monoDeg μ - 1 := by
                          dsimp only [μ']; rw [monoDeg_add, monoDeg_single]; omega
                        have hmul_len : ∀ (xs : List (PCStep F (2 * n))) (idx : Nat)
                            (vs : List (Fin (2 * n))),
                            (emitMulVars xs idx vs).1.length = xs.length + vs.length := by
                          intro xs idx vs
                          induction vs generalizing xs idx with
                          | nil => simp [emitMulVars]
                          | cons v vs ihv =>
                              dsimp only [emitMulVars]
                              rw [ihv, List.length_append, List.length_singleton, List.length_cons]
                              omega
                        let mul1 := emitMulMono (steps ++ [.boolStep i]) steps.length rem
                        let steps2 := mul1.1 ++ [.lincomb 1 ci (-1) mul1.2]
                        have hrec := ihk (monoDeg μ') (by omega) steps2 mul1.1.length μ' rfl
                        have hstep2_len : steps2.length ≤ steps.length + (monoDeg μ + 2) := by
                          dsimp only [steps2, mul1]
                          rw [List.length_append, List.length_singleton, emitMulMono, hmul_len,
                            List.length_append, List.length_singleton, algCore_monoVars_length]
                          have hmd : (rem.sum fun _ e => e) = monoDeg rem := rfl
                          omega
                        have hmul_step : monoDeg μ' * (monoDeg μ' + 2) + (monoDeg μ + 2) ≤
                            monoDeg μ * (monoDeg μ + 2) := by
                          have h1' : monoDeg μ' + 2 ≤ monoDeg μ + 2 := by omega
                          have h2' : monoDeg μ' * (monoDeg μ' + 2) ≤ monoDeg μ' * (monoDeg μ + 2) :=
                            Nat.mul_le_mul_left _ h1'
                          have h3' : monoDeg μ' * (monoDeg μ + 2) + (monoDeg μ + 2) =
                              (monoDeg μ' + 1) * (monoDeg μ + 2) := by ring
                          have h4' : monoDeg μ' + 1 = monoDeg μ := by omega
                          rw [h4'] at h3'
                          omega
                        calc (emitReduceMonoClamp steps2 mul1.1.length μ').1.length
                            ≤ steps2.length + monoDeg μ' * (monoDeg μ' + 2) := hrec
                          _ ≤ (steps.length + (monoDeg μ + 2)) + monoDeg μ' * (monoDeg μ' + 2) :=
                              Nat.add_le_add_right hstep2_len _
                          _ ≤ steps.length + monoDeg μ * (monoDeg μ + 2) := by omega
                have hr := hgen_red (monoDeg (pcrClauseMono c))
                  (st.steps ++ [.axiomStep (findClauseIdx cnf c)]) st.steps.length
                  (pcrClauseMono c) rfl
                rw [List.length_append, List.length_singleton, monoDeg_pcrClauseMono] at hr
                have hprod_le : c.length * (c.length + 2) ≤ cnfMaxLen cnf * (cnfMaxLen cnf + 2) :=
                  Nat.mul_le_mul hc_len (by omega)
                have hmax := le_max_left (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6)
                omega
            | weaken idx c =>
                have hmul_len : ∀ (xs : List (PCStep F (2 * n))) (i : Nat)
                    (vs : List (Fin (2 * n))),
                    (emitMulVars xs i vs).1.length = xs.length + vs.length := by
                  intro xs i vs
                  induction vs generalizing xs i with
                  | nil => simp [emitMulVars]
                  | cons v vs ihv =>
                      dsimp only [emitMulVars]
                      rw [ihv, List.length_append, List.length_singleton, List.length_cons]
                      omega
                dsimp only [compileDAGStepToPCR]
                rw [hmul_len, List.length_map]
                have hf := List.length_filter_le (fun l => !memBool l (dedupLits (prev.getD idx [])))
                  (dedupLits c)
                have hmax := le_max_right (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6)
                dsimp only [DAGResStep.clause, clauseWidth] at hcw
                omega
            | resolve v iL iR c =>
                have hmul_len : ∀ (xs : List (PCStep F (2 * n))) (i : Nat)
                    (vs : List (Fin (2 * n))),
                    (emitMulVars xs i vs).1.length = xs.length + vs.length := by
                  intro xs i vs
                  induction vs generalizing xs i with
                  | nil => simp [emitMulVars]
                  | cons u vs ihv =>
                      dsimp only [emitMulVars]
                      rw [ihv, List.length_append, List.length_singleton, List.length_cons]
                      omega
                dsimp only [compileDAGStepToPCR]
                dsimp only [DAGResStep.clause, clauseWidth] at hcw
                have hmax := le_max_right (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6)
                split_ifs
                · rw [hmul_len, List.length_map]
                  have hf := List.length_filter_le
                    (fun l => !memBool l (dedupLits (prev.getD iL []))) (dedupLits c)
                  omega
                · rw [hmul_len, List.length_map]
                  have hf := List.length_filter_le
                    (fun l => !memBool l (dedupLits (prev.getD iR []))) (dedupLits c)
                  omega
                · rw [List.length_append, List.length_singleton, List.length_append,
                    List.length_singleton, hmul_len, List.length_append, List.length_singleton,
                    hmul_len, hmul_len, List.length_map, List.length_map, List.length_map]
                  have hfL := List.length_filter_le
                    (fun l => !memBool l (dedupLits (prev.getD iL []))) (⟨v, true⟩ :: dedupLits c)
                  have hfR := List.length_filter_le
                    (fun l => !memBool l (dedupLits (prev.getD iR []))) (⟨v, false⟩ :: dedupLits c)
                  simp only [List.length_cons] at hfL hfR
                  omega
          have h2 := ih (prev ++ [s.clause]) (compileDAGStepToPCR cnf prev st s) hval.2
            fun x hx => hw x (List.mem_cons_of_mem s hx)
          dsimp only [compileDAGStepsToPCR]
          let M := max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6)
          have hmul_step : (s :: rest).length * M = rest.length * M + M := by
            rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          dsimp only [M] at hmul_step
          omega
    -- Now reconstruct `π_pcr` with the exact same `compileDAGStepsToPCR` and apply `hlen_direct`.
    obtain ⟨hsF, _, hprevF⟩ :=
      hcompile (max (π.width + 1) (cnfMaxLen cnf)) π.steps [] ⟨[], []⟩ π.valid
        (stepsDegLe_nil ax _) rfl (fun _ h => by cases h) hD_gen
    let stF := compileDAGStepsToPCR (F := F) cnf [] ⟨[], []⟩ π.steps
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let lastPos := π.steps.length - 1
    have hlast_lt : lastPos < ([] ++ π.steps.map DAGResStep.clause).length := by
      simp [lastPos]; omega
    obtain ⟨_, hval_last⟩ := hprevF lastPos hlast_lt
    have hlast_clause : ([] ++ π.steps.map DAGResStep.clause).getD lastPos [] = [] := by
      rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by dsimp only [lastPos]; omega)]
      have hgl : π.steps[lastPos]'(by dsimp only [lastPos]; omega) = π.steps.getLast π.nonempty :=
        (List.getLast_eq_getElem π.nonempty).symm
      rw [hgl]
      simp [π.last_nil]
    rw [hlast_clause] at hval_last
    have hval1 : (pcLines ax stF.steps).getD (stF.clauseIdx.getD lastPos 0) 0 = 1 := by
      simpa [dedupLits, pcrClausePoly] using hval_last
    have hlast_eval : pcEvalStep ax (pcLines ax stF.steps)
        (.lincomb 1 (stF.clauseIdx.getD lastPos 0) 0 0) = 1 := by
      dsimp only [pcEvalStep]; rw [hval1]; simp
    let π_out : PCRProof F cnf :=
      { steps := stF.steps ++ [.lincomb 1 (stF.clauseIdx.getD lastPos 0) 0 0]
        last_one := by rw [pcLines_append_singleton_getLast?, hlast_eval] }
    have hdeg_out : π_out.deg ≤ max (π.width + 1) (cnfMaxLen cnf) := by
      dsimp only [PCProof.deg, π_out]
      rw [pcLines_deg_le_iff]
      apply stepsDegLe_append_singleton hsF
      rw [hlast_eval]; simp [polyDeg]
    have hlen_out : π_out.steps.length ≤
        π.size * max (cnfMaxLen cnf * (cnfMaxLen cnf + 2) + 1) (3 * π.width + 6) + 1 := by
      have hd := hlen_direct π.steps [] ⟨[], []⟩ π.valid fun s hs => clauseWidth_le_dagStepsWidth hs
      dsimp only [π_out, stF, DAGResProof.size] at hd ⊢
      rw [List.length_append, List.length_singleton]
      simp only [List.length_nil, Nat.zero_add] at hd
      omega
    exact ⟨π_out, hdeg_out, hlen_out⟩
  obtain ⟨π_pc, hpc_deg, _⟩ := pcr_to_pc (fun _ => (0 : Fin 1)) π_pcr
  refine ⟨hstep_deg_pcr, ⟨π_pc, le_trans hpc_deg hdeg_pcr⟩, fun hnd => ?_⟩
  have hD_nd : ∀ s ∈ π.steps,
      clauseWidth s.clause + 1 ≤ π.width + 1 ∧ (∀ c, s = .axiomClause c → c.length ≤ π.width + 1) := by
    intro s hs
    have hcw : clauseWidth s.clause ≤ π.width := clauseWidth_le_dagStepsWidth hs
    refine ⟨by omega, fun c heq => ?_⟩
    have hmem := hstep_valid π.steps [] π.valid s hs c heq
    have hc_nd := hnd c hmem
    have hlen_eq : c.length = clauseWidth c := by
      have hp : c.Perm (dedupLits c) :=
        (List.perm_ext_iff_of_nodup hc_nd (nodup_dedupLits c)).mpr (fun l => (mem_dedupLits).symm)
      exact hp.length_eq
    subst heq
    dsimp only [DAGResStep.clause] at hcw
    omega
  obtain ⟨π_pcr_nd, hdeg_nd⟩ := hextract (π.width + 1) hD_nd
  obtain ⟨π_pc_nd, hpc_nd, _⟩ := pcr_to_pc (fun _ => (0 : Fin 1)) π_pcr_nd
  exact ⟨⟨π_pcr_nd, hdeg_nd⟩, ⟨π_pc_nd, le_trans hpc_nd hdeg_nd⟩⟩

end WidthToDegreeSimulation

section SizeToDegreeAndSubexpAutomation

/-- **Tree-Resolution Size `S` → `PC_F`/`PCR_F` Degree `O(log S)` Simulation:**
Any `TreeResProof cnf` of size `S` induces `PCR_F` and `PC_F` refutations over every `[Field F]`
of degree `≤ max (cnfWidth cnf + Nat.log2 S + 1) (cnfMaxLen cnf)` (and exact
`≤ cnfWidth cnf + Nat.log2 S + 1` when input clauses are `Nodup`). -/
theorem treeRes_size_to_pc_pcr_degree (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (t : TreeResProof cnf) :
    let dTree := max (cnfWidth cnf + Nat.log2 t.tree.size + 1) (cnfMaxLen cnf)
    (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ dTree) ∧
    (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ dTree) ∧
    ((∀ c ∈ cnf, c.Nodup) →
      (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ cnfWidth cnf + Nat.log2 t.tree.size + 1) ∧
      (∃ π_pc : PCProof F (cnf.map (clausePoly F)),
        π_pc.deg ≤ cnfWidth cnf + Nat.log2 t.tree.size + 1)) := by
  have hex_narrow : ∃ t' : TreeResProof cnf, treeResWidth t'.tree ≤ cnfWidth cnf + Nat.log2 t.tree.size := by
    by_contra hno
    push Not at hno
    have hmin : ∀ t' : TreeResProof cnf, cnfWidth cnf + Nat.log2 t.tree.size + 1 ≤ treeResWidth t'.tree :=
      fun t' => hno t'
    have hlog := (bsw_tree_width_to_size hmin t).2.2
    omega
  obtain ⟨t', hw'⟩ := hex_narrow
  obtain ⟨π_dag, _, hdw⟩ := treeRes_embeds_in_dagRes t'
  have hsim := dagRes_width_to_pcr_and_pc_degree F π_dag
  obtain ⟨⟨π_pcr, hdeg_pcr, _⟩, ⟨π_pc, hdeg_pc⟩, hnd_part⟩ := hsim
  have hle : max (π_dag.width + 1) (cnfMaxLen cnf) ≤
      max (cnfWidth cnf + Nat.log2 t.tree.size + 1) (cnfMaxLen cnf) :=
    max_le_max_right _ (by omega)
  refine ⟨⟨π_pcr, le_trans hdeg_pcr hle⟩, ⟨π_pc, le_trans hdeg_pc hle⟩, fun hnd => ?_⟩
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := hnd_part hnd
  exact ⟨⟨p1, by omega⟩, ⟨p2, by omega⟩⟩

/-- **DAG-Resolution Size `S` → `PC_F`/`PCR_F` Degree `O(√(n log S))` Simulation (via `BSW`):**
Any `DAGResProof cnf` of size `S` induces `PCR_F` and `PC_F` refutations over every `[Field F]`
of degree `≤ max (wStar + 1) (cnfMaxLen cnf)` (and exact `≤ wStar + 1` for `Nodup` CNFs), where
`wStar = min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 S + 1))) (2 * n)`. -/
theorem dagRes_size_to_pc_pcr_degree (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) :
    let wStar := min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
    let dStar := max (wStar + 1) (cnfMaxLen cnf)
    (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ dStar) ∧
    (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ dStar) ∧
    ((∀ c ∈ cnf, c.Nodup) →
      (∃ π_pcr : PCRProof F cnf, π_pcr.deg ≤ wStar + 1) ∧
      (∃ π_pc : PCProof F (cnf.map (clausePoly F)), π_pc.deg ≤ wStar + 1)) := by
  obtain ⟨π', _, hw', _, _⟩ := (bsw_subexp_automates_dagRes cnf).2 π
  obtain ⟨⟨π_pcr, hdeg_pcr, _⟩, ⟨π_pc, hdeg_pc⟩, hnd_part⟩ :=
    dagRes_width_to_pcr_and_pc_degree F π'
  let wStar := min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
  have hle : max (π'.width + 1) (cnfMaxLen cnf) ≤ max (wStar + 1) (cnfMaxLen cnf) :=
    max_le_max_right _ (by omega)
  refine ⟨⟨π_pcr, le_trans hdeg_pcr hle⟩, ⟨π_pc, le_trans hdeg_pc hle⟩, fun hnd => ?_⟩
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := hnd_part hnd
  exact ⟨⟨p1, by omega⟩, ⟨p2, by omega⟩⟩

/-- **IPS99 `PCR_F` Size-to-Degree Bound (`pcr_size_to_degree_bound`):**
Every `PCRProof F cnf` of size `S` implies the existence of a `PCRProof F cnf` of degree at most
`cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 S + 1))` over every `[Field F]`. -/
theorem pcr_size_to_degree_bound {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRProof F cnf) :
    ∃ π' : PCRProof F cnf,
      π'.deg ≤ cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1)) := by
  let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
  by_contra hno
  push Not at hno
  have hmin : ∀ π' : PCRProof F cnf, dStar + 1 ≤ π'.deg := fun π' => hno π'
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hdeg0 : π.deg = 0 := by
      dsimp only [PCProof.deg]
      apply Nat.le_zero.mp
      rw [pcLines_deg_le_iff]
      intro p _
      rw [← monoDeg_LM_eq_polyDeg, monoDeg_eq_sum]
      simp
    have hlt := hmin π
    omega
  · have hips := pcr_degree_to_monomial_size_lb hmin π
    have hΔ : Nat.sqrt (8 * n * (Nat.log2 π.size + 1)) + 1 ≤ dStar + 1 - (cnfMaxLen cnf + 1) := by
      dsimp only [dStar]; omega
    have hsq_lt : 8 * n * (Nat.log2 π.size + 1) <
        (Nat.sqrt (8 * n * (Nat.log2 π.size + 1)) + 1) ^ 2 := by
      simpa [Nat.pow_two] using Nat.lt_succ_sqrt (8 * n * (Nat.log2 π.size + 1))
    have hsq_le : 8 * n * (Nat.log2 π.size + 1) + 1 ≤ (dStar + 1 - (cnfMaxLen cnf + 1)) ^ 2 := by
      have hm := Nat.mul_le_mul hΔ hΔ
      rw [← Nat.pow_two, ← Nat.pow_two] at hm
      omega
    have hdiv : Nat.log2 π.size + 1 ≤ (dStar + 1 - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      omega
    have hpow_le : 2 ^ (Nat.log2 π.size + 1) ≤
        2 ^ ((dStar + 1 - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) :=
      Nat.pow_le_pow_right (by decide) hdiv
    have hlt_pow : π.size < 2 ^ (Nat.log2 π.size + 1) :=
      (Nat.log2_lt (Nat.ne_of_gt π.one_le_size)).mp (Nat.lt_succ_self _)
    omega

/-- Iterative degree-deepening CEI Gröbner search loop from degree `cur` up to `maxD`. -/
noncomputable def ceiAutoFrom {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD cur : Nat) : Option (PCProof F axioms) :=
  match ceiGroebnerSearch axioms cur with
  | some π => some π
  | none =>
      if cur < maxD then ceiAutoFrom axioms maxD (cur + 1) else none
termination_by maxD + 1 - cur

/-- Cumulative CEI operation counter for `ceiAutoFrom axioms maxD cur`. -/
noncomputable def ceiAutoFromSteps {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD cur : Nat) : Nat :=
  let s := ceiGroebnerSteps axioms cur
  match ceiGroebnerSearch axioms cur with
  | some _ => s
  | none =>
      if cur < maxD then s + ceiAutoFromSteps axioms maxD (cur + 1) else s
termination_by maxD + 1 - cur

/-- Iterative degree-deepening CEI automator for `PCProof F axioms` up to degree `maxD`. -/
noncomputable def ceiPCAutomate {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD : Nat) : Option (PCProof F axioms) :=
  ceiAutoFrom axioms maxD 0

/-- Total CEI operations executed by `ceiPCAutomate axioms maxD`. -/
noncomputable def ceiPCAutomateSteps {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD : Nat) : Nat :=
  ceiAutoFromSteps axioms maxD 0

/-- Iterative degree-deepening CEI automator specialized to `PCR_F` on `cnf`. -/
noncomputable def ceiPCRSizeAutomate (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (maxD : Nat) : Option (PCRProof F cnf) :=
  ceiPCAutomate (pcrAxioms F cnf) maxD

/-- Total CEI operations executed by `ceiPCRSizeAutomate F cnf maxD`. -/
noncomputable def ceiPCRSizeAutomateSteps (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (maxD : Nat) : Nat :=
  ceiPCAutomateSteps (pcrAxioms F cnf) maxD

/-- Iterative degree-deepening CEI automator specialized to `PC_F` on `cnf`. -/
noncomputable def ceiPCSizeAutomate (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (maxD : Nat) : Option (PCProof F (cnf.map (clausePoly F))) :=
  ceiPCAutomate (cnf.map (clausePoly F)) maxD

/-- Total CEI operations executed by `ceiPCSizeAutomate F cnf maxD`. -/
noncomputable def ceiPCSizeAutomateSteps (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (maxD : Nat) : Nat :=
  ceiPCAutomateSteps (cnf.map (clausePoly F)) maxD

/-- Explicit upper bound formula for a single degree-`d` CEI Gröbner run on `m` variables and
`L` axioms. -/
def ceiSingleDegOpBound (m L d : Nat) : Nat :=
  let N := mlMonoCount m d
  let B := m + N
  let M := (m + 1) ^ d
  m + L * (M + 1) + (N + 1) * (B * B * (M + 1)) + 1

/-- `mlMonoCount m d` is monotone in `d`. -/
theorem mlMonoCount_mono {m d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    mlMonoCount m d₁ ≤ mlMonoCount m d₂ := by
  dsimp only [mlMonoCount]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

/-- `ceiSingleDegOpBound m L d` is monotone in `d`. -/
theorem ceiSingleDegOpBound_mono {m L d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    ceiSingleDegOpBound m L d₁ ≤ ceiSingleDegOpBound m L d₂ := by
  dsimp only [ceiSingleDegOpBound]
  have hN : mlMonoCount m d₁ ≤ mlMonoCount m d₂ := mlMonoCount_mono h
  have hM : (m + 1) ^ d₁ ≤ (m + 1) ^ d₂ := Nat.pow_le_pow_right (by omega) h
  have hB : m + mlMonoCount m d₁ ≤ m + mlMonoCount m d₂ := by omega
  have hBB : (m + mlMonoCount m d₁) * (m + mlMonoCount m d₁) ≤
      (m + mlMonoCount m d₂) * (m + mlMonoCount m d₂) := Nat.mul_le_mul hB hB
  have h1 : L * ((m + 1) ^ d₁ + 1) ≤ L * ((m + 1) ^ d₂ + 1) :=
    Nat.mul_le_mul_left L (by omega)
  have h2 : (mlMonoCount m d₁ + 1) * ((m + mlMonoCount m d₁) * (m + mlMonoCount m d₁) *
      ((m + 1) ^ d₁ + 1)) ≤
      (mlMonoCount m d₂ + 1) * ((m + mlMonoCount m d₂) * (m + mlMonoCount m d₂) *
      ((m + 1) ^ d₂ + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul hBB (by omega))
  omega

private theorem ceiAutoFrom_sound {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD cur : Nat) (hcur : cur ≤ maxD)
    {π : PCProof F axioms} (h : ceiAutoFrom axioms maxD cur = some π) :
    ∃ d, cur ≤ d ∧ d ≤ maxD ∧ ceiGroebnerSearch axioms d = some π ∧ π.deg ≤ d := by
  induction hk : maxD + 1 - cur using Nat.strong_induction_on generalizing cur with
  | _ k ih =>
      rw [ceiAutoFrom] at h
      cases hs : ceiGroebnerSearch axioms cur with
      | some π' =>
          rw [hs] at h
          injection h with hEq; subst hEq
          exact ⟨cur, le_refl cur, hcur, hs, ceiGroebnerSearch_sound hs⟩
      | none =>
          rw [hs] at h
          by_cases hlt : cur < maxD
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨d, hd1, hd2, hsd, hdeg⟩ := ih (maxD + 1 - (cur + 1)) (by omega) (cur + 1)
              (by omega) h rfl
            exact ⟨d, by omega, hd2, hsd, hdeg⟩
          · simp only [hlt, ↓reduceIte] at h; cases h

private theorem ceiAutoFrom_complete {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD cur : Nat)
    (dTarget : Nat) (hcur : cur ≤ dTarget) (hd : dTarget ≤ maxD)
    (hok : (ceiGroebnerSearch axioms dTarget).isSome = true) :
    ∃ π : PCProof F axioms, ceiAutoFrom axioms maxD cur = some π ∧ π.deg ≤ dTarget := by
  induction hk : maxD + 1 - cur using Nat.strong_induction_on generalizing cur with
  | _ k ih =>
      rw [ceiAutoFrom]
      cases hs : ceiGroebnerSearch axioms cur with
      | some π =>
          exact ⟨π, rfl, le_trans (ceiGroebnerSearch_sound hs) hcur⟩
      | none =>
          have hlt : cur < dTarget := by
            rcases Nat.eq_or_lt_of_le hcur with rfl | hlt'
            · rw [hs] at hok; cases hok
            · exact hlt'
          have hltM : cur < maxD := by omega
          simp only [hltM, ↓reduceIte]
          exact ih (maxD + 1 - (cur + 1)) (by omega) (cur + 1) (by omega) rfl

private theorem ceiAutoFromSteps_bound {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (maxD cur : Nat) (hcur : cur ≤ maxD) :
    ceiAutoFromSteps axioms maxD cur ≤
      (maxD - cur + 1) * ceiSingleDegOpBound m axioms.length maxD := by
  induction hk : maxD + 1 - cur using Nat.strong_induction_on generalizing cur with
  | _ k ih =>
      rw [ceiAutoFromSteps]
      have h1 : ceiGroebnerSteps axioms cur ≤ ceiSingleDegOpBound m axioms.length maxD :=
        le_trans (ceiGroebnerSearch_complexity_bounds axioms cur).2.2.2.1
          (ceiSingleDegOpBound_mono hcur)
      cases hs : ceiGroebnerSearch axioms cur with
      | some _ =>
          have hmul : 1 * ceiSingleDegOpBound m axioms.length maxD ≤
              (maxD - cur + 1) * ceiSingleDegOpBound m axioms.length maxD :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only
          omega
      | none =>
          by_cases hlt : cur < maxD
          · simp only [hlt, ↓reduceIte]
            have hrec := ih (maxD + 1 - (cur + 1)) (by omega) (cur + 1) (by omega) rfl
            have hdiff : maxD - cur + 1 = 1 + (maxD - (cur + 1) + 1) := by omega
            rw [hdiff, Nat.add_mul, Nat.one_mul]
            omega
          · simp only [hlt, ↓reduceIte]
            have heq : maxD - cur + 1 = 1 := by omega
            rw [heq, Nat.one_mul]
            exact h1

/-- **Sub-Exponential `n ^ {O(√(n log S))}` `PCR_F` Size Automator via CEI + IPS99
(`cei_subexp_automates_pcr`):**
Over every `[Field F] [DecidableEq F]`:
1. *Soundness:* every `π'` returned by `ceiPCRSizeAutomate F cnf maxD` is a valid `PCRProof F cnf`
   of degree `≤ maxD` certifying `cnf.Unsatisfiable`.
2. *Sub-exponential size automation:* for ANY `π : PCRProof F cnf` of size `S := π.size`, letting
   `dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 S + 1))`,
   `ceiPCRSizeAutomate F cnf dStar` succeeds and returns `π' : PCRProof F cnf` with
   `π'.deg ≤ dStar` in at most
   `(dStar + 1) * ceiSingleDegOpBound (2 * n) (cnf.length + n) dStar` operations
   (`(|cnf| + n) · (2 * n + 1) ^ {O(√(n log S) + k)}`). -/
theorem cei_subexp_automates_pcr (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) :
    (∀ (maxD : Nat) (π' : PCRProof F cnf),
      ceiPCRSizeAutomate F cnf maxD = some π' →
      π'.deg ≤ maxD ∧ cnf.Unsatisfiable) ∧
    (∀ π : PCRProof F cnf,
      let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
      ∃ π' : PCRProof F cnf,
        ceiPCRSizeAutomate F cnf dStar = some π' ∧
        π'.deg ≤ dStar ∧
        ceiPCRSizeAutomateSteps F cnf dStar ≤
          (dStar + 1) * ceiSingleDegOpBound (2 * n) (cnf.length + n) dStar) := by
  refine ⟨fun maxD π' h => ?_, fun π => ?_⟩
  · obtain ⟨d, _, hd, _, hdeg⟩ := ceiAutoFrom_sound (pcrAxioms F cnf) maxD 0 (Nat.zero_le _) h
    exact ⟨le_trans hdeg hd, pcr_cnf_sound π'⟩
  · let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
    obtain ⟨π₀, hdeg₀⟩ := pcr_size_to_degree_bound π
    obtain ⟨p1, hsearch, _⟩ := ceiGroebnerSearch_complete π₀ hdeg₀
    have hok : (ceiGroebnerSearch (pcrAxioms F cnf) dStar).isSome = true := by
      rw [hsearch]; rfl
    obtain ⟨π', hauto, hdeg'⟩ :=
      ceiAutoFrom_complete (pcrAxioms F cnf) dStar 0 dStar (Nat.zero_le _) (le_refl _) hok
    have hsteps := ceiAutoFromSteps_bound (pcrAxioms F cnf) dStar 0 (Nat.zero_le _)
    have hax_len : (pcrAxioms F cnf).length = cnf.length + n := by
      simp [pcrAxioms]
    rw [Nat.sub_zero, hax_len] at hsteps
    exact ⟨π', hauto, hdeg', hsteps⟩

/-- **CEI Quasi-Polynomial `TreeRes` & Sub-Exponential `DAGRes` `PC_F` Automator
(`cei_automates_pc_from_res`):**
Over every `[Field F] [DecidableEq F]`:
1. *Soundness:* every `π'` returned by `ceiPCSizeAutomate F cnf maxD` is a valid `PCProof` of
   degree `≤ maxD` certifying `cnf.Unsatisfiable`.
2. *Quasi-polynomial `TreeRes` automation (`n ^ {O(log S + k)}`)*: if `cnf` has a `TreeResProof`
   of size `S`, `ceiPCSizeAutomate F cnf dTree` succeeds at degree
   `dTree = max (cnfWidth cnf + Nat.log2 S + 1) (cnfMaxLen cnf)` within
   `(dTree + 1) * ceiSingleDegOpBound n cnf.length dTree` operations.
3. *Sub-exponential `DAGRes` automation (`n ^ {O(√(n log S) + k)}`)*: if `cnf` has a `DAGResProof`
   of size `S`, `ceiPCSizeAutomate F cnf dDag` succeeds at degree
   `dDag = max (min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 S + 1))) (2 * n) + 1) (cnfMaxLen cnf)`
   within `(dDag + 1) * ceiSingleDegOpBound n cnf.length dDag` operations. -/
theorem cei_automates_pc_from_res (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) :
    (∀ (maxD : Nat) (π' : PCProof F (cnf.map (clausePoly F))),
      ceiPCSizeAutomate F cnf maxD = some π' →
      π'.deg ≤ maxD ∧ cnf.Unsatisfiable) ∧
    (∀ t : TreeResProof cnf,
      let dTree := max (cnfWidth cnf + Nat.log2 t.tree.size + 1) (cnfMaxLen cnf)
      ∃ π' : PCProof F (cnf.map (clausePoly F)),
        ceiPCSizeAutomate F cnf dTree = some π' ∧
        π'.deg ≤ dTree ∧
        ceiPCSizeAutomateSteps F cnf dTree ≤
          (dTree + 1) * ceiSingleDegOpBound n cnf.length dTree) ∧
    (∀ π : DAGResProof cnf,
      let wStar := min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
      let dDag := max (wStar + 1) (cnfMaxLen cnf)
      ∃ π' : PCProof F (cnf.map (clausePoly F)),
        ceiPCSizeAutomate F cnf dDag = some π' ∧
        π'.deg ≤ dDag ∧
        ceiPCSizeAutomateSteps F cnf dDag ≤
          (dDag + 1) * ceiSingleDegOpBound n cnf.length dDag) := by
  refine ⟨fun maxD π' h => ?_, fun t => ?_, fun π => ?_⟩
  · obtain ⟨d, _, hd, _, hdeg⟩ :=
      ceiAutoFrom_sound (cnf.map (clausePoly F)) maxD 0 (Nat.zero_le _) h
    exact ⟨le_trans hdeg hd, pc_cnf_sound π'⟩
  · let dTree := max (cnfWidth cnf + Nat.log2 t.tree.size + 1) (cnfMaxLen cnf)
    obtain ⟨_, ⟨π₀, hdeg₀⟩, _⟩ := treeRes_size_to_pc_pcr_degree F t
    obtain ⟨p1, hsearch, _⟩ := ceiGroebnerSearch_complete π₀ hdeg₀
    have hok : (ceiGroebnerSearch (cnf.map (clausePoly F)) dTree).isSome = true := by
      rw [hsearch]; rfl
    obtain ⟨π', hauto, hdeg'⟩ :=
      ceiAutoFrom_complete (cnf.map (clausePoly F)) dTree 0 dTree (Nat.zero_le _) (le_refl _) hok
    have hsteps := ceiAutoFromSteps_bound (cnf.map (clausePoly F)) dTree 0 (Nat.zero_le _)
    rw [Nat.sub_zero, List.length_map] at hsteps
    exact ⟨π', hauto, hdeg', hsteps⟩
  · let wStar := min (cnfWidth cnf + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
    let dDag := max (wStar + 1) (cnfMaxLen cnf)
    obtain ⟨_, ⟨π₀, hdeg₀⟩, _⟩ := dagRes_size_to_pc_pcr_degree F π
    obtain ⟨p1, hsearch, _⟩ := ceiGroebnerSearch_complete π₀ hdeg₀
    have hok : (ceiGroebnerSearch (cnf.map (clausePoly F)) dDag).isSome = true := by
      rw [hsearch]; rfl
    obtain ⟨π', hauto, hdeg'⟩ :=
      ceiAutoFrom_complete (cnf.map (clausePoly F)) dDag 0 dDag (Nat.zero_le _) (le_refl _) hok
    have hsteps := ceiAutoFromSteps_bound (cnf.map (clausePoly F)) dDag 0 (Nat.zero_le _)
    rw [Nat.sub_zero, List.length_map] at hsteps
    exact ⟨π', hauto, hdeg', hsteps⟩

end SizeToDegreeAndSubexpAutomation

section StaticNSVsDynamicCEIContrast

/-- **Constant-Degree CEI (`d = 2`) vs. Super-Constant Static `AlgNS_F` on Chain Induction
(`cei_const_deg2_beats_static_ns_on_chainInd`):**
Over every `[Field F] [DecidableEq F]` and every `n ≥ 1`, degree-`2` CEI Gröbner search
`ceiGroebnerSearchCNF F (chainIndCNF n) 2` is guaranteed to succeed and emit a degree-`≤ 2`
`PC_F` refutation with polynomial basis size `≤ (n + 2) ^ 2` and explicit polynomial operation
count `≤ ceiSingleDegOpBound (n + 1) (n + 2) 2`, whereas EVERY static `AlgNS_F` refutation of
`chainIndCNF n` requires super-constant logarithmic degree `Nat.log 2 n + 1 ≤ π_ns.deg`. -/
theorem cei_const_deg2_beats_static_ns_on_chainInd (F : Type) [Field F] [DecidableEq F]
    (n : Nat) (hn : 1 ≤ n) :
    (∃ π : PCProof F ((chainIndCNF n).map (clausePoly F)),
      ceiGroebnerSearchCNF F (chainIndCNF n) 2 = some π ∧
      π.deg ≤ 2 ∧
      (ceiFinalState ((chainIndCNF n).map (clausePoly F)) 2).mlEntries.length ≤ (n + 2) ^ 2 ∧
      ceiGroebnerSteps ((chainIndCNF n).map (clausePoly F)) 2 ≤
        ceiSingleDegOpBound (n + 1) (chainIndCNF n).length 2) ∧
    (∀ π_ns : AlgNSRefutation F ((chainIndCNF n).map (clausePoly F)),
      Nat.log 2 n + 1 ≤ π_ns.deg) := by
  obtain ⟨_, _, _, ⟨π₀, hdeg₀, _⟩, _, _, _, _, hns_lb⟩ :=
    chainInd_static_vs_dynamic_summary F n hn
  obtain ⟨π, hsearch, hdeg⟩ := ceiGroebnerSearch_complete π₀ hdeg₀
  have hcomp := ceiGroebnerSearch_complexity_bounds ((chainIndCNF n).map (clausePoly F)) 2
  have hml_le : (ceiFinalState ((chainIndCNF n).map (clausePoly F)) 2).mlEntries.length ≤
      (n + 2) ^ 2 :=
    le_trans hcomp.1 hcomp.2.1
  have hops_le : ceiGroebnerSteps ((chainIndCNF n).map (clausePoly F)) 2 ≤
      ceiSingleDegOpBound (n + 1) (chainIndCNF n).length 2 := by
    have h1 := hcomp.2.2.2.1
    rw [List.length_map] at h1
    exact h1
  exact ⟨⟨π, hsearch, hdeg, hml_le, hops_le⟩, hns_lb⟩

/-- **Constant-Degree CEI (`d = 6`) vs. Exponential Static `AlgNS_F` on Lifted Pyramid Pebbling
(`cei_const_deg6_beats_static_ns_on_pyrLift`):**
Over every `[Field F] [DecidableEq F]` and every `h ≥ 1`, degree-`6` CEI Gröbner search
`ceiGroebnerSearchCNF F (pyrLiftCNF h hh) 6` is guaranteed to succeed and emit a degree-`≤ 6`
`PC_F` refutation in polynomial time in `tri h`, whereas EVERY static `AlgNS_F` refutation of
`pyrLiftCNF h hh` requires linear height degree `h ≤ π_ns.deg` and exponential monomial size
`2 ^ ((h - 3) / 3) ≤ π_ns.size`. -/
theorem cei_const_deg6_beats_static_ns_on_pyrLift (F : Type) [Field F] [DecidableEq F]
    (h : Nat) (hh : 1 ≤ h) :
    (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
      ceiGroebnerSearchCNF F (pyrLiftCNF h hh) 6 = some π ∧
      π.deg ≤ 6 ∧
      (ceiFinalState ((pyrLiftCNF h hh).map (clausePoly F)) 6).mlEntries.length ≤
        (2 * tri h + tri h + 1) ^ 6 ∧
      ceiGroebnerSteps ((pyrLiftCNF h hh).map (clausePoly F)) 6 ≤
        ceiSingleDegOpBound (2 * tri h + tri h) (pyrLiftCNF h hh).length 6) ∧
    (∀ π_ns : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
      h ≤ π_ns.deg ∧ 2 ^ ((h - 3) / 3) ≤ π_ns.size) := by
  obtain ⟨_, _, _, _, _, hpyr⟩ := bcip_static_vs_dynamic_algebraic_sep F
  obtain ⟨_, _, _, ⟨π₀, hdeg₀, _⟩, _, hns_lb⟩ := hpyr h hh
  obtain ⟨π, hsearch, hdeg⟩ := ceiGroebnerSearch_complete π₀ hdeg₀
  have hcomp := ceiGroebnerSearch_complexity_bounds ((pyrLiftCNF h hh).map (clausePoly F)) 6
  have hml_le : (ceiFinalState ((pyrLiftCNF h hh).map (clausePoly F)) 6).mlEntries.length ≤
      (2 * tri h + tri h + 1) ^ 6 :=
    le_trans hcomp.1 hcomp.2.1
  have hops_le : ceiGroebnerSteps ((pyrLiftCNF h hh).map (clausePoly F)) 6 ≤
      ceiSingleDegOpBound (2 * tri h + tri h) (pyrLiftCNF h hh).length 6 := by
    have h1 := hcomp.2.2.2.1
    rw [List.length_map] at h1
    exact h1
  exact ⟨⟨π, hsearch, hdeg, hml_le, hops_le⟩, hns_lb⟩

end StaticNSVsDynamicCEIContrast

end PNP.CEIResWidthToPCDegreeAndAutom
