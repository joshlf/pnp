/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS16QBFExtendedCPForallRed
import PNP.BrokenMosquitoScreenRealLB
import PNP.CuttingPlanesRealInterpolationCore

/-!
# Quantified Cutting Planes Monotone Real Interpolation & `CliqueCoClique` Lower Bounds (`BCMS '16`, Part 2)

This module establishes monotone real feasible interpolation, unconditional genuine-QBF exponential
lower bounds on `CliqueCoClique`, and the exponential separation of semantic from syntactic
quantified Cutting Planes from Beyersdorff, Chew, Mahajan, and Shukla (*FSTTCS 2016*, LIPIcs 65,
pp. 40:1–40:15, https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 ):

1. **Exact Size-Preserving Propositional Embedding (Section 1):**
   - Exact size-preserving embedding `existCNFToQCP_equiv_pcnfToQCP_embed` of `CPProof` and
     `SemCPProof` into `CP+∀red` (`QCPProof`, `NormalQCPProof`) and `semCP+∀red` (`SemQCPProof`) on
     `pcnfToQCP (embedExistentialCNF cnf)`, paired with exact back-projection to `CPProof cnf`.

2. **Monotone Real Feasible Interpolation for `semCP+∀red` & `CP+∀red` (Section 2):**
   - `SplitQCPInstance`: split quantified integer linear inequality systems over shared outermost
     existential `p`-variables (`Fin nP`) and arbitrarily quantified private `q`/`r`-variables
     (`Fin m`) partitioned into left (`A`) and right (`B`) sub-instances.
   - **BCMS Theorems 12, 13, & 22 (`semQCP_ineq_monotone_real_interpolation`,
     `qcp_ineq_monotone_real_interpolation`):** given any refutation `π` in `semCP+∀red` (or
     `CP+∀red`) under either `pNonnegInA` or `pNonposInB`, constructs a well-formed Boolean-valued
     `MonotoneRealCircuit nP` of size `≤ (nP + 1) * π.size + 1` separating `S.leftQCP` from
     `S.rightQCP`, preserving strategy soundness across arbitrary interspersed universal reductions
     (`∀-red`) via canonical winning existential strategies (`qcpWinPlay`).

3. **Unconditional `CliqueCoClique` Exponential Lower Bounds (Section 3):**
   - **BCMS Definition 14 (`InCliqueCoCliqueClass`, `cliqueCoCliqueSplitQCP`,
     `cliqueCoCliquePCNF`):** formalizes the full semantic class `CliqueCoClique_{n, k}` of split
     quantified systems separating `k`-clique graphs from non-`k`-clique graphs, together with an
     explicit `O(n ^ 4)`-clause `∃ p ∃ q ∀ r ∃ w` genuine QBF (`PCNF` and `SplitQCPInstance`)
     inhabiting the class while satisfying both `pNonnegInA` and `pNonposInB`.
   - **BCMS Theorem 15, Corollary 16, & Corollary 23 (`semQCP_cliqueCoClique_exp_lb`,
     `qcp_cliqueCoClique_exp_lb`, `semQCP_cliqueCoClique_tight_exp_lb`,
     `qcp_cliqueCoClique_tight_exp_lb`):** proves unconditional `2 ^ Ω(n ^ {1/8})` and tightened
     `2 ^ Ω((n / log^2 n) ^ {1/6})` lower bounds for `semCP+∀red` and `CP+∀red` across every
     formula in `InCliqueCoCliqueClass n (t ^ 2 + 1)` as well as directly on `cliqueCoCliquePCNF`.

4. **Exponential Separation `semCP+∀red ⊋_p CP+∀red` (Section 4):**
   - **BCMS Section 7 (`semQCP_exponentially_separates_from_qcp`):** lifts the Filmus–Hrubeš–Lauria
     (`FHL '16`) separation via `existCNFToQCP_equiv_pcnfToQCP_embed` to exhibit explicit `PCNF`
     families with polynomial-size `semCP+∀red` (and normal-form `NormalSemQCPProof`) refutations
     requiring exponential size in syntactic `CP+∀red`.

Cross-system QBF simulations and separations against `QU-Res` / `Q-Res` (Lemma 7, Theorem 17),
`∀Exp+Res` (Theorem 18, Corollary 21(2)), `Frege+∀red` (Theorems 19 & 20), and `Q-PC(F) ↔ PDL`
(`BHKS '24`) are synthesized in `PNP.QBFPolyCalculusAndExtendedCPAtlas`.

## References

- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla (2016), *Understanding Cutting
  Planes for QBFs*, Proc. 36th IARCS Annual Conference on Foundations of Software Technology and
  Theoretical Computer Science (FSTTCS 2016), LIPIcs 65, pp. 40:1–40:15,
  https://doi.org/10.4230/LIPIcs.FSTTCS.2016.40 .
- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, Journal of Symbolic Logic 62(3):981–998, https://doi.org/10.2307/2275583 .
- Yuval Filmus, Pavel Hrubeš, and Massimo Lauria (2016), *Semantic Versus Syntactic Cutting
  Planes*, Proc. 33rd STACS, LIPIcs 47, pp. 35:1–35:13,
  https://doi.org/10.4230/LIPIcs.STACS.2016.35 .
-/

set_option autoImplicit false

namespace PNP.BCMS16QBFCPMonotoneInterpolation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BrokenMosquitoScreenRealLB
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BussFregePHP
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.SemanticVsSyntacticCPSeparation
open PNP.FHL16SeparationAndKSemCP
open PNP.TreeCPCommunicationCore
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.BCMS16QBFExtendedCPForallRed
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Propositional Embedding, BCMS Lemma 7 (`QU-Res ≤_p CP+∀red`), & Theorem 17 -/

/-- Every `PCNF` satisfies `IsClosedPCNF` directly from its well-formedness fields. -/
theorem pcnf_isClosed (Φ : PCNF) : IsClosedPCNF Φ :=
  ⟨Φ.wf_prefix, Φ.wf_matrix⟩

/-- Prefix length of `embedExistentialCNF cnf` over `n` variables equals `n`. -/
@[simp] theorem embedExistentialCNF_qprefix_length {n : Nat} (cnf : CNF n) :
    (embedExistentialCNF cnf).qprefix.length = n := by
  simp [embedExistentialCNF, embedExistentialPrefix]

/-- Entry `i` of `(embedExistentialCNF cnf).qprefix` is `(Quant.exist, i.val)`. -/
theorem embedExistentialCNF_qprefix_getElem {n : Nat} (cnf : CNF n)
    (i : Nat) (hi : i < (embedExistentialCNF cnf).qprefix.length) :
    (embedExistentialCNF cnf).qprefix[i]'hi = (Quant.exist, i) := by
  simp [embedExistentialCNF, embedExistentialPrefix]

/-- Reindex a `CPLineq n₁` across a size equality `h : n₁ = n₂`. -/
def castCPLineq {n₁ n₂ : Nat} (h : n₁ = n₂) (l : CPLineq n₁) : CPLineq n₂ where
  coeffs := fun i => l.coeffs (Fin.cast h.symm i)
  rhs := l.rhs

/-- Identity cast on `CPLineq n` is the identity map. -/
@[simp] theorem castCPLineq_rfl {n : Nat} (l : CPLineq n) :
    castCPLineq rfl l = l := by
  cases l; rfl

/-- Inversing `castCPLineq h` by `castCPLineq h.symm` recovers `l`. -/
theorem castCPLineq_symm_cancel {n₁ n₂ : Nat} (h : n₁ = n₂) (l : CPLineq n₁) :
    castCPLineq h.symm (castCPLineq h l) = l := by
  subst h; simp

/-- Evaluating `castCPLineq h l` reindexes the assignment along `Fin.cast h`. -/
theorem castCPLineq_eval {n₁ n₂ : Nat} (h : n₁ = n₂) (l : CPLineq n₁) (a : Assignment n₂) :
    (castCPLineq h l).eval a = l.eval (fun i => a (Fin.cast h i)) := by
  subst h; rfl

/-- `castCPLineq` preserves `CPLineq.isContradiction`. -/
theorem castCPLineq_isContradiction {n₁ n₂ : Nat} (h : n₁ = n₂) (l : CPLineq n₁) :
    (castCPLineq h l).isContradiction = l.isContradiction := by
  subst h; rfl

/-- On `embedExistentialCNF cnf`, `qclauseToCPLineq` of `clauseToQClause c` agrees with
`clauseToCPLineq c` up to `embedExistentialCNF_qprefix_length`. -/
theorem qclauseToCPLineq_embedExistential {n : Nat} (cnf : CNF n) (c : Clause n) :
    qclauseToCPLineq (embedExistentialCNF cnf) (clauseToQClause c) =
      castCPLineq (embedExistentialCNF_qprefix_length cnf).symm (clauseToCPLineq c) := by
  let Φ := embedExistentialCNF cnf
  have hlen : Φ.qprefix.length = n := embedExistentialCNF_qprefix_length cnf
  have hcoeffs : ∀ i : Fin Φ.qprefix.length,
      (qclauseToCPLineq Φ (clauseToQClause c)).coeffs i =
        (castCPLineq hlen.symm (clauseToCPLineq c)).coeffs i := by
    intro i
    dsimp only [qclauseToCPLineq, castCPLineq, clauseToCPLineq, clauseToQClause]
    rw [intSum_map]
    refine intSum_congr fun l _ => ?_
    rcases l with ⟨lv, ls⟩
    have hget : (Φ.qprefix[i.val]'i.isLt).2 = i.val := by
      rw [embedExistentialCNF_qprefix_getElem cnf i.val i.isLt]
    rw [hget]
    change (if lv.val == i.val then if ls then (1 : Int) else -1 else 0) =
      (if lv == Fin.cast hlen i then if ls then 1 else -1 else 0)
    by_cases hv : lv.val = i.val
    · have hfin : lv = Fin.cast hlen i := Fin.ext hv
      have hb1 : (lv.val == i.val) = true := decide_eq_true hv
      have hb2 : (lv == Fin.cast hlen i) = true := decide_eq_true hfin
      rw [hb1, hb2]
    · have hfin : lv ≠ Fin.cast hlen i := fun hf => hv (congrArg Fin.val hf)
      have hb1 : (lv.val == i.val) = false := decide_eq_false hv
      have hb2 : (lv == Fin.cast hlen i) = false := decide_eq_false hfin
      rw [hb1, hb2]
  have hrhs : (qclauseToCPLineq Φ (clauseToQClause c)).rhs =
      (castCPLineq hlen.symm (clauseToCPLineq c)).rhs := by
    dsimp only [qclauseToCPLineq, castCPLineq, clauseToCPLineq, clauseToQClause]
    rw [intSum_map]
    rfl
  cases h1 : qclauseToCPLineq Φ (clauseToQClause c) with | mk c1 r1 =>
  cases h2 : castCPLineq hlen.symm (clauseToCPLineq c) with | mk c2 r2 =>
  have hc : c1 = c2 := funext fun i => by
    have := hcoeffs i; rw [h1, h2] at this; exact this
  have hr : r1 = r2 := by rw [h1, h2] at hrhs; exact hrhs
  subst hc; subst hr; rfl

/-- Purely existential `QCPInstance n` wrapping a propositional `CNF n`. -/
def existCNFToQCP {n : Nat} (cnf : CNF n) : QCPInstance n where
  quant := fun _ => .exist
  ineqs := cnf.map clauseToCPLineq

/-- Map a propositional `CPStep n` directly to a `QCPStep n`. -/
def cpStepToQCPStep {n : Nat} : CPStep n → QCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomIneq (clauseToCPLineq c)
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

private theorem cpStepsToQCPSteps_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid cnf prev ss = true →
      qcpStepsValid true (existCNFToQCP cnf) prev (ss.map cpStepToQCPStep) ∧
      qcpRun prev (ss.map cpStepToQCPStep) = cpRun prev ss
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: ss, prev, hv => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      have hineq : (cpStepToQCPStep s).ineq prev = s.ineq prev := by
        cases s <;> rfl
      have hval : (cpStepToQCPStep s).Valid true (existCNFToQCP cnf) prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomClause c =>
            exact List.mem_map_of_mem (of_decide_eq_true hv.1)
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1
        | scale k i =>
            dsimp only [QCPStep.Valid, cpStepToQCPStep]
            exact of_decide_eq_true hv.1
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hv
            exact ⟨hv.1.1.1, hv.1.1.2, fun v => hv.1.2 v (List.mem_finRange v)⟩
      have hih := cpStepsToQCPSteps_spec cnf ss (prev ++ [s.ineq prev]) hv.2
      simp only [List.map_cons, qcpStepsValid, qcpRun, cpRun, hineq]
      exact ⟨⟨hval, hih.1⟩, hih.2⟩

/-- Lift any propositional `CPProof cnf` to a `NormalQCPProof (existCNFToQCP cnf)` of identical size. -/
def cpProofToNormalQCP {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    NormalQCPProof (existCNFToQCP cnf) :=
  let hsp := cpStepsToQCPSteps_spec cnf π.steps [] π.valid
  { steps := π.steps.map cpStepToQCPStep
    valid := hsp.1
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_contra := by
      rw [List.length_map, hsp.2]
      exact π.last_contra }

/-- Forget normal-form restriction on a `NormalQCPProof`. -/
def normalQCPToQCP {n : Nat} {F : QCPInstance n} (π : NormalQCPProof F) :
    QCPProof F where
  steps := π.steps
  valid := by
    have hgen : ∀ (prev : List (CPLineq n)) (ss : List (QCPStep n)),
        qcpStepsValid true F prev ss → qcpStepsValid false F prev ss := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro _; trivial
      | cons s rest ih =>
          intro ⟨hs, hrest⟩
          refine ⟨?_, ih _ hrest⟩
          cases s with
          | univRed i u => exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => by cases h⟩
          | _ => exact hs
    exact hgen [] π.steps π.valid
  nonempty := π.nonempty
  last_contra := π.last_contra

/-- Embedding `NormalQCPProof` into `QCPProof` preserves proof size. -/
@[simp] theorem normalQCPToQCP_size {n : Nat} {F : QCPInstance n}
    (π : NormalQCPProof F) : (normalQCPToQCP π).size = π.size := rfl

/-- Conversely, every `QCPProof (existCNFToQCP cnf)` projects back to a propositional `CPProof cnf`
of the exact same size (since `(existCNFToQCP cnf).quant u = .exist` forbids `.univRed`). -/
theorem qcpProof_existCNF_to_cpProof {n : Nat} {cnf : CNF n}
    (π : QCPProof (existCNFToQCP cnf)) :
    ∃ π' : CPProof cnf, π'.size = π.size := by
  have hconv : ∀ (ss : List (QCPStep n)) (prev : List (CPLineq n)),
      qcpStepsValid false (existCNFToQCP cnf) prev ss →
      ∃ ss' : List (CPStep n),
        ss'.length = ss.length ∧
        cpStepsValid cnf prev ss' = true ∧
        cpRun prev ss' = qcpRun prev ss := by
    intro ss
    induction ss with
    | nil => intro prev _; exact ⟨[], rfl, rfl, rfl⟩
    | cons s rest ih =>
        intro prev ⟨hs, hrest⟩
        have hstep : ∃ s' : CPStep n,
            s'.isValid cnf prev = true ∧ s'.ineq prev = s.ineq prev := by
          cases s with
          | axiomNonneg v => exact ⟨.axiomNonneg v, rfl, rfl⟩
          | axiomUpper v => exact ⟨.axiomUpper v, rfl, rfl⟩
          | axiomIneq l =>
              obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp hs
              exact ⟨.axiomClause c, decide_eq_true hc_mem, hc_eq⟩
          | add i j =>
              exact ⟨.add i j, by simp [CPStep.isValid, hs.1, hs.2], rfl⟩
          | scale k i =>
              exact ⟨.scale k i, decide_eq_true hs, rfl⟩
          | div d i =>
              refine ⟨.div d i, ?_, rfl⟩
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, beq_iff_eq]
              exact ⟨⟨hs.1, hs.2.1⟩, fun v _ => hs.2.2 v⟩
          | univRed i u =>
              exfalso
              have hq : (existCNFToQCP cnf).quant u = .univ := hs.2.1
              cases hq
        obtain ⟨s', hs'_val, hs'_ineq⟩ := hstep
        obtain ⟨rest', hlen, hval', hrun'⟩ := ih (prev ++ [s.ineq prev]) hrest
        refine ⟨s' :: rest', by simp [hlen], ?_, ?_⟩
        · simp only [cpStepsValid, hs'_val, hs'_ineq, hval', Bool.and_self]
        · simp only [cpRun, qcpRun, hs'_ineq, hrun']
  obtain ⟨ss', hlen, hval, hrun⟩ := hconv π.steps [] π.valid
  have hne : ss' ≠ [] := fun h => π.nonempty (by
    rw [h, List.length_nil] at hlen; exact List.eq_nil_of_length_eq_zero hlen.symm)
  refine ⟨{
    steps := ss'
    valid := hval
    nonempty := hne
    last_contra := by rw [hlen, hrun]; exact π.last_contra
  }, hlen⟩

/-- Map a propositional `SemCPStep n` directly to a `SemQCPStep n`. -/
def semCPStepToSemQCPStep {n : Nat} : SemCPStep n → SemQCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomIneq l
  | .semInfer i j concl => .semInfer i j concl

private theorem semCPStepsToSemQCP_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (SemCPStep n)) (prev : List (CPLineq n)),
      semCPStepsValid (cnf.map clauseToCPLineq) prev ss →
      semQCPStepsValid true (existCNFToQCP cnf) prev (ss.map semCPStepToSemQCPStep) ∧
      semQCPRun prev (ss.map semCPStepToSemQCPStep) = semCPRun prev ss
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: ss, prev, ⟨hs, hrest⟩ => by
      have hineq : (semCPStepToSemQCPStep s).ineq prev = s.ineq := by
        cases s <;> rfl
      have hval : (semCPStepToSemQCPStep s).Valid true (existCNFToQCP cnf) prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomIneq l => exact hs
        | semInfer i j concl => exact hs
      have hih := semCPStepsToSemQCP_spec cnf ss (prev ++ [s.ineq]) hrest
      simp only [List.map_cons, semQCPStepsValid, semQCPRun, semCPRun, hineq]
      exact ⟨⟨hval, hih.1⟩, hih.2⟩

/-- Lift any propositional `SemCPProof cnf` to a `SemQCPProof (existCNFToQCP cnf)` of identical size. -/
def semCPProofToSemQCP {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) :
    SemQCPProof (existCNFToQCP cnf) :=
  let hsp := semCPStepsToSemQCP_spec cnf π.steps [] π.valid
  { steps := π.steps.map semCPStepToSemQCPStep
    valid := by
      have hgen : ∀ (prev : List (CPLineq n)) (ss : List (SemQCPStep n)),
          semQCPStepsValid true (existCNFToQCP cnf) prev ss →
          semQCPStepsValid false (existCNFToQCP cnf) prev ss := by
        intro prev ss
        induction ss generalizing prev with
        | nil => intro _; trivial
        | cons s rest ih =>
            intro ⟨hs, hr⟩
            refine ⟨?_, ih _ hr⟩
            cases s with
            | univRed i u => exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => by cases h⟩
            | _ => exact hs
      exact hgen [] _ hsp.1
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_contra := by
      rw [List.length_map, hsp.2]
      exact π.last_contra }

/-- Lifting `SemCPProof` to `SemQCPProof` preserves proof size. -/
@[simp] theorem semCPProofToSemQCP_size {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) :
    (semCPProofToSemQCP π).size = π.size :=
  List.length_map _

/-- Transport `QCPInstance` proofs across `existCNFToQCP cnf` and
`pcnfToQCP (embedExistentialCNF cnf)` with zero size change. -/
theorem existCNFToQCP_equiv_pcnfToQCP_embed {n : Nat} (cnf : CNF n) :
    (∀ π : CPProof cnf,
      ∃ qπ : NormalQCPProof (pcnfToQCP (embedExistentialCNF cnf)), qπ.size = π.size) ∧
    (∀ qπ : QCPProof (pcnfToQCP (embedExistentialCNF cnf)),
      ∃ π : CPProof cnf, π.size = qπ.size) ∧
    (∀ πs : SemCPProof cnf,
      ∃ qπs : SemQCPProof (pcnfToQCP (embedExistentialCNF cnf)), qπs.size = πs.size) := by
  let Φ := embedExistentialCNF cnf
  have hlen : Φ.qprefix.length = n := embedExistentialCNF_qprefix_length cnf
  have hF_eq : pcnfToQCP Φ =
      { quant := fun i => (existCNFToQCP cnf).quant (Fin.cast hlen i)
        ineqs := (existCNFToQCP cnf).ineqs.map (castCPLineq hlen.symm) } := by
    dsimp only [pcnfToQCP, existCNFToQCP]
    have hq : (fun i : Fin Φ.qprefix.length => (Φ.qprefix[i.val]'i.isLt).1) =
        fun _ => Quant.exist := by
      funext i; rw [embedExistentialCNF_qprefix_getElem cnf i.val i.isLt]
    have hi : Φ.matrix.map (qclauseToCPLineq Φ) =
        (cnf.map clauseToCPLineq).map (castCPLineq hlen.symm) := by
      dsimp only [Φ, embedExistentialCNF]
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun c _ => qclauseToCPLineq_embedExistential cnf c
    exact congrArg₂ QCPInstance.mk hq hi
  -- Generalize `Φ.qprefix.length` so `subst` eliminates `Fin.cast` cleanly!
  have hcast : ∀ (m : Nat) (hm : m = n) (G : QCPInstance m),
      G = { quant := fun i => (existCNFToQCP cnf).quant (Fin.cast hm i)
            ineqs := (existCNFToQCP cnf).ineqs.map (castCPLineq hm.symm) } →
      (∀ π : CPProof cnf, ∃ qπ : NormalQCPProof G, qπ.size = π.size) ∧
      (∀ qπ : QCPProof G, ∃ π : CPProof cnf, π.size = qπ.size) ∧
      (∀ πs : SemCPProof cnf, ∃ qπs : SemQCPProof G, qπs.size = πs.size) := by
    intro m hm G hG
    subst hm
    have hG' : G = existCNFToQCP cnf := by
      rw [hG]
      have hid : (existCNFToQCP cnf).ineqs.map (castCPLineq rfl) = (existCNFToQCP cnf).ineqs :=
        List.map_id'' castCPLineq_rfl _
      rw [hid]
      rfl
    subst hG'
    exact ⟨fun π => ⟨cpProofToNormalQCP π, List.length_map _⟩,
      fun qπ => qcpProof_existCNF_to_cpProof qπ,
      fun πs => ⟨semCPProofToSemQCP πs, List.length_map _⟩⟩
  exact hcast Φ.qprefix.length hlen (pcnfToQCP Φ) hF_eq

private theorem intSum_eq_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  calc intSum xs f = intSum xs (fun _ => (0 : Int)) := intSum_congr h
    _ = 0 := by rw [intSum_const, Int.mul_zero]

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

/-! ## Section 2: Monotone Real Feasible Interpolation for `semCP+∀red` & `CP+∀red`
    (BCMS Definition 11, Theorems 12, 13, & 22) -/

/-- Enumerate all `2 ^ m` Boolean assignments on `Fin m`. -/
private def allAssigns : (m : Nat) → List (Assignment m)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      (allAssigns m).flatMap fun a =>
        [fun i => if h : i.val < m then a ⟨i.val, h⟩ else false,
         fun i => if h : i.val < m then a ⟨i.val, h⟩ else true]

private theorem mem_allAssigns : ∀ {m : Nat} (a : Assignment m), a ∈ allAssigns m
  | 0, a => by
      dsimp only [allAssigns]
      have heq : a = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      rw [heq]; exact List.mem_singleton_self _
  | m + 1, a => by
      dsimp only [allAssigns]
      rw [List.mem_flatMap]
      let a0 : Assignment m := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      refine ⟨a0, mem_allAssigns a0, ?_⟩
      cases hb : a ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
          apply List.mem_cons.mpr; left
          funext i
          by_cases h : i.val < m
          · simp [h, a0]
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
            subst hi; simp [hb]
      | true =>
          apply List.mem_cons.mpr; right; apply List.mem_singleton.mpr
          funext i
          by_cases h : i.val < m
          · simp [h, a0]
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
            subst hi; simp [hb]

/-- Embed shared outermost existential `p`-variable index `k : Fin nP` into `Fin (nP + m)`. -/
def splitPVar (nP m : Nat) (k : Fin nP) : Fin (nP + m) :=
  ⟨k.val, by omega⟩

/-- Embed private (`q` or `r`) variable index `j : Fin m` into `Fin (nP + m)`. -/
def splitPrivVar (nP m : Nat) (j : Fin m) : Fin (nP + m) :=
  ⟨nP + j.val, by omega⟩

/-- Combine an assignment `a : Assignment nP` to shared `p`-variables with an assignment
`y : Assignment m` to private variables into `Assignment (nP + m)`. -/
def joinPPriv {nP m : Nat} (a : Assignment nP) (y : Assignment m) : Assignment (nP + m) :=
  fun v => if h : v.val < nP then a ⟨v.val, h⟩ else y ⟨v.val - nP, by omega⟩

/-- `joinPPriv a y` evaluates to `a k` on shared `p`-variable `splitPVar nP m k`. -/
@[simp] theorem joinPPriv_pVar {nP m : Nat} (a : Assignment nP) (y : Assignment m) (k : Fin nP) :
    joinPPriv a y (splitPVar nP m k) = a k := by
  simp [joinPPriv, splitPVar, k.isLt]

/-- `joinPPriv a y` evaluates to `y j` on private variable `splitPrivVar nP m j`. -/
@[simp] theorem joinPPriv_privVar {nP m : Nat} (a : Assignment nP) (y : Assignment m) (j : Fin m) :
    joinPPriv a y (splitPrivVar nP m j) = y j := by
  have hnot : ¬(nP + j.val < nP) := by omega
  have hsub : (⟨nP + j.val - nP, by omega⟩ : Fin m) = j := Fin.ext (by simp)
  dsimp only [joinPPriv, splitPrivVar]
  simp only [hnot, ↓reduceDIte, hsub]

/-- Split quantified linear inequality system `∃ p_1 ... p_{nP} Q_1 v_1 ... Q_m v_m. [A(p, q) ∧ B(p, r)]`
(BCMS Definition 11 & Theorem 13):
- `0 .. nP - 1` are outermost existential shared `p`-variables;
- `nP .. nP + m - 1` are private variables with quantifier prefix `privQuant` and side partition
  `isRight` (`false` = left/`A`/`q`-variables, `true` = right/`B`/`r`-variables);
- `ineqsA` has zero coefficients on right (`r`) variables, and `ineqsB` has zero coefficients on
  left (`q`) variables. -/
structure SplitQCPInstance (nP m : Nat) where
  -- Quantifier (`exist` or `univ`) of each private variable in prefix order.
  privQuant : Fin m → Quant
  -- Partition of private variables into left (`false`, `q`) and right (`true`, `r`).
  isRight : Fin m → Bool
  -- Left (`A`) linear inequalities over `(p, q)`.
  ineqsA : List (CPLineq (nP + m))
  -- Right (`B`) linear inequalities over `(p, r)`.
  ineqsB : List (CPLineq (nP + m))
  -- `ineqsA` does not mention right (`r`) private variables.
  wf_A : ∀ l ∈ ineqsA, ∀ j : Fin m, isRight j = true → l.coeffs (splitPrivVar nP m j) = 0
  -- `ineqsB` does not mention left (`q`) private variables.
  wf_B : ∀ l ∈ ineqsB, ∀ j : Fin m, isRight j = false → l.coeffs (splitPrivVar nP m j) = 0

/-- Underlying combined `QCPInstance (nP + m)` of a `SplitQCPInstance nP m`. -/
def SplitQCPInstance.toQCP {nP m : Nat} (S : SplitQCPInstance nP m) : QCPInstance (nP + m) where
  quant := fun v => if h : v.val < nP then .exist else S.privQuant ⟨v.val - nP, by omega⟩
  ineqs := S.ineqsA ++ S.ineqsB

/-- Monotonicity condition `pNonnegInA` (BCMS Theorem 13): all `p`-coefficients in `ineqsA` are `≥ 0`. -/
def SplitQCPInstance.pNonnegInA {nP m : Nat} (S : SplitQCPInstance nP m) : Prop :=
  ∀ l ∈ S.ineqsA, ∀ k : Fin nP, 0 ≤ l.coeffs (splitPVar nP m k)

/-- Monotonicity condition `pNonposInB` (BCMS Theorem 13): all `p`-coefficients in `ineqsB` are `≤ 0`. -/
def SplitQCPInstance.pNonposInB {nP m : Nat} (S : SplitQCPInstance nP m) : Prop :=
  ∀ l ∈ S.ineqsB, ∀ k : Fin nP, l.coeffs (splitPVar nP m k) ≤ 0

/-- Contribution of shared `p`-variables to `l.lhs`. -/
def lhsP {nP m : Nat} (l : CPLineq (nP + m)) (a : Assignment nP) : Int :=
  intSum (List.finRange nP) (fun k => if a k then l.coeffs (splitPVar nP m k) else 0)

/-- Contribution of left (`q`) private variables to `l.lhs`. -/
def lhsQ {nP m : Nat} (S : SplitQCPInstance nP m) (l : CPLineq (nP + m)) (y : Assignment m) : Int :=
  intSum (List.finRange m) (fun j =>
    if !S.isRight j && y j then l.coeffs (splitPrivVar nP m j) else 0)

/-- Contribution of right (`r`) private variables to `l.lhs`. -/
def lhsR {nP m : Nat} (S : SplitQCPInstance nP m) (l : CPLineq (nP + m)) (z : Assignment m) : Int :=
  intSum (List.finRange m) (fun j =>
    if S.isRight j && z j then l.coeffs (splitPrivVar nP m j) else 0)

/-- Merge a left (`q`) assignment `y` and a right (`r`) assignment `z` along `S.isRight`. -/
def mergeQR {nP m : Nat} (S : SplitQCPInstance nP m) (y z : Assignment m) : Assignment m :=
  fun j => if S.isRight j then z j else y j

/-- `lhsQ` depends only on the left (`q`) component `y` of `mergeQR S y z`. -/
theorem lhsQ_mergeQR {nP m : Nat} (S : SplitQCPInstance nP m) (l : CPLineq (nP + m))
    (y z : Assignment m) : lhsQ S l (mergeQR S y z) = lhsQ S l y := by
  dsimp only [lhsQ, mergeQR]
  refine intSum_congr fun j _ => ?_
  by_cases h : S.isRight j = true <;> simp [h]

/-- `lhsR` depends only on the right (`r`) component `z` of `mergeQR S y z`. -/
theorem lhsR_mergeQR {nP m : Nat} (S : SplitQCPInstance nP m) (l : CPLineq (nP + m))
    (y z : Assignment m) : lhsR S l (mergeQR S y z) = lhsR S l z := by
  dsimp only [lhsR, mergeQR]
  refine intSum_congr fun j _ => ?_
  by_cases h : S.isRight j = true <;> simp [h]

private theorem intSum_finRange_add_split :
    ∀ (a b c : Nat) (_h : a + b = c) (f : Fin c → Int),
      intSum (List.finRange c) f =
        intSum (List.finRange a) (fun i => f ⟨i.val, by omega⟩) +
        intSum (List.finRange b) (fun j => f ⟨a + j.val, by omega⟩)
  | 0, b, c, h, f => by
      rw [Nat.zero_add] at h; subst h
      have h0 : intSum (List.finRange 0) (fun i => f ⟨i.val, by omega⟩) = 0 := rfl
      rw [h0, Int.zero_add]
      exact intSum_congr fun j _ => congrArg f (Fin.ext (by simp))
  | a + 1, b, c, h, f => by
      have hc : c = (a + b) + 1 := by omega
      subst hc
      rw [List.finRange_succ, intSum_cons, intSum_map,
        List.finRange_succ, intSum_cons, intSum_map]
      have hih := intSum_finRange_add_split a b (a + b) rfl (fun x => f x.succ)
      have h1 : intSum (List.finRange a) (fun i => f ⟨(i.succ : Fin (a + 1)).val, by omega⟩) =
          intSum (List.finRange a) (fun i => f (⟨i.val, by omega⟩ : Fin (a + b)).succ) :=
        intSum_congr fun _ _ => rfl
      have h2 : intSum (List.finRange b) (fun j => f ⟨(a + 1) + j.val, by omega⟩) =
          intSum (List.finRange b) (fun j => f (⟨a + j.val, by omega⟩ : Fin (a + b)).succ) :=
        intSum_congr fun j _ => congrArg f (Fin.ext (by simp [Fin.succ]; omega))
      have hf0 : f ⟨(0 : Fin (a + 1)).val, by omega⟩ = f 0 := rfl
      rw [h1, h2, hih, hf0]
      omega

/-- Exact 3-way decomposition `l.lhs (joinPPriv a w) = lhsP l a + lhsQ S l w + lhsR S l w`. -/
theorem lhs_joinPPriv_eq {nP m : Nat} (S : SplitQCPInstance nP m) (l : CPLineq (nP + m))
    (a : Assignment nP) (w : Assignment m) :
    l.lhs (joinPPriv a w) = lhsP l a + lhsQ S l w + lhsR S l w := by
  dsimp only [CPLineq.lhs]
  rw [intSum_finRange_add_split nP m (nP + m) rfl]
  have hP : intSum (List.finRange nP)
      (fun k => if joinPPriv a w ⟨k.val, by omega⟩ then l.coeffs ⟨k.val, by omega⟩ else 0) =
      lhsP l a := by
    dsimp only [lhsP]
    refine intSum_congr fun k _ => ?_
    change (if joinPPriv a w (splitPVar nP m k) then l.coeffs (splitPVar nP m k) else 0) = _
    rw [joinPPriv_pVar]
  have hQR : intSum (List.finRange m)
      (fun j => if joinPPriv a w ⟨nP + j.val, by omega⟩ then l.coeffs ⟨nP + j.val, by omega⟩ else 0) =
      lhsQ S l w + lhsR S l w := by
    dsimp only [lhsQ, lhsR]
    rw [← intSum_add]
    refine intSum_congr fun j _ => ?_
    change (if joinPPriv a w (splitPrivVar nP m j) then l.coeffs (splitPrivVar nP m j) else 0) = _
    rw [joinPPriv_privVar]
    cases S.isRight j <;> cases w j <;> simp
  rw [hP, hQR, Int.add_assoc]

/-- Left sub-QBF `Q q. A(a, q)` obtained by specializing `p := a` (with inactive `r`-slots bound
existentially with zero coefficients). -/
def SplitQCPInstance.leftQCP {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) : QCPInstance m where
  quant := fun j => if S.isRight j then .exist else S.privQuant j
  ineqs := S.ineqsA.map fun l =>
    { coeffs := fun j => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
      rhs := l.rhs - lhsP l a }

/-- Right sub-QBF `Q r. B(a, r)` obtained by specializing `p := a` (with inactive `q`-slots bound
existentially with zero coefficients). -/
def SplitQCPInstance.rightQCP {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) : QCPInstance m where
  quant := fun j => if S.isRight j then S.privQuant j else .exist
  ineqs := S.ineqsB.map fun l =>
    { coeffs := fun j => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
      rhs := l.rhs - lhsP l a }

/-- Matrix satisfaction characterization for `(S.leftQCP a).ineqs` in terms of `lhsP` and `lhsQ`. -/
theorem evalCPLineqList_leftQCP_iff {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) (y : Assignment m) :
    evalCPLineqList (S.leftQCP a).ineqs y = true ↔
      ∀ l ∈ S.ineqsA, l.rhs - lhsP l a ≤ lhsQ S l y := by
  rw [evalCPLineqList_eq_true_iff]
  constructor
  · intro hall l hl
    have hm : ({ coeffs := fun j => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
                 rhs := l.rhs - lhsP l a } : CPLineq m) ∈ (S.leftQCP a).ineqs :=
      List.mem_map_of_mem hl
    have hev := (CPLineq.eval_eq_true_iff _ y).mp (hall _ hm)
    have hlhs : ({ coeffs := fun j => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
                   rhs := l.rhs - lhsP l a } : CPLineq m).lhs y = lhsQ S l y := by
      dsimp only [CPLineq.lhs, lhsQ]
      refine intSum_congr fun j _ => ?_
      cases S.isRight j <;> cases y j <;> simp
    rwa [hlhs] at hev
  · intro hall l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    rw [CPLineq.eval_eq_true_iff]
    have hlhs : ({ coeffs := fun j => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
                   rhs := l.rhs - lhsP l a } : CPLineq m).lhs y = lhsQ S l y := by
      dsimp only [CPLineq.lhs, lhsQ]
      refine intSum_congr fun j _ => ?_
      cases S.isRight j <;> cases y j <;> simp
    rw [hlhs]
    exact hall l hl

/-- Matrix satisfaction characterization for `(S.rightQCP a).ineqs` in terms of `lhsP` and `lhsR`. -/
theorem evalCPLineqList_rightQCP_iff {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) (z : Assignment m) :
    evalCPLineqList (S.rightQCP a).ineqs z = true ↔
      ∀ l ∈ S.ineqsB, l.rhs - lhsP l a ≤ lhsR S l z := by
  rw [evalCPLineqList_eq_true_iff]
  constructor
  · intro hall l hl
    have hm : ({ coeffs := fun j => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
                 rhs := l.rhs - lhsP l a } : CPLineq m) ∈ (S.rightQCP a).ineqs :=
      List.mem_map_of_mem hl
    have hev := (CPLineq.eval_eq_true_iff _ z).mp (hall _ hm)
    have hlhs : ({ coeffs := fun j => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
                   rhs := l.rhs - lhsP l a } : CPLineq m).lhs z = lhsR S l z := by
      dsimp only [CPLineq.lhs, lhsR]
      refine intSum_congr fun j _ => ?_
      cases S.isRight j <;> cases z j <;> simp
    rwa [hlhs] at hev
  · intro hall l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    rw [CPLineq.eval_eq_true_iff]
    have hlhs : ({ coeffs := fun j => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
                   rhs := l.rhs - lhsP l a } : CPLineq m).lhs z = lhsR S l z := by
      dsimp only [CPLineq.lhs, lhsR]
      refine intSum_congr fun j _ => ?_
      cases S.isRight j <;> cases z j <;> simp
    rw [hlhs]
    exact hall l hl

/-! ### Canonical Winning Existential Strategy `winPlay` for True `QCPInstance`s -/

/-- Canonical winning existential play for `G : QCPInstance m` against universal play `α`: at each
existential step `k`, selects `true` if `G.evalAux (k + 1) (updateAssign cur v true) = true` and
`false` otherwise; at each universal step `k`, follows `α v`. -/
def qcpWinPlayAux {m : Nat} (G : QCPInstance m) (k : Nat) (cur α : Assignment m) : Assignment m :=
  if hk : k < m then
    let v : Fin m := ⟨k, hk⟩
    match G.quant v with
    | .exist =>
        let b := G.evalAux (k + 1) (BCMS16QBFExtendedCPForallRed.updateAssign cur v true)
        qcpWinPlayAux G (k + 1) (BCMS16QBFExtendedCPForallRed.updateAssign cur v b) α
    | .univ =>
        qcpWinPlayAux G (k + 1) (BCMS16QBFExtendedCPForallRed.updateAssign cur v (α v)) α
  else
    cur
termination_by m - k

/-- Full canonical existential play starting from `k = 0`. -/
def qcpWinPlay {m : Nat} (G : QCPInstance m) (α : Assignment m) : Assignment m :=
  qcpWinPlayAux G 0 (fun _ => false) α

private theorem qcpWinPlayAux_preserves_lt {m : Nat} (G : QCPInstance m) :
    ∀ (rem k : Nat), k + rem = m → ∀ (cur α : Assignment m) (i : Fin m),
      i.val < k → qcpWinPlayAux G k cur α i = cur i
  | 0, k, hk, cur, α, i, _ => by
      have hnot : ¬(k < m) := by omega
      unfold qcpWinPlayAux
      simp [hnot]
  | r + 1, k, hk, cur, α, i, hi_lt => by
      have hk_lt : k < m := by omega
      have hne : i ≠ ⟨k, hk_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      unfold qcpWinPlayAux
      simp only [hk_lt, ↓reduceDIte]
      cases G.quant ⟨k, hk_lt⟩ with
      | exist =>
          dsimp only
          rw [qcpWinPlayAux_preserves_lt G r (k + 1) (by omega) _ α i (by omega)]
          simp [BCMS16QBFExtendedCPForallRed.updateAssign, hne]
      | univ =>
          dsimp only
          rw [qcpWinPlayAux_preserves_lt G r (k + 1) (by omega) _ α i (by omega)]
          simp [BCMS16QBFExtendedCPForallRed.updateAssign, hne]

private theorem qcpWinPlayAux_univ_eq {m : Nat} (G : QCPInstance m) :
    ∀ (rem k : Nat), k + rem = m → ∀ (cur α : Assignment m) (u : Fin m),
      k ≤ u.val → G.quant u = .univ → qcpWinPlayAux G k cur α u = α u
  | 0, k, hk, _, _, u, hku, _ => False.elim (by have := u.isLt; omega)
  | r + 1, k, hk, cur, α, u, hku, hqu => by
      have hk_lt : k < m := by omega
      unfold qcpWinPlayAux
      simp only [hk_lt, ↓reduceDIte]
      by_cases heq : u.val = k
      · have huf : u = ⟨k, hk_lt⟩ := Fin.ext heq
        subst huf
        rw [hqu]
        dsimp only
        rw [qcpWinPlayAux_preserves_lt G r (k + 1) (by omega) _ α ⟨k, hk_lt⟩ (Nat.lt_succ_self _)]
        simp [BCMS16QBFExtendedCPForallRed.updateAssign]
      · have hgt : k + 1 ≤ u.val := by omega
        cases G.quant ⟨k, hk_lt⟩ with
        | exist => exact qcpWinPlayAux_univ_eq G r (k + 1) (by omega) _ α u hgt hqu
        | univ => exact qcpWinPlayAux_univ_eq G r (k + 1) (by omega) _ α u hgt hqu

private theorem qcpWinPlayAux_sound {m : Nat} (G : QCPInstance m) :
    ∀ (rem k : Nat), k + rem = m → ∀ (cur α : Assignment m),
      G.evalAux k cur = true → evalCPLineqList G.ineqs (qcpWinPlayAux G k cur α) = true
  | 0, k, hk, cur, α, hev => by
      have hnot : ¬(k < m) := by omega
      unfold qcpWinPlayAux
      unfold QCPInstance.evalAux at hev
      simp only [hnot, ↓reduceDIte] at hev ⊢
      exact hev
  | r + 1, k, hk, cur, α, hev => by
      have hk_lt : k < m := by omega
      unfold qcpWinPlayAux
      unfold QCPInstance.evalAux at hev
      simp only [hk_lt, ↓reduceDIte] at hev ⊢
      cases hq : G.quant ⟨k, hk_lt⟩ with
      | exist =>
          rw [hq] at hev
          dsimp only at hev ⊢
          rw [Bool.or_eq_true] at hev
          cases htrue : G.evalAux (k + 1)
              (BCMS16QBFExtendedCPForallRed.updateAssign cur ⟨k, hk_lt⟩ true) with
          | true =>
              exact qcpWinPlayAux_sound G r (k + 1) (by omega) _ α htrue
          | false =>
              rcases hev with hfalse | ht
              · exact qcpWinPlayAux_sound G r (k + 1) (by omega) _ α hfalse
              · rw [htrue] at ht; cases ht
      | univ =>
          rw [hq] at hev
          dsimp only at hev ⊢
          rw [Bool.and_eq_true] at hev
          cases hα : α ⟨k, hk_lt⟩ with
          | false => exact qcpWinPlayAux_sound G r (k + 1) (by omega) _ α hev.1
          | true => exact qcpWinPlayAux_sound G r (k + 1) (by omega) _ α hev.2

private theorem qcpWinPlayAux_prefix_congr {m : Nat} (G : QCPInstance m) :
    ∀ (steps k : Nat) (_h : k + steps ≤ m) (cur α₁ α₂ : Assignment m),
      (∀ j : Fin m, k ≤ j.val → j.val < k + steps → G.quant j = .univ → α₁ j = α₂ j) →
      ∀ i : Fin m, i.val < k + steps →
        qcpWinPlayAux G k cur α₁ i = qcpWinPlayAux G k cur α₂ i
  | 0, k, h, cur, α₁, α₂, _, i, hi => by
      have hi' : i.val < k := by omega
      rw [qcpWinPlayAux_preserves_lt G (m - k) k (by omega) cur α₁ i hi',
        qcpWinPlayAux_preserves_lt G (m - k) k (by omega) cur α₂ i hi']
  | s + 1, k, h, cur, α₁, α₂, hagree, i, hi => by
      have hk_lt : k < m := by omega
      unfold qcpWinPlayAux
      simp only [hk_lt, ↓reduceDIte]
      cases hq : G.quant ⟨k, hk_lt⟩ with
      | exist =>
          dsimp only
          exact qcpWinPlayAux_prefix_congr G s (k + 1) (by omega) _ α₁ α₂
            (fun j hj1 hj2 hqj => hagree j (by omega) (by omega) hqj) i (by omega)
      | univ =>
          dsimp only
          have heq_k : α₁ ⟨k, hk_lt⟩ = α₂ ⟨k, hk_lt⟩ :=
            hagree ⟨k, hk_lt⟩ (by dsimp; omega) (by dsimp; omega) hq
          rw [heq_k]
          exact qcpWinPlayAux_prefix_congr G s (k + 1) (by omega) _ α₁ α₂
            (fun j hj1 hj2 hqj => hagree j (by omega) (by omega) hqj) i (by omega)

/-- Whenever `G.eval = true`, `qcpWinPlay G α` satisfies `G.ineqs` against every universal play `α`. -/
theorem qcpWinPlay_sound {m : Nat} {G : QCPInstance m} (hG : G.eval = true)
    (α : Assignment m) : evalCPLineqList G.ineqs (qcpWinPlay G α) = true :=
  qcpWinPlayAux_sound G m 0 (Nat.zero_add m) (fun _ => false) α hG

/-- `qcpWinPlay G α` agrees with `α` on every universal variable `u`. -/
theorem qcpWinPlay_univ {m : Nat} (G : QCPInstance m) (α : Assignment m)
    {u : Fin m} (hu : G.quant u = .univ) : qcpWinPlay G α u = α u :=
  qcpWinPlayAux_univ_eq G m 0 (Nat.zero_add m) (fun _ => false) α u (Nat.zero_le _) hu

/-- Updating universal play `α` at universal variable `u` preserves `qcpWinPlay G` on all preceding
variables `j < u` and on all other universal variables `j ≠ u`. -/
theorem qcpWinPlay_update_univ_agree {m : Nat} (G : QCPInstance m) (α : Assignment m)
    {u : Fin m} (hu : G.quant u = .univ) (b : Bool) {j : Fin m}
    (hj : j.val < u.val ∨ (G.quant j = .univ ∧ j ≠ u)) :
    qcpWinPlay G (BCMS16QBFExtendedCPForallRed.updateAssign α u b) j = qcpWinPlay G α j := by
  rcases hj with hlt | ⟨hqj, hne⟩
  · exact qcpWinPlayAux_prefix_congr G u.val 0 (by have := u.isLt; omega) (fun _ => false)
      (BCMS16QBFExtendedCPForallRed.updateAssign α u b) α
      (fun w _ hw _ => by
        have hwu : w ≠ u := fun h => by subst h; omega
        simp [BCMS16QBFExtendedCPForallRed.updateAssign, hwu])
      j (by omega)
  · rw [qcpWinPlay_univ G _ hqj, qcpWinPlay_univ G _ hqj]
    simp [BCMS16QBFExtendedCPForallRed.updateAssign, hne]

/-! ### Monotone Real Interpolant Gate Construction for `SemQCPProof` -/

private def foldlMaxRatQ {m : Nat} (f₁ f₂ ft : Assignment m → Int) (M_inf : Int)
    (u₁ u₂ : ℚ) : ℚ :=
  (allAssigns m).foldl
    (fun best y =>
      if decide ((-((f₁ y : Int) : ℚ)) ≤ u₁) && decide ((-((f₂ y : Int) : ℚ)) ≤ u₂) then
        max best (-((ft y : Int) : ℚ))
      else best)
    (-((M_inf : Int) : ℚ))

private theorem foldlMaxRatQ_mono {m : Nat} (f₁ f₂ ft : Assignment m → Int) (M_inf : Int)
    {u₁ u₁' u₂ u₂' : ℚ} (h1 : u₁ ≤ u₁') (h2 : u₂ ≤ u₂') :
    foldlMaxRatQ f₁ f₂ ft M_inf u₁ u₂ ≤ foldlMaxRatQ f₁ f₂ ft M_inf u₁' u₂' := by
  suffices hgen : ∀ (xs : List (Assignment m)) (b₁ b₂ : ℚ), b₁ ≤ b₂ →
      xs.foldl (fun best y =>
        if decide ((-((f₁ y : Int) : ℚ)) ≤ u₁) && decide ((-((f₂ y : Int) : ℚ)) ≤ u₂) then
          max best (-((ft y : Int) : ℚ))
        else best) b₁ ≤
      xs.foldl (fun best y =>
        if decide ((-((f₁ y : Int) : ℚ)) ≤ u₁') && decide ((-((f₂ y : Int) : ℚ)) ≤ u₂') then
          max best (-((ft y : Int) : ℚ))
        else best) b₂ from
    hgen (allAssigns m) (-((M_inf : Int) : ℚ)) (-((M_inf : Int) : ℚ)) (le_refl _)
  intro xs
  induction xs with
  | nil => intro b₁ b₂ hb; exact hb
  | cons y rest ih =>
      intro b₁ b₂ hb
      simp only [List.foldl_cons]
      apply ih
      by_cases h1y : -((f₁ y : Int) : ℚ) ≤ u₁ <;> by_cases h2y : -((f₂ y : Int) : ℚ) ≤ u₂
      · have h1y' : -((f₁ y : Int) : ℚ) ≤ u₁' := le_trans h1y h1
        have h2y' : -((f₂ y : Int) : ℚ) ≤ u₂' := le_trans h2y h2
        simp only [h1y, h2y, h1y', h2y', decide_true, Bool.and_self, ↓reduceIte]
        exact max_le_max hb (le_refl _)
      · simp only [h1y, h2y, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb
      · simp only [h1y, h2y, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb
      · simp only [h1y, h2y, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb

private def foldlMaxIntQ {m : Nat} (f₁ f₂ ft : Assignment m → Int) (M_inf : Int)
    (c₁ c₂ : Int) : Int :=
  (allAssigns m).foldl
    (fun best y => if decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂) then max best (-ft y) else best)
    (-M_inf)

private theorem foldlMaxRatQ_eq_cast {m : Nat} (f₁ f₂ ft : Assignment m → Int)
    (M_inf c₁ c₂ : Int) :
    foldlMaxRatQ f₁ f₂ ft M_inf (c₁ : ℚ) (c₂ : ℚ) =
      ((foldlMaxIntQ f₁ f₂ ft M_inf c₁ c₂ : Int) : ℚ) := by
  suffices hgen : ∀ (xs : List (Assignment m)) (b : Int),
      xs.foldl (fun best y =>
        if decide ((-((f₁ y : Int) : ℚ)) ≤ (c₁ : ℚ)) &&
           decide ((-((f₂ y : Int) : ℚ)) ≤ (c₂ : ℚ)) then
          max best (-((ft y : Int) : ℚ))
        else best) (b : ℚ) =
      ((xs.foldl (fun best y =>
        if decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂) then max best (-ft y) else best) b : Int) : ℚ) by
    simpa only [Int.cast_neg, foldlMaxRatQ, foldlMaxIntQ] using hgen (allAssigns m) (-M_inf)
  intro xs
  induction xs with
  | nil => intro b; rfl
  | cons y rest ih =>
      intro b
      simp only [List.foldl_cons]
      have hd1 : decide ((-((f₁ y : Int) : ℚ)) ≤ (c₁ : ℚ)) = decide (-f₁ y ≤ c₁) := by
        by_cases h : -f₁ y ≤ c₁
        · have hq : (-((f₁ y : Int) : ℚ)) ≤ (c₁ : ℚ) := by exact_mod_cast h
          rw [decide_eq_true h, decide_eq_true hq]
        · have hqf : ¬((-((f₁ y : Int) : ℚ)) ≤ (c₁ : ℚ)) := by exact_mod_cast h
          rw [decide_eq_false h, decide_eq_false hqf]
      have hd2 : decide ((-((f₂ y : Int) : ℚ)) ≤ (c₂ : ℚ)) = decide (-f₂ y ≤ c₂) := by
        by_cases h : -f₂ y ≤ c₂
        · have hq : (-((f₂ y : Int) : ℚ)) ≤ (c₂ : ℚ) := by exact_mod_cast h
          rw [decide_eq_true h, decide_eq_true hq]
        · have hqf : ¬((-((f₂ y : Int) : ℚ)) ≤ (c₂ : ℚ)) := by exact_mod_cast h
          rw [decide_eq_false h, decide_eq_false hqf]
      rw [hd1, hd2]
      split_ifs
      · have hmx : max (b : ℚ) (-((ft y : Int) : ℚ)) = ((max b (-ft y) : Int) : ℚ) := by
          exact_mod_cast rfl
        rw [hmx, ih]
      · exact ih b

private theorem foldlMaxIntQ_le_of_mem {m : Nat} (f₁ f₂ ft : Assignment m → Int) (M_inf : Int)
    (c₁ c₂ : Int) (y : Assignment m) (h1 : -f₁ y ≤ c₁) (h2 : -f₂ y ≤ c₂) :
    -ft y ≤ foldlMaxIntQ f₁ f₂ ft M_inf c₁ c₂ := by
  have hy := mem_allAssigns y
  have hmono : ∀ (zs : List (Assignment m)) (b' : Int), b' ≤ zs.foldl (fun best z =>
      if decide (-f₁ z ≤ c₁) && decide (-f₂ z ≤ c₂) then max best (-ft z) else best) b' := by
    intro zs
    induction zs with
    | nil => intro b'; exact le_refl _
    | cons w ws ihw =>
        intro b'; simp only [List.foldl_cons]
        split_ifs
        · exact le_trans (le_max_left _ _) (ihw _)
        · exact ihw _
  suffices hgen : ∀ (xs : List (Assignment m)) (b : Int),
      y ∈ xs → -ft y ≤ xs.foldl (fun best w =>
        if decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂) then max best (-ft w) else best) b ∧
      b ≤ xs.foldl (fun best w =>
        if decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂) then max best (-ft w) else best) b from
    (hgen (allAssigns m) (-M_inf) hy).1
  intro xs
  induction xs with
  | nil => intro b hm; cases hm
  | cons w ws ih =>
      intro b hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · have hg : (decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hg, ↓reduceIte]
        exact ⟨le_trans (le_max_right _ _) (hmono ws _), le_trans (le_max_left _ _) (hmono ws _)⟩
      · by_cases hg : (decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂)) = true
        · obtain ⟨ih1, ih2⟩ := ih (max b (-ft w)) hrest
          simp only [hg, ↓reduceIte]
          exact ⟨ih1, le_trans (le_max_left _ _) ih2⟩
        · have hgf : (decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂)) = false :=
            Bool.eq_false_iff.mpr hg
          obtain ⟨ih1, ih2⟩ := ih b hrest
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih1, ih2⟩

private theorem foldlMaxIntQ_cases {m : Nat} (f₁ f₂ ft : Assignment m → Int) (M_inf : Int)
    (c₁ c₂ : Int) :
    foldlMaxIntQ f₁ f₂ ft M_inf c₁ c₂ = -M_inf ∨
    ∃ y : Assignment m, -f₁ y ≤ c₁ ∧ -f₂ y ≤ c₂ ∧ foldlMaxIntQ f₁ f₂ ft M_inf c₁ c₂ = -ft y := by
  suffices hgen : ∀ (xs : List (Assignment m)) (b : Int),
      (b = -M_inf ∨ ∃ y : Assignment m, -f₁ y ≤ c₁ ∧ -f₂ y ≤ c₂ ∧ b = -ft y) →
      let res := xs.foldl (fun best w =>
        if decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂) then max best (-ft w) else best) b
      res = -M_inf ∨ ∃ y : Assignment m, -f₁ y ≤ c₁ ∧ -f₂ y ≤ c₂ ∧ res = -ft y from
    hgen (allAssigns m) (-M_inf) (Or.inl rfl)
  intro xs
  induction xs with
  | nil => intro b hb; exact hb
  | cons w ws ih =>
      intro b hb; simp only [List.foldl_cons]; apply ih
      by_cases hg : (decide (-f₁ w ≤ c₁) && decide (-f₂ w ≤ c₂)) = true
      · simp only [hg, ↓reduceIte]
        have hg' := Bool.and_eq_true_iff.mp hg
        by_cases hle : b ≤ -ft w
        · rw [max_eq_right hle]
          exact Or.inr ⟨w, of_decide_eq_true hg'.1, of_decide_eq_true hg'.2, rfl⟩
        · rw [max_eq_left (Int.le_of_not_le hle)]; exact hb
      · have hgf := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]; exact hb

private def foldlMinIntR {m : Nat} (g₁ g₂ gt : Assignment m → Int) (M_inf : Int)
    (d₁ d₂ : Int) : Int :=
  (allAssigns m).foldl
    (fun best z => if decide (d₁ ≤ g₁ z) && decide (d₂ ≤ g₂ z) then min best (gt z) else best)
    M_inf

private theorem foldlMinIntR_le_of_mem {m : Nat} (g₁ g₂ gt : Assignment m → Int) (M_inf : Int)
    (d₁ d₂ : Int) (z : Assignment m) (h1 : d₁ ≤ g₁ z) (h2 : d₂ ≤ g₂ z) :
    foldlMinIntR g₁ g₂ gt M_inf d₁ d₂ ≤ gt z := by
  have hz := mem_allAssigns z
  have hmono : ∀ (zs : List (Assignment m)) (b' : Int), zs.foldl (fun best w =>
      if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b' ≤ b' := by
    intro zs
    induction zs with
    | nil => intro b'; exact le_refl _
    | cons w ws ihw =>
        intro b'; simp only [List.foldl_cons]
        split_ifs
        · exact le_trans (ihw _) (min_le_left _ _)
        · exact ihw _
  suffices hgen : ∀ (ys : List (Assignment m)) (b : Int),
      z ∈ ys →
      ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b ≤ gt z ∧
      ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b ≤ b from
    (hgen (allAssigns m) M_inf hz).1
  intro ys
  induction ys with
  | nil => intro b hm; cases hm
  | cons w ws ih =>
      intro b hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · have hg : (decide (d₁ ≤ g₁ z) && decide (d₂ ≤ g₂ z)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hg, ↓reduceIte]
        exact ⟨le_trans (hmono ws _) (min_le_right _ _), le_trans (hmono ws _) (min_le_left _ _)⟩
      · by_cases hg : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = true
        · obtain ⟨ih1, ih2⟩ := ih (min b (gt w)) hrest
          simp only [hg, ↓reduceIte]
          exact ⟨ih1, le_trans ih2 (min_le_left _ _)⟩
        · have hgf := Bool.eq_false_iff.mpr hg
          obtain ⟨ih1, ih2⟩ := ih b hrest
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih1, ih2⟩

private theorem foldlMinIntR_cases {m : Nat} (g₁ g₂ gt : Assignment m → Int) (M_inf : Int)
    (d₁ d₂ : Int) :
    foldlMinIntR g₁ g₂ gt M_inf d₁ d₂ = M_inf ∨
    ∃ z : Assignment m, d₁ ≤ g₁ z ∧ d₂ ≤ g₂ z ∧ foldlMinIntR g₁ g₂ gt M_inf d₁ d₂ = gt z := by
  suffices hgen : ∀ (ys : List (Assignment m)) (b : Int),
      (b = M_inf ∨ ∃ z : Assignment m, d₁ ≤ g₁ z ∧ d₂ ≤ g₂ z ∧ b = gt z) →
      let res := ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b
      res = M_inf ∨ ∃ z : Assignment m, d₁ ≤ g₁ z ∧ d₂ ≤ g₂ z ∧ res = gt z from
    hgen (allAssigns m) M_inf (Or.inl rfl)
  intro ys
  induction ys with
  | nil => intro b hb; exact hb
  | cons w ws ih =>
      intro b hb; simp only [List.foldl_cons]; apply ih
      by_cases hg : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = true
      · simp only [hg, ↓reduceIte]
        have hg' := Bool.and_eq_true_iff.mp hg
        by_cases hle : gt w ≤ b
        · rw [min_eq_right hle]
          exact Or.inr ⟨w, of_decide_eq_true hg'.1, of_decide_eq_true hg'.2, rfl⟩
        · rw [min_eq_left (Int.le_of_not_le hle)]; exact hb
      · have hgf := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]; exact hb

/-- Test whether a variable `v : Fin (nP + m)` is a left (`q`) private variable of `S`. -/
def isLeftPrivVar {nP m : Nat} (S : SplitQCPInstance nP m) (v : Fin (nP + m)) : Bool :=
  if h : v.val < nP then false else !S.isRight ⟨v.val - nP, by omega⟩

/-- Test whether a variable `v : Fin (nP + m)` is a right (`r`) private variable of `S`. -/
def isRightPrivVar {nP m : Nat} (S : SplitQCPInstance nP m) (v : Fin (nP + m)) : Bool :=
  if h : v.val < nP then false else S.isRight ⟨v.val - nP, by omega⟩

/-- Integer `-D_0` witness value at one `SemQCPStep`. -/
private def qcpStepC1Neg {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (prev : List (CPLineq (nP + m))) (acc : List Int)
    (s : SemQCPStep (nP + m)) : Int :=
  match s with
  | .axiomNonneg _ => 0
  | .axiomUpper v => if isLeftPrivVar S v then 1 else 0
  | .axiomIneq l => if decide (l ∈ S.ineqsA) then lhsP l a - l.rhs else 0
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      foldlMaxIntQ (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf (acc.getD i 0) (acc.getD j 0)
  | .univRed i u =>
      let l₀ := prev.getD i (.zero _)
      let δ : Int := if l₀.coeffs u < 0 then -l₀.coeffs u else 0
      if isLeftPrivVar S u then acc.getD i 0 - δ else acc.getD i 0

/-- Integer `D_1` witness value at one `SemQCPStep`. -/
private def qcpStepC2 {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (prev : List (CPLineq (nP + m))) (acc : List Int)
    (s : SemQCPStep (nP + m)) : Int :=
  match s with
  | .axiomNonneg _ => 0
  | .axiomUpper v => if isRightPrivVar S v then -1 else 0
  | .axiomIneq l => if decide (l ∈ S.ineqsA) then 0 else l.rhs - lhsP l a
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      foldlMinIntR (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf (acc.getD i 0) (acc.getD j 0)
  | .univRed i u =>
      let l₀ := prev.getD i (.zero _)
      let δ : Int := if l₀.coeffs u < 0 then -l₀.coeffs u else 0
      if isRightPrivVar S u then acc.getD i 0 + δ else acc.getD i 0

private def evalQCPC1Neg {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) :
    List (SemQCPStep (nP + m)) → List (CPLineq (nP + m)) → List Int → List Int
  | [], _, acc => acc
  | s :: ss, prev, acc =>
      evalQCPC1Neg S M_inf a ss (prev ++ [s.ineq prev])
        (acc ++ [qcpStepC1Neg S M_inf a prev acc s])

private def evalQCPC2 {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) :
    List (SemQCPStep (nP + m)) → List (CPLineq (nP + m)) → List Int → List Int
  | [], _, acc => acc
  | s :: ss, prev, acc =>
      evalQCPC2 S M_inf a ss (prev ++ [s.ineq prev])
        (acc ++ [qcpStepC2 S M_inf a prev acc s])

private theorem evalQCPC1Neg_length {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (ss : List (SemQCPStep (nP + m)))
    (prev : List (CPLineq (nP + m))) (acc : List Int) :
    (evalQCPC1Neg S M_inf a ss prev acc).length = acc.length + ss.length := by
  induction ss generalizing prev acc with
  | nil => exact (Nat.add_zero _).symm
  | cons s rest ih =>
      dsimp only [evalQCPC1Neg]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalQCPC2_length {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (ss : List (SemQCPStep (nP + m)))
    (prev : List (CPLineq (nP + m))) (acc : List Int) :
    (evalQCPC2 S M_inf a ss prev acc).length = acc.length + ss.length := by
  induction ss generalizing prev acc with
  | nil => exact (Nat.add_zero _).symm
  | cons s rest ih =>
      dsimp only [evalQCPC2]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalQCPC1Neg_prefix_getD {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (ss : List (SemQCPStep (nP + m)))
    (prev : List (CPLineq (nP + m))) (acc : List Int) {i : Nat} (hi : i < acc.length) :
    (evalQCPC1Neg S M_inf a ss prev acc).getD i 0 = acc.getD i 0 := by
  induction ss generalizing prev acc with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [evalQCPC1Neg]
      rw [ih _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalQCPC2_prefix_getD {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (a : Assignment nP) (ss : List (SemQCPStep (nP + m)))
    (prev : List (CPLineq (nP + m))) (acc : List Int) {i : Nat} (hi : i < acc.length) :
    (evalQCPC2 S M_inf a ss prev acc).getD i 0 = acc.getD i 0 := by
  induction ss generalizing prev acc with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [evalQCPC2]
      rw [ih _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Strict magnitude bound `1 + |rhs| + ∑ |coeffs|` for a single `CPLineq N`. -/
private def lineqMagBound {N : Nat} (l : CPLineq N) : Nat :=
  1 + l.rhs.natAbs + ((List.finRange N).map (fun v => (l.coeffs v).natAbs)).sum

/-- Aggregate magnitude bound across a list of derived lines. -/
private def linesMagBound {N : Nat} (ls : List (CPLineq N)) : Nat :=
  1 + (ls.map lineqMagBound).sum

private theorem intSum_natAbs_le_sum {α : Type} (xs : List α) (f : α → Int) :
    (intSum xs f).natAbs ≤ (xs.map (fun x => (f x).natAbs)).sum := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x rest ih =>
      rw [intSum_cons, List.map_cons, List.sum_cons]
      have htri := Int.natAbs_add_le (f x) (intSum rest f)
      omega

private theorem lhsPQR_abs_lt_lineqMagBound {nP m : Nat} (S : SplitQCPInstance nP m)
    (l : CPLineq (nP + m)) (a : Assignment nP) (y : Assignment m) :
    (lhsP l a).natAbs + l.rhs.natAbs < lineqMagBound l ∧
    (lhsQ S l y).natAbs < lineqMagBound l ∧
    (lhsR S l y).natAbs < lineqMagBound l := by
  have hsum_split : ∀ (a0 b0 c0 : Nat) (_h : a0 + b0 = c0) (g : Fin c0 → Nat),
      ((List.finRange c0).map g).sum =
        ((List.finRange a0).map (fun i => g ⟨i.val, by omega⟩)).sum +
        ((List.finRange b0).map (fun j => g ⟨a0 + j.val, by omega⟩)).sum := by
    intro a0
    induction a0 with
    | zero =>
        intro b0 c0 h g; rw [Nat.zero_add] at h; subst h
        simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    | succ a1 iha =>
        intro b0 c0 h g
        have hc : c0 = (a1 + b0) + 1 := by omega
        subst hc
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
          List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have hih := iha b0 (a1 + b0) rfl (fun x => g x.succ)
        have hm1 : List.map (g ∘ Fin.succ) (List.finRange (a1 + b0)) =
            (List.finRange (a1 + b0)).map (fun x => g x.succ) := rfl
        have hm2 : List.map ((fun i : Fin (a1 + 1) => g ⟨i.val, by omega⟩) ∘ Fin.succ)
              (List.finRange a1) =
            (List.finRange a1).map (fun i => g (⟨i.val, by omega⟩ : Fin (a1 + b0)).succ) := rfl
        have hm3 : (List.finRange b0).map (fun j => g ⟨(a1 + 1) + j.val, by omega⟩) =
            (List.finRange b0).map (fun j => g (⟨a1 + j.val, by omega⟩ : Fin (a1 + b0)).succ) :=
          List.map_congr_left fun j _ => congrArg g (Fin.ext (by simp [Fin.succ]; omega))
        have hg0 : g ⟨(0 : Fin (a1 + 1)).val, by omega⟩ = g 0 := rfl
        rw [hm1, hm2, hm3, hih, hg0]
        omega
  have hle_sum : ∀ {α : Type} (xs : List α) (f1 f2 : α → Nat),
      (∀ x ∈ xs, f1 x ≤ f2 x) → (xs.map f1).sum ≤ (xs.map f2).sum := by
    intro α xs f1 f2 hle
    induction xs with
    | nil => simp
    | cons x rest ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        have hx := hle x List.mem_cons_self
        have hr := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        omega
  have htot := hsum_split nP m (nP + m) rfl (fun v => (l.coeffs v).natAbs)
  have hP1 := intSum_natAbs_le_sum (List.finRange nP)
    (fun k => if a k then l.coeffs (splitPVar nP m k) else 0)
  have hP2 : ((List.finRange nP).map
      (fun k => (if a k then l.coeffs (splitPVar nP m k) else 0).natAbs)).sum ≤
      ((List.finRange nP).map (fun k => (l.coeffs ⟨k.val, by omega⟩).natAbs)).sum :=
    hle_sum _ _ _ fun k _ => by cases a k <;> simp [splitPVar]
  have hQ1 := intSum_natAbs_le_sum (List.finRange m)
    (fun j => if !S.isRight j && y j then l.coeffs (splitPrivVar nP m j) else 0)
  have hQ2 : ((List.finRange m).map
      (fun j => (if !S.isRight j && y j then l.coeffs (splitPrivVar nP m j) else 0).natAbs)).sum ≤
      ((List.finRange m).map (fun j => (l.coeffs ⟨nP + j.val, by omega⟩).natAbs)).sum :=
    hle_sum _ _ _ fun j _ => by cases (!S.isRight j && y j) <;> simp [splitPrivVar]
  have hR1 := intSum_natAbs_le_sum (List.finRange m)
    (fun j => if S.isRight j && y j then l.coeffs (splitPrivVar nP m j) else 0)
  have hR2 : ((List.finRange m).map
      (fun j => (if S.isRight j && y j then l.coeffs (splitPrivVar nP m j) else 0).natAbs)).sum ≤
      ((List.finRange m).map (fun j => (l.coeffs ⟨nP + j.val, by omega⟩).natAbs)).sum :=
    hle_sum _ _ _ fun j _ => by cases (S.isRight j && y j) <;> simp [splitPrivVar]
  dsimp only [lineqMagBound, lhsP, lhsQ, lhsR]
  omega

private theorem mem_linesMagBound_le {N : Nat} {l : CPLineq N} {ls : List (CPLineq N)}
    (hm : l ∈ ls) : lineqMagBound l ≤ linesMagBound ls := by
  dsimp only [linesMagBound]
  induction ls with
  | nil => cases hm
  | cons x rest ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · omega
      · have := ih hrest; omega

/-- Core QBF dual-bound & strategy soundness theorem for `semCP+∀red` (BCMS Theorems 13 & 22):
Along any valid `semQCPStepsValid false S.toQCP [] steps`, `c1Neg_k` and `c2_k` satisfy:
1. `-B ≤ -c1Neg_k` and `-B ≤ c2_k`,
2. Coupling: `l_k.rhs - lhsP l_k a ≤ -c1Neg_k + c2_k`,
3. Left QBF strategy invariant: if `(S.leftQCP a).eval = true`, then for every universal play `α`,
   `-lhsQ S l_k (qcpWinPlay (S.leftQCP a) α) ≤ c1Neg_k`,
4. Right QBF strategy invariant: if `(S.rightQCP a).eval = true`, then for every universal play `α`,
   `c2_k ≤ lhsR S l_k (qcpWinPlay (S.rightQCP a) α)`. -/
private theorem semQCP_dual_bounds {nP m : Nat} (S : SplitQCPInstance nP m)
    (steps : List (SemQCPStep (nP + m))) (hval : semQCPStepsValid false S.toQCP [] steps) :
    let allLines := semQCPRun [] steps;
    let B : Int := (linesMagBound allLines : Int);
    let M_inf : Int := 4 * B;
    ∀ a : Assignment nP,
      let cs1 := evalQCPC1Neg S M_inf a steps [] [];
      let cs2 := evalQCPC2 S M_inf a steps [] [];
      ∀ (k : Nat), k < allLines.length →
        let lk := allLines.getD k (.zero _);
        -B ≤ -(cs1.getD k 0) ∧
        -B ≤ cs2.getD k 0 ∧
        (lk.rhs - lhsP lk a ≤ -(cs1.getD k 0) + cs2.getD k 0) ∧
        ((S.leftQCP a).eval = true →
          ∀ α : Assignment m, -lhsQ S lk (qcpWinPlay (S.leftQCP a) α) ≤ cs1.getD k 0) ∧
        ((S.rightQCP a).eval = true →
          ∀ α : Assignment m, cs2.getD k 0 ≤ lhsR S lk (qcpWinPlay (S.rightQCP a) α)) := by
  intro allLines B M_inf a
  have hB_ge1 : (1 : Int) ≤ B := by dsimp only [B, linesMagBound]; omega
  have hgo : ∀ (ss : List (SemQCPStep (nP + m)))
      (prev : List (CPLineq (nP + m))) (acc1 acc2 : List Int),
      prev.length = acc1.length →
      prev.length = acc2.length →
      (∀ l ∈ semQCPRun prev ss, (lineqMagBound l : Int) ≤ B) →
      (∀ (i : Nat), i < prev.length →
        let li := prev.getD i (.zero _);
        (lineqMagBound li : Int) ≤ B ∧
        -B ≤ -(acc1.getD i 0) ∧
        -B ≤ acc2.getD i 0 ∧
        (li.rhs - lhsP li a ≤ -(acc1.getD i 0) + acc2.getD i 0) ∧
        ((S.leftQCP a).eval = true →
          ∀ α : Assignment m, -lhsQ S li (qcpWinPlay (S.leftQCP a) α) ≤ acc1.getD i 0) ∧
        ((S.rightQCP a).eval = true →
          ∀ α : Assignment m, acc2.getD i 0 ≤ lhsR S li (qcpWinPlay (S.rightQCP a) α))) →
      semQCPStepsValid false S.toQCP prev ss →
      ∀ (k : Nat), k < (semQCPRun prev ss).length →
        let lk := (semQCPRun prev ss).getD k (.zero _);
        -B ≤ -((evalQCPC1Neg S M_inf a ss prev acc1).getD k 0) ∧
        -B ≤ (evalQCPC2 S M_inf a ss prev acc2).getD k 0 ∧
        (lk.rhs - lhsP lk a ≤
          -((evalQCPC1Neg S M_inf a ss prev acc1).getD k 0) +
           (evalQCPC2 S M_inf a ss prev acc2).getD k 0) ∧
        ((S.leftQCP a).eval = true →
          ∀ α : Assignment m, -lhsQ S lk (qcpWinPlay (S.leftQCP a) α) ≤
            (evalQCPC1Neg S M_inf a ss prev acc1).getD k 0) ∧
        ((S.rightQCP a).eval = true →
          ∀ α : Assignment m, (evalQCPC2 S M_inf a ss prev acc2).getD k 0 ≤
            lhsR S lk (qcpWinPlay (S.rightQCP a) α)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev acc1 acc2 _ _ _ hinv _ k hk
        obtain ⟨_, h1, h2, h3, h4, h5⟩ := hinv k hk
        exact ⟨h1, h2, h3, h4, h5⟩
    | cons s rest ih =>
        intro prev acc1 acc2 hlen1 hlen2 hallB hinv ⟨hs_val, hrest_val⟩
        let ls := s.ineq prev
        let c1 := qcpStepC1Neg S M_inf a prev acc1 s
        let c2 := qcpStepC2 S M_inf a prev acc2 s
        have hls_in : ls ∈ semQCPRun (prev ++ [ls]) rest := by
          have hpre : (semQCPRun (prev ++ [ls]) rest).getD prev.length (.zero _) = ls := by
            rw [semQCPRun_prefix_getD (prev ++ [ls]) rest
              (by rw [List.length_append, List.length_singleton]; omega)]
            simp [List.getD_eq_getElem?_getD]
          have hlt : prev.length < (semQCPRun (prev ++ [ls]) rest).length := by
            rw [semQCPRun_length, List.length_append, List.length_singleton]; omega
          have hmem : (semQCPRun (prev ++ [ls]) rest).getD prev.length (.zero _) ∈
              semQCPRun (prev ++ [ls]) rest := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          rwa [hpre] at hmem
        have hlsB : (lineqMagBound ls : Int) ≤ B := hallB ls hls_in
        -- Single-step invariant proof for `s`
        have hstep_ok :
            -B ≤ -c1 ∧ -B ≤ c2 ∧
            (ls.rhs - lhsP ls a ≤ -c1 + c2) ∧
            ((S.leftQCP a).eval = true →
              ∀ α : Assignment m, -lhsQ S ls (qcpWinPlay (S.leftQCP a) α) ≤ c1) ∧
            ((S.rightQCP a).eval = true →
              ∀ α : Assignment m, c2 ≤ lhsR S ls (qcpWinPlay (S.rightQCP a) α)) := by
          -- Helper for single-variable unit inequalities `±x_v`
          have hsingle_p : ∀ (k0 : Fin nP) (val : Int),
              intSum (List.finRange nP)
                (fun k => if a k then (if splitPVar nP m k == splitPVar nP m k0 then val else 0) else 0) =
                if a k0 then val else 0 := by
            intro k0 val
            rw [intSum_finRange_split
              (fun k => if a k then (if splitPVar nP m k == splitPVar nP m k0 then val else 0) else 0) k0]
            have hz : intSum (List.finRange nP)
                (fun k => if k == k0 then 0
                  else if a k then (if splitPVar nP m k == splitPVar nP m k0 then val else 0) else 0) = 0 := by
              refine intSum_eq_zero fun k _ => ?_
              by_cases hk : k = k0
              · subst hk; simp
              · have hne : splitPVar nP m k ≠ splitPVar nP m k0 :=
                  fun h => hk (Fin.ext (by have := congrArg Fin.val h; exact this))
                have hbf : (splitPVar nP m k == splitPVar nP m k0) = false := beq_eq_false_iff_ne.mpr hne
                simp [hk, hbf]
            rw [hz, Int.add_zero]
            have hbs : (splitPVar nP m k0 == splitPVar nP m k0) = true := beq_self_eq_true _
            rw [hbs]; cases a k0 <;> rfl
          have hsingle_priv : ∀ (j0 : Fin m) (val : Int) (side : Fin m → Bool) (y : Assignment m),
              intSum (List.finRange m)
                (fun j => if side j && y j then
                  (if splitPrivVar nP m j == splitPrivVar nP m j0 then val else 0) else 0) =
                if side j0 && y j0 then val else 0 := by
            intro j0 val side y
            rw [intSum_finRange_split
              (fun j => if side j && y j then
                (if splitPrivVar nP m j == splitPrivVar nP m j0 then val else 0) else 0) j0]
            have hz : intSum (List.finRange m)
                (fun j => if j == j0 then 0
                  else if side j && y j then
                    (if splitPrivVar nP m j == splitPrivVar nP m j0 then val else 0) else 0) = 0 := by
              refine intSum_eq_zero fun j _ => ?_
              by_cases hj : j = j0
              · subst hj; simp
              · have hne : splitPrivVar nP m j ≠ splitPrivVar nP m j0 :=
                  fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega))
                have hbf : (splitPrivVar nP m j == splitPrivVar nP m j0) = false := beq_eq_false_iff_ne.mpr hne
                simp [hj, hbf]
            rw [hz, Int.add_zero]
            have hbs : (splitPrivVar nP m j0 == splitPrivVar nP m j0) = true := beq_self_eq_true _
            rw [hbs]; cases (side j0 && y j0) <;> rfl
          cases s with
          | axiomNonneg v =>
              dsimp only [ls, SemQCPStep.ineq, c1, c2, qcpStepC1Neg, qcpStepC2]
              have hP_nn : 0 ≤ lhsP ⟨fun w => if w == v then 1 else 0, 0⟩ a := by
                by_cases hv : v.val < nP
                · have hveq : v = splitPVar nP m ⟨v.val, hv⟩ := Fin.ext rfl
                  rw [hveq]; dsimp only [lhsP]; rw [hsingle_p]
                  cases a ⟨v.val, hv⟩ <;> omega
                · dsimp only [lhsP]
                  have hz : intSum (List.finRange nP)
                      (fun k => if a k then (if splitPVar nP m k == v then (1 : Int) else 0) else 0) = 0 :=
                    intSum_eq_zero fun k _ => by
                      have hne : splitPVar nP m k ≠ v := fun h => hv (by rw [← h]; exact k.isLt)
                      have hbf : (splitPVar nP m k == v) = false := beq_eq_false_iff_ne.mpr hne
                      cases a k <;> simp [hbf]
                  rw [hz]
              have hQ_nn : ∀ y : Assignment m, 0 ≤ lhsQ S ⟨fun w => if w == v then 1 else 0, 0⟩ y := by
                intro y
                by_cases hv : v.val < nP
                · dsimp only [lhsQ]
                  have hz : intSum (List.finRange m)
                      (fun j => if !S.isRight j && y j then
                        (if splitPrivVar nP m j == v then (1 : Int) else 0) else 0) = 0 :=
                    intSum_eq_zero fun j _ => by
                      have hne : splitPrivVar nP m j ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega
                      have hbf : (splitPrivVar nP m j == v) = false := beq_eq_false_iff_ne.mpr hne
                      cases (!S.isRight j && y j) <;> simp [hbf]
                  rw [hz]
                · let j0 : Fin m := ⟨v.val - nP, by omega⟩
                  have hveq : v = splitPrivVar nP m j0 := Fin.ext (by dsimp [splitPrivVar, j0]; omega)
                  rw [hveq]; dsimp only [lhsQ]; rw [hsingle_priv j0 1 (fun j => !S.isRight j) y]
                  cases (!S.isRight j0 && y j0) <;> omega
              have hR_nn : ∀ z : Assignment m, 0 ≤ lhsR S ⟨fun w => if w == v then 1 else 0, 0⟩ z := by
                intro z
                by_cases hv : v.val < nP
                · dsimp only [lhsR]
                  have hz : intSum (List.finRange m)
                      (fun j => if S.isRight j && z j then
                        (if splitPrivVar nP m j == v then (1 : Int) else 0) else 0) = 0 :=
                    intSum_eq_zero fun j _ => by
                      have hne : splitPrivVar nP m j ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega
                      have hbf : (splitPrivVar nP m j == v) = false := beq_eq_false_iff_ne.mpr hne
                      cases (S.isRight j && z j) <;> simp [hbf]
                  rw [hz]
                · let j0 : Fin m := ⟨v.val - nP, by omega⟩
                  have hveq : v = splitPrivVar nP m j0 := Fin.ext (by dsimp [splitPrivVar, j0]; omega)
                  rw [hveq]; dsimp only [lhsR]; rw [hsingle_priv j0 1 S.isRight z]
                  cases (S.isRight j0 && z j0) <;> omega
              refine ⟨by omega, by omega, by omega,
                fun _ α => by have := hQ_nn (qcpWinPlay (S.leftQCP a) α); omega,
                fun _ α => hR_nn (qcpWinPlay (S.rightQCP a) α)⟩
          | axiomUpper v =>
              dsimp only [ls, SemQCPStep.ineq, c1, c2, qcpStepC1Neg, qcpStepC2]
              by_cases hv : v.val < nP
              · have hL_f : isLeftPrivVar S v = false := by simp [isLeftPrivVar, hv]
                have hR_f : isRightPrivVar S v = false := by simp [isRightPrivVar, hv]
                rw [hL_f, hR_f]
                have hveq : v = splitPVar nP m ⟨v.val, hv⟩ := Fin.ext rfl
                have hP_eq : lhsP ⟨fun w => if w == v then -1 else 0, -1⟩ a =
                    if a ⟨v.val, hv⟩ then -1 else 0 := by
                  conv_lhs => rw [hveq]
                  dsimp only [lhsP]; exact hsingle_p ⟨v.val, hv⟩ (-1)
                have hQ_0 : ∀ y, lhsQ S ⟨fun w => if w == v then -1 else 0, -1⟩ y = 0 := fun y =>
                  intSum_eq_zero fun j _ => by
                    have hne : splitPrivVar nP m j ≠ v := fun h => by
                      have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega
                    have hbf : (splitPrivVar nP m j == v) = false := beq_eq_false_iff_ne.mpr hne
                    cases (!S.isRight j && y j) <;> simp [hbf]
                have hR_0 : ∀ z, lhsR S ⟨fun w => if w == v then -1 else 0, -1⟩ z = 0 := fun z =>
                  intSum_eq_zero fun j _ => by
                    have hne : splitPrivVar nP m j ≠ v := fun h => by
                      have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega
                    have hbf : (splitPrivVar nP m j == v) = false := beq_eq_false_iff_ne.mpr hne
                    cases (S.isRight j && z j) <;> simp [hbf]
                refine ⟨by simp; omega, by simp; omega, ?_,
                  fun _ α => by rw [hQ_0]; simp,
                  fun _ α => by rw [hR_0]; simp⟩
                rw [hP_eq]; simp; cases a ⟨v.val, hv⟩ <;> omega
              · let j0 : Fin m := ⟨v.val - nP, by omega⟩
                have hveq : v = splitPrivVar nP m j0 := Fin.ext (by dsimp [splitPrivVar, j0]; omega)
                have hP_0 : lhsP ⟨fun w => if w == v then -1 else 0, -1⟩ a = 0 :=
                  intSum_eq_zero fun k _ => by
                    have hne : splitPVar nP m k ≠ v := fun h => hv (by rw [← h]; exact k.isLt)
                    have hbf : (splitPVar nP m k == v) = false := beq_eq_false_iff_ne.mpr hne
                    cases a k <;> simp [hbf]
                have hL_eq : isLeftPrivVar S v = !S.isRight j0 := by simp [isLeftPrivVar, hv, j0]
                have hR_eq : isRightPrivVar S v = S.isRight j0 := by simp [isRightPrivVar, hv, j0]
                rw [hL_eq, hR_eq, hP_0]
                have hQ_eq : ∀ y, lhsQ S ⟨fun w => if w == v then -1 else 0, -1⟩ y =
                    if !S.isRight j0 && y j0 then -1 else 0 := fun y => by
                  conv_lhs => rw [hveq]
                  dsimp only [lhsQ]; exact hsingle_priv j0 (-1) (fun j => !S.isRight j) y
                have hR_val : ∀ z, lhsR S ⟨fun w => if w == v then -1 else 0, -1⟩ z =
                    if S.isRight j0 && z j0 then -1 else 0 := fun z => by
                  conv_lhs => rw [hveq]
                  dsimp only [lhsR]; exact hsingle_priv j0 (-1) S.isRight z
                cases hside : S.isRight j0 with
                | false =>
                    refine ⟨by simp; omega, by simp; omega, by simp,
                      fun _ α => by rw [hQ_eq]; simp [hside]; split_ifs <;> omega,
                      fun _ α => by rw [hR_val]; simp [hside]⟩
                | true =>
                    refine ⟨by simp; omega, by simp; omega, by simp,
                      fun _ α => by rw [hQ_eq]; simp [hside],
                      fun _ α => by rw [hR_val]; simp [hside]; split_ifs <;> omega⟩
          | axiomIneq l =>
              dsimp only [ls, SemQCPStep.ineq] at hlsB
              dsimp only [ls, SemQCPStep.ineq, c1, c2, qcpStepC1Neg, qcpStepC2]
              have hmag := (lhsPQR_abs_lt_lineqMagBound S l a (fun _ => false)).1
              by_cases hlA : l ∈ S.ineqsA
              · simp only [decide_eq_true hlA, ↓reduceIte]
                refine ⟨by omega, by omega, by omega, fun hL α => ?_, fun _ α => ?_⟩
                · have hev := (evalCPLineqList_leftQCP_iff S a _).mp (qcpWinPlay_sound hL α) l hlA
                  omega
                · have hR0 : lhsR S l (qcpWinPlay (S.rightQCP a) α) = 0 :=
                    intSum_eq_zero fun j _ => by
                      cases hside : S.isRight j with
                      | false => simp
                      | true => rw [S.wf_A l hlA j hside]; simp
                  rw [hR0]
              · have hlB : l ∈ S.ineqsB := by
                  rcases List.mem_append.mp hs_val with h1 | h2
                  · exact (hlA h1).elim
                  · exact h2
                simp only [decide_eq_false hlA, Bool.false_eq_true, ↓reduceIte]
                refine ⟨by omega, by omega, by omega, fun _ α => ?_, fun hR α => ?_⟩
                · have hQ0 : lhsQ S l (qcpWinPlay (S.leftQCP a) α) = 0 :=
                    intSum_eq_zero fun j _ => by
                      cases hside : S.isRight j with
                      | true => simp
                      | false => rw [S.wf_B l hlB j hside]; simp
                  rw [hQ0]; omega
                · exact (evalCPLineqList_rightQCP_iff S a _).mp (qcpWinPlay_sound hR α) l hlB
          | semInfer i j concl =>
              obtain ⟨hi_lt, hj_lt, hsem⟩ := hs_val
              obtain ⟨hBi, _, _, hcoup_i, hleft_i, hright_i⟩ := hinv i hi_lt
              obtain ⟨hBj, _, _, hcoup_j, hleft_j, hright_j⟩ := hinv j hj_lt
              let l₁ := prev.getD i (.zero _)
              let l₂ := prev.getD j (.zero _)
              change l₁.rhs - lhsP l₁ a ≤ -(acc1.getD i 0) + acc2.getD i 0 at hcoup_i
              change l₂.rhs - lhsP l₂ a ≤ -(acc1.getD j 0) + acc2.getD j 0 at hcoup_j
              dsimp only [ls, SemQCPStep.ineq, c1, c2, qcpStepC1Neg, qcpStepC2]
              have hc1_B : -B ≤ -foldlMaxIntQ (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf
                  (acc1.getD i 0) (acc1.getD j 0) := by
                rcases foldlMaxIntQ_cases (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf
                    (acc1.getD i 0) (acc1.getD j 0) with hinf | ⟨y, _, _, hft⟩
                · rw [hinf]; dsimp only [M_inf]; omega
                · rw [hft]
                  have hq := (lhsPQR_abs_lt_lineqMagBound S concl a y).2.1
                  dsimp only [ls, SemQCPStep.ineq] at hlsB
                  omega
              have hc2_B : -B ≤ foldlMinIntR (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf
                  (acc2.getD i 0) (acc2.getD j 0) := by
                rcases foldlMinIntR_cases (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf
                    (acc2.getD i 0) (acc2.getD j 0) with hinf | ⟨z, _, _, hgt⟩
                · rw [hinf]; dsimp only [M_inf]; omega
                · rw [hgt]
                  have hr := (lhsPQR_abs_lt_lineqMagBound S concl a z).2.2
                  dsimp only [ls, SemQCPStep.ineq] at hlsB
                  omega
              have hcoup : concl.rhs - lhsP concl a ≤
                  -foldlMaxIntQ (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf
                    (acc1.getD i 0) (acc1.getD j 0) +
                  foldlMinIntR (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf
                    (acc2.getD i 0) (acc2.getD j 0) := by
                have hP_concl := (lhsPQR_abs_lt_lineqMagBound S concl a (fun _ => false)).1
                dsimp only [ls, SemQCPStep.ineq] at hlsB
                rcases foldlMaxIntQ_cases (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf
                    (acc1.getD i 0) (acc1.getD j 0) with hinf1 | ⟨y, hy1, hy2, hft⟩
                · rw [hinf1]; dsimp only [M_inf] at hc2_B ⊢; omega
                · rcases foldlMinIntR_cases (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf
                      (acc2.getD i 0) (acc2.getD j 0) with hinf2 | ⟨z, hz1, hz2, hgt⟩
                  · rw [hinf2]; dsimp only [M_inf] at hc1_B ⊢; omega
                  · rw [hft, hgt]
                    let fullA := joinPPriv a (mergeQR S y z)
                    have hev1 : l₁.eval fullA = true := by
                      rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S l₁ a (mergeQR S y z),
                        lhsQ_mergeQR, lhsR_mergeQR]
                      omega
                    have hev2 : l₂.eval fullA = true := by
                      rw [CPLineq.eval_eq_true_iff, lhs_joinPPriv_eq S l₂ a (mergeQR S y z),
                        lhsQ_mergeQR, lhsR_mergeQR]
                      omega
                    have hevc := (CPLineq.eval_eq_true_iff concl fullA).mp (hsem fullA hev1 hev2)
                    rw [lhs_joinPPriv_eq S concl a (mergeQR S y z), lhsQ_mergeQR, lhsR_mergeQR] at hevc
                    omega
              refine ⟨hc1_B, hc2_B, hcoup, fun hL α => ?_, fun hR α => ?_⟩
              · exact foldlMaxIntQ_le_of_mem (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf
                  (acc1.getD i 0) (acc1.getD j 0) (qcpWinPlay (S.leftQCP a) α)
                  (hleft_i hL α) (hleft_j hL α)
              · exact foldlMinIntR_le_of_mem (lhsR S l₁) (lhsR S l₂) (lhsR S concl) M_inf
                  (acc2.getD i 0) (acc2.getD j 0) (qcpWinPlay (S.rightQCP a) α)
                  (hright_i hR α) (hright_j hR α)
          | univRed i u =>
              obtain ⟨hi_lt, hu_univ, hprec, _⟩ := hs_val
              obtain ⟨_, h1i, h2i, hcoup_i, hleft_i, hright_i⟩ := hinv i hi_lt
              let l₀ := prev.getD i (.zero _)
              let δ : Int := if l₀.coeffs u < 0 then -l₀.coeffs u else 0
              have hδ_nn : 0 ≤ δ := by dsimp only [δ]; split_ifs <;> omega
              have hu_ge_nP : ¬(u.val < nP) := by
                intro hlt
                dsimp only [SplitQCPInstance.toQCP] at hu_univ
                simp only [hlt, ↓reduceDIte] at hu_univ
                cases hu_univ
              let uPriv : Fin m := ⟨u.val - nP, by omega⟩
              have hu_eq : u = splitPrivVar nP m uPriv :=
                Fin.ext (by dsimp [splitPrivVar, uPriv]; omega)
              have hpriv_univ : S.privQuant uPriv = .univ := by
                dsimp only [SplitQCPInstance.toQCP] at hu_univ
                simpa only [hu_ge_nP, ↓reduceDIte] using hu_univ
              have hlhsP_eq : lhsP (cpUnivRed l₀ u) a = lhsP l₀ a := by
                dsimp only [lhsP, cpUnivRed]
                refine intSum_congr fun k _ => ?_
                have hne : splitPVar nP m k ≠ u := fun h => hu_ge_nP (by rw [← h]; exact k.isLt)
                simp [hne]
              have hrhs_eq : (cpUnivRed l₀ u).rhs = l₀.rhs + δ := by
                dsimp only [cpUnivRed, δ]; split_ifs <;> omega
              change l₀.rhs - lhsP l₀ a ≤ -(acc1.getD i 0) + acc2.getD i 0 at hcoup_i
              dsimp only [ls, SemQCPStep.ineq, c1, c2, qcpStepC1Neg, qcpStepC2]
              dsimp only [l₀, δ] at hrhs_eq hlhsP_eq hcoup_i ⊢
              cases hside_u : S.isRight uPriv with
              | false =>
                  have hL_t : isLeftPrivVar S u = true := by
                    simp [isLeftPrivVar, hu_ge_nP, uPriv, hside_u]
                  have hR_f : isRightPrivVar S u = false := by
                    simp [isRightPrivVar, hu_ge_nP, uPriv, hside_u]
                  rw [hL_t, hR_f]
                  simp only [↓reduceIte, Bool.false_eq_true]
                  refine ⟨by omega, h2i, by rw [hrhs_eq, hlhsP_eq]; omega, fun hL α => ?_, fun hR α => ?_⟩
                  · -- Left universal reduction: flip `α` at `uPriv` to `b_u := decide (l₀.coeffs u < 0)`!
                    let b_u : Bool := decide (l₀.coeffs u < 0)
                    let α' := BCMS16QBFExtendedCPForallRed.updateAssign α uPriv b_u
                    have hqu_L : (S.leftQCP a).quant uPriv = .univ := by
                      simp [SplitQCPInstance.leftQCP, hside_u, hpriv_univ]
                    have hprev_α' := hleft_i hL α'
                    let y := qcpWinPlay (S.leftQCP a) α
                    let y' := qcpWinPlay (S.leftQCP a) α'
                    have hy'_u : y' uPriv = b_u := by
                      dsimp only [y']
                      rw [qcpWinPlay_univ (S.leftQCP a) α' hqu_L]
                      simp [α', BCMS16QBFExtendedCPForallRed.updateAssign]
                    have hlhsQ_diff : lhsQ S l₀ y' = lhsQ S (cpUnivRed l₀ u) y - δ := by
                      dsimp only [lhsQ]
                      rw [intSum_finRange_split
                        (fun j => if !S.isRight j && y' j then l₀.coeffs (splitPrivVar nP m j) else 0) uPriv,
                        intSum_finRange_split
                        (fun j => if !S.isRight j && y j then
                          (cpUnivRed l₀ u).coeffs (splitPrivVar nP m j) else 0) uPriv]
                      have hu_term_red : (if !S.isRight uPriv && y uPriv then
                          (cpUnivRed l₀ u).coeffs (splitPrivVar nP m uPriv) else 0) = 0 := by
                        rw [← hu_eq]; simp [cpUnivRed]
                      have hu_term_orig : (if !S.isRight uPriv && y' uPriv then
                          l₀.coeffs (splitPrivVar nP m uPriv) else 0) = -δ := by
                        rw [← hu_eq, hside_u, hy'_u]
                        dsimp only [b_u, δ]
                        by_cases hneg : l₀.coeffs u < 0
                        · simp [hneg]
                        · simp [hneg]
                      have hrest_eq : intSum (List.finRange m)
                          (fun j => if j == uPriv then 0
                            else if !S.isRight j && y' j then l₀.coeffs (splitPrivVar nP m j) else 0) =
                          intSum (List.finRange m)
                          (fun j => if j == uPriv then 0
                            else if !S.isRight j && y j then
                              (cpUnivRed l₀ u).coeffs (splitPrivVar nP m j) else 0) := by
                        refine intSum_congr fun j _ => ?_
                        by_cases hju : j = uPriv
                        · subst hju; simp
                        · have hbf : (j == uPriv) = false := beq_eq_false_iff_ne.mpr hju
                          have hne_full : splitPrivVar nP m j ≠ u := fun h => by
                            rw [hu_eq] at h
                            exact hju (Fin.ext (by have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega))
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte, cpUnivRed, hne_full]
                          cases hside_j : S.isRight j with
                          | true => simp
                          | false =>
                              by_cases hcj0 : l₀.coeffs (splitPrivVar nP m j) = 0
                              · rw [hcj0]; simp
                              · have hy_eq : y' j = y j := by
                                  dsimp only [y, y', α']
                                  apply qcpWinPlay_update_univ_agree (S.leftQCP a) α hqu_L b_u
                                  cases hqj : S.privQuant j with
                                  | univ =>
                                      exact Or.inr ⟨by simp [SplitQCPInstance.leftQCP, hside_j, hqj], hju⟩
                                  | exist =>
                                      have hlt_full := hprec (splitPrivVar nP m j) hcj0 (by
                                        dsimp only [SplitQCPInstance.toQCP, splitPrivVar]
                                        have hnot : ¬(nP + j.val < nP) := by omega
                                        simp only [hnot, ↓reduceDIte]
                                        have hsub : (⟨nP + j.val - nP, by omega⟩ : Fin m) = j :=
                                          Fin.ext (by simp)
                                        rw [hsub, hqj])
                                      rw [hu_eq] at hlt_full
                                      dsimp only [splitPrivVar] at hlt_full
                                      exact Or.inl (by omega)
                                rw [hy_eq]
                      rw [hu_term_red, hu_term_orig, hrest_eq]
                      omega
                    change -lhsQ S (cpUnivRed l₀ u) y ≤ acc1.getD i 0 - δ
                    change -lhsQ S l₀ y' ≤ acc1.getD i 0 at hprev_α'
                    omega
                  · have hlhsR_eq : lhsR S (cpUnivRed l₀ u) (qcpWinPlay (S.rightQCP a) α) =
                        lhsR S l₀ (qcpWinPlay (S.rightQCP a) α) := by
                      dsimp only [lhsR, cpUnivRed]
                      refine intSum_congr fun j _ => ?_
                      by_cases hju : j = uPriv
                      · subst hju; simp [hside_u]
                      · have hne_full : splitPrivVar nP m j ≠ u := fun h => by
                          rw [hu_eq] at h
                          exact hju (Fin.ext (by have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega))
                        simp [hne_full]
                    rw [hlhsR_eq]
                    exact hright_i hR α
              | true =>
                  have hL_f : isLeftPrivVar S u = false := by
                    simp [isLeftPrivVar, hu_ge_nP, uPriv, hside_u]
                  have hR_t : isRightPrivVar S u = true := by
                    simp [isRightPrivVar, hu_ge_nP, uPriv, hside_u]
                  rw [hL_f, hR_t]
                  simp only [↓reduceIte, Bool.false_eq_true]
                  refine ⟨h1i, by omega, by rw [hrhs_eq, hlhsP_eq]; omega, fun hL α => ?_, fun hR α => ?_⟩
                  · have hlhsQ_eq : lhsQ S (cpUnivRed l₀ u) (qcpWinPlay (S.leftQCP a) α) =
                        lhsQ S l₀ (qcpWinPlay (S.leftQCP a) α) := by
                      dsimp only [lhsQ, cpUnivRed]
                      refine intSum_congr fun j _ => ?_
                      by_cases hju : j = uPriv
                      · subst hju; simp [hside_u]
                      · have hne_full : splitPrivVar nP m j ≠ u := fun h => by
                          rw [hu_eq] at h
                          exact hju (Fin.ext (by have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega))
                        simp [hne_full]
                    rw [hlhsQ_eq]
                    exact hleft_i hL α
                  · -- Right universal reduction: flip `α` at `uPriv` to `b_u := decide (l₀.coeffs u < 0)`!
                    let b_u : Bool := decide (l₀.coeffs u < 0)
                    let α' := BCMS16QBFExtendedCPForallRed.updateAssign α uPriv b_u
                    have hqu_R : (S.rightQCP a).quant uPriv = .univ := by
                      simp [SplitQCPInstance.rightQCP, hside_u, hpriv_univ]
                    have hprev_α' := hright_i hR α'
                    let z := qcpWinPlay (S.rightQCP a) α
                    let z' := qcpWinPlay (S.rightQCP a) α'
                    have hz'_u : z' uPriv = b_u := by
                      dsimp only [z']
                      rw [qcpWinPlay_univ (S.rightQCP a) α' hqu_R]
                      simp [α', BCMS16QBFExtendedCPForallRed.updateAssign]
                    have hlhsR_diff : lhsR S l₀ z' = lhsR S (cpUnivRed l₀ u) z - δ := by
                      dsimp only [lhsR]
                      rw [intSum_finRange_split
                        (fun j => if S.isRight j && z' j then l₀.coeffs (splitPrivVar nP m j) else 0) uPriv,
                        intSum_finRange_split
                        (fun j => if S.isRight j && z j then
                          (cpUnivRed l₀ u).coeffs (splitPrivVar nP m j) else 0) uPriv]
                      have hu_term_red : (if S.isRight uPriv && z uPriv then
                          (cpUnivRed l₀ u).coeffs (splitPrivVar nP m uPriv) else 0) = 0 := by
                        rw [← hu_eq]; simp [cpUnivRed]
                      have hu_term_orig : (if S.isRight uPriv && z' uPriv then
                          l₀.coeffs (splitPrivVar nP m uPriv) else 0) = -δ := by
                        rw [← hu_eq, hside_u, hz'_u]
                        dsimp only [b_u, δ]
                        by_cases hneg : l₀.coeffs u < 0
                        · simp [hneg]
                        · simp [hneg]
                      have hrest_eq : intSum (List.finRange m)
                          (fun j => if j == uPriv then 0
                            else if S.isRight j && z' j then l₀.coeffs (splitPrivVar nP m j) else 0) =
                          intSum (List.finRange m)
                          (fun j => if j == uPriv then 0
                            else if S.isRight j && z j then
                              (cpUnivRed l₀ u).coeffs (splitPrivVar nP m j) else 0) := by
                        refine intSum_congr fun j _ => ?_
                        by_cases hju : j = uPriv
                        · subst hju; simp
                        · have hbf : (j == uPriv) = false := beq_eq_false_iff_ne.mpr hju
                          have hne_full : splitPrivVar nP m j ≠ u := fun h => by
                            rw [hu_eq] at h
                            exact hju (Fin.ext (by have := congrArg Fin.val h; dsimp [splitPrivVar] at this; omega))
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte, cpUnivRed, hne_full]
                          cases hside_j : S.isRight j with
                          | false => simp
                          | true =>
                              by_cases hcj0 : l₀.coeffs (splitPrivVar nP m j) = 0
                              · rw [hcj0]; simp
                              · have hz_eq : z' j = z j := by
                                  dsimp only [z, z', α']
                                  apply qcpWinPlay_update_univ_agree (S.rightQCP a) α hqu_R b_u
                                  cases hqj : S.privQuant j with
                                  | univ =>
                                      exact Or.inr ⟨by simp [SplitQCPInstance.rightQCP, hside_j, hqj], hju⟩
                                  | exist =>
                                      have hlt_full := hprec (splitPrivVar nP m j) hcj0 (by
                                        dsimp only [SplitQCPInstance.toQCP, splitPrivVar]
                                        have hnot : ¬(nP + j.val < nP) := by omega
                                        simp only [hnot, ↓reduceDIte]
                                        have hsub : (⟨nP + j.val - nP, by omega⟩ : Fin m) = j :=
                                          Fin.ext (by simp)
                                        rw [hsub, hqj])
                                      rw [hu_eq] at hlt_full
                                      dsimp only [splitPrivVar] at hlt_full
                                      exact Or.inl (by omega)
                                rw [hz_eq]
                      rw [hu_term_red, hu_term_orig, hrest_eq]
                      omega
                    change acc2.getD i 0 + δ ≤ lhsR S (cpUnivRed l₀ u) z
                    change acc2.getD i 0 ≤ lhsR S l₀ z' at hprev_α'
                    omega
        -- Extend accumulator lists and invoke IH
        apply ih (prev ++ [ls]) (acc1 ++ [c1]) (acc2 ++ [c2])
          (by simp [hlen1]) (by simp [hlen2]) hallB _ hrest_val
        intro idx hidx
        rw [List.length_append, List.length_singleton] at hidx
        by_cases hlt : idx < prev.length
        · have hlt1 : idx < acc1.length := hlen1 ▸ hlt
          have hlt2 : idx < acc2.length := hlen2 ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
          exact hinv idx hlt
        · have heq : idx = prev.length := by omega
          subst heq
          have hgetP : (prev ++ [ls]).getD prev.length (.zero _) = ls := by
            simp [List.getD_eq_getElem?_getD]
          have hget1 : (acc1 ++ [c1]).getD prev.length 0 = c1 := by
            rw [hlen1]; simp [List.getD_eq_getElem?_getD]
          have hget2 : (acc2 ++ [c2]).getD prev.length 0 = c2 := by
            rw [hlen2]; simp [List.getD_eq_getElem?_getD]
          dsimp only
          rw [hgetP, hget1, hget2]
          exact ⟨hlsB, hstep_ok.1, hstep_ok.2.1, hstep_ok.2.2.1, hstep_ok.2.2.2.1, hstep_ok.2.2.2.2⟩
  exact hgo steps [] [] [] rfl rfl
    (fun l hl => Nat.cast_le.mpr (mem_linesMagBound_le hl))
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) hval

/-! ### Monotone Real Circuit Extraction & Polarity Duality (BCMS Theorems 12, 13, & 22) -/

private theorem add_mul_nonneg_rat {c : ℚ} (hc : 0 ≤ c) :
    ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → a + c * b ≤ a' + c * b' := fun _ _ _ _ ha hb =>
  add_le_add ha (mul_le_mul_of_nonneg_left hb hc)

private theorem sub_const_mono_rat (d : ℚ) :
    ∀ a b : ℚ, a ≤ b → a - d ≤ b - d := fun _ _ hab => sub_le_sub_right hab d

private theorem thresh_zero_mono_rat :
    ∀ a b : ℚ, a ≤ b → (if (0 : ℚ) ≤ a then (1 : ℚ) else 0) ≤ (if (0 : ℚ) ≤ b then 1 else 0) := by
  intro a b hab
  by_cases ha : (0 : ℚ) ≤ a
  · have hb : (0 : ℚ) ≤ b := le_trans ha hab
    simp [ha, hb]
  · simp only [ha, ↓reduceIte]
    split_ifs <;> norm_num

private def buildPosPLinGates {nP m : Nat} (l : CPLineq (nP + m)) :
    List (Fin nP) → List (MRCGate nP) × MRCWire nP → List (MRCGate nP) × MRCWire nP
  | [], st => st
  | k :: ks, (gAcc, wAcc) =>
      let ck : ℚ := ((max (0 : Int) (l.coeffs (splitPVar nP m k)) : Int) : ℚ)
      have hcnn : 0 ≤ ck := by
        have h0 : (0 : Int) ≤ max 0 (l.coeffs (splitPVar nP m k)) := le_max_left _ _
        dsimp only [ck]; exact_mod_cast h0
      let g : MRCGate nP := .binary (fun u v => u + ck * v) (add_mul_nonneg_rat hcnn) wAcc (.var k)
      buildPosPLinGates l ks (gAcc ++ [g], .gate gAcc.length)

private theorem mrc_append1_valid {n : Nat} {gs : List (MRCGate n)} {g : MRCGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    let gs1 := gs ++ [g]
    ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
  intro gs1 i hi
  dsimp only [gs1] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hg

private theorem mrc_snoc_getD {n : Nat} (a : Assignment n) (gs : List (MRCGate n))
    (g : MRCGate n) :
    (evalMRCGates a (gs ++ [g]) []).getD gs.length 0 = g.eval a (evalMRCGates a gs []) := by
  have hlen : (evalMRCGates a gs []).length = gs.length := by
    rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
  rw [evalMRCGates_append]
  dsimp only [evalMRCGates]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem buildPosPLinGates_spec {nP m : Nat} (l : CPLineq (nP + m))
    (ks : List (Fin nP)) (hnn : ∀ k ∈ ks, 0 ≤ l.coeffs (splitPVar nP m k)) :
    ∀ (gAcc : List (MRCGate nP)) (w0 : MRCWire nP) (base : Assignment nP → Int),
      w0.valid gAcc.length = true →
      (∀ (i : Nat) (hi : i < gAcc.length), gAcc[i].valid i = true) →
      (∀ a : Assignment nP, w0.eval a (evalMRCGates a gAcc []) = (base a : ℚ)) →
      let res := buildPosPLinGates l ks (gAcc, w0)
      res.1.length = gAcc.length + ks.length ∧
      (∀ a idx, idx < gAcc.length →
        (evalMRCGates a res.1 []).getD idx 0 = (evalMRCGates a gAcc []).getD idx 0) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ a : Assignment nP,
        res.2.eval a (evalMRCGates a res.1 []) =
          ((base a + intSum ks (fun k => if a k then l.coeffs (splitPVar nP m k) else 0) : Int) : ℚ)) := by
  induction ks with
  | nil =>
      intro gAcc w0 base hw0 hwf hev
      exact ⟨(Nat.add_zero _).symm, fun _ _ _ => rfl, hw0, hwf,
        fun a => by simpa [buildPosPLinGates, intSum_nil] using hev a⟩
  | cons k rest ih =>
      intro gAcc w0 base hw0 hwf hev
      have hck : 0 ≤ l.coeffs (splitPVar nP m k) := hnn k List.mem_cons_self
      let ck : ℚ := ((max (0 : Int) (l.coeffs (splitPVar nP m k)) : Int) : ℚ)
      have hcnn : 0 ≤ ck := by
        have h0 : (0 : Int) ≤ max 0 (l.coeffs (splitPVar nP m k)) := le_max_left _ _
        dsimp only [ck]; exact_mod_cast h0
      let g : MRCGate nP := .binary (fun u v => u + ck * v) (add_mul_nonneg_rat hcnn) w0 (.var k)
      have hg_val : g.valid gAcc.length = true := by
        dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      have hwf1 := mrc_append1_valid hwf hg_val
      have hw1 : (@MRCWire.gate nP gAcc.length).valid (gAcc ++ [g]).length = true := by
        simp only [MRCWire.valid, List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hck_eq : ck = ((l.coeffs (splitPVar nP m k) : Int) : ℚ) := by
        dsimp only [ck]; rw [max_eq_right hck]
      have hev1 : ∀ a : Assignment nP,
          (@MRCWire.gate nP gAcc.length).eval a (evalMRCGates a (gAcc ++ [g]) []) =
            ((base a + (if a k then l.coeffs (splitPVar nP m k) else 0) : Int) : ℚ) := by
        intro a
        dsimp only [MRCWire.eval]
        rw [mrc_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev a, hck_eq]
        change (base a : ℚ) + (l.coeffs (splitPVar nP m k) : ℚ) * boolToRat (a k) = _
        cases a k
        · simp [boolToRat]
        · simp [boolToRat, Int.cast_add]
      have hih := ih (fun k' hk' => hnn k' (List.mem_cons_of_mem _ hk'))
        (gAcc ++ [g]) (.gate gAcc.length)
        (fun a => base a + (if a k then l.coeffs (splitPVar nP m k) else 0)) hw1 hwf1 hev1
      dsimp only [buildPosPLinGates]
      refine ⟨by rw [hih.1, List.length_append, List.length_singleton, List.length_cons]; omega,
        fun a idx hidx => ?_, hih.2.2.1, hih.2.2.2.1,
        fun a => by rw [hih.2.2.2.2 a, intSum_cons, Int.add_assoc]⟩
      have hidx' : idx < (gAcc ++ [g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [hih.2.1 a idx hidx']
      have hlen : (evalMRCGates a gAcc []).length = gAcc.length := by
        rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
      rw [evalMRCGates_append]
      dsimp only [evalMRCGates]
      exact evalMRCGates_prefix_getD a [g] _ (hlen ▸ hidx)

/-- Compile one `SemQCPStep` into `MRCGate nP` additions and its output `MRCWire nP`. -/
private def semQCPInterpStep {nP m : Nat} (S : SplitQCPInstance nP m) (M_inf : Int)
    (st : List (MRCGate nP) × List (MRCWire nP) × List (CPLineq (nP + m)))
    (s : SemQCPStep (nP + m)) :
    List (MRCGate nP) × List (MRCWire nP) × List (CPLineq (nP + m)) :=
  let (gs, ws, prev) := st
  let lNew := s.ineq prev
  match s with
  | .axiomNonneg _ => (gs, ws ++ [.const 0], prev ++ [lNew])
  | .axiomUpper v =>
      (gs, ws ++ [.const (if isLeftPrivVar S v then 1 else 0)], prev ++ [lNew])
  | .axiomIneq l =>
      if decide (l ∈ S.ineqsA) then
        let (gs', wOut) := buildPosPLinGates l (List.finRange nP) (gs, .const (-((l.rhs : Int) : ℚ)))
        (gs', ws ++ [wOut], prev ++ [lNew])
      else
        (gs, ws ++ [.const 0], prev ++ [lNew])
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      let g : MRCGate nP := .binary (foldlMaxRatQ (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf)
        (fun _ _ _ _ h1 h2 => foldlMaxRatQ_mono _ _ _ M_inf h1 h2)
        (ws.getD i (.const 0)) (ws.getD j (.const 0))
      (gs ++ [g], ws ++ [.gate gs.length], prev ++ [lNew])
  | .univRed i u =>
      let l₀ := prev.getD i (.zero _)
      let δ : Int := if l₀.coeffs u < 0 then -l₀.coeffs u else 0
      if isLeftPrivVar S u then
        let g : MRCGate nP := .unary (fun x => x - ((δ : Int) : ℚ))
          (sub_const_mono_rat ((δ : Int) : ℚ)) (ws.getD i (.const 0))
        (gs ++ [g], ws ++ [.gate gs.length], prev ++ [lNew])
      else
        (gs, ws ++ [ws.getD i (.const 0)], prev ++ [lNew])

/-- Extract the Boolean-valued `MonotoneRealCircuit nP` from `π : SemQCPProof S.toQCP` under
`S.pNonnegInA` (BCMS Theorems 13 & 22). -/
def extractSemQCPMRC_posA {nP m : Nat} (S : SplitQCPInstance nP m)
    (π : SemQCPProof S.toQCP) : MonotoneRealCircuit nP :=
  let allLines := semQCPRun [] π.steps
  let M_inf : Int := 4 * (linesMagBound allLines : Int)
  let (gs, ws, _) := π.steps.foldl (semQCPInterpStep S M_inf) ([], [], [])
  let wLast := ws.getD (π.steps.length - 1) (.const 0)
  let gBool : MRCGate nP := .unary (fun x => if (0 : ℚ) ≤ x then 1 else 0) thresh_zero_mono_rat wLast
  { gates := gs ++ [gBool]
    output := .gate gs.length }

/-- Soundness and `O((nP + 1) · |π|)` size bound for `extractSemQCPMRC_posA` under `S.pNonnegInA`
(BCMS Theorems 13 & 22). -/
theorem extractSemQCPMRC_posA_spec {nP m : Nat} (S : SplitQCPInstance nP m)
    (hpA : S.pNonnegInA) (π : SemQCPProof S.toQCP) :
    let C := extractSemQCPMRC_posA S π
    C.WellFormed ∧
    C.size ≤ (nP + 1) * π.size + 1 ∧
    ∀ a : Assignment nP,
      (C.eval a = 0 ∨ C.eval a = 1) ∧
      (C.eval a = 0 → (S.leftQCP a).eval = false) ∧
      (C.eval a = 1 → (S.rightQCP a).eval = false) := by
  let allLines := semQCPRun [] π.steps
  let M_inf : Int := 4 * (linesMagBound allLines : Int)
  have hfold : ∀ (ss : List (SemQCPStep (nP + m)))
      (gs0 : List (MRCGate nP)) (ws0 : List (MRCWire nP)) (prev0 : List (CPLineq (nP + m)))
      (cs0 : Assignment nP → List Int),
      ws0.length = prev0.length →
      (∀ a, (cs0 a).length = prev0.length) →
      (∀ w ∈ ws0, w.valid gs0.length = true) →
      (∀ (i : Nat) (hi : i < gs0.length), gs0[i].valid i = true) →
      (∀ (a : Assignment nP) (i : Nat), i < prev0.length →
        (ws0.getD i (.const 0)).eval a (evalMRCGates a gs0 []) = (((cs0 a).getD i 0 : Int) : ℚ)) →
      semQCPStepsValid false S.toQCP prev0 ss →
      let res := ss.foldl (semQCPInterpStep S M_inf) (gs0, ws0, prev0)
      res.2.2 = semQCPRun prev0 ss ∧
      res.1.length ≤ gs0.length + (nP + 1) * ss.length ∧
      res.2.1.length = (semQCPRun prev0 ss).length ∧
      (∀ w ∈ res.2.1, w.valid res.1.length = true) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ (a : Assignment nP) (k : Nat), k < (semQCPRun prev0 ss).length →
        (res.2.1.getD k (.const 0)).eval a (evalMRCGates a res.1 []) =
          (((evalQCPC1Neg S M_inf a ss prev0 (cs0 a)).getD k 0 : Int) : ℚ)) := by
    intro ss
    induction ss with
    | nil =>
        intro gs0 ws0 prev0 cs0 hwp _ hwfW hwfG hev _
        refine ⟨rfl, by simp, hwp, hwfW, hwfG, fun a k hk => hev a k hk⟩
    | cons s rest ih =>
        intro gs0 ws0 prev0 cs0 hwp hcp hwfW hwfG hev ⟨hs_val, hrest_val⟩
        let stepRes := semQCPInterpStep S M_inf (gs0, ws0, prev0) s
        let gs1 := stepRes.1
        let ws1 := stepRes.2.1
        let prev1 := prev0 ++ [s.ineq prev0]
        let cs1 : Assignment nP → List Int :=
          fun a => cs0 a ++ [qcpStepC1Neg S M_inf a prev0 (cs0 a) s]
        have hprev1_eq : stepRes.2.2 = prev1 := by
          cases s with
          | axiomNonneg _ => rfl
          | axiomUpper _ => rfl
          | axiomIneq l =>
              dsimp only [stepRes, semQCPInterpStep, prev1]
              by_cases hl : l ∈ S.ineqsA <;> simp [hl]
          | semInfer _ _ _ => rfl
          | univRed _ u =>
              dsimp only [stepRes, semQCPInterpStep]
              cases isLeftPrivVar S u <;> rfl
        have hstep_inv :
            gs1.length ≤ gs0.length + (nP + 1) ∧
            ws1.length = prev1.length ∧
            (∀ w ∈ ws1, w.valid gs1.length = true) ∧
            (∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true) ∧
            (∀ (a : Assignment nP) (idx : Nat), idx < prev1.length →
              (ws1.getD idx (.const 0)).eval a (evalMRCGates a gs1 []) =
                (((cs1 a).getD idx 0 : Int) : ℚ)) := by
          -- Helper when `gs1 = gs0` and a single constant/copied wire `wNew` is appended
          have hno_gate : ∀ (wNew : MRCWire nP),
              gs1 = gs0 → ws1 = ws0 ++ [wNew] → wNew.valid gs0.length = true →
              (∀ a, wNew.eval a (evalMRCGates a gs0 []) =
                ((qcpStepC1Neg S M_inf a prev0 (cs0 a) s : Int) : ℚ)) →
              gs1.length ≤ gs0.length + (nP + 1) ∧
              ws1.length = prev1.length ∧
              (∀ w ∈ ws1, w.valid gs1.length = true) ∧
              (∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true) ∧
              (∀ (a : Assignment nP) (idx : Nat), idx < prev1.length →
                (ws1.getD idx (.const 0)).eval a (evalMRCGates a gs1 []) =
                  (((cs1 a).getD idx 0 : Int) : ℚ)) := by
            intro wNew hgs hws hwv hwev
            refine ⟨by rw [hgs]; omega, by rw [hws]; simp [prev1, hwp], fun w hw => ?_,
              hgs ▸ hwfG, fun a idx hidx => ?_⟩
            · rw [hws, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · rw [hgs]; exact hwfW w hw
              · rw [hgs]; exact hwv
            · rw [List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < prev0.length
              · have hltw : idx < ws0.length := hwp ▸ hlt
                have hltc : idx < (cs0 a).length := (hcp a) ▸ hlt
                rw [hws, hgs]
                simp only [cs1, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hltw, List.getElem?_append_left hltc]
                exact hev a idx hlt
              · have heq : idx = prev0.length := by omega
                subst heq
                rw [hws, hgs]
                have hL : (ws0 ++ [wNew]).getD prev0.length (.const 0) = wNew := by
                  rw [← hwp]; simp [List.getD_eq_getElem?_getD]
                have hR : (cs1 a).getD prev0.length 0 = qcpStepC1Neg S M_inf a prev0 (cs0 a) s := by
                  dsimp only [cs1]; rw [← hcp a]; simp [List.getD_eq_getElem?_getD]
                rw [hL, hR, hwev a]
          -- Helper when `gs1 = gs0 ++ [g]` (1 new gate) and `ws1 = ws0 ++ [.gate gs0.length]`
          have hone_gate : ∀ (g : MRCGate nP),
              gs1 = gs0 ++ [g] → ws1 = ws0 ++ [.gate gs0.length] → g.valid gs0.length = true →
              (∀ a, g.eval a (evalMRCGates a gs0 []) =
                ((qcpStepC1Neg S M_inf a prev0 (cs0 a) s : Int) : ℚ)) →
              gs1.length ≤ gs0.length + (nP + 1) ∧
              ws1.length = prev1.length ∧
              (∀ w ∈ ws1, w.valid gs1.length = true) ∧
              (∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true) ∧
              (∀ (a : Assignment nP) (idx : Nat), idx < prev1.length →
                (ws1.getD idx (.const 0)).eval a (evalMRCGates a gs1 []) =
                  (((cs1 a).getD idx 0 : Int) : ℚ)) := by
            intro g hgs hws hgv hgev
            have hwf1 := mrc_append1_valid hwfG hgv
            refine ⟨by rw [hgs, List.length_append, List.length_singleton]; omega,
              by rw [hws]; simp [prev1, hwp], fun w hw => ?_, hgs ▸ hwf1, fun a idx hidx => ?_⟩
            · rw [hws, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact MRCWire.valid_mono
                  (by rw [hgs, List.length_append]; exact Nat.le_add_right _ _) (hwfW w hw)
              · rw [hgs, MRCWire.valid, List.length_append, List.length_singleton]
                exact decide_eq_true (Nat.lt_succ_self _)
            · rw [List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < prev0.length
              · have hltw : idx < ws0.length := hwp ▸ hlt
                have hltc : idx < (cs0 a).length := (hcp a) ▸ hlt
                rw [hws, List.getD_eq_getElem?_getD, List.getElem?_append_left hltw,
                  ← List.getD_eq_getElem?_getD]
                have hc_eq : (cs1 a).getD idx 0 = (cs0 a).getD idx 0 := by
                  simp [cs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hltc]
                rw [hc_eq, ← hev a idx hlt, hgs]
                have hwv := hwfW (ws0.getD idx (.const 0)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some]
                  exact List.getElem_mem hltw)
                exact MRCWire.eval_append a gs0 [g] hwv
              · have heq : idx = prev0.length := by omega
                subst heq
                have hL : ws1.getD prev0.length (.const 0) = .gate gs0.length := by
                  rw [hws, ← hwp]; simp [List.getD_eq_getElem?_getD]
                have hR : (cs1 a).getD prev0.length 0 = qcpStepC1Neg S M_inf a prev0 (cs0 a) s := by
                  dsimp only [cs1]; rw [← hcp a]; simp [List.getD_eq_getElem?_getD]
                rw [hL, hR, hgs]
                dsimp only [MRCWire.eval]
                rw [mrc_snoc_getD, hgev a]
          cases s with
          | axiomNonneg v =>
              exact hno_gate (.const 0) rfl rfl rfl (fun _ => rfl)
          | axiomUpper v =>
              refine hno_gate (.const (if isLeftPrivVar S v then 1 else 0)) rfl rfl rfl fun _ => ?_
              dsimp only [MRCWire.eval, qcpStepC1Neg]
              cases isLeftPrivVar S v <;> rfl
          | axiomIneq l =>
              by_cases hlA : l ∈ S.ineqsA
              · have hsp := buildPosPLinGates_spec l (List.finRange nP)
                  (fun k _ => hpA l hlA k) gs0 (.const (-((l.rhs : Int) : ℚ)))
                  (fun _ => -l.rhs) rfl hwfG (fun _ => by simp [MRCWire.eval])
                have hgs1_eq : gs1 =
                    (buildPosPLinGates l (List.finRange nP) (gs0, .const (-((l.rhs : Int) : ℚ)))).1 := by
                  dsimp only [gs1, stepRes, semQCPInterpStep]; simp [hlA]
                have hws1_eq : ws1 = ws0 ++
                    [(buildPosPLinGates l (List.finRange nP) (gs0, .const (-((l.rhs : Int) : ℚ)))).2] := by
                  dsimp only [ws1, stepRes, semQCPInterpStep]; simp [hlA]
                refine ⟨by rw [hgs1_eq, hsp.1, List.length_finRange]; omega,
                  by rw [hws1_eq]; simp [prev1, hwp], fun w hw => ?_, hgs1_eq ▸ hsp.2.2.2.1,
                  fun a idx hidx => ?_⟩
                · rw [hws1_eq, List.mem_append, List.mem_singleton] at hw
                  rcases hw with hw | rfl
                  · exact MRCWire.valid_mono (by rw [hgs1_eq, hsp.1]; omega) (hwfW w hw)
                  · rw [hgs1_eq]; exact hsp.2.2.1
                · rw [List.length_append, List.length_singleton] at hidx
                  by_cases hlt : idx < prev0.length
                  · have hltw : idx < ws0.length := hwp ▸ hlt
                    have hltc : idx < (cs0 a).length := (hcp a) ▸ hlt
                    rw [hws1_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hltw,
                      ← List.getD_eq_getElem?_getD]
                    have hc_eq : (cs1 a).getD idx 0 = (cs0 a).getD idx 0 := by
                      simp [cs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hltc]
                    rw [hc_eq, ← hev a idx hlt, hgs1_eq]
                    have hwv := hwfW (ws0.getD idx (.const 0)) (by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some]
                      exact List.getElem_mem hltw)
                    cases hw : ws0.getD idx (.const 0) with
                    | const _ => rfl
                    | var _ => rfl
                    | gate gIdx =>
                        dsimp only [MRCWire.eval]
                        rw [hw, MRCWire.valid, decide_eq_true_eq] at hwv
                        exact hsp.2.1 a gIdx hwv
                  · have heq : idx = prev0.length := by omega
                    subst heq
                    have hL : ws1.getD prev0.length (.const 0) =
                        (buildPosPLinGates l (List.finRange nP)
                          (gs0, .const (-((l.rhs : Int) : ℚ)))).2 := by
                      rw [hws1_eq, ← hwp]; simp [List.getD_eq_getElem?_getD]
                    have hR : (cs1 a).getD prev0.length 0 = lhsP l a - l.rhs := by
                      dsimp only [cs1, qcpStepC1Neg]; rw [← hcp a]
                      simp [List.getD_eq_getElem?_getD, hlA]
                    rw [hL, hR, hgs1_eq, hsp.2.2.2.2 a]
                    change ((-l.rhs + lhsP l a : Int) : ℚ) = ((lhsP l a - l.rhs : Int) : ℚ)
                    congr 1; omega
              · refine hno_gate (.const 0)
                  (by dsimp only [gs1, stepRes, semQCPInterpStep]; simp [hlA])
                  (by dsimp only [ws1, stepRes, semQCPInterpStep]; simp [hlA])
                  rfl fun _ => ?_
                dsimp only [MRCWire.eval, qcpStepC1Neg]; simp [hlA]
          | semInfer i j concl =>
              have hi_lt : i < prev0.length := hs_val.1
              have hj_lt : j < prev0.length := hs_val.2.1
              have hiw : i < ws0.length := hwp ▸ hi_lt
              have hjw : j < ws0.length := hwp ▸ hj_lt
              let l₁ := prev0.getD i (.zero _)
              let l₂ := prev0.getD j (.zero _)
              let g : MRCGate nP := .binary (foldlMaxRatQ (lhsQ S l₁) (lhsQ S l₂) (lhsQ S concl) M_inf)
                (fun _ _ _ _ h1 h2 => foldlMaxRatQ_mono _ _ _ M_inf h1 h2)
                (ws0.getD i (.const 0)) (ws0.getD j (.const 0))
              have hgv : g.valid gs0.length = true := by
                have hw1 := hwfW (ws0.getD i (.const 0)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                  exact List.getElem_mem hiw)
                have hw2 := hwfW (ws0.getD j (.const 0)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
                  exact List.getElem_mem hjw)
                dsimp only [g, MRCGate.valid]; rw [hw1, hw2]; rfl
              refine hone_gate g rfl rfl hgv fun a => ?_
              dsimp only [g, MRCGate.eval, qcpStepC1Neg]
              rw [hev a i hi_lt, hev a j hj_lt]
              exact foldlMaxRatQ_eq_cast _ _ _ M_inf _ _
          | univRed i u =>
              have hi_lt : i < prev0.length := hs_val.1
              have hiw : i < ws0.length := hwp ▸ hi_lt
              have hw1 : (ws0.getD i (.const 0)).valid gs0.length = true := hwfW _ (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                exact List.getElem_mem hiw)
              let l₀ := prev0.getD i (.zero _)
              let δ : Int := if l₀.coeffs u < 0 then -l₀.coeffs u else 0
              cases hL : isLeftPrivVar S u with
              | true =>
                  let g : MRCGate nP := .unary (fun x => x - ((δ : Int) : ℚ))
                    (sub_const_mono_rat ((δ : Int) : ℚ)) (ws0.getD i (.const 0))
                  refine hone_gate g
                    (by dsimp only [gs1, stepRes, semQCPInterpStep]; simp [hL, g, δ, l₀])
                    (by dsimp only [ws1, stepRes, semQCPInterpStep]; simp [hL])
                    hw1 fun a => ?_
                  dsimp only [g, MRCGate.eval, qcpStepC1Neg, δ, l₀]
                  rw [hL, hev a i hi_lt]
                  simp only [↓reduceIte, Int.cast_sub]
              | false =>
                  refine hno_gate (ws0.getD i (.const 0))
                    (by dsimp only [gs1, stepRes, semQCPInterpStep]; simp [hL])
                    (by dsimp only [ws1, stepRes, semQCPInterpStep]; simp [hL])
                    hw1 fun a => ?_
                  dsimp only [qcpStepC1Neg]
                  rw [hL, hev a i hi_lt]
                  simp
        have hcp1 : ∀ a, (cs1 a).length = prev1.length := fun a => by
          simp [cs1, prev1, hcp a]
        have hih := ih gs1 ws1 prev1 cs1 hstep_inv.2.1 hcp1 hstep_inv.2.2.1 hstep_inv.2.2.2.1
          hstep_inv.2.2.2.2 hrest_val
        have hfold_step : (s :: rest).foldl (semQCPInterpStep S M_inf) (gs0, ws0, prev0) =
            rest.foldl (semQCPInterpStep S M_inf) (gs1, ws1, prev1) := by
          change rest.foldl (semQCPInterpStep S M_inf) (gs1, ws1, stepRes.2.2) = _
          rw [hprev1_eq]
        rw [hfold_step]
        refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun a k hk => hih.2.2.2.2.2 a k hk⟩
        have hle1 := hstep_inv.1
        have hle2 := hih.2.1
        rw [List.length_cons, Nat.mul_succ]
        omega
  -- Instantiate at `([], [], [])` and check the final threshold gate!
  have hrun := hfold π.steps [] [] [] (fun _ => []) rfl (fun _ => rfl)
    (fun _ h => by cases h) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  let res := π.steps.foldl (semQCPInterpStep S M_inf) ([], [], [])
  let gs := res.1
  let ws := res.2.1
  let lastIdx := π.steps.length - 1
  have hpos_steps : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hall_len : allLines.length = π.steps.length := by
    dsimp only [allLines]; rw [semQCPRun_length]; simp
  have hlast_lt_all : lastIdx < allLines.length := by omega
  have hlast_lt_ws : lastIdx < ws.length := by rw [hrun.2.2.1]; exact hlast_lt_all
  let wLast := ws.getD lastIdx (.const 0)
  have hwLast_val : wLast.valid gs.length = true := hrun.2.2.2.1 wLast (by
    dsimp only [wLast]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt_ws, Option.getD_some]
    exact List.getElem_mem hlast_lt_ws)
  let gBool : MRCGate nP := .unary (fun x => if (0 : ℚ) ≤ x then 1 else 0) thresh_zero_mono_rat wLast
  let C := extractSemQCPMRC_posA S π
  have hC_eq : C = { gates := gs ++ [gBool], output := .gate gs.length } := rfl
  have hC_wf : C.WellFormed := by
    rw [hC_eq]
    refine ⟨?_, mrc_append1_valid hrun.2.2.2.2.1 hwLast_val⟩
    simp only [MRCWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  have hC_sz : C.size ≤ (nP + 1) * π.size + 1 := by
    rw [hC_eq]
    dsimp only [MonotoneRealCircuit.size, SemQCPProof.size]
    rw [List.length_append, List.length_singleton]
    have hle : gs.length ≤ 0 + (nP + 1) * π.steps.length := hrun.2.1
    omega
  refine ⟨hC_wf, hC_sz, fun a => ?_⟩
  have hdual := semQCP_dual_bounds S π.steps π.valid a lastIdx hlast_lt_all
  let c1Last := (evalQCPC1Neg S M_inf a π.steps [] []).getD lastIdx 0
  let c2Last := (evalQCPC2 S M_inf a π.steps [] []).getD lastIdx 0
  have hwLast_ev : wLast.eval a (evalMRCGates a gs []) = ((c1Last : Int) : ℚ) :=
    hrun.2.2.2.2.2 a lastIdx hlast_lt_all
  have hC_ev : C.eval a = if (0 : ℚ) ≤ ((c1Last : Int) : ℚ) then 1 else 0 := by
    rw [hC_eq]
    dsimp only [MonotoneRealCircuit.eval, MRCWire.eval]
    rw [mrc_snoc_getD]
    dsimp only [gBool, MRCGate.eval]
    rw [hwLast_ev]
  -- Extract contradiction properties of `lLast := allLines.getD lastIdx (.zero _)`
  let lLast := allLines.getD lastIdx (.zero _)
  have hcontra : lLast.isContradiction = true := π.last_contra
  dsimp only [CPLineq.isContradiction] at hcontra
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcontra
  have hlLast_c0 : ∀ v : Fin (nP + m), lLast.coeffs v = 0 := fun v =>
    eq_of_beq (hcontra.1 v (List.mem_finRange v))
  have hlLast_P0 : lhsP lLast a = 0 :=
    intSum_eq_zero fun k _ => by rw [hlLast_c0]; cases a k <;> rfl
  have hlLast_Q0 : ∀ y, lhsQ S lLast y = 0 := fun y =>
    intSum_eq_zero fun j _ => by rw [hlLast_c0]; cases (!S.isRight j && y j) <;> rfl
  have hlLast_R0 : ∀ z, lhsR S lLast z = 0 := fun z =>
    intSum_eq_zero fun j _ => by rw [hlLast_c0]; cases (S.isRight j && z j) <;> rfl
  refine ⟨by rw [hC_ev]; split_ifs <;> simp,
    fun hC0 => ?_, fun hC1 => ?_⟩
  · -- `C.eval a = 0` implies `c1Last < 0`, contradicting `(S.leftQCP a).eval = true`!
    rw [hC_ev] at hC0
    have hlt0 : c1Last < 0 := by
      by_cases h0 : (0 : ℚ) ≤ ((c1Last : Int) : ℚ)
      · simp only [h0, ↓reduceIte] at hC0; norm_num at hC0
      · have hq : ¬((0 : Int) ≤ c1Last) := fun hi => h0 (by exact_mod_cast hi)
        omega
    cases hevL : (S.leftQCP a).eval with
    | false => rfl
    | true =>
        exfalso
        have hge0 := hdual.2.2.2.1 hevL (fun _ => false)
        change -lhsQ S lLast _ ≤ c1Last at hge0
        rw [hlLast_Q0] at hge0
        omega
  · -- `C.eval a = 1` implies `0 ≤ c1Last`, so coupling `1 ≤ -c1Last + c2Last` forces `1 ≤ c2Last`,
    -- contradicting `(S.rightQCP a).eval = true` (`c2Last ≤ 0`)!
    rw [hC_ev] at hC1
    have hge0 : 0 ≤ c1Last := by
      by_cases h0 : (0 : ℚ) ≤ ((c1Last : Int) : ℚ)
      · exact_mod_cast h0
      · simp only [h0, ↓reduceIte] at hC1; norm_num at hC1
    cases hevR : (S.rightQCP a).eval with
    | false => rfl
    | true =>
        exfalso
        have hle0 := hdual.2.2.2.2 hevR (fun _ => false)
        have hcoup := hdual.2.2.1
        change c2Last ≤ lhsR S lLast _ at hle0
        change lLast.rhs - lhsP lLast a ≤ -c1Last + c2Last at hcoup
        rw [hlLast_R0] at hle0
        rw [hlLast_P0] at hcoup
        have hrhs1 := hcontra.2
        omega

/-! ### Polarity Duality (`pNonposInB` ↔ `pNonnegInA`) & Unified BCMS Theorems 12, 13, 22 -/

/-- Flip shared `p`-variables `x_k ↦ 1 - x_k` (`k < nP`) in a linear inequality `l : CPLineq (nP + m)`. -/
def flipPLineq (nP m : Nat) (l : CPLineq (nP + m)) : CPLineq (nP + m) where
  coeffs := fun v => if v.val < nP then -l.coeffs v else l.coeffs v
  rhs := l.rhs - intSum (List.finRange nP) (fun k => l.coeffs (splitPVar nP m k))

/-- Flip shared `p`-variables (`k < nP`) in a full assignment `Assignment (nP + m)`. -/
def flipPFullAssign (nP m : Nat) (fullA : Assignment (nP + m)) : Assignment (nP + m) :=
  fun v => if v.val < nP then !(fullA v) else fullA v

private theorem flipPFullAssign_invol (nP m : Nat) (fullA : Assignment (nP + m)) :
    flipPFullAssign nP m (flipPFullAssign nP m fullA) = fullA := by
  funext v; dsimp only [flipPFullAssign]
  by_cases hv : v.val < nP <;> simp [hv]

private theorem flipPLineq_eval (nP m : Nat) (l : CPLineq (nP + m))
    (fullA : Assignment (nP + m)) :
    (flipPLineq nP m l).eval fullA = l.eval (flipPFullAssign nP m fullA) := by
  have hlhs : (flipPLineq nP m l).lhs fullA +
      intSum (List.finRange nP) (fun k => l.coeffs (splitPVar nP m k)) =
      l.lhs (flipPFullAssign nP m fullA) := by
    dsimp only [CPLineq.lhs, flipPLineq, flipPFullAssign]
    rw [intSum_finRange_add_split nP m (nP + m) rfl,
      intSum_finRange_add_split nP m (nP + m) rfl,
      Int.add_right_comm, ← intSum_add]
    congr 1
    · refine intSum_congr fun k _ => ?_
      have hk : (⟨k.val, by omega⟩ : Fin (nP + m)).val < nP := k.isLt
      simp only [hk, ↓reduceIte, splitPVar]
      cases fullA ⟨k.val, by omega⟩ <;> simp
    · refine intSum_congr fun j _ => ?_
      have hnot : ¬((⟨nP + j.val, by omega⟩ : Fin (nP + m)).val < nP) := by dsimp; omega
      simp [hnot]
  have hrhs : (flipPLineq nP m l).rhs =
      l.rhs - intSum (List.finRange nP) (fun k => l.coeffs (splitPVar nP m k)) := rfl
  simp only [CPLineq.eval, hrhs]
  exact decide_eq_decide.mpr (by omega)

private theorem flipPLineq_cpUnivRed (nP m : Nat) (l : CPLineq (nP + m)) {u : Fin (nP + m)}
    (hu : ¬(u.val < nP)) :
    flipPLineq nP m (cpUnivRed l u) = cpUnivRed (flipPLineq nP m l) u := by
  have hc : (flipPLineq nP m (cpUnivRed l u)).coeffs =
      (cpUnivRed (flipPLineq nP m l) u).coeffs := by
    funext v; dsimp only [flipPLineq, cpUnivRed]
    by_cases hvu : v = u
    · subst hvu; simp [hu]
    · simp [hvu]
  have hr : (flipPLineq nP m (cpUnivRed l u)).rhs =
      (cpUnivRed (flipPLineq nP m l) u).rhs := by
    dsimp only [flipPLineq, cpUnivRed]
    simp only [hu, ↓reduceIte]
    have hsum_eq : intSum (List.finRange nP)
          (fun k => if splitPVar nP m k = u then 0 else l.coeffs (splitPVar nP m k)) =
        intSum (List.finRange nP) (fun k => l.coeffs (splitPVar nP m k)) :=
      intSum_congr fun k _ => by
        have hne : splitPVar nP m k ≠ u := fun h => hu (by rw [← h]; exact k.isLt)
        simp [hne]
    change (if l.coeffs u < 0 then l.rhs - l.coeffs u else l.rhs) -
        intSum (List.finRange nP)
          (fun k => if splitPVar nP m k = u then 0 else l.coeffs (splitPVar nP m k)) = _
    rw [hsum_eq]
    split_ifs <;> omega
  cases h1 : flipPLineq nP m (cpUnivRed l u) with | mk c1 r1 =>
  cases h2 : cpUnivRed (flipPLineq nP m l) u with | mk c2 r2 =>
  have h12c : c1 = c2 := by rw [h1, h2] at hc; exact hc
  have h12r : r1 = r2 := by rw [h1, h2] at hr; exact hr
  subst h12c; subst h12r; rfl

/-- Dual `SplitQCPInstance` swapping left (`A`) and right (`B`) while complementing all shared
`p`-variables (`pNonposInB` becomes `pNonnegInA`). -/
def SplitQCPInstance.dualFlip {nP m : Nat} (S : SplitQCPInstance nP m) : SplitQCPInstance nP m where
  privQuant := S.privQuant
  isRight := fun j => !S.isRight j
  ineqsA := S.ineqsB.map (flipPLineq nP m)
  ineqsB := S.ineqsA.map (flipPLineq nP m)
  wf_A := by
    intro l' hl' j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    have hnot : ¬(nP + j.val < nP) := by omega
    dsimp only [flipPLineq, splitPrivVar]
    simp only [hnot, ↓reduceIte]
    have hjf : S.isRight j = false := by revert hj; cases S.isRight j <;> simp
    exact S.wf_B l hl j hjf
  wf_B := by
    intro l' hl' j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    have hnot : ¬(nP + j.val < nP) := by omega
    dsimp only [flipPLineq, splitPrivVar]
    simp only [hnot, ↓reduceIte]
    have hjt : S.isRight j = true := by revert hj; cases S.isRight j <;> simp
    exact S.wf_A l hl j hjt

private theorem dualFlip_pNonnegInA {nP m : Nat} {S : SplitQCPInstance nP m}
    (hpB : S.pNonposInB) : S.dualFlip.pNonnegInA := by
  intro l' hl' k
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
  dsimp only [flipPLineq, splitPVar]
  simp only [k.isLt, ↓reduceIte]
  have := hpB l hl k
  dsimp only [splitPVar] at this
  omega

private theorem lhsP_flipPLineq {nP m : Nat} (l : CPLineq (nP + m)) (a : Assignment nP) :
    (flipPLineq nP m l).rhs - lhsP (flipPLineq nP m l) (flipAssign a) = l.rhs - lhsP l a := by
  dsimp only [flipPLineq, lhsP]
  rw [Int.sub_sub]
  congr 1
  rw [← intSum_add]
  refine intSum_congr fun k _ => ?_
  have hklt : (splitPVar nP m k).val < nP := k.isLt
  dsimp only [flipAssign]
  simp only [hklt, ↓reduceIte]
  cases a k <;> simp

private theorem dualFlip_leftQCP_eq {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) :
    S.dualFlip.leftQCP (flipAssign a) = S.rightQCP a := by
  dsimp only [SplitQCPInstance.leftQCP, SplitQCPInstance.rightQCP, SplitQCPInstance.dualFlip]
  have hq : (fun j : Fin m => if !S.isRight j then Quant.exist else S.privQuant j) =
      (fun j : Fin m => if S.isRight j then S.privQuant j else Quant.exist) := by
    funext j; cases S.isRight j <;> rfl
  have hi : (S.ineqsB.map (flipPLineq nP m)).map
      (fun l => ({ coeffs := fun j => if !S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
                   rhs := l.rhs - lhsP l (flipAssign a) } : CPLineq m)) =
      S.ineqsB.map
      (fun l => ({ coeffs := fun j => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
                   rhs := l.rhs - lhsP l a } : CPLineq m)) := by
    rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp]
    have hc : (fun j : Fin m =>
        if !S.isRight j then 0 else (flipPLineq nP m l).coeffs (splitPrivVar nP m j)) =
        (fun j : Fin m => if S.isRight j then l.coeffs (splitPrivVar nP m j) else 0) := by
      funext j
      have hnot : ¬(nP + j.val < nP) := by omega
      dsimp only [flipPLineq, splitPrivVar]
      simp only [hnot, ↓reduceIte]
      cases S.isRight j <;> rfl
    rw [hc, lhsP_flipPLineq]
  exact congrArg₂ QCPInstance.mk hq hi

private theorem dualFlip_rightQCP_eq {nP m : Nat} (S : SplitQCPInstance nP m)
    (a : Assignment nP) :
    S.dualFlip.rightQCP (flipAssign a) = S.leftQCP a := by
  dsimp only [SplitQCPInstance.leftQCP, SplitQCPInstance.rightQCP, SplitQCPInstance.dualFlip]
  have hq : (fun j : Fin m => if !S.isRight j then S.privQuant j else Quant.exist) =
      (fun j : Fin m => if S.isRight j then Quant.exist else S.privQuant j) := by
    funext j; cases S.isRight j <;> rfl
  have hi : (S.ineqsA.map (flipPLineq nP m)).map
      (fun l => ({ coeffs := fun j => if !S.isRight j then l.coeffs (splitPrivVar nP m j) else 0
                   rhs := l.rhs - lhsP l (flipAssign a) } : CPLineq m)) =
      S.ineqsA.map
      (fun l => ({ coeffs := fun j => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)
                   rhs := l.rhs - lhsP l a } : CPLineq m)) := by
    rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp]
    have hc : (fun j : Fin m =>
        if !S.isRight j then (flipPLineq nP m l).coeffs (splitPrivVar nP m j) else 0) =
        (fun j : Fin m => if S.isRight j then 0 else l.coeffs (splitPrivVar nP m j)) := by
      funext j
      have hnot : ¬(nP + j.val < nP) := by omega
      dsimp only [flipPLineq, splitPrivVar]
      simp only [hnot, ↓reduceIte]
      cases S.isRight j <;> rfl
    rw [hc, lhsP_flipPLineq]
  exact congrArg₂ QCPInstance.mk hq hi

/-- Translate one `SemQCPStep` across `flipPLineq nP m` with exact size preservation. -/
private def flipSemQCPStep (nP m : Nat) : SemQCPStep (nP + m) → SemQCPStep (nP + m)
  | .axiomNonneg v => if v.val < nP then .axiomUpper v else .axiomNonneg v
  | .axiomUpper v => if v.val < nP then .axiomNonneg v else .axiomUpper v
  | .axiomIneq l => .axiomIneq (flipPLineq nP m l)
  | .semInfer i j concl => .semInfer i j (flipPLineq nP m concl)
  | .univRed i u => .univRed i u

private theorem exists_flipSemQCPProof {nP m : Nat} {S : SplitQCPInstance nP m}
    (π : SemQCPProof S.toQCP) :
    ∃ πFlip : SemQCPProof S.dualFlip.toQCP, πFlip.size = π.size := by
  have htr : ∀ (ss : List (SemQCPStep (nP + m))) (prev : List (CPLineq (nP + m))),
      semQCPStepsValid false S.toQCP prev ss →
      semQCPStepsValid false S.dualFlip.toQCP (prev.map (flipPLineq nP m))
        (ss.map (flipSemQCPStep nP m)) ∧
      semQCPRun (prev.map (flipPLineq nP m)) (ss.map (flipSemQCPStep nP m)) =
        (semQCPRun prev ss).map (flipPLineq nP m) := by
    intro ss
    induction ss with
    | nil => intro _ _; exact ⟨trivial, rfl⟩
    | cons s rest ih =>
        intro prev ⟨hs_val, hrest_val⟩
        let pF := prev.map (flipPLineq nP m)
        have hgetD_map : ∀ idx < prev.length,
            pF.getD idx (.zero _) = flipPLineq nP m (prev.getD idx (.zero _)) := by
          intro idx hidx
          have hidxF : idx < pF.length := by simp [pF, hidx]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem hidxF, Option.getD_some, pF, List.getElem_map]
        have hineq_and_val :
            (flipSemQCPStep nP m s).ineq pF = flipPLineq nP m (s.ineq prev) ∧
            (flipSemQCPStep nP m s).Valid false S.dualFlip.toQCP pF := by
          cases s with
          | axiomNonneg v =>
              dsimp only [flipSemQCPStep, SemQCPStep.ineq]
              by_cases hv : v.val < nP
              · simp only [hv, ↓reduceIte]
                refine ⟨?_, trivial⟩
                dsimp only [SemQCPStep.ineq, flipPLineq]
                have hc : (fun w : Fin (nP + m) => if w == v then (-1 : Int) else 0) =
                    (fun w : Fin (nP + m) => if w.val < nP then -(if w == v then 1 else 0)
                     else if w == v then 1 else 0) := by
                  funext w; by_cases h1 : w = v
                  · subst h1; simp [hv]
                  · simp [h1]
                have hr : (-1 : Int) =
                    0 - intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (1 : Int) else 0) := by
                  have hveq : v = splitPVar nP m ⟨v.val, hv⟩ := Fin.ext rfl
                  rw [hveq, intSum_finRange_split
                    (fun k => if splitPVar nP m k == splitPVar nP m ⟨v.val, hv⟩ then (1 : Int) else 0)
                    ⟨v.val, hv⟩]
                  have hz : intSum (List.finRange nP)
                      (fun k => if k == ⟨v.val, hv⟩ then 0
                        else if splitPVar nP m k == splitPVar nP m ⟨v.val, hv⟩ then (1 : Int) else 0) = 0 :=
                    intSum_eq_zero fun k _ => by
                      by_cases hk : k = ⟨v.val, hv⟩
                      · subst hk; simp
                      · have hne : splitPVar nP m k ≠ splitPVar nP m ⟨v.val, hv⟩ :=
                          fun h => hk (Fin.ext (by have := congrArg Fin.val h; exact this))
                        simp [hk, hne]
                  rw [hz]; simp
                exact congrArg₂ CPLineq.mk hc hr
              · simp only [hv, ↓reduceIte]
                refine ⟨?_, trivial⟩
                dsimp only [SemQCPStep.ineq, flipPLineq]
                have hc : (fun w : Fin (nP + m) => if w == v then (1 : Int) else 0) =
                    (fun w : Fin (nP + m) => if w.val < nP then -(if w == v then 1 else 0)
                     else if w == v then 1 else 0) := by
                  funext w; by_cases h1 : w = v
                  · subst h1; simp [hv]
                  · simp [h1]
                have hr : (0 : Int) =
                    0 - intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (1 : Int) else 0) := by
                  have hz : intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (1 : Int) else 0) = 0 :=
                    intSum_eq_zero fun k _ => by
                      have hne : splitPVar nP m k ≠ v := fun h => hv (by rw [← h]; exact k.isLt)
                      simp [hne]
                  rw [hz]; omega
                exact congrArg₂ CPLineq.mk hc hr
          | axiomUpper v =>
              dsimp only [flipSemQCPStep, SemQCPStep.ineq]
              by_cases hv : v.val < nP
              · simp only [hv, ↓reduceIte]
                refine ⟨?_, trivial⟩
                dsimp only [SemQCPStep.ineq, flipPLineq]
                have hc : (fun w : Fin (nP + m) => if w == v then (1 : Int) else 0) =
                    (fun w : Fin (nP + m) => if w.val < nP then -(if w == v then -1 else 0)
                     else if w == v then -1 else 0) := by
                  funext w; by_cases h1 : w = v
                  · subst h1; simp [hv]
                  · simp [h1]
                have hr : (0 : Int) =
                    -1 - intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (-1 : Int) else 0) := by
                  have hveq : v = splitPVar nP m ⟨v.val, hv⟩ := Fin.ext rfl
                  rw [hveq, intSum_finRange_split
                    (fun k => if splitPVar nP m k == splitPVar nP m ⟨v.val, hv⟩ then (-1 : Int) else 0)
                    ⟨v.val, hv⟩]
                  have hz : intSum (List.finRange nP)
                      (fun k => if k == ⟨v.val, hv⟩ then 0
                        else if splitPVar nP m k == splitPVar nP m ⟨v.val, hv⟩ then (-1 : Int) else 0) = 0 :=
                    intSum_eq_zero fun k _ => by
                      by_cases hk : k = ⟨v.val, hv⟩
                      · subst hk; simp
                      · have hne : splitPVar nP m k ≠ splitPVar nP m ⟨v.val, hv⟩ :=
                          fun h => hk (Fin.ext (by have := congrArg Fin.val h; exact this))
                        simp [hk, hne]
                  rw [hz]; simp
                exact congrArg₂ CPLineq.mk hc hr
              · simp only [hv, ↓reduceIte]
                refine ⟨?_, trivial⟩
                dsimp only [SemQCPStep.ineq, flipPLineq]
                have hc : (fun w : Fin (nP + m) => if w == v then (-1 : Int) else 0) =
                    (fun w : Fin (nP + m) => if w.val < nP then -(if w == v then -1 else 0)
                     else if w == v then -1 else 0) := by
                  funext w; by_cases h1 : w = v
                  · subst h1; simp [hv]
                  · simp [h1]
                have hr : (-1 : Int) =
                    -1 - intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (-1 : Int) else 0) := by
                  have hz : intSum (List.finRange nP)
                      (fun k => if splitPVar nP m k == v then (-1 : Int) else 0) = 0 :=
                    intSum_eq_zero fun k _ => by
                      have hne : splitPVar nP m k ≠ v := fun h => hv (by rw [← h]; exact k.isLt)
                      simp [hne]
                  rw [hz]; omega
                exact congrArg₂ CPLineq.mk hc hr
          | axiomIneq l =>
              refine ⟨rfl, ?_⟩
              dsimp only [flipSemQCPStep, SemQCPStep.Valid, SplitQCPInstance.toQCP,
                SplitQCPInstance.dualFlip]
              rcases List.mem_append.mp hs_val with hlA | hlB
              · exact List.mem_append_right _ (List.mem_map_of_mem hlA)
              · exact List.mem_append_left _ (List.mem_map_of_mem hlB)
          | semInfer i j concl =>
              obtain ⟨hi, hj, hsem⟩ := hs_val
              refine ⟨rfl, ⟨by simp [pF, hi], by simp [pF, hj], fun fullA h1 h2 => ?_⟩⟩
              rw [hgetD_map i hi, flipPLineq_eval] at h1
              rw [hgetD_map j hj, flipPLineq_eval] at h2
              rw [flipPLineq_eval]
              exact hsem _ h1 h2
          | univRed i u =>
              obtain ⟨hi, hu_univ, hprec, _⟩ := hs_val
              have hu_not_lt : ¬(u.val < nP) := by
                intro hlt
                dsimp only [SplitQCPInstance.toQCP] at hu_univ
                simp only [hlt, ↓reduceDIte] at hu_univ
                cases hu_univ
              refine ⟨?_, ⟨by simp [pF, hi], hu_univ, fun x hx hex => ?_, fun h => by cases h⟩⟩
              · dsimp only [flipSemQCPStep, SemQCPStep.ineq]
                rw [hgetD_map i hi, flipPLineq_cpUnivRed nP m _ hu_not_lt]
              · rw [hgetD_map i hi] at hx
                have hx0 : (prev.getD i (.zero _)).coeffs x ≠ 0 := by
                  dsimp only [flipPLineq] at hx
                  by_cases hlt : x.val < nP
                  · simp only [hlt, ↓reduceIte] at hx; omega
                  · simpa [hlt] using hx
                exact hprec x hx0 hex
        have hih := ih (prev ++ [s.ineq prev]) hrest_val
        rw [List.map_append, List.map_singleton] at hih
        dsimp only [pF] at hineq_and_val
        simp only [List.map_cons, semQCPStepsValid, semQCPRun, hineq_and_val.1]
        exact ⟨⟨hineq_and_val.2, hih.1⟩, hih.2⟩
  have hsp := htr π.steps [] π.valid
  have hsp2 : semQCPRun [] (π.steps.map (flipSemQCPStep nP m)) =
      (semQCPRun [] π.steps).map (flipPLineq nP m) := hsp.2
  refine ⟨{
    steps := π.steps.map (flipSemQCPStep nP m)
    valid := hsp.1
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_contra := by
      rw [List.length_map, hsp2]
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (semQCPRun [] π.steps).length := by
        rw [semQCPRun_length]; omega
      have hltF : π.steps.length - 1 < ((semQCPRun [] π.steps).map (flipPLineq nP m)).length := by
        rw [List.length_map]; exact hlt
      have hget : ((semQCPRun [] π.steps).map (flipPLineq nP m)).getD (π.steps.length - 1) (.zero _) =
          flipPLineq nP m ((semQCPRun [] π.steps).getD (π.steps.length - 1) (.zero _)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem hltF, Option.getD_some, List.getElem_map]
      rw [hget]
      let lLast := (semQCPRun [] π.steps).getD (π.steps.length - 1) (.zero _)
      have hc : lLast.isContradiction = true := π.last_contra
      dsimp only [CPLineq.isContradiction] at hc ⊢
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc ⊢
      have hc0 : ∀ v : Fin (nP + m), lLast.coeffs v = 0 := fun v =>
        eq_of_beq (hc.1 v (List.mem_finRange v))
      refine ⟨fun v _ => ?_, ?_⟩
      · dsimp only [flipPLineq]; rw [hc0 v]; split_ifs <;> rfl
      · dsimp only [flipPLineq]
        have hz : intSum (List.finRange nP) (fun k => lLast.coeffs (splitPVar nP m k)) = 0 :=
          intSum_eq_zero fun k _ => hc0 _
        dsimp only [lLast] at hc
        rw [hz]; have := hc.2; omega
  }, List.length_map _⟩

/-- **BCMS Theorem 22 (Quantified Linear-Inequality Form — `semQCP_ineq_monotone_real_interpolation`):**
For every `SplitQCPInstance nP m` satisfying either `S.pNonnegInA` or `S.pNonposInB`, every
`SemQCPProof S.toQCP` yields an explicit well-formed, Boolean-valued (`∈ {0, 1}`)
`MonotoneRealCircuit nP` of size `≤ (nP + 1) * π.size + 1` interpolating between `S.leftQCP` and
`S.rightQCP`. -/
theorem semQCP_ineq_monotone_real_interpolation {nP m : Nat} (S : SplitQCPInstance nP m)
    (hmono : S.pNonnegInA ∨ S.pNonposInB) (π : SemQCPProof S.toQCP) :
    ∃ C : MonotoneRealCircuit nP,
      C.WellFormed ∧
      C.size ≤ (nP + 1) * π.size + 1 ∧
      ∀ a : Assignment nP,
        (C.eval a = 0 ∨ C.eval a = 1) ∧
        (C.eval a = 0 → (S.leftQCP a).eval = false) ∧
        (C.eval a = 1 → (S.rightQCP a).eval = false) := by
  rcases hmono with hpA | hpB
  · exact ⟨extractSemQCPMRC_posA S π, extractSemQCPMRC_posA_spec S hpA π⟩
  · obtain ⟨πFlip, hπ_sz⟩ := exists_flipSemQCPProof π
    let C0 := extractSemQCPMRC_posA S.dualFlip πFlip
    obtain ⟨hwf0, hsz0, hev0⟩ :=
      extractSemQCPMRC_posA_spec S.dualFlip (dualFlip_pNonnegInA hpB) πFlip
    let C := dualMRC C0
    have hdual_sp := dualMRC_spec C0
    have hC_sz : C.size ≤ (nP + 1) * π.size + 1 := by
      change (dualMRC C0).size ≤ (nP + 1) * π.size + 1
      rw [hdual_sp.1, ← hπ_sz]
      exact hsz0
    refine ⟨C, hdual_sp.2.1 hwf0, hC_sz, fun a => ?_⟩
    obtain ⟨hb0, hL0, hR0⟩ := hev0 (flipAssign a)
    have hC_ev : C.eval a = 1 - C0.eval (flipAssign a) := hdual_sp.2.2.2 hwf0 a
    refine ⟨?_, fun hC0 => ?_, fun hC1 => ?_⟩
    · rcases hb0 with h0 | h1
      · rw [hC_ev, h0]; norm_num
      · rw [hC_ev, h1]; norm_num
    · have hC0_1 : C0.eval (flipAssign a) = 1 := by linarith
      rw [← dualFlip_rightQCP_eq S a]
      exact hR0 hC0_1
    · have hC0_0 : C0.eval (flipAssign a) = 0 := by linarith
      rw [← dualFlip_leftQCP_eq S a]
      exact hL0 hC0_0

/-- **BCMS Theorems 12 & 13 (`qcp_ineq_monotone_real_interpolation`):**
Syntactic `CP+∀red` inherits monotone real feasible interpolation with identical circuit size
`≤ (nP + 1) * π.size + 1` via `qcp_to_semQCP`. -/
theorem qcp_ineq_monotone_real_interpolation {nP m : Nat} (S : SplitQCPInstance nP m)
    (hmono : S.pNonnegInA ∨ S.pNonposInB) (π : QCPProof S.toQCP) :
    ∃ C : MonotoneRealCircuit nP,
      C.WellFormed ∧
      C.size ≤ (nP + 1) * π.size + 1 ∧
      ∀ a : Assignment nP,
        (C.eval a = 0 ∨ C.eval a = 1) ∧
        (C.eval a = 0 → (S.leftQCP a).eval = false) ∧
        (C.eval a = 1 → (S.rightQCP a).eval = false) := by
  obtain ⟨C, hwf, hsz, hev⟩ :=
    semQCP_ineq_monotone_real_interpolation S hmono (qcp_to_semQCP π)
  rw [qcp_to_semQCP_size] at hsz
  exact ⟨C, hwf, hsz, hev⟩

/-! ## Section 3: Unconditional `CliqueCoClique` Exponential Lower Bounds
    (BCMS Definition 14, Theorem 15, Corollaries 16 & 23) -/

/-- **BCMS Definition 14 (`InCliqueCoCliqueClass`):**
A split quantified linear inequality instance `S : SplitQCPInstance (n * n) m` over shared edge
variables `p : Fin (n * n)` belongs to `CliqueCoClique_{n, k}` when:
1. Shared edge variables `p` satisfy monotone polarity (`S.pNonnegInA ∨ S.pNonposInB`),
2. The left sub-QBF `S.leftQCP a` evaluates to `true` iff `a` contains a `k`-clique (`hasClique n k a`),
3. The right sub-QBF `S.rightQCP a` evaluates to `true` iff `a` contains no `k`-clique (`¬ hasClique n k a`). -/
def InCliqueCoCliqueClass (n k : Nat) {m : Nat} (S : SplitQCPInstance (n * n) m) : Prop :=
  (S.pNonnegInA ∨ S.pNonposInB) ∧
  ∀ a : Assignment (n * n),
    ((S.leftQCP a).eval = true ↔ hasClique n k a) ∧
    ((S.rightQCP a).eval = true ↔ ¬ hasClique n k a)

/-- General quantified `Clique–Coloring` lower-bound reduction from `SemQCPProof` to
`StrictlySeparatesMRCCliqueColoring` via `semQCP_ineq_monotone_real_interpolation`. -/
theorem semQCP_extracts_clique_coloring_separator {n k m : Nat}
    (S : SplitQCPInstance (n * n) m) (hmono : S.pNonnegInA ∨ S.pNonposInB)
    (hclique : ∀ K : Finset (Fin n), K.card = k → (S.leftQCP (cliqueAssign K)).eval = true)
    (hcolor : ∀ col : Fin n → Fin (k - 1), (S.rightQCP (coloringAssign col)).eval = true)
    (π : SemQCPProof S.toQCP) :
    ∃ C : MonotoneRealCircuit (n * n),
      C.WellFormed ∧
      C.size ≤ (n * n + 1) * π.size + 1 ∧
      StrictlySeparatesMRCCliqueColoring n k C := by
  obtain ⟨C, hwf, hsz, hev⟩ := semQCP_ineq_monotone_real_interpolation S hmono π
  refine ⟨C, hwf, hsz, strictlySeparatesMRCCliqueColoring_of_separates ⟨fun K hK => ?_, fun col => ?_⟩⟩
  · obtain ⟨hb, h0, _⟩ := hev (cliqueAssign K)
    rcases hb with hc0 | hc1
    · exfalso; have hf := h0 hc0; rw [hclique K hK] at hf; cases hf
    · rw [hc1]
  · obtain ⟨hb, _, h1⟩ := hev (coloringAssign col)
    rcases hb with hc0 | hc1
    · rw [hc0]
    · exfalso; have hf := h1 hc1; rw [hcolor col] at hf; cases hf

/-- **BCMS Theorem 15 & Corollary 23 (`semQCP_cliqueCoClique_exp_lb`):**
For every `t ≥ 2`, `n ≥ 2048 * t ^ 8`, and `k = t ^ 2 + 1`, every quantified formula `S` in
`InCliqueCoCliqueClass n (t ^ 2 + 1)` requires exponential refutation size
`2 ^ t ≤ (n * n + 1) * π.size + 1` (`2 ^ Ω(n ^ {1/8})`) in semantic `semCP+∀red`. -/
theorem semQCP_cliqueCoClique_exp_lb {t n m : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    {S : SplitQCPInstance (n * n) m} (hS : InCliqueCoCliqueClass n (t ^ 2 + 1) S)
    (π : SemQCPProof S.toQCP) :
    2 ^ t ≤ (n * n + 1) * π.size + 1 := by
  obtain ⟨C, _, hsz, hsep⟩ := semQCP_extracts_clique_coloring_separator S hS.1
    (fun K hK => (hS.2 (cliqueAssign K)).1.mpr (hasClique_cliqueAssign hK))
    (fun col => (hS.2 (coloringAssign col)).2.mpr (not_hasClique_coloringAssign (by omega) col))
    π
  exact Nat.le_trans (monotone_real_circuit_clique_coloring_exp_lb ht hn hsep) hsz

/-- **BCMS Theorem 15 & Corollary 16 (`qcp_cliqueCoClique_exp_lb`):**
For every `t ≥ 2`, `n ≥ 2048 * t ^ 8`, and `k = t ^ 2 + 1`, every quantified formula `S` in
`InCliqueCoCliqueClass n (t ^ 2 + 1)` requires exponential refutation size
`2 ^ t ≤ (n * n + 1) * π.size + 1` in syntactic `CP+∀red`. -/
theorem qcp_cliqueCoClique_exp_lb {t n m : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    {S : SplitQCPInstance (n * n) m} (hS : InCliqueCoCliqueClass n (t ^ 2 + 1) S)
    (π : QCPProof S.toQCP) :
    2 ^ t ≤ (n * n + 1) * π.size + 1 := by
  have h := semQCP_cliqueCoClique_exp_lb ht hn hS (qcp_to_semQCP π)
  rwa [qcp_to_semQCP_size] at h

/-- **Tightened BCMS Corollary 23 (`semQCP_cliqueCoClique_tight_exp_lb`):**
Tightened `2 ^ Ω((n / log^2 n) ^ {1/6})` exponential lower bound for `semCP+∀red` across every
formula in `InCliqueCoCliqueClass n (t ^ 2 + 1)` for `t ≥ 2` and
`1024 * t ^ 6 * (log2 t + 4) ^ 2 ≤ n`. -/
theorem semQCP_cliqueCoClique_tight_exp_lb {t n m : Nat} (ht : 2 ≤ t)
    (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    {S : SplitQCPInstance (n * n) m} (hS : InCliqueCoCliqueClass n (t ^ 2 + 1) S)
    (π : SemQCPProof S.toQCP) :
    2 ^ t ≤ (n * n + 1) * π.size + 1 := by
  obtain ⟨C, _, hsz, hsep⟩ := semQCP_extracts_clique_coloring_separator S hS.1
    (fun K hK => (hS.2 (cliqueAssign K)).1.mpr (hasClique_cliqueAssign hK))
    (fun col => (hS.2 (coloringAssign col)).2.mpr (not_hasClique_coloringAssign (by omega) col))
    π
  exact Nat.le_trans (monotone_real_circuit_clique_coloring_tight_exp_lb ht hn hsep) hsz

/-- **Tightened BCMS Corollary 16 (`qcp_cliqueCoClique_tight_exp_lb`):**
Tightened `2 ^ Ω((n / log^2 n) ^ {1/6})` exponential lower bound for syntactic `CP+∀red` across
every formula in `InCliqueCoCliqueClass n (t ^ 2 + 1)`. -/
theorem qcp_cliqueCoClique_tight_exp_lb {t n m : Nat} (ht : 2 ≤ t)
    (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    {S : SplitQCPInstance (n * n) m} (hS : InCliqueCoCliqueClass n (t ^ 2 + 1) S)
    (π : QCPProof S.toQCP) :
    2 ^ t ≤ (n * n + 1) * π.size + 1 := by
  have h := semQCP_cliqueCoClique_tight_exp_lb ht hn hS (qcp_to_semQCP π)
  rwa [qcp_to_semQCP_size] at h

/-! ### Explicit Genuine-QBF `PCNF` & `SplitQCPInstance` Witnessing `CliqueCoClique` -/

/-- Exact Boolean equivalence `(clauseToCPLineq c).eval a = c.eval a` for every `c : Clause N`. -/
theorem clauseToCPLineq_eval_eq {N : Nat} (c : Clause N) (a : Assignment N) :
    (clauseToCPLineq c).eval a = c.eval a := by
  let Φ := embedExistentialCNF ([c] : CNF N)
  have hlen : Φ.qprefix.length = N := embedExistentialCNF_qprefix_length ([c] : CNF N)
  have h1 := qclauseToCPLineq_embedExistential ([c] : CNF N) c
  let a' : Assignment Φ.qprefix.length := fun i => a (Fin.cast hlen i)
  have h2 : (castCPLineq hlen.symm (clauseToCPLineq c)).eval a' = (clauseToCPLineq c).eval a := by
    rw [castCPLineq_eval]
    exact congrArg (clauseToCPLineq c).eval (funext fun v => by simp [a'])
  have hmem : clauseToQClause c ∈ Φ.matrix := by simp [Φ, embedExistentialCNF]
  rw [← h2, ← h1, qclauseToCPLineq_eval_iff Φ.wf_prefix (Φ.wf_matrix _ hmem) a']
  have hvar : ∀ v : Fin N, liftPrefixAssign Φ a' v.val = a v := by
    intro v
    have hmem_v : v.val ∈ prefixVars Φ.qprefix := by
      dsimp only [Φ, embedExistentialCNF, embedExistentialPrefix, prefixVars]
      rw [List.map_map]
      exact List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩
    have hlt_lvl : levelOf Φ.qprefix v.val < Φ.qprefix.length :=
      levelOf_lt_length_iff_mem_vars.mpr hmem_v
    have hget := (embedExistentialCNF_qprefix_getElem ([c] : CNF N) _ hlt_lvl)
    have hget2 : (Φ.qprefix[levelOf Φ.qprefix v.val]'hlt_lvl).2 = v.val := by
      have hp : ∀ (P : Prefix) (w : Nat) (h : levelOf P w < P.length), (P[levelOf P w]'h).2 = w := by
        intro P
        induction P with
        | nil => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
        | cons hd tl ih =>
            intro w h; rcases hd with ⟨q0, w0⟩
            dsimp only [levelOf] at h ⊢
            by_cases hww : w = w0
            · subst hww; simp
            · simp only [hww, ↓reduceIte] at h ⊢
              have hlt' : levelOf tl w < tl.length := by simp at h; omega
              have hs : 1 + levelOf tl w = levelOf tl w + 1 := Nat.add_comm _ _
              simp only [hs, List.getElem_cons_succ]
              exact ih w hlt'
      exact hp Φ.qprefix v.val hlt_lvl
    have hlvl_eq : levelOf Φ.qprefix v.val = v.val := by
      have hfst : (Φ.qprefix[levelOf Φ.qprefix v.val]'hlt_lvl).2 = levelOf Φ.qprefix v.val :=
        congrArg Prod.snd hget
      omega
    dsimp only [liftPrefixAssign, a']
    simp only [hlt_lvl, ↓reduceDIte]
    exact congrArg a (Fin.ext hlvl_eq)
  have hcl : ∀ xs : Clause N,
      (clauseToQClause xs).eval (liftPrefixAssign Φ a') = xs.eval a := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l ls ih =>
        rcases l with ⟨lv, lsgn⟩
        simp only [clauseToQClause, List.map, QClause.eval, Clause.eval, List.any_cons,
          QLit.eval, Lit.eval, litToQLit]
        rw [hvar lv]
        exact congrArg _ ih
  exact hcl c

/-- Build a closed `PCNF` over variables `0 .. N - 1` from a prefix quantifier map
`quant : Fin N → Quant` and a propositional matrix `cnf : CNF N`. -/
def indexedCNFToPCNF {N : Nat} (quant : Fin N → Quant) (cnf : CNF N) : PCNF where
  qprefix := (List.finRange N).map (fun v => (quant v, v.val))
  matrix := cnf.map clauseToQClause
  wf_prefix := by
    rw [List.map_map]
    have heq : (Prod.snd ∘ fun v : Fin N => (quant v, v.val)) = Fin.val := rfl
    rw [heq]
    exact (List.nodup_finRange N).map fun _ _ h => Fin.ext h
  wf_matrix := by
    intro qc hqc ql hql
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hqc
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hql
    rw [List.map_map]
    exact List.mem_map.mpr ⟨l.var, List.mem_finRange l.var, rfl⟩

/-- Prefix length of `indexedCNFToPCNF quant cnf` equals `N`. -/
@[simp] theorem indexedCNFToPCNF_qprefix_length {N : Nat} (quant : Fin N → Quant) (cnf : CNF N) :
    (indexedCNFToPCNF quant cnf).qprefix.length = N := by
  simp [indexedCNFToPCNF]

/-- Size-preserving bidirectional transport of `SemQCPProof` and `QCPProof` between
`pcnfToQCP (indexedCNFToPCNF quant cnf)` and `{ quant := quant, ineqs := cnf.map clauseToCPLineq }`. -/
theorem pcnfToQCP_indexedCNFToPCNF_equiv {N : Nat} (quant : Fin N → Quant) (cnf : CNF N) :
    let Φ := indexedCNFToPCNF quant cnf;
    let G0 : QCPInstance N := { quant := quant, ineqs := cnf.map clauseToCPLineq };
    (∀ π : SemQCPProof (pcnfToQCP Φ), ∃ π' : SemQCPProof G0, π'.size = π.size) ∧
    (∀ π : QCPProof (pcnfToQCP Φ), ∃ π' : QCPProof G0, π'.size = π.size) := by
  intro Φ G0
  have hlen : Φ.qprefix.length = N := indexedCNFToPCNF_qprefix_length quant cnf
  have hget : ∀ (i : Nat) (hi : i < Φ.qprefix.length),
      Φ.qprefix[i]'hi = (quant ⟨i, hlen ▸ hi⟩, i) := by
    intro i hi
    dsimp only [Φ, indexedCNFToPCNF] at hi ⊢
    simp [List.getElem_map, List.getElem_finRange]
  have hF_eq : pcnfToQCP Φ =
      { quant := fun i => G0.quant (Fin.cast hlen i)
        ineqs := G0.ineqs.map (castCPLineq hlen.symm) } := by
    dsimp only [pcnfToQCP, G0]
    have hq : (fun i : Fin Φ.qprefix.length => (Φ.qprefix[i.val]'i.isLt).1) =
        fun i => quant (Fin.cast hlen i) := by
      funext i; rw [hget i.val i.isLt]; rfl
    have hi : Φ.matrix.map (qclauseToCPLineq Φ) =
        (cnf.map clauseToCPLineq).map (castCPLineq hlen.symm) := by
      have hm_eq : Φ.matrix = cnf.map clauseToQClause := rfl
      rw [hm_eq, List.map_map, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      dsimp only [Function.comp]
      have hcoeffs : ∀ i : Fin Φ.qprefix.length,
          (qclauseToCPLineq Φ (clauseToQClause c)).coeffs i =
            (castCPLineq hlen.symm (clauseToCPLineq c)).coeffs i := by
        intro i
        dsimp only [qclauseToCPLineq, castCPLineq, clauseToCPLineq, clauseToQClause]
        rw [intSum_map]
        refine intSum_congr fun l _ => ?_
        rcases l with ⟨lv, ls⟩
        have hg2 : (Φ.qprefix[i.val]'i.isLt).2 = i.val := by rw [hget i.val i.isLt]
        rw [hg2]
        change (if lv.val == i.val then if ls then (1 : Int) else -1 else 0) =
          (if lv == Fin.cast hlen i then if ls then 1 else -1 else 0)
        by_cases hv : lv.val = i.val
        · have hfin : lv = Fin.cast hlen i := Fin.ext hv
          rw [beq_iff_eq.mpr hv, beq_iff_eq.mpr hfin]
        · have hfin : lv ≠ Fin.cast hlen i := fun hf => hv (congrArg Fin.val hf)
          rw [beq_eq_false_iff_ne.mpr hv, beq_eq_false_iff_ne.mpr hfin]
      have hrhs : (qclauseToCPLineq Φ (clauseToQClause c)).rhs =
          (castCPLineq hlen.symm (clauseToCPLineq c)).rhs := by
        dsimp only [qclauseToCPLineq, castCPLineq, clauseToCPLineq, clauseToQClause]
        rw [intSum_map]; rfl
      cases h1 : qclauseToCPLineq Φ (clauseToQClause c) with | mk c1 r1 =>
      cases h2 : castCPLineq hlen.symm (clauseToCPLineq c) with | mk c2 r2 =>
      have hc : c1 = c2 := funext fun i => by have := hcoeffs i; rw [h1, h2] at this; exact this
      have hr : r1 = r2 := by rw [h1, h2] at hrhs; exact hrhs
      subst hc; subst hr; rfl
    exact congrArg₂ QCPInstance.mk hq hi
  have hcast : ∀ (m : Nat) (hm : m = N) (G : QCPInstance m),
      G = { quant := fun i => G0.quant (Fin.cast hm i)
            ineqs := G0.ineqs.map (castCPLineq hm.symm) } →
      (∀ π : SemQCPProof G, ∃ π' : SemQCPProof G0, π'.size = π.size) ∧
      (∀ π : QCPProof G, ∃ π' : QCPProof G0, π'.size = π.size) := by
    intro m hm G hG
    subst hm
    have hG' : G = G0 := by
      rw [hG]
      have hid : G0.ineqs.map (castCPLineq rfl) = G0.ineqs := List.map_id'' castCPLineq_rfl _
      rw [hid]; cases G0; rfl
    subst hG'
    exact ⟨fun π => ⟨π, rfl⟩, fun π => ⟨π, rfl⟩⟩
  exact hcast Φ.qprefix.length hlen (pcnfToQCP Φ) hF_eq

/-- Pair index `(x, y) ↦ x * B + y` into `Fin (A * B)`. -/
def ccPairIdx {A B : Nat} (x : Fin A) (y : Fin B) : Fin (A * B) :=
  ⟨x.val * B + y.val, by
    calc x.val * B + y.val < x.val * B + B := Nat.add_lt_add_left y.isLt _
      _ = (x.val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ A * B := Nat.mul_le_mul_right B x.isLt⟩

/-- First projection `z / B` out of `Fin (A * B)`. -/
def ccUnpairFst {A B : Nat} (z : Fin (A * B)) : Fin A :=
  ⟨z.val / B, by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hp
      · exact False.elim (Nat.not_lt_zero z.val (by simpa using z.isLt))
      · exact hp
    have hzlt : z.val < B * A := calc
      z.val < A * B := z.isLt
      _ = B * A := Nat.mul_comm A B
    exact Nat.div_lt_of_lt_mul hzlt⟩

/-- Second projection `z % B` out of `Fin (A * B)`. -/
def ccUnpairSnd {A B : Nat} (z : Fin (A * B)) : Fin B :=
  ⟨z.val % B, by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hp
      · exact False.elim (Nat.not_lt_zero z.val (by simpa using z.isLt))
      · exact hp
    exact Nat.mod_lt z.val hB⟩

/-- `ccUnpairFst` recovers the first component of `ccPairIdx x y`. -/
@[simp] theorem ccUnpairFst_pairIdx {A B : Nat} (x : Fin A) (y : Fin B) :
    ccUnpairFst (ccPairIdx x y) = x := by
  apply Fin.ext
  dsimp only [ccUnpairFst, ccPairIdx]
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [Nat.mul_comm x.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt y.isLt, Nat.add_zero]

/-- `ccUnpairSnd` recovers the second component of `ccPairIdx x y`. -/
@[simp] theorem ccUnpairSnd_pairIdx {A B : Nat} (x : Fin A) (y : Fin B) :
    ccUnpairSnd (ccPairIdx x y) = y := by
  apply Fin.ext
  dsimp only [ccUnpairSnd, ccPairIdx]
  rw [Nat.mul_comm x.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

/-- Re-pairing `(ccUnpairFst z, ccUnpairSnd z)` recovers `z`. -/
@[simp] theorem ccPairIdx_unpair {A B : Nat} (z : Fin (A * B)) :
    ccPairIdx (ccUnpairFst z) (ccUnpairSnd z) = z := by
  apply Fin.ext
  dsimp only [ccPairIdx, ccUnpairFst, ccUnpairSnd]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Number of existential witness variables `w` in the right (`B`) sub-QBF of `CliqueCoClique`:
`k` row-empty witnesses + `(k * n) * k` column-collision witnesses + `(k * n) * (k * n)`
missing-edge witnesses. -/
abbrev ccNumW (n k : Nat) : Nat := k + (k * n) * k + (k * n) * (k * n)

/-- Total number of private variables (`q`, `r`, `w`) in `cliqueCoCliqueSplitQCP n k`. -/
abbrev ccPrivCount (n k : Nat) : Nat := k * n + (k * n + ccNumW n k)

/-- Total number of QBF variables (`p`, `q`, `r`, `w`) in `cliqueCoCliquePCNF n k`. -/
abbrev ccTotalQBFVars (n k : Nat) : Nat := n * n + ccPrivCount n k

/-- Shared edge variable `p_{u, v}` in `Fin (ccTotalQBFVars n k)`. -/
def ccQBFVarP (n k : Nat) (u v : Fin n) : Fin (ccTotalQBFVars n k) :=
  splitPVar (n * n) (ccPrivCount n k) (edgeVar n u v)

/-- Left existential clique-slot variable `q_{i, u}` in `Fin (ccTotalQBFVars n k)`. -/
def ccQBFVarQ (n k : Nat) (i : Fin k) (u : Fin n) : Fin (ccTotalQBFVars n k) :=
  splitPrivVar (n * n) (ccPrivCount n k)
    ⟨(ccPairIdx i u).val, by have := (ccPairIdx i u).isLt; dsimp only [ccPrivCount]; omega⟩

/-- Right universal matrix variable `r_{i, u}` in `Fin (ccTotalQBFVars n k)`. -/
def ccQBFVarR (n k : Nat) (i : Fin k) (u : Fin n) : Fin (ccTotalQBFVars n k) :=
  splitPrivVar (n * n) (ccPrivCount n k)
    ⟨k * n + (ccPairIdx i u).val, by have := (ccPairIdx i u).isLt; dsimp only [ccPrivCount]; omega⟩

/-- Right existential witness variable `w` indexed by `wIdx : Fin (ccNumW n k)`. -/
def ccQBFVarW (n k : Nat) (wIdx : Fin (ccNumW n k)) : Fin (ccTotalQBFVars n k) :=
  splitPrivVar (n * n) (ccPrivCount n k)
    ⟨k * n + (k * n + wIdx.val), by have := wIdx.isLt; dsimp only [ccPrivCount]; omega⟩

/-- Row-emptiness witness index `w1_i` in `Fin (ccNumW n k)`. -/
def ccW1Idx (n k : Nat) (i : Fin k) : Fin (ccNumW n k) :=
  ⟨i.val, by have := i.isLt; dsimp only [ccNumW]; omega⟩

/-- Column-collision witness index `w2_{i, j, u}` in `Fin (ccNumW n k)`. -/
def ccW2Idx (n k : Nat) (i j : Fin k) (u : Fin n) : Fin (ccNumW n k) :=
  ⟨k + (ccPairIdx (ccPairIdx i u) j).val, by
    have := (ccPairIdx (ccPairIdx i u) j).isLt; dsimp only [ccNumW]; omega⟩

/-- Missing-edge witness index `w3_{i, j, u, v}` in `Fin (ccNumW n k)`. -/
def ccW3Idx (n k : Nat) (i j : Fin k) (u v : Fin n) : Fin (ccNumW n k) :=
  ⟨k + (k * n) * k + (ccPairIdx (ccPairIdx i u) (ccPairIdx j v)).val, by
    have := (ccPairIdx (ccPairIdx i u) (ccPairIdx j v)).isLt; dsimp only [ccNumW]; omega⟩

/-- Left (`A`) CNF clauses over `(p, q)` encoding `∃ q. IsCliqueMatrix n k p q`, with `p` occurring
strictly positively. -/
def ccQBFClausesA (n k : Nat) : CNF (ccTotalQBFVars n k) :=
  -- 1. Row non-emptiness: `⋁_{u < n} q_{i, u}` for each `i < k`
  ((List.finRange k).map fun i =>
    (List.finRange n).map fun u => ⟨ccQBFVarQ n k i u, true⟩) ++
  -- 2. Column disjointness: `¬q_{i, u} ∨ ¬q_{j, u}` for `i ≠ j` and `u < n`
  ((List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      if i ≠ j then
        (List.finRange n).map fun u =>
          [⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j u, false⟩]
      else []) ++
  -- 3. Clique edges: `¬q_{i, u} ∨ ¬q_{j, v} ∨ p_{u, v}` for `i ≠ j` and `u ≠ v`
  ((List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      if i ≠ j then
        (List.finRange n).flatMap fun u =>
          (List.finRange n).flatMap fun v =>
            if u ≠ v then
              [[⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j v, false⟩,
                ⟨ccQBFVarP n k u v, true⟩]]
            else []
      else [])

/-- Right (`B`) CNF clauses over `(p, r, w)` encoding `∀ r ∃ w. ¬IsCliqueMatrix n k p r`, with `p`
occurring strictly negatively. -/
def ccQBFClausesB (n k : Nat) : CNF (ccTotalQBFVars n k) :=
  -- 1. `w1_i` guards: `¬w1_i ∨ ¬r_{i, u}` for all `i < k, u < n`
  ((List.finRange k).flatMap fun i =>
    (List.finRange n).map fun u =>
      [⟨ccQBFVarW n k (ccW1Idx n k i), false⟩, ⟨ccQBFVarR n k i u, false⟩]) ++
  -- 2. `w2_{i, j, u}` guards: disabled if `i = j`, else forces `r_{i, u}` and `r_{j, u}`
  ((List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      (List.finRange n).flatMap fun u =>
        let w := ccQBFVarW n k (ccW2Idx n k i j u)
        if i = j then
          [[⟨w, false⟩]]
        else
          [[⟨w, false⟩, ⟨ccQBFVarR n k i u, true⟩],
           [⟨w, false⟩, ⟨ccQBFVarR n k j u, true⟩]]) ++
  -- 3. `w3_{i, j, u, v}` guards: disabled if `i = j ∨ u = v`, else forces `r_{i, u} ∧ r_{j, v} ∧ ¬p_{u, v}`
  ((List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      (List.finRange n).flatMap fun u =>
        (List.finRange n).flatMap fun v =>
          let w := ccQBFVarW n k (ccW3Idx n k i j u v)
          if i = j ∨ u = v then
            [[⟨w, false⟩]]
          else
            [[⟨w, false⟩, ⟨ccQBFVarR n k i u, true⟩],
             [⟨w, false⟩, ⟨ccQBFVarR n k j v, true⟩],
             [⟨w, false⟩, ⟨ccQBFVarP n k u v, false⟩]]) ++
  -- 4. Master witness disjunction: `⋁_{wIdx < ccNumW n k} w_{wIdx}`
  [(List.finRange (ccNumW n k)).map fun wIdx => ⟨ccQBFVarW n k wIdx, true⟩]

private theorem ccQBFClausesA_var_bounds {n k : Nat} {c : Clause (ccTotalQBFVars n k)}
    (hc : c ∈ ccQBFClausesA n k) {l : Lit (ccTotalQBFVars n k)} (hl : l ∈ c) :
    l.var.val < n * n + k * n ∧ (l.var.val < n * n → l.sign = true) := by
  dsimp only [ccQBFClausesA] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      have hlt := (ccPairIdx i u).isLt
      exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega, fun _ => rfl⟩
    · simp only [List.mem_flatMap] at h2
      obtain ⟨i, _, j, _, hm⟩ := h2
      split_ifs at hm with hij
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · have hlt := (ccPairIdx i u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (ccPairIdx j u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
      · cases hm
  · simp only [List.mem_flatMap] at h3
    obtain ⟨i, _, j, _, hm1⟩ := h3
    split_ifs at hm1 with hij
    · simp only [List.mem_flatMap] at hm1
      obtain ⟨u, _, v, _, hm2⟩ := hm1
      split_ifs at hm2 with huv
      · obtain rfl := List.mem_singleton.mp hm2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · have hlt := (ccPairIdx i u).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (ccPairIdx j v).isLt
          exact ⟨by dsimp [ccQBFVarQ, splitPrivVar]; omega,
            fun hp => False.elim (by dsimp [ccQBFVarQ, splitPrivVar] at hp; omega)⟩
        · have hlt := (edgeVar n u v).isLt
          exact ⟨by dsimp [ccQBFVarP, splitPVar]; omega, fun _ => rfl⟩
      · cases hm2
    · cases hm1

private theorem ccQBFClausesB_var_bounds {n k : Nat} {c : Clause (ccTotalQBFVars n k)}
    (hc : c ∈ ccQBFClausesB n k) {l : Lit (ccTotalQBFVars n k)} (hl : l ∈ c) :
    (l.var.val < n * n ∨ n * n + k * n ≤ l.var.val) ∧
    (l.var.val < n * n → l.sign = false) := by
  have hw_ok : ∀ wIdx : Fin (ccNumW n k),
      n * n + k * n ≤ (ccQBFVarW n k wIdx).val ∧ ¬((ccQBFVarW n k wIdx).val < n * n) := fun _ =>
    ⟨by dsimp [ccQBFVarW, splitPrivVar]; omega, by dsimp [ccQBFVarW, splitPrivVar]; omega⟩
  have hr_ok : ∀ (i : Fin k) (u : Fin n),
      n * n + k * n ≤ (ccQBFVarR n k i u).val ∧ ¬((ccQBFVarR n k i u).val < n * n) := fun _ _ =>
    ⟨by dsimp [ccQBFVarR, splitPrivVar]; omega, by dsimp [ccQBFVarR, splitPrivVar]; omega⟩
  dsimp only [ccQBFClausesB] at hc
  rcases List.mem_append.mp hc with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_flatMap] at h1
        obtain ⟨i, _, hm⟩ := h1
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
        · exact ⟨Or.inr (hr_ok i u).1, fun _ => rfl⟩
      · simp only [List.mem_flatMap] at h2
        obtain ⟨i, _, j, _, u, _, hm⟩ := h2
        split_ifs at hm with hij
        · obtain rfl := List.mem_singleton.mp hm
          obtain rfl := List.mem_singleton.mp hl
          exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
            · exact ⟨Or.inr (hr_ok _ u).1, fun hp => False.elim ((hr_ok _ u).2 hp)⟩
    · simp only [List.mem_flatMap] at h3
      obtain ⟨i, _, j, _, u, _, v, _, hm⟩ := h3
      split_ifs at hm with hdiag
      · obtain rfl := List.mem_singleton.mp hm
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
          · exact ⟨Or.inr (hr_ok i u).1, fun hp => False.elim ((hr_ok i u).2 hp)⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
          · exact ⟨Or.inr (hr_ok j v).1, fun hp => False.elim ((hr_ok j v).2 hp)⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨Or.inr (hw_ok _).1, fun _ => rfl⟩
          · exact ⟨Or.inl (edgeVar n u v).isLt, fun _ => rfl⟩
  · obtain rfl := List.mem_singleton.mp h4
    obtain ⟨wIdx, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨Or.inr (hw_ok wIdx).1, fun hp => False.elim ((hw_ok wIdx).2 hp)⟩

/-- Explicit polynomial-size (`O(k^2 n^2)`-clause) genuine-QBF `SplitQCPInstance` inhabiting
`InCliqueCoCliqueClass n k` with prefix `∃ p ∃ q ∀ r ∃ w` and satisfying **both** `pNonnegInA`
and `pNonposInB` (BCMS Definition 14). -/
def cliqueCoCliqueSplitQCP (n k : Nat) : SplitQCPInstance (n * n) (ccPrivCount n k) where
  privQuant := fun j => if k * n ≤ j.val && j.val < k * n + k * n then .univ else .exist
  isRight := fun j => decide (k * n ≤ j.val)
  ineqsA := (ccQBFClausesA n k).map clauseToCPLineq
  ineqsB := (ccQBFClausesB n k).map clauseToCPLineq
  wf_A := by
    intro l hl j hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hj_ge : k * n ≤ j.val := of_decide_eq_true hj
    dsimp only [clauseToCPLineq]
    refine intSum_eq_zero fun lt hlt => ?_
    have hlt_bd := (ccQBFClausesA_var_bounds hc hlt).1
    have hne : lt.var ≠ splitPrivVar (n * n) (ccPrivCount n k) j := fun h => by
      rw [h] at hlt_bd; dsimp only [splitPrivVar] at hlt_bd; omega
    rw [beq_eq_false_iff_ne.mpr hne]; simp
  wf_B := by
    intro l hl j hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hj_lt : j.val < k * n := by
      have := of_decide_eq_false hj; omega
    dsimp only [clauseToCPLineq]
    refine intSum_eq_zero fun lt hlt => ?_
    have hbd := (ccQBFClausesB_var_bounds hc hlt).1
    have hne : lt.var ≠ splitPrivVar (n * n) (ccPrivCount n k) j := fun h => by
      rw [h] at hbd; dsimp only [splitPrivVar] at hbd; omega
    rw [beq_eq_false_iff_ne.mpr hne]; simp

/-- Explicit closed `PCNF` representation `∃ p ∃ q ∀ r ∃ w. A(p, q) ∧ B(p, r, w)` of
`cliqueCoCliqueSplitQCP n k`, shared directly with `Frege+∀red` in BCMS Theorem 20. -/
def cliqueCoCliquePCNF (n k : Nat) : PCNF :=
  indexedCNFToPCNF (cliqueCoCliqueSplitQCP n k).toQCP.quant
    (ccQBFClausesA n k ++ ccQBFClausesB n k)

/-- `cliqueCoCliqueSplitQCP n k` satisfies both `pNonnegInA` and `pNonposInB`. -/
theorem cliqueCoCliqueSplitQCP_monotone_both (n k : Nat) :
    (cliqueCoCliqueSplitQCP n k).pNonnegInA ∧ (cliqueCoCliqueSplitQCP n k).pNonposInB := by
  have hsum_nn : ∀ {α : Type} (xs : List α) (f : α → Int),
      (∀ x ∈ xs, 0 ≤ f x) → 0 ≤ intSum xs f := by
    intro α xs f hf
    induction xs with
    | nil => simp [intSum_nil]
    | cons x rest ih =>
        rw [intSum_cons]
        have h1 := hf x List.mem_cons_self
        have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        omega
  have hsum_np : ∀ {α : Type} (xs : List α) (f : α → Int),
      (∀ x ∈ xs, f x ≤ 0) → intSum xs f ≤ 0 := by
    intro α xs f hf
    induction xs with
    | nil => simp [intSum_nil]
    | cons x rest ih =>
        rw [intSum_cons]
        have h1 := hf x List.mem_cons_self
        have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        omega
  constructor
  · intro l hl e
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    dsimp only [clauseToCPLineq]
    refine hsum_nn c _ fun lt hlt => ?_
    by_cases heq : lt.var = splitPVar (n * n) (ccPrivCount n k) e
    · have hsgn := (ccQBFClausesA_var_bounds hc hlt).2 (by rw [heq]; exact e.isLt)
      rw [beq_iff_eq.mpr heq, hsgn]; simp
    · rw [beq_eq_false_iff_ne.mpr heq]; simp
  · intro l hl e
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    dsimp only [clauseToCPLineq]
    refine hsum_np c _ fun lt hlt => ?_
    by_cases heq : lt.var = splitPVar (n * n) (ccPrivCount n k) e
    · have hsgn := (ccQBFClausesB_var_bounds hc hlt).2 (by rw [heq]; exact e.isLt)
      rw [beq_iff_eq.mpr heq, hsgn]; simp
    · rw [beq_eq_false_iff_ne.mpr heq]; simp

/-- Matrix witness predicate for `hasClique n k p`: each of the `k` rows selects at least one
vertex, distinct rows are column-disjoint, and vertices in distinct rows are connected in `p`. -/
def IsCliqueMatrix (n k : Nat) (p : Assignment (n * n)) (M : Fin k → Fin n → Bool) : Prop :=
  (∀ i : Fin k, ∃ u : Fin n, M i u = true) ∧
  (∀ i j : Fin k, i ≠ j → ∀ u : Fin n, ¬(M i u = true ∧ M j u = true)) ∧
  (∀ i j : Fin k, i ≠ j → ∀ u v : Fin n, u ≠ v → M i u = true → M j v = true →
    p (edgeVar n u v) = true)

/-- Exact equivalence `(∃ M, IsCliqueMatrix n k p M) ↔ hasClique n k p` for all `n, k : Nat`. -/
theorem exists_isCliqueMatrix_iff_hasClique (n k : Nat) (p : Assignment (n * n)) :
    (∃ M : Fin k → Fin n → Bool, IsCliqueMatrix n k p M) ↔ hasClique n k p := by
  constructor
  · rintro ⟨M, hrow, hcol, hedge⟩
    let f : Fin k → Fin n := fun i => Classical.choose (hrow i)
    have hfM : ∀ i : Fin k, M i (f i) = true := fun i => Classical.choose_spec (hrow i)
    have hfinj : Set.InjOn f (↑(Finset.univ : Finset (Fin k))) := by
      intro i _ j _ hij
      by_contra hne
      exact hcol i j hne (f i) ⟨hfM i, hij ▸ hfM j⟩
    let S : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image f
    have hcard : S.card = k := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn hfinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨S, hcard, fun u hu v hv huv => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (congrArg f h)
    exact hedge i j hij (f i) (f j) huv (hfM i) (hfM j)
  · rintro ⟨S, hScard, hSedge⟩
    let xs : List (Fin n) := S.sort (· ≤ ·)
    have hlen : xs.length = k := by rw [Finset.length_sort, hScard]
    have hnodup : xs.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hmemS : ∀ u ∈ xs, u ∈ S := fun u hu => (Finset.mem_sort (· ≤ ·)).mp hu
    let M : Fin k → Fin n → Bool := fun i u => decide (xs[i.val]'(hlen ▸ i.isLt) = u)
    refine ⟨M, fun i => ⟨xs[i.val]'(hlen ▸ i.isLt), decide_eq_true rfl⟩,
      fun i j hij u ⟨hi, hj⟩ => ?_, fun i j _ u v huv hi hj => ?_⟩
    · have hi' := of_decide_eq_true hi
      have hj' := of_decide_eq_true hj
      have heqIdx := (List.Nodup.getElem_inj_iff hnodup).mp (hi'.trans hj'.symm)
      exact hij (Fin.ext heqIdx)
    · have hi' := of_decide_eq_true hi
      have hj' := of_decide_eq_true hj
      have huS : u ∈ S := hmemS u (hi' ▸ List.getElem_mem (hlen ▸ i.isLt))
      have hvS : v ∈ S := hmemS v (hj' ▸ List.getElem_mem (hlen ▸ j.isLt))
      exact hSedge u huS v hvS huv

/-! ## Section 4: Exponential Separation `semCP+∀red ⊋_p CP+∀red` (BCMS Section 7) -/

/-- **BCMS Section 7 (`semQCP_exponentially_separates_from_qcp`):**
Semantic quantified Cutting Planes (`semCP+∀red`, including normal-form `NormalSemQCPProof`) is
exponentially stronger than syntactic `CP+∀red` (`QCPProof`): for every `t ≥ 2` and
`n ≥ 2048 * t ^ 8`, the `PCNF` family `embedExistentialCNF (fhl16F A)` admits polynomial-size
`SemQCPProof` and `NormalSemQCPProof` refutations while every syntactic `QCPProof` requires
exponential size `≥ 2 ^ t - poly(n)`. -/
theorem semQCP_exponentially_separates_from_qcp {t n : Nat} (ht : 2 ≤ t)
    (hn : 2048 * t ^ 8 ≤ n) :
    let k := t ^ 2 + 1;
    let A := (cliqueColoringSplitCNF n k).toCNF;
    let P := fhl16TotalLits A;
    let Φ := embedExistentialCNF (fhl16F A);
    (A.length ≤ 6 * n ^ 4 ∧ P ≤ 20 * n ^ 4 ∧
      cnfSize (fhl16F A) ≤ (A.length + P + 1) * (4 * P * P + 18)) ∧
    (∃ πsem : SemQCPProof (pcnfToQCP Φ),
      πsem.size ≤ (6 * (A.length + P) + 3) + (2 * A.length + 2 * P) * (4 * P * P + P + 6)) ∧
    (∃ πnorm : NormalSemQCPProof (pcnfToQCP Φ),
      πnorm.size ≤ (6 * (A.length + P) + 3) + (2 * A.length + 2 * P) * (4 * P * P + P + 6)) ∧
    (∀ π : QCPProof (pcnfToQCP Φ),
      2 ^ t ≤ π.size + (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3) := by
  intro k A P Φ
  obtain ⟨⟨hA_len, hP_le, hF_sz⟩, ⟨πsem0, hsem0_sz⟩, hcp_lb⟩ := fhl16_theorem12_separation ht hn
  have hemb := existCNFToQCP_equiv_pcnfToQCP_embed (fhl16F A)
  obtain ⟨qπsem, hqsem_sz⟩ := hemb.2.2 πsem0
  have hnorm_val : semQCPStepsValid true (pcnfToQCP Φ) [] qπsem.steps := by
    suffices hgen : ∀ (ss : List (SemQCPStep Φ.qprefix.length))
        (prev : List (CPLineq Φ.qprefix.length)),
        semQCPStepsValid false (pcnfToQCP Φ) prev ss →
        semQCPStepsValid true (pcnfToQCP Φ) prev ss from hgen qπsem.steps [] qπsem.valid
    intro ss
    induction ss with
    | nil => intro _ _; trivial
    | cons s rest ih =>
        intro prev ⟨hs, hr⟩
        refine ⟨?_, ih _ hr⟩
        cases s with
        | univRed i u =>
            exfalso
            have hu : (pcnfToQCP Φ).quant u = .univ := hs.2.1
            dsimp only [pcnfToQCP] at hu
            rw [embedExistentialCNF_qprefix_getElem (fhl16F A) u.val u.isLt] at hu
            cases hu
        | _ => exact hs
  let qπnorm : NormalSemQCPProof (pcnfToQCP Φ) :=
    { steps := qπsem.steps
      valid := hnorm_val
      nonempty := qπsem.nonempty
      last_contra := qπsem.last_contra }
  have hqnorm_sz : qπnorm.size = qπsem.size := rfl
  refine ⟨⟨hA_len, hP_le, hF_sz⟩,
    ⟨qπsem, hqsem_sz.symm ▸ hsem0_sz⟩,
    ⟨qπnorm, (hqnorm_sz.trans hqsem_sz).symm ▸ hsem0_sz⟩,
    fun qπ => ?_⟩
  obtain ⟨π0, hπ0_sz⟩ := hemb.2.1 qπ
  rw [← hπ0_sz]
  exact hcp_lb π0

end PNP.BCMS16QBFCPMonotoneInterpolation
