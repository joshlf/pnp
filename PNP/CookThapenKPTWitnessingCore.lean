/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedReplacementSchemaCore
import PNP.KPTStudentTeacherCore
import PNP.VTC0AndVNC1KPTWitnessing
import PNP.AC0ParityLowerBound
import PNP.ParisWilkieAC0FregeCore

/-!
# Cook–Thapen KPT Witnessing Refinement, `ParallelKPT`, & Unconditional `V⁰ ⊬ BB(Σ^B_0)`

This module formalizes the Cook–Thapen (*ACM Trans. Comput. Logic* 7(4):749–764, 2006,
`doi:10.1145/1183278.1183283`) refinement of Krajíček–Pudlák–Takeuti (1991) witnessing for
universal / `∀∃∀` consequences of `PV₁` and `V⁰`, the exact `ParallelKPT` characterization of
bounded replacement `BB(Σ^b_0)` / `BB(Σ^B_0)`, and the unconditional independence of `BB(Σ^B_0)`
from `V⁰` (`V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V¹`).

## Architecture

1. **Section 1 — Cook–Thapen KPT Refinement for `PV₁` and `V⁰`:**
   - Packages `PV₁` KPT Student extraction (`PV1KPTStudentWitness`, `pv1_kpt_witnessing_refinement`)
     with clocked `BinaryMachine` transducer compilation directly from `PNP.KPTStudentTeacherCore`.
   - Packages `V⁰` constant-depth XOR-free `AC⁰`-Student extraction (`AC0KPTStudentWitness`,
     `v0_kpt_ac0_student_refinement`) from `SecondOrderKPTProof .v0` via `compileKPT_AC0_spec`,
     `pwNoXorToAC0Circuit`, and `so_kpt_witnessing_s2_singleton`.
2. **Section 2 — `ParallelKPT` Characterization of `BB(Σ^b_0)` / `BB(Σ^B_0)` & Uniform `AC⁰` Witnesses:**
   - Defines `ParallelSearchProblem`, `ParallelKPTStudent`, `ParallelKPTWins`, and the prenex
     `∀∃∀` replacement KPT winning condition `BBPrenexKPTWins`, proving the exact biconditional
     `bb_kpt_iff_parallelKPT`.
   - Proves uniform `AC⁰`-witness sufficiency in `V⁰` (`v0_proves_bbSigmaB0_of_uniform_ac0_witness`,
     `sat_bbSOForm_of_uniform_ac0_witness`), isolating uniformity as the exact boundary between
     `V⁰`-provable and `V⁰`-independent replacement instances.
3. **Section 3 — Arbitrary-Advantage Smolensky Lower Bound & Unconditional `V⁰ ⊬ BB(Σ^B_0)`:**
   - Generalizes the binomial tail bound (`two_mul_R_sumChoose_le`) and Razborov–Smolensky
     approximation (`ac0_parity_arbitrary_advantage_lower_bound`, `ac0_parity_no_const_advantage`)
     to rule out any constant advantage `1 / (2M)` over `1 / 2` for constant-depth polynomial-size
     `AC⁰` circuits computing `parityWord`.
   - Using zero-false-positive XOR-free `AC⁰` parity-trace verification, proves that no
     constant-depth polynomial-size `AC⁰` family outputs the running parity prefix `prefixParities`
     on a constant `1 / M` fraction of `{0,1}^n` (`ac0_no_const_fraction_parity_trace`).
   - Defines the multi-row running-parity replacement KPT formula `bbParityKPTBody` and proves
     unconditionally (`v0_unprovable_bbSigmaB0_parity`, `v0_strictly_below_v0BB0_to_v1`) that `V⁰`
     cannot prove `BB(Σ^B_0)` while `V⁰ + BB(Σ^B_0)` and `V¹` do (`V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V¹`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.CookThapenKPTWitnessing

open PNP.CookThapenReplacement
open PNP.KPTStudentTeacherAndT12PLS
open PNP.PV1BoundedArithmetic
open HeytingFPBinaryBridge
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton hiding Word

/-! ## Section 1: Cook–Thapen KPT Student–Teacher Refinement for `PV₁` and `V⁰` -/

/-- Packaged `k`-round `PV₁` Student witness extracted from a `PV₁` proof of a `∀∃∀` formula,
together with clocked `BinaryMachine` polynomial-time compilation of every Student move. -/
structure PV1KPTStudentWitness {ctx : Nat} (target : PV1QFFormula false (ctx + 2)) where
  rounds : Nat
  strategy : PV1StudentStrategy false ctx rounds
  winsTuple : ∀ (ρ : Fin ctx → Nat) (zs : Fin rounds → Nat),
    strategy.WinsOnTuple defaultOracleFamily ρ target zs
  winsAdaptive : ∀ (ρ : Fin ctx → Nat) (T : List Nat → Nat → Nat),
    ∃ (i : Fin rounds) (y z : Nat),
      strategy.runAdaptive defaultOracleFamily ρ target T [] = some (i, y) ∧
      evalQFPure (consEnv z (consEnv y ρ)) target = true
  bmPolyTime : ∀ i : Fin rounds,
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure (strategy.roundFunc i) (decodeNatVec w)))

/-- **Cook–Thapen `PV₁` KPT Refinement (`pv1_kpt_witnessing_refinement`):**
Every `PV1KPTProof false [] [] [] target` yields a constant-round polynomial-time Student winning
against every static Teacher tuple and every adaptive Teacher, bridging directly to
`KPTStudentTeacherCore.kpt_pv1_extracts_bm_student`. -/
theorem pv1_kpt_witnessing_refinement {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (π : PV1KPTProof false [] [] [] target) :
    Nonempty (PV1KPTStudentWitness target) := by
  obtain ⟨k, S, hTup, hAd, hBM⟩ := kpt_pv1_extracts_bm_student π
  exact ⟨⟨k, S, hTup, hAd, hBM⟩⟩

/-- Packaged `K`-round XOR-free `AC⁰` Student witness compiled from a `V⁰` KPT proof for fixed
parameter length `n` and input/history environments. -/
structure AC0KPTStudentWitness (n K : Nat) (D S : Nat)
    (outLen : Nat) (candFn : Word → Fin K → Word) where
  circuits : Fin K → List AC0Circuit
  len_eq : ∀ r : Fin K, (circuits r).length = outLen
  wf : ∀ r : Fin K, ∀ C ∈ circuits r,
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D ∧ C.gates.length ≤ S
  eval_eq : ∀ r : Fin K, ∀ x : Word, x.length = n →
    (circuits r).map (·.eval x) = candFn x r

private theorem kpt_singleton_slot0_local {T L Γ Y Z t u φ}
    (π : SecondOrderKPTProof T L Γ [.s2 Y t Z u φ]) (r : Fin π.kptRounds) :
    π.kptSlot r = 0 := by
  obtain ⟨_, hF, _⟩ := π.kptSlot_isQuery r
  cases hs : π.kptSlot r with
  | zero => rfl
  | succ _ => rw [hs] at hF; simp at hF

private def compileListNoXor {n : Nat} :
    (fs : List (AC02Formula n)) → (∀ f ∈ fs, f.hasNoXor = true) → List AC0Circuit
  | [], _ => []
  | f :: fs, h =>
      (pwNoXorToAC0Circuit f (h f List.mem_cons_self)).1 ::
        compileListNoXor fs (fun g hg => h g (List.mem_cons_of_mem f hg))

private theorem compileListNoXor_spec {n D S : Nat} :
    ∀ (fs : List (AC02Formula n)) (hnox : ∀ f ∈ fs, f.hasNoXor = true),
      (∀ f ∈ fs, f.depth ≤ D ∧ f.size ≤ S) →
      (compileListNoXor fs hnox).length = fs.length ∧
      (∀ C ∈ compileListNoXor fs hnox,
        C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D ∧ C.gates.length ≤ S) ∧
      (∀ x : Word, x.length = n →
        (compileListNoXor fs hnox).map (·.eval x) = fs.map (·.eval (wordAssignment x)))
  | [], _, _ => ⟨rfl, fun _ h => False.elim (by cases h), fun _ _ => rfl⟩
  | f :: fs, hnox, hbd => by
      have hsub := (pwNoXorToAC0Circuit f (hnox f List.mem_cons_self)).2
      have hf := hbd f List.mem_cons_self
      have htl := compileListNoXor_spec fs (fun g hg => hnox g (List.mem_cons_of_mem f hg))
        (fun g hg => hbd g (List.mem_cons_of_mem f hg))
      refine ⟨by simp [compileListNoXor, htl.1], fun C hC => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hC with rfl | hrest
        · exact ⟨hsub.1, hsub.2.1, Nat.le_trans hsub.2.2.1 hf.1, by rw [hsub.2.2.2.1]; exact hf.2⟩
        · exact htl.2.1 C hrest
      · simp only [compileListNoXor, List.map_cons, hsub.2.2.2.2 x hx, htl.2.2 x hx]

/-- **Cook–Thapen `V⁰` `AC⁰`-Student KPT Refinement (`v0_kpt_ac0_student_refinement`):**
Every `SecondOrderKPTProof .v0 L Γ [.s2 Y t Z u φ]` extracts a constant round bound `K = π.kptRounds`
and uniform depth/exponent constants `(dP, lP, kP)` such that:
1. For every `n`, parameter bound `B ≥ 2`, and `AC⁰`-definable input/history environments, the
   Student's `K` round candidates compile into explicit well-formed XOR-free `AC0Circuit` families
   of depth `≤ D + dP` and gate count `≤ B ^ kP * S`;
2. Against every honest Teacher `τ` on any valid model `(ρ, σ)` satisfying `L, Γ`, the `K`-round
   interactive game `runAdaptiveKPT` terminates with a valid `∀Z (|Z| = u), φ(Y, Z)` witness. -/
theorem v0_kpt_ac0_student_refinement {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Y Z : Nat} {t u : NumTerm} {φ : SigmaB0Form}
    (π : SecondOrderKPTProof .v0 L Γ [.s2 Y t Z u φ]) :
    ∃ (dP _lP kP : Nat),
      (∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
        (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word)
        (zEnv : Fin π.kptRounds → List (AC02Formula n)) (zFn : Word → List Word),
        (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) → (∀ r, (zEnv r).length ≤ B) →
        AC0EnvOk n D S senv σFn →
        (∀ r, ∀ f ∈ zEnv r, f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S) →
        (∀ x : Word, x.length = n → ∀ r : Fin π.kptRounds,
          (zEnv r).map (·.eval (wordAssignment x)) = (zFn x).getD r.val []) →
        Nonempty (AC0KPTStudentWitness n π.kptRounds (D + dP) (B ^ kP * S)
          (t.evalLen ρ (fun U => (senv U).length))
          (fun x r => (kptEval π ρ (σFn x) (zFn x)).cands r))) ∧
      (∀ (ρ : Nat → Nat) (σ : Nat → Word) (τ : Word → Option Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        IsHonestSOTeacher ρ σ Y Z u φ τ →
        ∃ y : Word,
          runAdaptiveKPT π.kptRounds (fun r hist => (kptEval π ρ σ hist).cands r) τ = some y ∧
          y.length = t.eval ρ σ ∧
          ∀ z : Word, z.length = u.eval ρ (updateEnv σ Y y) →
            satSigmaB0 ρ (updateEnv (updateEnv σ Y y) Z z) φ = true) := by
  obtain ⟨dP, lP, kP, hSpec⟩ := compileKPT_AC0_spec π
  refine ⟨dP, lP, kP, fun n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_,
    fun ρ σ τ hLen hΓ hτ => so_kpt_witnessing_s2_singleton π ρ σ τ hLen hΓ hτ⟩
  have hOut := (hSpec n B D S hB hS ρ senv σFn zEnv zFn hρ hL hzL hEnv hzB hzE).1
  let out := compileKPT_AC0 π ρ senv zEnv
  have hRow : ∀ r : Fin π.kptRounds,
      (out.cands r).length = t.evalLen ρ (fun U => (senv U).length) ∧
      (∀ f ∈ out.cands r, f.hasNoXor = true ∧ f.depth ≤ D + dP ∧ f.size ≤ B ^ kP * S) ∧
      (∀ x : Word, x.length = n →
        (out.cands r).map (·.eval (wordAssignment x)) = (kptEval π ρ (σFn x) (zFn x)).cands r) := by
    intro r
    let Δs : List SOKPTForm := [.s2 Y t Z u φ]
    have hSlot : Δs[π.kptSlot r]? = some (.s2 Y t Z u φ) := by
      rw [kpt_singleton_slot0_local π r]; rfl
    obtain ⟨h1, _, h3, h4⟩ := hOut r Y t Z u φ hSlot
    exact ⟨h1, h3, h4⟩
  refine ⟨{
    circuits := fun r => compileListNoXor (out.cands r) (fun f hf => ((hRow r).2.1 f hf).1)
    len_eq := fun r => by
      have hc := compileListNoXor_spec (out.cands r) (fun f hf => ((hRow r).2.1 f hf).1)
        (fun f hf => ((hRow r).2.1 f hf).2)
      rw [hc.1, (hRow r).1]
    wf := fun r =>
      (compileListNoXor_spec (out.cands r) (fun f hf => ((hRow r).2.1 f hf).1)
        (fun f hf => ((hRow r).2.1 f hf).2)).2.1
    eval_eq := fun r x hx => by
      have hc := compileListNoXor_spec (out.cands r) (fun f hf => ((hRow r).2.1 f hf).1)
        (fun f hf => ((hRow r).2.1 f hf).2)
      rw [hc.2.2 x hx, (hRow r).2.2 x hx] }⟩

/-! ## Section 2: `ParallelKPT` Characterization of `BB(Σ^b_0)` / `BB(Σ^B_0)` & Uniformity -/

/-- Abstract parallel search problem corresponding to a Bounded Replacement instance
`∀i < rows x, ∃y, ver x i y → ∃W, ∀i < rows x, ver x i (rowOf W i)`. -/
structure ParallelSearchProblem (α β γ : Type) where
  rows : α → Nat
  ver : α → Nat → β → Prop
  rowOf : γ → Nat → β

/-- `k`-round `ParallelKPT` Student: in round `r < k`, given input `x` and prior Teacher
counterexamples `[(i_0, y_0), …, (i_{r-1}, y_{r-1})]` (each certifying a witness `y_t` for a
previously failed row `i_t`), proposes a candidate batch `W : γ`. -/
structure ParallelKPTStudent (α β γ : Type) (k : Nat) where
  round : Fin k → α → List (Nat × β) → γ

/-- Winning condition for the `k`-round `ParallelKPT` game starting at round index `r` with
accumulated Teacher history `hist`: either the current batch `W` succeeds on all rows
`i < P.rows x`, or for every failing row `i < P.rows x` and witness `y` satisfying `P.ver x i y`,
the Student wins from round `r + 1` with `(i, y)` appended. -/
def ParallelKPTWinsAux {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) : (r : Nat) → List (Nat × β) → Prop
  | r, hist =>
      if h : r < k then
        let W := S.round ⟨r, h⟩ x hist
        (∀ i < P.rows x, P.ver x i (P.rowOf W i)) ∨
        (∀ i < P.rows x, ∀ y : β,
          ¬ P.ver x i (P.rowOf W i) → P.ver x i y →
          ParallelKPTWinsAux P S x (r + 1) (hist ++ [(i, y)]))
      else False
termination_by r _ => k - r

/-- Top-level `k`-round `ParallelKPT` winning predicate starting from round `0` and empty history. -/
def ParallelKPTWins {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) : Prop :=
  ParallelKPTWinsAux P S x 0 []

/-- Standard `k`-round KPT Student–Teacher winning condition for the prenex `∀∃∀` Bounded
Replacement formula `∃W ∀(i, y), (i < rows x ∧ ver x i y) → ver x i (rowOf W i)`. -/
def BBPrenexKPTWinsAux {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) : (r : Nat) → List (Nat × β) → Prop
  | r, hist =>
      if h : r < k then
        let W := S.round ⟨r, h⟩ x hist
        (∀ q : Nat × β, (q.1 < P.rows x ∧ P.ver x q.1 q.2) → P.ver x q.1 (P.rowOf W q.1)) ∨
        (∀ q : Nat × β,
          ¬ ((q.1 < P.rows x ∧ P.ver x q.1 q.2) → P.ver x q.1 (P.rowOf W q.1)) →
          BBPrenexKPTWinsAux P S x (r + 1) (hist ++ [q]))
      else False
termination_by r _ => k - r

/-- Top-level KPT winning predicate for the prenex `∀∃∀` Bounded Replacement formula. -/
def BBPrenexKPTWins {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) : Prop :=
  BBPrenexKPTWinsAux P S x 0 []

private theorem bb_kpt_iff_parallelKPT_aux {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) (hTot : ∀ i < P.rows x, ∃ y : β, P.ver x i y) :
    ∀ (r : Nat) (hist : List (Nat × β)),
      BBPrenexKPTWinsAux P S x r hist ↔ ParallelKPTWinsAux P S x r hist := by
  intro r
  induction hrem : k - r generalizing r with
  | zero =>
      intro hist
      have hge : ¬ r < k := by omega
      unfold BBPrenexKPTWinsAux ParallelKPTWinsAux
      simp [hge]
  | succ d ih =>
      intro hist
      have hlt : r < k := by omega
      have hih : ∀ hist', BBPrenexKPTWinsAux P S x (r + 1) hist' ↔
          ParallelKPTWinsAux P S x (r + 1) hist' :=
        ih (r + 1) (by omega)
      unfold BBPrenexKPTWinsAux ParallelKPTWinsAux
      simp only [hlt, ↓reduceDIte]
      constructor
      · intro h; rcases h with hAll | hCont
        · left; intro i hi
          obtain ⟨y, hy⟩ := hTot i hi
          exact hAll (i, y) ⟨hi, hy⟩
        · right; intro i hi y hFail hy
          refine (hih _).mp (hCont (i, y) fun hImp => hFail (hImp ⟨hi, hy⟩))
      · intro h; rcases h with hAll | hCont
        · left; rintro ⟨i, y⟩ ⟨hi, _⟩; exact hAll i hi
        · right; rintro ⟨i, y⟩ hNot
          have hi : i < P.rows x := Classical.byContradiction fun hni =>
            hNot fun hpre => False.elim (hni hpre.1)
          have hy : P.ver x i y := Classical.byContradiction fun hny =>
            hNot fun hpre => False.elim (hny hpre.2)
          have hFail : ¬ P.ver x i (P.rowOf (S.round ⟨r, hlt⟩ x hist) i) := fun hok =>
            hNot fun _ => hok
          exact (hih _).mpr (hCont i hi y hFail hy)

/-- **Exact `ParallelKPT` Characterization of Bounded Replacement (`bb_kpt_iff_parallelKPT`):**
Whenever every row `i < P.rows x` admits a witness (`∀i < rows x, ∃y, ver x i y`), a `k`-round
Student wins the KPT Student–Teacher game for the prenex `∀∃∀` replacement formula
`∃W ∀(i, y), (i < rows x ∧ ver x i y) → ver x i (rowOf W i)` if and only if it wins the `k`-round
`ParallelKPT` parallel-batch query game. -/
theorem bb_kpt_iff_parallelKPT {α β γ : Type} (P : ParallelSearchProblem α β γ) {k : Nat}
    (S : ParallelKPTStudent α β γ k) (x : α) (hTot : ∀ i < P.rows x, ∃ y : β, P.ver x i y) :
    BBPrenexKPTWins P S x ↔ ParallelKPTWins P S x :=
  bb_kpt_iff_parallelKPT_aux P S x hTot 0 []

/-- **Uniform `AC⁰`-Witness Sufficiency in `V⁰` (`v0_proves_bbSigmaB0_of_uniform_ac0_witness`):**
Whenever a `BB(Σ^B_0)` instance `bbSOForm W iVar Y jVar aTerm bTerm φ` admits a uniform
`Σ^B_0`-definable (`AC⁰`) packed witness `F : SigmaB0StrDef` (`F.lenTerm = aTerm * bTerm`) whose
correctness is provable in `V⁰`, then `V⁰` itself (`V0CalcProof`) syntactically proves the
replacement conclusion `∃W (|W| = aTerm * bTerm), ∀i < aTerm, φ(i, W^{[i]})`. -/
def v0_proves_bbSigmaB0_of_uniform_ac0_witness {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    {W iVar Y jVar : Nat} {aTerm bTerm : NumTerm} {φ : SigmaB0Form}
    (F : SigmaB0StrDef) (hlen : F.lenTerm = .mul aTerm bTerm)
    (hVer : V0CalcProof L Γ
      (.s0 ((SigmaB0Form.bAll iVar aTerm (φ.substStr Y (rowStrDef W (.var iVar) bTerm jVar))).substStr W F) :: Δ)) :
    V0CalcProof L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ) :=
  .exStrR W (.mul aTerm bTerm) (.bAll iVar aTerm (φ.substStr Y (rowStrDef W (.var iVar) bTerm jVar)))
    F hlen hVer

/-- **Semantic Uniform `AC⁰`-Witness Sufficiency (`sat_bbSOForm_of_uniform_ac0_witness`):**
If a `Σ^B_0` relation `φ(i, Y)` admits a uniform `Σ^B_0`-definable witness `F` (`F.lenTerm = bTerm`,
evaluating cleanly across rows `i < aTerm`), then `bbSOForm` holds AND is solved in `1` round
(`0` Teacher counterexamples) by the corresponding uniform `ParallelKPT` Student. -/
theorem sat_bbSOForm_of_uniform_ac0_witness (W iVar Y jVar : Nat) (aTerm bTerm : NumTerm)
    (φ : SigmaB0Form) (F : SigmaB0StrDef)
    (hWa : aTerm.hasStrVar W = false) (hWb : bTerm.hasStrVar W = false)
    (hWφ : W = Y ∨ φ.hasStrVar W = false)
    (hij : iVar < jVar) (hbj : bTerm.maxVar < jVar) (hib : bTerm.maxVar < iVar)
    (hFlen : F.lenTerm = bTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hUnif : ∀ i < aTerm.eval ρ σ,
      satSigmaB0 (updateEnv ρ iVar i) (updateEnv σ Y (F.eval (updateEnv ρ iVar i) σ)) φ = true) :
    satSigmaB1 ρ σ (bbSOForm W iVar Y jVar aTerm bTerm φ) ∧
    ∃ S : ParallelKPTStudent Unit Word (Nat → Word) 1,
      ParallelKPTWins
        { rows := fun _ => aTerm.eval ρ σ
          ver := fun _ i y => y.length = bTerm.eval ρ σ ∧
            satSigmaB0 (updateEnv ρ iVar i) (updateEnv σ Y y) φ = true
          rowOf := fun f i => f i } S () := by
  have hRows : ∀ i < aTerm.eval ρ σ, ∃ y : Word, y.length = bTerm.eval ρ σ ∧
      satSigmaB0 (updateEnv ρ iVar i) (updateEnv σ Y y) φ = true := by
    intro i hi
    refine ⟨F.eval (updateEnv ρ iVar i) σ, ?_, hUnif i hi⟩
    rw [SigmaB0StrDef.eval_length, hFlen]
    have hcongr : bTerm.eval (updateEnv ρ iVar i) σ = bTerm.eval ρ σ := by
      clear hUnif hWa hWb hWφ hij hbj hFlen hi
      induction bTerm with
      | zero | one | len _ => rfl
      | var v =>
          dsimp only [NumTerm.maxVar] at hib
          dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
          simp [show v ≠ iVar by omega]
      | add a b iha ihb | mul a b iha ihb =>
          dsimp only [NumTerm.maxVar] at hib
          dsimp only [NumTerm.eval, NumTerm.evalLen]
          have ha := iha (by omega); have hb := ihb (by omega)
          dsimp only [NumTerm.eval] at ha hb; rw [ha, hb]
    exact hcongr
  refine ⟨(so_prenex_normal_form_iff_bb W iVar Y jVar aTerm bTerm φ
    hWa hWb hWφ hij hbj hib ρ σ).mpr hRows,
    ⟨fun _ _ _ i => F.eval (updateEnv ρ iVar i) σ⟩, ?_⟩
  unfold ParallelKPTWins ParallelKPTWinsAux
  simp only [Nat.zero_lt_one, ↓reduceDIte]
  left; intro i hi
  refine ⟨?_, hUnif i hi⟩
  rw [SigmaB0StrDef.eval_length, hFlen]
  clear hUnif hRows hWa hWb hWφ hij hbj hFlen hi
  induction bTerm with
  | zero | one | len _ => rfl
  | var v =>
      dsimp only [NumTerm.maxVar] at hib
      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
      simp [show v ≠ iVar by omega]
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at hib
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      have ha := iha (by omega); have hb := ihb (by omega)
      dsimp only [NumTerm.eval] at ha hb; rw [ha, hb]

/-! ## Section 3: Arbitrary-Advantage Smolensky Bound & Unconditional `V⁰ ⊬ BB(Σ^B_0)` -/

private theorem nat_sq_le_iff_kpt {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  have hsq : b ^ 2 < a ^ 2 := by
    simp only [Nat.pow_two]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt hba))
      (Nat.mul_lt_mul_of_pos_right hba (Nat.zero_lt_of_lt hba))
  omega

/-- Generalized central binomial tail bound for arbitrary advantage denominator `R ≥ 1`:
whenever `4 * R ^ 2 * (D + 1) ^ 2 ≤ n + 1`, we have
`2 * R * sumChoose n (D + n / 2) ≤ (R + 1) * 2 ^ n` (so the fraction is `≤ 1 / 2 + 1 / (2R)`). -/
theorem two_mul_R_sumChoose_le (n D R : Nat) (hD : 4 * R ^ 2 * (D + 1) ^ 2 ≤ n + 1) :
    2 * R * sumChoose n (D + n / 2) ≤ (R + 1) * 2 ^ n := by
  have h1 := sumChoose_middle_add_le n D
  have h2 := sumChoose_two_mul_middle_le n
  have h3 : 2 * sumChoose n (D + n / 2) ≤ 2 ^ n + (2 * D + 1) * Nat.choose n (n / 2) := by
    rw [Nat.add_comm D (n / 2), Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 D]; omega
  have h4 : R ^ 2 * (2 * D + 1) ^ 2 ≤ 4 * R ^ 2 * (D + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left (by omega : 2 * D + 1 ≤ 2 * (D + 1)) 2
    calc R ^ 2 * (2 * D + 1) ^ 2
        ≤ R ^ 2 * (2 * (D + 1)) ^ 2 := Nat.mul_le_mul_left (R ^ 2) hsq
      _ = 4 * R ^ 2 * (D + 1) ^ 2 := by rw [Nat.mul_pow]; ring
  have hsq_bd : (R * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
    calc (R * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2
        = (R ^ 2 * (2 * D + 1) ^ 2) * (Nat.choose n (n / 2)) ^ 2 := by
            rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ (4 * R ^ 2 * (D + 1) ^ 2) * (Nat.choose n (n / 2)) ^ 2 := Nat.mul_le_mul_right _ h4
      _ ≤ (n + 1) * (Nat.choose n (n / 2)) ^ 2 := Nat.mul_le_mul_right _ hD
      _ ≤ 4 ^ n := central_choose_sq_bound n
      _ = (2 ^ n) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
  have hlin : R * ((2 * D + 1) * Nat.choose n (n / 2)) ≤ 2 ^ n := by
    rw [← Nat.mul_assoc]; exact nat_sq_le_iff_kpt hsq_bd
  have hmul : 2 * R * sumChoose n (D + n / 2) ≤
      R * 2 ^ n + R * ((2 * D + 1) * Nat.choose n (n / 2)) := by
    calc 2 * R * sumChoose n (D + n / 2)
        = R * (2 * sumChoose n (D + n / 2)) := by ring
      _ ≤ R * (2 ^ n + (2 * D + 1) * Nat.choose n (n / 2)) := Nat.mul_le_mul_left R h3
      _ = R * 2 ^ n + R * ((2 * D + 1) * Nat.choose n (n / 2)) := Nat.mul_add ..
  have hrhs : (R + 1) * 2 ^ n = R * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem filter_length_le_add_of_imp {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      have iht := ih fun x hx hp => h x (List.mem_cons_of_mem a hx) hp
      simp only [List.filter_cons]
      cases hp : p a with
      | false =>
          cases q a <;> cases r a <;> simp <;> omega
      | true =>
          rcases h a List.mem_cons_self hp with hq | hr
          · rw [hq]; cases r a <;> simp <;> omega
          · rw [hr]; cases q a <;> simp <;> omega

/-- **Arbitrary-Advantage Razborov–Smolensky Correlation Lower Bound:**
For any advantage denominator `M ≥ 1`, accuracy `ℓ ≥ 1`, and well-formed `AC0Circuit` `C` on `n`
variables satisfying `4 * (4 * M) ^ 2 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1`, if `C` agrees with
`parityWord` on at least `(1 / 2 + 1 / (2M)) * 2 ^ n` inputs, then `3 ^ ℓ ≤ 8 * M * C.gates.length`. -/
theorem ac0_parity_arbitrary_advantage_lower_bound (n ℓ M : Nat) (hℓ : 1 ≤ ℓ) (_hM : 1 ≤ M)
    (C : AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hAdv : (M + 1) * 2 ^ n ≤
      2 * M * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length)
    (hdeg : 4 * (4 * M) ^ 2 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1) :
    3 ^ ℓ ≤ 8 * M * C.gates.length := by
  obtain ⟨P, hP_wf, hP_deg, hP_err⟩ := ac0_coin_counting_approx n ℓ hℓ C hwf hvc
  let agreeC := (wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))
  let agreeP := (wordsOfLen n).filter (fun x => decide (evalPoly P x = boolToSignF3 (parityWord x)))
  let disagreePC := (wordsOfLen n).filter (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))
  have hcover : agreeC.length ≤ agreeP.length + disagreePC.length :=
    filter_length_le_add_of_imp (wordsOfLen n) _ _ _ fun x _ hC => by
      have hCe : C.eval x = parityWord x := of_decide_eq_true hC
      by_cases hPC : evalPoly P x = boolToSignF3 (C.eval x)
      · left; rw [decide_eq_true_eq, hPC, hCe]
      · right; rw [decide_eq_true_eq]; exact hPC
  have hdim : agreeP.length ≤ sumChoose n ((2 * ℓ) ^ C.depth + n / 2) := by
    rw [← monomialsUpTo_length]
    exact smolensky_dimension_bound P hP_wf hP_deg agreeP ((wordsOfLen_nodup n).filter _)
      (fun x hx => (mem_wordsOfLen_iff n x).mp (List.mem_filter.mp hx).1)
      (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
  have hsum : 2 * (4 * M) * sumChoose n ((2 * ℓ) ^ C.depth + n / 2) ≤ (4 * M + 1) * 2 ^ n :=
    two_mul_R_sumChoose_le n ((2 * ℓ) ^ C.depth) (4 * M) hdeg
  have h8agP : 8 * M * agreeP.length ≤ (4 * M + 1) * 2 ^ n :=
    Nat.le_trans (by rw [show 8 * M = 2 * (4 * M) by omega]; exact Nat.mul_le_mul_left _ hdim) hsum
  have h8agC : (4 * M + 4) * 2 ^ n ≤ 8 * M * agreeC.length := by
    calc (4 * M + 4) * 2 ^ n = 4 * ((M + 1) * 2 ^ n) := by ring
      _ ≤ 4 * (2 * M * agreeC.length) := Nat.mul_le_mul_left 4 hAdv
      _ = 8 * M * agreeC.length := by ring
  have hdis : 2 ^ n ≤ 8 * M * disagreePC.length := by
    have hle : 8 * M * agreeC.length ≤ 8 * M * agreeP.length + 8 * M * disagreePC.length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (8 * M) hcover
    have h4 : (4 * M + 4) * 2 ^ n = (4 * M + 1) * 2 ^ n + 3 * 2 ^ n := by ring
    omega
  have hmul : 3 ^ ℓ * 2 ^ n ≤ 2 ^ n * (8 * M * C.gates.length) := by
    calc 3 ^ ℓ * 2 ^ n ≤ 3 ^ ℓ * (8 * M * disagreePC.length) := Nat.mul_le_mul_left _ hdis
      _ = 8 * M * (3 ^ ℓ * disagreePC.length) := by ring
      _ ≤ 8 * M * (2 ^ n * C.gates.length) := Nat.mul_le_mul_left (8 * M) hP_err
      _ = 2 ^ n * (8 * M * C.gates.length) := by ring
  exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm (3 ^ ℓ)] at hmul; exact hmul)
    (Nat.pow_pos Nat.zero_lt_two)

private theorem lin_le_two_pow_kpt (t : Nat) (ht : 4 ≤ t) : 3 * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases (by omega : t = 3 ∨ 4 ≤ t) with rfl | hge
      · decide
      · have := ih hge; rw [Nat.pow_succ]; omega

private theorem poly_le_two_pow_kpt (k : Nat) :
    ∃ T : Nat, ∀ ℓ : Nat, T ≤ ℓ → (ℓ + 1) ^ k ≤ 2 ^ ℓ := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.pow_pos Nat.zero_lt_two⟩
  | succ k ih =>
      obtain ⟨T0, hT0⟩ := ih
      refine ⟨2 * max T0 (3 * k + 4), fun ℓ hℓ => ?_⟩
      let q := ℓ / 2
      have hqT : T0 ≤ q := by omega
      have hqk : 3 * k + 4 ≤ q := by omega
      have hih := hT0 q hqT
      have hlin : (2 * q + 2) * 2 ^ k ≤ 2 ^ q := by
        let u := q - k
        have h3u := lin_le_two_pow_kpt u (by omega)
        calc (2 * q + 2) * 2 ^ k ≤ (3 * u) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 ^ u * 2 ^ k := Nat.mul_le_mul_right _ h3u
          _ = 2 ^ q := by rw [← Nat.pow_add, show u + k = q by omega]
      calc (ℓ + 1) ^ (k + 1) = (ℓ + 1) * (ℓ + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (2 * q + 2) * (2 * (q + 1)) ^ k :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)
        _ = ((2 * q + 2) * 2 ^ k) * (q + 1) ^ k := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hlin hih
        _ ≤ 2 ^ ℓ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

private theorem three_pow_gt_poly_kpt (A k : Nat) :
    ∃ ℓ : Nat, 1 ≤ ℓ ∧ A * (ℓ + 1) ^ k < 3 ^ ℓ := by
  obtain ⟨T, hT⟩ := poly_le_two_pow_kpt (k + 1)
  let ℓ := max T (A + 1)
  refine ⟨ℓ, Nat.le_trans (Nat.le_add_left 1 A) (Nat.le_max_right _ _), ?_⟩
  have h1 : A * (ℓ + 1) ^ k < (ℓ + 1) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm A]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (Nat.succ_pos ℓ))
  have h2 : (ℓ + 1) ^ (k + 1) ≤ 2 ^ ℓ := hT ℓ (Nat.le_max_left _ _)
  have h3 : 2 ^ ℓ ≤ 3 ^ ℓ := Nat.pow_le_pow_left (Nat.le_succ 2) ℓ
  omega

/-- **No Constant-Advantage `AC⁰` Parity Approximation (`ac0_parity_no_const_advantage`):**
For every advantage denominator `M ≥ 1`, depth `d`, and polynomial size parameters `(A, k)`, there
exists an input length `n ≥ 1` at which NO well-formed `AC0Circuit` of depth `≤ d` and gate count
`≤ A * (n + 2) ^ k` achieves agreement `≥ (1 / 2 + 1 / (2M)) * 2 ^ n` with `parityWord`. -/
theorem ac0_parity_no_const_advantage (M d A k : Nat) (hM : 1 ≤ M) :
    ∃ n : Nat, 1 ≤ n ∧ ∀ C : AC0Circuit, C.WellFormed → C.varCount = n →
      C.depth ≤ d → C.gates.length ≤ A * (n + 2) ^ k →
      ¬ ((M + 1) * 2 ^ n ≤
        2 * M * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length) := by
  let B0 := 4 * (4 * M) ^ 2 * (2 ^ d + 1) ^ 2 + 2
  obtain ⟨ℓ, hℓ, hlt⟩ := three_pow_gt_poly_kpt (8 * M * A * B0 ^ k) (2 * d * k)
  let n := 4 * (4 * M) ^ 2 * ((2 * ℓ) ^ d + 1) ^ 2
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ (4 * M) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h2 : 1 ≤ ((2 * ℓ) ^ d + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    dsimp only [n]; nlinarith
  refine ⟨n, hn1, fun C hwf hvc hd hsz hAdv => ?_⟩
  have hdeg : 4 * (4 * M) ^ 2 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hp : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ d := Nat.pow_le_pow_right (by omega) hd
    have hsq : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ d + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hm := Nat.mul_le_mul_left (4 * (4 * M) ^ 2) hsq
    omega
  have hlb := ac0_parity_arbitrary_advantage_lower_bound n ℓ M hℓ hM C hwf hvc hAdv hdeg
  have hn_le : n + 2 ≤ B0 * (ℓ + 1) ^ (2 * d) := by
    have hbase : (2 * ℓ) ^ d + 1 ≤ (2 ^ d + 1) * (ℓ + 1) ^ d := by
      have h1 : (2 * ℓ) ^ d ≤ 2 ^ d * (ℓ + 1) ^ d :=
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_succ ℓ)) d).trans_eq (Nat.mul_pow 2 _ d)
      have h2 : 1 ≤ (ℓ + 1) ^ d := Nat.one_le_pow d _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hsq : ((2 * ℓ) ^ d + 1) ^ 2 ≤ (2 ^ d + 1) ^ 2 * (ℓ + 1) ^ (2 * d) := by
      calc ((2 * ℓ) ^ d + 1) ^ 2
          ≤ ((2 ^ d + 1) * (ℓ + 1) ^ d) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = (2 ^ d + 1) ^ 2 * ((ℓ + 1) ^ d) ^ 2 := Nat.mul_pow ..
        _ = (2 ^ d + 1) ^ 2 * (ℓ + 1) ^ (2 * d) := by rw [← Nat.pow_mul, Nat.mul_comm d 2]
    have hp2 : 1 ≤ (ℓ + 1) ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
    calc n + 2 ≤ 4 * (4 * M) ^ 2 * ((2 ^ d + 1) ^ 2 * (ℓ + 1) ^ (2 * d)) + 2 * (ℓ + 1) ^ (2 * d) := by
            have := Nat.mul_le_mul_left (4 * (4 * M) ^ 2) hsq; omega
      _ = B0 * (ℓ + 1) ^ (2 * d) := by dsimp only [B0]; ring
  have hsz_le : 8 * M * C.gates.length ≤ (8 * M * A * B0 ^ k) * (ℓ + 1) ^ (2 * d * k) := by
    have hp : (n + 2) ^ k ≤ B0 ^ k * (ℓ + 1) ^ (2 * d * k) := by
      calc (n + 2) ^ k ≤ (B0 * (ℓ + 1) ^ (2 * d)) ^ k := Nat.pow_le_pow_left hn_le k
        _ = B0 ^ k * ((ℓ + 1) ^ (2 * d)) ^ k := Nat.mul_pow ..
        _ = B0 ^ k * (ℓ + 1) ^ (2 * d * k) := by rw [← Nat.pow_mul]
    calc 8 * M * C.gates.length ≤ 8 * M * (A * (n + 2) ^ k) := Nat.mul_le_mul_left _ hsz
      _ ≤ 8 * M * (A * (B0 ^ k * (ℓ + 1) ^ (2 * d * k))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
      _ = (8 * M * A * B0 ^ k) * (ℓ + 1) ^ (2 * d * k) := by ring
  omega

/-- Running prefix-parity word `prefixParities x`: bit `j` is `parityWord (x.take (j + 1))`. -/
def prefixParities (x : Word) : Word :=
  (List.range x.length).map fun j => parityWord (x.take (j + 1))

/-- `prefixParities x` has the exact same length as `x`. -/
theorem prefixParities_length (x : Word) : (prefixParities x).length = x.length := by
  simp [prefixParities]

private theorem take_succ_eq_append_kpt (w : Word) (i : Nat) (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]'hi] := by
  induction w generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b ws ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ,
            ih i (Nat.lt_of_succ_lt_succ hi)]

/-- Boolean predicate certifying that `y` (length `x.length`) is the exact running parity prefix
trace of `x`. -/
def isParityTraceBool (x y : Word) : Bool :=
  decide (y.length = x.length) &&
  (if 0 < x.length then OracleCircuit.lookup y 0 == OracleCircuit.lookup x 0 else true) &&
  (List.range x.length).all fun j =>
    if j + 1 < x.length then
      OracleCircuit.lookup y (j + 1) ==
        xor (OracleCircuit.lookup y j) (OracleCircuit.lookup x (j + 1))
    else true

/-- `prefixParities x` always satisfies `isParityTraceBool x (prefixParities x) = true`. -/
theorem isParityTraceBool_prefixParities (x : Word) :
    isParityTraceBool x (prefixParities x) = true := by
  unfold isParityTraceBool
  simp only [prefixParities_length, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.mem_range]
  constructor
  · split_ifs with h0
    · simp only [prefixParities, OracleCircuit.lookup,
        List.getElem?_map, List.getElem?_range h0, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem h0, beq_iff_eq]
      rw [take_succ_eq_append_kpt x 0 h0, List.take_zero, List.nil_append,
        parityWord_cons, parityWord_nil, Bool.xor_false]
    · rfl
  · intro j hj; split_ifs with hjs
    · simp only [prefixParities, OracleCircuit.lookup,
        List.getElem?_map, List.getElem?_range hj, List.getElem?_range hjs, Option.map_some,
        Option.getD_some, List.getElem?_eq_getElem hjs, beq_iff_eq]
      rw [take_succ_eq_append_kpt x (j + 1) hjs, parityWord_append, parityWord_cons,
        parityWord_nil, Bool.xor_false]
    · rfl

/-- Uniqueness of running parity traces: `isParityTraceBool x y = true ↔ y = prefixParities x`. -/
theorem isParityTraceBool_eq_true_iff (x y : Word) :
    isParityTraceBool x y = true ↔ y = prefixParities x := by
  constructor
  · intro h
    unfold isParityTraceBool at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨hlen, hbase⟩, hstep⟩
    have hbit : ∀ j < x.length, OracleCircuit.lookup y j = parityWord (x.take (j + 1)) := by
      intro j; induction j with
      | zero =>
          intro h0
          simp only [h0, ↓reduceIte, beq_iff_eq] at hbase
          rw [hbase, take_succ_eq_append_kpt x 0 h0, List.take_zero, List.nil_append,
            parityWord_cons, parityWord_nil, Bool.xor_false]
          simp [OracleCircuit.lookup, List.getElem?_eq_getElem h0]
      | succ j ih =>
          intro hjs
          have hs := hstep j (Nat.lt_of_succ_lt hjs)
          simp only [hjs, ↓reduceIte, beq_iff_eq] at hs
          rw [hs, ih (Nat.lt_of_succ_lt hjs), take_succ_eq_append_kpt x (j + 1) hjs,
            parityWord_append, parityWord_cons, parityWord_nil, Bool.xor_false]
          simp [OracleCircuit.lookup, List.getElem?_eq_getElem hjs]
    apply List.ext_getElem (by rw [hlen, prefixParities_length])
    intro j hj1 hj2
    have hjx : j < x.length := by omega
    have hl := hbit j hjx
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hj1, Option.getD_some] at hl
    simpa [prefixParities] using hl
  · rintro rfl; exact isParityTraceBool_prefixParities x

/-- Last bit of `prefixParities x` equals `parityWord x` for every nonempty word `x`. -/
theorem prefixParities_last_bit (x : Word) (hx : 1 ≤ x.length) :
    OracleCircuit.lookup (prefixParities x) (x.length - 1) = parityWord x := by
  have hlt : x.length - 1 < x.length := by omega
  simp only [prefixParities, OracleCircuit.lookup, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some]
  rw [show x.length - 1 + 1 = x.length by omega, List.take_length]

/-- Exact balanced parity count: for every `n ≥ 1`, exactly `2 ^ (n - 1)` words of length `n`
have `parityWord x = true` and `2 ^ (n - 1)` have `parityWord x = false`. -/
theorem parityWord_balanced_counts (n : Nat) (hn : 1 ≤ n) :
    ((wordsOfLen n).filter (fun x => parityWord x)).length = 2 ^ (n - 1) ∧
    ((wordsOfLen n).filter (fun x => !parityWord x)).length = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      have hmap : ∀ (b : Bool) (p : Word → Bool),
          (((wordsOfLen m).map (b :: ·)).filter p).length =
            ((wordsOfLen m).filter (fun w => p (b :: w))).length := by
        intro b p; induction wordsOfLen m with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.map_cons, List.filter_cons]
            cases p (b :: a) <;> simp [ih]
      have htrue : ((wordsOfLen (m + 1)).filter (fun x => parityWord x)).length = 2 ^ m := by
        simp only [wordsOfLen, List.filter_append, List.length_append, hmap, parityWord_cons,
          Bool.false_xor, Bool.true_xor]
        have hpart : ∀ (l : List Word) (f : Word → Bool),
            (l.filter f).length + (l.filter (fun w => !f w)).length = l.length := by
          intro l f; induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.filter_cons]; cases f a <;> simp <;> omega
        rw [hpart (wordsOfLen m) parityWord, wordsOfLen_length]
      have hpart2 : ((wordsOfLen (m + 1)).filter (fun x => parityWord x)).length +
          ((wordsOfLen (m + 1)).filter (fun x => !parityWord x)).length = 2 ^ (m + 1) := by
        have hpart : ∀ (l : List Word) (f : Word → Bool),
            (l.filter f).length + (l.filter (fun w => !f w)).length = l.length := by
          intro l f; induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.filter_cons]; cases f a <;> simp <;> omega
        rw [hpart (wordsOfLen (m + 1)) parityWord, wordsOfLen_length]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      rw [Nat.add_sub_cancel]
      exact ⟨htrue, by omega⟩

private def ac02Iff {n : Nat} (a b : AC02Formula n) : AC02Formula n :=
  .orList [.andList [a, b], .andList [.neg a, .neg b]]

private def ac02Xor {n : Nat} (a b : AC02Formula n) : AC02Formula n :=
  .orList [.andList [a, .neg b], .andList [.neg a, b]]

private theorem ac02Iff_spec {n D S : Nat} (a b : AC02Formula n)
    (ha : a.hasNoXor = true ∧ a.depth ≤ D ∧ a.size ≤ S)
    (hb : b.hasNoXor = true ∧ b.depth ≤ D ∧ b.size ≤ S) :
    (ac02Iff a b).hasNoXor = true ∧ (ac02Iff a b).depth ≤ D + 2 ∧
    (ac02Iff a b).size ≤ 4 * S + 5 ∧
    ∀ ρ : Fin n → Bool, (ac02Iff a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  refine ⟨by simp [ac02Iff, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, ha.1, hb.1],
    by simp only [ac02Iff, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega,
    by simp only [ac02Iff, AC02Formula.size, AC02Formula.size.sumSize]; omega, fun ρ => ?_⟩
  simp only [ac02Iff, AC02Formula.eval, AC02Formula.eval.evalOr, AC02Formula.eval.evalAnd]
  cases a.eval ρ <;> cases b.eval ρ <;> rfl

private theorem ac02Xor_spec {n D S : Nat} (a b : AC02Formula n)
    (ha : a.hasNoXor = true ∧ a.depth ≤ D ∧ a.size ≤ S)
    (hb : b.hasNoXor = true ∧ b.depth ≤ D ∧ b.size ≤ S) :
    (ac02Xor a b).hasNoXor = true ∧ (ac02Xor a b).depth ≤ D + 2 ∧
    (ac02Xor a b).size ≤ 4 * S + 5 ∧
    ∀ ρ : Fin n → Bool, (ac02Xor a b).eval ρ = xor (a.eval ρ) (b.eval ρ) := by
  refine ⟨by simp [ac02Xor, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, ha.1, hb.1],
    by simp only [ac02Xor, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega,
    by simp only [ac02Xor, AC02Formula.size, AC02Formula.size.sumSize]; omega, fun ρ => ?_⟩
  simp only [ac02Xor, AC02Formula.eval, AC02Formula.eval.evalOr, AC02Formula.eval.evalAnd]
  cases a.eval ρ <;> cases b.eval ρ <;> rfl

private theorem evalAnd_eq_all {n : Nat} (ρ : Fin n → Bool) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalAnd ρ fs = fs.all (·.eval ρ) := by
  induction fs with
  | nil => rfl
  | cons f tl ih => simp [AC02Formula.eval.evalAnd, ih]

private theorem allNoXor_of_forall {n : Nat} (fs : List (AC02Formula n))
    (h : ∀ f ∈ fs, f.hasNoXor = true) : AC02Formula.hasNoXor.allNoXor fs = true := by
  induction fs with
  | nil => rfl
  | cons f tl ih =>
      simp [AC02Formula.hasNoXor.allNoXor, h f List.mem_cons_self,
        ih (fun g hg => h g (List.mem_cons_of_mem f hg))]

private theorem maxDepth_le_of_forall {n D : Nat} (fs : List (AC02Formula n))
    (h : ∀ f ∈ fs, f.depth ≤ D) : AC02Formula.depth.maxDepth fs ≤ D := by
  induction fs with
  | nil => exact Nat.zero_le D
  | cons f tl ih =>
      simp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨h f List.mem_cons_self, ih (fun g hg => h g (List.mem_cons_of_mem f hg))⟩

private theorem sumSize_le_of_forall {n S : Nat} (fs : List (AC02Formula n))
    (h : ∀ f ∈ fs, f.size ≤ S) : AC02Formula.size.sumSize fs ≤ fs.length * S := by
  induction fs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons f tl ih =>
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.succ_mul]
      have h1 := h f List.mem_cons_self
      have h2 := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
      omega

private def parityTraceVerifierAC02 (n : Nat) (hn : 1 ≤ n) (ys : List (AC02Formula n)) :
    AC02Formula n :=
  .andList (ac02Iff (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) ::
    (List.range (n - 1)).map fun j =>
      if h : j + 1 < n then
        ac02Iff (ys.getD (j + 1) (.const false))
          (ac02Xor (ys.getD j (.const false)) (.var ⟨j + 1, h⟩))
      else .const true)

private theorem wordAssignment_eval_eq {n : Nat} {x : Word} (hx : x.length = n) (i : Fin n) :
    wordAssignment x i = OracleCircuit.lookup x i.val := by
  have hi : i.val < x.length := hx ▸ i.isLt
  simp [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi]

private theorem parityTraceVerifierAC02_spec (n D S : Nat) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (ys : List (AC02Formula n)) (hLen : ys.length = n)
    (hBnd : ∀ f ∈ ys, f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S) :
    (parityTraceVerifierAC02 n hn ys).hasNoXor = true ∧
    (parityTraceVerifierAC02 n hn ys).depth ≤ D + 5 ∧
    (parityTraceVerifierAC02 n hn ys).size ≤ n * (16 * S + 25) + 1 ∧
    ∀ x : Word, x.length = n →
      (parityTraceVerifierAC02 n hn ys).eval (wordAssignment x) =
        isParityTraceBool x (ys.map (·.eval (wordAssignment x))) := by
  have hGet : ∀ j : Nat,
      (ys.getD j (.const false)).hasNoXor = true ∧
      (ys.getD j (.const false)).depth ≤ D ∧ (ys.getD j (.const false)).size ≤ S := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hq : ys[j]? with
    | none => simp [AC02Formula.hasNoXor, AC02Formula.depth, AC02Formula.size, hS]
    | some f => exact hBnd f (List.mem_of_getElem? hq)
  have hVar : ∀ i : Fin n,
      (AC02Formula.var i).hasNoXor = true ∧ (AC02Formula.var i).depth ≤ D ∧
      (AC02Formula.var i).size ≤ S := fun _ =>
    ⟨rfl, Nat.zero_le D, hS⟩
  have hBase := ac02Iff_spec (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) (hGet 0) (hVar ⟨0, hn⟩)
  let steps : List (AC02Formula n) := (List.range (n - 1)).map fun j =>
    if h : j + 1 < n then
      ac02Iff (ys.getD (j + 1) (.const false))
        (ac02Xor (ys.getD j (.const false)) (.var ⟨j + 1, h⟩))
    else .const true
  have hStep : ∀ f ∈ steps, f.hasNoXor = true ∧ f.depth ≤ D + 4 ∧ f.size ≤ 16 * S + 25 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
    split_ifs with hjn
    · have hX := ac02Xor_spec (ys.getD j (.const false)) (.var ⟨j + 1, hjn⟩) (hGet j) (hVar ⟨j + 1, hjn⟩)
      have hI := ac02Iff_spec (D := D + 2) (S := 4 * S + 5) (ys.getD (j + 1) (.const false)) _
        ⟨(hGet (j + 1)).1, Nat.le_trans (hGet (j + 1)).2.1 (Nat.le_add_right D 2),
          Nat.le_trans (hGet (j + 1)).2.2 (by omega)⟩
        ⟨hX.1, hX.2.1, hX.2.2.1⟩
      exact ⟨hI.1, by omega, by omega⟩
    · exact ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]⟩
  have hAllBnd : ∀ f ∈ ac02Iff (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) :: steps,
      f.hasNoXor = true ∧ f.depth ≤ D + 4 ∧ f.size ≤ 16 * S + 25 := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | hst
    · exact ⟨hBase.1, by omega, by omega⟩
    · exact hStep f hst
  refine ⟨allNoXor_of_forall _ fun f hf => (hAllBnd f hf).1,
    by change 1 + AC02Formula.depth.maxDepth
           (ac02Iff (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) :: steps) ≤ D + 5
       have := maxDepth_le_of_forall _ fun f hf => (hAllBnd f hf).2.1; omega,
    by change 1 + AC02Formula.size.sumSize
           (ac02Iff (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) :: steps) ≤ n * (16 * S + 25) + 1
       have := sumSize_le_of_forall _ fun f hf => (hAllBnd f hf).2.2
       have hls : (ac02Iff (ys.getD 0 (.const false)) (.var ⟨0, hn⟩) :: steps).length = n := by
         simp [steps]; omega
       rw [hls] at this; omega,
    fun x hx => ?_⟩
  have hLookupY : ∀ j < n,
      (ys.getD j (.const false)).eval (wordAssignment x) =
        OracleCircuit.lookup (ys.map (·.eval (wordAssignment x))) j := fun j hj => by
    simp only [OracleCircuit.lookup, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hLen.symm ▸ hj), Option.map_some, Option.getD_some]
  dsimp only [parityTraceVerifierAC02, AC02Formula.eval]
  rw [evalAnd_eq_all, List.all_cons, hBase.2.2.2]
  dsimp only [isParityTraceBool]
  rw [List.length_map, hLen, hx]
  have hn0 : 0 < n := by omega
  simp only [decide_true, Bool.true_and, hn0, ↓reduceIte]
  rw [hLookupY 0 hn, show (AC02Formula.var ⟨0, hn⟩).eval (wordAssignment x) =
    OracleCircuit.lookup x 0 from wordAssignment_eval_eq hx ⟨0, hn⟩]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h j hj; split_ifs with hjn
    · have hst := h j (by omega)
      simp only [hjn, ↓reduceDIte] at hst
      have hX := ac02Xor_spec (ys.getD j (.const false)) (.var ⟨j + 1, hjn⟩) (hGet j) (hVar ⟨j + 1, hjn⟩)
      have hI := ac02Iff_spec (D := D + 2) (S := 4 * S + 5) (ys.getD (j + 1) (.const false)) _
        ⟨(hGet (j + 1)).1, Nat.le_trans (hGet (j + 1)).2.1 (Nat.le_add_right D 2),
          Nat.le_trans (hGet (j + 1)).2.2 (by omega)⟩
        ⟨hX.1, hX.2.1, hX.2.2.1⟩
      rw [hI.2.2.2, hX.2.2.2, hLookupY (j + 1) hjn, hLookupY j hj,
        show (AC02Formula.var ⟨j + 1, hjn⟩).eval (wordAssignment x) =
          OracleCircuit.lookup x (j + 1) from wordAssignment_eval_eq hx ⟨j + 1, hjn⟩] at hst
      exact hst
    · rfl
  · intro h j hj
    have hjn : j + 1 < n := by omega
    simp only [hjn, ↓reduceDIte]
    have hX := ac02Xor_spec (ys.getD j (.const false)) (.var ⟨j + 1, hjn⟩) (hGet j) (hVar ⟨j + 1, hjn⟩)
    have hI := ac02Iff_spec (D := D + 2) (S := 4 * S + 5) (ys.getD (j + 1) (.const false)) _
      ⟨(hGet (j + 1)).1, Nat.le_trans (hGet (j + 1)).2.1 (Nat.le_add_right D 2),
        Nat.le_trans (hGet (j + 1)).2.2 (by omega)⟩
      ⟨hX.1, hX.2.1, hX.2.2.1⟩
    rw [hI.2.2.2, hX.2.2.2, hLookupY (j + 1) hjn, hLookupY j (by omega),
      show (AC02Formula.var ⟨j + 1, hjn⟩).eval (wordAssignment x) =
        OracleCircuit.lookup x (j + 1) from wordAssignment_eval_eq hx ⟨j + 1, hjn⟩]
    have hj' := h j (by omega); simp only [hjn, ↓reduceIte] at hj'; exact hj'

/-- **Zero-False-Positive Parity-Trace `AC⁰` Fraction Lower Bound (`ac0_no_const_fraction_parity_trace`):**
For any constant fraction denominator `M ≥ 1`, depth `d`, and polynomial size parameters `(A, k)`
(with `A ≥ 1`), there exists `n ≥ 1` such that NO `n`-bit XOR-free `AC⁰` formula list of depth
`≤ d` and per-bit size `≤ A * (n + 2) ^ k` outputs `prefixParities x` on at least `2 ^ n / M`
inputs `x ∈ {0,1}^n`. -/
theorem ac0_no_const_fraction_parity_trace (M d A k : Nat) (hM : 1 ≤ M) (hA : 1 ≤ A) :
    ∃ n : Nat, 1 ≤ n ∧ ∀ ys : List (AC02Formula n),
      ys.length = n →
      (∀ f ∈ ys, f.hasNoXor = true ∧ f.depth ≤ d ∧ f.size ≤ A * (n + 2) ^ k) →
      ¬ (2 ^ n ≤ M * ((wordsOfLen n).filter
        (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x))).length) := by
  obtain ⟨n, hn, hNoAdv⟩ := ac0_parity_no_const_advantage (2 * M) (d + 6) (42 * A + 10) (k + 1) (by omega)
  refine ⟨n, hn, fun ys hLen hBnd hFrac => ?_⟩
  let S := A * (n + 2) ^ k
  have hS1 : 1 ≤ S := Nat.mul_pos hA (Nat.pow_pos (by omega))
  let V := parityTraceVerifierAC02 n hn ys
  have hV : V.hasNoXor = true ∧ V.depth ≤ d + 5 ∧ V.size ≤ n * (16 * S + 25) + 1 ∧
      ∀ x : Word, x.length = n →
        V.eval (wordAssignment x) = isParityTraceBool x (ys.map (·.eval (wordAssignment x))) :=
    parityTraceVerifierAC02_spec n d S hn hS1 ys hLen hBnd
  let lastF := ys.getD (n - 1) (.const false)
  have hLast : lastF.hasNoXor = true ∧ lastF.depth ≤ d ∧ lastF.size ≤ S := by
    dsimp only [lastF]; rw [List.getD_eq_getElem?_getD]
    cases hq : ys[n - 1]? with
    | none => exact ⟨rfl, Nat.zero_le _, hS1⟩
    | some f => exact hBnd f (List.mem_of_getElem? hq)
  let F1 : AC02Formula n := .andList [V, lastF]
  let F0 : AC02Formula n := .neg (.andList [V, .neg lastF])
  have hF1nox : F1.hasNoXor = true := by
    simp [F1, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hV.1, hLast.1]
  have hF0nox : F0.hasNoXor = true := by
    simp [F0, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hV.1, hLast.1]
  have hF1d : F1.depth ≤ d + 6 := by
    dsimp only [F1, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hF0d : F0.depth ≤ d + 6 := by
    dsimp only [F0, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hSizeBound : ∀ sz : Nat, sz ≤ n * (16 * S + 25) + S + 5 →
      sz ≤ (42 * A + 10) * (n + 2) ^ (k + 1) := fun sz hsz => by
    have hpow : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k _ (by omega)
    have h1 : S ≤ A * (n + 2) ^ k := Nat.le_refl _
    have h2 : n * (16 * S + 25) + S + 5 ≤ (n + 2) * (17 * S + 30) := by nlinarith
    have h3 : 17 * S + 30 ≤ (42 * A + 10) * (n + 2) ^ k := by
      dsimp only [S]; nlinarith
    calc sz ≤ (n + 2) * (17 * S + 30) := Nat.le_trans hsz h2
      _ ≤ (n + 2) * ((42 * A + 10) * (n + 2) ^ k) := Nat.mul_le_mul_left _ h3
      _ = (42 * A + 10) * (n + 2) ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have hF1s : F1.size ≤ (42 * A + 10) * (n + 2) ^ (k + 1) :=
    hSizeBound F1.size (by simp only [F1, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  have hF0s : F0.size ≤ (42 * A + 10) * (n + 2) ^ (k + 1) :=
    hSizeBound F0.size (by simp only [F0, AC02Formula.size, AC02Formula.size.sumSize]; omega)
  let C1sub := pwNoXorToAC0Circuit F1 hF1nox
  let C0sub := pwNoXorToAC0Circuit F0 hF0nox
  have hLastEq : ∀ x : Word, x.length = n →
      lastF.eval (wordAssignment x) =
        OracleCircuit.lookup (ys.map (·.eval (wordAssignment x))) (n - 1) := fun x _ => by
    have hlt : n - 1 < ys.length := by omega
    simp only [lastF, OracleCircuit.lookup, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  let hit := (wordsOfLen n).filter
    (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x))
  let hit1 := (wordsOfLen n).filter
    (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x) && parityWord x)
  let hit0 := (wordsOfLen n).filter
    (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x) && !parityWord x)
  have hSplit : hit.length ≤ hit1.length + hit0.length :=
    filter_length_le_add_of_imp (wordsOfLen n) _ _ _ fun x _ hx => by
      cases parityWord x <;> simp [hx]
  have hBal := parityWord_balanced_counts n hn
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    omega
  -- Helper for disjoint filter counts: if `p` and `q` are disjoint and both imply `r`, then `|p|+|q| ≤ |r|`.
  have hDisjSub : ∀ (p q r : Word → Bool),
      (∀ x ∈ wordsOfLen n, p x = true → q x = false) →
      (∀ x ∈ wordsOfLen n, p x = true → r x = true) →
      (∀ x ∈ wordsOfLen n, q x = true → r x = true) →
      ((wordsOfLen n).filter p).length + ((wordsOfLen n).filter q).length ≤
        ((wordsOfLen n).filter r).length := by
    intro p q r hdisj hp hr
    have hgen : ∀ l : List Word,
        (∀ x ∈ l, p x = true → q x = false) →
        (∀ x ∈ l, p x = true → r x = true) →
        (∀ x ∈ l, q x = true → r x = true) →
        (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
      intro l; induction l with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
          intro hd h1 h2
          have iht := ih (fun x hx => hd x (.tail _ hx)) (fun x hx => h1 x (.tail _ hx))
            (fun x hx => h2 x (.tail _ hx))
          simp only [List.filter_cons]
          cases hpa : p a with
          | true =>
              rw [hd a List.mem_cons_self hpa, h1 a List.mem_cons_self hpa]; simp; omega
          | false =>
              cases hqa : q a with
              | true => rw [h2 a List.mem_cons_self hqa]; simp; omega
              | false => cases r a <;> simp <;> omega
    exact hgen (wordsOfLen n) hdisj hp hr
  by_cases hCase : hit0.length ≤ hit1.length
  · -- `C1` has advantage `≥ 1 / (4M)` over `1 / 2`.
    have hHit1 : 2 ^ n ≤ 2 * M * hit1.length := by
      have : hit.length ≤ 2 * hit1.length := by omega
      have h1 : M * hit.length ≤ M * (2 * hit1.length) := Nat.mul_le_mul_left M this
      have h2 : M * (2 * hit1.length) = 2 * M * hit1.length := by ring
      exact Nat.le_trans hFrac (h2 ▸ h1)
    have hAgree1 : 2 ^ (n - 1) + hit1.length ≤
        ((wordsOfLen n).filter (fun x => decide (C1sub.1.eval x = parityWord x))).length := by
      rw [← hBal.2]
      refine hDisjSub (fun x => !parityWord x)
        (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x) && parityWord x)
        (fun x => decide (C1sub.1.eval x = parityWord x))
        (fun x _ hnp => by cases hpx : parityWord x <;> simp [hpx] at hnp ⊢)
        (fun x hx hnp => by
          have hlenx := (mem_wordsOfLen_iff n x).mp hx
          have hpx : parityWord x = false := by cases hp : parityWord x <;> simp [hp] at hnp ⊢
          rw [decide_eq_true_eq, C1sub.2.2.2.2.2 x hlenx, hpx]
          dsimp only [F1, AC02Formula.eval, AC02Formula.eval.evalAnd]
          rw [hV.2.2.2 x hlenx, hLastEq x hlenx]
          cases htr : isParityTraceBool x (ys.map (·.eval (wordAssignment x))) with
          | false => rfl
          | true =>
              have heq := (isParityTraceBool_eq_true_iff x _).mp htr
              rw [heq, show n = x.length from hlenx.symm, prefixParities_last_bit x (by omega), hpx]; rfl)
        (fun x hx h1 => by
          have hlenx := (mem_wordsOfLen_iff n x).mp hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          rw [decide_eq_true_eq, C1sub.2.2.2.2.2 x hlenx, h1.2]
          dsimp only [F1, AC02Formula.eval, AC02Formula.eval.evalAnd]
          rw [hV.2.2.2 x hlenx, h1.1, isParityTraceBool_prefixParities, hLastEq x hlenx, h1.1,
            show n = x.length from hlenx.symm, prefixParities_last_bit x (by omega), h1.2]; rfl)
    refine hNoAdv C1sub.1 C1sub.2.1 C1sub.2.2.1 (Nat.le_trans C1sub.2.2.2.1 hF1d)
      (by rw [C1sub.2.2.2.2.1]; exact hF1s) ?_
    have hmul : 4 * M * (2 ^ (n - 1) + hit1.length) ≤
        4 * M * ((wordsOfLen n).filter (fun x => decide (C1sub.1.eval x = parityWord x))).length :=
      Nat.mul_le_mul_left (4 * M) hAgree1
    have hlhs : (2 * M + 1) * 2 ^ n ≤ 4 * M * (2 ^ (n - 1) + hit1.length) := by
      have : 4 * M * 2 ^ (n - 1) = 2 * M * 2 ^ n := by rw [h2n]; ring
      have : 4 * M * (2 ^ (n - 1) + hit1.length) = 2 * M * 2 ^ n + 2 * (2 * M * hit1.length) := by
        rw [Nat.mul_add, this]; ring
      nlinarith
    rw [show 2 * (2 * M) = 4 * M by omega]
    exact Nat.le_trans hlhs hmul
  · -- `C0` (`¬(V ∧ ¬lastF)`) has advantage `≥ 1 / (4M)` over `1 / 2`.
    have hHit0 : 2 ^ n ≤ 2 * M * hit0.length := by
      have : hit.length ≤ 2 * hit0.length := by omega
      have h1 : M * hit.length ≤ M * (2 * hit0.length) := Nat.mul_le_mul_left M this
      have h2 : M * (2 * hit0.length) = 2 * M * hit0.length := by ring
      exact Nat.le_trans hFrac (h2 ▸ h1)
    have hAgree0 : 2 ^ (n - 1) + hit0.length ≤
        ((wordsOfLen n).filter (fun x => decide (C0sub.1.eval x = parityWord x))).length := by
      rw [← hBal.1]
      refine hDisjSub (fun x => parityWord x)
        (fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x) && !parityWord x)
        (fun x => decide (C0sub.1.eval x = parityWord x))
        (fun x _ hp => by simp [hp])
        (fun x hx hp => by
          have hlenx := (mem_wordsOfLen_iff n x).mp hx
          rw [decide_eq_true_eq, C0sub.2.2.2.2.2 x hlenx, hp]
          dsimp only [F0, AC02Formula.eval, AC02Formula.eval.evalAnd]
          rw [hV.2.2.2 x hlenx, hLastEq x hlenx]
          cases htr : isParityTraceBool x (ys.map (·.eval (wordAssignment x))) with
          | false => rfl
          | true =>
              have heq := (isParityTraceBool_eq_true_iff x _).mp htr
              rw [heq, show n = x.length from hlenx.symm, prefixParities_last_bit x (by omega), hp]; rfl)
        (fun x hx h0 => by
          have hlenx := (mem_wordsOfLen_iff n x).mp hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
          have hpx : parityWord x = false := by cases hp : parityWord x <;> simp [hp] at h0 ⊢
          rw [decide_eq_true_eq, C0sub.2.2.2.2.2 x hlenx, hpx]
          dsimp only [F0, AC02Formula.eval, AC02Formula.eval.evalAnd]
          rw [hV.2.2.2 x hlenx, h0.1, isParityTraceBool_prefixParities, hLastEq x hlenx, h0.1,
            show n = x.length from hlenx.symm, prefixParities_last_bit x (by omega), hpx]; rfl)
    refine hNoAdv C0sub.1 C0sub.2.1 C0sub.2.2.1 (Nat.le_trans C0sub.2.2.2.1 hF0d)
      (by rw [C0sub.2.2.2.2.1]; exact hF0s) ?_
    have hmul : 4 * M * (2 ^ (n - 1) + hit0.length) ≤
        4 * M * ((wordsOfLen n).filter (fun x => decide (C0sub.1.eval x = parityWord x))).length :=
      Nat.mul_le_mul_left (4 * M) hAgree0
    have hlhs : (2 * M + 1) * 2 ^ n ≤ 4 * M * (2 ^ (n - 1) + hit0.length) := by
      have : 4 * M * 2 ^ (n - 1) = 2 * M * 2 ^ n := by rw [h2n]; ring
      have : 4 * M * (2 ^ (n - 1) + hit0.length) = 2 * M * 2 ^ n + 2 * (2 * M * hit0.length) := by
        rw [Nat.mul_add, this]; ring
      nlinarith
    rw [show 2 * (2 * M) = 4 * M by omega]
    exact Nat.le_trans hlhs hmul

/-- `Σ^B_0` formula asserting that single-row string `Y` (length `nVar`) is the running parity
prefix of row `iVar` of flat array `X` (length `aVar * nVar`). -/
def singleRowParityForm (X Y : Nat) (iVar jVar nVar : Nat) : SigmaB0Form :=
  let baseIdx := NumTerm.mul (.var iVar) (.var nVar)
  .and
    (.imp (.lt .zero (.var nVar)) (.iff (.mem .zero Y) (.mem baseIdx X)))
    (.bAll jVar (.var nVar)
      (.imp (.lt (.add (.var jVar) .one) (.var nVar))
        (.iff (.mem (.add (.var jVar) .one) Y)
          (.xorForm (.mem (.var jVar) Y) (.mem (.add baseIdx (.add (.var jVar) .one)) X)))))

/-- `Σ^B_0` formula asserting that row `iVar` of flat witness array `W` (length `aVar * nVar`) is
the running parity prefix of row `iVar` of flat input array `X`. -/
def flatRowParityForm (X W : Nat) (iVar jVar nVar : Nat) : SigmaB0Form :=
  let baseIdx := NumTerm.mul (.var iVar) (.var nVar)
  .and
    (.imp (.lt .zero (.var nVar)) (.iff (.mem baseIdx W) (.mem baseIdx X)))
    (.bAll jVar (.var nVar)
      (.imp (.lt (.add (.var jVar) .one) (.var nVar))
        (.iff (.mem (.add baseIdx (.add (.var jVar) .one)) W)
          (.xorForm (.mem (.add baseIdx (.var jVar)) W)
            (.mem (.add baseIdx (.add (.var jVar) .one)) X)))))

/-- Prenex `∀∃∀` Bounded Replacement KPT body for multi-row running parity:
`∀i < a, singleRowParityForm(X, Z, i) → flatRowParityForm(X, W, i)`. -/
def bbParityKPTBody (X W Z : Nat) (aVar nVar iVar jVar : Nat) : SigmaB0Form :=
  .bAll iVar (.var aVar)
    (.imp (singleRowParityForm X Z iVar jVar nVar) (flatRowParityForm X W iVar jVar nVar))

/-- Semantics of `singleRowParityForm`: holds iff `σ Y` matches `isParityTraceBool` on row `i`
of `σ X` (when `(σ Y).length = n`). -/
theorem satSigmaB0_singleRowParityForm (X Y iVar jVar nVar : Nat)
    (hij : iVar ≠ jVar) (_hin : iVar ≠ nVar) (hjn : jVar ≠ nVar)
    (ρ : Nat → Nat) (σ : Nat → Word) (hyLen : (σ Y).length = ρ nVar) :
    satSigmaB0 ρ σ (singleRowParityForm X Y iVar jVar nVar) =
      isParityTraceBool (evalRowWord (σ X) (ρ iVar) (ρ nVar)) (σ Y) := by
  have hRowLk : ∀ k < ρ nVar,
      OracleCircuit.lookup (evalRowWord (σ X) (ρ iVar) (ρ nVar)) k =
        OracleCircuit.lookup (σ X) (ρ iVar * ρ nVar + k) := fun k hk => by
    simp [evalRowWord, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hk]
  dsimp only [singleRowParityForm, isParityTraceBool]
  rw [evalRowWord_length, hyLen]; simp only [decide_true, Bool.true_and]
  simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0_xorForm,
    NumTerm.eval, NumTerm.evalLen]
  congr 1
  · by_cases h0 : 0 < ρ nVar
    · simp only [h0, ↓reduceIte, decide_true, Bool.not_true, Bool.false_or, hRowLk 0 h0,
        Nat.add_zero]
    · simp [h0]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    constructor <;> intro h j hj
    · have hj' := h j hj
      simp only [updateEnv_same, updateEnv_ne _ _ hij, updateEnv_ne _ _ (Ne.symm hjn)] at hj'
      by_cases hjs : j + 1 < ρ nVar
      · simp only [hjs, decide_true, Bool.not_true, Bool.false_or] at hj'
        simpa only [hjs, ↓reduceIte, hRowLk (j + 1) hjs] using hj'
      · simp [hjs]
    · have hj' := h j hj
      simp only [updateEnv_same, updateEnv_ne _ _ hij, updateEnv_ne _ _ (Ne.symm hjn)]
      by_cases hjs : j + 1 < ρ nVar
      · simp only [hjs, ↓reduceIte, hRowLk (j + 1) hjs] at hj'
        simpa only [hjs, decide_true, Bool.not_true, Bool.false_or] using hj'
      · simp [decide_eq_false hjs]

/-- Semantics of `flatRowParityForm`: holds iff `evalRowWord (σ W) (ρ iVar) (ρ nVar)` satisfies
`isParityTraceBool` on `evalRowWord (σ X) (ρ iVar) (ρ nVar)`. -/
theorem satSigmaB0_flatRowParityForm (X W iVar jVar nVar : Nat)
    (hij : iVar ≠ jVar) (_hin : iVar ≠ nVar) (hjn : jVar ≠ nVar)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (flatRowParityForm X W iVar jVar nVar) =
      isParityTraceBool (evalRowWord (σ X) (ρ iVar) (ρ nVar))
        (evalRowWord (σ W) (ρ iVar) (ρ nVar)) := by
  have hRowLk : ∀ (w : Word) (k : Nat), k < ρ nVar →
      OracleCircuit.lookup (evalRowWord w (ρ iVar) (ρ nVar)) k =
        OracleCircuit.lookup w (ρ iVar * ρ nVar + k) := fun w k hk => by
    simp [evalRowWord, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hk]
  dsimp only [flatRowParityForm, isParityTraceBool]
  rw [evalRowWord_length, evalRowWord_length]; simp only [decide_true, Bool.true_and]
  simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0_xorForm,
    NumTerm.eval, NumTerm.evalLen]
  congr 1
  · by_cases h0 : 0 < ρ nVar
    · simp only [h0, ↓reduceIte, decide_true, Bool.not_true, Bool.false_or,
        hRowLk _ 0 h0, Nat.add_zero]
    · simp [h0]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    constructor <;> intro h j hj
    · have hj' := h j hj
      simp only [updateEnv_same, updateEnv_ne _ _ hij, updateEnv_ne _ _ (Ne.symm hjn)] at hj'
      by_cases hjs : j + 1 < ρ nVar
      · simp only [hjs, decide_true, Bool.not_true, Bool.false_or] at hj'
        simpa only [hjs, ↓reduceIte, hRowLk _ j hj, hRowLk _ (j + 1) hjs] using hj'
      · simp [hjs]
    · have hj' := h j hj
      simp only [updateEnv_same, updateEnv_ne _ _ hij, updateEnv_ne _ _ (Ne.symm hjn)]
      by_cases hjs : j + 1 < ρ nVar
      · simp only [hjs, ↓reduceIte, hRowLk _ j hj, hRowLk _ (j + 1) hjs] at hj'
        simpa only [hjs, decide_true, Bool.not_true, Bool.false_or] using hj'
      · simp [decide_eq_false hjs]

private def listRowPack (rows : List Word) : Word := rows.flatten

private theorem listRowPack_length (a n : Nat) :
    ∀ (rows : List Word), rows.length = a → (∀ w ∈ rows, w.length = n) →
      (listRowPack rows).length = a * n
  | [], hlen, _ => by simp [listRowPack, ← hlen]
  | w :: ws, hlen, hAll => by
      cases a with
      | zero => simp at hlen
      | succ a' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have htl := listRowPack_length a' n ws hlen (fun u hu => hAll u (.tail _ hu))
          dsimp only [listRowPack] at htl ⊢
          rw [List.flatten_cons, List.length_append, hAll w List.mem_cons_self, htl, Nat.succ_mul]
          omega

private theorem evalRowWord_listRowPack (n : Nat) :
    ∀ (rows : List Word) (i : Nat) (hi : i < rows.length),
      (∀ w ∈ rows, w.length = n) →
      evalRowWord (listRowPack rows) i n = rows[i]'hi
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: ws, 0, _, hAll => by
      have hw : w.length = n := hAll w List.mem_cons_self
      apply List.ext_getElem (by simp [evalRowWord_length, hw])
      intro j hj1 hj2
      rw [evalRowWord_length] at hj1
      simp only [evalRowWord, listRowPack, List.flatten_cons, List.getElem_map, List.getElem_range,
        Nat.zero_mul, Nat.zero_add, OracleCircuit.lookup,
        List.getElem?_append_left (hw.symm ▸ hj1), List.getElem?_eq_getElem (hw.symm ▸ hj1),
        Option.getD_some, List.getElem_cons_zero]
  | w :: ws, i + 1, hi, hAll => by
      have hw : w.length = n := hAll w List.mem_cons_self
      have hi' : i < ws.length := Nat.lt_of_succ_lt_succ hi
      have hih := evalRowWord_listRowPack n ws i hi' (fun u hu => hAll u (.tail _ hu))
      rw [List.getElem_cons_succ, ← hih]
      apply List.ext_getElem (by rw [evalRowWord_length, evalRowWord_length])
      intro j hj1 _
      rw [evalRowWord_length] at hj1
      have hpos : (i + 1) * n + j = w.length + (i * n + j) := by rw [hw, Nat.succ_mul]; omega
      simp only [evalRowWord, listRowPack, List.flatten_cons, List.getElem_map, List.getElem_range,
        OracleCircuit.lookup, hpos, List.getElem?_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left]

private def allRowTuples (a n : Nat) : List (List Word) :=
  match a with
  | 0 => [[]]
  | a' + 1 => (wordsOfLen n).flatMap fun w => (allRowTuples a' n).map (w :: ·)

private theorem allRowTuples_length (a n : Nat) :
    (allRowTuples a n).length = (2 ^ n) ^ a := by
  induction a with
  | zero => simp [allRowTuples]
  | succ a' ih =>
      simp only [allRowTuples, List.length_flatMap, List.length_map, ih]
      have hsum : ∀ (l : List Word) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ tl iht => simp only [List.map_cons, List.sum_cons, iht, List.length_cons, Nat.succ_mul]; omega
      rw [hsum, wordsOfLen_length, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allRowTuples_spec {a n : Nat} {rows : List Word}
    (h : rows ∈ allRowTuples a n) :
    rows.length = a ∧ ∀ w ∈ rows, w.length = n := by
  induction a generalizing rows with
  | zero =>
      simp only [allRowTuples, List.mem_singleton] at h; subst h; exact ⟨rfl, fun _ h => by cases h⟩
  | succ a' ih =>
      simp only [allRowTuples, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨w, hw, tl, htl, rfl⟩
      obtain ⟨hl, ha⟩ := ih htl
      refine ⟨by simp [hl], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact (mem_wordsOfLen_iff n u).mp hw
      · exact ha u hu'

private theorem mem_allRowTuples_of_spec {a n : Nat} {rows : List Word}
    (hlen : rows.length = a) (hAll : ∀ w ∈ rows, w.length = n) :
    rows ∈ allRowTuples a n := by
  induction a generalizing rows with
  | zero =>
      cases rows with
      | nil => simp [allRowTuples]
      | cons _ _ => simp at hlen
  | succ a' ih =>
      cases rows with
      | nil => simp at hlen
      | cons w ws =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [allRowTuples, List.mem_flatMap, List.mem_map]
          exact ⟨w, (mem_wordsOfLen_iff n w).mpr (hAll w List.mem_cons_self),
            ws, ih hlen (fun u hu => hAll u (.tail _ hu)), rfl⟩

private theorem nat_sum_le_mul_max {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun x hx => h x (.tail _ hx)
      omega

private theorem exists_ge_avg_of_sum {α : Type} (l : List α) (f : α → Nat) (N : Nat)
    (hne : l ≠ []) (hSum : N ≤ (l.map f).sum) :
    ∃ x ∈ l, N ≤ l.length * f x := by
  by_contra hAll
  have hLt : ∀ x ∈ l, l.length * f x < N := fun x hx =>
    Nat.lt_of_not_ge fun hge => hAll ⟨x, hx, hge⟩
  have hLenPos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hSumMul : l.length * (l.map f).sum < l.length * N := by
    have hGen : ∀ s : List α, (∀ x ∈ s, l.length * f x < N) → s ≠ [] →
        l.length * (s.map f).sum < s.length * N := by
      intro s; induction s with
      | nil => intro _ hs; exact absurd rfl hs
      | cons a tl ih =>
          intro hlt _
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
          have ha := hlt a List.mem_cons_self
          cases tl with
          | nil => simp; omega
          | cons b tl' =>
              have iht := ih (fun x hx => hlt x (.tail _ hx)) (List.cons_ne_nil b tl')
              omega
    exact hGen l hLt hne
  have hGe : l.length * N ≤ l.length * (l.map f).sum := Nat.mul_le_mul_left l.length hSum
  omega

private theorem pigeonhole_fin_missing (K : Nat) (f : List Nat) (hlen : f.length ≤ K) :
    ∃ i < K + 1, i ∉ f := by
  by_contra hAll
  have hCov : ∀ i ∈ List.range (K + 1), i ∈ f := fun i hi =>
    Classical.byContradiction fun hni => hAll ⟨i, List.mem_range.mp hi, hni⟩
  have hNd : (List.range (K + 1)).Nodup := List.nodup_range
  have hLe : ∀ (s t : List Nat), s.Nodup → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length := by
    intro s; induction s with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
        intro t hnd hsub
        classical
        have ha : a ∈ t := hsub a List.mem_cons_self
        have hnd' := List.nodup_cons.mp hnd
        have hsub' : ∀ x ∈ tl, x ∈ t.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun heq => by rw [heq] at hx; exact hnd'.1 hx)).mpr
            (hsub x (.tail _ hx))
        have iht := ih (t.erase a) hnd'.2 hsub'
        have hEl : (t.erase a).length + 1 = t.length := by
          have := List.length_erase_of_mem ha
          have hpos : 0 < t.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]; omega
  have := hLe (List.range (K + 1)) f hNd hCov
  rw [List.length_range] at this; omega

private def allIdxLists (a : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (List.range a).flatMap fun i => (allIdxLists a r).map (i :: ·)

private theorem allIdxLists_length (a : Nat) : ∀ r : Nat, (allIdxLists a r).length = a ^ r
  | 0 => rfl
  | r + 1 => by
      simp only [allIdxLists, List.length_flatMap, List.length_map, allIdxLists_length a r]
      have hsum : ∀ (l : List Nat) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega
      rw [hsum, List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allIdxLists {a : Nat} : ∀ {r : Nat} {l : List Nat},
    l.length = r → (∀ i ∈ l, i < a) → l ∈ allIdxLists a r
  | 0, [], _, _ => by simp [allIdxLists]
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], h, _ => by simp at h
  | r + 1, i :: tl, h, hall => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [allIdxLists, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hall i List.mem_cons_self, tl, mem_allIdxLists h (fun j hj => hall j (.tail _ hj)), rfl⟩

private theorem runAdaptiveKPT_go_extract {K : Nat} (roundFn : Fin K → List Word → Word)
    (τ : Word → Option Word) :
    ∀ (rem r : Nat) (_hadd : r + rem = K) (hist : List Word) (y : Word),
      hist.length = r →
      runAdaptiveKPT.go K roundFn τ r hist = some y →
      ∃ (rFin : Fin K) (hist' : List Word),
        r ≤ rFin.val ∧ hist'.length = rFin.val ∧
        (∀ z ∈ hist', z ∈ hist ∨ ∃ w : Word, τ w = some z) ∧
        roundFn rFin hist' = y ∧ τ y = none := by
  intro rem; induction rem with
  | zero =>
      intro r hadd hist y _ hrun
      unfold runAdaptiveKPT.go at hrun
      have hge : ¬ r < K := by omega
      simp [hge] at hrun
  | succ rem ih =>
      intro r hadd hist y hlen hrun
      unfold runAdaptiveKPT.go at hrun
      have hlt : r < K := by omega
      simp only [hlt, ↓reduceDIte] at hrun
      cases hτ : τ (roundFn ⟨r, hlt⟩ hist) with
      | none =>
          rw [hτ] at hrun
          cases hrun
          exact ⟨⟨r, hlt⟩, hist, Nat.le_refl r, hlen, fun _ hz => Or.inl hz, rfl, hτ⟩
      | some z =>
          rw [hτ] at hrun
          obtain ⟨rFin, hist', hrle, hlen', hmem', hfn, hnone⟩ :=
            ih (r + 1) (by omega) (hist ++ [z]) y (by simp [hlen]) hrun
          refine ⟨rFin, hist', by omega, hlen', fun u hu => ?_, hfn, hnone⟩
          rcases hmem' u hu with hu1 | hu2
          · rcases List.mem_append.mp hu1 with huH | huZ
            · exact Or.inl huH
            · rcases List.mem_singleton.mp huZ with rfl
              exact Or.inr ⟨roundFn ⟨r, hlt⟩ hist, hτ⟩
          · exact Or.inr hu2

private def findBadRow (rows : List Word) (n : Nat) (W : Word) : Option Nat :=
  (List.range rows.length).find? fun i =>
    !isParityTraceBool (rows.getD i []) (evalRowWord W i n)

private theorem setRow_list_spec {a n : Nat} (rows : List Word) (hLen : rows.length = a)
    (hAll : ∀ w ∈ rows, w.length = n) (iStar : Nat) (hiStar : iStar < a) (x : Word) (hx : x.length = n) :
    (rows.set iStar x).length = a ∧
    (∀ w ∈ rows.set iStar x, w.length = n) ∧
    (rows.set iStar x).getD iStar [] = x ∧
    (∀ j : Nat, j < a → j ≠ iStar → (rows.set iStar x).getD j [] = rows.getD j []) := by
  have hLenSet : (rows.set iStar x).length = a := by rw [List.length_set, hLen]
  refine ⟨hLenSet, fun w hw => ?_, ?_, fun j hj hne => ?_⟩
  · rcases List.mem_iff_getElem.mp hw with ⟨idx, hidx, rfl⟩
    by_cases heq : iStar = idx
    · subst heq; rw [List.getElem_set_self]; exact hx
    · rw [List.getElem_set_ne heq]; exact hAll _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hLenSet]; exact hiStar), Option.getD_some,
      List.getElem_set_self]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hLenSet]; exact hj),
      List.getElem?_eq_getElem (by rw [hLen]; exact hj),
      Option.getD_some, Option.getD_some, List.getElem_set_ne (Ne.symm hne)]

private theorem sum_replicate_nat (a n : Nat) : (List.replicate a n).sum = a * n := by
  induction a with
  | zero => simp
  | succ a' ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

private theorem allRowTuples_split_coord (a n iStar : Nat) (hiStar : iStar < a)
    (P : List Word → Bool) :
    ((allRowTuples a n).filter P).length * 2 ^ n =
      ((allRowTuples a n).map fun base =>
        ((wordsOfLen n).filter fun x => P (base.set iStar x)).length).sum := by
  -- Both sides count pairs `(rows, y)` with `rows ∈ allRowTuples a n`, `y ∈ wordsOfLen n`, `P rows = true`
  -- via the involution `(base, x) ↦ (base.set iStar x, base[iStar])`.
  let S := (allRowTuples a n).flatMap fun rows => (wordsOfLen n).map (fun y => (rows, y))
  have hLHS : (S.filter fun p => P p.1).length = ((allRowTuples a n).filter P).length * 2 ^ n := by
    have hgen : ∀ l : List (List Word),
        ((l.flatMap fun rows => (wordsOfLen n).map fun y => (rows, y)).filter fun p => P p.1).length =
          (l.filter P).length * 2 ^ n := by
      intro l; induction l with
      | nil => simp
      | cons r tl ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
          have hStep : (((wordsOfLen n).map fun y => (r, y)).filter fun p => P p.1).length =
              if P r then 2 ^ n else 0 := by
            have h1 : (((wordsOfLen n).map fun y => (r, y)).filter fun p => P p.1) =
                if P r then (wordsOfLen n).map fun y => (r, y) else [] := by
              cases hpr : P r with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff]
                  intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [hpr]
              | true =>
                  simp only [↓reduceIte, List.filter_eq_self]
                  intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hpr
            rw [h1]; cases P r <;> simp [wordsOfLen_length]
          rw [hStep]
          cases P r
          · simp
          · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]; omega
    exact hgen (allRowTuples a n)
  have hRHS : (S.filter fun p => P (p.1.set iStar p.2)).length =
      ((allRowTuples a n).map fun base =>
        ((wordsOfLen n).filter fun x => P (base.set iStar x)).length).sum := by
    have hgen : ∀ l : List (List Word),
        ((l.flatMap fun base => (wordsOfLen n).map fun x => (base, x)).filter
          fun p => P (p.1.set iStar p.2)).length =
        (l.map fun base => ((wordsOfLen n).filter fun x => P (base.set iStar x)).length).sum := by
      intro l; induction l with
      | nil => simp
      | cons r tl ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
            List.sum_cons]
          congr 1
          clear ih tl
          induction wordsOfLen n with
          | nil => rfl
          | cons x xs ihx =>
              simp only [List.map_cons, List.filter_cons]
              cases P (r.set iStar x) <;> simp [ihx]
    exact hgen (allRowTuples a n)
  -- Bijection `φ(base, x) = (base.set iStar x, base.getD iStar [])` is an involution on `S`.
  let swap : List Word × Word → List Word × Word := fun p => (p.1.set iStar p.2, p.1.getD iStar [])
  have hNdS : S.Nodup := by
    have hNdRows : (allRowTuples a n).Nodup := by
      clear S hLHS hRHS swap hiStar
      induction a with
      | zero => simp [allRowTuples]
      | succ a' ih =>
          dsimp only [allRowTuples]
          refine List.nodup_flatMap.mpr ⟨fun w _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
          have hpw := wordsOfLen_nodup n
          refine List.Pairwise.imp ?_ hpw
          intro w1 w2 hne u hu1 hu2
          rcases List.mem_map.mp hu1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hu2 with ⟨_, _, heq⟩
          exact hne (List.cons.inj heq).1.symm
    refine List.nodup_flatMap.mpr ⟨fun r _ => (wordsOfLen_nodup n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine List.Pairwise.imp ?_ hNdRows
    intro r1 r2 hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hInv : ∀ p ∈ S, swap p ∈ S ∧ swap (swap p) = p := by
    intro p hp; rcases p with ⟨base, x⟩
    simp only [S, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨_, hbase, _, hx, heq⟩
    cases heq
    obtain ⟨hlb, hab⟩ := mem_allRowTuples_spec hbase
    have hlx := (mem_wordsOfLen_iff n x).mp hx
    have hset := setRow_list_spec base hlb hab iStar hiStar x hlx
    have hget : base.getD iStar [] = base[iStar]'(hlb.symm ▸ hiStar) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlb.symm ▸ hiStar)]
    refine ⟨?_, ?_⟩
    · simp only [S, swap, List.mem_flatMap, List.mem_map]
      exact ⟨base.set iStar x, mem_allRowTuples_of_spec hset.1 hset.2.1,
        base.getD iStar [], (mem_wordsOfLen_iff n _).mpr (by rw [hget]; exact hab _ (List.getElem_mem _)), rfl⟩
    · simp only [swap, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem (by simp [List.length_set])
        intro j hj1 hj2
        by_cases hje : j = iStar
        · subst hje; rw [List.getElem_set_self, hget]
        · rw [List.getElem_set_ne (Ne.symm hje), List.getElem_set_ne (Ne.symm hje)]
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_set, hlb]; exact hiStar),
          Option.getD_some, List.getElem_set_self]
  have hSwapLen : ∀ (f g : List Word × Word → Bool),
      (∀ p ∈ S, f (swap p) = g p) → (S.filter f).length = (S.filter g).length := by
    intro f g hfg
    have hle : ∀ (f1 g1 : List Word × Word → Bool),
        (∀ p ∈ S, f1 (swap p) = g1 p) → (S.filter g1).length ≤ (S.filter f1).length := by
      intro f1 g1 h1
      have hInj : ∀ p ∈ S.filter g1, ∀ q ∈ S.filter g1, swap p = swap q → p = q := fun p hp q hq heq => by
        have hpS := (List.mem_filter.mp hp).1; have hqS := (List.mem_filter.mp hq).1
        rw [← (hInv p hpS).2, ← (hInv q hqS).2, heq]
      have hMem : ∀ p ∈ S.filter g1, swap p ∈ S.filter f1 := fun p hp => by
        rcases List.mem_filter.mp hp with ⟨hpS, hgp⟩
        exact List.mem_filter.mpr ⟨(hInv p hpS).1, by rw [h1 p hpS, hgp]⟩
      have hCard : ∀ (l1 l2 : List (List Word × Word)), l1.Nodup →
          (∀ p ∈ l1, swap p ∈ l2) → (∀ p ∈ l1, ∀ q ∈ l1, swap p = swap q → p = q) →
          l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _ _; simp
        | cons a tl ih =>
            intro l2 hnd hsub hinj
            classical
            have hnd' := List.nodup_cons.mp hnd
            have ha := hsub a List.mem_cons_self
            have hsub' : ∀ p ∈ tl, swap p ∈ l2.erase (swap a) := fun p hp =>
              (List.mem_erase_of_ne (fun heq => by
                have hpa := hinj p (.tail _ hp) a List.mem_cons_self heq
                rw [hpa] at hp; exact hnd'.1 hp)).mpr (hsub p (.tail _ hp))
            have iht := ih (l2.erase (swap a)) hnd'.2 hsub'
              (fun p hp q hq => hinj p (.tail _ hp) q (.tail _ hq))
            have hEl : (l2.erase (swap a)).length + 1 = l2.length := by
              have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; omega
            simp only [List.length_cons]; omega
      exact hCard (S.filter g1) (S.filter f1) (hNdS.filter g1) hMem hInj
    exact Nat.le_antisymm
      (hle g f fun p hp => by rw [← hfg (swap p) (hInv p hp).1, (hInv p hp).2])
      (hle f g hfg)
  rw [← hLHS, ← hRHS]
  exact hSwapLen (fun p => P p.1) (fun p => P (p.1.set iStar p.2)) (fun _ _ => rfl)

/-- **Unconditional Independence `V⁰ ⊬ BB(Σ^B_0)` (`v0_unprovable_bbSigmaB0_parity`):**
No `SecondOrderKPTProof .v0` proof exists for the multi-row running-parity Bounded Replacement
KPT sequent `[(X, a * n)] ⊢ [∃W (|W| = a * n), ∀Z (|Z| = n), ∀i < a, ParityTrace(X^{[i]}, Z) →`
`ParityTrace(X^{[i]}, W^{[i]})]`.
This unconditionally separates `V⁰` from `V⁰ + BB(Σ^B_0)` using zero cryptographic or complexity
hypotheses (only the Razborov–Smolensky `PARITY ∉ AC⁰` correlation lower bound). -/
theorem v0_unprovable_bbSigmaB0_parity
    (X W Z aVar nVar iVar jVar : Nat)
    (hXW : X ≠ W) (hXZ : X ≠ Z) (hWZ : W ≠ Z)
    (han : aVar ≠ nVar) (_hai : aVar ≠ iVar) (_haj : aVar ≠ jVar)
    (hni : nVar ≠ iVar) (hnj : nVar ≠ jVar) (hij : iVar ≠ jVar) :
    IsEmpty (SecondOrderKPTProof .v0
      [(X, .mul (.var aVar) (.var nVar))] []
      [.s2 W (.mul (.var aVar) (.var nVar)) Z (.var nVar)
        (bbParityKPTBody X W Z aVar nVar iVar jVar)]) := by
  refine ⟨fun π => ?_⟩
  let K := π.kptRounds
  let a := K + 1
  obtain ⟨dP, lP, kP, hSpec⟩ := compileKPT_AC0_spec π
  -- Finite key space of `(r, iStar, idxList)` with `r < K`, `iStar < a`, `idxList.length = r`, `iStar ∉ idxList`.
  let keys : List (Nat × Nat × List Nat) :=
    (List.range K).flatMap fun r =>
      (List.range a).flatMap fun iStar =>
        (allIdxLists a r).map fun idxs => (r, iStar, idxs)
  let M := max 1 keys.length
  have hM1 : 1 ≤ M := Nat.le_max_left 1 keys.length
  -- Obtain `n ≥ 1` defeating any `1 / M` parity-trace fraction for `AC⁰` of depth `≤ dP`,
  -- size `≤ ((a + 1) * (n + 2)) ^ kP`.
  obtain ⟨n, hn, hNoTrace⟩ := ac0_no_const_fraction_parity_trace M dP ((a + 1) ^ kP) kP hM1
    (Nat.one_le_pow kP _ (by omega))
  let ρ : Nat → Nat := updateEnv (updateEnv (fun _ => 0) aVar a) nVar n
  have hρa : ρ aVar = a := by simp [ρ, updateEnv, han]
  have hρn : ρ nVar = n := by simp [ρ]
  -- For every `a`-tuple of `n`-bit words, the `K`-round Student wins against the honest Teacher.
  have hWinAll : ∀ rows ∈ allRowTuples a n,
      ∃ key ∈ keys, ∃ (hr : key.1 < K),
        key.2.1 < a ∧ key.2.2.length = key.1 ∧ key.2.1 ∉ key.2.2 ∧
        (∀ idx ∈ key.2.2, idx < a) ∧
        let σ := updateEnv (fun _ => []) X (listRowPack rows)
        let hist := key.2.2.map fun idx => prefixParities (rows.getD idx [])
        evalRowWord ((kptEval π ρ σ hist).cands ⟨key.1, hr⟩) key.2.1 n =
          prefixParities (rows.getD key.2.1 []) := by
    intro rows hrows
    obtain ⟨hRlen, hRall⟩ := mem_allRowTuples_spec hrows
    let σ : Nat → Word := updateEnv (fun _ => []) X (listRowPack rows)
    let τ : Word → Option Word := fun candW =>
      match findBadRow rows n candW with
      | some idx => some (prefixParities (rows.getD idx []))
      | none => none
    have hLenCtx : ∀ p ∈ [(X, NumTerm.mul (.var aVar) (.var nVar))], (σ p.1).length = p.2.eval ρ σ := by
      intro p hp; rcases List.mem_singleton.mp hp with rfl
      simp only [σ, updateEnv_same, NumTerm.eval, NumTerm.evalLen, hρa, hρn]
      exact listRowPack_length a n rows hRlen hRall
    have hHonest : IsHonestSOTeacher ρ σ W Z (.var nVar) (bbParityKPTBody X W Z aVar nVar iVar jVar) τ := by
      intro candW
      dsimp only [τ]
      cases hFind : findBadRow rows n candW with
      | some idx =>
          have hMem := List.mem_of_find?_eq_some hFind
          have hSat := List.find?_some hFind
          have hIdxLt : idx < a := by rw [List.mem_range, hRlen] at hMem; exact hMem
          have hRowEq : evalRowWord (σ X) idx n = rows.getD idx [] := by
            simp only [σ, updateEnv_same]
            rw [evalRowWord_listRowPack n rows idx (hRlen.symm ▸ hIdxLt) hRall,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hRlen.symm ▸ hIdxLt), Option.getD_some]
          have hRowLen : (rows.getD idx []).length = n := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hRlen.symm ▸ hIdxLt), Option.getD_some]
            exact hRall _ (List.getElem_mem _)
          refine ⟨by rw [prefixParities_length, hRowLen]; simp [NumTerm.eval, NumTerm.evalLen, hρn], ?_⟩
          dsimp only [bbParityKPTBody, satSigmaB0]
          rw [show (NumTerm.var aVar).eval ρ _ = a by simp [NumTerm.eval, NumTerm.evalLen, hρa]]
          apply Bool.eq_false_iff.mpr; intro hall
          have hAt := List.all_eq_true.mp hall idx (List.mem_range.mpr hIdxLt)
          rw [satSigmaB0_imp] at hAt
          have hSing := satSigmaB0_singleRowParityForm X Z iVar jVar nVar hij (Ne.symm hni) (Ne.symm hnj)
            (updateEnv ρ iVar idx) (updateEnv (updateEnv σ W candW) Z (prefixParities (rows.getD idx [])))
            (by simp only [updateEnv_same, updateEnv_ne _ _ hni, prefixParities_length, hRowLen, hρn])
          have hFlat := satSigmaB0_flatRowParityForm X W iVar jVar nVar hij (Ne.symm hni) (Ne.symm hnj)
            (updateEnv ρ iVar idx) (updateEnv (updateEnv σ W candW) Z (prefixParities (rows.getD idx [])))
          rw [hSing, hFlat] at hAt
          simp only [updateEnv_same, updateEnv_ne _ _ hXZ, updateEnv_ne _ _ hXW,
            updateEnv_ne _ _ hWZ, updateEnv_ne _ _ hni] at hAt
          rw [hρn, hRowEq, isParityTraceBool_prefixParities] at hAt
          simp only [Bool.not_true, Bool.false_or] at hAt
          rw [hAt] at hSat; cases hSat
      | none =>
          intro z hz
          have hzLen : z.length = n := by simpa [NumTerm.eval, NumTerm.evalLen, hρn] using hz
          dsimp only [bbParityKPTBody, satSigmaB0]
          rw [show (NumTerm.var aVar).eval ρ _ = a by simp [NumTerm.eval, NumTerm.evalLen, hρa]]
          apply List.all_eq_true.mpr; intro idx hidx
          have hIdxLt : idx < a := List.mem_range.mp hidx
          have hNotBad := List.find?_eq_none.mp hFind idx (List.mem_range.mpr (hRlen.symm ▸ hIdxLt))
          have hOk : isParityTraceBool (rows.getD idx []) (evalRowWord candW idx n) = true := by
            simpa using hNotBad
          have hRowEq : evalRowWord (σ X) idx n = rows.getD idx [] := by
            simp only [σ, updateEnv_same]
            rw [evalRowWord_listRowPack n rows idx (hRlen.symm ▸ hIdxLt) hRall,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hRlen.symm ▸ hIdxLt), Option.getD_some]
          rw [satSigmaB0_imp,
            satSigmaB0_flatRowParityForm X W iVar jVar nVar hij (Ne.symm hni) (Ne.symm hnj)]
          simp only [updateEnv_same, updateEnv_ne _ _ hXZ, updateEnv_ne _ _ hXW,
            updateEnv_ne _ _ hWZ, updateEnv_ne _ _ hni]
          rw [hρn, hRowEq, hOk, Bool.or_true]
    obtain ⟨yWin, hRun, _, _⟩ := so_kpt_witnessing_s2_singleton π ρ σ τ hLenCtx (fun _ h => by cases h) hHonest
    obtain ⟨rFin, hist, _, hHistLen, hHistMem, hCandEq, hTauNone⟩ :=
      runAdaptiveKPT_go_extract (fun r h => (kptEval π ρ σ h).cands r) τ K 0 (Nat.zero_add K) [] yWin rfl hRun
    -- Every element of `hist` came from `τ w = some (prefixParities (rows.getD idx []))` for some `idx < a`.
    have hIdxEx : ∀ z ∈ hist, ∃ idx < a, z = prefixParities (rows.getD idx []) := by
      intro z hz
      rcases hHistMem z hz with hnil | ⟨w, hw⟩
      · cases hnil
      · dsimp only [τ] at hw
        cases hf : findBadRow rows n w with
        | none => rw [hf] at hw; cases hw
        | some idx =>
            rw [hf] at hw; cases hw
            have hlt : idx < a := by rw [← hRlen]; exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
            exact ⟨idx, hlt, rfl⟩
    have hListEx : ∀ l : List Word, (∀ z ∈ l, ∃ idx < a, z = prefixParities (rows.getD idx [])) →
        ∃ idxs : List Nat, idxs.length = l.length ∧ (∀ idx ∈ idxs, idx < a) ∧
          idxs.map (fun idx => prefixParities (rows.getD idx [])) = l := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], rfl, (fun _ h => by cases h), rfl⟩
      | cons z tl ih =>
          intro hall
          obtain ⟨idx, hlt, rfl⟩ := hall z List.mem_cons_self
          obtain ⟨idxs, hl, hbd, hmap⟩ := ih fun u hu => hall u (.tail _ hu)
          exact ⟨idx :: idxs, by simp [hl], fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj'; exact hlt; exact hbd j hj',
            by simp only [List.map_cons, hmap]⟩
    obtain ⟨idxs, hIdxsLen, hIdxsLt, hIdxsMap⟩ := hListEx hist hIdxEx
    obtain ⟨iStar, hiStarLt, hiStarNot⟩ := pigeonhole_fin_missing K idxs (by omega)
    have hKeyMem : (rFin.val, iStar, idxs) ∈ keys := by
      simp only [keys, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨rFin.val, rFin.isLt, iStar, hiStarLt, idxs, mem_allIdxLists (hIdxsLen.trans hHistLen) hIdxsLt, rfl⟩
    refine ⟨(rFin.val, iStar, idxs), hKeyMem, rFin.isLt, hiStarLt, hIdxsLen.trans hHistLen, hiStarNot, hIdxsLt, ?_⟩
    dsimp only; rw [hIdxsMap, hCandEq]
    dsimp only [τ] at hTauNone
    cases hf : findBadRow rows n yWin with
    | some _ => rw [hf] at hTauNone; cases hTauNone
    | none =>
        have hOk := List.find?_eq_none.mp hf iStar (List.mem_range.mpr (hRlen.symm ▸ hiStarLt))
        exact (isParityTraceBool_eq_true_iff _ _).mp (by simpa using hOk)
  -- `keys` is nonempty (since `K = 0` is impossible: `allRowTuples a n` is nonempty!).
  have hKeysNe : keys ≠ [] := by
    have hRowsNe : allRowTuples a n ≠ [] := by
      intro he; have hl := allRowTuples_length a n; rw [he, List.length_nil] at hl
      have : 0 < (2 ^ n) ^ a := Nat.pow_pos (Nat.pow_pos Nat.zero_lt_two); omega
    obtain ⟨rows0, hrows0⟩ := List.exists_mem_of_ne_nil _ hRowsNe
    obtain ⟨key0, hk0, _⟩ := hWinAll rows0 hrows0
    exact List.ne_nil_of_mem hk0
  -- Define good predicate for a fixed key `key = (r, iStar, idxs)`.
  let goodKey (key : Nat × Nat × List Nat) (rows : List Word) : Bool :=
    if hr : key.1 < K then
      let σ := updateEnv (fun _ => []) X (listRowPack rows)
      let hist := key.2.2.map fun idx => prefixParities (rows.getD idx [])
      decide (key.2.1 < a ∧ key.2.2.length = key.1 ∧ key.2.1 ∉ key.2.2 ∧
        (∀ idx ∈ key.2.2, idx < a) ∧
        evalRowWord ((kptEval π ρ σ hist).cands ⟨key.1, hr⟩) key.2.1 n =
          prefixParities (rows.getD key.2.1 []))
    else false
  have hSumCov : (allRowTuples a n).length ≤
      (keys.map fun key => ((allRowTuples a n).filter (goodKey key)).length).sum := by
    have hPerRow : ∀ rows ∈ allRowTuples a n,
        1 ≤ (keys.map fun key => if goodKey key rows then 1 else 0).sum := by
      intro rows hrows
      obtain ⟨key, hkMem, hr, hiS, hlen, hni, hlt, hEv⟩ := hWinAll rows hrows
      have hgk : goodKey key rows = true := by
        dsimp only [goodKey]; simp only [hr, ↓reduceDIte]; exact decide_eq_true ⟨hiS, hlen, hni, hlt, hEv⟩
      have hmem1 : ∀ (l : List (Nat × Nat × List Nat)) (f : Nat × Nat × List Nat → Nat),
          key ∈ l → f key ≤ (l.map f).sum := by
        intro l f; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
            intro h; rcases List.mem_cons.mp h with rfl | h'
            · simp
            · have := ih h'; simp; omega
      have h1 := hmem1 keys (fun k => if goodKey k rows then 1 else 0) hkMem
      rw [hgk] at h1; exact h1
    have hSwapSum : ∀ (l1 : List (List Word)) (l2 : List (Nat × Nat × List Nat)),
        (l1.map fun r => (l2.map fun k => if goodKey k r then 1 else 0).sum).sum =
        (l2.map fun k => (l1.filter (goodKey k)).length).sum := by
      intro l1; induction l1 with
      | nil =>
          intro l2; induction l2 with
          | nil => rfl
          | cons _ tl ih =>
              simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil,
                List.length_nil, List.sum_cons, Nat.zero_add] at ih ⊢
              exact ih
      | cons r tl ih =>
          intro l2
          simp only [List.map_cons, List.sum_cons, ih l2]
          clear ih
          induction l2 with
          | nil => simp
          | cons k ks ihk =>
              simp only [List.map_cons, List.sum_cons]
              rw [List.filter_cons]
              cases goodKey k r <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
                omega
    rw [← hSwapSum (allRowTuples a n) keys]
    have hLenLe : ∀ (l : List (List Word)) (f : List Word → Nat),
        (∀ r ∈ l, 1 ≤ f r) → l.length ≤ (l.map f).sum := by
      intro l f; induction l with
      | nil => intro _; simp
      | cons r tl ih =>
          intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := h r List.mem_cons_self; have h2 := ih fun u hu => h u (.tail _ hu); omega
    exact hLenLe (allRowTuples a n) _ hPerRow
  obtain ⟨key, _, hKeyAvg⟩ := exists_ge_avg_of_sum keys
    (fun k => ((allRowTuples a n).filter (goodKey k)).length) (allRowTuples a n).length hKeysNe hSumCov
  have hKeyPos : 0 < ((allRowTuples a n).filter (goodKey key)).length := by
    have hPos : 0 < (allRowTuples a n).length := by
      rw [allRowTuples_length]; exact Nat.pow_pos (Nat.pow_pos Nat.zero_lt_two)
    by_contra h0; have : ((allRowTuples a n).filter (goodKey key)).length = 0 := by omega
    rw [this, Nat.mul_zero] at hKeyAvg; omega
  obtain ⟨sample, hSampleMem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hKeyPos)
  have hSampleGood := (List.mem_filter.mp hSampleMem).2
  have hKeyR : key.1 < K := by
    dsimp only [goodKey] at hSampleGood
    by_cases hr : key.1 < K
    · exact hr
    · simp [hr] at hSampleGood
  have hKeyProps : key.2.1 < a ∧ key.2.2.length = key.1 ∧ key.2.1 ∉ key.2.2 ∧
      (∀ idx ∈ key.2.2, idx < a) := by
    dsimp only [goodKey] at hSampleGood; simp only [hKeyR, ↓reduceDIte] at hSampleGood
    have h := of_decide_eq_true hSampleGood
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  rcases hKeyProps with ⟨hiStarLt, hIdxsLen, hiStarNot, hIdxsLt⟩
  -- Average over the remaining `a - 1` rows via `allRowTuples_split_coord`!
  have hSplitEq := allRowTuples_split_coord a n key.2.1 hiStarLt (goodKey key)
  have hRowsNe : allRowTuples a n ≠ [] := by
    intro he; have hl := allRowTuples_length a n; rw [he, List.length_nil] at hl
    have : 0 < (2 ^ n) ^ a := Nat.pow_pos (Nat.pow_pos Nat.zero_lt_two); omega
  have hSumBase : (allRowTuples a n).length * 2 ^ n ≤
      keys.length * ((allRowTuples a n).map fun base =>
        ((wordsOfLen n).filter fun x => goodKey key (base.set key.2.1 x)).length).sum := by
    rw [← hSplitEq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (2 ^ n) hKeyAvg
  -- Use `exists_ge_avg_of_sum` with `N := (allRowTuples a n).length * 2 ^ n` scaled by `keys.length`.
  have hScaled : (allRowTuples a n).length * 2 ^ n ≤
      ((allRowTuples a n).map fun base =>
        keys.length * ((wordsOfLen n).filter fun x => goodKey key (base.set key.2.1 x)).length).sum := by
    have hMulSum : ∀ (l : List (List Word)) (c : Nat) (f : List Word → Nat),
        (l.map fun u => c * f u).sum = c * (l.map f).sum := by
      intro l c f; induction l with
      | nil => simp
      | cons u tl ih => simp [ih, Nat.mul_add]
    rw [hMulSum]; exact hSumBase
  obtain ⟨base, hBaseMem, hBaseHit⟩ := exists_ge_avg_of_sum (allRowTuples a n)
    (fun base => keys.length * ((wordsOfLen n).filter fun x => goodKey key (base.set key.2.1 x)).length)
    ((allRowTuples a n).length * 2 ^ n) hRowsNe hScaled
  have hBaseFrac : 2 ^ n ≤
      M * ((wordsOfLen n).filter fun x => goodKey key (base.set key.2.1 x)).length := by
    have hPos : 0 < (allRowTuples a n).length := List.length_pos_of_ne_nil hRowsNe
    have h1 : 2 ^ n ≤ keys.length * ((wordsOfLen n).filter fun x => goodKey key (base.set key.2.1 x)).length :=
      Nat.le_of_mul_le_mul_left hBaseHit hPos
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_max_right 1 keys.length))
  -- Build constant `AC⁰` environment fixing all rows `j ≠ iStar` to `base[j]` and row `iStar` to input `x`!
  obtain ⟨hBlen, hBall⟩ := mem_allRowTuples_spec hBaseMem
  let B := a * n + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  let rowFormulas : Nat → List (AC02Formula n) := fun j =>
    if j = key.2.1 then
      (List.range n).map fun bit => if h : bit < n then .var ⟨bit, h⟩ else .const false
    else (base.getD j []).map AC02Formula.const
  let senv : Nat → List (AC02Formula n) := updateEnv (fun _ => []) X
    ((List.range a).flatMap rowFormulas)
  let σFn : Word → Nat → Word := fun x =>
    updateEnv (fun _ => []) X (listRowPack (base.set key.2.1 x))
  let constHist : List Word := key.2.2.map fun idx => prefixParities (base.getD idx [])
  let zEnv : Fin K → List (AC02Formula n) := fun r =>
    (constHist.getD r.val []).map AC02Formula.const
  have hRowFormLen : ∀ j < a, (rowFormulas j).length = n := fun j hj => by
    dsimp only [rowFormulas]; split_ifs
    · simp
    · rw [List.length_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hBlen.symm ▸ hj), Option.getD_some]
      exact hBall _ (List.getElem_mem _)
  have hSenvXLen : (senv X).length = a * n := by
    simp only [senv, updateEnv_same, List.length_flatMap]
    have hMap : (List.range a).map (fun j => (rowFormulas j).length) = List.replicate a n := by
      apply List.ext_getElem (by simp)
      intro j hj1 _; simp only [List.length_map, List.length_range] at hj1
      simp [hRowFormLen j hj1]
    rw [hMap, sum_replicate_nat]
  have hEnvOk : AC0EnvOk n 0 1 senv σFn := by
    refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
    · by_cases hUX : U = X
      · subst hUX; simp only [senv, updateEnv_same, List.mem_flatMap, List.mem_range] at hf
        rcases hf with ⟨j, _, hfj⟩
        dsimp only [rowFormulas] at hfj; split_ifs at hfj
        · rcases List.mem_map.mp hfj with ⟨bit, _, rfl⟩
          split_ifs <;> exact ⟨rfl, Nat.le_refl 0, Nat.le_refl 1⟩
        · rcases List.mem_map.mp hfj with ⟨b, _, rfl⟩
          exact ⟨rfl, Nat.le_refl 0, Nat.le_refl 1⟩
      · simp [senv, updateEnv_ne _ _ hUX] at hf
    · by_cases hUX : U = X
      · subst hUX; simp only [senv, σFn, updateEnv_same]
        have hSetList : base.set key.2.1 x = (List.range a).map fun j =>
            if j = key.2.1 then x else base.getD j [] := by
          have hst := setRow_list_spec base hBlen hBall key.2.1 hiStarLt x hx
          apply List.ext_getElem (by simp [hst.1])
          intro j hj1 hj2; simp only [List.length_map, List.length_range] at hj2
          simp only [List.getElem_map, List.getElem_range]
          let bset := base.set key.2.1 x
          have hgetSet : bset[j]'hj1 = bset.getD j [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
          change bset[j]'hj1 = _
          rw [hgetSet]
          by_cases hje : j = key.2.1
          · subst hje; simp only [↓reduceIte]; exact hst.2.2.1
          · simp only [hje, ↓reduceIte]; exact hst.2.2.2 j hj2 hje
        rw [hSetList, listRowPack, List.map_flatMap]
        have hFlatMap : ∀ (l : List Nat) (f : Nat → List Bool),
            (l.map f).flatten = l.flatMap f := fun l f => by
          induction l with | nil => rfl | cons _ tl ih => simp [ih]
        rw [hFlatMap]; congr 1; funext j
        dsimp only [rowFormulas]; split_ifs
        · apply List.ext_getElem (by simp [hx])
          intro bit hb1 hb2; simp only [List.length_map, List.length_range] at hb1
          simp only [List.getElem_map, List.getElem_range, hb1, ↓reduceDIte, AC02Formula.eval,
            wordAssignment_eval_eq hx ⟨bit, hb1⟩, OracleCircuit.lookup,
            List.getElem?_eq_getElem hb2, Option.getD_some]
        · rw [List.map_map]; simp [Function.comp_def, AC02Formula.eval]
      · simp [senv, σFn, updateEnv_ne _ _ hUX]
  have hOut := (hSpec n B 0 1 hB2 (Nat.le_refl 1) ρ senv σFn zEnv (fun _ => constHist)
    (fun y => by
      dsimp only [ρ, updateEnv, B]
      split_ifs <;> nlinarith)
    (fun U => by
      by_cases hUX : U = X
      · subst hUX; rw [hSenvXLen]; dsimp only [B]; omega
      · simp [senv, updateEnv_ne _ _ hUX])
    (fun r => by
      dsimp only [zEnv]; rw [List.length_map, List.getD_eq_getElem?_getD]
      cases hq : constHist[r.val]? with
      | none => simp
      | some w =>
          have hm := List.mem_of_getElem? hq
          rcases List.mem_map.mp hm with ⟨idx, hidx, rfl⟩
          rw [Option.getD_some, prefixParities_length, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (hBlen.symm ▸ hIdxsLt idx hidx), Option.getD_some,
            hBall _ (List.getElem_mem _)]
          dsimp only [B]; nlinarith)
    hEnvOk
    (fun r f hf => by
      rcases List.mem_map.mp hf with ⟨b, _, rfl⟩; exact ⟨rfl, Nat.le_refl 0, Nat.le_refl 1⟩)
    (fun x _ r => by
      dsimp only [zEnv]; rw [List.map_map]; simp [Function.comp_def, AC02Formula.eval])).1
  let Δs : List SOKPTForm := [.s2 W (.mul (.var aVar) (.var nVar)) Z (.var nVar)
    (bbParityKPTBody X W Z aVar nVar iVar jVar)]
  have hSlot : Δs[π.kptSlot ⟨key.1, hKeyR⟩]? =
      some (.s2 W (.mul (.var aVar) (.var nVar)) Z (.var nVar)
        (bbParityKPTBody X W Z aVar nVar iVar jVar)) := by
    rw [kpt_singleton_slot0_local π ⟨key.1, hKeyR⟩]; rfl
  obtain ⟨hCandLen, _, hCandBnd, hCandEv⟩ :=
    hOut ⟨key.1, hKeyR⟩ W (.mul (.var aVar) (.var nVar)) Z (.var nVar) _ hSlot
  have hCandLenAN : ((compileKPT_AC0 π ρ senv zEnv).cands ⟨key.1, hKeyR⟩).length = a * n := by
    simpa [NumTerm.evalLen, hρa, hρn] using hCandLen
  let candAll := (compileKPT_AC0 π ρ senv zEnv).cands ⟨key.1, hKeyR⟩
  let ys : List (AC02Formula n) :=
    (List.range n).map fun bit => candAll.getD (key.2.1 * n + bit) (.const false)
  have hYsLen : ys.length = n := by simp [ys]
  have hBLe : B ^ kP ≤ (a + 1) ^ kP * (n + 2) ^ kP := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by dsimp only [B]; nlinarith) kP
  have hYsBnd : ∀ f ∈ ys, f.hasNoXor = true ∧ f.depth ≤ dP ∧ f.size ≤ (a + 1) ^ kP * (n + 2) ^ kP := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨bit, _, rfl⟩
    rw [List.getD_eq_getElem?_getD]
    cases hq : candAll[key.2.1 * n + bit]? with
    | none => exact ⟨rfl, Nat.zero_le dP, Nat.mul_pos (Nat.one_le_pow kP _ (by omega)) (Nat.one_le_pow kP _ (by omega))⟩
    | some g =>
        obtain ⟨h1, h2, h3⟩ := hCandBnd g (List.mem_of_getElem? hq)
        simp only [Nat.zero_add] at h2
        exact ⟨h1, h2, by rw [Nat.mul_one] at h3; exact Nat.le_trans h3 hBLe⟩
  refine hNoTrace ys hYsLen hYsBnd ?_
  refine Nat.le_trans hBaseFrac (Nat.mul_le_mul_left M ?_)
  -- Every `x` where `goodKey key (base.set key.2.1 x) = true` makes `ys` output `prefixParities x`!
  have hSubFilt : ∀ l : List Word, (∀ x ∈ l, x.length = n) →
      (l.filter fun x => goodKey key (base.set key.2.1 x)).length ≤
        (l.filter fun x => decide (ys.map (·.eval (wordAssignment x)) = prefixParities x)).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x tl ih =>
        intro hall
        have hx := hall x List.mem_cons_self
        have iht := ih fun u hu => hall u (.tail _ hu)
        simp only [List.filter_cons]
        cases hgx : goodKey key (base.set key.2.1 x) with
        | false => cases decide (ys.map (·.eval (wordAssignment x)) = prefixParities x) <;> simp <;> omega
        | true =>
            have hMatch : ys.map (·.eval (wordAssignment x)) = prefixParities x := by
              dsimp only [goodKey] at hgx; simp only [hKeyR, ↓reduceDIte] at hgx
              have hEv := (of_decide_eq_true hgx).2.2.2.2
              have hHistEq : (key.2.2.map fun idx =>
                  prefixParities ((base.set key.2.1 x).getD idx [])) = constHist := by
                dsimp only [constHist]; apply List.map_congr_left; intro idx hidx
                have hne : idx ≠ key.2.1 := fun heq => hiStarNot (heq ▸ hidx)
                have hst := setRow_list_spec base hBlen hBall key.2.1 hiStarLt x hx
                rw [hst.2.2.2 idx (hIdxsLt idx hidx) hne]
              have hTargetEq : (base.set key.2.1 x).getD key.2.1 [] = x :=
                (setRow_list_spec base hBlen hBall key.2.1 hiStarLt x hx).2.2.1
              rw [hHistEq, hTargetEq] at hEv
              have hSliceEq : ys.map (·.eval (wordAssignment x)) =
                  evalRowWord ((kptEval π ρ (σFn x) constHist).cands ⟨key.1, hKeyR⟩) key.2.1 n := by
                rw [← hCandEv x hx]
                apply List.ext_getElem (by simp [ys, evalRowWord_length])
                intro bit hb1 _; simp only [List.length_map, hYsLen] at hb1
                have hpos : key.2.1 * n + bit < candAll.length := by
                  rw [hCandLenAN]
                  have : (key.2.1 + 1) * n ≤ a * n := Nat.mul_le_mul_right n hiStarLt
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                simp only [ys, evalRowWord, List.map_map, List.getElem_map, List.getElem_range,
                  Function.comp_def, OracleCircuit.lookup, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some,
                  candAll]
              rw [hSliceEq]; exact hEv
            rw [decide_eq_true hMatch]; simp; omega
  exact hSubFilt (wordsOfLen n) (fun x hx => (mem_wordsOfLen_iff n x).mp hx)

/-- **Unconditional Second-Order Replacement Separation (`v0_strictly_below_v0BB0_to_v1`):**
Assembles the full second-order replacement lattice `V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1) ⊆ V¹`:
1. Every `V0CalcProof` lifts into `V0BB0Proof` (`V⁰ ⊆ V⁰ + BB(Σ^B_0)`), `V0BB0Proof` lifts into
   `V0BB1Proof` (`V⁰ + BB(Σ^B_0) ⊆ V⁰ + BB(Σ^B_1)`), and `V0BB1Proof` compiles syntactically into
   `V1Proof` (`V⁰ + BB(Σ^B_1) ⊆ V¹`);
2. `V⁰ + BB(Σ^B_0)` syntactically proves every `BB(Σ^B_0)` instance directly via `V0BBProof.bbRule`
   (and `V¹` proves it via `v1_proves_bbSigmaB0`);
3. `V⁰` unconditionally cannot prove the multi-row running-parity `BB(Σ^B_0)` KPT sequent
   (`v0_unprovable_bbSigmaB0_parity`). -/
theorem v0_strictly_below_v0BB0_to_v1 :
    (∀ {L Γ Δ}, Nonempty (V0CalcProof L Γ Δ) → Nonempty (V0BB0Proof L Γ Δ)) ∧
    (∀ {L Γ Δ}, Nonempty (V0BB0Proof L Γ Δ) → Nonempty (V0BB1Proof L Γ Δ)) ∧
    (∀ {L Γ Δ}, Nonempty (V0BB1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
    (∀ {L Γ Δ W iVar Y jVar aTerm bTerm φ},
      SOBB0SideCond L Γ Δ W iVar Y jVar aTerm bTerm φ →
      Nonempty (V0BB0Proof L (.lt (.var iVar) aTerm :: Γ) (.bExStr Y bTerm φ :: Δ)) →
      Nonempty (V0BB0Proof L Γ (bbSOForm W iVar Y jVar aTerm bTerm φ :: Δ))) ∧
    IsEmpty (SecondOrderKPTProof .v0
      [(0, .mul (.var 0) (.var 1))] []
      [.s2 1 (.mul (.var 0) (.var 1)) 2 (.var 1) (bbParityKPTBody 0 1 2 0 1 2 3)]) :=
  ⟨fun ⟨p⟩ => ⟨v0Calc_to_v0BB0 p⟩,
   fun ⟨p⟩ => ⟨v0BB0_to_v0BB1 p⟩,
   fun ⟨p⟩ => ⟨v0BBProof_to_v1 p⟩,
   fun sc ⟨p⟩ => ⟨.bbRule sc p⟩,
   v0_unprovable_bbSigmaB0_parity 0 1 2 0 1 2 3
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide)⟩

end PNP.CookThapenKPTWitnessing
