/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Curien86CatCombinatorCore
import PNP.Curien86LambdaCompilationCore
import PNP.Curien86CCLEquivAndCAMTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Categorical Combinators and the Categorical Abstract Machine (Curien 1986 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Pierre-Louis Curien's
1986 landmark (*"Categorical combinators"*, *Information and Control* **69**(1–3):188–254, 1986,
`doi:10.1016/s0019-9958(86)80047-x`) together with the Cousineau–Curien–Mauny (1987) Categorical
Abstract Machine (`CAM`) and five genuine structural cross-module bridges across the repository's
computability, finite-automata, alternation, self-reducible `PSPACE`, and complexity-barrier
infrastructure:

1. **Categorical Combinatory Logic Core (`PNP.Curien86CatCombinatorCore`):**
   - Intrinsically typed `CCL A B` and raw `RawCCL` with explicit typing judgments (`CCLHasType`,
     `CCL.erase_typed`), weak (`CCLBetaEq`, `CCL_β`) and strong (`CCLEq`, `CCL_βη`) equational
     theories, derived `η`-laws (`cclEq_eta`, `cclEq_pair_eta`, `cclEq_lam_unique`), arbitrary
     `CCCModel` soundness (`cclEq_sound_ccc`), computable `Set`-valued semantics (`evalCCL`,
     `cclEq_sound`), and de Bruijn environment projections (`proj`, `fstPow`, `evalCCL_proj`).
2. **Simply Typed λ-Calculus Compilation & Substitution (`PNP.Curien86LambdaCompilationCore`):**
   - De Bruijn `STLC` with products, unit, and natural-number literals, explicit parallel
     substitution, `STLC_βη` equational theory (`LamEq`), constructive compilation `compile` and
     decompilation `decompile`/`decompileInCtx`, type preservation (`compile_typed`,
     `decompile_typed`), semantic preservation (`evalCCL_compile_eq`, `evalSTLC_decompile`), and
     **Exact Substitution-as-Composition** in weak `CCL_β` (`compile_subst`).
3. **Bidirectional Equivalence, `CAM` Adequacy & Sharpness (`PNP.Curien86CCLEquivAndCAMTheorem`):**
   - **Flagship Theorem 1 (`stlc_ccl_equational_equiv`):** Full bidirectional equational
     equivalence `LamEq t u ↔ CCLEq (compile t) (compile u)` and `CCLEq c d ↔ LamEq (decompile c)
     (decompile d)` with both round-trip laws.
   - **Flagship Theorem 2 (`cam_eval_iff_cbv`):** Four-component deterministic `CAM` with
     `Quote`, `Car`, `Cdr`, `Push`, `Swap`, `Cons`, `Cur`, `App`, `Ret`, compilation `toCAM`,
     computable fuel evaluator `camRun`, and exact bidirectional operational soundness and
     completeness against big-step call-by-value `STLC`.
   - **Flagship Theorem 3 (`cclBeta_strictly_weaker_than_cclEta`, `cam_kernel_checked_traces`):**
     Strict separation `CCL_β ⊊ CCL_βη` via a concrete non-extensional tagged-set model refuting
     `SPair`, `SA`, and `UnitEta` simultaneously, plus kernel-checked `rfl` `CAM` execution traces
     on K-combinator closures, pairing projections, Church numerals `c_2`/`c_3`, and nested closures.
4. **Five Genuine Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with computable fuel-bounded `CAM` execution
     (`camRun_iff_camSteps`), determinism (`camSteps_det`), `cam_eval_iff_cbv`, and
     `stlc_ccl_equational_equiv`.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Constructs (a) an explicit finite-state program-counter
     `DFA` (`camControlDFA`) whose acceptance characterizes exact step counts of straight-line
     `CAM` instruction streams (`straightLine_camStepN_length`), and (b) compiled `STLC` Church-
     boolean selectors executed by the `CAM` to `.vNat 1` iff a word is accepted by
     `PNP.FiniteAutomata.compile words` or `PNP.FiniteAutomata.diagonalDFA run p`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Directly embeds the deterministic `CAM`
     stepper as a configuration-graph machine `camATM : ATM CAMState`, proving exact reachability
     coincidence (`camATM_reach_iff_camStepN`) and exact CBV adequacy (`camATM_nat_iff_cbv`),
     paired with CKS space and alternation closure (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Structurally compiles every prenex `QBF` `(qs, f)`
     into a closed `STLC` Church-boolean term `compileQBFSTLC qs f` (`compileQBFNatSTLC qs f`),
     proving exact denotational (`evalCCL_compileQBFNat`), operational CBV (`cbvEval_compileQBFNat`),
     and `CAM` execution adequacy (`camSteps_compileQBFNat`) matching `evalQBF qs f`, paired with
     `compile_subst`, `passesQBFLocalTests_iff_correct`, and `qbfWord_primrec`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Curien 1986 with the repository's
     unconditional constructive separations (`catCombinators_curien86_grand_atlas`) and
     consistency-conditional four-barrier synthesis (`catCombinators_curien86_with_barriers`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Categorical Combinatory Logic is due to Pierre-Louis
  Curien (*Information and Control* 1986, `doi:10.1016/s0019-9958(86)80047-x`), and the
  Categorical Abstract Machine to Guy Cousineau, Pierre-Louis Curien, and Michel Mauny (1985/1987).
  Prior formalizations of `CCL`, de Bruijn explicit substitutions (`λσ`), and abstract machines
  exist across Coq, Agda, Isabelle/HOL, and Lean (e.g., Hardin–Maranget–Pagano and standard
  categorical-semantics libraries).
- **Scope Notes:**
  - `STLC` and `CCL` here treat the simply typed fragment with products, terminal unit, and
    natural-number literals (recursive `letrec` / `Y` combinators and polymorphic System F are
    outside this development).
  - In Bridge 2, `dfaSelectorSTLC` uses classical membership `w ∈ M.accepts` to handle arbitrary
    Mathlib `DFA`s (for `PNP.FiniteAutomata.compile` and `diagonalDFA`, membership is decidable).
  - Unrelativized complexity separations such as `P vs NP` and `P vs PSPACE` remain open.

## References

- P.-L. Curien, *Categorical combinators*, Information and Control 69(1–3):188–254, 1986,
  `doi:10.1016/s0019-9958(86)80047-x`.
- G. Cousineau, P.-L. Curien, and M. Mauny, *The Categorical Abstract Machine*, Science of
  Computer Programming 8(2):173–202, 1987.
- T. Hardin, L. Maranget, and B. Pagano, *Functional runtime systems within the lambda-sigma
  calculus*, J. Funct. Program. 8(2):131–176, 1998.
-/

namespace PNP.CatCombinatorsCurien86Atlas

open PNP.Curien86CatCombinatorCore
open PNP.Curien86LambdaCompilationCore
open PNP.Curien86CCLEquivAndCAMTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: Computable `CAM` Execution & `CCL` Compilation vs. `PNP.ComputablePeanoProof` -/

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with computable fuel-bounded `CAM` execution (`camRun_iff_camSteps`), `CAM` determinism
(`camSteps_det`), exact `CAM` ↔ CBV adequacy (`cam_eval_iff_cbv`), and the full `STLC_βη ≃ CCL_βη`
equational equivalence (`stlc_ccl_equational_equiv`). -/
theorem curien86_bridge_peano_proof_vs_cam :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (s : CAMState) (w : CAMVal),
      (∃ fuel, camRun fuel s = some w) ↔ CAMSteps s ⟨[], [], w, []⟩) ∧
    (∀ {Γ : Ctx} {A : Ty} (ρ : CBVEnv Γ) (t : STLC Γ A) (w : CAMVal),
      CAMSteps (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], w, []⟩ ↔
        ∃ v : CBVVal A, CBVEval ρ t v ∧ w = valToCAM v) ∧
    (∀ {Γ : Ctx} {A : Ty} (t u : STLC Γ A),
      LamEq t u ↔ CCLEq (compile t) (compile u)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   camRun_iff_camSteps,
   fun ρ t w => cam_eval_iff_cbv ρ t w,
   fun t u => stlc_ccl_equational_equiv.1 t u⟩

/-! ## Bridge 2: Finite-State Control of `CAM` Streams & `PNP.FiniteAutomata` DFA Execution -/

/-- Predicate characterizing straight-line (non-branching, closure-free) `CAM` instruction streams
containing only `Quote`, `Car`, `Cdr`, `Push`, `Swap`, and `Cons`. -/
def isStraightLine : List CAMInstr → Prop
  | [] => True
  | .quote _ :: rest => isStraightLine rest
  | .car :: rest => isStraightLine rest
  | .cdr :: rest => isStraightLine rest
  | .push :: rest => isStraightLine rest
  | .swap :: rest => isStraightLine rest
  | .cons :: rest => isStraightLine rest
  | .cur _ :: _ => False
  | .app :: _ => False

/-- Finite-state program-counter `DFA` tracking exact consumption of a length-`n` straight-line
`CAM` instruction stream (`some i` for `i ≤ n` active PC; `none` for overflow). -/
def camControlDFA (n : Nat) : DFA Unit (Option (Fin (n + 1))) where
  step
    | some i, () => if h : i.val < n then some ⟨i.val + 1, Nat.succ_lt_succ h⟩ else none
    | none, () => none
  start := some ⟨0, Nat.zero_lt_succ n⟩
  accept := {some ⟨n, Nat.lt_succ_self n⟩}

/-- Evaluating `camControlDFA n` from PC `k` on a word of length `m` advances PC by `m` when
`k + m ≤ n`. -/
private theorem camControlDFA_evalFrom (n : Nat) :
    ∀ (w : List Unit) (k : Nat) (hk : k + w.length ≤ n),
      (camControlDFA n).evalFrom (some ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k _) hk)⟩) w =
        some ⟨k + w.length, Nat.lt_succ_of_le hk⟩
  | [], k, _ => rfl
  | () :: ws, k, hk => by
      have hlt : k < n := by
        simp only [List.length_cons] at hk
        omega
      have hstep : (camControlDFA n).step
          (some ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k _) hk)⟩) () =
          some ⟨k + 1, Nat.succ_lt_succ hlt⟩ := by
        simp [camControlDFA, hlt]
      have hk' : (k + 1) + ws.length ≤ n := by
        simp only [List.length_cons] at hk
        omega
      have ih := camControlDFA_evalFrom n ws (k + 1) hk'
      change (camControlDFA n).evalFrom ((camControlDFA n).step _ ()) ws = _
      rw [hstep, ih]
      have heq : k + 1 + ws.length = k + (ws.length + 1) := by omega
      simp only [List.length_cons, heq]

/-- `camControlDFA n` accepts the exact `n`-step trace `List.replicate n ()`. -/
theorem camControlDFA_accepts_replicate (n : Nat) :
    List.replicate n () ∈ (camControlDFA n).accepts := by
  show (camControlDFA n).evalFrom (camControlDFA n).start (List.replicate n ()) ∈
    (camControlDFA n).accept
  have hk : 0 + (List.replicate n ()).length ≤ n := by simp
  have h := camControlDFA_evalFrom n (List.replicate n ()) 0 hk
  simpa [camControlDFA] using h

/-- Every halting `CAMStepN k` execution of a straight-line instruction stream `code` (with empty
`codeStack`) takes `k = code.length` steps, matching `camControlDFA code.length`. -/
theorem straightLine_camStepN_length :
    ∀ (code : List CAMInstr) (_ : isStraightLine code) (k : Nat)
      (env w : CAMVal) (d d' : List CAMVal),
      CAMStepN k ⟨code, [], env, d⟩ ⟨[], [], w, d'⟩ → k = code.length
  | [], _, k, env, w, d, d', hn => by
      cases hn with
      | zero _ => rfl
      | succ hs _ => exact False.elim (camStep_not_halted hs)
  | instr :: rest, hsl, k, env, w, d, d', hn => by
      cases instr with
      | quote c =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | quoteUnit =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w d d' hn')
              | quoteNat =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w d d' hn')
      | car =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | car =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w d d' hn')
      | cdr =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | cdr =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w d d' hn')
      | push =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | push =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w (env :: d) d' hn')
      | swap =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | swap =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w _ d' hn')
      | cons =>
          cases hn with
          | succ hs hn' =>
              cases hs with
              | cons =>
                  exact congrArg Nat.succ (straightLine_camStepN_length rest hsl _ _ w _ d' hn')
      | cur _ => exact False.elim hsl
      | app => exact False.elim hsl

/-- Church-encoded Boolean type over `Ty.nat`: `nat → nat → nat`. -/
abbrev churchBoolTy : Ty := .arr .nat (.arr .nat .nat)

/-- Closed `STLC` Church Boolean `true` (`λx. λy. x`). -/
def churchTrueSTLC : STLC [] churchBoolTy :=
  .lam (.lam (.var (.succ .zero)))

/-- Closed `STLC` Church Boolean `false` (`λx. λy. y`). -/
def churchFalseSTLC : STLC [] churchBoolTy :=
  .lam (.lam (.var .zero))

/-- Closed `STLC` DFA-acceptance selector compiling `w ∈ M.accepts` into a Church-boolean
application returning `1` on acceptance and `0` on rejection. -/
noncomputable def dfaSelectorSTLC {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) : STLC [] .nat := by
  classical
  exact .app (.app (if w ∈ M.accepts then churchTrueSTLC else churchFalseSTLC) (.natLit 1))
    (.natLit 0)

/-- The `CAM` executes `dfaSelectorSTLC M w` to `.vNat 1` if and only if `w ∈ M.accepts`. -/
theorem dfaSelectorSTLC_cam_accepts_iff {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) :
    CAMSteps (camInit (toCAM (compile (dfaSelectorSTLC M w))) .vUnit) ⟨[], [], .vNat 1, []⟩ ↔
      w ∈ M.accepts := by
  classical
  unfold dfaSelectorSTLC
  by_cases hw : w ∈ M.accepts
  · simp only [hw, ↓reduceIte, iff_true]
    have hrun : camRun 30 (camInit (toCAM (compile
        (.app (.app churchTrueSTLC (.natLit 1)) (.natLit 0)))) .vUnit) = some (.vNat 1) := rfl
    exact camRun_sound 30 _ _ hrun
  · simp only [hw, ↓reduceIte, iff_false]
    intro h1
    have hrun : camRun 30 (camInit (toCAM (compile
        (.app (.app churchFalseSTLC (.natLit 1)) (.natLit 0)))) .vUnit) = some (.vNat 0) := rfl
    have h0 := camRun_sound 30 _ _ hrun
    have hdet := (camSteps_det h1 h0).1
    injection hdet with hEq
    exact Nat.noConfusion hEq

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Unites (a) straight-line `CAM` control step-length acceptance by `camControlDFA`, and (b) exact
`CAM` execution of `dfaSelectorSTLC` on `PNP.FiniteAutomata.compile` and
`PNP.FiniteAutomata.diagonalDFA` together with regularity of finite diagonal languages. -/
theorem curien86_bridge_finite_automata :
    (∀ (code : List CAMInstr), isStraightLine code →
      ∀ (k : Nat) (env w : CAMVal) (d d' : List CAMVal),
        CAMStepN k ⟨code, [], env, d⟩ ⟨[], [], w, d'⟩ →
          List.replicate k () ∈ (camControlDFA code.length).accepts) ∧
    (∀ {Γ : Type} [DecidableEq Γ] (words : List (List Γ)) (w : List Γ),
      CAMSteps (camInit (toCAM (compile (dfaSelectorSTLC (PNP.FiniteAutomata.compile words) w))) .vUnit)
        ⟨[], [], .vNat 1, []⟩ ↔ w ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat) (w : List Bool),
      (CAMSteps (camInit (toCAM (compile (dfaSelectorSTLC (PNP.FiniteAutomata.diagonalDFA run p) w))) .vUnit)
        ⟨[], [], .vNat 1, []⟩ ↔ PNP.FiniteDiagonal.language run p w = true) ∧
      Language.IsRegular ({ u | PNP.FiniteDiagonal.language run p u = true } : Language Bool)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro code hsl k env w d d' hn
    rw [straightLine_camStepN_length code hsl k env w d d' hn]
    exact camControlDFA_accepts_replicate code.length
  · intro Γ _ words w
    exact (dfaSelectorSTLC_cam_accepts_iff _ w).trans (PNP.FiniteAutomata.compile_accepts words w)
  · intro run p w
    exact ⟨(dfaSelectorSTLC_cam_accepts_iff _ w).trans (PNP.FiniteAutomata.diagonalDFA_accepts run p w),
           PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Bridge 3: Deterministic `CAM` as a `CKSAPTimeEqPSPACETheorem` Configuration-Graph `ATM` -/

/-- Direct embedding of the Categorical Abstract Machine as a deterministic configuration-graph
`ATM CAMState` in `PNP.CKSAlternatingTMCore`, with accepting configurations `⟨[], [], _, []⟩`. -/
def camATM : PNP.CKSAlternatingTMCore.ATM CAMState where
  mode s :=
    match s with
    | ⟨[], [], _, []⟩ => .acc
    | _ =>
        match camStepOpt s with
        | some _ => .exist
        | none => .rej
  next s :=
    match s with
    | ⟨[], [], _, []⟩ => []
    | _ =>
        match camStepOpt s with
        | some s' => [s']
        | none => []

/-- **Exact Reachability Coincidence (`camATM` ↔ `CAMStepN`):**
Configuration-graph reachability in `camATM` coincides identically with `n`-step `CAM` execution. -/
theorem camATM_reach_iff_camStepN (n : Nat) (s1 s2 : CAMState) :
    camATM.Reach n s1 s2 ↔ CAMStepN n s1 s2 := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact .zero _
    | @step a b c k _ hmem _ ih =>
        have hstep : CAMStep a b := by
          rcases a with ⟨code, ks, v, d⟩
          cases code with
          | nil =>
              cases ks with
              | nil =>
                  cases d with
                  | nil => simp [camATM] at hmem
                  | cons _ _ =>
                      simp [camATM, camStepOpt] at hmem
              | cons k0 ks0 =>
                  simp only [camATM, camStepOpt, List.mem_singleton] at hmem
                  subst hmem
                  exact .ret k0 ks0 v d
          | cons instr rest =>
              simp only [camATM] at hmem
              cases hs : camStepOpt ⟨instr :: rest, ks, v, d⟩ with
              | none => simp [hs] at hmem
              | some s' =>
                  simp only [hs, List.mem_singleton] at hmem
                  subst hmem
                  exact (camStepOpt_eq_some_iff _ _).mp hs
        exact .succ hstep ih
  · intro hn
    induction hn with
    | zero _ => exact .refl _
    | @succ k a b c hs _ ih =>
        have hopt : camStepOpt a = some b := (camStepOpt_eq_some_iff a b).mpr hs
        have hact : (camATM.mode a).IsActive := by
          cases hs <;> simp [camATM, hopt, PNP.CKSAlternatingTMCore.Mode.IsActive]
        have hmem : b ∈ camATM.next a := by
          cases hs <;> simp [camATM, hopt]
        exact .step hact hmem ih

/-- **Exact CBV Adequacy via `camATM`:** `camATM` reaches accepting state `⟨[], [], .vNat m, []⟩`
from the compiled `CAM` state of `t` iff CBV `STLC` evaluates `t` to `.vNat m`. -/
theorem camATM_nat_iff_cbv {Γ : Ctx} (ρ : CBVEnv Γ) (t : STLC Γ .nat) (m : Nat) :
    (∃ n, camATM.Reach n (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], .vNat m, []⟩) ↔
      CBVEval ρ t (.vNat m) := by
  rw [← cam_eval_nat_iff_cbv ρ t m]
  exact ⟨fun ⟨n, hr⟩ => ⟨n, (camATM_reach_iff_camStepN n _ _).mp hr⟩,
         fun ⟨n, hn⟩ => ⟨n, (camATM_reach_iff_camStepN n _ _).mpr hn⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Combines the direct `ATM CAMState` embedding of the Categorical Abstract Machine
(`camATM_reach_iff_camStepN`, `camATM_nat_iff_cbv`) with Chandra–Kozen–Stockmeyer space and
alternation closure (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`). -/
theorem curien86_bridge_cks_alternation :
    ((∀ n s1 s2, camATM.Reach n s1 s2 ↔ CAMStepN n s1 s2) ∧
     (∀ {Γ : Ctx} (ρ : CBVEnv Γ) (t : STLC Γ .nat) (m : Nat),
       (∃ n, camATM.Reach n (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], .vNat m, []⟩) ↔
         CBVEval ρ t (.vNat m))) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) :=
  ⟨⟨camATM_reach_iff_camStepN, fun ρ t m => camATM_nat_iff_cbv ρ t m⟩,
   ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩

/-! ## Bridge 4: Compositional `STLC`/`CCL`/`CAM` Compiler for `PNP.SelfReduciblePSPACE` `QBF` -/

/-- Closed `STLC` Church-boolean disjunction combinator `λa. λb. λx. λy. a x (b x y)`. -/
def churchOrComb : STLC [] (.arr churchBoolTy (.arr churchBoolTy churchBoolTy)) :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
      (.app (.app (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))))))

/-- Closed `STLC` Church-boolean conjunction combinator `λa. λb. λx. λy. a (b x y) y`. -/
def churchAndComb : STLC [] (.arr churchBoolTy (.arr churchBoolTy churchBoolTy)) :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var (.succ (.succ (.succ .zero))))
      (.app (.app (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero)))
      (.var .zero)))))

/-- Structurally compiles any prenex `QBF` `(qs, f)` from `PNP.SelfReduciblePSPACE` into a closed
`STLC` Church-boolean term using `churchOrComb` (`∃`) and `churchAndComb` (`∀`). -/
def compileQBFSTLC : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → STLC [] churchBoolTy
  | [], f => if f.eval Fin.elim0 then churchTrueSTLC else churchFalseSTLC
  | true :: qs, f =>
      .app (.app churchOrComb (compileQBFSTLC qs (f.restrict false)))
        (compileQBFSTLC qs (f.restrict true))
  | false :: qs, f =>
      .app (.app churchAndComb (compileQBFSTLC qs (f.restrict false)))
        (compileQBFSTLC qs (f.restrict true))

/-- Observable natural-number wrapper projecting `compileQBFSTLC qs f` to `1` (`true`) or `0` (`false`). -/
def compileQBFNatSTLC (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) : STLC [] .nat :=
  .app (.app (compileQBFSTLC qs f) (.natLit 1)) (.natLit 0)

/-- Denotational Church-boolean correctness of `compileQBFSTLC`. -/
theorem evalSTLC_compileQBFSTLC :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (x y : Nat),
      evalSTLC (compileQBFSTLC qs f) () x y =
        ((if PNP.SelfReduciblePSPACE.evalQBF qs f then x else y) : Nat)
  | [], f, x, y => by
      simp only [compileQBFSTLC, PNP.SelfReduciblePSPACE.evalQBF]
      rcases Bool.eq_false_or_eq_true (f.eval Fin.elim0) with h | h <;>
        simp [h, churchTrueSTLC, churchFalseSTLC, evalSTLC, envLookup] <;> rfl
  | true :: qs, f, x, y => by
      have ih0 := evalSTLC_compileQBFSTLC qs (f.restrict false)
      have ih1 := evalSTLC_compileQBFSTLC qs (f.restrict true)
      simp only [compileQBFSTLC, churchOrComb, evalSTLC, envLookup, PNP.SelfReduciblePSPACE.evalQBF]
      rw [ih1 x y, ih0 x]
      rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)) with h1 | h1 <;>
          simp [h0, h1] <;> rfl
  | false :: qs, f, x, y => by
      have ih0 := evalSTLC_compileQBFSTLC qs (f.restrict false)
      have ih1 := evalSTLC_compileQBFSTLC qs (f.restrict true)
      simp only [compileQBFSTLC, churchAndComb, evalSTLC, envLookup, PNP.SelfReduciblePSPACE.evalQBF]
      rw [ih1 x y, ih0]
      rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)) with h1 | h1 <;>
          simp [h0, h1] <;> rfl

/-- Denotational `CCL` soundness of compiled `QBF` evaluation. -/
theorem evalCCL_compileQBFNat (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    evalCCL (compile (compileQBFNatSTLC qs f)) () =
      ((if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0) : Nat) :=
  (evalCCL_compile (compileQBFNatSTLC qs f) ()).trans (evalSTLC_compileQBFSTLC qs f 1 0)

/-- Operational CBV specification of a Church-encoded Boolean closure representing `b : Bool`. -/
def IsChurchBoolVal (v : CBVVal churchBoolTy) (b : Bool) : Prop :=
  ∃ (Γ : Ctx) (body1 : STLC (.nat :: Γ) (.arr .nat .nat)) (ρ1 : CBVEnv Γ),
    v = .vClos body1 ρ1 ∧
    ∀ x : Nat, ∃ (Δ : Ctx) (body2 : STLC (.nat :: Δ) .nat) (ρ2 : CBVEnv Δ),
      CBVEval (.cons ρ1 (.vNat x)) body1 (.vClos body2 ρ2) ∧
      ∀ y : Nat, CBVEval (.cons ρ2 (.vNat y)) body2 (.vNat (if b then x else y))

/-- Operational CBV evaluation of `compileQBFSTLC qs f` yields a Church-boolean closure matching
`PNP.SelfReduciblePSPACE.evalQBF qs f`. -/
theorem cbvEval_compileQBFSTLC :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      ∃ v : CBVVal churchBoolTy,
        CBVEval .nil (compileQBFSTLC qs f) v ∧
        IsChurchBoolVal v (PNP.SelfReduciblePSPACE.evalQBF qs f)
  | [], f => by
      simp only [compileQBFSTLC, PNP.SelfReduciblePSPACE.evalQBF]
      cases h : f.eval Fin.elim0 with
      | true =>
          refine ⟨.vClos (.lam (.var (.succ .zero))) .nil, .lam .nil _,
            [], .lam (.var (.succ .zero)), .nil, rfl, fun x => ?_⟩
          exact ⟨[.nat], .var (.succ .zero), .cons .nil (.vNat x), .lam _ _, fun y => .var _ _⟩
      | false =>
          refine ⟨.vClos (.lam (.var .zero)) .nil, .lam .nil _,
            [], .lam (.var .zero), .nil, rfl, fun x => ?_⟩
          exact ⟨[.nat], .var .zero, .cons .nil (.vNat x), .lam _ _, fun y => .var _ _⟩
  | true :: qs, f => by
      obtain ⟨va, hva, Γa, body1a, ρ1a, rfl, hSpecA⟩ :=
        cbvEval_compileQBFSTLC qs (f.restrict false)
      obtain ⟨vb, hvb, Γb, body1b, ρ1b, rfl, hSpecB⟩ :=
        cbvEval_compileQBFSTLC qs (f.restrict true)
      set b0 := PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)
      set b1 := PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)
      have hEval1 : CBVEval .nil (.app churchOrComb (compileQBFSTLC qs (f.restrict false)))
          (.vClos _ (.cons .nil (.vClos body1a ρ1a))) :=
        .app (.lam .nil _) hva (.lam _ _)
      have hEval2 : CBVEval .nil (compileQBFSTLC (true :: qs) f)
          (.vClos _ (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b))) :=
        .app hEval1 hvb (.lam _ _)
      refine ⟨_, hEval2, _, _, _, rfl, fun x => ?_⟩
      refine ⟨_, _, _, .lam _ _, fun y => ?_⟩
      obtain ⟨Δa, body2a, ρ2a, ha1, ha2⟩ := hSpecA x
      obtain ⟨Δb, body2b, ρ2b, hb1, hb2⟩ := hSpecB x
      have hBxy : CBVEval
          (.cons (.cons (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b)) (.vNat x)) (.vNat y))
          (.app (.app (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))
          (.vNat (if b1 then x else y)) :=
        .app (.app (.var _ _) (.var _ _) hb1) (.var _ _) (hb2 y)
      have hAx : CBVEval
          (.cons (.cons (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b)) (.vNat x)) (.vNat y))
          (.app (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
          (.vClos body2a ρ2a) :=
        .app (.var _ _) (.var _ _) ha1
      have hRes := CBVEval.app hAx hBxy (ha2 (if b1 then x else y))
      have hBool : (if b0 then x else if b1 then x else y) =
          if PNP.SelfReduciblePSPACE.evalQBF (true :: qs) f then x else y := by
        simp only [PNP.SelfReduciblePSPACE.evalQBF, b0, b1]
        rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)) with h1 | h1 <;>
            simp [h0, h1]
      rw [hBool] at hRes
      exact hRes
  | false :: qs, f => by
      obtain ⟨va, hva, Γa, body1a, ρ1a, rfl, hSpecA⟩ :=
        cbvEval_compileQBFSTLC qs (f.restrict false)
      obtain ⟨vb, hvb, Γb, body1b, ρ1b, rfl, hSpecB⟩ :=
        cbvEval_compileQBFSTLC qs (f.restrict true)
      set b0 := PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)
      set b1 := PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)
      have hEval1 : CBVEval .nil (.app churchAndComb (compileQBFSTLC qs (f.restrict false)))
          (.vClos _ (.cons .nil (.vClos body1a ρ1a))) :=
        .app (.lam .nil _) hva (.lam _ _)
      have hEval2 : CBVEval .nil (compileQBFSTLC (false :: qs) f)
          (.vClos _ (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b))) :=
        .app hEval1 hvb (.lam _ _)
      refine ⟨_, hEval2, _, _, _, rfl, fun x => ?_⟩
      refine ⟨_, _, _, .lam _ _, fun y => ?_⟩
      obtain ⟨Δb, body2b, ρ2b, hb1, hb2⟩ := hSpecB x
      have hBxy : CBVEval
          (.cons (.cons (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b)) (.vNat x)) (.vNat y))
          (.app (.app (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))
          (.vNat (if b1 then x else y)) :=
        .app (.app (.var _ _) (.var _ _) hb1) (.var _ _) (hb2 y)
      obtain ⟨Δa, body2a, ρ2a, ha1, ha2⟩ := hSpecA (if b1 then x else y)
      have hAb : CBVEval
          (.cons (.cons (.cons (.cons .nil (.vClos body1a ρ1a)) (.vClos body1b ρ1b)) (.vNat x)) (.vNat y))
          (.app (.var (.succ (.succ (.succ .zero))))
            (.app (.app (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero)))
          (.vClos body2a ρ2a) :=
        .app (.var _ _) hBxy ha1
      have hRes := CBVEval.app hAb (.var _ .zero) (ha2 y)
      have hBool : (if b0 then if b1 then x else y else y) =
          if PNP.SelfReduciblePSPACE.evalQBF (false :: qs) f then x else y := by
        simp only [PNP.SelfReduciblePSPACE.evalQBF, b0, b1]
        rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false)) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict true)) with h1 | h1 <;>
            simp [h0, h1]
      rw [hBool] at hRes
      exact hRes

/-- Operational CBV evaluation of `compileQBFNatSTLC qs f` produces `1` iff `evalQBF qs f = true`. -/
theorem cbvEval_compileQBFNat (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    CBVEval .nil (compileQBFNatSTLC qs f)
      (.vNat (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0)) := by
  obtain ⟨v, hv, Γ, body1, ρ1, rfl, hSpec⟩ := cbvEval_compileQBFSTLC qs f
  obtain ⟨Δ, body2, ρ2, h1, h2⟩ := hSpec 1
  exact .app (.app hv (.natLit .nil 1) h1) (.natLit .nil 0) (h2 0)

/-- **Categorical Abstract Machine `QBF` Evaluation Theorem:**
The `CAM` executes `toCAM (compile (compileQBFNatSTLC qs f))` to `.vNat 1` if `evalQBF qs f = true`
and `.vNat 0` otherwise. -/
theorem camSteps_compileQBFNat (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    CAMSteps (camInit (toCAM (compile (compileQBFNatSTLC qs f))) .vUnit)
      ⟨[], [], .vNat (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0), []⟩ :=
  (cam_eval_nat_iff_cbv .nil (compileQBFNatSTLC qs f) _).mpr (cbvEval_compileQBFNat qs f)

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Unites compositional `CCL_β` substitution-as-composition (`compile_subst`) and exact `CAM`/`CCL`
compilation of prenex `QBF` (`camSteps_compileQBFNat`, `evalCCL_compileQBFNat`) with local `QBF`
downward self-reducibility (`passesQBFLocalTests_iff_correct`) and `qbfWord_primrec`. -/
theorem curien86_bridge_self_reducible_pspace :
    (∀ {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} (t : STLC Γ A),
      CCLBetaEq (compile (subst σ t)) (.comp (compile t) (compileSubst σ))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      CAMSteps (camInit (toCAM (compile (compileQBFNatSTLC qs f))) .vUnit)
        ⟨[], [], .vNat (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0), []⟩ ∧
      evalCCL (compile (compileQBFNatSTLC qs f)) () =
        ((if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0) : Nat)) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) :=
  ⟨fun {_ _} σ {_} t => compile_subst σ t,
   fun qs f => ⟨camSteps_compileQBFNat qs f, evalCCL_compileQBFNat qs f⟩,
   ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩⟩

/-! ## Bridge 5: Unconditional Grand Atlas & Consistency-Conditional Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites Curien's (1986) `STLC_βη ≃ CCL_βη` equational equivalence, `CCL_β` substitution-as-
composition, exact `CAM` ↔ CBV operational adequacy, strict `CCL_β ⊊ CCL_βη` separation,
kernel-checked `rfl` `CAM` traces, and our `ATM`/`QBF` structural bridges with the repository's
unconditional constructive circuit lower bounds. -/
theorem catCombinators_curien86_grand_atlas :
    -- 1. Full bidirectional STLC_βη ≃ CCL_βη equational equivalence + round-trips
    ((∀ {Γ : Ctx} {A : Ty} (t u : STLC Γ A), LamEq t u ↔ CCLEq (compile t) (compile u)) ∧
     (∀ {A B : Ty} (c d : CCL A B), CCLEq c d ↔ LamEq (decompile c) (decompile d)) ∧
     (∀ {Γ : Ctx} {A : Ty} (t : STLC Γ A), LamEq (decompileInCtx (compile t)) t) ∧
     (∀ {A B : Ty} (c : CCL A B), CCLEq (compileFromSingle (decompile c)) c)) ∧
    -- 2. Exact substitution-as-composition in weak CCL_β & CAM ↔ CBV operational adequacy
    ((∀ {Γ Δ : Ctx} (σ : Subst Γ Δ) {A : Ty} (t : STLC Γ A),
        CCLBetaEq (compile (subst σ t)) (.comp (compile t) (compileSubst σ))) ∧
     (∀ {Γ : Ctx} {A : Ty} (ρ : CBVEnv Γ) (t : STLC Γ A) (w : CAMVal),
        CAMSteps (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], w, []⟩ ↔
          ∃ v : CBVVal A, CBVEval ρ t v ∧ w = valToCAM v)) ∧
    -- 3. Strict separation CCL_β ⊊ CCL_βη and kernel-checked rfl CAM traces
    ((CCLEq (.pair (.fst : CCL (.prod .nat .nat) .nat) .snd) .id ∧
      ¬ CCLBetaEq (.pair (.fst : CCL (.prod .nat .nat) .nat) .snd) .id) ∧
     (CCLEq (.lam (.app : CCL (.prod (.arr .nat .nat) .nat) .nat)) .id ∧
      ¬ CCLBetaEq (.lam (.app : CCL (.prod (.arr .nat .nat) .nat) .nat)) .id) ∧
     camRun 30 (camInit (toCAM (compile kAppWitness)) .vUnit) = some (.vNat 42) ∧
     camRun 100 (camInit (toCAM (compile church3SwapWitness)) .vUnit) =
       some (.vPair (.vNat 2) (.vNat 1))) ∧
    -- 4. Structural ATM and QBF CAM bridges
    ((∀ n s1 s2, camATM.Reach n s1 s2 ↔ CAMStepN n s1 s2) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
       CAMSteps (camInit (toCAM (compile (compileQBFNatSTLC qs f))) .vUnit)
         ⟨[], [], .vNat (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0), []⟩)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨stlc_ccl_equational_equiv,
   ⟨fun {_ _} σ {_} t => compile_subst σ t, fun ρ t w => cam_eval_iff_cbv ρ t w⟩,
   ⟨cclBeta_strictly_weaker_than_cclEta.2.1,
    cclBeta_strictly_weaker_than_cclEta.2.2.1,
    rfl, rfl⟩,
   ⟨camATM_reach_iff_camStepN, camSteps_compileQBFNat⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Curien's (1986) `STLC_βη ≃ CCL_βη` equational equivalence and exact `CAM` ↔ CBV adequacy
with the repository's consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem catCombinators_curien86_with_barriers [Entailment.Consistent Peano] :
    ((∀ {Γ : Ctx} {A : Ty} (t u : STLC Γ A), LamEq t u ↔ CCLEq (compile t) (compile u)) ∧
     (∀ {Γ : Ctx} {A : Ty} (ρ : CBVEnv Γ) (t : STLC Γ A) (w : CAMVal),
        CAMSteps (camInit (toCAM (compile t)) (envToCAM ρ)) ⟨[], [], w, []⟩ ↔
          ∃ v : CBVVal A, CBVEval ρ t v ∧ w = valToCAM v)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun t u => stlc_ccl_equational_equiv.1 t u, fun ρ t w => cam_eval_iff_cbv ρ t w⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.CatCombinatorsCurien86Atlas
