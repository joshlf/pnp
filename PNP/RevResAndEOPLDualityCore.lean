/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndProofDualityCore
import PNP.BCEIPBlackBoxTFNPSeparations

/-!
# Reversible Resolution (`RevRes` / `RevResT`) and `EOPL` / `SOPL` Query Duality Core

Formalizes the proof-complexity half of Göös–Hollender–Jain–Maystre–Pires–Robere–Tao
(*J. ACM* **71**(4):27:1–27:30, 2024, https://doi.org/10.1145/3663758) — strictly the
Reversible Resolution (`RevRes` / `RevResT`) and potential-line (`EOPL` / `SOPL`) query duality,
independent of `PureCircuit`:

1. **Reversible Resolution Calculus (`RevRes` and `RevResT`):**
   - `RevResStep` (`axiomAdd`, `axiomRemove`, `resSplit`, `resMerge`, `clauseRewrite`, `swapAdj`),
     exact involution `RevResStep.flip`, framing `RevResStep.frame`, and falsified-clause count
     conservation `falsifiedCount_step_of_sat`.
   - `RevResProof`, one-sided `RevResTProof` (forbidding `axiomRemove`), soundness `revRes_sound`,
     exact simulation `TreeRes ⊆ RevResT` (`treeRes_to_revResT`: `π.size = t.tree.size`,
     `π.width ≤ treeResDepth t.tree`), and simulation `RevRes ⊆ DAGRes` (`revRes_to_dagRes`:
     `d.size ≤ 2 * π.size + 1`, `d.width ≤ π.width`).
2. **Black-Box Potential-Line Search Problems (`EOPL` and `SOPL`):**
   - `eoplQueryProblem` (`EndOfPotentialLine`) and `soplQueryProblem` (`SinkOfPotentialLine`),
     totality `sopl_total`, and explicit constant-depth reductions `eopl_reduces_to_sopl`,
     `eopl_reduces_to_endOfLine` (`eopl_in_ppad`), `sopl_reduces_to_sinkOfLine` (`sopl_in_ppads`),
     `sopl_reduces_to_iter` (`sopl_in_pls`), and `eopl_reduces_to_iter` (`eopl_in_pls`).
3. **Forward Compilers `RevRes → EOPL` and `RevResT → SOPL`:**
   - `revRes_to_eopl` compiles every width-`w` `RevResProof F` into a black-box decision-tree
     reduction `DTReduction (w + 2) 0 (cnfSearchProb F hunsat) (eoplQueryProblem M)` over
     clause-occurrence pair vertices `(k, slot)`, and `revResT_to_sopl` specializes this to
     `soplQueryProblem M` for one-sided refutations.
4. **Reversible Decision-Tree Refinement & Equivalence Primitives:**
   - Exposes `NonTaut`, `falsifyAssign`, `subset_of_falsifies_all`, `dtRefine`, `dtRefine_chain`,
     `dtRefine_spec`, `revRes_of_equiv_cover`, `revRes_of_perm`, `revRes_chain_flatMap`, and
     `killClause_chain` used by `PNP.CLSEqualsPPADInterPLSTheorem` for the converse compiler
     `eopl_dt_to_revRes`.
-/

namespace PNP.RevResAndEOPLDualityCore

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.GKRSQueryTFNPDuality
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.BCEIPTFNP

/-! ## Section 1: Reversible Resolution (`RevRes` / `RevResT`) and `EOPL` / `SOPL` Duality -/

/-! ### Part 2A: Reversible Resolution Calculus, Soundness, and `TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes` -/

/-- Elementary step of Reversible Resolution (`RevRes`, Göös–Hollender–Jain–Maystre–Pires–Robere–Tao,
*J. ACM* 2024) acting on an ordered multiset `List (Clause n)` of propositional clauses:
- `axiomAdd c d`: introduce a weakening `d` of an axiom clause `c ∈ F`;
- `axiomRemove c d`: inverse of `axiomAdd` (forbidden in the one-sided fragment `RevResT`);
- `resSplit v c`: reversibly split `c` into `⟨v, true⟩ :: c` and `⟨v, false⟩ :: c`;
- `resMerge v c`: inverse reversible resolution cut merging `⟨v, true⟩ :: c` and `⟨v, false⟩ :: c`;
- `clauseRewrite c₁ c₂`: replace `c₁` by a literal-set-equivalent clause `c₂`;
- `swapAdj c₁ c₂`: swap two adjacent clauses in the multiset representation. -/
inductive RevResStep (n : Nat) where
  | axiomAdd (c d : Clause n) (pre suf : List (Clause n))
  | axiomRemove (c d : Clause n) (pre suf : List (Clause n))
  | resSplit (v : Fin n) (c : Clause n) (pre suf : List (Clause n))
  | resMerge (v : Fin n) (c : Clause n) (pre suf : List (Clause n))
  | clauseRewrite (c₁ c₂ : Clause n) (pre suf : List (Clause n))
  | swapAdj (c₁ c₂ : Clause n) (pre suf : List (Clause n))
  deriving DecidableEq, Repr

/-- Source clause-multiset configuration of a `RevResStep`. -/
def RevResStep.src {n : Nat} : RevResStep n → List (Clause n)
  | .axiomAdd _ _ pre suf => pre ++ suf
  | .axiomRemove _ d pre suf => pre ++ [d] ++ suf
  | .resSplit _ c pre suf => pre ++ [c] ++ suf
  | .resMerge v c pre suf => pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf
  | .clauseRewrite c₁ _ pre suf => pre ++ [c₁] ++ suf
  | .swapAdj c₁ c₂ pre suf => pre ++ [c₁, c₂] ++ suf

/-- Destination clause-multiset configuration of a `RevResStep`. -/
def RevResStep.dst {n : Nat} : RevResStep n → List (Clause n)
  | .axiomAdd _ d pre suf => pre ++ [d] ++ suf
  | .axiomRemove _ _ pre suf => pre ++ suf
  | .resSplit v c pre suf => pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf
  | .resMerge _ c pre suf => pre ++ [c] ++ suf
  | .clauseRewrite _ c₂ pre suf => pre ++ [c₂] ++ suf
  | .swapAdj c₁ c₂ pre suf => pre ++ [c₂, c₁] ++ suf

/-- Exact syntactic inverse of a `RevResStep` (swapping `src` and `dst`). -/
def RevResStep.flip {n : Nat} : RevResStep n → RevResStep n
  | .axiomAdd c d pre suf => .axiomRemove c d pre suf
  | .axiomRemove c d pre suf => .axiomAdd c d pre suf
  | .resSplit v c pre suf => .resMerge v c pre suf
  | .resMerge v c pre suf => .resSplit v c pre suf
  | .clauseRewrite c₁ c₂ pre suf => .clauseRewrite c₂ c₁ pre suf
  | .swapAdj c₁ c₂ pre suf => .swapAdj c₂ c₁ pre suf

/-- Whether a `RevResStep` is an `axiomRemove` step (disallowed in `RevResT`). -/
def RevResStep.isAxiomRemove {n : Nat} : RevResStep n → Bool
  | .axiomRemove _ _ _ _ => true
  | _ => false

/-- Validity side-condition of a `RevResStep` relative to a CNF formula `F`. -/
def RevResStep.Valid {n : Nat} (F : CNF n) : RevResStep n → Prop
  | .axiomAdd c d _ _ => c ∈ F ∧ ∀ lt ∈ c, lt ∈ d
  | .axiomRemove c d _ _ => c ∈ F ∧ ∀ lt ∈ c, lt ∈ d
  | .resSplit _ _ _ _ => True
  | .resMerge _ _ _ _ => True
  | .clauseRewrite c₁ c₂ _ _ => ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂
  | .swapAdj _ _ _ _ => True

/-- Maximum `clauseWidth` among the active clauses touched by a `RevResStep`. -/
def RevResStep.activeWidth {n : Nat} : RevResStep n → Nat
  | .axiomAdd c d _ _ => max (clauseWidth c) (clauseWidth d)
  | .axiomRemove c d _ _ => max (clauseWidth c) (clauseWidth d)
  | .resSplit v c _ _ =>
      max (clauseWidth c) (max (clauseWidth (⟨v, true⟩ :: c)) (clauseWidth (⟨v, false⟩ :: c)))
  | .resMerge v c _ _ =>
      max (clauseWidth c) (max (clauseWidth (⟨v, true⟩ :: c)) (clauseWidth (⟨v, false⟩ :: c)))
  | .clauseRewrite c₁ c₂ _ _ => max (clauseWidth c₁) (clauseWidth c₂)
  | .swapAdj c₁ c₂ _ _ => max (clauseWidth c₁) (clauseWidth c₂)

/-- `RevResStep.flip` is an involution. -/
theorem RevResStep.flip_flip {n : Nat} (st : RevResStep n) : st.flip.flip = st := by
  cases st <;> rfl

/-- `st.flip.src = st.dst`. -/
theorem RevResStep.flip_src {n : Nat} (st : RevResStep n) : st.flip.src = st.dst := by
  cases st <;> rfl

/-- `st.flip.dst = st.src`. -/
theorem RevResStep.flip_dst {n : Nat} (st : RevResStep n) : st.flip.dst = st.src := by
  cases st <;> rfl

/-- `RevResStep.flip` preserves validity relative to `F`. -/
theorem RevResStep.flip_valid {n : Nat} {F : CNF n} {st : RevResStep n} :
    st.flip.Valid F ↔ st.Valid F := by
  cases st with
  | clauseRewrite c₁ c₂ _ _ =>
      exact ⟨fun h lt => (h lt).symm, fun h lt => (h lt).symm⟩
  | _ => exact Iff.rfl

/-- `RevResStep.flip` preserves `activeWidth`. -/
theorem RevResStep.flip_activeWidth {n : Nat} (st : RevResStep n) :
    st.flip.activeWidth = st.activeWidth := by
  cases st <;> simp only [RevResStep.flip, RevResStep.activeWidth, Nat.max_comm]

/-- Shift a `RevResStep` by enclosing its context with outer prefix `p` and suffix `s`. -/
def RevResStep.frame {n : Nat} (p s : List (Clause n)) : RevResStep n → RevResStep n
  | .axiomAdd c d pre suf => .axiomAdd c d (p ++ pre) (suf ++ s)
  | .axiomRemove c d pre suf => .axiomRemove c d (p ++ pre) (suf ++ s)
  | .resSplit v c pre suf => .resSplit v c (p ++ pre) (suf ++ s)
  | .resMerge v c pre suf => .resMerge v c (p ++ pre) (suf ++ s)
  | .clauseRewrite c₁ c₂ pre suf => .clauseRewrite c₁ c₂ (p ++ pre) (suf ++ s)
  | .swapAdj c₁ c₂ pre suf => .swapAdj c₁ c₂ (p ++ pre) (suf ++ s)

/-- Framing shifts `src` to `p ++ st.src ++ s`. -/
theorem RevResStep.frame_src {n : Nat} (p s : List (Clause n)) (st : RevResStep n) :
    (st.frame p s).src = p ++ st.src ++ s := by
  cases st <;> simp [RevResStep.frame, RevResStep.src, List.append_assoc]

/-- Framing shifts `dst` to `p ++ st.dst ++ s`. -/
theorem RevResStep.frame_dst {n : Nat} (p s : List (Clause n)) (st : RevResStep n) :
    (st.frame p s).dst = p ++ st.dst ++ s := by
  cases st <;> simp [RevResStep.frame, RevResStep.dst, List.append_assoc]

/-- Framing preserves validity, `isAxiomRemove`, and `activeWidth`. -/
theorem RevResStep.frame_props {n : Nat} {F : CNF n} (p s : List (Clause n)) (st : RevResStep n) :
    ((st.frame p s).Valid F ↔ st.Valid F) ∧
    (st.frame p s).isAxiomRemove = st.isAxiomRemove ∧
    (st.frame p s).activeWidth = st.activeWidth := by
  cases st <;> exact ⟨Iff.rfl, rfl, rfl⟩

/-- Number of clauses in configuration `S` falsified by assignment `x`. -/
def falsifiedCount {n : Nat} : List (Clause n) → Assignment n → Nat
  | [], _ => 0
  | c :: cs, x => (if c.eval x = false then 1 else 0) + falsifiedCount cs x

/-- Additivity of `falsifiedCount` over list concatenation. -/
theorem falsifiedCount_append {n : Nat} (S₁ S₂ : List (Clause n)) (x : Assignment n) :
    falsifiedCount (S₁ ++ S₂) x = falsifiedCount S₁ x + falsifiedCount S₂ x := by
  induction S₁ with
  | nil => simp [falsifiedCount]
  | cons c cs ih => simp only [List.cons_append, falsifiedCount, ih, Nat.add_assoc]

/-- Clauses with identical literal sets evaluate identically on every assignment. -/
theorem clause_eval_eq_of_mem_iff {n : Nat} {c₁ c₂ : Clause n} (h : ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂)
    (x : Assignment n) : c₁.eval x = c₂.eval x := by
  cases h1 : c₁.eval x with
  | true =>
      obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₁ x).mp h1
      exact ((Clause.eval_eq_true_iff c₂ x).mpr ⟨lt, (h lt).mp hlt, hev⟩).symm
  | false =>
      cases h2 : c₂.eval x with
      | false => rfl
      | true =>
          obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₂ x).mp h2
          have ht := (Clause.eval_eq_true_iff c₁ x).mpr ⟨lt, (h lt).mpr hlt, hev⟩
          rw [ht] at h1; cases h1

/-- If `c ⊆ d` and `c.eval x = true`, then `d.eval x = true`. -/
theorem clause_eval_true_of_subset {n : Nat} {c d : Clause n} (h : ∀ lt ∈ c, lt ∈ d)
    {x : Assignment n} (hc : c.eval x = true) : d.eval x = true := by
  obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c x).mp hc
  exact (Clause.eval_eq_true_iff d x).mpr ⟨lt, h lt hlt, hev⟩

/-- Exact conservation of `falsifiedCount` under `resSplit` (and hence `resMerge`). -/
theorem falsifiedCount_resSplit_pair {n : Nat} (v : Fin n) (c : Clause n) (x : Assignment n) :
    falsifiedCount [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] x = falsifiedCount [c] x := by
  simp only [falsifiedCount, Clause.eval_cons, Lit.eval, Nat.add_zero]
  rcases Bool.eq_false_or_eq_true (x v) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (c.eval x) with hc | hc <;> simp [hx, hc]

/-- Under any satisfying assignment of `F`, every valid `RevResStep` preserves `falsifiedCount`. -/
theorem falsifiedCount_step_of_sat {n : Nat} {F : CNF n} {st : RevResStep n}
    (hv : st.Valid F) {x : Assignment n} (hsat : F.eval x = true) :
    falsifiedCount st.dst x = falsifiedCount st.src x := by
  cases st with
  | axiomAdd c d pre suf =>
      have hc : c.eval x = true := (CNF.eval_eq_true_iff F x).mp hsat c hv.1
      have hd : d.eval x = true := clause_eval_true_of_subset hv.2 hc
      simp [RevResStep.src, RevResStep.dst, falsifiedCount_append, falsifiedCount, hd]
  | axiomRemove c d pre suf =>
      have hc : c.eval x = true := (CNF.eval_eq_true_iff F x).mp hsat c hv.1
      have hd : d.eval x = true := clause_eval_true_of_subset hv.2 hc
      simp [RevResStep.src, RevResStep.dst, falsifiedCount_append, falsifiedCount, hd]
  | resSplit v c pre suf =>
      simp only [RevResStep.src, RevResStep.dst, falsifiedCount_append,
        falsifiedCount_resSplit_pair]
  | resMerge v c pre suf =>
      simp only [RevResStep.src, RevResStep.dst, falsifiedCount_append,
        falsifiedCount_resSplit_pair]
  | clauseRewrite c₁ c₂ pre suf =>
      simp only [RevResStep.src, RevResStep.dst, falsifiedCount_append, falsifiedCount,
        clause_eval_eq_of_mem_iff hv x]
  | swapAdj c₁ c₂ pre suf =>
      simp only [RevResStep.src, RevResStep.dst, falsifiedCount_append, falsifiedCount]
      omega

/-- Validity of a `RevRes` step chain connecting configuration `S₀` to `S_end`. -/
def revResChainValid {n : Nat} (F : CNF n) :
    List (Clause n) → List (RevResStep n) → List (Clause n) → Prop
  | S₀, [], S_end => S₀ = S_end
  | S₀, st :: rest, S_end => st.Valid F ∧ st.src = S₀ ∧ revResChainValid F st.dst rest S_end

/-- Concatenate two valid `RevRes` chains. -/
theorem revResChainValid_append {n : Nat} {F : CNF n} {S₁ S₂ S₃ : List (Clause n)}
    {xs ys : List (RevResStep n)}
    (hx : revResChainValid F S₁ xs S₂) (hy : revResChainValid F S₂ ys S₃) :
    revResChainValid F S₁ (xs ++ ys) S₃ := by
  induction xs generalizing S₁ with
  | nil => exact hx ▸ hy
  | cons st rest ih =>
      rcases hx with ⟨hv, hsrc, hrest⟩
      exact ⟨hv, hsrc, ih hrest⟩

/-- Reversing and flipping a valid `RevRes` chain from `S₁` to `S₂` yields a valid chain from
`S₂` to `S₁`. -/
theorem revResChainValid_reverse_flip {n : Nat} {F : CNF n} {S₁ S₂ : List (Clause n)}
    {xs : List (RevResStep n)} (hx : revResChainValid F S₁ xs S₂) :
    revResChainValid F S₂ (xs.reverse.map RevResStep.flip) S₁ := by
  induction xs generalizing S₁ with
  | nil => exact hx.symm
  | cons st rest ih =>
      rcases hx with ⟨hv, hsrc, hrest⟩
      rw [List.reverse_cons, List.map_append, List.map_singleton]
      exact revResChainValid_append (ih hrest)
        ⟨RevResStep.flip_valid.mpr hv, RevResStep.flip_src st,
         (RevResStep.flip_dst st).trans hsrc⟩

/-- Framing a valid `RevRes` chain from `S₁` to `S₂` gives a valid chain from `p ++ S₁ ++ s` to
`p ++ S₂ ++ s`. -/
theorem revResChainValid_frame {n : Nat} {F : CNF n} (p s : List (Clause n))
    {S₁ S₂ : List (Clause n)} {xs : List (RevResStep n)} (hx : revResChainValid F S₁ xs S₂) :
    revResChainValid F (p ++ S₁ ++ s) (xs.map (RevResStep.frame p s)) (p ++ S₂ ++ s) := by
  induction xs generalizing S₁ with
  | nil => subst hx; rfl
  | cons st rest ih =>
      rcases hx with ⟨hv, hsrc, hrest⟩
      refine ⟨(RevResStep.frame_props p s st).1.mpr hv, ?_, ?_⟩
      · rw [RevResStep.frame_src, hsrc]
      · rw [RevResStep.frame_dst]; exact ih hrest

/-- Maximum clause width across a configuration `S : List (Clause n)`. -/
def configMaxWidth {n : Nat} (S : List (Clause n)) : Nat :=
  S.foldl (fun m c => max m (clauseWidth c)) 0

/-- Every clause in `S` has width at most `configMaxWidth S`. -/
theorem clauseWidth_le_configMaxWidth {n : Nat} {S : List (Clause n)} {c : Clause n} (hc : c ∈ S) :
    clauseWidth c ≤ configMaxWidth S :=
  clauseWidth_le_cnfWidth hc

/-- Maximum clause width across all active steps of a `RevRes` step list. -/
def revResStepsWidth {n : Nat} (steps : List (RevResStep n)) : Nat :=
  steps.foldl (fun m st => max m st.activeWidth) 0

/-- Every step in `steps` has `activeWidth ≤ revResStepsWidth steps`. -/
theorem activeWidth_le_revResStepsWidth {n : Nat} {steps : List (RevResStep n)}
    {st : RevResStep n} (hst : st ∈ steps) : st.activeWidth ≤ revResStepsWidth steps := by
  suffices h : ∀ (ss : List (RevResStep n)) (init : Nat),
      (∀ x ∈ ss, x.activeWidth ≤ ss.foldl (fun m d => max m d.activeWidth) init) ∧
      init ≤ ss.foldl (fun m d => max m d.activeWidth) init from (h steps 0).1 st hst
  intro ss
  induction ss with
  | nil => intro init; exact ⟨fun _ hx => (List.not_mem_nil hx).elim, Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.activeWidth)
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- If every step in `steps` has `activeWidth ≤ w`, then `revResStepsWidth steps ≤ w`. -/
theorem revResStepsWidth_le_of_all {n : Nat} {steps : List (RevResStep n)} {w : Nat}
    (h : ∀ st ∈ steps, st.activeWidth ≤ w) : revResStepsWidth steps ≤ w := by
  suffices hgen : ∀ (ss : List (RevResStep n)) (init : Nat), init ≤ w →
      (∀ st ∈ ss, st.activeWidth ≤ w) →
      ss.foldl (fun m d => max m d.activeWidth) init ≤ w from hgen steps 0 (Nat.zero_le w) h
  intro ss
  induction ss with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hss
      exact ih (max init d.activeWidth) (Nat.max_le.mpr ⟨hi, hss d List.mem_cons_self⟩)
        fun st hst => hss st (List.mem_cons_of_mem _ hst)

/-- A valid Reversible Resolution (`RevRes`) refutation of `F`: a chain of valid `RevResStep`s
transforming the empty configuration `[]` into the singleton empty-clause configuration `[[]]`. -/
structure RevResProof {n : Nat} (F : CNF n) where
  -- Sequence of elementary reversible steps from `[]` to `[[]]`.
  steps : List (RevResStep n)
  -- Validity of the step chain from `[]` to `[[]]`.
  valid : revResChainValid F [] steps [[]]

/-- Number of steps in a `RevResProof`. -/
def RevResProof.size {n : Nat} {F : CNF n} (π : RevResProof F) : Nat :=
  π.steps.length

/-- Width of a `RevResProof`: maximum `activeWidth` over all steps. -/
def RevResProof.width {n : Nat} {F : CNF n} (π : RevResProof F) : Nat :=
  revResStepsWidth π.steps

/-- One-sided Reversible Resolution (`RevResT`, without `axiomRemove`): a `RevResProof` that
introduces axioms (`axiomAdd`) and applies reversible resolution/rewrites/swaps, but never uses
`axiomRemove`. -/
structure RevResTProof {n : Nat} (F : CNF n) extends RevResProof F where
  -- No step in the refutation removes an axiom clause.
  noAxiomRemove : ∀ st ∈ steps, st.isAxiomRemove = false

/-- Every `RevRes` chain preserves `falsifiedCount` under any satisfying assignment of `F`. -/
theorem falsifiedCount_chain_of_sat {n : Nat} {F : CNF n} {S₁ S₂ : List (Clause n)}
    {steps : List (RevResStep n)} (hval : revResChainValid F S₁ steps S₂)
    {x : Assignment n} (hsat : F.eval x = true) :
    falsifiedCount S₂ x = falsifiedCount S₁ x := by
  induction steps generalizing S₁ with
  | nil => exact hval ▸ rfl
  | cons st rest ih =>
      rcases hval with ⟨hv, hsrc, hrest⟩
      rw [ih hrest, falsifiedCount_step_of_sat hv hsat, hsrc]

/-- **Soundness of Reversible Resolution (`revRes_sound`):** any `RevResProof F` implies `F` is
unsatisfiable. -/
theorem revRes_sound {n : Nat} {F : CNF n} (π : RevResProof F) : F.Unsatisfiable := by
  intro x
  cases hev : F.eval x with
  | false => rfl
  | true =>
      exfalso
      have hcnt := falsifiedCount_chain_of_sat π.valid hev
      simp [falsifiedCount] at hcnt

private theorem clauseWidth_cons_le {n : Nat} (lt : Lit n) (c : Clause n) :
    clauseWidth (lt :: c) ≤ clauseWidth c + 1 := by
  dsimp only [clauseWidth, dedupLits]
  split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_refl _

private theorem treeResTree_to_revResT_chain {n : Nat} {F : CNF n} (t : TreeResTree n)
    (hv : t.isValid F = true) :
    ∀ (d : Clause n) (pre suf : List (Clause n)),
      (∀ lt ∈ t.rootClause, lt ∈ d) →
      ∃ steps : List (RevResStep n),
        revResChainValid F (pre ++ suf) steps (pre ++ [d] ++ suf) ∧
        steps.length = t.size ∧
        (∀ st ∈ steps, st.isAxiomRemove = false) ∧
        (∀ st ∈ steps, st.activeWidth ≤ clauseWidth d + treeResDepth t) := by
  induction t with
  | leaf c =>
      intro d pre suf hsub
      have hcF : c ∈ F := of_decide_eq_true hv
      refine ⟨[.axiomAdd c d pre suf], ⟨⟨hcF, hsub⟩, rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro st hst; rcases List.mem_singleton.mp hst with rfl; rfl
      · intro st hst
        rcases List.mem_singleton.mp hst with rfl
        have hcw : clauseWidth c ≤ clauseWidth d := clauseWidth_subset_le hsub
        dsimp only [RevResStep.activeWidth, treeResDepth]
        omega
  | resolve v c l r ihL ihR =>
      intro d pre suf hsub
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      have hdL : ∀ lt ∈ l.rootClause, lt ∈ ⟨v, true⟩ :: d := fun lt hlt => by
        rcases hsubL lt hlt with rfl | hlc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub lt hlc)
      have hdR : ∀ lt ∈ r.rootClause, lt ∈ ⟨v, false⟩ :: d := fun lt hlt => by
        rcases hsubR lt hlt with rfl | hrc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub lt hrc)
      obtain ⟨sL, hvalL, hlenL, hnoL, hwL⟩ := ihL hlv (⟨v, true⟩ :: d) pre suf hdL
      obtain ⟨sR, hvalR, hlenR, hnoR, hwR⟩ :=
        ihR hrv (⟨v, false⟩ :: d) (pre ++ [⟨v, true⟩ :: d]) suf hdR
      have hvalR' : revResChainValid F (pre ++ [⟨v, true⟩ :: d] ++ suf) sR
          (pre ++ [⟨v, true⟩ :: d, ⟨v, false⟩ :: d] ++ suf) := by
        simpa [List.append_assoc] using hvalR
      let stM : RevResStep n := .resMerge v d pre suf
      have hvalM : revResChainValid F (pre ++ [⟨v, true⟩ :: d, ⟨v, false⟩ :: d] ++ suf) [stM]
          (pre ++ [d] ++ suf) := ⟨trivial, rfl, rfl⟩
      refine ⟨sL ++ sR ++ [stM],
        revResChainValid_append (revResChainValid_append hvalL hvalR') hvalM, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, hlenL, hlenR, TreeResTree.size]
        omega
      · intro st hst
        rcases List.mem_append.mp hst with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hnoL st h1
          · exact hnoR st h2
        · rcases List.mem_singleton.mp h3 with rfl; rfl
      · intro st hst
        have hcwT : clauseWidth (⟨v, true⟩ :: d) ≤ clauseWidth d + 1 := clauseWidth_cons_le _ d
        have hcwF : clauseWidth (⟨v, false⟩ :: d) ≤ clauseWidth d + 1 := clauseWidth_cons_le _ d
        have hdep : treeResDepth (.resolve v c l r) = max (treeResDepth l) (treeResDepth r) + 1 :=
          by simp [treeResDepth]
        rcases List.mem_append.mp hst with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · have h1' := hwL st h1; omega
          · have h2' := hwR st h2; omega
        · rcases List.mem_singleton.mp h3 with rfl
          dsimp only [stM, RevResStep.activeWidth]; omega

/-- **Simulation `TreeRes ⊆ RevResT` (`treeRes_to_revResT`):** every Tree-Resolution refutation
`t` compiles into a one-sided `RevResTProof` with exact step count `π.size = t.tree.size` and
width `π.width ≤ treeResDepth t.tree`. -/
theorem treeRes_to_revResT {n : Nat} {F : CNF n} (t : TreeResProof F) :
    ∃ π : RevResTProof F, π.size = t.tree.size ∧ π.width ≤ treeResDepth t.tree := by
  obtain ⟨steps, hval, hlen, hno, hw⟩ :=
    treeResTree_to_revResT_chain t.tree t.valid [] [] [] (by rw [t.root_nil]; intro _ h; cases h)
  refine ⟨⟨⟨steps, by simpa using hval⟩, hno⟩, hlen, ?_⟩
  exact revResStepsWidth_le_of_all fun st hst => by
    have h := hw st hst; simpa [clauseWidth_nil] using h

private theorem dagStepsValid_append {n : Nat} {F : CNF n} :
    ∀ {prev : List (Clause n)} {s₁ s₂ : List (DAGResStep n)},
      dagStepsValid F prev s₁ = true →
      dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂ = true →
      dagStepsValid F prev (s₁ ++ s₂) = true
  | _, [], _, _, h2 => by simpa using h2
  | prev, s :: ss, s₂, h1, h2 => by
      dsimp only [dagStepsValid, List.cons_append] at h1 ⊢
      rw [Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, dagStepsValid_append h1.2 ?_⟩
      simpa [List.append_assoc] using h2

private theorem findIdx_getElem?_eq_some {n : Nat} {prev : List (Clause n)} {c : Clause n}
    (hc : c ∈ prev) :
    prev[prev.findIdx (fun x => decide (x = c))]? = some c := by
  have hlt : prev.findIdx (fun x => decide (x = c)) < prev.length :=
    List.findIdx_lt_length_of_exists ⟨c, hc, decide_eq_true rfl⟩
  have hget : decide (prev[prev.findIdx (fun x => decide (x = c))]'hlt = c) = true :=
    List.findIdx_getElem (w := hlt)
  rw [List.getElem?_eq_getElem hlt, of_decide_eq_true hget]

private theorem revResChain_to_dagSteps {n : Nat} {F : CNF n} :
    ∀ {S₁ S₂ : List (Clause n)} {steps : List (RevResStep n)} {prev : List (Clause n)},
      revResChainValid F S₁ steps S₂ →
      (∀ c ∈ S₁, c ∈ prev) →
      ∃ out : List (DAGResStep n),
        dagStepsValid F prev out = true ∧
        (∀ c ∈ S₂, c ∈ prev ++ out.map DAGResStep.clause) ∧
        out.length ≤ 2 * steps.length ∧
        (∀ s ∈ out, clauseWidth s.clause ≤ revResStepsWidth steps)
  | _, _, [], _, hval, hcov => by
      subst hval
      exact ⟨[], rfl, fun c hc => by simpa using hcov c hc, Nat.le_refl 0,
        fun _ hs => (List.not_mem_nil hs).elim⟩
  | S₁, S₂, st :: rest, prev, hval, hcov => by
      rcases hval with ⟨hv, hsrc, hrest⟩
      have hstep : ∃ out₁ : List (DAGResStep n),
          dagStepsValid F prev out₁ = true ∧
          (∀ c ∈ st.dst, c ∈ prev ++ out₁.map DAGResStep.clause) ∧
          out₁.length ≤ 2 ∧
          (∀ s ∈ out₁, clauseWidth s.clause ≤ st.activeWidth) := by
        cases st with
        | axiomAdd c d pre suf =>
            let idx := prev.length
            let s₁ : DAGResStep n := .axiomClause c
            let s₂ : DAGResStep n := .weaken idx d
            refine ⟨[s₁, s₂], ?_, ?_, Nat.le_refl 2, ?_⟩
            · have hv1 : s₁.isValid F prev = true := decide_eq_true hv.1
              let prev1 := prev ++ [c]
              have hget : prev1[idx]? = some c := by
                simp [prev1, idx]
              have hv2 : s₂.isValid F prev1 = true := by
                dsimp only [s₂, DAGResStep.isValid]
                rw [hget]
                exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hv.2 lt hlt)
              simp [dagStepsValid, s₁, DAGResStep.clause, hv1, hv2, prev1]
            · intro cl hcl
              simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hcl
              rcases hcl with (hp | rfl) | hs
              · exact List.mem_append_left _
                  (hcov cl (hsrc ▸ List.mem_append_left _ hp))
              · exact List.mem_append_right _ (by simp [s₁, s₂, DAGResStep.clause])
              · exact List.mem_append_left _
                  (hcov cl (hsrc ▸ List.mem_append_right _ hs))
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact Nat.le_max_left _ _
              · rcases List.mem_singleton.mp hs' with rfl
                exact Nat.le_max_right _ _
        | axiomRemove c d pre suf =>
            refine ⟨[], rfl, ?_, Nat.zero_le 2, fun _ h => (List.not_mem_nil h).elim⟩
            intro cl hcl
            rw [List.map_nil, List.append_nil]
            rcases List.mem_append.mp hcl with hp | hs
            · exact hcov cl (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact hcov cl (hsrc ▸ List.mem_append_right _ hs)
        | resSplit v c pre suf =>
            have hc_in : c ∈ prev :=
              hcov c (hsrc ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            let idx := prev.findIdx (fun x => decide (x = c))
            let cT : Clause n := ⟨v, true⟩ :: c
            let cF : Clause n := ⟨v, false⟩ :: c
            let s₁ : DAGResStep n := .weaken idx cT
            let s₂ : DAGResStep n := .weaken idx cF
            have hget1 : prev[idx]? = some c := findIdx_getElem?_eq_some hc_in
            have hlt_idx : idx < prev.length :=
              List.findIdx_lt_length_of_exists ⟨c, hc_in, decide_eq_true rfl⟩
            let prev1 := prev ++ [cT]
            have hget2 : prev1[idx]? = some c := by
              rw [List.getElem?_append_left hlt_idx, hget1]
            refine ⟨[s₁, s₂], ?_, ?_, Nat.le_refl 2, ?_⟩
            · have hv1 : s₁.isValid F prev = true := by
                dsimp only [s₁, DAGResStep.isValid]; rw [hget1]
                exact List.all_eq_true.mpr fun lt hlt =>
                  decide_eq_true (List.mem_cons_of_mem _ hlt)
              have hv2 : s₂.isValid F prev1 = true := by
                dsimp only [s₂, DAGResStep.isValid]; rw [hget2]
                exact List.all_eq_true.mpr fun lt hlt =>
                  decide_eq_true (List.mem_cons_of_mem _ hlt)
              simp [dagStepsValid, s₁, DAGResStep.clause, hv1, hv2, prev1]
            · intro cl hcl
              simp only [RevResStep.dst, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hcl
              rcases hcl with (hp | (rfl | rfl)) | hs
              · exact List.mem_append_left _
                  (hcov cl (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp)))
              · exact List.mem_append_right _ (by simp [s₁, s₂, DAGResStep.clause, cT])
              · exact List.mem_append_right _ (by simp [s₁, s₂, DAGResStep.clause, cF])
              · exact List.mem_append_left _ (hcov cl (hsrc ▸ List.mem_append_right _ hs))
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
              · rcases List.mem_singleton.mp hs' with rfl
                exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        | resMerge v c pre suf =>
            let cT : Clause n := ⟨v, true⟩ :: c
            let cF : Clause n := ⟨v, false⟩ :: c
            have hT_in : cT ∈ prev :=
              hcov cT (hsrc ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            have hF_in : cF ∈ prev :=
              hcov cF (hsrc ▸ List.mem_append_left _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            let iL := prev.findIdx (fun x => decide (x = cT))
            let iR := prev.findIdx (fun x => decide (x = cF))
            let s₁ : DAGResStep n := .resolve v iL iR c
            refine ⟨[s₁], ?_, ?_, Nat.le_succ 1, ?_⟩
            · have hv1 : s₁.isValid F prev = true := by
                dsimp only [s₁, DAGResStep.isValid]
                rw [findIdx_getElem?_eq_some hT_in, findIdx_getElem?_eq_some hF_in]
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, ?_⟩, ?_⟩
                · intro lt hlt
                  rcases List.mem_cons.mp hlt with rfl | hlc
                  · exact Or.inl rfl
                  · exact Or.inr hlc
                · intro lt hlt
                  rcases List.mem_cons.mp hlt with rfl | hlc
                  · exact Or.inl rfl
                  · exact Or.inr hlc
              simp [dagStepsValid, hv1]
            · intro cl hcl
              simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hcl
              rcases hcl with (hp | rfl) | hs
              · exact List.mem_append_left _
                  (hcov cl (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp)))
              · exact List.mem_append_right _ (by simp [s₁, DAGResStep.clause])
              · exact List.mem_append_left _ (hcov cl (hsrc ▸ List.mem_append_right _ hs))
            · intro s hs
              rcases List.mem_singleton.mp hs with rfl
              exact Nat.le_max_left _ _
        | clauseRewrite c₁ c₂ pre suf =>
            have hc₁_in : c₁ ∈ prev :=
              hcov c₁ (hsrc ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            let idx := prev.findIdx (fun x => decide (x = c₁))
            let s₁ : DAGResStep n := .weaken idx c₂
            refine ⟨[s₁], ?_, ?_, Nat.le_succ 1, ?_⟩
            · have hv1 : s₁.isValid F prev = true := by
                dsimp only [s₁, DAGResStep.isValid]
                rw [findIdx_getElem?_eq_some hc₁_in]
                exact List.all_eq_true.mpr fun lt hlt => decide_eq_true ((hv lt).mp hlt)
              simp [dagStepsValid, hv1]
            · intro cl hcl
              simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hcl
              rcases hcl with (hp | rfl) | hs
              · exact List.mem_append_left _
                  (hcov cl (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp)))
              · exact List.mem_append_right _ (by simp [s₁, DAGResStep.clause])
              · exact List.mem_append_left _ (hcov cl (hsrc ▸ List.mem_append_right _ hs))
            · intro s hs
              rcases List.mem_singleton.mp hs with rfl
              exact Nat.le_max_right _ _
        | swapAdj c₁ c₂ pre suf =>
            refine ⟨[], rfl, ?_, Nat.zero_le 2, fun _ h => (List.not_mem_nil h).elim⟩
            intro cl hcl
            rw [List.map_nil, List.append_nil]
            simp only [RevResStep.dst, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hcl
            rcases hcl with (hp | (rfl | rfl)) | hs
            · exact hcov cl (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact hcov cl (hsrc ▸ List.mem_append_left _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact hcov cl (hsrc ▸ List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self))
            · exact hcov cl (hsrc ▸ List.mem_append_right _ hs)
      obtain ⟨out₁, hval₁, hcov₁, hlen₁, hw₁⟩ := hstep
      obtain ⟨out₂, hval₂, hcov₂, hlen₂, hw₂⟩ := revResChain_to_dagSteps hrest hcov₁
      refine ⟨out₁ ++ out₂, dagStepsValid_append hval₁ hval₂, ?_, ?_, ?_⟩
      · intro c hc; simpa [List.map_append, List.append_assoc] using hcov₂ c hc
      · simp only [List.length_append, List.length_cons]; omega
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact Nat.le_trans (hw₁ s hs1)
            (activeWidth_le_revResStepsWidth List.mem_cons_self)
        · have hle_rest : revResStepsWidth rest ≤ revResStepsWidth (st :: rest) :=
            revResStepsWidth_le_of_all fun r hr =>
              activeWidth_le_revResStepsWidth (List.mem_cons_of_mem _ hr)
          exact Nat.le_trans (hw₂ s hs2) hle_rest

/-- **Simulation `RevRes ⊆ DAGRes` (`revRes_to_dagRes`):** every `RevResProof F` compiles into a
general `DAGResProof F` with `d.size ≤ 2 * π.size + 1` and `d.width ≤ π.width`. -/
theorem revRes_to_dagRes {n : Nat} {F : CNF n} (π : RevResProof F) :
    ∃ d : DAGResProof F, d.size ≤ 2 * π.size + 1 ∧ d.width ≤ π.width := by
  obtain ⟨out, hval, hcov, hlen, hw⟩ :=
    revResChain_to_dagSteps (prev := []) π.valid (fun _ h => (List.not_mem_nil h).elim)
  have hnil_in : ([] : Clause n) ∈ out.map DAGResStep.clause := by
    simpa using hcov [] List.mem_cons_self
  let idx := (out.map DAGResStep.clause).findIdx (fun x => decide (x = []))
  let sLast : DAGResStep n := .weaken idx []
  have hvalLast : dagStepsValid F ([] ++ out.map DAGResStep.clause) [sLast] = true := by
    have hv : sLast.isValid F (out.map DAGResStep.clause) = true := by
      dsimp only [sLast, DAGResStep.isValid]
      rw [findIdx_getElem?_eq_some hnil_in]
      rfl
    simpa [dagStepsValid] using hv
  refine ⟨{
    steps := out ++ [sLast]
    valid := dagStepsValid_append hval hvalLast
    nonempty := List.append_ne_nil_of_right_ne_nil out (List.cons_ne_nil _ _)
    last_nil := by simp [sLast, DAGResStep.clause]
  }, ?_, ?_⟩
  · simp only [DAGResProof.size, RevResProof.size, List.length_append, List.length_singleton]
    omega
  · refine dagStepsWidth_le_of_all fun s hs => ?_
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact hw s hs1
    · rcases List.mem_singleton.mp hs2 with rfl
      simp [sLast, DAGResStep.clause]

/-! ### Part 2B: Query `EOPL` / `SOPL` and Forward Compilers `RevRes → EOPL`, `RevResT → SOPL` -/

/-- Oracle answer type for `EOPL` / `SOPL` on `M + 1` vertices: `(pred, succ, potential)`. -/
abbrev EOPLAns (M : Nat) : Type :=
  Option (Fin (M + 1)) × Option (Fin (M + 1)) × Fin (M + 1)

/-- Verified directed potential-increasing edge in an `EOPL` / `SOPL` oracle `x`:
`succ u = some v`, `pred v = some u`, and `pot u < pot v`. -/
def eoplEdge {M : Nat} (x : Fin (M + 1) → EOPLAns M) (u v : Fin (M + 1)) : Prop :=
  (x u).2.1 = some v ∧ (x v).1 = some u ∧ (x u).2.2 < (x v).2.2

/-- Start-vertex violation at `0` in `EOPL` / `SOPL`: either `pot 0 ≠ 0`, `0` has a valid
incoming edge, or `0` has no valid outgoing edge. -/
def eoplStartViolation {M : Nat} (x : Fin (M + 1) → EOPLAns M) : Prop :=
  (x 0).2.2 ≠ 0 ∨ (∃ u, eoplEdge x u 0) ∨ ¬ (∃ v, eoplEdge x 0 v)

/-- Valid sink vertex `v` in `EOPL` / `SOPL`: has an incoming `eoplEdge` and no outgoing one. -/
def eoplValidSink {M : Nat} (x : Fin (M + 1) → EOPLAns M) (v : Fin (M + 1)) : Prop :=
  (∃ u, eoplEdge x u v) ∧ ¬ (∃ w, eoplEdge x v w)

/-- Valid non-zero source vertex `v` in `EOPL`: `v ≠ 0`, has an outgoing `eoplEdge`, and has no
incoming `eoplEdge`. -/
def eoplValidSource {M : Nat} (x : Fin (M + 1) → EOPLAns M) (v : Fin (M + 1)) : Prop :=
  v ≠ 0 ∧ (∃ w, eoplEdge x v w) ∧ ¬ (∃ u, eoplEdge x u v)

/-- Solution verifier for Sink-of-Potential-Line (`SOPL`): either `0` has a start violation or
`v` is a valid sink. -/
def soplVerify {M : Nat} (x : Fin (M + 1) → EOPLAns M) (v : Fin (M + 1)) : Prop :=
  (v = 0 ∧ eoplStartViolation x) ∨ eoplValidSink x v

/-- Solution verifier for End-of-Potential-Line (`EOPL`): start violation at `0`, valid sink,
or valid non-zero source. -/
def eoplVerify {M : Nat} (x : Fin (M + 1) → EOPLAns M) (v : Fin (M + 1)) : Prop :=
  (v = 0 ∧ eoplStartViolation x) ∨ eoplValidSink x v ∨ eoplValidSource x v

/-- Outgoing `eoplEdge`s are unique per vertex. -/
theorem eoplEdge_unique_out {M : Nat} {x : Fin (M + 1) → EOPLAns M} {u v₁ v₂ : Fin (M + 1)}
    (h1 : eoplEdge x u v₁) (h2 : eoplEdge x u v₂) : v₁ = v₂ :=
  Option.some.inj (h1.1.symm.trans h2.1)

/-- Incoming `eoplEdge`s are unique per vertex. -/
theorem eoplEdge_unique_in {M : Nat} {x : Fin (M + 1) → EOPLAns M} {u₁ u₂ v : Fin (M + 1)}
    (h1 : eoplEdge x u₁ v) (h2 : eoplEdge x u₂ v) : u₁ = u₂ :=
  Option.some.inj (h1.2.1.symm.trans h2.2.1)

/-- Every `eoplEdge` connects two distinct vertices. -/
theorem eoplEdge_ne {M : Nat} {x : Fin (M + 1) → EOPLAns M} {u v : Fin (M + 1)}
    (h : eoplEdge x u v) : u ≠ v := by
  intro heq; subst heq; exact Nat.lt_irrefl _ h.2.2

private theorem find_eopl_sink_aux {M : Nat} (x : Fin (M + 1) → EOPLAns M) :
    ∀ (k : Nat) (v : Fin (M + 1)),
      M - (x v).2.2.val ≤ k → (∃ u, eoplEdge x u v) → ∃ s, eoplValidSink x s
  | 0, v, hk, hin => by
      refine ⟨v, hin, ?_⟩
      rintro ⟨w, hw⟩
      have h1 : (x v).2.2.val < (x w).2.2.val := hw.2.2
      have h2 : (x w).2.2.val ≤ M := Nat.lt_succ_iff.mp (x w).2.2.isLt
      omega
  | k + 1, v, hk, hin => by
      by_cases hout : ∃ w, eoplEdge x v w
      · rcases hout with ⟨w, hw⟩
        have h1 : (x v).2.2.val < (x w).2.2.val := hw.2.2
        have h2 : (x w).2.2.val ≤ M := Nat.lt_succ_iff.mp (x w).2.2.isLt
        exact find_eopl_sink_aux x k w (by omega) ⟨v, hw⟩
      · exact ⟨v, hin, hout⟩

/-- Totality of `SOPL` on `M + 1` vertices: following strictly-increasing edges from `0` reaches a
valid sink unless `0` already has a start violation. -/
theorem sopl_total {M : Nat} (x : Fin (M + 1) → EOPLAns M) :
    ∃ v : Fin (M + 1), soplVerify x v := by
  by_cases h0 : eoplStartViolation x
  · exact ⟨0, Or.inl ⟨rfl, h0⟩⟩
  · have hex : ∃ w, eoplEdge x 0 w := by
      by_contra hno
      exact h0 (Or.inr (Or.inr hno))
    rcases hex with ⟨w, hw⟩
    obtain ⟨s, hs⟩ := find_eopl_sink_aux x M w (Nat.sub_le _ _) ⟨0, hw⟩
    exact ⟨s, Or.inr hs⟩

/-- Canonical black-box Sink-of-Potential-Line problem (`soplQueryProblem M`). -/
def soplQueryProblem (M : Nat) : QueryTFNPProblem where
  Q := Fin (M + 1)
  Ans := EOPLAns M
  Sol := Fin (M + 1)
  Verify := soplVerify
  total := sopl_total

/-- Canonical black-box End-of-Potential-Line problem (`eoplQueryProblem M`). -/
def eoplQueryProblem (M : Nat) : QueryTFNPProblem where
  Q := Fin (M + 1)
  Ans := EOPLAns M
  Sol := Fin (M + 1)
  Verify := eoplVerify
  total x :=
    let ⟨v, hv⟩ := sopl_total x
    ⟨v, hv.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

/-- `EOPL ≤ SOPL` in query depth `(1, 0)`: every `SOPL` solution is an `EOPL` solution. -/
def eopl_reduces_to_sopl (M : Nat) :
    QueryReduces 1 0 (eoplQueryProblem M) (soplQueryProblem M) where
  queryMap q := .branch q .leaf
  solMap s := .leaf s
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound _ _ h := h.elim Or.inl (fun hs => Or.inr (Or.inl hs))

private def eoplToLineQuery (M : Nat) :
    Bool × Fin (M + 1) → QueryDT (Fin (M + 1)) (EOPLAns M) (Option (Fin (M + 1)))
  | (false, u) =>
      .branch u fun au =>
        match au.2.1 with
        | none => .leaf none
        | some v =>
            .branch v fun av =>
              if av.1 = some u ∧ au.2.2 < av.2.2 then .leaf (some v) else .leaf none
  | (true, v) =>
      .branch v fun av =>
        match av.1 with
        | none => .leaf none
        | some u =>
            .branch u fun au =>
              if au.2.1 = some v ∧ au.2.2 < av.2.2 then .leaf (some u) else .leaf none

private theorem eoplToLineQuery_depth (M : Nat) (q : Bool × Fin (M + 1)) :
    (eoplToLineQuery M q).DepthLe 2 := by
  rcases q with ⟨(_ | _), u⟩ <;> intro au <;> dsimp only
  · cases au.2.1 with
    | none => trivial
    | some v => intro av; dsimp only; split_ifs <;> trivial
  · cases au.1 with
    | none => trivial
    | some v => intro av; dsimp only; split_ifs <;> trivial

private theorem eoplToLine_edge_iff {M : Nat} (x : Fin (M + 1) → EOPLAns M)
    (u v : Fin (M + 1)) :
    lineEdge (fun q => (eoplToLineQuery M q).eval x) u v = true ↔ eoplEdge x u v := by
  simp only [lineEdge, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hf, _⟩
    dsimp only [eoplToLineQuery, QueryDT.eval] at hf
    cases hsu : (x u).2.1 with
    | none => rw [hsu] at hf; cases hf
    | some w =>
        rw [hsu] at hf; dsimp only [QueryDT.eval] at hf
        split_ifs at hf with hcond
        · rcases Option.some.inj hf with rfl
          exact ⟨hsu, hcond.1, hcond.2⟩
        · cases hf
  · rintro ⟨hsu, hpv, hlt⟩
    refine ⟨eoplEdge_ne ⟨hsu, hpv, hlt⟩, ?_, ?_⟩
    · dsimp only [eoplToLineQuery, QueryDT.eval]
      rw [hsu]; dsimp only [QueryDT.eval]
      have hcond : (x v).1 = some u ∧ (x u).2.2 < (x v).2.2 := ⟨hpv, hlt⟩
      rw [ite_eq_left hcond]; rfl
    · dsimp only [eoplToLineQuery, QueryDT.eval]
      rw [hpv]; dsimp only [QueryDT.eval]
      have hcond : (x u).2.1 = some v ∧ (x u).2.2 < (x v).2.2 := ⟨hsu, hlt⟩
      rw [ite_eq_left hcond]; rfl

private def eoplLineSolMap (M : Nat) (s : Fin (M + 1)) :
    QueryDT (Fin (M + 1)) (EOPLAns M) (Fin (M + 1)) :=
  .branch 0 fun a0 => if a0.2.2 = 0 then .leaf s else .leaf 0

/-- `EOPL ≤ EndOfLine` in depth `(2, 1)`. -/
def eopl_reduces_to_endOfLine (M : Nat) :
    QueryReduces 2 1 (eoplQueryProblem M) (endOfLineProblem M) where
  queryMap := eoplToLineQuery M
  solMap := eoplLineSolMap M
  queryDepth := eoplToLineQuery_depth M
  solDepth s := fun a0 => by dsimp only [eoplLineSolMap]; split_ifs <;> trivial
  sound := fun (x' : Fin (M + 1) → EOPLAns M) (s : Fin (M + 1)) hs => by
    let y := fun q => (eoplToLineQuery M q).eval x'
    dsimp only [eoplLineSolMap, QueryDT.eval]
    by_cases hp0 : (x' 0).2.2 = 0
    · change eoplVerify x' ((if (x' 0).2.2 = 0 then QueryDT.leaf s else QueryDT.leaf 0).eval x')
      rw [ite_eq_left hp0]; dsimp only [QueryDT.eval]
      change endOfLineVerify y s = true at hs
      by_cases hs0 : s = 0
      · subst hs0
        simp only [endOfLineVerify, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hs
        refine Or.inl ⟨rfl, ?_⟩
        rcases hs with hin | hout
        · obtain ⟨u, hu⟩ := (lineHasIn_iff y 0).mp hin
          exact Or.inr (Or.inl ⟨u, (eoplToLine_edge_iff x' u 0).mp hu⟩)
        · refine Or.inr (Or.inr fun ⟨w, hw⟩ => ?_)
          have ht := (lineHasOut_iff y 0).mpr ⟨w, (eoplToLine_edge_iff x' 0 w).mpr hw⟩
          rw [hout] at ht; cases ht
      · simp only [endOfLineVerify, hs0, ↓reduceIte] at hs
        cases hin : lineHasIn y s <;> cases hout : lineHasOut y s <;>
          simp only [hin, hout] at hs
        · cases hs
        · obtain ⟨w, hw⟩ := (lineHasOut_iff y s).mp hout
          refine Or.inr (Or.inr ⟨hs0, ⟨w, (eoplToLine_edge_iff x' s w).mp hw⟩, ?_⟩)
          rintro ⟨u, hu⟩
          have ht := (lineHasIn_iff y s).mpr ⟨u, (eoplToLine_edge_iff x' u s).mpr hu⟩
          rw [hin] at ht; cases ht
        · obtain ⟨u, hu⟩ := (lineHasIn_iff y s).mp hin
          refine Or.inr (Or.inl ⟨⟨u, (eoplToLine_edge_iff x' u s).mp hu⟩, ?_⟩)
          rintro ⟨w, hw⟩
          have ht := (lineHasOut_iff y s).mpr ⟨w, (eoplToLine_edge_iff x' s w).mpr hw⟩
          rw [hout] at ht; cases ht
        · cases hs
    · change eoplVerify x' ((if (x' 0).2.2 = 0 then QueryDT.leaf s else QueryDT.leaf 0).eval x')
      rw [ite_eq_right hp0]; dsimp only [QueryDT.eval]
      exact Or.inl ⟨rfl, Or.inl hp0⟩

/-- `SOPL ≤ SinkOfLine` (`PPADS`) in depth `(2, 1)`. -/
def sopl_reduces_to_sinkOfLine (M : Nat) :
    QueryReduces 2 1 (soplQueryProblem M) (sinkOfLineProblem M) where
  queryMap := eoplToLineQuery M
  solMap := eoplLineSolMap M
  queryDepth := eoplToLineQuery_depth M
  solDepth s := fun a0 => by dsimp only [eoplLineSolMap]; split_ifs <;> trivial
  sound := fun (x' : Fin (M + 1) → EOPLAns M) (s : Fin (M + 1)) hs => by
    let y := fun q => (eoplToLineQuery M q).eval x'
    dsimp only [eoplLineSolMap, QueryDT.eval]
    by_cases hp0 : (x' 0).2.2 = 0
    · change soplVerify x' ((if (x' 0).2.2 = 0 then QueryDT.leaf s else QueryDT.leaf 0).eval x')
      rw [ite_eq_left hp0]; dsimp only [QueryDT.eval]
      change sinkOfLineVerify y s = true at hs
      by_cases hs0 : s = 0
      · subst hs0
        simp only [sinkOfLineVerify, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hs
        refine Or.inl ⟨rfl, ?_⟩
        rcases hs with hin | hout
        · obtain ⟨u, hu⟩ := (lineHasIn_iff y 0).mp hin
          exact Or.inr (Or.inl ⟨u, (eoplToLine_edge_iff x' u 0).mp hu⟩)
        · refine Or.inr (Or.inr fun ⟨w, hw⟩ => ?_)
          have ht := (lineHasOut_iff y 0).mpr ⟨w, (eoplToLine_edge_iff x' 0 w).mpr hw⟩
          rw [hout] at ht; cases ht
      · simp only [sinkOfLineVerify, hs0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
        obtain ⟨hin, hout⟩ := hs
        obtain ⟨u, hu⟩ := (lineHasIn_iff y s).mp hin
        refine Or.inr ⟨⟨u, (eoplToLine_edge_iff x' u s).mp hu⟩, fun ⟨w, hw⟩ => ?_⟩
        have ht := (lineHasOut_iff y s).mpr ⟨w, (eoplToLine_edge_iff x' s w).mpr hw⟩
        rw [hout] at ht; cases ht
    · change soplVerify x' ((if (x' 0).2.2 = 0 then QueryDT.leaf s else QueryDT.leaf 0).eval x')
      rw [ite_eq_right hp0]; dsimp only [QueryDT.eval]
      exact Or.inl ⟨rfl, Or.inl hp0⟩

private def eoplPairN (M : Nat) : Nat := (M + 1) * (M + 1) - 1

private theorem eoplPairN_succ (M : Nat) : eoplPairN M + 1 = (M + 1) * (M + 1) := by
  have hpos : 1 ≤ (M + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos M)
  dsimp only [eoplPairN]; omega

private def eoplEncode (M : Nat) (p u : Fin (M + 1)) : Fin (eoplPairN M + 1) :=
  ⟨p.val * (M + 1) + u.val, by
    rw [eoplPairN_succ]
    have hp : p.val ≤ M := Nat.lt_succ_iff.mp p.isLt
    have hu : u.val < M + 1 := u.isLt
    have hmul : p.val * (M + 1) ≤ M * (M + 1) := Nat.mul_le_mul_right (M + 1) hp
    rw [Nat.succ_mul]
    omega⟩

private def eoplDecPot (M : Nat) (w : Fin (eoplPairN M + 1)) : Fin (M + 1) :=
  ⟨w.val / (M + 1), by
    have hw : w.val < (M + 1) * (M + 1) := eoplPairN_succ M ▸ w.isLt
    exact Nat.div_lt_of_lt_mul hw⟩

private def eoplDecVert (M : Nat) (w : Fin (eoplPairN M + 1)) : Fin (M + 1) :=
  ⟨w.val % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩

private theorem eoplDecPot_encode (M : Nat) (p u : Fin (M + 1)) :
    eoplDecPot M (eoplEncode M p u) = p := by
  apply Fin.ext
  dsimp only [eoplDecPot, eoplEncode]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos M), Nat.div_eq_of_lt u.isLt, Nat.add_zero]

private theorem eoplDecVert_encode (M : Nat) (p u : Fin (M + 1)) :
    eoplDecVert M (eoplEncode M p u) = u := by
  apply Fin.ext
  dsimp only [eoplDecVert, eoplEncode]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]

private theorem eoplEncode_lt_of_pot_lt {M : Nat} {p₁ p₂ u₁ u₂ : Fin (M + 1)} (hlt : p₁ < p₂) :
    eoplEncode M p₁ u₁ < eoplEncode M p₂ u₂ := by
  change p₁.val * (M + 1) + u₁.val < p₂.val * (M + 1) + u₂.val
  have hp : p₁.val + 1 ≤ p₂.val := hlt
  have hmul : (p₁.val + 1) * (M + 1) ≤ p₂.val * (M + 1) := Nat.mul_le_mul_right (M + 1) hp
  rw [Nat.succ_mul] at hmul
  have hu₁ := u₁.isLt
  omega

private def eoplToIterQuery (M : Nat) (w : Fin (eoplPairN M + 1)) :
    QueryDT (Fin (M + 1)) (EOPLAns M) (Fin (eoplPairN M + 1)) :=
  let p := eoplDecPot M w
  let u := eoplDecVert M w
  .branch u fun au =>
    if au.2.2 = p then
      match au.2.1 with
      | none => .leaf w
      | some v =>
          .branch v fun av =>
            if av.1 = some u ∧ p < av.2.2 then .leaf (eoplEncode M av.2.2 v) else .leaf w
    else .leaf w

private def eoplToIterSol (M : Nat) (w : Fin (eoplPairN M + 1)) :
    QueryDT (Fin (M + 1)) (EOPLAns M) (Fin (M + 1)) :=
  (eoplToIterQuery M w).map fun yw => if yw = 0 then 0 else eoplDecVert M yw

private theorem eoplToIterQuery_depth (M : Nat) (w : Fin (eoplPairN M + 1)) :
    (eoplToIterQuery M w).DepthLe 2 := by
  intro au
  dsimp only [eoplToIterQuery]
  split_ifs
  · cases au.2.1 with
    | none => trivial
    | some v => intro av; dsimp only; split_ifs <;> trivial
  · trivial

private theorem eoplToIter_query_eval_ne {M : Nat} (x : Fin (M + 1) → EOPLAns M)
    (w : Fin (eoplPairN M + 1)) (hne : (eoplToIterQuery M w).eval x ≠ w) :
    ∃ v : Fin (M + 1),
      (x (eoplDecVert M w)).2.2 = eoplDecPot M w ∧
      eoplEdge x (eoplDecVert M w) v ∧
      (eoplToIterQuery M w).eval x = eoplEncode M (x v).2.2 v := by
  have hev : (eoplToIterQuery M w).eval x =
      (if (x (eoplDecVert M w)).2.2 = eoplDecPot M w then
        match (x (eoplDecVert M w)).2.1 with
        | none => QueryDT.leaf w
        | some v =>
            QueryDT.branch v fun av =>
              if av.1 = some (eoplDecVert M w) ∧ eoplDecPot M w < av.2.2 then
                QueryDT.leaf (eoplEncode M av.2.2 v)
              else QueryDT.leaf w
       else QueryDT.leaf w).eval x := rfl
  rw [hev] at hne
  by_cases hp : (x (eoplDecVert M w)).2.2 = eoplDecPot M w
  · rw [ite_eq_left hp] at hne
    cases hsu : (x (eoplDecVert M w)).2.1 with
    | none => rw [hsu] at hne; exact (hne rfl).elim
    | some v =>
        rw [hsu] at hne; dsimp only [QueryDT.eval] at hne
        by_cases hcond : (x v).1 = some (eoplDecVert M w) ∧ eoplDecPot M w < (x v).2.2
        · refine ⟨v, hp, ⟨hsu, hcond.1, hp.symm ▸ hcond.2⟩, ?_⟩
          rw [hev, ite_eq_left hp, hsu]; dsimp only [QueryDT.eval]
          rw [ite_eq_left hcond]; rfl
        · rw [ite_eq_right hcond] at hne; exact (hne rfl).elim
  · rw [ite_eq_right hp] at hne; exact (hne rfl).elim

/-- `SOPL ≤ Iter` (`PLS`) in depth `(2, 2)` on `(M + 1)²` vertices. -/
def sopl_reduces_to_iter (M : Nat) :
    QueryReduces 2 2 (soplQueryProblem M) (iterProblem (eoplPairN M)) where
  queryMap := eoplToIterQuery M
  solMap := eoplToIterSol M
  queryDepth := eoplToIterQuery_depth M
  solDepth w := QueryDT.map_depthLe _ (eoplToIterQuery_depth M w)
  sound := fun (x : Fin (M + 1) → EOPLAns M) (w : Fin (eoplPairN M + 1)) hw => by
    let y : Fin (eoplPairN M + 1) → Fin (eoplPairN M + 1) := fun q => (eoplToIterQuery M q).eval x
    have hdec : (w = 0 ∧ y 0 = 0) ∨ (w < y w ∧ y (y w) ≤ y w) :=
      of_decide_eq_true hw
    have hsol_eval : ∀ u : Fin (eoplPairN M + 1),
        (eoplToIterSol M u).eval x = if y u = 0 then 0 else eoplDecVert M (y u) := fun u => by
      dsimp only [eoplToIterSol, y]; rw [QueryDT.map_eval]
    rcases hdec with ⟨rfl, hy0⟩ | ⟨hlt, hle⟩
    · change soplVerify x ((eoplToIterSol M 0).eval x)
      rw [hsol_eval 0, ite_eq_left hy0]
      refine Or.inl ⟨rfl, ?_⟩
      by_cases hp0 : (x 0).2.2 = 0
      · right; right
        rintro ⟨v, hv⟩
        have hpot0 : eoplDecPot M 0 = 0 := Fin.ext (Nat.zero_div _)
        have hver0 : eoplDecVert M 0 = 0 := Fin.ext (Nat.zero_mod _)
        have hy_eq : y 0 = eoplEncode M (x v).2.2 v := by
          dsimp only [y, eoplToIterQuery, QueryDT.eval]
          rw [hpot0, hver0, ite_eq_left hp0, hv.1]; dsimp only [QueryDT.eval]
          have hcond : (x v).1 = some 0 ∧ (0 : Fin (M + 1)) < (x v).2.2 :=
            ⟨hv.2.1, hp0 ▸ hv.2.2⟩
          rw [ite_eq_left hcond]; rfl
        have hpos : (0 : Fin (eoplPairN M + 1)) < eoplEncode M (x v).2.2 v := by
          have hz : (0 : Fin (eoplPairN M + 1)) = eoplEncode M 0 0 :=
            Fin.ext (by simp [eoplEncode])
          rw [hz]
          exact eoplEncode_lt_of_pot_lt (hp0 ▸ hv.2.2)
        rw [hy_eq] at hy0
        rw [hy0] at hpos
        exact Nat.lt_irrefl _ hpos
      · exact Or.inl hp0
    · have hne : y w ≠ w := fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
      have hyw_ne0 : y w ≠ 0 := by
        intro hz
        rw [hz] at hlt
        exact Nat.not_lt_zero w.val hlt
      obtain ⟨v, _, hedge, hyw⟩ := eoplToIter_query_eval_ne x w hne
      have hyw' : y w = eoplEncode M (x v).2.2 v := hyw
      have hv_sink : eoplValidSink x v := by
        refine ⟨⟨eoplDecVert M w, hedge⟩, ?_⟩
        rintro ⟨z, hz⟩
        have hy_next : y (y w) = eoplEncode M (x z).2.2 z := by
          rw [hyw']
          dsimp only [y, eoplToIterQuery, QueryDT.eval]
          rw [eoplDecPot_encode, eoplDecVert_encode, ite_eq_left rfl, hz.1]
          dsimp only [QueryDT.eval]
          have hcond : (x z).1 = some v ∧ (x v).2.2 < (x z).2.2 := ⟨hz.2.1, hz.2.2⟩
          rw [ite_eq_left hcond]; rfl
        have hgt : y w < y (y w) := by
          rw [hy_next, hyw']
          exact eoplEncode_lt_of_pot_lt hz.2.2
        exact Nat.not_le_of_gt hgt hle
      change soplVerify x ((eoplToIterSol M w).eval x)
      rw [hsol_eval w, ite_eq_right hyw_ne0, hyw', eoplDecVert_encode]
      exact Or.inr hv_sink

/-- `EOPL ≤ Iter` (`PLS`) in depth `(2, 2)` on `(M + 1)²` vertices. -/
def eopl_reduces_to_iter (M : Nat) :
    QueryReduces 2 2 (eoplQueryProblem M) (iterProblem (eoplPairN M)) :=
  (eopl_reduces_to_sopl M).transPureSol (sopl_reduces_to_iter M)

/-- `EOPL ∈ PPAD^{dt}` (`eopl_in_ppad`). -/
theorem eopl_in_ppad : InPPAD eoplQueryProblem :=
  constDepthLinear_implies_polylog (D := 2) (a := 1) (b := 0) fun M =>
    ⟨by simpa using (eopl_reduces_to_endOfLine M).mono (le_refl 2) (by decide)⟩

/-- `SOPL ∈ PPADS^{dt}` (`sopl_in_ppads`). -/
theorem sopl_in_ppads : InPPADS soplQueryProblem :=
  constDepthLinear_implies_polylog (D := 2) (a := 1) (b := 0) fun M =>
    ⟨by simpa using (sopl_reduces_to_sinkOfLine M).mono (le_refl 2) (by decide)⟩

private theorem eoplPairN_polylog_bounds (M : Nat) :
    let b := 4 * (Nat.log 2 (M + 2) + 1) ^ 1
    eoplPairN M ≤ 2 ^ b ∧ 2 ≤ b := by
  dsimp only
  let logM := Nat.log 2 (M + 2) + 1
  have hlt : M + 2 < 2 ^ logM := Nat.lt_pow_succ_log_self (by decide) (M + 2)
  have hb4 : 4 ≤ 4 * logM ^ 1 := by
    rw [pow_one]; exact Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
  have hpow : eoplPairN M ≤ 2 ^ (4 * logM ^ 1) := by
    rw [pow_one]
    have h1 : (M + 1) * (M + 1) ≤ (2 ^ logM) * (2 ^ logM) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ logM) * (2 ^ logM) = 2 ^ (2 * logM) := by
      rw [← Nat.pow_add, Nat.two_mul]
    have h3 : 2 ^ (2 * logM) ≤ 2 ^ (4 * logM) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : eoplPairN M ≤ (M + 1) * (M + 1) := Nat.sub_le _ _
    omega
  exact ⟨hpow, Nat.le_trans (by decide : 2 ≤ 4) hb4⟩

/-- `SOPL ∈ PLS^{dt}` (`sopl_in_pls`). -/
theorem sopl_in_pls : InPLS soplQueryProblem := by
  refine ⟨4, 1, fun M => ?_⟩
  obtain ⟨hpow, h2⟩ := eoplPairN_polylog_bounds M
  exact ⟨eoplPairN M, hpow, ⟨(sopl_reduces_to_iter M).mono h2 h2⟩⟩

/-- `EOPL ∈ PLS^{dt}` (`eopl_in_pls`). -/
theorem eopl_in_pls : InPLS eoplQueryProblem := by
  refine ⟨4, 1, fun M => ?_⟩
  obtain ⟨hpow, h2⟩ := eoplPairN_polylog_bounds M
  exact ⟨eoplPairN M, hpow, ⟨(eopl_reduces_to_iter M).mono h2 h2⟩⟩


/-! ### Part 2C: Forward Compilers `RevRes → EOPL` (`CLS`) and `RevResT → SOPL` -/

private def revStepFwd {n : Nat} (st : RevResStep n) (slot : Nat) (x : Assignment n) : Option Nat :=
  match st.src[slot]? with
  | none => none
  | some c =>
      if c.eval x = false then
        match st with
        | .axiomAdd _ _ pre _ => if slot < pre.length then some slot else some (slot + 1)
        | .axiomRemove _ _ pre _ =>
            if slot < pre.length then some slot
            else if slot = pre.length then none
            else some (slot - 1)
        | .resSplit v _ pre _ =>
            if slot < pre.length then some slot
            else if slot = pre.length then
              if x v = false then some pre.length else some (pre.length + 1)
            else some (slot + 1)
        | .resMerge _ _ pre _ =>
            if slot < pre.length then some slot
            else if slot = pre.length ∨ slot = pre.length + 1 then some pre.length
            else some (slot - 1)
        | .clauseRewrite _ _ _ _ => some slot
        | .swapAdj _ _ pre _ =>
            if slot = pre.length then some (pre.length + 1)
            else if slot = pre.length + 1 then some pre.length
            else some slot
      else none

private def revStepExtraVars {n : Nat} (st : RevResStep n) (slot : Nat) : List (Fin n) :=
  match st with
  | .resSplit v _ pre _ => if slot = pre.length then [v] else []
  | _ => []

private def nth? {α : Type*} (l : List α) (i : Nat) : Option α := l[i]?

private def cVars {n : Nat} (c : Clause n) : List (Fin n) := dedupLits (c.map Lit.var)

private theorem cVars_eval_eq {n : Nat} (c : Clause n) {x₁ x₂ : Assignment n}
    (h : ∀ v ∈ cVars c, x₁ v = x₂ v) : c.eval x₁ = c.eval x₂ := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      have hv : x₁ lt.var = x₂ lt.var :=
        h lt.var (mem_dedupLits.mpr (List.mem_map.mpr ⟨lt, List.mem_cons_self, rfl⟩))
      have hls : Clause.eval ls x₁ = Clause.eval ls x₂ := ih fun v hv' => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hv')
        exact h l.var (mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_cons_of_mem _ hl, rfl⟩))
      simp only [Clause.eval_cons, Lit.eval, hv, hls]

private theorem cVars_length_le_clauseWidth {n : Nat} (c : Clause n) :
    (cVars c).length ≤ clauseWidth c := by
  have h1 : (cVars c).length ≤ ((dedupLits c).map Lit.var).length := by
    refine nodup_length_le_of_subset _ _ (nodup_dedupLits _) fun v hv => ?_
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hv)
    exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt, rfl⟩
  simpa [clauseWidth] using h1

private theorem revStepExtraVars_length_le {n : Nat} (st : RevResStep n) (slot : Nat) :
    (revStepExtraVars st slot).length ≤ 1 := by
  cases st with
  | resSplit v _ pre _ =>
      dsimp only [revStepExtraVars]
      split_ifs
      · exact le_refl 1
      · exact Nat.zero_le 1
  | _ => exact Nat.zero_le 1

private theorem revStepFwd_local {n : Nat} (st : RevResStep n) (slot : Nat)
    {x₁ x₂ : Assignment n}
    (h : ∀ v ∈ (match nth? st.src slot with | none => [] | some c => cVars c) ++
      revStepExtraVars st slot, x₁ v = x₂ v) :
    revStepFwd st slot x₁ = revStepFwd st slot x₂ := by
  dsimp only [revStepFwd, nth?] at h ⊢
  cases hc : st.src[slot]? with
  | none => rfl
  | some c =>
      rw [hc] at h; dsimp only at h ⊢
      have hce : c.eval x₁ = c.eval x₂ :=
        cVars_eval_eq c fun v hv => h v (List.mem_append_left _ hv)
      rw [hce]
      split_ifs
      · cases st with
        | resSplit v _ pre _ =>
            dsimp only [revStepExtraVars] at h
            by_cases hlt : slot < pre.length
            · simp [hlt]
            · by_cases heq : slot = pre.length
              · have hv : x₁ v = x₂ v := by
                  apply h v
                  apply List.mem_append_right
                  rw [ite_eq_left heq]; exact List.mem_cons_self
                simp [heq, hv]
              · simp [hlt, heq]
        | _ => rfl
      · rfl

private theorem revStepFwd_src_falsified {n : Nat} {st : RevResStep n} {slot slot' : Nat}
    {x : Assignment n} (h : revStepFwd st slot x = some slot') :
    ∃ c : Clause n, nth? st.src slot = some c ∧ c.eval x = false := by
  dsimp only [revStepFwd, nth?] at h ⊢
  cases hc : st.src[slot]? with
  | none => rw [hc] at h; cases h
  | some c =>
      rw [hc] at h; dsimp only at h
      split_ifs at h with hev
      exact ⟨c, rfl, hev⟩

private theorem nth?_append_left {α : Type*} (a b : List α) {i : Nat} (hlt : i < a.length) :
    nth? (a ++ b) i = nth? a i :=
  List.getElem?_append_left hlt

private theorem nth?_append_right {α : Type*} (a b : List α) {i : Nat} (hge : a.length ≤ i) :
    nth? (a ++ b) i = nth? b (i - a.length) :=
  List.getElem?_append_right hge

private theorem revStepFwd_imp_flip {n : Nat} {F : CNF n} {st : RevResStep n} (hv : st.Valid F)
    {slot slot' : Nat} {x : Assignment n} (h : revStepFwd st slot x = some slot') :
    revStepFwd st.flip slot' x = some slot := by
  obtain ⟨c, hc, hce⟩ := revStepFwd_src_falsified h
  dsimp only [revStepFwd, nth?] at hc h ⊢
  rw [hc] at h; dsimp only at h
  rw [ite_eq_left hce] at h
  cases st with
  | axiomAdd c_ax d pre suf =>
      dsimp only [RevResStep.src] at hc; dsimp only at h
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases hlt : slot < pre.length
      · rw [ite_eq_left hlt] at h; rcases Option.some.inj h with rfl
        have h1 : nth? (pre ++ suf) slot = nth? pre slot := nth?_append_left pre suf hlt
        have h2 : nth? (pre ++ [d] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre ([d] ++ suf) hlt
        change (match nth? (pre ++ [d] ++ suf) slot with | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ suf) slot = some c from hc]
        dsimp only; rw [ite_eq_left hce, ite_eq_left hlt]
      · rw [ite_eq_right hlt] at h; rcases Option.some.inj h with rfl
        have hge : pre.length ≤ slot := Nat.le_of_not_lt hlt
        have h1 : nth? (pre ++ suf) slot = nth? suf (slot - pre.length) :=
          nth?_append_right pre suf hge
        have h2 : nth? (pre ++ [d] ++ suf) (slot + 1) = nth? suf (slot - pre.length) := by
          rw [List.append_assoc, nth?_append_right pre ([d] ++ suf) (by omega)]
          have hsub : slot + 1 - pre.length = (slot - pre.length) + 1 := by omega
          rw [hsub]; rfl
        change (match nth? (pre ++ [d] ++ suf) (slot + 1) with | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ suf) slot = some c from hc]
        dsimp only
        rw [ite_eq_left hce, ite_eq_right (by omega : ¬ slot + 1 < pre.length),
          ite_eq_right (by omega : slot + 1 ≠ pre.length)]
        congr 1
  | axiomRemove c_ax d pre suf =>
      dsimp only [RevResStep.src] at hc; dsimp only at h
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases hlt : slot < pre.length
      · rw [ite_eq_left hlt] at h; rcases Option.some.inj h with rfl
        have h1 : nth? (pre ++ [d] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre ([d] ++ suf) hlt
        have h2 : nth? (pre ++ suf) slot = nth? pre slot := nth?_append_left pre suf hlt
        change (match nth? (pre ++ suf) slot with | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ [d] ++ suf) slot = some c from hc]
        dsimp only; rw [ite_eq_left hce, ite_eq_left hlt]
      · rw [ite_eq_right hlt] at h
        by_cases heq : slot = pre.length
        · rw [ite_eq_left heq] at h; cases h
        · rw [ite_eq_right heq] at h; rcases Option.some.inj h with rfl
          have hgt : pre.length < slot := by omega
          have h1 : nth? (pre ++ [d] ++ suf) slot = nth? suf (slot - 1 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre ([d] ++ suf) (by omega)]
            have hsub : slot - pre.length = (slot - 1 - pre.length) + 1 := by omega
            rw [hsub]; rfl
          have h2 : nth? (pre ++ suf) (slot - 1) = nth? suf (slot - 1 - pre.length) :=
            nth?_append_right pre suf (by omega)
          change (match nth? (pre ++ suf) (slot - 1) with | none => none | some c => _) = _
          rw [h2, ← h1, show nth? (pre ++ [d] ++ suf) slot = some c from hc]
          dsimp only; rw [ite_eq_left hce, ite_eq_right (by omega : ¬ slot - 1 < pre.length)]
          congr 1; omega
  | resSplit v c₀ pre suf =>
      dsimp only [RevResStep.src] at hc; dsimp only at h
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases hlt : slot < pre.length
      · rw [ite_eq_left hlt] at h; rcases Option.some.inj h with rfl
        have h1 : nth? (pre ++ [c₀] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre ([c₀] ++ suf) hlt
        have h2 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre _ hlt
        change (match nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot with
          | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ [c₀] ++ suf) slot = some c from hc]
        dsimp only; rw [ite_eq_left hce, ite_eq_left hlt]
      · rw [ite_eq_right hlt] at h
        by_cases heq : slot = pre.length
        · subst heq; rw [ite_eq_left rfl] at h
          have hc_eq : c = c₀ := by
            have h1 : nth? (pre ++ [c₀] ++ suf) pre.length = some c₀ := by
              rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
            exact Option.some.inj (hc.symm.trans h1)
          subst hc_eq
          by_cases hxv : x v = false
          · rw [ite_eq_left hxv] at h; rcases Option.some.inj h with rfl
            have h2 : nth? (pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf) pre.length =
                some (⟨v, true⟩ :: c) := by
              rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
            have hevT : Clause.eval (⟨v, true⟩ :: c) x = false := by
              simp [Clause.eval_cons, Lit.eval, hxv, hce]
            change (match nth? (pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf) pre.length with
              | none => none | some c => _) = _
            rw [h2]; dsimp only
            rw [ite_eq_left hevT, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Or.inl rfl)]
          · rw [ite_eq_right hxv] at h; rcases Option.some.inj h with rfl
            have hxvT : x v = true := Bool.eq_true_of_not_eq_false hxv
            have h2 : nth? (pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf) (pre.length + 1) =
                some (⟨v, false⟩ :: c) := by
              rw [List.append_assoc, nth?_append_right pre _ (Nat.le_succ _),
                show pre.length + 1 - pre.length = 1 by omega]; rfl
            have hevF : Clause.eval (⟨v, false⟩ :: c) x = false := by
              simp [Clause.eval_cons, Lit.eval, hxvT, hce]
            change (match nth? (pre ++ [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] ++ suf) (pre.length + 1) with
              | none => none | some c => _) = _
            rw [h2]; dsimp only
            rw [ite_eq_left hevF, ite_eq_right (by omega : ¬ pre.length + 1 < pre.length),
              ite_eq_left (Or.inr rfl)]
        · rw [ite_eq_right heq] at h; rcases Option.some.inj h with rfl
          have hgt : pre.length < slot := by omega
          have h1 : nth? (pre ++ [c₀] ++ suf) slot = nth? suf (slot - 1 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot - pre.length = (slot - 1 - pre.length) + 1 := by omega
            rw [hsub]; rfl
          have h2 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) (slot + 1) =
              nth? suf (slot - 1 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot + 1 - pre.length = (slot - 1 - pre.length) + 2 := by omega
            rw [hsub]; rfl
          change (match nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) (slot + 1) with
            | none => none | some c => _) = _
          rw [h2, ← h1, show nth? (pre ++ [c₀] ++ suf) slot = some c from hc]
          dsimp only
          rw [ite_eq_left hce, ite_eq_right (by omega : ¬ slot + 1 < pre.length),
            ite_eq_right (by omega : ¬ (slot + 1 = pre.length ∨ slot + 1 = pre.length + 1))]
          congr 1
  | resMerge v c₀ pre suf =>
      dsimp only [RevResStep.src] at hc; dsimp only at h
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases hlt : slot < pre.length
      · rw [ite_eq_left hlt] at h; rcases Option.some.inj h with rfl
        have h1 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre _ hlt
        have h2 : nth? (pre ++ [c₀] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre _ hlt
        change (match nth? (pre ++ [c₀] ++ suf) slot with | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot = some c from hc]
        dsimp only; rw [ite_eq_left hce, ite_eq_left hlt]
      · rw [ite_eq_right hlt] at h
        by_cases hmid : slot = pre.length ∨ slot = pre.length + 1
        · rw [ite_eq_left hmid] at h; rcases Option.some.inj h with rfl
          have h2 : nth? (pre ++ [c₀] ++ suf) pre.length = some c₀ := by
            rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
          rcases hmid with rfl | rfl
          · have hcT : c = ⟨v, true⟩ :: c₀ := by
              have h1 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) pre.length =
                  some (⟨v, true⟩ :: c₀) := by
                rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
              exact Option.some.inj (hc.symm.trans h1)
            subst hcT
            simp only [Clause.eval_cons, Lit.eval, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              Bool.not_eq_true] at hce
            change (match nth? (pre ++ [c₀] ++ suf) pre.length with | none => none | some c => _) = _
            rw [h2]; dsimp only
            rw [ite_eq_left hce.2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left hce.1]
          · have hcF : c = ⟨v, false⟩ :: c₀ := by
              have h1 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) (pre.length + 1) =
                  some (⟨v, false⟩ :: c₀) := by
                rw [List.append_assoc, nth?_append_right pre _ (Nat.le_succ _),
                  show pre.length + 1 - pre.length = 1 by omega]; rfl
              exact Option.some.inj (hc.symm.trans h1)
            subst hcF
            simp only [Clause.eval_cons, Lit.eval, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              Bool.not_eq_false] at hce
            change (match nth? (pre ++ [c₀] ++ suf) pre.length with | none => none | some c => _) = _
            rw [h2]; dsimp only
            rw [ite_eq_left hce.2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
              ite_eq_right (by rw [hce.1]; decide)]
        · rw [ite_eq_right hmid] at h; rcases Option.some.inj h with rfl
          have hgt : pre.length + 1 < slot := by omega
          have h1 : nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot =
              nth? suf (slot - 2 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot - pre.length = (slot - 2 - pre.length) + 2 := by omega
            rw [hsub]; rfl
          have h2 : nth? (pre ++ [c₀] ++ suf) (slot - 1) = nth? suf (slot - 2 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot - 1 - pre.length = (slot - 2 - pre.length) + 1 := by omega
            rw [hsub]; rfl
          change (match nth? (pre ++ [c₀] ++ suf) (slot - 1) with | none => none | some c => _) = _
          rw [h2, ← h1, show nth? (pre ++ [⟨v, true⟩ :: c₀, ⟨v, false⟩ :: c₀] ++ suf) slot = some c from hc]
          dsimp only
          rw [ite_eq_left hce, ite_eq_right (by omega : ¬ slot - 1 < pre.length),
            ite_eq_right (by omega : slot - 1 ≠ pre.length)]
          congr 1; omega
  | clauseRewrite c₁ c₂ pre suf =>
      dsimp only at h; rcases Option.some.inj h with rfl
      dsimp only [RevResStep.src] at hc
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases hlt : slot < pre.length
      · have h1 : nth? (pre ++ [c₁] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre _ hlt
        have h2 : nth? (pre ++ [c₂] ++ suf) slot = nth? pre slot := by
          rw [List.append_assoc]; exact nth?_append_left pre _ hlt
        change (match nth? (pre ++ [c₂] ++ suf) slot with | none => none | some c => _) = _
        rw [h2, ← h1, show nth? (pre ++ [c₁] ++ suf) slot = some c from hc]
        dsimp only; rw [ite_eq_left hce]
      · by_cases heq : slot = pre.length
        · subst heq
          have hc1 : c = c₁ := by
            have h1 : nth? (pre ++ [c₁] ++ suf) pre.length = some c₁ := by
              rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
            exact Option.some.inj (hc.symm.trans h1)
          subst hc1
          have h2 : nth? (pre ++ [c₂] ++ suf) pre.length = some c₂ := by
            rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
          have hev2 : c₂.eval x = false := (clause_eval_eq_of_mem_iff hv x).symm.trans hce
          change (match nth? (pre ++ [c₂] ++ suf) pre.length with | none => none | some c => _) = _
          rw [h2]; dsimp only; rw [ite_eq_left hev2]
        · have h1 : nth? (pre ++ [c₁] ++ suf) slot = nth? suf (slot - 1 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot - pre.length = (slot - 1 - pre.length) + 1 := by omega
            rw [hsub]; rfl
          have h2 : nth? (pre ++ [c₂] ++ suf) slot = nth? suf (slot - 1 - pre.length) := by
            rw [List.append_assoc, nth?_append_right pre _ (by omega)]
            have hsub : slot - pre.length = (slot - 1 - pre.length) + 1 := by omega
            rw [hsub]; rfl
          change (match nth? (pre ++ [c₂] ++ suf) slot with | none => none | some c => _) = _
          rw [h2, ← h1, show nth? (pre ++ [c₁] ++ suf) slot = some c from hc]
          dsimp only; rw [ite_eq_left hce]
  | swapAdj c₁ c₂ pre suf =>
      dsimp only [RevResStep.src] at hc; dsimp only at h
      dsimp only [RevResStep.flip, RevResStep.src]
      by_cases h1 : slot = pre.length
      · subst h1; rw [ite_eq_left rfl] at h; rcases Option.some.inj h with rfl
        have hc1 : c = c₁ := by
          have ha : nth? (pre ++ [c₁, c₂] ++ suf) pre.length = some c₁ := by
            rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
          exact Option.some.inj (hc.symm.trans ha)
        subst hc1
        have hb : nth? (pre ++ [c₂, c] ++ suf) (pre.length + 1) = some c := by
          rw [List.append_assoc, nth?_append_right pre _ (Nat.le_succ _),
            show pre.length + 1 - pre.length = 1 by omega]; rfl
        change (match nth? (pre ++ [c₂, c] ++ suf) (pre.length + 1) with | none => none | some c => _) = _
        rw [hb]; dsimp only
        rw [ite_eq_left hce, ite_eq_right (by omega : pre.length + 1 ≠ pre.length), ite_eq_left rfl]
      · rw [ite_eq_right h1] at h
        by_cases h2 : slot = pre.length + 1
        · subst h2; rw [ite_eq_left rfl] at h; rcases Option.some.inj h with rfl
          have hc2 : c = c₂ := by
            have ha : nth? (pre ++ [c₁, c₂] ++ suf) (pre.length + 1) = some c₂ := by
              rw [List.append_assoc, nth?_append_right pre _ (Nat.le_succ _),
                show pre.length + 1 - pre.length = 1 by omega]; rfl
            exact Option.some.inj (hc.symm.trans ha)
          subst hc2
          have hb : nth? (pre ++ [c, c₁] ++ suf) pre.length = some c := by
            rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
          change (match nth? (pre ++ [c, c₁] ++ suf) pre.length with | none => none | some c => _) = _
          rw [hb]; dsimp only; rw [ite_eq_left hce, ite_eq_left rfl]
        · rw [ite_eq_right h2] at h; rcases Option.some.inj h with rfl
          have hsame : nth? (pre ++ [c₂, c₁] ++ suf) slot = nth? (pre ++ [c₁, c₂] ++ suf) slot := by
            by_cases hlt : slot < pre.length
            · rw [List.append_assoc, nth?_append_left pre _ hlt,
                List.append_assoc, nth?_append_left pre _ hlt]
            · rw [List.append_assoc, nth?_append_right pre _ (by omega),
                List.append_assoc, nth?_append_right pre _ (by omega)]
              have hsub : slot - pre.length = (slot - 2 - pre.length) + 2 := by omega
              rw [hsub]; rfl
          change (match nth? (pre ++ [c₂, c₁] ++ suf) slot with | none => none | some c => _) = _
          rw [hsame, show nth? (pre ++ [c₁, c₂] ++ suf) slot = some c from hc]
          dsimp only; rw [ite_eq_left hce, ite_eq_right h1, ite_eq_right h2]

private theorem revStepFwd_iff_flip {n : Nat} {F : CNF n} {st : RevResStep n} (hv : st.Valid F)
    (slot slot' : Nat) (x : Assignment n) :
    revStepFwd st slot x = some slot' ↔ revStepFwd st.flip slot' x = some slot :=
  ⟨revStepFwd_imp_flip hv, fun h => by
    have h' := revStepFwd_imp_flip (RevResStep.flip_valid.mpr hv) h
    rwa [RevResStep.flip_flip] at h'⟩

private def revStepAxiomIfDead {n : Nat} (st : RevResStep n) (slot : Nat) : Option (Clause n) :=
  match st with
  | .axiomRemove c _ pre _ => if slot = pre.length then some c else none
  | _ => none

private theorem revStepFwd_none_of_falsified {n : Nat} {F : CNF n} {st : RevResStep n}
    (hv : st.Valid F) {slot : Nat} {c : Clause n} {x : Assignment n}
    (hc : nth? st.src slot = some c) (hce : c.eval x = false) (hnone : revStepFwd st slot x = none) :
    ∃ c_ax : Clause n, revStepAxiomIfDead st slot = some c_ax ∧ c_ax ∈ F ∧ c_ax.eval x = false := by
  dsimp only [revStepFwd, nth?] at hc hnone
  rw [hc] at hnone; dsimp only at hnone
  rw [ite_eq_left hce] at hnone
  cases st with
  | axiomRemove c_ax d pre suf =>
      dsimp only at hnone
      by_cases hlt : slot < pre.length
      · rw [ite_eq_left hlt] at hnone; cases hnone
      · rw [ite_eq_right hlt] at hnone
        by_cases heq : slot = pre.length
        · subst heq
          have hcd : c = d := by
            have h1 : nth? (pre ++ [d] ++ suf) pre.length = some d := by
              rw [List.append_assoc, nth?_append_right pre _ (le_refl _), Nat.sub_self]; rfl
            exact Option.some.inj (hc.symm.trans h1)
          subst hcd
          have haxF : c_ax.eval x = false := by
            cases hce_ax : c_ax.eval x with
            | false => rfl
            | true =>
                have hdt := clause_eval_true_of_subset hv.2 hce_ax
                rw [hdt] at hce; cases hce
          exact ⟨c_ax, ite_eq_left rfl, hv.1, haxF⟩
        · rw [ite_eq_right heq] at hnone; cases hnone
  | axiomAdd _ _ pre _ => dsimp only at hnone; split_ifs at hnone
  | resSplit v _ pre _ => dsimp only at hnone; split_ifs at hnone
  | resMerge _ _ pre _ => dsimp only at hnone; split_ifs at hnone
  | clauseRewrite _ _ _ _ => dsimp only at hnone; cases hnone
  | swapAdj _ _ pre _ => dsimp only at hnone; split_ifs at hnone

private def revChainState {n : Nat} :
    List (Clause n) → List (RevResStep n) → Nat → List (Clause n)
  | S₀, [], _ => S₀
  | S₀, _, 0 => S₀
  | _, st :: rest, k + 1 => revChainState st.dst rest k

private theorem revChainState_zero {n : Nat} (S₀ : List (Clause n)) (steps : List (RevResStep n)) :
    revChainState S₀ steps 0 = S₀ := by
  cases steps <;> rfl

private theorem revChainState_end {n : Nat} {F : CNF n} {S_end : List (Clause n)}
    (steps : List (RevResStep n)) :
    ∀ {S₀ : List (Clause n)},
      revResChainValid F S₀ steps S_end → revChainState S₀ steps steps.length = S_end := by
  induction steps with
  | nil => intro S₀ h; exact h
  | cons st rest ih =>
      intro S₀ ⟨_, _, hrest⟩
      exact ih hrest

private theorem revChainState_step {n : Nat} {F : CNF n} {S_end : List (Clause n)}
    (steps : List (RevResStep n)) :
    ∀ {S₀ : List (Clause n)},
      revResChainValid F S₀ steps S_end →
      ∀ (k : Nat) (hk : k < steps.length),
        (steps[k]'hk).Valid F ∧
        (steps[k]'hk).src = revChainState S₀ steps k ∧
        (steps[k]'hk).dst = revChainState S₀ steps (k + 1) := by
  induction steps with
  | nil => intro _ _ _ hk; exact (Nat.not_lt_zero _ hk).elim
  | cons st rest ih =>
      intro S₀ ⟨hv, hsrc, hrest⟩ k hk
      cases k with
      | zero =>
          refine ⟨hv, hsrc, ?_⟩
          cases rest with
          | nil => rfl
          | cons _ _ => rfl
      | succ k' =>
          exact ih hrest k' (Nat.lt_of_succ_lt_succ hk)

private theorem revChainState_width_le {n : Nat} {F : CNF n} {w : Nat} :
    ∀ {S₀ S_end : List (Clause n)} {steps : List (RevResStep n)},
      revResChainValid F S₀ steps S_end →
      (∀ c ∈ S₀, clauseWidth c ≤ w) →
      (∀ st ∈ steps, st.activeWidth ≤ w) →
      ∀ (k : Nat) (c : Clause n), c ∈ revChainState S₀ steps k → clauseWidth c ≤ w
  | _, _, [], _, h0, _, _, c, hc => h0 c hc
  | _, _, _ :: _, _, h0, _, 0, c, hc => h0 c hc
  | S₀, S_end, st :: rest, ⟨hv, hsrc, hrest⟩, h0, hw, k + 1, c, hc => by
      have hdst : ∀ d ∈ st.dst, clauseWidth d ≤ w := by
        have hstw : st.activeWidth ≤ w := hw st List.mem_cons_self
        intro d hd
        cases st with
        | axiomAdd _ d₀ pre suf =>
            simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hd
            rcases hd with (hp | rfl) | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ hp)
            · exact Nat.le_trans (Nat.le_max_right _ _) hstw
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
        | axiomRemove _ _ pre suf =>
            rcases List.mem_append.mp hd with hp | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
        | resSplit v c₀ pre suf =>
            simp only [RevResStep.dst, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hd
            rcases hd with (hp | (rfl | rfl)) | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hstw
            · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hstw
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
        | resMerge v c₀ pre suf =>
            simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hd
            rcases hd with (hp | rfl) | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact Nat.le_trans (Nat.le_max_left _ _) hstw
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
        | clauseRewrite c₁ c₂ pre suf =>
            simp only [RevResStep.dst, List.mem_append, List.mem_singleton] at hd
            rcases hd with (hp | rfl) | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact Nat.le_trans (Nat.le_max_right _ _) hstw
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
        | swapAdj c₁ c₂ pre suf =>
            simp only [RevResStep.dst, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hd
            rcases hd with (hp | (rfl | rfl)) | hs
            · exact h0 d (hsrc ▸ List.mem_append_left _ (List.mem_append_left _ hp))
            · exact h0 d (hsrc ▸ List.mem_append_left _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact h0 d (hsrc ▸ List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self))
            · exact h0 d (hsrc ▸ List.mem_append_right _ hs)
      exact revChainState_width_le hrest hdst (fun s hs => hw s (List.mem_cons_of_mem _ hs)) k c hc

private def revResWidthBound {n : Nat} (rsteps : List (RevResStep n)) : Nat :=
  1 + rsteps.foldl (fun m st => max m (max st.src.length st.dst.length)) 1

private theorem revResWidthBound_pos {n : Nat} (rsteps : List (RevResStep n)) :
    1 < revResWidthBound rsteps := by
  have hge : ∀ (ss : List (RevResStep n)) (init : Nat),
      init ≤ ss.foldl (fun m st => max m (max st.src.length st.dst.length)) init := by
    intro ss
    induction ss with
    | nil => intro init; exact le_refl _
    | cons s rs ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have h1 := hge rsteps 1
  dsimp only [revResWidthBound]; omega

private theorem revStep_len_lt_widthBound {n : Nat} {rsteps : List (RevResStep n)}
    {st : RevResStep n} (hst : st ∈ rsteps) :
    st.src.length < revResWidthBound rsteps ∧ st.dst.length < revResWidthBound rsteps := by
  have hle : ∀ (ss : List (RevResStep n)) (init : Nat),
      (∀ s ∈ ss, max s.src.length s.dst.length ≤
        ss.foldl (fun m d => max m (max d.src.length d.dst.length)) init) ∧
      init ≤ ss.foldl (fun m d => max m (max d.src.length d.dst.length)) init := by
    intro ss
    induction ss with
    | nil => intro init; exact ⟨fun _ h => (List.not_mem_nil h).elim, le_refl _⟩
    | cons d ds ih =>
        intro init
        obtain ⟨ih1, ih2⟩ := ih (max init (max d.src.length d.dst.length))
        refine ⟨fun s hs => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) ih2
        · exact ih1 s hmem
  have h := (hle rsteps 1).1 st hst
  dsimp only [revResWidthBound]
  omega

/-- **Forward Compilation `RevRes → EOPL` (`revRes_to_eopl`):** every `RevResProof F` of width `w`
and size `S` compiles into a black-box decision-tree reduction from `cnfSearchProb F hunsat` to
`eoplQueryProblem M` of query depth `≤ w + 2` and solution depth `0` (with vertex count
`M + 1 = (S + 1) * W`). -/
theorem revRes_to_eopl {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) (π : RevResProof F) :
    ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat) (eoplQueryProblem M)) := by
  let rsteps : List (RevResStep n) := π.steps.reverse.map RevResStep.flip
  have hchain : revResChainValid F [[]] rsteps [] := revResChainValid_reverse_flip π.valid
  have hne : rsteps ≠ [] := by
    intro hnil
    rw [hnil] at hchain
    cases hchain
  have hLpos : 0 < rsteps.length := List.length_pos_of_ne_nil hne
  have hwidth_r : ∀ st ∈ rsteps, st.activeWidth ≤ π.width := by
    intro st hst
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hst
    rw [RevResStep.flip_activeWidth]
    exact activeWidth_le_revResStepsWidth (List.mem_reverse.mp horig)
  let L := rsteps.length
  let W := revResWidthBound rsteps
  have hWpos : 0 < W := Nat.lt_trans Nat.zero_lt_one (revResWidthBound_pos rsteps)
  have htotPos : 0 < (L + 1) * W := Nat.mul_pos (Nat.succ_pos L) hWpos
  let M := (L + 1) * W - 1
  have hMsucc : M + 1 = (L + 1) * W := by dsimp only [M]; omega
  let enc : (k : Nat) → k < L + 1 → (s : Nat) → s < W → Fin (M + 1) := fun k hk s hs =>
    ⟨k * W + s, by
      rw [hMsucc]
      have hk' : k ≤ L := Nat.lt_succ_iff.mp hk
      have hm : k * W ≤ L * W := Nat.mul_le_mul_right W hk'
      rw [Nat.succ_mul]; omega⟩
  have hdecK : ∀ (k : Nat) (hk : k < L + 1) (s : Nat) (hs : s < W), (enc k hk s hs).val / W = k := by
    intro k hk s hs
    dsimp only [enc]
    rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hdecS : ∀ (k : Nat) (hk : k < L + 1) (s : Nat) (hs : s < W), (enc k hk s hs).val % W = s := by
    intro k hk s hs
    dsimp only [enc]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hpotLt : ∀ k : Nat, k < L + 1 → k < M + 1 := fun k hk => by
    rw [hMsucc]
    have h1 : k + 1 ≤ L + 1 := hk
    have h2 : (L + 1) * 1 ≤ (L + 1) * W := Nat.mul_le_mul_left _ (Nat.le_of_lt (revResWidthBound_pos rsteps))
    omega
  let simOracle : Assignment n → Fin (M + 1) → EOPLAns M := fun x w =>
    let k := w.val / W
    let slot := w.val % W
    have hk : k < L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hMsucc]; exact w.isLt)
    let predOpt : Option (Fin (M + 1)) :=
      if hk0 : 0 < k then
        let hkprev : k - 1 < L := by omega
        match revStepFwd (rsteps[k - 1]'hkprev).flip slot x with
        | none => none
        | some s' =>
            if hs' : s' < W then some (enc (k - 1) (by omega) s' hs') else none
      else none
    let succOpt : Option (Fin (M + 1)) :=
      if hkL : k < L then
        match revStepFwd (rsteps[k]'hkL) slot x with
        | none => none
        | some s' =>
            if hs' : s' < W then some (enc (k + 1) (by omega) s' hs') else none
      else none
    (predOpt, succOpt, ⟨k, hpotLt k hk⟩)
  let queryVars : Fin (M + 1) → List (Fin n) := fun w =>
    let k := w.val / W
    let slot := w.val % W
    let base := match nth? (revChainState [[]] rsteps k) slot with
      | none => []
      | some c => cVars c
    let eb := if hk0 : 0 < k then
        if hkprev : k - 1 < L then revStepExtraVars (rsteps[k - 1]'hkprev).flip slot else []
      else []
    let ef := if hkL : k < L then revStepExtraVars (rsteps[k]'hkL) slot else []
    base ++ eb ++ ef
  have hqvars_len : ∀ w : Fin (M + 1), (queryVars w).length ≤ π.width + 2 := by
    intro w
    dsimp only [queryVars]
    let k := w.val / W
    let slot := w.val % W
    have hbase : (match nth? (revChainState [[]] rsteps k) slot with
        | none => []
        | some c => cVars c).length ≤ π.width := by
      cases hc : nth? (revChainState [[]] rsteps k) slot with
      | none => exact Nat.zero_le _
      | some c =>
          have hmem : c ∈ revChainState [[]] rsteps k := List.mem_of_getElem? hc
          have hcw : clauseWidth c ≤ π.width :=
            revChainState_width_le hchain
              (fun d hd => by rcases List.mem_singleton.mp hd with rfl; exact Nat.zero_le _)
              hwidth_r k c hmem
          exact Nat.le_trans (cVars_length_le_clauseWidth c) hcw
    have heb : (if hk0 : 0 < k then
        if hkprev : k - 1 < L then revStepExtraVars (rsteps[k - 1]'hkprev).flip slot else []
      else []).length ≤ 1 := by
      split_ifs
      · exact revStepExtraVars_length_le _ _
      · exact Nat.zero_le 1
      · exact Nat.zero_le 1
    have hef : (if hkL : k < L then revStepExtraVars (rsteps[k]'hkL) slot else []).length ≤ 1 := by
      split_ifs
      · exact revStepExtraVars_length_le _ _
      · exact Nat.zero_le 1
    have htot := Nat.add_le_add (Nat.add_le_add hbase heb) hef
    rw [List.length_append, List.length_append]
    exact htot
  have hsim_local : ∀ (w : Fin (M + 1)) (x₁ x₂ : Assignment n),
      (∀ v ∈ queryVars w, x₁ v = x₂ v) → simOracle x₁ w = simOracle x₂ w := by
    intro w x₁ x₂ h
    let k := w.val / W
    let slot := w.val % W
    have hk : k < L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hMsucc]; exact w.isLt)
    dsimp only [simOracle]
    have hpred : (if hk0 : 0 < k then
        let hkprev : k - 1 < L := by omega
        match revStepFwd (rsteps[k - 1]'hkprev).flip slot x₁ with
        | none => none
        | some s' => if hs' : s' < W then some (enc (k - 1) (by omega) s' hs') else none
      else none) =
      (if hk0 : 0 < k then
        let hkprev : k - 1 < L := by omega
        match revStepFwd (rsteps[k - 1]'hkprev).flip slot x₂ with
        | none => none
        | some s' => if hs' : s' < W then some (enc (k - 1) (by omega) s' hs') else none
      else none) := by
      split_ifs with hk0
      · have hkprev : k - 1 < L := by omega
        have hstep := revChainState_step rsteps hchain (k - 1) hkprev
        have hsrc_eq : (rsteps[k - 1]'hkprev).flip.src = revChainState [[]] rsteps k := by
          rw [RevResStep.flip_src, hstep.2.2]
          have : k - 1 + 1 = k := by omega
          rw [this]
        have heq := revStepFwd_local (rsteps[k - 1]'hkprev).flip slot (x₁ := x₁) (x₂ := x₂) fun v hv => by
          apply h v
          dsimp only [queryVars]
          rw [hsrc_eq] at hv
          rcases List.mem_append.mp hv with hb | he
          · exact List.mem_append_left _ (List.mem_append_left _ hb)
          · apply List.mem_append_left; apply List.mem_append_right
            rw [dite_eq_left hk0, dite_eq_left hkprev]; exact he
        simp only [heq]
      · rfl
    have hsucc : (if hkL : k < L then
        match revStepFwd (rsteps[k]'hkL) slot x₁ with
        | none => none
        | some s' => if hs' : s' < W then some (enc (k + 1) (by omega) s' hs') else none
      else none) =
      (if hkL : k < L then
        match revStepFwd (rsteps[k]'hkL) slot x₂ with
        | none => none
        | some s' => if hs' : s' < W then some (enc (k + 1) (by omega) s' hs') else none
      else none) := by
      split_ifs with hkL
      · have hstep := revChainState_step rsteps hchain k hkL
        have hsrc_eq : (rsteps[k]'hkL).src = revChainState [[]] rsteps k := hstep.2.1
        have heq := revStepFwd_local (rsteps[k]'hkL) slot (x₁ := x₁) (x₂ := x₂) fun v hv => by
          apply h v
          dsimp only [queryVars]
          rw [hsrc_eq] at hv
          rcases List.mem_append.mp hv with hb | he
          · exact List.mem_append_left _ (List.mem_append_left _ hb)
          · apply List.mem_append_right
            rw [dite_eq_left hkL]; exact he
        rw [heq]
      · rfl
    exact Prod.ext hpred (Prod.ext hsucc rfl)
  have hFne : 0 < F.length := by
    by_cases h0 : F.length = 0
    · exfalso
      have hFn : F = [] := List.eq_nil_of_length_eq_zero h0
      have hu := hunsat (fun _ => false)
      rw [hFn] at hu; cases hu
    · omega
  let solIdxOfClause : Clause n → Fin F.length := fun c =>
    if hc : c ∈ F then
      ⟨F.findIdx (fun y => decide (y = c)),
       List.findIdx_lt_length_of_exists ⟨c, hc, decide_eq_true rfl⟩⟩
    else ⟨0, hFne⟩
  have hsolIdx_spec : ∀ {c : Clause n} (hc : c ∈ F), F[(solIdxOfClause c).val]'(solIdxOfClause c).isLt = c := by
    intro c hc
    simp only [solIdxOfClause, dite_eq_left hc]
    exact of_decide_eq_true
      (List.findIdx_getElem (xs := F) (p := fun y => decide (y = c))
        (w := List.findIdx_lt_length_of_exists ⟨c, hc, decide_eq_true rfl⟩))
  let solOfVert : Fin (M + 1) → Fin F.length := fun w =>
    let k := w.val / W
    let slot := w.val % W
    match if hkL : k < L then revStepAxiomIfDead (rsteps[k]'hkL) slot else none with
    | some c => solIdxOfClause c
    | none =>
        match if hk0 : 0 < k then
            if hkprev : k - 1 < L then revStepAxiomIfDead (rsteps[k - 1]'hkprev).flip slot else none
          else none with
        | some c => solIdxOfClause c
        | none => ⟨0, hFne⟩
  have hedge_fwd : ∀ (x : Assignment n) (u v : Fin (M + 1)),
      eoplEdge (simOracle x) u v ↔
        ∃ (hkL : u.val / W < L),
          v.val / W = u.val / W + 1 ∧
          revStepFwd (rsteps[u.val / W]'hkL) (u.val % W) x = some (v.val % W) := by
    intro x u v
    constructor
    · rintro ⟨hsu, _, _⟩
      dsimp only [simOracle] at hsu
      split_ifs at hsu with hkL
      cases hfwd : revStepFwd (rsteps[u.val / W]'hkL) (u.val % W) x with
      | none => rw [hfwd] at hsu; cases hsu
      | some s' =>
          rw [hfwd] at hsu; dsimp only at hsu
          split_ifs at hsu with hs'
          rcases Option.some.inj hsu with rfl
          exact ⟨hkL, hdecK _ (Nat.succ_lt_succ hkL) _ hs',
            by rw [hdecS _ (Nat.succ_lt_succ hkL) _ hs']; exact hfwd⟩
    · rintro ⟨hkL, hvk, hfwd⟩
      have hstep := revChainState_step rsteps hchain (u.val / W) hkL
      have hflip := (revStepFwd_iff_flip hstep.1 (u.val % W) (v.val % W) x).mp hfwd
      obtain ⟨_, hs'_get, _⟩ := revStepFwd_src_falsified hflip
      have hs'_lt : v.val % W < W := by
        have hlt_dst : v.val % W < (rsteps[u.val / W]'hkL).dst.length := by
          rw [← RevResStep.flip_src]; exact (List.getElem?_eq_some_iff.mp hs'_get).1
        exact Nat.lt_trans hlt_dst (revStep_len_lt_widthBound (List.getElem_mem hkL)).2
      have hsu_lt : u.val % W < W := Nat.mod_lt _ hWpos
      have hv_eq : enc (u.val / W + 1) (by omega) (v.val % W) hs'_lt = v := by
        apply Fin.ext; dsimp only [enc]; rw [← hvk]
        have hdm := Nat.div_add_mod v.val W
        rw [Nat.mul_comm] at hdm; exact hdm
      have hu_eq : enc (u.val / W) (by omega) (u.val % W) hsu_lt = u := by
        apply Fin.ext; dsimp only [enc]
        have hdm := Nat.div_add_mod u.val W
        rw [Nat.mul_comm] at hdm; exact hdm
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [simOracle]
        rw [dite_eq_left hkL, hfwd]; dsimp only
        rw [dite_eq_left hs'_lt, hv_eq]
      · dsimp only [simOracle]
        have hvk0 : 0 < v.val / W := by rw [hvk]; exact Nat.succ_pos _
        rw [dite_eq_left hvk0]
        have heq_idx : v.val / W - 1 = u.val / W := by omega
        have hfl' : revStepFwd (rsteps[v.val / W - 1]'(by omega)).flip (v.val % W) x =
            some (u.val % W) := by
          simpa [heq_idx] using hflip
        rw [hfl']; dsimp only
        rw [dite_eq_left hsu_lt]
        congr 1
        apply Fin.ext; dsimp only [enc]; rw [heq_idx]
        have hdm := Nat.div_add_mod u.val W
        rw [Nat.mul_comm] at hdm; exact hdm
      · dsimp only [simOracle]; change u.val / W < v.val / W; omega
  refine ⟨M, ⟨{
    queryMap := fun w => evalListDT (queryVars w) (fun _ => false) (fun x => simOracle x w)
    solMap := fun w => .leaf (solOfVert w)
    queryDepth := fun w => QueryDT.depthLe_mono (hqvars_len w) (evalListDT_depthLe _ _ _)
    solDepth := fun _ => trivial
    sound := fun (x : Assignment n) (w : Fin (M + 1)) hw => by
      have hsim_eq : (fun q => (evalListDT (queryVars q) (fun _ => false)
          (fun y => simOracle y q)).eval x) = simOracle x := by
        funext q
        exact evalListDT_eval_of_local (queryVars q) (fun y => simOracle y q) (hsim_local q) x
      change eoplVerify (fun q => (evalListDT (queryVars q) (fun _ => false)
          (fun y => simOracle y q)).eval x) w at hw
      rw [hsim_eq] at hw
      change (F[(solOfVert w).val]'(solOfVert w).isLt).eval x = false
      have hdead_fwd : ∀ (hkL : w.val / W < L) (c : Clause n),
          nth? (rsteps[w.val / W]'hkL).src (w.val % W) = some c → c.eval x = false →
          ¬ (∃ z, eoplEdge (simOracle x) w z) →
          (F[(solOfVert w).val]'(solOfVert w).isLt).eval x = false := by
        intro hkL c hc hce hno
        have hstep := revChainState_step rsteps hchain (w.val / W) hkL
        have hnone : revStepFwd (rsteps[w.val / W]'hkL) (w.val % W) x = none := by
          cases hf : revStepFwd (rsteps[w.val / W]'hkL) (w.val % W) x with
          | none => rfl
          | some s' =>
              exfalso
              have hfl := (revStepFwd_iff_flip hstep.1 (w.val % W) s' x).mp hf
              obtain ⟨_, hs'_get, _⟩ := revStepFwd_src_falsified hfl
              have hs'_lt : s' < W := by
                have hlt_dst : s' < (rsteps[w.val / W]'hkL).dst.length := by
                  rw [← RevResStep.flip_src]; exact (List.getElem?_eq_some_iff.mp hs'_get).1
                exact Nat.lt_trans hlt_dst (revStep_len_lt_widthBound (List.getElem_mem hkL)).2
              have hzk : w.val / W + 1 < L + 1 := Nat.succ_lt_succ hkL
              let z := enc (w.val / W + 1) hzk s' hs'_lt
              have hz : eoplEdge (simOracle x) w z :=
                (hedge_fwd x w z).mpr ⟨hkL, hdecK _ hzk _ hs'_lt,
                  by rw [hdecS _ hzk _ hs'_lt]; exact hf⟩
              exact hno ⟨z, hz⟩
        obtain ⟨c_ax, hax, hc_in, hc_ev⟩ := revStepFwd_none_of_falsified hstep.1 hc hce hnone
        have hsol_eq : solOfVert w = solIdxOfClause c_ax := by
          dsimp only [solOfVert]; rw [dite_eq_left hkL, hax]
        simp only [hsol_eq, hsolIdx_spec hc_in]
        exact hc_ev
      rcases hw with ⟨rfl, hstart⟩ | ⟨⟨u, hu⟩, hno⟩ | ⟨hw0, ⟨z, hz⟩, hno⟩
      · have h0k : (0 : Fin (M + 1)).val / W = 0 := Nat.zero_div W
        have h0s : (0 : Fin (M + 1)).val % W = 0 := Nat.zero_mod W
        have hno_out : ¬ (∃ z, eoplEdge (simOracle x) 0 z) := by
          rcases hstart with hpot | ⟨u, hu⟩ | hno
          · exfalso; apply hpot; apply Fin.ext; dsimp only [simOracle]; exact h0k
          · exfalso
            have hlt : (simOracle x u).2.2.val < (simOracle x 0).2.2.val := hu.2.2
            dsimp only [simOracle] at hlt
            rw [h0k] at hlt; exact Nat.not_lt_zero _ hlt
          · exact hno
        have hkL : (0 : Fin (M + 1)).val / W < L := by rw [h0k]; exact hLpos
        have hstep := revChainState_step rsteps hchain _ hkL
        have hc0 : nth? (rsteps[(0 : Fin (M + 1)).val / W]'hkL).src ((0 : Fin (M + 1)).val % W) =
            some [] := by
          rw [hstep.2.1, h0k, h0s, revChainState_zero]; rfl
        exact hdead_fwd hkL [] hc0 rfl hno_out
      · obtain ⟨hukL, hwk, hufwd⟩ := (hedge_fwd x u w).mp hu
        have hstep_u := revChainState_step rsteps hchain (u.val / W) hukL
        have hfl := (revStepFwd_iff_flip hstep_u.1 (u.val % W) (w.val % W) x).mp hufwd
        obtain ⟨c, hc_dst, hce⟩ := revStepFwd_src_falsified hfl
        have hc_state : nth? (revChainState [[]] rsteps (w.val / W)) (w.val % W) = some c := by
          rw [RevResStep.flip_src, hstep_u.2.2, ← hwk] at hc_dst; exact hc_dst
        have hwkL : w.val / W < L := by
          by_contra hge
          have hwk_eq : w.val / W = L := by
            have hk_lt : w.val / W < L + 1 :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hMsucc]; exact w.isLt)
            omega
          rw [hwk_eq, revChainState_end rsteps hchain] at hc_state
          cases hc_state
        have hstep_w := revChainState_step rsteps hchain (w.val / W) hwkL
        rw [← hstep_w.2.1] at hc_state
        exact hdead_fwd hwkL c hc_state hce hno
      · obtain ⟨hwkL, _, hwfwd⟩ := (hedge_fwd x w z).mp hz
        obtain ⟨c, hc_src, hce⟩ := revStepFwd_src_falsified hwfwd
        have hstep_w := revChainState_step rsteps hchain (w.val / W) hwkL
        have hwk0 : 0 < w.val / W := by
          by_contra hle
          have hwk_eq : w.val / W = 0 := Nat.eq_zero_of_not_pos hle
          have hsrc0 : (rsteps[w.val / W]'hwkL).src = [[]] := by
            rw [hstep_w.2.1, hwk_eq, revChainState_zero]
          rw [hsrc0] at hc_src
          have hs0 : w.val % W = 0 := by
            have hlt1 := (List.getElem?_eq_some_iff.mp hc_src).1
            simp at hlt1; exact hlt1
          apply hw0; apply Fin.ext
          change w.val = 0
          have hdm := Nat.div_add_mod w.val W
          rw [hwk_eq, hs0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
        have hkprev : w.val / W - 1 < L := by omega
        have hstep_p := revChainState_step rsteps hchain (w.val / W - 1) hkprev
        have hc_flip : nth? (rsteps[w.val / W - 1]'hkprev).flip.src (w.val % W) = some c := by
          rw [RevResStep.flip_src, hstep_p.2.2]
          have : w.val / W - 1 + 1 = w.val / W := by omega
          rw [this, ← hstep_w.2.1]; exact hc_src
        have hnone_bwd : revStepFwd (rsteps[w.val / W - 1]'hkprev).flip (w.val % W) x = none := by
          cases hb : revStepFwd (rsteps[w.val / W - 1]'hkprev).flip (w.val % W) x with
          | none => rfl
          | some s' =>
              exfalso
              have hfw := (revStepFwd_iff_flip hstep_p.1 s' (w.val % W) x).mpr hb
              obtain ⟨_, hs'_get, _⟩ := revStepFwd_src_falsified hfw
              have hs'_lt : s' < W := Nat.lt_trans (List.getElem?_eq_some_iff.mp hs'_get).1
                (revStep_len_lt_widthBound (List.getElem_mem hkprev)).1
              have hkprev' : w.val / W - 1 < L + 1 := Nat.lt_succ_of_lt hkprev
              let u := enc (w.val / W - 1) hkprev' s' hs'_lt
              have hu : eoplEdge (simOracle x) u w :=
                (hedge_fwd x u w).mpr ⟨by rw [hdecK _ hkprev' _ hs'_lt]; exact hkprev,
                  by rw [hdecK _ hkprev' _ hs'_lt]; omega,
                  by simp only [u, hdecK _ hkprev' _ hs'_lt, hdecS _ hkprev' _ hs'_lt]; exact hfw⟩
              exact hno ⟨u, hu⟩
        obtain ⟨c_ax, hax, hc_in, hc_ev⟩ :=
          revStepFwd_none_of_falsified (RevResStep.flip_valid.mpr hstep_p.1) hc_flip hce hnone_bwd
        cases hdead_w : revStepAxiomIfDead (rsteps[w.val / W]'hwkL) (w.val % W) with
        | some c_w =>
            have hsol_eq : solOfVert w = solIdxOfClause c_w := by
              dsimp only [solOfVert]; rw [dite_eq_left hwkL, hdead_w]
            cases hst_w : rsteps[w.val / W]'hwkL with
            | axiomRemove cw dw prew sufw =>
                rw [hst_w] at hdead_w hstep_w hc_src
                dsimp only [revStepAxiomIfDead] at hdead_w
                split_ifs at hdead_w with hsw
                rcases Option.some.inj hdead_w with rfl
                have hcd : c = dw := by
                  have h1 : nth? (prew ++ [dw] ++ sufw) (w.val % W) = some dw := by
                    rw [hsw, List.append_assoc, nth?_append_right prew _ (le_refl _),
                      Nat.sub_self]; rfl
                  exact Option.some.inj (hc_src.symm.trans h1)
                subst hcd
                have hcwF : cw.eval x = false := by
                  cases hcwe : cw.eval x with
                  | false => rfl
                  | true =>
                      have hdt := clause_eval_true_of_subset hstep_w.1.2 hcwe
                      rw [hdt] at hce; cases hce
                simp only [hsol_eq, hsolIdx_spec hstep_w.1.1]
                exact hcwF
            | axiomAdd _ _ _ _ => rw [hst_w] at hdead_w; cases hdead_w
            | resSplit _ _ _ _ => rw [hst_w] at hdead_w; cases hdead_w
            | resMerge _ _ _ _ => rw [hst_w] at hdead_w; cases hdead_w
            | clauseRewrite _ _ _ _ => rw [hst_w] at hdead_w; cases hdead_w
            | swapAdj _ _ _ _ => rw [hst_w] at hdead_w; cases hdead_w
        | none =>
            have hsol_eq : solOfVert w = solIdxOfClause c_ax := by
              dsimp only [solOfVert]
              rw [dite_eq_left hwkL, hdead_w]
              dsimp only
              rw [dite_eq_left hwk0, dite_eq_left hkprev, hax]
            simp only [hsol_eq, hsolIdx_spec hc_in]
            exact hc_ev
  }⟩⟩

/-- **Forward Compilation `RevResT → SOPL` (`revResT_to_sopl`):** every one-sided `RevResTProof F`
compiles directly to `soplQueryProblem M` of query depth `≤ π.width + 2` and solution depth `0`. -/
theorem revResT_to_sopl {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) (π : RevResTProof F) :
    ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat) (soplQueryProblem M)) := by
  obtain ⟨M, ⟨r⟩⟩ := revRes_to_eopl hunsat π.toRevResProof
  refine ⟨M, ⟨{
    queryMap := r.queryMap
    solMap := r.solMap
    queryDepth := r.queryDepth
    solDepth := r.solDepth
    sound := fun x w hw => r.sound x w (hw.elim Or.inl (fun hs => Or.inr (Or.inl hs)))
  }⟩⟩

/-! ### Part 2D: Converse Compiler `EOPL` (`QueryReduces`) → `RevRes` (`GHJMPRT '24`) -/

/-- A clause is non-tautological if it contains no complementary literal pair. -/
def NonTaut {n : Nat} (c : Clause n) : Prop :=
  ∀ w : Fin n, ¬ (⟨w, true⟩ ∈ c ∧ ⟨w, false⟩ ∈ c)

/-- Canonical assignment falsifying every literal of a non-tautological clause. -/
def falsifyAssign {n : Nat} (c : Clause n) : Assignment n :=
  fun w => decide (⟨w, false⟩ ∈ c)

/-- `falsifyAssign c` falsifies every non-tautological clause `c`. -/
theorem falsifyAssign_eval_false {n : Nat} {c : Clause n} (hnt : NonTaut c) :
    c.eval (falsifyAssign c) = false := by
  cases hev : c.eval (falsifyAssign c) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨⟨w, s⟩, hmem, hlt⟩ := (Clause.eval_eq_true_iff c (falsifyAssign c)).mp hev
      dsimp only [Lit.eval, falsifyAssign] at hlt
      cases s
      · simp at hlt; exact hlt hmem
      · simp at hlt; exact hnt w ⟨hmem, hlt⟩

/-- Semantic entailment between a non-tautological clause `c` and `d` implies `d ⊆ c`. -/
theorem subset_of_falsifies_all {n : Nat} {c d : Clause n} (hnt : NonTaut c)
    (himp : ∀ x : Assignment n, c.eval x = false → d.eval x = false) :
    ∀ lt ∈ d, lt ∈ c := by
  intro ⟨w, s⟩ hmem
  by_contra hnin
  let x : Assignment n := fun u => if u = w then s else decide (⟨u, false⟩ ∈ c)
  have hcf : c.eval x = false := by
    cases hev : c.eval x with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨⟨u, t⟩, hum, hut⟩ := (Clause.eval_eq_true_iff c x).mp hev
        dsimp only [Lit.eval, x] at hut
        by_cases huw : u = w
        · subst huw; rw [ite_eq_left rfl] at hut
          have hts : t = s := (beq_iff_eq.mp hut).symm
          subst hts; exact hnin hum
        · rw [ite_eq_right huw] at hut
          cases t
          · simp at hut; exact hut hum
          · simp at hut; exact hnt u ⟨hum, hut⟩
  have hdf := himp x hcf
  have hdt : d.eval x = true :=
    (Clause.eval_eq_true_iff d x).mpr ⟨⟨w, s⟩, hmem, by simp [Lit.eval, x]⟩
  rw [hdt] at hdf; cases hdf

/-- Non-tautology-preserving reversible decision-tree clause refinement. -/
def dtRefine {n : Nat} {Out : Type*} :
    QueryDT (Fin n) Bool Out → Clause n → List (Clause n × Out)
  | .leaf o, c => [(c, o)]
  | .branch v k, c =>
      if decide (⟨v, true⟩ ∈ c) then dtRefine (k false) c
      else if decide (⟨v, false⟩ ∈ c) then dtRefine (k true) c
      else dtRefine (k false) (⟨v, true⟩ :: c) ++ dtRefine (k true) (⟨v, false⟩ :: c)

/-- `dtRefine` compiles into a valid `RevRes` chain of width `≤ clauseWidth c + d`. -/
theorem dtRefine_chain {n : Nat} {F : CNF n} {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT (Fin n) Bool Out), t.DepthLe d →
      ∀ c : Clause n, NonTaut c →
        ∃ steps : List (RevResStep n),
          revResChainValid F [c] steps ((dtRefine t c).map Prod.fst) ∧
          (∀ st ∈ steps, st.activeWidth ≤ clauseWidth c + d) ∧
          (∀ p ∈ dtRefine t c, NonTaut p.1 ∧ clauseWidth p.1 ≤ clauseWidth c + d)
  | 0, .leaf o, _, c, hnt =>
      ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim,
        fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨hnt, le_refl _⟩⟩
  | 0, .branch _ _, ht, _, _ => ht.elim
  | d + 1, .leaf o, _, c, hnt =>
      ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim,
        fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨hnt, Nat.le_add_right _ _⟩⟩
  | d + 1, .branch v k, ht, c, hnt => by
      dsimp only [dtRefine]
      by_cases hT : decide (⟨v, true⟩ ∈ c) = true
      · rw [ite_eq_left hT]
        obtain ⟨ss, hv, hw, hnt'⟩ := dtRefine_chain (k false) (ht false) c hnt
        exact ⟨ss, hv, fun s hs => Nat.le_trans (hw s hs) (by omega),
          fun p hp => ⟨(hnt' p hp).1, Nat.le_trans (hnt' p hp).2 (by omega)⟩⟩
      · rw [ite_eq_right hT]
        by_cases hF : decide (⟨v, false⟩ ∈ c) = true
        · rw [ite_eq_left hF]
          obtain ⟨ss, hv, hw, hnt'⟩ := dtRefine_chain (k true) (ht true) c hnt
          exact ⟨ss, hv, fun s hs => Nat.le_trans (hw s hs) (by omega),
            fun p hp => ⟨(hnt' p hp).1, Nat.le_trans (hnt' p hp).2 (by omega)⟩⟩
        · rw [ite_eq_right hF]
          have hninT : ⟨v, true⟩ ∉ c := fun hm => hT (decide_eq_true hm)
          have hninF : ⟨v, false⟩ ∉ c := fun hm => hF (decide_eq_true hm)
          have hntT : NonTaut (⟨v, true⟩ :: c) := fun w ⟨h1, h2⟩ => by
            rcases List.mem_cons.mp h1 with heq | h1c
            · rcases Lit.mk.inj heq with ⟨rfl, _⟩
              rcases List.mem_cons.mp h2 with heq2 | h2c
              · cases heq2
              · exact hninF h2c
            · rcases List.mem_cons.mp h2 with heq2 | h2c
              · cases heq2
              · exact hnt w ⟨h1c, h2c⟩
          have hntF : NonTaut (⟨v, false⟩ :: c) := fun w ⟨h1, h2⟩ => by
            rcases List.mem_cons.mp h1 with heq | h1c
            · cases heq
            · rcases List.mem_cons.mp h2 with heq2 | h2c
              · rcases Lit.mk.inj heq2 with ⟨rfl, _⟩; exact hninT h1c
              · exact hnt w ⟨h1c, h2c⟩
          obtain ⟨sL, hvL, hwL, hntL⟩ := dtRefine_chain (k false) (ht false) (⟨v, true⟩ :: c) hntT
          obtain ⟨sR, hvR, hwR, hntR⟩ := dtRefine_chain (k true) (ht true) (⟨v, false⟩ :: c) hntF
          let st0 : RevResStep n := .resSplit v c [] []
          have hv0 : revResChainValid F [c] [st0] [⟨v, true⟩ :: c, ⟨v, false⟩ :: c] :=
            ⟨trivial, rfl, rfl⟩
          have hvL' := revResChainValid_frame [] [⟨v, false⟩ :: c] hvL
          have hvR' := revResChainValid_frame ((dtRefine (k false) (⟨v, true⟩ :: c)).map Prod.fst) [] hvR
          have hchain : revResChainValid F [c]
              ([st0] ++ sL.map (RevResStep.frame [] [⟨v, false⟩ :: c]) ++
                sR.map (RevResStep.frame ((dtRefine (k false) (⟨v, true⟩ :: c)).map Prod.fst) []))
              ((dtRefine (k false) (⟨v, true⟩ :: c) ++ dtRefine (k true) (⟨v, false⟩ :: c)).map Prod.fst) := by
            have h1 := revResChainValid_append hv0 (by simpa using hvL')
            have h2 := revResChainValid_append h1 (by simpa [List.append_nil] using hvR')
            simpa [List.map_append] using h2
          have hcwT := clauseWidth_cons_le ⟨v, true⟩ c
          have hcwF := clauseWidth_cons_le ⟨v, false⟩ c
          refine ⟨_, hchain, ?_, ?_⟩
          · intro st hst
            rcases List.mem_append.mp hst with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · rcases List.mem_singleton.mp h1 with rfl
                dsimp only [st0, RevResStep.activeWidth]; omega
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
                rw [(RevResStep.frame_props (F := F) [] [⟨v, false⟩ :: c] s).2.2]
                have := hwL s hs; omega
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h3
              rw [(RevResStep.frame_props (F := F) _ [] s).2.2]
              have := hwR s hs; omega
          · intro p hp
            rcases List.mem_append.mp hp with hpL | hpR
            · exact ⟨(hntL p hpL).1, by have := (hntL p hpL).2; omega⟩
            · exact ⟨(hntR p hpR).1, by have := (hntR p hpR).2; omega⟩

/-- Refining an already-satisfied clause yields zero falsified leaves. -/
theorem dtRefine_eval_true_zero {n : Nat} {Out : Type*} (t : QueryDT (Fin n) Bool Out)
    (c : Clause n) {x : Assignment n} (hct : c.eval x = true) :
    falsifiedCount ((dtRefine t c).map Prod.fst) x = 0 := by
  induction t generalizing c with
  | leaf o => simp [dtRefine, falsifiedCount, hct]
  | branch v k ih =>
      dsimp only [dtRefine]
      split_ifs
      · exact ih false c hct
      · exact ih true c hct
      · rw [List.map_append, falsifiedCount_append,
          ih false (⟨v, true⟩ :: c) (by simp [Clause.eval_cons, hct]),
          ih true (⟨v, false⟩ :: c) (by simp [Clause.eval_cons, hct])]

/-- `0 < falsifiedCount S x` iff some clause in `S` is falsified by `x`. -/
theorem falsifiedCount_pos_iff {n : Nat} (S : List (Clause n)) (x : Assignment n) :
    0 < falsifiedCount S x ↔ ∃ c ∈ S, c.eval x = false := by
  induction S with
  | nil => simp [falsifiedCount]
  | cons c cs ih =>
      simp only [falsifiedCount]
      by_cases hcf : c.eval x = false
      · rw [ite_eq_left hcf]
        exact ⟨fun _ => ⟨c, List.mem_cons_self, hcf⟩, fun _ => by omega⟩
      · rw [ite_eq_right hcf, Nat.zero_add, ih]
        exact ⟨fun ⟨d, hd, hdf⟩ => ⟨d, List.mem_cons_of_mem _ hd, hdf⟩,
          fun ⟨d, hd, hdf⟩ => by
            rcases List.mem_cons.mp hd with rfl | hcs
            · exact (hcf hdf).elim
            · exact ⟨d, hcs, hdf⟩⟩

/-- Exact leaf count, output, and literal-set trace characterization of `dtRefine`. -/
theorem dtRefine_spec {n : Nat} {Out : Type*} (t : QueryDT (Fin n) Bool Out)
    (c : Clause n) (x : Assignment n) (hcf : c.eval x = false) :
    falsifiedCount ((dtRefine t c).map Prod.fst) x = 1 ∧
    ∀ p ∈ dtRefine t c, p.1.eval x = false →
      p.2 = t.eval x ∧
      ∀ lt : Lit n, lt ∈ p.1 ↔ lt ∈ c ∨ (lt.var ∈ t.trace x ∧ lt.sign = !(x lt.var)) := by
  induction t generalizing c with
  | leaf o =>
      refine ⟨by simp [dtRefine, falsifiedCount, hcf], fun p hp _ => ?_⟩
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨rfl, fun lt => by simp [QueryDT.trace]⟩
  | branch v k ih =>
      dsimp only [dtRefine]
      by_cases hT : decide (⟨v, true⟩ ∈ c) = true
      · rw [ite_eq_left hT]
        have hmT : ⟨v, true⟩ ∈ c := of_decide_eq_true hT
        have hxv : x v = false := by
          cases hx : x v with
          | false => rfl
          | true =>
              have hct := (Clause.eval_eq_true_iff c x).mpr ⟨⟨v, true⟩, hmT, by simp [Lit.eval, hx]⟩
              rw [hct] at hcf; cases hcf
        obtain ⟨hcnt, hmem⟩ := ih false c hcf
        refine ⟨hcnt, fun p hp hpf => ?_⟩
        obtain ⟨ho, hlits⟩ := hmem p hp hpf
        refine ⟨by simp [QueryDT.eval, hxv, ho], fun lt => ?_⟩
        rw [hlits lt, QueryDT.trace, hxv, List.mem_cons]
        constructor
        · rintro (hc | ⟨htr, hs⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨Or.inr htr, hs⟩
        · rintro (hc | ⟨(hv | htr), hs⟩)
          · exact Or.inl hc
          · left
            rcases lt with ⟨lv, ls⟩; dsimp only at hv hs; subst hv; rw [hxv] at hs; subst hs
            exact hmT
          · exact Or.inr ⟨htr, hs⟩
      · rw [ite_eq_right hT]
        by_cases hF : decide (⟨v, false⟩ ∈ c) = true
        · rw [ite_eq_left hF]
          have hmF : ⟨v, false⟩ ∈ c := of_decide_eq_true hF
          have hxv : x v = true := by
            cases hx : x v with
            | true => rfl
            | false =>
                have hct := (Clause.eval_eq_true_iff c x).mpr ⟨⟨v, false⟩, hmF, by simp [Lit.eval, hx]⟩
                rw [hct] at hcf; cases hcf
          obtain ⟨hcnt, hmem⟩ := ih true c hcf
          refine ⟨hcnt, fun p hp hpf => ?_⟩
          obtain ⟨ho, hlits⟩ := hmem p hp hpf
          refine ⟨by simp [QueryDT.eval, hxv, ho], fun lt => ?_⟩
          rw [hlits lt, QueryDT.trace, hxv, List.mem_cons]
          constructor
          · rintro (hc | ⟨htr, hs⟩)
            · exact Or.inl hc
            · exact Or.inr ⟨Or.inr htr, hs⟩
          · rintro (hc | ⟨(hv | htr), hs⟩)
            · exact Or.inl hc
            · left
              rcases lt with ⟨lv, ls⟩; dsimp only at hv hs; subst hv; rw [hxv] at hs; subst hs
              exact hmF
            · exact Or.inr ⟨htr, hs⟩
        · rw [ite_eq_right hF]
          cases hxv : x v with
          | false =>
              have hT_f : Clause.eval (⟨v, true⟩ :: c) x = false := by
                simp [Clause.eval_cons, Lit.eval, hxv, hcf]
              have hF_t : Clause.eval (⟨v, false⟩ :: c) x = true := by
                simp [Clause.eval_cons, Lit.eval, hxv]
              obtain ⟨hcntL, hmemL⟩ := ih false (⟨v, true⟩ :: c) hT_f
              have hcntR := dtRefine_eval_true_zero (k true) (⟨v, false⟩ :: c) hF_t
              refine ⟨by rw [List.map_append, falsifiedCount_append, hcntL, hcntR], fun p hp hpf => ?_⟩
              rcases List.mem_append.mp hp with hpL | hpR
              · obtain ⟨ho, hlits⟩ := hmemL p hpL hpf
                refine ⟨by simp [QueryDT.eval, hxv, ho], fun lt => ?_⟩
                rw [hlits lt, List.mem_cons, QueryDT.trace, hxv, List.mem_cons]
                constructor
                · rintro ((rfl | hc) | ⟨htr, hs⟩)
                  · exact Or.inr ⟨Or.inl rfl, by simp [hxv]⟩
                  · exact Or.inl hc
                  · exact Or.inr ⟨Or.inr htr, hs⟩
                · rintro (hc | ⟨(hv | htr), hs⟩)
                  · exact Or.inl (Or.inr hc)
                  · left; left
                    rcases lt with ⟨lv, ls⟩; dsimp only at hv hs; subst hv; rw [hxv] at hs; subst hs; rfl
                  · exact Or.inr ⟨htr, hs⟩
              · exfalso
                have hpos := (falsifiedCount_pos_iff _ x).mpr
                  ⟨p.1, List.mem_map.mpr ⟨p, hpR, rfl⟩, hpf⟩
                omega
          | true =>
              have hT_t : Clause.eval (⟨v, true⟩ :: c) x = true := by
                simp [Clause.eval_cons, Lit.eval, hxv]
              have hF_f : Clause.eval (⟨v, false⟩ :: c) x = false := by
                simp [Clause.eval_cons, Lit.eval, hxv, hcf]
              have hcntL := dtRefine_eval_true_zero (k false) (⟨v, true⟩ :: c) hT_t
              obtain ⟨hcntR, hmemR⟩ := ih true (⟨v, false⟩ :: c) hF_f
              refine ⟨by rw [List.map_append, falsifiedCount_append, hcntL, hcntR], fun p hp hpf => ?_⟩
              rcases List.mem_append.mp hp with hpL | hpR
              · exfalso
                have hpos := (falsifiedCount_pos_iff _ x).mpr
                  ⟨p.1, List.mem_map.mpr ⟨p, hpL, rfl⟩, hpf⟩
                omega
              · obtain ⟨ho, hlits⟩ := hmemR p hpR hpf
                refine ⟨by simp [QueryDT.eval, hxv, ho], fun lt => ?_⟩
                rw [hlits lt, List.mem_cons, QueryDT.trace, hxv, List.mem_cons]
                constructor
                · rintro ((rfl | hc) | ⟨htr, hs⟩)
                  · exact Or.inr ⟨Or.inl rfl, by simp [hxv]⟩
                  · exact Or.inl hc
                  · exact Or.inr ⟨Or.inr htr, hs⟩
                · rintro (hc | ⟨(hv | htr), hs⟩)
                  · exact Or.inl (Or.inr hc)
                  · left; left
                    rcases lt with ⟨lv, ls⟩; dsimp only at hv hs; subst hv; rw [hxv] at hs; subst hs; rfl
                  · exact Or.inr ⟨htr, hs⟩

private theorem bubble_head_right {n : Nat} {F : CNF n} (c : Clause n) (a b : List (Clause n)) :
    ∃ steps : List (RevResStep n),
      revResChainValid F (c :: (a ++ b)) steps (a ++ [c] ++ b) ∧
      ∀ st ∈ steps, st.activeWidth ≤ max (clauseWidth c) (configMaxWidth a) := by
  induction a with
  | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
      obtain ⟨ss, hv, hw⟩ := ih
      let st0 : RevResStep n := .swapAdj c x [] (xs ++ b)
      have hv0 : revResChainValid F (c :: (x :: xs ++ b)) [st0] (x :: (c :: (xs ++ b))) :=
        ⟨trivial, rfl, rfl⟩
      have hv1 := revResChainValid_frame [x] [] hv
      refine ⟨[st0] ++ ss.map (RevResStep.frame [x] []),
        revResChainValid_append hv0 (by simpa [List.append_assoc] using hv1), ?_⟩
      intro st hst
      rcases List.mem_append.mp hst with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl
        have hwx : clauseWidth x ≤ configMaxWidth (x :: xs) :=
          clauseWidth_le_configMaxWidth List.mem_cons_self
        dsimp only [st0, RevResStep.activeWidth]; omega
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
        rw [(RevResStep.frame_props (F := F) [x] [] s).2.2]
        have hxs : configMaxWidth xs ≤ configMaxWidth (x :: xs) :=
          cnfWidth_le_of_all fun d hd => clauseWidth_le_configMaxWidth (List.mem_cons_of_mem _ hd)
        have := hw s hs; omega

/-- Any two non-tautological disjoint clause covers with matching literal sets transform reversibly. -/
theorem revRes_of_equiv_cover {n : Nat} {F : CNF n} :
    ∀ (L₁ L₂ : List (Clause n)),
      (∀ c ∈ L₁, NonTaut c) → (∀ c ∈ L₂, NonTaut c) →
      (∀ x, falsifiedCount L₁ x ≤ 1) → (∀ x, falsifiedCount L₁ x = falsifiedCount L₂ x) →
      (∀ c₁ ∈ L₁, ∀ c₂ ∈ L₂, ∀ x, c₁.eval x = false → c₂.eval x = false →
        ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂) →
      ∃ steps : List (RevResStep n),
        revResChainValid F L₁ steps L₂ ∧
        ∀ st ∈ steps, st.activeWidth ≤ max (configMaxWidth L₁) (configMaxWidth L₂)
  | [], L₂, _, hnt₂, _, hcnt, _ => by
      cases L₂ with
      | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
      | cons c₂ rest₂ =>
          exfalso
          have h1 := falsifyAssign_eval_false (hnt₂ c₂ List.mem_cons_self)
          have heq := hcnt (falsifyAssign c₂)
          simp only [falsifiedCount, ite_eq_left h1] at heq
          omega
  | c₁ :: rest₁, L₂, hnt₁, hnt₂, hle₁, hcnt, hequiv => by
      have hntc₁ := hnt₁ c₁ List.mem_cons_self
      let x₀ := falsifyAssign c₁
      have hc₁f : c₁.eval x₀ = false := falsifyAssign_eval_false hntc₁
      have hpos₂ : 0 < falsifiedCount L₂ x₀ := by
        rw [← hcnt x₀]; simp [falsifiedCount, hc₁f]
      obtain ⟨c₂, hc₂_mem, hc₂f⟩ := (falsifiedCount_pos_iff L₂ x₀).mp hpos₂
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hc₂_mem
      have hmem_iff : ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂ :=
        hequiv c₁ List.mem_cons_self c₂ (by simp) x₀ hc₁f hc₂f
      have hcnt_sub : ∀ x, falsifiedCount rest₁ x = falsifiedCount (a ++ b) x := fun x => by
        have h := hcnt x
        have hev : c₁.eval x = c₂.eval x := clause_eval_eq_of_mem_iff hmem_iff x
        simp only [falsifiedCount, falsifiedCount_append, hev] at h
        rw [falsifiedCount_append]; omega
      have hle_sub : ∀ x, falsifiedCount rest₁ x ≤ 1 := fun x => by
        have := hle₁ x; simp only [falsifiedCount] at this; omega
      obtain ⟨s_rec, hv_rec, hw_rec⟩ := revRes_of_equiv_cover rest₁ (a ++ b)
        (fun c hc => hnt₁ c (List.mem_cons_of_mem _ hc))
        (fun c hc => hnt₂ c (by
          rcases List.mem_append.mp hc with ha | hb
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
        hle_sub hcnt_sub
        (fun d₁ hd₁ d₂ hd₂ x h1 h2 =>
          hequiv d₁ (List.mem_cons_of_mem _ hd₁) d₂ (by
            rcases List.mem_append.mp hd₂ with ha | hb
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)) x h1 h2)
      let st_rw : RevResStep n := .clauseRewrite c₁ c₂ [] rest₁
      have hv_rw : revResChainValid F (c₁ :: rest₁) [st_rw] (c₂ :: rest₁) :=
        ⟨hmem_iff, rfl, rfl⟩
      have hv_rec' := revResChainValid_frame [c₂] [] hv_rec
      obtain ⟨s_bub, hv_bub, hw_bub⟩ := bubble_head_right (F := F) c₂ a b
      refine ⟨[st_rw] ++ s_rec.map (RevResStep.frame [c₂] []) ++ s_bub,
        revResChainValid_append (revResChainValid_append hv_rw (by simpa using hv_rec'))
          (by simpa [List.append_assoc] using hv_bub), ?_⟩
      have hw1 : clauseWidth c₁ ≤ configMaxWidth (c₁ :: rest₁) :=
        clauseWidth_le_configMaxWidth List.mem_cons_self
      have hw2 : clauseWidth c₂ ≤ configMaxWidth (a ++ c₂ :: b) :=
        clauseWidth_le_configMaxWidth (by simp)
      have hwr : configMaxWidth rest₁ ≤ configMaxWidth (c₁ :: rest₁) :=
        cnfWidth_le_of_all fun d hd => clauseWidth_le_configMaxWidth (List.mem_cons_of_mem _ hd)
      have hwa : configMaxWidth a ≤ configMaxWidth (a ++ c₂ :: b) :=
        cnfWidth_le_of_all fun d hd => clauseWidth_le_configMaxWidth (List.mem_append_left _ hd)
      have hwab : configMaxWidth (a ++ b) ≤ configMaxWidth (a ++ c₂ :: b) :=
        cnfWidth_le_of_all fun d hd => by
          rcases List.mem_append.mp hd with ha | hb
          · exact clauseWidth_le_configMaxWidth (List.mem_append_left _ ha)
          · exact clauseWidth_le_configMaxWidth (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      intro st hst
      rcases List.mem_append.mp hst with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_singleton.mp h1 with rfl
          dsimp only [st_rw, RevResStep.activeWidth]; omega
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
          rw [(RevResStep.frame_props (F := F) [c₂] [] s).2.2]
          have := hw_rec s hs; omega
      · have := hw_bub st h3; omega

/-- Any list permutation of clauses compiles into a `swapAdj` `RevRes` chain. -/
theorem revRes_of_perm {n : Nat} {F : CNF n} {L₁ L₂ : List (Clause n)} (hp : L₁.Perm L₂) :
    ∃ steps : List (RevResStep n),
      revResChainValid F L₁ steps L₂ ∧
      ∀ st ∈ steps, st.activeWidth ≤ configMaxWidth L₁ := by
  induction hp with
  | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons c hperm ih =>
      obtain ⟨ss, hv, hw⟩ := ih
      refine ⟨ss.map (RevResStep.frame [c] []), by simpa using revResChainValid_frame [c] [] hv,
        fun st hst => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hst
      rw [(RevResStep.frame_props (F := F) [c] [] s).2.2]
      exact Nat.le_trans (hw s hs)
        (cnfWidth_le_of_all fun d hd => clauseWidth_le_configMaxWidth (List.mem_cons_of_mem _ hd))
  | swap x y l =>
      refine ⟨[.swapAdj y x [] l], ⟨trivial, rfl, rfl⟩, fun st hst => ?_⟩
      rcases List.mem_singleton.mp hst with rfl
      have hy : clauseWidth y ≤ configMaxWidth (y :: x :: l) :=
        clauseWidth_le_configMaxWidth List.mem_cons_self
      have hx : clauseWidth x ≤ configMaxWidth (y :: x :: l) :=
        clauseWidth_le_configMaxWidth (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [RevResStep.activeWidth]; omega
  | trans h1 h2 ih1 ih2 =>
      obtain ⟨s1, hv1, hw1⟩ := ih1
      obtain ⟨s2, hv2, hw2⟩ := ih2
      have hcw : configMaxWidth _ ≤ configMaxWidth _ :=
        cnfWidth_le_of_all fun d hd => clauseWidth_le_configMaxWidth (h1.symm.subset hd)
      refine ⟨s1 ++ s2, revResChainValid_append hv1 hv2, fun st hst => ?_⟩
      rcases List.mem_append.mp hst with hs1 | hs2
      · exact hw1 st hs1
      · exact Nat.le_trans (hw2 st hs2) hcw

/-- Lift per-element `RevRes` chains through `List.flatMap`. -/
theorem revRes_chain_flatMap {n : Nat} {F : CNF n} {α : Type*} {w : Nat}
    (f g : α → List (Clause n)) (xs : List α)
    (hstep : ∀ a ∈ xs, ∃ steps : List (RevResStep n),
      revResChainValid F (f a) steps (g a) ∧ ∀ st ∈ steps, st.activeWidth ≤ w) :
    ∃ steps : List (RevResStep n),
      revResChainValid F (xs.flatMap f) steps (xs.flatMap g) ∧
      ∀ st ∈ steps, st.activeWidth ≤ w := by
  induction xs with
  | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a rest ih =>
      obtain ⟨s1, hv1, hw1⟩ := hstep a List.mem_cons_self
      obtain ⟨s2, hv2, hw2⟩ := ih fun b hb => hstep b (List.mem_cons_of_mem _ hb)
      have hv1' := revResChainValid_frame [] (rest.flatMap f) hv1
      have hv2' := revResChainValid_frame (g a) [] hv2
      refine ⟨s1.map (RevResStep.frame [] (rest.flatMap f)) ++ s2.map (RevResStep.frame (g a) []),
        revResChainValid_append (by simpa using hv1') (by simpa using hv2'), fun st hst => ?_⟩
      rcases List.mem_append.mp hst with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
        rw [(RevResStep.frame_props (F := F) [] _ s).2.2]; exact hw1 s hs
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
        rw [(RevResStep.frame_props (F := F) _ [] s).2.2]; exact hw2 s hs

/-- Any non-tautological clause implying `eoplVerify` at `v` can be reversibly eliminated. -/
theorem killClause_chain {n qd sd M : Nat} {F : CNF n} {hunsat : F.Unsatisfiable}
    (r : DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M))
    (v : Fin (M + 1)) (c : Clause n) (hnt : NonTaut c)
    (hver : ∀ x : Assignment n, c.eval x = false →
      eoplVerify (fun q => (r.queryMap q).eval x) v) :
    ∃ steps : List (RevResStep n),
      revResChainValid F [c] steps [] ∧
      ∀ st ∈ steps, st.activeWidth ≤ clauseWidth c + sd := by
  obtain ⟨sExp, hvExp, hwExp, hntExp⟩ := dtRefine_chain (F := F) (r.solMap v) (r.solDepth v) c hnt
  have hkill : ∃ sDel : List (RevResStep n),
      revResChainValid F ((dtRefine (r.solMap v) c).map Prod.fst) sDel [] ∧
      ∀ st ∈ sDel, st.activeWidth ≤ clauseWidth c + sd := by
    have hall : ∀ p ∈ dtRefine (r.solMap v) c, ∃ s : List (RevResStep n),
        revResChainValid F [p.1] s [] ∧ ∀ st ∈ s, st.activeWidth ≤ clauseWidth c + sd := by
      intro ⟨c', sol⟩ hp
      have hnt' := (hntExp ⟨c', sol⟩ hp).1
      have hcw' := (hntExp ⟨c', sol⟩ hp).2
      have hsub : ∀ lt ∈ F[sol.val]'sol.isLt, lt ∈ c' := by
        refine subset_of_falsifies_all hnt' fun x hc'f => ?_
        have hcf : c.eval x = false := by
          cases hc : c.eval x with
          | false => rfl
          | true =>
              have h0 := dtRefine_eval_true_zero (r.solMap v) c hc
              have hpos := (falsifiedCount_pos_iff _ x).mpr
                ⟨c', (List.mem_map (f := Prod.fst)).mpr ⟨(c', sol), hp, rfl⟩, hc'f⟩
              omega
        have hsol_eq : sol = (r.solMap v).eval x :=
          ((dtRefine_spec (r.solMap v) c x hcf).2 (c', sol) hp hc'f).1
        have hsnd := r.sound x v (hver x hcf)
        change (F[((r.solMap v).eval x).val]'((r.solMap v).eval x).isLt).eval x = false at hsnd
        simpa [← hsol_eq] using hsnd
      refine ⟨[.axiomRemove (F[sol.val]'sol.isLt) c' [] []],
        ⟨⟨List.getElem_mem sol.isLt, hsub⟩, rfl, rfl⟩, fun st hst => ?_⟩
      rcases List.mem_singleton.mp hst with rfl
      have haxw : clauseWidth (F[sol.val]'sol.isLt) ≤ clauseWidth c' := clauseWidth_subset_le hsub
      exact Nat.max_le.mpr ⟨Nat.le_trans haxw hcw', hcw'⟩
    obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F) (fun p => [p.1]) (fun _ => [])
      (dtRefine (r.solMap v) c) hall
    refine ⟨ss, ?_, hw⟩
    have hmap : (dtRefine (r.solMap v) c).flatMap (fun p => [p.1]) =
        (dtRefine (r.solMap v) c).map Prod.fst := by
      induction dtRefine (r.solMap v) c with
      | nil => rfl
      | cons a rest ih => simp [ih]
    have hnil : (dtRefine (r.solMap v) c).flatMap (fun _ => ([] : List (Clause n))) = [] := by
      induction dtRefine (r.solMap v) c with
      | nil => rfl
      | cons _ rest ih => simp [ih]
    rwa [hmap, hnil] at hv
  obtain ⟨sDel, hvDel, hwDel⟩ := hkill
  refine ⟨sExp ++ sDel, revResChainValid_append hvExp hvDel, fun st hst => ?_⟩
  rcases List.mem_append.mp hst with h1 | h2
  · exact hwExp st h1
  · exact hwDel st h2


end PNP.RevResAndEOPLDualityCore
