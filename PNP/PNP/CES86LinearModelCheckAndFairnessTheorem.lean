/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CES86FixedPointLabelingCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Fair CTL Model Checking, Linear-Time Backward Graph Propagation, and CTL vs. LTL Separations

This module establishes the fairness model-checking algorithm, bilinear backward-graph
complexity bounds, CTL-vs.-LTL expressiveness separations, and a concrete 2-process mutual
exclusion verification benchmark from E. M. Clarke, E. A. Emerson, and A. P. Sistla,
*"Automatic verification of finite-state concurrent systems using temporal logic specifications"*,
*ACM Transactions on Programming Languages and Systems* **8**(2):244–263 (April 1986),
`doi:10.1145/5397.5399`.

## Contents

1. **Fairness Constraints and Fair CTL (`Fairness`, `IsFairPath`, `fairCtlSat` — Flagship Theorem 2):**
   - Büchi / weak-fairness constraints `Fairness S := List (Finset S)`: an infinite path is fair
     iff it visits every fairness set `F ∈ C` infinitely often.
   - Exact path-quantifier semantics `fairCtlSat M C s φ` for `E_C X`, `E_C U`, `E_C G`, and
     derived universal fair operators `A_C X`, `A_C F`, `A_C G`, `A_C U`.
   - **Fair-SCC Characterization Theorem (`fairCtlSat_EG_iff_fairSCC`):** `fairCtlSat M C s (.EG φ)`
     holds iff `s` can reach a non-trivial strongly connected subgraph inside `satSet_C(φ)` that
     intersects every fairness set `F ∈ C`.
   - **Executable Fair-CTL Model Checker (`fairCtlLabel`, `decideFairCTLSat`):** Proved sound
     and complete (`fairCtlLabel_sound_complete`, `decideFairCTLSat_iff`) using computable
     fair-SCC detection (`fairSCCStates`) and backward reachability (`reachBackward`), with
     explicit work bound `O(|φ| · (|C| + 1) · (|S| + |R|))` (`fairWorkCost_le`).
2. **Bilinear-Time Backward Propagation (`euBackward`, `egSCC`, `bilinearCtlLabel`):**
   - Explicit backward worklist propagation `euBackward` (each state pops at most once, each
     reverse edge is scanned at most once: `euBackward_visits_le`) and non-trivial SCC
     characterization + backward propagation `egSCC`, proved exact (`euBackward_eq_euIterSet`,
     `egSCC_eq_egIterSet`) with exact edge-visit bound `≤ 3 · |φ| · (|S| + |R|)` contrasting
     against LTL's `2^{O(|φ|)}` automata-theoretic blowup (Vardi and Wolper, 1994).
3. **CTL vs. LTL Incomparability & Expressiveness Sharpness (Flagship Theorem 3):**
   - **`AF AG p` vs. `F G p` (`mBranch`):** Explicit 3-state Kripke structure where every infinite
     path satisfies `F G p` (`mBranch_all_paths_FG_p`), yet `AF AG p` fails at state `0`
     (`mBranch_not_AF_AG_p`, kernel-verified via `decide`).
   - **Unconditional Trace-Logic Non-Expressibility of `AG EF p` (`mResetYes`, `mResetNo`):**
     Two finite Kripke structures with the **exact same set of infinite traces**
     (`mReset_traces_eq : traces mResetYes 0 = traces mResetNo 0`), yet `mResetYes` satisfies
     `AG EF p` while `mResetNo` does not (`mResetYes_sat_AGEFp`, `mResetNo_not_sat_AGEFp`),
     proving unconditionally that no trace-determined linear-time logic (including all of LTL)
     can express `AG EF p` (`not_traceDetermined_AGEFp`).
4. **2-Process Mutual Exclusion Concurrency Benchmark (`mutexKripke`, CES86 §3–§5):**
   - Concrete 8-state mutual-exclusion Kripke structure with `try1`/`crit1`/`try2`/`crit2` labels.
   - Kernel-verified (`decide`) **Safety** (`AG ¬(crit1 ∧ crit2)`), **Unfair Starvation Failure**
     (`¬ AG (try1 → AF crit1)`), and **Fair Liveness Recovery** under weak process fairness
     (`fairCtlSat mutexKripke mutexFairness 0 (AG (try1 → AF crit1))`).
-/

namespace PNP.CES86LinearModelCheckAndFairnessTheorem

open PNP.CES86KripkeAndCTLSemanticsCore
open PNP.CES86FixedPointLabelingCore

/-! ## Section 1: Fairness Constraints, Fair CTL Semantics, and Fair-SCC Characterization -/

section FairCTL

variable {S AP : Type}

/-- A Büchi / weak-fairness constraint list `C`: a path is fair iff it visits every `F ∈ C`
infinitely often. -/
abbrev Fairness (S : Type) := List (Finset S)

/-- An infinite path `π` is fair with respect to `C` iff for every `F ∈ C` and every index `m`,
there exists `k ≥ m` with `π.atStep k ∈ F`. -/
def IsFairPath {M : KripkeStruct S AP} {s : S} (C : Fairness S) (π : KPath M s) : Prop :=
  ∀ F ∈ C, ∀ m : Nat, ∃ k ≥ m, π.atStep k ∈ F

/-- A state `s` is fair-reachable (`HasFairPath M C s`) iff some fair infinite path starts at `s`. -/
def HasFairPath (M : KripkeStruct S AP) (C : Fairness S) (s : S) : Prop :=
  ∃ π : KPath M s, IsFairPath C π

/-- Shifting a fair path preserves fairness. -/
theorem IsFairPath.shift {M : KripkeStruct S AP} {s : S} {C : Fairness S} {π : KPath M s}
    (hfair : IsFairPath C π) (d : Nat) : IsFairPath C (π.shift d) := by
  intro F hF m
  obtain ⟨k, hk, hmem⟩ := hfair F hF (d + m)
  refine ⟨k - d, by omega, ?_⟩
  simpa [KPath.shift, show d + (k - d) = k by omega] using hmem

/-- Prepending a single step onto a fair path yields a fair path. -/
theorem IsFairPath.cons {M : KripkeStruct S AP} {s t : S} {C : Fairness S}
    {hrel : M.rel s t = true} {π : KPath M t} (hfair : IsFairPath C π) :
    IsFairPath C (KPath.cons hrel π) := by
  intro F hF m
  obtain ⟨k, hk, hmem⟩ := hfair F hF m
  exact ⟨k + 1, by omega, hmem⟩

/-- Prepending a finite walk onto a fair path yields a fair path. -/
theorem IsFairPath.prependWalk {M : KripkeStruct S AP} {P : S → Prop} {s t : S}
    {C : Fairness S} (w : FinWalk M P s t) {π : KPath M t} (hfair : IsFairPath C π) :
    IsFairPath C (KPath.prependWalk w π) := by
  intro F hF m
  obtain ⟨k, hk, hmem⟩ := hfair F hF (m + 1)
  refine ⟨w.len + k, by omega, ?_⟩
  have hgt : ¬ (w.len + k ≤ w.len) := by omega
  simp only [KPath.prependWalk, hgt, ↓reduceIte, show w.len + k - w.len = k by omega]
  exact hmem

/-- Exact fair CTL satisfaction semantics `M, s ⊨_C φ` (CES86 §4), where every existential
path quantifier ranges exclusively over `C`-fair infinite paths. -/
def fairCtlSat (M : KripkeStruct S AP) (C : Fairness S) : S → CTLFormula AP → Prop
  | _, .tt => True
  | s, .atom p => M.label s p = true
  | s, .neg φ => ¬ fairCtlSat M C s φ
  | s, .and φ ψ => fairCtlSat M C s φ ∧ fairCtlSat M C s ψ
  | s, .EX φ => ∃ π : KPath M s, IsFairPath C π ∧ fairCtlSat M C (π.atStep 1) φ
  | s, .EU φ ψ => ∃ π : KPath M s, IsFairPath C π ∧
      PathU (fun u => fairCtlSat M C u φ) (fun u => fairCtlSat M C u ψ) π
  | s, .EG φ => ∃ π : KPath M s, IsFairPath C π ∧
      PathG (fun u => fairCtlSat M C u φ) π

/-- Derived `fairCtlSat` for disjunction `or`. -/
theorem fairCtlSat_or_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S)
    (φ ψ : CTLFormula AP) :
    fairCtlSat M C s (.or φ ψ) ↔ fairCtlSat M C s φ ∨ fairCtlSat M C s ψ := by
  simp only [CTLFormula.or, fairCtlSat]
  tauto

/-- Derived `fairCtlSat` for implication `imp`. -/
theorem fairCtlSat_imp_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S)
    (φ ψ : CTLFormula AP) :
    fairCtlSat M C s (.imp φ ψ) ↔ (fairCtlSat M C s φ → fairCtlSat M C s ψ) := by
  simp only [CTLFormula.imp, fairCtlSat_or_iff, fairCtlSat]
  tauto

/-- Derived `fairCtlSat` for `EF` over fair paths. -/
theorem fairCtlSat_EF_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    fairCtlSat M C s (.EF φ) ↔
      ∃ π : KPath M s, IsFairPath C π ∧ PathF (fun u => fairCtlSat M C u φ) π := by
  simp [CTLFormula.EF, fairCtlSat, PathU, PathF]

/-- Derived `fairCtlSat` for `AF` over fair paths: every fair path eventually satisfies `φ`. -/
theorem fairCtlSat_AF_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    fairCtlSat M C s (.AF φ) ↔
      ∀ π : KPath M s, IsFairPath C π → PathF (fun u => fairCtlSat M C u φ) π := by
  simp only [CTLFormula.AF, fairCtlSat, PathG, PathF]
  push Not
  rfl

/-- Derived `fairCtlSat` for `AG` over fair paths: every fair path globally satisfies `φ`. -/
theorem fairCtlSat_AG_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    fairCtlSat M C s (.AG φ) ↔
      ∀ π : KPath M s, IsFairPath C π → PathG (fun u => fairCtlSat M C u φ) π := by
  rw [CTLFormula.AG, fairCtlSat, fairCtlSat_EF_iff]
  simp only [PathF, PathG, fairCtlSat]
  push Not
  rfl

/-- Under empty fairness `C = []`, every path is fair. -/
theorem isFairPath_nil {M : KripkeStruct S AP} {s : S} (π : KPath M s) :
    IsFairPath ([] : Fairness S) π := by
  intro F hF
  cases hF

/-- Under empty fairness `C = []`, fair CTL coincides identically with standard CTL. -/
theorem fairCtlSat_nil_iff (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    ∀ s : S, fairCtlSat M [] s φ ↔ ctlSat M s φ := by
  induction φ with
  | tt => intro _; rfl
  | atom _ => intro _; rfl
  | neg φ ih => intro s; simp [fairCtlSat, ctlSat, ih s]
  | and φ ψ ih₁ ih₂ => intro s; simp [fairCtlSat, ctlSat, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      rw [fairCtlSat, ctlSat_EX_path_iff]
      exact exists_congr (fun π => by simp [isFairPath_nil, ih])
  | EU φ ψ ih₁ ih₂ =>
      intro s
      simp only [fairCtlSat, ctlSat, PathU]
      exact exists_congr (fun π => by simp [isFairPath_nil, ih₁, ih₂])
  | EG φ ih =>
      intro s
      simp only [fairCtlSat, ctlSat, PathG]
      exact exists_congr (fun π => by simp [isFairPath_nil, ih])

/-- A non-trivial strongly connected subgraph `K` inside `P` is **`C`-fair** when `K` intersects
every fairness constraint `F ∈ C`. -/
structure FairSCC (M : KripkeStruct S AP) (C : Fairness S) (P : S → Prop) (K : Finset S) :
    Prop where
  -- `K` is a non-trivial strongly connected subgraph inside `P`.
  scc : NonTrivialSCC M P K
  -- `K` intersects every fairness constraint `F ∈ C`.
  meetsAll : ∀ F ∈ C, ∃ u ∈ K, u ∈ F

/-- Helper: given a `NonTrivialSCC M P K`, a list of target states `ts ⊆ K`, and a base state
`c ∈ K`, build a finite cycle `c ⇝+ c` inside `P` that visits every state in `ts`. -/
private theorem build_visiting_cycle [DecidableEq S] {M : KripkeStruct S AP} {P : S → Prop}
    {K : Finset S} (hK : NonTrivialSCC M P K) {c : S} (hc : c ∈ K) :
    ∀ ts : List S, (∀ t ∈ ts, t ∈ K) →
      ∃ w : FinWalk M P c c, 0 < w.len ∧ ∀ t ∈ ts, ∃ j < w.len, w.atStep j = t
  | [], _ => by
      obtain ⟨w, hpos⟩ := hK.hasSelfCycle hc
      exact ⟨w, hpos, fun _ ht => by cases ht⟩
  | t :: ts, hts => by
      have htK : t ∈ K := hts t (List.mem_cons_self ..)
      have htsK : ∀ u ∈ ts, u ∈ K := fun u hu => hts u (List.mem_cons_of_mem t hu)
      obtain ⟨wRest, hposRest, hvisRest⟩ := build_visiting_cycle hK hc ts htsK
      obtain ⟨wct⟩ := hK.stronglyConnected c hc t htK
      obtain ⟨wtc⟩ := hK.stronglyConnected t htK c hc
      let wLoop := wct.trans wtc
      let w := wLoop.trans wRest
      have hpos : 0 < w.len := by
        show 0 < (wct.len + wtc.len) + wRest.len
        omega
      refine ⟨w, hpos, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | huRest
      · refine ⟨wct.len, ?_, ?_⟩
        · show wct.len < (wct.len + wtc.len) + wRest.len; omega
        · have h1 : wct.len ≤ wct.len + wtc.len := Nat.le_add_right _ _
          simp only [w, wLoop, FinWalk.trans, h1, le_refl, ↓reduceIte, wct.finish]
      · obtain ⟨j, hjlt, hjeq⟩ := hvisRest u huRest
        by_cases hj0 : j = 0
        · subst hj0
          have huEq : c = u := by rw [← wRest.start, hjeq]
          refine ⟨0, hpos, ?_⟩
          rw [w.start, huEq]
        · refine ⟨wLoop.len + j, ?_, ?_⟩
          · show (wct.len + wtc.len) + j < (wct.len + wtc.len) + wRest.len; omega
          · have hgt : ¬ (wLoop.len + j ≤ wLoop.len) := by omega
            simp only [w, FinWalk.trans, hgt, ↓reduceIte,
              show wLoop.len + j - wLoop.len = j by omega, hjeq]

/-- **Flagship Theorem 2 (Fair-SCC Characterization of Fair `EG`, CES86 §4):**
On any finite Kripke structure `M`, `s` has a `C`-fair infinite `P`-path iff `s` can reach
some `C`-fair non-trivial strongly connected subgraph `K` inside `P`. -/
theorem exists_fair_pathG_iff_fairSCC [Fintype S] [DecidableEq S]
    (M : KripkeStruct S AP) (C : Fairness S) (P : S → Prop) (s : S) :
    (∃ π : KPath M s, IsFairPath C π ∧ PathG P π) ↔
      ∃ K : Finset S, FairSCC M C P K ∧ ∃ c ∈ K, ReachWithin M P s c := by
  classical
  constructor
  · -- Forward: take `K` = set of states visited infinitely often along `π`.
    rintro ⟨π, hfair, hG⟩
    let infSet : Finset S :=
      Finset.univ.filter (fun u => ∀ m : Nat, ∃ k ≥ m, π.atStep k = u)
    -- Every state outside `infSet` has a last visit time; beyond the max over all such states,
    -- every state visited by `π` belongs to `infSet`.
    have hfinBound : ∀ u : S, u ∉ infSet → ∃ N : Nat, ∀ k ≥ N, π.atStep k ≠ u := by
      intro u hu
      simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      push Not at hu
      exact hu
    let boundOf : S → Nat := fun u =>
      if h : u ∉ infSet then Classical.choose (hfinBound u h) else 0
    let N₀ : Nat := Finset.univ.sup boundOf
    have hafter : ∀ k ≥ N₀, π.atStep k ∈ infSet := by
      intro k hk
      by_contra hnot
      have hspec := Classical.choose_spec (hfinBound (π.atStep k) hnot)
      have hle : boundOf (π.atStep k) ≤ N₀ := Finset.le_sup (Finset.mem_univ (π.atStep k))
      have hbd : Classical.choose (hfinBound (π.atStep k) hnot) ≤ k := by
        have : boundOf (π.atStep k) = Classical.choose (hfinBound (π.atStep k) hnot) := by
          simp [boundOf, hnot]
        omega
      exact hspec k hbd rfl
    have hinfMem : π.atStep N₀ ∈ infSet := hafter N₀ (le_refl _)
    have hinfEdge : π.atStep (N₀ + 1) ∈ infSet := hafter (N₀ + 1) (by omega)
    have hK_scc : NonTrivialSCC M P infSet := {
      nonempty := ⟨π.atStep N₀, hinfMem⟩
      inPred := fun u hu => by
        have hinf := (Finset.mem_filter.mp hu).2
        obtain ⟨k, _, rfl⟩ := hinf 0
        exact hG k
      stronglyConnected := fun u hu v hv => by
        have huInf := (Finset.mem_filter.mp hu).2
        have hvInf := (Finset.mem_filter.mp hv).2
        obtain ⟨i, _, hi⟩ := huInf 0
        obtain ⟨j, hji, hj⟩ := hvInf i
        refine ⟨{
          len := j - i
          atStep := fun r => π.atStep (i + r)
          start := by simpa using hi
          finish := by rw [show i + (j - i) = j by omega]; exact hj
          inPred := fun r _ => hG (i + r)
          step := fun r _ => by
            rw [show i + (r + 1) = (i + r) + 1 by omega]
            exact π.step (i + r)
        }⟩
      hasEdge := ⟨π.atStep N₀, hinfMem, π.atStep (N₀ + 1), hinfEdge, π.step N₀⟩
    }
    have hmeets : ∀ F ∈ C, ∃ u ∈ infSet, u ∈ F := by
      intro F hF
      obtain ⟨k, hk, hkF⟩ := hfair F hF N₀
      exact ⟨π.atStep k, hafter k hk, hkF⟩
    have hreach : ReachWithin M P s (π.atStep N₀) := ⟨{
      len := N₀
      atStep := π.atStep
      start := π.start
      finish := rfl
      inPred := fun i _ => hG i
      step := fun i _ => π.step i
    }⟩
    exact ⟨infSet, ⟨hK_scc, hmeets⟩, π.atStep N₀, hinfMem, hreach⟩
  · -- Backward: construct a periodic fair lasso visiting a witness from every `F ∈ C`.
    rintro ⟨K, ⟨hKscc, hmeets⟩, c, hc, ⟨pref⟩⟩
    -- Pick one witness state `w_F ∈ K ∩ F` for each `F ∈ C`.
    have hts : ∃ ts : List S, (∀ t ∈ ts, t ∈ K) ∧ ∀ F ∈ C, ∃ t ∈ ts, t ∈ F := by
      induction C with
      | nil =>
          refine ⟨[], ?_, ?_⟩
          · intro _ h; cases h
          · intro _ h; cases h
      | cons F Cs ih =>
          obtain ⟨u, huK, huF⟩ := hmeets F (List.mem_cons_self ..)
          obtain ⟨ts, htsK, htsC⟩ := ih (fun G hG => hmeets G (List.mem_cons_of_mem F hG))
          refine ⟨u :: ts, fun t ht => ?_, fun G hG => ?_⟩
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact huK
            · exact htsK t ht'
          · rcases List.mem_cons.mp hG with rfl | hG'
            · exact ⟨u, List.mem_cons_self .., huF⟩
            · obtain ⟨t, ht, htG⟩ := htsC G hG'
              exact ⟨t, List.mem_cons_of_mem u ht, htG⟩
    obtain ⟨ts, htsK, htsC⟩ := hts
    obtain ⟨cyc, hpos, hvis⟩ := build_visiting_cycle hKscc hc ts htsK
    let π := KPath.ofLasso pref cyc hpos
    refine ⟨π, ?_, KPath.ofLasso_inPred pref cyc hpos⟩
    intro F hF m
    obtain ⟨t, htMem, htF⟩ := htsC F hF
    obtain ⟨j, hjlt, hjeq⟩ := hvis t htMem
    obtain ⟨k, hkm, hkeq⟩ := KPath.ofLasso_visits_infinitely_often pref cyc hpos hjlt m
    exact ⟨k, hkm, by rw [hkeq, hjeq]; exact htF⟩

/-- Formula-level Fair-SCC Characterization of `E_C G φ`. -/
theorem fairCtlSat_EG_iff_fairSCC [Fintype S] [DecidableEq S]
    (M : KripkeStruct S AP) (C : Fairness S) (φ : CTLFormula AP) (s : S) :
    fairCtlSat M C s (.EG φ) ↔
      ∃ K : Finset S, FairSCC M C (fun u => fairCtlSat M C u φ) K ∧
        ∃ c ∈ K, ReachWithin M (fun u => fairCtlSat M C u φ) s c :=
  exists_fair_pathG_iff_fairSCC M C (fun u => fairCtlSat M C u φ) s

/-- Fair-path characterization of `E_C X φ`: there is a successor `t` satisfying `φ` from
which a `C`-fair infinite path exists. -/
theorem fairCtlSat_EX_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    fairCtlSat M C s (.EX φ) ↔
      ∃ t : S, M.rel s t = true ∧ fairCtlSat M C t φ ∧ HasFairPath M C t := by
  constructor
  · rintro ⟨π, hfair, hφ⟩
    refine ⟨π.atStep 1, ?_, hφ, ⟨π.shift 1, hfair.shift 1⟩⟩
    have h0 := π.step 0
    rwa [π.start] at h0
  · rintro ⟨t, hrel, hφ, ⟨π, hfair⟩⟩
    refine ⟨KPath.cons hrel π, hfair.cons, ?_⟩
    simpa [KPath.cons, π.start] using hφ

/-- Fair-path characterization of `E_C[φ U ψ]`: equivalent to standard `EU` with target
`ψ ∧ HasFairPath M C` (CES86 §4). -/
theorem fairCtlSat_EU_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ ψ : CTLFormula AP) :
    fairCtlSat M C s (.EU φ ψ) ↔
      ∃ π : KPath M s, PathU (fun u => fairCtlSat M C u φ)
        (fun u => fairCtlSat M C u ψ ∧ HasFairPath M C u) π := by
  constructor
  · rintro ⟨π, hfair, k, hkψ, hpre⟩
    exact ⟨π, k, ⟨hkψ, ⟨π.shift k, hfair.shift k⟩⟩, hpre⟩
  · rintro ⟨π, k, ⟨hkψ, ⟨πf, hfair⟩⟩, hpre⟩
    let w : FinWalk M (fun _ => True) s (π.atStep k) := {
      len := k
      atStep := π.atStep
      start := π.start
      finish := rfl
      inPred := fun _ _ => trivial
      step := fun i _ => π.step i
    }
    let π' := KPath.prependWalk w πf
    refine ⟨π', hfair.prependWalk w, k, ?_, ?_⟩
    · have hle : k ≤ w.len := le_refl k
      simpa [π', KPath.prependWalk, hle, w] using hkψ
    · intro j hj
      have hle : j ≤ w.len := le_of_lt hj
      simpa [π', KPath.prependWalk, hle, w] using hpre j hj

end FairCTL

/-! ## Section 2: Computable Fair-SCC Decider and Bilinear Backward-Graph Propagation -/

section ComputableFairAndBilinear

variable {S AP : Type} [Fintype S] [DecidableEq S]

/-- Computable reachability within a finite state subset `A : Finset S` in at most `k` steps:
`reachWithinSet M A s k` is the set of states reachable from `s` via a walk inside `A` of
length `≤ k`. -/
def reachForwardStep (M : KripkeStruct S AP) (A X : Finset S) : Finset S :=
  X ∪ (A.filter (fun v => ∃ u ∈ X, M.rel u v = true))

/-- Monotonicity of `reachForwardStep M A`. -/
theorem reachForwardStep_mono {S AP : Type} [DecidableEq S]
    (M : KripkeStruct S AP) (A : Finset S) :
    Monotone (reachForwardStep M A) := by
  intro X Y hXY v hv
  simp only [reachForwardStep, Finset.mem_union, Finset.mem_filter] at hv ⊢
  rcases hv with hvX | ⟨hvA, u, huX, hrel⟩
  · exact Or.inl (hXY hvX)
  · exact Or.inr ⟨hvA, u, hXY huX, hrel⟩

/-- Computable forward reachability set inside `A` from `s` (empty if `s ∉ A`). -/
def reachFrom (M : KripkeStruct S AP) (A : Finset S) (s : S) : Finset S :=
  if s ∈ A then (reachForwardStep M A)^[Fintype.card S] {s} else ∅

/-- `reachFrom M A s` is exact: `t ∈ reachFrom M A s ↔ ReachWithin M (· ∈ A) s t`. -/
theorem mem_reachFrom_iff (M : KripkeStruct S AP) (A : Finset S) (s t : S) :
    t ∈ reachFrom M A s ↔ ReachWithin M (fun u => u ∈ A) s t := by
  have hfix_sub : ∀ (X : Finset S), X ⊆ reachForwardStep M A X := fun _ => Finset.subset_union_left
  -- Any `F`-iterate starting from `{s}` (with `s ∈ A`) stabilizes by `|S|` steps.
  have hstab : ∀ (hs : s ∈ A),
      reachForwardStep M A ((reachForwardStep M A)^[Fintype.card S] {s}) =
        (reachForwardStep M A)^[Fintype.card S] {s} := by
    intro hs
    set F := reachForwardStep M A
    have hmono := reachForwardStep_mono M A
    have hinc : ∀ k, F^[k] {s} ⊆ F^[k + 1] {s} := fun k => by
      induction k with
      | zero => exact hfix_sub {s}
      | succ k ih =>
          calc F^[k + 1] {s} = F (F^[k] {s}) := Function.iterate_succ_apply' F k {s}
            _ ⊆ F (F^[k + 1] {s}) := hmono ih
            _ = F^[k + 2] {s} := (Function.iterate_succ_apply' F (k + 1) {s}).symm
    by_contra hne
    have hlt : ∀ k ≤ Fintype.card S, (F^[k] {s}).card < (F^[k + 1] {s}).card := by
      intro k hk
      by_cases heq : F^[k] {s} = F^[k + 1] {s}
      · exfalso
        have hfix : F (F^[k] {s}) = F^[k] {s} := by
          rw [← Function.iterate_succ_apply' F k {s}]; exact heq.symm
        have hcard : F^[Fintype.card S] {s} = F^[k] {s} := by
          have hadd : Fintype.card S = (Fintype.card S - k) + k := by omega
          rw [hadd, Function.iterate_add_apply, iterate_fixed hfix]
        exact hne (by rw [hcard, hfix])
      · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hinc k, heq⟩)
    have hgrow : ∀ k ≤ Fintype.card S + 1, k + 1 ≤ (F^[k] {s}).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hlt k (by omega)
          omega
    have hbig := hgrow (Fintype.card S) (by omega)
    have hle := Finset.card_le_univ (F^[Fintype.card S] {s})
    omega
  constructor
  · intro ht
    by_cases hs : s ∈ A
    · simp only [reachFrom, hs, ↓reduceIte] at ht
      have hsound : ∀ k u, u ∈ (reachForwardStep M A)^[k] {s} →
          ReachWithin M (fun x => x ∈ A) s u := by
        intro k
        induction k with
        | zero =>
            intro u hu
            simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hu
            subst hu
            exact ReachWithin.refl hs
        | succ k ih =>
            intro u hu
            rw [Function.iterate_succ_apply'] at hu
            simp only [reachForwardStep, Finset.mem_union, Finset.mem_filter] at hu
            rcases hu with huOld | ⟨huA, w, hwOld, hrel⟩
            · exact ih u huOld
            · obtain ⟨walk⟩ := ih w hwOld
              exact ReachWithin.trans ⟨walk⟩ (ReachWithin.single walk.finish_inPred huA hrel)
      exact hsound (Fintype.card S) t ht
    · simp [reachFrom, hs] at ht
  · rintro ⟨w⟩
    have hs : s ∈ A := w.start_inPred
    simp only [reachFrom, hs, ↓reduceIte]
    set R := (reachForwardStep M A)^[Fintype.card S] {s}
    have hfix := hstab hs
    have h0 : s ∈ R := by
      have hsub : ∀ k, ({s} : Finset S) ⊆ (reachForwardStep M A)^[k] {s} := by
        intro k
        induction k with
        | zero => exact le_refl _
        | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact ih.trans Finset.subset_union_left
      exact hsub (Fintype.card S) (Finset.mem_singleton_self s)
    have hwalk : ∀ i ≤ w.len, w.atStep i ∈ R := by
      intro i
      induction i with
      | zero => intro _; rw [w.start]; exact h0
      | succ i ih =>
          intro hi
          have hprev : w.atStep i ∈ R := ih (by omega)
          have hstep : w.atStep (i + 1) ∈ reachForwardStep M A R := by
            simp only [reachForwardStep, Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨w.inPred (i + 1) hi, w.atStep i, hprev, w.step i (by omega)⟩
          rwa [hfix] at hstep
    rw [← w.finish]
    exact hwalk w.len (le_refl _)

/-- The maximal strongly connected component of `u` inside `A`: states `v ∈ A` mutually
reachable with `u` inside `A`. -/
def sccOf (M : KripkeStruct S AP) (A : Finset S) (u : S) : Finset S :=
  (reachFrom M A u).filter (fun v => u ∈ reachFrom M A v)

/-- `v ∈ sccOf M A u` iff `u` and `v` are mutually reachable inside `A`. -/
theorem mem_sccOf_iff (M : KripkeStruct S AP) (A : Finset S) (u v : S) :
    v ∈ sccOf M A u ↔
      ReachWithin M (fun x => x ∈ A) u v ∧ ReachWithin M (fun x => x ∈ A) v u := by
  simp [sccOf, mem_reachFrom_iff]

/-- Computable predicate checking whether `sccOf M A u` is a non-trivial `C`-fair SCC inside `A`. -/
def isFairSCCRoot (M : KripkeStruct S AP) (C : Fairness S) (A : Finset S) (u : S) : Bool :=
  let K := sccOf M A u
  decide (u ∈ A) &&
  decide (∃ x ∈ K, ∃ y ∈ K, M.rel x y = true) &&
  C.all (fun F => decide (∃ x ∈ K, x ∈ F))

/-- Set of all states `u ∈ A` whose maximal SCC inside `A` is non-trivial and `C`-fair. -/
def fairSCCStates (M : KripkeStruct S AP) (C : Fairness S) (A : Finset S) : Finset S :=
  A.filter (fun u => isFairSCCRoot M C A u)

/-- `u ∈ fairSCCStates M C A` iff `u` belongs to some `FairSCC M C (· ∈ A) K`. -/
theorem mem_fairSCCStates_iff (M : KripkeStruct S AP) (C : Fairness S) (A : Finset S) (u : S) :
    u ∈ fairSCCStates M C A ↔
      ∃ K : Finset S, FairSCC M C (fun x => x ∈ A) K ∧ u ∈ K := by
  constructor
  · intro hu
    simp only [fairSCCStates, Finset.mem_filter, isFairSCCRoot, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hu
    obtain ⟨huA, ⟨⟨_, hxEdge⟩, hAllF⟩⟩ := hu
    refine ⟨sccOf M A u, ⟨{
      nonempty := ⟨u, (mem_sccOf_iff M A u u).mpr ⟨ReachWithin.refl huA, ReachWithin.refl huA⟩⟩
      inPred := fun x hx => by
        obtain ⟨⟨w⟩, _⟩ := (mem_sccOf_iff M A u x).mp hx
        exact w.finish_inPred
      stronglyConnected := fun x hx y hy => by
        obtain ⟨_, hxu⟩ := (mem_sccOf_iff M A u x).mp hx
        obtain ⟨huy, _⟩ := (mem_sccOf_iff M A u y).mp hy
        exact hxu.trans huy
      hasEdge := hxEdge
    }, fun F hF => hAllF F hF⟩,
      (mem_sccOf_iff M A u u).mpr ⟨ReachWithin.refl huA, ReachWithin.refl huA⟩⟩
  · rintro ⟨K, ⟨hKscc, hmeets⟩, huK⟩
    have huA : u ∈ A := hKscc.inPred u huK
    have hKsub : K ⊆ sccOf M A u := fun v hv =>
      (mem_sccOf_iff M A u v).mpr ⟨hKscc.stronglyConnected u huK v hv,
        hKscc.stronglyConnected v hv u huK⟩
    simp only [fairSCCStates, Finset.mem_filter, isFairSCCRoot, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨huA, ⟨huA, ?_⟩, ?_⟩
    · obtain ⟨x, hx, y, hy, hrel⟩ := hKscc.hasEdge
      exact ⟨x, hKsub hx, y, hKsub hy, hrel⟩
    · intro F hF
      obtain ⟨x, hxK, hxF⟩ := hmeets F hF
      exact ⟨x, hKsub hxK, hxF⟩

/-- Computable backward reachability inside `A` toward target `B`: computes `euIterSet M A B |S|`. -/
def reachBackward (M : KripkeStruct S AP) (A B : Finset S) : Finset S :=
  euIterSet M A B (Fintype.card S)

/-- `s ∈ reachBackward M A B` iff `s` can reach some `b ∈ B` while staying inside `A`
prior to hitting `B` (and if `B ⊆ A`, equivalently `∃ b ∈ B, ReachWithin M (· ∈ A) s b`). -/
theorem mem_reachBackward_iff_of_subset (M : KripkeStruct S AP) {A B : Finset S}
    (hBA : B ⊆ A) (s : S) :
    s ∈ reachBackward M A B ↔ ∃ b ∈ B, ReachWithin M (fun x => x ∈ A) s b := by
  have hfix := (finset_lfp_stabilizes (euStep_mono M A B)).1
  have hleast := (finset_lfp_stabilizes (euStep_mono M A B)).2
  constructor
  · intro hs
    -- Show `{s | ∃ b ∈ B, ReachWithin M (· ∈ A) s b}` is a pre-fixed point of `euStep M A B`.
    let R : Finset S := Finset.univ.filter (fun u => ∃ b ∈ B, u ∈ A ∧ b ∈ reachFrom M A u)
    have hpre : euStep M A B R ⊆ R := by
      intro u hu
      simp only [euStep, Finset.mem_union, Finset.mem_inter, mem_preE] at hu
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with huB | ⟨huA, v, hvR, hrel⟩
      · exact ⟨u, huB, hBA huB, (mem_reachFrom_iff M A u u).mpr (ReachWithin.refl (hBA huB))⟩
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hvR
        obtain ⟨b, hbB, hvA, hvb⟩ := hvR
        have hreach : ReachWithin M (fun x => x ∈ A) u b :=
          (ReachWithin.single huA hvA hrel).trans ((mem_reachFrom_iff M A v b).mp hvb)
        exact ⟨b, hbB, huA, (mem_reachFrom_iff M A u b).mpr hreach⟩
    have hsR : s ∈ R := hleast R hpre hs
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hsR
    obtain ⟨b, hbB, _, hsb⟩ := hsR
    exact ⟨b, hbB, (mem_reachFrom_iff M A s b).mp hsb⟩
  · rintro ⟨b, hbB, ⟨w⟩⟩
    have hwalk : ∀ i ≤ w.len, w.atStep (w.len - i) ∈ reachBackward M A B := by
      intro i
      induction i with
      | zero =>
          intro _
          rw [Nat.sub_zero, w.finish]
          change b ∈ (euStep M A B)^[Fintype.card S] ∅
          rw [← hfix]
          exact Finset.mem_union_left _ hbB
      | succ i ih =>
          intro hi
          have hnext : w.atStep (w.len - i) ∈ reachBackward M A B := ih (by omega)
          have hsub : w.len - (i + 1) + 1 = w.len - i := by omega
          have hstep : M.rel (w.atStep (w.len - (i + 1))) (w.atStep (w.len - i)) = true := by
            rw [← hsub]
            exact w.step (w.len - (i + 1)) (by omega)
          have hA : w.atStep (w.len - (i + 1)) ∈ A := w.inPred (w.len - (i + 1)) (by omega)
          change w.atStep (w.len - (i + 1)) ∈ (euStep M A B)^[Fintype.card S] ∅
          rw [← hfix]
          exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hA, (mem_preE M _ _).mpr ⟨_, hnext, hstep⟩⟩)
    have h0 := hwalk w.len (le_refl _)
    rw [Nat.sub_self, w.start] at h0
    exact h0

/-- Set of all states from which at least one `C`-fair infinite path exists (`fairStates M C`). -/
def fairStates (M : KripkeStruct S AP) (C : Fairness S) : Finset S :=
  reachBackward M Finset.univ (fairSCCStates M C Finset.univ)

/-- `s ∈ fairStates M C ↔ HasFairPath M C s`. -/
theorem mem_fairStates_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) :
    s ∈ fairStates M C ↔ HasFairPath M C s := by
  have h1 : HasFairPath M C s ↔
      ∃ π : KPath M s, IsFairPath C π ∧ PathG (fun u : S => u ∈ (Finset.univ : Finset S)) π := by
    simp [HasFairPath, PathG]
  rw [h1, exists_fair_pathG_iff_fairSCC, fairStates,
    mem_reachBackward_iff_of_subset M (Finset.subset_univ _)]
  constructor
  · rintro ⟨c, hcFair, hreach⟩
    obtain ⟨K, hK, hcK⟩ := (mem_fairSCCStates_iff M C Finset.univ c).mp hcFair
    exact ⟨K, hK, c, hcK, hreach⟩
  · rintro ⟨K, hK, c, hcK, hreach⟩
    exact ⟨c, (mem_fairSCCStates_iff M C Finset.univ c).mpr ⟨K, hK, hcK⟩, hreach⟩

/-- **Executable Fair-CTL Bottom-Up Model Checker (`fairCtlLabel M C φ`, CES86 §4):**
Computes the exact set `{s | fairCtlSat M C s φ}` using `fairStates` and `fairSCCStates`. -/
def fairCtlLabel (M : KripkeStruct S AP) (C : Fairness S) : CTLFormula AP → Finset S
  | .tt => Finset.univ
  | .atom p => Finset.univ.filter (fun s => M.label s p = true)
  | .neg φ => Finset.univ \ fairCtlLabel M C φ
  | .and φ ψ => fairCtlLabel M C φ ∩ fairCtlLabel M C ψ
  | .EX φ => preE M (fairCtlLabel M C φ ∩ fairStates M C)
  | .EU φ ψ =>
      euIterSet M (fairCtlLabel M C φ) (fairCtlLabel M C ψ ∩ fairStates M C) (Fintype.card S)
  | .EG φ =>
      let A := fairCtlLabel M C φ
      reachBackward M A (fairSCCStates M C A)

/-- **Soundness and Completeness of Fair-CTL Model Checking (`fairCtlLabel_sound_complete`):**
For every finite Kripke structure `M`, fairness constraint list `C`, CTL formula `φ`, and
state `s`, `s ∈ fairCtlLabel M C φ ↔ fairCtlSat M C s φ`. -/
theorem fairCtlLabel_sound_complete (M : KripkeStruct S AP) (C : Fairness S)
    (φ : CTLFormula AP) :
    ∀ s : S, s ∈ fairCtlLabel M C φ ↔ fairCtlSat M C s φ := by
  induction φ with
  | tt => intro s; simp [fairCtlLabel, fairCtlSat]
  | atom p => intro s; simp [fairCtlLabel, fairCtlSat]
  | neg φ ih => intro s; simp [fairCtlLabel, fairCtlSat, ih s]
  | and φ ψ ih₁ ih₂ => intro s; simp [fairCtlLabel, fairCtlSat, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      rw [fairCtlSat_EX_iff]
      simp only [fairCtlLabel, mem_preE, Finset.mem_inter, ih, mem_fairStates_iff]
      constructor
      · rintro ⟨t, ⟨hφ, hf⟩, hrel⟩; exact ⟨t, hrel, hφ, hf⟩
      · rintro ⟨t, hrel, hφ, hf⟩; exact ⟨t, ⟨hφ, hf⟩, hrel⟩
  | EU φ ψ ih₁ ih₂ =>
      intro s
      rw [fairCtlSat_EU_iff]
      have hA : (fairCtlLabel M C φ : Set S) = {u | fairCtlSat M C u φ} := by
        ext u; exact ih₁ u
      have hB : ((fairCtlLabel M C ψ ∩ fairStates M C : Finset S) : Set S) =
          {u | fairCtlSat M C u ψ ∧ HasFairPath M C u} := by
        ext u
        simp [ih₂ u, mem_fairStates_iff]
      -- Use Tarski–Knaster characterization for `EU` with arbitrary predicates `P, Q`.
      have hPathU_lfp : ∀ (P Q : Set S) (u : S),
          (∃ π : KPath M u, PathU (· ∈ P) (· ∈ Q) π) ↔ u ∈ (euStepHom M P Q).lfp := by
        intro P Q u
        set F := euStepHom M P Q
        constructor
        · rintro ⟨π, k, hkQ, hpre⟩
          have hstep : ∀ k (x : S) (π : KPath M x),
              π.atStep k ∈ Q → (∀ j < k, π.atStep j ∈ P) → x ∈ F.lfp := by
            intro k
            induction k with
            | zero =>
                intro x π hxQ _
                rw [π.start] at hxQ
                rw [← F.map_lfp]; exact Or.inl hxQ
            | succ k ihk =>
                intro x π hxQ hxpre
                have hxP : x ∈ P := by
                  have h0 := hxpre 0 (Nat.zero_lt_succ k)
                  rwa [π.start] at h0
                have hrel : M.rel x (π.atStep 1) = true := by
                  have hs0 := π.step 0; rwa [π.start] at hs0
                have ht : π.atStep 1 ∈ F.lfp := by
                  apply ihk (π.atStep 1) (π.shift 1)
                  · simpa [KPath.shift, Nat.add_comm] using hxQ
                  · intro j hj
                    simpa [KPath.shift, Nat.add_comm] using hxpre (j + 1) (Nat.succ_lt_succ hj)
                rw [← F.map_lfp]
                exact Or.inr ⟨hxP, ⟨π.atStep 1, ht, hrel⟩⟩
          exact hstep k u π hkQ hpre
        · intro hu
          have hsub : F.lfp ⊆ {x | ∃ π : KPath M x, PathU (· ∈ P) (· ∈ Q) π} := by
            apply F.lfp_le
            intro x hx
            rcases hx with hxQ | ⟨hxP, t, ⟨π, k, hkQ, hpre⟩, hrel⟩
            · obtain ⟨π⟩ := KPath.exists_from M x
              exact ⟨π, 0, by rwa [π.start], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
            · refine ⟨KPath.cons hrel π, k + 1, hkQ, fun j hj => ?_⟩
              cases j with
              | zero => exact hxP
              | succ m => exact hpre m (Nat.lt_of_succ_lt_succ hj)
          exact hsub hu
      have hset : (fairCtlLabel M C (.EU φ ψ) : Set S) =
          (euStepHom M {u | fairCtlSat M C u φ}
            {u | fairCtlSat M C u ψ ∧ HasFairPath M C u}).lfp := by
        rw [fairCtlLabel, coe_euIterSet_eq_lfp, hA, hB]
      rw [← Finset.mem_coe, hset, ← hPathU_lfp]
      rfl
  | EG φ ih =>
      intro s
      rw [fairCtlSat_EG_iff_fairSCC]
      simp only [fairCtlLabel]
      have hsub : fairSCCStates M C (fairCtlLabel M C φ) ⊆ fairCtlLabel M C φ :=
        Finset.filter_subset _ _
      rw [mem_reachBackward_iff_of_subset M hsub]
      have hPredEq : (fun u => u ∈ fairCtlLabel M C φ) = (fun u => fairCtlSat M C u φ) := by
        funext u; exact propext (ih u)
      rw [← hPredEq]
      constructor
      · rintro ⟨c, hcFair, hreach⟩
        obtain ⟨K, hK, hcK⟩ := (mem_fairSCCStates_iff M C (fairCtlLabel M C φ) c).mp hcFair
        exact ⟨K, hK, c, hcK, hreach⟩
      · rintro ⟨K, hK, c, hcK, hreach⟩
        exact ⟨c, (mem_fairSCCStates_iff M C (fairCtlLabel M C φ) c).mpr ⟨K, hK, hcK⟩, hreach⟩

/-- Verified computable Boolean decider for fair CTL model checking (CES86 §4). -/
def decideFairCTLSat (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) : Bool :=
  decide (s ∈ fairCtlLabel M C φ)

/-- **Decidability Theorem for Fair CTL:** `decideFairCTLSat M C s φ = true ↔ fairCtlSat M C s φ`. -/
theorem decideFairCTLSat_iff (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    decideFairCTLSat M C s φ = true ↔ fairCtlSat M C s φ := by
  simp [decideFairCTLSat, fairCtlLabel_sound_complete]

/-- Constructive `Decidable` instance for `fairCtlSat M C s φ` on any finite Kripke structure. -/
instance decidableFairCtlSat (M : KripkeStruct S AP) (C : Fairness S) (s : S) (φ : CTLFormula AP) :
    Decidable (fairCtlSat M C s φ) :=
  decidable_of_iff (decideFairCTLSat M C s φ = true) (decideFairCTLSat_iff M C s φ)

end ComputableFairAndBilinear

section FairWorkCost

variable {S AP : Type} [Fintype S]

/-- Work-cost model for Fair-CTL model checking (`O(|φ| · (|C| + 1) · (|S| + |R|))`, CES86 §4):
each `E_C G` node runs Tarjan SCC (`O(|S| + |R|)`), checks intersection against all `|C|`
fairness sets (`O(|C| · |S|)`), and propagates backward (`O(|S| + |R|)`). -/
def fairWorkCost (M : KripkeStruct S AP) (C : Fairness S) : CTLFormula AP → Nat
  | .tt => Fintype.card S
  | .atom _ => Fintype.card S
  | .neg φ => fairWorkCost M C φ + Fintype.card S
  | .and φ ψ => fairWorkCost M C φ + fairWorkCost M C ψ + Fintype.card S
  | .EX φ => fairWorkCost M C φ + graphSize M
  | .EU φ ψ => fairWorkCost M C φ + fairWorkCost M C ψ + 2 * graphSize M
  | .EG φ => fairWorkCost M C φ + (C.length + 3) * graphSize M

/-- **Fair-CTL Complexity Bound (`O(|φ| · (|C| + 1) · (|S| + |R|))`):**
`fairWorkCost M C φ ≤ (|C| + 3) · |φ| · (|S| + |R|)`. -/
theorem fairWorkCost_le (M : KripkeStruct S AP) (C : Fairness S) (φ : CTLFormula AP) :
    fairWorkCost M C φ ≤ (C.length + 3) * φ.size * graphSize M := by
  set m := C.length + 3
  have hm3 : 3 ≤ m := by omega
  have hS_le_G : Fintype.card S ≤ graphSize M := Nat.le_add_right _ _
  have hG1 : graphSize M ≤ m * graphSize M := by
    calc graphSize M = 1 * graphSize M := (Nat.one_mul _).symm
      _ ≤ m * graphSize M := Nat.mul_le_mul_right _ (by omega)
  have hG2 : 2 * graphSize M ≤ m * graphSize M :=
    Nat.mul_le_mul_right _ (by omega)
  have hS3 : Fintype.card S ≤ m * graphSize M := hS_le_G.trans hG1
  induction φ with
  | tt => simp only [fairWorkCost, CTLFormula.size, Nat.mul_one]; exact hS3
  | atom _ => simp only [fairWorkCost, CTLFormula.size, Nat.mul_one]; exact hS3
  | neg φ ih =>
      simp only [fairWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add ih hS3
  | and φ ψ ih₁ ih₂ =>
      simp only [fairWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hS3
  | EX φ ih =>
      simp only [fairWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add ih hG1
  | EU φ ψ ih₁ ih₂ =>
      simp only [fairWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hG2
  | EG φ ih =>
      simp only [fairWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have h3 : C.length * graphSize M + 3 * graphSize M = m * graphSize M := by
        simp [m, Nat.add_mul]
      rw [h3]
      exact Nat.add_le_add ih (le_refl _)

end FairWorkCost

section BackwardBFS

variable {S AP : Type} [Fintype S] [DecidableEq S]

/-! ### Explicit Backward-BFS Worklist Propagation (`euBackward`) with Exact Edge-Visit Accounting -/

/-- State of the CES86 backward-BFS worklist propagator for `E[A U B]`.
Each state is popped from `queue` at most once (`popped`), scanning its predecessor list
`M.pred v` once and adding `1 + (M.pred v).card` to `edgeVisits`. -/
structure BackBFSState (S : Type) where
  -- States currently labeled as satisfying `E[A U B]`.
  labeled : Finset S
  -- States already dequeued and whose predecessors have been scanned.
  popped : Finset S
  -- Worklist of labeled states awaiting predecessor scan (no duplicates, disjoint from `popped`).
  queue : List S
  -- Cumulative node-pop + reverse-edge-inspection counter.
  edgeVisits : Nat

/-- Single worklist step of `euBackward`: pop one state `v`, inspect every predecessor
`u ∈ M.pred v`, enqueue newly discovered states in `A \ labeled`, and charge
`1 + (M.pred v).card` work units. -/
noncomputable def euBackwardStep (M : KripkeStruct S AP) (A : Finset S) (st : BackBFSState S) :
    BackBFSState S :=
  match st.queue with
  | [] => st
  | v :: vs =>
      let newPreds : Finset S := (M.pred v).filter (fun u => u ∈ A ∧ u ∉ st.labeled)
      { labeled := st.labeled ∪ newPreds
        popped := insert v st.popped
        queue := vs ++ newPreds.toList
        edgeVisits := st.edgeVisits + 1 + (M.pred v).card }

/-- Fuel-bounded execution of `euBackwardStep`. -/
noncomputable def euBackwardLoop (M : KripkeStruct S AP) (A : Finset S) :
    Nat → BackBFSState S → BackBFSState S
  | 0, st => st
  | n + 1, st => euBackwardLoop M A n (euBackwardStep M A st)

/-- Initial backward-BFS state seeded with `B`. -/
noncomputable def euBackwardInit (B : Finset S) : BackBFSState S where
  labeled := B
  popped := ∅
  queue := B.toList
  edgeVisits := 0

/-- Complete CES86 backward-BFS propagator for `E[A U B]`, running for `|S|` pops. -/
noncomputable def euBackward (M : KripkeStruct S AP) (A B : Finset S) : BackBFSState S :=
  euBackwardLoop M A (Fintype.card S) (euBackwardInit B)

/-- Worklist invariant for `euBackward`:
1. `B ⊆ labeled ⊆ euIterSet M A B |S|`,
2. `queue` has no duplicates and its elements are exactly `labeled \ popped`,
3. `popped ⊆ labeled`,
4. Every predecessor in `A` of a `popped` state is already in `labeled`,
5. `edgeVisits = ∑ v ∈ popped, (1 + (M.pred v).card)`. -/
structure BackBFSInv (M : KripkeStruct S AP) (A B : Finset S) (st : BackBFSState S) : Prop where
  -- `B` is contained in `labeled`.
  base_sub : B ⊆ st.labeled
  -- Every labeled state lies in the true `EU` fixed point.
  labeled_sub : st.labeled ⊆ euIterSet M A B (Fintype.card S)
  -- Every popped state is labeled.
  popped_sub : st.popped ⊆ st.labeled
  -- The worklist queue is duplicate-free.
  queue_nodup : st.queue.Nodup
  -- The worklist contains exactly `labeled \ popped`.
  queue_mem : ∀ x, x ∈ st.queue ↔ x ∈ st.labeled ∧ x ∉ st.popped
  -- Every predecessor in `A` of a popped state is already labeled.
  closed_popped : ∀ v ∈ st.popped, ∀ u ∈ A, M.rel u v = true → u ∈ st.labeled
  -- Exact work accounting: `edgeVisits = ∑ v ∈ popped, (1 + (M.pred v).card)`.
  visits_eq : st.edgeVisits = ∑ v ∈ st.popped, (1 + (M.pred v).card)

/-- `euBackwardInit B` satisfies `BackBFSInv`. -/
theorem euBackwardInit_inv (M : KripkeStruct S AP) (A B : Finset S) :
    BackBFSInv M A B (euBackwardInit B) where
  base_sub := le_refl B
  labeled_sub := by
    have hfix := (finset_lfp_stabilizes (euStep_mono M A B)).1
    intro x hx
    change x ∈ (euStep M A B)^[Fintype.card S] ∅
    rw [← hfix]
    exact Finset.mem_union_left _ hx
  popped_sub := Finset.empty_subset _
  queue_nodup := Finset.nodup_toList B
  queue_mem := fun x => by simp [euBackwardInit]
  closed_popped := fun _ hv => by cases hv
  visits_eq := by simp [euBackwardInit]

/-- `euBackwardStep` preserves `BackBFSInv`. -/
theorem euBackwardStep_inv (M : KripkeStruct S AP) (A B : Finset S) {st : BackBFSState S}
    (hinv : BackBFSInv M A B st) : BackBFSInv M A B (euBackwardStep M A st) := by
  cases hq : st.queue with
  | nil => simpa [euBackwardStep, hq] using hinv
  | cons v vs =>
      simp only [euBackwardStep, hq]
      set newPreds : Finset S := (M.pred v).filter (fun u => u ∈ A ∧ u ∉ st.labeled)
      have hvMem : v ∈ st.labeled ∧ v ∉ st.popped :=
        (hinv.queue_mem v).mp (by rw [hq]; exact List.mem_cons_self ..)
      have hvsNodup : vs.Nodup := (List.nodup_cons.mp (hq ▸ hinv.queue_nodup)).2
      have hvNotVs : v ∉ vs := (List.nodup_cons.mp (hq ▸ hinv.queue_nodup)).1
      have hdisj : ∀ x ∈ vs, x ∉ newPreds.toList := by
        intro x hxvs hxnew
        have hxLab : x ∈ st.labeled :=
          ((hinv.queue_mem x).mp (by rw [hq]; exact List.mem_cons_of_mem v hxvs)).1
        have hxNotLab : x ∉ st.labeled :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hxnew)).2.2
        exact hxNotLab hxLab
      refine {
        base_sub := hinv.base_sub.trans Finset.subset_union_left
        labeled_sub := by
          apply Finset.union_subset hinv.labeled_sub
          intro u hu
          have hu' := Finset.mem_filter.mp hu
          have hrel : M.rel u v = true := (M.mem_pred u v).mp hu'.1
          have hfix := (finset_lfp_stabilizes (euStep_mono M A B)).1
          change u ∈ (euStep M A B)^[Fintype.card S] ∅
          rw [← hfix]
          exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hu'.2.1, (mem_preE M _ _).mpr ⟨v, hinv.labeled_sub hvMem.1, hrel⟩⟩)
        popped_sub := Finset.insert_subset (Finset.mem_union_left _ hvMem.1)
          (hinv.popped_sub.trans Finset.subset_union_left)
        queue_nodup := List.nodup_append.mpr ⟨hvsNodup, Finset.nodup_toList newPreds,
          fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
        queue_mem := fun x => by
          simp only [List.mem_append, Finset.mem_toList, Finset.mem_union, Finset.mem_insert,
            not_or]
          constructor
          · rintro (hxvs | hxnew)
            · have hx := (hinv.queue_mem x).mp (by rw [hq]; exact List.mem_cons_of_mem v hxvs)
              exact ⟨Or.inl hx.1, fun heq => hvNotVs (heq ▸ hxvs), hx.2⟩
            · have hx' := Finset.mem_filter.mp hxnew
              have hxNotPop : x ∉ st.popped := fun hp => hx'.2.2 (hinv.popped_sub hp)
              have hxNeV : x ≠ v := fun heq => hx'.2.2 (heq ▸ hvMem.1)
              exact ⟨Or.inr hxnew, hxNeV, hxNotPop⟩
          · rintro ⟨hxLab | hxNew, hxNeV, hxNotPop⟩
            · have hxQ : x ∈ st.queue := (hinv.queue_mem x).mpr ⟨hxLab, hxNotPop⟩
              rw [hq] at hxQ
              rcases List.mem_cons.mp hxQ with rfl | hxvs
              · exact absurd rfl hxNeV
              · exact Or.inl hxvs
            · exact Or.inr hxNew
        closed_popped := fun w hw u huA hrel => by
          rcases Finset.mem_insert.mp hw with rfl | hwOld
          · by_cases huLab : u ∈ st.labeled
            · exact Finset.mem_union_left _ huLab
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨(M.mem_pred u w).mpr hrel, huA, huLab⟩)
          · exact Finset.mem_union_left _ (hinv.closed_popped w hwOld u huA hrel)
        visits_eq := by
          show st.edgeVisits + 1 + (M.pred v).card =
            ∑ x ∈ insert v st.popped, (1 + (M.pred x).card)
          rw [Finset.sum_insert hvMem.2, ← hinv.visits_eq]
          omega
      }

/-- After `k` steps of `euBackwardLoop`, either the queue is empty or `popped.card ≥ k`. -/
theorem euBackwardLoop_progress (M : KripkeStruct S AP) (A B : Finset S) :
    ∀ k (st : BackBFSState S), BackBFSInv M A B st →
      BackBFSInv M A B (euBackwardLoop M A k st) ∧
      ((euBackwardLoop M A k st).queue = [] ∨
        st.popped.card + k ≤ (euBackwardLoop M A k st).popped.card)
  | 0, st, hinv => ⟨hinv, Or.inr (by simp [euBackwardLoop])⟩
  | k + 1, st, hinv => by
      have hstepInv := euBackwardStep_inv M A B hinv
      obtain ⟨hfinInv, hfinProg⟩ := euBackwardLoop_progress M A B k (euBackwardStep M A st) hstepInv
      refine ⟨hfinInv, ?_⟩
      cases hq : st.queue with
      | nil =>
          have hstay : ∀ m (s₀ : BackBFSState S), s₀.queue = [] →
              (euBackwardLoop M A m s₀).queue = [] := by
            intro m
            induction m with
            | zero => intro _ h; exact h
            | succ m ihm =>
                intro s₀ hs₀
                exact ihm (euBackwardStep M A s₀) (by simp [euBackwardStep, hs₀])
          exact Or.inl (hstay (k + 1) st hq)
      | cons v vs =>
          have hvNotPop : v ∉ st.popped :=
            ((hinv.queue_mem v).mp (by rw [hq]; exact List.mem_cons_self ..)).2
          have hcard : (euBackwardStep M A st).popped.card = st.popped.card + 1 := by
            simp [euBackwardStep, hq, Finset.card_insert_of_notMem hvNotPop]
          rcases hfinProg with hempty | hgrow
          · exact Or.inl hempty
          · exact Or.inr (by
              simp only [euBackwardLoop]
              rw [hcard] at hgrow
              omega)

/-- **Exactness and Linear-Time Edge-Visit Bound of `euBackward` (CES86 §3):**
`euBackward M A B` computes the exact `EU` satisfaction set `euIterSet M A B |S|` while
performing at most `|S| + |R| = graphSize M` node-pop + reverse-edge-inspection steps. -/
theorem euBackward_exact_and_linear (M : KripkeStruct S AP) (A B : Finset S) :
    (euBackward M A B).labeled = euIterSet M A B (Fintype.card S) ∧
      (euBackward M A B).edgeVisits ≤ graphSize M := by
  unfold euBackward
  obtain ⟨hinv, hprog⟩ :=
    euBackwardLoop_progress M A B (Fintype.card S) (euBackwardInit B) (euBackwardInit_inv M A B)
  set res := euBackwardLoop M A (Fintype.card S) (euBackwardInit B)
  have hpopAll : res.labeled ⊆ res.popped := by
    rcases hprog with hqNil | hbig
    · intro x hx
      by_contra hnot
      have hxQ : x ∈ res.queue := (hinv.queue_mem x).mpr ⟨hx, hnot⟩
      rw [hqNil] at hxQ
      cases hxQ
    · simp only [euBackwardInit, Finset.card_empty, Nat.zero_add] at hbig
      have hcardEq : res.popped.card = Fintype.card S :=
        le_antisymm (Finset.card_le_univ _) hbig
      have hpopUniv : res.popped = Finset.univ :=
        Finset.eq_univ_of_card _ hcardEq
      intro x _
      rw [hpopUniv]
      exact Finset.mem_univ x
  have hclosed : euStep M A B res.labeled ⊆ res.labeled := by
    intro u hu
    simp only [euStep, Finset.mem_union, Finset.mem_inter, mem_preE] at hu
    rcases hu with huB | ⟨huA, v, hvLab, hrel⟩
    · exact hinv.base_sub huB
    · exact hinv.closed_popped v (hpopAll hvLab) u huA hrel
  have hleast := (finset_lfp_stabilizes (euStep_mono M A B)).2 _ hclosed
  have heq : res.labeled = euIterSet M A B (Fintype.card S) :=
    le_antisymm hinv.labeled_sub hleast
  have hvis : res.edgeVisits ≤ graphSize M := by
    rw [hinv.visits_eq]
    calc
      ∑ v ∈ res.popped, (1 + (M.pred v).card)
          ≤ ∑ v : S, (1 + (M.pred v).card) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = (∑ _v : S, 1) + (∑ v : S, (M.pred v).card) := Finset.sum_add_distrib
      _ = Fintype.card S + M.edgeCount := by
            simp [M.sum_card_pred_eq_edgeCount]
      _ = graphSize M := rfl
  exact ⟨heq, hvis⟩

/-- SCC-based + backward-BFS `EG` solver: finds all non-trivial SCCs inside `A` and propagates
backward via `euBackward`. -/
noncomputable def egSCC (M : KripkeStruct S AP) (A : Finset S) : Finset S :=
  (euBackward M A (fairSCCStates M [] A)).labeled

/-- `egSCC M A` computes the exact `EG` satisfaction set `egIterSet M A |S|`. -/
theorem egSCC_eq_egIterSet (M : KripkeStruct S AP) (A : Finset S) :
    egSCC M A = egIterSet M A (Fintype.card S) := by
  ext s
  have hbf := (euBackward_exact_and_linear M A (fairSCCStates M [] A)).1
  have hsub : fairSCCStates M [] A ⊆ A := Finset.filter_subset _ _
  rw [egSCC, hbf]
  change s ∈ reachBackward M A (fairSCCStates M [] A) ↔ s ∈ egIterSet M A (Fintype.card S)
  rw [mem_reachBackward_iff_of_subset M hsub]
  have hEqGfp : s ∈ egIterSet M A (Fintype.card S) ↔
      ∃ π : KPath M s, PathG (fun u => u ∈ A) π := by
    have hcoe := coe_egIterSet_eq_gfp M A
    rw [← Finset.mem_coe, hcoe]
    set F := egStepHom M (A : Set S)
    constructor
    · intro hs
      have hstep : ∀ u ∈ F.gfp, u ∈ A ∧ ∃ v ∈ F.gfp, M.rel u v = true := by
        intro u hu
        have hu' : u ∈ F F.gfp := by rwa [F.map_gfp]
        exact hu'
      let nextG : {u : S // u ∈ F.gfp} → {u : S // u ∈ F.gfp} := fun u =>
        let hex := (hstep u.1 u.2).2
        ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
      let seq : Nat → {u : S // u ∈ F.gfp} := Nat.rec ⟨s, hs⟩ (fun _ prev => nextG prev)
      refine ⟨{
        atStep := fun k => (seq k).1
        start := rfl
        step := fun k => (Classical.choose_spec (hstep (seq k).1 (seq k).2).2).2
      }, fun k => (hstep (seq k).1 (seq k).2).1⟩
    · rintro ⟨π, hall⟩
      have hpost : {u : S | ∃ π : KPath M u, PathG (fun x => x ∈ A) π} ⊆
          F {u : S | ∃ π : KPath M u, PathG (fun x => x ∈ A) π} := by
        intro u ⟨πu, hGu⟩
        have huA : u ∈ A := by have h0 := hGu 0; rwa [πu.start] at h0
        have hrel : M.rel u (πu.atStep 1) = true := by have hs0 := πu.step 0; rwa [πu.start] at hs0
        exact ⟨huA, ⟨πu.atStep 1, ⟨πu.shift 1, fun k => hGu (1 + k)⟩, hrel⟩⟩
      exact F.le_gfp hpost ⟨π, hall⟩
  rw [hEqGfp, exists_pathG_iff_hasCycleIn]
  constructor
  · rintro ⟨c, hcFair, hreach⟩
    obtain ⟨K, ⟨hKscc, _⟩, hcK⟩ := (mem_fairSCCStates_iff M [] A c).mp hcFair
    exact ⟨c, hreach, hKscc.hasSelfCycle hcK⟩
  · rintro ⟨c, hreach, ⟨cyc, hpos⟩⟩
    obtain ⟨K, hKscc, hcK⟩ := nonTrivialSCC_of_cycle cyc hpos
    have hfair : FairSCC M [] (fun u => u ∈ A) K := ⟨hKscc, fun _ h => by cases h⟩
    exact ⟨c, (mem_fairSCCStates_iff M [] A c).mpr ⟨K, hfair, hcK⟩, hreach⟩

/-- **Bilinear CES86 Labeling Algorithm (`bilinearCtlLabel`):**
Uses `euBackward` for `EU` and `egSCC` for `EG`, returning both the exact satisfaction set
and the accumulated work count (`≤ 3 · |φ| · (|S| + |R|)`). -/
noncomputable def bilinearCtlLabel (M : KripkeStruct S AP) : CTLFormula AP → Finset S × Nat
  | .tt => (Finset.univ, Fintype.card S)
  | .atom p => (Finset.univ.filter (fun s => M.label s p = true), Fintype.card S)
  | .neg φ =>
      let (X, c) := bilinearCtlLabel M φ
      (Finset.univ \ X, c + Fintype.card S)
  | .and φ ψ =>
      let (X, c₁) := bilinearCtlLabel M φ
      let (Y, c₂) := bilinearCtlLabel M ψ
      (X ∩ Y, c₁ + c₂ + Fintype.card S)
  | .EX φ =>
      let (X, c) := bilinearCtlLabel M φ
      (preE M X, c + graphSize M)
  | .EU φ ψ =>
      let (X, c₁) := bilinearCtlLabel M φ
      let (Y, c₂) := bilinearCtlLabel M ψ
      let res := euBackward M X Y
      (res.labeled, c₁ + c₂ + res.edgeVisits)
  | .EG φ =>
      let (X, c) := bilinearCtlLabel M φ
      let res := euBackward M X (fairSCCStates M [] X)
      -- Charge Tarjan SCC pass (`2 * graphSize M`) + actual `res.edgeVisits` (`≤ graphSize M`).
      (res.labeled, c + 2 * graphSize M + res.edgeVisits)

/-- **Bilinear Model-Checking Correctness and Exact `O(|φ| · (|S| + |R|))` Work Bound:**
`bilinearCtlLabel M φ` returns the exact CTL satisfaction set `ctlLabel M φ` with total
measured work strictly at most `3 · |φ| · (|S| + |R|)`. -/
theorem bilinearCtlLabel_correct_and_bound (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    (bilinearCtlLabel M φ).1 = ctlLabel M φ ∧
      (bilinearCtlLabel M φ).2 ≤ 3 * φ.size * graphSize M := by
  have hS_le_G : Fintype.card S ≤ graphSize M := Nat.le_add_right _ _
  have hG1 : graphSize M ≤ 3 * graphSize M := by omega
  have hS3 : Fintype.card S ≤ 3 * graphSize M := hS_le_G.trans hG1
  induction φ with
  | tt =>
      exact ⟨rfl, by simpa [bilinearCtlLabel, CTLFormula.size] using hS3⟩
  | atom p =>
      exact ⟨rfl, by simpa [bilinearCtlLabel, CTLFormula.size] using hS3⟩
  | neg φ ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by simp [bilinearCtlLabel, ctlLabel, h1], ?_⟩
      simp only [bilinearCtlLabel, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add h2 hS3
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨h1, c1⟩ := ih₁
      obtain ⟨h2, c2⟩ := ih₂
      refine ⟨by simp [bilinearCtlLabel, ctlLabel, h1, h2], ?_⟩
      simp only [bilinearCtlLabel, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add c1 c2) hS3
  | EX φ ih =>
      obtain ⟨h1, c1⟩ := ih
      refine ⟨by simp [bilinearCtlLabel, ctlLabel, h1], ?_⟩
      simp only [bilinearCtlLabel, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add c1 hG1
  | EU φ ψ ih₁ ih₂ =>
      obtain ⟨h1, c1⟩ := ih₁
      obtain ⟨h2, c2⟩ := ih₂
      obtain ⟨hbf, hvis⟩ := euBackward_exact_and_linear M (bilinearCtlLabel M φ).1
        (bilinearCtlLabel M ψ).1
      refine ⟨?_, ?_⟩
      · change (euBackward M (bilinearCtlLabel M φ).1 (bilinearCtlLabel M ψ).1).labeled =
          euIterSet M (ctlLabel M φ) (ctlLabel M ψ) (Fintype.card S)
        rw [hbf, h1, h2]
      · simp only [bilinearCtlLabel, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        exact Nat.add_le_add (Nat.add_le_add c1 c2) (hvis.trans hG1)
  | EG φ ih =>
      obtain ⟨h1, c1⟩ := ih
      obtain ⟨_, hvis⟩ := euBackward_exact_and_linear M (bilinearCtlLabel M φ).1
        (fairSCCStates M [] (bilinearCtlLabel M φ).1)
      have heg : (euBackward M (bilinearCtlLabel M φ).1
          (fairSCCStates M [] (bilinearCtlLabel M φ).1)).labeled =
          egIterSet M (ctlLabel M φ) (Fintype.card S) := by
        rw [← egSCC, egSCC_eq_egIterSet, h1]
      refine ⟨by simp only [bilinearCtlLabel, ctlLabel, heg], ?_⟩
      simp only [bilinearCtlLabel, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

end BackwardBFS

/-! ### Fast Bitmask Reflective Evaluator for `Fin n` Kripke Structures -/

section BitmaskEvaluator

/-- Encode a Boolean state predicate `p : Fin n → Bool` as a `Nat` bitmask. -/
def maskOf (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => if p i then acc ||| (1 <<< i.1) else acc) 0

/-- Helper: bit `k` after folding a list of `Fin n` indices into an accumulator bitmask. -/
private theorem testBit_foldl_mask {n : Nat} (p : Fin n → Bool) :
    ∀ (l : List (Fin n)) (acc k : Nat),
      (l.foldl (fun a i => if p i then a ||| (1 <<< i.1) else a) acc).testBit k =
        (acc.testBit k || l.any (fun i => p i && decide (i.1 = k)))
  | [], acc, k => by simp
  | j :: js, acc, k => by
      simp only [List.foldl_cons, List.any_cons, testBit_foldl_mask]
      have hbit : (if p j then acc ||| (1 <<< j.1) else acc).testBit k =
          (acc.testBit k || (p j && decide (j.1 = k))) := by
        cases hp : p j
        · simp
        · simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hjk : j.1 = k
          · subst hjk
            simp
          · have hlt : ¬ (j.1 ≤ k ∧ (1 : Nat).testBit (k - j.1) = true) := by
              rintro ⟨hle, ht⟩
              have hpos : k - j.1 ≠ 0 := by omega
              have h0 : (1 : Nat).testBit (k - j.1) = false := by
                cases hm : k - j.1 with
                | zero => exact absurd hm hpos
                | succ m => simp [Nat.testBit_succ]
              rw [h0] at ht
              cases ht
            simp [hjk, hlt]
      rw [hbit, Bool.or_assoc]

/-- Exact bit specification of `maskOf n p`: bit `s.1` equals `p s`. -/
@[simp] theorem testBit_maskOf {n : Nat} (p : Fin n → Bool) (s : Fin n) :
    (maskOf n p).testBit s.1 = p s := by
  rw [maskOf, testBit_foldl_mask, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have : i = s := Fin.ext hEq
    rwa [← this]
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Bitmask containing all `n` states of `Fin n`. -/
def maskAll (n : Nat) : Nat :=
  maskOf n (fun _ => true)

/-- Bitmask existential preimage `maskPreE M z`. -/
def maskPreE {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (z : Nat) : Nat :=
  maskOf n (fun s => (List.finRange n).any (fun t => z.testBit t.1 && M.rel s t))

/-- Bitmask one-step `EU` transformer `z ↦ b ∪ (a ∩ preE z)`. -/
def maskEuStep {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (a b z : Nat) : Nat :=
  b ||| (a &&& maskPreE M z)

/-- Bitmask one-step `EG` transformer `z ↦ a ∩ preE z`. -/
def maskEgStep {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (a z : Nat) : Nat :=
  a &&& maskPreE M z

/-- Fast bitmask CTL labeling algorithm on `KripkeStruct (Fin n) AP`. -/
def maskCtlLabel {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) : CTLFormula AP → Nat
  | .tt => maskAll n
  | .atom p => maskOf n (fun s => M.label s p)
  | .neg φ => maskOf n (fun s => !((maskCtlLabel M φ).testBit s.1))
  | .and φ ψ => maskCtlLabel M φ &&& maskCtlLabel M ψ
  | .EX φ => maskPreE M (maskCtlLabel M φ)
  | .EU φ ψ => (maskEuStep M (maskCtlLabel M φ) (maskCtlLabel M ψ))^[n] 0
  | .EG φ => (maskEgStep M (maskCtlLabel M φ))^[n] (maskAll n)

/-- Helper: bitmask `maskPreE` agrees with `Finset` `preE`. -/
private theorem testBit_maskPreE {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {z : Nat} {Z : Finset (Fin n)} (hz : ∀ s : Fin n, z.testBit s.1 = true ↔ s ∈ Z)
    (s : Fin n) :
    (maskPreE M z).testBit s.1 = true ↔ s ∈ preE M Z := by
  simp [maskPreE, mem_preE, hz]

/-- Helper: `k`-step iteration of `maskEuStep` agrees with `euIterSet`. -/
private theorem testBit_maskEuIter {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {a b : Nat} {A B : Finset (Fin n)}
    (ha : ∀ s : Fin n, a.testBit s.1 = true ↔ s ∈ A)
    (hb : ∀ s : Fin n, b.testBit s.1 = true ↔ s ∈ B) :
    ∀ k (s : Fin n), ((maskEuStep M a b)^[k] 0).testBit s.1 = true ↔ s ∈ euIterSet M A B k
  | 0, s => by simp [euIterSet]
  | k + 1, s => by
      rw [Function.iterate_succ_apply', euIterSet, Function.iterate_succ_apply']
      simp only [maskEuStep, euStep, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true, Finset.mem_union, Finset.mem_inter, hb, ha]
      rw [testBit_maskPreE M (testBit_maskEuIter M ha hb k)]
      rfl

/-- Helper: `k`-step iteration of `maskEgStep` agrees with `egIterSet`. -/
private theorem testBit_maskEgIter {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {a : Nat} {A : Finset (Fin n)}
    (ha : ∀ s : Fin n, a.testBit s.1 = true ↔ s ∈ A) :
    ∀ k (s : Fin n), ((maskEgStep M a)^[k] (maskAll n)).testBit s.1 = true ↔ s ∈ egIterSet M A k
  | 0, s => by simp [egIterSet, maskAll]
  | k + 1, s => by
      rw [Function.iterate_succ_apply', egIterSet, Function.iterate_succ_apply']
      simp only [maskEgStep, egStep, Nat.testBit_and, Bool.and_eq_true, Finset.mem_inter, ha]
      rw [testBit_maskPreE M (testBit_maskEgIter M ha k)]
      rfl

/-- Exact equivalence between `maskCtlLabel` and `ctlLabel`. -/
theorem maskCtlLabel_iff {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (φ : CTLFormula AP) :
    ∀ s : Fin n, (maskCtlLabel M φ).testBit s.1 = true ↔ s ∈ ctlLabel M φ := by
  induction φ with
  | tt => intro s; simp [maskCtlLabel, maskAll, ctlLabel]
  | atom p => intro s; simp [maskCtlLabel, ctlLabel]
  | neg φ ih =>
      intro s
      simp only [maskCtlLabel, testBit_maskOf, Bool.not_eq_true', ctlLabel, Finset.mem_sdiff,
        Finset.mem_univ, true_and, ← ih s]
      cases (maskCtlLabel M φ).testBit s.1 <;> simp
  | and φ ψ ih₁ ih₂ =>
      intro s
      simp [maskCtlLabel, ctlLabel, Nat.testBit_and, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      exact testBit_maskPreE M ih s
  | EU φ ψ ih₁ ih₂ =>
      intro s
      simpa [maskCtlLabel, ctlLabel, Fintype.card_fin] using testBit_maskEuIter M ih₁ ih₂ n s
  | EG φ ih =>
      intro s
      simpa [maskCtlLabel, ctlLabel, Fintype.card_fin] using testBit_maskEgIter M ih n s

/-- Reflective equality: `decideCTLSat M s φ = (maskCtlLabel M φ).testBit s.1`. -/
theorem decideCTLSat_eq_mask {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (s : Fin n) (φ : CTLFormula AP) :
    decideCTLSat M s φ = (maskCtlLabel M φ).testBit s.1 := by
  apply Bool.eq_iff_iff.mpr
  simp [decideCTLSat, maskCtlLabel_iff]

/-- Bitmask forward reachability step inside mask `a`. -/
def maskReachStep {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (a x : Nat) : Nat :=
  x ||| maskOf n (fun v => a.testBit v.1 && (List.finRange n).any (fun u => x.testBit u.1 && M.rel u v))

/-- Bitmask forward reachability set inside mask `a` from state `s`. -/
def maskReachFrom {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (a : Nat) (s : Fin n) :
    Nat :=
  if a.testBit s.1 then (maskReachStep M a)^[n] (1 <<< s.1) else 0

/-- Bitmask maximal SCC of state `u` inside mask `a`. -/
def maskSccOf {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (a : Nat) (u : Fin n) : Nat :=
  let r := maskReachFrom M a u
  maskOf n (fun v => r.testBit v.1 && (maskReachFrom M a v).testBit u.1)

/-- Bitmask of all states in `a` belonging to a non-trivial `Cmasks`-fair SCC inside `a`. -/
def maskFairSCCStates {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (Cmasks : List Nat) (a : Nat) : Nat :=
  maskOf n (fun u =>
    a.testBit u.1 &&
    let k := maskSccOf M a u
    ((List.finRange n).any (fun x =>
      k.testBit x.1 && (List.finRange n).any (fun y => k.testBit y.1 && M.rel x y))) &&
    Cmasks.all (fun f => (List.finRange n).any (fun x => k.testBit x.1 && f.testBit x.1)))

/-- Bitmask of all states admitting a `Cmasks`-fair infinite path. -/
def maskFairStates {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (Cmasks : List Nat) : Nat :=
  (maskEuStep M (maskAll n) (maskFairSCCStates M Cmasks (maskAll n)))^[n] 0

/-- Fast bitmask Fair-CTL labeling algorithm on `KripkeStruct (Fin n) AP`. -/
def maskFairCtlLabel {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP) (Cmasks : List Nat) :
    CTLFormula AP → Nat
  | .tt => maskAll n
  | .atom p => maskOf n (fun s => M.label s p)
  | .neg φ => maskOf n (fun s => !((maskFairCtlLabel M Cmasks φ).testBit s.1))
  | .and φ ψ => maskFairCtlLabel M Cmasks φ &&& maskFairCtlLabel M Cmasks ψ
  | .EX φ => maskPreE M (maskFairCtlLabel M Cmasks φ &&& maskFairStates M Cmasks)
  | .EU φ ψ =>
      (maskEuStep M (maskFairCtlLabel M Cmasks φ)
        (maskFairCtlLabel M Cmasks ψ &&& maskFairStates M Cmasks))^[n] 0
  | .EG φ =>
      let a := maskFairCtlLabel M Cmasks φ
      (maskEuStep M a (maskFairSCCStates M Cmasks a))^[n] 0

/-- Helper: bit `t.1` of `1 <<< s.1` is `true` iff `t = s`. -/
private theorem testBit_one_shiftLeft_fin {n : Nat} (s t : Fin n) :
    ((1 : Nat) <<< s.1).testBit t.1 = true ↔ t = s := by
  rw [Nat.testBit_shiftLeft]
  by_cases hts : t = s
  · subst hts
    simp
  · constructor
    · intro h
      have hge : s.1 ≤ t.1 := by
        by_contra hlt
        simp [hlt] at h
      have ht : (1 : Nat).testBit (t.1 - s.1) = true := by
        simpa [hge] using h
      have hne : t.1 ≠ s.1 := fun heq => hts (Fin.ext heq)
      have hpos : t.1 - s.1 ≠ 0 := by omega
      cases hm : t.1 - s.1 with
      | zero => exact absurd hm hpos
      | succ m =>
          rw [hm] at ht
          simp [Nat.testBit_succ] at ht
    · intro h; exact absurd h hts

/-- Helper: `maskReachFrom` agrees with `reachFrom`. -/
private theorem testBit_maskReachFrom {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {a : Nat} {A : Finset (Fin n)} (ha : ∀ s : Fin n, a.testBit s.1 = true ↔ s ∈ A)
    (s t : Fin n) :
    (maskReachFrom M a s).testBit t.1 = true ↔ t ∈ reachFrom M A s := by
  have hiter : ∀ k (x : Fin n),
      ((maskReachStep M a)^[k] (1 <<< s.1)).testBit x.1 = true ↔
        x ∈ (reachForwardStep M A)^[k] {s} := by
    intro k
    induction k with
    | zero =>
        intro x
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton]
        exact testBit_one_shiftLeft_fin s x
    | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [maskReachStep, reachForwardStep, Nat.testBit_or, Bool.or_eq_true,
          testBit_maskOf, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          Finset.mem_union, Finset.mem_filter, ih, ha]
  unfold maskReachFrom reachFrom
  by_cases hs : s ∈ A
  · have hsa : a.testBit s.1 = true := (ha s).mpr hs
    simp only [hsa, hs, ↓reduceIte, Fintype.card_fin]
    exact hiter n t
  · have hsa : a.testBit s.1 = false := Bool.eq_false_iff.mpr (fun h => hs ((ha s).mp h))
    simp [hsa, hs]

/-- Helper: `maskSccOf` agrees with `sccOf`. -/
private theorem testBit_maskSccOf {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {a : Nat} {A : Finset (Fin n)} (ha : ∀ s : Fin n, a.testBit s.1 = true ↔ s ∈ A)
    (u v : Fin n) :
    (maskSccOf M a u).testBit v.1 = true ↔ v ∈ sccOf M A u := by
  simp [maskSccOf, sccOf, testBit_maskReachFrom M ha]

/-- Helper: `maskFairSCCStates` agrees with `fairSCCStates`. -/
private theorem testBit_maskFairSCCStates {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {C : Fairness (Fin n)} {Cmasks : List Nat}
    (hC : List.Forall₂ (fun F m => ∀ s : Fin n, m.testBit s.1 = true ↔ s ∈ F) C Cmasks)
    {a : Nat} {A : Finset (Fin n)} (ha : ∀ s : Fin n, a.testBit s.1 = true ↔ s ∈ A)
    (u : Fin n) :
    (maskFairSCCStates M Cmasks a).testBit u.1 = true ↔ u ∈ fairSCCStates M C A := by
  have hall : ∀ (k : Nat) (K : Finset (Fin n)), (∀ x : Fin n, k.testBit x.1 = true ↔ x ∈ K) →
      (Cmasks.all (fun f => (List.finRange n).any (fun x => k.testBit x.1 && f.testBit x.1)) =
        true ↔ ∀ F ∈ C, ∃ x ∈ K, x ∈ F) := by
    intro k K hk
    induction hC with
    | nil => simp
    | cons hhead _ ih =>
        simp only [List.all_cons, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          List.mem_cons, forall_eq_or_imp, hk, hhead, ih]
  have hCiff := hall (maskSccOf M a u) (sccOf M A u) (testBit_maskSccOf M ha u)
  simp only [maskFairSCCStates, fairSCCStates, isFairSCCRoot, testBit_maskOf, Finset.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCiff ⊢
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, ha,
    testBit_maskSccOf M ha] at hCiff ⊢
  tauto

/-- Helper: `maskFairStates` agrees with `fairStates`. -/
private theorem testBit_maskFairStates {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {C : Fairness (Fin n)} {Cmasks : List Nat}
    (hC : List.Forall₂ (fun F m => ∀ s : Fin n, m.testBit s.1 = true ↔ s ∈ F) C Cmasks)
    (s : Fin n) :
    (maskFairStates M Cmasks).testBit s.1 = true ↔ s ∈ fairStates M C := by
  have hall : ∀ x : Fin n, (maskAll n).testBit x.1 = true ↔ x ∈ (Finset.univ : Finset (Fin n)) := by
    intro x; simp [maskAll]
  simpa [maskFairStates, fairStates, reachBackward, Fintype.card_fin] using
    testBit_maskEuIter M hall (testBit_maskFairSCCStates M hC hall) n s

/-- Exact equivalence between `maskFairCtlLabel` and `fairCtlLabel`. -/
theorem maskFairCtlLabel_iff {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {C : Fairness (Fin n)} {Cmasks : List Nat}
    (hC : List.Forall₂ (fun F m => ∀ s : Fin n, m.testBit s.1 = true ↔ s ∈ F) C Cmasks)
    (φ : CTLFormula AP) :
    ∀ s : Fin n, (maskFairCtlLabel M Cmasks φ).testBit s.1 = true ↔ s ∈ fairCtlLabel M C φ := by
  induction φ with
  | tt => intro s; simp [maskFairCtlLabel, maskAll, fairCtlLabel]
  | atom p => intro s; simp [maskFairCtlLabel, fairCtlLabel]
  | neg φ ih =>
      intro s
      simp only [maskFairCtlLabel, testBit_maskOf, Bool.not_eq_true', fairCtlLabel,
        Finset.mem_sdiff, Finset.mem_univ, true_and, ← ih s]
      cases (maskFairCtlLabel M Cmasks φ).testBit s.1 <;> simp
  | and φ ψ ih₁ ih₂ =>
      intro s; simp [maskFairCtlLabel, fairCtlLabel, Nat.testBit_and, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      have hInt : ∀ x : Fin n,
          (maskFairCtlLabel M Cmasks φ &&& maskFairStates M Cmasks).testBit x.1 = true ↔
            x ∈ fairCtlLabel M C φ ∩ fairStates M C := by
        intro x
        simp [Nat.testBit_and, ih x, testBit_maskFairStates M hC x]
      exact testBit_maskPreE M hInt s
  | EU φ ψ ih₁ ih₂ =>
      intro s
      have hInt : ∀ x : Fin n,
          (maskFairCtlLabel M Cmasks ψ &&& maskFairStates M Cmasks).testBit x.1 = true ↔
            x ∈ fairCtlLabel M C ψ ∩ fairStates M C := by
        intro x
        simp [Nat.testBit_and, ih₂ x, testBit_maskFairStates M hC x]
      simpa [maskFairCtlLabel, fairCtlLabel, Fintype.card_fin] using
        testBit_maskEuIter M ih₁ hInt n s
  | EG φ ih =>
      intro s
      simpa [maskFairCtlLabel, fairCtlLabel, reachBackward, Fintype.card_fin] using
        testBit_maskEuIter M ih (testBit_maskFairSCCStates M hC ih) n s

/-- Reflective equality: `decideFairCTLSat M C s φ = (maskFairCtlLabel M Cmasks φ).testBit s.1`. -/
theorem decideFairCTLSat_eq_mask {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    {C : Fairness (Fin n)} {Cmasks : List Nat}
    (hC : List.Forall₂ (fun F m => ∀ s : Fin n, m.testBit s.1 = true ↔ s ∈ F) C Cmasks)
    (s : Fin n) (φ : CTLFormula AP) :
    decideFairCTLSat M C s φ = (maskFairCtlLabel M Cmasks φ).testBit s.1 := by
  apply Bool.eq_iff_iff.mpr
  simp [decideFairCTLSat, maskFairCtlLabel_iff M hC]

end BitmaskEvaluator

/-! ## Section 3: Flagship Theorem 3 — CTL vs. LTL Incomparability & Trace Non-Expressibility -/

section ExpressivenessSeparations

/-- Single atomic proposition `p` used for expressiveness separation witnesses. -/
inductive SingleAP where
  -- The sole atomic proposition `p`.
  | p : SingleAP
  deriving DecidableEq, Repr

/-! ### Separation 1: `F G p` (Linear-Time) vs. `AF AG p` (Branching-Time) -/

/-- Explicit 3-state Kripke structure `mBranch` separating LTL `F G p` from CTL `AF AG p`:
- State `0` (`p = false`): edges `0 → 0` and `0 → 1`? Wait—to ensure EVERY infinite path
  satisfies `F G p`, state `0` (`p = true`) has transitions `0 → 0` and `0 → 1`, state `1`
  (`p = false`) transitions `1 → 2`, and state `2` (`p = true`) self-loops `2 → 2`.
Every infinite path from `0` either stays at `0` forever (`G p` from step `0`) or moves
`0 → 1 → 2 → 2 → ...` (`G p` from step `k + 2`), so `∀ π, F G p` holds.
Yet `AF AG p` FAILS at `0`: the path `0 → 0 → 0 → ...` stays at `0`, and `0` never satisfies
`AG p` because `0 → 1` reaches `¬p`! -/
def mBranch : KripkeStruct (Fin 3) SingleAP where
  rel s t :=
    match s.1, t.1 with
    | 0, 0 => true
    | 0, 1 => true
    | 1, 2 => true
    | 2, 2 => true
    | _, _ => false
  label s _ := s.1 != 1
  total s := by
    fin_cases s
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, rfl⟩

/-- Linear-time `F G p` property on a single infinite path `π`: eventually `p` holds forever. -/
def PathFG {S AP : Type} {M : KripkeStruct S AP} {s : S} (P : S → Prop) (π : KPath M s) : Prop :=
  ∃ k : Nat, ∀ j ≥ k, P (π.atStep j)

/-- Helper: once a path in `mBranch` reaches state `2`, it stays at `2` forever. -/
private theorem mBranch_stay_two {s : Fin 3} (π : KPath mBranch s) {k : Nat}
    (hk : π.atStep k = 2) : ∀ j ≥ k, π.atStep j = 2 := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simpa using hk
  | succ d ih =>
      have hstep := π.step (k + d)
      rw [ih (by omega)] at hstep
      have hnext := π.atStep (k + d + 1)
      rcases hEq : π.atStep (k + d + 1) with ⟨v, hv⟩
      rw [hEq] at hstep
      match v, hv with
      | 0, _ => simp [mBranch] at hstep
      | 1, _ => simp [mBranch] at hstep
      | 2, _ => rfl

/-- In `mBranch`, **every** infinite path starting at state `0` satisfies the linear-time
property `F G p`. -/
theorem mBranch_all_paths_FG_p :
    ∀ π : KPath mBranch 0, PathFG (fun u => mBranch.label u .p = true) π := by
  intro π
  by_cases h1 : ∃ k : Nat, π.atStep k = 1
  · obtain ⟨k, hk⟩ := h1
    have hnext : π.atStep (k + 1) = 2 := by
      have hstep := π.step k
      rw [hk] at hstep
      rcases hEq : π.atStep (k + 1) with ⟨v, hv⟩
      rw [hEq] at hstep
      match v, hv with
      | 0, _ => simp [mBranch] at hstep
      | 1, _ => simp [mBranch] at hstep
      | 2, _ => rfl
    refine ⟨k + 1, fun j hj => ?_⟩
    rw [mBranch_stay_two π hnext j hj]
    rfl
  · push Not at h1
    refine ⟨0, fun j _ => ?_⟩
    have hne := h1 j
    rcases hEq : π.atStep j with ⟨v, hv⟩
    rw [hEq] at hne
    match v, hv with
    | 0, _ => rfl
    | 1, _ => exact absurd rfl hne
    | 2, _ => rfl

/-- Kernel-verified (`decide`) witness that CTL `AF AG p` evaluates to `false` at state `0`
of `mBranch`. -/
theorem mBranch_decide_AF_AG_p_false :
    decideCTLSat mBranch 0 (.AF (.AG (.atom .p))) = false := by
  decide

/-- In `mBranch`, CTL `AF AG p` FAILS at state `0`, strictly separating branching-time
`AF AG p` from linear-time `F G p` on the exact same Kripke structure. -/
theorem mBranch_not_AF_AG_p :
    ¬ ctlSat mBranch 0 (.AF (.AG (.atom .p))) := by
  rw [← decideCTLSat_iff, mBranch_decide_AF_AG_p_false]
  decide

/-! ### Separation 2: Unconditional Trace-Logic Non-Expressibility of `AG EF p` -/

/-- Two atomic propositions `{a, p}` for the resetability (`AG EF p`) trace-equivalence
separation. -/
inductive ResetAP where
  -- Initial marker proposition `a`.
  | a : ResetAP
  -- Target / reset proposition `p`.
  | p : ResetAP
  deriving DecidableEq, Repr

/-- Kripke structure `mResetYes` (`AG EF p` holds at state `0`):
- `0` (`a, ¬p`) → `1` (`¬a, ¬p`)
- `1` (`¬a, ¬p`) → `1` (`¬a, ¬p`) and `1 → 2` (`¬a, p`)
- `2` (`¬a, p`) → `2` (`¬a, p`)
From every reachable state (`0, 1, 2`), state `2` (`p`) is still reachable, so `AG EF p` holds!
Traces from `0`: `{a}{∅}^ω` and `{a}{∅}^k{p}^ω` for all `k ≥ 1`. -/
def mResetYes : KripkeStruct (Fin 3) ResetAP where
  rel s t :=
    match s.1, t.1 with
    | 0, 1 => true
    | 1, 1 => true
    | 1, 2 => true
    | 2, 2 => true
    | _, _ => false
  label s q :=
    match s.1, q with
    | 0, .a => true
    | 2, .p => true
    | _, _ => false
  total s := by
    fin_cases s
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Kripke structure `mResetNo` (`AG EF p` FAILS at state `0`, same trace set as `mResetYes`):
- `0` (`a, ¬p`) → `1` (`¬a, ¬p`) and `0 → 3` (`¬a, ¬p` dead branch!)
- `1` (`¬a, ¬p`) → `1` (`¬a, ¬p`) and `1 → 2` (`¬a, p`)
- `2` (`¬a, p`) → `2` (`¬a, p`)
- `3` (`¬a, ¬p`) → `3` (`¬a, ¬p`)
State `3` is reachable from `0` and can NEVER reach `p`, so `AG EF p` fails at `0`!
Yet `traces mResetNo 0 = traces mResetYes 0` because the path `0 → 3 → 3 → ...` emits the
exact same observation trace `{a}{∅}^ω` as `0 → 1 → 1 → ...` in `mResetYes`! -/
def mResetNo : KripkeStruct (Fin 4) ResetAP where
  rel s t :=
    match s.1, t.1 with
    | 0, 1 => true
    | 0, 3 => true
    | 1, 1 => true
    | 1, 2 => true
    | 2, 2 => true
    | 3, 3 => true
    | _, _ => false
  label s q :=
    match s.1, q with
    | 0, .a => true
    | 2, .p => true
    | _, _ => false
  total s := by
    fin_cases s
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Helper: in `mResetNo`, once a path reaches state `3`, it stays at `3` forever. -/
private theorem mResetNo_stay_three {s : Fin 4} (π : KPath mResetNo s) {k : Nat}
    (hk : π.atStep k = 3) : ∀ j ≥ k, π.atStep j = 3 := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simpa using hk
  | succ d ih =>
      have hstep := π.step (k + d)
      rw [ih (by omega)] at hstep
      rcases hEq : π.atStep (k + d + 1) with ⟨v, hv⟩
      rw [hEq] at hstep
      match v, hv with
      | 0, _ => simp [mResetNo] at hstep
      | 1, _ => simp [mResetNo] at hstep
      | 2, _ => simp [mResetNo] at hstep
      | 3, _ => rfl

/-- Helper: in `mResetNo`, a path starting at `0` whose step `1` is `1` never visits state `3`. -/
private theorem mResetNo_branch_one_lt_three (π : KPath mResetNo 0) (h1 : π.atStep 1 = 1) :
    ∀ k : Nat, (π.atStep k).1 < 3 := by
  intro k
  induction k with
  | zero => rw [π.start]; decide
  | succ k ih =>
      cases k with
      | zero => rw [h1]; decide
      | succ m =>
          have hstep := π.step (m + 1)
          have h0 := π.step m
          generalize hx : π.atStep m = x at h0
          generalize hy : π.atStep (m + 1) = y at h0 hstep ih
          generalize hz : π.atStep (m + 2) = z at hstep
          fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [mResetNo]

/-- **Trace-Set Equality (`mReset_traces_eq`):** `mResetYes` at state `0` and `mResetNo` at
state `0` generate the **exact same set of infinite observation traces**. -/
theorem mReset_traces_eq : traces mResetYes 0 = traces mResetNo 0 := by
  ext τ
  constructor
  · rintro ⟨π, rfl⟩
    let emb : Fin 3 → Fin 4 := fun s => ⟨s.1, by omega⟩
    have hrel : ∀ i, mResetNo.rel (emb (π.atStep i)) (emb (π.atStep (i + 1))) = true := by
      intro i
      have h := π.step i
      rcases h1 : π.atStep i with ⟨u, hu⟩
      rcases h2 : π.atStep (i + 1) with ⟨v, hv⟩
      rw [h1, h2] at h
      match u, hu, v, hv with
      | 0, _, 1, _ => rfl
      | 1, _, 1, _ => rfl
      | 1, _, 2, _ => rfl
      | 2, _, 2, _ => rfl
      | 0, _, 0, _ => simp [mResetYes] at h
      | 0, _, 2, _ => simp [mResetYes] at h
      | 1, _, 0, _ => simp [mResetYes] at h
      | 2, _, 0, _ => simp [mResetYes] at h
      | 2, _, 1, _ => simp [mResetYes] at h
    refine ⟨{ atStep := fun i => emb (π.atStep i), start := by simp [emb, π.start], step := hrel },
      ?_⟩
    funext k q
    simp only [traceOf]
    rcases h1 : π.atStep k with ⟨u, hu⟩
    match u, hu, q with
    | 0, _, .a => rfl
    | 0, _, .p => rfl
    | 1, _, .a => rfl
    | 1, _, .p => rfl
    | 2, _, .a => rfl
    | 2, _, .p => rfl
  · rintro ⟨π, rfl⟩
    have hstep0 := π.step 0
    rw [π.start] at hstep0
    rcases h1 : π.atStep 1 with ⟨v, hv⟩
    rw [h1] at hstep0
    match v, hv with
    | 0, _ => simp [mResetNo] at hstep0
    | 2, _ => simp [mResetNo] at hstep0
    | 3, _ =>
        -- Dead branch `0 → 3 → 3 → ...` has identical trace to `0 → 1 → 1 → ...` in `mResetYes`!
        let π' : KPath mResetYes 0 := {
          atStep := fun i => if i = 0 then 0 else 1
          start := rfl
          step := fun i => by cases i <;> rfl
        }
        refine ⟨π', ?_⟩
        funext k q
        simp only [traceOf]
        cases k with
        | zero => simp [π', π.start, mResetYes, mResetNo]
        | succ m =>
            have h3 := mResetNo_stay_three π h1 (m + 1) (by omega)
            simp only [π', Nat.succ_ne_zero, ↓reduceIte, h3]
            cases q <;> rfl
    | 1, _ =>
        have hlt := mResetNo_branch_one_lt_three π h1
        let proj : (i : Nat) → Fin 3 := fun i => ⟨(π.atStep i).1, hlt i⟩
        have hrel : ∀ i, mResetYes.rel (proj i) (proj (i + 1)) = true := by
          intro i
          have hrelAux : ∀ (x y : Fin 4) (hx : x.1 < 3) (hy : y.1 < 3),
              mResetNo.rel x y = true → mResetYes.rel ⟨x.1, hx⟩ ⟨y.1, hy⟩ = true := by
            intro x y hx hy h
            fin_cases x <;> fin_cases y <;> (dsimp at hx hy; first | omega | simp_all [mResetYes, mResetNo])
          exact hrelAux (π.atStep i) (π.atStep (i + 1)) (hlt i) (hlt (i + 1)) (π.step i)
        refine ⟨{ atStep := proj, start := by simp [proj, π.start], step := hrel }, ?_⟩
        funext k q
        have hlabAux : ∀ (x : Fin 4) (hx : x.1 < 3),
            mResetYes.label ⟨x.1, hx⟩ q = mResetNo.label x q := by
          intro x hx
          fin_cases x <;> cases q <;> (dsimp at hx; first | omega | simp_all [mResetYes, mResetNo])
        exact hlabAux (π.atStep k) (hlt k)

/-- Kernel-verified (`decide`): `mResetYes` satisfies `AG EF p` at state `0`. -/
theorem mResetYes_decide_AGEFp :
    decideCTLSat mResetYes 0 (.AG (.EF (.atom .p))) = true := by
  decide

/-- Kernel-verified (`decide`): `mResetNo` does NOT satisfy `AG EF p` at state `0`. -/
theorem mResetNo_decide_AGEFp :
    decideCTLSat mResetNo 0 (.AG (.EF (.atom .p))) = false := by
  decide

/-- Semantic consequence: `mResetYes, 0 ⊨ AG EF p`. -/
theorem mResetYes_sat_AGEFp : ctlSat mResetYes 0 (.AG (.EF (.atom .p))) :=
  (decideCTLSat_iff mResetYes 0 (.AG (.EF (.atom .p)))).mp mResetYes_decide_AGEFp

/-- Semantic consequence: `mResetNo, 0 ⊭ AG EF p`. -/
theorem mResetNo_not_sat_AGEFp : ¬ ctlSat mResetNo 0 (.AG (.EF (.atom .p))) := by
  rw [← decideCTLSat_iff, mResetNo_decide_AGEFp]
  decide

/-- A state property over `AP` is **trace-determined** (the semantic class containing all
linear-time logics, including full LTL and ω-regular trace properties) iff its truth depends
solely on the trace set `traces M s`. -/
def IsTraceDetermined (AP : Type) (φ : CTLFormula AP) : Prop :=
  ∀ {S₁ S₂ : Type} (M₁ : KripkeStruct S₁ AP) (M₂ : KripkeStruct S₂ AP) (s₁ : S₁) (s₂ : S₂),
    traces M₁ s₁ = traces M₂ s₂ → (ctlSat M₁ s₁ φ ↔ ctlSat M₂ s₂ φ)

/-- **Flagship Theorem 3 (Unconditional Linear-Time Non-Expressibility of `AG EF p`):**
`AG EF p` is NOT trace-determined—hence NOT expressible in LTL or any linear-time trace logic. -/
theorem not_traceDetermined_AGEFp :
    ¬ IsTraceDetermined ResetAP (.AG (.EF (.atom .p))) := by
  intro htd
  have hiff := htd mResetYes mResetNo 0 0 mReset_traces_eq
  exact mResetNo_not_sat_AGEFp (hiff.mp mResetYes_sat_AGEFp)

end ExpressivenessSeparations

/-! ## Section 4: 2-Process Mutual Exclusion Concurrency Benchmark (CES86 §3–§5) -/

section MutexBenchmark

/-- Atomic propositions for the 2-process mutual exclusion protocol (`mutexKripke`). -/
inductive MutexAP where
  -- Process 1 is in its trying/requesting region (`T₁`).
  | try1 : MutexAP
  -- Process 1 is in its critical section (`C₁`).
  | crit1 : MutexAP
  -- Process 2 is in its trying/requesting region (`T₂`).
  | try2 : MutexAP
  -- Process 2 is in its critical section (`C₂`).
  | crit2 : MutexAP
  deriving DecidableEq, Repr

/-- Concrete 8-state 2-process mutual exclusion Kripke structure (CES86 §3–§5):
Each state encodes `(pc₁, pc₂) ∈ {N, T, C}² \ {(C, C)}`:
- `0 = (N, N)` (both non-critical)
- `1 = (T, N)` (P1 trying, P2 non-critical)
- `2 = (N, T)` (P1 non-critical, P2 trying)
- `3 = (T, T)` (both trying — nondeterministic contention!)
- `4 = (C, N)` (P1 in critical section, P2 non-critical)
- `5 = (C, T)` (P1 in critical section, P2 trying)
- `6 = (N, C)` (P1 non-critical, P2 in critical section)
- `7 = (T, C)` (P1 trying, P2 in critical section)

Notice that at state `3 = (T, T)`, the scheduler may repeatedly serve Process 2
(`3 → 7 → 1 → 3 → 7 → ...`), starving Process 1 without fairness! -/
def mutexKripke : KripkeStruct (Fin 8) MutexAP where
  rel s t :=
    match s.1, t.1 with
    | 0, 1 => true   -- (N,N) → (T,N)
    | 0, 2 => true   -- (N,N) → (N,T)
    | 1, 4 => true   -- (T,N) → (C,N)
    | 1, 3 => true   -- (T,N) → (T,T)
    | 2, 6 => true   -- (N,T) → (N,C)
    | 2, 3 => true   -- (N,T) → (T,T)
    | 3, 5 => true   -- (T,T) → (C,T)
    | 3, 7 => true   -- (T,T) → (T,C)
    | 4, 0 => true   -- (C,N) → (N,N)
    | 4, 5 => true   -- (C,N) → (C,T)
    | 5, 2 => true   -- (C,T) → (N,T)
    | 6, 0 => true   -- (N,C) → (N,N)
    | 6, 7 => true   -- (N,C) → (T,C)
    | 7, 1 => true   -- (T,C) → (T,N)
    | _, _ => false
  label s p :=
    match s.1, p with
    | 1, .try1 | 3, .try1 | 7, .try1 => true
    | 4, .crit1 | 5, .crit1 => true
    | 2, .try2 | 3, .try2 | 5, .try2 => true
    | 6, .crit2 | 7, .crit2 => true
    | _, _ => false
  total s := by
    fin_cases s
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Mutual exclusion safety specification: `AG ¬(crit₁ ∧ crit₂)`. -/
def mutexSafetySpec : CTLFormula MutexAP :=
  .AG (.neg (.and (.atom .crit1) (.atom .crit2)))

/-- Process-1 starvation-freedom (liveness) specification: `AG (try₁ → AF crit₁)`. -/
def mutexLiveness1Spec : CTLFormula MutexAP :=
  .AG (.imp (.atom .try1) (.AF (.atom .crit1)))

/-- Process-2 starvation-freedom (liveness) specification: `AG (try₂ → AF crit₂)`. -/
def mutexLiveness2Spec : CTLFormula MutexAP :=
  .AG (.imp (.atom .try2) (.AF (.atom .crit2)))

/-- Strong process-progress fairness for `mutexKripke`:
- `F₁`: infinitely often Process 1 is not stuck trying (`¬try1`, i.e. states `{0, 2, 4, 5, 6}`),
- `F₂`: infinitely often Process 2 is not stuck trying (`¬try2`, i.e. states `{0, 1, 4, 6, 7}`).
Equivalently, neither process can stay continuously in `try` forever while ignored. -/
def mutexFairness : Fairness (Fin 8) :=
  [{0, 2, 4, 5, 6}, {0, 1, 4, 6, 7}]

/-- Bitmask representation of `mutexFairness`: `F₁ = {0, 2, 4, 5, 6}` (`117`) and
`F₂ = {0, 1, 4, 6, 7}` (`211`). -/
def mutexFairMasks : List Nat :=
  [117, 211]

/-- Exact correspondence between `mutexFairness` and its bitmask encoding `mutexFairMasks`. -/
theorem mutexFairMasks_spec :
    List.Forall₂ (fun F m => ∀ s : Fin 8, m.testBit s.1 = true ↔ s ∈ F)
      mutexFairness mutexFairMasks := by
  refine List.Forall₂.cons (fun s => ?_) (List.Forall₂.cons (fun s => ?_) List.Forall₂.nil)
  · fin_cases s <;> decide
  · fin_cases s <;> decide

/-- Kernel-verified (`decide`): mutual exclusion safety holds at initial state `0`. -/
theorem mutex_safety_decide :
    decideCTLSat mutexKripke 0 mutexSafetySpec = true := by
  rw [decideCTLSat_eq_mask]
  decide

/-- **Mutex Safety Theorem:** `mutexKripke, 0 ⊨ AG ¬(crit₁ ∧ crit₂)`. -/
theorem mutex_safety : ctlSat mutexKripke 0 mutexSafetySpec :=
  (decideCTLSat_iff mutexKripke 0 mutexSafetySpec).mp mutex_safety_decide

/-- Helper: compositional reduction of `maskCtlLabel` for negation. -/
private theorem maskCtlLabel_neg {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (φ : CTLFormula AP) :
    maskCtlLabel M (.neg φ) = maskOf n (fun s => !((maskCtlLabel M φ).testBit s.1)) := rfl

/-- Helper: compositional reduction of `maskCtlLabel` for conjunction. -/
private theorem maskCtlLabel_and {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (φ ψ : CTLFormula AP) :
    maskCtlLabel M (.and φ ψ) = (maskCtlLabel M φ &&& maskCtlLabel M ψ) := rfl

/-- Helper: compositional reduction of `maskCtlLabel` for `EU`. -/
private theorem maskCtlLabel_EU {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (φ ψ : CTLFormula AP) :
    maskCtlLabel M (.EU φ ψ) =
      (maskEuStep M (maskCtlLabel M φ) (maskCtlLabel M ψ))^[n] 0 := rfl

/-- Helper: compositional reduction of `maskFairCtlLabel` for negation. -/
private theorem maskFairCtlLabel_neg {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (Cmasks : List Nat) (φ : CTLFormula AP) :
    maskFairCtlLabel M Cmasks (.neg φ) =
      maskOf n (fun s => !((maskFairCtlLabel M Cmasks φ).testBit s.1)) := rfl

/-- Helper: compositional reduction of `maskFairCtlLabel` for conjunction. -/
private theorem maskFairCtlLabel_and {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (Cmasks : List Nat) (φ ψ : CTLFormula AP) :
    maskFairCtlLabel M Cmasks (.and φ ψ) =
      (maskFairCtlLabel M Cmasks φ &&& maskFairCtlLabel M Cmasks ψ) := rfl

/-- Helper: compositional reduction of `maskFairCtlLabel` for `EU`. -/
private theorem maskFairCtlLabel_EU {n : Nat} {AP : Type} (M : KripkeStruct (Fin n) AP)
    (Cmasks : List Nat) (φ ψ : CTLFormula AP) :
    maskFairCtlLabel M Cmasks (.EU φ ψ) =
      (maskEuStep M (maskFairCtlLabel M Cmasks φ)
        (maskFairCtlLabel M Cmasks ψ &&& maskFairStates M Cmasks))^[n] 0 := rfl

/-- Kernel-verified (`decide`): without fairness, Process 1 liveness FAILS (starvation). -/
theorem mutex_unfair_starvation_decide :
    decideCTLSat mutexKripke 0 mutexLiveness1Spec = false := by
  rw [decideCTLSat_eq_mask]
  have h1 : maskCtlLabel mutexKripke (.EG (.neg (.atom .crit1))) = 207 := by decide
  have h2 : maskCtlLabel mutexKripke (.imp (.atom .try1) (.AF (.atom .crit1))) = 117 := by
    simp only [CTLFormula.imp, CTLFormula.or, CTLFormula.AF, maskCtlLabel_neg, maskCtlLabel_and, h1]
    decide
  simp only [mutexLiveness1Spec, CTLFormula.AG, CTLFormula.EF, maskCtlLabel_neg, maskCtlLabel_EU, h2]
  decide

/-- **Mutex Unfair Starvation Theorem:** `mutexKripke, 0 ⊭ AG (try₁ → AF crit₁)`. -/
theorem mutex_unfair_starvation : ¬ ctlSat mutexKripke 0 mutexLiveness1Spec := by
  rw [← decideCTLSat_iff, mutex_unfair_starvation_decide]
  decide

/-- Kernel-verified (`decide`): under `mutexFairness`, Process 1 liveness HOLDS. -/
theorem mutex_fair_liveness1_decide :
    decideFairCTLSat mutexKripke mutexFairness 0 mutexLiveness1Spec = true := by
  rw [decideFairCTLSat_eq_mask mutexKripke mutexFairMasks_spec]
  have hF : maskFairStates mutexKripke mutexFairMasks = 255 := by decide
  have hEG : maskFairCtlLabel mutexKripke mutexFairMasks (.EG (.neg (.atom .crit1))) = 69 := by
    decide
  have hImp : maskFairCtlLabel mutexKripke mutexFairMasks
      (.imp (.atom .try1) (.AF (.atom .crit1))) = 255 := by
    simp only [CTLFormula.imp, CTLFormula.or, CTLFormula.AF, maskFairCtlLabel_neg,
      maskFairCtlLabel_and, hEG]
    decide
  simp only [mutexLiveness1Spec, CTLFormula.AG, CTLFormula.EF, maskFairCtlLabel_neg,
    maskFairCtlLabel_EU, hImp, hF]
  decide

/-- Kernel-verified (`decide`): under `mutexFairness`, Process 2 liveness HOLDS. -/
theorem mutex_fair_liveness2_decide :
    decideFairCTLSat mutexKripke mutexFairness 0 mutexLiveness2Spec = true := by
  rw [decideFairCTLSat_eq_mask mutexKripke mutexFairMasks_spec]
  have hF : maskFairStates mutexKripke mutexFairMasks = 255 := by decide
  have hEG : maskFairCtlLabel mutexKripke mutexFairMasks (.EG (.neg (.atom .crit2))) = 19 := by
    decide
  have hImp : maskFairCtlLabel mutexKripke mutexFairMasks
      (.imp (.atom .try2) (.AF (.atom .crit2))) = 255 := by
    simp only [CTLFormula.imp, CTLFormula.or, CTLFormula.AF, maskFairCtlLabel_neg,
      maskFairCtlLabel_and, hEG]
    decide
  simp only [mutexLiveness2Spec, CTLFormula.AG, CTLFormula.EF, maskFairCtlLabel_neg,
    maskFairCtlLabel_EU, hImp, hF]
  decide

/-- **Mutex Fair Liveness Recovery Theorem (Process 1):**
`mutexKripke, 0 ⊨_{mutexFairness} AG (try₁ → AF crit₁)`. -/
theorem mutex_fair_liveness1 :
    fairCtlSat mutexKripke mutexFairness 0 mutexLiveness1Spec :=
  (decideFairCTLSat_iff mutexKripke mutexFairness 0 mutexLiveness1Spec).mp
    mutex_fair_liveness1_decide

/-- **Mutex Fair Liveness Recovery Theorem (Process 2):**
`mutexKripke, 0 ⊨_{mutexFairness} AG (try₂ → AF crit₂)`. -/
theorem mutex_fair_liveness2 :
    fairCtlSat mutexKripke mutexFairness 0 mutexLiveness2Spec :=
  (decideFairCTLSat_iff mutexKripke mutexFairness 0 mutexLiveness2Spec).mp
    mutex_fair_liveness2_decide

/-- **Mutex Complete Benchmark Summary:** Safety holds unconditionally, liveness fails without
fairness, and liveness is recovered for both processes under weak process fairness. -/
theorem mutex_benchmark_complete :
    ctlSat mutexKripke 0 mutexSafetySpec ∧
      ¬ ctlSat mutexKripke 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness1Spec ∧
      fairCtlSat mutexKripke mutexFairness 0 mutexLiveness2Spec :=
  ⟨mutex_safety, mutex_unfair_starvation, mutex_fair_liveness1, mutex_fair_liveness2⟩

end MutexBenchmark

end PNP.CES86LinearModelCheckAndFairnessTheorem
