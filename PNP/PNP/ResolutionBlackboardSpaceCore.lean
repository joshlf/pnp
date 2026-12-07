/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import PNP.BlackboardSpaceSimulations

/-!
# Configurational Blackboard Resolution Space Core

Formalizes weakening-free configurational blackboard Resolution (`ResConfigProof`) over `CNF n`
together with its standard space and size measures, bidirectional equivalence with `ResSpaceProof`
and `DAGResProof`, logarithmic tree-resolution pebbling simulation, and the universal linear
clause-space upper bound, strictly within `[propext, Quot.sound]` (`Classical.choice`-free):

1. **Blackboard Resolution Configurations (`ResConfigStep`, `ResConfigProof`):**
   - Sequential memory configurations `𝕄₀ = [], 𝕄₁, ..., 𝕄_T` over `Clause n`, where each step is:
     - **Axiom Download (`download c`):** `𝕄_{t+1} = 𝕄_t ∪ {c}` for `c ∈ cnf`,
     - **Exact Inference (`resolve v iL iR`):** `𝕄_{t+1} = 𝕄_t ∪ {Res_v(𝕄_t[iL], 𝕄_t[iR])}`
       using `exactResolvent` whenever `⟨v, true⟩ ∈ 𝕄_t[iL]` and `⟨v, false⟩ ∈ 𝕄_t[iR]`,
     - **Erasure (`erase keep`):** `𝕄_{t+1} ⊆ 𝕄_t` keeping distinct slot indices `keep`.
   - Exact space measures on `π : ResConfigProof cnf`:
     - `π.length = π.steps.length` (time / step count),
     - `π.clauseSpace = max_t |𝕄_t|` (distinct clause count via `clauseSet`),
     - `π.varSpace = max_t |vars(𝕄_t)|` (distinct variables present in `𝕄_t`),
     - `π.totalSpace = max_t ∑_{C ∈ 𝕄_t} |C|` (total literal occurrences across distinct clauses),
     plus structural bounds `1 ≤ π.clauseSpace`, `π.clauseSpace ≤ π.totalSpace + 1`,
     `π.varSpace ≤ π.totalSpace`, `π.varSpace ≤ n`, `π.totalSpace ≤ (2 * n) * π.clauseSpace`,
     and choice-free soundness `resConfig_sound`.

2. **Bidirectional Simulations & Weakening Elimination (`ResConfigProof ↔ ResSpaceProof ↔ DAGResProof`):**
   - `resConfig_to_resSpace`: trace-preserving embedding into `PNP.BlackboardProofSpaceCore.ResSpaceProof`
     with exact equality on step count, `clauseSpace`, and `totalSpace`.
   - `resSpace_to_resConfig`: full weakening-elimination compiler from `ResSpaceProof` into
     weakening-free `ResConfigProof` preserving `steps.length ≤ π.steps.length`,
     `clauseSpace ≤ resClauseSpace π`, and `totalSpace ≤ resTotalSpace π`.
   - `resConfig_to_dagRes` (preserving `size ≤ π.steps.length` and width `≤ π.maxWidth`) and
     `dagRes_to_resConfig` (step count `≤ π.size` and `clauseSpace ≤ π.size ≤ π.size + 2`).

3. **Tree-Resolution Pebbling Space & Linear Universal Upper Bound:**
   - `treeRes_pebbling_space` (Esteban–Torán 2001): any `TreeResProof cnf` of size `S` and leaf count `L`
     compiles into a `ResConfigProof cnf` with `clauseSpace ≤ Nat.clog 2 L + 2 ≤ Nat.clog 2 (S + 1) + 2`
     and `steps.length ≤ 2 * S`.
   - `every_unsat_cnf_refutable_in_linear_clause_space`: every unsatisfiable `cnf : CNF n` admits a
     weakening-free `ResConfigProof cnf` with `clauseSpace ≤ n + 2`.

## Prior-Art Attribution

Basic Resolution clause space and tree-like pebbling space were studied independently in
`cslib-frontier` (`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace}.lean`,
Samuel Schlesinger). The present module extends `PNP.BlackboardProofSpaceCore` and
`PNP.BlackboardSpaceSimulations` over the concrete `Fin n` / `CNF n` / `DAGResProof` /
`TreeResProof` representation with weakening-free `ResConfigProof`, variable space, exact
weakening-elimination equivalence, and direct downstream hooks for pebbling substitution tradeoffs
and quadratic total-space lower bounds.

## References

- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1207.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.ResolutionBlackboardSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations

/-! ## Section 1: Exact Resolvent, Variable Space, and `ResConfigProof` -/

/-- Exact canonical resolvent of clauses `cL` and `cR` on pivot `v`, filtering `⟨v, true⟩`
from `cL` and `⟨v, false⟩` from `cR` and deduplicating literals. -/
def exactResolvent {n : Nat} (cL cR : Clause n) (v : Fin n) : Clause n :=
  dedupLits (cL.filter (fun l => decide (l ≠ ⟨v, true⟩)) ++
    cR.filter (fun l => decide (l ≠ ⟨v, false⟩)))

/-- Membership characterization for `exactResolvent cL cR v`. -/
theorem mem_exactResolvent {n : Nat} (cL cR : Clause n) (v : Fin n) (l : Lit n) :
    l ∈ exactResolvent cL cR v ↔ (l ∈ cL ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨v, false⟩) := by
  dsimp only [exactResolvent]
  rw [mem_dedupLits, List.mem_append, List.mem_filter, List.mem_filter]
  simp only [decide_eq_true_eq]

/-- Set-level characterization of `clauseSet (exactResolvent cL cR v)`. -/
theorem clauseSet_exactResolvent {n : Nat} (cL cR : Clause n) (v : Fin n) :
    clauseSet (exactResolvent cL cR v) =
      (clauseSet cL \ {⟨v, true⟩}) ∪ (clauseSet cR \ {⟨v, false⟩}) := by
  ext l
  simp only [clauseSet, List.mem_toFinset, mem_exactResolvent, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_singleton]

/-- Soundness of `exactResolvent` under any satisfying Boolean assignment `a`. -/
theorem exactResolvent_eval_true {n : Nat} {cL cR : Clause n} {v : Fin n} {a : Assignment n}
    (hL : cL.eval a = true) (hR : cR.eval a = true) :
    (exactResolvent cL cR v).eval a = true := by
  cases hav : a v with
  | false =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff cL a).mp hL
      have hne : l ≠ ⟨v, true⟩ := fun h => by
        subst h; simp [Lit.eval, hav] at hev
      exact (Clause.eval_eq_true_iff _ a).mpr
        ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, hne⟩), hev⟩
  | true =>
      obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff cR a).mp hR
      have hne : l ≠ ⟨v, false⟩ := fun h => by
        subst h; simp [Lit.eval, hav] at hev
      exact (Clause.eval_eq_true_iff _ a).mpr
        ⟨l, (mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hl, hne⟩), hev⟩

/-- Set of distinct propositional variables appearing in a blackboard configuration `cfg`. -/
def cfgVarSet {n : Nat} (cfg : List (Clause n)) : Finset (Fin n) :=
  (cfg.flatMap fun c => c.map Lit.var).toFinset

/-- Variable space of a configuration `cfg`: number of distinct variables appearing in `cfg`. -/
def cfgResVarSpace {n : Nat} (cfg : List (Clause n)) : Nat :=
  (cfgVarSet cfg).card

/-- Membership characterization for `cfgVarSet cfg`. -/
theorem mem_cfgVarSet_iff {n : Nat} {cfg : List (Clause n)} {v : Fin n} :
    v ∈ cfgVarSet cfg ↔ ∃ c ∈ cfg, ∃ l ∈ c, l.var = v := by
  simp only [cfgVarSet, List.mem_toFinset, List.mem_flatMap, List.mem_map]

/-- `cfgVarSet cfg` equals the union of variable images of distinct clauses in `cfg`. -/
theorem cfgVarSet_eq_biUnion {n : Nat} (cfg : List (Clause n)) :
    cfgVarSet cfg = (cfg.map clauseSet).toFinset.biUnion (Finset.image Lit.var) := by
  ext v
  constructor
  · intro hv
    obtain ⟨c, hc, l, hl, rfl⟩ := mem_cfgVarSet_iff.mp hv
    exact Finset.mem_biUnion.mpr ⟨clauseSet c,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩),
      Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩
  · intro hv
    obtain ⟨s, hs, hls⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l, hl, hlv⟩ := Finset.mem_image.mp hls
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact mem_cfgVarSet_iff.mpr ⟨c, hc, l, List.mem_toFinset.mp hl, hlv⟩

/-- Variable space is always bounded by total literal space: `cfgResVarSpace cfg ≤ cfgResTotalSpace cfg`. -/
theorem cfgResVarSpace_le_total {n : Nat} (cfg : List (Clause n)) :
    cfgResVarSpace cfg ≤ cfgResTotalSpace cfg := by
  dsimp only [cfgResVarSpace, cfgResTotalSpace]
  rw [cfgVarSet_eq_biUnion]
  calc
    ((cfg.map clauseSet).toFinset.biUnion (Finset.image Lit.var)).card
      ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, (s.image Lit.var).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, s.card := by
        apply Finset.sum_le_sum
        intro s _
        exact Finset.card_image_le

/-- Variable space of any configuration over `Fin n` is at most `n`. -/
theorem cfgResVarSpace_le_vars {n : Nat} (cfg : List (Clause n)) :
    cfgResVarSpace cfg ≤ n := by
  dsimp only [cfgResVarSpace]
  calc
    (cfgVarSet cfg).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ (cfgVarSet cfg)
    _ = n := Finset.card_fin n

/-- Total space of any configuration is at most `(2 * n) * cfgResClauseSpace cfg`. -/
theorem cfgResTotalSpace_le_mul_clauseSpace {n : Nat} (cfg : List (Clause n)) :
    cfgResTotalSpace cfg ≤ (2 * n) * cfgResClauseSpace cfg := by
  dsimp only [cfgResTotalSpace, cfgResClauseSpace]
  calc
    ∑ s ∈ (cfg.map clauseSet).toFinset, s.card
      ≤ ∑ _ ∈ (cfg.map clauseSet).toFinset, 2 * n := by
          apply Finset.sum_le_sum
          intro s hs
          rw [List.mem_toFinset, List.mem_map] at hs
          obtain ⟨c, _, rfl⟩ := hs
          rw [card_clauseSet_eq_clauseWidth]
          exact clauseWidth_le_two_mul c
    _ = (cfg.map clauseSet).toFinset.card * (2 * n) := by simp
    _ = (2 * n) * (cfg.map clauseSet).toFinset.card := Nat.mul_comm _ _

/-- Maximum clause width across a configuration (`0` for empty configuration). -/
def cfgMaxWidth {n : Nat} (cfg : List (Clause n)) : Nat :=
  cfg.foldl (fun m c => max m (clauseWidth c)) 0

/-- Every clause in `cfg` has width `≤ cfgMaxWidth cfg`. -/
theorem clauseWidth_le_cfgMaxWidth {n : Nat} {cfg : List (Clause n)} {c : Clause n}
    (hc : c ∈ cfg) : clauseWidth c ≤ cfgMaxWidth cfg := by
  suffices h : ∀ (cs : List (Clause n)) (init : Nat),
      (∀ x ∈ cs, clauseWidth x ≤ cs.foldl (fun m d => max m (clauseWidth d)) init) ∧
      init ≤ cs.foldl (fun m d => max m (clauseWidth d)) init from
    (h cfg 0).1 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨fun _ hx => False.elim (by cases hx), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (clauseWidth d))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- Weakening-free sequential transition step in configurational Blackboard Resolution over `Fin n`:
`download` loads an axiom clause from `cnf`, `resolve` adds the exact resolvent of two stored
clauses on pivot `v`, and `erase` retains a deduplicated selection of stored slots. -/
inductive ResConfigStep (n : Nat) where
  | download (c : Clause n)
  | resolve (v : Fin n) (iL iR : Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a single `ResConfigStep` to a clause configuration `cfg`. -/
def ResConfigStep.next {n : Nat} (cfg : List (Clause n)) : ResConfigStep n → List (Clause n)
  | .download c => cfg ++ [c]
  | .resolve v iL iR => cfg ++ [exactResolvent (cfg.getD iL []) (cfg.getD iR []) v]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Computable validity predicate for a single `ResConfigStep`. -/
def ResConfigStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    ResConfigStep n → Bool
  | .download c => decide (c ∈ cnf)
  | .resolve v iL iR =>
      match cfg[iL]?, cfg[iR]? with
      | some cL, some cR => decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR)
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < cfg.length))

/-- Final configuration reached after executing a sequence of `ResConfigStep`s from `cfg`. -/
def resConfigRun {n : Nat} (cfg : List (Clause n)) : List (ResConfigStep n) → List (Clause n)
  | [] => cfg
  | s :: ss => resConfigRun (s.next cfg) ss

/-- Trace of all configurations `[𝕄₀, 𝕄₁, ..., 𝕄_T]` produced from `cfg`. -/
def resConfigTrace {n : Nat} (cfg : List (Clause n)) :
    List (ResConfigStep n) → List (List (Clause n))
  | [] => [cfg]
  | s :: ss => cfg :: resConfigTrace (s.next cfg) ss

/-- Sequential validity checker for a sequence of `ResConfigStep`s. -/
def resConfigValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) :
    List (ResConfigStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf cfg && resConfigValid cnf (s.next cfg) ss

/-- `resConfigRun` distributes over step concatenation. -/
theorem resConfigRun_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) :
    resConfigRun cfg (s₁ ++ s₂) = resConfigRun (resConfigRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resConfigRun, ih]

/-- `resConfigValid` splits over step concatenation. -/
theorem resConfigValid_append {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) :
    resConfigValid cnf cfg (s₁ ++ s₂) =
      (resConfigValid cnf cfg s₁ && resConfigValid cnf (resConfigRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resConfigValid, resConfigRun, ih, Bool.and_assoc]

/-- Trace membership splitting across `s₁ ++ s₂`. -/
theorem mem_resConfigTrace_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) {m : List (Clause n)}
    (hm : m ∈ resConfigTrace cfg (s₁ ++ s₂)) :
    m ∈ resConfigTrace cfg s₁ ∨ m ∈ resConfigTrace (resConfigRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, resConfigTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- `resConfigRun cfg ss` is always a member of `resConfigTrace cfg ss`. -/
theorem resConfigRun_mem_trace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) :
    resConfigRun cfg ss ∈ resConfigTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Maximum clause space along `resConfigTrace cfg ss`. -/
def resConfigTraceClauseSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : Nat :=
  (resConfigTrace cfg ss).foldl (fun acc m => max acc (cfgResClauseSpace m)) 0

/-- Maximum variable space along `resConfigTrace cfg ss`. -/
def resConfigTraceVarSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : Nat :=
  (resConfigTrace cfg ss).foldl (fun acc m => max acc (cfgResVarSpace m)) 0

/-- Maximum total literal space along `resConfigTrace cfg ss`. -/
def resConfigTraceTotalSpace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : Nat :=
  (resConfigTrace cfg ss).foldl (fun acc m => max acc (cfgResTotalSpace m)) 0

/-- Maximum clause width along `resConfigTrace cfg ss`. -/
def resConfigTraceMaxWidth {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : Nat :=
  (resConfigTrace cfg ss).foldl (fun acc m => max acc (cfgMaxWidth m)) 0

private theorem foldl_max_le_helper {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      apply ih (max init (f x))
      · exact Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩
      · exact fun y hy => hall y (List.mem_cons_of_mem _ hy)

private theorem mem_le_foldl_max_helper {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have hgen : ∀ (ys : List α) (a : Nat),
      (∀ z ∈ ys, f z ≤ ys.foldl (fun acc y => max acc (f y)) a) ∧
      a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys
    induction ys with
    | nil =>
        intro a
        refine ⟨?_, Nat.le_refl a⟩
        intro _ h
        cases h
    | cons y ys ih =>
        intro a
        obtain ⟨ih1, ih2⟩ := ih (max a (f y))
        refine ⟨fun z hz => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) ih2
        · exact ih1 z hmem
  exact (hgen xs init).1 x hx

/-- Uniform upper bound for `resConfigTraceClauseSpace` over trace configurations. -/
theorem resConfigTraceClauseSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (B : Nat)
    (h : ∀ m ∈ resConfigTrace cfg ss, cfgResClauseSpace m ≤ B) :
    resConfigTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_helper cfgResClauseSpace (resConfigTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `resConfigTraceVarSpace` over trace configurations. -/
theorem resConfigTraceVarSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (B : Nat)
    (h : ∀ m ∈ resConfigTrace cfg ss, cfgResVarSpace m ≤ B) :
    resConfigTraceVarSpace cfg ss ≤ B :=
  foldl_max_le_helper cfgResVarSpace (resConfigTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `resConfigTraceTotalSpace` over trace configurations. -/
theorem resConfigTraceTotalSpace_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (B : Nat)
    (h : ∀ m ∈ resConfigTrace cfg ss, cfgResTotalSpace m ≤ B) :
    resConfigTraceTotalSpace cfg ss ≤ B :=
  foldl_max_le_helper cfgResTotalSpace (resConfigTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Uniform upper bound for `resConfigTraceMaxWidth` over trace configurations. -/
theorem resConfigTraceMaxWidth_le {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (B : Nat)
    (h : ∀ m ∈ resConfigTrace cfg ss, cfgMaxWidth m ≤ B) :
    resConfigTraceMaxWidth cfg ss ≤ B :=
  foldl_max_le_helper cfgMaxWidth (resConfigTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Append monotonicity for `resConfigTraceClauseSpace`. -/
theorem resConfigTraceClauseSpace_append_le {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) {B : Nat}
    (h1 : resConfigTraceClauseSpace cfg s₁ ≤ B)
    (h2 : resConfigTraceClauseSpace (resConfigRun cfg s₁) s₂ ≤ B) :
    resConfigTraceClauseSpace cfg (s₁ ++ s₂) ≤ B := by
  apply resConfigTraceClauseSpace_le
  intro m hm
  rcases mem_resConfigTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max_helper cfgResClauseSpace hL 0) h1
  · exact le_trans (mem_le_foldl_max_helper cfgResClauseSpace hR 0) h2

/-- Append monotonicity for `resConfigTraceTotalSpace`. -/
theorem resConfigTraceTotalSpace_append_le {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) {B : Nat}
    (h1 : resConfigTraceTotalSpace cfg s₁ ≤ B)
    (h2 : resConfigTraceTotalSpace (resConfigRun cfg s₁) s₂ ≤ B) :
    resConfigTraceTotalSpace cfg (s₁ ++ s₂) ≤ B := by
  apply resConfigTraceTotalSpace_le
  intro m hm
  rcases mem_resConfigTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max_helper cfgResTotalSpace hL 0) h1
  · exact le_trans (mem_le_foldl_max_helper cfgResTotalSpace hR 0) h2

/-- Weakening-free sequential blackboard Resolution refutation of `cnf` from `𝕄₀ = []`. -/
structure ResConfigProof {n : Nat} (cnf : CNF n) where
  steps : List (ResConfigStep n)
  valid : resConfigValid cnf [] steps = true
  derives_nil : [] ∈ resConfigRun [] steps

/-- Proof length (number of steps `T`) of a `ResConfigProof`. -/
def ResConfigProof.length {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : Nat :=
  π.steps.length

/-- Clause space `max_t |𝕄_t|` of a `ResConfigProof`. -/
def ResConfigProof.clauseSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : Nat :=
  resConfigTraceClauseSpace [] π.steps

/-- Variable space `max_t |vars(𝕄_t)|` of a `ResConfigProof`. -/
def ResConfigProof.varSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : Nat :=
  resConfigTraceVarSpace [] π.steps

/-- Total literal space `max_t ∑_{C ∈ 𝕄_t} |C|` of a `ResConfigProof`. -/
def ResConfigProof.totalSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : Nat :=
  resConfigTraceTotalSpace [] π.steps

/-- Maximum clause width encountered in any configuration of a `ResConfigProof`. -/
def ResConfigProof.maxWidth {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : Nat :=
  resConfigTraceMaxWidth [] π.steps

/-- Every configuration in the trace has `cfgResClauseSpace m ≤ π.clauseSpace`. -/
theorem cfgResClauseSpace_le_resConfig_clauseSpace {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) {m : List (Clause n)} (hm : m ∈ resConfigTrace [] π.steps) :
    cfgResClauseSpace m ≤ π.clauseSpace :=
  mem_le_foldl_max_helper cfgResClauseSpace hm 0

/-- Every configuration in the trace has `cfgResVarSpace m ≤ π.varSpace`. -/
theorem cfgResVarSpace_le_resConfig_varSpace {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) {m : List (Clause n)} (hm : m ∈ resConfigTrace [] π.steps) :
    cfgResVarSpace m ≤ π.varSpace :=
  mem_le_foldl_max_helper cfgResVarSpace hm 0

/-- Every configuration in the trace has `cfgResTotalSpace m ≤ π.totalSpace`. -/
theorem cfgResTotalSpace_le_resConfig_totalSpace {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) {m : List (Clause n)} (hm : m ∈ resConfigTrace [] π.steps) :
    cfgResTotalSpace m ≤ π.totalSpace :=
  mem_le_foldl_max_helper cfgResTotalSpace hm 0

/-- Every configuration in the trace has `cfgMaxWidth m ≤ π.maxWidth`. -/
theorem cfgMaxWidth_le_resConfig_maxWidth {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) {m : List (Clause n)} (hm : m ∈ resConfigTrace [] π.steps) :
    cfgMaxWidth m ≤ π.maxWidth :=
  mem_le_foldl_max_helper cfgMaxWidth hm 0

/-- Every `ResConfigProof` uses clause space at least `1` (since `[] ∈ 𝕄_T`). -/
theorem one_le_resConfig_clauseSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    1 ≤ π.clauseSpace := by
  have h1 : 1 ≤ cfgResClauseSpace (resConfigRun [] π.steps) := by
    dsimp only [cfgResClauseSpace]
    exact Finset.card_pos.mpr ⟨clauseSet [], List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  exact le_trans h1 (cfgResClauseSpace_le_resConfig_clauseSpace π (resConfigRun_mem_trace [] π.steps))

/-- Clause space is bounded by `totalSpace + 1` on any `ResConfigProof`. -/
theorem resConfig_clauseSpace_le_total_add_one {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    π.clauseSpace ≤ π.totalSpace + 1 := by
  apply resConfigTraceClauseSpace_le
  intro m hm
  exact le_trans (cfgResClauseSpace_le_total_add_one m)
    (Nat.add_le_add_right (cfgResTotalSpace_le_resConfig_totalSpace π hm) 1)

/-- Variable space is bounded by total space on any `ResConfigProof`. -/
theorem resConfig_varSpace_le_total {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    π.varSpace ≤ π.totalSpace := by
  apply resConfigTraceVarSpace_le
  intro m hm
  exact le_trans (cfgResVarSpace_le_total m) (cfgResTotalSpace_le_resConfig_totalSpace π hm)

/-- Variable space is bounded by `n` on any `ResConfigProof`. -/
theorem resConfig_varSpace_le_n {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    π.varSpace ≤ n := by
  apply resConfigTraceVarSpace_le
  intro m _
  exact cfgResVarSpace_le_vars m

/-- Total literal space is at most `(2 * n) * π.clauseSpace`. -/
theorem resConfig_totalSpace_le_mul_clauseSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    π.totalSpace ≤ (2 * n) * π.clauseSpace := by
  apply resConfigTraceTotalSpace_le
  intro m hm
  exact le_trans (cfgResTotalSpace_le_mul_clauseSpace m)
    (Nat.mul_le_mul_left (2 * n) (cfgResClauseSpace_le_resConfig_clauseSpace π hm))

/-- Single-step soundness of `ResConfigStep`. -/
theorem resConfigStep_sound {n : Nat} {cnf : CNF n} {cfg : List (Clause n)} {s : ResConfigStep n}
    (hs : s.isValid cnf cfg = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hcfg : ∀ c ∈ cfg, c.eval a = true) :
    ∀ c ∈ s.next cfg, c.eval a = true := by
  intro c hc
  cases s with
  | download c₀ =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact (CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hs)
  | resolve v iL iR =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        dsimp only [ResConfigStep.isValid] at hs
        rcases hL : cfg[iL]? with _ | cL
        · rw [hL] at hs; cases hs
        · rcases hR : cfg[iR]? with _ | cR
          · rw [hL, hR] at hs; cases hs
          · have hLmem : cfg.getD iL [] ∈ cfg := by
              have hlt : iL < cfg.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
              rw [bbGetD_eq_getElem cfg hlt []]
              exact List.getElem_mem hlt
            have hRmem : cfg.getD iR [] ∈ cfg := by
              have hlt : iR < cfg.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
              rw [bbGetD_eq_getElem cfg hlt []]
              exact List.getElem_mem hlt
            exact exactResolvent_eval_true (hcfg _ hLmem) (hcfg _ hRmem)
  | erase keep =>
      simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg c (mem_map_getD_of_lt hs.2 hc)

/-- Soundness of `ResConfigProof` (choice-free `[propext, Quot.sound]`): refutability implies
`cnf.Unsatisfiable`. -/
theorem resConfig_sound {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (Clause n)) (ss : List (ResConfigStep n)),
          resConfigValid cnf cfg ss = true →
          (∀ c ∈ cfg, c.eval a = true) →
          ∀ c ∈ resConfigRun cfg ss, c.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg c hc; exact hcfg c hc
        | cons s ss ih =>
            intro hval hcfg c hc
            simp only [resConfigValid, Bool.and_eq_true] at hval
            exact ih (s.next cfg) hval.2 (resConfigStep_sound hval.1 ha hcfg) c hc
      have hnil := hrun [] π.steps π.valid (fun _ hc => nomatch hc) [] π.derives_nil
      cases hnil

/-- Word-level `unSatWord` soundness of `ResConfigProof`. -/
theorem resConfig_sound_unSatWord {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (resConfig_sound π)

/-! ## Section 2: Bidirectional Equivalence with `ResSpaceProof` and `DAGResProof` -/

/-- Translate a single `ResConfigStep` in current configuration `cfg` into a `ResSpaceStep`. -/
def resConfigStepToResSpace {n : Nat} (cfg : List (Clause n)) :
    ResConfigStep n → ResSpaceStep n
  | .download c => .axiomClause c
  | .resolve v iL iR => .resolve v iL iR (exactResolvent (cfg.getD iL []) (cfg.getD iR []) v)
  | .erase keep => .erase keep

/-- Thread configuration `cfg` to translate a `ResConfigStep` sequence into `ResSpaceStep`s. -/
def resConfigToResSpaceSteps {n : Nat} (cfg : List (Clause n)) :
    List (ResConfigStep n) → List (ResSpaceStep n)
  | [] => []
  | s :: ss => resConfigStepToResSpace cfg s :: resConfigToResSpaceSteps (s.next cfg) ss

private theorem resConfigStepToResSpace_next {n : Nat} (cfg : List (Clause n))
    (s : ResConfigStep n) :
    (resConfigStepToResSpace cfg s).next cfg = s.next cfg := by
  cases s <;> rfl

private theorem resConfigStepToResSpace_isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (s : ResConfigStep n) (hs : s.isValid cnf cfg = true) :
    (resConfigStepToResSpace cfg s).isValid cnf cfg = true := by
  cases s with
  | download c => exact hs
  | erase keep => exact hs
  | resolve v iL iR =>
      dsimp only [ResConfigStep.isValid] at hs
      dsimp only [resConfigStepToResSpace, ResSpaceStep.isValid]
      rcases hL : cfg[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : cfg[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · simp only [hL, hR] at hs ⊢
          have hiL : iL < cfg.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
          have hiR : iR < cfg.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
          have hcL : cfg.getD iL [] = cL := by
            rw [bbGetD_eq_getElem cfg hiL []]
            exact Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
          have hcR : cfg.getD iR [] = cR := by
            rw [bbGetD_eq_getElem cfg hiR []]
            exact Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
          rw [hcL, hcR]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs ⊢
          refine ⟨⟨⟨hs.1, hs.2⟩, ?_⟩, ?_⟩
          · intro lt hlt
            by_cases heq : lt = ⟨v, true⟩
            · exact Or.inl heq
            · exact Or.inr ((mem_exactResolvent cL cR v lt).mpr (Or.inl ⟨hlt, heq⟩))
          · intro lt hlt
            by_cases heq : lt = ⟨v, false⟩
            · exact Or.inl heq
            · exact Or.inr ((mem_exactResolvent cL cR v lt).mpr (Or.inr ⟨hlt, heq⟩))

/-- `resConfigToResSpaceSteps` preserves exact configuration traces, runs, and validity. -/
theorem resConfigToResSpaceSteps_spec {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (hv : resConfigValid cnf cfg ss = true) :
    resSpaceValid cnf cfg (resConfigToResSpaceSteps cfg ss) = true ∧
    resSpaceRun cfg (resConfigToResSpaceSteps cfg ss) = resConfigRun cfg ss ∧
    resSpaceTrace cfg (resConfigToResSpaceSteps cfg ss) = resConfigTrace cfg ss ∧
    (resConfigToResSpaceSteps cfg ss).length = ss.length := by
  induction ss generalizing cfg with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hv
      have hs := resConfigStepToResSpace_isValid cnf cfg s hv.1
      have hnext := resConfigStepToResSpace_next cfg s
      obtain ⟨ihv, ihr, iht, ihl⟩ := ih (s.next cfg) hv.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [resConfigToResSpaceSteps, resSpaceValid, hs, hnext, ihv, Bool.and_self]
      · simp only [resConfigToResSpaceSteps, resSpaceRun, resConfigRun, hnext, ihr]
      · simp only [resConfigToResSpaceSteps, resConfigTrace, resSpaceTrace, hnext, iht]
      · simp only [resConfigToResSpaceSteps, List.length_cons, ihl]

/-- Compile any weakening-free `ResConfigProof` into a `ResSpaceProof` preserving trace, length,
`clauseSpace`, and `totalSpace` identically. -/
def ResConfigProof.toResSpace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    ResSpaceProof cnf where
  steps := resConfigToResSpaceSteps [] π.steps
  valid := (resConfigToResSpaceSteps_spec cnf [] π.steps π.valid).1
  derives_nil := by
    rw [(resConfigToResSpaceSteps_spec cnf [] π.steps π.valid).2.1]
    exact π.derives_nil

/-- Exact step-count and space preservation for `ResConfigProof.toResSpace`. -/
theorem resConfig_toResSpace_preserves {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    π.toResSpace.steps.length = π.steps.length ∧
    resClauseSpace π.toResSpace = π.clauseSpace ∧
    resTotalSpace π.toResSpace = π.totalSpace := by
  obtain ⟨_, _, htr, hlen⟩ := resConfigToResSpaceSteps_spec cnf [] π.steps π.valid
  refine ⟨hlen, ?_, ?_⟩
  · dsimp only [resClauseSpace, ResConfigProof.clauseSpace, resTraceClauseSpace,
      resConfigTraceClauseSpace, ResConfigProof.toResSpace]
    rw [htr]
  · dsimp only [resTotalSpace, ResConfigProof.totalSpace, resTraceTotalSpace,
      resConfigTraceTotalSpace, ResConfigProof.toResSpace]
    rw [htr]

/-! ### Weakening Elimination: `ResSpaceProof → ResConfigProof` -/

private def clauseEqSetBool {n : Nat} (c₁ c₂ : Clause n) : Bool :=
  c₁.all (fun l => decide (l ∈ c₂)) && c₂.all (fun l => decide (l ∈ c₁))

private theorem clauseEqSetBool_true_iff {n : Nat} (c₁ c₂ : Clause n) :
    clauseEqSetBool c₁ c₂ = true ↔ clauseSet c₁ = clauseSet c₂ := by
  simp only [clauseEqSetBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Finset.ext_iff, clauseSet, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩ l
    exact ⟨fun hl => h1 l hl, fun hl => h2 l hl⟩
  · intro h
    exact ⟨fun l hl => (h l).mp hl, fun l hl => (h l).mpr hl⟩

private def findClauseIdxAux {n : Nat} (target : Clause n) : List (Clause n) → Nat → Option Nat
  | [], _ => none
  | c :: cs, k => if clauseEqSetBool c target then some k else findClauseIdxAux target cs (k + 1)

private theorem findClauseIdxAux_some {n : Nat} (target : Clause n) (xs : List (Clause n))
    (k j : Nat) (h : findClauseIdxAux target xs k = some j) :
    k ≤ j ∧ j - k < xs.length ∧ clauseSet (xs.getD (j - k) []) = clauseSet target := by
  induction xs generalizing k with
  | nil => simp [findClauseIdxAux] at h
  | cons c cs ih =>
      dsimp only [findClauseIdxAux] at h
      split at h
      · rename_i heq
        injection h with hkj
        subst hkj
        exact ⟨le_refl _, by simp, by
          simp; exact (clauseEqSetBool_true_iff c target).mp (by simpa using heq)⟩
      · obtain ⟨hkj, hlt, hset⟩ := ih (k + 1) h
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [hsub]
        simpa using hset

private theorem findClauseIdxAux_none {n : Nat} (target : Clause n) (xs : List (Clause n))
    (k : Nat) (h : findClauseIdxAux target xs k = none) :
    ∀ c ∈ xs, clauseSet c ≠ clauseSet target := by
  induction xs generalizing k with
  | nil => intro _ hc; nomatch hc
  | cons c cs ih =>
      dsimp only [findClauseIdxAux] at h
      split at h
      · cases h
      · rename_i hne
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hcs
        · intro heq
          apply hne
          exact (clauseEqSetBool_true_iff d target).mpr heq
        · exact ih (k + 1) h d hcs

private def memBoolNat (x : Nat) (xs : List Nat) : Bool :=
  xs.any (· == x)

private theorem memBoolNat_eq_true {x : Nat} {xs : List Nat} :
    memBoolNat x xs = true ↔ x ∈ xs := by
  simp only [memBoolNat, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private def dedupNatsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if memBoolNat x seen then dedupNatsAux seen xs else x :: dedupNatsAux (x :: seen) xs

private def dedupNats (xs : List Nat) : List Nat :=
  dedupNatsAux [] xs

private theorem dedupNatsAux_nodup_and_mem (seen xs : List Nat) (hseen : seen.Nodup) :
    (dedupNatsAux seen xs).Nodup ∧
    (∀ y ∈ dedupNatsAux seen xs, y ∈ xs ∧ y ∉ seen) ∧
    (∀ y ∈ xs, y ∈ seen ∨ y ∈ dedupNatsAux seen xs) := by
  induction xs generalizing seen with
  | nil => refine ⟨?_, ?_, ?_⟩ <;> simp [dedupNatsAux]
  | cons x xs ih =>
      dsimp only [dedupNatsAux]
      split
      · rename_i hmem
        have hx : x ∈ seen := memBoolNat_eq_true.mp hmem
        obtain ⟨hnd, hm1, hm2⟩ := ih seen hseen
        refine ⟨hnd, fun y hy => ?_, fun y hy => ?_⟩
        · exact ⟨List.mem_cons_of_mem _ (hm1 y hy).1, (hm1 y hy).2⟩
        · rcases List.mem_cons.mp hy with rfl | hxs
          · exact Or.inl hx
          · exact hm2 y hxs
      · rename_i hnmem
        have hx : x ∉ seen := fun h => hnmem (memBoolNat_eq_true.mpr h)
        obtain ⟨hnd, hm1, hm2⟩ := ih (x :: seen) (List.nodup_cons.mpr ⟨hx, hseen⟩)
        refine ⟨List.nodup_cons.mpr ⟨fun h => (hm1 x h).2 List.mem_cons_self, hnd⟩,
          fun y hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hrest
          · exact ⟨List.mem_cons_self, hx⟩
          · exact ⟨List.mem_cons_of_mem _ (hm1 y hrest).1,
              fun hs => (hm1 y hrest).2 (List.mem_cons_of_mem _ hs)⟩
        · rcases List.mem_cons.mp hy with rfl | hxs
          · exact Or.inr List.mem_cons_self
          · rcases hm2 y hxs with hs | hd
            · rcases List.mem_cons.mp hs with rfl | hs0
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hs0
            · exact Or.inr (List.mem_cons_of_mem _ hd)

private theorem dedupNats_nodup (xs : List Nat) : (dedupNats xs).Nodup :=
  (dedupNatsAux_nodup_and_mem [] xs List.nodup_nil).1

private theorem mem_dedupNats_iff (xs : List Nat) (y : Nat) : y ∈ dedupNats xs ↔ y ∈ xs := by
  have h := dedupNatsAux_nodup_and_mem [] xs List.nodup_nil
  constructor
  · exact fun hy => (h.2.1 y hy).1
  · exact fun hy => (h.2.2 y hy).resolve_left (by simp)

private def findNatIdxAux (x : Nat) : List Nat → Nat → Nat
  | [], k => k
  | y :: ys, k => if x == y then k else findNatIdxAux x ys (k + 1)

private theorem findNatIdxAux_spec (x : Nat) (ys : List Nat) (k : Nat) (hx : x ∈ ys) :
    let idx := findNatIdxAux x ys k
    k ≤ idx ∧ idx - k < ys.length ∧ ys.getD (idx - k) 0 = x := by
  induction ys generalizing k with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [findNatIdxAux]
      split
      · rename_i heq
        have hxy : x = y := beq_iff_eq.mp heq
        exact ⟨le_refl _, by simp, by simp [hxy]⟩
      · rename_i hne
        have hne' : x ≠ y := fun h => hne (beq_iff_eq.mpr h)
        have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne'
        obtain ⟨hki, hlt, hget⟩ := ih (k + 1) hmem
        have hsub : findNatIdxAux x ys (k + 1) - k = (findNatIdxAux x ys (k + 1) - (k + 1)) + 1 := by
          omega
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [hsub]
        simpa using hget

private theorem finset_sum_image_le_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → Nat) :
    ∑ u ∈ s.image f, g u ≤ ∑ x ∈ s, g (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hmem : f a ∈ s.image f
      · rw [Finset.insert_eq_of_mem hmem]
        exact le_trans ih (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hmem]
        exact Nat.add_le_add_left ih (g (f a))

private structure ResSimInv {n : Nat} (cfg cfg' : List (Clause n)) (idxMap : List Nat) : Prop where
  map_len : idxMap.length = cfg.length
  map_spec : ∀ i (_ : i < cfg.length),
    idxMap.getD i 0 < cfg'.length ∧
    clauseSet (cfg'.getD (idxMap.getD i 0) []) ⊆ clauseSet (cfg.getD i [])
  rep_exists : ∃ rep : Finset (Lit n) → Finset (Lit n),
    (∀ s ∈ (cfg.map clauseSet).toFinset, rep s ⊆ s) ∧
    (∀ i (_ : i < cfg.length),
      clauseSet (cfg'.getD (idxMap.getD i 0) []) = rep (clauseSet (cfg.getD i []))) ∧
    (cfg'.map clauseSet).toFinset ⊆ ((cfg.map clauseSet).toFinset).image rep

private theorem resSimInv_clauseSpace_le {n : Nat} {cfg cfg' : List (Clause n)}
    {idxMap : List Nat} (hinv : ResSimInv cfg cfg' idxMap) :
    cfgResClauseSpace cfg' ≤ cfgResClauseSpace cfg := by
  obtain ⟨rep, _, _, himg⟩ := hinv.rep_exists
  dsimp only [cfgResClauseSpace]
  exact le_trans (Finset.card_le_card himg) Finset.card_image_le

private theorem resSimInv_totalSpace_le {n : Nat} {cfg cfg' : List (Clause n)}
    {idxMap : List Nat} (hinv : ResSimInv cfg cfg' idxMap) :
    cfgResTotalSpace cfg' ≤ cfgResTotalSpace cfg := by
  obtain ⟨rep, hsub, _, himg⟩ := hinv.rep_exists
  dsimp only [cfgResTotalSpace]
  calc
    ∑ u ∈ (cfg'.map clauseSet).toFinset, u.card
      ≤ ∑ u ∈ ((cfg.map clauseSet).toFinset).image rep, u.card := Finset.sum_le_sum_of_subset himg
    _ ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, (rep s).card :=
        finset_sum_image_le_sum (cfg.map clauseSet).toFinset rep Finset.card
    _ ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, s.card := by
        apply Finset.sum_le_sum
        intro s hs
        exact Finset.card_le_card (hsub s hs)

private structure ResSimOut {n : Nat} (cnf : CNF n) (cfg cfg' : List (Clause n))
    (ss : List (ResSpaceStep n)) where
  steps : List (ResConfigStep n)
  valid : resConfigValid cnf cfg' steps = true
  lenLe : steps.length ≤ ss.length
  clauseSpLe : resConfigTraceClauseSpace cfg' steps ≤ resTraceClauseSpace cfg ss
  totalSpLe : resConfigTraceTotalSpace cfg' steps ≤ resTraceTotalSpace cfg ss
  finalNil : [] ∈ resSpaceRun cfg ss → [] ∈ resConfigRun cfg' steps

private theorem toFinset_map_clauseSet_snoc {n : Nat} (xs : List (Clause n)) (c : Clause n) :
    ((xs ++ [c]).map clauseSet).toFinset = insert (clauseSet c) (xs.map clauseSet).toFinset := by
  ext s
  simp only [List.map_append, List.map_singleton, List.toFinset_append, Finset.mem_union,
    Finset.mem_insert, List.mem_toFinset, List.mem_singleton, or_comm]

private theorem resSimInv_snoc_eq {n : Nat} {cfg cfg' : List (Clause n)} {idxMap : List Nat}
    (hinv : ResSimInv cfg cfg' idxMap) {c : Clause n} {k : Nat} (hk : k < cfg.length)
    (hkeq : clauseSet (cfg.getD k []) = clauseSet c) :
    ResSimInv (cfg ++ [c]) cfg' (idxMap ++ [idxMap.getD k 0]) := by
  let j := idxMap.getD k 0
  have hj := hinv.map_spec k hk
  refine ⟨by simp [hinv.map_len], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < cfg.length
    · rw [bbGetD_append_left idxMap [j] (by rw [hinv.map_len]; exact hilt)]
      rw [bbGetD_append_left cfg [c] hilt]
      exact hinv.map_spec i hilt
    · have hieq : i = cfg.length := by omega
      subst hieq
      have h1 : (idxMap ++ [j]).getD cfg.length 0 = j := by
        have hm := hinv.map_len
        conv_lhs => arg 2; rw [← hm]
        exact bbGetD_append_self idxMap j [] 0
      have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
      rw [h1, h2, ← hkeq]
      exact hj
  · obtain ⟨rep, hsub, hmap, himg⟩ := hinv.rep_exists
    refine ⟨rep, ?_, ?_, ?_⟩
    · intro x hx
      rw [toFinset_map_clauseSet_snoc, Finset.mem_insert] at hx
      rcases hx with rfl | hx0
      · rw [← hkeq]
        apply hsub
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨cfg.getD k [], ?_, rfl⟩
        rw [bbGetD_eq_getElem cfg hk []]; exact List.getElem_mem hk
      · exact hsub x hx0
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < cfg.length
      · rw [bbGetD_append_left idxMap [j] (by rw [hinv.map_len]; exact hilt)]
        rw [bbGetD_append_left cfg [c] hilt]
        exact hmap i hilt
      · have hieq : i = cfg.length := by omega
        subst hieq
        have h1 : (idxMap ++ [j]).getD cfg.length 0 = j := by
          have hm := hinv.map_len
          conv_lhs => arg 2; rw [← hm]
          exact bbGetD_append_self idxMap j [] 0
        have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
        rw [h1, h2, ← hkeq]
        exact hmap k hk
    · refine Finset.Subset.trans himg (Finset.image_subset_image ?_)
      rw [toFinset_map_clauseSet_snoc]
      exact Finset.subset_insert _ _

private theorem resSimInv_snoc_sub {n : Nat} {cfg cfg' : List (Clause n)} {idxMap : List Nat}
    (hinv : ResSimInv cfg cfg' idxMap) {c : Clause n}
    (hcnot : clauseSet c ∉ (cfg.map clauseSet).toFinset)
    {refIdx : Nat} (href : refIdx < cfg.length)
    (hsubRef : clauseSet (cfg'.getD (idxMap.getD refIdx 0) []) ⊆ clauseSet c) :
    ResSimInv (cfg ++ [c]) cfg' (idxMap ++ [idxMap.getD refIdx 0]) := by
  classical
  let j := idxMap.getD refIdx 0
  have hj := hinv.map_spec refIdx href
  refine ⟨by simp [hinv.map_len], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < cfg.length
    · rw [bbGetD_append_left idxMap [j] (by rw [hinv.map_len]; exact hilt)]
      rw [bbGetD_append_left cfg [c] hilt]
      exact hinv.map_spec i hilt
    · have hieq : i = cfg.length := by omega
      subst hieq
      have h1 : (idxMap ++ [j]).getD cfg.length 0 = j := by
        have hm := hinv.map_len
        conv_lhs => arg 2; rw [← hm]
        exact bbGetD_append_self idxMap j [] 0
      have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
      rw [h1, h2]
      exact ⟨hj.1, hsubRef⟩
  · obtain ⟨rep, hsub, hmap, himg⟩ := hinv.rep_exists
    let rep' : Finset (Lit n) → Finset (Lit n) :=
      fun x => if x = clauseSet c then clauseSet (cfg'.getD j []) else rep x
    have hsub_rep : ∀ x ∈ (cfg.map clauseSet).toFinset, rep' x = rep x := by
      intro x hx
      have hne : x ≠ clauseSet c := fun heq => hcnot (heq ▸ hx)
      simp [rep', hne]
    refine ⟨rep', ?_, ?_, ?_⟩
    · intro x hx
      rw [toFinset_map_clauseSet_snoc, Finset.mem_insert] at hx
      rcases hx with rfl | hx0
      · simp only [rep', ↓reduceIte]; exact hsubRef
      · rw [hsub_rep x hx0]; exact hsub x hx0
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < cfg.length
      · rw [bbGetD_append_left idxMap [j] (by rw [hinv.map_len]; exact hilt)]
        rw [bbGetD_append_left cfg [c] hilt]
        have hmemS : clauseSet (cfg.getD i []) ∈ (cfg.map clauseSet).toFinset := by
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨cfg.getD i [], ?_, rfl⟩
          rw [bbGetD_eq_getElem cfg hilt []]; exact List.getElem_mem hilt
        rw [hsub_rep _ hmemS]
        exact hmap i hilt
      · have hieq : i = cfg.length := by omega
        subst hieq
        have h1 : (idxMap ++ [j]).getD cfg.length 0 = j := by
          have hm := hinv.map_len
          conv_lhs => arg 2; rw [← hm]
          exact bbGetD_append_self idxMap j [] 0
        have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
        rw [h1, h2]
        simp [rep', j]
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (himg hu)
      refine Finset.mem_image.mpr ⟨x, ?_, hsub_rep x hx⟩
      rw [toFinset_map_clauseSet_snoc]
      exact Finset.mem_insert_of_mem hx

private theorem resSimInv_snoc_fresh {n : Nat} {cfg cfg' : List (Clause n)} {idxMap : List Nat}
    (hinv : ResSimInv cfg cfg' idxMap) {c cOut : Clause n}
    (hcnot : clauseSet c ∉ (cfg.map clauseSet).toFinset)
    (hsubOut : clauseSet cOut ⊆ clauseSet c) :
    ResSimInv (cfg ++ [c]) (cfg' ++ [cOut]) (idxMap ++ [cfg'.length]) := by
  classical
  refine ⟨by simp [hinv.map_len], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < cfg.length
    · rw [bbGetD_append_left idxMap [cfg'.length] (by rw [hinv.map_len]; exact hilt)]
      rw [bbGetD_append_left cfg [c] hilt]
      have h0 := hinv.map_spec i hilt
      rw [bbGetD_append_left cfg' [cOut] h0.1]
      exact ⟨Nat.lt_trans h0.1 (by simp), h0.2⟩
    · have hieq : i = cfg.length := by omega
      subst hieq
      have h1 : (idxMap ++ [cfg'.length]).getD cfg.length 0 = cfg'.length := by
        have hm := hinv.map_len
        conv_lhs => arg 2; rw [← hm]
        exact bbGetD_append_self idxMap cfg'.length [] 0
      have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
      have h3 : (cfg' ++ [cOut]).getD cfg'.length [] = cOut := bbGetD_append_self cfg' cOut [] []
      rw [h1, h2, h3]
      exact ⟨by simp, hsubOut⟩
  · obtain ⟨rep, hsub, hmap, himg⟩ := hinv.rep_exists
    let rep' : Finset (Lit n) → Finset (Lit n) :=
      fun x => if x = clauseSet c then clauseSet cOut else rep x
    have hsub_rep : ∀ x ∈ (cfg.map clauseSet).toFinset, rep' x = rep x := by
      intro x hx
      have hne : x ≠ clauseSet c := fun heq => hcnot (heq ▸ hx)
      simp [rep', hne]
    refine ⟨rep', ?_, ?_, ?_⟩
    · intro x hx
      rw [toFinset_map_clauseSet_snoc, Finset.mem_insert] at hx
      rcases hx with rfl | hx0
      · simp only [rep', ↓reduceIte]; exact hsubOut
      · rw [hsub_rep x hx0]; exact hsub x hx0
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < cfg.length
      · rw [bbGetD_append_left idxMap [cfg'.length] (by rw [hinv.map_len]; exact hilt)]
        rw [bbGetD_append_left cfg [c] hilt]
        have h0 := hinv.map_spec i hilt
        rw [bbGetD_append_left cfg' [cOut] h0.1]
        have hmemS : clauseSet (cfg.getD i []) ∈ (cfg.map clauseSet).toFinset := by
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨cfg.getD i [], ?_, rfl⟩
          rw [bbGetD_eq_getElem cfg hilt []]; exact List.getElem_mem hilt
        rw [hsub_rep _ hmemS]
        exact hmap i hilt
      · have hieq : i = cfg.length := by omega
        subst hieq
        have h1 : (idxMap ++ [cfg'.length]).getD cfg.length 0 = cfg'.length := by
          have hm := hinv.map_len
          conv_lhs => arg 2; rw [← hm]
          exact bbGetD_append_self idxMap cfg'.length [] 0
        have h2 : (cfg ++ [c]).getD cfg.length [] = c := bbGetD_append_self cfg c [] []
        have h3 : (cfg' ++ [cOut]).getD cfg'.length [] = cOut := bbGetD_append_self cfg' cOut [] []
        rw [h1, h2, h3]
        simp [rep']
    · intro u hu
      rw [toFinset_map_clauseSet_snoc, Finset.mem_insert] at hu
      rcases hu with rfl | hu0
      · refine Finset.mem_image.mpr ⟨clauseSet c, ?_, by simp [rep']⟩
        rw [toFinset_map_clauseSet_snoc]; exact Finset.mem_insert_self _ _
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (himg hu0)
        refine Finset.mem_image.mpr ⟨x, ?_, hsub_rep x hx⟩
        rw [toFinset_map_clauseSet_snoc]; exact Finset.mem_insert_of_mem hx

private def memBoolLit {n : Nat} (l : Lit n) (c : Clause n) : Bool :=
  c.any (· == l)

private theorem memBoolLit_eq_true {n : Nat} {l : Lit n} {c : Clause n} :
    memBoolLit l c = true ↔ l ∈ c := by
  simp only [memBoolLit, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hl => ⟨l, hl, rfl⟩⟩

private def resSimStepData {n : Nat} (cfg cfg' : List (Clause n)) (idxMap : List Nat) :
    ResSpaceStep n → List (ResConfigStep n) × List Nat
  | .axiomClause c =>
      match findClauseIdxAux c cfg 0 with
      | some k => ([], idxMap ++ [idxMap.getD k 0])
      | none => ([.download c], idxMap ++ [cfg'.length])
  | .weaken idx c =>
      match findClauseIdxAux c cfg 0 with
      | some k => ([], idxMap ++ [idxMap.getD k 0])
      | none => ([], idxMap ++ [idxMap.getD idx 0])
  | .resolve v iL iR c =>
      match findClauseIdxAux c cfg 0 with
      | some k => ([], idxMap ++ [idxMap.getD k 0])
      | none =>
          let jL := idxMap.getD iL 0
          let jR := idxMap.getD iR 0
          let dL := cfg'.getD jL []
          let dR := cfg'.getD jR []
          if memBoolLit ⟨v, true⟩ dL = false then ([], idxMap ++ [jL])
          else if memBoolLit ⟨v, false⟩ dR = false then ([], idxMap ++ [jR])
          else ([.resolve v jL jR], idxMap ++ [cfg'.length])
  | .erase keep =>
      let mapped := keep.map fun i => idxMap.getD i 0
      let keep' := dedupNats mapped
      ([.erase keep'], mapped.map fun j => findNatIdxAux j keep' 0)

private theorem resSimStep_spec {n : Nat} (cnf : CNF n) (cfg cfg' : List (Clause n))
    (idxMap : List Nat) (hinv : ResSimInv cfg cfg' idxMap)
    (s : ResSpaceStep n) (hs : s.isValid cnf cfg = true) :
    let out := resSimStepData cfg cfg' idxMap s
    out.1.length ≤ 1 ∧
    resConfigValid cnf cfg' out.1 = true ∧
    ResSimInv (s.next cfg) (resConfigRun cfg' out.1) out.2 ∧
    resConfigTraceClauseSpace cfg' out.1 ≤
      max (cfgResClauseSpace cfg) (cfgResClauseSpace (s.next cfg)) ∧
    resConfigTraceTotalSpace cfg' out.1 ≤
      max (cfgResTotalSpace cfg) (cfgResTotalSpace (s.next cfg)) := by
  dsimp only
  cases s with
  | axiomClause c =>
      have hcin : c ∈ cnf := of_decide_eq_true hs
      dsimp only [resSimStepData]
      cases hfind : findClauseIdxAux c cfg 0 with
      | some k =>
          have hkspec := findClauseIdxAux_some c cfg 0 k hfind
          have hklt : k < cfg.length := by simpa using hkspec.2.1
          have hk_eq : clauseSet (cfg.getD k []) = clauseSet c := by simpa using hkspec.2.2
          have hinv' := resSimInv_snoc_eq hinv hklt hk_eq
          refine ⟨by simp, rfl, hinv', ?_, ?_⟩
          · apply resConfigTraceClauseSpace_le
            intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
            exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
          · apply resConfigTraceTotalSpace_le
            intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
            exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
      | none =>
          have hfresh := findClauseIdxAux_none c cfg 0 hfind
          have hcnot : clauseSet c ∉ (cfg.map clauseSet).toFinset := by
            intro hmem; rw [List.mem_toFinset, List.mem_map] at hmem
            obtain ⟨d, hd, hdeq⟩ := hmem; exact hfresh d hd hdeq
          let st : ResConfigStep n := .download c
          have hst : st.isValid cnf cfg' = true := decide_eq_true hcin
          have hinv' := resSimInv_snoc_fresh hinv (cOut := c) hcnot (Finset.Subset.refl _)
          refine ⟨by simp, by simp [resConfigValid, st, hst], hinv', ?_, ?_⟩
          · apply resConfigTraceClauseSpace_le
            intro m hm
            simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
            · exact le_trans (resSimInv_clauseSpace_le hinv') (le_max_right _ _)
          · apply resConfigTraceTotalSpace_le
            intro m hm
            simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
            · exact le_trans (resSimInv_totalSpace_le hinv') (le_max_right _ _)
  | weaken idx c =>
      dsimp only [ResSpaceStep.isValid] at hs
      dsimp only [resSimStepData]
      rcases hget : cfg[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hidxLt : idx < cfg.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        have hc₀Eq : cfg.getD idx [] = c₀ := by
          rw [bbGetD_eq_getElem cfg hidxLt []]
          exact Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans hget)
        have hcsub : clauseSet c₀ ⊆ clauseSet c := by
          intro l hl
          rw [clauseSet, List.mem_toFinset] at hl ⊢
          exact of_decide_eq_true (List.all_eq_true.mp hs l hl)
        cases hfind : findClauseIdxAux c cfg 0 with
        | some k =>
            have hkspec := findClauseIdxAux_some c cfg 0 k hfind
            have hklt : k < cfg.length := by simpa using hkspec.2.1
            have hk_eq : clauseSet (cfg.getD k []) = clauseSet c := by simpa using hkspec.2.2
            have hinv' := resSimInv_snoc_eq hinv hklt hk_eq
            refine ⟨by simp, rfl, hinv', ?_, ?_⟩
            · apply resConfigTraceClauseSpace_le
              intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
              exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
            · apply resConfigTraceTotalSpace_le
              intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
              exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
        | none =>
            have hfresh := findClauseIdxAux_none c cfg 0 hfind
            have hcnot : clauseSet c ∉ (cfg.map clauseSet).toFinset := by
              intro hmem; rw [List.mem_toFinset, List.mem_map] at hmem
              obtain ⟨d, hd, hdeq⟩ := hmem; exact hfresh d hd hdeq
            have hj := hinv.map_spec idx hidxLt
            have hinv' := resSimInv_snoc_sub hinv hcnot hidxLt
              (Finset.Subset.trans hj.2 (hc₀Eq ▸ hcsub))
            refine ⟨by simp, rfl, hinv', ?_, ?_⟩
            · apply resConfigTraceClauseSpace_le
              intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
              exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
            · apply resConfigTraceTotalSpace_le
              intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
              exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
  | resolve v iL iR c =>
      dsimp only [ResSpaceStep.isValid] at hs
      dsimp only [resSimStepData]
      rcases hL : cfg[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : cfg[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          have hiL : iL < cfg.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
          have hiR : iR < cfg.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
          have hcL : cfg.getD iL [] = cL := by
            rw [bbGetD_eq_getElem cfg hiL []]
            exact Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
          have hcR : cfg.getD iR [] = cR := by
            rw [bbGetD_eq_getElem cfg hiR []]
            exact Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
          have hsubL : clauseSet cL \ {⟨v, true⟩} ⊆ clauseSet c := by
            intro l hl
            rw [Finset.mem_sdiff, Finset.mem_singleton, clauseSet, List.mem_toFinset] at hl
            rw [clauseSet, List.mem_toFinset]
            exact (hs.1.2 l hl.1).resolve_left hl.2
          have hsubR : clauseSet cR \ {⟨v, false⟩} ⊆ clauseSet c := by
            intro l hl
            rw [Finset.mem_sdiff, Finset.mem_singleton, clauseSet, List.mem_toFinset] at hl
            rw [clauseSet, List.mem_toFinset]
            exact (hs.2 l hl.1).resolve_left hl.2
          cases hfind : findClauseIdxAux c cfg 0 with
          | some k =>
              have hkspec := findClauseIdxAux_some c cfg 0 k hfind
              have hklt : k < cfg.length := by simpa using hkspec.2.1
              have hk_eq : clauseSet (cfg.getD k []) = clauseSet c := by simpa using hkspec.2.2
              have hinv' := resSimInv_snoc_eq hinv hklt hk_eq
              refine ⟨by simp, rfl, hinv', ?_, ?_⟩
              · apply resConfigTraceClauseSpace_le
                intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
                exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
              · apply resConfigTraceTotalSpace_le
                intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
                exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
          | none =>
              have hfresh := findClauseIdxAux_none c cfg 0 hfind
              have hcnot : clauseSet c ∉ (cfg.map clauseSet).toFinset := by
                intro hmem; rw [List.mem_toFinset, List.mem_map] at hmem
                obtain ⟨d, hd, hdeq⟩ := hmem; exact hfresh d hd hdeq
              let jL := idxMap.getD iL 0
              let jR := idxMap.getD iR 0
              let dL := cfg'.getD jL []
              let dR := cfg'.getD jR []
              have hjL := hinv.map_spec iL hiL
              have hjR := hinv.map_spec iR hiR
              by_cases hpos : memBoolLit ⟨v, true⟩ dL = false
              · dsimp only [dL, jL] at hpos
                simp only [hpos, ↓reduceIte]
                have hnotPos : ⟨v, true⟩ ∉ dL := fun hm => by
                  have := memBoolLit_eq_true.mpr hm
                  dsimp only [dL, jL] at this
                  rw [this] at hpos; cases hpos
                have hdL_sub : clauseSet dL ⊆ clauseSet c := by
                  intro l hl
                  apply hsubL
                  rw [Finset.mem_sdiff, Finset.mem_singleton]
                  refine ⟨hcL ▸ hjL.2 hl, fun heq => hnotPos ?_⟩
                  rw [clauseSet, List.mem_toFinset] at hl
                  exact heq ▸ hl
                have hinv' := resSimInv_snoc_sub hinv hcnot hiL hdL_sub
                refine ⟨by simp, rfl, hinv', ?_, ?_⟩
                · apply resConfigTraceClauseSpace_le
                  intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
                  exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
                · apply resConfigTraceTotalSpace_le
                  intro m hm; simp only [resConfigTrace, List.mem_singleton] at hm; subst hm
                  exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
              · dsimp only [dL, jL] at hpos
                simp only [hpos, ↓reduceIte]
                by_cases hneg : memBoolLit ⟨v, false⟩ dR = false
                · dsimp only [dR, jR] at hneg
                  simp only [hneg, ↓reduceIte]
                  have hnotNeg : ⟨v, false⟩ ∉ dR := fun hm => by
                    have := memBoolLit_eq_true.mpr hm
                    dsimp only [dR, jR] at this
                    rw [this] at hneg; cases hneg
                  have hdR_sub : clauseSet dR ⊆ clauseSet c := by
                    intro l hl
                    apply hsubR
                    rw [Finset.mem_sdiff, Finset.mem_singleton]
                    refine ⟨hcR ▸ hjR.2 hl, fun heq => hnotNeg ?_⟩
                    rw [clauseSet, List.mem_toFinset] at hl
                    exact heq ▸ hl
                  have hinv' := resSimInv_snoc_sub hinv hcnot hiR hdR_sub
                  refine ⟨by simp, rfl, hinv', ?_, ?_⟩
                  · apply resConfigTraceClauseSpace_le
                    intro m hm
                    change m ∈ [cfg'] at hm
                    rw [List.mem_singleton] at hm; subst hm
                    exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
                  · apply resConfigTraceTotalSpace_le
                    intro m hm
                    change m ∈ [cfg'] at hm
                    rw [List.mem_singleton] at hm; subst hm
                    exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
                · dsimp only [dR, jR] at hneg
                  simp only [hneg, ↓reduceIte]
                  have hposT : ⟨v, true⟩ ∈ dL := by
                    cases hb : memBoolLit ⟨v, true⟩ dL
                    · dsimp only [dL, jL] at hb; exact False.elim (hpos hb)
                    · exact memBoolLit_eq_true.mp hb
                  have hnegT : ⟨v, false⟩ ∈ dR := by
                    cases hb : memBoolLit ⟨v, false⟩ dR
                    · dsimp only [dR, jR] at hb; exact False.elim (hneg hb)
                    · exact memBoolLit_eq_true.mp hb
                  let st : ResConfigStep n := .resolve v jL jR
                  have hst : st.isValid cnf cfg' = true := by
                    dsimp only [st, ResConfigStep.isValid]
                    rw [List.getElem?_eq_getElem hjL.1, List.getElem?_eq_getElem hjR.1]
                    have hdL' : cfg'[jL]'hjL.1 = dL := (bbGetD_eq_getElem cfg' hjL.1 []).symm
                    have hdR' : cfg'[jR]'hjR.1 = dR := (bbGetD_eq_getElem cfg' hjR.1 []).symm
                    dsimp only [jL, jR] at hdL' hdR' ⊢
                    simp only [hdL', hdR', hposT, hnegT, decide_true, Bool.and_self]
                  let cOut := exactResolvent dL dR v
                  have hcOut_sub : clauseSet cOut ⊆ clauseSet c := by
                    rw [clauseSet_exactResolvent]
                    refine Finset.union_subset ?_ ?_
                    · exact Finset.Subset.trans (Finset.sdiff_subset_sdiff (hcL ▸ hjL.2)
                        (Finset.Subset.refl _)) hsubL
                    · exact Finset.Subset.trans (Finset.sdiff_subset_sdiff (hcR ▸ hjR.2)
                        (Finset.Subset.refl _)) hsubR
                  have hinv' := resSimInv_snoc_fresh hinv hcnot hcOut_sub
                  refine ⟨by simp, ?_, hinv', ?_, ?_⟩
                  · change resConfigValid cnf cfg' [st] = true
                    simp only [resConfigValid, hst, Bool.and_true]
                  · apply resConfigTraceClauseSpace_le
                    intro m hm
                    change m ∈ [cfg', resConfigRun cfg' [st]] at hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl
                    · exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
                    · exact le_trans (resSimInv_clauseSpace_le hinv') (le_max_right _ _)
                  · apply resConfigTraceTotalSpace_le
                    intro m hm
                    change m ∈ [cfg', resConfigRun cfg' [st]] at hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl
                    · exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
                    · exact le_trans (resSimInv_totalSpace_le hinv') (le_max_right _ _)
  | erase keep =>
      simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      dsimp only [resSimStepData]
      let mapped := keep.map fun i => idxMap.getD i 0
      let keep' := dedupNats mapped
      let idxMap' := mapped.map fun j => findNatIdxAux j keep' 0
      let st : ResConfigStep n := .erase keep'
      have hkeep'Lt : ∀ j ∈ keep', j < cfg'.length := by
        intro j hj
        have hjm : j ∈ mapped := (mem_dedupNats_iff mapped j).mp hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hjm
        exact (hinv.map_spec i (hs.2 i hi)).1
      have hst : st.isValid cnf cfg' = true := by
        simp only [st, ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true]
        exact ⟨dedupNats_nodup mapped, hkeep'Lt⟩
      let nextCfg := keep.map fun i => cfg.getD i []
      let nextCfg' := keep'.map fun j => cfg'.getD j []
      have hinv' : ResSimInv nextCfg nextCfg' idxMap' := by
        refine ⟨by simp [idxMap', mapped, nextCfg], ?_, ?_⟩
        · intro m hm
          have hmKeep : m < keep.length := by simpa [nextCfg] using hm
          let i := keep[m]'hmKeep
          let j := idxMap.getD i 0
          have hjmem : j ∈ keep' := (mem_dedupNats_iff mapped j).mpr
            (List.mem_map.mpr ⟨i, List.getElem_mem hmKeep, rfl⟩)
          have hf := findNatIdxAux_spec j keep' 0 hjmem
          have hmMap : m < mapped.length := by simp [mapped]; exact hmKeep
          have hidx_eq : idxMap'.getD m 0 = findNatIdxAux j keep' 0 := by
            rw [bbGetD_eq_getElem idxMap' (by simp [idxMap']; exact hmMap) 0]
            simp only [idxMap', mapped, i, j, List.getElem_map, bbGetD_eq_getElem]
          have hget_cfg' : nextCfg'.getD (findNatIdxAux j keep' 0) [] = cfg'.getD j [] := by
            have hlt' : findNatIdxAux j keep' 0 < keep'.length := by simpa using hf.2.1
            have hlt : findNatIdxAux j keep' 0 < nextCfg'.length := by simpa [nextCfg'] using hlt'
            rw [bbGetD_eq_getElem nextCfg' hlt []]
            simp only [nextCfg', List.getElem_map]
            have hkeq : keep'[findNatIdxAux j keep' 0]'hlt' = j := by
              rw [← bbGetD_eq_getElem keep' hlt' 0]
              simpa using hf.2.2
            rw [hkeq]
          have hget_cfg : nextCfg.getD m [] = cfg.getD i [] := by
            rw [bbGetD_eq_getElem nextCfg hm []]
            simp only [nextCfg, List.getElem_map]
            rfl
          rw [hidx_eq, hget_cfg', hget_cfg]
          exact ⟨by simpa [nextCfg'] using hf.2.1, (hinv.map_spec i (hs.2 i (List.getElem_mem hmKeep))).2⟩
        · obtain ⟨rep, hsub, hmap, _⟩ := hinv.rep_exists
          refine ⟨rep, ?_, ?_, ?_⟩
          · intro x hx
            apply hsub
            rw [List.mem_toFinset, List.mem_map] at hx ⊢
            obtain ⟨c, hc, rfl⟩ := hx
            exact ⟨c, mem_map_getD_of_lt hs.2 hc, rfl⟩
          · intro m hm
            have hmKeep : m < keep.length := by simpa [nextCfg] using hm
            let i := keep[m]'hmKeep
            let j := idxMap.getD i 0
            have hjmem : j ∈ keep' := (mem_dedupNats_iff mapped j).mpr
              (List.mem_map.mpr ⟨i, List.getElem_mem hmKeep, rfl⟩)
            have hf := findNatIdxAux_spec j keep' 0 hjmem
            have hmMap : m < mapped.length := by simp [mapped]; exact hmKeep
            have hidx_eq : idxMap'.getD m 0 = findNatIdxAux j keep' 0 := by
              rw [bbGetD_eq_getElem idxMap' (by simp [idxMap']; exact hmMap) 0]
              simp only [idxMap', mapped, i, j, List.getElem_map, bbGetD_eq_getElem]
            have hget_cfg' : nextCfg'.getD (findNatIdxAux j keep' 0) [] = cfg'.getD j [] := by
              have hlt' : findNatIdxAux j keep' 0 < keep'.length := by simpa using hf.2.1
              have hlt : findNatIdxAux j keep' 0 < nextCfg'.length := by simpa [nextCfg'] using hlt'
              rw [bbGetD_eq_getElem nextCfg' hlt []]
              simp only [nextCfg', List.getElem_map]
              have hkeq : keep'[findNatIdxAux j keep' 0]'hlt' = j := by
                rw [← bbGetD_eq_getElem keep' hlt' 0]
                simpa using hf.2.2
              rw [hkeq]
            have hget_cfg : nextCfg.getD m [] = cfg.getD i [] := by
              rw [bbGetD_eq_getElem nextCfg hm []]
              simp only [nextCfg, List.getElem_map]
              rfl
            rw [hidx_eq, hget_cfg', hget_cfg]
            exact hmap i (hs.2 i (List.getElem_mem hmKeep))
          · intro u hu
            rw [List.mem_toFinset, List.mem_map] at hu
            obtain ⟨d, hd, rfl⟩ := hu
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
            have hjm : j ∈ mapped := (mem_dedupNats_iff mapped j).mp hj
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hjm
            have hilt := hs.2 i hi
            refine Finset.mem_image.mpr ⟨clauseSet (cfg.getD i []), ?_, ?_⟩
            · rw [List.mem_toFinset, List.mem_map]
              exact ⟨cfg.getD i [], List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
            · exact (hmap i hilt).symm
      have hinv'_step : ResSimInv (ResSpaceStep.next cfg (.erase keep)) (resConfigRun cfg' [st]) idxMap' :=
        hinv'
      refine ⟨by simp, ?_, hinv'_step, ?_, ?_⟩
      · change resConfigValid cnf cfg' [st] = true
        simp only [resConfigValid, hst, Bool.and_true]
      · apply resConfigTraceClauseSpace_le
        intro m hm
        simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact le_trans (resSimInv_clauseSpace_le hinv) (le_max_left _ _)
        · exact le_trans (resSimInv_clauseSpace_le hinv') (le_max_right _ _)
      · apply resConfigTraceTotalSpace_le
        intro m hm
        simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact le_trans (resSimInv_totalSpace_le hinv) (le_max_left _ _)
        · exact le_trans (resSimInv_totalSpace_le hinv') (le_max_right _ _)

private theorem mem_next_resTrace {n : Nat} (cfg : List (Clause n)) (s : ResSpaceStep n)
    (ss : List (ResSpaceStep n)) :
    s.next cfg ∈ resSpaceTrace cfg (s :: ss) := by
  dsimp only [resSpaceTrace]
  apply List.mem_cons_of_mem
  cases ss <;> exact List.mem_cons_self

private theorem mem_next_resConfigTrace {n : Nat} (cfg : List (Clause n)) (s : ResConfigStep n)
    (ss : List (ResConfigStep n)) :
    s.next cfg ∈ resConfigTrace cfg (s :: ss) := by
  dsimp only [resConfigTrace]
  apply List.mem_cons_of_mem
  cases ss <;> exact List.mem_cons_self

private def resSimRunSteps {n : Nat} :
    List (ResSpaceStep n) → List (Clause n) → List (Clause n) → List Nat → List (ResConfigStep n)
  | [], _, _, _ => []
  | s :: ss, cfg, cfg', idxMap =>
      let stepOut := resSimStepData cfg cfg' idxMap s
      stepOut.1 ++ resSimRunSteps ss (s.next cfg) (resConfigRun cfg' stepOut.1) stepOut.2

private theorem resSimRunSteps_spec {n : Nat} (cnf : CNF n) (ss : List (ResSpaceStep n)) :
    ∀ (cfg cfg' : List (Clause n)) (idxMap : List Nat),
      ResSimInv cfg cfg' idxMap →
      resSpaceValid cnf cfg ss = true →
      resConfigValid cnf cfg' (resSimRunSteps ss cfg cfg' idxMap) = true ∧
      (resSimRunSteps ss cfg cfg' idxMap).length ≤ ss.length ∧
      resConfigTraceClauseSpace cfg' (resSimRunSteps ss cfg cfg' idxMap) ≤
        resTraceClauseSpace cfg ss ∧
      resConfigTraceTotalSpace cfg' (resSimRunSteps ss cfg cfg' idxMap) ≤
        resTraceTotalSpace cfg ss ∧
      ([] ∈ resSpaceRun cfg ss → [] ∈ resConfigRun cfg' (resSimRunSteps ss cfg cfg' idxMap)) := by
  induction ss with
  | nil =>
      intro cfg cfg' idxMap hinv _
      refine ⟨rfl, Nat.le_refl 0, ?_, ?_, ?_⟩
      · apply resConfigTraceClauseSpace_le
        intro m hm
        simp only [resSimRunSteps, resConfigTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (resSimInv_clauseSpace_le hinv) (mem_le_foldl_max_helper cfgResClauseSpace
          List.mem_cons_self 0)
      · apply resConfigTraceTotalSpace_le
        intro m hm
        simp only [resSimRunSteps, resConfigTrace, List.mem_singleton] at hm
        subst hm
        exact le_trans (resSimInv_totalSpace_le hinv) (mem_le_foldl_max_helper cfgResTotalSpace
          List.mem_cons_self 0)
      · intro hnil
        obtain ⟨k, hklt, hkeq⟩ := List.getElem_of_mem hnil
        have hget : cfg.getD k [] = [] := by
          rw [bbGetD_eq_getElem cfg hklt []]; exact hkeq
        have hj := hinv.map_spec k hklt
        have hsub0 : clauseSet (cfg'.getD (idxMap.getD k 0) []) ⊆ ∅ := by
          have := hj.2; rw [hget] at this; exact this
        have hempty : cfg'.getD (idxMap.getD k 0) [] = [] := by
          by_contra hne
          rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
          exact absurd (hsub0 (List.mem_toFinset.mpr hl)) (by simp)
        change [] ∈ cfg'
        rw [← hempty, bbGetD_eq_getElem cfg' hj.1 []]
        exact List.getElem_mem hj.1
  | cons s ss ih =>
      intro cfg cfg' idxMap hinv hv
      simp only [resSpaceValid, Bool.and_eq_true] at hv
      obtain ⟨hsLen, hsVal, hinv', hsClSp, hsTotSp⟩ :=
        resSimStep_spec cnf cfg cfg' idxMap hinv s hv.1
      obtain ⟨htVal, htLen, htClSp, htTotSp, htNil⟩ :=
        ih (s.next cfg) (resConfigRun cfg' (resSimStepData cfg cfg' idxMap s).1)
          (resSimStepData cfg cfg' idxMap s).2 hinv' hv.2
      dsimp only [resSimRunSteps]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [resConfigValid_append, Bool.and_eq_true]; exact ⟨hsVal, htVal⟩
      · rw [List.length_append, List.length_cons]; omega
      · apply resConfigTraceClauseSpace_append_le
        · exact le_trans hsClSp (Nat.max_le.mpr
            ⟨mem_le_foldl_max_helper cfgResClauseSpace List.mem_cons_self 0,
             mem_le_foldl_max_helper cfgResClauseSpace (mem_next_resTrace cfg s ss) 0⟩)
        · apply le_trans htClSp
          apply resTraceClauseSpace_le
          intro m hm
          exact mem_le_foldl_max_helper cfgResClauseSpace (List.mem_cons_of_mem _ hm) 0
      · apply resConfigTraceTotalSpace_append_le
        · exact le_trans hsTotSp (Nat.max_le.mpr
            ⟨mem_le_foldl_max_helper cfgResTotalSpace List.mem_cons_self 0,
             mem_le_foldl_max_helper cfgResTotalSpace (mem_next_resTrace cfg s ss) 0⟩)
        · apply le_trans htTotSp
          apply resTraceTotalSpace_le
          intro m hm
          exact mem_le_foldl_max_helper cfgResTotalSpace (List.mem_cons_of_mem _ hm) 0
      · intro hnil
        rw [resConfigRun_append]
        exact htNil hnil

/-- Eliminate weakenings from any `ResSpaceProof` to produce a weakening-free `ResConfigProof`
without increasing step count, `clauseSpace`, or `totalSpace`. -/
def resSpace_to_resConfig_bundle {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    { π' : ResConfigProof cnf //
      π'.length ≤ π.steps.length ∧
      π'.clauseSpace ≤ resClauseSpace π ∧
      π'.totalSpace ≤ resTotalSpace π } :=
  let hinit : ResSimInv ([] : List (Clause n)) [] [] :=
    ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h),
      ⟨id, fun _ h => by simp at h, fun _ h => False.elim (Nat.not_lt_zero _ h), by simp⟩⟩
  have hspec := resSimRunSteps_spec cnf π.steps [] [] [] hinit π.valid
  ⟨{ steps := resSimRunSteps π.steps [] [] []
     valid := hspec.1
     derives_nil := hspec.2.2.2.2 π.derives_nil },
    hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩

/-- Compile any `ResSpaceProof cnf` into a weakening-free `ResConfigProof cnf`. -/
def resSpace_to_resConfig {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    ResConfigProof cnf :=
  (resSpace_to_resConfig_bundle π).1

/-- Step-count and space preservation bounds for `resSpace_to_resConfig`. -/
theorem resSpace_to_resConfig_preserves {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    (resSpace_to_resConfig π).length ≤ π.steps.length ∧
    (resSpace_to_resConfig π).clauseSpace ≤ resClauseSpace π ∧
    (resSpace_to_resConfig π).totalSpace ≤ resTotalSpace π :=
  (resSpace_to_resConfig_bundle π).2

/-! ### Equivalence with `DAGResProof` -/

private def dagStepOfResConfigStep {n : Nat} (cfg : List (Clause n)) (idxMap : List Nat) :
    ResConfigStep n → Option (DAGResStep n)
  | .download c => some (.axiomClause c)
  | .resolve v iL iR =>
      some (.resolve v (idxMap.getD iL 0) (idxMap.getD iR 0)
        (exactResolvent (cfg.getD iL []) (cfg.getD iR []) v))
  | .erase _ => none

private structure ResCfgToDAGOut {n : Nat} (cnf : CNF n) (dagPrev : List (Clause n))
    (cfg : List (Clause n)) (ss : List (ResConfigStep n)) where
  extra : List (DAGResStep n)
  valid : dagStepsValid cnf dagPrev extra = true
  sizeLe : extra.length ≤ ss.length
  outMap : List Nat
  finalInv : outMap.length = (resConfigRun cfg ss).length ∧
    ∀ k (_ : k < (resConfigRun cfg ss).length),
      outMap.getD k 0 < (dagPrev ++ extra.map DAGResStep.clause).length ∧
      (dagPrev ++ extra.map DAGResStep.clause).getD (outMap.getD k 0) [] =
        (resConfigRun cfg ss).getD k []
  widthLe : ∀ s ∈ extra, clauseWidth s.clause ≤ resConfigTraceMaxWidth cfg ss

private def resConfigToDAGAux {n : Nat} (cnf : CNF n) :
    (ss : List (ResConfigStep n)) →
    (cfg : List (Clause n)) → (dagPrev : List (Clause n)) → (idxMap : List Nat) →
    (hinv : idxMap.length = cfg.length ∧
      ∀ i (_ : i < cfg.length),
        idxMap.getD i 0 < dagPrev.length ∧ dagPrev.getD (idxMap.getD i 0) [] = cfg.getD i []) →
    resConfigValid cnf cfg ss = true →
    ResCfgToDAGOut cnf dagPrev cfg ss
  | [], cfg, dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := rfl
        sizeLe := Nat.le_refl 0
        outMap := idxMap
        finalInv := by simpa [resConfigRun] using hinv
        widthLe := fun _ hs => nomatch hs }
  | s :: ss, cfg, dagPrev, idxMap, hinv, hv =>
      have hv' : s.isValid cnf cfg = true ∧ resConfigValid cnf (s.next cfg) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      match s with
      | .download c =>
          let sDAG : DAGResStep n := .axiomClause c
          have hsDAG : sDAG.isValid cnf dagPrev = true := hv'.1
          let nextCfg := cfg ++ [c]
          let nextDag := dagPrev ++ [c]
          let nextMap := idxMap ++ [dagPrev.length]
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ i (_ : i < nextCfg.length),
                nextMap.getD i 0 < nextDag.length ∧ nextDag.getD (nextMap.getD i 0) [] = nextCfg.getD i [] := by
            refine ⟨by simp [nextMap, nextCfg, hinv.1], fun i hi => ?_⟩
            simp only [nextCfg, List.length_append, List.length_singleton] at hi
            by_cases hilt : i < cfg.length
            · rw [bbGetD_append_left idxMap [dagPrev.length] (by rw [hinv.1]; exact hilt)]
              rw [bbGetD_append_left cfg [c] hilt]
              have h0 := hinv.2 i hilt
              rw [bbGetD_append_left dagPrev [c] h0.1]
              exact ⟨Nat.lt_trans h0.1 (by simp [nextDag]), h0.2⟩
            · have hieq : i = cfg.length := by omega
              subst hieq
              have h1 : nextMap.getD cfg.length 0 = dagPrev.length := by
                dsimp only [nextMap]
                conv_lhs => arg 2; rw [← hinv.1]
                exact bbGetD_append_self _ _ _ _
              have h2 : nextCfg.getD cfg.length [] = c := bbGetD_append_self cfg c [] []
              have h3 : nextDag.getD dagPrev.length [] = c := bbGetD_append_self dagPrev c [] []
              rw [h1, h2, h3]
              exact ⟨by simp [nextDag], rfl⟩
          let tail := resConfigToDAGAux cnf ss nextCfg nextDag nextMap hinv' hv'.2
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            finalInv := by
              have hrun : resConfigRun cfg (ResConfigStep.download c :: ss) = resConfigRun nextCfg ss := rfl
              rw [hrun]
              simpa [nextDag, List.append_assoc, DAGResStep.clause, sDAG] using tail.finalInv
            widthLe := fun st hst => by
              rcases List.mem_cons.mp hst with rfl | htail
              · have hcMem : c ∈ nextCfg := by simp [nextCfg]
                have htrMem : nextCfg ∈ resConfigTrace cfg (ResConfigStep.download c :: ss) :=
                  mem_next_resConfigTrace cfg (.download c) ss
                exact le_trans (clauseWidth_le_cfgMaxWidth hcMem)
                  (mem_le_foldl_max_helper cfgMaxWidth htrMem 0)
              · apply le_trans (tail.widthLe st htail)
                apply resConfigTraceMaxWidth_le
                intro m hm
                exact mem_le_foldl_max_helper cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
      | .resolve v iL iR =>
          let cL := cfg.getD iL []
          let cR := cfg.getD iR []
          let cOut := exactResolvent cL cR v
          have hkOpt : ∃ (hiL : iL < cfg.length) (hiR : iR < cfg.length),
              ⟨v, true⟩ ∈ cfg[iL]'hiL ∧ ⟨v, false⟩ ∈ cfg[iR]'hiR := by
            have hs0 := hv'.1
            dsimp only [ResConfigStep.isValid] at hs0
            cases hL : cfg[iL]? with
            | none => rw [hL] at hs0; cases hs0
            | some aL =>
                cases hR : cfg[iR]? with
                | none => rw [hL, hR] at hs0; cases hs0
                | some aR =>
                    rw [hL, hR] at hs0
                    have hiL : iL < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL' : cfg[iL]'hiL = aL :=
                      Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
                    have hcR' : cfg[iR]'hiR = aR :=
                      Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs0
                    exact ⟨hiL, hiR, hcL'.symm ▸ hs0.1, hcR'.symm ▸ hs0.2⟩
          let pL := hinv.2 iL hkOpt.1
          let pR := hinv.2 iR hkOpt.2.1
          let sDAG : DAGResStep n := .resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) cOut
          have hsDAG : sDAG.isValid cnf dagPrev = true := by
            dsimp only [sDAG, DAGResStep.isValid]
            rw [List.getElem?_eq_getElem pL.1, List.getElem?_eq_getElem pR.1]
            have h1 : dagPrev[idxMap.getD iL 0]'pL.1 = cL := by
              rw [← bbGetD_eq_getElem dagPrev pL.1 []]; exact pL.2
            have h2 : dagPrev[idxMap.getD iR 0]'pR.1 = cR := by
              rw [← bbGetD_eq_getElem dagPrev pR.1 []]; exact pR.2
            have hLpos : ⟨v, true⟩ ∈ cL := by
              dsimp only [cL]
              rw [bbGetD_eq_getElem cfg hkOpt.1 []]
              exact hkOpt.2.2.1
            have hRneg : ⟨v, false⟩ ∈ cR := by
              dsimp only [cR]
              rw [bbGetD_eq_getElem cfg hkOpt.2.1 []]
              exact hkOpt.2.2.2
            rw [h1, h2]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨hLpos, hRneg⟩, ?_⟩, ?_⟩
            · intro lt hlt
              by_cases heq : lt = ⟨v, true⟩
              · exact Or.inl heq
              · exact Or.inr ((mem_exactResolvent cL cR v lt).mpr (Or.inl ⟨hlt, heq⟩))
            · intro lt hlt
              by_cases heq : lt = ⟨v, false⟩
              · exact Or.inl heq
              · exact Or.inr ((mem_exactResolvent cL cR v lt).mpr (Or.inr ⟨hlt, heq⟩))
          let nextCfg := cfg ++ [cOut]
          let nextDag := dagPrev ++ [cOut]
          let nextMap := idxMap ++ [dagPrev.length]
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ i (_ : i < nextCfg.length),
                nextMap.getD i 0 < nextDag.length ∧ nextDag.getD (nextMap.getD i 0) [] = nextCfg.getD i [] := by
            refine ⟨by simp [nextMap, nextCfg, hinv.1], fun i hi => ?_⟩
            simp only [nextCfg, List.length_append, List.length_singleton] at hi
            by_cases hilt : i < cfg.length
            · rw [bbGetD_append_left idxMap [dagPrev.length] (by rw [hinv.1]; exact hilt)]
              rw [bbGetD_append_left cfg [cOut] hilt]
              have h0 := hinv.2 i hilt
              rw [bbGetD_append_left dagPrev [cOut] h0.1]
              exact ⟨Nat.lt_trans h0.1 (by simp [nextDag]), h0.2⟩
            · have hieq : i = cfg.length := by omega
              subst hieq
              have h1 : nextMap.getD cfg.length 0 = dagPrev.length := by
                dsimp only [nextMap]
                conv_lhs => arg 2; rw [← hinv.1]
                exact bbGetD_append_self _ _ _ _
              have h2 : nextCfg.getD cfg.length [] = cOut := bbGetD_append_self cfg cOut [] []
              have h3 : nextDag.getD dagPrev.length [] = cOut := bbGetD_append_self dagPrev cOut [] []
              rw [h1, h2, h3]
              exact ⟨by simp [nextDag], rfl⟩
          let tail := resConfigToDAGAux cnf ss nextCfg nextDag nextMap hinv' hv'.2
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hsDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            finalInv := by
              have hrun : resConfigRun cfg (ResConfigStep.resolve v iL iR :: ss) =
                  resConfigRun nextCfg ss := rfl
              rw [hrun]
              simpa [nextDag, List.append_assoc, DAGResStep.clause, sDAG] using tail.finalInv
            widthLe := fun st hst => by
              rcases List.mem_cons.mp hst with rfl | htail
              · have hcMem : cOut ∈ nextCfg := by simp [nextCfg]
                have htrMem : nextCfg ∈ resConfigTrace cfg (ResConfigStep.resolve v iL iR :: ss) :=
                  mem_next_resConfigTrace cfg (.resolve v iL iR) ss
                exact le_trans (clauseWidth_le_cfgMaxWidth hcMem)
                  (mem_le_foldl_max_helper cfgMaxWidth htrMem 0)
              · apply le_trans (tail.widthLe st htail)
                apply resConfigTraceMaxWidth_le
                intro m hm
                exact mem_le_foldl_max_helper cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
      | .erase keep =>
          have hkeep : ∀ i ∈ keep, i < cfg.length := by
            have hs0 := hv'.1
            simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs0
            exact hs0.2
          let nextCfg := keep.map fun i => cfg.getD i []
          let nextMap := keep.map fun i => idxMap.getD i 0
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ k (_ : k < nextCfg.length),
                nextMap.getD k 0 < dagPrev.length ∧ dagPrev.getD (nextMap.getD k 0) [] = nextCfg.getD k [] := by
            refine ⟨by simp [nextMap, nextCfg], fun k hk => ?_⟩
            have hkKeep : k < keep.length := by simpa [nextCfg] using hk
            have hiLt : keep[k]'hkKeep < cfg.length := hkeep _ (List.getElem_mem hkKeep)
            have h0 := hinv.2 (keep[k]'hkKeep) hiLt
            have hm1 : nextMap.getD k 0 = idxMap.getD (keep[k]'hkKeep) 0 := by
              rw [bbGetD_eq_getElem nextMap (by simp [nextMap]; exact hkKeep) 0]
              simp [nextMap]
            have hm2 : nextCfg.getD k [] = cfg.getD (keep[k]'hkKeep) [] := by
              rw [bbGetD_eq_getElem nextCfg hk []]
              simp [nextCfg]
            rw [hm1, hm2]
            exact h0
          let tail := resConfigToDAGAux cnf ss nextCfg dagPrev nextMap hinv' hv'.2
          { extra := tail.extra
            valid := tail.valid
            sizeLe := Nat.le_trans tail.sizeLe (Nat.le_succ _)
            outMap := tail.outMap
            finalInv := tail.finalInv
            widthLe := fun st hst => by
              apply le_trans (tail.widthLe st hst)
              apply resConfigTraceMaxWidth_le
              intro m hm
              exact mem_le_foldl_max_helper cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
termination_by ss _ _ _ _ _ => ss.length

private def findNilIndexCfg {n : Nat} : List (Clause n) → Nat → Option Nat
  | [], _ => none
  | c :: cs, k => if c.isEmpty then some k else findNilIndexCfg cs (k + 1)

private theorem findNilIndexCfg_some {n : Nat} (xs : List (Clause n)) (k : Nat) :
    ([] ∈ xs) →
    ∃ j : Nat, findNilIndexCfg xs k = some j ∧ k ≤ j ∧ j - k < xs.length ∧ xs.getD (j - k) [] = [] := by
  intro hnil
  induction xs generalizing k with
  | nil => cases hnil
  | cons c cs ih =>
      by_cases hc : c = []
      · subst hc
        exact ⟨k, by simp [findNilIndexCfg], le_refl _, by simp, by simp⟩
      · have hnil' : [] ∈ cs := (List.mem_cons.mp hnil).resolve_left (fun h => hc h.symm)
        obtain ⟨j, hjEq, hkj, hjLen, hjNil⟩ := ih (k + 1) hnil'
        have hne : c.isEmpty = false := by cases c with | nil => exact False.elim (hc rfl) | cons _ _ => rfl
        refine ⟨j, ?_, by omega, by simp; omega, ?_⟩
        · simp [findNilIndexCfg, hne, hjEq]
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          rw [hsub]; simpa using hjNil

private def resConfigToDAGResPair {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    { p : DAGResProof cnf // p.size ≤ π.length + 1 ∧ p.width ≤ π.maxWidth } :=
  let res := resConfigToDAGAux cnf π.steps [] [] [] ⟨rfl, fun _ hk => by simp at hk⟩ π.valid
  let finCfg := resConfigRun [] π.steps
  match hfn : findNilIndexCfg finCfg 0 with
  | none =>
      False.elim (by
        obtain ⟨j, hj, _⟩ := findNilIndexCfg_some finCfg 0 π.derives_nil
        rw [hfn] at hj
        cases hj)
  | some k =>
      let hkSpec : k < finCfg.length ∧ finCfg.getD k [] = [] := by
        obtain ⟨j, hjEq, _, hjLen, hjNil⟩ := findNilIndexCfg_some finCfg 0 π.derives_nil
        rw [hfn] at hjEq
        injection hjEq with hkj
        subst hkj
        exact ⟨hjLen, by simpa using hjNil⟩
      let pk := res.finalInv.2 k hkSpec.1
      let finalIdx := res.outMap.getD k 0
      let finalStep : DAGResStep n := .weaken finalIdx []
      let steps := res.extra ++ [finalStep]
      let extraClauses := res.extra.map DAGResStep.clause
      have hfinLt : finalIdx < extraClauses.length := by
        simpa [extraClauses, finalIdx] using pk.1
      have hvalFinal : finalStep.isValid cnf extraClauses = true := by
        dsimp only [finalStep, DAGResStep.isValid]
        rw [List.getElem?_eq_getElem hfinLt]
        have heq : extraClauses[finalIdx]'hfinLt = [] := by
          rw [← bbGetD_eq_getElem extraClauses hfinLt []]
          have hpk2 : (res.extra.map DAGResStep.clause).getD finalIdx [] =
              (resConfigRun [] π.steps).getD k [] := by
            simpa [finalIdx] using pk.2
          exact hpk2.trans hkSpec.2
        rw [heq]
        rfl
      have hdagAppend : ∀ (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)),
          dagStepsValid cnf prev (s₁ ++ s₂) =
            (dagStepsValid cnf prev s₁ &&
              dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
        intro prev s₁ s₂
        induction s₁ generalizing prev with
        | nil => simp [dagStepsValid]
        | cons s ss ih =>
            simp only [List.cons_append, dagStepsValid, List.map_cons]
            rw [ih (prev ++ [s.clause]), List.append_assoc, List.singleton_append, Bool.and_assoc]
      have hvalid : dagStepsValid cnf [] steps = true := by
        rw [hdagAppend, Bool.and_eq_true]
        refine ⟨res.valid, Bool.and_eq_true _ _ |>.mpr ⟨hvalFinal, rfl⟩⟩
      ⟨{ steps := steps
         valid := hvalid
         nonempty := by simp [steps]
         last_nil := by simp [steps, finalStep, DAGResStep.clause] },
        by
          dsimp only [DAGResProof.size, ResConfigProof.length, steps]
          rw [List.length_append, List.length_singleton]
          exact Nat.add_le_add_right res.sizeLe 1,
        by
          dsimp only [DAGResProof.width, ResConfigProof.maxWidth]
          apply foldl_max_le_helper (fun s : DAGResStep n => clauseWidth s.clause) steps 0
            (resConfigTraceMaxWidth [] π.steps) (Nat.zero_le _)
          intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · exact res.widthLe st h1
          · simp only [List.mem_singleton] at h2
            subst h2
            simp [finalStep, DAGResStep.clause]⟩

/-- Compile any `ResConfigProof cnf` into a `DAGResProof cnf`. -/
def resConfig_to_dagRes {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) : DAGResProof cnf :=
  (resConfigToDAGResPair π).1

/-- Size and width preservation bounds for `resConfig_to_dagRes`. -/
theorem resConfig_to_dagRes_spec {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    (resConfig_to_dagRes π).size ≤ π.length + 1 ∧
    (resConfig_to_dagRes π).width ≤ π.maxWidth :=
  (resConfigToDAGResPair π).2

private def dagStepToResSpaceStep {n : Nat} : DAGResStep n → ResSpaceStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx c
  | .resolve v iL iR c => .resolve v iL iR c

private theorem dagStepsValid_to_resSpace {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (ss : List (DAGResStep n)) (hv : dagStepsValid cnf cfg ss = true) :
    resSpaceValid cnf cfg (ss.map dagStepToResSpaceStep) = true ∧
    resSpaceRun cfg (ss.map dagStepToResSpaceStep) = cfg ++ ss.map DAGResStep.clause := by
  induction ss generalizing cfg with
  | nil => simp [resSpaceValid, resSpaceRun]
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hsNext : (dagStepToResSpaceStep s).next cfg = cfg ++ [s.clause] := by
        cases s <;> rfl
      have hsVal : (dagStepToResSpaceStep s).isValid cnf cfg = true := by
        cases s <;> exact hv.1
      obtain ⟨ihv, ihr⟩ := ih (cfg ++ [s.clause]) hv.2
      simp only [List.map_cons, resSpaceValid, resSpaceRun, hsNext]
      refine ⟨?_, ?_⟩
      · rw [Bool.and_eq_true]; exact ⟨hsVal, ihv⟩
      · rw [ihr, List.append_assoc, List.singleton_append]

/-- Compile any `DAGResProof cnf` into a weakening-free `ResConfigProof cnf` with step count
`≤ π.size` and `clauseSpace ≤ π.size` (hence `≤ π.size + 2`). -/
def dagRes_to_resConfig_bundle {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    { π' : ResConfigProof cnf //
      π'.length ≤ π.size ∧ π'.clauseSpace ≤ π.size ∧ π'.clauseSpace ≤ π.size + 2 } :=
  have hspec := dagStepsValid_to_resSpace cnf [] π.steps π.valid
  have hnil : [] ∈ resSpaceRun [] (π.steps.map dagStepToResSpaceStep) := by
    rw [hspec.2, List.nil_append]
    refine List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, π.last_nil⟩
  let r : ResSpaceProof cnf :=
    { steps := π.steps.map dagStepToResSpaceStep
      valid := hspec.1
      derives_nil := hnil }
  have hr_len : r.steps.length = π.size := by simp [r, DAGResProof.size]
  have htraceLen : ∀ (cfg : List (Clause n)) (ss : List (DAGResStep n))
      (m : List (Clause n)),
      m ∈ resSpaceTrace cfg (ss.map dagStepToResSpaceStep) →
      m.length ≤ cfg.length + ss.length := by
    intro cfg ss m hm
    induction ss generalizing cfg with
    | nil =>
        simp only [List.map_nil, resSpaceTrace, List.mem_singleton] at hm
        subst hm; exact Nat.le_refl _
    | cons s ss ih =>
        simp only [List.map_cons, resSpaceTrace, List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact Nat.le_add_right _ _
        · have hnext : (dagStepToResSpaceStep s).next cfg = cfg ++ [s.clause] := by
            cases s <;> rfl
          rw [hnext] at hrest
          have ih' := ih (cfg ++ [s.clause]) hrest
          have hlen1 : (cfg ++ [s.clause]).length = cfg.length + 1 := by simp
          rw [hlen1] at ih'
          rw [List.length_cons]
          omega
  let sim := resSpace_to_resConfig_bundle r
  have hsp : sim.1.clauseSpace ≤ π.size := by
    refine le_trans sim.2.2.1 ?_
    apply resTraceClauseSpace_le
    intro m hm
    have hmLen := htraceLen [] π.steps m hm
    simp only [List.length_nil, Nat.zero_add] at hmLen
    exact le_trans (cfgResClauseSpace_le_length m) hmLen
  ⟨sim.1, le_trans sim.2.1 (by rw [hr_len]), hsp, Nat.le_trans hsp (Nat.le_add_right _ 2)⟩

/-- Compile any `DAGResProof cnf` into a weakening-free `ResConfigProof cnf`. -/
def dagRes_to_resConfig {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : ResConfigProof cnf :=
  (dagRes_to_resConfig_bundle π).1

/-- Step-count and clause-space bounds for `dagRes_to_resConfig`. -/
theorem dagRes_to_resConfig_spec {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagRes_to_resConfig π).length ≤ π.size ∧
    (dagRes_to_resConfig π).clauseSpace ≤ π.size ∧
    (dagRes_to_resConfig π).clauseSpace ≤ π.size + 2 :=
  (dagRes_to_resConfig_bundle π).2

/-! ## Section 3: Esteban–Torán Tree-Resolution Pebbling Space & Linear Clause-Space Upper Bound -/

private theorem clog2_two_mul_le {a b : Nat} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    Nat.clog 2 a + 1 ≤ Nat.clog 2 b := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb2 : 1 < b := by omega
    have hlog1 : Nat.clog 2 1 = 0 := by decide
    have hlog2 : 1 ≤ Nat.clog 2 b := Nat.clog_pos (by decide) hb2
    omega
  · have ha2 : 1 < a := by omega
    have hk : 1 ≤ Nat.clog 2 a := Nat.clog_pos (by decide) ha2
    have hnot : ¬ (Nat.clog 2 a ≤ Nat.clog 2 a - 1) := by omega
    have hlt : 2 ^ (Nat.clog 2 a - 1) < a := by
      by_contra hle
      have hge : a ≤ 2 ^ (Nat.clog 2 a - 1) := Nat.le_of_not_lt hle
      exact hnot ((Nat.clog_le_iff_le_pow (by decide)).mpr hge)
    have hlt2 : 2 ^ Nat.clog 2 a < b := by
      have hpowEq : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, Nat.mul_comm]
      omega
    have hnotle : ¬ (Nat.clog 2 b ≤ Nat.clog 2 a) := by
      intro hge
      have hbpow : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by decide) b
      have hpowle : 2 ^ Nat.clog 2 b ≤ 2 ^ Nat.clog 2 a := Nat.pow_le_pow_right (by decide) hge
      omega
    omega

private theorem range_snoc_nodup (k x : Nat) (hk : k ≤ x) :
    (List.range k ++ [x]).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton x, ?_⟩
  intro a ha b hb heq
  simp only [List.mem_singleton] at hb
  subst hb; subst heq
  have := List.mem_range.mp ha
  omega

private theorem map_range_snoc_getD {α : Type*} (xs : List α) (mid : List α) (y dflt : α) :
    (List.range xs.length ++ [xs.length + mid.length]).map
      (fun i => (xs ++ mid ++ [y]).getD i dflt) = xs ++ [y] := by
  rw [List.map_append, List.map_singleton]
  have hL : (List.range xs.length).map (fun i => (xs ++ mid ++ [y]).getD i dflt) = xs := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range]
      rw [bbGetD_eq_getElem (xs ++ mid ++ [y]) (by simp; omega) dflt]
      simp only [List.append_assoc]
      exact List.getElem_append_left h2
  have hR : (xs ++ mid ++ [y]).getD (xs.length + mid.length) dflt = y := by
    have hlen : (xs ++ mid).length = xs.length + mid.length := List.length_append
    rw [← hlen, bbGetD_append_self (xs ++ mid) y [] dflt]
  rw [hL, hR]

private theorem trace_singleton_clauseSpace_le {n : Nat} (cfg : List (Clause n))
    (s : ResConfigStep n) (B : Nat)
    (h0 : cfgResClauseSpace cfg ≤ B)
    (h1 : cfgResClauseSpace (s.next cfg) ≤ B) :
    resConfigTraceClauseSpace cfg [s] ≤ B := by
  apply resConfigTraceClauseSpace_le
  intro m hm
  simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h0
  · exact h1

private def pebbleResolveTail {n : Nat} (cnf : CNF n) (v : Fin n) (c cL cR : Clause n)
    (base : List (Clause n)) (stepsL stepsR : List (ResConfigStep n))
    (lSize rSize lLeaves rLeaves : Nat)
    (hsubLset : clauseSet cL \ {⟨v, true⟩} ⊆ clauseSet c)
    (hsubRset : clauseSet cR \ {⟨v, false⟩} ⊆ clauseSet c)
    (hLval : resConfigValid cnf base stepsL = true)
    (hLrun : resConfigRun base stepsL = base ++ [cL])
    (hLlen : stepsL.length ≤ 2 * lSize)
    (hLsp : resConfigTraceClauseSpace base stepsL ≤ base.length + Nat.clog 2 lLeaves + 2)
    (hRval : resConfigValid cnf (base ++ [cL]) stepsR = true)
    (hRrun : resConfigRun (base ++ [cL]) stepsR = base ++ [cL] ++ [cR])
    (hRlen : stepsR.length ≤ 2 * rSize)
    (hRsp : resConfigTraceClauseSpace (base ++ [cL]) stepsR ≤ base.length + 1 + Nat.clog 2 rLeaves + 2)
    (hcLogPos : 1 ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hcLogL : Nat.clog 2 lLeaves ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hcLogR : Nat.clog 2 rLeaves + 1 ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hposT : ⟨v, true⟩ ∈ cL) :
    { p : List (ResConfigStep n) × Clause n //
      resConfigValid cnf base p.1 = true ∧
      resConfigRun base p.1 = base ++ [p.2] ∧
      clauseSet p.2 ⊆ clauseSet c ∧
      p.1.length ≤ 2 * (1 + lSize + rSize) ∧
      resConfigTraceClauseSpace base p.1 ≤ base.length + Nat.clog 2 (lLeaves + rLeaves) + 2 } := by
  let base1 := base ++ [cL]
  if hneg : memBoolLit ⟨v, false⟩ cR = false then
    have hnotNeg : ⟨v, false⟩ ∉ cR := fun hm => by
      have := memBoolLit_eq_true.mpr hm; rw [this] at hneg; cases hneg
    have hcRsub : clauseSet cR ⊆ clauseSet c := by
      intro lt hlt
      apply hsubRset
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨hlt, fun heq => hnotNeg ?_⟩
      rw [clauseSet, List.mem_toFinset] at hlt
      exact heq ▸ hlt
    let keep := List.range base.length ++ [base.length + 1]
    let sEr : ResConfigStep n := .erase keep
    let cfg2 := base ++ [cL] ++ [cR]
    have hsEr : sEr.isValid cnf cfg2 = true := by
      simp only [sEr, ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨range_snoc_nodup base.length (base.length + 1) (by omega), fun i hi => ?_⟩
      simp only [cfg2, List.length_append, List.length_singleton]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hErRun : sEr.next cfg2 = base ++ [cR] := by
      dsimp only [sEr, ResConfigStep.next, keep, cfg2]
      simpa [List.append_assoc] using map_range_snoc_getD base [cL] cR []
    let steps := stepsL ++ stepsR ++ [sEr]
    refine ⟨(steps, cR), ?_, ?_, hcRsub, ?_, ?_⟩
    · rw [resConfigValid_append, resConfigValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hLval, by rw [hLrun]; exact hRval⟩, ?_⟩
      rw [resConfigRun_append, hLrun]
      change resConfigValid cnf (resConfigRun base1 stepsR) [sEr] = true
      rw [hRrun]
      simp only [resConfigValid, base1, cfg2] at hsEr ⊢
      rw [hsEr]; rfl
    · rw [resConfigRun_append, resConfigRun_append, hLrun]
      change resConfigRun (resConfigRun base1 stepsR) [sEr] = base ++ [cR]
      rw [hRrun]
      simpa [base1, cfg2, resConfigRun] using hErRun
    · simp only [steps, List.length_append, List.length_singleton]; omega
    · apply resConfigTraceClauseSpace_append_le
      · apply resConfigTraceClauseSpace_append_le
        · exact le_trans hLsp (by omega)
        · rw [hLrun]; exact le_trans hRsp (by omega)
      · rw [resConfigRun_append, hLrun]
        change resConfigTraceClauseSpace (resConfigRun base1 stepsR) [sEr] ≤ _
        rw [hRrun]
        apply trace_singleton_clauseSpace_le
        · have hlen2 : (base1 ++ [cR]).length = base.length + 2 := by simp [base1]
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen2]; omega)
        · rw [show sEr.next (base1 ++ [cR]) = base ++ [cR] from hErRun]
          have hlen3 : (base ++ [cR]).length = base.length + 1 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen3]; omega)
  else
    have hnegT : ⟨v, false⟩ ∈ cR := by
      cases hb : memBoolLit ⟨v, false⟩ cR
      · exact False.elim (hneg hb)
      · exact memBoolLit_eq_true.mp hb
    let cfg2 := base ++ [cL] ++ [cR]
    let sRes : ResConfigStep n := .resolve v base.length (base.length + 1)
    have hsRes : sRes.isValid cnf cfg2 = true := by
      dsimp only [sRes, ResConfigStep.isValid]
      have hLget : cfg2[base.length]? = some cL := by
        have hlt : base.length < (base ++ [cL]).length := by simp
        rw [show cfg2 = (base ++ [cL]) ++ [cR] from rfl, List.getElem?_append_left hlt]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have hRget : cfg2[base.length + 1]? = some cR := by
        have hlen : (base ++ [cL]).length = base.length + 1 := by simp
        rw [show cfg2 = (base ++ [cL]) ++ [cR] from rfl, ← hlen,
          List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      simp only [hLget, hRget, decide_eq_true hposT, decide_eq_true hnegT]; rfl
    let cOut := exactResolvent cL cR v
    have hResRun : sRes.next cfg2 = base ++ [cL, cR] ++ [cOut] := by
      dsimp only [sRes, ResConfigStep.next, cfg2]
      have hLget : (base ++ [cL] ++ [cR]).getD base.length [] = cL := by
        rw [bbGetD_append_left (base ++ [cL]) [cR] (by simp), bbGetD_append_self base cL [] []]
      have hRget : (base ++ [cL] ++ [cR]).getD (base.length + 1) [] = cR := by
        have hlen : (base ++ [cL]).length = base.length + 1 := by simp
        rw [← hlen, bbGetD_append_self (base ++ [cL]) cR [] []]
      rw [hLget, hRget]; simp [cOut, List.append_assoc]
    have hcOutSub : clauseSet cOut ⊆ clauseSet c := by
      rw [show cOut = exactResolvent cL cR v from rfl, clauseSet_exactResolvent]
      exact Finset.union_subset hsubLset hsubRset
    let keep := List.range base.length ++ [base.length + 2]
    let sEr : ResConfigStep n := .erase keep
    let cfg3 := base ++ [cL, cR] ++ [cOut]
    have hsEr : sEr.isValid cnf cfg3 = true := by
      simp only [sEr, ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨range_snoc_nodup base.length (base.length + 2) (by omega), fun i hi => ?_⟩
      simp only [cfg3, List.length_append, List.length_cons, List.length_nil]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hErRun : sEr.next cfg3 = base ++ [cOut] := by
      dsimp only [sEr, ResConfigStep.next, keep, cfg3]
      simpa using map_range_snoc_getD base [cL, cR] cOut []
    let tailSteps : List (ResConfigStep n) := [sRes, sEr]
    let steps := stepsL ++ stepsR ++ tailSteps
    refine ⟨(steps, cOut), ?_, ?_, hcOutSub, ?_, ?_⟩
    · rw [resConfigValid_append, resConfigValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hLval, by rw [hLrun]; exact hRval⟩, ?_⟩
      rw [resConfigRun_append, hLrun]
      change resConfigValid cnf (resConfigRun base1 stepsR) tailSteps = true
      rw [hRrun]
      simp only [tailSteps, resConfigValid, base1, cfg2] at hsRes hsEr ⊢
      rw [hsRes, hResRun, hsEr]; rfl
    · rw [resConfigRun_append, resConfigRun_append, hLrun]
      change resConfigRun (resConfigRun base1 stepsR) tailSteps = base ++ [cOut]
      rw [hRrun]
      simp only [tailSteps, resConfigRun, base1, cfg2] at hResRun hErRun ⊢
      rw [hResRun, hErRun]
    · simp only [steps, tailSteps, List.length_append, List.length_cons, List.length_nil]; omega
    · apply resConfigTraceClauseSpace_append_le
      · apply resConfigTraceClauseSpace_append_le
        · exact le_trans hLsp (by omega)
        · rw [hLrun]; exact le_trans hRsp (by omega)
      · rw [resConfigRun_append, hLrun]
        change resConfigTraceClauseSpace (resConfigRun base1 stepsR) tailSteps ≤ _
        rw [hRrun]
        apply resConfigTraceClauseSpace_le
        intro m hm
        simp only [tailSteps, resConfigTrace, base1, cfg2] at hResRun hErRun hm
        rw [hResRun, hErRun] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · have hlen2 : (base ++ [cL] ++ [cR]).length = base.length + 2 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen2]; omega)
        · have hlen3 : cfg3.length = base.length + 3 := by simp [cfg3]
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen3]; omega)
        · have hlen1 : (base ++ [cOut]).length = base.length + 1 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen1]; omega)

private def pebbleResolveTailSym {n : Nat} (cnf : CNF n) (v : Fin n) (c cL cR : Clause n)
    (base : List (Clause n)) (stepsR stepsL : List (ResConfigStep n))
    (lSize rSize lLeaves rLeaves : Nat)
    (hsubLset : clauseSet cL \ {⟨v, true⟩} ⊆ clauseSet c)
    (hsubRset : clauseSet cR \ {⟨v, false⟩} ⊆ clauseSet c)
    (hRval : resConfigValid cnf base stepsR = true)
    (hRrun : resConfigRun base stepsR = base ++ [cR])
    (hRlen : stepsR.length ≤ 2 * rSize)
    (hRsp : resConfigTraceClauseSpace base stepsR ≤ base.length + Nat.clog 2 rLeaves + 2)
    (hLval : resConfigValid cnf (base ++ [cR]) stepsL = true)
    (hLrun : resConfigRun (base ++ [cR]) stepsL = base ++ [cR] ++ [cL])
    (hLlen : stepsL.length ≤ 2 * lSize)
    (hLsp : resConfigTraceClauseSpace (base ++ [cR]) stepsL ≤ base.length + 1 + Nat.clog 2 lLeaves + 2)
    (hcLogPos : 1 ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hcLogR : Nat.clog 2 rLeaves ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hcLogL : Nat.clog 2 lLeaves + 1 ≤ Nat.clog 2 (lLeaves + rLeaves))
    (hnegT : ⟨v, false⟩ ∈ cR) :
    { p : List (ResConfigStep n) × Clause n //
      resConfigValid cnf base p.1 = true ∧
      resConfigRun base p.1 = base ++ [p.2] ∧
      clauseSet p.2 ⊆ clauseSet c ∧
      p.1.length ≤ 2 * (1 + lSize + rSize) ∧
      resConfigTraceClauseSpace base p.1 ≤ base.length + Nat.clog 2 (lLeaves + rLeaves) + 2 } := by
  let base1 := base ++ [cR]
  if hpos : memBoolLit ⟨v, true⟩ cL = false then
    have hnotPos : ⟨v, true⟩ ∉ cL := fun hm => by
      have := memBoolLit_eq_true.mpr hm; rw [this] at hpos; cases hpos
    have hcLsub : clauseSet cL ⊆ clauseSet c := by
      intro lt hlt
      apply hsubLset
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨hlt, fun heq => hnotPos ?_⟩
      rw [clauseSet, List.mem_toFinset] at hlt
      exact heq ▸ hlt
    let keep := List.range base.length ++ [base.length + 1]
    let sEr : ResConfigStep n := .erase keep
    let cfg2 := base ++ [cR] ++ [cL]
    have hsEr : sEr.isValid cnf cfg2 = true := by
      simp only [sEr, ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨range_snoc_nodup base.length (base.length + 1) (by omega), fun i hi => ?_⟩
      simp only [cfg2, List.length_append, List.length_singleton]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hErRun : sEr.next cfg2 = base ++ [cL] := by
      dsimp only [sEr, ResConfigStep.next, keep, cfg2]
      simpa [List.append_assoc] using map_range_snoc_getD base [cR] cL []
    let steps := stepsR ++ stepsL ++ [sEr]
    refine ⟨(steps, cL), ?_, ?_, hcLsub, ?_, ?_⟩
    · rw [resConfigValid_append, resConfigValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hRval, by rw [hRrun]; exact hLval⟩, ?_⟩
      rw [resConfigRun_append, hRrun]
      change resConfigValid cnf (resConfigRun base1 stepsL) [sEr] = true
      rw [hLrun]
      simp only [resConfigValid, base1, cfg2] at hsEr ⊢
      rw [hsEr]; rfl
    · rw [resConfigRun_append, resConfigRun_append, hRrun]
      change resConfigRun (resConfigRun base1 stepsL) [sEr] = base ++ [cL]
      rw [hLrun]
      simpa [base1, cfg2, resConfigRun] using hErRun
    · simp only [steps, List.length_append, List.length_singleton]; omega
    · apply resConfigTraceClauseSpace_append_le
      · apply resConfigTraceClauseSpace_append_le
        · exact le_trans hRsp (by omega)
        · rw [hRrun]; exact le_trans hLsp (by omega)
      · rw [resConfigRun_append, hRrun]
        change resConfigTraceClauseSpace (resConfigRun base1 stepsL) [sEr] ≤ _
        rw [hLrun]
        apply trace_singleton_clauseSpace_le
        · have hlen2 : (base1 ++ [cL]).length = base.length + 2 := by simp [base1]
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen2]; omega)
        · rw [show sEr.next (base1 ++ [cL]) = base ++ [cL] from hErRun]
          have hlen3 : (base ++ [cL]).length = base.length + 1 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen3]; omega)
  else
    have hposT : ⟨v, true⟩ ∈ cL := by
      cases hb : memBoolLit ⟨v, true⟩ cL
      · exact False.elim (hpos hb)
      · exact memBoolLit_eq_true.mp hb
    let cfg2 := base ++ [cR] ++ [cL]
    let sRes : ResConfigStep n := .resolve v (base.length + 1) base.length
    have hsRes : sRes.isValid cnf cfg2 = true := by
      dsimp only [sRes, ResConfigStep.isValid]
      have hRget : cfg2[base.length]? = some cR := by
        have hlt : base.length < (base ++ [cR]).length := by simp
        rw [show cfg2 = (base ++ [cR]) ++ [cL] from rfl, List.getElem?_append_left hlt]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have hLget : cfg2[base.length + 1]? = some cL := by
        have hlen : (base ++ [cR]).length = base.length + 1 := by simp
        rw [show cfg2 = (base ++ [cR]) ++ [cL] from rfl, ← hlen,
          List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      simp only [hLget, hRget, decide_eq_true hposT, decide_eq_true hnegT]; rfl
    let cOut := exactResolvent cL cR v
    have hResRun : sRes.next cfg2 = base ++ [cR, cL] ++ [cOut] := by
      dsimp only [sRes, ResConfigStep.next, cfg2]
      have hRget : (base ++ [cR] ++ [cL]).getD base.length [] = cR := by
        rw [bbGetD_append_left (base ++ [cR]) [cL] (by simp), bbGetD_append_self base cR [] []]
      have hLget : (base ++ [cR] ++ [cL]).getD (base.length + 1) [] = cL := by
        have hlen : (base ++ [cR]).length = base.length + 1 := by simp
        rw [← hlen, bbGetD_append_self (base ++ [cR]) cL [] []]
      rw [hLget, hRget]; simp [cOut, List.append_assoc]
    have hcOutSub : clauseSet cOut ⊆ clauseSet c := by
      rw [show cOut = exactResolvent cL cR v from rfl, clauseSet_exactResolvent]
      exact Finset.union_subset hsubLset hsubRset
    let keep := List.range base.length ++ [base.length + 2]
    let sEr : ResConfigStep n := .erase keep
    let cfg3 := base ++ [cR, cL] ++ [cOut]
    have hsEr : sEr.isValid cnf cfg3 = true := by
      simp only [sEr, ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨range_snoc_nodup base.length (base.length + 2) (by omega), fun i hi => ?_⟩
      simp only [cfg3, List.length_append, List.length_cons, List.length_nil]
      rcases List.mem_append.mp hi with h1 | h2
      · have := List.mem_range.mp h1; omega
      · simp only [List.mem_singleton] at h2; omega
    have hErRun : sEr.next cfg3 = base ++ [cOut] := by
      dsimp only [sEr, ResConfigStep.next, keep, cfg3]
      simpa using map_range_snoc_getD base [cR, cL] cOut []
    let tailSteps : List (ResConfigStep n) := [sRes, sEr]
    let steps := stepsR ++ stepsL ++ tailSteps
    refine ⟨(steps, cOut), ?_, ?_, hcOutSub, ?_, ?_⟩
    · rw [resConfigValid_append, resConfigValid_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hRval, by rw [hRrun]; exact hLval⟩, ?_⟩
      rw [resConfigRun_append, hRrun]
      change resConfigValid cnf (resConfigRun base1 stepsL) tailSteps = true
      rw [hLrun]
      simp only [tailSteps, resConfigValid, base1, cfg2] at hsRes hsEr ⊢
      rw [hsRes, hResRun, hsEr]; rfl
    · rw [resConfigRun_append, resConfigRun_append, hRrun]
      change resConfigRun (resConfigRun base1 stepsL) tailSteps = base ++ [cOut]
      rw [hLrun]
      simp only [tailSteps, resConfigRun, base1, cfg2] at hResRun hErRun ⊢
      rw [hResRun, hErRun]
    · simp only [steps, tailSteps, List.length_append, List.length_cons, List.length_nil]; omega
    · apply resConfigTraceClauseSpace_append_le
      · apply resConfigTraceClauseSpace_append_le
        · exact le_trans hRsp (by omega)
        · rw [hRrun]; exact le_trans hLsp (by omega)
      · rw [resConfigRun_append, hRrun]
        change resConfigTraceClauseSpace (resConfigRun base1 stepsL) tailSteps ≤ _
        rw [hLrun]
        apply resConfigTraceClauseSpace_le
        intro m hm
        simp only [tailSteps, resConfigTrace, base1, cfg2] at hResRun hErRun hm
        rw [hResRun, hErRun] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · have hlen2 : (base ++ [cR] ++ [cL]).length = base.length + 2 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen2]; omega)
        · have hlen3 : cfg3.length = base.length + 3 := by simp [cfg3]
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen3]; omega)
        · have hlen1 : (base ++ [cOut]).length = base.length + 1 := by simp
          exact le_trans (cfgResClauseSpace_le_length _) (by rw [hlen1]; omega)

private def pebbleTreeAux {n : Nat} (cnf : CNF n) :
    (t : TreeResTree n) → t.isValid cnf = true → (base : List (Clause n)) →
    { p : List (ResConfigStep n) × Clause n //
      resConfigValid cnf base p.1 = true ∧
      resConfigRun base p.1 = base ++ [p.2] ∧
      clauseSet p.2 ⊆ clauseSet t.rootClause ∧
      p.1.length ≤ 2 * t.size ∧
      resConfigTraceClauseSpace base p.1 ≤ base.length + Nat.clog 2 t.leaves + 2 }
  | .leaf c, ht, base =>
      let hc : c ∈ cnf := of_decide_eq_true ht
      let s : ResConfigStep n := .download c
      have hs : s.isValid cnf base = true := decide_eq_true hc
      ⟨([s], c), by simp [resConfigValid, hs], rfl, Finset.Subset.refl _, by simp [TreeResTree.size],
        trace_singleton_clauseSpace_le base s (base.length + Nat.clog 2 (TreeResTree.leaf c).leaves + 2)
          (le_trans (cfgResClauseSpace_le_length base) (by omega))
          (by
            have hnext : s.next base = base ++ [c] := rfl
            rw [hnext]
            have hle := cfgResClauseSpace_le_length (base ++ [c])
            simp only [List.length_append, List.length_singleton] at hle
            omega)⟩
  | .resolve v c l r, ht, base =>
      have htv : (((((l.isValid cnf && r.isValid cnf) &&
          decide (⟨v, true⟩ ∈ l.rootClause)) && decide (⟨v, false⟩ ∈ r.rootClause)) &&
          l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c))) &&
          r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))) = true := ht
      have hlv : l.isValid cnf = true := by
        simp only [Bool.and_eq_true] at htv; exact htv.1.1.1.1.1
      have hrv : r.isValid cnf = true := by
        simp only [Bool.and_eq_true] at htv; exact htv.1.1.1.1.2
      have hsubLset : clauseSet l.rootClause \ {⟨v, true⟩} ⊆ clauseSet c := fun lt hlt => by
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htv
        rw [Finset.mem_sdiff, Finset.mem_singleton, clauseSet, List.mem_toFinset] at hlt
        rw [clauseSet, List.mem_toFinset]
        exact (htv.1.2 lt hlt.1).resolve_left hlt.2
      have hsubRset : clauseSet r.rootClause \ {⟨v, false⟩} ⊆ clauseSet c := fun lt hlt => by
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htv
        rw [Finset.mem_sdiff, Finset.mem_singleton, clauseSet, List.mem_toFinset] at hlt
        rw [clauseSet, List.mem_toFinset]
        exact (htv.2 lt hlt.1).resolve_left hlt.2
      have hlOne : 1 ≤ l.leaves := l.one_le_leaves
      have hrOne : 1 ≤ r.leaves := r.one_le_leaves
      have hcLogPos : 1 ≤ Nat.clog 2 (l.leaves + r.leaves) :=
        Nat.clog_pos (by decide) (by omega)
      if hlr : r.leaves ≤ l.leaves then
        let hclogL : Nat.clog 2 l.leaves ≤ Nat.clog 2 (l.leaves + r.leaves) :=
          Nat.clog_mono_right 2 (by omega)
        let hclogR : Nat.clog 2 r.leaves + 1 ≤ Nat.clog 2 (l.leaves + r.leaves) :=
          clog2_two_mul_le hrOne (by omega)
        let left := pebbleTreeAux cnf l hlv base
        if hpos : memBoolLit ⟨v, true⟩ left.1.2 = false then
          have hnotPos : ⟨v, true⟩ ∉ left.1.2 := fun hm => by
            have := memBoolLit_eq_true.mpr hm; rw [this] at hpos; cases hpos
          have hcLsub : clauseSet left.1.2 ⊆ clauseSet c := fun lt hlt => by
            apply hsubLset
            rw [Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨left.2.2.2.1 hlt, fun heq => hnotPos ?_⟩
            rw [clauseSet, List.mem_toFinset] at hlt
            exact heq ▸ hlt
          ⟨left.1, left.2.1, left.2.2.1, hcLsub, by
            have := left.2.2.2.2.1; change _ ≤ 2 * (1 + l.size + r.size); omega,
            le_trans left.2.2.2.2.2 (by change _ ≤ _ + Nat.clog 2 (l.leaves + r.leaves) + 2; omega)⟩
        else
          have hposT : ⟨v, true⟩ ∈ left.1.2 := by
            cases hb : memBoolLit ⟨v, true⟩ left.1.2
            · exact False.elim (hpos hb)
            · exact memBoolLit_eq_true.mp hb
          let right := pebbleTreeAux cnf r hrv (base ++ [left.1.2])
          pebbleResolveTail cnf v c left.1.2 right.1.2 base left.1.1 right.1.1
            l.size r.size l.leaves r.leaves
            (Finset.Subset.trans (Finset.sdiff_subset_sdiff left.2.2.2.1 (Finset.Subset.refl _)) hsubLset)
            (Finset.Subset.trans (Finset.sdiff_subset_sdiff right.2.2.2.1 (Finset.Subset.refl _)) hsubRset)
            left.2.1 left.2.2.1 left.2.2.2.2.1 left.2.2.2.2.2
            right.2.1 right.2.2.1 right.2.2.2.2.1
            (by simpa [List.length_append] using right.2.2.2.2.2)
            hcLogPos hclogL hclogR hposT
      else
        let hrl : l.leaves ≤ r.leaves := by omega
        let hclogR : Nat.clog 2 r.leaves ≤ Nat.clog 2 (l.leaves + r.leaves) :=
          Nat.clog_mono_right 2 (by omega)
        let hclogL : Nat.clog 2 l.leaves + 1 ≤ Nat.clog 2 (l.leaves + r.leaves) :=
          clog2_two_mul_le hlOne (by omega)
        let right := pebbleTreeAux cnf r hrv base
        if hneg : memBoolLit ⟨v, false⟩ right.1.2 = false then
          have hnotNeg : ⟨v, false⟩ ∉ right.1.2 := fun hm => by
            have := memBoolLit_eq_true.mpr hm; rw [this] at hneg; cases hneg
          have hcRsub : clauseSet right.1.2 ⊆ clauseSet c := fun lt hlt => by
            apply hsubRset
            rw [Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨right.2.2.2.1 hlt, fun heq => hnotNeg ?_⟩
            rw [clauseSet, List.mem_toFinset] at hlt
            exact heq ▸ hlt
          ⟨right.1, right.2.1, right.2.2.1, hcRsub, by
            have := right.2.2.2.2.1; change _ ≤ 2 * (1 + l.size + r.size); omega,
            le_trans right.2.2.2.2.2 (by change _ ≤ _ + Nat.clog 2 (l.leaves + r.leaves) + 2; omega)⟩
        else
          have hnegT : ⟨v, false⟩ ∈ right.1.2 := by
            cases hb : memBoolLit ⟨v, false⟩ right.1.2
            · exact False.elim (hneg hb)
            · exact memBoolLit_eq_true.mp hb
          let left := pebbleTreeAux cnf l hlv (base ++ [right.1.2])
          pebbleResolveTailSym cnf v c left.1.2 right.1.2 base right.1.1 left.1.1
            l.size r.size l.leaves r.leaves
            (Finset.Subset.trans (Finset.sdiff_subset_sdiff left.2.2.2.1 (Finset.Subset.refl _)) hsubLset)
            (Finset.Subset.trans (Finset.sdiff_subset_sdiff right.2.2.2.1 (Finset.Subset.refl _)) hsubRset)
            right.2.1 right.2.2.1 right.2.2.2.2.1 right.2.2.2.2.2
            left.2.1 left.2.2.1 left.2.2.2.2.1
            (by simpa [List.length_append] using left.2.2.2.2.2)
            hcLogPos hclogR hclogL hnegT

/-- **Esteban–Torán (2001) Tree-Resolution Pebbling Space Bound (choice-free):**
Every `TreeResProof cnf` of size `S` and leaf count `L` compiles into a weakening-free
`ResConfigProof cnf` with:
- `π.clauseSpace ≤ Nat.clog 2 L + 2`,
- `π.clauseSpace ≤ Nat.clog 2 (S + 1) + 2`, and
- `π.length ≤ 2 * S`. -/
def treeRes_pebbling_space {n : Nat} {cnf : CNF n} (p : TreeResProof cnf) :
    { π : ResConfigProof cnf //
      π.clauseSpace ≤ Nat.clog 2 p.tree.leaves + 2 ∧
      π.clauseSpace ≤ Nat.clog 2 (p.tree.size + 1) + 2 ∧
      π.length ≤ 2 * p.tree.size } :=
  let res := pebbleTreeAux cnf p.tree p.valid []
  have hnil : res.1.2 = [] := by
    have hsub : clauseSet res.1.2 ⊆ ∅ :=
      Finset.Subset.trans res.2.2.2.1 (by rw [p.root_nil]; rfl)
    by_contra hne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
    exact absurd (hsub (List.mem_toFinset.mpr hl)) (by simp)
  have hder : [] ∈ resConfigRun [] res.1.1 := by
    rw [res.2.2.1, hnil]; simp
  let π : ResConfigProof cnf :=
    { steps := res.1.1
      valid := res.2.1
      derives_nil := hder }
  have hlog : Nat.clog 2 p.tree.leaves ≤ Nat.clog 2 (p.tree.size + 1) :=
    Nat.clog_mono_right 2 (Nat.le_trans p.tree.leaves_le_size (Nat.le_succ _))
  ⟨π, by
    simpa [π, ResConfigProof.clauseSpace] using res.2.2.2.2.2,
    by
      have := res.2.2.2.2.2
      simp only [List.length_nil, Nat.zero_add] at this
      exact le_trans this (Nat.add_le_add_right hlog 2),
    res.2.2.2.2.1⟩

/-- **Universal Linear Clause-Space Upper Bound (choice-free):**
Every unsatisfiable `cnf : CNF n` admits a weakening-free `ResConfigProof cnf` with
clause space `π.clauseSpace ≤ n + 2`. -/
def every_unsat_cnf_refutable_in_linear_clause_space {n : Nat} {cnf : CNF n}
    (hunsat : cnf.Unsatisfiable) :
    { π : ResConfigProof cnf // π.clauseSpace ≤ n + 2 } :=
  let r := res_worst_case_linear_clause_space hunsat
  let sim := resSpace_to_resConfig_bundle r.1
  ⟨sim.1, le_trans sim.2.2.1 r.2⟩

end PNP.ResolutionBlackboardSpaceCore


