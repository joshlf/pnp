/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKCoreAndHierarchy
import PNP.WeakPigeonholeCompositionCore
import PNP.WeakPigeonholeResArbitraryMCore
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP

/-!
# Krajíček `R(log)` Calculus & Weak Pigeonhole Principle Variants Core

This module establishes the foundational `R(log)` (`Res(O(log N))` and size-relative
`Res(O(log S))`) proof-system infrastructure and the full family of weak pigeonhole principle
formulas `WPHP^m_n` underlying Jan Krajíček's (*Fundamenta Mathematicae* 170(1–2):123–140, 2001,
`doi:10.4064/fm170-1-8`) investigation of weak pigeonhole principles in logarithmic-width DNF
resolution.

All definitions are computable and all theorems in this module are proved strictly within
Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## Main Components

1. **Section 1 — `R(log)` Proof Systems, Padding, Soundness, & Base Simulations:**
   - Defines three complementary formulations of logarithmic/polylogarithmic DNF resolution on top
     of `PNP.ResKCoreAndHierarchy.ResKProof`:
     - variable-relative `RLogVarProof c cnf` (`Res(c * (⌈log₂ N⌉ + 2))`, packaged as
       `rLogVarSystem c`),
     - variable-relative `RPolylogVarProof c d cnf` (`Res(c * (⌈log₂ N⌉ + 2)^d)`, packaged as
       `rPolylogVarSystem c d`),
     - Krajíček's size-relative `RLogSizeProof c cnf` (bundling a `ResKProof width cnf` whose
       conjunction width satisfies `width ≤ c * (⌈log₂ symbolSize⌉ + 2)`, packaged as
       `rLogSizeSystem c`).
   - Proves exact soundness (`rLogVar_sound`, `rPolylogVar_sound`, `rLogSize_sound`), constructive
     empty-clause padding (`resK_pad_symbolSize`), exact promotion from arbitrary `ResKProof k` to
     `RLogSizeProof 1` (`resK_to_rLogSize`, size `≤ π.symbolSize + 2 ^ k`), monotone embeddings,
     and polynomial simulations from `DAGRes` and `Res(k)` into `R(log)` and from `R(log)` into
     depth-`1` `AC⁰`-Frege.
2. **Section 2 — Full Family of Weak Pigeonhole Principles `WPHP^m_n` & Exact Semantics:**
   - Defines the four canonical surplus regimes (`strictPhpCNF n` for `m = n + 1`,
     `doubleWphpCNF n` for `m = 2n`, `squareWphpCNF n` for `m = n²`, and `expRootWphpCNF r n`
     for `m = 2^{⌊n^{1/r}⌋}`) together with the four structural variants (`wphpCNF`, `fwphpCNF`,
     `ontoWphpCNF`, and `bijWphpCNF`).
   - Proves exact semantic satisfiability characterizations for all four variants
     (`wphpCNF_sat_iff`, `fwphpCNF_sat_iff`, `ontoWphpCNF_sat_iff`, `bijWphpCNF_sat_iff`),
     exact equisatisfiability between `wphpCNF` and `fwphpCNF` via constructive assignment thinning
     (`thinToFuncAssign`, `wphp_equisat_fwphp`), and the CNF size/width bounds.
3. **Section 3 — Exact Constructive Reductions Across the `WPHP` Lattice:**
   - Proves size-preserving `Res(k)` / `R(log)` sub-CNF lifting (`resKOfSubCNF`, `rLogSizeOfSubCNF`),
     assembling the full inclusion diamond `wphp → fwphp → bijWphp` and `wphp → ontoWphp → bijWphp`.
   - Proves pigeon-count monotonicity (`m₁ ≤ m₂`) across `wphpCNF` and `fwphpCNF` for `Res(k)`,
     `RLogSizeProof`, and `DAGRes`, the regime inclusion chain
     `strictPhpCNF → doubleWphpCNF → squareWphpCNF → expRootWphpCNF`, and hole-contraction
     restriction (`holeDropRes`, `wphp_hole_drop_eval`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekRLogAndWPHPCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation ac0PKFregeSystem)
open PNP.ResKCoreAndHierarchy
open PNP.TC0Frege (PSimulates.trans)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP

/-! ## Section 1: `R(log)` Proof Systems, Padding, Soundness, & Base Simulations -/

/-- Variable-relative `R(c · log N)` refutation: `Res(k)` with conjunction width
`c * (⌈log₂ N⌉ + 2)` over `N` propositional variables. -/
abbrev RLogVarProof (c : Nat) {N : Nat} (cnf : CNF N) : Type :=
  ResKProof (c * (ceilLog2 N + 2)) cnf

/-- Variable-relative `R(c · (log N)^d)` refutation: `Res(k)` with conjunction width
`c * (⌈log₂ N⌉ + 2) ^ d` over `N` propositional variables. -/
abbrev RPolylogVarProof (c d : Nat) {N : Nat} (cnf : CNF N) : Type :=
  ResKProof (c * (ceilLog2 N + 2) ^ d) cnf

/-- Krajíček's size-relative `R(log)` refutation (`RLogSizeProof c cnf`): a valid `Res(k)`
refutation whose conjunction width `k` is bounded logarithmically by its own symbol size,
`k ≤ c * (⌈log₂ π.symbolSize⌉ + 2)`. -/
structure RLogSizeProof (c : Nat) {N : Nat} (cnf : CNF N) where
  -- Conjunction width bound of the underlying `Res(k)` refutation.
  width : Nat
  -- Underlying `Res(width)` refutation of `cnf`.
  proof : ResKProof width cnf
  -- Logarithmic width constraint relative to total proof symbol size.
  width_le : width ≤ c * (ceilLog2 proof.symbolSize + 2)

/-- Line count of a size-relative `R(log)` refutation. -/
def RLogSizeProof.lineCount {c N : Nat} {cnf : CNF N} (π : RLogSizeProof c cnf) : Nat :=
  π.proof.lineCount

/-- Symbol size of a size-relative `R(log)` refutation. -/
def RLogSizeProof.symbolSize {c N : Nat} {cnf : CNF N} (π : RLogSizeProof c cnf) : Nat :=
  π.proof.symbolSize

/-- Unconditional soundness of variable-relative `R(c · log N)`. -/
theorem rLogVar_sound {c N : Nat} {cnf : CNF N} (π : RLogVarProof c cnf) : cnf.Unsatisfiable :=
  resK_sound π

/-- Unconditional soundness of variable-relative `R(c · (log N)^d)`. -/
theorem rPolylogVar_sound {c d N : Nat} {cnf : CNF N} (π : RPolylogVarProof c d cnf) :
    cnf.Unsatisfiable :=
  resK_sound π

/-- Unconditional soundness of Krajíček's size-relative `R(log)`. -/
theorem rLogSize_sound {c N : Nat} {cnf : CNF N} (π : RLogSizeProof c cnf) : cnf.Unsatisfiable :=
  resK_sound π.proof

/-- Variable-relative `R(c · log N)` packaged as a `CNFProofSystem`. -/
def rLogVarSystem (c : Nat) : CNFProofSystem where
  Proof := fun cnf => RLogVarProof c cnf
  size := fun π => π.symbolSize
  sound := fun π => rLogVar_sound π

/-- Variable-relative `R(c · (log N)^d)` packaged as a `CNFProofSystem`. -/
def rPolylogVarSystem (c d : Nat) : CNFProofSystem where
  Proof := fun cnf => RPolylogVarProof c d cnf
  size := fun π => π.symbolSize
  sound := fun π => rPolylogVar_sound π

/-- Krajíček's size-relative `R(log)` packaged as a `CNFProofSystem`. -/
def rLogSizeSystem (c : Nat) : CNFProofSystem where
  Proof := fun cnf => RLogSizeProof c cnf
  size := fun π => π.symbolSize
  sound := fun π => rLogSize_sound π

/-- Size accounting baseline for `RLogSizeProof`: `1 ≤ lineCount < symbolSize` and
`2 ≤ symbolSize`. -/
theorem rLogSize_size_baseline {c N : Nat} {cnf : CNF N} (π : RLogSizeProof c cnf) :
    1 ≤ π.lineCount ∧ π.lineCount < π.symbolSize ∧ 2 ≤ π.symbolSize :=
  ⟨π.proof.one_le_lineCount, π.proof.lineCount_lt_symbolSize, π.proof.two_le_symbolSize⟩

/-- Exact monotonicity of `RLogVarProof` in the width multiplier `c`. -/
def rLogVar_mono_c {c₁ c₂ N : Nat} {cnf : CNF N} (hc : c₁ ≤ c₂) (π : RLogVarProof c₁ cnf) :
    RLogVarProof c₂ cnf :=
  resK_embed_le (Nat.mul_le_mul_right _ hc) π

/-- Exact monotonicity of `RLogSizeProof` in the width multiplier `c`. -/
def rLogSize_mono_c {c₁ c₂ N : Nat} {cnf : CNF N} (hc : c₁ ≤ c₂) (π : RLogSizeProof c₁ cnf) :
    RLogSizeProof c₂ cnf where
  width := π.width
  proof := π.proof
  width_le := Nat.le_trans π.width_le (Nat.mul_le_mul_right _ hc)

/-- Exact embedding of `RLogVarProof c` into `RPolylogVarProof c d` for `d ≥ 1`. -/
def rLogVar_to_rPolylogVar {c d N : Nat} {cnf : CNF N} (hd : 1 ≤ d) (π : RLogVarProof c cnf) :
    RPolylogVarProof c d cnf :=
  resK_embed_le (Nat.mul_le_mul_left c (Nat.le_self_pow (by omega) _)) π

/-- `rLogVar_to_rPolylogVar` preserves symbol size identically. -/
theorem rLogVar_to_rPolylogVar_size {c d N : Nat} {cnf : CNF N} (hd : 1 ≤ d)
    (π : RLogVarProof c cnf) : (rLogVar_to_rPolylogVar hd π).symbolSize = π.symbolSize :=
  (resK_embed_le_size _ π).2

/-- Exact equivalence between `rLogVarSystem 1` and `resLogSystem` (preserving symbol size). -/
def rLogVar1_to_resLog {N : Nat} {cnf : CNF N} (π : RLogVarProof 1 cnf) :
    resLogSystem.Proof cnf :=
  resK_embed_le (by rw [Nat.one_mul]) π

/-- Inverse embedding from `resLogSystem` to `rLogVarSystem 1` (preserving symbol size). -/
def resLog_to_rLogVar1 {N : Nat} {cnf : CNF N} (π : resLogSystem.Proof cnf) :
    RLogVarProof 1 cnf :=
  resK_embed_le (by rw [Nat.one_mul]) π

/-- Exact embedding from `resPolylogSystem` to `rPolylogVarSystem 1 2`. -/
def resPolylog_to_rPolylogVar12 {N : Nat} {cnf : CNF N} (π : resPolylogSystem.Proof cnf) :
    RPolylogVarProof 1 2 cnf :=
  resK_embed_le (by rw [Nat.one_mul]) π

/-! ### Constructive Empty-Clause Padding & Exact Promotion to Size-Relative `R(log)` -/

private theorem resKStepsValid_replicate_weaken_nil {k N : Nat} {cnf : CNF N}
    (idx : Nat) :
    ∀ (r : Nat) (prev : List (ResKDNF N)),
      prev[idx]? = some [] →
      resKStepsValid k cnf prev (List.replicate r (.weaken idx [])) = true
  | 0, _, _ => rfl
  | r + 1, prev, hget => by
      simp only [List.replicate_succ, resKStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · dsimp only [ResKStep.isValid]
        rw [hget]
        rfl
      · apply resKStepsValid_replicate_weaken_nil idx r (prev ++ [[]])
        have hlt : idx < prev.length := by
          cases h : decide (idx < prev.length) with
          | true => exact of_decide_eq_true h
          | false =>
              have hge : prev.length ≤ idx := Nat.le_of_not_lt (of_decide_eq_false h)
              rw [List.getElem?_eq_none hge] at hget
              cases hget
        rw [List.getElem?_append_left hlt]
        exact hget

private theorem resKStepsSymbolSize_replicate_weaken_nil {N : Nat} (idx : Nat) :
    ∀ r : Nat, resKStepsSymbolSize (List.replicate r (ResKStep.weaken idx ([] : ResKDNF N))) = r
  | 0 => rfl
  | r + 1 => by
      simp only [List.replicate_succ, resKStepsSymbolSize, ResKStep.dnf, dnfSize,
        resKStepsSymbolSize_replicate_weaken_nil idx r]
      omega

private theorem getLast_append_replicate_weaken_nil {N : Nat} (steps : List (ResKStep N))
    (hne : steps ≠ []) (hlast : (steps.getLast hne).dnf = []) (idx r : Nat) :
    let steps' := steps ++ List.replicate r (ResKStep.weaken idx ([] : ResKDNF N))
    ∀ hne' : steps' ≠ [], (steps'.getLast hne').dnf = [] := by
  intro steps' hne'
  cases r with
  | zero =>
      dsimp only [steps']
      simpa only [List.replicate_zero, List.append_nil] using hlast
  | succ r' =>
      have hrep_ne : List.replicate (r' + 1) (ResKStep.weaken idx ([] : ResKDNF N)) ≠ [] :=
        List.cons_ne_nil _ _
      have hgl : (steps ++ List.replicate (r' + 1) (ResKStep.weaken idx ([] : ResKDNF N))).getLast hne' =
          (List.replicate (r' + 1) (ResKStep.weaken idx ([] : ResKDNF N))).getLast hrep_ne :=
        List.getLast_append_of_ne_nil hne' hrep_ne
      dsimp only [steps']
      rw [hgl]
      have hmem := List.getLast_mem hrep_ne
      have heq := (List.mem_replicate.mp hmem).2
      rw [heq]
      rfl

/-- **Constructive empty-clause padding (`resK_pad_symbolSize`):**
Appending `r` trivial weakening steps of the final empty clause `[]` to any `ResKProof k cnf`
produces a valid `ResKProof k cnf` with `lineCount = π.lineCount + r` and
`symbolSize = π.symbolSize + r`. -/
def resK_pad_symbolSize {k N : Nat} {cnf : CNF N} (π : ResKProof k cnf) (r : Nat) :
    { π' : ResKProof k cnf // π'.lineCount = π.lineCount + r ∧ π'.symbolSize = π.symbolSize + r } := by
  let idx : Nat := π.steps.length - 1
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let prevDnfs : List (ResKDNF N) := π.steps.map ResKStep.dnf
  have hlt : idx < prevDnfs.length := by
    dsimp only [prevDnfs, idx]; rw [List.length_map]; omega
  have hget : prevDnfs[idx]? = some [] := by
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    dsimp only [prevDnfs]
    rw [List.getElem_map]
    have hlast_eq : π.steps[idx]'(by dsimp only [idx]; omega) = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    rw [hlast_eq]
    exact π.last_nil
  let steps' : List (ResKStep N) := π.steps ++ List.replicate r (ResKStep.weaken idx ([] : ResKDNF N))
  have hvalid : resKStepsValid k cnf [] steps' = true := by
    dsimp only [steps']
    rw [resKStepsValid_append, π.valid, Bool.true_and, List.nil_append]
    exact resKStepsValid_replicate_weaken_nil idx r prevDnfs hget
  have hne : steps' ≠ [] := List.append_ne_nil_of_left_ne_nil π.nonempty _
  have hlast : (steps'.getLast hne).dnf = [] :=
    getLast_append_replicate_weaken_nil π.steps π.nonempty π.last_nil idx r hne
  refine ⟨⟨steps', hvalid, hne, hlast⟩, ?_, ?_⟩
  · dsimp only [ResKProof.lineCount, steps']
    rw [List.length_append, List.length_replicate]
  · dsimp only [ResKProof.symbolSize, steps']
    rw [ResKCoreAndHierarchy.resKStepsSymbolSize_append, resKStepsSymbolSize_replicate_weaken_nil]
    omega

/-- **Exact Promotion to Krajíček Size-Relative `R(log)` (`resK_to_rLogSize`):**
Every `ResKProof k cnf` promotes constructively to an `RLogSizeProof 1 cnf` of symbol size at most
`π.symbolSize + 2 ^ k` (and without overhead whenever `k ≤ ⌈log₂ π.symbolSize⌉ + 2`). -/
def resK_to_rLogSize {k N : Nat} {cnf : CNF N} (π : ResKProof k cnf) :
    { ρ : RLogSizeProof 1 cnf // ρ.symbolSize ≤ π.symbolSize + 2 ^ k } := by
  by_cases hk : k ≤ ceilLog2 π.symbolSize + 2
  · refine ⟨⟨k, π, by rw [Nat.one_mul]; exact hk⟩, ?_⟩
    dsimp only [RLogSizeProof.symbolSize]
    exact Nat.le_add_right _ _
  · let pad := resK_pad_symbolSize π (2 ^ k)
    have hge : 2 ^ k ≤ pad.1.symbolSize := by
      have := pad.2.2
      omega
    have hlog : k ≤ ceilLog2 pad.1.symbolSize := by
      have hm := ceilLog2_mono (2 ^ k) pad.1.symbolSize hge
      rwa [ceilLog2_two_pow] at hm
    refine ⟨⟨k, pad.1, by rw [Nat.one_mul]; omega⟩, ?_⟩
    dsimp only [RLogSizeProof.symbolSize]
    exact Nat.le_of_eq pad.2.2

private def completeDPLLLocal {m : Nat} (cnf : CNF m) : Nat → PartialAssign m → DPLLTree m
  | k, ρ =>
      if hk : k < m then
        let v : Fin m := ⟨k, hk⟩
        if (ρ v).isNone then
          .branch v (completeDPLLLocal cnf (k + 1) (assignSet ρ v false))
            (completeDPLLLocal cnf (k + 1) (assignSet ρ v true))
        else completeDPLLLocal cnf (k + 1) ρ
      else
        match cnf.find? (Clause.falsifiedBy ρ) with
        | some c => .falsified c
        | none => .falsified []
termination_by k _ => m - k
decreasing_by all_goals omega

private theorem completeDPLLLocal_size_le {m : Nat} (cnf : CNF m) :
    ∀ d k (ρ : PartialAssign m), m - k = d → (completeDPLLLocal cnf k ρ).size ≤ 2 ^ (d + 1) - 1
  | 0, k, ρ, hd => by
      have hk : ¬ k < m := by omega
      unfold completeDPLLLocal
      simp only [hk, ↓reduceDIte]
      cases cnf.find? (Clause.falsifiedBy ρ) <;> simp [DPLLTree.size]
  | d + 1, k, ρ, hd => by
      have hk : k < m := by omega
      unfold completeDPLLLocal
      simp only [hk, ↓reduceDIte]
      have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hnone : (ρ ⟨k, hk⟩).isNone = true
      · simp only [hnone, ↓reduceIte, DPLLTree.size]
        have ihL := completeDPLLLocal_size_le cnf d (k + 1) (assignSet ρ ⟨k, hk⟩ false) (by omega)
        have ihR := completeDPLLLocal_size_le cnf d (k + 1) (assignSet ρ ⟨k, hk⟩ true) (by omega)
        omega
      · simp only [hnone, ↓reduceIte]
        have ih := completeDPLLLocal_size_le cnf d (k + 1) ρ (by omega)
        have hpow : 2 ^ (d + 1) ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact Nat.le_trans ih (Nat.sub_le_sub_right hpow 1)

private theorem completeDPLLLocal_valid {m : Nat} (cnf : CNF m) (hunsat : cnf.Unsatisfiable) :
    ∀ d k (ρ : PartialAssign m), m - k = d →
      (∀ v : Fin m, v.val < k → (ρ v).isSome = true) →
      (completeDPLLLocal cnf k ρ).isValid cnf ρ = true
  | 0, k, ρ, hd, hdone => by
      have hk : ¬ k < m := by omega
      unfold completeDPLLLocal
      simp only [hk, ↓reduceDIte]
      let a : Fin m → Bool := fun v => (ρ v).getD false
      have heval_eq : ∀ v : Fin m, ρ v = some (a v) := fun v => by
        have hs := hdone v (by omega)
        cases hrv : ρ v with
        | none => rw [hrv] at hs; cases hs
        | some b => dsimp only [a]; rw [hrv]; rfl
      have hfalse : cnf.eval a = false := hunsat a
      have hex_c : ∃ c ∈ cnf, c.falsifiedBy ρ = true := by
        cases hc : cnf.all (fun c => c.eval a) with
        | true => change cnf.eval a = true at hc; rw [hc] at hfalse; cases hfalse
        | false =>
            have hex : ∃ c ∈ cnf, Clause.eval c a = false := by
              by_contra hnone
              have hall : ∀ c ∈ cnf, Clause.eval c a = true := fun c hmem => by
                cases hce : Clause.eval c a with
                | true => rfl
                | false => exact False.elim (hnone ⟨c, hmem, hce⟩)
              have ht := List.all_eq_true.mpr hall
              rw [ht] at hc; cases hc
            obtain ⟨c, hcmem, hcf⟩ := hex
            refine ⟨c, hcmem, List.all_eq_true.mpr fun l hl => ?_⟩
            have hlf : l.eval a = false := by
              cases hle : l.eval a with
              | false => rfl
              | true =>
                  have : c.eval a = true := List.any_eq_true.mpr ⟨l, hl, hle⟩
                  rw [this] at hcf; cases hcf
            dsimp only [Lit.falsifiedBy]
            rw [heval_eq l.var]
            rcases l with ⟨v, (_ | _)⟩ <;> simp [Lit.eval] at hlf ⊢ <;> simp [hlf]
      cases hfind : cnf.find? (Clause.falsifiedBy ρ) with
      | none =>
          obtain ⟨c, hcmem, hcf⟩ := hex_c
          exact False.elim (List.find?_eq_none.mp hfind c hcmem hcf)
      | some c =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
  | d + 1, k, ρ, hd, hdone => by
      have hk : k < m := by omega
      unfold completeDPLLLocal
      simp only [hk, ↓reduceDIte]
      let v : Fin m := ⟨k, hk⟩
      by_cases hnone : (ρ v).isNone = true
      · simp only [v, hnone, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true]
        refine ⟨⟨trivial, ?_⟩, ?_⟩
        · refine completeDPLLLocal_valid cnf hunsat d (k + 1) (assignSet ρ v false) (by omega)
            fun w hw => ?_
          by_cases hwk : w.val = k
          · have hwe : w = v := Fin.ext hwk; rw [hwe, assignSet_self]; rfl
          · rw [assignSet_ne ρ (fun heq => hwk (congrArg Fin.val heq))]; exact hdone w (by omega)
        · refine completeDPLLLocal_valid cnf hunsat d (k + 1) (assignSet ρ v true) (by omega)
            fun w hw => ?_
          by_cases hwk : w.val = k
          · have hwe : w = v := Fin.ext hwk; rw [hwe, assignSet_self]; rfl
          · rw [assignSet_ne ρ (fun heq => hwk (congrArg Fin.val heq))]; exact hdone w (by omega)
      · simp only [v, hnone, ↓reduceIte]
        refine completeDPLLLocal_valid cnf hunsat d (k + 1) ρ (by omega) fun w hw => ?_
        by_cases hwk : w.val = k
        · have hwe : w = v := Fin.ext hwk
          rw [hwe]
          cases hrv : ρ v with
          | none => exfalso; exact hnone (by rw [hrv]; rfl)
          | some _ => rfl
        · exact hdone w (by omega)

private theorem dpllToTreeRes_size_le_local {n : Nat} :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n), (dpllToTreeRes d ρ).size ≤ d.size
  | .falsified c, _ => by simp [dpllToTreeRes, TreeResTree.size, DPLLTree.size]
  | .branch v l r, ρ => by
      dsimp only [dpllToTreeRes, DPLLTree.size]
      have ihL := dpllToTreeRes_size_le_local l (assignSet ρ v false)
      have ihR := dpllToTreeRes_size_le_local r (assignSet ρ v true)
      split_ifs
      · omega
      · omega
      · simp only [TreeResTree.size]; omega

private theorem res1_of_unsat_small_local {m : Nat} (cnf : CNF m) (hunsat : cnf.Unsatisfiable) :
    ∃ π : ResKProof 1 cnf, π.symbolSize ≤ 10 * (2 ^ (m + 1) + cnfSize cnf + m + 2) ^ 2 := by
  let dTree : DPLLTree m := completeDPLLLocal cnf 0 (emptyAssign m)
  have hval : dTree.isValid cnf (emptyAssign m) = true :=
    completeDPLLLocal_valid cnf hunsat m 0 (emptyAssign m) (Nat.sub_zero m) fun _ hv => by cases hv
  let tRef : TreeResProof cnf := DPLLRefutation.toTreeRes ⟨dTree, hval⟩
  let δ : DAGResProof cnf := treeResToDAGRes tRef
  have hδ_sz : δ.size ≤ 2 ^ (m + 1) := by
    have h1eq : δ.size = tRef.tree.size := treeResToDAGSteps_length tRef.tree
    have h2 : tRef.tree.size ≤ dTree.size := dpllToTreeRes_size_le_local dTree (emptyAssign m)
    have h3 : dTree.size ≤ 2 ^ (m + 1) - 1 :=
      completeDPLLLocal_size_le cnf m 0 (emptyAssign m) (Nat.sub_zero m)
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega
  let pi1 : ResKProof 1 cnf := dagRes_to_res1_poly δ
  have hsz := dagRes_to_res1_poly_symbolSize δ
  let Z : Nat := 2 ^ (m + 1) + cnfSize cnf + m + 2
  have hZ1 : δ.size ≤ Z := by dsimp only [Z]; omega
  have hZ2 : 2 * cnfSize cnf + 8 * m + 2 ≤ 8 * Z := by dsimp only [Z]; omega
  have hprod : δ.size * (2 * cnfSize cnf + 8 * m + 2) ≤ Z * (8 * Z) := Nat.mul_le_mul hZ1 hZ2
  have h8sq : Z * (8 * Z) = 8 * Z ^ 2 := by
    rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have h1sq : 1 ≤ Z ^ 2 := by
    have hZpos : 1 ≤ Z := by dsimp only [Z]; omega
    rw [Nat.pow_two]; exact Nat.mul_le_mul hZpos hZpos
  refine ⟨pi1, ?_⟩
  change (dagRes_to_res1_poly δ).symbolSize ≤ 10 * Z ^ 2
  rw [h8sq] at hprod
  omega

/-- **Polynomial Simulation `Res(k) ≤_p R(c · log N)` (`rLogVar_p_simulates_resK`):**
For every `c ≥ 1` and constant `k`, `rLogVarSystem c` polynomially simulates `resKSystem k`. -/
theorem rLogVar_p_simulates_resK (c k : Nat) (hc : 1 ≤ c) :
    PSimulates (rLogVarSystem c) (resKSystem k) := by
  let N_sw : Nat := 2 ^ k
  let C_sim : Nat := 10 * (2 ^ (N_sw + 1)) ^ 2
  refine ⟨C_sim, 2, fun {n cnf} π => ?_⟩
  have hlog_ge_1 : 1 ≤ c * (ceilLog2 n + 2) := by
    have h1 : 1 ≤ ceilLog2 n + 2 := by omega
    exact Nat.mul_pos hc h1
  by_cases hbig : N_sw ≤ n
  · have hk_le : k ≤ c * (ceilLog2 n + 2) := by
      have h1 : k ≤ ceilLog2 n := by
        have hm := ceilLog2_mono (2 ^ k) n hbig
        rwa [ceilLog2_two_pow] at hm
      have h2 : ceilLog2 n ≤ ceilLog2 n + 2 := by omega
      have h3 : ceilLog2 n + 2 ≤ c * (ceilLog2 n + 2) := Nat.le_mul_of_pos_left _ hc
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    refine ⟨resK_embed_le hk_le π, ?_⟩
    change (resK_embed_le hk_le π).symbolSize ≤ _
    rw [(resK_embed_le_size hk_le π).2]
    let Z : Nat := (resKSystem k).size π + cnfSize cnf + n + 2
    have hZ : 1 ≤ Z := by dsimp only [Z]; omega
    have hZsq : Z ≤ Z ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right Z hZ
    have hCpos : 1 ≤ C_sim := by
      have h2pos : 0 < 2 ^ (N_sw + 1) := Nat.pow_pos (by decide)
      have hp : 1 ≤ (2 ^ (N_sw + 1)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_pos h2pos h2pos
      dsimp only [C_sim]; omega
    have hπ_le : π.symbolSize ≤ Z := by
      change π.symbolSize ≤ π.symbolSize + cnfSize cnf + n + 2
      omega
    exact Nat.le_trans hπ_le (Nat.le_trans hZsq (Nat.le_mul_of_pos_left _ hCpos))
  · have hlt : n < N_sw := Nat.lt_of_not_le hbig
    obtain ⟨pi1, hpi1⟩ := res1_of_unsat_small_local cnf (resK_sound π)
    refine ⟨resK_embed_le hlog_ge_1 pi1, ?_⟩
    change (resK_embed_le hlog_ge_1 pi1).symbolSize ≤ _
    rw [(resK_embed_le_size hlog_ge_1 pi1).2]
    let Z : Nat := (resKSystem k).size π + cnfSize cnf + n + 2
    have hpow_le : 2 ^ (n + 1) + 2 ≤ 2 ^ (N_sw + 1) := by
      have h1 : 2 ^ (n + 1) ≤ 2 ^ N_sw :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hN1 : 1 ≤ N_sw := Nat.one_le_two_pow
      have h2 : 2 ≤ 2 ^ N_sw := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ N_sw := Nat.pow_le_pow_right (by decide : 0 < 2) hN1
      have hmul : 2 ^ (N_sw + 1) = 2 ^ N_sw * 2 := Nat.pow_succ 2 N_sw
      omega
    have hZ_tight : 2 ^ (n + 1) + cnfSize cnf + n + 2 ≤ 2 ^ (N_sw + 1) * Z := by
      have h1 : 1 ≤ 2 ^ (N_sw + 1) := Nat.one_le_two_pow
      have hZ_ge_2 : 2 ≤ Z := by dsimp only [Z]; omega
      have hZ_sub : cnfSize cnf + n ≤ Z - 2 := by dsimp only [Z]; omega
      calc 2 ^ (n + 1) + cnfSize cnf + n + 2
          = (2 ^ (n + 1) + 2) + (cnfSize cnf + n) := by omega
        _ ≤ 2 ^ (N_sw + 1) + (Z - 2) := Nat.add_le_add hpow_le hZ_sub
        _ ≤ 2 ^ (N_sw + 1) + 2 ^ (N_sw + 1) * (Z - 2) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1) _
        _ = 2 ^ (N_sw + 1) * (1 + (Z - 2)) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ (N_sw + 1) * Z := Nat.mul_le_mul_left _ (by omega)
    have hsq := Nat.pow_le_pow_left hZ_tight 2
    rw [Nat.mul_pow] at hsq
    exact Nat.le_trans hpi1 (by
      calc 10 * (2 ^ (n + 1) + cnfSize cnf + n + 2) ^ 2
          ≤ 10 * ((2 ^ (N_sw + 1)) ^ 2 * Z ^ 2) := Nat.mul_le_mul_left 10 hsq
        _ = C_sim * Z ^ 2 := by dsimp only [C_sim]; rw [Nat.mul_assoc])

/-- **Polynomial Simulation `Res(k) ≤_p R(c · log S)` (`rLogSize_p_simulates_resK`):**
For every `c ≥ 1` and constant `k`, Krajíček's size-relative `rLogSizeSystem c` polynomially
simulates `resKSystem k` (with constant additive overhead `2 ^ k`). -/
theorem rLogSize_p_simulates_resK (c k : Nat) (hc : 1 ≤ c) :
    PSimulates (rLogSizeSystem c) (resKSystem k) := by
  refine ⟨2 ^ k + 1, 1, fun {n cnf} π => ?_⟩
  let r := resK_to_rLogSize π
  refine ⟨rLogSize_mono_c hc r.1, ?_⟩
  change r.1.symbolSize ≤ (2 ^ k + 1) * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  have hr := r.2
  have h2 : 1 ≤ π.symbolSize + cnfSize cnf + n + 2 := by omega
  have hmul : 2 ^ k ≤ 2 ^ k * (π.symbolSize + cnfSize cnf + n + 2) :=
    Nat.le_mul_of_pos_right _ h2
  have hadd : (2 ^ k + 1) * (π.symbolSize + cnfSize cnf + n + 2) =
      2 ^ k * (π.symbolSize + cnfSize cnf + n + 2) + (π.symbolSize + cnfSize cnf + n + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Polynomial Simulation `DAGRes ≤_p R(c · log N)` (`rLogVar_p_simulates_dagRes`).** -/
theorem rLogVar_p_simulates_dagRes (c : Nat) (hc : 1 ≤ c) :
    PSimulates (rLogVarSystem c) dagResSystem :=
  PSimulates.trans (rLogVar_p_simulates_resK c 1 hc) res1_p_equiv_dagRes.1

/-- **Polynomial Simulation `DAGRes ≤_p R(c · log S)` (`rLogSize_p_simulates_dagRes`).** -/
theorem rLogSize_p_simulates_dagRes (c : Nat) (hc : 1 ≤ c) :
    PSimulates (rLogSizeSystem c) dagResSystem :=
  PSimulates.trans (rLogSize_p_simulates_resK c 1 hc) res1_p_equiv_dagRes.1

/-- **Polynomial Simulation `R(c · log N) ≤_p R(c · (log N)^d)` for `d ≥ 1`.** -/
theorem rPolylogVar_p_simulates_rLogVar (c d : Nat) (hd : 1 ≤ d) :
    PSimulates (rPolylogVarSystem c d) (rLogVarSystem c) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  let π0 : RLogVarProof c cnf := π
  refine ⟨rLogVar_to_rPolylogVar hd π0, ?_⟩
  change (rLogVar_to_rPolylogVar hd π0).symbolSize ≤ 1 * (π0.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [rLogVar_to_rPolylogVar_size hd π0, Nat.one_mul, Nat.pow_one]
  omega

/-- **Uniform Depth-`d` `AC⁰`-Frege `p`-Simulates Size-Relative `R(log)` (`d ≥ 1`):**
Every `RLogSizeProof c cnf` compiles to a depth-`d` `AC⁰`-Frege refutation of size at most
`200 * (π.symbolSize + cnfSize cnf + 2) ^ 4` uniformly in `c` and `π.width`. -/
theorem ac0Frege_p_simulates_rLogSize (c d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (rLogSizeSystem c) := by
  refine ⟨200, 4, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege hd π.proof
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left
      (show π.symbolSize + cnfSize cnf + 2 ≤ π.symbolSize + cnfSize cnf + n + 2 by omega) 4)

/-- **Uniform Depth-`d` `AC⁰`-Frege `p`-Simulates Variable-Relative `R(c · log N)` (`d ≥ 1`).** -/
theorem ac0Frege_p_simulates_rLogVar (c d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (rLogVarSystem c) := by
  refine ⟨200, 4, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege hd π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left
      (show π.symbolSize + cnfSize cnf + 2 ≤ π.symbolSize + cnfSize cnf + n + 2 by omega) 4)

/-- **Uniform Depth-`d` `AC⁰`-Frege `p`-Simulates Variable-Relative `R(c · (log N)^e)` (`d ≥ 1`).** -/
theorem ac0Frege_p_simulates_rPolylogVar (c e d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (rPolylogVarSystem c e) := by
  refine ⟨200, 4, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege hd π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left
      (show π.symbolSize + cnfSize cnf + 2 ≤ π.symbolSize + cnfSize cnf + n + 2 by omega) 4)

/-! ## Section 2: Full Family of Weak Pigeonhole Principles `WPHP^m_n` & Exact Semantics -/

/-- Strict pigeonhole CNF `PHP^{n+1}_n` (`m = n + 1` pigeons, `n` holes). -/
abbrev strictPhpCNF (n : Nat) : CNF ((n + 1) * n) :=
  wphpCNF (n + 1) n

/-- Linear weak pigeonhole CNF `WPHP^{2n}_n` (`m = 2 * n` pigeons, `n` holes). -/
abbrev doubleWphpCNF (n : Nat) : CNF (2 * n * n) :=
  wphpCNF (2 * n) n

/-- Quadratic weak pigeonhole CNF `WPHP^{n²}_n` (`m = n * n` pigeons, `n` holes). -/
abbrev squareWphpCNF (n : Nat) : CNF (n * n * n) :=
  wphpCNF (n * n) n

/-- Sub-exponential / exponential-pigeon weak pigeonhole CNF `WPHP^{2^{⌊n^{1/r}⌋}}_n`
(`m = 2 ^ natRoot r n` pigeons, `n` holes). -/
abbrev expRootWphpCNF (r n : Nat) : CNF (2 ^ natRoot r n * n) :=
  wphpCNF (2 ^ natRoot r n) n

/-- Surjectivity (onto) clause for hole `j : Fin n`: `⋁_{i < m} x_{i, j}`. -/
def ontoHoleClause (m n : Nat) (j : Fin n) : Clause (m * n) :=
  (List.finRange m).map fun i => ⟨wphpVar m n i j, true⟩

/-- All surjectivity (onto) clauses across holes `j : Fin n`. -/
def ontoHoleClauses (m n : Nat) : CNF (m * n) :=
  (List.finRange n).map (ontoHoleClause m n)

/-- Onto weak pigeonhole CNF `OntoWPHP^m_n`: totality + hole-injectivity + hole-surjectivity. -/
def ontoWphpCNF (m n : Nat) : CNF (m * n) :=
  wphpCNF m n ++ ontoHoleClauses m n

/-- Bijective (functional + onto) weak pigeonhole CNF `BijWPHP^m_n`:
totality + hole-injectivity + pigeon-functionality + hole-surjectivity. -/
def bijWphpCNF (m n : Nat) : CNF (m * n) :=
  fwphpCNF m n ++ ontoHoleClauses m n

/-- Exact membership of every `ontoHoleClause m n j` in `ontoHoleClauses m n`. -/
theorem ontoHoleClause_mem {m n : Nat} (j : Fin n) :
    ontoHoleClause m n j ∈ ontoHoleClauses m n :=
  List.mem_map_of_mem (List.mem_finRange j)

/-- Exact semantic evaluation of `ontoHoleClause m n j`. -/
theorem ontoHoleClause_eval_iff {m n : Nat} (j : Fin n) (a : Assignment (m * n)) :
    (ontoHoleClause m n j).eval a = true ↔ ∃ i : Fin m, a (wphpVar m n i j) = true := by
  simp only [ontoHoleClause, Clause.eval, List.any_map, List.any_eq_true, Function.comp_def,
    Lit.eval, List.mem_finRange, true_and, beq_iff_eq]

/-- Exact semantic evaluation of `wphpTotalityClause m n i`. -/
theorem wphpTotalityClause_eval_iff {m n : Nat} (i : Fin m) (a : Assignment (m * n)) :
    (wphpTotalityClause m n i).eval a = true ↔ ∃ j : Fin n, a (wphpVar m n i j) = true := by
  simp only [wphpTotalityClause, PNP.ParallelKtAndWeakProofBarrier.weakPhpTotalityClause,
    Clause.eval, List.any_map, List.any_eq_true, Function.comp_def, Lit.eval, List.mem_finRange,
    true_and, wphpVar, beq_iff_eq]

/-- Exact semantic evaluation of `wphpInjectivityClause m n i₁ i₂ j`. -/
theorem wphpInjectivityClause_eval_iff {m n : Nat} (i₁ i₂ : Fin m) (j : Fin n)
    (a : Assignment (m * n)) :
    (wphpInjectivityClause m n i₁ i₂ j).eval a = true ↔
      a (wphpVar m n i₁ j) = false ∨ a (wphpVar m n i₂ j) = false := by
  simp only [wphpInjectivityClause, PNP.ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
    Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Lit.eval,
    beq_iff_eq, wphpVar]

/-- Exact semantic evaluation of `fwphpFunctionalityClause m n i j₁ j₂`. -/
theorem fwphpFunctionalityClause_eval_iff {m n : Nat} (i : Fin m) (j₁ j₂ : Fin n)
    (a : Assignment (m * n)) :
    (fwphpFunctionalityClause m n i j₁ j₂).eval a = true ↔
      a (wphpVar m n i j₁) = false ∨ a (wphpVar m n i j₂) = false := by
  simp only [fwphpFunctionalityClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Lit.eval, beq_iff_eq]

/-- Canonical diagonal partial-identity assignment `x_{i, j} := decide (i.val = j.val)`. -/
def diagWphpAssign (m n : Nat) : Assignment (m * n) :=
  fun v =>
    if hn : 0 < n then
      decide ((decodeWphpPigeon hn v).val = (decodeWphpHole hn v).val)
    else false

/-- Evaluation of `diagWphpAssign` at `wphpVar m n i j`. -/
theorem diagWphpAssign_wphpVar {m n : Nat} (i : Fin m) (j : Fin n) :
    diagWphpAssign m n (wphpVar m n i j) = decide (i.val = j.val) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  simp only [diagWphpAssign, hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]

/-- When `m ≤ n`, `diagWphpAssign m n` satisfies `fwphpCNF m n` (and hence `wphpCNF m n`). -/
theorem diagWphpAssign_sat_fwphpCNF {m n : Nat} (hmn : m ≤ n) :
    (fwphpCNF m n).eval (diagWphpAssign m n) = true := by
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
  · rw [wphpTotalityClause_eval_iff]
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, by rw [diagWphpAssign_wphpVar]; simp⟩
  · rw [wphpInjectivityClause_eval_iff, diagWphpAssign_wphpVar, diagWphpAssign_wphpVar]
    by_cases h1 : i₁.val = j.val
    · right; exact decide_eq_false (by omega)
    · left; exact decide_eq_false h1
  · rw [fwphpFunctionalityClause_eval_iff, diagWphpAssign_wphpVar, diagWphpAssign_wphpVar]
    by_cases h1 : i.val = j₁.val
    · right; exact decide_eq_false (by omega)
    · left; exact decide_eq_false h1

/-- When `m ≤ n`, `diagWphpAssign m n` satisfies `wphpCNF m n`. -/
theorem diagWphpAssign_sat_wphpCNF {m n : Nat} (hmn : m ≤ n) :
    (wphpCNF m n).eval (diagWphpAssign m n) = true := by
  have h := (CNF.eval_eq_true_iff _ _).mp (diagWphpAssign_sat_fwphpCNF hmn)
  exact (CNF.eval_eq_true_iff _ _).mpr fun c hc => h c (mem_fwphpCNF_of_mem_wphpCNF hc)

/-- **Exact Satisfiability Characterization of `wphpCNF m n` (`wphpCNF_sat_iff`):**
`wphpCNF m n` is satisfiable if and only if `m ≤ n`. -/
theorem wphpCNF_sat_iff (m n : Nat) :
    (∃ a : Assignment (m * n), (wphpCNF m n).eval a = true) ↔ m ≤ n := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hlt
    have hgt : n + 1 ≤ m := by omega
    have hu := wphpSurplusCNF_unsat m n hgt a
    change (wphpCNF m n).eval a = false at hu
    rw [ha] at hu
    cases hu
  · exact fun hmn => ⟨diagWphpAssign m n, diagWphpAssign_sat_wphpCNF hmn⟩

/-- **Exact Satisfiability Characterization of `fwphpCNF m n` (`fwphpCNF_sat_iff`):**
`fwphpCNF m n` is satisfiable if and only if `m ≤ n`. -/
theorem fwphpCNF_sat_iff (m n : Nat) :
    (∃ a : Assignment (m * n), (fwphpCNF m n).eval a = true) ↔ m ≤ n := by
  constructor
  · rintro ⟨a, ha⟩
    have hw : (wphpCNF m n).eval a = true := by
      have hall := (CNF.eval_eq_true_iff _ _).mp ha
      exact (CNF.eval_eq_true_iff _ _).mpr fun c hc => hall c (mem_fwphpCNF_of_mem_wphpCNF hc)
    exact (wphpCNF_sat_iff m n).mp ⟨a, hw⟩
  · exact fun hmn => ⟨diagWphpAssign m n, diagWphpAssign_sat_fwphpCNF hmn⟩

/-- Constructive assignment thinning: for each pigeon `i : Fin m`, keep only the smallest hole
`j : Fin n` with `a (wphpVar m n i j) = true` (turning any relational `WPHP` model into a
functional `FWPHP` model). -/
def thinToFuncAssign {m n : Nat} (a : Assignment (m * n)) : Assignment (m * n) :=
  fun v =>
    if hn : 0 < n then
      let i := decodeWphpPigeon hn v
      let j := decodeWphpHole hn v
      match (List.finRange n).find? (fun j' => a (wphpVar m n i j')) with
      | some j₀ => decide (j = j₀)
      | none => false
    else false

/-- Evaluation of `thinToFuncAssign a` at `wphpVar m n i j`. -/
theorem thinToFuncAssign_wphpVar {m n : Nat} (a : Assignment (m * n)) (i : Fin m) (j : Fin n) :
    thinToFuncAssign a (wphpVar m n i j) =
      match (List.finRange n).find? (fun j' => a (wphpVar m n i j')) with
      | some j₀ => decide (j = j₀)
      | none => false := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  simp only [thinToFuncAssign, hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]

/-- Every `true` entry of `thinToFuncAssign a` was already `true` in `a`. -/
theorem thinToFuncAssign_implies_orig {m n : Nat} (a : Assignment (m * n)) (i : Fin m) (j : Fin n)
    (h : thinToFuncAssign a (wphpVar m n i j) = true) : a (wphpVar m n i j) = true := by
  rw [thinToFuncAssign_wphpVar] at h
  cases hf : (List.finRange n).find? (fun j' => a (wphpVar m n i j')) with
  | none => rw [hf] at h; cases h
  | some j₀ =>
      rw [hf] at h
      have hjeq : j = j₀ := of_decide_eq_true h
      subst hjeq
      exact List.find?_some (p := fun j' => a (wphpVar m n i j')) hf

/-- **Constructive Thinning Preservation (`thinToFuncAssign_sat_fwphpCNF`):**
Every satisfying assignment `a` of `wphpCNF m n` thins directly to a satisfying assignment
`thinToFuncAssign a` of `fwphpCNF m n`. -/
theorem thinToFuncAssign_sat_fwphpCNF {m n : Nat} {a : Assignment (m * n)}
    (ha : (wphpCNF m n).eval a = true) : (fwphpCNF m n).eval (thinToFuncAssign a) = true := by
  have hall := (CNF.eval_eq_true_iff _ _).mp ha
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
  · rw [wphpTotalityClause_eval_iff]
    have ht := (wphpTotalityClause_eval_iff i a).mp (hall _ (wphpTotalityClause_mem i))
    obtain ⟨j, hj⟩ := ht
    cases hf : (List.finRange n).find? (fun j' => a (wphpVar m n i j')) with
    | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hf j (List.mem_finRange j)
        exact hfalse hj
    | some j₀ =>
        exact ⟨j₀, by rw [thinToFuncAssign_wphpVar, hf]; simp⟩
  · rw [wphpInjectivityClause_eval_iff]
    have hinj := (wphpInjectivityClause_eval_iff i₁ i₂ j a).mp
      (hall _ (wphpInjectivityClause_mem hlt j))
    rcases hinj with h1 | h2
    · left
      cases ht : thinToFuncAssign a (wphpVar m n i₁ j) with
      | false => rfl
      | true =>
          have := thinToFuncAssign_implies_orig a i₁ j ht
          rw [this] at h1; cases h1
    · right
      cases ht : thinToFuncAssign a (wphpVar m n i₂ j) with
      | false => rfl
      | true =>
          have := thinToFuncAssign_implies_orig a i₂ j ht
          rw [this] at h2; cases h2
  · rw [fwphpFunctionalityClause_eval_iff, thinToFuncAssign_wphpVar, thinToFuncAssign_wphpVar]
    cases hf : (List.finRange n).find? (fun j' => a (wphpVar m n i j')) with
    | none => exact Or.inl rfl
    | some j₀ =>
        by_cases h1 : j₁ = j₀
        · right; subst h1; exact decide_eq_false (fun h2 => by subst h2; exact Nat.lt_irrefl _ hlt)
        · left; exact decide_eq_false h1

/-- **Exact Equisatisfiability `WPHP^m_n ≡_sat FWPHP^m_n` (`wphp_equisat_fwphp`).** -/
theorem wphp_equisat_fwphp (m n : Nat) :
    (∃ a : Assignment (m * n), (wphpCNF m n).eval a = true) ↔
      (∃ a : Assignment (m * n), (fwphpCNF m n).eval a = true) :=
  ⟨fun ⟨a, ha⟩ => ⟨thinToFuncAssign a, thinToFuncAssign_sat_fwphpCNF ha⟩,
   fun ⟨a, ha⟩ => ⟨a, (CNF.eval_eq_true_iff _ _).mpr fun c hc =>
     (CNF.eval_eq_true_iff _ _).mp ha c (mem_fwphpCNF_of_mem_wphpCNF hc)⟩⟩

/-- Canonical onto relational assignment when `1 ≤ m ≤ n`: pigeon `i` gets hole `i`, and pigeon `0`
additionally covers every extra hole `j ≥ m`. -/
def ontoWphpAssign (m n : Nat) : Assignment (m * n) :=
  fun v =>
    if hn : 0 < n then
      let i := decodeWphpPigeon hn v
      let j := decodeWphpHole hn v
      decide (i.val = j.val) || decide (i.val = 0 ∧ m ≤ j.val)
    else false

/-- Evaluation of `ontoWphpAssign` at `wphpVar m n i j`. -/
theorem ontoWphpAssign_wphpVar {m n : Nat} (i : Fin m) (j : Fin n) :
    ontoWphpAssign m n (wphpVar m n i j) =
      (decide (i.val = j.val) || decide (i.val = 0 ∧ m ≤ j.val)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  simp only [ontoWphpAssign, hn, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]

/-- **Exact Satisfiability Characterization of `ontoWphpCNF m n` (`ontoWphpCNF_sat_iff`):**
Relational `ontoWphpCNF m n` is satisfiable iff `(m = 0 ∧ n = 0) ∨ (1 ≤ m ∧ m ≤ n)`. -/
theorem ontoWphpCNF_sat_iff (m n : Nat) :
    (∃ a : Assignment (m * n), (ontoWphpCNF m n).eval a = true) ↔
      (m = 0 ∧ n = 0) ∨ (1 ≤ m ∧ m ≤ n) := by
  constructor
  · rintro ⟨a, ha⟩
    have hall := (CNF.eval_eq_true_iff _ _).mp ha
    have hw : (wphpCNF m n).eval a = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc => hall c (List.mem_append_left _ hc)
    have hmn : m ≤ n := (wphpCNF_sat_iff m n).mp ⟨a, hw⟩
    cases m with
    | zero =>
        left
        refine ⟨rfl, ?_⟩
        cases n with
        | zero => rfl
        | succ n' =>
            exfalso
            have ho := (ontoHoleClause_eval_iff ⟨0, Nat.succ_pos n'⟩ a).mp
              (hall _ (List.mem_append_right _ (ontoHoleClause_mem ⟨0, Nat.succ_pos n'⟩)))
            obtain ⟨i, _⟩ := ho
            exact Fin.elim0 i
    | succ m' => exact Or.inr ⟨Nat.succ_pos m', hmn⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hm1, hmn⟩)
    · exact ⟨fun v => Fin.elim0 v, by simp [ontoWphpCNF, wphpCNF, wphpSurplusCNF,
        PNP.ParallelKtAndWeakProofBarrier.weakPhpCNF, ontoHoleClauses, CNF.eval]⟩
    · refine ⟨ontoWphpAssign m n, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hw | ho
      · dsimp only [wphpCNF, wphpSurplusCNF, PNP.ParallelKtAndWeakProofBarrier.weakPhpCNF] at hw
        rcases List.mem_append.mp hw with ht | hi
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          change (wphpTotalityClause m n i).eval (ontoWphpAssign m n) = true
          rw [wphpTotalityClause_eval_iff]
          exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, by
            rw [ontoWphpAssign_wphpVar]; simp⟩
        · obtain ⟨i₁, _, h₁⟩ := List.mem_flatMap.mp hi
          obtain ⟨i₂, hi₂, h₂⟩ := List.mem_flatMap.mp h₁
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
          have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
          change (wphpInjectivityClause m n i₁ i₂ j).eval (ontoWphpAssign m n) = true
          rw [wphpInjectivityClause_eval_iff, ontoWphpAssign_wphpVar, ontoWphpAssign_wphpVar]
          by_cases h1 : i₁.val = j.val ∨ (i₁.val = 0 ∧ m ≤ j.val)
          · right
            have hne2 : i₂.val ≠ j.val := by
              rcases h1 with h1 | ⟨_, hmle⟩
              · omega
              · have := i₂.isLt; omega
            have hnz2 : i₂.val ≠ 0 := by omega
            simp [hne2, hnz2]
          · left
            have hne1 : i₁.val ≠ j.val := fun h => h1 (Or.inl h)
            have hnot : ¬(i₁.val = 0 ∧ m ≤ j.val) := fun h => h1 (Or.inr h)
            simp [hne1, hnot]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
        rw [ontoHoleClause_eval_iff]
        by_cases hj : j.val < m
        · exact ⟨⟨j.val, hj⟩, by rw [ontoWphpAssign_wphpVar]; simp⟩
        · exact ⟨⟨0, hm1⟩, by rw [ontoWphpAssign_wphpVar]; simp [Nat.le_of_not_lt hj]⟩

private theorem func_onto_implies_holes_le_pigeons {m n : Nat} (a : Assignment (m * n))
    (hbij : (bijWphpCNF m n).eval a = true) : n ≤ m := by
  have hall := (CNF.eval_eq_true_iff _ _).mp hbij
  have hpick_ex : ∀ j : Fin n, ∃ i : Fin m,
      (List.finRange m).find? (fun i' => a (wphpVar m n i' j)) = some i := by
    intro j
    cases hf : (List.finRange m).find? (fun i' => a (wphpVar m n i' j)) with
    | some i => exact ⟨i, rfl⟩
    | none =>
        exfalso
        have ho := (ontoHoleClause_eval_iff j a).mp
          (hall _ (List.mem_append_right _ (ontoHoleClause_mem j)))
        obtain ⟨i, hi⟩ := ho
        exact List.find?_eq_none.mp hf i (List.mem_finRange i) hi
  let pick : Fin n → Fin m := fun j =>
    match hf : (List.finRange m).find? (fun i' => a (wphpVar m n i' j)) with
    | some i => i
    | none =>
        False.elim (by
          obtain ⟨i, hi⟩ := hpick_ex j
          rw [hf] at hi
          cases hi)
  have hpick_true : ∀ j : Fin n, a (wphpVar m n (pick j) j) = true := by
    intro j
    dsimp only [pick]
    split
    next i hf => exact List.find?_some (p := fun i' => a (wphpVar m n i' j)) hf
    next hf =>
      obtain ⟨i, hi⟩ := hpick_ex j
      rw [hf] at hi
      cases hi
  have hinj : Function.Injective pick := by
    intro j₁ j₂ hpeq
    by_contra hne
    have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val :=
      Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hf := (fwphpFunctionalityClause_eval_iff (pick j₁) j₁ j₂ a).mp
        (hall _ (List.mem_append_left _ (fwphpFunctionalityClause_mem (pick j₁) hlt)))
      have ht1 := hpick_true j₁
      have ht2 : a (wphpVar m n (pick j₁) j₂) = true := hpeq ▸ hpick_true j₂
      rcases hf with h1 | h2 <;> simp_all
    · have hf := (fwphpFunctionalityClause_eval_iff (pick j₂) j₂ j₁ a).mp
        (hall _ (List.mem_append_left _ (fwphpFunctionalityClause_mem (pick j₂) hlt)))
      have ht2 := hpick_true j₂
      have ht1 : a (wphpVar m n (pick j₂) j₁) = true := hpeq.symm ▸ hpick_true j₁
      rcases hf with h2 | h1 <;> simp_all
  have hcard := Fintype.card_le_of_injective pick hinj
  simpa only [Fintype.card_fin] using hcard

/-- **Exact Satisfiability Characterization of `bijWphpCNF m n` (`bijWphpCNF_sat_iff`):**
Bijective (functional + onto) weak pigeonhole `bijWphpCNF m n` is satisfiable if and only if
`m = n`. -/
theorem bijWphpCNF_sat_iff (m n : Nat) :
    (∃ a : Assignment (m * n), (bijWphpCNF m n).eval a = true) ↔ m = n := by
  constructor
  · rintro ⟨a, ha⟩
    have hall := (CNF.eval_eq_true_iff _ _).mp ha
    have hfw : (fwphpCNF m n).eval a = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc => hall c (List.mem_append_left _ hc)
    have hle1 : m ≤ n := (fwphpCNF_sat_iff m n).mp ⟨a, hfw⟩
    have hle2 : n ≤ m := func_onto_implies_holes_le_pigeons a ha
    omega
  · rintro rfl
    refine ⟨diagWphpAssign m m, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hfw | ho
    · exact (CNF.eval_eq_true_iff _ _).mp (diagWphpAssign_sat_fwphpCNF (Nat.le_refl m)) c hfw
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
      rw [ontoHoleClause_eval_iff]
      exact ⟨j, by rw [diagWphpAssign_wphpVar]; simp⟩

/-- Unsatisfiability of all four `WPHP` variants whenever `n + 1 ≤ m`. -/
theorem all_wphp_variants_unsat (m n : Nat) (hm : n + 1 ≤ m) :
    (wphpCNF m n).Unsatisfiable ∧ (fwphpCNF m n).Unsatisfiable ∧
    (ontoWphpCNF m n).Unsatisfiable ∧ (bijWphpCNF m n).Unsatisfiable := by
  have hw : (wphpCNF m n).Unsatisfiable := wphpSurplusCNF_unsat m n hm
  have hfw : (fwphpCNF m n).Unsatisfiable := fwphpCNF_unsat m n hm
  have ho : (ontoWphpCNF m n).Unsatisfiable := by
    intro a
    cases h : (ontoWphpCNF m n).eval a with
    | false => rfl
    | true =>
        exfalso
        have hsat := (ontoWphpCNF_sat_iff m n).mp ⟨a, h⟩
        omega
  have hb : (bijWphpCNF m n).Unsatisfiable := by
    intro a
    cases h : (bijWphpCNF m n).eval a with
    | false => rfl
    | true =>
        exfalso
        have hsat := (bijWphpCNF_sat_iff m n).mp ⟨a, h⟩
        omega
  exact ⟨hw, hfw, ho, hb⟩

/-! ## Section 3: Constructive Proof Reductions Across the `WPHP` Lattice -/

/-- Monotonicity of `ResKStep.isValid` in the axiom CNF. -/
theorem resKStep_isValid_mono_cnf {k N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G)
    (prev : List (ResKDNF N)) (s : ResKStep N) (hv : s.isValid k F prev = true) :
    s.isValid k G prev = true := by
  cases s with
  | axiomClause c =>
      simp only [ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hv.1, hFG c hv.2⟩
  | weaken _ _ => exact hv
  | andIntro _ _ _ _ _ _ => exact hv
  | cut _ _ _ _ => exact hv

/-- Monotonicity of `resKStepsValid` in the axiom CNF. -/
theorem resKStepsValid_mono_cnf {k N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) :
    ∀ (steps : List (ResKStep N)) (prev : List (ResKDNF N)),
      resKStepsValid k F prev steps = true → resKStepsValid k G prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, h => by
      simp only [resKStepsValid, Bool.and_eq_true] at h ⊢
      exact ⟨resKStep_isValid_mono_cnf hFG prev s h.1,
        resKStepsValid_mono_cnf hFG ss (prev ++ [s.dnf]) h.2⟩

/-- **Size-preserving `Res(k)` sub-CNF lifting (`resKOfSubCNF`):**
Re-reads any `ResKProof k F` as a `ResKProof k G` whenever `F ⊆ G`, preserving `lineCount` and
`symbolSize` identically. -/
def resKOfSubCNF {k N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) (π : ResKProof k F) :
    ResKProof k G where
  steps := π.steps
  valid := resKStepsValid_mono_cnf hFG π.steps [] π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `resKOfSubCNF` preserves `lineCount` and `symbolSize` identically. -/
theorem resKOfSubCNF_size {k N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) (π : ResKProof k F) :
    (resKOfSubCNF hFG π).lineCount = π.lineCount ∧
      (resKOfSubCNF hFG π).symbolSize = π.symbolSize :=
  ⟨rfl, rfl⟩

/-- Size-preserving `RLogSizeProof` sub-CNF lifting (`rLogSizeOfSubCNF`). -/
def rLogSizeOfSubCNF {c N : Nat} {F G : CNF N} (hFG : ∀ cl ∈ F, cl ∈ G) (π : RLogSizeProof c F) :
    RLogSizeProof c G where
  width := π.width
  proof := resKOfSubCNF hFG π.proof
  width_le := π.width_le

/-- `rLogSizeOfSubCNF` preserves `symbolSize` identically. -/
theorem rLogSizeOfSubCNF_size {c N : Nat} {F G : CNF N} (hFG : ∀ cl ∈ F, cl ∈ G)
    (π : RLogSizeProof c F) : (rLogSizeOfSubCNF hFG π).symbolSize = π.symbolSize :=
  rfl

/-- CNF inclusion diamond: `wphpCNF ⊆ fwphpCNF ⊆ bijWphpCNF` and
`wphpCNF ⊆ ontoWphpCNF ⊆ bijWphpCNF`. -/
theorem wphp_variant_subset_diamond (m n : Nat) :
    (∀ c ∈ wphpCNF m n, c ∈ fwphpCNF m n) ∧
    (∀ c ∈ wphpCNF m n, c ∈ ontoWphpCNF m n) ∧
    (∀ c ∈ fwphpCNF m n, c ∈ bijWphpCNF m n) ∧
    (∀ c ∈ ontoWphpCNF m n, c ∈ bijWphpCNF m n) := by
  refine ⟨fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc,
    fun _ hc => List.mem_append_left _ hc,
    fun _ hc => List.mem_append_left _ hc,
    fun _ hc => ?_⟩
  rcases List.mem_append.mp hc with hw | ho
  · exact List.mem_append_left _ (mem_fwphpCNF_of_mem_wphpCNF hw)
  · exact List.mem_append_right _ ho

/-- **Exact `Res(k)` reduction diamond across all four `WPHP` variants (`resK_wphp_variant_diamond`):**
Any `Res(k)` refutation of `wphpCNF m n` yields identical-size `Res(k)` refutations of
`fwphpCNF m n`, `ontoWphpCNF m n`, and `bijWphpCNF m n` (and similarly from `fwphp` or `ontoWphp`
to `bijWphp`). -/
theorem resK_wphp_variant_diamond {k m n : Nat} (π : ResKProof k (wphpCNF m n)) :
    (∃ ρ₁ : ResKProof k (fwphpCNF m n), ρ₁.symbolSize = π.symbolSize) ∧
    (∃ ρ₂ : ResKProof k (ontoWphpCNF m n), ρ₂.symbolSize = π.symbolSize) ∧
    (∃ ρ₃ : ResKProof k (bijWphpCNF m n), ρ₃.symbolSize = π.symbolSize) := by
  have hd := wphp_variant_subset_diamond m n
  exact ⟨⟨resKOfSubCNF hd.1 π, rfl⟩,
    ⟨resKOfSubCNF hd.2.1 π, rfl⟩,
    ⟨resKOfSubCNF (fun c hc => hd.2.2.1 c (hd.1 c hc)) π, rfl⟩⟩

/-- **Exact `RLogSizeProof` reduction diamond across all four `WPHP` variants.** -/
theorem rLogSize_wphp_variant_diamond {c m n : Nat} (π : RLogSizeProof c (wphpCNF m n)) :
    (∃ ρ₁ : RLogSizeProof c (fwphpCNF m n), ρ₁.symbolSize = π.symbolSize) ∧
    (∃ ρ₂ : RLogSizeProof c (ontoWphpCNF m n), ρ₂.symbolSize = π.symbolSize) ∧
    (∃ ρ₃ : RLogSizeProof c (bijWphpCNF m n), ρ₃.symbolSize = π.symbolSize) := by
  have hd := wphp_variant_subset_diamond m n
  exact ⟨⟨rLogSizeOfSubCNF hd.1 π, rfl⟩,
    ⟨rLogSizeOfSubCNF hd.2.1 π, rfl⟩,
    ⟨rLogSizeOfSubCNF (fun cl hcl => hd.2.2.1 cl (hd.1 cl hcl)) π, rfl⟩⟩

/-- Monotonicity of `fwphpCNF` under pigeon embedding `m₁ ≤ m₂`. -/
theorem mapClauseVar_mem_fwphpCNF {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    {c : Clause (m₁ * n)} (hc : c ∈ fwphpCNF m₁ n) :
    mapClauseVar (wphpEmbedVar hm) c ∈ fwphpCNF m₂ n := by
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
  · exact mem_fwphpCNF_of_mem_wphpCNF (mapClauseVar_mem_wphpSurplusCNF hm (wphpTotalityClause_mem i))
  · exact mem_fwphpCNF_of_mem_wphpCNF
      (mapClauseVar_mem_wphpSurplusCNF hm (wphpInjectivityClause_mem hlt j))
  · have heq : mapClauseVar (wphpEmbedVar hm) (fwphpFunctionalityClause m₁ n i j₁ j₂) =
        fwphpFunctionalityClause m₂ n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j₁ j₂ := rfl
    rw [heq]
    exact fwphpFunctionalityClause_mem _ hlt

/-- **Pigeon-count monotonicity for `Res(k)` on `fwphpCNF` (`resKProof_fwphp_mono`):**
Lifts any `ResKProof k (fwphpCNF m₁ n)` to `fwphpCNF m₂ n` (`m₁ ≤ m₂`) with identical symbol size. -/
theorem resKProof_fwphp_mono {k m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    (π : ResKProof k (fwphpCNF m₁ n)) :
    ∃ π' : ResKProof k (fwphpCNF m₂ n), π'.symbolSize = π.symbolSize :=
  ⟨mapResKProofVar (wphpEmbedVar hm) (fun _ hc => mapClauseVar_mem_fwphpCNF hm hc) π,
    mapResKProofVar_symbolSize _ _ π⟩

/-- **Pigeon-count monotonicity for `RLogSizeProof` on `wphpCNF` (`rLogSize_wphp_mono`).** -/
theorem rLogSize_wphp_mono {c m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    (π : RLogSizeProof c (wphpCNF m₁ n)) :
    ∃ π' : RLogSizeProof c (wphpCNF m₂ n), π'.symbolSize = π.symbolSize := by
  obtain ⟨ρ, hρ⟩ := resKProof_wphp_mono hm π.proof
  exact ⟨⟨π.width, ρ, hρ ▸ π.width_le⟩, hρ⟩

/-- **Pigeon-count monotonicity for `RLogVarProof` on `wphpCNF` (`rLogVar_wphp_mono`).** -/
theorem rLogVar_wphp_mono {c m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    (π : RLogVarProof c (wphpCNF m₁ n)) :
    ∃ π' : RLogVarProof c (wphpCNF m₂ n), π'.symbolSize = π.symbolSize := by
  obtain ⟨ρ, hρ⟩ := resKProof_wphp_mono hm π
  have hlog : ceilLog2 (m₁ * n) ≤ ceilLog2 (m₂ * n) :=
    ceilLog2_mono (m₁ * n) (m₂ * n) (Nat.mul_le_mul_right n hm)
  have hle : c * (ceilLog2 (m₁ * n) + 2) ≤ c * (ceilLog2 (m₂ * n) + 2) :=
    Nat.mul_le_mul_left c (by omega)
  exact ⟨resK_embed_le hle ρ, (resK_embed_le_size hle ρ).2.trans hρ⟩

/-- **Surplus-Regime Monotone Chain (`strictPhpCNF → doubleWphpCNF → squareWphpCNF → expRootWphpCNF`):**
For `n ≥ 2` and `n * n ≤ 2 ^ natRoot r n`, `Res(k)` and `RLogSizeProof` refutations transfer
monotonically rightward along `n + 1 ≤ 2 * n ≤ n * n ≤ 2 ^ natRoot r n` with identical symbol
size. -/
theorem resK_wphp_regime_chain {k r n : Nat} (hn : 2 ≤ n) (hexp : n * n ≤ 2 ^ natRoot r n) :
    (∀ π : ResKProof k (strictPhpCNF n),
      ∃ π' : ResKProof k (doubleWphpCNF n), π'.symbolSize = π.symbolSize) ∧
    (∀ π : ResKProof k (doubleWphpCNF n),
      ∃ π' : ResKProof k (squareWphpCNF n), π'.symbolSize = π.symbolSize) ∧
    (∀ π : ResKProof k (squareWphpCNF n),
      ∃ π' : ResKProof k (expRootWphpCNF r n), π'.symbolSize = π.symbolSize) :=
  ⟨fun π => resKProof_wphp_mono (by omega) π,
   fun π => resKProof_wphp_mono (by nlinarith) π,
   fun π => resKProof_wphp_mono hexp π⟩

/-- Hole-contraction assignment embedding: pad an assignment on `m * n₁` variables to `m * n₂`
variables (`n₁ ≤ n₂`) by setting all extra hole variables `j ≥ n₁` to `false`. -/
def holeLiftAssign {m n₁ n₂ : Nat} (_hn : n₁ ≤ n₂) (a : Assignment (m * n₁)) :
    Assignment (m * n₂) :=
  fun v =>
    if h2 : 0 < n₂ then
      let i := decodeWphpPigeon h2 v
      let j := decodeWphpHole h2 v
      if hj : j.val < n₁ then a (wphpVar m n₁ i ⟨j.val, hj⟩) else false
    else false

/-- `holeLiftAssign` preserves `wphpCNF` satisfaction from `n₁` holes to `n₂ ≥ n₁` holes. -/
theorem holeLiftAssign_sat_wphpCNF {m n₁ n₂ : Nat} (hn : n₁ ≤ n₂) {a : Assignment (m * n₁)}
    (ha : (wphpCNF m n₁).eval a = true) : (wphpCNF m n₂).eval (holeLiftAssign hn a) = true := by
  have hall := (CNF.eval_eq_true_iff _ _).mp ha
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  dsimp only [wphpCNF, wphpSurplusCNF, PNP.ParallelKtAndWeakProofBarrier.weakPhpCNF] at hc
  rcases List.mem_append.mp hc with ht | hi
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    change (wphpTotalityClause m n₂ i).eval (holeLiftAssign hn a) = true
    rw [wphpTotalityClause_eval_iff]
    obtain ⟨j, hj⟩ := (wphpTotalityClause_eval_iff i a).mp (hall _ (wphpTotalityClause_mem i))
    have h2 : 0 < n₂ := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) hn
    refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩, ?_⟩
    simp only [holeLiftAssign, h2, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar,
      j.isLt, hj]
  · obtain ⟨i₁, _, h₁⟩ := List.mem_flatMap.mp hi
    obtain ⟨i₂, hi₂, h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
    change (wphpInjectivityClause m n₂ i₁ i₂ j).eval (holeLiftAssign hn a) = true
    rw [wphpInjectivityClause_eval_iff]
    have h2 : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    by_cases hj : j.val < n₁
    · have hinj := (wphpInjectivityClause_eval_iff i₁ i₂ ⟨j.val, hj⟩ a).mp
        (hall _ (wphpInjectivityClause_mem hlt ⟨j.val, hj⟩))
      simp only [holeLiftAssign, h2, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar,
        hj]
      exact hinj
    · left
      simp only [holeLiftAssign, h2, ↓reduceDIte, decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar,
        hj]

end PNP.KrajicekRLogAndWPHPCore
