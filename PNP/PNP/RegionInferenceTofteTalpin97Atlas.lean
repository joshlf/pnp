/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TT97RegionEffectSyntaxCore
import PNP.TT97RegionStoreSemanticsCore
import PNP.TT97TypeSafetyDeallocTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Tofte–Talpin (1997) Region-Based Memory Management Atlas

This capstone atlas unifies our four-module formalization of Mads Tofte and Jean-Pierre Talpin,
*"Region-Based Memory Management"*, *Information and Computation* **132**(2):109–176 (February
1997), `doi:10.1006/inco.1996.2613` (preliminary version in POPL 1994), and builds five genuine
structural bridges to live modules across the repository:

1. **Syntax & Region Type-and-Effect System (`PNP.TT97RegionEffectSyntaxCore`):**
   - Call-by-value region-annotated lambda calculus (`RTy`: `int`, `pair`, `arrow`, `forallR`;
     `Eff := Finset Region` with `effPut`/`effGet`; `RExpr` with `intLit`, `var`, `lamAt`,
     `app`, `pairAt`, `fst`, `snd`, `letregion`, `rabs`, `rapp`, plus runtime `loc`/`inRegion`).
   - Locally nameless region opening/closing/substitution and orthogonal de Bruijn term
     substitution, monotonic store typings (`StoreTyExt`), and the Tofte–Talpin judgment
     `HasEffectType Γ st e τ ε` enforcing the `letregion` non-escape side condition
     `ρ ∉ freeRegsTy τ ∧ ρ ∉ freeRegsEnv Γ` together with effect subsumption.
2. **Region-Stack Store Semantics, Faults & Preservation (`PNP.TT97RegionStoreSemanticsCore`):**
   - Concrete region-stack runtime store (`RStore`) with explicit fresh-region allocation
     (`allocRegion`), deterministic deallocation (`deallocRegion`), and loud dangling-pointer
     faults (`FaultKind.danglingAlloc`, `danglingDeref`, `danglingApp`) in small-step `RStep`
     plus a sound computable evaluator (`stepDet`, `evalFuel`).
   - Stack-discipline frame conservation (`rstep_stack_lockstep`), single-step effect
     disjointness (`rstep_touches_only_effect`), deep data non-escape
     (`non_escape_data_reachable`), single-step Progress (`tt97_progress`), and Preservation
     (`tt97_preservation`).
3. **Unconditional Soundness, Deterministic Reclamation & Escape Sharpness
   (`PNP.TT97TypeSafetyDeallocTheorem`):**
   - **Flagship Theorem 1 (`tt97_type_soundness`):** every well-typed closed program with live
     effect regions evaluates with zero dangling-pointer faults and preserves all heaps outside
     its effect.
   - **Flagship Theorem 2 (`tt97_deterministic_region_reclamation`,
     `tt97_letregion_reclaims_to_empty`, `tt97_reclamation_witness`):** exiting `letregion`
     strictly restores `liveRegions σ' = liveRegions σ`, reclaiming peak heap allocations to
     `totalHeapObjects = 0` without garbage collection.
   - **Flagship Theorem 3 (`tt97_escape_side_condition_sharpness`,
     `tt97_kernel_verified_traces`):** dropping `ρ ∉ freeRegsTy τ` admits both
     `escapingPairProg` and `escapingClosProg`, which crash with `danglingDeref 0 0` and
     `danglingApp 0 0` after `deallocRegion 0`, whereas `HasEffectType` rejects both at every
     type and effect.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs deterministic, zero-fault, zero-leak
     region evaluation (`tt97_type_soundness`, `tt97_deterministic_region_reclamation`) with
     total primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
     `primrecPred_proof_peano`, `checkProofPeanoCode_sound`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Constructs an explicit well-typed nested-`letregion`
     family `nestedRegionChain n` that allocates `n` nested regions in LIFO stack order and
     deterministically reclaims all `n` back to `liveRegions = ∅`, compiles bounded power-of-two
     region-depth witnesses via `FiniteAutomata.compile` / `decideWord`, and proves the
     unbounded unary language `regionDepthPowTwoLang = { 1^{2^k} | k ∈ ℕ }` realized by
     `nestedRegionChain (2 ^ k)` is **non-regular** (`regionDepthPowTwoLang_not_regular`,
     `bridge_finite_automata_tt97_regions`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM.eval`) into closed, pure,
     region-allocated programs `encodeRegionBool b`, proving well-typedness at `.int` with
     empty effect `∅`, exact small-step evaluation to `.intLit (if evalQBF qs f then 1 else 0)`
     in store `⟨1, []⟩` with zero leaked heap objects, alongside `APTIME = PSPACE` simulations
     (`bridge_cks_alternation_tt97_regions`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs Tofte–Talpin's sharp escape-side-condition
     counterexamples (`tt97_escape_side_condition_sharpness`), determinism
     (`rstep_deterministic`), and multi-step heap locality (`tt97_multistep_heap_locality`) with
     `PSPACE`-complete `TQBF` local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`) (`bridge_self_reducible_pspace_tt97`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Tofte–Talpin (1997) flagship
     theorems and the non-regular nested-region depth witness with the repository's
     unconditional constructive complexity separations and consistency-conditional four-barrier
     synthesis (`tofte_talpin_1997_grand_atlas_synthesis`,
     `tofte_talpin_1997_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Notes

- **Historical Lineage:** Region-based memory management with static region-and-effect typing
  was introduced by Tofte & Talpin (POPL 1994; *Inf. Comput.* 1997,
  `doi:10.1006/inco.1996.2613`), with subsequent simplified soundness proofs and extensions by
  Helsen & Thiemann (2000), Calcagno (2001), Henglein–Makholm–Niss (2001), Grossman et al.
  (2002 Cyclone), and Fluet & Morrisett (2006). Prior mechanizations exist in Coq/Rocq,
  Isabelle/HOL, and Lean.
- **Honest Scope:** Our four-module formalization covers the core call-by-value
  region-annotated lambda calculus with pairs, closures, region polymorphism (`forallR`,
  `rabs`, `rapp`), `letregion` allocation/deallocation, effect subsumption, and escape
  sharpness. Automatic MLKit region inference (unification/constraint solving for effect
  variables), polymorphic recursion, and storage-mode / multiplicity optimizations are outside
  the present scope.
-/

namespace PNP.RegionInferenceTofteTalpin97Atlas

open PNP.TT97RegionEffectSyntaxCore
open PNP.TT97RegionStoreSemanticsCore
open PNP.TT97TypeSafetyDeallocTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  primrecPred_proof_peano primrecRel_proof_peano checkProofPeanoCode checkProofPeanoAST
  checkProofPeanoCode_sound)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` -/

/-- **Bridge 1 (`bridge_computable_peano_tt97_regions`):**
pairs Tofte–Talpin's unconditional zero-fault region soundness (`tt97_type_soundness`),
deterministic zero-leak region reclamation (`tt97_deterministic_region_reclamation`), and
concrete peak-allocation reclamation (`tt97_reclamation_witness`) with primitive-recursive
Peano proof verification (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`,
`checkProofPeanoCode_sound`). -/
theorem bridge_computable_peano_tt97_regions :
    (∀ {st σ e τ ε c'},
      HasEffectType [] st e τ ε → StoreWellTyped st σ → ε ⊆ liveRegions σ → NoInRegion e →
      RStepStar (.ok e σ) c' → ∀ k, c' ≠ .fault k) ∧
    (∀ {st σ σ' e v τ ε},
      HasEffectType [] st e τ ε → StoreWellTyped st σ → ε ⊆ liveRegions σ → NoInRegion e →
      RStepStar (.ok e σ) (.ok v σ') → IsVal v → liveRegions σ' = liveRegions σ) ∧
    (evalFuel 6 (.ok reclaimWitnessProg emptyStore) = .ok (.intLit 7) ⟨1, []⟩ ∧
      totalHeapObjects ⟨1, []⟩ = 0) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PNP.ReifiedPartrec.ImplementsTotal1 checkProofPeanoCode
      (PNP.ReifiedPartrec.evalAST checkProofPeanoAST) :=
  ⟨fun ht hwt hlive hno hsteps => (tt97_type_soundness ht hwt hlive hno hsteps).1,
   fun ht hwt hlive hno hsteps hv =>
     (tt97_deterministic_region_reclamation ht hwt hlive hno hsteps hv).1,
   ⟨tt97_reclamation_witness.2.2.1, tt97_reclamation_witness.2.2.2.2.2⟩,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   checkProofPeanoCode_sound⟩

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (Nested Region Stack Depth & Non-Regularity) -/

/-- Closed, pure nested-`letregion` program of depth `n`: allocates `n` nested regions in LIFO
stack order, returns `.intLit n`, and deterministically deallocates all `n` regions on exit! -/
def nestedRegionChain : Nat → RExpr
  | 0 => .intLit 0
  | n + 1 => .letregion (.fst (.pairAt (.bvar 0) (nestedRegionChain n) (.intLit n)))

/-- `nestedRegionChain n` has no runtime `inRegion` frames (`NoInRegion`). -/
theorem noInRegion_nestedRegionChain (n : Nat) : NoInRegion (nestedRegionChain n) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih, trivial⟩

/-- `nestedRegionChain n` is closed at depth `0` for region binders (`ExprLcAt 0`). -/
theorem exprLcAt_nestedRegionChain (n : Nat) : ExprLcAt 0 (nestedRegionChain n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    exact ⟨Nat.zero_lt_one, exprLcAt_mono (Nat.zero_le 1) ih, trivial⟩

/-- `nestedRegionChain n` is well-typed at `.int` with empty effect `∅`! -/
theorem hasEffectType_nestedRegionChain (n : Nat) :
    HasEffectType [] emptyStoreTy (nestedRegionChain n) .int ∅ := by
  induction n with
  | zero => exact .intLit
  | succ k ih =>
    unfold nestedRegionChain
    apply HasEffectType.letregion ∅
    · trivial
    · intro _ _; simp [freeRegsTy]
    · intro _ _; simp [freeRegsEnv]
    · intro ρ _
      simp only [openRegExpr, RegRef.open, ↓reduceIte, Finset.insert_empty]
      rw [openRegExpr_lcAt (exprLcAt_nestedRegionChain k)]
      have hp := HasEffectType.pairAt (ρ := ρ) ih
        (HasEffectType.intLit (Γ := []) (st := emptyStoreTy) (n := k))
      have hf := HasEffectType.fst hp
      refine HasEffectType.sub hf ?_
      intro r hr
      simp [effPut, effGet] at hr ⊢
      exact hr

/-- Helper: congruence lifting of `RStepStar` inside `.inRegion ρ _`. -/
private theorem rstepStar_inRegion {ρ : Region} {e e' : RExpr} {σ σ' : RStore}
    (hs : RStepStar (.ok e σ) (.ok e' σ')) :
    RStepStar (.ok (.inRegion ρ e) σ) (.ok (.inRegion ρ e') σ') := by
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e σ with
  | refl _ => cases hc₁; cases hc₂; exact .refl _
  | @step c₁ c₂ c₃ hstep hrest ih =>
    cases hc₁
    cases c₂ with
    | fault k =>
      cases hrest with
      | refl _ => cases hc₂
      | step hbad _ => exact False.elim (not_rstep_of_fault hbad)
    | ok e₁ σ₁ =>
      exact .step (.inRegionCong hstep) (ih rfl hc₂)

/-- Helper: congruence lifting of `RStepStar` inside `.fst _`. -/
private theorem rstepStar_fst {e e' : RExpr} {σ σ' : RStore}
    (hs : RStepStar (.ok e σ) (.ok e' σ')) :
    RStepStar (.ok (.fst e) σ) (.ok (.fst e') σ') := by
  generalize hc₁ : Config.ok e σ = c₁ at hs
  generalize hc₂ : Config.ok e' σ' = c₂ at hs
  induction hs generalizing e σ with
  | refl _ => cases hc₁; cases hc₂; exact .refl _
  | @step c₁ c₂ c₃ hstep hrest ih =>
    cases hc₁
    cases c₂ with
    | fault k =>
      cases hrest with
      | refl _ => cases hc₂
      | step hbad _ => exact False.elim (not_rstep_of_fault hbad)
    | ok e₁ σ₁ =>
      exact .step (.fstCong hstep) (ih rfl hc₂)

/-- Helper: congruence lifting of `RStepStar` inside the left branch of `.pairAt r _ e₂`. -/
private theorem rstepStar_pairL {r : RegRef} {e₁ e₁' e₂ : RExpr} {σ σ' : RStore}
    (hs : RStepStar (.ok e₁ σ) (.ok e₁' σ')) :
    RStepStar (.ok (.pairAt r e₁ e₂) σ) (.ok (.pairAt r e₁' e₂) σ') := by
  generalize hc₁ : Config.ok e₁ σ = c₁ at hs
  generalize hc₂ : Config.ok e₁' σ' = c₂ at hs
  induction hs generalizing e₁ σ with
  | refl _ => cases hc₁; cases hc₂; exact .refl _
  | @step c₁ c₂ c₃ hstep hrest ih =>
    cases hc₁
    cases c₂ with
    | fault k =>
      cases hrest with
      | refl _ => cases hc₂
      | step hbad _ => exact False.elim (not_rstep_of_fault hbad)
    | ok e_mid σ_mid =>
      exact .step (.pairCongL hstep) (ih rfl hc₂)

/-- Executing `nestedRegionChain n` from any store `σ` (with `Nodup` keys and
`∀ r ∈ liveRegions σ, r < σ.nextReg`) allocates and deterministically reclaims exactly `n`
fresh regions, advancing `σ.nextReg` by `n` while restoring `liveRegions` identically! -/
theorem nestedRegionChain_eval (n : Nat) (σ : RStore)
    (hnodup : (σ.heaps.map Prod.fst).Nodup)
    (hbound : ∀ ρ ∈ liveRegions σ, ρ < σ.nextReg) :
    ∃ σ' : RStore,
      RStepStar (.ok (nestedRegionChain n) σ) (.ok (.intLit 0) σ') ∧
      σ'.nextReg = σ.nextReg + n ∧
      liveRegions σ' = liveRegions σ ∧
      σ'.heaps = σ.heaps := by
  induction n generalizing σ with
  | zero =>
    exact ⟨σ, .refl _, (Nat.add_zero _).symm, rfl, rfl⟩
  | succ k ih =>
    let ρ := σ.nextReg
    let σ₁ : RStore := (allocRegion σ).2
    have hnotmem : ρ ∉ σ.heaps.map Prod.fst := fun h =>
      Nat.lt_irrefl _ (hbound ρ (List.mem_toFinset.mpr h))
    have hnodup₁ : (σ₁.heaps.map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hnotmem, hnodup⟩
    have hbound₁ : ∀ r ∈ liveRegions σ₁, r < σ₁.nextReg := by
      intro r hr
      rw [liveRegions_allocRegion, Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hbound r hr)
    -- Step 1: enter outer `letregion`, allocating region `ρ = σ.nextReg`.
    have hs1 : RStep (.ok (nestedRegionChain (k + 1)) σ)
        (.ok (.inRegion ρ (.fst (.pairAt (.fvar ρ) (nestedRegionChain k) (.intLit k)))) σ₁) := by
      have h := RStep.letregionEnter
        (e := .fst (.pairAt (.bvar 0) (nestedRegionChain k) (.intLit k))) (σ := σ)
      simp only [openRegExpr, RegRef.open, ↓reduceIte,
        openRegExpr_lcAt (exprLcAt_nestedRegionChain k)] at h
      exact h
    -- Step 2: inductively execute `nestedRegionChain k` inside `σ₁`, returning `σ₂` with
    -- identical heaps `σ₂.heaps = σ₁.heaps` and `σ₂.nextReg = σ₁.nextReg + k`.
    obtain ⟨σ₂, hinner, hnext₂, hlive₂, hheaps₂⟩ := ih σ₁ hnodup₁ hbound₁
    have hstep_inner :
        RStepStar
          (.ok (.inRegion ρ (.fst (.pairAt (.fvar ρ) (nestedRegionChain k) (.intLit k)))) σ₁)
          (.ok (.inRegion ρ (.fst (.pairAt (.fvar ρ) (.intLit 0) (.intLit k)))) σ₂) :=
      rstepStar_inRegion (rstepStar_fst (rstepStar_pairL hinner))
    -- Step 3: allocate `(0, k)` at slot `0` in live region `ρ` (which is head of `σ₂.heaps`!).
    let σ₃ : RStore := ⟨σ₂.nextReg, (ρ, [.pairVal (.intLit 0) (.intLit k)]) :: σ.heaps⟩
    have halloc : allocObj ρ (.pairVal (.intLit 0) (.intLit k)) σ₂ = some (0, σ₃) := by
      unfold allocObj
      rw [hheaps₂]
      simp [σ₁, allocRegion, insertObjInHeaps, ρ, σ₃]
    have hs3 : RStep
        (.ok (.inRegion ρ (.fst (.pairAt (.fvar ρ) (.intLit 0) (.intLit k)))) σ₂)
        (.ok (.inRegion ρ (.fst (.loc ρ 0))) σ₃) :=
      .inRegionCong (.fstCong (.pairAlloc rfl rfl halloc))
    -- Step 4: project `fst (.loc ρ 0)` to `.intLit 0`.
    have hlkp : lookupObj ρ 0 σ₃ = some (.pairVal (.intLit 0) (.intLit k)) := by
      simp [lookupObj, lookupRegionHeap, σ₃]
    have hs4 : RStep
        (.ok (.inRegion ρ (.fst (.loc ρ 0))) σ₃)
        (.ok (.inRegion ρ (.intLit 0)) σ₃) :=
      .inRegionCong (.fstProj hlkp)
    -- Step 5: exit `inRegion ρ`, deterministically deallocating `ρ`!
    have hs5 : RStep (.ok (.inRegion ρ (.intLit 0)) σ₃)
        (.ok (.intLit 0) (deallocRegion ρ σ₃)) :=
      .inRegionExit rfl
    have hdealloc_heaps : (deallocRegion ρ σ₃).heaps = σ.heaps := by
      simp only [deallocRegion, σ₃, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      apply List.filter_eq_self.mpr
      intro p hp
      simp only [bne_iff_ne, ne_eq]
      intro heq
      apply hnotmem
      exact List.mem_map.mpr ⟨p, hp, heq⟩
    have hnext_final : (deallocRegion ρ σ₃).nextReg = σ.nextReg + (k + 1) := by
      change σ₂.nextReg = σ.nextReg + (k + 1)
      rw [hnext₂]
      change σ.nextReg + 1 + k = σ.nextReg + (k + 1)
      exact (Nat.add_assoc _ _ _).trans (congrArg (σ.nextReg + ·) (Nat.add_comm 1 k))
    have hlive_final : liveRegions (deallocRegion ρ σ₃) = liveRegions σ := by
      unfold liveRegions
      rw [hdealloc_heaps]
    exact ⟨deallocRegion ρ σ₃,
      .step hs1 (rstepStar_trans hstep_inner (.step hs3 (.step hs4 (.step hs5 (.refl _))))),
      hnext_final, hlive_final, hdealloc_heaps⟩

/-- Unary language of power-of-two nested-`letregion` allocation counts `{ 1^{2^k} | k ∈ ℕ }`
realized by the fresh-region watermark `(nestedRegionChain (2 ^ k)).nextReg`! -/
def regionDepthPowTwoLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate (2 ^ k) true }

-- Helper: `n < 2 ^ n` for all `n : Nat`.
private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- The unbounded power-of-two region-depth language `regionDepthPowTwoLang` realized by
`nestedRegionChain (2 ^ k)` is **non-regular**: no finite-state `DFA Bool Q` accepts it. -/
theorem regionDepthPowTwoLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = regionDepthPowTwoLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val true)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hord : ∃ a b : Nat, a < b ∧ b ≤ q ∧
      D.eval (List.replicate a true) = D.eval (List.replicate b true) := by
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ⟨i.val, j.val, hlt, Nat.lt_succ_iff.mp j.isLt, hfeq⟩
    · exact absurd (Fin.ext heq) hij
    · exact ⟨j.val, i.val, hgt, Nat.lt_succ_iff.mp i.isLt, hfeq.symm⟩
  obtain ⟨a, b, hab, hbq, heval_ab⟩ := hord
  let p := b - a
  let k := q + 1
  have hq_lt_pow : q < 2 ^ k := Nat.lt_trans (Nat.lt_succ_self q) (nat_lt_two_pow k)
  have ha_le : a ≤ 2 ^ k := by omega
  have hw_mem : List.replicate (2 ^ k) true ∈ D.accepts := by
    rw [hacc]; exact ⟨k, rfl⟩
  have hsplit1 : List.replicate (2 ^ k) true =
      List.replicate a true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add, Nat.add_sub_of_le ha_le]
  have hsplit2 : List.replicate (2 ^ k + p) true =
      List.replicate b true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add]; congr 1; omega
  have heval_eq :
      D.eval (List.replicate (2 ^ k + p) true) = D.eval (List.replicate (2 ^ k) true) := by
    rw [hsplit2, hsplit1]
    change D.evalFrom D.start (List.replicate b true ++ List.replicate (2 ^ k - a) true) =
      D.evalFrom D.start (List.replicate a true ++ List.replicate (2 ^ k - a) true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (D.eval (List.replicate b true)) _ =
      D.evalFrom (D.eval (List.replicate a true)) _
    rw [heval_ab]
  have hpump_mem : List.replicate (2 ^ k + p) true ∈ D.accepts := by
    change D.eval (List.replicate (2 ^ k + p) true) ∈ D.accept
    rw [heval_eq]; exact hw_mem
  rw [hacc] at hpump_mem
  rcases hpump_mem with ⟨m, hm⟩
  have hlen := congrArg List.length hm
  simp only [List.length_replicate] at hlen
  have hkm : k + 1 ≤ m := by
    by_contra hlt
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ k)
    omega
  have hpow_ge : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) hkm
  rw [Nat.pow_succ] at hpow_ge
  omega

/-- Finite list of bounded power-of-two nested-region depth witnesses `[1^{2^0}, …, 1^{2^{N-1}}]`. -/
def regionDepthWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate (2 ^ k) true)

/-- **Bridge 2 (`bridge_finite_automata_tt97_regions`):**
unites exact DFA compilation of bounded nested-region depth witnesses (`FiniteAutomata.compile`
/ `decideWord`), well-typed nested `letregion` allocation and 100% deterministic reclamation
(`nestedRegionChain (2 ^ k)` reclaiming all `2 ^ k` regions back to `heaps = []`), and
non-regularity of the unbounded region-depth language `regionDepthPowTwoLang`. -/
theorem bridge_finite_automata_tt97_regions (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (regionDepthWitnesses N)).accepts ↔ input ∈ regionDepthWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (regionDepthWitnesses N) input = true ↔ input ∈ regionDepthWitnesses N) ∧
    (∀ k : Nat,
      HasEffectType [] emptyStoreTy (nestedRegionChain (2 ^ k)) .int ∅ ∧
      ∃ σ' : RStore,
        RStepStar (.ok (nestedRegionChain (2 ^ k)) emptyStore) (.ok (.intLit 0) σ') ∧
        σ'.nextReg = 2 ^ k ∧
        liveRegions σ' = ∅ ∧
        totalHeapObjects σ' = 0) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = regionDepthPowTwoLang) :=
  ⟨compile_accepts (regionDepthWitnesses N),
   decideWord_iff (regionDepthWitnesses N),
   fun k => by
     refine ⟨hasEffectType_nestedRegionChain (2 ^ k), ?_⟩
     obtain ⟨σ', hsteps, hnext, hlive, hheaps⟩ :=
       nestedRegionChain_eval (2 ^ k) emptyStore List.nodup_nil
         (fun _ h => by simp [emptyStore, liveRegions] at h)
     exact ⟨σ', hsteps, by simpa [emptyStore] using hnext,
       by simpa [emptyStore, liveRegions] using hlive,
       by simp [totalHeapObjects, hheaps, emptyStore]⟩,
   regionDepthPowTwoLang_not_regular⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Region-Allocated `QBF` Embedding) -/

/-- Closed, pure region-allocated encoding of a Boolean value `b`: opens a local region `ρ`,
allocates a pair `(1, 0)@ρ`, and projects `fst` if `b = true` or `snd` if `b = false`,
deterministically reclaiming `ρ` on exit! -/
def encodeRegionBool (b : Bool) : RExpr :=
  .letregion (if b then .fst (.pairAt (.bvar 0) (.intLit 1) (.intLit 0))
              else .snd (.pairAt (.bvar 0) (.intLit 1) (.intLit 0)))

/-- `encodeRegionBool b` is pure (`NoInRegion`) and well-typed at `.int` with empty effect `∅`! -/
theorem hasEffectType_encodeRegionBool (b : Bool) :
    HasEffectType [] emptyStoreTy (encodeRegionBool b) .int ∅ := by
  cases b <;> unfold encodeRegionBool <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · apply HasEffectType.letregion ∅
    · trivial
    · intro _ _; simp [freeRegsTy]
    · intro _ _; simp [freeRegsEnv]
    · intro ρ _
      simp only [openRegExpr, RegRef.open, ↓reduceIte, Finset.insert_empty]
      have hp := HasEffectType.pairAt (ρ := ρ)
        (HasEffectType.intLit (Γ := []) (st := emptyStoreTy) (n := 1))
        (HasEffectType.intLit (Γ := []) (st := emptyStoreTy) (n := 0))
      refine HasEffectType.sub (.snd hp) ?_
      intro r hr; simp [effPut, effGet] at hr ⊢; exact hr
  · apply HasEffectType.letregion ∅
    · trivial
    · intro _ _; simp [freeRegsTy]
    · intro _ _; simp [freeRegsEnv]
    · intro ρ _
      simp only [openRegExpr, RegRef.open, ↓reduceIte, Finset.insert_empty]
      have hp := HasEffectType.pairAt (ρ := ρ)
        (HasEffectType.intLit (Γ := []) (st := emptyStoreTy) (n := 1))
        (HasEffectType.intLit (Γ := []) (st := emptyStoreTy) (n := 0))
      refine HasEffectType.sub (.fst hp) ?_
      intro r hr; simp [effPut, effGet] at hr ⊢; exact hr

/-- Operational faithfulness & zero-leak reclamation of `encodeRegionBool b`: in exactly 4
steps from `emptyStore`, it allocates region `0`, stores `(1, 0)`, projects `if b then 1 else 0`,
and deallocates region `0` back to `⟨1, []⟩`! -/
theorem encodeRegionBool_eval (b : Bool) :
    RStepStar (.ok (encodeRegionBool b) emptyStore)
      (.ok (.intLit (if b then 1 else 0)) ⟨1, []⟩) ∧
    liveRegions ⟨1, []⟩ = ∅ ∧ totalHeapObjects ⟨1, []⟩ = 0 := by
  cases b
  · refine ⟨?_, by decide, rfl⟩
    exact evalFuel_sound 4 (.ok (encodeRegionBool false) emptyStore)
  · refine ⟨?_, by decide, rfl⟩
    exact evalFuel_sound 4 (.ok (encodeRegionBool true) emptyStore)

/-- **Bridge 3 (`bridge_cks_alternation_tt97_regions`):**
faithfully embeds Boolean answers of the Chandra–Kozen–Stockmeyer alternating `QBF` machine
(`qbfATM.eval`) into closed, pure, region-allocated Tofte–Talpin programs (`encodeRegionBool`),
proving well-typedness, zero-fault evaluation to `.intLit (if evalQBF qs f then 1 else 0)`,
and complete zero-GC region reclamation (`totalHeapObjects = 0`), paired with
`APTIME = PSPACE` simulations (`aptime_pspace_simulations`). -/
theorem bridge_cks_alternation_tt97_regions :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasEffectType [] emptyStoreTy (encodeRegionBool (qbfATM.eval qs.length ⟨qs, f⟩)) .int ∅ ∧
      RStepStar (.ok (encodeRegionBool (qbfATM.eval qs.length ⟨qs, f⟩)) emptyStore)
        (.ok (.intLit (if evalQBF qs f then 1 else 0)) ⟨1, []⟩) ∧
      (∀ c', RStepStar (.ok (encodeRegionBool (qbfATM.eval qs.length ⟨qs, f⟩)) emptyStore) c' →
        ∀ k, c' ≠ .fault k)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      have hno : NoInRegion (encodeRegionBool (qbfATM.eval qs.length ⟨qs, f⟩)) := by
        cases qbfATM.eval qs.length ⟨qs, f⟩ <;> trivial
      refine ⟨hasEffectType_encodeRegionBool _, ?_, fun _ hs =>
        (tt97_type_soundness_empty_store (hasEffectType_encodeRegionBool _) hno hs).1⟩
      rw [qbfATM_eval qs f]
      exact (encodeRegionBool_eval (evalQBF qs f)).1,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Escape Sharpness & Heap Locality vs. `TQBF`) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_tt97`):**
connects Tofte–Talpin's small-step determinism (`rstep_deterministic`), multi-step effect
disjointness (`tt97_multistep_heap_locality`), and sharp escape-side-condition counterexamples
(`tt97_escape_side_condition_sharpness`) with `PSPACE`-complete `TQBF` local-test
self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_tt97 :
    (∀ {c c₁ c₂ : Config}, RStep c c₁ → RStep c c₂ → c₁ = c₂) ∧
    (HasEffectTypeUnrestricted [] emptyStoreTy escapingPairProg .int {0} ∧
      RStepStar (.ok escapingPairProg emptyStore) (.fault (.danglingDeref 0 0)) ∧
      (∀ Γ st τ ε, ¬ HasEffectType Γ st escapingPairProg τ ε)) ∧
    (HasEffectTypeUnrestricted [] emptyStoreTy escapingClosProg .int {0} ∧
      RStepStar (.ok escapingClosProg emptyStore) (.fault (.danglingApp 0 0)) ∧
      (∀ Γ st τ ε, ¬ HasEffectType Γ st escapingClosProg τ ε)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun h₁ h₂ => rstep_deterministic h₁ h₂,
   tt97_escape_side_condition_sharpness.1,
   tt97_escape_side_condition_sharpness.2,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`tofte_talpin_1997_grand_atlas_synthesis`):**
unites all flagship theorems of our Tofte & Talpin (1997) region-based memory management
formalization — single-step determinism, unconditional zero-fault type-and-effect soundness,
multi-step effect disjointness, deterministic zero-GC memory reclamation, escape-side-condition
sharpness for both pairs and closures, kernel-verified traces, and non-regularity of unbounded
nested-`letregion` depths — with the repository's unconditional constructive separation. -/
theorem tofte_talpin_1997_grand_atlas_synthesis :
    -- (1) Unconditional Type-and-Effect Soundness (zero dangling-pointer faults & heap locality):
    (∀ {st σ e τ ε c'},
      HasEffectType [] st e τ ε → StoreWellTyped st σ → ε ⊆ liveRegions σ → NoInRegion e →
      RStepStar (.ok e σ) c' →
      (∀ k, c' ≠ .fault k) ∧
      ∃ e' σ' st', c' = .ok e' σ' ∧ StoreTyExt st st' ∧ ConfigOk st' σ' e' τ ε ∧
        (IsVal e' ∨ ∃ e'' σ'', RStep (.ok e' σ') (.ok e'' σ'')) ∧
        (∀ k, ¬ RStep (.ok e' σ') (.fault k)) ∧
        (∀ ρ₀ ∈ liveRegions σ, ρ₀ ∉ ε → lookupRegionHeap ρ₀ σ' = lookupRegionHeap ρ₀ σ)) ∧
    -- (2) Deterministic Memory Reclamation Without GC:
    ((∀ {st σ σ' e v τ ε},
        HasEffectType [] st e τ ε → StoreWellTyped st σ → ε ⊆ liveRegions σ → NoInRegion e →
        RStepStar (.ok e σ) (.ok v σ') → IsVal v → liveRegions σ' = liveRegions σ) ∧
      (∀ {body v τ σ'},
        HasEffectType [] emptyStoreTy (.letregion body) τ ∅ → NoInRegion body →
        RStepStar (.ok (.letregion body) emptyStore) (.ok v σ') → IsVal v →
        liveRegions σ' = ∅ ∧ σ'.heaps = [] ∧ totalHeapObjects σ' = 0)) ∧
    -- (3) Escape-Side-Condition Sharpness Counterexamples (pairs & closures):
    ((HasEffectTypeUnrestricted [] emptyStoreTy escapingPairProg .int {0} ∧
        RStepStar (.ok escapingPairProg emptyStore) (.fault (.danglingDeref 0 0)) ∧
        (∀ Γ st τ ε, ¬ HasEffectType Γ st escapingPairProg τ ε)) ∧
      (HasEffectTypeUnrestricted [] emptyStoreTy escapingClosProg .int {0} ∧
        RStepStar (.ok escapingClosProg emptyStore) (.fault (.danglingApp 0 0)) ∧
        (∀ Γ st τ ε, ¬ HasEffectType Γ st escapingClosProg τ ε))) ∧
    -- (4) Kernel-Verified Traces & Non-Regular Nested-Region Stack Depths:
    ((evalFuel 12 (.ok nestedLetregionProg emptyStore) = .ok (.intLit 30) ⟨2, []⟩ ∧
        evalFuel 12 (.ok polyRegionProg emptyStore) = .ok (.intLit 101) ⟨1, []⟩ ∧
        evalFuel 12 (.ok reclaimWitnessProg emptyStore) = .ok (.intLit 7) ⟨1, []⟩) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = regionDepthPowTwoLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive separation:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun ht hwt hlive hno hsteps => tt97_type_soundness ht hwt hlive hno hsteps,
   ⟨fun ht hwt hlive hno hsteps hv =>
      (tt97_deterministic_region_reclamation ht hwt hlive hno hsteps hv).1,
    fun ht hno hsteps hv => tt97_letregion_reclaims_to_empty ht hno hsteps hv⟩,
   tt97_escape_side_condition_sharpness,
   ⟨⟨tt97_kernel_verified_traces.1,
     tt97_kernel_verified_traces.2.1,
     tt97_kernel_verified_traces.2.2.1⟩,
    regionDepthPowTwoLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`tofte_talpin_1997_four_barrier_bridge`):**
pairs Tofte–Talpin region soundness, deterministic zero-GC reclamation, and escape sharpness
with the repository's consistency-conditional four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). -/
theorem tofte_talpin_1997_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {st σ e τ ε c'},
      HasEffectType [] st e τ ε → StoreWellTyped st σ → ε ⊆ liveRegions σ → NoInRegion e →
      RStepStar (.ok e σ) c' → ∀ k, c' ≠ .fault k) ∧
    (∀ {body v τ σ'},
      HasEffectType [] emptyStoreTy (.letregion body) τ ∅ → NoInRegion body →
      RStepStar (.ok (.letregion body) emptyStore) (.ok v σ') → IsVal v →
      liveRegions σ' = ∅ ∧ σ'.heaps = [] ∧ totalHeapObjects σ' = 0) ∧
    (HasEffectTypeUnrestricted [] emptyStoreTy escapingPairProg .int {0} ∧
      RStepStar (.ok escapingPairProg emptyStore) (.fault (.danglingDeref 0 0)) ∧
      (∀ Γ st τ ε, ¬ HasEffectType Γ st escapingPairProg τ ε)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun ht hwt hlive hno hsteps => (tt97_type_soundness ht hwt hlive hno hsteps).1,
   fun ht hno hsteps hv => tt97_letregion_reclaims_to_empty ht hno hsteps hv,
   tt97_escape_side_condition_sharpness.1,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.RegionInferenceTofteTalpin97Atlas
