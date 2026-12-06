/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Kildall73SemilatticeCFGCore
import PNP.Kildall73WorklistMFPAndMOPCore

set_option autoImplicit false

/-!
# Kildall (1973) Distributive Coincidence (`MFP = MOP`), Constant-Propagation Sharpness, and Bitvector Instances

This module proves the centerpiece theorems of Gary A. Kildall, *"A unified approach to global
program optimization"*, *Proceedings of the 1st Annual ACM SIGACT-SIGPLAN Symposium on Principles
of Programming Languages (POPL '73)*, pp. 194–206 (1973), `doi:10.1145/512927.512945`:

1. **Kildall's Distributive Coincidence Theorem (`kildall_distributive_coincidence`):**
   Whenever every edge transfer function distributes over binary meets (`f (a ⊓ b) = f a ⊓ f b`)
   and every CFG node is reachable from `entry` (Kildall's flow-graph condition), `MOP` is itself
   a post-fixpoint, hence `MFP u = MOP u` unconditionally at every node `u`—with no `f ⊤ = ⊤`
   assumption required. We also prove the top-preserving variant for arbitrary (possibly
   disconnected) CFGs (`kildall_distributive_coincidence_topPreserving`).
2. **Non-Distributive Sharpness via Constant Propagation (`kildall_nondistributive_sharpness`):**
   Formalizes the flat constant-propagation semilattice `ConstVal` (`overdef < const z < undef`,
   corresponding to `⊤ > c > ⊥` in the dual join-semilattice convention where overdefined is
   written `⊤`), proves monotonicity of abstract addition `constAdd`, constructs the classic
   5-node diamond CFG (`x := 2; y := 3` vs. `x := 3; y := 2`, then `z := x + y`), and proves
   monotonicity holds, distributivity fails, `MFP(exit).z = overdef`, `MOP(exit).z = const 5`,
   and therefore `MFP < MOP` strictly!
3. **Verified Distributive Bitvector Frameworks + Kernel-Checked `rfl`/`decide` Traces:**
   Constructs generic finite-height `mayBitSetLat` (union) and `mustBitSetLat` (intersection)
   semilattices, proves unconditional distributivity of `genKillTransfer`, and instantiates
   three canonical compiler analyses with `MFP = MOP` coincidence and kernel-checked `rfl`/`decide`
   execution traces:
   - **Reaching Definitions (`reachingDefsDF`)** on a 5-node diamond-with-back-edge loop CFG;
   - **Live Variables (`liveVarsDF`)** as a backward analysis via `CFG.reverse` on a 4-node CFG;
   - **Available Expressions (`availExprsDF`)** as a must-analysis on a 4-node diamond CFG.

## Historical Context and Prior Art

- **Gary A. Kildall (1973, POPL '73, `doi:10.1145/512927.512945`):** Proved the distributive
  coincidence theorem `MFP = MOP`, introduced constant propagation as a concrete motivating
  non-distributive analysis where `MFP` strictly loses precision relative to `MOP`, and unified
  bitvector analyses (reaching definitions, live variables, available expressions).
- **John B. Kam & Jeffrey D. Ullman (1977):** Highlighted the constant-propagation diamond
  (`x+y = 5` along every path, non-constant under `MFP`) as the canonical witness separating
  monotone from distributive frameworks.
- **Prior Mechanizations:** CompCert (`backend/Kildall.v`) and Isabelle/HOL (`Jinja`/`DataFlow`)
  mechanize monotone worklist solvers and bitvector/constant-propagation instances.
-/

namespace PNP.Kildall73DistributiveCoincidenceTheorem

open PNP.Kildall73SemilatticeCFGCore
open PNP.Kildall73WorklistMFPAndMOPCore

/-! ## Section 1: Kildall's Distributive Coincidence Theorem (`MFP = MOP`) -/

section DistributiveCoincidence

variable {n : Nat} {L : Type} (df : DataflowFramework n L)

/-- In a distributive framework, `MOP` satisfies the edge inequality `MOP v ≤ transfer u v (MOP u)`
on every edge `u → v` whose source node `u` is reachable from `entry`. -/
theorem mop_edge_le_of_distributive_reachable (hd : df.IsDistributive)
    {u v : Fin n} (huv : df.cfg.HasEdge u v) (hu : df.cfg.Reachable u) :
    df.lat.le (df.mop v) (df.transfer u v (df.mop u)) := by
  have hne : ∃ x : L, df.pathFacts u x := df.pathFacts_nonempty_of_reachable hu
  have heq : df.transfer u v (df.mop u) =
      df.lat.sInf (MeetSemilattice.ImagePred (df.transfer u v) (df.pathFacts u)) :=
    MeetSemilattice.Distributive.map_sInf_eq df.lat (hd u v huv) hne
  rw [heq]
  exact df.mop_le_sInf_edge_image huv

/-- Under distributivity and reachability of all CFG nodes, `MOP` is itself a valid post-fixpoint. -/
theorem mop_isPostFixpoint_of_distributive_allReachable (hd : df.IsDistributive)
    (hreach : df.cfg.AllReachable) :
    IsPostFixpoint df df.mop :=
  ⟨df.mop_entry_le_entryFact,
   fun u _ huv => mop_edge_le_of_distributive_reachable df hd huv (hreach u)⟩

/-- **Kildall's Distributive Coincidence Theorem (`MFP = MOP`):** whenever every edge transfer
function distributes over binary meets and every node is reachable from `entry`, the executable
worklist solution `mfp df` coincides exactly with the semantic `MOP` specification at every node. -/
theorem kildall_distributive_coincidence (hd : df.IsDistributive)
    (hreach : df.cfg.AllReachable) (u : Fin n) :
    mfp df u = df.mop u := by
  have hm : df.IsMonotone := hd.isMonotone
  have hle1 : df.lat.le (mfp df u) (df.mop u) := kildall_mfp_le_mop df hm u
  have hle2 : df.lat.le (df.mop u) (mfp df u) :=
    mfp_greatest_postFixpoint df hm
      (mop_isPostFixpoint_of_distributive_allReachable df hd hreach) u
  exact df.lat.le_antisymm hle1 hle2

/-- Functional equality form of Kildall's Distributive Coincidence Theorem: `mfp df = df.mop`. -/
theorem kildall_distributive_coincidence_fun (hd : df.IsDistributive)
    (hreach : df.cfg.AllReachable) :
    mfp df = df.mop :=
  funext (kildall_distributive_coincidence df hd hreach)

/-- **Top-Preserving Distributive Coincidence (Arbitrary CFGs):** if every edge transfer function
is distributive AND preserves `⊤` (`transfer u v ⊤ = ⊤`), then `MOP` is a post-fixpoint even on
CFGs with unreachable nodes, so `mfp df u = df.mop u` holds at every node `u`. -/
theorem kildall_distributive_coincidence_topPreserving (hd : df.IsDistributive)
    (htop : ∀ u v : Fin n, df.cfg.HasEdge u v → df.transfer u v df.lat.top = df.lat.top)
    (u : Fin n) :
    mfp df u = df.mop u := by
  have hpost : IsPostFixpoint df df.mop := by
    refine ⟨df.mop_entry_le_entryFact, fun x y hxy => ?_⟩
    by_cases hx : df.cfg.Reachable x
    · exact mop_edge_le_of_distributive_reachable df hd hxy hx
    · rw [df.mop_unreachable hx, htop x y hxy]
      exact df.lat.le_top _
  have hm : df.IsMonotone := hd.isMonotone
  exact df.lat.le_antisymm (kildall_mfp_le_mop df hm u) (mfp_greatest_postFixpoint df hm hpost u)

end DistributiveCoincidence

/-! ## Section 2: Product Semilattice Combinator and Constant Propagation Sharpness -/

/-- Direct product of two bounded meet-semilattices with additive height `h₁ a + h₂ b`. -/
def prodMeetSemilattice {L₁ L₂ : Type}
    (lat₁ : MeetSemilattice L₁) (lat₂ : MeetSemilattice L₂) :
    MeetSemilattice (L₁ × L₂) where
  le p q := lat₁.le p.1 q.1 ∧ lat₂.le p.2 q.2
  meet p q := (lat₁.meet p.1 q.1, lat₂.meet p.2 q.2)
  top := (lat₁.top, lat₂.top)
  height p := lat₁.height p.1 + lat₂.height p.2
  decEq :=
    letI : DecidableEq L₁ := lat₁.decEq
    letI : DecidableEq L₂ := lat₂.decEq
    inferInstance
  le_refl p := ⟨lat₁.le_refl p.1, lat₂.le_refl p.2⟩
  le_trans hpq hqr := ⟨lat₁.le_trans hpq.1 hqr.1, lat₂.le_trans hpq.2 hqr.2⟩
  le_antisymm {p q} hpq hqp := by
    cases p; cases q
    simp only [Prod.mk.injEq]
    exact ⟨lat₁.le_antisymm hpq.1 hqp.1, lat₂.le_antisymm hpq.2 hqp.2⟩
  meet_le_left p q := ⟨lat₁.meet_le_left p.1 q.1, lat₂.meet_le_left p.2 q.2⟩
  meet_le_right p q := ⟨lat₁.meet_le_right p.1 q.1, lat₂.meet_le_right p.2 q.2⟩
  le_meet hca hcb := ⟨lat₁.le_meet hca.1 hcb.1, lat₂.le_meet hca.2 hcb.2⟩
  le_top p := ⟨lat₁.le_top p.1, lat₂.le_top p.2⟩
  height_lt_of_lt {p q} hle hne := by
    letI : DecidableEq L₁ := lat₁.decEq
    letI : DecidableEq L₂ := lat₂.decEq
    have h1 := lat₁.height_le_of_le hle.1
    have h2 := lat₂.height_le_of_le hle.2
    by_cases heq1 : p.1 = q.1
    · have hne2 : p.2 ≠ q.2 := by
        intro heq2
        apply hne
        cases p; cases q
        simp only [Prod.mk.injEq]
        exact ⟨heq1, heq2⟩
      have hlt2 := lat₂.height_lt_of_lt hle.2 hne2
      omega
    · have hlt1 := lat₁.height_lt_of_lt hle.1 heq1
      omega

/-- Flat constant-propagation abstract value:
- `overdef`: non-constant / overdefined (meet-semilattice bottom `⊥`, height `0`; written `⊤` in
  the dual join-semilattice convention),
- `const z`: statically known integer constant `z` (height `1`),
- `undef`: uninitialized / unvisited (meet-semilattice top `⊤`, height `2`). -/
inductive ConstVal where
  -- Non-constant / overdefined value (least element in Kildall's meet-semilattice).
  | overdef
  -- Exact statically known integer constant `z`.
  | const (z : Int)
  -- Unvisited / undefined value (greatest element `⊤` in Kildall's meet-semilattice).
  | undef
  deriving DecidableEq, Repr

namespace ConstVal

/-- Partial order on `ConstVal`: `overdef ≤ const z ≤ undef`, distinct constants incomparable. -/
def le : ConstVal → ConstVal → Prop
  | .overdef, _ => True
  | .const a, .const b => a = b
  | .const _, .undef => True
  | .undef, .undef => True
  | _, _ => False

/-- Meet on `ConstVal`: distinct constants meet to `overdef`; `undef` is the identity. -/
def meet : ConstVal → ConstVal → ConstVal
  | .undef, b => b
  | a, .undef => a
  | .overdef, _ => .overdef
  | _, .overdef => .overdef
  | .const a, .const b => if a = b then .const a else .overdef

/-- Finite descending-chain height on `ConstVal`: `overdef ↦ 0`, `const _ ↦ 1`, `undef ↦ 2`. -/
def height : ConstVal → Nat
  | .overdef => 0
  | .const _ => 1
  | .undef => 2

/-- Bounded meet-semilattice instance on `ConstVal` of height `2`. -/
def lat : MeetSemilattice ConstVal where
  le := le
  meet := meet
  top := .undef
  height := height
  decEq := inferInstance
  le_refl a := by cases a <;> simp [le]
  le_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [le] at hab hbc ⊢
    exact hab.trans hbc
  le_antisymm {a b} hab hba := by
    cases a <;> cases b <;> simp [le] at hab hba ⊢
    exact hab
  meet_le_left a b := by
    cases a <;> cases b <;> simp [meet, le]
    rename_i x y
    by_cases h : x = y
    · simp [h]
    · simp [h]
  meet_le_right a b := by
    cases a <;> cases b <;> simp [meet, le]
    rename_i x y
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  le_meet {a b c} hca hcb := by
    cases c <;> cases a <;> cases b <;> simp [meet, le] at hca hcb ⊢
    · subst hca; subst hcb; simp
    · exact hca
    · exact hcb
  le_top a := by cases a <;> simp [le]
  height_lt_of_lt {a b} hle hne := by
    cases a <;> cases b <;> simp [le, height] at hle hne ⊢
    exact False.elim (hne hle)

/-- Abstract integer addition on `ConstVal`: strict in `overdef`, exact on two constants,
propagating `undef` otherwise. -/
def add : ConstVal → ConstVal → ConstVal
  | .overdef, _ => .overdef
  | _, .overdef => .overdef
  | .const a, .const b => .const (a + b)
  | .undef, _ => .undef
  | _, .undef => .undef

/-- Abstract addition `ConstVal.add` is monotone in both arguments. -/
theorem add_monotone {a₁ a₂ b₁ b₂ : ConstVal} (ha : le a₁ a₂) (hb : le b₁ b₂) :
    le (add a₁ b₁) (add a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [le, add] at ha hb ⊢
  subst ha; subst hb; rfl

end ConstVal

/-- Three-variable constant-propagation environment `(x, (y, z))`. -/
abbrev ConstEnv := ConstVal × (ConstVal × ConstVal)

/-- Bounded meet-semilattice on `ConstEnv` of height `6` (`2 + 2 + 2`). -/
def constEnvLat : MeetSemilattice ConstEnv :=
  prodMeetSemilattice ConstVal.lat (prodMeetSemilattice ConstVal.lat ConstVal.lat)

/-- Classic 5-node constant-propagation diamond CFG:
- Node `0` (entry): branches to `1` and `2`,
- Node `1` (left branch): edge `1 → 3` assigns `x := 2; y := 3`,
- Node `2` (right branch): edge `2 → 3` assigns `x := 3; y := 2`,
- Node `3` (join): edge `3 → 4` assigns `z := x + y`,
- Node `4` (exit): terminal node. -/
def constPropCFG : CFG 5 where
  entry := ⟨0, by decide⟩
  succs u :=
    match u.val with
    | 0 => [⟨1, by decide⟩, ⟨2, by decide⟩]
    | 1 => [⟨3, by decide⟩]
    | 2 => [⟨3, by decide⟩]
    | 3 => [⟨4, by decide⟩]
    | _ => []

/-- Edge transfer functions for the constant-propagation diamond CFG. -/
def constPropTransfer (u v : Fin 5) (env : ConstEnv) : ConstEnv :=
  if u.val = 1 ∧ v.val = 3 then (.const 2, .const 3, env.2.2)
  else if u.val = 2 ∧ v.val = 3 then (.const 3, .const 2, env.2.2)
  else if u.val = 3 ∧ v.val = 4 then (env.1, env.2.1, ConstVal.add env.1 env.2.1)
  else env

/-- Complete constant-propagation dataflow framework instance on `constPropCFG`. -/
def constPropDF : DataflowFramework 5 ConstEnv where
  lat := constEnvLat
  cfg := constPropCFG
  transfer := constPropTransfer
  entryFact := (.const 0, .const 0, .const 0)

/-- Every node of `constPropCFG` is reachable from entry node `0`. -/
theorem constPropCFG_allReachable : constPropCFG.AllReachable := by
  intro u
  have h01 : constPropCFG.HasEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have h02 : constPropCFG.HasEdge ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide
  have h13 : constPropCFG.HasEdge ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide
  have h34 : constPropCFG.HasEdge ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
  match u with
  | ⟨0, _⟩ => exact ⟨.nil⟩
  | ⟨1, _⟩ => exact ⟨.snoc .nil h01⟩
  | ⟨2, _⟩ => exact ⟨.snoc .nil h02⟩
  | ⟨3, _⟩ => exact ⟨.snoc (.snoc .nil h01) h13⟩
  | ⟨4, _⟩ => exact ⟨.snoc (.snoc (.snoc .nil h01) h13) h34⟩

/-- Every edge transfer function in `constPropDF` is monotone. -/
theorem constPropDF_isMonotone : constPropDF.IsMonotone := by
  intro u v _ a b hab
  unfold constPropDF constPropTransfer
  dsimp only
  split
  · exact ⟨ConstVal.lat.le_refl _, ConstVal.lat.le_refl _, hab.2.2⟩
  · split
    · exact ⟨ConstVal.lat.le_refl _, ConstVal.lat.le_refl _, hab.2.2⟩
    · split
      · exact ⟨hab.1, hab.2.1, ConstVal.add_monotone hab.1 hab.2.1⟩
      · exact hab

/-- Distributivity strictly fails in `constPropDF` on edge `3 → 4` (`z := x + y`). -/
theorem constPropDF_not_distributive : ¬ constPropDF.IsDistributive := by
  intro hdist
  have h34 : constPropDF.cfg.HasEdge ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
  have heq := hdist ⟨3, by decide⟩ ⟨4, by decide⟩ h34
    (.const 2, .const 3, .const 0) (.const 3, .const 2, .const 0)
  have hcontra : (ConstVal.overdef, ConstVal.overdef, ConstVal.overdef) =
      (ConstVal.overdef, ConstVal.overdef, ConstVal.const 5) := heq
  injection hcontra with _ h2
  injection h2 with _ h3
  exact ConstVal.noConfusion h3

/-- Kernel-verified `MFP` at join node `3`: both `x` and `y` become `overdef` (`⊥`). -/
theorem constProp_mfp_join :
    mfp constPropDF ⟨3, by decide⟩ = (.overdef, .overdef, .const 0) := by
  rfl

/-- Kernel-verified `MFP` at exit node `4`: `z = overdef` (precision lost at the join). -/
theorem constProp_mfp_exit :
    mfp constPropDF ⟨4, by decide⟩ = (.overdef, .overdef, .overdef) := by
  rfl

/-- Exact classification of edges in `constPropCFG` by numeric indices. -/
theorem constPropCFG_edge_cases {u v : Fin 5} (h : constPropCFG.HasEdge u v) :
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 1 ∧ v.val = 3) ∨ (u.val = 2 ∧ v.val = 3) ∨
    (u.val = 3 ∧ v.val = 4) := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  match u, hu, h with
  | 0, _, h =>
    simp only [CFG.HasEdge, constPropCFG, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 1, _, h =>
    simp only [CFG.HasEdge, constPropCFG, List.mem_cons, List.not_mem_nil, or_false] at h
    cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | 2, _, h =>
    simp only [CFG.HasEdge, constPropCFG, List.mem_cons, List.not_mem_nil, or_false] at h
    cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | 3, _, h =>
    simp only [CFG.HasEdge, constPropCFG, List.mem_cons, List.not_mem_nil, or_false] at h
    cases h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | 4, _, h =>
    simp only [CFG.HasEdge, constPropCFG, List.not_mem_nil] at h

/-- Every path from entry `0` to any node `u` in `constPropCFG` yields an exact known fact;
in particular, every path to exit `4` computes `z = const 5`. -/
theorem constProp_pathTransfer_exact :
    ∀ {u : Fin 5} (p : CFGPath constPropDF.cfg constPropDF.cfg.entry u),
      (u.val = 0 → constPropDF.pathTransfer p constPropDF.entryFact =
        (.const 0, .const 0, .const 0)) ∧
      (u.val = 1 → constPropDF.pathTransfer p constPropDF.entryFact =
        (.const 0, .const 0, .const 0)) ∧
      (u.val = 2 → constPropDF.pathTransfer p constPropDF.entryFact =
        (.const 0, .const 0, .const 0)) ∧
      (u.val = 3 →
        constPropDF.pathTransfer p constPropDF.entryFact = (.const 2, .const 3, .const 0) ∨
        constPropDF.pathTransfer p constPropDF.entryFact = (.const 3, .const 2, .const 0)) ∧
      (u.val = 4 →
        constPropDF.pathTransfer p constPropDF.entryFact = (.const 2, .const 3, .const 5) ∨
        constPropDF.pathTransfer p constPropDF.entryFact = (.const 3, .const 2, .const 5))
  | _, .nil => by
    refine ⟨fun _ => rfl, fun h => by simp [constPropDF, constPropCFG] at h,
            fun h => by simp [constPropDF, constPropCFG] at h,
            fun h => by simp [constPropDF, constPropCFG] at h,
            fun h => by simp [constPropDF, constPropCFG] at h⟩
  | w, .snoc (v := v) p h => by
    have ih := constProp_pathTransfer_exact p
    have hcases := constPropCFG_edge_cases h
    rcases hcases with ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
    · refine ⟨fun h0 => by omega, fun _ => ?_, fun h2 => by omega,
              fun h3 => by omega, fun h4 => by omega⟩
      simp only [DataflowFramework.pathTransfer_snoc]
      rw [ih.1 hv]
      simp [constPropDF, constPropTransfer, hv, hw]
    · refine ⟨fun h0 => by omega, fun h1 => by omega, fun _ => ?_,
              fun h3 => by omega, fun h4 => by omega⟩
      simp only [DataflowFramework.pathTransfer_snoc]
      rw [ih.1 hv]
      simp [constPropDF, constPropTransfer, hv, hw]
    · refine ⟨fun h0 => by omega, fun h1 => by omega, fun h2 => by omega,
              fun _ => ?_, fun h4 => by omega⟩
      left
      simp only [DataflowFramework.pathTransfer_snoc]
      rw [ih.2.1 hv]
      simp [constPropDF, constPropTransfer, hv, hw]
    · refine ⟨fun h0 => by omega, fun h1 => by omega, fun h2 => by omega,
              fun _ => ?_, fun h4 => by omega⟩
      right
      simp only [DataflowFramework.pathTransfer_snoc]
      rw [ih.2.2.1 hv]
      simp [constPropDF, constPropTransfer, hv, hw]
    · refine ⟨fun h0 => by omega, fun h1 => by omega, fun h2 => by omega,
              fun h3 => by omega, fun _ => ?_⟩
      rcases ih.2.2.2.1 hv with hleft | hright
      · left
        simp only [DataflowFramework.pathTransfer_snoc]
        rw [hleft]
        simp [constPropDF, constPropTransfer, hv, hw, ConstVal.add]
      · right
        simp only [DataflowFramework.pathTransfer_snoc]
        rw [hright]
        simp [constPropDF, constPropTransfer, hv, hw, ConstVal.add]

/-- Exact `MOP` solution at exit node `4` of `constPropDF`: `(.overdef, .overdef, .const 5)`. -/
theorem constProp_mop_exit :
    constPropDF.mop ⟨4, by decide⟩ = (.overdef, .overdef, .const 5) := by
  have h01 : constPropDF.cfg.HasEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have h02 : constPropDF.cfg.HasEdge ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide
  have h13 : constPropDF.cfg.HasEdge ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide
  have h23 : constPropDF.cfg.HasEdge ⟨2, by decide⟩ ⟨3, by decide⟩ := by decide
  have h34 : constPropDF.cfg.HasEdge ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
  let p1 : CFGPath constPropDF.cfg constPropDF.cfg.entry ⟨4, by decide⟩ :=
    .snoc (.snoc (.snoc .nil h01) h13) h34
  let p2 : CFGPath constPropDF.cfg constPropDF.cfg.entry ⟨4, by decide⟩ :=
    .snoc (.snoc (.snoc .nil h02) h23) h34
  have hp1 : constPropDF.pathTransfer p1 constPropDF.entryFact =
      (.const 2, .const 3, .const 5) := by rfl
  have hp2 : constPropDF.pathTransfer p2 constPropDF.entryFact =
      (.const 3, .const 2, .const 5) := by rfl
  refine constPropDF.lat.le_antisymm ?_ ?_
  · have hle1 : constPropDF.lat.le (constPropDF.mop ⟨4, by decide⟩)
        (.const 2, .const 3, .const 5) := hp1 ▸ constPropDF.mop_le_pathTransfer p1
    have hle2 : constPropDF.lat.le (constPropDF.mop ⟨4, by decide⟩)
        (.const 3, .const 2, .const 5) := hp2 ▸ constPropDF.mop_le_pathTransfer p2
    have hmeet := constPropDF.lat.le_meet hle1 hle2
    exact hmeet
  · refine constPropDF.le_mop_of_forall_paths (fun p => ?_)
    rcases (constProp_pathTransfer_exact p).2.2.2.2 rfl with hleft | hright
    · rw [hleft]; exact ⟨trivial, trivial, rfl⟩
    · rw [hright]; exact ⟨trivial, trivial, rfl⟩

/-- **Flagship Sharpness Theorem (Non-Distributive Constant Propagation `MFP < MOP`):**
Exhibits a finite all-reachable monotone dataflow framework (`constPropDF`) where distributivity
fails and Kildall's `MFP` is strictly weaker than `MOP` at exit node `4`:
`MFP(4).z = overdef` whereas `MOP(4).z = const 5`. -/
theorem kildall_nondistributive_sharpness :
    constPropDF.IsMonotone ∧
    constPropDF.cfg.AllReachable ∧
    ¬ constPropDF.IsDistributive ∧
    constPropDF.lat.lt (mfp constPropDF ⟨4, by decide⟩) (constPropDF.mop ⟨4, by decide⟩) ∧
    (mfp constPropDF ⟨4, by decide⟩).2.2 = .overdef ∧
    (constPropDF.mop ⟨4, by decide⟩).2.2 = .const 5 := by
  refine ⟨constPropDF_isMonotone, constPropCFG_allReachable, constPropDF_not_distributive,
          ?_, ?_, ?_⟩
  · rw [constProp_mfp_exit, constProp_mop_exit]
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    intro heq
    injection heq with _ h2
    injection h2 with _ h3
    exact ConstVal.noConfusion h3
  · rw [constProp_mfp_exit]
  · rw [constProp_mop_exit]

/-! ## Section 3: Generic Bitvector Gen/Kill Frameworks and Verified Compiler Instances -/

/-- Finite bitvector (subset of `Fin k`) represented as a Boolean function `Fin k → Bool`. -/
abbrev BitSet (k : Nat) := Fin k → Bool

/-- Decidable equality on `BitSet k` by pointwise comparison across `List.finRange k`. -/
instance instDecidableEqBitSet (k : Nat) : DecidableEq (BitSet k) := fun a b =>
  if h : (List.finRange k).all (fun i => a i == b i) then
    isTrue (funext (fun i => by
      have hm := List.all_eq_true.mp h i (List.mem_finRange i)
      exact beq_iff_eq.mp hm))
  else
    isFalse (fun heq => by
      apply h
      apply List.all_eq_true.mpr
      intro i _
      simp [heq])

/-- May-analysis bounded meet-semilattice on `BitSet k`:
- `meet` is pointwise Boolean disjunction (`||`, union along converging paths),
- `top` is the empty bitset `fun _ => false`,
- `le a b` means `b ⊆ a` (more facts = lower in Kildall's meet-semilattice),
- `height a` counts `false` bits (`maxHeight = k`). -/
def mayBitSetLat (k : Nat) : MeetSemilattice (BitSet k) where
  le a b := ∀ i : Fin k, b i = true → a i = true
  meet a b := fun i => a i || b i
  top := fun _ => false
  height a := listSum ((List.finRange k).map (fun i => if a i then 0 else 1))
  decEq := instDecidableEqBitSet k
  le_refl _ _ h := h
  le_trans hab hbc i hi := hab i (hbc i hi)
  le_antisymm {a b} hab hba := funext (fun i => by
    cases ha : a i <;> cases hb : b i
    · rfl
    · have := hab i hb; simp [ha] at this
    · have := hba i ha; simp [hb] at this
    · rfl)
  meet_le_left a b i ha := by simp [ha]
  meet_le_right a b i hb := by simp [hb]
  le_meet {a b c} hca hcb i hab := by
    cases ha : a i
    · simp [ha] at hab; exact hcb i hab
    · exact hca i ha
  le_top _ _ h := nomatch h
  height_lt_of_lt {a b} hle hne := by
    have hex : ∃ i : Fin k, a i = true ∧ b i = false := by
      exact Classical.byContradiction (fun hno => by
        apply hne
        funext i
        cases ha : a i <;> cases hb : b i
        · rfl
        · have := hle i hb; simp [ha] at this
        · exact False.elim (hno ⟨i, ha, hb⟩)
        · rfl)
    obtain ⟨i₀, ha₀, hb₀⟩ := hex
    refine listSum_map_lt_of_le_exists_lt _ _ (List.finRange k) ?_ ⟨i₀, List.mem_finRange i₀, ?_⟩
    · intro i _
      cases ha : a i <;> cases hb : b i
      · exact Nat.le_refl 1
      · have := hle i hb; simp [ha] at this
      · decide
      · exact Nat.le_refl 0
    · simp [ha₀, hb₀]

/-- Must-analysis bounded meet-semilattice on `BitSet k`:
- `meet` is pointwise Boolean conjunction (`&&`, intersection along converging paths),
- `top` is the universal bitset `fun _ => true`,
- `le a b` means `a ⊆ b` (fewer guaranteed facts = lower in Kildall's meet-semilattice),
- `height a` counts `true` bits (`maxHeight = k`). -/
def mustBitSetLat (k : Nat) : MeetSemilattice (BitSet k) where
  le a b := ∀ i : Fin k, a i = true → b i = true
  meet a b := fun i => a i && b i
  top := fun _ => true
  height a := listSum ((List.finRange k).map (fun i => if a i then 1 else 0))
  decEq := instDecidableEqBitSet k
  le_refl _ _ h := h
  le_trans hab hbc i hi := hbc i (hab i hi)
  le_antisymm {a b} hab hba := funext (fun i => by
    cases ha : a i <;> cases hb : b i
    · rfl
    · have := hba i hb; simp [ha] at this
    · have := hab i ha; simp [hb] at this
    · rfl)
  meet_le_left a b i hab := by
    cases ha : a i <;> simp [ha] at hab ⊢
  meet_le_right a b i hab := by
    cases hb : b i <;> simp [hb] at hab ⊢
  le_meet {a b c} hca hcb i hc := by simp [hca i hc, hcb i hc]
  le_top _ _ _ := rfl
  height_lt_of_lt {a b} hle hne := by
    have hex : ∃ i : Fin k, a i = false ∧ b i = true := by
      exact Classical.byContradiction (fun hno => by
        apply hne
        funext i
        cases ha : a i <;> cases hb : b i
        · rfl
        · exact False.elim (hno ⟨i, ha, hb⟩)
        · have := hle i ha; simp [hb] at this
        · rfl)
    obtain ⟨i₀, ha₀, hb₀⟩ := hex
    refine listSum_map_lt_of_le_exists_lt _ _ (List.finRange k) ?_ ⟨i₀, List.mem_finRange i₀, ?_⟩
    · intro i _
      cases ha : a i <;> cases hb : b i
      · exact Nat.le_refl 0
      · decide
      · have := hle i ha; simp [hb] at this
      · exact Nat.le_refl 1
    · simp [ha₀, hb₀]

/-- Standard compiler gen/kill bitvector transfer function: `f(s) = gen ∪ (s \ kill)`. -/
def genKillTransfer {k : Nat} (gen kill : BitSet k) (s : BitSet k) : BitSet k :=
  fun i => gen i || (s i && !kill i)

/-- Every gen/kill transfer function is unconditionally distributive over may-analysis (`||`). -/
theorem genKillTransfer_distributive_may {k : Nat} (gen kill : BitSet k) :
    (mayBitSetLat k).Distributive (genKillTransfer gen kill) := by
  intro a b
  funext i
  change (gen i || ((a i || b i) && !kill i)) =
    ((gen i || (a i && !kill i)) || (gen i || (b i && !kill i)))
  cases gen i <;> cases a i <;> cases b i <;> cases kill i <;> rfl

/-- Every gen/kill transfer function is unconditionally distributive over must-analysis (`&&`). -/
theorem genKillTransfer_distributive_must {k : Nat} (gen kill : BitSet k) :
    (mustBitSetLat k).Distributive (genKillTransfer gen kill) := by
  intro a b
  funext i
  change (gen i || ((a i && b i) && !kill i)) =
    ((gen i || (a i && !kill i)) && (gen i || (b i && !kill i)))
  cases gen i <;> cases a i <;> cases b i <;> cases kill i <;> rfl

/-- Helper converting a list of bit indices into a `BitSet k`. -/
def bitSetOfList (k : Nat) (xs : List Nat) : BitSet k :=
  fun i => decide (i.val ∈ xs)

/-- Helper extracting the list of true bit indices of a `BitSet k` for readable `rfl` traces. -/
def bitSetToBools {k : Nat} (s : BitSet k) : List Bool :=
  (List.finRange k).map s

/-! ### Instance A: Reaching Definitions on a Looping Diamond CFG -/

/-- 5-node CFG with entry `0`, loop header `1`, branches `2` and `3`, and latch `4` with a
back-edge `4 → 1` (cyclic graph with infinitely many paths). -/
def reachingDefsCFG : CFG 5 where
  entry := ⟨0, by decide⟩
  succs u :=
    match u.val with
    | 0 => [⟨1, by decide⟩]
    | 1 => [⟨2, by decide⟩, ⟨3, by decide⟩]
    | 2 => [⟨4, by decide⟩]
    | 3 => [⟨4, by decide⟩]
    | _ => [⟨1, by decide⟩]

/-- Gen/kill transfer functions for 4 definitions (`d0, d1` of `x`; `d2, d3` of `y`):
- `0 → 1`: generates `d0` (initial definition of `x`),
- `1 → 2` / `1 → 3`: identity (branch condition),
- `2 → 4`: generates `d1, d2`, kills `d0, d3`,
- `3 → 4`: generates `d3`, kills `d2`,
- `4 → 1`: identity (loop back-edge). -/
def reachingDefsTransfer (u v : Fin 5) : BitSet 4 → BitSet 4 :=
  if u.val = 0 ∧ v.val = 1 then
    genKillTransfer (bitSetOfList 4 [0]) (bitSetOfList 4 [1])
  else if u.val = 2 ∧ v.val = 4 then
    genKillTransfer (bitSetOfList 4 [1, 2]) (bitSetOfList 4 [0, 3])
  else if u.val = 3 ∧ v.val = 4 then
    genKillTransfer (bitSetOfList 4 [3]) (bitSetOfList 4 [2])
  else
    genKillTransfer (bitSetOfList 4 []) (bitSetOfList 4 [])

/-- Complete Reaching Definitions dataflow framework instance on `reachingDefsCFG`. -/
def reachingDefsDF : DataflowFramework 5 (BitSet 4) where
  lat := mayBitSetLat 4
  cfg := reachingDefsCFG
  transfer := reachingDefsTransfer
  entryFact := bitSetOfList 4 []

/-- Every node in `reachingDefsCFG` is reachable from entry `0`. -/
theorem reachingDefsCFG_allReachable : reachingDefsCFG.AllReachable := by
  intro u
  have h01 : reachingDefsCFG.HasEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have h12 : reachingDefsCFG.HasEdge ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
  have h13 : reachingDefsCFG.HasEdge ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide
  have h24 : reachingDefsCFG.HasEdge ⟨2, by decide⟩ ⟨4, by decide⟩ := by decide
  match u with
  | ⟨0, _⟩ => exact ⟨.nil⟩
  | ⟨1, _⟩ => exact ⟨.snoc .nil h01⟩
  | ⟨2, _⟩ => exact ⟨.snoc (.snoc .nil h01) h12⟩
  | ⟨3, _⟩ => exact ⟨.snoc (.snoc .nil h01) h13⟩
  | ⟨4, _⟩ => exact ⟨.snoc (.snoc (.snoc .nil h01) h12) h24⟩

/-- Reaching Definitions is a distributive dataflow framework. -/
theorem reachingDefsDF_isDistributive : reachingDefsDF.IsDistributive := by
  intro u v _
  unfold reachingDefsDF reachingDefsTransfer
  dsimp only
  split
  · exact genKillTransfer_distributive_may _ _
  · split
    · exact genKillTransfer_distributive_may _ _
    · split <;> exact genKillTransfer_distributive_may _ _

/-- **Reaching Definitions Exact Coincidence (`MFP = MOP`):** even with infinitely many cyclic
loop paths, Kildall's worklist solution equals `MOP` at every node. -/
theorem reachingDefs_mfp_eq_mop (u : Fin 5) :
    mfp reachingDefsDF u = reachingDefsDF.mop u :=
  kildall_distributive_coincidence reachingDefsDF
    reachingDefsDF_isDistributive reachingDefsCFG_allReachable u

/-- Kernel-verified `rfl` Reaching Definitions trace across all 5 nodes:
- Node `0` (entry): `[]`
- Node `1` (loop header): `{d0, d1, d2, d3}` (initial `d0` plus loop-carried `d1, d2, d3`)
- Node `2` / `3`: `{d0, d1, d2, d3}`
- Node `4` (join/latch): `{d0, d1, d2, d3}` (`d0` survives along `3 → 4`, `d1, d2` from `2 → 4`,
  `d3` from `3 → 4`). -/
theorem reachingDefs_trace_rfl :
    bitSetToBools (mfp reachingDefsDF ⟨0, by decide⟩) = [false, false, false, false] ∧
    bitSetToBools (mfp reachingDefsDF ⟨1, by decide⟩) = [true, true, true, true] ∧
    bitSetToBools (mfp reachingDefsDF ⟨2, by decide⟩) = [true, true, true, true] ∧
    bitSetToBools (mfp reachingDefsDF ⟨3, by decide⟩) = [true, true, true, true] ∧
    bitSetToBools (mfp reachingDefsDF ⟨4, by decide⟩) = [true, true, true, true] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Instance B: Backward Live Variables via `CFG.reverse` -/

/-- 4-node forward diamond CFG (`0 → {1, 2} → 3`) for Live Variables analysis. -/
def liveForwardCFG : CFG 4 where
  entry := ⟨0, by decide⟩
  succs u :=
    match u.val with
    | 0 => [⟨1, by decide⟩, ⟨2, by decide⟩]
    | 1 => [⟨3, by decide⟩]
    | 2 => [⟨3, by decide⟩]
    | _ => []

/-- Backward CFG obtained by reversing `liveForwardCFG` from exit node `3`. -/
def liveBackwardCFG : CFG 4 :=
  liveForwardCFG.reverse ⟨3, by decide⟩

/-- Backward Live Variables transfer functions over 3 variables (`0 = x`, `1 = y`, `2 = z`):
- Reversed edge `3 → 1` (forward `1 → 3`: `z := x + 1`): `use = {x}`, `def = {z}`,
- Reversed edge `3 → 2` (forward `2 → 3`: `z := y + 1`): `use = {y}`, `def = {z}`,
- Reversed edge `1 → 0` (forward `0 → 1`: `x := 10`): `use = ∅`, `def = {x}`,
- Reversed edge `2 → 0` (forward `0 → 2`: `y := 20`): `use = ∅`, `def = {y}`. -/
def liveVarsTransfer (u v : Fin 4) : BitSet 3 → BitSet 3 :=
  if u.val = 3 ∧ v.val = 1 then
    genKillTransfer (bitSetOfList 3 [0]) (bitSetOfList 3 [2])
  else if u.val = 3 ∧ v.val = 2 then
    genKillTransfer (bitSetOfList 3 [1]) (bitSetOfList 3 [2])
  else if u.val = 1 ∧ v.val = 0 then
    genKillTransfer (bitSetOfList 3 []) (bitSetOfList 3 [0])
  else if u.val = 2 ∧ v.val = 0 then
    genKillTransfer (bitSetOfList 3 []) (bitSetOfList 3 [1])
  else
    genKillTransfer (bitSetOfList 3 []) (bitSetOfList 3 [])

/-- Complete Live Variables backward dataflow framework (`z` live on exit at node `3`). -/
def liveVarsDF : DataflowFramework 4 (BitSet 3) where
  lat := mayBitSetLat 3
  cfg := liveBackwardCFG
  transfer := liveVarsTransfer
  entryFact := bitSetOfList 3 [2]

/-- Every node in `liveBackwardCFG` is backward-reachable from exit node `3`. -/
theorem liveBackwardCFG_allReachable : liveBackwardCFG.AllReachable := by
  intro u
  have h31 : liveBackwardCFG.HasEdge ⟨3, by decide⟩ ⟨1, by decide⟩ := by decide
  have h32 : liveBackwardCFG.HasEdge ⟨3, by decide⟩ ⟨2, by decide⟩ := by decide
  have h10 : liveBackwardCFG.HasEdge ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide
  match u with
  | ⟨3, _⟩ => exact ⟨.nil⟩
  | ⟨1, _⟩ => exact ⟨.snoc .nil h31⟩
  | ⟨2, _⟩ => exact ⟨.snoc .nil h32⟩
  | ⟨0, _⟩ => exact ⟨.snoc (.snoc .nil h31) h10⟩

/-- Live Variables is a distributive dataflow framework. -/
theorem liveVarsDF_isDistributive : liveVarsDF.IsDistributive := by
  intro u v _
  unfold liveVarsDF liveVarsTransfer
  dsimp only
  split
  · exact genKillTransfer_distributive_may _ _
  · split
    · exact genKillTransfer_distributive_may _ _
    · split
      · exact genKillTransfer_distributive_may _ _
      · split <;> exact genKillTransfer_distributive_may _ _

/-- **Live Variables Exact Coincidence (`MFP = MOP`):** backward Kildall worklist coincides with
backward `MOP` at every program point. -/
theorem liveVars_mfp_eq_mop (u : Fin 4) :
    mfp liveVarsDF u = liveVarsDF.mop u :=
  kildall_distributive_coincidence liveVarsDF
    liveVarsDF_isDistributive liveBackwardCFG_allReachable u

/-- Kernel-verified `rfl` Live Variables trace:
- Node `3` (exit): `{z}` live,
- Node `1` (left branch): `{x}` live (`z` defined, `x` used),
- Node `2` (right branch): `{y}` live (`z` defined, `y` used),
- Node `0` (entry): `∅` live (`x` killed along `0 → 1`, `y` killed along `0 → 2`). -/
theorem liveVars_trace_rfl :
    bitSetToBools (mfp liveVarsDF ⟨3, by decide⟩) = [false, false, true] ∧
    bitSetToBools (mfp liveVarsDF ⟨1, by decide⟩) = [true, false, false] ∧
    bitSetToBools (mfp liveVarsDF ⟨2, by decide⟩) = [false, true, false] ∧
    bitSetToBools (mfp liveVarsDF ⟨0, by decide⟩) = [false, false, false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Instance C: Available Expressions (Must-Analysis) on a Diamond CFG -/

/-- Transfer functions for 2 expressions (`e0 = a + b`, `e1 = c + d`) on `liveForwardCFG`:
- `1 → 3`: computes both `e0` and `e1`,
- `2 → 3`: computes only `e0`,
- `0 → 1` and `0 → 2`: identity. -/
def availExprsTransfer (u v : Fin 4) : BitSet 2 → BitSet 2 :=
  if u.val = 1 ∧ v.val = 3 then
    genKillTransfer (bitSetOfList 2 [0, 1]) (bitSetOfList 2 [])
  else if u.val = 2 ∧ v.val = 3 then
    genKillTransfer (bitSetOfList 2 [0]) (bitSetOfList 2 [])
  else
    genKillTransfer (bitSetOfList 2 []) (bitSetOfList 2 [])

/-- Complete Available Expressions must-analysis framework (no expressions available on entry). -/
def availExprsDF : DataflowFramework 4 (BitSet 2) where
  lat := mustBitSetLat 2
  cfg := liveForwardCFG
  transfer := availExprsTransfer
  entryFact := bitSetOfList 2 []

/-- Every node in `liveForwardCFG` is reachable from entry `0`. -/
theorem liveForwardCFG_allReachable : liveForwardCFG.AllReachable := by
  intro u
  have h01 : liveForwardCFG.HasEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have h02 : liveForwardCFG.HasEdge ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide
  have h13 : liveForwardCFG.HasEdge ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide
  match u with
  | ⟨0, _⟩ => exact ⟨.nil⟩
  | ⟨1, _⟩ => exact ⟨.snoc .nil h01⟩
  | ⟨2, _⟩ => exact ⟨.snoc .nil h02⟩
  | ⟨3, _⟩ => exact ⟨.snoc (.snoc .nil h01) h13⟩

/-- Available Expressions is a distributive must-analysis framework. -/
theorem availExprsDF_isDistributive : availExprsDF.IsDistributive := by
  intro u v _
  unfold availExprsDF availExprsTransfer
  dsimp only
  split
  · exact genKillTransfer_distributive_must _ _
  · split <;> exact genKillTransfer_distributive_must _ _

/-- **Available Expressions Exact Coincidence (`MFP = MOP`):** must-analysis worklist equals `MOP`. -/
theorem availExprs_mfp_eq_mop (u : Fin 4) :
    mfp availExprsDF u = availExprsDF.mop u :=
  kildall_distributive_coincidence availExprsDF
    availExprsDF_isDistributive liveForwardCFG_allReachable u

/-- Kernel-verified `rfl` Available Expressions trace: at join node `3`, `e0` (computed on both
branches) is available (`true`), while `e1` (computed only on branch `1`) is not (`false`). -/
theorem availExprs_trace_rfl :
    bitSetToBools (mfp availExprsDF ⟨0, by decide⟩) = [false, false] ∧
    bitSetToBools (mfp availExprsDF ⟨1, by decide⟩) = [false, false] ∧
    bitSetToBools (mfp availExprsDF ⟨2, by decide⟩) = [false, false] ∧
    bitSetToBools (mfp availExprsDF ⟨3, by decide⟩) = [true, false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end PNP.Kildall73DistributiveCoincidenceTheorem
