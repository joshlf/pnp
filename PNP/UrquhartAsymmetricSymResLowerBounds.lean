/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SymmetryRuleResolutionCore
import PNP.KrishnamurthySymResUpperBounds
import PNP.BSWWidthSizeAndExpanderRes
import PNP.BoundaryExpanderKCNFCore
import PNP.DAGResolutionWidthSize
import PNP.ResXorLinearAlgebraCore
import PNP.AC02FregeWRPBarrierCore
import PNP.AC02FregeResXorSim
import PNP.ABSRWAC02UpperBounds
import PNP.AlgebraicProofCore
import PNP.RazTzameretMultilinearPHPCore
import PNP.TC0FregeSimulations
import PNP.PKFregeToFregeCompiler
import PNP.ExtendedResAndPRCore
import PNP.ExtendedResEquivEF
import PNP.DeletionAndSubstitutionRedundancyCore
import PNP.InterferenceDeletionAndSRAtlas

/-!
# Urquhart's (1999) Rigidification, Exponential `Sym-Res` Lower Bounds, and Separations

This module formalizes Urquhart's (1999) rigidification technique for breaking all global CNF
automorphisms while preserving `DAGRes` hardness and algebraic/parity easiness, yielding
unconditional `2^{Ω(n)}` `Sym-Res` lower bounds and exponential separations:

1. **Generic Asymmetric Rigidification Gadget (`rigidifyCNF`, `Section 1`):**
   - Given any `F : CNF n` with max clause width `≤ W` (`2 ≤ W`, `W + 1 ≤ n`), attaches `W + 1`
     fresh marker variables, `n + 1` nested unique-width chain clauses (`W + 1` through
     `W + 1 + n`), and `(W + 1)(W + 2)/2` binary pinning clauses `[⟨M_j, true⟩, ⟨x_r, false⟩]`.
   - Proves: (a) `liftCNF (W + 1) F ⊆ rigidifyCNF W F`, (b) unsatisfiability preservation,
     (c) `DAGRes` projection back to `F` with non-increasing size and width via setting all
     marker variables to `true`, and (d) strict rigidity `IsRigidCNF (rigidifyCNF W F)`
     (`Aut(rigidifyCNF W F) = {id}` modulo clause-set and literal-set equivalence).
2. **Urquhart's Exponential `Sym-Res` Lower Bounds (`Section 2`):**
   - Combines `rigidifyCNF_isRigid` + `symRes_eq_dagRes_of_rigid` + `rigidifyCNF_project_dagRes`
     to prove `urquhart_rigid_tseitin_symRes_exp_lb` (arbitrary connected odd-charged expanders),
     `rigidGridTseitinCNF_symRes_exp_lb` (`2^{Ω(m^2)}`), and `urquhart_symRes_exp_lb` (`2^{Ω(n)}`
     on `rigidExpanderMod2CNF n` for `n ≥ 1208`).
3. **Polynomial Upper Bounds & Unconditional Exponential Separations (`Section 3`):**
   - Lifts `ParityExtendedResProof` and `AC02BoundedProof` along `liftCNF k F ⊆ F'`, and
     constructs a direct `O(n^2)` `PCProof (ZMod 2)` refutation of `rigidExpanderMod2CNF n`.
   - Proves unconditional non-simulation `¬ PSimulates symResSystem S` for
     `S ∈ {Res(⊕), PC_{𝔽₂}, AC⁰[2]-Frege, Frege, EF, ER}`, plus unconditional `p`-incomparability
     between `Sym-Res` and `PC_{𝔽₂}` (`symRes_p_incomparable_pcF2`, using `phpCNF n` in the
     reverse direction via Razborov's exponential `PC` lower bound).
4. **Global Symmetry Breaking in `SR⁻` & Hierarchy Positioning (`Section 4`):**
   - Proves `globalSymBreak_is_srStep`: for every `π ∈ Aut(F)` and literal `l` with
     `π(l) ≠ l, ¬l`, the symmetry-breaking clause `[l.neg, π(l)]` is a single `SRStep` over `F`
     without new variables, and positions `Sym-Res` relative to Buss–Thapen's `SR⁻`/`DRAT⁻`/`SPR⁻`
     and `ER`/`EF`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UrquhartSymRes

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BoundaryExpanderKCNFCore
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier
open PNP.ResXorLinearAlgebraCore hiding f2Dot
open PNP.AlgebraicProofCore
open PNP.RazTzameretMultilinearPHPCore
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.TC0Frege
open PNP.PKFregeToFregeCompiler
open PNP.ExtendedResAndPR
open PNP.BussThapen hiding negLit
open PNP.SymmetryRule
open PNP.KrishnamurthySymRes

/-! ## Section 1: Generic Asymmetric Rigidification Gadget (`rigidifyCNF`) -/

/-- Fresh marker variable `M_j` (`j : Fin (W + 1)`) placed at index `n + j.val` in `Fin (n + (W + 1))`. -/
def markerVar (n W : Nat) (j : Fin (W + 1)) : Fin (n + (W + 1)) :=
  ⟨n + j.val, by omega⟩

/-- Embed an original variable `v : Fin n` into `Fin (n + (W + 1))`. -/
def origVar (n W : Nat) (v : Fin n) : Fin (n + (W + 1)) :=
  Fin.castAdd (W + 1) v

/-- `origVar` and `markerVar` have disjoint images. -/
theorem origVar_ne_markerVar (n W : Nat) (v : Fin n) (j : Fin (W + 1)) :
    origVar n W v ≠ markerVar n W j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [origVar, markerVar, Fin.val_castAdd] at hv
  omega

/-- Injectivity of `markerVar n W`. -/
theorem markerVar_inj (n W : Nat) {j₁ j₂ : Fin (W + 1)}
    (h : markerVar n W j₁ = markerVar n W j₂) : j₁ = j₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [markerVar] at hv
  omega

/-- Injectivity of `origVar n W`. -/
theorem origVar_inj (n W : Nat) {v₁ v₂ : Fin n}
    (h : origVar n W v₁ = origVar n W v₂) : v₁ = v₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [origVar, Fin.castAdd] at hv
  exact hv

/-- Base list of all `W + 1` positive marker literals `[⟨M_0, true⟩, ..., ⟨M_W, true⟩]`. -/
def markerBaseLits (n W : Nat) : Clause (n + (W + 1)) :=
  (List.finRange (W + 1)).map fun j => ⟨markerVar n W j, true⟩

/-- Nested chain clause `C_k` (`0 ≤ k ≤ n`): all `W + 1` positive marker literals followed by the
first `k` positive original literals `⟨x_0, true⟩, ..., ⟨x_{k-1}, true⟩`. -/
def rigidChainClause (n W k : Nat) : Clause (n + (W + 1)) :=
  markerBaseLits n W ++
    ((List.finRange n).filter fun v => decide (v.val < k)).map fun v => ⟨origVar n W v, true⟩

/-- Binary pinning clause `P_{j, r} = [⟨M_j, true⟩, ⟨x_r, false⟩]` for marker `j : Fin (W + 1)`
and original variable `r : Fin n`. -/
def rigidPinClause (n W : Nat) (j : Fin (W + 1)) (r : Fin n) : Clause (n + (W + 1)) :=
  [⟨markerVar n W j, true⟩, ⟨origVar n W r, false⟩]

/-- All `n + 1` nested unique-width chain clauses `C_0, ..., C_n`. -/
def rigidChainCNF (n W : Nat) : CNF (n + (W + 1)) :=
  (List.range (n + 1)).map fun k => rigidChainClause n W k

/-- All `(W + 1)(W + 2)/2` binary pinning clauses `P_{j, r}` (`0 ≤ r ≤ j ≤ W`, requiring `W + 1 ≤ n`). -/
def rigidPinCNF (n W : Nat) : CNF (n + (W + 1)) :=
  (List.finRange (W + 1)).flatMap fun j =>
    ((List.finRange n).filter fun r => decide (r.val ≤ j.val)).map fun r =>
      rigidPinClause n W j r

/-- **Asymmetric Rigidification Gadget (`rigidifyCNF W F`):**
lifts `F : CNF n` into `n + (W + 1)` variables and appends `rigidChainCNF n W` and `rigidPinCNF n W`. -/
def rigidifyCNF {n : Nat} (W : Nat) (F : CNF n) : CNF (n + (W + 1)) :=
  liftCNF (W + 1) F ++ rigidChainCNF n W ++ rigidPinCNF n W

/-- Every clause of `liftCNF (W + 1) F` belongs to `rigidifyCNF W F`. -/
theorem liftCNF_subset_rigidifyCNF {n : Nat} (W : Nat) (F : CNF n) :
    ∀ c ∈ liftCNF (W + 1) F, c ∈ rigidifyCNF W F :=
  fun _ hc => List.mem_append_left _ (List.mem_append_left _ hc)

/-- `rigidifyCNF W F` preserves unsatisfiability of `F`. -/
theorem rigidifyCNF_unsat {n : Nat} (W : Nat) {F : CNF n} (hu : F.Unsatisfiable) :
    (rigidifyCNF W F).Unsatisfiable := by
  intro α
  cases hev : (rigidifyCNF W F).eval α with
  | false => rfl
  | true =>
      exfalso
      let β : Assignment n := fun v => α (origVar n W v)
      have hF : F.eval β = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        have hc_lift : liftClause (W + 1) c ∈ rigidifyCNF W F :=
          liftCNF_subset_rigidifyCNF W F _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        have hcl := (CNF.eval_eq_true_iff _ α).mp hev _ hc_lift
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ α).mp hcl
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        exact (Clause.eval_eq_true_iff c β).mpr ⟨l₀, hl₀, hle⟩
      have hfalse := hu β
      rw [hF] at hfalse
      cases hfalse

/-- Projection map sending original variables `origVar n W v ↦ Sum.inr v` and fixing every fresh
marker variable `markerVar n W j ↦ Sum.inl true`. -/
def rigidProjMap (n W : Nat) (u : Fin (n + (W + 1))) : Sum Bool (Fin n) :=
  if h : u.val < n then Sum.inr ⟨u.val, h⟩ else Sum.inl true

/-- Every clause of `rigidifyCNF W F` not killed by `rigidProjMap n W` projects directly into `F`. -/
theorem rigidProjMap_axiom_ok {n : Nat} (W : Nat) (F : CNF n) :
    ∀ c ∈ rigidifyCNF W F,
      clauseFixedTrue (rigidProjMap n W) c = false →
      projClause (rigidProjMap n W) c ∈ F := by
  intro c hc hnot
  dsimp only [rigidifyCNF] at hc
  have hmarker_true : ∀ j : Fin (W + 1),
      litFixedTrue (rigidProjMap n W) ⟨markerVar n W j, true⟩ = true := fun j => by
    dsimp only [litFixedTrue, rigidProjMap, markerVar]
    have hge : ¬ n + j.val < n := by omega
    simp [hge]
  rcases List.mem_append.mp hc with h12 | hpin
  · rcases List.mem_append.mp h12 with hlift | hchain
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hlift
      have hproj : ∀ d : Clause n, projClause (rigidProjMap n W) (liftClause (W + 1) d) = d := by
        intro d
        induction d with
        | nil => rfl
        | cons l ls ih =>
            have hmap : rigidProjMap n W (Fin.castAdd (W + 1) l.var) = Sum.inr l.var := by
              dsimp only [rigidProjMap]
              have hlt : (Fin.castAdd (W + 1) l.var).val < n := by
                rw [Fin.val_castAdd]; exact l.var.isLt
              simp only [hlt, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (Fin.val_castAdd (W + 1) l.var))
            simp only [projClause, liftClause, liftLit, List.map_cons, List.filterMap_cons, hmap]
            exact congrArg (List.cons l) ih
      rw [hproj c₀]
      exact hc₀
    · exfalso
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hchain
      have hm0 : (⟨markerVar n W ⟨0, Nat.zero_lt_succ W⟩, true⟩ : Lit (n + (W + 1))) ∈
          rigidChainClause n W k :=
        List.mem_append_left _ (List.mem_map.mpr ⟨⟨0, Nat.zero_lt_succ W⟩, List.mem_finRange _, rfl⟩)
      have hft : clauseFixedTrue (rigidProjMap n W) (rigidChainClause n W k) = true :=
        List.any_eq_true.mpr ⟨_, hm0, hmarker_true ⟨0, Nat.zero_lt_succ W⟩⟩
      rw [hft] at hnot
      cases hnot
  · exfalso
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hpin
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
    have hft : clauseFixedTrue (rigidProjMap n W) (rigidPinClause n W j r) = true :=
      List.any_eq_true.mpr ⟨⟨markerVar n W j, true⟩, List.mem_cons_self, hmarker_true j⟩
    rw [hft] at hnot
    cases hnot

/-- **Restriction Projection for `rigidifyCNF` (`rigidifyCNF_project_dagRes`):**
Every `DAGResProof (rigidifyCNF W F)` projects constructively to a `DAGResProof F` of no larger
size and no larger width. -/
theorem rigidifyCNF_project_dagRes {n : Nat} (W : Nat) {F : CNF n}
    (π : DAGResProof (rigidifyCNF W F)) :
    ∃ π' : DAGResProof F, π'.size ≤ π.size ∧ π'.width ≤ π.width :=
  ⟨projectDAGResProof (rigidProjMap n W) (rigidProjMap_axiom_ok W F) π,
   projectDAGResProof_size_and_width_le (rigidProjMap n W) (rigidProjMap_axiom_ok W F) π⟩

private theorem clauseWidth_eq_length_of_nodup {N : Nat} {c : Clause N} (hnd : c.Nodup) :
    clauseWidth c = c.length := by
  apply Nat.le_antisymm
  · exact nodup_length_le_of_subset _ _ (nodup_dedupLits c) (fun x hx => mem_dedupLits.mp hx)
  · exact nodup_length_le_of_subset _ _ hnd (fun x hx => mem_dedupLits.mpr hx)

private theorem clauseWidth_liftClause {n : Nat} (k : Nat) (c : Clause n) :
    clauseWidth (liftClause k c) ≤ clauseWidth c := by
  have hsub : ∀ x ∈ dedupLits (liftClause k c), x ∈ liftClause k (dedupLits c) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hx)
    exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
  have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
  simpa only [liftClause, List.length_map, clauseWidth] using hle

private theorem rigidChainClause_width {n W k : Nat} (hk : k ≤ n) :
    clauseWidth (rigidChainClause n W k) = W + 1 + k := by
  have hnd_base : (markerBaseLits n W).Nodup := by
    dsimp only [markerBaseLits]
    exact (List.nodup_finRange (W + 1)).map fun j₁ j₂ h => by
      injection h with hv _
      exact markerVar_inj n W hv
  let xPart : Clause (n + (W + 1)) :=
    ((List.finRange n).filter fun v => decide (v.val < k)).map fun v => ⟨origVar n W v, true⟩
  have hnd_x : xPart.Nodup := by
    dsimp only [xPart]
    exact ((List.nodup_finRange n).filter _).map fun v₁ v₂ h => by
      injection h with hv _
      exact origVar_inj n W hv
  have hdisj : ∀ l ∈ markerBaseLits n W, l ∉ xPart := by
    intro l hl1 hl2
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl1
    obtain ⟨v, _, heq⟩ := List.mem_map.mp hl2
    injection heq with hv _
    exact origVar_ne_markerVar n W v j hv
  have hnd : (rigidChainClause n W k).Nodup :=
    List.nodup_append.mpr ⟨hnd_base, hnd_x, fun l hl1 l' hl2 heq => hdisj l hl1 (heq ▸ hl2)⟩
  rw [clauseWidth_eq_length_of_nodup hnd]
  dsimp only [rigidChainClause, markerBaseLits]
  rw [List.length_append, List.length_map, List.length_finRange, List.length_map]
  have hfilt_len : ((List.finRange n).filter fun v => decide (v.val < k)).length = k := by
    apply Nat.le_antisymm
    · have hsub : ((List.finRange n).filter fun v => decide (v.val < k)) ⊆
          (List.finRange k).map fun u => ⟨u.val, by omega⟩ := fun v hv => by
        have hlt : v.val < k := of_decide_eq_true (List.mem_filter.mp hv).2
        exact List.mem_map.mpr ⟨⟨v.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩
      have hle := nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hsub
      simpa only [List.length_map, List.length_finRange] using hle
    · have hsub : (List.finRange k).map (fun u : Fin k => (⟨u.val, by omega⟩ : Fin n)) ⊆
          (List.finRange n).filter (fun v => decide (v.val < k)) := fun v hv => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
        exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true u.isLt⟩
      have hnd_k : ((List.finRange k).map (fun u : Fin k => (⟨u.val, by omega⟩ : Fin n))).Nodup :=
        (List.nodup_finRange k).map fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      have hle := nodup_length_le_of_subset _ _ hnd_k hsub
      simpa only [List.length_map, List.length_finRange] using hle
  rw [hfilt_len]

private theorem rigidPinClause_width (n W : Nat) (j : Fin (W + 1)) (r : Fin n) :
    clauseWidth (rigidPinClause n W j r) = 2 := by
  have hne : (⟨markerVar n W j, true⟩ : Lit (n + (W + 1))) ≠ ⟨origVar n W r, false⟩ := fun h => by
    injection h with hv _
    exact origVar_ne_markerVar n W r j hv.symm
  have hnd : (rigidPinClause n W j r).Nodup := by
    dsimp only [rigidPinClause]
    exact List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩
  rw [clauseWidth_eq_length_of_nodup hnd]
  rfl

/-- **Strict Rigidity of `rigidifyCNF W F` (`rigidifyCNF_isRigid`):**
For any `F : CNF n` with `2 ≤ W`, `∀ c ∈ F, clauseWidth c ≤ W`, and `W + 1 ≤ n`, the global
automorphism group of `rigidifyCNF W F` is trivial (`Aut(rigidifyCNF W F) = {id}`). -/
theorem rigidifyCNF_isRigid {n W : Nat} {F : CNF n}
    (hW2 : 2 ≤ W) (hFw : ∀ c ∈ F, clauseWidth c ≤ W) (hWn : W + 1 ≤ n) :
    IsRigidCNF (rigidifyCNF W F) := by
  intro π hπ
  -- Step 1: Every chain clause `C_k` (`k ≤ n`) is the unique clause in `rigidifyCNF W F` of
  -- width `W + 1 + k`, hence is fixed modulo `ClauseEquiv` by `π`.
  have hchain_fixed : ∀ k : Nat, k ≤ n →
      ClauseEquiv (π.actClause (rigidChainClause n W k)) (rigidChainClause n W k) := by
    intro k hk
    have hmem : rigidChainClause n W k ∈ rigidifyCNF W F :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
    obtain ⟨c', hc', heq⟩ := hπ.1 _ hmem
    have hwc' : clauseWidth c' = W + 1 + k := by
      rw [← heq.clauseWidth_eq, SignedPerm.clauseWidth_actClause, rigidChainClause_width hk]
    dsimp only [rigidifyCNF] at hc'
    rcases List.mem_append.mp hc' with h12 | hpin
    · rcases List.mem_append.mp h12 with hlift | hch
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hlift
        have hle := Nat.le_trans (clauseWidth_liftClause (W + 1) c₀) (hFw c₀ hc₀)
        omega
      · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hch
        have hk'_le : k' ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hk')
        rw [rigidChainClause_width hk'_le] at hwc'
        have heqk : k' = k := by omega
        subst heqk
        exact heq
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hpin
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
      rw [rigidPinClause_width] at hwc'
      omega
  -- Step 2: Every original literal `⟨origVar n W v, true⟩` is fixed by `π` (`C_{v+1} \ C_v`).
  have horig_fixed : ∀ v : Fin n, π.actLit ⟨origVar n W v, true⟩ = ⟨origVar n W v, true⟩ := by
    intro v
    have hmem_succ : (⟨origVar n W v, true⟩ : Lit (n + (W + 1))) ∈
        rigidChainClause n W (v.val + 1) :=
      List.mem_append_right _ (List.mem_map.mpr
        ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (Nat.lt_succ_self v.val)⟩, rfl⟩)
    have hnot_cur : (⟨origVar n W v, true⟩ : Lit (n + (W + 1))) ∉
        rigidChainClause n W v.val := by
      intro hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · obtain ⟨j, _, heq⟩ := List.mem_map.mp hm1
        injection heq with hv _
        exact origVar_ne_markerVar n W v j hv.symm
      · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm2
        injection heq with hv _
        have huv : u = v := origVar_inj n W hv
        have hlt : u.val < v.val := of_decide_eq_true (List.mem_filter.mp hu).2
        rw [huv] at hlt
        exact Nat.lt_irrefl _ hlt
    have hin1 : π.actLit ⟨origVar n W v, true⟩ ∈ rigidChainClause n W (v.val + 1) :=
      (hchain_fixed (v.val + 1) v.isLt _).mp (List.mem_map.mpr ⟨_, hmem_succ, rfl⟩)
    have hnin0 : π.actLit ⟨origVar n W v, true⟩ ∉ rigidChainClause n W v.val := by
      intro hm
      have hpre := (hchain_fixed v.val (Nat.le_of_lt v.isLt) _).mpr hm
      obtain ⟨l₀, hl₀, heq⟩ := List.mem_map.mp hpre
      exact hnot_cur ((π.actLit_injective heq) ▸ hl₀)
    rcases List.mem_append.mp hin1 with hm1 | hm2
    · exact False.elim (hnin0 (List.mem_append_left _ hm1))
    · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm2
      have hlt : u.val < v.val + 1 := of_decide_eq_true (List.mem_filter.mp hu).2
      have hge : v.val ≤ u.val := by
        cases hcmp : decide (u.val < v.val) with
        | false => have := of_decide_eq_false hcmp; omega
        | true =>
            exfalso
            have hult : u.val < v.val := of_decide_eq_true hcmp
            have hmem0 : (⟨origVar n W u, true⟩ : Lit (n + (W + 1))) ∈ rigidChainClause n W v.val :=
              List.mem_append_right _ (List.mem_map.mpr
                ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hult⟩, rfl⟩)
            exact hnin0 (heq ▸ hmem0)
      have huv : u = v := Fin.ext (by omega)
      rw [huv] at heq
      exact heq.symm
  -- Step 3: From `C_0`, `π` permutes `{⟨markerVar n W j, true⟩ | j : Fin (W + 1)}`, and binary
  -- pinning clauses `P_{j, r}` force `j ≤ j'` for `π` and `j' ≤ j` for `π⁻¹`, hence `j' = j`.
  have hmarker_le : ∀ (q : SignedPerm (n + (W + 1))), IsCNFAutomorphism (rigidifyCNF W F) q →
      (∀ v : Fin n, q.actLit ⟨origVar n W v, true⟩ = ⟨origVar n W v, true⟩) →
      (∀ l, l ∈ q.actClause (rigidChainClause n W 0) ↔ l ∈ rigidChainClause n W 0) →
      ∀ j : Fin (W + 1), ∃ j' : Fin (W + 1),
        q.actLit ⟨markerVar n W j, true⟩ = ⟨markerVar n W j', true⟩ ∧ j.val ≤ j'.val := by
    intro q hq hq_orig hq_c0 j
    have hm0 : (⟨markerVar n W j, true⟩ : Lit (n + (W + 1))) ∈ rigidChainClause n W 0 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have hin : q.actLit ⟨markerVar n W j, true⟩ ∈ rigidChainClause n W 0 :=
      (hq_c0 _).mp (List.mem_map.mpr ⟨_, hm0, rfl⟩)
    have hnil_x : ((List.finRange n).filter fun v => decide (v.val < 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun v _ => by simp
    dsimp only [rigidChainClause] at hin
    rw [hnil_x, List.map_nil, List.append_nil] at hin
    obtain ⟨j', _, hj'eq⟩ := List.mem_map.mp hin
    refine ⟨j', hj'eq.symm, ?_⟩
    let rj : Fin n := ⟨j.val, by omega⟩
    have hpin_mem : rigidPinClause n W j rj ∈ rigidifyCNF W F := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
      exact List.mem_map.mpr ⟨rj, List.mem_filter.mpr
        ⟨List.mem_finRange rj, decide_eq_true (Nat.le_refl j.val)⟩, rfl⟩
    obtain ⟨c', hc', heqc'⟩ := hq.1 _ hpin_mem
    have hq_neg : q.actLit ⟨origVar n W rj, false⟩ = ⟨origVar n W rj, false⟩ := by
      have h := q.actLit_negLit ⟨origVar n W rj, true⟩
      dsimp only [negLit] at h
      rw [hq_orig rj] at h
      exact h
    have hm_in_c' : (⟨markerVar n W j', true⟩ : Lit (n + (W + 1))) ∈ c' := by
      refine (heqc' _).mp (List.mem_map.mpr ⟨⟨markerVar n W j, true⟩, List.mem_cons_self, ?_⟩)
      exact hj'eq.symm
    have hr_in_c' : (⟨origVar n W rj, false⟩ : Lit (n + (W + 1))) ∈ c' := by
      refine (heqc' _).mp (List.mem_map.mpr
        ⟨⟨origVar n W rj, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, hq_neg⟩)
    have hwc' : clauseWidth c' = 2 := by
      rw [← heqc'.clauseWidth_eq, SignedPerm.clauseWidth_actClause, rigidPinClause_width]
    dsimp only [rigidifyCNF] at hc'
    rcases List.mem_append.mp hc' with h12 | hpin'
    · rcases List.mem_append.mp h12 with hlift | hch
      · exfalso
        obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hlift
        obtain ⟨l₀, _, hl₀eq⟩ := List.mem_map.mp hm_in_c'
        injection hl₀eq with hv _
        exact origVar_ne_markerVar n W l₀.var j' hv
      · exfalso
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hch
        rw [rigidChainClause_width (Nat.lt_succ_iff.mp (List.mem_range.mp hk))] at hwc'
        omega
    · obtain ⟨j'', _, hj''⟩ := List.mem_flatMap.mp hpin'
      obtain ⟨r'', hr'', rfl⟩ := List.mem_map.mp hj''
      have hle'' : r''.val ≤ j''.val := of_decide_eq_true (List.mem_filter.mp hr'').2
      have hjj : j'' = j' := by
        dsimp only [rigidPinClause] at hm_in_c'
        rcases List.mem_cons.mp hm_in_c' with heq1 | hrest
        · injection heq1 with hv _; exact (markerVar_inj n W hv).symm
        · rcases List.mem_cons.mp hrest with heq2 | hnil
          · injection heq2 with hv _; exact False.elim (origVar_ne_markerVar n W r'' j' hv.symm)
          · cases hnil
      have hrr : r'' = rj := by
        dsimp only [rigidPinClause] at hr_in_c'
        rcases List.mem_cons.mp hr_in_c' with heq1 | hrest
        · injection heq1 with hv _; exact False.elim (origVar_ne_markerVar n W rj j'' hv)
        · rcases List.mem_cons.mp hrest with heq2 | hnil
          · injection heq2 with hv _; exact (origVar_inj n W hv).symm
          · cases hnil
      rw [hjj, hrr] at hle''
      exact hle''
  have hinv_orig : ∀ v : Fin n, π.invPerm.actLit ⟨origVar n W v, true⟩ = ⟨origVar n W v, true⟩ := by
    intro v
    have h := congrArg π.invPerm.actLit (horig_fixed v)
    simpa only [SignedPerm.invPerm_actLit] using h.symm
  have hinv_c0 : ClauseEquiv (π.invPerm.actClause (rigidChainClause n W 0)) (rigidChainClause n W 0) := by
    intro l
    have h := hchain_fixed 0 (Nat.zero_le n) (π.actLit l)
    rw [SignedPerm.mem_actClause_iff, SignedPerm.invPerm_actLit] at h
    rw [SignedPerm.mem_actClause_iff, SignedPerm.invPerm_invPerm]
    exact h.symm
  have hmarker_fixed : ∀ j : Fin (W + 1),
      π.actLit ⟨markerVar n W j, true⟩ = ⟨markerVar n W j, true⟩ := by
    intro j
    obtain ⟨j', hj'eq, hle1⟩ := hmarker_le π hπ horig_fixed (hchain_fixed 0 (Nat.zero_le n)) j
    obtain ⟨j'', hj''eq, hle2⟩ := hmarker_le π.invPerm hπ.invPerm hinv_orig hinv_c0 j'
    have hback : π.invPerm.actLit ⟨markerVar n W j', true⟩ = ⟨markerVar n W j, true⟩ := by
      have h := congrArg π.invPerm.actLit hj'eq
      simpa only [SignedPerm.invPerm_actLit] using h.symm
    rw [hback] at hj''eq
    injection hj''eq with hv _
    have hjj'' : j = j'' := markerVar_inj n W hv
    have heq : j' = j := Fin.ext (by rw [← hjj''] at hle2; omega)
    rw [heq] at hj'eq
    exact hj'eq
  -- Step 4: Every variable `u : Fin (n + (W + 1))` has `π.actLit ⟨u, true⟩ = ⟨u, true⟩`, so `π = id`.
  have hall_fixed : ∀ u : Fin (n + (W + 1)), π.actLit ⟨u, true⟩ = ⟨u, true⟩ := by
    intro u
    cases hcmp : decide (u.val < n) with
    | true =>
        have hlt : u.val < n := of_decide_eq_true hcmp
        have hu : u = origVar n W ⟨u.val, hlt⟩ := Fin.ext rfl
        rw [hu]
        exact horig_fixed ⟨u.val, hlt⟩
    | false =>
        have hge : n ≤ u.val := by have := of_decide_eq_false hcmp; omega
        let j : Fin (W + 1) := ⟨u.val - n, by omega⟩
        have hu : u = markerVar n W j := Fin.ext (by dsimp only [markerVar, j]; omega)
        rw [hu]
        exact hmarker_fixed j
  refine SignedPerm.ext (fun u => ?_) (fun u => ?_)
  · have h := congrArg Lit.var (hall_fixed u)
    exact h
  · have h := congrArg Lit.sign (hall_fixed u)
    dsimp only [SignedPerm.actLit, SignedPerm.id] at h ⊢
    cases hf : π.flip u with
    | false => rfl
    | true => rw [hf] at h; cases h

/-- Polynomial upper bound on `cnfSize (rigidifyCNF W F)`. -/
theorem cnfSize_rigidifyCNF_le {n : Nat} (W : Nat) (F : CNF n) :
    cnfSize (rigidifyCNF W F) ≤
      cnfSize F + (n + 1) * (W + n + 2) + (W + 1) * n * 3 := by
  dsimp only [rigidifyCNF]
  rw [cnfSize_append, cnfSize_append]
  have hlift : cnfSize (liftCNF (W + 1) F) = cnfSize F := by
    dsimp only [liftCNF]
    induction F with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.map_cons, cnfSize, liftClause, List.length_map, ih]
  have hchain : cnfSize (rigidChainCNF n W) ≤ (n + 1) * (W + n + 2) := by
    have hle := cnfSize_le (W + n + 2) (rigidChainCNF n W) fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      dsimp only [rigidChainClause, markerBaseLits]
      rw [List.length_append, List.length_map, List.length_finRange, List.length_map]
      have hf : ((List.finRange n).filter fun v => decide (v.val < k)).length ≤ n := by
        calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
          _ = n := List.length_finRange
      omega
    have hlen : (rigidChainCNF n W).length = n + 1 := by simp [rigidChainCNF]
    rw [hlen] at hle
    exact hle
  have hpin : cnfSize (rigidPinCNF n W) ≤ (W + 1) * n * 3 := by
    have hle := cnfSize_le 3 (rigidPinCNF n W) fun c hc => by
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
      exact Nat.le_refl 3
    have hlen : (rigidPinCNF n W).length ≤ (W + 1) * n := by
      dsimp only [rigidPinCNF]
      have hfm : ∀ (js : List (Fin (W + 1))),
          (js.flatMap fun j =>
            ((List.finRange n).filter fun r => decide (r.val ≤ j.val)).map
              (fun r => rigidPinClause n W j r)).length ≤ js.length * n := by
        intro js
        induction js with
        | nil => simp
        | cons j rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
              Nat.succ_mul]
            have hf : ((List.finRange n).filter fun r => decide (r.val ≤ j.val)).length ≤ n := by
              calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
                _ = n := List.length_finRange
            omega
      simpa only [List.length_finRange] using hfm (List.finRange (W + 1))
    exact Nat.le_trans hle (Nat.mul_le_mul_right 3 hlen)
  omega

/-! ## Section 2: Urquhart's (1999) Exponential `Sym-Res` Lower Bounds -/

/-- Rigidified Tseitin formula on a bounded-degree (`≤ D`) graph `G` with charge `charge`. -/
def rigidTseitinCNF (D : Nat) (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    CNF (G.numE + (D + 1)) :=
  rigidifyCNF D (tseitinCNF G charge)

/-- **Urquhart's (1999) General Rigid Expander Tseitin `Sym-Res` Lower Bound
(`urquhart_rigid_tseitin_symRes_exp_lb`):**
For any connected, odd-charged, bounded-degree (`≤ D`, `2 ≤ D`, `D + 1 ≤ G.numE`) expander
`TseitinGraph G`, `rigidTseitinCNF D G charge` is rigid (`Aut = {id}`), unsatisfiable, and every
`SymResProof (rigidTseitinCNF D G charge)` has size `≥ 2 ^ ((E_exp - D) ^ 2 / (8 * G.numE))`. -/
theorem urquhart_rigid_tseitin_symRes_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hD2 : 2 ≤ D) (hDE : D + 1 ≤ G.numE)
    (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length) :
    IsRigidCNF (rigidTseitinCNF D G charge) ∧
    (rigidTseitinCNF D G charge).Unsatisfiable ∧
    ∀ π : SymResProof (rigidTseitinCNF D G charge),
      2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size := by
  have hcw : ∀ c ∈ tseitinCNF G charge, clauseWidth c ≤ D := fun c hc =>
    Nat.le_trans (clauseWidth_le_cnfWidth hc) (tseitinCNF_width_le G charge D hdeg)
  have hrig : IsRigidCNF (rigidTseitinCNF D G charge) :=
    rigidifyCNF_isRigid hD2 hcw hDE
  refine ⟨hrig, rigidifyCNF_unsat D (tseitinCNF_unsat G charge hodd), fun π => ?_⟩
  obtain ⟨πDag, hszDag, _⟩ := symRes_eq_dagRes_of_rigid hrig π
  obtain ⟨πBase, hszBase, _⟩ := rigidifyCNF_project_dagRes D πDag
  have hlb := tseitin_dag_resolution_exp_lower_bound G charge hconn hodd hV D E_exp hdeg hexp πBase
  exact Nat.le_trans hlb (Nat.le_trans hszBase (Nat.le_of_eq hszDag))

/-- Concrete rigidified 4D-grid Tseitin formula (`D = 8`, `m ≥ 2`). -/
def rigidGridTseitinCNF (m : Nat) (hm : 2 ≤ m) : CNF ((grid4Graph m hm).numE + 9) :=
  rigidifyCNF 8 (gridTseitinCNF m hm)

/-- **Exponential `2^{Ω(m^2)}` `Sym-Res` Lower Bound on `rigidGridTseitinCNF m hm`:**
for every `2 ≤ m`, `rigidGridTseitinCNF m hm` is strictly rigid (`Aut = {id}`) and every
`SymResProof (rigidGridTseitinCNF m hm)` has size at least `2 ^ (m ^ 2 / 4096)`. -/
theorem rigidGridTseitinCNF_symRes_exp_lb (m : Nat) (hm : 2 ≤ m) :
    IsRigidCNF (rigidGridTseitinCNF m hm) ∧
    (rigidGridTseitinCNF m hm).Unsatisfiable ∧
    ∀ π : SymResProof (rigidGridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ π.size := by
  have hnumE : 9 ≤ (grid4Graph m hm).numE := by
    dsimp only [grid4Graph, grid4NumE]
    have h1 : 2 * (2 * (2 * (2 - 1))) ≤ m * (m * (m * (m - 1))) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul hm (Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)))
    omega
  have hcw : ∀ c ∈ gridTseitinCNF m hm, clauseWidth c ≤ 8 := fun c hc =>
    Nat.le_trans (clauseWidth_le_cnfWidth hc)
      (tseitinCNF_width_le (grid4Graph m hm) (grid4OddCharge m hm) 8 (grid4_maxDeg_le_8 m hm))
  have hrig : IsRigidCNF (rigidGridTseitinCNF m hm) :=
    rigidifyCNF_isRigid (by decide) hcw hnumE
  refine ⟨hrig, rigidifyCNF_unsat 8 (gridTseitin_unsat m hm).1, fun π => ?_⟩
  obtain ⟨πDag, hszDag, _⟩ := symRes_eq_dagRes_of_rigid hrig π
  obtain ⟨πBase, hszBase, _⟩ := rigidifyCNF_project_dagRes 8 πDag
  have hlb := gridTseitin_dag_resolution_lower_bound m hm πBase
  exact Nat.le_trans hlb (Nat.le_trans hszBase (Nat.le_of_eq hszDag))

/-- Concrete rigidified boundary-expander `Mod_2` linear-system CNF (`rigidExpanderMod2CNF n`):
adds only `9` marker variables (`W = 8`) to `expanderMod2CNF n`. -/
def rigidExpanderMod2CNF (n : Nat) : CNF (n + 9) :=
  rigidifyCNF 8 (expanderMod2CNF n)

/-- **Urquhart's (1999) Unconditional `2^{Ω(n)}` `Sym-Res` Lower Bound (`urquhart_symRes_exp_lb`):**
For every `1208 ≤ n`, `rigidExpanderMod2CNF n` is strictly rigid (`Aut = {id}`), unsatisfiable,
and every `π : SymResProof (rigidExpanderMod2CNF n)` satisfies
`2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size` and
`2 * ((n / 604) / 2 + 1) ≤ π.width`. -/
theorem urquhart_symRes_exp_lb {n : Nat} (hn : 1208 ≤ n) :
    IsRigidCNF (rigidExpanderMod2CNF n) ∧
    (rigidExpanderMod2CNF n).Unsatisfiable ∧
    (∀ π : SymResProof (rigidExpanderMod2CNF n), 2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
    (∀ π : SymResProof (rigidExpanderMod2CNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size) := by
  have hcw : ∀ c ∈ expanderMod2CNF n, clauseWidth c ≤ 8 := fun c hc =>
    Nat.le_trans (clauseWidth_le_cnfWidth hc) ((expanderMod2CNF_props n).2.2.1 (by omega))
  have hrig : IsRigidCNF (rigidExpanderMod2CNF n) :=
    rigidifyCNF_isRigid (by decide) hcw (by omega)
  refine ⟨hrig, rigidifyCNF_unsat 8 (expanderMod2CNF_unsat n), fun π => ?_, fun π => ?_⟩
  · obtain ⟨πDag, _, hwDag⟩ := symRes_eq_dagRes_of_rigid hrig π
    obtain ⟨πBase, _, hwBase⟩ := rigidifyCNF_project_dagRes 8 πDag
    have hlb := (expanderMod2CNF_dagRes_lower_bound hn).1 πBase
    exact Nat.le_trans hlb (Nat.le_trans hwBase hwDag)
  · obtain ⟨πDag, hszDag, _⟩ := symRes_eq_dagRes_of_rigid hrig π
    obtain ⟨πBase, hszBase, _⟩ := rigidifyCNF_project_dagRes 8 πDag
    have hlb := (expanderMod2CNF_dagRes_lower_bound hn).2 πBase
    exact Nat.le_trans hlb (Nat.le_trans hszBase (Nat.le_of_eq hszDag))

/-- Polynomial upper bound on `cnfSize (rigidExpanderMod2CNF n)` (`≤ 5000 * (n + 2) ^ 2`). -/
theorem cnfSize_rigidExpanderMod2CNF_le {n : Nat} (hn : 8 ≤ n) :
    cnfSize (rigidExpanderMod2CNF n) ≤ 5000 * (n + 2) ^ 2 := by
  have hbase : cnfSize (expanderMod2CNF n) ≤ (512 * n + 1) * 9 := by
    have h1 := cnfSize_le 9 (expanderMod2CNF n) fun c hc => by
      have := (expanderMod2CNF_props n).2.1 hn c hc
      omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right 9 (expanderMod2CNF_props n).2.2.2)
  have hrig := cnfSize_rigidifyCNF_le 8 (expanderMod2CNF n)
  have hsq : (n + 2) ^ 2 = (n + 2) * (n + 2) := Nat.pow_two (n + 2)
  have hlin : (n + 1) * (8 + n + 2) ≤ 2 * (n + 2) ^ 2 := by
    rw [hsq]
    have h1 : 8 + n + 2 ≤ 2 * (n + 2) := by omega
    calc (n + 1) * (8 + n + 2) ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul (by omega) h1
      _ = 2 * ((n + 2) * (n + 2)) := by ac_rfl
  have hquad : n + 2 ≤ (n + 2) ^ 2 := by
    rw [hsq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [rigidExpanderMod2CNF]
  omega

/-! ## Section 3: Polynomial Upper Bounds & Unconditional Exponential Separations -/

/-- Lift a `DAGResStep n` into `n + k` variables via `Fin.castAdd k`. -/
def liftDAGStep {n : Nat} (k : Nat) : DAGResStep n → DAGResStep (n + k)
  | .axiomClause c => .axiomClause (liftClause k c)
  | .weaken idx c => .weaken idx (liftClause k c)
  | .resolve v iL iR c => .resolve (Fin.castAdd k v) iL iR (liftClause k c)

/-- Lift a `ParityExtendedStep n` into `n + k` variables via `Fin.castAdd k`. -/
def liftParityStep {n : Nat} (k : Nat) : ParityExtendedStep n → ParityExtendedStep (n + k)
  | .clauseStep s => .clauseStep (liftDAGStep k s)
  | .parityFromCNF vs rhs => .parityFromCNF (vs.map (Fin.castAdd k)) rhs
  | .parityAdd i j vs rhs => .parityAdd i j (vs.map (Fin.castAdd k)) rhs
  | .contraFromXor i => .contraFromXor i

/-- Lift a `ProofLine n` into `n + k` variables. -/
def liftProofLine {n : Nat} (k : Nat) : ProofLine n → ProofLine (n + k)
  | .inl c => .inl (liftClause k c)
  | .inr eq => .inr ⟨eq.vars.map (Fin.castAdd k), eq.rhs⟩

private theorem liftParityStep_line {n : Nat} (k : Nat) (s : ParityExtendedStep n) :
    (liftParityStep k s).line = liftProofLine k s.line := by
  cases s with
  | clauseStep ds => cases ds <;> rfl
  | parityFromCNF vs rhs => rfl
  | parityAdd i j vs rhs => rfl
  | contraFromXor i => rfl

private theorem parityClausesAux_map_castAdd {n : Nat} (k : Nat) :
    ∀ (vs : List (Fin n)) (rhs : Bool),
      parityClausesAux (vs.map (Fin.castAdd k)) rhs =
        (parityClausesAux vs rhs).map (liftClause k)
  | [], false => rfl
  | [], true => rfl
  | v :: vs, rhs => by
      simp only [List.map_cons, parityClausesAux, List.map_append, List.map_map,
        parityClausesAux_map_castAdd k vs (!rhs), parityClausesAux_map_castAdd k vs rhs]
      rfl

private theorem countEq_map_castAdd {n : Nat} (k : Nat) (xs : List (Fin n)) (u : Fin n) :
    countEq (xs.map (Fin.castAdd k)) (Fin.castAdd k u) = countEq xs u := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, countEq, ih]
      have hiff : (Fin.castAdd k x = Fin.castAdd k u) ↔ (x = u) :=
        ⟨fun h => Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h), fun h => h ▸ rfl⟩
      by_cases h : x = u
      · subst h; simp
      · have h' : Fin.castAdd k x ≠ Fin.castAdd k u := fun heq => h (hiff.mp heq)
        simp [h, h']

private theorem countEq_map_castAdd_hi {n : Nat} (k : Nat) (xs : List (Fin n))
    (w : Fin (n + k)) (hw : n ≤ w.val) :
    countEq (xs.map (Fin.castAdd k)) w = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      have hne : Fin.castAdd k x ≠ w := fun h => by
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        omega
      simp [countEq, hne, ih]

private theorem finRange_add_split (n k : Nat) :
    List.finRange (n + k) =
      (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    apply Fin.ext
    rw [List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      simp only [List.length_map, List.length_finRange, Fin.val_natAdd]
      exact (Nat.add_sub_of_le (Nat.le_of_not_lt hi)).symm

private theorem parityCancel_map_castAdd {n : Nat} (k : Nat) (xs : List (Fin n)) :
    parityCancel (n + k) (xs.map (Fin.castAdd k)) = (parityCancel n xs).map (Fin.castAdd k) := by
  dsimp only [parityCancel]
  rw [finRange_add_split, List.filter_append]
  have hhi : ((List.finRange k).map (Fin.natAdd n)).filter
      (fun v => countEq (xs.map (Fin.castAdd k)) v % 2 == 1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    have hc := countEq_map_castAdd_hi k xs (Fin.natAdd n j) (by simp)
    rw [hc]; decide
  rw [hhi, List.append_nil, List.filter_map]
  congr 1
  apply List.filter_congr
  intro u _
  dsimp only [Function.comp]
  rw [countEq_map_castAdd]

private theorem liftParityStep_isValid {n : Nat} (k : Nat) {F : CNF n} {F' : CNF (n + k)}
    (hsub : ∀ c ∈ liftCNF k F, c ∈ F') (prev : List (ProofLine n)) (s : ParityExtendedStep n)
    (hs : s.isValid F prev = true) :
    (liftParityStep k s).isValid F' (prev.map (liftProofLine k)) = true := by
  cases s with
  | clauseStep ds =>
      cases ds with
      | axiomClause c =>
          dsimp only [liftParityStep, liftDAGStep, ParityExtendedStep.isValid] at hs ⊢
          exact decide_eq_true (hsub _ (List.mem_map.mpr ⟨c, decide_eq_true_eq.mp hs, rfl⟩))
      | weaken idx c =>
          dsimp only [liftParityStep, liftDAGStep, ParityExtendedStep.isValid] at hs ⊢
          rw [List.getElem?_map]
          cases hget : prev[idx]? with
          | none => rw [hget] at hs; cases hs
          | some pl =>
              rw [hget] at hs
              cases pl with
              | inr _ => cases hs
              | inl c₀ =>
                  simp only [Option.map_some, liftProofLine, liftClause, List.all_map,
                    List.all_eq_true, Function.comp, decide_eq_true_eq] at hs ⊢
                  intro l hl
                  exact decide_eq_true (List.mem_map.mpr ⟨l, hs l hl, rfl⟩)
      | resolve v iL iR c =>
          dsimp only [liftParityStep, liftDAGStep, ParityExtendedStep.isValid] at hs ⊢
          rw [List.getElem?_map, List.getElem?_map]
          cases hL : prev[iL]? with
          | none => rw [hL] at hs; cases hs
          | some plL =>
              cases hR : prev[iR]? with
              | none => rw [hL, hR] at hs; cases plL <;> cases hs
              | some plR =>
                  rw [hL, hR] at hs
                  cases plL with
                  | inr _ => cases hs
                  | inl cL =>
                      cases plR with
                      | inr _ => cases hs
                      | inl cR =>
                          simp only [Option.map_some, liftProofLine, Bool.and_eq_true,
                            List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
                          refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hs.1.1.1, rfl⟩,
                            List.mem_map.mpr ⟨⟨v, false⟩, hs.1.1.2, rfl⟩⟩, ?_⟩, ?_⟩
                          · intro lt hlt
                            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlt
                            rcases hs.1.2 l₀ hl₀ with rfl | hmem
                            · exact Or.inl rfl
                            · exact Or.inr (List.mem_map.mpr ⟨l₀, hmem, rfl⟩)
                          · intro lt hlt
                            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlt
                            rcases hs.2 l₀ hl₀ with rfl | hmem
                            · exact Or.inl rfl
                            · exact Or.inr (List.mem_map.mpr ⟨l₀, hmem, rfl⟩)
  | parityFromCNF vs rhs =>
      dsimp only [liftParityStep, ParityExtendedStep.isValid] at hs ⊢
      rw [parityClausesAux_map_castAdd, List.all_map, List.all_eq_true]
      intro c hc
      dsimp only [Function.comp]
      have hmem := decide_eq_true_eq.mp (List.all_eq_true.mp hs c hc)
      exact decide_eq_true (hsub _ (List.mem_map.mpr ⟨c, hmem, rfl⟩))
  | parityAdd i j vs rhs =>
      dsimp only [liftParityStep, ParityExtendedStep.isValid] at hs ⊢
      rw [List.getElem?_map, List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some pl1 =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hs; cases pl1 <;> cases hs
          | some pl2 =>
              rw [hi, hj] at hs
              cases pl1 with
              | inl _ => cases hs
              | inr e1 =>
                  cases pl2 with
                  | inl _ => cases hs
                  | inr e2 =>
                      simp only [Option.map_some, liftProofLine, Bool.and_eq_true,
                        decide_eq_true_eq] at hs ⊢
                      refine ⟨?_, hs.2⟩
                      rw [← List.map_append, parityCancel_map_castAdd, hs.1]
  | contraFromXor i =>
      dsimp only [liftParityStep, ParityExtendedStep.isValid] at hs ⊢
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some pl =>
          rw [hi] at hs
          cases pl with
          | inl _ => cases hs
          | inr eq =>
              simp only [Option.map_some, liftProofLine, Bool.and_eq_true,
                decide_eq_true_eq] at hs ⊢
              rw [hs]
              rfl

/-- **Variable-Lift + Subset Embedding for `ParityExtendedResProof`:**
lifts any `ParityExtendedResProof F` into any superset `F' ⊇ liftCNF k F` with identical size. -/
def liftParityExtendedResProof {n : Nat} (k : Nat) {F : CNF n} {F' : CNF (n + k)}
    (hsub : ∀ c ∈ liftCNF k F, c ∈ F') (π : ParityExtendedResProof F) :
    ParityExtendedResProof F' := by
  have hval : ∀ (ss : List (ParityExtendedStep n)) (prev : List (ProofLine n)),
      parityExtStepsValid F prev ss = true →
      parityExtStepsValid F' (prev.map (liftProofLine k)) (ss.map (liftParityStep k)) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev hv
        dsimp only [parityExtStepsValid] at hv
        rw [Bool.and_eq_true] at hv
        simp only [List.map_cons, parityExtStepsValid, Bool.and_eq_true]
        refine ⟨liftParityStep_isValid k hsub prev s hv.1, ?_⟩
        rw [liftParityStep_line, ← List.map_singleton, ← List.map_append]
        exact ih (prev ++ [s.line]) hv.2
  refine ⟨π.steps.map (liftParityStep k), hval π.steps [] π.valid,
    fun h => π.nonempty (List.map_eq_nil_iff.mp h), ?_⟩
  rw [List.getLast_map, liftParityStep_line, π.last_nil]
  rfl

/-- Lift an `AC02Formula n` into `n + k` variables via `Fin.castAdd k`. -/
def liftAC02Formula {n : Nat} (k : Nat) : AC02Formula n → AC02Formula (n + k)
  | .var v => .var (Fin.castAdd k v)
  | .const b => .const b
  | .neg φ => .neg (liftAC02Formula k φ)
  | .andList fs => .andList (fs.map (liftAC02Formula k))
  | .orList fs => .orList (fs.map (liftAC02Formula k))
  | .xorList fs => .xorList (fs.map (liftAC02Formula k))

private theorem liftAC02Formula_injective {n : Nat} (k : Nat) :
    ∀ {φ ψ : AC02Formula n}, liftAC02Formula k φ = liftAC02Formula k ψ → φ = ψ
  | .var v, .var w, h => by
      simp only [liftAC02Formula, AC02Formula.var.injEq] at h
      exact congrArg AC02Formula.var (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h))
  | .const b, .const c, h => by
      simp only [liftAC02Formula, AC02Formula.const.injEq] at h
      exact congrArg AC02Formula.const h
  | .neg φ, .neg ψ, h => by
      simp only [liftAC02Formula, AC02Formula.neg.injEq] at h
      exact congrArg AC02Formula.neg (liftAC02Formula_injective k h)
  | .andList fs, .andList gs, h => by
      simp only [liftAC02Formula, AC02Formula.andList.injEq] at h
      have hfg : ∀ (xs ys : List (AC02Formula n)),
          (∀ x ∈ xs, ∀ y, liftAC02Formula k x = liftAC02Formula k y → x = y) →
          xs.map (liftAC02Formula k) = ys.map (liftAC02Formula k) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys _ hEq; cases ys with | nil => rfl | cons _ _ => cases hEq
        | cons x xs' ih =>
            intro ys hinj hEq
            cases ys with
            | nil => cases hEq
            | cons y ys' =>
                simp only [List.map_cons, List.cons.injEq] at hEq
                exact congrArg₂ List.cons (hinj x List.mem_cons_self y hEq.1)
                  (ih ys' (fun a ha => hinj a (List.mem_cons_of_mem _ ha)) hEq.2)
      exact congrArg AC02Formula.andList
        (hfg fs gs (fun x _ y hy => liftAC02Formula_injective k hy) h)
  | .orList fs, .orList gs, h => by
      simp only [liftAC02Formula, AC02Formula.orList.injEq] at h
      have hfg : ∀ (xs ys : List (AC02Formula n)),
          (∀ x ∈ xs, ∀ y, liftAC02Formula k x = liftAC02Formula k y → x = y) →
          xs.map (liftAC02Formula k) = ys.map (liftAC02Formula k) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys _ hEq; cases ys with | nil => rfl | cons _ _ => cases hEq
        | cons x xs' ih =>
            intro ys hinj hEq
            cases ys with
            | nil => cases hEq
            | cons y ys' =>
                simp only [List.map_cons, List.cons.injEq] at hEq
                exact congrArg₂ List.cons (hinj x List.mem_cons_self y hEq.1)
                  (ih ys' (fun a ha => hinj a (List.mem_cons_of_mem _ ha)) hEq.2)
      exact congrArg AC02Formula.orList
        (hfg fs gs (fun x _ y hy => liftAC02Formula_injective k hy) h)
  | .xorList fs, .xorList gs, h => by
      simp only [liftAC02Formula, AC02Formula.xorList.injEq] at h
      have hfg : ∀ (xs ys : List (AC02Formula n)),
          (∀ x ∈ xs, ∀ y, liftAC02Formula k x = liftAC02Formula k y → x = y) →
          xs.map (liftAC02Formula k) = ys.map (liftAC02Formula k) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys _ hEq; cases ys with | nil => rfl | cons _ _ => cases hEq
        | cons x xs' ih =>
            intro ys hinj hEq
            cases ys with
            | nil => cases hEq
            | cons y ys' =>
                simp only [List.map_cons, List.cons.injEq] at hEq
                exact congrArg₂ List.cons (hinj x List.mem_cons_self y hEq.1)
                  (ih ys' (fun a ha => hinj a (List.mem_cons_of_mem _ ha)) hEq.2)
      exact congrArg AC02Formula.xorList
        (hfg fs gs (fun x _ y hy => liftAC02Formula_injective k hy) h)
  | .var _, .const _, h | .var _, .neg _, h | .var _, .andList _, h
  | .var _, .orList _, h | .var _, .xorList _, h
  | .const _, .var _, h | .const _, .neg _, h | .const _, .andList _, h
  | .const _, .orList _, h | .const _, .xorList _, h
  | .neg _, .var _, h | .neg _, .const _, h | .neg _, .andList _, h
  | .neg _, .orList _, h | .neg _, .xorList _, h
  | .andList _, .var _, h | .andList _, .const _, h | .andList _, .neg _, h
  | .andList _, .orList _, h | .andList _, .xorList _, h
  | .orList _, .var _, h | .orList _, .const _, h | .orList _, .neg _, h
  | .orList _, .andList _, h | .orList _, .xorList _, h
  | .xorList _, .var _, h | .xorList _, .const _, h | .xorList _, .neg _, h
  | .xorList _, .andList _, h | .xorList _, .orList _, h => by
      simp [liftAC02Formula] at h

private theorem liftAC02Formula_size {n : Nat} (k : Nat) :
    ∀ (φ : AC02Formula n), (liftAC02Formula k φ).size = φ.size
  | .var _ => by simp [liftAC02Formula, AC02Formula.size]
  | .const _ => by simp [liftAC02Formula, AC02Formula.size]
  | .neg ψ => by simp [liftAC02Formula, AC02Formula.size, liftAC02Formula_size k ψ]
  | .andList fs => by
      have hlist : ∀ gs : List (AC02Formula n),
          (∀ g ∈ gs, (liftAC02Formula k g).size = g.size) →
          AC02Formula.size.sumSize (gs.map (liftAC02Formula k)) = AC02Formula.size.sumSize gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.size.sumSize, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.size]
      rw [hlist fs (fun g _ => liftAC02Formula_size k g)]
  | .orList fs => by
      have hlist : ∀ gs : List (AC02Formula n),
          (∀ g ∈ gs, (liftAC02Formula k g).size = g.size) →
          AC02Formula.size.sumSize (gs.map (liftAC02Formula k)) = AC02Formula.size.sumSize gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.size.sumSize, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.size]
      rw [hlist fs (fun g _ => liftAC02Formula_size k g)]
  | .xorList fs => by
      have hlist : ∀ gs : List (AC02Formula n),
          (∀ g ∈ gs, (liftAC02Formula k g).size = g.size) →
          AC02Formula.size.sumSize (gs.map (liftAC02Formula k)) = AC02Formula.size.sumSize gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.size.sumSize, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.size]
      rw [hlist fs (fun g _ => liftAC02Formula_size k g)]

private theorem liftAC02Formula_depth {n : Nat} (k : Nat) :
    ∀ (φ : AC02Formula n), (liftAC02Formula k φ).depth = φ.depth
  | .var _ => by simp [liftAC02Formula, AC02Formula.depth]
  | .const _ => by simp [liftAC02Formula, AC02Formula.depth]
  | .neg ψ => by simp [liftAC02Formula, AC02Formula.depth, liftAC02Formula_depth k ψ]
  | .andList fs => by
      have hlist : ∀ (gs : List (AC02Formula n)),
          (∀ g ∈ gs, (liftAC02Formula k g).depth = g.depth) →
          AC02Formula.depth.maxDepth (gs.map (liftAC02Formula k)) =
            AC02Formula.depth.maxDepth gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.depth.maxDepth, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.depth]
      rw [hlist fs (fun g _ => liftAC02Formula_depth k g)]
  | .orList fs => by
      have hlist : ∀ (gs : List (AC02Formula n)),
          (∀ g ∈ gs, (liftAC02Formula k g).depth = g.depth) →
          AC02Formula.depth.maxDepth (gs.map (liftAC02Formula k)) =
            AC02Formula.depth.maxDepth gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.depth.maxDepth, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.depth]
      rw [hlist fs (fun g _ => liftAC02Formula_depth k g)]
  | .xorList fs => by
      have hlist : ∀ (gs : List (AC02Formula n)),
          (∀ g ∈ gs, (liftAC02Formula k g).depth = g.depth) →
          AC02Formula.depth.maxDepth (gs.map (liftAC02Formula k)) =
            AC02Formula.depth.maxDepth gs := by
        intro gs
        induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro hall
            simp only [List.map_cons, AC02Formula.depth.maxDepth, hall g List.mem_cons_self,
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      simp only [liftAC02Formula, AC02Formula.depth]
      rw [hlist fs (fun g _ => liftAC02Formula_depth k g)]

/-- Lift an `AC02Step n` into `n + k` variables. -/
def liftAC02Step {n : Nat} (k : Nat) : AC02Step n → AC02Step (n + k)
  | .hyp c => .hyp (liftClause k c)
  | .axK φ ψ => .axK (liftAC02Formula k φ) (liftAC02Formula k ψ)
  | .axS φ ψ χ => .axS (liftAC02Formula k φ) (liftAC02Formula k ψ) (liftAC02Formula k χ)
  | .axDN φ => .axDN (liftAC02Formula k φ)
  | .mp i j => .mp i j
  | .andIntro idxs fs => .andIntro idxs (fs.map (liftAC02Formula k))
  | .andElim i m => .andElim i m
  | .orIntro fs i m => .orIntro (fs.map (liftAC02Formula k)) i m
  | .orCases i idxs ψ => .orCases i idxs (liftAC02Formula k ψ)
  | .xorNil => .xorNil
  | .xorPairIntro α β s₁ s₂ => .xorPairIntro (liftAC02Formula k α) (liftAC02Formula k β) s₁ s₂
  | .xorPairElim α β s₁ s₂ => .xorPairElim (liftAC02Formula k α) (liftAC02Formula k β) s₁ s₂
  | .xorCombine i j => .xorCombine i j
  | .xorMod2 i gs => .xorMod2 i (gs.map (liftAC02Formula k))
  | .axOrIntro fs m => .axOrIntro (fs.map (liftAC02Formula k)) m
  | .axExFalso α β => .axExFalso (liftAC02Formula k α) (liftAC02Formula k β)
  | .axXorSingleton α s => .axXorSingleton (liftAC02Formula k α) s
  | .axXorCombine fs gs r₁ r₂ =>
      .axXorCombine (fs.map (liftAC02Formula k)) (gs.map (liftAC02Formula k)) r₁ r₂

private theorem liftAC02Formula_imp {n : Nat} (k : Nat) (φ ψ : AC02Formula n) :
    liftAC02Formula k (φ.imp ψ) = (liftAC02Formula k φ).imp (liftAC02Formula k ψ) := by
  simp [AC02Formula.imp, liftAC02Formula]

private theorem liftAC02Formula_xorEq {n : Nat} (k : Nat) (fs : List (AC02Formula n)) (b : Bool) :
    liftAC02Formula k (xorEqFormula fs b) = xorEqFormula (fs.map (liftAC02Formula k)) b := by
  cases b <;> simp [xorEqFormula, liftAC02Formula]

private theorem asXorEq_lift {n : Nat} (k : Nat) (φ : AC02Formula n) :
    asXorEq (liftAC02Formula k φ) =
      (asXorEq φ).map (fun p => (p.1.map (liftAC02Formula k), p.2)) := by
  cases φ with
  | xorList fs => simp [liftAC02Formula, asXorEq]
  | neg ψ =>
      cases ψ with
      | xorList fs => simp [liftAC02Formula, asXorEq]
      | _ => simp [liftAC02Formula, asXorEq]
  | _ => simp [liftAC02Formula, asXorEq]

private theorem liftAC02Formula_clauseToAC02 {n : Nat} (k : Nat) (c : Clause n) :
    liftAC02Formula k (clauseToAC02 c) = clauseToAC02 (liftClause k c) := by
  simp only [clauseToAC02, liftClause, liftAC02Formula]
  congr 1
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  cases l with
  | mk v s => cases s <;> simp [litToAC02, liftLit, liftAC02Formula]

private theorem getD_map_lift {n : Nat} (k : Nat) (fs : List (AC02Formula n)) (i : Nat)
    (d : AC02Formula n) :
    (fs.map (liftAC02Formula k)).getD i (liftAC02Formula k d) =
      liftAC02Formula k (fs.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[i]? <;> rfl

private theorem liftAC02Step_formula {n : Nat} (k : Nat) (prev : List (AC02Formula n))
    (s : AC02Step n) :
    (liftAC02Step k s).formula (prev.map (liftAC02Formula k)) =
      liftAC02Formula k (s.formula prev) := by
  cases s with
  | hyp c => exact (liftAC02Formula_clauseToAC02 k c).symm
  | axK φ ψ => simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp]
  | axS φ ψ χ => simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp]
  | axDN φ => simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp, liftAC02Formula]
  | mp i j =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [List.getElem?_map]
      cases prev[j]? with
      | none => simp [liftAC02Formula]
      | some f =>
          cases f with
          | orList gs =>
              cases gs with
              | nil => simp [liftAC02Formula]
              | cons g1 gs1 =>
                  cases g1 with
                  | neg _ =>
                      cases gs1 with
                      | nil => simp [liftAC02Formula]
                      | cons g2 gs2 =>
                          cases gs2 with
                          | nil => simp [liftAC02Formula]
                          | cons _ _ => simp [liftAC02Formula]
                  | _ => simp [liftAC02Formula]
          | _ => simp [liftAC02Formula]
  | andIntro idxs fs => simp [liftAC02Step, AC02Step.formula, liftAC02Formula]
  | andElim i m =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [List.getElem?_map]
      cases prev[i]? with
      | none => simp [liftAC02Formula]
      | some f =>
          cases f with
          | andList fs =>
              simp only [Option.map_some, liftAC02Formula]
              have h := getD_map_lift k fs m (.const false)
              simpa [liftAC02Formula] using h
          | _ => simp [liftAC02Formula]
  | orIntro fs i m => simp [liftAC02Step, AC02Step.formula, liftAC02Formula]
  | orCases i idxs ψ => simp [liftAC02Step, AC02Step.formula]
  | xorNil => simp [liftAC02Step, AC02Step.formula, liftAC02Formula]
  | xorPairIntro α β s₁ s₂ =>
      cases s₁ <;> cases s₂ <;>
        simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp, liftAC02Formula_xorEq,
          liftAC02Formula]
  | xorPairElim α β s₁ s₂ =>
      cases s₁ <;> cases s₂ <;>
        simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp, liftAC02Formula_xorEq,
          liftAC02Formula]
  | xorCombine i j =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [List.getElem?_map, List.getElem?_map]
      cases prev[i]? with
      | none => simp [liftAC02Formula]
      | some f₁ =>
          cases prev[j]? with
          | none => simp [liftAC02Formula]
          | some f₂ =>
              simp only [Option.map_some, asXorEq_lift]
              cases asXorEq f₁ with
              | none => simp [liftAC02Formula]
              | some p₁ =>
                  cases asXorEq f₂ with
                  | none => simp [liftAC02Formula]
                  | some p₂ =>
                      simp only [Option.map_some]
                      rw [← List.map_append, liftAC02Formula_xorEq]
  | xorMod2 i gs =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [List.getElem?_map]
      cases prev[i]? with
      | none => simp [liftAC02Formula]
      | some f =>
          simp only [Option.map_some, asXorEq_lift]
          cases asXorEq f with
          | none => simp [liftAC02Formula]
          | some p =>
              simp only [Option.map_some]
              rw [liftAC02Formula_xorEq]
  | axOrIntro fs m =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [List.length_map]
      by_cases hm : m < fs.length
      · simp only [hm, ↓reduceIte, liftAC02Formula_imp]
        have h := getD_map_lift k fs m (.const false)
        simp only [liftAC02Formula] at h ⊢
        rw [h]
      · simp [hm, liftAC02Formula]
  | axExFalso α β => simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp, liftAC02Formula]
  | axXorSingleton α s =>
      cases s <;>
        simp [liftAC02Step, AC02Step.formula, liftAC02Formula_imp, liftAC02Formula_xorEq,
          liftAC02Formula]
  | axXorCombine fs gs r₁ r₂ =>
      dsimp only [liftAC02Step, AC02Step.formula]
      rw [liftAC02Formula_imp, liftAC02Formula_imp, liftAC02Formula_xorEq, liftAC02Formula_xorEq,
        ← List.map_append, liftAC02Formula_xorEq]

private theorem countEq_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (xs : List α) (a : α) :
    countEq (xs.map f) (f a) = countEq xs a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, countEq, ih]
      by_cases h : x = a
      · subst h; simp
      · have h' : f x ≠ f a := fun heq => h (hf x a heq)
        simp [h, h']

private theorem liftAC02Step_isValid {n : Nat} (k : Nat) {F : CNF n} {F' : CNF (n + k)}
    (hsub : ∀ c ∈ liftCNF k F, c ∈ F') (prev : List (AC02Formula n)) (s : AC02Step n)
    (hs : s.isValid F prev = true) :
    (liftAC02Step k s).isValid F' (prev.map (liftAC02Formula k)) = true := by
  cases s with
  | hyp c =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      exact decide_eq_true (hsub _ (List.mem_map.mpr ⟨c, decide_eq_true_eq.mp hs, rfl⟩))
  | axK _ _ | axS _ _ _ | axDN _ | xorNil
  | xorPairIntro _ _ _ _ | xorPairElim _ _ _ _
  | axOrIntro _ _ | axExFalso _ _ | axXorSingleton _ _ | axXorCombine _ _ _ _ => rfl
  | mp i j =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [List.getElem?_map, List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some φ =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hs; cases hs
          | some f =>
              rw [hi, hj] at hs
              cases f with
              | orList gs =>
                  cases gs with
                  | nil => cases hs
                  | cons g1 gs1 =>
                      cases g1 with
                      | neg φ' =>
                          cases gs1 with
                          | nil => cases hs
                          | cons g2 gs2 =>
                              cases gs2 with
                              | nil =>
                                  have heq := decide_eq_true_eq.mp hs
                                  subst heq
                                  simp [liftAC02Formula]
                              | cons _ _ => cases hs
                      | _ => cases hs
              | _ => cases hs
  | andIntro idxs fs =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      rw [Bool.and_eq_true, List.length_map, List.all_eq_true]
      refine ⟨decide_eq_true hs.1, ?_⟩
      intro p hp
      let prev' := prev.map (liftAC02Formula k)
      have hzip : ∀ (is : List Nat) (gs : List (AC02Formula n)),
          (∀ q ∈ is.zip gs, decide (prev[q.1]? = some q.2) = true) →
          ∀ q ∈ is.zip (gs.map (liftAC02Formula k)),
            decide (prev'[q.1]? = some q.2) = true := by
        intro is
        induction is with
        | nil => intro gs _ q hq; cases hq
        | cons idx rest ih =>
            intro gs hall q hq
            cases gs with
            | nil => cases hq
            | cons g gs' =>
                simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
                rcases hq with rfl | hrest
                · have h0 := decide_eq_true_eq.mp (hall (idx, g) List.mem_cons_self)
                  dsimp only [prev']
                  rw [List.getElem?_map, h0]
                  exact decide_eq_true rfl
                · exact ih gs' (fun r hr => hall r (List.mem_cons_of_mem _ hr)) q hrest
      exact hzip idxs fs hs.2 p hp
  | andElim i m =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some f =>
          rw [hi] at hs
          cases f with
          | andList fs => simpa [liftAC02Formula] using hs
          | _ => cases hs
  | orIntro fs i m =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
      rw [List.length_map, List.getElem?_map, hs.2]
      have hgd := getD_map_lift k fs m (.const false)
      simp only [liftAC02Formula] at hgd ⊢
      rw [hgd]
      simp [hs.1]
  | orCases i idxs ψ =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some f =>
          rw [hi] at hs
          cases f with
          | orList fs =>
              rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
              simp only [Option.map_some, liftAC02Formula]
              rw [Bool.and_eq_true, List.length_map, List.all_eq_true]
              refine ⟨decide_eq_true hs.1, ?_⟩
              intro p hp
              let prev' := prev.map (liftAC02Formula k)
              have hzip : ∀ (is : List Nat) (gs : List (AC02Formula n)),
                  (∀ q ∈ is.zip gs, decide (prev[q.1]? = some (q.2.imp ψ)) = true) →
                  ∀ q ∈ is.zip (gs.map (liftAC02Formula k)),
                    decide (prev'[q.1]? = some (q.2.imp (liftAC02Formula k ψ))) = true := by
                intro is
                induction is with
                | nil => intro gs _ q hq; cases hq
                | cons idx rest ih =>
                    intro gs hall q hq
                    cases gs with
                    | nil => cases hq
                    | cons g gs' =>
                        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
                        rcases hq with rfl | hrest
                        · have h0 := decide_eq_true_eq.mp (hall (idx, g) List.mem_cons_self)
                          dsimp only [prev']
                          rw [List.getElem?_map, h0, Option.map_some, liftAC02Formula_imp]
                          exact decide_eq_true rfl
                        · exact ih gs' (fun r hr => hall r (List.mem_cons_of_mem _ hr)) q hrest
              exact hzip idxs fs hs.2 p hp
          | _ => cases hs
  | xorCombine i j =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [List.getElem?_map, List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some f₁ =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hs; cases hs
          | some f₂ =>
              rw [hi, hj] at hs
              dsimp only at hs
              simp only [Option.map_some, asXorEq_lift]
              cases h1 : asXorEq f₁ with
              | none => rw [h1] at hs; cases hs
              | some _ =>
                  cases h2 : asXorEq f₂ with
                  | none => rw [h1, h2] at hs; cases hs
                  | some _ => rfl
  | xorMod2 i gs =>
      dsimp only [liftAC02Step, AC02Step.isValid] at hs ⊢
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some f =>
          rw [hi] at hs
          dsimp only at hs
          simp only [Option.map_some, asXorEq_lift]
          cases h1 : asXorEq f with
          | none => rw [h1] at hs; cases hs
          | some p =>
              rw [h1] at hs
              dsimp only at hs
              simp only [Option.map_some, ← List.map_append, List.all_map, List.all_eq_true]
              intro φ hφ
              dsimp only [Function.comp]
              have h0 := List.all_eq_true.mp hs φ hφ
              rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h0
              rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
              rcases h0 with rfl | hmod
              · exact Or.inl (by simp [liftAC02Formula])
              · right
                rw [countEq_map_inj (liftAC02Formula k) (fun _ _ h => liftAC02Formula_injective k h),
                  countEq_map_inj (liftAC02Formula k) (fun _ _ h => liftAC02Formula_injective k h)]
                exact hmod

private theorem ac02Run_map_lift {n : Nat} (k : Nat) (steps : List (AC02Step n))
    (prev : List (AC02Formula n)) :
    ac02Run (prev.map (liftAC02Formula k)) (steps.map (liftAC02Step k)) =
      (ac02Run prev steps).map (liftAC02Formula k) := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, ac02Run, liftAC02Step_formula]
      rw [← List.map_singleton, ← List.map_append]
      exact ih (prev ++ [s.formula prev])

/-- **Variable-Lift + Subset Embedding for `AC02BoundedProof`:**
lifts any depth-`d` `AC⁰[2]`-Frege refutation of `F` into any superset `F' ⊇ liftCNF k F` with the
exact same `stepCount`, `symbolSize`, and `maxDepth`. -/
def liftAC02BoundedProof {n d : Nat} (k : Nat) {F : CNF n} {F' : CNF (n + k)}
    (hsub : ∀ c ∈ liftCNF k F, c ∈ F') (π : AC02BoundedProof F d) :
    AC02BoundedProof F' d := by
  have hval : ∀ (ss : List (AC02Step n)) (prev : List (AC02Formula n)),
      ac02StepsValid F prev ss = true →
      ac02StepsValid F' (prev.map (liftAC02Formula k)) (ss.map (liftAC02Step k)) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev hv
        dsimp only [ac02StepsValid] at hv
        rw [Bool.and_eq_true] at hv
        simp only [List.map_cons, ac02StepsValid, Bool.and_eq_true]
        refine ⟨liftAC02Step_isValid k hsub prev s hv.1, ?_⟩
        rw [liftAC02Step_formula, ← List.map_singleton, ← List.map_append]
        exact ih (prev ++ [s.formula prev]) hv.2
  let pf' : AC02Proof F' :=
    { steps := π.proof.steps.map (liftAC02Step k)
      valid := hval π.proof.steps [] π.proof.valid
      nonempty := fun h => π.proof.nonempty (List.map_eq_nil_iff.mp h)
      last_bot := by
        have hrun := ac02Run_map_lift k π.proof.steps []
        simp only [List.map_nil] at hrun
        rw [hrun, List.length_map]
        have hgd := getD_map_lift k (ac02Run [] π.proof.steps) (π.proof.steps.length - 1) (.const true)
        simpa only [liftAC02Formula, List.map_nil, π.proof.last_bot] using hgd }
  have hdep : pf'.maxDepth = π.proof.maxDepth := by
    dsimp only [AC02Proof.maxDepth, pf']
    have hrun := ac02Run_map_lift k π.proof.steps []
    simp only [List.map_nil] at hrun
    rw [hrun]
    suffices h : ∀ (gs : List (AC02Formula n)) (init : Nat),
        (gs.map (liftAC02Formula k)).foldl (fun acc φ => max acc φ.depth) init =
          gs.foldl (fun acc φ => max acc φ.depth) init from h (ac02Run [] π.proof.steps) 0
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, liftAC02Formula_depth k g]
        exact ih _
  exact ⟨pf', hdep ▸ π.depth_le⟩

/-- `liftAC02BoundedProof` preserves `symbolSize` and `stepCount` identically. -/
theorem liftAC02BoundedProof_metrics {n d : Nat} (k : Nat) {F : CNF n} {F' : CNF (n + k)}
    (hsub : ∀ c ∈ liftCNF k F, c ∈ F') (π : AC02BoundedProof F d) :
    (liftAC02BoundedProof k hsub π).proof.symbolSize = π.proof.symbolSize ∧
    (liftAC02BoundedProof k hsub π).proof.stepCount = π.proof.stepCount := by
  refine ⟨?_, List.length_map ..⟩
  dsimp only [liftAC02BoundedProof, AC02Proof.symbolSize]
  have hrun := ac02Run_map_lift k π.proof.steps []
  simp only [List.map_nil] at hrun
  rw [hrun]
  congr 1
  suffices h : ∀ (gs : List (AC02Formula n)) (init : Nat),
      (gs.map (liftAC02Formula k)).foldl (fun acc φ => acc + φ.size) init =
        gs.foldl (fun acc φ => acc + φ.size) init from h (ac02Run [] π.proof.steps) 0
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, liftAC02Formula_size k g]
      exact ih _

/-- Polynomial-size `Res(⊕)` (`ParityExtendedResProof` and `DAGResXorProof`) and depth-`6`
`AC⁰[2]`-Frege refutations of `rigidExpanderMod2CNF n` (`8 ≤ n`). -/
theorem rigidExpanderMod2CNF_resXor_and_ac02_poly {n : Nat} (hn : 8 ≤ n) :
    (∃ π : ParityExtendedResProof (rigidExpanderMod2CNF n), π.size ≤ 4 * n + 1) ∧
    (∃ π : DAGResXorProof (rigidExpanderMod2CNF n),
      π.size ≤ (50000 * (n + 2) ^ 2 + 4) * (4 * n + 1) + 1) ∧
    (∃ π : AC02BoundedProof (rigidExpanderMod2CNF n) 6,
      π.proof.symbolSize ≤ 400000000 * n ^ 3) := by
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
    simp [expanderMod2CNF, hn0]
  have hnon : ∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ expanderMod2RHS n := by
    intro x hx
    have hunsat := expanderMod2CNF_unsat n x
    rw [hdef] at hunsat
    have hsat : (f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n)).eval x = true :=
      (f2LinearSystemCNF_eval_iff (explicitExpanderMat n) (expanderMod2RHS n) x).mpr hx
    rw [hsat] at hunsat
    cases hunsat
  obtain ⟨⟨πR, hπR⟩, ⟨πA, _, hsyA⟩⟩ := nw_xor_easy_in_resXor_and_ac02Frege
    (explicitExpanderMat n) (expanderMod2RHS n) (explicitExpanderMat_rowWeight_le_8 n hn) hnon
  have hsub : ∀ c ∈ liftCNF 9 (f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n)),
      c ∈ rigidExpanderMod2CNF n := by
    rw [← hdef]
    exact liftCNF_subset_rigidifyCNF 8 (expanderMod2CNF n)
  let πR' := liftParityExtendedResProof 9 hsub πR
  have hπR' : πR'.size ≤ 4 * n + 1 := by
    have hsz : πR'.size = πR.size := List.length_map ..
    rw [hsz]
    exact Nat.le_trans hπR (by omega)
  obtain ⟨δ, hδ⟩ := parityExtended_to_dagResXor πR'
  have hδ_le : δ.size ≤ (50000 * (n + 2) ^ 2 + 4) * (4 * n + 1) + 1 := by
    have hcsz := cnfSize_rigidExpanderMod2CNF_le hn
    have h1 : 10 * cnfSize (rigidExpanderMod2CNF n) + 4 ≤ 50000 * (n + 2) ^ 2 + 4 := by omega
    exact Nat.le_trans hδ (Nat.succ_le_succ (Nat.mul_le_mul h1 hπR'))
  let πA' := liftAC02BoundedProof 9 hsub πA
  have hπA' : πA'.proof.symbolSize ≤ 400000000 * n ^ 3 := by
    rw [(liftAC02BoundedProof_metrics 9 _ πA).1]
    have hW : max 8 (2 * n) = 2 * n := Nat.max_eq_right (by omega)
    have h1 : (2 * (2 * n) + 1) * (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * n + 8 + 8) + 6 ≤
        3000000 * n ^ 2 := by
      have hA : 2 * (2 * n) + 1 ≤ 5 * n := by omega
      have hB : 2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * n + 8 + 8 ≤ 30000 * n := by
        have hp1 : 2 ^ 8 = 256 := rfl
        have hp2 : 8 ^ 2 = 64 := rfl
        rw [hp1, hp2]; omega
      have hmul : (2 * (2 * n) + 1) *
          (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * n + 8 + 8) ≤ 150000 * n ^ 2 := by
        calc _ ≤ (5 * n) * (30000 * n) := Nat.mul_le_mul hA hB
          _ = 150000 * n ^ 2 := by ring
      have hpos : 6 ≤ n ^ 2 := by
        have : 64 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
        omega
      omega
    have h2 : 32 * (2 * n) + 280 ≤ 100 * n := by omega
    have h3 : 1 ≤ n ^ 3 := Nat.pow_pos (by omega)
    calc πA.proof.symbolSize
        ≤ ((2 * (2 * n) + 1) * (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * n + 8 + 8) + 6) *
            (32 * max 8 (2 * n) + 280) + 1 := hsyA
      _ = ((2 * (2 * n) + 1) * (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * n + 8 + 8) + 6) *
            (32 * (2 * n) + 280) + 1 := by rw [hW]
      _ ≤ (3000000 * n ^ 2) * (100 * n) + 1 := Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
      _ = 300000000 * n ^ 3 + 1 := by ring
      _ ≤ 400000000 * n ^ 3 := by omega
  exact ⟨⟨πR', hπR'⟩, ⟨δ, hδ_le⟩, ⟨πA', hπA'⟩⟩

/-! ### Part 3B: Direct `O(n^2)` `PC_{𝔽₂}` (`PCProof (ZMod 2)`) Refutation of `rigidExpanderMod2CNF n` -/

private theorem zmod2_add_self {N : Nat} (p : MvPolynomial (Fin N) (ZMod 2)) :
    p + p = 0 := by
  have h2 : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    calc (2 : MvPolynomial (Fin N) (ZMod 2))
        = MvPolynomial.C (2 : ZMod 2) := (map_ofNat MvPolynomial.C 2).symm
      _ = MvPolynomial.C 0 := by rw [h2z]
      _ = 0 := map_zero MvPolynomial.C
  calc p + p = 2 * p := by ring
    _ = 0 := by rw [h2, zero_mul]

private theorem zmod2_one_sub_eq_one_add {N : Nat} (p : MvPolynomial (Fin N) (ZMod 2)) :
    (1 : MvPolynomial (Fin N) (ZMod 2)) - p = 1 + p := by
  have hneg : (-p : MvPolynomial (Fin N) (ZMod 2)) = p :=
    neg_eq_iff_add_eq_zero.mpr (zmod2_add_self p)
  rw [sub_eq_add_neg, hneg]

/-- Over `ZMod 2`, summing `clausePoly (ZMod 2)` over `parityClausesAux vs rhs` yields the exact
affine linear polynomial `(vs.map MvPolynomial.X).sum + (if rhs then 1 else 0)`. -/
theorem parityClausesAux_sum_clausePoly_zmod2 {N : Nat} :
    ∀ (vs : List (Fin N)) (rhs : Bool),
      ((parityClausesAux vs rhs).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) (ZMod 2))).sum +
        if rhs then 1 else 0
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux, clausePoly]
  | v :: vs, rhs => by
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hmul : ∀ (l : Lit N) (cs : CNF N),
          (cs.map (clausePoly (ZMod 2) ∘ fun c => l :: c)).sum =
            litPoly (ZMod 2) l * (cs.map (clausePoly (ZMod 2))).sum := by
        intro l cs
        induction cs with
        | nil => simp
        | cons c rest ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp, clausePoly, List.prod_cons, ih,
              mul_add]
      rw [hmul ⟨v, false⟩, hmul ⟨v, true⟩, parityClausesAux_sum_clausePoly_zmod2 vs (!rhs),
        parityClausesAux_sum_clausePoly_zmod2 vs rhs]
      simp only [litPoly, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        zmod2_one_sub_eq_one_add]
      let S : MvPolynomial (Fin N) (ZMod 2) := (vs.map MvPolynomial.X).sum
      change MvPolynomial.X v * (S + if !rhs then 1 else 0) +
          (1 + MvPolynomial.X v) * (S + if rhs then 1 else 0) =
        MvPolynomial.X v + S + if rhs then 1 else 0
      cases rhs with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
          have h1 : MvPolynomial.X v * (S + 1) + (1 + MvPolynomial.X v) * S =
              (MvPolynomial.X v * S + MvPolynomial.X v * S) + MvPolynomial.X v + S := by ring
          rw [h1, zmod2_add_self, zero_add]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
          have h1 : MvPolynomial.X v * S + (1 + MvPolynomial.X v) * (S + 1) =
              (MvPolynomial.X v * S + MvPolynomial.X v * S) + MvPolynomial.X v + S + 1 := by ring
          rw [h1, zmod2_add_self, zero_add]

-- Find index of a polynomial in an axiom list (fallback `0`).
private noncomputable def findAxIdx {N : Nat} :
    List (MvPolynomial (Fin N) (ZMod 2)) → MvPolynomial (Fin N) (ZMod 2) → Nat
  | [], _ => 0
  | q :: qs, p => by
      classical
      exact if q = p then 0 else findAxIdx qs p + 1

private theorem findAxIdx_getD {N : Nat} {axioms : List (MvPolynomial (Fin N) (ZMod 2))}
    {p : MvPolynomial (Fin N) (ZMod 2)} (hp : p ∈ axioms) :
    axioms.getD (findAxIdx axioms p) 0 = p := by
  induction axioms with
  | nil => cases hp
  | cons q qs ih =>
      dsimp only [findAxIdx]
      classical
      by_cases hqp : q = p
      · subst hqp; simp
      · simp only [hqp, ↓reduceIte]
        have hmem : p ∈ qs := by
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact False.elim (hqp rfl)
          · exact hrest
        exact ih hmem

private theorem pcLinesAux_append_one {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2)))
    (acc : List (MvPolynomial (Fin N) (ZMod 2)))
    (ss : List (PCStep (ZMod 2) N)) (s : PCStep (ZMod 2) N) :
    pcLinesAux axioms acc (ss ++ [s]) =
      pcLinesAux axioms acc ss ++ [pcEvalStep axioms (pcLinesAux axioms acc ss) s] := by
  induction ss generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.cons_append, pcLinesAux]
      exact ih (acc ++ [pcEvalStep axioms acc hd])

private theorem pcLinesAux_length {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2)))
    (acc : List (MvPolynomial (Fin N) (ZMod 2))) (ss : List (PCStep (ZMod 2) N)) :
    (pcLinesAux axioms acc ss).length = acc.length + ss.length := by
  induction ss generalizing acc with
  | nil => simp [pcLinesAux]
  | cons hd tl ih =>
      simp only [pcLinesAux, ih, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      omega

private theorem pcLines_length {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2))) (ss : List (PCStep (ZMod 2) N)) :
    (pcLines axioms ss).length = ss.length := by
  simpa [pcLines] using pcLinesAux_length axioms [] ss

private theorem pcLines_append_one {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2)))
    (ss : List (PCStep (ZMod 2) N)) (s : PCStep (ZMod 2) N) :
    pcLines axioms (ss ++ [s]) =
      pcLines axioms ss ++ [pcEvalStep axioms (pcLines axioms ss) s] :=
  pcLinesAux_append_one axioms [] ss s

private theorem pcLines_getD_append_left {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2)))
    (ss : List (PCStep (ZMod 2) N)) (s : PCStep (ZMod 2) N)
    {i : Nat} {p : MvPolynomial (Fin N) (ZMod 2)}
    (hi : i < ss.length) (hget : (pcLines axioms ss).getD i 0 = p) :
    (pcLines axioms (ss ++ [s])).getD i 0 = p := by
  rw [pcLines_append_one, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [pcLines_length]; exact hi),
    ← List.getD_eq_getElem?_getD]
  exact hget

private theorem pcLines_getD_last {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2)))
    (ss : List (PCStep (ZMod 2) N)) (s : PCStep (ZMod 2) N) :
    (pcLines axioms (ss ++ [s])).getD ss.length 0 =
      pcEvalStep axioms (pcLines axioms ss) s := by
  rw [pcLines_append_one, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [pcLines_length]), pcLines_length, Nat.sub_self]
  rfl

private theorem polySize_clausePoly_le {N : Nat} (c : Clause N) :
    polySize (clausePoly (ZMod 2) c) ≤ 2 ^ c.length := by
  induction c with
  | nil =>
      dsimp only [clausePoly, List.map_nil, List.prod_nil, List.length_nil]
      have h1 : polySize (1 : MvPolynomial (Fin N) (ZMod 2)) ≤ 1 := by
        rw [← MvPolynomial.C_1]; exact polySize_C_le (1 : ZMod 2)
      exact h1
  | cons l ls ih =>
      simp only [clausePoly, List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ']
      have hlit : polySize (litPoly (ZMod 2) l) ≤ 2 := by
        dsimp only [litPoly]
        cases l.sign with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans (polySize_X_le l.var) (by decide)
        | true =>
            simp only [↓reduceIte, zmod2_one_sub_eq_one_add]
            have h1 : polySize (1 : MvPolynomial (Fin N) (ZMod 2)) ≤ 1 := by
              rw [← MvPolynomial.C_1]; exact polySize_C_le (1 : ZMod 2)
            have h2 : polySize (MvPolynomial.X l.var : MvPolynomial (Fin N) (ZMod 2)) ≤ 1 :=
              polySize_X_le l.var
            exact Nat.le_trans (polySize_add_le _ _) (by omega)
      exact Nat.le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hlit ih)

/-- Sum a list of polynomials `ps` all belonging to `axioms` (each of `polySize ≤ M`) in `PC`,
producing a line equal to `ps.sum` with total added `polySize` at most `(ps.length + 1) ^ 2 * (M + 1)`. -/
private theorem pc_sum_axioms {N : Nat}
    (axioms : List (MvPolynomial (Fin N) (ZMod 2))) (M : Nat)
    (ps : List (MvPolynomial (Fin N) (ZMod 2)))
    (hmem : ∀ p ∈ ps, p ∈ axioms) (hsz : ∀ p ∈ ps, polySize p ≤ M)
    (ss : List (PCStep (ZMod 2) N)) :
    ∃ (ss' : List (PCStep (ZMod 2) N)) (idx : Nat),
      ss.length ≤ ss'.length ∧
      idx < ss'.length ∧
      (pcLines axioms ss').getD idx 0 = ps.sum ∧
      (∀ i < ss.length, (pcLines axioms ss').getD i 0 = (pcLines axioms ss).getD i 0) ∧
      ((pcLines axioms ss').map polySize).sum ≤
        ((pcLines axioms ss).map polySize).sum + (ps.length + 1) ^ 2 * (M + 1) := by
  induction ps generalizing ss with
  | nil =>
      let s0 : PCStep (ZMod 2) N := .lincomb 0 0 0 0
      refine ⟨ss ++ [s0], ss.length, by simp, by simp, ?_, ?_, ?_⟩
      · rw [pcLines_getD_last]
        simp [pcEvalStep, s0]
      · intro i hi
        exact pcLines_getD_append_left axioms ss s0 hi rfl
      · rw [pcLines_append_one, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have h0 : polySize (pcEvalStep axioms (pcLines axioms ss) s0) = 0 := by
          simp [pcEvalStep, s0, polySize]
        rw [h0]
        omega
  | cons p rest ih =>
      let sAx : PCStep (ZMod 2) N := .axiomStep (findAxIdx axioms p)
      let ss1 := ss ++ [sAx]
      have hp_get : (pcLines axioms ss1).getD ss.length 0 = p := by
        rw [pcLines_getD_last]
        exact findAxIdx_getD (hmem p List.mem_cons_self)
      obtain ⟨ss2, idxR, hlen2, hidxR, hgetR, hpres2, hsum2⟩ :=
        ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
          (fun q hq => hsz q (List.mem_cons_of_mem _ hq)) ss1
      have hp_get2 : (pcLines axioms ss2).getD ss.length 0 = p := by
        rw [hpres2 ss.length (by simp [ss1])]
        exact hp_get
      let sAdd : PCStep (ZMod 2) N := .lincomb 1 ss.length 1 idxR
      have hss1_len : ss1.length = ss.length + 1 := by simp [ss1]
      refine ⟨ss2 ++ [sAdd], ss2.length, by simp; omega, by simp, ?_, ?_, ?_⟩
      · rw [pcLines_getD_last]
        simp only [pcEvalStep, sAdd, one_smul, hp_get2, hgetR, List.sum_cons]
      · intro i hi
        rw [pcLines_getD_append_left axioms ss2 sAdd (by omega) rfl]
        rw [hpres2 i (by omega)]
        exact pcLines_getD_append_left axioms ss sAx hi rfl
      · rw [pcLines_append_one, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hp_sz : polySize (pcEvalStep axioms (pcLines axioms ss) sAx) ≤ M := by
          have : pcEvalStep axioms (pcLines axioms ss) sAx = p :=
            findAxIdx_getD (hmem p List.mem_cons_self)
          rw [this]; exact hsz p List.mem_cons_self
        have hsum1 : ((pcLines axioms ss1).map polySize).sum ≤
            ((pcLines axioms ss).map polySize).sum + M := by
          dsimp only [ss1]
          rw [pcLines_append_one, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          omega
        have hrest_sz : polySize rest.sum ≤ rest.length * M := by
          have hsum_le : ∀ (xs : List (MvPolynomial (Fin N) (ZMod 2))),
              (∀ q ∈ xs, polySize q ≤ M) → polySize xs.sum ≤ xs.length * M := by
            intro xs
            induction xs with
            | nil => intro _; simp [polySize]
            | cons q qs ihq =>
                intro hqall
                have hq := hqall q List.mem_cons_self
                have hqs := ihq (fun r hr => hqall r (List.mem_cons_of_mem _ hr))
                rw [List.sum_cons, List.length_cons, Nat.succ_mul]
                exact Nat.le_trans (polySize_add_le q qs.sum) (by omega)
          exact hsum_le rest (fun q hq => hsz q (List.mem_cons_of_mem _ hq))
        have hadd_sz : polySize (pcEvalStep axioms (pcLines axioms ss2) sAdd) ≤
            (rest.length + 1) * M := by
          have hev : pcEvalStep axioms (pcLines axioms ss2) sAdd = p + rest.sum := by
            simp only [pcEvalStep, sAdd, one_smul, hp_get2, hgetR]
          rw [hev]
          have hpM := hsz p List.mem_cons_self
          have hmul : (rest.length + 1) * M = rest.length * M + M := Nat.succ_mul _ _
          exact Nat.le_trans (polySize_add_le p rest.sum) (by omega)
        have hsq : (rest.length + 1 + 1) ^ 2 =
            (rest.length + 1) ^ 2 + (2 * (rest.length + 1) + 1) := by ring
        have hbound : M + (rest.length + 1) * M ≤
            (2 * (rest.length + 1) + 1) * (M + 1) := by
          have : (rest.length + 1) * M ≤ (rest.length + 1) * (M + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ M)
          have h2 : (2 * (rest.length + 1) + 1) * (M + 1) =
              2 * ((rest.length + 1) * (M + 1)) + (M + 1) := by ring
          omega
        simp only [List.length_cons]
        rw [hsq, Nat.add_mul]
        omega

private theorem sum_map_filter_poly {α β : Type} [AddCommMonoid β] (p : α → Bool) (f : α → β) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum
  | [] => rfl
  | x :: xs => by dsimp only [List.filter]; cases hx : p x <;> simp [hx, sum_map_filter_poly p f xs]

private theorem sum_ite_zmod2_eq {α : Type} {N : Nat} (l : List α) (p : α → Bool)
    (c : MvPolynomial (Fin N) (ZMod 2)) :
    (l.map fun x => if p x then c else 0).sum =
      if xorList p l then c else 0 := by
  induction l with
  | nil => simp [xorList]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, xorList]
      by_cases hx : p x = true <;> by_cases hxs : xorList p xs = true <;>
        simp [hx, hxs, zmod2_add_self]

/-- **Polynomial `O(n^2)` `PC_{𝔽₂}` Refutation of `rigidExpanderMod2CNF n` (`8 ≤ n`):**
Constructs a pure-linear `PCProof (ZMod 2)` refuting `rigidExpanderMod2CNF n` via the `𝔽₂` dual
certificate `expanderMod2Dual n` with monomial size `≤ 40000000 * (n + 1) ^ 2`. -/
theorem rigidExpanderMod2CNF_pc_f2_poly {n : Nat} (hn : 8 ≤ n) :
    ∃ π : PCProof (ZMod 2) ((rigidExpanderMod2CNF n).map (clausePoly (ZMod 2))),
      π.size ≤ 40000000 * (n + 1) ^ 2 := by
  let N := n + 9
  let axioms := (rigidExpanderMod2CNF n).map (clausePoly (ZMod 2))
  let M := explicitExpanderMat n
  let b := expanderMod2RHS n
  let u := expanderMod2Dual n
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod2CNF n = f2LinearSystemCNF M b := by
    simp [expanderMod2CNF, hn0, M, b]
  have hwt : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n hn
  obtain ⟨hker, hrhs⟩ := expanderMod2Dual_spec (by omega : 1 ≤ n)
  let rowPoly : Fin (2 * n) → MvPolynomial (Fin N) (ZMod 2) := fun i =>
    ((rowSupport M i).map fun j =>
      (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))).sum +
    if b i then 1 else 0
  have hrow_polySize : ∀ i : Fin (2 * n), polySize (rowPoly i) ≤ 9 := by
    intro i
    have hsum_le : ∀ (js : List (Fin n)),
        polySize ((js.map fun j =>
          (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))).sum) ≤ js.length := by
      intro js
      induction js with
      | nil => simp [polySize]
      | cons j rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hjx : polySize (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2)) ≤ 1 :=
            polySize_X_le (origVar n 8 j)
          exact Nat.le_trans (polySize_add_le _ _) (by omega)
    have h1 : polySize ((rowSupport M i).map fun j =>
        (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))).sum ≤ 8 :=
      Nat.le_trans (hsum_le (rowSupport M i)) (hwt i)
    have h2 : polySize (if b i then (1 : MvPolynomial (Fin N) (ZMod 2)) else 0) ≤ 1 := by
      cases b i
      · simp [polySize]
      · simp only [↓reduceIte, ← MvPolynomial.C_1]; exact polySize_C_le (1 : ZMod 2)
    exact Nat.le_trans (polySize_add_le _ _) (by omega)
  have hderive_row : ∀ (i : Fin (2 * n)) (ss : List (PCStep (ZMod 2) N)),
      ∃ (ss' : List (PCStep (ZMod 2) N)) (idx : Nat),
        ss.length ≤ ss'.length ∧
        idx < ss'.length ∧
        (pcLines axioms ss').getD idx 0 = rowPoly i ∧
        (∀ t < ss.length, (pcLines axioms ss').getD t 0 = (pcLines axioms ss).getD t 0) ∧
        ((pcLines axioms ss').map polySize).sum ≤
          ((pcLines axioms ss).map polySize).sum + 257 ^ 2 * 257 := by
    intro i ss
    let cs : CNF N := (parityClausesAux (rowSupport M i) (b i)).map (liftClause 9)
    let ps : List (MvPolynomial (Fin N) (ZMod 2)) := cs.map (clausePoly (ZMod 2))
    have hmem_ps : ∀ p ∈ ps, p ∈ axioms := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      refine List.mem_map.mpr ⟨liftClause 9 c₀, ?_, rfl⟩
      refine liftCNF_subset_rigidifyCNF 8 (expanderMod2CNF n) _ ?_
      refine List.mem_map.mpr ⟨c₀, ?_, rfl⟩
      rw [hdef]
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc₀⟩
    have hsz_ps : ∀ p ∈ ps, polySize p ≤ 256 := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hlen : c₀.length ≤ 8 :=
        Nat.le_trans (parityClausesAux_len_le (rowSupport M i) (b i) c₀ hc₀) (hwt i)
      have hlen' : (liftClause 9 c₀).length ≤ 8 := by simp [liftClause, hlen]
      exact Nat.le_trans (polySize_clausePoly_le _) (Nat.pow_le_pow_right (by decide) hlen')
    have hps_sum : ps.sum = rowPoly i := by
      dsimp only [ps, cs]
      rw [← parityClausesAux_map_castAdd 9 (rowSupport M i) (b i),
        parityClausesAux_sum_clausePoly_zmod2]
      dsimp only [rowPoly, origVar]
      rw [List.map_map]
      rfl
    have hps_len : ps.length ≤ 256 := by
      dsimp only [ps, cs]
      rw [List.length_map, List.length_map]
      exact Nat.le_trans (parityClausesAux_length_le_pow (rowSupport M i) (b i))
        (Nat.pow_le_pow_right (by decide) (hwt i))
    obtain ⟨ss', idx, hlen', hidx, hget, hpres, hsum⟩ :=
      pc_sum_axioms axioms 256 ps hmem_ps hsz_ps ss
    refine ⟨ss', idx, hlen', hidx, hps_sum ▸ hget, hpres, ?_⟩
    have hpow : (ps.length + 1) ^ 2 ≤ 257 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul : (ps.length + 1) ^ 2 * 257 ≤ 257 ^ 2 * 257 := Nat.mul_le_mul_right 257 hpow
    exact Nat.le_trans hsum (Nat.add_le_add_left hmul _)
  have hfold : ∀ (rows : List (Fin (2 * n))),
      ∃ (ss : List (PCStep (ZMod 2) N)) (idx : Nat),
        idx < ss.length ∧
        (pcLines axioms ss).getD idx 0 = (rows.map fun i => if u i then rowPoly i else 0).sum ∧
        ((pcLines axioms ss).map polySize).sum ≤
          rows.length * (257 ^ 2 * 257 + 9 * (rows.length + 1)) := by
    intro rows
    induction rows with
    | nil =>
        let s0 : PCStep (ZMod 2) N := .lincomb 0 0 0 0
        refine ⟨[s0], 0, by simp, ?_, ?_⟩
        · simp [pcLines, pcLinesAux, pcEvalStep, s0]
        · simp [pcLines, pcLinesAux, pcEvalStep, s0, polySize]
    | cons i rest ih =>
        obtain ⟨ss1, idxR, hidxR, hgetR, hsum1⟩ := ih
        cases hui : u i with
        | false =>
            refine ⟨ss1, idxR, hidxR, ?_, ?_⟩
            · simp only [List.map_cons, hui, Bool.false_eq_true, ↓reduceIte, List.sum_cons,
                zero_add]
              exact hgetR
            · have hle : rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1)) ≤
                  (rest.length + 1) * (257 ^ 2 * 257 + 9 * (rest.length + 1 + 1)) :=
                Nat.mul_le_mul (Nat.le_succ _) (by omega)
              simp only [List.length_cons]
              exact Nat.le_trans hsum1 hle
        | true =>
            obtain ⟨ss2, idxI, hlen2, hidxI, hgetI, hpres2, hsum2⟩ := hderive_row i ss1
            have hgetR2 : (pcLines axioms ss2).getD idxR 0 =
                (rest.map fun k => if u k then rowPoly k else 0).sum := by
              rw [hpres2 idxR hidxR]
              exact hgetR
            let sAdd : PCStep (ZMod 2) N := .lincomb 1 idxI 1 idxR
            refine ⟨ss2 ++ [sAdd], ss2.length, by simp, ?_, ?_⟩
            · rw [pcLines_getD_last]
              simp only [pcEvalStep, sAdd, one_smul, hgetI, hgetR2, List.map_cons, hui,
                ↓reduceIte, List.sum_cons]
            · rw [pcLines_append_one, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have hrest_sz : polySize ((rest.map fun k => if u k then rowPoly k else 0).sum) ≤
                  9 * rest.length := by
                clear hsum2 hsum1 hpres2 hgetR2 hgetR hidxR ss1 ss2 idxI idxR hlen2 hidxI hgetI sAdd
                induction rest with
                | nil => simp [polySize]
                | cons k ks ihk =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
                    have hk : polySize (if u k then rowPoly k else 0) ≤ 9 := by
                      cases u k
                      · simp [polySize]
                      · exact hrow_polySize k
                    exact Nat.le_trans (polySize_add_le _ _) (by omega)
              have hadd_sz : polySize (pcEvalStep axioms (pcLines axioms ss2) sAdd) ≤
                  9 * (rest.length + 1) := by
                have hev : pcEvalStep axioms (pcLines axioms ss2) sAdd =
                    rowPoly i + (rest.map fun k => if u k then rowPoly k else 0).sum := by
                  simp only [pcEvalStep, sAdd, one_smul, hgetI, hgetR2]
                rw [hev]
                have hi9 := hrow_polySize i
                exact Nat.le_trans (polySize_add_le _ _) (by omega)
              have hmono : rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1)) ≤
                  rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1 + 1)) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [List.length_cons, Nat.succ_mul]
              calc ((pcLines axioms ss2).map polySize).sum +
                    polySize (pcEvalStep axioms (pcLines axioms ss2) sAdd)
                  ≤ (((pcLines axioms ss1).map polySize).sum + 257 ^ 2 * 257) +
                      9 * (rest.length + 1) := Nat.add_le_add hsum2 hadd_sz
                _ ≤ (rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1)) + 257 ^ 2 * 257) +
                      9 * (rest.length + 1) :=
                    Nat.add_le_add_right (Nat.add_le_add_right hsum1 _) _
                _ ≤ (rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1 + 1)) + 257 ^ 2 * 257) +
                      9 * (rest.length + 1 + 1) :=
                    Nat.add_le_add (Nat.add_le_add_right hmono _) (by omega)
                _ = rest.length * (257 ^ 2 * 257 + 9 * (rest.length + 1 + 1)) +
                      (257 ^ 2 * 257 + 9 * (rest.length + 1 + 1)) := Nat.add_assoc ..
  obtain ⟨ss0, idx0, hidx0, hget0, hsum0⟩ := hfold (List.finRange (2 * n))
  have hsum_eq_one :
      ((List.finRange (2 * n)).map fun i => if u i then rowPoly i else 0).sum = 1 := by
    have hrow_exp : ∀ i : Fin (2 * n),
        (if u i then rowPoly i else 0) =
          ((List.finRange n).map fun j =>
            if u i && M i j then (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))
            else 0).sum +
          if u i && b i then (1 : MvPolynomial (Fin N) (ZMod 2)) else 0 := by
      intro i
      dsimp only [rowPoly, rowSupport]
      rw [sum_map_filter_poly (fun j => M i j)]
      cases hui : u i with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have hz : ((List.finRange n).map fun _ => (0 : MvPolynomial (Fin N) (ZMod 2))).sum = 0 := by
            simp
          rw [hz, add_zero]
      | true =>
          simp only [↓reduceIte, Bool.true_and]
    have hsum_add : ∀ {α : Type} (l : List α) (f g : α → MvPolynomial (Fin N) (ZMod 2)),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro α l f g
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    have hsum_swap : ∀ (l₁ : List (Fin (2 * n))) (l₂ : List (Fin n))
        (g : Fin (2 * n) → Fin n → MvPolynomial (Fin N) (ZMod 2)),
        (l₁.map fun i => (l₂.map fun j => g i j).sum).sum =
          (l₂.map fun j => (l₁.map fun i => g i j).sum).sum := by
      intro l₁ l₂ g
      induction l₁ with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← hsum_add l₂ (g x)]
    rw [List.map_congr_left (fun i _ => hrow_exp i), hsum_add, hsum_swap]
    have hzero : ((List.finRange n).map fun j =>
        ((List.finRange (2 * n)).map fun i =>
          if u i && M i j then (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))
          else 0).sum).sum = 0 := by
      have hj0 : ∀ j : Fin n,
          ((List.finRange (2 * n)).map fun i =>
            if u i && M i j then (MvPolynomial.X (origVar n 8 j) : MvPolynomial (Fin N) (ZMod 2))
            else 0).sum = 0 := fun j => by
        rw [sum_ite_zmod2_eq]
        have hdot : xorList (fun i => u i && M i j) (List.finRange (2 * n)) =
            f2Dot u (fun i => M i j) := by
          dsimp only [f2Dot]
          have hfold_xor : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → Bool) (acc : Bool),
              l.foldl (fun a i => xor a (f i)) acc = xor acc (xorList f l) := by
            intro l f
            induction l with
            | nil => intro acc; simp [xorList]
            | cons x xs ih =>
                intro acc
                simp only [List.foldl_cons, xorList, ih]
                cases acc <;> cases f x <;> cases xorList f xs <;> rfl
          simpa using (hfold_xor (List.finRange (2 * n)) (fun i => u i && M i j) false).symm
        rw [hdot, hker j]
        rfl
      rw [List.map_congr_left (fun j _ => hj0 j)]
      simp
    have hone : ((List.finRange (2 * n)).map fun i =>
        if u i && b i then (1 : MvPolynomial (Fin N) (ZMod 2)) else 0).sum = 1 := by
      rw [sum_ite_zmod2_eq]
      have hdot : xorList (fun i => u i && b i) (List.finRange (2 * n)) = f2Dot u b := by
        dsimp only [f2Dot]
        have hfold_xor : ∀ (l : List (Fin (2 * n))) (f : Fin (2 * n) → Bool) (acc : Bool),
            l.foldl (fun a i => xor a (f i)) acc = xor acc (xorList f l) := by
          intro l f
          induction l with
          | nil => intro acc; simp [xorList]
          | cons x xs ih =>
              intro acc
              simp only [List.foldl_cons, xorList, ih]
              cases acc <;> cases f x <;> cases xorList f xs <;> rfl
        simpa using (hfold_xor (List.finRange (2 * n)) (fun i => u i && b i) false).symm
      rw [hdot, hrhs]
      rfl
    rw [hzero, hone, zero_add]
  let sFin : PCStep (ZMod 2) N := .lincomb 1 idx0 0 idx0
  have hfin_eval : pcEvalStep axioms (pcLines axioms ss0) sFin = 1 := by
    simp only [pcEvalStep, sFin, one_smul, zero_smul, add_zero, hget0, hsum_eq_one]
  let π : PCProof (ZMod 2) axioms :=
    { steps := ss0 ++ [sFin]
      last_one := by
        rw [pcLines_append_one, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, hfin_eval] }
  refine ⟨π, ?_⟩
  dsimp only [PCProof.size, π]
  rw [pcLines_append_one, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hfin_sz : polySize (pcEvalStep axioms (pcLines axioms ss0) sFin) ≤ 1 := by
    rw [hfin_eval, ← MvPolynomial.C_1]
    exact polySize_C_le (1 : ZMod 2)
  rw [List.length_finRange] at hsum0
  have hbound : 2 * n * (257 ^ 2 * 257 + 9 * (2 * n + 1)) + 2 ≤ 40000000 * (n + 1) ^ 2 := by
    have h1 : 257 ^ 2 * 257 = 16974593 := by decide
    rw [h1, Nat.pow_two]
    have h2 : 16974593 + 9 * (2 * n + 1) ≤ 17000000 * (n + 1) := by omega
    have h3 : 2 * n * (16974593 + 9 * (2 * n + 1)) ≤ 2 * (n + 1) * (17000000 * (n + 1)) :=
      Nat.mul_le_mul (by omega) h2
    have h4 : 2 * (n + 1) * (17000000 * (n + 1)) = 34000000 * ((n + 1) * (n + 1)) := by ring
    have h5 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    omega
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hsum0 hfin_sz) 1) hbound

/-! ### Part 3C: Unconditional Exponential Separations and `Sym-Res ∥_p PC_{𝔽₂}` -/

/-- Master non-simulation bridge: any `CNFProofSystem` admitting polynomial-size refutations of
`rigidExpanderMod2CNF n` (`1208 ≤ n`) cannot be `p`-simulated by `symResSystem`. -/
theorem symRes_cannot_p_simulate_of_poly_rigid (S : CNFProofSystem)
    (C K : Nat)
    (hub : ∀ n : Nat, 1208 ≤ n → ∃ π : S.Proof (rigidExpanderMod2CNF n), S.size π ≤ C * (n + 2) ^ K) :
    ¬ PSimulates symResSystem S := by
  rintro ⟨c, k, hsim⟩
  let A : Nat := 11674112
  let M : Nat := C + 5000 + 20
  let B : Nat := (c + 1) * (M * (2 * A) ^ (K + 2)) ^ k
  let D : Nat := (K + 2) * k
  obtain ⟨m, hm2, hlt_exp⟩ := exp_dominates_poly D B
  let n : Nat := A * (m + 2)
  have hn : 1208 ≤ n := by dsimp only [n, A]; omega
  obtain ⟨πS, hπS⟩ := hub n hn
  obtain ⟨πSym, hπSym⟩ := hsim πS
  have hlb := (urquhart_symRes_exp_lb hn).2.2.2 πSym
  have hexp_ge : m + 2 ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n) := by
    have hdiv1 : n / 604 = 19328 * (m + 2) := by
      dsimp only [n, A]
      have : 11674112 * (m + 2) = 604 * (19328 * (m + 2)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have hdiv2 : (n / 604) / 2 = 9664 * (m + 2) := by
      rw [hdiv1]
      have : 19328 * (m + 2) = 2 * (9664 * (m + 2)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv2]
    have hsub : 9664 * (m + 2) ≤ 2 * (9664 * (m + 2) + 1) - 8 := by omega
    have hsq : (9664 * (m + 2)) ^ 2 ≤ (2 * (9664 * (m + 2) + 1) - 8) ^ 2 :=
      Nat.pow_le_pow_left hsub 2
    have hmul : 8 * n * (m + 2) ≤ (9664 * (m + 2)) ^ 2 := by
      dsimp only [n, A]
      have h1 : 8 * (11674112 * (m + 2)) * (m + 2) = 93392896 * (m + 2) ^ 2 := by ring
      have h2 : (9664 * (m + 2)) ^ 2 = 93392896 * (m + 2) ^ 2 := by ring
      exact Nat.le_of_eq (h1.trans h2.symm)
    have h8n_pos : 0 < 8 * n := by omega
    exact (Nat.le_div_iff_mul_le h8n_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans hmul hsq)
  have h2m_le : 2 ^ m ≤ πSym.size := by
    have h1 : 2 ^ m ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (m + 2) ≤ 2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) :=
      Nat.pow_le_pow_right (by decide) hexp_ge
    exact Nat.le_trans h1 (Nat.le_trans h2 hlb)
  have hcsz := cnfSize_rigidExpanderMod2CNF_le (by omega : 8 ≤ n)
  have hbase : S.size πS + cnfSize (rigidExpanderMod2CNF n) + (n + 9) + 2 ≤
      M * (n + 2) ^ (K + 2) := by
    have h1 : (n + 2) ^ K ≤ (n + 2) ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 2 ≤ (n + 2) ^ (K + 2) := by
      have : (n + 2) ^ 1 ≤ (n + 2) ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have h4 : 1 ≤ (n + 2) ^ (K + 2) := Nat.pow_pos (by omega)
    have hS : S.size πS ≤ C * (n + 2) ^ (K + 2) := Nat.le_trans hπS (Nat.mul_le_mul_left C h1)
    have hC : cnfSize (rigidExpanderMod2CNF n) ≤ 5000 * (n + 2) ^ (K + 2) :=
      Nat.le_trans hcsz (Nat.mul_le_mul_left 5000 h2)
    have hN : (n + 9) + 2 ≤ 20 * (n + 2) ^ (K + 2) := by
      have : (n + 9) + 2 ≤ (n + 2) + 9 * 1 := by omega
      have h9 : 9 * 1 ≤ 9 * (n + 2) ^ (K + 2) := Nat.mul_le_mul_left 9 h4
      have h10 : (n + 2) ^ (K + 2) + 9 * (n + 2) ^ (K + 2) ≤ 20 * (n + 2) ^ (K + 2) := by
        have : 10 ≤ 20 := by decide
        calc (n + 2) ^ (K + 2) + 9 * (n + 2) ^ (K + 2)
            = 10 * (n + 2) ^ (K + 2) := by ring
          _ ≤ 20 * (n + 2) ^ (K + 2) := Nat.mul_le_mul_right _ this
      exact Nat.le_trans this (Nat.le_trans (Nat.add_le_add h3 h9) h10)
    dsimp only [M]
    have hdist : (C + 5000 + 20) * (n + 2) ^ (K + 2) =
        C * (n + 2) ^ (K + 2) + 5000 * (n + 2) ^ (K + 2) + 20 * (n + 2) ^ (K + 2) := by ring
    rw [hdist, Nat.add_assoc (S.size πS + cnfSize (rigidExpanderMod2CNF n))]
    exact Nat.add_le_add (Nat.add_le_add hS hC) hN
  have hn_le_Am : n + 2 ≤ 2 * A * (m + 2) := by
    have h2le : 2 ≤ A * (m + 2) := by
      have : 1 ≤ m + 2 := Nat.succ_pos _
      calc 2 ≤ A := by decide
        _ = A * 1 := (Nat.mul_one A).symm
        _ ≤ A * (m + 2) := Nat.mul_le_mul_left A this
    calc n + 2 = A * (m + 2) + 2 := rfl
      _ ≤ A * (m + 2) + A * (m + 2) := Nat.add_le_add_left h2le _
      _ = 2 * A * (m + 2) := by ring
  have hbase2 : S.size πS + cnfSize (rigidExpanderMod2CNF n) + (n + 9) + 2 ≤
      M * (2 * A) ^ (K + 2) * (m + 2) ^ (K + 2) := by
    calc _ ≤ M * (n + 2) ^ (K + 2) := hbase
      _ ≤ M * (2 * A * (m + 2)) ^ (K + 2) := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn_le_Am _)
      _ = M * ((2 * A) ^ (K + 2) * (m + 2) ^ (K + 2)) := by rw [Nat.mul_pow]
      _ = M * (2 * A) ^ (K + 2) * (m + 2) ^ (K + 2) := by rw [Nat.mul_assoc]
  have hsim_le : πSym.size ≤ B * (m + 2) ^ D := by
    calc πSym.size
        ≤ c * (S.size πS + cnfSize (rigidExpanderMod2CNF n) + (n + 9) + 2) ^ k := hπSym
      _ ≤ (c + 1) * (M * (2 * A) ^ (K + 2) * (m + 2) ^ (K + 2)) ^ k :=
          Nat.mul_le_mul (Nat.le_succ c) (Nat.pow_le_pow_left hbase2 k)
      _ = (c + 1) * ((M * (2 * A) ^ (K + 2)) ^ k * ((m + 2) ^ (K + 2)) ^ k) := by rw [Nat.mul_pow]
      _ = B * (m + 2) ^ D := by dsimp only [B, D]; rw [← Nat.pow_mul, Nat.mul_assoc]
  omega

/-- `Sym-Res` cannot `p`-simulate `ParityExtendedResProof` (`Res(⊕)`). -/
theorem symRes_cannot_p_simulate_parityExtended :
    ¬ PSimulates symResSystem parityExtendedSystem := by
  refine symRes_cannot_p_simulate_of_poly_rigid parityExtendedSystem 5 1 fun n hn => ?_
  obtain ⟨π, hπ⟩ := (rigidExpanderMod2CNF_resXor_and_ac02_poly (by omega : 8 ≤ n)).1
  exact ⟨π, by simp only [parityExtendedSystem, Nat.pow_one]; omega⟩

/-- `Sym-Res` cannot `p`-simulate general `DAGResXor` (`Res(⊕)`). -/
theorem symRes_cannot_p_simulate_dagResXor :
    ¬ PSimulates symResSystem dagResXorSystem := by
  refine symRes_cannot_p_simulate_of_poly_rigid dagResXorSystem 400000 3 fun n hn => ?_
  obtain ⟨π, hπ⟩ := (rigidExpanderMod2CNF_resXor_and_ac02_poly (by omega : 8 ≤ n)).2.1
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have h1 : 50000 * (n + 2) ^ 2 + 4 ≤ 60000 * (n + 2) ^ 2 := by
    have : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have h2 : 4 * n + 1 ≤ 4 * (n + 2) := by omega
  have hmul : (50000 * (n + 2) ^ 2 + 4) * (4 * n + 1) ≤ (60000 * (n + 2) ^ 2) * (4 * (n + 2)) :=
    Nat.mul_le_mul h1 h2
  have h3 : (60000 * (n + 2) ^ 2) * (4 * (n + 2)) = 240000 * (n + 2) ^ 3 := by ring
  have h4 : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
  omega

/-- `Sym-Res` cannot `p`-simulate `PC_{𝔽₂}` (`pcCNFSystem (ZMod 2)`). -/
theorem symRes_cannot_p_simulate_pcF2 :
    ¬ PSimulates symResSystem (pcCNFSystem (ZMod 2)) := by
  refine symRes_cannot_p_simulate_of_poly_rigid (pcCNFSystem (ZMod 2)) 40000000 2 fun n hn => ?_
  obtain ⟨π, hπ⟩ := rigidExpanderMod2CNF_pc_f2_poly (by omega : 8 ≤ n)
  refine ⟨π, Nat.le_trans hπ ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- `PC_{𝔽₂}` cannot `p`-simulate `Sym-Res`, witnessed by Krishnamurthy's `O(n^2)` `Sym-Res`
refutation of `phpCNF n` vs. Razborov's `2^n` `PC_{𝔽₂}` size lower bound (`algCorePC_php_exponential_size_lb`). -/
theorem pcF2_cannot_p_simulate_symRes :
    ¬ PSimulates (pcCNFSystem (ZMod 2)) symResSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, hlt⟩ := exp_dominates_poly (3 * k) (c * 12 ^ k)
  obtain ⟨π, hπ⟩ := krishnamurthy_symRes_php_poly_ub n
  obtain ⟨πPC, hπPC⟩ := hsim π
  have hlb : 2 ^ n ≤ πPC.size := algCorePC_php_exponential_size_lb (ZMod 2) n πPC
  have hbase : π.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 12 * (n + 2) ^ 3 := by
    have hcnf := cnfSize_phpCNF_le n
    have hsq1 : (n + 1) ^ 2 ≤ (n + 2) ^ 3 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : (n + 1) * n ≤ (n + 2) ^ 3 := by
      have h1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      rw [← Nat.pow_two] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 2 ≤ (n + 2) ^ 3 := by
      have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    omega
  have hle : πPC.size ≤ c * 12 ^ k * (n + 2) ^ (3 * k) := by
    calc πPC.size ≤ c * (π.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k := hπPC
      _ ≤ c * (12 * (n + 2) ^ 3) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * (12 ^ k * ((n + 2) ^ 3) ^ k) := by rw [Nat.mul_pow]
      _ = c * 12 ^ k * (n + 2) ^ (3 * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]
  omega

/-- **Unconditional `p`-Incomparability `Sym-Res ∥_p PC_{𝔽₂}` (`symRes_p_incomparable_pcF2`):**
neither `Sym-Res` nor `PC_{𝔽₂}` `p`-simulates the other (`rigidExpanderMod2CNF` separates `PC_{𝔽₂}`
above `Sym-Res`; `phpCNF` separates `Sym-Res` above `PC_{𝔽₂}`). -/
theorem symRes_p_incomparable_pcF2 :
    ¬ PSimulates symResSystem (pcCNFSystem (ZMod 2)) ∧
    ¬ PSimulates (pcCNFSystem (ZMod 2)) symResSystem :=
  ⟨symRes_cannot_p_simulate_pcF2, pcF2_cannot_p_simulate_symRes⟩

/-- `Sym-Res` cannot `p`-simulate depth-`6` `AC⁰[2]`-Frege (`ac02FregeSystem 6`). -/
theorem symRes_cannot_p_simulate_ac02Frege :
    ¬ PSimulates symResSystem (ac02FregeSystem 6) := by
  refine symRes_cannot_p_simulate_of_poly_rigid (ac02FregeSystem 6) 400000000 3 fun n hn => ?_
  obtain ⟨π, hπ⟩ := (rigidExpanderMod2CNF_resXor_and_ac02_poly (by omega : 8 ≤ n)).2.2
  refine ⟨π, Nat.le_trans hπ ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

/-- `Sym-Res` cannot `p`-simulate unrestricted `PK`-Frege (`pkFregeSystem`). -/
theorem symRes_cannot_p_simulate_pkFrege :
    ¬ PSimulates symResSystem pkFregeSystem :=
  fun h => symRes_cannot_p_simulate_ac02Frege (PSimulates.trans h (frege_p_simulates_ac02_frege 6))

/-- `Sym-Res` cannot `p`-simulate Hilbert-style Frege (`fregeSystem`). -/
theorem symRes_cannot_p_simulate_frege :
    ¬ PSimulates symResSystem fregeSystem :=
  fun h => symRes_cannot_p_simulate_pkFrege (PSimulates.trans h frege_p_simulates_pkFrege)

/-- `Sym-Res` cannot `p`-simulate Extended Frege (`efSymbolSystem`). -/
theorem symRes_cannot_p_simulate_efSymbol :
    ¬ PSimulates symResSystem efSymbolSystem :=
  fun h => symRes_cannot_p_simulate_pkFrege (PSimulates.trans h ef_p_simulates_pkFrege)

/-- `Sym-Res` cannot `p`-simulate Extended Resolution (`erSystem`). -/
theorem symRes_cannot_p_simulate_er :
    ¬ PSimulates symResSystem erSystem :=
  fun h => symRes_cannot_p_simulate_pkFrege (PSimulates.trans h er_p_simulates_pkFrege)

/-! ## Section 4: Global Symmetry Breaking in `SR⁻` and Hierarchy Positioning -/

/-- Substitution witness for a global symmetry-breaking clause `[l.neg, π.actLit l]` induced by
an automorphism `π ∈ Aut(F)`: pins `π(l) ↦ true` and pulls back all other variables via `π⁻¹`. -/
def globalSymBreakSubst {n : Nat} (π : SignedPerm n) (l : Lit n) : LitSubst n :=
  let l' := π.actLit l
  fun v =>
    if v = l'.var then .const l'.sign
    else .ofLit (π.invPerm.actLit ⟨v, true⟩)

private theorem globalSymBreakSubst_sat {n : Nat} (π : SignedPerm n) (l : Lit n) :
    substSatClause (globalSymBreakSubst π l) [l.neg, π.actLit l] = true := by
  dsimp only [substSatClause]
  have hm : mapsToTrue (globalSymBreakSubst π l) (π.actLit l) = true := by
    dsimp only [mapsToTrue, substLit, globalSymBreakSubst]
    simp only [↓reduceIte]
    cases (π.actLit l).sign <;> rfl
  have hany : ([l.neg, π.actLit l] : Clause n).any (mapsToTrue (globalSymBreakSubst π l)) = true :=
    List.any_eq_true.mpr ⟨π.actLit l, List.mem_cons_of_mem _ List.mem_cons_self, hm⟩
  rw [hany, Bool.true_or]

private theorem globalSymBreakSubst_mapsToTrue_iff {n : Nat} (π : SignedPerm n) (l w : Lit n) :
    mapsToTrue (globalSymBreakSubst π l) w = true ↔ w = π.actLit l := by
  dsimp only [mapsToTrue, substLit, globalSymBreakSubst]
  cases w with
  | mk wv ws =>
      cases hl' : π.actLit l with
      | mk lv ls =>
          dsimp only
          cases hcmp : decide (wv = lv) with
          | true =>
              have hv : wv = lv := of_decide_eq_true hcmp
              subst hv
              simp only [↓reduceIte]
              cases ws <;> cases ls <;> simp [SubstVal.neg]
          | false =>
              have hv : wv ≠ lv := of_decide_eq_false hcmp
              simp only [hv, ↓reduceIte]
              cases ws <;> simp [SubstVal.neg, hv]

private theorem globalSymBreakSubst_litImage_ne {n : Nat} (π : SignedPerm n) (l w : Lit n)
    (hne : w.var ≠ (π.actLit l).var) :
    litImage (globalSymBreakSubst π l) w = some (π.invPerm.actLit w) := by
  dsimp only [litImage, substLit, globalSymBreakSubst]
  simp only [hne, ↓reduceIte]
  cases hw : w.sign with
  | true =>
      simp only [↓reduceIte]
      cases w with | mk v s => dsimp only at hw; subst hw; rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, SubstVal.neg]
      congr 1
      have hneg := π.invPerm.actLit_negLit ⟨w.var, true⟩
      dsimp only [negLit, Lit.neg] at hneg ⊢
      cases w with
      | mk v s =>
          dsimp only at hw; subst hw
          exact hneg.symm

/-- **Global Symmetry Breaking as a Single `SR⁻` Step (`globalSymBreak_is_srStep`):**
For every `F : CNF n`, every global automorphism `π ∈ Aut(F)`, and every literal `l : Lit n` with
`π(l) ≠ l` and `π(l) ≠ ¬l`, the symmetry-breaking clause `[l.neg, π.actLit l]` is derivable in a
single `SRStep` over `F` using `globalSymBreakSubst π l` (with no new variables). -/
theorem globalSymBreak_is_srStep {n : Nat} {F : CNF n} {π : SignedPerm n}
    (hπ : IsCNFAutomorphism F π) (l : Lit n) :
    Nonempty (SRStep F [l.neg, π.actLit l] (globalSymBreakSubst π l)) := by
  let C : Clause n := [l.neg, π.actLit l]
  let σ : LitSubst n := globalSymBreakSubst π l
  have hcert_for : ∀ D' ∈ reduceCNFSubst σ F,
      ∃ cert : RUPCert n, cert.isValid F (C ++ D') = true := by
    intro D' hD'
    obtain ⟨D, hDF, hred⟩ := List.mem_filterMap.mp hD'
    dsimp only [reduceClauseSubst] at hred
    have ⟨hD_false, hD'_eq⟩ : D.any (mapsToTrue σ) = false ∧ D' = D.filterMap (litImage σ) := by
      cases hany : D.any (mapsToTrue σ) with
      | true => rw [hany] at hred; simp at hred
      | false =>
          rw [hany] at hred
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hred
          exact ⟨rfl, hred.symm⟩
    subst hD'_eq
    obtain ⟨E, hEF, heqE⟩ := hπ.2 D hDF
    have hE_sub : ∀ u ∈ E, u ∈ C ++ D.filterMap (litImage σ) := by
      intro u huE
      have hu_inv : u ∈ π.invPerm.actClause D := (heqE u).mpr huE
      have hwD : π.actLit u ∈ D := by
        have := (SignedPerm.mem_actClause_iff π.invPerm).mp hu_inv
        simpa only [SignedPerm.invPerm_invPerm] using this
      cases hcmp : decide ((π.actLit u).var = (π.actLit l).var) with
      | true =>
          have hv : (π.actLit u).var = (π.actLit l).var := of_decide_eq_true hcmp
          cases hsg : decide ((π.actLit u).sign = (π.actLit l).sign) with
          | true =>
              exfalso
              have hweq : π.actLit u = π.actLit l := by
                cases h1 : π.actLit u; cases h2 : π.actLit l
                have hs := of_decide_eq_true hsg
                rw [h1, h2] at hv hs
                dsimp only at hv hs; subst hv; subst hs; rfl
              have hmt : mapsToTrue σ (π.actLit u) = true :=
                (globalSymBreakSubst_mapsToTrue_iff π l _).mpr hweq
              have hany := List.any_eq_true.mpr ⟨π.actLit u, hwD, hmt⟩
              rw [hD_false] at hany; cases hany
          | false =>
              have hsne : (π.actLit u).sign ≠ (π.actLit l).sign := of_decide_eq_false hsg
              have hwneg : π.actLit u = negLit (π.actLit l) := by
                cases h1 : π.actLit u with
                | mk v1 s1 =>
                    cases h2 : π.actLit l with
                    | mk v2 s2 =>
                        rw [h1, h2] at hv hsne
                        dsimp only at hv hsne; subst hv
                        dsimp only [negLit]
                        cases s1 <;> cases s2 <;> simp_all
              rw [← π.actLit_negLit l] at hwneg
              have hul : u = negLit l := π.actLit_injective hwneg
              rw [hul]
              exact List.mem_append_left _ List.mem_cons_self
      | false =>
          have hne : (π.actLit u).var ≠ (π.actLit l).var := of_decide_eq_false hcmp
          refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨π.actLit u, hwD, ?_⟩)
          rw [globalSymBreakSubst_litImage_ne π l (π.actLit u) hne, SignedPerm.invPerm_actLit]
    cases htaut : isTautClause (C ++ D.filterMap (litImage σ)) with
    | true =>
        exact ⟨mkTautOrChain _ (.chain [] E), (taut_find_valid _ htaut).2⟩
    | false =>
        refine ⟨.chain [] E, ?_⟩
        dsimp only [RUPCert.isValid, unitPropChain]
        refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hEF, ?_⟩
        exact (Clause.falsifiedBy_iff _ E).mpr fun u hu =>
          assignNegClause_falsifies_of_not_taut htaut u (hE_sub u hu)
  -- Collect one verified RUP certificate per clause `D' ∈ reduceCNFSubst σ F`.
  have hbuild_certs : ∀ (Ds : CNF n),
      (∀ D' ∈ Ds, ∃ cert : RUPCert n, cert.isValid F (C ++ D') = true) →
      ∃ certs : List (Clause n × RUPCert n),
        Ds.all (fun D' =>
          certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true := by
    intro Ds
    induction Ds with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons D' rest ih =>
        intro hall
        obtain ⟨cert, hcert⟩ := hall D' List.mem_cons_self
        obtain ⟨certs, hcerts⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        refine ⟨(D', cert) :: certs, ?_⟩
        rw [List.all_eq_true]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact List.any_eq_true.mpr ⟨(x, cert), List.mem_cons_self,
            by simp [hcert]⟩
        · obtain ⟨p, hp, hpok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcerts x hrest)
          exact List.any_eq_true.mpr ⟨p, List.mem_cons_of_mem _ hp, hpok⟩
  obtain ⟨certs, hcerts⟩ := hbuild_certs (reduceCNFSubst σ F) hcert_for
  exact ⟨⟨globalSymBreakSubst_sat π l, certs, hcerts⟩⟩

/-- **Unified Urquhart Separations & Hierarchy Positioning Theorem (`urquhart_symRes_separations`):**
Unites:
1. Unconditional `2^{Ω(n)}` `Sym-Res` lower bound on `rigidExpanderMod2CNF n`,
2. Unconditional non-simulations `¬ PSimulates symResSystem S` for
   `S ∈ {Res(⊕), PC_{𝔽₂}, AC⁰[2]-Frege, PK-Frege, Frege, EF, ER}`,
3. Unconditional `p`-incomparability `Sym-Res ∥_p PC_{𝔽₂}`, and
4. Global symmetry breaking embedding into `SR⁻` (`globalSymBreak_is_srStep`). -/
theorem urquhart_symRes_separations :
    (∀ n : Nat, 1208 ≤ n →
      IsRigidCNF (rigidExpanderMod2CNF n) ∧
      ∀ π : SymResProof (rigidExpanderMod2CNF n),
        2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size) ∧
    ¬ PSimulates symResSystem parityExtendedSystem ∧
    ¬ PSimulates symResSystem dagResXorSystem ∧
    (¬ PSimulates symResSystem (pcCNFSystem (ZMod 2)) ∧
      ¬ PSimulates (pcCNFSystem (ZMod 2)) symResSystem) ∧
    ¬ PSimulates symResSystem (ac02FregeSystem 6) ∧
    ¬ PSimulates symResSystem pkFregeSystem ∧
    ¬ PSimulates symResSystem fregeSystem ∧
    ¬ PSimulates symResSystem efSymbolSystem ∧
    ¬ PSimulates symResSystem erSystem ∧
    (∀ {n : Nat} {F : CNF n} {π : SignedPerm n},
      IsCNFAutomorphism F π → ∀ l : Lit n,
        Nonempty (SRStep F [l.neg, π.actLit l] (globalSymBreakSubst π l))) :=
  ⟨fun _ hn => ⟨(urquhart_symRes_exp_lb hn).1, (urquhart_symRes_exp_lb hn).2.2.2⟩,
   symRes_cannot_p_simulate_parityExtended,
   symRes_cannot_p_simulate_dagResXor,
   symRes_p_incomparable_pcF2,
   symRes_cannot_p_simulate_ac02Frege,
   symRes_cannot_p_simulate_pkFrege,
   symRes_cannot_p_simulate_frege,
   symRes_cannot_p_simulate_efSymbol,
   symRes_cannot_p_simulate_er,
   fun hπ l => globalSymBreak_is_srStep hπ l⟩

end PNP.UrquhartSymRes

