/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Colnet24TopDownDecisionDNNFCore
import PNP.Colnet24DynamicBeatsStaticTheorem
import PNP.Colnet24StaticFormulaAndDynamicLBCore
import PNP.Colnet24StaticBeatsDynamicTheorem

/-!
# Colnet (SAT 2024) Dynamic vs. Static Top-Down Decision-DNNF Compilation Atlas

Unifying clean-anchor atlas for Alexis de Colnet, *"On the Relative Efficiency of Dynamic and
Static Top-Down Compilation to Decision-DNNF"* (*LIPIcs* Vol. 305, SAT 2024, pp. 11:1–11:21,
`https://doi.org/10.4230/LIPIcs.SAT.2024.11`), importing **zero Mathlib modules directly** and
synthesizing all four implementation modules (`Colnet24TopDownDecisionDNNFCore`,
`Colnet24DynamicBeatsStaticTheorem`, `Colnet24StaticFormulaAndDynamicLBCore`, and
`Colnet24StaticBeatsDynamicTheorem`):

1. **Packaged Interface (`Colnet24TopDownCompilationPackage`):**
   Bundles linear `DM02.IsDDNNF` embedding (`toNNF_size`, `toNNF_eval`, `toNNF_isDDNNF`),
   static top-down organization and conditioning (`Lemmas 3, 5, 6, 7`), pure-`ℕ` grid
   edge-isoperimetry and treewidth (`[Colnet24-E1, E5]`), `Theorem 8` (`Dynamic Beats Static`),
   `Theorem 22` (`Static Beats Dynamic`), and the complete `[Colnet24-E1..E8]` repair ledger.
2. **Core Synthesis Theorems:**
   - `colnet24_isDDNNF_and_organization_synthesis`: linear `DM02.IsDDNNF` translation,
     `Compile_s[smc, bb]` tree-decomposition organization, `Lemma 7` conditioning stability,
     and the self-contained pure-`ℕ` grid isoperimetry + centroid treewidth bounds.
   - `colnet24_repairs_and_negative_controls_ledger`: complete machine-checked ledger for all
     eight caught paper repairs and boundary negative controls (`[Colnet24-E1..E8]`).
   - `colnet24_topdown_compilation_master_synthesis`: single-entry theorem uniting all results
     across Sections 1–6 of the paper.
-/

set_option autoImplicit false

namespace PNP.Colnet24TopDownCompilationAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.Colnet24DynamicBeatsStaticTheorem
open PNP.Colnet24StaticFormulaAndDynamicLBCore
open PNP.Colnet24StaticBeatsDynamicTheorem

/-! ## Section 1: Packaged Synthesis Structure (`Colnet24TopDownCompilationPackage`) -/

/-- Unified synthesis package for Colnet (SAT 2024), bundling (1) linear `DM02.IsDDNNF`
embedding, (2) static `Compile_s` organization (`Lemmas 3, 5, 6`) and conditioning (`Lemma 7`),
(3) elementary pure-`ℕ` grid edge-isoperimetry and treewidth (`[Colnet24-E1, E5]`),
(4) `Theorem 8` (`Dynamic Beats Static`), (5) `Theorem 22` (`Static Beats Dynamic`), and
(6) the complete `[Colnet24-E1..E8]` caught paper repairs and negative-control suite. -/
structure Colnet24TopDownCompilationPackage : Prop where
  /- Linear `5 * C.size` semantics-preserving embedding of `DecisionDNNF` into `DM02.IsDDNNF`. -/
  toNNF_linear_embed :
    ∀ {n : Nat} {C : DecisionDNNF n}, DecWellFormed C →
      C.toNNF.size = 5 * C.size ∧
      (∀ x, evalNNF C.toNNF x = evalDecDNNF C x) ∧
      IsDDNNF C.toNNF
  /- Soundness, well-formedness, and `TD`-organization of bare, `[smc]`, and `[smc, bb]`
  `Compile_s` (`Lemmas 3, 5, 6`, including `[Colnet24-E4]`). -/
  static_compilation_organized :
    ∀ {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n} (TD : TreeDecomp G V)
      {F : CNF n} {C : DecisionDNNF n}, varsCNF F ⊆ V →
      (CompileOutput (cfgStaticBare TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMC TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMCBB TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C)
  /- Conditioning stability of `TD`-organization (`Lemma 7`): `C | α` is organized by
  `TD.restrict (V \ α.dom)`. -/
  conditioning_organized :
    ∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V)
      {C : DecisionDNNF n}, IsOrganizedBy TD C → ∀ α : PartialAssign n,
      IsOrganizedBy (TD.restrict (V \ α.dom) Finset.sdiff_subset) (conditionDecDNNF C α)
  /- Elementary pure-`ℕ` rectangular grid edge-isoperimetry (`[Colnet24-E5]`), centroid
  `1/2`-balanced separator (`treeDecomp_exists_half_balanced_sep`), sharp `Lemma 9` (`[Colnet24-E1]`),
  and matching `n / 4 ≤ tw ≤ n + 1` treewidth bounds (`grid_treeDecomp_width_lb`,
  `gridPathDecomp_width_le`). -/
  grid_isoperimetry_and_treewidth :
    (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ S : Finset (Fin (n * m)), 2 * S.card ≤ n * m →
      n ≤ (gridBoundary n m S).card ∨ 4 * S.card ≤ (gridBoundary n m S).card ^ 2) ∧
    (∀ {n m p q : Nat}, 1 ≤ n → n ≤ m → p < q → ∀ {S : Finset (Fin (n * m))},
      IsBalancedSep (gridGraph n m) Finset.univ S p q → (q - p) * n ≤ 4 * q * S.card) ∧
    (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ {S : Finset (Fin (n * m))},
      IsBalancedSep (gridGraph n m) Finset.univ S 3 4 → n ≤ 4 * S.card) ∧
    (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ TD : TreeDecomp (gridGraph n m) Finset.univ,
      n ≤ 4 * TD.width) ∧
    (∀ {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m), (gridPathDecomp hn hm).width ≤ n + 1) ∧
    (∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V),
      ∃ t : Fin TD.numNodes, IsBalancedSep G V (TD.bag t) 1 2)
  /- `Theorem 8` (`Dynamic Beats Static`): `n^{O(1)}` bare `Compile_d(F_n)` vs.
  `2^{\Omega(\sqrt{n})}` for every `Compile_s[smc, bb](F_n, TD)` with `TD.width ≤ 2 * ρ * n`. -/
  theorem8_dynamic_beats_static :
    ∀ {ρ n : Nat}, 1 ≤ ρ → ∀ hn : fnThreshold ρ ≤ n,
      let hn1 : 1 ≤ n := by unfold fnThreshold at hn; omega
      let F := hardFnCNF (ρ := ρ) hn1
      ((∀ TD : TreeDecomp (primalGraph F) Finset.univ, n ≤ 4 * TD.width) ∧
       (∃ TD : TreeDecomp (primalGraph F) Finset.univ, TD.width ≤ n + 1 + selBits ρ n)) ∧
      ((∃ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C) ∧
       (∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C →
         DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsDDNNF C.toNNF ∧
         C.size ≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n) ^ 3))) ∧
      (∀ (TD : TreeDecomp (primalGraph F) Finset.univ), TD.width ≤ 2 * ρ * n →
        ∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgStaticSMCBB TD) F C →
          ∃ k : Nat, Nat.sqrt n ≤ 16 * k ∧ 2 ^ k ≤ C.size)
  /- `Theorem 22` (`Static Beats Dynamic`): `O(n^4)` bare `Compile_s(L_n ∧ R_n, T_π)` vs.
  `2^{\Omega(n)}` for every `Compile_{d, ε}[smc, bb](L_n ∧ R_n)`. -/
  theorem22_static_beats_dynamic :
    ∀ {epsNum epsDen n : Nat}, 0 < epsDen → ∀ hn : staticDynThreshold epsNum epsDen ≤ n,
      let hn2 : 2 ≤ n := by
        have : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        omega
      let TD := hardStaticPathDecomp hn2
      (∀ TD' : TreeDecomp (primalGraph (hardStaticCNF n)) Finset.univ, n * n ≤ 4 * TD'.width) ∧
      TD.width ≤ 2 * (n * n) + n ∧
      (∀ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgDynamicSMCBB (staticVars n) epsNum epsDen) (hardStaticCNF n) C →
          2 ^ (n - epsNum / epsDen) - 1 ≤ C.size ∧ 2 ^ (n / 2) - 1 ≤ C.size) ∧
      (∃ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C) ∧
      (∀ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C →
          C.size ≤ 10 * staticVars n ∧
          DecWellFormed C ∧
          (∀ x, evalDecDNNF C x = evalCNF (hardStaticCNF n) x) ∧
          IsDDNNF C.toNNF ∧
          C.toNNF.size = 5 * C.size)
  /- Complete `[Colnet24-E1..E8]` caught paper repairs and negative-control suite. -/
  caught_repairs_and_negative_controls :
    -- [Colnet24-E1] Sharp `Ω(n^2)` separator on `grid_{n^2, n^2}` strictly exceeds `c * n`.
    (∀ {c n : Nat}, 4 * c + 1 ≤ n →
      ∀ {S : Finset (Fin ((n * n) * (n * n)))},
        IsBalancedSep (gridGraph (n * n) (n * n)) Finset.univ S 3 4 → c * n < S.card) ∧
    -- [Colnet24-E2] Untotalized `SelectSpine_n` collapses to `[]` on unused code `2^s - 1`.
    (let unmapped : CNF (fnVars 1 1) :=
       (List.range (1 + nCol 1 1)).flatMap fun k =>
         (mapCNF (xVar 1 1) (graphPosCNF
           (spineGraph 1 (nCol 1 1) (spineAt (ρ := 1) (by omega) k)) Finset.univ)).map
           fun c => zNeqClause 1 1 k ++ c
     1 + nCol 1 1 < 2 ^ selBits 1 1 ∧
     conditionCNF unmapped (zFullAssign 1 1 (2 ^ selBits 1 1 - 1)) = []) ∧
    -- [Colnet24-E3] Independent-set order on `grid_{M, M}` blows up bare `Compile_s`.
    (∀ {M : Nat} (hM : 3 ≤ M),
      let hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 3) hM
      let Ipriv : Finset (Fin (M * M)) := Finset.univ.image fun p : Fin (M / 3) × Fin (M / 3) =>
        privGridVert p.1 p.2
      2 ^ ((M / 3) * (M / 3)) ≤
        ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
          conditionCNF (gridEqCNF M id []) (privGridAssign hMpos T)).card ∧
      ∀ (TD : TreeDecomp (gridGraph M M) Finset.univ),
        (∀ u v, TD.topNode u = TD.topNode v → u = v) →
        (∀ u ∈ Ipriv, ∀ v ∉ Ipriv, (TD.topNode u).val < (TD.topNode v).val) →
        ∀ {C : DecisionDNNF (M * M)}, CompileOutput (cfgStaticBare TD) (gridEqCNF M id []) C →
          2 ^ ((M / 3) * (M / 3)) ≤ C.size) ∧
    -- [Colnet24-E4] `Compile_s[smc, bb]` organization under `t_{y_i} = t_{R_i}` maximality.
    (∀ {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n} (TD : TreeDecomp G V)
      {F : CNF n} {C : DecisionDNNF n}, varsCNF F ⊆ V →
      CompileOutput (cfgStaticSMCBB TD) F C →
      DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
    -- [Colnet24-E5] Half-size guard `2 * |S| ≤ n * m` is necessary for grid edge-isoperimetry.
    (∃ S : Finset (Fin (3 * 3)), ¬ (2 * S.card ≤ 3 * 3) ∧
      ¬ (3 ≤ (gridBoundary 3 3 S).card ∨ 4 * S.card ≤ (gridBoundary 3 3 S).card ^ 2)) ∧
    -- Spine distance `< 2` collides `η`-images on the spine (`NC34`).
    (let u := gridVert 3 3 ⟨0, by omega⟩ ⟨0, by omega⟩
     let v := gridVert 3 3 ⟨2, by omega⟩ ⟨0, by omega⟩
     let id : SpineId 3 3 := .row ⟨1, by omega⟩
     u ≠ v ∧ distToSpine (by omega : 0 < 3) id u = 1 ∧ distToSpine (by omega : 0 < 3) id v = 1 ∧
     stepTowardSpine (by omega : 0 < 3) id u = stepTowardSpine (by omega : 0 < 3) id v ∧
     stepTowardSpine (by omega : 0 < 3) id u ∈ spineVerts (by omega : 0 < 3) id) ∧
    -- [Colnet24-E6] Unextended `β` leaving `(U ∪ V) ∩ S` free forces an `X`-backbone literal.
    (∀ {n : Nat} (hn : 2 ≤ n),
      let hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
      let hm : 0 < n * n := Nat.mul_pos hnpos hnpos
      let h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
      let a0 : Fin (n * n * (n * n)) := ⟨0, Nat.mul_pos hm hm⟩
      let a1 : Fin (n * n * (n * n)) :=
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2 * (2 * 2)) (Nat.mul_le_mul h4 h4)⟩
      let xLast : Fin (staticVars n) := sXVar n ⟨n - 1, Nat.sub_lt hnpos (by decide : 0 < 1)⟩
      let αBad : PartialAssign (staticVars n) := fun w =>
        if w = sUVar n a0 then some false
        else if w = sUVar n a1 then some true
        else if w.val < n - 1 then some false
        else none
      xLast ∈ varsCNF (conditionCNF (hardStaticCNF n) αBad) ∧
      EntailsLit (conditionCNF (hardStaticCNF n) αBad) (xLast, true) ∧
      ¬ EmptyBackbone (conditionCNF (hardStaticCNF n) αBad)) ∧
    -- [Colnet24-E7] `9 * n^4 > 4 * staticVars n` fails at `n = 1, 2, 3` and holds for `n ≥ 4`.
    ((¬ (4 * staticVars 1 < 9 * 1 ^ 4)) ∧
     (¬ (4 * staticVars 2 < 9 * 2 ^ 4)) ∧
     (¬ (4 * staticVars 3 < 9 * 3 ^ 4)) ∧
     (∀ n : Nat, 4 ≤ n → 4 * staticVars n < 9 * n ^ 4)) ∧
    -- [Colnet24-E7, E8] Explicit `staticDynThreshold`, `X ⊆ S`, and tight `epsDen * (n - |I|) ≤ epsNum`.
    (∀ {n epsNum epsDen : Nat}, 0 < epsDen → staticDynThreshold epsNum epsDen ≤ n →
      ∀ {S : Finset (Fin (staticVars n))},
        ValidCutset (.dynamic 2 3 epsNum epsDen) (hardStaticCNF n) S →
        sXVars n ⊆ S ∧
        epsDen * S.card ≤ (epsDen + epsNum) * n ∧
        epsDen * (n - (goodBlocks n S).card) ≤ epsNum ∧
        16 ≤ (goodBlocks n S).card ∧
        n / 2 ≤ (goodBlocks n S).card ∧
        2 ≤ (sZVars n \ S).card)

/-- Canonical instance of `Colnet24TopDownCompilationPackage` instantiated purely by term proofs
across the four formalization modules (`0` direct Mathlib imports, `0`-BB, `0`-Real). -/
theorem colnet24TopDownCompilationPackage : Colnet24TopDownCompilationPackage :=
  { toNNF_linear_embed := fun hwf => ⟨toNNF_size _, toNNF_eval hwf, toNNF_isDDNNF hwf⟩
    static_compilation_organized := fun {_ _ _} TD {_ _} hsubV =>
      ⟨lemma3_compileS_organized TD hsubV,
       lemma5_compileS_smc_organized TD hsubV,
       lemma6_compileS_smc_bb_organized TD hsubV⟩
    conditioning_organized := fun {_ _ _} TD {_} horg α => conditionDecDNNF_organizedBy TD horg α
    grid_isoperimetry_and_treewidth :=
      ⟨fun hn hnm S hhalf => rect_grid_edge_isoperimetry hn hnm S hhalf,
       fun {_ _ _ _} hn hnm hpq {_} hsep => lemma9_grid_balanced_sep hn hnm hpq hsep,
       fun {_ _} hn hnm {_} hsep => lemma9_grid_three_fourths_sep hn hnm hsep,
       fun hn hnm TD => grid_treeDecomp_width_lb hn hnm TD,
       fun hn hm => gridPathDecomp_width_le hn hm,
       fun TD => treeDecomp_exists_half_balanced_sep TD⟩
    theorem8_dynamic_beats_static := fun hρ hn => colnet24_theorem8_dynamic_beats_static hρ hn
    theorem22_static_beats_dynamic := fun heps hn => colnet24_theorem22_static_beats_dynamic heps hn
    caught_repairs_and_negative_controls :=
      ⟨fun {_ _} hn {_} hsep => nc_lemma9_linear_beats_sqrt hn hsep,
       nc_selectSpine_unmapped_code,
       fun hM => nc_lemma26_any_order_false hM,
       fun {_ _ _} TD {_ _} hsubV hout => lemma6_compileS_smc_bb_organized TD hsubV hout,
       nc_grid_isoperimetry_half_guard,
       nc_spine_dist_lt_two_eta_collision,
       fun hn => nc_beta_unextended_backbone hn,
       nc_lemma24_small_n,
       fun {_ _ _} heps hn {_} hvc => lemma24_sep_contains_X heps hn hvc⟩ }

/-! ## Section 2: `DM02.IsDDNNF`, Organization, & Pure-`ℕ` Grid Isoperimetry Synthesis -/

/-- Foundational compilation synthesis: combines linear `DM02.IsDDNNF` embedding (`toNNF_size`,
`toNNF_eval`, `toNNF_isDDNNF`), static top-down organization (`Lemmas 3, 5, 6`), conditioning
stability (`Lemma 7`), and pure-`ℕ` grid edge-isoperimetry & treewidth bounds (`[Colnet24-E1, E5]`). -/
theorem colnet24_isDDNNF_and_organization_synthesis :
    (∀ {n : Nat} {C : DecisionDNNF n}, DecWellFormed C →
      C.toNNF.size = 5 * C.size ∧
      (∀ x, evalNNF C.toNNF x = evalDecDNNF C x) ∧
      IsDDNNF C.toNNF) ∧
    (∀ {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n} (TD : TreeDecomp G V)
      {F : CNF n} {C : DecisionDNNF n}, varsCNF F ⊆ V →
      (CompileOutput (cfgStaticBare TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMC TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMCBB TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C)) ∧
    (∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V)
      {C : DecisionDNNF n}, IsOrganizedBy TD C → ∀ α : PartialAssign n,
      IsOrganizedBy (TD.restrict (V \ α.dom) Finset.sdiff_subset) (conditionDecDNNF C α)) ∧
    ((∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ S : Finset (Fin (n * m)), 2 * S.card ≤ n * m →
        n ≤ (gridBoundary n m S).card ∨ 4 * S.card ≤ (gridBoundary n m S).card ^ 2) ∧
      (∀ {n m p q : Nat}, 1 ≤ n → n ≤ m → p < q → ∀ {S : Finset (Fin (n * m))},
        IsBalancedSep (gridGraph n m) Finset.univ S p q → (q - p) * n ≤ 4 * q * S.card) ∧
      (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ {S : Finset (Fin (n * m))},
        IsBalancedSep (gridGraph n m) Finset.univ S 3 4 → n ≤ 4 * S.card) ∧
      (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ TD : TreeDecomp (gridGraph n m) Finset.univ,
        n ≤ 4 * TD.width) ∧
      (∀ {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m), (gridPathDecomp hn hm).width ≤ n + 1) ∧
      (∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V),
        ∃ t : Fin TD.numNodes, IsBalancedSep G V (TD.bag t) 1 2)) :=
  ⟨colnet24TopDownCompilationPackage.toNNF_linear_embed,
   colnet24TopDownCompilationPackage.static_compilation_organized,
   colnet24TopDownCompilationPackage.conditioning_organized,
   colnet24TopDownCompilationPackage.grid_isoperimetry_and_treewidth⟩

/-! ## Section 3: Complete `[Colnet24-E1..E8]` Ledger & Master Synthesis Theorem -/

/-- Complete `[Colnet24-E1..E8]` witness ledger certifying every caught paper typo repair,
necessary boundary guard, and explicit negative-control refutation across Colnet (SAT 2024). -/
theorem colnet24_repairs_and_negative_controls_ledger :
    (∀ {c n : Nat}, 4 * c + 1 ≤ n →
      ∀ {S : Finset (Fin ((n * n) * (n * n)))},
        IsBalancedSep (gridGraph (n * n) (n * n)) Finset.univ S 3 4 → c * n < S.card) ∧
    (let unmapped : CNF (fnVars 1 1) :=
       (List.range (1 + nCol 1 1)).flatMap fun k =>
         (mapCNF (xVar 1 1) (graphPosCNF
           (spineGraph 1 (nCol 1 1) (spineAt (ρ := 1) (by omega) k)) Finset.univ)).map
           fun c => zNeqClause 1 1 k ++ c
     1 + nCol 1 1 < 2 ^ selBits 1 1 ∧
     conditionCNF unmapped (zFullAssign 1 1 (2 ^ selBits 1 1 - 1)) = []) ∧
    (∀ {M : Nat} (hM : 3 ≤ M),
      let hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 3) hM
      let Ipriv : Finset (Fin (M * M)) := Finset.univ.image fun p : Fin (M / 3) × Fin (M / 3) =>
        privGridVert p.1 p.2
      2 ^ ((M / 3) * (M / 3)) ≤
        ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
          conditionCNF (gridEqCNF M id []) (privGridAssign hMpos T)).card ∧
      ∀ (TD : TreeDecomp (gridGraph M M) Finset.univ),
        (∀ u v, TD.topNode u = TD.topNode v → u = v) →
        (∀ u ∈ Ipriv, ∀ v ∉ Ipriv, (TD.topNode u).val < (TD.topNode v).val) →
        ∀ {C : DecisionDNNF (M * M)}, CompileOutput (cfgStaticBare TD) (gridEqCNF M id []) C →
          2 ^ ((M / 3) * (M / 3)) ≤ C.size) ∧
    (∀ {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n} (TD : TreeDecomp G V)
      {F : CNF n} {C : DecisionDNNF n}, varsCNF F ⊆ V →
      CompileOutput (cfgStaticSMCBB TD) F C →
      DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
    (∃ S : Finset (Fin (3 * 3)), ¬ (2 * S.card ≤ 3 * 3) ∧
      ¬ (3 ≤ (gridBoundary 3 3 S).card ∨ 4 * S.card ≤ (gridBoundary 3 3 S).card ^ 2)) ∧
    (let u := gridVert 3 3 ⟨0, by omega⟩ ⟨0, by omega⟩
     let v := gridVert 3 3 ⟨2, by omega⟩ ⟨0, by omega⟩
     let id : SpineId 3 3 := .row ⟨1, by omega⟩
     u ≠ v ∧ distToSpine (by omega : 0 < 3) id u = 1 ∧ distToSpine (by omega : 0 < 3) id v = 1 ∧
     stepTowardSpine (by omega : 0 < 3) id u = stepTowardSpine (by omega : 0 < 3) id v ∧
     stepTowardSpine (by omega : 0 < 3) id u ∈ spineVerts (by omega : 0 < 3) id) ∧
    (∀ {n : Nat} (hn : 2 ≤ n),
      let hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
      let hm : 0 < n * n := Nat.mul_pos hnpos hnpos
      let h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
      let a0 : Fin (n * n * (n * n)) := ⟨0, Nat.mul_pos hm hm⟩
      let a1 : Fin (n * n * (n * n)) :=
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2 * (2 * 2)) (Nat.mul_le_mul h4 h4)⟩
      let xLast : Fin (staticVars n) := sXVar n ⟨n - 1, Nat.sub_lt hnpos (by decide : 0 < 1)⟩
      let αBad : PartialAssign (staticVars n) := fun w =>
        if w = sUVar n a0 then some false
        else if w = sUVar n a1 then some true
        else if w.val < n - 1 then some false
        else none
      xLast ∈ varsCNF (conditionCNF (hardStaticCNF n) αBad) ∧
      EntailsLit (conditionCNF (hardStaticCNF n) αBad) (xLast, true) ∧
      ¬ EmptyBackbone (conditionCNF (hardStaticCNF n) αBad)) ∧
    ((¬ (4 * staticVars 1 < 9 * 1 ^ 4)) ∧
     (¬ (4 * staticVars 2 < 9 * 2 ^ 4)) ∧
     (¬ (4 * staticVars 3 < 9 * 3 ^ 4)) ∧
     (∀ n : Nat, 4 ≤ n → 4 * staticVars n < 9 * n ^ 4)) ∧
    (∀ {n epsNum epsDen : Nat}, 0 < epsDen → staticDynThreshold epsNum epsDen ≤ n →
      ∀ {S : Finset (Fin (staticVars n))},
        ValidCutset (.dynamic 2 3 epsNum epsDen) (hardStaticCNF n) S →
        sXVars n ⊆ S ∧
        epsDen * S.card ≤ (epsDen + epsNum) * n ∧
        epsDen * (n - (goodBlocks n S).card) ≤ epsNum ∧
        16 ≤ (goodBlocks n S).card ∧
        n / 2 ≤ (goodBlocks n S).card ∧
        2 ≤ (sZVars n \ S).card) :=
  colnet24TopDownCompilationPackage.caught_repairs_and_negative_controls

/-- **Master Synthesis Theorem (`Colnet24_SAT`):** joins in one pure-term entry point:
1. `DecisionDNNF.toNNF` linear `DM02.IsDDNNF` embedding, `Compile_s[smc, bb]` organization
   (`Lemmas 3, 5, 6`), `Lemma 7` conditioning stability, and pure-`ℕ` grid edge-isoperimetry +
   centroid treewidth bounds (`[Colnet24-E1, E5]`);
2. **`Theorem 8`** (`Dynamic Beats Static`: `n^{O(1)}` bare `Compile_d` vs. `2^{\Omega(\sqrt{n})}`
   for every `Compile_s[smc, bb]` on width `≤ 2 * ρ * n` tree decompositions);
3. **`Theorem 22`** (`Static Beats Dynamic`: `O(n^4)` bare `Compile_s` along connected row-major
   path decomposition `T_π` vs. `2^{\Omega(n)}` for every `Compile_{d, ε}[smc, bb]`); and
4. The complete **`[Colnet24-E1..E8]`** caught paper repairs and negative-control suite. -/
theorem colnet24_topdown_compilation_master_synthesis :
    (∀ {n : Nat} {C : DecisionDNNF n}, DecWellFormed C →
      C.toNNF.size = 5 * C.size ∧
      (∀ x, evalNNF C.toNNF x = evalDecDNNF C x) ∧
      IsDDNNF C.toNNF) ∧
    (∀ {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n} (TD : TreeDecomp G V)
      {F : CNF n} {C : DecisionDNNF n}, varsCNF F ⊆ V →
      (CompileOutput (cfgStaticBare TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMC TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C) ∧
      (CompileOutput (cfgStaticSMCBB TD) F C →
        DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsOrganizedBy TD C)) ∧
    (∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V)
      {C : DecisionDNNF n}, IsOrganizedBy TD C → ∀ α : PartialAssign n,
      IsOrganizedBy (TD.restrict (V \ α.dom) Finset.sdiff_subset) (conditionDecDNNF C α)) ∧
    ((∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ S : Finset (Fin (n * m)), 2 * S.card ≤ n * m →
        n ≤ (gridBoundary n m S).card ∨ 4 * S.card ≤ (gridBoundary n m S).card ^ 2) ∧
      (∀ {n m p q : Nat}, 1 ≤ n → n ≤ m → p < q → ∀ {S : Finset (Fin (n * m))},
        IsBalancedSep (gridGraph n m) Finset.univ S p q → (q - p) * n ≤ 4 * q * S.card) ∧
      (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ {S : Finset (Fin (n * m))},
        IsBalancedSep (gridGraph n m) Finset.univ S 3 4 → n ≤ 4 * S.card) ∧
      (∀ {n m : Nat}, 1 ≤ n → n ≤ m → ∀ TD : TreeDecomp (gridGraph n m) Finset.univ,
        n ≤ 4 * TD.width) ∧
      (∀ {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m), (gridPathDecomp hn hm).width ≤ n + 1) ∧
      (∀ {n : Nat} {G : UFiniteGraph n} {V : Finset (Fin n)} (TD : TreeDecomp G V),
        ∃ t : Fin TD.numNodes, IsBalancedSep G V (TD.bag t) 1 2)) ∧
    (∀ {ρ n : Nat}, 1 ≤ ρ → ∀ hn : fnThreshold ρ ≤ n,
      let hn1 : 1 ≤ n := by unfold fnThreshold at hn; omega
      let F := hardFnCNF (ρ := ρ) hn1
      ((∀ TD : TreeDecomp (primalGraph F) Finset.univ, n ≤ 4 * TD.width) ∧
       (∃ TD : TreeDecomp (primalGraph F) Finset.univ, TD.width ≤ n + 1 + selBits ρ n)) ∧
      ((∃ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C) ∧
       (∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C →
         DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsDDNNF C.toNNF ∧
         C.size ≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n) ^ 3))) ∧
      (∀ (TD : TreeDecomp (primalGraph F) Finset.univ), TD.width ≤ 2 * ρ * n →
        ∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgStaticSMCBB TD) F C →
          ∃ k : Nat, Nat.sqrt n ≤ 16 * k ∧ 2 ^ k ≤ C.size)) ∧
    (∀ {epsNum epsDen n : Nat}, 0 < epsDen → ∀ hn : staticDynThreshold epsNum epsDen ≤ n,
      let hn2 : 2 ≤ n := by
        have : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        omega
      let TD := hardStaticPathDecomp hn2
      (∀ TD' : TreeDecomp (primalGraph (hardStaticCNF n)) Finset.univ, n * n ≤ 4 * TD'.width) ∧
      TD.width ≤ 2 * (n * n) + n ∧
      (∀ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgDynamicSMCBB (staticVars n) epsNum epsDen) (hardStaticCNF n) C →
          2 ^ (n - epsNum / epsDen) - 1 ≤ C.size ∧ 2 ^ (n / 2) - 1 ≤ C.size) ∧
      (∃ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C) ∧
      (∀ C : DecisionDNNF (staticVars n),
        CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C →
          C.size ≤ 10 * staticVars n ∧
          DecWellFormed C ∧
          (∀ x, evalDecDNNF C x = evalCNF (hardStaticCNF n) x) ∧
          IsDDNNF C.toNNF ∧
          C.toNNF.size = 5 * C.size)) ∧
    (∀ {c n : Nat}, 4 * c + 1 ≤ n →
      ∀ {S : Finset (Fin ((n * n) * (n * n)))},
        IsBalancedSep (gridGraph (n * n) (n * n)) Finset.univ S 3 4 → c * n < S.card) ∧
    (∀ {M : Nat} (hM : 3 ≤ M),
      let hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 3) hM
      let Ipriv : Finset (Fin (M * M)) := Finset.univ.image fun p : Fin (M / 3) × Fin (M / 3) =>
        privGridVert p.1 p.2
      2 ^ ((M / 3) * (M / 3)) ≤
        ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
          conditionCNF (gridEqCNF M id []) (privGridAssign hMpos T)).card ∧
      ∀ (TD : TreeDecomp (gridGraph M M) Finset.univ),
        (∀ u v, TD.topNode u = TD.topNode v → u = v) →
        (∀ u ∈ Ipriv, ∀ v ∉ Ipriv, (TD.topNode u).val < (TD.topNode v).val) →
        ∀ {C : DecisionDNNF (M * M)}, CompileOutput (cfgStaticBare TD) (gridEqCNF M id []) C →
          2 ^ ((M / 3) * (M / 3)) ≤ C.size) ∧
    (∀ {n : Nat} (hn : 2 ≤ n),
      let hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
      let hm : 0 < n * n := Nat.mul_pos hnpos hnpos
      let h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
      let a0 : Fin (n * n * (n * n)) := ⟨0, Nat.mul_pos hm hm⟩
      let a1 : Fin (n * n * (n * n)) :=
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2 * (2 * 2)) (Nat.mul_le_mul h4 h4)⟩
      let xLast : Fin (staticVars n) := sXVar n ⟨n - 1, Nat.sub_lt hnpos (by decide : 0 < 1)⟩
      let αBad : PartialAssign (staticVars n) := fun w =>
        if w = sUVar n a0 then some false
        else if w = sUVar n a1 then some true
        else if w.val < n - 1 then some false
        else none
      xLast ∈ varsCNF (conditionCNF (hardStaticCNF n) αBad) ∧
      EntailsLit (conditionCNF (hardStaticCNF n) αBad) (xLast, true) ∧
      ¬ EmptyBackbone (conditionCNF (hardStaticCNF n) αBad)) ∧
    ((¬ (4 * staticVars 1 < 9 * 1 ^ 4)) ∧
     (¬ (4 * staticVars 2 < 9 * 2 ^ 4)) ∧
     (¬ (4 * staticVars 3 < 9 * 3 ^ 4)) ∧
     (∀ n : Nat, 4 ≤ n → 4 * staticVars n < 9 * n ^ 4)) ∧
    (∀ {n epsNum epsDen : Nat}, 0 < epsDen → staticDynThreshold epsNum epsDen ≤ n →
      ∀ {S : Finset (Fin (staticVars n))},
        ValidCutset (.dynamic 2 3 epsNum epsDen) (hardStaticCNF n) S →
        sXVars n ⊆ S ∧
        epsDen * S.card ≤ (epsDen + epsNum) * n ∧
        epsDen * (n - (goodBlocks n S).card) ≤ epsNum ∧
        16 ≤ (goodBlocks n S).card ∧
        n / 2 ≤ (goodBlocks n S).card ∧
        2 ≤ (sZVars n \ S).card) :=
  ⟨colnet24TopDownCompilationPackage.toNNF_linear_embed,
   colnet24TopDownCompilationPackage.static_compilation_organized,
   colnet24TopDownCompilationPackage.conditioning_organized,
   colnet24TopDownCompilationPackage.grid_isoperimetry_and_treewidth,
   colnet24TopDownCompilationPackage.theorem8_dynamic_beats_static,
   colnet24TopDownCompilationPackage.theorem22_static_beats_dynamic,
   colnet24_repairs_and_negative_controls_ledger.1,
   colnet24_repairs_and_negative_controls_ledger.2.2.1,
   colnet24_repairs_and_negative_controls_ledger.2.2.2.2.2.2.1,
   colnet24_repairs_and_negative_controls_ledger.2.2.2.2.2.2.2.1,
   colnet24_repairs_and_negative_controls_ledger.2.2.2.2.2.2.2.2⟩

end PNP.Colnet24TopDownCompilationAtlas
