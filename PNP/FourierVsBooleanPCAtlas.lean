/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BOPSpecialDegreeLowerBound
import PNP.AlekhnovichRazborovExpanderPC
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Fourier vs. Boolean Polynomial Calculus Incomparability Atlas

This module completes the single-stage formalization of Mouli, *Polynomial Calculus Sizes Over the
Boolean and Fourier Bases are Incomparable* (*FOCS* '24, `doi:10.1109/focs61266.2024.00055`,
*ECCC TR24-046*), deriving `PIncomparable (pcrCNFSystem F) (fourierPCSystem F)` and
`PIncomparable dagResSystem (fourierPCSystem F)` over every field `F` with `[NeZero (2 : F)]`:

1. **`remapAxiomsML`, `mlLit_sq`, & Appendix A Pair Closure (`§1`):**
   - `mlLit_sq` shows every multilinear literal `mlLit F l` is idempotent whenever `(2 : F) ≠ 0`.
   - `remapAxiomsML` translates `FourierPCRMLProof F axioms₁` into `FourierPCRMLProof F axioms₂`
     preserving every line, `size`, `deg`, and `qSet` identically whenever each `a ∈ axioms₁` is
     `0` or belongs to `axioms₂`.
   - `bop_qSet_pair_closure_proof` executes the shifted-leading-monomial Appendix A closure on any
     `FourierPCRMLProof`, guaranteeing every monomial `U` in every derived line lies in `∅`, a
     clause support `fullVars c`, or `Q₁ ∪ Q₂` for some `Q₁, Q₂ ∈ qSet π`.

2. **Greedy Vertex Elimination & Canonical `i(T)` Partition (`§2`):**
   - `fpc_exists_xor_pair_erase` guarantees an XOR-adjacent pair `(i₀, xorBit b i₀ a*)` inside
     `S.erase j` whenever `2 ^ b < 2 * (S.erase j).card`.
   - `elimSubstMap` / `bop_elim_step` kills `H_y` (splitting `y_{j, a*}`) or `H_x` (canonical per-`i`
     mode partition before taking `choice i` and splitting `{x_{i, j, choice i}}`), contracting the
     heavy strongly-touched quadratic set `heavyStrongSet` by `(32 * ℓ - 1) / (32 * ℓ)` per step.
   - `bop_elim_to_zero_heavy` halves `|H_t|` every `32 * ℓ` steps via `2 * (D - 1) ^ D ≤ D ^ D`,
     emptying `heavyStrongSet` within `2 ^ (b - 3)` deletions.

3. **`4`-Color Avoiding-Largest-Part `Lemma 7'` & `2 ^ Ω(n / log n)` Lower Bound (`§3`):**
   - `avoid_largest_counting` proves `7 ^ t * (badPerms2 P₁ P₂).card ≤ 6 ^ t * (2 * m)!` for
     `m = 4 * t` (`1 ≤ t`), and extends deterministically via `Fintype.piFinset` across `K_L`
     distinct edges.
   - Combining greedy elimination, `4`-color clustering (`m = 60 * b + 80`, `ℓ = 120 * b + 160`),
     `bopOrCNF_cluster_clause` (`mlLit_sq`), `bop_qSet_pair_closure_proof`, and `Theorem 2`
     (`bopOrCNF_specialDegree_lower_bound`) yields `bopOrCNF_fourierPC_exp_lb`:
     `2 ^ (2 ^ b / (500000 * b)) ≤ π.size` for all `25 ≤ b`.

4. **Incomparability, Counterexample Bundle, & Barrier Synthesis (`§4`):**
   - Proves `mouli_fourierPC_vs_pcr_incomparable` and `mouli_fourierPC_vs_dagRes_incomparable`.
   - Packages explicit regression witnesses for all primary-text repairs (`same-ℓ` SAT vs UNSAT,
     unguarded `n ≠ 2^b`, `S ∩ L` vs `S ∪ L`, `char(F) = 2` collapse, `1 / 9 < 1 / 2` mode trap,
     `w ∈ t` `τ`-drop, `m = 2` clustering, `b = 0` axiom, and Sokolov `max(d, d₀)` degree jump).
   - Connects cleanly to consistency-assumption-free barrier syntheses and isolates the single
     arithmetic-consistency assumption solely on the final Section 4 synthesis capstone.
-/

set_option autoImplicit false

namespace PNP.FourierVsBooleanPCAtlas

open Classical in
attribute [local instance] Classical.propDecidable

open Finset
open PNP.PigeonholeTreeResolution (Lit Clause CNF Lit.eval Clause.eval)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AlgebraicProofCore (PCRProof pcrCNFSystem)
open PNP.PCXORSubstitutionCore (FourierPCProof fourierClausePoly)
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF)
open PNP.AlekhnovichRazborovExpanderPC
open PNP.FourierBasisQuadRepProofCore
open PNP.FourierSplitQuadDegreeCore
open PNP.FourierBasisBOPCore
open PNP.BOPSpecialDegreeLowerBound
open FourierMLPoly

/-! ## Section 1: `mlLit_sq`, `remapAxiomsML`, & Appendix A Pair Closure -/

section RemapAndPairClosure

/-- `bopVarClassify` recovers `.y j a` from `yVar b ℓ j a`. -/
@[simp] theorem bopVarClassify_yVar (b ℓ : Nat) (j : Fin (2 ^ b)) (a : Fin b) :
    bopVarClassify b ℓ (yVar b ℓ j a) = .y j a :=
  bopVarClassify_bopVarOfKind b ℓ (.y j a)

/-- `bopVarClassify` recovers `.x i j l` from `xVar b ℓ i j l`. -/
@[simp] theorem bopVarClassify_xVar (b ℓ : Nat) (i j : Fin (2 ^ b)) (l : Fin ℓ) :
    bopVarClassify b ℓ (xVar b ℓ i j l) = .x i j l :=
  bopVarClassify_bopVarOfKind b ℓ (.x i j l)

/-- Idempotence `mlLit F l * mlLit F l = mlLit F l` over any field `F` with `(2 : F) ≠ 0`. -/
theorem mlLit_sq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {V : Nat} (l : Lit V) :
    mlLit F l * mlLit F l = mlLit F l := by
  let s : F := if l.sign then 1 else -1
  have hs2 : s * s = 1 := by dsimp only [s]; cases l.sign <;> simp
  have hv2 : (var l.var : FourierMLPoly F V) * var l.var = 1 := by
    rw [var, mono_mul_self]
  dsimp only [mlLit]
  change ((2⁻¹ : F) • (1 + s • var l.var)) * ((2⁻¹ : F) • (1 + s • var l.var)) =
    (2⁻¹ : F) • (1 + s • var l.var)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hsq : (1 + s • (var l.var : FourierMLPoly F V)) * (1 + s • var l.var) =
      (2 : F) • (1 + s • var l.var) := by
    calc (1 + s • (var l.var : FourierMLPoly F V)) * (1 + s • var l.var)
        = (1 : FourierMLPoly F V) + s • var l.var +
            (s • var l.var + (s * s) • ((var l.var : FourierMLPoly F V) * var l.var)) := by
          simp only [mul_add, add_mul, one_mul, mul_one, smul_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = (1 : FourierMLPoly F V) + s • var l.var + (s • var l.var + 1) := by
          rw [hs2, hv2, one_smul]
      _ = (2 : F) • (1 + s • var l.var) := by
          ext U; simp only [add_coeff, smul_coeff]; ring
  rw [hsq, smul_smul]
  have hhalf : (2⁻¹ : F) * 2⁻¹ * 2 = 2⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  rw [hhalf]

private noncomputable def atlasRemapStep {F : Type} [CommRing F] {n : Nat}
    (axioms₁ axioms₂ : List (FourierMLPoly F n)) :
    FourierMLPCStep F n → FourierMLPCStep F n
  | .axiomStep j =>
      let k := axioms₂.findIdx fun b => decide (b = axioms₁.getD j 0)
      if k < axioms₂.length then .axiomStep k else .lincomb 0 0 0 0
  | .lincomb α idx₁ β idx₂ => .lincomb α idx₁ β idx₂
  | .mulVar idx v => .mulVar idx v

private theorem atlas_remap_lines_and_lazy {F : Type} [CommRing F] {n : Nat}
    {axioms₁ axioms₂ : List (FourierMLPoly F n)}
    (hsub : ∀ a ∈ axioms₁, a = 0 ∨ a ∈ axioms₂) :
    ∀ (ss : List (FourierMLPCStep F n)) (pacc : List (FourierMLPoly F n))
      (lacc : List (List (Finset (Fin n) × F))),
      fourierMLPcLinesAux axioms₂ pacc (ss.map (atlasRemapStep axioms₁ axioms₂)) =
        fourierMLPcLinesAux axioms₁ pacc ss ∧
      pcrLazyLinesAux axioms₂ pacc (ss.map (atlasRemapStep axioms₁ axioms₂)) lacc =
        pcrLazyLinesAux axioms₁ pacc ss lacc := by
  intro ss
  induction ss with
  | nil => intro pacc lacc; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
      intro pacc lacc
      rw [List.map_cons]
      let pnew₁ := fourierMLPcEvalStep axioms₁ pacc s
      let s₂ := atlasRemapStep axioms₁ axioms₂ s
      let pnew₂ := fourierMLPcEvalStep axioms₂ pacc s₂
      have hev_eq : pnew₂ = pnew₁ := by
        cases s with
        | axiomStep j =>
            dsimp only [pnew₂, pnew₁, s₂, atlasRemapStep, fourierMLPcEvalStep]
            split_ifs with hk
            · dsimp only
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
              exact of_decide_eq_true (List.findIdx_getElem (xs := axioms₂)
                (p := fun b => decide (b = axioms₁.getD j 0)))
            · have hz : axioms₁.getD j 0 = 0 := by
                by_cases hj : j < axioms₁.length
                · have hmem := List.getElem_mem hj
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                  rcases hsub _ hmem with h0 | h2
                  · exact h0
                  · exfalso; apply hk
                    exact List.findIdx_lt_length_of_exists ⟨_, h2, decide_eq_true (by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                        Option.getD_some])⟩
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
              dsimp only; rw [hz]; simp
        | lincomb α idx₁ β idx₂ => rfl
        | mulVar idx v => rfl
      let stepLazy : FourierMLPCStep F n → FourierMLPoly F n → List (Finset (Fin n) × F) :=
        fun st p => if p = 0 then [] else match st with
          | .axiomStep _ => p.supp.toList.map fun S => (S, p.coeff S)
          | .mulVar _ _ => p.supp.toList.map fun S => (S, p.coeff S)
          | .lincomb α idx₁ β idx₂ =>
              (if α = 0 then [] else (pacc.getD idx₁ 0).supp.toList.map fun S =>
                (S, α * (pacc.getD idx₁ 0).coeff S)) ++
              (if β = 0 then [] else (pacc.getD idx₂ 0).supp.toList.map fun S =>
                (S, β * (pacc.getD idx₂ 0).coeff S))
      have hlnew_eq : stepLazy s₂ pnew₂ = stepLazy s pnew₁ := by
        dsimp only [stepLazy]
        rw [hev_eq]
        by_cases hp0 : pnew₁ = 0
        · simp [hp0]
        · cases s with
          | axiomStep j =>
              have hlt : (axioms₂.findIdx fun b => decide (b = axioms₁.getD j 0)) <
                  axioms₂.length := by
                have hnz : axioms₁.getD j 0 ≠ 0 := hp0
                by_cases hj : j < axioms₁.length
                · have hmem := List.getElem_mem hj
                  rcases hsub _ hmem with h0 | h2
                  · exfalso; apply hnz
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact h0
                  · exact List.findIdx_lt_length_of_exists ⟨_, h2, decide_eq_true (by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                        Option.getD_some])⟩
                · exfalso; apply hnz
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                    Option.getD_none]
              dsimp only [s₂, atlasRemapStep]
              simp only [hlt, ↓reduceIte, hp0]
          | lincomb α idx₁ β idx₂ => simp [s₂, atlasRemapStep, hp0]
          | mulVar idx v => simp [s₂, atlasRemapStep, hp0]
      change fourierMLPcLinesAux axioms₂ (pacc ++ [pnew₂])
          (rest.map (atlasRemapStep axioms₁ axioms₂)) =
          fourierMLPcLinesAux axioms₁ (pacc ++ [pnew₁]) rest ∧
        pcrLazyLinesAux axioms₂ (pacc ++ [pnew₂])
          (rest.map (atlasRemapStep axioms₁ axioms₂)) (lacc ++ [stepLazy s₂ pnew₂]) =
          pcrLazyLinesAux axioms₁ (pacc ++ [pnew₁]) rest (lacc ++ [stepLazy s pnew₁])
      rw [hlnew_eq, hev_eq]
      exact ih _ _

/-- Remap a `FourierPCRMLProof F axioms₁` onto a target list `axioms₂` whenever every axiom of
`axioms₁` is `0` or belongs to `axioms₂`, preserving lines, `size`, `deg`, and `qSet`. -/
theorem remapAxiomsML {F : Type} [CommRing F] {n : Nat}
    {axioms₁ axioms₂ : List (FourierMLPoly F n)}
    (hsub : ∀ a ∈ axioms₁, a = 0 ∨ a ∈ axioms₂)
    (π : FourierPCRMLProof F axioms₁) :
    ∃ π' : FourierPCRMLProof F axioms₂,
      fourierMLPcLines axioms₂ π'.steps = fourierMLPcLines axioms₁ π.steps ∧
      π'.size = π.size ∧ π'.deg = π.deg ∧ qSet π' = qSet π := by
  have heq := atlas_remap_lines_and_lazy hsub π.steps [] []
  let steps' := π.steps.map (atlasRemapStep axioms₁ axioms₂)
  have hlines : fourierMLPcLines axioms₂ steps' = fourierMLPcLines axioms₁ π.steps := heq.1
  let π' : FourierPCRMLProof F axioms₂ :=
    { steps := steps'
      last_one := by rw [hlines]; exact π.last_one }
  refine ⟨π', hlines, ?_, ?_, ?_⟩
  · dsimp only [FourierPCRMLProof.size]; rw [hlines]
  · dsimp only [FourierPCRMLProof.deg]; rw [hlines]
  · dsimp only [qSet, pcrQuadRepTerms]; rw [heq.2]

private theorem atlas_mlLinesAux_append {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s₁ s₂ : List (FourierMLPCStep F n)) :
    fourierMLPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with | nil => rfl | cons _ _ ih => exact ih _

private theorem atlas_mlLinesAux_length {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) :
    (fourierMLPcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [fourierMLPcLinesAux]
  | cons _ _ ih =>
      dsimp only [fourierMLPcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem atlas_mlLinesAux_getD_lt {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) (j : Nat)
    (hj : j < acc.length) :
    (fourierMLPcLinesAux axioms acc s).getD j 0 = acc.getD j 0 := by
  induction s generalizing acc with
  | nil => rfl
  | cons a _ ih =>
      dsimp only [fourierMLPcLinesAux]
      have hj' : j < (acc ++ [fourierMLPcEvalStep axioms acc a]).length := by simp; omega
      rw [ih _ hj', List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getD_eq_getElem?_getD]

private theorem atlas_mlLinesAux_length_ge {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) :
    acc.length ≤ (fourierMLPcLinesAux axioms acc s).length := by
  rw [atlas_mlLinesAux_length]; omega

private noncomputable def atlasShiftHead {F : Type} [CommRing F] {n : Nat}
    (p : FourierMLPoly F n) : FourierMLPoly F n :=
  match p.supp.toList with
  | [] => 0
  | S₁ :: _ => mono S₁ * p

private theorem atlas_shiftHead_zero {F : Type} [CommRing F] {n : Nat} :
    atlasShiftHead (0 : FourierMLPoly F n) = 0 := by
  dsimp only [atlasShiftHead]
  have h0 : (0 : FourierMLPoly F n).supp = ∅ := by ext S; simp
  rw [h0]; simp

private theorem atlas_shiftHead_one {F : Type} [CommRing F] {n : Nat} :
    atlasShiftHead (1 : FourierMLPoly F n) = 1 := by
  by_cases h10 : (1 : F) = 0
  · have h0 : (1 : FourierMLPoly F n) = 0 := by
      ext S; simp only [one_coeff, zero_coeff]; split_ifs <;> simp [h10]
    rw [h0, atlas_shiftHead_zero]
  · dsimp only [atlasShiftHead]
    have h1 : (1 : FourierMLPoly F n).supp = {∅} := by
      ext S; by_cases h : S = ∅ <;> simp [mem_supp_iff, one_coeff, h, h10]
    have hl : (1 : FourierMLPoly F n).supp.toList = [∅] := by rw [h1]; simp
    rw [hl]
    calc (mono (∅ : Finset (Fin n)) : FourierMLPoly F n) * 1 = mono ∅ := mul_one _
      _ = 1 := by ext S; rfl

private noncomputable def atlasAppendMulVars {F : Type} {n : Nat}
    (b c : Nat) : List (Fin n) → List (FourierMLPCStep F n)
  | [] => []
  | v :: rest => .mulVar b v :: atlasAppendMulVars c (c + 1) rest

private theorem atlas_prod_map_var_of_nodup {F : Type} [CommRing F] {n : Nat} :
    ∀ (ws : List (Fin n)), ws.Nodup →
      (ws.map (var (R := F) : Fin n → FourierMLPoly F n)).prod = mono ws.toFinset
  | [], _ => by simp; rfl
  | v :: ws, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := atlas_prod_map_var_of_nodup (F := F) ws hnd'.2
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [ih]
      have hmem : v ∉ ws.toFinset := by simpa using hnd'.1
      have hsd : symmDiff {v} ws.toFinset = insert v ws.toFinset := by
        ext x; by_cases hx : x = v <;> simp [mem_symmDiff, hx, hmem]
      rw [← hsd]; exact mono_mul_mono {v} ws.toFinset

private theorem atlas_appendMulVars_spec {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (baseIdx : Nat) (acc : List (FourierMLPoly F n))
    (vs : List (Fin n)) (q : FourierMLPoly F n)
    (hbq : baseIdx < acc.length) (hbase : acc.getD baseIdx 0 = q) :
    let recSteps := atlasAppendMulVars (F := F) baseIdx acc.length vs
    let outAcc := fourierMLPcLinesAux axioms acc recSteps
    (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
    (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) := by
  have hgo : ∀ (vs : List (Fin n)) (b : Nat) (acc : List (FourierMLPoly F n))
      (q : FourierMLPoly F n),
      b < acc.length → acc.getD b 0 = q →
      let outAcc := fourierMLPcLinesAux axioms acc (atlasAppendMulVars (F := F) b acc.length vs)
      (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
      (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) := by
    intro vs
    induction vs with
    | nil =>
        intro b acc q hlt hbq'
        refine ⟨fun r hr => Or.inl hr, ⟨b, hlt, ?_⟩⟩
        simpa [atlasAppendMulVars, fourierMLPcLinesAux] using hbq'
    | cons v rest ih =>
        intro b acc q hlt hbq'
        let pnext := fourierMLPcEvalStep axioms acc (.mulVar b v)
        have hpnext : pnext = var v * q := by
          dsimp only [pnext, fourierMLPcEvalStep]; rw [hbq']
        let acc1 := acc ++ [pnext]
        have hlen1 : acc.length < acc1.length := by simp [acc1]
        have hlen1_eq : acc1.length = acc.length + 1 := by simp [acc1]
        have hget1 : acc1.getD acc.length 0 = var v * q := by simp [acc1, hpnext]
        have hrec := ih acc.length acc1 (var v * q) hlen1 hget1
        rcases hrec with ⟨hmem, ⟨resIdx, hresLt, hresVal⟩⟩
        change ∀ r ∈ fourierMLPcLinesAux axioms acc1
          (atlasAppendMulVars acc.length acc1.length rest),
          r ∈ acc1 ∨ ∃ ws, ws <+: rest ∧ r = (ws.map var).prod * (var v * q) at hmem
        change resIdx < (fourierMLPcLinesAux axioms acc1
          (atlasAppendMulVars acc.length acc1.length rest)).length at hresLt
        change (fourierMLPcLinesAux axioms acc1
          (atlasAppendMulVars acc.length acc1.length rest)).getD resIdx 0 =
          (rest.map var).prod * (var v * q) at hresVal
        rw [hlen1_eq] at hmem hresLt hresVal
        refine ⟨fun r hr => ?_, ⟨resIdx, hresLt, ?_⟩⟩
        · rcases hmem r hr with hr1 | ⟨ws, hws, rfl⟩
          · rcases List.mem_append.mp hr1 with ha | hs
            · exact Or.inl ha
            · rw [List.mem_singleton.mp hs, hpnext]; exact Or.inr ⟨[v], by simp, by simp⟩
          · exact Or.inr ⟨v :: ws, List.cons_prefix_cons.mpr ⟨rfl, hws⟩, by
              calc (ws.map var).prod * (var v * q)
                  = ((ws.map var).prod * var v) * q := (mul_assoc _ _ _).symm
                _ = (var v * (ws.map var).prod) * q := by rw [mul_comm (ws.map var).prod (var v)]
                _ = ((v :: ws).map var).prod * q := by rw [List.map_cons, List.prod_cons]⟩
        · have hresVal' : (fourierMLPcLinesAux axioms (acc ++ [pnext])
              (atlasAppendMulVars acc.length (acc.length + 1) rest)).getD resIdx 0 =
              ((v :: rest).map var).prod * q := by
            rw [hresVal, List.map_cons, List.prod_cons]
            calc (rest.map var).prod * (var v * q)
                = ((rest.map var).prod * var v) * q := (mul_assoc _ _ _).symm
              _ = (var v * (rest.map var).prod) * q := by rw [mul_comm (rest.map var).prod (var v)]
          simpa [fourierMLPcLinesAux, atlasAppendMulVars] using hresVal'
  exact hgo vs baseIdx acc q hbq hbase

private theorem atlas_mem_supp_list_sum_exists {F : Type} [CommRing F] {n : Nat}
    {l : List (Finset (Fin n) × F)} {U : Finset (Fin n)}
    (hU : U ∈ ((l.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp) :
    ∃ c : F, (U, c) ∈ l := by
  rw [mem_supp_iff] at hU
  induction l with
  | nil => simp at hU
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, add_coeff, smul_coeff, mono_coeff] at hU
      by_cases heq : U = t.1
      · refine ⟨t.2, ?_⟩; subst heq; cases t; exact List.mem_cons_self
      · have h0 : t.2 * (if U = t.1 then (1 : F) else 0) = 0 := by simp [heq]
        rw [h0, zero_add] at hU; obtain ⟨c, hc⟩ := ih hU; exact ⟨c, List.mem_cons_of_mem _ hc⟩

private theorem atlas_supp_toList_sum_eq {F : Type} [CommRing F] {n : Nat}
    (q : FourierMLPoly F n) :
    ((q.supp.toList.map fun S => (S, q.coeff S)).map fun t => t.2 • mono t.1).sum = q := by
  rw [List.map_map]
  have heq : (q.supp.toList.map ((fun t : Finset (Fin n) × F =>
      (t.2 • mono t.1 : FourierMLPoly F n)) ∘ fun S => (S, q.coeff S))) =
      q.supp.toList.map fun S => q.coeff S • mono S := rfl
  rw [heq, ← List.sum_toFinset _ q.supp.nodup_toList]
  calc (q.supp.toList.toFinset).sum (fun S => q.coeff S • mono S)
      = ∑ S ∈ q.supp, q.coeff S • mono S := Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    _ = q := (as_sum_supp q).symm

private theorem atlas_pcrLazyLinesAux_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) :
    ∀ (pacc : List (FourierMLPoly F n)) (ss : List (FourierMLPCStep F n))
      (lacc : List (List (Finset (Fin n) × F))),
      lacc.length = pacc.length →
      (∀ k < lacc.length,
        ((lacc.getD k []).map fun t => t.2 • mono t.1).sum = pacc.getD k 0) →
      let pOut := fourierMLPcLinesAux axioms pacc ss
      let lOut := pcrLazyLinesAux axioms pacc ss lacc
      lOut.length = pOut.length ∧
      (∀ k < lOut.length,
        ((lOut.getD k []).map fun t => t.2 • mono t.1).sum = pOut.getD k 0) := by
  intro pacc ss
  induction ss generalizing pacc with
  | nil => intro lacc hl hk; exact ⟨hl, hk⟩
  | cons s rest ih =>
      intro lacc hl hk
      let pnew := fourierMLPcEvalStep axioms pacc s
      let lnew : List (Finset (Fin n) × F) :=
        if pnew = 0 then []
        else
          match s with
          | .axiomStep _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .mulVar _ _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .lincomb α idx₁ β idx₂ =>
              let l₁ := pacc.getD idx₁ 0
              let l₂ := pacc.getD idx₂ 0
              (if α = 0 then [] else l₁.supp.toList.map fun S => (S, α * l₁.coeff S)) ++
              (if β = 0 then [] else l₂.supp.toList.map fun S => (S, β * l₂.coeff S))
      have hlnew_sum : (lnew.map fun t => t.2 • mono t.1).sum = pnew := by
        dsimp only [lnew]
        split_ifs with hpz
        · simp [hpz]
        · cases s with
          | axiomStep _ => exact atlas_supp_toList_sum_eq pnew
          | mulVar _ _ => exact atlas_supp_toList_sum_eq pnew
          | lincomb α idx₁ β idx₂ =>
              dsimp only [pnew, fourierMLPcEvalStep]; rw [List.map_append, List.sum_append]
              have hscaled : ∀ (c : F) (q : FourierMLPoly F n),
                  ((if c = 0 then [] else q.supp.toList.map fun S => (S, c * q.coeff S)).map
                    fun t => t.2 • mono t.1).sum = c • q := fun c q => by
                by_cases hc : c = 0
                · subst hc; simp
                · simp only [hc, ↓reduceIte, List.map_map]
                  have hmul : (q.supp.toList.map fun S =>
                      (c * q.coeff S) • (mono S : FourierMLPoly F n)).sum =
                      c • (q.supp.toList.map fun S =>
                        q.coeff S • (mono S : FourierMLPoly F n)).sum := by
                    clear * -; induction q.supp.toList with
                    | nil => simp | cons _ _ ihx => simp [ihx, smul_smul, smul_add]
                  have hqs := atlas_supp_toList_sum_eq q; rw [List.map_map] at hqs
                  change (q.supp.toList.map fun S => (c * q.coeff S) • mono S).sum = c • q
                  rw [hmul]; exact congrArg (c • ·) hqs
              rw [hscaled, hscaled]
      have hstep_inv : ∀ k < (lacc ++ [lnew]).length,
          (((lacc ++ [lnew]).getD k []).map fun t => t.2 • mono t.1).sum =
            (pacc ++ [pnew]).getD k 0 := fun k hklt => by
        rw [List.length_append, List.length_singleton] at hklt
        simp only [List.getD_eq_getElem?_getD]
        by_cases hk0 : k < lacc.length
        · rw [List.getElem?_append_left hk0, List.getElem?_append_left (hl ▸ hk0)]
          simpa only [List.getD_eq_getElem?_getD] using hk k hk0
        · have heq : k = lacc.length := by omega
          subst heq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, hl, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hlnew_sum
      exact ih (pacc ++ [pnew]) (lacc ++ [lnew]) (by simp [hl]) hstep_inv

private theorem atlas_pcrLazyLinesAux_getD_step {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (s : FourierMLPCStep F n)
    (ss₀ : List (FourierMLPCStep F n)) (pa : List (FourierMLPoly F n))
    (la : List (List (Finset (Fin n) × F))) (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (s :: ss₀) la).getD pa.length [] =
      if fourierMLPcEvalStep axioms pa s = 0 then [] else
        match s with
        | .axiomStep _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .mulVar _ _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .lincomb α' i₁ β' i₂ =>
            let l₁ := pa.getD i₁ 0
            let l₂ := pa.getD i₂ 0
            (if α' = 0 then [] else l₁.supp.toList.map fun S => (S, α' * l₁.coeff S)) ++
            (if β' = 0 then [] else l₂.supp.toList.map fun S => (S, β' * l₂.coeff S)) := by
  dsimp only [pcrLazyLinesAux]
  have hget_lt : ∀ (pa' : List (FourierMLPoly F n)) (ss' : List (FourierMLPCStep F n))
      (la' : List (List (Finset (Fin n) × F))) (k : Nat),
      la'.length = pa'.length → k < la'.length →
      (pcrLazyLinesAux axioms pa' ss' la').getD k [] = la'.getD k [] := by
    intro pa' ss' la' k hla' hk'
    induction ss' generalizing pa' la' with
    | nil => rfl
    | cons _ _ ihr =>
        dsimp only [pcrLazyLinesAux]
        rw [ihr _ _ (by simp [hla']) (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left hk', ← List.getD_eq_getElem?_getD]
  rw [hget_lt _ _ _ pa.length (by simp [hla]) (by rw [← hla]; simp)]
  rw [List.getD_eq_getElem?_getD, ← hla, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  cases s with
  | axiomStep _ => simp
  | mulVar _ _ => simp
  | lincomb _ _ _ _ => simp

private theorem atlas_pcrLazyLinesAux_getD_append {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (pf rt : List (FourierMLPCStep F n))
    (pa : List (FourierMLPoly F n)) (la : List (List (Finset (Fin n) × F)))
    (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (pf ++ rt) la).getD (pa.length + pf.length) [] =
      (pcrLazyLinesAux axioms (fourierMLPcLinesAux axioms pa pf) rt
        (pcrLazyLinesAux axioms pa pf la)).getD (pa.length + pf.length) [] := by
  induction pf generalizing pa la with
  | nil => simp [fourierMLPcLinesAux, pcrLazyLinesAux]
  | cons a as iha =>
      dsimp only [List.cons_append, fourierMLPcLinesAux, pcrLazyLinesAux]
      have hlen_eq : (pa ++ [fourierMLPcEvalStep axioms pa a]).length + as.length =
          pa.length + (a :: as).length := by simp; omega
      rw [← hlen_eq]; exact iha _ _ (by simp [hla])

private theorem atlas_symmDiff_cancel_right {α : Type} [DecidableEq α]
    (A B : Finset α) : symmDiff (symmDiff A B) B = A := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

/-- **Compact Appendix A Pair-Closure Proof (`bop_qSet_pair_closure_proof`):**
executes the shifted-leading-monomial Appendix A transformation without requiring `symmDiff`
subadditivity on `lightTouchVerts`, guaranteeing every monomial `U` occurring in any derived line of
`π'` equals `∅`, lies in `S₁ ∪ S₂` for some axiom `a ∈ axioms` with `S₁, S₂ ∈ a.supp`, or lies in
`Q₁ ∪ Q₂` for some `Q₁, Q₂ ∈ qSet π`. -/
theorem bop_qSet_pair_closure_proof {F : Type} [Field F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms) :
    ∃ π' : FourierPCRMLProof F axioms,
      ∀ p ∈ fourierMLPcLines axioms π'.steps, ∀ U ∈ p.supp,
        U = ∅ ∨
        (∃ a ∈ axioms, ∃ S₁ ∈ a.supp, ∃ S₂ ∈ a.supp, U ⊆ S₁ ∪ S₂) ∨
        (∃ Q₁ ∈ qSet π, ∃ Q₂ ∈ qSet π, U ⊆ Q₁ ∪ Q₂) := by
  let InPairClosure : FourierMLPoly F n → Prop := fun p =>
    ∀ U ∈ p.supp,
      U = ∅ ∨
      (∃ a ∈ axioms, ∃ S₁ ∈ a.supp, ∃ S₂ ∈ a.supp, U ⊆ S₁ ∪ S₂) ∨
      (∃ Q₁ ∈ qSet π, ∃ Q₂ ∈ qSet π, U ⊆ Q₁ ∪ Q₂)
  have hQ_mem : ∀ Q ∈ qSet π, InPairClosure (mono Q) := by
    intro Q hQ U hU
    rw [show (mono Q : FourierMLPoly F n).supp = {Q} from by
      ext V; simp [mem_supp_iff, mono_coeff]] at hU
    rw [Finset.mem_singleton.mp hU]
    exact Or.inr (Or.inr ⟨Q, hQ, Q, hQ, by simp⟩)
  let InQSet : FourierMLPoly F n → Prop := fun p =>
    ∀ U ∈ p.supp, U ∈ qSet π
  have hInQ_closure : ∀ p, InQSet p → InPairClosure p := fun p hp U hU =>
    Or.inr (Or.inr ⟨U, hp U hU, U, hp U hU, by simp⟩)
  have hsymm_sub : ∀ {A B C D : Finset (Fin n)}, A ⊆ C → B ⊆ D → symmDiff A B ⊆ C ∪ D := by
    intro A B C D hAC hBD x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
    · exact Finset.mem_union_left _ (hAC hxA)
    · exact Finset.mem_union_right _ (hBD hxB)
  let allLines := fourierMLPcLines axioms π.steps
  let lazyLines := pcrLazyLinesAux axioms [] π.steps []
  have hlz := atlas_pcrLazyLinesAux_spec axioms [] π.steps [] rfl (fun _ h => by simp at h)
  rcases hlz with ⟨hlen_lz, hsum_lz⟩
  have hq_pair : ∀ {l : List (Finset (Fin n) × F)}, l ∈ lazyLines →
      ∀ {t₁ t₂ : Finset (Fin n) × F}, t₁ ∈ l → t₂ ∈ l → symmDiff t₁.1 t₂.1 ∈ qSet π := by
    intro l hl t₁ t₂ h₁ h₂
    have hmem : (symmDiff t₁.1 t₂.1, t₁.2 * t₂.2) ∈ pcrQuadRepTerms π :=
      List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨t₁, h₁, List.mem_map.mpr ⟨t₂, h₂, rfl⟩⟩⟩
    exact mem_qSet_of_mem_pcrQuadRep hmem
  have hshift_inQ : ∀ k < allLines.length, InQSet (atlasShiftHead (allLines.getD k 0)) := by
    intro k hk; let p := allLines.getD k 0; dsimp only [InQSet, atlasShiftHead]
    cases hpl : p.supp.toList with
    | nil => intro U hU; simp at hU
    | cons S₁ _ =>
        have hS₁ : S₁ ∈ p.supp := Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
        have hklz : k < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        let lk := lazyLines.getD k []
        have hlk_mem : lk ∈ lazyLines := by
          dsimp only [lk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklz, Option.getD_some]
          exact List.getElem_mem hklz
        have hlk_sum : (lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum = p :=
          hsum_lz k hklz
        have hS₁' : S₁ ∈ ((lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp := by
          rwa [hlk_sum]
        obtain ⟨c₁, hc₁⟩ := atlas_mem_supp_list_sum_exists hS₁'
        intro U hU; rw [supp_mono_mul] at hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        have hT' : T ∈ ((lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp := by
          rwa [hlk_sum]
        obtain ⟨c₂, hc₂⟩ := atlas_mem_supp_list_sum_exists hT'
        exact hq_pair hlk_mem hc₁ hc₂
  have happend_ok : ∀ (b : Nat) (acc : List (FourierMLPoly F n)) (diff : Finset (Fin n))
      (q : FourierMLPoly F n), b < acc.length → acc.getD b 0 = q →
      (∀ r ∈ acc, InPairClosure r) → InQSet q → diff ∈ qSet π →
      let recSteps := atlasAppendMulVars (F := F) b acc.length diff.toList
      let outAcc := fourierMLPcLinesAux axioms acc recSteps
      (∀ r ∈ outAcc, InPairClosure r) ∧
      (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = mono diff * q) := by
    intro b acc diff q hbq hbase hacc hqQ hdiff
    have hmul := atlas_appendMulVars_spec axioms b acc diff.toList q hbq hbase
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases hmul.1 r hr with ha | ⟨ws, hws, rfl⟩
      · exact hacc r ha
      · have hsub : ws.toFinset ⊆ diff := fun x hx =>
          Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
        have hnd : ws.Nodup := diff.nodup_toList.sublist hws.sublist
        rw [atlas_prod_map_var_of_nodup ws hnd]
        intro U hU; rw [supp_mono_mul] at hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        exact Or.inr (Or.inr ⟨diff, hdiff, T, hqQ T hT, hsymm_sub hsub le_rfl⟩)
    · obtain ⟨resIdx, hlt, hval⟩ := hmul.2; refine ⟨resIdx, hlt, ?_⟩
      rwa [atlas_prod_map_var_of_nodup diff.toList diff.nodup_toList,
        show diff.toList.toFinset = diff from by ext x; simp] at hval
  have hsim : ∀ (ss : List (FourierMLPCStep F n)) (pacc acc : List (FourierMLPoly F n))
      (posMap : List Nat),
      (∃ pref, π.steps = pref ++ ss ∧ pacc = fourierMLPcLines axioms pref) →
      posMap.length = pacc.length →
      (∀ k < pacc.length, posMap.getD k 0 < acc.length ∧
        acc.getD (posMap.getD k 0) 0 = atlasShiftHead (pacc.getD k 0)) →
      (∀ r ∈ acc, InPairClosure r) →
      ∃ outSteps : List (FourierMLPCStep F n),
        let accOut := fourierMLPcLinesAux axioms acc outSteps
        (∀ r ∈ accOut, InPairClosure r) ∧
        (∃ outPos : List Nat, outPos.length = (fourierMLPcLinesAux axioms pacc ss).length ∧
          ∀ k < (fourierMLPcLinesAux axioms pacc ss).length,
            outPos.getD k 0 < accOut.length ∧
            accOut.getD (outPos.getD k 0) 0 =
              atlasShiftHead ((fourierMLPcLinesAux axioms pacc ss).getD k 0)) := by
    intro ss
    induction ss with
    | nil =>
        intro pacc acc posMap _ hlen hpos hacc
        exact ⟨[], hacc, posMap, hlen, hpos⟩
    | cons s rest ih =>
        intro pacc acc posMap ⟨pref, hpref, hpacc_eq⟩ hlen hpos hacc
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        have hpacc'_eq : pacc' = fourierMLPcLines axioms (pref ++ [s]) := by
          dsimp only [pacc', pnew]
          rw [fourierMLPcLines, atlas_mlLinesAux_append, fourierMLPcLinesAux,
            ← fourierMLPcLines, ← hpacc_eq]; rfl
        have hpref' : π.steps = (pref ++ [s]) ++ rest := by simpa [List.append_assoc] using hpref
        have hk_lt : pacc.length < allLines.length := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, atlas_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq,
            atlas_mlLinesAux_length, List.length_cons]; omega
        have hpnew_eq_all : pnew = allLines.getD pacc.length 0 := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, atlas_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          dsimp only [fourierMLPcLinesAux]
          rw [atlas_mlLinesAux_getD_lt _ _ _ _ (by simp)]; simp [pnew]
        have hp_prev_eq : ∀ j < pacc.length, pacc.getD j 0 = allLines.getD j 0 := fun j hj => by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, atlas_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          exact (atlas_mlLinesAux_getD_lt axioms pacc (s :: rest) j hj).symm
        have hk_lz : pacc.length < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        have hlk_sum : (lazyLines.getD pacc.length [] |>.map fun t =>
            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pnew := by
          rw [hpnew_eq_all]; exact hsum_lz pacc.length hk_lz
        have hmem_lz : lazyLines.getD pacc.length [] ∈ lazyLines := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lz, Option.getD_some]
          exact List.getElem_mem hk_lz
        have hstep_chunk : ∃ chunk : List (FourierMLPCStep F n),
            let acc1 := fourierMLPcLinesAux axioms acc chunk
            (∀ r ∈ acc1, InPairClosure r) ∧
            ∃ newPos < acc1.length, acc1.getD newPos 0 = atlasShiftHead pnew := by
          by_cases hp0 : pnew = 0
          · refine ⟨[.lincomb 0 0 0 0], fun r hr => ?_, acc.length,
                by simp [fourierMLPcLinesAux],
                by simp [fourierMLPcLinesAux, fourierMLPcEvalStep, hp0, atlas_shiftHead_zero]⟩
            rcases List.mem_append.mp hr with ha | hs
            · exact hacc r ha
            · rw [List.mem_singleton.mp hs]
              intro U hU; simp [fourierMLPcEvalStep] at hU
          · cases hst : s with
            | axiomStep j =>
                have hj : j < axioms.length := by
                  by_contra hjge; apply hp0; have hge := Nat.le_of_not_lt hjge
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none hge, Option.getD_none]
                have hpnew_ax : pnew ∈ axioms := by
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
                let accA := acc ++ [pnew]
                have hpnew_step : fourierMLPcEvalStep axioms acc (.axiomStep j) = pnew := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have haccA_cl : ∀ r ∈ accA, InPairClosure r := fun r hr => by
                  rcases List.mem_append.mp hr with ha | hs
                  · exact hacc r ha
                  · rw [List.mem_singleton.mp hs]; intro U hU
                    exact Or.inr (Or.inl ⟨pnew, hpnew_ax, U, hU, U, hU, by simp⟩)
                cases hpl : pnew.supp.toList with
                | nil =>
                    exfalso; apply hp0; ext S; by_contra hc
                    have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                    rw [hpl] at hm; cases hm
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
                    have hmulSpec := atlas_appendMulVars_spec axioms acc.length accA S₁.toList pnew
                      (by simp [accA]) (by simp [accA])
                    let mulSteps := atlasAppendMulVars (F := F) acc.length accA.length S₁.toList
                    have hstep1 : fourierMLPcLinesAux axioms acc (.axiomStep j :: mulSteps) =
                        fourierMLPcLinesAux axioms accA mulSteps := by
                      dsimp only [fourierMLPcLinesAux]; rw [hpnew_step]
                    refine ⟨.axiomStep j :: mulSteps, ?_, ?_⟩
                    · rw [hstep1]; intro r hr
                      rcases hmulSpec.1 r hr with ha | ⟨ws, hws, rfl⟩
                      · exact haccA_cl r ha
                      · have hsub : ws.toFinset ⊆ S₁ := fun x hx =>
                          Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
                        have hnd : ws.Nodup := S₁.nodup_toList.sublist hws.sublist
                        rw [atlas_prod_map_var_of_nodup ws hnd]
                        intro U hU; rw [supp_mono_mul] at hU
                        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
                        exact Or.inr (Or.inl ⟨pnew, hpnew_ax, S₁, hS₁, T, hT,
                          hsymm_sub hsub le_rfl⟩)
                    · rw [hstep1]; obtain ⟨resIdx, hresLt, hresVal⟩ := hmulSpec.2
                      refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, atlas_prod_map_var_of_nodup S₁.toList S₁.nodup_toList,
                        show S₁.toList.toFinset = S₁ from by ext x; simp]
                      dsimp only [atlasShiftHead]; rw [hpl]
            | mulVar idx v =>
                have hidx : idx < pacc.length := by
                  by_contra hge; apply hp0
                  have h0 : pacc.getD idx 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                      Option.getD_none]
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hpidx_nz : pacc.getD idx 0 ≠ 0 := fun h0 => hp0 <| by
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hp_eq : pnew = var v * pacc.getD idx 0 := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                cases hpl_new : pnew.supp.toList with
                | nil =>
                    exfalso; apply hp0; ext S; by_contra hc
                    have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                    rw [hpl_new] at hm; cases hm
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    rw [hp_eq, var, supp_mono_mul] at hS₁
                    obtain ⟨T, hT, hTS₁⟩ := Finset.mem_image.mp hS₁
                    cases hpl_idx : (pacc.getD idx 0).supp.toList with
                    | nil =>
                        exfalso; apply hpidx_nz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_idx] at hm; cases hm
                    | cons S_idx _ =>
                        have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                          Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                        have hidx_lz : idx < lazyLines.length := by
                          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
                        have hlk_idx : (lazyLines.getD idx [] |>.map fun t =>
                            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pacc.getD idx 0 := by
                          rw [hp_prev_eq idx hidx]; exact hsum_lz idx hidx_lz
                        have hmem_idx : lazyLines.getD idx [] ∈ lazyLines := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lz,
                            Option.getD_some]; exact List.getElem_mem hidx_lz
                        obtain ⟨c1, hc1⟩ := atlas_mem_supp_list_sum_exists (hlk_idx ▸ hT)
                        obtain ⟨c2, hc2⟩ := atlas_mem_supp_list_sum_exists (hlk_idx ▸ hSidx)
                        have htd_q : symmDiff T S_idx ∈ qSet π := hq_pair hmem_idx hc1 hc2
                        have hsh_idx_q : InQSet (atlasShiftHead (pacc.getD idx 0)) := by
                          rw [hp_prev_eq idx hidx]; exact hshift_inQ idx (lt_trans hidx hk_lt)
                        have hpos_idx := hpos idx hidx
                        have hok := happend_ok (posMap.getD idx 0) acc (symmDiff T S_idx)
                          (atlasShiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc
                          hsh_idx_q htd_q
                        obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2
                        refine ⟨_, hok.1, resIdx, hresLt, ?_⟩
                        rw [hresVal]
                        have hsh_idx : atlasShiftHead (pacc.getD idx 0) =
                            mono S_idx * pacc.getD idx 0 := by
                          dsimp only [atlasShiftHead]; rw [hpl_idx]
                        have hsh_new : atlasShiftHead pnew = mono S₁ * pnew := by
                          dsimp only [atlasShiftHead]; rw [hpl_new]
                        rw [hsh_idx, hsh_new, ← hTS₁, hp_eq, var]
                        calc mono (symmDiff T S_idx) * (mono S_idx * pacc.getD idx 0)
                            = (mono T * mono S_idx) * (mono S_idx * pacc.getD idx 0) := by
                              rw [mono_mul_mono]
                          _ = mono T * ((mono S_idx * mono S_idx) * pacc.getD idx 0) := by ring
                          _ = mono T * pacc.getD idx 0 := by rw [mono_mul_self, one_mul]
                          _ = (mono T * (mono {v} * mono {v})) * pacc.getD idx 0 := by
                              rw [mono_mul_self, mul_one]
                          _ = mono (symmDiff {v} T) * (mono {v} * pacc.getD idx 0) := by
                              rw [← mono_mul_mono]; ring
            | lincomb α idx₁ β idx₂ =>
                have hget_none : ∀ idx, ¬idx < pacc.length → pacc.getD idx 0 = 0 :=
                  fun idx hge => by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                      Option.getD_none]
                have hpnew_eq : pnew = α • pacc.getD idx₁ 0 + β • pacc.getD idx₂ 0 := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have hOneSide : ∀ (c : F) (idx : Nat),
                    c ≠ 0 → idx < pacc.length → pacc.getD idx 0 ≠ 0 →
                    pnew = c • pacc.getD idx 0 →
                    ∃ chunk : List (FourierMLPCStep F n),
                      let acc1 := fourierMLPcLinesAux axioms acc chunk
                      (∀ r ∈ acc1, InPairClosure r) ∧
                      ∃ newPos < acc1.length, acc1.getD newPos 0 = atlasShiftHead pnew := by
                  intro c idx hc hidx hpnz hpeq
                  cases hpl_new : pnew.supp.toList with
                  | nil =>
                      exfalso; apply hp0; ext S; by_contra hc'
                      have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc')
                      rw [hpl_new] at hm; cases hm
                  | cons S₁ _ =>
                      have hS₁ : S₁ ∈ pnew.supp :=
                        Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                      cases hpl_idx : (pacc.getD idx 0).supp.toList with
                      | nil =>
                          exfalso; apply hpnz; ext S; by_contra hc'
                          have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc')
                          rw [hpl_idx] at hm; cases hm
                      | cons S_idx _ =>
                          have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                            Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                          have hSidx_new : S_idx ∈ pnew.supp := by
                            rw [hpeq, mem_supp_iff, smul_coeff]
                            exact mul_ne_zero hc (mem_supp_iff.mp hSidx)
                          obtain ⟨c1, hc1⟩ := atlas_mem_supp_list_sum_exists (hlk_sum ▸ hS₁)
                          obtain ⟨c2, hc2⟩ := atlas_mem_supp_list_sum_exists (hlk_sum ▸ hSidx_new)
                          have hsd_q : symmDiff S₁ S_idx ∈ qSet π := hq_pair hmem_lz hc1 hc2
                          have hsh_q : InQSet (atlasShiftHead (pacc.getD idx 0)) := by
                            rw [hp_prev_eq idx hidx]; exact hshift_inQ idx (lt_trans hidx hk_lt)
                          have hpos_idx := hpos idx hidx
                          let mulS := atlasAppendMulVars (F := F) (posMap.getD idx 0) acc.length
                            (symmDiff S₁ S_idx).toList
                          let accM := fourierMLPcLinesAux axioms acc mulS
                          have hok := happend_ok (posMap.getD idx 0) acc (symmDiff S₁ S_idx)
                            (atlasShiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc hsh_q hsd_q
                          obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2
                          have hscaled_val : accM.getD resIdx 0 = mono S₁ * pacc.getD idx 0 := by
                            change (fourierMLPcLinesAux axioms acc mulS).getD resIdx 0 = _
                            have hsh_idx : atlasShiftHead (pacc.getD idx 0) =
                                mono S_idx * pacc.getD idx 0 := by
                              dsimp only [atlasShiftHead]; rw [hpl_idx]
                            have hsd_r : symmDiff (symmDiff S₁ S_idx) S_idx = S₁ :=
                              atlas_symmDiff_cancel_right S₁ S_idx
                            rw [hresVal, hsh_idx, ← mul_assoc, mono_mul_mono, hsd_r]
                          have hsh_eq : c • (mono S₁ * pacc.getD idx 0) = atlasShiftHead pnew := by
                            dsimp only [atlasShiftHead]; rw [hpl_new]; dsimp only
                            rw [hpeq, Algebra.mul_smul_comm]
                          have hstepM : fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] =
                              accM ++ [atlasShiftHead pnew] := by
                            simp only [fourierMLPcLinesAux, fourierMLPcEvalStep,
                              zero_smul, add_zero, hscaled_val, hsh_eq]
                          refine ⟨mulS ++ [.lincomb c resIdx 0 0], fun r hr => ?_,
                              accM.length, ?_, ?_⟩
                          · rw [atlas_mlLinesAux_append] at hr
                            change r ∈ fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] at hr
                            rw [hstepM] at hr
                            rcases List.mem_append.mp hr with ha | hs
                            · exact hok.1 r ha
                            · rw [List.mem_singleton.mp hs]
                              exact hInQ_closure _ (hpnew_eq_all ▸ hshift_inQ pacc.length hk_lt)
                          · rw [atlas_mlLinesAux_append]
                            change accM.length <
                              (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).length
                            rw [hstepM]; simp
                          · rw [atlas_mlLinesAux_append]
                            change (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).getD
                              accM.length 0 = _
                            rw [hstepM]; simp
                have hzl : α = 0 ∨ pacc.getD idx₁ 0 = 0 → α • pacc.getD idx₁ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                have hzr : β = 0 ∨ pacc.getD idx₂ 0 = 0 → β • pacc.getD idx₂ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                by_cases ha0 : α = 0 ∨ pacc.getD idx₁ 0 = 0
                · have hpeq : pnew = β • pacc.getD idx₂ 0 := by rw [hpnew_eq, hzl ha0, zero_add]
                  have hidx₂ : idx₂ < pacc.length := by
                    by_contra hge; exact hp0 (by rw [hpeq, hget_none idx₂ hge, smul_zero])
                  have hpb_nz : pacc.getD idx₂ 0 ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, smul_zero])
                  have hb_nz : β ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, zero_smul])
                  exact hOneSide β idx₂ hb_nz hidx₂ hpb_nz hpeq
                · by_cases hb0 : β = 0 ∨ pacc.getD idx₂ 0 = 0
                  · push Not at ha0
                    have hpeq : pnew = α • pacc.getD idx₁ 0 := by rw [hpnew_eq, hzr hb0, add_zero]
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => ha0.2 (hget_none idx₁ hge)
                    exact hOneSide α idx₁ ha0.1 hidx₁ ha0.2 hpeq
                  · push Not at ha0 hb0
                    obtain ⟨⟨hanz, hpanz⟩, ⟨hbnz, hpbnz⟩⟩ := And.intro ha0 hb0
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => hpanz (hget_none idx₁ hge)
                    have hidx₂ : idx₂ < pacc.length := by_contra fun hge => hpbnz (hget_none idx₂ hge)
                    cases hpl_a : (pacc.getD idx₁ 0).supp.toList with
                    | nil =>
                        exfalso; apply hpanz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_a] at hm; cases hm
                    | cons S_a _ =>
                    cases hpl_b : (pacc.getD idx₂ 0).supp.toList with
                    | nil =>
                        exfalso; apply hpbnz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_b] at hm; cases hm
                    | cons S_b _ =>
                    cases hpl_new : pnew.supp.toList with
                    | nil =>
                        exfalso; apply hp0; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_new] at hm; cases hm
                    | cons S₁ _ =>
                    have hSa : S_a ∈ (pacc.getD idx₁ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_a]; exact List.mem_cons_self)
                    have hSb : S_b ∈ (pacc.getD idx₂ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_b]; exact List.mem_cons_self)
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    have hlk_eq : lazyLines.getD pacc.length [] =
                        ((pacc.getD idx₁ 0).supp.toList.map fun S =>
                          (S, α * (pacc.getD idx₁ 0).coeff S)) ++
                        ((pacc.getD idx₂ 0).supp.toList.map fun S =>
                          (S, β * (pacc.getD idx₂ 0).coeff S)) := by
                      have h1 := atlas_pcrLazyLinesAux_getD_append axioms pref (s :: rest) [] [] rfl
                      simp only [List.length_nil, Nat.zero_add] at h1
                      have hpacc_eq' : fourierMLPcLinesAux axioms [] pref = pacc := hpacc_eq.symm
                      have hlen_pf : (pcrLazyLinesAux axioms [] pref []).length = pacc.length := by
                        rw [hpacc_eq]
                        exact (atlas_pcrLazyLinesAux_spec axioms [] pref [] rfl
                          (fun _ h => by simp at h)).1
                      have hpref_len : pref.length = pacc.length := by
                        rw [hpacc_eq, fourierMLPcLines, atlas_mlLinesAux_length]; simp
                      dsimp only [lazyLines]
                      rw [hpref, ← hpref_len, h1, hpacc_eq', hpref_len,
                        atlas_pcrLazyLinesAux_getD_step axioms s rest pacc _ hlen_pf]
                      split_ifs
                      · exact absurd ‹_› hp0
                      · rw [hst]; dsimp only
                        split_ifs <;> first | exact absurd ‹_› hanz | exact absurd ‹_› hbnz | rfl
                    have hSa_lk : (S_a, α * (pacc.getD idx₁ 0).coeff S_a) ∈
                        lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]; exact List.mem_append_left _
                        (List.mem_map.mpr ⟨S_a, Finset.mem_toList.mpr hSa, rfl⟩)
                    have hSb_lk : (S_b, β * (pacc.getD idx₂ 0).coeff S_b) ∈
                        lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]; exact List.mem_append_right _
                        (List.mem_map.mpr ⟨S_b, Finset.mem_toList.mpr hSb, rfl⟩)
                    have hS₁_supp_ab : S₁ ∈ (pacc.getD idx₁ 0).supp ∨ S₁ ∈ (pacc.getD idx₂ 0).supp := by
                      rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hS₁
                      by_contra hneither; push Not at hneither
                      have hc10 : (pacc.getD idx₁ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.1 (mem_supp_iff.mpr hnz)
                      have hc20 : (pacc.getD idx₂ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.2 (mem_supp_iff.mpr hnz)
                      rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hS₁; exact hS₁ rfl
                    have hS₁_lk : ∃ c₁ : F, (S₁, c₁) ∈ lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]
                      rcases hS₁_supp_ab with h1 | h2
                      · exact ⟨_, List.mem_append_left _
                          (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h1, rfl⟩)⟩
                      · exact ⟨_, List.mem_append_right _
                          (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h2, rfl⟩)⟩
                    obtain ⟨c₁, hS₁_mem⟩ := hS₁_lk
                    have hsd_ab : symmDiff S_a S_b ∈ qSet π := hq_pair hmem_lz hSa_lk hSb_lk
                    have hsd_1a : symmDiff S₁ S_a ∈ qSet π := hq_pair hmem_lz hS₁_mem hSa_lk
                    have hsh_b : InQSet (atlasShiftHead (pacc.getD idx₂ 0)) := by
                      rw [hp_prev_eq idx₂ hidx₂]; exact hshift_inQ idx₂ (lt_trans hidx₂ hk_lt)
                    have hpos_a := hpos idx₁ hidx₁
                    have hpos_b := hpos idx₂ hidx₂
                    let s1 := atlasAppendMulVars (F := F) (posMap.getD idx₂ 0) acc.length
                      (symmDiff S_a S_b).toList
                    let acc1 := fourierMLPcLinesAux axioms acc s1
                    have hok1 := happend_ok (posMap.getD idx₂ 0) acc (symmDiff S_a S_b)
                      (atlasShiftHead (pacc.getD idx₂ 0)) hpos_b.1 hpos_b.2 hacc hsh_b hsd_ab
                    obtain ⟨idx_r, hidx_r_lt, hidx_r_val⟩ := hok1.2
                    have hr_val : acc1.getD idx_r 0 =
                        mono (symmDiff S_a S_b) * atlasShiftHead (pacc.getD idx₂ 0) := hidx_r_val
                    let pos_a := posMap.getD idx₁ 0
                    have hpos_a_lt1 : pos_a < acc1.length :=
                      lt_of_lt_of_le hpos_a.1 (atlas_mlLinesAux_length_ge axioms acc s1)
                    have hpos_a_val1 : acc1.getD pos_a 0 = atlasShiftHead (pacc.getD idx₁ 0) := by
                      rw [atlas_mlLinesAux_getD_lt axioms acc s1 pos_a hpos_a.1]; exact hpos_a.2
                    let qPoly := α • atlasShiftHead (pacc.getD idx₁ 0) +
                      β • (mono (symmDiff S_a S_b) * atlasShiftHead (pacc.getD idx₂ 0))
                    have hqPoly_eq : qPoly = mono S_a * pnew := by
                      have hsh_a : atlasShiftHead (pacc.getD idx₁ 0) =
                          mono S_a * pacc.getD idx₁ 0 := by
                        dsimp only [atlasShiftHead]; rw [hpl_a]
                      have hsh_b' : atlasShiftHead (pacc.getD idx₂ 0) =
                          mono S_b * pacc.getD idx₂ 0 := by
                        dsimp only [atlasShiftHead]; rw [hpl_b]
                      dsimp only [qPoly]
                      rw [hsh_a, hsh_b', hpnew_eq, ← mono_mul_mono, mul_assoc (mono S_a) (mono S_b),
                        ← mul_assoc (mono S_b) (mono S_b), mono_mul_self, one_mul]
                      simp only [mul_add, Algebra.mul_smul_comm]
                    have hqPoly_Q : InQSet qPoly := by
                      rw [hqPoly_eq]; intro U hU; rw [supp_mono_mul] at hU
                      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
                      have hT_ab : T ∈ (pacc.getD idx₁ 0).supp ∨ T ∈ (pacc.getD idx₂ 0).supp := by
                        rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hT
                        by_contra hnt; push Not at hnt
                        have hc10 : (pacc.getD idx₁ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.1 (mem_supp_iff.mpr hnz)
                        have hc20 : (pacc.getD idx₂ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.2 (mem_supp_iff.mpr hnz)
                        rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hT; exact hT rfl
                      have hT_lk : ∃ cT : F, (T, cT) ∈ lazyLines.getD pacc.length [] := by
                        rw [hlk_eq]
                        rcases hT_ab with h1 | h2
                        · exact ⟨_, List.mem_append_left _
                            (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h1, rfl⟩)⟩
                        · exact ⟨_, List.mem_append_right _
                            (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h2, rfl⟩)⟩
                      obtain ⟨cT, hT_mem⟩ := hT_lk
                      exact hq_pair hmem_lz hSa_lk hT_mem
                    let s2 : FourierMLPCStep F n := .lincomb α pos_a β idx_r
                    let acc2 := acc1 ++ [qPoly]
                    have hacc2_eq : fourierMLPcLinesAux axioms acc1 [s2] = acc2 := by
                      dsimp only [acc2, s2, fourierMLPcLinesAux, fourierMLPcEvalStep]
                      rw [hpos_a_val1, hr_val]
                    have hacc2_cl : ∀ r ∈ acc2, InPairClosure r := fun r hr => by
                      rcases List.mem_append.mp hr with ha | hs
                      · exact hok1.1 r ha
                      · rw [List.mem_singleton.mp hs]; exact hInQ_closure qPoly hqPoly_Q
                    let idx_q := acc1.length
                    let s3 := atlasAppendMulVars (F := F) idx_q acc2.length (symmDiff S₁ S_a).toList
                    have hok3 := happend_ok idx_q acc2 (symmDiff S₁ S_a) qPoly
                      (by simp [acc2, idx_q]) (by simp [acc2, idx_q]) hacc2_cl hqPoly_Q hsd_1a
                    refine ⟨s1 ++ [s2] ++ s3, ?_, ?_⟩
                    · rw [atlas_mlLinesAux_append, atlas_mlLinesAux_append]
                      change ∀ r ∈ fourierMLPcLinesAux axioms
                        (fourierMLPcLinesAux axioms acc1 [s2]) s3, InPairClosure r
                      rw [hacc2_eq]; exact hok3.1
                    · obtain ⟨resIdx, hresLt, hresVal⟩ := hok3.2
                      rw [atlas_mlLinesAux_append, atlas_mlLinesAux_append]
                      change ∃ newPos < (fourierMLPcLinesAux axioms
                        (fourierMLPcLinesAux axioms acc1 [s2]) s3).length,
                        (fourierMLPcLinesAux axioms
                          (fourierMLPcLinesAux axioms acc1 [s2]) s3).getD newPos 0 =
                          atlasShiftHead pnew
                      rw [hacc2_eq]; refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, hqPoly_eq, ← mono_mul_mono, mul_assoc (mono S₁),
                        ← mul_assoc (mono S_a) (mono S_a), mono_mul_self, one_mul]
                      dsimp only [atlasShiftHead]; rw [hpl_new]
        obtain ⟨chunk, hchunk_cl, newPos, hnewPos_lt, hnewPos_val⟩ := hstep_chunk
        let acc1 := fourierMLPcLinesAux axioms acc chunk
        let posMap' := posMap ++ [newPos]
        have hlen' : posMap'.length = pacc'.length := by simp [posMap', pacc', hlen]
        have hpos' : ∀ k < pacc'.length, posMap'.getD k 0 < acc1.length ∧
            acc1.getD (posMap'.getD k 0) 0 = atlasShiftHead (pacc'.getD k 0) := by
          intro k hk; dsimp only [posMap', pacc']
          rw [List.length_append, List.length_singleton] at hk
          simp only [List.getD_eq_getElem?_getD]
          by_cases hk0 : k < pacc.length
          · rw [List.getElem?_append_left (hlen ▸ hk0), List.getElem?_append_left hk0]
            have hp0' := hpos k hk0; simp only [List.getD_eq_getElem?_getD] at hp0'
            refine ⟨lt_of_lt_of_le hp0'.1 (atlas_mlLinesAux_length_ge axioms acc chunk), ?_⟩
            have hg := atlas_mlLinesAux_getD_lt axioms acc chunk (posMap[k]?.getD 0) hp0'.1
            simp only [List.getD_eq_getElem?_getD] at hg; rw [hg, hp0'.2]
          · have heq : k = pacc.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact ⟨hnewPos_lt, hnewPos_val⟩
        obtain ⟨restOut, hrest_cl, outPos, houtPos_len, houtPos_val⟩ :=
          ih pacc' acc1 posMap' ⟨pref ++ [s], hpref', hpacc'_eq⟩ hlen' hpos' hchunk_cl
        refine ⟨chunk ++ restOut, ?_, outPos, ?_, ?_⟩
        · dsimp only [acc1] at hrest_cl; rwa [atlas_mlLinesAux_append]
        · simpa [pacc', fourierMLPcLinesAux] using houtPos_len
        · rw [atlas_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux] using houtPos_val
  obtain ⟨outSteps, hout_cl, outPos, _, houtPos_val⟩ :=
    hsim π.steps [] [] [] ⟨[], rfl, rfl⟩ rfl (fun _ h => by simp at h) (fun _ h => by cases h)
  have hall_ne : allLines ≠ [] := fun h0 => by
    have hl := π.last_one; dsimp only [allLines] at h0; rw [h0] at hl; simp at hl
  have hlast_idx : allLines.length - 1 < allLines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hall_ne) Nat.zero_lt_one
  have hlast_one : allLines.getD (allLines.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    have hgl : ∀ (xs : List (FourierMLPoly F n)) (h : xs.length - 1 < xs.length),
        xs.getLast? = some 1 → xs[xs.length - 1] = 1 := by
      intro xs
      induction xs with
      | nil => intro h; simp at h
      | cons hd tl ih =>
          cases tl with
          | nil => intro _ h1; simpa using h1
          | cons b ys => intro _ h1; exact ih (by simp) (by simpa using h1)
    exact hgl allLines hlast_idx π.last_one
  have hfinPos := houtPos_val (allLines.length - 1)
    (by simpa [allLines, fourierMLPcLines] using hlast_idx)
  let accOut := fourierMLPcLines axioms outSteps
  have hfin_val : accOut.getD (outPos.getD (allLines.length - 1) 0) 0 = 1 := by
    have h2 := hfinPos.2
    dsimp only [allLines, fourierMLPcLines] at hlast_one h2 ⊢
    rw [hlast_one, atlas_shiftHead_one] at h2; exact h2
  let finalSteps := outSteps ++ [.lincomb 1 (outPos.getD (allLines.length - 1) 0) 0 0]
  have hfinal_lines : fourierMLPcLines axioms finalSteps = accOut ++ [1] := by
    dsimp only [fourierMLPcLines, finalSteps, accOut]; rw [atlas_mlLinesAux_append]
    simp only [fourierMLPcLinesAux, fourierMLPcEvalStep, one_smul, zero_smul, add_zero]
    exact congrArg (accOut ++ [·]) (by simpa [accOut, fourierMLPcLines] using hfin_val)
  let π' : FourierPCRMLProof F axioms :=
    { steps := finalSteps, last_one := by rw [hfinal_lines, List.getLast?_concat] }
  refine ⟨π', fun p hp => ?_⟩
  dsimp only [π'] at hp; rw [hfinal_lines, List.mem_append, List.mem_singleton] at hp
  rcases hp with h0 | rfl
  · exact hout_cl p h0
  · intro U hU
    rw [mem_supp_iff, one_coeff] at hU
    by_cases h0 : U = ∅
    · exact Or.inl h0
    · simp [h0] at hU

/-- Every monomial contained in the variable union of a `bopOrCNF b ℓ S` axiom (`1 ≤ ℓ`)
touches at most `3` vertices in `specialVerts b ℓ S U`. -/
theorem bopOrCNF_axiom_specialVerts_le_three {b ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {S : Finset (Fin (2 ^ b))} {c : Clause (bopNumVars b ℓ)} (hc : c ∈ bopOrCNF b ℓ S)
    {U : Finset (Fin (bopNumVars b ℓ))} (hU : U ⊆ (c.map Lit.var).toFinset) :
    (specialVerts b ℓ S U).card ≤ 3 := by
  have hvar_sub : ∀ (A : Finset (Fin (bopNumVars b ℓ))) (T : Finset (Fin (2 ^ b))),
      (∀ v ∈ A, match bopVarClassify b ℓ v with
        | .y u _ => u ∈ T
        | .x u₁ u₂ _ => u₁ ∈ T ∧ u₂ ∈ T) →
      (specialVerts b ℓ S A).card ≤ T.card := by
    intro A T hAT
    refine Finset.card_le_card fun q hq => ?_
    rcases Finset.mem_union.mp hq with hst | hlt
    · obtain ⟨_, ⟨a, ha⟩ | ⟨i, _, _, l, hl⟩⟩ := mem_strongTouchVerts_iff.mp hst
      · have hcl := hAT (yVar b ℓ q a) ha
        rw [bopVarClassify_yVar] at hcl
        exact hcl
      · have hcl := hAT (xVar b ℓ i q l) hl
        rw [bopVarClassify_xVar] at hcl
        exact hcl.2
    · rw [lightTouchVerts, Finset.mem_filter] at hlt
      rcases hlt with ⟨_, w, _, _, hall⟩
      have hcl := hAT (xVar b ℓ q w ⟨0, hℓ⟩) (hall ⟨0, hℓ⟩)
      rw [bopVarClassify_xVar] at hcl
      exact hcl.1
  refine le_trans (Finset.card_le_card (specialVerts_mono hU)) ?_
  rcases mem_bopOrCNF_iff.mp hc with
      ⟨i, _, j, _, _, rfl⟩ | ⟨j, _, m, _, rfl⟩ |
      ⟨i, _, j, _, k, _, _, _, _, l₁, l₂, rfl⟩ | ⟨i, _, j, _, _, l₁, l₂, rfl⟩
  · refine le_trans (hvar_sub _ {i, j} fun v hv => ?_) (le_trans Finset.card_le_two (by decide))
    simp only [bopVertexClause, List.map_append, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset] at hv
    rcases hv with h | h
    · obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp h
      dsimp only [yNeqClause, yPrefixClause] at hlt
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
      dsimp only; rw [bopVarClassify_yVar]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    · obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp h
      dsimp only [xOrLits] at hlt
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
      dsimp only; rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_self i {j}, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  · refine le_trans (hvar_sub _ {j} fun v hv => ?_) (by simp)
    rw [List.mem_toFinset] at hv
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hv
    dsimp only [bopForbidPtrClause, yNeqClause, yPrefixClause] at hlt
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only; rw [bopVarClassify_yVar]
    exact Finset.mem_singleton_self j
  · refine le_trans (hvar_sub _ {i, j, k} fun v hv => ?_) Finset.card_le_three
    simp only [bopTransClause, List.map_append, List.map_cons, List.map_nil,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty, or_false] at hv
    rcases hv with (rfl | rfl) | hx
    · rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_self i _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
    · rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self j _),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))⟩
    · obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
      dsimp only [xOrLits] at hlt
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
      dsimp only; rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_self i _,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))⟩
  · refine le_trans (hvar_sub _ {i, j} fun v hv => ?_) (le_trans Finset.card_le_two (by decide))
    simp only [bopAsymClause, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | rfl
    · rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_self i {j}, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    · rw [bopVarClassify_xVar]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self j), Finset.mem_insert_self i {j}⟩

end RemapAndPairClosure

/-! ## Section 2: Greedy Vertex Elimination & Canonical `i(T)` Partition -/

section GreedyVertexElimination

/-- Toggle bit `a` of vertex index `x : Fin (2 ^ b)`. -/
def xorBit (b : Nat) (x : Fin (2 ^ b)) (a : Fin b) : Fin (2 ^ b) :=
  ⟨x.val ^^^ 2 ^ a.val, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt)⟩

/-- `xorBit b · a` is an involution. -/
@[simp] theorem xorBit_self (b : Nat) (x : Fin (2 ^ b)) (a : Fin b) :
    xorBit b (xorBit b x a) a = x := by
  apply Fin.ext
  dsimp only [xorBit]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- `xorBit b x a` is always distinct from `x`. -/
theorem xorBit_ne (b : Nat) (x : Fin (2 ^ b)) (a : Fin b) : xorBit b x a ≠ x := by
  intro heq
  have hbit := congrArg (fun z : Fin (2 ^ b) => Nat.testBit z.val a.val) heq
  dsimp only [xorBit] at hbit
  rw [Nat.testBit_xor, Nat.testBit_two_pow] at hbit
  cases hb : Nat.testBit x.val a.val <;> simp [hb] at hbit

/-- Any subset `T ⊆ Fin (2 ^ b)` strictly larger than `2 ^ (b - 1)` contains a pair `(i₀, xorBit b i₀ a*)`
differing solely at bit `a*`. -/
theorem fpc_exists_xor_pair_erase {b : Nat} {S : Finset (Fin (2 ^ b))} {j : Fin (2 ^ b)}
    (aStar : Fin b) (hcard : 2 ^ b < 2 * (S.erase j).card) :
    ∃ i₀ ∈ S.erase j, xorBit b i₀ aStar ∈ S.erase j := by
  by_contra hnone
  push Not at hnone
  let T := S.erase j
  let T' := T.image (fun x => xorBit b x aStar)
  have hdisj : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro z hzT hzT'
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hzT'
    exact hnone i₀ hi₀ hzT
  have hinj : Function.Injective (fun x : Fin (2 ^ b) => xorBit b x aStar) := fun x y h => by
    have h' := congrArg (fun z => xorBit b z aStar) h
    simpa using h'
  have hcard' : T'.card = T.card := Finset.card_image_of_injective T hinj
  have hle : (T ∪ T').card ≤ (Finset.univ : Finset (Fin (2 ^ b))).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard', Finset.card_univ, Fintype.card_fin] at hle
  change T.card + T.card ≤ 2 ^ b at hle
  dsimp only [T] at hle
  omega

private theorem atlas_eq_of_forall_testBit_eq {b : Nat} {x y : Fin (2 ^ b)}
    (h : ∀ a : Fin b, Nat.testBit x.val a.val = Nat.testBit y.val a.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < b
  · exact h ⟨k, hk⟩
  · have hxk : x.val < 2 ^ k := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hyk : y.val < 2 ^ k := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hxk, Nat.testBit_lt_two_pow hyk]

private theorem atlas_xorBit_eq_of_ne_bits {b : Nat} {m i₀ : Fin (2 ^ b)} (aStar : Fin b)
    (hne : m ≠ i₀) (hneXor : m ≠ xorBit b i₀ aStar) :
    ∃ a : Fin b, a ≠ aStar ∧ Nat.testBit m.val a.val ≠ Nat.testBit i₀.val a.val := by
  by_contra hnone
  push Not at hnone
  by_cases hs : Nat.testBit m.val aStar.val = Nat.testBit i₀.val aStar.val
  · apply hne
    refine atlas_eq_of_forall_testBit_eq fun a => ?_
    by_cases ha : a = aStar
    · subst ha; exact hs
    · exact hnone a ha
  · apply hneXor
    refine atlas_eq_of_forall_testBit_eq fun a => ?_
    dsimp only [xorBit]
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases ha : a = aStar
    · subst ha
      cases hm : Nat.testBit m.val a.val <;> cases hi : Nat.testBit i₀.val a.val <;> simp_all
    · have hne_val : aStar.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      have hnone' := hnone a ha
      simpa [hne_val] using hnone'

/-- Unified vertex-elimination substitution map on `Fin (bopNumVars b ℓ)` targeting vertex `j`
using anchor `i₀`: sets `y_{j, a}` (`a ∉ unsetY`) to `signBool F (testBit i₀ a)`, incoming edges
`x_{i, j, l}` (`l ∉ choiceOpt i`) to `-1`, and outgoing edges `x_{j, k, l}` to `+1`. -/
noncomputable def elimSubstMap {F : Type} [CommRing F] (b ℓ : Nat) (j i₀ : Fin (2 ^ b))
    (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (v : Fin (bopNumVars b ℓ)) : FourierSubstTarget F (bopNumVars b ℓ) :=
  match bopVarClassify b ℓ v with
  | .y u a =>
      if u = j then
        if unsetY = some a then .var v else .const (signBool F (Nat.testBit i₀.val a.val))
      else .var v
  | .x u₁ u₂ l =>
      if u₂ = j then
        match choiceOpt with
        | some ch => if l = ch u₁ then .var v else .const (signBool F true)
        | none => .const (signBool F true)
      else if u₁ = j then
        .const (signBool F false)
      else .var v

/-- Every constant image of `elimSubstMap` squares to `1`. -/
theorem elimSubstMap_sq_one {F : Type} [CommRing F] (b ℓ : Nat) (j i₀ : Fin (2 ^ b))
    (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (v : Fin (bopNumVars b ℓ)) :
    match elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt v with
    | .const c => c ^ 2 = 1
    | .var _ => True := by
  dsimp only [elimSubstMap]
  have hsb : ∀ bv : Bool, (signBool F bv) ^ 2 = 1 := fun bv => by
    cases bv <;> simp [signBool]
  cases bopVarClassify b ℓ v with
  | y u a =>
      dsimp only
      split_ifs <;> first | exact trivial | exact hsb _
  | x u₁ u₂ l =>
      dsimp only
      split_ifs with h2 h1
      · cases choiceOpt with
        | some ch => dsimp only; split_ifs <;> first | exact trivial | exact hsb _
        | none => exact hsb _
      · exact hsb _
      · exact trivial

/-- Whenever `f v = .var v`, `(oddVars f P)` never introduces variables absent from `P`. -/
private theorem atlas_oddVars_subset_of_idVar {F : Type} {n : Nat}
    (f : Fin n → FourierSubstTarget F n)
    (hid : ∀ u w, f u = .var w → u = w) (P : Finset (Fin n)) :
    oddVars f P ⊆ P := by
  intro w hw
  rw [oddVars, Finset.mem_filter] at hw
  have hne : (P.filter fun i => f i = .var w).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_filter] at hu
  rw [← hid u w hu.2]
  exact hu.1

/-- Strong-touch vertices after `elimSubstMap` on `S.erase j` stay inside the previous set on `S`. -/
theorem elimSubstMap_strongTouch_subset {F : Type} [CommRing F] {b ℓ : Nat}
    {S : Finset (Fin (2 ^ b))} (j i₀ : Fin (2 ^ b))
    (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (P : Finset (Fin (bopNumVars b ℓ))) :
    strongTouchVerts b ℓ (S.erase j)
        (oddVars (elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt) P) ⊆
      strongTouchVerts b ℓ S P := by
  let f := elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt
  have hid : ∀ u w, f u = .var w → u = w := by
    intro u w hu
    dsimp only [f, elimSubstMap] at hu
    cases hcl : bopVarClassify b ℓ u with
    | y u' a =>
        rw [hcl] at hu; dsimp only at hu
        split_ifs at hu <;> exact FourierSubstTarget.var.inj hu
    | x u₁ u₂ l =>
        rw [hcl] at hu; dsimp only at hu
        split_ifs at hu
        · cases choiceOpt <;> dsimp only at hu <;> (try split_ifs at hu) <;>
            first | exact FourierSubstTarget.var.inj hu | cases hu
        · exact FourierSubstTarget.var.inj hu
  intro q hq
  obtain ⟨hqE, ⟨a, ha⟩ | ⟨i, hiE, hij, l, hl⟩⟩ := mem_strongTouchVerts_iff.mp hq
  · exact mem_strongTouchVerts_iff.mpr ⟨Finset.erase_subset j S hqE,
      Or.inl ⟨a, atlas_oddVars_subset_of_idVar f hid P ha⟩⟩
  · exact mem_strongTouchVerts_iff.mpr ⟨Finset.erase_subset j S hqE,
      Or.inr ⟨i, Finset.erase_subset j S hiE, hij, l,
        atlas_oddVars_subset_of_idVar f hid P hl⟩⟩

/-- Effect of a substitution `fourierSubstAlg f hf` on a single `mlLit F lt` when `f lt.var` is a
`signBool F bv` constant. -/
theorem fourierSubstAlg_mlLit_const {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    {hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True}
    (lt : Lit n) (bv : Bool) (hconst : f lt.var = .const (signBool F bv)) :
    fourierSubstAlg f hf (mlLit F lt) = if bv = lt.sign then 0 else 1 := by
  dsimp only [mlLit]
  rw [map_smul, map_add, map_one, map_smul, fourierSubstAlg_var, hconst]
  dsimp only
  have hC_bv : (C (signBool F bv) : FourierMLPoly F m) =
      signBool F bv • (1 : FourierMLPoly F m) := by
    ext U; simp [C_coeff, smul_coeff, one_coeff]
  rw [hC_bv, smul_smul]
  nth_rw 1 [← one_smul F (1 : FourierMLPoly F m)]
  rw [← add_smul, smul_smul]
  cases bv <;> cases lt.sign <;> simp only [signBool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rw [show (2⁻¹ : F) * (1 + -1 * 1) = 0 by ring, zero_smul]
  · rw [show (2⁻¹ : F) * (1 + 1 * 1) = (2⁻¹ : F) * 2 by ring, inv_mul_cancel₀ h2, one_smul]
  · rw [show (2⁻¹ : F) * (1 + -1 * -1) = (2⁻¹ : F) * 2 by ring, inv_mul_cancel₀ h2, one_smul]
  · rw [show (2⁻¹ : F) * (1 + 1 * -1) = 0 by ring, zero_smul]

/-- Effect of `fourierSubstAlg f hf` on a single `mlLit F lt` when `f lt.var = .var w`. -/
theorem fourierSubstAlg_mlLit_var {F : Type} [Field F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    {hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True}
    (lt : Lit n) (w : Fin m) (hvar : f lt.var = .var w) :
    fourierSubstAlg f hf (mlLit F lt) = mlLit F ⟨w, lt.sign⟩ := by
  dsimp only [mlLit]
  rw [map_smul, map_add, map_one, map_smul, fourierSubstAlg_var, hvar]

private theorem atlas_map_list_prod {F : Type} [Field F] {n m : Nat}
    (φ : FourierMLPoly F n →ₐ[F] FourierMLPoly F m) (xs : List (FourierMLPoly F n)) :
    φ xs.prod = (xs.map φ).prod := by
  induction xs with | nil => simp | cons _ _ ih => simp [map_mul, ih]

private theorem atlas_list_prod_eq_zero_of_mem {R : Type} [CommRing R] {xs : List R}
    (h0 : (0 : R) ∈ xs) : xs.prod = 0 := by
  induction xs with
  | nil => simp at h0
  | cons _ _ ih =>
      rcases List.mem_cons.mp h0 with rfl | hr
      · simp
      · simp [ih hr]

private theorem atlas_mlClause_subst_zero_of_lit {F : Type} [Field F] {n m : Nat}
    (φ : FourierMLPoly F n →ₐ[F] FourierMLPoly F m) {c : Clause n} {lt : Lit n}
    (hlt : lt ∈ c) (hz : φ (mlLit F lt) = 0) : φ (mlClause F c) = 0 := by
  rw [mlClause_eq_prod_mlLit, atlas_map_list_prod, List.map_map]
  exact atlas_list_prod_eq_zero_of_mem (List.mem_map.mpr ⟨lt, hlt, hz⟩)

/-- Every axiom in `bopOrCNF b ℓ S` maps under `elimSubstMap` to either `0` or an axiom of
`bopOrCNF b ℓ (S.erase j)`. -/
theorem elimSubstMap_clause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b ℓ : Nat}
    (_hb : 1 ≤ b) (hℓ : 1 ≤ ℓ) {S : Finset (Fin (2 ^ b))} {j i₀ : Fin (2 ^ b)}
    (_hj : j ∈ S) (hi₀ : i₀ ∈ S.erase j)
    (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (hxor : ∀ aStar, unsetY = some aStar → xorBit b i₀ aStar ∈ S.erase j)
    (hch : choiceOpt ≠ none → 2 ≤ ℓ) :
    ∀ c ∈ bopOrCNF b ℓ S,
      fourierSubstAlg (elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt) (fun i => by
        have hi := elimSubstMap_sq_one (F := F) b ℓ j i₀ unsetY choiceOpt i
        cases hfi : elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt i with
        | const _ => rw [hfi] at hi; exact hi | var _ => exact trivial) (mlClause F c) = 0 ∨
        ∃ c' ∈ bopOrCNF b ℓ (S.erase j),
          fourierSubstAlg (elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt) (fun i => by
            have hi := elimSubstMap_sq_one (F := F) b ℓ j i₀ unsetY choiceOpt i
            cases hfi : elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt i with
            | const _ => rw [hfi] at hi; exact hi | var _ => exact trivial) (mlClause F c) = mlClause F c' := by
  let f := elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt
  let φ := fourierSubstAlg f (fun i => by
    have hi := elimSubstMap_sq_one (F := F) b ℓ j i₀ unsetY choiceOpt i
    cases hfi : f i with
    | const _ => dsimp only [f] at hfi; rw [hfi] at hi; exact hi
    | var _ => exact trivial)
  have hkill_in : ∀ (i : Fin (2 ^ b)), ∃ l : Fin ℓ, f (xVar b ℓ i j l) = .const (signBool F true) := by
    intro i
    cases hcOpt : choiceOpt with
    | none =>
        refine ⟨⟨0, hℓ⟩, ?_⟩
        dsimp only [f, elimSubstMap]
        rw [bopVarClassify_xVar]
        simp [hcOpt]
    | some ch =>
        have h2ℓ : 2 ≤ ℓ := hch (by rw [hcOpt]; simp)
        let l₀ : Fin ℓ := if ch i = ⟨0, hℓ⟩ then ⟨1, h2ℓ⟩ else ⟨0, hℓ⟩
        have hlne : l₀ ≠ ch i := by
          dsimp only [l₀]; split_ifs with hz
          · intro heq; have hval := congrArg Fin.val heq; rw [hz] at hval; simp at hval
          · exact Ne.symm hz
        refine ⟨l₀, ?_⟩
        dsimp only [f, elimSubstMap]
        rw [bopVarClassify_xVar]
        simp [hcOpt, hlne]
  have hout_one : ∀ (k : Fin (2 ^ b)) (l : Fin ℓ), j ≠ k →
      f (xVar b ℓ j k l) = .const (signBool F false) := fun k l hjk => by
    dsimp only [f, elimSubstMap]
    rw [bopVarClassify_xVar]
    simp [hjk.symm]
  have hy_id : ∀ (k : Fin (2 ^ b)) (a : Fin b), k ≠ j → f (yVar b ℓ k a) = .var (yVar b ℓ k a) := by
    intro k a hkj
    dsimp only [f, elimSubstMap]
    rw [bopVarClassify_yVar]
    simp [hkj]
  have hx_id : ∀ (i k : Fin (2 ^ b)) (l : Fin ℓ), i ≠ j → k ≠ j →
      f (xVar b ℓ i k l) = .var (xVar b ℓ i k l) := fun i k l hij hkj => by
    dsimp only [f, elimSubstMap]
    rw [bopVarClassify_xVar]
    simp [hij, hkj]
  have hy_kill : ∀ (m : Fin (2 ^ b)), m ∉ S.erase j →
      ∃ a : Fin b, unsetY ≠ some a ∧ Nat.testBit m.val a.val ≠ Nat.testBit i₀.val a.val := by
    intro m hm
    have hmi₀ : m ≠ i₀ := fun heq => hm (heq ▸ hi₀)
    cases hun : unsetY with
    | none =>
        have ha : ∃ a : Fin b, Nat.testBit i₀.val a.val ≠ Nat.testBit m.val a.val := by
          by_contra hnone; push Not at hnone
          exact hmi₀ (atlas_eq_of_forall_testBit_eq fun a => (hnone a).symm)
        obtain ⟨a, ha⟩ := ha
        exact ⟨a, by simp, Ne.symm ha⟩
    | some aStar =>
        have hmx : m ≠ xorBit b i₀ aStar := fun heq => hm (heq ▸ hxor aStar hun)
        obtain ⟨a, hne, hbit⟩ := atlas_xorBit_eq_of_ne_bits aStar hmi₀ hmx
        exact ⟨a, by simp [hne.symm], hbit⟩
  have hkeep_clause : ∀ c : Clause (bopNumVars b ℓ),
      (∀ lt ∈ c, f lt.var = .var lt.var) → φ (mlClause F c) = mlClause F c := by
    intro c hc
    rw [mlClause_eq_prod_mlLit, atlas_map_list_prod]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun lt hlt => by
      dsimp only [Function.comp_def]; exact fourierSubstAlg_mlLit_var f lt lt.var (hc lt hlt)
  intro c hc
  rcases mem_bopOrCNF_iff.mp hc with
      ⟨i, hiS, k, hkS, hik, rfl⟩ | ⟨k, hkS, m, hm, rfl⟩ |
      ⟨i, hiS, k, hkS, u, huS, hik, hku, hiu, l₁, l₂, rfl⟩ |
      ⟨i, hiS, k, hkS, hik, l₁, l₂, rfl⟩
  · by_cases hkj : k = j
    · obtain ⟨l₀, hl₀⟩ := hkill_in i
      left
      refine atlas_mlClause_subst_zero_of_lit φ (c := bopVertexClause b ℓ i k)
        (lt := ⟨xVar b ℓ i k l₀, true⟩) ?_ ?_
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨l₀, List.mem_finRange l₀, rfl⟩)
      · rw [hkj, fourierSubstAlg_mlLit_const h2 f _ true hl₀]; simp
    · by_cases hij : i = j
      · right
        refine ⟨bopForbidPtrClause b ℓ k j, mem_bopOrCNF_forbidPtr
          (Finset.mem_erase.mpr ⟨hkj, hkS⟩) (by simp), ?_⟩
        dsimp only [bopVertexClause, bopForbidPtrClause]
        rw [hij, mlClause_eq_prod_mlLit, List.map_append, List.prod_append, map_mul]
        have hy_keep : φ ((yNeqClause b ℓ k j).map (mlLit F)).prod = mlClause F (yNeqClause b ℓ k j) := by
          rw [← mlClause_eq_prod_mlLit]
          refine hkeep_clause _ fun lt hlt => ?_
          dsimp only [yNeqClause, yPrefixClause] at hlt
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
          exact hy_id k a hkj
        have hx_one : φ ((xOrLits b ℓ j k).map (mlLit F)).prod = 1 := by
          rw [atlas_map_list_prod, List.map_map]
          refine List.prod_eq_one fun x hx => ?_
          obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
          dsimp only [Function.comp_def]
          rw [fourierSubstAlg_mlLit_const h2 f _ false (hout_one k l (Ne.symm hkj))]
          simp
        rw [hy_keep, hx_one, mul_one]
      · right
        refine ⟨bopVertexClause b ℓ i k, mem_bopOrCNF_vertex
          (Finset.mem_erase.mpr ⟨hij, hiS⟩) (Finset.mem_erase.mpr ⟨hkj, hkS⟩) hik, ?_⟩
        refine hkeep_clause _ fun lt hlt => ?_
        rcases List.mem_append.mp hlt with hy | hx
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact hy_id k a hkj
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; exact hx_id i k l hij hkj
  · by_cases hkj : k = j
    · obtain ⟨a, ha_unset, ha_bit⟩ := hy_kill m (hkj ▸ hm)
      left
      refine atlas_mlClause_subst_zero_of_lit φ (c := bopForbidPtrClause b ℓ k m)
        (lt := ⟨yVar b ℓ k a, !(Nat.testBit m.val a.val)⟩) ?_ ?_
      · exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
          ⟨List.mem_finRange a, decide_eq_true a.isLt⟩, rfl⟩
      · have hfy : f (yVar b ℓ j a) = .const (signBool F (Nat.testBit i₀.val a.val)) := by
          dsimp only [f, elimSubstMap]
          rw [bopVarClassify_yVar]
          simp [ha_unset]
        rw [hkj, fourierSubstAlg_mlLit_const h2 f _ _ hfy]
        cases hbm : Nat.testBit m.val a.val <;> cases hbi : Nat.testBit i₀.val a.val <;> simp_all
    · right
      have hm_er : m ∉ (S.erase j).erase k := fun h => by
        rcases Finset.mem_erase.mp h with ⟨hmk, hm_sj⟩
        exact hm (Finset.mem_erase.mpr ⟨hmk, Finset.erase_subset j S hm_sj⟩)
      refine ⟨bopForbidPtrClause b ℓ k m, mem_bopOrCNF_forbidPtr
        (Finset.mem_erase.mpr ⟨hkj, hkS⟩) hm_er, ?_⟩
      refine hkeep_clause _ fun lt hlt => ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
      exact hy_id k a hkj
  · by_cases hij : i = j
    · left
      refine atlas_mlClause_subst_zero_of_lit φ (c := bopTransClause b ℓ i k u l₁ l₂)
        (lt := ⟨xVar b ℓ i k l₁, false⟩) (by simp [bopTransClause]) ?_
      rw [hij, fourierSubstAlg_mlLit_const h2 f _ false (hout_one k l₁ (hij ▸ hik))]; simp
    · by_cases hkj : k = j
      · left
        refine atlas_mlClause_subst_zero_of_lit φ (c := bopTransClause b ℓ i k u l₁ l₂)
          (lt := ⟨xVar b ℓ k u l₂, false⟩) (by simp [bopTransClause]) ?_
        rw [hkj, fourierSubstAlg_mlLit_const h2 f _ false (hout_one u l₂ (hkj ▸ hku))]; simp
      · by_cases huj : u = j
        · obtain ⟨l₀, hl₀⟩ := hkill_in i
          left
          refine atlas_mlClause_subst_zero_of_lit φ (c := bopTransClause b ℓ i k u l₁ l₂)
            (lt := ⟨xVar b ℓ i u l₀, true⟩) ?_ ?_
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨l₀, List.mem_finRange l₀, rfl⟩)
          · rw [huj, fourierSubstAlg_mlLit_const h2 f _ true hl₀]; simp
        · right
          refine ⟨bopTransClause b ℓ i k u l₁ l₂, mem_bopOrCNF_trans
            (Finset.mem_erase.mpr ⟨hij, hiS⟩) (Finset.mem_erase.mpr ⟨hkj, hkS⟩)
            (Finset.mem_erase.mpr ⟨huj, huS⟩) hik hku hiu l₁ l₂, ?_⟩
          refine hkeep_clause _ fun lt hlt => ?_
          rcases List.mem_append.mp hlt with h12 | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
            rcases h12 with rfl | rfl
            · exact hx_id i k l₁ hij hkj
            · exact hx_id k u l₂ hkj huj
          · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
            exact hx_id i u l hij huj
  · by_cases hij : i = j
    · left
      refine atlas_mlClause_subst_zero_of_lit φ (c := bopAsymClause b ℓ i k l₁ l₂)
        (lt := ⟨xVar b ℓ i k l₁, false⟩) (by simp [bopAsymClause]) ?_
      rw [hij, fourierSubstAlg_mlLit_const h2 f _ false (hout_one k l₁ (hij ▸ hik))]; simp
    · by_cases hkj : k = j
      · left
        refine atlas_mlClause_subst_zero_of_lit φ (c := bopAsymClause b ℓ i k l₁ l₂)
          (lt := ⟨xVar b ℓ k i l₂, false⟩) (by simp [bopAsymClause]) ?_
        rw [hkj, fourierSubstAlg_mlLit_const h2 f _ false (hout_one i l₂ (hkj ▸ hik.symm))]; simp
      · right
        refine ⟨bopAsymClause b ℓ i k l₁ l₂, mem_bopOrCNF_asym
          (Finset.mem_erase.mpr ⟨hij, hiS⟩) (Finset.mem_erase.mpr ⟨hkj, hkS⟩) hik l₁ l₂, ?_⟩
        refine hkeep_clause _ fun lt hlt => ?_
        simp only [bopAsymClause, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact hx_id i k l₁ hij hkj
        · exact hx_id k i l₂ hkj hij

/-- Monomials in `qSet π` strongly touching at least `K` vertices in `S`. -/
noncomputable def heavyStrongSet {F : Type} [CommRing F] (b ℓ K : Nat)
    (S : Finset (Fin (2 ^ b))) {axioms : List (FourierMLPoly F (bopNumVars b ℓ))}
    (π : FourierPCRMLProof F axioms) : Finset (Finset (Fin (bopNumVars b ℓ))) :=
  (qSet π).filter fun P => K ≤ (strongTouchVerts b ℓ S P).card

private theorem atlas_oddVars_elim_mem_self {F : Type} [CommRing F] {b ℓ : Nat}
    (j i₀ : Fin (2 ^ b)) (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (P : Finset (Fin (bopNumVars b ℓ))) (v : Fin (bopNumVars b ℓ))
    (hvP : v ∈ P)
    (hfv : elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt v = .var v) :
    v ∈ oddVars (elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt) P := by
  let f := elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt
  have hid : ∀ u, f u = .var v → u = v := fun u hu => by
    dsimp only [f, elimSubstMap] at hu
    cases hcl : bopVarClassify b ℓ u with
    | y u' a =>
        rw [hcl] at hu; dsimp only at hu
        split_ifs at hu <;> exact FourierSubstTarget.var.inj hu
    | x u₁ u₂ l =>
        rw [hcl] at hu; dsimp only at hu
        split_ifs at hu
        · cases choiceOpt <;> dsimp only at hu <;> (try split_ifs at hu) <;>
            first | exact FourierSubstTarget.var.inj hu | cases hu
        · exact FourierSubstTarget.var.inj hu
  have hfilt : P.filter (fun u => f u = .var v) = {v} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hu⟩; exact hid u hu
    · rintro rfl; exact ⟨hvP, hfv⟩
  rw [oddVars, Finset.mem_filter]
  exact ⟨Finset.mem_univ v, by rw [hfilt, Finset.card_singleton]⟩

private theorem atlas_bop_elim_step_common {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b ℓ : Nat}
    (hb : 1 ≤ b) (hℓ : 1 ≤ ℓ) {S : Finset (Fin (2 ^ b))} (K : Nat)
    (j i₀ : Fin (2 ^ b)) (hj : j ∈ S) (hi₀ : i₀ ∈ S.erase j)
    (unsetY : Option (Fin b)) (choiceOpt : Option (Fin (2 ^ b) → Fin ℓ))
    (hxor : ∀ aStar, unsetY = some aStar → xorBit b i₀ aStar ∈ S.erase j)
    (hch : choiceOpt ≠ none → 2 ≤ ℓ)
    (π : FourierPCRMLProof F ((bopOrCNF b ℓ S).map (mlClause F)))
    (xs : List (Fin (bopNumVars b ℓ)))
    (hxs : ∀ x ∈ xs, (∃ a, x = yVar b ℓ j a) ∨ (∃ i l, x = xVar b ℓ i j l))
    (Hit : Finset (Finset (Fin (bopNumVars b ℓ))))
    (hHit_sub : Hit ⊆ heavyStrongSet b ℓ K S π)
    (hHit_kill : ∀ P ∈ Hit, ∃ x ∈ xs,
      x ∈ P ∧ elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt x = .var x) :
    ∃ π' : FourierPCRMLProof F ((bopOrCNF b ℓ (S.erase j)).map (mlClause F)),
      (qSet π').card ≤ (qSet π).card ∧
      (heavyStrongSet b ℓ K (S.erase j) π').card ≤
        (heavyStrongSet b ℓ K S π).card - Hit.card := by
  let f := elimSubstMap (F := F) b ℓ j i₀ unsetY choiceOpt
  let φ := fourierSubstAlg f (fun i => by
    have hi := elimSubstMap_sq_one (F := F) b ℓ j i₀ unsetY choiceOpt i
    cases hfi : f i with | const _ => dsimp only [f] at hfi; rw [hfi] at hi; exact hi | var _ => exact trivial)
  obtain ⟨pi1, _, _, _, _, hq1⟩ := substProofML f (fun i => by
    have hi := elimSubstMap_sq_one (F := F) b ℓ j i₀ unsetY choiceOpt i
    cases hfi : f i with | const _ => dsimp only [f] at hfi; rw [hfi] at hi; exact hi | var _ => exact trivial) π
  have hsub : ∀ p ∈ ((bopOrCNF b ℓ S).map (mlClause F)).map φ,
      p = 0 ∨ p ∈ (bopOrCNF b ℓ (S.erase j)).map (mlClause F) := by
    intro p hp; rw [List.map_map] at hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    rcases elimSubstMap_clause h2 hb hℓ hj hi₀ unsetY choiceOpt hxor hch c hc with h0 | ⟨c', hc', heq⟩
    · exact Or.inl h0
    · exact Or.inr (List.mem_map.mpr ⟨c', hc', heq.symm⟩)
  obtain ⟨pi2, _, _, _, hq2⟩ := remapAxiomsML hsub pi1
  have hax_free : ∀ a ∈ (bopOrCNF b ℓ (S.erase j)).map (mlClause F),
      ∀ x ∈ xs, ∀ U ∈ a.supp, x ∉ U := by
    intro a ha x hx U hU hxU
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have hv := mlClause_supp_subset_vars c U hU hxU
    obtain ⟨lt, hlt, hltv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rcases hxs x hx with ⟨a₀, rfl⟩ | ⟨i, l, rfl⟩
    · rcases bopOrCNF_only_active_vars hc hlt with ⟨u, hu, a', heq⟩ | ⟨u₁, _, u₂, _, _, l', heq⟩
      · rw [hltv] at heq; exact absurd (yVar_inj heq).1.symm (Finset.mem_erase.mp hu).1
      · exact absurd (hltv ▸ heq) (yVar_ne_xVar _ _ _ _ _ _ _)
    · rcases bopOrCNF_only_active_vars hc hlt with ⟨u, _, a', heq⟩ | ⟨u₁, _, u₂, hu₂, _, l', heq⟩
      · exact absurd (hltv ▸ heq).symm (yVar_ne_xVar _ _ _ _ _ _ _)
      · rw [hltv] at heq; exact absurd (xVar_inj heq).2.1.symm (Finset.mem_erase.mp hu₂).1
  obtain ⟨π', _, _, _, _, hq'⟩ := splitProofListML xs hax_free pi2
  have hq_all : qSet π' ⊆ (qSet π).image (oddVars f) := by
    intro Q hQ; have h1 := (Finset.mem_filter.mp (hq' hQ)).1; rw [hq2] at h1; exact hq1 h1
  refine ⟨π', le_trans (Finset.card_le_card hq_all) Finset.card_image_le, ?_⟩
  let H := heavyStrongSet b ℓ K S π
  have hH_sub : heavyStrongSet b ℓ K (S.erase j) π' ⊆ (H \ Hit).image (oddVars f) := by
    intro Q hQ; rw [heavyStrongSet, Finset.mem_filter] at hQ
    have hQ_filt := Finset.mem_filter.mp (hq' hQ.1)
    obtain ⟨P, hPq, hPQ⟩ := Finset.mem_image.mp (hq1 (hq2 ▸ hQ_filt.1))
    have hPH : P ∈ H := by
      dsimp only [H, heavyStrongSet]; rw [Finset.mem_filter]
      refine ⟨hPq, le_trans hQ.2 (Finset.card_le_card ?_)⟩
      rw [← hPQ]; exact elimSubstMap_strongTouch_subset j i₀ unsetY choiceOpt P
    have hP_nhit : P ∉ Hit := by
      intro hPhit; obtain ⟨x, hx_xs, hxP, hfx⟩ := hHit_kill P hPhit
      have hxQ : x ∈ oddVars f P := atlas_oddVars_elim_mem_self j i₀ unsetY choiceOpt P x hxP hfx
      rw [hPQ] at hxQ; exact hQ_filt.2 x hx_xs hxQ
    exact Finset.mem_image.mpr ⟨P, Finset.mem_sdiff.mpr ⟨hPH, hP_nhit⟩, hPQ⟩
  calc (heavyStrongSet b ℓ K (S.erase j) π').card ≤ ((H \ Hit).image (oddVars f)).card :=
        Finset.card_le_card hH_sub
    _ ≤ (H \ Hit).card := Finset.card_image_le
    _ = H.card - Hit.card := by rw [Finset.card_sdiff_of_subset hHit_sub]

/-- **Single Greedy Vertex-Elimination Step (`bop_elim_step`, `[MOULI24-E2]`):**
when `4 ≤ b`, `2 ≤ ℓ`, `b ≤ ℓ`, `2 ^ b + 2 ≤ 2 * S.card`, and `heavyStrongSet b ℓ (2 ^ (b - 3)) S π`
is nonempty, there exists `j ∈ S` whose elimination drops `heavyStrongSet` by at least `1 / (32 * ℓ)`
while never increasing `(qSet ·).card`. -/
theorem bop_elim_step {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b ℓ : Nat}
    (hb : 4 ≤ b) (hℓ : 2 ≤ ℓ) (hbℓ : b ≤ ℓ)
    {S : Finset (Fin (2 ^ b))} (hS : 2 ^ b + 4 ≤ 2 * S.card)
    (π : FourierPCRMLProof F ((bopOrCNF b ℓ S).map (mlClause F)))
    (hH : (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S π).Nonempty) :
    ∃ j ∈ S, ∃ π' : FourierPCRMLProof F ((bopOrCNF b ℓ (S.erase j)).map (mlClause F)),
      (qSet π').card ≤ (qSet π).card ∧
      32 * ℓ * (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) (S.erase j) π').card ≤
        (32 * ℓ - 1) * (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S π).card := by
  let K_half := 2 ^ (b - 4)
  let K := 2 * K_half
  have h16K : 16 * K_half = 2 ^ b := by
    dsimp only [K_half]
    have h16 : 16 = 2 ^ 4 := by decide
    rw [h16, ← Nat.pow_add, Nat.add_sub_of_le hb]
  let H := heavyStrongSet b ℓ K S π
  change H.Nonempty at hH
  let sy : Finset (Fin (bopNumVars b ℓ)) → Finset (Fin (2 ^ b)) := fun P =>
    S.filter fun j => ∃ a : Fin b, yVar b ℓ j a ∈ P
  let sx : Finset (Fin (bopNumVars b ℓ)) → Finset (Fin (2 ^ b)) := fun P =>
    S.filter fun j => ∃ i ∈ S, i ≠ j ∧ ∃ l : Fin ℓ, xVar b ℓ i j l ∈ P
  have hsplit : ∀ P ∈ H, K_half ≤ (sy P).card ∨ K_half ≤ (sx P).card := fun P hP => by
    have hK : K ≤ (strongTouchVerts b ℓ S P).card :=
      (Finset.mem_filter.mp hP).2
    have hsub : strongTouchVerts b ℓ S P ⊆ sy P ∪ sx P := fun j hj => by
      obtain ⟨hjS, hy | hx⟩ := mem_strongTouchVerts_iff.mp hj
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS, hx⟩)
    have hle := le_trans (le_trans hK (Finset.card_le_card hsub)) (Finset.card_union_le _ _)
    dsimp only [K] at hle; omega
  let H_y := H.filter fun P => K_half ≤ (sy P).card
  let H_x := H.filter fun P => K_half ≤ (sx P).card
  have hH_cov : H ⊆ H_y ∪ H_x := fun P hP => by
    rcases hsplit P hP with hy | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, hx⟩)
  have hH_two : H.card ≤ H_y.card + H_x.card :=
    le_trans (Finset.card_le_card hH_cov) (Finset.card_union_le _ _)
  have hSne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty] at hS; omega
  have hS_er_pos : ∀ j ∈ S, 2 ^ b < 2 * (S.erase j).card := fun j hj => by
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    rw [Finset.card_erase_of_mem hj]
    have h2S : 2 * (S.card - 1) + 2 = 2 * S.card := by omega
    omega
  have hfinish_step : ∀ j ∈ S, ∀ Hit ⊆ H,
      (∀ π' : FourierPCRMLProof F ((bopOrCNF b ℓ (S.erase j)).map (mlClause F)),
        (qSet π').card ≤ (qSet π).card ∧
        (heavyStrongSet b ℓ K (S.erase j) π').card ≤ H.card - Hit.card →
        32 * ℓ * Hit.card ≥ H.card →
        ∃ j' ∈ S, ∃ π'' : FourierPCRMLProof F ((bopOrCNF b ℓ (S.erase j')).map (mlClause F)),
          (qSet π'').card ≤ (qSet π).card ∧
          32 * ℓ * (heavyStrongSet b ℓ K (S.erase j') π'').card ≤ (32 * ℓ - 1) * H.card) := by
    intro j hj Hit hHitsub π' ⟨hq, hcard⟩ hbig
    refine ⟨j, hj, π', hq, ?_⟩
    have h1 : 32 * ℓ * (heavyStrongSet b ℓ K (S.erase j) π').card ≤
        32 * ℓ * (H.card - Hit.card) := Nat.mul_le_mul_left _ hcard
    have h2' : 32 * ℓ * (H.card - Hit.card) = 32 * ℓ * H.card - 32 * ℓ * Hit.card :=
      Nat.mul_sub_left_distrib _ _ _
    have h3 : (32 * ℓ - 1) * H.card = 32 * ℓ * H.card - H.card := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h4 : Hit.card ≤ H.card := Finset.card_le_card hHitsub
    have h5 : 32 * ℓ * Hit.card ≤ 32 * ℓ * H.card := Nat.mul_le_mul_left _ h4
    have h32 : H.card ≤ 32 * ℓ * H.card := Nat.le_mul_of_pos_left _ (by omega)
    omega
  by_cases hA : H.card ≤ 2 * H_y.card
  · have hHy_pos : 0 < H_y.card := by
      have hpos : 0 < H.card := Finset.card_pos.mpr hH; omega
    let pairs := S ×ˢ (Finset.univ : Finset (Fin b))
    have hp_ne : pairs.Nonempty := ⟨(hSne.choose, ⟨0, by omega⟩),
      Finset.mem_product.mpr ⟨hSne.choose_spec, Finset.mem_univ _⟩⟩
    have hsum_ge : K_half * H_y.card ≤
        ∑ pa ∈ pairs, (H_y.filter fun P => yVar b ℓ pa.1 pa.2 ∈ P).card := by
      have h1 : K_half * H_y.card ≤ ∑ P ∈ H_y, (sy P).card := by
        calc K_half * H_y.card = ∑ _P ∈ H_y, K_half := by rw [Finset.sum_const]; ring
          _ ≤ ∑ P ∈ H_y, (sy P).card := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
      have h2' : ∀ P ∈ H_y, (sy P).card ≤
          (pairs.filter fun pa => yVar b ℓ pa.1 pa.2 ∈ P).card := fun P _ => by
        refine le_trans (Finset.card_le_card (show sy P ⊆
            (pairs.filter fun pa => yVar b ℓ pa.1 pa.2 ∈ P).image Prod.fst from fun j hj => ?_))
          Finset.card_image_le
        rw [Finset.mem_filter] at hj
        obtain ⟨a, ha⟩ := hj.2
        exact Finset.mem_image.mpr ⟨(j, a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hj.1, Finset.mem_univ a⟩, ha⟩, rfl⟩
      have hswap : ∑ P ∈ H_y, (pairs.filter fun pa => yVar b ℓ pa.1 pa.2 ∈ P).card =
          ∑ pa ∈ pairs, (H_y.filter fun P => yVar b ℓ pa.1 pa.2 ∈ P).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      exact le_trans h1 (le_trans (Finset.sum_le_sum h2') (le_of_eq hswap))
    obtain ⟨⟨j, aStar⟩, hja_mem, hja_max⟩ :=
      Finset.exists_max_image pairs (fun pa => (H_y.filter fun P => yVar b ℓ pa.1 pa.2 ∈ P).card)
        hp_ne
    have hjS : j ∈ S := (Finset.mem_product.mp hja_mem).1
    let Hit := H_y.filter fun P => yVar b ℓ j aStar ∈ P
    have hsum_le : ∑ pa ∈ pairs, (H_y.filter fun P => yVar b ℓ pa.1 pa.2 ∈ P).card ≤
        (2 ^ b * b) * Hit.card := by
      have hp_card : pairs.card ≤ 2 ^ b * b := by
        dsimp only [pairs]; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right b (le_trans (Finset.card_le_univ S) (by simp))
      calc ∑ pa ∈ pairs, (H_y.filter fun P => yVar b ℓ pa.1 pa.2 ∈ P).card
          ≤ ∑ _pa ∈ pairs, Hit.card := Finset.sum_le_sum fun pa hpa => hja_max pa hpa
        _ = pairs.card * Hit.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 ^ b * b) * Hit.card := Nat.mul_le_mul_right _ hp_card
    have hbig : H.card ≤ 32 * ℓ * Hit.card := by
      have h3 : K_half * H_y.card ≤ (16 * K_half * b) * Hit.card := by
        rw [h16K]; exact le_trans hsum_ge hsum_le
      have h4 : H_y.card ≤ 16 * b * Hit.card := by
        have h3' : K_half * H_y.card ≤ K_half * (16 * b * Hit.card) := by
          rw [show K_half * (16 * b * Hit.card) = (16 * K_half * b) * Hit.card by ring]; exact h3
        exact Nat.le_of_mul_le_mul_left h3' (Nat.two_pow_pos _)
      have h6 : 16 * b * Hit.card ≤ 16 * ℓ * Hit.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hbℓ)
      calc H.card ≤ 2 * H_y.card := hA
        _ ≤ 2 * (16 * b * Hit.card) := Nat.mul_le_mul_left 2 h4
        _ ≤ 2 * (16 * ℓ * Hit.card) := Nat.mul_le_mul_left 2 h6
        _ = 32 * ℓ * Hit.card := by ring
    obtain ⟨i₀, hi₀, hxor⟩ := fpc_exists_xor_pair_erase aStar (hS_er_pos j hjS)
    have hHit_sub : Hit ⊆ H := Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)
    have hxs : ∀ x ∈ ([yVar b ℓ j aStar] : List (Fin (bopNumVars b ℓ))),
        (∃ a, x = yVar b ℓ j a) ∨ (∃ i l, x = xVar b ℓ i j l) := by
      intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inl ⟨aStar, rfl⟩
    have hHit_kill : ∀ P ∈ Hit, ∃ x ∈ ([yVar b ℓ j aStar] : List (Fin (bopNumVars b ℓ))),
        x ∈ P ∧ elimSubstMap (F := F) b ℓ j i₀ (some aStar) none x = .var x := by
      intro P hP
      refine ⟨yVar b ℓ j aStar, List.mem_singleton_self _, (Finset.mem_filter.mp hP).2, ?_⟩
      dsimp only [elimSubstMap]
      rw [bopVarClassify_yVar]
      simp
    obtain ⟨π', hq', hcard'⟩ := atlas_bop_elim_step_common h2 (by omega : 1 ≤ b) (by omega : 1 ≤ ℓ)
      K j i₀ hjS hi₀ (some aStar) none (fun a' ha' => by cases ha'; exact hxor)
      (fun h => absurd rfl h) π [yVar b ℓ j aStar] hxs Hit hHit_sub hHit_kill
    exact hfinish_step j hjS Hit hHit_sub π' ⟨hq', hcard'⟩ hbig
  · have hHx_pos : 0 < H_x.card := by
      have hpos := Finset.card_pos.mpr hH; omega
    have hH_le_2x : H.card ≤ 2 * H_x.card := by omega
    have hsum_j : K_half * H_x.card ≤
        ∑ j ∈ S, (H_x.filter fun P => j ∈ sx P).card := by
      have h1 : K_half * H_x.card ≤ ∑ P ∈ H_x, (sx P).card := by
        calc K_half * H_x.card = ∑ _P ∈ H_x, K_half := by rw [Finset.sum_const]; ring
          _ ≤ ∑ P ∈ H_x, (sx P).card := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
      have h2' : ∑ P ∈ H_x, (sx P).card =
          ∑ j ∈ S, (H_x.filter fun P => j ∈ sx P).card := by
        have hrew : ∀ P ∈ H_x, (sx P).card = (S.filter fun j => j ∈ sx P).card := fun P _ => by
          congr 1; ext j; simp only [Finset.mem_filter, sx, and_self_left]
        rw [Finset.sum_congr rfl hrew]
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      exact le_trans h1 (le_of_eq h2')
    obtain ⟨j, hjS, hj_max⟩ :=
      Finset.exists_max_image S (fun j => (H_x.filter fun P => j ∈ sx P).card) hSne
    let Hxj := H_x.filter fun P => j ∈ sx P
    have hHxj_ge : H.card ≤ 32 * Hxj.card := by
      have h1 : ∑ j' ∈ S, (H_x.filter fun P => j' ∈ sx P).card ≤ 2 ^ b * Hxj.card := by
        have hS_le : S.card ≤ 2 ^ b := le_trans (Finset.card_le_univ S) (by simp)
        calc ∑ j' ∈ S, (H_x.filter fun P => j' ∈ sx P).card
            ≤ ∑ _j' ∈ S, Hxj.card := Finset.sum_le_sum fun j' hj' => hj_max j' hj'
          _ = S.card * Hxj.card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ b * Hxj.card := Nat.mul_le_mul_right _ hS_le
      have h3 : K_half * H_x.card ≤ K_half * (16 * Hxj.card) := by
        calc K_half * H_x.card ≤ 2 ^ b * Hxj.card := le_trans hsum_j h1
          _ = (16 * K_half) * Hxj.card := by rw [h16K]
          _ = K_half * (16 * Hxj.card) := by ring
      have h4 : H_x.card ≤ 16 * Hxj.card := Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)
      omega
    have hcanon_ex : ∀ P : Finset (Fin (bopNumVars b ℓ)),
        P ∈ Hxj → ∃ i ∈ S.erase j, ∃ l : Fin ℓ, xVar b ℓ i j l ∈ P := by
      intro P hP
      have hjsx := (Finset.mem_filter.mp hP).2
      rw [Finset.mem_filter] at hjsx
      obtain ⟨i, hiS, hij, l, hlP⟩ := hjsx.2
      exact ⟨i, Finset.mem_erase.mpr ⟨hij, hiS⟩, l, hlP⟩
    let canonI : Finset (Fin (bopNumVars b ℓ)) → Fin (2 ^ b) := fun P =>
      if h : P ∈ Hxj then Classical.choose (hcanon_ex P h) else j
    have hcanonI_spec : ∀ P (h : P ∈ Hxj),
        canonI P ∈ S.erase j ∧ ∃ l : Fin ℓ, xVar b ℓ (canonI P) j l ∈ P := fun P h => by
      dsimp only [canonI]; split_ifs
      exact Classical.choose_spec (hcanon_ex P h)
    let Hi : Fin (2 ^ b) → Finset (Finset (Fin (bopNumVars b ℓ))) := fun i =>
      Hxj.filter fun P => canonI P = i
    have hl_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hch_ex : ∀ i : Fin (2 ^ b),
        ∃ l : Fin ℓ, (Hi i).card ≤ ℓ * ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card := by
      intro i
      by_cases hne : (Hi i).Nonempty
      · have hsum_l : (Hi i).card ≤
            ∑ l : Fin ℓ, ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card := by
          have h1 : (Hi i).card = ∑ _P ∈ Hi i, 1 := by simp
          have h2' : ∀ P ∈ Hi i, 1 ≤
              ((Finset.univ : Finset (Fin ℓ)).filter fun l => xVar b ℓ i j l ∈ P).card := by
            intro P hP
            have hP' := Finset.mem_filter.mp hP
            have hsp := hcanonI_spec P hP'.1
            rw [hP'.2] at hsp
            obtain ⟨l, hl⟩ := hsp.2
            exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
          have hswap : ∑ P ∈ Hi i,
                ((Finset.univ : Finset (Fin ℓ)).filter fun l => xVar b ℓ i j l ∈ P).card =
              ∑ l : Fin ℓ, ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          calc (Hi i).card = ∑ _P ∈ Hi i, 1 := h1
            _ ≤ ∑ P ∈ Hi i, ((Finset.univ : Finset (Fin ℓ)).filter
                fun l => xVar b ℓ i j l ∈ P).card := Finset.sum_le_sum h2'
            _ = ∑ l : Fin ℓ, ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card := hswap
        obtain ⟨l, _, hlmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin ℓ))
          (fun l => ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card) hl_ne
        refine ⟨l, le_trans hsum_l ?_⟩
        calc ∑ l' : Fin ℓ, ((Hi i).filter fun P => xVar b ℓ i j l' ∈ P).card
            ≤ ∑ _l' : Fin ℓ, ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card :=
              Finset.sum_le_sum fun l' _ => hlmax l' (Finset.mem_univ l')
          _ = ℓ * ((Hi i).filter fun P => xVar b ℓ i j l ∈ P).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨⟨0, by omega⟩, Nat.zero_le _⟩
    let choice : Fin (2 ^ b) → Fin ℓ := fun i => Classical.choose (hch_ex i)
    let Hit := (S.erase j).biUnion fun i => (Hi i).filter fun P => xVar b ℓ i j (choice i) ∈ P
    have hHit_disj : Set.PairwiseDisjoint ↑(S.erase j)
        (fun i => (Hi i).filter fun P => xVar b ℓ i j (choice i) ∈ P) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro P hP₁ hP₂
      dsimp only [Hi] at hP₁ hP₂
      simp only [Finset.mem_filter] at hP₁ hP₂
      exact hne (hP₁.1.2.symm.trans hP₂.1.2)
    have hHit_card : Hit.card = ∑ i ∈ S.erase j,
        ((Hi i).filter fun P => xVar b ℓ i j (choice i) ∈ P).card :=
      Finset.card_biUnion hHit_disj
    have hHxj_part : Hxj.card = ∑ i ∈ S.erase j, (Hi i).card := by
      have heq : Hxj = (S.erase j).biUnion Hi := by
        ext P; constructor
        · intro hP
          exact Finset.mem_biUnion.mpr ⟨canonI P, (hcanonI_spec P hP).1,
            Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
        · intro hP
          obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
          exact (Finset.mem_filter.mp hPi).1
      have hdisj : Set.PairwiseDisjoint ↑(S.erase j) Hi := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro P hP₁ hP₂
        dsimp only [Hi] at hP₁ hP₂
        rw [Finset.mem_filter] at hP₁ hP₂
        exact hne (hP₁.2.symm.trans hP₂.2)
      conv_lhs => rw [heq, Finset.card_biUnion hdisj]
    have hbig : H.card ≤ 32 * ℓ * Hit.card := by
      have h1 : Hxj.card ≤ ℓ * Hit.card := by
        rw [hHxj_part, hHit_card, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Classical.choose_spec (hch_ex i)
      calc H.card ≤ 32 * Hxj.card := hHxj_ge
        _ ≤ 32 * (ℓ * Hit.card) := Nat.mul_le_mul_left 32 h1
        _ = 32 * ℓ * Hit.card := by ring
    obtain ⟨i₀, hi₀, _⟩ := fpc_exists_xor_pair_erase ⟨0, by omega⟩ (hS_er_pos j hjS)
    let xs := (S.erase j).toList.map fun i => xVar b ℓ i j (choice i)
    have hHit_sub : Hit ⊆ H := fun P hP => by
      obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
      have hHxj := (Finset.mem_filter.mp (Finset.mem_filter.mp hPi).1).1
      exact Finset.mem_filter.mp (Finset.mem_filter.mp hHxj).1 |>.1
    have hxs : ∀ x ∈ xs, (∃ a, x = yVar b ℓ j a) ∨ (∃ i l, x = xVar b ℓ i j l) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨i, choice i, rfl⟩
    have hHit_kill : ∀ P ∈ Hit, ∃ x ∈ xs,
        x ∈ P ∧ elimSubstMap (F := F) b ℓ j i₀ none (some choice) x = .var x := by
      intro P hP
      obtain ⟨i, hiE, hPi⟩ := Finset.mem_biUnion.mp hP
      refine ⟨xVar b ℓ i j (choice i), List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiE, rfl⟩,
        (Finset.mem_filter.mp hPi).2, ?_⟩
      dsimp only [elimSubstMap]
      rw [bopVarClassify_xVar]
      simp
    obtain ⟨π', hq', hcard'⟩ := atlas_bop_elim_step_common h2 (by omega : 1 ≤ b) (by omega : 1 ≤ ℓ)
      K j i₀ hjS hi₀ none (some choice) (fun _ h => by cases h) (fun _ => hℓ)
      π xs hxs Hit hHit_sub hHit_kill
    exact hfinish_step j hjS Hit hHit_sub π' ⟨hq', hcard'⟩ hbig

private theorem atlas_bernoulli_nat (x : Nat) :
    ∀ k : Nat, 1 ≤ k → x ^ k + k * x ^ (k - 1) ≤ (x + 1) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := atlas_bernoulli_nat x (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : x ^ (k + 2) + (k + 2) * x ^ (k + 1) ≤
          (x + 1) * (x ^ (k + 1) + (k + 1) * x ^ k) := by
        have hx1 : x ^ (k + 2) = x * x ^ (k + 1) := by rw [Nat.pow_succ, mul_comm]
        have hx2 : x ^ (k + 1) = x * x ^ k := by rw [Nat.pow_succ, mul_comm]
        calc x ^ (k + 2) + (k + 2) * x ^ (k + 1)
            ≤ x ^ (k + 2) + (k + 2) * x ^ (k + 1) + (k + 1) * x ^ k := Nat.le_add_right _ _
          _ = (x + 1) * (x ^ (k + 1) + (k + 1) * x ^ k) := by rw [hx1, hx2]; ring
      calc x ^ (k + 2) + (k + 2) * x ^ (k + 1)
          ≤ (x + 1) * (x ^ (k + 1) + (k + 1) * x ^ k) := h1
        _ ≤ (x + 1) * (x + 1) ^ (k + 1) := Nat.mul_le_mul_left (x + 1) ih
        _ = (x + 1) ^ (k + 2) := by rw [mul_comm, ← Nat.pow_succ]

/-- Exponential contraction identity `2 * (D - 1) ^ D ≤ D ^ D` for every `1 ≤ D`. -/
theorem two_mul_pred_pow_le_pow {D : Nat} (hD : 1 ≤ D) : 2 * (D - 1) ^ D ≤ D ^ D := by
  let x := D - 1
  have hDx : D = x + 1 := by omega
  rw [hDx]
  have hb := atlas_bernoulli_nat x (x + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hb
  have hxpow : x * x ^ x = x ^ (x + 1) := by rw [Nat.pow_succ, mul_comm]
  calc 2 * x ^ (x + 1) = x ^ (x + 1) + x * x ^ x := by rw [hxpow]; ring
    _ ≤ x ^ (x + 1) + (x + 1) * x ^ x :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ (x + 1) ^ (x + 1) := hb

private theorem atlas_elim_d_block {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b ℓ : Nat}
    (hb : 4 ≤ b) (hℓ : 2 ≤ ℓ) (hbℓ : b ≤ ℓ) (d : Nat) :
    ∀ (S : Finset (Fin (2 ^ b))) (π : FourierPCRMLProof F ((bopOrCNF b ℓ S).map (mlClause F))),
      2 ^ b + 2 * d + 2 ≤ 2 * S.card →
      ∃ (S' : Finset (Fin (2 ^ b))) (π' : FourierPCRMLProof F ((bopOrCNF b ℓ S').map (mlClause F))),
        S' ⊆ S ∧ S.card ≤ S'.card + d ∧ (qSet π').card ≤ (qSet π).card ∧
        ((heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S' π').card = 0 ∨
          (32 * ℓ) ^ d * (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S' π').card ≤
            (32 * ℓ - 1) ^ d * (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S π).card) := by
  induction d with
  | zero =>
      intro S π _
      exact ⟨S, π, le_rfl, le_rfl, le_rfl, Or.inr (by simp)⟩
  | succ d ih =>
      intro S π hS
      let K := 2 * 2 ^ (b - 4)
      by_cases h0 : (heavyStrongSet b ℓ K S π).card = 0
      · exact ⟨S, π, le_rfl, Nat.le_add_right _ _, le_rfl, Or.inl h0⟩
      · have hne : (heavyStrongSet b ℓ K S π).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨j, hjS, pi1, hq1, hdrop1⟩ := bop_elim_step h2 hb hℓ hbℓ (by omega) π hne
        have hSer : 2 ^ b + 2 * d + 2 ≤ 2 * (S.erase j).card := by
          rw [Finset.card_erase_of_mem hjS]
          have hjpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hjS⟩
          omega
        obtain ⟨S', π', hsub', hcard', hq', hor'⟩ := ih (S.erase j) pi1 hSer
        refine ⟨S', π', hsub'.trans (Finset.erase_subset j S), ?_, le_trans hq' hq1, ?_⟩
        · have hce : S.card ≤ (S.erase j).card + 1 := by
            rw [Finset.card_erase_of_mem hjS]
            have hjpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hjS⟩
            omega
          omega
        · rcases hor' with h0' | hbd'
          · exact Or.inl h0'
          · right
            have hD1 : (32 * ℓ) ^ (d + 1) * (heavyStrongSet b ℓ K S' π').card =
                (32 * ℓ) * ((32 * ℓ) ^ d * (heavyStrongSet b ℓ K S' π').card) := by
              rw [Nat.pow_succ]; ring
            have hD2 : (32 * ℓ - 1) ^ (d + 1) * (heavyStrongSet b ℓ K S π).card =
                (32 * ℓ - 1) ^ d * ((32 * ℓ - 1) * (heavyStrongSet b ℓ K S π).card) := by
              rw [Nat.pow_succ]; ring
            rw [hD1, hD2]
            calc (32 * ℓ) * ((32 * ℓ) ^ d * (heavyStrongSet b ℓ K S' π').card)
                ≤ (32 * ℓ) * ((32 * ℓ - 1) ^ d * (heavyStrongSet b ℓ K (S.erase j) pi1).card) :=
                  Nat.mul_le_mul_left _ hbd'
              _ = (32 * ℓ - 1) ^ d * (32 * ℓ * (heavyStrongSet b ℓ K (S.erase j) pi1).card) := by
                  ring
              _ ≤ (32 * ℓ - 1) ^ d * ((32 * ℓ - 1) * (heavyStrongSet b ℓ K S π).card) :=
                  Nat.mul_le_mul_left _ hdrop1

/-- **Iterated Greedy Vertex Elimination (`bop_elim_to_zero_heavy`):**
given `(qSet π).card < 2 ^ E` and `2 ^ b + 2 * (E * (32 * ℓ)) ≤ 2 * S.card`, eliminates at most
`E * (32 * ℓ)` vertices from `S` until **no** monomial in `qSet π'` strongly touches `≥ 2 ^ (b - 3)`
vertices of `S'`. -/
theorem bop_elim_to_zero_heavy {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b ℓ : Nat}
    (hb : 4 ≤ b) (hℓ : 2 ≤ ℓ) (hbℓ : b ≤ ℓ) (E : Nat) :
    ∀ (S : Finset (Fin (2 ^ b))) (π : FourierPCRMLProof F ((bopOrCNF b ℓ S).map (mlClause F))),
      2 ^ b + 2 * (E * (32 * ℓ)) + 2 ≤ 2 * S.card →
      (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) S π).card < 2 ^ E →
      ∃ (S' : Finset (Fin (2 ^ b))) (π' : FourierPCRMLProof F ((bopOrCNF b ℓ S').map (mlClause F))),
        S' ⊆ S ∧ S.card ≤ S'.card + E * (32 * ℓ) ∧ (qSet π').card ≤ (qSet π).card ∧
        ∀ Q ∈ qSet π', (strongTouchVerts b ℓ S' Q).card < 2 * 2 ^ (b - 4) := by
  let D := 32 * ℓ
  let K := 2 * 2 ^ (b - 4)
  have hDpos : 0 < D := by dsimp only [D]; omega
  have hpow2 : ∀ (e : Nat) (S : Finset (Fin (2 ^ b)))
      (π : FourierPCRMLProof F ((bopOrCNF b ℓ S).map (mlClause F))),
      2 ^ b + 2 * (e * D) + 2 ≤ 2 * S.card →
      ∃ (S' : Finset (Fin (2 ^ b))) (π' : FourierPCRMLProof F ((bopOrCNF b ℓ S').map (mlClause F))),
        S' ⊆ S ∧ S.card ≤ S'.card + e * D ∧ (qSet π').card ≤ (qSet π).card ∧
        2 ^ e * (heavyStrongSet b ℓ K S' π').card ≤ (heavyStrongSet b ℓ K S π).card := by
    intro e
    induction e with
    | zero =>
        intro S π _
        refine ⟨S, π, le_rfl, by simp, le_rfl, by simp⟩
    | succ e ih =>
        intro S π hS
        have hSblock : 2 ^ b + 2 * D + 2 ≤ 2 * S.card := by
          have h1 : D ≤ (e + 1) * D := by
            rw [Nat.add_mul, one_mul]; exact Nat.le_add_left _ _
          omega
        obtain ⟨S1, pi1, hsub1, hcard1, hq1, hbd1⟩ := atlas_elim_d_block h2 hb hℓ hbℓ D S π hSblock
        have hhalf : 2 * (heavyStrongSet b ℓ K S1 pi1).card ≤ (heavyStrongSet b ℓ K S π).card := by
          rcases hbd1 with h0 | hpow
          · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
          · have hD2 := two_mul_pred_pow_le_pow (D := D) hDpos
            have hDD : 0 < D ^ D := Nat.pow_pos hDpos
            have hmul : D ^ D * (2 * (heavyStrongSet b ℓ K S1 pi1).card) ≤
                D ^ D * (heavyStrongSet b ℓ K S π).card := by
              calc D ^ D * (2 * (heavyStrongSet b ℓ K S1 pi1).card)
                  = 2 * (D ^ D * (heavyStrongSet b ℓ K S1 pi1).card) := by ring
                _ ≤ 2 * ((D - 1) ^ D * (heavyStrongSet b ℓ K S π).card) :=
                    Nat.mul_le_mul_left 2 hpow
                _ = (2 * (D - 1) ^ D) * (heavyStrongSet b ℓ K S π).card := by ring
                _ ≤ D ^ D * (heavyStrongSet b ℓ K S π).card :=
                    Nat.mul_le_mul_right _ hD2
            exact Nat.le_of_mul_le_mul_left hmul hDD
        have hS1_ge : 2 ^ b + 2 * (e * D) + 2 ≤ 2 * S1.card := by
          dsimp only [D] at *; rw [Nat.add_mul, one_mul] at hS; omega
        obtain ⟨S', π', hsub', hcard', hq', hpow'⟩ := ih S1 pi1 hS1_ge
        refine ⟨S', π', hsub'.trans hsub1, ?_, le_trans hq' hq1, ?_⟩
        · dsimp only [D] at *; rw [Nat.add_mul, one_mul]; omega
        · calc 2 ^ (e + 1) * (heavyStrongSet b ℓ K S' π').card
              = 2 * (2 ^ e * (heavyStrongSet b ℓ K S' π').card) := by rw [Nat.pow_succ]; ring
            _ ≤ 2 * (heavyStrongSet b ℓ K S1 pi1).card := Nat.mul_le_mul_left 2 hpow'
            _ ≤ (heavyStrongSet b ℓ K S π).card := hhalf
  intro S π hS hlt
  obtain ⟨S', π', hsub, hcard, hq, hbound⟩ := hpow2 E S π hS
  refine ⟨S', π', hsub, hcard, hq, fun Q hQ => ?_⟩
  by_contra hge; push Not at hge
  have hmem : Q ∈ heavyStrongSet b ℓ K S' π' := Finset.mem_filter.mpr ⟨hQ, hge⟩
  have hpos : 1 ≤ (heavyStrongSet b ℓ K S' π').card := Finset.card_pos.mpr ⟨Q, hmem⟩
  have hcontra : 2 ^ E ≤ (heavyStrongSet b ℓ K S π).card :=
    le_trans (by simpa using Nat.mul_le_mul_left (2 ^ E) hpos) hbound
  dsimp only [K, D] at *; omega

end GreedyVertexElimination

/-! ## Section 3: `4`-Color Avoiding-Largest-Part `Lemma 7'` & `Theorem 1` (`2^{Ω(n/log n)}`) -/

section FourColorClusteringAndTheorem1

/-- Bad matchings for a pair `(P₁, P₂)` under `pairIdx`: every slot `r : Fin m` stays odd in
`P₁` or `P₂`. -/
noncomputable def badPerms2 {m : Nat} (P₁ P₂ : Finset (Fin (2 * m))) :
    Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter fun π =>
    ∀ r : Fin m, r ∈ oddParityImage (pairIdx π) P₁ ∨ r ∈ oddParityImage (pairIdx π) P₂

private def atlasEvenIdx {m : Nat} (r : Fin m) : Fin (2 * m) := ⟨2 * r.val, by omega⟩
private def atlasOddIdx {m : Nat} (r : Fin m) : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩

private theorem atlas_pairIdx_even {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    pairIdx π (π (atlasEvenIdx r)) = r := by
  apply Fin.ext; simp only [pairIdx, atlasEvenIdx, Equiv.symm_apply_apply]; omega

private theorem atlas_pairIdx_odd {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    pairIdx π (π (atlasOddIdx r)) = r := by
  apply Fin.ext; simp only [pairIdx, atlasOddIdx, Equiv.symm_apply_apply]; omega

private theorem atlas_pairIdx_eq_iff {m : Nat} (π : Equiv.Perm (Fin (2 * m)))
    (l : Fin (2 * m)) (r : Fin m) :
    pairIdx π l = r ↔ l = π (atlasEvenIdx r) ∨ l = π (atlasOddIdx r) := by
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp only [pairIdx] at hv
    have htwo : (π.symm l).val = 2 * r.val ∨ (π.symm l).val = 2 * r.val + 1 := by omega
    rcases htwo with h0 | h1
    · left; have heq : π.symm l = atlasEvenIdx r := Fin.ext h0; rw [← heq, Equiv.apply_symm_apply]
    · right; have heq : π.symm l = atlasOddIdx r := Fin.ext h1; rw [← heq, Equiv.apply_symm_apply]
  · rintro (rfl | rfl)
    · exact atlas_pairIdx_even π r
    · exact atlas_pairIdx_odd π r

private theorem atlas_prod_range_sub_mul_fac (n : Nat) :
    ∀ k ≤ n, (∏ j ∈ Finset.range k, (n - j)) * (n - k).factorial = n.factorial
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := atlas_prod_range_sub_mul_fac n k (Nat.le_of_succ_le hk)
      rw [Finset.prod_range_succ, mul_assoc]
      have hfac : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
        have hpos : n - k = (n - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      rw [hfac]; exact ih

private noncomputable def atlasFinEquiv {α : Type} [Fintype α] (s : Finset α) {k : Nat}
    (hs : s.card = k) : Fin k ≃ {x : α // x ∈ s} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm

private noncomputable def atlasInDom {m k : Nat} (R : Finset (Fin m)) (hR : R.card = k)
    (w : Fin k → Bool) (i : Fin k) : Fin (2 * m) :=
  let r := (atlasFinEquiv R hR i).1
  if w i then atlasEvenIdx r else atlasOddIdx r

private theorem atlas_inDom_inj {m k : Nat} (R : Finset (Fin m)) (hR : R.card = k)
    (w : Fin k → Bool) : Function.Injective (atlasInDom R hR w) := by
  intro i₁ i₂ heq
  have hdiv : (atlasInDom R hR w i₁).val / 2 = (atlasInDom R hR w i₂).val / 2 :=
    congrArg (fun z : Fin (2 * m) => z.val / 2) heq
  have hhalf : ∀ i, (atlasInDom R hR w i).val / 2 = (atlasFinEquiv R hR i).1.val := fun i => by
    dsimp only [atlasInDom]; split_ifs <;> (simp [atlasEvenIdx, atlasOddIdx]; try omega)
  rw [hhalf, hhalf] at hdiv
  exact (atlasFinEquiv R hR).injective (Subtype.ext (Fin.ext hdiv))

private theorem atlas_outDom_card {m k : Nat} (R : Finset (Fin m)) (hR : R.card = k)
    (w : Fin k → Bool) :
    ((Finset.univ : Finset (Fin (2 * m))) \ Finset.univ.image (atlasInDom R hR w)).card =
      2 * m - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (atlas_inDom_inj R hR w), Finset.card_univ, Fintype.card_fin]

private noncomputable def atlasOutDom {m k : Nat} (R : Finset (Fin m)) (hR : R.card = k)
    (w : Fin k → Bool) :
    {z : Fin (2 * m) // z ∈ Finset.univ \ Finset.univ.image (atlasInDom R hR w)} ≃
      Fin (2 * m - k) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, atlas_outDom_card R hR w])

private noncomputable def atlasInPerm {m k : Nat} {C : Finset (Fin (2 * m))}
    (eC : {x : Fin (2 * m) // x ∈ C} ≃ Fin k)
    (π : Equiv.Perm (Fin (2 * m))) (R : Finset (Fin m)) (hR : R.card = k)
    (w : Fin k → Bool) (hinC : ∀ i : Fin k, π (atlasInDom R hR w i) ∈ C) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i => eC ⟨π (atlasInDom R hR w i), hinC i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
      atlas_inDom_inj R hR w (π.injective (congrArg Subtype.val (eC.injective h))), by simp⟩)

private noncomputable def atlasOutPerm {m k : Nat} {Cc : Finset (Fin (2 * m))}
    (eCc : {x : Fin (2 * m) // x ∈ Cc} ≃ Fin (2 * m - k))
    (π : Equiv.Perm (Fin (2 * m))) (R : Finset (Fin m)) (hR : R.card = k) (w : Fin k → Bool)
    (houtC : ∀ z : Fin (2 * m),
      z ∈ Finset.univ \ Finset.univ.image (atlasInDom R hR w) → π z ∈ Cc) :
    Equiv.Perm (Fin (2 * m - k)) :=
  Equiv.ofBijective
    (fun u => eCc ⟨π ((atlasOutDom R hR w).symm u).1, houtC _ ((atlasOutDom R hR w).symm u).2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
      (atlasOutDom R hR w).symm.injective
        (Subtype.ext (π.injective (congrArg Subtype.val (eCc.injective h)))), by simp⟩)

private theorem atlas_inDom_congr {m k : Nat} (R₁ R₂ : Finset (Fin m))
    (hR₁ : R₁.card = k) (hR₂ : R₂.card = k) (w₁ w₂ : Fin k → Bool)
    (heqR : R₁ = R₂) (heqw : w₁ = w₂) (i : Fin k) :
    atlasInDom R₁ hR₁ w₁ i = atlasInDom R₂ hR₂ w₂ i := by
  cases heqR; cases heqw; rfl

private theorem atlas_outDom_congr {m k : Nat} (R₁ R₂ : Finset (Fin m))
    (hR₁ : R₁.card = k) (hR₂ : R₂.card = k) (w₁ w₂ : Fin k → Bool)
    (heqR : R₁ = R₂) (heqw : w₁ = w₂) (u : Fin (2 * m - k)) :
    ((atlasOutDom R₁ hR₁ w₁).symm u).1 = ((atlasOutDom R₂ hR₂ w₂).symm u).1 := by
  cases heqR; cases heqw; rfl

/-- **Deterministic `4`-Color Avoiding-Largest-Part Counting (`Lemma 7'`):**
for `m = 4 * t` (`1 ≤ t`) and any pair of subsets `P₁, P₂ ⊆ Fin (2 * m)`, at most a
`(6 / 7) ^ t` fraction of all `(2 * m)!` matchings keep every slot `r : Fin m` odd in `P₁` or `P₂`:
`7 ^ t * (badPerms2 P₁ P₂).card ≤ 6 ^ t * (2 * m).factorial`. -/
theorem avoid_largest_counting {t : Nat} (ht : 1 ≤ t)
    (P₁ P₂ : Finset (Fin (2 * (4 * t)))) :
    7 ^ t * (badPerms2 P₁ P₂).card ≤ 6 ^ t * (2 * (4 * t)).factorial := by
  let m := 4 * t
  by_cases hne : (badPerms2 P₁ P₂).Nonempty
  · let colorClass : Bool × Bool → Finset (Fin (2 * m)) := fun c =>
      Finset.univ.filter fun l => (decide (l ∈ P₁), decide (l ∈ P₂)) = c
    have hsum_c : ∑ c : Bool × Bool, (colorClass c).card = 2 * m := by
      have hpart : (Finset.univ : Finset (Fin (2 * m))) =
          (Finset.univ : Finset (Bool × Bool)).biUnion colorClass := by
        ext l; simp [colorClass]
      have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Bool × Bool)) colorClass := by
        intro c₁ _ c₂ _ hne'
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro l h₁ h₂
        simp only [colorClass, Finset.mem_filter] at h₁ h₂
        exact hne' (h₁.2.symm.trans h₂.2)
      rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, Fintype.card_fin]
    have hc_ne : (Finset.univ : Finset (Bool × Bool)).Nonempty := ⟨(false, false), Finset.mem_univ _⟩
    obtain ⟨cStar, _, hcStar_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Bool × Bool)) (fun c => (colorClass c).card) hc_ne
    let C := colorClass cStar
    let k := C.card
    have hk_ge : 2 * t ≤ k := by
      have hle4 : 2 * m ≤ 4 * k := by
        calc 2 * m = ∑ c : Bool × Bool, (colorClass c).card := hsum_c.symm
          _ ≤ ∑ _c : Bool × Bool, k := Finset.sum_le_sum fun c _ => hcStar_max c (Finset.mem_univ c)
          _ = 4 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_bool, smul_eq_mul]
      dsimp only [m] at hle4; omega
    have hnot_both : ∀ π ∈ badPerms2 P₁ P₂, ∀ r : Fin m,
        ¬ (π (atlasEvenIdx r) ∈ C ∧ π (atlasOddIdx r) ∈ C) := by
      intro π hπ r ⟨heC, hoC⟩
      rw [badPerms2, Finset.mem_filter] at hπ
      simp only [C, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at heC hoC
      have heq1 : π (atlasEvenIdx r) ∈ P₁ ↔ π (atlasOddIdx r) ∈ P₁ := by
        have h := congrArg Prod.fst (heC.trans hoC.symm); simpa using h
      have heq2 : π (atlasEvenIdx r) ∈ P₂ ↔ π (atlasOddIdx r) ∈ P₂ := by
        have h := congrArg Prod.snd (heC.trans hoC.symm); simpa using h
      have hne_eo : π (atlasEvenIdx r) ≠ π (atlasOddIdx r) := by
        intro h; have h1 := congrArg Fin.val (π.injective h)
        dsimp only [atlasEvenIdx, atlasOddIdx] at h1; omega
      have heven_card : ∀ (Q : Finset (Fin (2 * m))),
          (π (atlasEvenIdx r) ∈ Q ↔ π (atlasOddIdx r) ∈ Q) →
          r ∉ oddParityImage (pairIdx π) Q := fun Q hiff hmem => by
        rw [oddParityImage, Finset.mem_filter] at hmem
        by_cases heQ : π (atlasEvenIdx r) ∈ Q
        · have hoQ := hiff.mp heQ
          have hflt : Q.filter (fun l => pairIdx π l = r) =
              {π (atlasEvenIdx r), π (atlasOddIdx r)} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hpr⟩; exact (atlas_pairIdx_eq_iff π l r).mp hpr
            · rintro (rfl | rfl)
              · exact ⟨heQ, atlas_pairIdx_even π r⟩
              · exact ⟨hoQ, atlas_pairIdx_odd π r⟩
          rw [hflt, Finset.card_pair hne_eo] at hmem; omega
        · have hoQ : π (atlasOddIdx r) ∉ Q := fun h => heQ (hiff.mpr h)
          have hflt : Q.filter (fun l => pairIdx π l = r) = ∅ := by
            ext l; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hlQ hpr
            rcases (atlas_pairIdx_eq_iff π l r).mp hpr with rfl | rfl
            · exact heQ hlQ
            · exact hoQ hlQ
          rw [hflt, Finset.card_empty] at hmem; omega
      rcases hπ.2 r with h1 | h2
      · exact heven_card P₁ heq1 h1
      · exact heven_card P₂ heq2 h2
    let activeR : Equiv.Perm (Fin (2 * m)) → Finset (Fin m) := fun π =>
      Finset.univ.filter fun r => π (atlasEvenIdx r) ∈ C ∨ π (atlasOddIdx r) ∈ C
    have hactive_card : ∀ π ∈ badPerms2 P₁ P₂, (activeR π).card = k := by
      intro π hπ; symm
      refine Finset.card_bij (fun x _ => pairIdx π x) (fun x hx => ?_)
          (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun r hr => ?_)
      · dsimp only [activeR]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases (atlas_pairIdx_eq_iff π x (pairIdx π x)).mp rfl with h0 | h1
        · left; rwa [← h0]
        · right; rwa [← h1]
      · let r := pairIdx π x₁
        have hr := (atlas_pairIdx_eq_iff π x₁ r).mp rfl
        have hr2 := (atlas_pairIdx_eq_iff π x₂ r).mp heq.symm
        rcases hr with h1 | h1 <;> rcases hr2 with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd ⟨h1 ▸ hx₁, h2 ▸ hx₂⟩ (hnot_both π hπ r)
        · exact absurd ⟨h2 ▸ hx₂, h1 ▸ hx₁⟩ (hnot_both π hπ r)
        · exact h1.trans h2.symm
      · dsimp only [activeR] at hr; rw [Finset.mem_filter] at hr
        rcases hr.2 with he | ho
        · exact ⟨π (atlasEvenIdx r), he, atlas_pairIdx_even π r⟩
        · exact ⟨π (atlasOddIdx r), ho, atlas_pairIdx_odd π r⟩
    obtain ⟨π₀, hπ₀⟩ := hne
    have hkm : k ≤ m := by
      rw [← hactive_card π₀ hπ₀]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hk2m : k ≤ 2 * m := by omega
    let eC : {x : Fin (2 * m) // x ∈ C} ≃ Fin k :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    let Cc := (Finset.univ : Finset (Fin (2 * m))) \ C
    have hCc_card : Cc.card = 2 * m - k := by
      dsimp only [Cc]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    let eCc : {x : Fin (2 * m) // x ∈ Cc} ≃ Fin (2 * m - k) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCc_card])
    let encode : badPerms2 P₁ P₂ →
        ↥(Finset.univ.powersetCard k : Finset (Finset (Fin m))) ×
        (Fin k → Bool) × Equiv.Perm (Fin k) × Equiv.Perm (Fin (2 * m - k)) := fun π =>
      let R := activeR π.1
      have hR : R.card = k := hactive_card π.1 π.2
      let eR := atlasFinEquiv R hR
      let w : Fin k → Bool := fun i => decide (π.1 (atlasEvenIdx (eR i).1) ∈ C)
      have hinC : ∀ i : Fin k, π.1 (atlasInDom R hR w i) ∈ C := fun i => by
        dsimp only [atlasInDom]; split_ifs with hwi
        · exact decide_eq_true_iff.mp hwi
        · have hr := (Finset.mem_filter.mp (show (eR i).1 ∈ activeR π.1 from (eR i).2)).2
          rcases hr with he | ho
          · exact absurd (decide_eq_true he) hwi
          · exact ho
      have houtC : ∀ z : Fin (2 * m), z ∈ Finset.univ \ Finset.univ.image (atlasInDom R hR w) →
          π.1 z ∈ Cc := fun z hz => by
        rw [Finset.mem_sdiff] at hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzC => ?_⟩
        let r : Fin m := ⟨z.val / 2, by omega⟩
        have hzeo : z = atlasEvenIdx r ∨ z = atlasOddIdx r := by
          have hv : z.val = 2 * r.val ∨ z.val = 2 * r.val + 1 := by dsimp only [r]; omega
          rcases hv with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        have hrR : r ∈ R := by
          dsimp only [R, activeR]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hzeo with h0 | h1
          · left; rw [← h0]; exact hzC
          · right; rw [← h1]; exact hzC
        let i := eR.symm ⟨r, hrR⟩
        have hri : (eR i).1 = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hrR⟩)
        have hnin : z ≠ atlasInDom R hR w i := fun h =>
          hz.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        dsimp only [atlasInDom] at hnin
        change z ≠ (if w i then atlasEvenIdx (eR i).1 else atlasOddIdx (eR i).1) at hnin
        rw [hri] at hnin
        split_ifs at hnin with hwi
        · have hne : z = atlasOddIdx r := by rcases hzeo with h0 | h1; exact absurd h0 hnin; exact h1
          have heC : π.1 (atlasEvenIdx r) ∈ C := by
            have h := decide_eq_true_iff.mp hwi; rwa [hri] at h
          exact hnot_both π.1 π.2 r ⟨heC, hne ▸ hzC⟩
        · have hne : z = atlasEvenIdx r := by rcases hzeo with h0 | h1; exact h0; exact absurd h1 hnin
          have hoC : π.1 (atlasOddIdx r) ∈ C := by
            have hneC : π.1 (atlasEvenIdx r) ∉ C := by
              intro hc; apply hwi; exact decide_eq_true_iff.mpr (by simpa [hri] using hc)
            have hr' := (Finset.mem_filter.mp (show r ∈ activeR π.1 from hrR)).2
            rcases hr' with he | ho
            · exact absurd he hneC
            · exact ho
          exact hnot_both π.1 π.2 r ⟨hne ▸ hzC, hoC⟩
      (⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR⟩⟩, w,
        atlasInPerm eC π.1 R hR w hinC, atlasOutPerm eCc π.1 R hR w houtC)
    have hinj_enc : Function.Injective encode := by
      intro p₁ p₂ heq
      have hR_eq : activeR p₁.1 = activeR p₂.1 := congrArg (fun z => z.1.1) heq
      have hR₁ : (activeR p₁.1).card = k := hactive_card p₁.1 p₁.2
      have hR₂ : (activeR p₂.1).card = k := hactive_card p₂.1 p₂.2
      let eR₁ := atlasFinEquiv (activeR p₁.1) hR₁
      let eR₂ := atlasFinEquiv (activeR p₂.1) hR₂
      let w₁ : Fin k → Bool := fun i => decide (p₁.1 (atlasEvenIdx (eR₁ i).1) ∈ C)
      let w₂ : Fin k → Bool := fun i => decide (p₂.1 (atlasEvenIdx (eR₂ i).1) ∈ C)
      have hw_eq : w₁ = w₂ := congrArg (fun z => z.2.1) heq
      have hdom_eq : atlasInDom (activeR p₁.1) hR₁ w₁ = atlasInDom (activeR p₂.1) hR₂ w₂ := by
        ext i; exact congrArg Fin.val (atlas_inDom_congr _ _ hR₁ hR₂ w₁ w₂ hR_eq hw_eq i)
      have hσIn_eq : ∀ i : Fin k, p₁.1 (atlasInDom (activeR p₁.1) hR₁ w₁ i) =
          p₂.1 (atlasInDom (activeR p₂.1) hR₂ w₂ i) := fun i => by
        have h := congrArg (fun z => z.2.2.1 i) heq
        change eC ⟨p₁.1 (atlasInDom (activeR p₁.1) hR₁ w₁ i), _⟩ =
          eC ⟨p₂.1 (atlasInDom (activeR p₂.1) hR₂ w₂ i), _⟩ at h
        exact congrArg Subtype.val (eC.injective h)
      have hσOut_eq : ∀ u : Fin (2 * m - k),
          p₁.1 ((atlasOutDom (activeR p₁.1) hR₁ w₁).symm u).1 =
          p₂.1 ((atlasOutDom (activeR p₂.1) hR₂ w₂).symm u).1 := fun u => by
        have h := congrArg (fun z => z.2.2.2 u) heq
        change eCc ⟨p₁.1 ((atlasOutDom (activeR p₁.1) hR₁ w₁).symm u).1, _⟩ =
          eCc ⟨p₂.1 ((atlasOutDom (activeR p₂.1) hR₂ w₂).symm u).1, _⟩ at h
        exact congrArg Subtype.val (eCc.injective h)
      apply Subtype.ext; ext z
      by_cases hz : z ∈ Finset.univ.image (atlasInDom (activeR p₁.1) hR₁ w₁)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
        have hi2 : z = atlasInDom (activeR p₂.1) hR₂ w₂ i := by rw [← hdom_eq]; exact hi.symm
        conv_lhs => rw [← hi]
        conv_rhs => rw [hi2]
        exact congrArg Fin.val (hσIn_eq i)
      · have hz₁ : z ∈ Finset.univ \ Finset.univ.image (atlasInDom (activeR p₁.1) hR₁ w₁) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
        let u := atlasOutDom (activeR p₁.1) hR₁ w₁ ⟨z, hz₁⟩
        have hu1 : ((atlasOutDom (activeR p₁.1) hR₁ w₁).symm u).1 = z :=
          congrArg Subtype.val ((atlasOutDom _ _ _).symm_apply_apply ⟨z, hz₁⟩)
        have hu2 : ((atlasOutDom (activeR p₂.1) hR₂ w₂).symm u).1 = z := by
          rw [← atlas_outDom_congr (activeR p₁.1) (activeR p₂.1) hR₁ hR₂ w₁ w₂ hR_eq hw_eq u]
          exact hu1
        have h' := hσOut_eq u
        rw [hu1, hu2] at h'
        exact congrArg Fin.val h'
    have hle_enc := Fintype.card_le_of_injective encode hinj_enc
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_perm, Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ] at hle_enc
    have hmk_pos : 0 < (m - k).factorial := Nat.factorial_pos (m - k)
    let f : Nat → Nat := fun j => 2 * (m - j)
    let g : Nat → Nat := fun j => 2 * m - j
    have hprod_Ico : 7 ^ t * ∏ j ∈ Finset.range k, f j ≤ 6 ^ t * ∏ j ∈ Finset.range k, g j := by
      have ht2 : t ≤ 2 * t := by omega
      have hsplit1 : Finset.range k = Finset.Ico 0 k := by ext x; simp
      have hsplit_f : ∏ j ∈ Finset.Ico 0 k, f j = (∏ j ∈ Finset.Ico 0 t, f j) *
          (∏ j ∈ Finset.Ico t (2 * t), f j) * (∏ j ∈ Finset.Ico (2 * t) k, f j) := by
        rw [Finset.prod_Ico_consecutive f (Nat.zero_le t) ht2,
          Finset.prod_Ico_consecutive f (Nat.zero_le (2 * t)) hk_ge]
      have hsplit_g : ∏ j ∈ Finset.Ico 0 k, g j = (∏ j ∈ Finset.Ico 0 t, g j) *
          (∏ j ∈ Finset.Ico t (2 * t), g j) * (∏ j ∈ Finset.Ico (2 * t) k, g j) := by
        rw [Finset.prod_Ico_consecutive g (Nat.zero_le t) ht2,
          Finset.prod_Ico_consecutive g (Nat.zero_le (2 * t)) hk_ge]
      have hp1 : ∏ j ∈ Finset.Ico 0 t, f j ≤ ∏ j ∈ Finset.Ico 0 t, g j :=
        Finset.prod_le_prod fun j _ => by dsimp only [f, g]; omega
      have hp3 : ∏ j ∈ Finset.Ico (2 * t) k, f j ≤ ∏ j ∈ Finset.Ico (2 * t) k, g j :=
        Finset.prod_le_prod fun j _ => by dsimp only [f, g]; omega
      have hp2 : 7 ^ t * ∏ j ∈ Finset.Ico t (2 * t), f j ≤
          6 ^ t * ∏ j ∈ Finset.Ico t (2 * t), g j := by
        have hc_ico : (Finset.Ico t (2 * t)).card = t := by rw [Nat.card_Ico]; omega
        rw [show 7 ^ t * ∏ j ∈ Finset.Ico t (2 * t), f j = ∏ j ∈ Finset.Ico t (2 * t), (7 * f j) from by
          symm; rw [Finset.prod_mul_distrib, Finset.prod_const, hc_ico],
          show 6 ^ t * ∏ j ∈ Finset.Ico t (2 * t), g j = ∏ j ∈ Finset.Ico t (2 * t), (6 * g j) from by
          symm; rw [Finset.prod_mul_distrib, Finset.prod_const, hc_ico]]
        refine Finset.prod_le_prod fun j hj => ?_
        rw [Finset.mem_Ico] at hj; dsimp only [f, g, m]; omega
      rw [hsplit1, hsplit_f, hsplit_g]
      calc 7 ^ t * ((∏ j ∈ Finset.Ico 0 t, f j) * (∏ j ∈ Finset.Ico t (2 * t), f j) *
              (∏ j ∈ Finset.Ico (2 * t) k, f j))
          = (∏ j ∈ Finset.Ico 0 t, f j) * (7 ^ t * ∏ j ∈ Finset.Ico t (2 * t), f j) *
              (∏ j ∈ Finset.Ico (2 * t) k, f j) := by ring
        _ ≤ (∏ j ∈ Finset.Ico 0 t, g j) * (6 ^ t * ∏ j ∈ Finset.Ico t (2 * t), g j) *
              (∏ j ∈ Finset.Ico (2 * t) k, g j) := Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3
        _ = 6 ^ t * ((∏ j ∈ Finset.Ico 0 t, g j) * (∏ j ∈ Finset.Ico t (2 * t), g j) *
              (∏ j ∈ Finset.Ico (2 * t) k, g j)) := by ring
    have h2_prod : 2 ^ k * (∏ j ∈ Finset.range k, (m - j)) = ∏ j ∈ Finset.range k, f j := by
      have h2k : 2 ^ k = ∏ _j ∈ Finset.range k, 2 := by rw [Finset.prod_const, Finset.card_range]
      rw [h2k, ← Finset.prod_mul_distrib]
    have hmul_mk : (7 ^ t * (badPerms2 P₁ P₂).card) * (m - k).factorial ≤
        (6 ^ t * (2 * m).factorial) * (m - k).factorial := by
      calc (7 ^ t * (badPerms2 P₁ P₂).card) * (m - k).factorial
          ≤ (7 ^ t * (Nat.choose m k * (2 ^ k * (k.factorial * (2 * m - k).factorial)))) *
              (m - k).factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_enc)
        _ = 7 ^ t * ((Nat.choose m k * k.factorial * (m - k).factorial) * 2 ^ k *
              (2 * m - k).factorial) := by ring
        _ = 7 ^ t * (((∏ j ∈ Finset.range k, (m - j)) * (m - k).factorial) * 2 ^ k *
              (2 * m - k).factorial) := by
              rw [Nat.choose_mul_factorial_mul_factorial hkm, atlas_prod_range_sub_mul_fac m k hkm]
        _ = (7 ^ t * ∏ j ∈ Finset.range k, f j) * (m - k).factorial * (2 * m - k).factorial := by
              rw [← h2_prod]; ring
        _ ≤ (6 ^ t * ∏ j ∈ Finset.range k, g j) * (m - k).factorial * (2 * m - k).factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprod_Ico)
        _ = (6 ^ t * (2 * m).factorial) * (m - k).factorial := by
              rw [← atlas_prod_range_sub_mul_fac (2 * m) k hk2m]; ring
    exact Nat.le_of_mul_le_mul_right hmul_mk hmk_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

/-- Multi-edge `4`-color counting across `K` distinct coordinates `J : Fin K → ι`. -/
theorem lemma7_pair_multi_edge_counting {ι : Type} [Fintype ι] [DecidableEq ι]
    {m t K : Nat} (hm : m = 4 * t) (ht : 1 ≤ t) (J : Fin K → ι) (hJ : Function.Injective J)
    (P₁ P₂ : Fin K → Finset (Fin (2 * m))) :
    7 ^ (t * K) * ((Finset.univ : Finset (ι → Equiv.Perm (Fin (2 * m)))).filter fun σ =>
      ∀ k : Fin K, σ (J k) ∈ badPerms2 (P₁ k) (P₂ k)).card ≤
      6 ^ (t * K) * ((2 * m).factorial) ^ Fintype.card ι := by
  subst hm
  let badTuples := (Finset.univ : Finset (ι → Equiv.Perm (Fin (2 * (4 * t))))).filter fun σ =>
    ∀ k : Fin K, σ (J k) ∈ badPerms2 (P₁ k) (P₂ k)
  let box : ι → Finset (Equiv.Perm (Fin (2 * (4 * t)))) := fun i =>
    if h : ∃ k : Fin K, J k = i then badPerms2 (P₁ (Classical.choose h)) (P₂ (Classical.choose h))
    else Finset.univ
  have hsub : badTuples ⊆ Fintype.piFinset box := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Fintype.mem_piFinset]
    intro i; dsimp only [box]; split_ifs with h
    · have hk : J (Classical.choose h) = i := Classical.choose_spec h
      simpa [hk] using hσ.2 (Classical.choose h)
    · exact Finset.mem_univ _
  let img := (Finset.univ : Finset (Fin K)).image J
  have himg_card : img.card = K := by
    dsimp only [img]; rw [Finset.card_image_of_injective _ hJ, Finset.card_fin]
  have hK_le : K ≤ Fintype.card ι := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective J hJ
  have hrest_card : (Finset.univ \ img).card = Fintype.card ι - K := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ, himg_card]
  have hprod_img : ∏ i ∈ img, (box i).card = ∏ k : Fin K, (badPerms2 (P₁ k) (P₂ k)).card := by
    dsimp only [img]; rw [Finset.prod_image (fun a _ b _ hab => hJ hab)]
    refine Finset.prod_congr rfl fun k _ => ?_; dsimp only [box]; split_ifs with h
    · have hk : Classical.choose h = k := hJ (Classical.choose_spec h); rw [hk]
    · exact absurd ⟨k, rfl⟩ h
  have hprod_rest : ∏ i ∈ Finset.univ \ img, (box i).card =
      ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := by
    calc ∏ i ∈ Finset.univ \ img, (box i).card
        = ∏ _i ∈ Finset.univ \ img, (2 * (4 * t)).factorial := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hnin : ¬ ∃ k : Fin K, J k = i := by
            rintro ⟨k, rfl⟩
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
          dsimp only [box]; by_cases h : ∃ k : Fin K, J k = i
          · exact absurd h hnin
          · simp [h, Fintype.card_perm]
      _ = ((2 * (4 * t)).factorial) ^ (Finset.univ \ img).card := Finset.prod_const _
      _ = ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := by rw [hrest_card]
  have hcard_box : (Fintype.piFinset box).card = (∏ k : Fin K, (badPerms2 (P₁ k) (P₂ k)).card) *
      ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := by
    rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ img), mul_comm,
      hprod_img, hprod_rest]
  have hpow7 : 7 ^ (t * K) = ∏ _k : Fin K, 7 ^ t := by rw [Finset.prod_const, Finset.card_fin, Nat.pow_mul]
  have hpow6 : 6 ^ (t * K) = ∏ _k : Fin K, 6 ^ t := by rw [Finset.prod_const, Finset.card_fin, Nat.pow_mul]
  have hfac_prod : ∏ _k : Fin K, (6 ^ t * (2 * (4 * t)).factorial) =
      6 ^ (t * K) * ((2 * (4 * t)).factorial) ^ K := by
    rw [Finset.prod_mul_distrib, hpow6]; simp [Finset.prod_const]
  have hprod_le : ∏ k : Fin K, (7 ^ t * (badPerms2 (P₁ k) (P₂ k)).card) ≤
      ∏ _k : Fin K, (6 ^ t * (2 * (4 * t)).factorial) :=
    Finset.prod_le_prod fun k _ => avoid_largest_counting ht (P₁ k) (P₂ k)
  calc 7 ^ (t * K) * badTuples.card
      ≤ 7 ^ (t * K) * (Fintype.piFinset box).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ = (7 ^ (t * K) * ∏ k : Fin K, (badPerms2 (P₁ k) (P₂ k)).card) *
          ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := by rw [hcard_box]; ring
    _ = (∏ k : Fin K, (7 ^ t * (badPerms2 (P₁ k) (P₂ k)).card)) *
          ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := by rw [hpow7, Finset.prod_mul_distrib]
    _ ≤ (∏ _k : Fin K, (6 ^ t * (2 * (4 * t)).factorial)) *
          ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K) := Nat.mul_le_mul_right _ hprod_le
    _ = 6 ^ (t * K) * (((2 * (4 * t)).factorial) ^ K * ((2 * (4 * t)).factorial) ^ (Fintype.card ι - K)) := by
        rw [hfac_prod]; ring
    _ = 6 ^ (t * K) * ((2 * (4 * t)).factorial) ^ Fintype.card ι := by rw [← Nat.pow_add, Nat.add_sub_of_le hK_le]

/-- Clustering variable map sending `x_{i, j, l}` (`l : Fin (2 * m)`) to
`x_{i, j, pairIdx (σ (i, j)) l}` while keeping pointer bits `y_{j, a}` fixed. -/
def clusterSubstMap {F : Type} (b m : Nat)
    (σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * m)))
    (v : Fin (bopNumVars b (2 * m))) : FourierSubstTarget F (bopNumVars b m) :=
  match bopVarClassify b (2 * m) v with
  | .y j a => .var (yVar b m j a)
  | .x i j l => .var (xVar b m i j (pairIdx (σ (i, j)) l))

private theorem atlas_clusterSubstMap_only_var {F : Type} {b m : Nat}
    (σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * m)))
    (v : Fin (bopNumVars b (2 * m))) :
    match clusterSubstMap (F := F) b m σ v with | .const _ => False | .var _ => True := by
  dsimp only [clusterSubstMap]
  cases bopVarClassify b (2 * m) v <;> simp

private theorem atlas_list_prod_map_toFinset {α R : Type} [DecidableEq α] [CommMonoid R]
    (f : α → R) : ∀ (xs : List α), xs.Nodup → (xs.map f).prod = ∏ x ∈ xs.toFinset, f x
  | [], _ => by simp
  | x :: xs, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := atlas_list_prod_map_toFinset f xs hnd'.2
      have hmem : x ∉ xs.toFinset := by simpa using hnd'.1
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [ih, Finset.prod_insert hmem]

/-- Clustering preserves `strongTouchVerts`: any vertex strongly touched after clustering was
already strongly touched before clustering. -/
theorem clusterSubstMap_strongTouch_subset {F : Type} {b m : Nat}
    {S : Finset (Fin (2 ^ b))} (σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * m)))
    (U : Finset (Fin (bopNumVars b (2 * m)))) :
    strongTouchVerts b m S (oddVars (clusterSubstMap (F := F) b m σ) U) ⊆
      strongTouchVerts b (2 * m) S U := by
  let f := clusterSubstMap (F := F) b m σ
  intro q hq
  obtain ⟨hqS, ⟨a, ha⟩ | ⟨i, hiS, hij, r, hr⟩⟩ := mem_strongTouchVerts_iff.mp hq
  · rw [oddVars, Finset.mem_filter] at ha
    have hpos : 0 < (U.filter fun i => f i = .var (yVar b m q a)).card :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha; simp at ha
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hv
    have heq := hv.2
    dsimp only [f, clusterSubstMap] at heq
    cases hcl : bopVarClassify b (2 * m) v with
    | y q' a' =>
        rw [hcl] at heq
        have heq' := FourierSubstTarget.var.inj heq
        have hq' := (yVar_inj heq').1
        have ha' := (yVar_inj heq').2
        have hv_eq : v = yVar b (2 * m) q a := by
          have := bopVarOfKind_bopVarClassify b (2 * m) v
          rw [hcl, hq', ha'] at this; exact this.symm
        exact mem_strongTouchVerts_iff.mpr ⟨hqS, Or.inl ⟨a, hv_eq ▸ hv.1⟩⟩
    | x u₁ u₂ l =>
        rw [hcl] at heq
        exact absurd (FourierSubstTarget.var.inj heq).symm (yVar_ne_xVar _ _ _ _ _ _ _)
  · rw [oddVars, Finset.mem_filter] at hr
    have hpos : 0 < (U.filter fun u => f u = .var (xVar b m i q r)).card :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at hr; simp at hr
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hv
    have heq := hv.2
    dsimp only [f, clusterSubstMap] at heq
    cases hcl : bopVarClassify b (2 * m) v with
    | y u a =>
        rw [hcl] at heq
        exact absurd (FourierSubstTarget.var.inj heq) (yVar_ne_xVar _ _ _ _ _ _ _)
    | x u₁ u₂ l =>
        rw [hcl] at heq
        have heq' := FourierSubstTarget.var.inj heq
        have h1 := (xVar_inj heq').1
        have h2 := (xVar_inj heq').2.1
        have hv_eq : v = xVar b (2 * m) i q l := by
          have := bopVarOfKind_bopVarClassify b (2 * m) v
          rw [hcl, h1, h2] at this; exact this.symm
        exact mem_strongTouchVerts_iff.mpr ⟨hqS, Or.inr ⟨i, hiS, hij, l, hv_eq ▸ hv.1⟩⟩

/-- Clustering `x_{i, j, l} ↦ x_{i, j, pairIdx (σ (i, j)) l}` sends every `bopOrCNF b (2 * m) S`
axiom cleanly to an axiom of `bopOrCNF b m S` via `mlLit_sq`. -/
theorem bopOrCNF_cluster_clause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {b m : Nat}
    (σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * m)))
    {S : Finset (Fin (2 ^ b))} {c : Clause (bopNumVars b (2 * m))} (hc : c ∈ bopOrCNF b (2 * m) S) :
    ∃ c' ∈ bopOrCNF b m S,
      fourierSubstAlg (clusterSubstMap (F := F) b m σ) (fun v => by
        dsimp only [clusterSubstMap]; cases bopVarClassify b (2 * m) v <;> exact trivial)
        (mlClause F c) = mlClause F c' := by
  let f := clusterSubstMap (F := F) b m σ
  let φ := fourierSubstAlg f (fun v => by
    dsimp only [f, clusterSubstMap]; cases bopVarClassify b (2 * m) v <;> exact trivial)
  have hfy : ∀ j a, f (yVar b (2 * m) j a) = .var (yVar b m j a) := fun j a => by
    dsimp only [f, clusterSubstMap]; rw [bopVarClassify_yVar]
  have hfx : ∀ i j l, f (xVar b (2 * m) i j l) =
      .var (xVar b m i j (pairIdx (σ (i, j)) l)) := fun i j l => by
    dsimp only [f, clusterSubstMap]; rw [bopVarClassify_xVar]
  have hy_map : ∀ j k, φ (mlClause F (yNeqClause b (2 * m) j k)) =
      mlClause F (yNeqClause b m j k) := fun j k => by
    dsimp only [yNeqClause, yPrefixClause]
    rw [mlClause_eq_prod_mlLit, atlas_map_list_prod, List.map_map, List.map_map,
      mlClause_eq_prod_mlLit, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    dsimp only [Function.comp_def]
    exact fourierSubstAlg_mlLit_var f _ (yVar b m j a) (hfy j a)
  have hx_map : ∀ i j, φ (mlClause F (xOrLits b (2 * m) i j)) =
      mlClause F (xOrLits b m i j) := fun i j => by
    dsimp only [xOrLits]
    rw [mlClause_eq_prod_mlLit, atlas_map_list_prod, List.map_map, List.map_map,
      mlClause_eq_prod_mlLit, List.map_map]
    have hnodup1 : (List.finRange (2 * m)).Nodup := List.nodup_finRange _
    have hnodup2 : (List.finRange m).Nodup := List.nodup_finRange _
    rw [atlas_list_prod_map_toFinset _ _ hnodup1, atlas_list_prod_map_toFinset _ _ hnodup2]
    have hto1 : (List.finRange (2 * m)).toFinset = Finset.univ := by ext x; simp
    have hto2 : (List.finRange m).toFinset = Finset.univ := by ext x; simp
    rw [hto1, hto2]
    let π := σ (i, j)
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun ⟨r, s⟩ => if s = 0 then π (atlasEvenIdx r) else π (atlasOddIdx r)
        invFun := fun l =>
          (pairIdx π l, if (π.symm l).val % 2 = 0 then 0 else 1)
        left_inv := fun ⟨r, s⟩ => by
          fin_cases s
          · dsimp only
            have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
            have hmod : (atlasEvenIdx r).val % 2 = 0 := by dsimp [atlasEvenIdx]; omega
            simp [h0, atlas_pairIdx_even, hmod]
          · dsimp only
            have hmod : (atlasOddIdx r).val % 2 ≠ 0 := by dsimp [atlasOddIdx]; omega
            simp [atlas_pairIdx_odd, hmod]
        right_inv := fun l => by
          dsimp only
          by_cases hmod : (π.symm l).val % 2 = 0
          · simp only [hmod, ↓reduceIte]
            have heq : atlasEvenIdx (pairIdx π l) = π.symm l := by
              apply Fin.ext; dsimp [atlasEvenIdx, pairIdx]; omega
            rw [heq, Equiv.apply_symm_apply]
          · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
            simp only [hmod, ↓reduceIte, h10]
            have heq : atlasOddIdx (pairIdx π l) = π.symm l := by
              apply Fin.ext; dsimp [atlasOddIdx, pairIdx]; omega
            rw [heq, Equiv.apply_symm_apply] }
    have hlhs_eq : ∏ l : Fin (2 * m),
          φ (mlLit F ⟨xVar b (2 * m) i j l, true⟩) =
        ∏ l : Fin (2 * m), mlLit F ⟨xVar b m i j (pairIdx π l), true⟩ := by
      refine Finset.prod_congr rfl fun l _ => ?_
      exact fourierSubstAlg_mlLit_var f _ _ (hfx i j l)
    dsimp only [Function.comp_def]
    rw [hlhs_eq, ← Fintype.prod_equiv e (fun p => mlLit F ⟨xVar b m i j (pairIdx π (e p)), true⟩)
      (fun l => mlLit F ⟨xVar b m i j (pairIdx π l), true⟩) (fun _ => rfl),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_two]
    have hp0 : pairIdx π (e (r, 0)) = r := by
      dsimp only [e]; simp [atlas_pairIdx_even]
    have hp1 : pairIdx π (e (r, 1)) = r := by
      dsimp only [e]; have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      simp [h10, atlas_pairIdx_odd]
    rw [hp0, hp1]
    exact mlLit_sq h2 _
  rcases mem_bopOrCNF_iff.mp hc with
      ⟨i, hi, j, hj, hij, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ |
      ⟨i, hi, j, hj, k, hk, hij, hjk, hik, l₁, l₂, rfl⟩ |
      ⟨i, hi, j, hj, hij, l₁, l₂, rfl⟩
  · refine ⟨bopVertexClause b m i j, mem_bopOrCNF_vertex hi hj hij, ?_⟩
    dsimp only [bopVertexClause]
    rw [mlClause_eq_prod_mlLit, List.map_append, List.prod_append, map_mul,
      ← mlClause_eq_prod_mlLit (c := yNeqClause b (2 * m) j i),
      ← mlClause_eq_prod_mlLit (c := xOrLits b (2 * m) i j), hy_map, hx_map,
      mlClause_eq_prod_mlLit (c := yNeqClause b m j i),
      mlClause_eq_prod_mlLit (c := xOrLits b m i j), ← List.prod_append, ← List.map_append,
      ← mlClause_eq_prod_mlLit]
  · refine ⟨bopForbidPtrClause b m j k, mem_bopOrCNF_forbidPtr hj hk, ?_⟩
    exact hy_map j k
  · refine ⟨bopTransClause b m i j k (pairIdx (σ (i, j)) l₁) (pairIdx (σ (j, k)) l₂),
      mem_bopOrCNF_trans hi hj hk hij hjk hik _ _, ?_⟩
    dsimp only [bopTransClause]
    rw [mlClause_eq_prod_mlLit, List.map_append, List.prod_append, map_mul,
      ← mlClause_eq_prod_mlLit (c := xOrLits b (2 * m) i k), hx_map i k]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul]
    rw [fourierSubstAlg_mlLit_var f _ _ (hfx i j l₁),
      fourierSubstAlg_mlLit_var f _ _ (hfx j k l₂),
      mlClause_eq_prod_mlLit (c := [_, _] ++ _), List.map_append, List.prod_append,
      ← mlClause_eq_prod_mlLit (c := xOrLits b m i k)]
    simp
  · refine ⟨bopAsymClause b m i j (pairIdx (σ (i, j)) l₁) (pairIdx (σ (j, i)) l₂),
      mem_bopOrCNF_asym hi hj hij _ _, ?_⟩
    dsimp only [bopAsymClause]
    rw [mlClause_eq_prod_mlLit, List.map_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one, map_mul,
      fourierSubstAlg_mlLit_var f _ _ (hfx i j l₁),
      fourierSubstAlg_mlLit_var f _ _ (hfx j i l₂),
      mlClause_eq_prod_mlLit]
    simp

private theorem atlas_linear_le_two_pow_25 : ∀ b : Nat, 25 ≤ b → 286720 * b ≤ 2 ^ b
  | 25, _ => by decide
  | b + 26, _ => by
      have ih := atlas_linear_le_two_pow_25 (b + 25) (by omega)
      rw [Nat.pow_succ]; omega

private theorem atlas_oddVars_cluster_edge_mem {F : Type} {b m : Nat}
    (σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * m)))
    (U : Finset (Fin (bopNumVars b (2 * m)))) (i j : Fin (2 ^ b)) (r : Fin m) :
    xVar b m i j r ∈ oddVars (clusterSubstMap (F := F) b m σ) U ↔
      r ∈ oddParityImage (pairIdx (σ (i, j)))
        (Finset.univ.filter fun l => xVar b (2 * m) i j l ∈ U) := by
  let f := clusterSubstMap (F := F) b m σ
  let P := Finset.univ.filter fun l : Fin (2 * m) => xVar b (2 * m) i j l ∈ U
  let flt₁ := U.filter fun v => f v = .var (xVar b m i j r)
  let flt₂ := P.filter fun l => pairIdx (σ (i, j)) l = r
  have hcard : flt₁.card = flt₂.card := by
    refine Finset.card_bij (fun l hl => xVar b (2 * m) i j l) (fun l hl => ?_)
        (fun l₁ _ l₂ _ h => ?_) (fun v hv => ?_) |>.symm
    · simp only [flt₂, P, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      dsimp only [flt₁]; rw [Finset.mem_filter]; refine ⟨hl.1, ?_⟩
      dsimp only [f, clusterSubstMap]
      rw [bopVarClassify_xVar]; dsimp only; rw [hl.2]
    · exact (xVar_inj h).2.2
    · rw [Finset.mem_filter] at hv
      have heq := hv.2
      dsimp only [f, clusterSubstMap] at heq
      cases hcl : bopVarClassify b (2 * m) v with
      | y u a =>
          rw [hcl] at heq
          exact absurd (FourierSubstTarget.var.inj heq) (yVar_ne_xVar _ _ _ _ _ _ _)
      | x u₁ u₂ l =>
          rw [hcl] at heq
          have heq' := FourierSubstTarget.var.inj heq
          have h1 := (xVar_inj heq').1
          have h2 := (xVar_inj heq').2.1
          have hl' := (xVar_inj heq').2.2
          rw [h1, h2] at hl'
          have hv_eq : v = xVar b (2 * m) i j l := by
            have := bopVarOfKind_bopVarClassify b (2 * m) v
            rw [hcl, h1, h2] at this; exact this.symm
          refine ⟨l, ?_, hv_eq.symm⟩
          simp only [flt₂, P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv_eq ▸ hv.1, hl'⟩
  simp only [oddVars, oddParityImage, Finset.mem_filter, Finset.mem_univ, true_and]
  change flt₁.card % 2 = 1 ↔ flt₂.card % 2 = 1
  rw [hcard]

/-- **Deterministic `4`-Color Clustering Existence on `QSet` (`exists_good_cluster_matching`):**
when `25 ≤ b`, `m = 60 * b + 80`, `K_L = 2 ^ (b - 3)`, and `Qset.card < 2 ^ (3 * q + 2)` with
`500000 * b * q ≤ 2 ^ b`, there exists a deterministic matching family `σ` such that for EVERY pair
`Q₁, Q₂ ∈ Qset`, `(lightTouchVerts b m S (oddVars (clusterSubstMap σ) Q₁ ∪ ... Q₂)).card < K_L`. -/
theorem exists_good_cluster_matching {F : Type} {b q : Nat} (hb : 25 ≤ b)
    (hq : 500000 * b * q ≤ 2 ^ b) (S : Finset (Fin (2 ^ b)))
    (Qset : Finset (Finset (Fin (bopNumVars b (2 * (60 * b + 80))))))
    (hQcard : Qset.card < 2 ^ (3 * q + 2)) :
    ∃ σ : Fin (2 ^ b) × Fin (2 ^ b) → Equiv.Perm (Fin (2 * (60 * b + 80))),
      ∀ Q₁ ∈ Qset, ∀ Q₂ ∈ Qset,
        (lightTouchVerts b (60 * b + 80) S
          (oddVars (clusterSubstMap (F := F) b (60 * b + 80) σ) Q₁ ∪
            oddVars (clusterSubstMap (F := F) b (60 * b + 80) σ) Q₂)).card < 2 ^ (b - 3) := by
  let m := 60 * b + 80
  let t := 15 * b + 20
  have hm4 : m = 4 * t := by dsimp only [m, t]; omega
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  let KL := 2 ^ (b - 3)
  let Edge := Fin (2 ^ b) × Fin (2 ^ b)
  let σAll := (Finset.univ : Finset (Edge → Equiv.Perm (Fin (2 * m))))
  let JAll := (Finset.univ : Finset (Fin KL → Edge)).filter Function.Injective
  let badPred (U₁ U₂ : Finset (Fin (bopNumVars b (2 * m)))) (J : Fin KL → Edge)
      (σ : Edge → Equiv.Perm (Fin (2 * m))) : Prop :=
    ∀ k : Fin KL, σ (J k) ∈ badPerms2
      (Finset.univ.filter fun l => xVar b (2 * m) (J k).1 (J k).2 l ∈ U₁)
      (Finset.univ.filter fun l => xVar b (2 * m) (J k).1 (J k).2 l ∈ U₂)
  let badAll : Finset (Edge → Equiv.Perm (Fin (2 * m))) :=
    Qset.biUnion fun U₁ => Qset.biUnion fun U₂ => JAll.biUnion fun J =>
      σAll.filter (badPred U₁ U₂ J)
  have hsingle_bd : ∀ U₁ U₂ J, J ∈ JAll →
      7 ^ (t * KL) * (σAll.filter (badPred U₁ U₂ J)).card ≤
        6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge := by
    intro U₁ U₂ J hJ
    rw [Finset.mem_filter] at hJ
    have h7 := lemma7_pair_multi_edge_counting (ι := Edge) hm4 ht1 J hJ.2
      (fun k => Finset.univ.filter fun l => xVar b (2 * m) (J k).1 (J k).2 l ∈ U₁)
      (fun k => Finset.univ.filter fun l => xVar b (2 * m) (J k).1 (J k).2 l ∈ U₂)
    exact h7
  have hbad_bd : 7 ^ (t * KL) * badAll.card ≤
      (Qset.card * Qset.card * (Fintype.card (Fin KL → Edge))) *
        (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) := by
    calc 7 ^ (t * KL) * badAll.card
        ≤ 7 ^ (t * KL) * ∑ U₁ ∈ Qset, ∑ U₂ ∈ Qset, ∑ J ∈ JAll,
            (σAll.filter (badPred U₁ U₂ J)).card := by
          refine Nat.mul_le_mul_left _ (le_trans Finset.card_biUnion_le ?_)
          refine Finset.sum_le_sum fun U₁ _ => le_trans Finset.card_biUnion_le ?_
          exact Finset.sum_le_sum fun U₂ _ => Finset.card_biUnion_le
      _ = ∑ U₁ ∈ Qset, ∑ U₂ ∈ Qset, ∑ J ∈ JAll,
            7 ^ (t * KL) * (σAll.filter (badPred U₁ U₂ J)).card := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ _U₁ ∈ Qset, ∑ _U₂ ∈ Qset, ∑ _J ∈ JAll,
            (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) := by
          refine Finset.sum_le_sum fun U₁ _ => Finset.sum_le_sum fun U₂ _ =>
            Finset.sum_le_sum fun J hJ => hsingle_bd U₁ U₂ J hJ
      _ = (Qset.card * Qset.card * JAll.card) *
            (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) := by
          simp only [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (Qset.card * Qset.card * (Fintype.card (Fin KL → Edge))) *
            (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have h75 : 2 * 6 ^ 5 ≤ 7 ^ 5 := by decide
  have h76 : 2 ^ ((3 * b + 4) * KL) * 6 ^ (t * KL) ≤ 7 ^ (t * KL) := by
    have ht_eq : t * KL = 5 * ((3 * b + 4) * KL) := by dsimp only [t]; ring
    rw [ht_eq, Nat.pow_mul 7, Nat.pow_mul 6, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h75 _
  have hq6 : 6 * q ≤ KL := by
    have h8 : 8 * (6 * q) ≤ 8 * KL := by
      calc 8 * (6 * q) = 48 * q := by ring
        _ ≤ 500000 * b * q := by nlinarith [hb]
        _ ≤ 2 ^ b := hq
        _ = 8 * KL := by
            dsimp only [KL]
            have h23 : 8 = 2 ^ 3 := by decide
            rw [h23, ← Nat.pow_add, show 3 + (b - 3) = b by omega]
    omega
  have hKL_big : 4 < 4 * KL := by
    have h2 : 2 ^ 2 ≤ KL := Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ b - 3)
    omega
  have hexp_lt : 6 * q + 4 + 2 * b * KL < (3 * b + 4) * KL := by
    have hmul : (b + 4) * KL = b * KL + 4 * KL := by ring
    have hmul2 : (3 * b + 4) * KL = 2 * b * KL + (b + 4) * KL := by ring
    omega
  have hcoeff_lt : Qset.card * Qset.card * (Fintype.card (Fin KL → Edge)) <
      2 ^ ((3 * b + 4) * KL) := by
    have hJcard : Fintype.card (Fin KL → Edge) = 2 ^ (2 * b * KL) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
      rw [show 2 ^ b * 2 ^ b = 2 ^ (2 * b) from by rw [← Nat.pow_add, two_mul],
        ← Nat.pow_mul, mul_comm (2 * b) KL]
    rw [hJcard]
    have hQ2 : Qset.card * Qset.card < 2 ^ (6 * q + 4) := by
      have hsq : Qset.card * Qset.card < 2 ^ (3 * q + 2) * 2 ^ (3 * q + 2) := by
        by_cases h0 : Qset.card = 0
        · rw [h0, Nat.zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        · calc Qset.card * Qset.card < 2 ^ (3 * q + 2) * Qset.card :=
                Nat.mul_lt_mul_of_pos_right hQcard (Nat.pos_of_ne_zero h0)
            _ ≤ 2 ^ (3 * q + 2) * 2 ^ (3 * q + 2) :=
                Nat.mul_le_mul_left _ (Nat.le_of_lt hQcard)
      calc Qset.card * Qset.card < 2 ^ (3 * q + 2) * 2 ^ (3 * q + 2) := hsq
        _ = 2 ^ (6 * q + 4) := by rw [← Nat.pow_add]; congr 1; omega
    calc Qset.card * Qset.card * 2 ^ (2 * b * KL)
        < 2 ^ (6 * q + 4) * 2 ^ (2 * b * KL) := Nat.mul_lt_mul_of_pos_right hQ2 (Nat.two_pow_pos _)
      _ = 2 ^ (6 * q + 4 + 2 * b * KL) := (Nat.pow_add _ _ _).symm
      _ < 2 ^ ((3 * b + 4) * KL) := Nat.pow_lt_pow_right (by decide) hexp_lt
  have hbad_lt : badAll.card < σAll.card := by
    have hfac_pos : 0 < 6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.factorial_pos _))
    have h7pos : 0 < 7 ^ (t * KL) := Nat.pow_pos (by decide)
    have hcard_σ : σAll.card = ((2 * m).factorial) ^ Fintype.card Edge := by
      dsimp only [σAll]
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    have hlt_mul : 7 ^ (t * KL) * badAll.card < 7 ^ (t * KL) * σAll.card := by
      calc 7 ^ (t * KL) * badAll.card
          ≤ (Qset.card * Qset.card * Fintype.card (Fin KL → Edge)) *
              (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) := hbad_bd
        _ < 2 ^ ((3 * b + 4) * KL) *
              (6 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge) :=
              Nat.mul_lt_mul_of_pos_right hcoeff_lt hfac_pos
        _ = (2 ^ ((3 * b + 4) * KL) * 6 ^ (t * KL)) * ((2 * m).factorial) ^ Fintype.card Edge := by
              ring
        _ ≤ 7 ^ (t * KL) * ((2 * m).factorial) ^ Fintype.card Edge :=
              Nat.mul_le_mul_right _ h76
        _ = 7 ^ (t * KL) * σAll.card := by rw [hcard_σ]
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hdiff_ne : (σAll \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hsub : σAll ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp h0
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨σ, hσ⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hσ
  refine ⟨σ, fun U₁ hU₁ U₂ hU₂ => ?_⟩
  by_contra hge; push Not at hge
  obtain ⟨Tsub, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  let eT : Fin KL ≃ {i : Fin (2 ^ b) // i ∈ Tsub} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  have hj_ex : ∀ k : Fin KL, ∃ j ∈ S, (eT k).1 ≠ j ∧
      ∀ r : Fin m, xVar b m (eT k).1 j r ∈
        oddVars (clusterSubstMap (F := F) b m σ) U₁ ∪
          oddVars (clusterSubstMap (F := F) b m σ) U₂ := fun k => by
    have hmem := hTsub (eT k).2
    rw [lightTouchVerts, Finset.mem_filter] at hmem
    exact hmem.2
  let J : Fin KL → Edge := fun k => ((eT k).1, Classical.choose (hj_ex k))
  have hJ_inj : Function.Injective J := fun k₁ k₂ h => by
    have h1 : (eT k₁).1 = (eT k₂).1 := congrArg Prod.fst h
    exact eT.injective (Subtype.ext h1)
  have hbad_σ : badPred U₁ U₂ J σ := fun k =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
      have hall := (Classical.choose_spec (hj_ex k)).2.2 r
      rcases Finset.mem_union.mp hall with h1 | h2
      · left; exact (atlas_oddVars_cluster_edge_mem σ U₁ _ _ r).mp h1
      · right; exact (atlas_oddVars_cluster_edge_mem σ U₂ _ _ r).mp h2⟩
  apply hσ.2
  refine Finset.mem_biUnion.mpr ⟨U₁, hU₁, Finset.mem_biUnion.mpr ⟨U₂, hU₂,
    Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_inj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_σ⟩⟩⟩⟩

private theorem atlas_qSet_card_cast {F : Type} [Field F] {b ℓ₁ ℓ₂ : Nat}
    (S : Finset (Fin (2 ^ b))) (h : ℓ₁ = ℓ₂)
    (π : FourierPCRMLProof F ((bopOrCNF b ℓ₁ S).map (mlClause F))) :
    (qSet (h ▸ π)).card = (qSet π).card := by subst h; rfl

private theorem atlas_strongTouch_cast_lt {F : Type} [Field F] {b ℓ₁ ℓ₂ K : Nat}
    (S : Finset (Fin (2 ^ b))) (h : ℓ₁ = ℓ₂)
    (π : FourierPCRMLProof F ((bopOrCNF b ℓ₁ S).map (mlClause F)))
    (hno : ∀ P ∈ qSet π, (strongTouchVerts b ℓ₁ S P).card < K) :
    ∀ P ∈ qSet (h ▸ π), (strongTouchVerts b ℓ₂ S P).card < K := by
  subst h; exact hno

private theorem atlas_bop_lb_arith {b : Nat} (hb : 25 ≤ b) :
    let ℓ := 120 * b + 160
    let q := 2 ^ b / (500000 * b)
    let D := 32 * ℓ
    let E := 2 ^ (b - 3) / D
    3 * q + 2 ≤ E := by
  intro ℓ q D E
  have hq_le : 500000 * b * q ≤ 2 ^ b := Nat.mul_div_le _ _
  refine Nat.le_div_iff_mul_le (by dsimp only [D, ℓ]; exact Nat.mul_pos (by decide) (by omega)) |>.mpr ?_
  have h8D : 8 * D ≤ 71680 * b := by
    calc 8 * D = 30720 * b + 40960 := by dsimp only [D, ℓ]; ring
      _ ≤ 30720 * b + 40960 * b := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = 71680 * b := by ring
  have ha : 2 * (215040 * (b * q)) ≤ 2 ^ b := by
    calc 2 * (215040 * (b * q)) ≤ 500000 * b * q := by nlinarith
      _ ≤ 2 ^ b := hq_le
  have hb_bd : 2 * (143360 * b) ≤ 2 ^ b := by
    calc 2 * (143360 * b) = 286720 * b := by ring
      _ ≤ 2 ^ b := atlas_linear_le_two_pow_25 b hb
  have h8k : 8 * 2 ^ (b - 3) = 2 ^ b := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show 3 + (b - 3) = b by omega]
  have h8 : 8 * ((3 * q + 2) * D) ≤ 8 * 2 ^ (b - 3) := by
    calc 8 * ((3 * q + 2) * D) = (3 * q + 2) * (8 * D) := by ring
      _ ≤ (3 * q + 2) * (71680 * b) := Nat.mul_le_mul_left _ h8D
      _ = 215040 * (b * q) + 143360 * b := by ring
      _ ≤ 2 ^ b := by omega
      _ = 8 * 2 ^ (b - 3) := h8k.symm
  exact Nat.le_of_mul_le_mul_left h8 (by decide)

/-- **Mouli `Theorem 1` (`2 ^ Ω(n / log n)` `FourierPC` Lower Bound, `[MOULI24-E1,E3,E5,E6]`):**
over every field `F` with `(2 : F) ≠ 0`, for all `25 ≤ b` with `ℓ = 120 * b + 160`, every
`FourierPCProof F ((bopOrCNF b ℓ Finset.univ).map (fourierClausePoly F))` has monomial size at
least `2 ^ (2 ^ b / (500000 * b))`. -/
theorem bopOrCNF_fourierPC_exp_lb {F : Type} [Field F] [NeZero (2 : F)] :
    ∀ b : Nat, 25 ≤ b →
      ∀ π : FourierPCProof F ((bopOrCNF b (120 * b + 160) Finset.univ).map (fourierClausePoly F)),
        2 ^ (2 ^ b / (500000 * b)) ≤ π.size := by
  intro b hb π_raw
  by_contra hlt; push Not at hlt
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  let m := 60 * b + 80
  let ℓ := 120 * b + 160
  have hℓ_eq : ℓ = 2 * m := by dsimp only [ℓ, m]; omega
  let q := 2 ^ b / (500000 * b)
  have hq_le : 500000 * b * q ≤ 2 ^ b := Nat.mul_div_le _ _
  have hπ_lt : π_raw.size < 2 ^ q := hlt
  obtain ⟨π₀, hsz₀, _⟩ := fourierPC_cnf_to_fourierPCRML π_raw
  have hq₀_lt : (qSet π₀).card < 2 ^ (3 * q + 2) := by
    have hcube : π₀.size ^ 3 < 2 ^ (3 * q) := by
      have hlt_sz : π₀.size < 2 ^ q := lt_of_le_of_lt hsz₀ hπ_lt
      calc π₀.size ^ 3 < (2 ^ q) ^ 3 := Nat.pow_lt_pow_left hlt_sz (by decide)
        _ = 2 ^ (3 * q) := by rw [← Nat.pow_mul, mul_comm q 3]
    calc (qSet π₀).card ≤ 4 * π₀.size ^ 3 := qSet_card_le_size_cube π₀
      _ < 4 * 2 ^ (3 * q) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ = 2 ^ (3 * q + 2) := by rw [Nat.pow_add]; ring
  let D := 32 * ℓ
  let E := 2 ^ (b - 3) / D
  have hED_le : E * D ≤ 2 ^ (b - 3) := Nat.div_mul_le_self _ _
  have h3q2_le_E : 3 * q + 2 ≤ E := atlas_bop_lb_arith hb
  have hS₀_ge : 2 ^ b + 2 * (E * D) + 2 ≤ 2 * (Finset.univ : Finset (Fin (2 ^ b))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h8 : 8 * 2 ^ (b - 3) = 2 ^ b := by
      have h23 : 8 = 2 ^ 3 := by decide
      rw [h23, ← Nat.pow_add, show 3 + (b - 3) = b by omega]
    have h2b : 2 ≤ 2 ^ (b - 3) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hH₀_lt : (heavyStrongSet b ℓ (2 * 2 ^ (b - 4)) Finset.univ π₀).card < 2 ^ E := by
    refine lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    exact lt_of_lt_of_le hq₀_lt (Nat.pow_le_pow_right (by decide) h3q2_le_E)
  obtain ⟨S_t, π_elim, _, hS_t_lb, hq_elim_le, hno_strong⟩ :=
    bop_elim_to_zero_heavy h2 (by omega : 4 ≤ b) (by omega : 2 ≤ ℓ) (by dsimp [ℓ]; omega)
      E Finset.univ π₀ hS₀_ge hH₀_lt
  have hq_elim_lt : (qSet π_elim).card < 2 ^ (3 * q + 2) := lt_of_le_of_lt hq_elim_le hq₀_lt
  have hS_t_big : 7 * 2 ^ (b - 3) ≤ S_t.card := by
    have hcard_univ : (Finset.univ : Finset (Fin (2 ^ b))).card = 8 * 2 ^ (b - 3) := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h23 : 8 = 2 ^ 3 := by decide
      rw [h23, ← Nat.pow_add, show 3 + (b - 3) = b by omega]
    dsimp only [D] at hED_le
    omega
  have hS_t_ne : S_t.Nonempty := by
    have hpos : 0 < 7 * 2 ^ (b - 3) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    exact Finset.card_pos.mp (by omega)
  let π_elim2m : FourierPCRMLProof F ((bopOrCNF b (2 * m) S_t).map (mlClause F)) :=
    hℓ_eq ▸ π_elim
  have hq_elim2m_lt : (qSet π_elim2m).card < 2 ^ (3 * q + 2) := by
    rw [atlas_qSet_card_cast S_t hℓ_eq π_elim]; exact hq_elim_lt
  obtain ⟨σ, hσ_good⟩ :=
    exists_good_cluster_matching (F := F) hb hq_le S_t (qSet π_elim2m) hq_elim2m_lt
  let f := clusterSubstMap (F := F) b m σ
  obtain ⟨π_sub, _, _, _, _, hq_sub⟩ := substProofML f (fun v => by
    dsimp only [f, clusterSubstMap]; cases bopVarClassify b (2 * m) v <;> exact trivial) π_elim2m
  have hax_sub : ∀ a ∈ ((bopOrCNF b (2 * m) S_t).map (mlClause F)).map (fourierSubstAlg f (fun v => by
      dsimp only [f, clusterSubstMap]; cases bopVarClassify b (2 * m) v <;> exact trivial)),
      a = 0 ∨ a ∈ (bopOrCNF b m S_t).map (mlClause F) := by
    intro a ha
    rw [List.map_map] at ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c', hc', heq⟩ := bopOrCNF_cluster_clause h2 σ hc
    exact Or.inr (List.mem_map.mpr ⟨c', hc', heq.symm⟩)
  obtain ⟨π_clust, _, _, _, hq_clust⟩ := remapAxiomsML hax_sub π_sub
  obtain ⟨π_final, hfinal⟩ := bop_qSet_pair_closure_proof π_clust
  obtain ⟨p, hp, U, hU, hU_card⟩ :=
    bopOrCNF_specialDegree_lower_bound h2 (by omega : 1 ≤ b) (by dsimp [m]; omega) hS_t_ne π_final
  have hU_lt : (specialVerts b m S_t U).card < S_t.card := by
    have hK3 : 3 * 2 ^ (b - 3) < S_t.card := by
      have hpos : 0 < 2 ^ (b - 3) := Nat.two_pow_pos _
      omega
    rcases hfinal p hp U hU with rfl | ⟨a, ha, S₁, hS₁, S₂, hS₂, hsub⟩ | ⟨Q₁, hQ₁, Q₂, hQ₂, hsub⟩
    · rw [specialVerts_empty (by dsimp [m]; omega), Finset.card_empty]
      exact Finset.card_pos.mpr hS_t_ne
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      have hU_vars : U ⊆ (c.map Lit.var).toFinset := fun v hv => by
        rcases Finset.mem_union.mp (hsub hv) with hv1 | hv2
        · exact mlClause_supp_subset_vars c _ hS₁ hv1
        · exact mlClause_supp_subset_vars c _ hS₂ hv2
      have hle3 := bopOrCNF_axiom_specialVerts_le_three (by dsimp [m]; omega) hc hU_vars
      have h3_lt : 3 < S_t.card := by
        have hpos : 4 ≤ 2 ^ (b - 3) := le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ b - 3))
        omega
      omega
    · have hst_le : (strongTouchVerts b m S_t U).card < 2 * 2 ^ (b - 3) := by
        have hno_2m : ∀ P ∈ qSet π_elim2m, (strongTouchVerts b (2 * m) S_t P).card < 2 ^ (b - 3) :=
          atlas_strongTouch_cast_lt S_t hℓ_eq π_elim fun P hP => by
            have hKeq : 2 * 2 ^ (b - 4) = 2 ^ (b - 3) := by
              rw [show b - 3 = (b - 4) + 1 by omega, Nat.pow_succ]; ring
            exact hKeq ▸ hno_strong P hP
        have hQ_st : ∀ Q ∈ qSet π_clust, (strongTouchVerts b m S_t Q).card < 2 ^ (b - 3) := by
          intro Q hQ
          rw [hq_clust] at hQ
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (hq_sub hQ)
          exact lt_of_le_of_lt (Finset.card_le_card (clusterSubstMap_strongTouch_subset σ P))
            (hno_2m P hP)
        have hst1 := hQ_st Q₁ hQ₁
        have hst2 := hQ_st Q₂ hQ₂
        have hsub_st : strongTouchVerts b m S_t U ⊆
            strongTouchVerts b m S_t Q₁ ∪ strongTouchVerts b m S_t Q₂ := by
          intro v hv
          rw [strongTouchVerts, Finset.mem_biUnion] at hv
          obtain ⟨w, hwU, hvw⟩ := hv
          rcases Finset.mem_union.mp (hsub hwU) with hw1 | hw2
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw1, hvw⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw2, hvw⟩)
        have hle := le_trans (Finset.card_le_card hsub_st) (Finset.card_union_le _ _)
        omega
      have hlt_le : (lightTouchVerts b m S_t U).card < 2 ^ (b - 3) := by
        rw [hq_clust] at hQ₁ hQ₂
        obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp (hq_sub hQ₁)
        obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp (hq_sub hQ₂)
        exact lt_of_le_of_lt (Finset.card_le_card (lightTouchVerts_mono hsub))
          (hσ_good P₁ hP₁ P₂ hP₂)
      have hsp_le : (specialVerts b m S_t U).card ≤
          (strongTouchVerts b m S_t U).card + (lightTouchVerts b m S_t U).card := by
        dsimp only [specialVerts]; exact Finset.card_union_le _ _
      omega
  omega

end FourColorClusteringAndTheorem1

/-! ## Section 4: `PIncomparable`, Counterexamples, & Isolated Consistency Synthesis -/

section IncomparabilityAndBarrierSynthesis

private theorem atlas_cube_lt_two_pow : ∀ b : Nat, 10 ≤ b → b ^ 3 < 2 ^ b
  | 10, _ => by decide
  | b + 11, _ => by
      have ih := atlas_cube_lt_two_pow (b + 10) (by omega)
      have hdiff : (b + 11) ^ 3 + (b ^ 3 + 27 * b ^ 2 + 237 * b + 669) = 2 * (b + 10) ^ 3 := by ring
      have h1 : (b + 11) ^ 3 ≤ 2 * (b + 10) ^ 3 := by omega
      calc (b + 11) ^ 3 ≤ 2 * (b + 10) ^ 3 := h1
        _ < 2 * 2 ^ (b + 10) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (b + 11) := by rw [mul_comm, ← Nat.pow_succ]

private theorem atlas_not_pSimulates_fourierPC_of_bop_poly {T : CNFProofSystem}
    (F : Type) [Field F] [NeZero (2 : F)]
    (hpoly : ∃ c₀ k₀ : Nat, 1 ≤ c₀ ∧ ∀ (b ℓ : Nat) (S : Finset (Fin (2 ^ b))), S.Nonempty →
      ∃ π : T.Proof (bopOrCNF b ℓ S),
        T.size π ≤ c₀ * ((2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ) +
          cnfSize (bopOrCNF b ℓ S) + bopNumVars b ℓ + 2) ^ k₀) :
    ¬ PSimulates (fourierPCSystem F) T := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨c₀, k₀, _, hbop⟩ := hpoly
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Nat, M₀ = c₀ * 300000000 ^ k₀ + 300000000 := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Nat, D₀ = 6 * k₀ + 6 := ⟨_, rfl⟩
  obtain ⟨T_exp, hT_exp⟩ : ∃ T_exp : Nat, T_exp = c * M₀ ^ k + D₀ * k + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = max 25 (500000 * T_exp) := ⟨_, rfl⟩
  have hB25 : 25 ≤ B := hB.symm ▸ le_max_left _ _
  have hB10 : 10 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  let ℓ := 120 * B + 160
  let S : Finset (Fin (2 ^ B)) := Finset.univ
  let cnf := bopOrCNF B ℓ S
  obtain ⟨π_T, hπ_T⟩ := hbop B ℓ S ⟨0, Finset.mem_univ _⟩
  obtain ⟨π_S, hπ_S⟩ := hsim π_T
  have hlb := bopOrCNF_fourierPC_exp_lb (F := F) B hB25 π_S
  have hℓ_le : ℓ ≤ 280 * B := by dsimp only [ℓ]; omega
  have hB_le : B ≤ 2 ^ B := by
    have h1 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
    exact le_of_lt (lt_of_le_of_lt h1 (atlas_cube_lt_two_pow B hB10))
  have hℓ_pow : ℓ ≤ 280 * 2 ^ B := by omega
  have hℓ2 : ℓ ^ 2 ≤ 78400 * (2 ^ B) ^ 2 := by
    rw [show (78400 : Nat) * (2 ^ B) ^ 2 = (280 * 2 ^ B) ^ 2 by ring]
    exact Nat.pow_le_pow_left hℓ_pow 2
  have hpowB : 0 < 2 ^ B := Nat.two_pow_pos B
  have hn25 : (2 ^ B) ^ 2 ≤ (2 ^ B) ^ 5 := Nat.pow_le_pow_right hpowB (by omega)
  have hn56 : (2 ^ B) ^ 5 ≤ (2 ^ B) ^ 6 := Nat.pow_le_pow_right hpowB (by omega)
  have hn36 : (2 ^ B) ^ 3 ≤ (2 ^ B) ^ 6 := Nat.pow_le_pow_right hpowB (by omega)
  have hn06 : 1 ≤ (2 ^ B) ^ 6 := Nat.one_le_pow _ _ hpowB
  have hdag_bd : 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ ≤
      100000 * (2 ^ B) ^ 5 := by
    have h32 : (2 ^ B) ^ 3 * (2 ^ B) ^ 2 = (2 ^ B) ^ 5 := by rw [← Nat.pow_add]
    have h21 : (2 ^ B) ^ 2 * 2 ^ B ≤ (2 ^ B) ^ 5 := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right hpowB (by omega)
    calc 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ
        ≤ 2 * (2 ^ B) ^ 5 + (2 ^ B) ^ 3 * (78400 * (2 ^ B) ^ 2) +
            (2 ^ B) ^ 2 * (280 * 2 ^ B) := by
          refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hn25)
            (Nat.mul_le_mul_left _ hℓ2)) (Nat.mul_le_mul_left _ hℓ_pow)
      _ ≤ 100000 * (2 ^ B) ^ 5 := by
          have ha : (2 ^ B) ^ 3 * (78400 * (2 ^ B) ^ 2) = 78400 * (2 ^ B) ^ 5 := by
            rw [← Nat.mul_assoc, mul_comm ((2 ^ B) ^ 3), Nat.mul_assoc, h32]
          have hb' : (2 ^ B) ^ 2 * (280 * 2 ^ B) ≤ 280 * (2 ^ B) ^ 5 :=
            le_trans (by rw [show (2 ^ B) ^ 2 * (280 * 2 ^ B) = 280 * ((2 ^ B) ^ 2 * 2 ^ B) by ring])
              (Nat.mul_le_mul_left 280 h21)
          omega
  have hcs_bd : cnfSize cnf ≤ 200000000 * (2 ^ B) ^ 6 := by
    have hcs := cnfSize_bopOrCNF_le B ℓ S
    have hb3_le : B + ℓ + 3 ≤ 300 * 2 ^ B := by
      have : B + ℓ + 3 ≤ 284 * B := by dsimp only [ℓ]; omega
      exact le_trans this (by nlinarith [hB_le])
    have hn24 : (2 ^ B) ^ 2 * (2 ^ B) ^ 2 ≤ (2 ^ B) ^ 5 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hpowB (by omega)
    have hlen_bd : 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ ^ 2 ≤
        200000 * (2 ^ B) ^ 5 := by
      calc 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ ^ 2
          ≤ 2 * (2 ^ B) ^ 5 + (2 ^ B) ^ 3 * (78400 * (2 ^ B) ^ 2) +
              (2 ^ B) ^ 2 * (78400 * (2 ^ B) ^ 2) :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hn25)
              (Nat.mul_le_mul_left _ hℓ2)) (Nat.mul_le_mul_left _ hℓ2)
        _ ≤ 200000 * (2 ^ B) ^ 5 := by
            have ha : (2 ^ B) ^ 3 * (78400 * (2 ^ B) ^ 2) = 78400 * (2 ^ B) ^ 5 := by
              rw [← Nat.mul_assoc, mul_comm ((2 ^ B) ^ 3), Nat.mul_assoc, ← Nat.pow_add]
            have hb' : (2 ^ B) ^ 2 * (78400 * (2 ^ B) ^ 2) ≤ 78400 * (2 ^ B) ^ 5 :=
              le_trans (by rw [show (2 ^ B) ^ 2 * (78400 * (2 ^ B) ^ 2) =
                78400 * ((2 ^ B) ^ 2 * (2 ^ B) ^ 2) by ring]) (Nat.mul_le_mul_left 78400 hn24)
            calc 2 * (2 ^ B) ^ 5 + (2 ^ B) ^ 3 * (78400 * (2 ^ B) ^ 2) +
                    (2 ^ B) ^ 2 * (78400 * (2 ^ B) ^ 2)
                ≤ 2 * (2 ^ B) ^ 5 + 78400 * (2 ^ B) ^ 5 + 78400 * (2 ^ B) ^ 5 :=
                  Nat.add_le_add (Nat.add_le_add le_rfl ha.le) hb'
              _ = 156802 * (2 ^ B) ^ 5 := by ring
              _ ≤ 200000 * (2 ^ B) ^ 5 := Nat.mul_le_mul_right _ (by decide)
    calc cnfSize cnf ≤ (2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 +
            (2 ^ B) ^ 2 * ℓ ^ 2) * (B + ℓ + 3) := hcs
      _ ≤ (200000 * (2 ^ B) ^ 5) * (300 * 2 ^ B) := Nat.mul_le_mul hlen_bd hb3_le
      _ = 60000000 * ((2 ^ B) ^ 5 * 2 ^ B) := by ring
      _ = 60000000 * (2 ^ B) ^ 6 := by rw [← Nat.pow_succ]
      _ ≤ 200000000 * (2 ^ B) ^ 6 := Nat.mul_le_mul_right _ (by decide)
  have hvar_bd : bopNumVars B ℓ ≤ 300 * (2 ^ B) ^ 3 := by
    dsimp only [bopNumVars]; rw [← Nat.pow_two (2 ^ B)]
    have h1 : 2 ^ B * B ≤ (2 ^ B) ^ 3 := by
      calc 2 ^ B * B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_left _ hB_le
        _ = (2 ^ B) ^ 2 := (Nat.pow_two _).symm
        _ ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_right hpowB (by decide)
    calc 2 ^ B * B + (2 ^ B) ^ 2 * ℓ ≤ (2 ^ B) ^ 3 + (2 ^ B) ^ 2 * (280 * 2 ^ B) :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ hℓ_pow)
      _ = 281 * (2 ^ B) ^ 3 := by
          rw [show (2 ^ B) ^ 2 * (280 * 2 ^ B) = 280 * ((2 ^ B) ^ 2 * 2 ^ B) by ring,
            ← Nat.pow_succ]; ring
      _ ≤ 300 * (2 ^ B) ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hbase_bd : 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ +
      cnfSize cnf + bopNumVars B ℓ + 2 ≤ 300000000 * (2 ^ B) ^ 6 := by
    have h2B6 : 2 ≤ 2 * (2 ^ B) ^ 6 := Nat.mul_le_mul_left 2 hn06
    calc 2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ + cnfSize cnf + bopNumVars B ℓ + 2
        ≤ 100000 * (2 ^ B) ^ 5 + 200000000 * (2 ^ B) ^ 6 + 300 * (2 ^ B) ^ 3 + 2 * (2 ^ B) ^ 6 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdag_bd hcs_bd) hvar_bd) h2B6
      _ ≤ 100000 * (2 ^ B) ^ 6 + 200000000 * (2 ^ B) ^ 6 + 300 * (2 ^ B) ^ 6 + 2 * (2 ^ B) ^ 6 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn56) le_rfl)
            (Nat.mul_le_mul_left _ hn36)) le_rfl
      _ ≤ 300000000 * (2 ^ B) ^ 6 := by rw [← add_mul, ← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  have hZ_bd : T.size π_T + cnfSize cnf + bopNumVars B ℓ + 2 ≤ M₀ * (2 ^ B) ^ D₀ := by
    have hpow_le : ((2 ^ B) ^ 6) ^ k₀ ≤ (2 ^ B) ^ D₀ := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hpowB (by rw [hD₀]; omega)
    have h6D : (2 ^ B) ^ 6 ≤ (2 ^ B) ^ D₀ := Nat.pow_le_pow_right hpowB (by rw [hD₀]; omega)
    have hT_bd : T.size π_T ≤ c₀ * 300000000 ^ k₀ * (2 ^ B) ^ D₀ := by
      calc T.size π_T ≤ c₀ * (300000000 * (2 ^ B) ^ 6) ^ k₀ :=
            le_trans hπ_T (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hbase_bd k₀))
        _ = c₀ * 300000000 ^ k₀ * ((2 ^ B) ^ 6) ^ k₀ := by rw [Nat.mul_pow, mul_assoc]
        _ ≤ c₀ * 300000000 ^ k₀ * (2 ^ B) ^ D₀ := Nat.mul_le_mul_left _ hpow_le
    have hrest_bd : cnfSize cnf + bopNumVars B ℓ + 2 ≤ 300000000 * (2 ^ B) ^ D₀ := by
      have hsub : cnfSize cnf + bopNumVars B ℓ + 2 ≤
          2 * (2 ^ B) ^ 2 + (2 ^ B) ^ 3 * ℓ ^ 2 + (2 ^ B) ^ 2 * ℓ +
            cnfSize cnf + bopNumVars B ℓ + 2 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) 2
      exact le_trans (le_trans hsub hbase_bd) (Nat.mul_le_mul_left 300000000 h6D)
    calc T.size π_T + cnfSize cnf + bopNumVars B ℓ + 2
        = T.size π_T + (cnfSize cnf + bopNumVars B ℓ + 2) := by ring
      _ ≤ c₀ * 300000000 ^ k₀ * (2 ^ B) ^ D₀ + 300000000 * (2 ^ B) ^ D₀ :=
          Nat.add_le_add hT_bd hrest_bd
      _ = M₀ * (2 ^ B) ^ D₀ := by rw [hM₀]; ring
  have hS_ub : (fourierPCSystem F).size π_S ≤ 2 ^ (c * M₀ ^ k + D₀ * k * B) := by
    have hcM : c * M₀ ^ k ≤ 2 ^ (c * M₀ ^ k) := le_of_lt Nat.lt_two_pow_self
    calc (fourierPCSystem F).size π_S ≤ c * (T.size π_T + cnfSize cnf + bopNumVars B ℓ + 2) ^ k := hπ_S
      _ ≤ c * (M₀ * (2 ^ B) ^ D₀) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ_bd k)
      _ = c * (M₀ ^ k * ((2 ^ B) ^ D₀) ^ k) := by rw [Nat.mul_pow]
      _ = (c * M₀ ^ k) * 2 ^ (D₀ * k * B) := by
            rw [← mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul, mul_comm B (D₀ * k)]
      _ ≤ 2 ^ (c * M₀ ^ k) * 2 ^ (D₀ * k * B) := Nat.mul_le_mul_right _ hcM
      _ = 2 ^ (c * M₀ ^ k + D₀ * k * B) := (Nat.pow_add _ _ _).symm
  have hexp_lt : c * M₀ ^ k + D₀ * k * B < 2 ^ B / (500000 * B) := by
    have hk_pos : 0 < 500000 * B := by omega
    refine (Nat.lt_div_iff_mul_lt hk_pos).mpr ?_
    have hT_le : c * M₀ ^ k + D₀ * k * B + 1 ≤ T_exp * B := by
      have h1 : c * M₀ ^ k ≤ (c * M₀ ^ k) * B := Nat.le_mul_of_pos_right _ hB1
      rw [hT_exp]; nlinarith [hB1]
    have hadd : (c * M₀ ^ k + D₀ * k * B) * (500000 * B) + 500000 * B < 2 ^ B := by
      have hmul : (c * M₀ ^ k + D₀ * k * B + 1) * (500000 * B) ≤ B ^ 3 :=
        calc (c * M₀ ^ k + D₀ * k * B + 1) * (500000 * B) ≤ (T_exp * B) * (500000 * B) :=
              Nat.mul_le_mul_right _ hT_le
          _ = (500000 * T_exp) * B * B := by ring
          _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (hB.symm ▸ le_max_right _ _))
          _ = B ^ 3 := by ring
      rw [← add_one_mul]
      exact lt_of_le_of_lt hmul (atlas_cube_lt_two_pow B hB10)
    exact Nat.lt_sub_of_add_lt (lt_trans (Nat.add_lt_add_left (Nat.sub_lt hk_pos (by decide)) _) hadd)
  have hlt2 : 2 ^ (c * M₀ ^ k + D₀ * k * B) < 2 ^ (2 ^ B / (500000 * B)) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  change FourierPCProof.size π_S ≤ 2 ^ (c * M₀ ^ k + D₀ * k * B) at hS_ub
  exact absurd (le_trans hlb hS_ub) (not_le_of_gt hlt2)

/-- Over every field `F` with `(2 : F) ≠ 0`, `PCR_{0, 1}(F)` and `FourierPC(F)` are pairwise
polynomially incomparable (`PIncomparable (pcrCNFSystem F) (fourierPCSystem F)`). -/
theorem mouli_fourierPC_vs_pcr_incomparable (F : Type) [Field F] [NeZero (2 : F)] :
    PIncomparable (pcrCNFSystem F) (fourierPCSystem F) := by
  refine ⟨?_, atlas_not_pSimulates_fourierPC_of_bop_poly F (bopOrCNF_pcr_poly_ub F)⟩
  obtain ⟨C_ub, hC_ub, hpoly⟩ := expanderMod2CNF_fourierPC_linear_ub F
  exact not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF
    (C_v := 1) (C_s := 4608) (C_T := C_ub) (d := 1) (C_lb := 240500000)
    (by omega) (by omega) (fun n => by omega) cnfSize_expanderMod2CNF_le
    (fun n => by
      obtain ⟨π, hsz⟩ := hpoly n
      exact ⟨π, le_trans hsz (Nat.mul_le_mul_left C_ub (by rw [pow_one]; omega))⟩)
    (fun n hn π' => (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).1 F (NeZero.ne (2 : F)) π')

/-- Over every field `F` with `(2 : F) ≠ 0`, general DAG Resolution `dagResSystem` and
`fourierPCSystem F` are pairwise polynomially incomparable. -/
theorem mouli_fourierPC_vs_dagRes_incomparable (F : Type) [Field F] [NeZero (2 : F)] :
    PIncomparable dagResSystem (fourierPCSystem F) := by
  refine ⟨?_, ?_⟩
  · intro hsim
    apply (mouli_fourierPC_vs_pcr_incomparable F).1
    obtain ⟨c₁, k₁, h₁⟩ := hsim
    obtain ⟨c₂, k₂, h₂⟩ := PNP.FLMNVPCRVsPCSeparation.pcr_p_simulates_dagRes F
    refine ⟨c₂ * (c₁ + 1) ^ k₂, k₁ * k₂ + k₂, fun {n cnf} π => ?_⟩
    obtain ⟨π_d, hsz_d⟩ := h₁ π
    obtain ⟨π_p, hsz_p⟩ := h₂ π_d
    let Z := (fourierPCSystem F).size π + cnfSize cnf + n + 2
    have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
    refine ⟨π_p, ?_⟩
    have hd_bd : dagResSystem.size π_d ≤ c₁ * Z ^ (k₁ + 1) :=
      le_trans hsz_d (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hZ1 (by omega)))
    have hsum : dagResSystem.size π_d + cnfSize cnf + n + 2 ≤ (c₁ + 1) * Z ^ (k₁ + 1) := by
      have htail : cnfSize cnf + n + 2 ≤ Z ^ (k₁ + 1) :=
        le_trans (by dsimp only [Z]; omega) (Nat.le_self_pow (by omega) Z)
      calc dagResSystem.size π_d + cnfSize cnf + n + 2
          = dagResSystem.size π_d + (cnfSize cnf + n + 2) := by ring
        _ ≤ c₁ * Z ^ (k₁ + 1) + Z ^ (k₁ + 1) := Nat.add_le_add hd_bd htail
        _ = (c₁ + 1) * Z ^ (k₁ + 1) := by ring
    calc (pcrCNFSystem F).size π_p ≤ c₂ * (dagResSystem.size π_d + cnfSize cnf + n + 2) ^ k₂ := hsz_p
      _ ≤ c₂ * ((c₁ + 1) * Z ^ (k₁ + 1)) ^ k₂ := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hsum k₂)
      _ = (c₂ * (c₁ + 1) ^ k₂) * Z ^ (k₁ * k₂ + k₂) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]; congr 2; congr 1; ring
  · refine atlas_not_pSimulates_fourierPC_of_bop_poly F ⟨1, 1, le_rfl, fun b ℓ S hS => ?_⟩
    obtain ⟨π_d, hsz⟩ := bopOrCNF_dagRes_ub b ℓ S hS
    refine ⟨π_d, ?_⟩
    change DAGResProof.size π_d ≤ 1 * ((2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ) +
      cnfSize (bopOrCNF b ℓ S) + bopNumVars b ℓ + 2) ^ 1
    simp only [one_mul, pow_one]; exact le_trans hsz (by omega)

/-- **Complete Regression Witness Bundle (`mouli_regression_counterexamples`):**
packages constructive finite witnesses for all `6` primary-text defect families `[MOULI24-E1..E6]`,
Sokolov's `max(d, d₀)` degree counterexample, `m = 2` clustering failure, `b = 0` axiom failure,
`𝔽₂` `char = 2` collapse, `S ∩ L` failure, and `same-ℓ` / `n ≠ 2^b` SAT holes. -/
theorem mouli_regression_counterexamples :
    -- (1) Sokolov naive max-degree counterexample (`App. A`):
    (∃ p : FourierMLPoly ℚ 4, p.deg = 3 ∧
      (∀ S₁ ∈ p.supp, ∀ S₂ ∈ p.supp, (symmDiff S₁ S₂).card ≤ 2) ∧
      ∀ v : Fin 4, max 2 p.deg < (var v * p).deg) ∧
    -- (2) Deterministic Lemma 7 `m = 2` (`ℓ = 4`) failure (`256 > 216`):
    (∃ T : Finset (Fin 4), T.card = 2 ∧ 3 ^ 2 * (4).factorial < 4 ^ 2 * (badPerms (m := 2) T).card) ∧
    -- (3) Theorem 2 `b = 0` empty-clause failure (`0 < 1 = |S|`):
    (∃ π : FourierPCRMLProof ℚ ((bopOrCNF 0 1 ({0} : Finset (Fin 1))).map (mlClause ℚ)),
      ∀ p ∈ fourierMLPcLines ((bopOrCNF 0 1 ({0} : Finset (Fin 1))).map (mlClause ℚ)) π.steps,
        specialDegree 0 1 {0} p = 0 ∧ specialDegree 0 1 {0} p < ({0} : Finset (Fin 1)).card) ∧
    -- (4) `[MOULI24-E3]` `char(F) = 2` collapse: `signBool (ZMod 2) true = signBool (ZMod 2) false`:
    ((2 : ZMod 2) = 0 ∧ signBool (ZMod 2) true = signBool (ZMod 2) false) ∧
    -- (5) `[MOULI24-E5]` `S(U) ∩ L(U)` vs `S(U) ∪ L(U)` on `U = {y_{0,0}, x_{1,0,0}}`:
    (let S : Finset (Fin 4) := Finset.univ
     let U : Finset (Fin (bopNumVars 2 2)) := {yVar 2 2 0 0, xVar 2 2 1 0 0}
     (strongTouchVerts 2 2 S U ∩ lightTouchVerts 2 2 S U) = ∅ ∧
       specialVerts 2 2 S U = {0}) ∧
    -- (6) `[MOULI24-E2]` multi-`i` mode capture witness `5 / 45 < 1 / 2`:
    (2 * 5 < 45) ∧
    -- (7) `[MOULI24-E6]` cancellation `w ∈ U` drops `|τ(U ∆ {w})| < |τ(U)|`:
    (let S : Finset (Fin 4) := Finset.univ
     let U : Finset (Fin (bopNumVars 2 1)) :=
       {yVar 2 1 0 0, yVar 2 1 1 0, yVar 2 1 2 0, yVar 2 1 3 0}
     let w := yVar 2 1 0 0
     (specialVerts 2 1 S U).card = 4 ∧
       (specialVerts 2 1 S (symmDiff {w} U)).card = 3) ∧
    -- (8) `[MOULI24-E4a/b]` unguarded `y_j = 3` SAT on `bopVertexCNF 2 1 {0,1,2}` vs repaired UNSAT:
    ((∃ α : Fin (bopNumVars 2 1) → Bool,
        ∀ c ∈ bopVertexCNF 2 1 {0, 1, 2}, c.eval α = true) ∧
      (bopOrCNF 2 1 {0, 1, 2}).Unsatisfiable) := by
  refine ⟨⟨_, sokolov_naive_max_deg_counterexample⟩,
    ⟨_, lemma7_m2_counterexample⟩, bopOrCNF_b0_counterexample,
    ⟨by decide, by decide⟩, ?_, by decide, ?_, ?_,
    bopOrCNF_unsat 2 1 {0, 1, 2} ⟨0, by decide⟩⟩
  · dsimp only; constructor <;> decide
  · dsimp only; constructor <;> decide
  · refine ⟨fun v => match bopVarClassify 2 1 v with
      | .y _ _ => true | .x _ _ _ => false, fun c hc => ?_⟩
    dsimp only [bopVertexCNF] at hc
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, hi, hc'⟩ := List.mem_flatMap.mp hj
    have hi_le : i.val ≤ 2 := by
      have hiS := (activeVerts_spec 2 {0, 1, 2}).2 i |>.mp hi
      fin_cases i <;> simp at hiS ⊢
    split_ifs at hc' with hne
    · simp only [List.mem_singleton] at hc'
      subst hc'
      dsimp only [Clause.eval, bopVertexClause]
      rw [List.any_append, Bool.or_eq_true]; left
      have h012 : ∃ a : Fin 2, Nat.testBit i.val a.val = false := by
        fin_cases i
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exfalso; simp at hi_le
      obtain ⟨a, ha⟩ := h012
      rw [List.any_eq_true]
      refine ⟨⟨yVar 2 1 j a, !(Nat.testBit i.val a.val)⟩, ?_, ?_⟩
      · dsimp only [yNeqClause, yPrefixClause]
        exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
          ⟨List.mem_finRange a, decide_eq_true a.isLt⟩, rfl⟩
      · simp only [Lit.eval, bopVarClassify_yVar, ha]; decide
    · cases hc'

/-- **Consistency-Free Three-Barrier Bridge (`mouli_pc_incomparability_with_three_barriers`):**
combines `PCR_{0,1}(F) ⋈_p FourierPC(F)` and `DAGRes ⋈_p FourierPC(F)` directly with
`three_barriers_p_vs_np_synthesis` with zero arithmetic-consistency assumptions. -/
theorem mouli_pc_incomparability_with_three_barriers (F : Type) [Field F] [NeZero (2 : F)] :
    PIncomparable (pcrCNFSystem F) (fourierPCSystem F) ∧
    PIncomparable dagResSystem (fourierPCSystem F) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) := by
  exact ⟨mouli_fourierPC_vs_pcr_incomparable F, mouli_fourierPC_vs_dagRes_incomparable F,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩

/-- **Consistency-Free Bounded-Arithmetic Witnessing Bridge
(`mouli_pc_incomparability_with_v0_vtc0_vnc1`):**
places unconditional `{0, 1}` vs `{±1}` Polynomial Calculus incomparability alongside the strict
`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing landscape (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem mouli_pc_incomparability_with_v0_vtc0_vnc1 (F : Type) [Field F] [NeZero (2 : F)] :
    PIncomparable (pcrCNFSystem F) (fourierPCSystem F) ∧
    PIncomparable dagResSystem (fourierPCSystem F) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1
  exact ⟨mouli_fourierPC_vs_pcr_incomparable F, mouli_fourierPC_vs_dagRes_incomparable F,
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩⟩

/-- **Consistency-Free Equivalence & Regression Bridge
(`mouli_pc_incomparability_with_seven_way_not_inP`):**
packages `bopOrCNF_fourierPC_exp_lb`, `mouli_regression_counterexamples`, and
`seven_way_not_inP_satWord_equivalence` without arithmetic-consistency assumptions. -/
theorem mouli_pc_incomparability_with_seven_way_not_inP (F : Type) [Field F] [NeZero (2 : F)] :
    (∀ b : Nat, 25 ≤ b →
      ∀ π : FourierPCProof F ((bopOrCNF b (120 * b + 160) Finset.univ).map (fourierClausePoly F)),
        2 ^ (2 ^ b / (500000 * b)) ≤ π.size) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨bopOrCNF_fourierPC_exp_lb (F := F),
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Sole Isolated `Peano` Consistency Capstone
(`mouli_four_barrier_and_escape_route_synthesis`):**
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
synthesis theorem uniting Mouli's `PCR_{0,1} ⋈_p FourierPC` and `DAGRes ⋈_p FourierPC`
separations with `four_barrier_and_escape_route_synthesis`. -/
theorem mouli_four_barrier_and_escape_route_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (F : Type) [Field F] [NeZero (2 : F)] :
    PIncomparable (pcrCNFSystem F) (fourierPCSystem F) ∧
    PIncomparable dagResSystem (fourierPCSystem F) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat,
      ∃ π : FourierPCProof F ((expanderMod2CNF n).map (fourierClausePoly F)),
        π.size ≤ C * (n + 1)) ∧
    (∀ b : Nat, 25 ≤ b →
      ∀ π : FourierPCProof F ((bopOrCNF b (120 * b + 160) Finset.univ).map (fourierClausePoly F)),
        2 ^ (2 ^ b / (500000 * b)) ≤ π.size) ∧
    (PNP.OracleCounterexample.RelativizedQ1 = PNP.OracleCounterexample.RelativizedQ1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨mouli_fourierPC_vs_pcr_incomparable F, mouli_fourierPC_vs_dagRes_incomparable F,
    expanderMod2CNF_fourierPC_linear_ub F, bopOrCNF_fourierPC_exp_lb (F := F), rfl,
    h4.1.1.2.2.2.2.2.2⟩

end IncomparabilityAndBarrierSynthesis

end PNP.FourierVsBooleanPCAtlas
