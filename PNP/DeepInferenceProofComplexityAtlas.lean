/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeepInferenceCalculusOfStructuresCore
import PNP.BruscoliGuglielmiSKSEquivFrege
import PNP.JerabekCutFreeKSQuasiPolySim
import PNP.MonotoneVsNonMonotoneProofsAtlas
import PNP.AC0FregePHPLowerBound
import PNP.StatmanOrevkovNonelementarySpeedup

/-!
# Deep Inference Proof Complexity Atlas: Cut-Free `KS⁺`, `SKS`, Frege, Cut-Free `LK`, and `FOLK`

This module completes the propositional deep-inference proof complexity hierarchy by proving the
unconditional exponential separation between cut-free DAG Gentzen sequent calculus (`cutFreeLK`)
and Jeřábek's cut-free analytic deep-inference system `KS⁺ = KS + ac↑`, and synthesizing all four
cut-elimination regimes in a single unified atlas theorem.

## Main Results

1. **Cut-Free DAG Gentzen `LK` Exponential Lower Bound on `PHP_n`
   (`cutFreeLK_php_exponential_lower_bound`, `cutFreeLK_php_super_quasipoly_lower_bound`):**
   Every cut-free DAG `LK` proof `π` of the monotone pigeonhole sequent
   `(phpMonotoneSequent n).toClassical` satisfies a backward-closed subformula invariant
   (`isPHPSequentBool ((n + 1) * n)`), allowing a single-pass forward compilation of `π` into a
   depth-`1` pure `AC⁰`-Frege refutation of `phpCNF n` of quadratic symbol size
   `≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2`. Composing with the unconditional `AC⁰`-Frege
   lower bound (`ac0_frege_php_exponential_lower_bound 1`) yields:
   - Explicit exponential lower bound `2 ^ ⌊n ^ (1 / 125)⌋ ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2`
     for all `n ≥ 4 ^ 125`;
   - Super-polynomial and super-quasipolynomial lower bounds beating every `(n + 2) ^ (c * log₂(n + 2) + c)`.

2. **Unconditional Exponential Separation `cutFreeLK ⊊_{qp} KS⁺`
   (`cutFreeLK_exp_separated_from_cutFreeKSPlus`):**
   Contrasts `php_ksPlus_quasipoly_proof` (explicit quasipolynomial cut-free `KS⁺` proofs of `PHP_n`)
   against `cutFreeLK_php_exponential_lower_bound` and `cutFreeLK_php_super_quasipoly_lower_bound`:
   deep inference enables quasipolynomial cut-free proofs of `PHP_n` where shallow cut-free Gentzen
   `LK` (even as a DAG) requires exponential size `2 ^ Ω(n ^ (1 / 125))`.

3. **Unified Four-Regime Proof Complexity Atlas (`deep_inference_proof_complexity_atlas`):**
   Packages in one unconditional theorem:
   - Core soundness, completeness, and atomic-cut deferral for `KS`/`KS⁺`/`SKS`;
   - Bruscoli–Guglielmi polynomial equivalence `SKS ≡_p Frege` (`DAGFrege`, `TreeFrege`, `LK`);
   - Jeřábek quasipolynomial cut-elimination `SKS ≤_{qp} KS⁺`, `DAGFrege ≤_{qp} KS⁺`, `LK ≤_{qp} KS⁺`;
   - The four-regime cut-elimination spectrum:
     1. Cut-free deep inference `KS⁺` vs. full `SKS`/Frege (`quasipolynomial`),
     2. Monotone `MLK`/`MEF` vs. classical `LK`/`EF` (`quasipolynomial` / `polynomial`, AGP),
     3. Cut-free DAG Gentzen `LK` vs. `LK` / `KS⁺` (`exponential` `2 ^ Ω(n ^ (1 / 125))` on `PHP_n`),
     4. First-order cut-free `FOLK` vs. `FOLK` with cut (`nonelementary` `Ω(tower n)`, Statman–Orevkov).
-/

set_option linter.unusedSimpArgs false

namespace PNP.DeepInferenceProofComplexityAtlas

open PNP.DeepInference
open PNP.BruscoliGuglielmi
open PNP.JerabekCutFreeKS
open PNP.MonotoneSequentMLK
open PNP.MonotoneVsNonMonotoneProofsAtlas
open PNP.FregeTreeAndDepth
open PNP.PigeonholeTreeResolution
  (phpVar phpTotalityClause phpInjectivityClause phpCNF
   phpTotalityClause_mem_phpCNF phpInjectivityClause_mem_phpCNF)
open PNP.AC02FregeWRPBarrier
  (AC02Formula litToAC02 clauseToAC02)
open PNP.ParisWilkieAC0FregeIndependence
  (AC0Sequent AC0FregeStep AC0FregeDerivation AC0FregeRefutation AC0FregeBuilder
   ac0FregeRun ac0FregeGet ac0FregeRun_mono_get listSubsetBool listSubsetBool_eq_true_iff)
open PNP.AC0FregePHPLowerBound
  (natRoot natRoot_ge_of_pow_le ac0_frege_php_exp_lower_bound_of_pow
   ac0_frege_php_exponential_lower_bound ac0_frege_php_superpoly_lower_bound)
open PNP.HerbrandAndCutFreeLKCore (FOLKProof)
open PNP.StatmanOrevkovNonelementarySpeedup
  (tower iterTower orevkovAxioms towerGoal orevkovCutProof
   statman_orevkov_nonelementary_speedup cut_elimination_three_regime_panorama)

/-! ## Section 1: Cut-Free DAG `LK` Subformula Compilation to Depth-1 `AC⁰`-Frege -/

/-- Decidable check that a single `LKStep` is not a `.cut` rule. -/
def lkStepIsCutFree : LKStep → Bool
  | .cut _ _ _ _ _ => false
  | _ => true

/-- Decidable check that an `LKProof` is cut-free (contains zero `.cut` steps). -/
def lkProofIsCutFree {S : ClassicalSequent} (π : LKProof S) : Bool :=
  π.steps.all lkStepIsCutFree

/-- Decidable check that a `ClassicalForm` is built solely from `.bot`, `.var v` (`v < N`),
and binary disjunction `.or`. -/
def isOrOfVarsBool (N : Nat) : ClassicalForm → Bool
  | .bot => true
  | .var v => decide (v < N)
  | .or φ ψ => isOrOfVarsBool N φ && isOrOfVarsBool N ψ
  | _ => false

/-- Decidable check that a `ClassicalForm` is either a single variable `.var v` (`v < N`)
or a binary conjunction `.and (.var v₁) (.var v₂)` (`v₁, v₂ < N`). -/
def isAndOfVarsBool (N : Nat) : ClassicalForm → Bool
  | .var v => decide (v < N)
  | .and (.var v₁) (.var v₂) => decide (v₁ < N) && decide (v₂ < N)
  | _ => false

/-- Subformula invariant satisfied by every reachable line of a cut-free `LK` proof of
`(phpMonotoneSequent n).toClassical`: LHS formulas are pure disjunctions of variables `< N`,
and RHS formulas are single variables or binary conjunctions of variables `< N`. -/
def isPHPSequentBool (N : Nat) (Q : ClassicalSequent) : Bool :=
  Q.lhs.all (isOrOfVarsBool N) && Q.rhs.all (isAndOfVarsBool N)

/-- Flatten an `isOrOfVarsBool N` formula into the list of `AC02Formula.var` leaves it disjoins. -/
def orVars (N : Nat) : ClassicalForm → List (AC02Formula N)
  | .bot => []
  | .var v => if h : v < N then [.var ⟨v, h⟩] else []
  | .or φ ψ => orVars N φ ++ orVars N ψ
  | _ => []

/-- Compile a LHS `isOrOfVarsBool N` formula into a depth-`1` `AC02Formula.orList` of variables. -/
def compL (N : Nat) (φ : ClassicalForm) : AC02Formula N :=
  .orList (orVars N φ)

/-- Compile a RHS `isAndOfVarsBool N` formula into a depth-`≤ 1` `AC02Formula N`. -/
def compR (N : Nat) : ClassicalForm → AC02Formula N
  | .var v => if h : v < N then .var ⟨v, h⟩ else .const false
  | .and (.var v₁) (.var v₂) =>
      if h₁ : v₁ < N then
        if h₂ : v₂ < N then .andList [.var ⟨v₁, h₁⟩, .var ⟨v₂, h₂⟩] else .const false
      else .const false
  | _ => .const false

/-- Compile a `ClassicalSequent` satisfying `isPHPSequentBool N` into a depth-`≤ 1` `AC0Sequent N`. -/
def compSeq (N : Nat) (Q : ClassicalSequent) : AC0Sequent N where
  lhs := Q.lhs.map (compL N)
  rhs := Q.rhs.map (compR N)

private theorem ac02_maxDepth_le_of_all {N d : Nat} :
    ∀ (fs : List (AC02Formula N)), (∀ f ∈ fs, f.depth ≤ d) →
      AC02Formula.depth.maxDepth fs ≤ d
  | [], _ => Nat.zero_le d
  | f :: fs, h =>
      Nat.max_le.mpr ⟨h f List.mem_cons_self,
        ac02_maxDepth_le_of_all fs (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

private theorem ac02_allNoXor_eq_all {N : Nat} :
    ∀ (fs : List (AC02Formula N)),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by
      dsimp only [AC02Formula.hasNoXor.allNoXor, List.all_cons]
      rw [ac02_allNoXor_eq_all fs]

private theorem ac02_sumSize_append {N : Nat} :
    ∀ (xs ys : List (AC02Formula N)),
      AC02Formula.size.sumSize (xs ++ ys) =
        AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, ys => by
      simp only [List.cons_append, AC02Formula.size.sumSize, ac02_sumSize_append xs ys, Nat.add_assoc]

private theorem orVars_mem_isVar {N : Nat} :
    ∀ (φ : ClassicalForm) (x : AC02Formula N), x ∈ orVars N φ → ∃ i : Fin N, x = .var i
  | .bot, _, h => by simp [orVars] at h
  | .top, _, h => by simp [orVars] at h
  | .neg _, _, h => by simp [orVars] at h
  | .and _ _, _, h => by simp [orVars] at h
  | .var v, x, h => by
      dsimp only [orVars] at h
      split at h
      · exact ⟨⟨v, _⟩, List.mem_singleton.mp h⟩
      · cases h
  | .or φ ψ, x, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact orVars_mem_isVar φ x h1
      · exact orVars_mem_isVar ψ x h2

private theorem orVars_length_le {N : Nat} : ∀ φ : ClassicalForm, (orVars N φ).length ≤ φ.size
  | .bot | .top | .neg _ | .and _ _ => by simp [orVars, ClassicalForm.size]
  | .var v => by dsimp only [orVars, ClassicalForm.size]; split <;> simp
  | .or φ ψ => by
      have h1 := orVars_length_le (N := N) φ
      have h2 := orVars_length_le (N := N) ψ
      simp only [orVars, List.length_append, ClassicalForm.size]; omega

private theorem orVars_sumSize_eq {N : Nat} (φ : ClassicalForm) :
    AC02Formula.size.sumSize (orVars N φ) = (orVars N φ).length := by
  have hgen : ∀ (xs : List (AC02Formula N)), (∀ x ∈ xs, ∃ i, x = .var i) →
      AC02Formula.size.sumSize xs = xs.length := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        obtain ⟨i, rfl⟩ := hxs x List.mem_cons_self
        simp only [AC02Formula.size.sumSize, AC02Formula.size, List.length_cons,
          ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]; omega
  exact hgen (orVars N φ) (orVars_mem_isVar φ)

private theorem compL_depth_le (N : Nat) (φ : ClassicalForm) : (compL N φ).depth ≤ 1 := by
  dsimp only [compL, AC02Formula.depth]
  have h0 : AC02Formula.depth.maxDepth (orVars N φ) ≤ 0 :=
    ac02_maxDepth_le_of_all _ fun x hx => by obtain ⟨i, rfl⟩ := orVars_mem_isVar φ x hx; exact Nat.le_refl 0
  omega

private theorem compL_hasNoXor (N : Nat) (φ : ClassicalForm) : (compL N φ).hasNoXor = true := by
  dsimp only [compL, AC02Formula.hasNoXor]
  rw [ac02_allNoXor_eq_all, List.all_eq_true]
  intro x hx; obtain ⟨i, rfl⟩ := orVars_mem_isVar φ x hx; rfl

private theorem compL_size_le (N : Nat) (φ : ClassicalForm) : (compL N φ).size ≤ 2 * φ.size := by
  dsimp only [compL, AC02Formula.size]
  rw [orVars_sumSize_eq]
  have hlen := orVars_length_le (N := N) φ
  have hpos : 1 ≤ φ.size := by cases φ <;> simp [ClassicalForm.size]
  omega

private theorem compR_depth_le (N : Nat) : ∀ ψ : ClassicalForm, (compR N ψ).depth ≤ 1
  | .var v => by dsimp only [compR]; split <;> simp [AC02Formula.depth]
  | .and (.var v₁) (.var v₂) => by
      dsimp only [compR]; split
      · split <;> simp [AC02Formula.depth, AC02Formula.depth.maxDepth]
      · simp [AC02Formula.depth]
  | .bot | .top | .neg _ | .or _ _
  | .and .bot _ | .and .top _ | .and (.neg _) _ | .and (.and _ _) _ | .and (.or _ _) _
  | .and (.var _) .bot | .and (.var _) .top | .and (.var _) (.neg _)
  | .and (.var _) (.and _ _) | .and (.var _) (.or _ _) => by simp [compR, AC02Formula.depth]

private theorem compR_hasNoXor (N : Nat) : ∀ ψ : ClassicalForm, (compR N ψ).hasNoXor = true
  | .var v => by dsimp only [compR]; split <;> rfl
  | .and (.var v₁) (.var v₂) => by
      dsimp only [compR]; split
      · split <;> rfl
      · rfl
  | .bot | .top | .neg _ | .or _ _
  | .and .bot _ | .and .top _ | .and (.neg _) _ | .and (.and _ _) _ | .and (.or _ _) _
  | .and (.var _) .bot | .and (.var _) .top | .and (.var _) (.neg _)
  | .and (.var _) (.and _ _) | .and (.var _) (.or _ _) => rfl

private theorem compR_size_le (N : Nat) : ∀ ψ : ClassicalForm, (compR N ψ).size ≤ 2 * ψ.size
  | .var v => by dsimp only [compR, ClassicalForm.size]; split <;> simp [AC02Formula.size]
  | .and (.var v₁) (.var v₂) => by
      dsimp only [compR, ClassicalForm.size]; split
      · split <;> simp [AC02Formula.size, AC02Formula.size.sumSize]
      · simp [AC02Formula.size]
  | .bot | .top | .neg _ | .or _ _
  | .and .bot _ | .and .top _ | .and (.neg _) _ | .and (.and _ _) _ | .and (.or _ _) _
  | .and (.var _) .bot | .and (.var _) .top | .and (.var _) (.neg _)
  | .and (.var _) (.and _ _) | .and (.var _) (.or _ _) => by
      simp [compR, AC02Formula.size, ClassicalForm.size]; try omega

private theorem sumSize_map_compL_le (N : Nat) :
    ∀ Γ : List ClassicalForm,
      AC02Formula.size.sumSize (Γ.map (compL N)) ≤ 2 * ClassicalForm.listSize Γ
  | [] => Nat.zero_le _
  | φ :: Γ => by
      have h1 := compL_size_le N φ
      have h2 := sumSize_map_compL_le N Γ
      simp only [List.map_cons, AC02Formula.size.sumSize, ClassicalForm.listSize]; omega

private theorem sumSize_map_compR_le (N : Nat) :
    ∀ Δ : List ClassicalForm,
      AC02Formula.size.sumSize (Δ.map (compR N)) ≤ 2 * ClassicalForm.listSize Δ
  | [] => Nat.zero_le _
  | ψ :: Δ => by
      have h1 := compR_size_le N ψ
      have h2 := sumSize_map_compR_le N Δ
      simp only [List.map_cons, AC02Formula.size.sumSize, ClassicalForm.listSize]; omega

private theorem compSeq_depth_le (N : Nat) (Q : ClassicalSequent) : (compSeq N Q).depth ≤ 1 := by
  dsimp only [compSeq, AC0Sequent.depth]
  refine Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ fun f hf => ?_, ac02_maxDepth_le_of_all _ fun f hf => ?_⟩
  · obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact compL_depth_le N φ
  · obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compR_depth_le N ψ

private theorem compSeq_size_le (N : Nat) (Q : ClassicalSequent) : (compSeq N Q).size ≤ 2 * Q.size := by
  dsimp only [compSeq, AC0Sequent.size, ClassicalSequent.size]
  have h1 := sumSize_map_compL_le N Q.lhs
  have h2 := sumSize_map_compR_le N Q.rhs
  omega

private theorem map_compL_allNoXor (N : Nat) (Γ : List ClassicalForm) :
    (Γ.map (compL N)).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]; intro f hf; obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hf; exact compL_hasNoXor N φ

private theorem map_compR_allNoXor (N : Nat) (Δ : List ClassicalForm) :
    (Δ.map (compR N)).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]; intro f hf; obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compR_hasNoXor N ψ

/-- Helper: given line `k` deriving `⟨.orList fs :: Γ', Δ'⟩` where every `x ∈ fs` is a variable
`.var _`, derive `⟨x :: Γ', Δ'⟩` for each element `x` in the suffix `fs.drop pos`, appending
`5 * (fs.length - pos)` steps of depth `≤ 1`. -/
private theorem emitOrLBranch {N maxSz : Nat} {cnf : PigeonholeTreeResolution.CNF N}
    (fs Γ' Δ' : List (AC02Formula N))
    (hfsVar : ∀ x ∈ fs, ∃ i : Fin N, x = .var i)
    (hΓd : ∀ f ∈ Γ', f.depth ≤ 1) (hΔd : ∀ f ∈ Δ', f.depth ≤ 1)
    (hΓnx : Γ'.all AC02Formula.hasNoXor = true) (hΔnx : Δ'.all AC02Formula.hasNoXor = true)
    (hSz : AC02Formula.size.sumSize fs + AC02Formula.size.sumSize Γ' +
      AC02Formula.size.sumSize Δ' + 4 ≤ maxSz)
    (k : Nat) (pos : Nat) (b : AC0FregeBuilder cnf 1 maxSz)
    (hk : ac0FregeGet (ac0FregeRun [] b.steps) k = some ⟨.orList fs :: Γ', Δ'⟩) :
    ∃ r : AC0FregeBuilder cnf 1 maxSz × List Nat,
      (∃ extra, r.1.steps = b.steps ++ extra ∧ extra.length = 5 * (fs.length - pos)) ∧
      r.2.length = (fs.drop pos).length ∧
      ∀ p ∈ r.2.zip (fs.drop pos),
        ac0FregeGet (ac0FregeRun [] r.1.steps) p.1 = some ⟨p.2 :: Γ', Δ'⟩ := by
  by_cases hlt : pos < fs.length
  · have hfsNx : fs.all AC02Formula.hasNoXor = true := by
      rw [List.all_eq_true]; intro f hf; obtain ⟨i, rfl⟩ := hfsVar f hf; rfl
    have hOrD : (AC02Formula.orList fs).depth ≤ 1 := by
      dsimp only [AC02Formula.depth]
      have h0 : AC02Formula.depth.maxDepth fs ≤ 0 :=
        ac02_maxDepth_le_of_all fs fun f hf => by obtain ⟨i, rfl⟩ := hfsVar f hf; exact Nat.le_refl 0
      omega
    have hOrNx : (AC02Formula.orList fs).hasNoXor = true := by
      dsimp only [AC02Formula.hasNoXor]; rw [ac02_allNoXor_eq_all]; exact hfsNx
    let x := fs[pos]
    have hxMem : x ∈ fs := List.getElem_mem hlt
    obtain ⟨ix, hxEq⟩ := hfsVar x hxMem
    have hxD : x.depth ≤ 1 := by rw [hxEq]; simp [AC02Formula.depth]
    have hxNx : x.hasNoXor = true := by rw [hxEq]; rfl
    have hxSz : x.size = 1 := by rw [hxEq]; rfl
    have hGetD : fs.getD pos (.const false) = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    -- Step 1: ax x -> ⟨[x], [x]⟩
    obtain ⟨⟨b1, i1⟩, hb1, hi1, hg1⟩ := b.push (.ax x) hxNx
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ (fun f hf => by rw [List.mem_singleton.mp hf]; exact hxD),
            ac02_maxDepth_le_of_all _ (fun f hf => by rw [List.mem_singleton.mp hf]; exact hxD)⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    -- Step 2: orR i1 pos fs [x] [] -> ⟨[x], [.orList fs]⟩
    obtain ⟨⟨b2, i2⟩, hb2, hi2, hg2⟩ := b1.push (.orR i1 pos fs [x] [])
      (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg1 ⊢
          simp [hlt, hfsNx, hGetD, hg1, AC0FregeStep.sequent, x])
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ (fun f hf => by rw [List.mem_singleton.mp hf]; exact hxD),
            ac02_maxDepth_le_of_all _ (fun f hf => by rw [List.mem_singleton.mp hf]; exact hOrD)⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    -- Step 3: struct i2 (x :: Γ') (.orList fs :: Δ') -> ⟨x :: Γ', .orList fs :: Δ'⟩
    obtain ⟨⟨b3, i3⟩, hb3, hi3, hg3⟩ := b2.push (.struct i2 (x :: Γ') (.orList fs :: Δ'))
      (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg2 ⊢
          rw [hg2]; simp only [AC0FregeStep.sequent, List.all_cons, hxNx, hOrNx, hΓnx, hΔnx,
            Bool.and_self, Bool.and_true, Bool.and_eq_true, listSubsetBool_eq_true_iff]
          exact ⟨fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self,
            fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h' ; exact hxD; exact hΓd f h'),
            ac02_maxDepth_le_of_all _ (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h' ; exact hOrD; exact hΔd f h')⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    -- Step 4: struct k (.orList fs :: x :: Γ') Δ'
    have hk3 : ac0FregeGet (ac0FregeRun [] b3.steps) k = some ⟨.orList fs :: Γ', Δ'⟩ := by
      have heq : b3.steps = b.steps ++ [.ax x, .orR i1 pos fs [x] [], .struct i2 (x :: Γ') (.orList fs :: Δ')] := by
        rw [hb3, hb2, hb1]; simp [List.append_assoc]
      rw [heq]; exact ac0FregeRun_mono_get _ _ k _ hk
    obtain ⟨⟨b4, i4⟩, hb4, hi4, hg4⟩ := b3.push (.struct k (.orList fs :: x :: Γ') Δ')
      (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hk3 ⊢
          rw [hk3]; simp only [AC0FregeStep.sequent, List.all_cons, hxNx, hOrNx, hΓnx, hΔnx,
            Bool.and_self, Bool.and_true, Bool.and_eq_true, listSubsetBool_eq_true_iff]
          exact ⟨fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'),
            fun _ h => h⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h1
              · exact hOrD
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hxD; exact hΓd f h2),
            ac02_maxDepth_le_of_all _ hΔd⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    -- Step 5: cut i3 i4 (.orList fs) (x :: Γ') Δ' -> ⟨x :: Γ', Δ'⟩
    have hg3' : ac0FregeGet (ac0FregeRun [] b4.steps) i3 = some ⟨x :: Γ', .orList fs :: Δ'⟩ := by
      rw [hb4]; exact ac0FregeRun_mono_get _ _ i3 _ hg3
    obtain ⟨⟨b5, i5⟩, hb5, hi5, hg5⟩ := b4.push (.cut i3 i4 (.orList fs) (x :: Γ') Δ')
      (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg3' hg4 ⊢
          simp [hg3', hg4, AC0FregeStep.sequent])
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
          exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h'; exact hxD; exact hΓd f h'),
            ac02_maxDepth_le_of_all _ hΔd⟩)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have hb5eq : ∃ e5, b5.steps = b.steps ++ e5 ∧ e5.length = 5 := by
      refine ⟨[.ax x, .orR i1 pos fs [x] [], .struct i2 (x :: Γ') (.orList fs :: Δ'),
        .struct k (.orList fs :: x :: Γ') Δ', .cut i3 i4 (.orList fs) (x :: Γ') Δ'], ?_, rfl⟩
      rw [hb5, hb4, hb3, hb2, hb1]; simp [List.append_assoc]
    obtain ⟨e5, he5, he5len⟩ := hb5eq
    have hk5 : ac0FregeGet (ac0FregeRun [] b5.steps) k = some ⟨.orList fs :: Γ', Δ'⟩ := by
      rw [he5]; exact ac0FregeRun_mono_get _ _ k _ hk
    obtain ⟨⟨bRest, idxsRest⟩, ⟨eRest, heRest, heRestLen⟩, hLenRest, hZipRest⟩ :=
      emitOrLBranch fs Γ' Δ' hfsVar hΓd hΔd hΓnx hΔnx hSz k (pos + 1) b5 hk5
    have hDrop : fs.drop pos = x :: fs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
    refine ⟨(bRest, i5 :: idxsRest), ⟨e5 ++ eRest, ?_, ?_⟩, ?_, ?_⟩
    · rw [heRest, he5, List.append_assoc]
    · rw [List.length_append, he5len, heRestLen]; omega
    · rw [hDrop, List.length_cons, List.length_cons, hLenRest]
    · intro p hp
      rw [hDrop, List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [heRest]; exact ac0FregeRun_mono_get _ _ i5 _ hg5
      · exact hZipRest p htail
  · have hDropNil : fs.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨(b, []), ⟨[], (List.append_nil _).symm, by simp; omega⟩, by simp [hDropNil],
      fun p hp => by rw [hDropNil, List.zip_nil_right] at hp; cases hp⟩
termination_by fs.length - pos

/-- Compile one valid cut-free `LKStep` (whose conclusion satisfies `isPHPSequentBool N`) into
depth-`≤ 1` `AC0FregeStep N` lines appended to `b`. -/
private theorem compileCutFreeLKStep {N maxSz : Nat} {cnf : PigeonholeTreeResolution.CNF N}
    (prev : List ClassicalSequent) (idxMap : List (Option Nat))
    (b : AC0FregeBuilder cnf 1 maxSz)
    (hInv : ∀ j < prev.length, ∀ Q, prev[j]? = some Q → isPHPSequentBool N Q = true →
      ∃ k, idxMap[j]? = some (some k) ∧ ac0FregeGet (ac0FregeRun [] b.steps) k = some (compSeq N Q))
    (s : LKStep) (hcf : lkStepIsCutFree s = true) (hval : s.isValid [] prev = true)
    (hphp : isPHPSequentBool N s.sequent = true) (hSz : 4 * s.sequent.size + 4 ≤ maxSz) :
    ∃ r : AC0FregeBuilder cnf 1 maxSz × Nat,
      (∃ extra, r.1.steps = b.steps ++ extra ∧ extra.length ≤ 5 * s.sequent.size + 2) ∧
      ac0FregeGet (ac0FregeRun [] r.1.steps) r.2 = some (compSeq N s.sequent) := by
  cases s with
  | hyp S => simp [LKStep.isValid] at hval
  | cut _ _ _ _ _ => simp [lkStepIsCutFree] at hcf
  | topR => simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
  | andL1 _ _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isOrOfVarsBool] at hphp
  | andL2 _ _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isOrOfVarsBool] at hphp
  | negL _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isOrOfVarsBool] at hphp
  | orR1 _ _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
  | orR2 _ _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
  | negR _ _ _ _ => simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
  | botL =>
      obtain ⟨⟨b1, i1⟩, hb1, _, hg1⟩ := b.push (.orL [] [] [] [])
        (by simp [AC0FregeStep.isValid])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact ⟨(b1, i1), ⟨[.orL [] [] [] []], hb1, by simp [LKStep.sequent, ClassicalSequent.size]⟩, hg1⟩
  | ax φ =>
      cases φ with
      | var v =>
          have hv : v < N := by
            simp only [LKStep.sequent, isPHPSequentBool, List.all_cons, List.all_nil, Bool.and_true,
              isOrOfVarsBool, isAndOfVarsBool, Bool.and_self] at hphp
            exact of_decide_eq_true hphp
          let x : AC02Formula N := .var ⟨v, hv⟩
          obtain ⟨⟨b1, i1⟩, hb1, _, hg1⟩ := b.push (.ax x) rfl
            (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, x])
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, x, AC02Formula.size]
                omega)
          obtain ⟨⟨b2, i2⟩, hb2, _, hg2⟩ := b1.push (.orL [i1] [x] [] [x])
            (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg1 ⊢
                simp [hg1, x, AC0FregeStep.sequent, AC02Formula.hasNoXor])
            (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, x])
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, x, AC02Formula.size]
                omega)
          have hSeqEq : (AC0FregeStep.orL [i1] [x] [] [x]).sequent = compSeq N ⟨[.var v], [.var v]⟩ := by
            simp [AC0FregeStep.sequent, compSeq, compL, compR, orVars, hv, x]
          refine ⟨(b2, i2), ⟨[.ax x, .orL [i1] [x] [] [x]], ?_, ?_⟩, ?_⟩
          · rw [hb2, hb1, List.append_assoc]; rfl
          · simp [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]
          · simpa [LKStep.sequent, hSeqEq] using hg2
      | bot | top | neg _ | and _ _ | or _ _ =>
          simp [LKStep.sequent, isPHPSequentBool, isOrOfVarsBool, isAndOfVarsBool] at hphp
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hval
      cases hi : prev[i]? with
      | none => rw [hi] at hval; cases hval
      | some Q =>
          rw [hi, Bool.and_eq_true] at hval
          have hsubL := (listSubset_eq_true_iff Q.lhs Γ').mp hval.1
          have hsubR := (listSubset_eq_true_iff Q.rhs Δ').mp hval.2
          simp only [LKStep.sequent, isPHPSequentBool, Bool.and_eq_true, List.all_eq_true] at hphp
          have hQphp : isPHPSequentBool N Q = true := by
            simp only [isPHPSequentBool, Bool.and_eq_true, List.all_eq_true]
            exact ⟨fun φ hφ => hphp.1 φ (hsubL φ hφ), fun ψ hψ => hphp.2 ψ (hsubR ψ hψ)⟩
          have hilt : i < prev.length := (List.getElem?_eq_some_iff.mp hi).1
          obtain ⟨k, _, hk⟩ := hInv i hilt Q hi hQphp
          obtain ⟨⟨b1, i1⟩, hb1, _, hg1⟩ := b.push (.struct k (Γ'.map (compL N)) (Δ'.map (compR N)))
            (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hk ⊢
                rw [hk]; simp only [compSeq, map_compL_allNoXor, map_compR_allNoXor, Bool.and_true,
                  Bool.and_eq_true, listSubsetBool_eq_true_iff]
                exact ⟨fun f hf => by
                    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map.mpr ⟨φ, hsubL φ hφ, rfl⟩,
                  fun f hf => by
                    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map.mpr ⟨ψ, hsubR ψ hψ, rfl⟩⟩)
            (compSeq_depth_le N ⟨Γ', Δ'⟩)
            (Nat.le_trans (compSeq_size_le N ⟨Γ', Δ'⟩) (by dsimp only [LKStep.sequent] at hSz; omega))
          exact ⟨(b1, i1), ⟨[_], hb1, by simp [LKStep.sequent, ClassicalSequent.size]⟩, hg1⟩
  | andR i j φ ψ Γ Δ =>
      cases φ with
      | var v₁ =>
          cases ψ with
          | var v₂ =>
              simp only [LKStep.sequent, isPHPSequentBool, List.all_cons, Bool.and_eq_true,
                isAndOfVarsBool] at hphp
              have hv₁ : v₁ < N := of_decide_eq_true hphp.2.1.1
              have hv₂ : v₂ < N := of_decide_eq_true hphp.2.1.2
              rw [LKStep.isValid, Bool.and_eq_true] at hval
              have hi : prev[i]? = some ⟨Γ, .var v₁ :: Δ⟩ := of_decide_eq_true hval.1
              have hj : prev[j]? = some ⟨Γ, .var v₂ :: Δ⟩ := of_decide_eq_true hval.2
              have hP₁ : isPHPSequentBool N ⟨Γ, .var v₁ :: Δ⟩ = true := by
                simp [isPHPSequentBool, isAndOfVarsBool, hphp.1, hphp.2.2, hv₁]
              have hP₂ : isPHPSequentBool N ⟨Γ, .var v₂ :: Δ⟩ = true := by
                simp [isPHPSequentBool, isAndOfVarsBool, hphp.1, hphp.2.2, hv₂]
              obtain ⟨k₁, _, hk₁⟩ := hInv i (List.getElem?_eq_some_iff.mp hi).1 _ hi hP₁
              obtain ⟨k₂, _, hk₂⟩ := hInv j (List.getElem?_eq_some_iff.mp hj).1 _ hj hP₂
              let x₁ : AC02Formula N := .var ⟨v₁, hv₁⟩
              let x₂ : AC02Formula N := .var ⟨v₂, hv₂⟩
              have hEq₁ : compSeq N ⟨Γ, .var v₁ :: Δ⟩ = ⟨Γ.map (compL N), x₁ :: Δ.map (compR N)⟩ := by
                simp [compSeq, compR, hv₁, x₁]
              have hEq₂ : compSeq N ⟨Γ, .var v₂ :: Δ⟩ = ⟨Γ.map (compL N), x₂ :: Δ.map (compR N)⟩ := by
                simp [compSeq, compR, hv₂, x₂]
              rw [hEq₁] at hk₁; rw [hEq₂] at hk₂
              have hSeqEq : (AC0FregeStep.andR [k₁, k₂] [x₁, x₂] (Γ.map (compL N)) (Δ.map (compR N))).sequent =
                  compSeq N ⟨Γ, .and (.var v₁) (.var v₂) :: Δ⟩ := by
                simp [AC0FregeStep.sequent, compSeq, compR, hv₁, hv₂, x₁, x₂]
              obtain ⟨⟨b1, i1⟩, hb1, _, hg1⟩ := b.push
                (.andR [k₁, k₂] [x₁, x₂] (Γ.map (compL N)) (Δ.map (compR N)))
                (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hk₁ hk₂ ⊢
                    rw [map_compL_allNoXor, map_compR_allNoXor]; simp [hk₁, hk₂])
                (by rw [hSeqEq]; exact compSeq_depth_le N _)
                (by rw [hSeqEq]
                    exact Nat.le_trans (compSeq_size_le N _) (by dsimp only [LKStep.sequent] at hSz; omega))
              exact ⟨(b1, i1), ⟨[_], hb1, by simp [LKStep.sequent, ClassicalSequent.size]⟩,
                by simpa [LKStep.sequent, hSeqEq] using hg1⟩
          | bot | top | neg _ | and _ _ | or _ _ =>
              simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
      | bot | top | neg _ | and _ _ | or _ _ =>
          simp [LKStep.sequent, isPHPSequentBool, isAndOfVarsBool] at hphp
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.sequent, isPHPSequentBool, List.all_cons, Bool.and_eq_true, isOrOfVarsBool] at hphp
      rw [LKStep.isValid, Bool.and_eq_true] at hval
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval.1
      have hj : prev[j]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hval.2
      have hP₁ : isPHPSequentBool N ⟨φ :: Γ, Δ⟩ = true := by
        simp [isPHPSequentBool, hphp.1.1.1, hphp.1.2, hphp.2]
      have hP₂ : isPHPSequentBool N ⟨ψ :: Γ, Δ⟩ = true := by
        simp [isPHPSequentBool, hphp.1.1.2, hphp.1.2, hphp.2]
      obtain ⟨k₁, _, hk₁⟩ := hInv i (List.getElem?_eq_some_iff.mp hi).1 _ hi hP₁
      obtain ⟨k₂, _, hk₂⟩ := hInv j (List.getElem?_eq_some_iff.mp hj).1 _ hj hP₂
      let Γ' := Γ.map (compL N); let Δ' := Δ.map (compR N)
      have hΓd : ∀ f ∈ Γ', f.depth ≤ 1 := fun f hf => by
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hf; exact compL_depth_le N α
      have hΔd : ∀ f ∈ Δ', f.depth ≤ 1 := fun f hf => by
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hf; exact compR_depth_le N β
      have hΓnx := map_compL_allNoXor N Γ; have hΔnx := map_compR_allNoXor N Δ
      have hSzΓ := sumSize_map_compL_le N Γ; have hSzΔ := sumSize_map_compR_le N Δ
      have hSzφ := orVars_length_le (N := N) φ; have hSzψ := orVars_length_le (N := N) ψ
      have hSumφ := orVars_sumSize_eq (N := N) φ; have hSumψ := orVars_sumSize_eq (N := N) ψ
      have hSeqSz : (ClassicalSequent.mk (.or φ ψ :: Γ) Δ).size =
          φ.size + ψ.size + 1 + ClassicalForm.listSize Γ + ClassicalForm.listSize Δ + 1 := by
        simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; try omega
      dsimp only [LKStep.sequent] at hSz
      obtain ⟨⟨b1, idxs₁⟩, ⟨e1, he1, he1Len⟩, hLen₁, hZip₁⟩ :=
        emitOrLBranch (orVars N φ) Γ' Δ' (orVars_mem_isVar φ) hΓd hΔd hΓnx hΔnx
          (by dsimp only [Γ', Δ']; omega) k₁ 0 b hk₁
      have hk₂' : ac0FregeGet (ac0FregeRun [] b1.steps) k₂ = some ⟨.orList (orVars N ψ) :: Γ', Δ'⟩ := by
        rw [he1]; exact ac0FregeRun_mono_get _ _ k₂ _ hk₂
      obtain ⟨⟨b2, idxs₂⟩, ⟨e2, he2, he2Len⟩, hLen₂, hZip₂⟩ :=
        emitOrLBranch (orVars N ψ) Γ' Δ' (orVars_mem_isVar ψ) hΓd hΔd hΓnx hΔnx
          (by dsimp only [Γ', Δ']; omega) k₂ 0 b1 hk₂'
      let sFinal : AC0FregeStep N := .orL (idxs₁ ++ idxs₂) (orVars N φ ++ orVars N ψ) Γ' Δ'
      have hSeqEq : sFinal.sequent = compSeq N ⟨.or φ ψ :: Γ, Δ⟩ := by
        simp [sFinal, AC0FregeStep.sequent, compSeq, compL, orVars, Γ', Δ']
      have hZipBoth : ∀ p ∈ (idxs₁ ++ idxs₂).zip (orVars N φ ++ orVars N ψ),
          ac0FregeGet (ac0FregeRun [] b2.steps) p.1 = some ⟨p.2 :: Γ', Δ'⟩ := by
        intro p hp
        rw [List.zip_append (by simpa using hLen₁)] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [he2]; exact ac0FregeRun_mono_get _ _ p.1 _ (hZip₁ p h1)
        · exact hZip₂ p h2
      obtain ⟨⟨b3, i3⟩, hb3, _, hg3⟩ := b2.push sFinal
        (by dsimp only [sFinal, AC0FregeStep.isValid]
            rw [decide_eq_true (by simp [hLen₁, hLen₂]), hΓnx, hΔnx, Bool.true_and, Bool.true_and,
              Bool.true_and, List.all_eq_true]
            intro p hp; exact decide_eq_true (hZipBoth p hp))
        (by rw [hSeqEq]; exact compSeq_depth_le N _)
        (by rw [hSeqEq]; exact Nat.le_trans (compSeq_size_le N _) (by omega))
      refine ⟨(b3, i3), ⟨e1 ++ e2 ++ [sFinal], ?_, ?_⟩, by simpa [LKStep.sequent, hSeqEq] using hg3⟩
      · rw [hb3, he2, he1]; simp [List.append_assoc]
      · simp only [List.length_append, List.length_singleton, he1Len, he2Len, Nat.sub_zero,
          LKStep.sequent]; omega

private def seqGet (l : List ClassicalSequent) (i : Nat) : Option ClassicalSequent := l[i]?
private def idxGet (l : List (Option Nat)) (i : Nat) : Option (Option Nat) := l[i]?

private theorem compileCutFreeLKSteps {N maxSz : Nat} {cnf : PigeonholeTreeResolution.CNF N} :
    ∀ (ss : List LKStep) (prev : List ClassicalSequent) (idxMap : List (Option Nat))
      (b : AC0FregeBuilder cnf 1 maxSz),
      idxMap.length = prev.length →
      (∀ j < prev.length, ∀ Q, seqGet prev j = some Q → isPHPSequentBool N Q = true →
        ∃ k, idxGet idxMap j = some (some k) ∧ ac0FregeGet (ac0FregeRun [] b.steps) k = some (compSeq N Q)) →
      ss.all lkStepIsCutFree = true →
      lkStepsValid [] prev ss = true →
      (∀ s ∈ ss, 4 * s.sequent.size + 4 ≤ maxSz) →
      ∃ r : AC0FregeBuilder cnf 1 maxSz × List (Option Nat),
        (∃ extra, r.1.steps = b.steps ++ extra ∧
          extra.length ≤ ss.foldl (fun acc s => acc + (5 * s.sequent.size + 2)) 0) ∧
        r.2.length = (lkRun prev ss).length ∧
        ∀ j < (lkRun prev ss).length, ∀ Q, seqGet (lkRun prev ss) j = some Q →
          isPHPSequentBool N Q = true →
          ∃ k, idxGet r.2 j = some (some k) ∧
            ac0FregeGet (ac0FregeRun [] r.1.steps) k = some (compSeq N Q)
  | [], prev, idxMap, b, hLen, hInv, _, _, _ =>
      ⟨(b, idxMap), ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩, hLen, hInv⟩
  | s :: ss, prev, idxMap, b, hLen, hInv, hcf, hval, hSz => by
      simp only [List.all_cons, Bool.and_eq_true] at hcf
      simp only [lkStepsValid, Bool.and_eq_true] at hval
      have hFoldAdd : ∀ (xs : List LKStep) (init : Nat),
          xs.foldl (fun acc t => acc + (5 * t.sequent.size + 2)) init =
            init + xs.foldl (fun acc t => acc + (5 * t.sequent.size + 2)) 0 := by
        intro xs; induction xs with
        | nil => intro init; simp
        | cons x xs ih =>
            intro init; simp only [List.foldl_cons, ih (init + _), ih (0 + _), Nat.zero_add]
            rw [ih (5 * x.sequent.size + 2)]; omega
      by_cases hphp : isPHPSequentBool N s.sequent = true
      · obtain ⟨⟨b1, k1⟩, ⟨e1, he1, he1Len⟩, hg1⟩ :=
          compileCutFreeLKStep prev idxMap b hInv s hcf.1 hval.1 hphp (hSz s List.mem_cons_self)
        have hInv1 : ∀ j < (prev ++ [s.sequent]).length, ∀ Q, seqGet (prev ++ [s.sequent]) j = some Q →
            isPHPSequentBool N Q = true →
            ∃ k, idxGet (idxMap ++ [some k1]) j = some (some k) ∧
              ac0FregeGet (ac0FregeRun [] b1.steps) k = some (compSeq N Q) := by
          intro j hj Q hQ hQphp
          dsimp only [seqGet, idxGet] at hQ ⊢
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hQ
            obtain ⟨k, hkm, hkg⟩ := hInv j hlt Q hQ hQphp
            refine ⟨k, ?_, ?_⟩
            · rw [List.getElem?_append_left (hLen ▸ hlt)]; exact hkm
            · rw [he1]; exact ac0FregeRun_mono_get _ _ k _ hkg
          · have hEqJ : j = prev.length := by simp at hj; omega
            subst hEqJ
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hQ
            obtain rfl := Option.some.inj hQ
            refine ⟨k1, ?_, hg1⟩
            rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self]; rfl
        obtain ⟨⟨b2, map2⟩, ⟨e2, he2, he2Len⟩, hLen2, hInv2⟩ :=
          compileCutFreeLKSteps ss (prev ++ [s.sequent]) (idxMap ++ [some k1]) b1
            (by simp [hLen]) hInv1 hcf.2 hval.2 (fun t ht => hSz t (List.mem_cons_of_mem _ ht))
        refine ⟨(b2, map2), ⟨e1 ++ e2, ?_, ?_⟩, hLen2, hInv2⟩
        · rw [he2, he1, List.append_assoc]
        · rw [List.foldl_cons, Nat.zero_add, hFoldAdd ss _, List.length_append]; omega
      · have hInv1 : ∀ j < (prev ++ [s.sequent]).length, ∀ Q, seqGet (prev ++ [s.sequent]) j = some Q →
            isPHPSequentBool N Q = true →
            ∃ k, idxGet (idxMap ++ [none]) j = some (some k) ∧
              ac0FregeGet (ac0FregeRun [] b.steps) k = some (compSeq N Q) := by
          intro j hj Q hQ hQphp
          dsimp only [seqGet, idxGet] at hQ ⊢
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hQ
            obtain ⟨k, hkm, hkg⟩ := hInv j hlt Q hQ hQphp
            exact ⟨k, by rw [List.getElem?_append_left (hLen ▸ hlt)]; exact hkm, hkg⟩
          · have hEqJ : j = prev.length := by simp at hj; omega
            subst hEqJ
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hQ
            obtain rfl := Option.some.inj hQ; exact absurd hQphp hphp
        obtain ⟨⟨b2, map2⟩, ⟨e2, he2, he2Len⟩, hLen2, hInv2⟩ :=
          compileCutFreeLKSteps ss (prev ++ [s.sequent]) (idxMap ++ [none]) b
            (by simp [hLen]) hInv1 hcf.2 hval.2 (fun t ht => hSz t (List.mem_cons_of_mem _ ht))
        refine ⟨(b2, map2), ⟨e2, he2, ?_⟩, hLen2, hInv2⟩
        rw [List.foldl_cons, Nat.zero_add, hFoldAdd ss _]; omega

/-! ## Section 2: Discharging `(phpMonotoneSequent n).toClassical` against `phpCNF n` -/

private theorem orVars_phpRowMono (n : Nat) (i : Fin (n + 1)) :
    ∀ (js : List (Fin n)),
      orVars ((n + 1) * n) (MonoForm.bigOr (js.map fun j => .var (phpVar n i j).val)).toClassical =
        js.map (fun j => AC02Formula.var (phpVar n i j))
  | [] => rfl
  | [j] => by
      simp [MonoForm.bigOr, MonoForm.toClassical, orVars, (phpVar n i j).isLt]
  | j :: j' :: rest => by
      have ih := orVars_phpRowMono n i (j' :: rest)
      simp only [List.map_cons, MonoForm.bigOr, MonoForm.toClassical, orVars,
        (phpVar n i j).isLt, ↓reduceDIte, List.singleton_append]
      exact congrArg (AC02Formula.var (phpVar n i j) :: ·) ih

private theorem compL_phpRowMono_eq_clause (n : Nat) (i : Fin (n + 1)) :
    compL ((n + 1) * n) (phpRowMono n i).toClassical = clauseToAC02 (phpTotalityClause n i) := by
  dsimp only [compL, phpRowMono, clauseToAC02, phpTotalityClause]
  rw [orVars_phpRowMono n i (List.finRange n), List.map_map]
  rfl

private theorem isOrOfVars_phpRowMono (n : Nat) (i : Fin (n + 1)) :
    isOrOfVarsBool ((n + 1) * n) (phpRowMono n i).toClassical = true := by
  have hgen : ∀ (js : List (Fin n)),
      isOrOfVarsBool ((n + 1) * n) (MonoForm.bigOr (js.map fun j => .var (phpVar n i j).val)).toClassical =
        true := by
    intro js
    induction js with
    | nil => rfl
    | cons j rest ih =>
        cases rest with
        | nil => simp [MonoForm.bigOr, MonoForm.toClassical, isOrOfVarsBool, (phpVar n i j).isLt]
        | cons j' rest' =>
            simp only [List.map_cons, MonoForm.bigOr, MonoForm.toClassical, isOrOfVarsBool,
              (phpVar n i j).isLt, decide_true, Bool.true_and]
            exact ih
  exact hgen (List.finRange n)

private theorem isPHPSequent_phpMonotoneSequent (n : Nat) :
    isPHPSequentBool ((n + 1) * n) (phpMonotoneSequent n).toClassical = true := by
  simp only [isPHPSequentBool, MonoSequent.toClassical, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro φ hφ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact isOrOfVars_phpRowMono n i
  · intro ψ hψ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hψ
    simp only [phpMonotoneSequent, List.mem_flatMap, List.mem_filter, List.mem_map] at hm
    rcases hm with ⟨i₁, _, i₂, _, j, _, rfl⟩
    simp [phpHoleCollisionMono, MonoForm.toClassical, isAndOfVarsBool,
      (phpVar n i₁ j).isLt, (phpVar n i₂ j).isLt]

/-- Discharge a list of LHS totality clauses from a sequent `⟨Γ, Δ⟩` using `phpTotalityClause`
hypotheses of `phpCNF n` (`3` steps per formula). -/
private theorem dischargeTotalityLHS {n maxSz : Nat} :
    ∀ (Γ Δ : List (AC02Formula ((n + 1) * n))) (b : AC0FregeBuilder (phpCNF n) 1 maxSz) (k : Nat),
      (∀ f ∈ Γ, ∃ i : Fin (n + 1), f = clauseToAC02 (phpTotalityClause n i)) →
      (∀ f ∈ Δ, f.depth ≤ 1 ∧ f.hasNoXor = true) →
      AC02Formula.size.sumSize Γ + AC02Formula.size.sumSize Δ + 4 ≤ maxSz →
      ac0FregeGet (ac0FregeRun [] b.steps) k = some ⟨Γ, Δ⟩ →
      ∃ r : AC0FregeBuilder (phpCNF n) 1 maxSz × Nat,
        (∃ extra, r.1.steps = b.steps ++ extra ∧ extra.length = 3 * Γ.length) ∧
        ac0FregeGet (ac0FregeRun [] r.1.steps) r.2 = some ⟨[], Δ⟩
  | [], _, b, k, _, _, _, hk =>
      ⟨(b, k), ⟨[], (List.append_nil _).symm, rfl⟩, hk⟩
  | f :: Γ, Δ, b, k, hΓ, hΔ, hSz, hk => by
      obtain ⟨i, rfl⟩ := hΓ f List.mem_cons_self
      let c := phpTotalityClause n i
      let cf := clauseToAC02 c
      have hcfD : cf.depth ≤ 1 := by rw [AC02FregeWRPBarrier.clauseToAC02_depth]
      have hcfNx : cf.hasNoXor = true := by
        dsimp only [cf, clauseToAC02, AC02Formula.hasNoXor]
        rw [ac02_allNoXor_eq_all, List.all_eq_true]
        intro g hg; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg; dsimp only [litToAC02]; cases l.sign <;> rfl
      have hΓd : ∀ g ∈ Γ, g.depth ≤ 1 := fun g hg => by
        obtain ⟨j, rfl⟩ := hΓ g (List.mem_cons_of_mem _ hg)
        rw [AC02FregeWRPBarrier.clauseToAC02_depth]
      have hΓnx : Γ.all AC02Formula.hasNoXor = true := by
        rw [List.all_eq_true]; intro g hg
        obtain ⟨j, rfl⟩ := hΓ g (List.mem_cons_of_mem _ hg)
        dsimp only [clauseToAC02, AC02Formula.hasNoXor]; rw [ac02_allNoXor_eq_all, List.all_eq_true]
        intro h hh; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hh; dsimp only [litToAC02]; cases l.sign <;> rfl
      have hΔd : ∀ g ∈ Δ, g.depth ≤ 1 := fun g hg => (hΔ g hg).1
      have hΔnx : Δ.all AC02Formula.hasNoXor = true := List.all_eq_true.mpr fun g hg => (hΔ g hg).2
      simp only [AC02Formula.size.sumSize] at hSz
      -- Step 1: hyp c -> ⟨[], [cf]⟩
      obtain ⟨⟨b1, i1⟩, hb1, _, hg1⟩ := b.push (.hyp c)
        (decide_eq_true (phpTotalityClause_mem_phpCNF n i))
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
            exact Nat.max_le.mpr ⟨Nat.zero_le 1,
              ac02_maxDepth_le_of_all _ (fun g hg => by rw [List.mem_singleton.mp hg]; exact hcfD)⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, cf, c] at hSz ⊢; omega)
      -- Step 2: struct i1 Γ (cf :: Δ) -> ⟨Γ, cf :: Δ⟩
      obtain ⟨⟨b2, i2⟩, hb2, _, hg2⟩ := b1.push (.struct i1 Γ (cf :: Δ))
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg1 ⊢
            rw [hg1]; simp only [AC0FregeStep.sequent, List.all_cons, hcfNx, hΓnx, hΔnx,
              Bool.and_self, Bool.and_true, Bool.and_eq_true, listSubsetBool_eq_true_iff]
            constructor
            · intro _ h; cases h
            · intro g hg; rw [List.mem_singleton.mp hg]; exact List.mem_cons_self)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
            exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ hΓd,
              ac02_maxDepth_le_of_all _ (fun g hg => by
                rcases List.mem_cons.mp hg with rfl | h'; exact hcfD; exact hΔd g h')⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, cf, c] at hSz ⊢; omega)
      -- Step 3: cut i2 k cf Γ Δ -> ⟨Γ, Δ⟩
      have hk2 : ac0FregeGet (ac0FregeRun [] b2.steps) k = some ⟨cf :: Γ, Δ⟩ := by
        rw [hb2, hb1, List.append_assoc]; exact ac0FregeRun_mono_get _ _ k _ hk
      obtain ⟨⟨b3, i3⟩, hb3, _, hg3⟩ := b2.push (.cut i2 k cf Γ Δ)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg2 hk2 ⊢
            simp [hg2, hk2, AC0FregeStep.sequent])
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
            exact Nat.max_le.mpr ⟨ac02_maxDepth_le_of_all _ hΓd, ac02_maxDepth_le_of_all _ hΔd⟩)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      obtain ⟨⟨bFin, kFin⟩, ⟨eRest, heRest, heRestLen⟩, hgFin⟩ :=
        dischargeTotalityLHS Γ Δ b3 i3 (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)) hΔ (by omega) hg3
      refine ⟨(bFin, kFin), ⟨[.hyp c, .struct i1 Γ (cf :: Δ), .cut i2 k cf Γ Δ] ++ eRest, ?_, ?_⟩, hgFin⟩
      · rw [heRest, hb3, hb2, hb1]; simp [List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil, heRestLen]; omega

/-- Discharge a list of RHS hole-collision conjunctions `.andList [.var v₁, .var v₂]` from
`⟨[], Δ⟩` using `phpInjectivityClause` hypotheses of `phpCNF n` (`12` steps per formula). -/
private theorem dischargeCollisionRHS {n maxSz : Nat} :
    ∀ (Δ : List (AC02Formula ((n + 1) * n))) (b : AC0FregeBuilder (phpCNF n) 1 maxSz) (k : Nat),
      (∀ f ∈ Δ, ∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁.val < i₂.val ∧
        f = .andList [.var (phpVar n i₁ j), .var (phpVar n i₂ j)]) →
      AC02Formula.size.sumSize Δ + 12 ≤ maxSz →
      ac0FregeGet (ac0FregeRun [] b.steps) k = some ⟨[], Δ⟩ →
      ∃ r : AC0FregeBuilder (phpCNF n) 1 maxSz × Nat,
        (∃ extra, r.1.steps = b.steps ++ extra ∧ extra.length = 12 * Δ.length) ∧
        ac0FregeGet (ac0FregeRun [] r.1.steps) r.2 = some ⟨[], []⟩
  | [], b, k, _, _, hk =>
      ⟨(b, k), ⟨[], (List.append_nil _).symm, rfl⟩, hk⟩
  | f :: Δ, b, k, hΔ, hSz, hk => by
      obtain ⟨i₁, i₂, j, hlt, rfl⟩ := hΔ f List.mem_cons_self
      let v₁ := phpVar n i₁ j; let v₂ := phpVar n i₂ j
      let A : AC02Formula ((n + 1) * n) := .andList [.var v₁, .var v₂]
      let c := phpInjectivityClause n i₁ i₂ j
      let C : AC02Formula ((n + 1) * n) := clauseToAC02 c
      have hCeq : C = .orList [.neg (.var v₁), .neg (.var v₂)] := rfl
      have hΔd : ∀ g ∈ Δ, g.depth ≤ 1 := fun g hg => by
        obtain ⟨a, b', c', _, rfl⟩ := hΔ g (List.mem_cons_of_mem _ hg)
        simp [AC02Formula.depth, AC02Formula.depth.maxDepth]
      have hΔnx : Δ.all AC02Formula.hasNoXor = true := List.all_eq_true.mpr fun g hg => by
        obtain ⟨a, b', c', _, rfl⟩ := hΔ g (List.mem_cons_of_mem _ hg); rfl
      simp only [AC02Formula.size.sumSize, AC02Formula.size] at hSz
      -- 1. hyp c -> ⟨[], [C]⟩
      obtain ⟨⟨b1, s1⟩, hb1, _, hg1⟩ := b.push (.hyp c)
        (decide_eq_true (phpInjectivityClause_mem_phpCNF hlt j))
        (by rw [show (AC0FregeStep.hyp c).sequent = ⟨[], [C]⟩ from rfl, hCeq]
            simp [AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
            rw [show clauseToAC02 c = C from rfl, hCeq]
            simp [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      -- 2. ax (.var v₁)
      obtain ⟨⟨b2, s2⟩, hb2, _, hg2⟩ := b1.push (.ax (.var v₁)) rfl
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      -- 3. andL s2 0 [.var v₁, .var v₂] [] [.var v₁] -> ⟨[A], [.var v₁]⟩
      obtain ⟨⟨b3, s3⟩, hb3, _, hg3⟩ := b2.push (.andL s2 0 [.var v₁, .var v₂] [] [.var v₁])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg2 ⊢
            simp [hg2, AC0FregeStep.sequent, AC02Formula.hasNoXor])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      -- 4. negL s3 (.var v₁) [A] [] -> ⟨[.neg (.var v₁), A], []⟩
      obtain ⟨⟨b4, s4⟩, hb4, _, hg4⟩ := b3.push (.negL s3 (.var v₁) [A] [])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg3 ⊢
            simp [hg3, AC0FregeStep.sequent, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
      -- 5. ax (.var v₂)
      obtain ⟨⟨b5, s5⟩, hb5, _, hg5⟩ := b4.push (.ax (.var v₂)) rfl
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      -- 6. andL s5 1 [.var v₁, .var v₂] [] [.var v₂] -> ⟨[A], [.var v₂]⟩
      obtain ⟨⟨b6, s6⟩, hb6, _, hg6⟩ := b5.push (.andL s5 1 [.var v₁, .var v₂] [] [.var v₂])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg5 ⊢
            simp [hg5, AC0FregeStep.sequent, AC02Formula.hasNoXor])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      -- 7. negL s6 (.var v₂) [A] [] -> ⟨[.neg (.var v₂), A], []⟩
      obtain ⟨⟨b7, s7⟩, hb7, _, hg7⟩ := b6.push (.negL s6 (.var v₂) [A] [])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg6 ⊢
            simp [hg6, AC0FregeStep.sequent, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
      -- 8. orL [s4, s7] [.neg (.var v₁), .neg (.var v₂)] [A] [] -> ⟨[C, A], []⟩
      have hg4' : ac0FregeGet (ac0FregeRun [] b7.steps) s4 = some ⟨[.neg (.var v₁), A], []⟩ := by
        rw [hb7, hb6, hb5]; simp only [List.append_assoc]; exact ac0FregeRun_mono_get _ _ s4 _ hg4
      obtain ⟨⟨b8, s8⟩, hb8, _, hg8⟩ := b7.push (.orL [s4, s7] [.neg (.var v₁), .neg (.var v₂)] [A] [])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg4' hg7 ⊢
            simp [hg4', hg7, AC0FregeStep.sequent, A, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
      -- 9. struct s1 [A] [C] -> ⟨[A], [C]⟩
      have hg1' : ac0FregeGet (ac0FregeRun [] b8.steps) s1 = some ⟨[], [C]⟩ := by
        rw [hb8, hb7, hb6, hb5, hb4, hb3, hb2]; simp only [List.append_assoc]; exact ac0FregeRun_mono_get _ _ s1 _ hg1
      obtain ⟨⟨b9, s9⟩, hb9, _, hg9⟩ := b8.push (.struct s1 [A] [C])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg1' ⊢
            rw [hg1', hCeq]
            simp [listSubsetBool, A, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
        (by rw [show (AC0FregeStep.struct s1 [A] [C]).sequent = ⟨[A], [C]⟩ from rfl, hCeq]
            simp [AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, hCeq, AC02Formula.size]; omega)
      -- 10. cut s9 s8 C [A] [] -> ⟨[A], []⟩
      have hg8' : ac0FregeGet (ac0FregeRun [] b9.steps) s8 = some ⟨[C, A], []⟩ := by
        rw [hb9]; exact ac0FregeRun_mono_get _ _ s8 _ hg8
      obtain ⟨⟨b10, s10⟩, hb10, _, hg10⟩ := b9.push (.cut s9 s8 C [A] [])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg9 hg8' ⊢
            simp [hg9, hg8', AC0FregeStep.sequent])
        (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth, A])
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
      -- 11. struct s10 [A] Δ -> ⟨[A], Δ⟩
      obtain ⟨⟨b11, s11⟩, hb11, _, hg11⟩ := b10.push (.struct s10 [A] Δ)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hg10 ⊢
            rw [hg10]; simp [AC0FregeStep.sequent, listSubsetBool, A, AC02Formula.hasNoXor,
              AC02Formula.hasNoXor.allNoXor, hΔnx])
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
            exact Nat.max_le.mpr ⟨by simp [AC02Formula.depth, AC02Formula.depth.maxDepth, A],
              ac02_maxDepth_le_of_all _ hΔd⟩)
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, A, AC02Formula.size]; omega)
      -- 12. cut k s11 A [] Δ -> ⟨[], Δ⟩
      have he11 : ∃ e11, b11.steps = b.steps ++ e11 ∧ e11.length = 11 := by
        refine ⟨[.hyp c, .ax (.var v₁), .andL s2 0 [.var v₁, .var v₂] [] [.var v₁],
          .negL s3 (.var v₁) [A] [], .ax (.var v₂), .andL s5 1 [.var v₁, .var v₂] [] [.var v₂],
          .negL s6 (.var v₂) [A] [], .orL [s4, s7] [.neg (.var v₁), .neg (.var v₂)] [A] [],
          .struct s1 [A] [C], .cut s9 s8 C [A] [], .struct s10 [A] Δ], ?_, rfl⟩
        rw [hb11, hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1]; simp [List.append_assoc]
      obtain ⟨e11, he11Eq, he11Len⟩ := he11
      have hk11 : ac0FregeGet (ac0FregeRun [] b11.steps) k = some ⟨[], A :: Δ⟩ := by
        rw [he11Eq]; exact ac0FregeRun_mono_get _ _ k _ hk
      obtain ⟨⟨b12, s12⟩, hb12, _, hg12⟩ := b11.push (.cut k s11 A [] Δ)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hk11 hg11 ⊢
            simp [hk11, hg11, AC0FregeStep.sequent])
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth]
            exact Nat.max_le.mpr ⟨Nat.zero_le 1, ac02_maxDepth_le_of_all _ hΔd⟩)
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      obtain ⟨⟨bFin, kFin⟩, ⟨eRest, heRest, heRestLen⟩, hgFin⟩ :=
        dischargeCollisionRHS Δ b12 s12 (fun g hg => hΔ g (List.mem_cons_of_mem _ hg)) (by omega) hg12
      refine ⟨(bFin, kFin), ⟨e11 ++ [.cut k s11 A [] Δ] ++ eRest, ?_, ?_⟩, hgFin⟩
      · rw [heRest, hb12, he11Eq]; simp [List.append_assoc]
      · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil,
          he11Len, heRestLen]; omega

private theorem lkStep_size_le_symbolSize {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) :
    (∀ s ∈ π.steps, s.sequent.size ≤ π.symbolSize) ∧
    π.steps.foldl (fun acc s => acc + (5 * s.sequent.size + 2)) 0 ≤ 7 * π.symbolSize := by
  have hRunSum : ∀ (ss : List LKStep) (init : Nat),
      (lkRun [] ss).foldl (fun acc S => acc + S.size) init =
        init + ss.foldl (fun acc s => acc + s.sequent.size) 0 := by
    intro ss init
    rw [lkRun_eq_append_map, List.nil_append]
    have hAdd : ∀ (xs : List LKStep) (a : Nat),
        xs.foldl (fun acc s => acc + s.sequent.size) a =
          a + xs.foldl (fun acc s => acc + s.sequent.size) 0 := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x xs ih =>
          intro a; simp only [List.foldl_cons, ih (a + _), ih (0 + _), Nat.zero_add, Nat.add_assoc]
          rw [ih x.sequent.size]
    have hgen : ∀ (xs : List LKStep) (a : Nat),
        (xs.map LKStep.sequent).foldl (fun acc S => acc + S.size) a =
          a + xs.foldl (fun acc s => acc + s.sequent.size) 0 := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x xs ih =>
          intro a; simp only [List.map_cons, List.foldl_cons, ih (a + _), hAdd xs x.sequent.size,
            Nat.zero_add, Nat.add_assoc]
    exact hgen ss init
  have hSumEq : π.symbolSize = π.steps.foldl (fun acc s => acc + s.sequent.size) 0 + 1 := by
    dsimp only [LKDeriv.symbolSize]; rw [hRunSum π.steps 0, Nat.zero_add]
  have hMem : ∀ (xs : List LKStep) (a : Nat) (s : LKStep), s ∈ xs →
      s.sequent.size ≤ xs.foldl (fun acc t => acc + t.sequent.size) a := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
        intro a s hs
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hs with rfl | htail
        · have hge : ∀ (ys : List LKStep) (c : Nat),
              c ≤ ys.foldl (fun acc t => acc + t.sequent.size) c := by
            intro ys; induction ys with
            | nil => intro c; exact Nat.le_refl c
            | cons y ys ihy => intro c; exact Nat.le_trans (Nat.le_add_right _ _) (ihy _)
          exact Nat.le_trans (Nat.le_add_left _ _) (hge xs _)
        · exact ih (a + x.sequent.size) s htail
  have hSeven : ∀ (xs : List LKStep) (a b : Nat), a ≤ 7 * b →
      xs.foldl (fun acc s => acc + (5 * s.sequent.size + 2)) a ≤
        7 * xs.foldl (fun acc s => acc + s.sequent.size) b := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
        intro a b hab
        have hxPos : 1 ≤ x.sequent.size := by simp [ClassicalSequent.size]
        simp only [List.foldl_cons]
        exact ih _ _ (by omega)
  exact ⟨fun s hs => by rw [hSumEq]; exact Nat.le_trans (hMem π.steps 0 s hs) (Nat.le_succ _),
    by rw [hSumEq]; have := hSeven π.steps 0 0 (Nat.le_refl 0); omega⟩

/-- **Cut-Free DAG `LK` → Depth-1 `AC⁰`-Frege Compiler (`cutFreeLK_php_to_ac0Frege`):**
every cut-free DAG `LK` proof `π` of `(phpMonotoneSequent n).toClassical` compiles into a
depth-`1` pure `AC⁰`-Frege refutation of `phpCNF n` of quadratic symbol size
`≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2`. -/
theorem cutFreeLK_php_to_ac0Frege (n : Nat)
    (π : LKProof (phpMonotoneSequent n).toClassical) (hcf : lkProofIsCutFree π = true) :
    ∃ π' : AC0FregeRefutation (phpCNF n) 1,
      π'.symbolSize ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2 := by
  let N := (n + 1) * n
  let maxSz := 4 * π.symbolSize + 32 * (n + 2) ^ 3 + 32
  have ⟨hStepSz, hStepSum⟩ := lkStep_size_le_symbolSize π
  obtain ⟨⟨b1, idxMap⟩, ⟨e1, he1, he1Len⟩, hMapLen, hInv1⟩ :=
    compileCutFreeLKSteps (N := N) (maxSz := maxSz) (cnf := phpCNF n)
      π.steps [] [] (AC0FregeBuilder.empty (phpCNF n) 1 maxSz) rfl
      (fun j hj => by cases hj) hcf π.valid (fun s hs => by have := hStepSz s hs; omega)
  have hNe : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hRunLen : (lkRun [] π.steps).length = π.steps.length := by rw [lkRun_length, List.length_nil, Nat.zero_add]
  have hLastGet : seqGet (lkRun [] π.steps) (π.steps.length - 1) =
      some (phpMonotoneSequent n).toClassical := by
    dsimp only [seqGet]
    have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by rw [hRunLen]; omega
    have hD := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hD
    rw [List.getElem?_eq_getElem hlt]; exact congrArg some hD
  obtain ⟨kLast, _, hkLast⟩ :=
    hInv1 (π.steps.length - 1) (by rw [hRunLen]; omega) _ hLastGet (isPHPSequent_phpMonotoneSequent n)
  let targetAC0 := compSeq N (phpMonotoneSequent n).toClassical
  have hTargetSz : targetAC0.size ≤ 32 * (n + 2) ^ 3 := by
    have h1 := compSeq_size_le N (phpMonotoneSequent n).toClassical
    have h2 : (phpMonotoneSequent n).toClassical.size = (phpMonotoneSequent n).size := by
      have hMono : ∀ (fs : List MonoForm),
          ClassicalForm.listSize (fs.map MonoForm.toClassical) = MonoForm.listSize fs := by
        intro fs; induction fs with
        | nil => rfl
        | cons f fs ih =>
            have hf : f.toClassical.size = f.size := by
              induction f with
              | var _ | bot | top => rfl
              | and a b iha ihb => simp [MonoForm.toClassical, ClassicalForm.size, MonoForm.size, iha, ihb]
              | or a b iha ihb => simp [MonoForm.toClassical, ClassicalForm.size, MonoForm.size, iha, ihb]
            simp [ClassicalForm.listSize, MonoForm.listSize, hf, ih]
      simp [MonoSequent.toClassical, ClassicalSequent.size, MonoSequent.size, hMono]
    have h3 := size_phpMonotoneSequent_le n
    dsimp only [targetAC0]; omega
  have hLhsSpec : ∀ f ∈ targetAC0.lhs, ∃ i : Fin (n + 1), f = clauseToAC02 (phpTotalityClause n i) := by
    intro f hf
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨i, compL_phpRowMono_eq_clause n i⟩
  have hRhsSpec : ∀ f ∈ targetAC0.rhs, ∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁.val < i₂.val ∧
      f = .andList [.var (phpVar n i₁ j), .var (phpVar n i₂ j)] := by
    intro f hf
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hψ
    simp only [phpMonotoneSequent, List.mem_flatMap, List.mem_filter, List.mem_map] at hm
    rcases hm with ⟨i₁, _, i₂, ⟨_, hlt⟩, j, _, rfl⟩
    refine ⟨i₁, i₂, j, of_decide_eq_true hlt, ?_⟩
    dsimp only [N]
    simp [phpHoleCollisionMono, MonoForm.toClassical, compR, (phpVar n i₁ j).isLt, (phpVar n i₂ j).isLt]
  have hRhsD : ∀ f ∈ targetAC0.rhs, f.depth ≤ 1 ∧ f.hasNoXor = true := fun f hf => by
    obtain ⟨i₁, i₂, j, _, rfl⟩ := hRhsSpec f hf
    exact ⟨by simp [AC02Formula.depth, AC02Formula.depth.maxDepth], rfl⟩
  dsimp only [AC0Sequent.size] at hTargetSz
  obtain ⟨⟨b2, k2⟩, ⟨e2, he2, he2Len⟩, hk2⟩ :=
    dischargeTotalityLHS targetAC0.lhs targetAC0.rhs b1 kLast hLhsSpec hRhsD (by omega) hkLast
  obtain ⟨⟨b3, k3⟩, ⟨e3, he3, he3Len⟩, hk3⟩ :=
    dischargeCollisionRHS targetAC0.rhs b2 k2 hRhsSpec (by omega) hk2
  -- Push a final trivial `.struct k3 [] []` so the last line is guaranteed to be `⟨[], []⟩` and nonempty.
  obtain ⟨⟨b4, k4⟩, hb4, hk4Idx, hg4⟩ := b3.push (.struct k3 [] [])
    (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hk3 ⊢; rw [hk3]; simp [listSubsetBool])
    (by simp [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth])
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hb4Ne : b4.steps ≠ [] := by rw [hb4]; simp
  have hLast4 : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) = some ⟨[], []⟩ := by
    dsimp only at hb4 hk4Idx hg4
    have heq : b4.steps.length - 1 = k4 := by rw [hb4, hk4Idx, List.length_append, List.length_singleton]; omega
    rw [heq]; exact hg4
  refine ⟨b4.toDerivation hb4Ne hLast4, ?_⟩
  have hSym := b4.toDerivation_symbolSize_le hb4Ne hLast4
  have hLhsLen : targetAC0.lhs.length = n + 1 := by
    simp [targetAC0, compSeq, MonoSequent.toClassical, phpMonotoneSequent]
  have hRhsLen : targetAC0.rhs.length ≤ (n + 1) * ((n + 1) * n) := by
    simp only [targetAC0, compSeq, MonoSequent.toClassical, phpMonotoneSequent, List.length_map]
    have hFlat : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
        (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
      intro α β xs f B hB; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hB x List.mem_cons_self
          have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
          omega
    refine Nat.le_trans (hFlat (List.finRange (n + 1)) _ ((n + 1) * n) fun i₁ _ => ?_)
      (by rw [List.length_finRange])
    refine Nat.le_trans (hFlat _ _ n fun i₂ _ => by rw [List.length_map, List.length_finRange]) ?_
    exact Nat.mul_le_mul_right n (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
  have hCube : (n + 1) * ((n + 1) * n) ≤ (n + 2) ^ 3 := by
    have h1 : n + 1 ≤ n + 2 := by omega
    have h2 : n ≤ n + 2 := by omega
    calc (n + 1) * ((n + 1) * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
      _ = (n + 2) ^ 3 := by ring
  have hStepsLen : b4.steps.length ≤ 7 * π.symbolSize + 15 * (n + 2) ^ 3 + 4 := by
    rw [hb4, he3, he2, he1]
    simp only [AC0FregeBuilder.empty, List.nil_append, List.length_append, List.length_singleton,
      he2Len, he3Len, hLhsLen]
    have hN1 : n + 1 ≤ (n + 2) ^ 3 := by
      have : n + 1 ≤ n + 2 := by omega
      exact Nat.le_trans this (Nat.le_self_pow (by decide) (n + 2))
    omega
  set U := π.symbolSize + (n + 2) ^ 3 + 4
  have hL : b4.steps.length ≤ 15 * U := by omega
  have hR : maxSz ≤ 32 * U := by dsimp only [maxSz]; omega
  have hMul : b4.steps.length * maxSz ≤ 480 * U ^ 2 := by
    have h1 := Nat.mul_le_mul hL hR
    have heq : (15 * U) * (32 * U) = 480 * U ^ 2 := by ring
    omega
  have hU2 : 1 ≤ U ^ 2 := Nat.pow_pos (by omega)
  exact Nat.le_trans hSym (by omega)

/-! ## Section 3: Exponential & Super-Quasipolynomial Lower Bounds and `cutFreeLK ⊊_{qp} KS⁺` -/

/-- **Cut-Free DAG Gentzen `LK` Exponential Lower Bound on `PHP_n`
(`cutFreeLK_php_exponential_lower_bound`):**
for `E = 125` and `N₀ = 4 ^ 125`, every `n ≥ N₀` and every cut-free DAG `LK` proof `π` of
`(phpMonotoneSequent n).toClassical` satisfies
`2 ^ ⌊n ^ (1 / 125)⌋ ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2`. -/
theorem cutFreeLK_php_exponential_lower_bound :
    let E := 5 ^ 3
    let N₀ := 4 ^ E
    ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : LKProof (phpMonotoneSequent n).toClassical),
        lkProofIsCutFree π = true →
          4 ≤ natRoot E n ∧
          2 ^ (natRoot E n) ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2 := by
  intro E N₀ n hn π hcf
  obtain ⟨π', hπ'⟩ := cutFreeLK_php_to_ac0Frege n π hcf
  obtain ⟨h4, hlb⟩ := ac0_frege_php_exponential_lower_bound 1 n hn π'
  exact ⟨h4, Nat.le_trans hlb hπ'⟩

/-- **Cut-Free DAG `LK` Super-Polynomial Lower Bound on `PHP_n`
(`cutFreeLK_php_superpoly_lower_bound`):**
for every polynomial degree `k` and constant `C`, there exists `n ≥ 2` such that every cut-free
DAG `LK` proof of `(phpMonotoneSequent n).toClassical` has symbol size `> C * (n + 2) ^ k`. -/
theorem cutFreeLK_php_superpoly_lower_bound (k C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧
      ∀ (π : LKProof (phpMonotoneSequent n).toClassical),
        lkProofIsCutFree π = true → C * (n + 2) ^ k < π.symbolSize := by
  let d := max k 3
  obtain ⟨n, hn2, hlb⟩ := ac0_frege_php_superpoly_lower_bound 1 (2 * d) (512 * (C + 6) ^ 2)
  refine ⟨n, hn2, fun π hcf => ?_⟩
  obtain ⟨π', hπ'⟩ := cutFreeLK_php_to_ac0Frege n π hcf
  have hlt := hlb π'
  by_contra hge
  have hle : π.symbolSize ≤ C * (n + 2) ^ k := by omega
  have hM : 2 ≤ n + 2 := by omega
  have h1 : (n + 2) ^ k ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 3)
  have h2 : (n + 2) ^ 3 ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) (Nat.le_max_right k 3)
  have h3 : 4 ≤ 4 * (n + 2) ^ d := Nat.le_mul_of_pos_right 4 (Nat.pow_pos (by omega))
  have hSum : π.symbolSize + (n + 2) ^ 3 + 4 ≤ (C + 6) * (n + 2) ^ d := by
    have hC := Nat.mul_le_mul_left C h1
    have hEq : (C + 6) * (n + 2) ^ d = C * (n + 2) ^ d + (n + 2) ^ d + 5 * (n + 2) ^ d := by ring
    omega
  have hSq : 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2 ≤
      512 * (C + 6) ^ 2 * (n + 2) ^ (2 * d) := by
    have hA := Nat.pow_le_pow_left hSum 2
    have hB : ((C + 6) * (n + 2) ^ d) ^ 2 = (C + 6) ^ 2 * (n + 2) ^ (2 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 2]
    rw [hB] at hA
    have := Nat.mul_le_mul_left 512 hA
    rwa [← Nat.mul_assoc] at this
  omega

private theorem cube_lt_two_pow : ∀ r : Nat, 10 ≤ r → r ^ 3 < 2 ^ r
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h => by omega
  | 10, _ => by decide
  | r + 11, _ => by
      have ih := cube_lt_two_pow (r + 10) (by omega)
      have h1 : (r + 11) ^ 3 = (r + 10) ^ 3 + 3 * (r + 10) ^ 2 + 3 * (r + 10) + 1 := by ring
      have h2 : 3 * (r + 10) ^ 2 + 3 * (r + 10) + 1 ≤ (r + 10) ^ 3 := by
        have hsq : 10 * (r + 10) ^ 2 ≤ (r + 10) ^ 3 := by
          rw [show (r + 10) ^ 3 = (r + 10) * (r + 10) ^ 2 by ring]
          exact Nat.mul_le_mul_right _ (by omega)
        have hlin : 3 * (r + 10) + 1 ≤ (r + 10) ^ 2 := by
          rw [Nat.pow_two]; have := Nat.mul_le_mul_right (r + 10) (by omega : 4 ≤ r + 10); omega
        omega
      rw [Nat.pow_succ 2 (r + 10)]; omega

private theorem cutFreeLK_super_qp_arith (c r m n s : Nat)
    (hr14 : 14 ≤ r) (hrC : 2 * (c + 4) * 126 * 126 + 40 ≤ r)
    (hmEq : m = 2 ^ r) (hnEq : n = m ^ 125)
    (hlb : 2 ^ m ≤ 512 * (s + (n + 2) ^ 3 + 4) ^ 2) :
    (n + 2) ^ (c * Nat.log2 (n + 2) + c) < s := by
  by_contra hge
  have hle : s ≤ (n + 2) ^ (c * Nat.log2 (n + 2) + c) := by omega
  have hr10 : 10 ≤ r := by omega
  have hnPow : n = 2 ^ (125 * r) := by rw [hnEq, hmEq, ← Nat.pow_mul, Nat.mul_comm]
  have hn2Lt : n + 2 < 2 ^ (125 * r + 1) := by
    rw [hnPow, Nat.pow_succ]; have : 2 < 2 ^ (125 * r) :=
      Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    omega
  have hLogLe : Nat.log2 (n + 2) ≤ 125 * r := by
    have hlt : Nat.log2 (n + 2) < 125 * r + 1 := (Nat.log2_lt (by omega)).mpr hn2Lt
    omega
  have hExpLe : c * Nat.log2 (n + 2) + c + 3 ≤ (c + 4) * 126 * r := by
    have h1 := Nat.mul_le_mul_left c hLogLe
    have h2 : c * (125 * r) + c + 3 ≤ (c + 4) * 126 * r := by
      have : (c + 4) * 126 * r = c * (125 * r) + c * r + 504 * r := by ring
      have : c ≤ c * r := Nat.le_mul_of_pos_right c (by omega)
      omega
    omega
  have hUle : s + (n + 2) ^ 3 + 4 ≤ (n + 2) ^ ((c + 4) * 126 * r + 2) := by
    set K := (c + 4) * 126 * r
    have hM2 : 2 ≤ n + 2 := by omega
    have hA : (n + 2) ^ (c * Nat.log2 (n + 2) + c) ≤ (n + 2) ^ K :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hB : (n + 2) ^ 3 ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hC : 4 ≤ 2 * (n + 2) ^ K := by
      have : 2 ≤ (n + 2) ^ K := Nat.le_trans hM2 (Nat.le_self_pow (by omega) (n + 2)); omega
    have h4 : 4 * (n + 2) ^ K ≤ (n + 2) ^ (K + 2) := by
      rw [Nat.pow_add, Nat.mul_comm ((n + 2) ^ K)]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hM2 2))
    omega
  have hBaseLe : n + 2 ≤ 2 ^ (126 * r) :=
    Nat.le_trans (Nat.le_of_lt hn2Lt) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hSqLe : 512 * (s + (n + 2) ^ 3 + 4) ^ 2 ≤
      2 ^ (9 + 2 * (126 * r * ((c + 4) * 126 * r + 2))) := by
    have h1 : (s + (n + 2) ^ 3 + 4) ^ 2 ≤
        (2 ^ (126 * r * ((c + 4) * 126 * r + 2))) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      exact Nat.le_trans hUle (Nat.le_trans (Nat.pow_le_pow_left hBaseLe _) (by rw [← Nat.pow_mul]))
    rw [← Nat.pow_mul, Nat.mul_comm _ 2] at h1
    have h512 : 512 = 2 ^ 9 := by decide
    rw [h512, Nat.pow_add]; exact Nat.mul_le_mul_left (2 ^ 9) h1
  have hExpLt : 9 + 2 * (126 * r * ((c + 4) * 126 * r + 2)) < m := by
    have hCube : r ^ 3 < m := hmEq ▸ cube_lt_two_pow r hr10
    have hQuad : 9 + 2 * (126 * r * ((c + 4) * 126 * r + 2)) ≤ r ^ 3 := by
      have hLHS : 9 + 2 * (126 * r * ((c + 4) * 126 * r + 2)) =
          (2 * (c + 4) * 126 * 126) * r ^ 2 + 504 * r + 9 := by ring
      have h504 : 504 * r + 9 ≤ 40 * r ^ 2 := by
        have h1 : 560 * r ≤ 40 * r ^ 2 := by
          rw [Nat.pow_two, show 560 * r = (40 * 14) * r by ring, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left 40 hr14)
        omega
      have hMul : (2 * (c + 4) * 126 * 126 + 40) * r ^ 2 ≤ r ^ 3 := by
        rw [show r ^ 3 = r * r ^ 2 by ring]
        exact Nat.mul_le_mul_right (r ^ 2) hrC
      have hDist : (2 * (c + 4) * 126 * 126 + 40) * r ^ 2 =
          (2 * (c + 4) * 126 * 126) * r ^ 2 + 40 * r ^ 2 := by ring
      omega
    omega
  have hPowLt : 2 ^ (9 + 2 * (126 * r * ((c + 4) * 126 * r + 2))) < 2 ^ m :=
    Nat.pow_lt_pow_right Nat.one_lt_two hExpLt
  omega

/-- **Cut-Free DAG `LK` Super-Quasipolynomial Lower Bound on `PHP_n`
(`cutFreeLK_php_super_quasipoly_lower_bound`):**
for every quasipolynomial exponent constant `c`, there exists `n ≥ 2` such that every cut-free
DAG `LK` proof of `(phpMonotoneSequent n).toClassical` has symbol size strictly exceeding
`(n + 2) ^ (c * Nat.log2 (n + 2) + c)`. In particular, cut-free DAG `LK` does NOT even
quasipolynomially simulate cut-free `KS⁺` (`¬ (KS⁺ ≤_{qp} cutFreeLK)`). -/
theorem cutFreeLK_php_super_quasipoly_lower_bound (c : Nat) :
    ∃ n : Nat, 2 ≤ n ∧
      ∀ (π : LKProof (phpMonotoneSequent n).toClassical),
        lkProofIsCutFree π = true →
          (n + 2) ^ (c * Nat.log2 (n + 2) + c) < π.symbolSize := by
  let r := max 14 (2 * (c + 4) * 126 * 126 + 40)
  let m := 2 ^ r
  let n := m ^ 125
  have hr14 : 14 ≤ r := Nat.le_max_left _ _
  have hm4 : 4 ≤ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ r)
  have hn2 : 2 ≤ n := Nat.le_trans (by omega : 2 ≤ m)
    ((Nat.pow_one m).symm ▸ Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 125))
  refine ⟨n, hn2, fun π hcf => ?_⟩
  obtain ⟨π', hπ'⟩ := cutFreeLK_php_to_ac0Frege n π hcf
  have hlb : 2 ^ m ≤ π'.symbolSize :=
    ac0_frege_php_exp_lower_bound_of_pow 1 n m hm4 (Nat.le_refl n) π'
  exact cutFreeLK_super_qp_arith c r m n π.symbolSize hr14 (Nat.le_max_right _ _) rfl rfl
    (Nat.le_trans hlb hπ')

/-- **Unconditional Exponential Separation `cutFreeLK ⊊_{qp} KS⁺`
(`cutFreeLK_exp_separated_from_cutFreeKSPlus`):**
on the pigeonhole principle `PHP_n`, Jeřábek's cut-free analytic deep-inference system `KS⁺`
admits quasipolynomial proofs (`php_ksPlus_quasipoly_proof`), whereas shallow cut-free DAG
Gentzen `LK` requires exponential `2 ^ Ω(n ^ (1 / 125))` size and beats every quasipolynomial bound. -/
theorem cutFreeLK_exp_separated_from_cutFreeKSPlus :
    -- (1) Quasipolynomial cut-free `KS⁺` proofs of `PHP_n`
    (∃ C : Nat, ∀ n : Nat,
      ∃ π : KSPlusProof (classicalSeqToKS (phpMonotoneSequent n).toClassical),
        π.symbolSize ≤ (n + 2) ^ (C * Nat.log2 (n + 2) + C)) ∧
    -- (2) Exponential `2 ^ ⌊n ^ (1 / 125)⌋` lower bound for cut-free DAG `LK` on `PHP_n`
    (∀ n : Nat, 4 ^ (5 ^ 3) ≤ n →
      ∀ π : LKProof (phpMonotoneSequent n).toClassical, lkProofIsCutFree π = true →
        4 ≤ natRoot (5 ^ 3) n ∧
        2 ^ (natRoot (5 ^ 3) n) ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2) ∧
    -- (3) Super-quasipolynomial lower bound: cut-free DAG `LK` cannot quasipolynomially simulate `KS⁺`
    (∀ c : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : LKProof (phpMonotoneSequent n).toClassical, lkProofIsCutFree π = true →
        (n + 2) ^ (c * Nat.log2 (n + 2) + c) < π.symbolSize) :=
  ⟨php_ksPlus_quasipoly_proof,
   cutFreeLK_php_exponential_lower_bound,
   cutFreeLK_php_super_quasipoly_lower_bound⟩

/-! ## Section 4: Unified Four-Regime Deep Inference & Cut-Elimination Proof Complexity Atlas -/

/-- **Unified Deep Inference & Four-Regime Cut-Elimination Atlas
(`deep_inference_proof_complexity_atlas`):**
synthesizes the entire deep-inference and cut-elimination proof complexity hierarchy in a single
unconditional theorem:
1. **Core Calculus of Structures (`DeepInferenceCalculusOfStructuresCore`):**
   soundness of `KS`/`KS⁺`/`SKS`, completeness of pure `KS`, and atomic-cut deferral normal form;
2. **Bruscoli–Guglielmi (2009) `SKS ≡_p Frege` (`BruscoliGuglielmiSKSEquivFrege`):**
   polynomial equivalence of propositional deep inference `SKS` with `DAGFrege`, `TreeFrege`,
   and Gentzen `LK` with cut;
3. **Jeřábek (2009) Quasipolynomial Cut-Elimination (`JerabekCutFreeKSQuasiPolySim`):**
   `SKS ≤_{qp} KS⁺`, `DAGFrege ≤_{qp} KS⁺`, and `LK ≤_{qp} KS⁺` (all zero `ai↑`, zero `aw↑`);
4. **Unconditional Exponential Separation `cutFreeLK ⊊_{qp} KS⁺`:**
   quasipolynomial cut-free `KS⁺` proofs of `PHP_n` vs. exponential `2 ^ Ω(n ^ (1 / 125))` and
   super-quasipolynomial lower bounds for cut-free DAG Gentzen `LK` on `PHP_n`;
5. **Cross-Landscape Four-Regime Cut-Elimination Contrast:**
   - Monotone `MLK`/`MEF` vs. classical `LK`/`EF` (`atserias_galesi_pudlak_mlk_grand_atlas`),
   - First-order `FOLK` nonelementary `Ω(tower n)` cut-elimination speedup
     (`statman_orevkov_nonelementary_speedup`, `cut_elimination_three_regime_panorama`). -/
theorem deep_inference_proof_complexity_atlas :
    -- (1) Soundness & completeness of Calculus of Structures (`KS`, `KS⁺`, `SKS`)
    ((∀ {φ : KSForm}, SKSProof φ → ∀ α, φ.eval α = true) ∧
     (∀ {φ : KSForm}, (∀ α, φ.eval α = true) → Nonempty (KSProof φ))) ∧
    -- (2) Bruscoli–Guglielmi (2009): `SKS ≡_p DAGFrege ≡_p TreeFrege` & `LK ≤_p SKS`
    ((∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ π' : SKSProof (bFormToKS true φ), π'.symbolSize ≤ 2 ^ 12 * (π.dagSize + 1) ^ 3) ∧
     (∀ {φ : KSForm} (π : SKSProof φ),
        ∃ π' : DAGFregeProof (ksToBForm φ), π'.dagSize ≤ 2 ^ 15 * (π.symbolSize + 1) ^ 3) ∧
     (∀ {S : ClassicalSequent} (π : LKProof S),
        ∃ π' : SKSProof (classicalSeqToKS S), π'.symbolSize ≤ 2 ^ 14 * (π.symbolSize + 1) ^ 4)) ∧
    -- (3) Jeřábek (2009): Quasipolynomial cut-elimination `SKS / DAGFrege / LK ≤_{qp} KS⁺`
    ((∀ {φ : KSForm} (π : SKSProof φ),
        ∃ π' : KSPlusProof φ,
          π'.symbolSize ≤ (π.symbolSize + 2) ^ (24 * Nat.log2 (π.symbolSize + 2) + 220)) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ π' : KSPlusProof (bFormToKS true φ),
          π'.symbolSize ≤ (π.dagSize + 2) ^ (6144 * Nat.log2 (π.dagSize + 2) + 9664)) ∧
     (∀ {S : ClassicalSequent} (π : LKProof S),
        ∃ π' : KSPlusProof (classicalSeqToKS S),
          π'.symbolSize ≤ (π.symbolSize + 2) ^ (8664 * Nat.log2 (π.symbolSize + 2) + 12844))) ∧
    -- (4) Unconditional exponential separation `cutFreeLK ⊊_{qp} KS⁺` on `PHP_n`
    ((∃ C : Nat, ∀ n : Nat,
        ∃ π : KSPlusProof (classicalSeqToKS (phpMonotoneSequent n).toClassical),
          π.symbolSize ≤ (n + 2) ^ (C * Nat.log2 (n + 2) + C)) ∧
     (∀ n : Nat, 4 ^ (5 ^ 3) ≤ n →
        ∀ π : LKProof (phpMonotoneSequent n).toClassical, lkProofIsCutFree π = true →
          4 ≤ natRoot (5 ^ 3) n ∧
          2 ^ (natRoot (5 ^ 3) n) ≤ 512 * (π.symbolSize + (n + 2) ^ 3 + 4) ^ 2) ∧
     (∀ c : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ π : LKProof (phpMonotoneSequent n).toClassical, lkProofIsCutFree π = true →
          (n + 2) ^ (c * Nat.log2 (n + 2) + c) < π.symbolSize)) ∧
    -- (5) Contrast: AGP monotone `MLK`/`MEF` simulations & Statman–Orevkov `Ω(tower n)` speedup
    ((∀ {S : MonoSequent} (π : LKProof S.toClassical),
        ∃ π' : MLKProof S,
          π'.lineCount ≤ 2 ^ 15 * (π.symbolSize + S.maxVarSucc + 2) ^ 5 ∧
          π'.symbolSize ≤
            (π.symbolSize + S.maxVarSucc + 2) ^ (4 * Nat.log2 S.maxVarSucc + 34)) ∧
     (∀ d : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∀ dCF : FOLKProof false orevkovAxioms [towerGoal n],
          iterTower d (orevkovCutProof n).proofLines < dCF.proofLines ∧
          iterTower d (orevkovCutProof n).proofSize < dCF.proofSize)) :=
  ⟨⟨fun π => sks_sound π, fun {φ} h => ⟨ks_complete φ h⟩⟩,
   ⟨fun π => sks_p_simulates_dagFrege π,
    fun π => dagFrege_p_simulates_sks π,
    fun π => sks_p_simulates_lk π⟩,
   ⟨fun π => jerabek_ksPlus_quasipoly_simulates_sks π,
    fun π => jerabek_ksPlus_quasipoly_simulates_dagFrege π,
    fun π => jerabek_ksPlus_quasipoly_simulates_lk π⟩,
   cutFreeLK_exp_separated_from_cutFreeKSPlus,
   ⟨atserias_galesi_pudlak_mlk_grand_atlas.2.1,
    cut_elimination_three_regime_panorama.2.2.2⟩⟩

end PNP.DeepInferenceProofComplexityAtlas
