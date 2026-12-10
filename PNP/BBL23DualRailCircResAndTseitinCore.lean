/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBL23WeightedPolynomialCalculusCore
import PNP.CircularResolutionFlowCore
import PNP.Urquhart87TseitinExpResLBTheorem

/-!
# Bonacina–Bonet–Levy (2023/2024) Dual-Rail `CircRes` Simulation & Multi-Component Tseitin Core

This module formalizes the first half of Section 5 of Ilario Bonacina, Maria Luisa Bonet, and
Jordi Levy, *Polynomial Calculus for MaxSAT* (Proc. SAT 2023, LIPIcs vol. 271, pp. 5:1–5:17,
`doi:10.4230/LIPIcs.SAT.2023.5`; *Artificial Intelligence* 337 (2024), 104208,
`doi:10.1016/j.artint.2024.104208`):

1. **All-Field `IsSplitOnly` Simulation of Flow-Balanced Circular Resolution (`CircRes`) in
   `wPC_{F_q, Z}`:**
   - Compiles every flow-balanced `π : CircResProof cnf` (allowing arbitrary directed cycles and
     exponentially large integer flows) into a pure-`IsSplitOnly` (`0` `sum` steps)
     `WPCZProofOf (H_twin Fq n)` deriving `[1, 1]` in
     `≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4` steps — **completely independent of
     the flow magnitude `π.totalFlow`** — both from uniform `π.totalFlow`-scaled axioms
     (`wpcZ_simulates_circResProof_scaled`) and directly from unit-weight `twinEncodeCNF Fq cnf`
     whenever total axiom flow per clause does not exceed its multiplicity in `cnf`
     (`wpcZ_simulates_circResProof_unitAxioms`).
   - Unifies symmetric `split` (`C ⊢ C ∨ x_v, C ∨ ¬x_v`) and symmetric resolution
     (`C ∨ x_v, C ∨ ¬x_v ⊢ C`) through a single signed-weight `IsSplitOnly` macro
     (`wpcZ_signed_split_cclause`) exercising `[BBL23-E0]` `zeroPolyFold` at negative weights.

2. **General Multi-Component `Proposition 5.1` (`Tseitin(G, σ)` `[1, c]` in `O(|V| + |E|)` Steps of
   `wPC_{ZMod 2, N}` & Exact MaxSAT Cost `costH = c`):**
   - For **every** loopless undirected multigraph `G : UrqGraph` (connected or disconnected) and
     **every** vertex parity charge `σ : VertexCharge G.numV` with `c = oddComponentCount G σ`
     odd-charge connected components, constructs:
     - a pure-`IsSumOnly` `wPC_{ZMod 2, N}` derivation of `⟨1, (c : Int)⟩` from the direct linear
       parity encoding `tseitinLinearWPolys G σ` in `≤ 7 * G.numV + 2` steps
       (`wpcN_f2_tseitin_linear_prop5_1`), together with an explicit walk-flipping optimal edge
       assignment proving `costH (H_bool (ZMod 2) (Fin G.numE)) (tseitinLinearWPolys G σ) = c`
       (`costH_tseitinLinearWPolys_eq`);
     - a pure-`IsSumOnly` `wPC_{ZMod 2, N}` derivation of `⟨1, (c : Int)⟩` from the bounded-degree
       twin-variable CNF encoding `twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)` in
       `≤ 8 * (tseitinPerVertexCNF G σ).length + 11 * G.numV + 2` steps (`O(|V|)` for bounded
       degree `d`, `wpcN_f2_tseitin_perVertexCNF_prop5_1`), with matching exact cost
       `costH (H_twin (ZMod 2) G.numE) (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) = c`
       (`costH_tseitinPerVertexCNF_eq`).

3. **Subsumption Simulation `MaxResWRefutation → Urquhart.ResProof` & Exponential Separation of
   `wPC_{F_2, N}` over `Res`, `MaxRes`, and `MaxResW`:**
   - Compiles any `MaxResWRefutation F₀` (and hence any `MaxResRefutation F₀`) of size `S` into a
     general DAG `ResProof F_urq` of size `≤ F₀.length + S` (`maxResWRefutation_to_urqResProof`),
     proving via `urquhart87_infinite_hard_cnf_family` an unconditional infinite bounded-width CNF
     family with `O(n)`-step `wPC_{ZMod 2, N}` `[1, 1]` refutations (`≤ 1035 * n + 2` steps) that
     requires `2 ^ Ω(n)` steps in `ResProof`, `MaxResRefutation`, and `MaxResWRefutation`
     (`bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes`).

## References

- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2023), *Polynomial Calculus for MaxSAT*,
  Proc. 26th International Conference on Theory and Applications of Satisfiability Testing
  (SAT 2023), LIPIcs vol. 271, pp. 5:1–5:17, `doi:10.4230/LIPIcs.SAT.2023.5`.
- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2024), *Polynomial calculus for MaxSAT*,
  Artificial Intelligence 337, 104208, `doi:10.1016/j.artint.2024.104208`.
- Albert Atserias and Massimo Lauria (2019), *Circular (Yet Sound) Proofs in Propositional Logic*,
  Proc. SAT 2019, LNCS 11628, pp. 1–18, `doi:10.1007/978-3-030-24258-9_1`.
- Albert Atserias and Massimo Lauria (2023), *Circular (Yet Sound) Proofs in Propositional Logic*,
  ACM Trans. Comput. Logic 24(3), Article 20, pp. 1–26, `doi:10.1145/3579997`.
- Alasdair Urquhart (1987), *Hard examples for resolution*, Journal of the ACM 34(1):209–219,
  `doi:10.1145/7531.8928`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBL23DualRailCircResAndTseitinCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize (countEq removeFirst negLit dedupLits mem_dedupLits)
open PNP.MaxSATResolutionCore
open PNP.MaxResWeakeningAndCompleteness
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append)
open PNP.CircularResolutionFlowCore
open PNP.BBL23WeightedPolynomialCalculusCore
open PNP.Urquhart87ExpanderTseitinCore (UrqGraph VertexCharge EdgeAssign totalCharge IsOddCharge
  vertexParity vertexParity_add vertexParity_zero singleEdgeAssign sum_vertexParity_eq_edgeBoundary
  sum_vertexParity_univ localParityClause localParityClause_eval_iff vertexTseitinClauses
  vertexTseitinClauses_eval_iff tseitinCNF tseitinCNF_eval_iff tseitinCNF_clause_width_le
  tseitinCNF_card_le tseitin_unsat_of_odd_charge EdgeWalk
  tseitin_flip_path_satisfies_except_endpoints zmod2_add_self zmod2_eq_zero_or_one
  zmod2_ne_iff_eq_add_one)
open PNP.Urquhart87ResolutionClauseWidthCore (ResStep ResStepValid ResDeriv ResProof resProof_sound)
open PNP.Urquhart87TseitinExpResLBTheorem (canonicalOddCharge canonicalOddCharge_isOdd
  urquhart87_expander_tseitin_exp_res_lb urquhart87_exists_linear_expander_family
  urquhart87_infinite_hard_cnf_family)

/-- Disambiguated alias for `Urquhart87ExpanderTseitinCore.Lit` (`(var, val : ZMod 2)`). -/
abbrev UrqLit (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.Lit m

/-- Disambiguated alias for `Urquhart87ExpanderTseitinCore.Clause` (`Finset (UrqLit m)`). -/
abbrev UrqClause (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.Clause m

/-- Disambiguated alias for `Urquhart87ExpanderTseitinCore.CNF` (`Finset (UrqClause m)`). -/
abbrev UrqCNF (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.CNF m

noncomputable section

/-! ## Section 1: Structural Helpers, Tagged Clauses, & Signed `wPC_{F_q, Z}` Macros -/

private theorem perm_by_count {α : Type} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (x : α), l₁.count x = l₂.count x) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-- Transport the initial multiset of a `WPCZDeriv` along a propositional equality. -/
def wpczCastLeft {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) (d : WPCZDeriv H L₀ L₁) : WPCZDeriv H L₀' L₁ :=
  h ▸ d

/-- `wpczCastLeft` preserves step count identically. -/
@[simp] theorem wpczCastLeft_size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) (d : WPCZDeriv H L₀ L₁) : (wpczCastLeft h d).size = d.size := by
  cases h; rfl

/-- `wpczCastLeft` preserves `IsSplitOnly`. -/
theorem wpczCastLeft_isSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) {d : WPCZDeriv H L₀ L₁} (hd : d.IsSplitOnly) :
    (wpczCastLeft h d).IsSplitOnly := by
  cases h; exact hd

/-- Transport the final multiset of a `WPCZDeriv` along a propositional equality. -/
def wpczCastRight {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') (d : WPCZDeriv H L₀ L₁) : WPCZDeriv H L₀ L₁' :=
  h ▸ d

/-- `wpczCastRight` preserves step count identically. -/
@[simp] theorem wpczCastRight_size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') (d : WPCZDeriv H L₀ L₁) : (wpczCastRight h d).size = d.size := by
  cases h; rfl

/-- `wpczCastRight` preserves `IsSplitOnly`. -/
theorem wpczCastRight_isSplitOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') {d : WPCZDeriv H L₀ L₁} (hd : d.IsSplitOnly) :
    (wpczCastRight h d).IsSplitOnly := by
  cases h; exact hd

/-- `WPCNDeriv.castLeft` preserves `IsSumOnly`. -/
theorem wpcnCastLeft_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₀' L₁ : List (WPoly Fq σ)}
    (h : L₀' = L₀) {d : WPCNDeriv H L₀ L₁} (hd : d.IsSumOnly) :
    (d.castLeft h).IsSumOnly := by
  cases h; exact hd

/-- `WPCNDeriv.castRight` preserves `IsSumOnly`. -/
theorem wpcnCastRight_isSumOnly {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {L₀ L₁ L₁' : List (WPoly Fq σ)}
    (h : L₁ = L₁') {d : WPCNDeriv H L₀ L₁} (hd : d.IsSumOnly) :
    (d.castRight h).IsSumOnly := by
  cases h; exact hd

/-- Step count of `wpcZ_intro_cancel_pair` is `2`. -/
@[simp] theorem wpcZ_intro_cancel_pair_size {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) (p : MvPolynomial σ Fq) (w : Int)
    (rest : List (WPoly Fq σ)) :
    (wpcZ_intro_cancel_pair H p w rest).size = 2 := rfl

/-- Unscale `[C c * f, w]` (`c ≠ 0`) to `[f, w]` for **arbitrary signed weight `w ∈ ℤ`** inside
`wPC_{F_q, Z}` in `3` `IsSplitOnly` steps, using `WPCZStep.split` on `C c⁻¹` and `[BBL23-E0]`
`FoldUnfoldStep.zeroPolyFold w`. -/
def wpcZ_unscale_nonzero {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) {c : Fq} (hc : c ≠ 0)
    (f : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨MvPolynomial.C c * f, w⟩ :: rest) (⟨f, w⟩ :: rest) :=
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hpow1 : (c⁻¹) ^ (Fintype.card Fq - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one c⁻¹ hcinv
  have hmul_eq : (MvPolynomial.C c * f) * MvPolynomial.C c⁻¹ = f := by
    calc (MvPolynomial.C c * f) * MvPolynomial.C c⁻¹
        = MvPolynomial.C (c * c⁻¹) * f := by rw [map_mul]; ring
      _ = f := by rw [mul_inv_cancel₀ hc, map_one, one_mul]
  have hcomp_eq : (MvPolynomial.C c * f) *
      (MvPolynomial.C c⁻¹ ^ (Fintype.card Fq - 1) - 1) = 0 := by
    rw [← map_pow, hpow1, map_one, sub_self, mul_zero]
  have hrhs_eq : (⟨(MvPolynomial.C c * f) * MvPolynomial.C c⁻¹, w⟩ ::
      ⟨(MvPolynomial.C c * f) * (MvPolynomial.C c⁻¹ ^ (Fintype.card Fq - 1) - 1), w⟩ :: rest) =
      (⟨f, w⟩ :: ⟨0, w⟩ :: rest) := by
    rw [hmul_eq, hcomp_eq]
  have hp : (⟨f, w⟩ :: ⟨0, w⟩ :: rest).Perm (⟨0, w⟩ :: ⟨f, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  let d_tail : WPCZDeriv H (⟨f, w⟩ :: ⟨0, w⟩ :: rest) (⟨f, w⟩ :: rest) :=
    .step (.foldUnfold (.perm hp))
      (.step (.foldUnfold (.zeroPolyFold w _))
        (.refl _))
  .step (.split (MvPolynomial.C c * f) (MvPolynomial.C c⁻¹) w rest)
    (wpczCastLeft hrhs_eq d_tail)

/-- `wpcZ_unscale_nonzero` has step count `3` and is strictly `IsSplitOnly`. -/
theorem wpcZ_unscale_nonzero_spec {Fq σ : Type} [Field Fq] [Fintype Fq]
    (H : Set (MvPolynomial σ Fq)) {c : Fq} (hc : c ≠ 0)
    (f : MvPolynomial σ Fq) (w : Int) (rest : List (WPoly Fq σ)) :
    (wpcZ_unscale_nonzero H hc f w rest).size = 3 ∧
      (wpcZ_unscale_nonzero H hc f w rest).IsSplitOnly := by
  dsimp only [wpcZ_unscale_nonzero]
  refine ⟨?_, ?_⟩
  · simp [WPCZDeriv.size]
  · refine ⟨trivial, wpczCastLeft_isSplitOnly _ ?_⟩
    exact ⟨trivial, trivial, trivial⟩

/-- Encode a list of signed canonical clauses `(C, w)` into twin-variable weighted polynomials
`⟨twinClausePoly C.lits, w⟩`. -/
@[reducible] def encodeTagged (Fq : Type) [CommRing Fq] {n : Nat}
    (ts : List (CClause n × Int)) : List (WPoly Fq (TwinVar n)) :=
  ts.map (fun cw => ⟨twinClausePoly (Fq := Fq) cw.1.lits, cw.2⟩)

/-- `encodeTagged` distributes over list append. -/
@[simp] theorem encodeTagged_append (Fq : Type) [CommRing Fq] {n : Nat}
    (ts₁ ts₂ : List (CClause n × Int)) :
    encodeTagged Fq (ts₁ ++ ts₂) = encodeTagged Fq ts₁ ++ encodeTagged Fq ts₂ :=
  List.map_append

/-- Signed net weight of canonical clause `C` in a tagged list `ts`. -/
def taggedNetWeight {n : Nat} (ts : List (CClause n × Int)) (C : CClause n) : Int :=
  intSum ts (fun cw => if cw.1 = C then cw.2 else 0)

/-- `taggedNetWeight` on the empty list is `0`. -/
@[simp] theorem taggedNetWeight_nil {n : Nat} (C : CClause n) :
    taggedNetWeight ([] : List (CClause n × Int)) C = 0 :=
  intSum_nil _

/-- `taggedNetWeight` on `cw :: rest`. -/
@[simp] theorem taggedNetWeight_cons {n : Nat} (cw : CClause n × Int)
    (rest : List (CClause n × Int)) (C : CClause n) :
    taggedNetWeight (cw :: rest) C =
      (if cw.1 = C then cw.2 else 0) + taggedNetWeight rest C :=
  intSum_cons cw rest _

/-- `taggedNetWeight` adds over list concatenation. -/
theorem taggedNetWeight_append {n : Nat} (ts₁ ts₂ : List (CClause n × Int)) (C : CClause n) :
    taggedNetWeight (ts₁ ++ ts₂) C = taggedNetWeight ts₁ C + taggedNetWeight ts₂ C :=
  intSum_append ts₁ ts₂ _

/-- **Unified Signed Canonical-Clause Split Macro (`wpcZ_signed_split_cclause`):**
For ANY signed weight `w ∈ ℤ`, derives
`[(base.insert ⟨v, true⟩, w), (base.insert ⟨v, false⟩, w), (base, -w)]` from the empty premise in
`10` `IsSplitOnly` steps of `wPC_{F_q, Z}`:
- at `w = +flow`, simulates `CircResRule.split base v`;
- at `w = -flow`, simulates `CircResRule.symRes base v` (`-(-flow) = +flow`) via `[BBL23-E0]`. -/
def wpcZ_signed_split_cclause {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (v : Fin n) (w : Int) (rest : List (WPoly Fq (TwinVar n))) :
    WPCZDeriv (H_twin Fq n) rest
      (encodeTagged Fq
        [(base.insert ⟨v, true⟩, w), (base.insert ⟨v, false⟩, w), (base, -w)] ++ rest) := by
  let H := H_twin Fq n
  let P := twinClausePoly (Fq := Fq) base.lits
  let l_pos : Lit n := ⟨v, true⟩
  let l_neg : Lit n := ⟨v, false⟩
  let zl := twinLitPoly (Fq := Fq) l_pos
  let P_pos := twinClausePoly (Fq := Fq) (base.insert l_pos).lits
  let P_neg := twinClausePoly (Fq := Fq) (base.insert l_neg).lits
  let T := P * (zl ^ (Fintype.card Fq - 1) - 1)
  have heq_pos : HEquiv H (P * zl) P_pos := by
    have h1 : P * zl = twinClausePoly (Fq := Fq) (base.lits ++ [l_pos]) := by
      rw [twinClausePoly_append]; simp [P, zl, twinClausePoly]
    rw [h1]
    exact hEquiv_twinClausePoly_of_mem_iff fun x => by
      simp [CClause.mem_insert, List.mem_append, or_comm]
  have heq_comp : HEquiv H T (MvPolynomial.C (-1 : Fq) * P_neg) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    dsimp only [T, P, zl, P_neg]
    simp only [map_mul, map_sub, map_pow, map_one, map_neg, eval_twinClausePoly]
    have hins : Clause.eval (base.insert l_neg).lits a =
        (l_neg.eval a || Clause.eval base.lits a) :=
      CClause.eval_insert l_neg base a
    rw [hins, eval_twinLitPoly]
    have hneg_ev : l_neg.eval a = !l_pos.eval a := by
      dsimp [l_pos, l_neg, Lit.eval]; cases a v <;> rfl
    rw [hneg_ev]
    cases Clause.eval base.lits a <;> cases l_pos.eval a
    · simp [FiniteField.pow_card_sub_one_eq_one (1 : Fq) one_ne_zero]
    · simp [zero_pow_card_sub_one Fq]
    · simp
    · simp
  have hneg1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let tail₀ := ⟨P, -w⟩ :: rest
  have hp1 : (⟨P_pos, w⟩ :: ⟨T, w⟩ :: tail₀).Perm (⟨T, w⟩ :: ⟨P_pos, w⟩ :: tail₀) :=
    List.Perm.swap _ _ tail₀
  have hp2 : (⟨P_neg, w⟩ :: ⟨P_pos, w⟩ :: tail₀).Perm (⟨P_pos, w⟩ :: ⟨P_neg, w⟩ :: tail₀) :=
    List.Perm.swap _ _ tail₀
  exact (wpcZ_intro_cancel_pair H P w rest).append
    (.step (.split P zl w tail₀)
      (.step (.hEquiv (P * zl) P_pos w (⟨T, w⟩ :: tail₀) heq_pos)
        (.step (.foldUnfold (.perm hp1))
          (.step (.hEquiv T (MvPolynomial.C (-1 : Fq) * P_neg) w (⟨P_pos, w⟩ :: tail₀) heq_comp)
            ((wpcZ_unscale_nonzero H hneg1 P_neg w (⟨P_pos, w⟩ :: tail₀)).append
              (.step (.foldUnfold (.perm hp2)) (.refl _)))))))

/-- `wpcZ_signed_split_cclause` takes `10` steps and is strictly `IsSplitOnly`. -/
theorem wpcZ_signed_split_cclause_spec {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (v : Fin n) (w : Int) (rest : List (WPoly Fq (TwinVar n))) :
    (wpcZ_signed_split_cclause base v w rest).size = 10 ∧
      (wpcZ_signed_split_cclause base v w rest).IsSplitOnly := by
  have hunsc := wpcZ_unscale_nonzero_spec (H_twin Fq n)
    (neg_ne_zero.mpr (one_ne_zero : (1 : Fq) ≠ 0))
    (twinClausePoly (Fq := Fq) (base.insert ⟨v, false⟩).lits) w
    (⟨twinClausePoly (Fq := Fq) (base.insert ⟨v, true⟩).lits, w⟩ ::
      ⟨twinClausePoly (Fq := Fq) base.lits, -w⟩ :: rest)
  dsimp only [wpcZ_signed_split_cclause]
  refine ⟨?_, ?_⟩
  · simp only [WPCZDeriv.size_append, wpcZ_intro_cancel_pair_size, WPCZDeriv.size]
    rw [hunsc.1]
  · refine WPCZDeriv.isSplitOnly_append (wpcZ_intro_cancel_pair_flags _ _ _ _).2 ?_
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    exact WPCZDeriv.isSplitOnly_append hunsc.2 ⟨trivial, trivial⟩

/-- Non-negatively weighted slack item produced by `CircResRule.weaken base l` at flow `flow`. -/
def weakenSlackItem (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (l : Lit n) (flow : Nat) : WPoly Fq (TwinVar n) :=
  ⟨twinClausePoly (Fq := Fq) base.lits *
    (twinLitPoly (Fq := Fq) l ^ (Fintype.card Fq - 1) - 1), (flow : Int)⟩

/-- `weakenSlackItem` always has non-negative weight `(flow : Int) ≥ 0`. -/
theorem weakenSlackItem_weight_nonneg (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (l : Lit n) (flow : Nat) :
    0 ≤ (weakenSlackItem Fq base l flow).weight :=
  Int.natCast_nonneg flow

/-- Derivation emitting `[(base.insert l, +flow), (base, -flow)]` and `weakenSlackItem` from `rest`
in `5` `IsSplitOnly` steps. -/
def wpcZ_emit_weaken {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (l : Lit n) (flow : Nat) (rest : List (WPoly Fq (TwinVar n))) :
    WPCZDeriv (H_twin Fq n) rest
      (encodeTagged Fq [(base.insert l, (flow : Int)), (base, -(flow : Int))] ++
        (weakenSlackItem Fq base l flow :: rest)) := by
  let H := H_twin Fq n
  let w : Int := (flow : Int)
  let P := twinClausePoly (Fq := Fq) base.lits
  let zl := twinLitPoly (Fq := Fq) l
  let P_ins := twinClausePoly (Fq := Fq) (base.insert l).lits
  let sl := weakenSlackItem Fq base l flow
  have heq_ins : HEquiv H (P * zl) P_ins := by
    have h1 : P * zl = twinClausePoly (Fq := Fq) (base.lits ++ [l]) := by
      rw [twinClausePoly_append]; simp [P, zl, twinClausePoly]
    rw [h1]
    exact hEquiv_twinClausePoly_of_mem_iff fun x => by
      simp [CClause.mem_insert, List.mem_append, or_comm]
  have hp : (⟨P_ins, w⟩ :: sl :: ⟨P, -w⟩ :: rest).Perm
      (⟨P_ins, w⟩ :: ⟨P, -w⟩ :: sl :: rest) :=
    List.Perm.cons _ (List.Perm.swap _ _ rest)
  exact (wpcZ_intro_cancel_pair H P w rest).append
    (.step (.split P zl w (⟨P, -w⟩ :: rest))
      (.step (.hEquiv (P * zl) P_ins w (sl :: ⟨P, -w⟩ :: rest) heq_ins)
        (.step (.foldUnfold (.perm hp)) (.refl _))))

/-- `wpcZ_emit_weaken` takes `5` steps and is strictly `IsSplitOnly`. -/
theorem wpcZ_emit_weaken_spec {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    (base : CClause n) (l : Lit n) (flow : Nat) (rest : List (WPoly Fq (TwinVar n))) :
    (wpcZ_emit_weaken base l flow rest).size = 5 ∧
      (wpcZ_emit_weaken base l flow rest).IsSplitOnly := by
  dsimp only [wpcZ_emit_weaken]
  refine ⟨?_, WPCZDeriv.isSplitOnly_append (wpcZ_intro_cancel_pair_flags _ _ _ _).2 ?_⟩
  · simp [WPCZDeriv.size_append, wpcZ_intro_cancel_pair_size, WPCZDeriv.size]
  · exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## Section 2: Axiom-Pool Withdrawal, Tagged Consolidation, & `CircRes` Simulation -/

/-- Encode an available axiom budget pool `pool : List (Clause n × Nat)` as weighted polynomials. -/
@[reducible] def encodeAxiomPool (Fq : Type) [CommRing Fq] {n : Nat}
    (pool : List (Clause n × Nat)) : List (WPoly Fq (TwinVar n)) :=
  pool.map (fun cb => ⟨twinClausePoly (Fq := Fq) cb.1, (cb.2 : Int)⟩)

/-- Every remaining entry in `encodeAxiomPool` carries a non-negative `Nat` weight. -/
theorem encodeAxiomPool_nonneg (Fq : Type) [CommRing Fq] {n : Nat}
    (pool : List (Clause n × Nat)) :
    AllNonnegWeights (encodeAxiomPool Fq pool) := by
  induction pool with
  | nil => exact allNonnegWeights_nil
  | cons cb rest ih =>
      exact (allNonnegWeights_cons _ _).mpr ⟨Int.natCast_nonneg cb.2, ih⟩

/-- Total available budget for raw clause `c₀` across `pool`. -/
def poolBudget {n : Nat} (pool : List (Clause n × Nat)) (c₀ : Clause n) : Nat :=
  natSum pool (fun cb => if cb.1 = c₀ then cb.2 else 0)

/-- `poolBudget` on `[]` is `0`. -/
@[simp] theorem poolBudget_nil {n : Nat} (c₀ : Clause n) :
    poolBudget ([] : List (Clause n × Nat)) c₀ = 0 := rfl

/-- `poolBudget` on `cb :: rest`. -/
@[simp] theorem poolBudget_cons {n : Nat} (cb : Clause n × Nat)
    (rest : List (Clause n × Nat)) (c₀ : Clause n) :
    poolBudget (cb :: rest) c₀ =
      (if cb.1 = c₀ then cb.2 else 0) + poolBudget rest c₀ := rfl

/-- Total flow assigned to `CircResRule.axiomRule c` across `steps`. -/
def axiomFlowFor {n : Nat} (steps : List (CircResStep n)) (c : Clause n) : Nat :=
  natSum steps (fun s => if s.rule = .axiomRule c then s.flow else 0)

/-- `axiomFlowFor` on `[]` is `0`. -/
@[simp] theorem axiomFlowFor_nil {n : Nat} (c : Clause n) :
    axiomFlowFor ([] : List (CircResStep n)) c = 0 := rfl

/-- `axiomFlowFor` on `s :: rest`. -/
@[simp] theorem axiomFlowFor_cons {n : Nat} (s : CircResStep n)
    (rest : List (CircResStep n)) (c : Clause n) :
    axiomFlowFor (s :: rest) c =
      (if s.rule = .axiomRule c then s.flow else 0) + axiomFlowFor rest c := rfl

/-- Certified withdrawal of `need` units of raw clause `c₀` from `pool`. -/
structure WithdrawResult (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (c₀ : Clause n) (pool : List (Clause n × Nat)) (need : Nat) where
  -- Updated remaining axiom pool after withdrawing `need` units of `c₀`.
  newPool : List (Clause n × Nat)
  -- `wPC_{F_q, Z}` derivation emitting `(CClause.ofClause c₀, need)` alongside `newPool`.
  deriv : WPCZDeriv (H_twin Fq n) (encodeAxiomPool Fq pool)
    (encodeTagged Fq [(CClause.ofClause c₀, (need : Int))] ++ encodeAxiomPool Fq newPool)
  -- Length of the axiom pool is preserved.
  len_eq : newPool.length = pool.length
  -- Exact per-clause budget update.
  budget_eq : ∀ c : Clause n, poolBudget newPool c =
    if c = c₀ then poolBudget pool c - need else poolBudget pool c
  -- Linear step-count bound independent of `need`.
  size_le : deriv.size ≤ 6 * pool.length + 1
  -- Purely `IsSplitOnly` (`0` `sum` steps).
  splitOnly : deriv.IsSplitOnly

/-- Withdraw `need` units of raw clause `c₀` from `pool`, canonicalizing `c₀` to
`(CClause.ofClause c₀, (need : Int))` in `≤ 6 * pool.length + 1` `IsSplitOnly` steps. -/
def wpcZ_withdraw_axiomPool (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (c₀ : Clause n) (pool : List (Clause n × Nat)) (need : Nat)
    (hbudget : need ≤ poolBudget pool c₀) :
    WithdrawResult Fq c₀ pool need := by
  induction pool generalizing need with
  | nil =>
      have h0 : need = 0 := by simpa using hbudget
      subst h0
      let P_can := twinClausePoly (Fq := Fq) (CClause.ofClause c₀).lits
      let d : WPCZDeriv (H_twin Fq n) [] [⟨P_can, 0⟩] :=
        .step (.foldUnfold (.zeroWeightUnfold P_can [])) (.refl _)
      exact
        { newPool := []
          deriv := d
          len_eq := rfl
          budget_eq := fun c => by simp
          size_le := by simp [d, WPCZDeriv.size]
          splitOnly := ⟨trivial, trivial⟩ }
  | cons cb rest ih =>
      rcases cb with ⟨c, rem⟩
      let H := H_twin Fq n
      by_cases hc : c = c₀
      · subst hc
        let P_can := twinClausePoly (Fq := Fq) (CClause.ofClause c).lits
        let take := min need rem
        let keep := rem - take
        let need' := need - take
        have hrem_split : (take : Int) + (keep : Int) = (rem : Int) := by omega
        have hneed_split : (take : Int) + (need' : Int) = (need : Int) := by omega
        have hneed'_le : need' ≤ poolBudget rest c := by
          simp only [poolBudget_cons, ↓reduceIte] at hbudget
          omega
        let sub := ih need' hneed'_le
        let P_raw := twinClausePoly (Fq := Fq) c
        have heq_can : HEquiv H P_raw P_can :=
          hEquiv_twinClausePoly_of_mem_iff fun l => (CClause.mem_ofClause c l).symm
        let item_take : WPoly Fq (TwinVar n) := ⟨P_can, (take : Int)⟩
        let item_keep : WPoly Fq (TwinVar n) := ⟨P_raw, (keep : Int)⟩
        let item_need' : WPoly Fq (TwinVar n) := ⟨P_can, (need' : Int)⟩
        let ctx : List (WPoly Fq (TwinVar n)) := [item_take, item_keep]
        have hp_to_ctx :
            (item_take :: item_keep :: encodeAxiomPool Fq rest).Perm
              (encodeAxiomPool Fq rest ++ ctx) :=
          perm_by_count fun _ => by
            simp only [ctx, List.count_append, List.count_cons, List.count_nil]; omega
        let d_ctx := sub.deriv.addContext ctx
        have hp_from_ctx :
            ((encodeTagged Fq [(CClause.ofClause c, (need' : Int))] ++
                encodeAxiomPool Fq sub.newPool) ++ ctx).Perm
            (item_take :: item_need' :: item_keep :: encodeAxiomPool Fq sub.newPool) :=
          perm_by_count fun _ => by
            simp only [encodeTagged, ctx, item_need', P_can, List.map_cons, List.map_nil,
              List.count_append, List.count_cons, List.count_nil]; omega
        let d_unfold : WPCZDeriv H
            (⟨P_raw, ((take : Int) + (keep : Int))⟩ :: encodeAxiomPool Fq rest)
            (⟨P_raw, (take : Int)⟩ :: item_keep :: encodeAxiomPool Fq rest) :=
          .step (.foldUnfold (.unfold P_raw (take : Int) (keep : Int) (encodeAxiomPool Fq rest)))
            (.refl _)
        have hlhs_eq : encodeAxiomPool Fq ((c, rem) :: rest) =
            ⟨P_raw, ((take : Int) + (keep : Int))⟩ :: encodeAxiomPool Fq rest := by
          simp [encodeAxiomPool, P_raw, hrem_split]
        have hrhs_eq :
            (⟨P_can, (take : Int) + (need' : Int)⟩ :: item_keep ::
              encodeAxiomPool Fq sub.newPool) =
            (encodeTagged Fq [(CClause.ofClause c, (need : Int))] ++
              encodeAxiomPool Fq ((c, keep) :: sub.newPool)) := by
          simp [encodeTagged, encodeAxiomPool, P_can, item_keep, P_raw, hneed_split]
        let d_fold_tail : WPCZDeriv H
            (⟨P_can, (take : Int) + (need' : Int)⟩ :: item_keep :: encodeAxiomPool Fq sub.newPool)
            (encodeTagged Fq [(CClause.ofClause c, (need : Int))] ++
              encodeAxiomPool Fq ((c, keep) :: sub.newPool)) :=
          wpczCastRight hrhs_eq (.refl _)
        let d_tot : WPCZDeriv H (encodeAxiomPool Fq ((c, rem) :: rest))
            (encodeTagged Fq [(CClause.ofClause c, (need : Int))] ++
              encodeAxiomPool Fq ((c, keep) :: sub.newPool)) :=
          (wpczCastLeft hlhs_eq d_unfold).append
            ((WPCZDeriv.step (.hEquiv P_raw P_can (take : Int) _ heq_can)
                (.step (.foldUnfold (.perm hp_to_ctx)) d_ctx)).append
              (.step (.foldUnfold (.perm hp_from_ctx))
                (.step (.foldUnfold (.fold P_can (take : Int) (need' : Int) _)) d_fold_tail)))
        refine
          { newPool := (c, keep) :: sub.newPool
            deriv := d_tot
            len_eq := by simp [sub.len_eq]
            budget_eq := ?_
            size_le := ?_
            splitOnly := ?_ }
        · intro d_c
          by_cases hd : d_c = c
          · subst hd
            simp only [poolBudget_cons, ↓reduceIte, sub.budget_eq d_c]
            omega
          · have hcd : c ≠ d_c := Ne.symm hd
            simp [poolBudget_cons, hd, hcd, sub.budget_eq d_c]
        · have hsub_sz := sub.size_le
          dsimp only [d_tot, d_unfold, d_ctx, d_fold_tail]
          simp only [WPCZDeriv.size_append, wpczCastLeft_size, wpczCastRight_size,
            WPCZDeriv.size_addContext, WPCZDeriv.size, List.length_cons]
          omega
        · refine WPCZDeriv.isSplitOnly_append
            (wpczCastLeft_isSplitOnly _ ⟨trivial, trivial⟩) ?_
          refine WPCZDeriv.isSplitOnly_append ?_ ?_
          · exact ⟨trivial, trivial, WPCZDeriv.isSplitOnly_addContext ctx sub.splitOnly⟩
          · exact ⟨trivial, trivial, wpczCastRight_isSplitOnly _ trivial⟩
      · have hneed_le : need ≤ poolBudget rest c₀ := by
          simpa [poolBudget_cons, hc] using hbudget
        let sub := ih need hneed_le
        let headItem : WPoly Fq (TwinVar n) := ⟨twinClausePoly (Fq := Fq) c, (rem : Int)⟩
        have hp_to : (headItem :: encodeAxiomPool Fq rest).Perm
            (encodeAxiomPool Fq rest ++ [headItem]) :=
          perm_by_count fun _ => by
            simp only [List.count_append, List.count_cons, List.count_nil]; omega
        let d_ctx := sub.deriv.addContext [headItem]
        have hp_back :
            ((encodeTagged Fq [(CClause.ofClause c₀, (need : Int))] ++
                encodeAxiomPool Fq sub.newPool) ++ [headItem]).Perm
            (encodeTagged Fq [(CClause.ofClause c₀, (need : Int))] ++
              encodeAxiomPool Fq ((c, rem) :: sub.newPool)) :=
          perm_by_count fun _ => by
            simp only [encodeTagged, encodeAxiomPool, headItem, List.map_cons, List.map_nil,
              List.count_append, List.count_cons, List.count_nil]; omega
        let d_tot : WPCZDeriv H (encodeAxiomPool Fq ((c, rem) :: rest))
            (encodeTagged Fq [(CClause.ofClause c₀, (need : Int))] ++
              encodeAxiomPool Fq ((c, rem) :: sub.newPool)) :=
          .step (.foldUnfold (.perm hp_to))
            (d_ctx.append (.step (.foldUnfold (.perm hp_back)) (.refl _)))
        refine
          { newPool := (c, rem) :: sub.newPool
            deriv := d_tot
            len_eq := by simp [sub.len_eq]
            budget_eq := ?_
            size_le := ?_
            splitOnly := ?_ }
        · intro d_c
          by_cases hd : d_c = c₀
          · subst hd
            simp [poolBudget_cons, hc, sub.budget_eq d_c]
          · simp [poolBudget_cons, hd, sub.budget_eq d_c]
        · have hsub_sz := sub.size_le
          dsimp only [d_tot, d_ctx]
          simp only [WPCZDeriv.size_append, WPCZDeriv.size_addContext, WPCZDeriv.size,
            List.length_cons]
          omega
        · refine ⟨trivial, WPCZDeriv.isSplitOnly_append ?_ ⟨trivial, trivial⟩⟩
          exact WPCZDeriv.isSplitOnly_addContext [headItem] sub.splitOnly

/-- Certified state after emitting one or more `CircResStep`s into `(tagged, pool, slack)`. -/
structure CircEmitResult (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (initTagged : List (CClause n × Int))
    (initPool : List (Clause n × Nat))
    (initSlack : List (WPoly Fq (TwinVar n)))
    (steps : List (CircResStep n)) where
  -- Accumulated signed canonical clauses.
  tagged : List (CClause n × Int)
  -- Remaining axiom pool.
  pool : List (Clause n × Nat)
  -- Non-negatively weighted weakening slack items.
  slack : List (WPoly Fq (TwinVar n))
  -- `wPC_{F_q, Z}` derivation from initial state to final state.
  deriv : WPCZDeriv (H_twin Fq n)
    (encodeTagged Fq initTagged ++ encodeAxiomPool Fq initPool ++ initSlack)
    (encodeTagged Fq tagged ++ encodeAxiomPool Fq pool ++ slack)
  -- At most `3` tagged entries emitted per `CircResStep`.
  tagged_len_le : tagged.length ≤ initTagged.length + 3 * steps.length
  -- Pool length invariant.
  pool_len_eq : pool.length = initPool.length
  -- Non-negativity of all slack weights.
  slack_nonneg : AllNonnegWeights slack
  -- Exact signed flow-balance accounting at every canonical clause `C`.
  net_eq : ∀ C : CClause n,
    taggedNetWeight tagged C = netFlow steps C + taggedNetWeight initTagged C
  -- Exact per-clause axiom-budget deduction.
  budget_eq : ∀ c : Clause n,
    poolBudget pool c = poolBudget initPool c - axiomFlowFor steps c
  -- Step count bound independent of flow magnitude.
  size_le : deriv.size ≤ (6 * initPool.length + 12) * steps.length
  -- Strictly `IsSplitOnly` (`0` `sum` steps).
  splitOnly : deriv.IsSplitOnly

/-- Emit a single `CircResStep` into `(tagged, pool, slack)` in `≤ 6 * pool.length + 12`
`IsSplitOnly` steps of `wPC_{F_q, Z}`. -/
def wpcZ_emit_one_circStep (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (s : CircResStep n)
    (tagged : List (CClause n × Int))
    (pool : List (Clause n × Nat))
    (slack : List (WPoly Fq (TwinVar n)))
    (hslack : AllNonnegWeights slack)
    (hbud : ∀ c : Clause n, axiomFlowFor [s] c ≤ poolBudget pool c) :
    CircEmitResult Fq tagged pool slack [s] := by
  let H := H_twin Fq n
  let cur := encodeTagged Fq tagged ++ encodeAxiomPool Fq pool ++ slack
  rcases s with ⟨rule, flow⟩
  cases rule with
  | axiomRule c₀ =>
      have hneed : flow ≤ poolBudget pool c₀ := by
        have h := hbud c₀
        simp only [axiomFlowFor_cons, axiomFlowFor_nil, ↓reduceIte, Nat.add_zero] at h
        exact h
      let wres := wpcZ_withdraw_axiomPool Fq c₀ pool flow hneed
      let ctx := encodeTagged Fq tagged ++ slack
      have hp_in : cur.Perm (encodeAxiomPool Fq pool ++ ctx) :=
        perm_by_count fun _ => by
          simp only [cur, ctx, List.count_append]; omega
      let d_ctx := wres.deriv.addContext ctx
      let tagged' : List (CClause n × Int) := (CClause.ofClause c₀, (flow : Int)) :: tagged
      have hp_out :
          ((encodeTagged Fq [(CClause.ofClause c₀, (flow : Int))] ++
              encodeAxiomPool Fq wres.newPool) ++ ctx).Perm
          (encodeTagged Fq tagged' ++ encodeAxiomPool Fq wres.newPool ++ slack) :=
        perm_by_count fun _ => by
          simp only [ctx, tagged', encodeTagged, List.map_cons, List.map_nil,
            List.count_append, List.count_cons, List.count_nil]; omega
      let d_tot : WPCZDeriv H cur
          (encodeTagged Fq tagged' ++ encodeAxiomPool Fq wres.newPool ++ slack) :=
        .step (.foldUnfold (.perm hp_in))
          (d_ctx.append (.step (.foldUnfold (.perm hp_out)) (.refl _)))
      refine
        { tagged := tagged'
          pool := wres.newPool
          slack := slack
          deriv := d_tot
          tagged_len_le := by simp [tagged']
          pool_len_eq := wres.len_eq
          slack_nonneg := hslack
          net_eq := ?_
          budget_eq := ?_
          size_le := ?_
          splitOnly := ?_ }
      · intro C
        rw [taggedNetWeight_cons, netFlow_singleton_axiom]
      · intro c
        rw [wres.budget_eq c]
        by_cases hc : c = c₀
        · subst hc; simp
        · have hne : CircResRule.axiomRule c₀ ≠ CircResRule.axiomRule c := fun h =>
            hc (CircResRule.axiomRule.inj h).symm
          simp [hc, hne]
      · have hw_sz := wres.size_le
        dsimp only [d_tot, d_ctx]
        simp only [WPCZDeriv.size_append, WPCZDeriv.size_addContext, WPCZDeriv.size,
          List.length_singleton, Nat.mul_one]
        omega
      · refine ⟨trivial, WPCZDeriv.isSplitOnly_append ?_ ⟨trivial, trivial⟩⟩
        exact WPCZDeriv.isSplitOnly_addContext ctx wres.splitOnly
  | split base v =>
      let w : Int := (flow : Int)
      let d_sp := wpcZ_signed_split_cclause (Fq := Fq) base v w cur
      have hsp_spec := wpcZ_signed_split_cclause_spec (Fq := Fq) base v w cur
      let newTags : List (CClause n × Int) :=
        [(base.insert ⟨v, true⟩, w), (base.insert ⟨v, false⟩, w), (base, -w)]
      let tagged' := newTags ++ tagged
      have heq_rhs : encodeTagged Fq newTags ++ cur =
          encodeTagged Fq tagged' ++ encodeAxiomPool Fq pool ++ slack := by
        simp [cur, tagged', encodeTagged_append, List.append_assoc]
      let d_tot := wpczCastRight heq_rhs d_sp
      refine
        { tagged := tagged'
          pool := pool
          slack := slack
          deriv := d_tot
          tagged_len_le := by simp [tagged', newTags]
          pool_len_eq := rfl
          slack_nonneg := hslack
          net_eq := ?_
          budget_eq := fun c => by simp
          size_le := ?_
          splitOnly := wpczCastRight_isSplitOnly _ hsp_spec.2 }
      · intro C
        rw [taggedNetWeight_append, netFlow_singleton_split]
        simp only [newTags, taggedNetWeight_cons, taggedNetWeight_nil, w]
        split_ifs <;> omega
      · rw [wpczCastRight_size, hsp_spec.1, List.length_singleton, Nat.mul_one]
        omega
  | symRes base v =>
      let w : Int := -((flow : Int))
      let d_sp := wpcZ_signed_split_cclause (Fq := Fq) base v w cur
      have hsp_spec := wpcZ_signed_split_cclause_spec (Fq := Fq) base v w cur
      let newTags : List (CClause n × Int) :=
        [(base.insert ⟨v, true⟩, w), (base.insert ⟨v, false⟩, w), (base, -w)]
      let tagged' := newTags ++ tagged
      have heq_rhs : encodeTagged Fq newTags ++ cur =
          encodeTagged Fq tagged' ++ encodeAxiomPool Fq pool ++ slack := by
        simp [cur, tagged', encodeTagged_append, List.append_assoc]
      let d_tot := wpczCastRight heq_rhs d_sp
      refine
        { tagged := tagged'
          pool := pool
          slack := slack
          deriv := d_tot
          tagged_len_le := by simp [tagged', newTags]
          pool_len_eq := rfl
          slack_nonneg := hslack
          net_eq := ?_
          budget_eq := fun c => by simp
          size_le := ?_
          splitOnly := wpczCastRight_isSplitOnly _ hsp_spec.2 }
      · intro C
        rw [taggedNetWeight_append, netFlow_singleton_symRes]
        simp only [newTags, taggedNetWeight_cons, taggedNetWeight_nil, w]
        split_ifs <;> omega
      · rw [wpczCastRight_size, hsp_spec.1, List.length_singleton, Nat.mul_one]
        omega
  | weaken base l =>
      let sl := weakenSlackItem Fq base l flow
      let d_wk := wpcZ_emit_weaken (Fq := Fq) base l flow cur
      have hwk_spec := wpcZ_emit_weaken_spec (Fq := Fq) base l flow cur
      let newTags : List (CClause n × Int) :=
        [(base.insert l, (flow : Int)), (base, -((flow : Int)))]
      let tagged' := newTags ++ tagged
      let slack' := sl :: slack
      have hp_out :
          (encodeTagged Fq newTags ++ (sl :: cur)).Perm
          (encodeTagged Fq tagged' ++ encodeAxiomPool Fq pool ++ slack') :=
        perm_by_count fun _ => by
          simp only [cur, tagged', slack', encodeTagged_append, List.count_append,
            List.count_cons]; omega
      let d_tot := d_wk.append (.step (.foldUnfold (.perm hp_out)) (.refl _))
      have hslack' : AllNonnegWeights slack' :=
        (allNonnegWeights_cons _ _).mpr ⟨weakenSlackItem_weight_nonneg Fq base l flow, hslack⟩
      refine
        { tagged := tagged'
          pool := pool
          slack := slack'
          deriv := d_tot
          tagged_len_le := by simp [tagged', newTags]
          pool_len_eq := rfl
          slack_nonneg := hslack'
          net_eq := ?_
          budget_eq := fun c => by simp
          size_le := ?_
          splitOnly := WPCZDeriv.isSplitOnly_append hwk_spec.2 ⟨trivial, trivial⟩ }
      · intro C
        rw [taggedNetWeight_append, netFlow_singleton_weaken]
        simp only [newTags, taggedNetWeight_cons, taggedNetWeight_nil]
        split_ifs <;> omega
      · dsimp only [d_tot]
        rw [WPCZDeriv.size_append, hwk_spec.1, WPCZDeriv.size, WPCZDeriv.size,
          List.length_singleton, Nat.mul_one]
        omega

/-- Emit an arbitrary list of `CircResStep`s sequentially into `(tagged, pool, slack)` in
`≤ (6 * pool.length + 12) * steps.length` `IsSplitOnly` steps of `wPC_{F_q, Z}`. -/
def wpcZ_emit_circSteps_acc (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (steps : List (CircResStep n))
    (tagged : List (CClause n × Int))
    (pool : List (Clause n × Nat))
    (slack : List (WPoly Fq (TwinVar n)))
    (hslack : AllNonnegWeights slack)
    (hbud : ∀ c : Clause n, axiomFlowFor steps c ≤ poolBudget pool c) :
    CircEmitResult Fq tagged pool slack steps := by
  induction steps generalizing tagged pool slack with
  | nil =>
      exact
        { tagged := tagged
          pool := pool
          slack := slack
          deriv := .refl _
          tagged_len_le := by simp
          pool_len_eq := rfl
          slack_nonneg := hslack
          net_eq := fun C => by simp
          budget_eq := fun c => by simp
          size_le := by simp [WPCZDeriv.size]
          splitOnly := trivial }
  | cons s rest ih =>
      have hbud_s : ∀ c : Clause n, axiomFlowFor [s] c ≤ poolBudget pool c := by
        intro c
        have hc := hbud c
        simp only [axiomFlowFor_cons, axiomFlowFor_nil] at hc ⊢
        omega
      let step1 := wpcZ_emit_one_circStep Fq s tagged pool slack hslack hbud_s
      have hbud_rest : ∀ c : Clause n, axiomFlowFor rest c ≤ poolBudget step1.pool c := by
        intro c
        have hc := hbud c
        rw [step1.budget_eq c]
        simp only [axiomFlowFor_cons, axiomFlowFor_nil] at hc ⊢
        omega
      let step2 := ih step1.tagged step1.pool step1.slack step1.slack_nonneg hbud_rest
      refine
        { tagged := step2.tagged
          pool := step2.pool
          slack := step2.slack
          deriv := step1.deriv.append step2.deriv
          tagged_len_le := ?_
          pool_len_eq := step2.pool_len_eq.trans step1.pool_len_eq
          slack_nonneg := step2.slack_nonneg
          net_eq := ?_
          budget_eq := ?_
          size_le := ?_
          splitOnly := WPCZDeriv.isSplitOnly_append step1.splitOnly step2.splitOnly }
      · have h1 := step1.tagged_len_le
        have h2 := step2.tagged_len_le
        simp only [List.length_cons, List.length_nil] at h1 h2 ⊢
        omega
      · intro C
        rw [step2.net_eq C, step1.net_eq C, netFlow_cons s rest C]
        omega
      · intro c
        rw [step2.budget_eq c, step1.budget_eq c]
        simp only [axiomFlowFor_cons, axiomFlowFor_nil]
        omega
      · have hs1 := step1.size_le
        have hs2 := step2.size_le
        rw [step1.pool_len_eq] at hs2
        rw [WPCZDeriv.size_append]
        simp only [List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_one,
          Nat.mul_zero, Nat.add_zero] at hs1 hs2 ⊢
        omega

/-- Filtering `ts` by `cw.1 ≠ C` leaves `taggedNetWeight · D` unchanged for every `D ≠ C` and zeroes
it at `C`. -/
theorem taggedNetWeight_filter_ne {n : Nat} (ts : List (CClause n × Int)) (C D : CClause n) :
    taggedNetWeight (ts.filter (fun cw => decide (cw.1 ≠ C))) D =
      if D = C then 0 else taggedNetWeight ts D := by
  induction ts with
  | nil => simp
  | cons cw rest ih =>
      by_cases hcw : cw.1 = C
      · have hfilt : decide (cw.1 ≠ C) = false := decide_eq_false (not_not.mpr hcw)
        simp only [List.filter_cons, hfilt, Bool.false_eq_true, ↓reduceIte, ih,
          taggedNetWeight_cons]
        by_cases hDC : D = C
        · subst hDC; simp [hcw]
        · have hne : cw.1 ≠ D := fun h => hDC (h.symm.trans hcw)
          simp [hDC, hne]
      · have hfilt : decide (cw.1 ≠ C) = true := decide_eq_true hcw
        simp only [List.filter_cons, hfilt, ↓reduceIte, taggedNetWeight_cons, ih]
        by_cases hDC : D = C
        · subst hDC; simp [hcw]
        · simp [hDC]

/-- Fold all occurrences of canonical clause `C` inside `encodeTagged Fq ts` into a single head pair
`⟨twinClausePoly C.lits, taggedNetWeight ts C⟩` followed by the remaining non-`C` entries in
`≤ 3 * ts.length + 1` structural (`IsSplitOnly`) steps. -/
def wpcZ_fold_one_cclause (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (C : CClause n) (ts : List (CClause n × Int)) :
    { d : WPCZDeriv (H_twin Fq n)
        (encodeTagged Fq ts)
        (⟨twinClausePoly (Fq := Fq) C.lits, taggedNetWeight ts C⟩ ::
          encodeTagged Fq (ts.filter (fun cw => decide (cw.1 ≠ C)))) //
      d.size ≤ 3 * ts.length + 1 ∧ d.IsSplitOnly } := by
  induction ts with
  | nil =>
      let P := twinClausePoly (Fq := Fq) C.lits
      let d : WPCZDeriv (H_twin Fq n) [] [⟨P, 0⟩] :=
        .step (.foldUnfold (.zeroWeightUnfold P [])) (.refl _)
      refine ⟨wpczCastRight (by simp [P]) d, ?_, wpczCastRight_isSplitOnly _ ⟨trivial, trivial⟩⟩
      rw [wpczCastRight_size]
      dsimp [d, WPCZDeriv.size]
      omega
  | cons dw rest ih =>
      rcases dw with ⟨D, w⟩
      obtain ⟨d_sub, hsz_sub, hsp_sub⟩ := ih
      let headItem : WPoly Fq (TwinVar n) := ⟨twinClausePoly (Fq := Fq) D.lits, w⟩
      let rem := rest.filter (fun cw => decide (cw.1 ≠ C))
      let P_C := twinClausePoly (Fq := Fq) C.lits
      let W_rest := taggedNetWeight rest C
      have hp_to : (headItem :: encodeTagged Fq rest).Perm
          (encodeTagged Fq rest ++ [headItem]) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_ctx := d_sub.addContext [headItem]
      have hp_back :
          ((⟨P_C, W_rest⟩ :: encodeTagged Fq rem) ++ [headItem]).Perm
          (headItem :: ⟨P_C, W_rest⟩ :: encodeTagged Fq rem) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_pre : WPCZDeriv (H_twin Fq n) (encodeTagged Fq ((D, w) :: rest))
          (headItem :: ⟨P_C, W_rest⟩ :: encodeTagged Fq rem) :=
        .step (.foldUnfold (.perm hp_to))
          (d_ctx.append (.step (.foldUnfold (.perm hp_back)) (.refl _)))
      have hsp_pre : d_pre.IsSplitOnly :=
        ⟨trivial, WPCZDeriv.isSplitOnly_append
          (WPCZDeriv.isSplitOnly_addContext [headItem] hsp_sub) ⟨trivial, trivial⟩⟩
      by_cases hDC : D = C
      · subst hDC
        have hfilt : ((D, w) :: rest).filter (fun cw => decide (cw.1 ≠ D)) = rem := by
          simp [rem]
        have hw_eq : w + W_rest = taggedNetWeight ((D, w) :: rest) D := by
          simp [W_rest]
        let d_fold : WPCZDeriv (H_twin Fq n)
            (⟨P_C, w⟩ :: ⟨P_C, W_rest⟩ :: encodeTagged Fq rem)
            (⟨P_C, w + W_rest⟩ :: encodeTagged Fq rem) :=
          .step (.foldUnfold (.fold P_C w W_rest (encodeTagged Fq rem))) (.refl _)
        have hrhs : (⟨P_C, w + W_rest⟩ :: encodeTagged Fq rem) =
            (⟨P_C, taggedNetWeight ((D, w) :: rest) D⟩ ::
              encodeTagged Fq (((D, w) :: rest).filter (fun cw => decide (cw.1 ≠ D)))) := by
          rw [hw_eq, hfilt]
        let d_tot := d_pre.append (wpczCastRight hrhs d_fold)
        refine ⟨d_tot, ?_,
          WPCZDeriv.isSplitOnly_append hsp_pre (wpczCastRight_isSplitOnly _ ⟨trivial, trivial⟩)⟩
        dsimp only [d_tot, d_pre, d_ctx, d_fold]
        simp only [WPCZDeriv.size_append, wpczCastRight_size, WPCZDeriv.size_addContext,
          WPCZDeriv.size, List.length_cons]
        omega
      · have hfilt : ((D, w) :: rest).filter (fun cw => decide (cw.1 ≠ C)) = (D, w) :: rem := by
          simp [rem, hDC]
        have hw_eq : W_rest = taggedNetWeight ((D, w) :: rest) C := by
          simp [W_rest, hDC]
        have hp_swap : (headItem :: ⟨P_C, W_rest⟩ :: encodeTagged Fq rem).Perm
            (⟨P_C, W_rest⟩ :: headItem :: encodeTagged Fq rem) :=
          List.Perm.swap _ _ _
        let d_swap : WPCZDeriv (H_twin Fq n)
            (headItem :: ⟨P_C, W_rest⟩ :: encodeTagged Fq rem)
            (⟨P_C, W_rest⟩ :: headItem :: encodeTagged Fq rem) :=
          .step (.foldUnfold (.perm hp_swap)) (.refl _)
        have hrhs : (⟨P_C, W_rest⟩ :: headItem :: encodeTagged Fq rem) =
            (⟨P_C, taggedNetWeight ((D, w) :: rest) C⟩ ::
              encodeTagged Fq (((D, w) :: rest).filter (fun cw => decide (cw.1 ≠ C)))) := by
          rw [hw_eq, hfilt]; rfl
        let d_tot := d_pre.append (wpczCastRight hrhs d_swap)
        refine ⟨d_tot, ?_,
          WPCZDeriv.isSplitOnly_append hsp_pre (wpczCastRight_isSplitOnly _ ⟨trivial, trivial⟩)⟩
        dsimp only [d_tot, d_pre, d_ctx, d_swap]
        simp only [WPCZDeriv.size_append, wpczCastRight_size, WPCZDeriv.size_addContext,
          WPCZDeriv.size, List.length_cons]
        omega

/-- Result of consolidating a non-negatively balanced tagged clause list into an `AllNonnegWeights`
multiset of weighted polynomials. -/
structure ConsolidateTaggedResult (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (ts : List (CClause n × Int)) (bound : Nat) where
  -- Consolidated non-negatively weighted polynomials.
  out : List (WPoly Fq (TwinVar n))
  -- Structural `wPC_{F_q, Z}` derivation from `encodeTagged Fq ts` to `out`.
  deriv : WPCZDeriv (H_twin Fq n) (encodeTagged Fq ts) out
  -- Every output polynomial has `0 ≤ weight`.
  out_nonneg : AllNonnegWeights out
  -- Quadratic step-count bound in `bound ≥ ts.length`.
  size_le : deriv.size ≤ (3 * ts.length + 3) * bound
  -- Strictly `IsSplitOnly`.
  splitOnly : deriv.IsSplitOnly

/-- Consolidate any tagged list `ts` (`ts.length ≤ bound`) whose per-clause net weight is
non-negative (`∀ D, 0 ≤ taggedNetWeight ts D`) into an `AllNonnegWeights` list in
`≤ (3 * ts.length + 3) * bound` structural (`IsSplitOnly`) steps. -/
def wpcZ_consolidate_nonneg_tagged (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    (bound : Nat) (ts : List (CClause n × Int))
    (hlen : ts.length ≤ bound)
    (hnn : ∀ D : CClause n, 0 ≤ taggedNetWeight ts D) :
    ConsolidateTaggedResult Fq ts bound := by
  induction bound generalizing ts with
  | zero =>
      cases ts with
      | nil =>
          exact
            { out := []
              deriv := .refl []
              out_nonneg := allNonnegWeights_nil
              size_le := Nat.le_refl 0
              splitOnly := trivial }
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases ts with
      | nil =>
          exact
            { out := []
              deriv := .refl []
              out_nonneg := allNonnegWeights_nil
              size_le := Nat.zero_le _
              splitOnly := trivial }
      | cons cw rest =>
          rcases cw with ⟨C, w⟩
          let ts := (C, w) :: rest
          obtain ⟨d_one, hsz_one, hsp_one⟩ := wpcZ_fold_one_cclause Fq C ts
          let rem := ts.filter (fun cw => decide (cw.1 ≠ C))
          have hrem_eq : rem = rest.filter (fun cw => decide (cw.1 ≠ C)) := by
            simp [rem, ts]
          have hrem_len_rest : rem.length ≤ rest.length := by
            rw [hrem_eq]; exact List.length_filter_le _ _
          have hrem_len_k : rem.length ≤ k := by
            simp only [List.length_cons] at hlen
            omega
          have hrem_nn : ∀ D : CClause n, 0 ≤ taggedNetWeight rem D := by
            intro D
            rw [taggedNetWeight_filter_ne]
            split_ifs
            · exact Int.le_refl 0
            · exact hnn D
          let sub := ih rem hrem_len_k hrem_nn
          let headC : WPoly Fq (TwinVar n) :=
            ⟨twinClausePoly (Fq := Fq) C.lits, taggedNetWeight ts C⟩
          have hp_to : (headC :: encodeTagged Fq rem).Perm (encodeTagged Fq rem ++ [headC]) :=
            perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
          let d_ctx := sub.deriv.addContext [headC]
          have hp_back : (sub.out ++ [headC]).Perm (headC :: sub.out) :=
            perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
          let d_tot : WPCZDeriv (H_twin Fq n) (encodeTagged Fq ts) (headC :: sub.out) :=
            d_one.append
              (.step (.foldUnfold (.perm hp_to))
                (d_ctx.append (.step (.foldUnfold (.perm hp_back)) (.refl _))))
          have hout_nn : AllNonnegWeights (headC :: sub.out) :=
            (allNonnegWeights_cons _ _).mpr ⟨hnn C, sub.out_nonneg⟩
          refine
            { out := headC :: sub.out
              deriv := d_tot
              out_nonneg := hout_nn
              size_le := ?_
              splitOnly := ?_ }
          · have hsub_sz := sub.size_le
            have hts_ge : rem.length ≤ ts.length := Nat.le_trans hrem_len_rest (Nat.le_succ _)
            have hmul_le : (3 * rem.length + 3) * k ≤ (3 * ts.length + 3) * k :=
              Nat.mul_le_mul_right k (by omega)
            dsimp only [d_tot, d_ctx]
            simp only [WPCZDeriv.size_append, WPCZDeriv.size_addContext, WPCZDeriv.size]
            calc d_one.size + (1 + (sub.deriv.size + (1 + 0)))
                ≤ (3 * ts.length + 3) + (3 * ts.length + 3) * k := by omega
              _ = (3 * ts.length + 3) * (k + 1) := by ring
          · refine WPCZDeriv.isSplitOnly_append hsp_one ?_
            exact ⟨trivial, WPCZDeriv.isSplitOnly_append
              (WPCZDeriv.isSplitOnly_addContext [headC] sub.splitOnly) ⟨trivial, trivial⟩⟩

/-- **Master Parametric `CircResProof` Simulation (`wpcZ_simulates_circResProof_from_pool`):**
From any initial axiom pool `pool` covering `axiomFlowFor π.steps`, compiles `π : CircResProof cnf`
into a pure-`IsSplitOnly` `WPCZProofOf (H_twin Fq n) (encodeAxiomPool Fq pool) ⟨1, 1⟩` of size
`≤ 27 * π.size ^ 2 + (6 * pool.length + 36) * π.size + 4`, completely independent of flow
magnitudes. -/
def wpcZ_simulates_circResProof_from_pool (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    {cnf : CNF n} (π : CircResProof cnf)
    (pool : List (Clause n × Nat))
    (hbud : ∀ c : Clause n, axiomFlowFor π.steps c ≤ poolBudget pool c) :
    { prf : WPCZProofOf (H_twin Fq n) (encodeAxiomPool Fq pool) ⟨1, 1⟩ //
      prf.size ≤ 27 * π.size ^ 2 + (6 * pool.length + 36) * π.size + 4 ∧
      prf.deriv.IsSplitOnly } := by
  let H := H_twin Fq n
  have hinit_eq : encodeAxiomPool Fq pool =
      encodeTagged Fq [] ++ encodeAxiomPool Fq pool ++ [] := by
    simp [encodeTagged]
  let em := wpcZ_emit_circSteps_acc Fq π.steps [] pool [] allNonnegWeights_nil hbud
  let d_emit : WPCZDeriv H (encodeAxiomPool Fq pool)
      (encodeTagged Fq em.tagged ++ (encodeAxiomPool Fq em.pool ++ em.slack)) :=
    wpczCastRight (by simp [List.append_assoc]) (wpczCastLeft hinit_eq em.deriv)
  let tailCtx := encodeAxiomPool Fq em.pool ++ em.slack
  have htailCtx_nn : AllNonnegWeights tailCtx :=
    (allNonnegWeights_append _ _).mpr ⟨encodeAxiomPool_nonneg Fq em.pool, em.slack_nonneg⟩
  obtain ⟨d_bot, hsz_bot, hsp_bot⟩ := wpcZ_fold_one_cclause Fq (CClause.empty n) em.tagged
  let rem₀ := em.tagged.filter (fun cw => decide (cw.1 ≠ CClause.empty n))
  have hbot_poly : twinClausePoly (Fq := Fq) (CClause.empty n).lits = 1 := rfl
  let F_bot : Int := taggedNetWeight em.tagged (CClause.empty n)
  have hF_bot_eq : F_bot = netFlow π.steps (CClause.empty n) := by
    dsimp only [F_bot]
    rw [em.net_eq (CClause.empty n), taggedNetWeight_nil, add_zero]
  have hF_bot_ge1 : 1 ≤ F_bot := by
    rw [hF_bot_eq]
    dsimp only [netFlow]
    have hlt := π.empty_net_pos
    omega
  have hrem₀_nn : ∀ D : CClause n, 0 ≤ taggedNetWeight rem₀ D := by
    intro D
    rw [taggedNetWeight_filter_ne]
    split_ifs with hD
    · exact Int.le_refl 0
    · rw [em.net_eq D, taggedNetWeight_nil, add_zero]
      dsimp only [netFlow]
      have hbal := π.nonempty_balanced D hD
      omega
  have hrem₀_len : rem₀.length ≤ em.tagged.length := List.length_filter_le _ _
  let consRes := wpcZ_consolidate_nonneg_tagged Fq em.tagged.length rem₀ hrem₀_len hrem₀_nn
  let botItem : WPoly Fq (TwinVar n) := ⟨1, F_bot⟩
  have hbot_eq : (⟨twinClausePoly (Fq := Fq) (CClause.empty n).lits, F_bot⟩ ::
      encodeTagged Fq rem₀) = (botItem :: encodeTagged Fq rem₀) := by
    rw [hbot_poly]
  let d_bot' := wpczCastRight hbot_eq d_bot
  have hp_to : (botItem :: encodeTagged Fq rem₀).Perm (encodeTagged Fq rem₀ ++ [botItem]) :=
    perm_by_count fun _ => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  let d_cons_ctx := consRes.deriv.addContext [botItem]
  have hp_back : (consRes.out ++ [botItem]).Perm (botItem :: consRes.out) :=
    perm_by_count fun _ => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  let d_tag : WPCZDeriv H (encodeTagged Fq em.tagged) (botItem :: consRes.out) :=
    d_bot'.append
      (.step (.foldUnfold (.perm hp_to))
        (d_cons_ctx.append (.step (.foldUnfold (.perm hp_back)) (.refl _))))
  let d_tag_full : WPCZDeriv H
      (encodeTagged Fq em.tagged ++ tailCtx)
      ((botItem :: consRes.out) ++ tailCtx) :=
    d_tag.addContext tailCtx
  have hunf_eq : (1 : Int) + (F_bot - 1) = F_bot := by omega
  have hF_sub_nn : 0 ≤ F_bot - 1 := by omega
  let restFinal : List (WPoly Fq (TwinVar n)) :=
    ⟨1, F_bot - 1⟩ :: (consRes.out ++ tailCtx)
  have hrestFinal_nn : AllNonnegWeights restFinal :=
    (allNonnegWeights_cons _ _).mpr
      ⟨hF_sub_nn, (allNonnegWeights_append _ _).mpr ⟨consRes.out_nonneg, htailCtx_nn⟩⟩
  have hmid_eq : ((botItem :: consRes.out) ++ tailCtx) =
      (⟨1, (1 : Int) + (F_bot - 1)⟩ :: (consRes.out ++ tailCtx)) := by
    simp [botItem, hunf_eq]
  let d_unf : WPCZDeriv H ((botItem :: consRes.out) ++ tailCtx)
      (⟨1, 1⟩ :: restFinal) :=
    wpczCastLeft hmid_eq
      (.step (.foldUnfold (.unfold 1 1 (F_bot - 1) (consRes.out ++ tailCtx))) (.refl _))
  let d_all := d_emit.append (d_tag_full.append d_unf)
  refine ⟨⟨restFinal, d_all, hrestFinal_nn⟩, ?_, ?_⟩
  · have hem_sz := em.size_le
    have htag_len : em.tagged.length ≤ 3 * π.size := by
      have h := em.tagged_len_le
      simpa [CircResProof.size] using h
    have hrem_le : rem₀.length ≤ 3 * π.size := Nat.le_trans hrem₀_len htag_len
    have hcons_sz : consRes.deriv.size ≤ 27 * π.size ^ 2 + 9 * π.size := by
      calc consRes.deriv.size
          ≤ (3 * rem₀.length + 3) * em.tagged.length := consRes.size_le
        _ ≤ (3 * (3 * π.size) + 3) * (3 * π.size) :=
            Nat.mul_le_mul (by omega) htag_len
        _ = 27 * π.size ^ 2 + 9 * π.size := by ring
    have hbot_sz : d_bot.size ≤ 9 * π.size + 1 := by omega
    dsimp only [WPCZProofOf.size, d_all, d_emit, d_tag_full, d_tag, d_bot', d_cons_ctx, d_unf,
      CircResProof.size] at hem_sz hcons_sz hbot_sz ⊢
    simp only [WPCZDeriv.size_append, wpczCastLeft_size, wpczCastRight_size,
      WPCZDeriv.size_addContext, WPCZDeriv.size, Nat.add_mul] at hem_sz ⊢
    omega
  · refine WPCZDeriv.isSplitOnly_append
      (wpczCastRight_isSplitOnly _ (wpczCastLeft_isSplitOnly _ em.splitOnly)) ?_
    refine WPCZDeriv.isSplitOnly_append ?_ (wpczCastLeft_isSplitOnly _ ⟨trivial, trivial⟩)
    refine WPCZDeriv.isSplitOnly_addContext tailCtx ?_
    refine WPCZDeriv.isSplitOnly_append (wpczCastRight_isSplitOnly _ hsp_bot) ?_
    exact ⟨trivial, WPCZDeriv.isSplitOnly_append
      (WPCZDeriv.isSplitOnly_addContext [botItem] consRes.splitOnly) ⟨trivial, trivial⟩⟩

/-- Uniform `M`-scaled twin-variable encoding of `cnf` (`[M(C), M]` for each `C ∈ cnf`). -/
def scaledTwinEncodeCNF (Fq : Type) [CommRing Fq] {n : Nat} (M : Nat) (cnf : CNF n) :
    List (WPoly Fq (TwinVar n)) :=
  encodeAxiomPool Fq (cnf.map (fun c => (c, M)))

/-- At `M = 1`, `scaledTwinEncodeCNF Fq 1 cnf` coincides syntactically with `twinEncodeCNF Fq cnf`. -/
theorem scaledTwinEncodeCNF_one_eq (Fq : Type) [CommRing Fq] {n : Nat} (cnf : CNF n) :
    scaledTwinEncodeCNF Fq 1 cnf = twinEncodeCNF Fq cnf := by
  simp [scaledTwinEncodeCNF, encodeAxiomPool, twinEncodeCNF, List.map_map]

private theorem poolBudget_uniform {n : Nat} (cnf : CNF n) (M : Nat) (c₀ : Clause n) :
    poolBudget (cnf.map (fun c => (c, M))) c₀ = countEq cnf c₀ * M := by
  induction cnf with
  | nil => simp [countEq]
  | cons c rest ih =>
      simp only [List.map_cons, poolBudget_cons, countEq, ih]
      split_ifs with h
      · ring
      · have hne : c₀ ≠ c := Ne.symm h
        simp [h, hne]

private theorem one_le_countEq_of_mem {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (hx : x ∈ xs) : 1 ≤ countEq xs x := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
      dsimp only [countEq]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp
      · have := ih hmem
        split_ifs <;> omega

private theorem axiomFlowFor_le_totalFlow {n : Nat} {cnf : CNF n} (π : CircResProof cnf)
    (c : Clause n) : axiomFlowFor π.steps c ≤ π.totalFlow := by
  dsimp only [axiomFlowFor, CircResProof.totalFlow]
  exact natSum_le_natSum fun s _ => by split_ifs <;> omega

private theorem axiomFlowFor_eq_zero_of_not_mem {n : Nat} {cnf : CNF n} (π : CircResProof cnf)
    {c : Clause n} (hc : c ∉ cnf) : axiomFlowFor π.steps c = 0 := by
  dsimp only [axiomFlowFor]
  refine natSum_zero_of_all fun s hs => ?_
  split_ifs with hr
  · exfalso
    have hv := π.axioms_valid s hs
    rw [hr] at hv
    dsimp only [CircResRule.isValid] at hv
    exact hc (of_decide_eq_true hv)
  · rfl

/-- **Unconditional All-Field `IsSplitOnly` Simulation of Flow-Balanced `CircRes` in `wPC_{F_q, Z}`
(`wpcZ_simulates_circResProof_scaled`, Bonacina–Bonet–Levy Section 5):**
For **every** finite field `Fq` and **every** flow-balanced `π : CircResProof cnf` (even with
directed cycles and exponentially large flows), `wPC_{F_q, Z}` derives `[1, 1]` from
`scaledTwinEncodeCNF Fq π.totalFlow cnf` in `≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4`
pure-`IsSplitOnly` steps — completely independent of `π.totalFlow`. -/
def wpcZ_simulates_circResProof_scaled (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    {cnf : CNF n} (π : CircResProof cnf) :
    { prf : WPCZProofOf (H_twin Fq n) (scaledTwinEncodeCNF Fq π.totalFlow cnf) ⟨1, 1⟩ //
      prf.size ≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4 ∧
      prf.deriv.IsSplitOnly } := by
  let pool := cnf.map (fun c => (c, π.totalFlow))
  have hbud : ∀ c : Clause n, axiomFlowFor π.steps c ≤ poolBudget pool c := by
    intro c
    rw [poolBudget_uniform]
    by_cases hc : c ∈ cnf
    · calc axiomFlowFor π.steps c
          ≤ 1 * π.totalFlow := by rw [Nat.one_mul]; exact axiomFlowFor_le_totalFlow π c
        _ ≤ countEq cnf c * π.totalFlow :=
            Nat.mul_le_mul_right _ (one_le_countEq_of_mem hc)
    · rw [axiomFlowFor_eq_zero_of_not_mem π hc]
      exact Nat.zero_le _
  obtain ⟨prf, hsz, hsp⟩ := wpcZ_simulates_circResProof_from_pool Fq π pool hbud
  have hplen : pool.length = cnf.length := List.length_map _
  rw [hplen] at hsz
  exact ⟨prf, hsz, hsp⟩

/-- **Unit-Axiom-Budget `CircRes` Simulation Directly from `twinEncodeCNF Fq cnf`
(`wpcZ_simulates_circResProof_unitAxioms`):**
Whenever `π : CircResProof cnf` uses each axiom clause `c` with total axiom flow at most its
multiplicity `countEq cnf c` (while internal cyclic inference steps may carry arbitrarily huge
flows), `wPC_{F_q, Z}` derives `[1, 1]` **directly from `twinEncodeCNF Fq cnf`** in
`≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4` pure-`IsSplitOnly` steps. -/
def wpcZ_simulates_circResProof_unitAxioms (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat}
    {cnf : CNF n} (π : CircResProof cnf)
    (hunit : ∀ c : Clause n, axiomFlowFor π.steps c ≤ countEq cnf c) :
    { prf : WPCZProofOf (H_twin Fq n) (twinEncodeCNF Fq cnf) ⟨1, 1⟩ //
      prf.size ≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4 ∧
      prf.deriv.IsSplitOnly } := by
  let pool := cnf.map (fun c => (c, 1))
  have hbud : ∀ c : Clause n, axiomFlowFor π.steps c ≤ poolBudget pool c := by
    intro c
    rw [poolBudget_uniform, Nat.mul_one]
    exact hunit c
  obtain ⟨prf, hsz, hsp⟩ := wpcZ_simulates_circResProof_from_pool Fq π pool hbud
  have hplen : pool.length = cnf.length := List.length_map _
  rw [hplen] at hsz
  have henc : twinEncodeCNF Fq cnf = encodeAxiomPool Fq pool :=
    (scaledTwinEncodeCNF_one_eq Fq cnf).symm
  exact ⟨⟨prf.rest, wpczCastLeft henc prf.deriv, prf.rest_nonneg⟩,
    by simpa [WPCZProofOf.size] using hsz,
    wpczCastLeft_isSplitOnly henc hsp⟩

/-! ## Section 3: Connected Components & General Multi-Component `Proposition 5.1` (`Tseitin(G, σ)`) -/

/-- Connected component of vertex `u` in multigraph `G`: all vertices `v` reachable from `u` by an
undirected `EdgeWalk`. -/
def compOf (G : UrqGraph) (u : Fin G.numV) : Finset (Fin G.numV) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun v => Nonempty (EdgeWalk G u v))

/-- Membership characterization for `compOf G u`. -/
theorem mem_compOf_iff (G : UrqGraph) (u v : Fin G.numV) :
    v ∈ compOf G u ↔ Nonempty (EdgeWalk G u v) := by
  classical
  simp [compOf]

/-- Every vertex belongs to its own connected component (`EdgeWalk.nil`). -/
theorem mem_compOf_self (G : UrqGraph) (u : Fin G.numV) : u ∈ compOf G u :=
  (mem_compOf_iff G u u).mpr ⟨.nil u⟩

/-- Two vertices share the same connected component iff one is reachable from the other. -/
theorem compOf_eq_iff_mem (G : UrqGraph) (u v : Fin G.numV) :
    compOf G u = compOf G v ↔ v ∈ compOf G u := by
  constructor
  · intro h
    rw [h]
    exact mem_compOf_self G v
  · intro hv
    obtain ⟨p_uv⟩ := (mem_compOf_iff G u v).mp hv
    ext w
    simp only [mem_compOf_iff]
    exact ⟨fun ⟨p_uw⟩ => ⟨p_uv.reverse.append p_uw⟩,
      fun ⟨p_vw⟩ => ⟨p_uv.append p_vw⟩⟩

/-- Every connected component `compOf G u` has empty edge boundary `∂(compOf G u) = ∅`. -/
theorem edgeBoundary_compOf_eq_empty (G : UrqGraph) (u : Fin G.numV) :
    G.edgeBoundary (compOf G u) = ∅ := by
  ext e
  simp only [UrqGraph.mem_edgeBoundary, Finset.notMem_empty, iff_false, not_or, not_and]
  constructor
  · intro h1 h2
    obtain ⟨p⟩ := (mem_compOf_iff G u _).mp h1
    exact h2 ((mem_compOf_iff G u _).mpr
      ⟨p.append (.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _))⟩)
  · intro h1 h2
    obtain ⟨p⟩ := (mem_compOf_iff G u _).mp h2
    exact h1 ((mem_compOf_iff G u _).mpr
      ⟨p.append (.cons e (Or.inr ⟨rfl, rfl⟩) (.nil _))⟩)

/-- The set of all connected components of `G`. -/
def components (G : UrqGraph) : Finset (Finset (Fin G.numV)) :=
  Finset.univ.image (compOf G)

/-- The set of odd-charge connected components of `(G, σ)`. -/
def oddComponents (G : UrqGraph) (σ : VertexCharge G.numV) : Finset (Finset (Fin G.numV)) :=
  (components G).filter (fun C => (∑ v ∈ C, σ v) = 1)

/-- Number `c` of connected components of `G` with odd total vertex charge (`∑_{v ∈ C} σ(v) = 1`),
as in Proposition 5.1 of Bonacina–Bonet–Levy. -/
def oddComponentCount (G : UrqGraph) (σ : VertexCharge G.numV) : Nat :=
  (oddComponents G σ).card

/-- On any connected graph with odd total charge, `oddComponentCount G σ = 1`. -/
theorem oddComponentCount_eq_one_of_connected_odd {G : UrqGraph} (hconn : G.IsConnected)
    {σ : VertexCharge G.numV} (hodd : IsOddCharge G σ) :
    oddComponentCount G σ = 1 := by
  have hpos : 0 < G.numV := by
    by_contra h0
    have hsum0 : totalCharge G σ = 0 := by
      unfold totalCharge
      have : (Finset.univ : Finset (Fin G.numV)) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun v => by have := v.isLt; omega⟩
      rw [this, Finset.sum_empty]
    exact absurd (hsum0.symm.trans hodd) (by decide)
  let v0 : Fin G.numV := ⟨0, hpos⟩
  have huniv : ∀ u : Fin G.numV, compOf G u = Finset.univ := fun u => by
    ext w
    simp only [mem_compOf_iff, Finset.mem_univ, iff_true]
    exact hconn u w
  have hcomp : components G = {Finset.univ} := by
    ext C
    simp only [components, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ => hu.symm.trans (huniv u), fun hC => ⟨v0, (huniv v0).trans hC.symm⟩⟩
  have hoddC : oddComponents G σ = {Finset.univ} := by
    dsimp only [oddComponents]
    rw [hcomp]
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hodd⟩⟩
  dsimp only [oddComponentCount]
  rw [hoddC, Finset.card_singleton]

/-- Canonical minimum-index representative predicate for a connected component: `u` has the smallest
vertex index among all vertices reachable from `u`. -/
def IsCompRep (G : UrqGraph) (u : Fin G.numV) : Prop :=
  ∀ v ∈ compOf G u, u.val ≤ v.val

/-- Ordered duplicate-free list of canonical representatives of all odd-charge connected components
of `(G, σ)`. -/
def oddCompReps (G : UrqGraph) (σ : VertexCharge G.numV) : List (Fin G.numV) :=
  letI := Classical.propDecidable
  (List.finRange G.numV).filter
    (fun u => decide (IsCompRep G u ∧ (∑ v ∈ compOf G u, σ v) = 1))

/-- `oddCompReps G σ` is duplicate-free (`Nodup`). -/
theorem nodup_oddCompReps (G : UrqGraph) (σ : VertexCharge G.numV) :
    (oddCompReps G σ).Nodup := by
  classical
  exact (List.nodup_finRange G.numV).filter _

/-- Two canonical component representatives yielding the same component are equal. -/
theorem eq_of_isCompRep_compOf_eq {G : UrqGraph} {u₁ u₂ : Fin G.numV}
    (h₁ : IsCompRep G u₁) (h₂ : IsCompRep G u₂) (heq : compOf G u₁ = compOf G u₂) :
    u₁ = u₂ := by
  have hle1 : u₁.val ≤ u₂.val := h₁ u₂ (heq ▸ mem_compOf_self G u₂)
  have hle2 : u₂.val ≤ u₁.val := h₂ u₁ (heq.symm ▸ mem_compOf_self G u₁)
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

/-- Exact length agreement: `(oddCompReps G σ).length = oddComponentCount G σ`. -/
theorem length_oddCompReps_eq (G : UrqGraph) (σ : VertexCharge G.numV) :
    (oddCompReps G σ).length = oddComponentCount G σ := by
  classical
  let repSet : Finset (Fin G.numV) :=
    Finset.univ.filter (fun u => IsCompRep G u ∧ (∑ v ∈ compOf G u, σ v) = 1)
  have hlen_card : (oddCompReps G σ).length = repSet.card := by
    have htoFin : (oddCompReps G σ).toFinset = repSet := by
      ext u
      simp [oddCompReps, repSet, List.mem_finRange]
    rw [← htoFin, List.toFinset_card_of_nodup (nodup_oddCompReps G σ)]
  rw [hlen_card]
  dsimp only [oddComponentCount]
  refine Finset.card_bij (fun u _ => compOf G u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, _, hsum⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, hsum⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    exact eq_of_isCompRep_compOf_eq (Finset.mem_filter.mp hu₁).2.1
      (Finset.mem_filter.mp hu₂).2.1 heq
  · intro C hC
    obtain ⟨hC_comp, hsum⟩ := Finset.mem_filter.mp hC
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC_comp
    let u := (compOf G w).min' ⟨w, mem_compOf_self G w⟩
    have hu_mem : u ∈ compOf G w := Finset.min'_mem (compOf G w) ⟨w, mem_compOf_self G w⟩
    have hcomp_eq : compOf G u = compOf G w := ((compOf_eq_iff_mem G w u).mpr hu_mem).symm
    have hrep : IsCompRep G u := by
      intro v hv
      rw [hcomp_eq] at hv
      exact Fin.le_iff_val_le_val.mp (Finset.min'_le (compOf G w) v hv)
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hrep, ?_⟩, hcomp_eq⟩
    rwa [hcomp_eq]

/-- Ordered duplicate-free vertex list of the connected component of `u`. -/
def compVertList (G : UrqGraph) (u : Fin G.numV) : List (Fin G.numV) :=
  letI := Classical.propDecidable
  (List.finRange G.numV).filter (fun v => decide (v ∈ compOf G u))

/-- `compVertList G u` is duplicate-free (`Nodup`). -/
theorem nodup_compVertList (G : UrqGraph) (u : Fin G.numV) :
    (compVertList G u).Nodup := by
  classical
  exact (List.nodup_finRange G.numV).filter _

/-- Membership in `compVertList G u` matches `compOf G u`. -/
theorem mem_compVertList_iff (G : UrqGraph) (u v : Fin G.numV) :
    v ∈ compVertList G u ↔ v ∈ compOf G u := by
  classical
  simp [compVertList, List.mem_finRange]

/-- `compVertList G u` is always non-empty (`u ∈ compVertList G u`). -/
theorem compVertList_ne_nil (G : UrqGraph) (u : Fin G.numV) :
    compVertList G u ≠ [] := by
  intro h
  have hu : u ∈ compVertList G u := (mem_compVertList_iff G u u).mpr (mem_compOf_self G u)
  rw [h] at hu
  cases hu

/-- `toFinset` of `compVertList G u` is `compOf G u`. -/
theorem toFinset_compVertList (G : UrqGraph) (u : Fin G.numV) :
    (compVertList G u).toFinset = compOf G u := by
  ext v
  simp [mem_compVertList_iff]

private theorem nodup_flatMap_of_disjoint {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf x List.mem_cons_self,
        ih hrest_nd (fun y hy => hf y (List.mem_cons_of_mem x hy))
          (fun y₁ hy₁ y₂ hy₂ => hdisj y₁ (List.mem_cons_of_mem x hy₁) y₂
            (List.mem_cons_of_mem x hy₂)),
        ?_⟩
      intro z hzx z' hzrest heq
      subst heq
      obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hzrest
      have hxy : x ≠ y := fun h => hx_not (h ▸ hy)
      exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z hzx hzy

/-- Concatenating `compVertList G u` across all `u ∈ oddCompReps G σ` yields a `Nodup` vertex list
of length `≤ G.numV`. -/
theorem nodup_oddCompVerts (G : UrqGraph) (σ : VertexCharge G.numV) :
    ((oddCompReps G σ).flatMap (compVertList G)).Nodup ∧
      ((oddCompReps G σ).flatMap (compVertList G)).length ≤ G.numV := by
  have hnd : ((oddCompReps G σ).flatMap (compVertList G)).Nodup := by
    refine nodup_flatMap_of_disjoint (compVertList G) (nodup_oddCompReps G σ)
      (fun u _ => nodup_compVertList G u) ?_
    intro u₁ hu₁ u₂ hu₂ hne z hz₁ hz₂
    classical
    simp only [oddCompReps, List.mem_filter, decide_eq_true_eq] at hu₁ hu₂
    have hz1' := (mem_compVertList_iff G u₁ z).mp hz₁
    have hz2' := (mem_compVertList_iff G u₂ z).mp hz₂
    have hceq : compOf G u₁ = compOf G u₂ :=
      ((compOf_eq_iff_mem G u₁ z).mpr hz1').trans ((compOf_eq_iff_mem G u₂ z).mpr hz2').symm
    exact hne (eq_of_isCompRep_compOf_eq hu₁.2.1 hu₂.2.1 hceq)
  have hlen : ((oddCompReps G σ).flatMap (compVertList G)).length ≤ G.numV := by
    have hsub : ((oddCompReps G σ).flatMap (compVertList G)).toFinset ⊆ Finset.univ :=
      Finset.subset_univ _
    calc ((oddCompReps G σ).flatMap (compVertList G)).length
        = ((oddCompReps G σ).flatMap (compVertList G)).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_card hsub
      _ = G.numV := Fintype.card_fin G.numV
  exact ⟨hnd, hlen⟩

private theorem perm_sublist_of_nodup {α : Type} [DecidableEq α]
    {all sub : List α} (hall : all.Nodup) (hsub : sub.Nodup)
    (hmem : ∀ x ∈ sub, x ∈ all) :
    all.Perm (sub ++ all.filter (fun x => decide (x ∉ sub))) := by
  refine List.perm_iff_count.mpr fun x => ?_
  rw [List.count_append]
  by_cases hxs : x ∈ sub
  · have hxa : x ∈ all := hmem x hxs
    have hc_all : all.count x = 1 := List.count_eq_one_of_mem hall hxa
    have hc_sub : sub.count x = 1 := List.count_eq_one_of_mem hsub hxs
    have hc_filt : (all.filter (fun y => decide (y ∉ sub))).count x = 0 :=
      List.count_eq_zero.mpr (by simp [hxs])
    omega
  · have hc_sub : sub.count x = 0 := List.count_eq_zero.mpr hxs
    have hc_filt : (all.filter (fun y => decide (y ∉ sub))).count x = all.count x := by
      rw [List.count_filter]
      simp [hxs]
    omega

/-! ### Section 3.1: Generic Multi-Component `wPC_{ZMod 2, N}` Parity Folding Engine -/

/-- Result of summing a non-empty list of unit-weight polynomials inside `wPC_{ZMod 2, N}`. -/
structure SumUnitListResult {σ : Type} (H : Set (MvPolynomial σ (ZMod 2)))
    (ps : List (MvPolynomial σ (ZMod 2))) where
  -- Auxiliary non-negatively weighted `sum` side-products.
  aux : List (WPoly (ZMod 2) σ)
  -- `wPC_{ZMod 2, N}` derivation producing `⟨ps.sum, 1⟩ :: aux`.
  deriv : WPCNDeriv H (ps.map (fun p => ⟨p, 1⟩)) (⟨ps.sum, 1⟩ :: aux)
  -- Linear step-count bound `≤ 3 * ps.length`.
  size_le : deriv.size ≤ 3 * ps.length
  -- Strictly `IsSumOnly` (`0` `split` steps).
  sumOnly : deriv.IsSumOnly

/-- Sum any non-empty list of unit-weight polynomials `[⟨p₁, 1⟩, ..., ⟨p_k, 1⟩]` inside
`wPC_{ZMod 2, N}` into `⟨ps.sum, 1⟩ :: aux` in `≤ 3 * ps.length` pure-`IsSumOnly` steps. -/
def wpcN_f2_sum_unitPolys {σ : Type} (H : Set (MvPolynomial σ (ZMod 2)))
    (ps : List (MvPolynomial σ (ZMod 2))) (hne : ps ≠ []) :
    SumUnitListResult H ps := by
  induction ps with
  | nil => exact False.elim (hne rfl)
  | cons p tail ih =>
      have h1 : (0 : Int) ≤ 1 := by decide
      cases tail with
      | nil =>
          have hnn : AllNonnegWeights ([⟨p, 1⟩] : List (WPoly (ZMod 2) σ)) :=
            (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
          have heq1 : ([⟨p, 1⟩] : List (WPoly (ZMod 2) σ)) = [⟨[p].sum, 1⟩] := by
            simp
          let d := (WPCNDeriv.refl (H := H) [⟨p, 1⟩] hnn).castRight heq1
          exact
            { aux := []
              deriv := d
              size_le := by dsimp only [d]; rw [WPCNDeriv.size_castRight]; simp [WPCNDeriv.size]
              sumOnly := wpcnCastRight_isSumOnly heq1 trivial }
      | cons q rest =>
          let sub := ih (List.cons_ne_nil q rest)
          let headP : WPoly (ZMod 2) σ := ⟨p, 1⟩
          have hhead_nn : AllNonnegWeights [headP] :=
            (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
          let tailPolys := (q :: rest).map (fun r => (⟨r, 1⟩ : WPoly (ZMod 2) σ))
          have htail_nn : AllNonnegWeights tailPolys := by
            dsimp only [tailPolys, AllNonnegWeights]
            intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact h1
          have hp_to : (headP :: tailPolys).Perm (tailPolys ++ [headP]) :=
            perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
          let d_ctx := sub.deriv.addContext [headP] hhead_nn
          let S_tail := (q :: rest).sum
          have hp_back : ((⟨S_tail, 1⟩ :: sub.aux) ++ [headP]).Perm
              (headP :: ⟨S_tail, 1⟩ :: sub.aux) :=
            perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
          have haux_nn : AllNonnegWeights sub.aux :=
            ((allNonnegWeights_cons _ _).mp sub.deriv.rhs_nonneg).2
          have hL0 : AllNonnegWeights (headP :: tailPolys) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, htail_nn⟩
          have hL_mid : AllNonnegWeights (headP :: ⟨S_tail, 1⟩ :: sub.aux) :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, (allNonnegWeights_cons _ _).mpr ⟨h1, haux_nn⟩⟩
          let T3 := p * ((p + S_tail) ^ (Fintype.card (ZMod 2) - 1) - 1)
          let aux' : List (WPoly (ZMod 2) σ) := ⟨p * S_tail, 1⟩ :: ⟨T3, 1⟩ :: sub.aux
          have hL_out : AllNonnegWeights (⟨p + S_tail, 1⟩ :: aux') :=
            (allNonnegWeights_cons _ _).mpr ⟨h1,
              (allNonnegWeights_cons _ _).mpr ⟨h1,
                (allNonnegWeights_cons _ _).mpr ⟨h1, haux_nn⟩⟩⟩
          have hsum_eq : (⟨p + S_tail, 1⟩ :: aux') = (⟨(p :: q :: rest).sum, 1⟩ :: aux') := by
            simp [S_tail, List.sum_cons]
          let d_tot : WPCNDeriv H ((p :: q :: rest).map (fun r => ⟨r, 1⟩))
              (⟨(p :: q :: rest).sum, 1⟩ :: aux') :=
            ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_to), hL0, hL0.perm hp_to⟩ d_ctx).append
              (WPCNDeriv.step ⟨.foldUnfold (.perm hp_back), d_ctx.rhs_nonneg, hL_mid⟩
                (WPCNDeriv.step ⟨.sum p S_tail 1 sub.aux, hL_mid, hL_out⟩
                  (.refl _ hL_out)))).castRight hsum_eq
          refine
            { aux := aux'
              deriv := d_tot
              size_le := ?_
              sumOnly := ?_ }
          · have hsub_sz := sub.size_le
            dsimp only [d_tot, d_ctx]
            simp only [WPCNDeriv.size_castRight, WPCNDeriv.size_append, WPCNDeriv.size_addContext,
              WPCNDeriv.size, List.length_cons] at hsub_sz ⊢
            omega
          · apply wpcnCastRight_isSumOnly
            refine WPCNDeriv.isSumOnly_append ?_ ?_
            · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
              exact ⟨trivial, WPCNDeriv.isSumOnly_addContext [headP] hhead_nn sub.sumOnly⟩
            · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
              exact ⟨trivial, trivial, trivial⟩

/-- Generic multi-component folding engine: given any vertex-indexed polynomial family
`vPoly : Fin G.numV → MvPolynomial var (ZMod 2)` whose sum over each odd component `compVertList G u`
(`u ∈ oddCompReps G σ`) is `H`-equivalent to `1`, derives `⟨1, (oddComponentCount G σ : Int)⟩` from
`(List.finRange G.numV).map (fun v => ⟨vPoly v, 1⟩)` in `≤ 7 * G.numV + 2` pure-`IsSumOnly` steps
of `wPC_{ZMod 2, N}`. -/
def wpcN_f2_fold_odd_components {var : Type}
    (G : UrqGraph) (σ : VertexCharge G.numV)
    (H : Set (MvPolynomial var (ZMod 2)))
    (vPoly : Fin G.numV → MvPolynomial var (ZMod 2))
    (hodd_one : ∀ u ∈ oddCompReps G σ,
      HEquiv H (((compVertList G u).map vPoly).sum) 1) :
    { prf : WPCNProofOf H
        ((List.finRange G.numV).map (fun v => ⟨vPoly v, 1⟩))
        ⟨1, (oddComponentCount G σ : Int)⟩ //
      prf.size ≤ 7 * G.numV + 2 ∧ prf.deriv.IsSumOnly } := by
  have h1 : (0 : Int) ≤ 1 := by decide
  let enc : List (Fin G.numV) → List (WPoly (ZMod 2) var) :=
    fun vs => vs.map (fun v => ⟨vPoly v, 1⟩)
  have henc_nn : ∀ vs, AllNonnegWeights (enc vs) := by
    intro vs; dsimp only [enc, AllNonnegWeights]
    intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact h1
  let reps := oddCompReps G σ
  have hreps_len : reps.length = oddComponentCount G σ := length_oddCompReps_eq G σ
  let oddVerts := reps.flatMap (compVertList G)
  have hodd_nd := nodup_oddCompVerts G σ
  let remVerts := (List.finRange G.numV).filter (fun v => decide (v ∉ oddVerts))
  have hp_verts : (List.finRange G.numV).Perm (oddVerts ++ remVerts) :=
    perm_sublist_of_nodup (List.nodup_finRange G.numV) hodd_nd.1
      (fun _ _ => List.mem_finRange _)
  have hp_enc : (enc (List.finRange G.numV)).Perm (enc oddVerts ++ enc remVerts) := by
    simpa [enc, List.map_append] using hp_verts.map (fun v => (⟨vPoly v, 1⟩ : WPoly (ZMod 2) var))
  have hfold_us : ∀ (us : List (Fin G.numV)),
      (∀ u ∈ us, HEquiv H (((compVertList G u).map vPoly).sum) 1) →
      { prf : WPCNProofOf H (enc (us.flatMap (compVertList G))) ⟨1, (us.length : Int)⟩ //
        prf.size ≤ 3 * (us.flatMap (compVertList G)).length + 4 * us.length + 1 ∧
        prf.deriv.IsSumOnly } := by
    intro us
    induction us with
    | nil =>
        intro _
        let d : WPCNDeriv H [] [⟨1, 0⟩] :=
          .step ⟨.foldUnfold (.zeroWeightUnfold 1 []), allNonnegWeights_nil,
            (allNonnegWeights_cons _ []).mpr ⟨Int.le_refl 0, allNonnegWeights_nil⟩⟩
            (.refl _ ((allNonnegWeights_cons _ []).mpr ⟨Int.le_refl 0, allNonnegWeights_nil⟩))
        refine ⟨⟨[], d⟩, ?_, ?_⟩
        · simp [WPCNProofOf.size, d, WPCNDeriv.size]
        · dsimp only [d, WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
          exact ⟨trivial, trivial⟩
    | cons u rest ih =>
        intro hus
        have hu1 : HEquiv H (((compVertList G u).map vPoly).sum) 1 :=
          hus u List.mem_cons_self
        have hps_ne : (compVertList G u).map vPoly ≠ [] := by
          intro h; exact compVertList_ne_nil G u (List.map_eq_nil_iff.mp h)
        let sres := wpcN_f2_sum_unitPolys H ((compVertList G u).map vPoly) hps_ne
        have henc_u :
            ((compVertList G u).map vPoly).map (fun p => (⟨p, 1⟩ : WPoly (ZMod 2) var)) =
            enc (compVertList G u) := by
          simp [enc, List.map_map]
        have hsaux_nn : AllNonnegWeights sres.aux :=
          ((allNonnegWeights_cons _ _).mp sres.deriv.rhs_nonneg).2
        have h1_saux_nn : AllNonnegWeights (⟨1, 1⟩ :: sres.aux) :=
          (allNonnegWeights_cons _ _).mpr ⟨h1, hsaux_nn⟩
        let d_u : WPCNDeriv H (enc (compVertList G u)) (⟨1, 1⟩ :: sres.aux) :=
          (sres.deriv.castLeft henc_u.symm).append
            (WPCNDeriv.step ⟨.hEquiv _ 1 1 sres.aux hu1, sres.deriv.rhs_nonneg, h1_saux_nn⟩
              (.refl _ h1_saux_nn))
        have hdu_sum : d_u.IsSumOnly := by
          refine WPCNDeriv.isSumOnly_append (wpcnCastLeft_isSumOnly _ sres.sumOnly) ?_
          dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
          exact ⟨trivial, trivial⟩
        obtain ⟨prf_rest, hsz_rest, hsum_rest⟩ :=
          ih (fun w hw => hus w (List.mem_cons_of_mem u hw))
        let tailEnc := enc (rest.flatMap (compVertList G))
        let d_u_ctx := d_u.addContext tailEnc (henc_nn _)
        let ctxU := (⟨1, 1⟩ : WPoly (ZMod 2) var) :: sres.aux
        have hp_mid : (ctxU ++ tailEnc).Perm (tailEnc ++ ctxU) :=
          perm_by_count fun _ => by simp only [List.count_append]; omega
        let d_rest_ctx := prf_rest.deriv.addContext ctxU h1_saux_nn
        let wRest : Int := (rest.length : Int)
        have hwRest_nn : 0 ≤ wRest := Int.natCast_nonneg _
        let allAux := prf_rest.rest ++ sres.aux
        have hallAux_nn : AllNonnegWeights allAux :=
          (allNonnegWeights_append _ _).mpr
            ⟨((allNonnegWeights_cons _ _).mp prf_rest.deriv.rhs_nonneg).2, hsaux_nn⟩
        have hp_fold : ((⟨1, wRest⟩ :: prf_rest.rest) ++ ctxU).Perm
            (⟨1, 1⟩ :: ⟨1, wRest⟩ :: allAux) :=
          perm_by_count fun _ => by
            simp only [ctxU, allAux, List.count_append, List.count_cons]; omega
        have hL_preFold : AllNonnegWeights (⟨1, 1⟩ :: ⟨1, wRest⟩ :: allAux) :=
          (allNonnegWeights_cons _ _).mpr ⟨h1,
            (allNonnegWeights_cons _ _).mpr ⟨hwRest_nn, hallAux_nn⟩⟩
        have h1w_nn : (0 : Int) ≤ 1 + wRest := by omega
        have hL_postFold : AllNonnegWeights (⟨1, 1 + wRest⟩ :: allAux) :=
          (allNonnegWeights_cons _ _).mpr ⟨h1w_nn, hallAux_nn⟩
        have hw_succ : (⟨1, (1 : Int) + wRest⟩ :: allAux) =
            (⟨1, ((u :: rest).length : Int)⟩ :: allAux) := by
          have hcast : (1 : Int) + (rest.length : Int) = ((u :: rest).length : Int) := by
            simp [List.length_cons]; omega
          rw [hcast]
        have hlhs_flat : enc ((u :: rest).flatMap (compVertList G)) =
            enc (compVertList G u) ++ tailEnc := by
          simp [enc, tailEnc, List.flatMap_cons, List.map_append]
        let d_comb : WPCNDeriv H (enc ((u :: rest).flatMap (compVertList G)))
            (⟨1, ((u :: rest).length : Int)⟩ :: allAux) :=
          ((d_u_ctx.castLeft hlhs_flat).append
            ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_mid), d_u_ctx.rhs_nonneg,
                d_u_ctx.rhs_nonneg.perm hp_mid⟩ d_rest_ctx).append
              (WPCNDeriv.step ⟨.foldUnfold (.perm hp_fold), d_rest_ctx.rhs_nonneg, hL_preFold⟩
                (WPCNDeriv.step ⟨.foldUnfold (.fold 1 1 wRest allAux), hL_preFold, hL_postFold⟩
                  (.refl _ hL_postFold))))).castRight hw_succ
        refine ⟨⟨allAux, d_comb⟩, ?_, ?_⟩
        · have hs_sz := sres.size_le
          rw [List.length_map] at hs_sz
          dsimp only [WPCNProofOf.size, d_comb, d_u_ctx, d_u, d_rest_ctx] at hsz_rest ⊢
          simp only [WPCNDeriv.size_castRight, WPCNDeriv.size_castLeft, WPCNDeriv.size_append,
            WPCNDeriv.size_addContext, WPCNDeriv.size, List.flatMap_cons, List.length_append,
            List.length_cons]
          omega
        · apply wpcnCastRight_isSumOnly
          refine WPCNDeriv.isSumOnly_append
            (wpcnCastLeft_isSumOnly _ (WPCNDeriv.isSumOnly_addContext _ _ hdu_sum)) ?_
          refine WPCNDeriv.isSumOnly_append ?_ ?_
          · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
            exact ⟨trivial, WPCNDeriv.isSumOnly_addContext _ _ hsum_rest⟩
          · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
            exact ⟨trivial, trivial, trivial⟩
  obtain ⟨prf_odd, hsz_odd, hsum_odd⟩ := hfold_us reps hodd_one
  let rest_odd : List (WPoly (ZMod 2) var) := prf_odd.rest
  let d_odd_raw : WPCNDeriv H (enc (reps.flatMap (compVertList G)))
      (⟨1, (reps.length : Int)⟩ :: rest_odd) := prf_odd.deriv
  let d_odd_ctx := d_odd_raw.addContext (enc remVerts) (henc_nn remVerts)
  have hfull_nn := henc_nn (List.finRange G.numV)
  have hw_reps : (reps.length : Int) = (oddComponentCount G σ : Int) :=
    congrArg Int.ofNat hreps_len
  have hrhs_eq : ((⟨1, (reps.length : Int)⟩ :: rest_odd) ++ enc remVerts) =
      (⟨1, (oddComponentCount G σ : Int)⟩ :: (rest_odd ++ enc remVerts)) := by
    simp [hw_reps]
  let d_all : WPCNDeriv H (enc (List.finRange G.numV))
      (⟨1, (oddComponentCount G σ : Int)⟩ :: (rest_odd ++ enc remVerts)) :=
    (WPCNDeriv.step ⟨.foldUnfold (.perm hp_enc), hfull_nn, hfull_nn.perm hp_enc⟩
      d_odd_ctx).castRight hrhs_eq
  have hreps_le : reps.length ≤ G.numV := by
    have hsub : reps.toFinset ⊆ Finset.univ := Finset.subset_univ _
    calc reps.length
        = reps.toFinset.card := (List.toFinset_card_of_nodup (nodup_oddCompReps G σ)).symm
      _ ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_card hsub
      _ = G.numV := Fintype.card_fin G.numV
  refine ⟨⟨rest_odd ++ enc remVerts, d_all⟩, ?_, ?_⟩
  · have hov_le := hodd_nd.2
    dsimp only [WPCNProofOf.size, d_all, d_odd_ctx, d_odd_raw, reps] at hsz_odd hreps_le ⊢
    simp only [WPCNDeriv.size_castRight, WPCNDeriv.size, WPCNDeriv.size_addContext]
    omega
  · apply wpcnCastRight_isSumOnly
    dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
    exact ⟨trivial, WPCNDeriv.isSumOnly_addContext _ _ hsum_odd⟩

/-! ### Section 3.2: Direct Linear Parity `Proposition 5.1` & Optimal Walk-Flipping Assignment -/

/-- Linear parity-violation polynomial `(∑_{e ∈ incEdges v} X e) + C (σ v)` at vertex `v` over
`ZMod 2` (`Proposition 5.1` of Bonacina–Bonet–Levy). -/
def tseitinVertexPoly (G : UrqGraph) (σ : VertexCharge G.numV) (v : Fin G.numV) :
    MvPolynomial (Fin G.numE) (ZMod 2) :=
  (∑ e ∈ G.incEdges v, MvPolynomial.X e) + MvPolynomial.C (σ v)

/-- Evaluating `tseitinVertexPoly G σ v` at edge assignment `α` gives `vertexParity G α v + σ v`. -/
theorem eval_tseitinVertexPoly (G : UrqGraph) (σ : VertexCharge G.numV)
    (v : Fin G.numV) (α : EdgeAssign G.numE) :
    MvPolynomial.eval α (tseitinVertexPoly G σ v) = vertexParity G α v + σ v := by
  simp [tseitinVertexPoly, vertexParity]

/-- `MvPolynomial.eval α (tseitinVertexPoly G σ v) = 0` iff `vertexParity G α v = σ v`. -/
theorem eval_tseitinVertexPoly_eq_zero_iff (G : UrqGraph) (σ : VertexCharge G.numV)
    (v : Fin G.numV) (α : EdgeAssign G.numE) :
    MvPolynomial.eval α (tseitinVertexPoly G σ v) = 0 ↔ vertexParity G α v = σ v := by
  rw [eval_tseitinVertexPoly]
  rcases zmod2_eq_zero_or_one (vertexParity G α v) with hp | hp <;>
    rcases zmod2_eq_zero_or_one (σ v) with hs | hs <;>
    rw [hp, hs] <;> decide

/-- Direct weighted linear polynomial multiset `Tseitin(G, σ)` over `ZMod 2` (`|V|` unit-weight
equations). -/
def tseitinLinearWPolys (G : UrqGraph) (σ : VertexCharge G.numV) :
    List (WPoly (ZMod 2) (Fin G.numE)) :=
  (List.finRange G.numV).map (fun v => ⟨tseitinVertexPoly G σ v, 1⟩)

/-- Every assignment `α : EdgeAssign m` satisfies `H_bool (ZMod 2) (Fin m)`. -/
theorem hCompat_hBool_f2_all {m : Nat} (α : EdgeAssign m) :
    HCompat (H_bool (ZMod 2) (Fin m)) α := by
  rw [hCompat_hBool_iff]
  intro i
  exact zmod2_eq_zero_or_one (α i)

/-- Pointwise cost of `tseitinLinearWPolys G σ` at `α` equals the exact count of vertices `v` whose
parity equation `vertexParity G α v = σ v` is violated by `α`. -/
theorem costAssignNat_tseitinLinearWPolys (G : UrqGraph) (σ : VertexCharge G.numV)
    (α : EdgeAssign G.numE) :
    costAssignNat α (tseitinLinearWPolys G σ) =
      (Finset.univ.filter fun v : Fin G.numV => vertexParity G α v ≠ σ v).card := by
  suffices h : ∀ vs : List (Fin G.numV), vs.Nodup →
      costAssignNat α (vs.map (fun v => (⟨tseitinVertexPoly G σ v, 1⟩ :
        WPoly (ZMod 2) (Fin G.numE)))) =
      (vs.toFinset.filter fun v => vertexParity G α v ≠ σ v).card by
    have hmain := h (List.finRange G.numV) (List.nodup_finRange G.numV)
    have huniv : (List.finRange G.numV).toFinset = Finset.univ := by
      ext v; simp [List.mem_finRange]
    rw [huniv] at hmain
    exact hmain
  intro vs
  induction vs with
  | nil => intro _; simp
  | cons v rest ih =>
      intro hnd
      obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, costAssignNat_cons, ih hrest_nd, List.toFinset_cons]
      have hv_not_fin : v ∉ rest.toFinset := by simpa using hv_not
      rw [Finset.filter_insert]
      dsimp only [itemCostNat]
      by_cases hpar : vertexParity G α v = σ v
      · have hev0 : MvPolynomial.eval α (tseitinVertexPoly G σ v) = 0 :=
          (eval_tseitinVertexPoly_eq_zero_iff G σ v α).mpr hpar
        simp [hpar, hev0]
      · have hev1 : MvPolynomial.eval α (tseitinVertexPoly G σ v) ≠ 0 :=
          fun h0 => hpar ((eval_tseitinVertexPoly_eq_zero_iff G σ v α).mp h0)
        have hnot_filt : v ∉ rest.toFinset.filter (fun w => vertexParity G α w ≠ σ w) :=
          fun hm => hv_not_fin (Finset.mem_filter.mp hm).1
        simp [hpar, hnot_filt, hev1]
        omega

private theorem eval_list_sum {Fq σ : Type} [CommRing Fq] (α : σ → Fq)
    (ps : List (MvPolynomial σ Fq)) :
    MvPolynomial.eval α ps.sum = (ps.map (MvPolynomial.eval α)).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih => simp [List.sum_cons, ih]

private theorem list_sum_nodup_eq_finset_sum {α β : Type} [DecidableEq α] [AddCommMonoid β]
    {xs : List α} (hnd : xs.Nodup) (f : α → β) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
      have hx_fin : x ∉ rest.toFinset := by simpa using hx
      rw [List.map_cons, List.sum_cons, ih hrest, List.toFinset_cons,
        Finset.sum_insert hx_fin]

/-- On every odd-charge connected component `u ∈ oddCompReps G σ`, the sum of
`tseitinVertexPoly G σ v` over `compVertList G u` evaluates identically to `1` on every assignment
(by handshaking cut-parity cancellation `∂(compOf G u) = ∅`). -/
theorem hEquiv_sum_tseitinVertexPoly_oddComp (G : UrqGraph) (σ : VertexCharge G.numV)
    {u : Fin G.numV} (hu : u ∈ oddCompReps G σ) :
    HEquiv (H_bool (ZMod 2) (Fin G.numE))
      (((compVertList G u).map (tseitinVertexPoly G σ)).sum) 1 := by
  have hodd_u : (∑ v ∈ compOf G u, σ v) = 1 := by
    classical
    simp only [oddCompReps, List.mem_filter, decide_eq_true_eq] at hu
    exact hu.2.2
  intro α _
  rw [eval_list_sum, map_one, List.map_map]
  have h1 : ((compVertList G u).map (MvPolynomial.eval α ∘ tseitinVertexPoly G σ)).sum =
      ∑ v ∈ (compVertList G u).toFinset, (vertexParity G α v + σ v) := by
    rw [list_sum_nodup_eq_finset_sum (nodup_compVertList G u)]
    exact Finset.sum_congr rfl fun v _ => eval_tseitinVertexPoly G σ v α
  rw [h1, toFinset_compVertList, Finset.sum_add_distrib,
    sum_vertexParity_eq_edgeBoundary, edgeBoundary_compOf_eq_empty, Finset.sum_empty,
    zero_add, hodd_u]

/-- **Proposition 5.1 — General Multi-Component Direct Linear Form (`wpcN_f2_tseitin_linear_prop5_1`,
Bonacina–Bonet–Levy Section 5):**
For **every** multigraph `G` and **every** charge `σ` with `c = oddComponentCount G σ` odd-charge
connected components, `wPC_{ZMod 2, N}` derives `⟨1, (c : Int)⟩` from `tseitinLinearWPolys G σ` in
`≤ 7 * G.numV + 2` pure-`IsSumOnly` steps. -/
def wpcN_f2_tseitin_linear_prop5_1 (G : UrqGraph) (σ : VertexCharge G.numV) :
    { prf : WPCNProofOf (H_bool (ZMod 2) (Fin G.numE))
        (tseitinLinearWPolys G σ)
        ⟨1, (oddComponentCount G σ : Int)⟩ //
      prf.size ≤ 7 * G.numV + 2 ∧ prf.deriv.IsSumOnly } :=
  wpcN_f2_fold_odd_components G σ (H_bool (ZMod 2) (Fin G.numE)) (tseitinVertexPoly G σ)
    fun _ hu => hEquiv_sum_tseitinVertexPoly_oddComp G σ hu

/-- **Multi-Component Walk-Flipping Optimal Edge Assignment
(`exists_edgeAssign_violating_oddComponentCount`):**
Every multigraph `G` and vertex charge `σ` admits an edge assignment `α : EdgeAssign G.numE`
violating `0` vertices in even-charge components and `1` vertex in each odd-charge component, so
`(Finset.univ.filter fun v => vertexParity G α v ≠ σ v).card = oddComponentCount G σ`. -/
theorem exists_edgeAssign_violating_oddComponentCount (G : UrqGraph)
    (σ : VertexCharge G.numV) :
    ∃ α : EdgeAssign G.numE,
      (Finset.univ.filter fun v : Fin G.numV => vertexParity G α v ≠ σ v).card =
        oddComponentCount G σ := by
  classical
  suffices hgen : ∀ k : Nat, ∀ τ : VertexCharge G.numV,
      (Finset.univ.filter fun v : Fin G.numV => τ v = 1).card = k →
      ∃ α : EdgeAssign G.numE,
        (Finset.univ.filter fun v : Fin G.numV => vertexParity G α v ≠ τ v).card =
          oddComponentCount G τ by
    exact hgen _ σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro τ hcard
      let Ones : Finset (Fin G.numV) := Finset.univ.filter fun v => τ v = 1
      by_cases hpair : ∃ u ∈ Ones, ∃ w ∈ Ones, u ≠ w ∧ w ∈ compOf G u
      · obtain ⟨u, hu, w, hw, hne, hwc⟩ := hpair
        have hτu : τ u = 1 := (Finset.mem_filter.mp hu).2
        have hτw : τ w = 1 := (Finset.mem_filter.mp hw).2
        let τ' : VertexCharge G.numV :=
          fun x => τ x + (if x = u then 1 else 0) + (if x = w then 1 else 0)
        have hcomp_sum : ∀ C ∈ components G, (∑ x ∈ C, τ' x) = (∑ x ∈ C, τ x) := by
          intro C hC
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
          have hCu_iff_Cw : u ∈ compOf G z ↔ w ∈ compOf G z := by
            constructor
            · intro huz
              have heq := (compOf_eq_iff_mem G z u).mpr huz
              rwa [heq]
            · intro hwz
              have heq1 := (compOf_eq_iff_mem G z w).mpr hwz
              have heq2 := (compOf_eq_iff_mem G u w).mpr hwc
              rw [heq1, ← heq2]
              exact mem_compOf_self G u
          simp only [τ', Finset.sum_add_distrib, Finset.sum_ite_eq']
          by_cases huz : u ∈ compOf G z
          · have hwz : w ∈ compOf G z := hCu_iff_Cw.mp huz
            simp [huz, hwz, add_assoc, zmod2_add_self]
          · have hwz : w ∉ compOf G z := fun h => huz (hCu_iff_Cw.mpr h)
            simp [huz, hwz]
        have hodd_eq : oddComponentCount G τ' = oddComponentCount G τ := by
          dsimp only [oddComponentCount, oddComponents]
          congr 1
          ext C
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hC, hs⟩ => ⟨hC, (hcomp_sum C hC).symm.trans hs⟩,
            fun ⟨hC, hs⟩ => ⟨hC, (hcomp_sum C hC).trans hs⟩⟩
        let Ones' : Finset (Fin G.numV) := Finset.univ.filter fun v => τ' v = 1
        have hOnes'_eq : Ones' = (Ones.erase u).erase w := by
          ext x
          simp only [Ones', Ones, τ', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hxu : x = u
          · subst hxu
            simp [hne, hτu, zmod2_add_self]
          · by_cases hxw : x = w
            · subst hxw
              simp [hne.symm, hτw, zmod2_add_self]
            · simp [hxu, hxw]
        have hw_erase : w ∈ Ones.erase u := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
        have hpos2 : 2 ≤ Ones.card := by
          have hsub : ({u, w} : Finset (Fin G.numV)) ⊆ Ones := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hw
          calc 2 = ({u, w} : Finset (Fin G.numV)).card := (Finset.card_pair hne).symm
            _ ≤ Ones.card := Finset.card_le_card hsub
        have hlt : Ones'.card < k := by
          have hOnes_k : Ones.card = k := hcard
          rw [hOnes'_eq, Finset.card_erase_of_mem hw_erase, Finset.card_erase_of_mem hu]
          omega
        obtain ⟨α', hα'⟩ := ih Ones'.card hlt τ' rfl
        obtain ⟨p⟩ := (mem_compOf_iff G u w).mp hwc
        refine ⟨α' + p.indicator, ?_⟩
        rw [← hodd_eq, ← hα']
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [tseitin_flip_path_satisfies_except_endpoints]
        dsimp only [τ']
        have hshift : ∀ a b c d : ZMod 2, a + c + d ≠ b ↔ a ≠ b + c + d := by decide
        exact hshift (vertexParity G α' x) (τ x)
          (if x = u then 1 else 0) (if x = w then 1 else 0)
      · push Not at hpair
        refine ⟨0, ?_⟩
        have hfilt_eq : (Finset.univ.filter fun v : Fin G.numV => vertexParity G 0 v ≠ τ v) =
            Ones := by
          ext v
          simp only [Ones, Finset.mem_filter, Finset.mem_univ, true_and, vertexParity_zero]
          rcases zmod2_eq_zero_or_one (τ v) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hfilt_eq]
        dsimp only [oddComponentCount]
        refine Finset.card_bij (fun u _ => compOf G u) ?_ ?_ ?_
        · intro u hu
          have hτu : τ u = 1 := (Finset.mem_filter.mp hu).2
          have hsingle : (compOf G u).filter (fun v => τ v = 1) = {u} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hvc, hτv⟩ => ?_, fun hvu => by
              subst hvu; exact ⟨mem_compOf_self G v, hτu⟩⟩
            by_contra hne
            exact hpair u hu v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hτv⟩)
              (Ne.symm hne) hvc
          have hsum1 : (∑ v ∈ compOf G u, τ v) = 1 := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun v => τ v = 1) (compOf G u))]
            · rw [hsingle, Finset.sum_singleton, hτu]
            · intro x hxc hxnot
              rcases zmod2_eq_zero_or_one (τ x) with h0 | h1
              · exact h0
              · exact False.elim (hxnot (Finset.mem_filter.mpr ⟨hxc, h1⟩))
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, hsum1⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          by_contra hne
          exact hpair u₁ hu₁ u₂ hu₂ hne (heq ▸ mem_compOf_self G u₂)
        · intro C hC
          obtain ⟨hC_comp, hsum1⟩ := Finset.mem_filter.mp hC
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC_comp
          have hex : ∃ u ∈ compOf G z, τ u = 1 := by
            by_contra hno
            push Not at hno
            have h0 : (∑ v ∈ compOf G z, τ v) = 0 := by
              refine Finset.sum_eq_zero fun v hv => ?_
              rcases zmod2_eq_zero_or_one (τ v) with h0 | h1
              · exact h0
              · exact False.elim (hno v hv h1)
            exact absurd (h0.symm.trans hsum1) (by decide)
          obtain ⟨u, huz, hτu⟩ := hex
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hτu⟩,
            ((compOf_eq_iff_mem G z u).mpr huz).symm⟩

/-- **Exact Multi-Component MaxSAT Cost of `Tseitin(G, σ)` (`costH_tseitinLinearWPolys_eq`):**
`costH (H_bool (ZMod 2) (Fin G.numE)) (tseitinLinearWPolys G σ) = oddComponentCount G σ` for every
multigraph `G` and vertex charge `σ`. -/
theorem costH_tseitinLinearWPolys_eq (G : UrqGraph) (σ : VertexCharge G.numV) :
    costH (H_bool (ZMod 2) (Fin G.numE)) (tseitinLinearWPolys G σ) =
      (oddComponentCount G σ : WithTop Nat) := by
  apply le_antisymm
  · obtain ⟨α, hα_card⟩ := exists_edgeAssign_violating_oddComponentCount G σ
    have hle := costH_le_costAssignNat (tseitinLinearWPolys G σ) (hCompat_hBool_f2_all α)
    rwa [costAssignNat_tseitinLinearWPolys, hα_card] at hle
  · obtain ⟨prf, _, _⟩ := wpcN_f2_tseitin_linear_prop5_1 G σ
    exact wpcN_sound_costH prf

/-! ### Section 3.3: Bounded-Degree Twin-Variable CNF Encoding & `Proposition 5.1` -/

/-- Canonical duplicate-free ordered list of edges incident to vertex `v` in `G`. -/
def incEdgeList (G : UrqGraph) (v : Fin G.numV) : List (Fin G.numE) :=
  (List.finRange G.numE).filter (fun e => decide (e ∈ G.incEdges v))

/-- `incEdgeList G v` is duplicate-free (`Nodup`). -/
theorem nodup_incEdgeList (G : UrqGraph) (v : Fin G.numV) :
    (incEdgeList G v).Nodup :=
  (List.nodup_finRange G.numE).filter _

/-- `toFinset` of `incEdgeList G v` equals `G.incEdges v`. -/
theorem toFinset_incEdgeList (G : UrqGraph) (v : Fin G.numV) :
    (incEdgeList G v).toFinset = G.incEdges v := by
  ext e
  simp [incEdgeList, List.mem_finRange]

/-- Length of `incEdgeList G v` equals `G.degree v`. -/
theorem length_incEdgeList (G : UrqGraph) (v : Fin G.numV) :
    (incEdgeList G v).length = G.degree v := by
  rw [← List.toFinset_card_of_nodup (nodup_incEdgeList G v), toFinset_incEdgeList]
  rfl

/-- Convert a Boolean assignment `a : Assignment m` to an `EdgeAssign m` (`Fin m → ZMod 2`). -/
def edgeAssignOf {m : Nat} (a : Assignment m) : EdgeAssign m :=
  fun e => if a e then 1 else 0

/-- Convert an `EdgeAssign m` (`Fin m → ZMod 2`) to a Boolean assignment `Assignment m`. -/
def boolAssignOf {m : Nat} (α : EdgeAssign m) : Assignment m :=
  fun e => decide (α e = 1)

/-- `edgeAssignOf` and `boolAssignOf` satisfy `edgeAssignOf (boolAssignOf α) = α`. -/
@[simp] theorem edgeAssignOf_boolAssignOf {m : Nat} (α : EdgeAssign m) :
    edgeAssignOf (boolAssignOf α) = α := by
  funext e
  dsimp only [edgeAssignOf, boolAssignOf]
  rcases zmod2_eq_zero_or_one (α e) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Recursive CNF clause generator forbidding all `ZMod 2` assignments on `es` whose sum differs
from `target`. -/
def parityClausesOnEdges {m : Nat} : List (Fin m) → ZMod 2 → CNF m
  | [], t => if t = 0 then [] else [[]]
  | e :: rest, t =>
      (parityClausesOnEdges rest t).map (fun c => ⟨e, true⟩ :: c) ++
        (parityClausesOnEdges rest (t + 1)).map (fun c => ⟨e, false⟩ :: c)

/-- Every clause in `parityClausesOnEdges es t` lists variables in the exact order `es`. -/
theorem map_var_parityClausesOnEdges {m : Nat} (es : List (Fin m)) (t : ZMod 2)
    {c : Clause m} (hc : c ∈ parityClausesOnEdges es t) :
    c.map Lit.var = es := by
  induction es generalizing t c with
  | nil =>
      dsimp only [parityClausesOnEdges] at hc
      split_ifs at hc with h0
      · cases hc
      · obtain rfl := List.mem_singleton.mp hc; rfl
  | cons e rest ih =>
      dsimp only [parityClausesOnEdges] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h1
        simp [ih t hc']
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h2
        simp [ih (t + 1) hc']

/-- Clause count bound: `(parityClausesOnEdges es t).length ≤ 2 ^ (es.length - 1)`. -/
theorem length_parityClausesOnEdges_le {m : Nat} (es : List (Fin m)) (t : ZMod 2) :
    (parityClausesOnEdges es t).length ≤ 2 ^ (es.length - 1) := by
  induction es generalizing t with
  | nil =>
      dsimp only [parityClausesOnEdges, List.length_nil]
      split_ifs <;> simp
  | cons e rest ih =>
      cases rest with
      | nil =>
          dsimp only [parityClausesOnEdges]
          rcases zmod2_eq_zero_or_one t with rfl | rfl
          · have h10 : (0 : ZMod 2) + 1 ≠ 0 := by decide
            simp [h10]
          · have h10 : (1 : ZMod 2) ≠ 0 := by decide
            have h11 : (1 : ZMod 2) + 1 = 0 := rfl
            simp [h10, h11]
      | cons e₂ tail =>
          dsimp only [parityClausesOnEdges]
          rw [List.length_append, List.length_map, List.length_map]
          have h1 := ih t
          have h2 := ih (t + 1)
          simp only [List.length_cons, Nat.add_sub_cancel] at h1 h2 ⊢
          calc (parityClausesOnEdges (e₂ :: tail) t).length +
              (parityClausesOnEdges (e₂ :: tail) (t + 1)).length
              ≤ 2 ^ tail.length + 2 ^ tail.length := Nat.add_le_add h1 h2
            _ = 2 ^ (tail.length + 1) := by rw [Nat.pow_succ]; omega

/-- Exact `violCount` of `parityClausesOnEdges es t` on any Boolean assignment `a`: `0` when
`(es.map (edgeAssignOf a)).sum = t`, and `1` otherwise. -/
theorem violCount_parityClausesOnEdges {m : Nat} (es : List (Fin m)) (t : ZMod 2)
    (a : Assignment m) :
    violCount (parityClausesOnEdges es t) a =
      if (es.map (edgeAssignOf a)).sum = t then 0 else 1 := by
  have hsat_prepend : ∀ (l : Lit m) (cs : CNF m), l.eval a = true →
      violCount (cs.map (fun c => l :: c)) a = 0 := by
    intro l cs hl
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        simp only [List.map_cons, violCount_cons, ih, violClause, Clause.eval_cons, hl,
          Bool.true_or, ↓reduceIte, Nat.zero_add]
  have hfals_prepend : ∀ (l : Lit m) (cs : CNF m), l.eval a = false →
      violCount (cs.map (fun c => l :: c)) a = violCount cs a := by
    intro l cs hl
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        simp only [List.map_cons, violCount_cons, ih, violClause, Clause.eval_cons, hl,
          Bool.false_or]
  induction es generalizing t with
  | nil =>
      dsimp only [parityClausesOnEdges, List.map_nil, List.sum_nil]
      rcases zmod2_eq_zero_or_one t with rfl | rfl <;> rfl
  | cons e rest ih =>
      dsimp only [parityClausesOnEdges]
      rw [violCount_append, List.map_cons, List.sum_cons]
      cases ha : a e
      · have hpos : (⟨e, true⟩ : Lit m).eval a = false := by simp [Lit.eval, ha]
        have hneg : (⟨e, false⟩ : Lit m).eval a = true := by simp [Lit.eval, ha]
        have hea : edgeAssignOf a e = 0 := by simp [edgeAssignOf, ha]
        rw [hfals_prepend _ _ hpos, hsat_prepend _ _ hneg, Nat.add_zero, ih t, hea, zero_add]
      · have hpos : (⟨e, true⟩ : Lit m).eval a = true := by simp [Lit.eval, ha]
        have hneg : (⟨e, false⟩ : Lit m).eval a = false := by simp [Lit.eval, ha]
        have hea : edgeAssignOf a e = 1 := by simp [edgeAssignOf, ha]
        rw [hsat_prepend _ _ hpos, hfals_prepend _ _ hneg, Nat.zero_add, ih (t + 1), hea]
        rcases zmod2_eq_zero_or_one ((rest.map (edgeAssignOf a)).sum) with hs | hs <;>
          rcases zmod2_eq_zero_or_one t with ht | ht <;>
          rw [hs, ht] <;> decide

/-- Per-vertex Tseitin CNF clauses `vertexTseitinListCNF G σ v` of width `G.degree v`. -/
def vertexTseitinListCNF (G : UrqGraph) (σ : VertexCharge G.numV) (v : Fin G.numV) :
    CNF G.numE :=
  parityClausesOnEdges (incEdgeList G v) (σ v)

/-- Bounded-degree Tseitin CNF formula `tseitinPerVertexCNF G σ` over `G.numE` edge variables. -/
def tseitinPerVertexCNF (G : UrqGraph) (σ : VertexCharge G.numV) : CNF G.numE :=
  (List.finRange G.numV).flatMap (vertexTseitinListCNF G σ)

/-- Pointwise `violCount` of `vertexTseitinListCNF G σ v` at `a` is `0` if `vertexParity = σ v` and
`1` otherwise. -/
theorem violCount_vertexTseitinListCNF (G : UrqGraph) (σ : VertexCharge G.numV)
    (v : Fin G.numV) (a : Assignment G.numE) :
    violCount (vertexTseitinListCNF G σ v) a =
      if vertexParity G (edgeAssignOf a) v = σ v then 0 else 1 := by
  dsimp only [vertexTseitinListCNF]
  rw [violCount_parityClausesOnEdges]
  have hsum : ((incEdgeList G v).map (edgeAssignOf a)).sum =
      vertexParity G (edgeAssignOf a) v := by
    rw [list_sum_nodup_eq_finset_sum (nodup_incEdgeList G v), toFinset_incEdgeList]
    rfl
  rw [hsum]

/-- Pointwise `violCount` of `tseitinPerVertexCNF G σ` equals the exact count of violated vertex
parity equations. -/
theorem violCount_tseitinPerVertexCNF (G : UrqGraph) (σ : VertexCharge G.numV)
    (a : Assignment G.numE) :
    violCount (tseitinPerVertexCNF G σ) a =
      (Finset.univ.filter fun v : Fin G.numV =>
        vertexParity G (edgeAssignOf a) v ≠ σ v).card := by
  rw [← costAssignNat_tseitinLinearWPolys G σ (edgeAssignOf a)]
  dsimp only [tseitinPerVertexCNF, tseitinLinearWPolys]
  suffices h : ∀ vs : List (Fin G.numV),
      violCount (vs.flatMap (vertexTseitinListCNF G σ)) a =
        costAssignNat (edgeAssignOf a)
          (vs.map (fun v => ⟨tseitinVertexPoly G σ v, 1⟩)) from
    h (List.finRange G.numV)
  intro vs
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      rw [List.flatMap_cons, violCount_append, List.map_cons, costAssignNat_cons, ih,
        violCount_vertexTseitinListCNF]
      dsimp only [itemCostNat]
      by_cases hp : vertexParity G (edgeAssignOf a) v = σ v
      · have hev0 := (eval_tseitinVertexPoly_eq_zero_iff G σ v (edgeAssignOf a)).mpr hp
        simp [hp, hev0]
      · have hev1 : MvPolynomial.eval (edgeAssignOf a) (tseitinVertexPoly G σ v) ≠ 0 :=
          fun h0 => hp ((eval_tseitinVertexPoly_eq_zero_iff G σ v (edgeAssignOf a)).mp h0)
        simp [hp, hev1]

/-- Clause count bound on `tseitinPerVertexCNF G σ` for `d`-bounded-degree graphs:
`(tseitinPerVertexCNF G σ).length ≤ G.numV * 2 ^ (d - 1)`. -/
theorem length_tseitinPerVertexCNF_le {G : UrqGraph} {d : Nat} (hdeg : G.IsBoundedDeg d)
    (σ : VertexCharge G.numV) :
    (tseitinPerVertexCNF G σ).length ≤ G.numV * 2 ^ (d - 1) := by
  have hv_le : ∀ v : Fin G.numV, (vertexTseitinListCNF G σ v).length ≤ 2 ^ (d - 1) := by
    intro v
    calc (vertexTseitinListCNF G σ v).length
        ≤ 2 ^ ((incEdgeList G v).length - 1) :=
          length_parityClausesOnEdges_le (incEdgeList G v) (σ v)
      _ = 2 ^ (G.degree v - 1) := by rw [length_incEdgeList]
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hdeg v) 1)
  dsimp only [tseitinPerVertexCNF]
  suffices h : ∀ vs : List (Fin G.numV),
      (vs.flatMap (vertexTseitinListCNF G σ)).length ≤ vs.length * 2 ^ (d - 1) by
    simpa [List.length_finRange] using h (List.finRange G.numV)
  intro vs
  induction vs with
  | nil => simp
  | cons v rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (hv_le v)

/-- Every clause in `tseitinPerVertexCNF G σ` has length at most `d` when `G.IsBoundedDeg d`. -/
theorem clause_length_le_of_mem_tseitinPerVertexCNF {G : UrqGraph} {d : Nat}
    (hdeg : G.IsBoundedDeg d) {σ : VertexCharge G.numV} {c : Clause G.numE}
    (hc : c ∈ tseitinPerVertexCNF G σ) : c.length ≤ d := by
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  have hmap := map_var_parityClausesOnEdges (incEdgeList G v) (σ v) hcv
  have hlen : c.length = G.degree v := by
    calc c.length = (c.map Lit.var).length := (List.length_map _).symm
      _ = (incEdgeList G v).length := by rw [hmap]
      _ = G.degree v := length_incEdgeList G v
  exact hlen ▸ hdeg v

/-- Evaluating `(cs.map twinClausePoly).sum` at `twinAssign a` when `violCount cs a ≤ 1` returns `0`
if `violCount cs a = 0` and `1` if `violCount cs a = 1`. -/
theorem eval_sum_mutually_exclusive_clauses {Fq : Type} [Field Fq] {m : Nat}
    (cs : CNF m) (hexcl : ∀ a : Assignment m, violCount cs a ≤ 1) (a : Assignment m) :
    MvPolynomial.eval (twinAssign (Fq := Fq) a) ((cs.map (twinClausePoly (Fq := Fq))).sum) =
      if violCount cs a = 0 then 0 else 1 := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
      have hrest : ∀ b, violCount rest b ≤ 1 := fun b => by
        have := hexcl b; rw [violCount_cons] at this; omega
      rw [List.map_cons, List.sum_cons, map_add, eval_twinClausePoly, ih hrest, violCount_cons]
      have hle := hexcl a
      rw [violCount_cons] at hle
      dsimp only [violClause] at hle ⊢
      by_cases hc : Clause.eval c a = true
      · simp only [hc, ↓reduceIte, Nat.zero_add]
        split_ifs <;> simp
      · have hcf : Clause.eval c a = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        have hr0 : violCount rest a = 0 := by omega
        simp [hr0]

/-- **Mutually-Exclusive Clause Merging in `wPC_{F_q, N}` (`wpcN_merge_mutually_exclusive_clauses`):**
Over **every** finite field `Fq`, any clause list `cs : CNF m` satisfying `∀ a, violCount cs a ≤ 1`
merges via `wpcN_disjoint_sum` into `[⟨(cs.map twinClausePoly).sum, 1⟩]` in `≤ 8 * cs.length + 2`
pure-`IsSumOnly` steps of `wPC_{F_q, N}`. -/
def wpcN_merge_mutually_exclusive_clauses (Fq : Type) [Field Fq] [Fintype Fq] {m : Nat}
    (cs : CNF m) (hexcl : ∀ a : Assignment m, violCount cs a ≤ 1) :
    { d : WPCNDeriv (H_twin Fq m) (twinEncodeCNF Fq cs)
        [⟨(cs.map (twinClausePoly (Fq := Fq))).sum, 1⟩] //
      d.size ≤ 8 * cs.length + 2 ∧ d.IsSumOnly } := by
  have h1 : (0 : Int) ≤ 1 := by decide
  induction cs with
  | nil =>
      have hnn1 : AllNonnegWeights ([⟨(0 : MvPolynomial (TwinVar m) Fq), 1⟩]) :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      let d : WPCNDeriv (H_twin Fq m) [] [⟨0, 1⟩] :=
        .step ⟨.foldUnfold (.zeroPolyUnfold 1 []), allNonnegWeights_nil, hnn1⟩ (.refl _ hnn1)
      refine ⟨d, ?_, ?_⟩
      · simp [d, WPCNDeriv.size]
      · dsimp only [d, WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
        exact ⟨trivial, trivial⟩
  | cons c rest ih =>
      have hrest_excl : ∀ a, violCount rest a ≤ 1 := fun a => by
        have := hexcl a; rw [violCount_cons] at this; omega
      cases rest with
      | nil =>
          have hnn1 : AllNonnegWeights ([⟨twinClausePoly (Fq := Fq) c, 1⟩]) :=
            (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
          have hlhs1 : twinEncodeCNF Fq [c] = [⟨twinClausePoly (Fq := Fq) c, 1⟩] := rfl
          have hrhs : ([⟨twinClausePoly (Fq := Fq) c, 1⟩] : List (WPoly Fq (TwinVar m))) =
              [⟨([c].map (twinClausePoly (Fq := Fq))).sum, 1⟩] := by
            simp
          let d := ((WPCNDeriv.refl (H := H_twin Fq m) [⟨twinClausePoly c, 1⟩] hnn1).castLeft
            hlhs1).castRight hrhs
          refine ⟨d, ?_, wpcnCastRight_isSumOnly hrhs (wpcnCastLeft_isSumOnly hlhs1 trivial)⟩
          dsimp only [d]
          simp [WPCNDeriv.size]
      | cons c₂ tail =>
          let rest' := c₂ :: tail
          obtain ⟨d_sub, hsz_sub, hsum_sub⟩ := ih hrest_excl
          let headC : WPoly Fq (TwinVar m) := ⟨twinClausePoly (Fq := Fq) c, 1⟩
          have hhead_nn : AllNonnegWeights [headC] :=
            (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
          have hp_to : (headC :: twinEncodeCNF Fq rest').Perm
              (twinEncodeCNF Fq rest' ++ [headC]) :=
            perm_by_count fun _ => by
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
          let d_ctx := d_sub.addContext [headC] hhead_nn
          let S_rest := (rest'.map (twinClausePoly (Fq := Fq))).sum
          let restItem : WPoly Fq (TwinVar m) := ⟨S_rest, 1⟩
          have hp_back : ([restItem] ++ [headC]).Perm [headC, restItem] :=
            List.Perm.swap _ _ []
          have hdisj : HEquiv (H_twin Fq m) (twinClausePoly c * S_rest) 0 := by
            intro α hα
            obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
            rw [map_mul, map_zero, eval_twinClausePoly,
              eval_sum_mutually_exclusive_clauses rest' hrest_excl a]
            have hle := hexcl a
            rw [violCount_cons] at hle
            dsimp only [violClause] at hle
            by_cases hc : Clause.eval c a = true
            · simp [hc]
            · have hcf : Clause.eval c a = false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hle ⊢
              have hr0 : violCount rest' a = 0 := by dsimp only [rest']; omega
              simp [hr0]
          let d_disj := wpcN_disjoint_sum (H := H_twin Fq m) hdisj h1 allNonnegWeights_nil
          have hL0 : AllNonnegWeights (headC :: twinEncodeCNF Fq rest') :=
            (allNonnegWeights_cons _ _).mpr ⟨h1, twinEncodeCNF_nonneg Fq rest'⟩
          have hL_pair : AllNonnegWeights [headC, restItem] :=
            (allNonnegWeights_cons _ _).mpr ⟨h1,
              (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩⟩
          have hlhs_cons : twinEncodeCNF Fq (c :: rest') = headC :: twinEncodeCNF Fq rest' := rfl
          have hrhs_cons : ([⟨twinClausePoly (Fq := Fq) c + S_rest, 1⟩] :
              List (WPoly Fq (TwinVar m))) =
              [⟨((c :: rest').map (twinClausePoly (Fq := Fq))).sum, 1⟩] := by
            simp [S_rest, List.sum_cons]
          let d_tot : WPCNDeriv (H_twin Fq m) (twinEncodeCNF Fq (c :: rest'))
              [⟨((c :: rest').map (twinClausePoly (Fq := Fq))).sum, 1⟩] :=
            (((WPCNDeriv.step ⟨.foldUnfold (.perm hp_to), hL0, hL0.perm hp_to⟩ d_ctx).append
              (WPCNDeriv.step ⟨.foldUnfold (.perm hp_back), d_ctx.rhs_nonneg, hL_pair⟩
                d_disj)).castLeft hlhs_cons).castRight hrhs_cons
          refine ⟨d_tot, ?_, ?_⟩
          · dsimp only [d_tot, d_ctx, d_disj, rest'] at hsz_sub ⊢
            simp only [WPCNDeriv.size_castRight, WPCNDeriv.size_castLeft, WPCNDeriv.size_append,
              WPCNDeriv.size_addContext, wpcN_disjoint_sum_size, WPCNDeriv.size,
              List.length_cons] at hsz_sub ⊢
            omega
          · apply wpcnCastRight_isSumOnly
            apply wpcnCastLeft_isSumOnly
            refine WPCNDeriv.isSumOnly_append ?_ ?_
            · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
              exact ⟨trivial, WPCNDeriv.isSumOnly_addContext _ _ hsum_sub⟩
            · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
              exact ⟨trivial, wpcZ_disjoint_sum_isSumOnly hdisj 1 []⟩

/-- Merge a list of mutually-exclusive CNF blocks `blocks : List (CNF m)` in parallel inside
`wPC_{F_q, N}` into one unit-weight polynomial per block in
`≤ 8 * (blocks.flatMap id).length + 4 * blocks.length` pure-`IsSumOnly` steps. -/
def wpcN_merge_exclusive_blocks (Fq : Type) [Field Fq] [Fintype Fq] {m : Nat}
    (blocks : List (CNF m))
    (hexcl : ∀ cs ∈ blocks, ∀ a : Assignment m, violCount cs a ≤ 1) :
    { d : WPCNDeriv (H_twin Fq m) (twinEncodeCNF Fq (blocks.flatMap id))
        (blocks.map (fun cs => ⟨(cs.map (twinClausePoly (Fq := Fq))).sum, 1⟩)) //
      d.size ≤ 8 * (blocks.flatMap id).length + 4 * blocks.length ∧ d.IsSumOnly } := by
  have h1 : (0 : Int) ≤ 1 := by decide
  induction blocks with
  | nil =>
      exact ⟨.refl [] allNonnegWeights_nil, Nat.le_refl 0, trivial⟩
  | cons cs rest ih =>
      obtain ⟨d_cs, hsz_cs, hsum_cs⟩ := wpcN_merge_mutually_exclusive_clauses Fq cs
        (hexcl cs List.mem_cons_self)
      obtain ⟨d_rest, hsz_rest, hsum_rest⟩ :=
        ih (fun b hb => hexcl b (List.mem_cons_of_mem cs hb))
      let tailCNF := rest.flatMap id
      let d_cs_ctx := d_cs.addContext (twinEncodeCNF Fq tailCNF) (twinEncodeCNF_nonneg Fq tailCNF)
      let headSum : WPoly Fq (TwinVar m) := ⟨(cs.map (twinClausePoly (Fq := Fq))).sum, 1⟩
      have hhead_nn : AllNonnegWeights [headSum] :=
        (allNonnegWeights_cons _ []).mpr ⟨h1, allNonnegWeights_nil⟩
      have hp_to : ([headSum] ++ twinEncodeCNF Fq tailCNF).Perm
          (twinEncodeCNF Fq tailCNF ++ [headSum]) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      let d_rest_ctx := d_rest.addContext [headSum] hhead_nn
      let outRest := rest.map (fun b =>
        (⟨(b.map (twinClausePoly (Fq := Fq))).sum, 1⟩ : WPoly Fq (TwinVar m)))
      have hp_back : (outRest ++ [headSum]).Perm (headSum :: outRest) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have hlhs : twinEncodeCNF Fq ((cs :: rest).flatMap id) =
          twinEncodeCNF Fq cs ++ twinEncodeCNF Fq tailCNF := by
        simp [tailCNF, twinEncodeCNF, List.flatMap_cons, List.map_append]
      let d_tot : WPCNDeriv (H_twin Fq m) (twinEncodeCNF Fq ((cs :: rest).flatMap id))
          ((cs :: rest).map (fun b => ⟨(b.map (twinClausePoly (Fq := Fq))).sum, 1⟩)) :=
        (d_cs_ctx.castLeft hlhs).append
          ((WPCNDeriv.step ⟨.foldUnfold (.perm hp_to), d_cs_ctx.rhs_nonneg,
              d_cs_ctx.rhs_nonneg.perm hp_to⟩ d_rest_ctx).append
            (WPCNDeriv.step ⟨.foldUnfold (.perm hp_back), d_rest_ctx.rhs_nonneg,
                d_rest_ctx.rhs_nonneg.perm hp_back⟩
              (.refl _ (d_rest_ctx.rhs_nonneg.perm hp_back))))
      refine ⟨d_tot, ?_, ?_⟩
      · dsimp only [d_tot, d_cs_ctx, d_rest_ctx]
        simp only [WPCNDeriv.size_append, WPCNDeriv.size_castLeft, WPCNDeriv.size_addContext,
          WPCNDeriv.size, List.flatMap_cons, List.length_append, List.length_cons, id_eq]
        omega
      · refine WPCNDeriv.isSumOnly_append
          (wpcnCastLeft_isSumOnly _ (WPCNDeriv.isSumOnly_addContext _ _ hsum_cs)) ?_
        refine WPCNDeriv.isSumOnly_append ?_ ?_
        · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
          exact ⟨trivial, WPCNDeriv.isSumOnly_addContext _ _ hsum_rest⟩
        · dsimp only [WPCNDeriv.IsSumOnly, WPCNDeriv.toWPCZDeriv]
          exact ⟨trivial, trivial⟩

/-- **Proposition 5.1 — Bounded-Degree Twin-Variable CNF Form (`wpcN_f2_tseitin_perVertexCNF_prop5_1`,
Bonacina–Bonet–Levy Section 5):**
For **every** multigraph `G` and **every** vertex charge `σ` with `c = oddComponentCount G σ`
odd-charge connected components, `wPC_{ZMod 2, N}` derives `⟨1, (c : Int)⟩` from
`twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)` under `H_twin (ZMod 2) G.numE` in
`≤ 8 * (tseitinPerVertexCNF G σ).length + 11 * G.numV + 2` pure-`IsSumOnly` steps (`O(|V|)` for
bounded degree `d`). -/
def wpcN_f2_tseitin_perVertexCNF_prop5_1 (G : UrqGraph) (σ : VertexCharge G.numV) :
    { prf : WPCNProofOf (H_twin (ZMod 2) G.numE)
        (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ))
        ⟨1, (oddComponentCount G σ : Int)⟩ //
      prf.size ≤ 8 * (tseitinPerVertexCNF G σ).length + 11 * G.numV + 2 ∧
      prf.deriv.IsSumOnly } := by
  let blocks : List (CNF G.numE) := (List.finRange G.numV).map (vertexTseitinListCNF G σ)
  have hexcl_v : ∀ v : Fin G.numV, ∀ a : Assignment G.numE,
      violCount (vertexTseitinListCNF G σ v) a ≤ 1 := by
    intro v a
    rw [violCount_vertexTseitinListCNF]
    split_ifs <;> omega
  have hexcl : ∀ cs ∈ blocks, ∀ a : Assignment G.numE, violCount cs a ≤ 1 := by
    intro cs hcs a
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcs
    exact hexcl_v v a
  obtain ⟨d_blk, hsz_blk, hsum_blk⟩ := wpcN_merge_exclusive_blocks (ZMod 2) blocks hexcl
  have hflat_eq : blocks.flatMap id = tseitinPerVertexCNF G σ := by
    dsimp only [blocks, tseitinPerVertexCNF]
    rw [List.flatMap_map]
    rfl
  let vPoly : Fin G.numV → MvPolynomial (TwinVar G.numE) (ZMod 2) :=
    fun v => ((vertexTseitinListCNF G σ v).map (twinClausePoly (Fq := ZMod 2))).sum
  have hmap_eq : blocks.map (fun cs =>
      (⟨(cs.map (twinClausePoly (Fq := ZMod 2))).sum, 1⟩ :
        WPoly (ZMod 2) (TwinVar G.numE))) =
      (List.finRange G.numV).map (fun v => ⟨vPoly v, 1⟩) := by
    simp [blocks, vPoly, List.map_map]
  have hodd_one : ∀ u ∈ oddCompReps G σ,
      HEquiv (H_twin (ZMod 2) G.numE) (((compVertList G u).map vPoly).sum) 1 := by
    intro u hu α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    have hev_v : ∀ v : Fin G.numV,
        MvPolynomial.eval (twinAssign (Fq := ZMod 2) a) (vPoly v) =
          vertexParity G (edgeAssignOf a) v + σ v := by
      intro v
      dsimp only [vPoly]
      rw [eval_sum_mutually_exclusive_clauses _ (hexcl_v v) a, violCount_vertexTseitinListCNF]
      generalize vertexParity G (edgeAssignOf a) v = p
      generalize σ v = q
      revert p q; decide
    have hlin := hEquiv_sum_tseitinVertexPoly_oddComp G σ hu (edgeAssignOf a)
      (hCompat_hBool_f2_all (edgeAssignOf a))
    rw [eval_list_sum, map_one, List.map_map] at hlin ⊢
    rw [← hlin]
    congr 1
    exact List.map_congr_left fun v _ =>
      (hev_v v).trans (eval_tseitinVertexPoly G σ v (edgeAssignOf a)).symm
  obtain ⟨prf_fold, hsz_fold, hsum_fold⟩ :=
    wpcN_f2_fold_odd_components G σ (H_twin (ZMod 2) G.numE) vPoly hodd_one
  have hlhs_blk : twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ) =
      twinEncodeCNF (ZMod 2) (blocks.flatMap id) := by
    rw [hflat_eq]
  let d_pre : WPCNDeriv (H_twin (ZMod 2) G.numE)
      (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ))
      ((List.finRange G.numV).map (fun v => ⟨vPoly v, 1⟩)) :=
    (d_blk.castLeft hlhs_blk).castRight hmap_eq
  let d_full := d_pre.append prf_fold.deriv
  refine ⟨⟨prf_fold.rest, d_full⟩, ?_, ?_⟩
  · have hblen : blocks.length = G.numV := by simp [blocks]
    have hflen : (blocks.flatMap id).length = (tseitinPerVertexCNF G σ).length :=
      congrArg List.length hflat_eq
    rw [hflen, hblen] at hsz_blk
    dsimp only [WPCNProofOf.size, d_full, d_pre] at hsz_fold ⊢
    simp only [WPCNDeriv.size_append, WPCNDeriv.size_castRight, WPCNDeriv.size_castLeft]
    omega
  · refine WPCNDeriv.isSumOnly_append ?_ hsum_fold
    exact wpcnCastRight_isSumOnly _ (wpcnCastLeft_isSumOnly _ hsum_blk)

/-- **Exact Multi-Component MaxSAT Cost of `tseitinPerVertexCNF G σ`
(`costH_tseitinPerVertexCNF_eq`):**
`costH (H_twin (ZMod 2) G.numE) (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) =
oddComponentCount G σ` for every multigraph `G` and vertex charge `σ`. -/
theorem costH_tseitinPerVertexCNF_eq (G : UrqGraph) (σ : VertexCharge G.numV) :
    costH (H_twin (ZMod 2) G.numE) (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) =
      (oddComponentCount G σ : WithTop Nat) := by
  apply le_antisymm
  · obtain ⟨α, hα_card⟩ := exists_edgeAssign_violating_oddComponentCount G σ
    let a := boolAssignOf α
    have hle := costH_le_costAssignNat
      (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ))
      (hCompat_twinAssign (Fq := ZMod 2) a)
    rw [costAssignNat_twinEncodeCNF, violCount_tseitinPerVertexCNF] at hle
    simpa [a, edgeAssignOf_boolAssignOf, hα_card] using hle
  · obtain ⟨prf, _, _⟩ := wpcN_f2_tseitin_perVertexCNF_prop5_1 G σ
    exact wpcN_sound_costH prf

/-! ## Section 4: `MaxResWRefutation → Urquhart.ResProof` & Exponential Separation -/

/-- Translate a `PigeonholeTreeResolution.Lit m` (`(var, sign : Bool)`) to an `UrqLit m`
(`(var, val : ZMod 2)`). -/
def urqLitOf {m : Nat} (l : Lit m) : UrqLit m :=
  ⟨l.var, if l.sign then 1 else 0⟩

/-- `urqLitOf` is injective on `Lit m`. -/
theorem urqLitOf_injective {m : Nat} : Function.Injective (urqLitOf (m := m)) := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  have hv : v₁ = v₂ := congrArg PNP.Urquhart87ExpanderTseitinCore.Lit.var h
  subst hv
  have hval := congrArg PNP.Urquhart87ExpanderTseitinCore.Lit.val h
  cases b₁ <;> cases b₂ <;> dsimp [urqLitOf] at hval <;> first | rfl | exact absurd hval (by decide)

/-- Translate a `Clause m` (`List (Lit m)`) to an `UrqClause m` (`Finset (UrqLit m)`). -/
def urqClauseOf {m : Nat} (c : Clause m) : UrqClause m :=
  c.toFinset.image urqLitOf

/-- `urqClauseOf [] = ∅`. -/
@[simp] theorem urqClauseOf_nil (m : Nat) : urqClauseOf ([] : Clause m) = ∅ := rfl

/-- Membership characterization for `urqClauseOf c` at `urqLitOf l`. -/
@[simp] theorem urqLitOf_mem_urqClauseOf {m : Nat} (l : Lit m) (c : Clause m) :
    urqLitOf l ∈ urqClauseOf c ↔ l ∈ c := by
  simp only [urqClauseOf, Finset.mem_image, List.mem_toFinset]
  exact ⟨fun ⟨l', hl', heq⟩ => urqLitOf_injective heq ▸ hl', fun hl => ⟨l, hl, rfl⟩⟩

/-- Literal-subset monotonicity of `urqClauseOf`. -/
theorem urqClauseOf_mono {m : Nat} {c₁ c₂ : Clause m}
    (h : ∀ l ∈ c₁, l ∈ c₂) : urqClauseOf c₁ ⊆ urqClauseOf c₂ := by
  intro ul hul
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hul
  exact (urqLitOf_mem_urqClauseOf l c₂).mpr (h l (List.mem_toFinset.mp hl))

/-- `dedupLits` preserves `urqClauseOf` identically. -/
@[simp] theorem urqClauseOf_dedupLits {m : Nat} (c : Clause m) :
    urqClauseOf (dedupLits c) = urqClauseOf c := by
  apply Finset.Subset.antisymm
  · exact urqClauseOf_mono fun _ hl => mem_dedupLits.mp hl
  · exact urqClauseOf_mono fun _ hl => mem_dedupLits.mpr hl

/-- `urqClauseOf` maps list append to `Finset` union. -/
theorem urqClauseOf_append {m : Nat} (c₁ c₂ : Clause m) :
    urqClauseOf (c₁ ++ c₂) = urqClauseOf c₁ ∪ urqClauseOf c₂ := by
  ext ul
  simp only [urqClauseOf, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

/-- Every clause in `tseitinPerVertexCNF G σ` is non-tautologous (`IsTautClause c = false`). -/
theorem isTautClause_false_of_mem_tseitinPerVertexCNF (G : UrqGraph) (σ : VertexCharge G.numV)
    {c : Clause G.numE} (hc : c ∈ tseitinPerVertexCNF G σ) :
    IsTautClause c = false := by
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  have hmap := map_var_parityClausesOnEdges (incEdgeList G v) (σ v) hcv
  have hnd : (c.map Lit.var).Nodup := hmap ▸ nodup_incEdgeList G v
  suffices h : ∀ xs : Clause G.numE, (xs.map Lit.var).Nodup → IsTautClause xs = false from
    h c hnd
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons l rest ih =>
      intro hxs
      obtain ⟨hl_not, hrest_nd⟩ := List.nodup_cons.mp hxs
      cases ht : IsTautClause (l :: rest) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp ht
          rcases List.mem_cons.mp hu with rfl | hu_rest
          · rcases List.mem_cons.mp hnu with heq | hnu_rest
            · rcases u with ⟨uv, (_ | _)⟩ <;> cases heq
            · have hv : (negLit u).var = u.var := by rcases u with ⟨_, (_ | _)⟩ <;> rfl
              exact hl_not (hv ▸ List.mem_map_of_mem hnu_rest)
          · rcases List.mem_cons.mp hnu with heq | hnu_rest
            · have hv : l.var = u.var := by
                rw [← heq]; rcases u with ⟨_, (_ | _)⟩ <;> rfl
              exact hl_not (hv ▸ List.mem_map_of_mem hu_rest)
            · have ht_rest : IsTautClause rest = true :=
                (isTautClause_eq_true_iff _).mpr ⟨u, hu_rest, hnu_rest⟩
              rw [ih hrest_nd] at ht_rest
              cases ht_rest

/-- Every clause in `tseitinPerVertexCNF G σ` translates via `urqClauseOf` into an element of
`Urquhart87ExpanderTseitinCore.tseitinCNF G σ`. -/
theorem urqClauseOf_mem_tseitinCNF (G : UrqGraph) (σ : VertexCharge G.numV)
    {c : Clause G.numE} (hc : c ∈ tseitinPerVertexCNF G σ) :
    urqClauseOf c ∈ tseitinCNF G σ := by
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  -- Prove for any `es` with `es.Nodup` and `c ∈ parityClausesOnEdges es t` that the assignment
  -- `γ_c e := if ⟨e, false⟩ ∈ c then 1 else 0` has `(es.map γ_c).sum ≠ t` and
  -- `urqClauseOf c = es.toFinset.image (fun e => ⟨e, γ_c e + 1⟩)`.
  let γOf : Clause G.numE → Fin G.numE → ZMod 2 :=
    fun d e => if (⟨e, false⟩ : Lit G.numE) ∈ d then 1 else 0
  have hgen : ∀ (es : List (Fin G.numE)) (t : ZMod 2) (d : Clause G.numE),
      es.Nodup → d ∈ parityClausesOnEdges es t →
      (es.map (γOf d)).sum ≠ t ∧
        urqClauseOf d = es.toFinset.image (fun e => (⟨e, γOf d e + 1⟩ : UrqLit G.numE)) := by
    intro es
    induction es with
    | nil =>
        intro t d _ hd
        dsimp only [parityClausesOnEdges] at hd
        split_ifs at hd with ht0
        · cases hd
        · obtain rfl := List.mem_singleton.mp hd
          exact ⟨Ne.symm ht0, rfl⟩
    | cons e₀ rest ih =>
        intro t d hnd hd
        obtain ⟨he₀_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        dsimp only [parityClausesOnEdges] at hd
        rcases List.mem_append.mp hd with hpos | hneg
        · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hpos
          have hsub := ih t d' hrest_nd hd'
          have hvars' := map_var_parityClausesOnEdges rest t hd'
          have he₀_not_d' : (⟨e₀, false⟩ : Lit G.numE) ∉ d' := fun hm =>
            he₀_not (hvars' ▸ List.mem_map_of_mem hm)
          have hγ_e₀ : γOf (⟨e₀, true⟩ :: d') e₀ = 0 := by simp [γOf, he₀_not_d']
          have hγ_rest : ∀ e ∈ rest, γOf (⟨e₀, true⟩ :: d') e = γOf d' e := by
            intro e he
            have hne : e ≠ e₀ := fun h => he₀_not (h ▸ he)
            simp [γOf, hne]
          have hmap_eq : rest.map (γOf (⟨e₀, true⟩ :: d')) = rest.map (γOf d') :=
            List.map_congr_left hγ_rest
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.sum_cons, hγ_e₀, zero_add, hmap_eq]
            exact hsub.1
          · have hurq_cons : urqClauseOf (⟨e₀, true⟩ :: d') =
                insert (⟨e₀, 1⟩ : UrqLit G.numE) (urqClauseOf d') := by
              ext ul
              simp [urqClauseOf, urqLitOf]
            rw [hurq_cons, hsub.2, List.toFinset_cons, Finset.image_insert, hγ_e₀, zero_add]
            congr 1
            refine Finset.image_congr fun e he => ?_
            rw [hγ_rest e (List.mem_toFinset.mp he)]
        · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hneg
          have hsub := ih (t + 1) d' hrest_nd hd'
          have hγ_e₀ : γOf (⟨e₀, false⟩ :: d') e₀ = 1 := by simp [γOf]
          have hγ_rest : ∀ e ∈ rest, γOf (⟨e₀, false⟩ :: d') e = γOf d' e := by
            intro e he
            have hne : e ≠ e₀ := fun h => he₀_not (h ▸ he)
            simp [γOf, hne]
          have hmap_eq : rest.map (γOf (⟨e₀, false⟩ :: d')) = rest.map (γOf d') :=
            List.map_congr_left hγ_rest
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.sum_cons, hγ_e₀, hmap_eq]
            intro hsum_t
            have : (rest.map (γOf d')).sum = t + 1 := by
              rcases zmod2_eq_zero_or_one ((rest.map (γOf d')).sum) with hs | hs <;>
                rcases zmod2_eq_zero_or_one t with ht | ht <;>
                rw [hs, ht] at hsum_t ⊢ <;>
                first | rfl | exact absurd hsum_t (by decide)
            exact hsub.1 this
          · have hurq_cons : urqClauseOf (⟨e₀, false⟩ :: d') =
                insert (⟨e₀, 0⟩ : UrqLit G.numE) (urqClauseOf d') := by
              ext ul
              simp [urqClauseOf, urqLitOf]
            have h11 : (1 : ZMod 2) + 1 = 0 := rfl
            rw [hurq_cons, hsub.2, List.toFinset_cons, Finset.image_insert, hγ_e₀, h11]
            congr 1
            refine Finset.image_congr fun e he => ?_
            rw [hγ_rest e (List.mem_toFinset.mp he)]
  obtain ⟨hsum_ne, hurq_eq⟩ := hgen (incEdgeList G v) (σ v) c (nodup_incEdgeList G v) hcv
  let γ : Fin G.numE → ZMod 2 := γOf c
  let β : G.incEdges v → ZMod 2 := fun e => γ e.1
  have hβ_sum : (∑ e : G.incEdges v, β e) ≠ σ v := by
    have h1 : (∑ e : G.incEdges v, β e) = ∑ e ∈ G.incEdges v, γ e :=
      Finset.sum_coe_sort (G.incEdges v) γ
    have h2 : ((incEdgeList G v).map γ).sum = ∑ e ∈ G.incEdges v, γ e := by
      rw [list_sum_nodup_eq_finset_sum (nodup_incEdgeList G v), toFinset_incEdgeList]
    rwa [h1, ← h2]
  have hloc_eq : urqClauseOf c = localParityClause G v β := by
    rw [hurq_eq, toFinset_incEdgeList]
    ext ul
    simp only [localParityClause, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, he, hEq⟩ => ⟨⟨e, he⟩, hEq⟩, fun ⟨⟨e, he⟩, hEq⟩ => ⟨e, he, hEq⟩⟩
  simp only [tseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨v, ?_⟩
  simp only [vertexTseitinClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨β, hβ_sum, hloc_eq.symm⟩

/-- Inductive DAG-Resolution subsumption state tracking a valid `ResDeriv F_urq` whose steps
subsume every non-tautologous clause in the current `MaxResW` multiset `F`. -/
structure SubsumingResState {m : Nat} (F_urq : UrqCNF m) (F : CNF m) where
  -- Valid non-empty DAG Resolution derivation from `F_urq`.
  deriv : ResDeriv F_urq
  -- Every non-tautologous clause in `F` is subsumed by some clause already derived in `deriv`.
  subsumes : ∀ c ∈ F, IsTautClause c = false →
    ∃ (k : Nat) (hk : k < deriv.steps.length), (deriv.steps[k]'hk).clause ⊆ urqClauseOf c

private theorem resStepValid_append_left {m : Nat} {F_urq : UrqCNF m}
    {steps extra : List (ResStep m)}
    (hval : ∀ k (hk : k < steps.length), ResStepValid F_urq steps k hk)
    {k : Nat} (hk : k < steps.length) :
    ResStepValid F_urq (steps ++ extra) k
      (Nat.lt_of_lt_of_le hk (by simp)) := by
  let full := steps ++ extra
  have hk' : k < full.length := Nat.lt_of_lt_of_le hk (by simp [full])
  have hget : full[k]'hk' = steps[k]'hk := List.getElem_append_left hk
  have hv := hval k hk
  unfold ResStepValid at hv ⊢
  change match full[k]'hk' with
    | .axiom_ C => C ∈ F_urq
    | .resolve i j e C => _
  rw [hget]
  cases hs : steps[k]'hk with
  | axiom_ C =>
      rw [hs] at hv; exact hv
  | resolve i j e C =>
      rw [hs] at hv
      obtain ⟨hi, hj, h1, h0, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · have hgi : full[i]'(Nat.lt_trans hi hk') = steps[i]'(Nat.lt_trans hi hk) :=
          List.getElem_append_left (Nat.lt_trans hi hk)
        rwa [hgi]
      · have hgj : full[j]'(Nat.lt_trans hj hk') = steps[j]'(Nat.lt_trans hj hk) :=
          List.getElem_append_left (Nat.lt_trans hj hk)
        rwa [hgj]
      · have hgi : full[i]'(Nat.lt_trans hi hk') = steps[i]'(Nat.lt_trans hi hk) :=
          List.getElem_append_left (Nat.lt_trans hi hk)
        have hgj : full[j]'(Nat.lt_trans hj hk') = steps[j]'(Nat.lt_trans hj hk) :=
          List.getElem_append_left (Nat.lt_trans hj hk)
        rwa [hgi, hgj]

/-- Advance `SubsumingResState` across a single `MaxResWStep`, adding at most `1` `ResStep`. -/
def subsumingResState_step {m : Nat} {F_urq : UrqCNF m} {F F' : CNF m}
    (state : SubsumingResState F_urq F) (st : MaxResWStep F F') :
    { state' : SubsumingResState F_urq F' //
      state'.deriv.steps.length ≤ state.deriv.steps.length + 1 } := by
  cases st with
  | weaken wst =>
      -- `SplitWeakenStep` only produces supersets of `wst.clause`, requiring `0` new `ResStep`s!
      refine ⟨{ deriv := state.deriv, subsumes := ?_ }, Nat.le_succ _⟩
      intro c hc hnt
      rcases List.mem_append.mp (wst.next_perm.subset hc) with hout | hrem
      · obtain ⟨k, hk, hsub⟩ := state.subsumes wst.clause wst.clause_mem wst.nontaut
        refine ⟨k, hk, hsub.trans ?_⟩
        dsimp only [splitWeakenOutputs, dropTauts] at hout
        have hmem2 := (List.mem_filter.mp hout).1
        rcases List.mem_cons.mp hmem2 with rfl | h2
        · rw [urqClauseOf_dedupLits]
          exact urqClauseOf_mono fun l hl => List.mem_cons_of_mem _ hl
        · obtain rfl := List.mem_singleton.mp h2
          rw [urqClauseOf_dedupLits]
          exact urqClauseOf_mono fun l hl => List.mem_cons_of_mem _ hl
      · have hcF : c ∈ F :=
          (perm_cons_removeFirst wst.clause_mem).symm.subset (List.mem_cons_of_mem _ hrem)
        exact state.subsumes c hcF hnt
  | res rst =>
      have hc₂F : rst.c₂ ∈ F :=
        (perm_cons_removeFirst rst.c₁_mem).symm.subset (List.mem_cons_of_mem _ rst.c₂_mem)
      have hex₁ := state.subsumes rst.c₁ rst.c₁_mem rst.nontaut₁
      have hex₂ := state.subsumes rst.c₂ hc₂F rst.nontaut₂
      let i := Classical.choose hex₁
      have hi_spec := Classical.choose_spec hex₁
      let hi : i < state.deriv.steps.length := Classical.choose hi_spec
      have hD₁_sub : (state.deriv.steps[i]'hi).clause ⊆ urqClauseOf rst.c₁ :=
        Classical.choose_spec hi_spec
      let j := Classical.choose hex₂
      have hj_spec := Classical.choose_spec hex₂
      let hj : j < state.deriv.steps.length := Classical.choose hj_spec
      have hD₂_sub : (state.deriv.steps[j]'hj).clause ⊆ urqClauseOf rst.c₂ :=
        Classical.choose_spec hj_spec
      let D₁ := (state.deriv.steps[i]'hi).clause
      let D₂ := (state.deriv.steps[j]'hj).clause
      let v := rst.pivot
      let A := clauseWithoutVar v rst.c₁
      let B := clauseWithoutVar v rst.c₂
      have hA_sub_c₁ : ∀ l ∈ (⟨v, true⟩ : Lit m) :: A, l ∈ rst.c₁ := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hlA
        · exact rst.pos_mem
        · exact ((mem_clauseWithoutVar_iff v rst.c₁ l).mp hlA).1
      have hB_sub_c₂ : ∀ l ∈ (⟨v, false⟩ : Lit m) :: B, l ∈ rst.c₂ := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hlB
        · exact rst.neg_mem
        · exact ((mem_clauseWithoutVar_iff v rst.c₂ l).mp hlB).1
      have herase₁_sub : (urqClauseOf rst.c₁).erase ⟨v, 1⟩ ⊆ urqClauseOf A := by
        intro ul hul
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hul
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hmem
        have hl_c₁ : l ∈ rst.c₁ := List.mem_toFinset.mp hl
        have hlv : l.var ≠ v := by
          intro hveq
          rcases l with ⟨lv, (_ | _)⟩
          · dsimp only at hveq; subst hveq
            have ht : IsTautClause rst.c₁ = true :=
              (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, rst.pos_mem, hl_c₁⟩
            rw [rst.nontaut₁] at ht; cases ht
          · dsimp only at hveq; subst hveq
            exact hne rfl
        exact (urqLitOf_mem_urqClauseOf l A).mpr ((mem_clauseWithoutVar_iff v rst.c₁ l).mpr ⟨hl_c₁, hlv⟩)
      have herase₂_sub : (urqClauseOf rst.c₂).erase ⟨v, 0⟩ ⊆ urqClauseOf B := by
        intro ul hul
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hul
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hmem
        have hl_c₂ : l ∈ rst.c₂ := List.mem_toFinset.mp hl
        have hlv : l.var ≠ v := by
          intro hveq
          rcases l with ⟨lv, (_ | _)⟩
          · dsimp only at hveq; subst hveq
            exact hne rfl
          · dsimp only at hveq; subst hveq
            have ht : IsTautClause rst.c₂ = true :=
              (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, hl_c₂, rst.neg_mem⟩
            rw [rst.nontaut₂] at ht; cases ht
        exact (urqLitOf_mem_urqClauseOf l B).mpr ((mem_clauseWithoutVar_iff v rst.c₂ l).mpr ⟨hl_c₂, hlv⟩)
      by_cases hpiv : (⟨v, 1⟩ : UrqLit m) ∈ D₁ ∧ (⟨v, 0⟩ : UrqLit m) ∈ D₂
      · -- Append 1 binary resolution step!
        let C_res : UrqClause m := (D₁.erase ⟨v, 1⟩) ∪ (D₂.erase ⟨v, 0⟩)
        let newStep : ResStep m := .resolve i j v C_res
        let steps' := state.deriv.steps ++ [newStep]
        have hne' : steps' ≠ [] := by simp [steps']
        have hval' : ∀ k (hk : k < steps'.length), ResStepValid F_urq steps' k hk := by
          intro k hk
          have hlen' : steps'.length = state.deriv.steps.length + 1 := by simp [steps']
          by_cases hlt : k < state.deriv.steps.length
          · exact resStepValid_append_left state.deriv.valid hlt
          · have hk_eq : k = state.deriv.steps.length := by omega
            subst hk_eq
            unfold ResStepValid
            have hlast : steps'[state.deriv.steps.length]'hk = newStep := by
              simp [steps', newStep]
            rw [hlast]
            dsimp only [newStep]
            refine ⟨hi, hj, ?_, ?_, ?_⟩
            · have hgi : steps'[i]'(Nat.lt_trans hi hk) = state.deriv.steps[i]'hi :=
                List.getElem_append_left hi
              rw [hgi]; exact hpiv.1
            · have hgj : steps'[j]'(Nat.lt_trans hj hk) = state.deriv.steps[j]'hj :=
                List.getElem_append_left hj
              rw [hgj]; exact hpiv.2
            · have hgi : steps'[i]'(Nat.lt_trans hi hk) = state.deriv.steps[i]'hi :=
                List.getElem_append_left hi
              have hgj : steps'[j]'(Nat.lt_trans hj hk) = state.deriv.steps[j]'hj :=
                List.getElem_append_left hj
              rw [hgi, hgj]
        let deriv' : ResDeriv F_urq := ⟨steps', hne', hval'⟩
        have hlift_old : ∀ {c : Clause m} {k : Nat} (hk : k < state.deriv.steps.length),
            (state.deriv.steps[k]'hk).clause ⊆ urqClauseOf c →
            ∃ (k' : Nat) (hk' : k' < deriv'.steps.length),
              (deriv'.steps[k']'hk').clause ⊆ urqClauseOf c := by
          intro c k hk hsub
          have hk' : k < deriv'.steps.length := Nat.lt_of_lt_of_le hk (by simp [deriv', steps'])
          refine ⟨k, hk', ?_⟩
          simpa [deriv', steps', List.getElem_append_left hk] using hsub
        refine ⟨{ deriv := deriv', subsumes := ?_ }, by simp [deriv', steps']⟩
        intro c hc hnt
        rcases List.mem_append.mp (rst.next_perm.subset hc) with hout | hrem
        · dsimp only [maxResOutputs, dropTauts] at hout
          obtain ⟨d_raw, hd_raw, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hout).1
          rcases List.mem_cons.mp hd_raw with rfl | hwk
          · -- Resolvent `dedupLits (A ++ B)` is subsumed by `newStep` at index `steps.length`!
            have hk_new : state.deriv.steps.length < deriv'.steps.length := by
              simp [deriv', steps']
            refine ⟨state.deriv.steps.length, hk_new, ?_⟩
            have hget_new : (deriv'.steps[state.deriv.steps.length]'hk_new).clause = C_res := by
              simp [deriv', steps', newStep, ResStep.clause]
            rw [hget_new, urqClauseOf_dedupLits, urqClauseOf_append]
            exact Finset.union_subset_union
              ((Finset.erase_subset_erase _ hD₁_sub).trans herase₁_sub)
              ((Finset.erase_subset_erase _ hD₂_sub).trans herase₂_sub)
          · rcases List.mem_append.mp hwk with hwk₁ | hwk₂
            · refine hlift_old hi (hD₁_sub.trans ?_)
              rw [urqClauseOf_dedupLits]
              exact urqClauseOf_mono fun l hl =>
                subset_of_mem_weakenChain _ _ hwk₁ l (by
                  by_cases hv_eq : l.var = v
                  · rcases l with ⟨lv, (_ | _)⟩
                    · dsimp only at hv_eq; subst hv_eq
                      have ht : IsTautClause rst.c₁ = true :=
                        (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, rst.pos_mem, hl⟩
                      rw [rst.nontaut₁] at ht; cases ht
                    · dsimp only at hv_eq; subst hv_eq; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ ((mem_clauseWithoutVar_iff v rst.c₁ l).mpr ⟨hl, hv_eq⟩))
            · refine hlift_old hj (hD₂_sub.trans ?_)
              rw [urqClauseOf_dedupLits]
              exact urqClauseOf_mono fun l hl =>
                subset_of_mem_weakenChain _ _ hwk₂ l (by
                  by_cases hv_eq : l.var = v
                  · rcases l with ⟨lv, (_ | _)⟩
                    · dsimp only at hv_eq; subst hv_eq; exact List.mem_cons_self
                    · dsimp only at hv_eq; subst hv_eq
                      have ht : IsTautClause rst.c₂ = true :=
                        (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, hl, rst.neg_mem⟩
                      rw [rst.nontaut₂] at ht; cases ht
                  · exact List.mem_cons_of_mem _ ((mem_clauseWithoutVar_iff v rst.c₂ l).mpr ⟨hl, hv_eq⟩))
        · have hc_rem1 : c ∈ removeFirst rst.c₁ F :=
            (perm_cons_removeFirst rst.c₂_mem).symm.subset (List.mem_cons_of_mem _ hrem)
          have hcF : c ∈ F :=
            (perm_cons_removeFirst rst.c₁_mem).symm.subset (List.mem_cons_of_mem _ hc_rem1)
          obtain ⟨k, hk, hsub⟩ := state.subsumes c hcF hnt
          exact hlift_old hk hsub
      · -- Either `⟨v, 1⟩ ∉ D₁` or `⟨v, 0⟩ ∉ D₂`: `D₁` or `D₂` ALREADY subsumes `A ++ B` in `0` steps!
        refine ⟨{ deriv := state.deriv, subsumes := ?_ }, Nat.le_succ _⟩
        intro c hc hnt
        rcases List.mem_append.mp (rst.next_perm.subset hc) with hout | hrem
        · dsimp only [maxResOutputs, dropTauts] at hout
          obtain ⟨d_raw, hd_raw, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hout).1
          rcases List.mem_cons.mp hd_raw with rfl | hwk
          · rw [urqClauseOf_dedupLits, urqClauseOf_append]
            by_cases hp1 : (⟨v, 1⟩ : UrqLit m) ∈ D₁
            · have hp2 : (⟨v, 0⟩ : UrqLit m) ∉ D₂ := fun h2 => hpiv ⟨hp1, h2⟩
              refine ⟨j, hj, ?_⟩
              have hD₂_er : D₂ ⊆ (urqClauseOf rst.c₂).erase ⟨v, 0⟩ := fun ul hul =>
                Finset.mem_erase.mpr ⟨fun heq => hp2 (heq ▸ hul), hD₂_sub hul⟩
              exact (hD₂_er.trans herase₂_sub).trans Finset.subset_union_right
            · refine ⟨i, hi, ?_⟩
              have hD₁_er : D₁ ⊆ (urqClauseOf rst.c₁).erase ⟨v, 1⟩ := fun ul hul =>
                Finset.mem_erase.mpr ⟨fun heq => hp1 (heq ▸ hul), hD₁_sub hul⟩
              exact (hD₁_er.trans herase₁_sub).trans Finset.subset_union_left
          · rcases List.mem_append.mp hwk with hwk₁ | hwk₂
            · refine ⟨i, hi, hD₁_sub.trans ?_⟩
              rw [urqClauseOf_dedupLits]
              exact urqClauseOf_mono fun l hl =>
                subset_of_mem_weakenChain _ _ hwk₁ l (by
                  by_cases hv_eq : l.var = v
                  · rcases l with ⟨lv, (_ | _)⟩
                    · dsimp only at hv_eq; subst hv_eq
                      have ht : IsTautClause rst.c₁ = true :=
                        (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, rst.pos_mem, hl⟩
                      rw [rst.nontaut₁] at ht; cases ht
                    · dsimp only at hv_eq; subst hv_eq; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ ((mem_clauseWithoutVar_iff v rst.c₁ l).mpr ⟨hl, hv_eq⟩))
            · refine ⟨j, hj, hD₂_sub.trans ?_⟩
              rw [urqClauseOf_dedupLits]
              exact urqClauseOf_mono fun l hl =>
                subset_of_mem_weakenChain _ _ hwk₂ l (by
                  by_cases hv_eq : l.var = v
                  · rcases l with ⟨lv, (_ | _)⟩
                    · dsimp only at hv_eq; subst hv_eq; exact List.mem_cons_self
                    · dsimp only at hv_eq; subst hv_eq
                      have ht : IsTautClause rst.c₂ = true :=
                        (isTautClause_eq_true_iff _).mpr ⟨⟨v, true⟩, hl, rst.neg_mem⟩
                      rw [rst.nontaut₂] at ht; cases ht
                  · exact List.mem_cons_of_mem _ ((mem_clauseWithoutVar_iff v rst.c₂ l).mpr ⟨hl, hv_eq⟩))
        · have hc_rem1 : c ∈ removeFirst rst.c₁ F :=
            (perm_cons_removeFirst rst.c₂_mem).symm.subset (List.mem_cons_of_mem _ hrem)
          have hcF : c ∈ F :=
            (perm_cons_removeFirst rst.c₁_mem).symm.subset (List.mem_cons_of_mem _ hc_rem1)
          exact state.subsumes c hcF hnt

/-- Propagate `SubsumingResState` across a multi-step `MaxResWDeriv`. -/
def subsumingResState_deriv {m : Nat} {F_urq : UrqCNF m} {F₀ F₁ : CNF m}
    (state : SubsumingResState F_urq F₀) (d : MaxResWDeriv F₀ F₁) :
    { state' : SubsumingResState F_urq F₁ //
      state'.deriv.steps.length ≤ state.deriv.steps.length + d.size } := by
  induction d with
  | refl _ => exact ⟨state, by simp [MaxResWDeriv.size]⟩
  | step st rest ih =>
      obtain ⟨s₁, hs₁⟩ := subsumingResState_step state st
      obtain ⟨s₂, hs₂⟩ := ih s₁
      refine ⟨s₂, ?_⟩
      simp only [MaxResWDeriv.size]
      omega

/-- **Subsumption Simulation `MaxResWRefutation → Urquhart.ResProof`
(`maxResWRefutation_to_urqResProof`):**
Any `MaxResWRefutation F₀` (over a clause list `F₀` whose clauses translate into `F_urq`) compiles
into a valid DAG `ResProof F_urq` of size `≤ F₀.length + π.size`. -/
def maxResWRefutation_to_urqResProof {m : Nat} {F_urq : UrqCNF m} {F₀ : CNF m}
    (hmem : ∀ c ∈ F₀, urqClauseOf c ∈ F_urq)
    (π : MaxResWRefutation F₀) :
    { π_res : ResProof F_urq // π_res.size ≤ F₀.length + π.size } := by
  -- Note `F₀ ≠ []` because `[]` has `violCount [] (fun _ => false) = 0`, contradicting `MaxResW`
  -- refutation soundness!
  have hF₀_ne : F₀ ≠ [] := by
    intro hnil
    subst hnil
    obtain ⟨π_wpc, _⟩ := wpcN_simulates_maxResWRefutation (Fq := ZMod 2) π
    have h1 := wpcZ_sound_costAssignInt π_wpc.toWPCZProofOf
      (hCompat_twinAssign (Fq := ZMod 2) (fun _ => false))
    simp [twinEncodeCNF] at h1
  let axSteps : List (ResStep m) := F₀.map (fun c => ResStep.axiom_ (urqClauseOf c))
  have hax_ne : axSteps ≠ [] := by simp [axSteps, hF₀_ne]
  have hax_val : ∀ k (hk : k < axSteps.length), ResStepValid F_urq axSteps k hk := by
    intro k hk
    have hk₀ : k < F₀.length := by simpa [axSteps] using hk
    unfold ResStepValid
    have hget : axSteps[k]'hk = ResStep.axiom_ (urqClauseOf (F₀[k]'hk₀)) := by
      simp [axSteps]
    rw [hget]
    exact hmem (F₀[k]'hk₀) (List.getElem_mem hk₀)
  let initState : SubsumingResState F_urq F₀ :=
    { deriv := ⟨axSteps, hax_ne, hax_val⟩
      subsumes := fun c hc _ => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have hk' : k < axSteps.length := by simpa [axSteps] using hk
        refine ⟨k, hk', ?_⟩
        simp [axSteps, ResStep.clause] }
  obtain ⟨finState, hfin_len⟩ := subsumingResState_deriv initState π.deriv
  have hbot_ex := finState.subsumes [] π.has_empty rfl
  let k_bot := Classical.choose hbot_ex
  have hk_spec := Classical.choose_spec hbot_ex
  let hk_bot : k_bot < finState.deriv.steps.length := Classical.choose hk_spec
  have hbot_sub_raw : (finState.deriv.steps[k_bot]'hk_bot).clause ⊆ urqClauseOf [] :=
    Classical.choose_spec hk_spec
  have hbot_eq : (finState.deriv.steps[k_bot]'hk_bot).clause = ∅ := by
    rw [urqClauseOf_nil] at hbot_sub_raw
    exact Finset.subset_empty.mp hbot_sub_raw
  -- Truncate `finState.deriv.steps` to prefix of length `k_bot + 1` so `getLast` has `.clause = ∅`!
  let truncSteps := finState.deriv.steps.take (k_bot + 1)
  have htrunc_len : truncSteps.length = k_bot + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt hk_bot)
  have htrunc_ne : truncSteps ≠ [] :=
    List.ne_nil_of_length_pos (by omega)
  have htrunc_val : ∀ k (hk : k < truncSteps.length), ResStepValid F_urq truncSteps k hk := by
    intro k hk
    have hk_full : k < finState.deriv.steps.length := by omega
    have hget : truncSteps[k]'hk = finState.deriv.steps[k]'hk_full := by
      simp [truncSteps]
    have hv := finState.deriv.valid k hk_full
    unfold ResStepValid at hv ⊢
    rw [hget]
    cases hs : finState.deriv.steps[k]'hk_full with
    | axiom_ C => rw [hs] at hv; exact hv
    | resolve i j e C =>
        rw [hs] at hv
        obtain ⟨hi, hj, h1, h0, hC⟩ := hv
        refine ⟨hi, hj, ?_, ?_, ?_⟩
        · simpa [truncSteps] using h1
        · simpa [truncSteps] using h0
        · simpa [truncSteps] using hC
  have href : (truncSteps.getLast htrunc_ne).clause = ∅ := by
    rw [List.getLast_eq_getElem htrunc_ne]
    have hidx : truncSteps.length - 1 = k_bot := by omega
    have hget : truncSteps[truncSteps.length - 1]'(Nat.sub_lt (by omega) (by decide)) =
        finState.deriv.steps[k_bot]'hk_bot := by
      have h1 : truncSteps[truncSteps.length - 1]'(Nat.sub_lt (by omega) (by decide)) =
          finState.deriv.steps[truncSteps.length - 1]'(by omega) :=
        List.getElem_take
      rw [h1]
      congr 1
    rw [hget, hbot_eq]
  let π_res : ResProof F_urq :=
    { steps := truncSteps
      nonempty := htrunc_ne
      valid := htrunc_val
      refutes := href }
  refine ⟨π_res, ?_⟩
  have hax_len : axSteps.length = F₀.length := List.length_map _
  dsimp only [ResProof.size, π_res, MaxResWRefutation.size, initState] at hfin_len ⊢
  omega

/-- Embedding of any `MaxResDeriv` into `MaxResWDeriv` with identical step count. -/
def maxResDeriv_to_maxResWDeriv_exact {m : Nat} {F₀ F₁ : CNF m} (d : MaxResDeriv F₀ F₁) :
    { d' : MaxResWDeriv F₀ F₁ // d'.size = d.size } := by
  induction d with
  | refl F => exact ⟨.refl F, rfl⟩
  | step st rest ih =>
      obtain ⟨d_rest, hsz⟩ := ih
      refine ⟨.step (.res st) d_rest, ?_⟩
      simp [MaxResWDeriv.size, MaxResDeriv.size, hsz]

/-- **Subsumption Simulation `MaxResRefutation → Urquhart.ResProof`
(`maxResRefutation_to_urqResProof`):**
Any `MaxResRefutation F₀` compiles into a valid DAG `ResProof F_urq` of size `≤ F₀.length + π.size`. -/
def maxResRefutation_to_urqResProof {m : Nat} {F_urq : UrqCNF m} {F₀ : CNF m}
    (hmem : ∀ c ∈ F₀, urqClauseOf c ∈ F_urq)
    (π : MaxResRefutation F₀) :
    { π_res : ResProof F_urq // π_res.size ≤ F₀.length + π.size } := by
  obtain ⟨dw, hdw⟩ := maxResDeriv_to_maxResWDeriv_exact π.deriv
  let πw : MaxResWRefutation F₀ := ⟨π.final, dw, π.has_empty⟩
  obtain ⟨π_res, hsz⟩ := maxResWRefutation_to_urqResProof hmem πw
  have hπw_sz : πw.size = π.size := hdw
  rw [hπw_sz] at hsz
  exact ⟨π_res, hsz⟩

/-- **Bonacina–Bonet–Levy Section 5 Exponential Separation (`wPC_{F_2, N}` vs `Res`, `MaxRes`, and
`MaxResW` on Expander Tseitin Formulas, `bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes`):**
For every `m ≥ 7372800`, there exists an `8`-regular connected expander `G` on `n = 2 * m` vertices
(`4 * n` edge variables) and an odd charge `σ` such that `F = tseitinPerVertexCNF G σ` is an
unsatisfiable width-`≤ 8`, linear-size (`≤ 128 * n` clauses) CNF with `costH = 1` for which:
1. **`O(n)` `IsSumOnly` `wPC_{ZMod 2, N}` Refutation:** `wPC_{ZMod 2, N}` derives `⟨1, 1⟩` from
   `twinEncodeCNF (ZMod 2) F` in `≤ 1035 * n + 2` pure-`IsSumOnly` steps (and from the direct linear
   encoding `tseitinLinearWPolys G σ` in `≤ 7 * n + 2` steps);
2. **`2 ^ Ω(n)` Lower Bound for `Res`, `MaxRes`, and `MaxResW`:**
   - every `π_res : ResProof (tseitinCNF G σ)` has size `≥ 2 ^ (n / 14745600)`,
   - every `π_mr : MaxResRefutation F` satisfies `2 ^ (n / 14745600) ≤ π_mr.size + 128 * n`, and
   - every `π_mrw : MaxResWRefutation F` satisfies `2 ^ (n / 14745600) ≤ π_mrw.size + 128 * n`. -/
theorem bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes (m : Nat) (hm : 7372800 ≤ m) :
    ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      G.IsRegular 8 ∧
      (tseitinPerVertexCNF G σ).length ≤ 128 * G.numV ∧
      (∀ c ∈ tseitinPerVertexCNF G σ, c.length ≤ 8 ∧ IsTautClause c = false) ∧
      costH (H_twin (ZMod 2) G.numE)
        (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) = (1 : WithTop Nat) ∧
      (∃ prf_lin : WPCNProofOf (H_bool (ZMod 2) (Fin G.numE))
          (tseitinLinearWPolys G σ) ⟨1, 1⟩,
        prf_lin.size ≤ 7 * G.numV + 2 ∧ prf_lin.deriv.IsSumOnly) ∧
      (∃ prf_cnf : WPCNProofOf (H_twin (ZMod 2) G.numE)
          (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) ⟨1, 1⟩,
        prf_cnf.size ≤ 1035 * G.numV + 2 ∧ prf_cnf.deriv.IsSumOnly) ∧
      (∀ π_res : ResProof (tseitinCNF G σ),
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π_res.size : ℝ)) ∧
      (∀ π_mr : MaxResRefutation (tseitinPerVertexCNF G σ),
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤
          (π_mr.size : ℝ) + 128 * (G.numV : ℝ)) ∧
      (∀ π_mrw : MaxResWRefutation (tseitinPerVertexCNF G σ),
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤
          (π_mrw.size : ℝ) + 128 * (G.numV : ℝ)) := by
  obtain ⟨G, hV, hE, hreg, hconn, hexp⟩ :=
    urquhart87_exists_linear_expander_family m (by omega)
  have hnpos : 0 < G.numV := by omega
  let σ := canonicalOddCharge G.numV hnpos
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G hnpos
  have hc1 : oddComponentCount G σ = 1 :=
    oddComponentCount_eq_one_of_connected_odd hconn hodd
  have hF_len : (tseitinPerVertexCNF G σ).length ≤ 128 * G.numV := by
    calc (tseitinPerVertexCNF G σ).length
        ≤ G.numV * 2 ^ (8 - 1) := length_tseitinPerVertexCNF_le hreg.isBoundedDeg σ
      _ = 128 * G.numV := by ring
  have hres_lb : ∀ π_res : ResProof (tseitinCNF G σ),
      (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π_res.size : ℝ) := by
    intro π_res
    have hmain := urquhart87_expander_tseitin_exp_res_lb G hconn (by omega) (d := 8) (by omega)
      hreg.isBoundedDeg (α := (1 / 80 : ℝ)) (by norm_num) hexp σ hodd π_res
    have hVreal : (14745600 : ℝ) ≤ (G.numV : ℝ) := by
      have : 14745600 ≤ G.numV := by omega
      exact_mod_cast this
    have hs := hmain.2 (by push_cast; linarith) (by linarith)
    have hexp_eq :
        ((1 / 80 : ℝ) ^ 2 / (288 * (8 : Nat))) * (G.numV : ℝ) =
          (G.numV : ℝ) / 14745600 := by
      push_cast; ring
    rwa [hexp_eq] at hs
  obtain ⟨prf_lin, hsz_lin, hsum_lin⟩ := wpcN_f2_tseitin_linear_prop5_1 G σ
  obtain ⟨prf_cnf, hsz_cnf, hsum_cnf⟩ := wpcN_f2_tseitin_perVertexCNF_prop5_1 G σ
  have hex_lin : ∃ p : WPCNProofOf (H_bool (ZMod 2) (Fin G.numE))
      (tseitinLinearWPolys G σ) ⟨1, (oddComponentCount G σ : Int)⟩,
      p.size ≤ 7 * G.numV + 2 ∧ p.deriv.IsSumOnly :=
    ⟨prf_lin, hsz_lin, hsum_lin⟩
  have hex_cnf : ∃ p : WPCNProofOf (H_twin (ZMod 2) G.numE)
      (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) ⟨1, (oddComponentCount G σ : Int)⟩,
      p.size ≤ 1035 * G.numV + 2 ∧ p.deriv.IsSumOnly :=
    ⟨prf_cnf, by omega, hsum_cnf⟩
  rw [hc1] at hex_lin hex_cnf
  refine ⟨G, σ, hV, hE, hreg, hF_len,
    fun c hc => ⟨clause_length_le_of_mem_tseitinPerVertexCNF hreg.isBoundedDeg hc,
      isTautClause_false_of_mem_tseitinPerVertexCNF G σ hc⟩,
    by rw [costH_tseitinPerVertexCNF_eq, hc1]; rfl,
    hex_lin,
    hex_cnf,
    hres_lb,
    ?_, ?_⟩
  · intro π_mr
    obtain ⟨π_res, hsz⟩ :=
      maxResRefutation_to_urqResProof (fun _ hc => urqClauseOf_mem_tseitinCNF G σ hc) π_mr
    have hlb := hres_lb π_res
    have hnat : π_res.size ≤ π_mr.size + 128 * G.numV := by omega
    have hreal : (π_res.size : ℝ) ≤ (π_mr.size : ℝ) + 128 * (G.numV : ℝ) := by
      exact_mod_cast hnat
    exact hlb.trans hreal
  · intro π_mrw
    obtain ⟨π_res, hsz⟩ :=
      maxResWRefutation_to_urqResProof (fun _ hc => urqClauseOf_mem_tseitinCNF G σ hc) π_mrw
    have hlb := hres_lb π_res
    have hnat : π_res.size ≤ π_mrw.size + 128 * G.numV := by omega
    have hreal : (π_res.size : ℝ) ≤ (π_mrw.size : ℝ) + 128 * (G.numV : ℝ) := by
      exact_mod_cast hnat
    exact hlb.trans hreal

end

end PNP.BBL23DualRailCircResAndTseitinCore
