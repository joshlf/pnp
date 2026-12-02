/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PCXORSubstitutionCore
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations
import PNP.AlgebraicBlockLifting
import PNP.PCRMultilinearizationCore
import PNP.CEIResWidthToPCDegreeAndAutom
import PNP.AlekhnovichRazborovExpanderPC
import PNP.GalesiLauriaPCDegreeOptimalityLB
import PNP.AlgebraicGraphColoringAtlas
import PNP.ExpanderOddMatchingResLB
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.StaticVsDynamicAlgebraicAtlas

/-!
# FLMNV `PCR` vs. `PC` Exponential Separation & XOR-Lifting Degree-to-Size Engine

This module establishes two core separation and lifting pillars inspired by Filmus, Lauria, Mikša,
Nordström, and Vinyals (*Towards an Understanding of Polynomial Calculus: New Separations and Lower
Bounds*, *Theory of Computing* **21**(4):1–48, 2025, `doi:10.4086/toc.2025.v021a004`; preliminary
version *ICALP 2013*):

1. **Unconditional Exponential `PCR` vs. `PC` Separation & Complete Simulation Lattice (`Section 1`):**
   - On `allPosUnitCNF n` (`O(n)` CNF size: one positive clause `x_0 ∨ ... ∨ x_{n-1}` plus `n`
     negative unit clauses `¬x_i`), constructs explicit polynomial-size `TreeRes`, `DAGRes`, and
     `PCR_R` refutations over every nontrivial commutative ring `R`, while proving that EVERY `PC_R`
     (without twin variables) and `AlgNS_R` refutation requires monomial size at least `2 ^ n + 1`.
   - Proves `pcr_p_simulates_dagRes` over every `[Field F]` by tracking `polySize ≤ 3` across
     `compileDAGStepsToPCR`.
   - Combines these with `pcr_p_simulates_pc`, `algNS_strictly_p_dominated_by_pc_all_fields`, and
     `dagRes_cannot_p_simulate_algebraic_via_pm` to establish the complete all-field simulation
     lattice:
     - `AlgNS_F ⊊_p PC_F ⊊_p PCR_F`,
     - `DAGRes ⊊_p PCR_F`,
     - `PIncomparable (pcCNFSystem F) dagResSystem` (`PC_F ⋈_p DAGRes`).
2. **FLMNV XOR-Lifting Degree-to-Size Engine (`Section 2`):**
   - For any CNF `F₀ : CNF n` and any nontrivial commutative ring `R`, formalizes the `4 ^ n`-element
     XOR restriction space `XorRestriction n` (`(side, val)` fixing one coordinate of each XOR pair
     and mapping the surviving coordinate into a single `PCR` twin variable).
   - Proves that every `PCR` monomial touching `≥ L` distinct XOR blocks survives at most `(3/4)^L`
     of all restrictions (`card_xorPCR_monomial_survives_le`), while every surviving monomial touching
     `< L` XOR blocks restricts to support cardinality `≤ 2 * (L - 1)`.
   - Combines restriction extraction (`restrictXorPCRProof_exists`) with `pcr_multilinearize_of_fatZero`
     to prove **`flmnv_xorSubst_pcr_size_lb`**: if `cnfMaxLen F₀ ≤ 2 * L` and every `PCRProof R F₀`
     (or `PCProof R`) has degree `> 2 * L`, then every `π : PCRProof R (xorSubstCNF F₀)` obeys
     `4 ^ L ≤ π.size * 3 ^ L` and `2 ^ (L / 3) ≤ π.size` — directly boosting degree `d` to
     `2 ^ Ω(d)` monomial size WITHOUT the `d ^ 2 / N` loss of Impagliazzo–Pudlák–Sgall.
3. **Concrete Instantiations Across Published Degree Lower Bounds (`Section 3`):**
   - **`MGT(G)[⊕_2]` (`mgtCNF_xorSubst_pcr_exp_size_lb`):** breaks the `d ^ 2 / N = O(1)` barrier of
     `IPS99`, lifting Galesi–Lauria's `Ω(√N)` degree lower bound on `mgtCNF (explicitMGTGraph n)` to
     an all-field `2 ^ (n / 3072)` `PCR_F` monomial-size lower bound on a constant-width `44`-CNF.
   - **Boundary Expanders (`expanderMod2_xorSubst_pcr_exp_size_lb`,
     `expanderMod3_xorSubst_pcr_exp_size_lb`, `universalExpander_xorSubst_pcr_exp_size_lb`):**
     direct `2 ^ Ω(n)` `PCR_F` size lower bounds on XOR-substituted `Mod_2`, `Mod_3`, and universal
     expanders.
   - **Lauria–Nordström `k`-Colorability (`lnColoring_xorSubst_pcr_exp_size_lb`):** all-field
     `2 ^ (n / 240000)` `PCR_F` size lower bound on `xorSubstCNF (kColorCNF (lnHardGraph n k) k)`.
-/

set_option autoImplicit false

namespace PNP.FLMNVPCRVsPCSeparation

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize PSimulates treeResSystem)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.AlgebraicBlockLifting (two_pow_div3_le_of_four_le_mul_three)
open PNP.PCRMultilinearizationCore
  (cnfMaxLen cnfMaxLen_le_of_all length_le_cnfMaxLen fatLineCount fatMonos
   pcr_multilinearize_of_fatZero)
open PNP.CEIResWidthToPCDegreeAndAutom
  (pcrLitVar pcrClausePoly_eq_monomial pcrClauseMono monoDeg_pcrClauseMono
   compileDAGStepToPCR compileDAGStepsToPCR compileDAGStepToPCR_spec
   dagRes_width_to_pcr_and_pc_degree)
open PNP.AlekhnovichRazborovExpanderPC
  (PIncomparable not_pSimulates_of_poly_and_exp
   expanderMod2CNF_pcr_lower_bound expanderMod3CNF_pcr_lower_bound
   universalExpanderKCNF_pcr_lower_bound_exact)
open PNP.BoundaryExpanderKCNFCore
  (expanderMod2CNF expanderMod3CNF universalExpanderKCNF
   expanderMod2CNF_props expanderMod3CNF_props)
open PNP.GraphOrderingPrincipleCore
  (mgtCNF explicitMGTGraph mgtCNF_explicit_maxLen_le_22 mgtCNF_unsat)
open PNP.GalesiLauriaPCDegreeOptimalityLB
  (mgtCNF_explicit_pcr_deg_lb)
open PNP.GraphKColoringCNFCore (kColorCNF)
open PNP.LauriaNordstromColoringGroebnerLB (lnHardGraph)
open PNP.AlgebraicGraphColoringAtlas (algebraic_graph_coloring_grand_atlas)
open PNP.ExpanderOddMatchingResLB (dagRes_cannot_p_simulate_algebraic_via_pm)
open PNP.BCIPPebblingNSVsPCExponentialSep (algNS_strictly_p_dominated_by_pc_all_fields)
open PNP.PCXORSubstitutionCore

/-! ## Section 1: Unconditional `PCR` vs. `PC` Separation & Complete `p`-Simulation Lattice -/

section PCRVsPCSeparation

/-- The `n`-variable unsatisfiable CNF consisting of the single all-positive clause
`x_0 ∨ x_1 ∨ ... ∨ x_{n-1}` followed by all `n` negative unit clauses `¬x_0, ..., ¬x_{n-1}`. -/
def allPosUnitCNF (n : Nat) : CNF n :=
  posClause (List.finRange n) :: (List.finRange n).map fun v => [⟨v, false⟩]

/-- `allPosUnitCNF n` is unsatisfiable for every `n : Nat`. -/
theorem allPosUnitCNF_unsat (n : Nat) : (allPosUnitCNF n).Unsatisfiable := by
  intro α
  dsimp only [allPosUnitCNF, CNF.eval]
  rw [List.all_cons]
  by_cases hall : ∀ v : Fin n, α v = false
  · have hpos : (posClause (List.finRange n)).eval α = false := by
      dsimp only [posClause, Clause.eval]
      rw [List.any_eq_false]
      intro l hl
      rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
      simp [Lit.eval, hall v]
    simp [hpos]
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    have hvt : α v = true := Bool.eq_true_of_not_eq_false hv
    have hneg : (((List.finRange n).map fun w => ([⟨w, false⟩] : Clause n)).all
        fun (c : Clause n) => c.eval α) = false := by
      rw [List.all_eq_false]
      refine ⟨[⟨v, false⟩], List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
      simp [Clause.eval, Lit.eval, hvt]
    rw [hneg]
    simp

/-- Linear CNF size bound for `allPosUnitCNF n`: `cnfSize (allPosUnitCNF n) ≤ 3 * n + 2`. -/
theorem cnfSize_allPosUnitCNF_le (n : Nat) :
    cnfSize (allPosUnitCNF n) ≤ 3 * n + 2 := by
  have hunit : ∀ (vs : List (Fin n)),
      cnfSize (vs.map fun v => ([⟨v, false⟩] : Clause n)) = 2 * vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
        simp only [List.map_cons, cnfSize, List.length_cons, List.length_nil] at ih ⊢
        omega
  dsimp only [allPosUnitCNF]
  rw [cnfSize, hunit, List.length_finRange]
  have hposlen : (posClause (List.finRange n)).length = n := by
    simp [posClause]
  rw [hposlen]
  omega

/-- Constructive linear-size `TreeResTree` refutation of `allPosUnitCNF n`, resolving off the
tail of `posClause (List.finRange n)` one variable at a time. -/
def allPosUnitTreeAux (n : Nat) : (k : Nat) → k ≤ n → TreeResTree n
  | 0, _ => .leaf (posClause (List.finRange n))
  | k + 1, hk =>
      let v : Fin n := ⟨k, by omega⟩
      .resolve v
        (posClause ((List.finRange n).drop (k + 1)))
        (allPosUnitTreeAux n k (by omega))
        (.leaf [⟨v, false⟩])

private theorem posClause_drop_cons {n : Nat} (k : Nat) (hk : k < n) :
    posClause ((List.finRange n).drop k) =
      ⟨⟨k, hk⟩, true⟩ :: posClause ((List.finRange n).drop (k + 1)) := by
  have hdrop : (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
    have hlt : k < (List.finRange n).length := by simp [hk]
    rw [List.drop_eq_getElem_cons hlt]
    simp
  simp [posClause, hdrop]

private theorem allPosUnitTreeAux_clause (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      (allPosUnitTreeAux n k hk).rootClause = posClause ((List.finRange n).drop k)
  | 0, _ => by simp [allPosUnitTreeAux, TreeResTree.rootClause]
  | k + 1, hk => rfl

private theorem allPosUnitTreeAux_valid (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (allPosUnitTreeAux n k hk).isValid (allPosUnitCNF n) = true
  | 0, _ => by
      dsimp only [allPosUnitTreeAux, TreeResTree.isValid]
      exact decide_eq_true (by simp [allPosUnitCNF])
  | k + 1, hk => by
      have hk_lt : k < n := by omega
      have hih := allPosUnitTreeAux_valid n k (by omega)
      have hcl := allPosUnitTreeAux_clause n k (by omega)
      have hmem_unit : ([⟨⟨k, hk_lt⟩, false⟩] : Clause n) ∈ allPosUnitCNF n := by
        dsimp only [allPosUnitCNF]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩)
      dsimp only [allPosUnitTreeAux, TreeResTree.isValid]
      rw [hih, hcl, posClause_drop_cons k hk_lt]
      simp only [TreeResTree.rootClause, Bool.true_and, decide_eq_true hmem_unit, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq, List.mem_cons, true_or, decide_true, Bool.or_eq_true]
      refine ⟨?_, ?_⟩
      · intro l hl
        rcases hl with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
      · intro l hl
        rcases hl with rfl | hfalse
        · exact Or.inl rfl
        · cases hfalse

private theorem allPosUnitTreeAux_size (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (allPosUnitTreeAux n k hk).size = 2 * k + 1
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [allPosUnitTreeAux, TreeResTree.size]
      rw [allPosUnitTreeAux_size n k (by omega)]
      omega

/-- Explicit linear-size `TreeResProof (allPosUnitCNF n)` of size `2 * n + 1`. -/
def allPosUnitTreeProof (n : Nat) : TreeResProof (allPosUnitCNF n) where
  tree := allPosUnitTreeAux n n (Nat.le_refl n)
  valid := allPosUnitTreeAux_valid n n (Nat.le_refl n)
  root_nil := by
    rw [allPosUnitTreeAux_clause n n (Nat.le_refl n)]
    have hdrop : (List.finRange n).drop n = [] := by
      rw [List.drop_eq_nil_iff]
      simp
    simp [posClause, hdrop]

/-- `allPosUnitCNF n` admits a `TreeResProof` of size `2 * n + 1`. -/
theorem allPosUnitCNF_treeRes_linear_ub (n : Nat) :
    ∃ t : TreeResProof (allPosUnitCNF n), t.tree.size ≤ 2 * n + 1 :=
  ⟨allPosUnitTreeProof n, by
    dsimp only [allPosUnitTreeProof]
    rw [allPosUnitTreeAux_size n n (Nat.le_refl n)]⟩

/-- `allPosUnitCNF n` admits a `DAGResProof` of size `≤ 2 * n + 1`. -/
theorem allPosUnitCNF_dagRes_linear_ub (n : Nat) :
    ∃ π : DAGResProof (allPosUnitCNF n), π.size ≤ 2 * n + 1 := by
  let t := allPosUnitTreeProof n
  obtain ⟨hdag, hsz, _⟩ := treeRes_embeds_in_dagRes t
  refine ⟨hdag, ?_⟩
  have htsz : t.tree.size = 2 * n + 1 := allPosUnitTreeAux_size n n (Nat.le_refl n)
  omega

-- Helper: emit a chain of `mulVar` steps starting at line `startIdx`, keeping every emitted line's
-- `polySize` bounded by `polySize` of the starting line.
private theorem emitMulVarsChain_size {R : Type} [CommRing R] {m : Nat}
    (ax : List (MvPolynomial (Fin m) R))
    (vars : List (Fin m)) (steps0 : List (PCStep R m)) (startIdx : Nat)
    (p0 : MvPolynomial (Fin m) R) (B : Nat)
    (hlt : startIdx < steps0.length)
    (hval : (pcLines ax steps0).getD startIdx 0 = p0)
    (hp0 : polySize p0 ≤ B)
    (hall : ∀ q ∈ pcLines ax steps0, polySize q ≤ B) :
    ∃ (steps1 : List (PCStep R m)) (outIdx : Nat),
      steps1.length = steps0.length + vars.length ∧
      (∀ i < steps0.length, (pcLines ax steps1).getD i 0 = (pcLines ax steps0).getD i 0) ∧
      outIdx < steps1.length ∧
      (pcLines ax steps1).getD outIdx 0 =
        (vars.map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)).prod * p0 ∧
      (∀ q ∈ pcLines ax steps1, polySize q ≤ B) := by
  induction vars generalizing steps0 startIdx p0 with
  | nil =>
      refine ⟨steps0, startIdx, by simp, fun _ _ => rfl, hlt, by simpa using hval, hall⟩
  | cons v vs ih =>
      let s1 := steps0 ++ [.mulVar startIdx v]
      have hlen0 : (pcLines ax steps0).length = steps0.length := by
        dsimp only [pcLines]
        have haux : ∀ (acc : List (MvPolynomial (Fin m) R)) (ss : List (PCStep R m)),
            (pcLinesAux ax acc ss).length = acc.length + ss.length := by
          intro acc ss
          induction ss generalizing acc with
          | nil => simp [pcLinesAux]
          | cons a as iha =>
              dsimp only [pcLinesAux]; rw [iha, List.length_append, List.length_singleton,
                List.length_cons]; omega
        simpa using haux [] steps0
      have hs1_lines : pcLines ax s1 = pcLines ax steps0 ++ [MvPolynomial.X v * p0] := by
        dsimp only [pcLines, s1]
        rw [pcLinesAux_append]
        simp only [pcLinesAux, pcEvalStep]
        change pcLinesAux ax [] steps0 ++ [MvPolynomial.X v * (pcLines ax steps0).getD startIdx 0] = _
        rw [hval]
      have hsz_mul : polySize (MvPolynomial.X v * p0) ≤ B := by
        refine le_trans (polySize_mul_le _ _) ?_
        have hx := polySize_X_le (R := R) v
        calc polySize (MvPolynomial.X v : MvPolynomial (Fin m) R) * polySize p0
            ≤ 1 * B := Nat.mul_le_mul hx hp0
          _ = B := Nat.one_mul B
      have hlt1 : steps0.length < s1.length := by simp [s1]
      have hval1 : (pcLines ax s1).getD steps0.length 0 = MvPolynomial.X v * p0 := by
        rw [hs1_lines, ← hlen0, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hall1 : ∀ q ∈ pcLines ax s1, polySize q ≤ B := by
        intro q hq
        rw [hs1_lines, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq0 | rfl
        · exact hall q hq0
        · exact hsz_mul
      obtain ⟨steps2, outIdx, hlen2, hpres2, hout_lt, hout_val, hall2⟩ :=
        ih s1 steps0.length (MvPolynomial.X v * p0) hlt1 hval1 hsz_mul hall1
      refine ⟨steps2, outIdx, ?_, ?_, hout_lt, ?_, hall2⟩
      · rw [hlen2]; simp [s1]; omega
      · intro i hi
        rw [hpres2 i (by simp [s1]; omega), hs1_lines, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      · rw [hout_val, List.map_cons, List.prod_cons]
        ring

/-- **Polynomial-Size `PCR_R` Refutation of `allPosUnitCNF n` Over Every Ring
(`allPosUnitCNF_pcr_poly_ub`):**
Over every nontrivial commutative ring `R`, `allPosUnitCNF n` admits a `PCRProof R` of monomial
size at most `9 * (n + 2) ^ 2` (using only single monomials and twin axioms of `polySize ≤ 3`). -/
theorem allPosUnitCNF_pcr_poly_ub (R : Type) [CommRing R] [Nontrivial R] (n : Nat) :
    ∃ π : PCRProof R (allPosUnitCNF n), π.size ≤ 9 * (n + 2) ^ 2 := by
  let ax := pcrAxioms R (allPosUnitCNF n)
  let tailMono (k : Nat) : MvPolynomial (Fin (2 * n)) R :=
    pcrClausePoly R (posClause ((List.finRange n).drop k))
  have hpcLen : ∀ (ss : List (PCStep R (2 * n))), (pcLines ax ss).length = ss.length := by
    intro ss
    dsimp only [pcLines]
    have haux : ∀ (acc : List (MvPolynomial (Fin (2 * n)) R)) (xs : List (PCStep R (2 * n))),
        (pcLinesAux ax acc xs).length = acc.length + xs.length := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp [pcLinesAux]
      | cons a as iha =>
          dsimp only [pcLinesAux]; rw [iha, List.length_append, List.length_singleton,
            List.length_cons]; omega
    simpa using haux [] ss
  have htail_sz : ∀ k, polySize (tailMono k) ≤ 3 := fun k => by
    dsimp only [tailMono]
    rw [posClause_pcr_size_eq_one]
    decide
  have hstep : ∀ (k : Nat), k ≤ n →
      ∃ (ss : List (PCStep R (2 * n))) (curIdx : Nat),
        ss.length ≤ 1 + k * (2 * n + 4) ∧
        curIdx < ss.length ∧
        (pcLines ax ss).getD curIdx 0 = tailMono k ∧
        (∀ q ∈ pcLines ax ss, polySize q ≤ 3) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨[.axiomStep 0], 0, by simp, by simp, ?_, ?_⟩
        · have hax0 : ax.getD 0 0 = tailMono 0 := by
            simp [ax, pcrAxioms, allPosUnitCNF, tailMono]
          dsimp only [pcLines, pcLinesAux, pcEvalStep]
          simpa using hax0
        · intro q hq
          have hax0 : ax.getD 0 0 = tailMono 0 := by
            simp [ax, pcrAxioms, allPosUnitCNF, tailMono]
          simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hq
          rw [hq, hax0]
          exact htail_sz 0
    | succ k ih =>
        intro hk
        have hk_lt : k < n := by omega
        obtain ⟨ss0, idx0, hlen0, hidx0, hval0, hall0⟩ := ih (by omega)
        let v : Fin n := ⟨k, hk_lt⟩
        let restVars : List (Fin (2 * n)) :=
          ((List.finRange n).drop (k + 1)).map fun w => pcrVar w false
        have hrest_len : restVars.length ≤ n := by
          dsimp only [restVars]; rw [List.length_map, List.length_drop, List.length_finRange]; omega
        have hrest_prod :
            (restVars.map (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) R)).prod =
              tailMono (k + 1) := by
          dsimp only [restVars, tailMono, pcrClausePoly, posClause]
          rw [List.map_map, List.map_map]
          rfl
        have htail_k : tailMono k = MvPolynomial.X (pcrVar v false) * tailMono (k + 1) := by
          dsimp only [tailMono]
          rw [posClause_drop_cons k hk_lt]
          simp [pcrClausePoly, v]
        -- Step 1: Introduce unit axiom `X (pcrVar v true)` at index `k + 1` in `allPosUnitCNF n`.
        have hax_unit : ax.getD (k + 1) 0 = MvPolynomial.X (pcrVar v true) := by
          dsimp only [ax, pcrAxioms, allPosUnitCNF]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk_lt]),
            List.getElem?_map, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [hk_lt])]
          simp [pcrClausePoly, v]
        let ss1 := ss0 ++ [.axiomStep (k + 1)]
        have hs1_lines : pcLines ax ss1 = pcLines ax ss0 ++ [MvPolynomial.X (pcrVar v true)] := by
          dsimp only [pcLines, ss1]
          rw [pcLinesAux_append]
          simp only [pcLinesAux, pcEvalStep, hax_unit]
        have hall1 : ∀ q ∈ pcLines ax ss1, polySize q ≤ 3 := by
          intro q hq
          rw [hs1_lines, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq0 | rfl
          · exact hall0 q hq0
          · exact le_trans (polySize_X_le _) (by decide)
        have hval1 : (pcLines ax ss1).getD ss0.length 0 = MvPolynomial.X (pcrVar v true) := by
          rw [hs1_lines, ← hpcLen ss0, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        obtain ⟨ss2, idxPos, hlen2, hpres2, hidxPos, hvalPos, hall2⟩ :=
          emitMulVarsChain_size ax restVars ss1 ss0.length (MvPolynomial.X (pcrVar v true)) 3
            (by simp [ss1]) hval1 (le_trans (polySize_X_le _) (by decide)) hall1
        rw [hrest_prod] at hvalPos
        -- Step 2: Introduce twin axiom `twinBoolAx R v` at index `(allPosUnitCNF n).length + k`.
        have hax_twin : ax.getD ((allPosUnitCNF n).length + k) 0 = twinBoolAx R v := by
          dsimp only [ax, pcrAxioms]
          have hcl_len : ((allPosUnitCNF n).map (pcrClausePoly R)).length =
              (allPosUnitCNF n).length := List.length_map _
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl_len,
            Nat.add_sub_cancel_left, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [hk_lt])]
          simp [v]
        have htwin_sz : polySize (twinBoolAx R v) ≤ 3 := by
          dsimp only [twinBoolAx]
          rw [sub_eq_add_neg]
          refine le_trans (polySize_add_le _ _) ?_
          refine le_trans (Nat.add_le_add_right (polySize_add_le _ _) _) ?_
          have h1 := polySize_X_le (R := R) (pcrVar v true)
          have h2 := polySize_X_le (R := R) (pcrVar v false)
          have h3 : polySize (-1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
            rw [polySize_neg]
            simpa only [map_one] using polySize_C_le (R := R) (n := 2 * n) (1 : R)
          omega
        let ss3 := ss2 ++ [.axiomStep ((allPosUnitCNF n).length + k)]
        have hs3_lines : pcLines ax ss3 = pcLines ax ss2 ++ [twinBoolAx R v] := by
          dsimp only [pcLines, ss3]
          rw [pcLinesAux_append]
          simp only [pcLinesAux, pcEvalStep, hax_twin]
        have hall3 : ∀ q ∈ pcLines ax ss3, polySize q ≤ 3 := by
          intro q hq
          rw [hs3_lines, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq0 | rfl
          · exact hall2 q hq0
          · exact htwin_sz
        have hval3 : (pcLines ax ss3).getD ss2.length 0 = twinBoolAx R v := by
          rw [hs3_lines, ← hpcLen ss2, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        obtain ⟨ss4, idxTwin, hlen4, hpres4, hidxTwin, hvalTwin, hall4⟩ :=
          emitMulVarsChain_size ax restVars ss3 ss2.length (twinBoolAx R v) 3
            (by simp [ss3]) hval3 htwin_sz hall3
        rw [hrest_prod] at hvalTwin
        -- Step 3: Combine `idx0` (`x̄_k * M`), `idxPos` (`x_k * M`), and `idxTwin` (`(x_k + x̄_k - 1) * M`).
        have hget_idx0 : (pcLines ax ss4).getD idx0 0 = tailMono k := by
          have hlt1 : idx0 < ss1.length := by simp [ss1]; omega
          have hlt2 : idx0 < ss2.length := by rw [hlen2]; omega
          have hlt3 : idx0 < ss3.length := by simp [ss3]; omega
          rw [hpres4 idx0 hlt3, hs3_lines, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hpcLen]; exact hlt2),
            ← List.getD_eq_getElem?_getD, hpres2 idx0 hlt1, hs1_lines,
            List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpcLen]; exact hidx0),
            ← List.getD_eq_getElem?_getD, hval0]
        have hget_idxPos : (pcLines ax ss4).getD idxPos 0 =
            tailMono (k + 1) * MvPolynomial.X (pcrVar v true) := by
          have hlt3 : idxPos < ss3.length := by simp [ss3]; omega
          rw [hpres4 idxPos hlt3, hs3_lines, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hpcLen]; exact hidxPos),
            ← List.getD_eq_getElem?_getD, hvalPos]
        let ss5 := ss4 ++ [.lincomb 1 idx0 1 idxPos]
        have hsum_val : pcEvalStep ax (pcLines ax ss4) (.lincomb 1 idx0 1 idxPos) =
            tailMono k + tailMono (k + 1) * MvPolynomial.X (pcrVar v true) := by
          dsimp only [pcEvalStep]
          rw [hget_idx0, hget_idxPos, one_smul, one_smul]
        have hs5_lines : pcLines ax ss5 =
            pcLines ax ss4 ++ [tailMono k + tailMono (k + 1) * MvPolynomial.X (pcrVar v true)] := by
          dsimp only [pcLines, ss5]
          rw [pcLinesAux_append]
          dsimp only [pcLinesAux]
          change pcLines ax ss4 ++ [pcEvalStep ax (pcLines ax ss4) _] = _
          rw [hsum_val]
          rfl
        have hsum_sz : polySize (tailMono k + tailMono (k + 1) * MvPolynomial.X (pcrVar v true)) ≤ 3 := by
          refine le_trans (polySize_add_le _ _) ?_
          have h1 : polySize (tailMono k) = 1 := posClause_pcr_size_eq_one _
          have h2 : polySize (tailMono (k + 1) * MvPolynomial.X (pcrVar v true)) ≤ 1 := by
            refine le_trans (polySize_mul_le _ _) ?_
            have ha : polySize (tailMono (k + 1)) = 1 := posClause_pcr_size_eq_one _
            have hb := polySize_X_le (R := R) (pcrVar v true)
            rw [ha, Nat.one_mul]; exact hb
          omega
        let ss6 := ss5 ++ [.lincomb 1 ss4.length (-1) idxTwin]
        have hfin_val : pcEvalStep ax (pcLines ax ss5) (.lincomb 1 ss4.length (-1) idxTwin) =
            tailMono (k + 1) := by
          dsimp only [pcEvalStep]
          have hg1 : (pcLines ax ss5).getD ss4.length 0 =
              tailMono k + tailMono (k + 1) * MvPolynomial.X (pcrVar v true) := by
            rw [hs5_lines, ← hpcLen ss4, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hg2 : (pcLines ax ss5).getD idxTwin 0 = tailMono (k + 1) * twinBoolAx R v := by
            rw [hs5_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hidxTwin),
              ← List.getD_eq_getElem?_getD, hvalTwin]
          rw [hg1, hg2, one_smul, neg_smul, one_smul, htail_k, twinBoolAx]
          ring
        have hs6_lines : pcLines ax ss6 = pcLines ax ss5 ++ [tailMono (k + 1)] := by
          dsimp only [pcLines, ss6]
          rw [pcLinesAux_append]
          dsimp only [pcLinesAux]
          change pcLines ax ss5 ++ [pcEvalStep ax (pcLines ax ss5) _] = _
          rw [hfin_val]
          rfl
        refine ⟨ss6, ss5.length, ?_, by simp [ss6], ?_, ?_⟩
        · have h6len : ss6.length = ss0.length + 2 * restVars.length + 4 := by
            dsimp only [ss6, ss5, ss3, ss1]
            rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton,
              hlen4, List.length_append, List.length_singleton, hlen2, List.length_append,
              List.length_singleton]
            omega
          rw [h6len, Nat.add_mul, Nat.one_mul]
          omega
        · rw [hs6_lines, ← hpcLen ss5, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · intro q hq
          rw [hs6_lines, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq5 | rfl
          · rw [hs5_lines, List.mem_append, List.mem_singleton] at hq5
            rcases hq5 with hq4 | rfl
            · exact hall4 q hq4
            · exact hsum_sz
          · exact htail_sz (k + 1)
  obtain ⟨ss, curIdx, hlen, hcur, hval, hall⟩ := hstep n (Nat.le_refl n)
  have htail_n : tailMono n = 1 := by
    dsimp only [tailMono]
    have hdrop : (List.finRange n).drop n = [] := by rw [List.drop_eq_nil_iff]; simp
    simp [posClause, hdrop, pcrClausePoly]
  rw [htail_n] at hval
  let finalSteps := ss ++ [.lincomb 1 curIdx 0 curIdx]
  have hfin_lines : pcLines ax finalSteps = pcLines ax ss ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, one_smul]
    change pcLinesAux ax [] ss ++ [(pcLines ax ss).getD curIdx 0] = _
    rw [hval]
  have hlast : (pcLines ax finalSteps).getLast? = some 1 := by
    rw [hfin_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast⟩, ?_⟩
  dsimp only [PCProof.size]
  have hsum_le : ∀ (ls : List (MvPolynomial (Fin (2 * n)) R)),
      (∀ q ∈ ls, polySize q ≤ 3) → (ls.map polySize).sum ≤ 3 * ls.length := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hls q List.mem_cons_self
        have h2 := ih (fun q' hq' => hls q' (List.mem_cons_of_mem q hq'))
        omega
  have hall_fin : ∀ q ∈ pcLines ax finalSteps, polySize q ≤ 3 := by
    intro q hq
    rw [hfin_lines, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq0 | rfl
    · exact hall q hq0
    · exact le_trans (by simpa only [map_one] using polySize_C_le (R := R) (n := 2 * n) (1 : R))
        (by decide)
  have hsz_bd := hsum_le (pcLines ax finalSteps) hall_fin
  rw [hpcLen finalSteps] at hsz_bd
  have hfl : finalSteps.length ≤ 2 + n * (2 * n + 4) := by
    dsimp only [finalSteps]; rw [List.length_append, List.length_singleton]; omega
  have hquad : 3 * (2 + n * (2 * n + 4)) + 1 ≤ 9 * (n + 2) ^ 2 := by nlinarith
  change ((pcLines ax finalSteps).map polySize).sum + 1 ≤ 9 * (n + 2) ^ 2
  omega

/-- **Unconditional `2 ^ n` `PC_R` Monomial-Size Lower Bound on `allPosUnitCNF n`
(`allPosUnitCNF_pc_exp_lb`):**
Over every nontrivial commutative ring `R`, every `PC` refutation (without twin variables) of
`allPosUnitCNF n` must introduce `clausePoly R (posClause (List.finRange n))`, which has exact
monomial size `2 ^ n`, forcing `2 ^ n + 1 ≤ π.size`. -/
theorem allPosUnitCNF_pc_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat)
    (π : PCProof R ((allPosUnitCNF n).map (clausePoly R))) :
    2 ^ n + 1 ≤ π.size := by
  let ax := (allPosUnitCNF n).map (clausePoly R)
  let cPos := posClause (List.finRange n)
  have hmem : clausePoly R cPos ∈ pcLines ax π.steps := by
    by_contra hnot
    -- If `clausePoly R cPos` never appears as a line, every line vanishes at `x := fun _ => 0`!
    have hzero : ∀ (ss : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
        (∀ p ∈ acc, MvPolynomial.eval (fun _ : Fin n => (0 : R)) p = 0) →
        (clausePoly R cPos ∉ pcLinesAux ax acc ss) →
        ∀ p ∈ pcLinesAux ax acc ss, MvPolynomial.eval (fun _ : Fin n => (0 : R)) p = 0 := by
      intro ss
      induction ss with
      | nil => intro acc hacc _ p hp; exact hacc p hp
      | cons s rest ih =>
          intro acc hacc hno p hp
          let p_new := pcEvalStep ax acc s
          have hp_mem : p_new ∈ pcLinesAux ax (acc ++ [p_new]) rest :=
            pcLinesAux_prefix_mem ax (acc ++ [p_new]) rest p_new (by simp)
          have hp_ne : p_new ≠ clausePoly R cPos := fun heq => hno (heq ▸ hp_mem)
          apply ih (acc ++ [p_new]) _ hno p hp
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hacc q hq0
          · rw [List.mem_singleton] at hq1; subst hq1
            cases s with
            | axiomStep j =>
                dsimp only [p_new, pcEvalStep] at hp_ne ⊢
                cases j with
                | zero =>
                    have hax0 : ax.getD 0 0 = clausePoly R cPos := by
                      simp [ax, allPosUnitCNF, cPos]
                    exact absurd hax0 hp_ne
                | succ j' =>
                    by_cases hj : j' < n
                    · have haxj : ax.getD (j' + 1) 0 = MvPolynomial.X ⟨j', hj⟩ := by
                        dsimp only [ax, allPosUnitCNF]
                        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_cons_succ,
                          List.getElem?_map, List.getElem?_eq_getElem (by simp [hj])]
                        simp [clausePoly, litPoly]
                      rw [haxj, MvPolynomial.eval_X]
                    · have hge : ax.length ≤ j' + 1 := by
                        dsimp only [ax, allPosUnitCNF]; simp; omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
                        map_zero]
            | boolStep i =>
                simp [p_new, pcEvalStep]
            | lincomb a i₁ b i₂ =>
                dsimp only [p_new, pcEvalStep]
                have hg : ∀ idx, MvPolynomial.eval (fun _ : Fin n => (0 : R)) (acc.getD idx 0) = 0 :=
                  fun idx => by
                    by_cases hi : idx < acc.length
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                      exact hacc _ (List.getElem_mem hi)
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                        Option.getD_none, map_zero]
                simp only [map_add, MvPolynomial.smul_eq_C_mul, map_mul, hg, mul_zero, add_zero]
            | mulVar idx v =>
                dsimp only [p_new, pcEvalStep]
                rw [map_mul, MvPolynomial.eval_X, zero_mul]
    have h1_mem : (1 : MvPolynomial (Fin n) R) ∈ pcLines ax π.steps :=
      List.mem_of_getLast? π.last_one
    have h1_zero := hzero π.steps [] (fun _ h => nomatch h) hnot 1 h1_mem
    rw [map_one] at h1_zero
    exact one_ne_zero h1_zero
  have hle_sum : polySize (clausePoly R cPos) ≤ ((pcLines ax π.steps).map polySize).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨clausePoly R cPos, hmem, rfl⟩)
  have hsz_pos : polySize (clausePoly R cPos) = 2 ^ n := by
    dsimp only [cPos]
    rw [posClause_pc_size_eq_two_pow (List.nodup_finRange n), List.length_finRange]
  dsimp only [PCProof.size]
  change 2 ^ n + 1 ≤ ((pcLines ax π.steps).map polySize).sum + 1
  omega

/-- **Unconditional `2 ^ n` `AlgNS_R` Monomial-Size Lower Bound on `allPosUnitCNF n`
(`allPosUnitCNF_algNS_exp_lb`):**
Over every nontrivial commutative ring `R`, every `AlgNSRefutation R` of `allPosUnitCNF n` has
monomial size at least `2 ^ n + 1`. -/
theorem allPosUnitCNF_algNS_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat)
    (π : AlgNSRefutation R ((allPosUnitCNF n).map (clausePoly R))) :
    2 ^ n + 1 ≤ π.size := by
  let ax := (allPosUnitCNF n).map (clausePoly R)
  have hlen_pos : 0 < ax.length := by simp [ax, allPosUnitCNF]
  let j0 : Fin ax.length := ⟨0, hlen_pos⟩
  have hax0 : ax[j0.val] = clausePoly R (posClause (List.finRange n)) := by
    simp [ax, allPosUnitCNF, j0]
  have hp0_ne : π.axPolys[0]'(by rw [π.axLen]; exact hlen_pos) ≠ 0 := by
    intro hp0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) π.sum_eq_one
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at hev
    have h1 : (∑ j : Fin ax.length,
        MvPolynomial.eval (fun _ : Fin n => (0 : R))
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        MvPolynomial.eval (fun _ : Fin n => (0 : R)) ax[j.val]) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj0 : j.val = 0
      · have hjeq : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 := by
          simpa [hj0] using hp0
        rw [hjeq, map_zero, zero_mul]
      · let k := j.val - 1
        have hval : j.val = k + 1 := by dsimp only [k]; omega
        have hk : k < n := by
          have hj := j.isLt
          dsimp only [ax, allPosUnitCNF] at hj
          simp at hj; omega
        have haxk : ax[j.val] = MvPolynomial.X ⟨k, hk⟩ := by
          have h1 : ax[j.val] = ax[k + 1]'(by rw [← hval]; exact j.isLt) := by
            congr 1
          rw [h1]
          dsimp only [ax, allPosUnitCNF]
          simp [clausePoly, litPoly]
        rw [haxk, MvPolynomial.eval_X, mul_zero]
    have h2 : (∑ i : Fin n, MvPolynomial.eval (fun _ : Fin n => (0 : R)) (π.boolPolys i) *
        ((0 : R) ^ 2 - (0 : R))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _; simp
    rw [h1, h2, zero_add] at hev
    exact zero_ne_one hev
  have hp0_sz : 1 ≤ polySize (π.axPolys[0]'(by rw [π.axLen]; exact hlen_pos)) := by
    dsimp only [polySize]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (fun he => hp0_ne (MvPolynomial.support_eq_empty.mp he)))
  have hsingle : polySize (π.axPolys[0]'(by rw [π.axLen]; exact hlen_pos)) * polySize ax[0] ≤
      ∑ j : Fin ax.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val] :=
    Finset.single_le_sum (f := fun j : Fin ax.length =>
      polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val])
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
  have hpos_sz : polySize ax[0] = 2 ^ n := by
    have h0 : ax[0] = clausePoly R (posClause (List.finRange n)) := hax0
    rw [h0, posClause_pc_size_eq_two_pow (List.nodup_finRange n), List.length_finRange]
  have hmul : 2 ^ n ≤ polySize (π.axPolys[0]'(by rw [π.axLen]; exact hlen_pos)) * polySize ax[0] := by
    rw [hpos_sz]
    calc 2 ^ n = 1 * 2 ^ n := (Nat.one_mul _).symm
      _ ≤ polySize (π.axPolys[0]'(by rw [π.axLen]; exact hlen_pos)) * 2 ^ n :=
          Nat.mul_le_mul_right _ hp0_sz
  dsimp only [AlgNSRefutation.size]
  change 2 ^ n + 1 ≤ (∑ j : Fin ax.length,
    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val]) +
    (∑ i : Fin n, polySize (π.boolPolys i) * 2) + 1
  omega

/-- **Unconditional Separation `PC_R ⊈_p PCR_R` (`pc_cannot_p_simulate_pcr`):**
Over every nontrivial commutative ring `R`, Polynomial Calculus without twin variables cannot
polynomially simulate Polynomial Calculus with Resolution (`PCR_R`). -/
theorem pc_cannot_p_simulate_pcr (R : Type) [CommRing R] [Nontrivial R] :
    ¬ PSimulates (pcCNFSystem R) (pcrCNFSystem R) :=
  not_pSimulates_of_poly_and_exp (fun n => n) allPosUnitCNF (C_v := 1) (C_s := 3) (C_T := 9)
    (d := 2) (C_lb := 1) (by decide) (by decide)
    (fun n => by omega)
    (fun n => le_trans (cnfSize_allPosUnitCNF_le n) (by omega))
    (fun n => allPosUnitCNF_pcr_poly_ub R n)
    (fun n _ π => by
      have h := allPosUnitCNF_pc_exp_lb R n π
      simp only [Nat.div_one]
      change 2 ^ n ≤ π.size
      omega)

/-- **Unconditional Separation `PC_R ⊈_p DAGRes` (`pc_cannot_p_simulate_dagRes`):**
Over every nontrivial commutative ring `R`, Polynomial Calculus without twin variables cannot
polynomially simulate `DAGRes`. -/
theorem pc_cannot_p_simulate_dagRes (R : Type) [CommRing R] [Nontrivial R] :
    ¬ PSimulates (pcCNFSystem R) dagResSystem :=
  not_pSimulates_of_poly_and_exp (fun n => n) allPosUnitCNF (C_v := 1) (C_s := 3) (C_T := 2)
    (d := 1) (C_lb := 1) (by decide) (by decide)
    (fun n => by omega)
    (fun n => le_trans (cnfSize_allPosUnitCNF_le n) (by omega))
    (fun n => by
      obtain ⟨π, hπ⟩ := allPosUnitCNF_dagRes_linear_ub n
      exact ⟨π, by dsimp only [dagResSystem]; rw [Nat.pow_one]; omega⟩)
    (fun n _ π => by
      have h := allPosUnitCNF_pc_exp_lb R n π
      simp only [Nat.div_one]
      change 2 ^ n ≤ π.size
      omega)

/-- **Unconditional Separation `PC_R ⊈_p TreeRes` (`pc_cannot_p_simulate_treeRes`):**
Over every nontrivial commutative ring `R`, Polynomial Calculus without twin variables cannot even
polynomially simulate Tree Resolution (`TreeRes`). -/
theorem pc_cannot_p_simulate_treeRes (R : Type) [CommRing R] [Nontrivial R] :
    ¬ PSimulates (pcCNFSystem R) treeResSystem :=
  not_pSimulates_of_poly_and_exp (fun n => n) allPosUnitCNF (C_v := 1) (C_s := 3) (C_T := 2)
    (d := 1) (C_lb := 1) (by decide) (by decide)
    (fun n => by omega)
    (fun n => le_trans (cnfSize_allPosUnitCNF_le n) (by omega))
    (fun n => by
      obtain ⟨t, ht⟩ := allPosUnitCNF_treeRes_linear_ub n
      exact ⟨t, by dsimp only [treeResSystem]; rw [Nat.pow_one]; omega⟩)
    (fun n _ π => by
      have h := allPosUnitCNF_pc_exp_lb R n π
      simp only [Nat.div_one]
      change 2 ^ n ≤ π.size
      omega)

-- Helper: direct polynomial-size compilation of any `DAGResProof` into `PCRProof F` with every
-- derived line having `polySize ≤ 3`.
set_option maxHeartbeats 600000 in
private theorem pcr_polySize_le_three_of_dagRes_step {F : Type} [Field F] {n : Nat}
    (cnf : CNF n) (prevClauses : List (Clause n))
    (st : List (PCStep F (2 * n)) × List Nat) (s : DAGResStep n)
    (hval : s.isValid cnf prevClauses = true)
    (_hlen : st.2.length = prevClauses.length)
    (hprev : ∀ i < prevClauses.length,
      st.2.getD i 0 < st.1.length ∧
      (pcLines (pcrAxioms F cnf) st.1).getD (st.2.getD i 0) 0 =
        pcrClausePoly F (dedupLits (prevClauses.getD i [])))
    (hsz : ∀ q ∈ pcLines (pcrAxioms F cnf) st.1, polySize q ≤ 3) :
    ∃ (steps' : List (PCStep F (2 * n))) (outIdx : Nat),
      st.1.length ≤ steps'.length ∧
      steps'.length ≤ st.1.length + (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) ∧
      outIdx < steps'.length ∧
      (∀ i < st.1.length, (pcLines (pcrAxioms F cnf) steps').getD i 0 =
        (pcLines (pcrAxioms F cnf) st.1).getD i 0) ∧
      (pcLines (pcrAxioms F cnf) steps').getD outIdx 0 = pcrClausePoly F (dedupLits s.clause) ∧
      (∀ q ∈ pcLines (pcrAxioms F cnf) steps', polySize q ≤ 3) := by
  let ax := pcrAxioms F cnf
  have hpcLen : ∀ (ss : List (PCStep F (2 * n))), (pcLines ax ss).length = ss.length := by
    intro ss
    dsimp only [pcLines]
    have haux : ∀ (acc : List (MvPolynomial (Fin (2 * n)) F)) (xs : List (PCStep F (2 * n))),
        (pcLinesAux ax acc xs).length = acc.length + xs.length := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp [pcLinesAux]
      | cons a as iha =>
          dsimp only [pcLinesAux]; rw [iha, List.length_append, List.length_singleton,
            List.length_cons]; omega
    simpa using haux [] ss
  have hmono_sz : ∀ (μ : Fin (2 * n) →₀ Nat),
      polySize (MvPolynomial.monomial μ (1 : F)) ≤ 3 := fun μ => by
    dsimp only [polySize]
    rw [MvPolynomial.support_monomial]
    simp
  have hclause_sz : ∀ (c : Clause n), polySize (pcrClausePoly F c) ≤ 3 := fun c => by
    rw [pcrClausePoly_eq_monomial]; exact hmono_sz _
  -- Helper: reduce any monomial `monomial μ 1` to `monomial (clampMono μ) 1` keeping `polySize ≤ 3`.
  have hreduce : ∀ (k : Nat) (μ : Fin (2 * n) →₀ Nat) (steps0 : List (PCStep F (2 * n)))
      (idx0 : Nat),
      μ.sum (fun _ e => e) = k →
      idx0 < steps0.length →
      (pcLines ax steps0).getD idx0 0 = MvPolynomial.monomial μ (1 : F) →
      (∀ q ∈ pcLines ax steps0, polySize q ≤ 3) →
      ∃ (steps1 : List (PCStep F (2 * n))) (outIdx : Nat),
        steps0.length ≤ steps1.length ∧
        steps1.length ≤ steps0.length + k * (k + 2) ∧
        (∀ i < steps0.length, (pcLines ax steps1).getD i 0 = (pcLines ax steps0).getD i 0) ∧
        outIdx < steps1.length ∧
        (pcLines ax steps1).getD outIdx 0 = MvPolynomial.monomial (clampMono μ) (1 : F) ∧
        (∀ q ∈ pcLines ax steps1, polySize q ≤ 3) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro μ steps0 idx0 hk hidx0 hval0 hall0
        by_cases hml : ∀ u : Fin (2 * n), μ u ≤ 1
        · have hcl : clampMono μ = μ := by
            ext u; simp only [clampMono_apply]; have := hml u; split_ifs <;> omega
          rw [hcl]
          exact ⟨steps0, idx0, Nat.le_refl _, by omega, fun _ _ => rfl, hidx0, hval0, hall0⟩
        · push Not at hml
          obtain ⟨u, hu⟩ := hml
          -- Split `μ = rem + single u 2`, so `monomial μ 1 - monomial (rem + single u 1) 1 =
          -- monomial rem 1 * (X u ^ 2 - X u)`.
          let rem : Fin (2 * n) →₀ Nat := μ - Finsupp.single u 2
          have hrem_add : rem + Finsupp.single u 2 = μ := by
            ext w
            simp only [rem, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hwu
            · subst hwu; omega
            · omega
          let remVars : List (Fin (2 * n)) :=
            (List.finRange (2 * n)).flatMap fun w => List.replicate (rem w) w
          have hrem_prod :
              (remVars.map (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
                MvPolynomial.monomial rem (1 : F) := by
            have hrep : ∀ (w : Fin (2 * n)) (e : Nat),
                ((List.replicate e w).map
                  (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
                  MvPolynomial.monomial (Finsupp.single w e) (1 : F) := by
              intro w e
              induction e with
              | zero => simp
              | succ e ihe =>
                  rw [List.replicate_succ, List.map_cons, List.prod_cons, ihe, MvPolynomial.X,
                    MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add,
                    Nat.add_comm 1 e]
            have hfl : ∀ (ws : List (Fin (2 * n))),
                ((ws.flatMap fun w => List.replicate (rem w) w).map
                  (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
                  MvPolynomial.monomial (ws.map fun w => Finsupp.single w (rem w)).sum (1 : F) := by
              intro ws
              induction ws with
              | nil => simp
              | cons w ws ihw =>
                  rw [List.flatMap_cons, List.map_append, List.prod_append, hrep, ihw,
                    MvPolynomial.monomial_mul_monomial, one_mul, List.map_cons, List.sum_cons]
            rw [hfl]
            refine congrArg (fun μ => MvPolynomial.monomial μ (1 : F)) ?_
            ext w
            have hsum_single : ∀ (ws : List (Fin (2 * n))), ws.Nodup →
                (ws.map fun z => Finsupp.single z (rem z)).sum w = if w ∈ ws then rem w else 0 := by
              intro ws hnd
              induction ws with
              | nil => simp
              | cons z zs ihz =>
                  rw [List.nodup_cons] at hnd
                  rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ihz hnd.2,
                    Finsupp.single_apply]
                  by_cases hwz : w = z
                  · subst hwz; simp [hnd.1]
                  · have hzw : z ≠ w := Ne.symm hwz
                    simp [hwz, hzw]
            rw [hsum_single (List.finRange (2 * n)) (List.nodup_finRange _)]
            simp [List.mem_finRange]
          have hrem_len : remVars.length = rem.sum (fun _ e => e) := by
            dsimp only [remVars]
            rw [List.length_flatMap]
            have hsum_eq : ∀ (ws : List (Fin (2 * n))), ws.Nodup →
                (ws.map fun w => (List.replicate (rem w) w).length).sum =
                  ∑ w ∈ ws.toFinset, rem w := by
              intro ws hnd
              induction ws with
              | nil => simp
              | cons w ws ihw =>
                  rw [List.nodup_cons] at hnd
                  rw [List.map_cons, List.sum_cons, List.length_replicate, ihw hnd.2,
                    List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
            rw [hsum_eq _ (List.nodup_finRange _)]
            have hfin : (List.finRange (2 * n)).toFinset = Finset.univ := by
              ext w; simp
            rw [hfin, Finsupp.sum]
            exact (Finset.sum_subset (Finset.subset_univ _) (fun w _ hw =>
              Finsupp.notMem_support_iff.mp hw)).symm
          have hrem_deg : rem.sum (fun _ e => e) + 2 = k := by
            have h1 : (rem + Finsupp.single u 2).sum (fun _ e => e) =
                rem.sum (fun _ e => e) + 2 := by
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
            rw [hrem_add, hk] at h1
            exact h1.symm
          -- Emit `boolStep u` (`polySize ≤ 2`), multiply by `remVars`, subtract from `idx0`.
          let steps1 := steps0 ++ [.boolStep u]
          have hbool_sz : polySize (MvPolynomial.X u ^ 2 - MvPolynomial.X u :
              MvPolynomial (Fin (2 * n)) F) ≤ 3 := by
            rw [sub_eq_add_neg]
            refine le_trans (polySize_add_le _ _) ?_
            have hsq : polySize (MvPolynomial.X u ^ 2 : MvPolynomial (Fin (2 * n)) F) ≤ 1 := by
              rw [sq]; exact le_trans (polySize_mul_le _ _)
                (by have := polySize_X_le (R := F) u; nlinarith)
            have hneg : polySize (-MvPolynomial.X u : MvPolynomial (Fin (2 * n)) F) ≤ 1 := by
              rw [polySize_neg]; exact polySize_X_le u
            omega
          have hs1_lines : pcLines ax steps1 =
              pcLines ax steps0 ++ [MvPolynomial.X u ^ 2 - MvPolynomial.X u] := by
            dsimp only [pcLines, steps1]; rw [pcLinesAux_append]; simp [pcLinesAux, pcEvalStep]
          have hall1 : ∀ q ∈ pcLines ax steps1, polySize q ≤ 3 := by
            intro q hq
            rw [hs1_lines, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq0 | rfl
            · exact hall0 q hq0
            · exact hbool_sz
          have hval1 : (pcLines ax steps1).getD steps0.length 0 =
              MvPolynomial.X u ^ 2 - MvPolynomial.X u := by
            rw [hs1_lines, ← hpcLen steps0, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          obtain ⟨steps2, mulIdx, hlen2, hpres2, hmul_lt, hmul_val, hall2⟩ :=
            emitMulVarsChain_size ax remVars steps1 steps0.length
              (MvPolynomial.X u ^ 2 - MvPolynomial.X u) 3 (by simp [steps1]) hval1 hbool_sz hall1
          rw [hrem_prod] at hmul_val
          let μ' : Fin (2 * n) →₀ Nat := rem + Finsupp.single u 1
          have hprod_eq : MvPolynomial.monomial rem (1 : F) *
              (MvPolynomial.X u ^ 2 - MvPolynomial.X u) =
              MvPolynomial.monomial μ (1 : F) - MvPolynomial.monomial μ' (1 : F) := by
            rw [mul_sub, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.monomial_mul_monomial,
              one_mul, ← Finsupp.single_add, show (1 : Nat) + 1 = 2 by rfl, hrem_add]
          let steps3 := steps2 ++ [.lincomb 1 idx0 (-1) mulIdx]
          have hidx0_val2 : (pcLines ax steps2).getD idx0 0 = MvPolynomial.monomial μ (1 : F) := by
            rw [hpres2 idx0 (by simp [steps1]; omega), hs1_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hidx0),
              ← List.getD_eq_getElem?_getD, hval0]
          have hstep3_val : pcEvalStep ax (pcLines ax steps2) (.lincomb 1 idx0 (-1) mulIdx) =
              MvPolynomial.monomial μ' (1 : F) := by
            dsimp only [pcEvalStep]
            rw [hidx0_val2, hmul_val, one_smul, neg_smul, one_smul, hprod_eq]
            ring
          have hs3_lines : pcLines ax steps3 =
              pcLines ax steps2 ++ [MvPolynomial.monomial μ' (1 : F)] := by
            dsimp only [pcLines, steps3]
            rw [pcLinesAux_append]
            dsimp only [pcLinesAux]
            change pcLines ax steps2 ++ [pcEvalStep ax (pcLines ax steps2) _] = _
            rw [hstep3_val]
            rfl
          have hall3 : ∀ q ∈ pcLines ax steps3, polySize q ≤ 3 := by
            intro q hq
            rw [hs3_lines, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq2 | rfl
            · exact hall2 q hq2
            · exact hmono_sz μ'
          have hμ'_deg : μ'.sum (fun _ e => e) = k - 1 := by
            dsimp only [μ']
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
            omega
          have hclamp_eq : clampMono μ' = clampMono μ := by
            ext w
            rw [← hrem_add]
            simp only [μ', clampMono_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
          have hval3 : (pcLines ax steps3).getD steps2.length 0 = MvPolynomial.monomial μ' (1 : F) := by
            rw [hs3_lines, ← hpcLen steps2, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          obtain ⟨stepsF, outIdx, hgeF, hlenF, hpresF, hout_lt, hout_val, hallF⟩ :=
            ih (k - 1) (by omega) μ' steps3 steps2.length hμ'_deg (by simp [steps3]) hval3 hall3
          rw [hclamp_eq] at hout_val
          refine ⟨stepsF, outIdx, ?_, ?_, ?_, hout_lt, hout_val, hallF⟩
          · have hlen3 : steps3.length = steps0.length + remVars.length + 2 := by
              dsimp only [steps3, steps1]
              rw [List.length_append, List.length_singleton, hlen2, List.length_append,
                List.length_singleton]
              omega
            omega
          · have hlen3 : steps3.length = steps0.length + remVars.length + 2 := by
              dsimp only [steps3, steps1]
              rw [List.length_append, List.length_singleton, hlen2, List.length_append,
                List.length_singleton]
              omega
            have hquad : (k - 1) * (k - 1 + 2) + (remVars.length + 2) ≤ k * (k + 2) := by
              have hle : remVars.length + 2 = k := by omega
              rw [hle]
              have hk2 : 2 ≤ k := by omega
              rcases Nat.exists_eq_add_of_le hk2 with ⟨t, rfl⟩
              have hs1 : 2 + t - 1 = t + 1 := by omega
              have h1 : (2 + t - 1) * (2 + t - 1 + 2) + (2 + t) =
                  (t + 1) * (t + 3) + (t + 2) := by rw [hs1]; ring
              have h2 : (2 + t) * (2 + t + 2) = (t + 2) * (t + 4) := by ring
              have h3 : (t + 1) * (t + 3) + (t + 2) ≤ (t + 2) * (t + 4) := by nlinarith
              omega
            omega
          · intro i hi
            have hi2 : i < steps2.length := by rw [hlen2]; simp [steps1]; omega
            rw [hpresF i (by simp [steps3]; omega), hs3_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hi2),
              ← List.getD_eq_getElem?_getD, hpres2 i (by simp [steps1]; omega), hs1_lines,
              List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpcLen]; exact hi),
              ← List.getD_eq_getElem?_getD]
  -- Now compile the single `DAGResStep` `s`.
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.isValid] at hval
      have hc_mem : c ∈ cnf := of_decide_eq_true hval
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc_mem
      have hax_j : ax.getD j 0 = MvPolynomial.monomial (pcrClauseMono c) (1 : F) := by
        dsimp only [ax, pcrAxioms]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
          List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
          hcj, pcrClausePoly_eq_monomial]
      let steps1 := st.1 ++ [.axiomStep j]
      have hs1_lines : pcLines ax steps1 =
          pcLines ax st.1 ++ [MvPolynomial.monomial (pcrClauseMono c) (1 : F)] := by
        dsimp only [pcLines, steps1]; rw [pcLinesAux_append]; simp only [pcLinesAux, pcEvalStep, hax_j]
      have hall1 : ∀ q ∈ pcLines ax steps1, polySize q ≤ 3 := by
        intro q hq
        rw [hs1_lines, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq0 | rfl
        · exact hsz q hq0
        · exact hmono_sz _
      have hval1 : (pcLines ax steps1).getD st.1.length 0 =
          MvPolynomial.monomial (pcrClauseMono c) (1 : F) := by
        rw [hs1_lines, ← hpcLen st.1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hdeg : (pcrClauseMono c).sum (fun _ e => e) = c.length := monoDeg_pcrClauseMono c
      obtain ⟨stepsF, outIdx, hgeF, hlenF, hpresF, hout_lt, hout_val, hallF⟩ :=
        hreduce c.length (pcrClauseMono c) steps1 st.1.length hdeg (by simp [steps1]) hval1 hall1
      rw [PNP.CEIResWidthToPCDegreeAndAutom.clampMono_pcrClauseMono c,
        ← pcrClausePoly_eq_monomial] at hout_val
      have h1_len : steps1.length = st.1.length + 1 := by simp [steps1]
      refine ⟨stepsF, outIdx, by omega, ?_, hout_lt, ?_, hout_val, hallF⟩
      · have hcm : c.length ≤ cnfMaxLen cnf := length_le_cnfMaxLen hc_mem
        have hq : 1 + c.length * (c.length + 2) ≤
            (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) := by nlinarith
        omega
      · intro i hi
        rw [hpresF i (by omega), hs1_lines, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hpcLen]; exact hi), ← List.getD_eq_getElem?_getD]
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hval
      obtain ⟨c₀, hget⟩ : ∃ c₀, prevClauses[idx]? = some c₀ := by
        cases h : prevClauses[idx]? with
        | none => simp [h] at hval
        | some c₀ => exact ⟨c₀, rfl⟩
      simp only [hget] at hval
      have ⟨hidx_lt, _⟩ := List.getElem?_eq_some_iff.mp hget
      have hgetD : prevClauses.getD idx [] = c₀ := by
        rw [List.getD_eq_getElem?_getD, hget]; rfl
      have hsub : ∀ l ∈ dedupLits (prevClauses.getD idx []), l ∈ dedupLits c := by
        intro l hl
        have h1 : l ∈ c₀ := hgetD ▸ mem_dedupLits.mp hl
        have h2 := List.all_eq_true.mp hval l h1
        exact mem_dedupLits.mpr (of_decide_eq_true h2)
      let diff := (dedupLits c).filter fun l => !memBool l (dedupLits (prevClauses.getD idx []))
      have hmul := PNP.CEIResWidthToPCDegreeAndAutom.pcrClausePoly_subset_mul (F := F)
        (nodup_dedupLits (prevClauses.getD idx [])) (nodup_dedupLits c) hsub
      obtain ⟨hp_lt, hp_val⟩ := hprev idx hidx_lt
      obtain ⟨stepsF, outIdx, hlenF, hpresF, hout_lt, hout_val, hallF⟩ :=
        emitMulVarsChain_size ax (diff.map pcrLitVar) st.1 (st.2.getD idx 0)
          (pcrClausePoly F (dedupLits (prevClauses.getD idx []))) 3 hp_lt hp_val
          (hclause_sz _) hsz
      rw [hmul] at hout_val
      refine ⟨stepsF, outIdx, by omega, ?_, hout_lt, hpresF, hout_val, hallF⟩
      · have hd_le : (diff.map pcrLitVar).length ≤ 2 * n := by
          rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (clauseWidth_le_two_mul c)
        have hq : 2 * n ≤ (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) := by
          nlinarith
        omega
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hval
      obtain ⟨cL0, cR0, hL_opt, hR_opt⟩ :
          ∃ cL0 cR0, prevClauses[iL]? = some cL0 ∧ prevClauses[iR]? = some cR0 := by
        cases hL : prevClauses[iL]? with
        | none => simp [hL] at hval
        | some cL0 =>
            cases hR : prevClauses[iR]? with
            | none => simp [hL, hR] at hval
            | some cR0 => exact ⟨cL0, cR0, rfl, rfl⟩
      simp only [hL_opt, hR_opt, Bool.and_eq_true] at hval
      have ⟨hiL, _⟩ := List.getElem?_eq_some_iff.mp hL_opt
      have ⟨hiR, _⟩ := List.getElem?_eq_some_iff.mp hR_opt
      let cL := prevClauses.getD iL []
      let cR := prevClauses.getD iR []
      have hcL_eq : cL = cL0 := by dsimp only [cL]; rw [List.getD_eq_getElem?_getD, hL_opt]; rfl
      have hcR_eq : cR = cR0 := by dsimp only [cR]; rw [List.getD_eq_getElem?_getD, hR_opt]; rfl
      let dL := dedupLits cL
      let dR := dedupLits cR
      let dC := dedupLits c
      have hallL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c := by
        intro l hl
        have h := List.all_eq_true.mp hval.1.2 l (hcL_eq ▸ hl)
        rw [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact Or.inl (of_decide_eq_true h1)
        · exact Or.inr (of_decide_eq_true h2)
      have hallR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c := by
        intro l hl
        have h := List.all_eq_true.mp hval.2 l (hcR_eq ▸ hl)
        rw [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact Or.inl (of_decide_eq_true h1)
        · exact Or.inr (of_decide_eq_true h2)
      obtain ⟨hL_lt, hL_val⟩ := hprev iL hiL
      obtain ⟨hR_lt, hR_val⟩ := hprev iR hiR
      have hdC_le : dC.length ≤ 2 * n := clauseWidth_le_two_mul c
      by_cases hposC : (⟨v, true⟩ : Lit n) ∈ dC
      · have hsubL : ∀ l ∈ dL, l ∈ dC := fun l hl => by
          rcases hallL l (mem_dedupLits.mp hl) with rfl | hc'
          · exact hposC
          · exact mem_dedupLits.mpr hc'
        let diff := dC.filter fun l => !memBool l dL
        have hmul := PNP.CEIResWidthToPCDegreeAndAutom.pcrClausePoly_subset_mul (F := F)
          (nodup_dedupLits cL) (nodup_dedupLits c) hsubL
        obtain ⟨stepsF, outIdx, hlenF, hpresF, hout_lt, hout_val, hallF⟩ :=
          emitMulVarsChain_size ax (diff.map pcrLitVar) st.1 (st.2.getD iL 0)
            (pcrClausePoly F dL) 3 hL_lt hL_val (hclause_sz _) hsz
        rw [hmul] at hout_val
        refine ⟨stepsF, outIdx, by omega, ?_, hout_lt, hpresF, hout_val, hallF⟩
        · have hd_le : (diff.map pcrLitVar).length ≤ 2 * n := by
            rw [List.length_map]; exact le_trans (List.length_filter_le _ _) hdC_le
          have hq : 2 * n ≤ (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) := by
            nlinarith
          omega
      · by_cases hnegC : (⟨v, false⟩ : Lit n) ∈ dC
        · have hsubR : ∀ l ∈ dR, l ∈ dC := fun l hl => by
            rcases hallR l (mem_dedupLits.mp hl) with rfl | hc'
            · exact hnegC
            · exact mem_dedupLits.mpr hc'
          let diff := dC.filter fun l => !memBool l dR
          have hmul := PNP.CEIResWidthToPCDegreeAndAutom.pcrClausePoly_subset_mul (F := F)
            (nodup_dedupLits cR) (nodup_dedupLits c) hsubR
          obtain ⟨stepsF, outIdx, hlenF, hpresF, hout_lt, hout_val, hallF⟩ :=
            emitMulVarsChain_size ax (diff.map pcrLitVar) st.1 (st.2.getD iR 0)
              (pcrClausePoly F dR) 3 hR_lt hR_val (hclause_sz _) hsz
          rw [hmul] at hout_val
          refine ⟨stepsF, outIdx, by omega, ?_, hout_lt, hpresF, hout_val, hallF⟩
          · have hd_le : (diff.map pcrLitVar).length ≤ 2 * n := by
              rw [List.length_map]; exact le_trans (List.length_filter_le _ _) hdC_le
            have hq : 2 * n ≤ (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) := by
              nlinarith
            omega
        · let targetL : Clause n := ⟨v, true⟩ :: dC
          let targetR : Clause n := ⟨v, false⟩ :: dC
          have hndL : targetL.Nodup := List.nodup_cons.mpr ⟨hposC, nodup_dedupLits c⟩
          have hndR : targetR.Nodup := List.nodup_cons.mpr ⟨hnegC, nodup_dedupLits c⟩
          have hsubL : ∀ l ∈ dL, l ∈ targetL := fun l hl => by
            rcases hallL l (mem_dedupLits.mp hl) with rfl | hc'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr hc')
          have hsubR : ∀ l ∈ dR, l ∈ targetR := fun l hl => by
            rcases hallR l (mem_dedupLits.mp hl) with rfl | hc'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr hc')
          let diffL := targetL.filter fun l => !memBool l dL
          let diffR := targetR.filter fun l => !memBool l dR
          have hmulL := PNP.CEIResWidthToPCDegreeAndAutom.pcrClausePoly_subset_mul (F := F)
            (nodup_dedupLits cL) hndL hsubL
          have hmulR := PNP.CEIResWidthToPCDegreeAndAutom.pcrClausePoly_subset_mul (F := F)
            (nodup_dedupLits cR) hndR hsubR
          obtain ⟨ss1, idxL1, hlen1, hpres1, hidxL1, hvalL1, hall1⟩ :=
            emitMulVarsChain_size ax (diffL.map pcrLitVar) st.1 (st.2.getD iL 0)
              (pcrClausePoly F dL) 3 hL_lt hL_val (hclause_sz _) hsz
          rw [hmulL] at hvalL1
          have hR_lt1 : st.2.getD iR 0 < ss1.length := by rw [hlen1]; omega
          have hR_val1 : (pcLines ax ss1).getD (st.2.getD iR 0) 0 = pcrClausePoly F dR := by
            rw [hpres1 _ hR_lt, hR_val]
          obtain ⟨ss2, idxR1, hlen2, hpres2, hidxR1, hvalR1, hall2⟩ :=
            emitMulVarsChain_size ax (diffR.map pcrLitVar) ss1 (st.2.getD iR 0)
              (pcrClausePoly F dR) 3 hR_lt1 hR_val1 (hclause_sz _) hall1
          rw [hmulR] at hvalR1
          have hax_twin : ax.getD (cnf.length + v.val) 0 = twinBoolAx F v := by
            dsimp only [ax, pcrAxioms]
            have hcl_len : (cnf.map (pcrClausePoly F)).length = cnf.length := List.length_map _
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl_len,
              Nat.add_sub_cancel_left, List.getElem?_map,
              List.getElem?_eq_getElem (by simp [v.isLt])]
            simp
          have htwin_sz : polySize (twinBoolAx F v) ≤ 3 := by
            dsimp only [twinBoolAx]
            rw [sub_eq_add_neg]
            refine le_trans (polySize_add_le _ _) ?_
            refine le_trans (Nat.add_le_add_right (polySize_add_le _ _) _) ?_
            have h1 := polySize_X_le (R := F) (pcrVar v true)
            have h2 := polySize_X_le (R := F) (pcrVar v false)
            have h3 : polySize (-1 : MvPolynomial (Fin (2 * n)) F) ≤ 1 := by
              rw [polySize_neg]; simpa only [map_one] using polySize_C_le (R := F) (n := 2 * n) (1 : F)
            omega
          let ss3 := ss2 ++ [.axiomStep (cnf.length + v.val)]
          have hs3_lines : pcLines ax ss3 = pcLines ax ss2 ++ [twinBoolAx F v] := by
            dsimp only [pcLines, ss3]; rw [pcLinesAux_append]
            simp only [pcLinesAux, pcEvalStep, hax_twin]
          have hall3 : ∀ q ∈ pcLines ax ss3, polySize q ≤ 3 := by
            intro q hq
            rw [hs3_lines, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq2 | rfl
            · exact hall2 q hq2
            · exact htwin_sz
          have hval3 : (pcLines ax ss3).getD ss2.length 0 = twinBoolAx F v := by
            rw [hs3_lines, ← hpcLen ss2, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          obtain ⟨ss4, idxT1, hlen4, hpres4, hidxT1, hvalT1, hall4⟩ :=
            emitMulVarsChain_size ax (dC.map pcrLitVar) ss3 ss2.length (twinBoolAx F v) 3
              (by simp [ss3]) hval3 htwin_sz hall3
          have hdC_prod :
              ((dC.map pcrLitVar).map
                (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) F)).prod =
                pcrClausePoly F dC := by
            dsimp only [pcrClausePoly, pcrLitVar]
            rw [List.map_map]; rfl
          rw [hdC_prod] at hvalT1
          have hgetL : (pcLines ax ss4).getD idxL1 0 = pcrClausePoly F targetL := by
            rw [hpres4 idxL1 (by simp [ss3]; rw [hlen2]; omega), hs3_lines,
              List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen, hlen2]; omega),
              ← List.getD_eq_getElem?_getD, hpres2 idxL1 hidxL1, hvalL1]
          have hgetR : (pcLines ax ss4).getD idxR1 0 = pcrClausePoly F targetR := by
            rw [hpres4 idxR1 (by simp [ss3]; omega), hs3_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hidxR1),
              ← List.getD_eq_getElem?_getD, hvalR1]
          let ss5 := ss4 ++ [.lincomb 1 idxL1 1 idxR1]
          have hsum_val : pcEvalStep ax (pcLines ax ss4) (.lincomb 1 idxL1 1 idxR1) =
              pcrClausePoly F targetL + pcrClausePoly F targetR := by
            dsimp only [pcEvalStep]; rw [hgetL, hgetR, one_smul, one_smul]
          have hs5_lines : pcLines ax ss5 =
              pcLines ax ss4 ++ [pcrClausePoly F targetL + pcrClausePoly F targetR] := by
            dsimp only [pcLines, ss5]
            rw [pcLinesAux_append]
            dsimp only [pcLinesAux]
            change pcLines ax ss4 ++ [pcEvalStep ax (pcLines ax ss4) _] = _
            rw [hsum_val]
            rfl
          have hsum_sz : polySize (pcrClausePoly F targetL + pcrClausePoly F targetR) ≤ 3 := by
            refine le_trans (polySize_add_le _ _) ?_
            have h1 : polySize (pcrClausePoly F targetL) ≤ 1 := by
              rw [pcrClausePoly_eq_monomial]; dsimp only [polySize]
              rw [MvPolynomial.support_monomial]; simp
            have h2 : polySize (pcrClausePoly F targetR) ≤ 1 := by
              rw [pcrClausePoly_eq_monomial]; dsimp only [polySize]
              rw [MvPolynomial.support_monomial]; simp
            omega
          let ss6 := ss5 ++ [.lincomb 1 ss4.length (-1) idxT1]
          have hfin_val : pcEvalStep ax (pcLines ax ss5) (.lincomb 1 ss4.length (-1) idxT1) =
              pcrClausePoly F dC := by
            dsimp only [pcEvalStep]
            have hg1 : (pcLines ax ss5).getD ss4.length 0 =
                pcrClausePoly F targetL + pcrClausePoly F targetR := by
              rw [hs5_lines, ← hpcLen ss4, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            have hg2 : (pcLines ax ss5).getD idxT1 0 = pcrClausePoly F dC * twinBoolAx F v := by
              rw [hs5_lines, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hpcLen]; exact hidxT1),
                ← List.getD_eq_getElem?_getD, hvalT1]
            rw [hg1, hg2, one_smul, neg_smul, one_smul]
            simp only [targetL, targetR, pcrClausePoly, List.map_cons, List.prod_cons, Bool.not_true,
              Bool.not_false, twinBoolAx]
            ring
          have hs6_lines : pcLines ax ss6 = pcLines ax ss5 ++ [pcrClausePoly F dC] := by
            dsimp only [pcLines, ss6]
            rw [pcLinesAux_append]
            dsimp only [pcLinesAux]
            change pcLines ax ss5 ++ [pcEvalStep ax (pcLines ax ss5) _] = _
            rw [hfin_val]
            rfl
          refine ⟨ss6, ss5.length, ?_, ?_, by simp [ss6], ?_, ?_, ?_⟩
          · dsimp only [ss6, ss5, ss3]
            rw [List.length_append, List.length_singleton, List.length_append,
              List.length_singleton, hlen4, List.length_append, List.length_singleton,
              hlen2, hlen1]
            omega
          · have hdL_le : (diffL.map pcrLitVar).length ≤ 2 * n + 1 := by
              rw [List.length_map]
              exact le_trans (List.length_filter_le _ _) (by simp [targetL]; omega)
            have hdR_le : (diffR.map pcrLitVar).length ≤ 2 * n + 1 := by
              rw [List.length_map]
              exact le_trans (List.length_filter_le _ _) (by simp [targetR]; omega)
            have hdC_m : (dC.map pcrLitVar).length ≤ 2 * n := by
              rw [List.length_map]; exact hdC_le
            have htot : ss6.length = st.1.length + (diffL.map pcrLitVar).length +
                (diffR.map pcrLitVar).length + 1 + (dC.map pcrLitVar).length + 2 := by
              dsimp only [ss6, ss5, ss3]
              rw [List.length_append, List.length_singleton, List.length_append,
                List.length_singleton, hlen4, List.length_append, List.length_singleton,
                hlen2, hlen1]
              try omega
            have hq : 6 * n + 5 ≤
                (cnfMaxLen cnf + 2 * n + 6) * (cnfMaxLen cnf + 2 * n + 6) := by nlinarith
            omega
          · intro i hi
            have hi1 : i < ss1.length := by rw [hlen1]; omega
            have hi2 : i < ss2.length := by rw [hlen2]; omega
            have hi3 : i < ss3.length := by simp [ss3]; omega
            have hi4 : i < ss4.length := by rw [hlen4]; omega
            have hi5 : i < ss5.length := by simp [ss5]; omega
            rw [hs6_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hi5), ← List.getD_eq_getElem?_getD,
              hs5_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hi4), ← List.getD_eq_getElem?_getD,
              hpres4 i hi3, hs3_lines, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hpcLen]; exact hi2), ← List.getD_eq_getElem?_getD,
              hpres2 i hi1, hpres1 i hi]
          · rw [hs6_lines, ← hpcLen ss5, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · intro q hq
            rw [hs6_lines, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq5 | rfl
            · rw [hs5_lines, List.mem_append, List.mem_singleton] at hq5
              rcases hq5 with hq4 | rfl
              · exact hall4 q hq4
              · exact hsum_sz
            · exact hclause_sz dC

/-- **Constructive Polynomial-Size Simulation `DAGRes → PCR_F` (`pcr_p_simulates_dagRes`):**
Over every `[Field F]`, `PCR_F` polynomially simulates `DAGRes` (`PSimulates (pcrCNFSystem F)
dagResSystem`). -/
theorem pcr_p_simulates_dagRes (F : Type) [Field F] :
    PSimulates (pcrCNFSystem F) dagResSystem := by
  refine ⟨28, 3, fun {n cnf} π => ?_⟩
  change DAGResProof cnf at π
  let ax := pcrAxioms F cnf
  let M := cnfMaxLen cnf + 2 * n + 6
  have hpcLen : ∀ (ss : List (PCStep F (2 * n))), (pcLines ax ss).length = ss.length := by
    intro ss
    dsimp only [pcLines]
    have haux : ∀ (acc : List (MvPolynomial (Fin (2 * n)) F)) (xs : List (PCStep F (2 * n))),
        (pcLinesAux ax acc xs).length = acc.length + xs.length := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp [pcLinesAux]
      | cons a as iha =>
          dsimp only [pcLinesAux]; rw [iha, List.length_append, List.length_singleton,
            List.length_cons]; omega
    simpa using haux [] ss
  have hcompile : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n))
      (st : List (PCStep F (2 * n)) × List Nat),
      dagStepsValid cnf prev ss = true →
      st.2.length = prev.length →
      (∀ i < prev.length,
        st.2.getD i 0 < st.1.length ∧
        (pcLines ax st.1).getD (st.2.getD i 0) 0 = pcrClausePoly F (dedupLits (prev.getD i []))) →
      (∀ q ∈ pcLines ax st.1, polySize q ≤ 3) →
      ∃ stF : List (PCStep F (2 * n)) × List Nat,
        stF.1.length ≤ st.1.length + ss.length * (M * M) ∧
        stF.2.length = (prev ++ ss.map DAGResStep.clause).length ∧
        (∀ i < (prev ++ ss.map DAGResStep.clause).length,
          stF.2.getD i 0 < stF.1.length ∧
          (pcLines ax stF.1).getD (stF.2.getD i 0) 0 =
            pcrClausePoly F (dedupLits ((prev ++ ss.map DAGResStep.clause).getD i []))) ∧
        (∀ q ∈ pcLines ax stF.1, polySize q ≤ 3) := by
    intro ss
    induction ss with
    | nil =>
        intro prev st _ hlen hprev hsz
        exact ⟨st, by simp, by simpa using hlen, by simpa using hprev, hsz⟩
    | cons s rest ih =>
        intro prev st hval hlen hprev hsz
        dsimp only [dagStepsValid] at hval
        rw [Bool.and_eq_true] at hval
        obtain ⟨steps1, outIdx, hge1, hlen1, hout_lt, hpres1, hout_val, hsz1⟩ :=
          pcr_polySize_le_three_of_dagRes_step cnf prev st s hval.1 hlen hprev hsz
        let st1 : List (PCStep F (2 * n)) × List Nat := (steps1, st.2 ++ [outIdx])
        have hlen_st1 : st1.2.length = (prev ++ [s.clause]).length := by
          simp [st1, hlen]
        have hprev1 : ∀ i < (prev ++ [s.clause]).length,
            st1.2.getD i 0 < st1.1.length ∧
            (pcLines ax st1.1).getD (st1.2.getD i 0) 0 =
              pcrClausePoly F (dedupLits ((prev ++ [s.clause]).getD i [])) := by
          have hgetL : ∀ {α : Type} (d : α) (xs ys : List α) {k : Nat}, k < xs.length →
              (xs ++ ys).getD k d = xs.getD k d := by
            intro α d xs ys k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
              ← List.getD_eq_getElem?_getD]
          have hgetR : ∀ {α : Type} (d : α) (xs : List α) (x : α),
              (xs ++ [x]).getD xs.length d = x := by
            intro α d xs x
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < prev.length
          · have hi2 : i < st.2.length := by omega
            have h1 := hprev i hilt
            dsimp only [st1]
            rw [hgetL 0 st.2 [outIdx] hi2, hgetL [] prev [s.clause] hilt]
            exact ⟨lt_of_lt_of_le h1.1 hge1, by rw [hpres1 _ h1.1, h1.2]⟩
          · have heq : i = prev.length := by omega
            subst heq
            dsimp only [st1]
            rw [← hlen, hgetR 0 st.2 outIdx, hlen, hgetR [] prev s.clause]
            exact ⟨hout_lt, hout_val⟩
        obtain ⟨stF, hlenF, hidxF, hprevF, hszF⟩ :=
          ih (prev ++ [s.clause]) st1 hval.2 hlen_st1 hprev1 hsz1
        have hcat : prev ++ [s.clause] ++ rest.map DAGResStep.clause =
            prev ++ (s :: rest).map DAGResStep.clause := by
          simp [List.append_assoc]
        rw [hcat] at hidxF hprevF
        refine ⟨stF, ?_, hidxF, hprevF, hszF⟩
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        have : st1.1.length ≤ st.1.length + M * M := hlen1
        omega
  obtain ⟨stF, hlenF, _, hprevF, hszF⟩ :=
    hcompile π.steps [] ([], []) π.valid rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastPos := π.steps.length - 1
  have hlast_lt : lastPos < ([] ++ π.steps.map DAGResStep.clause).length := by
    simp [lastPos]; omega
  obtain ⟨_, hval_last⟩ := hprevF lastPos hlast_lt
  have hlast_clause : ([] ++ π.steps.map DAGResStep.clause).getD lastPos [] = [] := by
    rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by dsimp only [lastPos]; omega)]
    have hgl : π.steps[lastPos]'(by dsimp only [lastPos]; omega) = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    rw [hgl]; simp [π.last_nil]
  rw [hlast_clause] at hval_last
  have hval1 : (pcLines ax stF.1).getD (stF.2.getD lastPos 0) 0 = 1 := by
    simpa [dedupLits, pcrClausePoly] using hval_last
  let finalSteps := stF.1 ++ [.lincomb 1 (stF.2.getD lastPos 0) 0 0]
  have hfin_lines : pcLines ax finalSteps = pcLines ax stF.1 ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, one_smul]
    change pcLinesAux ax [] stF.1 ++ [(pcLines ax stF.1).getD (stF.2.getD lastPos 0) 0] = _
    rw [hval1]
  have hlast_one : (pcLines ax finalSteps).getLast? = some 1 := by
    rw [hfin_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
  change (⟨finalSteps, hlast_one⟩ : PCRProof F cnf).size ≤
    28 * (π.size + cnfSize cnf + n + 2) ^ 3
  dsimp only [PCProof.size]
  have hsum_le : ∀ (ls : List (MvPolynomial (Fin (2 * n)) F)),
      (∀ q ∈ ls, polySize q ≤ 3) → (ls.map polySize).sum ≤ 3 * ls.length := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hls q List.mem_cons_self
        have h2 := ih (fun q' hq' => hls q' (List.mem_cons_of_mem q hq'))
        omega
  have hall_fin : ∀ q ∈ pcLines ax finalSteps, polySize q ≤ 3 := by
    intro q hq
    rw [hfin_lines, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq0 | rfl
    · exact hszF q hq0
    · exact le_trans (by simpa only [map_one] using polySize_C_le (R := F) (n := 2 * n) (1 : F))
        (by decide)
  have hsz_bd := hsum_le (pcLines ax finalSteps) hall_fin
  rw [hpcLen finalSteps] at hsz_bd
  have hcm_le_cs : cnfMaxLen cnf ≤ cnfSize cnf := by
    apply cnfMaxLen_le_of_all
    intro c hc
    have hlt := PNP.BussFregePHP.length_lt_cnfSize hc
    omega
  let Z := π.size + cnfSize cnf + n + 2
  have hM_le : M ≤ 3 * Z := by dsimp only [M, Z]; omega
  have hpi_le : π.steps.length ≤ Z := by dsimp only [DAGResProof.size, Z]; omega
  have hlen_fin : finalSteps.length ≤ π.steps.length * (M * M) + 1 := by
    dsimp only [finalSteps]
    rw [List.length_append, List.length_singleton]
    have : stF.1.length ≤ π.steps.length * (M * M) := by simpa using hlenF
    omega
  have hmul : π.steps.length * (M * M) ≤ 9 * Z ^ 3 := by
    have hMM : M * M ≤ (3 * Z) * (3 * Z) := Nat.mul_le_mul hM_le hM_le
    calc π.steps.length * (M * M)
        ≤ Z * ((3 * Z) * (3 * Z)) := Nat.mul_le_mul hpi_le hMM
      _ = 9 * Z ^ 3 := by ring
  have hZ1 : 1 ≤ Z ^ 3 := Nat.one_le_pow 3 Z (by dsimp only [Z]; omega)
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
  have hZ8 : 8 ≤ Z ^ 3 := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ Z ^ 3 := Nat.pow_le_pow_left hZ2 3
  change ((pcLines ax finalSteps).map polySize).sum + 1 ≤ 28 * Z ^ 3
  omega

/-- **Complete All-Field Algebraic & Resolution `p`-Simulation Lattice
(`algebraic_strict_hierarchy_and_res_incomp`):**
Over every `[Field F]`:
1. `AlgNS_F ⊊_p PC_F ⊊_p PCR_F` (strict 3-level algebraic hierarchy),
2. `DAGRes ⊊_p PCR_F` (strict domination of Resolution by `PCR_F`),
3. `PIncomparable (pcCNFSystem F) dagResSystem` (`PC_F ⋈_p DAGRes`). -/
theorem algebraic_strict_hierarchy_and_res_incomp (F : Type) [Field F] :
    (PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F)) ∧
    (PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
      ¬ PSimulates (pcCNFSystem F) (pcrCNFSystem F)) ∧
    (PSimulates (pcrCNFSystem F) dagResSystem ∧
      ¬ PSimulates dagResSystem (pcrCNFSystem F)) ∧
    PIncomparable (pcCNFSystem F) dagResSystem := by
  have hns := algNS_strictly_p_dominated_by_pc_all_fields F
  have hpm := dagRes_cannot_p_simulate_algebraic_via_pm F
  exact ⟨⟨hns.1, hns.2.2.2.1⟩,
    ⟨pcr_p_simulates_pc F, pc_cannot_p_simulate_pcr F⟩,
    ⟨pcr_p_simulates_dagRes F, hpm.2.2.2⟩,
    ⟨pc_cannot_p_simulate_dagRes F, hpm.2.2.1⟩⟩

end PCRVsPCSeparation

/-! ## Section 2: FLMNV XOR-Lifting Degree-to-Size Engine (`flmnv_xorSubst_pcr_size_lb`) -/

section XORDegreeToSizeLifting

/-- Restriction on the `2 * n` variables of `xorSubstCNF F₀`: for each original variable `v : Fin n`,
`ρ.1 v : Bool` selects which XOR side to fix (`false` fixes `xorL v`, `true` fixes `xorR v`), and
`ρ.2 v : Bool` selects the Boolean constant assigned to that fixed coordinate. -/
abbrev XorRestriction (n : Nat) : Type := (Fin n → Bool) × (Fin n → Bool)

/-- Variable map implementing `ρ : XorRestriction n` on `PCR` twin variables `Fin (2 * (2 * n))`
into `MvPolynomial (Fin (2 * n)) R`: the fixed side maps to `0`/`1`, while the surviving side maps
to a single twin variable `X (pcrVar v b)` (flipped iff `ρ.2 v = true`). -/
noncomputable def xorPCRRestrictVar (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) (idx : Fin (2 * (2 * n))) : MvPolynomial (Fin (2 * n)) R :=
  let u := pcrUnvar idx
  let pol := pcrPol idx
  let v := xorPairOf u
  if xorSide u = ρ.1 v then
    MvPolynomial.C (if (pol == ρ.2 v) then 1 else 0)
  else
    MvPolynomial.X (pcrVar v (pol != ρ.2 v))

/-- Algebra homomorphism `MvPolynomial (Fin (2 * (2 * n))) R →ₐ[R] MvPolynomial (Fin (2 * n)) R`
induced by `xorPCRRestrictVar R ρ`. -/
noncomputable def xorPCRRestrictHom (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) :
    MvPolynomial (Fin (2 * (2 * n))) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.aeval (xorPCRRestrictVar R ρ)

/-- Survival predicate for a single `PCR` twin variable `idx` under `ρ : XorRestriction n`:
returns `false` iff `ρ` fixes `idx` to `0`. -/
def xorPCRVarSurvives {n : Nat} (idx : Fin (2 * (2 * n))) (ρ : XorRestriction n) : Bool :=
  let u := pcrUnvar idx
  let pol := pcrPol idx
  let v := xorPairOf u
  !((xorSide u == ρ.1 v) && (pol != ρ.2 v))

/-- Whenever `xorPCRVarSurvives idx ρ = false`, `xorPCRRestrictHom R ρ (X idx) = 0`. -/
theorem xorPCRRestrictHom_X_eq_zero_of_not_survives {R : Type} [CommRing R] {n : Nat}
    {idx : Fin (2 * (2 * n))} {ρ : XorRestriction n}
    (hkill : xorPCRVarSurvives idx ρ = false) :
    xorPCRRestrictHom R ρ (MvPolynomial.X idx) = 0 := by
  dsimp only [xorPCRVarSurvives] at hkill
  rw [Bool.not_eq_false', Bool.and_eq_true] at hkill
  have hs : xorSide (pcrUnvar idx) = ρ.1 (xorPairOf (pcrUnvar idx)) := by
    simpa [beq_iff_eq] using hkill.1
  have hp : (pcrPol idx == ρ.2 (xorPairOf (pcrUnvar idx))) = false := by
    simpa [bne] using hkill.2
  simp [xorPCRRestrictHom, xorPCRRestrictVar, hs, hp]

/-- Under `xorPCRRestrictHom R ρ`, every twin axiom `twinBoolAx R u` maps either to `0` or to
`twinBoolAx R (xorPairOf u)`. -/
theorem xorPCRRestrictHom_twinBoolAx (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) (u : Fin (2 * n)) :
    xorPCRRestrictHom R ρ (twinBoolAx R u) = 0 ∨
      xorPCRRestrictHom R ρ (twinBoolAx R u) = twinBoolAx R (xorPairOf u) := by
  dsimp only [twinBoolAx]
  simp only [map_sub, map_add, map_one, xorPCRRestrictHom, MvPolynomial.aeval_X,
    xorPCRRestrictVar, pcrUnvar_pcrVar, pcrPol_pcrVar]
  by_cases hs : xorSide u = ρ.1 (xorPairOf u)
  · left
    simp only [hs, ↓reduceIte]
    cases ρ.2 (xorPairOf u) <;> simp
  · right
    simp only [hs, ↓reduceIte]
    cases ρ.2 (xorPairOf u)
    · simp
    · simp; ring

/-- Under `xorPCRRestrictHom R ρ`, every Boolean axiom `X idx ^ 2 - X idx` maps either to `0` or
to a Boolean axiom `X idx' ^ 2 - X idx'`. -/
theorem xorPCRRestrictHom_boolAx (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) (idx : Fin (2 * (2 * n))) :
    xorPCRRestrictHom R ρ (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) = 0 ∨
      ∃ idx' : Fin (2 * n),
        xorPCRRestrictHom R ρ (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) =
          MvPolynomial.X idx' ^ 2 - MvPolynomial.X idx' := by
  simp only [map_sub, map_pow, xorPCRRestrictHom, MvPolynomial.aeval_X, xorPCRRestrictVar]
  by_cases hs : xorSide (pcrUnvar idx) = ρ.1 (xorPairOf (pcrUnvar idx))
  · left
    simp only [hs, ↓reduceIte]
    cases (pcrPol idx == ρ.2 (xorPairOf (pcrUnvar idx))) <;> simp
  · right
    simp only [hs, ↓reduceIte]
    exact ⟨pcrVar (xorPairOf (pcrUnvar idx)) (pcrPol idx != ρ.2 (xorPairOf (pcrUnvar idx))), rfl⟩

/-- Under `xorPCRRestrictHom R ρ`, every clause `d ∈ xorSubstClause c` maps to either `0` or
`pcrClausePoly R c`. -/
theorem xorPCRRestrictHom_pcrClausePoly_xorSubst (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) {c : Clause n} {d : Clause (2 * n)} (hd : d ∈ xorSubstClause c) :
    xorPCRRestrictHom R ρ (pcrClausePoly R d) = 0 ∨
      xorPCRRestrictHom R ρ (pcrClausePoly R d) = pcrClausePoly R c := by
  induction c generalizing d with
  | nil =>
      simp only [xorSubstClause, List.mem_singleton] at hd
      subst hd
      right; simp [pcrClausePoly]
  | cons l ls ih =>
      simp only [xorSubstClause, List.mem_append, List.mem_map] at hd
      rcases hd with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
      · rcases ih hd' with h0 | hEq
        · left
          simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul] at h0 ⊢
          rw [h0, mul_zero, mul_zero]
        · simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul, xorPCRRestrictHom,
            MvPolynomial.aeval_X, xorPCRRestrictVar, pcrUnvar_pcrVar, pcrPol_pcrVar,
            xorPairOf_xorL, xorPairOf_xorR, xorSide_xorL, xorSide_xorR, Bool.not_true] at hEq ⊢
          rw [hEq]
          cases hside : ρ.1 l.var <;> cases hval : ρ.2 l.var <;> cases hsign : l.sign <;> simp
      · rcases ih hd' with h0 | hEq
        · left
          simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul] at h0 ⊢
          rw [h0, mul_zero, mul_zero]
        · simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul, xorPCRRestrictHom,
            MvPolynomial.aeval_X, xorPCRRestrictVar, pcrUnvar_pcrVar, pcrPol_pcrVar,
            xorPairOf_xorL, xorPairOf_xorR, xorSide_xorL, xorSide_xorR, Bool.not_false,
            Bool.not_not] at hEq ⊢
          rw [hEq]
          cases hside : ρ.1 l.var <;> cases hval : ρ.2 l.var <;> cases hsign : l.sign <;> simp

/-- **XOR Restriction Extraction on `PCR` Proofs (`restrictXorPCRProof_exists`):**
For any `ρ : XorRestriction n` and any `π : PCRProof R (xorSubstCNF F₀)`, there exists a
`PCRProof R F₀` `π'` whose lines are all images under `xorPCRRestrictHom R ρ` of lines of `π`
(or `0` or `1`). -/
theorem restrictXorPCRProof_exists {R : Type} [CommRing R] {n : Nat}
    (F₀ : CNF n) (ρ : XorRestriction n) (π : PCRProof R (xorSubstCNF F₀)) :
    ∃ π' : PCRProof R F₀,
      ∀ q ∈ pcLines (pcrAxioms R F₀) π'.steps,
        q = 0 ∨ q = 1 ∨ ∃ p ∈ pcLines (pcrAxioms R (xorSubstCNF F₀)) π.steps,
          q = xorPCRRestrictHom R ρ p := by
  let xs := xorSubstCNF F₀
  let axX := pcrAxioms R xs
  let ax0 := pcrAxioms R F₀
  have hsim : ∀ (ss : List (PCStep R (2 * (2 * n))))
      (origAcc : List (MvPolynomial (Fin (2 * (2 * n))) R))
      (outAcc : List (MvPolynomial (Fin (2 * n)) R))
      (idxMap : List Nat),
      idxMap.length = origAcc.length →
      (∀ i < origAcc.length, idxMap.getD i 0 < outAcc.length ∧
        outAcc.getD (idxMap.getD i 0) 0 = xorPCRRestrictHom R ρ (origAcc.getD i 0)) →
      (∀ q ∈ outAcc, q = 0 ∨ ∃ p ∈ origAcc, q = xorPCRRestrictHom R ρ p) →
      ∃ out : List (PCStep R (2 * n)) × List Nat,
        let pOut := pcLinesAux ax0 outAcc out.1
        out.2.length = (pcLinesAux axX origAcc ss).length ∧
        (∀ i < (pcLinesAux axX origAcc ss).length,
          out.2.getD i 0 < pOut.length ∧
          pOut.getD (out.2.getD i 0) 0 =
            xorPCRRestrictHom R ρ ((pcLinesAux axX origAcc ss).getD i 0)) ∧
        (∀ q ∈ pOut, q = 0 ∨ ∃ p ∈ pcLinesAux axX origAcc ss, q = xorPCRRestrictHom R ρ p) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc outAcc idxMap hlen hinv hmem
        exact ⟨([], idxMap), hlen, hinv, hmem⟩
    | cons s rest ih =>
        intro origAcc outAcc idxMap hlen hinv hmem
        let p_new := pcEvalStep axX origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hstep : ∃ st : PCStep R (2 * n),
            pcEvalStep ax0 outAcc st = xorPCRRestrictHom R ρ p_new := by
          cases s with
          | axiomStep j =>
              by_cases hj1 : j < xs.length
              · have hget : axX.getD j 0 = pcrClausePoly R (xs[j]'hj1) := by
                  dsimp only [axX, pcrAxioms]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj1]),
                    List.getElem?_map, List.getElem?_eq_getElem hj1, Option.map_some,
                    Option.getD_some]
                have hd_mem : xs[j]'hj1 ∈ xorSubstCNF F₀ := List.getElem_mem hj1
                rcases List.mem_flatMap.mp hd_mem with ⟨c, hc_mem, hdc⟩
                rcases xorPCRRestrictHom_pcrClausePoly_xorSubst R ρ hdc with h0 | hEq
                · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                  simp only [pcEvalStep, zero_smul, add_zero, p_new, hget, h0]
                · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc_mem
                  refine ⟨.axiomStep k, ?_⟩
                  simp only [pcEvalStep, p_new, hget, hEq, ax0, pcrAxioms]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk]),
                    List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
                    Option.getD_some, hck]
              · by_cases hj2 : j < xs.length + 2 * n
                · let u : Fin (2 * n) := ⟨j - xs.length, by omega⟩
                  have hget : axX.getD j 0 = twinBoolAx R u := by
                    dsimp only [axX, pcrAxioms]
                    have hcl : (xs.map (pcrClausePoly R)).length = xs.length := List.length_map _
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl,
                      List.getElem?_map,
                      List.getElem?_eq_getElem (by rw [List.length_finRange]; omega),
                      Option.map_some, Option.getD_some, List.getElem_finRange]
                    rfl
                  rcases xorPCRRestrictHom_twinBoolAx R ρ u with h0 | hEq
                  · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                    simp only [pcEvalStep, zero_smul, add_zero, p_new, hget, h0]
                  · refine ⟨.axiomStep (F₀.length + (xorPairOf u).val), ?_⟩
                    simp only [pcEvalStep, p_new, hget, hEq, ax0, pcrAxioms]
                    have hcl0 : (F₀.map (pcrClausePoly R)).length = F₀.length := List.length_map _
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl0,
                      Nat.add_sub_cancel_left, List.getElem?_map,
                      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (xorPairOf u).isLt),
                      Option.map_some, Option.getD_some, List.getElem_finRange]
                    rfl
                · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                  have hge : axX.length ≤ j := by
                    dsimp only [axX, pcrAxioms]; simp; omega
                  simp only [pcEvalStep, zero_smul, add_zero, p_new]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
                    map_zero]
          | boolStep idx =>
              rcases xorPCRRestrictHom_boolAx R ρ idx with h0 | ⟨idx', hEq⟩
              · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                simp only [pcEvalStep, zero_smul, add_zero, p_new, h0]
              · refine ⟨.boolStep idx', ?_⟩
                simp only [pcEvalStep, p_new, hEq]
          | lincomb a i₁ b i₂ =>
              let j₁ := if i₁ < origAcc.length then idxMap.getD i₁ 0 else outAcc.length
              let j₂ := if i₂ < origAcc.length then idxMap.getD i₂ 0 else outAcc.length
              have hval : ∀ idx, outAcc.getD (if idx < origAcc.length then idxMap.getD idx 0
                  else outAcc.length) 0 = xorPCRRestrictHom R ρ (origAcc.getD idx 0) := by
                intro idx
                by_cases hi : idx < origAcc.length
                · simp only [hi, ↓reduceIte]; exact (hinv idx hi).2
                · simp only [hi, ↓reduceIte]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _),
                    Option.getD_none, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
              refine ⟨.lincomb a j₁ b j₂, ?_⟩
              simp only [pcEvalStep, j₁, j₂, hval, p_new, map_add, map_smul]
          | mulVar idx v_idx =>
              by_cases hi : idx < origAcc.length
              · by_cases hs : xorSide (pcrUnvar v_idx) = ρ.1 (xorPairOf (pcrUnvar v_idx))
                · by_cases hp : (pcrPol v_idx == ρ.2 (xorPairOf (pcrUnvar v_idx))) = true
                  · refine ⟨.lincomb 1 (idxMap.getD idx 0) 0 outAcc.length, ?_⟩
                    simp only [pcEvalStep, zero_smul, add_zero, one_smul, (hinv idx hi).2, p_new,
                      map_mul, xorPCRRestrictHom, MvPolynomial.aeval_X, xorPCRRestrictVar, hs, hp,
                      ↓reduceIte, map_one, one_mul]
                  · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                    simp only [pcEvalStep, zero_smul, add_zero, p_new, map_mul, xorPCRRestrictHom,
                      MvPolynomial.aeval_X, xorPCRRestrictVar, hs, hp, ↓reduceIte]
                    simp
                · refine ⟨.mulVar (idxMap.getD idx 0)
                      (pcrVar (xorPairOf (pcrUnvar v_idx))
                        (pcrPol v_idx != ρ.2 (xorPairOf (pcrUnvar v_idx)))), ?_⟩
                  simp only [pcEvalStep, (hinv idx hi).2, p_new, map_mul, xorPCRRestrictHom,
                    MvPolynomial.aeval_X, xorPCRRestrictVar, hs, ↓reduceIte]
              · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                simp only [pcEvalStep, zero_smul, add_zero, p_new]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
        obtain ⟨st, hst⟩ := hstep
        let outAcc' := outAcc ++ [pcEvalStep ax0 outAcc st]
        let idxMap' := idxMap ++ [outAcc.length]
        have hlen' : idxMap'.length = origAcc'.length := by simp [idxMap', origAcc', hlen]
        have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < outAcc'.length ∧
            outAcc'.getD (idxMap'.getD i 0) 0 = xorPCRRestrictHom R ρ (origAcc'.getD i 0) := by
          have hgetL : ∀ {α : Type} (d : α) (xs ys : List α) {k : Nat}, k < xs.length →
              (xs ++ ys).getD k d = xs.getD k d := by
            intro α d xs ys k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
              ← List.getD_eq_getElem?_getD]
          have hgetR : ∀ {α : Type} (d : α) (xs : List α) (x : α),
              (xs ++ [x]).getD xs.length d = x := fun d xs x => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < origAcc.length
          · have h1 := hinv i hilt
            have hi_m : i < idxMap.length := by omega
            dsimp only [idxMap', origAcc']
            rw [hgetL 0 idxMap [outAcc.length] hi_m, hgetL 0 origAcc [p_new] hilt]
            refine ⟨by dsimp only [outAcc']; rw [List.length_append, List.length_singleton]
                       exact Nat.lt_succ_of_lt h1.1, ?_⟩
            dsimp only [outAcc']
            rw [hgetL 0 outAcc _ h1.1, h1.2]
          · have heq : i = origAcc.length := by omega
            subst heq
            dsimp only [idxMap', origAcc']
            rw [← hlen, hgetR 0 idxMap outAcc.length, hlen, hgetR 0 origAcc p_new]
            refine ⟨by dsimp only [outAcc']; simp, ?_⟩
            dsimp only [outAcc']
            rw [hgetR 0 outAcc _, hst]
        have hmem' : ∀ q ∈ outAcc', q = 0 ∨ ∃ p ∈ origAcc', q = xorPCRRestrictHom R ρ p := by
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · rcases hmem q hq0 with rfl | ⟨p, hp, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩
          · rw [List.mem_singleton] at hq1; subst hq1
            exact Or.inr ⟨p_new, List.mem_append_right _ List.mem_cons_self, hst⟩
        obtain ⟨⟨restOut, outMap⟩, hout_len, hout_inv, hout_mem⟩ :=
          ih origAcc' outAcc' idxMap' hlen' hinv' hmem'
        refine ⟨(st :: restOut, outMap), ?_, ?_, ?_⟩
        · simpa [origAcc', pcLinesAux] using hout_len
        · simpa [outAcc', origAcc', pcLinesAux] using hout_inv
        · simpa [outAcc', origAcc', pcLinesAux] using hout_mem
  obtain ⟨⟨steps', outMap⟩, _, hout_inv, hout_mem⟩ :=
    hsim π.steps [] [] [] rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hne_orig : pcLines axX π.steps ≠ [] := by
    intro h; have hlast := π.last_one; rw [h] at hlast; cases hlast
  have hpos_orig : 0 < (pcLines axX π.steps).length := List.length_pos_of_ne_nil hne_orig
  have hlast_orig : (pcLines axX π.steps).getD ((pcLines axX π.steps).length - 1) 0 = 1 := by
    have hlast := π.last_one
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]
    rfl
  obtain ⟨_, hlast_val⟩ := hout_inv ((pcLines axX π.steps).length - 1)
    (by change _ < (pcLines axX π.steps).length; omega)
  change (pcLines ax0 steps').getD (outMap.getD ((pcLines axX π.steps).length - 1) 0) 0 =
    xorPCRRestrictHom R ρ ((pcLines axX π.steps).getD ((pcLines axX π.steps).length - 1) 0)
    at hlast_val
  rw [hlast_orig, map_one] at hlast_val
  let jOne := outMap.getD ((pcLines axX π.steps).length - 1) 0
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 jOne]
  have hfin_lines : pcLines ax0 finalSteps = pcLines ax0 steps' ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, one_smul]
    change pcLinesAux ax0 [] steps' ++ [(pcLines ax0 steps').getD jOne 0] = _
    rw [hlast_val]
  have hlast_one : (pcLines ax0 finalSteps).getLast? = some 1 := by
    rw [hfin_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
  intro q hq
  rw [hfin_lines, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq' | rfl
  · rcases hout_mem q hq' with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inl rfl)

-- Counting helper: for any subset `T : Finset (Fin n)` and witness variables `w v` in block `v`,
-- at most `(3/4)^|T|` of all `ρ : XorRestriction n` let every `w v` (`v ∈ T`) survive.
private theorem card_xorPCR_surviving_blocks_le {n : Nat}
    (T : Finset (Fin n)) (w : Fin n → Fin (2 * (2 * n)))
    (hw : ∀ v ∈ T, xorPairOf (pcrUnvar (w v)) = v) :
    (Finset.univ.filter fun ρ : XorRestriction n =>
      ∀ v ∈ T, xorPCRVarSurvives (w v) ρ = true).card * 4 ^ T.card ≤
    3 ^ T.card * Fintype.card (XorRestriction n) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert b T' hb ih =>
      have hw' : ∀ v ∈ T', xorPairOf (pcrUnvar (w v)) = v := fun v hv =>
        hw v (Finset.mem_insert_of_mem hv)
      have hwb : xorPairOf (pcrUnvar (w b)) = b := hw b (Finset.mem_insert_self b T')
      have ih_bd := ih hw'
      let S_T' := Finset.univ.filter fun ρ : XorRestriction n =>
        ∀ v ∈ T', xorPCRVarSurvives (w v) ρ = true
      let S_ins := Finset.univ.filter fun ρ : XorRestriction n =>
        ∀ v ∈ insert b T', xorPCRVarSurvives (w v) ρ = true
      -- Partition `S_T'` by updating `(ρ.1 b, ρ.2 b)` across all 4 pairs `(s, val) : Bool × Bool`.
      let setAt (ρ : XorRestriction n) (s val : Bool) : XorRestriction n :=
        (Function.update ρ.1 b s, Function.update ρ.2 b val)
      have hsetAt_mem : ∀ ρ ∈ S_T', ∀ s val : Bool, setAt ρ s val ∈ S_T' := by
        intro ρ hρ s val
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        have hne : v ≠ b := fun heq => hb (heq ▸ hv)
        have hsurv := (Finset.mem_filter.mp hρ).2 v hv
        have hpair : xorPairOf (pcrUnvar (w v)) = v := hw' v hv
        dsimp only [xorPCRVarSurvives, setAt] at hsurv ⊢
        rw [hpair, Function.update_of_ne hne, Function.update_of_ne hne]
        simpa [hpair] using hsurv
      have hsetAt_surv : ∀ ρ : XorRestriction n, ∀ s val : Bool,
          xorPCRVarSurvives (w b) (setAt ρ s val) =
            !((xorSide (pcrUnvar (w b)) == s) && (pcrPol (w b) != val)) := by
        intro ρ s val
        dsimp only [xorPCRVarSurvives, setAt]
        rw [hwb, Function.update_self, Function.update_self]
      -- Double-count pairs `(ρ, p) ∈ S_T' × (Bool × Bool)` where `setAt ρ p.1 p.2 ∈ S_ins`.
      have hratio : S_ins.card * 4 ≤ 3 * S_T'.card := by
        let f : XorRestriction n × (Bool × Bool) → XorRestriction n × (Bool × Bool) :=
          fun ⟨ρ, s, val⟩ => (setAt ρ s val, ρ.1 b, ρ.2 b)
        have hf_inv : ∀ x, f (f x) = x := by
          rintro ⟨⟨g1, g2⟩, s, val⟩
          dsimp only [f, setAt]
          ext v
          · by_cases hvb : v = b
            · subst hvb; simp
            · simp [Function.update_of_ne hvb]
          · by_cases hvb : v = b
            · subst hvb; simp
            · simp [Function.update_of_ne hvb]
          · simp
          · simp
        have hbij : (S_ins ×ˢ (Finset.univ : Finset (Bool × Bool))).card =
            ((S_T' ×ˢ (Finset.univ : Finset (Bool × Bool))).filter fun x =>
              xorPCRVarSurvives (w b) (setAt x.1 x.2.1 x.2.2) = true).card := by
          refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
          · rintro ⟨ρ, s, val⟩ hx
            rcases Finset.mem_product.mp hx with ⟨hρ, _⟩
            have hρ' : ρ ∈ S_T' := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun v hv => (Finset.mem_filter.mp hρ).2 v
                (Finset.mem_insert_of_mem hv)⟩
            have hρb : xorPCRVarSurvives (w b) ρ = true :=
              (Finset.mem_filter.mp hρ).2 b (Finset.mem_insert_self b T')
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hsetAt_mem ρ hρ' s val, Finset.mem_univ _⟩, ?_⟩
            have heq : setAt (setAt ρ s val) (ρ.1 b) (ρ.2 b) = ρ := by
              have hinv := hf_inv (ρ, s, val)
              exact congrArg Prod.fst hinv
            simpa [f, heq] using hρb
          · intro x _ y _ hxy
            have := congrArg f hxy
            rwa [hf_inv, hf_inv] at this
          · rintro ⟨ρ, s, val⟩ hy
            rcases Finset.mem_filter.mp hy with ⟨hy_p, hsurv⟩
            rcases Finset.mem_product.mp hy_p with ⟨hρ, _⟩
            refine ⟨f (ρ, s, val), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
              hf_inv (ρ, s, val)⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hsurv
            · exact (Finset.mem_filter.mp (hsetAt_mem ρ hρ s val)).2 v hv'
        have hlhs : (S_ins ×ˢ (Finset.univ : Finset (Bool × Bool))).card = S_ins.card * 4 := by
          rw [Finset.card_product]
          have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
          rw [h4]
        have hrhs : ((S_T' ×ˢ (Finset.univ : Finset (Bool × Bool))).filter fun x =>
              xorPCRVarSurvives (w b) (setAt x.1 x.2.1 x.2.2) = true).card = 3 * S_T'.card := by
          rw [Finset.card_filter, Finset.sum_product]
          have hinner : ∀ ρ ∈ S_T',
              (∑ p : Bool × Bool,
                if xorPCRVarSurvives (w b) (setAt ρ p.1 p.2) = true then 1 else 0) = 3 := by
            intro ρ _
            have hrew : (∑ p : Bool × Bool,
                if xorPCRVarSurvives (w b) (setAt ρ p.1 p.2) = true then 1 else 0) =
                ∑ p : Bool × Bool,
                  if (!((xorSide (pcrUnvar (w b)) == p.1) && (pcrPol (w b) != p.2))) = true
                  then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              simp only [hsetAt_surv]
            rw [hrew, Fintype.sum_prod_type]
            have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
            rw [huniv]
            cases xorSide (pcrUnvar (w b)) <;> cases pcrPol (w b) <;>
              (simp; try decide)
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        omega
      rw [Finset.card_insert_of_notMem hb, pow_succ', pow_succ']
      calc
        S_ins.card * (4 * 4 ^ T'.card) = (S_ins.card * 4) * 4 ^ T'.card := by ring
        _ ≤ (3 * S_T'.card) * 4 ^ T'.card := Nat.mul_le_mul_right _ hratio
        _ = 3 * (S_T'.card * 4 ^ T'.card) := by ring
        _ ≤ 3 * (3 ^ T'.card * Fintype.card (XorRestriction n)) := Nat.mul_le_mul_left 3 ih_bd
        _ = 3 * 3 ^ T'.card * Fintype.card (XorRestriction n) := by ring

/-- **XOR Monomial Survival Bound (`card_xorPCR_monomial_survives_le`):**
Any `PCR` monomial `μ` over `Fin (2 * (2 * n))` touching at least `L` distinct original XOR blocks
survives under at most `(3/4) ^ L` of all `ρ : XorRestriction n`. -/
theorem card_xorPCR_monomial_survives_le {R : Type} [CommRing R] {n L : Nat}
    {μ : Fin (2 * (2 * n)) →₀ Nat}
    (hL : L ≤ monoBdeg (xorPairOf ∘ pcrUnvar) μ) :
    (Finset.univ.filter fun ρ : XorRestriction n =>
      xorPCRRestrictHom R ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card * 4 ^ L ≤
    3 ^ L * Fintype.card (XorRestriction n) := by
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hL
  have hpick : ∀ v : Fin n, v ∈ T →
      ∃ idx ∈ μ.support, xorPairOf (pcrUnvar idx) = v := fun v hv => by
    rcases Finset.mem_image.mp (hT_sub hv) with ⟨idx, hidx, rfl⟩; exact ⟨idx, hidx, rfl⟩
  let w : Fin n → Fin (2 * (2 * n)) := fun v =>
    if hv : v ∈ T then (hpick v hv).choose else ⟨0, by
      have : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt; omega⟩
  have hw_mem : ∀ v ∈ T, w v ∈ μ.support := fun v hv => by
    dsimp only [w]; simp only [hv, ↓reduceDIte]; exact (hpick v hv).choose_spec.1
  have hw_blk : ∀ v ∈ T, xorPairOf (pcrUnvar (w v)) = v := fun v hv => by
    dsimp only [w]; simp only [hv, ↓reduceDIte]; exact (hpick v hv).choose_spec.2
  have hmono_prod : MvPolynomial.monomial μ (1 : R) =
      ∏ idx ∈ μ.support, (MvPolynomial.X idx : MvPolynomial (Fin (2 * (2 * n))) R) ^ μ idx := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  have hsub_filt :
      (Finset.univ.filter fun ρ : XorRestriction n =>
        xorPCRRestrictHom R ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0) ⊆
      (Finset.univ.filter fun ρ : XorRestriction n =>
        ∀ v ∈ T, xorPCRVarSurvives (w v) ρ = true) := by
    intro ρ hρ
    have hne := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    by_contra hnot
    have hX0 := xorPCRRestrictHom_X_eq_zero_of_not_survives (R := R) (Bool.eq_false_iff.mpr hnot)
    have hpos : 0 < μ (w v) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hw_mem v hv))
    exact hne (by
      rw [hmono_prod, map_prod]
      exact Finset.prod_eq_zero (hw_mem v hv) (by rw [map_pow, hX0, zero_pow (by omega)]))
  have hbd := card_xorPCR_surviving_blocks_le T w hw_blk
  rw [hT_card] at hbd
  exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_filt)) hbd

-- Helper: any monomial `ν` in the support of `xorPCRRestrictHom R ρ (monomial μ c)` touches at
-- most `2 * monoBdeg (xorPairOf ∘ pcrUnvar) μ` distinct `PCR` twin variables.
private theorem support_card_xorPCRRestrictHom_monomial_le {R : Type} [CommRing R] {n : Nat}
    (ρ : XorRestriction n) (μ : Fin (2 * (2 * n)) →₀ Nat) (c : R)
    {ν : Fin (2 * n) →₀ Nat}
    (hν : ν ∈ (xorPCRRestrictHom R ρ (MvPolynomial.monomial μ c)).support) :
    ν.support.card ≤ 2 * monoBdeg (xorPairOf ∘ pcrUnvar) μ := by
  have hsub : ν.support.image pcrUnvar ⊆ μ.support.image (xorPairOf ∘ pcrUnvar) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod] at hν
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨m0, hm0, m1, hm1, hm_eq⟩
    have hm0_zero : m0 = 0 := by
      have hC : xorPCRRestrictHom R ρ (MvPolynomial.C c) = MvPolynomial.C c := by
        simp [xorPCRRestrictHom]
      rw [hC] at hm0
      exact mem_support_C_eq_zero hm0
    subst hm0_zero
    rw [zero_add] at hm_eq
    subst hm_eq
    have hprod : ∀ (s : Finset (Fin (2 * (2 * n)))) (m : Fin (2 * n) →₀ Nat),
        m ∈ (∏ idx ∈ s, (xorPCRRestrictHom R ρ (MvPolynomial.X idx)) ^ μ idx).support →
        m.support.image pcrUnvar ⊆ s.image (xorPairOf ∘ pcrUnvar) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro m hm
          have hm0 : m = 0 := mem_support_one_eq_zero (by simpa using hm)
          subst hm0; simp
      | @insert idx t hi ih =>
          intro m hm
          rw [Finset.prod_insert hi] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨ma, hma, mb, hmb, hmeq⟩
          subst hmeq
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
          · have hpow : ∀ (k : Nat) (mk : Fin (2 * n) →₀ Nat),
                mk ∈ ((xorPCRRestrictHom R ρ (MvPolynomial.X idx)) ^ k).support →
                ∀ z ∈ mk.support, pcrUnvar z = xorPairOf (pcrUnvar idx) := by
              intro k
              induction k with
              | zero =>
                  intro mk hmk z hz
                  have h0 := mem_support_one_eq_zero (by simpa using hmk)
                  subst h0; simp at hz
              | succ k ihk =>
                  intro mk hmk z hz
                  rw [pow_succ] at hmk
                  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmk) with
                    ⟨mL, hmL, mR, hmR, hmk_eq⟩
                  subst hmk_eq
                  rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzL | hzR
                  · exact ihk mL hmL z hzL
                  · dsimp only [xorPCRRestrictHom] at hmR
                    rw [MvPolynomial.aeval_X] at hmR
                    dsimp only [xorPCRRestrictVar] at hmR
                    by_cases hs : xorSide (pcrUnvar idx) = ρ.1 (xorPairOf (pcrUnvar idx))
                    · simp only [hs, ↓reduceIte] at hmR
                      have h0 := mem_support_C_eq_zero hmR
                      subst h0; simp at hzR
                    · simp only [hs, ↓reduceIte] at hmR
                      have h1 := mem_support_X_eq_single hmR
                      subst h1
                      have hzeq := Finset.mem_singleton.mp (Finsupp.support_single_subset hzR)
                      subst hzeq
                      simp
            have hweq := hpow (μ idx) ma hma w hwa
            rw [hweq]
            exact Finset.mem_image_of_mem (xorPairOf ∘ pcrUnvar) (Finset.mem_insert_self idx t)
          · have hrec := ih mb hmb (Finset.mem_image_of_mem pcrUnvar hwb)
            exact Finset.mem_of_subset (Finset.image_subset_image (Finset.subset_insert idx t)) hrec
    have hmap_pow : (∏ idx ∈ μ.support, xorPCRRestrictHom R ρ (MvPolynomial.X idx ^ μ idx)) =
        ∏ idx ∈ μ.support, (xorPCRRestrictHom R ρ (MvPolynomial.X idx)) ^ μ idx := by
      apply Finset.prod_congr rfl; intro idx _; rw [map_pow]
    rw [hmap_pow] at hm1
    exact hprod μ.support m1 hm1
  -- Since `pcrUnvar` is `2`-to-`1`, `ν.support ⊆ (ν.support.image pcrUnvar).biUnion {pcrVar v true, pcrVar v false}`.
  have hcover : ν.support ⊆ (ν.support.image pcrUnvar).biUnion
      fun v => ({pcrVar v true, pcrVar v false} : Finset (Fin (2 * n))) := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨pcrUnvar z, Finset.mem_image_of_mem pcrUnvar hz, ?_⟩
    cases hpol : pcrPol z
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; rw [← hpol, pcrVar_pcrUnvar_pcrPol]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left; rw [← hpol, pcrVar_pcrUnvar_pcrPol]
  calc
    ν.support.card
        ≤ ((ν.support.image pcrUnvar).biUnion fun v =>
            ({pcrVar v true, pcrVar v false} : Finset (Fin (2 * n)))).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ v ∈ ν.support.image pcrUnvar,
          ({pcrVar v true, pcrVar v false} : Finset (Fin (2 * n))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ν.support.image pcrUnvar, (2 : Nat) := by
          apply Finset.sum_le_sum
          intro v _
          exact Finset.card_le_two
    _ = 2 * (ν.support.image pcrUnvar).card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ 2 * monoBdeg (xorPairOf ∘ pcrUnvar) μ :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)

/-- **FLMNV XOR-Lifting Degree-to-Size Theorem (`flmnv_xorSubst_pcr_size_lb`):**
Over any nontrivial commutative ring `R`, for any CNF `F₀ : CNF n` and any threshold `L : Nat`
with `cnfMaxLen F₀ ≤ 2 * L`: if every `PCRProof R F₀` has degree strictly greater than `2 * L`,
then every `π : PCRProof R (xorSubstCNF F₀)` satisfies `4 ^ L ≤ π.size * 3 ^ L` and
`2 ^ (L / 3) ≤ π.size`. -/
theorem flmnv_xorSubst_pcr_size_lb {R : Type} [CommRing R] [Nontrivial R] {n L : Nat}
    (F₀ : CNF n) (hw₀ : cnfMaxLen F₀ ≤ 2 * L)
    (hLB : ∀ π₀ : PCRProof R F₀, 2 * L < π₀.deg)
    (π : PCRProof R (xorSubstCNF F₀)) :
    4 ^ L ≤ π.size * 3 ^ L ∧ 2 ^ (L / 3) ≤ π.size := by
  have hmain : 4 ^ L ≤ π.size * 3 ^ L := by
    by_cases hL0 : L = 0
    · subst hL0; simp only [pow_zero, mul_one]; exact π.one_le_size
    · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
      by_contra hlt
      have hsmall : π.size * 3 ^ L < 4 ^ L := Nat.lt_of_not_le hlt
      let lines := pcLines (pcrAxioms R (xorSubstCNF F₀)) π.steps
      let heavy (p : MvPolynomial (Fin (2 * (2 * n))) R) :
          Finset (Fin (2 * (2 * n)) →₀ Nat) :=
        p.support.filter fun μ => L ≤ monoBdeg (xorPairOf ∘ pcrUnvar) μ
      let badCount (ρ : XorRestriction n) : Nat :=
        ∑ i : Fin lines.length,
          ((heavy lines[i.val]).filter fun μ =>
            xorPCRRestrictHom R ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card
      have hsum_bad :
          (∑ ρ : XorRestriction n, badCount ρ) * 4 ^ L ≤
            (lines.map polySize).sum * 3 ^ L * Fintype.card (XorRestriction n) := by
        have hswap :
            ∑ ρ : XorRestriction n, badCount ρ =
            ∑ i : Fin lines.length, ∑ μ ∈ heavy lines[i.val],
              (Finset.univ.filter fun ρ : XorRestriction n =>
                xorPCRRestrictHom R ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card := by
          dsimp only [badCount]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        rw [hswap, Finset.sum_mul]
        calc
          ∑ i : Fin lines.length,
              (∑ μ ∈ heavy lines[i.val],
                (Finset.univ.filter fun ρ : XorRestriction n =>
                  xorPCRRestrictHom R ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) * 4 ^ L
              ≤ ∑ i : Fin lines.length,
                  polySize lines[i.val] * (3 ^ L * Fintype.card (XorRestriction n)) := by
                apply Finset.sum_le_sum; intro i _; rw [Finset.sum_mul]
                calc
                  _ ≤ ∑ _ ∈ heavy lines[i.val], 3 ^ L * Fintype.card (XorRestriction n) :=
                        Finset.sum_le_sum fun μ hμ =>
                          card_xorPCR_monomial_survives_le (Finset.mem_filter.mp hμ).2
                  _ ≤ polySize lines[i.val] * (3 ^ L * Fintype.card (XorRestriction n)) := by
                        simp only [Finset.sum_const, smul_eq_mul]
                        exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
          _ = (lines.map polySize).sum * 3 ^ L * Fintype.card (XorRestriction n) := by
                rw [← Finset.sum_mul]
                have hlm : lines.map polySize =
                    (List.finRange lines.length).map (fun i => polySize lines[i.val]) := by
                  apply List.ext_getElem <;> simp
                have hmap : (lines.map polySize).sum =
                    ∑ i : Fin lines.length, polySize lines[i.val] := by
                  rw [hlm, ← Fin.sum_univ_def]
                rw [hmap]; ring
      have hcard_pos : 0 < Fintype.card (XorRestriction n) := Fintype.card_pos
      have hlines_lt : (lines.map polySize).sum < π.size := by
        dsimp only [PCProof.size, lines]; omega
      have hlt_tot : ∑ ρ : XorRestriction n, badCount ρ < ∑ _ : XorRestriction n, (1 : Nat) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        have hle : (lines.map polySize).sum * 3 ^ L < 4 ^ L :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hlines_lt)) hsmall
        have h1 : (lines.map polySize).sum * 3 ^ L * Fintype.card (XorRestriction n) <
            Fintype.card (XorRestriction n) * 4 ^ L := by
          simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hle hcard_pos
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum_bad h1)
      obtain ⟨ρ₀, _, hbad0⟩ := Finset.exists_lt_of_sum_lt hlt_tot
      have hbad_zero : badCount ρ₀ = 0 := Nat.lt_one_iff.mp hbad0
      obtain ⟨π', hπ'_lines⟩ := restrictXorPCRProof_exists F₀ ρ₀ π
      have hfatZero : ∀ q ∈ pcLines (pcrAxioms R F₀) π'.steps,
          fatLineCount q (2 * (L - 1)) = 0 := by
        intro q hq
        dsimp only [fatLineCount, fatMonos]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ν hν
        push Not
        rcases hπ'_lines q hq with rfl | rfl | ⟨p, hp, rfl⟩
        · simp at hν
        · have hν0 := mem_support_one_eq_zero hν
          subst hν0; simp
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have hi_zero :
              ((heavy (lines[i]'hi)).filter fun μ =>
                xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card = 0 := by
            have hle := Finset.single_le_sum (f := fun j : Fin lines.length =>
                ((heavy lines[j.val]).filter fun μ =>
                  xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin lines.length))
            exact Nat.eq_zero_of_le_zero (hbad_zero ▸ hle)
          have hlight : ∀ μ ∈ (lines[i]'hi).support,
              L ≤ monoBdeg (xorPairOf ∘ pcrUnvar) μ →
              xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial μ (1 : R)) = 0 := by
            intro μ hμ hμL; by_contra hne
            have hm1 : μ ∈ heavy (lines[i]'hi) := Finset.mem_filter.mpr ⟨hμ, hμL⟩
            have hm2 : μ ∈ (heavy (lines[i]'hi)).filter
                (fun ν => xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial ν (1 : R)) ≠ 0) :=
              Finset.mem_filter.mpr ⟨hm1, hne⟩
            have hpos := Finset.card_pos.mpr ⟨μ, hm2⟩
            omega
          rw [MvPolynomial.as_sum (lines[i]'hi), map_sum] at hν
          have hex : ∃ μ ∈ (lines[i]'hi).support,
              ν ∈ (xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial μ ((lines[i]'hi).coeff μ))).support := by
            by_contra hno
            push Not at hno
            have hc0 : (∑ μ ∈ (lines[i]'hi).support,
                xorPCRRestrictHom R ρ₀ (MvPolynomial.monomial μ ((lines[i]'hi).coeff μ))).coeff ν = 0 := by
              rw [MvPolynomial.coeff_sum]
              apply Finset.sum_eq_zero
              intro μ hμ
              by_contra hnz
              exact hno μ hμ (MvPolynomial.mem_support_iff.mpr hnz)
            exact MvPolynomial.mem_support_iff.mp hν hc0
          obtain ⟨μ, hμ, hνμ⟩ := hex
          have hμ_lt : monoBdeg (xorPairOf ∘ pcrUnvar) μ < L := by
            by_contra hge
            have hge' : L ≤ monoBdeg (xorPairOf ∘ pcrUnvar) μ := Nat.le_of_not_lt hge
            have hsc : MvPolynomial.monomial μ ((lines[i]'hi).coeff μ) =
                ((lines[i]'hi).coeff μ) • MvPolynomial.monomial μ (1 : R) := by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [hsc, map_smul, hlight μ hμ hge', smul_zero] at hνμ
            simp at hνμ
          have hcard := support_card_xorPCRRestrictHom_monomial_le ρ₀ μ ((lines[i]'hi).coeff μ) hνμ
          omega
      obtain ⟨π_ml, hdeg_ml⟩ := pcr_multilinearize_of_fatZero (2 * L) (2 * (L - 1)) hw₀ π' hfatZero
      have hlb_ml := hLB π_ml
      omega
  exact ⟨hmain, two_pow_div3_le_of_four_le_mul_three hmain⟩

/-- Corollary taking a `PC_R` degree lower bound on `F₀` directly (via `pcr_to_pc`). -/
theorem flmnv_xorSubst_pcr_exp_size_lb_of_pc_deg {R : Type} [CommRing R] [Nontrivial R] {n L : Nat}
    (F₀ : CNF n) (hw₀ : cnfMaxLen F₀ ≤ 2 * L)
    (hLB : ∀ π₀ : PCProof R (F₀.map (clausePoly R)), 2 * L < π₀.deg)
    (π : PCRProof R (xorSubstCNF F₀)) :
    2 ^ (L / 3) ≤ π.size := by
  refine (flmnv_xorSubst_pcr_size_lb F₀ hw₀ (fun π₀ => ?_) π).2
  obtain ⟨π_pc, hdeg, _⟩ := pcr_to_pc (fun _ : Fin n => (0 : Fin 1)) π₀
  exact lt_of_lt_of_le (hLB π_pc) hdeg

end XORDegreeToSizeLifting

/-! ## Section 3: Explicit Applications of FLMNV Degree-to-Size Lifting -/

section ConcreteLiftingApplications

/-- **Breaking the `IPS99` `d ^ 2 / N` Barrier on `MGT(G)[⊕_2]` (`mgtCNF_xorSubst_pcr_exp_size_lb`):**
Over **EVERY `[Field F]`** and every `n ≥ 12288`, `xorSubstCNF (mgtCNF (explicitMGTGraph n))` is an
unsatisfiable constant-width (`≤ 44`) CNF over `2 * n ^ 2` variables satisfying:
- `n / 512 < π.deg` for every `PC_F` and `PCR_F` refutation `π`, and
- **`2 ^ (n / 3072) ≤ π.size`** for every `PCR_F` refutation `π` (even though `MGT(G)` itself has
  `O(n ^ 3 log n)` `PCR_F` refutations and `d ^ 2 / N = O(1)`). -/
theorem mgtCNF_xorSubst_pcr_exp_size_lb (F : Type) [Field F] {n : Nat} (hn : 12288 ≤ n) :
    let F₀ := mgtCNF (explicitMGTGraph n)
    (xorSubstCNF F₀).Unsatisfiable ∧
    cnfMaxLen (xorSubstCNF F₀) ≤ 44 ∧
    (∀ π : PCProof F ((xorSubstCNF F₀).map (clausePoly F)), n / 512 < π.deg) ∧
    (∀ π : PCRProof F (xorSubstCNF F₀), n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size) := by
  intro F₀
  have hmax0 : cnfMaxLen F₀ ≤ 22 := mgtCNF_explicit_maxLen_le_22 n (by omega)
  have hL : cnfMaxLen F₀ ≤ 2 * (n / 1024) := by omega
  have hdegLB : ∀ π₀ : PCRProof F F₀, 2 * (n / 1024) < π₀.deg := fun π₀ => by
    have h := mgtCNF_explicit_pcr_deg_lb (F := F) (by omega) π₀
    omega
  refine ⟨(xorSubst_unsat_iff F₀).mpr (mgtCNF_unsat _ (by omega)),
    le_trans (cnfMaxLen_xorSubstCNF_le F₀) (by omega), ?_, ?_⟩
  · intro π
    obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pc_degree_pullback π
    have hlb := PNP.GalesiLauriaPCDegreeOptimalityLB.mgtCNF_explicit_pc_deg_lb (F := F) (by omega) π'
    omega
  · intro π
    refine ⟨?_, ?_⟩
    · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_degree_pullback π
      have hlb := PNP.GalesiLauriaPCDegreeOptimalityLB.mgtCNF_explicit_pc_deg_lb (F := F) (by omega) π'
      omega
    · have hsz := (flmnv_xorSubst_pcr_size_lb F₀ hL hdegLB π).2
      have hdiv : n / 3072 ≤ (n / 1024) / 3 := by omega
      exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

/-- **FLMNV XOR-Lifted `Mod_2` Boundary Expander Lower Bound (`expanderMod2_xorSubst_pcr_exp_size_lb`):**
Over every field `F` with `(2 : F) ≠ 0` and `n ≥ 40000`, `xorSubstCNF (expanderMod2CNF n)` has
constant width `≤ 16`, `PC_F`/`PCR_F` degree `≥ (n / 604) / 3 - 1`, and `PCR_F` monomial size
`≥ 2 ^ (n / 12000)` directly via FLMNV XOR-lifting. -/
theorem expanderMod2_xorSubst_pcr_exp_size_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 40000 ≤ n) :
    let F₀ := expanderMod2CNF n
    cnfMaxLen (xorSubstCNF F₀) ≤ 16 ∧
    (∀ π : PCRProof F (xorSubstCNF F₀),
      (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) := by
  intro F₀
  obtain ⟨hnd, _, hcw, _⟩ := expanderMod2CNF_props n
  have hmax0 : cnfMaxLen F₀ ≤ 8 := by
    rw [PNP.PCRMultilinearizationCore.cnfMaxLen_eq_cnfWidth_of_nodup hnd]
    exact hcw (by omega)
  let L := n / 4000
  have hL : cnfMaxLen F₀ ≤ 2 * L := by dsimp only [L]; omega
  have hdegLB : ∀ π₀ : PCRProof F F₀, 2 * L < π₀.deg := fun π₀ => by
    have h := (expanderMod2CNF_pcr_lower_bound h2 (by omega)).2.1 π₀
    dsimp only [L]; omega
  refine ⟨le_trans (cnfMaxLen_xorSubstCNF_le F₀) (by omega), fun π => ⟨?_, ?_⟩⟩
  · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_degree_pullback π
    exact le_trans ((expanderMod2CNF_pcr_lower_bound h2 (by omega)).1 π') hdeg
  · have hsz := (flmnv_xorSubst_pcr_size_lb F₀ hL hdegLB π).2
    have hdiv : n / 12000 ≤ L / 3 := by dsimp only [L]; omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

/-- **FLMNV XOR-Lifted `Mod_3` Boundary Expander Lower Bound (`expanderMod3_xorSubst_pcr_exp_size_lb`):**
Over every field `F` with `(3 : F) ≠ 0` and `n ≥ 40000`, `xorSubstCNF (expanderMod3CNF n)` has
constant width `≤ 32`, `PCR_F` degree `≥ (n / 604) / 3 - 1`, and `PCR_F` monomial size
`≥ 2 ^ (n / 12000)` directly via FLMNV XOR-lifting. -/
theorem expanderMod3_xorSubst_pcr_exp_size_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 40000 ≤ n) :
    let F₀ := expanderMod3CNF n
    cnfMaxLen (xorSubstCNF F₀) ≤ 32 ∧
    (∀ π : PCRProof F (xorSubstCNF F₀),
      (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) := by
  intro F₀
  obtain ⟨hnd, _, hcw, _⟩ := expanderMod3CNF_props n
  have hmax0 : cnfMaxLen F₀ ≤ 16 := by
    rw [PNP.PCRMultilinearizationCore.cnfMaxLen_eq_cnfWidth_of_nodup hnd]
    exact hcw (by omega)
  let L := n / 4000
  have hL : cnfMaxLen F₀ ≤ 2 * L := by dsimp only [L]; omega
  have hdegLB : ∀ π₀ : PCRProof F F₀, 2 * L < π₀.deg := fun π₀ => by
    have h := (expanderMod3CNF_pcr_lower_bound h3 (by omega)).2.1 π₀
    dsimp only [L]; omega
  refine ⟨le_trans (cnfMaxLen_xorSubstCNF_le F₀) (by omega), fun π => ⟨?_, ?_⟩⟩
  · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_degree_pullback π
    exact le_trans ((expanderMod3CNF_pcr_lower_bound h3 (by omega)).1 π') hdeg
  · have hsz := (flmnv_xorSubst_pcr_size_lb F₀ hL hdegLB π).2
    have hdiv : n / 12000 ≤ L / 3 := by dsimp only [L]; omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

/-- `xorPCRRestrictHom` never increases polynomial total degree. -/
theorem polyDeg_xorPCRRestrictHom_le (R : Type) [CommRing R] {n : Nat}
    (ρ : XorRestriction n) (p : MvPolynomial (Fin (2 * (2 * n))) R) :
    polyDeg (xorPCRRestrictHom R ρ p) ≤ polyDeg p := by
  have heq : xorPCRRestrictHom R ρ = MvPolynomial.bind₁ (xorPCRRestrictVar R ρ) := by
    apply MvPolynomial.algHom_ext
    intro idx; simp [xorPCRRestrictHom]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le (xorPCRRestrictVar R ρ) p) ?_
  have hsup : (Finset.univ.sup fun idx : Fin (2 * (2 * n)) =>
      polyDeg (xorPCRRestrictVar R ρ idx)) ≤ 1 := by
    apply Finset.sup_le
    intro idx _
    dsimp only [xorPCRRestrictVar]
    by_cases hs : xorSide (pcrUnvar idx) = ρ.1 (xorPairOf (pcrUnvar idx))
    · simp only [hs, ↓reduceIte, polyDeg, MvPolynomial.totalDegree_C, Nat.zero_le]
    · simp only [hs, ↓reduceIte]
      exact polyDeg_X_le (R := R) _
  calc polyDeg p * (Finset.univ.sup fun idx => polyDeg (xorPCRRestrictVar R ρ idx))
      ≤ polyDeg p * 1 := Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

/-- **Direct `PCR`-to-`PCR` XOR Degree Pullback (`flmnv_xorSubst_pcr_to_pcr_deg_le`):**
Over every commutative ring `R`, every `PCRProof R (xorSubstCNF F₀)` compiles to a
`PCRProof R F₀` of degree at most `π.deg`. -/
theorem flmnv_xorSubst_pcr_to_pcr_deg_le {R : Type} [CommRing R] {n : Nat}
    (F₀ : CNF n) (π : PCRProof R (xorSubstCNF F₀)) :
    ∃ π' : PCRProof R F₀, π'.deg ≤ π.deg := by
  let ρ₀ : XorRestriction n := (fun _ => true, fun _ => false)
  obtain ⟨π', hlines⟩ := restrictXorPCRProof_exists F₀ ρ₀ π
  refine ⟨π', ?_⟩
  dsimp only [PCProof.deg]
  have hfold_all : ∀ (xs : List Nat) (M a : Nat), a ≤ M → (∀ x ∈ xs, x ≤ M) →
      xs.foldl max a ≤ M := by
    intro xs
    induction xs with
    | nil => intro M a ha _; exact ha
    | cons x rest ih =>
        intro M a ha h
        exact ih M (max a x) (max_le ha (h x List.mem_cons_self))
          (fun y hy => h y (List.mem_cons_of_mem x hy))
  have hfold_mem : ∀ (xs : List Nat) {x a : Nat}, x ∈ xs → x ≤ xs.foldl max a := by
    intro xs
    induction xs with
    | nil => intro _ _ hx; cases hx
    | cons y rest ih =>
        intro x a hx
        have hge : ∀ (ys : List Nat) (b : Nat), b ≤ ys.foldl max b := by
          intro ys; induction ys with
          | nil => intro b; exact Nat.le_refl b
          | cons z zs ihz => intro b; exact le_trans (le_max_left b z) (ihz (max b z))
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact le_trans (le_max_right a x) (hge rest (max a x))
        · exact ih hrest
  apply hfold_all _ π.deg 0 (Nat.zero_le _)
  intro d hd
  rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
  rcases hlines q hq with rfl | rfl | ⟨p, hp, rfl⟩
  · simp [polyDeg]
  · simp [polyDeg]
  · have hp_deg : polyDeg p ≤ π.deg := hfold_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact le_trans (polyDeg_xorPCRRestrictHom_le R ρ₀ p) hp_deg

/-- **FLMNV XOR-Lifted Universal All-Field Expander Lower Bound
(`universalExpander_xorSubst_pcr_exp_size_lb`):**
Over **EVERY `[Field F]`** and every `n ≥ 40000`, `xorSubstCNF (universalExpanderKCNF n)` has
constant width `≤ 34`, `PCR_F` degree `≥ (n / 604) / 3 - 1`, and `PCR_F` monomial size
`≥ 2 ^ (n / 12000)` directly via FLMNV XOR-lifting. -/
theorem universalExpander_xorSubst_pcr_exp_size_lb (F : Type) [Field F]
    {n : Nat} (hn : 40000 ≤ n) :
    let F₀ := universalExpanderKCNF n
    cnfMaxLen (xorSubstCNF F₀) ≤ 34 ∧
    (∀ π : PCRProof F (xorSubstCNF F₀),
      (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) := by
  intro F₀
  have hmax0 : cnfMaxLen F₀ ≤ 17 := by
    have hprops := PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_props n
    rw [PNP.PCRMultilinearizationCore.cnfMaxLen_eq_cnfWidth_of_nodup hprops.1]
    exact hprops.2.2.1 (by omega)
  let L := n / 4000
  have hL : cnfMaxLen F₀ ≤ 2 * L := by dsimp only [L]; omega
  have hdegLB : ∀ π₀ : PCRProof F F₀, 2 * L < π₀.deg := fun π₀ => by
    have h := (universalExpanderKCNF_pcr_lower_bound_exact F (by omega) π₀).1
    dsimp only [L]; omega
  refine ⟨le_trans (cnfMaxLen_xorSubstCNF_le F₀) (by omega), fun π => ⟨?_, ?_⟩⟩
  · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_to_pcr_deg_le F₀ π
    exact le_trans (universalExpanderKCNF_pcr_lower_bound_exact F (by omega) π').1 hdeg
  · have hsz := (flmnv_xorSubst_pcr_size_lb F₀ hL hdegLB π).2
    have hdiv : n / 12000 ≤ L / 3 := by dsimp only [L]; omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

/-- **FLMNV XOR-Lifted Lauria–Nordström `k`-Colorability Lower Bound
(`lnColoring_xorSubst_pcr_exp_size_lb`):**
Over **EVERY `[Field F]`**, every `k ≥ 3`, and every `n ≥ 160000 * k + 4000000`,
`xorSubstCNF (kColorCNF (lnHardGraph n k) k)` requires `PCR_F` degree `> n / 40000` and
`PCR_F` monomial size `≥ 2 ^ (n / 240000)` directly via FLMNV XOR-lifting. -/
theorem lnColoring_xorSubst_pcr_exp_size_lb (F : Type) [Field F] {n k : Nat}
    (hk : 3 ≤ k) (hn : 160000 * k + 4000000 ≤ n) :
    let F₀ := kColorCNF (lnHardGraph n k) k
    (∀ π : PCProof F ((xorSubstCNF F₀).map (clausePoly F)), n / 40000 < π.deg) ∧
    (∀ π : PCRProof F (xorSubstCNF F₀), n / 40000 < π.deg ∧ 2 ^ (n / 240000) ≤ π.size) := by
  intro F₀
  have hln := algebraic_graph_coloring_grand_atlas.groebnerLB.linear_degree_lb F hk hn
  have hmax0 : cnfMaxLen F₀ ≤ k := by
    apply cnfMaxLen_le_of_all
    intro c hc
    dsimp only [F₀, kColorCNF] at hc
    rcases List.mem_append.mp hc with htot | hedge
    · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
      simp [PNP.GraphKColoringCNFCore.colorTotalityClause]
    · rcases List.mem_flatMap.mp hedge with ⟨e, _, he⟩
      rcases List.mem_map.mp he with ⟨col, _, rfl⟩
      have h2 : (PNP.GraphKColoringCNFCore.edgeConflictClause k e.1 e.2 col).length = 2 := by
        rfl
      omega
  let L := n / 80000
  have hL : cnfMaxLen F₀ ≤ 2 * L := by dsimp only [L]; omega
  have hdegLB : ∀ π₀ : PCRProof F F₀, 2 * L < π₀.deg := fun π₀ => by
    have h := hln.2.2.2.2.2.1 π₀
    dsimp only [L]; omega
  refine ⟨fun π => ?_, fun π => ⟨?_, ?_⟩⟩
  · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pc_degree_pullback π
    exact lt_of_lt_of_le (hln.2.2.2.1 π') hdeg
  · obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_degree_pullback π
    exact lt_of_lt_of_le (hln.2.2.2.1 π') hdeg
  · have hsz := (flmnv_xorSubst_pcr_size_lb F₀ hL hdegLB π).2
    have hdiv : n / 240000 ≤ L / 3 := by dsimp only [L]; omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

end ConcreteLiftingApplications

end PNP.FLMNVPCRVsPCSeparation
