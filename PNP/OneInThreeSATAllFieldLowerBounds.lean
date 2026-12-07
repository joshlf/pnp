/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSPProofComplexityCore
import PNP.MaltsevLinearCSPSeparationsCore
import PNP.MaltsevLinearCSPLowerBounds
import PNP.ExpanderCNFProofComplexityAtlas

/-!
# `NP`-Complete `CSP(1-in-3 SAT)` Universal All-Field Exponential Lower Bounds

Formalizes the top tier of the Atserias–Ochremiak (*LICS* 2018 / *ACM Trans. Comput. Logic* 20(1),
2019) CSP proof-complexity classification for the `NP`-complete Boolean template
`oneInThreeTemplate` (`1-in-3 SAT`):

1. **Polymorphism Exclusion & `PPDefTemplate` Embedding (`Section 1`):**
   - `oneInThree_ppDefines_lin2 : PPDefTemplate (linTemplate 2 3) oneInThreeTemplate` constructs an
     explicit primitive-positive gadget compiling every arity-`≤ 3` `GF(2)` linear equation into
     `1-in-3` constraints via the unique constant gadget `1in3(z, z, o)` (`z = 0, o = 1`),
     negation `1in3(x, nx, z)`, and NOR-based parity synthesis.
   - `oneInThreeTemplate_no_majority_no_maltsev` combines `oneInThreeTemplate_no_semilattice`,
     `oneInThreeTemplate_no_majority`, `oneInThreeTemplate_no_maltsev`, and a `pp`-preservation
     exclusion of *every* `k`-ary near-unanimity polymorphism (`¬ HasNearUnanimity k oneInThreeTemplate`).

2. **Uniform CNF-to-`1-in-3` Gadget Compilation & Degree-Bounded Witness Polynomials (`Section 2`):**
   - `cnfToOneInThreeCSP F : CSPInstance oneInThreeTemplate _` compiles any `CNF M` into
     `CSP(oneInThreeTemplate)` using global polarity pairs `1in3(v_pos i, v_neg i, z)` and an
     `OR`-chain gadget whose every auxiliary variable is a `{0, 1}`-valued polynomial of degree
     `≤ max 1 (cnfMaxLen F)` in the original variables.
   - Proves exact equisatisfiability (`cnfToOneInThreeCSP_sat_iff`, `cnfToOneInThreeCSP_unsat_iff`)
     along with explicit size/variable bounds.

3. **All-System, All-Field `2^{Ω(n)}` Lower Bounds on `oneInThreeExpanderCSP n` (`Section 3`):**
   - Pulling back `universalExpander_sos_pseudoExpectation` (`PNP.ExpanderCNFProofComplexityAtlas`)
     via `pullbackSoSPseudoExpectation` (`PNP.MaltsevLinearCSPSeparationsCore`) gives linear-degree
     `SoSPseudoExpectation` on `cspToCNF (oneInThreeExpanderCSP n)` and hence unbounded consistency
     plus `2^{Ω(n)}` lower bounds in `DAGRes`, `SA`, and `SoS`.
   - Pulling back `PC_F` degree lower bounds via `pc_subst_deg_le` and `pcDerives_of_eval_bool_zero`
     yields simultaneous `2^{Ω(n)}` lower bounds in `PCR_F`, `PC_F`, and `AlgNS_F` for **every**
     `[Field F]` (`oneInThreeExpanderCSP_all_systems_all_fields_exp_lb`).

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Polymorphism.lean`,
`Logics/Polymorphism/BooleanClone.lean`, and
`Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean`) and builds directly on
`PNP.CSPProofComplexityCore`, `PNP.ExpanderCNFProofComplexityAtlas`,
`PNP.MaltsevLinearCSPSeparationsCore`, and `PNP.MaltsevLinearCSPLowerBounds`.
-/

namespace PNP.OneInThreeSATAllFieldLowerBounds

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.AlgebraicProofCore (polySize polyDeg polySize_add_le polySize_mul_le polySize_smul_le
  polySize_neg polySize_C_le polySize_X_le polySize_sum_le polyDeg_X_le polyDeg_neg polyDeg_sum_le
  polyDeg_bind₁_le litPoly clausePoly boolAssign eval_litPoly eval_clausePoly polyDeg_litPoly_le
  polyDeg_clausePoly_le polySize_clausePoly_le eval_boolAxiom AlgNSRefutation PCStep pcEvalStep
  pcLinesAux pcLines PCProof PCRProof pcrVar pcrClausePoly twinBoolAx pcrAxioms pcr_to_pc
  pcrCNFSystem pcCNFSystem algNSCNFSystem)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC (pcr_degree_to_monomial_size_lb exp_lb_of_pSimulates
  universalExpanderKCNF_pcr_lower_bound_exact)
open PNP.BoundaryExpanderKCNFCore
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all)
open PNP.ExpanderCNFProofComplexityAtlas
open PNP.CSPProofComplexityCore
open PNP.BerkholzResolutionWidthHardness (decodeHomVar homVar homCNF)
open PNP.BoundedWidthCSPResolutionAndSA
open PNP.MaltsevLinearCSPSeparationsCore
open PNP.MaltsevLinearCSPLowerBounds

/-! ## Section 1: `PPDefTemplate (linTemplate 2 3) oneInThreeTemplate` & Polymorphism Exclusion -/

/-- Helper constructing a `1-in-3` constraint on three variable indices. -/
private def oneInThreeCon {n : Nat} (a b c : Fin n) : CSPConstraint oneInThreeTemplate n where
  rel := oneInThreeRel
  rel_mem := List.mem_cons_self
  scope := fun t => match t.val with
    | 0 => a
    | 1 => b
    | _ => c

private theorem oneInThreeCon_satisfiedBy {n : Nat} (a b c : Fin n) (φ : Fin n → Fin 2) :
    (oneInThreeCon a b c).satisfiedBy φ = true ↔ (φ a).val + (φ b).val + (φ c).val = 1 := by
  dsimp only [CSPConstraint.satisfiedBy, oneInThreeCon, oneInThreeRel]
  simp only [decide_eq_true_eq]
  rfl

private theorem fin2_add_add_eq_one_const {a b c : Fin 2} (h : a.val + b.val + c.val = 1)
    (heq : a = b) : a = fin2Zero ∧ c = fin2One := by
  subst heq
  have ha := a.isLt
  have hc := c.isLt
  exact ⟨Fin.ext (by dsimp only [fin2Zero]; omega), Fin.ext (by dsimp only [fin2One]; omega)⟩

private theorem fin2_xor_neg_aux {x nx z : Fin 2} (hz : z = fin2Zero)
    (h : x.val + nx.val + z.val = 1) : nx.val = 1 - x.val := by
  subst hz; dsimp only [fin2Zero] at h; omega

private theorem fin2_nor_spec {a b nw p r t : Fin 2}
    (h1 : a.val + p.val + nw.val = 1)
    (h2 : b.val + r.val + nw.val = 1)
    (h3 : p.val + r.val + t.val = 1) :
    nw.val = (1 - a.val) * (1 - b.val) := by
  have ha := a.isLt; have hb := b.isLt; have hnw := nw.isLt
  rcases (by omega : nw.val = 0 ∨ nw.val = 1) with hn | hn
  · rw [hn]
    rcases (by omega : a.val = 1 ∨ b.val = 1) with ha1 | hb1
    · simp [ha1]
    · simp [hb1]
  · have ha0 : a.val = 0 := by omega
    have hb0 : b.val = 0 := by omega
    rw [hn, ha0, hb0]

private theorem fin2_or2_spec {a b z p r t : Fin 2} (hz : z = fin2Zero)
    (h1 : a.val + p.val + z.val = 1)
    (h2 : b.val + r.val + z.val = 1)
    (h3 : p.val + r.val + t.val = 1) :
    a.val = 1 ∨ b.val = 1 := by
  subst hz; dsimp only [fin2Zero] at h1 h2
  have ha := a.isLt; have hb := b.isLt; omega

private def ppDefLin2_0 (rhs : Fin 2) : PPDef oneInThreeTemplate (linRel 2 0 rhs) :=
  if h0 : rhs.val = 0 then
    { exCount := 0
      body := ⟨[]⟩
      spec := fun x => by
        dsimp only [linRel, finSumNat]
        simp [h0, CSPInstance.eval, List.all] }
  else
    { exCount := 1
      body := ⟨[oneInThreeCon ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩]⟩
      spec := fun x => by
        have h1 : rhs.val = 1 := by have := rhs.isLt; omega
        dsimp only [linRel, finSumNat]
        simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_mod, h1,
          zero_ne_one, decide_false, Bool.false_eq_true, false_iff, not_exists]
        intro y hev
        have hsat := (CSPInstance.eval_eq_true_iff _ _).mp hev _ List.mem_cons_self
        rw [oneInThreeCon_satisfiedBy] at hsat
        change (y ⟨0, by decide⟩).val + (y ⟨0, by decide⟩).val + (y ⟨0, by decide⟩).val = 1 at hsat
        have hy_lt : (y ⟨0, by decide⟩).val < 2 := (y ⟨0, by decide⟩).isLt
        omega }

private def ppDefLin2_1 (rhs : Fin 2) : PPDef oneInThreeTemplate (linRel 2 1 rhs) :=
  let vX : Fin (1 + 2) := ⟨0, by decide⟩
  let vZ : Fin (1 + 2) := ⟨1, by decide⟩
  let vO : Fin (1 + 2) := ⟨2, by decide⟩
  let c0 : CSPConstraint oneInThreeTemplate (1 + 2) := oneInThreeCon vZ vZ vO
  let c1 : CSPConstraint oneInThreeTemplate (1 + 2) :=
    if rhs.val = 0 then oneInThreeCon vX vZ vO else oneInThreeCon vX vZ vZ
  { exCount := 2
    body := (⟨[c0, c1]⟩ : CSPInstance oneInThreeTemplate (1 + 2))
    spec := fun x => by
      let x' : Fin 1 → Fin 2 := x
      dsimp only [linRel, finSumNat]
      have hsum1 : ((List.finRange 1).map fun t : Fin 1 => (x' t).val).sum = (x' 0).val := by simp
      change decide (((List.finRange 1).map fun t : Fin 1 => (x' t).val).sum % 2 = rhs.val) = true ↔
        ∃ y : Fin 2 → Fin 2, ({ constraints := [c0, c1] } : CSPInstance oneInThreeTemplate (1 + 2)).eval
          (finAppend x' y) = true
      rw [hsum1, Nat.mod_eq_of_lt (x' 0).isLt]
      constructor
      · intro hholds
        have hmod : (x' 0).val = rhs.val := of_decide_eq_true hholds
        refine ⟨fun i => if i.val = 0 then fin2Zero else fin2One,
          (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
        rcases List.mem_cons.mp hcon with rfl | hcon2
        · rw [oneInThreeCon_satisfiedBy]; rfl
        · obtain rfl := List.mem_singleton.mp hcon2
          dsimp only [c1]; split_ifs with hr0
          · rw [oneInThreeCon_satisfiedBy]; change (x' 0).val + 0 + 1 = 1; omega
          · rw [oneInThreeCon_satisfiedBy]; have := rhs.isLt; change (x' 0).val + 0 + 0 = 1; omega
      · rintro ⟨y, hev⟩
        have hall := (CSPInstance.eval_eq_true_iff _ _).mp hev
        have h0 := (oneInThreeCon_satisfiedBy vZ vZ vO (finAppend x' y)).mp (hall c0 List.mem_cons_self)
        have h1 := hall c1 (List.mem_cons_of_mem c0 List.mem_cons_self)
        obtain ⟨hz, ho⟩ := fin2_add_add_eq_one_const h0 rfl
        dsimp only [c1] at h1
        split_ifs at h1 with hr0
        · rw [oneInThreeCon_satisfiedBy] at h1
          change (x' 0).val + (finAppend x' y vZ).val + (finAppend x' y vO).val = 1 at h1
          rw [hz, ho] at h1; dsimp only [fin2Zero, fin2One] at h1
          exact decide_eq_true (by omega)
        · rw [oneInThreeCon_satisfiedBy] at h1
          change (x' 0).val + (finAppend x' y vZ).val + (finAppend x' y vZ).val = 1 at h1
          rw [hz] at h1; dsimp only [fin2Zero] at h1
          have := rhs.isLt; exact decide_eq_true (by omega) }

private def ppDefLin2_2 (rhs : Fin 2) : PPDef oneInThreeTemplate (linRel 2 2 rhs) :=
  let vX0 : Fin (2 + 3) := ⟨0, by decide⟩
  let vX1 : Fin (2 + 3) := ⟨1, by decide⟩
  let vZ  : Fin (2 + 3) := ⟨2, by decide⟩
  let vO  : Fin (2 + 3) := ⟨3, by decide⟩
  let vNx : Fin (2 + 3) := ⟨4, by decide⟩
  let c0 : CSPConstraint oneInThreeTemplate (2 + 3) := oneInThreeCon vZ vZ vO
  let cs : List (CSPConstraint oneInThreeTemplate (2 + 3)) :=
    if rhs.val = 1 then [c0, oneInThreeCon vX0 vX1 vZ]
    else [c0, oneInThreeCon vX0 vNx vZ, oneInThreeCon vNx vX1 vZ]
  { exCount := 3
    body := (⟨cs⟩ : CSPInstance oneInThreeTemplate (2 + 3))
    spec := fun x => by
      let x' : Fin 2 → Fin 2 := x
      dsimp only [linRel, finSumNat]
      have hsum2 : ((List.finRange 2).map fun t : Fin 2 => (x' t).val).sum =
          (x' 0).val + (x' 1).val := by
        rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]; simp
      change decide (((List.finRange 2).map fun t : Fin 2 => (x' t).val).sum % 2 = rhs.val) = true ↔
        ∃ y : Fin 3 → Fin 2, ({ constraints := cs } : CSPInstance oneInThreeTemplate (2 + 3)).eval
          (finAppend x' y) = true
      rw [hsum2]
      constructor
      · intro hholds
        have hmod := of_decide_eq_true hholds
        let yFn : Fin 3 → Fin 2 := fun i => match i.val with
          | 0 => fin2Zero
          | 1 => fin2One
          | _ => ⟨1 - (x' 0).val, by have := (x' 0).isLt; omega⟩
        refine ⟨yFn, (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
        have hlt0 := (x' 0).isLt; have hlt1 := (x' 1).isLt
        dsimp only [cs] at hcon
        split_ifs at hcon with hr1
        · rcases List.mem_cons.mp hcon with rfl | hcon2
          · rw [oneInThreeCon_satisfiedBy]; rfl
          · obtain rfl := List.mem_singleton.mp hcon2
            rw [oneInThreeCon_satisfiedBy]; change (x' 0).val + (x' 1).val + 0 = 1; omega
        · have hr0 : rhs.val = 0 := by have := rhs.isLt; omega
          rcases List.mem_cons.mp hcon with rfl | hcon2
          · rw [oneInThreeCon_satisfiedBy]; rfl
          · rcases List.mem_cons.mp hcon2 with rfl | hcon3
            · rw [oneInThreeCon_satisfiedBy]; change (x' 0).val + (1 - (x' 0).val) + 0 = 1; omega
            · obtain rfl := List.mem_singleton.mp hcon3
              rw [oneInThreeCon_satisfiedBy]; change (1 - (x' 0).val) + (x' 1).val + 0 = 1; omega
      · rintro ⟨y, hev⟩
        have hall := (CSPInstance.eval_eq_true_iff _ _).mp hev
        have h0 := (oneInThreeCon_satisfiedBy vZ vZ vO (finAppend x' y)).mp
          (hall c0 (by dsimp only [cs]; split_ifs <;> exact List.mem_cons_self))
        obtain ⟨hz, _⟩ := fin2_add_add_eq_one_const h0 rfl
        have hlt0 := (x' 0).isLt; have hlt1 := (x' 1).isLt
        dsimp only [cs] at hall
        split_ifs at hall with hr1
        · have h1 := (oneInThreeCon_satisfiedBy vX0 vX1 vZ (finAppend x' y)).mp
            (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
          change (x' 0).val + (x' 1).val + (finAppend x' y vZ).val = 1 at h1
          rw [hz] at h1; dsimp only [fin2Zero] at h1
          exact decide_eq_true (by omega)
        · have hr0 : rhs.val = 0 := by have := rhs.isLt; omega
          have h1 := (oneInThreeCon_satisfiedBy vX0 vNx vZ (finAppend x' y)).mp
            (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have h2 := (oneInThreeCon_satisfiedBy vNx vX1 vZ (finAppend x' y)).mp
            (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hnx1 := fin2_xor_neg_aux hz h1
          rw [hz] at h2; dsimp only [fin2Zero] at h2
          change (finAppend x' y vNx).val + (x' 1).val + 0 = 1 at h2
          change (finAppend x' y vNx).val = 1 - (x' 0).val at hnx1
          exact decide_eq_true (by omega) }

private theorem nat_bool01_prod_lt2 (a b : Nat) (ha : a < 2) (hb : b < 2) :
    a * b < 2 ∧ a * (1 - b) + (1 - a) * b < 2 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

private theorem ppDefLin2_3_fwd_arith (a0 a1 : Nat) (h0 : a0 < 2) (h1 : a1 < 2) :
    let u := 1 - a0; let v := 1 - a1; let va := (1 - a0) * a1
    let p1 := (1 - a0) * (1 - a1); let r1 := a0 * a1; let t1 := a0 * (1 - a1) + (1 - a0) * a1
    let vb := a0 * (1 - a1); let p2 := a0 * a1; let r2 := (1 - a0) * (1 - a1)
    let t2 := a0 * (1 - a1) + (1 - a0) * a1
    (0 + 0 + 1 = 1) ∧ (a0 + u + 0 = 1) ∧ (a1 + v + 0 = 1) ∧
    (a0 + p1 + va = 1) ∧ (v + r1 + va = 1) ∧ (p1 + r1 + t1 = 1) ∧
    (u + p2 + vb = 1) ∧ (a1 + r2 + vb = 1) ∧ (p2 + r2 + t2 = 1) := by
  rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl <;>
    rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ppDefLin2_3_tail_arith (a0 a1 a2 rb : Nat) (h0 : a0 < 2) (h1 : a1 < 2)
    (h2 : a2 < 2) (_hr : rb < 2) (hm : (a0 + a1 + a2) % 2 = rb) :
    let va := (1 - a0) * a1; let vb := a0 * (1 - a1)
    let ns := 1 - (a0 * (1 - a1) + (1 - a0) * a1)
    (rb = 1 → va + vb + a2 = 1) ∧ (rb ≠ 1 → va + vb + ns = 1 ∧ ns + a2 + 0 = 1) := by
  rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl <;>
    rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl <;>
    (dsimp only; refine ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩)

private theorem ppDefLin2_3_bwd_arith (a0 a1 a2 : Nat) (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) :
    ((1 - a0) * (1 - (1 - a1)) + (1 - (1 - a0)) * (1 - a1) + a2 = 1 →
      (a0 + a1 + a2) % 2 = 1) ∧
    ((1 - a0) * (1 - (1 - a1)) + (1 - (1 - a0)) * (1 - a1) + (1 - a2) = 1 →
      (a0 + a1 + a2) % 2 = 0) := by
  rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl <;>
    rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl <;>
    exact ⟨fun _ => by omega, fun _ => by omega⟩

private def ppDefLin2_3 (rhs : Fin 2) : PPDef oneInThreeTemplate (linRel 2 3 rhs) :=
  let vX0 : Fin (3 + 13) := ⟨0, by decide⟩
  let vX1 : Fin (3 + 13) := ⟨1, by decide⟩
  let vX2 : Fin (3 + 13) := ⟨2, by decide⟩
  let vU  : Fin (3 + 13) := ⟨3, by decide⟩
  let vV  : Fin (3 + 13) := ⟨4, by decide⟩
  let vZ  : Fin (3 + 13) := ⟨5, by decide⟩
  let vO  : Fin (3 + 13) := ⟨6, by decide⟩
  let vA  : Fin (3 + 13) := ⟨7, by decide⟩
  let vP1 : Fin (3 + 13) := ⟨8, by decide⟩
  let vR1 : Fin (3 + 13) := ⟨9, by decide⟩
  let vT1 : Fin (3 + 13) := ⟨10, by decide⟩
  let vB  : Fin (3 + 13) := ⟨11, by decide⟩
  let vP2 : Fin (3 + 13) := ⟨12, by decide⟩
  let vR2 : Fin (3 + 13) := ⟨13, by decide⟩
  let vT2 : Fin (3 + 13) := ⟨14, by decide⟩
  let vNs : Fin (3 + 13) := ⟨15, by decide⟩
  let base : List (CSPConstraint oneInThreeTemplate (3 + 13)) :=
    [ oneInThreeCon vZ vZ vO,
      oneInThreeCon vX0 vU vZ,
      oneInThreeCon vX1 vV vZ,
      oneInThreeCon vX0 vP1 vA,
      oneInThreeCon vV vR1 vA,
      oneInThreeCon vP1 vR1 vT1,
      oneInThreeCon vU vP2 vB,
      oneInThreeCon vX1 vR2 vB,
      oneInThreeCon vP2 vR2 vT2 ]
  let cs : List (CSPConstraint oneInThreeTemplate (3 + 13)) :=
    if rhs.val = 1 then base ++ [oneInThreeCon vA vB vX2]
    else base ++ [oneInThreeCon vA vB vNs, oneInThreeCon vNs vX2 vZ]
  { exCount := 13
    body := (⟨cs⟩ : CSPInstance oneInThreeTemplate (3 + 13))
    spec := fun x => by
      let x' : Fin 3 → Fin 2 := x
      dsimp only [linRel, finSumNat]
      have hsum3 : ((List.finRange 3).map fun t : Fin 3 => (x' t).val).sum =
          (x' 0).val + (x' 1).val + (x' 2).val := by
        rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.add_assoc]; rfl
      change decide (((List.finRange 3).map fun t : Fin 3 => (x' t).val).sum % 2 = rhs.val) = true ↔
        ∃ y : Fin 13 → Fin 2, ({ constraints := cs } : CSPInstance oneInThreeTemplate (3 + 13)).eval
          (finAppend x' y) = true
      rw [hsum3]
      constructor
      · intro hholds
        have hmod := of_decide_eq_true hholds
        let a0 := (x' 0).val; let a1 := (x' 1).val; let a2 := (x' 2).val
        let yFn : Fin 13 → Fin 2 := fun i =>
          match i.val with
          | 0 => ⟨1 - a0, by have := (x' 0).isLt; omega⟩
          | 1 => ⟨1 - a1, by have := (x' 1).isLt; omega⟩
          | 2 => fin2Zero
          | 3 => fin2One
          | 4 => ⟨(1 - a0) * a1,
              (nat_bool01_prod_lt2 (1 - a0) a1 (by have := (x' 0).isLt; omega) (x' 1).isLt).1⟩
          | 5 => ⟨(1 - a0) * (1 - a1),
              (nat_bool01_prod_lt2 (1 - a0) (1 - a1) (by have := (x' 0).isLt; omega)
                (by have := (x' 1).isLt; omega)).1⟩
          | 6 => ⟨a0 * a1, (nat_bool01_prod_lt2 a0 a1 (x' 0).isLt (x' 1).isLt).1⟩
          | 7 => ⟨a0 * (1 - a1) + (1 - a0) * a1,
              (nat_bool01_prod_lt2 a0 a1 (x' 0).isLt (x' 1).isLt).2⟩
          | 8 => ⟨a0 * (1 - a1),
              (nat_bool01_prod_lt2 a0 (1 - a1) (x' 0).isLt (by have := (x' 1).isLt; omega)).1⟩
          | 9 => ⟨a0 * a1, (nat_bool01_prod_lt2 a0 a1 (x' 0).isLt (x' 1).isLt).1⟩
          | 10 => ⟨(1 - a0) * (1 - a1),
              (nat_bool01_prod_lt2 (1 - a0) (1 - a1) (by have := (x' 0).isLt; omega)
                (by have := (x' 1).isLt; omega)).1⟩
          | 11 => ⟨a0 * (1 - a1) + (1 - a0) * a1,
              (nat_bool01_prod_lt2 a0 a1 (x' 0).isLt (x' 1).isLt).2⟩
          | _ => ⟨1 - (a0 * (1 - a1) + (1 - a0) * a1), by
              have := (nat_bool01_prod_lt2 a0 a1 (x' 0).isLt (x' 1).isLt).2; omega⟩
        refine ⟨yFn, (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
        have hf := ppDefLin2_3_fwd_arith a0 a1 (x' 0).isLt (x' 1).isLt
        have ht := ppDefLin2_3_tail_arith a0 a1 a2 rhs.val (x' 0).isLt (x' 1).isLt (x' 2).isLt rhs.isLt hmod
        have hbase_sat : con ∈ base → con.satisfiedBy (finAppend x' yFn) = true := fun hcb => by
          simp only [base, List.mem_cons, List.mem_nil_iff, or_false] at hcb
          rcases hcb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [oneInThreeCon_satisfiedBy]
          · exact hf.1
          · exact hf.2.1
          · exact hf.2.2.1
          · exact hf.2.2.2.1
          · exact hf.2.2.2.2.1
          · exact hf.2.2.2.2.2.1
          · exact hf.2.2.2.2.2.2.1
          · exact hf.2.2.2.2.2.2.2.1
          · exact hf.2.2.2.2.2.2.2.2
        dsimp only [cs] at hcon
        split_ifs at hcon with hr1
        · rcases List.mem_append.mp hcon with hcb | hct
          · exact hbase_sat hcb
          · obtain rfl := List.mem_singleton.mp hct; rw [oneInThreeCon_satisfiedBy]; exact ht.1 hr1
        · rcases List.mem_append.mp hcon with hcb | hct
          · exact hbase_sat hcb
          · rcases List.mem_cons.mp hct with rfl | hct
            · rw [oneInThreeCon_satisfiedBy]; exact (ht.2 hr1).1
            · obtain rfl := List.mem_singleton.mp hct; rw [oneInThreeCon_satisfiedBy]; exact (ht.2 hr1).2
      · rintro ⟨y, hev⟩
        have hall := (CSPInstance.eval_eq_true_iff _ _).mp hev
        have hmem_base : ∀ c ∈ base, c ∈ cs := fun c hc => by
          dsimp only [cs]; split_ifs <;> exact List.mem_append_left _ hc
        have hc0 := (oneInThreeCon_satisfiedBy vZ vZ vO (finAppend x' y)).mp
          (hall _ (hmem_base _ List.mem_cons_self))
        obtain ⟨hz, _⟩ := fin2_add_add_eq_one_const hc0 rfl
        have hc1 := (oneInThreeCon_satisfiedBy vX0 vU vZ (finAppend x' y)).mp
          (hall _ (hmem_base _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hc2 := (oneInThreeCon_satisfiedBy vX1 vV vZ (finAppend x' y)).mp
          (hall _ (hmem_base _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        have hu := fin2_xor_neg_aux hz hc1
        have hv := fin2_xor_neg_aux hz hc2
        have hA := fin2_nor_spec
          ((oneInThreeCon_satisfiedBy vX0 vP1 vA (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
          ((oneInThreeCon_satisfiedBy vV vR1 vA (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
          ((oneInThreeCon_satisfiedBy vP1 vR1 vT1 (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
        have hB := fin2_nor_spec
          ((oneInThreeCon_satisfiedBy vU vP2 vB (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
          ((oneInThreeCon_satisfiedBy vX1 vR2 vB (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
          ((oneInThreeCon_satisfiedBy vP2 vR2 vT2 (finAppend x' y)).mp
            (hall _ (hmem_base _ (by simp only [base, List.mem_cons, true_or, or_true]))))
        change (finAppend x' y vU).val = 1 - (x' 0).val at hu
        change (finAppend x' y vV).val = 1 - (x' 1).val at hv
        change (finAppend x' y vA).val = (1 - (x' 0).val) * (1 - (finAppend x' y vV).val) at hA
        change (finAppend x' y vB).val = (1 - (finAppend x' y vU).val) * (1 - (x' 1).val) at hB
        rw [hv] at hA; rw [hu] at hB
        have hbwd := ppDefLin2_3_bwd_arith (x' 0).val (x' 1).val (x' 2).val
          (x' 0).isLt (x' 1).isLt (x' 2).isLt
        dsimp only [cs] at hall
        split_ifs at hall with hr1
        · have hlast := (oneInThreeCon_satisfiedBy vA vB vX2 (finAppend x' y)).mp
            (hall _ (List.mem_append_right _ List.mem_cons_self))
          change (finAppend x' y vA).val + (finAppend x' y vB).val + (x' 2).val = 1 at hlast
          rw [hA, hB] at hlast
          exact decide_eq_true (by rw [hbwd.1 hlast, hr1])
        · have hr0 : rhs.val = 0 := by have := rhs.isLt; omega
          have hl1 := (oneInThreeCon_satisfiedBy vA vB vNs (finAppend x' y)).mp
            (hall _ (List.mem_append_right _ List.mem_cons_self))
          have hl2 := (oneInThreeCon_satisfiedBy vNs vX2 vZ (finAppend x' y)).mp
            (hall _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          change (finAppend x' y vNs).val + (x' 2).val + (finAppend x' y vZ).val = 1 at hl2
          rw [hz] at hl2
          have hns : (finAppend x' y vNs).val = 1 - (x' 2).val :=
            fin2_xor_neg_aux (x := x' 2) (nx := finAppend x' y vNs) rfl
              (by simpa [fin2Zero, Nat.add_comm] using hl2)
          change (finAppend x' y vA).val + (finAppend x' y vB).val + (finAppend x' y vNs).val = 1 at hl1
          rw [hA, hB, hns] at hl1
          exact decide_eq_true (by rw [hbwd.2 hl1, hr0]) }

private theorem linTemplate23_mem_cases {R : RelSymbol 2} (hR : R ∈ (linTemplate 2 3).rels) :
    (∃ rhs : Fin 2, R = linRel 2 0 rhs) ∨ (∃ rhs : Fin 2, R = linRel 2 1 rhs) ∨
    (∃ rhs : Fin 2, R = linRel 2 2 rhs) ∨ (∃ rhs : Fin 2, R = linRel 2 3 rhs) := by
  dsimp only [linTemplate] at hR
  obtain ⟨r, hr_mem, hrest⟩ := List.mem_flatMap.mp hR
  obtain ⟨rhs, _, rfl⟩ := List.mem_map.mp hrest
  have hr4 : r < 4 := List.mem_range.mp hr_mem
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rhs, rfl⟩
  · exact Or.inr (Or.inl ⟨rhs, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rhs, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rhs, rfl⟩))

private noncomputable def ppDefOfLin2Rel (R : RelSymbol 2) (hR : R ∈ (linTemplate 2 3).rels) :
    PPDef oneInThreeTemplate R := by
  classical
  have hc := linTemplate23_mem_cases hR
  exact if h0 : ∃ rhs, R = linRel 2 0 rhs then
      Eq.ndrec (ppDefLin2_0 h0.choose) h0.choose_spec.symm
    else if h1 : ∃ rhs, R = linRel 2 1 rhs then
      Eq.ndrec (ppDefLin2_1 h1.choose) h1.choose_spec.symm
    else if h2 : ∃ rhs, R = linRel 2 2 rhs then
      Eq.ndrec (ppDefLin2_2 h2.choose) h2.choose_spec.symm
    else
      have h3 : ∃ rhs, R = linRel 2 3 rhs := by
        rcases hc with x | x | x | x
        · exact absurd x h0
        · exact absurd x h1
        · exact absurd x h2
        · exact x
      Eq.ndrec (ppDefLin2_3 h3.choose) h3.choose_spec.symm

private theorem eq_ndrec_ppDef_exCount {d : Nat} {Γ : RelTemplate d} {R R' : RelSymbol d}
    (h : R' = R) (D : PPDef Γ R') :
    (Eq.ndrec D h).exCount = D.exCount := by
  subst h; rfl

private theorem eq_ndrec_ppDef_bodyLen {d : Nat} {Γ : RelTemplate d} {R R' : RelSymbol d}
    (h : R' = R) (D : PPDef Γ R') :
    (Eq.ndrec D h).body.constraints.length = D.body.constraints.length := by
  subst h; rfl

private theorem ppDefLin2_0_exCount (rhs : Fin 2) : (ppDefLin2_0 rhs).exCount ≤ 1 := by
  dsimp only [ppDefLin2_0]; split_ifs <;> simp

private theorem ppDefLin2_0_bodyLen (rhs : Fin 2) :
    (ppDefLin2_0 rhs).body.constraints.length ≤ 1 := by
  dsimp only [ppDefLin2_0]
  by_cases h0 : rhs.val = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]; simp
  · rw [dite_eq_right_of_eq_false (eq_false h0)]; simp

private theorem ppDefLin2_1_bodyLen (rhs : Fin 2) :
    (ppDefLin2_1 rhs).body.constraints.length ≤ 2 := by
  dsimp only [ppDefLin2_1, linRel]; split_ifs <;>
    (simp only [List.length_cons, List.length_nil]; decide)

private theorem ppDefLin2_2_bodyLen (rhs : Fin 2) :
    (ppDefLin2_2 rhs).body.constraints.length ≤ 3 := by
  dsimp only [ppDefLin2_2, linRel]; split_ifs <;>
    (simp only [List.length_cons, List.length_nil]; decide)

private theorem ppDefLin2_3_bodyLen (rhs : Fin 2) :
    (ppDefLin2_3 rhs).body.constraints.length ≤ 11 := by
  dsimp only [ppDefLin2_3, linRel]; split_ifs <;>
    (simp only [List.length_append, List.length_cons, List.length_nil]; decide)

/-- **Primitive-Positive Definition of `CSP(LIN_2)` (`arity ≤ 3`) in `1-in-3 SAT`
(`oneInThree_ppDefines_lin2`):** `oneInThreeTemplate` `pp`-defines every relation of
`linTemplate 2 3` with at most `13` existential variables and `11` gadget constraints per relation. -/
noncomputable def oneInThree_ppDefines_lin2 :
    PPDefTemplate (linTemplate 2 3) oneInThreeTemplate where
  defOf := ppDefOfLin2Rel
  maxExCount := 13
  exCount_le := fun R hR => by
    dsimp only [ppDefOfLin2Rel]
    by_cases h0 : ∃ rhs, R = linRel 2 0 rhs
    · rw [dite_eq_left_of_eq_true (eq_true h0), eq_ndrec_ppDef_exCount]
      exact le_trans (ppDefLin2_0_exCount _) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false h0)]
      by_cases h1 : ∃ rhs, R = linRel 2 1 rhs
      · rw [dite_eq_left_of_eq_true (eq_true h1), eq_ndrec_ppDef_exCount]
        exact (by decide : 2 ≤ 13)
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases h2 : ∃ rhs, R = linRel 2 2 rhs
        · rw [dite_eq_left_of_eq_true (eq_true h2), eq_ndrec_ppDef_exCount]
          exact (by decide : 3 ≤ 13)
        · rw [dite_eq_right_of_eq_false (eq_false h2), eq_ndrec_ppDef_exCount]
          exact le_refl 13
  maxBodyLen := 11
  bodyLen_le := fun R hR => by
    dsimp only [ppDefOfLin2Rel]
    by_cases h0 : ∃ rhs, R = linRel 2 0 rhs
    · rw [dite_eq_left_of_eq_true (eq_true h0), eq_ndrec_ppDef_bodyLen]
      exact le_trans (ppDefLin2_0_bodyLen _) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false h0)]
      by_cases h1 : ∃ rhs, R = linRel 2 1 rhs
      · rw [dite_eq_left_of_eq_true (eq_true h1), eq_ndrec_ppDef_bodyLen]
        exact le_trans (ppDefLin2_1_bodyLen _) (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases h2 : ∃ rhs, R = linRel 2 2 rhs
        · rw [dite_eq_left_of_eq_true (eq_true h2), eq_ndrec_ppDef_bodyLen]
          exact le_trans (ppDefLin2_2_bodyLen _) (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false h2), eq_ndrec_ppDef_bodyLen]
          exact ppDefLin2_3_bodyLen _

/-- **`1-in-3 SAT` Admits No Semilattice, Majority, Near-Unanimity, or Maltsev Polymorphism
(`oneInThreeTemplate_no_majority_no_maltsev`):** excludes every bounded-width and affine-Maltsev
clone condition on `oneInThreeTemplate`. -/
theorem oneInThreeTemplate_no_majority_no_maltsev :
    ¬ HasSemilattice oneInThreeTemplate ∧
    ¬ HasMajority oneInThreeTemplate ∧
    ¬ HasMaltsev oneInThreeTemplate ∧
    ∀ k : Nat, ¬ HasNearUnanimity k oneInThreeTemplate := by
  refine ⟨oneInThreeTemplate_no_semilattice, oneInThreeTemplate_no_majority,
    oneInThreeTemplate_no_maltsev, fun k ⟨f, hnu, hpoly⟩ => ?_⟩
  exact linTemplate_no_nearUnanimity (p := 2) (k := 3) (by decide) (by decide) k
    ⟨f, hnu, ppDef_preserves_polymorphism oneInThree_ppDefines_lin2 hpoly⟩

/-! ## Section 2: `cnfToOneInThreeCSP` & Degree-Bounded `{0,1}` Witness Polynomials -/

/-- Uniform per-clause auxiliary variable slot count for `cnfToOneInThreeCSP F`. -/
def cnfOneInThreeSlot {M : Nat} (F : CNF M) : Nat :=
  5 * max 2 (cnfMaxLen F)

/-- Total variable count of `cnfToOneInThreeCSP F`. -/
def cnfOneInThreeVarCount {M : Nat} (F : CNF M) : Nat :=
  2 * M + 2 + F.length * cnfOneInThreeSlot F

private def oPosVar {M : Nat} {F : CNF M} (i : Fin M) : Fin (cnfOneInThreeVarCount F) :=
  ⟨i.val, by dsimp only [cnfOneInThreeVarCount]; omega⟩

private def oNegVar {M : Nat} {F : CNF M} (i : Fin M) : Fin (cnfOneInThreeVarCount F) :=
  ⟨M + i.val, by dsimp only [cnfOneInThreeVarCount]; omega⟩

private def oZeroVar {M : Nat} (F : CNF M) : Fin (cnfOneInThreeVarCount F) :=
  ⟨2 * M, by dsimp only [cnfOneInThreeVarCount]; omega⟩

private def oOneVar {M : Nat} (F : CNF M) : Fin (cnfOneInThreeVarCount F) :=
  ⟨2 * M + 1, by dsimp only [cnfOneInThreeVarCount]; omega⟩

private def oAuxVar {M : Nat} {F : CNF M} (ci : Fin F.length) (off : Nat)
    (hoff : off < cnfOneInThreeSlot F) : Fin (cnfOneInThreeVarCount F) :=
  ⟨2 * M + 2 + ci.val * cnfOneInThreeSlot F + off, by
    dsimp only [cnfOneInThreeVarCount]
    have hci : ci.val + 1 ≤ F.length := ci.isLt
    calc 2 * M + 2 + ci.val * cnfOneInThreeSlot F + off
        < 2 * M + 2 + ci.val * cnfOneInThreeSlot F + cnfOneInThreeSlot F := Nat.add_lt_add_left hoff _
      _ = 2 * M + 2 + (ci.val + 1) * cnfOneInThreeSlot F := by ring
      _ ≤ 2 * M + 2 + F.length * cnfOneInThreeSlot F :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hci) _⟩

private def oLitVar {M : Nat} (F : CNF M) (l : Lit M) : Fin (cnfOneInThreeVarCount F) :=
  if l.sign then oPosVar l.var else oNegVar l.var

private theorem cnfMaxLen_clause_le {M : Nat} (F : CNF M) {c : Clause M} (hc : c ∈ F) :
    c.length ≤ cnfMaxLen F := by
  have hgen : ∀ (cs : CNF M) (init : Nat),
      init ≤ cs.foldl (fun acc d => max acc d.length) init ∧
      ∀ d ∈ cs, d.length ≤ cs.foldl (fun acc e => max acc e.length) init := by
    intro cs; induction cs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons d rest ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init d.length)
        refine ⟨le_trans (le_max_left _ _) h1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hmem
        · exact le_trans (le_max_right _ _) h1
        · exact h2 e hmem
  exact (hgen F 0).2 c hc

private def orChainConstraints {M : Nat} (F : CNF M) (ci : Fin F.length)
    (acc : Fin (cnfOneInThreeVarCount F)) (idx : Nat) :
    (ls : List (Lit M)) → 5 * (idx + ls.length) + 3 ≤ cnfOneInThreeSlot F →
      List (CSPConstraint oneInThreeTemplate (cnfOneInThreeVarCount F)) ×
      Fin (cnfOneInThreeVarCount F)
  | [], _ => ([], acc)
  | l :: ls, h =>
      have hls : (l :: ls).length = ls.length + 1 := rfl
      let nw := oAuxVar ci (5 * idx) (by omega)
      let p  := oAuxVar ci (5 * idx + 1) (by omega)
      let r  := oAuxVar ci (5 * idx + 2) (by omega)
      let t  := oAuxVar ci (5 * idx + 3) (by omega)
      let w  := oAuxVar ci (5 * idx + 4) (by omega)
      let recRes := orChainConstraints F ci w (idx + 1) ls (by omega)
      ([oneInThreeCon acc p nw, oneInThreeCon (oLitVar F l) r nw,
        oneInThreeCon p r t, oneInThreeCon nw w (oZeroVar F)] ++ recRes.1, recRes.2)

private def clauseOneInThreeConstraints {M : Nat} (F : CNF M) (ci : Fin F.length) :
    List (CSPConstraint oneInThreeTemplate (cnfOneInThreeVarCount F)) :=
  match F[ci.val] with
  | [] => [oneInThreeCon (oZeroVar F) (oZeroVar F) (oZeroVar F)]
  | [l] => [oneInThreeCon (oLitVar F l) (oZeroVar F) (oZeroVar F)]
  | l0 :: l1 :: rest =>
      if hbd : 5 * (0 + rest.length) + 3 ≤ cnfOneInThreeSlot F then
        let res := orChainConstraints F ci (oLitVar F l0) 0 rest hbd
        let p := oAuxVar ci (5 * rest.length) (by omega)
        let r := oAuxVar ci (5 * rest.length + 1) (by omega)
        let t := oAuxVar ci (5 * rest.length + 2) (by omega)
        res.1 ++ [oneInThreeCon res.2 p (oZeroVar F),
          oneInThreeCon (oLitVar F l1) r (oZeroVar F), oneInThreeCon p r t]
      else []

private theorem clauseOneInThreeConstraints_bd {M : Nat} (F : CNF M) (ci : Fin F.length)
    {l0 l1 : Lit M} {rest : List (Lit M)} (heq : F[ci.val] = l0 :: l1 :: rest) :
    5 * (0 + rest.length) + 3 ≤ cnfOneInThreeSlot F := by
  have hc_le : F[ci.val].length ≤ max 2 (cnfMaxLen F) :=
    le_trans (cnfMaxLen_clause_le F (List.getElem_mem ci.isLt)) (le_max_right _ _)
  rw [heq, List.length_cons, List.length_cons] at hc_le
  dsimp only [cnfOneInThreeSlot]; omega

/-- **CNF-to-`1-in-3 SAT` Gadget Compiler (`cnfToOneInThreeCSP`):**
compiles any propositional CNF `F : CNF M` into a linear-size equisatisfiable `CSP(oneInThreeTemplate)`
instance. -/
def cnfToOneInThreeCSP {M : Nat} (F : CNF M) :
    CSPInstance oneInThreeTemplate (cnfOneInThreeVarCount F) where
  constraints :=
    oneInThreeCon (oZeroVar F) (oZeroVar F) (oOneVar F) ::
    ((List.finRange M).map (fun i => oneInThreeCon (oPosVar i) (oNegVar i) (oZeroVar F)) ++
     (List.finRange F.length).flatMap (clauseOneInThreeConstraints F))

/-- Constraint-count bound for `cnfToOneInThreeCSP F`. -/
theorem cnfToOneInThreeCSP_constraints_length_le {M : Nat} (F : CNF M) :
    (cnfToOneInThreeCSP F).constraints.length ≤ 1 + M + F.length * (4 * max 2 (cnfMaxLen F)) := by
  dsimp only [cnfToOneInThreeCSP]
  rw [List.length_cons, List.length_append, List.length_map, List.length_finRange]
  have hchain_len : ∀ (ci : Fin F.length) (acc : Fin (cnfOneInThreeVarCount F))
      (idx : Nat) (ls : List (Lit M)) (h : 5 * (idx + ls.length) + 3 ≤ cnfOneInThreeSlot F),
      (orChainConstraints F ci acc idx ls h).1.length ≤ 4 * ls.length := by
    intro ci acc idx ls
    induction ls generalizing acc idx with
    | nil => intro _; simp [orChainConstraints]
    | cons l rest ih =>
        intro h
        dsimp only [orChainConstraints]
        rw [List.length_append, List.length_cons, List.length_cons, List.length_cons,
          List.length_cons, List.length_nil, List.length_cons]
        have h1 := ih (oAuxVar ci (5 * idx + 4) (by rw [List.length_cons] at h; omega))
          (idx + 1) (by rw [List.length_cons] at h; omega)
        omega
  have hcl_len : ∀ ci : Fin F.length,
      (clauseOneInThreeConstraints F ci).length ≤ 4 * max 2 (cnfMaxLen F) := by
    intro ci
    dsimp only [clauseOneInThreeConstraints]
    have hc_le : F[ci.val].length ≤ max 2 (cnfMaxLen F) :=
      le_trans (cnfMaxLen_clause_le F (List.getElem_mem ci.isLt)) (le_max_right _ _)
    rcases heq : F[ci.val] with _ | ⟨l0, tail⟩
    · simp; have : 2 ≤ max 2 (cnfMaxLen F) := le_max_left _ _; omega
    · rcases tail with _ | ⟨l1, rest⟩
      · simp; have : 2 ≤ max 2 (cnfMaxLen F) := le_max_left _ _; omega
      · have hbd := clauseOneInThreeConstraints_bd F ci heq
        simp only [hbd, ↓reduceDIte, List.length_append, List.length_cons, List.length_nil]
        have h1 := hchain_len ci (oLitVar F l0) 0 rest hbd
        have hlen : rest.length + 2 ≤ max 2 (cnfMaxLen F) := by
          have := hc_le
          rw [heq, List.length_cons, List.length_cons] at this
          exact this
        omega
  have hflat : ((List.finRange F.length).flatMap (clauseOneInThreeConstraints F)).length ≤
      F.length * (4 * max 2 (cnfMaxLen F)) := by
    have hgo : ∀ xs : List (Fin F.length),
        (xs.flatMap (clauseOneInThreeConstraints F)).length ≤ xs.length * (4 * max 2 (cnfMaxLen F)) := by
      intro xs; induction xs with
      | nil => simp
      | cons ci rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have := hcl_len ci; omega
    have h1 := hgo (List.finRange F.length)
    rwa [List.length_finRange] at h1
  omega

/-- Generic polymorphic gadget evaluator building the `{0, 1}` witness table `Fin (cnfOneInThreeVarCount F) → α`
and clause auxiliary lists for any ring/polynomial type `α`. -/
private def orChainOut {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (litVal : Lit M → α) (acc : α) : List (Lit M) → α
  | [] => acc
  | l :: ls =>
      let pl := litVal l
      let nw := mul (sub o acc) (sub o pl)
      let w  := sub o nw
      orChainOut z o add mul sub litVal w ls

private def orChainValAt {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (litVal : Lit M → α) (acc : α) : List (Lit M) → Nat → α
  | [], _ => z
  | l :: ls, k =>
      let pl := litVal l
      let nw := mul (sub o acc) (sub o pl)
      let p  := mul (sub o acc) pl
      let r  := mul acc (sub o pl)
      let t  := add (mul acc pl) nw
      let w  := sub o nw
      if k < 5 then
        match k with
        | 0 => nw
        | 1 => p
        | 2 => r
        | 3 => t
        | _ => w
      else orChainValAt z o add mul sub litVal w ls (k - 5)

private def clauseAuxValAt {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (litVal : Lit M → α) : Clause M → Nat → α
  | [], _ => z
  | [_], _ => z
  | l0 :: l1 :: rest, off =>
      if off < 5 * rest.length then
        orChainValAt z o add mul sub litVal (litVal l0) rest off
      else
        let accFin := orChainOut z o add mul sub litVal (litVal l0) rest
        match off - 5 * rest.length with
        | 0 => sub o accFin
        | 1 => sub o (litVal l1)
        | 2 => mul accFin (litVal l1)
        | _ => z

private theorem orChainOut_congr {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (f g : Lit M → α) (acc : α) :
    ∀ ls : List (Lit M), (∀ l ∈ ls, f l = g l) →
      orChainOut z o add mul sub f acc ls = orChainOut z o add mul sub g acc ls
  | [], _ => rfl
  | l :: ls, h => by
      dsimp only [orChainOut]
      rw [h l List.mem_cons_self]
      exact orChainOut_congr z o add mul sub f g _ ls fun l' hl' => h l' (List.mem_cons_of_mem l hl')

private theorem orChainValAt_congr {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (f g : Lit M → α) (acc : α) :
    ∀ (ls : List (Lit M)) (k : Nat), (∀ l ∈ ls, f l = g l) →
      orChainValAt z o add mul sub f acc ls k = orChainValAt z o add mul sub g acc ls k
  | [], _, _ => rfl
  | l :: ls, k, h => by
      dsimp only [orChainValAt]
      rw [h l List.mem_cons_self]
      split_ifs
      · rfl
      · exact orChainValAt_congr z o add mul sub f g _ ls (k - 5)
          fun l' hl' => h l' (List.mem_cons_of_mem l hl')

private theorem clauseAuxValAt_congr {M : Nat} {α : Type} (z o : α) (add mul sub : α → α → α)
    (f g : Lit M → α) (c : Clause M) (off : Nat) (h : ∀ l ∈ c, f l = g l) :
    clauseAuxValAt z o add mul sub f c off = clauseAuxValAt z o add mul sub g c off := by
  cases c with
  | nil => rfl
  | cons l0 tail =>
      cases tail with
      | nil => rfl
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          have h0 : f l0 = g l0 := h l0 List.mem_cons_self
          have h1 : f l1 = g l1 := h l1 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hr : ∀ l ∈ rest, f l = g l := fun l hl =>
            h l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
          rw [h0]
          split_ifs
          · exact orChainValAt_congr z o add mul sub f g (g l0) rest off hr
          · rw [orChainOut_congr z o add mul sub f g (g l0) rest hr, h1]

private theorem orChainOut_map {M : Nat} {α β : Type} (φ : α → β)
    (zα oα : α) (addα mulα subα : α → α → α)
    (zβ oβ : β) (addβ mulβ subβ : β → β → β)
    (litα : Lit M → α) (litβ : Lit M → β)
    (ho : φ oα = oβ)
    (hmul : ∀ x y, φ (mulα x y) = mulβ (φ x) (φ y))
    (hsub : ∀ x y, φ (subα x y) = subβ (φ x) (φ y))
    (hlit : ∀ l, φ (litα l) = litβ l) (acc : α) (ls : List (Lit M)) :
    φ (orChainOut zα oα addα mulα subα litα acc ls) =
      orChainOut zβ oβ addβ mulβ subβ litβ (φ acc) ls := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l rest ih =>
      dsimp only [orChainOut]
      rw [ih, hsub, hmul, hsub, hsub, ho, hlit]

private theorem orChainValAt_map {M : Nat} {α β : Type} (φ : α → β)
    (zα oα : α) (addα mulα subα : α → α → α)
    (zβ oβ : β) (addβ mulβ subβ : β → β → β)
    (litα : Lit M → α) (litβ : Lit M → β)
    (hz : φ zα = zβ) (ho : φ oα = oβ)
    (hadd : ∀ x y, φ (addα x y) = addβ (φ x) (φ y))
    (hmul : ∀ x y, φ (mulα x y) = mulβ (φ x) (φ y))
    (hsub : ∀ x y, φ (subα x y) = subβ (φ x) (φ y))
    (hlit : ∀ l, φ (litα l) = litβ l) (acc : α) (ls : List (Lit M)) (k : Nat) :
    φ (orChainValAt zα oα addα mulα subα litα acc ls k) =
      orChainValAt zβ oβ addβ mulβ subβ litβ (φ acc) ls k := by
  induction ls generalizing acc k with
  | nil => exact hz
  | cons l rest ih =>
      dsimp only [orChainValAt]
      split_ifs
      · match k with
        | 0 => simp [hmul, hsub, ho, hlit]
        | 1 => simp [hmul, hsub, ho, hlit]
        | 2 => simp [hmul, hsub, ho, hlit]
        | 3 => simp [hadd, hmul, hsub, ho, hlit]
        | _ + 4 => simp [hsub, hmul, ho, hlit]
      · rw [ih]; simp [hsub, hmul, ho, hlit]

private theorem clauseAuxValAt_map {M : Nat} {α β : Type} (φ : α → β)
    (zα oα : α) (addα mulα subα : α → α → α)
    (zβ oβ : β) (addβ mulβ subβ : β → β → β)
    (litα : Lit M → α) (litβ : Lit M → β)
    (hz : φ zα = zβ) (ho : φ oα = oβ)
    (hadd : ∀ x y, φ (addα x y) = addβ (φ x) (φ y))
    (hmul : ∀ x y, φ (mulα x y) = mulβ (φ x) (φ y))
    (hsub : ∀ x y, φ (subα x y) = subβ (φ x) (φ y))
    (hlit : ∀ l, φ (litα l) = litβ l) (c : Clause M) (off : Nat) :
    φ (clauseAuxValAt zα oα addα mulα subα litα c off) =
      clauseAuxValAt zβ oβ addβ mulβ subβ litβ c off := by
  cases c with
  | nil => exact hz
  | cons l0 tail =>
      cases tail with
      | nil => exact hz
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          by_cases hoff : off < 5 * rest.length
          · simp only [hoff, ↓reduceIte]
            rw [orChainValAt_map φ zα oα addα mulα subα zβ oβ addβ mulβ subβ litα litβ
              hz ho hadd hmul hsub hlit, hlit]
          · simp only [hoff, ↓reduceIte]
            have hout := orChainOut_map φ zα oα addα mulα subα zβ oβ addβ mulβ subβ litα litβ
              ho hmul hsub hlit (litα l0) rest
            rw [hlit] at hout
            rcases (off - 5 * rest.length) with _ | _ | _ | m
            · simp [hsub, ho, hout]
            · simp [hsub, ho, hlit]
            · simp [hmul, hout, hlit]
            · exact hz

private theorem nat_bool_or_eq (b1 b2 : Nat) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1) :
    let nw := (1 - b1) * (1 - b2)
    let p  := (1 - b1) * b2
    let r  := b1 * (1 - b2)
    let t  := b1 * b2 + nw
    let w  := 1 - nw
    (w = 0 ∨ w = 1) ∧ (nw = 0 ∨ nw = 1) ∧ (p = 0 ∨ p = 1) ∧ (r = 0 ∨ r = 1) ∧ (t = 0 ∨ t = 1) ∧
    (b1 + p + nw = 1) ∧ (b2 + r + nw = 1) ∧ (p + r + t = 1) ∧ (nw + w + 0 = 1) ∧
    (w = if b1 = 1 ∨ b2 = 1 then 1 else 0) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private noncomputable def oneInThreeBoolWitness {M : Nat} (F : CNF M) (a : Assignment M) :
    Fin (cnfOneInThreeVarCount F) → Fin 2 := fun w =>
  if hw0 : w.val < M then if a ⟨w.val, hw0⟩ then fin2One else fin2Zero
  else if hw1 : w.val < 2 * M then if a ⟨w.val - M, by omega⟩ then fin2Zero else fin2One
  else if _hwz : w.val = 2 * M then fin2Zero
  else if _hwo : w.val = 2 * M + 1 then fin2One
  else
    let rest := w.val - (2 * M + 2)
    let ci := rest / cnfOneInThreeSlot F
    let off := rest % cnfOneInThreeSlot F
    if hci : ci < F.length then
      let v := clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
        (fun l => if l.eval a then 1 else 0) F[ci] off
      if v = 1 then fin2One else fin2Zero
    else fin2Zero

private theorem oneInThreeBoolWitness_oZero {M : Nat} (F : CNF M) (a : Assignment M) :
    oneInThreeBoolWitness F a (oZeroVar F) = fin2Zero := by
  dsimp only [oneInThreeBoolWitness, oZeroVar]
  have h1 : ¬ (2 * M < M) := by omega
  have h2 : ¬ (2 * M < 2 * M) := by omega
  simp [h1]

private theorem oneInThreeBoolWitness_oOne {M : Nat} (F : CNF M) (a : Assignment M) :
    oneInThreeBoolWitness F a (oOneVar F) = fin2One := by
  dsimp only [oneInThreeBoolWitness, oOneVar]
  have h1 : ¬ (2 * M + 1 < M) := by omega
  have h2 : ¬ (2 * M + 1 < 2 * M) := by omega
  have h3 : ¬ (2 * M + 1 = 2 * M) := by omega
  simp [h1, h2]

private theorem oneInThreeBoolWitness_oPos {M : Nat} (F : CNF M) (a : Assignment M) (i : Fin M) :
    (oneInThreeBoolWitness F a (oPosVar i)).val = if a i then 1 else 0 := by
  dsimp only [oneInThreeBoolWitness, oPosVar]
  simp only [i.isLt, ↓reduceDIte]
  cases a i <;> rfl

private theorem oneInThreeBoolWitness_oNeg {M : Nat} (F : CNF M) (a : Assignment M) (i : Fin M) :
    (oneInThreeBoolWitness F a (oNegVar i)).val = if a i then 0 else 1 := by
  dsimp only [oneInThreeBoolWitness, oNegVar]
  have h1 : ¬ (M + i.val < M) := by omega
  have h2 : M + i.val < 2 * M := by omega
  simp only [h1, ↓reduceDIte, h2]
  have heq : (⟨M + i.val - M, by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
  rw [heq]; cases a i <;> rfl

private theorem oneInThreeBoolWitness_oLit {M : Nat} (F : CNF M) (a : Assignment M) (l : Lit M) :
    (oneInThreeBoolWitness F a (oLitVar F l)).val = if l.eval a then 1 else 0 := by
  dsimp only [oLitVar, Lit.eval]
  by_cases hs : l.sign = true
  · simp only [hs, ↓reduceIte, oneInThreeBoolWitness_oPos]
    cases a l.var <;> simp
  · have hsf : l.sign = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, oneInThreeBoolWitness_oNeg]
    cases a l.var <;> simp

private theorem orChain_nat_bool01 {M : Nat} (a : Assignment M) :
    ∀ (acc : Nat) (ls : List (Lit M)) (k : Nat), (acc = 0 ∨ acc = 1) →
    (orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) acc ls = 0 ∨
     orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) acc ls = 1) ∧
    (orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) acc ls k = 0 ∨
     orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) acc ls k = 1) := by
  intro acc ls
  induction ls generalizing acc with
  | nil => intro k ha; exact ⟨ha, Or.inl rfl⟩
  | cons l rest ih =>
      intro k ha
      have hl : (if l.eval a then 1 else 0) = 0 ∨ (if l.eval a then 1 else 0) = 1 := by
        cases l.eval a <;> simp
      have hstep := nat_bool_or_eq acc (if l.eval a then 1 else 0) ha hl
      have hrec_o := (ih _ 0 hstep.1).1
      have hrec_v := (ih _ (k - 5) hstep.1).2
      refine ⟨hrec_o, ?_⟩
      dsimp only [orChainValAt]
      by_cases hlt : k < 5
      · simp only [hlt, ↓reduceIte]
        rcases k with _ | _ | _ | _ | m
        · exact hstep.2.1
        · exact hstep.2.2.1
        · exact hstep.2.2.2.1
        · exact hstep.2.2.2.2.1
        · exact hstep.1
      · simp only [hlt, ↓reduceIte]
        exact hrec_v

private theorem clauseAuxValAt_nat_bool01 {M : Nat} (a : Assignment M) (c : Clause M) (k : Nat) :
    clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) c k = 0 ∨
    clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) c k = 1 := by
  cases c with
  | nil => exact Or.inl rfl
  | cons l0 tail =>
      cases tail with
      | nil => exact Or.inl rfl
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          have hl0 : (if l0.eval a then 1 else 0) = 0 ∨ (if l0.eval a then 1 else 0) = 1 := by
            cases l0.eval a <;> simp
          have hl1 : (if l1.eval a then 1 else 0) = 0 ∨ (if l1.eval a then 1 else 0) = 1 := by
            cases l1.eval a <;> simp
          have hc := orChain_nat_bool01 a (if l0.eval a then 1 else 0) rest k hl0
          by_cases hlt : k < 5 * rest.length
          · simp only [hlt, ↓reduceIte]; exact hc.2
          · simp only [hlt, ↓reduceIte]
            rcases hc.1 with hc1 | hc1 <;> rcases hl1 with hl1_eq | hl1_eq <;>
              rcases (k - 5 * rest.length) with _ | _ | _ | m
            all_goals simp [hc1, hl1_eq]

private theorem nat_cast_orChain_step (R : Type) [CommRing R] (a b : Nat)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (((1 - a) * (1 - b) : Nat) : R) = (1 - (a : R)) * (1 - (b : R)) ∧
    (((1 - a) * b : Nat) : R) = (1 - (a : R)) * (b : R) ∧
    ((a * (1 - b) : Nat) : R) = (a : R) * (1 - (b : R)) ∧
    ((a * b + (1 - a) * (1 - b) : Nat) : R) = (a : R) * (b : R) + (1 - (a : R)) * (1 - (b : R)) ∧
    ((1 - (1 - a) * (1 - b) : Nat) : R) = 1 - (1 - (a : R)) * (1 - (b : R)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem nat_cast_clauseAux_tail (R : Type) [CommRing R] (a b : Nat)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((1 - a : Nat) : R) = 1 - (a : R) ∧
    ((1 - b : Nat) : R) = 1 - (b : R) ∧
    ((a * b : Nat) : R) = (a : R) * (b : R) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem clauseAuxValAt_nat_cast (R : Type) [CommRing R] {M : Nat}
    (a : Assignment M) (c : Clause M) (off : Nat) :
    ((clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) c off : Nat) : R) =
    clauseAuxValAt (0 : R) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then (1 : R) else 0) c off := by
  have hchain : ∀ (acc : Nat) (ls : List (Lit M)) (k : Nat), acc = 0 ∨ acc = 1 →
      ((orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
        (fun l => if l.eval a then 1 else 0) acc ls : Nat) : R) =
        orChainOut (0 : R) 1 (· + ·) (· * ·) (· - ·)
          (fun l => if l.eval a then (1 : R) else 0) (acc : R) ls ∧
      ((orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
        (fun l => if l.eval a then 1 else 0) acc ls k : Nat) : R) =
        orChainValAt (0 : R) 1 (· + ·) (· * ·) (· - ·)
          (fun l => if l.eval a then (1 : R) else 0) (acc : R) ls k := by
    intro acc ls
    induction ls generalizing acc with
    | nil => intro k _; exact ⟨rfl, Nat.cast_zero⟩
    | cons l rest ih =>
        intro k ha
        have hl : (if l.eval a then 1 else 0) = 0 ∨ (if l.eval a then 1 else 0) = 1 := by
          cases l.eval a <;> simp
        have hst := nat_bool_or_eq acc (if l.eval a then 1 else 0) ha hl
        have hc := nat_cast_orChain_step R acc (if l.eval a then 1 else 0) ha hl
        have hrec := ih _ (k - 5) hst.1
        dsimp only [orChainOut, orChainValAt] at hrec ⊢
        rw [hc.2.2.2.2] at hrec
        have hcast_lit : ((if l.eval a then (1 : Nat) else 0 : Nat) : R) =
            if l.eval a then (1 : R) else 0 := by cases l.eval a <;> simp
        refine ⟨by simpa only [hcast_lit] using hrec.1, ?_⟩
        by_cases hlt : k < 5
        · simp only [hlt, ↓reduceIte]
          rcases k with _ | _ | _ | _ | k
          · simpa only [hcast_lit] using hc.1
          · simpa only [hcast_lit] using hc.2.1
          · simpa only [hcast_lit] using hc.2.2.1
          · simpa only [hcast_lit] using hc.2.2.2.1
          · simpa only [hcast_lit] using hc.2.2.2.2
        · simp only [hlt, ↓reduceIte]
          simpa only [hcast_lit] using hrec.2
  cases c with
  | nil => exact Nat.cast_zero
  | cons l0 tail =>
      cases tail with
      | nil => exact Nat.cast_zero
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          have hl0 : (if l0.eval a then 1 else 0) = 0 ∨ (if l0.eval a then 1 else 0) = 1 := by
            cases l0.eval a <;> simp
          have hl1 : (if l1.eval a then 1 else 0) = 0 ∨ (if l1.eval a then 1 else 0) = 1 := by
            cases l1.eval a <;> simp
          have hc := hchain (if l0.eval a then 1 else 0) rest off hl0
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc
          by_cases hoff : off < 5 * rest.length
          · simp only [hoff, ↓reduceIte]; exact hc.2
          · simp only [hoff, ↓reduceIte]
            have hacc01 := (orChain_nat_bool01 a (if l0.eval a then 1 else 0) rest off hl0).1
            have htl := nat_cast_clauseAux_tail R
              (orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
                (fun l => if l.eval a then 1 else 0) (if l0.eval a then 1 else 0) rest)
              (if l1.eval a then 1 else 0) hacc01 hl1
            rw [← hc.1]
            have hcast1 : ((if l1.eval a then (1 : Nat) else 0 : Nat) : R) =
                if l1.eval a then (1 : R) else 0 := by cases l1.eval a <;> simp
            rcases (off - 5 * rest.length) with _ | _ | _ | m
            · exact htl.1
            · simpa only [hcast1] using htl.2.1
            · simpa only [hcast1] using htl.2.2
            · exact Nat.cast_zero

private theorem oneInThreeBoolWitness_oAux {M : Nat} (F : CNF M) (a : Assignment M)
    (ci : Fin F.length) (off : Nat) (hoff : off < cnfOneInThreeSlot F) :
    let v := clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·)
      (fun l => if l.eval a then 1 else 0) (F[ci.val]'ci.isLt) off
    v ≤ 1 ∧ (oneInThreeBoolWitness F a (oAuxVar ci off hoff)).val = v := by
  have hv01 := clauseAuxValAt_nat_bool01 a (F[ci.val]'ci.isLt) off
  refine ⟨by rcases hv01 with h0 | h1 <;> omega, ?_⟩
  dsimp only [oneInThreeBoolWitness, oAuxVar]
  have h1 : ¬ (2 * M + 2 + ci.val * cnfOneInThreeSlot F + off < M) := by omega
  have h2 : ¬ (2 * M + 2 + ci.val * cnfOneInThreeSlot F + off < 2 * M) := by omega
  have h3 : ¬ (2 * M + 2 + ci.val * cnfOneInThreeSlot F + off = 2 * M) := by omega
  have h4 : ¬ (2 * M + 2 + ci.val * cnfOneInThreeSlot F + off = 2 * M + 1) := by omega
  have hsub : 2 * M + 2 + ci.val * cnfOneInThreeSlot F + off - (2 * M + 2) =
      ci.val * cnfOneInThreeSlot F + off := by omega
  have hpos : 0 < cnfOneInThreeSlot F := by dsimp only [cnfOneInThreeSlot]; omega
  have hdiv : (ci.val * cnfOneInThreeSlot F + off) / cnfOneInThreeSlot F = ci.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have hmod : (ci.val * cnfOneInThreeSlot F + off) % cnfOneInThreeSlot F = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  simp only [h1, ↓reduceDIte, h2, h3, h4, hsub, hdiv, hmod, ci.isLt, ↓reduceDIte]
  rcases hv01 with h0 | h1 <;> simp [*, fin2Zero, fin2One]

private theorem clauseOneInThreeConstraints_sat {M : Nat} (F : CNF M) (ci : Fin F.length)
    (a : Assignment M) (hsat : (F[ci.val]'ci.isLt).eval a = true) :
    ∀ con ∈ clauseOneInThreeConstraints F ci,
      con.satisfiedBy (oneInThreeBoolWitness F a) = true := by
  let litN := fun l : Lit M => if l.eval a then (1 : Nat) else 0
  have hchain : ∀ (acc : Fin (cnfOneInThreeVarCount F)) (idx : Nat) (ls : List (Lit M))
      (hbd : 5 * (idx + ls.length) + 3 ≤ cnfOneInThreeSlot F) (acc0 : Nat),
      acc0 = 0 ∨ acc0 = 1 →
      (oneInThreeBoolWitness F a acc).val = acc0 →
      (∀ (off : Nat) (hoff : off < cnfOneInThreeSlot F),
        5 * idx ≤ off → off < 5 * (idx + ls.length) →
        clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (F[ci.val]'ci.isLt) off =
          orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN acc0 ls (off - 5 * idx)) →
      (∀ con ∈ (orChainConstraints F ci acc idx ls hbd).1,
        con.satisfiedBy (oneInThreeBoolWitness F a) = true) ∧
      (oneInThreeBoolWitness F a (orChainConstraints F ci acc idx ls hbd).2).val =
        orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN acc0 ls ∧
      (orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN acc0 ls =
        if acc0 = 1 ∨ ls.any (fun l => l.eval a) then 1 else 0) := by
    intro acc idx ls
    induction ls generalizing acc idx with
    | nil =>
        intro hbd acc0 h01 hacc _
        refine ⟨fun _ h => False.elim (List.not_mem_nil h), hacc, ?_⟩
        rcases h01 with rfl | rfl <;> simp [orChainOut]
    | cons l rest ih =>
        intro hbd acc0 h01 hacc hmatch
        dsimp only [orChainConstraints, orChainOut]
        have hl01 : litN l = 0 ∨ litN l = 1 := by dsimp only [litN]; cases l.eval a <;> simp
        have hst := nat_bool_or_eq acc0 (litN l) h01 hl01
        have hlt : ∀ k < 5, 5 * idx + k < cnfOneInThreeSlot F := fun k hk => by
          rw [List.length_cons] at hbd; omega
        have h0_lt := hlt 0 (by decide); have h1_lt := hlt 1 (by decide)
        have h2_lt := hlt 2 (by decide); have h3_lt := hlt 3 (by decide)
        have h4_lt := hlt 4 (by decide)
        have hval_k : ∀ k (hk : k < 5),
            (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx + k) (hlt k hk))).val =
              orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN acc0 (l :: rest) k := fun k hk => by
          rw [(oneInThreeBoolWitness_oAux F a ci (5 * idx + k) (hlt k hk)).2,
            hmatch (5 * idx + k) (hlt k hk) (by omega) (by rw [List.length_cons]; omega)]
          simp only [Nat.add_sub_cancel_left]
        have hnw_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx) h0_lt)).val =
            (1 - acc0) * (1 - litN l) := hval_k 0 (by decide)
        have hp_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx + 1) h1_lt)).val =
            (1 - acc0) * litN l := hval_k 1 (by decide)
        have hr_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx + 2) h2_lt)).val =
            acc0 * (1 - litN l) := hval_k 2 (by decide)
        have ht_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx + 3) h3_lt)).val =
            acc0 * litN l + (1 - acc0) * (1 - litN l) := hval_k 3 (by decide)
        have hw_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * idx + 4) h4_lt)).val =
            1 - (1 - acc0) * (1 - litN l) := hval_k 4 (by decide)
        have hrec := ih (oAuxVar ci (5 * idx + 4) h4_lt) (idx + 1)
          (by rw [List.length_cons] at hbd; omega)
          (1 - (1 - acc0) * (1 - litN l)) hst.1 hw_v fun off hoff hlo hhi => by
            have hm := hmatch off hoff (by omega) (by rw [List.length_cons]; omega)
            rw [hm]
            have hge5 : ¬ (off - 5 * idx < 5) := by omega
            have hsub5 : off - 5 * idx - 5 = off - 5 * (idx + 1) := by omega
            dsimp only [orChainValAt]
            simp only [hge5, ↓reduceIte, hsub5]
        refine ⟨fun con hcon => ?_, hrec.2.1, ?_⟩
        · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff,
            or_false] at hcon
          rcases hcon with (rfl | rfl | rfl | rfl) | hmem_rec
          · rw [oneInThreeCon_satisfiedBy, hacc, hp_v, hnw_v]; exact hst.2.2.2.2.2.1
          · rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oLit, hr_v, hnw_v]; exact hst.2.2.2.2.2.2.1
          · rw [oneInThreeCon_satisfiedBy, hp_v, hr_v, ht_v]; exact hst.2.2.2.2.2.2.2.1
          · rw [oneInThreeCon_satisfiedBy, hnw_v, hw_v, oneInThreeBoolWitness_oZero]
            exact hst.2.2.2.2.2.2.2.2.1
          · exact hrec.1 con hmem_rec
        · rw [hrec.2.2, hst.2.2.2.2.2.2.2.2.2]
          rcases h01 with rfl | rfl <;> cases hl_ev : l.eval a <;>
            cases hr_ev : rest.any (fun x => x.eval a) <;>
            simp [litN, hl_ev, hr_ev, List.any_cons]
  dsimp only [clauseOneInThreeConstraints]
  rcases heq : F[ci.val]'ci.isLt with _ | ⟨l, tail⟩
  · rw [heq] at hsat; simp [Clause.eval] at hsat
  · rcases tail with _ | ⟨l1, rest⟩
    · simp only
      intro con hcon
      obtain rfl := List.mem_singleton.mp hcon
      rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oLit, oneInThreeBoolWitness_oZero]
      rw [heq] at hsat
      have hl : l.eval a = true := by simpa [Clause.eval] using hsat
      simp [hl, fin2Zero]
    · have hbd := clauseOneInThreeConstraints_bd F ci heq
      simp only [hbd, ↓reduceDIte]
      have h01 : litN l = 0 ∨ litN l = 1 := by dsimp only [litN]; cases l.eval a <;> simp
      have hl0 : (oneInThreeBoolWitness F a (oLitVar F l)).val = litN l :=
        oneInThreeBoolWitness_oLit F a l
      have hres := hchain (oLitVar F l) 0 rest hbd (litN l) h01 hl0 fun off hoff hlo hhi => by
        have hc0 : clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (l :: l1 :: rest) off =
            orChainValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest off := by
          dsimp only [clauseAuxValAt]; simp only [show off < 5 * rest.length by omega, ↓reduceIte]
        simp only [Nat.mul_zero, Nat.sub_zero]
        rw [← hc0]
        congr 1
      have hlt_tail : ∀ k < 3, 5 * rest.length + k < cnfOneInThreeSlot F := fun k hk => by
        dsimp only [cnfOneInThreeSlot] at hbd ⊢; omega
      have hacc_v := hres.2.1
      have hacc_b := hres.2.2
      have hacc01 : (if litN l = 1 ∨ rest.any (fun x => x.eval a) then 1 else 0) = 0 ∨
          (if litN l = 1 ∨ rest.any (fun x => x.eval a) then 1 else 0) = 1 := by
        split_ifs <;> simp
      have hl1_01 : litN l1 = 0 ∨ litN l1 = 1 := by dsimp only [litN]; cases l1.eval a <;> simp
      have hp_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * rest.length) (hlt_tail 0 (by decide)))).val =
          1 - orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest := by
        rw [(oneInThreeBoolWitness_oAux F a ci (5 * rest.length) (hlt_tail 0 (by decide))).2]
        have hc1 : clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (l :: l1 :: rest)
            (5 * rest.length) =
            1 - orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest := by
          dsimp only [clauseAuxValAt]
          simp only [show ¬ (5 * rest.length < 5 * rest.length) by omega, ↓reduceIte, Nat.sub_self]
        rw [← hc1]; congr 1
      have hr_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * rest.length + 1) (hlt_tail 1 (by decide)))).val =
          1 - litN l1 := by
        rw [(oneInThreeBoolWitness_oAux F a ci (5 * rest.length + 1) (hlt_tail 1 (by decide))).2]
        have hc1 : clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (l :: l1 :: rest)
            (5 * rest.length + 1) = 1 - litN l1 := by
          dsimp only [clauseAuxValAt]
          simp only [show ¬ (5 * rest.length + 1 < 5 * rest.length) by omega, ↓reduceIte,
            show 5 * rest.length + 1 - 5 * rest.length = 1 by omega]
        rw [← hc1]; congr 1
      have ht_v : (oneInThreeBoolWitness F a (oAuxVar ci (5 * rest.length + 2) (hlt_tail 2 (by decide)))).val =
          orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest * litN l1 := by
        rw [(oneInThreeBoolWitness_oAux F a ci (5 * rest.length + 2) (hlt_tail 2 (by decide))).2]
        have hc1 : clauseAuxValAt (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (l :: l1 :: rest)
            (5 * rest.length + 2) =
            orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest * litN l1 := by
          dsimp only [clauseAuxValAt]
          simp only [show ¬ (5 * rest.length + 2 < 5 * rest.length) by omega, ↓reduceIte,
            show 5 * rest.length + 2 - 5 * rest.length = 2 by omega]
        rw [← hc1]; congr 1
      have hor_one : (orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest = 1) ∨
          (litN l1 = 1) := by
        rw [heq] at hsat
        simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at hsat
        rw [hacc_b]
        rcases hsat with h0 | h1 | hr
        · left; simp [litN, h0]
        · right; simp [litN, h1]
        · left; simp [hr]
      have hx_01 : orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest = 0 ∨
          orChainOut (0 : Nat) 1 (· + ·) (· * ·) (· - ·) litN (litN l) rest = 1 := by
        rw [hacc_b]; exact hacc01
      intro con hcon
      rcases List.mem_append.mp hcon with h1 | h2
      · exact hres.1 con h1
      · rcases List.mem_cons.mp h2 with rfl | h2
        · rw [oneInThreeCon_satisfiedBy, hacc_v, hp_v, oneInThreeBoolWitness_oZero]
          rcases hx_01 with h0 | h1
          · simp [h0, fin2Zero]
          · simp [h1, fin2Zero]
        · rcases List.mem_cons.mp h2 with rfl | h2
          · rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oLit, hr_v, oneInThreeBoolWitness_oZero]
            cases hl1e : l1.eval a <;> simp [hl1e, litN, fin2Zero]
          · rcases List.mem_singleton.mp h2 with rfl
            rw [oneInThreeCon_satisfiedBy, hp_v, hr_v, ht_v]
            cases hl1e : l1.eval a
            · rcases hx_01 with hx0 | hx1
              · exfalso
                rcases hor_one with h | h
                · exact absurd (hx0.symm.trans h) (by decide)
                · simp [litN, hl1e] at h
              · simp [hl1e, litN, hx1]
            · rcases hx_01 with hx0 | hx1
              · simp [hl1e, litN, hx0]
              · simp [hl1e, litN, hx1]

/-- Exact equisatisfiability of `cnfToOneInThreeCSP F` and `F`. -/
theorem cnfToOneInThreeCSP_sat_iff {M : Nat} (F : CNF M) :
    (∃ a : Assignment M, F.eval a = true) ↔ CSPSat (cnfToOneInThreeCSP F) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨oneInThreeBoolWitness F a, (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
    dsimp only [cnfToOneInThreeCSP] at hcon
    rcases List.mem_cons.mp hcon with rfl | hrest
    · rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oZero, oneInThreeBoolWitness_oOne]
      decide
    · rcases List.mem_append.mp hrest with hneg | hcl
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hneg
        rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oPos, oneInThreeBoolWitness_oNeg,
          oneInThreeBoolWitness_oZero]
        cases a i <;> decide
      · obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp hcl
        have hsat_ci : (F[ci.val]'ci.isLt).eval a = true :=
          List.all_eq_true.mp ha (F[ci.val]'ci.isLt) (List.getElem_mem ci.isLt)
        exact clauseOneInThreeConstraints_sat F ci a hsat_ci con hci
  · rintro ⟨φ, hφ⟩
    have hall := (CSPInstance.eval_eq_true_iff _ _).mp hφ
    have h0 := (oneInThreeCon_satisfiedBy (oZeroVar F) (oZeroVar F) (oOneVar F) φ).mp
      (hall _ List.mem_cons_self)
    obtain ⟨hz, _⟩ := fin2_add_add_eq_one_const h0 rfl
    have hneg_spec : ∀ i : Fin M, (φ (oNegVar i)).val = 1 - (φ (oPosVar i)).val := fun i => by
      have hcon := (oneInThreeCon_satisfiedBy (oPosVar i) (oNegVar i) (oZeroVar F) φ).mp
        (hall _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
      exact fin2_xor_neg_aux hz hcon
    let a : Assignment M := fun i => decide ((φ (oPosVar i)).val = 1)
    have hlit_spec : ∀ l : Lit M, l.eval a = true ↔ (φ (oLitVar F l)).val = 1 := fun l => by
      dsimp only [Lit.eval, oLitVar, a]
      have hn := hneg_spec l.var
      have hlt := (φ (oPosVar l.var)).isLt
      rcases (by omega : (φ (oPosVar l.var)).val = 0 ∨ (φ (oPosVar l.var)).val = 1) with hv | hv <;>
        cases hs : l.sign <;> simp [hv, hn]
    have hchain_sound : ∀ (ci : Fin F.length) (acc : Fin (cnfOneInThreeVarCount F))
        (idx : Nat) (ls : List (Lit M))
        (hbd : 5 * (idx + ls.length) + 3 ≤ cnfOneInThreeSlot F),
        (∀ con ∈ (orChainConstraints F ci acc idx ls hbd).1, con.satisfiedBy φ = true) →
        (φ (orChainConstraints F ci acc idx ls hbd).2).val = 1 →
        (φ acc).val = 1 ∨ ls.any (fun l => l.eval a) = true := by
      intro ci acc idx ls hbd hcs hw
      induction ls generalizing acc idx with
      | nil => exact Or.inl hw
      | cons l rest ih =>
          dsimp only [orChainConstraints] at hcs hw
          have hlt : ∀ k < 5, 5 * idx + k < cnfOneInThreeSlot F := fun k hk => by
            rw [List.length_cons] at hbd; omega
          have h1 := (oneInThreeCon_satisfiedBy acc (oAuxVar ci (5 * idx + 1) (hlt 1 (by decide)))
            (oAuxVar ci (5 * idx) (hlt 0 (by decide))) φ).mp (hcs _ List.mem_cons_self)
          have h2 := (oneInThreeCon_satisfiedBy (oLitVar F l) (oAuxVar ci (5 * idx + 2) (hlt 2 (by decide)))
            (oAuxVar ci (5 * idx) (hlt 0 (by decide))) φ).mp
            (hcs _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have h3 := (oneInThreeCon_satisfiedBy (oAuxVar ci (5 * idx + 1) (hlt 1 (by decide)))
            (oAuxVar ci (5 * idx + 2) (hlt 2 (by decide))) (oAuxVar ci (5 * idx + 3) (hlt 3 (by decide))) φ).mp
            (hcs _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have h4 := (oneInThreeCon_satisfiedBy (oAuxVar ci (5 * idx) (hlt 0 (by decide)))
            (oAuxVar ci (5 * idx + 4) (hlt 4 (by decide))) (oZeroVar F) φ).mp
            (hcs _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))))
          have hnw := fin2_nor_spec h1 h2 h3
          have hrec_w : (φ (oAuxVar ci (5 * idx + 4) (hlt 4 (by decide)))).val =
              1 - (φ (oAuxVar ci (5 * idx) (hlt 0 (by decide)))).val := by
            rw [hz] at h4
            exact fin2_xor_neg_aux rfl (by simpa [fin2Zero] using h4)
          have hrec := ih _ (idx + 1) (by rw [List.length_cons] at hbd; omega)
            (fun c hc => hcs c (List.mem_append_right _ hc)) hw
          rcases hrec with hw1 | hrest1
          · rw [hrec_w, hnw] at hw1
            have hlt_a := (φ acc).isLt
            have hlt_l := (φ (oLitVar F l)).isLt
            have hor : (φ acc).val = 1 ∨ (φ (oLitVar F l)).val = 1 := by
              by_contra hno
              push Not at hno
              have ha0 : (φ acc).val = 0 := by omega
              have hl0 : (φ (oLitVar F l)).val = 0 := by omega
              rw [ha0, hl0] at hw1; simp at hw1
            rcases hor with ha1 | hl1
            · exact Or.inl ha1
            · right; simp only [List.any_cons, Bool.or_eq_true]; exact Or.inl ((hlit_spec l).mpr hl1)
          · right; simp only [List.any_cons, Bool.or_eq_true]; exact Or.inr hrest1
    refine ⟨a, List.all_eq_true.mpr fun c hc => ?_⟩
    obtain ⟨ci, hci_lt, rfl⟩ := List.getElem_of_mem hc
    let idx : Fin F.length := ⟨ci, hci_lt⟩
    have hcl_sat : ∀ con ∈ clauseOneInThreeConstraints F idx, con.satisfiedBy φ = true := fun con hcon =>
      hall con (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, hcon⟩)))
    dsimp only [clauseOneInThreeConstraints] at hcl_sat
    rcases heq : F[idx.val]'idx.isLt with _ | ⟨l, tail⟩
    · simp only [heq] at hcl_sat
      have hbot := (oneInThreeCon_satisfiedBy _ _ _ φ).mp (hcl_sat _ List.mem_cons_self)
      rw [hz] at hbot; simp [fin2Zero] at hbot
    · rcases tail with _ | ⟨l1, rest⟩
      · simp only [heq] at hcl_sat
        have h1 := (oneInThreeCon_satisfiedBy _ _ _ φ).mp (hcl_sat _ List.mem_cons_self)
        rw [hz] at h1
        have hl1 : (φ (oLitVar F l)).val = 1 := by simp [fin2Zero] at h1; exact h1
        simp [Clause.eval, (hlit_spec l).mpr hl1]
      · have hbd := clauseOneInThreeConstraints_bd F idx heq
        simp only [heq, hbd, ↓reduceDIte] at hcl_sat
        have hmem_l : ∀ con ∈ (orChainConstraints F idx (oLitVar F l) 0 rest hbd).1,
            con.satisfiedBy φ = true := fun con hc => hcl_sat con (List.mem_append_left _ hc)
        have hc1 := (oneInThreeCon_satisfiedBy _ _ _ φ).mp
          (hcl_sat _ (List.mem_append_right _ List.mem_cons_self))
        have hc2 := (oneInThreeCon_satisfiedBy _ _ _ φ).mp
          (hcl_sat _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hc3 := (oneInThreeCon_satisfiedBy _ _ _ φ).mp
          (hcl_sat _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        rcases fin2_or2_spec hz hc1 hc2 hc3 with hacc1 | hl1
        · rcases hchain_sound idx (oLitVar F l) 0 rest hbd hmem_l hacc1 with hl0 | hrest1
          · simp [Clause.eval, List.any_cons, (hlit_spec l).mpr hl0]
          · simp [Clause.eval, List.any_cons, hrest1]
        · simp [Clause.eval, List.any_cons, (hlit_spec l1).mpr hl1]

/-- Exact equi-unsatisfiability of `cnfToOneInThreeCSP F` and `F`. -/
theorem cnfToOneInThreeCSP_unsat_iff {M : Nat} (F : CNF M) :
    F.Unsatisfiable ↔ CSPUnsat (cnfToOneInThreeCSP F) := by
  have h1 : F.Unsatisfiable ↔ ¬ (∃ a : Assignment M, F.eval a = true) := by
    constructor
    · intro hu ⟨a, ha⟩; have := hu a; rw [ha] at this; cases this
    · intro hn a; cases he : F.eval a with
      | false => rfl
      | true => exact False.elim (hn ⟨a, he⟩)
  rw [h1, cspUnsat_iff_not_cspSat, cnfToOneInThreeCSP_sat_iff]

/-! ## Section 3: All-System, All-Field `2^{Ω(n)}` Lower Bounds for `1-in-3 SAT` -/

/-- Explicit `1-in-3 SAT` hard family compiled from `universalExpanderKCNF n`. -/
def oneInThreeExpanderCSP (n : Nat) :
    CSPInstance oneInThreeTemplate (cnfOneInThreeVarCount (universalExpanderKCNF n)) :=
  cnfToOneInThreeCSP (universalExpanderKCNF n)

private def qmlSub {n : Nat} (p q : QMLPoly n) : QMLPoly n :=
  p.add (q.scale (-1))

@[simp] private theorem evalQ_qmlSub {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (qmlSub p q).evalQ a = p.evalQ a - q.evalQ a := by
  simp [qmlSub, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]; ring

private theorem maxDeg_qmlSub_le {n : Nat} (p q : QMLPoly n) :
    (qmlSub p q).maxDeg ≤ max p.maxDeg q.maxDeg :=
  le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (le_max_left _ _)
    (le_trans (QMLPoly.maxDeg_scale_le (-1) q) (le_max_right _ _)))

private noncomputable def oneInThreeQMLVal {M : Nat} (F : CNF M) :
    Fin (cnfOneInThreeVarCount F) → QMLPoly M := fun w =>
  if hw0 : w.val < M then QMLPoly.ofLit ⟨⟨w.val, hw0⟩, true⟩
  else if hw1 : w.val < 2 * M then QMLPoly.ofLit ⟨⟨w.val - M, by omega⟩, false⟩
  else if _hwz : w.val = 2 * M then QMLPoly.zero M
  else if _hwo : w.val = 2 * M + 1 then QMLPoly.one M
  else
    let rest := w.val - (2 * M + 2)
    let ci := rest / cnfOneInThreeSlot F
    let off := rest % cnfOneInThreeSlot F
    if hci : ci < F.length then
      clauseAuxValAt (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
        QMLPoly.ofLit F[ci] off
    else QMLPoly.zero M

private noncomputable def oneInThreeMVVal (F_field : Type) [CommRing F_field] {M : Nat} (F : CNF M) :
    Fin (cnfOneInThreeVarCount F) → MvPolynomial (Fin M) F_field := fun w =>
  if hw0 : w.val < M then 1 - litPoly F_field ⟨⟨w.val, hw0⟩, true⟩
  else if hw1 : w.val < 2 * M then 1 - litPoly F_field ⟨⟨w.val - M, by omega⟩, false⟩
  else if _hwz : w.val = 2 * M then 0
  else if _hwo : w.val = 2 * M + 1 then 1
  else
    let rest := w.val - (2 * M + 2)
    let ci := rest / cnfOneInThreeSlot F
    let off := rest % cnfOneInThreeSlot F
    if hci : ci < F.length then
      clauseAuxValAt (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
        (fun l => 1 - litPoly F_field l) F[ci] off
    else 0

private theorem clauseAuxValAt_maxDeg_le {M : Nat} (c : Clause M) (off : Nat) :
    (clauseAuxValAt (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
      QMLPoly.ofLit c off).maxDeg ≤ c.length := by
  have hchain : ∀ (acc : QMLPoly M) (ls : List (Lit M)) (k : Nat),
      (orChainOut (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
        QMLPoly.ofLit acc ls).maxDeg ≤ acc.maxDeg + ls.length ∧
      (orChainValAt (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
        QMLPoly.ofLit acc ls k).maxDeg ≤ acc.maxDeg + ls.length := by
    intro acc ls
    induction ls generalizing acc with
    | nil =>
        intro k
        have hz0 : (QMLPoly.zero M).maxDeg = 0 := rfl
        simp [orChainOut, orChainValAt, hz0]
    | cons l rest ih =>
        intro k
        have hpl : (QMLPoly.ofLit l).maxDeg ≤ 1 := QMLPoly.maxDeg_ofLit_le l
        have h1a : (qmlSub (QMLPoly.one M) acc).maxDeg ≤ acc.maxDeg := by
          have := maxDeg_qmlSub_le (QMLPoly.one M) acc; simp at this; exact this
        have h1b : (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)).maxDeg ≤ 1 := by
          have := maxDeg_qmlSub_le (QMLPoly.one M) (QMLPoly.ofLit l); simp at this; omega
        have hnw : ((qmlSub (QMLPoly.one M) acc).mul (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l))).maxDeg ≤
            acc.maxDeg + 1 :=
          le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)
        have hw : (qmlSub (QMLPoly.one M) ((qmlSub (QMLPoly.one M) acc).mul
            (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)))).maxDeg ≤ acc.maxDeg + 1 := by
          have := maxDeg_qmlSub_le (QMLPoly.one M)
            ((qmlSub (QMLPoly.one M) acc).mul (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)))
          simp at this; exact le_trans this hnw
        have hrec := ih (qmlSub (QMLPoly.one M) ((qmlSub (QMLPoly.one M) acc).mul
          (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)))) (k - 5)
        refine ⟨by rw [List.length_cons]; dsimp only [orChainOut]; omega, ?_⟩
        dsimp only [orChainValAt]
        by_cases hlt : k < 5
        · simp only [hlt, ↓reduceIte]
          rw [List.length_cons]
          have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · exact le_trans hnw (by omega)
          · have hmul := QMLPoly.maxDeg_mul_le (qmlSub (QMLPoly.one M) acc) (QMLPoly.ofLit l)
            change ((qmlSub (QMLPoly.one M) acc).mul (QMLPoly.ofLit l)).maxDeg ≤ acc.maxDeg + (rest.length + 1)
            omega
          · have hmul := QMLPoly.maxDeg_mul_le acc (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l))
            change (acc.mul (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l))).maxDeg ≤ acc.maxDeg + (rest.length + 1)
            omega
          · have hmul := QMLPoly.maxDeg_mul_le acc (QMLPoly.ofLit l)
            have hadd := QMLPoly.maxDeg_add_le (acc.mul (QMLPoly.ofLit l))
              ((qmlSub (QMLPoly.one M) acc).mul (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)))
            change ((acc.mul (QMLPoly.ofLit l)).add
              ((qmlSub (QMLPoly.one M) acc).mul (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)))).maxDeg ≤
              acc.maxDeg + (rest.length + 1)
            omega
          · exact le_trans hw (by omega)
        · simp only [hlt, ↓reduceIte]
          rw [List.length_cons]; omega
  have hzm : (QMLPoly.zero M).maxDeg = 0 := rfl
  cases c with
  | nil => simp [clauseAuxValAt, hzm]
  | cons l0 tail =>
      cases tail with
      | nil => simp [clauseAuxValAt, hzm]
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          have h0 : (QMLPoly.ofLit l0).maxDeg ≤ 1 := QMLPoly.maxDeg_ofLit_le l0
          have h1 : (QMLPoly.ofLit l1).maxDeg ≤ 1 := QMLPoly.maxDeg_ofLit_le l1
          have hc := hchain (QMLPoly.ofLit l0) rest off
          simp only [List.length_cons]
          · by_cases hoff : off < 5 * rest.length
            · simp only [hoff, ↓reduceIte]; omega
            · simp only [hoff, ↓reduceIte]
              rcases hdiff : off - 5 * rest.length with _ | _ | _ | m
              · simp only
                have := maxDeg_qmlSub_le (QMLPoly.one M)
                  (orChainOut (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
                    QMLPoly.ofLit (QMLPoly.ofLit l0) rest)
                have hone : (QMLPoly.one M).maxDeg = 0 := rfl
                rw [hone] at this
                omega
              · simp only
                have := maxDeg_qmlSub_le (QMLPoly.one M) (QMLPoly.ofLit l1)
                have hone : (QMLPoly.one M).maxDeg = 0 := rfl
                rw [hone] at this
                omega
              · simp only
                have := QMLPoly.maxDeg_mul_le
                  (orChainOut (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
                    QMLPoly.ofLit (QMLPoly.ofLit l0) rest) (QMLPoly.ofLit l1)
                omega
              · simp only [hzm]; omega

private theorem polyDeg_sub_le {R : Type} [CommRing R] {M : Nat}
    (p q : MvPolynomial (Fin M) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  have h : (-q).totalDegree = q.totalDegree := polyDeg_neg q
  dsimp only [polyDeg]; rw [sub_eq_add_neg, ← h]
  exact MvPolynomial.totalDegree_add p (-q)

private theorem polyDeg_one_sub_le {R : Type} [CommRing R] {M : Nat}
    (p : MvPolynomial (Fin M) R) : polyDeg (1 - p) ≤ polyDeg p := by
  have h1 : polyDeg (1 : MvPolynomial (Fin M) R) = 0 := by dsimp only [polyDeg]; simp
  simpa only [h1, Nat.zero_max] using polyDeg_sub_le (1 : MvPolynomial (Fin M) R) p

private theorem polyDeg_sq_sub_le {R : Type} [CommRing R] {M : Nat}
    (p : MvPolynomial (Fin M) R) : polyDeg (p ^ 2 - p) ≤ 2 * polyDeg p := by
  have h2 : polyDeg (p ^ 2) ≤ 2 * polyDeg p := by
    dsimp only [polyDeg]; exact le_trans (MvPolynomial.totalDegree_pow p 2) (by omega)
  exact le_trans (polyDeg_sub_le (p ^ 2) p) (max_le h2 (by omega))

private theorem clauseAuxValAt_polyDeg_le (F_field : Type) [CommRing F_field] {M : Nat}
    (c : Clause M) (off : Nat) :
    polyDeg (clauseAuxValAt (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
      (fun l => 1 - litPoly F_field l) c off) ≤ c.length := by
  have h1m : ∀ l : Lit M, polyDeg (1 - litPoly F_field l) ≤ 1 := fun l =>
    le_trans (polyDeg_one_sub_le _) (polyDeg_litPoly_le F_field l)
  have hmul_d : ∀ p q : MvPolynomial (Fin M) F_field, polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
    MvPolynomial.totalDegree_mul
  have hadd_d : ∀ p q : MvPolynomial (Fin M) F_field, polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
    MvPolynomial.totalDegree_add
  have hchain : ∀ (acc : MvPolynomial (Fin M) F_field) (ls : List (Lit M)) (k : Nat),
      polyDeg (orChainOut (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
        (fun l => 1 - litPoly F_field l) acc ls) ≤ polyDeg acc + ls.length ∧
      polyDeg (orChainValAt (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
        (fun l => 1 - litPoly F_field l) acc ls k) ≤ polyDeg acc + ls.length := by
    intro acc ls
    induction ls generalizing acc with
    | nil => intro k; simp [orChainOut, orChainValAt, polyDeg]
    | cons l rest ih =>
        intro k
        have hpl : polyDeg (1 - litPoly F_field l) ≤ 1 := h1m l
        have h1a : polyDeg (1 - acc) ≤ polyDeg acc := polyDeg_one_sub_le acc
        have h1b : polyDeg (1 - (1 - litPoly F_field l)) ≤ 1 :=
          le_trans (polyDeg_one_sub_le _) hpl
        have hnw : polyDeg ((1 - acc) * (1 - (1 - litPoly F_field l))) ≤ polyDeg acc + 1 :=
          le_trans (hmul_d _ _) (by omega)
        have hw : polyDeg (1 - (1 - acc) * (1 - (1 - litPoly F_field l))) ≤ polyDeg acc + 1 :=
          le_trans (polyDeg_one_sub_le _) hnw
        have hrec := ih (1 - (1 - acc) * (1 - (1 - litPoly F_field l))) (k - 5)
        refine ⟨by rw [List.length_cons]; dsimp only [orChainOut]; omega, ?_⟩
        dsimp only [orChainValAt]
        by_cases hlt : k < 5
        · simp only [hlt, ↓reduceIte]
          rw [List.length_cons]
          rcases k with _ | _ | _ | _ | k
          · exact le_trans hnw (by omega)
          · exact le_trans (hmul_d _ _) (by omega)
          · exact le_trans (hmul_d _ _) (by omega)
          · exact le_trans (hadd_d _ _) (max_le (le_trans (hmul_d _ _) (by omega)) (by omega))
          · exact le_trans hw (by omega)
        · simp only [hlt, ↓reduceIte]
          rw [List.length_cons]; omega
  cases c with
  | nil => simp [clauseAuxValAt, polyDeg]
  | cons l0 tail =>
      cases tail with
      | nil => simp [clauseAuxValAt, polyDeg]
      | cons l1 rest =>
          dsimp only [clauseAuxValAt]
          have h0 := h1m l0
          have h1 := h1m l1
          have hc := hchain (1 - litPoly F_field l0) rest off
          simp only [List.length_cons]
          by_cases hoff : off < 5 * rest.length
          · simp only [hoff, ↓reduceIte]; omega
          · simp only [hoff, ↓reduceIte]
            rcases hdiff : off - 5 * rest.length with _ | _ | _ | m
            · simp only
              have := polyDeg_one_sub_le (orChainOut (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
                (fun l => 1 - litPoly F_field l) (1 - litPoly F_field l0) rest)
              omega
            · simp only
              have := polyDeg_one_sub_le (1 - litPoly F_field l1)
              omega
            · simp only
              have := hmul_d (orChainOut 0 1 (· + ·) (· * ·) (· - ·) (fun l => 1 - litPoly F_field l)
                (1 - litPoly F_field l0) rest) (1 - litPoly F_field l1)
              omega
            · simp only [polyDeg, MvPolynomial.totalDegree_zero]; omega

private theorem evalQ_oneInThreeQMLVal {M : Nat} (F : CNF M) (w : Fin (cnfOneInThreeVarCount F))
    (a : Assignment M) :
    (oneInThreeQMLVal F w).evalQ a = if (oneInThreeBoolWitness F a w).val = 1 then 1 else 0 := by
  dsimp only [oneInThreeQMLVal, oneInThreeBoolWitness]
  by_cases hw0 : w.val < M
  · simp only [hw0, ↓reduceDIte, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval,
      Lit.eval]
    by_cases ha : a ⟨w.val, hw0⟩ = true <;> simp [ha, fin2Zero, fin2One]
  · simp only [hw0, ↓reduceDIte]
    by_cases hw1 : w.val < 2 * M
    · simp only [hw1, ↓reduceDIte, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval,
        Lit.eval]
      by_cases ha : a ⟨w.val - M, by omega⟩ = true <;> simp [ha, fin2Zero, fin2One]
    · simp only [hw1, ↓reduceDIte]
      by_cases hwz : w.val = 2 * M
      · simp [hwz, fin2Zero]
      · simp only [hwz, ↓reduceDIte]
        by_cases hwo : w.val = 2 * M + 1
        · simp [hwo, fin2One]
        · simp only [hwo, ↓reduceDIte]
          by_cases hci : (w.val - (2 * M + 2)) / cnfOneInThreeSlot F < F.length
          · simp only [hci, ↓reduceDIte]
            have hφ : ∀ c off,
                (clauseAuxValAt (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
                  QMLPoly.ofLit c off).evalQ a =
                clauseAuxValAt (0 : ℚ) 1 (· + ·) (· * ·) (· - ·)
                  (fun l => if l.eval a then (1 : ℚ) else 0) c off := fun c off =>
              clauseAuxValAt_map (fun p : QMLPoly M => p.evalQ a)
                (QMLPoly.zero M) (QMLPoly.one M) QMLPoly.add QMLPoly.mul qmlSub
                (0 : ℚ) 1 (· + ·) (· * ·) (· - ·) QMLPoly.ofLit (fun l => if l.eval a then (1 : ℚ) else 0)
                (QMLPoly.evalQ_zero a) (QMLPoly.evalQ_one a)
                (fun x y => QMLPoly.evalQ_add x y a) (fun x y => QMLPoly.evalQ_mul x y a)
                (fun x y => evalQ_qmlSub x y a) (fun l => by
                  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval]
                  cases l.eval a <;> simp) c off
            rw [hφ, ← clauseAuxValAt_nat_cast ℚ a]
            have hv01 := clauseAuxValAt_nat_bool01 a F[(w.val - (2 * M + 2)) / cnfOneInThreeSlot F]
              ((w.val - (2 * M + 2)) % cnfOneInThreeSlot F)
            rcases hv01 with hv | hv <;> simp [hv, fin2Zero, fin2One]
          · exfalso
            have hw := w.isLt
            dsimp only [cnfOneInThreeVarCount] at hw
            have hpos : 0 < cnfOneInThreeSlot F := by dsimp only [cnfOneInThreeSlot]; omega
            exact hci (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (cnfOneInThreeSlot F) F.length]; omega))

private theorem eval_oneInThreeMVVal (F_field : Type) [CommRing F_field] {M : Nat} (F : CNF M)
    (w : Fin (cnfOneInThreeVarCount F)) (α : Fin M → Bool) :
    MvPolynomial.eval (boolAssign F_field α) (oneInThreeMVVal F_field F w) =
      if (oneInThreeBoolWitness F α w).val = 1 then (1 : F_field) else 0 := by
  dsimp only [oneInThreeMVVal, oneInThreeBoolWitness]
  by_cases hw0 : w.val < M
  · simp only [hw0, ↓reduceDIte, map_sub, map_one, eval_litPoly, Lit.eval]
    by_cases ha : α ⟨w.val, hw0⟩ = true <;> simp [ha, fin2Zero, fin2One]
  · simp only [hw0, ↓reduceDIte]
    by_cases hw1 : w.val < 2 * M
    · simp only [hw1, ↓reduceDIte, map_sub, map_one, eval_litPoly, Lit.eval]
      by_cases ha : α ⟨w.val - M, by omega⟩ = true <;> simp [ha, fin2Zero, fin2One]
    · simp only [hw1, ↓reduceDIte]
      by_cases hwz : w.val = 2 * M
      · simp [hwz, fin2Zero]
      · simp only [hwz, ↓reduceDIte]
        by_cases hwo : w.val = 2 * M + 1
        · simp [hwo, fin2One]
        · simp only [hwo, ↓reduceDIte]
          by_cases hci : (w.val - (2 * M + 2)) / cnfOneInThreeSlot F < F.length
          · simp only [hci, ↓reduceDIte]
            have hφ : ∀ c off,
                MvPolynomial.eval (boolAssign F_field α)
                  (clauseAuxValAt (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
                    (fun l => 1 - litPoly F_field l) c off) =
                clauseAuxValAt (0 : F_field) 1 (· + ·) (· * ·) (· - ·)
                  (fun l => if l.eval α then (1 : F_field) else 0) c off := fun c off =>
              clauseAuxValAt_map (MvPolynomial.eval (boolAssign F_field α))
                (0 : MvPolynomial (Fin M) F_field) 1 (· + ·) (· * ·) (· - ·)
                (0 : F_field) 1 (· + ·) (· * ·) (· - ·)
                (fun l => 1 - litPoly F_field l) (fun l => if l.eval α then (1 : F_field) else 0)
                (map_zero _) (map_one _) (map_add _) (map_mul _) (map_sub _)
                (fun l => by
                  rw [map_sub, map_one, eval_litPoly]
                  cases l.eval α <;> simp) c off
            rw [hφ, ← clauseAuxValAt_nat_cast F_field α]
            have hv01 := clauseAuxValAt_nat_bool01 α F[(w.val - (2 * M + 2)) / cnfOneInThreeSlot F]
              ((w.val - (2 * M + 2)) % cnfOneInThreeSlot F)
            rcases hv01 with hv | hv <;> simp [hv, fin2Zero, fin2One]
          · exfalso
            have hw := w.isLt
            dsimp only [cnfOneInThreeVarCount] at hw
            have hpos : 0 < cnfOneInThreeSlot F := by dsimp only [cnfOneInThreeSlot]; omega
            exact hci (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (cnfOneInThreeSlot F) F.length]; omega))

private theorem oneInThreeQMLVal_deg {M : Nat} (F : CNF M) (w : Fin (cnfOneInThreeVarCount F)) :
    (oneInThreeQMLVal F w).maxDeg ≤ max 1 (cnfMaxLen F) := by
  have hzm : (QMLPoly.zero M).maxDeg = 0 := rfl
  dsimp only [oneInThreeQMLVal]
  split_ifs with hw0 hw1 hwz hwo hci
  · exact le_trans (QMLPoly.maxDeg_ofLit_le _) (le_max_left _ _)
  · exact le_trans (QMLPoly.maxDeg_ofLit_le _) (le_max_left _ _)
  · simp [hzm]
  · simp
  · exact le_trans (clauseAuxValAt_maxDeg_le _ _)
      (le_trans (cnfMaxLen_clause_le F (List.getElem_mem hci)) (le_max_right _ _))
  · simp [hzm]

private theorem oneInThreeMVVal_deg (F_field : Type) [CommRing F_field] {M : Nat} (F : CNF M)
    (w : Fin (cnfOneInThreeVarCount F)) :
    polyDeg (oneInThreeMVVal F_field F w) ≤ max 1 (cnfMaxLen F) := by
  dsimp only [oneInThreeMVVal]
  split_ifs with hw0 hw1 hwz hwo hci
  · exact le_trans (polyDeg_one_sub_le _) (le_trans (polyDeg_litPoly_le F_field _) (le_max_left _ _))
  · exact le_trans (polyDeg_one_sub_le _) (le_trans (polyDeg_litPoly_le F_field _) (le_max_left _ _))
  · simp [polyDeg]
  · simp [polyDeg]
  · exact le_trans (clauseAuxValAt_polyDeg_le F_field _ _)
      (le_trans (cnfMaxLen_clause_le F (List.getElem_mem hci)) (le_max_right _ _))
  · simp [polyDeg]

private theorem universalExpanderKCNF_maxLen_le_44 (n : Nat) :
    cnfMaxLen (universalExpanderKCNF n) ≤ 44 := by
  refine cnfMaxLen_le_of_all fun c hc => ?_
  by_cases hn : 8 ≤ n
  · exact le_trans ((universalExpanderKCNF_props n).2.1 hn c hc) (by decide)
  · have hnd := (universalExpanderKCNF_props n).1 c hc
    let enc : Lit (3 * n + 1) → Nat := fun l => 2 * l.var.val + if l.sign then 1 else 0
    have henc_inj : ∀ l₁ l₂ : Lit (3 * n + 1), enc l₁ = enc l₂ → l₁ = l₂ := by
      intro l₁ l₂ heq
      dsimp only [enc] at heq
      rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp at heq ⊢ <;> omega
    have hnd_map : (c.map enc).Nodup := by
      clear hn hc
      induction c with
      | nil => simp
      | cons l ls ih =>
          obtain ⟨hl, hls⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih hls⟩
          intro hm
          obtain ⟨l', hl', heq⟩ := List.mem_map.mp hm
          exact hl ((henc_inj l' l heq).symm ▸ hl')
    have hsub : c.map enc ⊆ List.range (2 * (3 * n + 1)) := by
      intro x hx
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range]
      dsimp only [enc]
      have hl := l.var.isLt
      cases l.sign <;> simp <;> omega
    have hlen : (c.map enc).length ≤ (List.range (2 * (3 * n + 1))).length :=
      le_trans (List.toFinset_card_of_nodup hnd_map).symm.le
        (le_trans (Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))))
          (List.toFinset_card_le _))
    rw [List.length_map, List.length_range] at hlen
    omega

private theorem oneInThreeExpanderCSP_varCount_le (n : Nat) :
    cnfOneInThreeVarCount (universalExpanderKCNF n) ≤ 3000000 * (n + 2) := by
  have hml := universalExpanderKCNF_maxLen_le_44 n
  have hlen := (universalExpanderKCNF_props n).2.2.2
  dsimp only [cnfOneInThreeVarCount, cnfOneInThreeSlot]
  have hs : 5 * max 2 (cnfMaxLen (universalExpanderKCNF n)) ≤ 220 := by omega
  calc 2 * (3 * n + 1) + 2 +
        (universalExpanderKCNF n).length * (5 * max 2 (cnfMaxLen (universalExpanderKCNF n)))
      ≤ 6 * n + 4 + (13635 * n + 2) * 220 := Nat.add_le_add (by omega) (Nat.mul_le_mul hlen hs)
    _ ≤ 3000000 * (n + 2) := by omega

private theorem oneInThreeExpanderCSP_varCount_le_8 {n : Nat} (hn : 8 ≤ n) :
    cnfOneInThreeVarCount (universalExpanderKCNF n) ≤ 1159155 * n := by
  have hml : cnfMaxLen (universalExpanderKCNF n) ≤ 17 :=
    cnfMaxLen_le_of_all ((universalExpanderKCNF_props n).2.1 hn)
  have hlen := (universalExpanderKCNF_props n).2.2.2
  dsimp only [cnfOneInThreeVarCount, cnfOneInThreeSlot]
  have hs : 5 * max 2 (cnfMaxLen (universalExpanderKCNF n)) ≤ 85 := by omega
  calc 2 * (3 * n + 1) + 2 +
        (universalExpanderKCNF n).length * (5 * max 2 (cnfMaxLen (universalExpanderKCNF n)))
      ≤ 6 * n + 4 + (13635 * n + 2) * 85 := Nat.add_le_add (by omega) (Nat.mul_le_mul hlen hs)
    _ ≤ 1159155 * n := by omega

private theorem oneInThreeExpanderCSP_varCount_ge (n : Nat) :
    6 * n + 4 ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) := by
  dsimp only [cnfOneInThreeVarCount]
  omega

private theorem cnfSize_cspToCNF_oneInThreeExpander_le (n : Nat) :
    cnfSize (cspToCNF (oneInThreeExpanderCSP n)) ≤ 30000000000 * (n + 2) := by
  have hlen_con : (oneInThreeExpanderCSP n).constraints.length ≤ 2500000 * (n + 2) := by
    have h1 := cnfToOneInThreeCSP_constraints_length_le (universalExpanderKCNF n)
    have hml := universalExpanderKCNF_maxLen_le_44 n
    have hcl := (universalExpanderKCNF_props n).2.2.2
    have h2 : 4 * max 2 (cnfMaxLen (universalExpanderKCNF n)) ≤ 176 := by omega
    calc (oneInThreeExpanderCSP n).constraints.length
        ≤ 1 + (3 * n + 1) + (universalExpanderKCNF n).length * 176 :=
          le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)
      _ ≤ 3 * n + 2 + (13635 * n + 2) * 176 :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_right 176 hcl)
      _ ≤ 2500000 * (n + 2) := by omega
  have hN := oneInThreeExpanderCSP_varCount_le n
  have hcl_len : (cspToCNF (oneInThreeExpanderCSP n)).length ≤ 1000000000 * (n + 2) := by
    have h1 := cspToCNF_length_le (by decide : 0 < 2) (oneInThreeExpanderCSP n)
    have hma : oneInThreeTemplate.maxArity = 3 := by decide
    have h2 : 2 ^ oneInThreeTemplate.maxArity = 8 := by rw [hma]; decide
    rw [h2] at h1
    calc (cspToCNF (oneInThreeExpanderCSP n)).length
        ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) +
            cnfOneInThreeVarCount (universalExpanderKCNF n) * (2 * 2) +
            (oneInThreeExpanderCSP n).constraints.length * 8 := h1
      _ ≤ 3000000 * (n + 2) * 5 + 2500000 * (n + 2) * 8 :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_right 8 hlen_con)
      _ ≤ 1000000000 * (n + 2) := by omega
  have hcl_sz : ∀ c ∈ cspToCNF (oneInThreeExpanderCSP n), c.length + 1 ≤ 4 := fun c hc => by
    have h1 := cspToCNF_clause_len_le (oneInThreeExpanderCSP n) c hc
    have hma : oneInThreeTemplate.maxArity = 3 := by decide
    omega
  calc cnfSize (cspToCNF (oneInThreeExpanderCSP n))
      ≤ (cspToCNF (oneInThreeExpanderCSP n)).length * 4 :=
        cnfSize_le 4 (cspToCNF (oneInThreeExpanderCSP n)) hcl_sz
    _ ≤ 1000000000 * (n + 2) * 4 := Nat.mul_le_mul_right 4 hcl_len
    _ ≤ 30000000000 * (n + 2) := by omega

private theorem clauseOneInThreeConstraints_scope_mem {M : Nat} (F : CNF M) (ci : Fin F.length) :
    ∀ con ∈ clauseOneInThreeConstraints F ci, ∀ t : Fin con.rel.arity,
      con.scope t = oZeroVar F ∨
      con.scope t = oOneVar F ∨
      (∃ l ∈ F[ci.val]'ci.isLt, con.scope t = oLitVar F l) ∨
      (∃ off hoff, con.scope t = oAuxVar ci off hoff) := by
  intro con hcon t
  have hAux : ∀ off hoff, oAuxVar ci off hoff = oZeroVar F ∨ oAuxVar ci off hoff = oOneVar F ∨
      (∃ l ∈ F[ci.val]'ci.isLt, oAuxVar ci off hoff = oLitVar F l) ∨
      (∃ off' hoff', oAuxVar ci off hoff = oAuxVar ci off' hoff') :=
    fun off hoff => Or.inr (Or.inr (Or.inr ⟨off, hoff, rfl⟩))
  have hLit : ∀ l ∈ F[ci.val]'ci.isLt, oLitVar F l = oZeroVar F ∨ oLitVar F l = oOneVar F ∨
      (∃ l' ∈ F[ci.val]'ci.isLt, oLitVar F l = oLitVar F l') ∨
      (∃ off hoff, oLitVar F l = oAuxVar ci off hoff) :=
    fun l hl => Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))
  have hcon_sub : ∀ (a b c : Fin (cnfOneInThreeVarCount F)),
      (a = oZeroVar F ∨ a = oOneVar F ∨ (∃ l ∈ F[ci.val]'ci.isLt, a = oLitVar F l) ∨
        (∃ off hoff, a = oAuxVar ci off hoff)) →
      (b = oZeroVar F ∨ b = oOneVar F ∨ (∃ l ∈ F[ci.val]'ci.isLt, b = oLitVar F l) ∨
        (∃ off hoff, b = oAuxVar ci off hoff)) →
      (c = oZeroVar F ∨ c = oOneVar F ∨ (∃ l ∈ F[ci.val]'ci.isLt, c = oLitVar F l) ∨
        (∃ off hoff, c = oAuxVar ci off hoff)) →
      ∀ s : Fin (oneInThreeCon a b c).rel.arity,
        (oneInThreeCon a b c).scope s = oZeroVar F ∨
        (oneInThreeCon a b c).scope s = oOneVar F ∨
        (∃ l ∈ F[ci.val]'ci.isLt, (oneInThreeCon a b c).scope s = oLitVar F l) ∨
        (∃ off hoff, (oneInThreeCon a b c).scope s = oAuxVar ci off hoff) := by
    intro a b c ha hb hc s
    have hs3 : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by
      have hlt : s.val < 3 := s.isLt; omega
    rcases hs3 with hs | hs | hs <;> dsimp only [oneInThreeCon] <;> simp only [hs]
    · exact ha
    · exact hb
    · exact hc
  have hchain : ∀ (acc : Fin (cnfOneInThreeVarCount F)) (idx : Nat) (ls : List (Lit M))
      (hbd : 5 * (idx + ls.length) + 3 ≤ cnfOneInThreeSlot F),
      (∀ l ∈ ls, l ∈ F[ci.val]'ci.isLt) →
      (acc = oZeroVar F ∨ acc = oOneVar F ∨ (∃ l ∈ F[ci.val]'ci.isLt, acc = oLitVar F l) ∨
        (∃ off hoff, acc = oAuxVar ci off hoff)) →
      (∀ con' ∈ (orChainConstraints F ci acc idx ls hbd).1, ∀ s,
        con'.scope s = oZeroVar F ∨ con'.scope s = oOneVar F ∨
        (∃ l ∈ F[ci.val]'ci.isLt, con'.scope s = oLitVar F l) ∨
        (∃ off hoff, con'.scope s = oAuxVar ci off hoff)) ∧
      ((orChainConstraints F ci acc idx ls hbd).2 = oZeroVar F ∨
       (orChainConstraints F ci acc idx ls hbd).2 = oOneVar F ∨
       (∃ l ∈ F[ci.val]'ci.isLt, (orChainConstraints F ci acc idx ls hbd).2 = oLitVar F l) ∨
       (∃ off hoff, (orChainConstraints F ci acc idx ls hbd).2 = oAuxVar ci off hoff)) := by
    intro acc idx ls
    induction ls generalizing acc idx with
    | nil => intro hbd _ hacc; exact ⟨fun _ h => False.elim (List.not_mem_nil h), hacc⟩
    | cons l rest ih =>
        intro hbd hmem hacc
        dsimp only [orChainConstraints]
        have hl_mem : l ∈ F[ci.val]'ci.isLt := hmem l List.mem_cons_self
        have hlt : ∀ k < 5, 5 * idx + k < cnfOneInThreeSlot F := fun k hk => by
          rw [List.length_cons] at hbd; omega
        have hrec := ih (oAuxVar ci (5 * idx + 4) (hlt 4 (by decide))) (idx + 1)
          (by rw [List.length_cons] at hbd; omega)
          (fun l' hl' => hmem l' (List.mem_cons_of_mem l hl'))
          (hAux _ _)
        refine ⟨fun con' hcon' s => ?_, hrec.2⟩
        rcases List.mem_append.mp hcon' with hhead | htail
        · rcases List.mem_cons.mp hhead with rfl | hhead
          · exact hcon_sub _ _ _ hacc (hAux _ _) (hAux _ _) s
          · rcases List.mem_cons.mp hhead with rfl | hhead
            · exact hcon_sub _ _ _ (hLit l hl_mem) (hAux _ _) (hAux _ _) s
            · rcases List.mem_cons.mp hhead with rfl | hhead
              · exact hcon_sub _ _ _ (hAux _ _) (hAux _ _) (hAux _ _) s
              · rcases List.mem_singleton.mp hhead with rfl
                exact hcon_sub _ _ _ (hAux _ _) (hAux _ _) (Or.inl rfl) s
        · exact hrec.1 con' htail s
  dsimp only [clauseOneInThreeConstraints] at hcon
  rcases heq : F[ci.val]'ci.isLt with _ | ⟨l, tail⟩
  · simp only [heq] at hcon
    rcases List.mem_singleton.mp hcon with rfl
    rw [← heq]
    exact hcon_sub _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) t
  · rcases tail with _ | ⟨l1, rest⟩
    · simp only [heq] at hcon
      rcases List.mem_singleton.mp hcon with rfl
      rw [← heq]
      exact hcon_sub _ _ _ (hLit l (by rw [heq]; exact List.mem_cons_self))
        (Or.inl rfl) (Or.inl rfl) t
    · have hbd := clauseOneInThreeConstraints_bd F ci heq
      simp only [heq, hbd, ↓reduceDIte] at hcon
      have hl0 : l ∈ F[ci.val]'ci.isLt := by rw [heq]; exact List.mem_cons_self
      have hl1 : l1 ∈ F[ci.val]'ci.isLt := by rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hrest : ∀ l' ∈ rest, l' ∈ F[ci.val]'ci.isLt := fun l' hl' => by
        rw [heq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl')
      have hc := hchain (oLitVar F l) 0 rest hbd hrest (hLit l hl0)
      rw [← heq]
      rcases List.mem_append.mp hcon with hch | hfin
      · exact hc.1 con hch t
      · rcases List.mem_cons.mp hfin with rfl | hfin
        · exact hcon_sub _ _ _ hc.2 (hAux _ _) (Or.inl rfl) t
        · rcases List.mem_cons.mp hfin with rfl | hfin
          · exact hcon_sub _ _ _ (hLit l1 hl1) (hAux _ _) (Or.inl rfl) t
          · rcases List.mem_singleton.mp hfin with rfl
            exact hcon_sub _ _ _ (hAux _ _) (hAux _ _) (hAux _ _) t

private theorem clauseOneInThreeConstraints_witness_const_on_false {M : Nat} (F : CNF M)
    (ci : Fin F.length) (con : CSPConstraint oneInThreeTemplate (cnfOneInThreeVarCount F))
    (hcon : con ∈ clauseOneInThreeConstraints F ci) (t : Fin con.rel.arity)
    (a₁ a₂ : Assignment M) (ha₁ : (F[ci.val]'ci.isLt).eval a₁ = false)
    (ha₂ : (F[ci.val]'ci.isLt).eval a₂ = false) :
    oneInThreeBoolWitness F a₁ (con.scope t) = oneInThreeBoolWitness F a₂ (con.scope t) := by
  have lit_false : ∀ (a : Assignment M) (ha : (F[ci.val]'ci.isLt).eval a = false) (l : Lit M),
      l ∈ F[ci.val]'ci.isLt → l.eval a = false := fun a ha l hl => by
    dsimp only [Clause.eval] at ha
    rw [List.any_eq_false] at ha
    exact Bool.eq_false_iff.mpr (ha l hl)
  have hsc := clauseOneInThreeConstraints_scope_mem F ci con hcon t
  rcases hsc with h0 | h1 | ⟨l, hl, hlit⟩ | ⟨off, hoff, haux⟩
  · rw [h0, oneInThreeBoolWitness_oZero, oneInThreeBoolWitness_oZero]
  · rw [h1, oneInThreeBoolWitness_oOne, oneInThreeBoolWitness_oOne]
  · rw [hlit]
    apply Fin.ext
    rw [oneInThreeBoolWitness_oLit, oneInThreeBoolWitness_oLit]
    rw [lit_false a₁ ha₁ l hl, lit_false a₂ ha₂ l hl]
  · rw [haux]
    apply Fin.ext
    rw [(oneInThreeBoolWitness_oAux F a₁ ci off hoff).2,
      (oneInThreeBoolWitness_oAux F a₂ ci off hoff).2]
    exact clauseAuxValAt_congr (0 : Nat) 1 (· + ·) (· * ·) (· - ·) _ _ (F[ci.val]'ci.isLt) off fun l hl => by
      rw [lit_false a₁ ha₁ l hl, lit_false a₂ ha₂ l hl]

/-- **Unsatisfiability of `oneInThreeExpanderCSP n` (`oneInThreeExpanderCSP_unsat`).** -/
theorem oneInThreeExpanderCSP_unsat (n : Nat) :
    CSPUnsat (oneInThreeExpanderCSP n) :=
  (cnfToOneInThreeCSP_unsat_iff (universalExpanderKCNF n)).mp (universalExpanderKCNF_unsat n)

private theorem qml_four_squares_oneInThree {M : Nat} (d₀ d₁ d₂ : QMLPoly M)
    (h0 : ∀ a, d₀.evalQ a = 0 ∨ d₀.evalQ a = 1)
    (h1 : ∀ a, d₁.evalQ a = 0 ∨ d₁.evalQ a = 1)
    (h2 : ∀ a, d₂.evalQ a = 0 ∨ d₂.evalQ a = 1) (a : Assignment M) :
    let o := QMLPoly.one M
    let e₀ := qmlSub o d₀
    let e₁ := qmlSub o d₁
    let e₂ := qmlSub o d₂
    let s₁ := e₀.mul e₁
    let s₂ := (e₀.mul d₁).mul e₂
    let s₃ := (d₀.mul e₁).mul e₂
    let s₄ := (e₀.mul e₁).mul e₂
    (2 - d₀.evalQ a - d₁.evalQ a - d₂.evalQ a) + d₀.evalQ a * d₁.evalQ a * d₂.evalQ a =
      s₁.evalQ a * s₁.evalQ a + s₂.evalQ a * s₂.evalQ a +
      s₃.evalQ a * s₃.evalQ a + s₄.evalQ a * s₄.evalQ a := by
  dsimp only
  rcases h0 a with h00 | h01 <;> rcases h1 a with h10 | h11 <;> rcases h2 a with h20 | h21 <;>
    simp [*] <;> norm_num

private def falsifyClauseQML {M : Nat} (c : Clause M) : QMLPoly M :=
  c.foldr (fun l acc => (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)).mul acc) (QMLPoly.one M)

private theorem falsifyClauseQML_maxDeg_le {M : Nat} (c : Clause M) :
    (falsifyClauseQML c).maxDeg ≤ c.length := by
  dsimp only [falsifyClauseQML]
  induction c with
  | nil => simp
  | cons l ls ih =>
      simp only [List.foldr_cons, List.length_cons]
      have h1 : (qmlSub (QMLPoly.one M) (QMLPoly.ofLit l)).maxDeg ≤ 1 := by
        have := maxDeg_qmlSub_le (QMLPoly.one M) (QMLPoly.ofLit l)
        have hl := QMLPoly.maxDeg_ofLit_le l
        simp at this; omega
      exact le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)

private theorem falsifyClauseQML_evalQ {M : Nat} (c : Clause M) (a : Assignment M) :
    (falsifyClauseQML c).evalQ a = if c.eval a then 0 else 1 := by
  dsimp only [falsifyClauseQML]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.foldr_cons, QMLPoly.evalQ_mul, evalQ_qmlSub, QMLPoly.evalQ_one, ih,
        Clause.eval, List.any_cons]
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.litPoly_eval]
      by_cases hl : l.eval a = true <;> by_cases hls : ls.any (fun l' => l'.eval a) = true <;>
        simp [hl, hls]

private theorem clausePoly_evalQ_falsified {M : Nat} (c : Clause M) (a : Assignment M)
    (hf : c.eval a = false) :
    (QMLPoly.ofClause c).evalQ a = -1 := by
  rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
  have hsum : PNP.ThresholdAndNaturalProofsFrontier.intSum c
      (fun l => if l.eval a then 1 else 0) = 0 := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
        have hls_false : ∀ l' ∈ (l :: ls), l'.eval a = false := fun l' hl' => by
          have := hf; simp only [Clause.eval, List.any_eq_false] at this
          exact Bool.eq_false_iff.mpr (this l' hl')
        have hfl := hls_false l List.mem_cons_self
        have hfls : Clause.eval ls a = false := by
          dsimp only [Clause.eval]; rw [List.any_eq_false]
          intro l' hl'; simp [hls_false l' (List.mem_cons_of_mem l hl')]
        rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, hfl, ih hfls]
        simp
  rw [hsum]; simp

private theorem q_sub3_bool_eq (p0 p1 p2 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] :
    ((((if (decide p0 == false) = true then (1 : ℤ) else 0) +
        ((if (decide p1 == false) = true then 1 else 0) +
         if (decide p2 == false) = true then 1 else 0) - 1 : ℤ) : ℚ)) =
      2 - (if p0 then 1 else 0) - (if p1 then 1 else 0) - (if p2 then 1 else 0) := by
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp [h0, h1, h2] <;> norm_num

private theorem q_prod3_eq_one_of_bool01_ne_zero {x y z : ℚ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hne : x * y * z ≠ 0) : x * y * z = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

/-- **SoS Pullback Pseudo-Expectation (`oneInThreeExpanderCSP_sos_pseudoExpectation`):**
for `12080 ≤ n`, pulling back `universalExpander_sos_pseudoExpectation n hn` along the
degree-`≤ 17` polynomial witness `oneInThreeQMLVal` yields a valid `SoSPseudoExpectation` on
`cspToCNF (oneInThreeExpanderCSP n)` of degree `(2 * ((n / 604 - 1) / 2) - 16) / 102`. -/
noncomputable def oneInThreeExpanderCSP_sos_pseudoExpectation (n : Nat) (hn : 12080 ≤ n) :
    SoSPseudoExpectation ((2 * ((n / 604 - 1) / 2) - 16) / 102)
      (cspToCNF (oneInThreeExpanderCSP n)) := by
  let F := universalExpanderKCNF n
  let M := 3 * n + 1
  let D := 2 * ((n / 604 - 1) / 2) - 16
  let E := universalExpander_sos_pseudoExpectation n hn
  let P : Fin (cnfOneInThreeVarCount F * 2) → QMLPoly M := fun u =>
    let wb := decodeHomVar (by decide : 0 < 2) u
    if wb.2.val = 0 then qmlSub (QMLPoly.one M) (oneInThreeQMLVal F wb.1)
    else oneInThreeQMLVal F wb.1
  have hml : cnfMaxLen F ≤ 17 :=
    cnfMaxLen_le_of_all ((universalExpanderKCNF_props n).2.1 (by omega))
  have hP17 : ∀ u, (P u).maxDeg ≤ 17 := fun u => by
    dsimp only [P]
    have hd := oneInThreeQMLVal_deg F (decodeHomVar (by decide : 0 < 2) u).1
    split_ifs
    · have := maxDeg_qmlSub_le (QMLPoly.one M) (oneInThreeQMLVal F (decodeHomVar (by decide : 0 < 2) u).1)
      simp at this; omega
    · omega
  have hPbool : ∀ u a, (P u).evalQ a = 0 ∨ (P u).evalQ a = 1 := fun u a => by
    dsimp only [P]
    split_ifs
    · rw [evalQ_qmlSub, QMLPoly.evalQ_one, evalQ_oneInThreeQMLVal]
      split_ifs <;> simp
    · rw [evalQ_oneInThreeQMLVal]
      split_ifs <;> simp
  have hP_hom : ∀ (w : Fin (cnfOneInThreeVarCount F)) (b : Fin 2) (a : Assignment M),
      (P (homVar w b)).evalQ a = if oneInThreeBoolWitness F a w = b then 1 else 0 := by
    intro w b a
    dsimp only [P]
    have hdec : decodeHomVar (by decide : 0 < 2) (homVar w b) = (w, b) :=
      decodeHomVar_cspVar (by decide : 0 < 2) w b
    rw [hdec]
    have hlt := (oneInThreeBoolWitness F a w).isLt
    have hblt := b.isLt
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb | hb
    · simp only [hb, ↓reduceIte, evalQ_qmlSub, QMLPoly.evalQ_one, evalQ_oneInThreeQMLVal]
      have hw0 : (oneInThreeBoolWitness F a w).val = 0 ∨ (oneInThreeBoolWitness F a w).val = 1 := by omega
      rcases hw0 with h0 | h1
      · have heq : oneInThreeBoolWitness F a w = b := Fin.ext (by omega)
        simp only [heq, hb, ↓reduceIte, Nat.zero_ne_one, sub_zero]
      · have hne : oneInThreeBoolWitness F a w ≠ b := fun h => by
          have := congrArg Fin.val h; omega
        simp only [hne, h1, ↓reduceIte, sub_self]
    · simp only [hb, Nat.one_ne_zero, ↓reduceIte]
      rw [evalQ_oneInThreeQMLVal]
      have hw0 : (oneInThreeBoolWitness F a w).val = 0 ∨ (oneInThreeBoolWitness F a w).val = 1 := by omega
      rcases hw0 with h0 | h1
      · have hne : oneInThreeBoolWitness F a w ≠ b := fun h => by
          have := congrArg Fin.val h; omega
        simp only [hne, h0, ↓reduceIte, Nat.zero_ne_one]
      · have heq : oneInThreeBoolWitness F a w = b := Fin.ext (by omega)
        simp only [heq, hb, ↓reduceIte]
  have hφ_enc : ∀ a : Assignment M,
      (fun u => decide ((P u).evalQ a = 1)) = encodeCSPAssign (oneInThreeBoolWitness F a) := by
    intro a; funext u
    have hcsp : homVar (decodeHomVar (by decide : 0 < 2) u).1
        (decodeHomVar (by decide : 0 < 2) u).2 = u :=
      cspVar_decodeHomVar (by decide : 0 < 2) u
    have hev := hP_hom (decodeHomVar (by decide : 0 < 2) u).1
      (decodeHomVar (by decide : 0 < 2) u).2 a
    rw [hcsp] at hev
    rw [hev]
    dsimp only [encodeCSPAssign]
    simp only [show 0 < 2 by decide, ↓reduceDIte]
    by_cases h : oneInThreeBoolWitness F a (decodeHomVar (by decide : 0 < 2) u).1 =
        (decodeHomVar (by decide : 0 < 2) u).2 <;> simp [h]
  have hP102 : ∀ u, (P u).maxDeg ≤ 102 := fun u => le_trans (hP17 u) (by decide)
  refine pullbackSoSPseudoExpectation E P hP102 hPbool ?_
  intro c hc r hr
  have hzero_case : (∀ a : Assignment M, (substQML P (QMLPoly.ofClause c)).evalQ a = 0) →
      0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul
        (substQML P (QMLPoly.ofClause c))) := by
    intro h0
    have heq : (((substQML P r).mul (substQML P r)).mul (substQML P (QMLPoly.ofClause c))).Equiv
        (QMLPoly.zero M) := by
      apply qmlPoly_equiv_of_evalQ_eq
      intro a; rw [QMLPoly.evalQ_mul, h0 a, mul_zero, QMLPoly.evalQ_zero]
    rw [evalLinearQ_eq_of_equiv _ heq, evalLinearQ_zero]
  have hsq_nonneg_bound : ∀ s : QMLPoly M, s.maxDeg ≤ 51 →
      0 ≤ evalLinearQ E.mono (((substQML P r).mul s).mul ((substQML P r).mul s)) := fun s hs => by
    refine E.sq_nonneg ((substQML P r).mul s) ?_
    have hr1 : (substQML P r).maxDeg ≤ 17 * r.maxDeg := substQML_maxDeg_le P hP17 r
    have hm : ((substQML P r).mul s).maxDeg ≤ 17 * r.maxDeg + 51 :=
      le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)
    have hmul : 102 * (2 * r.maxDeg + clauseAxDeg c) ≤ D := by
      calc 102 * (2 * r.maxDeg + clauseAxDeg c) ≤ 102 * (D / 102) := Nat.mul_le_mul_left 102 hr
        _ ≤ D := Nat.mul_div_le D 102
    have hax1 : 1 ≤ clauseAxDeg c := by
      dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
      rcases List.mem_append.mp hc with h12 | hforb
      · rcases List.mem_append.mp h12 with htot | hexcl
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp htot
          simp [SheraliAdamsCore.clauseAxDeg, List.finRange]
        · obtain ⟨w, _, hb1⟩ := List.mem_flatMap.mp hexcl
          obtain ⟨a₁, _, hb2⟩ := List.mem_flatMap.mp hb1
          obtain ⟨a₂, _, rfl⟩ := List.mem_map.mp hb2
          simp [SheraliAdamsCore.clauseAxDeg]
      · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
        obtain ⟨con, hcon_in, ht_con⟩ := List.mem_flatMap.mp ht_in
        obtain ⟨τ, _, rfl⟩ := List.mem_map.mp ht_con
        have har : con.rel.arity = 3 := by
          have hmem := con.rel_mem
          dsimp only [oneInThreeTemplate] at hmem
          rcases List.mem_singleton.mp hmem with heq
          rw [heq]; rfl
        simp [SheraliAdamsCore.clauseAxDeg, List.finRange, har]
    omega
  dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
  rcases List.mem_append.mp hc with h12 | hforb
  · rcases List.mem_append.mp h12 with htot | hexcl
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp htot
      apply hzero_case; intro a
      rw [evalQ_substQML P hPbool, hφ_enc]
      have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
      rw [hfr2]
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
      simp only [List.map_cons, List.map_nil, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_nil, add_zero, encodeCSPAssign_cspVar,
        Lit.eval]
      have hlt := (oneInThreeBoolWitness F a w).isLt
      have h01 : (oneInThreeBoolWitness F a w).val = 0 ∨ (oneInThreeBoolWitness F a w).val = 1 := by omega
      rcases h01 with h0 | h1
      · have : oneInThreeBoolWitness F a w = ⟨0, by decide⟩ := Fin.ext h0; simp [this]
      · have : oneInThreeBoolWitness F a w = ⟨1, by decide⟩ := Fin.ext h1; simp [this]
    · obtain ⟨w, _, hb1⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨a₁, _, hb2⟩ := List.mem_flatMap.mp hb1
      obtain ⟨a₂, ha₂_f, rfl⟩ := List.mem_map.mp hb2
      have hne : a₁ ≠ a₂ := of_decide_eq_true (List.mem_filter.mp ha₂_f).2
      apply hzero_case; intro a
      rw [evalQ_substQML P hPbool, hφ_enc]
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
      simp only [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_nil, add_zero, encodeCSPAssign_cspVar,
        Lit.eval]
      by_cases h1 : oneInThreeBoolWitness F a w = a₁
      · have h2 : oneInThreeBoolWitness F a w ≠ a₂ := h1 ▸ hne
        simp [h1, hne]
      · have hlt := (oneInThreeBoolWitness F a w).isLt
        have ha1_lt := a₁.isLt; have ha2_lt := a₂.isLt
        rcases (by omega : a₁.val = 0 ∨ a₁.val = 1) with ha1 | ha1 <;>
          rcases (by omega : a₂.val = 0 ∨ a₂.val = 1) with ha2 | ha2
        · exfalso; exact hne (Fin.ext (by omega))
        · have h01 : (oneInThreeBoolWitness F a w).val = 0 ∨
              (oneInThreeBoolWitness F a w).val = 1 := by omega
          have h21 : a₂ ≠ a₁ := hne.symm
          rcases h01 with h0 | h0'
          · exfalso; exact h1 (Fin.ext (by omega))
          · have h2 : oneInThreeBoolWitness F a w = a₂ := Fin.ext (by omega)
            simp [h2, h21]
        · have h01 : (oneInThreeBoolWitness F a w).val = 0 ∨
              (oneInThreeBoolWitness F a w).val = 1 := by omega
          have h21 : a₂ ≠ a₁ := hne.symm
          rcases h01 with h0 | h0'
          · have h2 : oneInThreeBoolWitness F a w = a₂ := Fin.ext (by omega)
            simp [h2, h21]
          · exfalso; exact h1 (Fin.ext (by omega))
        · exfalso; exact hne (Fin.ext (by omega))
  · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
    obtain ⟨con, hcon_in, ht_con⟩ := List.mem_flatMap.mp ht_in
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
    have hτ_false : con.rel.holds τ = false := by
      have hb := (List.mem_filter.mp hτ_f).2
      cases hr : con.rel.holds τ with
      | false => rfl
      | true => rw [hr] at hb; cases hb
    have hrel : con.rel = oneInThreeRel := by
      have hmem := con.rel_mem
      dsimp only [oneInThreeTemplate] at hmem
      exact List.mem_singleton.mp hmem
    have har : con.rel.arity = 3 := by rw [hrel]; rfl
    let i0 : Fin con.rel.arity := ⟨0, by omega⟩
    let i1 : Fin con.rel.arity := ⟨1, by omega⟩
    let i2 : Fin con.rel.arity := ⟨2, by omega⟩
    have hfr : List.finRange con.rel.arity = [i0, i1, i2] := by
      apply List.ext_getElem
      · simp [har]
      · intro k hk1 hk2
        simp [har] at hk1
        apply Fin.ext
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [i0, i1, i2]
    let cl_forb := ((List.finRange con.rel.arity).map
      fun i => (con.scope i, τ i)).map fun p => (⟨homVar p.1 p.2, false⟩ : Lit (cnfOneInThreeVarCount F * 2))
    let d0 := P (homVar (con.scope i0) (τ i0))
    let d1 := P (homVar (con.scope i1) (τ i1))
    let d2 := P (homVar (con.scope i2) (τ i2))
    have hd_deg : d0.maxDeg ≤ 17 ∧ d1.maxDeg ≤ 17 ∧ d2.maxDeg ≤ 17 :=
      ⟨hP17 _, hP17 _, hP17 _⟩
    have hd_bool : (∀ a, d0.evalQ a = 0 ∨ d0.evalQ a = 1) ∧
        (∀ a, d1.evalQ a = 0 ∨ d1.evalQ a = 1) ∧
        (∀ a, d2.evalQ a = 0 ∨ d2.evalQ a = 1) :=
      ⟨hPbool _, hPbool _, hPbool _⟩
    have hsub_eval : ∀ a : Assignment M,
        (substQML P (QMLPoly.ofClause cl_forb)).evalQ a =
          2 - d0.evalQ a - d1.evalQ a - d2.evalQ a := fun a => by
      rw [evalQ_substQML P hPbool, hφ_enc]
      dsimp only [cl_forb]; rw [hfr]
      dsimp only [QMLPoly.ofClause]
      rw [QMLPoly.evalQ_ofMLPoly, SheraliAdamsCore.clausePoly_eval_eq]
      simp only [List.map_cons, List.map_nil, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_nil, add_zero, encodeCSPAssign_cspVar,
        Lit.eval]
      dsimp only [d0, d1, d2]
      rw [hP_hom (con.scope i0) (τ i0) a, hP_hom (con.scope i1) (τ i1) a,
        hP_hom (con.scope i2) (τ i2) a]
      exact q_sub3_bool_eq
        (oneInThreeBoolWitness F a (con.scope i0) = τ i0)
        (oneInThreeBoolWitness F a (con.scope i1) = τ i1)
        (oneInThreeBoolWitness F a (con.scope i2) = τ i2)
    let q0 := (QMLPoly.one M).add (d0.scale (-1))
    let q1 := (QMLPoly.one M).add (d1.scale (-1))
    let q2 := (QMLPoly.one M).add (d2.scale (-1))
    let s₁ := q0.mul q1
    let s₂ := (q0.mul d1).mul q2
    let s₃ := (d0.mul q1).mul q2
    let s₄ := (q0.mul q1).mul q2
    have hq_deg : q0.maxDeg ≤ 17 ∧ q1.maxDeg ≤ 17 ∧ q2.maxDeg ≤ 17 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (by simp)
          (le_trans (QMLPoly.maxDeg_scale_le (-1) _) ?_))
        first | exact hd_deg.1 | exact hd_deg.2.1 | exact hd_deg.2.2
    have hs_deg : s₁.maxDeg ≤ 51 ∧ s₂.maxDeg ≤ 51 ∧ s₃.maxDeg ≤ 51 ∧ s₄.maxDeg ≤ 51 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)
      · exact le_trans (QMLPoly.maxDeg_mul_le _ _)
          (Nat.add_le_add (le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)) hq_deg.2.2)
      · exact le_trans (QMLPoly.maxDeg_mul_le _ _)
          (Nat.add_le_add (le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)) hq_deg.2.2)
      · exact le_trans (QMLPoly.maxDeg_mul_le _ _)
          (Nat.add_le_add (le_trans (QMLPoly.maxDeg_mul_le _ _) (by omega)) hq_deg.2.2)
    let sqSum := (((s₁.mul s₁).add (s₂.mul s₂)).add (s₃.mul s₃)).add (s₄.mul s₄)
    have hsqSum_eval : ∀ a : Assignment M,
        sqSum.evalQ a =
          (2 - d0.evalQ a - d1.evalQ a - d2.evalQ a) + d0.evalQ a * d1.evalQ a * d2.evalQ a := fun a => by
      have hid := qml_four_squares_oneInThree d0 d1 d2 hd_bool.1 hd_bool.2.1 hd_bool.2.2 a
      dsimp only [sqSum, s₁, s₂, s₃, s₄, q0, q1, q2]
      simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_one]
      have hsub_eq : ∀ p : QMLPoly M, p.evalQ a + (-1) * p.evalQ a = 0 := fun _ => by ring
      dsimp only at hid
      simpa [qmlSub, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_one] using hid.symm
    have hsqSum_nonneg : 0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul sqSum) := by
      let pr := substQML P r
      have heq : ((pr.mul pr).mul sqSum).Equiv
          ((((((pr.mul s₁).mul (pr.mul s₁)).add ((pr.mul s₂).mul (pr.mul s₂))).add
            ((pr.mul s₃).mul (pr.mul s₃))).add ((pr.mul s₄).mul (pr.mul s₄)))) := by
        apply qmlPoly_equiv_of_evalQ_eq; intro a
        simp only [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, sqSum]
        ring
      rw [evalLinearQ_eq_of_equiv _ heq, evalLinearQ_add, evalLinearQ_add, evalLinearQ_add]
      exact add_nonneg (add_nonneg (add_nonneg (hsq_nonneg_bound s₁ hs_deg.1)
        (hsq_nonneg_bound s₂ hs_deg.2.1)) (hsq_nonneg_bound s₃ hs_deg.2.2.1))
        (hsq_nonneg_bound s₄ hs_deg.2.2.2)
    have hsat_ne : ∀ a : Assignment M, con.satisfiedBy (oneInThreeBoolWitness F a) = true →
        d0.evalQ a * d1.evalQ a * d2.evalQ a = 0 := fun a hsat => by
      have hne : (fun k => oneInThreeBoolWitness F a (con.scope k)) ≠ τ := by
        intro heq
        dsimp only [CSPConstraint.satisfiedBy] at hsat
        rw [heq, hτ_false] at hsat
        cases hsat
      have hex : ∃ k : Fin con.rel.arity, oneInThreeBoolWitness F a (con.scope k) ≠ τ k := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hval : (P (homVar (con.scope k) (τ k))).evalQ a = 0 := by
        rw [hP_hom]; simp [hk]
      have hk012 : k = i0 ∨ k = i1 ∨ k = i2 := by
        have hlt := k.isLt
        rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hk012 with rfl | rfl | rfl <;> simp [d0, d1, d2, hval]
    have hprod_zero : (∀ a : Assignment M, d0.evalQ a * d1.evalQ a * d2.evalQ a = 0) →
        0 ≤ evalLinearQ E.mono (((substQML P r).mul (substQML P r)).mul
          (substQML P (QMLPoly.ofClause cl_forb))) := fun hdp0 => by
      have heq : (substQML P (QMLPoly.ofClause cl_forb)).Equiv sqSum := by
        apply qmlPoly_equiv_of_evalQ_eq; intro a
        rw [hsub_eval a, hsqSum_eval a, hdp0 a, add_zero]
      have heq2 : (((substQML P r).mul (substQML P r)).mul
          (substQML P (QMLPoly.ofClause cl_forb))).Equiv
          (((substQML P r).mul (substQML P r)).mul sqSum) :=
        QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) heq
      rw [evalLinearQ_eq_of_equiv _ heq2]
      exact hsqSum_nonneg
    dsimp only [oneInThreeExpanderCSP, cnfToOneInThreeCSP] at hcon_in
    rcases List.mem_cons.mp hcon_in with rfl | hrest
    · refine hprod_zero fun a => hsat_ne a ?_
      rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oZero, oneInThreeBoolWitness_oOne]
      rfl
    · rcases List.mem_append.mp hrest with hneg | hcl
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hneg
        refine hprod_zero fun a => hsat_ne a ?_
        rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oPos, oneInThreeBoolWitness_oNeg,
          oneInThreeBoolWitness_oZero]
        cases a v <;> rfl
      · obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp hcl
        let cl₀ := F[ci.val]'ci.isLt
        by_cases hex_f : ∃ a0 : Assignment M, cl₀.eval a0 = false
        · obtain ⟨a0, ha0⟩ := hex_f
          have hconst_prod : ∀ a : Assignment M, cl₀.eval a = false →
              d0.evalQ a * d1.evalQ a * d2.evalQ a = d0.evalQ a0 * d1.evalQ a0 * d2.evalQ a0 := fun a ha_f => by
            have hc : ∀ k, (P (homVar (con.scope k) (τ k))).evalQ a =
                (P (homVar (con.scope k) (τ k))).evalQ a0 := fun k => by
              rw [hP_hom, hP_hom, clauseOneInThreeConstraints_witness_const_on_false F ci con hci k a a0 ha_f ha0]
            dsimp only [d0, d1, d2]; rw [hc i0, hc i1, hc i2]
          by_cases hhit : d0.evalQ a0 * d1.evalQ a0 * d2.evalQ a0 = 0
          · refine hprod_zero fun a => ?_
            by_cases ha : cl₀.eval a = true
            · exact hsat_ne a (clauseOneInThreeConstraints_sat F ci a ha con hci)
            · rw [hconst_prod a (Bool.eq_false_iff.mpr ha), hhit]
          · have hd_prod_1 : ∀ a : Assignment M,
                d0.evalQ a * d1.evalQ a * d2.evalQ a =
                  -(((falsifyClauseQML cl₀).mul (falsifyClauseQML cl₀)).mul (QMLPoly.ofClause cl₀)).evalQ a := by
              intro a
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, falsifyClauseQML_evalQ]
              by_cases ha : cl₀.eval a = true
              · have hcs := clauseOneInThreeConstraints_sat F ci a ha con hci
                rw [hsat_ne a hcs]; simp [ha]
              · have ha_f : cl₀.eval a = false := Bool.eq_false_iff.mpr ha
                have hcf := clausePoly_evalQ_falsified cl₀ a ha_f
                have h10 : d0.evalQ a0 * d1.evalQ a0 * d2.evalQ a0 = 1 :=
                  q_prod3_eq_one_of_bool01_ne_zero (hd_bool.1 a0) (hd_bool.2.1 a0) (hd_bool.2.2 a0) hhit
                rw [hconst_prod a ha_f, h10, ha_f, hcf]
                simp
            let pr := substQML P r
            let Fp := pr.mul (falsifyClauseQML cl₀)
            have heq_f : ((pr.mul pr).mul (substQML P (QMLPoly.ofClause cl_forb))).Equiv
                (((pr.mul pr).mul sqSum).add ((Fp.mul Fp).mul (QMLPoly.ofClause cl₀))) := by
              apply qmlPoly_equiv_of_evalQ_eq; intro a
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul,
                QMLPoly.evalQ_mul, hsub_eval a, hsqSum_eval a]
              have hdp := hd_prod_1 a
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, falsifyClauseQML_evalQ] at hdp
              have hcl_neg : -(((if cl₀.eval a then (0 : ℚ) else 1) * (if cl₀.eval a then (0 : ℚ) else 1)) *
                  (QMLPoly.ofClause cl₀).evalQ a) = d0.evalQ a * d1.evalQ a * d2.evalQ a := hdp.symm
              dsimp only [Fp]; simp only [QMLPoly.evalQ_mul, falsifyClauseQML_evalQ]
              calc (pr.evalQ a * pr.evalQ a) * (2 - d0.evalQ a - d1.evalQ a - d2.evalQ a)
                  = (pr.evalQ a * pr.evalQ a) * (2 - d0.evalQ a - d1.evalQ a - d2.evalQ a +
                      d0.evalQ a * d1.evalQ a * d2.evalQ a) +
                    (pr.evalQ a * pr.evalQ a) * -(d0.evalQ a * d1.evalQ a * d2.evalQ a) := by ring
                _ = _ := by rw [← hcl_neg]; ring
            rw [evalLinearQ_eq_of_equiv _ heq_f, evalLinearQ_add]
            refine add_nonneg hsqSum_nonneg (E.axiom_nonneg cl₀ (List.getElem_mem ci.isLt) Fp ?_)
            have hr1 : pr.maxDeg ≤ 17 * r.maxDeg := substQML_maxDeg_le P hP17 r
            have hfc : (falsifyClauseQML cl₀).maxDeg ≤ 17 :=
              le_trans (falsifyClauseQML_maxDeg_le cl₀)
                ((universalExpanderKCNF_props n).2.1 (by omega) cl₀ (List.getElem_mem ci.isLt))
            have hFp : Fp.maxDeg ≤ 17 * r.maxDeg + 17 :=
              le_trans (QMLPoly.maxDeg_mul_le pr (falsifyClauseQML cl₀)) (by omega)
            have hcl_ax : clauseAxDeg cl₀ ≤ 1 := by
              dsimp only [SheraliAdamsCore.clauseAxDeg]; split_ifs <;> omega
            have hax1 : 1 ≤ clauseAxDeg cl_forb := by
              dsimp only [cl_forb]; simp [SheraliAdamsCore.clauseAxDeg, hfr]
            have hmul : 102 * (2 * r.maxDeg + clauseAxDeg cl_forb) ≤ D := by
              calc 102 * (2 * r.maxDeg + clauseAxDeg cl_forb) ≤ 102 * (D / 102) := Nat.mul_le_mul_left 102 hr
                _ ≤ D := Nat.mul_div_le D 102
            omega
        · refine hprod_zero fun a => hsat_ne a ?_
          push Not at hex_f
          have ha : cl₀.eval a = true := Bool.eq_true_of_not_eq_false (hex_f a)
          exact clauseOneInThreeConstraints_sat F ci a ha con hci

private def shiftPCStep1in3 {R : Type} {n : Nat} (off : Nat) : PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep j
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
  | .mulVar i v => .mulVar (i + off) v

private theorem pcLinesAux_shift_1in3 {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (pref : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms (pref ++ acc) (steps.map (shiftPCStep1in3 pref.length)) =
        pref ++ pcLinesAux axioms acc steps
  | [], _ => rfl
  | s :: rest, acc => by
      rw [List.map_cons, pcLinesAux, pcLinesAux]
      have hstep : pcEvalStep axioms (pref ++ acc) (shiftPCStep1in3 pref.length s) =
          pcEvalStep axioms acc s := by
        cases s with
        | axiomStep _ => rfl
        | boolStep _ => rfl
        | lincomb a i₁ b i₂ =>
            dsimp only [shiftPCStep1in3, pcEvalStep]
            have hg : ∀ k, (pref ++ acc).getD (k + pref.length) 0 = acc.getD k 0 := fun k => by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            rw [hg i₁, hg i₂]
        | mulVar i v =>
            dsimp only [shiftPCStep1in3, pcEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      rw [hstep, List.append_assoc]
      exact pcLinesAux_shift_1in3 axioms pref rest (acc ++ [pcEvalStep axioms acc s])

private theorem getD_of_getLast?_some_1in3 {α : Type} [Inhabited α] {l : List α} {x : α}
    (h : l.getLast? = some x) : 0 < l.length ∧ l.getD (l.length - 1) default = x := by
  cases l with
  | nil => simp at h
  | cons a rest =>
      refine ⟨Nat.succ_pos _, ?_⟩
      have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at h
      injection h with hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        ← List.getLast_eq_getElem hne]
      exact hl

private theorem pcDerives_mono_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d₁ d₂ : Nat} {q : MvPolynomial (Fin n) R}
    (hd : d₁ ≤ d₂) (h : PCDerivesAtDeg R axioms d₁ q) : PCDerivesAtDeg R axioms d₂ q := by
  obtain ⟨steps, hl, hdeg⟩ := h
  exact ⟨steps, hl, fun p hp => le_trans (hdeg p hp) hd⟩

private theorem pcDerives_zero_1in3 {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) :
    PCDerivesAtDeg R axioms d 0 := by
  refine ⟨[.lincomb 0 0 0 0], ?_, ?_⟩
  · simp [pcLines, pcLinesAux, pcEvalStep]
  · intro p hp
    simp only [pcLines, pcLinesAux, pcEvalStep, zero_smul, add_zero, List.nil_append,
      List.mem_singleton] at hp
    subst hp; simp [polyDeg]

private theorem pcDerives_axiom_mem_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {f : MvPolynomial (Fin n) R} (hf : f ∈ axioms)
    {d : Nat} (hd : polyDeg f ≤ d) : PCDerivesAtDeg R axioms d f := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  refine ⟨[.axiomStep j], ?_, ?_⟩
  · simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · intro p hp
    simp only [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, List.nil_append, List.mem_singleton] at hp
    subst hp; exact hd

private theorem pcDerives_lincomb_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (a b : R) (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (a • p + b • q) := by
  obtain ⟨s₁, hl₁, hd₁⟩ := hp
  obtain ⟨s₂, hl₂, hd₂⟩ := hq
  let L₁ := pcLines axioms s₁
  let L₂ := pcLines axioms s₂
  have h1 := getD_of_getLast?_some_1in3 (α := MvPolynomial (Fin n) R) hl₁
  have h2 := getD_of_getLast?_some_1in3 (α := MvPolynomial (Fin n) R) hl₂
  let comb := s₁ ++ s₂.map (shiftPCStep1in3 L₁.length) ++
    [.lincomb a (L₁.length - 1) b (L₁.length + (L₂.length - 1))]
  have hlines_pre : pcLines axioms (s₁ ++ s₂.map (shiftPCStep1in3 L₁.length)) = L₁ ++ L₂ := by
    dsimp only [pcLines, L₁, L₂]
    rw [PNP.AlgebraicProofCore.pcLinesAux_append]
    have h := pcLinesAux_shift_1in3 axioms (pcLinesAux axioms [] s₁) s₂ []
    rw [List.append_nil] at h; exact h
  have hget1 : (L₁ ++ L₂).getD (L₁.length - 1) 0 = p := by
    have hL1 : 0 < L₁.length := h1.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    exact h1.2
  have hget2 : (L₁ ++ L₂).getD (L₁.length + (L₂.length - 1)) 0 = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact h2.2
  have hlines : pcLines axioms comb = (L₁ ++ L₂) ++ [a • p + b • q] := by
    dsimp only [pcLines, comb]
    rw [PNP.AlgebraicProofCore.pcLinesAux_append]
    change pcLinesAux axioms (pcLines axioms (s₁ ++ s₂.map (shiftPCStep1in3 L₁.length))) _ = _
    rw [hlines_pre]
    simp only [pcLinesAux, pcEvalStep, hget1, hget2]
  refine ⟨comb, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
  rw [hlines] at hr
  rcases List.mem_append.mp hr with h12 | hlast
  · rcases List.mem_append.mp h12 with hL1 | hL2
    · exact hd₁ r hL1
    · exact hd₂ r hL2
  · obtain rfl := List.mem_singleton.mp hlast
    have hp_d : polyDeg p ≤ d := hd₁ p (List.mem_of_getLast? hl₁)
    have hq_d : polyDeg q ≤ d := hd₂ q (List.mem_of_getLast? hl₂)
    dsimp only [polyDeg] at hp_d hq_d ⊢
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_smul_le a p) hp_d
    · exact le_trans (MvPolynomial.totalDegree_smul_le b q) hq_d

private theorem pcDerives_add_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (p + q) := by
  simpa only [one_smul] using pcDerives_lincomb_1in3 (1 : R) 1 hp hq

private theorem pcDerives_smul_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (a : R) {p : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) : PCDerivesAtDeg R axioms d (a • p) := by
  simpa only [zero_smul, add_zero] using pcDerives_lincomb_1in3 a (0 : R) hp hp

private theorem pcDerives_mulVar_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (v : Fin n) (hd : d ≤ d') (hdeg : polyDeg (MvPolynomial.X v * p) ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (MvPolynomial.X v * p) := by
  obtain ⟨s, hl, hds⟩ := hp
  let L := pcLines axioms s
  have h1 := getD_of_getLast?_some_1in3 (α := MvPolynomial (Fin n) R) hl
  let steps := s ++ [.mulVar (L.length - 1) v]
  have hlines : pcLines axioms steps = L ++ [MvPolynomial.X v * p] := by
    dsimp only [pcLines, steps]
    rw [PNP.AlgebraicProofCore.pcLinesAux_append]
    change pcLinesAux axioms L [.mulVar (L.length - 1) v] = _
    simp only [pcLinesAux, pcEvalStep]
    rw [show (0 : MvPolynomial (Fin n) R) = default from rfl, h1.2]
  refine ⟨steps, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
  rw [hlines] at hr
  rcases List.mem_append.mp hr with hL | hlast
  · exact le_trans (hds r hL) hd
  · obtain rfl := List.mem_singleton.mp hlast; exact hdeg

private theorem pcDerives_mul_monomial_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (μ : Fin n →₀ Nat) (c : R) (hd : d ≤ d')
    (hdeg : μ.sum (fun _ e => e) + polyDeg p ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (MvPolynomial.monomial μ c * p) := by
  induction hk : μ.sum (fun _ e => e) generalizing μ p d with
  | zero =>
      have hμ0 : μ = 0 := by
        ext v; by_contra hne
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hmem
        change μ v ≤ μ.sum (fun _ e => e) at hle
        have hpos : 0 < μ v := Nat.pos_of_ne_zero hne
        omega
      subst hμ0
      have hm : MvPolynomial.monomial (0 : Fin n →₀ Nat) c * p = c • p := by
        have h0 : MvPolynomial.monomial (0 : Fin n →₀ Nat) c = MvPolynomial.C c := by
          ext ν; simp [MvPolynomial.coeff_C, eq_comm]
        rw [h0, MvPolynomial.C_mul']
      rw [hm]
      exact pcDerives_mono_1in3 hd (pcDerives_smul_1in3 c hp)
  | succ k ih =>
      have hex : ∃ v : Fin n, 0 < μ v := by
        by_contra hall; push Not at hall
        have hμ0 : μ = 0 := by ext v; exact Nat.eq_zero_of_le_zero (hall v)
        rw [hμ0] at hk; simp at hk
      obtain ⟨v, hv⟩ := hex
      let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
      have hμ_eq : μ = Finsupp.single v 1 + μ' := by
        ext u; dsimp only [μ']; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp; omega
        · simp [huv]
      have hsum' : μ'.sum (fun _ e => e) = k := by
        have hadd := Finsupp.sum_add_index' (f := Finsupp.single v 1) (g := μ')
          (h := fun (_ : Fin n) (e : Nat) => e) (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hμ_eq, hk, Finsupp.sum_single_index rfl] at hadd; omega
      have hXdeg : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have h2 := polyDeg_X_le (R := R) v
        dsimp only [polyDeg] at h2 ⊢; omega
      have hXp : PCDerivesAtDeg R axioms d' (MvPolynomial.X v * p) :=
        pcDerives_mulVar_1in3 v hd (by omega) hp
      have hrec := ih μ' (le_refl d') (by omega) hXp hsum'
      have hmeq : MvPolynomial.monomial μ c * p = MvPolynomial.monomial μ' c * (MvPolynomial.X v * p) := by
        have hm1 : MvPolynomial.monomial μ c = MvPolynomial.monomial μ' c * MvPolynomial.X v := by
          rw [hμ_eq, add_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hm1, mul_assoc]
      rw [hmeq]; exact hrec

private theorem pcDerives_mul_poly_1in3 {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (r : MvPolynomial (Fin n) R) (hd : d ≤ d')
    (hdeg : polyDeg r + polyDeg p ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (r * p) := by
  rw [MvPolynomial.as_sum r, Finset.sum_mul]
  suffices hfin : ∀ s : Finset (Fin n →₀ Nat),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ polyDeg r) →
      PCDerivesAtDeg R axioms d' (∑ μ ∈ s, MvPolynomial.monomial μ (r.coeff μ) * p) from
    hfin r.support fun μ hμ =>
      Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  intro s hs
  induction s using Finset.induction with
  | empty => simpa using pcDerives_zero_1in3 axioms d'
  | @insert μ t hμ ih =>
      rw [Finset.sum_insert hμ]
      refine pcDerives_add_1in3 ?_ (ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν))
      have hμ_le := hs μ (Finset.mem_insert_self μ t)
      exact pcDerives_mul_monomial_1in3 μ (r.coeff μ) hd (by omega) hp

private theorem pcrDerives_pcToPcr_clausePoly {R : Type} [CommRing R] {M : Nat}
    (cnf : CNF M) {cl : Clause M} (hcl : cl ∈ cnf) :
    PCDerivesAtDeg R (pcrAxioms R cnf) (max cl.length 1)
      (MvPolynomial.rename (fun v : Fin M => pcrVar v true) (clausePoly R cl)) := by
  let emb : Fin M → Fin (2 * M) := fun v => pcrVar v true
  have hdiff : ∀ c : Clause M,
      PCDerivesAtDeg R (pcrAxioms R cnf) (max c.length 1)
        (MvPolynomial.rename emb (clausePoly R c) - pcrClausePoly R c) := by
    intro c; induction c with
    | nil =>
        have hz : MvPolynomial.rename emb (clausePoly R ([] : Clause M)) -
            pcrClausePoly R ([] : Clause M) = 0 := by
          simp [clausePoly, pcrClausePoly]
        rw [hz]; exact pcDerives_zero_1in3 _ _
    | cons l ls ih =>
        have hlen : max ls.length 1 ≤ max (l :: ls).length 1 := by simp
        have hsub_l : PCDerivesAtDeg R (pcrAxioms R cnf) 1
            (MvPolynomial.rename emb (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign))) := by
          cases hs : l.sign
          · have hz : MvPolynomial.rename emb (litPoly R l) -
                MvPolynomial.X (pcrVar l.var (!l.sign)) = 0 := by
              simp [litPoly, emb, hs]
            simp only [hs] at hz ⊢
            rw [hz]; exact pcDerives_zero_1in3 _ _
          · have hmem : twinBoolAx R l.var ∈ pcrAxioms R cnf :=
              List.mem_append_right _ (List.mem_map.mpr ⟨l.var, List.mem_finRange l.var, rfl⟩)
            have hdeg : polyDeg (twinBoolAx R l.var) ≤ 1 := by
              dsimp only [twinBoolAx]
              refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by simp [polyDeg]))
              dsimp only [polyDeg]
              exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (polyDeg_X_le _) (polyDeg_X_le _))
            have htw := pcDerives_smul_1in3 (-1 : R) (pcDerives_axiom_mem_1in3 hmem hdeg)
            have heq : (-1 : R) • twinBoolAx R l.var =
                MvPolynomial.rename emb (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign)) := by
              dsimp only [twinBoolAx, litPoly, emb]; simp only [hs, Bool.not_true, ↓reduceIte,
                map_sub, map_one, MvPolynomial.rename_X, neg_smul, one_smul]
              ring
            rw [heq] at htw
            simpa [hs] using htw
        have hdeg_cls : polyDeg (MvPolynomial.rename emb (clausePoly R ls)) ≤ ls.length := by
          have h1 := polyDeg_clausePoly_le R ls
          dsimp only [polyDeg] at h1 ⊢
          exact le_trans (MvPolynomial.totalDegree_rename_le emb _) h1
        have hdeg_xl : polyDeg (MvPolynomial.X (pcrVar l.var (!l.sign)) : MvPolynomial (Fin (2 * M)) R) ≤ 1 :=
          polyDeg_X_le _
        have hdeg_diff : polyDeg (MvPolynomial.rename emb (litPoly R l) -
            MvPolynomial.X (pcrVar l.var (!l.sign))) ≤ 1 := by
          cases hs : l.sign <;> dsimp only [litPoly, emb] <;> simp only [hs, Bool.false_eq_true,
            ↓reduceIte, Bool.not_false, Bool.not_true, map_sub, map_one, MvPolynomial.rename_X]
          · simp [polyDeg]
          · exact le_trans (polyDeg_sub_le _ _) (max_le (le_trans (polyDeg_one_sub_le _) (polyDeg_X_le _))
              (polyDeg_X_le _))
        have hlen_cons : (l :: ls).length = ls.length + 1 := rfl
        have hmax_cons : max (l :: ls).length 1 = ls.length + 1 := by rw [hlen_cons]; omega
        have h1 : PCDerivesAtDeg R (pcrAxioms R cnf) (max (l :: ls).length 1)
            ((MvPolynomial.rename emb (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign))) *
              MvPolynomial.rename emb (clausePoly R ls)) := by
          have hmul := pcDerives_mul_poly_1in3 (d' := max (l :: ls).length 1)
            (MvPolynomial.rename emb (clausePoly R ls))
            (by omega) (by rw [hmax_cons]; omega) hsub_l
          rwa [mul_comm (MvPolynomial.rename emb (clausePoly R ls))] at hmul
        have h2 : PCDerivesAtDeg R (pcrAxioms R cnf) (max (l :: ls).length 1)
            (MvPolynomial.X (pcrVar l.var (!l.sign)) *
              (MvPolynomial.rename emb (clausePoly R ls) - pcrClausePoly R ls)) :=
          pcDerives_mul_poly_1in3 (MvPolynomial.X (pcrVar l.var (!l.sign)))
            hlen (by
              have hle : polyDeg (MvPolynomial.rename emb (clausePoly R ls) - pcrClausePoly R ls) ≤
                  ls.length := by
                refine le_trans (polyDeg_sub_le _ _) (max_le hdeg_cls ?_)
                dsimp only [pcrClausePoly, polyDeg]
                clear ih h1 hsub_l hlen hdeg_cls hdeg_xl hdeg_diff hlen_cons hmax_cons
                induction ls with
                | nil => simp
                | cons l' ls' ih' =>
                    simp only [List.map_cons, List.prod_cons, List.length_cons]
                    have hx := polyDeg_X_le (R := R) (pcrVar l'.var (!l'.sign))
                    dsimp only [polyDeg] at hx
                    have hm := MvPolynomial.totalDegree_mul
                      (MvPolynomial.X (pcrVar l'.var (!l'.sign)) : MvPolynomial (Fin (2 * M)) R)
                      (List.map (fun l => MvPolynomial.X (pcrVar l.var (!l.sign))) ls').prod
                    omega
              omega) ih
        have hsum := pcDerives_add_1in3 h1 h2
        have hpol_eq : (MvPolynomial.rename emb (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign))) *
              MvPolynomial.rename emb (clausePoly R ls) +
            MvPolynomial.X (pcrVar l.var (!l.sign)) *
              (MvPolynomial.rename emb (clausePoly R ls) - pcrClausePoly R ls) =
            MvPolynomial.rename emb (clausePoly R (l :: ls)) - pcrClausePoly R (l :: ls) := by
          simp only [clausePoly, pcrClausePoly, List.map_cons, List.prod_cons, map_mul]
          ring
        rwa [← hpol_eq]
  have hpcr_mem : pcrClausePoly R cl ∈ pcrAxioms R cnf :=
    List.mem_append_left _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
  have hpcr_deg : polyDeg (pcrClausePoly R cl) ≤ max cl.length 1 := by
    have hle : polyDeg (pcrClausePoly R cl) ≤ cl.length := by
      dsimp only [pcrClausePoly, polyDeg]
      clear hpcr_mem hcl
      induction cl with
      | nil => simp
      | cons l ls ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          have hx := polyDeg_X_le (R := R) (pcrVar l.var (!l.sign))
          dsimp only [polyDeg] at hx
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_comm 1 ls.length ▸ Nat.add_le_add hx ih)
    omega
  have hadd := pcDerives_add_1in3 (hdiff cl) (pcDerives_axiom_mem_1in3 hpcr_mem hpcr_deg)
  simpa [emb, sub_add_cancel] using hadd

/-- **`PC_F` and `PCR_F` Linear Degree Lower Bounds on `oneInThreeExpanderCSP n`
(`oneInThreeExpanderCSP_pc_pcr_deg_lb`):**
for **EVERY `[Field F]`** and every `30804 ≤ n`, every `PCProof F` and every `PCRProof F` of
`cspToCNF (oneInThreeExpanderCSP n)` requires degree `≥ ((n / 604) / 3 - 1 - 68) / 17` (and thus
`Ω(n)` degree for all characteristics `0`, `2`, `3`, and primes `p`). -/
theorem oneInThreeExpanderCSP_pc_pcr_deg_lb {F : Type} [Field F] {n : Nat}
    (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
      ((n / 604) / 3 - 1 - 68) / 17 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (oneInThreeExpanderCSP n)),
      ((n / 604) / 3 - 1 - 68) / 17 ≤ π.deg) := by
  let F_cnf := universalExpanderKCNF n
  let M := 3 * n + 1
  let axioms_0 := F_cnf.map (clausePoly F)
  let P : Fin (cnfOneInThreeVarCount F_cnf * 2) → MvPolynomial (Fin M) F := fun u =>
    let wb := decodeHomVar (by decide : 0 < 2) u
    if wb.2.val = 0 then 1 - oneInThreeMVVal F F_cnf wb.1
    else oneInThreeMVVal F F_cnf wb.1
  have hml : cnfMaxLen F_cnf ≤ 17 :=
    cnfMaxLen_le_of_all ((universalExpanderKCNF_props n).2.1 (by omega))
  have hP17 : ∀ u, polyDeg (P u) ≤ 17 := fun u => by
    dsimp only [P]
    have hd := oneInThreeMVVal_deg F F_cnf (decodeHomVar (by decide : 0 < 2) u).1
    split_ifs
    · exact le_trans (polyDeg_one_sub_le _) (by omega)
    · omega
  have hP_eval : ∀ (w : Fin (cnfOneInThreeVarCount F_cnf)) (b : Fin 2) (α : Fin M → Bool),
      MvPolynomial.eval (boolAssign F α) (P (homVar w b)) =
        if oneInThreeBoolWitness F_cnf α w = b then (1 : F) else 0 := fun w b α => by
    dsimp only [P]
    rw [decodeHomVar_cspVar (by decide : 0 < 2) w b]
    have hev := eval_oneInThreeMVVal F F_cnf w α
    have hlt := (oneInThreeBoolWitness F_cnf α w).isLt
    have hblt := b.isLt
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb | hb
    · simp only [hb, ↓reduceIte, map_sub, map_one, hev]
      rcases (by omega : (oneInThreeBoolWitness F_cnf α w).val = 0 ∨
          (oneInThreeBoolWitness F_cnf α w).val = 1) with h0 | h1
      · have hwe : oneInThreeBoolWitness F_cnf α w = b := Fin.ext (by omega)
        simp [hwe, hb]
      · have hne : oneInThreeBoolWitness F_cnf α w ≠ b := fun h => by
          have := congrArg Fin.val h; omega
        simp [hne, h1]
    · simp only [hb, Nat.one_ne_zero, ↓reduceIte, hev]
      rcases (by omega : (oneInThreeBoolWitness F_cnf α w).val = 0 ∨
          (oneInThreeBoolWitness F_cnf α w).val = 1) with h0 | h1
      · have hne : oneInThreeBoolWitness F_cnf α w ≠ b := fun h => by
          have := congrArg Fin.val h; omega
        simp [hne, h0]
      · have hwe : oneInThreeBoolWitness F_cnf α w = b := Fin.ext (by omega)
        simp [hwe, hb]
  have hP_bool_eval : ∀ (u : Fin (cnfOneInThreeVarCount F_cnf * 2)) (α : Fin M → Bool),
      MvPolynomial.eval (boolAssign F α) (P u) = 0 ∨
      MvPolynomial.eval (boolAssign F α) (P u) = 1 := fun u α => by
    have hcsp : homVar (decodeHomVar (by decide : 0 < 2) u).1
        (decodeHomVar (by decide : 0 < 2) u).2 = u :=
      cspVar_decodeHomVar (by decide : 0 < 2) u
    have hev := hP_eval (decodeHomVar (by decide : 0 < 2) u).1
      (decodeHomVar (by decide : 0 < 2) u).2 α
    rw [hcsp] at hev; rw [hev]; split_ifs <;> simp
  have hbool : ∀ u : Fin (cnfOneInThreeVarCount F_cnf * 2),
      PCDerivesAtDeg F axioms_0 34 (P u ^ 2 - P u) := fun u => by
    have hdeg : polyDeg (P u ^ 2 - P u) ≤ 34 := le_trans (polyDeg_sq_sub_le _) (by have := hP17 u; omega)
    refine pcDerives_mono_1in3 (max_le hdeg (by decide)) (pcDerives_of_eval_bool_zero axioms_0 _ fun α => ?_)
    rw [map_sub, map_pow]
    rcases hP_bool_eval u α with h0 | h1
    · simp [h0]
    · simp [h1]
  have hbind_clause : ∀ (c : Clause (cnfOneInThreeVarCount F_cnf * 2)) (α : Fin M → Bool),
      MvPolynomial.eval (boolAssign F α) (MvPolynomial.bind₁ P (clausePoly F c)) =
        if c.eval (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) then (0 : F) else 1 := fun c α => by
    have hev_b : ∀ p : MvPolynomial (Fin (cnfOneInThreeVarCount F_cnf * 2)) F,
        MvPolynomial.eval (boolAssign F α) (MvPolynomial.bind₁ P p) =
          MvPolynomial.eval (fun w => MvPolynomial.eval (boolAssign F α) (P w)) p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p v hp => simp [hp]
    rw [hev_b]
    induction c with
    | nil => simp [clausePoly, Clause.eval]
    | cons l ls ih =>
        simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, Clause.eval, List.any_cons]
        have hl : MvPolynomial.eval (fun w => MvPolynomial.eval (boolAssign F α) (P w)) (litPoly F l) =
            if l.eval (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) then (0 : F) else 1 := by
          rcases l with ⟨u, s⟩
          have hcsp : homVar (decodeHomVar (by decide : 0 < 2) u).1
              (decodeHomVar (by decide : 0 < 2) u).2 = u :=
            cspVar_decodeHomVar (by decide : 0 < 2) u
          have hev := hP_eval (decodeHomVar (by decide : 0 < 2) u).1
            (decodeHomVar (by decide : 0 < 2) u).2 α
          rw [hcsp] at hev
          have hlit_ev : Lit.eval ⟨u, s⟩ (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) =
              (s == decide (oneInThreeBoolWitness F_cnf α (decodeHomVar (by decide : 0 < 2) u).1 =
                (decodeHomVar (by decide : 0 < 2) u).2)) := by
            conv_lhs => rw [← hcsp]
            simp [Lit.eval, encodeCSPAssign_cspVar, eq_comm]
          rw [hlit_ev]
          cases s
          · simp only [litPoly, Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X,
              hev, Bool.false_beq, Bool.not_eq_true', decide_eq_false_iff_not]
            split_ifs <;> simp
          · simp only [litPoly, ↓reduceIte, map_sub, map_one, MvPolynomial.eval_X,
              hev, Bool.true_beq, decide_eq_true_eq]
            split_ifs <;> simp
        rw [hl]
        change _ * MvPolynomial.eval (fun w => MvPolynomial.eval (boolAssign F α) (P w)) (clausePoly F ls) = _
        rw [ih]
        by_cases hl' : l.eval (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) = true <;>
          by_cases hls' : ls.any (fun l' => l'.eval (encodeCSPAssign (oneInThreeBoolWitness F_cnf α))) = true <;>
          simp [Clause.eval, hl', hls']
  have hax : ∀ f ∈ (cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F),
      PCDerivesAtDeg F axioms_0 68 (MvPolynomial.bind₁ P f) := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hbind_deg : polyDeg (MvPolynomial.bind₁ P (clausePoly F c)) ≤ 17 * c.length := by
      have h1 := polyDeg_bind₁_le P (clausePoly F c)
      have h2 := polyDeg_clausePoly_le F c
      have h3 : (Finset.univ.sup fun u : Fin (cnfOneInThreeVarCount F_cnf * 2) => polyDeg (P u)) ≤ 17 :=
        Finset.sup_le fun u _ => hP17 u
      exact le_trans h1 (le_trans (Nat.mul_le_mul_left _ h3) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 17 h2))
    have hc_len : c.length ≤ 3 := by
      have h1 := cspToCNF_clause_len_le (oneInThreeExpanderCSP n) c hc
      have hma : oneInThreeTemplate.maxArity = 3 := by decide
      omega
    have hsat_case : (∀ α : Fin M → Bool, c.eval (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) = true) →
        PCDerivesAtDeg F axioms_0 68 (MvPolynomial.bind₁ P (clausePoly F c)) := fun hsat => by
      refine pcDerives_mono_1in3 (max_le (by omega) (by decide))
        (pcDerives_of_eval_bool_zero axioms_0 _ fun α => by rw [hbind_clause, hsat α]; simp)
    dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
    rcases List.mem_append.mp hc with h12 | hforb
    · rcases List.mem_append.mp h12 with htot | hexcl
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp htot
        refine hsat_case fun α => ?_
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨homVar w (oneInThreeBoolWitness F_cnf α w), true⟩,
          List.mem_map.mpr ⟨oneInThreeBoolWitness F_cnf α w, List.mem_finRange _, rfl⟩, ?_⟩
        simp [Lit.eval, encodeCSPAssign_cspVar]
      · obtain ⟨w, _, hb1⟩ := List.mem_flatMap.mp hexcl
        obtain ⟨a₁, _, hb2⟩ := List.mem_flatMap.mp hb1
        obtain ⟨a₂, ha₂_f, rfl⟩ := List.mem_map.mp hb2
        have hne : a₁ ≠ a₂ := of_decide_eq_true (List.mem_filter.mp ha₂_f).2
        refine hsat_case fun α => ?_
        rw [Clause.eval_eq_true_iff]
        by_cases h1 : oneInThreeBoolWitness F_cnf α w = a₁
        · refine ⟨⟨homVar w a₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [Lit.eval, encodeCSPAssign_cspVar, h1 ▸ hne]
        · refine ⟨⟨homVar w a₁, false⟩, List.mem_cons_self, ?_⟩
          simp [Lit.eval, encodeCSPAssign_cspVar, h1]
    · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
      obtain ⟨con, hcon_in, ht_con⟩ := List.mem_flatMap.mp ht_in
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      have hτ_false : con.rel.holds τ = false := by
        have hb := (List.mem_filter.mp hτ_f).2
        cases hr : con.rel.holds τ with
        | false => rfl
        | true => rw [hr] at hb; cases hb
      have hcon_sat_imp : ∀ α : Fin M → Bool,
          con.satisfiedBy (oneInThreeBoolWitness F_cnf α) = true →
          Clause.eval (((List.finRange con.rel.arity).map fun i => (con.scope i, τ i)).map
            fun p => (⟨homVar p.1 p.2, false⟩ : Lit (cnfOneInThreeVarCount F_cnf * 2)))
              (encodeCSPAssign (oneInThreeBoolWitness F_cnf α)) = true := fun α hcs => by
        have hne : (fun i => oneInThreeBoolWitness F_cnf α (con.scope i)) ≠ τ := fun heq => by
          dsimp only [CSPConstraint.satisfiedBy] at hcs
          rw [heq, hτ_false] at hcs; cases hcs
        have hex : ∃ i : Fin con.rel.arity, oneInThreeBoolWitness F_cnf α (con.scope i) ≠ τ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i, hi⟩ := hex
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨homVar (con.scope i) (τ i), false⟩,
          List.mem_map.mpr ⟨(con.scope i, τ i),
            List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, rfl⟩, ?_⟩
        simp [Lit.eval, encodeCSPAssign_cspVar, hi]
      dsimp only [oneInThreeExpanderCSP, cnfToOneInThreeCSP] at hcon_in
      rcases List.mem_cons.mp hcon_in with rfl | hrest
      · refine hsat_case fun α => hcon_sat_imp α ?_
        rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oZero, oneInThreeBoolWitness_oOne]
        try decide
      · rcases List.mem_append.mp hrest with hneg | hcl
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hneg
          refine hsat_case fun α => hcon_sat_imp α ?_
          rw [oneInThreeCon_satisfiedBy, oneInThreeBoolWitness_oPos, oneInThreeBoolWitness_oNeg,
            oneInThreeBoolWitness_oZero]
          cases α v <;> try decide
        · obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp hcl
          let cl₀ := F_cnf[ci.val]'ci.isLt
          let C := clausePoly F cl₀
          let q := MvPolynomial.bind₁ P (clausePoly F (((List.finRange con.rel.arity).map
            fun i => (con.scope i, τ i)).map fun p => ⟨homVar p.1 p.2, false⟩))
          have hC_deg : polyDeg C ≤ 17 :=
            le_trans (polyDeg_clausePoly_le F cl₀)
              ((universalExpanderKCNF_props n).2.1 (by omega) cl₀ (List.getElem_mem ci.isLt))
          have hq_deg : polyDeg q ≤ 51 := by
            have hq_len : (((List.finRange con.rel.arity).map fun i => (con.scope i, τ i)).map
                fun p => (⟨homVar p.1 p.2, false⟩ : Lit (cnfOneInThreeVarCount F_cnf * 2))).length ≤ 3 := by
              have hrel : con.rel = oneInThreeRel := List.mem_singleton.mp con.rel_mem
              have har : con.rel.arity = 3 := by rw [hrel]; rfl
              simp [har]
            exact le_trans hbind_deg (by omega)
          have h0_1Cq : PCDerivesAtDeg F axioms_0 68 ((1 - C) * q) := by
            have hd : polyDeg ((1 - C) * q) ≤ 68 := by
              have h1C : polyDeg (1 - C) ≤ 17 := le_trans (polyDeg_one_sub_le C) hC_deg
              dsimp only [polyDeg] at h1C hq_deg ⊢
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
            refine pcDerives_mono_1in3 (max_le hd (by decide))
              (pcDerives_of_eval_bool_zero axioms_0 _ fun α => ?_)
            rw [map_mul, map_sub, map_one, eval_clausePoly, hbind_clause]
            by_cases ha : cl₀.eval α = true
            · have hcs := clauseOneInThreeConstraints_sat F_cnf ci α ha con hci
              rw [hcon_sat_imp α hcs]; simp
            · have hf : cl₀.eval α = false := Bool.eq_false_iff.mpr ha
              simp [hf]
          have hCq : PCDerivesAtDeg F axioms_0 68 (q * C) :=
            pcDerives_mul_poly_1in3 q (d := 17) (by decide) (by omega)
              (pcDerives_axiom_mem_1in3 (d := 17)
                (List.mem_map.mpr ⟨cl₀, List.getElem_mem ci.isLt, rfl⟩) hC_deg)
          have hadd := pcDerives_add_1in3 h0_1Cq hCq
          have hqid : (1 - C) * q + q * C = q := by ring
          exact show PCDerivesAtDeg F axioms_0 68 q from hqid ▸ hadd
  have hpc : ∀ π : PCProof F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
      ((n / 604) / 3 - 1 - 68) / 17 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_subst_deg_le P hP17 hax hbool π
    let Q : Fin M → MvPolynomial (Fin (2 * M)) F := fun v => MvPolynomial.X (pcrVar v true)
    have hQ1 : ∀ v, polyDeg (Q v) ≤ 1 := fun v => polyDeg_X_le (pcrVar v true)
    have hQax : ∀ f ∈ axioms_0,
        PCDerivesAtDeg F (pcrAxioms F F_cnf) 17 (MvPolynomial.bind₁ Q f) := by
      intro f hf
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hf
      have hbind_eq : MvPolynomial.bind₁ Q (clausePoly F cl) =
          MvPolynomial.rename (fun v : Fin M => pcrVar v true) (clausePoly F cl) := by
        dsimp only [Q]
        induction (clausePoly F cl) using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      rw [hbind_eq]
      have hcl_len : cl.length ≤ 17 :=
        (universalExpanderKCNF_props n).2.1 (by omega) cl hcl
      exact pcDerives_mono_1in3 (by omega) (pcrDerives_pcToPcr_clausePoly F_cnf hcl)
    have hQbool : ∀ v : Fin M,
        PCDerivesAtDeg F (pcrAxioms F F_cnf) 2 (Q v ^ 2 - Q v) := fun v => by
      have hdeg2 : polyDeg (Q v ^ 2 - Q v) ≤ 2 := le_trans (polyDeg_sq_sub_le _) (by have := hQ1 v; omega)
      refine pcDerives_mono_1in3 (max_le hdeg2 (by decide))
        (pcDerives_of_eval_bool_zero (pcrAxioms F F_cnf) _ fun α => ?_)
      rw [map_sub, map_pow]
      have hx01 : MvPolynomial.eval (boolAssign F α) (Q v) = 0 ∨
          MvPolynomial.eval (boolAssign F α) (Q v) = 1 := by
        dsimp only [Q]; simp only [MvPolynomial.eval_X, boolAssign]
        cases α (pcrVar v true) <;> simp
      rcases hx01 with h0 | h1
      · simp [h0]
      · simp [h1]
    obtain ⟨π_pcr, hdeg_pcr⟩ := pc_subst_deg_le Q hQ1 hQax hQbool π'
    have hlb := (universalExpanderKCNF_pcr_lower_bound_exact F hn π_pcr).1
    have hdp : π_pcr.deg ≤ max 69 (17 * π.deg + 18) := by omega
    by_cases he : (n / 604) / 3 ≤ 85
    · have hz : ((n / 604) / 3 - 1 - 68) / 17 = 0 := by omega
      rw [hz]; exact Nat.zero_le _
    · omega
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (cnfOneInThreeVarCount F_cnf * 2) => (0 : Fin 1)) π
  exact Nat.le_trans (hpc π') hdeg_le

/-- **All-Systems, All-Fields `2^{Ω(n)}` Lower Bound for `CSP(1-in-3 SAT)`
(`oneInThreeExpanderCSP_all_systems_all_fields_exp_lb`):**
1. There exists a single explicit constant `C ≥ 1` such that for every `n ≥ C`,
   `oneInThreeExpanderCSP n` is unsatisfiable of bounded arity `≤ 3`, while simultaneously:
   - `(p, k)`-consistency succeeds up to `p * 2 + 5 ≤ n / C`,
   - every `DAGResProof` has width `> n / C` and size `≥ 2 ^ (n / C)`,
   - every `SAProof` has degree `> n / C`, term count `≥ 2 ^ (n / C)`, and size `≥ 2 ^ (n / C)`,
   - every `SoSProof` has degree `> n / C`, monomial size `≥ 2 ^ (n / C)`, and size `≥ 2 ^ (n / C)`,
   - for **every `[Field F]`**, every `PCRProof F` of `cspToCNF (oneInThreeExpanderCSP n)` has
     degree `> n / C` and monomial size `≥ 2 ^ (n / C)`.
2. Consequently, for **every `[Field F]`**, there exists `C_F ≥ 1` such that for every `n ≥ C_F`,
   every `PCProof F` and every `AlgNSRefutation F` of `cspToCNF (oneInThreeExpanderCSP n)`
   requires monomial size `≥ 2 ^ (n / C_F)`. -/
theorem oneInThreeExpanderCSP_all_systems_all_fields_exp_lb :
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      CSPUnsat (oneInThreeExpanderCSP n) ∧
      (∀ p : Nat, 1 ≤ p → p * 2 + 5 ≤ n / C →
        Nonempty (CSPKConsistency (oneInThreeExpanderCSP n) p)) ∧
      (∀ π : DAGResProof (cspToCNF (oneInThreeExpanderCSP n)),
        n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (cspToCNF (oneInThreeExpanderCSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (cspToCNF (oneInThreeExpanderCSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F] (π : PCRProof F (cspToCNF (oneInThreeExpanderCSP n))),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
    (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n : Nat, C_F ≤ n →
      (∀ π : PCProof F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((cspToCNF (oneInThreeExpanderCSP n)).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size)) := by
  let A_sos : Nat := 80000000000
  let C_sos : Nat := 128 * A_sos * A_sos * 3
  let C_pcr : Nat := 60800000000000000
  let C_all : Nat := max C_sos C_pcr
  have hA_sos : 1000000000 ≤ A_sos := by decide
  have hC_sos_ge : 100000000000 ≤ C_sos := by
    dsimp only [C_sos]
    have ha1 : 1 ≤ A_sos := by omega
    calc 100000000000 ≤ 128 * A_sos := by omega
      _ = 128 * A_sos * 1 * 1 := by ring
      _ ≤ 128 * A_sos * A_sos * 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ha1) (by decide)
  have hC_pcr_pos : 1 ≤ C_pcr := by decide
  have hC_all_pos : 1 ≤ C_all := le_trans hC_pcr_pos (le_max_right _ _)
  have hma3 : oneInThreeTemplate.maxArity = 3 := by decide
  have hpcr_all : ∀ (F : Type) [Field F] {n : Nat}, C_all ≤ n →
      ∀ π : PCRProof F (cspToCNF (oneInThreeExpanderCSP n)),
        n / C_all < π.deg ∧ 2 ^ (n / C_all) ≤ π.size := by
    intro F _ n hn π
    have hn_pcr : C_pcr ≤ n := le_trans (le_max_right _ _) hn
    have hn_10m : 10000000 ≤ n := le_trans (by decide : 10000000 ≤ 60800000000000000) hn_pcr
    have hn_big : 30804 ≤ n := by omega
    have hmin := (oneInThreeExpanderCSP_pc_pcr_deg_lb (F := F) hn_big).2
    have hips := pcr_degree_to_monomial_size_lb hmin π
    have hml : cnfMaxLen (cspToCNF (oneInThreeExpanderCSP n)) ≤ 3 :=
      cnfMaxLen_le_of_all fun c hc => by
        have h1 := cspToCNF_clause_len_le (oneInThreeExpanderCSP n) c hc
        omega
    let w := ((n / 604) / 3 - 1 - 68) / 17
    have hw_n40 : n / 40000 + 4 ≤ w := by
      have h1812 : (n / 604) / 3 = n / 1812 := Nat.div_div_eq_div_mul n 604 3
      have hdiv : 17 * (n / 40000 + 4) ≤ n / 1812 - 69 := by omega
      have h17 : n / 40000 + 4 ≤ (n / 1812 - 69) / 17 :=
        (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hdiv)
      dsimp only [w]
      rw [h1812]
      exact le_trans h17 (Nat.div_le_div_right (by omega))
    have hw_lb : n / 40000 ≤ w - (cnfMaxLen (cspToCNF (oneInThreeExpanderCSP n)) + 1) := by omega
    have hN_ub : 8 * (cnfOneInThreeVarCount (universalExpanderKCNF n) * 2) ≤ 19000000 * n := by
      have hN := oneInThreeExpanderCSP_varCount_le_8 (n := n) (by omega)
      omega
    have hpos_N : 0 < 8 * (cnfOneInThreeVarCount (universalExpanderKCNF n) * 2) := by
      have := oneInThreeExpanderCSP_varCount_ge n
      omega
    have hdiv_sq : n / C_pcr ≤ (n / 40000) ^ 2 / (19000000 * n) := by
      have hmul : (n / C_pcr) * (19000000 * n) ≤ (n / 40000) ^ 2 := by
        have h1 : n ≤ 40000 * (n / 40000 + 1) := by
          have hdm := Nat.div_add_mod n 40000
          have hmod := Nat.mod_lt n (by decide : 0 < 40000)
          omega
        have hq_lb : 1 ≤ n / 40000 := by omega
        have h2 : 19000000 * n ≤ 1520000000000 * (n / 40000) := by
          have hle : n / 40000 + 1 ≤ 2 * (n / 40000) := by omega
          calc 19000000 * n ≤ 19000000 * (40000 * (n / 40000 + 1)) := Nat.mul_le_mul_left _ h1
            _ ≤ 19000000 * (40000 * (2 * (n / 40000))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
            _ = 1520000000000 * (n / 40000) := by ring
        have hC_eq : C_pcr = 40000 * 1520000000000 := by decide
        have hdiv_step : n / C_pcr ≤ (n / 40000) / 1520000000000 := by
          rw [hC_eq, ← Nat.div_div_eq_div_mul]
        calc (n / C_pcr) * (19000000 * n)
            ≤ ((n / 40000) / 1520000000000) * (1520000000000 * (n / 40000)) :=
              Nat.mul_le_mul hdiv_step h2
          _ = ((n / 40000) / 1520000000000 * 1520000000000) * (n / 40000) := by ring
          _ ≤ (n / 40000) * (n / 40000) :=
              Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ = (n / 40000) ^ 2 := (Nat.pow_two _).symm
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have hexp_le : n / C_all ≤
        (w - (cnfMaxLen (cspToCNF (oneInThreeExpanderCSP n)) + 1)) ^ 2 /
          (8 * (cnfOneInThreeVarCount (universalExpanderKCNF n) * 2)) :=
      calc n / C_all ≤ n / C_pcr := Nat.div_le_div_left (le_max_right _ _) hC_pcr_pos
        _ ≤ (n / 40000) ^ 2 / (19000000 * n) := hdiv_sq
        _ ≤ (w - (cnfMaxLen (cspToCNF (oneInThreeExpanderCSP n)) + 1)) ^ 2 /
              (8 * (cnfOneInThreeVarCount (universalExpanderKCNF n) * 2)) :=
            le_trans (Nat.div_le_div_left hN_ub hpos_N) (Nat.div_le_div_right (Nat.pow_le_pow_left hw_lb 2))
    have hdeg_lt : n / C_all < w := by
      have h1 : n / C_all ≤ n / C_pcr := Nat.div_le_div_left (le_max_right _ _) hC_pcr_pos
      have h2 : n / C_pcr < n / 40000 := by
        have : n / C_pcr ≤ n / 100000 :=
          Nat.div_le_div_left (by decide : 100000 ≤ 60800000000000000) (by decide)
        omega
      omega
    exact ⟨Nat.lt_of_lt_of_le hdeg_lt (hmin π),
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hips⟩
  refine ⟨⟨C_all, hC_all_pos, fun n hn => ?_⟩, fun F _ => ?_⟩
  · have hn_sos : C_sos ≤ n := le_trans (le_max_left _ _) hn
    have hn_big : 100000000000 ≤ n := le_trans hC_sos_ge hn_sos
    have hn_8 : 8 ≤ n := le_trans (by decide : 8 ≤ 100000000000) hn_big
    have hn_12080 : 12080 ≤ n := le_trans (by decide : 12080 ≤ 100000000000) hn_big
    have hN_ge : n ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) := by
      have := oneInThreeExpanderCSP_varCount_ge n; omega
    have hN_le : cnfOneInThreeVarCount (universalExpanderKCNF n) ≤ 1159155 * n :=
      oneInThreeExpanderCSP_varCount_le_8 hn_8
    let D_sos := (2 * ((n / 604 - 1) / 2) - 16) / 102
    have hD_lb : cnfOneInThreeVarCount (universalExpanderKCNF n) / A_sos + (2 * 3 + 16) ≤ D_sos := by
      have hA_mul : 1159155 * 69000 ≤ A_sos := by decide
      have hdiv1 : cnfOneInThreeVarCount (universalExpanderKCNF n) / A_sos ≤
          (1159155 * n) / (1159155 * 69000) :=
        le_trans (Nat.div_le_div_right hN_le) (Nat.div_le_div_left hA_mul (by decide))
      have hdiv2 : (1159155 * n) / (1159155 * 69000) = n / 69000 :=
        Nat.mul_div_mul_left n 69000 (by decide)
      have hD_n : n / 69000 + 22 ≤ D_sos := by
        have h102 : 102 * (n / 69000 + 22) ≤ 2 * ((n / 604 - 1) / 2) - 16 := by
          clear hA_sos hC_sos_ge hN_le hdiv1 hdiv2 hn_sos hC_all_pos hC_pcr_pos hn
          omega
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact h102)
      omega
    have hD_ub : D_sos ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) := by
      have hdn : D_sos ≤ n := by
        clear hA_sos hC_sos_ge hN_le hD_lb hn_sos hC_all_pos hC_pcr_pos hn
        dsimp only [D_sos]; omega
      exact le_trans hdn hN_ge
    have hN_big : 128 * A_sos * A_sos * (2 + 1) ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) :=
      calc 128 * A_sos * A_sos * (2 + 1) = C_sos := rfl
        _ ≤ n := hn_sos
        _ ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) := hN_ge
    have hcomb := sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb (oneInThreeExpanderCSP n)
      (by decide) (by dsimp only [A_sos]; decide) (by decide)
      (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, by rw [hma3]⟩⟩)
      (by omega) hD_lb hD_ub hN_big (oneInThreeExpanderCSP_sos_pseudoExpectation n hn_12080)
    have hN_div : n / C_all ≤ cnfOneInThreeVarCount (universalExpanderKCNF n) / C_sos :=
      le_trans (Nat.div_le_div_left (le_max_left _ _) (le_trans (by decide : 1 ≤ 100000000000) hC_sos_ge))
        (Nat.div_le_div_right hN_ge)
    have hD_half : n / C_all ≤ D_sos / 2 := by
      have h1 : n / C_all ≤ n / 100000000000 :=
        Nat.div_le_div_left (le_trans hC_sos_ge (le_max_left _ _)) (by decide)
      have h2 : n / 100000000000 ≤ D_sos / 2 := by
        clear hA_sos hC_sos_ge hN_le hD_lb hD_ub hn_sos hC_all_pos hC_pcr_pos hn hcomb hN_big hN_div
        dsimp only [D_sos]; omega
      exact le_trans h1 h2
    refine ⟨oneInThreeExpanderCSP_unsat n, fun p hp1 hp2 => hcomb.1 p hp1 (le_trans hp2 hD_half),
      fun π => ?_, fun π => ?_, fun π => ?_, fun F _ π => hpcr_all F hn π⟩
    · have := hcomb.2.1 π
      exact ⟨lt_of_le_of_lt hN_div this.1,
        le_trans (Nat.pow_le_pow_right (by decide) hN_div) this.2⟩
    · have := hcomb.2.2.1 π
      exact ⟨lt_of_le_of_lt hN_div this.1,
        le_trans (Nat.pow_le_pow_right (by decide) hN_div) this.2.1,
        le_trans (Nat.pow_le_pow_right (by decide) hN_div) this.2.2⟩
    · have := hcomb.2.2.2 π
      exact ⟨lt_of_le_of_lt hN_div this.1,
        le_trans (Nat.pow_le_pow_right (by decide) hN_div) this.2.1,
        le_trans (Nat.pow_le_pow_right (by decide) hN_div) this.2.2⟩
  · obtain ⟨C_pc, hC_pc, hpc⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
      (fun n => cnfOneInThreeVarCount (universalExpanderKCNF n) * 2)
      (fun n => cspToCNF (oneInThreeExpanderCSP n))
      (C_v := 6000000) (C_s := 30000000000) hC_all_pos
      (fun n => by have := oneInThreeExpanderCSP_varCount_le n; omega)
      cnfSize_cspToCNF_oneInThreeExpander_le (fun n hn π => (hpcr_all F hn π).2)
    obtain ⟨C_ns, hC_ns, hns⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
      (fun n => cnfOneInThreeVarCount (universalExpanderKCNF n) * 2)
      (fun n => cspToCNF (oneInThreeExpanderCSP n))
      (C_v := 6000000) (C_s := 30000000000) hC_all_pos
      (fun n => by have := oneInThreeExpanderCSP_varCount_le n; omega)
      cnfSize_cspToCNF_oneInThreeExpander_le (fun n hn π => (hpcr_all F hn π).2)
    refine ⟨max C_pc C_ns, le_trans hC_pc (le_max_left _ _), fun n hn =>
      ⟨fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
          (hpc n (le_trans (le_max_left _ _) hn) π),
       fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
          (hns n (le_trans (le_max_right _ _) hn) π)⟩⟩

end PNP.OneInThreeSATAllFieldLowerBounds

