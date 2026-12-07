/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BG94DecisionVsSearchSeparationCore

/-!
# Bellare–Goldwasser (1994): Sharpness Contrasts and Executable Finite Witnesses

This module proves the three structural sharpness boundaries surrounding the Bellare–Goldwasser
(1994) decision-versus-search separations (*SIAM J. Comput.* **23**(1):97–119,
`doi:10.1137/s0097539792228289`), together with four executable `decide`-verified finite witnesses:

1. **Sharpness Contrast 1 — Why `P = NP` Collapses Every Separation
   (`bg94_p_eq_np_collapses_search_to_decision`):**
   If `P = NP`, then `E = NE`, `EE = NEE`, `P = UP` (no honest `1-1` worst-case one-way function
   exists), and EVERY `NP` relation `R` satisfies `Search(R) ∈ FP ⊆ FP^{L_R}`. Thus no
   unconditional unrelativized `Search(R) ≰_T^p L_R` separation can be proved without first
   proving `P ≠ NP`.
2. **Sharpness Contrast 2 — Why Non-Total / Non-Trivial Decision Information Matters
   (`bg94_decision_oracle_helps_on_self_reducible`):**
   Contrasts `cnfSatRel` (where the decision oracle `cnfSatLang` enables exact adaptive bit-by-bit
   witness recovery in `FP^{SAT}`) against any total-decision `NP` relation (`∀ x, L_R x = true`,
   such as the preimage relation of any bijection `π : Word → Word`), where `L_R` is identically
   `true`, conveys zero bits of information, and `FPReducesToDecision R ↔ SearchInFP R`.
3. **Sharpness Contrast 3 — Why `Search(R) ≤_T^p NP` Always Holds
   (`bg94_search_always_in_fp_np`):**
   Even for an `NP` relation `R` with `Search(R) ≰_T^p L_R`, `Search(R)` ALWAYS lies in `FP^{NP}`
   via `prefixExtLang R ∈ NP`, isolating the exact structural gap between `L_R` and full `NP`.
4. **Executable `decide`-Checked Finite Witnesses (Section 4):**
   - `witness1_cnf3_prefix_search_recovers_sat`: runs the exact syntactic `OracleWordProg`
     `prefixSearchProg` composed with `cnfPrefixToSatProg` against a 3-variable `CNF-SAT` decider
     to recover the unique satisfying assignment `[true, false, true]` via `SAT` decision queries;
   - `witness2_fin8_perm_trivial_decision`: a concrete bijection `π : Fin 8 → Fin 8` whose
     preimage relation has total decision predicate (`∀ y, ∃ x, π x = y`) yet non-trivial witness
     inversion (`∀ y, π⁻¹ y ≠ y`);
   - `witness3_fin8_fp_np_prefix_trace`: exact 3-query `FP^{NP}` prefix-existence search trace
     recovering `π⁻¹ y` for every `y : Fin 8` despite the trivial decision predicate of `R_π`;
   - `witness4_fin8_oracle_stage_diagonalization`: exact oracle-stage diagonalization step on
     `Fin 8` hiding a unique planted witness outside all `≤ 2` queries and output of a bounded
     searcher while preserving its exact query transcript and output.
-/

set_option autoImplicit false

namespace PNP.BG94

/-! ## Section 1: Why `P = NP` Collapses Every Search-vs-Decision Separation -/

/-- Under `P = NP`, `P = UP` holds and no honest injective worst-case one-way function exists. -/
theorem bg94_p_eq_np_collapses_up_and_owf
    (hPeqNP : ∀ L : Lang, InNP L → InP L) :
    (∀ L : Lang, InUP L → InP L) ∧
    (¬ ∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f) := by
  have hPeqUP : ∀ L : Lang, InUP L → InP L :=
    fun L hUP => hPeqNP L (inUP_subset_inNP hUP)
  refine ⟨hPeqUP, ?_⟩
  intro hOWF
  obtain ⟨L, hUP, hNotP⟩ := bg94_p_neq_up_iff_exists_honest_1to1_owf.mpr hOWF
  exact hNotP (hPeqUP L hUP)

/-- **Sharpness Contrast 1 (`bg94_p_eq_np_collapses_search_to_decision`):**
If `P = NP`, then:
1. `E = NE`,
2. `EE = NEE`,
3. `P = UP` and no honest `1-1` worst-case one-way function exists, and
4. EVERY `NP` relation satisfies both `SearchInFP R` and `FPReducesToDecision R`.
Contrapositively, ANY unconditional proof of `∃ R, NPRelation R ∧ ¬ FPReducesToDecision R`
automatically proves `P ≠ NP`. -/
theorem bg94_p_eq_np_collapses_search_to_decision
    (hPeqNP : ∀ L : Lang, InNP L → InP L) :
    (∀ L : Lang, InNE L → InE L) ∧
    (∀ L : Lang, InNEE L → InEE L) ∧
    (∀ L : Lang, InUP L → InP L) ∧
    (¬ ∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f) ∧
    (∀ R : SearchRel, NPRelation R → SearchInFP R ∧ FPReducesToDecision R) := by
  obtain ⟨hUP, hNoOWF⟩ := bg94_p_eq_np_collapses_up_and_owf hPeqNP
  have hAllFP := bg94_p_eq_np_collapse_equiv.mp hPeqNP
  exact ⟨inP_eq_inNP_implies_inE_eq_inNE hPeqNP,
    inP_eq_inNP_implies_inEE_eq_inNEE hPeqNP,
    hUP, hNoOWF,
    fun R hR => ⟨hAllFP R hR, searchInFP_implies_fpReducesToDecision (hAllFP R hR)⟩⟩

/-- Contrapositive barrier: any `NP` relation whose search problem fails to reduce to its decision
language witnesses `P ≠ NP`. -/
theorem bg94_search_not_reducible_implies_p_neq_np
    (hSep : ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R) :
    ∃ L : Lang, InNP L ∧ ¬ InP L := by
  by_contra hNoSep
  push Not at hNoSep
  obtain ⟨R, hR, hNotRed⟩ := hSep
  exact hNotRed ((bg94_p_eq_np_collapses_search_to_decision hNoSep).2.2.2.2 R hR).2

/-! ## Section 2: Trivial-Decision (`Total`) Relations vs. Self-Reducible Relations -/

/-- The constant-`true` decision language `{0, 1}*`. -/
def constTrueLang : Lang := fun _ => true

/-- `constTrueLang` lies in `P` via the 0-step constant program `.const [true]`. -/
theorem constTrueLang_inP : InP constTrueLang :=
  ⟨.const [true], fun _ => rfl⟩

/-- A search relation `R` is **total** (`TotalSearchRel R`) if every instance `x` admits a valid
witness `y`. -/
def TotalSearchRel (R : SearchRel) : Prop :=
  ∀ x : Word, ∃ y : Word, R x y = true

/-- For every total search relation `R`, its decision language is identically `constTrueLang`
(hence in `P`), conveying zero bits of information to any oracle query. -/
theorem totalSearchRel_decisionLang_eq_constTrue {R : SearchRel} (hTot : TotalSearchRel R) :
    (∀ x : Word, decisionLang R x = true) ∧ InP (decisionLang R) := by
  have hEq : ∀ x : Word, decisionLang R x = true :=
    fun x => (decisionLang_eq_true_iff R x).mpr (hTot x)
  exact ⟨hEq, .const [true], fun x => (hEq x).symm⟩

/-- **Zero-Bit Oracle Collapse (`total_decision_oracle_zero_bits`):**
For any total search relation `R`, every adaptive `OracleWordProg` querying `decisionLang R`
compiles directly (via `M.inline (.const [true])`) into a pure zero-query `WordProg`, so
`FPReducesToDecision R ↔ SearchInFP R`. -/
theorem total_decision_oracle_zero_bits {R : SearchRel} (hTot : TotalSearchRel R) :
    (∀ (M : OracleWordProg) (x : Word),
      (M.inline (.const [true])).eval x = M.eval (decisionLang R) x) ∧
    (FPReducesToDecision R ↔ SearchInFP R) := by
  obtain ⟨hEq, hP⟩ := totalSearchRel_decisionLang_eq_constTrue hTot
  refine ⟨fun M x => M.inline_eval (.const [true]) (decisionLang R) (fun y => (hEq y).symm) x,
    fpReducesToDecision_iff_searchInFP_of_decisionInP hP⟩

/-- For any bijective function `π : Word → Word` (an idealized permutation), its preimage relation
`preimageRel π` is total, has trivial decision language `constTrueLang`, and satisfies
`FPReducesToDecision (preimageRel π) ↔ SearchInFP (preimageRel π)`. -/
theorem perm_preimageRel_trivial_decision {π : Word → Word} (hBij : Function.Bijective π) :
    TotalSearchRel (preimageRel π) ∧
    (∀ y : Word, decisionLang (preimageRel π) y = true) ∧
    (FPReducesToDecision (preimageRel π) ↔ SearchInFP (preimageRel π)) := by
  have hTot : TotalSearchRel (preimageRel π) := fun y => by
    obtain ⟨x, hx⟩ := hBij.2 y
    exact ⟨x, by simp [preimageRel, hx]⟩
  exact ⟨hTot, (totalSearchRel_decisionLang_eq_constTrue hTot).1,
    (total_decision_oracle_zero_bits hTot).2⟩

/-- **Sharpness Contrast 2 (`bg94_decision_oracle_helps_on_self_reducible`):**
Directly contrasts `cnfSatRel` (where `decisionLang cnfSatRel` is non-trivial — accepting
`encodeCNF ⟨1, []⟩` and rejecting `unsatCNFWord` — and suffices for full adaptive search via
`bg94_sat_search_reduces_to_decision`) against every total-decision relation `R` (where
`decisionLang R` is identically `true` and provides zero advantage over `FP`). -/
theorem bg94_decision_oracle_helps_on_self_reducible :
    (FPReducesToDecision cnfSatRel ∧
      cnfSatLang (encodeCNF ⟨1, []⟩) = true ∧
      cnfSatLang unsatCNFWord = false) ∧
    (∀ R : SearchRel, TotalSearchRel R →
      (∀ x : Word, decisionLang R x = true) ∧
      (FPReducesToDecision R ↔ SearchInFP R)) := by
  refine ⟨⟨bg94_sat_search_reduces_to_decision, ?_, cnfSatLang_unsatCNFWord⟩,
    fun R hTot => ⟨(totalSearchRel_decisionLang_eq_constTrue hTot).1,
      (total_decision_oracle_zero_bits hTot).2⟩⟩
  rw [cnfSatLang, decisionLang_eq_true_iff]
  refine ⟨[false], ?_⟩
  rw [cnfSatRel, evalCNFWord_encode]
  simp [encodeCNF, evalCNF]

/-! ## Section 3: Why `Search(R) ∈ FP^{NP}` Always Holds -/

/-- **Sharpness Contrast 3 (`bg94_search_always_in_fp_np`):**
For EVERY `NP` relation `R` — even one with `¬ FPReducesToDecision R` under `EE ≠ NEE` or
`P ≠ UP` — its search problem ALWAYS lies in `FP^{NP}` (`SearchInFPNP R`), witnessed explicitly
by `prefixExtLang R ∈ NP`. -/
theorem bg94_search_always_in_fp_np {R : SearchRel} (hR : NPRelation R) :
    SearchInFPNP R :=
  ⟨prefixExtLang R, prefixExtLang_inNP hR, bg94_prefix_search_reduces_to_prefixExt hR⟩

/-- Combined sharpness corollary: under `EE ≠ NEE`, there exists an `NP` relation `R` strictly
separating `FP^{L_R}` from `FP^{NP}` (`SearchInFPNP R ∧ ¬ FPReducesToDecision R`). -/
theorem bg94_ee_neq_nee_separates_fpLR_from_fpNP
    (hSep : ∃ A : Lang, InNEE A ∧ ¬ InEE A) :
    ∃ R : SearchRel, NPRelation R ∧ SearchInFPNP R ∧ ¬ FPReducesToDecision R := by
  obtain ⟨R, hR, hNotRed⟩ := bg94_ne_neq_eee_implies_search_not_reducible_to_decision hSep
  exact ⟨R, hR, bg94_search_always_in_fp_np hR, hNotRed⟩

/-- Unified sharpness package uniting Contrasts 1, 2, and 3. -/
theorem bg94_sharpness_package :
    ((∀ L : Lang, InNP L → InP L) →
      (∀ L : Lang, InNE L → InE L) ∧
      (∀ L : Lang, InNEE L → InEE L) ∧
      (∀ L : Lang, InUP L → InP L) ∧
      (¬ ∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f) ∧
      (∀ R : SearchRel, NPRelation R → SearchInFP R ∧ FPReducesToDecision R)) ∧
    ((FPReducesToDecision cnfSatRel ∧
        cnfSatLang (encodeCNF ⟨1, []⟩) = true ∧
        cnfSatLang unsatCNFWord = false) ∧
      (∀ R : SearchRel, TotalSearchRel R →
        (∀ x : Word, decisionLang R x = true) ∧
        (FPReducesToDecision R ↔ SearchInFP R))) ∧
    (∀ R : SearchRel, NPRelation R → SearchInFPNP R) :=
  ⟨bg94_p_eq_np_collapses_search_to_decision,
   bg94_decision_oracle_helps_on_self_reducible,
   fun _ hR => bg94_search_always_in_fp_np hR⟩

/-! ## Section 4: Executable `decide`-Verified Finite Witnesses -/

/-- Executable `CNF-SAT` decision oracle on small `CNFFormula` instances (exhaustively testing all
`2 ^ φ.numVars` Boolean assignments). -/
def cnfSatDeciderSmall (φ : CNFFormula) : Bool :=
  (List.range (2 ^ φ.numVars)).any fun i => evalCNF φ (fixedBits φ.numVars i)

/-- Unit clauses pinning variables `idx, idx + 1, ...` to the bits of prefix `p`. -/
def cnfFixUnitClauses (idx : Nat) : Word → List CNFClause
  | [] => []
  | b :: bs => [⟨idx, b⟩] :: cnfFixUnitClauses (idx + 1) bs

/-- Prefix-restricted CNF formula `φ ∧ (x_0 = p_0) ∧ ⋯ ∧ (x_{k-1} = p_{k-1})`. -/
def cnfRestrictPrefix (φ : CNFFormula) (p : Word) : CNFFormula :=
  ⟨φ.numVars, cnfFixUnitClauses 0 p ++ φ.clauses⟩

/-- Executable bit-by-bit prefix search loop for `CNF-SAT`, returning the recovered assignment
and the exact sequence of `CNF-SAT` decision queries issued to `cnfSatDeciderSmall`. -/
def cnfPrefixSearchTraceAux (φ : CNFFormula) : Nat → Word → List CNFFormula → Word × List CNFFormula
  | 0, acc, qs => (acc, qs)
  | rem + 1, acc, qs =>
    let q := cnfRestrictPrefix φ (acc ++ [false])
    let nextAcc := if cnfSatDeciderSmall q then acc ++ [false] else acc ++ [true]
    cnfPrefixSearchTraceAux φ rem nextAcc (qs ++ [q])

/-- Top-level executable bit-by-bit `SAT` prefix searcher on `CNFFormula`. -/
def cnfPrefixSearchTrace (φ : CNFFormula) : Word × List CNFFormula :=
  cnfPrefixSearchTraceAux φ φ.numVars [] []

/-- Concrete 3-variable CNF formula `(x₀ ∨ x₁) ∧ (¬x₁ ∨ ¬x₂) ∧ (x₀ ∨ ¬x₂) ∧ (x₂) ∧ (¬x₀ ∨ ¬x₁)`,
uniquely satisfied by `[true, false, true]`. -/
def witnessFormula3 : CNFFormula :=
  ⟨3, [
    [⟨0, true⟩, ⟨1, true⟩],
    [⟨1, false⟩, ⟨2, false⟩],
    [⟨0, true⟩, ⟨2, false⟩],
    [⟨2, true⟩],
    [⟨0, false⟩, ⟨1, false⟩]
  ]⟩

/-- **Executable Witness 1 (`witness1_cnf3_prefix_search_recovers_sat`):**
Bit-by-bit adaptive prefix search using ONLY the `CNF-SAT` decision oracle `cnfSatDeciderSmall` on
`witnessFormula3` issues exactly 3 `SAT` queries (testing `x₀ = false`, `x₀ = true ∧ x₁ = false`,
and `x₀ = true ∧ x₁ = false ∧ x₂ = false`) and recovers the unique satisfying assignment
`[true, false, true]`. -/
theorem witness1_cnf3_prefix_search_recovers_sat :
    let res := cnfPrefixSearchTrace witnessFormula3
    res.1 = [true, false, true] ∧
    evalCNF witnessFormula3 res.1 = true ∧
    res.2.length = 3 ∧
    res.2.map cnfSatDeciderSmall = [false, true, false] ∧
    (List.range 8).filter (fun i => evalCNF witnessFormula3 (fixedBits 3 i)) =
      [natOfBits [true, false, true]] := by
  decide

/-- Concrete derangement bijection `π : Fin 8 → Fin 8` (`x ↦ (3 * x + 5) mod 8`). -/
def fin8Perm (x : Fin 8) : Fin 8 :=
  ⟨(3 * x.val + 5) % 8, Nat.mod_lt _ (by decide)⟩

/-- Exact inverse of `fin8Perm` (`y ↦ (3 * (y + 3)) mod 8`). -/
def fin8PermInv (y : Fin 8) : Fin 8 :=
  ⟨(3 * (y.val + 3)) % 8, Nat.mod_lt _ (by decide)⟩

/-- Preimage search relation on `Fin 8` induced by `fin8Perm`. -/
def fin8PermRel (y x : Fin 8) : Bool :=
  decide (fin8Perm x = y)

/-- Decision predicate `L_{R_π}(y) := ∃ x : Fin 8, π x = y` for `fin8PermRel`. -/
def fin8PermDecision (y : Fin 8) : Bool :=
  (List.finRange 8).any (fun x => fin8PermRel y x)

/-- **Executable Witness 2 (`witness2_fin8_perm_trivial_decision`):**
On `Fin 8`, `fin8Perm` is a bijection whose induced relation `fin8PermRel` has a completely trivial
decision predicate (`∀ y : Fin 8, fin8PermDecision y = true`), yet every instance has a unique
witness `fin8PermInv y` distinct from `y` itself (non-trivial witness recovery). -/
theorem witness2_fin8_perm_trivial_decision :
    (∀ y : Fin 8, fin8PermDecision y = true) ∧
    (∀ x : Fin 8, fin8PermInv (fin8Perm x) = x) ∧
    (∀ y : Fin 8, fin8Perm (fin8PermInv y) = y) ∧
    (∀ y : Fin 8, fin8PermInv y ≠ y) ∧
    (∀ y x₁ x₂ : Fin 8, fin8PermRel y x₁ = true → fin8PermRel y x₂ = true → x₁ = x₂) := by
  decide

/-- Executable `NP` prefix-extension oracle for `fin8PermRel` on 3-bit words: accepts `(y, p)` iff
there exists `x : Fin 8` with `fin8Perm x = y` whose 3-bit representation extends prefix `p`. -/
def fin8PrefixExtOracle (y : Fin 8) (p : Word) : Bool :=
  (List.finRange 8).any fun x =>
    fin8PermRel y x && decide ((fixedBits 3 x.val).take p.length = p)

/-- Executable 3-query `FP^{NP}` prefix-search loop for `fin8PermRel`, returning the recovered
3-bit witness word and the exact list of 3 prefix queries issued. -/
def fin8PrefixSearchTrace (y : Fin 8) : Word × List Word :=
  let q0 := [false]
  let p1 := if fin8PrefixExtOracle y q0 then [false] else [true]
  let q1 := p1 ++ [false]
  let p2 := if fin8PrefixExtOracle y q1 then p1 ++ [false] else p1 ++ [true]
  let q2 := p2 ++ [false]
  let p3 := if fin8PrefixExtOracle y q2 then p2 ++ [false] else p2 ++ [true]
  (p3, [q0, q1, q2])

/-- **Executable Witness 3 (`witness3_fin8_fp_np_prefix_trace`):**
Even though `fin8PermDecision` is identically `true` (conveying 0 bits), 3 adaptive queries to
the `NP` prefix-extension oracle `fin8PrefixExtOracle` recover the exact 3-bit preimage
`fixedBits 3 (fin8PermInv y).val` for EVERY `y : Fin 8`. -/
theorem witness3_fin8_fp_np_prefix_trace :
    ∀ y : Fin 8,
      let res := fin8PrefixSearchTrace y
      res.1 = fixedBits 3 (fin8PermInv y).val ∧
      res.2.length = 3 ∧
      natOfBits res.1 = (fin8PermInv y).val ∧
      fin8PermRel y (fin8PermInv y) = true := by
  decide

/-- A concrete bounded 2-query adaptive searcher on `Fin 8`: queries `0`, then adaptively queries
`3` (if `O 0`) or `5` (otherwise), and outputs `6` if either query succeeded or `2` otherwise. -/
def boundedSearcherFin8 (O : Fin 8 → Bool) : Fin 8 × List (Fin 8) :=
  let q0 : Fin 8 := 0
  let a0 := O q0
  let q1 : Fin 8 := if a0 then 3 else 5
  let a1 := O q1
  let out : Fin 8 := if a0 || a1 then 6 else 2
  (out, [q0, q1])

/-- Empty-stage oracle on `Fin 8` (before planting the diagonalized witness). -/
def emptyFin8Oracle : Fin 8 → Bool := fun _ => false

/-- Diagonalized oracle on `Fin 8` planting the unique witness `w* := 1`, chosen outside the
query transcript `[0, 5]` and output `2` of `boundedSearcherFin8 emptyFin8Oracle`. -/
def plantedFin8Oracle : Fin 8 → Bool := fun x => decide (x = (1 : Fin 8))

/-- **Executable Witness 4 (`witness4_fin8_oracle_stage_diagonalization`):**
On `Fin 8`, planting the unique witness `1` outside the `≤ 2` queries `[0, 5]` and output `2` of
`boundedSearcherFin8 emptyFin8Oracle` leaves BOTH the query transcript AND output completely
invariant (`boundedSearcherFin8 plantedFin8Oracle = boundedSearcherFin8 emptyFin8Oracle`), so the
bounded searcher fails to recover the unique planted witness `1`. -/
theorem witness4_fin8_oracle_stage_diagonalization :
    let (out0, qs0) := boundedSearcherFin8 emptyFin8Oracle
    let (out1, qs1) := boundedSearcherFin8 plantedFin8Oracle
    qs0.length ≤ 2 ∧
    (1 : Fin 8) ∉ qs0 ∧
    (1 : Fin 8) ≠ out0 ∧
    (∀ q ∈ qs0, emptyFin8Oracle q = plantedFin8Oracle q) ∧
    out1 = out0 ∧
    qs1 = qs0 ∧
    plantedFin8Oracle 1 = true ∧
    plantedFin8Oracle out1 = false ∧
    (∀ x : Fin 8, plantedFin8Oracle x = true → x = 1) := by
  decide

end PNP.BG94
