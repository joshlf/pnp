/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekChromy20SwitchListCore
import PNP.CepekChromy20OBDDSuccinctnessAndPITheorem
import PNP.CepekChromy20TransformationsAndQueriesCore

/-!
# Čepek–Chromý (IJCAI 2020) Switch-List Representations Atlas (`0`-Mathlib Master Index)

This master atlas packages the complete formalization of Ondřej Čepek and Miloš Chromý,
*"Switch-List Representations in a Knowledge Compilation Map"*, *IJCAI-20*, pp. 1651–1657,
`doi:10.24963/ijcai.2020/229`, across three core modules with zero direct `import Mathlib.*`
dependencies:

1. **`SwitchListCoreSuite`:** Big-endian encoding `vecToNat` / `natToVec`, fixed-order SLR
   canonicity (`slr_canonicity`), exact `SwitchListRep ↔ IntervalRep` equivalence and size
   bounds, repaired dyadic interval-to-DNF decomposition (`≤ max (2n - 2) 1` terms per interval),
   `Proposition 3` (`CNF < SL`, `DNF < SL`), and `Proposition 4` (`SL < MODS`, `SL < ¬MODS`).
2. **`OBDDSuccinctnessAndPISuite`:** `Lemma 6` (`|R_l| ≤ k`), `Lemma 9` (`|MR| ≤ k`), repaired
   `Lemma 10` (suffix-length filter `m₀ ≤ |p|` with `+ 1`), `Corollary 11` (`≤ |I| · k + 1`),
   Wegener's ROBDD level-width `Theorem 12`, quadratic `O(k n^2)` ROBDD upper bound for `SL`,
   `Proposition 13` (`OBDD_< < SL` and `OBDD < SL`), strict separation `OBDD < OBDD_<`,
   `Proposition 14` (`SL` incomparable with `PI` and `IP`), and `Corollary 15` (`PI` incomparable
   with `MODS`).
3. **`TransformationsAndQueriesSuite`:** All `Table 1` transformations (`¬C`, unbounded same-order
   `∧C*` / `∨C*`, repaired single-pass `CD` for `val = true` and `val = false`, repaired `SFO`
   with `q > r + 1` and adjacent-interval consolidation, and MSB-to-LSB `FO` with potential `Φ`
   bounding both per-step and deferred modes by `≤ 2 · |I_0|`), all eight `Section 5` queries
   (`CO`, `VA`, `IM`, `CE`, `CT`, `ME`, same-order `SE` / `EQ`, and cross-order `SE` / `EQ`),
   and `CD`-driven reduced ROBDD compilation `slrToOBDD`.
4. **`AdversarialRepairsSuite`:** Concrete refutations and witnesses for all eight repaired
   edge cases and boundary hypotheses (published `Lemma 10` empty-prefix and off-by-one defects,
   `Proposition 3` `2n - 4` term bound at `n = 3`, published `FO` `q > r` split criterion on
   `[2, 5]`, all three `CD` edge cases, `Proposition 14` `1 ≤ n` guard, `OBDD < OBDD_<`
   separation, and all eight queries including cross-order `SE` / `EQ`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CepekChromy20SwitchListsAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.CepekChromy20SwitchListCore
open PNP.CepekChromy20OBDDSuccinctnessAndPITheorem
open PNP.CepekChromy20TransformationsAndQueriesCore

/-! ## Section 1: Packaged Suites for Modules 1–3 -/

/-- Packaged suite of core switch-list foundations, interval equivalence, and `Propositions 3–4`. -/
structure SwitchListCoreSuite : Prop where
  -- Exact bijection between Boolean assignments and `[0, 2^n)` under any variable order `π`.
  vec_nat_bijection :
    ∀ {n : Nat} (π : Equiv.Perm (Fin n)),
      (∀ {m : Nat}, m < 2 ^ n → vecToNat π (natToVec π m) = m) ∧
      (∀ x : Fin n → Bool, natToVec π (vecToNat π x) = x)
  -- Fixed-order canonicity of valid switch-list representations.
  slr_canonical :
    ∀ {n : Nat} {s₁ s₂ : SwitchListRep n},
      s₁.Valid → s₂.Valid → s₁.order = s₂.order →
      ((∀ x, evalSLR s₁ x = evalSLR s₂ x) ↔ s₁.f0 = s₂.f0 ∧ s₁.switches = s₂.switches)
  -- `slrToIR` validity, exact inverse, `≤ k / 2 + 1` interval bound, and semantic preservation.
  slr_ir_equiv :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (slrToIR s).Valid ∧ irToSLR (slrToIR s) = s ∧
      (slrToIR s).intervals.length ≤ s.switches.length / 2 + 1 ∧
      (∀ x, evalIR (slrToIR s) x = evalSLR s x)
  -- `irToSLR` validity, exact inverse, `≤ 2 * |I|` switch bound, and semantic preservation.
  ir_slr_equiv :
    ∀ {n : Nat} {ir : IntervalRep n}, ir.Valid →
      (irToSLR ir).Valid ∧ slrToIR (irToSLR ir) = ir ∧
      (irToSLR ir).switches.length ≤ 2 * ir.intervals.length ∧
      (∀ x, evalSLR (irToSLR ir) x = evalIR ir x)
  -- Repaired dyadic decomposition of `[a, b]` into `≤ max (2n - 2) 1` terms of width `≤ n`.
  dyadic_interval_dnf :
    ∀ (n a b : Nat), a ≤ b → b < 2 ^ n →
      (∀ x : Fin n → Bool,
        evalDNF (dyadicIntervalDNF n a b) x = decide (a ≤ bitsToNat x ∧ bitsToNat x ≤ b)) ∧
      (dyadicIntervalDNF n a b).length ≤ max (2 * n - 2) 1 ∧
      (∀ t ∈ dyadicIntervalDNF n a b, t.length ≤ n)
  -- Polynomial compilation `slrToDNF` with quadratic size upper bound `≤ 4 * (size + n + 1)^2`.
  slr_to_dnf_poly :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (∀ x, evalDNF (slrToDNF s) x = evalSLR s x) ∧
      (slrToDNF s).size ≤ 4 * (s.size + n + 1) ^ 2
  -- `Proposition 3`: `CNF < SL` and `DNF < SL`.
  prop3 : StrictlyMoreSuccinct cnfLang slLang ∧ StrictlyMoreSuccinct dnfLang slLang
  -- `Proposition 4`: `SL < MODS` and `SL < ¬MODS`.
  prop4 : StrictlyMoreSuccinct slLang modsLang ∧ StrictlyMoreSuccinct slLang negModsLang

/-- Constructor certifying `SwitchListCoreSuite`. -/
theorem switchListCoreSuite_cert : SwitchListCoreSuite where
  vec_nat_bijection := fun π => ⟨fun hm => vecToNat_natToVec π hm, natToVec_vecToNat π⟩
  slr_canonical := fun h₁ h₂ hord => slr_canonicity h₁ h₂ hord
  slr_ir_equiv := fun hs =>
    ⟨slrToIR_valid hs, irToSLR_slrToIR hs, slrToIR_length_le _, evalIR_slrToIR hs⟩
  ir_slr_equiv := fun hir =>
    ⟨irToSLR_valid hir, slrToIR_irToSLR hir, irToSLR_length_le _, evalSLR_irToSLR hir⟩
  dyadic_interval_dnf := dyadicIntervalDNF_spec
  slr_to_dnf_poly := fun hs => slrToDNF_spec hs
  prop3 := prop3_cnf_and_dnf_lt_sl
  prop4 := prop4_sl_lt_mods_and_negMods

/-- Packaged suite of OBDD succinctness (`Lemmas 6, 9, 10`, `Corollary 11`, `Theorem 12`,
`Proposition 13`) and prime-implicate/implicant incomparability (`Proposition 14`, `Corollary 15`). -/
structure OBDDSuccinctnessAndPISuite : Prop where
  -- `Lemma 6`: at most `k` relevant prefixes of any fixed length `l < n`.
  lemma6_relevant_bound :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → s.order = Equiv.refl (Fin n) →
      ∀ l < n, (relevantLenFinset (evalSLR s) l).card ≤ s.switches.length
  -- `Lemma 9`: at most `k` maximally relevant prefixes overall.
  lemma9_maxRelevant_bound :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → s.order = Equiv.refl (Fin n) →
      (maxRelevantFinset (evalSLR s)).card ≤ s.switches.length
  -- Repaired `Lemma 10`: suffix-filtered subfunction count `≤ |I| · |{p ∈ MR : m₀ ≤ |p|}| + 1`.
  lemma10_subfunctions :
    ∀ (k : Nat) {n : Nat} (f : (Fin n → Bool) → Bool) (I : Finset (Fin n))
      (hI : I.Nonempty), I.card = k →
      (subfunctionsOn f I).card ≤
        I.card * ((maxRelevantFinset f).filter fun p => (I.min' hI).val ≤ p.length).card + 1
  -- `Corollary 11`: arbitrary subset `I` induces at most `|I| · k + 1` distinct subfunctions.
  cor11_subfunctions_slr :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ I : Finset (Fin n),
      (subfunctionsOn (evalSLR s) I).card ≤ I.card * s.switches.length + 1
  -- Wegener's `Theorem 12`: exact ROBDD level-width and total node count formula.
  thm12_wegener :
    ∀ {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}, IsReduced π G →
      (∀ k : Fin n, (levelNodes π G k).card = (essentialCofactors π (evalOBDD G) k).card) ∧
      G.size = (sinkNodes G).card + ∑ k : Fin n, (essentialCofactors π (evalOBDD G) k).card
  -- Quadratic `O(k n^2)` reduced ROBDD size bound for any valid SLR under any variable order `π`.
  slr_robdd_quadratic :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ π : Equiv.Perm (Fin n),
      let G := buildROBDDFromFn π (evalSLR s)
      IsReduced π G ∧ (∀ x, evalOBDD G x = evalSLR s x) ∧
      G.size ≤ 2 + n * n * s.switches.length + n
  -- `Proposition 13`: `OBDD_< < SL` (for every fixed order family) and `OBDD < SL`.
  prop13 :
    ∀ ord : ∀ n : Nat, Equiv.Perm (Fin n),
      StrictlyMoreSuccinct (obddFixedOrderLang ord) slLang ∧ StrictlyMoreSuccinct obddLang slLang
  -- Strict succinctness separation `OBDD < OBDD_<` via `Bryant86` variable-ordering witness.
  obdd_lt_obddFixedOrder :
    StrictlyMoreSuccinct obddLang (obddFixedOrderLang separatedOrderFamily)
  -- `Proposition 14`: `SL` is incomparable in succinctness with both `PI` and `IP`.
  prop14 :
    (¬ AtLeastAsSuccinct slLang piLang ∧ ¬ AtLeastAsSuccinct piLang slLang) ∧
    (¬ AtLeastAsSuccinct slLang ipLang ∧ ¬ AtLeastAsSuccinct ipLang slLang)
  -- `Corollary 15`: `PI` is incomparable in succinctness with `MODS`.
  cor15 : ¬ AtLeastAsSuccinct piLang modsLang ∧ ¬ AtLeastAsSuccinct modsLang piLang

/-- Constructor certifying `OBDDSuccinctnessAndPISuite`. -/
theorem obddSuccinctnessAndPISuite_cert : OBDDSuccinctnessAndPISuite where
  lemma6_relevant_bound := fun hs hord l hl => lemma6_card_relevant_le hs hord l hl
  lemma9_maxRelevant_bound := fun hs hord => lemma9_card_maxRelevant_le hs hord
  lemma10_subfunctions := lemma10_repaired
  cor11_subfunctions_slr := fun hs I => corollary11_switch_subfunctions_le hs I
  thm12_wegener := fun hred => theorem12_wegener_level_and_size hred
  slr_robdd_quadratic := fun hs π => slr_robdd_size_bound hs π
  prop13 := prop13_obddFixedOrder_and_obdd_lt_sl
  obdd_lt_obddFixedOrder := obdd_strictly_more_succinct_obddFixedOrder
  prop14 := prop14_sl_incomparable_pi_ip
  cor15 := cor15_pi_incomparable_mods

/-- Packaged suite of all `Table 1` transformations, all eight `Section 5` queries, and
`CD`-driven reduced ROBDD compilation `slrToOBDD`. -/
structure TransformationsAndQueriesSuite : Prop where
  -- Negation (`¬C`): `O(1)` validity and exact negation semantics.
  neg_slr :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (negSLR s).Valid ∧ ∀ x, evalSLR (negSLR s) x = !evalSLR s x
  -- Unbounded same-order conjunction (`∧C*`) with linear switch bound `≤ ∑ k_j`.
  and_same_order_list :
    ∀ {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n)),
      (∀ s ∈ ss, s.Valid ∧ s.order = π) →
      (andSameOrderListSLR π ss).Valid ∧ (andSameOrderListSLR π ss).order = π ∧
      (andSameOrderListSLR π ss).switches.length ≤ (ss.map fun s => s.switches.length).sum ∧
      (∀ x, evalSLR (andSameOrderListSLR π ss) x = ss.all fun s => evalSLR s x)
  -- Unbounded same-order disjunction (`∨C*`) with linear switch bound `≤ ∑ k_j`.
  or_same_order_list :
    ∀ {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n)),
      (∀ s ∈ ss, s.Valid ∧ s.order = π) →
      (orSameOrderListSLR π ss).Valid ∧ (orSameOrderListSLR π ss).order = π ∧
      (orSameOrderListSLR π ss).switches.length ≤ (ss.map fun s => s.switches.length).sum ∧
      (∀ x, evalSLR (orSameOrderListSLR π ss) x = ss.any fun s => evalSLR s x)
  -- Repaired single-pass conditioning (`CD`) for both `val = true` and `val = false`.
  cd_single :
    ∀ {n : Nat} {s : SwitchListRep (n + 1)}, s.Valid → ∀ (v : Fin (n + 1)) (val : Bool),
      (condSLR s v val).Valid ∧ (condSLR s v val).switches.length ≤ s.switches.length ∧
      (∀ y : Fin n → Bool, evalSLR (condSLR s v val) y = evalSLR s (insertBit v val y))
  -- Multi-variable conditioning (`condListSLR`) on arbitrary literal terms.
  cd_list :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ L : List (Lit n),
      match condListSLR s L with
      | none => ∀ x, evalTerm L x = false
      | some ⟨_, s'⟩ =>
        s'.Valid ∧ s'.switches.length ≤ s.switches.length ∧
        ((∀ y, evalSLR s' y = true) ↔ (∀ x, evalTerm L x = true → evalSLR s x = true)) ∧
        ((∃ y, evalSLR s' y = true) ↔ (∃ x, evalTerm L x = true ∧ evalSLR s x = true))
  -- Repaired single-variable forgetting (`SFO`) preserving potential `Φ` and `≤ 2 · |I_0|`.
  sfo_single :
    ∀ {n : Nat} {s : SwitchListRep (n + 1)}, s.Valid → ∀ v : Fin (n + 1),
      let S := n - (s.order.symm v).val
      (sfoSLR s v).Valid ∧
      potentialPhi S (slrToIR (sfoSLR s v)).intervals ≤ potentialPhi S (slrToIR s).intervals ∧
      (slrToIR (sfoSLR s v)).intervals.length ≤ 2 * (slrToIR s).intervals.length ∧
      (∀ y : Fin n → Bool,
        evalSLR (sfoSLR s v) y = (evalSLR s (insertBit v false y) || evalSLR s (insertBit v true y)))
  -- Unified `≤ 2m` bound for both per-step and deferred MSB-to-LSB interval forgetting.
  fo_two_m_modes :
    ∀ (widths : List Nat) (L : List (Nat × Nat)), widths.Pairwise (· ≥ ·) →
      (foIntervalsPerStep widths L).length ≤ 2 * L.length ∧
      (consolidateIntervals (foIntervalsDeferredRaw widths L)).length ≤ 2 * L.length
  -- Subset forgetting (`FO`) in MSB-to-LSB order with `≤ 2 · |I_0|` intervals and `≤ 2k + 4` switches.
  fo_subset :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ V : Finset (Fin n),
      let res := foSLR s V
      res.rep.Valid ∧ res.rem + V.card = n ∧
      (slrToIR res.rep).intervals.length ≤ 2 * (slrToIR s).intervals.length ∧
      res.rep.switches.length ≤ 2 * s.switches.length + 4 ∧
      (∀ x : Fin n → Bool,
        evalSLR res.rep (x ∘ res.keep) = true ↔ ∃ α : Fin n → Bool, evalSLR s (patchOn V α x) = true)
  -- Query `CO` (Consistency, `O(1)`).
  query_co :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (coSLR s = true ↔ ∃ x : Fin n → Bool, evalSLR s x = true)
  -- Query `VA` (Validity, `O(1)`).
  query_va :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (vaSLR s = true ↔ ∀ x : Fin n → Bool, evalSLR s x = true)
  -- Query `IM` (Implicant check, `O(kn)`).
  query_im :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ t : Term n,
      (imSLR s t = true ↔ ∀ x : Fin n → Bool, evalTerm t x = true → evalSLR s x = true)
  -- Query `CE` (Clausal Entailment, `O(kn)`).
  query_ce :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ c : Clause n,
      (ceSLR s c = true ↔ ∀ x : Fin n → Bool, evalSLR s x = true → evalClause c x = true)
  -- Query `CT` (Model Counting, `O(k)`).
  query_ct :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      ctSLR s = (Finset.univ.filter fun x : Fin n → Bool => evalSLR s x = true).card
  -- Query `ME` (Model Enumeration, output-linear `Nodup` list of length `ctSLR`).
  query_me :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid →
      (meSLR s).Nodup ∧ (∀ x : Fin n → Bool, x ∈ meSLR s ↔ evalSLR s x = true) ∧
      (meSLR s).length = ctSLR s
  -- Same-order `SE` (Sentential Entailment, `O(k₁ + k₂)`).
  query_se_same_order :
    ∀ {n : Nat} {s₁ s₂ : SwitchListRep n}, s₁.Valid → s₂.Valid → s₁.order = s₂.order →
      (seSameOrderSLR s₁ s₂ = true ↔
        ∀ x : Fin n → Bool, evalSLR s₁ x = true → evalSLR s₂ x = true)
  -- Same-order `EQ` (Equivalence, `O(k₁ + k₂)`).
  query_eq_same_order :
    ∀ {n : Nat} {s₁ s₂ : SwitchListRep n}, s₁.Valid → s₂.Valid → s₁.order = s₂.order →
      (eqSameOrderSLR s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = evalSLR s₂ x)
  -- `CD`-driven ROBDD compiler `slrToOBDD` producing canonical reduced `O(k n^2)` ROBDDs.
  slr_to_obdd_cd :
    ∀ {n : Nat} {s : SwitchListRep n}, s.Valid → ∀ π : Equiv.Perm (Fin n),
      IsReduced π (slrToOBDD π s) ∧ (∀ x, evalOBDD (slrToOBDD π s) x = evalSLR s x) ∧
      (slrToOBDD π s).size ≤ 2 + n * n * s.switches.length + n
  -- Cross-order `SE` (Sentential Entailment for arbitrary-order SLRs via `slrToOBDD` + `bddApply`).
  query_se_cross_order :
    ∀ {n : Nat} (π : Equiv.Perm (Fin n)) {s₁ s₂ : SwitchListRep n}, s₁.Valid → s₂.Valid →
      (seSLR π s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = true → evalSLR s₂ x = true)
  -- Cross-order `EQ` (Equivalence for arbitrary-order SLRs via `slrToOBDD` + `bddApply`).
  query_eq_cross_order :
    ∀ {n : Nat} (π : Equiv.Perm (Fin n)) {s₁ s₂ : SwitchListRep n}, s₁.Valid → s₂.Valid →
      (eqSLR π s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = evalSLR s₂ x)

/-- Constructor certifying `TransformationsAndQueriesSuite`. -/
theorem transformationsAndQueriesSuite_cert : TransformationsAndQueriesSuite where
  neg_slr := fun hs => ⟨negSLR_valid hs, evalSLR_negSLR _⟩
  and_same_order_list := andSameOrderListSLR_spec
  or_same_order_list := orSameOrderListSLR_spec
  cd_single := fun hs v val => condSLR_spec hs v val
  cd_list := fun hs L => condListSLR_spec hs L
  sfo_single := fun hs v => sfoSLR_spec hs v
  fo_two_m_modes := foIntervals_potential_and_two_m_bound
  fo_subset := fun hs V => foSLR_spec hs V
  query_co := fun hs => coSLR_iff hs
  query_va := fun hs => vaSLR_iff hs
  query_im := fun hs t => imSLR_iff hs t
  query_ce := fun hs c => ceSLR_iff hs c
  query_ct := fun hs => ctSLR_eq_card hs
  query_me := fun hs => meSLR_spec hs
  query_se_same_order := fun h₁ h₂ hord => seSameOrderSLR_iff h₁ h₂ hord
  query_eq_same_order := fun h₁ h₂ hord => eqSameOrderSLR_iff h₁ h₂ hord
  slr_to_obdd_cd := fun hs π => slrToOBDD_spec hs π
  query_se_cross_order := seSLR_iff
  query_eq_cross_order := eqSLR_iff

/-! ## Section 2: Concrete Counterexamples & Boundary Witnesses -/

/-- Packaged suite certifying all eight concrete counterexamples, repaired boundary conditions,
and cross-order query witnesses. -/
structure AdversarialRepairsSuite : Prop where
  -- Refutation of published `Lemma 10` empty-prefix defect on `f(x) = x_0`, `I = {0}`.
  lemma10_empty_prefix_ce :
    let f : (Fin 2 → Bool) → Bool := fun x => x 0
    (∀ p : List Bool, 1 ≤ p.length → ¬ IsMaxRelevant f p) ∧
    (subfunctionsOn f ({0} : Finset (Fin 2))).card = 2
  -- Refutation of published `Lemma 10` off-by-one defect on `f(x) = x_0 ∧ x_1`, `I = {1}`.
  lemma10_off_by_one_ce :
    let f : (Fin 3 → Bool) → Bool := fun x => x 0 && x 1
    (∀ p : List Bool, 2 ≤ p.length → ¬ IsMaxRelevant f p) ∧
    (subfunctionsOn f ({1} : Finset (Fin 3))).card = 2
  -- Refutation of published `Proposition 3` `2n - 4` term claim on `[1, 6]` at `n = 3`.
  prop3_two_n_minus_four_ce :
    ∀ φ : DNF 3,
      (∀ x : Fin 3 → Bool, evalDNF φ x = decide (1 ≤ bitsToNat x ∧ bitsToNat x ≤ 6)) →
      3 ≤ φ.length
  -- Refutation of published `FO` split criterion `q > r` on `[2, 5]` at `n = 4, i = 2`.
  fo_split_criterion_ce :
    let iv := (2, 5); let pubOut : List (Nat × Nat) := [(0, 1), (2, 3)]
    (iv.1 % 4 > iv.2 % 4) ∧ (¬ pubOut.Pairwise (fun p q => p.2 + 1 < q.1)) ∧
    sfoInterval 2 iv = [(0, 3)] ∧
    (∀ m : Fin 8, evalIntervalsAt pubOut m.val = evalIntervalsAt (sfoInterval 2 iv) m.val)
  -- Concrete `decide` witness verifying all three repaired `CD` edge cases (`f_1(0..0)`, flush, `f_0`).
  cd_edge_cases_witness :
    let s1 : SwitchListRep 3 := ⟨Equiv.refl (Fin 3), false, [1, 4]⟩
    let s0 : SwitchListRep 3 := ⟨Equiv.refl (Fin 3), false, [3, 7]⟩
    (condSLR s1 1 true).f0 = true ∧ (condSLR s1 1 true).switches = [2] ∧
    (condSLR s0 1 false).f0 = false ∧ (condSLR s0 1 false).switches = [2]
  -- `Proposition 14` exponential `PI` lower bound with repaired `1 ≤ n` guard.
  prop14_n_ge_one_lb :
    ∀ {n : Nat}, 1 ≤ n → ∀ φ : CNF (2 * n),
      IsPrimeImplicatesCNF φ → (∀ z, evalCNF φ z = prop14Fn n z) → 2 ^ n ≤ φ.length
  -- Strict succinctness separation `OBDD < OBDD_<` separating variable-order vs. fixed-order OBDDs.
  obdd_vs_obdd_fixed_order :
    StrictlyMoreSuccinct obddLang (obddFixedOrderLang separatedOrderFamily)
  -- Concrete witness verifying all 8 queries including cross-order `SE` and `EQ`.
  queries_cross_order_witness :
    let πswap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let s1 : SwitchListRep 2 := ⟨Equiv.refl (Fin 2), false, [1]⟩
    let s2 : SwitchListRep 2 := ⟨πswap, false, [1]⟩
    coSLR s1 = true ∧ vaSLR s1 = false ∧ imSLR s1 [(0, true)] = true ∧
    ceSLR s1 [(0, true), (1, true)] = true ∧ ctSLR s1 = 3 ∧ (meSLR s1).length = 3 ∧
    seSameOrderSLR s1 s1 = true ∧ eqSameOrderSLR s1 s1 = true ∧
    seSLR (Equiv.refl (Fin 2)) s1 s2 = true ∧ eqSLR (Equiv.refl (Fin 2)) s1 s2 = true

/-- Constructor certifying `AdversarialRepairsSuite`. -/
theorem adversarialRepairsSuite_cert : AdversarialRepairsSuite where
  lemma10_empty_prefix_ce := refute_published_lemma10_empty_prefix
  lemma10_off_by_one_ce := refute_published_lemma10_off_by_one
  prop3_two_n_minus_four_ce := refute_prop3_two_n_minus_four
  fo_split_criterion_ce := refute_published_fo_split_criterion
  cd_edge_cases_witness := cd_repairs_witness
  prop14_n_ge_one_lb := fun hn φ hpi hev => prop14Fn_pi_exp_lb hn φ hpi hev
  obdd_vs_obdd_fixed_order := obdd_strictly_more_succinct_obddFixedOrder
  queries_cross_order_witness := queries_and_cross_order_witness

/-! ## Section 3: Master Atlas Theorem -/

/-- Master atlas bundling all four Čepek–Chromý (IJCAI 2020) switch-list formalization suites
(`SwitchListCoreSuite`, `OBDDSuccinctnessAndPISuite`, `TransformationsAndQueriesSuite`, and
`AdversarialRepairsSuite`) across Sections 2–5 and Table 1. -/
theorem cepekChromy20_switchLists_atlas :
    SwitchListCoreSuite ∧
    OBDDSuccinctnessAndPISuite ∧
    TransformationsAndQueriesSuite ∧
    AdversarialRepairsSuite :=
  ⟨switchListCoreSuite_cert,
   obddSuccinctnessAndPISuite_cert,
   transformationsAndQueriesSuite_cert,
   adversarialRepairsSuite_cert⟩

end PNP.CepekChromy20SwitchListsAtlas
