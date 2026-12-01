/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBCPFregeForallRedDichotomy
import PNP.QParityFregeForallRedUpperBound
import PNP.UniversalRelationKRWLowerBound

/-!
# Higher QBF Proof Complexity Atlas (`PNP.HigherQBFProofComplexityAtlas`)

This module closes the `Frege + ∀-red` / `EF + ∀-red` development around the
Beyersdorff–Bonacina–Chew–Pich (*ITCS 2016* / *J. ACM* 67(2), 2020) strategy-extraction
characterization. It adds one new lower bound, obtained by feeding a classical formula-size lower
bound through formula strategy extraction, and then collects the theory in a single statement.

## New Results

1. **Khrapchenko for `{→, ⊥}` formulas (`pform_parity_formSize_lb`).** A polarity-tracking
   translation `pformToDeMorgan` turns a `PForm` into a `DeMorganFormula` with no more leaves
   than the formula has symbols, so the imported Khrapchenko bound
   `PNP.UniversalRelationKRWLowerBound.parity_leafSize_lb` gives `n ^ 2 ≤ φ.formSize` for every
   `PForm` computing `n`-bit parity.
2. **Winning formula strategies for `QParity` compute parity
   (`qparity_winning_formula_computes_parity`).** By the imported uniqueness theorem
   `qparity_unique_winning_strategy`, the response formula of `z` in any winning
   `FormulaUnivStrategy (qparityPCNF n)` is a formula for the parity of the inputs; hence
   `n ^ 2 ≤ S.size` (`qparity_formula_strategy_size_lb`).
3. **Quadratic `Frege + ∀-red` lower bound (`qfrege_qparity_quadratic_lower_bound`).** Since
   formula strategy extraction is linear (`extractFormulaStrategy_size_le`), every
   `π : QFregeProof (qparityPCNF n)` with `1 ≤ n` satisfies
   `n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize`. Together with the quadratic upper bound
   `π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2` of `PNP.QParityFregeForallRedUpperBound`,
   the `Frege + ∀-red` proof size of `QParity` is quadratic up to constant factors
   (`qfrege_qparity_quadratic_upper_and_lower_bounds`).
4. **Inhabitation witnesses.** `qparityFamily_hasPolyQFrege` and
   `qparityFamily_hasPolyFormulaStrategyAndFrege` show that both sides of the exact polynomial
   equivalence of `PNP.BBCPFregeForallRedDichotomy` are inhabited by a family of false QBFs, and
   `not_hasPolyQFrege_of_true` shows that the hypothesis `¬ HasPolyQFrege Φ` of the lower-bound
   dichotomy is satisfiable (by families containing a true QBF).

## The Atlas

`higher_qbf_frege_dichotomy_grand_atlas` collects soundness, the simulation chain
`Q-Res ≤_p QU-Res ≤_p Frege + ∀-red ≤_p EF + ∀-red` and `AC⁰-Frege + ∀-red ≤_p Frege + ∀-red`,
the `QParity` bounds and non-simulations, formula and circuit strategy extraction, both transfer
directions for `Frege + ∀-red` and for `EF + ∀-red`, the two dichotomies, and the inhabitation
witnesses. Its docstring marks which items are proved upstream in the `PNP.QBFFrege*` modules and
are only re-collected.

## Scope

* The `QParity` lower bound is quadratic, not super-polynomial. This route can never exceed the
  best available formula-size lower bound for the strategy function, and no super-polynomial
  `Frege + ∀-red` lower bound for a family of false QBFs is proved anywhere in this development.
* The lower-bound dichotomy is a transfer statement. Its hypothesis `¬ HasPolyQFrege Φ` is only
  known to be satisfiable through true QBFs; for families of false QBFs it is open.
* `qparityFregeConst`, `forwardSchemaConst`, `reverseSchemaConst`, `schemaMaxTree`, and
  `transferSchemaConst` are fixed natural numbers independent of all inputs. The first three are
  sums of explicit Kalmar derivation tree sizes whose numeral values are not computed.
* All QBFs are prenex CNFs (`PCNF`); "classical Frege" and "classical `EF`" are the Hilbert
  systems over `{→, ⊥}` with rules `stdPFormRules` (`GenFregeDeriv`, `PEFDeriv`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HigherQBFProofComplexityAtlas

open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeParitySeparation (qbfResMaxClauseLen qFrege_p_simulates_in_qEF)
open PNP.QBFFregeAC0Compile (schemaMaxTree)
open PNP.QBFFregeReverseTransfer (transferSchemaConst qef_to_strategy_pefDeriv)
open PNP.QBFFregeGenuineTransfer
open PNP.FregeAndEFForallRedCore
open PNP.BBCPFregeForallRedDichotomy
open PNP.QParityFregeForallRedUpperBound (qparityFregeConst resToFregeBound
  qFrege_qparity_quadratic_refutation quRes_p_simulates_in_qFrege
  qAC0Frege_p_simulates_in_qFrege qac0Frege_cannot_p_simulate_qFrege
  quRes_cannot_p_simulate_qFrege qRes_cannot_p_simulate_qFrege)
open PNP.KRWBlockCompositionCore (DeMorganFormula minDeMorganLeafSize minDeMorganLeafSize_le_leafSize)
open PNP.MonotoneKWAndRazborovBarrier (parityFn)
open PNP.AC0ParityLowerBound (parityWord)

/-! ## Section 1: From `{→, ⊥}` Formulas to De Morgan Formulas -/

/-- Extend an `n`-bit assignment to all variable indices, reading indices `≥ n` as `false`. -/
def extendAssign {n : Nat} (a : PNP.FiniteSearch.Assignment n) : QAssign :=
  fun v => if h : v < n then a ⟨v, h⟩ else false

/-- Polarity-tracking translation of a `{→, ⊥}` formula into a De Morgan formula over the first
`n` variables: `pformToDeMorgan n true φ` computes `φ` and `pformToDeMorgan n false φ` computes
`¬φ`, with negations pushed to the literals and variables `≥ n` read as `false`. -/
def pformToDeMorgan (n : Nat) : Bool → PForm → DeMorganFormula n
  | pos, .var v => if h : v < n then .atom ⟨v, h⟩ pos else .const (!pos)
  | pos, .bot => .const (!pos)
  | true, .imp α β => .or (pformToDeMorgan n false α) (pformToDeMorgan n true β)
  | false, .imp α β => .and (pformToDeMorgan n true α) (pformToDeMorgan n false β)

/-- Semantics of the translation: polarity `pos` tests `φ.eval = pos`. -/
theorem eval_pformToDeMorgan {n : Nat} (a : PNP.FiniteSearch.Assignment n) :
    ∀ (pos : Bool) (φ : PForm),
      (pformToDeMorgan n pos φ).eval a = (φ.eval (extendAssign a) == pos)
  | pos, .var v => by
      by_cases h : v < n
      · simp only [pformToDeMorgan, h, ↓reduceDIte, DeMorganFormula.eval, PForm.eval,
          extendAssign]
      · simp only [pformToDeMorgan, h, ↓reduceDIte, DeMorganFormula.eval, PForm.eval,
          extendAssign]
        cases pos <;> rfl
  | pos, .bot => by
      simp only [pformToDeMorgan, DeMorganFormula.eval, PForm.eval]
      cases pos <;> rfl
  | true, .imp α β => by
      simp only [pformToDeMorgan, DeMorganFormula.eval, PForm.eval,
        eval_pformToDeMorgan a false α, eval_pformToDeMorgan a true β]
      cases α.eval (extendAssign a) <;> cases β.eval (extendAssign a) <;> rfl
  | false, .imp α β => by
      simp only [pformToDeMorgan, DeMorganFormula.eval, PForm.eval,
        eval_pformToDeMorgan a true α, eval_pformToDeMorgan a false β]
      cases α.eval (extendAssign a) <;> cases β.eval (extendAssign a) <;> rfl

/-- The translation never has more leaves than the formula has symbols. -/
theorem leafSize_pformToDeMorgan_le {n : Nat} :
    ∀ (pos : Bool) (φ : PForm), (pformToDeMorgan n pos φ).leafSize ≤ φ.formSize
  | pos, .var v => by
      have h1 : (pformToDeMorgan n pos (.var v)).leafSize = 1 := by
        by_cases h : v < n <;>
          simp only [pformToDeMorgan, h, ↓reduceDIte, DeMorganFormula.leafSize]
      exact Nat.le_of_eq h1
  | pos, .bot => Nat.le_refl 1
  | true, .imp α β => by
      have h1 := leafSize_pformToDeMorgan_le (n := n) false α
      have h2 := leafSize_pformToDeMorgan_le (n := n) true β
      simp only [pformToDeMorgan, DeMorganFormula.leafSize, PForm.formSize]
      omega
  | false, .imp α β => by
      have h1 := leafSize_pformToDeMorgan_le (n := n) true α
      have h2 := leafSize_pformToDeMorgan_le (n := n) false β
      simp only [pformToDeMorgan, DeMorganFormula.leafSize, PForm.formSize]
      omega

/-- **Khrapchenko's bound for `{→, ⊥}` formulas:** any `PForm` computing `n`-bit parity on the
assignments `extendAssign a` has at least `n ^ 2` symbols. -/
theorem pform_parity_formSize_lb {n : Nat} (φ : PForm)
    (hφ : ∀ a : PNP.FiniteSearch.Assignment n, φ.eval (extendAssign a) = parityFn n a) :
    n ^ 2 ≤ φ.formSize := by
  have hev : ∀ a : PNP.FiniteSearch.Assignment n,
      (pformToDeMorgan n true φ).eval a = parityFn n a := by
    intro a
    rw [eval_pformToDeMorgan, hφ a]
    cases parityFn n a <;> rfl
  exact Nat.le_trans (PNP.UniversalRelationKRWLowerBound.parity_leafSize_lb n)
    (Nat.le_trans (minDeMorganLeafSize_le_leafSize (parityFn n) hev)
      (leafSize_pformToDeMorgan_le true φ))

/-! ## Section 2: `QParity` — Winning Formula Strategies Compute Parity -/

/-- The prefix of `qparityPCNF n` is `∃ x₀ … xₙ₋₁ ∀ z ∃ t₀ … tₙ₋₁` with `z = n`. -/
theorem qparity_prefix_split (n : Nat) :
    (qparityPCNF n).qprefix =
      embedExistentialPrefix n ++
        (Quant.univ, n) :: (List.range n).map (fun i => (Quant.exist, n + 1 + i)) := rfl

/-- The prefix of `qparityPCNF n` binds `2 * n + 1` variables. -/
theorem qparity_prefix_length (n : Nat) : (qparityPCNF n).qprefix.length = 2 * n + 1 := by
  rw [qparity_prefix_split]
  simp only [embedExistentialPrefix, List.length_append, List.length_map, List.length_range,
    List.length_cons]
  omega

/-- Quantifier facts for the universal variable `z = n` of `qparityPCNF n`: it is universal at
level `n`, and every variable of strictly smaller level is one of the existential inputs
`x₀ … xₙ₋₁`. -/
theorem qparity_z_facts (n : Nat) :
    quantOf (qparityPCNF n).qprefix n = some .univ ∧
    levelOf (qparityPCNF n).qprefix n = n ∧
    (∀ v, levelOf (qparityPCNF n).qprefix v < n →
      v < n ∧ quantOf (qparityPCNF n).qprefix v = some .exist) := by
  obtain ⟨_, _, hlev, hq, _, hlt⟩ := prefix_split_facts (Φ := qparityPCNF n)
    (qparity_prefix_split n)
  have hlen : (embedExistentialPrefix n).length = n := by
    simp only [embedExistentialPrefix, List.length_map, List.length_range]
  refine ⟨hq, by rw [hlev, hlen], fun v hv => ?_⟩
  have hv_mem := hlt v (by rw [hlen]; exact hv)
  have hvn : v < n := by
    rw [prefixVars_embedExistentialPrefix] at hv_mem
    exact List.mem_range.mp hv_mem
  refine ⟨hvn, ?_⟩
  rw [qparity_prefix_split n, quantOf_append_left hv_mem, quantOf_embedExistentialPrefix]
  simp only [hvn, ↓reduceIte]

/-- **Winning formula strategies for `QParity` compute parity:** for `1 ≤ n`, the response
formula of `z` in any winning `FormulaUnivStrategy (qparityPCNF n)` evaluates to the parity of
the existential inputs. -/
theorem qparity_winning_formula_computes_parity {n : Nat} (hn : 1 ≤ n)
    (S : FormulaUnivStrategy (qparityPCNF n)) (hS : S.Winning)
    (a : PNP.FiniteSearch.Assignment n) :
    (S.resp n).eval (extendAssign a) = parityFn n a := by
  obtain ⟨hqz, hlevz, hleft⟩ := qparity_z_facts n
  obtain ⟨x, hxdef⟩ : ∃ x : PNP.OracleCircuit.Word, x = (List.finRange n).map a := ⟨_, rfl⟩
  have hxlen : x.length = n := by
    rw [hxdef, List.length_map, List.length_finRange]
  have hx : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
    (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hxlen
  have huniq := qparity_unique_winning_strategy hn S.toUnivStrategy hS x hx
  have hpar : parityWord x = parityFn n a := by
    rw [hxdef]
    simp only [parityWord, parityFn, List.foldl_map]
  have hlook : ∀ v, v < n → wordToQAssign x v = extendAssign a v := by
    intro v hv
    have hv' : v < x.length := by rw [hxlen]; exact hv
    have hget : x[v]'hv' = a ⟨v, hv⟩ := by
      subst hxdef
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    simp only [wordToQAssign, PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hv',
      Option.getD_some, extendAssign, hv, ↓reduceDIte, hget]
  have hresp : S.toUnivStrategy.resp n (wordToQAssign x) =
      (S.resp n).eval (S.play (wordToQAssign x)) := S.play_univ _ hqz
  rw [← hpar, ← huniq, hresp]
  apply PForm.eval_congr_occurs
  intro v hv
  have hlv := S.resp_causal n hqz v hv
  rw [hlevz] at hlv
  obtain ⟨hvn, hqv⟩ := hleft v hlv
  rw [S.play_exist _ hqv, hlook v hvn]

/-- **Formula-size lower bound for `QParity` strategies:** for `1 ≤ n`, every winning formula
strategy of `qparityPCNF n` has total size at least `n ^ 2` (Khrapchenko's bound applied to the
response formula of `z`). -/
theorem qparity_formula_strategy_size_lb {n : Nat} (hn : 1 ≤ n)
    (S : FormulaUnivStrategy (qparityPCNF n)) (hS : S.Winning) : n ^ 2 ≤ S.size := by
  obtain ⟨hqz, _, _⟩ := qparity_z_facts n
  have hpar := pform_parity_formSize_lb (S.resp n)
    (qparity_winning_formula_computes_parity hn S hS)
  have hresp_le : (S.resp n).formSize ≤ S.size :=
    PForm.formSize_le_listFormSize
      (List.mem_map_of_mem (f := S.resp) (mem_univVarsRev_iff.mpr hqz))
  omega

/-- **Quadratic `Frege + ∀-red` lower bound for `QParity` via formula strategy extraction and
Khrapchenko's theorem:** for `1 ≤ n`, every `Frege + ∀-red` refutation `π` of `qparityPCNF n`
satisfies `n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize`. The extracted decision-list strategy is winning,
hence has at least `n ^ 2` symbols, while extraction is linear in `π`. -/
theorem qfrege_qparity_quadratic_lower_bound {n : Nat} (hn : 1 ≤ n)
    (π : QFregeProof (qparityPCNF n)) :
    n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize := by
  have hlb := qparity_formula_strategy_size_lb hn _ (extractFormulaStrategy_winning π)
  have hsz := extractFormulaStrategy_size_le π
  rw [qparity_prefix_length] at hsz
  omega

/-! ## Section 3: Quadratic Upper and Lower Bounds on `QParity` & Inhabitation Witnesses -/

/-- **Matching quadratic bounds for `QParity` in `Frege + ∀-red`:** for every `1 ≤ n`,

1. `qparityPCNF n` has a `Frege + ∀-red` refutation of size at most
   `qparityFregeConst * (n + 1) ^ 2`;
2. every `Frege + ∀-red` refutation `π` satisfies `n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize`;
3. every winning formula strategy has size at least `n ^ 2`, and a winning formula strategy of
   size at most `2 * n + 1 + 6 * (qparityFregeConst * (n + 1) ^ 2)` exists. -/
theorem qfrege_qparity_quadratic_upper_and_lower_bounds {n : Nat} (hn : 1 ≤ n) :
    (∃ π : QFregeProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2) ∧
    (∀ π : QFregeProof (qparityPCNF n), n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize) ∧
    (∀ S : FormulaUnivStrategy (qparityPCNF n), S.Winning → n ^ 2 ≤ S.size) ∧
    (∃ S : FormulaUnivStrategy (qparityPCNF n),
      S.Winning ∧ S.size ≤ 2 * n + 1 + 6 * (qparityFregeConst * (n + 1) ^ 2)) := by
  obtain ⟨π, hπ⟩ := qFrege_qparity_quadratic_refutation hn
  refine ⟨⟨π, hπ⟩, qfrege_qparity_quadratic_lower_bound hn,
    qparity_formula_strategy_size_lb hn,
    ⟨extractFormulaStrategy π, extractFormulaStrategy_winning π, ?_⟩⟩
  have hsz := extractFormulaStrategy_size_le π
  rw [qparity_prefix_length] at hsz
  have h6 := Nat.mul_le_mul_left 6 hπ
  exact Nat.le_trans hsz (Nat.add_le_add_left h6 _)

/-- The `QParity` family indexed from one input: `qparityFamily n = qparityPCNF (n + 1)`. -/
def qparityFamily (n : Nat) : PCNF :=
  qparityPCNF (n + 1)

/-- The `QParity` family has prefixes of linear length. -/
theorem qparityFamily_prefix_poly :
    ∃ (C₀ k₀ : Nat), ∀ n : Nat, (qparityFamily n).qprefix.length ≤ C₀ * (n + 2) ^ k₀ :=
  ⟨2, 1, fun n => by
    have h : (qparityFamily n).qprefix.length = 2 * (n + 1) + 1 := qparity_prefix_length (n + 1)
    rw [h, Nat.pow_one]; omega⟩

/-- **Inhabitation of the positive side:** the `QParity` family has polynomial-size
`Frege + ∀-red` refutations. -/
theorem qparityFamily_hasPolyQFrege : HasPolyQFrege qparityFamily :=
  ⟨qparityFregeConst, 2, fun n => by
    obtain ⟨π, hπ⟩ := qFrege_qparity_quadratic_refutation (n := n + 1) (Nat.succ_le_succ
      (Nat.zero_le n))
    have h2 : n + 1 + 1 = n + 2 := rfl
    rw [h2] at hπ
    exact ⟨π, hπ⟩⟩

/-- **Inhabitation of the strategy side:** by the exact polynomial equivalence, the `QParity`
family has polynomial-size formula strategies whose substituted matrices have polynomial-size
classical Frege refutations. -/
theorem qparityFamily_hasPolyFormulaStrategyAndFrege :
    HasPolyFormulaStrategyAndFrege qparityFamily :=
  (qfrege_poly_iff_formula_strategy_poly_and_frege_poly qparityFamily
    qparityFamily_prefix_poly).mp qparityFamily_hasPolyQFrege

/-- **Inhabitation of the dichotomy hypothesis (degenerate witness):** by soundness, a family
containing a true QBF has no `Frege + ∀-red` refutations at all, so `¬ HasPolyQFrege` holds for
it. Whether `¬ HasPolyQFrege Φ` holds for some family of *false* QBFs is open. -/
theorem not_hasPolyQFrege_of_true {Φ : Nat → PCNF} {n₀ : Nat}
    (h : evalPCNF (Φ n₀) = true) : ¬ HasPolyQFrege Φ := by
  rintro ⟨C, k, hQ⟩
  obtain ⟨π, _⟩ := hQ n₀
  have hfalse := qFrege_sound π
  rw [h] at hfalse
  cases hfalse

/-! ## Section 4: Grand Atlas -/

/-- **Higher QBF proof complexity atlas (`Frege + ∀-red` and `EF + ∀-red`).** One statement
collecting the line-based QBF Frege theory around the Beyersdorff–Bonacina–Chew–Pich
strategy-extraction characterization. Items marked *(upstream)* are proved in the imported
modules `PNP.QBFFregeStrategyCore`, `PNP.QBFFregeParitySeparation`,
`PNP.QBFFregeCircuitStrategy`, `PNP.QBFFregeReverseTransfer`, and `PNP.QBFFregeGenuineTransfer`
and are only re-collected here.

1. **Soundness:** `Frege + ∀-red` and `EF + ∀-red` refute only false QBFs *(upstream)*, and a
   winning formula strategy certifies falsity.
2. **Simulations:** `Q-Res ≤_p QU-Res` *(upstream)*, `QU-Res ≤_p Frege + ∀-red` and
   `AC⁰-Frege + ∀-red ≤_p Frege + ∀-red` (compositions of upstream simulations), and
   `Frege + ∀-red ≤_p EF + ∀-red` *(upstream)*.
3. **`QParity`:** quadratic-size `Frege + ∀-red` refutations, the quadratic lower bound
   `n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize`, the `n ^ 2` lower bound for winning formula strategies,
   and non-simulation of `Frege + ∀-red` by `AC⁰-Frege + ∀-red`, `QU-Res`, and `Q-Res`.
4. **Strategy extraction:** linear-size winning formula strategies from `Frege + ∀-red` with
   lower-bound lifting, and linear-size winning circuit strategies from `EF + ∀-red`
   *(upstream)*.
5. **Transfer:** formula strategy + classical Frege ⇒ `Frege + ∀-red` and back; circuit strategy
   + classical `EF` ⇒ `EF + ∀-red` and back *(upstream)*.
6. **Dichotomies:** the exact polynomial equivalence and lower-bound dichotomy for
   `Frege + ∀-red` (formula strategies versus classical Frege), and the polynomial equivalence
   for `EF + ∀-red` (circuit strategies versus classical `EF`) *(upstream)*.
7. **Inhabitation:** the `QParity` family satisfies both sides of the `Frege + ∀-red`
   equivalence, and `¬ HasPolyQFrege` holds for families containing a true QBF. -/
theorem higher_qbf_frege_dichotomy_grand_atlas :
    -- 1. Soundness
    ((∀ Φ, QFregeProof Φ → evalPCNF Φ = false) ∧
     (∀ Φ, QEFProof Φ → evalPCNF Φ = false) ∧
     (∀ (Φ : PCNF) (S : FormulaUnivStrategy Φ), S.Winning → evalPCNF Φ = false)) ∧
    -- 2. Simulations
    ((∀ {Φ : PCNF} (π : QResProof Φ), π.toQURes.size = π.size) ∧
     (∀ {Φ : PCNF} (π : QUResProof Φ),
        ∃ π' : QFregeProof Φ,
          π'.proofSize ≤ resToFregeBound π.size Φ.qprefix.length
            (qbfResMaxClauseLen π.steps)) ∧
     (∀ {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ),
        ∃ π' : QFregeProof Φ,
          π'.proofSize ≤
            2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73)) ∧
     (∀ {Φ : PCNF} (π : QFregeProof Φ), ∃ π' : QEFProof Φ, π'.proofSize = π.proofSize)) ∧
    -- 3. `QParity`
    ((∀ n, 1 ≤ n →
        ∃ π : QFregeProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2) ∧
     (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n), n ^ 2 ≤ 2 * n + 1 + 6 * π.proofSize) ∧
     (∀ n, 1 ≤ n → ∀ S : FormulaUnivStrategy (qparityPCNF n), S.Winning → n ^ 2 ≤ S.size) ∧
     (∀ d₀ C K : Nat,
        ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
            ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
              π'.symbolSize ≤ C * (π.proofSize + n + 2) ^ K)) ∧
     (∀ C K : Nat,
        ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
            ∃ π' : QUResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K)) ∧
     (∀ C K : Nat,
        ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
            ∃ π' : QResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K))) ∧
    -- 4. Strategy extraction
    ((∀ {Φ : PCNF} (π : QFregeProof Φ),
        (extractFormulaStrategy π).Winning ∧
        (extractFormulaStrategy π).size ≤ Φ.qprefix.length + 6 * π.proofSize) ∧
     (∀ {Φ : PCNF} {B : Nat},
        (∀ S : FormulaUnivStrategy Φ, S.Winning → B < S.size) →
        ∀ π : QFregeProof Φ, B < Φ.qprefix.length + 6 * π.proofSize) ∧
     (∀ {Φ : PCNF} (π : QEFProof Φ),
        (extractQEFCircuitStrategy π).Winning ∧
        (extractQEFCircuitStrategy π).size ≤ Φ.qprefix.length + 10 * π.proofSize + 2)) ∧
    -- 5. Transfer
    ((∀ {Φ : PCNF} (S : FormulaUnivStrategy Φ)
        (π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps Φ S) PForm.bot),
        ∃ π : QFregeProof Φ,
          π.proofSize ≤ 1000 * forwardSchemaConst *
            (Φ.qprefix.length + S.size + π_f.proofSize + 2) ^ 2) ∧
     (∀ {Φ : PCNF} (π : QFregeProof Φ),
        ∃ π_f : GenFregeDeriv stdPFormRules
            (formulaSubstHyps Φ (extractFormulaStrategy π)) PForm.bot,
          π_f.proofSize ≤ 100000 * reverseSchemaConst *
            (Φ.qprefix.length + π.proofSize + 2) ^ 3) ∧
     (∀ {Φ : PCNF} (S : CircuitUnivStrategy Φ)
        (π_ef : PEFDeriv (strategySubstHyps Φ S) PForm.bot),
        ∃ π : QEFProof Φ,
          π.proofSize ≤ 20000 * schemaMaxTree *
            (Φ.qprefix.length + S.size + π_ef.proofSize + 2) ^ 4) ∧
     (∀ {Φ : PCNF} (π : QEFProof Φ),
        ∃ π_ef : PEFDeriv (strategySubstHyps Φ (extractQEFCircuitStrategy π)) PForm.bot,
          π_ef.proofSize ≤ 20000 * transferSchemaConst *
            (Φ.qprefix.length + π.proofSize + 2) ^ 3)) ∧
    -- 6. Dichotomies
    ((∀ Φ : Nat → PCNF,
        (∃ C₀ k₀ : Nat, ∀ n : Nat, (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ k₀) →
        (HasPolyQFrege Φ ↔ HasPolyFormulaStrategyAndFrege Φ) ∧
        (¬ HasPolyQFrege Φ →
          ¬ HasPolyWinningFormulaStrategy Φ ∨
          ∃ (S : ∀ n : Nat, FormulaUnivStrategy (Φ n)),
            (∀ n : Nat, (S n).Winning) ∧
            (∀ n : Nat, ∀ ρ : Nat → Bool,
              ¬ (∀ h ∈ formulaSubstHyps (Φ n) (S n), h.eval ρ = true)) ∧
            (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) ∧
            ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
                ∃ π_f : GenFregeDeriv stdPFormRules (formulaSubstHyps (Φ n) (S n)) PForm.bot,
                  π_f.proofSize ≤ C₂ * (n + 2) ^ k₂))) ∧
     (∀ Φ : Nat → PCNF,
        (∃ C₀ k₀ : Nat, ∀ n : Nat,
          (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤
            C₀ * (n + 2) ^ k₀) →
        (HasPolyQEF Φ ↔ HasPolyCircuitStrategyAndEF Φ) ∧
        (¬ HasPolyQEF Φ ↔ ¬ HasPolyCircuitStrategyAndEF Φ))) ∧
    -- 7. Inhabitation
    (HasPolyQFrege qparityFamily ∧ HasPolyFormulaStrategyAndFrege qparityFamily ∧
     (∀ (Φ : Nat → PCNF) (n₀ : Nat), evalPCNF (Φ n₀) = true → ¬ HasPolyQFrege Φ)) := by
  refine ⟨⟨fun _ π => qFrege_sound π, fun _ π => qEF_sound π,
      fun _ S hS => S.evalPCNF_eq_false_of_winning hS⟩,
    ⟨fun π => qres_simulates_in_qures π, fun π => quRes_p_simulates_in_qFrege π,
      fun π => qAC0Frege_p_simulates_in_qFrege π, fun π => qFrege_p_simulates_in_qEF π⟩,
    ⟨fun _ hn => qFrege_qparity_quadratic_refutation hn,
      fun _ hn => qfrege_qparity_quadratic_lower_bound hn,
      fun _ hn => qparity_formula_strategy_size_lb hn,
      qac0Frege_cannot_p_simulate_qFrege, quRes_cannot_p_simulate_qFrege,
      qRes_cannot_p_simulate_qFrege⟩,
    ⟨fun π => qFrege_extracts_formula_strategy π,
      fun hlb π => qfrege_lower_bound_of_formula_strategy_lower_bound hlb π,
      fun π => ⟨(qEF_extracts_circuit_strategy π).1, (qEF_extracts_circuit_strategy π).2.1⟩⟩,
    ⟨fun S π_f => qfrege_from_formula_strategy_and_frege S π_f,
      fun π => qfrege_to_formula_strategy_fregeDeriv π,
      fun S π_ef => qef_from_circuit_strategy_and_ef S π_ef,
      fun π => qef_to_strategy_pefDeriv π⟩,
    ⟨fun Φ hpoly => ⟨qfrege_poly_iff_formula_strategy_poly_and_frege_poly Φ hpoly,
        (qfrege_superpoly_iff_frege_hard_or_strategy_not_in_formulaPoly Φ hpoly).2.2⟩,
      fun Φ hpoly => ⟨qef_poly_iff_strategy_poly_and_ef_poly Φ hpoly,
        (qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly Φ hpoly).1⟩⟩,
    ⟨qparityFamily_hasPolyQFrege, qparityFamily_hasPolyFormulaStrategyAndFrege,
      fun _ _ h => not_hasPolyQFrege_of_true h⟩⟩

end PNP.HigherQBFProofComplexityAtlas
