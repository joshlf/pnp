/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GroebnerMonomialOrderCore

/-!
# Clegg–Edmonds–Impagliazzo Degree-Bounded Gröbner Basis Proof-Search Algorithm (`PC_F` / `PCR_F`)

This module formalizes the Clegg–Edmonds–Impagliazzo (*STOC '96*) degree-`d` truncated Gröbner
basis proof-search algorithm over an arbitrary field `[Field F] [DecidableEq F]`, maintaining an
explicit Polynomial Calculus (`PC_F`) derivation certificate for every basis element:

1. **Degree-Bounded `PC_F` Step Builders (`emitMulMono`, `emitHeadNormalForm`, `emitSPoly`):**
   - Constructively compile monomial multiplication (`algCore_monoVars`), head reduction
     (`headNormalForm`), and Buchberger S-polynomials (`sPoly`) into explicit `PCStep F n`
     sequences whose every intermediate line has `polyDeg ≤ d`.
2. **Truncated Basis State & Saturation (`CEIState`, `ceiSeedAxioms`, `ceiRunRound`, `ceiSaturate`):**
   - Seeds Boolean axioms `X i ^ 2 - X i` whenever `2 ≤ d` and all input axioms of degree `≤ d`.
   - Maintains a reduced multilinear-leading-monomial basis `mlEntries` with strict leading-monomial
     uniqueness, guaranteeing `mlEntries.length ≤ mlMonoCount n d = ∑_{i ≤ d} C(n, i) ≤ (n + 1) ^ d`.
   - Iterates S-polynomial saturation rounds up to fuel `mlMonoCount n d + 1`, reaching a guaranteed
     degree-`d` S-polynomial closed fixed point (`IsDegSPolyClosed d stFinal.fullPolys`).
3. **Exact CEI Soundness, Completeness, & Complexity Theorems:**
   - **Soundness (`ceiGroebnerSearch_sound`):** If `ceiGroebnerSearch axioms d = some π`, then `π`
     is a valid `PCProof F axioms` with `π.deg ≤ d` (certifying `cnf.Unsatisfiable` for CNF and
     `PCR` encodings).
   - **Completeness (`ceiGroebnerSearch_complete`):** If `axioms` admits ANY `PCProof F axioms` of
     degree `≤ d`, then `ceiGroebnerSearch axioms d` is guaranteed to return `some π` with
     `π.deg ≤ d`.
   - **Explicit Complexity Bounds (`ceiGroebnerSearch_complexity_bounds`):** Proves basis size
     `≤ mlMonoCount n d ≤ (n + 1) ^ d`, explicit polynomial step count in `|axioms|` and
     `(n + 1) ^ d`, and explicit output proof monomial size `π.size ≤ poly(|axioms|, (n + 1) ^ d)`,
     giving degree-bounded `n ^ {O(d)}` automatability for both `PC_F` and `PCR_F`.

## References

- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *Using the Groebner Basis
  Algorithm to Find Proofs of Unsatisfiability*, *STOC '96*, pp. 174–183.
- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear Gaps
  Between Degrees for the Polynomial Calculus Modulo Distinct Primes*, *J. Comput. System Sci.*
  62(2):267–289.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CEIDegreeBoundedGroebnerAlg

open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.PigeonholeTreeResolution (CNF Clause Lit)
open scoped MonomialOrder

local instance instWFLeadOrdAlg (n : Nat) : WellFoundedRelation (WithBot (grLex n).syn) where
  rel := (· < ·)
  wf := leadOrd_wellFounded n

section PCLinesHelpers

/-- Total length of `pcLines axioms steps` equals `steps.length`. -/
theorem pcLines_length {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (steps : List (PCStep F n)) :
    (pcLines axioms steps).length = steps.length := by
  simpa [pcLines] using pcLinesAux_length_eq axioms [] steps

/-- Appending extra steps preserves all lines at earlier indices. -/
theorem pcLines_append_getD_lt {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (steps extra : List (PCStep F n))
    {idx : Nat} (hidx : idx < steps.length) :
    (pcLines axioms (steps ++ extra)).getD idx 0 = (pcLines axioms steps).getD idx 0 := by
  dsimp only [pcLines]
  rw [pcLinesAux_append]
  have hlen : idx < (pcLinesAux axioms [] steps).length := by
    rw [pcLinesAux_length_eq]; simpa using hidx
  exact pcLinesAux_getD_lt axioms (pcLinesAux axioms [] steps) extra idx hlen

/-- Appending a single step `s` appends `pcEvalStep axioms (pcLines axioms steps) s`. -/
theorem pcLines_append_singleton {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (steps : List (PCStep F n)) (s : PCStep F n) :
    pcLines axioms (steps ++ [s]) =
      pcLines axioms steps ++ [pcEvalStep axioms (pcLines axioms steps) s] := by
  dsimp only [pcLines]
  rw [pcLinesAux_append]
  rfl

/-- Looking up index `steps.length` after appending `[s]` yields `pcEvalStep ... s`. -/
theorem pcLines_append_singleton_getD {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (steps : List (PCStep F n)) (s : PCStep F n) :
    (pcLines axioms (steps ++ [s])).getD steps.length 0 =
      pcEvalStep axioms (pcLines axioms steps) s := by
  rw [pcLines_append_singleton]
  have hlen : (pcLines axioms steps).length = steps.length := pcLines_length axioms steps
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
  rfl

/-- `getLast?` of `pcLines axioms (steps ++ [s])` is `some (pcEvalStep axioms (pcLines axioms steps) s)`. -/
theorem pcLines_append_singleton_getLast? {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (steps : List (PCStep F n)) (s : PCStep F n) :
    (pcLines axioms (steps ++ [s])).getLast? =
      some (pcEvalStep axioms (pcLines axioms steps) s) := by
  rw [pcLines_append_singleton, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

/-- Every line of `pcLines axioms steps` has `polyDeg ≤ d` iff the `foldl max 0` degree is `≤ d`. -/
theorem pcLines_deg_le_iff {F : Type} [Field F] {n : Nat}
    (lines : List (MvPolynomial (Fin n) F)) (d : Nat) :
    (lines.map polyDeg).foldl max 0 ≤ d ↔ ∀ p ∈ lines, polyDeg p ≤ d := by
  suffices hgen : ∀ (xs : List (MvPolynomial (Fin n) F)) (init : Nat),
      (xs.map polyDeg).foldl max init ≤ d ↔ init ≤ d ∧ ∀ p ∈ xs, polyDeg p ≤ d by
    have h0 := hgen lines 0
    simpa only [Nat.zero_le, true_and] using h0
  intro xs
  induction xs with
  | nil =>
      intro init
      simp
  | cons a rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, ih (max init (polyDeg a)), Nat.max_le]
      constructor
      · rintro ⟨⟨hi, ha⟩, hrest⟩
        refine ⟨hi, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ha
        · exact hrest p htl
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall a List.mem_cons_self⟩, fun p hp => hall p (List.mem_cons_of_mem a hp)⟩

/-- Every line in a `PCProof` of degree `≤ d` has `polyDeg ≤ d`. -/
theorem mem_pcLines_polyDeg_le {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {π : PCProof F axioms} {d : Nat}
    (hdeg : π.deg ≤ d) {p : MvPolynomial (Fin n) F} (hp : p ∈ pcLines axioms π.steps) :
    polyDeg p ≤ d :=
  (pcLines_deg_le_iff (pcLines axioms π.steps) d).mp hdeg p hp

/-- Any polynomial of degree `≤ d` in `n` variables has monomial support size at most `(n + 1) ^ d`. -/
theorem polySize_le_pow_of_polyDeg_le {F : Type} [Field F] {n d : Nat}
    {p : MvPolynomial (Fin n) F} (hp : polyDeg p ≤ d) :
    polySize p ≤ (n + 1) ^ d := by
  dsimp only [polySize]
  have hsub : p.support ⊆ monosLe n d := by
    intro μ hμ
    exact mem_monosLe_iff.mpr (le_trans (monoDeg_le_polyDeg_of_mem_support hμ) hp)
  exact le_trans (Finset.card_le_card hsub) (card_monosLe_le n d)

/-- Monomial size of a degree-`≤ d` `PCProof` is bounded by `π.steps.length * (n + 1) ^ d + 1`. -/
theorem pcProof_size_le_of_deg_le {F : Type} [Field F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} (π : PCProof F axioms) (hdeg : π.deg ≤ d) :
    π.size ≤ π.steps.length * (n + 1) ^ d + 1 := by
  dsimp only [PCProof.size]
  suffices hsum : ((pcLines axioms π.steps).map polySize).sum ≤ π.steps.length * (n + 1) ^ d by
    omega
  have hgen : ∀ (ls : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ ls, polyDeg p ≤ d) → (ls.map polySize).sum ≤ ls.length * (n + 1) ^ d := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons p rest ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hp := polySize_le_pow_of_polyDeg_le (hall p List.mem_cons_self)
        have hr := ih fun q hq => hall q (List.mem_cons_of_mem p hq)
        omega
  have h1 := hgen (pcLines axioms π.steps) (fun p hp => mem_pcLines_polyDeg_le hdeg hp)
  rwa [pcLines_length] at h1

/-- Predicate stating that every line currently derived by `steps` has degree at most `d`. -/
def StepsDegLe {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) (steps : List (PCStep F n)) : Prop :=
  ∀ p ∈ pcLines axioms steps, polyDeg p ≤ d

/-- `StepsDegLe` holds for the empty step list. -/
theorem stepsDegLe_nil {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) :
    StepsDegLe axioms d [] := by
  intro p hp
  cases hp

/-- Appending a single step whose evaluated polynomial has degree `≤ d` preserves `StepsDegLe`. -/
theorem stepsDegLe_append_singleton {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {d : Nat} {steps : List (PCStep F n)}
    (hs : StepsDegLe axioms d steps) (s : PCStep F n)
    (hd : polyDeg (pcEvalStep axioms (pcLines axioms steps) s) ≤ d) :
    StepsDegLe axioms d (steps ++ [s]) := by
  intro p hp
  rw [pcLines_append_singleton] at hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact hs p hp1
  · rw [List.mem_singleton] at hp2
    subst hp2
    exact hd

/-- Emit a sequence of `PCStep.mulVar` steps multiplying the line at `curIdx` by the variables in
`vs`, returning `(newSteps, outIdx)`. -/
def emitMulVars {F : Type} {n : Nat} (steps : List (PCStep F n)) (curIdx : Nat) :
    List (Fin n) → List (PCStep F n) × Nat
  | [] => (steps, curIdx)
  | v :: vs =>
      let nextIdx := steps.length
      emitMulVars (steps ++ [.mulVar curIdx v]) nextIdx vs

/-- Specification of `emitMulVars`: appends `vs.length` steps, computes `(vs.map X).prod * p`,
preserves all earlier lines, and keeps every intermediate line of degree `≤ d` whenever the final
product has degree `≤ d`. -/
theorem emitMulVars_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat)
    (steps : List (PCStep F n)) (curIdx : Nat) (vs : List (Fin n))
    (p : MvPolynomial (Fin n) F)
    (hs : StepsDegLe axioms d steps)
    (hidx : curIdx < steps.length)
    (hp : (pcLines axioms steps).getD curIdx 0 = p)
    (hprodDeg : polyDeg ((vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p) ≤ d) :
    let res := emitMulVars steps curIdx vs
    res.1.length = steps.length + vs.length ∧
    (∃ extra : List (PCStep F n), res.1 = steps ++ extra) ∧
    StepsDegLe axioms d res.1 ∧
    res.2 < res.1.length ∧
    (pcLines axioms res.1).getD res.2 0 = (vs.map MvPolynomial.X).prod * p := by
  induction vs generalizing steps curIdx p with
  | nil =>
      refine ⟨by simp [emitMulVars], ⟨[], by simp [emitMulVars]⟩, hs, hidx, ?_⟩
      simpa [emitMulVars] using hp
  | cons v vs ih =>
      dsimp only [emitMulVars]
      let steps1 := steps ++ [.mulVar curIdx v]
      let p1 := MvPolynomial.X v * p
      have hp1_eval : pcEvalStep axioms (pcLines axioms steps) (.mulVar curIdx v) = p1 := by
        dsimp only [pcEvalStep, p1]
        rw [hp]
      have hprod_eq : (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod * p1 =
          ((v :: vs).map MvPolynomial.X).prod * p := by
        simp only [p1, List.map_cons, List.prod_cons]
        ring
      have hp1_deg : polyDeg p1 ≤ d := by
        by_cases hp0 : p = 0
        · subst hp0; simp [p1, polyDeg]
        · have hX_ne : ∀ u : Fin n, (MvPolynomial.X u : MvPolynomial (Fin n) F) ≠ 0 := fun u => by
            rw [← LC_ne_zero_iff, LC_X]; exact one_ne_zero
          have hvs_ne : ∀ l : List (Fin n),
              (l.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod ≠ 0 := by
            intro l
            induction l with
            | nil => simp
            | cons u us ihu =>
                simp only [List.map_cons, List.prod_cons]
                exact mul_ne_zero (hX_ne u) ihu
          have hp1_ne : p1 ≠ 0 := mul_ne_zero (hX_ne v) hp0
          rw [← hprod_eq, polyDeg_mul_of_ne_zero (hvs_ne vs) hp1_ne] at hprodDeg
          omega
      have hs1 : StepsDegLe axioms d steps1 :=
        stepsDegLe_append_singleton hs (.mulVar curIdx v) (by rw [hp1_eval]; exact hp1_deg)
      have hidx1 : steps.length < steps1.length := by
        simp [steps1]
      have hp1_getD : (pcLines axioms steps1).getD steps.length 0 = p1 := by
        rw [pcLines_append_singleton_getD, hp1_eval]
      obtain ⟨hlen, ⟨extra, hextra⟩, hs_out, hidx_out, hval_out⟩ :=
        ih steps1 steps.length p1 hs1 hidx1 hp1_getD (by rw [hprod_eq]; exact hprodDeg)
      refine ⟨?_, ⟨.mulVar curIdx v :: extra, ?_⟩, hs_out, hidx_out, ?_⟩
      · have hlen1 : steps1.length = steps.length + 1 := by simp [steps1]
        rw [hlen, hlen1, List.length_cons]
        omega
      · rw [hextra]; simp [steps1, List.append_assoc]
      · rw [hval_out, hprod_eq]

/-- Emit `monoDeg μ` `mulVar` steps multiplying the line at `curIdx` by `MvPolynomial.monomial μ 1`. -/
noncomputable def emitMulMono {F : Type} {n : Nat} (steps : List (PCStep F n)) (curIdx : Nat)
    (μ : Fin n →₀ Nat) : List (PCStep F n) × Nat :=
  emitMulVars steps curIdx (algCore_monoVars μ)

/-- Specification of `emitMulMono`: appends `monoDeg μ` steps, computes `monomial μ 1 * p`, and
preserves `StepsDegLe axioms d`. -/
theorem emitMulMono_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat)
    (steps : List (PCStep F n)) (curIdx : Nat) (μ : Fin n →₀ Nat)
    (p : MvPolynomial (Fin n) F)
    (hs : StepsDegLe axioms d steps)
    (hidx : curIdx < steps.length)
    (hp : (pcLines axioms steps).getD curIdx 0 = p)
    (hprodDeg : polyDeg (MvPolynomial.monomial μ (1 : F) * p) ≤ d) :
    let res := emitMulMono steps curIdx μ
    res.1.length = steps.length + monoDeg μ ∧
    (∃ extra : List (PCStep F n), res.1 = steps ++ extra) ∧
    StepsDegLe axioms d res.1 ∧
    res.2 < res.1.length ∧
    (pcLines axioms res.1).getD res.2 0 = MvPolynomial.monomial μ (1 : F) * p := by
  have hmono := algCore_mono_eq_vars_prod (R := F) μ
  have hlen : (algCore_monoVars μ).length = monoDeg μ := algCore_monoVars_length μ
  have hres := emitMulVars_spec axioms d steps curIdx (algCore_monoVars μ) p hs hidx hp
    (by rw [← hmono]; exact hprodDeg)
  simpa only [emitMulMono, hlen, ← hmono] using hres

end PCLinesHelpers

section CEIStateAndReduction

/-- A basis element together with the line index at which it was derived in the `PC_F` proof. -/
structure CEIEntry (F : Type) [Field F] (n : Nat) where
  poly : MvPolynomial (Fin n) F
  lineIdx : Nat

/-- Constructive state of the CEI degree-`d` truncated Gröbner basis search:
- `steps`: accumulated degree-`≤ d` `PC_F` derivation steps,
- `boolEntries`: the `n` Boolean axioms `X i ^ 2 - X i` (populated when `2 ≤ d`),
- `mlEntries`: reduced multilinear-leading-monomial basis elements with distinct leading monomials,
- `opCount`: total elementary reduction/S-polynomial operations performed. -/
structure CEIState (F : Type) [Field F] (n : Nat) where
  steps : List (PCStep F n)
  boolEntries : List (CEIEntry F n)
  mlEntries : List (CEIEntry F n)
  opCount : Nat

/-- Combined basis entries (`boolEntries ++ mlEntries`). -/
def CEIState.fullEntries {F : Type} [Field F] {n : Nat}
    (st : CEIState F n) : List (CEIEntry F n) :=
  st.boolEntries ++ st.mlEntries

/-- Combined basis polynomials (`fullEntries.map CEIEntry.poly`). -/
def CEIState.fullPolys {F : Type} [Field F] {n : Nat}
    (st : CEIState F n) : List (MvPolynomial (Fin n) F) :=
  st.fullEntries.map CEIEntry.poly

/-- Multilinear basis polynomials (`mlEntries.map CEIEntry.poly`). -/
def CEIState.mlPolys {F : Type} [Field F] {n : Nat}
    (st : CEIState F n) : List (MvPolynomial (Fin n) F) :=
  st.mlEntries.map CEIEntry.poly

/-- Core soundness and uniqueness invariant of `CEIState` at degree bound `d`. -/
def CEIValid {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) (st : CEIState F n) : Prop :=
  StepsDegLe axioms d st.steps ∧
  (∀ e ∈ st.fullEntries,
    e.lineIdx < st.steps.length ∧
    (pcLines axioms st.steps).getD e.lineIdx 0 = e.poly ∧
    e.poly ≠ 0 ∧
    polyDeg e.poly ≤ d) ∧
  (if 2 ≤ d then
    st.boolEntries.map CEIEntry.poly =
      (List.finRange n).map (fun i : Fin n => MvPolynomial.X i ^ 2 - MvPolynomial.X i)
   else
    st.boolEntries = []) ∧
  (∀ e ∈ st.mlEntries, IsMultilinearMono (LM e.poly) ∧ monoDeg (LM e.poly) ≤ d) ∧
  (st.mlEntries.map fun e => LM e.poly).Nodup

/-- Every valid `CEIState` has at most `mlMonoCount n d = ∑_{i ≤ d} C(n, i) ≤ (n + 1) ^ d`
multilinear basis elements. -/
theorem ceiValid_mlEntries_length_le {F : Type} [Field F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) :
    st.mlEntries.length ≤ mlMonoCount n d ∧ st.mlEntries.length ≤ (n + 1) ^ d := by
  obtain ⟨_, _, _, hml, hnd⟩ := hv
  have hsub : (st.mlEntries.map fun e => LM e.poly).toFinset ⊆ mlMonosLe n d := by
    intro μ hμ
    rw [List.mem_toFinset, List.mem_map] at hμ
    rcases hμ with ⟨e, he, rfl⟩
    exact mem_mlMonosLe_iff.mpr (hml e he)
  have hcard : st.mlEntries.length ≤ mlMonoCount n d := by
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, card_mlMonosLe_eq] at h1
    exact h1
  exact ⟨hcard, le_trans hcard (mlMonoCount_le_pow n d)⟩

/-- Every valid `CEIState` has `boolEntries.length ≤ n` and
`fullEntries.length ≤ n + mlMonoCount n d`. -/
theorem ceiValid_fullEntries_length_le {F : Type} [Field F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) :
    st.boolEntries.length ≤ n ∧ st.fullEntries.length ≤ n + mlMonoCount n d := by
  have hbool : st.boolEntries.length ≤ n := by
    have hb := hv.2.2.1
    split_ifs at hb
    · have hlen := congrArg List.length hb
      simp only [List.length_map, List.length_finRange] at hlen
      omega
    · rw [hb]; simp
  have hml := (ceiValid_mlEntries_length_le hv).1
  refine ⟨hbool, ?_⟩
  dsimp only [CEIState.fullEntries]
  rw [List.length_append]
  omega

/-- Preserving `CEIValid` when appending extra degree-`≤ d` `PC_F` steps without changing entries. -/
theorem ceiValid_append_steps {F : Type} [Field F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) (extra : List (PCStep F n)) (ops' : Nat)
    (hs' : StepsDegLe axioms d (st.steps ++ extra)) :
    CEIValid axioms d { st with steps := st.steps ++ extra, opCount := ops' } := by
  obtain ⟨_, hent, hbool, hml, hnd⟩ := hv
  refine ⟨hs', fun e he => ?_, hbool, hml, hnd⟩
  obtain ⟨hidx, hval, hnz, hdeg⟩ := hent e he
  refine ⟨by rw [List.length_append]; omega, ?_, hnz, hdeg⟩
  rw [pcLines_append_getD_lt axioms st.steps extra hidx, hval]

/-- Find the first basis entry whose nonzero polynomial has leading monomial dividing `μ`. -/
noncomputable def findEntryReducer {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (entries : List (CEIEntry F n)) (μ : Fin n →₀ Nat) : Option (CEIEntry F n) :=
  open Classical in entries.find? fun e => decide (e.poly ≠ 0 ∧ monoDivides (LM e.poly) μ)

/-- `findEntryReducer` agrees with `findReducer` on the underlying polynomial list. -/
theorem findEntryReducer_map_poly {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (entries : List (CEIEntry F n)) (μ : Fin n →₀ Nat) :
    (findEntryReducer entries μ).map CEIEntry.poly =
      findReducer (entries.map CEIEntry.poly) μ := by
  classical
  dsimp only [findEntryReducer, findReducer]
  induction entries with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.find?_cons]
      by_cases h : e.poly ≠ 0 ∧ monoDivides (LM e.poly) μ
      · simp [h]
      · simp [h, ih]

/-- Specification of `findEntryReducer`: `some e` gives `e ∈ entries`, `e.poly ≠ 0`, and
`LM e.poly ≤ μ`. -/
theorem findEntryReducer_some_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {entries : List (CEIEntry F n)} {μ : Fin n →₀ Nat} {e : CEIEntry F n}
    (h : findEntryReducer entries μ = some e) :
    e ∈ entries ∧ e.poly ≠ 0 ∧ monoDivides (LM e.poly) μ := by
  classical
  dsimp only [findEntryReducer] at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

/-- One certificate-producing head-reduction step of `f` (at line `idxF`) modulo `entries`:
returns `some (newSteps, f', idxF')` when a reducer applies, or `none` when head-irreducible. -/
noncomputable def emitReduceHeadStep {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (entries : List (CEIEntry F n)) (steps : List (PCStep F n))
    (f : MvPolynomial (Fin n) F) (idxF : Nat) :
    Option (List (PCStep F n) × MvPolynomial (Fin n) F × Nat) :=
  open Classical in
  if f = 0 then none
  else
    match findEntryReducer entries (LM f) with
    | none => none
    | some e =>
        let μ := LM f - LM e.poly
        let c := LC f / LC e.poly
        let mulRes := emitMulMono steps e.lineIdx μ
        let idxOut := mulRes.1.length
        let stepsOut := mulRes.1 ++ [.lincomb 1 idxF (-c) mulRes.2]
        let f' := f - MvPolynomial.monomial μ c * e.poly
        some (stepsOut, f', idxOut)

/-- `emitReduceHeadStep` matches `reduceHeadStep (entries.map CEIEntry.poly) f` exactly on the
resulting polynomial. -/
theorem emitReduceHeadStep_poly_eq {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (entries : List (CEIEntry F n)) (steps : List (PCStep F n))
    (f : MvPolynomial (Fin n) F) (idxF : Nat) :
    (emitReduceHeadStep entries steps f idxF).map (fun r => r.2.1) =
      reduceHeadStep (entries.map CEIEntry.poly) f := by
  classical
  dsimp only [emitReduceHeadStep, reduceHeadStep]
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, ↓reduceIte]
    have hfr := findEntryReducer_map_poly entries (LM f)
    cases h : findEntryReducer entries (LM f) with
    | none =>
        rw [h] at hfr
        simp only [Option.map_none] at hfr
        rw [← hfr]
        rfl
    | some e =>
        rw [h] at hfr
        simp only [Option.map_some] at hfr
        rw [← hfr]
        rfl

/-- `emitReduceHeadStep` strictly decreases `leadOrd`, appends at most `d + 1` steps, preserves
`StepsDegLe axioms d`, and derives `f'` at `idxOut`. -/
theorem emitReduceHeadStep_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (entries : List (CEIEntry F n)) (steps : List (PCStep F n))
    (f : MvPolynomial (Fin n) F) (idxF : Nat)
    {stepsOut : List (PCStep F n)} {f' : MvPolynomial (Fin n) F} {idxOut : Nat}
    (hstep : emitReduceHeadStep entries steps f idxF = some (stepsOut, f', idxOut))
    (hs : StepsDegLe axioms d steps)
    (hent : ∀ e ∈ entries,
      e.lineIdx < steps.length ∧ (pcLines axioms steps).getD e.lineIdx 0 = e.poly ∧
        e.poly ≠ 0 ∧ polyDeg e.poly ≤ d)
    (hidxF : idxF < steps.length)
    (hfVal : (pcLines axioms steps).getD idxF 0 = f)
    (hfDeg : polyDeg f ≤ d) :
    reduceHeadStep (entries.map CEIEntry.poly) f = some f' ∧
    leadOrd f' < leadOrd f ∧
    stepsOut.length ≤ steps.length + (d + 1) ∧
    (∃ extra : List (PCStep F n), stepsOut = steps ++ extra) ∧
    StepsDegLe axioms d stepsOut ∧
    idxOut < stepsOut.length ∧
    (pcLines axioms stepsOut).getD idxOut 0 = f' ∧
    polyDeg f' ≤ d := by
  classical
  have hred : reduceHeadStep (entries.map CEIEntry.poly) f = some f' := by
    have h := emitReduceHeadStep_poly_eq entries steps f idxF
    rw [hstep] at h
    exact h.symm
  have hlt : leadOrd f' < leadOrd f := reduceHeadStep_leadOrd_lt hred
  have hf'Deg : polyDeg f' ≤ d := le_trans (reduceHeadStep_polyDeg_le hred) hfDeg
  dsimp only [emitReduceHeadStep] at hstep
  by_cases hf : f = 0
  · simp [hf] at hstep
  · simp only [hf, ↓reduceIte] at hstep
    cases hfr : findEntryReducer entries (LM f) with
    | none => rw [hfr] at hstep; cases hstep
    | some e =>
        rw [hfr] at hstep
        injection hstep with hpair
        have h1 : stepsOut = (emitMulMono steps e.lineIdx (LM f - LM e.poly)).1 ++
            [.lincomb 1 idxF (-(LC f / LC e.poly))
              (emitMulMono steps e.lineIdx (LM f - LM e.poly)).2] :=
          (Prod.mk.inj hpair).1.symm
        have h2 : f' = f - MvPolynomial.monomial (LM f - LM e.poly) (LC f / LC e.poly) * e.poly :=
          (Prod.mk.inj (Prod.mk.inj hpair).2).1.symm
        have h3 : idxOut = (emitMulMono steps e.lineIdx (LM f - LM e.poly)).1.length :=
          (Prod.mk.inj (Prod.mk.inj hpair).2).2.symm
        obtain ⟨he_mem, he_nz, hdiv⟩ := findEntryReducer_some_spec hfr
        obtain ⟨he_idx, he_val, _, _⟩ := hent e he_mem
        have hμ_deg : monoDeg (LM f - LM e.poly) ≤ d := by
          have hle : LM f - LM e.poly ≤ LM f := tsub_le_self
          have hd1 := monoDeg_le_of_le hle
          rw [monoDeg_LM_eq_polyDeg] at hd1
          omega
        have hprod_deg : polyDeg (MvPolynomial.monomial (LM f - LM e.poly) (1 : F) * e.poly) ≤ d := by
          have hm_ne : MvPolynomial.monomial (LM f - LM e.poly) (1 : F) ≠ 0 := by
            intro h0
            have := congrArg (fun p => p.coeff (LM f - LM e.poly)) h0
            simp [MvPolynomial.coeff_monomial] at this
          rw [← monoDeg_LM_eq_polyDeg, LM_mul hm_ne he_nz, LM_monomial _ one_ne_zero,
            monoDivides_tsub_add hdiv, monoDeg_LM_eq_polyDeg]
          exact hfDeg
        obtain ⟨hm_len, ⟨extra1, hextra1⟩, hs1, hm_idx, hm_val⟩ :=
          emitMulMono_spec axioms d steps e.lineIdx (LM f - LM e.poly) e.poly hs he_idx he_val
            hprod_deg
        have hidxF_getD : (pcLines axioms (emitMulMono steps e.lineIdx (LM f - LM e.poly)).1).getD
            idxF 0 = f := by
          rw [hextra1, pcLines_append_getD_lt axioms steps extra1 hidxF, hfVal]
        have heval_lc : pcEvalStep axioms
            (pcLines axioms (emitMulMono steps e.lineIdx (LM f - LM e.poly)).1)
            (.lincomb 1 idxF (-(LC f / LC e.poly))
              (emitMulMono steps e.lineIdx (LM f - LM e.poly)).2) = f' := by
          dsimp only [pcEvalStep]
          rw [hidxF_getD, hm_val, one_smul, h2, neg_smul, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
            MvPolynomial.C_mul_monomial, mul_one, sub_eq_add_neg]
        refine ⟨hred, hlt, ?_, ?_, ?_, ?_, ?_, hf'Deg⟩
        · rw [h1, List.length_append, List.length_singleton, hm_len]
          omega
        · refine ⟨extra1 ++ [.lincomb 1 idxF (-(LC f / LC e.poly))
              (emitMulMono steps e.lineIdx (LM f - LM e.poly)).2], ?_⟩
          rw [h1, hextra1, List.append_assoc]
        · rw [h1]
          exact stepsDegLe_append_singleton hs1 _ (by rw [heval_lc]; exact hf'Deg)
        · rw [h1, h3, List.length_append, List.length_singleton]
          omega
        · rw [h1, h3, pcLines_append_singleton_getD, heval_lc]

/-- Certificate-producing head normal form: reduces `f` (at line `idxF`) modulo `entries`,
emitting valid degree-`≤ d` `PC_F` steps and returning `(stepsOut, r, idxR, ops)`. -/
noncomputable def emitHeadNormalForm {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (entries : List (CEIEntry F n)) (steps : List (PCStep F n))
    (f : MvPolynomial (Fin n) F) (idxF : Nat) :
    List (PCStep F n) × MvPolynomial (Fin n) F × Nat × Nat :=
  match _h : emitReduceHeadStep entries steps f idxF with
  | none => (steps, f, idxF, 0)
  | some (steps1, f1, idx1) =>
      let res := emitHeadNormalForm entries steps1 f1 idx1
      (res.1, res.2.1, res.2.2.1, 1 + res.2.2.2)
termination_by leadOrd f
decreasing_by
  have hpoly := emitReduceHeadStep_poly_eq entries steps f idxF
  rw [_h] at hpoly
  exact reduceHeadStep_leadOrd_lt hpoly.symm

/-- Full specification of `emitHeadNormalForm`: outputs `headNormalForm (entries.map poly) f`,
derives it at `idxR`, preserves `StepsDegLe axioms d`, executes `headNormalFormSteps` iterations,
and appends at most `headNormalFormSteps * (d + 1) ≤ (n + 1) ^ d * (d + 1)` `PC_F` steps. -/
theorem emitHeadNormalForm_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (entries : List (CEIEntry F n)) (steps : List (PCStep F n))
    (f : MvPolynomial (Fin n) F) (idxF : Nat)
    (hs : StepsDegLe axioms d steps)
    (hent : ∀ e ∈ entries,
      e.lineIdx < steps.length ∧ (pcLines axioms steps).getD e.lineIdx 0 = e.poly ∧
        e.poly ≠ 0 ∧ polyDeg e.poly ≤ d)
    (hidxF : idxF < steps.length)
    (hfVal : (pcLines axioms steps).getD idxF 0 = f)
    (hfDeg : polyDeg f ≤ d) :
    let res := emitHeadNormalForm entries steps f idxF
    res.2.1 = headNormalForm (entries.map CEIEntry.poly) f ∧
    res.2.2.2 = headNormalFormSteps (entries.map CEIEntry.poly) f ∧
    res.1.length ≤ steps.length + headNormalFormSteps (entries.map CEIEntry.poly) f * (d + 1) ∧
    (∃ extra : List (PCStep F n), res.1 = steps ++ extra) ∧
    StepsDegLe axioms d res.1 ∧
    res.2.2.1 < res.1.length ∧
    (pcLines axioms res.1).getD res.2.2.1 0 = res.2.1 ∧
    polyDeg res.2.1 ≤ d := by
  induction f using (InvImage.wf (leadOrd (F := F) (n := n)) (leadOrd_wellFounded n)).induction
    generalizing steps idxF with
  | h f ih =>
      rw [emitHeadNormalForm]
      split
      · rename_i hnone
        have hred_none : reduceHeadStep (entries.map CEIEntry.poly) f = none := by
          have h := emitReduceHeadStep_poly_eq entries steps f idxF
          rw [hnone] at h
          exact h.symm
        have hnf_eq : headNormalForm (entries.map CEIEntry.poly) f = f := by
          rw [headNormalForm]
          split
          · rfl
          · rename_i f' hf'; rw [hred_none] at hf'; cases hf'
        have hst_eq : headNormalFormSteps (entries.map CEIEntry.poly) f = 0 := by
          rw [headNormalFormSteps]
          split
          · rfl
          · rename_i f' hf'; rw [hred_none] at hf'; cases hf'
        refine ⟨hnf_eq.symm, hst_eq.symm, by dsimp; omega, ⟨[], by simp⟩, hs, hidxF, hfVal, hfDeg⟩
      · rename_i steps1 f1 idx1 hstep
        obtain ⟨hred, hlt, hlen1, ⟨extra1, hextra1⟩, hs1, hidx1, hf1Val, hf1Deg⟩ :=
          emitReduceHeadStep_spec axioms entries steps f idxF hstep hs hent hidxF hfVal hfDeg
        have hent1 : ∀ e ∈ entries,
            e.lineIdx < steps1.length ∧ (pcLines axioms steps1).getD e.lineIdx 0 = e.poly ∧
              e.poly ≠ 0 ∧ polyDeg e.poly ≤ d := by
          intro e he
          obtain ⟨ei, ev, enz, ed⟩ := hent e he
          refine ⟨by rw [hextra1, List.length_append]; omega, ?_, enz, ed⟩
          rw [hextra1, pcLines_append_getD_lt axioms steps extra1 ei, ev]
        obtain ⟨hnf1, hst1, hlen2, ⟨extra2, hextra2⟩, hs2, hidx2, hf2Val, hf2Deg⟩ :=
          ih f1 hlt steps1 idx1 hs1 hent1 hidx1 hf1Val hf1Deg
        have hnf_eq : headNormalForm (entries.map CEIEntry.poly) f =
            headNormalForm (entries.map CEIEntry.poly) f1 := by
          rw [headNormalForm]
          split
          · rename_i hn; rw [hred] at hn; cases hn
          · rename_i f' hf'; rw [hred] at hf'; injection hf' with heq; subst heq; rfl
        have hst_eq : headNormalFormSteps (entries.map CEIEntry.poly) f =
            1 + headNormalFormSteps (entries.map CEIEntry.poly) f1 := by
          rw [headNormalFormSteps]
          split
          · rename_i hn; rw [hred] at hn; cases hn
          · rename_i f' hf'; rw [hred] at hf'; injection hf' with heq; subst heq; rfl
        refine ⟨hnf1.trans hnf_eq.symm, by dsimp; rw [hst_eq, hst1], ?_,
          ⟨extra1 ++ extra2, by dsimp; rw [hextra2, hextra1, List.append_assoc]⟩,
          hs2, hidx2, hf2Val, hf2Deg⟩
        dsimp only
        rw [hst_eq]
        have hmul : (1 + headNormalFormSteps (entries.map CEIEntry.poly) f1) * (d + 1) =
            (d + 1) + headNormalFormSteps (entries.map CEIEntry.poly) f1 * (d + 1) := by ring
        omega

/-- Process an already-derived polynomial `f` (at line `idxF` with `polyDeg f ≤ d`): head-reduce
modulo `st.fullEntries`, and if the remainder `r ≠ 0`, append `⟨r, idxR⟩` to `st.mlEntries`. -/
noncomputable def ceiProcessPoly {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (st : CEIState F n) (f : MvPolynomial (Fin n) F) (idxF : Nat) : CEIState F n :=
  open Classical in
  let res := emitHeadNormalForm st.fullEntries st.steps f idxF
  let st1 : CEIState F n := { st with steps := res.1, opCount := st.opCount + res.2.2.2 + 1 }
  if res.2.1 = 0 then st1
  else { st1 with mlEntries := st1.mlEntries ++ [⟨res.2.1, res.2.2.1⟩] }

/-- Specification of `ceiProcessPoly`: preserves `CEIValid`, preserves all existing entries,
ensures `f` admits `PolyRep st'.fullPolys (LM f) f`, increases `mlEntries.length` by `0` or `1`
(with `0` iff `headNormalForm st.fullPolys f = 0`), and appends at most `(n + 1) ^ d * (d + 1)`
`PC_F` steps. -/
theorem ceiProcessPoly_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) (f : MvPolynomial (Fin n) F) (idxF : Nat)
    (hidxF : idxF < st.steps.length)
    (hfVal : (pcLines axioms st.steps).getD idxF 0 = f)
    (hfDeg : polyDeg f ≤ d) :
    let st' := ceiProcessPoly st f idxF
    CEIValid axioms d st' ∧
    (∃ extra : List (PCStep F n), st'.steps = st.steps ++ extra) ∧
    st'.steps.length ≤ st.steps.length + (n + 1) ^ d * (d + 1) ∧
    st'.opCount ≤ st.opCount + (n + 1) ^ d + 1 ∧
    (∀ e ∈ st.fullEntries, e ∈ st'.fullEntries) ∧
    (∀ g ∈ st.fullPolys, g ∈ st'.fullPolys) ∧
    st.mlEntries.length ≤ st'.mlEntries.length ∧
    PolyRep st'.fullPolys (LM f) f ∧
    (st'.mlEntries.length = st.mlEntries.length →
      st'.fullEntries = st.fullEntries ∧ headNormalForm st.fullPolys f = 0) := by
  classical
  obtain ⟨hs, hent, hbool, hml, hnd⟩ := hv
  obtain ⟨hnf, hst_ops, hlen, ⟨extra, hextra⟩, hs1, hidxR, hvalR, hdegR⟩ :=
    emitHeadNormalForm_spec axioms st.fullEntries st.steps f idxF hs hent hidxF hfVal hfDeg
  let res := emitHeadNormalForm st.fullEntries st.steps f idxF
  have hsteps_le : headNormalFormSteps st.fullPolys f ≤ (n + 1) ^ d := by
    have h1 := (headNormalFormSteps_le st.fullPolys f).2
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) hfDeg)
  have hlen_bound : res.1.length ≤ st.steps.length + (n + 1) ^ d * (d + 1) :=
    le_trans hlen (Nat.add_le_add_left (Nat.mul_le_mul_right (d + 1) hsteps_le) _)
  have hops_bound : st.opCount + res.2.2.2 + 1 ≤ st.opCount + (n + 1) ^ d + 1 := by
    have h1 : res.2.2.2 ≤ (n + 1) ^ d := by
      rw [hst_ops]; exact hsteps_le
    omega
  have hv1 : CEIValid axioms d { st with steps := res.1, opCount := st.opCount + res.2.2.2 + 1 } := by
    have hres1 : res.1 = st.steps ++ extra := hextra
    have hst_eq : ({ st with steps := res.1, opCount := st.opCount + res.2.2.2 + 1 } : CEIState F n) =
        { st with steps := st.steps ++ extra, opCount := st.opCount + res.2.2.2 + 1 } := by
      rw [hres1]
    rw [hst_eq]
    exact ceiValid_append_steps ⟨hs, hent, hbool, hml, hnd⟩ extra _ (by rwa [← hextra])
  dsimp only [ceiProcessPoly]
  by_cases hr0 : res.2.1 = 0
  · dsimp only [res] at hr0
    simp only [hr0, ↓reduceIte]
    have hnf0 : headNormalForm st.fullPolys f = 0 := hnf.symm.trans hr0
    refine ⟨hv1, ⟨extra, hextra⟩, hlen_bound, hops_bound, fun _ h => h, fun _ h => h, le_refl _,
      polyRep_of_headNormalForm_eq_zero hnf0, fun _ => ⟨rfl, hnf0⟩⟩
  · dsimp only [res] at hr0
    simp only [hr0, ↓reduceIte]
    have hnf' : res.2.1 = headNormalForm st.fullPolys f := hnf
    have hdegR' : polyDeg res.2.1 ≤ d := hdegR
    have hnf_nz : headNormalForm st.fullPolys f ≠ 0 := by
      rw [← hnf']
      exact hr0
    have hirr : ∀ g ∈ st.fullPolys, g ≠ 0 → ¬ monoDivides (LM g) (LM res.2.1) := by
      rw [hnf']
      exact headNormalForm_irreducible st.fullPolys f hnf_nz
    have hml_r : IsMultilinearMono (LM res.2.1) := by
      by_cases hd2 : 2 ≤ d
      · apply isMultilinearMono_of_not_boolAx_div
        intro i hdiv
        have hmem_b : (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i ∈
            st.fullPolys := by
          dsimp only [CEIState.fullPolys, CEIState.fullEntries]
          rw [List.map_append]
          refine List.mem_append_left _ ?_
          simp only [hd2, ↓reduceIte] at hbool
          rw [hbool]
          exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hdiv' : monoDivides (LM ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 -
            MvPolynomial.X i)) (LM res.2.1) := by
          rwa [LM_boolAx i]
        exact hirr _ hmem_b (boolAx_ne_zero i) hdiv'
      · apply isMultilinearMono_of_deg_le_one
        rw [monoDeg_LM_eq_polyDeg]
        omega
    have hnot_mem_lm : LM res.2.1 ∉ st.mlEntries.map (fun e => LM e.poly) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      have he_full : e.poly ∈ st.fullPolys := by
        dsimp only [CEIState.fullPolys, CEIState.fullEntries]
        exact List.mem_map_of_mem (List.mem_append_right _ he)
      have he_nz : e.poly ≠ 0 := (hent e (List.mem_append_right _ he)).2.2.1
      exact hirr e.poly he_full he_nz (by rw [heq]; exact le_refl _)
    let st2 : CEIState F n :=
      { st with
        steps := res.1
        mlEntries := st.mlEntries ++ [⟨res.2.1, res.2.2.1⟩]
        opCount := st.opCount + res.2.2.2 + 1 }
    have hv2 : CEIValid axioms d st2 := by
      obtain ⟨hs1', hent1', hbool1', hml1', hnd1'⟩ := hv1
      refine ⟨hs1', fun e he => ?_, hbool1', fun e he => ?_, ?_⟩
      · dsimp only [st2, CEIState.fullEntries] at he
        rw [← List.append_assoc] at he
        rcases List.mem_append.mp he with he_old | he_new
        · exact hent1' e he_old
        · rw [List.mem_singleton] at he_new
          subst he_new
          exact ⟨hidxR, hvalR, hr0, hdegR⟩
      · dsimp only [st2] at he
        rcases List.mem_append.mp he with he_old | he_new
        · exact hml1' e he_old
        · rw [List.mem_singleton] at he_new
          subst he_new
          exact ⟨hml_r, by rw [monoDeg_LM_eq_polyDeg]; exact hdegR'⟩
      · dsimp only [st2]
        rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨hnd1', List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb; subst heq
        exact hnot_mem_lm ha
    have hsub_ent : ∀ e ∈ st.fullEntries, e ∈ st2.fullEntries := by
      intro e he
      dsimp only [st2, CEIState.fullEntries] at he ⊢
      rw [← List.append_assoc]
      exact List.mem_append_left _ he
    have hsub_poly : ∀ g ∈ st.fullPolys, g ∈ st2.fullPolys := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
      exact List.mem_map_of_mem (hsub_ent e he)
    have hrep_f : PolyRep st2.fullPolys (LM f) f := by
      have h1 := polyRep_mono_gens (headNormalForm_polyRep st.fullPolys f) hsub_poly
      have hr_mem : res.2.1 ∈ st2.fullPolys := by
        dsimp only [st2, CEIState.fullPolys, CEIState.fullEntries]
        exact List.mem_map.mpr ⟨⟨res.2.1, res.2.2.1⟩,
          List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), rfl⟩
      have h2 := polyRep_of_mem hr_mem hr0
      have hle_lm : grLexLe (LM res.2.1) (LM f) := by
        have hlo := headNormalForm_leadOrd_le st.fullPolys f
        rw [← hnf'] at hlo
        have hf_ne : f ≠ 0 := by
          intro hf0; subst hf0; simp [headNormalForm_zero] at hnf_nz
        rw [leadOrd_of_ne_zero hr0, leadOrd_of_ne_zero hf_ne, WithBot.coe_le_coe] at hlo
        exact hlo
      have hsum : f = (f - headNormalForm st.fullPolys f) + res.2.1 := by rw [← hnf']; ring
      nth_rw 2 [hsum]
      exact polyRep_add h1 (polyRep_mono_bound h2 hle_lm)
    refine ⟨hv2, ⟨extra, hextra⟩, hlen_bound, hops_bound, hsub_ent, hsub_poly,
      by simp [st2], hrep_f, fun hlen_eq => ?_⟩
    simp only [st2, List.length_append, List.length_singleton] at hlen_eq
    omega

end CEIStateAndReduction

section SeedingAndSaturation

/-- Initial state seeding Boolean axioms `X i ^ 2 - X i` whenever `2 ≤ d`. -/
noncomputable def ceiInitBool {F : Type} [Field F] (n d : Nat) : CEIState F n :=
  if 2 ≤ d then
    { steps := (List.finRange n).map PCStep.boolStep
      boolEntries := (List.finRange n).map fun i => ⟨MvPolynomial.X i ^ 2 - MvPolynomial.X i, i.val⟩
      mlEntries := []
      opCount := n }
  else
    { steps := [], boolEntries := [], mlEntries := [], opCount := 0 }

/-- `ceiInitBool` produces a valid `CEIState` of step count `≤ n` and `opCount ≤ n`. -/
theorem ceiInitBool_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) :
    let st := ceiInitBool (F := F) n d
    CEIValid axioms d st ∧
    st.steps.length ≤ n ∧
    st.opCount ≤ n ∧
    st.mlEntries = [] := by
  dsimp only [ceiInitBool]
  by_cases hd2 : 2 ≤ d
  · simp only [hd2, ↓reduceIte]
    have hlines : ∀ (l : List (Fin n)) (acc : List (MvPolynomial (Fin n) F)),
        pcLinesAux axioms acc (l.map PCStep.boolStep) =
          acc ++ l.map (fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      intro l
      induction l with
      | nil => intro acc; simp [pcLinesAux]
      | cons a as ih =>
          intro acc
          simp only [List.map_cons, pcLinesAux, pcEvalStep, ih, List.append_assoc,
            List.singleton_append]
    have hpc : pcLines axioms ((List.finRange n).map PCStep.boolStep) =
        (List.finRange n).map (fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      simpa [pcLines] using hlines (List.finRange n) []
    have hlen : ((List.finRange n).map (PCStep.boolStep (R := F))).length = n := by
      simp
    refine ⟨?_, by rw [hlen], le_refl n, trivial⟩
    refine ⟨?_, ?_, ?_, ?_, List.nodup_nil⟩
    · intro p hp
      rw [hpc] at hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      rw [polyDeg_boolAx i]
      exact hd2
    · intro e he
      dsimp only [CEIState.fullEntries] at he
      rw [List.append_nil] at he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      refine ⟨by rw [hlen]; exact i.isLt, ?_, boolAx_ne_zero i, by rw [polyDeg_boolAx i]; exact hd2⟩
      rw [hpc, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact i.isLt),
        List.getElem_finRange]
      simp
    · simp [hd2, List.map_map, Function.comp_def]
    · intro _ h; cases h
  · simp only [hd2, ↓reduceIte]
    refine ⟨?_, Nat.zero_le n, Nat.zero_le n, trivial⟩
    refine ⟨stepsDegLe_nil axioms d, fun _ h => by simp [CEIState.fullEntries] at h,
      by simp [hd2], ?_, List.nodup_nil⟩
    intro _ h; cases h

/-- Process a single axiom index `j` from `axioms` if `polyDeg (axioms.getD j 0) ≤ d`. -/
noncomputable def ceiSeedOneAxiom {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) (st : CEIState F n) (j : Nat) :
    CEIState F n :=
  open Classical in
  let a := axioms.getD j 0
  if polyDeg a ≤ d then
    let idxA := st.steps.length
    let st1 : CEIState F n := { st with steps := st.steps ++ [.axiomStep j] }
    ceiProcessPoly st1 a idxA
  else st

/-- Specification of `ceiSeedOneAxiom`. -/
theorem ceiSeedOneAxiom_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (st : CEIState F n) (j : Nat)
    (hv : CEIValid axioms d st) :
    let st' := ceiSeedOneAxiom axioms d st j
    CEIValid axioms d st' ∧
    st'.steps.length ≤ st.steps.length + ((n + 1) ^ d * (d + 1) + 1) ∧
    st'.opCount ≤ st.opCount + ((n + 1) ^ d + 1) ∧
    (∀ g ∈ st.fullPolys, g ∈ st'.fullPolys) ∧
    (polyDeg (axioms.getD j 0) ≤ d →
      PolyRep st'.fullPolys (LM (axioms.getD j 0)) (axioms.getD j 0)) := by
  classical
  dsimp only [ceiSeedOneAxiom]
  by_cases ha : polyDeg (axioms.getD j 0) ≤ d
  · simp only [ha, ↓reduceIte]
    let st1 : CEIState F n := { st with steps := st.steps ++ [.axiomStep j] }
    have hs1 : StepsDegLe axioms d st1.steps :=
      stepsDegLe_append_singleton hv.1 (.axiomStep j) (by dsimp only [pcEvalStep]; exact ha)
    have hv1 : CEIValid axioms d st1 := ceiValid_append_steps hv [.axiomStep j] st.opCount hs1
    have hidx : st.steps.length < st1.steps.length := by simp [st1]
    have hval : (pcLines axioms st1.steps).getD st.steps.length 0 = axioms.getD j 0 := by
      dsimp only [st1]
      rw [pcLines_append_singleton_getD]
      rfl
    obtain ⟨hv', _, hlen', hops', _, hsub', _, hrep', _⟩ :=
      ceiProcessPoly_spec hv1 (axioms.getD j 0) st.steps.length hidx hval ha
    have hlen_st1 : st1.steps.length = st.steps.length + 1 := by simp [st1]
    have hops_st1 : st1.opCount = st.opCount := rfl
    refine ⟨hv', ?_, ?_, hsub', fun _ => hrep'⟩
    · rw [hlen_st1] at hlen'; exact le_trans hlen' (by omega)
    · rw [hops_st1] at hops'; exact le_trans hops' (by omega)
  · simp only [ha, ↓reduceIte]
    exact ⟨hv, by omega, by omega, fun _ h => h, fun h => False.elim h⟩

/-- Seed all axioms of degree `≤ d` from `axioms` on top of `ceiInitBool n d`. -/
noncomputable def ceiSeedAxioms {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) : CEIState F n :=
  (List.range axioms.length).foldl (ceiSeedOneAxiom axioms d) (ceiInitBool n d)

/-- Specification of `ceiSeedAxioms`: produces a valid state covering every axiom of degree `≤ d`,
with explicit step and operation bounds. -/
theorem ceiSeedAxioms_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) :
    let st := ceiSeedAxioms axioms d
    CEIValid axioms d st ∧
    st.steps.length ≤ n + axioms.length * ((n + 1) ^ d * (d + 1) + 1) ∧
    st.opCount ≤ n + axioms.length * ((n + 1) ^ d + 1) ∧
    (∀ j < axioms.length, polyDeg (axioms.getD j 0) ≤ d →
      PolyRep st.fullPolys (LM (axioms.getD j 0)) (axioms.getD j 0)) := by
  have hfold : ∀ (js : List Nat) (st0 : CEIState F n),
      CEIValid axioms d st0 →
      let st := js.foldl (ceiSeedOneAxiom axioms d) st0
      CEIValid axioms d st ∧
      st.steps.length ≤ st0.steps.length + js.length * ((n + 1) ^ d * (d + 1) + 1) ∧
      st.opCount ≤ st0.opCount + js.length * ((n + 1) ^ d + 1) ∧
      (∀ g ∈ st0.fullPolys, g ∈ st.fullPolys) ∧
      (∀ j ∈ js, polyDeg (axioms.getD j 0) ≤ d →
        PolyRep st.fullPolys (LM (axioms.getD j 0)) (axioms.getD j 0)) := by
    intro js
    induction js with
    | nil =>
        intro st0 hv0
        exact ⟨hv0, by simp, by simp, fun _ h => h, fun _ h => nomatch h⟩
    | cons j rest ih =>
        intro st0 hv0
        simp only [List.foldl_cons, List.length_cons]
        obtain ⟨hv1, hlen1, hops1, hsub1, hrep1⟩ := ceiSeedOneAxiom_spec axioms st0 j hv0
        obtain ⟨hv2, hlen2, hops2, hsub2, hrep2⟩ := ih (ceiSeedOneAxiom axioms d st0 j) hv1
        refine ⟨hv2, ?_, ?_, fun g hg => hsub2 g (hsub1 g hg), fun k hk hkdeg => ?_⟩
        · have hmul : (rest.length + 1) * ((n + 1) ^ d * (d + 1) + 1) =
              ((n + 1) ^ d * (d + 1) + 1) + rest.length * ((n + 1) ^ d * (d + 1) + 1) := by ring
          omega
        · have hmul : (rest.length + 1) * ((n + 1) ^ d + 1) =
              ((n + 1) ^ d + 1) + rest.length * ((n + 1) ^ d + 1) := by ring
          omega
        · rcases List.mem_cons.mp hk with rfl | htl
          · exact polyRep_mono_gens (hrep1 hkdeg) hsub2
          · exact hrep2 k htl hkdeg
  obtain ⟨hv0, hlen0, hops0, _⟩ := ceiInitBool_spec (F := F) axioms d
  obtain ⟨hv, hlen, hops, _, hrep⟩ := hfold (List.range axioms.length) (ceiInitBool n d) hv0
  rw [List.length_range] at hlen hops
  dsimp only [ceiSeedAxioms]
  refine ⟨hv, by omega, by omega, fun j hj hdeg => hrep j (List.mem_range.mpr hj) hdeg⟩

/-- Emit `sPoly e₁.poly e₂.poly` into `st.steps` and reduce/add it via `ceiProcessPoly`, provided
`monoDeg (monoLCM (LM e₁.poly) (LM e₂.poly)) ≤ d`. -/
noncomputable def ceiProcessPair {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (d : Nat) (st : CEIState F n) (e₁ e₂ : CEIEntry F n) : CEIState F n :=
  open Classical in
  let γ := monoLCM (LM e₁.poly) (LM e₂.poly)
  if monoDeg γ ≤ d then
    if e₁.poly = 0 ∨ e₂.poly = 0 then st
    else
      let res1 := emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)
      let res2 := emitMulMono res1.1 e₂.lineIdx (γ - LM e₂.poly)
      let idxS := res2.1.length
      let stepsS := res2.1 ++ [.lincomb (LC e₁.poly)⁻¹ res1.2 (-(LC e₂.poly)⁻¹) res2.2]
      let st1 : CEIState F n := { st with steps := stepsS }
      ceiProcessPoly st1 (sPoly e₁.poly e₂.poly) idxS
  else st

/-- Specification of `ceiProcessPair`. -/
theorem ceiProcessPair_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) {e₁ e₂ : CEIEntry F n}
    (he₁ : e₁ ∈ st.fullEntries) (he₂ : e₂ ∈ st.fullEntries) :
    let st' := ceiProcessPair d st e₁ e₂
    CEIValid axioms d st' ∧
    st'.steps.length ≤ st.steps.length + ((n + 1) ^ d * (d + 1) + 2 * d + 1) ∧
    st'.opCount ≤ st.opCount + ((n + 1) ^ d + 1) ∧
    (∀ e ∈ st.fullEntries, e ∈ st'.fullEntries) ∧
    (∀ g ∈ st.fullPolys, g ∈ st'.fullPolys) ∧
    st.mlEntries.length ≤ st'.mlEntries.length ∧
    (st'.mlEntries.length = st.mlEntries.length →
      st'.fullEntries = st.fullEntries ∧
      (monoDeg (monoLCM (LM e₁.poly) (LM e₂.poly)) ≤ d →
        headNormalForm st.fullPolys (sPoly e₁.poly e₂.poly) = 0)) := by
  classical
  dsimp only [ceiProcessPair]
  let γ := monoLCM (LM e₁.poly) (LM e₂.poly)
  by_cases hγ : monoDeg γ ≤ d
  · simp only [γ] at hγ ⊢
    simp only [hγ, ↓reduceIte]
    obtain ⟨hidx1, hval1, hnz1, _⟩ := hv.2.1 e₁ he₁
    obtain ⟨hidx2, hval2, hnz2, _⟩ := hv.2.1 e₂ he₂
    have hnor : ¬ (e₁.poly = 0 ∨ e₂.poly = 0) := by tauto
    simp only [hnor, ↓reduceIte]
    have hdeg1 : polyDeg (MvPolynomial.monomial (γ - LM e₁.poly) (1 : F) * e₁.poly) ≤ d := by
      have hm_ne : MvPolynomial.monomial (γ - LM e₁.poly) (1 : F) ≠ 0 := by
        intro h0; have := congrArg (fun p => p.coeff (γ - LM e₁.poly)) h0
        simp [MvPolynomial.coeff_monomial] at this
      rw [← monoDeg_LM_eq_polyDeg, LM_mul hm_ne hnz1, LM_monomial _ one_ne_zero,
        monoDivides_tsub_add (monoDivides_lcm_left (LM e₁.poly) (LM e₂.poly))]
      exact hγ
    have hdeg2 : polyDeg (MvPolynomial.monomial (γ - LM e₂.poly) (1 : F) * e₂.poly) ≤ d := by
      have hm_ne : MvPolynomial.monomial (γ - LM e₂.poly) (1 : F) ≠ 0 := by
        intro h0; have := congrArg (fun p => p.coeff (γ - LM e₂.poly)) h0
        simp [MvPolynomial.coeff_monomial] at this
      rw [← monoDeg_LM_eq_polyDeg, LM_mul hm_ne hnz2, LM_monomial _ one_ne_zero,
        monoDivides_tsub_add (monoDivides_lcm_right (LM e₁.poly) (LM e₂.poly))]
      exact hγ
    obtain ⟨hlen1, ⟨ex1, hex1⟩, hs1, hr1_idx, hr1_val⟩ :=
      emitMulMono_spec axioms d st.steps e₁.lineIdx (γ - LM e₁.poly) e₁.poly hv.1 hidx1 hval1 hdeg1
    have hidx2' : e₂.lineIdx < (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1.length := by
      rw [hex1, List.length_append]; omega
    have hval2' : (pcLines axioms (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1).getD
        e₂.lineIdx 0 = e₂.poly := by
      rw [hex1, pcLines_append_getD_lt axioms st.steps ex1 hidx2, hval2]
    obtain ⟨hlen2, ⟨ex2, hex2⟩, hs2, hr2_idx, hr2_val⟩ :=
      emitMulMono_spec axioms d _ e₂.lineIdx (γ - LM e₂.poly) e₂.poly hs1 hidx2' hval2' hdeg2
    have hr1_val2 : (pcLines axioms
        (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1 e₂.lineIdx
          (γ - LM e₂.poly)).1).getD
        (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).2 0 =
        MvPolynomial.monomial (γ - LM e₁.poly) 1 * e₁.poly := by
      rw [hex2, pcLines_append_getD_lt axioms _ ex2 hr1_idx, hr1_val]
    have heval_sp : pcEvalStep axioms (pcLines axioms
        (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1 e₂.lineIdx
          (γ - LM e₂.poly)).1)
        (.lincomb (LC e₁.poly)⁻¹ (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).2
          (-(LC e₂.poly)⁻¹) (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1
            e₂.lineIdx (γ - LM e₂.poly)).2) = sPoly e₁.poly e₂.poly := by
      dsimp only [pcEvalStep, sPoly]
      simp only [hnor, ↓reduceIte]
      rw [hr1_val2, hr2_val, neg_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
        ← mul_assoc, ← mul_assoc, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        mul_one, mul_one, sub_eq_add_neg]
    have hsp_deg : polyDeg (sPoly e₁.poly e₂.poly) ≤ d :=
      le_trans (sPoly_polyDeg_le hnz1 hnz2) hγ
    let stepsS := (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1 e₂.lineIdx
      (γ - LM e₂.poly)).1 ++
      [.lincomb (LC e₁.poly)⁻¹ (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).2
        (-(LC e₂.poly)⁻¹) (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1
          e₂.lineIdx (γ - LM e₂.poly)).2]
    have hsS : StepsDegLe axioms d stepsS :=
      stepsDegLe_append_singleton hs2 _ (by rw [heval_sp]; exact hsp_deg)
    let extraS := ex1 ++ ex2 ++
      [.lincomb (LC e₁.poly)⁻¹ (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).2
        (-(LC e₂.poly)⁻¹) (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1
          e₂.lineIdx (γ - LM e₂.poly)).2]
    have hexS : stepsS = st.steps ++ extraS := by
      dsimp only [stepsS, extraS]
      rw [hex2, hex1]
      simp only [List.append_assoc]
    let st1 : CEIState F n := { st with steps := stepsS }
    have hv1 : CEIValid axioms d st1 := by
      have hst1 : st1 = { st with steps := st.steps ++ extraS, opCount := st.opCount } := by
        dsimp only [st1]; rw [hexS]
      rw [hst1]
      exact ceiValid_append_steps hv extraS st.opCount (by rw [← hexS]; exact hsS)
    have hidxS : (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1 e₂.lineIdx
        (γ - LM e₂.poly)).1.length < st1.steps.length := by
      simp [st1, stepsS]
    have hvalS : (pcLines axioms st1.steps).getD
        (emitMulMono (emitMulMono st.steps e₁.lineIdx (γ - LM e₁.poly)).1 e₂.lineIdx
          (γ - LM e₂.poly)).1.length 0 = sPoly e₁.poly e₂.poly := by
      dsimp only [st1, stepsS]
      rw [pcLines_append_singleton_getD, heval_sp]
    obtain ⟨hv', _, hlen', hops', hsubE', hsubP', hml_le', _, hfix'⟩ :=
      ceiProcessPoly_spec hv1 (sPoly e₁.poly e₂.poly) _ hidxS hvalS hsp_deg
    have hμ1 : monoDeg (γ - LM e₁.poly) ≤ d :=
      le_trans (monoDeg_le_of_le tsub_le_self) hγ
    have hμ2 : monoDeg (γ - LM e₂.poly) ≤ d :=
      le_trans (monoDeg_le_of_le tsub_le_self) hγ
    have hlenS : st1.steps.length ≤ st.steps.length + 2 * d + 1 := by
      dsimp only [st1, stepsS]
      rw [List.length_append, List.length_singleton, hlen2, hlen1]
      omega
    have hopsS : st1.opCount = st.opCount := rfl
    refine ⟨hv', ?_, ?_, hsubE', hsubP', hml_le', fun heq => ?_⟩
    · exact le_trans hlen' (by omega)
    · rw [hopsS] at hops'; exact le_trans hops' (by omega)
    · obtain ⟨hf_eq, hnf0⟩ := hfix' heq
      exact ⟨hf_eq, fun _ => hnf0⟩
  · simp only [γ] at hγ ⊢
    simp only [hγ, ↓reduceIte]
    exact ⟨hv, by omega, by omega, fun _ h => h, fun _ h => h, le_refl _,
      fun _ => ⟨trivial, fun h => False.elim h⟩⟩

/-- One full CEI S-polynomial saturation round scanning all pairs `(e₁, e₂)` from the snapshot
`st.fullEntries × st.fullEntries`. -/
noncomputable def ceiRunRound {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (d : Nat) (st : CEIState F n) : CEIState F n :=
  let snap := st.fullEntries
  let pairs := snap.flatMap fun e₁ => snap.map fun e₂ => (e₁, e₂)
  pairs.foldl (fun acc p => ceiProcessPair d acc p.1 p.2) st

/-- Specification of `ceiRunRound`: preserves `CEIValid`, bounds step/op growth by `|fullEntries|^2`,
and guarantees `IsDegSPolyClosed d st.fullPolys` whenever `mlEntries.length` does not increase. -/
theorem ceiRunRound_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {st : CEIState F n}
    (hv : CEIValid axioms d st) :
    let st' := ceiRunRound d st
    let B := n + mlMonoCount n d
    CEIValid axioms d st' ∧
    st'.steps.length ≤ st.steps.length + B * B * ((n + 1) ^ d * (d + 1) + 2 * d + 1) ∧
    st'.opCount ≤ st.opCount + B * B * ((n + 1) ^ d + 1) ∧
    (∀ g ∈ st.fullPolys, g ∈ st'.fullPolys) ∧
    st.mlEntries.length ≤ st'.mlEntries.length ∧
    (st'.mlEntries.length = st.mlEntries.length →
      st'.fullEntries = st.fullEntries ∧ IsDegSPolyClosed d st'.fullPolys) := by
  have hfold : ∀ (ps : List (CEIEntry F n × CEIEntry F n)) (acc : CEIState F n),
      CEIValid axioms d acc →
      (∀ p ∈ ps, p.1 ∈ acc.fullEntries ∧ p.2 ∈ acc.fullEntries) →
      let out := ps.foldl (fun s p => ceiProcessPair d s p.1 p.2) acc
      CEIValid axioms d out ∧
      out.steps.length ≤ acc.steps.length + ps.length * ((n + 1) ^ d * (d + 1) + 2 * d + 1) ∧
      out.opCount ≤ acc.opCount + ps.length * ((n + 1) ^ d + 1) ∧
      (∀ e ∈ acc.fullEntries, e ∈ out.fullEntries) ∧
      (∀ g ∈ acc.fullPolys, g ∈ out.fullPolys) ∧
      acc.mlEntries.length ≤ out.mlEntries.length ∧
      (out.mlEntries.length = acc.mlEntries.length →
        out.fullEntries = acc.fullEntries ∧
        ∀ p ∈ ps, monoDeg (monoLCM (LM p.1.poly) (LM p.2.poly)) ≤ d →
          headNormalForm acc.fullPolys (sPoly p.1.poly p.2.poly) = 0) := by
    intro ps
    induction ps with
    | nil =>
        intro acc hva _
        exact ⟨hva, by simp, by simp, fun _ h => h, fun _ h => h, le_refl _,
          fun _ => ⟨rfl, fun _ h => nomatch h⟩⟩
    | cons p rest ih =>
        intro acc hva hps
        simp only [List.foldl_cons, List.length_cons]
        obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
        obtain ⟨hv1, hlen1, hops1, hsubE1, hsubP1, hml1, hfix1⟩ :=
          ceiProcessPair_spec hva hp1 hp2
        have hps1 : ∀ q ∈ rest, q.1 ∈ (ceiProcessPair d acc p.1 p.2).fullEntries ∧
            q.2 ∈ (ceiProcessPair d acc p.1 p.2).fullEntries := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := hps q (List.mem_cons_of_mem p hq)
          exact ⟨hsubE1 _ hq1, hsubE1 _ hq2⟩
        obtain ⟨hv2, hlen2, hops2, hsubE2, hsubP2, hml2, hfix2⟩ :=
          ih (ceiProcessPair d acc p.1 p.2) hv1 hps1
        refine ⟨hv2, ?_, ?_, fun e he => hsubE2 e (hsubE1 e he),
          fun g hg => hsubP2 g (hsubP1 g hg), le_trans hml1 hml2, fun heq => ?_⟩
        · have hmul : (rest.length + 1) * ((n + 1) ^ d * (d + 1) + 2 * d + 1) =
              ((n + 1) ^ d * (d + 1) + 2 * d + 1) +
              rest.length * ((n + 1) ^ d * (d + 1) + 2 * d + 1) := by ring
          omega
        · have hmul : (rest.length + 1) * ((n + 1) ^ d + 1) =
              ((n + 1) ^ d + 1) + rest.length * ((n + 1) ^ d + 1) := by ring
          omega
        · have heq1 : (ceiProcessPair d acc p.1 p.2).mlEntries.length = acc.mlEntries.length := by
            omega
          have heq2 : (rest.foldl (fun s q => ceiProcessPair d s q.1 q.2)
              (ceiProcessPair d acc p.1 p.2)).mlEntries.length =
              (ceiProcessPair d acc p.1 p.2).mlEntries.length := by omega
          obtain ⟨hfe1, hsp1⟩ := hfix1 heq1
          obtain ⟨hfe2, hsp2⟩ := hfix2 heq2
          have hfp1 : (ceiProcessPair d acc p.1 p.2).fullPolys = acc.fullPolys := by
            dsimp only [CEIState.fullPolys]; rw [hfe1]
          refine ⟨hfe2.trans hfe1, fun q hq hdeg => ?_⟩
          rcases List.mem_cons.mp hq with rfl | htl
          · exact hsp1 hdeg
          · have h2 := hsp2 q htl hdeg
            rwa [hfp1] at h2
  let snap := st.fullEntries
  let pairs := snap.flatMap fun e₁ => snap.map fun e₂ => (e₁, e₂)
  have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ st.fullEntries ∧ p.2 ∈ st.fullEntries := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨e₁, he₁, hp2⟩
    rcases List.mem_map.mp hp2 with ⟨e₂, he₂, rfl⟩
    exact ⟨he₁, he₂⟩
  have hpairs_len : pairs.length = st.fullEntries.length * st.fullEntries.length := by
    dsimp only [pairs]
    have hgen : ∀ (xs ys : List (CEIEntry F n)),
        (xs.flatMap fun e₁ => ys.map fun e₂ => (e₁, e₂)).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    exact hgen snap snap
  have hB : st.fullEntries.length ≤ n + mlMonoCount n d := (ceiValid_fullEntries_length_le hv).2
  have hBsq : pairs.length ≤ (n + mlMonoCount n d) * (n + mlMonoCount n d) := by
    rw [hpairs_len]
    exact Nat.mul_le_mul hB hB
  obtain ⟨hv', hlen', hops', _, hsubP', hml', hfix'⟩ := hfold pairs st hv hpairs_mem
  refine ⟨hv',
    le_trans hlen' (Nat.add_le_add_left (Nat.mul_le_mul_right _ hBsq) _),
    le_trans hops' (Nat.add_le_add_left (Nat.mul_le_mul_right _ hBsq) _),
    hsubP', hml', fun heq => ?_⟩
  obtain ⟨hfe, hsp⟩ := hfix' heq
  refine ⟨hfe, ?_⟩
  intro g₁ hg₁ g₂ hg₂ _ _ hdeg
  have hfp_eq : (ceiRunRound d st).fullPolys = st.fullPolys := by
    dsimp only [ceiRunRound, CEIState.fullPolys]; rw [hfe]
  rw [hfp_eq] at hg₁ hg₂ ⊢
  rcases List.mem_map.mp hg₁ with ⟨e₁, he₁, rfl⟩
  rcases List.mem_map.mp hg₂ with ⟨e₂, he₂, rfl⟩
  have hmem_pair : (e₁, e₂) ∈ pairs :=
    List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map.mpr ⟨e₂, he₂, rfl⟩⟩
  exact hsp (e₁, e₂) hmem_pair hdeg

/-- Fuel-bounded CEI saturation loop iterating `ceiRunRound` until reaching a fixed point. -/
noncomputable def ceiSaturate {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (d : Nat) : Nat → CEIState F n → CEIState F n
  | 0, st => st
  | fuel + 1, st =>
      let st' := ceiRunRound d st
      if st'.mlEntries.length = st.mlEntries.length then st'
      else ceiSaturate d fuel st'

/-- Guaranteed fixed-point convergence of `ceiSaturate`: whenever `mlMonoCount n d - st.mlEntries.length < fuel`,
`ceiSaturate d fuel st` terminates at a valid, degree-`d` S-polynomial closed state within at most
`fuel` rounds. -/
theorem ceiSaturate_spec {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} :
    ∀ (fuel : Nat) (st : CEIState F n),
      CEIValid axioms d st →
      mlMonoCount n d - st.mlEntries.length < fuel →
      let stFinal := ceiSaturate d fuel st
      let B := n + mlMonoCount n d
      CEIValid axioms d stFinal ∧
      IsDegSPolyClosed d stFinal.fullPolys ∧
      (∀ g ∈ st.fullPolys, g ∈ stFinal.fullPolys) ∧
      stFinal.steps.length ≤
        st.steps.length + fuel * (B * B * ((n + 1) ^ d * (d + 1) + 2 * d + 1)) ∧
      stFinal.opCount ≤ st.opCount + fuel * (B * B * ((n + 1) ^ d + 1)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
      intro st hv hlt
      dsimp only [ceiSaturate]
      obtain ⟨hv1, hlen1, hops1, hsub1, hml_le1, hfix1⟩ := ceiRunRound_spec hv
      by_cases hfp : (ceiRunRound d st).mlEntries.length = st.mlEntries.length
      · simp only [hfp, ↓reduceIte]
        obtain ⟨_, hclosed⟩ := hfix1 hfp
        refine ⟨hv1, hclosed, hsub1, ?_, ?_⟩
        · have h1 : 1 * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
              ((n + 1) ^ d * (d + 1) + 2 * d + 1)) ≤
              (fuel + 1) * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
                ((n + 1) ^ d * (d + 1) + 2 * d + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · have h1 : 1 * ((n + mlMonoCount n d) * (n + mlMonoCount n d) * ((n + 1) ^ d + 1)) ≤
              (fuel + 1) * ((n + mlMonoCount n d) * (n + mlMonoCount n d) * ((n + 1) ^ d + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      · simp only [hfp, ↓reduceIte]
        have hstrict : st.mlEntries.length < (ceiRunRound d st).mlEntries.length :=
          Nat.lt_of_le_of_ne hml_le1 (Ne.symm hfp)
        have hbound1 := (ceiValid_mlEntries_length_le hv1).1
        have hlt' : mlMonoCount n d - (ceiRunRound d st).mlEntries.length < fuel := by omega
        obtain ⟨hv2, hclosed2, hsub2, hlen2, hops2⟩ := ih (ceiRunRound d st) hv1 hlt'
        refine ⟨hv2, hclosed2, fun g hg => hsub2 g (hsub1 g hg), ?_, ?_⟩
        · have hmul : (fuel + 1) * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
              ((n + 1) ^ d * (d + 1) + 2 * d + 1)) =
              ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
                ((n + 1) ^ d * (d + 1) + 2 * d + 1)) +
              fuel * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
                ((n + 1) ^ d * (d + 1) + 2 * d + 1)) := by ring
          omega
        · have hmul : (fuel + 1) * ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
              ((n + 1) ^ d + 1)) =
              ((n + mlMonoCount n d) * (n + mlMonoCount n d) * ((n + 1) ^ d + 1)) +
              fuel * ((n + mlMonoCount n d) * (n + mlMonoCount n d) * ((n + 1) ^ d + 1)) := by
            ring
          omega

end SeedingAndSaturation

section CEISearchAndMainTheorems

/-- Final saturated CEI state after seeding axioms and running `mlMonoCount n d + 1` saturation
rounds. -/
noncomputable def ceiFinalState {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) : CEIState F n :=
  ceiSaturate d (mlMonoCount n d + 1) (ceiSeedAxioms axioms d)

/-- Explicit operation count of `ceiGroebnerSearch axioms d`. -/
noncomputable def ceiGroebnerSteps {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) : Nat :=
  (ceiFinalState axioms d).opCount + 1

/-- **Clegg–Edmonds–Impagliazzo (CEI) Degree-`d` Truncated Gröbner Basis Proof-Search Algorithm:**
Saturates the degree-`≤ d` basis modulo `{X i ^ 2 - X i}` and `axioms`, and if a nonzero constant
basis element (`LM e.poly = 0`) is derived, scales it to `1` and outputs a kernel-verified
`PCProof F axioms` of degree `≤ d`. -/
noncomputable def ceiGroebnerSearch {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) : Option (PCProof F axioms) :=
  open Classical in
  let stFinal := ceiFinalState axioms d
  match hfind : stFinal.mlEntries.find? (fun e => decide (LM e.poly = 0)) with
  | none => none
  | some e =>
      some
        { steps := stFinal.steps ++ [.lincomb (LC e.poly)⁻¹ e.lineIdx 0 0]
          last_one := by
            have hseed := ceiSeedAxioms_spec axioms d
            have hsat := ceiSaturate_spec (axioms := axioms) (mlMonoCount n d + 1)
              (ceiSeedAxioms axioms d) hseed.1 (by omega)
            have he_mem : e ∈ stFinal.mlEntries := List.mem_of_find?_eq_some hfind
            have he_lm : LM e.poly = 0 := by
              have hpred := List.find?_some hfind
              simpa only [decide_eq_true_eq] using hpred
            obtain ⟨_, he_val, he_nz, _⟩ := hsat.1.2.1 e (List.mem_append_right _ he_mem)
            rw [pcLines_append_singleton_getLast?]
            congr 1
            dsimp only [pcEvalStep, stFinal, ceiFinalState]
            rw [he_val, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul]
            nth_rw 2 [eq_C_of_LM_eq_zero he_lm]
            rw [← map_mul, inv_mul_cancel₀ ((LC_ne_zero_iff e.poly).mpr he_nz), map_one] }

/-- **CEI Soundness Theorem (`ceiGroebnerSearch_sound`):**
Every refutation `π` emitted by `ceiGroebnerSearch axioms d` is a valid `PCProof F axioms` of
degree at most `d`. -/
theorem ceiGroebnerSearch_sound {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {d : Nat} {π : PCProof F axioms}
    (h : ceiGroebnerSearch axioms d = some π) :
    π.deg ≤ d := by
  classical
  dsimp only [ceiGroebnerSearch] at h
  split at h
  · cases h
  · rename_i e hfind
    injection h with hπ
    subst hπ
    have hseed := ceiSeedAxioms_spec axioms d
    have hsat := ceiSaturate_spec (axioms := axioms) (mlMonoCount n d + 1)
      (ceiSeedAxioms axioms d) hseed.1 (by omega)
    have he_mem : e ∈ (ceiFinalState axioms d).mlEntries := List.mem_of_find?_eq_some hfind
    have he_lm : LM e.poly = 0 := by
      have hpred := List.find?_some hfind
      simpa only [decide_eq_true_eq] using hpred
    obtain ⟨_, he_val, he_nz, _⟩ := hsat.1.2.1 e (List.mem_append_right _ he_mem)
    dsimp only [PCProof.deg]
    rw [pcLines_deg_le_iff]
    apply stepsDegLe_append_singleton hsat.1.1
    have h1 : pcEvalStep axioms (pcLines axioms (ceiFinalState axioms d).steps)
        (.lincomb (LC e.poly)⁻¹ e.lineIdx 0 0) = 1 := by
      dsimp only [pcEvalStep, ceiFinalState]
      rw [he_val, zero_smul, add_zero, MvPolynomial.smul_eq_C_mul]
      nth_rw 2 [eq_C_of_LM_eq_zero he_lm]
      rw [← map_mul, inv_mul_cancel₀ ((LC_ne_zero_iff e.poly).mpr he_nz), map_one]
    change polyDeg (pcEvalStep axioms (pcLines axioms (ceiFinalState axioms d).steps)
      (.lincomb (LC e.poly)⁻¹ e.lineIdx 0 0)) ≤ d
    rw [h1]
    simp [polyDeg]

/-- **Exact CEI Completeness Theorem (`ceiGroebnerSearch_complete`):**
If `axioms` admits ANY `PCProof F axioms` of degree at most `d`, then `ceiGroebnerSearch axioms d`
is guaranteed to derive `1` and return `some π` with `π.deg ≤ d`. -/
theorem ceiGroebnerSearch_complete {F : Type} [Field F] [DecidableEq F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {d : Nat}
    (π₀ : PCProof F axioms) (hdeg₀ : π₀.deg ≤ d) :
    ∃ π : PCProof F axioms, ceiGroebnerSearch axioms d = some π ∧ π.deg ≤ d := by
  classical
  have hseed := ceiSeedAxioms_spec axioms d
  have hsat := ceiSaturate_spec (axioms := axioms) (mlMonoCount n d + 1)
    (ceiSeedAxioms axioms d) hseed.1 (by omega)
  let stFinal := ceiFinalState axioms d
  let G := stFinal.fullPolys
  have hclosed : IsDegSPolyClosed d G := hsat.2.1
  -- Every line derived in `π₀` head-reduces to `0` modulo `G`.
  have hlines_zero : ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, headNormalForm G p = 0 ∧ polyDeg p ≤ d) →
      (∀ p ∈ pcLinesAux axioms acc steps, polyDeg p ≤ d) →
      ∀ p ∈ pcLinesAux axioms acc steps, headNormalForm G p = 0 ∧ polyDeg p ≤ d := by
    intro steps
    induction steps with
    | nil =>
        intro acc hacc _ p hp
        exact hacc p hp
    | cons s rest ih =>
        intro acc hacc hdeg_all p hp
        let q := pcEvalStep axioms acc s
        have hq_mem : q ∈ pcLinesAux axioms (acc ++ [q]) rest :=
          pcLinesAux_prefix_mem axioms (acc ++ [q]) rest q
            (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have hq_deg : polyDeg q ≤ d := hdeg_all q hq_mem
        have hq_zero : headNormalForm G q = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [q, pcEvalStep] at hq_deg ⊢
              by_cases hj : j < axioms.length
              · have hrep_seed := hseed.2.2.2 j hj hq_deg
                have hrep_fin := polyRep_mono_gens hrep_seed hsat.2.2.1
                exact (degreeBounded_buchberger_criterion hclosed (LM (axioms.getD j 0))
                  (by rw [monoDeg_LM_eq_polyDeg]; exact hq_deg) _ hrep_fin).1
              · have hge : axioms.length ≤ j := Nat.le_of_not_lt hj
                have h0 : axioms.getD j 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
                rw [h0, headNormalForm_zero]
          | boolStep i =>
              dsimp only [q, pcEvalStep] at hq_deg ⊢
              have hd2 : 2 ≤ d := by rw [polyDeg_boolAx i] at hq_deg; exact hq_deg
              have hmem_bool : (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2 - MvPolynomial.X i ∈ G := by
                have hb := hsat.1.2.2.1
                simp only [hd2, ↓reduceIte] at hb
                dsimp only [G, stFinal, ceiFinalState, CEIState.fullPolys, CEIState.fullEntries]
                rw [List.map_append]
                refine List.mem_append_left _ ?_
                rw [hb]
                exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
              have hrep_b := polyRep_of_mem hmem_bool (boolAx_ne_zero i)
              exact (degreeBounded_buchberger_criterion hclosed _
                (by rw [LM_boolAx i, monoDeg_single]; exact hd2) _ hrep_b).1
          | lincomb a idx₁ b idx₂ =>
              dsimp only [q, pcEvalStep] at hq_deg ⊢
              have hget : ∀ idx, headNormalForm G (acc.getD idx 0) = 0 ∧
                  polyDeg (acc.getD idx 0) ≤ d := by
                intro idx
                by_cases hidx : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                  exact hacc _ (List.getElem_mem hidx)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                    Option.getD_none]
                  exact ⟨headNormalForm_zero G, by simp [polyDeg]⟩
              obtain ⟨hz1, hd1⟩ := hget idx₁
              obtain ⟨hz2, hd2⟩ := hget idx₂
              have hr1 := polyRep_of_headNormalForm_eq_zero hz1
              have hr2 := polyRep_of_headNormalForm_eq_zero hz2
              let p₁ := acc.getD idx₁ 0
              let p₂ := acc.getD idx₂ 0
              by_cases hcmp : grLexLe (LM p₁) (LM p₂)
              · have hMdeg : monoDeg (LM p₂) ≤ d := by rw [monoDeg_LM_eq_polyDeg]; exact hd2
                have hr := polyRep_add (polyRep_smul a (polyRep_mono_bound hr1 hcmp))
                  (polyRep_smul b hr2)
                exact (degreeBounded_buchberger_criterion hclosed (LM p₂) hMdeg _ hr).1
              · have hcmp' : grLexLe (LM p₂) (LM p₁) := le_of_not_ge hcmp
                have hMdeg : monoDeg (LM p₁) ≤ d := by rw [monoDeg_LM_eq_polyDeg]; exact hd1
                have hr := polyRep_add (polyRep_smul a hr1)
                  (polyRep_smul b (polyRep_mono_bound hr2 hcmp'))
                exact (degreeBounded_buchberger_criterion hclosed (LM p₁) hMdeg _ hr).1
          | mulVar idx v =>
              dsimp only [q, pcEvalStep] at hq_deg ⊢
              have hget : headNormalForm G (acc.getD idx 0) = 0 ∧
                  polyDeg (acc.getD idx 0) ≤ d := by
                by_cases hidx : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                  exact hacc _ (List.getElem_mem hidx)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                    Option.getD_none]
                  exact ⟨headNormalForm_zero G, by simp [polyDeg]⟩
              let p₀ := acc.getD idx 0
              by_cases hp0 : p₀ = 0
              · change headNormalForm G (MvPolynomial.X v * p₀) = 0
                rw [hp0, mul_zero, headNormalForm_zero]
              · have hr0 := polyRep_of_headNormalForm_eq_zero hget.1
                have hX : (MvPolynomial.X v : MvPolynomial (Fin n) F) =
                    MvPolynomial.monomial (Finsupp.single v 1) 1 := by
                  rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
                have hmul_rep : PolyRep G (Finsupp.single v 1 + LM p₀) (MvPolynomial.X v * p₀) := by
                  rw [hX]; exact polyRep_mul_monomial (Finsupp.single v 1) 1 hr0
                have hX_ne : (MvPolynomial.X v : MvPolynomial (Fin n) F) ≠ 0 := by
                  rw [← LC_ne_zero_iff, LC_X]; exact one_ne_zero
                have hMdeg : monoDeg (Finsupp.single v 1 + LM p₀) ≤ d := by
                  have hlm : Finsupp.single v 1 + LM p₀ = LM (MvPolynomial.X v * p₀) := by
                    rw [LM_mul hX_ne hp0, LM_X]
                  rw [hlm, monoDeg_LM_eq_polyDeg]
                  exact hq_deg
                exact (degreeBounded_buchberger_criterion hclosed _ hMdeg _ hmul_rep).1
        apply ih (acc ++ [q])
        · intro r hr
          rcases List.mem_append.mp hr with hr1 | hr2
          · exact hacc r hr1
          · rw [List.mem_singleton] at hr2; subst hr2; exact ⟨hq_zero, hq_deg⟩
        · exact hdeg_all
        · exact hp
  have h1_mem : (1 : MvPolynomial (Fin n) F) ∈ pcLines axioms π₀.steps :=
    List.mem_of_getLast? π₀.last_one
  have h1_zero : headNormalForm G (1 : MvPolynomial (Fin n) F) = 0 :=
    (hlines_zero π₀.steps [] (fun _ h => nomatch h)
      (fun p hp => mem_pcLines_polyDeg_le hdeg₀ hp) 1 h1_mem).1
  obtain ⟨g, hg_mem, hg_nz, hg_div⟩ :=
    exists_reducer_of_headNormalForm_eq_zero (one_ne_zero : (1 : MvPolynomial (Fin n) F) ≠ 0) h1_zero
  have hg_lm0 : LM g = 0 := by
    rw [LM_one] at hg_div
    exact le_antisymm hg_div bot_le
  rcases List.mem_map.mp hg_mem with ⟨e, he_full, rfl⟩
  have he_ml : e ∈ stFinal.mlEntries := by
    dsimp only [CEIState.fullEntries] at he_full
    rcases List.mem_append.mp he_full with he_bool | he_ml
    · exfalso
      have hb := hsat.1.2.2.1
      split_ifs at hb with hd2
      · have hmem_map : e.poly ∈ stFinal.boolEntries.map CEIEntry.poly := List.mem_map_of_mem he_bool
        dsimp only [stFinal, ceiFinalState] at hmem_map
        rw [hb] at hmem_map
        rcases List.mem_map.mp hmem_map with ⟨i, _, hi⟩
        rw [← hi, LM_boolAx i] at hg_lm0
        have hv := congrFun (congrArg DFunLike.coe hg_lm0) i
        simp at hv
      · dsimp only [stFinal, ceiFinalState] at he_bool
        rw [hb] at he_bool; cases he_bool
    · exact he_ml
  have hex_find : ∃ e₀, stFinal.mlEntries.find? (fun x => decide (LM x.poly = 0)) = some e₀ := by
    cases hfind : stFinal.mlEntries.find? (fun x => decide (LM x.poly = 0)) with
    | some e₀ => exact ⟨e₀, rfl⟩
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind e he_ml
        simp [hg_lm0] at hnone
  obtain ⟨e₀, hfind⟩ := hex_find
  have hsome : ∃ π : PCProof F axioms, ceiGroebnerSearch axioms d = some π := by
    dsimp only [ceiGroebnerSearch]
    change ∃ π, (match h : stFinal.mlEntries.find? (fun x => decide (LM x.poly = 0)) with
      | none => none
      | some e => some _) = some π
    split
    · rename_i hn; rw [hfind] at hn; cases hn
    · exact ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ := hsome
  exact ⟨π, hπ, ceiGroebnerSearch_sound hπ⟩

/-- **Explicit CEI Complexity & Basis-Size Bound Theorem (`ceiGroebnerSearch_complexity_bounds`):**
1. The final multilinear basis has size at most `mlMonoCount n d = ∑_{i ≤ d} C(n, i) ≤ (n + 1) ^ d`.
2. Total search operations (`ceiGroebnerSteps`) and emitted `PC_F` steps are explicitly bounded by
   a polynomial in `axioms.length` and `(n + 1) ^ d` (`(|axioms| + 1) · n ^ {O(d)}`).
3. Any returned refutation `π` has explicit monomial size `π.size ≤ poly(|axioms|, (n + 1) ^ d)`. -/
theorem ceiGroebnerSearch_complexity_bounds {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (d : Nat) :
    let stFinal := ceiFinalState axioms d
    let N := mlMonoCount n d
    let B := n + N
    let M := (n + 1) ^ d
    stFinal.mlEntries.length ≤ N ∧
    N ≤ M ∧
    stFinal.fullEntries.length ≤ B ∧
    ceiGroebnerSteps axioms d ≤
      n + axioms.length * (M + 1) + (N + 1) * (B * B * (M + 1)) + 1 ∧
    stFinal.steps.length ≤
      n + axioms.length * (M * (d + 1) + 1) + (N + 1) * (B * B * (M * (d + 1) + 2 * d + 1)) ∧
    (∀ π : PCProof F axioms, ceiGroebnerSearch axioms d = some π →
      π.deg ≤ d ∧
      π.steps.length ≤
        n + axioms.length * (M * (d + 1) + 1) +
          (N + 1) * (B * B * (M * (d + 1) + 2 * d + 1)) + 1 ∧
      π.size ≤
        (n + axioms.length * (M * (d + 1) + 1) +
          (N + 1) * (B * B * (M * (d + 1) + 2 * d + 1)) + 1) * M + 1) := by
  classical
  have hseed := ceiSeedAxioms_spec axioms d
  have hsat := ceiSaturate_spec (axioms := axioms) (mlMonoCount n d + 1)
    (ceiSeedAxioms axioms d) hseed.1 (by omega)
  have hml := ceiValid_mlEntries_length_le hsat.1
  have hfull := (ceiValid_fullEntries_length_le hsat.1).2
  have hsteps : (ceiFinalState axioms d).steps.length ≤
      n + axioms.length * ((n + 1) ^ d * (d + 1) + 1) +
        (mlMonoCount n d + 1) *
          ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
            ((n + 1) ^ d * (d + 1) + 2 * d + 1)) := by
    have h1 := hseed.2.1
    have h2 := hsat.2.2.2.1
    dsimp only [ceiFinalState]
    omega
  have hops : ceiGroebnerSteps axioms d ≤
      n + axioms.length * ((n + 1) ^ d + 1) +
        (mlMonoCount n d + 1) *
          ((n + mlMonoCount n d) * (n + mlMonoCount n d) * ((n + 1) ^ d + 1)) + 1 := by
    have h1 := hseed.2.2.1
    have h2 := hsat.2.2.2.2
    dsimp only [ceiGroebnerSteps, ceiFinalState]
    omega
  refine ⟨hml.1, mlMonoCount_le_pow n d, hfull, hops, hsteps, fun π hπ => ?_⟩
  have hdeg := ceiGroebnerSearch_sound hπ
  have hπ_len : π.steps.length = (ceiFinalState axioms d).steps.length + 1 := by
    dsimp only [ceiGroebnerSearch] at hπ
    split at hπ
    · cases hπ
    · injection hπ with heq
      subst heq
      simp
  have hπ_len_le : π.steps.length ≤
      n + axioms.length * ((n + 1) ^ d * (d + 1) + 1) +
        (mlMonoCount n d + 1) *
          ((n + mlMonoCount n d) * (n + mlMonoCount n d) *
            ((n + 1) ^ d * (d + 1) + 2 * d + 1)) + 1 := by omega
  have hsz := le_trans (pcProof_size_le_of_deg_le π hdeg)
    (Nat.add_le_add_right (Nat.mul_le_mul_right ((n + 1) ^ d) hπ_len_le) 1)
  exact ⟨hdeg, hπ_len_le, hsz⟩

/-- Specialized CEI degree-`d` Gröbner proof-search automator for `PC_F` on a propositional CNF. -/
noncomputable def ceiGroebnerSearchCNF (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (d : Nat) : Option (PCProof F (cnf.map (clausePoly F))) :=
  ceiGroebnerSearch (cnf.map (clausePoly F)) d

/-- Specialized CEI degree-`d` Gröbner proof-search automator for `PCR_F` on a propositional CNF
(running over the `2 * n` twin variables and `pcrAxioms F cnf`). -/
noncomputable def ceiGroebnerSearchPCR (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (d : Nat) : Option (PCRProof F cnf) :=
  ceiGroebnerSearch (pcrAxioms F cnf) d

/-- **Unified CEI Degree-Bounded Automation Theorem for `PC_F` and `PCR_F` on CNFs:**
1. Soundness: any output of `ceiGroebnerSearchCNF` or `ceiGroebnerSearchPCR` certifies
   `cnf.Unsatisfiable` and has degree `≤ d`.
2. Completeness: any degree-`≤ d` `PC_F` (resp. `PCR_F`) refutation guarantees success of
   `ceiGroebnerSearchCNF` (resp. `ceiGroebnerSearchPCR`) at degree `d`.
3. Clean polynomial-in-`(n + 1)^d` runtime bound (`ceiGroebnerSteps`). -/
theorem cei_degree_bounded_automates_pc_and_pcr (F : Type) [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (d : Nat) :
    (∀ π : PCProof F (cnf.map (clausePoly F)),
      ceiGroebnerSearchCNF F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
    (∀ π₀ : PCProof F (cnf.map (clausePoly F)), π₀.deg ≤ d →
      ∃ π : PCProof F (cnf.map (clausePoly F)),
        ceiGroebnerSearchCNF F cnf d = some π ∧ π.deg ≤ d) ∧
    (∀ π : PCRProof F cnf,
      ceiGroebnerSearchPCR F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
    (∀ π₀ : PCRProof F cnf, π₀.deg ≤ d →
      ∃ π : PCRProof F cnf,
        ceiGroebnerSearchPCR F cnf d = some π ∧ π.deg ≤ d) :=
  ⟨fun π h => ⟨ceiGroebnerSearch_sound h, pc_cnf_sound π⟩,
   fun π₀ h => ceiGroebnerSearch_complete π₀ h,
   fun π h => ⟨ceiGroebnerSearch_sound h, pcr_cnf_sound π⟩,
   fun π₀ h => ceiGroebnerSearch_complete π₀ h⟩

end CEISearchAndMainTheorems

end PNP.CEIDegreeBoundedGroebnerAlg
