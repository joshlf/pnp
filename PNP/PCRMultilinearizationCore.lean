/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlgebraicProofCore

/-!
# `PCR` Restriction, Fat-Monomial Hit Counting, & Multilinearization Core

Foundational restriction and multilinearization infrastructure for the Impagliazzo–Pudlák–Sgall
(*Computational Complexity* 1999) and Clegg–Edmonds–Impagliazzo (*STOC* 1996) algebraic size–degree
tradeoff on Polynomial Calculus with Resolution (`PCRProof R cnf`) over arbitrary commutative rings:

1. **Syntactic Clause Length & `PCR` Literal Restriction (`restrictPCRProof`):**
   - Evaluates literal restriction `l = true` (`X (pcrLitIdx l) ↦ 0`, `X (pcrLitIdx (negLit l)) ↦ 1`)
     on `PCRProof R cnf` to produce `PCRProof R (restrictedCNF cnf l)`.
2. **Fat-Monomial Potential & Pigeonhole Averaging (`exists_heavy_pcr_lit`):**
   - Tracks monomials mentioning `> d` distinct twin variables (`fatMonoSum`) and proves the
     double-counting literal hit bound across active variables `S`.
3. **Fat-Free `PCR` Multilinearization (`pcr_multilinearize_of_fatZero`):**
   - Compiles any `PCRProof R cnf` having `fatLineCount p d = 0` on all lines into a multilinear
     `PCRProof R cnf` of total degree `≤ max w₀ (d + 1)`.

## Prior Art & Attribution

- Matthew Clegg, Jeffery Edmonds, and Russell Impagliazzo (1996), *STOC* 1996, 174–183.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), Comput. Complex. 8(2):127–144.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/PolynomialCalculus/Resolution.lean` and
  `Logics/Propositional/Resolution/SpaceWidth.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PCRMultilinearizationCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BussFregePHP hiding treeResSystem
open PNP.AlgebraicProofCore

/-! ## Section 1: Syntactic Clause Length & `PCR` Literal Restriction -/

/-- Maximum syntactic clause length `c.length` across `cnf : CNF n` (`0` on `[]`). -/
def cnfMaxLen {n : Nat} (cnf : CNF n) : Nat :=
  cnf.foldl (fun m c => max m c.length) 0

/-- Every clause `c ∈ cnf` has `c.length ≤ cnfMaxLen cnf`. -/
theorem length_le_cnfMaxLen {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    c.length ≤ cnfMaxLen cnf := by
  suffices h : ∀ (cs : CNF n) (init : Nat),
      (∀ x ∈ cs, x.length ≤ cs.foldl (fun m d => max m d.length) init) ∧
      init ≤ cs.foldl (fun m d => max m d.length) init from
    (h cnf 0).1 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨(fun _ hx => by cases hx), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.length)
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- Upper bound criterion for `cnfMaxLen`. -/
theorem cnfMaxLen_le_of_all {n : Nat} {cnf : CNF n} {w : Nat}
    (h : ∀ c ∈ cnf, c.length ≤ w) : cnfMaxLen cnf ≤ w := by
  suffices hgen : ∀ (cs : CNF n) (init : Nat), init ≤ w → (∀ c ∈ cs, c.length ≤ w) →
      cs.foldl (fun m d => max m d.length) init ≤ w from
    hgen cnf 0 (Nat.zero_le w) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hcs
      exact ih (max init d.length) (Nat.max_le.mpr ⟨hi, hcs d List.mem_cons_self⟩)
        (fun c hc => hcs c (List.mem_cons_of_mem _ hc))

/-- When every clause in `cnf` is duplicate-free (`Nodup`), `cnfMaxLen cnf = cnfWidth cnf`. -/
theorem cnfMaxLen_eq_cnfWidth_of_nodup {n : Nat} {cnf : CNF n}
    (hnd : ∀ c ∈ cnf, c.Nodup) : cnfMaxLen cnf = cnfWidth cnf := by
  have hcw_eq : ∀ c : Clause n, c.Nodup → clauseWidth c = c.length := by
    intro c hc
    induction c with
    | nil => rfl
    | cons x xs ih =>
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hc
        dsimp only [clauseWidth, dedupLits]
        have hmf : memBool x xs = false := by
          cases hm : memBool x xs with
          | false => rfl
          | true =>
              obtain ⟨y, hy, hxy⟩ :=
                (List.any_eq_true (p := fun y => decide (x = y)) (l := xs)).mp hm
              exact False.elim (hx_nin ((of_decide_eq_true hxy) ▸ hy))
        rw [hmf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have ih' := ih hxs_nd
        dsimp only [clauseWidth] at ih'
        omega
  apply Nat.le_antisymm
  · refine cnfMaxLen_le_of_all fun c hc => ?_
    rw [← hcw_eq c (hnd c hc)]
    exact clauseWidth_le_cnfWidth hc
  · refine cnfWidth_le_of_all fun c hc => ?_
    rw [hcw_eq c (hnd c hc)]
    exact length_le_cnfMaxLen hc

/-- Restricting a CNF never increases `cnfMaxLen`. -/
theorem restrictedCNF_maxLen_le {n : Nat} (cnf : CNF n) (l : Lit n) :
    cnfMaxLen (restrictedCNF cnf l) ≤ cnfMaxLen cnf := by
  refine cnfMaxLen_le_of_all fun c' hc' => ?_
  obtain ⟨c, hc, _, rfl⟩ := mem_restrictedCNF_iff.mp hc'
  exact Nat.le_trans (List.length_filter_le _ _) (length_le_cnfMaxLen hc)

/-- Twin variable index `pcrVar l.var (!l.sign)` representing literal `l` in `pcrClausePoly`. -/
def pcrLitIdx {n : Nat} (l : Lit n) : Fin (2 * n) :=
  pcrVar l.var (!l.sign)

@[simp] private theorem pcrUnvar_pcrLitIdx {n : Nat} (l : Lit n) :
    pcrUnvar (pcrLitIdx l) = l.var :=
  pcrUnvar_pcrVar l.var (!l.sign)

@[simp] private theorem pcrPol_pcrLitIdx {n : Nat} (l : Lit n) :
    pcrPol (pcrLitIdx l) = !l.sign :=
  pcrPol_pcrVar l.var (!l.sign)

private theorem pcrLitIdx_negLit_ne {n : Nat} (l : Lit n) :
    pcrLitIdx (negLit l) ≠ pcrLitIdx l := by
  rcases l with ⟨v, (_ | _)⟩ <;> intro h <;> have hp := congrArg pcrPol h <;>
    simp [pcrLitIdx, negLit] at hp

private theorem eq_pcrLitIdx_or_negLit {n : Nat} {idx : Fin (2 * n)} {l : Lit n}
    (hv : pcrUnvar idx = l.var) :
    idx = pcrLitIdx l ∨ idx = pcrLitIdx (negLit l) := by
  have hrec := (pcrVar_pcrUnvar_pcrPol idx).symm
  rw [hv] at hrec
  rcases l with ⟨v, (_ | _)⟩ <;> cases hp : pcrPol idx
  · exact Or.inr (by simp [pcrLitIdx, negLit, hp] at hrec ⊢; exact hrec)
  · exact Or.inl (by simp [pcrLitIdx, negLit, hp] at hrec ⊢; exact hrec)
  · exact Or.inl (by simp [pcrLitIdx, negLit, hp] at hrec ⊢; exact hrec)
  · exact Or.inr (by simp [pcrLitIdx, negLit, hp] at hrec ⊢; exact hrec)

/-- `PCR` restriction algebra homomorphism setting literal `l = true`
(`X (pcrLitIdx l) ↦ 0`, `X (pcrLitIdx (negLit l)) ↦ 1`). -/
noncomputable def restrictPCRHom (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin (2 * n)) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.aeval fun idx =>
    if idx = pcrLitIdx l then 0
    else if idx = pcrLitIdx (negLit l) then 1
    else MvPolynomial.X idx

private theorem restrictPCRHom_X_zero (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    restrictPCRHom R l (MvPolynomial.X (pcrLitIdx l)) = 0 := by
  simp [restrictPCRHom]

private theorem restrictPCRHom_X_one (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    restrictPCRHom R l (MvPolynomial.X (pcrLitIdx (negLit l))) = 1 := by
  simp [restrictPCRHom, pcrLitIdx_negLit_ne l]

private theorem restrictPCRHom_X_other (R : Type) [CommRing R] {n : Nat} (l : Lit n)
    {idx : Fin (2 * n)} (h : pcrUnvar idx ≠ l.var) :
    restrictPCRHom R l (MvPolynomial.X idx) = MvPolynomial.X idx := by
  have h1 : idx ≠ pcrLitIdx l := fun e => h (by rw [e, pcrUnvar_pcrLitIdx])
  have h2 : idx ≠ pcrLitIdx (negLit l) := fun e => h (by rw [e, pcrUnvar_pcrLitIdx, negLit_var])
  simp [restrictPCRHom, h1, h2]

private theorem restrictPCRHom_pcrClausePoly_mem (R : Type) [CommRing R] {n : Nat}
    {c : Clause n} {l : Lit n} (hl : l ∈ c) :
    restrictPCRHom R l (pcrClausePoly R c) = 0 := by
  dsimp only [pcrClausePoly]
  induction c with
  | nil => cases hl
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rcases List.mem_cons.mp hl with rfl | htl
      · rw [show pcrVar l.var (!l.sign) = pcrLitIdx l from rfl, restrictPCRHom_X_zero, zero_mul]
      · rw [ih htl, mul_zero]

private theorem restrictPCRHom_pcrClausePoly_notMem (R : Type) [CommRing R] {n : Nat}
    {c : Clause n} {l : Lit n} (hnl : l ∉ c) :
    restrictPCRHom R l (pcrClausePoly R c) =
      pcrClausePoly R (c.filter fun x => decide (x ≠ negLit l)) := by
  dsimp only [pcrClausePoly]
  induction c with
  | nil => simp
  | cons x xs ih =>
      have hnl_xs : l ∉ xs := fun h => hnl (List.mem_cons_of_mem _ h)
      have hx_ne_l : x ≠ l := fun h => hnl (h ▸ List.mem_cons_self)
      simp only [List.map_cons, List.prod_cons, map_mul, List.filter_cons]
      by_cases hx_neg : x = negLit l
      · subst hx_neg
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        change restrictPCRHom R l (MvPolynomial.X (pcrLitIdx (negLit l))) * _ = _
        rw [restrictPCRHom_X_one, one_mul, ih hnl_xs]
      · simp only [decide_eq_true hx_neg, ↓reduceIte, List.map_cons, List.prod_cons]
        have hvar : pcrUnvar (pcrVar x.var (!x.sign)) ≠ l.var := by
          rw [pcrUnvar_pcrVar]
          intro hv
          rcases x with ⟨vx, sx⟩; rcases l with ⟨vl, sl⟩
          dsimp only at hv; subst hv
          cases sx <;> cases sl
          · exact hx_ne_l rfl
          · exact hx_neg rfl
          · exact hx_neg rfl
          · exact hx_ne_l rfl
        rw [restrictPCRHom_X_other R l hvar, ih hnl_xs]

private theorem restrictPCRHom_twinBoolAx (R : Type) [CommRing R] {n : Nat}
    (l : Lit n) (u : Fin n) :
    restrictPCRHom R l (twinBoolAx R u) = if u = l.var then 0 else twinBoolAx R u := by
  by_cases hu : u = l.var
  · subst hu
    simp only [↓reduceIte, twinBoolAx, map_sub, map_add, map_one]
    cases hs : l.sign
    · have hT : pcrVar l.var true = pcrLitIdx l := by simp [pcrLitIdx, hs]
      have hF : pcrVar l.var false = pcrLitIdx (negLit l) := by simp [pcrLitIdx, negLit, hs]
      rw [hT, hF, restrictPCRHom_X_zero, restrictPCRHom_X_one]; ring
    · have hF : pcrVar l.var false = pcrLitIdx l := by simp [pcrLitIdx, hs]
      have hT : pcrVar l.var true = pcrLitIdx (negLit l) := by simp [pcrLitIdx, negLit, hs]
      rw [hT, hF, restrictPCRHom_X_one, restrictPCRHom_X_zero]; ring
  · simp only [hu, ↓reduceIte, twinBoolAx, map_sub, map_add, map_one]
    rw [restrictPCRHom_X_other R l (by simpa using hu),
      restrictPCRHom_X_other R l (by simpa using hu)]

private theorem restrictPCRHom_boolStep (R : Type) [CommRing R] {n : Nat}
    (l : Lit n) (idx : Fin (2 * n)) :
    restrictPCRHom R l (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) =
      if pcrUnvar idx = l.var then 0 else MvPolynomial.X idx ^ 2 - MvPolynomial.X idx := by
  by_cases hv : pcrUnvar idx = l.var
  · simp only [hv, ↓reduceIte, map_sub, map_pow]
    rcases eq_pcrLitIdx_or_negLit hv with rfl | rfl
    · rw [restrictPCRHom_X_zero]; ring
    · rw [restrictPCRHom_X_one]; ring
  · simp only [hv, ↓reduceIte, map_sub, map_pow, restrictPCRHom_X_other R l hv]

/-- Indexing a clause axiom `j < cnf.length` in `pcrAxioms R cnf`. -/
theorem pcrAxioms_clause_getD (R : Type) [CommRing R] {n : Nat}
    (cnf : CNF n) {j : Nat} (hj : j < cnf.length) :
    (pcrAxioms R cnf).getD j 0 = pcrClausePoly R cnf[j] := by
  dsimp only [pcrAxioms]
  have hj_map : j < (cnf.map (pcrClausePoly R)).length := by simp [hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_map,
    List.getElem?_eq_getElem hj_map, List.getElem_map, Option.getD_some]

/-- Indexing a twin complementary axiom `cnf.length + u.val` in `pcrAxioms R cnf`. -/
theorem pcrAxioms_twin_getD (R : Type) [CommRing R] {n : Nat}
    (cnf : CNF n) (u : Fin n) :
    (pcrAxioms R cnf).getD (cnf.length + u.val) 0 = twinBoolAx R u := by
  dsimp only [pcrAxioms]
  have hge : (cnf.map (pcrClausePoly R)).length ≤ cnf.length + u.val := by simp
  have hlt : u.val < ((List.finRange n).map (twinBoolAx R)).length := by simp [u.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt,
    List.getElem_map, List.getElem_finRange, Option.getD_some]
  rfl

private def restrictPCRStep {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (l : Lit n) (prevLen : Nat) : PCStep R (2 * n) → PCStep R (2 * n)
  | .axiomStep j =>
      if hj : j < cnf.length then
        let c := cnf[j]
        if l ∈ c then .lincomb 0 0 0 0
        else
          let c' := c.filter (fun x => decide (x ≠ negLit l))
          .axiomStep ((restrictedCNF cnf l).idxOf c')
      else if hj2 : j < cnf.length + n then
        let u : Fin n := ⟨j - cnf.length, by omega⟩
        if u = l.var then .lincomb 0 0 0 0
        else .axiomStep ((restrictedCNF cnf l).length + u.val)
      else .lincomb 0 0 0 0
  | .boolStep idx =>
      if pcrUnvar idx = l.var then .lincomb 0 0 0 0 else .boolStep idx
  | .lincomb a i₁ b i₂ =>
      let j₁ := if i₁ < prevLen then i₁ + 1 else 0
      let j₂ := if i₂ < prevLen then i₂ + 1 else 0
      .lincomb a j₁ b j₂
  | .mulVar i idx =>
      if i < prevLen then
        if idx = pcrLitIdx l then .lincomb 0 0 0 0
        else if idx = pcrLitIdx (negLit l) then .lincomb 1 (i + 1) 0 0
        else .mulVar (i + 1) idx
      else .lincomb 0 0 0 0

private def restrictPCRStepsLoop {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (l : Lit n) : Nat → List (PCStep R (2 * n)) → List (PCStep R (2 * n))
  | _, [] => []
  | prevLen, s :: ss =>
      restrictPCRStep cnf l prevLen s :: restrictPCRStepsLoop cnf l (prevLen + 1) ss

private theorem restrictPCRStepsLoop_spec {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (l : Lit n) :
    ∀ (ss : List (PCStep R (2 * n))) (origAcc : List (MvPolynomial (Fin (2 * n)) R)),
      pcLinesAux (pcrAxioms R (restrictedCNF cnf l))
        (0 :: origAcc.map (restrictPCRHom R l))
        (restrictPCRStepsLoop cnf l origAcc.length ss) =
      0 :: (pcLinesAux (pcrAxioms R cnf) origAcc ss).map (restrictPCRHom R l) := by
  intro ss
  induction ss with
  | nil => intro origAcc; rfl
  | cons s ss ih =>
      intro origAcc
      let accR := (0 : MvPolynomial (Fin (2 * n)) R) :: origAcc.map (restrictPCRHom R l)
      have hzero : accR.getD 0 0 = 0 := rfl
      have hget : ∀ i : Nat, i < origAcc.length →
          accR.getD (i + 1) 0 = restrictPCRHom R l (origAcc.getD i 0) := by
        intro i hi
        have hi_map : i < (origAcc.map (restrictPCRHom R l)).length := by simp [hi]
        dsimp only [accR]
        rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hi_map, List.getElem_map, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hstep_eq : pcEvalStep (pcrAxioms R (restrictedCNF cnf l)) accR
          (restrictPCRStep cnf l origAcc.length s) =
          restrictPCRHom R l (pcEvalStep (pcrAxioms R cnf) origAcc s) := by
        cases s with
        | axiomStep j =>
            dsimp only [restrictPCRStep, pcEvalStep]
            by_cases hj : j < cnf.length
            · simp only [hj, ↓reduceDIte]
              rw [pcrAxioms_clause_getD R cnf hj]
              by_cases hlc : l ∈ cnf[j]
              · simp only [hlc, ↓reduceIte, pcEvalStep, zero_smul, add_zero,
                  restrictPCRHom_pcrClausePoly_mem R hlc]
              · simp only [hlc, ↓reduceIte, pcEvalStep, restrictPCRHom_pcrClausePoly_notMem R hlc]
                let c' := cnf[j].filter (fun x => decide (x ≠ negLit l))
                have hc'_mem : c' ∈ restrictedCNF cnf l :=
                  mem_restrictedCNF_iff.mpr ⟨cnf[j], List.getElem_mem hj, hlc, rfl⟩
                have hidx_lt : (restrictedCNF cnf l).idxOf c' < (restrictedCNF cnf l).length :=
                  List.idxOf_lt_length_of_mem hc'_mem
                rw [pcrAxioms_clause_getD R (restrictedCNF cnf l) hidx_lt,
                  List.getElem_idxOf hidx_lt]
            · simp only [hj, ↓reduceDIte]
              by_cases hj2 : j < cnf.length + n
              · simp only [hj2, ↓reduceDIte]
                let u : Fin n := ⟨j - cnf.length, by omega⟩
                have hj_eq : j = cnf.length + u.val := by dsimp only [u]; omega
                conv_rhs => rw [hj_eq, pcrAxioms_twin_getD R cnf u, restrictPCRHom_twinBoolAx R l u]
                dsimp only [u]
                by_cases hu : (⟨j - cnf.length, by omega⟩ : Fin n) = l.var
                · simp [hu, pcEvalStep]
                · simp only [hu, ↓reduceIte, pcEvalStep]
                  exact pcrAxioms_twin_getD R (restrictedCNF cnf l) ⟨j - cnf.length, by omega⟩
              · simp only [hj2, ↓reduceDIte, pcEvalStep, zero_smul, add_zero]
                have hge : (pcrAxioms R cnf).length ≤ j := by
                  simp only [pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                  omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
                  map_zero]
        | boolStep idx =>
            dsimp only [restrictPCRStep, pcEvalStep]
            rw [restrictPCRHom_boolStep R l idx]
            split_ifs <;> simp [pcEvalStep]
        | lincomb a i₁ b i₂ =>
            dsimp only [restrictPCRStep, pcEvalStep]
            rw [map_add, map_smul, map_smul]
            congr 1
            · by_cases h1 : i₁ < origAcc.length
              · simp only [h1, ↓reduceIte, hget i₁ h1]
              · simp only [h1, ↓reduceIte, hzero, smul_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt h1), Option.getD_none, map_zero]
            · by_cases h2 : i₂ < origAcc.length
              · simp only [h2, ↓reduceIte, hget i₂ h2]
              · simp only [h2, ↓reduceIte, hzero, smul_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt h2), Option.getD_none, map_zero]
        | mulVar i idx =>
            dsimp only [restrictPCRStep, pcEvalStep]
            by_cases hi : i < origAcc.length
            · simp only [hi, ↓reduceIte]
              rw [map_mul]
              by_cases h0 : idx = pcrLitIdx l
              · simp only [h0, ↓reduceIte, pcEvalStep, zero_smul, add_zero,
                  restrictPCRHom_X_zero, zero_mul]
              · simp only [h0, ↓reduceIte]
                by_cases h1 : idx = pcrLitIdx (negLit l)
                · simp only [h1, ↓reduceIte, pcEvalStep, one_smul, zero_smul, add_zero,
                    hget i hi, restrictPCRHom_X_one, one_mul]
                · simp only [h1, ↓reduceIte, pcEvalStep, hget i hi]
                  have hvar : pcrUnvar idx ≠ l.var := by
                    intro hv
                    rcases eq_pcrLitIdx_or_negLit hv with h | h
                    · exact h0 h
                    · exact h1 h
                  rw [restrictPCRHom_X_other R l hvar]
            · simp only [hi, ↓reduceIte, pcEvalStep, zero_smul, add_zero,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                Option.getD_none, mul_zero, map_zero]
      dsimp only [restrictPCRStepsLoop, pcLinesAux]
      rw [hstep_eq]
      have hacc_next : accR ++ [restrictPCRHom R l (pcEvalStep (pcrAxioms R cnf) origAcc s)] =
          0 :: (origAcc ++ [pcEvalStep (pcrAxioms R cnf) origAcc s]).map (restrictPCRHom R l) := by
        simp [accR]
      rw [hacc_next]
      have hlen_next : origAcc.length + 1 =
          (origAcc ++ [pcEvalStep (pcrAxioms R cnf) origAcc s]).length := by simp
      rw [hlen_next, ih]

/-- Restrict a `PCRProof R cnf` under literal `l = true` into a
`PCRProof R (restrictedCNF cnf l)`. -/
noncomputable def restrictPCRProof {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (l : Lit n) (π : PCRProof R cnf) :
    PCRProof R (restrictedCNF cnf l) where
  steps := .lincomb 0 0 0 0 :: restrictPCRStepsLoop cnf l 0 π.steps
  last_one := by
    have hlines : pcLines (pcrAxioms R (restrictedCNF cnf l))
        (.lincomb 0 0 0 0 :: restrictPCRStepsLoop cnf l 0 π.steps) =
        0 :: (pcLines (pcrAxioms R cnf) π.steps).map (restrictPCRHom R l) := by
      dsimp only [pcLines, pcLinesAux, pcEvalStep]
      simp only [zero_smul, add_zero]
      simpa using restrictPCRStepsLoop_spec (R := R) cnf l π.steps []
    rw [hlines]
    have hne : pcLines (pcrAxioms R cnf) π.steps ≠ [] := by
      intro hnil; have h := π.last_one; rw [hnil] at h; simp at h
    have hne_map : (pcLines (pcrAxioms R cnf) π.steps).map (restrictPCRHom R l) ≠ [] :=
      fun h => hne (List.map_eq_nil_iff.mp h)
    rw [show (0 :: (pcLines (pcrAxioms R cnf) π.steps).map (restrictPCRHom R l)) =
        [0] ++ (pcLines (pcrAxioms R cnf) π.steps).map (restrictPCRHom R l) from rfl,
      List.getLast?_append_of_ne_nil _ hne_map, List.getLast?_map, π.last_one]
    simp

private theorem restrictPCRProof_lines {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (l : Lit n) (π : PCRProof R cnf) :
    pcLines (pcrAxioms R (restrictedCNF cnf l)) (restrictPCRProof l π).steps =
      0 :: (pcLines (pcrAxioms R cnf) π.steps).map (restrictPCRHom R l) := by
  dsimp only [restrictPCRProof, pcLines, pcLinesAux, pcEvalStep]
  simp only [zero_smul, add_zero]
  simpa using restrictPCRStepsLoop_spec (R := R) cnf l π.steps []

/-! ## Section 2: Active Variables, Fat Monomials, & Pigeonhole Hit Counting -/

/-- Predicate that every `PCR` variable in `p.support` has underlying variable in `S`. -/
def PolyVarsIn {R : Type} [CommRing R] {n : Nat}
    (S : List (Fin n)) (p : MvPolynomial (Fin (2 * n)) R) : Prop :=
  ∀ μ ∈ p.support, ∀ idx ∈ μ.support, pcrUnvar idx ∈ S

/-- Predicate that every polynomial in `lines` satisfies `PolyVarsIn S`. -/
def LinesVarsIn {R : Type} [CommRing R] {n : Nat}
    (S : List (Fin n)) (lines : List (MvPolynomial (Fin (2 * n)) R)) : Prop :=
  ∀ p ∈ lines, PolyVarsIn S p

private def eraseTwinIdx {n : Nat} (target : Fin (2 * n)) (μ : Fin (2 * n) →₀ Nat) :
    Fin (2 * n) →₀ Nat :=
  Finsupp.filter (fun i => i ≠ target) μ

private theorem restrictPCRHom_monomial {R : Type} [CommRing R] {n : Nat}
    (l : Lit n) (μ : Fin (2 * n) →₀ Nat) (c : R) :
    restrictPCRHom R l (MvPolynomial.monomial μ c) =
      if pcrLitIdx l ∈ μ.support then 0
      else MvPolynomial.monomial (eraseTwinIdx (pcrLitIdx (negLit l)) μ) c := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : restrictPCRHom R l (MvPolynomial.C c) = MvPolynomial.C c := by simp [restrictPCRHom]
  rw [hC, Finsupp.prod, map_prod]
  by_cases h0 : pcrLitIdx l ∈ μ.support
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < μ (pcrLitIdx l) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
    have hfac0 : (restrictPCRHom R l (MvPolynomial.X (pcrLitIdx l))) ^ μ (pcrLitIdx l) = 0 := by
      rw [restrictPCRHom_X_zero, zero_pow (Nat.ne_of_gt hpos)]
    rw [Finset.prod_eq_zero h0 (by simpa using hfac0), mul_zero]
  · simp only [h0, ↓reduceIte]
    let μ' := eraseTwinIdx (pcrLitIdx (negLit l)) μ
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    have hsub : μ'.support ⊆ μ.support := by
      intro idx hidx
      dsimp only [μ', eraseTwinIdx] at hidx
      rw [Finsupp.support_filter] at hidx
      exact (Finset.mem_filter.mp hidx).1
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun idx hidx => ?_
      have hidx' : idx ∈ μ.support.filter (fun i => i ≠ pcrLitIdx (negLit l)) := by
        dsimp only [μ', eraseTwinIdx] at hidx
        rwa [Finsupp.support_filter] at hidx
      have hfilt := Finset.mem_filter.mp hidx'
      have hne0 : idx ≠ pcrLitIdx l := fun e => h0 (e ▸ hfilt.1)
      have hne1 : idx ≠ pcrLitIdx (negLit l) := hfilt.2
      have hX : restrictPCRHom R l (MvPolynomial.X idx) = MvPolynomial.X idx := by
        simp [restrictPCRHom, hne0, hne1]
      have hexp : μ' idx = μ idx :=
        Finsupp.filter_apply_pos (fun i => i ≠ pcrLitIdx (negLit l)) μ hne1
      rw [map_pow, hX, hexp]
    · intro idx hidx hnot
      have hne0 : idx ≠ pcrLitIdx l := fun e => h0 (e ▸ hidx)
      have heq1 : idx = pcrLitIdx (negLit l) := by
        by_contra hne1
        apply hnot
        dsimp only [μ', eraseTwinIdx]
        rw [Finsupp.support_filter]
        exact Finset.mem_filter.mpr ⟨hidx, hne1⟩
      subst heq1
      simp [restrictPCRHom_X_one]

private theorem restrictPCRHom_support_subset {R : Type} [CommRing R] {n : Nat}
    (l : Lit n) (p : MvPolynomial (Fin (2 * n)) R) :
    (restrictPCRHom R l p).support ⊆
      (p.support.filter fun μ => pcrLitIdx l ∉ μ.support).image
        (eraseTwinIdx (pcrLitIdx (negLit l))) := by
  intro ν hν
  nth_rw 1 [MvPolynomial.as_sum p] at hν
  rw [map_sum] at hν
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hν
  obtain ⟨μ, hμ, hνμ⟩ := Finset.mem_biUnion.mp hmem
  rw [restrictPCRHom_monomial] at hνμ
  by_cases h0 : pcrLitIdx l ∈ μ.support
  · simp [h0] at hνμ
  · simp only [h0, ↓reduceIte] at hνμ
    have hν_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hνμ)
    exact Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμ, h0⟩, hν_eq.symm⟩

private theorem polyVarsIn_restrictPCRHom {R : Type} [CommRing R] {n : Nat}
    {S : List (Fin n)} {p : MvPolynomial (Fin (2 * n)) R} (l : Lit n)
    (hS : PolyVarsIn S p) :
    PolyVarsIn (S.filter fun v => decide (v ≠ l.var)) (restrictPCRHom R l p) := by
  intro ν hν idx hidx
  have hmem := restrictPCRHom_support_subset l p hν
  obtain ⟨μ, hμ_filt, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hμ, hnl⟩ := Finset.mem_filter.mp hμ_filt
  have hidx_filt : idx ∈ μ.support.filter (fun i => i ≠ pcrLitIdx (negLit l)) := by
    dsimp only [eraseTwinIdx] at hidx
    rwa [Finsupp.support_filter] at hidx
  obtain ⟨hidx_μ, hne1⟩ := Finset.mem_filter.mp hidx_filt
  have hne0 : idx ≠ pcrLitIdx l := fun e => hnl (e ▸ hidx_μ)
  have hvar_ne : pcrUnvar idx ≠ l.var := by
    intro hv
    rcases eq_pcrLitIdx_or_negLit hv with h | h
    · exact hne0 h
    · exact hne1 h
  exact List.mem_filter.mpr ⟨hS μ hμ idx hidx_μ, decide_eq_true hvar_ne⟩

/-- Restricting a `PCRProof` by `l` removes `l.var` from active variables `S`. -/
theorem linesVarsIn_restrictPCRProof {R : Type} [CommRing R] {n : Nat}
    {S : List (Fin n)} {cnf : CNF n} (l : Lit n) {π : PCRProof R cnf}
    (hVars : LinesVarsIn S (pcLines (pcrAxioms R cnf) π.steps)) :
    LinesVarsIn (S.filter fun v => decide (v ≠ l.var))
      (pcLines (pcrAxioms R (restrictedCNF cnf l)) (restrictPCRProof l π).steps) := by
  rw [restrictPCRProof_lines]
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmap
  · intro μ hμ; simp at hμ
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmap
    exact polyVarsIn_restrictPCRHom l (hVars p hp)

/-- Monomials of `p` mentioning strictly more than `d` distinct `PCR` variables. -/
noncomputable def fatMonos {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) (d : Nat) : Finset (Fin (2 * n) →₀ Nat) :=
  p.support.filter fun μ => d < μ.support.card

/-- Number of fat monomials (`> d` distinct `PCR` variables) in `p`. -/
noncomputable def fatLineCount {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) (d : Nat) : Nat :=
  (fatMonos p d).card

/-- Number of fat monomials of `p` containing `PCR` variable `idx`. -/
noncomputable def lineVarHits {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) (d : Nat) (idx : Fin (2 * n)) : Nat :=
  ((fatMonos p d).filter fun μ => idx ∈ μ.support).card

/-- Total count of fat monomials summed across `lines`. -/
noncomputable def fatMonoSum {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin (2 * n)) R)) (d : Nat) : Nat :=
  (lines.map fun p => fatLineCount p d).sum

/-- Total number of fat monomials across `lines` containing `idx`. -/
noncomputable def pcrVarHits {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin (2 * n)) R)) (d : Nat) (idx : Fin (2 * n)) : Nat :=
  (lines.map fun p => lineVarHits p d idx).sum

private theorem fatLineCount_le_polySize {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) (d : Nat) :
    fatLineCount p d ≤ polySize p :=
  Finset.card_filter_le _ _

/-- Total fat-monomial count across a `PCRProof` is strictly less than `π.size`. -/
theorem fatMonoSum_lt_pcrSize {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (π : PCRProof R cnf) (d : Nat) :
    fatMonoSum (pcLines (pcrAxioms R cnf) π.steps) d < π.size := by
  dsimp only [fatMonoSum, PCProof.size]
  have hle : ∀ ls : List (MvPolynomial (Fin (2 * n)) R),
      (ls.map fun p => fatLineCount p d).sum ≤ (ls.map polySize).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (fatLineCount_le_polySize p d) ih
  exact Nat.lt_succ_of_le (hle (pcLines (pcrAxioms R cnf) π.steps))

/-- No monomial over `Fin (2 * n)` can mention more than `2 * n` distinct variables. -/
theorem fatMonoSum_two_mul_eq_zero {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin (2 * n)) R)) :
    fatMonoSum lines (2 * n) = 0 := by
  have hline : ∀ p : MvPolynomial (Fin (2 * n)) R, fatLineCount p (2 * n) = 0 := by
    intro p
    dsimp only [fatLineCount, fatMonos]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ hgt
    have hle : μ.support.card ≤ 2 * n := by
      calc μ.support.card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * n := by simp
    omega
  dsimp only [fatMonoSum]
  induction lines with
  | nil => rfl
  | cons p ps ih => simp [hline p, ih]

private theorem eraseTwinIdx_support_subset {n : Nat} (target : Fin (2 * n))
    (μ : Fin (2 * n) →₀ Nat) :
    (eraseTwinIdx target μ).support ⊆ μ.support := by
  intro idx hidx
  dsimp only [eraseTwinIdx] at hidx
  rw [Finsupp.support_filter] at hidx
  exact (Finset.mem_filter.mp hidx).1

private theorem fatLineCount_restrictPCRHom_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) (d : Nat) (l : Lit n) :
    fatLineCount (restrictPCRHom R l p) d + lineVarHits p d (pcrLitIdx l) ≤ fatLineCount p d := by
  have hsub : fatMonos (restrictPCRHom R l p) d ⊆
      ((fatMonos p d).filter fun μ => pcrLitIdx l ∉ μ.support).image
        (eraseTwinIdx (pcrLitIdx (negLit l))) := by
    intro ν hν
    obtain ⟨hν_supp, hν_fat⟩ := Finset.mem_filter.mp hν
    obtain ⟨μ, hμ_filt, rfl⟩ := Finset.mem_image.mp (restrictPCRHom_support_subset l p hν_supp)
    obtain ⟨hμ_supp, hnl⟩ := Finset.mem_filter.mp hμ_filt
    have hcard_le := Finset.card_le_card (eraseTwinIdx_support_subset (pcrLitIdx (negLit l)) μ)
    have hμ_fat : d < μ.support.card := Nat.lt_of_lt_of_le hν_fat hcard_le
    exact Finset.mem_image.mpr ⟨μ,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hμ_supp, hμ_fat⟩, hnl⟩, rfl⟩
  have hcard1 : fatLineCount (restrictPCRHom R l p) d ≤
      ((fatMonos p d).filter fun μ => pcrLitIdx l ∉ μ.support).card :=
    Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hpart := Finset.card_filter_add_card_filter_not
    (s := fatMonos p d) (p := fun μ => pcrLitIdx l ∈ μ.support)
  dsimp only [fatLineCount, lineVarHits] at hcard1 ⊢
  omega

/-- Restricting `π` by `l` eliminates at least `pcrVarHits ... (pcrLitIdx l)` fat monomials. -/
theorem fatMonoSum_restrictPCRProof_le {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (π : PCRProof R cnf) (d : Nat) (l : Lit n) :
    fatMonoSum (pcLines (pcrAxioms R (restrictedCNF cnf l)) (restrictPCRProof l π).steps) d +
      pcrVarHits (pcLines (pcrAxioms R cnf) π.steps) d (pcrLitIdx l) ≤
      fatMonoSum (pcLines (pcrAxioms R cnf) π.steps) d := by
  rw [restrictPCRProof_lines]
  dsimp only [fatMonoSum, pcrVarHits]
  have hf0 : fatLineCount (0 : MvPolynomial (Fin (2 * n)) R) d = 0 := by
    simp [fatLineCount, fatMonos]
  simp only [List.map_cons, List.sum_cons, hf0, Nat.zero_add]
  induction (pcLines (pcrAxioms R cnf) π.steps) with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := fatLineCount_restrictPCRHom_le p d l
      omega

private def allPCRVars {n : Nat} (S : List (Fin n)) : List (Fin (2 * n)) :=
  S.flatMap fun v => [pcrVar v true, pcrVar v false]

private theorem allPCRVars_length {n : Nat} (S : List (Fin n)) :
    (allPCRVars S).length = 2 * S.length := by
  dsimp only [allPCRVars]
  induction S with
  | nil => rfl
  | cons v vs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      dsimp only [List.length]; omega

/-- Pigeonhole averaging: some literal `l` with `l.var ∈ S` hits `(d + 1) / (2 * |S|)` of fat monomials. -/
theorem exists_heavy_pcr_lit {R : Type} [CommRing R] {n : Nat}
    {S : List (Fin n)} {lines : List (MvPolynomial (Fin (2 * n)) R)} {d : Nat}
    (hS_pos : 0 < S.length) (hVars : LinesVarsIn S lines)
    (_hfat : 0 < fatMonoSum lines d) :
    ∃ l : Lit n, l.var ∈ S ∧
      (d + 1) * fatMonoSum lines d ≤ 2 * S.length * pcrVarHits lines d (pcrLitIdx l) := by
  let V := allPCRVars S
  have hV_len : V.length = 2 * S.length := allPCRVars_length S
  have hV_ne : V ≠ [] := by
    cases S with
    | nil => simp at hS_pos
    | cons v vs => exact List.cons_ne_nil _ _
  have hp_bound : ∀ p ∈ lines,
      (d + 1) * fatLineCount p d ≤ (V.map fun idx => lineVarHits p d idx).sum := by
    intro p hp
    have hμ_cov : ∀ μ ∈ fatMonos p d,
        d + 1 ≤ (V.filter fun idx => decide (idx ∈ μ.support)).length := by
      intro μ hμ
      have hμ_supp := (Finset.mem_filter.mp hμ).1
      have hμ_fat : d + 1 ≤ μ.support.card := (Finset.mem_filter.mp hμ).2
      have hsub : μ.support ⊆ (V.filter fun idx => decide (idx ∈ μ.support)).toFinset := by
        intro idx hidx
        rw [List.mem_toFinset]
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hidx⟩
        dsimp only [V, allPCRVars]
        refine List.mem_flatMap.mpr ⟨pcrUnvar idx, hVars p hp μ hμ_supp idx hidx, ?_⟩
        have hrec := (pcrVar_pcrUnvar_pcrPol idx).symm
        cases hp_idx : pcrPol idx
        · rw [hp_idx] at hrec; rw [hrec]; simp
        · rw [hp_idx] at hrec; rw [hrec]; simp
      calc d + 1 ≤ μ.support.card := hμ_fat
        _ ≤ (V.filter fun idx => decide (idx ∈ μ.support)).toFinset.card := Finset.card_le_card hsub
        _ ≤ (V.filter fun idx => decide (idx ∈ μ.support)).length := List.toFinset_card_le _
    have hswap : ∀ (ms : List (Fin (2 * n) →₀ Nat)),
        (V.map fun idx => (ms.filter fun μ => decide (idx ∈ μ.support)).length).sum =
          (ms.map fun μ => (V.filter fun idx => decide (idx ∈ μ.support)).length).sum := by
      intro ms
      induction ms with
      | nil =>
          simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
          induction V with
          | nil => rfl
          | cons _ _ ihv => simp [ihv]
      | cons m ms ihm =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          have hsp : ∀ vs : List (Fin (2 * n)),
              (vs.map fun idx =>
                ((if decide (idx ∈ m.support) then
                    m :: ms.filter (fun μ => decide (idx ∈ μ.support))
                  else ms.filter (fun μ => decide (idx ∈ μ.support)))).length).sum =
              (vs.filter fun idx => decide (idx ∈ m.support)).length +
                (vs.map fun idx => (ms.filter fun μ => decide (idx ∈ μ.support)).length).sum := by
            intro vs
            induction vs with
            | nil => rfl
            | cons v vs ihv =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                by_cases hvm : v ∈ m.support
                · simp only [decide_eq_true hvm, ↓reduceIte, List.length_cons, ihv]; omega
                · simp only [decide_eq_false hvm, Bool.false_eq_true, ↓reduceIte, ihv]; omega
          rw [hsp V, ihm]
    let ms := (fatMonos p d).toList
    have hms_nd : ms.Nodup := Finset.nodup_toList _
    have hhits_eq : ∀ idx : Fin (2 * n),
        lineVarHits p d idx = (ms.filter fun μ => decide (idx ∈ μ.support)).length := by
      intro idx
      dsimp only [lineVarHits, ms]
      rw [← List.toFinset_card_of_nodup (hms_nd.filter _)]
      congr 1; ext μ
      dsimp only [ms]
      simp [List.mem_filter, Finset.mem_toList]
    have h1 : (d + 1) * ms.length ≤
        (ms.map fun μ => (V.filter fun idx => decide (idx ∈ μ.support)).length).sum := by
      suffices hgen : ∀ lms : List (Fin (2 * n) →₀ Nat),
          (∀ μ ∈ lms, d + 1 ≤ (V.filter fun idx => decide (idx ∈ μ.support)).length) →
          (d + 1) * lms.length ≤
            (lms.map fun μ => (V.filter fun idx => decide (idx ∈ μ.support)).length).sum from
        hgen ms (fun μ hμ => hμ_cov μ (Finset.mem_toList.mp hμ))
      intro lms hall
      induction lms with
      | nil => simp
      | cons μ μs ihμ =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
          have ha := hall μ (by simp)
          have hb := ihμ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          omega
    have hms_len : ms.length = fatLineCount p d := Finset.length_toList _
    rw [hms_len, ← hswap ms] at h1
    refine Nat.le_trans h1 ?_
    exact le_of_eq (congrArg List.sum (List.map_congr_left fun idx _ => (hhits_eq idx).symm))
  have htot_sum : (d + 1) * fatMonoSum lines d ≤
      (V.map fun idx => pcrVarHits lines d idx).sum := by
    suffices hgen : ∀ ls : List (MvPolynomial (Fin (2 * n)) R),
        (∀ p ∈ ls, (d + 1) * fatLineCount p d ≤ (V.map fun idx => lineVarHits p d idx).sum) →
        (d + 1) * (ls.map fun p => fatLineCount p d).sum ≤
          (V.map fun idx => (ls.map fun p => lineVarHits p d idx).sum).sum from
      hgen lines hp_bound
    intro ls
    induction ls with
    | nil =>
        intro _
        simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
        exact Nat.zero_le _
    | cons p ps ih =>
        intro hpb
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        have hp1 := hpb p (by simp)
        have hp2 := ih (fun q hq => hpb q (List.mem_cons_of_mem _ hq))
        have hadd : ∀ vs : List (Fin (2 * n)),
            (vs.map fun idx => lineVarHits p d idx +
              (ps.map fun q => lineVarHits q d idx).sum).sum =
            (vs.map fun idx => lineVarHits p d idx).sum +
              (vs.map fun idx => (ps.map fun q => lineVarHits q d idx).sum).sum := by
          intro vs
          induction vs with
          | nil => rfl
          | cons v vs ihv => simp only [List.map_cons, List.sum_cons, ihv]; omega
        rw [hadd V]
        omega
  have hex_max : ∀ (vs : List (Fin (2 * n))), vs ≠ [] → (f : Fin (2 * n) → Nat) →
      ∃ idx ∈ vs, ∀ j ∈ vs, f j ≤ f idx := by
    intro vs hne f
    induction vs with
    | nil => exact False.elim (hne rfl)
    | cons v vs ih =>
        cases vs with
        | nil => exact ⟨v, by simp, fun j hj => by rw [List.mem_singleton.mp hj]⟩
        | cons w ws =>
            obtain ⟨u, hu_mem, hu_max⟩ := ih (List.cons_ne_nil _ _)
            by_cases hvu : f v ≤ f u
            · exact ⟨u, List.mem_cons_of_mem _ hu_mem, fun j hj => by
                rcases List.mem_cons.mp hj with rfl | htl
                · exact hvu
                · exact hu_max j htl⟩
            · exact ⟨v, by simp, fun j hj => by
                rcases List.mem_cons.mp hj with rfl | htl
                · exact Nat.le_refl _
                · exact Nat.le_trans (hu_max j htl) (by omega)⟩
  have hsum_le_mul : ∀ (vs : List (Fin (2 * n))) (K : Nat) (f : Fin (2 * n) → Nat),
      (∀ j ∈ vs, f j ≤ K) → (vs.map f).sum ≤ vs.length * K := by
    intro vs K f hf
    induction vs with
    | nil => simp
    | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
          Nat.add_comm (vs.length * K) K]
        exact Nat.add_le_add (hf v (by simp))
          (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))
  obtain ⟨idx, hidx_V, hidx_max⟩ := hex_max V hV_ne (fun i => pcrVarHits lines d i)
  have hidx_ge := hsum_le_mul V (pcrVarHits lines d idx) (fun i => pcrVarHits lines d i) hidx_max
  have hge := Nat.le_trans htot_sum hidx_ge
  rw [hV_len] at hge
  let l : Lit n := ⟨pcrUnvar idx, !pcrPol idx⟩
  have hl_idx : pcrLitIdx l = idx := by
    dsimp only [pcrLitIdx, l]
    simp [Bool.not_not]
  have hl_S : l.var ∈ S := by
    dsimp only [V, allPCRVars] at hidx_V
    obtain ⟨v, hvS, hpair⟩ := List.mem_flatMap.mp hidx_V
    rcases List.mem_cons.mp hpair with rfl | h2
    · simpa [l] using hvS
    · obtain rfl := List.mem_singleton.mp h2; simpa [l] using hvS
  rw [← hl_idx] at hge
  exact ⟨l, hl_S, hge⟩

/-! ## Section 3: Fat-Free `PCR` Multilinearization -/

/-- Left prefix indexing `getD` on `xs ++ ys` when `k < xs.length`. -/
theorem list_getD_append_left_local {α : Type*} (d : α) {xs ys : List α} {k : Nat}
    (hk : k < xs.length) : (xs ++ ys).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

/-- Boundary indexing `(xs ++ y :: ys).getD xs.length d = y`. -/
theorem list_getD_append_cons_local {α : Type*} (d : α) (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys).getD xs.length d = y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Upper bound on `xs.foldl max a` when `a ≤ M` and all `x ∈ xs` satisfy `x ≤ M`. -/
theorem list_foldl_max_all_le_local (xs : List Nat) {M a : Nat} (ha : a ≤ M)
    (h : ∀ x ∈ xs, x ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x rest ih =>
      exact ih (max_le ha (h x List.mem_cons_self)) (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_foldl_max_ge_local (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih => exact le_trans (le_max_left a x) (ih (max a x))

/-- Membership bound `x ≤ xs.foldl max a` for `x ∈ xs`. -/
theorem list_foldl_max_mem_local {xs : List Nat} {x a : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y rest ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_trans (le_max_right a x) (list_foldl_max_ge_local rest (max a x))
      · exact ih hrest

private theorem clampMono_support_eq {m : Nat} (μ : Fin m →₀ Nat) :
    (clampMono μ).support = μ.support := by
  ext i
  simp only [Finsupp.mem_support_iff, clampMono_apply]
  by_cases h : μ i = 0 <;> simp [h]

private theorem mlPoly_smul {R : Type} [CommRing R] {m : Nat}
    (c : R) (q : MvPolynomial (Fin m) R) :
    mlPoly (c • q) = c • mlPoly q := by
  dsimp only [mlPoly]
  rw [Finset.smul_sum]
  have hsub : (c • q).support ⊆ q.support := MvPolynomial.support_smul
  refine (Finset.sum_subset hsub fun μ _ hnot => ?_).trans ?_
  · rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]

private theorem polyDeg_mlPoly_le_of_fatZero {R : Type} [CommRing R] {n : Nat}
    {p : MvPolynomial (Fin (2 * n)) R} {d : Nat}
    (hf : fatLineCount p d = 0) : polyDeg (mlPoly p) ≤ d := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  rw [mlPoly_eq_sum] at hτ
  obtain ⟨μ, hμ, hτ_mon⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
  have hτ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ_mon)
  subst hτ_eq
  have hμ_le : μ.support.card ≤ d := by
    by_contra hgt
    have hmem : μ ∈ fatMonos p d := Finset.mem_filter.mpr ⟨hμ, Nat.lt_of_not_ge hgt⟩
    have hpos : 0 < fatLineCount p d := Finset.card_pos.mpr ⟨μ, hmem⟩
    omega
  have hsum_eq : (clampMono μ).sum (fun _ e => e) = (clampMono μ).support.card := by
    rw [Finsupp.sum]
    calc ∑ x ∈ (clampMono μ).support, clampMono μ x
        = ∑ _ ∈ (clampMono μ).support, 1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hnz := Finsupp.mem_support_iff.mp hx
          have hle := clampMono_le_one μ x
          omega
      _ = (clampMono μ).support.card := by simp
  rw [hsum_eq, clampMono_support_eq]
  exact hμ_le

/-- Degree bound along `algCore_pcEmitMulVars`: each emitted line has degree `≤ deg + vs.length`. -/
theorem algCore_pcEmitMulVars_deg_le {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (vs : List (Fin m)) (acc : List (MvPolynomial (Fin m) R)) (idx : Nat),
      idx < acc.length →
      ∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs),
        q ∈ acc ∨ polyDeg q ≤ polyDeg (acc.getD idx 0) + vs.length := by
  intro vs
  induction vs with
  | nil => intro acc _ _ q hq; exact Or.inl hq
  | cons v vs ih =>
      intro acc idx hidx q hq
      let p1 := MvPolynomial.X v * acc.getD idx 0
      let acc' := acc ++ [p1]
      have hp1_deg : polyDeg p1 ≤ polyDeg (acc.getD idx 0) + 1 := by
        dsimp only [p1, polyDeg]
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v) (acc.getD idx 0)
        have hx := polyDeg_X_le (R := R) v
        dsimp only [polyDeg] at hx
        omega
      have hp1_get : acc'.getD acc.length 0 = p1 := list_getD_append_cons_local 0 acc p1 []
      have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
      dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep] at hq
      rw [← hacc'_len] at hq
      rcases ih acc' acc.length (by simp [acc']) q hq with hq_acc' | hq_deg
      · rcases List.mem_append.mp hq_acc' with h0 | h1
        · exact Or.inl h0
        · rw [List.mem_singleton.mp h1]
          exact Or.inr (Nat.le_trans hp1_deg (by simp))
      · rw [hp1_get] at hq_deg
        exact Or.inr (by simp only [List.length_cons]; omega)

private noncomputable def emitReduceClauseMono {R : Type} [CommRing R] {m : Nat}
    (fuel : Nat) (vs : List (Fin m)) (curMono : Fin m →₀ Nat) (curIdx nextIdx : Nat) :
    List (PCStep R m) × Nat :=
  match fuel, vs with
  | 0, _ => ([], curIdx)
  | _ + 1, [] => ([], curIdx)
  | fuel + 1, v :: vs =>
      if curMono v ≥ 2 then
        let rest : Fin m →₀ Nat := curMono - Finsupp.single v (2 : Nat)
        let mvs := algCore_monoVars rest
        let st1 : List (PCStep R m) := .boolStep v :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) mvs
        let mulIdx := nextIdx + mvs.length
        let nextCur := mulIdx + 1
        let st2 : List (PCStep R m) := st1 ++ [.lincomb 1 curIdx (-1) mulIdx]
        let recRes := emitReduceClauseMono fuel (v :: vs) (curMono - Finsupp.single v (1 : Nat))
          nextCur (nextCur + 1)
        (st2 ++ recRes.1, recRes.2)
      else
        emitReduceClauseMono fuel vs curMono curIdx nextIdx

private theorem emitReduceClauseMono_spec {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (fuel : Nat) (vs : List (Fin m)) (curMono : Fin m →₀ Nat),
      vs.length + curMono.sum (fun _ e => e) ≤ fuel →
      ∀ (acc : List (MvPolynomial (Fin m) R)) (curIdx : Nat),
        curIdx < acc.length →
        acc.getD curIdx 0 = MvPolynomial.monomial curMono (1 : R) →
        (∀ u : Fin m, u ∉ vs → curMono u ≤ 1) →
        let res := emitReduceClauseMono (R := R) fuel vs curMono curIdx acc.length
        let out := pcLinesAux axioms acc res.1
        (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ curMono.sum (fun _ e => e)) ∧
        res.2 < out.length ∧
        out.getD res.2 0 = MvPolynomial.monomial (clampMono curMono) (1 : R) := by
  intro fuel
  induction fuel with
  | zero =>
      intro vs curMono hfuel acc curIdx hcur heq hall
      have hvnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hvnil
      dsimp only [emitReduceClauseMono, pcLinesAux]
      have hcl : clampMono curMono = curMono := by
        ext u; have hu := hall u (by simp); simp only [clampMono_apply]; split_ifs <;> omega
      rw [hcl]
      exact ⟨fun q hq => Or.inl hq, hcur, heq⟩
  | succ fuel ih =>
      intro vs curMono hfuel acc curIdx' hcur heq hall
      cases vs with
      | nil =>
          dsimp only [emitReduceClauseMono, pcLinesAux]
          have hcl : clampMono curMono = curMono := by
            ext u; have hu := hall u (by simp); simp only [clampMono_apply]; split_ifs <;> omega
          rw [hcl]
          exact ⟨fun q hq => Or.inl hq, hcur, heq⟩
      | cons v vs =>
          by_cases hge2 : curMono v ≥ 2
          · let rest' : Fin m →₀ Nat := curMono - Finsupp.single v (2 : Nat)
            let mvs' := algCore_monoVars rest'
            let bPoly : MvPolynomial (Fin m) R := MvPolynomial.X v ^ 2 - MvPolynomial.X v
            let acc1 := acc ++ [bPoly]
            have hW : 2 ≤ curMono.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact Nat.le_trans hge2
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
            have hb2 : polyDeg bPoly ≤ 2 := by
              dsimp only [bPoly, polyDeg]
              rw [sub_eq_add_neg]
              have h1 := MvPolynomial.totalDegree_add (MvPolynomial.X v ^ 2 : MvPolynomial (Fin m) R)
                (-MvPolynomial.X v)
              have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin m) R) 2
              have h3 := polyDeg_X_le (R := R) v
              have h4 : polyDeg (-MvPolynomial.X v : MvPolynomial (Fin m) R) ≤ 1 := by
                rw [polyDeg_neg]; exact h3
              dsimp only [polyDeg] at h3 h4; omega
            have hb_deg : polyDeg bPoly ≤ curMono.sum (fun _ e => e) := by omega
            have hmvs_len : mvs'.length + 2 = curMono.sum (fun _ e => e) := by
              dsimp only [mvs', rest']
              rw [algCore_monoVars_length, Finsupp.sum_fintype _ _ (fun _ => rfl),
                Finsupp.sum_fintype _ _ (fun _ => rfl)]
              have hsplit : ∑ i : Fin m, curMono i =
                  (∑ i : Fin m, (curMono - Finsupp.single v (2 : Nat)) i) + 2 := by
                have hpt : ∀ i : Fin m, curMono i =
                    (curMono - Finsupp.single v (2 : Nat)) i + (if v = i then 2 else 0) := by
                  intro i; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
                  by_cases hiv : v = i
                  · subst hiv; simp; omega
                  · simp [hiv]
                conv_lhs => rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
                simp
              omega
            have hmul_spec := algCore_pcEmitMulVars_spec axioms mvs' acc1 acc.length (by simp [acc1])
            have hmul_deg := algCore_pcEmitMulVars_deg_le axioms mvs' acc1 acc.length (by simp [acc1])
            let acc2 := pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length mvs')
            have hacc1_get : acc1.getD acc.length 0 = bPoly :=
              list_getD_append_cons_local 0 acc bPoly []
            have hacc2_len : acc2.length = acc.length + 1 + mvs'.length := by
              dsimp only [acc2]; rw [hmul_spec.1]; simp [acc1]
            let mulIdx' := acc.length + mvs'.length
            have hmul_val : acc2.getD mulIdx' 0 =
                MvPolynomial.monomial curMono (1 : R) -
                  MvPolynomial.monomial (curMono - Finsupp.single v (1 : Nat)) 1 := by
              have hprod : acc2.getD mulIdx' 0 = (mvs'.map MvPolynomial.X).prod * bPoly := by
                by_cases hnil : mvs' = []
                · have ha2 : acc2 = acc1 := by simp [acc2, hnil, algCore_pcEmitMulVars, pcLinesAux]
                  have hm2 : mulIdx' = acc.length := by simp [mulIdx', hnil]
                  rw [ha2, hm2, hacc1_get, hnil]; simp
                · have hr := hmul_spec.2.2 hnil
                  have hidx_eq : acc1.length + mvs'.length - 1 = mulIdx' := by
                    simp [acc1, mulIdx']
                  rw [hidx_eq, hacc1_get] at hr; exact hr
              rw [hprod, ← algCore_mono_eq_vars_prod rest']
              have hX2 : (MvPolynomial.X v ^ 2 : MvPolynomial (Fin m) R) =
                  MvPolynomial.monomial (Finsupp.single v 2) 1 := MvPolynomial.X_pow_eq_monomial
              have hX1 : (MvPolynomial.X v : MvPolynomial (Fin m) R) =
                  MvPolynomial.monomial (Finsupp.single v 1) 1 := by
                rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
              have heq2 : rest' + Finsupp.single v 2 = curMono := by
                ext i; simp only [rest', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs with hiv <;> [subst hiv; skip] <;> omega
              have heq1 : rest' + Finsupp.single v 1 = curMono - Finsupp.single v 1 := by
                ext i; simp only [rest', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs with hiv <;> [subst hiv; skip] <;> omega
              rw [show bPoly = MvPolynomial.X v ^ 2 - MvPolynomial.X v from rfl, hX2, hX1, mul_sub,
                MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
                heq2, heq1]
            have hcur_pres : acc2.getD curIdx' 0 = MvPolynomial.monomial curMono (1 : R) := by
              have hc1 : acc1.getD curIdx' 0 = acc.getD curIdx' 0 :=
                list_getD_append_left_local 0 hcur
              rw [pcLinesAux_getD_lt axioms acc1 _ curIdx' (by simp [acc1]; omega), hc1, heq]
            let nextMono := curMono - Finsupp.single v 1
            let nextPoly : MvPolynomial (Fin m) R := MvPolynomial.monomial nextMono 1
            let acc3 := acc2 ++ [nextPoly]
            have hlc_eq :
                (1 : R) • acc2.getD curIdx' 0 + (-1 : R) • acc2.getD mulIdx' 0 = nextPoly := by
              rw [hcur_pres, hmul_val, neg_smul, one_smul, one_smul]
              dsimp only [nextPoly, nextMono]; abel
            have hnext_sum_lt : nextMono.sum (fun _ e => e) < curMono.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
              apply Finset.sum_lt_sum
              · intro i _; simp [nextMono, Finsupp.tsub_apply]
              · refine ⟨v, Finset.mem_univ v, ?_⟩
                simp only [nextMono, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            have hnext_sum_le : nextMono.sum (fun _ e => e) ≤ curMono.sum (fun _ e => e) :=
              Nat.le_of_lt hnext_sum_lt
            have hnext_deg : polyDeg nextPoly ≤ curMono.sum (fun _ e => e) := by
              dsimp only [nextPoly, polyDeg, MvPolynomial.totalDegree]
              apply Finset.sup_le; intro μ hμ
              rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)]
              exact hnext_sum_le
            let nextCur' := mulIdx' + 1
            have hacc3_len : acc3.length = nextCur' + 1 := by
              dsimp only [acc3, nextCur', mulIdx']
              rw [List.length_append, List.length_singleton, hacc2_len]; omega
            have hacc3_get : acc3.getD nextCur' 0 = nextPoly := by
              have hl : acc2.length = nextCur' := by
                dsimp only [nextCur', mulIdx']; rw [hacc2_len]; omega
              rw [← hl]; exact list_getD_append_cons_local 0 acc2 nextPoly []
            have hall' : ∀ u : Fin m, u ∉ v :: vs → nextMono u ≤ 1 := by
              intro u hu
              have hc := hall u hu
              dsimp only [nextMono]; simp only [Finsupp.tsub_apply]; omega
            have hclamp_eq : clampMono nextMono = clampMono curMono := by
              ext i; simp only [clampMono_apply, nextMono, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hiv : v = i
              · subst hiv; simp only [↓reduceIte]; split_ifs <;> omega
              · simp only [hiv, ↓reduceIte, Nat.sub_zero]
            have hfuel' : (v :: vs).length + nextMono.sum (fun _ e => e) ≤ fuel := by
              simp only [List.length_cons] at hfuel ⊢; omega
            have hih := ih (v :: vs) nextMono hfuel' acc3 nextCur' (by omega) hacc3_get hall'
            have hst2_lines : pcLinesAux axioms acc
                ((.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs') ++
                  [.lincomb 1 curIdx' (-1) mulIdx']) = acc3 := by
              rw [pcLinesAux_append]
              have hs1 : pcLinesAux axioms acc
                  (.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs') = acc2 := by
                dsimp only [pcLinesAux, pcEvalStep, acc2]
                rw [show acc.length + 1 = acc1.length by simp [acc1]]
              rw [hs1]
              dsimp only [pcLinesAux, pcEvalStep, acc3]
              rw [hlc_eq]
            dsimp only [emitReduceClauseMono]
            simp only [hge2, ↓reduceIte]
            rw [pcLinesAux_append, hst2_lines]
            have hidx_next : acc.length + mvs'.length + 1 + 1 = acc3.length := by
              dsimp only [nextCur', mulIdx'] at hacc3_len; omega
            rw [hidx_next]
            refine ⟨?_, hih.2.1, by rw [hih.2.2, hclamp_eq]⟩
            intro q hq
            rcases hih.1 q hq with hq3 | hq_deg
            · rcases List.mem_append.mp hq3 with hq2 | hq_np
              · rcases hmul_deg q hq2 with hq1 | hq_m
                · rcases List.mem_append.mp hq1 with hq0 | hq_b
                  · exact Or.inl hq0
                  · rw [List.mem_singleton.mp hq_b]; exact Or.inr hb_deg
                · rw [hacc1_get] at hq_m; exact Or.inr (by omega)
              · rw [List.mem_singleton.mp hq_np]; exact Or.inr hnext_deg
            · exact Or.inr (Nat.le_trans hq_deg hnext_sum_le)
          · dsimp only [emitReduceClauseMono]
            simp only [hge2, ↓reduceIte]
            have hfuel' : vs.length + curMono.sum (fun _ e => e) ≤ fuel := by
              simp only [List.length_cons] at hfuel; omega
            refine ih vs curMono hfuel' acc curIdx' hcur heq (fun u hu => ?_)
            by_cases huv : u = v
            · subst huv; omega
            · exact hall u (fun hm => by
                rcases List.mem_cons.mp hm with rfl | htl
                · exact huv rfl
                · exact hu htl)

private noncomputable def clauseExpo {n : Nat} (c : Clause n) : Fin (2 * n) →₀ Nat :=
  c.foldr (fun l acc => acc + Finsupp.single (pcrLitIdx l) 1) 0

private theorem pcrClausePoly_eq_monomial (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    pcrClausePoly R c = MvPolynomial.monomial (clauseExpo c) 1 := by
  dsimp only [pcrClausePoly, clauseExpo]
  induction c with
  | nil => simp
  | cons l ls ih =>
      have hX : (MvPolynomial.X (pcrLitIdx l) : MvPolynomial (Fin (2 * n)) R) =
          MvPolynomial.monomial (Finsupp.single (pcrLitIdx l) 1) 1 := by
        rw [← pow_one (MvPolynomial.X (pcrLitIdx l)), MvPolynomial.X_pow_eq_monomial]
      simp only [List.map_cons, List.prod_cons, List.foldr_cons]
      rw [show pcrVar l.var (!l.sign) = pcrLitIdx l from rfl, ih, hX,
        MvPolynomial.monomial_mul_monomial, mul_one, add_comm]

private theorem clauseExpo_sum_le {n : Nat} (c : Clause n) :
    (clauseExpo c).sum (fun _ e => e) ≤ c.length := by
  dsimp only [clauseExpo]
  induction c with
  | nil => simp
  | cons l ls ih =>
      simp only [List.foldr_cons, List.length_cons]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
      omega

private noncomputable def emitReduceSingleSquare {R : Type} [CommRing R] {m : Nat}
    (P : MvPolynomial (Fin m) R) (idx : Fin m) :
    List (Fin m →₀ Nat) → Nat → Nat → List (PCStep R m) × Nat
  | [], curIdx, _ => ([], curIdx)
  | μ :: μs, curIdx, nextIdx =>
      let mvs := algCore_monoVars (μ - Finsupp.single idx 1)
      let st1 : List (PCStep R m) := .boolStep idx :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) mvs
      let mulIdx := nextIdx + mvs.length
      let nextCur := mulIdx + 1
      let st2 := st1 ++ [.lincomb 1 curIdx (-P.coeff μ) mulIdx]
      let recRes := emitReduceSingleSquare P idx μs nextCur (nextCur + 1)
      (st2 ++ recRes.1, recRes.2)

private theorem isML_mlPoly {R : Type} [CommRing R] {m : Nat}
    (p : MvPolynomial (Fin m) R) :
    ∀ μ ∈ (mlPoly p).support, ∀ i : Fin m, μ i ≤ 1 := by
  intro μ hμ i
  rw [mlPoly_eq_sum] at hμ
  obtain ⟨ν, _, hmon⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hμ)
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmon)]
  exact clampMono_le_one ν i

private theorem emitReduceSingleSquare_spec {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R))
    (P : MvPolynomial (Fin m) R) (idx : Fin m) (d : Nat)
    (hP_ml : ∀ μ ∈ P.support, ∀ k : Fin m, μ k ≤ 1)
    (hP_deg : polyDeg P ≤ d) :
    ∀ (todo done : List (Fin m →₀ Nat)),
      (∀ μ ∈ todo ++ done, μ ∈ P.support ∧ idx ∈ μ.support) →
      ∀ (acc : List (MvPolynomial (Fin m) R)) (curIdx : Nat),
        curIdx < acc.length →
        acc.getD curIdx 0 = MvPolynomial.X idx * P -
          (done.map fun μ => P.coeff μ •
            (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
              (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))).sum →
        let res := emitReduceSingleSquare P idx todo curIdx acc.length
        let out := pcLinesAux axioms acc res.1
        (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ d + 1) ∧
        res.2 < out.length ∧
        out.getD res.2 0 = MvPolynomial.X idx * P -
          ((todo ++ done).map fun μ => P.coeff μ •
            (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
              (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))).sum := by
  intro todo
  induction todo with
  | nil =>
      intro done _ acc curIdx hcur heq
      exact ⟨fun q hq => Or.inl hq, hcur, heq⟩
  | cons μ μs ih =>
      intro done hsub acc curIdx hcur heq
      obtain ⟨hμ_P, hμ_idx⟩ := hsub μ (by simp)
      have hμ_val : μ idx = 1 := by
        have hle := hP_ml μ hμ_P idx
        have hnz := Finsupp.mem_support_iff.mp hμ_idx
        omega
      have hμ_sum : μ.sum (fun _ e => e) ≤ d :=
        Nat.le_trans (Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hμ_P) hP_deg
      have hd1 : 1 ≤ d := by
        have hpos : 1 ≤ μ.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [← hμ_val]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
        omega
      let rest : Fin m →₀ Nat := μ - Finsupp.single idx (1 : Nat)
      let mvs := algCore_monoVars rest
      have hmvs_len : mvs.length ≤ d - 1 := by
        dsimp only [mvs, rest]
        rw [algCore_monoVars_length, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        have hsum_split : μ.sum (fun _ e => e) =
            (∑ k : Fin m, (μ - Finsupp.single idx (1 : Nat)) k) + 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have hpt : ∀ k : Fin m, μ k =
              (μ - Finsupp.single idx (1 : Nat)) k + (if idx = k then 1 else 0) := by
            intro k; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hk : idx = k
            · subst hk; simp; omega
            · simp [hk]
          conv_lhs => rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_add_distrib]
          simp
        omega
      let bPoly : MvPolynomial (Fin m) R := MvPolynomial.X idx ^ 2 - MvPolynomial.X idx
      have hb2 : polyDeg bPoly ≤ 2 := by
        dsimp only [bPoly, polyDeg]
        rw [sub_eq_add_neg]
        have h1 := MvPolynomial.totalDegree_add
          (MvPolynomial.X idx ^ 2 : MvPolynomial (Fin m) R) (-MvPolynomial.X idx)
        have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X idx : MvPolynomial (Fin m) R) 2
        have h3 := polyDeg_X_le (R := R) idx
        have h4 : polyDeg (-MvPolynomial.X idx : MvPolynomial (Fin m) R) ≤ 1 := by
          rw [polyDeg_neg]; exact h3
        dsimp only [polyDeg] at h3 h4; omega
      let acc1 := acc ++ [bPoly]
      have hacc1_get : acc1.getD acc.length 0 = bPoly := list_getD_append_cons_local 0 acc bPoly []
      have hmul_spec := algCore_pcEmitMulVars_spec axioms mvs acc1 acc.length (by simp [acc1])
      have hmul_deg := algCore_pcEmitMulVars_deg_le axioms mvs acc1 acc.length (by simp [acc1])
      let acc2 := pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length mvs)
      have hacc2_len : acc2.length = acc.length + 1 + mvs.length := by
        dsimp only [acc2]; rw [hmul_spec.1]; simp [acc1]
      let mulIdx := acc.length + mvs.length
      have hmul_val : acc2.getD mulIdx 0 = MvPolynomial.monomial rest (1 : R) * bPoly := by
        by_cases hnil : mvs = []
        · have ha2 : acc2 = acc1 := by simp [acc2, hnil, algCore_pcEmitMulVars, pcLinesAux]
          have hm2 : mulIdx = acc.length := by simp [mulIdx, hnil]
          have hr0 : MvPolynomial.monomial rest (1 : R) = 1 := by
            rw [algCore_mono_eq_vars_prod, show algCore_monoVars rest = mvs from rfl, hnil]; simp
          rw [ha2, hm2, hacc1_get, hr0, one_mul]
        · have hr := hmul_spec.2.2 hnil
          have hidx_eq : acc1.length + mvs.length - 1 = mulIdx := by
            simp [acc1, mulIdx]
          rw [hidx_eq, hacc1_get, ← algCore_mono_eq_vars_prod rest] at hr
          exact hr
      have hcur_pres : acc2.getD curIdx 0 = acc.getD curIdx 0 := by
        have hc1 : acc1.getD curIdx 0 = acc.getD curIdx 0 := list_getD_append_left_local 0 hcur
        rw [pcLinesAux_getD_lt axioms acc1 _ curIdx (by simp [acc1]; omega), hc1]
      let termFn := fun ν : Fin m →₀ Nat => P.coeff ν •
        (MvPolynomial.monomial (ν - Finsupp.single idx 1) (1 : R) * bPoly)
      let nextPoly := MvPolynomial.X idx * P - ((μ :: done).map termFn).sum
      let acc3 := acc2 ++ [nextPoly]
      have hlc_eq : (1 : R) • acc2.getD curIdx 0 + (-P.coeff μ) • acc2.getD mulIdx 0 = nextPoly := by
        rw [hcur_pres, heq, hmul_val, one_smul, neg_smul]
        dsimp only [nextPoly, termFn, bPoly]
        simp only [List.map_cons, List.sum_cons]
        abel
      have hnext_deg : polyDeg nextPoly ≤ d + 1 := by
        dsimp only [nextPoly]
        have hQP_deg : polyDeg (MvPolynomial.X idx * P) ≤ d + 1 := by
          dsimp only [polyDeg]
          have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X idx) P
          have hx := polyDeg_X_le (R := R) idx
          dsimp only [polyDeg] at hx hP_deg; omega
        have hsum_deg : ∀ ds : List (Fin m →₀ Nat),
            (∀ ν ∈ ds, ν ∈ P.support ∧ idx ∈ ν.support) →
            polyDeg ((ds.map termFn).sum) ≤ d + 1 := by
          intro ds hds
          induction ds with
          | nil => simp [polyDeg]
          | cons ν νs ihν =>
              simp only [List.map_cons, List.sum_cons]
              have hν_P := (hds ν (by simp)).1
              have hν_idx := (hds ν (by simp)).2
              have hν_val : ν idx = 1 := by
                have hle := hP_ml ν hν_P idx
                have hnz := Finsupp.mem_support_iff.mp hν_idx; omega
              have hν_sum : ν.sum (fun _ e => e) ≤ d :=
                Nat.le_trans (Finset.le_sup
                  (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hν_P) hP_deg
              have hmon_deg : polyDeg
                  (MvPolynomial.monomial (ν - Finsupp.single idx (1 : Nat)) (1 : R)) ≤ d - 1 := by
                dsimp only [polyDeg, MvPolynomial.totalDegree]
                apply Finset.sup_le; intro τ hτ
                rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ)]
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                have hpt : ∑ k : Fin m, ν k =
                    (∑ k : Fin m, (ν - Finsupp.single idx (1 : Nat)) k) + 1 := by
                  have hp2 : ∀ k : Fin m, ν k =
                      (ν - Finsupp.single idx (1 : Nat)) k + (if idx = k then 1 else 0) := by
                    intro k; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
                    by_cases hk : idx = k
                    · subst hk; simp; omega
                    · simp [hk]
                  conv_lhs => rw [Finset.sum_congr rfl fun k _ => hp2 k, Finset.sum_add_distrib]
                  simp
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hν_sum; omega
              have hterm_deg : polyDeg (termFn ν) ≤ d + 1 := by
                dsimp only [termFn, polyDeg]
                refine Nat.le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
                have hm := MvPolynomial.totalDegree_mul
                  (MvPolynomial.monomial (ν - Finsupp.single idx 1) (1 : R)) bPoly
                dsimp only [polyDeg] at hmon_deg hb2; omega
              have hrest := ihν (fun x hx => hds x (List.mem_cons_of_mem _ hx))
              dsimp only [polyDeg] at hterm_deg hrest ⊢
              exact Nat.le_trans (MvPolynomial.totalDegree_add _ _) (max_le hterm_deg hrest)
        have hsd := hsum_deg (μ :: done) (fun ν hν => by
          rcases List.mem_cons.mp hν with rfl | hdn
          · exact ⟨hμ_P, hμ_idx⟩
          · exact hsub ν (List.mem_append_right _ hdn))
        dsimp only [polyDeg] at hQP_deg hsd ⊢
        rw [sub_eq_add_neg]
        have hsd' : (-((μ :: done).map termFn).sum).totalDegree ≤ d + 1 := by
          have hs := polyDeg_neg (((μ :: done).map termFn).sum)
          dsimp only [polyDeg] at hs; omega
        exact Nat.le_trans (MvPolynomial.totalDegree_add _ _) (max_le hQP_deg hsd')
      let nextCur := mulIdx + 1
      have hacc3_len : acc3.length = nextCur + 1 := by
        dsimp only [acc3, nextCur, mulIdx]
        rw [List.length_append, List.length_singleton, hacc2_len]; omega
      have hacc3_get : acc3.getD nextCur 0 = nextPoly := by
        have hl : acc2.length = nextCur := by dsimp only [nextCur, mulIdx]; rw [hacc2_len]; omega
        rw [← hl]; exact list_getD_append_cons_local 0 acc2 nextPoly []
      have hsub' : ∀ x ∈ μs ++ (μ :: done), x ∈ P.support ∧ idx ∈ x.support := fun x hx =>
        hsub x (by simp at hx ⊢; rcases hx with h | rfl | h <;> tauto)
      have hih := ih (μ :: done) hsub' acc3 nextCur (by omega) hacc3_get
      have hst2_eq : pcLinesAux axioms acc
          ((.boolStep idx :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) ++
            [.lincomb 1 curIdx (-P.coeff μ) mulIdx]) = acc3 := by
        rw [pcLinesAux_append]
        have hs1 : pcLinesAux axioms acc
            (.boolStep idx :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) = acc2 := by
          dsimp only [pcLinesAux, pcEvalStep, acc2]
          rw [show acc.length + 1 = acc1.length by simp [acc1]]
        rw [hs1]
        dsimp only [pcLinesAux, pcEvalStep, acc3]
        rw [hlc_eq]
      dsimp only [emitReduceSingleSquare]
      rw [pcLinesAux_append, hst2_eq]
      have hidx_next : acc.length + mvs.length + 1 + 1 = acc3.length := by
        dsimp only [nextCur, mulIdx] at hacc3_len; omega
      rw [hidx_next]
      refine ⟨?_, hih.2.1, ?_⟩
      · intro q hq
        rcases hih.1 q hq with hq3 | hq_d
        · rcases List.mem_append.mp hq3 with hq2 | hq_np
          · rcases hmul_deg q hq2 with hq1 | hq_m
            · rcases List.mem_append.mp hq1 with hq0 | hq_b
              · exact Or.inl hq0
              · rw [List.mem_singleton.mp hq_b]; exact Or.inr (by omega)
            · rw [hacc1_get] at hq_m; exact Or.inr (by omega)
          · rw [List.mem_singleton.mp hq_np]; exact Or.inr hnext_deg
        · exact Or.inr hq_d
      · rw [hih.2.2]
        have hperm : ((μs ++ (μ :: done)).map termFn).sum =
            (((μ :: μs) ++ done).map termFn).sum := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
        dsimp only [termFn, bPoly] at hperm
        rw [hperm]

private theorem mul_X_sub_hits_eq_mlPoly {R : Type} [CommRing R] {m : Nat}
    (P : MvPolynomial (Fin m) R) (idx : Fin m)
    (hP_ml : ∀ μ ∈ P.support, ∀ k : Fin m, μ k ≤ 1) :
    MvPolynomial.X idx * P -
      (((P.support.filter fun μ => idx ∈ μ.support).toList).map fun μ =>
        P.coeff μ • (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
          (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))).sum =
      mlPoly (MvPolynomial.X idx * P) := by
  have htoFin : (((P.support.filter fun μ => idx ∈ μ.support).toList).map fun μ =>
      P.coeff μ • (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
        (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))).sum =
      ∑ μ ∈ P.support.filter (fun μ => idx ∈ μ.support),
        P.coeff μ • (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
          (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx)) := by
    dsimp only [Finset.toList]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  rw [htoFin]
  have hXP : MvPolynomial.X idx * P =
      ∑ μ ∈ P.support, MvPolynomial.X idx * MvPolynomial.monomial μ (P.coeff μ) := by
    conv_lhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
  rw [hXP, mlPoly_sum]
  have hterm : ∀ μ ∈ P.support,
      MvPolynomial.X idx * MvPolynomial.monomial μ (P.coeff μ) -
        (if idx ∈ μ.support then
          P.coeff μ • (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
            (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))
         else 0) =
      mlPoly (MvPolynomial.X idx * MvPolynomial.monomial μ (P.coeff μ)) := by
    intro μ hμ
    have hX1 : (MvPolynomial.X idx : MvPolynomial (Fin m) R) =
        MvPolynomial.monomial (Finsupp.single idx 1) 1 := by
      rw [← pow_one (MvPolynomial.X idx), MvPolynomial.X_pow_eq_monomial]
    have hX2 : (MvPolynomial.X idx ^ 2 : MvPolynomial (Fin m) R) =
        MvPolynomial.monomial (Finsupp.single idx 2) 1 := MvPolynomial.X_pow_eq_monomial
    by_cases hidx : idx ∈ μ.support
    · simp only [hidx, ↓reduceIte]
      have hμ_val : μ idx = 1 := by
        have hle := hP_ml μ hμ idx
        have hnz := Finsupp.mem_support_iff.mp hidx; omega
      have heq2 : (μ - Finsupp.single idx 1) + Finsupp.single idx 2 =
          Finsupp.single idx 1 + μ := by
        ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hk <;> [subst hk; skip] <;> omega
      have heq1 : (μ - Finsupp.single idx 1) + Finsupp.single idx 1 = μ := by
        ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hk <;> [subst hk; skip] <;> omega
      have hclamp : clampMono (Finsupp.single idx 1 + μ) = μ := by
        ext k; simp only [clampMono_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hk : idx = k
        · subst hk; simp [hμ_val]
        · have hle := hP_ml μ hμ k
          simp only [hk, ↓reduceIte, Nat.zero_add]
          split_ifs <;> omega
      rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, mul_one, heq2, heq1, smul_sub,
        MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        mlPoly_monomial, hclamp]
      ring
    · simp only [hidx, ↓reduceIte, sub_zero]
      have hμ0 : μ idx = 0 := Finsupp.notMem_support_iff.mp hidx
      have hclamp : clampMono (Finsupp.single idx 1 + μ) = Finsupp.single idx 1 + μ := by
        ext k; simp only [clampMono_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hk : idx = k
        · subst hk; simp [hμ0]
        · have hle := hP_ml μ hμ k
          simp only [hk, ↓reduceIte, Nat.zero_add]
          split_ifs <;> omega
      rw [hX1, MvPolynomial.monomial_mul_monomial, one_mul, mlPoly_monomial, hclamp]
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hterm

/-- Multilinearize a `PCRProof R cnf` having `fatMonoSum = 0` at threshold `d` into a
`PCRProof R cnf` of total degree `≤ max w₀ (d + 1)`. -/
theorem pcr_multilinearize_of_fatZero {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (w₀ d : Nat) (hw₀ : cnfMaxLen cnf ≤ w₀) (π : PCRProof R cnf) :
    (∀ p ∈ pcLines (pcrAxioms R cnf) π.steps, fatLineCount p d = 0) →
    ∃ π' : PCRProof R cnf, π'.deg ≤ max w₀ (d + 1) := by
  intro hall_fz
  let axioms := pcrAxioms R cnf
  have hsim : ∀ (ss : List (PCStep R (2 * n)))
      (origAcc mlAcc : List (MvPolynomial (Fin (2 * n)) R)) (idxMap : List Nat),
      idxMap.length = origAcc.length →
      0 < mlAcc.length →
      mlAcc.getD 0 0 = 0 →
      (∀ p ∈ origAcc, fatLineCount p d = 0) →
      (∀ i < origAcc.length, idxMap.getD i 0 < mlAcc.length ∧
        mlAcc.getD (idxMap.getD i 0) 0 = mlPoly (origAcc.getD i 0)) →
      (∀ p ∈ pcLinesAux axioms origAcc ss, fatLineCount p d = 0) →
      (∀ q ∈ mlAcc, polyDeg q ≤ max w₀ (d + 1)) →
      ∃ stOut : List (PCStep R (2 * n)) × List Nat,
        let out := pcLinesAux axioms mlAcc stOut.1
        stOut.2.length = (pcLinesAux axioms origAcc ss).length ∧
        (∀ i < (pcLinesAux axioms origAcc ss).length,
          stOut.2.getD i 0 < out.length ∧
          out.getD (stOut.2.getD i 0) 0 = mlPoly ((pcLinesAux axioms origAcc ss).getD i 0)) ∧
        (∀ q ∈ out, polyDeg q ≤ max w₀ (d + 1)) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc mlAcc idxMap hlen _ _ _ hinv _ hdeg
        exact ⟨([], idxMap), hlen, hinv, hdeg⟩
    | cons s rest ih =>
        intro origAcc mlAcc idxMap hlen hml_pos hml0 horig_fz hinv hfat hdeg
        let p_new := pcEvalStep axioms origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hp_mem : p_new ∈ pcLinesAux axioms origAcc (s :: rest) :=
          pcLinesAux_prefix_mem axioms origAcc' rest p_new (by simp [origAcc'])
        have hp_fz : fatLineCount p_new d = 0 := hfat p_new hp_mem
        have hp_ml_deg : polyDeg (mlPoly p_new) ≤ d := polyDeg_mlPoly_le_of_fatZero hp_fz
        have finishChunk : ∀ (chunk : List (PCStep R (2 * n))) (newIdx : Nat),
            let mlAcc' := pcLinesAux axioms mlAcc chunk
            newIdx < mlAcc'.length →
            mlAcc'.getD newIdx 0 = mlPoly p_new →
            (∀ q ∈ mlAcc', polyDeg q ≤ max w₀ (d + 1)) →
            ∃ stOut : List (PCStep R (2 * n)) × List Nat,
              let out := pcLinesAux axioms mlAcc stOut.1
              stOut.2.length = (pcLinesAux axioms origAcc (s :: rest)).length ∧
              (∀ i < (pcLinesAux axioms origAcc (s :: rest)).length,
                stOut.2.getD i 0 < out.length ∧
                out.getD (stOut.2.getD i 0) 0 =
                  mlPoly ((pcLinesAux axioms origAcc (s :: rest)).getD i 0)) ∧
              (∀ q ∈ out, polyDeg q ≤ max w₀ (d + 1)) := by
          intro chunk newIdx mlAcc' hnew_lt hnew_val hdeg'
          let idxMap' := idxMap ++ [newIdx]
          have hml'_pos : 0 < mlAcc'.length :=
            Nat.lt_of_lt_of_le hml_pos (pcLinesAux_length_ge axioms mlAcc chunk)
          have hml'0 : mlAcc'.getD 0 0 = 0 := by
            rw [pcLinesAux_getD_lt axioms mlAcc chunk 0 hml_pos, hml0]
          have horig'_fz : ∀ p ∈ origAcc', fatLineCount p d = 0 := by
            intro p hp
            rcases List.mem_append.mp hp with hp0 | hp1
            · exact horig_fz p hp0
            · rw [List.mem_singleton.mp hp1]; exact hp_fz
          have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < mlAcc'.length ∧
              mlAcc'.getD (idxMap'.getD i 0) 0 = mlPoly (origAcc'.getD i 0) := by
            intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < origAcc.length
            · obtain ⟨hj_lt, hj_eq⟩ := hinv i hlt
              rw [list_getD_append_left_local 0 (by omega), list_getD_append_left_local 0 hlt]
              exact ⟨Nat.lt_of_lt_of_le hj_lt (pcLinesAux_length_ge axioms mlAcc chunk),
                by rw [pcLinesAux_getD_lt axioms mlAcc chunk _ hj_lt, hj_eq]⟩
            · have hie : i = origAcc.length := by omega
              subst hie
              rw [show idxMap'.getD origAcc.length 0 = newIdx by
                    dsimp only [idxMap']
                    rw [← hlen]; exact list_getD_append_cons_local 0 idxMap newIdx [],
                  list_getD_append_cons_local 0 origAcc p_new []]
              exact ⟨hnew_lt, hnew_val⟩
          obtain ⟨⟨stR, mapR⟩, hlenR, hinvR, hdegR⟩ :=
            ih origAcc' mlAcc' idxMap' (by simp [idxMap', origAcc', hlen])
              hml'_pos hml'0 horig'_fz hinv' hfat hdeg'
          refine ⟨(chunk ++ stR, mapR), ?_⟩
          dsimp only [pcLinesAux]
          rw [pcLinesAux_append]
          exact ⟨hlenR, hinvR, hdegR⟩
        cases s with
        | axiomStep j =>
            by_cases hj : j < cnf.length
            · let c := cnf[j]
              have hp_eq : p_new = MvPolynomial.monomial (clauseExpo c) 1 := by
                dsimp only [p_new, pcEvalStep, axioms]
                rw [pcrAxioms_clause_getD R cnf hj, pcrClausePoly_eq_monomial]
              have hc_len : (clauseExpo c).sum (fun _ e => e) ≤ w₀ :=
                Nat.le_trans (clauseExpo_sum_le c)
                  (Nat.le_trans (length_le_cnfMaxLen (List.getElem_mem hj)) hw₀)
              let acc1 := mlAcc ++ [p_new]
              have hacc1_get : acc1.getD mlAcc.length 0 = MvPolynomial.monomial (clauseExpo c) 1 := by
                rw [← hp_eq]; exact list_getD_append_cons_local 0 mlAcc p_new []
              let fuel := 2 * n + (clauseExpo c).sum (fun _ e => e)
              have hred := emitReduceClauseMono_spec axioms fuel (List.finRange (2 * n))
                (clauseExpo c) (by simp [fuel]) acc1 mlAcc.length (by simp [acc1]) hacc1_get
                (fun u hu => absurd (List.mem_finRange u) hu)
              let r := emitReduceClauseMono (R := R) fuel (List.finRange (2 * n)) (clauseExpo c)
                mlAcc.length acc1.length
              have hr_eq : pcLinesAux axioms mlAcc (.axiomStep j :: r.1) =
                  pcLinesAux axioms acc1 r.1 := by
                dsimp only [pcLinesAux, pcEvalStep, acc1, p_new]
              refine finishChunk (.axiomStep j :: r.1) r.2 ?_ ?_ ?_
              · rw [hr_eq]; exact hred.2.1
              · rw [hr_eq, hred.2.2, hp_eq, mlPoly_monomial]
              · intro q hq
                rw [hr_eq] at hq
                rcases hred.1 q hq with hq1 | hq_w
                · rcases List.mem_append.mp hq1 with hq0 | hq_p
                  · exact hdeg q hq0
                  · rw [List.mem_singleton.mp hq_p, hp_eq]
                    have hm_deg : polyDeg (MvPolynomial.monomial (clauseExpo c) (1 : R)) ≤ w₀ := by
                      dsimp only [polyDeg, MvPolynomial.totalDegree]
                      apply Finset.sup_le; intro μ hμ
                      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)]
                      exact hc_len
                    exact Nat.le_trans hm_deg (Nat.le_max_left _ _)
                · exact Nat.le_trans hq_w (Nat.le_trans hc_len (Nat.le_max_left _ _))
            · by_cases hj2 : j < cnf.length + n
              · let u : Fin n := ⟨j - cnf.length, by omega⟩
                have hj_eq : j = cnf.length + u.val := by dsimp only [u]; omega
                have hp_eq : p_new = twinBoolAx R u := by
                  dsimp only [p_new, pcEvalStep, axioms]
                  rw [hj_eq, pcrAxioms_twin_getD R cnf u]
                have hml_twin : mlPoly (twinBoolAx R u) = twinBoolAx R u := by
                  have hX1 : ∀ k : Fin (2 * n), (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) R) =
                      MvPolynomial.monomial (Finsupp.single k 1) 1 := fun k => by
                    rw [← pow_one (MvPolynomial.X k), MvPolynomial.X_pow_eq_monomial]
                  have hcl1 : ∀ k : Fin (2 * n),
                      clampMono (Finsupp.single k 1) = Finsupp.single k 1 := by
                    intro k; ext i; simp only [clampMono_apply, Finsupp.single_apply]
                    split_ifs <;> omega
                  dsimp only [twinBoolAx]
                  rw [mlPoly_sub, mlPoly_add, mlPoly_one, hX1, hX1, mlPoly_monomial,
                    mlPoly_monomial, hcl1, hcl1]
                refine finishChunk [.axiomStep j] mlAcc.length (by simp [pcLinesAux]) ?_ ?_
                · simp only [pcLinesAux, pcEvalStep]
                  rw [list_getD_append_cons_local 0 mlAcc _ [],
                    show axioms.getD j 0 = p_new from rfl, hp_eq, hml_twin]
                · intro q hq
                  simp only [pcLinesAux, pcEvalStep] at hq
                  rcases List.mem_append.mp hq with hq0 | hq1
                  · exact hdeg q hq0
                  · rw [List.mem_singleton.mp hq1, show axioms.getD j 0 = p_new from rfl, hp_eq]
                    have ht_deg : polyDeg (twinBoolAx R u) ≤ 1 := by
                      dsimp only [twinBoolAx, polyDeg]
                      rw [sub_eq_add_neg]
                      have ha := MvPolynomial.totalDegree_add
                        (MvPolynomial.X (pcrVar u true) + MvPolynomial.X (pcrVar u false) :
                          MvPolynomial (Fin (2 * n)) R) (-1)
                      have hb := MvPolynomial.totalDegree_add
                        (MvPolynomial.X (pcrVar u true) : MvPolynomial (Fin (2 * n)) R)
                        (MvPolynomial.X (pcrVar u false))
                      have hx1 := polyDeg_X_le (R := R) (pcrVar u true)
                      have hx2 := polyDeg_X_le (R := R) (pcrVar u false)
                      have hn1 : (-1 : MvPolynomial (Fin (2 * n)) R).totalDegree = 0 := by
                        have hs := polyDeg_neg (1 : MvPolynomial (Fin (2 * n)) R)
                        dsimp only [polyDeg] at hs; rw [hs, MvPolynomial.totalDegree_one]
                      dsimp only [polyDeg] at hx1 hx2; omega
                    exact Nat.le_trans ht_deg (Nat.le_trans (by omega : 1 ≤ d + 1) (Nat.le_max_right _ _))
              · have hp0 : p_new = 0 := by
                  dsimp only [p_new, pcEvalStep, axioms]
                  have hge : (pcrAxioms R cnf).length ≤ j := by
                    simp only [pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
                refine finishChunk [] 0 (by simpa [pcLinesAux] using hml_pos) ?_ hdeg
                dsimp only [pcLinesAux]
                rw [hml0, hp0, mlPoly_zero]
        | boolStep idx =>
            have hp0 : mlPoly p_new = 0 := by
              dsimp only [p_new, pcEvalStep]
              simpa using mlPoly_mul_boolAx (1 : MvPolynomial (Fin (2 * n)) R) idx
            refine finishChunk [] 0 (by simpa [pcLinesAux] using hml_pos) ?_ hdeg
            dsimp only [pcLinesAux]
            rw [hml0, hp0]
        | lincomb a i₁ b i₂ =>
            let j₁ := if i₁ < origAcc.length then idxMap.getD i₁ 0 else 0
            let j₂ := if i₂ < origAcc.length then idxMap.getD i₂ 0 else 0
            have hget_ml : ∀ (k : Nat) (c : R),
                c • mlAcc.getD (if k < origAcc.length then idxMap.getD k 0 else 0) 0 =
                  mlPoly (c • origAcc.getD k 0) := by
              intro k c
              by_cases hk : k < origAcc.length
              · simp only [hk, ↓reduceIte, (hinv k hk).2, mlPoly_smul]
              · simp only [hk, ↓reduceIte, hml0, smul_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none, mlPoly_zero]
            have hval_eq : a • mlAcc.getD j₁ 0 + b • mlAcc.getD j₂ 0 = mlPoly p_new := by
              dsimp only [p_new, pcEvalStep, j₁, j₂]
              rw [mlPoly_add, ← hget_ml i₁ a, ← hget_ml i₂ b]
            refine finishChunk [.lincomb a j₁ b j₂] mlAcc.length (by simp [pcLinesAux]) ?_ ?_
            · simp only [pcLinesAux, pcEvalStep]
              rw [list_getD_append_cons_local 0 mlAcc _ [], hval_eq]
            · intro q hq
              simp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact hdeg q hq0
              · rw [List.mem_singleton.mp hq1, hval_eq]
                exact Nat.le_trans hp_ml_deg (Nat.le_trans (Nat.le_succ d) (Nat.le_max_right _ _))
        | mulVar i idx =>
            by_cases hi : i < origAcc.length
            · obtain ⟨hj_lt, hj_eq⟩ := hinv i hi
              let j := idxMap.getD i 0
              let origP := origAcc.getD i 0
              let P := mlPoly origP
              have horigP_mem : origP ∈ origAcc := by
                dsimp only [origP]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                exact List.getElem_mem hi
              have hP_deg : polyDeg P ≤ d :=
                polyDeg_mlPoly_le_of_fatZero (horig_fz origP horigP_mem)
              have hP_ml := isML_mlPoly origP
              let acc1 := mlAcc ++ [MvPolynomial.X idx * P]
              have hacc1_get : acc1.getD mlAcc.length 0 = MvPolynomial.X idx * P -
                  (([] : List (Fin (2 * n) →₀ Nat)).map fun μ => P.coeff μ •
                    (MvPolynomial.monomial (μ - Finsupp.single idx 1) (1 : R) *
                      (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx))).sum := by
                simp only [List.map_nil, List.sum_nil, sub_zero]
                exact list_getD_append_cons_local 0 mlAcc _ []
              let hits := (P.support.filter fun μ => idx ∈ μ.support).toList
              have hhits_sub : ∀ μ ∈ hits ++ [], μ ∈ P.support ∧ idx ∈ μ.support := by
                intro μ hμ
                simp only [List.append_nil, hits, Finset.mem_toList, Finset.mem_filter] at hμ
                exact hμ
              have hred := emitReduceSingleSquare_spec axioms P idx d hP_ml hP_deg hits []
                hhits_sub acc1 mlAcc.length (by simp [acc1]) hacc1_get
              let r := emitReduceSingleSquare P idx hits mlAcc.length acc1.length
              have hr_lines : pcLinesAux axioms mlAcc (.mulVar j idx :: r.1) =
                  pcLinesAux axioms acc1 r.1 := by
                dsimp only [pcLinesAux, pcEvalStep, acc1, j, P, origP]
                rw [hj_eq]
              have hml_prod : mlPoly (MvPolynomial.X idx * P) = mlPoly p_new := by
                dsimp only [p_new, pcEvalStep, P, origP]
                exact (congrArg mlPoly (mul_comm (MvPolynomial.X idx) (mlPoly (origAcc.getD i 0)))).trans
                  ((mlPoly_mul_left (origAcc.getD i 0) (MvPolynomial.X idx)).symm.trans
                    (congrArg mlPoly (mul_comm (origAcc.getD i 0) (MvPolynomial.X idx))))
              refine finishChunk (.mulVar j idx :: r.1) r.2 ?_ ?_ ?_
              · rw [hr_lines]; exact hred.2.1
              · rw [hr_lines, hred.2.2, List.append_nil, mul_X_sub_hits_eq_mlPoly P idx hP_ml,
                  hml_prod]
              · intro q hq
                rw [hr_lines] at hq
                rcases hred.1 q hq with hq1 | hq_d
                · rcases List.mem_append.mp hq1 with hq0 | hq_XP
                  · exact hdeg q hq0
                  · rw [List.mem_singleton.mp hq_XP]
                    have hXP_d : polyDeg (MvPolynomial.X idx * P) ≤ d + 1 := by
                      dsimp only [polyDeg]
                      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X idx) P
                      have hx := polyDeg_X_le (R := R) idx
                      dsimp only [polyDeg] at hx hP_deg; omega
                    exact Nat.le_trans hXP_d (Nat.le_max_right _ _)
                · exact Nat.le_trans hq_d (Nat.le_max_right _ _)
            · have hp0 : p_new = 0 := by
                dsimp only [p_new, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero]
              refine finishChunk [] 0 (by simpa [pcLinesAux] using hml_pos) ?_ hdeg
              dsimp only [pcLinesAux]
              rw [hml0, hp0, mlPoly_zero]
  have h0_lines : pcLinesAux axioms [] [.lincomb (0 : R) 0 0 0] = [0] := by
    simp [pcLinesAux, pcEvalStep]
  obtain ⟨⟨stOut, mapOut⟩, hmap_len, hinv_out, hdeg_out⟩ :=
    hsim π.steps [] [0] [] rfl (by simp) rfl (fun _ h => by cases h)
      (fun _ h => by simp at h) hall_fz (fun q hq => by
        rw [List.mem_singleton.mp hq]; simp [polyDeg])
  let origLines := pcLines axioms π.steps
  have horig_ne : origLines ≠ [] := by
    intro hnil
    have h := π.last_one
    dsimp only [origLines, axioms] at hnil
    rw [hnil] at h; simp at h
  have hlast_idx_lt : origLines.length - 1 < origLines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil horig_ne) Nat.zero_lt_one
  have horig_last : origLines.getD (origLines.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx_lt, Option.getD_some]
    have hgl : origLines.getLast? = some 1 := π.last_one
    rw [List.getLast?_eq_getElem?] at hgl
    have hsome : origLines[origLines.length - 1]? = some origLines[origLines.length - 1] :=
      List.getElem?_eq_getElem hlast_idx_lt
    rw [hsome] at hgl
    exact Option.some.inj hgl
  obtain ⟨hfin_lt, hfin_eq⟩ := hinv_out (origLines.length - 1) hlast_idx_lt
  rw [show pcLinesAux axioms [] π.steps = origLines from rfl, horig_last, mlPoly_one] at hfin_eq
  let finIdx := mapOut.getD (origLines.length - 1) 0
  let finalSteps := [.lincomb (0 : R) 0 0 0] ++ stOut ++ [.lincomb 1 finIdx 0 0]
  have hfin_lines : pcLines axioms finalSteps = pcLinesAux axioms [0] stOut ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append, pcLinesAux_append, h0_lines]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, finIdx, hfin_eq]
  refine ⟨⟨finalSteps, ?_⟩, ?_⟩
  · rw [hfin_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · dsimp only [PCProof.deg]
    rw [hfin_lines]
    refine list_foldl_max_all_le_local _ (Nat.zero_le _) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hq with hq0 | hq1
    · exact hdeg_out q hq0
    · rw [List.mem_singleton.mp hq1]
      have h1d : polyDeg (1 : MvPolynomial (Fin (2 * n)) R) = 0 := MvPolynomial.totalDegree_one
      rw [h1d]; exact Nat.zero_le _


end PNP.PCRMultilinearizationCore
