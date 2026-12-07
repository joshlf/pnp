/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PCRMultilinearizationCore

/-!
# Impagliazzo–Pudlák–Sgall Algebraic Size–Degree Theorem for `PCR`

Completes the Impagliazzo–Pudlák–Sgall (*Computational Complexity* 1999) and
Clegg–Edmonds–Impagliazzo (*STOC* 1996) / Ben-Sasson–Wigderson (*JACM* 2001) algebraic
size–degree theorem for Polynomial Calculus with Resolution (`PCRProof R cnf`) over arbitrary
nontrivial commutative rings `R` (and in particular every field `[Field F]`):

1. **Asymmetric `PCR` Restriction Stitching (`stitch_restricted_pcr_proofs`):**
   - Combines `pf1 : PCRProof R (restrictedCNF cnf l)` and
     `pf0 : PCRProof R (restrictedCNF cnf (negLit l))` into `π : PCRProof R cnf` of degree
     `≤ max w₀ (max (pf1.deg + 1) pf0.deg)`.
2. **General `PCR` Size–Degree Theorem (`pcr_degree_to_monomial_size_lb`):**
   - If every `PCRProof R cnf` has degree `≥ w`, then every `π : PCRProof R cnf` satisfies
     `2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size` (and `cnfWidth cnf + 1` when
     all clauses of `cnf` are duplicate-free).
3. **Partial-Restriction & Variable-Projection Pullback (`projectPCRProof`):**
   - Pulls back `PCRProof R cnf₁` along `varMap : Fin N₁ → Sum Bool (Fin N₂)` without increasing
     degree or monomial size.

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

namespace PNP.PCRSizeDegreeTradeoff

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BussFregePHP hiding treeResSystem
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore

/-! ## Section 4: Asymmetric `PCR` Restriction Stitching -/

private def emitPowerDownBool {R : Type} [CommRing R] {N : Nat} (v : Fin N) (vs : List (Fin N)) :
    Nat → Nat → Nat → List (PCStep R N) × Nat
  | 0, curIdx, _ => ([], curIdx)
  | m + 1, curIdx, nextIdx =>
      let mvs := List.replicate m v ++ vs
      let st1 : List (PCStep R N) := .boolStep v :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) mvs
      let mulIdx := nextIdx + mvs.length
      let nextCur := mulIdx + 1
      let st2 := st1 ++ [.lincomb 1 curIdx (-1) mulIdx]
      let recRes := emitPowerDownBool v vs m nextCur (nextCur + 1)
      (st2 ++ recRes.1, recRes.2)

private theorem prod_replicate_X {R : Type} [CommRing R] {N : Nat} (v : Fin N) (m : Nat) :
    ((List.replicate m v).map (MvPolynomial.X (R := R))).prod = MvPolynomial.X v ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, pow_succ']

private theorem polyDeg_pow_X_mul_prod_le {R : Type} [CommRing R] {N : Nat}
    (v : Fin N) (vs : List (Fin N)) (k : Nat) :
    polyDeg (MvPolynomial.X v ^ k * (vs.map (MvPolynomial.X (R := R))).prod) ≤ k + vs.length := by
  have hvs : polyDeg ((vs.map (MvPolynomial.X (R := R))).prod) ≤ vs.length := by
    induction vs with
    | nil => simp [polyDeg]
    | cons u us ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        dsimp only [polyDeg] at ih ⊢
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u)
          (us.map (MvPolynomial.X (R := R))).prod
        have hx := polyDeg_X_le (R := R) u
        dsimp only [polyDeg] at hx; omega
  dsimp only [polyDeg] at hvs ⊢
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v ^ k)
    (vs.map (MvPolynomial.X (R := R))).prod
  have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin N) R) k
  have hx := polyDeg_X_le (R := R) v
  dsimp only [polyDeg] at hx
  have hpk : (MvPolynomial.X v ^ k : MvPolynomial (Fin N) R).totalDegree ≤ k :=
    Nat.le_trans hp (by simpa using Nat.mul_le_mul_left k hx)
  omega

private theorem emitPowerDownBool_spec {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) (v : Fin N) (vs : List (Fin N)) (w₀ : Nat) :
    ∀ (m : Nat), m + 1 + vs.length ≤ w₀ →
      ∀ (acc : List (MvPolynomial (Fin N) R)) (curIdx : Nat),
        curIdx < acc.length →
        acc.getD curIdx 0 =
          MvPolynomial.X v ^ (m + 1) * (vs.map (MvPolynomial.X (R := R))).prod →
        let res := emitPowerDownBool (R := R) v vs m curIdx acc.length
        let out := pcLinesAux axioms acc res.1
        (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ w₀) ∧
        res.2 < out.length ∧
        out.getD res.2 0 = MvPolynomial.X v * (vs.map (MvPolynomial.X (R := R))).prod := by
  intro m
  induction m with
  | zero =>
      intro _ acc curIdx hcur heq
      simp only [emitPowerDownBool, pcLinesAux]
      rw [pow_one] at heq
      exact ⟨fun q hq => Or.inl hq, hcur, heq⟩
  | succ m ih =>
      intro hw acc curIdx hcur heq
      let P := (vs.map (MvPolynomial.X (R := R))).prod
      let mvs := List.replicate m v ++ vs
      have hmvs_len : mvs.length = m + vs.length := by simp [mvs]
      have hmvs_prod : (mvs.map (MvPolynomial.X (R := R))).prod = MvPolynomial.X v ^ m * P := by
        simp only [mvs, List.map_append, List.prod_append, prod_replicate_X, P]
      let bPoly : MvPolynomial (Fin N) R := MvPolynomial.X v ^ 2 - MvPolynomial.X v
      have hb2 : polyDeg bPoly ≤ 2 := by
        dsimp only [bPoly, polyDeg]
        rw [sub_eq_add_neg]
        have h1 := MvPolynomial.totalDegree_add
          (MvPolynomial.X v ^ 2 : MvPolynomial (Fin N) R) (-MvPolynomial.X v)
        have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin N) R) 2
        have h3 := polyDeg_X_le (R := R) v
        have h4 : polyDeg (-MvPolynomial.X v : MvPolynomial (Fin N) R) ≤ 1 := by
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
      have hmul_val : acc2.getD mulIdx 0 = (MvPolynomial.X v ^ m * P) * bPoly := by
        by_cases hnil : mvs = []
        · have ha2 : acc2 = acc1 := by simp [acc2, hnil, algCore_pcEmitMulVars, pcLinesAux]
          have hm2 : mulIdx = acc.length := by simp [mulIdx, hnil]
          have h1p : MvPolynomial.X v ^ m * P = 1 := by
            rw [← hmvs_prod, hnil]; simp
          rw [ha2, hm2, hacc1_get, h1p, one_mul]
        · have hr := hmul_spec.2.2 hnil
          have hidx_eq : acc1.length + mvs.length - 1 = mulIdx := by simp [acc1, mulIdx]
          rw [hidx_eq, hacc1_get, hmvs_prod] at hr; exact hr
      have hcur_pres : acc2.getD curIdx 0 = MvPolynomial.X v ^ (m + 2) * P := by
        have hc1 : acc1.getD curIdx 0 = acc.getD curIdx 0 := list_getD_append_left_local 0 hcur
        rw [pcLinesAux_getD_lt axioms acc1 _ curIdx (by simp [acc1]; omega), hc1, heq]
      let nextPoly := MvPolynomial.X v ^ (m + 1) * P
      let acc3 := acc2 ++ [nextPoly]
      have hlc_eq : (1 : R) • acc2.getD curIdx 0 + (-1 : R) • acc2.getD mulIdx 0 = nextPoly := by
        rw [hcur_pres, hmul_val, neg_smul, one_smul, one_smul]
        dsimp only [nextPoly, bPoly]
        rw [pow_succ (MvPolynomial.X v) (m + 1), pow_succ (MvPolynomial.X v) m]
        ring
      have hnext_deg : polyDeg nextPoly ≤ w₀ :=
        Nat.le_trans (polyDeg_pow_X_mul_prod_le v vs (m + 1)) (by omega)
      let nextCur := mulIdx + 1
      have hacc3_len : acc3.length = nextCur + 1 := by
        dsimp only [acc3, nextCur, mulIdx]
        rw [List.length_append, List.length_singleton, hacc2_len]; omega
      have hacc3_get : acc3.getD nextCur 0 = nextPoly := by
        have hl : acc2.length = nextCur := by dsimp only [nextCur, mulIdx]; rw [hacc2_len]; omega
        rw [← hl]; exact list_getD_append_cons_local 0 acc2 nextPoly []
      have hih := ih (by omega) acc3 nextCur (by omega) hacc3_get
      have hst2_eq : pcLinesAux axioms acc
          ((.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) ++
            [.lincomb 1 curIdx (-1) mulIdx]) = acc3 := by
        rw [pcLinesAux_append]
        have hs1 : pcLinesAux axioms acc
            (.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) = acc2 := by
          dsimp only [pcLinesAux, pcEvalStep, acc2]
          rw [show acc.length + 1 = acc1.length by simp [acc1]]
        rw [hs1]
        dsimp only [pcLinesAux, pcEvalStep, acc3]
        rw [hlc_eq]
      dsimp only [emitPowerDownBool]
      rw [pcLinesAux_append, hst2_eq]
      have hidx_next : acc.length + mvs.length + 1 + 1 = acc3.length := by
        dsimp only [nextCur, mulIdx] at hacc3_len; omega
      rw [hidx_next]
      refine ⟨?_, hih.2.1, hih.2.2⟩
      intro q hq
      rcases hih.1 q hq with hq3 | hq_w
      · rcases List.mem_append.mp hq3 with hq2 | hq_np
        · rcases hmul_deg q hq2 with hq1 | hq_m
          · rcases List.mem_append.mp hq1 with hq0 | hq_b
            · exact Or.inl hq0
            · rw [List.mem_singleton.mp hq_b]; exact Or.inr (by omega)
          · rw [hacc1_get] at hq_m; exact Or.inr (by omega)
        · rw [List.mem_singleton.mp hq_np]; exact Or.inr hnext_deg
      · exact Or.inr hq_w

private def emitStripUnitPow {R : Type} [CommRing R] {N : Nat}
    (v : Fin N) (vs : List (Fin N)) (unitDiffIdx : Nat) :
    Nat → Nat → Nat → List (PCStep R N) × Nat
  | 0, curIdx, _ => ([], curIdx)
  | m + 1, curIdx, nextIdx =>
      let mvs := List.replicate m v ++ vs
      let st1 : List (PCStep R N) :=
        .lincomb 1 unitDiffIdx 0 0 :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) mvs
      let mulIdx := nextIdx + mvs.length
      let nextCur := mulIdx + 1
      let st2 := st1 ++ [.lincomb 1 curIdx (-1) mulIdx]
      let recRes := emitStripUnitPow v vs unitDiffIdx m nextCur (nextCur + 1)
      (st2 ++ recRes.1, recRes.2)

private theorem emitStripUnitPow_spec {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R))
    (v : Fin N) (vs : List (Fin N)) (unitDiffIdx w₀ : Nat) :
    ∀ (k : Nat), k + vs.length ≤ w₀ →
      ∀ (acc : List (MvPolynomial (Fin N) R)) (curIdx : Nat),
        unitDiffIdx < acc.length →
        acc.getD unitDiffIdx 0 = MvPolynomial.X v - 1 →
        curIdx < acc.length →
        acc.getD curIdx 0 =
          MvPolynomial.X v ^ k * (vs.map (MvPolynomial.X (R := R))).prod →
        let res := emitStripUnitPow (R := R) v vs unitDiffIdx k curIdx acc.length
        let out := pcLinesAux axioms acc res.1
        (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ w₀) ∧
        res.2 < out.length ∧
        out.getD res.2 0 = (vs.map (MvPolynomial.X (R := R))).prod := by
  intro k
  induction k with
  | zero =>
      intro _ acc curIdx _ _ hcur heq
      simp only [emitStripUnitPow, pcLinesAux]
      rw [pow_zero, one_mul] at heq
      exact ⟨fun q hq => Or.inl hq, hcur, heq⟩
  | succ m ih =>
      intro hw acc curIdx hu_lt hu_val hcur heq
      let P := (vs.map (MvPolynomial.X (R := R))).prod
      let mvs := List.replicate m v ++ vs
      have hmvs_len : mvs.length = m + vs.length := by simp [mvs]
      have hmvs_prod : (mvs.map (MvPolynomial.X (R := R))).prod = MvPolynomial.X v ^ m * P := by
        simp only [mvs, List.map_append, List.prod_append, prod_replicate_X, P]
      let uPoly : MvPolynomial (Fin N) R := MvPolynomial.X v - 1
      have hu1 : polyDeg uPoly ≤ 1 := by
        dsimp only [uPoly, polyDeg]
        rw [sub_eq_add_neg]
        have h1 := MvPolynomial.totalDegree_add (MvPolynomial.X v : MvPolynomial (Fin N) R) (-1)
        have h2 := polyDeg_X_le (R := R) v
        have h3 : (-1 : MvPolynomial (Fin N) R).totalDegree = 0 := by
          have hs := polyDeg_neg (1 : MvPolynomial (Fin N) R)
          dsimp only [polyDeg] at hs; rw [hs, MvPolynomial.totalDegree_one]
        dsimp only [polyDeg] at h2; omega
      let acc1 := acc ++ [uPoly]
      have hacc1_get : acc1.getD acc.length 0 = uPoly := list_getD_append_cons_local 0 acc uPoly []
      have hmul_spec := algCore_pcEmitMulVars_spec axioms mvs acc1 acc.length (by simp [acc1])
      have hmul_deg := algCore_pcEmitMulVars_deg_le axioms mvs acc1 acc.length (by simp [acc1])
      let acc2 := pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length mvs)
      have hacc2_len : acc2.length = acc.length + 1 + mvs.length := by
        dsimp only [acc2]; rw [hmul_spec.1]; simp [acc1]
      let mulIdx := acc.length + mvs.length
      have hmul_val : acc2.getD mulIdx 0 = (MvPolynomial.X v ^ m * P) * uPoly := by
        by_cases hnil : mvs = []
        · have ha2 : acc2 = acc1 := by simp [acc2, hnil, algCore_pcEmitMulVars, pcLinesAux]
          have hm2 : mulIdx = acc.length := by simp [mulIdx, hnil]
          have h1p : MvPolynomial.X v ^ m * P = 1 := by
            rw [← hmvs_prod, hnil]; simp
          rw [ha2, hm2, hacc1_get, h1p, one_mul]
        · have hr := hmul_spec.2.2 hnil
          have hidx_eq : acc1.length + mvs.length - 1 = mulIdx := by simp [acc1, mulIdx]
          rw [hidx_eq, hacc1_get, hmvs_prod] at hr; exact hr
      have hcur_pres : acc2.getD curIdx 0 = MvPolynomial.X v ^ (m + 1) * P := by
        have hc1 : acc1.getD curIdx 0 = acc.getD curIdx 0 := list_getD_append_left_local 0 hcur
        rw [pcLinesAux_getD_lt axioms acc1 _ curIdx (by simp [acc1]; omega), hc1, heq]
      let nextPoly := MvPolynomial.X v ^ m * P
      let acc3 := acc2 ++ [nextPoly]
      have hlc_eq : (1 : R) • acc2.getD curIdx 0 + (-1 : R) • acc2.getD mulIdx 0 = nextPoly := by
        rw [hcur_pres, hmul_val, neg_smul, one_smul, one_smul]
        dsimp only [nextPoly, uPoly]
        rw [pow_succ (MvPolynomial.X v) m]
        ring
      have hnext_deg : polyDeg nextPoly ≤ w₀ :=
        Nat.le_trans (polyDeg_pow_X_mul_prod_le v vs m) (by omega)
      let nextCur := mulIdx + 1
      have hacc3_len : acc3.length = nextCur + 1 := by
        dsimp only [acc3, nextCur, mulIdx]
        rw [List.length_append, List.length_singleton, hacc2_len]; omega
      have hacc3_get : acc3.getD nextCur 0 = nextPoly := by
        have hl : acc2.length = nextCur := by dsimp only [nextCur, mulIdx]; rw [hacc2_len]; omega
        rw [← hl]; exact list_getD_append_cons_local 0 acc2 nextPoly []
      have hu_lt3 : unitDiffIdx < acc3.length := by omega
      have hu_val3 : acc3.getD unitDiffIdx 0 = MvPolynomial.X v - 1 := by
        have hu1' : acc1.getD unitDiffIdx 0 = acc.getD unitDiffIdx 0 :=
          list_getD_append_left_local 0 hu_lt
        have hu2' : acc2.getD unitDiffIdx 0 = acc1.getD unitDiffIdx 0 :=
          pcLinesAux_getD_lt axioms acc1 _ unitDiffIdx (by simp [acc1]; omega)
        have hu3' : acc3.getD unitDiffIdx 0 = acc2.getD unitDiffIdx 0 :=
          list_getD_append_left_local 0 (by omega)
        rw [hu3', hu2', hu1', hu_val]
      have hih := ih (by omega) acc3 nextCur hu_lt3 hu_val3 (by omega) hacc3_get
      have hst2_eq : pcLinesAux axioms acc
          ((.lincomb 1 unitDiffIdx 0 0 :: algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) ++
            [.lincomb 1 curIdx (-1) mulIdx]) = acc3 := by
        rw [pcLinesAux_append]
        have hs1 : pcLinesAux axioms acc
            (.lincomb 1 unitDiffIdx 0 0 ::
              algCore_pcEmitMulVars acc.length (acc.length + 1) mvs) = acc2 := by
          dsimp only [pcLinesAux, pcEvalStep, acc2]
          rw [one_smul, zero_smul, add_zero, hu_val,
            show acc.length + 1 = acc1.length by simp [acc1]]
        rw [hs1]
        dsimp only [pcLinesAux, pcEvalStep, acc3]
        rw [hlc_eq]
      dsimp only [emitStripUnitPow]
      rw [pcLinesAux_append, hst2_eq]
      have hidx_next : acc.length + mvs.length + 1 + 1 = acc3.length := by
        dsimp only [nextCur, mulIdx] at hacc3_len; omega
      rw [hidx_next]
      refine ⟨?_, hih.2.1, hih.2.2⟩
      intro q hq
      rcases hih.1 q hq with hq3 | hq_w
      · rcases List.mem_append.mp hq3 with hq2 | hq_np
        · rcases hmul_deg q hq2 with hq1 | hq_m
          · rcases List.mem_append.mp hq1 with hq0 | hq_u
            · exact Or.inl hq0
            · rw [List.mem_singleton.mp hq_u]; exact Or.inr (by omega)
          · rw [hacc1_get] at hq_m; exact Or.inr (by omega)
        · rw [List.mem_singleton.mp hq_np]; exact Or.inr hnext_deg
      · exact Or.inr hq_w

private theorem negLit_involutive_local {n : Nat} (l : Lit n) : negLit (negLit l) = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

private theorem pcrClausePoly_split_lit (R : Type) [CommRing R] {n : Nat}
    (c : Clause n) (target : Lit n) :
    pcrClausePoly R c =
      MvPolynomial.X (pcrLitIdx target) ^ (c.filter fun x => decide (x = target)).length *
        (((c.filter fun x => decide (x ≠ target)).map pcrLitIdx).map
          (MvPolynomial.X (R := R))).prod ∧
    (c.filter fun x => decide (x = target)).length +
      ((c.filter fun x => decide (x ≠ target)).map pcrLitIdx).length = c.length ∧
    (((c.filter fun x => decide (x ≠ target)).map pcrLitIdx).map
      (MvPolynomial.X (R := R))).prod =
      pcrClausePoly R (c.filter fun x => decide (x ≠ target)) := by
  have hprod_eq : ∀ d : Clause n,
      ((d.map pcrLitIdx).map (MvPolynomial.X (R := R))).prod = pcrClausePoly R d := by
    intro d
    dsimp only [pcrClausePoly, pcrLitIdx]
    rw [List.map_map]; rfl
  refine ⟨?_, ?_, hprod_eq _⟩
  · induction c with
    | nil => simp [pcrClausePoly]
    | cons x xs ih =>
        dsimp only [pcrClausePoly] at ih ⊢
        simp only [List.map_cons, List.prod_cons, List.filter_cons]
        by_cases hx : x = target
        · subst hx
          simp only [decide_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, List.length_cons]
          rw [show pcrVar x.var (!x.sign) = pcrLitIdx x from rfl, ih, pow_succ', mul_assoc]
        · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, decide_eq_true hx,
            List.map_cons, List.prod_cons]
          rw [show pcrVar x.var (!x.sign) = pcrLitIdx x from rfl, ih]
          ring
  · induction c with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        have hneq : (x ≠ target) ↔ ¬(x = target) := Iff.rfl
        by_cases hx : x = target
        · have hnf : decide (x ≠ target) = false := decide_eq_false (fun h => h hx)
          simp only [decide_eq_true hx, hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            List.length_map] at ih ⊢
          omega
        · have hnt : decide (x ≠ target) = true := decide_eq_true hx
          simp only [decide_eq_false hx, Bool.false_eq_true, hnt, ↓reduceIte, List.map_cons,
            List.length_cons, List.length_map] at ih ⊢
          omega

private theorem polyDeg_mem_pcLines_le {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (π : PCProof R axioms)
    {p : MvPolynomial (Fin N) R} (hp : p ∈ pcLines axioms π.steps) :
    polyDeg p ≤ π.deg :=
  list_foldl_max_mem_local (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem polyDeg_twinBoolAx_le {R : Type} [CommRing R] {n : Nat} (u : Fin n) :
    polyDeg (twinBoolAx R u) ≤ 1 := by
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

/-- **Asymmetric `PCR` Restriction Stitching (`stitch_restricted_pcr_proofs`):**
given `pf1 : PCRProof R (restrictedCNF cnf l)` and `pf0 : PCRProof R (restrictedCNF cnf (negLit l))`
with `cnfMaxLen cnf ≤ w₀`, constructs `π : PCRProof R cnf` with
`π.deg ≤ max w₀ (max (pf1.deg + 1) pf0.deg)`. -/
theorem stitch_restricted_pcr_proofs {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {cnf : CNF n} {w₀ : Nat} (hw₀ : cnfMaxLen cnf ≤ w₀) (l : Lit n)
    (pf1 : PCRProof R (restrictedCNF cnf l))
    (pf0 : PCRProof R (restrictedCNF cnf (negLit l))) :
    ∃ π : PCRProof R cnf, π.deg ≤ max w₀ (max (pf1.deg + 1) pf0.deg) := by
  by_cases hcnf_nil : cnf = []
  · subst hcnf_nil
    exfalso
    have hunsat := pcr_cnf_sound pf1 (fun _ => false)
    simp [restrictedCNF, CNF.eval] at hunsat
  by_cases hemp : ([] : Clause n) ∈ cnf
  · let j := cnf.idxOf ([] : Clause n)
    have hj_lt : j < cnf.length := List.idxOf_lt_length_of_mem hemp
    have hget_nil : cnf[j] = [] := List.getElem_idxOf hj_lt
    have hlines : pcLines (pcrAxioms R cnf) [.axiomStep j] = [1] := by
      dsimp only [pcLines, pcLinesAux, pcEvalStep]
      rw [pcrAxioms_clause_getD R cnf hj_lt, hget_nil]
      simp [pcrClausePoly]
    refine ⟨⟨[.axiomStep j], by rw [hlines]; rfl⟩, ?_⟩
    dsimp only [PCProof.deg]
    rw [hlines]
    simp [polyDeg]
  have hw₀_pos : 1 ≤ w₀ := by
    cases hcs : cnf with
    | nil => exact absurd hcs hcnf_nil
    | cons c0 cs =>
        have hc0_ne : c0 ≠ [] := fun e => hemp (by rw [hcs, e]; simp)
        have hc0_pos : 1 ≤ c0.length := List.length_pos_of_ne_nil hc0_ne
        have hc0_le : c0.length ≤ cnfMaxLen (c0 :: cs) := length_le_cnfMaxLen (by simp)
        rw [hcs] at hw₀
        omega
  let M := max w₀ (max (pf1.deg + 1) pf0.deg)
  have hw₀_M : w₀ ≤ M := Nat.le_max_left _ _
  have hpf1_M : pf1.deg + 1 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hpf0_M : pf0.deg ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let axioms := pcrAxioms R cnf
  let cnf1 := restrictedCNF cnf l
  let ax1 := pcrAxioms R cnf1
  let cnf0 := restrictedCNF cnf (negLit l)
  let ax0 := pcrAxioms R cnf0
  let x_zeroIdx := pcrLitIdx l
  let x_oneIdx := pcrLitIdx (negLit l)
  -- Phase 1: Lift `pf1` by multiplying every derived line by `X x_oneIdx`.
  have hsim1 : ∀ (ss : List (PCStep R (2 * n)))
      (origAcc curAcc : List (MvPolynomial (Fin (2 * n)) R)) (idxMap : List Nat),
      idxMap.length = origAcc.length →
      0 < curAcc.length →
      curAcc.getD 0 0 = 0 →
      (∀ i < origAcc.length, idxMap.getD i 0 < curAcc.length ∧
        curAcc.getD (idxMap.getD i 0) 0 = MvPolynomial.X x_oneIdx * origAcc.getD i 0) →
      (∀ p ∈ pcLinesAux ax1 origAcc ss, polyDeg p ≤ pf1.deg) →
      (∀ q ∈ curAcc, polyDeg q ≤ M) →
      ∃ stOut : List (PCStep R (2 * n)) × List Nat,
        let out := pcLinesAux axioms curAcc stOut.1
        stOut.2.length = (pcLinesAux ax1 origAcc ss).length ∧
        0 < out.length ∧
        out.getD 0 0 = 0 ∧
        (∀ i < (pcLinesAux ax1 origAcc ss).length,
          stOut.2.getD i 0 < out.length ∧
          out.getD (stOut.2.getD i 0) 0 =
            MvPolynomial.X x_oneIdx * (pcLinesAux ax1 origAcc ss).getD i 0) ∧
        (∀ q ∈ out, polyDeg q ≤ M) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc curAcc idxMap hlen hpos h0 hinv _ hdeg
        exact ⟨([], idxMap), hlen, hpos, h0, hinv, hdeg⟩
    | cons s rest ih =>
        intro origAcc curAcc idxMap hlen hpos h0 hinv hall_d1 hdeg
        let p_new := pcEvalStep ax1 origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hp_mem : p_new ∈ pcLinesAux ax1 origAcc (s :: rest) :=
          pcLinesAux_prefix_mem ax1 origAcc' rest p_new (by simp [origAcc'])
        have hp_deg : polyDeg p_new ≤ pf1.deg := hall_d1 p_new hp_mem
        have hpX_deg : polyDeg (MvPolynomial.X x_oneIdx * p_new) ≤ M := by
          dsimp only [polyDeg] at hp_deg ⊢
          have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X x_oneIdx) p_new
          have hx := polyDeg_X_le (R := R) x_oneIdx
          dsimp only [polyDeg] at hx; omega
        have finish1 : ∀ (chunk : List (PCStep R (2 * n))) (newIdx : Nat),
            let curAcc' := pcLinesAux axioms curAcc chunk
            newIdx < curAcc'.length →
            curAcc'.getD newIdx 0 = MvPolynomial.X x_oneIdx * p_new →
            (∀ q ∈ curAcc', polyDeg q ≤ M) →
            ∃ stOut : List (PCStep R (2 * n)) × List Nat,
              let out := pcLinesAux axioms curAcc stOut.1
              stOut.2.length = (pcLinesAux ax1 origAcc (s :: rest)).length ∧
              0 < out.length ∧
              out.getD 0 0 = 0 ∧
              (∀ i < (pcLinesAux ax1 origAcc (s :: rest)).length,
                stOut.2.getD i 0 < out.length ∧
                out.getD (stOut.2.getD i 0) 0 =
                  MvPolynomial.X x_oneIdx * (pcLinesAux ax1 origAcc (s :: rest)).getD i 0) ∧
              (∀ q ∈ out, polyDeg q ≤ M) := by
          intro chunk newIdx curAcc' hnew_lt hnew_val hdeg'
          let idxMap' := idxMap ++ [newIdx]
          have hpos' : 0 < curAcc'.length :=
            Nat.lt_of_lt_of_le hpos (pcLinesAux_length_ge axioms curAcc chunk)
          have h0' : curAcc'.getD 0 0 = 0 := by
            rw [pcLinesAux_getD_lt axioms curAcc chunk 0 hpos, h0]
          have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < curAcc'.length ∧
              curAcc'.getD (idxMap'.getD i 0) 0 =
                MvPolynomial.X x_oneIdx * origAcc'.getD i 0 := by
            intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < origAcc.length
            · obtain ⟨hj_lt, hj_eq⟩ := hinv i hlt
              rw [list_getD_append_left_local 0 (by omega), list_getD_append_left_local 0 hlt]
              exact ⟨Nat.lt_of_lt_of_le hj_lt (pcLinesAux_length_ge axioms curAcc chunk),
                by rw [pcLinesAux_getD_lt axioms curAcc chunk _ hj_lt, hj_eq]⟩
            · have hie : i = origAcc.length := by omega
              subst hie
              rw [show idxMap'.getD origAcc.length 0 = newIdx by
                    dsimp only [idxMap']
                    rw [← hlen]; exact list_getD_append_cons_local 0 idxMap newIdx [],
                  list_getD_append_cons_local 0 origAcc p_new []]
              exact ⟨hnew_lt, hnew_val⟩
          obtain ⟨⟨stR, mapR⟩, hlenR, hpR, h0R, hinvR, hdegR⟩ :=
            ih origAcc' curAcc' idxMap' (by simp [idxMap', origAcc', hlen])
              hpos' h0' hinv' hall_d1 hdeg'
          refine ⟨(chunk ++ stR, mapR), ?_⟩
          dsimp only [pcLinesAux]
          rw [pcLinesAux_append]
          exact ⟨hlenR, hpR, h0R, hinvR, hdegR⟩
        cases s with
        | axiomStep j =>
            by_cases hj : j < cnf1.length
            · let c' := cnf1[j]
              have hc'_mem : c' ∈ cnf1 := List.getElem_mem hj
              have hex_c : ∃ c ∈ cnf, l ∉ c ∧ c' = c.filter (fun x => decide (x ≠ negLit l)) :=
                mem_restrictedCNF_iff.mp hc'_mem
              let c := Classical.choose hex_c
              obtain ⟨hc_in, _, hc'_eq⟩ := Classical.choose_spec hex_c
              let j_orig := cnf.idxOf c
              have hj_orig_lt : j_orig < cnf.length := List.idxOf_lt_length_of_mem hc_in
              have hcnf_j : cnf[j_orig] = c := List.getElem_idxOf hj_orig_lt
              have hc_len : c.length ≤ w₀ := Nat.le_trans (length_le_cnfMaxLen hc_in) hw₀
              obtain ⟨hsplit_p, hsplit_len, hsplit_c'⟩ := pcrClausePoly_split_lit R c (negLit l)
              let k := (c.filter fun x => decide (x = negLit l)).length
              let vs := (c.filter fun x => decide (x ≠ negLit l)).map pcrLitIdx
              have hp_new_eq : p_new = (vs.map (MvPolynomial.X (R := R))).prod := by
                dsimp only [p_new, pcEvalStep, ax1]
                rw [pcrAxioms_clause_getD R cnf1 hj, show cnf1[j] = c' from rfl, hc'_eq,
                  ← hsplit_c']
              have hax_orig : axioms.getD j_orig 0 =
                  MvPolynomial.X x_oneIdx ^ k * (vs.map (MvPolynomial.X (R := R))).prod := by
                dsimp only [axioms]
                rw [pcrAxioms_clause_getD R cnf hj_orig_lt, hcnf_j, hsplit_p]
              cases hk : k with
              | zero =>
                  have hax0 : axioms.getD j_orig 0 = p_new := by
                    rw [hax_orig, hk, pow_zero, one_mul, hp_new_eq]
                  let chunk : List (PCStep R (2 * n)) :=
                    [.axiomStep j_orig, .mulVar curAcc.length x_oneIdx]
                  have hlines_ch : pcLinesAux axioms curAcc chunk =
                      curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] := by
                    dsimp only [chunk, pcLinesAux, pcEvalStep]
                    rw [hax0, list_getD_append_cons_local 0 curAcc p_new []]
                    simp [List.append_assoc]
                  refine finish1 chunk (curAcc.length + 1)
                    (by rw [hlines_ch]; simp) ?_ ?_
                  · rw [hlines_ch]
                    have heq_a : curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] =
                        (curAcc ++ [p_new]) ++ [MvPolynomial.X x_oneIdx * p_new] := by simp
                    rw [heq_a, show curAcc.length + 1 = (curAcc ++ [p_new]).length by simp]
                    exact list_getD_append_cons_local 0 (curAcc ++ [p_new]) _ []
                  · intro q hq
                    rw [hlines_ch] at hq
                    rcases List.mem_append.mp hq with hq0 | hq1
                    · exact hdeg q hq0
                    · rcases List.mem_cons.mp hq1 with rfl | hq2
                      · omega
                      · rw [List.mem_singleton.mp hq2]; exact hpX_deg
              | succ m =>
                  let acc1 := curAcc ++ [axioms.getD j_orig 0]
                  have hacc1_get : acc1.getD curAcc.length 0 =
                      MvPolynomial.X x_oneIdx ^ (m + 1) *
                        (vs.map (MvPolynomial.X (R := R))).prod := by
                    rw [← hk, ← hax_orig]
                    exact list_getD_append_cons_local 0 curAcc _ []
                  have hm_le : m + 1 + vs.length ≤ w₀ := by
                    change k + vs.length = c.length at hsplit_len; omega
                  have hred := emitPowerDownBool_spec axioms x_oneIdx vs w₀ m hm_le
                    acc1 curAcc.length (by simp [acc1]) hacc1_get
                  let r := emitPowerDownBool (R := R) x_oneIdx vs m curAcc.length acc1.length
                  have hr_lines : pcLinesAux axioms curAcc (.axiomStep j_orig :: r.1) =
                      pcLinesAux axioms acc1 r.1 := by
                    dsimp only [pcLinesAux, pcEvalStep, acc1]
                  refine finish1 (.axiomStep j_orig :: r.1) r.2
                    (by rw [hr_lines]; exact hred.2.1) ?_ ?_
                  · rw [hr_lines, hred.2.2, hp_new_eq]
                  · intro q hq
                    rw [hr_lines] at hq
                    rcases hred.1 q hq with hq1 | hq_w
                    · rcases List.mem_append.mp hq1 with hq0 | hq_ax
                      · exact hdeg q hq0
                      · rw [List.mem_singleton.mp hq_ax, hax_orig, hk]
                        exact Nat.le_trans
                          (Nat.le_trans (polyDeg_pow_X_mul_prod_le x_oneIdx vs (m + 1)) hm_le)
                          hw₀_M
                    · exact Nat.le_trans hq_w hw₀_M
            · by_cases hj2 : j < cnf1.length + n
              · let u : Fin n := ⟨j - cnf1.length, by omega⟩
                have hj_eq : j = cnf1.length + u.val := by dsimp only [u]; omega
                have hp_eq : p_new = twinBoolAx R u := by
                  dsimp only [p_new, pcEvalStep, ax1]
                  rw [hj_eq, pcrAxioms_twin_getD R cnf1 u]
                have hax_u : axioms.getD (cnf.length + u.val) 0 = p_new := by
                  rw [hp_eq]; exact pcrAxioms_twin_getD R cnf u
                let chunk : List (PCStep R (2 * n)) :=
                  [.axiomStep (cnf.length + u.val), .mulVar curAcc.length x_oneIdx]
                have hlines_ch : pcLinesAux axioms curAcc chunk =
                    curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] := by
                  dsimp only [chunk, pcLinesAux, pcEvalStep]
                  rw [hax_u, list_getD_append_cons_local 0 curAcc p_new []]
                  simp [List.append_assoc]
                refine finish1 chunk (curAcc.length + 1) (by rw [hlines_ch]; simp) ?_ ?_
                · rw [hlines_ch]
                  have heq_a : curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] =
                      (curAcc ++ [p_new]) ++ [MvPolynomial.X x_oneIdx * p_new] := by simp
                  rw [heq_a, show curAcc.length + 1 = (curAcc ++ [p_new]).length by simp]
                  exact list_getD_append_cons_local 0 (curAcc ++ [p_new]) _ []
                · intro q hq
                  rw [hlines_ch] at hq
                  rcases List.mem_append.mp hq with hq0 | hq1
                  · exact hdeg q hq0
                  · rcases List.mem_cons.mp hq1 with rfl | hq2
                    · omega
                    · rw [List.mem_singleton.mp hq2]; exact hpX_deg
              · have hp0 : p_new = 0 := by
                  dsimp only [p_new, pcEvalStep, ax1]
                  have hge : (pcrAxioms R cnf1).length ≤ j := by
                    simp only [pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
                refine finish1 [] 0 (by simpa [pcLinesAux] using hpos) ?_ hdeg
                dsimp only [pcLinesAux]
                rw [h0, hp0, mul_zero]
        | boolStep idx =>
            let chunk : List (PCStep R (2 * n)) := [.boolStep idx, .mulVar curAcc.length x_oneIdx]
            have hlines_ch : pcLinesAux axioms curAcc chunk =
                curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] := by
              dsimp only [chunk, pcLinesAux, pcEvalStep, p_new]
              rw [list_getD_append_cons_local 0 curAcc _ []]
              simp [List.append_assoc]
            refine finish1 chunk (curAcc.length + 1) (by rw [hlines_ch]; simp) ?_ ?_
            · rw [hlines_ch]
              have heq_a : curAcc ++ [p_new, MvPolynomial.X x_oneIdx * p_new] =
                  (curAcc ++ [p_new]) ++ [MvPolynomial.X x_oneIdx * p_new] := by simp
              rw [heq_a, show curAcc.length + 1 = (curAcc ++ [p_new]).length by simp]
              exact list_getD_append_cons_local 0 (curAcc ++ [p_new]) _ []
            · intro q hq
              rw [hlines_ch] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact hdeg q hq0
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · omega
                · rw [List.mem_singleton.mp hq2]; exact hpX_deg
        | lincomb a i₁ b i₂ =>
            let j₁ := if i₁ < origAcc.length then idxMap.getD i₁ 0 else 0
            let j₂ := if i₂ < origAcc.length then idxMap.getD i₂ 0 else 0
            have hget_X : ∀ (k : Nat) (c : R),
                c • curAcc.getD (if k < origAcc.length then idxMap.getD k 0 else 0) 0 =
                  MvPolynomial.X x_oneIdx * (c • origAcc.getD k 0) := by
              intro k c
              by_cases hk : k < origAcc.length
              · simp only [hk, ↓reduceIte, (hinv k hk).2, mul_smul_comm]
              · simp only [hk, ↓reduceIte, h0, smul_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none, mul_zero]
            have hval_eq : a • curAcc.getD j₁ 0 + b • curAcc.getD j₂ 0 =
                MvPolynomial.X x_oneIdx * p_new := by
              dsimp only [p_new, pcEvalStep, j₁, j₂]
              rw [mul_add, ← hget_X i₁ a, ← hget_X i₂ b]
            refine finish1 [.lincomb a j₁ b j₂] curAcc.length (by simp [pcLinesAux]) ?_ ?_
            · dsimp only [pcLinesAux, pcEvalStep]
              rw [list_getD_append_cons_local 0 curAcc _ [], hval_eq]
            · intro q hq
              dsimp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact hdeg q hq0
              · rw [List.mem_singleton.mp hq1, hval_eq]; exact hpX_deg
        | mulVar i idx =>
            by_cases hi : i < origAcc.length
            · obtain ⟨hj_lt, hj_eq⟩ := hinv i hi
              let j := idxMap.getD i 0
              have hval_eq : MvPolynomial.X idx * curAcc.getD j 0 =
                  MvPolynomial.X x_oneIdx * p_new := by
                dsimp only [p_new, pcEvalStep, j]
                rw [hj_eq]; ring
              refine finish1 [.mulVar j idx] curAcc.length (by simp [pcLinesAux]) ?_ ?_
              · dsimp only [pcLinesAux, pcEvalStep]
                rw [list_getD_append_cons_local 0 curAcc _ [], hval_eq]
              · intro q hq
                dsimp only [pcLinesAux, pcEvalStep] at hq
                rcases List.mem_append.mp hq with hq0 | hq1
                · exact hdeg q hq0
                · rw [List.mem_singleton.mp hq1, hval_eq]; exact hpX_deg
            · have hp0 : p_new = 0 := by
                dsimp only [p_new, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero]
              refine finish1 [] 0 (by simpa [pcLinesAux] using hpos) ?_ hdeg
              dsimp only [pcLinesAux]
              rw [h0, hp0, mul_zero]
  obtain ⟨⟨st1, map1⟩, _, hpos1, h0_1, hinv1, hdeg1⟩ :=
    hsim1 pf1.steps [] [0] [] rfl (by simp) rfl (fun _ h => by simp at h)
      (fun p hp => polyDeg_mem_pcLines_le pf1 hp)
      (fun q hq => by rw [List.mem_singleton.mp hq]; simp [polyDeg])
  let lines1 := pcLines ax1 pf1.steps
  have hlines1_ne : lines1 ≠ [] := by
    intro hnil
    have h := pf1.last_one
    dsimp only [lines1, ax1] at hnil
    rw [hnil] at h; simp at h
  have hlast1_lt : lines1.length - 1 < lines1.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hlines1_ne) Nat.zero_lt_one
  have hlines1_last : lines1.getD (lines1.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast1_lt, Option.getD_some]
    have hgl : lines1.getLast? = some 1 := pf1.last_one
    rw [List.getLast?_eq_getElem?] at hgl
    have hsome : lines1[lines1.length - 1]? = some lines1[lines1.length - 1] :=
      List.getElem?_eq_getElem hlast1_lt
    rw [hsome] at hgl
    exact Option.some.inj hgl
  obtain ⟨hidx_x1_lt, hidx_x1_val⟩ := hinv1 (lines1.length - 1) hlast1_lt
  rw [show pcLinesAux ax1 [] pf1.steps = lines1 from rfl, hlines1_last, mul_one] at hidx_x1_val
  let accAfter1 := pcLinesAux axioms [0] st1
  let idx_x1 := map1.getD (lines1.length - 1) 0
  -- Bridge: derive `X x_zeroIdx - 1` using `twinBoolAx R l.var`.
  have htwin_split : twinBoolAx R l.var =
      MvPolynomial.X x_zeroIdx + MvPolynomial.X x_oneIdx - 1 := by
    dsimp only [twinBoolAx, x_zeroIdx, x_oneIdx, pcrLitIdx, negLit]
    (rcases l with ⟨v, (_ | _)⟩ <;> simp); ring
  let bridgeSteps : List (PCStep R (2 * n)) :=
    [.axiomStep (cnf.length + l.var.val), .lincomb 1 accAfter1.length (-1) idx_x1]
  let accMid := pcLinesAux axioms accAfter1 bridgeSteps
  let unitDiffIdx := accAfter1.length + 1
  have haccMid_eq : accMid =
      accAfter1 ++ [twinBoolAx R l.var, MvPolynomial.X x_zeroIdx - 1] := by
    dsimp only [accMid, bridgeSteps, pcLinesAux, pcEvalStep]
    have hax_l : axioms.getD (cnf.length + l.var.val) 0 = twinBoolAx R l.var :=
      pcrAxioms_twin_getD R cnf l.var
    rw [hax_l, list_getD_append_cons_local 0 accAfter1 (twinBoolAx R l.var) [],
      list_getD_append_left_local 0 hidx_x1_lt, hidx_x1_val, htwin_split,
      one_smul, neg_smul, one_smul]
    have hsub_x : MvPolynomial.X x_zeroIdx + MvPolynomial.X x_oneIdx - 1 +
        -MvPolynomial.X x_oneIdx = MvPolynomial.X x_zeroIdx - (1 : MvPolynomial (Fin (2 * n)) R) := by
      ring
    rw [hsub_x, List.append_assoc]
    rfl
  have hposMid : 0 < accMid.length := by rw [haccMid_eq]; simp
  have h0Mid : accMid.getD 0 0 = 0 := by
    rw [haccMid_eq, list_getD_append_left_local 0 hpos1, h0_1]
  have hu_lt_Mid : unitDiffIdx < accMid.length := by rw [haccMid_eq]; simp [unitDiffIdx]
  have hu_val_Mid : accMid.getD unitDiffIdx 0 = MvPolynomial.X x_zeroIdx - 1 := by
    rw [haccMid_eq]
    have heq_a : accAfter1 ++ [twinBoolAx R l.var, MvPolynomial.X x_zeroIdx - 1] =
        (accAfter1 ++ [twinBoolAx R l.var]) ++ [MvPolynomial.X x_zeroIdx - 1] := by simp
    rw [heq_a, show unitDiffIdx = (accAfter1 ++ [twinBoolAx R l.var]).length by simp [unitDiffIdx]]
    exact list_getD_append_cons_local 0 _ _ []
  have hdegMid : ∀ q ∈ accMid, polyDeg q ≤ M := by
    intro q hq
    rw [haccMid_eq] at hq
    rcases List.mem_append.mp hq with hq0 | hq1
    · exact hdeg1 q hq0
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · exact Nat.le_trans (polyDeg_twinBoolAx_le l.var) (by omega)
      · rw [List.mem_singleton.mp hq2]
        have hu_d : polyDeg (MvPolynomial.X x_zeroIdx - 1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
          dsimp only [polyDeg]; rw [sub_eq_add_neg]
          have h1 := MvPolynomial.totalDegree_add
            (MvPolynomial.X x_zeroIdx : MvPolynomial (Fin (2 * n)) R) (-1)
          have h2 := polyDeg_X_le (R := R) x_zeroIdx
          have h3 : (-1 : MvPolynomial (Fin (2 * n)) R).totalDegree = 0 := by
            have hs := polyDeg_neg (1 : MvPolynomial (Fin (2 * n)) R)
            dsimp only [polyDeg] at hs; rw [hs, MvPolynomial.totalDegree_one]
          dsimp only [polyDeg] at h2; omega
        omega
  -- Phase 2: Replay `pf0` directly using `emitStripUnitPow` at `unitDiffIdx`.
  have hsim0 : ∀ (ss : List (PCStep R (2 * n)))
      (origAcc curAcc : List (MvPolynomial (Fin (2 * n)) R)) (idxMap : List Nat),
      idxMap.length = origAcc.length →
      0 < curAcc.length →
      curAcc.getD 0 0 = 0 →
      unitDiffIdx < curAcc.length →
      curAcc.getD unitDiffIdx 0 = MvPolynomial.X x_zeroIdx - 1 →
      (∀ i < origAcc.length, idxMap.getD i 0 < curAcc.length ∧
        curAcc.getD (idxMap.getD i 0) 0 = origAcc.getD i 0) →
      (∀ p ∈ pcLinesAux ax0 origAcc ss, polyDeg p ≤ pf0.deg) →
      (∀ q ∈ curAcc, polyDeg q ≤ M) →
      ∃ stOut : List (PCStep R (2 * n)) × List Nat,
        let out := pcLinesAux axioms curAcc stOut.1
        stOut.2.length = (pcLinesAux ax0 origAcc ss).length ∧
        (∀ i < (pcLinesAux ax0 origAcc ss).length,
          stOut.2.getD i 0 < out.length ∧
          out.getD (stOut.2.getD i 0) 0 = (pcLinesAux ax0 origAcc ss).getD i 0) ∧
        (∀ q ∈ out, polyDeg q ≤ M) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc curAcc idxMap hlen _ _ _ _ hinv _ hdeg
        exact ⟨([], idxMap), hlen, hinv, hdeg⟩
    | cons s rest ih =>
        intro origAcc curAcc idxMap hlen hpos h0 hu_lt hu_val hinv hall_d0 hdeg
        let p_new := pcEvalStep ax0 origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hp_mem : p_new ∈ pcLinesAux ax0 origAcc (s :: rest) :=
          pcLinesAux_prefix_mem ax0 origAcc' rest p_new (by simp [origAcc'])
        have hp_deg : polyDeg p_new ≤ pf0.deg := hall_d0 p_new hp_mem
        have finish0 : ∀ (chunk : List (PCStep R (2 * n))) (newIdx : Nat),
            let curAcc' := pcLinesAux axioms curAcc chunk
            newIdx < curAcc'.length →
            curAcc'.getD newIdx 0 = p_new →
            (∀ q ∈ curAcc', polyDeg q ≤ M) →
            ∃ stOut : List (PCStep R (2 * n)) × List Nat,
              let out := pcLinesAux axioms curAcc stOut.1
              stOut.2.length = (pcLinesAux ax0 origAcc (s :: rest)).length ∧
              (∀ i < (pcLinesAux ax0 origAcc (s :: rest)).length,
                stOut.2.getD i 0 < out.length ∧
                out.getD (stOut.2.getD i 0) 0 =
                  (pcLinesAux ax0 origAcc (s :: rest)).getD i 0) ∧
              (∀ q ∈ out, polyDeg q ≤ M) := by
          intro chunk newIdx curAcc' hnew_lt hnew_val hdeg'
          let idxMap' := idxMap ++ [newIdx]
          have hpos' : 0 < curAcc'.length :=
            Nat.lt_of_lt_of_le hpos (pcLinesAux_length_ge axioms curAcc chunk)
          have h0' : curAcc'.getD 0 0 = 0 := by
            rw [pcLinesAux_getD_lt axioms curAcc chunk 0 hpos, h0]
          have hu_lt' : unitDiffIdx < curAcc'.length :=
            Nat.lt_of_lt_of_le hu_lt (pcLinesAux_length_ge axioms curAcc chunk)
          have hu_val' : curAcc'.getD unitDiffIdx 0 = MvPolynomial.X x_zeroIdx - 1 := by
            rw [pcLinesAux_getD_lt axioms curAcc chunk unitDiffIdx hu_lt, hu_val]
          have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < curAcc'.length ∧
              curAcc'.getD (idxMap'.getD i 0) 0 = origAcc'.getD i 0 := by
            intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < origAcc.length
            · obtain ⟨hj_lt, hj_eq⟩ := hinv i hlt
              rw [list_getD_append_left_local 0 (by omega), list_getD_append_left_local 0 hlt]
              exact ⟨Nat.lt_of_lt_of_le hj_lt (pcLinesAux_length_ge axioms curAcc chunk),
                by rw [pcLinesAux_getD_lt axioms curAcc chunk _ hj_lt, hj_eq]⟩
            · have hie : i = origAcc.length := by omega
              subst hie
              rw [show idxMap'.getD origAcc.length 0 = newIdx by
                    dsimp only [idxMap']
                    rw [← hlen]; exact list_getD_append_cons_local 0 idxMap newIdx [],
                  list_getD_append_cons_local 0 origAcc p_new []]
              exact ⟨hnew_lt, hnew_val⟩
          obtain ⟨⟨stR, mapR⟩, hlenR, hinvR, hdegR⟩ :=
            ih origAcc' curAcc' idxMap' (by simp [idxMap', origAcc', hlen])
              hpos' h0' hu_lt' hu_val' hinv' hall_d0 hdeg'
          refine ⟨(chunk ++ stR, mapR), ?_⟩
          dsimp only [pcLinesAux]
          rw [pcLinesAux_append]
          exact ⟨hlenR, hinvR, hdegR⟩
        cases s with
        | axiomStep j =>
            by_cases hj : j < cnf0.length
            · let c' := cnf0[j]
              have hc'_mem : c' ∈ cnf0 := List.getElem_mem hj
              have hex_c : ∃ c ∈ cnf, negLit l ∉ c ∧
                  c' = c.filter (fun x => decide (x ≠ negLit (negLit l))) :=
                mem_restrictedCNF_iff.mp hc'_mem
              let c := Classical.choose hex_c
              obtain ⟨hc_in, _, hc'_eq0⟩ := Classical.choose_spec hex_c
              have hc'_eq : c' = c.filter (fun x => decide (x ≠ l)) := by
                rw [hc'_eq0]
                exact List.filter_congr fun x _ => by simp [negLit_involutive_local l]
              let j_orig := cnf.idxOf c
              have hj_orig_lt : j_orig < cnf.length := List.idxOf_lt_length_of_mem hc_in
              have hcnf_j : cnf[j_orig] = c := List.getElem_idxOf hj_orig_lt
              have hc_len : c.length ≤ w₀ := Nat.le_trans (length_le_cnfMaxLen hc_in) hw₀
              obtain ⟨hsplit_p, hsplit_len, hsplit_c'⟩ := pcrClausePoly_split_lit R c l
              let k := (c.filter fun x => decide (x = l)).length
              let vs := (c.filter fun x => decide (x ≠ l)).map pcrLitIdx
              have hp_new_eq : p_new = (vs.map (MvPolynomial.X (R := R))).prod := by
                dsimp only [p_new, pcEvalStep, ax0]
                rw [pcrAxioms_clause_getD R cnf0 hj, show cnf0[j] = c' from rfl, hc'_eq,
                  ← hsplit_c']
              have hax_orig : axioms.getD j_orig 0 =
                  MvPolynomial.X x_zeroIdx ^ k * (vs.map (MvPolynomial.X (R := R))).prod := by
                dsimp only [axioms]
                rw [pcrAxioms_clause_getD R cnf hj_orig_lt, hcnf_j, hsplit_p]
              let acc1 := curAcc ++ [axioms.getD j_orig 0]
              have hacc1_get : acc1.getD curAcc.length 0 =
                  MvPolynomial.X x_zeroIdx ^ k * (vs.map (MvPolynomial.X (R := R))).prod := by
                rw [← hax_orig]; exact list_getD_append_cons_local 0 curAcc _ []
              have hu_lt1 : unitDiffIdx < acc1.length := by simp [acc1]; omega
              have hu_val1 : acc1.getD unitDiffIdx 0 = MvPolynomial.X x_zeroIdx - 1 := by
                rw [list_getD_append_left_local 0 hu_lt, hu_val]
              have hk_le : k + vs.length ≤ w₀ := by
                change k + vs.length = c.length at hsplit_len; omega
              have hred := emitStripUnitPow_spec axioms x_zeroIdx vs unitDiffIdx w₀ k hk_le
                acc1 curAcc.length hu_lt1 hu_val1 (by simp [acc1]) hacc1_get
              let r := emitStripUnitPow (R := R) x_zeroIdx vs unitDiffIdx k curAcc.length acc1.length
              have hr_lines : pcLinesAux axioms curAcc (.axiomStep j_orig :: r.1) =
                  pcLinesAux axioms acc1 r.1 := by
                dsimp only [pcLinesAux, pcEvalStep, acc1]
              refine finish0 (.axiomStep j_orig :: r.1) r.2
                (by rw [hr_lines]; exact hred.2.1) ?_ ?_
              · rw [hr_lines, hred.2.2, hp_new_eq]
              · intro q hq
                rw [hr_lines] at hq
                rcases hred.1 q hq with hq1 | hq_w
                · rcases List.mem_append.mp hq1 with hq0 | hq_ax
                  · exact hdeg q hq0
                  · rw [List.mem_singleton.mp hq_ax, hax_orig]
                    exact Nat.le_trans
                      (Nat.le_trans (polyDeg_pow_X_mul_prod_le x_zeroIdx vs k) hk_le) hw₀_M
                · exact Nat.le_trans hq_w hw₀_M
            · by_cases hj2 : j < cnf0.length + n
              · let u : Fin n := ⟨j - cnf0.length, by omega⟩
                have hj_eq : j = cnf0.length + u.val := by dsimp only [u]; omega
                have hax_u : axioms.getD (cnf.length + u.val) 0 = p_new := by
                  dsimp only [p_new, pcEvalStep, ax0, axioms]
                  rw [hj_eq, pcrAxioms_twin_getD R cnf0 u, pcrAxioms_twin_getD R cnf u]
                refine finish0 [.axiomStep (cnf.length + u.val)] curAcc.length
                  (by simp [pcLinesAux]) ?_ ?_
                · dsimp only [pcLinesAux, pcEvalStep]
                  rw [hax_u]; exact list_getD_append_cons_local 0 curAcc p_new []
                · intro q hq
                  dsimp only [pcLinesAux, pcEvalStep] at hq
                  rcases List.mem_append.mp hq with hq0 | hq1
                  · exact hdeg q hq0
                  · rw [List.mem_singleton.mp hq1, hax_u]; omega
              · have hp0 : p_new = 0 := by
                  dsimp only [p_new, pcEvalStep, ax0]
                  have hge : (pcrAxioms R cnf0).length ≤ j := by
                    simp only [pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
                refine finish0 [] 0 (by simpa [pcLinesAux] using hpos) ?_ hdeg
                dsimp only [pcLinesAux]; rw [h0, hp0]
        | boolStep idx =>
            refine finish0 [.boolStep idx] curAcc.length (by simp [pcLinesAux]) ?_ ?_
            · dsimp only [pcLinesAux, pcEvalStep, p_new]
              exact list_getD_append_cons_local 0 curAcc _ []
            · intro q hq
              dsimp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact hdeg q hq0
              · rw [List.mem_singleton.mp hq1]; exact Nat.le_trans hp_deg hpf0_M
        | lincomb a i₁ b i₂ =>
            let j₁ := if i₁ < origAcc.length then idxMap.getD i₁ 0 else 0
            let j₂ := if i₂ < origAcc.length then idxMap.getD i₂ 0 else 0
            have hget_id : ∀ k : Nat,
                curAcc.getD (if k < origAcc.length then idxMap.getD k 0 else 0) 0 =
                  origAcc.getD k 0 := by
              intro k
              by_cases hk : k < origAcc.length
              · simp only [hk, ↓reduceIte, (hinv k hk).2]
              · simp only [hk, ↓reduceIte, h0, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
            have hval_eq : a • curAcc.getD j₁ 0 + b • curAcc.getD j₂ 0 = p_new := by
              dsimp only [p_new, pcEvalStep, j₁, j₂]
              rw [hget_id i₁, hget_id i₂]
            refine finish0 [.lincomb a j₁ b j₂] curAcc.length (by simp [pcLinesAux]) ?_ ?_
            · dsimp only [pcLinesAux, pcEvalStep]
              rw [list_getD_append_cons_local 0 curAcc _ [], hval_eq]
            · intro q hq
              dsimp only [pcLinesAux, pcEvalStep] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact hdeg q hq0
              · rw [List.mem_singleton.mp hq1, hval_eq]; exact Nat.le_trans hp_deg hpf0_M
        | mulVar i idx =>
            by_cases hi : i < origAcc.length
            · obtain ⟨_, hj_eq⟩ := hinv i hi
              let j := idxMap.getD i 0
              have hval_eq : MvPolynomial.X idx * curAcc.getD j 0 = p_new := by
                dsimp only [p_new, pcEvalStep, j]; rw [hj_eq]
              refine finish0 [.mulVar j idx] curAcc.length (by simp [pcLinesAux]) ?_ ?_
              · dsimp only [pcLinesAux, pcEvalStep]
                rw [list_getD_append_cons_local 0 curAcc _ [], hval_eq]
              · intro q hq
                dsimp only [pcLinesAux, pcEvalStep] at hq
                rcases List.mem_append.mp hq with hq0 | hq1
                · exact hdeg q hq0
                · rw [List.mem_singleton.mp hq1, hval_eq]; exact Nat.le_trans hp_deg hpf0_M
            · have hp0 : p_new = 0 := by
                dsimp only [p_new, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero]
              refine finish0 [] 0 (by simpa [pcLinesAux] using hpos) ?_ hdeg
              dsimp only [pcLinesAux]; rw [h0, hp0]
  obtain ⟨⟨st0, map0⟩, _, hinv0, hdeg0⟩ :=
    hsim0 pf0.steps [] accMid [] rfl hposMid h0Mid hu_lt_Mid hu_val_Mid
      (fun _ h => by simp at h) (fun p hp => polyDeg_mem_pcLines_le pf0 hp) hdegMid
  let lines0 := pcLines ax0 pf0.steps
  have hlines0_ne : lines0 ≠ [] := by
    intro hnil
    have h := pf0.last_one
    dsimp only [lines0, ax0] at hnil
    rw [hnil] at h; simp at h
  have hlast0_lt : lines0.length - 1 < lines0.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hlines0_ne) Nat.zero_lt_one
  have hlines0_last : lines0.getD (lines0.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast0_lt, Option.getD_some]
    have hgl : lines0.getLast? = some 1 := pf0.last_one
    rw [List.getLast?_eq_getElem?] at hgl
    have hsome : lines0[lines0.length - 1]? = some lines0[lines0.length - 1] :=
      List.getElem?_eq_getElem hlast0_lt
    rw [hsome] at hgl
    exact Option.some.inj hgl
  obtain ⟨_, hfin0_val⟩ := hinv0 (lines0.length - 1) hlast0_lt
  rw [show pcLinesAux ax0 [] pf0.steps = lines0 from rfl, hlines0_last] at hfin0_val
  let finIdx0 := map0.getD (lines0.length - 1) 0
  let totalSteps : List (PCStep R (2 * n)) :=
    [.lincomb (0 : R) 0 0 0] ++ st1 ++ bridgeSteps ++ st0 ++ [.lincomb 1 finIdx0 0 0]
  have h0_init : pcLinesAux axioms [] [.lincomb (0 : R) 0 0 0] = [0] := by
    simp [pcLinesAux, pcEvalStep]
  have htot_lines : pcLines axioms totalSteps = pcLinesAux axioms accMid st0 ++ [1] := by
    dsimp only [pcLines, totalSteps]
    rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, h0_init]
    change pcLinesAux axioms (pcLinesAux axioms accMid st0) [.lincomb 1 finIdx0 0 0] = _
    dsimp only [pcLinesAux, pcEvalStep]
    rw [one_smul, zero_smul, add_zero, hfin0_val]
  refine ⟨⟨totalSteps, ?_⟩, ?_⟩
  · rw [htot_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · dsimp only [PCProof.deg]
    rw [htot_lines]
    refine list_foldl_max_all_le_local _ (Nat.zero_le _) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hq with hq0 | hq1
    · exact hdeg0 q hq0
    · rw [List.mem_singleton.mp hq1]
      have h1d : polyDeg (1 : MvPolynomial (Fin (2 * n)) R) = 0 := MvPolynomial.totalDegree_one
      rw [h1d]; exact Nat.zero_le _

/-! ## Section 5: Impagliazzo–Pudlák–Sgall `PCR` Size–Degree Theorem -/

private theorem fatMonoSum_eq_zero_imp {R : Type} [CommRing R] {n : Nat}
    {lines : List (MvPolynomial (Fin (2 * n)) R)} {d : Nat}
    (hf : fatMonoSum lines d = 0) :
    ∀ p ∈ lines, fatLineCount p d = 0 := by
  dsimp only [fatMonoSum] at hf
  induction lines with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hf
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hf.1
      · exact ih hf.2 q htl

private theorem ratio_pow_le_pcr {m n c b : Nat} (hm : m ≤ n) :
    (2 * m - c) ^ b * (2 * n) ^ b ≤ (2 * n - c) ^ b * (2 * m) ^ b := by
  have h1 : (2 * m - c) * (2 * n) ≤ (2 * n - c) * (2 * m) := by
    by_cases hc : c ≤ 2 * m
    · have h1_eq : (2 * m - c) * (2 * n) + c * (2 * n) = 2 * m * (2 * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hc]
      have h2_eq : (2 * n - c) * (2 * m) + c * (2 * m) = 2 * n * (2 * m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hmul_eq : 2 * m * (2 * n) = 2 * n * (2 * m) := Nat.mul_comm _ _
      have hc_le : c * (2 * m) ≤ c * (2 * n) := Nat.mul_le_mul_left c (by omega)
      omega
    · have hz : 2 * m - c = 0 := by omega
      rw [hz, Nat.zero_mul]; exact Nat.zero_le _
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 b

private theorem pcr_narrow_aux {R : Type} [CommRing R] [Nontrivial R] (w₀ d : Nat) :
    ∀ (m b : Nat) {n : Nat} {cnf : CNF n} {S : List (Fin n)} (π : PCRProof R cnf),
      S.length ≤ m →
      LinesVarsIn S (pcLines (pcrAxioms R cnf) π.steps) →
      cnfMaxLen cnf ≤ w₀ →
      (0 < S.length →
        fatMonoSum (pcLines (pcrAxioms R cnf) π.steps) d * (2 * S.length - (d + 1)) ^ b <
          (2 * S.length) ^ b) →
      ∃ π' : PCRProof R cnf, π'.deg ≤ max w₀ (d + 1) + b := by
  have of_nil : ∀ {n : Nat} {cnf : CNF n} (b : Nat) (π : PCRProof R cnf),
      cnfMaxLen cnf ≤ w₀ →
      LinesVarsIn ([] : List (Fin n)) (pcLines (pcrAxioms R cnf) π.steps) →
      ∃ π' : PCRProof R cnf, π'.deg ≤ max w₀ (d + 1) + b := by
    intro n cnf b π hw₀ hVars
    have hfz : ∀ p ∈ pcLines (pcrAxioms R cnf) π.steps, fatLineCount p d = 0 := by
      intro p hp
      dsimp only [fatLineCount, fatMonos]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro μ hμ hgt
      have hempty : μ.support = ∅ := by
        ext idx
        simp only [Finset.notMem_empty, iff_false]
        intro hidx
        cases hVars p hp μ hμ idx hidx
      rw [hempty, Finset.card_empty] at hgt
      omega
    obtain ⟨π', hdeg'⟩ := pcr_multilinearize_of_fatZero w₀ d hw₀ π hfz
    exact ⟨π', Nat.le_trans hdeg' (Nat.le_add_right _ _)⟩
  intro m
  induction m with
  | zero =>
      intro b n cnf S π hSm hVars hw₀ _
      have hS0 : S = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hSm)
      subst hS0; exact of_nil b π hw₀ hVars
  | succ m ih =>
      intro b n cnf S π hSm hVars hw₀ hfat
      by_cases hS0 : S.length = 0
      · have hSnil : S = [] := List.eq_nil_of_length_eq_zero hS0
        subst hSnil; exact of_nil b π hw₀ hVars
      · have hSpos : 0 < S.length := Nat.pos_of_ne_zero hS0
        have hfat_pos := hfat hSpos
        clear hfat
        let lines := pcLines (pcrAxioms R cnf) π.steps
        cases b with
        | zero =>
            have hf0 : fatMonoSum lines d = 0 := by
              have h := hfat_pos
              rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at h
              dsimp only [lines] at h ⊢
              omega
            obtain ⟨π', hdeg'⟩ :=
              pcr_multilinearize_of_fatZero w₀ d hw₀ π (fatMonoSum_eq_zero_imp hf0)
            exact ⟨π', hdeg'⟩
        | succ b' =>
            by_cases hf0 : fatMonoSum lines d = 0
            · obtain ⟨π', hdeg'⟩ :=
                pcr_multilinearize_of_fatZero w₀ d hw₀ π (fatMonoSum_eq_zero_imp hf0)
              exact ⟨π', Nat.le_trans hdeg' (Nat.le_add_right _ _)⟩
            · have hfpos : 0 < fatMonoSum lines d := Nat.pos_of_ne_zero hf0
              obtain ⟨l, hl_var, hl_heavy⟩ := exists_heavy_pcr_lit hSpos hVars hfpos
              let S' := S.filter (fun v => decide (v ≠ l.var))
              have hS'_len : S'.length + 1 ≤ S.length := length_filter_ne_lt S hl_var
              have hS'_m : S'.length ≤ m := by omega
              let pf1 := restrictPCRProof l π
              have hVars1 : LinesVarsIn S' (pcLines (pcrAxioms R (restrictedCNF cnf l)) pf1.steps) :=
                linesVarsIn_restrictPCRProof l hVars
              have hw1 : cnfMaxLen (restrictedCNF cnf l) ≤ w₀ :=
                Nat.le_trans (restrictedCNF_maxLen_le cnf l) hw₀
              have hfat1 : 0 < S'.length →
                  fatMonoSum (pcLines (pcrAxioms R (restrictedCNF cnf l)) pf1.steps) d *
                    (2 * S'.length - (d + 1)) ^ b' < (2 * S'.length) ^ b' := by
                intro hS'pos
                let F1 := fatMonoSum (pcLines (pcrAxioms R (restrictedCNF cnf l)) pf1.steps) d
                have hred : F1 + pcrVarHits lines d (pcrLitIdx l) ≤ fatMonoSum lines d :=
                  fatMonoSum_restrictPCRProof_le π d l
                have h2n_F1 : 2 * S.length * F1 ≤ (2 * S.length - (d + 1)) * fatMonoSum lines d := by
                  have hmul := Nat.mul_le_mul_left (2 * S.length) hred
                  rw [Nat.mul_add] at hmul
                  have hsub : 2 * S.length * fatMonoSum lines d - (d + 1) * fatMonoSum lines d =
                      (2 * S.length - (d + 1)) * fatMonoSum lines d :=
                    (Nat.sub_mul (2 * S.length) (d + 1) (fatMonoSum lines d)).symm
                  dsimp only [lines] at hl_heavy hmul hsub ⊢
                  omega
                have hpow_n : F1 * (2 * S.length - (d + 1)) ^ b' < (2 * S.length) ^ b' := by
                  have hstep : 2 * S.length * (F1 * (2 * S.length - (d + 1)) ^ b') <
                      2 * S.length * (2 * S.length) ^ b' := by
                    calc 2 * S.length * (F1 * (2 * S.length - (d + 1)) ^ b')
                        = (2 * S.length * F1) * (2 * S.length - (d + 1)) ^ b' :=
                          (Nat.mul_assoc _ _ _).symm
                      _ ≤ ((2 * S.length - (d + 1)) * fatMonoSum lines d) *
                            (2 * S.length - (d + 1)) ^ b' :=
                          Nat.mul_le_mul_right _ h2n_F1
                      _ = (fatMonoSum lines d * (2 * S.length - (d + 1))) *
                            (2 * S.length - (d + 1)) ^ b' := by
                          rw [Nat.mul_comm _ (fatMonoSum lines d)]
                      _ = fatMonoSum lines d *
                            ((2 * S.length - (d + 1)) * (2 * S.length - (d + 1)) ^ b') :=
                          Nat.mul_assoc _ _ _
                      _ = fatMonoSum lines d * (2 * S.length - (d + 1)) ^ (b' + 1) := by
                          rw [← Nat.pow_succ']
                      _ < (2 * S.length) ^ (b' + 1) := hfat_pos
                      _ = 2 * S.length * (2 * S.length) ^ b' := by rw [Nat.pow_succ']
                  exact Nat.lt_of_mul_lt_mul_left hstep
                have hratio := ratio_pow_le_pcr (c := d + 1) (b := b')
                  (Nat.le_trans (Nat.le_add_right _ 1) hS'_len)
                have hfinal : (F1 * (2 * S'.length - (d + 1)) ^ b') * (2 * S.length) ^ b' <
                    (2 * S'.length) ^ b' * (2 * S.length) ^ b' := by
                  calc (F1 * (2 * S'.length - (d + 1)) ^ b') * (2 * S.length) ^ b'
                      = F1 * ((2 * S'.length - (d + 1)) ^ b' * (2 * S.length) ^ b') :=
                        Nat.mul_assoc _ _ _
                    _ ≤ F1 * ((2 * S.length - (d + 1)) ^ b' * (2 * S'.length) ^ b') :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (F1 * (2 * S.length - (d + 1)) ^ b') * (2 * S'.length) ^ b' := by
                        rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ b' * (2 * S'.length) ^ b' :=
                        Nat.mul_lt_mul_of_pos_right hpow_n
                          (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ b' * (2 * S.length) ^ b' := Nat.mul_comm _ _
                exact Nat.lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf1', hw1'⟩ := ih b' pf1 hS'_m hVars1 hw1 hfat1
              let pf0 := restrictPCRProof (negLit l) π
              have hS'_eq : S.filter (fun v => decide (v ≠ (negLit l).var)) = S' := rfl
              have hVars0 : LinesVarsIn S'
                  (pcLines (pcrAxioms R (restrictedCNF cnf (negLit l))) pf0.steps) :=
                hS'_eq ▸ linesVarsIn_restrictPCRProof (negLit l) hVars
              have hw0 : cnfMaxLen (restrictedCNF cnf (negLit l)) ≤ w₀ :=
                Nat.le_trans (restrictedCNF_maxLen_le cnf (negLit l)) hw₀
              have hfat0 : 0 < S'.length →
                  fatMonoSum (pcLines (pcrAxioms R (restrictedCNF cnf (negLit l))) pf0.steps) d *
                    (2 * S'.length - (d + 1)) ^ (b' + 1) < (2 * S'.length) ^ (b' + 1) := by
                intro hS'pos
                let F0 :=
                  fatMonoSum (pcLines (pcrAxioms R (restrictedCNF cnf (negLit l))) pf0.steps) d
                have hred0 : F0 ≤ fatMonoSum lines d := by
                  have hr := fatMonoSum_restrictPCRProof_le π d (negLit l)
                  dsimp only [F0, pf0, lines] at hr ⊢; omega
                have hratio := ratio_pow_le_pcr (c := d + 1) (b := b' + 1)
                  (Nat.le_trans (Nat.le_add_right _ 1) hS'_len)
                have hfinal :
                    (F0 * (2 * S'.length - (d + 1)) ^ (b' + 1)) * (2 * S.length) ^ (b' + 1) <
                      (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := by
                  calc (F0 * (2 * S'.length - (d + 1)) ^ (b' + 1)) * (2 * S.length) ^ (b' + 1)
                      ≤ (fatMonoSum lines d * (2 * S'.length - (d + 1)) ^ (b' + 1)) *
                          (2 * S.length) ^ (b' + 1) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hred0)
                    _ = fatMonoSum lines d *
                          ((2 * S'.length - (d + 1)) ^ (b' + 1) * (2 * S.length) ^ (b' + 1)) :=
                        Nat.mul_assoc _ _ _
                    _ ≤ fatMonoSum lines d *
                          ((2 * S.length - (d + 1)) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1)) :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (fatMonoSum lines d * (2 * S.length - (d + 1)) ^ (b' + 1)) *
                          (2 * S'.length) ^ (b' + 1) := by
                        rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1) :=
                        Nat.mul_lt_mul_of_pos_right hfat_pos
                          (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := Nat.mul_comm _ _
                exact Nat.lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf0', hw0'⟩ := ih (b' + 1) pf0 hS'_m hVars0 hw0 hfat0
              obtain ⟨π', hw'⟩ := stitch_restricted_pcr_proofs hw₀ l pf1' pf0'
              refine ⟨π', Nat.le_trans hw' ?_⟩
              omega

private theorem pow_add_ge_bernoulli_pcr (x c t : Nat) (ht : 1 ≤ t) :
    x ^ t + t * c * x ^ (t - 1) ≤ (x + c) ^ t := by
  induction t with
  | zero => cases ht
  | succ t ih =>
      cases t with
      | zero => simp
      | succ t' =>
          have ih' := ih (Nat.succ_le_succ (Nat.zero_le _))
          have hm := Nat.mul_le_mul_left (x + c) ih'
          rw [← Nat.pow_succ', show t' + 1 - 1 = t' from rfl] at hm
          have h0 : x * x ^ (t' + 1) = x ^ (t' + 2) := by rw [← Nat.pow_succ']
          have h1 : x * ((t' + 1) * c * x ^ t') = (t' + 1) * c * x ^ (t' + 1) := by
            rw [Nat.mul_left_comm, ← Nat.pow_succ']
          have h2 : c * x ^ (t' + 1) + (t' + 1) * c * x ^ (t' + 1) =
              (t' + 2) * c * x ^ (t' + 1) := by
            rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul 1 (t' + 1) c, Nat.one_mul,
              Nat.add_mul c ((t' + 1) * c) (x ^ (t' + 1))]
          have h3 : c * ((t' + 1) * c * x ^ t') = (t' + 1) * c * c * x ^ t' := by
            rw [Nat.mul_left_comm, ← Nat.mul_assoc]
          have hexp : (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t') =
              x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
            calc (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t')
                = (x * x ^ (t' + 1) + c * x ^ (t' + 1)) +
                  (x * ((t' + 1) * c * x ^ t') + c * ((t' + 1) * c * x ^ t')) := by
                    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              _ = x ^ (t' + 2) + c * x ^ (t' + 1) +
                  ((t' + 1) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t') := by
                    rw [h0, h1, h3]
              _ = x ^ (t' + 2) + (c * x ^ (t' + 1) + (t' + 1) * c * x ^ (t' + 1)) +
                  (t' + 1) * c * c * x ^ t' := by omega
              _ = x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
                    rw [h2]
          rw [hexp, show Nat.succ (t' + 1) = t' + 2 from rfl] at hm
          change x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) ≤ (x + c) ^ (t' + 2)
          omega

private theorem two_mul_pow_le_of_mul_ge_pcr {n c t : Nat} (hcn : c ≤ 2 * n) (ht : 1 ≤ t)
    (hge : 2 * n ≤ (t + 1) * c) : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t := by
  let x := 2 * n - c
  have hxc : x + c = 2 * n := Nat.sub_add_cancel hcn
  have htc : x ≤ t * c := by
    rw [Nat.add_mul, Nat.one_mul] at hge
    dsimp only [x]; omega
  have hpow : x ^ t = x * x ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ t' => rw [Nat.pow_succ']; rfl
  have h1 : 2 * x ^ t = x ^ t + x * x ^ (t - 1) := by rw [← hpow]; omega
  have h2 : x * x ^ (t - 1) ≤ t * c * x ^ (t - 1) := Nat.mul_le_mul_right _ htc
  have h3 := pow_add_ge_bernoulli_pcr x c t ht
  rw [hxc] at h3
  change 2 * x ^ t ≤ (2 * n) ^ t
  omega

/-- **Impagliazzo–Pudlák–Sgall (*CC* 1999) Algebraic `PCR` Size–Degree Theorem:**
over any nontrivial commutative ring `R` (and in particular every `[Field F]`), if every
`PCRProof R cnf` has degree `≥ w`, then every `π : PCRProof R cnf` satisfies
`2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size`. -/
theorem pcr_degree_to_monomial_size_lb {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} {cnf : CNF n} {w : Nat}
    (hmin : ∀ π' : PCRProof R cnf, w ≤ π'.deg) (π : PCRProof R cnf) :
    2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size := by
  by_cases hn : n = 0
  · subst hn
    have hz : (w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * 0) = 0 := by rw [Nat.mul_zero, Nat.div_zero]
    rw [hz, Nat.pow_zero]; exact π.one_le_size
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let w₀ := cnfMaxLen cnf
    let w₁ := w₀ + 1
    let Δ := w - w₁
    let K := Δ ^ 2 / (8 * n)
    change 2 ^ K ≤ π.size
    by_cases hK0 : K = 0
    · rw [hK0, Nat.pow_zero]; exact π.one_le_size
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have h8n_le : 8 * n ≤ Δ ^ 2 := by
        have h1 : 8 * n ≤ K * (8 * n) := Nat.le_mul_of_pos_left (8 * n) hK_pos
        exact Nat.le_trans h1 (Nat.div_mul_le_self (Δ ^ 2) (8 * n))
      have hΔ_ge3 : 3 ≤ Δ := by
        by_contra hlt3
        have hle2 : Δ ≤ 2 := by omega
        have hsq4 : Δ ^ 2 ≤ 4 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul hle2 hle2
        omega
      have hw_gt1 : w₁ < w := by dsimp only [Δ] at hΔ_ge3; omega
      obtain ⟨π_ml, hml_deg⟩ := pcr_multilinearize_of_fatZero w₀ (2 * n) (le_refl _) π
        (fatMonoSum_eq_zero_imp (fatMonoSum_two_mul_eq_zero _))
      have hw_ub : w ≤ max w₀ (2 * n + 1) := Nat.le_trans (hmin π_ml) hml_deg
      have hw_le_2n1 : w ≤ 2 * n + 1 := by
        have hw₀_lt : w₀ < w := by dsimp only [w₁] at hw_gt1; omega
        omega
      let a := (Δ - 1) / 2
      let b := Δ - 1 - a
      let d := w₀ + a
      let c := d + 1
      have ha_b : a + b = Δ - 1 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
      have h2a_le : 2 * a ≤ Δ - 1 := Nat.mul_div_le (Δ - 1) 2
      have hb_pos : 1 ≤ b := by dsimp only [b]; omega
      have ha_le_Δ2 : a + 2 ≤ Δ := by omega
      have hc_lt : c < 2 * n := by
        dsimp only [c, d, Δ, w₁] at ha_le_Δ2 hw_gt1 ⊢; omega
      have hcd_le : c ≤ 2 * n := Nat.le_of_lt hc_lt
      have hmax_db : max w₀ (d + 1) + b = w - 1 := by
        dsimp only [d, Δ, w₁] at ha_b hw_gt1 ⊢; omega
      have h4bc : Δ ^ 2 < 4 * (b + 1) * c := by
        have hc_ge : a + 1 ≤ c := by dsimp only [c, d]; omega
        have h2a_eq : 2 * a + (Δ - 1) % 2 = Δ - 1 := Nat.div_add_mod (Δ - 1) 2
        have h_mod : (Δ - 1) % 2 = 0 ∨ (Δ - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        have h4sq : 4 * (a + 1) * (a + 1) = (2 * (a + 1)) ^ 2 := by
          rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two, Nat.mul_assoc]
        rcases h_mod with hm0 | hm1
        · have hb_eq : b = a := by omega
          have hΔ_lt : Δ < 2 * (a + 1) := by omega
          have hsq_lt : Δ ^ 2 < 4 * (a + 1) * (a + 1) := by
            rw [h4sq, Nat.pow_two, Nat.pow_two]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left Δ (Nat.le_of_lt hΔ_lt))
              (Nat.mul_lt_mul_of_pos_right hΔ_lt (Nat.succ_pos _))
          have hle : 4 * (a + 1) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact Nat.lt_of_lt_of_le hsq_lt hle
        · have hb_eq : b = a + 1 := by omega
          have hΔ_eq : Δ = 2 * (a + 1) := by omega
          have hsq_eq : Δ ^ 2 = 4 * (a + 1) * (a + 1) := by rw [hΔ_eq, ← h4sq]
          have hlt1 : 4 * (a + 1) * (a + 1) < 4 * (a + 2) * (a + 1) := by
            have h4pos : 0 < 4 * (a + 1) := Nat.mul_pos (Nat.zero_lt_succ 3) (Nat.succ_pos _)
            have h2 : 4 * (a + 2) * (a + 1) = 4 * (a + 1) * (a + 2) :=
              Nat.mul_right_comm 4 (a + 2) (a + 1)
            rw [h2]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h4pos
          have hle2 : 4 * (a + 2) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact Nat.lt_of_lt_of_le (hsq_eq ▸ hlt1) hle2
      have h2nK : 2 * n * K < (b + 1) * c := by
        have hdm := Nat.div_mul_le_self (Δ ^ 2) (8 * n)
        have h8 : 8 * n * K ≤ Δ ^ 2 := by dsimp only [K]; rw [Nat.mul_comm]; exact hdm
        have h4 : 4 * (2 * n * K) < 4 * ((b + 1) * c) := by
          rw [← Nat.mul_assoc 4 (2 * n) K, ← Nat.mul_assoc 4 2 n, show 4 * 2 = 8 from rfl,
            ← Nat.mul_assoc 4 (b + 1) c]
          exact Nat.lt_of_le_of_lt h8 h4bc
        exact Nat.lt_of_mul_lt_mul_left h4
      let t := b / K
      have hbt : b < K * (t + 1) := by
        have hdm := Nat.div_add_mod b K
        have hmod := Nat.mod_lt b hK_pos
        dsimp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
      have htc_ge : 2 * n ≤ (t + 1) * c := by
        have hmul : 2 * n * K < K * (t + 1) * c :=
          Nat.lt_of_lt_of_le h2nK (Nat.mul_le_mul_right c hbt)
        rw [Nat.mul_comm (2 * n) K, Nat.mul_assoc] at hmul
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
      have ht_pos : 1 ≤ t := by
        rcases Nat.lt_or_ge t 1 with hlt | hge
        · exfalso
          have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
          rw [ht0, Nat.zero_add, Nat.one_mul] at htc_ge
          exact Nat.not_lt_of_le htc_ge hc_lt
        · exact hge
      have htwo_t : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t :=
        two_mul_pow_le_of_mul_ge_pcr hcd_le ht_pos htc_ge
      have hpow_tK : 2 ^ K * (2 * n - c) ^ (t * K) ≤ (2 * n) ^ (t * K) := by
        have h1 : (2 * (2 * n - c) ^ t) ^ K ≤ ((2 * n) ^ t) ^ K := Nat.pow_le_pow_left htwo_t K
        rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have htk_le : t * K ≤ b := Nat.div_mul_le_self b K
      have hpow_b : 2 ^ K * (2 * n - c) ^ b ≤ (2 * n) ^ b := by
        let r := b - t * K
        have hbr : t * K + r = b := Nat.add_sub_cancel' htk_le
        have hr_le : (2 * n - c) ^ r ≤ (2 * n) ^ r := Nat.pow_le_pow_left (Nat.sub_le (2 * n) c) r
        calc 2 ^ K * (2 * n - c) ^ b
            = 2 ^ K * ((2 * n - c) ^ (t * K) * (2 * n - c) ^ r) := by rw [← hbr, Nat.pow_add]
          _ = (2 ^ K * (2 * n - c) ^ (t * K)) * (2 * n - c) ^ r := (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 * n) ^ (t * K) * (2 * n) ^ r := Nat.mul_le_mul hpow_tK hr_le
          _ = (2 * n) ^ b := by rw [← Nat.pow_add, hbr]
      rcases Nat.lt_or_ge π.size (2 ^ K) with hS_lt | hge
      · exfalso
        let S := List.finRange n
        have hS_len : S.length = n := List.length_finRange
        have hVars_S : LinesVarsIn S (pcLines (pcrAxioms R cnf) π.steps) :=
          fun _ _ _ _ idx _ => List.mem_finRange (pcrUnvar idx)
        have hfat_cond : 0 < S.length →
            fatMonoSum (pcLines (pcrAxioms R cnf) π.steps) d * (2 * S.length - (d + 1)) ^ b <
              (2 * S.length) ^ b := by
          intro _
          rw [hS_len]
          have hf_lt : fatMonoSum (pcLines (pcrAxioms R cnf) π.steps) d < 2 ^ K :=
            Nat.lt_trans (fatMonoSum_lt_pcrSize π d) hS_lt
          have hpos_base : 0 < (2 * n - (d + 1)) ^ b := by
            dsimp only [c] at hc_lt
            exact Nat.pow_pos (by omega)
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf_lt hpos_base) hpow_b
        obtain ⟨π', hdeg'⟩ := pcr_narrow_aux w₀ d n b π (by rw [hS_len]) hVars_S (le_refl _)
          hfat_cond
        have hw_le := hmin π'
        rw [hmax_db] at hdeg'
        omega
      · exact hge

/-- Duplicate-free specialization of `pcr_degree_to_monomial_size_lb` replacing `cnfMaxLen cnf`
with semantic clause width `cnfWidth cnf`. -/
theorem pcr_degree_to_monomial_size_lb_nodup {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} {cnf : CNF n} {w : Nat}
    (hnd : ∀ c ∈ cnf, c.Nodup)
    (hmin : ∀ π' : PCRProof R cnf, w ≤ π'.deg) (π : PCRProof R cnf) :
    2 ^ ((w - (cnfWidth cnf + 1)) ^ 2 / (8 * n)) ≤ π.size := by
  rw [← cnfMaxLen_eq_cnfWidth_of_nodup hnd]
  exact pcr_degree_to_monomial_size_lb hmin π

/-! ## Section 6: `PCR` Partial-Restriction & Variable-Projection Pullback -/

/-- Algebra homomorphism mapping `PCR` twin variables along `varMap : Fin N₁ → Sum Bool (Fin N₂)`
(`Sum.inl b` fixes variable `u := b`; `Sum.inr w` maps `u` to variable `w`). -/
noncomputable def projPCRHom (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    MvPolynomial (Fin (2 * N₁)) R →ₐ[R] MvPolynomial (Fin (2 * N₂)) R :=
  MvPolynomial.aeval fun idx =>
    match varMap (pcrUnvar idx) with
    | Sum.inl b => if b == pcrPol idx then 1 else 0
    | Sum.inr w => MvPolynomial.X (pcrVar w (pcrPol idx))

private theorem projPCRHom_pcrClausePoly_fixedTrue (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) {c : Clause N₁}
    (hft : clauseFixedTrue varMap c = true) :
    projPCRHom R varMap (pcrClausePoly R c) = 0 := by
  dsimp only [pcrClausePoly, clauseFixedTrue] at hft ⊢
  induction c with
  | nil => cases hft
  | cons l ls ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hft
      simp only [List.map_cons, List.prod_cons, map_mul]
      rcases hft with hl | hls
      · dsimp only [litFixedTrue] at hl
        cases hvm : varMap l.var with
        | inl b =>
            rw [hvm] at hl
            have hb : b = l.sign := of_decide_eq_true (by simpa [beq_iff_eq] using hl)
            have hX0 : projPCRHom R varMap (MvPolynomial.X (pcrVar l.var (!l.sign))) = 0 := by
              simp [projPCRHom, hvm, hb]
            rw [hX0, zero_mul]
        | inr w => rw [hvm] at hl; cases hl
      · rw [ih hls, mul_zero]

private theorem projPCRHom_pcrClausePoly_notFixed (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) {c : Clause N₁}
    (hnf : clauseFixedTrue varMap c = false) :
    projPCRHom R varMap (pcrClausePoly R c) = pcrClausePoly R (projClause varMap c) := by
  dsimp only [pcrClausePoly, clauseFixedTrue, projClause] at hnf ⊢
  induction c with
  | nil => simp
  | cons l ls ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hnf
      simp only [List.map_cons, List.prod_cons, map_mul, List.filterMap_cons]
      dsimp only [litFixedTrue] at hnf
      cases hvm : varMap l.var with
      | inl b =>
          have hne : b ≠ l.sign := by
            have h := hnf.1; rw [hvm] at h
            intro he; subst he; simp at h
          have hX1 : projPCRHom R varMap (MvPolynomial.X (pcrVar l.var (!l.sign))) = 1 := by
            cases b <;> cases hs : l.sign <;> simp_all [projPCRHom, hvm]
          rw [hX1, one_mul, ih hnf.2]
      | inr w =>
          have hXw : projPCRHom R varMap (MvPolynomial.X (pcrVar l.var (!l.sign))) =
              MvPolynomial.X (pcrVar w (!l.sign)) := by
            simp [projPCRHom, hvm]
          simp only [List.map_cons, List.prod_cons]
          rw [hXw, ih hnf.2]

private theorem projPCRHom_twinBoolAx (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (u : Fin N₁) :
    projPCRHom R varMap (twinBoolAx R u) =
      match varMap u with
      | Sum.inl _ => 0
      | Sum.inr w => twinBoolAx R w := by
  dsimp only [twinBoolAx]
  rw [map_sub, map_add, map_one]
  cases hvm : varMap u with
  | inl b =>
      cases b <;> simp [projPCRHom, hvm]
  | inr w =>
      simp [projPCRHom, hvm, twinBoolAx]

private theorem projPCRHom_boolStep (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (idx : Fin (2 * N₁)) :
    projPCRHom R varMap (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) =
      match varMap (pcrUnvar idx) with
      | Sum.inl _ => 0
      | Sum.inr w =>
          MvPolynomial.X (pcrVar w (pcrPol idx)) ^ 2 -
            MvPolynomial.X (pcrVar w (pcrPol idx)) := by
  rw [map_sub, map_pow]
  cases hvm : varMap (pcrUnvar idx) with
  | inl b =>
      cases b <;> cases hp : pcrPol idx <;> simp [projPCRHom, hvm, hp]
  | inr w =>
      simp [projPCRHom, hvm]

private def projPCRStep {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (cnf₁ : CNF N₁) (cnf₂ : CNF N₂)
    (prevLen : Nat) : PCStep R (2 * N₁) → PCStep R (2 * N₂)
  | .axiomStep j =>
      if hj : j < cnf₁.length then
        let c := cnf₁[j]
        if clauseFixedTrue varMap c then .lincomb 0 0 0 0
        else .axiomStep (cnf₂.idxOf (projClause varMap c))
      else if hj2 : j < cnf₁.length + N₁ then
        let u : Fin N₁ := ⟨j - cnf₁.length, by omega⟩
        match varMap u with
        | Sum.inl _ => .lincomb 0 0 0 0
        | Sum.inr w => .axiomStep (cnf₂.length + w.val)
      else .lincomb 0 0 0 0
  | .boolStep idx =>
      match varMap (pcrUnvar idx) with
      | Sum.inl _ => .lincomb 0 0 0 0
      | Sum.inr w => .boolStep (pcrVar w (pcrPol idx))
  | .lincomb a i₁ b i₂ =>
      let j₁ := if i₁ < prevLen then i₁ + 1 else 0
      let j₂ := if i₂ < prevLen then i₂ + 1 else 0
      .lincomb a j₁ b j₂
  | .mulVar i idx =>
      if i < prevLen then
        match varMap (pcrUnvar idx) with
        | Sum.inl b =>
            if b == pcrPol idx then .lincomb 1 (i + 1) 0 0 else .lincomb 0 0 0 0
        | Sum.inr w => .mulVar (i + 1) (pcrVar w (pcrPol idx))
      else .lincomb 0 0 0 0

private def projPCRStepsLoop {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (cnf₁ : CNF N₁) (cnf₂ : CNF N₂) :
    Nat → List (PCStep R (2 * N₁)) → List (PCStep R (2 * N₂))
  | _, [] => []
  | prevLen, s :: ss =>
      projPCRStep varMap cnf₁ cnf₂ prevLen s ::
        projPCRStepsLoop varMap cnf₁ cnf₂ (prevLen + 1) ss

private theorem projPCRStepsLoop_spec {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂) :
    ∀ (ss : List (PCStep R (2 * N₁))) (origAcc : List (MvPolynomial (Fin (2 * N₁)) R)),
      pcLinesAux (pcrAxioms R cnf₂)
        (0 :: origAcc.map (projPCRHom R varMap))
        (projPCRStepsLoop varMap cnf₁ cnf₂ origAcc.length ss) =
      0 :: (pcLinesAux (pcrAxioms R cnf₁) origAcc ss).map (projPCRHom R varMap) := by
  intro ss
  induction ss with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro origAcc
      let accP := (0 : MvPolynomial (Fin (2 * N₂)) R) :: origAcc.map (projPCRHom R varMap)
      have hzero : accP.getD 0 0 = 0 := rfl
      have hget : ∀ i : Nat, i < origAcc.length →
          accP.getD (i + 1) 0 = projPCRHom R varMap (origAcc.getD i 0) := by
        intro i hi
        have hi_map : i < (origAcc.map (projPCRHom R varMap)).length := by simp [hi]
        dsimp only [accP]
        rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hi_map, List.getElem_map, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hstep_eq : pcEvalStep (pcrAxioms R cnf₂) accP
          (projPCRStep varMap cnf₁ cnf₂ origAcc.length s) =
          projPCRHom R varMap (pcEvalStep (pcrAxioms R cnf₁) origAcc s) := by
        cases s with
        | axiomStep j =>
            dsimp only [projPCRStep, pcEvalStep]
            by_cases hj : j < cnf₁.length
            · simp only [hj, ↓reduceDIte]
              rw [pcrAxioms_clause_getD R cnf₁ hj]
              cases hft : clauseFixedTrue varMap cnf₁[j] with
              | true =>
                  simp only [↓reduceIte, pcEvalStep, zero_smul, add_zero,
                    projPCRHom_pcrClausePoly_fixedTrue R varMap hft]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, pcEvalStep,
                    projPCRHom_pcrClausePoly_notFixed R varMap hft]
                  have hmem2 : projClause varMap cnf₁[j] ∈ cnf₂ :=
                    hax cnf₁[j] (List.getElem_mem hj) hft
                  have hidx2 : cnf₂.idxOf (projClause varMap cnf₁[j]) < cnf₂.length :=
                    List.idxOf_lt_length_of_mem hmem2
                  rw [pcrAxioms_clause_getD R cnf₂ hidx2, List.getElem_idxOf hidx2]
            · simp only [hj, ↓reduceDIte]
              by_cases hj2 : j < cnf₁.length + N₁
              · simp only [hj2, ↓reduceDIte]
                let u : Fin N₁ := ⟨j - cnf₁.length, by omega⟩
                have hj_eq : j = cnf₁.length + u.val := by dsimp only [u]; omega
                conv_rhs => rw [hj_eq, pcrAxioms_twin_getD R cnf₁ u, projPCRHom_twinBoolAx R varMap u]
                dsimp only [u]
                cases hvm : varMap ⟨j - cnf₁.length, by omega⟩ with
                | inl b => simp [pcEvalStep]
                | inr w =>
                    dsimp only [pcEvalStep]
                    exact pcrAxioms_twin_getD R cnf₂ w
              · simp only [hj2, ↓reduceDIte, pcEvalStep, zero_smul, add_zero]
                have hge : (pcrAxioms R cnf₁).length ≤ j := by
                  simp only [pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                  omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
                  map_zero]
        | boolStep idx =>
            dsimp only [projPCRStep, pcEvalStep]
            rw [projPCRHom_boolStep R varMap idx]
            cases varMap (pcrUnvar idx) <;> simp [pcEvalStep]
        | lincomb a i₁ b i₂ =>
            dsimp only [projPCRStep, pcEvalStep]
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
            dsimp only [projPCRStep, pcEvalStep]
            by_cases hi : i < origAcc.length
            · simp only [hi, ↓reduceIte]
              rw [map_mul]
              cases hvm : varMap (pcrUnvar idx) with
              | inl b =>
                  by_cases hbp : b = pcrPol idx
                  · have hbeq : (b == pcrPol idx) = true := beq_iff_eq.mpr hbp
                    simp only [hbeq, ↓reduceIte, pcEvalStep]
                    rw [hget i hi]
                    simp [projPCRHom, hvm, hbp]
                  · have hbeq : (b == pcrPol idx) = false := beq_eq_false_iff_ne.mpr hbp
                    simp [hbeq, pcEvalStep, projPCRHom, hvm, hbp]
              | inr w =>
                  dsimp only [pcEvalStep]; rw [hget i hi]; simp [projPCRHom, hvm]
            · simp only [hi, ↓reduceIte, pcEvalStep, zero_smul, add_zero,
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                Option.getD_none, mul_zero, map_zero]
      dsimp only [projPCRStepsLoop, pcLinesAux]
      rw [hstep_eq]
      have hacc_next : accP ++ [projPCRHom R varMap (pcEvalStep (pcrAxioms R cnf₁) origAcc s)] =
          0 :: (origAcc ++ [pcEvalStep (pcrAxioms R cnf₁) origAcc s]).map (projPCRHom R varMap) := by
        simp [accP]
      rw [hacc_next]
      have hlen_next : origAcc.length + 1 =
          (origAcc ++ [pcEvalStep (pcrAxioms R cnf₁) origAcc s]).length := by simp
      rw [hlen_next, ih]

private theorem projPCRHom_monomial_size_deg {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (μ : Fin (2 * N₁) →₀ Nat) (r : R) :
    polySize (projPCRHom R varMap (MvPolynomial.monomial μ r)) ≤ 1 ∧
    polyDeg (projPCRHom R varMap (MvPolynomial.monomial μ r)) ≤ μ.sum (fun _ e => e) := by
  have hprod_unit : ∀ (s : Finset (Fin (2 * N₁))),
      (∃ ν : Fin (2 * N₂) →₀ Nat,
        ν.sum (fun _ e => e) ≤ ∑ i ∈ s, μ i ∧
        (∏ i ∈ s, projPCRHom R varMap (MvPolynomial.X i) ^ μ i = 0 ∨
         ∏ i ∈ s, projPCRHom R varMap (MvPolynomial.X i) ^ μ i =
           MvPolynomial.monomial ν (1 : R))) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
        exact ⟨0, by simp, Or.inr (by simp)⟩
    | @insert a t ha ih =>
        obtain ⟨ν, hν_le, hprod_t⟩ := ih
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        rcases hprod_t with hz | hmon
        · rw [hz, mul_zero]; exact ⟨0, by simp, Or.inl rfl⟩
        · rw [hmon]
          cases hvm : varMap (pcrUnvar a) with
          | inl b =>
              by_cases hbp : b = pcrPol a
              · have hX1 : projPCRHom R varMap (MvPolynomial.X a) = 1 := by
                  simp [projPCRHom, hvm, hbp]
                rw [hX1, one_pow, one_mul]
                exact ⟨ν, by omega, Or.inr rfl⟩
              · have hX0 : projPCRHom R varMap (MvPolynomial.X a) = 0 := by
                  simp [projPCRHom, hvm, hbp]
                rw [hX0]
                by_cases hμa : μ a = 0
                · rw [hμa, pow_zero, one_mul]
                  exact ⟨ν, by omega, Or.inr rfl⟩
                · rw [zero_pow hμa, zero_mul]
                  exact ⟨0, by simp, Or.inl rfl⟩
          | inr w =>
              have hXw : projPCRHom R varMap (MvPolynomial.X a) =
                  MvPolynomial.X (pcrVar w (pcrPol a)) := by
                simp [projPCRHom, hvm]
              rw [hXw, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              refine ⟨Finsupp.single (pcrVar w (pcrPol a)) (μ a) + ν, ?_, Or.inr rfl⟩
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
              omega
  obtain ⟨ν, hν_le, hcases⟩ := hprod_unit μ.support
  rw [MvPolynomial.monomial_eq, map_mul, show projPCRHom R varMap (MvPolynomial.C r) =
    MvPolynomial.C r by simp [projPCRHom], Finsupp.prod, map_prod]
  simp only [map_pow]
  rcases hcases with hz | hmon
  · rw [hz, mul_zero]; simp [polySize, polyDeg]
  · rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
    refine ⟨?_, ?_⟩
    · dsimp only [polySize]
      exact Finset.card_le_one.mpr fun x hx y hy => by
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx),
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hy)]
    · dsimp only [polyDeg, MvPolynomial.totalDegree]
      apply Finset.sup_le; intro τ hτ
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ)]
      exact hν_le

private theorem projPCRHom_size_deg_le {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (p : MvPolynomial (Fin (2 * N₁)) R) :
    polySize (projPCRHom R varMap p) ≤ polySize p ∧
    polyDeg (projPCRHom R varMap p) ≤ polyDeg p := by
  have heq : projPCRHom R varMap p =
      ∑ μ ∈ p.support, projPCRHom R varMap (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [heq]
  refine ⟨?_, ?_⟩
  · dsimp only [polySize]
    calc (∑ μ ∈ p.support, projPCRHom R varMap (MvPolynomial.monomial μ (p.coeff μ))).support.card
        ≤ (p.support.biUnion fun μ =>
            (projPCRHom R varMap (MvPolynomial.monomial μ (p.coeff μ))).support).card :=
          Finset.card_le_card MvPolynomial.support_sum
      _ ≤ ∑ μ ∈ p.support,
            (projPCRHom R varMap (MvPolynomial.monomial μ (p.coeff μ))).support.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ p.support, 1 := by
          refine Finset.sum_le_sum fun μ _ => ?_
          exact (projPCRHom_monomial_size_deg varMap μ (p.coeff μ)).1
      _ = p.support.card := by simp
  · dsimp only [polyDeg, MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro τ hτ
    obtain ⟨μ, hμ, hτ_mon⟩ :=
      Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
    have h1 : τ.sum (fun _ e => e) ≤
        polyDeg (projPCRHom R varMap (MvPolynomial.monomial μ (p.coeff μ))) :=
      Finset.le_sup (f := fun s : Fin (2 * N₂) →₀ Nat => s.sum fun _ e => e) hτ_mon
    have h2 := (projPCRHom_monomial_size_deg varMap μ (p.coeff μ)).2
    exact Nat.le_trans (Nat.le_trans h1 h2)
      (Finset.le_sup (f := fun s : Fin (2 * N₁) →₀ Nat => s.sum fun _ e => e) hμ)

/-- **Partial-Restriction & Variable-Projection Pullback for `PCR` (`projectPCRProof`):**
any `PCRProof R cnf₁` projects along `varMap : Fin N₁ → Sum Bool (Fin N₂)` to a valid
`PCRProof R cnf₂` whenever every non-fixed-true axiom of `cnf₁` projects into `cnf₂`. -/
noncomputable def projectPCRProof {R : Type} [CommRing R] {N₁ N₂ : Nat}
    {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (π : PCRProof R cnf₁) : PCRProof R cnf₂ where
  steps := .lincomb 0 0 0 0 :: projPCRStepsLoop varMap cnf₁ cnf₂ 0 π.steps
  last_one := by
    have hlines : pcLines (pcrAxioms R cnf₂)
        (.lincomb 0 0 0 0 :: projPCRStepsLoop varMap cnf₁ cnf₂ 0 π.steps) =
        0 :: (pcLines (pcrAxioms R cnf₁) π.steps).map (projPCRHom R varMap) := by
      dsimp only [pcLines, pcLinesAux, pcEvalStep]
      simp only [zero_smul, add_zero]
      simpa using projPCRStepsLoop_spec (R := R) varMap hax π.steps []
    rw [hlines]
    have hne : pcLines (pcrAxioms R cnf₁) π.steps ≠ [] := by
      intro hnil; have h := π.last_one; rw [hnil] at h; simp at h
    have hne_map : (pcLines (pcrAxioms R cnf₁) π.steps).map (projPCRHom R varMap) ≠ [] :=
      fun h => hne (List.map_eq_nil_iff.mp h)
    rw [show (0 :: (pcLines (pcrAxioms R cnf₁) π.steps).map (projPCRHom R varMap)) =
        [0] ++ (pcLines (pcrAxioms R cnf₁) π.steps).map (projPCRHom R varMap) from rfl,
      List.getLast?_append_of_ne_nil _ hne_map, List.getLast?_map, π.last_one]
    simp

/-- `projectPCRProof` never increases `PCR` degree or monomial size. -/
theorem projectPCRProof_deg_and_size_le {R : Type} [CommRing R] {N₁ N₂ : Nat}
    {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (π : PCRProof R cnf₁) :
    (projectPCRProof varMap hax π).deg ≤ π.deg ∧
    (projectPCRProof varMap hax π).size ≤ π.size := by
  have hlines : pcLines (pcrAxioms R cnf₂) (projectPCRProof varMap hax π).steps =
      0 :: (pcLines (pcrAxioms R cnf₁) π.steps).map (projPCRHom R varMap) := by
    dsimp only [projectPCRProof, pcLines, pcLinesAux, pcEvalStep]
    simp only [zero_smul, add_zero]
    simpa using projPCRStepsLoop_spec (R := R) varMap hax π.steps []
  refine ⟨?_, ?_⟩
  · dsimp only [PCProof.deg]
    rw [hlines]
    refine list_foldl_max_all_le_local _ (Nat.zero_le _) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hq with rfl | hmap
    · simp [polyDeg]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmap
      exact Nat.le_trans (projPCRHom_size_deg_le varMap p).2 (polyDeg_mem_pcLines_le π hp)
  · dsimp only [PCProof.size]
    rw [hlines]
    have h0s : polySize (0 : MvPolynomial (Fin (2 * N₂)) R) = 0 := by simp [polySize]
    simp only [List.map_cons, List.sum_cons, h0s, Nat.zero_add]
    have hsum_le : ∀ ls : List (MvPolynomial (Fin (2 * N₁)) R),
        ((ls.map (projPCRHom R varMap)).map polySize).sum ≤ (ls.map polySize).sum := by
      intro ls
      induction ls with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (projPCRHom_size_deg_le varMap p).1 ih
    exact Nat.succ_le_succ (hsum_le _)

end PNP.PCRSizeDegreeTradeoff
