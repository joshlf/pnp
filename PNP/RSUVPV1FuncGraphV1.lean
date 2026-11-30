/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVSOOps

/-!
# `PV₁` Function-Graph Uniqueness in `V¹`

This module establishes the `V¹` function-graph infrastructure needed by the backward Level-1 RSUV
proof compiler (`PNP/RSUVLevel1Biinterpret.lean`): `Σ^B_0` comprehension copies (`v1_compR_copy`),
`pv1StrSpan` freshness invariants, predecessor and binary bit-length existence (`v1_pred_exists`,
`v1_bitLen_exists`), and provable functionality/uniqueness of arbitrary pure Cobham `PV₁`
function graphs (`v1_pv1FuncEval_unique`).
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Comprehension Copy, `pv1StrSpan` Freshness, and Auxiliary Existence -/

private theorem sat_binMinForm' (ρ : Nat → Nat) (σ : Nat → List Bool) (A B R nBase : Nat) :
    satSigmaB0 ρ σ (binMinForm A B R nBase) =
      decide (binWordToNat (σ R) = min (binWordToNat (σ A)) (binWordToNat (σ B))) := by
  dsimp only [binMinForm]; simp only [satSigmaB0, sat_binLeForm, sat_binEqForm]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  rcases Nat.lt_or_ge (binWordToNat (σ B)) (binWordToNat (σ A)) with hlt | hle
  · rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact ⟨fun h => h.elim (fun h1 => absurd hlt (Nat.not_lt.mpr h1.1)) And.right,
      fun h => Or.inr ⟨Nat.not_le.mpr hlt, h⟩⟩
  · rw [Nat.min_eq_left hle]
    exact ⟨fun h => h.elim And.right (fun h2 => absurd hle h2.1), fun h => Or.inl ⟨hle, h⟩⟩

/-- `Σ^B_0` formula asserting that all bits of string `X` at indices `≥ tB` are `false`
(equivalently, `bitLen (binWordToNat (σ X)) ≤ tB.eval ρ σ`). -/
def hasBitLenLeForm (X : Nat) (tB : NumTerm) (vj : Nat) : SigmaB0Form :=
  .bAll vj (.len X) (.imp (.le tB (.var vj)) (.neg (.mem (.var vj) X)))

/-- Semantic evaluation of `hasBitLenLeForm`. -/
theorem sat_hasBitLenLeForm {X vj : Nat} {tB : NumTerm} (hvj : tB.maxVar < vj)
    (ρ : Nat → Nat) (σ : Nat → List Bool) :
    satSigmaB0 ρ σ (hasBitLenLeForm X tB vj) =
      decide (bitLen (binWordToNat (σ X)) ≤ tB.eval ρ σ) := by
  apply Bool.eq_iff_iff.mpr; dsimp only [hasBitLenLeForm, satSigmaB0, SigmaB0Form.imp]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  have h1 : ∀ j, tB.eval (updateEnv ρ vj j) σ = tB.eval ρ σ :=
    fun j => eval_update_fresh vj j ρ σ tB hvj
  constructor
  · intro hall
    by_contra hgt
    have hlt : tB.eval ρ σ < bitLen (binWordToNat (σ X)) := Nat.lt_of_not_le hgt
    have hnz : binWordToNat (σ X) ≠ 0 := fun hz => by rw [hz, bitLen_zero] at hlt; exact Nat.not_lt_zero _ hlt
    let j := bitLen (binWordToNat (σ X)) - 1
    have hj_ge : tB.eval ρ σ ≤ j := Nat.le_sub_one_of_lt hlt
    have hj_tb : (binWordToNat (σ X)).testBit j = true := by
      have hbl := (bitLen_eq_iff_max_true_bit (Nat.le_refl (bitLen (binWordToNat (σ X))))).mp rfl
      rcases hbl with ⟨h0, _⟩ | ⟨k, hklt, hkeq, hktb, _⟩
      · exact False.elim (by rw [h0] at hlt; exact Nat.not_lt_zero _ hlt)
      · have hkj : k = j := by dsimp [j]; omega
        rwa [← hkj]
    have hj_len : j < (σ X).length := by
      have hbl : bitLen (binWordToNat (σ X)) ≤ (σ X).length := bitLen_binWordToNat_le (σ X)
      exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) Nat.zero_lt_one) hbl
    have hmem : OracleCircuit.lookup (σ X) j = true := by rwa [← testBit_binWordToNat]
    have hcase := hall j hj_len
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hcase
    have htb_ev : NumTerm.evalLen (updateEnv ρ vj j) (fun X => (σ X).length) tB = tB.eval ρ σ := h1 j
    rw [htb_ev] at hcase
    rcases hcase with hnotle | hfalse
    · exact hnotle hj_ge
    · rw [hmem] at hfalse; exact Bool.noConfusion hfalse
  · intro hle j hj
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    have htb_ev : NumTerm.evalLen (updateEnv ρ vj j) (fun X => (σ X).length) tB = tB.eval ρ σ := h1 j
    rw [htb_ev]
    rcases Nat.lt_or_ge j (tB.eval ρ σ) with hlt | hge
    · exact Or.inl (Nat.not_le.mpr hlt)
    · right
      rw [← testBit_binWordToNat, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_bitLen _)
          (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_trans hle hge)))]; rfl

/-- Copy string `X` into a fresh string `Y` of exact length `tL` via `V1SOProof.compR`, preserving
`binEqForm Y X 1` whenever `hasBitLenLeForm X tL vj` is provable. -/
theorem v1_compR_copy {Γ Δ : List SOForm} {X vj : Nat} (Y : Nat) {tL : NumTerm}
    (hvj : tL.maxVar < vj) (hXY : X ≠ Y) (htL : maxStrVarTerm tL < Y)
    (hΓ : maxStrList Γ < Y) (hΔ : maxStrList Δ < Y)
    (hbd : V1SOProof Γ (.s0 (hasBitLenLeForm X tL vj) :: Δ))
    (huse : V1SOProof (.s0 (.eq (.len Y) tL) :: .s0 (binEqForm Y X 1) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let i := max tL.maxVar vj + 1
  have hi_tL : tL.maxVar < i := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  let copyS0 : SigmaB0Form := .bAll i tL (.iff (.mem (.var i) Y) (.mem (.var i) X))
  have hY_tL : tL.hasStrVar Y = false := hasStrVarTerm_false_of_gt htL
  have hY_mem : (SigmaB0Form.mem (.var i) X).hasStrVar Y = false := by
    simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hXY]
  have hcomp : V1SOProof Γ (.exStr Y tL (.s0 copyS0) :: Δ) :=
    V1SOProof.compR Y i tL (.mem (.var i) X) hY_tL hY_mem hi_tL
  refine .cut (.exStr Y tL (.s0 copyS0)) hcomp ?_
  refine .exStrL Y ⟨hY_tL, rfl, fun h => absurd rfl h,
    fun _ mg => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList mg) hΓ)).1,
    fun _ md => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt (maxStrVarSO_le_maxStrList md) hΔ)).1⟩ ?_
  rw [renameFreeStrSO_self]
  refine .cut (.s0 (hasBitLenLeForm X tL vj))
    (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) (fun _ m => m) hbd) ?_
  refine v1_cut1L (.s0 (binEqForm Y X 1)) ?_
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)))) (fun _ m => m) huse)
  have h3 := v1_s0_1 (Γ := [hasBitLenLeForm X tL vj, .eq (.len Y) tL, copyS0]) (d := binEqForm Y X 1)
    fun ρ σ hall => by
      have hbl := hall _ List.mem_cons_self
      rw [sat_hasBitLenLeForm hvj, decide_eq_true_eq] at hbl
      have hlen := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at hlen; rw [decide_eq_true_eq] at hlen
      change (σ Y).length = tL.eval ρ σ at hlen
      have hcp := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [copyS0, satSigmaB0] at hcp
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at hcp
      rw [sat_binEqForm, decide_eq_true_eq]
      have hltY : binWordToNat (σ Y) < 2 ^ tL.eval ρ σ := hlen ▸ binWordToNat_lt_two_pow (σ Y)
      have hltX : binWordToNat (σ X) < 2 ^ tL.eval ρ σ := bitLen_le_iff_lt_two_pow.mp hbl
      rw [← sumPow2Bits_testBit_eq_of_lt (tL.eval ρ σ) (binWordToNat (σ Y)) hltY,
        ← sumPow2Bits_testBit_eq_of_lt (tL.eval ρ σ) (binWordToNat (σ X)) hltX]
      refine sumPow2Bits_congr fun j hj => ?_
      have h := hcp j hj
      change OracleCircuit.lookup (σ Y) (updateEnv ρ i j i) =
        OracleCircuit.lookup (σ X) (updateEnv ρ i j i) at h
      rw [updateEnv_same] at h
      rw [testBit_binWordToNat, testBit_binWordToNat, h]
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
      rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.tail _ (List.Mem.head _)
      rcases List.mem_cons.mp m2 with rfl | m3; · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      exact False.elim (List.not_mem_nil m3)) (fun _ m => m) h3

/-! ### Variable-Span & Renaming Lemmas for `pv1FuncEval` -/

/-- Maximum of a finite family of natural numbers `f : Fin m → Nat`. -/
def finMaxNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMaxNat fun i => f i.succ)

/-- Every entry `f i` is bounded by `finMaxNat f`. -/
theorem le_finMaxNat : ∀ {m : Nat} (f : Fin m → Nat) (i : Fin m), f i ≤ finMaxNat f
  | _ + 1, f, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ j => exact Nat.le_trans (le_finMaxNat (fun k => f k.succ) j) (Nat.le_max_right _ _)

/-- Number of consecutive bound string slots `[sBase, sBase + pv1StrSpan f)` reserved by
`pv1FuncEval f inVars outVar nBase sBase`. -/
def pv1StrSpan : ∀ {k : Nat}, PV1Func false k → Nat
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .smash
  | _, .cond | _, .eqB | _, .leB => 0
  | _, .comp (m := m) g hs => m + max (pv1StrSpan g) (finMaxNat fun i => pv1StrSpan (hs i))
  | _, .lrn base step0 step1 bound =>
      8 + max (pv1StrSpan base) (max (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1)))
  | _, .oracleF hb | _, .oracleG hb => by cases hb

private theorem hasBoundStrSO_bindCompArgs {m : Nat} (evalH : Fin m → Nat → SOForm)
    (lenH : Fin m → NumTerm) (bodyG : SOForm) (sBase Z : Nat)
    (hZ_range : Z < sBase ∨ sBase + m ≤ Z)
    (hH : ∀ i W, hasBoundStrSO Z (evalH i W) = false) (hG : hasBoundStrSO Z bodyG = false) :
    ∀ rem idx : Nat, rem + idx ≤ m →
      hasBoundStrSO Z (bindCompArgs m evalH lenH bodyG sBase rem idx) = false
  | 0, _, _ => hG
  | rem + 1, idx, hle => by
      dsimp only [bindCompArgs]
      have hlt : idx < m := by omega
      simp only [hlt, ↓reduceDIte, hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨by rcases hZ_range with h1 | h2 <;> omega, hH ⟨idx, hlt⟩ _,
        hasBoundStrSO_bindCompArgs evalH lenH bodyG sBase Z hZ_range hH hG rem (idx + 1) (by omega)⟩

/-- Any string variable `Z` outside `[sBase, sBase + pv1StrSpan f)` is never bound inside
`pv1FuncEval f inVars outVar nBase sBase`. -/
theorem hasBoundStrSO_pv1FuncEval : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase Z : Nat),
    (Z < sBase ∨ sBase + pv1StrSpan f ≤ Z) →
    hasBoundStrSO Z (pv1FuncEval f inVars outVar nBase sBase) = false
  | _, .zero _, _, _, _, _, _, _ | _, .proj _, _, _, _, _, _, _ | _, .s0, _, _, _, _, _, _
  | _, .s1, _, _, _, _, _, _ | _, .half, _, _, _, _, _, _ | _, .smash, _, _, _, _, _, _
  | _, .cond, _, _, _, _, _, _ | _, .eqB, _, _, _, _, _, _ | _, .leB, _, _, _, _, _, _ => rfl
  | _, .comp (m := m) g hs, inVars, outVar, nBase, sBase, Z, hZ => by
      dsimp only [pv1FuncEval]; dsimp only [pv1StrSpan] at hZ
      have hg_le : pv1StrSpan g ≤ max (pv1StrSpan g) (finMaxNat fun i => pv1StrSpan (hs i)) :=
        Nat.le_max_left _ _
      refine hasBoundStrSO_bindCompArgs _ _ _ sBase Z
        (hZ.elim Or.inl fun h => Or.inr (by omega))
        (fun i W =>
          have hi_le : pv1StrSpan (hs i) ≤ max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)) :=
            Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) i) (Nat.le_max_right _ _)
          hasBoundStrSO_pv1FuncEval (hs i) inVars W nBase (sBase + m) Z
            (hZ.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega)))
        (hasBoundStrSO_pv1FuncEval g _ outVar nBase (sBase + m) Z
          (hZ.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega)))
        m 0 (Nat.add_zero m ▸ Nat.le_refl m)
  | _, .lrn base step0 step1 bound, inVars, outVar, nBase, sBase, Z, hZ => by
      dsimp only [pv1FuncEval, lrnTableBodyForm, lrnStepBodyForm, hasBoundStrSO]
      dsimp only [pv1StrSpan] at hZ
      have hne0 : ¬ (sBase = Z) := by rcases hZ with h1 | h2 <;> omega
      have hne : ∀ d < 8, ¬ (sBase + d = Z) := fun d _ => by rcases hZ with h1 | h2 <;> omega
      have h0 : Z < sBase + 8 ∨ sBase + 8 + pv1StrSpan base ≤ Z :=
        hZ.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h1 : Z < sBase + 8 ∨ sBase + 8 + pv1StrSpan bound ≤ Z :=
        hZ.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h2 : Z < sBase + 8 ∨ sBase + 8 + pv1StrSpan step0 ≤ Z :=
        hZ.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h3 : Z < sBase + 8 ∨ sBase + 8 + pv1StrSpan step1 ≤ Z :=
        hZ.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      simp only [hne0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
        decide_false, Bool.or_false,
        hasBoundStrSO_pv1FuncEval base _ _ (nBase + 6) (sBase + 8) Z h0,
        hasBoundStrSO_pv1FuncEval bound _ _ (nBase + 6) (sBase + 8) Z h1,
        hasBoundStrSO_pv1FuncEval step0 _ _ (nBase + 6) (sBase + 8) Z h2,
        hasBoundStrSO_pv1FuncEval step1 _ _ (nBase + 6) (sBase + 8) Z h3]
  | _, .oracleF hb, _, _, _, _, _, _ | _, .oracleG hb, _, _, _, _, _, _ => by cases hb

private theorem renameStrTerm_polyBoundNumTerm (Y Z : Nat) (p : PolyBound) (t : NumTerm) :
    renameStrTerm Y Z (polyBoundNumTerm p t) = polyBoundNumTerm p (renameStrTerm Y Z t) := by
  have hpow : ∀ e : Nat, ∀ u : NumTerm,
      renameStrTerm Y Z (powNumTerm u e) = powNumTerm (renameStrTerm Y Z u) e := by
    intro e; induction e with
    | zero => intro _; rfl
    | succ e ih => intro u; dsimp only [powNumTerm, renameStrTerm]; rw [ih]
  have hconst : ∀ c : Nat, renameStrTerm Y Z (natConstNumTerm c) = natConstNumTerm c := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => dsimp only [natConstNumTerm, renameStrTerm]; rw [ih]
  dsimp only [polyBoundNumTerm, renameStrTerm]; rw [hconst, hpow]; rfl

private theorem renameStrTerm_sumInputLens (Y Z : Nat) :
    ∀ {k : Nat} (vs : Fin k → Nat),
      renameStrTerm Y Z (sumInputLens vs) =
        sumInputLens (fun i => if vs i = Y then Z else vs i)
  | 0, _ => rfl
  | _ + 1, vs => by
      dsimp only [sumInputLens, renameStrTerm]
      rw [renameStrTerm_sumInputLens Y Z (fun j => vs j.succ)]

private theorem renameStrTerm_s11CodeLenBound (Y Z : Nat) :
    ∀ {k : Nat} (strMap : Fin k → Nat) (c : S11Code k),
      renameStrTerm Y Z (s11CodeLenBound strMap c) =
        s11CodeLenBound (fun i => if strMap i = Y then Z else strMap i) c := by
  intro k strMap c
  induction c with
  | cvar _ | zero | one | two => rfl
  | s0 c ih | s1 c ih => dsimp only [s11CodeLenBound, renameStrTerm]; rw [ih]
  | half c ih => exact ih
  | smash c₁ c₂ ih1 ih2 => dsimp only [s11CodeLenBound, renameStrTerm]; rw [ih1, ih2]

private theorem renameStrS0_s11CodeBitForm (Y Z : Nat) :
    ∀ {k : Nat} (strMap : Fin k → Nat) (c : S11Code k) (tIdx : NumTerm) (nBase : Nat),
      renameStrS0 Y Z (s11CodeBitForm strMap c tIdx nBase) =
        s11CodeBitForm (fun i => if strMap i = Y then Z else strMap i) c
          (renameStrTerm Y Z tIdx) nBase := by
  intro k strMap c tIdx nBase
  induction c generalizing tIdx nBase with
  | cvar _ | zero | one | two => rfl
  | s0 c ih | s1 c ih =>
      dsimp only [s11CodeBitForm, renameStrS0, renameStrTerm]
      rw [ih (.var nBase) (nBase + 1)]; rfl
  | half c ih =>
      dsimp only [s11CodeBitForm]; rw [ih (.add tIdx .one) nBase]; rfl
  | smash c₁ c₂ ih1 ih2 =>
      dsimp only [s11CodeBitForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
      have h1 := ih1 (.var (nBase + 2)) (nBase + 4)
      have h2 := ih1 (.var (nBase + 2 + 1)) (nBase + 4)
      have h3 := ih2 (.var (nBase + 2)) (nBase + 4)
      have h4 := ih2 (.var (nBase + 2 + 1)) (nBase + 4)
      rw [renameStrTerm_s11CodeLenBound Y Z strMap c₁, renameStrTerm_s11CodeLenBound Y Z strMap c₂, h1, h2, h3, h4]
      rfl

private theorem renameStrS0_binEqForm (Y Z A B nBase : Nat) :
    renameStrS0 Y Z (binEqForm A B nBase) =
      binEqForm (if A = Y then Z else A) (if B = Y then Z else B) nBase := rfl

private theorem renameStrS0_binLeForm (Y Z A B nBase : Nat) :
    renameStrS0 Y Z (binLeForm A B nBase) =
      binLeForm (if A = Y then Z else A) (if B = Y then Z else B) nBase := rfl

private theorem renameStrS0_binZeroForm (Y Z A nBase : Nat) :
    renameStrS0 Y Z (binZeroForm A nBase) = binZeroForm (if A = Y then Z else A) nBase := rfl

private theorem renameStrS0_binOneForm (Y Z A nBase : Nat) :
    renameStrS0 Y Z (binOneForm A nBase) = binOneForm (if A = Y then Z else A) nBase := rfl

private theorem renameStrS0_codeEqOutForm {k : Nat} (Y Z : Nat) (strMap : Fin k → Nat)
    (c : S11Code k) (outVar nBase : Nat) :
    renameStrS0 Y Z (codeEqOutForm strMap c outVar nBase) =
      codeEqOutForm (fun i => if strMap i = Y then Z else strMap i) c
        (if outVar = Y then Z else outVar) nBase := by
  dsimp only [codeEqOutForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  rw [renameStrTerm_s11CodeLenBound Y Z strMap c, renameStrS0_s11CodeBitForm Y Z strMap c]; rfl

/-- Renaming a free string variable outside `[sBase, sBase + pv1StrSpan f)` pushes inside `pv1FuncEval`. -/
theorem renameFreeStrSO_pv1FuncEval (Y Z : Nat) :
    ∀ {k : Nat} (f : PV1Func false k) (inVars : Fin k → Nat) (outVar nBase sBase : Nat),
      (Y < sBase ∨ sBase + pv1StrSpan f ≤ Y) →
      renameFreeStrSO Y Z (pv1FuncEval f inVars outVar nBase sBase) =
        pv1FuncEval f (fun i => if inVars i = Y then Z else inVars i)
          (if outVar = Y then Z else outVar) nBase sBase
  | _, .zero _, _, _, _, _, _ => rfl
  | _, .proj _, _, _, _, _, _ => rfl
  | _, .s0, inVars, outVar, nBase, _, _ =>
      congrArg SOForm.s0 (renameStrS0_codeEqOutForm Y Z inVars (.s0 (.cvar 0)) outVar nBase)
  | _, .s1, inVars, outVar, nBase, _, _ =>
      congrArg SOForm.s0 (renameStrS0_codeEqOutForm Y Z inVars (.s1 (.cvar 0)) outVar nBase)
  | _, .half, inVars, outVar, nBase, _, _ =>
      congrArg SOForm.s0 (renameStrS0_codeEqOutForm Y Z inVars (.half (.cvar 0)) outVar nBase)
  | _, .smash, inVars, outVar, nBase, _, _ =>
      congrArg SOForm.s0 (renameStrS0_codeEqOutForm Y Z inVars (.smash (.cvar 0) (.cvar 1)) outVar nBase)
  | _, .cond, _, _, _, _, _ | _, .eqB, _, _, _, _, _ | _, .leB, _, _, _, _, _ => rfl
  | _, .comp (m := m) g hs, inVars, outVar, nBase, sBase, hY => by
      dsimp only [pv1FuncEval]; dsimp only [pv1StrSpan] at hY
      have hg_le : pv1StrSpan g ≤ max (pv1StrSpan g) (finMaxNat fun i => pv1StrSpan (hs i)) :=
        Nat.le_max_left _ _
      have hrec : ∀ (rem idx : Nat), rem + idx ≤ m →
          renameFreeStrSO Y Z (bindCompArgs m
            (fun i W => pv1FuncEval (hs i) inVars W nBase (sBase + m))
            (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
            (pv1FuncEval g (fun j => sBase + j.val) outVar nBase (sBase + m)) sBase rem idx) =
          bindCompArgs m
            (fun i W => pv1FuncEval (hs i) (fun j => if inVars j = Y then Z else inVars j) W nBase (sBase + m))
            (fun i => polyBoundNumTerm (lenPoly (hs i))
              (sumInputLens (fun j => if inVars j = Y then Z else inVars j)))
            (pv1FuncEval g (fun j => sBase + j.val) (if outVar = Y then Z else outVar) nBase (sBase + m))
            sBase rem idx := by
        intro rem; induction rem with
        | zero =>
            intro idx _
            dsimp only [bindCompArgs]
            rw [renameFreeStrSO_pv1FuncEval Y Z g _ outVar nBase (sBase + m)
              (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
            congr 1; funext j
            have hne : sBase + j.val ≠ Y := by rcases hY with h1 | h2 <;> omega
            simp only [hne, ↓reduceIte]
        | succ rem ih =>
            intro idx hle; have hlt : idx < m := by omega
            dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
            have hne : sBase + idx ≠ Y := by rcases hY with h1 | h2 <;> omega
            have hi_le : pv1StrSpan (hs ⟨idx, hlt⟩) ≤
                max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j)) :=
              Nat.le_trans (le_finMaxNat (fun j => pv1StrSpan (hs j)) ⟨idx, hlt⟩) (Nat.le_max_right _ _)
            simp only [hne, ↓reduceIte, renameStrTerm_polyBoundNumTerm, renameStrTerm_sumInputLens]
            rw [renameFreeStrSO_pv1FuncEval Y Z (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m)
              (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
              ih (idx + 1) (by omega)]
            simp only [hne, ↓reduceIte]
      exact hrec m 0 (Nat.add_zero m ▸ Nat.le_refl m)
  | _, .lrn base step0 step1 bound, inVars, outVar, nBase, sBase, hY => by
      dsimp only [pv1FuncEval, lrnTableBodyForm, lrnStepBodyForm, renameFreeStrSO, renameStrTerm]
      dsimp only [pv1StrSpan] at hY
      have hne0 : sBase ≠ Y := by rcases hY with h1 | h2 <;> omega
      have hne : ∀ d < 8, sBase + d ≠ Y := fun d _ => by rcases hY with h1 | h2 <;> omega
      simp only [hne0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte,
        renameStrTerm, renameStrTerm_polyBoundNumTerm, renameStrTerm_sumInputLens]
      have h0 : Y < sBase + 8 ∨ sBase + 8 + pv1StrSpan base ≤ Y :=
        hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h1 : Y < sBase + 8 ∨ sBase + 8 + pv1StrSpan bound ≤ Y :=
        hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h2 : Y < sBase + 8 ∨ sBase + 8 + pv1StrSpan step0 ≤ Y :=
        hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have h3 : Y < sBase + 8 ∨ sBase + 8 + pv1StrSpan step1 ≤ Y :=
        hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      rw [renameFreeStrSO_pv1FuncEval Y Z base _ _ (nBase + 6) (sBase + 8) h0,
        renameFreeStrSO_pv1FuncEval Y Z bound _ _ (nBase + 6) (sBase + 8) h1,
        renameFreeStrSO_pv1FuncEval Y Z step0 _ _ (nBase + 6) (sBase + 8) h2,
        renameFreeStrSO_pv1FuncEval Y Z step1 _ _ (nBase + 6) (sBase + 8) h3]
      have hfc3 : (fun i => if Fin.cases (sBase + 3) (fun j => inVars j.succ) i = Y then Z
          else Fin.cases (sBase + 3) (fun j => inVars j.succ) i) =
          Fin.cases (sBase + 3) (fun j => if inVars j.succ = Y then Z else inVars j.succ) := by
        funext i; cases i using Fin.cases with
        | zero => change (if sBase + 3 = Y then Z else sBase + 3) = sBase + 3; simp only [hne 3 (by omega), ↓reduceIte]
        | succ _ => rfl
      have hfc34 : (fun i => if Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)) i = Y then Z
          else Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)) i) =
          Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => if inVars j.succ = Y then Z else inVars j.succ)) := by
        funext i; cases i using Fin.cases with
        | zero => change (if sBase + 3 = Y then Z else sBase + 3) = sBase + 3; simp only [hne 3 (by omega), ↓reduceIte]
        | succ j => cases j using Fin.cases with
          | zero => change (if sBase + 4 = Y then Z else sBase + 4) = sBase + 4; simp only [hne 4 (by omega),
            ↓reduceIte]
          | succ _ => rfl
      rw [hfc3, hfc34]
      have hbl : renameStrS0 Y Z (isBinBitLenForm (inVars 0) (.var nBase) (nBase + 4)) =
          isBinBitLenForm (if inVars 0 = Y then Z else inVars 0) (.var nBase) (nBase + 4) := by
        dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
      have hrc : ∀ R tRow, renameStrTerm Y Z tRow = tRow →
          renameStrS0 Y Z (lrnRowCopyForm (nBase + 3) R sBase
            (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens inVars)) .one) tRow) =
          lrnRowCopyForm (nBase + 3) (if R = Y then Z else R) sBase
            (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
              (sumInputLens (fun j => if inVars j = Y then Z else inVars j))) .one) tRow := fun R tRow htR => by
        dsimp only [lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
        rw [htR]; simp only [hne0, ↓reduceIte, renameStrTerm_polyBoundNumTerm, renameStrTerm_sumInputLens]
      have hbm : renameStrS0 Y Z (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4)) =
          binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4) := by
        dsimp only [binMinForm, renameStrS0]
        rw [renameStrS0_binLeForm, renameStrS0_binEqForm, renameStrS0_binEqForm]
        simp only [hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]
      have hbe : renameStrS0 Y Z (binEqForm outVar (sBase + 2) (nBase + 4)) =
          binEqForm (if outVar = Y then Z else outVar) (sBase + 2) (nBase + 4) := by
        rw [renameStrS0_binEqForm]; simp only [hne 2 (by omega), ↓reduceIte]
      have hsh : renameStrS0 Y Z (.bAll (nBase + 3) (.len (inVars 0))
            (.iff (.mem (.var (nBase + 3)) (sBase + 3)) (.mem (.add (.var (nBase + 2)) (.var (nBase + 3)))
              (inVars 0)))) =
          .bAll (nBase + 3) (.len (if inVars 0 = Y then Z else inVars 0))
            (.iff (.mem (.var (nBase + 3)) (sBase + 3))
              (.mem (.add (.var (nBase + 2)) (.var (nBase + 3))) (if inVars 0 = Y then Z else inVars 0))) := by
        dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
        simp only [hne 3 (by omega), ↓reduceIte]
      have hmem1 : renameStrS0 Y Z (.neg (.mem (.var (nBase + 2)) (inVars 0))) =
          .neg (.mem (.var (nBase + 2)) (if inVars 0 = Y then Z else inVars 0)) := rfl
      have hmem2 : renameStrS0 Y Z (.mem (.var (nBase + 2)) (inVars 0)) =
          .mem (.var (nBase + 2)) (if inVars 0 = Y then Z else inVars 0) := rfl
      have hdeq : renameStrS0 Y Z (.eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase)) =
          .eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase) := rfl
      rw [hbl, hsh, hmem1, hmem2, hdeq, hrc _ .zero rfl, hrc _ (.var nBase) rfl, hrc _ (.var (nBase + 1)) rfl,
        hrc _ (.add (.var (nBase + 1)) .one) rfl, hbm, hbe]
      simp only [hne 1 (by omega), hne 2 (by omega), hne 4 (by omega),
        hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]
  | _, .oracleF hb, _, _, _, _, _ | _, .oracleG hb, _, _, _, _, _ => by cases hb


/-! ## Section 2: `PV₁` Function-Graph Uniqueness and `V1BaseEntry.rsuvS0` Bridge in `V¹` -/

private theorem hasNumVarTerm_polyBound (p : PolyBound) {t : NumTerm} {x : Nat}
    (ht : hasNumVarTerm x t = false) : hasNumVarTerm x (polyBoundNumTerm p t) = false := by
  have hc : ∀ c, hasNumVarTerm x (natConstNumTerm c) = false := by
    intro c; induction c with | zero => rfl | succ _ ih => dsimp [natConstNumTerm, hasNumVarTerm]; rw [ih]; rfl
  have hp : ∀ e u, hasNumVarTerm x u = false → hasNumVarTerm x (powNumTerm u e) = false := by
    intro e; induction e with
    | zero => intro _ _; rfl
    | succ _ ih => intro u hu; dsimp [powNumTerm, hasNumVarTerm]; rw [ih u hu, hu]; rfl
  dsimp [polyBoundNumTerm, hasNumVarTerm]; rw [hc, hp _ _ (by dsimp [hasNumVarTerm]; rw [ht]; rfl)]; rfl

private theorem hasNumVarTerm_sumInputLens (x : Nat) : ∀ {k : Nat} (vs : Fin k → Nat),
    hasNumVarTerm x (sumInputLens vs) = false
  | 0, _ => rfl
  | _ + 1, vs => by dsimp [sumInputLens, hasNumVarTerm]; exact hasNumVarTerm_sumInputLens x (fun j => vs j.succ)

private theorem hasNumVarTerm_s11CodeLenBound (x : Nat) : ∀ {k : Nat} (sm : Fin k → Nat) (c : S11Code k),
    hasNumVarTerm x (s11CodeLenBound sm c) = false := by
  intro k sm c
  induction c with
  | cvar _ | zero | one | two => rfl
  | s0 c ih | s1 c ih => dsimp only [s11CodeLenBound, hasNumVarTerm]; rw [ih]; rfl
  | half c ih => exact ih
  | smash c₁ c₂ ih1 ih2 => dsimp only [s11CodeLenBound, hasNumVarTerm]; rw [ih1, ih2]; rfl

private theorem ite_ne_nat {α : Type _} {a b : Nat} (h : a ≠ b) (x y : α) :
    (if a = b then x else y) = y :=
  ite_eq_right fun e => absurd e h

private theorem ite_eq_nat_self {α : Type _} {a : Nat} (x y : α) :
    (if a = a then x else y) = x :=
  ite_eq_left (rfl : a = a)

private theorem hasFreeNumS0_s11CodeBitForm {k : Nat} (sm : Fin k → Nat) :
    ∀ (c : S11Code k) (tIdx : NumTerm) (nBase x : Nat),
      hasNumVarTerm x tIdx = false → hasFreeNumS0 x (s11CodeBitForm sm c tIdx nBase) = false := by
  intro c tIdx nBase x ht
  induction c generalizing tIdx nBase x with
  | cvar _ | one | two => dsimp only [s11CodeBitForm, hasFreeNumS0, hasNumVarTerm]; rw [ht]; try rfl
  | zero => rfl
  | s0 c ih | s1 c ih =>
      dsimp only [s11CodeBitForm, hasFreeNumS0, hasNumVarTerm]; rw [ht]
      rcases Decidable.em (nBase = x) with rfl | hne
      · rw [ite_eq_nat_self]; rfl
      · have hd : decide (nBase = x) = false := decide_eq_false hne
        rw [ite_ne_nat hne, hd, ih (.var nBase) (nBase + 1) x (by dsimp only [hasNumVarTerm]; exact hd)]; rfl
  | half c ih => exact ih (.add tIdx .one) nBase x (by dsimp only [hasNumVarTerm]; rw [ht]; rfl)
  | smash c₁ c₂ ih1 ih2 =>
      dsimp only [s11CodeBitForm, maxBitLenPredForm, SigmaB0Form.imp,
        SigmaB0Form.iff, hasFreeNumS0, hasNumVarTerm]
      rw [hasNumVarTerm_s11CodeLenBound x sm c₁, hasNumVarTerm_s11CodeLenBound x sm c₂, ht]
      rcases Decidable.em (nBase = x) with rfl | h0
      · rw [ite_eq_nat_self]; rfl
      · rcases Decidable.em (nBase + 1 = x) with h1 | h1
        · subst h1
          have h2 : nBase + 2 ≠ nBase + 1 := Nat.ne_of_gt (Nat.lt_succ_self _)
          have h3 : nBase + 3 ≠ nBase + 1 := Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
          have h21 : nBase + 2 + 1 ≠ nBase + 1 := Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
          have hd0 : decide (nBase = nBase + 1) = false := decide_eq_false h0
          have hd2 : decide (nBase + 2 = nBase + 1) = false := decide_eq_false h2
          have hd3 : decide (nBase + 3 = nBase + 1) = false := decide_eq_false h3
          have hd21 : decide (nBase + 2 + 1 = nBase + 1) = false := decide_eq_false h21
          have hc12 := ih1 (.var (nBase + 2)) (nBase + 4) (nBase + 1) (by dsimp only [hasNumVarTerm]; exact hd2)
          have hc13 := ih1 (.var (nBase + 3)) (nBase + 4) (nBase + 1) (by dsimp only [hasNumVarTerm]; exact hd3)
          have hc22 := ih2 (.var (nBase + 2)) (nBase + 4) (nBase + 1) (by dsimp only [hasNumVarTerm]; exact hd2)
          have hc23 := ih2 (.var (nBase + 3)) (nBase + 4) (nBase + 1) (by dsimp only [hasNumVarTerm]; exact hd3)
          repeat (first
            | rw [hc12] | rw [hc13] | rw [hc22] | rw [hc23]
            | rw [ite_eq_nat_self] | rw [ite_ne_nat h0] | rw [ite_ne_nat h2]
            | rw [ite_ne_nat h3] | rw [ite_ne_nat h21]
            | rw [hd0] | rw [hd2] | rw [hd3] | rw [hd21])
          rfl
        · rcases Decidable.em (nBase + 2 = x) with h2 | h2
          · subst h2
            have h21 : nBase + 2 + 1 ≠ nBase + 2 := Nat.ne_of_gt (Nat.lt_succ_self _)
            have hd0 : decide (nBase = nBase + 2) = false := decide_eq_false h0
            have hd1 : decide (nBase + 1 = nBase + 2) = false := decide_eq_false h1
            have hd21 : decide (nBase + 2 + 1 = nBase + 2) = false := decide_eq_false h21
            repeat (first
              | rw [ite_eq_nat_self] | rw [ite_ne_nat h0] | rw [ite_ne_nat h1] | rw [ite_ne_nat h21]
              | rw [hd0] | rw [hd1] | rw [hd21])
            rfl
          · rcases Decidable.em (nBase + 3 = x) with h3 | h3
            · subst h3
              have h23 : nBase + 2 ≠ nBase + 3 := Nat.ne_of_lt (Nat.lt_succ_self _)
              have h213 : nBase + 2 + 1 = nBase + 3 := Nat.add_assoc _ _ _
              have hd0 : decide (nBase = nBase + 3) = false := decide_eq_false h0
              have hd1 : decide (nBase + 1 = nBase + 3) = false := decide_eq_false h1
              have hd2 : decide (nBase + 2 = nBase + 3) = false := decide_eq_false h2
              have hd23 : decide (nBase + 2 = nBase + 3) = false := decide_eq_false h23
              have hc12 := ih1 (.var (nBase + 2)) (nBase + 4) (nBase + 3) (by dsimp only [hasNumVarTerm]; exact hd23)
              have hc22 := ih2 (.var (nBase + 2)) (nBase + 4) (nBase + 3) (by dsimp only [hasNumVarTerm]; exact hd23)
              rw [h213]
              repeat (first
                | rw [hc12] | rw [hc22]
                | rw [ite_eq_nat_self] | rw [ite_ne_nat h0] | rw [ite_ne_nat h1] | rw [ite_ne_nat h2]
                | rw [hd0] | rw [hd1] | rw [hd2])
              rfl
            · have h21x : nBase + 2 + 1 ≠ x := fun e => h3 ((Nat.add_assoc nBase 2 1).symm.trans e)
              have hd0 : decide (nBase = x) = false := decide_eq_false h0
              have hd1 : decide (nBase + 1 = x) = false := decide_eq_false h1
              have hd2 : decide (nBase + 2 = x) = false := decide_eq_false h2
              have hd3 : decide (nBase + 3 = x) = false := decide_eq_false h3
              have hd21 : decide (nBase + 2 + 1 = x) = false := decide_eq_false h21x
              have hc12 := ih1 (.var (nBase + 2)) (nBase + 4) x (by dsimp only [hasNumVarTerm]; exact hd2)
              have hc13 := ih1 (.var (nBase + 3)) (nBase + 4) x (by dsimp only [hasNumVarTerm]; exact hd3)
              have hc22 := ih2 (.var (nBase + 2)) (nBase + 4) x (by dsimp only [hasNumVarTerm]; exact hd2)
              have hc23 := ih2 (.var (nBase + 3)) (nBase + 4) x (by dsimp only [hasNumVarTerm]; exact hd3)
              repeat (first
                | rw [hc12] | rw [hc13] | rw [hc22] | rw [hc23]
                | rw [ite_ne_nat h0] | rw [ite_ne_nat h1] | rw [ite_ne_nat h2] | rw [ite_ne_nat h21x]
                | rw [hd0] | rw [hd1] | rw [hd2] | rw [hd3] | rw [hd21])
              rfl

private theorem hasFreeNumS0_binForms (A B nBase x : Nat) :
    hasFreeNumS0 x (binEqForm A B nBase) = false ∧
    hasFreeNumS0 x (binLeForm A B nBase) = false ∧
    hasFreeNumS0 x (binZeroForm A nBase) = false ∧
    hasFreeNumS0 x (binOneForm A nBase) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
    rcases Decidable.em (nBase = x) with rfl | h
    · rw [ite_eq_nat_self]; rfl
    · rw [ite_ne_nat h, decide_eq_false h]; rfl
  · dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
    rcases Decidable.em (nBase = x) with rfl | h0
    · have h1 : nBase + 1 ≠ nBase := Nat.ne_of_gt (Nat.lt_succ_self _)
      have hd1 : decide (nBase + 1 = nBase) = false := decide_eq_false h1
      repeat (first | rw [ite_eq_nat_self] | rw [ite_ne_nat h1] | rw [hd1] | rw [Bool.or_false] | rw [Bool.false_or])
      try rfl
    · rcases Decidable.em (nBase + 1 = x) with h1 | h1
      · subst h1
        have hd0 : decide (nBase = nBase + 1) = false := decide_eq_false h0
        repeat first
          | rw [ite_ne_nat h0] | rw [ite_eq_nat_self] | rw [hd0]
          | rw [Bool.or_false] | rw [Bool.false_or]
        try rfl
      · have hd0 : decide (nBase = x) = false := decide_eq_false h0
        have hd1 : decide (nBase + 1 = x) = false := decide_eq_false h1
        repeat first
          | rw [ite_ne_nat h0] | rw [ite_ne_nat h1] | rw [hd0] | rw [hd1]
          | rw [Bool.or_false] | rw [Bool.false_or]
        try rfl
  · dsimp only [binZeroForm, hasFreeNumS0, hasNumVarTerm]
    rcases Decidable.em (nBase = x) with rfl | h
    · rw [ite_eq_nat_self]; rfl
    · rw [ite_ne_nat h, decide_eq_false h]; rfl
  · dsimp only [binOneForm, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
    rcases Decidable.em (nBase = x) with rfl | h
    · rw [ite_eq_nat_self]; rfl
    · rw [ite_ne_nat h, decide_eq_false h]; rfl

private theorem hasFreeNumS0_codeEqOutForm {k : Nat} (sm : Fin k → Nat) (c : S11Code k) (ov nBase x : Nat) :
    hasFreeNumS0 x (codeEqOutForm sm c ov nBase) = false := by
  dsimp only [codeEqOutForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
  rw [hasNumVarTerm_s11CodeLenBound x sm c]
  rcases Decidable.em (nBase = x) with rfl | h
  · rw [ite_eq_nat_self]; rfl
  · have hd : decide (nBase = x) = false := decide_eq_false h
    rw [ite_ne_nat h, hd,
      hasFreeNumS0_s11CodeBitForm sm c (.var nBase) (nBase + 1) x
        (by dsimp only [hasNumVarTerm]; exact hd)]; rfl

/-- `pv1FuncEval f inVars outVar nBase sBase` has no free first-sort number variables. -/
theorem hasFreeNumSO_pv1FuncEval : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase x : Nat),
    hasFreeNumSO x (pv1FuncEval f inVars outVar nBase sBase) = false
  | _, .zero _, _, ov, nB, _, x => (hasFreeNumS0_binForms ov ov nB x).2.2.1
  | _, .proj i, iv, ov, nB, _, x => (hasFreeNumS0_binForms ov (iv i) nB x).1
  | _, .s0, iv, ov, nB, _, x => hasFreeNumS0_codeEqOutForm iv (.s0 (.cvar 0)) ov nB x
  | _, .s1, iv, ov, nB, _, x => hasFreeNumS0_codeEqOutForm iv (.s1 (.cvar 0)) ov nB x
  | _, .half, iv, ov, nB, _, x => hasFreeNumS0_codeEqOutForm iv (.half (.cvar 0)) ov nB x
  | _, .smash, iv, ov, nB, _, x => hasFreeNumS0_codeEqOutForm iv (.smash (.cvar 0) (.cvar 1)) ov nB x
  | _, .cond, iv, ov, nB, _, x => by
      dsimp only [pv1FuncEval, hasFreeNumSO, hasFreeNumS0]
      rw [(hasFreeNumS0_binForms (iv 0) (iv 0) nB x).2.2.1, (hasFreeNumS0_binForms ov (iv 2) nB x).1,
        (hasFreeNumS0_binForms ov (iv 1) nB x).1]; rfl
  | _, .eqB, iv, ov, nB, _, x => by
      dsimp only [pv1FuncEval, hasFreeNumSO, hasFreeNumS0]
      rw [(hasFreeNumS0_binForms (iv 0) (iv 1) nB x).1, (hasFreeNumS0_binForms ov ov nB x).2.2.2,
        (hasFreeNumS0_binForms ov ov nB x).2.2.1]; rfl
  | _, .leB, iv, ov, nB, _, x => by
      dsimp only [pv1FuncEval, hasFreeNumSO, hasFreeNumS0]
      rw [(hasFreeNumS0_binForms (iv 0) (iv 1) nB x).2.1, (hasFreeNumS0_binForms ov ov nB x).2.2.2,
        (hasFreeNumS0_binForms ov ov nB x).2.2.1]; rfl
  | _, .comp (m := m) g hs, iv, ov, nB, sB, x => by
      dsimp only [pv1FuncEval]
      have hrec : ∀ rem idx, hasFreeNumSO x (bindCompArgs m
          (fun i W => pv1FuncEval (hs i) iv W nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g (fun j => sB + j.val) ov nB (sB + m)) sB rem idx) = false := by
        intro rem; induction rem with
        | zero => intro _; exact hasFreeNumSO_pv1FuncEval g _ ov nB (sB + m) x
        | succ rem ih =>
            intro idx; dsimp only [bindCompArgs]
            rcases Decidable.em (idx < m) with h | h
            · simp only [h, ↓reduceDIte, hasFreeNumSO,
                hasNumVarTerm_polyBound _ (hasNumVarTerm_sumInputLens x iv),
                hasFreeNumSO_pv1FuncEval (hs ⟨idx, h⟩) iv _ nB (sB + m) x, ih (idx + 1), Bool.or_false]
            · simp only [h, ↓reduceDIte]; exact hasFreeNumSO_pv1FuncEval g _ ov nB (sB + m) x
      exact hrec m 0
  | _, .lrn base step0 step1 bound, iv, ov, nB, sB, x => by
      have htWp : hasNumVarTerm x (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
          (sumInputLens iv)) = false :=
        hasNumVarTerm_polyBound _ (hasNumVarTerm_sumInputLens x iv)
      have hpb1 : hasNumVarTerm x (polyBoundNumTerm (lenPoly bound) (.add (sumInputLens iv) .one)) = false :=
        hasNumVarTerm_polyBound _ (by dsimp only [hasNumVarTerm]; rw [hasNumVarTerm_sumInputLens x iv]; rfl)
      have hpb2 : ∀ p : PolyBound, hasNumVarTerm x (polyBoundNumTerm p (.add (.add (sumInputLens iv)
          (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)) .one)) = false :=
        fun p => hasNumVarTerm_polyBound p
          (by dsimp only [hasNumVarTerm]; rw [hasNumVarTerm_sumInputLens x iv, htWp]; rfl)
      have hmin : ∀ A B R, hasFreeNumS0 x (binMinForm A B R (nB + 4)) = false := fun A B R => by
        dsimp only [binMinForm, hasFreeNumS0]
        rw [(hasFreeNumS0_binForms A B (nB + 4) x).2.1, (hasFreeNumS0_binForms R A (nB + 4) x).1,
          (hasFreeNumS0_binForms R B (nB + 4) x).1]; rfl
      have hrc : ∀ R tRow, hasNumVarTerm x tRow = false →
          hasFreeNumS0 x (lrnRowCopyForm (nB + 3) R sB (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
            (sumInputLens iv)) .one) tRow) = false := fun R tRow htR => by
        dsimp only [lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
        rw [htWp]
        rcases Decidable.em (nB + 3 = x) with h | h
        · subst h; rw [ite_eq_nat_self]; rfl
        · rw [ite_ne_nat h, decide_eq_false h, htR]; rfl
      dsimp only [pv1FuncEval, lrnTableBodyForm, lrnStepBodyForm, hasFreeNumSO, hasFreeNumS0, hasNumVarTerm]
      rw [Bool.false_or]
      rcases Decidable.em (nB = x) with rfl | h0
      · rw [ite_eq_nat_self]; rfl
      · have hd0 : decide (nB = x) = false := decide_eq_false h0
        rw [ite_ne_nat h0, htWp, hpb1, hpb2, hpb2,
          hasFreeNumSO_pv1FuncEval base _ _ (nB + 6) (sB + 8) x,
          hasFreeNumSO_pv1FuncEval bound _ _ (nB + 6) (sB + 8) x,
          hasFreeNumSO_pv1FuncEval step0 _ _ (nB + 6) (sB + 8) x,
          hasFreeNumSO_pv1FuncEval step1 _ _ (nB + 6) (sB + 8) x,
          hrc _ .zero rfl, hrc _ (.var nB) (by dsimp only [hasNumVarTerm]; exact hd0),
          (hasFreeNumS0_binForms ov (sB + 2) (nB + 4) x).1]
        have hbl : hasFreeNumS0 x (isBinBitLenForm (iv 0) (.var nB) (nB + 4)) = false := by
          dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp,
            SigmaB0Form.iff, hasFreeNumS0, hasNumVarTerm]
          rcases Decidable.em (nB + 4 = x) with h4 | h4
          · subst h4
            repeat first
              | rw [ite_eq_nat_self] | rw [hd0] | rw [Bool.or_false] | rw [Bool.false_or]
            try rfl
          · rcases Decidable.em (nB + 5 = x) with h5 | h5
            · subst h5
              have hd0' : decide (nB = nB + 5) = false := decide_eq_false h0
              have hd4' : decide (nB + 4 = nB + 5) = false := decide_eq_false h4
              repeat first
                | rw [ite_ne_nat h4] | rw [ite_eq_nat_self] | rw [hd0'] | rw [hd4']
                | rw [Bool.or_false] | rw [Bool.false_or]
              try rfl
            · have hd4 : decide (nB + 4 = x) = false := decide_eq_false h4
              have hd5 : decide (nB + 5 = x) = false := decide_eq_false h5
              repeat first
                | rw [ite_ne_nat h4] | rw [ite_ne_nat h5] | rw [hd0] | rw [hd4] | rw [hd5]
                | rw [Bool.or_false] | rw [Bool.false_or]
              try rfl
        rw [hbl]
        rcases Decidable.em (nB + 1 = x) with h1 | h1
        · subst h1
          repeat first
            | rw [ite_eq_nat_self] | rw [hd0] | rw [Bool.or_false] | rw [Bool.false_or]
          try rfl
        · rcases Decidable.em (nB + 2 = x) with h2 | h2
          · subst h2
            repeat first
              | rw [ite_ne_nat h1] | rw [ite_eq_nat_self] | rw [hd0]
              | rw [Bool.or_false] | rw [Bool.false_or]
            try rfl
          · have hd1 : decide (nB + 1 = x) = false := decide_eq_false h1
            have hd2 : decide (nB + 2 = x) = false := decide_eq_false h2
            dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
            rcases Decidable.em (nB + 3 = x) with h3 | h3
            · subst h3
              have hd0' : decide (nB = nB + 3) = false := decide_eq_false h0
              have hd1' : decide (nB + 1 = nB + 3) = false := decide_eq_false h1
              have hd2' : decide (nB + 2 = nB + 3) = false := decide_eq_false h2
              repeat first
                | rw [ite_ne_nat h1] | rw [ite_ne_nat h2] | rw [ite_eq_nat_self]
                | rw [hd0'] | rw [hd1'] | rw [hd2']
                | rw [hmin]
                | rw [hrc _ (.var (nB + 1)) (by dsimp only [hasNumVarTerm]; exact hd1')]
                | rw [hrc _ (.add (.var (nB + 1)) .one) (by dsimp only [hasNumVarTerm]; rw [hd1']; rfl)]
                | rw [Bool.or_false] | rw [Bool.false_or]
              try rfl
            · have hd3 : decide (nB + 3 = x) = false := decide_eq_false h3
              repeat first
                | rw [ite_ne_nat h1] | rw [ite_ne_nat h2] | rw [ite_ne_nat h3]
                | rw [hd0] | rw [hd1] | rw [hd2] | rw [hd3]
                | rw [hmin]
                | rw [hrc _ (.var (nB + 1)) (by dsimp only [hasNumVarTerm]; exact hd1)]
                | rw [hrc _ (.add (.var (nB + 1)) .one) (by dsimp only [hasNumVarTerm]; rw [hd1]; rfl)]
                | rw [Bool.or_false] | rw [Bool.false_or]
              try rfl
  | _, .oracleF hb, _, _, _, _, _ | _, .oracleG hb, _, _, _, _, _ => by cases hb

/-- Provable predecessor existence `t = 0 ∨ ∃ yp < t, yp + 1 = t` in `V1SOProof`. -/
theorem v1_pred_exists {Γ Δ : List SOForm} (yp : Nat) (t : NumTerm) (hyp : t.maxVar < yp) :
    V1SOProof Γ (.or (.s0 (.eq t .zero)) (.bEx yp t (.s0 (.eq (.add (.var yp) .one) t))) :: Δ) := by
  let x := max t.maxVar yp + 1; let y := x + 1
  have hyx : yp < x := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  let φ : SOForm := .or (.s0 (.eq (.var x) .zero)) (.bEx yp (.var x) (.s0 (.eq (.add (.var yp) .one) (.var x))))
  have hcap : noCaptureSubstSO x t φ = true := by
    dsimp only [φ, noCaptureSubstSO]; simp [Nat.ne_of_lt hyx, hasNumVarTerm_false_of_gt hyp]
  have hmax : maxNumVarSO φ < y := by dsimp only [φ, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hbase : V1SOProof [] [substNumSO x .zero φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [↓reduceIte, Nat.ne_of_lt hyx]
    exact .orR (v1_wR1 (v1_s0_1 (Γ := []) (d := (SigmaB0Form.eq (.var x) .zero).substNum x .zero) fun ρ _ _ => by
      rw [satSigmaB0_substNum]; dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      apply decide_eq_true; rw [updateEnv_same])
      List.mem_cons_self)
  have hstep : V1SOProof [substNumSO x (.var y) φ] [substNumSO x (.add (.var y) .one) φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [↓reduceIte, Nat.ne_of_lt hyx]
    refine .orR (v1_wR1 (.bExR (.var y) rfl (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
        (v1_s0_1 (Γ := []) (d := .lt (.var y) (.add (.var y) .one)) fun ρ _ _ => by
          dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)))
      (by dsimp only [substNumSO]; exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
            (v1_s0_1 (Γ := []) (d := ((SigmaB0Form.eq (.add (.var yp) .one) (.var x)).substNum x
                (.add (.var y) .one)).substNum yp (.var y)) fun ρ _ _ => by
              rw [satSigmaB0_substNum, satSigmaB0_substNum]
              dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; apply decide_eq_true
              rw [updateEnv_same, updateEnv_ne _ _ (by omega : yp ≠ x), updateEnv_same,
                updateEnv_ne _ _ (by omega : y ≠ yp)]))) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hind := V1SOProof.indSigma11b (Γ := []) (Δ := []) x y t φ rfl hcap
    ⟨hmax, fun _ m => False.elim (List.not_mem_nil m), fun _ m => False.elim (List.not_mem_nil m)⟩ hbase hstep
  have hsub : V1SOProof [substNumSO x t φ] [.or (.s0 (.eq t .zero)) (.bEx yp t (.s0 (.eq (.add
    (.var yp) .one) t)))] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [↓reduceIte, Nat.ne_of_lt hyx]
    refine .orL (.orR (v1_wR1 (v1_s0_1 (Γ := [(SigmaB0Form.eq (.var x) .zero).substNum x t]) (d := .eq t .zero)
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_substNum] at h
        dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; rwa [updateEnv_same] at h) List.mem_cons_self)) ?_
    refine .orR (v1_wR1 (v1_bEx_imp fun y1 _ _ _ _ => by
      dsimp only [substNumSO]
      exact v1_wL1 (v1_s0_1
        (Γ := [((SigmaB0Form.eq (.add (.var yp) .one) (.var x)).substNum x t).substNum yp (.var y1)])
        (d := (SigmaB0Form.eq (.add (.var yp) .one) t).substNum yp (.var y1)) fun ρ σ hall => by
          have h := hall _ List.mem_cons_self
          rw [satSigmaB0_substNum, satSigmaB0_substNum] at h; rw [satSigmaB0_substNum]
          dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
          rw [updateEnv_same, updateEnv_ne _ _ (by omega : yp ≠ x), updateEnv_same,
            evalLen_updateNum_unused (ρ y1) _ _ (hasNumVarTerm_false_of_gt hyp)] at h
          rw [updateEnv_same, evalLen_updateNum_unused (ρ y1) _ _ (hasNumVarTerm_false_of_gt hyp)]; exact h)
        List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self))
  exact .weaken (fun _ m => False.elim (List.not_mem_nil m))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) (fun m => False.elim (List.not_mem_nil m)))
    (v1_cut1L (substNumSO x t φ) hind hsub)

/-- Semantic evaluation of `isBinBitLenForm X (.var y) nB`. -/
theorem sat_isBinBitLenForm_var {ρ : Nat → Nat} {σ : Nat → List Bool} {X y nB : Nat}
    (h0 : y ≠ nB) :
    satSigmaB0 ρ σ (isBinBitLenForm X (.var y) nB) = decide (ρ y = bitLen (binWordToNat (σ X))) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, bitLen_eq_iff_max_true_bit (bitLen_binWordToNat_le (σ X))]
  dsimp only [isBinBitLenForm, maxBitLenPredForm]
  simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.not_eq_true', satSigmaB0_imp, NumTerm.eval, NumTerm.evalLen,
    updateEnv_same, updateEnv_ne _ _ h0, updateEnv_ne _ _ (by omega : nB ≠ nB + 1)]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
  apply or_congr
  · exact and_congr (iff_of_eq decide_eq_true_eq) (forall_congr' fun k => imp_congr Iff.rfl
    (by rw [testBit_binWordToNat]))
  · refine exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (by rw [testBit_binWordToNat]) (forall_congr' fun j => imp_congr Iff.rfl ?_)))
    rw [testBit_binWordToNat]
    exact ⟨fun h hkj => h.elim (fun hle => absurd hkj (Nat.not_lt.mpr hle)) id,
      fun h => (Nat.lt_or_ge k j).elim (fun hlt => Or.inr (h hlt)) Or.inl⟩

/-- Provable binary bit-length existence `∃ yL < |X| + 1, isBinBitLenForm X (.var yL) nB` in `V¹`. -/
theorem v1_bitLen_exists {Γ Δ : List SOForm} (X yL nB : Nat) (h0 : yL ≠ nB) :
    V1SOProof Γ (.bEx yL (.add (.len X) .one) (.s0 (isBinBitLenForm X (.var yL) nB)) :: Δ) := by
  let x := max yL (nB + 2) + 1; let y := x + 1
  let prefForm : SigmaB0Form := maxBitLenPredForm (.var x) (.var yL) (fun u => .mem u X) nB
  let φ : SOForm := .bEx yL (.add (.var x) .one) (.s0 prefForm)
  have hcap : noCaptureSubstSO x (.len X) φ = true := by
    dsimp only [φ, noCaptureSubstSO]; simp [show yL ≠ x by omega, hasNumVarTerm]
  have hmax : maxNumVarSO φ < y := by
    dsimp only [φ, prefForm, maxBitLenPredForm, SigmaB0Form.imp, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hxnB : ∀ (f : Nat → Nat) (v : Nat), updateEnv f nB v x = f x :=
    fun f v => updateEnv_ne f v (show x ≠ nB by omega)
  have hbase : V1SOProof [] [substNumSO x .zero φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [show yL ≠ x by omega, ↓reduceIte]
    exact .bExR .zero rfl (v1_s0_1 (Γ := []) (d := .lt .zero (.add .zero .one)) fun _ _ _ => rfl)
      (v1_s0_1 (Γ := []) (d := (prefForm.substNum x .zero).substNum yL .zero) fun ρ σ _ => by
        rw [satSigmaB0_substNum, satSigmaB0_substNum]
        simp only [prefForm, maxBitLenPredForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne _ _ (show yL ≠ x by omega)]; rfl)
  have hstep : V1SOProof [substNumSO x (.var y) φ] [substNumSO x (.add (.var y) .one) φ] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [show yL ≠ x by omega, ↓reduceIte]
    refine v1_bExL_any (y + 1) fun y1 hy1 _ => ?_
    have hsp : V1SOProof [] [.s0 (.neg (.mem (.var y) X)), .s0 (.mem (.var y) X)] :=
      v1_s0_valid [] [.neg (.mem (.var y) X), .mem (.var y) X] fun ρ σ _ => by
        cases h : OracleCircuit.lookup (σ X) (ρ y)
        · exact ⟨_, List.mem_cons_self, by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h]; rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
            dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact h⟩
    have hneg_branch : V1SOProof [.s0 (.neg (.mem (.var y) X)), .s0 (.lt (.var y1) (.add (.var y) .one)),
         .s0 ((prefForm.substNum x (.var y)).substNum yL (.var y1))]
        [.bEx yL (.add (.add (.var y) .one) .one) (.s0 (prefForm.substNum x (.add (.var y) .one)))] :=
      .bExR (.var y1) rfl
        (v1_wL1 (v1_s0_1 (Γ := [.lt (.var y1) (.add (.var y) .one)])
          (d := .lt (.var y1) (.add (.add (.var y) .one) .one)) fun ρ _ hall => by
            have h := hall _ List.mem_cons_self
            dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
            dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; omega)
          (List.mem_cons_of_mem _ List.mem_cons_self))
        (v1_wL2 (v1_s0_1 (Γ := [.neg (.mem (.var y) X), (prefForm.substNum x (.var y)).substNum yL (.var y1)])
          (d := (prefForm.substNum x (.add (.var y) .one)).substNum yL (.var y1)) fun ρ σ hall => by
            have hneg := hall _ List.mem_cons_self; have hprev := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [satSigmaB0_substNum, satSigmaB0_substNum] at hprev ⊢
            simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, Bool.not_eq_true'] at hneg
            simp only [prefForm, maxBitLenPredForm, satSigmaB0, Bool.or_eq_true, Bool.and_eq_true,
              List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', satSigmaB0_imp,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show yL ≠ x by omega),
              hxnB, updateEnv_ne _ _ h0, updateEnv_ne _ _ (show nB ≠ nB + 1 by omega),
              updateEnv_ne _ _ (show y ≠ yL by omega), decide_eq_true_eq, decide_eq_false_iff_not,
                Nat.not_lt] at hprev ⊢
            rcases hprev with ⟨h0v, hall0⟩ | ⟨u, hu, heq, htu, hab⟩
            · exact Or.inl ⟨h0v, fun u hu => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu)).elim (hall0 u) (· ▸ hneg)⟩
            · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, heq, htu, fun v hv =>
                (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv)).elim (hab v) (· ▸ Or.inr hneg)⟩)
          List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hpos_branch : V1SOProof [.s0 (.mem (.var y) X), .s0 (.lt (.var y1) (.add (.var y) .one)),
         .s0 ((prefForm.substNum x (.var y)).substNum yL (.var y1))]
        [.bEx yL (.add (.add (.var y) .one) .one) (.s0 (prefForm.substNum x (.add (.var y) .one)))] :=
      .bExR (.add (.var y) .one) rfl
        (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
          (v1_s0_1 (Γ := []) (d := .lt (.add (.var y) .one) (.add (.add (.var y) .one) .one)) fun _ _ _ => by
            dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)))
        (v1_wL1 (v1_s0_1 (Γ := [.mem (.var y) X])
          (d := (prefForm.substNum x (.add (.var y) .one)).substNum yL (.add (.var y) .one)) fun ρ σ hall => by
            have hmem := hall _ List.mem_cons_self
            rw [satSigmaB0_substNum, satSigmaB0_substNum]
            simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hmem
            simp only [prefForm, maxBitLenPredForm, satSigmaB0, Bool.or_eq_true, Bool.and_eq_true,
              List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', satSigmaB0_imp,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ (show yL ≠ x by omega),
              hxnB, updateEnv_ne _ _ h0, updateEnv_ne _ _ (show nB ≠ nB + 1 by omega),
              updateEnv_ne _ _ (show y ≠ yL by omega), decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
            exact Or.inr ⟨ρ y, Nat.lt_succ_self _, rfl, hmem, fun v hv => Or.inl (Nat.le_of_lt_succ hv)⟩)
          List.mem_cons_self)
    exact .cut (.s0 (.mem (.var y) X))
      (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_of_mem _ List.mem_cons_self) (fun m => (List.mem_cons.mp m).elim
          (· ▸ List.mem_cons_self) (fun m' => False.elim (List.not_mem_nil m'))))
        (v1_cut1R (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) hsp :
            V1SOProof [.s0 (.lt (.var y1) (.add (.var y) .one)),
              .s0 ((prefForm.substNum x (.var y)).substNum yL (.var y1))]
              [.s0 (.neg (.mem (.var y) X)), .s0 (.mem (.var y) X)]) hneg_branch))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          fun m2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) hpos_branch)
  have hind := V1SOProof.indSigma11b (Γ := []) (Δ := []) x y (.len X) φ rfl hcap
    ⟨hmax, fun _ m => False.elim (List.not_mem_nil m), fun _ m => False.elim (List.not_mem_nil m)⟩ hbase hstep
  have hfin : V1SOProof [substNumSO x (.len X) φ] [.bEx yL (.add (.len X) .one) (.s0 (isBinBitLenForm X
    (.var yL) nB))] := by
    dsimp only [φ, substNumSO, NumTerm.substNum]; simp only [show yL ≠ x by omega, ↓reduceIte]
    exact v1_bEx_imp fun y1 _ _ _ _ =>
      v1_wL1 (v1_s0_1 (Γ := [(prefForm.substNum x (.len X)).substNum yL (.var y1)])
        (d := (isBinBitLenForm X (.var yL) nB).substNum yL (.var y1)) fun ρ σ hall => by
          have h := hall _ List.mem_cons_self
          rw [satSigmaB0_substNum, satSigmaB0_substNum] at h; rw [satSigmaB0_substNum]
          dsimp only [isBinBitLenForm, prefForm, maxBitLenPredForm] at h ⊢
          simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
            List.mem_range, Bool.not_eq_true', satSigmaB0_imp, NumTerm.eval, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne _ _ (show yL ≠ x by omega), hxnB,
            updateEnv_ne _ _ h0, updateEnv_ne _ _ (show nB ≠ nB + 1 by omega)] at h ⊢
          exact h) List.mem_cons_self
  exact .weaken (fun _ m => False.elim (List.not_mem_nil m))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) (fun m => False.elim (List.not_mem_nil m)))
    (v1_cut1L (substNumSO x (.len X) φ) hind hfin)

/-! ### Bit-Length Bound and Uniqueness for `pv1FuncEval` in `V1SOProof` -/

private theorem hasStrVar_polyBoundNumTerm (p : PolyBound) {t : NumTerm} {Z : Nat}
    (ht : t.hasStrVar Z = false) : (polyBoundNumTerm p t).hasStrVar Z = false := by
  have hc : ∀ c, (natConstNumTerm c).hasStrVar Z = false := by
    intro c; induction c with | zero => rfl | succ _ ih => dsimp [natConstNumTerm, NumTerm.hasStrVar]; rw [ih]; rfl
  have hp : ∀ e u, u.hasStrVar Z = false → (powNumTerm u e).hasStrVar Z = false := by
    intro e; induction e with
    | zero => intro _ _; rfl
    | succ _ ih => intro u hu; dsimp [powNumTerm, NumTerm.hasStrVar]; rw [ih u hu, hu]; rfl
  dsimp [polyBoundNumTerm, NumTerm.hasStrVar]; rw [hc, hp _ _ (by dsimp [NumTerm.hasStrVar]; rw [ht]; rfl)]; rfl

private theorem hasStrVar_sumInputLens {Z : Nat} : ∀ {k : Nat} (vs : Fin k → Nat),
    (∀ i, vs i ≠ Z) → (sumInputLens vs).hasStrVar Z = false
  | 0, _, _ => rfl
  | _ + 1, vs, h => by
      dsimp [sumInputLens, NumTerm.hasStrVar]
      rw [decide_eq_false (h 0), hasStrVar_sumInputLens (fun j => vs j.succ) (fun j => h j.succ)]; rfl

private theorem hasStrVar_s11CodeLenBound {Z : Nat} {k : Nat} (sm : Fin k → Nat) (h : ∀ i, sm i ≠ Z) :
    ∀ c : S11Code k, (s11CodeLenBound sm c).hasStrVar Z = false
  | .cvar i => by dsimp [s11CodeLenBound, NumTerm.hasStrVar]; exact decide_eq_false (h i)
  | .zero | .one | .two => rfl
  | .s0 c | .s1 c => by dsimp [s11CodeLenBound, NumTerm.hasStrVar]; rw [hasStrVar_s11CodeLenBound sm h c]; rfl
  | .half c => hasStrVar_s11CodeLenBound sm h c
  | .smash c₁ c₂ => by
      dsimp [s11CodeLenBound, NumTerm.hasStrVar]
      rw [hasStrVar_s11CodeLenBound sm h c₁, hasStrVar_s11CodeLenBound sm h c₂]; rfl

private theorem hasStrVar_s11CodeBitForm {Z : Nat} {k : Nat} (sm : Fin k → Nat) (h : ∀ i, sm i ≠ Z) :
    ∀ (c : S11Code k) (tIdx : NumTerm) (nB : Nat),
      tIdx.hasStrVar Z = false → (s11CodeBitForm sm c tIdx nB).hasStrVar Z = false
  | .cvar i, _, _, ht => by dsimp [s11CodeBitForm, SigmaB0Form.hasStrVar]; rw [ht, decide_eq_false (h i)]; rfl
  | .zero, _, _, _ => rfl
  | .one, _, _, ht | .two, _, _, ht => by simpa [s11CodeBitForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar] using ht
  | .s0 c, _, nB, ht | .s1 c, _, nB, ht => by
      dsimp [s11CodeBitForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [ht, hasStrVar_s11CodeBitForm sm h c (.var nB) (nB + 1) rfl]; simp
  | .half c, tIdx, nB, ht =>
      hasStrVar_s11CodeBitForm sm h c (.add tIdx .one) nB (by simp [NumTerm.hasStrVar, ht])
  | .smash c₁ c₂, _, nB, ht => by
      dsimp [s11CodeBitForm, maxBitLenPredForm, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [hasStrVar_s11CodeLenBound sm h c₁, hasStrVar_s11CodeLenBound sm h c₂, ht,
        hasStrVar_s11CodeBitForm sm h c₁ (.var (nB + 2)) (nB + 4) rfl,
        hasStrVar_s11CodeBitForm sm h c₁ (.var (nB + 3)) (nB + 4) rfl,
        hasStrVar_s11CodeBitForm sm h c₂ (.var (nB + 2)) (nB + 4) rfl,
        hasStrVar_s11CodeBitForm sm h c₂ (.var (nB + 3)) (nB + 4) rfl]; simp

/-- Any string variable disjoint from `inVars` and `outVar` is not free in `pv1FuncEval`. -/
theorem hasFreeStrSO_pv1FuncEval : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase Z : Nat),
    (∀ i, inVars i ≠ Z) → outVar ≠ Z →
    hasFreeStrSO Z (pv1FuncEval f inVars outVar nBase sBase) = false
  | _, .zero _, _, _, _, _, _, _, ho =>
      by simp [pv1FuncEval, binZeroForm, hasFreeStrSO, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, ho]
  | _, .proj i, iv, _, _, _, _, hi, ho =>
      by simp [pv1FuncEval, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO, SigmaB0Form.hasStrVar,
           NumTerm.hasStrVar, hi i, ho]
  | 1, .s0, iv, _, nB, _, _, hi, ho | 1, .s1, iv, _, nB, _, _, hi, ho | 1, .half, iv, _, nB, _, _, hi, ho => by
      dsimp [pv1FuncEval, codeEqOutForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO, SigmaB0Form.hasStrVar,
        NumTerm.hasStrVar]
      rw [decide_eq_false ho, hasStrVar_s11CodeLenBound iv hi _, hasStrVar_s11CodeBitForm iv hi _ (.var nB)
        (nB + 1) rfl]; rfl
  | _, .smash, iv, _, nB, _, _, hi, ho => by
      dsimp [pv1FuncEval, codeEqOutForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO, SigmaB0Form.hasStrVar,
        NumTerm.hasStrVar]
      rw [decide_eq_false ho, hasStrVar_s11CodeLenBound iv hi _, hasStrVar_s11CodeBitForm iv hi _ (.var nB)
        (nB + 1) rfl]; rfl
  | _, .cond, iv, _, _, _, _, hi, ho => by
      simp [pv1FuncEval, binZeroForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hi 0, hi 1, hi 2, ho]
  | _, .eqB, iv, _, _, _, _, hi, ho => by
      simp [pv1FuncEval, binEqForm, binOneForm, binZeroForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hi 0, hi 1, ho]
  | _, .leB, iv, _, _, _, _, hi, ho => by
      simp [pv1FuncEval, binLeForm, binEqForm, binOneForm, binZeroForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeStrSO,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hi 0, hi 1, ho]
  | _, .comp (m := m) g hs, iv, ov, nB, sB, Z, hi, ho => by
      dsimp only [pv1FuncEval]
      have hrec : ∀ rem idx, rem + idx = m → (∀ j : Fin m, j.val < idx → sB + j.val ≠ Z) →
          hasFreeStrSO Z (bindCompArgs m (fun i W => pv1FuncEval (hs i) iv W nB (sB + m))
            (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
            (pv1FuncEval g (fun j => sB + j.val) ov nB (sB + m)) sB rem idx) = false := by
        intro rem; induction rem with
        | zero =>
            intro idx hle hlt; dsimp only [bindCompArgs]
            exact hasFreeStrSO_pv1FuncEval g _ ov nB (sB + m) Z (fun j => hlt j (by omega)) ho
        | succ rem ih =>
            intro idx hle hlt; have hidx : idx < m := by omega
            dsimp only [bindCompArgs]; simp only [hidx, ↓reduceDIte, hasFreeStrSO]
            rw [hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv hi), Bool.false_or]
            rcases Decidable.em (sB + idx = Z) with rfl | hne
            · simp
            · simp only [hne, ↓reduceIte]
              rw [hasFreeStrSO_pv1FuncEval (hs ⟨idx, hidx⟩) iv (sB + idx) nB (sB + m) Z hi hne,
                ih (idx + 1) (by omega) fun j hj => by
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | h'
                  · exact hlt j h'
                  · rw [h']; exact hne]; rfl
      exact hrec m 0 (Nat.add_zero m) (fun _ h => absurd h (Nat.not_lt_zero _))
  | _, .lrn base step0 step1 bound, iv, ov, nB, sB, Z, hi, ho => by
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      have htW : tW.hasStrVar Z = false := by
        dsimp [tW, NumTerm.hasStrVar]; rw [hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv hi)]; rfl
      have hrc : ∀ R tRow, R ≠ Z → sB ≠ Z → tRow.hasStrVar Z = false →
          (lrnRowCopyForm (nB + 3) R sB tW tRow).hasStrVar Z = false := fun R tRow hRZ hsZ htR => by
        dsimp [lrnRowCopyForm, tW, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        rw [hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv hi), htR, decide_eq_false hRZ,
          decide_eq_false hsZ]; rfl
      dsimp only [pv1FuncEval]
      have hbl : (isBinBitLenForm (iv 0) (.var nB) (nB + 4)).hasStrVar Z = false := by
        simp [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hi 0]
      change ((NumTerm.add (.len (iv 0)) .one).hasStrVar Z ||
        ((isBinBitLenForm (iv 0) (.var nB) (nB + 4)).hasStrVar Z ||
          ((NumTerm.mul (.add (.len (iv 0)) .one) tW).hasStrVar Z ||
            if sB = Z then false else hasFreeStrSO Z (lrnTableBodyForm _ _ _ _ _ _ _ _ _ _ _ _ _)))) = false
      have hlen0 : (NumTerm.add (.len (iv 0)) .one).hasStrVar Z = false := by
        simp [NumTerm.hasStrVar, hi 0]
      rw [hlen0, hbl, show (NumTerm.mul (.add (.len (iv 0)) .one) tW).hasStrVar Z = false by
        dsimp [NumTerm.hasStrVar]; rw [decide_eq_false (hi 0), htW]; rfl]
      simp only [Bool.false_or]
      rcases Decidable.em (sB = Z) with rfl | hs0
      · simp
      · simp only [hs0, ↓reduceIte]
        dsimp only [lrnTableBodyForm]
        change (hasFreeStrSO Z (.exStr (sB + 1) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero))
            (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)))) ||
          (hasFreeStrSO Z (lrnStepBodyForm _ _ _ _ _ _ _ _ _ _ _ _) ||
            hasFreeStrSO Z (.exStr (sB + 2) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB)))
              (.s0 (binEqForm ov (sB + 2) (nB + 4))))))) = false
        have h1 : hasFreeStrSO Z (.exStr (sB + 1) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero))
            (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)))) = false := by
          dsimp only [hasFreeStrSO]; rw [htW, Bool.false_or]
          rcases Decidable.em (sB + 1 = Z) with rfl | hs1
          · simp
          · simp only [hs1, ↓reduceIte]
            rw [hrc _ .zero hs1 hs0 rfl, hasFreeStrSO_pv1FuncEval base _ _ (nB + 6) (sB + 8) Z (fun j =>
              hi j.succ) hs1]; rfl
        have h2 : hasFreeStrSO Z (.exStr (sB + 2) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB)))
            (.s0 (binEqForm ov (sB + 2) (nB + 4))))) = false := by
          dsimp only [hasFreeStrSO]; rw [htW, Bool.false_or]
          rcases Decidable.em (sB + 2 = Z) with rfl | hs2
          · simp
          · simp only [hs2, ↓reduceIte]
            rw [hrc _ (.var nB) hs2 hs0 rfl]
            simp [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, ho, hs2]
        rw [h1, h2, Bool.false_or, Bool.or_false]
        dsimp only [lrnStepBodyForm, hasFreeStrSO, NumTerm.hasStrVar]
        rw [decide_eq_false (hi 0)]; simp only [Bool.false_or, Bool.or_false]
        have hdeq : (SigmaB0Form.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one)
          (.var nB)).hasStrVar Z = false := rfl
        rw [hdeq, Bool.false_or]
        rcases Decidable.em (sB + 3 = Z) with rfl | hs3
        · simp
        · simp only [hs3, ↓reduceIte]
          have hsh : (SigmaB0Form.bAll (nB + 3) (.len (iv 0)) (.iff (.mem (.var (nB + 3)) (sB + 3))
              (.mem (.add (.var (nB + 2)) (.var (nB + 3))) (iv 0)))).hasStrVar Z = false := by
            simp [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hi 0, hs3]
          have htWp : (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
            (sumInputLens iv)).hasStrVar Z = false :=
            hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv hi)
          rw [hsh, htWp]; simp only [Bool.false_or]
          rcases Decidable.em (sB + 4 = Z) with rfl | hs4
          · simp
          · simp only [hs4, ↓reduceIte]; rw [hrc _ (.var (nB + 1)) hs4 hs0 rfl]; simp only [Bool.false_or]
            rcases Decidable.em (sB + 5 = Z) with rfl | hs5
            · simp
            · simp only [hs5, ↓reduceIte]
              rw [hrc _ (.add (.var (nB + 1)) .one) hs5 hs0 rfl,
                hasStrVar_polyBoundNumTerm _ (by dsimp [NumTerm.hasStrVar]; rw [hasStrVar_sumInputLens iv hi]; rfl)]
              simp only [Bool.false_or]
              rcases Decidable.em (sB + 6 = Z) with rfl | hs6
              · simp
              · simp only [hs6, ↓reduceIte]
                have hfc3 : ∀ i, Fin.cases (sB + 3) (fun j => iv j.succ) i ≠ Z := fun i => by
                  cases i using Fin.cases with | zero => exact hs3 | succ j => exact hi j.succ
                rw [hasFreeStrSO_pv1FuncEval bound _ _ (nB + 6) (sB + 8) Z hfc3 hs6, Bool.false_or]
                have hpb : ∀ p, (polyBoundNumTerm p (.add (.add (sumInputLens iv) (.add (polyBoundNumTerm
                    (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)) .one)).hasStrVar Z = false :=
                  fun p => hasStrVar_polyBoundNumTerm p (by dsimp [NumTerm.hasStrVar]; rw [hasStrVar_sumInputLens iv hi,
                    hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv hi)]; rfl)
                have hfc34 : ∀ i, Fin.cases (sB + 3) (Fin.cases (sB + 4) (fun j => iv j.succ)) i ≠ Z := fun i => by
                  cases i using Fin.cases with | zero => exact hs3 | succ j =>
                    cases j using Fin.cases with | zero => exact hs4 | succ u => exact hi u.succ
                simp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, decide_eq_false (hi 0), hpb, Bool.false_or,
                  Bool.or_false]
                rcases Decidable.em (sB + 7 = Z) with rfl | hs7
                · simp
                · simp only [hs7, ↓reduceIte]
                  rw [hasFreeStrSO_pv1FuncEval step0 _ _ (nB + 6) (sB + 8) Z hfc34 hs7,
                    hasFreeStrSO_pv1FuncEval step1 _ _ (nB + 6) (sB + 8) Z hfc34 hs7]
                  simp [binMinForm, binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp,
                    SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hs5, hs6, hs7]
  | _, .oracleF hb, _, _, _, _, _, _, _ | _, .oracleG hb, _, _, _, _, _, _, _ => by cases hb

/-! ### `PV₁` Function-Graph Uniqueness and `V1BaseEntry.rsuvS0` Bridge -/

private theorem mem_filterNumOps {z : Nat} {op : SubOp} : ∀ {ops : List SubOp},
    op ∈ filterNumOps z ops → op ∈ ops
  | [], h => h
  | .inl (x, s) :: ops, h => by
      dsimp only [filterNumOps] at h; rcases Decidable.em (z = x) with hzx | hzx
      · simp only [hzx, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (mem_filterNumOps h)
      · simp only [hzx, ↓reduceIte] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterNumOps)
  | .inr _ :: _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterNumOps)

private theorem mem_filterStrOps {Y : Nat} {op : SubOp} : ∀ {ops : List SubOp},
    op ∈ filterStrOps Y ops → op ∈ ops
  | [], h => h
  | .inl _ :: _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterStrOps)
  | .inr (A, B) :: ops, h => by
      dsimp only [filterStrOps] at h; rcases Decidable.em (Y = A) with hYA | hYA
      · simp only [hYA, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (mem_filterStrOps h)
      · simp only [hYA, ↓reduceIte] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterStrOps)

private theorem opsAvoidNum_of_fresh (z : Nat) : ∀ (ops : List SubOp),
    (∀ x s, .inl (x, s) ∈ ops → ∃ y, s = .var y ∧ z < y) → opsAvoidNum z ops
  | [], _ => trivial
  | .inl (x, s) :: ops, h => by
      obtain ⟨y, rfl, hy⟩ := h x s List.mem_cons_self
      exact ⟨fun _ => by dsimp [hasNumVarTerm]; exact decide_eq_false (Nat.ne_of_gt hy),
        opsAvoidNum_of_fresh z ops fun a b m => h a b (List.mem_cons_of_mem _ m)⟩
  | .inr _ :: ops, h => opsAvoidNum_of_fresh z ops fun a b m => h a b (List.mem_cons_of_mem _ m)

private theorem opsAvoidStr_of_fresh (Y : Nat) : ∀ (ops : List SubOp),
    (∀ x s, .inl (x, s) ∈ ops → ∃ y, s = .var y) → (∀ A B, .inr (A, B) ∈ ops → Y < B) → opsAvoidStr Y ops
  | [], _, _ => trivial
  | .inl (x, s) :: ops, hn, hs => by
      obtain ⟨y, rfl⟩ := hn x s List.mem_cons_self
      exact ⟨rfl, opsAvoidStr_of_fresh Y ops (fun a b m => hn a b (List.mem_cons_of_mem _ m))
        (fun a b m => hs a b (List.mem_cons_of_mem _ m))⟩
  | .inr (A, B) :: ops, hn, hs => ⟨fun _ => Nat.ne_of_gt (hs A B List.mem_cons_self), opsAvoidStr_of_fresh Y ops
      (fun a b m => hn a b (List.mem_cons_of_mem _ m)) (fun a b m => hs a b (List.mem_cons_of_mem _ m))⟩

/-- Substitution operation list `ops` has no variable capture on `φ` when all targets are fresh. -/
theorem opsNoCapture_of_fresh : ∀ (φ : SOForm) (ops : List SubOp),
    (∀ x s, .inl (x, s) ∈ ops → ∃ y, s = .var y ∧ maxNumVarSO φ < y) →
    (∀ A B, .inr (A, B) ∈ ops → maxStrVarSO φ < B) → opsNoCapture ops φ
  | .s0 _, _, _, _ => trivial
  | .and φ ψ, ops, hn, hs | .or φ ψ, ops, hn, hs =>
      ⟨opsNoCapture_of_fresh φ ops (fun x s m => let ⟨y, e, hy⟩ := hn x s m
          ⟨y, e, Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy⟩)
        (fun A B m => Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hs A B m)),
       opsNoCapture_of_fresh ψ ops (fun x s m => let ⟨y, e, hy⟩ := hn x s m
          ⟨y, e, Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy⟩)
        (fun A B m => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hs A B m))⟩
  | .bAll z _ φ, ops, hn, hs | .bEx z _ φ, ops, hn, hs =>
      ⟨opsAvoidNum_of_fresh z ops fun x s m => let ⟨y, e, hy⟩ := hn x s m
        ⟨y, e, Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy⟩,
       opsNoCapture_of_fresh φ (filterNumOps z ops)
        (fun x s m => let ⟨y, e, hy⟩ := hn x s (mem_filterNumOps m)
          ⟨y, e, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hy⟩)
        (fun A B m => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (hs A B (mem_filterNumOps m)))⟩
  | .exStr Y _ φ, ops, hn, hs | .allStr Y _ φ, ops, hn, hs =>
      ⟨opsAvoidStr_of_fresh Y ops (fun x s m => let ⟨y, e, _⟩ := hn x s m; ⟨y, e⟩)
        (fun A B m => Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hs A B m)),
       opsNoCapture_of_fresh φ (filterStrOps Y ops)
        (fun x s m => let ⟨y, e, hy⟩ := hn x s (mem_filterStrOps m)
          ⟨y, e, Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy⟩)
        (fun A B m => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          (hs A B (mem_filterStrOps m)))⟩

/-- Equivalent substitution lists agreeing on inputs and output yield `V1Iff` on `pv1FuncEval`. -/
theorem v1_peel_ops_pv1 {k : Nat} (f : PV1Func false k) (iv : Fin k → Nat) (ov nB sB : Nat)
    (ops₁ ops₂ : List SubOp) (h1 : opsNoCapture ops₁ (pv1FuncEval f iv ov nB sB))
    (h2 : opsNoCapture ops₂ (pv1FuncEval f iv ov nB sB))
    (hEq : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      (∀ i, (evalOps ops₁ ρ σ).2 (iv i) = (evalOps ops₂ ρ σ).2 (iv i)) ∧
      (evalOps ops₁ ρ σ).2 ov = (evalOps ops₂ ρ σ).2 ov) :
    V1Iff [] (applyOps ops₁ (pv1FuncEval f iv ov nB sB)) (applyOps ops₂ (pv1FuncEval f iv ov nB sB)) :=
  v1_applyOps_congr _ ops₁ ops₂ h1 h2 fun ρ σ =>
    ⟨fun x hx => absurd hx (by rw [hasFreeNumSO_pv1FuncEval]; exact Bool.false_ne_true),
     fun X hX => by
       rcases Decidable.em (X = ov) with rfl | hXo
       · exact (hEq ρ σ).2
       · rcases Decidable.em (∃ i, iv i = X) with ⟨i, rfl⟩ | hXi
         · exact (hEq ρ σ).1 i
         · exact absurd hX (by
             rw [hasFreeStrSO_pv1FuncEval f iv ov nB sB X (fun i e => hXi ⟨i, e⟩) (Ne.symm hXo)]
             exact Bool.false_ne_true)⟩

/-- Semantic equivalence of `lrnRowCopyForm` with `extractRow` for a row word of width `W`. -/
theorem binWordToNat_eq_extractRow_of_rowCopy {ρ : Nat → Nat} {σ : Nat → List Bool}
    {vj R T W : Nat} {tW tRow : NumTerm}
    (hW : tW.eval ρ σ = W) (hRlen : (σ R).length = W) (hvjW : tW.maxVar < vj)
    (hvjR : hasNumVarTerm vj tRow = false)
    (hsat : satSigmaB0 ρ σ (lrnRowCopyForm vj R T tW tRow) = true) :
    binWordToNat (σ R) = binWordToNat (extractRow (σ T) W (tRow.eval ρ σ)) := by
  dsimp only [lrnRowCopyForm] at hsat
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, hW] at hsat
  have hbits : ∀ j < W, OracleCircuit.lookup (σ R) j =
      OracleCircuit.lookup (σ T) (tRow.eval ρ σ * W + j) := fun j hj => by
    have h := hsat j hj
    have h1 : tW.eval (updateEnv ρ vj j) σ = W := (eval_update_fresh vj j ρ σ tW hvjW).trans hW
    have h2 : tRow.eval (updateEnv ρ vj j) σ = tRow.eval ρ σ :=
      eval_updateNum_unused_term (z := vj) j ρ σ hvjR
    dsimp only [NumTerm.eval, NumTerm.evalLen] at h
    rw [updateEnv_same] at h
    change OracleCircuit.lookup (σ R) j = OracleCircuit.lookup (σ T)
      (tRow.eval (updateEnv ρ vj j) σ * tW.eval (updateEnv ρ vj j) σ + j) at h
    rwa [h1, h2] at h
  unfold binWordToNat; dsimp only [extractRow]; rw [hRlen, tab_length]
  refine sumPow2Bits_congr fun j hj => ?_
  rw [hbits j hj, lookup_tab, decide_eq_true hj, Bool.true_and]

private theorem v1_bindCompArgs_unique {k₁ k₂ m : Nat}
    (g : PV1Func false m) (hs₁ : Fin m → PV1Func false k₁) (hs₂ : Fin m → PV1Func false k₂)
    (in₁ : Fin k₁ → Nat) (in₂ : Fin k₂ → Nat) (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat)
    (Γ_eq : List SOForm)
    (hIn₁ : ∀ i, in₁ i < sB₁ ∨ sB₁ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))) ≤ in₁ i)
    (ho₁ : out₁ < sB₁ ∨ sB₁ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))) ≤ out₁)
    (hIn₂ : ∀ i, in₂ i < sB₂ ∨ sB₂ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))) ≤ in₂ i)
    (ho₂ : out₂ < sB₂ ∨ sB₂ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))) ≤ out₂)
    (hhs : ∀ (i : Fin m) (Z₁ Z₂ : Nat),
      (Z₁ < sB₁ + m ∨ sB₁ + m + pv1StrSpan (hs₁ i) ≤ Z₁) →
      (Z₂ < sB₂ + m ∨ sB₂ + m + pv1StrSpan (hs₂ i) ≤ Z₂) →
      V1SOProof (pv1FuncEval (hs₁ i) in₁ Z₁ nB₁ (sB₁ + m) :: pv1FuncEval (hs₂ i) in₂ Z₂ nB₂ (sB₂ + m) :: Γ_eq)
        [.s0 (binEqForm Z₁ Z₂ vj)])
    (hg : ∀ (mid₁ mid₂ : Fin m → Nat),
      (∀ j, mid₁ j < sB₁ + m ∨ sB₁ + m + pv1StrSpan g ≤ mid₁ j) →
      (∀ j, mid₂ j < sB₂ + m ∨ sB₂ + m + pv1StrSpan g ≤ mid₂ j) →
      V1SOProof (pv1FuncEval g mid₁ out₁ nB₁ (sB₁ + m) :: pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m) ::
        (List.finRange m).map (fun j => .s0 (binEqForm (mid₁ j) (mid₂ j) vj)))
        [.s0 (binEqForm out₁ out₂ vj)]) :
    V1SOProof (pv1FuncEval (.comp g hs₁) in₁ out₁ nB₁ sB₁ :: pv1FuncEval (.comp g hs₂) in₂ out₂ nB₂ sB₂ :: Γ_eq)
      [.s0 (binEqForm out₁ out₂ vj)] := by
  dsimp only [pv1FuncEval]
  have hren_bc : ∀ {k : Nat} (hs : Fin m → PV1Func false k) (iv : Fin k → Nat) (ov nB sB : Nat)
      (rem idx W Z : Nat) (midVars : Fin m → Nat),
      rem + idx ≤ m → W < sB + idx → (∀ i, iv i ≠ W) → ov ≠ W →
      renameFreeStrSO W Z
        (bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g midVars ov nB (sB + m)) sB rem idx) =
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g (fun j => if midVars j = W then Z else midVars j) ov nB (sB + m))
        sB rem idx := by
    intro k hs iv ov nB sB rem; induction rem with
    | zero =>
        intro idx W Z midVars _ hW _ hov; dsimp only [bindCompArgs]
        rw [renameFreeStrSO_pv1FuncEval W Z g midVars ov nB (sB + m) (Or.inl (by omega))]
        simp only [hov, ↓reduceIte]
    | succ rem ih =>
        intro idx W Z midVars hle hW hWin hov; have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
        have hne : sB + idx ≠ W := by omega
        simp only [hne, ↓reduceIte, renameStrTerm_polyBoundNumTerm, renameStrTerm_sumInputLens]
        have hfin : (fun j => if iv j = W then Z else iv j) = iv :=
          funext fun j => by simp only [hWin j, ↓reduceIte]
        rw [hfin, renameFreeStrSO_pv1FuncEval W Z (hs ⟨idx, hlt⟩) iv (sB + idx) nB (sB + m) (Or.inl (by omega)),
          hfin, ih (idx + 1) W Z midVars (by omega) (by omega) hWin hov]
        simp only [hne, ↓reduceIte]
  have hrec : ∀ (rem idx : Nat) (mid₁ mid₂ : Fin m → Nat) (Γacc : List SOForm),
      rem + idx = m →
      (∀ j : Fin m, mid₁ j < sB₁ + m ∨ sB₁ + m + pv1StrSpan g ≤ mid₁ j) →
      (∀ j : Fin m, mid₂ j < sB₂ + m ∨ sB₂ + m + pv1StrSpan g ≤ mid₂ j) →
      (∀ j : Fin m, idx ≤ j.val → mid₁ j = sB₁ + j.val ∧ mid₂ j = sB₂ + j.val) →
      (∀ j : Fin m, j.val < idx → sB₁ + m ≤ mid₁ j ∧ sB₂ + m ≤ mid₂ j) →
      (∀ j : Fin m, j.val < idx → .s0 (binEqForm (mid₁ j) (mid₂ j) vj) ∈ Γacc) →
      V1SOProof
        (bindCompArgs m (fun i W => pv1FuncEval (hs₁ i) in₁ W nB₁ (sB₁ + m))
          (fun i => polyBoundNumTerm (lenPoly (hs₁ i)) (sumInputLens in₁))
          (pv1FuncEval g mid₁ out₁ nB₁ (sB₁ + m)) sB₁ rem idx ::
         bindCompArgs m (fun i W => pv1FuncEval (hs₂ i) in₂ W nB₂ (sB₂ + m))
          (fun i => polyBoundNumTerm (lenPoly (hs₂ i)) (sumInputLens in₂))
          (pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m)) sB₂ rem idx ::
         Γ_eq ++ Γacc)
        [.s0 (binEqForm out₁ out₂ vj)] := by
    intro rem; induction rem with
    | zero =>
        intro idx mid₁ mid₂ Γacc hsum hm1 hm2 _ _ hacc; dsimp only [bindCompArgs]
        exact .weaken (fun g' mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self) fun m2 => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp m2
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hacc j (by omega))))) (fun _ m => m) (hg mid₁ mid₂ hm1 hm2)
    | succ rem ih =>
        intro idx mid₁ mid₂ Γacc hsum hm1 hm2 hge hgt hacc; have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
        let fl1 := sB₁ + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))
        refine v1_exStrL_any fl1 fun Z₁ hZ1_fl _ => ?_
        refine v1_wSwapL (.andL ?_)
        have hW1_in : ∀ i, in₁ i ≠ sB₁ + idx := fun i => by rcases hIn₁ i with h1 | h2 <;> omega
        have hW1_ov : out₁ ≠ sB₁ + idx := by rcases ho₁ with h1 | h2 <;> omega
        have hfin1 : (fun j => if in₁ j = sB₁ + idx then Z₁ else in₁ j) = in₁ :=
          funext fun j => by simp only [hW1_in j, ↓reduceIte]
        rw [renameFreeStrSO_pv1FuncEval (sB₁ + idx) Z₁ (hs₁ ⟨idx, hlt⟩) in₁ (sB₁ + idx) nB₁ (sB₁ + m) (Or.inl
          (by omega)),
          hfin1, hren_bc hs₁ in₁ out₁ nB₁ sB₁ rem (idx + 1) (sB₁ + idx) Z₁ mid₁ (by omega) (by omega) hW1_in hW1_ov]
        simp only [↓reduceIte]
        let mid₁' := fun j => if mid₁ j = sB₁ + idx then Z₁ else mid₁ j
        refine v1_focusL (A := .exStr (sB₂ + idx) (polyBoundNumTerm (lenPoly (hs₂ ⟨idx, hlt⟩)) (sumInputLens in₂))
          (.and (pv1FuncEval (hs₂ ⟨idx, hlt⟩) in₂ (sB₂ + idx) nB₂ (sB₂ + m))
            (bindCompArgs m (fun i W => pv1FuncEval (hs₂ i) in₂ W nB₂ (sB₂ + m))
              (fun i => polyBoundNumTerm (lenPoly (hs₂ i)) (sumInputLens in₂))
              (pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m)) sB₂ rem (idx + 1)))) ?_
          (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
        let fl2 := sB₂ + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))
        refine v1_exStrL_any fl2 fun Z₂ hZ2_fl _ => ?_
        refine v1_wSwapL (.andL ?_)
        have hW2_in : ∀ i, in₂ i ≠ sB₂ + idx := fun i => by rcases hIn₂ i with h1 | h2 <;> omega
        have hW2_ov : out₂ ≠ sB₂ + idx := by rcases ho₂ with h1 | h2 <;> omega
        have hfin2 : (fun j => if in₂ j = sB₂ + idx then Z₂ else in₂ j) = in₂ :=
          funext fun j => by simp only [hW2_in j, ↓reduceIte]
        rw [renameFreeStrSO_pv1FuncEval (sB₂ + idx) Z₂ (hs₂ ⟨idx, hlt⟩) in₂ (sB₂ + idx) nB₂ (sB₂ + m) (Or.inl
          (by omega)),
          hfin2, hren_bc hs₂ in₂ out₂ nB₂ sB₂ rem (idx + 1) (sB₂ + idx) Z₂ mid₂ (by omega) (by omega) hW2_in hW2_ov]
        simp only [↓reduceIte]
        have hi1_le : pv1StrSpan (hs₁ ⟨idx, hlt⟩) ≤ finMaxNat (fun j => pv1StrSpan (hs₁ j)) :=
          le_finMaxNat (fun j => pv1StrSpan (hs₁ j)) ⟨idx, hlt⟩
        have hi2_le : pv1StrSpan (hs₂ ⟨idx, hlt⟩) ≤ finMaxNat (fun j => pv1StrSpan (hs₂ j)) :=
          le_finMaxNat (fun j => pv1StrSpan (hs₂ j)) ⟨idx, hlt⟩
        have hEqZ := hhs ⟨idx, hlt⟩ Z₁ Z₂ (Or.inr (by omega)) (Or.inr (by omega))
        refine v1_cut1L (.s0 (binEqForm Z₁ Z₂ vj))
          (.weaken (fun _ mg => by
              simp only [List.mem_cons] at mg
              rcases mg with rfl | rfl | m2
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              · exact List.Mem.head _
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ m2))))))))
            (fun _ m => m) hEqZ) ?_
        let mid₂' := fun j => if mid₂ j = sB₂ + idx then Z₂ else mid₂ j
        have hmg1 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))
        have hmg2 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))
        have hnext := ih (idx + 1) mid₁' mid₂' (.s0 (binEqForm Z₁ Z₂ vj) :: Γacc) (by omega)
          (fun j => by dsimp only [mid₁']; split <;> [exact Or.inr (by omega); exact hm1 j])
          (fun j => by dsimp only [mid₂']; split <;> [exact Or.inr (by omega); exact hm2 j])
          (fun j hj => by
            obtain ⟨e1, e2⟩ := hge j (by omega); dsimp only [mid₁', mid₂']; rw [e1, e2]
            exact ⟨by simp only [show sB₁ + j.val ≠ sB₁ + idx by omega, ↓reduceIte],
                   by simp only [show sB₂ + j.val ≠ sB₂ + idx by omega, ↓reduceIte]⟩)
          (fun j hj => by
            dsimp only [mid₁', mid₂']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | heq'
            · obtain ⟨g1, g2⟩ := hgt j hlt'
              simp only [show mid₁ j ≠ sB₁ + idx by omega, show mid₂ j ≠ sB₂ + idx by omega, ↓reduceIte]; exact ⟨g1, g2⟩
            · obtain ⟨e1, e2⟩ := hge j (by omega); rw [e1, e2, heq']; simp only [↓reduceIte]
              exact ⟨by omega, by omega⟩)
          (fun j hj => by
            dsimp only [mid₁', mid₂']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | heq'
            · obtain ⟨g1, g2⟩ := hgt j hlt'
              simp only [show mid₁ j ≠ sB₁ + idx by omega, show mid₂ j ≠ sB₂ + idx by omega, ↓reduceIte]
              exact List.mem_cons_of_mem _ (hacc j hlt')
            · obtain ⟨e1, e2⟩ := hge j (by omega); rw [e1, e2, heq']; simp only [↓reduceIte]; exact List.mem_cons_self)
        exact .weaken (fun _ mg => by
            simp only [List.mem_cons, List.mem_append] at mg
            rcases mg with (rfl | rfl | mL) | rfl | mR'
            · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
            · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ mL))))))))
            · exact List.Mem.head _
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ mR')))))))))
          (fun _ m => m) hnext
  have hfin := hrec m 0 (fun j => sB₁ + j.val) (fun j => sB₂ + j.val) [] (Nat.add_zero m)
    (fun j => Or.inl (by omega)) (fun j => Or.inl (by omega)) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
  rwa [List.append_nil] at hfin

/-- Renaming an absent string variable in a `NumTerm` is the identity. -/
theorem renameStrTerm_unused {Y Z : Nat} :
    ∀ t : NumTerm, t.hasStrVar Y = false → renameStrTerm Y Z t = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar] at h; dsimp only [renameStrTerm]
      have hne : X ≠ Y := fun e => by rw [e] at h; simp at h
      simp only [hne, ↓reduceIte]
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [renameStrTerm]; rw [renameStrTerm_unused t₁ h.1, renameStrTerm_unused t₂ h.2]

/-- Applying `ops` to a closed-number `NumTerm` `t` with disjoint strings leaves `t` unchanged. -/
theorem applyOpsTerm_eq_self : ∀ (ops : List SubOp) (t : NumTerm),
    t.maxVar = 0 → (∀ x s, .inl (x, s) ∈ ops → 0 < x) →
    (∀ A B, .inr (A, B) ∈ ops → t.hasStrVar A = false) → applyOpsTerm ops t = t
  | [], _, _, _, _ => rfl
  | .inl (x, s) :: ops, t, hmv, hn, hs => by
      dsimp only [applyOpsTerm]
      rw [applyOpsTerm_eq_self ops t hmv (fun a b m => hn a b (List.mem_cons_of_mem _ m))
        (fun a b m => hs a b (List.mem_cons_of_mem _ m))]
      exact substNum_term_of_maxVar_zero t hmv (hn x s List.mem_cons_self)
  | .inr (A, B) :: ops, t, hmv, hn, hs => by
      dsimp only [applyOpsTerm]
      rw [applyOpsTerm_eq_self ops t hmv (fun a b m => hn a b (List.mem_cons_of_mem _ m))
        (fun a b m => hs a b (List.mem_cons_of_mem _ m))]
      exact renameStrTerm_unused t (hs A B List.mem_cons_self)

private theorem v1_lrnRowCopy_s0 {R0 Z0 sB ZT nB yL : Nat} {tW tRow₀ tRow₁ : NumTerm}
    (htW_mv : tW.maxVar = 0) (htW0 : tW.hasStrVar sB = false) (htWR : tW.hasStrVar R0 = false)
    (htR0 : tRow₀.hasStrVar sB = false) (htRR : tRow₀.hasStrVar R0 = false)
    (hRs : R0 ≠ sB) (hZT : ZT ≠ R0) (hp : 0 < nB)
    (htr : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool) (x : Nat),
      tRow₀.eval (updateEnv (updateEnv ρ nB (ρ yL)) (nB + 3) x) σ =
        tRow₁.eval (updateEnv ρ (nB + 3) x) σ) :
    V1SOProof [.s0 (applyOpsS0 [.inr (R0, Z0), .inr (sB, ZT), .inl (nB, .var yL)]
        (lrnRowCopyForm (nB + 3) R0 sB tW tRow₀))]
      [.s0 (lrnRowCopyForm (nB + 3) Z0 ZT tW tRow₁)] :=
  v1_s0_1 (Γ := [_]) (d := lrnRowCopyForm (nB + 3) Z0 ZT tW tRow₁) fun ρ σ hall => by
    have h := hall _ List.mem_cons_self; rw [sat_applyOpsS0] at h
    dsimp only [evalOps, lrnRowCopyForm] at h ⊢
    have ht_ev : ∀ ρ' : Nat → Nat, tW.eval ρ' (updateEnv (updateEnv σ R0 (σ Z0)) sB
        (updateEnv σ R0 (σ Z0) ZT)) = tW.eval ρ' σ := fun ρ' => by
      rw [eval_updateStr_unused _ _ _ _ tW htW0, eval_updateStr_unused _ _ _ _ tW htWR]
    have htR_ev : ∀ ρ' : Nat → Nat, tRow₀.eval ρ' (updateEnv (updateEnv σ R0 (σ Z0)) sB
        (updateEnv σ R0 (σ Z0) ZT)) = tRow₀.eval ρ' σ := fun ρ' => by
      rw [eval_updateStr_unused _ _ _ _ tRow₀ htR0, eval_updateStr_unused _ _ _ _ tRow₀ htRR]
    have ht_n : tW.eval (updateEnv ρ nB (ρ yL)) σ = tW.eval ρ σ := eval_update_fresh nB _ ρ σ tW (by omega)
    have ht_n2 : ∀ v, tW.eval (updateEnv (updateEnv ρ nB (ρ yL)) (nB + 3) v) σ =
        tW.eval (updateEnv ρ (nB + 3) v) σ := fun v => by
      rw [eval_update_fresh (nB + 3) v _ σ tW (by omega), eval_update_fresh (nB + 3) v _ σ tW (by omega), ht_n]
    dsimp only [NumTerm.eval] at ht_ev htR_ev ht_n ht_n2 htr
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq] at h ⊢
    dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
    intro x hx
    have hstep := h x (by rw [ht_ev, ht_n]; exact hx)
    rw [ht_ev, ht_n2, htR_ev] at hstep
    rw [htr ρ σ x] at hstep
    simp only [updateEnv_same, updateEnv_ne _ _ hRs, updateEnv_ne _ _ hZT] at hstep ⊢
    exact hstep

/-- Extract the row-0 `base` witness `Z0` from the base clause of `lrnTableBodyForm`. -/
theorem v1_lrn_row0_elim {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB yL ZT : Nat)
    {Γ Δ : List SOForm}
    (hp : 0 < nB) (hyL : maxNumVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < yL)
    (hZT : maxStrVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < ZT)
    (hZT_s : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hcont : ∀ Z0 : Nat, sB + pv1StrSpan (.lrn base step0 step1 bound) < Z0 →
      maxStrVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < Z0 →
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      V1SOProof
        (.s0 (.eq (.len Z0) tW) :: .s0 (lrnRowCopyForm (nB + 3) Z0 ZT tW .zero) ::
         pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) :: Γ) Δ) :
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
    V1SOProof
      (applyOps [.inr (sB, ZT), .inl (nB, .var yL)]
        (.exStr (sB + 1) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero))
          (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)))) :: Γ) Δ := by
  intro tW
  dsimp only [pv1StrSpan] at hZT_s hIn hcont
  let evalB := pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)
  have htW_mv : tW.maxVar = 0 := by
    dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have hIn_ne : ∀ r, r < 8 → ∀ i, iv i ≠ sB + r := fun r hr i => by rcases hIn i with h1 | h2 <;> omega
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp [tW, NumTerm.hasStrVar]; rw [hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv (hIn_ne r hr))]; rfl
  have htW_op : applyOpsTerm [.inr (sB, ZT), .inl (nB, .var yL)] tW = tW :=
    applyOpsTerm_eq_self _ tW htW_mv (fun _ _ m => by simp at m; omega)
      (fun _ _ m => by simp at m; rcases m with ⟨rfl, rfl⟩; exact htW_s 0 (by omega))
  rw [applyOps_exStr, htW_op, show filterStrOps (sB + 1) [.inr (sB, ZT), .inl (nB, .var yL)] =
      [.inr (sB, ZT), .inl (nB, .var yL)] by
    dsimp only [filterStrOps]; rw [ite_eq_right fun e => by omega]]
  let flZ := max (sB + (8 + max (pv1StrSpan base) (max (pv1StrSpan bound) (max (pv1StrSpan step0) (pv1StrSpan step1)))))
    (maxStrVarSO evalB)
  refine v1_exStrL_any flZ fun Z0 hZ0 _ => ?_
  have hZ0_fl : sB + (8 + max (pv1StrSpan base) (max (pv1StrSpan bound)
      (max (pv1StrSpan step0) (pv1StrSpan step1)))) < Z0 := by omega
  have hZ0_ev : maxStrVarSO evalB < Z0 := by omega
  change V1SOProof (.s0 (.eq (.len Z0) tW) ::
    applyOps [.inr (sB + 1, Z0), .inr (sB, ZT), .inl (nB, .var yL)]
      (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero)) evalB) :: Γ) Δ
  rw [applyOps_and, applyOps_s0]
  refine v1_wSwapL (.andL ?_)
  have hrc := v1_lrnRowCopy_s0 (R0 := sB + 1) (Z0 := Z0) (sB := sB) (ZT := ZT) (nB := nB) (yL := yL)
    (tW := tW) (tRow₀ := .zero) (tRow₁ := .zero) htW_mv (by simpa using htW_s 0 (by omega)) (htW_s 1 (by omega))
    rfl rfl (by omega) (by omega) hp (fun _ _ _ => rfl)
  have hpeel : V1Iff [] (applyOps [.inr (sB + 1, Z0), .inr (sB, ZT), .inl (nB, .var yL)] evalB)
      (applyOps [.inr (sB + 1, Z0)] evalB) :=
    v1_peel_ops_pv1 base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8) _ _
      (opsNoCapture_of_fresh evalB _
        (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Sum.inl.injEq,
            Prod.mk.injEq] at m
          exact ⟨yL, m.2, hyL⟩)
        (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_false, Sum.inr.injEq,
            Prod.mk.injEq] at m
          rcases m with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hZ0_ev; exact hZT]))
      (opsNoCapture_of_fresh evalB _ (fun _ _ m => by simp at m)
        (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at m
          rw [m.2]; exact hZ0_ev))
      fun _ _ =>
        ⟨fun j : Fin k => by
          dsimp only [evalOps]; rw [updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hIn_ne 0 (by omega) j.succ)],
         by dsimp only [evalOps]; rw [updateEnv_ne _ _ (show sB + 1 ≠ sB by omega)]⟩
  have hren_ev : applyOps [.inr (sB + 1, Z0)] evalB =
      pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) := by
    dsimp only [applyOps, evalB]
    rw [renameFreeStrSO_pv1FuncEval (sB + 1) Z0 base _ (sB + 1) (nB + 6) (sB + 8) (Or.inl (by omega))]
    have hfn : (fun j : Fin k => if iv j.succ = sB + 1 then Z0 else iv j.succ) = (fun j : Fin k => iv j.succ) :=
      funext fun j => by simp only [hIn_ne 1 (by omega) j.succ, ↓reduceIte]
    rw [hfn]; simp only [↓reduceIte]
  rw [hren_ev] at hpeel
  refine v1_cut1L (.s0 (lrnRowCopyForm (nB + 3) Z0 ZT tW .zero)) (v1_wL1 hrc List.mem_cons_self) ?_
  refine v1_cut1L (pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8))
    (v1_wL1 hpeel.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  exact .weaken (fun _ mg => by
      simp only [List.mem_cons] at mg
      rcases mg with rfl | rfl | rfl | m3
      · (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.head _
      · (iterate 5 (apply List.Mem.tail)); exact m3)
    (fun _ m => m) (hcont Z0 hZ0_fl hZ0_ev)

/-- Extract the final row `ZR` from the output clause of `lrnTableBodyForm`. -/
theorem v1_lrn_rowFin_elim {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (ov nB sB yL ZT : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB) (hyL : nB + 3 < yL)
    (hZT_s : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (ho : ov < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ov)
    (hcont : ∀ ZR : Nat,
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      V1SOProof
        (.s0 (.eq (.len ZR) tW) :: .s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)) ::
         .s0 (binEqForm ov ZR (nB + 4)) :: Γ) Δ) :
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
    V1SOProof
      (applyOps [.inr (sB, ZT), .inl (nB, .var yL)]
        (.exStr (sB + 2) tW (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB)))
          (.s0 (binEqForm ov (sB + 2) (nB + 4))))) :: Γ) Δ := by
  intro tW
  dsimp only [pv1StrSpan] at hZT_s hIn ho
  have htW_mv : tW.maxVar = 0 := by
    dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have hIn_ne : ∀ r, r < 8 → ∀ i, iv i ≠ sB + r := fun r hr i => by rcases hIn i with h1 | h2 <;> omega
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp [tW, NumTerm.hasStrVar]; rw [hasStrVar_polyBoundNumTerm _ (hasStrVar_sumInputLens iv (hIn_ne r hr))]; rfl
  have htW_op : applyOpsTerm [.inr (sB, ZT), .inl (nB, .var yL)] tW = tW :=
    applyOpsTerm_eq_self _ tW htW_mv (fun _ _ m => by simp at m; omega)
      (fun _ _ m => by simp at m; rcases m with ⟨rfl, rfl⟩; exact htW_s 0 (by omega))
  rw [applyOps_exStr, htW_op, show filterStrOps (sB + 2) [.inr (sB, ZT), .inl (nB, .var yL)] =
      [.inr (sB, ZT), .inl (nB, .var yL)] by
    dsimp only [filterStrOps]; rw [ite_eq_right fun e => by omega]]
  refine v1_exStrL_any 0 fun ZR _ _ => ?_
  change V1SOProof (.s0 (.eq (.len ZR) tW) ::
    applyOps [.inr (sB + 2, ZR), .inr (sB, ZT), .inl (nB, .var yL)]
      (.and (.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB))) (.s0 (binEqForm ov (sB + 2) (nB + 4)))) :: Γ) Δ
  rw [applyOps_and, applyOps_s0, applyOps_s0]
  refine v1_wSwapL (.andL ?_)
  have hrc := v1_lrnRowCopy_s0 (R0 := sB + 2) (Z0 := ZR) (sB := sB) (ZT := ZT) (nB := nB) (yL := yL)
    (tW := tW) (tRow₀ := .var nB) (tRow₁ := .var yL) htW_mv (by simpa using htW_s 0 (by omega)) (htW_s 2 (by omega))
    rfl rfl (by omega) (by omega) hp fun ρ _ x => by
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (show nB ≠ nB + 3 by omega), updateEnv_same, updateEnv_ne _ _ (show yL ≠ nB + 3 by omega)]
  have hbe : V1SOProof [.s0 (applyOpsS0 [.inr (sB + 2, ZR), .inr (sB, ZT), .inl (nB, .var yL)]
      (binEqForm ov (sB + 2) (nB + 4)))] [.s0 (binEqForm ov ZR (nB + 4))] :=
    v1_s0_1 (Γ := [_]) (d := binEqForm ov ZR (nB + 4)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self; rw [sat_applyOpsS0] at h
      dsimp only [evalOps] at h; rw [sat_binEqForm] at h ⊢
      have ho0 : ov ≠ sB := by rcases ho with h1 | h2 <;> omega
      have ho2 : ov ≠ sB + 2 := by rcases ho with h1 | h2 <;> omega
      rwa [updateEnv_ne _ _ ho0, updateEnv_ne _ _ ho2,
        updateEnv_ne _ _ (show sB + 2 ≠ sB by omega), updateEnv_same] at h
  refine v1_cut1L (.s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL))) (v1_wL1 hrc List.mem_cons_self) ?_
  refine v1_cut1L (.s0 (binEqForm ov ZR (nB + 4)))
    (v1_wL1 hbe (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  exact .weaken (fun _ mg => by
      simp only [List.mem_cons] at mg ⊢; rcases mg with rfl | rfl | rfl | m3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m3))))) (fun _ m => m) (hcont ZR)

private theorem le_maxL {k a b : Nat} (h : k ≤ a) : k ≤ max a b := Nat.le_trans h (Nat.le_max_left a b)
private theorem le_maxR {k a b : Nat} (h : k ≤ b) : k ≤ max a b := Nat.le_trans h (Nat.le_max_right a b)

/-- Variable lower bounds relating `lrnStepBodyForm` and its embedded `PV₁` subgraphs. -/
theorem maxVars_lrnStepBodyForm_ge (X0 T : Nat) (tM tW : NumTerm) (pB p0 p1 : PolyBound)
    (nB sB : Nat) (eB e0 e1 : SOForm) :
    (nB + 4 ≤ maxNumVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1) ∧
     maxNumVarSO eB ≤ maxNumVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1) ∧
     maxNumVarSO e0 ≤ maxNumVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1) ∧
     maxNumVarSO e1 ≤ maxNumVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1)) ∧
    (maxStrVarSO eB ≤ maxStrVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1) ∧
     maxStrVarSO e0 ≤ maxStrVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1) ∧
     maxStrVarSO e1 ≤ maxStrVarSO (lrnStepBodyForm X0 T tM tW pB p0 p1 nB sB eB e0 e1)) := by
  have h : nB + 4 ≤ (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)).maxVar := by
    dsimp only [binMinForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar]; omega
  dsimp only [lrnStepBodyForm, maxNumVarSO, maxStrVarSO]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · (iterate 12 (apply le_maxR)); apply le_maxR; apply le_maxL; (iterate 3 (apply le_maxR)); exact h
  · (iterate 12 (apply le_maxR)); exact le_maxL (Nat.le_refl _)
  · (iterate 12 (apply le_maxR)); apply le_maxR; apply le_maxL; (iterate 2 (apply le_maxR)); exact le_maxL le_rfl
  · (iterate 12 (apply le_maxR)); (iterate 4 (apply le_maxR)); exact le_maxL (Nat.le_refl _)
  · (iterate 14 (apply le_maxR)); exact le_maxL (Nat.le_refl _)
  · (iterate 14 (apply le_maxR)); apply le_maxR; apply le_maxL; (iterate 3 (apply le_maxR)); exact le_maxL le_rfl
  · (iterate 14 (apply le_maxR)); (iterate 5 (apply le_maxR)); exact le_maxL (Nat.le_refl _)

private lemma ne_add_lt8 {s b k : Nat} (hk : k < 8) (hb : s + 8 ≤ b) : b ≠ s + k := by omega
private lemma add_lt_of_sp {s r sp x : Nat} (h1 : 8 + r ≤ sp) (h2 : s + sp < x) : s + 8 + r ≤ x := by omega
private lemma lt_add8 {i s : Nat} (h : i < s) : i < s + 8 := by omega
private lemma add_le_of_sp {s r sp i : Nat} (h1 : 8 + r ≤ sp) (h2 : s + sp ≤ i) : s + 8 + r ≤ i := by omega
private lemma sp8_lrn {b0 b1 b2 b3 : Nat} : 8 + 0 ≤ 8 + max b0 (max b1 (max b2 b3)) := by omega
private lemma spb_lrn {b0 b1 b2 b3 : Nat} : 8 + b1 ≤ 8 + max b0 (max b1 (max b2 b3)) := by omega
private lemma sps_lrn (b : Bool) {b0 b1 b2 b3 : Nat} :
    8 + (if b then b3 else b2) ≤ 8 + max b0 (max b1 (max b2 b3)) := by
  cases b
  · exact Nat.add_le_add_left (le_maxR (le_maxR (le_maxL le_rfl))) 8
  · exact Nat.add_le_add_left (le_maxR (le_maxR (le_maxR le_rfl))) 8
private lemma sB_add8_le_lrn (sB a b c d : Nat) : sB + 8 ≤ sB + (8 + max a (max b (max c d))) := by omega

private lemma lrn_in_shift1 {k : Nat} {g : PV1Func false (k + 1)} {in_ : Fin (k + 1) → Nat}
    {sB sp Z : Nat} (hsp : 8 + pv1StrSpan g ≤ sp)
    (hIn : ∀ i, in_ i < sB ∨ sB + sp ≤ in_ i) (hZ : sB + sp < Z) (i : Fin (k + 1)) :
    Fin.cases Z (fun j => in_ j.succ) i < sB + 8 ∨
      sB + 8 + pv1StrSpan g ≤ Fin.cases Z (fun j => in_ j.succ) i := by
  cases i using Fin.cases with
  | zero => simp only [Fin.cases_zero]; exact Or.inr (add_lt_of_sp hsp hZ)
  | succ j => simp only [Fin.cases_succ]; rcases hIn j.succ with h | h
              · exact Or.inl (lt_add8 h)
              · exact Or.inr (add_le_of_sp hsp h)

private lemma lrn_in_shift2 {k : Nat} {g : PV1Func false (k + 2)} {in_ : Fin (k + 1) → Nat}
    {sB sp Z1 Z2 : Nat} (hsp : 8 + pv1StrSpan g ≤ sp)
    (hIn : ∀ i, in_ i < sB ∨ sB + sp ≤ in_ i) (h1 : sB + sp < Z1) (h2 : sB + sp < Z2) (i : Fin (k + 2)) :
    Fin.cases Z1 (Fin.cases Z2 fun j => in_ j.succ) i < sB + 8 ∨
      sB + 8 + pv1StrSpan g ≤ Fin.cases Z1 (Fin.cases Z2 fun j => in_ j.succ) i := by
  cases i using Fin.cases with
  | zero => simp only [Fin.cases_zero]; exact Or.inr (add_lt_of_sp hsp h1)
  | succ i' => cases i' using Fin.cases with
    | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact Or.inr (add_lt_of_sp hsp h2)
    | succ j => simp only [Fin.cases_succ]; rcases hIn j.succ with h | h
                · exact Or.inl (lt_add8 h)
                · exact Or.inr (add_le_of_sp hsp h)

private lemma applyOpsTerm_cons_inl {x : Nat} {s t : NumTerm} {ops : List SubOp}
    (ht : t.maxVar = 0) (hx : 0 < x) (ih : applyOpsTerm ops t = t) :
    applyOpsTerm (.inl (x, s) :: ops) t = t := by
  dsimp only [applyOpsTerm]; rw [ih]; exact substNum_term_of_maxVar_zero t ht hx

private lemma applyOpsTerm_cons_inr {Y Z : Nat} {t : NumTerm} {ops : List SubOp}
    (ht : t.hasStrVar Y = false) (ih : applyOpsTerm ops t = t) :
    applyOpsTerm (.inr (Y, Z) :: ops) t = t := by
  dsimp only [applyOpsTerm]; rw [ih]; exact renameStrTerm_unused t ht

private lemma filterStrOps_cons_inl {Y : Nat} (p : Nat × NumTerm) (ops : List SubOp) :
    filterStrOps Y (.inl p :: ops) = .inl p :: filterStrOps Y ops := rfl

private lemma filterStrOps_cons_inr_ne {Y A B : Nat} {ops : List SubOp} (h : Y ≠ A) :
    filterStrOps Y (.inr (A, B) :: ops) = .inr (A, B) :: filterStrOps Y ops := by
  dsimp only [filterStrOps]; exact ite_eq_right fun e => absurd e h

private lemma filterNumOps_cons_inl_ne {z x : Nat} {s : NumTerm} {ops : List SubOp} (h : z ≠ x) :
    filterNumOps z (.inl (x, s) :: ops) = .inl (x, s) :: filterNumOps z ops := by
  dsimp only [filterNumOps]; exact ite_eq_right fun e => absurd e h

private lemma filterNumOps_cons_inr {z : Nat} (p : Nat × Nat) (ops : List SubOp) :
    filterNumOps z (.inr p :: ops) = .inr p :: filterNumOps z ops := rfl

private def lrnStepRawS0 (b : Bool) (nB sB yL ys yd ZT ZC ZP ZN ZB ZS X0 : Nat) (tW : NumTerm) :
    List SigmaB0Form :=
  let ops2 : List SubOp := [.inl (nB + 2, .var yd), .inl (nB + 1, .var ys), .inr (sB, ZT), .inl (nB, .var yL)]
  let ops3 := .inr (sB + 3, ZC) :: ops2
  let ops4 := .inr (sB + 4, ZP) :: ops3
  let ops5 := .inr (sB + 5, ZN) :: ops4
  let ops6 := .inr (sB + 6, ZB) :: ops5
  let ops7 := .inr (sB + 7, ZS) :: ops6
  let bitF : SigmaB0Form := if b then .mem (.var (nB + 2)) X0 else .neg (.mem (.var (nB + 2)) X0)
  [applyOpsS0 ops7 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)),
   applyOpsS0 ops6 bitF,
   applyOpsS0 ops5 (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one)),
   .eq (.len ZN) tW,
   applyOpsS0 ops4 (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1))),
   .eq (.len ZP) tW,
   applyOpsS0 ops3 (.bAll (nB + 3) (.len X0)
     (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) X0))),
   .eq (.len ZC) (.len X0),
   applyOpsS0 ops2 (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))]

private theorem v1_lrn_step_hsem (b : Bool) (nB sB yL ys yd ZT ZC ZP ZN ZB ZS X0 : Nat) (tW : NumTerm)
    (hp : 0 < nB) (hyL : nB + 4 < yL) (hys : nB + 4 < ys) (_hyd : nB + 4 < yd)
    (hZT8 : sB + 8 ≤ ZT) (hC8 : sB + 8 ≤ ZC) (hP8 : sB + 8 ≤ ZP)
    (hN8 : sB + 8 ≤ ZN) (hB8 : sB + 8 ≤ ZB) (hS8 : sB + 8 ≤ ZS)
    (hX0 : ∀ r, r < 8 → X0 ≠ sB + r) (htW_mv : tW.maxVar = 0)
    (htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false) (ρ : Nat → Nat) (σ : Nat → List Bool)
    (hall : ∀ g ∈ lrnStepRawS0 b nB sB yL ys yd ZT ZC ZP ZN ZB ZS X0 tW, satSigmaB0 ρ σ g = true) :
    ρ yd + ρ ys + 1 = ρ yL ∧
    binWordToNat (σ ZC) = binWordToNat (σ X0) / 2 ^ ρ yd ∧
    binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys)) ∧
    binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys + 1)) ∧
    (binWordToNat (σ X0)).testBit (ρ yd) = b ∧
    binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB)) := by
  dsimp only [lrnStepRawS0] at hall
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hall
  rw [sat_applyOpsS0] at h0 h1 h2 h4 h6 h8
  dsimp only [evalOps] at h0 h1 h2 h4 h6 h8
  have hnd (k) (hk : k < 8) : ZS ≠ sB + k ∧ ZB ≠ sB + k ∧ ZN ≠ sB + k ∧ ZP ≠ sB + k ∧
      ZC ≠ sB + k ∧ ZT ≠ sB + k :=
    ⟨ne_add_lt8 hk hS8, ne_add_lt8 hk hB8, ne_add_lt8 hk hN8,
     ne_add_lt8 hk hP8, ne_add_lt8 hk hC8, ne_add_lt8 hk hZT8⟩
  have hmin : binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB)) := by
    rw [sat_binMinForm', decide_eq_true_eq] at h0
    simpa only [updateEnv_same, updateEnv_ne _ _ (show sB + 5 ≠ sB by omega),
      updateEnv_ne _ _ (show sB + 5 ≠ sB + 3 by omega), updateEnv_ne _ _ (show sB + 5 ≠ sB + 4 by omega),
      updateEnv_ne _ _ (hnd 6 (by omega)).2.2.1, updateEnv_ne _ _ (hnd 7 (by omega)).2.2.1,
      updateEnv_ne _ _ (show sB + 7 ≠ sB by omega), updateEnv_ne _ _ (show sB + 7 ≠ sB + 3 by omega),
      updateEnv_ne _ _ (show sB + 7 ≠ sB + 4 by omega), updateEnv_ne _ _ (show sB + 7 ≠ sB + 5 by omega),
      updateEnv_ne _ _ (show sB + 7 ≠ sB + 6 by omega), updateEnv_ne _ _ (show sB + 6 ≠ sB by omega),
      updateEnv_ne _ _ (show sB + 6 ≠ sB + 3 by omega), updateEnv_ne _ _ (show sB + 6 ≠ sB + 4 by omega),
      updateEnv_ne _ _ (show sB + 6 ≠ sB + 5 by omega), updateEnv_ne _ _ (hnd 7 (by omega)).2.1] using h0
  have hbit : (binWordToNat (σ X0)).testBit (ρ yd) = b := by
    rw [testBit_binWordToNat]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h1
    · rw [Bool.not_eq_true'] at h1
      simpa only [updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hX0 0 (by omega)),
        updateEnv_ne _ _ (hX0 3 (by omega)), updateEnv_ne _ _ (hX0 4 (by omega)),
        updateEnv_ne _ _ (hX0 5 (by omega)), updateEnv_ne _ _ (hX0 6 (by omega)),
        updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1),
        updateEnv_same] using h1
    · simpa only [updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hX0 0 (by omega)),
        updateEnv_ne _ _ (hX0 3 (by omega)), updateEnv_ne _ _ (hX0 4 (by omega)),
        updateEnv_ne _ _ (hX0 5 (by omega)), updateEnv_ne _ _ (hX0 6 (by omega)),
        updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1),
        updateEnv_same] using h1
  have hsum_d : ρ yd + ρ ys + 1 = ρ yL := by
    dsimp only [satSigmaB0] at h8; rw [decide_eq_true_eq] at h8
    dsimp only [NumTerm.eval, NumTerm.evalLen] at h8
    simpa only [updateEnv_same, updateEnv_ne _ _ (by omega : nB + 2 ≠ nB),
      updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1), updateEnv_ne _ _ (by omega : nB + 1 ≠ nB),
      updateEnv_ne _ _ (by omega : ys ≠ nB + 2), updateEnv_ne _ _ (by omega : yL ≠ nB + 1),
      updateEnv_ne _ _ (by omega : yL ≠ nB + 2)] using h8
  have hZClen : (σ ZC).length = (σ X0).length := by
    dsimp only [satSigmaB0] at h7; simp only [decide_eq_true_eq] at h7; exact h7
  have hZC_val : binWordToNat (σ ZC) = binWordToNat (σ X0) / 2 ^ ρ yd := by
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hX0 0 (by omega)),
      updateEnv_ne _ _ (hX0 3 (by omega)), updateEnv_ne _ _ (show sB + 3 ≠ sB by omega),
      updateEnv_same, updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 3),
      updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1)] at h6
    have hw : σ ZC = padBinWord (σ X0).length (binWordToNat (σ X0) / 2 ^ ρ yd) := by
      rw [← tab_lookup_self (σ ZC), hZClen]; refine tab_congr _ _ _ fun j hj => (h6 j hj).trans ?_
      rw [testBit_div_two_pow, testBit_binWordToNat]
    rw [hw, binWordToNat_padBinWord (Nat.le_trans (bitLen_mono (Nat.div_le_self _ _)) (bitLen_binWordToNat_le _))]
  have hZPlen : (σ ZP).length = tW.eval ρ σ := by dsimp only [satSigmaB0] at h5; rw [decide_eq_true_eq] at h5; exact h5
  have hZNlen : (σ ZN).length = tW.eval ρ σ := by dsimp only [satSigmaB0] at h3; rw [decide_eq_true_eq] at h3; exact h3
  have htW_u4 : ∀ (v2 v1 v0 : Nat) (w4 w3 w0 : List Bool),
      tW.eval (updateEnv (updateEnv (updateEnv ρ (nB + 2) v2) (nB + 1) v1) nB v0)
        (updateEnv (updateEnv (updateEnv σ (sB + 4) w4) (sB + 3) w3) sB w0) = tW.eval ρ σ := by
    intro v2 v1 v0 w4 w3 w0
    rw [eval_updateStr_unused _ _ _ _ tW (by simpa only [Nat.add_zero] using htW_s 0 (by omega)),
      eval_updateStr_unused _ _ _ _ tW (htW_s 3 (by omega)),
      eval_updateStr_unused _ _ _ _ tW (htW_s 4 (by omega)),
      eval_update_fresh nB _ _ _ tW (by rw [htW_mv]; exact hp),
      eval_update_fresh (nB + 1) _ _ _ tW (by rw [htW_mv]; omega),
      eval_update_fresh (nB + 2) _ _ _ tW (by rw [htW_mv]; omega)]
  have hZP_val : binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys)) := by
    have h1' := binWordToNat_eq_extractRow_of_rowCopy (W := tW.eval ρ σ) (htW_u4 _ _ _ _ _ _)
      (by simpa only [updateEnv_ne _ _ (show sB + 4 ≠ sB by omega),
        updateEnv_ne _ _ (show sB + 4 ≠ sB + 3 by omega), updateEnv_same] using hZPlen)
      (by rw [htW_mv]; omega) (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega)) h4
    simpa only [updateEnv_ne _ _ (show sB + 4 ≠ sB by omega), updateEnv_ne _ _ (show sB + 4 ≠ sB + 3 by omega),
      updateEnv_same, updateEnv_ne _ _ (hnd 3 (by omega)).2.2.2.2.2, updateEnv_ne _ _ (hnd 4 (by omega)).2.2.2.2.2,
      NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by omega : nB + 1 ≠ nB),
      updateEnv_ne _ _ (by omega : ys ≠ nB + 2)] using h1'
  have hZN_val : binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys + 1)) := by
    have htW_u5 : ∀ (v2 v1 v0 : Nat) (w5 w4 w3 w0 : List Bool),
        tW.eval (updateEnv (updateEnv (updateEnv ρ (nB + 2) v2) (nB + 1) v1) nB v0)
          (updateEnv (updateEnv (updateEnv (updateEnv σ (sB + 5) w5) (sB + 4) w4)
            (sB + 3) w3) sB w0) = tW.eval ρ σ := by
      intro v2 v1 v0 w5 w4 w3 w0
      rw [eval_updateStr_unused _ _ _ _ tW (by simpa only [Nat.add_zero] using htW_s 0 (by omega)),
        eval_updateStr_unused _ _ _ _ tW (htW_s 3 (by omega)),
        eval_updateStr_unused _ _ _ _ tW (htW_s 4 (by omega)),
        eval_updateStr_unused _ _ _ _ tW (htW_s 5 (by omega)),
        eval_update_fresh nB _ _ _ tW (by rw [htW_mv]; exact hp),
        eval_update_fresh (nB + 1) _ _ _ tW (by rw [htW_mv]; omega),
        eval_update_fresh (nB + 2) _ _ _ tW (by rw [htW_mv]; omega)]
    have h1' := binWordToNat_eq_extractRow_of_rowCopy (W := tW.eval ρ σ) (htW_u5 _ _ _ _ _ _ _)
      (by simpa only [updateEnv_ne _ _ (show sB + 5 ≠ sB by omega),
        updateEnv_ne _ _ (show sB + 5 ≠ sB + 3 by omega),
        updateEnv_ne _ _ (show sB + 5 ≠ sB + 4 by omega), updateEnv_same] using hZNlen)
      (by rw [htW_mv]; omega) (by simp [hasNumVarTerm]) h2
    simpa only [updateEnv_ne _ _ (show sB + 5 ≠ sB by omega), updateEnv_ne _ _ (show sB + 5 ≠ sB + 3 by omega),
      updateEnv_ne _ _ (show sB + 5 ≠ sB + 4 by omega), updateEnv_same,
      updateEnv_ne _ _ (hnd 3 (by omega)).2.2.2.2.2, updateEnv_ne _ _ (hnd 4 (by omega)).2.2.2.2.2,
      updateEnv_ne _ _ (hnd 5 (by omega)).2.2.2.2.2, NumTerm.eval, NumTerm.evalLen,
      updateEnv_ne _ _ (by omega : nB + 1 ≠ nB), updateEnv_ne _ _ (by omega : ys ≠ nB + 2)] using h1'
  exact ⟨hsum_d, hZC_val, hZP_val, hZN_val, hbit, hmin⟩

private theorem v1_lrn_step_branch {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB yL ys yd ZT ZC ZP ZN ZB : Nat)
    {Γ Δ : List SOForm} (b : Bool) (hp : 0 < nB) (hZT_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hZC : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZC)
    (hZP : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZP)
    (hZN : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZN)
    (hZB : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZB)
    (hIn_ne : ∀ r, r < 8 → ∀ i, iv i ≠ sB + r) (hyd : nB + 4 < yd) (hys : nB + 4 < ys) (hyL : nB + 4 < yL)
    (hmaxN_st :
      let ev := pv1FuncEval (if b then step1 else step0)
        (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j : Fin k => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)
      maxNumVarSO ev < yL ∧ maxNumVarSO ev < ys ∧ maxNumVarSO ev < yd)
    (hmaxS_st :
      let ev := pv1FuncEval (if b then step1 else step0)
        (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j : Fin k => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)
      maxStrVarSO ev < ZT ∧ maxStrVarSO ev < ZC ∧ maxStrVarSO ev < ZP ∧
        maxStrVarSO ev < ZN ∧ maxStrVarSO ev < ZB)
    (htM_mv : (sumInputLens iv).maxVar = 0)
    (htW_mv :
      (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one).maxVar = 0)
    (htM_s : ∀ r, r < 8 → (sumInputLens iv).hasStrVar (sB + r) = false)
    (htW_s : ∀ r, r < 8 →
      (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
        (sumInputLens iv)) .one).hasStrVar (sB + r) =
        false)
    (hpeelB : V1Iff []
      (applyOps [.inr (sB + 6, ZB), .inr (sB + 5, ZN), .inr (sB + 4, ZP), .inr (sB + 3, ZC),
          .inl (nB + 2, .var yd), .inl (nB + 1, .var ys), .inr (sB, ZT), .inl (nB, .var yL)]
        (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8)))
      (pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8)))
    (hcont : ∀ (ZS : Nat) (rawS0 : List SigmaB0Form),
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      let span := pv1StrSpan (.lrn base step0 step1 bound)
      sB + span < ZS →
      (∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ g ∈ rawS0, satSigmaB0 ρ σ g = true) →
        ρ yd + ρ ys + 1 = ρ yL ∧
        binWordToNat (σ ZC) = binWordToNat (σ (iv 0)) / 2 ^ ρ yd ∧
        binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys)) ∧
        binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys + 1)) ∧
        (binWordToNat (σ (iv 0))).testBit (ρ yd) = b ∧
        binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB))) →
      V1SOProof
        (rawS0.map .s0 ++
         pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8) ::
         pv1FuncEval (if b then step1 else step0) (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6)
           (sB + 8) ::
         Γ) Δ) :
    let tM := sumInputLens iv
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
    let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
    let ops2 : List SubOp := [.inl (nB + 2, .var yd), .inl (nB + 1, .var ys), .inr (sB, ZT), .inl (nB, .var yL)]
    let ops3 := .inr (sB + 3, ZC) :: ops2
    let ops4 := .inr (sB + 4, ZP) :: ops3
    let ops5 := .inr (sB + 5, ZN) :: ops4
    let ops6 := .inr (sB + 6, ZB) :: ops5
    let st := if b then step1 else step0
    let evalBnd := pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8)
    let evalSt := pv1FuncEval st (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)
    let bitF : SigmaB0Form := if b then .mem (.var (nB + 2)) (iv 0) else .neg (.mem (.var (nB + 2)) (iv 0))
    let tStW := polyBoundNumTerm (lenPoly st) (.add (.add tM tW) .one)
    V1SOProof (applyOps ops6 (.and (.s0 bitF)
        (.exStr (sB + 7) tStW (.and evalSt (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)))))) ::
      applyOps ops6 evalBnd :: .s0 (.eq (.len ZB) tBndW) ::
      .s0 (applyOpsS0 ops5 (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one))) ::
      .s0 (.eq (.len ZN) tW) ::
      .s0 (applyOpsS0 ops4 (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1)))) ::
      .s0 (.eq (.len ZP) tW) ::
      .s0 (applyOpsS0 ops3 (.bAll (nB + 3) (.len (iv 0))
        (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) (iv 0))))) ::
      .s0 (.eq (.len ZC) (.len (iv 0))) ::
      .s0 (applyOpsS0 ops2 (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB))) ::
      .s0 (.lt (.var yd) (.len (iv 0))) :: .s0 (.lt (.var ys) (.var yL)) :: Γ) Δ := by
  intro tM tW tBndW ops2 ops3 ops4 ops5 ops6 st evalBnd evalSt_raw bitF tStW
  let evalSt := pv1FuncEval st (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ))
    (sB + 7) (nB + 6) (sB + 8)
  have hmaxN : maxNumVarSO evalSt < yL ∧ maxNumVarSO evalSt < ys ∧ maxNumVarSO evalSt < yd := hmaxN_st
  have hmaxS : maxStrVarSO evalSt < ZT ∧ maxStrVarSO evalSt < ZC ∧ maxStrVarSO evalSt < ZP ∧
      maxStrVarSO evalSt < ZN ∧ maxStrVarSO evalSt < ZB := hmaxS_st
  rw [applyOps_and, applyOps_s0]; refine .andL (v1_wSwapL ?_)
  have htS_mv : tStW.maxVar = 0 :=
    maxVar_polyBoundNumTerm _ _ (by dsimp [NumTerm.maxVar]; rw [htM_mv, htW_mv]; rfl)
  have htS_s : ∀ r, r < 8 → tStW.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVar_polyBoundNumTerm _ (by dsimp [NumTerm.hasStrVar]; rw [htM_s r hr, htW_s r hr]; rfl)
  have htS1 : applyOpsTerm [.inl (nB + 1, .var ys), .inr (sB, ZT), .inl (nB, .var yL)] tStW = tStW :=
    applyOpsTerm_cons_inl htS_mv (by omega)
      (applyOpsTerm_cons_inr (htS_s 0 (by omega)) (applyOpsTerm_cons_inl htS_mv hp rfl))
  have htS6 : applyOpsTerm ops6 tStW = tStW :=
    applyOpsTerm_cons_inr (htS_s 6 (by omega)) (applyOpsTerm_cons_inr (htS_s 5 (by omega))
      (applyOpsTerm_cons_inr (htS_s 4 (by omega)) (applyOpsTerm_cons_inr (htS_s 3 (by omega))
        (applyOpsTerm_cons_inl htS_mv (by omega) htS1))))
  have hf_s7 : filterStrOps (sB + 7) ops6 = ops6 := by
    dsimp only [ops6, ops5, ops4, ops3, ops2]
    rw [filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inr_ne (by omega),
      filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inr_ne (by omega),
      filterStrOps_cons_inl, filterStrOps_cons_inl, filterStrOps_cons_inr_ne (by omega)]; rfl
  rw [applyOps_exStr, htS6, hf_s7]
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  refine v1_exStrL_any (max (sB + span) (maxStrVarSO evalSt)) fun ZS hZS hZS_ev => ?_
  have hZS_max : maxStrVarSO evalSt < ZS := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZS
  let ops7 : List SubOp := .inr (sB + 7, ZS) :: ops6
  change V1SOProof (_ :: applyOps ops7 (.and evalSt (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)))) :: _) Δ
  rw [applyOps_and, applyOps_s0]; refine v1_wSwapL (.andL ?_)
  have hpeelS : V1Iff [] (applyOps ops7 evalSt)
      (pv1FuncEval st (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8)) := by
    have h1 := v1_peel_ops_pv1 st (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ))
      (sB + 7) (nB + 6) (sB + 8) ops7 [.inr (sB + 7, ZS), .inr (sB + 4, ZP), .inr (sB + 3, ZC)]
      (opsNoCapture_of_fresh evalSt ops7
        (fun _ _ m => by
          simp only [ops7, ops6, ops5, ops4, ops3, ops2, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨yd, rfl, hmaxN.2.2⟩
          · exact ⟨ys, rfl, hmaxN.2.1⟩
          · exact ⟨yL, rfl, hmaxN.1⟩)
        (fun _ _ m => by
          simp only [ops7, ops6, ops5, ops4, ops3, ops2, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hZS_max
          · exact hmaxS.2.2.2.2
          · exact hmaxS.2.2.2.1
          · exact hmaxS.2.2.1
          · exact hmaxS.2.1
          · exact hmaxS.1))
      (opsNoCapture_of_fresh evalSt [.inr (sB + 7, ZS), .inr (sB + 4, ZP), .inr (sB + 3, ZC)]
        (fun _ _ m => by simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at m)
        (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hZS_max
          · exact hmaxS.2.2.1
          · exact hmaxS.2.1))
      fun ρ σ => by
        dsimp only [evalOps, ops7, ops6, ops5, ops4, ops3, ops2]
        have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
        have hnd (k) (hk : k < 8) : ZS ≠ sB + k ∧ ZB ≠ sB + k ∧ ZN ≠ sB + k ∧ ZP ≠ sB + k ∧
            ZC ≠ sB + k ∧ ZT ≠ sB + k :=
          ⟨ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega),
           ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega)⟩
        constructor
        · intro i; cases i using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, updateEnv_ne _ _ (show sB + 3 ≠ sB by omega), updateEnv_same,
                updateEnv_ne _ _ (hnd 4 (by omega)).2.2.2.2.1, updateEnv_ne _ _ (hnd 5 (by omega)).2.2.2.2.1,
                updateEnv_ne _ _ (hnd 6 (by omega)).2.2.2.2.1, updateEnv_ne _ _ (hnd 7 (by omega)).2.2.2.2.1]
          | succ i' => cases i' using Fin.cases with
            | zero =>
                simp only [Fin.cases_succ, Fin.cases_zero, updateEnv_ne _ _ (show sB + 4 ≠ sB by omega),
                  updateEnv_ne _ _ (show sB + 4 ≠ sB + 3 by omega), updateEnv_same,
                  updateEnv_ne _ _ (hnd 5 (by omega)).2.2.2.1, updateEnv_ne _ _ (hnd 6 (by omega)).2.2.2.1,
                  updateEnv_ne _ _ (hnd 7 (by omega)).2.2.2.1]
            | succ j =>
                simp only [Fin.cases_succ]
                rw [updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hIn_ne 0 (by omega) j.succ),
                  updateEnv_ne _ _ (hIn_ne 3 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 4 (by omega) j.succ),
                  updateEnv_ne _ _ (hIn_ne 5 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 6 (by omega) j.succ),
                  updateEnv_ne _ _ (hIn_ne 7 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 3 (by omega) j.succ),
                  updateEnv_ne _ _ (hIn_ne 4 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 7 (by omega) j.succ)]
        · simp only [updateEnv_ne _ _ (show sB + 7 ≠ sB by omega), updateEnv_ne _ _ (show sB + 7 ≠ sB + 3 by omega),
            updateEnv_ne _ _ (show sB + 7 ≠ sB + 4 by omega), updateEnv_ne _ _ (show sB + 7 ≠ sB + 5 by omega),
            updateEnv_ne _ _ (show sB + 7 ≠ sB + 6 by omega), updateEnv_same]
    have hren : applyOps [.inr (sB + 7, ZS), .inr (sB + 4, ZP), .inr (sB + 3, ZC)] evalSt =
        pv1FuncEval st (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8) := by
      dsimp only [applyOps, evalSt]
      rw [renameFreeStrSO_pv1FuncEval (sB + 3) ZC st _ (sB + 7) (nB + 6) (sB + 8) (Or.inl (by omega)),
        renameFreeStrSO_pv1FuncEval (sB + 4) ZP st _ _ (nB + 6) (sB + 8) (Or.inl (by omega)),
        renameFreeStrSO_pv1FuncEval (sB + 7) ZS st _ _ (nB + 6) (sB + 8) (Or.inl (by omega))]
      let g : Fin (k + 2) → Nat := Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)
      have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
      have hfc : (fun i => if (if (if g i = sB + 3 then ZC else g i) = sB + 4 then ZP
          else if g i = sB + 3 then ZC else g i) = sB + 7 then ZS
          else if (if g i = sB + 3 then ZC else g i) = sB + 4 then ZP
          else if g i = sB + 3 then ZC else g i) = Fin.cases ZC (Fin.cases ZP fun j => iv j.succ) :=
        funext fun i => by
          cases i using Fin.cases with
          | zero => simp only [g, Fin.cases_zero, ↓reduceIte, show ZC ≠ sB + 4 by omega, show ZC ≠ sB + 7 by omega]
          | succ i' => cases i' using Fin.cases with
            | zero => simp only [g, Fin.cases_succ, Fin.cases_zero, show sB + 4 ≠ sB + 3 by omega, ↓reduceIte,
                show ZP ≠ sB + 7 by omega]
            | succ j => simp only [g, Fin.cases_succ, hIn_ne 3 (by omega) j.succ, hIn_ne 4 (by omega) j.succ,
                hIn_ne 7 (by omega) j.succ, ↓reduceIte]
      rw [hfc]
      simp only [show sB + 7 ≠ sB + 3 by omega, ↓reduceIte, show sB + 7 ≠ sB + 4 by omega]
    rwa [hren] at h1
  let rawS0 := lrnStepRawS0 b nB sB yL ys yd ZT ZC ZP ZN ZB ZS (iv 0) tW
  have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
  have hsem := v1_lrn_step_hsem b nB sB yL ys yd ZT ZC ZP ZN ZB ZS (iv 0) tW hp hyL hys hyd
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun r hr => hIn_ne r hr 0) htW_mv htW_s
  refine v1_cut1L (pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8))
    (v1_wL1 hpeelB.1 (by (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _)) ?_
  refine v1_cut1L (pv1FuncEval st (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8))
    (v1_wL1 hpeelS.1 (List.Mem.tail _ (List.Mem.head _))) ?_
  exact .weaken (fun _ mg => by
      dsimp only [rawS0, lrnStepRawS0, List.map] at mg
      rcases List.mem_append.mp mg with mL | mR
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mL
        rcases mL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 8 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 9 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 10 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 11 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 12 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 13 (apply List.Mem.tail)); exact List.Mem.head _
        · (iterate 14 (apply List.Mem.tail)); exact List.Mem.head _
      · rcases List.mem_cons.mp mR with rfl | m1
        · exact List.Mem.tail _ (List.Mem.head _)
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.head _
          · (iterate 17 (apply List.Mem.tail)); exact m2) (fun _ m => m)
    (hcont ZS rawS0 (by omega) hsem)

/-- Instantiate `lrnStepBodyForm` at row `ys < yL` and unpack fresh witnesses for `bound` and `step_b`. -/
theorem v1_lrn_step_elim {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB yL ys ZT : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hyL_n : maxNumVarSO (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
      (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
      (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
      (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))) < yL)
    (hys_n : maxNumVarSO (applyOps [.inr (sB, ZT), .inl (nB, .var yL)]
      (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
        (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
        (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
        (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
        (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6)
          (sB + 8)))) < ys)
    (hZT_s : maxStrVarSO (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
      (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
      (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
      (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))) < ZT)
    (hZT_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hcont : ∀ (b : Bool) (yd ZC ZP ZN ZB ZS : Nat) (rawS0 : List SigmaB0Form),
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      let span := pv1StrSpan (.lrn base step0 step1 bound)
      sB + span < ZC → sB + span < ZP → sB + span < ZN → sB + span < ZB → sB + span < ZS →
      (∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ g ∈ rawS0, satSigmaB0 ρ σ g = true) →
        ρ yd + ρ ys + 1 = ρ yL ∧
        binWordToNat (σ ZC) = binWordToNat (σ (iv 0)) / 2 ^ ρ yd ∧
        binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys)) ∧
        binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ ys + 1)) ∧
        (binWordToNat (σ (iv 0))).testBit (ρ yd) = b ∧
        binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB))) →
      V1SOProof
        (rawS0.map .s0 ++
         pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8) ::
         pv1FuncEval (if b then step1 else step0) (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6)
           (sB + 8) ::
         Γ) Δ) :
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
    V1SOProof
      (applyOps [.inr (sB, ZT), .inl (nB, .var yL)]
        (lrnStepBodyForm (iv 0) sB (sumInputLens iv) tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
          (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
          (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
          (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6)
            (sB + 8))) ::
       .s0 (.lt (.var ys) (.var yL)) :: Γ) Δ := by
  intro tW
  let tM := sumInputLens iv
  let evalBnd := pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8)
  let evalSt0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6)
    (sB + 8)
  let evalSt1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6)
    (sB + 8)
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  have hsp8_sB : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
  have hIn_ne : ∀ r, r < 8 → ∀ i, iv i ≠ sB + r := fun r hr i => by rcases hIn i with h1 | h2 <;> omega
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htW_mv : tW.maxVar = 0 := by dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ htM_mv]; rfl
  have htM_s : ∀ r, r < 8 → tM.hasStrVar (sB + r) = false := fun r hr => hasStrVar_sumInputLens iv (hIn_ne r hr)
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp [tW, NumTerm.hasStrVar]; rw [hasStrVar_polyBoundNumTerm _ (htM_s r hr)]; rfl
  have hlenX_s : ∀ r, r < 8 → (NumTerm.len (iv 0)).hasStrVar (sB + r) = false := fun r hr => by
    dsimp [NumTerm.hasStrVar]; exact decide_eq_false (hIn_ne r hr 0)
  have hge_lrn := maxVars_lrnStepBodyForm_ge (iv 0) sB tM tW (lenPoly bound) (lenPoly step0)
    (lenPoly step1) nB sB evalBnd evalSt0 evalSt1
  have hnb_le : nB + 4 < yL ∧ maxNumVarSO evalBnd < yL ∧ maxNumVarSO evalSt0 < yL ∧ maxNumVarSO evalSt1 < yL :=
    ⟨Nat.lt_of_le_of_lt hge_lrn.1.1 hyL_n, Nat.lt_of_le_of_lt hge_lrn.1.2.1 hyL_n,
     Nat.lt_of_le_of_lt hge_lrn.1.2.2.1 hyL_n, Nat.lt_of_le_of_lt hge_lrn.1.2.2.2 hyL_n⟩
  have hZT_le : maxStrVarSO evalBnd < ZT ∧ maxStrVarSO evalSt0 < ZT ∧ maxStrVarSO evalSt1 < ZT :=
    ⟨Nat.lt_of_le_of_lt hge_lrn.2.1 hZT_s, Nat.lt_of_le_of_lt hge_lrn.2.2.1 hZT_s,
     Nat.lt_of_le_of_lt hge_lrn.2.2.2 hZT_s⟩
  clear hyL_n hZT_s hge_lrn
  have hys_sub : nB + 4 < ys ∧ maxNumVarSO evalBnd < ys ∧ maxNumVarSO evalSt0 < ys ∧ maxNumVarSO evalSt1 < ys := by
    have hyL_lt_ys : yL < ys := by
      dsimp only [lrnStepBodyForm] at hys_n; rw [applyOps_bAll] at hys_n
      dsimp only [applyOpsTerm, NumTerm.substNum, renameStrTerm, maxNumVarSO, NumTerm.maxVar] at hys_n
      simp only [↓reduceIte, renameStrTerm, NumTerm.maxVar] at hys_n
      exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hys_n)
    exact ⟨Nat.lt_trans hnb_le.1 hyL_lt_ys, Nat.lt_trans hnb_le.2.1 hyL_lt_ys,
      Nat.lt_trans hnb_le.2.2.1 hyL_lt_ys, Nat.lt_trans hnb_le.2.2.2 hyL_lt_ys⟩
  dsimp only [lrnStepBodyForm]; rw [applyOps_bAll]
  have hf_n1 : filterNumOps (nB + 1) [.inr (sB, ZT), .inl (nB, .var yL)] = [.inr (sB, ZT), .inl (nB, .var yL)] := by
    rw [filterNumOps_cons_inr, filterNumOps_cons_inl_ne (by omega)]; rfl
  have hvar_n : applyOpsTerm [.inr (sB, ZT), .inl (nB, .var yL)] (.var nB) = .var yL := by
    simp only [applyOpsTerm, NumTerm.substNum, renameStrTerm, ↓reduceIte]
  rw [hf_n1, hvar_n]
  refine .bAllL (.var ys) ?_ (.ax List.mem_cons_self List.mem_cons_self) ?_
  · apply noCaptureSubstSO_var_of_gt
    dsimp only [lrnStepBodyForm] at hys_n; rw [applyOps_bAll, hf_n1, hvar_n] at hys_n
    exact Nat.lt_of_le_of_lt (le_maxR (le_maxR (Nat.le_refl _))) hys_n
  clear hys_n
  let ops1 : List SubOp := [.inl (nB + 1, .var ys), .inr (sB, ZT), .inl (nB, .var yL)]
  have hlen1 : applyOpsTerm ops1 (.len (iv 0)) = .len (iv 0) :=
    applyOpsTerm_cons_inl rfl (by omega)
      (applyOpsTerm_cons_inr (hlenX_s 0 (by omega)) (applyOpsTerm_cons_inl rfl hp rfl))
  have htW1 : applyOpsTerm ops1 tW = tW :=
    applyOpsTerm_cons_inl htW_mv (by omega)
      (applyOpsTerm_cons_inr (htW_s 0 (by omega)) (applyOpsTerm_cons_inl htW_mv hp rfl))
  have hf_n2 : filterNumOps (nB + 2) ops1 = ops1 := by
    rw [filterNumOps_cons_inl_ne (by omega), filterNumOps_cons_inr, filterNumOps_cons_inl_ne (by omega)]; rfl
  change V1SOProof (applyOps ops1 (.bEx (nB + 2) (.len (iv 0)) _) :: _ :: Γ) Δ
  rw [applyOps_bEx, hlen1, hf_n2]
  let flN := max (nB + 6) (max (maxNumVarSO evalBnd) (max (maxNumVarSO evalSt0) (maxNumVarSO evalSt1)))
  let flS := max (sB + span) (max (maxStrVarSO evalBnd) (max (maxStrVarSO evalSt0) (maxStrVarSO evalSt1)))
  refine v1_bExL_any flN fun yd hyd _ => ?_
  let ops2 : List SubOp := .inl (nB + 2, .var yd) :: ops1
  change V1SOProof (_ :: applyOps ops2 (.and (.s0 _) (.exStr (sB + 3) (.len (iv 0)) _)) :: _ :: Γ) Δ
  rw [applyOps_and, applyOps_s0]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  have hlen2 : applyOpsTerm ops2 (.len (iv 0)) = .len (iv 0) := applyOpsTerm_cons_inl rfl (by omega) hlen1
  have htW2 : applyOpsTerm ops2 tW = tW := applyOpsTerm_cons_inl htW_mv (by omega) htW1
  have hf_s3 : filterStrOps (sB + 3) ops2 = ops2 := by
    rw [filterStrOps_cons_inl, filterStrOps_cons_inl, filterStrOps_cons_inr_ne (by omega)]; rfl
  rw [applyOps_exStr, hlen2, hf_s3]
  refine v1_exStrL_any flS fun ZC hZC _ => ?_
  let ops3 : List SubOp := .inr (sB + 3, ZC) :: ops2
  change V1SOProof (_ :: applyOps ops3 (.and (.s0 _) (.exStr (sB + 4) tW _)) :: _) Δ
  rw [applyOps_and, applyOps_s0]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  have htW3 : applyOpsTerm ops3 tW = tW := applyOpsTerm_cons_inr (htW_s 3 (by omega)) htW2
  have hf_s4 : filterStrOps (sB + 4) ops3 = ops3 := by
    rw [filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inl, filterStrOps_cons_inl,
      filterStrOps_cons_inr_ne (by omega)]; rfl
  rw [applyOps_exStr, htW3, hf_s4]; refine v1_exStrL_any flS fun ZP hZP _ => ?_
  let ops4 : List SubOp := .inr (sB + 4, ZP) :: ops3
  change V1SOProof (_ :: applyOps ops4 (.and (.s0 _) (.exStr (sB + 5) tW _)) :: _) Δ
  rw [applyOps_and, applyOps_s0]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  have htW4 : applyOpsTerm ops4 tW = tW := applyOpsTerm_cons_inr (htW_s 4 (by omega)) htW3
  have hf_s5 : filterStrOps (sB + 5) ops4 = ops4 := by
    rw [filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inr_ne (by omega),
      filterStrOps_cons_inl, filterStrOps_cons_inl, filterStrOps_cons_inr_ne (by omega)]; rfl
  rw [applyOps_exStr, htW4, hf_s5]; refine v1_exStrL_any flS fun ZN hZN _ => ?_
  let ops5 : List SubOp := .inr (sB + 5, ZN) :: ops4
  let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
  change V1SOProof (_ :: applyOps ops5 (.and (.s0 _) (.exStr (sB + 6) tBndW _)) :: _) Δ
  rw [applyOps_and, applyOps_s0]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  have htB_mv : tBndW.maxVar = 0 := maxVar_polyBoundNumTerm _ _ (by dsimp [NumTerm.maxVar]; rw [htM_mv]; rfl)
  have htB_s : ∀ r, r < 8 → tBndW.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVar_polyBoundNumTerm _ (by dsimp [NumTerm.hasStrVar]; rw [htM_s r hr]; rfl)
  have htB1 : applyOpsTerm ops1 tBndW = tBndW :=
    applyOpsTerm_cons_inl htB_mv (by omega)
      (applyOpsTerm_cons_inr (htB_s 0 (by omega)) (applyOpsTerm_cons_inl htB_mv hp rfl))
  have htB5 : applyOpsTerm ops5 tBndW = tBndW :=
    applyOpsTerm_cons_inr (htB_s 5 (by omega)) (applyOpsTerm_cons_inr (htB_s 4 (by omega))
      (applyOpsTerm_cons_inr (htB_s 3 (by omega)) (applyOpsTerm_cons_inl htB_mv (by omega) htB1)))
  have hf_s6 : filterStrOps (sB + 6) ops5 = ops5 := by
    rw [filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inr_ne (by omega),
      filterStrOps_cons_inr_ne (by omega), filterStrOps_cons_inl, filterStrOps_cons_inl,
      filterStrOps_cons_inr_ne (by omega)]; rfl
  rw [applyOps_exStr, htB5, hf_s6]; refine v1_exStrL_any flS fun ZB hZB _ => ?_
  let ops6 : List SubOp := .inr (sB + 6, ZB) :: ops5
  change V1SOProof (_ :: applyOps ops6 (.and evalBnd (.or _ _)) :: _) Δ
  rw [applyOps_and, applyOps_or]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
  have hpeelB : V1Iff [] (applyOps ops6 evalBnd)
      (pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8)) := by
    have h1 := v1_peel_ops_pv1 bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8)
      ops6 [.inr (sB + 6, ZB), .inr (sB + 3, ZC)] (opsNoCapture_of_fresh evalBnd ops6
        (fun _ _ m => by
          simp only [ops6, ops5, ops4, ops3, ops2, ops1, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨yd, rfl, Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hyd⟩
          · exact ⟨ys, rfl, hys_sub.2.1⟩
          · exact ⟨yL, rfl, hnb_le.2.1⟩)
        (fun _ _ m => by
          simp only [ops6, ops5, ops4, ops3, ops2, ops1, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZB
                  | exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZN
                  | exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZP
                  | exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZC | exact hZT_le.1))
      (opsNoCapture_of_fresh evalBnd _
        (fun _ _ m => by simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at m)
        (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZB
          · exact Nat.lt_of_le_of_lt (le_maxR (le_maxL le_rfl)) hZC))
      fun ρ σ => by
        dsimp only [evalOps, ops6, ops5, ops4, ops3, ops2, ops1]
        have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
        have hnd (k) (hk : k < 8) : ZB ≠ sB + k ∧ ZN ≠ sB + k ∧ ZP ≠ sB + k ∧ ZC ≠ sB + k ∧ ZT ≠ sB + k :=
          ⟨ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega),
           ne_add_lt8 hk (by omega), ne_add_lt8 hk (by omega)⟩
        constructor
        · intro i; cases i using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, updateEnv_ne _ _ (show sB + 3 ≠ sB by omega), updateEnv_same,
                updateEnv_ne _ _ (hnd 4 (by omega)).2.2.2.1, updateEnv_ne _ _ (hnd 5 (by omega)).2.2.2.1,
                updateEnv_ne _ _ (hnd 6 (by omega)).2.2.2.1]
          | succ j =>
              simp only [Fin.cases_succ]
              rw [updateEnv_ne _ _ (by simpa only [Nat.add_zero] using hIn_ne 0 (by omega) j.succ),
                updateEnv_ne _ _ (hIn_ne 3 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 4 (by omega) j.succ),
                updateEnv_ne _ _ (hIn_ne 5 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 6 (by omega) j.succ),
                updateEnv_ne _ _ (hIn_ne 3 (by omega) j.succ), updateEnv_ne _ _ (hIn_ne 6 (by omega) j.succ)]
        · simp only [updateEnv_ne _ _ (show sB + 6 ≠ sB by omega), updateEnv_ne _ _ (show sB + 6 ≠ sB + 3 by omega),
            updateEnv_ne _ _ (show sB + 6 ≠ sB + 4 by omega), updateEnv_ne _ _ (show sB + 6 ≠ sB + 5 by omega),
            updateEnv_same]
    have hren : applyOps [.inr (sB + 6, ZB), .inr (sB + 3, ZC)] evalBnd =
        pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8) := by
      dsimp only [applyOps, evalBnd]
      rw [renameFreeStrSO_pv1FuncEval (sB + 3) ZC bound _ (sB + 6) (nB + 6) (sB + 8) (Or.inl (by omega)),
        renameFreeStrSO_pv1FuncEval (sB + 6) ZB bound _ _ (nB + 6) (sB + 8) (Or.inl (by omega))]
      let g : Fin (k + 1) → Nat := Fin.cases (sB + 3) fun j => iv j.succ
      have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
      have hfc : (fun i => if (if g i = sB + 3 then ZC else g i) = sB + 6 then ZB
          else if g i = sB + 3 then ZC else g i) = Fin.cases ZC (fun j => iv j.succ) := funext fun i => by
        cases i using Fin.cases with
        | zero => simp only [g, Fin.cases_zero, ↓reduceIte, show ZC ≠ sB + 6 by omega]
        | succ j => simp only [g, Fin.cases_succ, hIn_ne 3 (by omega) j.succ, hIn_ne 6 (by omega) j.succ, ↓reduceIte]
      rw [hfc]
      have h1_ne : (if sB + 6 = sB + 3 then ZC else sB + 6) = sB + 6 := ite_eq_right fun h => by omega
      have h1_eq : (if sB + 6 = sB + 6 then ZB else sB + 6) = ZB := by simp
      rw [h1_ne, h1_eq]
    rwa [hren] at h1
  have hmaxN0 : maxNumVarSO evalSt0 < yL ∧ maxNumVarSO evalSt0 < ys ∧ maxNumVarSO evalSt0 < yd :=
    ⟨hnb_le.2.2.1, hys_sub.2.2.1, Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxL le_rfl))) hyd⟩
  have hmaxN1 : maxNumVarSO evalSt1 < yL ∧ maxNumVarSO evalSt1 < ys ∧ maxNumVarSO evalSt1 < yd :=
    ⟨hnb_le.2.2.2, hys_sub.2.2.2, Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxR le_rfl))) hyd⟩
  have hmaxS0 : maxStrVarSO evalSt0 < ZT ∧ maxStrVarSO evalSt0 < ZC ∧ maxStrVarSO evalSt0 < ZP ∧
      maxStrVarSO evalSt0 < ZN ∧ maxStrVarSO evalSt0 < ZB :=
    ⟨hZT_le.2.1, Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxL le_rfl))) hZC,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxL le_rfl))) hZP,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxL le_rfl))) hZN,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxL le_rfl))) hZB⟩
  have hmaxS1 : maxStrVarSO evalSt1 < ZT ∧ maxStrVarSO evalSt1 < ZC ∧ maxStrVarSO evalSt1 < ZP ∧
      maxStrVarSO evalSt1 < ZN ∧ maxStrVarSO evalSt1 < ZB :=
    ⟨hZT_le.2.2, Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxR le_rfl))) hZC,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxR le_rfl))) hZP,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxR le_rfl))) hZN,
     Nat.lt_of_le_of_lt (le_maxR (le_maxR (le_maxR le_rfl))) hZB⟩
  have hsp8 : sB + 8 ≤ sB + span := sB_add8_le_lrn sB _ _ _ _
  have hyd' : nB + 4 < yd := Nat.lt_of_le_of_lt (Nat.le_trans (by omega) (Nat.le_max_left _ _)) hyd
  exact .orL
    (v1_lrn_step_branch base step0 step1 bound iv nB sB yL ys yd ZT ZC ZP ZN ZB false hp hZT_sp
      (by omega) (by omega) (by omega) (by omega) hIn_ne hyd' hys_sub.1 hnb_le.1 hmaxN0 hmaxS0
      htM_mv htW_mv htM_s htW_s hpeelB
      (fun ZS rawS0 hZS' hsem => hcont false yd ZC ZP ZN ZB ZS rawS0 (by omega) (by omega) (by omega)
        (by omega) hZS' hsem))
    (v1_lrn_step_branch base step0 step1 bound iv nB sB yL ys yd ZT ZC ZP ZN ZB true hp hZT_sp
      (by omega) (by omega) (by omega) (by omega) hIn_ne hyd' hys_sub.1 hnb_le.1 hmaxN1 hmaxS1
      htM_mv htW_mv htM_s htW_s hpeelB
      (fun ZS rawS0 hZS' hsem => hcont true yd ZC ZP ZN ZB ZS rawS0 (by omega) (by omega) (by omega)
        (by omega) hZS' hsem))

private theorem v1_pv1Eval_u0 {k : Nat} (f : PV1Func false k)
    {in₁ in₂ : Fin k → Nat} {out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat} {θ₁ θ₂ : SigmaB0Form}
    (hpos₁ : 0 < nB₁) (hpos₂ : 0 < nB₂)
    (h1 : pv1FuncEval f in₁ out₁ nB₁ sB₁ = .s0 θ₁)
    (h1' : pv1FuncEval f in₁ out₁ nB₁ (max (out₁ + 1) (finMaxNat in₁ + 1)) = .s0 θ₁)
    (h2 : pv1FuncEval f in₂ out₂ nB₂ sB₂ = .s0 θ₂)
    (h2' : pv1FuncEval f in₂ out₂ nB₂ (max (out₂ + 1) (finMaxNat in₂ + 1)) = .s0 θ₂) :
    V1SOProof (pv1FuncEval f in₁ out₁ nB₁ sB₁ :: pv1FuncEval f in₂ out₂ nB₂ sB₂ ::
        (List.finRange k).map (fun i => .s0 (binEqForm (in₁ i) (in₂ i) vj)))
      [.s0 (binEqForm out₁ out₂ vj)] := by
  rw [h1, h2]
  have hS := v1_s0_1 (Γ := θ₁ :: θ₂ :: (List.finRange k).map (fun i => binEqForm (in₁ i) (in₂ i) vj))
    (d := binEqForm out₁ out₂ vj) fun ρ σ hall => by
      rw [sat_binEqForm, decide_eq_true_eq]
      let S1 := max (out₁ + 1) (finMaxNat in₁ + 1); let S2 := max (out₂ + 1) (finMaxNat in₂ + 1)
      have hs1 : SOSat ρ σ (pv1FuncEval f in₁ out₁ nB₁ S1) := by rw [h1']; exact hall θ₁ List.mem_cons_self
      have hs2 : SOSat ρ σ (pv1FuncEval f in₂ out₂ nB₂ S2) := by
        rw [h2']; exact hall θ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hS1 := pv1FuncEval_sat_iff f in₁ out₁ nB₁ S1 ρ σ hpos₁ (fun i => Nat.lt_of_le_of_lt (le_finMaxNat in₁ i)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))) (by omega)
      have hS2 := pv1FuncEval_sat_iff f in₂ out₂ nB₂ S2 ρ σ hpos₂ (fun i => Nat.lt_of_le_of_lt (le_finMaxNat in₂ i)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))) (by omega)
      rw [hS1] at hs1; rw [hS2] at hs2
      have harg : (fun i => binWordToNat (σ (in₁ i))) = (fun i => binWordToNat (σ (in₂ i))) := funext fun i => by
        have hi := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))))
        rwa [sat_binEqForm, decide_eq_true_eq] at hi
      rw [hs1, hs2, harg]
  simpa only [List.map_cons, List.map_map, Function.comp_def] using hS

private theorem v1_pv1Eval_u_lrn_br {k : Nat} (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (in₁ in₂ : Fin (k + 1) → Nat)
    (nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x ys : Nat) (tW₁ tW₂ : NumTerm) (rowsEq : SigmaB0Form)
    (b₁ b₂ : Bool) (yd₁ ZC₁ ZP₁ ZN₁ ZB₁ ZS₁ yd₂ ZC₂ ZP₂ ZN₂ ZB₂ ZS₂ : Nat)
    (raw₁ raw₂ : List SigmaB0Form) (Γr : List SOForm)
    (hx_pos : 0 < x) (hyL₁_x : yL₁ ≠ x) (_hys_x : ys ≠ x) (htW₁_mv : tW₁.maxVar = 0) (htW₂_mv : tW₂.maxVar = 0)
    (hrowsEq_sem : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ rowsEq = true ↔
        (ρ yL₁ < ρ x ∨ binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ x)) =
          binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ x))))
    (hsem₁ : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ g ∈ raw₁, satSigmaB0 ρ σ g = true) →
      ρ yd₁ + ρ ys + 1 = ρ yL₁ ∧
      binWordToNat (σ ZC₁) = binWordToNat (σ (in₁ 0)) / 2 ^ ρ yd₁ ∧
      binWordToNat (σ ZP₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys)) ∧
      binWordToNat (σ ZN₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys + 1)) ∧
      (binWordToNat (σ (in₁ 0))).testBit (ρ yd₁) = b₁ ∧
      binWordToNat (σ ZN₁) = min (binWordToNat (σ ZS₁)) (binWordToNat (σ ZB₁)))
    (hsem₂ : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ g ∈ raw₂, satSigmaB0 ρ σ g = true) →
      ρ yd₂ + ρ ys + 1 = ρ yL₂ ∧
      binWordToNat (σ ZC₂) = binWordToNat (σ (in₂ 0)) / 2 ^ ρ yd₂ ∧
      binWordToNat (σ ZP₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys)) ∧
      binWordToNat (σ ZN₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys + 1)) ∧
      (binWordToNat (σ (in₂ 0))).testBit (ρ yd₂) = b₂ ∧
      binWordToNat (σ ZN₂) = min (binWordToNat (σ ZS₂)) (binWordToNat (σ ZB₂)))
    (hB_u : b₁ = b₂ → V1SOProof
      (pv1FuncEval bound (Fin.cases ZC₁ fun j => in₁ j.succ) ZB₁ (nB₁ + 6) (sB₁ + 8) ::
       pv1FuncEval bound (Fin.cases ZC₂ fun j => in₂ j.succ) ZB₂ (nB₂ + 6) (sB₂ + 8) ::
       (List.finRange (k + 1)).map (fun i =>
         .s0 (binEqForm (Fin.cases ZC₁ (fun j => in₁ j.succ) i) (Fin.cases ZC₂ (fun j => in₂ j.succ) i) vj)))
      [.s0 (binEqForm ZB₁ ZB₂ vj)])
    (hS_u : b₁ = b₂ → V1SOProof
      (pv1FuncEval (if b₁ then step1 else step0) (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ)) ZS₁
          (nB₁ + 6) (sB₁ + 8) ::
       pv1FuncEval (if b₁ then step1 else step0) (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ)) ZS₂
          (nB₂ + 6) (sB₂ + 8) ::
       (List.finRange (k + 2)).map (fun i => .s0 (binEqForm
         (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ) i)
         (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ) i) vj)))
      [.s0 (binEqForm ZS₁ ZS₂ vj)]) :
    let Γeq := (List.finRange (k + 1)).map (fun i => SOForm.s0 (binEqForm (in₁ i) (in₂ i) vj))
    V1SOProof
      (raw₂.map .s0 ++
       pv1FuncEval bound (Fin.cases ZC₂ fun j => in₂ j.succ) ZB₂ (nB₂ + 6) (sB₂ + 8) ::
       pv1FuncEval (if b₂ then step1 else step0) (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ)) ZS₂
         (nB₂ + 6) (sB₂ + 8) ::
       (raw₁.map .s0 ++
        pv1FuncEval bound (Fin.cases ZC₁ fun j => in₁ j.succ) ZB₁ (nB₁ + 6) (sB₁ + 8) ::
        pv1FuncEval (if b₁ then step1 else step0) (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ)) ZS₁
          (nB₁ + 6) (sB₁ + 8) ::
        .s0 (.lt (.var ys) (.var yL₂)) :: .s0 (.lt (.var ys) (.var yL₁)) :: substNumSO x (.var ys) (.s0 rowsEq) ::
        ((.s0 (.eq (.var yL₁) (.var yL₂)) :: Γr) ++ Γeq)))
      [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] := by
  intro Γeq
  have extract12 : ∀ {tl : List SigmaB0Form} {ρ : Nat → Nat} {σ : Nat → List Bool},
      (∀ g ∈ raw₁ ++ raw₂ ++ tl, satSigmaB0 ρ σ g = true) →
      (ρ yd₁ + ρ ys + 1 = ρ yL₁ ∧
        binWordToNat (σ ZC₁) = binWordToNat (σ (in₁ 0)) / 2 ^ ρ yd₁ ∧
        binWordToNat (σ ZP₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys)) ∧
        binWordToNat (σ ZN₁) = binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys + 1)) ∧
        (binWordToNat (σ (in₁ 0))).testBit (ρ yd₁) = b₁ ∧
        binWordToNat (σ ZN₁) = min (binWordToNat (σ ZS₁)) (binWordToNat (σ ZB₁))) ∧
      (ρ yd₂ + ρ ys + 1 = ρ yL₂ ∧
        binWordToNat (σ ZC₂) = binWordToNat (σ (in₂ 0)) / 2 ^ ρ yd₂ ∧
        binWordToNat (σ ZP₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys)) ∧
        binWordToNat (σ ZN₂) = binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys + 1)) ∧
        (binWordToNat (σ (in₂ 0))).testBit (ρ yd₂) = b₂ ∧
        binWordToNat (σ ZN₂) = min (binWordToNat (σ ZS₂)) (binWordToNat (σ ZB₂))) :=
    fun hall =>
      ⟨hsem₁ _ _ fun g mg => hall g (List.mem_append_left _ (List.mem_append_left _ mg)),
       hsem₂ _ _ fun g mg => hall g (List.mem_append_left _ (List.mem_append_right _ mg))⟩
  rcases Decidable.em (b₁ = b₂) with rfl | hne_b
  · have hC_eq : V1SOProof ((raw₁ ++ raw₂ ++ [.eq (.var yL₁) (.var yL₂), binEqForm (in₁ 0) (in₂ 0) vj]).map .s0)
        [.s0 (binEqForm ZC₁ ZC₂ vj)] :=
      v1_s0_1 (Γ := raw₁ ++ raw₂ ++ [.eq (.var yL₁) (.var yL₂), binEqForm (in₁ 0) (in₂ 0) vj])
        (d := binEqForm ZC₁ ZC₂ vj) fun ρ σ hall => by
        obtain ⟨⟨hd1, hzc1, _⟩, ⟨hd2, hzc2, _⟩⟩ := extract12 hall
        have hy := hall (.eq (.var yL₁) (.var yL₂)) (List.mem_append_right _ List.mem_cons_self)
        have hx0 := hall (binEqForm (in₁ 0) (in₂ 0) vj)
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy
        rw [sat_binEqForm, decide_eq_true_eq] at hx0 ⊢; rw [hzc1, hzc2, hx0, show ρ yd₁ = ρ yd₂ by omega]
    have hP_eq : V1SOProof ((raw₁ ++ raw₂ ++ [rowsEq.substNum x (.var ys), .lt (.var ys) (.var yL₁)]).map .s0)
        [.s0 (binEqForm ZP₁ ZP₂ vj)] :=
      v1_s0_1 (Γ := raw₁ ++ raw₂ ++ [rowsEq.substNum x (.var ys), .lt (.var ys) (.var yL₁)])
        (d := binEqForm ZP₁ ZP₂ vj) fun ρ σ hall => by
        obtain ⟨⟨_, _, hzp1, _⟩, ⟨_, _, hzp2, _⟩⟩ := extract12 hall
        have hr := hall (rowsEq.substNum x (.var ys)) (List.mem_append_right _ List.mem_cons_self)
        have hlt := hall (.lt (.var ys) (.var yL₁))
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [satSigmaB0] at hlt; rw [decide_eq_true_eq] at hlt
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hlt
        rw [satSigmaB0_substNum, hrowsEq_sem, updateEnv_same, updateEnv_ne _ _ hyL₁_x,
          eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
          eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)] at hr
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hr
        rw [sat_binEqForm, decide_eq_true_eq, hzp1, hzp2]
        exact hr.elim (fun h => absurd hlt (by omega)) id
    refine v1_cut1L (.s0 (binEqForm ZC₁ ZC₂ vj)) (.weaken (fun _ mg => by
        obtain ⟨g, mg', rfl⟩ := List.mem_map.mp mg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg'
        rcases mg' with (m1 | m2) | rfl | rfl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m1))))
        · exact List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m2)
        · apply List.mem_append_right; (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right
          (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _
        · apply List.mem_append_right; (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right
          (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right
          exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
      (fun _ m => m) hC_eq) ?_
    refine v1_cut1L (.s0 (binEqForm ZP₁ ZP₂ vj)) (.weaken (fun _ mg => by
        obtain ⟨g, mg', rfl⟩ := List.mem_map.mp mg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg'
        rcases mg' with (m1 | m2) | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m1)))))
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m2))
        · apply List.Mem.tail; apply List.mem_append_right; (iterate 2 (apply List.Mem.tail))
          apply List.mem_append_right; (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
        · apply List.Mem.tail; apply List.mem_append_right; (iterate 2 (apply List.Mem.tail))
          apply List.mem_append_right; (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _)
      (fun _ m => m) hP_eq) ?_
    refine v1_cut1L (.s0 (binEqForm ZB₁ ZB₂ vj)) (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 2 (apply List.Mem.tail))
          apply List.mem_append_right; exact List.Mem.head _
        rcases List.mem_cons.mp m1 with rfl | m2
        · (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; exact List.Mem.head _
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp m2
        cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero]; exact List.Mem.tail _ (List.Mem.head _)
        | succ j =>
            simp only [Fin.cases_succ]; (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right
            (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 5 (apply List.Mem.tail))
            apply List.mem_append_right; exact List.mem_map.mpr ⟨j.succ, List.mem_finRange j.succ, rfl⟩)
      (fun _ m => m) (hB_u rfl)) ?_
    refine v1_cut1L (.s0 (binEqForm ZS₁ ZS₂ vj)) (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 2 (apply List.Mem.tail))
          apply List.mem_append_right; exact List.Mem.tail _ (List.Mem.head _)
        rcases List.mem_cons.mp m1 with rfl | m2
        · (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right; exact List.Mem.tail _ (List.Mem.head _)
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp m2
        cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | succ i' => cases i' using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact List.Mem.tail _ (List.Mem.head _)
          | succ j =>
              simp only [Fin.cases_succ]; (iterate 3 (apply List.Mem.tail)); apply List.mem_append_right
              (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right; (iterate 5 (apply List.Mem.tail))
              apply List.mem_append_right; exact List.mem_map.mpr ⟨j.succ, List.mem_finRange j.succ, rfl⟩)
      (fun _ m => m) (hS_u rfl)) ?_
    have hfin_st : V1SOProof ((raw₁ ++ raw₂ ++ [binEqForm ZB₁ ZB₂ vj, binEqForm ZS₁ ZS₂ vj]).map .s0)
        [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] :=
      v1_s0_1 (Γ := raw₁ ++ raw₂ ++ [binEqForm ZB₁ ZB₂ vj, binEqForm ZS₁ ZS₂ vj])
        (d := rowsEq.substNum x (.add (.var ys) .one)) fun ρ σ hall => by
        obtain ⟨⟨_, _, _, hzn1, _, hm1⟩, ⟨_, _, _, hzn2, _, hm2⟩⟩ := extract12 hall
        have hzb := hall (binEqForm ZB₁ ZB₂ vj) (List.mem_append_right _ List.mem_cons_self)
        have hzs := hall (binEqForm ZS₁ ZS₂ vj)
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [sat_binEqForm, decide_eq_true_eq] at hzb hzs
        rw [satSigmaB0_substNum, hrowsEq_sem]; right
        rw [updateEnv_same, eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; exact hx_pos),
          eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; exact hx_pos)]
        change binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ ys + 1)) =
          binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ ys + 1))
        rw [← hzn1, ← hzn2, hm1, hm2, hzs, hzb]
    exact .weaken (fun _ mg => by
        obtain ⟨g, mg', rfl⟩ := List.mem_map.mp mg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg'
        rcases mg' with (m1 | m2) | rfl | rfl
        · (iterate 4 (apply List.Mem.tail)); exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m1))))
        · (iterate 4 (apply List.Mem.tail)); exact List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m2)
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact List.Mem.head _) (fun _ m => m) hfin_st
  · have hbot : V1SOProof ((raw₁ ++ raw₂ ++ [.eq (.var yL₁) (.var yL₂), binEqForm (in₁ 0) (in₂ 0) vj]).map .s0)
        [] := v1_s0_0 fun ρ σ hall => by
        obtain ⟨⟨_, _, _, _, hb1, _⟩, ⟨_, _, _, _, hb2, _⟩⟩ := extract12 hall
        have hy := hall (.eq (.var yL₁) (.var yL₂)) (List.mem_append_right _ List.mem_cons_self)
        have hx0 := hall (binEqForm (in₁ 0) (in₂ 0) vj)
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [satSigmaB0] at hy; rw [decide_eq_true_eq] at hy
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy; rw [sat_binEqForm, decide_eq_true_eq] at hx0
        rw [hx0, show ρ yd₁ = ρ yd₂ by omega, hb2] at hb1; exact hne_b hb1.symm
    exact .weaken (fun _ mg => by
        obtain ⟨g, mg', rfl⟩ := List.mem_map.mp mg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg'
        rcases mg' with (m1 | m2) | rfl | rfl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m1))))
        · exact List.mem_append_left _ (List.mem_map_of_mem (f := SOForm.s0) m2)
        · apply List.mem_append_right; (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right
          (iterate 5 (apply List.Mem.tail)); exact List.Mem.head _
        · apply List.mem_append_right; (iterate 2 (apply List.Mem.tail)); apply List.mem_append_right
          (iterate 5 (apply List.Mem.tail)); apply List.mem_append_right
          exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
      (fun _ m => False.elim (List.not_mem_nil m)) hbot

private theorem v1_pv1Eval_u_lrn_base {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (in₁ in₂ : Fin (k + 1) → Nat)
    (nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x : Nat) (rowsEq : SigmaB0Form)
    (hp1 : 0 < nB₁) (hp2 : 0 < nB₂) (hx_pos : 0 < x)
    (hZT₁_sp : sB₁ + pv1StrSpan (.lrn base step0 step1 bound) < ZT₁)
    (hZT₂_sp : sB₂ + pv1StrSpan (.lrn base step0 step1 bound) < ZT₂)
    (hyL₁_eb : maxNumVarSO (pv1FuncEval base (fun j => in₁ j.succ) (sB₁ + 1) (nB₁ + 6) (sB₁ + 8)) < yL₁)
    (hZT₁_eb : maxStrVarSO (pv1FuncEval base (fun j => in₁ j.succ) (sB₁ + 1) (nB₁ + 6) (sB₁ + 8)) < ZT₁)
    (hyL₂_eb : maxNumVarSO (pv1FuncEval base (fun j => in₂ j.succ) (sB₂ + 1) (nB₂ + 6) (sB₂ + 8)) < yL₂)
    (hZT₂_eb : maxStrVarSO (pv1FuncEval base (fun j => in₂ j.succ) (sB₂ + 1) (nB₂ + 6) (sB₂ + 8)) < ZT₂)
    (hIn₁ : ∀ i, in₁ i < sB₁ ∨ sB₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ in₁ i)
    (hIn₂ : ∀ i, in₂ i < sB₂ ∨ sB₂ + pv1StrSpan (.lrn base step0 step1 bound) ≤ in₂ i)
    (hrowsEq_sem : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ rowsEq = true ↔
        (ρ yL₁ < ρ x ∨ binWordToNat (extractRow (σ ZT₁)
          ((NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one).eval ρ σ)
            (ρ x)) =
          binWordToNat (extractRow (σ ZT₂)
            ((NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one).eval ρ σ)
              (ρ x))))
    (ih_base : ∀ Z0₁ Z0₂,
      (∀ j : Fin k, in₁ j.succ < sB₁ + 8 ∨ sB₁ + 8 + pv1StrSpan base ≤ in₁ j.succ) →
      (Z0₁ < sB₁ + 8 ∨ sB₁ + 8 + pv1StrSpan base ≤ Z0₁) →
      (∀ j : Fin k, in₂ j.succ < sB₂ + 8 ∨ sB₂ + 8 + pv1StrSpan base ≤ in₂ j.succ) →
      (Z0₂ < sB₂ + 8 ∨ sB₂ + 8 + pv1StrSpan base ≤ Z0₂) →
      V1SOProof
        (pv1FuncEval base (fun j : Fin k => in₁ j.succ) Z0₁ (nB₁ + 6) (sB₁ + 8) ::
         pv1FuncEval base (fun j : Fin k => in₂ j.succ) Z0₂ (nB₂ + 6) (sB₂ + 8) ::
         (List.finRange k).map (fun i => .s0 (binEqForm (in₁ i.succ) (in₂ i.succ) vj)))
        [.s0 (binEqForm Z0₁ Z0₂ vj)]) :
    let tW₁ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one
    let tW₂ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one
    let eb₁ := pv1FuncEval base (fun j => in₁ j.succ) (sB₁ + 1) (nB₁ + 6) (sB₁ + 8)
    let eb₂ := pv1FuncEval base (fun j => in₂ j.succ) (sB₂ + 1) (nB₂ + 6) (sB₂ + 8)
    let stB₁ := lrnStepBodyForm (in₁ 0) sB₁ (sumInputLens in₁) tW₁ (lenPoly bound) (lenPoly step0) (lenPoly step1)
      nB₁ sB₁ (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
    let stB₂ := lrnStepBodyForm (in₂ 0) sB₂ (sumInputLens in₂) tW₂ (lenPoly bound) (lenPoly step0) (lenPoly step1)
      nB₂ sB₂ (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
    let Γeq := (List.finRange (k + 1)).map (fun i => SOForm.s0 (binEqForm (in₁ i) (in₂ i) vj))
    let Γcore : List SOForm :=
      [.s0 (.eq (.var yL₁) (.var yL₂)),
       applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
         (.exStr (sB₁ + 1) tW₁ (.and (.s0 (lrnRowCopyForm (nB₁ + 3) (sB₁ + 1) sB₁ tW₁ .zero)) eb₁)),
       applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
         (.exStr (sB₂ + 1) tW₂ (.and (.s0 (lrnRowCopyForm (nB₂ + 3) (sB₂ + 1) sB₂ tW₂ .zero)) eb₂)),
       applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)] stB₁,
       applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)] stB₂] ++ Γeq
    V1SOProof Γcore [substNumSO x .zero (.s0 rowsEq)] := by
  intro tW₁ tW₂ eb₁ eb₂ stB₁ stB₂ Γeq Γcore
  have htW₁_mv : tW₁.maxVar = 0 := by
    dsimp [tW₁, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₁)]; rfl
  have htW₂_mv : tW₂.maxVar = 0 := by
    dsimp [tW₂, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₂)]; rfl
  have hsp_base : 8 + pv1StrSpan base ≤ pv1StrSpan (.lrn base step0 step1 bound) :=
    Nat.add_le_add_left (le_maxL le_rfl) 8
  have hsp8 : 8 + 0 ≤ pv1StrSpan (.lrn base step0 step1 bound) := sp8_lrn
  refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound in₁ nB₁ sB₁ yL₁ ZT₁ hp1 hyL₁_eb hZT₁_eb hZT₁_sp
    hIn₁ fun Z0₁ hZ0₁_sp _ => ?_) (List.mem_append_left _ (List.Mem.tail _ (List.Mem.head _)))
  refine v1_focusL (v1_lrn_row0_elim base step0 step1 bound in₂ nB₂ sB₂ yL₂ ZT₂ hp2 hyL₂_eb hZT₂_eb hZT₂_sp
    hIn₂ fun Z0₂ hZ0₂_sp _ => ?_)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have hbase_u := ih_base Z0₁ Z0₂
    (fun j : Fin k => (hIn₁ j.succ).elim (fun h => Or.inl (lt_add8 h)) (fun h => Or.inr (add_le_of_sp hsp_base h)))
    (Or.inr (add_lt_of_sp hsp_base hZ0₁_sp))
    (fun j : Fin k => (hIn₂ j.succ).elim (fun h => Or.inl (lt_add8 h)) (fun h => Or.inr (add_le_of_sp hsp_base h)))
    (Or.inr (add_lt_of_sp hsp_base hZ0₂_sp))
  refine v1_cut1L (.s0 (binEqForm Z0₁ Z0₂ vj)) (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1; · (iterate 5 apply List.Mem.tail); exact List.Mem.head _
        rcases List.mem_cons.mp m1 with rfl | m2; · (iterate 2 apply List.Mem.tail); exact List.Mem.head _
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp m2
        (iterate 7 apply List.Mem.tail); apply List.mem_append_right; dsimp only [Γeq]
        exact List.mem_map.mpr ⟨j.succ, List.mem_finRange j.succ, rfl⟩)
      (fun _ m => m) hbase_u) ?_
  have h0 := v1_s0_1 (Γ := [binEqForm Z0₁ Z0₂ vj, .eq (.len Z0₁) tW₁, lrnRowCopyForm (nB₁ + 3) Z0₁ ZT₁ tW₁ .zero,
      .eq (.len Z0₂) tW₂, lrnRowCopyForm (nB₂ + 3) Z0₂ ZT₂ tW₂ .zero])
    (d := rowsEq.substNum x .zero) fun ρ σ hall => by
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨heq, hl1, hc1, hl2, hc2, _⟩ := hall
      rw [sat_binEqForm, decide_eq_true_eq] at heq
      dsimp only [satSigmaB0] at hl1 hl2; rw [decide_eq_true_eq] at hl1 hl2
      have hr1 := binWordToNat_eq_extractRow_of_rowCopy rfl hl1 (by rw [htW₁_mv]; exact Nat.succ_pos _) rfl hc1
      have hr2 := binWordToNat_eq_extractRow_of_rowCopy rfl hl2 (by rw [htW₂_mv]; exact Nat.succ_pos _) rfl hc2
      rw [satSigmaB0_substNum, hrowsEq_sem]; right
      rw [updateEnv_same, eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; exact hx_pos),
        eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; exact hx_pos)]; exact hr1.symm.trans (heq.trans hr2)
  exact .weaken (fun _ mg => by
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      · (iterate 5 apply List.Mem.tail); exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (fun _ m => m) h0

private theorem v1_pv1Eval_u_lrn_step {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (in₁ in₂ : Fin (k + 1) → Nat)
    (nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x ys : Nat) (rowsEq : SigmaB0Form)
    (hp1 : 0 < nB₁) (hp2 : 0 < nB₂) (hx_pos : 0 < x) (hyL₁_x : yL₁ ≠ x) (hys_x : ys ≠ x)
    (hZT₁_sp : sB₁ + pv1StrSpan (.lrn base step0 step1 bound) < ZT₁)
    (hZT₂_sp : sB₂ + pv1StrSpan (.lrn base step0 step1 bound) < ZT₂)
    (hyL₁_st : maxNumVarSO (lrnStepBodyForm (in₁ 0) sB₁ (sumInputLens in₁)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₁ sB₁
      (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))) < yL₁)
    (hys₁_st : maxNumVarSO (applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
      (lrnStepBodyForm (in₁ 0) sB₁ (sumInputLens in₁)
        (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₁ sB₁
        (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
        (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
          (sB₁ + 8))
        (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
          (sB₁ + 8)))) < ys)
    (hZT₁_st : maxStrVarSO (lrnStepBodyForm (in₁ 0) sB₁ (sumInputLens in₁)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₁ sB₁
      (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))) < ZT₁)
    (hyL₂_st : maxNumVarSO (lrnStepBodyForm (in₂ 0) sB₂ (sumInputLens in₂)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₂ sB₂
      (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))) < yL₂)
    (hys₂_st : maxNumVarSO (applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
      (lrnStepBodyForm (in₂ 0) sB₂ (sumInputLens in₂)
        (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₂ sB₂
        (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
        (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
          (sB₂ + 8))
        (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
          (sB₂ + 8)))) < ys)
    (hZT₂_st : maxStrVarSO (lrnStepBodyForm (in₂ 0) sB₂ (sumInputLens in₂)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₂ sB₂
      (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))) < ZT₂)
    (hIn₁ : ∀ i, in₁ i < sB₁ ∨ sB₁ + pv1StrSpan (.lrn base step0 step1 bound) ≤ in₁ i)
    (hIn₂ : ∀ i, in₂ i < sB₂ ∨ sB₂ + pv1StrSpan (.lrn base step0 step1 bound) ≤ in₂ i)
    (hrowsEq_sem : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ rowsEq = true ↔
        (ρ yL₁ < ρ x ∨ binWordToNat (extractRow (σ ZT₁)
          ((NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one).eval ρ σ)
            (ρ x)) =
          binWordToNat (extractRow (σ ZT₂)
            ((NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one).eval ρ σ)
              (ρ x))))
    (ih_bound : ∀ ZC₁ ZC₂ ZB₁ ZB₂,
      (∀ i, Fin.cases ZC₁ (fun j => in₁ j.succ) i < sB₁ + 8 ∨
        sB₁ + 8 + pv1StrSpan bound ≤ Fin.cases ZC₁ (fun j => in₁ j.succ) i) →
      (ZB₁ < sB₁ + 8 ∨ sB₁ + 8 + pv1StrSpan bound ≤ ZB₁) →
      (∀ i, Fin.cases ZC₂ (fun j => in₂ j.succ) i < sB₂ + 8 ∨
        sB₂ + 8 + pv1StrSpan bound ≤ Fin.cases ZC₂ (fun j => in₂ j.succ) i) →
      (ZB₂ < sB₂ + 8 ∨ sB₂ + 8 + pv1StrSpan bound ≤ ZB₂) →
      V1SOProof
        (pv1FuncEval bound (Fin.cases ZC₁ fun j => in₁ j.succ) ZB₁ (nB₁ + 6) (sB₁ + 8) ::
         pv1FuncEval bound (Fin.cases ZC₂ fun j => in₂ j.succ) ZB₂ (nB₂ + 6) (sB₂ + 8) ::
         (List.finRange (k + 1)).map (fun i =>
           .s0 (binEqForm (Fin.cases ZC₁ (fun j => in₁ j.succ) i) (Fin.cases ZC₂ (fun j => in₂ j.succ) i) vj)))
        [.s0 (binEqForm ZB₁ ZB₂ vj)])
    (ih_step : ∀ (b : Bool) ZC₁ ZP₁ ZS₁ ZC₂ ZP₂ ZS₂,
      (∀ i, Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ) i < sB₁ + 8 ∨
        sB₁ + 8 + pv1StrSpan (if b then step1 else step0) ≤ Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ) i) →
      (ZS₁ < sB₁ + 8 ∨ sB₁ + 8 + pv1StrSpan (if b then step1 else step0) ≤ ZS₁) →
      (∀ i, Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ) i < sB₂ + 8 ∨
        sB₂ + 8 + pv1StrSpan (if b then step1 else step0) ≤ Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ) i) →
      (ZS₂ < sB₂ + 8 ∨ sB₂ + 8 + pv1StrSpan (if b then step1 else step0) ≤ ZS₂) →
      V1SOProof
        (pv1FuncEval (if b then step1 else step0) (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ)) ZS₁
            (nB₁ + 6) (sB₁ + 8) ::
         pv1FuncEval (if b then step1 else step0) (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ)) ZS₂
            (nB₂ + 6) (sB₂ + 8) ::
         (List.finRange (k + 2)).map (fun i => .s0 (binEqForm
           (Fin.cases ZC₁ (Fin.cases ZP₁ fun j => in₁ j.succ) i)
           (Fin.cases ZC₂ (Fin.cases ZP₂ fun j => in₂ j.succ) i) vj)))
        [.s0 (binEqForm ZS₁ ZS₂ vj)]) :
    let tW₁ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₁)) .one
    let tW₂ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens in₂)) .one
    let eb₁ := pv1FuncEval base (fun j => in₁ j.succ) (sB₁ + 1) (nB₁ + 6) (sB₁ + 8)
    let eb₂ := pv1FuncEval base (fun j => in₂ j.succ) (sB₂ + 1) (nB₂ + 6) (sB₂ + 8)
    let stB₁ := lrnStepBodyForm (in₁ 0) sB₁ (sumInputLens in₁) tW₁ (lenPoly bound) (lenPoly step0) (lenPoly step1)
      nB₁ sB₁ (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
        (sB₁ + 8))
    let stB₂ := lrnStepBodyForm (in₂ 0) sB₂ (sumInputLens in₂) tW₂ (lenPoly bound) (lenPoly step0) (lenPoly step1)
      nB₂ sB₂ (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
      (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
      (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
        (sB₂ + 8))
    let Γeq := (List.finRange (k + 1)).map (fun i => SOForm.s0 (binEqForm (in₁ i) (in₂ i) vj))
    let Γcore : List SOForm :=
      [.s0 (.eq (.var yL₁) (.var yL₂)),
       applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
         (.exStr (sB₁ + 1) tW₁ (.and (.s0 (lrnRowCopyForm (nB₁ + 3) (sB₁ + 1) sB₁ tW₁ .zero)) eb₁)),
       applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
         (.exStr (sB₂ + 1) tW₂ (.and (.s0 (lrnRowCopyForm (nB₂ + 3) (sB₂ + 1) sB₂ tW₂ .zero)) eb₂)),
       applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)] stB₁,
       applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)] stB₂] ++ Γeq
    V1SOProof (substNumSO x (.var ys) (.s0 rowsEq) :: Γcore)
      [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] := by
  intro tW₁ tW₂ eb₁ eb₂ stB₁ stB₂ Γeq Γcore
  have htW₁_mv : tW₁.maxVar = 0 := by
    dsimp [tW₁, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₁)]; rfl
  have htW₂_mv : tW₂.maxVar = 0 := by
    dsimp [tW₂, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₂)]; rfl
  have hsp := v1_s0_valid [] [.lt (.var ys) (.var yL₁), .lt (.var yL₁) (.add (.var ys) .one)] fun ρ _ _ => by
    rcases Nat.lt_or_ge (ρ ys) (ρ yL₁) with h | h
    · exact ⟨_, List.mem_cons_self, by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩
  have hge_br : V1SOProof [.s0 (.lt (.var yL₁) (.add (.var ys) .one))]
      [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] :=
    v1_s0_1 (Γ := [.lt (.var yL₁) (.add (.var ys) .one)]) (d := rowsEq.substNum x (.add (.var ys) .one))
      fun ρ _ hall => by
      have h := hall _ List.mem_cons_self; dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
      rw [satSigmaB0_substNum, hrowsEq_sem]; left; rw [updateEnv_same, updateEnv_ne _ _ hyL₁_x]; exact h
  refine .cut (.s0 (.lt (.var ys) (.var yL₁)))
    (.cut (.s0 (.lt (.var yL₁) (.add (.var ys) .one)))
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ md => by
          rcases List.mem_cons.mp md with rfl | m1; · exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases List.mem_cons.mp m1 with rfl | m2; · exact List.mem_cons_self
          exact False.elim (List.not_mem_nil m2)) hsp)
      (v1_wR1 (v1_wL1 hge_br List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  have hlt2 : V1SOProof [.s0 (.lt (.var ys) (.var yL₁)), .s0 (.eq (.var yL₁) (.var yL₂))]
      [.s0 (.lt (.var ys) (.var yL₂))] :=
    v1_s0_1 (Γ := [.lt (.var ys) (.var yL₁), .eq (.var yL₁) (.var yL₂)]) (d := .lt (.var ys) (.var yL₂))
      fun ρ _ hall => by
      have a := hall _ List.mem_cons_self; have b := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at a b ⊢; rw [decide_eq_true_eq] at a b ⊢
      dsimp only [NumTerm.eval, NumTerm.evalLen] at a b ⊢; omega
  refine v1_cut1L (.s0 (.lt (.var ys) (.var yL₂))) (v1_wL2 hlt2 List.mem_cons_self
    (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ (List.Mem.head _))))) ?_
  refine v1_focusL2 (v1_lrn_step_elim base step0 step1 bound in₁ nB₁ sB₁ yL₁ ys ZT₁ hp1 hyL₁_st hys₁_st hZT₁_st
    hZT₁_sp hIn₁ fun b₁ yd₁ ZC₁ ZP₁ ZN₁ ZB₁ ZS₁ raw₁ hC1 hP1 hN1 hB1 hS1 hsem₁ => ?_)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    (List.mem_cons_of_mem _ List.mem_cons_self)
  refine v1_focusL2 (v1_lrn_step_elim base step0 step1 bound in₂ nB₂ sB₂ yL₂ ys ZT₂ hp2 hyL₂_st hys₂_st hZT₂_st
    hZT₂_sp hIn₂ fun b₂ yd₂ ZC₂ ZP₂ ZN₂ ZB₂ ZS₂ raw₂ hC2 hP2 hN2 hB2 hS2 hsem₂ => ?_)
    (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))))))))))
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hsp_b : 8 + pv1StrSpan bound ≤ pv1StrSpan (.lrn base step0 step1 bound) := spb_lrn
  dsimp only [Γcore]
  exact v1_pv1Eval_u_lrn_br step0 step1 bound in₁ in₂ nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x ys
    tW₁ tW₂ rowsEq b₁ b₂ yd₁ ZC₁ ZP₁ ZN₁ ZB₁ ZS₁ yd₂ ZC₂ ZP₂ ZN₂ ZB₂ ZS₂ raw₁ raw₂
    [applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
       (.exStr (sB₁ + 1) tW₁ (.and (.s0 (lrnRowCopyForm (nB₁ + 3) (sB₁ + 1) sB₁ tW₁ .zero)) eb₁)),
     applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
       (.exStr (sB₂ + 1) tW₂ (.and (.s0 (lrnRowCopyForm (nB₂ + 3) (sB₂ + 1) sB₂ tW₂ .zero)) eb₂)),
     applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)] stB₁,
     applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)] stB₂]
    hx_pos hyL₁_x hys_x htW₁_mv htW₂_mv hrowsEq_sem hsem₁ hsem₂
    (fun _ => ih_bound ZC₁ ZC₂ ZB₁ ZB₂
      (lrn_in_shift1 hsp_b hIn₁ hC1) (Or.inr (add_lt_of_sp hsp_b hB1))
      (lrn_in_shift1 hsp_b hIn₂ hC2) (Or.inr (add_lt_of_sp hsp_b hB2)))
    (fun hb => by
      subst hb
      have hsp_s : 8 + pv1StrSpan (if b₁ then step1 else step0) ≤ pv1StrSpan (.lrn base step0 step1 bound) := by
        rw [apply_ite pv1StrSpan]; exact sps_lrn b₁
      exact ih_step b₁ ZC₁ ZP₁ ZS₁ ZC₂ ZP₂ ZS₂
        (lrn_in_shift2 hsp_s hIn₁ hC1 hP1) (Or.inr (add_lt_of_sp hsp_s hS1))
        (lrn_in_shift2 hsp_s hIn₂ hC2 hP2) (Or.inr (add_lt_of_sp hsp_s hS2)))

/-- **Provable Uniqueness / Functionality of `pv1FuncEval` in `V¹`:**
any two `pv1FuncEval f` graphs on bin-equal inputs (at arbitrary `(nBase, sBase)`) prove bin-equal
outputs in `V1SOProof`. -/
theorem v1_pv1FuncEval_unique : ∀ {k : Nat} (f : PV1Func false k)
    (in₁ in₂ : Fin k → Nat) (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat),
    (0 < nB₁) → (0 < nB₂) →
    (∀ i, in₁ i < sB₁ ∨ sB₁ + pv1StrSpan f ≤ in₁ i) → (out₁ < sB₁ ∨ sB₁ + pv1StrSpan f ≤ out₁) →
    (∀ i, in₂ i < sB₂ ∨ sB₂ + pv1StrSpan f ≤ in₂ i) → (out₂ < sB₂ ∨ sB₂ + pv1StrSpan f ≤ out₂) →
    V1SOProof
      (pv1FuncEval f in₁ out₁ nB₁ sB₁ :: pv1FuncEval f in₂ out₂ nB₂ sB₂ ::
        (List.finRange k).map (fun i => .s0 (binEqForm (in₁ i) (in₂ i) vj)))
      [.s0 (binEqForm out₁ out₂ vj)]
  | _, .zero k, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 (.zero k) h1 h2 rfl rfl rfl rfl
  | _, .proj i, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 (.proj i) h1 h2 rfl rfl rfl rfl
  | _, .s0, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .s0 h1 h2 rfl rfl rfl rfl
  | _, .s1, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .s1 h1 h2 rfl rfl rfl rfl
  | _, .half, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .half h1 h2 rfl rfl rfl rfl
  | _, .smash, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .smash h1 h2 rfl rfl rfl rfl
  | _, .cond, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .cond h1 h2 rfl rfl rfl rfl
  | _, .eqB, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .eqB h1 h2 rfl rfl rfl rfl
  | _, .leB, _, _, _, _, _, _, _, _, _, h1, h2, _, _, _, _ => v1_pv1Eval_u0 .leB h1 h2 rfl rfl rfl rfl
  | _, .comp (m := m) g hs, in₁, in₂, out₁, out₂, nB₁, sB₁, nB₂, sB₂, vj, hp1, hp2, hIn₁, ho₁, hIn₂, ho₂ => by
      dsimp only [pv1StrSpan] at hIn₁ ho₁ hIn₂ ho₂
      have hmg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
      refine v1_bindCompArgs_unique g hs hs in₁ in₂ out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj _ hIn₁ ho₁ hIn₂ ho₂
        (fun i Z₁ Z₂ hZ1 hZ2 => have hi_le := le_finMaxNat (fun j => pv1StrSpan (hs j)) i
          v1_pv1FuncEval_unique (hs i) in₁ in₂ Z₁ Z₂ nB₁ (sB₁ + m) nB₂ (sB₂ + m) vj hp1 hp2
            (fun r => (hIn₁ r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ1
            (fun r => (hIn₂ r).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ2)
        (fun mid₁ mid₂ hm1 hm2 => v1_pv1FuncEval_unique g mid₁ mid₂ out₁ out₂ nB₁ (sB₁ + m) nB₂ (sB₂ + m) vj hp1 hp2
          hm1 (ho₁.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          hm2 (ho₂.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
  | k + 1, .lrn base step0 step1 bound, in₁, in₂, out₁, out₂, nB₁, sB₁, nB₂, sB₂, vj,
      hp1, hp2, hIn₁, ho₁, hIn₂, ho₂ => by
      dsimp only [pv1FuncEval]
      let span := pv1StrSpan (.lrn base step0 step1 bound)
      let tM₁ := sumInputLens in₁; let tM₂ := sumInputLens in₂
      let tW₁ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM₁) .one
      let tW₂ := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM₂) .one
      let eb₁ := pv1FuncEval base (fun j => in₁ j.succ) (sB₁ + 1) (nB₁ + 6) (sB₁ + 8)
      let eb₂ := pv1FuncEval base (fun j => in₂ j.succ) (sB₂ + 1) (nB₂ + 6) (sB₂ + 8)
      let stB₁ := lrnStepBodyForm (in₁ 0) sB₁ tM₁ tW₁ (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₁ sB₁
        (pv1FuncEval bound (Fin.cases (sB₁ + 3) fun j => in₁ j.succ) (sB₁ + 6) (nB₁ + 6) (sB₁ + 8))
        (pv1FuncEval step0 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
          (sB₁ + 8))
        (pv1FuncEval step1 (Fin.cases (sB₁ + 3) (Fin.cases (sB₁ + 4) fun j => in₁ j.succ)) (sB₁ + 7) (nB₁ + 6)
          (sB₁ + 8))
      let stB₂ := lrnStepBodyForm (in₂ 0) sB₂ tM₂ tW₂ (lenPoly bound) (lenPoly step0) (lenPoly step1) nB₂ sB₂
        (pv1FuncEval bound (Fin.cases (sB₂ + 3) fun j => in₂ j.succ) (sB₂ + 6) (nB₂ + 6) (sB₂ + 8))
        (pv1FuncEval step0 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
          (sB₂ + 8))
        (pv1FuncEval step1 (Fin.cases (sB₂ + 3) (Fin.cases (sB₂ + 4) fun j => in₂ j.succ)) (sB₂ + 7) (nB₂ + 6)
          (sB₂ + 8))
      have htW₁_mv : tW₁.maxVar = 0 := by
        dsimp [tW₁, tM₁, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₁)]; rfl
      have htW₂_mv : tW₂.maxVar = 0 := by
        dsimp [tW₂, tM₂, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens in₂)]; rfl
      have hsp_eq : span = 8 + max (pv1StrSpan base) (max (pv1StrSpan bound) (max (pv1StrSpan step0)
        (pv1StrSpan step1))) := rfl
      refine v1_bExL_any (max (nB₁ + 6) (max (maxNumVarSO eb₁) (maxNumVarSO stB₁))) fun yL₁ hyL₁ _ => ?_
      dsimp only [substNumSO, NumTerm.substNum]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
      refine v1_exStrL_any (max (sB₁ + span) (max (maxStrVarSO eb₁) (maxStrVarSO stB₁))) fun ZT₁ hZT₁ _ => ?_
      change V1SOProof (_ :: applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
        (lrnTableBodyForm _ _ _ _ _ _ _ _ _ _ _ _ _) :: _) _
      dsimp only [lrnTableBodyForm]; rw [applyOps_and, applyOps_and]
      refine v1_wSwapL (.andL (v1_wSwapL (.andL ?_)))
      refine v1_focusL (A := pv1FuncEval (.lrn base step0 step1 bound) in₂ out₂ nB₂ sB₂)
        (v1_bExL_any (max (nB₂ + 6) (max (maxNumVarSO eb₂) (maxNumVarSO stB₂))) fun yL₂ hyL₂ _ => ?_)
          (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
      dsimp only [substNumSO, NumTerm.substNum]; refine v1_wSwapL (.andL (v1_wSwapL ?_))
      refine v1_exStrL_any (max (sB₂ + span) (max (maxStrVarSO eb₂) (maxStrVarSO stB₂))) fun ZT₂ hZT₂ _ => ?_
      change V1SOProof (_ :: applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
        (lrnTableBodyForm _ _ _ _ _ _ _ _ _ _ _ _ _) :: _) _
      dsimp only [lrnTableBodyForm]; rw [applyOps_and, applyOps_and]
      refine v1_wSwapL (.andL (v1_wSwapL (.andL ?_)))
      let Γeq := (List.finRange (k + 1)).map (fun i => SOForm.s0 (binEqForm (in₁ i) (in₂ i) vj))
      let f_bl₁ := (isBinBitLenForm (in₁ 0) (.var nB₁) (nB₁ + 4)).substNum nB₁ (.var yL₁)
      let f_bl₂ := (isBinBitLenForm (in₂ 0) (.var nB₂) (nB₂ + 4)).substNum nB₂ (.var yL₂)
      have hbl_eq : V1SOProof [.s0 f_bl₁, .s0 f_bl₂, .s0 (binEqForm (in₁ 0) (in₂ 0) vj)]
          [.s0 (.eq (.var yL₁) (.var yL₂))] :=
        v1_s0_1 (Γ := [f_bl₁, f_bl₂, binEqForm (in₁ 0) (in₂ 0) vj]) (d := .eq (.var yL₁) (.var yL₂)) fun ρ σ hall => by
          have a := hall _ List.mem_cons_self; have b := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have c := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega), decide_eq_true_eq] at a b
          rw [sat_binEqForm, decide_eq_true_eq] at c
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
          dsimp only [NumTerm.eval, NumTerm.evalLen] at a b ⊢
          rw [updateEnv_same] at a b; rw [a, b, c]
      refine v1_cut1L (.s0 (.eq (.var yL₁) (.var yL₂)))
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · (iterate 10 (apply List.Mem.tail)); exact List.Mem.head _
            · rcases List.mem_cons.mp m1 with rfl | m2
              · (iterate 4 (apply List.Mem.tail)); exact List.Mem.head _
              · rcases List.mem_cons.mp m2 with rfl | m3
                · (iterate 13 (apply List.Mem.tail)); exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
                · exact False.elim (List.not_mem_nil m3)) (fun _ m => m) hbl_eq) ?_
      have h_b1 : nB₁ + 6 < yL₁ ∧ maxNumVarSO eb₁ < yL₁ ∧ maxNumVarSO stB₁ < yL₁ :=
        ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hyL₁,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hyL₁,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hyL₁⟩
      have h_s1 : sB₁ + span < ZT₁ ∧ maxStrVarSO eb₁ < ZT₁ ∧ maxStrVarSO stB₁ < ZT₁ :=
        ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZT₁,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZT₁,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hZT₁⟩
      have h_b2 : nB₂ + 6 < yL₂ ∧ maxNumVarSO eb₂ < yL₂ ∧ maxNumVarSO stB₂ < yL₂ :=
        ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hyL₂,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hyL₂,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hyL₂⟩
      have h_s2 : sB₂ + span < ZT₂ ∧ maxStrVarSO eb₂ < ZT₂ ∧ maxStrVarSO stB₂ < ZT₂ :=
        ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZT₂,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZT₂,
         Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hZT₂⟩
      clear hyL₁ hZT₁ hyL₂ hZT₂
      let Γcore : List SOForm :=
        [.s0 (.eq (.var yL₁) (.var yL₂)),
         applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)]
           (.exStr (sB₁ + 1) tW₁ (.and (.s0 (lrnRowCopyForm (nB₁ + 3) (sB₁ + 1) sB₁ tW₁ .zero)) eb₁)),
         applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)]
           (.exStr (sB₂ + 1) tW₂ (.and (.s0 (lrnRowCopyForm (nB₂ + 3) (sB₂ + 1) sB₂ tW₂ .zero)) eb₂)),
         applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)] stB₁,
         applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)] stB₂] ++ Γeq
      obtain ⟨x, hx_y1, hx_y2, hx_n1, hx_n2, hx_g, hx_out⟩ :
          ∃ x, yL₁ < x ∧ yL₂ < x ∧ nB₁ + 6 < x ∧ nB₂ + 6 < x ∧ maxNumList Γcore < x ∧
            maxNumVarSO (.s0 (binEqForm out₁ out₂ vj)) < x :=
        ⟨max (max yL₁ yL₂) (max (nB₁ + 6) (max (nB₂ + 6) (max (maxNumList Γcore)
          (maxNumVarSO (.s0 (binEqForm out₁ out₂ vj)))))) + 1,
         by omega, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨vj', hvj'⟩ : ∃ vj', x < vj' := ⟨x + 1, by omega⟩
      obtain ⟨ys, hys⟩ : ∃ ys, vj' < ys := ⟨vj' + 1, by omega⟩
      let rowsEq : SigmaB0Form :=
        .or (.lt (.var yL₁) (.var x))
          (.bAll vj' (.add tW₁ tW₂)
            (.iff (.and (.lt (.var vj') tW₁) (.mem (.add (.mul (.var x) tW₁) (.var vj')) ZT₁))
                  (.and (.lt (.var vj') tW₂) (.mem (.add (.mul (.var x) tW₂) (.var vj')) ZT₂))))
      have hrowsEq_sem : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
          satSigmaB0 ρ σ rowsEq = true ↔
            (ρ yL₁ < ρ x ∨ binWordToNat (extractRow (σ ZT₁) (tW₁.eval ρ σ) (ρ x)) =
              binWordToNat (extractRow (σ ZT₂) (tW₂.eval ρ σ) (ρ x))) := fun ρ σ => by
        dsimp only [rowsEq]
        simp only [satSigmaB0, Bool.or_eq_true, List.all_eq_true, List.mem_range, satSigmaB0_iff,
          beq_iff_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
          updateEnv_ne _ _ (show x ≠ vj' by omega)]
        apply or_congr decide_eq_true_iff
        have htb : ∀ (ZT W s j : Nat) (w : List Bool),
            (binWordToNat (extractRow w W s)).testBit j =
              (decide (j < W) && OracleCircuit.lookup w (s * W + j)) := fun _ W s j w => by
          rw [testBit_binWordToNat]; dsimp only [extractRow]; rw [lookup_tab]
        have hf1 (j) : NumTerm.evalLen (updateEnv ρ vj' j) (fun X => (σ X).length) tW₁ =
            NumTerm.evalLen ρ (fun X => (σ X).length) tW₁ := eval_update_fresh vj' j ρ σ tW₁ (by rw [htW₁_mv]; omega)
        have hf2 (j) : NumTerm.evalLen (updateEnv ρ vj' j) (fun X => (σ X).length) tW₂ =
            NumTerm.evalLen ρ (fun X => (σ X).length) tW₂ := eval_update_fresh vj' j ρ σ tW₂ (by rw [htW₂_mv]; omega)
        constructor
        · intro hall; apply Nat.eq_of_testBit_eq; intro j
          rw [htb 0 _ _ j _, htb 0 _ _ j _]
          rcases Nat.lt_or_ge j (tW₁.eval ρ σ + tW₂.eval ρ σ) with hlt | hge
          · have hj := Bool.eq_iff_iff.mp (hall j hlt); rw [hf1 j, hf2 j] at hj
            exact Bool.eq_iff_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hj)
          · dsimp only [NumTerm.eval] at hge
            rw [decide_eq_false (by omega : ¬j < NumTerm.evalLen ρ (fun X => (σ X).length) tW₁),
              decide_eq_false (by omega : ¬j < NumTerm.evalLen ρ (fun X => (σ X).length) tW₂)]; rfl
        · intro heq j _; have h := congrArg (fun n => n.testBit j) heq
          rw [htb 0 _ _ j _, htb 0 _ _ j _] at h; rw [hf1 j, hf2 j]
          exact Bool.eq_iff_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using Bool.eq_iff_iff.mp h)
      have hbase : V1SOProof Γcore [substNumSO x .zero (.s0 rowsEq)] :=
        v1_pv1Eval_u_lrn_base base step0 step1 bound in₁ in₂ nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x rowsEq
          hp1 hp2 (by omega) h_s1.1 h_s2.1 h_b1.2.1 h_s1.2.1 h_b2.2.1 h_s2.2.1 hIn₁ hIn₂ hrowsEq_sem
          fun Z0₁ Z0₂ h11 h12 h21 h22 => v1_pv1FuncEval_unique base (fun j => in₁ j.succ) (fun j => in₂ j.succ)
            Z0₁ Z0₂ (nB₁ + 6) (sB₁ + 8) (nB₂ + 6) (sB₂ + 8) vj (by omega) (by omega) h11 h12 h21 h22
      have hys1 : maxNumVarSO (applyOps [.inr (sB₁, ZT₁), .inl (nB₁, .var yL₁)] stB₁) < ys :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList (List.mem_append_left _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) hx_g)
          (Nat.lt_trans hvj' hys)
      have hys2 : maxNumVarSO (applyOps [.inr (sB₂, ZT₂), .inl (nB₂, .var yL₂)] stB₂) < ys :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList (List.mem_append_left _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) hx_g)
          (Nat.lt_trans hvj' hys)
      have hstep : V1SOProof (substNumSO x (.var ys) (.s0 rowsEq) :: Γcore)
          [substNumSO x (.add (.var ys) .one) (.s0 rowsEq)] :=
        v1_pv1Eval_u_lrn_step base step0 step1 bound in₁ in₂ nB₁ sB₁ yL₁ ZT₁ nB₂ sB₂ yL₂ ZT₂ vj x ys rowsEq
          hp1 hp2 (by omega) (by omega) (by omega) h_s1.1 h_s2.1 h_b1.2.2 hys1 h_s1.2.2 h_b2.2.2 hys2 h_s2.2.2
          hIn₁ hIn₂ hrowsEq_sem
          (fun ZC₁ ZC₂ ZB₁ ZB₂ ha hb hc hd => v1_pv1FuncEval_unique bound (Fin.cases ZC₁ fun j => in₁ j.succ)
            (Fin.cases ZC₂ fun j => in₂ j.succ) ZB₁ ZB₂ (nB₁ + 6) (sB₁ + 8) (nB₂ + 6) (sB₂ + 8) vj
            (Nat.succ_pos _) (Nat.succ_pos _) ha hb hc hd)
          (fun b ZC₁ ZP₁ ZS₁ ZC₂ ZP₂ ZS₂ ha hb hc hd => match b with
            | false => v1_pv1FuncEval_unique step0
                (Fin.cases ZC₁ (Fin.cases ZP₁ fun j : Fin k => in₁ j.succ))
                (Fin.cases ZC₂ (Fin.cases ZP₂ fun j : Fin k => in₂ j.succ)) ZS₁ ZS₂
                (nB₁ + 6) (sB₁ + 8) (nB₂ + 6) (sB₂ + 8) vj (Nat.succ_pos _) (Nat.succ_pos _) ha hb hc hd
            | true => v1_pv1FuncEval_unique step1
                (Fin.cases ZC₁ (Fin.cases ZP₁ fun j : Fin k => in₁ j.succ))
                (Fin.cases ZC₂ (Fin.cases ZP₂ fun j : Fin k => in₂ j.succ)) ZS₁ ZS₂
                (nB₁ + 6) (sB₁ + 8) (nB₂ + 6) (sB₂ + 8) vj (Nat.succ_pos _) (Nat.succ_pos _) ha hb hc hd)
      have hmax_r : maxNumVarSO (.s0 rowsEq) < ys := by
        dsimp only [rowsEq, SigmaB0Form.iff, SigmaB0Form.imp, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]
        rw [htW₁_mv, htW₂_mv]; omega
      have hΓcore_lt : ∀ γ ∈ Γcore, maxNumVarSO γ < ys :=
        fun _ m => Nat.lt_trans (Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) hx_g) (Nat.lt_trans hvj' hys)
      have hind := V1SOProof.indSigma11b (Γ := Γcore) (Δ := []) x ys (.var yL₁) (.s0 rowsEq) rfl rfl
        ⟨hmax_r, hΓcore_lt, fun _ m => False.elim (List.not_mem_nil m)⟩ hbase hstep
      refine v1_cut1L (substNumSO x (.var yL₁) (.s0 rowsEq)) (.weaken (fun _ mg => by
            dsimp only [Γcore] at mg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mg
            rcases mg with (rfl | rfl | rfl | rfl | rfl) | mR
            · exact List.Mem.head _
            · (iterate 9 (apply List.Mem.tail)); exact List.Mem.head _
            · (iterate 3 (apply List.Mem.tail)); exact List.Mem.head _
            · (iterate 7 (apply List.Mem.tail)); exact List.Mem.head _
            · exact List.Mem.tail _ (List.Mem.head _)
            · (iterate 14 (apply List.Mem.tail)); exact mR) (fun _ m => m) hind) ?_
      refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound in₁ out₁ nB₁ sB₁ yL₁ ZT₁ hp1
        (Nat.lt_trans (by omega) h_b1.1) h_s1.1 hIn₁ ho₁ fun ZR₁ => ?_)
        (by (iterate 9 (apply List.Mem.tail)); exact List.Mem.head _)
      refine v1_focusL (v1_lrn_rowFin_elim base step0 step1 bound in₂ out₂ nB₂ sB₂ yL₂ ZT₂ hp2
        (Nat.lt_trans (by omega) h_b2.1) h_s2.1 hIn₂ ho₂ fun ZR₂ => ?_)
        (by (iterate 6 (apply List.Mem.tail)); exact List.Mem.head _)
      have hfin := v1_s0_1 (Γ := [rowsEq.substNum x (.var yL₁), .eq (.var yL₁) (.var yL₂),
          .eq (.len ZR₁) tW₁, lrnRowCopyForm (nB₁ + 3) ZR₁ ZT₁ tW₁ (.var yL₁), binEqForm out₁ ZR₁ (nB₁ + 4),
          .eq (.len ZR₂) tW₂, lrnRowCopyForm (nB₂ + 3) ZR₂ ZT₂ tW₂ (.var yL₂), binEqForm out₂ ZR₂ (nB₂ + 4)])
        (d := binEqForm out₁ out₂ vj) fun ρ σ hall => by
          simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
          obtain ⟨hr, hy, hl1, hc1, hb1, hl2, hc2, hb2, _⟩ := hall
          dsimp only [satSigmaB0] at hy hl1 hl2; rw [decide_eq_true_eq] at hy hl1 hl2
          rw [sat_binEqForm, decide_eq_true_eq] at hb1 hb2 ⊢
          rw [satSigmaB0_substNum, hrowsEq_sem, updateEnv_same, updateEnv_ne _ _ (by omega : yL₁ ≠ x),
            eval_update_fresh x _ ρ σ tW₁ (by rw [htW₁_mv]; omega),
            eval_update_fresh x _ ρ σ tW₂ (by rw [htW₂_mv]; omega)] at hr
          have hr' := hr.elim (fun h => absurd h (Nat.lt_irrefl _)) id
          have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hl1 (by rw [htW₁_mv]; omega)
            (by simp [hasNumVarTerm]; omega) hc1
          have he2 := binWordToNat_eq_extractRow_of_rowCopy rfl hl2 (by rw [htW₂_mv]; omega)
            (by simp [hasNumVarTerm]; omega) hc2
          dsimp only [NumTerm.eval, NumTerm.evalLen] at hy he1 he2; rw [hb1, hb2, he1, he2, ← hy]; exact hr'
      exact .weaken (fun _ mg => by
          simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (fun _ m => m) hfin
  | _, .oracleF hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _, .oracleG hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hb

end PNP.RSUVIsomorphism
