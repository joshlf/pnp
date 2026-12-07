/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLGraphPacking
import PNP.VLAndVNLMachineCore

/-!
# Converse Characterizations: `InL → VL` & `InNL → VNL`

This module proves the converse definability directions of the Cook–Nguyen (2010, Chapter IX)
characterizations of `VL` (`L`) and `VNL` (`NL`):

1. **`Σ^B_0` Configuration-Graph Encoding of `LSMachine` & `NLMachine`:**
   Encodes the mixed-radix register bound `B = (|X| + 2)^k`, powers `B^j`, configuration count
   `V = progLen * B^r`, program counter `pcOf`, register extraction `decodeRegs`, all twelve
   `LSInstr` operations, and `NLInstr.nondetBranch` directly as `Σ^B_0` formulas over input string
   variable `0`, proving exact standard-model agreement with `lsStepCfg` and `nlStep`.
2. **Converse Definability Theorems:**
   Combines the `Σ^B_0` machine-graph encodings with `vl_pack_path_proof` and `vnl_pack_conn_proof`
   from `PNP.VLAndVNLGraphPacking` to prove
   `inL_to_provablyDefinesLang_vl : ∀ L, InL L → ProvablyDefinesLangCN .vl L` and
   `inNL_to_provablyDefinesLang_vnl : ∀ L, InNL L → ProvablyDefinesLangCN .vnl L`.

All definitions and proofs use only Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

private theorem evalLen_numConst_char (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k :=
  numConst_evalLen ρ L k

private theorem maxVar_numConst_char (k : Nat) : (numConst k).maxVar = 0 :=
  numConst_maxVar k

private theorem eval_numConst_char (k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (numConst k).eval ρ σ = k :=
  numConst_eval ρ σ k

private theorem numTerm_eval_zero (ρ : Nat → Nat) (σ : Nat → Word) :
    NumTerm.zero.eval ρ σ = 0 := rfl
private theorem numTerm_eval_one (ρ : Nat → Nat) (σ : Nat → Word) :
    NumTerm.one.eval ρ σ = 1 := rfl
private theorem numTerm_eval_var (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat) :
    (NumTerm.var x).eval ρ σ = ρ x := rfl
private theorem numTerm_eval_len (ρ : Nat → Nat) (σ : Nat → Word) (U : Nat) :
    (NumTerm.len U).eval ρ σ = (σ U).length := rfl
private theorem numTerm_eval_add (ρ : Nat → Nat) (σ : Nat → Word) (a b : NumTerm) :
    (NumTerm.add a b).eval ρ σ = a.eval ρ σ + b.eval ρ σ := rfl
private theorem numTerm_eval_mul (ρ : Nat → Nat) (σ : Nat → Word) (a b : NumTerm) :
    (NumTerm.mul a b).eval ρ σ = a.eval ρ σ * b.eval ρ σ := rfl

private theorem mul_add_lt_char (t v a b : Nat) (ht : t < b) (hv : v < a) :
    t * a + v < b * a := by
  have h1 : (t + 1) * a ≤ b * a := Nat.mul_le_mul_right a ht
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-! ## Section 2: `Σ^B_0` Encoding of `LSMachine` and `NLMachine` Configuration Graphs -/

/-- Closed polynomial `NumTerm` computing `t ^ k`. -/
def powNumTerm (t : NumTerm) : Nat → NumTerm
  | 0 => .one
  | k + 1 => .mul (powNumTerm t k) t

/-- `powNumTerm` evaluates to `(t.eval ρ σ) ^ k`. -/
theorem powNumTerm_eval (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ k, (powNumTerm t k).eval ρ σ = (t.eval ρ σ) ^ k
  | 0 => rfl
  | k + 1 => by
      change (powNumTerm t k).eval ρ σ * t.eval ρ σ = (t.eval ρ σ) ^ (k + 1)
      rw [powNumTerm_eval t ρ σ k, Nat.pow_succ]

/-- `powNumTerm` preserves `maxVar = 0`. -/
theorem powNumTerm_maxVar (t : NumTerm) (ht : t.maxVar = 0) :
    ∀ k, (powNumTerm t k).maxVar = 0
  | 0 => rfl
  | k + 1 => by dsimp only [powNumTerm, NumTerm.maxVar]; rw [powNumTerm_maxVar t ht k, ht]; rfl

/-- `powNumTerm` preserves absence of string variable `U`. -/
theorem powNumTerm_hasStrVar (t : NumTerm) (U : Nat) (ht : t.hasStrVar U = false) :
    ∀ k, (powNumTerm t k).hasStrVar U = false
  | 0 => rfl
  | k + 1 => by dsimp only [powNumTerm, NumTerm.hasStrVar]; simp [powNumTerm_hasStrVar t U ht k, ht]

/-- `NumTerm` computing register bound `B = (|X| + 2)^k`. -/
def lsBTerm (k : Nat) : NumTerm :=
  powNumTerm (.add (.len 0) (numConst 2)) k

/-- `NumTerm` computing `B ^ j = ((|X| + 2)^k)^j`. -/
def lsPowBTerm (k j : Nat) : NumTerm :=
  powNumTerm (lsBTerm k) j

/-- `NumTerm` computing configuration-space size `V = progLen * B ^ r`. -/
def lsVTerm (progLen r k : Nat) : NumTerm :=
  .mul (numConst progLen) (lsPowBTerm k r)

private theorem lsBTerm_props (k : Nat) :
    (lsBTerm k).maxVar = 0 ∧ (∀ U, U ≠ 0 → (lsBTerm k).hasStrVar U = false) ∧
    (∀ ρ x, (lsBTerm k).eval ρ (singleStr x) = lsRegBound k x.length) := by
  refine ⟨powNumTerm_maxVar _ (by dsimp [numConst, NumTerm.maxVar]; rfl) k,
    fun U hU => powNumTerm_hasStrVar _ U (by dsimp [numConst, NumTerm.hasStrVar]; simp [hU.symm]) k,
    fun ρ x => by
      dsimp only [lsBTerm, lsRegBound]
      rw [powNumTerm_eval]
      congr 1⟩

private theorem lsPowBTerm_props (k j : Nat) :
    (lsPowBTerm k j).maxVar = 0 ∧ (∀ U, U ≠ 0 → (lsPowBTerm k j).hasStrVar U = false) ∧
    (∀ ρ x, (lsPowBTerm k j).eval ρ (singleStr x) = (lsRegBound k x.length) ^ j) := by
  have hb := lsBTerm_props k
  refine ⟨powNumTerm_maxVar _ hb.1 j, fun U hU => powNumTerm_hasStrVar _ U (hb.2.1 U hU) j,
    fun ρ x => by dsimp only [lsPowBTerm]; rw [powNumTerm_eval, hb.2.2]⟩

private theorem lsVTerm_props (progLen r k : Nat) :
    (lsVTerm progLen r k).maxVar = 0 ∧ (∀ U, U ≠ 0 → (lsVTerm progLen r k).hasStrVar U = false) ∧
    (∀ ρ x, (lsVTerm progLen r k).eval ρ (singleStr x) = lsConfigCount progLen r k x.length) := by
  have hp := lsPowBTerm_props k r
  refine ⟨by dsimp only [lsVTerm, NumTerm.maxVar]; rw [maxVar_numConst_char, hp.1]; rfl,
    fun U hU => by dsimp only [lsVTerm, NumTerm.hasStrVar]; simp [numConst_hasStrVar U progLen, hp.2.1 U hU],
    fun ρ x => by
      dsimp only [lsVTerm, lsConfigCount, NumTerm.eval, NumTerm.evalLen]
      rw [evalLen_numConst_char, show (lsPowBTerm k r).evalLen ρ (fun U => (singleStr x U).length) =
        (lsPowBTerm k r).eval ρ (singleStr x) from rfl, hp.2.2]⟩

/-- `Σ^B_0` formula asserting `pcOf B r c = pcVal`. -/
def pcIsForm (r k : Nat) (cT : NumTerm) (pcVal : Nat) : SigmaB0Form :=
  let remV := cT.maxVar + 1
  .bEx remV (lsPowBTerm k r)
    (.eq cT (.add (.mul (numConst pcVal) (lsPowBTerm k r)) (.var remV)))

private theorem sat_pcIsForm (r k pcVal : Nat) (cT : NumTerm) (ρ : Nat → Nat) (x : Word) :
    satSigmaB0 ρ (singleStr x) (pcIsForm r k cT pcVal) =
      decide (pcOf (lsRegBound k x.length) r (cT.eval ρ (singleStr x)) = pcVal) := by
  let B := lsRegBound k x.length
  have hB : 0 < B := lsRegBound_pos k x.length
  have hBr : 0 < B ^ r := Nat.pow_pos hB
  have hp := lsPowBTerm_props k r
  let remV := cT.maxVar + 1
  dsimp only [pcIsForm, satSigmaB0]
  rw [hp.2.2 ρ x]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨rem, hrem, heq⟩
    have hc : cT.eval (updateEnv ρ remV rem) (singleStr x) = cT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt remV rem ρ (singleStr x) cT (by dsimp [remV]; omega)
    rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hc, eval_numConst_char,
        hp.2.2, updateEnv_same] at heq
    dsimp only [pcOf]
    rw [heq, Nat.mul_comm pcVal (B ^ r), Nat.mul_add_div hBr, Nat.div_eq_of_lt hrem, Nat.add_zero]
  · intro hpc
    refine ⟨cT.eval ρ (singleStr x) % B ^ r, Nat.mod_lt _ hBr, ?_⟩
    have hc : cT.eval (updateEnv ρ remV (cT.eval ρ (singleStr x) % B ^ r)) (singleStr x) =
        cT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt remV _ ρ (singleStr x) cT (by dsimp [remV]; omega)
    rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hc, eval_numConst_char,
        hp.2.2, updateEnv_same, ← hpc]
    dsimp only [pcOf]; rw [Nat.mul_comm (cT.eval ρ (singleStr x) / B ^ r) (B ^ r)]
    exact (Nat.div_add_mod _ _).symm

/-- `Σ^B_0` formula asserting `valT = decodeRegs B r c j` for `c < V`. -/
def regIsForm (progLen r k : Nat) (cT : NumTerm) (j : Nat) (valT : NumTerm) : SigmaB0Form :=
  if j < r then
    let hiV := max cT.maxVar valT.maxVar + 1
    let loV := hiV + 1
    .and (.lt valT (lsBTerm k))
      (.bEx hiV (lsVTerm progLen r k)
        (.bEx loV (lsPowBTerm k j)
          (.eq cT (.add (.mul (.add (.mul (.var hiV) (lsBTerm k)) valT) (lsPowBTerm k j)) (.var loV)))))
  else .eq valT .zero

private theorem sat_regIsForm (progLen r k j : Nat) (cT valT : NumTerm) (ρ : Nat → Nat) (x : Word)
    (hc_lt : cT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length) :
    satSigmaB0 ρ (singleStr x) (regIsForm progLen r k cT j valT) =
      decide (valT.eval ρ (singleStr x) = decodeRegs (lsRegBound k x.length) r (cT.eval ρ (singleStr x)) j) := by
  let B := lsRegBound k x.length
  let V := lsConfigCount progLen r k x.length
  have hB : 0 < B := lsRegBound_pos k x.length
  have hBj : 0 < B ^ j := Nat.pow_pos hB
  have hb := lsBTerm_props k; have hp := lsPowBTerm_props k j; have hv := lsVTerm_props progLen r k
  dsimp only [regIsForm, decodeRegs]
  split_ifs with hj
  · let hiV := max cT.maxVar valT.maxVar + 1; let loV := hiV + 1
    dsimp only [satSigmaB0]
    rw [hb.2.2, hv.2.2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hval_lt, hi, _, lo, hlo, heq⟩
      have hlo' : lo < B ^ j := by rw [hp.2.2] at hlo; exact hlo
      have hc1 : cT.eval (updateEnv (updateEnv ρ hiV hi) loV lo) (singleStr x) = cT.eval ρ (singleStr x) := by
        rw [numTerm_eval_update_gt loV _ _ _ cT (by dsimp [loV, hiV]; omega),
            numTerm_eval_update_gt hiV _ _ _ cT (by dsimp [hiV]; omega)]
      have hv1 : valT.eval (updateEnv (updateEnv ρ hiV hi) loV lo) (singleStr x) = valT.eval ρ (singleStr x) := by
        rw [numTerm_eval_update_gt loV _ _ _ valT (by dsimp [loV, hiV]; omega),
            numTerm_eval_update_gt hiV _ _ _ valT (by dsimp [hiV]; omega)]
      rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_add, numTerm_eval_mul,
          numTerm_eval_var, numTerm_eval_var, hc1, hv1, hb.2.2, hp.2.2,
          updateEnv_ne _ _ (by dsimp [loV]; omega), updateEnv_same, updateEnv_same] at heq
      rw [heq, Nat.mul_comm (hi * B + valT.eval ρ (singleStr x)) (B ^ j),
          Nat.mul_add_div hBj, Nat.div_eq_of_lt hlo', Nat.add_zero,
          Nat.mul_comm hi B, Nat.mul_add_mod, Nat.mod_eq_of_lt hval_lt]
    · intro heq_val
      have hval_lt : valT.eval ρ (singleStr x) < B := by rw [heq_val]; exact Nat.mod_lt _ hB
      refine ⟨hval_lt, cT.eval ρ (singleStr x) / B ^ j / B, ?_,
        cT.eval ρ (singleStr x) % B ^ j, ?_, ?_⟩
      · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hc_lt
      · rw [hp.2.2]; exact Nat.mod_lt _ hBj
      · have hc1 : cT.eval (updateEnv (updateEnv ρ hiV (cT.eval ρ (singleStr x) / B ^ j / B))
            loV (cT.eval ρ (singleStr x) % B ^ j)) (singleStr x) = cT.eval ρ (singleStr x) := by
          rw [numTerm_eval_update_gt loV _ _ _ cT (by dsimp [loV, hiV]; omega),
              numTerm_eval_update_gt hiV _ _ _ cT (by dsimp [hiV]; omega)]
        have hv1 : valT.eval (updateEnv (updateEnv ρ hiV (cT.eval ρ (singleStr x) / B ^ j / B))
            loV (cT.eval ρ (singleStr x) % B ^ j)) (singleStr x) = valT.eval ρ (singleStr x) := by
          rw [numTerm_eval_update_gt loV _ _ _ valT (by dsimp [loV, hiV]; omega),
              numTerm_eval_update_gt hiV _ _ _ valT (by dsimp [hiV]; omega)]
        rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_add, numTerm_eval_mul,
            numTerm_eval_var, numTerm_eval_var, hc1, hv1, hb.2.2, hp.2.2,
            updateEnv_ne _ _ (by dsimp [loV]; omega), updateEnv_same, updateEnv_same, heq_val]
        have h1 := Nat.div_add_mod (cT.eval ρ (singleStr x) / B ^ j) B
        have h2 := Nat.div_add_mod (cT.eval ρ (singleStr x)) (B ^ j)
        rw [Nat.mul_comm _ B, h1, Nat.mul_comm _ (B ^ j), h2]
  · rfl

/-- `Σ^B_0` formula asserting `rT = xT % B` whenever `xT / B < qBound`. -/
def modBForm (k : Nat) (qBound xT rT : NumTerm) : SigmaB0Form :=
  let qV := max qBound.maxVar (max xT.maxVar rT.maxVar) + 1
  .and (.lt rT (lsBTerm k))
    (.bEx qV qBound (.eq xT (.add (.mul (.var qV) (lsBTerm k)) rT)))

private theorem sat_modBForm (k : Nat) (qBound xT rT : NumTerm) (ρ : Nat → Nat) (x : Word)
    (hq : xT.eval ρ (singleStr x) / lsRegBound k x.length < qBound.eval ρ (singleStr x)) :
    satSigmaB0 ρ (singleStr x) (modBForm k qBound xT rT) =
      decide (rT.eval ρ (singleStr x) = xT.eval ρ (singleStr x) % lsRegBound k x.length) := by
  let B := lsRegBound k x.length
  have hB : 0 < B := lsRegBound_pos k x.length
  have hb := lsBTerm_props k
  let qV := max qBound.maxVar (max xT.maxVar rT.maxVar) + 1
  dsimp only [modBForm, satSigmaB0]
  rw [hb.2.2]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hr_lt, q, _, heq⟩
    have hx1 : xT.eval (updateEnv ρ qV q) (singleStr x) = xT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt qV q ρ (singleStr x) xT (by dsimp [qV]; omega)
    have hr1 : rT.eval (updateEnv ρ qV q) (singleStr x) = rT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt qV q ρ (singleStr x) rT (by dsimp [qV]; omega)
    rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hx1, hr1, hb.2.2, updateEnv_same] at heq
    rw [heq, Nat.mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  · intro hr
    refine ⟨by rw [hr]; exact Nat.mod_lt _ hB, xT.eval ρ (singleStr x) / B, hq, ?_⟩
    have hx1 : xT.eval (updateEnv ρ qV (xT.eval ρ (singleStr x) / B)) (singleStr x) =
        xT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt qV _ ρ (singleStr x) xT (by dsimp [qV]; omega)
    have hr1 : rT.eval (updateEnv ρ qV (xT.eval ρ (singleStr x) / B)) (singleStr x) =
        rT.eval ρ (singleStr x) :=
      numTerm_eval_update_gt qV _ ρ (singleStr x) rT (by dsimp [qV]; omega)
    rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hx1, hr1, hb.2.2,
        updateEnv_same, hr, Nat.mul_comm _ B]
    exact (Nat.div_add_mod _ _).symm

/-- `Σ^B_0` formula comparing all `r` registers of `vT` against `regs'(j)` determined by
`upd j : Option (NumTerm → SigmaB0Form)` (leaving registers with `upd j = none` unchanged). -/
def regsMatchForm (progLen r k : Nat) (uT vT : NumTerm)
    (upd : Nat → Option (NumTerm → SigmaB0Form)) : SigmaB0Form :=
  let gV := max uT.maxVar vT.maxVar + 1
  (List.range r).foldr (fun j acc =>
    let clause := match upd j with
      | none => .bEx gV (lsBTerm k)
          (.and (regIsForm progLen r k uT j (.var gV)) (regIsForm progLen r k vT j (.var gV)))
      | some P => .bEx gV (lsBTerm k) (.and (regIsForm progLen r k vT j (.var gV)) (P (.var gV)))
    .and clause acc) (.const true)

private theorem sat_regsMatchForm (progLen r k : Nat) (uT vT : NumTerm)
    (upd : Nat → Option (NumTerm → SigmaB0Form)) (ρ : Nat → Nat) (x : Word)
    (hu_lt : uT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (hv_lt : vT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (target : Nat → Nat) (htarget : ValidRegs (lsRegBound k x.length) r target)
    (hupd : ∀ j < r, match upd j with
      | none => target j = decodeRegs (lsRegBound k x.length) r (uT.eval ρ (singleStr x)) j
      | some P => ∀ g < lsRegBound k x.length,
          satSigmaB0 (updateEnv ρ (max uT.maxVar vT.maxVar + 1) g) (singleStr x)
            (P (.var (max uT.maxVar vT.maxVar + 1))) = decide (g = target j)) :
    satSigmaB0 ρ (singleStr x) (regsMatchForm progLen r k uT vT upd) = true ↔
      ∀ j < r, decodeRegs (lsRegBound k x.length) r (vT.eval ρ (singleStr x)) j = target j := by
  let B := lsRegBound k x.length
  have hB : 0 < B := lsRegBound_pos k x.length
  have hb := lsBTerm_props k
  let gV := max uT.maxVar vT.maxVar + 1
  have hClause : ∀ j < r,
      satSigmaB0 ρ (singleStr x) (match upd j with
        | none => .bEx gV (lsBTerm k)
            (.and (regIsForm progLen r k uT j (.var gV)) (regIsForm progLen r k vT j (.var gV)))
        | some P => .bEx gV (lsBTerm k) (.and (regIsForm progLen r k vT j (.var gV)) (P (.var gV)))) = true ↔
        decodeRegs B r (vT.eval ρ (singleStr x)) j = target j := fun j hj => by
    have hu_g : ∀ g, uT.eval (updateEnv ρ gV g) (singleStr x) = uT.eval ρ (singleStr x) := fun g =>
      numTerm_eval_update_gt gV g ρ (singleStr x) uT (by dsimp [gV]; omega)
    have hv_g : ∀ g, vT.eval (updateEnv ρ gV g) (singleStr x) = vT.eval ρ (singleStr x) := fun g =>
      numTerm_eval_update_gt gV g ρ (singleStr x) vT (by dsimp [gV]; omega)
    have hSpec := hupd j hj
    cases hU : upd j with
    | none =>
        rw [hU] at hSpec
        dsimp only [satSigmaB0]; rw [hb.2.2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨g, _, h1, h2⟩
          rw [sat_regIsForm progLen r k j uT (.var gV) _ x (by rw [hu_g]; exact hu_lt), hu_g] at h1
          rw [sat_regIsForm progLen r k j vT (.var gV) _ x (by rw [hv_g]; exact hv_lt), hv_g] at h2
          have e1 : g = decodeRegs B r (uT.eval ρ (singleStr x)) j := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using of_decide_eq_true h1
          have e2 : g = decodeRegs B r (vT.eval ρ (singleStr x)) j := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using of_decide_eq_true h2
          exact e2.symm.trans (e1.trans hSpec.symm)
        · intro heq
          refine ⟨target j, (htarget j).1 hj, ?_, ?_⟩
          · rw [sat_regIsForm progLen r k j uT (.var gV) _ x (by rw [hu_g]; exact hu_lt), hu_g]
            exact decide_eq_true (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hSpec)
          · rw [sat_regIsForm progLen r k j vT (.var gV) _ x (by rw [hv_g]; exact hv_lt), hv_g]
            exact decide_eq_true (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using heq.symm)
    | some P =>
        rw [hU] at hSpec
        dsimp only [satSigmaB0]; rw [hb.2.2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨g, hg, h1, h2⟩
          rw [sat_regIsForm progLen r k j vT (.var gV) _ x (by rw [hv_g]; exact hv_lt), hv_g] at h1
          rw [hSpec g hg] at h2
          have e1 : g = decodeRegs B r (vT.eval ρ (singleStr x)) j := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using of_decide_eq_true h1
          have e2 : g = target j := of_decide_eq_true h2
          omega
        · intro heq
          refine ⟨target j, (htarget j).1 hj, ?_, ?_⟩
          · rw [sat_regIsForm progLen r k j vT (.var gV) _ x (by rw [hv_g]; exact hv_lt), hv_g]
            exact decide_eq_true (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using heq.symm)
          · rw [hSpec (target j) ((htarget j).1 hj)]; exact decide_eq_true rfl
  have hFold : ∀ l : List Nat, (∀ j ∈ l, j < r) →
      (satSigmaB0 ρ (singleStr x)
        (l.foldr (fun j acc =>
          let clause := match upd j with
            | none => .bEx gV (lsBTerm k)
                (.and (regIsForm progLen r k uT j (.var gV)) (regIsForm progLen r k vT j (.var gV)))
            | some P => .bEx gV (lsBTerm k) (.and (regIsForm progLen r k vT j (.var gV)) (P (.var gV)))
          .and clause acc) (.const true)) = true ↔
        ∀ j ∈ l, decodeRegs B r (vT.eval ρ (singleStr x)) j = target j) := fun l => by
    induction l with
    | nil => intro _; simp [satSigmaB0]
    | cons a tl ih =>
        intro hl
        dsimp only [List.foldr, satSigmaB0]
        rw [Bool.and_eq_true, hClause a (hl a (.head _)), ih (fun j hj => hl j (.tail _ hj))]
        exact ⟨fun ⟨ha, htl⟩ j hj => by rcases List.mem_cons.mp hj with rfl | hj'; exact ha; exact htl j hj',
          fun hall => ⟨hall a (.head _), fun j hj => hall j (.tail _ hj)⟩⟩
  dsimp only [regsMatchForm]
  rw [hFold (List.range r) (fun _ h => List.mem_range.mp h)]
  exact ⟨fun h j hj => h j (List.mem_range.mpr hj), fun h j hj => h j (List.mem_range.mp hj)⟩

private theorem cfg_eq_iff_pc_regs {B r u v : Nat} (hB : 0 < B) :
    v = u ↔ pcOf B r v = pcOf B r u ∧ ∀ j < r, decodeRegs B r v j = decodeRegs B r u j := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hpc, hreg⟩
    have hfn : decodeRegs B r v = decodeRegs B r u := by
      funext j; dsimp only [decodeRegs]
      split_ifs with hj
      · simpa [decodeRegs, hj] using hreg j hj
      · rfl
    rw [← encodeCfg_decode hB r v, ← encodeCfg_decode hB r u, hpc, hfn]

/-- `Σ^B_0` single-instruction transition relation for `LSInstr` at program counter `pc`. -/
def lsInstrStepForm (progLen r k pc : Nat) (ins : LSInstr) (uT vT : NumTerm) : SigmaB0Form :=
  let nextPC (nxt : Nat) : Nat := if nxt < progLen then nxt else pc
  let withRegUpd (nxt : Nat) (upd : Nat → Option (NumTerm → SigmaB0Form)) : SigmaB0Form :=
    .and (pcIsForm r k vT (nextPC nxt)) (regsMatchForm progLen r k uT vT upd)
  let sameRegs : SigmaB0Form := regsMatchForm progLen r k uT vT (fun _ => none)
  let base := max uT.maxVar vT.maxVar + 2
  .and (pcIsForm r k uT pc) <|
    match ins with
    | .setConst dst val nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          modBForm k (numConst (val + 1)) (numConst val) gT else none
    | .setLen dst nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          modBForm k (.add (.len 0) .one) (.len 0) gT else none
    | .copy dst src nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          regIsForm progLen r k uT src gT else none
    | .inc dst nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          let ra := max base gT.maxVar + 1
          .bEx ra (lsBTerm k)
            (.and (regIsForm progLen r k uT dst (.var ra))
              (modBForm k (numConst 2) (.add (.var ra) .one) gT)) else none
    | .dec dst nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          let ra := max base gT.maxVar + 1
          .bEx ra (lsBTerm k)
            (.and (regIsForm progLen r k uT dst (.var ra))
              (.or (.and (.eq (.var ra) .zero) (.eq gT .zero))
                   (.eq (.add gT .one) (.var ra)))) else none
    | .add dst a b nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          let ra := max base gT.maxVar + 1; let rb := ra + 1
          .bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (modBForm k (numConst 2) (.add (.var ra) (.var rb)) gT)))) else none
    | .mul dst a b nxt =>
        withRegUpd nxt fun j => if j = dst then some fun gT =>
          let ra := max base gT.maxVar + 1; let rb := ra + 1
          .bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (modBForm k (lsBTerm k) (.mul (.var ra) (.var rb)) gT)))) else none
    | .divMod dstQ dstR a b nxt =>
        let qPred (gT : NumTerm) : SigmaB0Form :=
          let ra := max base gT.maxVar + 1; let rb := ra + 1; let rem := rb + 1
          .bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (.or (.and (.eq (.var rb) .zero) (.eq gT .zero))
                  (.and (.lt .zero (.var rb))
                    (.bEx rem (.var rb)
                      (.eq (.var ra) (.add (.mul gT (.var rb)) (.var rem)))))))))
        let rPred (gT : NumTerm) : SigmaB0Form :=
          let ra := max base gT.maxVar + 1; let rb := ra + 1; let q := rb + 1
          .bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (.or (.and (.eq (.var rb) .zero) (.eq gT .zero))
                  (.and (.lt gT (.var rb))
                    (.bEx q (lsBTerm k)
                      (.eq (.var ra) (.add (.mul (.var q) (.var rb)) gT))))))))
        withRegUpd nxt fun j =>
          if j = dstR then some rPred else if j = dstQ then some qPred else none
    | .branchEq a b nEq nNe =>
        let ra := base; let rb := base + 1
        .and sameRegs
          (.bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (.or (.and (.eq (.var ra) (.var rb)) (pcIsForm r k vT (nextPC nEq)))
                     (.and (.neg (.eq (.var ra) (.var rb))) (pcIsForm r k vT (nextPC nNe))))))))
    | .branchLt a b nLt nGe =>
        let ra := base; let rb := base + 1
        .and sameRegs
          (.bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra))
              (.and (regIsForm progLen r k uT b (.var rb))
                (.or (.and (.lt (.var ra) (.var rb)) (pcIsForm r k vT (nextPC nLt)))
                     (.and (.neg (.lt (.var ra) (.var rb))) (pcIsForm r k vT (nextPC nGe))))))))
    | .branchInput idxReg n1 n0 =>
        let ra := base
        .and sameRegs
          (.bEx ra (lsBTerm k)
            (.and (regIsForm progLen r k uT idxReg (.var ra))
              (.or (.and (.mem (.var ra) 0) (pcIsForm r k vT (nextPC n1)))
                   (.and (.neg (.mem (.var ra) 0)) (pcIsForm r k vT (nextPC n0))))))
    | .halt _ => .eq vT uT

/-- `Σ^B_0` single-instruction transition relation for `NLInstr` at program counter `pc`. -/
def nlInstrStepForm (progLen r k pc : Nat) (ins : NLInstr) (uT vT : NumTerm) : SigmaB0Form :=
  match ins with
  | .det i => lsInstrStepForm progLen r k pc i uT vT
  | .nondetBranch n1 n2 =>
      let p1 := if n1 < progLen then n1 else pc
      let p2 := if n2 < progLen then n2 else pc
      .and (pcIsForm r k uT pc)
        (.and (regsMatchForm progLen r k uT vT (fun _ => none))
          (.or (pcIsForm r k vT p1) (pcIsForm r k vT p2)))

private theorem pcIsForm_hasStrVar (r k pcVal U : Nat) (cT : NumTerm)
    (hU : U ≠ 0) (hc : cT.hasStrVar U = false) :
    (pcIsForm r k cT pcVal).hasStrVar U = false := by
  dsimp only [pcIsForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hc, numConst_hasStrVar U pcVal, (lsPowBTerm_props k r).2.1 U hU]

private theorem regIsForm_hasStrVar (progLen r k j U : Nat) (cT valT : NumTerm)
    (hU : U ≠ 0) (hc : cT.hasStrVar U = false) (hv : valT.hasStrVar U = false) :
    (regIsForm progLen r k cT j valT).hasStrVar U = false := by
  dsimp only [regIsForm]; split_ifs
  · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    simp [hc, hv, (lsBTerm_props k).2.1 U hU, (lsVTerm_props progLen r k).2.1 U hU,
      (lsPowBTerm_props k j).2.1 U hU]
  · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hv]

private theorem modBForm_hasStrVar (k U : Nat) (qB xT rT : NumTerm)
    (hU : U ≠ 0) (hq : qB.hasStrVar U = false) (hx : xT.hasStrVar U = false)
    (hr : rT.hasStrVar U = false) : (modBForm k qB xT rT).hasStrVar U = false := by
  dsimp only [modBForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hq, hx, hr, (lsBTerm_props k).2.1 U hU]

private theorem regsMatchForm_hasStrVar (progLen r k U : Nat) (uT vT : NumTerm)
    (upd : Nat → Option (NumTerm → SigmaB0Form))
    (hU : U ≠ 0) (hu : uT.hasStrVar U = false) (hv : vT.hasStrVar U = false)
    (hupd : ∀ j < r, ∀ P, upd j = some P → ∀ gT, gT.hasStrVar U = false → (P gT).hasStrVar U = false) :
    (regsMatchForm progLen r k uT vT upd).hasStrVar U = false := by
  have hFold : ∀ l : List Nat, (∀ j ∈ l, j < r) →
      (l.foldr (fun j acc =>
        let gV := max uT.maxVar vT.maxVar + 1
        let clause : SigmaB0Form := match upd j with
          | none => .bEx gV (lsBTerm k)
              (.and (regIsForm progLen r k uT j (.var gV)) (regIsForm progLen r k vT j (.var gV)))
          | some P => .bEx gV (lsBTerm k) (.and (regIsForm progLen r k vT j (.var gV)) (P (.var gV)))
        SigmaB0Form.and clause acc) (SigmaB0Form.const true)).hasStrVar U = false := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro hl
        dsimp only [List.foldr, SigmaB0Form.hasStrVar]
        rw [ih (fun j hj => hl j (.tail _ hj)), Bool.or_false]
        cases hA : upd a with
        | none =>
            dsimp only [SigmaB0Form.hasStrVar]
            simp [(lsBTerm_props k).2.1 U hU, regIsForm_hasStrVar progLen r k a U uT (.var _) hU hu rfl,
              regIsForm_hasStrVar progLen r k a U vT (.var _) hU hv rfl]
        | some P =>
            dsimp only [SigmaB0Form.hasStrVar]
            simp [(lsBTerm_props k).2.1 U hU, regIsForm_hasStrVar progLen r k a U vT (.var _) hU hv rfl,
              hupd a (hl a (.head _)) P hA (.var _) rfl]
  exact hFold (List.range r) (fun _ h => List.mem_range.mp h)

private theorem lsInstrStepForm_hasStrVar (progLen r k pc U : Nat) (ins : LSInstr) (uT vT : NumTerm)
    (hU : U ≠ 0) (hu : uT.hasStrVar U = false) (hv : vT.hasStrVar U = false) :
    (lsInstrStepForm progLen r k pc ins uT vT).hasStrVar U = false := by
  have hB := (lsBTerm_props k).2.1 U hU
  have hpcU := pcIsForm_hasStrVar r k pc U uT hU hu
  have hpcV : ∀ n, (pcIsForm r k vT n).hasStrVar U = false := fun n => pcIsForm_hasStrVar r k n U vT hU hv
  have hregU : ∀ j g, g.hasStrVar U = false → (regIsForm progLen r k uT j g).hasStrVar U = false :=
    fun j g hg => regIsForm_hasStrVar progLen r k j U uT g hU hu hg
  have hsame := regsMatchForm_hasStrVar progLen r k U uT vT (fun _ => none) hU hu hv (fun _ _ _ h => nomatch h)
  cases ins <;> dsimp only [lsInstrStepForm, SigmaB0Form.hasStrVar] <;> simp only [hpcU, Bool.false_or]
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    exact modBForm_hasStrVar k U _ _ g hU (numConst_hasStrVar U _) (numConst_hasStrVar U _) hg
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    exact modBForm_hasStrVar k U _ _ g hU (by dsimp [NumTerm.hasStrVar]; simp [hU.symm])
      (by dsimp [NumTerm.hasStrVar]; exact decide_eq_false hU.symm) hg
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    exact hregU _ g hg
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    dsimp only [SigmaB0Form.hasStrVar]
    simp [hB, hregU _ (.var _) rfl,
      modBForm_hasStrVar k U _ (.add (.var _) .one) g hU (numConst_hasStrVar U 2) rfl hg]
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hB, hregU _ (.var _) rfl, hg]
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    dsimp only [SigmaB0Form.hasStrVar]
    simp [hB, hregU _ (.var _) rfl,
      modBForm_hasStrVar k U _ (.add (.var _) (.var _)) g hU (numConst_hasStrVar U 2) rfl hg]
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg; split_ifs at hP; injection hP with hP; subst hP
    dsimp only [SigmaB0Form.hasStrVar]
    simp [hB, hregU _ (.var _) rfl,
      modBForm_hasStrVar k U _ (.mul (.var _) (.var _)) g hU hB rfl hg]
  · refine Bool.or_eq_false_iff.mpr ⟨hpcV _, regsMatchForm_hasStrVar _ _ _ _ _ _ _ hU hu hv ?_⟩
    intro j _ P hP g hg
    split_ifs at hP
    · injection hP with hP; subst hP
      dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hB, hregU _ (.var _) rfl, hg]
    · injection hP with hP; subst hP
      dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hB, hregU _ (.var _) rfl, hg]
  · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hsame, hB, hregU _ (.var _) rfl, hpcV]
  · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hsame, hB, hregU _ (.var _) rfl, hpcV]
  · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hsame, hB, hregU _ (.var _) rfl, hpcV, hU.symm]
  · simp [hu, hv]

private theorem nlInstrStepForm_hasStrVar (progLen r k pc U : Nat) (ins : NLInstr) (uT vT : NumTerm)
    (hU : U ≠ 0) (hu : uT.hasStrVar U = false) (hv : vT.hasStrVar U = false) :
    (nlInstrStepForm progLen r k pc ins uT vT).hasStrVar U = false := by
  cases ins with
  | det i => exact lsInstrStepForm_hasStrVar progLen r k pc U i uT vT hU hu hv
  | nondetBranch n1 n2 =>
      dsimp only [nlInstrStepForm, SigmaB0Form.hasStrVar]
      simp [pcIsForm_hasStrVar r k _ U uT hU hu, pcIsForm_hasStrVar r k _ U vT hU hv,
        regsMatchForm_hasStrVar progLen r k U uT vT (fun _ => none) hU hu hv (fun _ _ _ h => nomatch h)]

private theorem sat_lsInstrStepForm (progLen r k pc : Nat) (ins : LSInstr) (uT vT : NumTerm)
    (ρ : Nat → Nat) (x : Word)
    (hu_lt : uT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (hv_lt : vT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (_hpc_lt : pc < progLen) :
    satSigmaB0 ρ (singleStr x) (lsInstrStepForm progLen r k pc ins uT vT) = true ↔
      pcOf (lsRegBound k x.length) r (uT.eval ρ (singleStr x)) = pc ∧
      let st' := lsExecInstr progLen r (lsRegBound k x.length) x pc
        (decodeRegs (lsRegBound k x.length) r (uT.eval ρ (singleStr x))) ins
      vT.eval ρ (singleStr x) = encodeCfg (lsRegBound k x.length) r st'.1 st'.2 := by
  let B := lsRegBound k x.length
  let u := uT.eval ρ (singleStr x)
  let v := vT.eval ρ (singleStr x)
  have hB : 0 < B := lsRegBound_pos k x.length
  have hb := lsBTerm_props k
  have hregsU : ValidRegs B r (decodeRegs B r u) := validRegs_decodeRegs hB r u
  have hCheck : ∀ (pc' : Nat) (regs' : Nat → Nat), ValidRegs B r regs' →
      (vT.eval ρ (singleStr x) = encodeCfg (lsRegBound k x.length) r pc' regs' ↔
        pcOf (lsRegBound k x.length) r (vT.eval ρ (singleStr x)) = pc' ∧
        ∀ j < r, decodeRegs (lsRegBound k x.length) r (vT.eval ρ (singleStr x)) j = regs' j) :=
    fun pc' regs' hst => by
      rw [cfg_eq_iff_pc_regs hB, pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r pc' hst]
  have hEvalU : ∀ (var val : Nat), uT.maxVar < var →
      uT.eval (updateEnv ρ var val) (singleStr x) = u := fun var val h =>
    numTerm_eval_update_gt var val ρ (singleStr x) uT h
  have hEvalV : ∀ (var val : Nat), vT.maxVar < var →
      vT.eval (updateEnv ρ var val) (singleStr x) = v := fun var val h =>
    numTerm_eval_update_gt var val ρ (singleStr x) vT h
  cases ins with
  | setConst dst val nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst val)]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst val) (validRegs_updateReg hB hregsU dst val)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        rw [sat_modBForm k _ _ _ _ x (by
          rw [eval_numConst_char, eval_numConst_char]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_self _)),
          eval_numConst_char, updateReg_same hj]
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B]
      · exact updateReg_ne hjd _
  | setLen dst nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst x.length)]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst x.length) (validRegs_updateReg hB hregsU dst x.length)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        rw [sat_modBForm k _ _ _ _ x (by
          show x.length / B < x.length + 1
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_self _)),
          updateReg_same hj]
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, singleStr, B]
      · exact updateReg_ne hjd _
  | copy dst src nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst (decodeRegs B r u src))]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst (decodeRegs B r u src))
            (validRegs_updateReg hB hregsU dst _)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        rw [sat_regIsForm progLen r k src uT _ _ x (by rw [hEvalU _ _ (by omega)]; exact hu_lt),
            hEvalU _ _ (by omega), updateReg_same hj,
            Nat.mod_eq_of_lt (by
              by_cases hsr : src < r
              · exact (hregsU src).1 hsr
              · rw [(hregsU src).2 (by omega)]; exact hB)]
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B]
      · exact updateReg_ne hjd _
  | inc dst nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst (decodeRegs B r u dst + 1))]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst (decodeRegs B r u dst + 1))
            (validRegs_updateReg hB hregsU dst _)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, updateReg_same hj]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, hva, h1, h2⟩
          have hu2 : uT.eval (updateEnv (updateEnv ρ gV g) ra va) (singleStr x) = u := by
            rw [numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k j uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          have eva : va = decodeRegs B r u j := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B] using of_decide_eq_true h1
          rw [sat_modBForm k _ _ _ _ x (by
            rw [eval_numConst_char]
            simp only [numTerm_eval_add, numTerm_eval_var, numTerm_eval_one, updateEnv_same]
            have : va + 1 < 2 * B := by omega
            exact Nat.div_lt_of_lt_mul (by omega))] at h2
          simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
            updateEnv_same, eva, B] using of_decide_eq_true h2
        · intro hg
          refine ⟨decodeRegs B r u j, (hregsU j).1 hj, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u j)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k j uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · rw [sat_modBForm k _ _ _ _ x (by
              rw [eval_numConst_char]
              simp only [numTerm_eval_add, numTerm_eval_var, numTerm_eval_one, updateEnv_same]
              have := (hregsU j).1 hj; exact Nat.div_lt_of_lt_mul (by omega))]
            exact decide_eq_true (by
              simpa [NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega), updateEnv_same, B] using hg)
      · exact updateReg_ne hjd _
  | dec dst nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst (decodeRegs B r u dst - 1))]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst (decodeRegs B r u dst - 1))
            (validRegs_updateReg hB hregsU dst _)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, updateReg_same hj,
          Nat.mod_eq_of_lt (by have := (hregsU j).1 hj; omega)]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, _, h1, h2⟩
          have hu2 : uT.eval (updateEnv (updateEnv ρ gV g) ra va) (singleStr x) = u := by
            rw [numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k j uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          have eva : va = decodeRegs B r u j := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B] using of_decide_eq_true h1
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
            updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega)] at h2
          omega
        · intro hg
          refine ⟨decodeRegs B r u j, (hregsU j).1 hj, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u j)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k j uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega)]
            by_cases hz : decodeRegs B r u j = 0
            · left; omega
            · right; omega
      · exact updateReg_ne hjd _
  | add dst a b nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst (decodeRegs B r u a + decodeRegs B r u b))]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst (decodeRegs B r u a + decodeRegs B r u b))
            (validRegs_updateReg hB hregsU dst _)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, updateReg_same hj]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        set rb := ra + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, hva, vb, hvb, h1, h2, h3⟩
          rw [hb.2.2] at hvb
          have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = decodeRegs B r u a := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, B] using of_decide_eq_true h1
          have evb : vb = decodeRegs B r u b := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B] using of_decide_eq_true h2
          rw [sat_modBForm k _ _ _ _ x (by
            rw [eval_numConst_char]
            simp only [numTerm_eval_add, numTerm_eval_var,
              updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same]
            exact Nat.div_lt_of_lt_mul (by omega))] at h3
          simpa [NumTerm.eval, NumTerm.evalLen,
            updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
            updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
            updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
            updateEnv_same, eva, evb, B] using of_decide_eq_true h3
        · intro hg
          have ha_lt : decodeRegs B r u a < B := by
            by_cases h : a < r; exact (hregsU a).1 h; rw [(hregsU a).2 (by omega)]; exact hB
          have hb_lt : decodeRegs B r u b < B := by
            by_cases h : b < r; exact (hregsU b).1 h; rw [(hregsU b).2 (by omega)]; exact hB
          refine ⟨decodeRegs B r u a, ha_lt, decodeRegs B r u b, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u a))
                rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_same, B])
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u a))
                rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · rw [sat_modBForm k _ _ _ _ x (by
              rw [eval_numConst_char]
              simp only [numTerm_eval_add, numTerm_eval_var,
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same]
              exact Nat.div_lt_of_lt_mul (by omega))]
            exact decide_eq_true (by
              simpa [NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same, B] using hg)
      · exact updateReg_ne hjd _
  | mul dst a b nxt =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq,
          hCheck _ _ (validRegs_updateReg hB hregsU dst (decodeRegs B r u a * decodeRegs B r u b))]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt
            (updateReg r B (decodeRegs B r u) dst (decodeRegs B r u a * decodeRegs B r u b))
            (validRegs_updateReg hB hregsU dst _)]
      intro j hj; split_ifs with hjd <;> dsimp only
      · subst hjd; intro g _
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, updateReg_same hj]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        set rb := ra + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, hva, vb, hvb, h1, h2, h3⟩
          rw [hb.2.2] at hvb
          have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = decodeRegs B r u a := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, B] using of_decide_eq_true h1
          have evb : vb = decodeRegs B r u b := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B] using of_decide_eq_true h2
          rw [sat_modBForm k _ _ _ _ x (by
            rw [hb.2.2]
            simp only [numTerm_eval_mul, numTerm_eval_var,
              updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same]
            exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hva hvb))] at h3
          simpa [NumTerm.eval, NumTerm.evalLen,
            updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
            updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
            updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
            updateEnv_same, eva, evb, B] using of_decide_eq_true h3
        · intro hg
          have ha_lt : decodeRegs B r u a < B := by
            by_cases h : a < r; exact (hregsU a).1 h; rw [(hregsU a).2 (by omega)]; exact hB
          have hb_lt : decodeRegs B r u b < B := by
            by_cases h : b < r; exact (hregsU b).1 h; rw [(hregsU b).2 (by omega)]; exact hB
          refine ⟨decodeRegs B r u a, ha_lt, decodeRegs B r u b, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u a))
                rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_same, B])
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra (decodeRegs B r u a))
                rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · rw [sat_modBForm k _ _ _ _ x (by
              rw [hb.2.2]
              simp only [numTerm_eval_mul, numTerm_eval_var,
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same]
              exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt))]
            exact decide_eq_true (by
              simpa [NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same, B] using hg)
      · exact updateReg_ne hjd _
  | divMod dstQ dstR a b nxt =>
      let raV := decodeRegs B r u a; let rbV := decodeRegs B r u b
      let target := updateReg r B (updateReg r B (decodeRegs B r u) dstQ
        (if rbV = 0 then 0 else raV / rbV)) dstR (if rbV = 0 then 0 else raV % rbV)
      have hTargetV : ValidRegs B r target := validRegs_updateReg hB (validRegs_updateReg hB hregsU _ _) _ _
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq, hCheck _ _ hTargetV]
      rw [sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt target hTargetV]
      have ha_lt : raV < B := by
        by_cases h : a < r; exact (hregsU a).1 h; dsimp only [raV]; rw [(hregsU a).2 (by omega)]; exact hB
      have hb_lt : rbV < B := by
        by_cases h : b < r; exact (hregsU b).1 h; dsimp only [rbV]; rw [(hregsU b).2 (by omega)]; exact hB
      intro j hj; split_ifs with hjR hjQ <;> dsimp only
      · subst hjR; intro g hg
        have hTgt : target j = if rbV = 0 then 0 else raV % rbV := by
          dsimp only [target]; rw [updateReg_same hj]
          split_ifs with hz
          · exact Nat.zero_mod B
          · exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) (Nat.le_of_lt hb_lt))
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, hTgt]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        set rb := ra + 1
        set q := rb + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, _, vb, hvb, h1, h2, h3⟩
          have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = raV := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, raV, B] using of_decide_eq_true h1
          have evb : vb = rbV := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, rbV, B] using of_decide_eq_true h2
          rcases h3 with ⟨hz, hg0⟩ | ⟨hglt, qv, _, heq⟩
          · simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega)] at hz hg0
            subst eva evb; simp [hz, hg0]
          · simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (show gV ≠ q by dsimp [q, rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
              updateEnv_ne _ _ (show ra ≠ q by dsimp [q, rb]; omega),
              updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_ne _ _ (show rb ≠ q by dsimp [q]; omega)] at hglt heq
            subst eva evb
            have hne : rbV ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            rw [heq, Nat.mul_comm qv rbV, Nat.mul_add_mod, Nat.mod_eq_of_lt hglt]
        · intro hEqG
          refine ⟨raV, ha_lt, rbV, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra raV) rb rbV) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_same, raV, B])
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra raV) rb rbV) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, rbV, B])
          · by_cases hz : rbV = 0
            · left; simp only [hz, ↓reduceIte] at hEqG
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega), hz, hEqG]
            · right; simp only [hz, ↓reduceIte] at hEqG
              refine ⟨by
                simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                  updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                  updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega), hEqG]
                  using Nat.mod_lt raV (Nat.pos_of_ne_zero hz),
                raV / rbV, by rw [hb.2.2]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt, ?_⟩
              simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (show gV ≠ q by dsimp [q, rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
                updateEnv_ne _ _ (show ra ≠ q by dsimp [q, rb]; omega),
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_ne _ _ (show rb ≠ q by dsimp [q]; omega), hEqG]
              rw [Nat.mul_comm (raV / rbV) rbV]; exact (Nat.div_add_mod raV rbV).symm
      · subst hjQ; intro g hg
        have hTgt : target j = if rbV = 0 then 0 else raV / rbV := by
          dsimp only [target]; rw [updateReg_ne hjR, updateReg_same hj]
          split_ifs with hz
          · exact Nat.zero_mod B
          · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt)
        dsimp only [satSigmaB0, NumTerm.maxVar]; rw [hb.2.2, hTgt]
        set gV := max uT.maxVar vT.maxVar + 1
        set ra := max (max uT.maxVar vT.maxVar + 2) gV + 1
        set rb := ra + 1
        set rem := rb + 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨va, _, vb, hvb, h1, h2, h3⟩
          have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = raV := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, raV, B] using of_decide_eq_true h1
          have evb : vb = rbV := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, rbV, B] using of_decide_eq_true h2
          rcases h3 with ⟨hz, hg0⟩ | ⟨hpos, rm, hrm, heq⟩
          · simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega)] at hz hg0
            subst eva evb; simp [hz, hg0]
          · simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ (show gV ≠ rem by dsimp [rem, rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
              updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
              updateEnv_ne _ _ (show ra ≠ rem by dsimp [rem, rb]; omega),
              updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_ne _ _ (show rb ≠ rem by dsimp [rem]; omega)] at hpos hrm heq
            subst eva evb
            have hne : rbV ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            rw [heq, Nat.mul_comm g rbV, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrm, Nat.add_zero]
        · intro hEqG
          refine ⟨raV, ha_lt, rbV, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra raV) rb rbV) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_same, raV, B])
          · have hu2 : uT.eval (updateEnv (updateEnv (updateEnv ρ gV g) ra raV) rb rbV) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra, gV]; omega),
                  numTerm_eval_update_gt ra _ _ _ uT (by dsimp [ra, gV]; omega), hEvalU _ _ (by dsimp [gV]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, rbV, B])
          · by_cases hz : rbV = 0
            · left; simp only [hz, ↓reduceIte] at hEqG
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega), hz, hEqG]
            · right; simp only [hz, ↓reduceIte] at hEqG
              refine ⟨by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]; omega,
                raV % rbV, by
                  simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                    using Nat.mod_lt raV (Nat.pos_of_ne_zero hz), ?_⟩
              simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (show gV ≠ rem by dsimp [rem, rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ rb by dsimp [rb, ra, gV]; omega),
                updateEnv_ne _ _ (show gV ≠ ra by dsimp [ra, gV]; omega),
                updateEnv_ne _ _ (show ra ≠ rem by dsimp [rem, rb]; omega),
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
                updateEnv_ne _ _ (show rb ≠ rem by dsimp [rem]; omega), hEqG]
              rw [Nat.mul_comm (raV / rbV) rbV]; exact (Nat.div_add_mod raV rbV).symm
      · dsimp only [target]; rw [updateReg_ne hjR, updateReg_ne hjQ]
  | branchEq a b nEq nNe =>
      let ra := max uT.maxVar vT.maxVar + 2; let rb := ra + 1
      dsimp only [lsInstrStepForm, lsExecInstr]
      rw [satSigmaB0, satSigmaB0, Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, decide_eq_true_eq,
          hCheck _ _ hregsU, sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt _ hregsU (fun _ _ => rfl)]
      have hBr : satSigmaB0 ρ (singleStr x)
          (.bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra)) (.and (regIsForm progLen r k uT b (.var rb))
              (.or (.and (.eq (.var ra) (.var rb)) (pcIsForm r k vT (if nEq < progLen then nEq else pc)))
                   (.and (.neg (.eq (.var ra) (.var rb)))
                     (pcIsForm r k vT (if nNe < progLen then nNe else pc)))))))) = true ↔
          pcOf B r v = if (if decodeRegs B r u a = decodeRegs B r u b then nEq else nNe) < progLen
            then (if decodeRegs B r u a = decodeRegs B r u b then nEq else nNe) else pc := by
        dsimp only [satSigmaB0]; rw [hb.2.2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · rintro ⟨va, _, vb, _, h1, h2, h3⟩
          have hu2 : uT.eval (updateEnv (updateEnv ρ ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
          have hv2 : vT.eval (updateEnv (updateEnv ρ ra va) rb vb) (singleStr x) = v := by
            rw [numTerm_eval_update_gt rb _ _ _ vT (by dsimp [rb, ra]; omega), hEvalV _ _ (by dsimp [ra]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = decodeRegs B r u a := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same] using of_decide_eq_true h1
          have evb : vb = decodeRegs B r u b := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using of_decide_eq_true h2
          rw [sat_pcIsForm, sat_pcIsForm, hv2] at h3
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
            updateEnv_same, eva, evb, decide_eq_true_eq] at h3
          rcases h3 with ⟨he, hp⟩ | ⟨hne, hp⟩
          · simp [he, hp, B]
          · simp [hne, hp, B]
        · intro hpc
          have ha_lt : decodeRegs B r u a < B := by
            by_cases h : a < r; exact (hregsU a).1 h; rw [(hregsU a).2 (by omega)]; exact hB
          have hb_lt : decodeRegs B r u b < B := by
            by_cases h : b < r; exact (hregsU b).1 h; rw [(hregsU b).2 (by omega)]; exact hB
          refine ⟨decodeRegs B r u a, ha_lt, decodeRegs B r u b, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same, B])
          · have hu2 : uT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · have hv2 : vT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = v := by
              rw [numTerm_eval_update_gt rb _ _ _ vT (by dsimp [rb, ra]; omega), hEvalV _ _ (by dsimp [ra]; omega)]
            rw [sat_pcIsForm, sat_pcIsForm, hv2]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, decide_eq_true_eq]
            by_cases he : decodeRegs B r u a = decodeRegs B r u b
            · left; simp [he, B] at hpc ⊢; exact hpc
            · right; simp [he, B] at hpc ⊢; exact hpc
      rw [hBr]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
  | branchLt a b nLt nGe =>
      let ra := max uT.maxVar vT.maxVar + 2; let rb := ra + 1
      dsimp only [lsInstrStepForm, lsExecInstr]
      rw [satSigmaB0, satSigmaB0, Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, decide_eq_true_eq,
          hCheck _ _ hregsU, sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt _ hregsU (fun _ _ => rfl)]
      have hBr : satSigmaB0 ρ (singleStr x)
          (.bEx ra (lsBTerm k) (.bEx rb (lsBTerm k)
            (.and (regIsForm progLen r k uT a (.var ra)) (.and (regIsForm progLen r k uT b (.var rb))
              (.or (.and (.lt (.var ra) (.var rb)) (pcIsForm r k vT (if nLt < progLen then nLt else pc)))
                   (.and (.neg (.lt (.var ra) (.var rb)))
                     (pcIsForm r k vT (if nGe < progLen then nGe else pc)))))))) = true ↔
          pcOf B r v = if (if decodeRegs B r u a < decodeRegs B r u b then nLt else nGe) < progLen
            then (if decodeRegs B r u a < decodeRegs B r u b then nLt else nGe) else pc := by
        dsimp only [satSigmaB0]; rw [hb.2.2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · rintro ⟨va, _, vb, _, h1, h2, h3⟩
          have hu2 : uT.eval (updateEnv (updateEnv ρ ra va) rb vb) (singleStr x) = u := by
            rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
          have hv2 : vT.eval (updateEnv (updateEnv ρ ra va) rb vb) (singleStr x) = v := by
            rw [numTerm_eval_update_gt rb _ _ _ vT (by dsimp [rb, ra]; omega), hEvalV _ _ (by dsimp [ra]; omega)]
          rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h2
          have eva : va = decodeRegs B r u a := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same] using of_decide_eq_true h1
          have evb : vb = decodeRegs B r u b := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using of_decide_eq_true h2
          rw [sat_pcIsForm, sat_pcIsForm, hv2] at h3
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
            updateEnv_same, eva, evb, decide_eq_true_eq] at h3
          rcases h3 with ⟨hl, hp⟩ | ⟨hnl, hp⟩
          · simp [hl, hp, B]
          · simp [hnl, hp, B]
        · intro hpc
          have ha_lt : decodeRegs B r u a < B := by
            by_cases h : a < r; exact (hregsU a).1 h; rw [(hregsU a).2 (by omega)]; exact hB
          have hb_lt : decodeRegs B r u b < B := by
            by_cases h : b < r; exact (hregsU b).1 h; rw [(hregsU b).2 (by omega)]; exact hB
          refine ⟨decodeRegs B r u a, ha_lt, decodeRegs B r u b, by rw [hb.2.2]; exact hb_lt, ?_, ?_, ?_⟩
          · have hu2 : uT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
            rw [sat_regIsForm progLen r k a uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by
              simp [NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega), updateEnv_same, B])
          · have hu2 : uT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = u := by
              rw [numTerm_eval_update_gt rb _ _ _ uT (by dsimp [rb, ra]; omega), hEvalU _ _ (by dsimp [ra]; omega)]
            rw [sat_regIsForm progLen r k b uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · have hv2 : vT.eval
                (updateEnv (updateEnv ρ ra (decodeRegs B r u a)) rb (decodeRegs B r u b)) (singleStr x) = v := by
              rw [numTerm_eval_update_gt rb _ _ _ vT (by dsimp [rb, ra]; omega), hEvalV _ _ (by dsimp [ra]; omega)]
            rw [sat_pcIsForm, sat_pcIsForm, hv2]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (show ra ≠ rb by dsimp [rb]; omega),
              updateEnv_same, decide_eq_true_eq]
            by_cases hl : decodeRegs B r u a < decodeRegs B r u b
            · left; simp [hl, B] at hpc ⊢; exact hpc
            · right; simp [hl, B] at hpc ⊢; exact hpc
      rw [hBr]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
  | branchInput idxReg n1 n0 =>
      let ra := max uT.maxVar vT.maxVar + 2
      dsimp only [lsInstrStepForm, lsExecInstr]
      rw [satSigmaB0, satSigmaB0, Bool.and_eq_true, Bool.and_eq_true, sat_pcIsForm, decide_eq_true_eq,
          hCheck _ _ hregsU, sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt _ hregsU (fun _ _ => rfl)]
      have hBr : satSigmaB0 ρ (singleStr x)
          (.bEx ra (lsBTerm k)
            (.and (regIsForm progLen r k uT idxReg (.var ra))
              (.or (.and (.mem (.var ra) 0) (pcIsForm r k vT (if n1 < progLen then n1 else pc)))
                   (.and (.neg (.mem (.var ra) 0)) (pcIsForm r k vT (if n0 < progLen then n0 else pc)))))) = true ↔
          pcOf B r v = if (if OracleCircuit.lookup x (decodeRegs B r u idxReg) = true then n1 else n0) < progLen
            then (if OracleCircuit.lookup x (decodeRegs B r u idxReg) = true then n1 else n0) else pc := by
        dsimp only [satSigmaB0]; rw [hb.2.2]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true']
        constructor
        · rintro ⟨va, _, h1, h2⟩
          have hu2 : uT.eval (updateEnv ρ ra va) (singleStr x) = u := hEvalU _ _ (by dsimp [ra]; omega)
          have hv2 : vT.eval (updateEnv ρ ra va) (singleStr x) = v := hEvalV _ _ (by dsimp [ra]; omega)
          rw [sat_regIsForm progLen r k idxReg uT _ _ x (by rw [hu2]; exact hu_lt), hu2] at h1
          have eva : va = decodeRegs B r u idxReg := by
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B] using of_decide_eq_true h1
          rw [sat_pcIsForm, sat_pcIsForm, hv2] at h2
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, singleStr, ↓reduceIte, eva,
            decide_eq_true_eq] at h2
          rcases h2 with ⟨hb1, hp⟩ | ⟨hb0, hp⟩
          · simp only [hb1, ↓reduceIte]; exact hp
          · simp only [hb0, Bool.false_eq_true, ↓reduceIte]; exact hp
        · intro hpc
          have ha_lt : decodeRegs B r u idxReg < B := by
            by_cases h : idxReg < r; exact (hregsU idxReg).1 h; rw [(hregsU idxReg).2 (by omega)]; exact hB
          refine ⟨decodeRegs B r u idxReg, ha_lt, ?_, ?_⟩
          · have hu2 : uT.eval (updateEnv ρ ra (decodeRegs B r u idxReg)) (singleStr x) = u :=
              hEvalU _ _ (by dsimp [ra]; omega)
            rw [sat_regIsForm progLen r k idxReg uT _ _ x (by rw [hu2]; exact hu_lt), hu2]
            exact decide_eq_true (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, B])
          · have hv2 : vT.eval (updateEnv ρ ra (decodeRegs B r u idxReg)) (singleStr x) = v :=
              hEvalV _ _ (by dsimp [ra]; omega)
            rw [sat_pcIsForm, sat_pcIsForm, hv2]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, singleStr, decide_eq_true_eq]
            cases hlu : OracleCircuit.lookup x (decodeRegs B r u idxReg) with
            | true => left; simp [hlu, B] at hpc ⊢; exact hpc
            | false => right; simp [hlu, B] at hpc ⊢; exact hpc
      rw [hBr]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
  | halt _ =>
      dsimp only [lsInstrStepForm, lsExecInstr, satSigmaB0]
      rw [Bool.and_eq_true, sat_pcIsForm, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨hpc, hvu⟩; exact ⟨hpc, by rw [hvu, ← hpc, encodeCfg_decode hB]⟩
      · rintro ⟨hpc, hveq⟩; exact ⟨hpc, by rw [hveq, ← hpc, encodeCfg_decode hB]⟩

private theorem sat_nlInstrStepForm (progLen r k pc : Nat) (ins : NLInstr) (uT vT : NumTerm)
    (ρ : Nat → Nat) (x : Word)
    (hu_lt : uT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (hv_lt : vT.eval ρ (singleStr x) < lsConfigCount progLen r k x.length)
    (hpc_lt : pc < progLen) :
    satSigmaB0 ρ (singleStr x) (nlInstrStepForm progLen r k pc ins uT vT) = true ↔
      pcOf (lsRegBound k x.length) r (uT.eval ρ (singleStr x)) = pc ∧
      match ins with
      | .det i =>
          let st' := lsExecInstr progLen r (lsRegBound k x.length) x pc
            (decodeRegs (lsRegBound k x.length) r (uT.eval ρ (singleStr x))) i
          vT.eval ρ (singleStr x) = encodeCfg (lsRegBound k x.length) r st'.1 st'.2
      | .nondetBranch n1 n2 =>
          let p1 := if n1 < progLen then n1 else pc
          let p2 := if n2 < progLen then n2 else pc
          vT.eval ρ (singleStr x) =
            encodeCfg (lsRegBound k x.length) r p1
              (decodeRegs (lsRegBound k x.length) r (uT.eval ρ (singleStr x))) ∨
          vT.eval ρ (singleStr x) =
            encodeCfg (lsRegBound k x.length) r p2
              (decodeRegs (lsRegBound k x.length) r (uT.eval ρ (singleStr x))) := by
  cases ins with
  | det i => exact sat_lsInstrStepForm progLen r k pc i uT vT ρ x hu_lt hv_lt hpc_lt
  | nondetBranch n1 n2 =>
      let B := lsRegBound k x.length
      let u := uT.eval ρ (singleStr x)
      let v := vT.eval ρ (singleStr x)
      have hB : 0 < B := lsRegBound_pos k x.length
      have hregsU : ValidRegs B r (decodeRegs B r u) := validRegs_decodeRegs hB r u
      have hCheck : ∀ (pc' : Nat),
          vT.eval ρ (singleStr x) = encodeCfg (lsRegBound k x.length) r pc' (decodeRegs B r u) ↔
            pcOf (lsRegBound k x.length) r (vT.eval ρ (singleStr x)) = pc' ∧
            ∀ j < r, decodeRegs (lsRegBound k x.length) r (vT.eval ρ (singleStr x)) j = decodeRegs B r u j :=
        fun pc' => by rw [cfg_eq_iff_pc_regs hB, pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r pc' hregsU]
      dsimp only [nlInstrStepForm, satSigmaB0]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
          sat_pcIsForm, sat_pcIsForm, sat_pcIsForm,
          decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
          sat_regsMatchForm progLen r k uT vT _ ρ x hu_lt hv_lt _ hregsU (fun _ _ => rfl),
          hCheck, hCheck]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3.imp (fun hp => ⟨hp, h2⟩) (fun hp => ⟨hp, h2⟩)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2.elim (fun h => h.2) (fun h => h.2), h2.imp (fun h => h.1) (fun h => h.1)⟩⟩

/-- Big disjunction over all program counters `pc < prog.length` encoding single-step edges
`(uT, vT)` of `M : LSMachine`. -/
def lsEdgePairForm (M : LSMachine) (uT vT : NumTerm) : SigmaB0Form :=
  (List.range M.prog.length).foldr (fun pc acc =>
    match M.prog[pc]? with
    | none => acc
    | some ins => .or (lsInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins uT vT) acc)
    (.const false)

/-- Big disjunction over all program counters `pc < prog.length` encoding single-step edges
`(uT, vT)` of `M : NLMachine`. -/
def nlEdgePairForm (M : NLMachine) (uT vT : NumTerm) : SigmaB0Form :=
  (List.range M.prog.length).foldr (fun pc acc =>
    match M.prog[pc]? with
    | none => acc
    | some ins => .or (nlInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins uT vT) acc)
    (.const false)

/-- Flat-index edge predicate `idx = u * V + v ∧ lsEdgePairForm M u v` for `M : LSMachine`. -/
def lsEdgeAtForm (M : LSMachine) (idxT : NumTerm) : SigmaB0Form :=
  let vT := lsVTerm M.prog.length M.numRegs M.spaceExp
  let uV := idxT.maxVar + 1; let vV := uV + 1
  .bEx uV vT (.bEx vV vT
    (.and (.eq idxT (.add (.mul (.var uV) vT) (.var vV)))
      (lsEdgePairForm M (.var uV) (.var vV))))

/-- Flat-index edge predicate `idx = u * V + v ∧ nlEdgePairForm M u v` for `M : NLMachine`. -/
def nlEdgeAtForm (M : NLMachine) (idxT : NumTerm) : SigmaB0Form :=
  let vT := lsVTerm M.prog.length M.numRegs M.spaceExp
  let uV := idxT.maxVar + 1; let vV := uV + 1
  .bEx uV vT (.bEx vV vT
    (.and (.eq idxT (.add (.mul (.var uV) vT) (.var vV)))
      (nlEdgePairForm M (.var uV) (.var vV))))

private def lsAcceptStep (M : LSMachine) (cT : NumTerm) (pc : Nat) (acc : SigmaB0Form) : SigmaB0Form :=
  match M.prog[pc]? with
  | some (.halt true) => .or (pcIsForm M.numRegs M.spaceExp cT pc) acc
  | _ => acc

/-- `Σ^B_0` accepting-configuration predicate `lsIsHaltWith ... c true` for `M : LSMachine`. -/
def lsAcceptAtForm (M : LSMachine) (cT : NumTerm) : SigmaB0Form :=
  (List.range M.prog.length).foldr (lsAcceptStep M cT) (.const false)

private def nlAcceptStep (M : NLMachine) (cT : NumTerm) (pc : Nat) (acc : SigmaB0Form) : SigmaB0Form :=
  match M.prog[pc]? with
  | some (.det (.halt true)) => .or (pcIsForm M.numRegs M.spaceExp cT pc) acc
  | _ => acc

/-- `Σ^B_0` accepting-configuration predicate `M.isAcceptCfg |x| c` for `M : NLMachine`. -/
def nlAcceptAtForm (M : NLMachine) (cT : NumTerm) : SigmaB0Form :=
  (List.range M.prog.length).foldr (nlAcceptStep M cT) (.const false)

private theorem lsEdgeAtForm_hasStrVar (M : LSMachine) (idxT : NumTerm) (U : Nat)
    (hU : U ≠ 0) (hi : idxT.hasStrVar U = false) :
    (lsEdgeAtForm M idxT).hasStrVar U = false := by
  have hV := (lsVTerm_props M.prog.length M.numRegs M.spaceExp).2.1 U hU
  have hFold : ∀ (l : List Nat) (uT vT : NumTerm),
      uT.hasStrVar U = false → vT.hasStrVar U = false →
      (l.foldr (fun pc acc => match M.prog[pc]? with
        | none => acc
        | some ins =>
            SigmaB0Form.or (lsInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins uT vT) acc)
        (SigmaB0Form.const false)).hasStrVar U = false := fun l uT vT hu hv => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            dsimp only [SigmaB0Form.hasStrVar]
            rw [lsInstrStepForm_hasStrVar _ _ _ _ _ ins uT vT hU hu hv, ih]; rfl
  dsimp only [lsEdgeAtForm, lsEdgePairForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hV, hi, hFold (List.range M.prog.length) (.var _) (.var _) rfl rfl]

private theorem nlEdgeAtForm_hasStrVar (M : NLMachine) (idxT : NumTerm) (U : Nat)
    (hU : U ≠ 0) (hi : idxT.hasStrVar U = false) :
    (nlEdgeAtForm M idxT).hasStrVar U = false := by
  have hV := (lsVTerm_props M.prog.length M.numRegs M.spaceExp).2.1 U hU
  have hFold : ∀ (l : List Nat) (uT vT : NumTerm),
      uT.hasStrVar U = false → vT.hasStrVar U = false →
      (l.foldr (fun pc acc => match M.prog[pc]? with
        | none => acc
        | some ins =>
            SigmaB0Form.or (nlInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins uT vT) acc)
        (SigmaB0Form.const false)).hasStrVar U = false := fun l uT vT hu hv => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            dsimp only [SigmaB0Form.hasStrVar]
            rw [nlInstrStepForm_hasStrVar _ _ _ _ _ ins uT vT hU hu hv, ih]; rfl
  dsimp only [nlEdgeAtForm, nlEdgePairForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hV, hi, hFold (List.range M.prog.length) (.var _) (.var _) rfl rfl]

private theorem lsAcceptAtForm_hasStrVar (M : LSMachine) (cT : NumTerm) (U : Nat)
    (hU : U ≠ 0) (hc : cT.hasStrVar U = false) :
    (lsAcceptAtForm M cT).hasStrVar U = false := by
  have hFold : ∀ l : List Nat,
      (l.foldr (lsAcceptStep M cT) (.const false)).hasStrVar U = false := fun l => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr, lsAcceptStep]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            cases ins with
            | halt b =>
                cases b with
                | false => exact ih
                | true =>
                    dsimp only [SigmaB0Form.hasStrVar]
                    rw [pcIsForm_hasStrVar _ _ _ U cT hU hc, ih]; rfl
            | _ => exact ih
  exact hFold (List.range M.prog.length)

private theorem nlAcceptAtForm_hasStrVar (M : NLMachine) (cT : NumTerm) (U : Nat)
    (hU : U ≠ 0) (hc : cT.hasStrVar U = false) :
    (nlAcceptAtForm M cT).hasStrVar U = false := by
  have hFold : ∀ l : List Nat,
      (l.foldr (nlAcceptStep M cT) (.const false)).hasStrVar U = false := fun l => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr, nlAcceptStep]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            cases ins with
            | det i =>
                cases i with
                | halt b =>
                    cases b with
                    | false => exact ih
                    | true =>
                        dsimp only [SigmaB0Form.hasStrVar]
                        rw [pcIsForm_hasStrVar _ _ _ U cT hU hc, ih]; rfl
                | _ => exact ih
            | nondetBranch _ _ => exact ih
  exact hFold (List.range M.prog.length)

private theorem evalSub_powNumTerm (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) (t : NumTerm)
    (ht : evalSub s₁ ρ L t = evalSub s₂ ρ L t) :
    ∀ k, evalSub s₁ ρ L (powNumTerm t k) = evalSub s₂ ρ L (powNumTerm t k)
  | 0 => rfl
  | k + 1 => by
      change evalSub s₁ ρ L (powNumTerm t k) * evalSub s₁ ρ L t =
        evalSub s₂ ρ L (powNumTerm t k) * evalSub s₂ ρ L t
      rw [evalSub_powNumTerm s₁ s₂ ρ L t ht k, ht]

private theorem evalSub_lsBTerm (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) (k : Nat) :
    evalSub s₁ ρ L (lsBTerm k) = evalSub s₂ ρ L (lsBTerm k) :=
  evalSub_powNumTerm s₁ s₂ ρ L _ rfl k

private theorem evalSub_lsPowBTerm (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) (k j : Nat) :
    evalSub s₁ ρ L (lsPowBTerm k j) = evalSub s₂ ρ L (lsPowBTerm k j) :=
  evalSub_powNumTerm s₁ s₂ ρ L _ (evalSub_lsBTerm s₁ s₂ ρ L k) j

private theorem evalSub_lsVTerm (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) (progLen r k : Nat) :
    evalSub s₁ ρ L (lsVTerm progLen r k) = evalSub s₂ ρ L (lsVTerm progLen r k) := by
  change evalSub s₁ ρ L (numConst progLen) * evalSub s₁ ρ L (lsPowBTerm k r) =
    evalSub s₂ ρ L (numConst progLen) * evalSub s₂ ρ L (lsPowBTerm k r)
  rw [show evalSub s₁ ρ L (numConst progLen) = progLen from evalLen_numConst_char progLen _ L,
      show evalSub s₂ ρ L (numConst progLen) = progLen from evalLen_numConst_char progLen _ L,
      evalSub_lsPowBTerm s₁ s₂ ρ L k r]

private theorem sameShape_pcIsForm {s₁ s₂ : Nat → NumTerm} (r k pcVal : Nat) {c₁ c₂ : NumTerm}
    (hc : ∀ ρ L, evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv [] s₁ s₂ (pcIsForm r k c₁ pcVal) (pcIsForm r k c₂ pcVal) := by
  dsimp only [pcIsForm]
  refine ⟨fun ρ L _ => evalSub_lsPowBTerm s₁ s₂ ρ L k r,
    fun t ρ L _ => by
      have hp12 := evalSub_lsPowBTerm (updateEnv s₁ (c₁.maxVar + 1) t)
        (updateEnv s₂ (c₂.maxVar + 1) t) ρ L k r
      have hc1 := evalSub_congr_maxVar (updateEnv s₁ (c₁.maxVar + 1) t) s₁ ρ L c₁
        fun y hy => by rw [updateEnv_ne _ _ (by omega)]
      have hc2 := evalSub_congr_maxVar (updateEnv s₂ (c₂.maxVar + 1) t) s₂ ρ L c₂
        fun y hy => by rw [updateEnv_ne _ _ (by omega)]
      have hnc1 : evalSub (updateEnv s₁ (c₁.maxVar + 1) t) ρ L (numConst pcVal) = pcVal :=
        evalLen_numConst_char pcVal _ L
      have hnc2 : evalSub (updateEnv s₂ (c₂.maxVar + 1) t) ρ L (numConst pcVal) = pcVal :=
        evalLen_numConst_char pcVal _ L
      show evalSub _ ρ L c₁ = evalSub _ ρ L (numConst pcVal) * evalSub _ ρ L (lsPowBTerm k r) +
          (updateEnv s₁ (c₁.maxVar + 1) t (c₁.maxVar + 1)).evalLen ρ L ↔
        evalSub _ ρ L c₂ = evalSub _ ρ L (numConst pcVal) * evalSub _ ρ L (lsPowBTerm k r) +
          (updateEnv s₂ (c₂.maxVar + 1) t (c₂.maxVar + 1)).evalLen ρ L
      rw [hc1, hc2, hc ρ L, hnc1, hnc2, hp12, updateEnv_same, updateEnv_same]⟩

private theorem sameShape_regIsForm {s₁ s₂ : Nat → NumTerm} (progLen r k j : Nat)
    {c₁ v₁ c₂ v₂ : NumTerm}
    (hc : ∀ ρ L, evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hv : ∀ ρ L, evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv [] s₁ s₂ (regIsForm progLen r k c₁ j v₁) (regIsForm progLen r k c₂ j v₂) := by
  dsimp only [regIsForm]; split_ifs
  · let hi1 := max c₁.maxVar v₁.maxVar + 1; let lo1 := hi1 + 1
    let hi2 := max c₂.maxVar v₂.maxVar + 1; let lo2 := hi2 + 1
    refine ⟨fun ρ L _ => by
        show evalSub s₁ ρ L v₁ < evalSub s₁ ρ L (lsBTerm k) ↔ evalSub s₂ ρ L v₂ < evalSub s₂ ρ L (lsBTerm k)
        rw [hv ρ L, evalSub_lsBTerm s₁ s₂ ρ L k],
      ⟨fun ρ L _ => evalSub_lsVTerm s₁ s₂ ρ L progLen r k,
       fun shi => ⟨fun ρ L _ => evalSub_lsPowBTerm _ _ ρ L k j,
         fun slo ρ L _ => by
           have hc1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ hi1 shi) lo1 slo) s₁ ρ L c₁
             fun y hy => by rw [updateEnv_ne _ _ (by dsimp [lo1, hi1]; omega),
               updateEnv_ne _ _ (by dsimp [hi1]; omega)]
           have hc2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ hi2 shi) lo2 slo) s₂ ρ L c₂
             fun y hy => by rw [updateEnv_ne _ _ (by dsimp [lo2, hi2]; omega),
               updateEnv_ne _ _ (by dsimp [hi2]; omega)]
           have hv1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ hi1 shi) lo1 slo) s₁ ρ L v₁
             fun y hy => by rw [updateEnv_ne _ _ (by dsimp [lo1, hi1]; omega),
               updateEnv_ne _ _ (by dsimp [hi1]; omega)]
           have hv2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ hi2 shi) lo2 slo) s₂ ρ L v₂
             fun y hy => by rw [updateEnv_ne _ _ (by dsimp [lo2, hi2]; omega),
               updateEnv_ne _ _ (by dsimp [hi2]; omega)]
           have hbEq := evalSub_lsBTerm (updateEnv (updateEnv s₁ hi1 shi) lo1 slo)
             (updateEnv (updateEnv s₂ hi2 shi) lo2 slo) ρ L k
           have hpEq := evalSub_lsPowBTerm (updateEnv (updateEnv s₁ hi1 shi) lo1 slo)
             (updateEnv (updateEnv s₂ hi2 shi) lo2 slo) ρ L k j
           show evalSub _ ρ L c₁ =
               ((updateEnv (updateEnv s₁ hi1 shi) lo1 slo hi1).evalLen ρ L * evalSub _ ρ L (lsBTerm k) +
                 evalSub _ ρ L v₁) * evalSub _ ρ L (lsPowBTerm k j) +
                 (updateEnv (updateEnv s₁ hi1 shi) lo1 slo lo1).evalLen ρ L ↔
             evalSub _ ρ L c₂ =
               ((updateEnv (updateEnv s₂ hi2 shi) lo2 slo hi2).evalLen ρ L * evalSub _ ρ L (lsBTerm k) +
                 evalSub _ ρ L v₂) * evalSub _ ρ L (lsPowBTerm k j) +
                 (updateEnv (updateEnv s₂ hi2 shi) lo2 slo lo2).evalLen ρ L
           rw [hc1, hc2, hc ρ L, hv1, hv2, hv ρ L, hbEq, hpEq,
               updateEnv_ne _ _ (by dsimp [lo1]; omega), updateEnv_same, updateEnv_same,
               updateEnv_ne _ _ (by dsimp [lo2]; omega), updateEnv_same,
               updateEnv_same]⟩⟩⟩
  · exact fun ρ L _ => by show evalSub s₁ ρ L v₁ = 0 ↔ evalSub s₂ ρ L v₂ = 0; rw [hv ρ L]

private theorem sameShape_modBForm {s₁ s₂ : Nat → NumTerm} (k : Nat) {q₁ x₁ r₁ q₂ x₂ r₂ : NumTerm}
    (hq : ∀ ρ L, evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hx : ∀ ρ L, evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂)
    (hr : ∀ ρ L, evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂) :
    SameArithShapeEnv [] s₁ s₂ (modBForm k q₁ x₁ r₁) (modBForm k q₂ x₂ r₂) := by
  let v1 := max q₁.maxVar (max x₁.maxVar r₁.maxVar) + 1
  let v2 := max q₂.maxVar (max x₂.maxVar r₂.maxVar) + 1
  dsimp only [modBForm]
  refine ⟨fun ρ L _ => by
      show evalSub s₁ ρ L r₁ < evalSub s₁ ρ L (lsBTerm k) ↔ evalSub s₂ ρ L r₂ < evalSub s₂ ρ L (lsBTerm k)
      rw [hr ρ L, evalSub_lsBTerm s₁ s₂ ρ L k],
    ⟨fun ρ L _ => hq ρ L, fun sq ρ L _ => by
      have hx1 := evalSub_congr_maxVar (updateEnv s₁ v1 sq) s₁ ρ L x₁
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [v1]; omega)]
      have hx2 := evalSub_congr_maxVar (updateEnv s₂ v2 sq) s₂ ρ L x₂
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [v2]; omega)]
      have hr1 := evalSub_congr_maxVar (updateEnv s₁ v1 sq) s₁ ρ L r₁
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [v1]; omega)]
      have hr2 := evalSub_congr_maxVar (updateEnv s₂ v2 sq) s₂ ρ L r₂
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp [v2]; omega)]
      have hbEq := evalSub_lsBTerm (updateEnv s₁ v1 sq) (updateEnv s₂ v2 sq) ρ L k
      show evalSub _ ρ L x₁ = (updateEnv s₁ v1 sq v1).evalLen ρ L * evalSub _ ρ L (lsBTerm k) + evalSub _ ρ L r₁ ↔
        evalSub _ ρ L x₂ = (updateEnv s₂ v2 sq v2).evalLen ρ L * evalSub _ ρ L (lsBTerm k) + evalSub _ ρ L r₂
      rw [hx1, hx2, hx ρ L, hr1, hr2, hr ρ L, hbEq, updateEnv_same, updateEnv_same]⟩⟩

private theorem sameShape_regsMatchForm {s₁ s₂ : Nat → NumTerm} (progLen r k : Nat)
    {u₁ v₁ u₂ v₂ : NumTerm}
    (upd₁ upd₂ : Nat → Option (NumTerm → SigmaB0Form))
    (hu : ∀ ρ L, evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hupd : ∀ j < r, match upd₁ j, upd₂ j with
      | none, none => True
      | some P₁, some P₂ => ∀ t,
          SameArithShapeEnv [] (updateEnv s₁ (max u₁.maxVar v₁.maxVar + 1) t)
            (updateEnv s₂ (max u₂.maxVar v₂.maxVar + 1) t)
            (P₁ (.var (max u₁.maxVar v₁.maxVar + 1))) (P₂ (.var (max u₂.maxVar v₂.maxVar + 1)))
      | _, _ => False) :
    SameArithShapeEnv [] s₁ s₂
      (regsMatchForm progLen r k u₁ v₁ upd₁) (regsMatchForm progLen r k u₂ v₂ upd₂) := by
  let g1 := max u₁.maxVar v₁.maxVar + 1; let g2 := max u₂.maxVar v₂.maxVar + 1
  have hFold : ∀ l : List Nat, (∀ j ∈ l, j < r) →
      SameArithShapeEnv [] s₁ s₂
        (l.foldr (fun j acc =>
          let clause : SigmaB0Form := match upd₁ j with
            | none => .bEx g1 (lsBTerm k)
                (.and (regIsForm progLen r k u₁ j (.var g1)) (regIsForm progLen r k v₁ j (.var g1)))
            | some P => .bEx g1 (lsBTerm k) (.and (regIsForm progLen r k v₁ j (.var g1)) (P (.var g1)))
          .and clause acc) (.const true))
        (l.foldr (fun j acc =>
          let clause : SigmaB0Form := match upd₂ j with
            | none => .bEx g2 (lsBTerm k)
                (.and (regIsForm progLen r k u₂ j (.var g2)) (regIsForm progLen r k v₂ j (.var g2)))
            | some P => .bEx g2 (lsBTerm k) (.and (regIsForm progLen r k v₂ j (.var g2)) (P (.var g2)))
          .and clause acc) (.const true)) := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro hl
        refine ⟨?_, ih (fun j hj => hl j (.tail _ hj))⟩
        have ha := hupd a (hl a (.head _))
        cases h1 : upd₁ a <;> cases h2 : upd₂ a <;> rw [h1, h2] at ha
        · refine ⟨fun ρ L _ => evalSub_lsBTerm s₁ s₂ ρ L k, fun t => ⟨?_, ?_⟩⟩
          · refine sameShape_regIsForm progLen r k a (fun ρ L => ?_)
              (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
            rw [evalSub_congr_maxVar _ s₁ ρ L u₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g1]; omega)],
                evalSub_congr_maxVar _ s₂ ρ L u₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g2]; omega)], hu]
          · refine sameShape_regIsForm progLen r k a (fun ρ L => ?_)
              (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
            rw [evalSub_congr_maxVar _ s₁ ρ L v₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g1]; omega)],
                evalSub_congr_maxVar _ s₂ ρ L v₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g2]; omega)], hv]
        · exact ha.elim
        · exact ha.elim
        · refine ⟨fun ρ L _ => evalSub_lsBTerm s₁ s₂ ρ L k, fun t => ⟨?_, ha t⟩⟩
          refine sameShape_regIsForm progLen r k a (fun ρ L => ?_)
            (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
          rw [evalSub_congr_maxVar _ s₁ ρ L v₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g1]; omega)],
              evalSub_congr_maxVar _ s₂ ρ L v₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp [g2]; omega)], hv]
  exact hFold (List.range r) (fun _ h => List.mem_range.mp h)

private theorem updateEnv_ne_lt (env : Nat → NumTerm) (x y : Nat) (t : NumTerm) (h : y < x) :
    updateEnv env x t y = env y := updateEnv_ne env t (by omega)

private theorem sameShape_lsInstrStepForm {s₁ s₂ : Nat → NumTerm} (progLen r k pc : Nat)
    (ins : LSInstr) {u₁ v₁ u₂ v₂ : NumTerm}
    (hu : ∀ ρ L, evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv [] s₁ s₂
      (lsInstrStepForm progLen r k pc ins u₁ v₁) (lsInstrStepForm progLen r k pc ins u₂ v₂) := by
  have hB : ∀ (e1 e2 : Nat → NumTerm) ρ L, evalSub e1 ρ L (lsBTerm k) = evalSub e2 ρ L (lsBTerm k) :=
    fun e1 e2 ρ L => evalSub_lsBTerm e1 e2 ρ L k
  have hu1 : ∀ (x : Nat) (t : NumTerm) (e : Nat → NumTerm) ρ L, u₁.maxVar < x →
      evalSub (updateEnv e x t) ρ L u₁ = evalSub e ρ L u₁ := fun x t e ρ L hx =>
    evalSub_congr_maxVar _ _ ρ L u₁ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
  have hu2 : ∀ (x : Nat) (t : NumTerm) (e : Nat → NumTerm) ρ L, u₂.maxVar < x →
      evalSub (updateEnv e x t) ρ L u₂ = evalSub e ρ L u₂ := fun x t e ρ L hx =>
    evalSub_congr_maxVar _ _ ρ L u₂ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
  have hv1 : ∀ (x : Nat) (t : NumTerm) (e : Nat → NumTerm) ρ L, v₁.maxVar < x →
      evalSub (updateEnv e x t) ρ L v₁ = evalSub e ρ L v₁ := fun x t e ρ L hx =>
    evalSub_congr_maxVar _ _ ρ L v₁ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
  have hv2 : ∀ (x : Nat) (t : NumTerm) (e : Nat → NumTerm) ρ L, v₂.maxVar < x →
      evalSub (updateEnv e x t) ρ L v₂ = evalSub e ρ L v₂ := fun x t e ρ L hx =>
    evalSub_congr_maxVar _ _ ρ L v₂ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
  cases ins <;> dsimp only [lsInstrStepForm, NumTerm.maxVar] <;> refine ⟨sameShape_pcIsForm r k pc hu, ?_⟩
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t
      exact sameShape_modBForm k
        (fun ρ L => (evalLen_numConst_char _ _ L).trans (evalLen_numConst_char _ _ L).symm)
        (fun ρ L => (evalLen_numConst_char _ _ L).trans (evalLen_numConst_char _ _ L).symm)
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; exact sameShape_modBForm k (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨?_, ?_⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · exact sameShape_modBForm k
          (fun ρ L => (evalLen_numConst_char 2 _ L).trans (evalLen_numConst_char 2 _ L).symm)
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨?_, ?_⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · refine ⟨⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same],
          fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt]⟩,
          fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt]⟩
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · exact sameShape_modBForm k
          (fun ρ L => (evalLen_numConst_char 2 _ L).trans (evalLen_numConst_char 2 _ L).symm)
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · exact sameShape_modBForm k (fun ρ L => hB _ _ ρ L)
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
    · trivial
  · refine ⟨sameShape_pcIsForm r k _ hv, sameShape_regsMatchForm progLen r k _ _ hu hv fun j _ => ?_⟩
    split_ifs
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · refine ⟨⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same],
          fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt]⟩,
         ⟨fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt],
          ⟨fun ρ L _ => hB _ _ ρ L, fun sq _ _ _ => by
            simp (discharger := omega) only [evalSub, NumTerm.evalLen,
              updateEnv_same, updateEnv_ne_lt]⟩⟩⟩
    · intro t; refine ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt])
      · exact sameShape_regIsForm progLen r k _
          (fun ρ L => by
            rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
                hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
          (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
      · refine ⟨⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same],
          fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
            updateEnv_same, updateEnv_ne_lt]⟩,
         ⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same],
          ⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same],
           fun srem _ _ _ => by
            simp (discharger := omega) only [evalSub, NumTerm.evalLen,
              updateEnv_same, updateEnv_ne_lt]⟩⟩⟩
    · trivial
  · refine ⟨sameShape_regsMatchForm progLen r k _ _ hu hv (fun _ _ => trivial),
      ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
          hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt])
    · exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
          hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · refine ⟨⟨fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt],
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv1 _ _ _ _ _ (by omega),
              hv2 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩,
       ⟨fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt],
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv1 _ _ _ _ _ (by omega),
              hv2 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩⟩
  · refine ⟨sameShape_regsMatchForm progLen r k _ _ hu hv (fun _ _ => trivial),
      ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨fun ρ L _ => hB _ _ ρ L, fun sb => ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
          hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt])
    · exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu1 _ _ _ _ _ (by omega),
          hu2 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · refine ⟨⟨fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt],
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv1 _ _ _ _ _ (by omega),
              hv2 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩,
       ⟨fun _ _ _ => by simp (discharger := omega) only [evalSub, NumTerm.evalLen,
          updateEnv_same, updateEnv_ne_lt],
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv1 _ _ _ _ _ (by omega),
              hv2 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩⟩
  · refine ⟨sameShape_regsMatchForm progLen r k _ _ hu hv (fun _ _ => trivial),
      ⟨fun ρ L _ => hB _ _ ρ L, fun sa => ⟨?_, ?_⟩⟩⟩
    · exact sameShape_regIsForm progLen r k _
        (fun ρ L => by rw [hu1 _ _ _ _ _ (by omega), hu2 _ _ _ _ _ (by omega), hu])
        (fun _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same])
    · refine ⟨⟨⟨rfl, fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same]⟩,
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩,
       ⟨⟨rfl, fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv_same]⟩,
        sameShape_pcIsForm r k _ fun ρ L => by
          rw [hv1 _ _ _ _ _ (by omega), hv2 _ _ _ _ _ (by omega), hv]⟩⟩
  · exact fun ρ L _ => by show evalSub s₁ ρ L v₁ = evalSub s₁ ρ L u₁ ↔ evalSub s₂ ρ L v₂ = evalSub s₂ ρ L u₂
                          rw [hv ρ L, hu ρ L]

private theorem sameShape_lsEdgeAtForm (M : LSMachine) (z : Nat) (_hz : 1 < z) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
      (lsEdgeAtForm M (.var 1)) (lsEdgeAtForm M (.var z)) := by
  let vT := lsVTerm M.prog.length M.numRegs M.spaceExp
  let u1 := 2; let v1 := 3; let u2 := z + 1; let v2 := z + 2
  have hPair : ∀ su sv,
      SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv)
        (updateEnv (updateEnv NumTerm.var u2 su) v2 sv)
        (lsEdgePairForm M (.var u1) (.var v1)) (lsEdgePairForm M (.var u2) (.var v2)) := fun su sv => by
    have hu : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv) ρ L (.var u1) =
        evalSub (updateEnv (updateEnv NumTerm.var u2 su) v2 sv) ρ L (.var u2) := fun _ _ => by
      simp (discharger := dsimp [u1, v1, u2, v2]; omega) only [evalSub, NumTerm.evalLen,
        updateEnv_same, updateEnv_ne_lt]
    have hv : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv) ρ L (.var v1) =
        evalSub (updateEnv (updateEnv NumTerm.var u2 su) v2 sv) ρ L (.var v2) := fun _ _ => by
      simp only [evalSub, NumTerm.evalLen, updateEnv_same]
    have hFold : ∀ l : List Nat,
        SameArithShapeEnv []
          (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv)
          (updateEnv (updateEnv NumTerm.var u2 su) v2 sv)
          (l.foldr (fun pc acc => match M.prog[pc]? with
            | none => acc
            | some ins => .or (lsInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var u1) (.var v1)) acc)
            (.const false))
          (l.foldr (fun pc acc => match M.prog[pc]? with
            | none => acc
            | some ins => .or (lsInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var u2) (.var v2)) acc)
            (.const false)) := fun l => by
      induction l with
      | nil => rfl
      | cons a tl ih =>
          dsimp only [List.foldr]
          cases M.prog[a]? with
          | none => exact ih
          | some ins => exact ⟨sameShape_lsInstrStepForm _ _ _ a ins hu hv, ih⟩
    exact hFold (List.range M.prog.length)
  dsimp only [lsEdgeAtForm, NumTerm.maxVar]
  refine ⟨fun ρ L _ => evalSub_lsVTerm _ _ ρ L _ _ _, fun su =>
    ⟨fun ρ L _ => evalSub_lsVTerm _ _ ρ L _ _ _, fun sv =>
      ⟨fun ρ L _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv 1).evalLen ρ L =
            (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv u1).evalLen ρ L * evalSub _ ρ L vT +
            (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv v1).evalLen ρ L ↔
          (updateEnv (updateEnv NumTerm.var u2 su) v2 sv z).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var u2 su) v2 sv u2).evalLen ρ L * evalSub _ ρ L vT +
            (updateEnv (updateEnv NumTerm.var u2 su) v2 sv v2).evalLen ρ L
        simp (discharger := dsimp [u1, v1, u2, v2]; omega) only [updateEnv_same, updateEnv_ne_lt]
        dsimp only [vT]
        rw [evalSub_lsVTerm _ _ ρ L M.prog.length M.numRegs M.spaceExp],
       hPair su sv⟩⟩⟩

private theorem sameShape_nlEdgeAtForm (M : NLMachine) (z : Nat) (_hz : 1 < z) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
      (nlEdgeAtForm M (.var 1)) (nlEdgeAtForm M (.var z)) := by
  let vT := lsVTerm M.prog.length M.numRegs M.spaceExp
  let u1 := 2; let v1 := 3; let u2 := z + 1; let v2 := z + 2
  have hPair : ∀ su sv,
      SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv)
        (updateEnv (updateEnv NumTerm.var u2 su) v2 sv)
        (nlEdgePairForm M (.var u1) (.var v1)) (nlEdgePairForm M (.var u2) (.var v2)) := fun su sv => by
    have hu : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv) ρ L (.var u1) =
        evalSub (updateEnv (updateEnv NumTerm.var u2 su) v2 sv) ρ L (.var u2) := fun _ _ => by
      simp (discharger := dsimp [u1, v1, u2, v2]; omega) only [evalSub, NumTerm.evalLen,
        updateEnv_same, updateEnv_ne_lt]
    have hv : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv) ρ L (.var v1) =
        evalSub (updateEnv (updateEnv NumTerm.var u2 su) v2 sv) ρ L (.var v2) := fun _ _ => by
      simp only [evalSub, NumTerm.evalLen, updateEnv_same]
    have hFold : ∀ l : List Nat,
        SameArithShapeEnv []
          (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv)
          (updateEnv (updateEnv NumTerm.var u2 su) v2 sv)
          (l.foldr (fun pc acc => match M.prog[pc]? with
            | none => acc
            | some ins => .or (nlInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var u1) (.var v1)) acc)
            (.const false))
          (l.foldr (fun pc acc => match M.prog[pc]? with
            | none => acc
            | some ins => .or (nlInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var u2) (.var v2)) acc)
            (.const false)) := fun l => by
      induction l with
      | nil => rfl
      | cons a tl ih =>
          dsimp only [List.foldr]
          cases M.prog[a]? with
          | none => exact ih
          | some ins =>
              cases ins with
              | det i => exact ⟨sameShape_lsInstrStepForm _ _ _ a i hu hv, ih⟩
              | nondetBranch n1 n2 =>
                  exact ⟨⟨sameShape_pcIsForm _ _ a hu,
                    ⟨sameShape_regsMatchForm _ _ _ _ _ hu hv (fun _ _ => trivial),
                     ⟨sameShape_pcIsForm _ _ _ hv, sameShape_pcIsForm _ _ _ hv⟩⟩⟩, ih⟩
    exact hFold (List.range M.prog.length)
  dsimp only [nlEdgeAtForm, NumTerm.maxVar]
  refine ⟨fun ρ L _ => evalSub_lsVTerm _ _ ρ L _ _ _, fun su =>
    ⟨fun ρ L _ => evalSub_lsVTerm _ _ ρ L _ _ _, fun sv =>
      ⟨fun ρ L _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv 1).evalLen ρ L =
            (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv u1).evalLen ρ L * evalSub _ ρ L vT +
            (updateEnv (updateEnv (updateEnv NumTerm.var 1 (.var z)) u1 su) v1 sv v1).evalLen ρ L ↔
          (updateEnv (updateEnv NumTerm.var u2 su) v2 sv z).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var u2 su) v2 sv u2).evalLen ρ L * evalSub _ ρ L vT +
            (updateEnv (updateEnv NumTerm.var u2 su) v2 sv v2).evalLen ρ L
        simp (discharger := dsimp [u1, v1, u2, v2]; omega) only [updateEnv_same, updateEnv_ne_lt]
        dsimp only [vT]
        rw [evalSub_lsVTerm _ _ ρ L M.prog.length M.numRegs M.spaceExp],
       hPair su sv⟩⟩⟩

private theorem sameShape_lsAcceptAtForm (M : LSMachine) (z : Nat) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
      (lsAcceptAtForm M (.var 1)) (lsAcceptAtForm M (.var z)) := by
  have hFold : ∀ l : List Nat,
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (l.foldr (lsAcceptStep M (.var 1)) (.const false))
        (l.foldr (lsAcceptStep M (.var z)) (.const false)) := fun l => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr, lsAcceptStep]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            cases ins with
            | halt b =>
                cases b with
                | false => exact ih
                | true =>
                    exact ⟨sameShape_pcIsForm _ _ a (fun _ _ => by
                      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl), ih⟩
            | _ => exact ih
  exact hFold (List.range M.prog.length)

private theorem sameShape_nlAcceptAtForm (M : NLMachine) (z : Nat) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
      (nlAcceptAtForm M (.var 1)) (nlAcceptAtForm M (.var z)) := by
  have hFold : ∀ l : List Nat,
      SameArithShapeEnv [] (updateEnv NumTerm.var 1 (.var z)) NumTerm.var
        (l.foldr (nlAcceptStep M (.var 1)) (.const false))
        (l.foldr (nlAcceptStep M (.var z)) (.const false)) := fun l => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
        dsimp only [List.foldr, nlAcceptStep]
        cases M.prog[a]? with
        | none => exact ih
        | some ins =>
            cases ins with
            | det i =>
                cases i with
                | halt b =>
                    cases b with
                    | false => exact ih
                    | true =>
                        exact ⟨sameShape_pcIsForm _ _ a (fun _ _ => by
                          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl), ih⟩
                | _ => exact ih
            | nondetBranch _ _ => exact ih
  exact hFold (List.range M.prog.length)

/-! ## Section 3: Semantic Agreement & Converse Theorems (`InL → VL`, `InNL → VNL`) -/

private theorem sat_lsEdgeAtForm (M : LSMachine) (x : Word) (u v : Nat)
    (hu : u < M.configCount x.length) (hv : v < M.configCount x.length) :
    let V := M.configCount x.length
    let B := lsRegBound M.spaceExp x.length
    satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) (singleStr x) (lsEdgeAtForm M (.var 1)) =
      decide (v = lsStepCfg M.prog M.numRegs B x u) := by
  let V := M.configCount x.length; let B := lsRegBound M.spaceExp x.length
  have hB : 0 < B := lsRegBound_pos M.spaceExp x.length
  have hV := lsVTerm_props M.prog.length M.numRegs M.spaceExp
  have hFold : ∀ (l : List Nat) (ρ' : Nat → Nat),
      (∀ pc ∈ l, pc < M.prog.length) → ρ' 2 < V → ρ' 3 < V →
      (satSigmaB0 ρ' (singleStr x)
        (l.foldr (fun pc acc => match M.prog[pc]? with
          | none => acc
          | some ins => .or (lsInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var 2) (.var 3)) acc)
          (.const false)) = true ↔
        ∃ pc ∈ l, pcOf B M.numRegs (ρ' 2) = pc ∧ ρ' 3 = lsStepCfg M.prog M.numRegs B x (ρ' 2)) :=
    fun l ρ' hl hu' hv' => by
      induction l with
      | nil => simp [satSigmaB0]
      | cons a tl ih =>
          dsimp only [List.foldr]
          have ha_lt : a < M.prog.length := hl a (.head _)
          cases hget : M.prog[a]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
          | some ins =>
              dsimp only [satSigmaB0]; rw [Bool.or_eq_true, ih (fun pc hpc => hl pc (.tail _ hpc))]
              rw [sat_lsInstrStepForm M.prog.length M.numRegs M.spaceExp a ins (.var 2) (.var 3) ρ' x
                    hu' hv' ha_lt]
              simp only [numTerm_eval_var]
              constructor
              · rintro (⟨hpc, hstep⟩ | ⟨pc, hpcMem, hpc, hstep⟩)
                · refine ⟨a, .head _, hpc, ?_⟩
                  dsimp only [lsStepCfg, lsStepState]
                  rw [show pcOf B M.numRegs (ρ' 2) = a from hpc, hget]; exact hstep
                · exact ⟨pc, .tail _ hpcMem, hpc, hstep⟩
              · rintro ⟨pc, hpcMem, hpc, hstep⟩
                rcases List.mem_cons.mp hpcMem with rfl | htl
                · left; refine ⟨hpc, ?_⟩
                  dsimp only [lsStepCfg, lsStepState] at hstep
                  rw [show pcOf B M.numRegs (ρ' 2) = pc from hpc, hget] at hstep; exact hstep
                · right; exact ⟨pc, htl, hpc, hstep⟩
  dsimp only [lsEdgeAtForm, lsEdgePairForm, satSigmaB0, NumTerm.maxVar]
  rw [hV.2.2]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u', hu', v', hv', heq, hpair⟩
    rw [hV.2.2] at hv'
    have heq' : u * V + v = u' * V + v' := by
      simpa [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hV.2.2, updateEnv,
        V, LSMachine.configCount, NLMachine.configCount] using heq
    have hu_eq : u' = u := by
      have h1 : (u * V + v) / V = (u' * V + v') / V := congrArg (· / V) heq'
      have hVpos : 0 < V := by omega
      rw [Nat.mul_comm u V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv, Nat.add_zero,
          Nat.mul_comm u' V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt (show v' < V from hv'), Nat.add_zero] at h1
      exact h1.symm
    have hv_eq : v' = v := by subst hu_eq; omega
    subst hu_eq hv_eq
    have hρ2 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u' * V + v')) 2 u') 3 v' 2 = u' := by
      simp [updateEnv]
    have hρ3 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u' * V + v')) 2 u') 3 v' 3 = v' := by
      simp [updateEnv]
    rw [hFold (List.range M.prog.length) _ (fun _ h => List.mem_range.mp h)
          (by rw [hρ2]; exact hu') (by rw [hρ3]; exact hv'), hρ2, hρ3] at hpair
    obtain ⟨_, _, _, hst⟩ := hpair
    exact hst
  · intro hst
    refine ⟨u, hu, v, by rw [hV.2.2]; exact hv, ?_, ?_⟩
    · simp only [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hV.2.2, updateEnv,
        show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 3 by decide,
        ↓reduceIte]; rfl
    · have hρ2 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v 2 = u := by
        simp [updateEnv]
      have hρ3 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v 3 = v := by
        simp [updateEnv]
      rw [hFold (List.range M.prog.length)
            (updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v)
            (fun _ h => List.mem_range.mp h)
            (by rw [hρ2]; exact hu) (by rw [hρ3]; exact hv), hρ2, hρ3]
      refine ⟨pcOf B M.numRegs u, List.mem_range.mpr ?_, rfl, hst⟩
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by
        have : u < M.prog.length * B ^ M.numRegs := hu
        rw [Nat.mul_comm]; exact this)

private theorem sat_nlEdgeAtForm (M : NLMachine) (x : Word) (u v : Nat)
    (hu : u < M.configCount x.length) (hv : v < M.configCount x.length) :
    let V := M.configCount x.length
    let B := lsRegBound M.spaceExp x.length
    satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) (singleStr x) (nlEdgeAtForm M (.var 1)) =
      nlStep M.prog M.numRegs B x u v := by
  let V := M.configCount x.length; let B := lsRegBound M.spaceExp x.length
  have hB : 0 < B := lsRegBound_pos M.spaceExp x.length
  have hV := lsVTerm_props M.prog.length M.numRegs M.spaceExp
  have hFold : ∀ (l : List Nat) (ρ' : Nat → Nat),
      (∀ pc ∈ l, pc < M.prog.length) → ρ' 2 < V → ρ' 3 < V →
      (satSigmaB0 ρ' (singleStr x)
        (l.foldr (fun pc acc => match M.prog[pc]? with
          | none => acc
          | some ins => .or (nlInstrStepForm M.prog.length M.numRegs M.spaceExp pc ins (.var 2) (.var 3)) acc)
          (.const false)) = true ↔
        ∃ pc ∈ l, pcOf B M.numRegs (ρ' 2) = pc ∧ nlStep M.prog M.numRegs B x (ρ' 2) (ρ' 3) = true) :=
    fun l ρ' hl hu' hv' => by
      induction l with
      | nil => simp [satSigmaB0]
      | cons a tl ih =>
          dsimp only [List.foldr]
          have ha_lt : a < M.prog.length := hl a (.head _)
          cases hget : M.prog[a]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
          | some ins =>
              dsimp only [satSigmaB0]; rw [Bool.or_eq_true, ih (fun pc hpc => hl pc (.tail _ hpc))]
              rw [sat_nlInstrStepForm M.prog.length M.numRegs M.spaceExp a ins (.var 2) (.var 3) ρ' x
                    hu' hv' ha_lt]
              simp only [numTerm_eval_var]
              have hlt : ρ' 2 < M.prog.length * B ^ M.numRegs ∧ ρ' 3 < M.prog.length * B ^ M.numRegs :=
                ⟨hu', hv'⟩
              cases ins with
              | det i =>
                  constructor
                  · rintro (⟨hpc, hstep⟩ | ⟨pc, hpcMem, hpc, hstep⟩)
                    · refine ⟨a, .head _, hpc, ?_⟩
                      dsimp only [nlStep]; simp only [hlt]
                      rw [show pcOf B M.numRegs (ρ' 2) = a from hpc, hget]
                      exact decide_eq_true hstep
                    · exact ⟨pc, .tail _ hpcMem, hpc, hstep⟩
                  · rintro ⟨pc, hpcMem, hpc, hstep⟩
                    rcases List.mem_cons.mp hpcMem with rfl | htl
                    · left; refine ⟨hpc, ?_⟩
                      dsimp only [nlStep] at hstep; simp only [hlt] at hstep
                      rw [show pcOf B M.numRegs (ρ' 2) = pc from hpc, hget] at hstep
                      exact of_decide_eq_true hstep
                    · exact Or.inr ⟨pc, htl, hpc, hstep⟩
              | nondetBranch n1 n2 =>
                  constructor
                  · rintro (⟨hpc, hstep⟩ | ⟨pc, hpcMem, hpc, hstep⟩)
                    · refine ⟨a, .head _, hpc, ?_⟩
                      dsimp only [nlStep]; simp only [hlt]
                      rw [show pcOf B M.numRegs (ρ' 2) = a from hpc, hget]
                      exact decide_eq_true hstep
                    · exact ⟨pc, .tail _ hpcMem, hpc, hstep⟩
                  · rintro ⟨pc, hpcMem, hpc, hstep⟩
                    rcases List.mem_cons.mp hpcMem with rfl | htl
                    · left; refine ⟨hpc, ?_⟩
                      dsimp only [nlStep] at hstep; simp only [hlt] at hstep
                      rw [show pcOf B M.numRegs (ρ' 2) = pc from hpc, hget] at hstep
                      exact of_decide_eq_true hstep
                    · exact Or.inr ⟨pc, htl, hpc, hstep⟩
  dsimp only [nlEdgeAtForm, nlEdgePairForm, satSigmaB0, NumTerm.maxVar]
  rw [hV.2.2]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u', hu', v', hv', heq, hpair⟩
    rw [hV.2.2] at hv'
    have heq' : u * V + v = u' * V + v' := by
      simpa [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hV.2.2, updateEnv,
        V, LSMachine.configCount, NLMachine.configCount] using heq
    have hu_eq : u' = u := by
      have h1 : (u * V + v) / V = (u' * V + v') / V := congrArg (· / V) heq'
      have hVpos : 0 < V := by omega
      rw [Nat.mul_comm u V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv, Nat.add_zero,
          Nat.mul_comm u' V, Nat.mul_add_div hVpos, Nat.div_eq_of_lt (show v' < V from hv'), Nat.add_zero] at h1
      exact h1.symm
    have hv_eq : v' = v := by subst hu_eq; omega
    subst hu_eq hv_eq
    have hρ2 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u' * V + v')) 2 u') 3 v' 2 = u' := by
      simp [updateEnv]
    have hρ3 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u' * V + v')) 2 u') 3 v' 3 = v' := by
      simp [updateEnv]
    rw [hFold (List.range M.prog.length) _ (fun _ h => List.mem_range.mp h)
          (by rw [hρ2]; exact hu') (by rw [hρ3]; exact hv'), hρ2, hρ3] at hpair
    obtain ⟨_, _, _, hst⟩ := hpair
    exact hst
  · intro hst
    refine ⟨u, hu, v, by rw [hV.2.2]; exact hv, ?_, ?_⟩
    · simp only [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, hV.2.2, updateEnv,
        show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 3 by decide,
        ↓reduceIte]; rfl
    · have hρ2 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v 2 = u := by
        simp [updateEnv]
      have hρ3 : updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v 3 = v := by
        simp [updateEnv]
      rw [hFold (List.range M.prog.length)
            (updateEnv (updateEnv (updateEnv (fun _ => 0) 1 (u * V + v)) 2 u) 3 v)
            (fun _ h => List.mem_range.mp h)
            (by rw [hρ2]; exact hu) (by rw [hρ3]; exact hv), hρ2, hρ3]
      refine ⟨pcOf B M.numRegs u, List.mem_range.mpr ?_, rfl, hst⟩
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by
        have : u < M.prog.length * B ^ M.numRegs := hu
        rw [Nat.mul_comm]; exact this)

private theorem sat_lsAcceptAtForm (M : LSMachine) (x : Word) (c : Nat)
    (hc : c < M.configCount x.length) :
    satSigmaB0 (updateEnv (fun _ => 0) 1 c) (singleStr x) (lsAcceptAtForm M (.var 1)) =
      lsIsHaltWith M.prog M.numRegs (lsRegBound M.spaceExp x.length) c true := by
  let B := lsRegBound M.spaceExp x.length
  have hpc_lt : pcOf B M.numRegs c < M.prog.length := by
    dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by
      have : c < M.prog.length * B ^ M.numRegs := hc
      rw [Nat.mul_comm]; exact this)
  have hFold : ∀ l : List Nat,
      satSigmaB0 (updateEnv (fun _ => 0) 1 c) (singleStr x)
        (l.foldr (lsAcceptStep M (.var 1)) (.const false)) = true ↔
        ∃ pc ∈ l, M.prog[pc]? = some (LSInstr.halt true) ∧ pcOf B M.numRegs c = pc := fun l => by
    induction l with
    | nil => simp [satSigmaB0]
    | cons a tl ih =>
        dsimp only [List.foldr, lsAcceptStep]
        by_cases hA : M.prog[a]? = some (LSInstr.halt true)
        · rw [hA]; dsimp only [satSigmaB0]; rw [Bool.or_eq_true, sat_pcIsForm, decide_eq_true_eq, ih]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact ⟨fun h => h.elim (fun heq => ⟨a, .head _, hA, heq⟩)
              (fun ⟨pc, h1, h2, h3⟩ => ⟨pc, .tail _ h1, h2, h3⟩),
            fun ⟨pc, h1, h2, h3⟩ => by
              rcases List.mem_cons.mp h1 with rfl | htl
              · exact Or.inl h3
              · exact Or.inr ⟨pc, htl, h2, h3⟩⟩
        · have hNot : (match M.prog[a]? with
              | some (LSInstr.halt true) => (pcIsForm M.numRegs M.spaceExp (.var 1) a).or
                  (tl.foldr (lsAcceptStep M (.var 1)) (.const false))
              | _ => tl.foldr (lsAcceptStep M (.var 1)) (.const false)) =
              tl.foldr (lsAcceptStep M (.var 1)) (.const false) := by
            cases hget : M.prog[a]? with
            | none => rfl
            | some ins => cases ins with
              | halt b => cases b with | false => rfl | true => exact (hA hget).elim
              | _ => rfl
          rw [hNot, ih]
          exact ⟨fun ⟨pc, h1, h2, h3⟩ => ⟨pc, .tail _ h1, h2, h3⟩,
            fun ⟨pc, h1, h2, h3⟩ => by
              rcases List.mem_cons.mp h1 with rfl | htl
              · exact (hA h2).elim
              · exact ⟨pc, htl, h2, h3⟩⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only [lsAcceptAtForm, lsIsHaltWith]
  refine (hFold (List.range M.prog.length)).trans ⟨?_, ?_⟩
  · rintro ⟨pc, _, hget, hpc⟩; rw [hpc, hget]; rfl
  · intro h
    cases hget : M.prog[pcOf B M.numRegs c]? with
    | none => rw [hget] at h; cases h
    | some ins =>
        rw [hget] at h
        cases ins with
        | halt b =>
            cases b with
            | false => cases h
            | true => exact ⟨pcOf B M.numRegs c, List.mem_range.mpr hpc_lt, hget, rfl⟩
        | _ => cases h

private theorem sat_nlAcceptAtForm (M : NLMachine) (x : Word) (c : Nat)
    (hc : c < M.configCount x.length) :
    satSigmaB0 (updateEnv (fun _ => 0) 1 c) (singleStr x) (nlAcceptAtForm M (.var 1)) =
      M.isAcceptCfg x.length c := by
  let B := lsRegBound M.spaceExp x.length
  have hpc_lt : pcOf B M.numRegs c < M.prog.length := by
    dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by
      have : c < M.prog.length * B ^ M.numRegs := hc
      rw [Nat.mul_comm]; exact this)
  have hFold : ∀ l : List Nat,
      satSigmaB0 (updateEnv (fun _ => 0) 1 c) (singleStr x)
        (l.foldr (nlAcceptStep M (.var 1)) (.const false)) = true ↔
        ∃ pc ∈ l, M.prog[pc]? = some (NLInstr.det (LSInstr.halt true)) ∧ pcOf B M.numRegs c = pc := fun l => by
    induction l with
    | nil => simp [satSigmaB0]
    | cons a tl ih =>
        dsimp only [List.foldr, nlAcceptStep]
        by_cases hA : M.prog[a]? = some (NLInstr.det (LSInstr.halt true))
        · rw [hA]; dsimp only [satSigmaB0]; rw [Bool.or_eq_true, sat_pcIsForm, decide_eq_true_eq, ih]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact ⟨fun h => h.elim (fun heq => ⟨a, .head _, hA, heq⟩)
              (fun ⟨pc, h1, h2, h3⟩ => ⟨pc, .tail _ h1, h2, h3⟩),
            fun ⟨pc, h1, h2, h3⟩ => by
              rcases List.mem_cons.mp h1 with rfl | htl
              · exact Or.inl h3
              · exact Or.inr ⟨pc, htl, h2, h3⟩⟩
        · have hNot : (match M.prog[a]? with
              | some (NLInstr.det (LSInstr.halt true)) => (pcIsForm M.numRegs M.spaceExp (.var 1) a).or
                  (tl.foldr (nlAcceptStep M (.var 1)) (.const false))
              | _ => tl.foldr (nlAcceptStep M (.var 1)) (.const false)) =
              tl.foldr (nlAcceptStep M (.var 1)) (.const false) := by
            cases hget : M.prog[a]? with
            | none => rfl
            | some ins => cases ins with
              | nondetBranch _ _ => rfl
              | det i => cases i with
                | halt b => cases b with | false => rfl | true => exact (hA hget).elim
                | _ => rfl
          rw [hNot, ih]
          exact ⟨fun ⟨pc, h1, h2, h3⟩ => ⟨pc, .tail _ h1, h2, h3⟩,
            fun ⟨pc, h1, h2, h3⟩ => by
              rcases List.mem_cons.mp h1 with rfl | htl
              · exact (hA h2).elim
              · exact ⟨pc, htl, h2, h3⟩⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only [nlAcceptAtForm, NLMachine.isAcceptCfg]
  refine (hFold (List.range M.prog.length)).trans ⟨?_, ?_⟩
  · rintro ⟨pc, _, hget, hpc⟩; rw [hpc, hget]
  · intro h
    cases hget : M.prog[pcOf B M.numRegs c]? with
    | none => rw [hget] at h; cases h
    | some ins =>
        rw [hget] at h
        cases ins with
        | det i =>
            cases i with
            | halt b =>
                cases b with
                | false => cases h
                | true => exact ⟨pcOf B M.numRegs c, List.mem_range.mpr hpc_lt, hget, rfl⟩
            | _ => cases h
        | nondetBranch _ _ => cases h

/-- **Converse `VL` Characterization (`L ⊆ VL`):**
Every language `L` decided by a well-formed deterministic `O(log n)`-space machine (`InL L`) is
provably defined in Cook–Nguyen's theory `VL` (`ProvablyDefinesLangCN .vl L`). -/
theorem inL_to_provablyDefinesLang_vl {L : Word → Bool} (hL : InL L) :
    ProvablyDefinesLangCN .vl L := by
  obtain ⟨M, hM, hAcc⟩ := hL
  let aTerm := lsVTerm M.prog.length M.numRegs M.spaceExp
  have ha := lsVTerm_props M.prog.length M.numRegs M.spaceExp
  let edgeAt := lsEdgeAtForm M
  let acceptAt := lsAcceptAtForm M
  let φ := packedGraphSpec 1 aTerm edgeAt acceptAt (fun Y => pathFormShifted Y aTerm)
  refine ⟨packTriLenTerm aTerm, packTriOutIdx aTerm, φ,
    by dsimp only [aTerm, packTriLenTerm, pathLenTerm, NumTerm.maxVar]; have := ha.1; omega,
    fun U hU => by
      dsimp only [aTerm, packTriLenTerm, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 U hU],
    by dsimp only [aTerm, packTriOutIdx, pathLenTerm, NumTerm.maxVar]; have := ha.1; omega,
    fun U hU => by
      dsimp only [aTerm, packTriOutIdx, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 U hU],
    ⟨vl_pack_path_proof aTerm edgeAt acceptAt ha.1 ha.2.1
      (fun U hU => lsEdgeAtForm_hasStrVar M (.var 1) U hU rfl)
      (fun U hU => lsAcceptAtForm_hasStrVar M (.var 1) U hU rfl)
      (fun z hz => sameShape_lsEdgeAtForm M z hz)
      (fun z _ => sameShape_lsAcceptAtForm M z)⟩, ?_⟩
  intro x y _ hsat
  let V := M.configCount x.length
  let B := lsRegBound M.spaceExp x.length
  have hB : 0 < B := lsRegBound_pos M.spaceExp x.length
  have hVpos : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos hB)
  let σy := updateEnv (singleStr x) 1 y
  have ha_ev : ∀ ρ, aTerm.eval ρ σy = V := fun ρ => by
    rw [numTerm_eval_updateStr_unused' 1 y ρ (singleStr x) aTerm (ha.2.1 1 (by decide))]
    exact ha.2.2 ρ x
  dsimp only [φ, packedGraphSpec, satSigmaB0] at hsat
  rw [Bool.and_eq_true, Bool.and_eq_true] at hsat
  obtain ⟨hEdgeSlice, hPathSlice, hOutIff⟩ := hsat
  -- Step 1: `y[u * V + v] = decide (v = lsStepCfg ... u)` for all `u, v < V`
  have hEdge : ∀ u < V, ∀ v < V,
      OracleCircuit.lookup y (u * V + v) = decide (v = lsStepCfg M.prog M.numRegs B x u) := fun u hu v hv => by
    simp only [List.all_eq_true, List.mem_range] at hEdgeSlice
    have hlt : u * V + v < (NumTerm.mul aTerm aTerm).eval (fun _ => 0) σy := by
      show u * V + v < aTerm.eval (fun _ => 0) σy * aTerm.eval (fun _ => 0) σy
      rw [ha_ev]; exact mul_add_lt_char u v V V hu hv
    have hi := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hEdgeSlice (u * V + v) hlt))
    have hlhs : satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) σy (.mem (.var 1) 1) =
        OracleCircuit.lookup y (u * V + v) := by
      simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, σy, updateEnv_same]
    have hrhs : satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) σy (edgeAt (.var 1)) =
        decide (v = lsStepCfg M.prog M.numRegs B x u) := by
      rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (edgeAt (.var 1)) _
            (lsEdgeAtForm_hasStrVar M (.var 1) 1 (by decide) rfl)]
      exact sat_lsEdgeAtForm M x u v hu hv
    rw [hlhs, hrhs] at hi; exact hi
  -- Step 2: `y[V * V + t * V + v] = decide (v = lsRunCfg ... 0 t)` for all `t ≤ V, v < V`
  have hPath : ∀ t ≤ V, ∀ v < V,
      OracleCircuit.lookup y (V * V + (t * V + v)) =
        decide (v = lsRunCfg M.prog M.numRegs B x 0 t) := by
    dsimp only [pathFormShifted, satSigmaB0] at hPathSlice
    rw [Bool.and_eq_true] at hPathSlice
    obtain ⟨hBase, hStep⟩ := hPathSlice
    have hRunLt : ∀ t, lsRunCfg M.prog M.numRegs B x 0 t < V := fun t => by
      induction t with
      | zero => exact hVpos
      | succ t ih =>
          have hstep : lsRunCfg M.prog M.numRegs B x 0 (t + 1) =
              lsStepCfg M.prog M.numRegs B x (lsRunCfg M.prog M.numRegs B x 0 t) := by
            clear ih
            have hgen : ∀ c, lsRunCfg M.prog M.numRegs B x c (t + 1) =
                lsStepCfg M.prog M.numRegs B x (lsRunCfg M.prog M.numRegs B x c t) := by
              induction t with
              | zero => intro c; rfl
              | succ t' ih' => intro c; exact ih' (lsStepCfg M.prog M.numRegs B x c)
            exact hgen 0
          rw [hstep]; exact lsStepCfg_lt M.prog M.numRegs B hB x ih
    have hRunSucc : ∀ t, lsRunCfg M.prog M.numRegs B x 0 (t + 1) =
        lsStepCfg M.prog M.numRegs B x (lsRunCfg M.prog M.numRegs B x 0 t) := fun t => by
      have hgen : ∀ c, lsRunCfg M.prog M.numRegs B x c (t + 1) =
          lsStepCfg M.prog M.numRegs B x (lsRunCfg M.prog M.numRegs B x c t) := by
        induction t with
        | zero => intro c; rfl
        | succ t' ih' => intro c; exact ih' (lsStepCfg M.prog M.numRegs B x c)
      exact hgen 0
    intro t ht
    induction t with
    | zero =>
        intro v hv
        simp only [List.all_eq_true, List.mem_range] at hBase
        have hvb := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hBase v (by rw [ha_ev]; exact hv)))
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, σy,
          show aTerm.evalLen (updateEnv (fun _ => 0) (aTerm.maxVar + 1 + 1) v)
            (fun U => (σy U).length) = V from ha_ev _] at hvb
        rw [Nat.zero_mul, Nat.zero_add, hvb]; rfl
    | succ t ih =>
        intro v hv
        have htLt : t < V := by omega
        simp only [List.all_eq_true, List.mem_range] at hStep
        have htv := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans
          (hStep t (by rw [ha_ev]; exact htLt) v (by rw [ha_ev]; exact hv)))
        let tV := aTerm.maxVar + 1; let vV := tV + 1; let uV := vV + 1
        set ρ₂ := updateEnv (updateEnv (fun _ => 0) tV t) vV v
        have hlhs : satSigmaB0 ρ₂ σy (.mem (.add (.mul aTerm aTerm)
            (.add (.mul (.add (.var tV) .one) aTerm) (.var vV))) 1) =
            OracleCircuit.lookup y (V * V + ((t + 1) * V + v)) := by
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [show aTerm.evalLen ρ₂ (fun U => (σy U).length) = V from ha_ev ρ₂]
          simp [ρ₂, σy, updateEnv, show tV ≠ vV by dsimp [vV]; omega]
        rw [hlhs] at htv; rw [htv]
        dsimp only [satSigmaB0]
        rw [ha_ev ρ₂]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        have hDet : ∀ u < V,
            satSigmaB0 (updateEnv ρ₂ uV u) σy (detEdgeForm 1 aTerm (.var uV) (.var vV)) = true ↔
              v = lsStepCfg M.prog M.numRegs B x u := fun u hu => by
          dsimp only [detEdgeForm, satSigmaB0]
          let wV := max aTerm.maxVar (max (NumTerm.var uV).maxVar (NumTerm.var vV).maxVar) + 1
          have hρu : updateEnv ρ₂ uV u uV = u := updateEnv_same _ _ _
          have hρv : updateEnv ρ₂ uV u vV = v := by
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by dsimp [uV]; omega), updateEnv_same]
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
            Bool.not_eq_true']
          have hMemUV : OracleCircuit.lookup (σy 1)
              ((NumTerm.add (.mul (.var uV) aTerm) (.var vV)).eval (updateEnv ρ₂ uV u) σy) =
              decide (v = lsStepCfg M.prog M.numRegs B x u) := by
            show OracleCircuit.lookup y (updateEnv ρ₂ uV u uV * aTerm.eval (updateEnv ρ₂ uV u) σy +
                updateEnv ρ₂ uV u vV) = _
            rw [hρu, hρv, ha_ev, hEdge u hu v hv]
          have hMemUW : ∀ w < V, OracleCircuit.lookup (σy 1)
              ((NumTerm.add (.mul (.var uV) aTerm) (.var wV)).eval (updateEnv (updateEnv ρ₂ uV u) wV w) σy) =
              decide (w = lsStepCfg M.prog M.numRegs B x u) := fun w hw => by
            show OracleCircuit.lookup y
              (updateEnv (updateEnv ρ₂ uV u) wV w uV * aTerm.eval _ σy +
                updateEnv (updateEnv ρ₂ uV u) wV w wV) = _
            rw [updateEnv_ne _ _ (by dsimp [wV, NumTerm.maxVar]; omega), hρu, updateEnv_same, ha_ev, hEdge u hu w hw]
          constructor
          · rintro (⟨h1, _⟩ | ⟨hnone, _⟩)
            · rw [hMemUV] at h1; exact of_decide_eq_true h1
            · exfalso
              have hst_lt : lsStepCfg M.prog M.numRegs B x u < V := lsStepCfg_lt M.prog M.numRegs B hB x hu
              have hbad := hnone (lsStepCfg M.prog M.numRegs B x u) (by rw [ha_ev]; exact hst_lt)
              rw [hMemUW _ hst_lt] at hbad; simp at hbad
          · intro heq; left
            refine ⟨by rw [hMemUV]; exact decide_eq_true heq, fun w hw => ?_⟩
            have hw' : w < v := by simpa [NumTerm.eval, NumTerm.evalLen, hρv] using hw
            rw [hMemUW w (by omega)]; exact decide_eq_false (by omega)
        constructor
        · rintro ⟨u, hu, h1, h2⟩
          have h1' : OracleCircuit.lookup y (V * V + (t * V + u)) = true := by
            have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul (.var tV) aTerm) (.var uV))).eval
                (updateEnv ρ₂ uV u) σy = V * V + (t * V + u) := by
              show aTerm.eval _ σy * aTerm.eval _ σy +
                (updateEnv ρ₂ uV u tV * aTerm.eval _ σy + updateEnv ρ₂ uV u uV) = _
              rw [ha_ev, updateEnv_ne _ _ (by dsimp [uV, vV]; omega), updateEnv_same]
              dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by dsimp [vV]; omega), updateEnv_same]
            dsimp only [tV, vV, uV, σy] at hidx
            simpa [σy, updateEnv_same, hidx] using h1
          rw [ih (Nat.le_of_lt htLt) u hu] at h1'
          have hu_eq : u = lsRunCfg M.prog M.numRegs B x 0 t := of_decide_eq_true h1'
          rw [hRunSucc, ← hu_eq]; exact (hDet u hu).mp h2
        · intro heq
          let u := lsRunCfg M.prog M.numRegs B x 0 t
          have hu : u < V := hRunLt t
          refine ⟨u, hu, ?_, (hDet u hu).mpr (by rw [← hRunSucc]; exact heq)⟩
          have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul (.var tV) aTerm) (.var uV))).eval
              (updateEnv ρ₂ uV u) σy = V * V + (t * V + u) := by
            show aTerm.eval _ σy * aTerm.eval _ σy +
              (updateEnv ρ₂ uV u tV * aTerm.eval _ σy + updateEnv ρ₂ uV u uV) = _
            rw [ha_ev, updateEnv_ne _ _ (by dsimp [uV, vV]; omega), updateEnv_same]
            dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by dsimp [vV]; omega), updateEnv_same]
          dsimp only [tV, vV, uV, σy] at hidx
          simp [updateEnv_same, hidx, ih (Nat.le_of_lt htLt) u hu, u]
  -- Step 3: Read output bit `y[packTriOutIdx]`
  have hOutEq := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans hOutIff)
  have houtIdx_ev : (packTriOutIdx aTerm).eval (fun _ => 0) (singleStr x) = V * V + (V + 1) * V := by
    show aTerm.eval (fun _ => 0) (singleStr x) * aTerm.eval (fun _ => 0) (singleStr x) +
      (aTerm.eval (fun _ => 0) (singleStr x) + 1) * aTerm.eval (fun _ => 0) (singleStr x) = _
    rw [ha.2.2]; rfl
  have houtIdx_ev' : (packTriOutIdx aTerm).eval (fun _ => 0) σy = V * V + (V + 1) * V := by
    rw [numTerm_eval_updateStr_unused' 1 y _ _ (packTriOutIdx aTerm)
      (by dsimp [aTerm, packTriOutIdx, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 1 (by decide)])]
    exact houtIdx_ev
  rw [houtIdx_ev]
  have hlhs : satSigmaB0 (fun _ => 0) σy (.mem (packTriOutIdx aTerm) 1) =
      OracleCircuit.lookup y (V * V + (V + 1) * V) := by
    dsimp only [satSigmaB0]; rw [houtIdx_ev']; simp [σy, updateEnv_same]
  rw [hlhs] at hOutEq; rw [hOutEq]
  dsimp only [satSigmaB0]; rw [ha_ev]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  let cEnd := lsRunCfg M.prog M.numRegs B x 0 V
  have hcEnd_lt : cEnd < V := by
    have hgen : ∀ t, lsRunCfg M.prog M.numRegs B x 0 t < V := fun t => by
      induction t with
      | zero => exact hVpos
      | succ t ih =>
          have hgen2 : ∀ c, lsRunCfg M.prog M.numRegs B x c (t + 1) =
              lsStepCfg M.prog M.numRegs B x (lsRunCfg M.prog M.numRegs B x c t) := by
            clear ih
            induction t with
            | zero => intro _; rfl
            | succ _ ih' => intro c; exact ih' (lsStepCfg M.prog M.numRegs B x c)
          rw [hgen2 0]; exact lsStepCfg_lt M.prog M.numRegs B hB x ih
    exact hgen V
  have hHalt : lsIsHaltWith M.prog M.numRegs B cEnd (L x) = true := hAcc x
  have hAcceptIff : lsIsHaltWith M.prog M.numRegs B cEnd true = true ↔ L x = true := by
    dsimp only [lsIsHaltWith] at hHalt ⊢
    cases hget : M.prog[pcOf B M.numRegs cEnd]? with
    | none => rw [hget] at hHalt; cases hHalt
    | some ins =>
        rw [hget] at hHalt
        cases ins with
        | halt b =>
            have hbEq : b = L x := beq_iff_eq.mp hHalt
            subst hbEq; simp
        | _ => cases hHalt
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    have h1' : OracleCircuit.lookup y (V * V + (V * V + c)) = true := by
      have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul aTerm aTerm) (.var 1))).eval
          (updateEnv (fun _ => 0) 1 c) σy = V * V + (V * V + c) := by
        show aTerm.eval _ σy * aTerm.eval _ σy + (aTerm.eval _ σy * aTerm.eval _ σy +
          updateEnv (fun _ => 0) 1 c 1) = _
        rw [ha_ev, updateEnv_same]
      simpa [σy, updateEnv_same, hidx] using h1
    rw [hPath V (Nat.le_refl V) c hc] at h1'
    have hceq : c = cEnd := of_decide_eq_true h1'
    subst hceq
    rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (acceptAt (.var 1)) _
          (lsAcceptAtForm_hasStrVar M (.var 1) 1 (by decide) rfl),
        sat_lsAcceptAtForm M x cEnd hc] at h2
    exact hAcceptIff.mp h2
  · intro hLx
    refine ⟨cEnd, hcEnd_lt, ?_, ?_⟩
    · have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul aTerm aTerm) (.var 1))).eval
          (updateEnv (fun _ => 0) 1 cEnd) σy = V * V + (V * V + cEnd) := by
        show aTerm.eval _ σy * aTerm.eval _ σy + (aTerm.eval _ σy * aTerm.eval _ σy +
          updateEnv (fun _ => 0) 1 cEnd 1) = _
        rw [ha_ev, updateEnv_same]
      simp [σy, updateEnv_same, hidx, hPath V (Nat.le_refl V) cEnd hcEnd_lt, cEnd]
    · rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (acceptAt (.var 1)) _
            (lsAcceptAtForm_hasStrVar M (.var 1) 1 (by decide) rfl),
          sat_lsAcceptAtForm M x cEnd hcEnd_lt]
      exact hAcceptIff.mpr hLx

/-- **Converse `VNL` Characterization (`NL ⊆ VNL`):**
Every language `L` accepted by a well-formed nondeterministic `O(log n)`-space machine (`InNL L`)
is provably defined in Cook–Nguyen's theory `VNL` (`ProvablyDefinesLangCN .vnl L`). -/
theorem inNL_to_provablyDefinesLang_vnl {L : Word → Bool} (hL : InNL L) :
    ProvablyDefinesLangCN .vnl L := by
  obtain ⟨M, hM, hAcc⟩ := hL
  let aTerm := lsVTerm M.prog.length M.numRegs M.spaceExp
  have ha := lsVTerm_props M.prog.length M.numRegs M.spaceExp
  let edgeAt := nlEdgeAtForm M
  let acceptAt := nlAcceptAtForm M
  let φ := packedGraphSpec 1 aTerm edgeAt acceptAt (fun Y => connFormShifted Y aTerm)
  refine ⟨packTriLenTerm aTerm, packTriOutIdx aTerm, φ,
    by dsimp only [aTerm, packTriLenTerm, pathLenTerm, NumTerm.maxVar]; have := ha.1; omega,
    fun U hU => by
      dsimp only [aTerm, packTriLenTerm, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 U hU],
    by dsimp only [aTerm, packTriOutIdx, pathLenTerm, NumTerm.maxVar]; have := ha.1; omega,
    fun U hU => by
      dsimp only [aTerm, packTriOutIdx, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 U hU],
    ⟨vnl_pack_conn_proof aTerm edgeAt acceptAt ha.1 ha.2.1
      (fun U hU => nlEdgeAtForm_hasStrVar M (.var 1) U hU rfl)
      (fun U hU => nlAcceptAtForm_hasStrVar M (.var 1) U hU rfl)
      (fun z hz => sameShape_nlEdgeAtForm M z hz)
      (fun z _ => sameShape_nlAcceptAtForm M z)⟩, ?_⟩
  intro x y _ hsat
  let V := M.configCount x.length
  let B := lsRegBound M.spaceExp x.length
  have hB : 0 < B := lsRegBound_pos M.spaceExp x.length
  have hVpos : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos hB)
  let σy := updateEnv (singleStr x) 1 y
  have ha_ev : ∀ ρ, aTerm.eval ρ σy = V := fun ρ => by
    rw [numTerm_eval_updateStr_unused' 1 y ρ (singleStr x) aTerm (ha.2.1 1 (by decide))]
    exact ha.2.2 ρ x
  dsimp only [φ, packedGraphSpec, satSigmaB0] at hsat
  rw [Bool.and_eq_true, Bool.and_eq_true] at hsat
  obtain ⟨hEdgeSlice, hConnSlice, hOutIff⟩ := hsat
  have hEdge : ∀ u < V, ∀ v < V,
      OracleCircuit.lookup y (u * V + v) = nlStep M.prog M.numRegs B x u v := fun u hu v hv => by
    simp only [List.all_eq_true, List.mem_range] at hEdgeSlice
    have hlt : u * V + v < (NumTerm.mul aTerm aTerm).eval (fun _ => 0) σy := by
      show u * V + v < aTerm.eval (fun _ => 0) σy * aTerm.eval (fun _ => 0) σy
      rw [ha_ev]; exact mul_add_lt_char u v V V hu hv
    have hi := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hEdgeSlice (u * V + v) hlt))
    have hlhs : satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) σy (.mem (.var 1) 1) =
        OracleCircuit.lookup y (u * V + v) := by
      simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, σy, updateEnv_same]
    have hrhs : satSigmaB0 (updateEnv (fun _ => 0) 1 (u * V + v)) σy (edgeAt (.var 1)) =
        nlStep M.prog M.numRegs B x u v := by
      rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (edgeAt (.var 1)) _
            (nlEdgeAtForm_hasStrVar M (.var 1) 1 (by decide) rfl)]
      exact sat_nlEdgeAtForm M x u v hu hv
    rw [hlhs, hrhs] at hi; exact hi
  have hConn : ∀ d ≤ V, ∀ v < V,
      OracleCircuit.lookup y (V * V + (d * V + v)) = true ↔ NLReachIn M x d 0 v := by
    dsimp only [connFormShifted, satSigmaB0] at hConnSlice
    rw [Bool.and_eq_true] at hConnSlice
    obtain ⟨hBase, hStep⟩ := hConnSlice
    intro d hd
    induction d with
    | zero =>
        intro v hv
        simp only [List.all_eq_true, List.mem_range] at hBase
        have hvb := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans (hBase v (by rw [ha_ev]; exact hv)))
        simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, σy,
          show aTerm.evalLen (updateEnv (fun _ => 0) (aTerm.maxVar + 1 + 1) v)
            (fun U => (σy U).length) = V from ha_ev _] at hvb
        have hlu : OracleCircuit.lookup y (V * V + v) = decide (v = 0) := hvb
        rw [Nat.zero_mul, Nat.zero_add, hlu, decide_eq_true_eq]
        exact ⟨fun h => ⟨hVpos, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    | succ d ih =>
        intro v hv
        have hdLt : d < V := by omega
        simp only [List.all_eq_true, List.mem_range] at hStep
        have hdv := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans
          (hStep d (by rw [ha_ev]; exact hdLt) v (by rw [ha_ev]; exact hv)))
        let dV := aTerm.maxVar + 1; let vV := dV + 1; let uV := vV + 1
        set ρ₂ := updateEnv (updateEnv (fun _ => 0) dV d) vV v
        have hlhs : satSigmaB0 ρ₂ σy (.mem (.add (.mul aTerm aTerm)
            (.add (.mul (.add (.var dV) .one) aTerm) (.var vV))) 1) =
            OracleCircuit.lookup y (V * V + ((d + 1) * V + v)) := by
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [show aTerm.evalLen ρ₂ (fun U => (σy U).length) = V from ha_ev ρ₂]
          simp [ρ₂, σy, updateEnv, show dV ≠ vV by dsimp [vV]; omega]
        rw [hlhs] at hdv; rw [hdv]
        dsimp only [satSigmaB0, NLReachIn, GraphReachIn]
        rw [Bool.or_eq_true, ha_ev ρ₂]
        have hstay : OracleCircuit.lookup (σy 1) ((NumTerm.add (.mul aTerm aTerm)
            (.add (.mul (.var dV) aTerm) (.var vV))).eval ρ₂ σy) =
            OracleCircuit.lookup y (V * V + (d * V + v)) := by
          dsimp only [NumTerm.eval, NumTerm.evalLen]
          rw [show aTerm.evalLen ρ₂ (fun U => (σy U).length) = V from ha_ev ρ₂]
          simp [ρ₂, σy, updateEnv, show dV ≠ vV by dsimp [vV]; omega]
        rw [hstay, ih (Nat.le_of_lt hdLt) v hv]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro (h1 | ⟨u, hu, h1, h2⟩)
          · exact Or.inl h1
          · right
            have h1' : OracleCircuit.lookup y (V * V + (d * V + u)) = true := by
              have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul (.var dV) aTerm) (.var uV))).eval
                  (updateEnv ρ₂ uV u) σy = V * V + (d * V + u) := by
                show aTerm.eval _ σy * aTerm.eval _ σy +
                  (updateEnv ρ₂ uV u dV * aTerm.eval _ σy + updateEnv ρ₂ uV u uV) = _
                rw [ha_ev, updateEnv_ne _ _ (by dsimp [uV, vV]; omega), updateEnv_same]
                dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by dsimp [vV]; omega), updateEnv_same]
              dsimp only [dV, vV, uV, σy] at hidx
              simpa [σy, updateEnv_same, hidx] using h1
            have h2' : OracleCircuit.lookup y (u * V + v) = true := by
              have hidx : (NumTerm.add (.mul (.var uV) aTerm) (.var vV)).eval
                  (updateEnv ρ₂ uV u) σy = u * V + v := by
                show updateEnv ρ₂ uV u uV * aTerm.eval _ σy + updateEnv ρ₂ uV u vV = _
                rw [ha_ev, updateEnv_same, updateEnv_ne _ _ (by dsimp [uV]; omega)]
                dsimp only [ρ₂]; rw [updateEnv_same]
              dsimp only [dV, vV, uV, σy] at hidx
              simpa [σy, updateEnv_same, hidx] using h2
            rw [hEdge u hu v hv] at h2'
            exact ⟨u, hu, (ih (Nat.le_of_lt hdLt) u hu).mp h1', h2'⟩
        · rintro (h1 | ⟨u, hu, h1, h2⟩)
          · exact Or.inl h1
          · right; refine ⟨u, hu, ?_, ?_⟩
            · have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul (.var dV) aTerm) (.var uV))).eval
                  (updateEnv ρ₂ uV u) σy = V * V + (d * V + u) := by
                show aTerm.eval _ σy * aTerm.eval _ σy +
                  (updateEnv ρ₂ uV u dV * aTerm.eval _ σy + updateEnv ρ₂ uV u uV) = _
                rw [ha_ev, updateEnv_ne _ _ (by dsimp [uV, vV]; omega), updateEnv_same]
                dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by dsimp [vV]; omega), updateEnv_same]
              dsimp only [dV, vV, uV, σy] at hidx
              simpa [σy, updateEnv_same, hidx] using (ih (Nat.le_of_lt hdLt) u hu).mpr h1
            · have hidx : (NumTerm.add (.mul (.var uV) aTerm) (.var vV)).eval
                  (updateEnv ρ₂ uV u) σy = u * V + v := by
                show updateEnv ρ₂ uV u uV * aTerm.eval _ σy + updateEnv ρ₂ uV u vV = _
                rw [ha_ev, updateEnv_same, updateEnv_ne _ _ (by dsimp [uV]; omega)]
                dsimp only [ρ₂]; rw [updateEnv_same]
              dsimp only [dV, vV, uV, σy] at hidx
              simpa [σy, updateEnv_same, hidx, hEdge u hu v hv] using h2
  have hOutEq := beq_iff_eq.mp ((satSigmaB0_iff _ _ _ _).symm.trans hOutIff)
  have houtIdx_ev : (packTriOutIdx aTerm).eval (fun _ => 0) (singleStr x) = V * V + (V + 1) * V := by
    show aTerm.eval (fun _ => 0) (singleStr x) * aTerm.eval (fun _ => 0) (singleStr x) +
      (aTerm.eval (fun _ => 0) (singleStr x) + 1) * aTerm.eval (fun _ => 0) (singleStr x) = _
    rw [ha.2.2]; rfl
  have houtIdx_ev' : (packTriOutIdx aTerm).eval (fun _ => 0) σy = V * V + (V + 1) * V := by
    rw [numTerm_eval_updateStr_unused' 1 y _ _ (packTriOutIdx aTerm)
      (by dsimp [aTerm, packTriOutIdx, pathLenTerm, NumTerm.hasStrVar]; simp [ha.2.1 1 (by decide)])]
    exact houtIdx_ev
  rw [houtIdx_ev]
  have hlhs : satSigmaB0 (fun _ => 0) σy (.mem (packTriOutIdx aTerm) 1) =
      OracleCircuit.lookup y (V * V + (V + 1) * V) := by
    dsimp only [satSigmaB0]; rw [houtIdx_ev']; simp [σy, updateEnv_same]
  rw [hlhs] at hOutEq; rw [hOutEq]
  dsimp only [satSigmaB0]; rw [ha_ev]
  apply Bool.eq_iff_iff.mpr
  rw [hAcc x]
  dsimp only [nlAcceptsFrom]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    have h1' : OracleCircuit.lookup y (V * V + (V * V + c)) = true := by
      have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul aTerm aTerm) (.var 1))).eval
          (updateEnv (fun _ => 0) 1 c) σy = V * V + (V * V + c) := by
        show aTerm.eval _ σy * aTerm.eval _ σy + (aTerm.eval _ σy * aTerm.eval _ σy +
          updateEnv (fun _ => 0) 1 c 1) = _
        rw [ha_ev, updateEnv_same]
      simpa [σy, updateEnv_same, hidx] using h1
    rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (acceptAt (.var 1)) _
          (nlAcceptAtForm_hasStrVar M (.var 1) 1 (by decide) rfl),
        sat_nlAcceptAtForm M x c hc] at h2
    exact ⟨c, hc, (hConn V (Nat.le_refl V) c hc).mp h1', h2⟩
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨c, hc, ?_, ?_⟩
    · have hidx : (NumTerm.add (.mul aTerm aTerm) (.add (.mul aTerm aTerm) (.var 1))).eval
          (updateEnv (fun _ => 0) 1 c) σy = V * V + (V * V + c) := by
        show aTerm.eval _ σy * aTerm.eval _ σy + (aTerm.eval _ σy * aTerm.eval _ σy +
          updateEnv (fun _ => 0) 1 c 1) = _
        rw [ha_ev, updateEnv_same]
      simpa [σy, updateEnv_same, hidx] using (hConn V (Nat.le_refl V) c hc).mpr h1
    · rw [satSigmaB0_updateStr_unused 1 y (singleStr x) (acceptAt (.var 1)) _
            (nlAcceptAtForm_hasStrVar M (.var 1) 1 (by decide) rfl),
          sat_nlAcceptAtForm M x c hc]
      exact h2

end PNP.VLVNLSecondOrder
