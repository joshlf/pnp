/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichCircuitLBFormulasCore

/-!
# Truth-Table Circuit Lower-Bound Formulas in `V⁰` / `VTC⁰` / `VNC¹`

This module formalizes truth-table circuit lower-bound sentences (`circuitLBTTForm`,
`premCircuitLBTTForm`), the auxiliary powers-of-two index-decoding table (`pow2Table`,
`isPow2TableForm`, `idxBitForm`), and exact standard-model semantic equivalences
(`sat_isPow2TableForm_iff`, `sat_idxBitForm_iff`, `sat_validEvalTraceIdxForm_iff`,
`eval_circuitLBTTForm_iff`).
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word

/-! ## Section 5: Truth-Table Circuit Lower-Bound Sentences (`CircuitLBTTForm`) -/

/-- Canonical `(n × 2^n)`-bit powers-of-two lookup table `pow2Table n`, storing `decide (q = 2^i)`
at index `i * 2 ^ n + q` for `i < n` and `q < 2 ^ n`. -/
def pow2Table (n : Nat) : Word :=
  (List.range n).flatMap fun i => (List.range (2 ^ n)).map fun q => decide (q = 2 ^ i)

/-- Exact bit length of `pow2Table n` is `n * 2 ^ n`. -/
@[simp] theorem pow2Table_length (n : Nat) : (pow2Table n).length = n * 2 ^ n := by
  dsimp only [pow2Table]
  exact flatMap_constLen_length _ (2 ^ n) (fun _ => by simp) (List.range n) |>.trans
    (by simp)

/-- Pointwise lookup in `pow2Table n`: entry `(i, q)` is `true` iff `q = 2 ^ i`. -/
theorem pow2Table_lookup (n : Nat) {i q : Nat} (hi : i < n) (hq : q < 2 ^ n) :
    OracleCircuit.lookup (pow2Table n) (i * 2 ^ n + q) = decide (q = 2 ^ i) := by
  dsimp only [pow2Table, OracleCircuit.lookup]
  have h1 : i * 2 ^ n + q <
      ((List.range n).flatMap fun i => (List.range (2 ^ n)).map fun q => decide (q = 2 ^ i)).length := by
    rw [flatMap_constLen_length _ (2 ^ n) (fun _ => by simp), List.length_range]
    have hmul : i * 2 ^ n + q < (i + 1) * 2 ^ n := by rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le hmul (Nat.mul_le_mul_right _ hi)
  rw [List.getElem?_eq_getElem h1, Option.getD_some]
  have hg := flatMap_constLen_getElem
    (fun i : Nat => (List.range (2 ^ n)).map fun q => decide (q = 2 ^ i))
    (2 ^ n) (fun _ => by simp) (List.range n) i q (by simp [hi]) hq
  rw [hg]
  simp

/-- Pure `Σ^B_0` predicate verifying that string `mVar` is the unique powers-of-two table
`pow2Table n` of length `nTerm * pow2Term`. -/
def isPow2TableForm (mVar : Nat) (nTerm pow2Term : NumTerm) (vBase : Nat) : SigmaB0Form :=
  let iVar := vBase
  let qVar := vBase + 1
  let rVar := vBase + 2
  let cell (iT qT : NumTerm) := SigmaB0Form.mem (.add (.mul iT pow2Term) qT) mVar
  .and (.eq (.len mVar) (.mul nTerm pow2Term))
    (.imp (.le .one nTerm)
      (.and (.lt .one pow2Term)
        (.and (.bAll qVar pow2Term ((cell .zero (.var qVar)).iff (.eq (.var qVar) .one)))
          (.bAll iVar nTerm (.imp (.lt (.add (.var iVar) .one) nTerm)
            (.bAll qVar pow2Term
              ((cell (.add (.var iVar) .one) (.var qVar)).iff
                (.bEx rVar pow2Term
                  (.and (cell (.var iVar) (.var rVar))
                    (.eq (.var qVar) (.add (.var rVar) (.var rVar))))))))))))

/-- Exact bit-extraction formula `idxBitForm` computing bit `iTerm` of the `n`-bit word at index
`xIdxTerm < 2 ^ n` inside `wordsOfLen n` via `pow2Table` `mVar`. -/
def idxBitForm (mVar : Nat) (nTerm pow2Term xIdxTerm iTerm : NumTerm) (vBase : Nat) :
    SigmaB0Form :=
  let jVar := vBase
  let qVar := vBase + 1
  let dVar := vBase + 2
  let rVar := vBase + 3
  .bEx jVar nTerm
    (.and (.eq (.add (.add iTerm (.var jVar)) .one) nTerm)
      (.bEx qVar pow2Term
        (.and (.mem (.add (.mul (.var jVar) pow2Term) (.var qVar)) mVar)
          (.bEx dVar pow2Term
            (.bEx rVar (.var qVar)
              (.eq xIdxTerm (.add (.add (.mul (.var dVar) (.add (.var qVar) (.var qVar))) (.var qVar))
                (.var rVar))))))))

/-- Bit-level characterization of `(wordsOfLen n)[xIdx]`: bit `i < n` equals
`decide ((xIdx / 2 ^ (n - 1 - i)) % 2 = 1)`. -/
theorem wordsOfLen_getElem_lookup :
    ∀ (n xIdx i : Nat) (hx : xIdx < 2 ^ n), i < n →
      OracleCircuit.lookup (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) xIdx (by
        rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx)) i =
        decide ((xIdx / 2 ^ (n - 1 - i)) % 2 = 1)
  | 0, _, i, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, xIdx, i, hx, hi => by
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      rcases Nat.lt_or_ge xIdx (2 ^ k) with hlt | hge
      · have hget : GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)) xIdx (by
            rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx) =
            false :: GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen k) xIdx (by
              rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hlt) := by
          simp only [PNP.ConstructiveKarpLipton.wordsOfLen]
          rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        cases i with
        | zero =>
            rw [hget]
            have hsub0 : k + 1 - 1 - 0 = k := by omega
            rw [hsub0, Nat.div_eq_of_lt hlt]
            rfl
        | succ i' =>
            rw [hget]
            have hi' : i' < k := by omega
            have hsub : k + 1 - 1 - (i' + 1) = k - 1 - i' := by omega
            rw [hsub]
            exact wordsOfLen_getElem_lookup k xIdx i' hlt hi'
      · let x' := xIdx - 2 ^ k
        have hx' : x' < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
        have hget : GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)) xIdx (by
            rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx) =
            true :: GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen k) x' (by
              rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx') := by
          simp only [PNP.ConstructiveKarpLipton.wordsOfLen]
          rw [List.getElem_append_right (by simp [hge])]
          simp only [List.getElem_map]
          congr 2
          simp [x']
        cases i with
        | zero =>
            rw [hget]
            have hdiv : xIdx / 2 ^ (k + 1 - 1 - 0) = 1 := by
              rw [show k + 1 - 1 - 0 = k by omega]
              rw [Nat.pow_succ] at hx
              have h1 : xIdx = 2 ^ k + x' := by omega
              rw [h1, Nat.add_div_left _ h2k, Nat.div_eq_of_lt hx']
            rw [hdiv]
            rfl
        | succ i' =>
            rw [hget]
            have hi' : i' < k := by omega
            have hsub : k + 1 - 1 - (i' + 1) = k - 1 - i' := by omega
            rw [hsub]
            have hmod : (xIdx / 2 ^ (k - 1 - i')) % 2 = (x' / 2 ^ (k - 1 - i')) % 2 := by
              have h1 : xIdx = 2 ^ k + x' := by omega
              have h2k' : 0 < 2 ^ (k - 1 - i') := Nat.two_pow_pos _
              have heven : 2 ^ k = 2 ^ (k - 1 - i') * (2 * 2 ^ i') := by
                have heq : k = (i' + 1) + (k - 1 - i') := by omega
                conv_lhs => rw [heq, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ i') 2,
                  Nat.mul_comm]
              rw [h1, heven, Nat.mul_add_div h2k', Nat.add_mod,
                Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
            rw [hmod]
            exact wordsOfLen_getElem_lookup k x' i' hx' hi'

/-- `Σ^B_0` evaluation transcript check `validEvalTraceIdxForm` on the `xIdxTerm`-th truth-table
input in `wordsOfLen n`. -/
def validEvalTraceIdxForm (cVar mVar wVar : Nat) (nTerm pow2Term sTerm xIdxTerm : NumTerm)
    (vBase : Nat) : SigmaB0Form :=
  let gVar := vBase
  let uVar := vBase + 1
  let vVar := vBase + 2
  let gT := NumTerm.var gVar
  let b0 := gateBitForm cVar nTerm sTerm gT .zero
  let b1 := gateBitForm cVar nTerm sTerm gT .one
  let b2 := gateBitForm cVar nTerm sTerm gT (numConst 2)
  let tag000 := .and (.neg b0) (.and (.neg b1) (.neg b2))
  let tag001 := .and (.neg b0) (.and (.neg b1) b2)
  let tag010 := .and (.neg b0) (.and b1 (.neg b2))
  let tag011 := .and (.neg b0) (.and b1 b2)
  let tag100 := .and b0 (.and (.neg b1) (.neg b2))
  let tag101 := .and b0 (.and (.neg b1) b2)
  let wg := SigmaB0Form.mem gT wVar
  let wu := SigmaB0Form.mem (.var uVar) wVar
  let wv := SigmaB0Form.mem (.var vVar) wVar
  let xu := idxBitForm mVar nTerm pow2Term xIdxTerm (.var uVar) (vBase + 3)
  .and (.eq (.len wVar) sTerm)
    (.bAll gVar sTerm
      (.and (.imp tag000 (.neg wg))
        (.and (.imp tag001 wg)
          (.and (.imp tag010 (.bAll uVar nTerm (.imp (inSelForm cVar nTerm sTerm gT (.var uVar))
              (wg.iff xu))))
            (.and (.imp tag011 (.bAll uVar gT (.imp (leftSelForm cVar nTerm sTerm gT (.var uVar))
                (wg.iff (.neg wu)))))
              (.and (.imp tag100 (.bAll uVar gT (.bAll vVar gT
                  (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var uVar))
                              (rightSelForm cVar nTerm sTerm gT (.var vVar)))
                    (wg.iff (.and wu wv))))))
                (.imp tag101 (.bAll uVar gT (.bAll vVar gT
                  (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var uVar))
                              (rightSelForm cVar nTerm sTerm gT (.var vVar)))
                    (wg.iff (.or wu wv))))))))))))

/-- Truth-table circuit lower-bound sentence `circuitLBTTForm`: for truth table `tVar` of length
`pow2Term = 2^n` and powers-of-two table `mVar`, every well-formed circuit `cVar` of size `sTerm`
differs from `tVar` at some index `x < pow2Term`. -/
def circuitLBTTForm (tVar mVar cVar wVar : Nat) (nTerm pow2Term sTerm : NumTerm) : SOForm :=
  let vBase := max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1
  let xVarNum := vBase
  let vEval := vBase + 1
  .bAllStr cVar (circuitEncLenTerm nTerm sTerm)
    (.imp (.s0 (circuitWellFormedForm cVar nTerm sTerm vBase))
      (.bEx xVarNum pow2Term
        (.bAllStr wVar sTerm
          (.imp (.s0 (validEvalTraceIdxForm cVar mVar wVar nTerm pow2Term sTerm (.var xVarNum) vEval))
            (.s0 (.neg (.iff (outputBitForm wVar sTerm vEval) (.mem (.var xVarNum) tVar))))))))

/-- Premise-guarded truth-table circuit lower-bound sentence `Prem(T) → circuitLBTTForm(T, s)`. -/
def premCircuitLBTTForm (tVar mVar cVar wVar : Nat) (nTerm pow2Term sTerm : NumTerm)
    (prem : SOForm) : SOForm :=
  .imp prem (circuitLBTTForm tVar mVar cVar wVar nTerm pow2Term sTerm)

private theorem numTerm_eval_update_above (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (v a : Nat) (ht : t.maxVar < v) :
    t.eval (updateEnv ρ v a) σ = t.eval ρ σ :=
  evalLen_update_above t ρ (fun X => (σ X).length) v a ht

private theorem satSigmaB0_imp_true (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.imp φ ψ) = true ↔
      (satSigmaB0 ρ σ φ = true → satSigmaB0 ρ σ ψ = true) := by
  rw [satSigmaB0_imp, Bool.or_eq_true, Bool.not_eq_true']
  cases satSigmaB0 ρ σ φ <;> simp

private theorem satSigmaB0_and (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.and φ ψ) = true ↔
      satSigmaB0 ρ σ φ = true ∧ satSigmaB0 ρ σ ψ = true := by
  simp only [satSigmaB0, Bool.and_eq_true]

private theorem satSigmaB0_bEx (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat) (b : NumTerm)
    (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.bEx x b φ) = true ↔
      ∃ i < b.eval ρ σ, satSigmaB0 (updateEnv ρ x i) σ φ = true := by
  simp only [satSigmaB0, List.any_eq_true, List.mem_range]

private theorem satSigmaB0_bAll (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat) (b : NumTerm)
    (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.bAll x b φ) = true ↔
      ∀ i < b.eval ρ σ, satSigmaB0 (updateEnv ρ x i) σ φ = true := by
  simp only [satSigmaB0, List.all_eq_true, List.mem_range]

private theorem numTerm_eval_zero (ρ : Nat → Nat) (σ : Nat → Word) :
    NumTerm.zero.eval ρ σ = 0 := rfl

private theorem numTerm_eval_one (ρ : Nat → Nat) (σ : Nat → Word) :
    NumTerm.one.eval ρ σ = 1 := rfl

private theorem numTerm_eval_add (a b : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    (a.add b).eval ρ σ = a.eval ρ σ + b.eval ρ σ := rfl

private theorem numTerm_eval_mul (a b : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    (a.mul b).eval ρ σ = a.eval ρ σ * b.eval ρ σ := rfl

private theorem numTerm_eval_var (v : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (NumTerm.var v).eval ρ σ = ρ v := rfl

private theorem numTerm_eval_len (X : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (NumTerm.len X).eval ρ σ = (σ X).length := rfl

private def ttNumTermMaxStrVar : NumTerm → Nat
  | .zero | .one | .var _ => 0
  | .len v => v + 1
  | .add a b | .mul a b => max (ttNumTermMaxStrVar a) (ttNumTermMaxStrVar b)

private theorem ttNumTerm_hasStrVar_of_maxStrVar_le (t : NumTerm) {v : Nat}
    (hv : ttNumTermMaxStrVar t ≤ v) : t.hasStrVar v = false := by
  induction t with
  | zero | one | var _ => rfl
  | len u =>
      dsimp only [ttNumTermMaxStrVar] at hv
      simp [NumTerm.hasStrVar, show u ≠ v by omega]
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [ttNumTermMaxStrVar] at hv
      simp [NumTerm.hasStrVar, iha (le_trans (le_max_left _ _) hv),
        ihb (le_trans (le_max_right _ _) hv)]

/-- Semantic soundness of `isPow2TableForm`: holds iff `σ mVar = pow2Table n`. -/
theorem sat_isPow2TableForm_iff {mVar vBase : Nat} {nTerm pow2Term : NumTerm}
    (hn : nTerm.maxVar < vBase) (hp : pow2Term.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (hp2 : pow2Term.eval ρ σ = 2 ^ nTerm.eval ρ σ) :
    satSigmaB0 ρ σ (isPow2TableForm mVar nTerm pow2Term vBase) = true ↔
      σ mVar = pow2Table (nTerm.eval ρ σ) := by
  let n := nTerm.eval ρ σ
  have hn1 : ∀ a, nTerm.eval (updateEnv ρ vBase a) σ = n := fun a =>
    numTerm_eval_update_above nTerm ρ σ vBase a hn
  have hp1 : ∀ a, pow2Term.eval (updateEnv ρ vBase a) σ = 2 ^ n := fun a =>
    (numTerm_eval_update_above pow2Term ρ σ vBase a hp).trans hp2
  have hn2 : ∀ a b, nTerm.eval (updateEnv (updateEnv ρ vBase a) (vBase + 1) b) σ = n := fun a b =>
    (numTerm_eval_update_above nTerm _ σ (vBase + 1) b (by omega)).trans (hn1 a)
  have hp_2 : ∀ a b, pow2Term.eval (updateEnv (updateEnv ρ vBase a) (vBase + 1) b) σ = 2 ^ n :=
    fun a b => (numTerm_eval_update_above pow2Term _ σ (vBase + 1) b (by omega)).trans (hp1 a)
  have hn3 : ∀ a b c,
      nTerm.eval (updateEnv (updateEnv (updateEnv ρ vBase a) (vBase + 1) b) (vBase + 2) c) σ = n :=
    fun a b c => (numTerm_eval_update_above nTerm _ σ (vBase + 2) c (by omega)).trans (hn2 a b)
  have hp_3 : ∀ a b c,
      pow2Term.eval (updateEnv (updateEnv (updateEnv ρ vBase a) (vBase + 1) b) (vBase + 2) c) σ = 2 ^ n :=
    fun a b c => (numTerm_eval_update_above pow2Term _ σ (vBase + 2) c (by omega)).trans (hp_2 a b)
  dsimp only [isPow2TableForm]
  constructor
  · intro hsat
    rw [satSigmaB0_and] at hsat
    have hlen : (σ mVar).length = n * 2 ^ n := by
      have h1 := hsat.1
      dsimp only [satSigmaB0] at h1
      rw [decide_eq_true_eq, numTerm_eval_mul, hp2] at h1
      exact h1
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · have hm0 : (σ mVar).length = 0 := by rw [hlen, hn0, Nat.zero_mul]
      rw [List.length_eq_zero_iff] at hm0
      show σ mVar = pow2Table n
      rw [hm0, hn0]
      exact (List.length_eq_zero_iff.mp (by simp [pow2Table_length])).symm
    · have hrest := hsat.2
      rw [satSigmaB0_imp_true] at hrest
      have hn1_le : satSigmaB0 ρ σ (.le .one nTerm) = true := by
        dsimp only [satSigmaB0]
        rw [decide_eq_true_eq, numTerm_eval_one]
        exact Nat.succ_le_of_lt hnpos
      replace hrest := hrest hn1_le
      rw [satSigmaB0_and, satSigmaB0_and, satSigmaB0_bAll, satSigmaB0_bAll] at hrest
      have hbase : ∀ q < 2 ^ n,
          OracleCircuit.lookup (σ mVar) (0 * 2 ^ n + q) = decide (q = 2 ^ 0) := by
        intro q hq
        have hb := hrest.2.1 q (hp2.symm ▸ hq)
        rw [satSigmaB0_iff, beq_iff_eq] at hb
        dsimp only [satSigmaB0] at hb
        rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_zero, numTerm_eval_one,
          numTerm_eval_var, updateEnv_same, Nat.zero_mul, Nat.zero_add] at hb
        rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero]
        exact hb
      have hstep : ∀ i, i + 1 < n → ∀ q < 2 ^ n,
          (OracleCircuit.lookup (σ mVar) ((i + 1) * 2 ^ n + q) = true ↔
            ∃ r < 2 ^ n, OracleCircuit.lookup (σ mVar) (i * 2 ^ n + r) = true ∧ q = r + r) := by
        intro i hi q hq
        have hia := hrest.2.2 i (Nat.lt_of_succ_lt hi)
        rw [satSigmaB0_imp_true] at hia
        have hilt : satSigmaB0 (updateEnv ρ vBase i) σ (.lt (.add (.var vBase) .one) nTerm) = true := by
          dsimp only [satSigmaB0]
          rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_one,
            updateEnv_same, hn1 i]
          exact hi
        have hia' := hia hilt
        rw [satSigmaB0_bAll] at hia'
        have hiq := hia' q (by rw [hp1 i]; exact hq)
        rw [satSigmaB0_iff, beq_iff_eq] at hiq
        change OracleCircuit.lookup (σ mVar)
            ((((NumTerm.var vBase).add .one).mul pow2Term |>.add (.var (vBase + 1))).eval
              (updateEnv (updateEnv ρ vBase i) (vBase + 1) q) σ) =
          satSigmaB0 (updateEnv (updateEnv ρ vBase i) (vBase + 1) q) σ
            (.bEx (vBase + 2) pow2Term
              (.and (.mem (.add (.mul (.var vBase) pow2Term) (.var (vBase + 2))) mVar)
                (.eq (.var (vBase + 1)) (.add (.var (vBase + 2)) (.var (vBase + 2)))))) at hiq
        rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_add, numTerm_eval_var,
          numTerm_eval_var, numTerm_eval_one, updateEnv_same,
          updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_2 i q,
          Bool.eq_iff_iff, satSigmaB0_bEx] at hiq
        constructor
        · intro hcell
          obtain ⟨r, hr, hpair⟩ := hiq.mp hcell
          rw [hp_2 i q] at hr
          rw [satSigmaB0_and] at hpair
          rcases hpair with ⟨hmr, hqr⟩
          dsimp only [satSigmaB0] at hmr hqr
          rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
            updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 2),
            updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_3 i q r] at hmr
          rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_var,
            updateEnv_same, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
            updateEnv_same] at hqr
          exact ⟨r, hr, hmr, hqr⟩
        · rintro ⟨r, hr, hmr, hqr⟩
          apply hiq.mpr
          refine ⟨r, by rw [hp_2 i q]; exact hr, ?_⟩
          rw [satSigmaB0_and]
          refine ⟨?_, ?_⟩
          · dsimp only [satSigmaB0]
            rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
              updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 2),
              updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_3 i q r]
            exact hmr
          · dsimp only [satSigmaB0]
            rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_var,
              updateEnv_same, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
              updateEnv_same]
            exact hqr
      have hrow : ∀ i < n, ∀ q < 2 ^ n,
          OracleCircuit.lookup (σ mVar) (i * 2 ^ n + q) = decide (q = 2 ^ i) := by
        intro i
        induction i with
        | zero => intro _ q hq; exact hbase q hq
        | succ i ih =>
            intro hi q hq
            have h2i : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [Bool.eq_iff_iff]
            simp only [decide_eq_true_eq]
            rw [hstep i hi q hq]
            constructor
            · rintro ⟨r, hr, hmr, hqr⟩
              have hri := ih (by omega) r hr
              rw [hri, decide_eq_true_eq] at hmr
              subst hmr
              rw [hqr, Nat.pow_succ]; omega
            · intro hq_eq
              refine ⟨2 ^ i, h2i, ?_, by rw [hq_eq, Nat.pow_succ]; omega⟩
              rw [ih (by omega) (2 ^ i) h2i, decide_eq_true_eq]
      refine List.ext_getElem (by rw [hlen, pow2Table_length]) fun idx h1 h2 => ?_
      have hidx : idx < n * 2 ^ n := hlen ▸ h1
      have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
      let i := idx / 2 ^ n
      let q := idx % 2 ^ n
      have hi : i < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hq : q < 2 ^ n := Nat.mod_lt idx h2pos
      have hde : i * 2 ^ n + q = idx := by
        dsimp only [i, q]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 ^ n)
      have hl1 : GetElem.getElem (σ mVar) idx h1 =
          OracleCircuit.lookup (σ mVar) (i * 2 ^ n + q) := by
        rw [hde]; simp [OracleCircuit.lookup, List.getElem?_eq_getElem h1]
      have hl2 : GetElem.getElem (pow2Table n) idx h2 =
          OracleCircuit.lookup (pow2Table n) (i * 2 ^ n + q) := by
        rw [hde]; dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
      rw [hl1, hl2, hrow i hi q hq, pow2Table_lookup n hi hq]
  · intro hm
    rw [satSigmaB0_and, satSigmaB0_imp_true]
    refine ⟨?_, fun hn1_le => ?_⟩
    · dsimp only [satSigmaB0]
      rw [decide_eq_true_eq, numTerm_eval_len, numTerm_eval_mul, hm, pow2Table_length, hp2]
    · have hnpos : 1 ≤ n := by
        dsimp only [satSigmaB0] at hn1_le
        rw [decide_eq_true_eq, numTerm_eval_one] at hn1_le
        exact hn1_le
      have h1lt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
      rw [satSigmaB0_and, satSigmaB0_and, satSigmaB0_bAll, satSigmaB0_bAll]
      refine ⟨by dsimp only [satSigmaB0]; rw [decide_eq_true_eq, numTerm_eval_one, hp2]; exact h1lt,
        ?_, ?_⟩
      · intro q hq
        rw [hp2] at hq
        rw [satSigmaB0_iff, beq_iff_eq]
        dsimp only [satSigmaB0]
        rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_zero, numTerm_eval_one,
          numTerm_eval_var, updateEnv_same, Nat.zero_mul, ← Nat.zero_mul (2 ^ n),
          hm, pow2Table_lookup n hnpos hq, Nat.pow_zero]
      · intro i hi
        rw [satSigmaB0_imp_true, satSigmaB0_bAll]
        intro hi1 q hq
        dsimp only [satSigmaB0] at hi1
        rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_one,
          updateEnv_same, hn1 i] at hi1
        rw [hp1 i] at hq
        rw [satSigmaB0_iff, beq_iff_eq]
        change OracleCircuit.lookup (σ mVar)
            ((((NumTerm.var vBase).add .one).mul pow2Term |>.add (.var (vBase + 1))).eval
              (updateEnv (updateEnv ρ vBase i) (vBase + 1) q) σ) =
          satSigmaB0 (updateEnv (updateEnv ρ vBase i) (vBase + 1) q) σ
            (.bEx (vBase + 2) pow2Term
              (.and (.mem (.add (.mul (.var vBase) pow2Term) (.var (vBase + 2))) mVar)
                (.eq (.var (vBase + 1)) (.add (.var (vBase + 2)) (.var (vBase + 2))))))
        rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_add, numTerm_eval_var,
          numTerm_eval_var, numTerm_eval_one, updateEnv_same,
          updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_2 i q, hm,
          pow2Table_lookup n hi1 hq, Bool.eq_iff_iff, decide_eq_true_eq, satSigmaB0_bEx]
        constructor
        · intro hqeq
          have h2i : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by decide) hi
          refine ⟨2 ^ i, by rw [hp_2 i q]; exact h2i, ?_⟩
          rw [satSigmaB0_and]
          refine ⟨?_, ?_⟩
          · dsimp only [satSigmaB0]
            rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
              updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 2),
              updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_3 i q (2 ^ i),
              hm, pow2Table_lookup n hi h2i, decide_eq_true_eq]
          · dsimp only [satSigmaB0]
            rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_var,
              updateEnv_same, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
              updateEnv_same, hqeq, Nat.pow_succ]; omega
        · rintro ⟨r, hr, hpair⟩
          rw [hp_2 i q] at hr
          rw [satSigmaB0_and] at hpair
          rcases hpair with ⟨hmr, hqr⟩
          dsimp only [satSigmaB0] at hmr hqr
          rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
            updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 2),
            updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same, hp_3 i q r,
            hm, pow2Table_lookup n hi hr, decide_eq_true_eq] at hmr
          rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_var, numTerm_eval_var,
            updateEnv_same, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
            updateEnv_same] at hqr
          rw [hqr, hmr, Nat.pow_succ]; omega

/-- Semantic characterization of `idxBitForm`: evaluates to bit `i` of `(wordsOfLen n)[xIdx]`. -/
theorem sat_idxBitForm_iff {mVar vBase : Nat} {nTerm pow2Term xIdxTerm iTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hp : pow2Term.maxVar < vBase)
    (hxT : xIdxTerm.maxVar < vBase) (hiT : iTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (hm : σ mVar = pow2Table (nTerm.eval ρ σ))
    (hp2 : pow2Term.eval ρ σ = 2 ^ nTerm.eval ρ σ)
    (hx : xIdxTerm.eval ρ σ < 2 ^ nTerm.eval ρ σ) (hi : iTerm.eval ρ σ < nTerm.eval ρ σ) :
    satSigmaB0 ρ σ (idxBitForm mVar nTerm pow2Term xIdxTerm iTerm vBase) =
      OracleCircuit.lookup (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen (nTerm.eval ρ σ))
        (xIdxTerm.eval ρ σ) (by
          rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx)) (iTerm.eval ρ σ) := by
  let n := nTerm.eval ρ σ
  let xIdx := xIdxTerm.eval ρ σ
  let i := iTerm.eval ρ σ
  rw [wordsOfLen_getElem_lookup n xIdx i hx hi, Bool.eq_iff_iff, decide_eq_true_eq]
  have hfix : ∀ (t : NumTerm), t.maxVar < vBase → ∀ (j q d r : Nat),
      t.eval (updateEnv (updateEnv (updateEnv (updateEnv ρ vBase j) (vBase + 1) q)
        (vBase + 2) d) (vBase + 3) r) σ = t.eval ρ σ := fun t ht j q d r =>
    (numTerm_eval_update_above t _ σ (vBase + 3) r (by omega)).trans
      ((numTerm_eval_update_above t _ σ (vBase + 2) d (by omega)).trans
        ((numTerm_eval_update_above t _ σ (vBase + 1) q (by omega)).trans
          (numTerm_eval_update_above t ρ σ vBase j ht)))
  dsimp only [idxBitForm]
  constructor
  · intro hsat
    rw [satSigmaB0_bEx] at hsat
    obtain ⟨j, hj, hsat1⟩ := hsat
    rw [satSigmaB0, Bool.and_eq_true] at hsat1
    obtain ⟨hij, hsat2⟩ := hsat1
    dsimp only [satSigmaB0] at hij
    rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_add, numTerm_eval_var,
      numTerm_eval_one, numTerm_eval_update_above iTerm ρ σ vBase j hiT,
      numTerm_eval_update_above nTerm ρ σ vBase j hn, updateEnv_same] at hij
    have hj_eq : j = n - 1 - i := by dsimp only [i, n]; omega
    rw [satSigmaB0_bEx] at hsat2
    obtain ⟨q, hq, hsat3⟩ := hsat2
    rw [numTerm_eval_update_above pow2Term ρ σ vBase j hp, hp2] at hq
    rw [satSigmaB0, Bool.and_eq_true] at hsat3
    obtain ⟨hmem, hsat4⟩ := hsat3
    rw [satSigmaB0_bEx] at hsat4
    obtain ⟨d, hd, hsat5⟩ := hsat4
    rw [satSigmaB0_bEx] at hsat5
    obtain ⟨r, hr, heq⟩ := hsat5
    dsimp only [satSigmaB0] at hmem
    rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
      numTerm_eval_update_above pow2Term _ σ (vBase + 1) q (by omega),
      numTerm_eval_update_above pow2Term ρ σ vBase j hp,
      updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same,
      hp2, hm, pow2Table_lookup n hj hq, decide_eq_true_eq] at hmem
    rw [numTerm_eval_var, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
      updateEnv_same] at hr
    dsimp only [satSigmaB0] at heq
    rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_add, numTerm_eval_mul,
      numTerm_eval_add, numTerm_eval_var, numTerm_eval_var, numTerm_eval_var,
      hfix xIdxTerm hxT j q d r, updateEnv_same,
      updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 3),
      updateEnv_ne _ _ (by omega : vBase + 2 ≠ vBase + 3),
      updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
      updateEnv_same, updateEnv_same] at heq
    have hq_pos : 0 < q := by rw [hmem]; exact Nat.two_pow_pos j
    have hx_split : xIdx = q * (2 * d + 1) + r := by
      dsimp only [xIdx]
      calc xIdxTerm.eval ρ σ = d * (q + q) + q + r := heq
        _ = d * (2 * q) + q + r := by rw [Nat.two_mul]
        _ = (2 * d + 1) * q + r := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 d, Nat.mul_assoc]
        _ = q * (2 * d + 1) + r := by rw [Nat.mul_comm]
    have hdiv : xIdx / q = 2 * d + 1 := by
      rw [hx_split, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [← hj_eq, ← hmem, hdiv]; omega
  · intro hbit
    let j := n - 1 - i
    have hj : j < n := by dsimp only [j, n]; omega
    let q := 2 ^ j
    have hq : q < 2 ^ n := Nat.pow_lt_pow_right (by decide) hj
    have hq_pos : 0 < q := Nat.two_pow_pos j
    let d := (xIdx / q) / 2
    let r := xIdx % q
    have hr : r < q := Nat.mod_lt xIdx hq_pos
    have hd_lt : d < 2 ^ n := by
      have hd_le : d ≤ xIdx := Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
      exact Nat.lt_of_le_of_lt hd_le hx
    have hq_div : xIdx / q = 2 * d + 1 := by
      have hdm := Nat.div_add_mod (xIdx / q) 2
      have hmod1 : (xIdx / q) % 2 = 1 := by
        dsimp only [q, j, xIdx, i, n]
        exact hbit
      dsimp only [d]; rw [hmod1] at hdm; omega
    have hx_eq : xIdx = d * (q + q) + q + r := by
      have hdm := Nat.div_add_mod xIdx q
      dsimp only [r]
      calc xIdx = q * (xIdx / q) + xIdx % q := hdm.symm
        _ = (2 * d + 1) * q + xIdx % q := by rw [hq_div, Nat.mul_comm]
        _ = d * (2 * q) + q + xIdx % q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 d, Nat.mul_assoc]
        _ = d * (q + q) + q + xIdx % q := by rw [Nat.two_mul]
    rw [satSigmaB0_bEx]
    refine ⟨j, hj, ?_⟩
    rw [satSigmaB0, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · dsimp only [satSigmaB0]
      rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_add, numTerm_eval_var,
        numTerm_eval_one, numTerm_eval_update_above iTerm ρ σ vBase j hiT,
        numTerm_eval_update_above nTerm ρ σ vBase j hn, updateEnv_same]
      dsimp only [j]; omega
    rw [satSigmaB0_bEx]
    refine ⟨q, by rw [numTerm_eval_update_above pow2Term ρ σ vBase j hp, hp2]; exact hq, ?_⟩
    rw [satSigmaB0, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · dsimp only [satSigmaB0]
      rw [numTerm_eval_add, numTerm_eval_mul, numTerm_eval_var, numTerm_eval_var,
        numTerm_eval_update_above pow2Term _ σ (vBase + 1) q (by omega),
        numTerm_eval_update_above pow2Term ρ σ vBase j hp,
        updateEnv_same, updateEnv_ne _ _ (by omega : vBase ≠ vBase + 1), updateEnv_same,
        hp2, hm, pow2Table_lookup n hj hq, decide_eq_true_eq]
    rw [satSigmaB0_bEx]
    refine ⟨d, by rw [numTerm_eval_update_above pow2Term _ σ (vBase + 1) q (by omega),
      numTerm_eval_update_above pow2Term ρ σ vBase j hp, hp2]; exact hd_lt, ?_⟩
    rw [satSigmaB0_bEx]
    refine ⟨r, by rw [numTerm_eval_var, updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
      updateEnv_same]; exact hr, ?_⟩
    dsimp only [satSigmaB0]
    rw [decide_eq_true_eq, numTerm_eval_add, numTerm_eval_add, numTerm_eval_mul,
      numTerm_eval_add, numTerm_eval_var, numTerm_eval_var, numTerm_eval_var,
      hfix xIdxTerm hxT j q d r, updateEnv_same,
      updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 3),
      updateEnv_ne _ _ (by omega : vBase + 2 ≠ vBase + 3),
      updateEnv_ne _ _ (by omega : vBase + 1 ≠ vBase + 2),
      updateEnv_same, updateEnv_same]
    exact hx_eq

/-- Equivalence of `validEvalTraceIdxForm` with `C.evalTrace` on `(wordsOfLen n)[xIdx]`. -/
theorem sat_validEvalTraceIdxForm_iff {cVar mVar wVar vBase : Nat}
    {nTerm pow2Term sTerm xIdxTerm : NumTerm}
    (_hmc : mVar ≠ cVar) (_hmw : mVar ≠ wVar) (_hcw : cVar ≠ wVar)
    (hn : nTerm.maxVar < vBase) (hp : pow2Term.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (hxT : xIdxTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (C : BoolCircuitDAG)
    (hCwf : C.WellFormed) (hCn : C.varCount = nTerm.eval ρ σ)
    (hCs : C.gates.length = sTerm.eval ρ σ) (hCc : σ cVar = encodeBoolCircuit C)
    (hm : σ mVar = pow2Table (nTerm.eval ρ σ))
    (hp2 : pow2Term.eval ρ σ = 2 ^ nTerm.eval ρ σ)
    (hx : xIdxTerm.eval ρ σ < 2 ^ nTerm.eval ρ σ) :
    satSigmaB0 ρ σ (validEvalTraceIdxForm cVar mVar wVar nTerm pow2Term sTerm xIdxTerm vBase) = true ↔
      σ wVar = C.evalTrace (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen (nTerm.eval ρ σ))
        (xIdxTerm.eval ρ σ) (by
          rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx)) := by
  let x := GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen (nTerm.eval ρ σ))
    (xIdxTerm.eval ρ σ) (by rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx)
  let xAux := max (max cVar (max mVar wVar))
    (max (ttNumTermMaxStrVar nTerm) (max (ttNumTermMaxStrVar pow2Term) (ttNumTermMaxStrVar sTerm))) + 1
  have hxc : xAux ≠ cVar := by omega
  have hxm : xAux ≠ mVar := by omega
  have hxw : xAux ≠ wVar := by omega
  have hxn : nTerm.hasStrVar xAux = false := ttNumTerm_hasStrVar_of_maxStrVar_le nTerm (by omega)
  have hxs : sTerm.hasStrVar xAux = false := ttNumTerm_hasStrVar_of_maxStrVar_le sTerm (by omega)
  let σ' := updateEnv σ xAux x
  have heq_form :
      satSigmaB0 ρ σ (validEvalTraceIdxForm cVar mVar wVar nTerm pow2Term sTerm xIdxTerm vBase) =
        satSigmaB0 ρ σ' (validEvalTraceForm cVar xAux wVar nTerm sTerm vBase) := by
    have hstr : (circuitStrideTerm nTerm sTerm).hasStrVar xAux = false := by
      simp [circuitStrideTerm, NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs]
    have hgb : ∀ gT offT : NumTerm, gT.hasStrVar xAux = false → offT.hasStrVar xAux = false →
        (gateBitForm cVar nTerm sTerm gT offT).hasStrVar xAux = false := fun gT offT hg ho => by
      simp [gateBitForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hg, hstr, ho, hxc.symm]
    have hin : ∀ gT uT : NumTerm, gT.hasStrVar xAux = false → uT.hasStrVar xAux = false →
        (inSelForm cVar nTerm sTerm gT uT).hasStrVar xAux = false := fun gT uT hg hu =>
      hgb gT _ hg (by simp [NumTerm.hasStrVar, numConst_hasStrVar, hu])
    have hlf : ∀ gT uT : NumTerm, gT.hasStrVar xAux = false → uT.hasStrVar xAux = false →
        (leftSelForm cVar nTerm sTerm gT uT).hasStrVar xAux = false := fun gT uT hg hu =>
      hgb gT _ hg (by simp [NumTerm.hasStrVar, numConst_hasStrVar, hxn, hu])
    have hrt : ∀ gT uT : NumTerm, gT.hasStrVar xAux = false → uT.hasStrVar xAux = false →
        (rightSelForm cVar nTerm sTerm gT uT).hasStrVar xAux = false := fun gT uT hg hu =>
      hgb gT _ hg (by simp [NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hu])
    dsimp only [validEvalTraceIdxForm, validEvalTraceForm]
    have hs_eq : sTerm.eval ρ σ' = sTerm.eval ρ σ :=
      numTerm_eval_updateStr_unused_here xAux x ρ σ sTerm hxs
    rw [Bool.eq_iff_iff, satSigmaB0_and, satSigmaB0_and]
    refine and_congr ?_ ?_
    · dsimp only [satSigmaB0]
      rw [decide_eq_true_eq, decide_eq_true_eq, numTerm_eval_len, numTerm_eval_len, hs_eq]
      dsimp only [σ']
      rw [updateEnv_ne _ _ hxw.symm]
    rw [satSigmaB0_bAll, satSigmaB0_bAll, hs_eq]
    refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩ <;> [have h1 := h g hg; have h1 := h g hg]
    · rw [satSigmaB0_and, satSigmaB0_and, satSigmaB0_and, satSigmaB0_and, satSigmaB0_and] at h1 ⊢
      have hns : ∀ (f : SigmaB0Form), f.hasStrVar xAux = false → ∀ ρ1,
          satSigmaB0 ρ1 σ f = satSigmaB0 ρ1 σ' f := fun f hf ρ1 =>
        (satSigmaB0_updateStr_unused xAux x σ f ρ1 hf).symm
      rcases h1 with ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
      have hn_eq : nTerm.eval (updateEnv ρ vBase g) σ = nTerm.eval (updateEnv ρ vBase g) σ' :=
        (numTerm_eval_updateStr_unused_here xAux x _ _ nTerm hxn).symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, gateBitForm,
          circuitStrideTerm, NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, gateBitForm,
          circuitStrideTerm, NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rw [satSigmaB0_imp_true, satSigmaB0_bAll] at ht2 ⊢
        intro htag u hu
        rw [← hn_eq] at hu
        have htag' : satSigmaB0 (updateEnv ρ vBase g) σ
            (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
              (.and (gateBitForm cVar nTerm sTerm (.var vBase) .one)
                (.neg (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2))))) = true := by
          rwa [hns _ (by simp [SigmaB0Form.hasStrVar, gateBitForm, circuitStrideTerm,
            NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm])]
        have hu' := ht2 htag' u hu
        rw [satSigmaB0_imp_true, satSigmaB0_iff, beq_iff_eq] at hu' ⊢
        intro hsel
        have hsel' : satSigmaB0 (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ
            (inSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) = true := by
          rwa [hns _ (hin _ _ rfl rfl)]
        have hiff := hu' hsel'
        rw [hns _ (by simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hxw.symm])] at hiff
        rw [hiff]
        have hu_n : u < nTerm.eval ρ σ := by
          rwa [numTerm_eval_update_above nTerm ρ σ vBase g hn] at hu
        have hxu := sat_idxBitForm_iff (mVar := mVar) (vBase := vBase + 3)
          (nTerm := nTerm) (pow2Term := pow2Term) (xIdxTerm := xIdxTerm) (iTerm := .var (vBase + 1))
          (Nat.lt_trans hn (Nat.lt_add_of_pos_right (by decide)))
          (Nat.lt_trans hp (Nat.lt_add_of_pos_right (by decide)))
          (Nat.lt_trans hxT (Nat.lt_add_of_pos_right (by decide)))
          (by dsimp only [NumTerm.maxVar]; omega)
          (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ
          (by rw [numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hm)
          (by rw [numTerm_eval_update_above pow2Term _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above pow2Term ρ σ vBase g hp,
            numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hp2)
          (by rw [numTerm_eval_update_above xIdxTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above xIdxTerm ρ σ vBase g hxT,
            numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hx)
          (by rw [numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn, numTerm_eval_var, updateEnv_same]
              exact hu_n)
        rw [hxu]
        simp only [satSigmaB0, σ', updateEnv_same, numTerm_eval_var,
          numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
          numTerm_eval_update_above nTerm ρ σ vBase g hn,
          numTerm_eval_update_above xIdxTerm _ σ (vBase + 1) u (by omega),
          numTerm_eval_update_above xIdxTerm ρ σ vBase g hxT]
        rfl
      · rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, rightSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, rightSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
    · rw [satSigmaB0_and, satSigmaB0_and, satSigmaB0_and, satSigmaB0_and, satSigmaB0_and] at h1 ⊢
      have hns : ∀ (f : SigmaB0Form), f.hasStrVar xAux = false → ∀ ρ1,
          satSigmaB0 ρ1 σ f = satSigmaB0 ρ1 σ' f := fun f hf ρ1 =>
        (satSigmaB0_updateStr_unused xAux x σ f ρ1 hf).symm
      rcases h1 with ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
      have hn_eq : nTerm.eval (updateEnv ρ vBase g) σ = nTerm.eval (updateEnv ρ vBase g) σ' :=
        (numTerm_eval_updateStr_unused_here xAux x _ _ nTerm hxn).symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, gateBitForm,
          circuitStrideTerm, NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, gateBitForm,
          circuitStrideTerm, NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rw [satSigmaB0_imp_true, satSigmaB0_bAll] at ht2 ⊢
        intro htag u hu
        rw [hn_eq] at hu
        have htag' : satSigmaB0 (updateEnv ρ vBase g) σ'
            (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
              (.and (gateBitForm cVar nTerm sTerm (.var vBase) .one)
                (.neg (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2))))) = true := by
          rwa [← hns _ (by simp [SigmaB0Form.hasStrVar, gateBitForm, circuitStrideTerm,
            NumTerm.hasStrVar, numConst_hasStrVar, hxn, hxs, hxc.symm])]
        have hu' := ht2 htag' u hu
        rw [satSigmaB0_imp_true, satSigmaB0_iff, beq_iff_eq] at hu' ⊢
        intro hsel
        have hsel' : satSigmaB0 (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ'
            (inSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) = true := by
          rwa [← hns _ (hin _ _ rfl rfl)]
        have hiff := hu' hsel'
        rw [← hns _ (by simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hxw.symm])] at hiff
        rw [hiff]
        have hu_n : u < nTerm.eval ρ σ := by
          rwa [← hn_eq, numTerm_eval_update_above nTerm ρ σ vBase g hn] at hu
        have hxu := sat_idxBitForm_iff (mVar := mVar) (vBase := vBase + 3)
          (nTerm := nTerm) (pow2Term := pow2Term) (xIdxTerm := xIdxTerm) (iTerm := .var (vBase + 1))
          (Nat.lt_trans hn (Nat.lt_add_of_pos_right (by decide)))
          (Nat.lt_trans hp (Nat.lt_add_of_pos_right (by decide)))
          (Nat.lt_trans hxT (Nat.lt_add_of_pos_right (by decide)))
          (by dsimp only [NumTerm.maxVar]; omega)
          (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ
          (by rw [numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hm)
          (by rw [numTerm_eval_update_above pow2Term _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above pow2Term ρ σ vBase g hp,
            numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hp2)
          (by rw [numTerm_eval_update_above xIdxTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above xIdxTerm ρ σ vBase g hxT,
            numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn]; exact hx)
          (by rw [numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
            numTerm_eval_update_above nTerm ρ σ vBase g hn, numTerm_eval_var, updateEnv_same]
              exact hu_n)
        rw [hxu]
        simp only [satSigmaB0, σ', updateEnv_same, numTerm_eval_var,
          numTerm_eval_update_above nTerm _ σ (vBase + 1) u (by omega),
          numTerm_eval_update_above nTerm ρ σ vBase g hn,
          numTerm_eval_update_above xIdxTerm _ σ (vBase + 1) u (by omega),
          numTerm_eval_update_above xIdxTerm ρ σ vBase g hxT]
        rfl
      · rwa [hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, rightSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
      · rwa [hns _ (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.imp, SigmaB0Form.iff,
          gateBitForm, leftSelForm, rightSelForm, circuitStrideTerm, NumTerm.hasStrVar,
          numConst_hasStrVar, hxn, hxs, hxc.symm, hxw.symm])]
  rw [heq_form]
  have hst := sat_validEvalTraceForm_iff (cVar := cVar) (xVar := xAux) (wVar := wVar)
    (vBase := vBase) hn hs ρ σ' C hCwf
    (hCn.trans (numTerm_eval_updateStr_unused_here xAux x ρ σ nTerm hxn).symm)
    (hCs.trans (numTerm_eval_updateStr_unused_here xAux x ρ σ sTerm hxs).symm)
    (by dsimp only [σ']; rw [updateEnv_ne _ _ hxc.symm]; exact hCc)
  dsimp only [σ'] at hst
  rw [updateEnv_ne _ _ hxw.symm, updateEnv_same] at hst
  exact hst

/-- Exact semantic adequacy of `circuitLBTTForm`: `SOSat` holds on `(T, pow2Table n)` iff no
well-formed `BoolCircuitDAG` of `varCount = n` and `size ≤ s` has truth table `T`. -/
theorem eval_circuitLBTTForm_iff {tVar mVar cVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmw : mVar ≠ wVar) (hcw : cVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (_ht_n : nTerm.hasStrVar tVar = false) (_ht_p : pow2Term.hasStrVar tVar = false)
    (_ht_s : sTerm.hasStrVar tVar = false)
    (_hm_n : nTerm.hasStrVar mVar = false) (_hm_p : pow2Term.hasStrVar mVar = false)
    (_hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (ρ : Nat → Nat) (σ : Nat → Word) (T : Word)
    (hT_len : T.length = 2 ^ nTerm.eval ρ σ)
    (hp2 : pow2Term.eval ρ (updateEnv (updateEnv σ tVar T) mVar (pow2Table (nTerm.eval ρ σ))) =
      2 ^ nTerm.eval ρ σ)
    (hn_eq : nTerm.eval ρ (updateEnv (updateEnv σ tVar T) mVar (pow2Table (nTerm.eval ρ σ))) =
      nTerm.eval ρ σ)
    (hs_pos : 1 ≤ sTerm.eval ρ (updateEnv (updateEnv σ tVar T) mVar (pow2Table (nTerm.eval ρ σ)))) :
    SOSat ρ (updateEnv (updateEnv σ tVar T) mVar (pow2Table (nTerm.eval ρ σ)))
        (circuitLBTTForm tVar mVar cVar wVar nTerm pow2Term sTerm) ↔
      ¬ ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
        C.gates.length ≤ sTerm.eval ρ (updateEnv (updateEnv σ tVar T) mVar (pow2Table (nTerm.eval ρ σ))) ∧
        PNP.ConstructiveKarpLipton.circuitTable (nTerm.eval ρ σ) C.toOracleCircuit = T := by
  let n := nTerm.eval ρ σ
  let σ₀ := updateEnv (updateEnv σ tVar T) mVar (pow2Table n)
  let s := sTerm.eval ρ σ₀
  let vBase := max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1
  let xVarNum := vBase
  let vEval := vBase + 1
  have hnB : nTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hpB : pow2Term.maxVar < vBase := by dsimp only [vBase]; omega
  have hsB : sTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hnc : ∀ wC, nTerm.eval ρ (updateEnv σ₀ cVar wC) = n := fun wC => by
    rw [numTerm_eval_updateStr_unused_here cVar wC ρ σ₀ nTerm hc_n, hn_eq]
  have hpc : ∀ wC, pow2Term.eval ρ (updateEnv σ₀ cVar wC) = 2 ^ n := fun wC => by
    rw [numTerm_eval_updateStr_unused_here cVar wC ρ σ₀ pow2Term hc_p, hp2]
  have hsc : ∀ wC, sTerm.eval ρ (updateEnv σ₀ cVar wC) = s := fun wC =>
    numTerm_eval_updateStr_unused_here cVar wC ρ σ₀ sTerm hc_s
  dsimp only [circuitLBTTForm, SOSat]
  constructor
  · rintro hsat ⟨C, hCwf, hCvc, hCsz, hCtab⟩
    let C' := C.padToSize s
    have hC'wf : C'.WellFormed := C.padToSize_wellFormed hCwf s
    have hC'vc : C'.varCount = n := hCvc
    have hC'sz : C'.gates.length = s := C.padToSize_length hCsz
    let wC := encodeBoolCircuit C'
    have hwC_len : wC.length = (circuitEncLenTerm nTerm sTerm).eval ρ σ₀ := by
      rw [encodeBoolCircuit_length, hC'vc, hC'sz, circuitEncLenTerm_eval, hn_eq]
    have hwf_sat : satSigmaB0 ρ (updateEnv σ₀ cVar wC)
        (circuitWellFormedForm cVar nTerm sTerm vBase) = true :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ₀ cVar wC)).mpr
        ⟨C', hC'wf, hC'vc.trans (hnc wC).symm, hC'sz.trans (hsc wC).symm, updateEnv_same σ₀ cVar wC⟩
    obtain ⟨xIdx, hxIdx, hx⟩ := hsat wC hwC_len hwf_sat
    rw [hpc wC] at hxIdx
    let x := GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) xIdx (by
      rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hxIdx)
    let w := C'.evalTrace x
    let ρ' := updateEnv ρ xVarNum xIdx
    let σ' := updateEnv (updateEnv σ₀ cVar wC) wVar w
    have hw_len : w.length = sTerm.eval ρ' (updateEnv σ₀ cVar wC) := by
      rw [BoolCircuitDAG.evalTrace_length, hC'sz,
        numTerm_eval_update_above sTerm ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hsB, hsc wC]
    have hn_r : nTerm.eval ρ' σ' = n := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ nTerm hw_n,
        numTerm_eval_update_above nTerm ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hnB, hnc wC]
    have hp_r : pow2Term.eval ρ' σ' = 2 ^ n := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ pow2Term hw_p,
        numTerm_eval_update_above pow2Term ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hpB, hpc wC]
    have hs_r : sTerm.eval ρ' σ' = s := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ sTerm hw_s,
        numTerm_eval_update_above sTerm ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hsB, hsc wC]
    have hxc_r : (NumTerm.var xVarNum).eval ρ' σ' = xIdx := by
      dsimp only [ρ']; rw [numTerm_eval_var, updateEnv_same]
    have hσ'm : σ' mVar = pow2Table (nTerm.eval ρ' σ') := by
      rw [hn_r]
      dsimp only [σ']
      rw [updateEnv_ne _ _ hmw, updateEnv_ne _ _ hmc]
      exact updateEnv_same _ _ _
    have hval_sat : satSigmaB0 ρ' σ'
        (validEvalTraceIdxForm cVar mVar wVar nTerm pow2Term sTerm (.var xVarNum) vEval) = true := by
      apply (sat_validEvalTraceIdxForm_iff hmc hmw hcw (Nat.lt_succ_of_lt hnB)
        (Nat.lt_succ_of_lt hpB) (Nat.lt_succ_of_lt hsB)
        (by dsimp only [NumTerm.maxVar, vEval, xVarNum]; omega)
        ρ' σ' C' hC'wf (hC'vc.trans hn_r.symm) (hC'sz.trans hs_r.symm)
        (by dsimp only [σ']; rw [updateEnv_ne _ _ hcw, updateEnv_same])
        hσ'm (by rw [hp_r, hn_r]) (by simp only [hxc_r, hn_r]; exact hxIdx)).mpr
      have hxc_any : ∀ s1, (NumTerm.var xVarNum).eval ρ' s1 = xIdx := fun _ => by
        dsimp only [ρ']; rw [numTerm_eval_var, updateEnv_same]
      simp only [hxc_any, hn_r]
      dsimp only [σ']
      rw [updateEnv_same]
    have hdiff := hx w hw_len hval_sat
    have hout : satSigmaB0 ρ' σ' (outputBitForm wVar sTerm vEval) = C'.eval x := by
      rw [sat_outputBitForm_iff (Nat.lt_succ_of_lt hsB) ρ' σ' (by rw [hs_r]; exact hs_pos), hs_r]
      dsimp only [σ', w, BoolCircuitDAG.eval]
      rw [hC'sz, updateEnv_same]
    have ht_bit : satSigmaB0 ρ' σ' (.mem (.var xVarNum) tVar) = OracleCircuit.lookup T xIdx := by
      dsimp only [satSigmaB0, σ', ρ', σ₀]
      rw [numTerm_eval_var, updateEnv_same, updateEnv_ne _ _ htw, updateEnv_ne _ _ htc,
        updateEnv_ne _ _ htm, updateEnv_same]
    change (!satSigmaB0 ρ' σ' ((outputBitForm wVar sTerm vEval).iff (.mem (.var xVarNum) tVar))) =
      true at hdiff
    rw [Bool.not_eq_true', satSigmaB0_iff, beq_eq_false_iff_ne, hout, ht_bit] at hdiff
    apply hdiff
    have hce : C'.eval x = C.eval x := C.padToSize_eval hCwf s x
    have hlk : OracleCircuit.lookup T xIdx = T[xIdx]'(by rw [hT_len]; exact hxIdx) := by
      simp [OracleCircuit.lookup, List.getElem?_eq_getElem (by rw [hT_len]; exact hxIdx)]
    have htab_idx : T[xIdx]'(by rw [hT_len]; exact hxIdx) = C.eval x := by
      simp only [← hCtab, PNP.ConstructiveKarpLipton.circuitTable, List.getElem_map]
      exact C.toOracleCircuit_eval hCwf x
    rw [hce, hlk, htab_idx]
  · intro hno wC _ hwf
    obtain ⟨C, hCwf, hCvc, hCsz, hc⟩ :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ₀ cVar wC)).mp hwf
    rw [hnc wC] at hCvc; rw [hsc wC] at hCsz
    have hex : ∃ (xIdx : Nat) (hx : xIdx < 2 ^ n),
        C.eval (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) xIdx (by
          rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hx)) ≠
          OracleCircuit.lookup T xIdx := by
      by_contra hnone
      apply hno
      refine ⟨C, hCwf, hCvc, Nat.le_of_eq hCsz, ?_⟩
      refine List.ext_getElem (by rw [PNP.ConstructiveKarpLipton.circuitTable_length, hT_len]) fun idx h1 h2 => ?_
      have hidx : idx < 2 ^ n := by rwa [PNP.ConstructiveKarpLipton.circuitTable_length] at h1
      simp only [PNP.ConstructiveKarpLipton.circuitTable, List.getElem_map]
      rw [C.toOracleCircuit_eval hCwf]
      have hnot : ¬ (C.eval (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) idx (by
          rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hidx)) ≠
          OracleCircuit.lookup T idx) := fun hc' => hnone ⟨idx, hidx, hc'⟩
      have heq := not_not.mp hnot
      rw [heq]
      simp [OracleCircuit.lookup, List.getElem?_eq_getElem h2]
    obtain ⟨xIdx, hxIdx, hdiff⟩ := hex
    refine ⟨xIdx, by rw [hpc wC]; exact hxIdx, fun w hwlen hval => ?_⟩
    let ρ' := updateEnv ρ xVarNum xIdx
    let σ' := updateEnv (updateEnv σ₀ cVar wC) wVar w
    have hn_r : nTerm.eval ρ' σ' = n := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ nTerm hw_n,
        numTerm_eval_update_above nTerm ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hnB, hnc wC]
    have hp_r : pow2Term.eval ρ' σ' = 2 ^ n := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ pow2Term hw_p,
        numTerm_eval_update_above pow2Term ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hpB, hpc wC]
    have hs_r : sTerm.eval ρ' σ' = s := by
      rw [numTerm_eval_updateStr_unused_here wVar w ρ' _ sTerm hw_s,
        numTerm_eval_update_above sTerm ρ (updateEnv σ₀ cVar wC) xVarNum xIdx hsB, hsc wC]
    have hxc_r : (NumTerm.var xVarNum).eval ρ' σ' = xIdx := by
      dsimp only [ρ']; rw [numTerm_eval_var, updateEnv_same]
    have hσ'm : σ' mVar = pow2Table (nTerm.eval ρ' σ') := by
      rw [hn_r]
      dsimp only [σ']
      rw [updateEnv_ne _ _ hmw, updateEnv_ne _ _ hmc]
      exact updateEnv_same _ _ _
    have htr : w = C.evalTrace (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) xIdx (by
        rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hxIdx)) := by
      have ht := (sat_validEvalTraceIdxForm_iff hmc hmw hcw (Nat.lt_succ_of_lt hnB)
        (Nat.lt_succ_of_lt hpB) (Nat.lt_succ_of_lt hsB)
        (by dsimp only [NumTerm.maxVar, vEval, xVarNum]; omega)
        ρ' σ' C hCwf (hCvc.trans hn_r.symm) (hCsz.trans hs_r.symm)
        (by dsimp only [σ']; rw [updateEnv_ne _ _ hcw]; exact hc)
        hσ'm (by rw [hp_r, hn_r]) (by rw [hxc_r, hn_r]; exact hxIdx)).mp hval
      have hxc_any : ∀ s1, (NumTerm.var xVarNum).eval ρ' s1 = xIdx := fun _ => by
        dsimp only [ρ']; rw [numTerm_eval_var, updateEnv_same]
      dsimp only [xVarNum, vBase] at hxc_any
      simp only [hxc_any, hn_r] at ht
      dsimp only [σ'] at ht
      rw [updateEnv_same] at ht
      exact ht
    have hout : satSigmaB0 ρ' σ' (outputBitForm wVar sTerm vEval) =
        C.eval (GetElem.getElem (PNP.ConstructiveKarpLipton.wordsOfLen n) xIdx (by
          rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hxIdx)) := by
      rw [sat_outputBitForm_iff (Nat.lt_succ_of_lt hsB) ρ' σ' (by rw [hs_r]; exact hs_pos), hs_r]
      dsimp only [σ', BoolCircuitDAG.eval]
      rw [hCsz, updateEnv_same, htr]
    have ht_bit : satSigmaB0 ρ' σ' (.mem (.var xVarNum) tVar) = OracleCircuit.lookup T xIdx := by
      dsimp only [satSigmaB0, σ', ρ', σ₀]
      rw [numTerm_eval_var, updateEnv_same, updateEnv_ne _ _ htw, updateEnv_ne _ _ htc,
        updateEnv_ne _ _ htm, updateEnv_same]
    change (!satSigmaB0 ρ' σ' ((outputBitForm wVar sTerm vEval).iff (.mem (.var xVarNum) tVar))) =
      true
    rw [Bool.not_eq_true', satSigmaB0_iff, beq_eq_false_iff_ne, hout, ht_bit]
    exact hdiff

end PNP.SecondOrderBoundedArith
