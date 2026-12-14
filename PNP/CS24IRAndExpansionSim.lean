/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS24IRMRuleSim

/-!
# CS24 `*`-Resolution Simulation, `SimTrace`, and Corollaries (Sections 4–5)

This module completes the formalization of Chew and Slivovsky (*Towards Uniform Certification
in QBF*, *LMCS* 20(1:14), 2024, Sections 4–5):

1. Section 5 `*`-resolution policy `B(L', R')` (`resPolicy`, `eq_k`, `dif_k`, domain/monotone
   invariants, pivot falsification under `LockL`/`LockR`, and `qef_simulates_irmStep_resolve`).
2. Step-by-step `QEF` trace accumulation (`SimTrace`) and **Theorem 5.9**
   (`cs24_qef_p_simulates_irmCalc`).
3. Section 4 lifting (`cs24LiftLit`, `cs24LiftClause`, `cs24LiftStep`, `cs24LiftProof`) and
   **Theorem 4.15** (`cs24_qef_p_simulates_irCalc`).
4. **Corollary 4.16** (`∀Exp+Res`, `Q-Res`) and **Corollary 5.10** (`LD-Q-Res`) in `EF + ∀-red`.
-/

namespace PNP.CS24IRAndExpansionSim

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.QBFFregeGenuineTransfer
open PNP.CS24PolicyCore
open PNP.CS24IRMRuleSim

/-! ## Section 1: `*`-Resolution Policy `B(L', R')` & `IRMStep.resolve` Simulation -/

private theorem sch_pos : 0 < schemaMaxTree :=
  Nat.pow_pos (by omega)

private theorem sch_mul_le {a b : Nat} (h : a ≤ b) : schemaMaxTree * a ≤ schemaMaxTree * b :=
  Nat.mul_le_mul_left _ h

private theorem sch_k_le (k1 k2 a b : Nat) (hk : k1 ≤ k2) (hab : a ≤ b) :
    k1 * (schemaMaxTree * a) ≤ k2 * (schemaMaxTree * b) :=
  Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hab)

private theorem cs24_le_add_one_mul (m n : Nat) : m ≤ (n + 1) * m := by
  simpa [Nat.succ_eq_add_one] using Nat.le_mul_of_pos_left m (Nat.succ_pos n)

private theorem getElem_append_add {α : Type*} (a b : List α) {k : Nat} (hk : k < b.length) :
    let ab := a ++ b
    ab[a.length + k]'(by rw [List.length_append]; omega) = b[k]'hk := by
  intro ab
  dsimp only [ab]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

private theorem cs24_mem_zipIdx_iff {α : Type*} {xs : List α} {x : α} {i : Nat} :
    (x, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i]'hi = x := by
  have hgen : ∀ (n : Nat) (ys : List α),
      (x, i) ∈ ys.zipIdx n ↔ ∃ hi : i - n < ys.length, n ≤ i ∧ ys[i - n]'hi = x := by
    intro n ys
    induction ys generalizing n with
    | nil => simp
    | cons y ys ih =>
        rw [List.zipIdx_cons, List.mem_cons, ih (n + 1)]
        constructor
        · intro h
          rcases h with heq | ⟨hi, hle, hget⟩
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            refine ⟨by simp, Nat.le_refl _, ?_⟩
            simp
          · refine ⟨by simp only [List.length_cons]; omega, by omega, ?_⟩
            have hsub : i - n = (i - (n + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, hget]
        · rintro ⟨hi, hle, hget⟩
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · left; simp only [Nat.sub_self, List.getElem_cons_zero] at hget; exact Prod.ext hget.symm rfl
          · right
            have hi' : i - (n + 1) < ys.length := by simp only [List.length_cons] at hi; omega
            refine ⟨hi', hlt, ?_⟩
            have hsub : i - n = (i - (n + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ] at hget
            exact hget
  simpa using hgen 0 xs

private theorem irmLookup_append_some_none {τ₁ τ₂ : List (Nat × LDPol)} {u : Nat} :
    irmLookup (τ₁ ++ τ₂) u = (irmLookup τ₁ u).or (irmLookup τ₂ u) := by
  dsimp only [irmLookup]
  rw [List.find?_append]
  cases h : List.find? (fun p => p.1 == u) τ₁ with
  | none => simp
  | some p => simp

private theorem irmLookup_canonAnnot_ge {P : Prefix} (_hnodup : (P.map Prod.snd).Nodup)
    (v u : Nat) (τ : List (Nat × Bool)) (hge : ¬(levelOf P u < levelOf P v)) :
    irLookup (canonAnnot P v τ) u = none := by
  cases h : irLookup (canonAnnot P v τ) u with
  | none => rfl
  | some b =>
      exfalso
      have hmem : (u, b) ∈ canonAnnot P v τ := by
        dsimp only [irLookup] at h
        cases hf : List.find? (fun p => p.1 == u) (canonAnnot P v τ) with
        | none => rw [hf] at h; cases h
        | some p =>
            rw [hf] at h
            simp only [Option.map_some, Option.some.injEq] at h
            have hmem' := List.mem_of_find?_eq_some hf
            have heq := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Bool => p.1 == u) hf)
            rcases p with ⟨k, b'⟩
            dsimp only at heq h; subst heq; subst h; exact hmem'
      dsimp only [canonAnnot] at hmem
      rcases List.mem_filterMap.mp hmem with ⟨⟨q, w⟩, hpw, hp⟩
      dsimp only at hp
      split_ifs at hp with hc
      · rcases Option.map_eq_some_iff.mp hp with ⟨b', _, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hge hc.2

private theorem irmLookup_irmCanonAnnot_ge {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (v u : Nat) (α : List (Nat × LDPol)) (hge : ¬(levelOf P u < levelOf P v)) :
    irmLookup (irmCanonAnnot P v α) u = none := by
  rw [irmLookup_irmCanonAnnot P hnodup v u α]
  have hf : (isUnivVar P u && decide (levelOf P u < levelOf P v)) = false := by
    simp [decide_eq_false hge]
  simp [hf]

private theorem irmLookup_irmCanonAnnot_lt_u {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    {v u : Nat} (α : List (Nat × LDPol)) (hu : quantOf P u = some .univ)
    (hlt : levelOf P u < levelOf P v) :
    irmLookup (irmCanonAnnot P v α) u = irmLookup α u := by
  rw [irmLookup_irmCanonAnnot P hnodup v u α]
  simp [isUnivVar, hu, hlt]

private theorem cs24_irmLookup_irmBoolAnnot (ξ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot ξ) u = (irLookup ξ u).map ldPolOfBool := by
  induction ξ with
  | nil => simp [irmBoolAnnot, irmLookup, irLookup]
  | cons p rest ih =>
      obtain ⟨w, b⟩ := p
      dsimp only [irmBoolAnnot, irmLookup, irLookup]
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      dsimp only
      by_cases hw : (w == u) = true
      · simp [hw]
      · have hwf : (w == u) = false := Bool.eq_false_iff.mpr hw
        simpa [hwf, irmBoolAnnot, irmLookup, irLookup] using ih

private theorem irmResolveDomainsOK_disjoint {P : Prefix} {v u : Nat}
    {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hok : irmResolveDomainsOK P v τ ξ σ = true) :
    ((irmLookup (irmBoolAnnot τ) u).isSome → (irmLookup ξ u).isNone ∧ (irmLookup σ u).isNone) ∧
    ((irmLookup ξ u).isSome → (irmLookup σ u).isNone) := by
  simp only [irmResolveDomainsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hτ⟩, hξ⟩ := hok
  constructor
  · intro hsome
    rw [cs24_irmLookup_irmBoolAnnot, Option.isSome_map] at hsome
    dsimp only [irLookup] at hsome
    cases hf : τ.find? (fun p => p.1 == u) with
    | none => rw [hf] at hsome; simp at hsome
    | some p =>
        have hp := List.mem_of_find?_eq_some hf
        have heq := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Bool => p.1 == u) hf)
        have ha := (List.all_eq_true.mp hτ) p hp
        simp only [heq, Bool.and_eq_true] at ha
        exact ha
  · intro hsome
    dsimp only [irmLookup] at hsome
    cases hf : ξ.find? (fun p => p.1 == u) with
    | none => rw [hf] at hsome; simp at hsome
    | some p =>
        have hp := List.mem_of_find?_eq_some hf
        have heq := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × LDPol => p.1 == u) hf)
        have ha := (List.all_eq_true.mp hξ) p hp
        simpa [heq] using ha

/-- Flatten quadruples of extension formulas into a flat definition list. -/
def flattenQuads : List (PForm × PForm × PForm × PForm) → List PForm
  | [] => []
  | (a, b, c, d) :: xs => a :: b :: c :: d :: flattenQuads xs

/-- Length of `flattenQuads qs`. -/
theorem length_flattenQuads (qs : List (PForm × PForm × PForm × PForm)) :
    (flattenQuads qs).length = 4 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [flattenQuads, ih]; omega

/-- Element access at index `4 * i + offset` in `flattenQuads qs`. -/
theorem getElem_flattenQuads (qs : List (PForm × PForm × PForm × PForm))
    {i : Nat} (hi : i < qs.length) :
    let fq := flattenQuads qs
    fq[4 * i]'(by rw [length_flattenQuads]; omega) = (qs[i]'hi).1 ∧
    fq[4 * i + 1]'(by rw [length_flattenQuads]; omega) = (qs[i]'hi).2.1 ∧
    fq[4 * i + 2]'(by rw [length_flattenQuads]; omega) = (qs[i]'hi).2.2.1 ∧
    fq[4 * i + 3]'(by rw [length_flattenQuads]; omega) = (qs[i]'hi).2.2.2 := by
  induction qs generalizing i with
  | nil => cases hi
  | cons q qs ih =>
      rcases q with ⟨a, b, c, d⟩
      cases i with
      | zero => simp [flattenQuads]
      | succ j =>
          have hj : j < qs.length := by simp at hi; omega
          have h := ih hj
          simp only [List.getElem_cons_succ] at h ⊢
          have h0 : 4 * (j + 1) = (4 * j) + 1 + 1 + 1 + 1 := by omega
          have h1 : 4 * (j + 1) + 1 = (4 * j + 1) + 1 + 1 + 1 + 1 := by omega
          have h2 : 4 * (j + 1) + 2 = (4 * j + 2) + 1 + 1 + 1 + 1 := by omega
          have h3 : 4 * (j + 1) + 3 = (4 * j + 3) + 1 + 1 + 1 + 1 := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [flattenQuads]; simp only [h0, List.getElem_cons_succ]; exact h.1
          · dsimp only [flattenQuads]; simp only [h1, List.getElem_cons_succ]; exact h.2.1
          · dsimp only [flattenQuads]; simp only [h2, List.getElem_cons_succ]; exact h.2.2.1
          · dsimp only [flattenQuads]; simp only [h3, List.getElem_cons_succ]; exact h.2.2.2

/-- Membership characterization for `flattenQuads`. -/
theorem mem_flattenQuads_iff {qs : List (PForm × PForm × PForm × PForm)} {φ : PForm} :
    φ ∈ flattenQuads qs ↔ ∃ q ∈ qs, φ = q.1 ∨ φ = q.2.1 ∨ φ = q.2.2.1 ∨ φ = q.2.2.2 := by
  induction qs with
  | nil => simp [flattenQuads]
  | cons q qs ih =>
      rcases q with ⟨a, b, c, d⟩
      simp only [flattenQuads, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with h1 | h2 | h3 | h4 | ⟨q', hq', he⟩
        · exact ⟨(a, b, c, d), Or.inl rfl, Or.inl h1⟩
        · exact ⟨(a, b, c, d), Or.inl rfl, Or.inr (Or.inl h2)⟩
        · exact ⟨(a, b, c, d), Or.inl rfl, Or.inr (Or.inr (Or.inl h3))⟩
        · exact ⟨(a, b, c, d), Or.inl rfl, Or.inr (Or.inr (Or.inr h4))⟩
        · exact ⟨q', Or.inr hq', he⟩
      · rintro ⟨q', rfl | hq', he⟩
        · rcases he with rfl | rfl | rfl | rfl <;> simp
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q', hq', he⟩)))

/-- Extension variable index for prefix equality flag `eq_k` in `resPolicyDefs`. -/
def resEqVar (base0 k : Nat) : Nat :=
  if k = 0 then base0 else base0 + 4 * k

/-- Extension variable index for prefix selector flag `dif_k` in `resPolicyDefs`. -/
def resDifVar (base0 k : Nat) : Nat :=
  if k = 0 then base0 + 1 else base0 + 4 * k + 1

/-- Extension variable index for selector `s_k` in `resPolicy`. -/
def resSetVar (base0 k : Nat) : Nat :=
  base0 + 2 + 4 * k

/-- Extension variable index for value `v_k` in `resPolicy`. -/
def resValVar (base0 k : Nat) : Nat :=
  base0 + 2 + 4 * k + 1

/-- Boolean formula representing `annoVarPForm` on arbitrary formulas `(s, v)`. -/
def annoBoolPForm (s v : PForm) : Option LDPol → PForm
  | none => s.neg
  | some .star => s
  | some .pos => s.and v
  | some .neg => s.and v.neg

/-- `annoBoolPForm` on variable atoms coincides with `annoVarPForm`. -/
theorem annoBoolPForm_vars (sv vv : Nat) (a : Option LDPol) :
    annoBoolPForm (PForm.var sv) (PForm.var vv) a = annoVarPForm sv vv a := by
  cases a with
  | none => rfl
  | some p => cases p <;> rfl

private theorem maxVarSucc_annoBoolPForm_le {s v : PForm} {N : Nat}
    (hs : s.maxVarSucc ≤ N) (hv : v.maxVarSucc ≤ N) (a : Option LDPol) :
    (annoBoolPForm s v a).maxVarSucc ≤ N := by
  cases a with
  | none => simpa [annoBoolPForm, maxVarSucc_neg] using hs
  | some p =>
      cases p with
      | star => exact hs
      | pos => simp [annoBoolPForm, maxVarSucc_and, hs, hv]
      | neg => simp [annoBoolPForm, maxVarSucc_and, maxVarSucc_neg, hs, hv]

private theorem formSize_annoBoolPForm_le {s v : PForm} {Ks Kv : Nat}
    (hs : s.formSize ≤ Ks) (hv : v.formSize ≤ Kv) (a : Option LDPol) :
    (annoBoolPForm s v a).formSize ≤ Ks + Kv + 7 := by
  cases a with
  | none => simp [annoBoolPForm]; omega
  | some p =>
      cases p with
      | star => simp [annoBoolPForm]; omega
      | pos => simp [annoBoolPForm]; omega
      | neg => simp [annoBoolPForm]; omega

/-- Single-coordinate locked instantiation `(s', v')` under optional `LDPol`. -/
def instValPForm (s v : PForm) : Option LDPol → PForm × PForm
  | none => (s, v)
  | some q => (PForm.top, PForm.iteForm s v (boolPForm (q == .pos)))

private theorem maxVarSucc_instValPForm_le {s v : PForm} {N : Nat}
    (hs : s.maxVarSucc ≤ N) (hv : v.maxVarSucc ≤ N) (a : Option LDPol) :
    (instValPForm s v a).1.maxVarSucc ≤ N ∧ (instValPForm s v a).2.maxVarSucc ≤ N := by
  cases a with
  | none => exact ⟨hs, hv⟩
  | some q =>
      refine ⟨by simp only [instValPForm]; rw [maxVarSucc_top]; exact Nat.zero_le _, ?_⟩
      simp only [instValPForm, maxVarSucc_iteForm]
      exact Nat.max_le.mpr ⟨hs, Nat.max_le.mpr ⟨hv, by rw [maxVarSucc_boolPForm]; exact Nat.zero_le _⟩⟩

private theorem formSize_instValPForm_le (sv vv : Nat) (a : Option LDPol) :
    (instValPForm (PForm.var sv) (PForm.var vv) a).1.formSize ≤ 3 ∧
    (instValPForm (PForm.var sv) (PForm.var vv) a).2.formSize ≤ 15 := by
  cases a with
  | none => simp [instValPForm, PForm.formSize]
  | some q =>
      refine ⟨by simp [instValPForm, PForm.top, PForm.formSize], ?_⟩
      have hb : (boolPForm (q == .pos)).formSize ≤ 3 := by
        cases (q == .pos) <;> simp [boolPForm, PForm.top, PForm.formSize]
      simp only [instValPForm, PForm.iteForm, PForm.and, PForm.neg, PForm.formSize] at hb ⊢
      omega

/-- Definition quadruple `(s_k, v_k, eq_{k+1}, dif_{k+1})` at universal coordinate `(u, k)` for
`B(L', R')` simulating `IRMStep.resolve v τ ξ σ` (`CS24` Section 5 with `[CS24-E1..E4]` repairs). -/
def resStepQuad (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 k u : Nat) :
    PForm × PForm × PForm × PForm :=
  let eqK := PForm.var (resEqVar base0 k)
  let difK := PForm.var (resDifVar base0 k)
  let sL := PForm.var (P_L.setAt k)
  let vL := PForm.var (P_L.valAt k)
  let sR := PForm.var (P_R.setAt k)
  let vR := PForm.var (P_R.valAt k)
  if levelOf Φ.qprefix u < levelOf Φ.qprefix v then
    let tτ := irmLookup (irmBoolAnnot τ) u
    let tξ := irmLookup ξ u
    let tσ := irmLookup σ u
    let okL := annoBoolPForm sL vL (tτ.or tξ)
    let okR := annoBoolPForm sR vR (tτ.or tσ)
    let lockedL := instValPForm sL vL tσ
    let lockedR := instValPForm sR vR tξ
    let sAct := PForm.iteForm okL (PForm.iteForm okR (sL.or sR) sR) sL
    let vAct := PForm.iteForm okL (PForm.iteForm okR (PForm.iteForm sL vL vR) vR) vL
    let sLocked := PForm.iteForm difK lockedR.1 lockedL.1
    let vLocked := PForm.iteForm difK lockedR.2 lockedL.2
    (PForm.iteForm eqK sAct sLocked, PForm.iteForm eqK vAct vLocked,
      PForm.iteForm eqK (okL.and okR) PForm.bot, PForm.iteForm eqK (okL.and okR.neg) difK)
  else
    let chooseR := PForm.iteForm eqK (PForm.var v) difK
    (PForm.iteForm chooseR sR sL, PForm.iteForm chooseR vR vL, eqK, difK)

/-- Extension definitions `B(L', R')` for `IRMStep.resolve v τ ξ σ`. -/
def resPolicyDefs (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat) : List PForm :=
  PForm.top :: PForm.bot :: flattenQuads
    ((univVarsAsc Φ).zipIdx.map fun (u, k) => resStepQuad Φ P_L P_R v τ ξ σ base0 k u)

/-- Policy variables `(setVars, valVars)` allocated by `resPolicyDefs`. -/
def resPolicy (Φ : PCNF) (base0 : Nat) : PolicyVars where
  setVars := (List.range (univVarsAsc Φ).length).map (fun k => resSetVar base0 k)
  valVars := (List.range (univVarsAsc Φ).length).map (fun k => resValVar base0 k)

/-- Length of `resPolicyDefs` is `2 + 4 * (univVarsAsc Φ).length`. -/
theorem resPolicyDefs_length (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat) :
    (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length := by
  simp [resPolicyDefs, length_flattenQuads]; omega

/-- The `k`-th `Set` variable of `resPolicy Φ base0` is `resSetVar base0 k`. -/
theorem resPolicy_setAt (Φ : PCNF) (base0 : Nat) {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    (resPolicy Φ base0).setAt k = resSetVar base0 k := by
  simp [PolicyVars.setAt, resPolicy, hk]

/-- The `k`-th `Val` variable of `resPolicy Φ base0` is `resValVar base0 k`. -/
theorem resPolicy_valAt (Φ : PCNF) (base0 : Nat) {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    (resPolicy Φ base0).valAt k = resValVar base0 k := by
  simp [PolicyVars.valAt, resPolicy, hk]

/-- Upper bound (`≤ 140`) on the `formSize` of all four definitions in `resStepQuad`. -/
theorem resStepQuad_formSize_le (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 k u : Nat) :
    let q := resStepQuad Φ P_L P_R v τ ξ σ base0 k u
    q.1.formSize ≤ 140 ∧ q.2.1.formSize ≤ 140 ∧ q.2.2.1.formSize ≤ 140 ∧ q.2.2.2.formSize ≤ 140 := by
  dsimp only [resStepQuad]
  split_ifs with hlt
  · have hokL : (annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))).formSize ≤ 9 := by
      have h := formSize_annoBoolPForm_le (s := PForm.var (P_L.setAt k)) (v := PForm.var (P_L.valAt k))
        (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
        ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
      omega
    have hokR : (annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
        ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))).formSize ≤ 9 := by
      have h := formSize_annoBoolPForm_le (s := PForm.var (P_R.setAt k)) (v := PForm.var (P_R.valAt k))
        (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
        ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
      omega
    have hll := formSize_instValPForm_le (P_L.setAt k) (P_L.valAt k) (irmLookup σ u)
    have hlr := formSize_instValPForm_le (P_R.setAt k) (P_R.valAt k) (irmLookup ξ u)
    simp only [PForm.iteForm, PForm.and, PForm.or, PForm.neg, PForm.formSize]
      at hokL hokR hll hlr ⊢
    omega
  · simp only [PForm.iteForm, PForm.and, PForm.neg, PForm.formSize]
    omega

/-- Every extension definition in `resPolicyDefs` has `formSize ≤ 140`. -/
theorem resPolicyDefs_formSize_le (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat)
    {d : PForm} (hd : d ∈ resPolicyDefs Φ P_L P_R v τ ξ σ base0) :
    d.formSize ≤ 140 := by
  dsimp only [resPolicyDefs] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · simp [PForm.top, PForm.formSize]
  · rcases List.mem_cons.mp hd1 with rfl | hd2
    · simp [PForm.formSize]
    · rw [mem_flattenQuads_iff] at hd2
      rcases hd2 with ⟨q, hq, hcase⟩
      rcases List.mem_map.mp hq with ⟨⟨u, k⟩, _, rfl⟩
      dsimp only at hcase
      have hs := resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u
      rcases hcase with rfl | rfl | rfl | rfl <;> omega

/-- Total `listFormSize` of `resPolicyDefs` is bounded by `140 * (4 * Φ.qprefix.length + 2)`. -/
theorem resPolicyDefs_listFormSize_le (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat) :
    PForm.listFormSize (resPolicyDefs Φ P_L P_R v τ ξ σ base0) ≤ 140 * (4 * Φ.qprefix.length + 2) := by
  have h1 : PForm.listFormSize (resPolicyDefs Φ P_L P_R v τ ξ σ base0) ≤
      140 * (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length := by
    have hgen : ∀ (xs : List PForm), (∀ x ∈ xs, x.formSize ≤ 140) → PForm.listFormSize xs ≤ 140 * xs.length := by
      intro xs hx
      induction xs with
      | nil => simp [PForm.listFormSize]
      | cons x xs ih =>
          simp only [PForm.listFormSize, List.map_cons, List.sum_cons, List.length_cons]
          have hhd := hx x (by simp)
          have htl := ih fun y hy => hx y (by simp [hy]); dsimp only [PForm.listFormSize] at htl; omega
    exact hgen _ fun d hd => resPolicyDefs_formSize_le Φ P_L P_R v τ ξ σ base0 hd
  rw [resPolicyDefs_length] at h1; have hlen := univVarsAsc_length_le Φ; omega

private theorem resPolicyDefs_getElem_0 (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat) :
    GetElem.getElem (resPolicyDefs Φ P_L P_R v τ ξ σ base0) 0 (by rw [resPolicyDefs_length]; omega) = PForm.top := rfl

private theorem resPolicyDefs_getElem_1 (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat) :
    GetElem.getElem (resPolicyDefs Φ P_L P_R v τ ξ σ base0) 1 (by rw [resPolicyDefs_length]; omega) = PForm.bot := rfl

/-- Indexing `resPolicyDefs` at `2 + 4 * k + {0,1,2,3}` yields the `k`-th step quadruple. -/
theorem resPolicyDefs_getElem_quad (Φ : PCNF) (P_L P_R : PolicyVars) (v : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (base0 : Nat)
    {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    let rd := resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let q := resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)
    rd[2 + 4 * k]'(by rw [resPolicyDefs_length]; omega) = q.1 ∧
    rd[2 + 4 * k + 1]'(by rw [resPolicyDefs_length]; omega) = q.2.1 ∧
    rd[2 + 4 * k + 2]'(by rw [resPolicyDefs_length]; omega) = q.2.2.1 ∧
    rd[2 + 4 * k + 3]'(by rw [resPolicyDefs_length]; omega) = q.2.2.2 := by
  intro rd q; let qs := (univVarsAsc Φ).zipIdx.map fun (u, j) => resStepQuad Φ P_L P_R v τ ξ σ base0 j u
  have hkq : k < qs.length := by simp [qs, hk]
  have hget := getElem_flattenQuads qs hkq
  have hq_eq : qs[k]'hkq = q := by simp only [qs, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, q]
  rw [hq_eq] at hget
  have h0 : 2 + 4 * k = (4 * k) + 1 + 1 := by omega
  have h1 : 2 + 4 * k + 1 = (4 * k + 1) + 1 + 1 := by omega
  have h2 : 2 + 4 * k + 2 = (4 * k + 2) + 1 + 1 := by omega
  have h3 : 2 + 4 * k + 3 = (4 * k + 3) + 1 + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [rd, resPolicyDefs]; simp only [h0, List.getElem_cons_succ]; exact hget.1
  · dsimp only [rd, resPolicyDefs]; simp only [h1, List.getElem_cons_succ]; exact hget.2.1
  · dsimp only [rd, resPolicyDefs]; simp only [h2, List.getElem_cons_succ]; exact hget.2.2.1
  · dsimp only [rd, resPolicyDefs]; simp only [h3, List.getElem_cons_succ]; exact hget.2.2.2

private theorem pefExtValid_of_forall_idx (base0 : Nat) (ds : List PForm)
    (h : ∀ j (hj : j < ds.length), (ds[j]'hj).maxVarSucc ≤ base0 + j) : pefExtValid base0 ds := by
  induction ds generalizing base0 with
  | nil => simp [pefExtValid]
  | cons d rest ih =>
      refine ⟨h 0 (by simp), ih (base0 + 1) fun j hj => ?_⟩
      simpa only [List.getElem_cons_succ, show base0 + 1 + j = base0 + (j + 1) by omega] using
        h (j + 1) (Nat.succ_lt_succ hj)

/-- Extension validity of `resPolicyDefs` at `base0 := base + defs.length`. -/
theorem pefExtValid_resPolicyDefs {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hv_lt : v < base + defs.length) (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R) :
    pefExtValid (base + defs.length) (resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) := by
  let base0 := base + defs.length; let rd := resPolicyDefs Φ P_L P_R v τ ξ σ base0; let us := univVarsAsc Φ
  refine pefExtValid_of_forall_idx base0 rd ?_; intro j hj; rw [resPolicyDefs_length] at hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · rcases Nat.eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
    · rw [resPolicyDefs_getElem_0]; simp [PForm.top, PForm.maxVarSucc]
    · simp only [show j = 1 by omega]; rw [resPolicyDefs_getElem_1]; simp [PForm.maxVarSucc]
  · let k := (j - 2) / 4; let r := (j - 2) % 4; have hk : k < (univVarsAsc Φ).length := by omega
    have hquad := resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk
    have hmax_lt : PForm.maxVarSucc (resStepQuad Φ P_L P_R v τ ξ σ base0 k (us[k]'hk)).1 ≤ base0 + 2 + 4 * k ∧
        PForm.maxVarSucc (resStepQuad Φ P_L P_R v τ ξ σ base0 k (us[k]'hk)).2.1 ≤ base0 + 2 + 4 * k ∧
        PForm.maxVarSucc (resStepQuad Φ P_L P_R v τ ξ σ base0 k (us[k]'hk)).2.2.1 ≤ base0 + 2 + 4 * k ∧
        PForm.maxVarSucc (resStepQuad Φ P_L P_R v τ ξ σ base0 k (us[k]'hk)).2.2.2 ≤ base0 + 2 + 4 * k := by
      have hsL : (PForm.var (P_L.setAt k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        simp [PForm.maxVarSucc]; have := hpL.setVars_lt k hk; omega
      have hvL : (PForm.var (P_L.valAt k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        simp [PForm.maxVarSucc]; have := hpL.valVars_lt k hk; omega
      have hsR : (PForm.var (P_R.setAt k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        simp [PForm.maxVarSucc]; have := hpR.setVars_lt k hk; omega
      have hvR : (PForm.var (P_R.valAt k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        simp [PForm.maxVarSucc]; have := hpR.valVars_lt k hk; omega
      have heqK : (PForm.var (resEqVar base0 k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        cases k <;> simp [resEqVar, PForm.maxVarSucc]
      have hdifK : (PForm.var (resDifVar base0 k)).maxVarSucc ≤ base0 + 2 + 4 * k := by
        cases k with
        | zero => simp [resDifVar, PForm.maxVarSucc]
        | succ _ => simp [resDifVar, PForm.maxVarSucc]; omega
      have hmv : (PForm.var v).maxVarSucc ≤ base0 + 2 + 4 * k := by simp [PForm.maxVarSucc]; omega
      dsimp only [resStepQuad]; split_ifs with hlt
      · have hokL := maxVarSucc_annoBoolPForm_le hsL hvL
          ((irmLookup (irmBoolAnnot τ) (us[k]'hk)).or (irmLookup ξ (us[k]'hk)))
        have hokR := maxVarSucc_annoBoolPForm_le hsR hvR
          ((irmLookup (irmBoolAnnot τ) (us[k]'hk)).or (irmLookup σ (us[k]'hk)))
        have hll := maxVarSucc_instValPForm_le hsL hvL (irmLookup σ (us[k]'hk))
        have hlr := maxVarSucc_instValPForm_le hsR hvR (irmLookup ξ (us[k]'hk))
        have hbot : PForm.bot.maxVarSucc = 0 := rfl
        exact ⟨by simp [maxVarSucc_iteForm, maxVarSucc_or, heqK, hdifK, hokL, hokR, hsL, hsR, hll.1, hlr.1],
          by simp [maxVarSucc_iteForm, heqK, hdifK, hokL, hokR, hsL, hvL, hvR, hll.2, hlr.2],
          by simp [maxVarSucc_iteForm, maxVarSucc_and, hbot, heqK, hokL, hokR],
          by simp [maxVarSucc_iteForm, maxVarSucc_and, maxVarSucc_neg, heqK, hdifK, hokL, hokR]⟩
      · exact ⟨by simp [maxVarSucc_iteForm, heqK, hdifK, hmv, hsL, hsR],
          by simp [maxVarSucc_iteForm, heqK, hdifK, hmv, hvL, hvR], heqK, hdifK⟩
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    dsimp only [us] at hmax_lt
    rcases hr4 with hr | hr | hr | hr
    · simp only [show j = 2 + 4 * k by omega]; rw [hquad.1]; omega
    · simp only [show j = 2 + 4 * k + 1 by omega]; rw [hquad.2.1]; omega
    · simp only [show j = 2 + 4 * k + 2 by omega]; rw [hquad.2.2.1]; omega
    · simp only [show j = 2 + 4 * k + 3 by omega]; rw [hquad.2.2.2]; omega

private theorem res_eq_dif_depLevel_le {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs) (hv_ex : isExistVar Φ.qprefix v = true)
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R) :
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length); let base0 := base + defs.length
    ∀ k ≤ (univVarsAsc Φ).length,
      extDepLevel Φ base defs' (resEqVar base0 k) ≤ levelOf Φ.qprefix v ∧
      extDepLevel Φ base defs' (resDifVar base0 k) ≤ levelOf Φ.qprefix v ∧
      (∀ j, k ≤ j → (hj : j < (univVarsAsc Φ).length) →
        extDepLevel Φ base defs' (resEqVar base0 k) ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) j hj) ∧
        extDepLevel Φ base defs' (resDifVar base0 k) ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) j hj)) := by
  let us := univVarsAsc Φ; intro defs' base0 k hk
  have hv_lt : v < base + defs.length :=
    Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hv_ex)))
      (by omega)
  have hnew := pefExtValid_resPolicyDefs τ ξ σ hv_lt hpL hpR
  have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hpL' := hpL.append_right hvalid hvalid'; have hpR' := hpR.append_right hvalid hvalid'
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  induction k with
  | zero =>
      have hj0 : defs.length + 0 < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hj1 : defs.length + 1 < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hdep0 := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + 0) hj0
      have hdep1 := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + 1) hj1
      rw [getElem_append_add defs _ (by rw [hlen]; omega), resPolicyDefs_getElem_0, pformDepLevel_top] at hdep0
      rw [getElem_append_add defs _ (by rw [hlen]; omega), resPolicyDefs_getElem_1, pformDepLevel_bot] at hdep1
      have h0 : extDepLevel Φ base defs' (resEqVar base0 0) = 0 := by simpa [resEqVar, base0] using hdep0
      have h1 : extDepLevel Φ base defs' (resDifVar base0 0) = 0 := by
        rw [show base + (defs.length + 1) = resDifVar base0 0 by simp [resDifVar, base0]; omega] at hdep1; exact hdep1
      rw [h0, h1]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | succ k ih =>
      have hk'' : k < (univVarsAsc Φ).length := by omega
      obtain ⟨ih_eq_v, ih_dif_v, ih_j⟩ := ih (by omega); obtain ⟨ih_eq_k, ih_dif_k⟩ := ih_j k (Nat.le_refl k) hk''
      have hj2 : defs.length + (2 + 4 * k + 2) < defs'.length := by
        dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hj3 : defs.length + (2 + 4 * k + 3) < defs'.length := by
        dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hdep2 := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + (2 + 4 * k + 2)) hj2
      have hdep3 := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + (2 + 4 * k + 3)) hj3
      have hadd2 : base + (defs.length + (2 + 4 * k + 2)) = resEqVar base0 (k + 1) := by simp [resEqVar, base0]; omega
      have hadd3 : base + (defs.length + (2 + 4 * k + 3)) = resDifVar base0 (k + 1) := by simp [resDifVar, base0]; omega
      rw [hadd2, getElem_append_add defs _ (by rw [hlen]; omega),
        (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk'').2.2.1] at hdep2
      rw [hadd3, getElem_append_add defs _ (by rw [hlen]; omega),
        (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk'').2.2.2] at hdep3
      dsimp only [resStepQuad] at hdep2 hdep3; let uk := GetElem.getElem (univVarsAsc Φ) k hk''
      split_ifs at hdep2 hdep3 with hlt
      · have hsL : extDepLevel Φ base defs' (P_L.setAt k) ≤ levelOf Φ.qprefix uk := hpL'.setVars_dep k hk''
        have hvL : extDepLevel Φ base defs' (P_L.valAt k) ≤ levelOf Φ.qprefix uk := hpL'.valVars_dep k hk''
        have hsR : extDepLevel Φ base defs' (P_R.setAt k) ≤ levelOf Φ.qprefix uk := hpR'.setVars_dep k hk''
        have hvR : extDepLevel Φ base defs' (P_R.valAt k) ≤ levelOf Φ.qprefix uk := hpR'.valVars_dep k hk''
        have hokL : pformDepLevel (extDepLevel Φ base defs') (annoBoolPForm (PForm.var (P_L.setAt k))
            (PForm.var (P_L.valAt k)) ((irmLookup (irmBoolAnnot τ) uk).or (irmLookup ξ uk))) ≤
            levelOf Φ.qprefix uk := by
          cases (irmLookup (irmBoolAnnot τ) uk).or (irmLookup ξ uk) with
          | none => simp [annoBoolPForm, pformDepLevel_neg, pformDepLevel_var, hsL]
          | some p => cases p with
            | star => simp [annoBoolPForm, pformDepLevel_var, hsL]
            | pos => simp [annoBoolPForm, pformDepLevel_and, pformDepLevel_var, hsL, hvL]
            | neg => simp [annoBoolPForm, pformDepLevel_and, pformDepLevel_neg, pformDepLevel_var, hsL, hvL]
        have hokR : pformDepLevel (extDepLevel Φ base defs') (annoBoolPForm (PForm.var (P_R.setAt k))
            (PForm.var (P_R.valAt k)) ((irmLookup (irmBoolAnnot τ) uk).or (irmLookup σ uk))) ≤
            levelOf Φ.qprefix uk := by
          cases (irmLookup (irmBoolAnnot τ) uk).or (irmLookup σ uk) with
          | none => simp [annoBoolPForm, pformDepLevel_neg, pformDepLevel_var, hsR]
          | some p => cases p with
            | star => simp [annoBoolPForm, pformDepLevel_var, hsR]
            | pos => simp [annoBoolPForm, pformDepLevel_and, pformDepLevel_var, hsR, hvR]
            | neg => simp [annoBoolPForm, pformDepLevel_and, pformDepLevel_neg, pformDepLevel_var, hsR, hvR]
        have heq_k_le : extDepLevel Φ base defs' (resEqVar base0 (k + 1)) ≤ levelOf Φ.qprefix uk := by
          rw [hdep2, pformDepLevel_iteForm, pformDepLevel_and, pformDepLevel_bot, pformDepLevel_var]
          dsimp only [uk] at hokL hokR ⊢; omega
        have hdif_k_le : extDepLevel Φ base defs' (resDifVar base0 (k + 1)) ≤ levelOf Φ.qprefix uk := by
          rw [hdep3, pformDepLevel_iteForm, pformDepLevel_and, pformDepLevel_neg, pformDepLevel_var, pformDepLevel_var]
          dsimp only [uk] at hokL hokR ⊢; omega
        refine ⟨Nat.le_trans heq_k_le (Nat.le_of_lt hlt), Nat.le_trans hdif_k_le (Nat.le_of_lt hlt),
          fun j hkj hjm => ?_⟩
        have hmono := Nat.le_of_lt (univVarsAsc_strictly_increasing Φ k j hk'' hjm (by omega))
        exact ⟨Nat.le_trans heq_k_le hmono, Nat.le_trans hdif_k_le hmono⟩
      · have heq_k_eq : extDepLevel Φ base defs' (resEqVar base0 (k + 1)) =
            extDepLevel Φ base defs' (resEqVar base0 k) := by rw [hdep2, pformDepLevel_var]
        have hdif_k_eq : extDepLevel Φ base defs' (resDifVar base0 (k + 1)) =
            extDepLevel Φ base defs' (resDifVar base0 k) := by rw [hdep3, pformDepLevel_var]
        rw [heq_k_eq, hdif_k_eq]
        exact ⟨ih_eq_v, ih_dif_v, fun j hkj hjm => ih_j j (Nat.le_trans (Nat.le_succ k) hkj) hjm⟩

/-- `resPolicy` satisfies `PolicyValid` after appending `resPolicyDefs`. -/
theorem policyValid_resPolicy {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs) (hv_ex : isExistVar Φ.qprefix v = true)
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R) :
    PolicyValid Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      (resPolicy Φ (base + defs.length)) := by
  let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
  have hv_lt_base : v < base := Nat.lt_of_lt_of_le
    (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hv_ex))) hge
  have hv_lt : v < base0 := Nat.lt_of_lt_of_le hv_lt_base (Nat.le_add_right _ _)
  have hnew := pefExtValid_resPolicyDefs τ ξ σ hv_lt hpL hpR; have hvalid' := pefExtValid_append base defs _ hvalid hnew
  have hpL' := hpL.append_right hvalid hvalid'; have hpR' := hpR.append_right hvalid hvalid'
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hdep_ed := res_eq_dif_depLevel_le τ ξ σ hge hvalid hv_ex hpL hpR
  have h_ab_dep : ∀ (s v_p : PForm) (K : Nat) (hs : pformDepLevel (extDepLevel Φ base defs') s ≤ K)
      (hv : pformDepLevel (extDepLevel Φ base defs') v_p ≤ K) (a : Option LDPol),
      pformDepLevel (extDepLevel Φ base defs') (annoBoolPForm s v_p a) ≤ K := by
    intro s v_p K hs hv a; cases a with
    | none => simp [annoBoolPForm, pformDepLevel_neg, hs]
    | some p => cases p with | star => exact hs | pos => simp [annoBoolPForm, pformDepLevel_and, hs, hv]
                              | neg => simp [annoBoolPForm, pformDepLevel_and, pformDepLevel_neg, hs, hv]
  refine ⟨by simp [resPolicy], by simp [resPolicy], ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [resPolicy_setAt Φ base0 hk, List.length_append, hlen]; dsimp [resSetVar, base0]; omega
  · intro k hk; rw [resPolicy_valAt Φ base0 hk, List.length_append, hlen]; dsimp [resValVar, base0]; omega
  · intro k hk; rw [resPolicy_setAt Φ base0 hk]
    have hj : defs.length + (2 + 4 * k) < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + (2 + 4 * k)) hj
    rw [show base + (defs.length + (2 + 4 * k)) = resSetVar base0 k by simp [resSetVar, base0]; omega] at hdep
    rw [hdep, getElem_append_add defs _ (by rw [hlen]; omega),
      (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).1]
    obtain ⟨heq_v, hdif_v, hjk⟩ := hdep_ed k (Nat.le_of_lt hk); obtain ⟨heq_k, hdif_k⟩ := hjk k (Nat.le_refl k) hk
    have hsL : extDepLevel Φ base defs' (P_L.setAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpL'.setVars_dep k hk
    have hvL : extDepLevel Φ base defs' (P_L.valAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpL'.valVars_dep k hk
    have hsR : extDepLevel Φ base defs' (P_R.setAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpR'.setVars_dep k hk
    have hvR : extDepLevel Φ base defs' (P_R.valAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpR'.valVars_dep k hk
    dsimp only [resStepQuad]; split_ifs with hlt
    · have hokL := h_ab_dep (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        (levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk))
        (by rw [pformDepLevel_var]; exact hsL) (by rw [pformDepLevel_var]; exact hvL)
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk)))
      have hokR := h_ab_dep (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
        (levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk))
        (by rw [pformDepLevel_var]; exact hsR) (by rw [pformDepLevel_var]; exact hvR)
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk)))
      have hl1 : pformDepLevel (extDepLevel Φ base defs')
          (instValPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk))).1 ≤
          levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        cases irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk) with
        | none => simp [instValPForm, pformDepLevel_var, hsL]
        | some _ => simp [instValPForm, pformDepLevel_top]
      have hr1 : pformDepLevel (extDepLevel Φ base defs')
          (instValPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
            (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk))).1 ≤
          levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        cases irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk) with
        | none => simp [instValPForm, pformDepLevel_var, hsR]
        | some _ => simp [instValPForm, pformDepLevel_top]
      simp only [pformDepLevel_iteForm, pformDepLevel_or, pformDepLevel_var, Nat.max_le]
      exact ⟨heq_k, ⟨hokL, ⟨hokR, ⟨hsL, hsR⟩, hsR⟩, hsL⟩, ⟨hdif_k, hr1, hl1⟩⟩
    · have hu_m := mem_univVarsAsc_iff.mp (List.getElem_mem hk)
      have hv_lt_u : levelOf Φ.qprefix v + 1 ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        have hne := levelOf_ne_of_exist_univ Φ hv_ex hu_m; omega
      have hv_dep : extDepLevel Φ base defs' v ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        rw [extDepLevel_lt_base Φ base defs' hv_lt_base]; exact hv_lt_u
      simp only [pformDepLevel_iteForm, pformDepLevel_var, Nat.max_le]
      exact ⟨⟨heq_k, hv_dep, hdif_k⟩, hsR, hsL⟩
  · intro k hk; rw [resPolicy_valAt Φ base0 hk]
    have hj : defs.length + (2 + 4 * k + 1) < defs'.length := by
      dsimp only [defs']; rw [List.length_append, hlen]; omega
    have hdep := extDepLevel_ext_eq Φ base defs' hvalid' (defs.length + (2 + 4 * k + 1)) hj
    rw [show base + (defs.length + (2 + 4 * k + 1)) = resValVar base0 k by simp [resValVar, base0]; omega] at hdep
    rw [hdep, getElem_append_add defs _ (by rw [hlen]; omega),
      (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).2.1]
    obtain ⟨heq_v, hdif_v, hjk⟩ := hdep_ed k (Nat.le_of_lt hk); obtain ⟨heq_k, hdif_k⟩ := hjk k (Nat.le_refl k) hk
    have hsL : extDepLevel Φ base defs' (P_L.setAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpL'.setVars_dep k hk
    have hvL : extDepLevel Φ base defs' (P_L.valAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpL'.valVars_dep k hk
    have hsR : extDepLevel Φ base defs' (P_R.setAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpR'.setVars_dep k hk
    have hvR : extDepLevel Φ base defs' (P_R.valAt k) ≤
        levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := hpR'.valVars_dep k hk
    dsimp only [resStepQuad]; split_ifs with hlt
    · have hokL := h_ab_dep (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        (levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk))
        (by rw [pformDepLevel_var]; exact hsL) (by rw [pformDepLevel_var]; exact hvL)
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk)))
      have hokR := h_ab_dep (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
        (levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk))
        (by rw [pformDepLevel_var]; exact hsR) (by rw [pformDepLevel_var]; exact hvR)
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk)))
      have hl2 : pformDepLevel (extDepLevel Φ base defs')
          (instValPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk))).2 ≤
          levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        cases irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk) with
        | none => simp [instValPForm, pformDepLevel_var, hvL]
        | some q =>
            have hb : pformDepLevel (extDepLevel Φ base defs') (boolPForm (q == .pos)) = 0 := by
              cases (q == .pos) <;> simp [boolPForm, pformDepLevel_top, pformDepLevel_bot]
            simp [instValPForm, pformDepLevel_iteForm, pformDepLevel_var, hb]; exact ⟨hsL, hvL⟩
      have hr2 : pformDepLevel (extDepLevel Φ base defs')
          (instValPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
            (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk))).2 ≤
          levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        cases irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk) with
        | none => simp [instValPForm, pformDepLevel_var, hvR]
        | some q =>
            have hb : pformDepLevel (extDepLevel Φ base defs') (boolPForm (q == .pos)) = 0 := by
              cases (q == .pos) <;> simp [boolPForm, pformDepLevel_top, pformDepLevel_bot]
            simp [instValPForm, pformDepLevel_iteForm, pformDepLevel_var, hb]; exact ⟨hsR, hvR⟩
      simp only [pformDepLevel_iteForm, pformDepLevel_var, Nat.max_le]
      exact ⟨heq_k, ⟨hokL, ⟨hokR, ⟨hsL, hvL, hvR⟩, hvR⟩, hvL⟩, ⟨hdif_k, hr2, hl2⟩⟩
    · have hu_m := mem_univVarsAsc_iff.mp (List.getElem_mem hk)
      have hv_lt_u : levelOf Φ.qprefix v + 1 ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        have hne := levelOf_ne_of_exist_univ Φ hv_ex hu_m; omega
      have hv_dep : extDepLevel Φ base defs' v ≤ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) := by
        rw [extDepLevel_lt_base Φ base defs' hv_lt_base]; exact hv_lt_u
      simp only [pformDepLevel_iteForm, pformDepLevel_var, Nat.max_le]; exact ⟨⟨heq_k, hv_dep, hdif_k⟩, hvR, hvL⟩

/-! ### Section 1B: Generic Combinators & Resolution Policy Invariants (`Lemmas 5.1–5.7`) -/

/-- Variable index bound for `PForm.bot`. -/
theorem maxVarSucc_bot : PForm.bot.maxVarSucc = 0 := rfl

/-- Linear constant bounded by `C * (schemaMaxTree * M)` when `1 ≤ M`. -/
theorem cs24_const_le_sch (C : Nat) {M : Nat} (hM : 1 ≤ M) :
    C ≤ C * (schemaMaxTree * M) := by
  have hpos : 1 ≤ schemaMaxTree * M := Nat.mul_pos sch_pos hM
  calc C = C * 1 := (Nat.mul_one C).symm
    _ ≤ C * (schemaMaxTree * M) := Nat.mul_le_mul_left C hpos

/-- Combine a single scaled proof cost with a new schema step under `M' ≤ M`. -/
theorem cs24_cost_le1 {c1 A E M M' : Nat} (h1 : c1 ≤ A * (schemaMaxTree * M)) (hM : M' ≤ M) :
    c1 + E * (schemaMaxTree * M') ≤ (A + E) * (schemaMaxTree * M) := by
  have hE := sch_k_le E E M' M (Nat.le_refl _) hM
  calc c1 + E * (schemaMaxTree * M') ≤ A * (schemaMaxTree * M) + E * (schemaMaxTree * M) := Nat.add_le_add h1 hE
    _ = (A + E) * (schemaMaxTree * M) := (Nat.add_mul A E _).symm

/-- Combine two scaled proof costs with a new schema step under `M' ≤ M`. -/
theorem cs24_cost_le2 {c1 c2 A B E M M' : Nat} (h1 : c1 ≤ A * (schemaMaxTree * M))
    (h2 : c2 ≤ B * (schemaMaxTree * M)) (hM : M' ≤ M) :
    c1 + c2 + E * (schemaMaxTree * M') ≤ (A + B + E) * (schemaMaxTree * M) := by
  have hE := sch_k_le E E M' M (Nat.le_refl _) hM
  calc c1 + c2 + E * (schemaMaxTree * M')
      ≤ A * (schemaMaxTree * M) + B * (schemaMaxTree * M) + E * (schemaMaxTree * M) := by omega
    _ = (A + B + E) * (schemaMaxTree * M) := by ring

/-- Shift an extra `schemaMaxTree * M'` step into the `A` linear budget. -/
theorem cs24_add_const_sch {c A E M M' : Nat} (hM : M' ≤ M) :
    c + A * (schemaMaxTree * M) + E * (schemaMaxTree * M') ≤ c + (A + E) * (schemaMaxTree * M) := by
  have hE := sch_k_le E E M' M (Nat.le_refl _) hM
  calc c + A * (schemaMaxTree * M) + E * (schemaMaxTree * M')
      ≤ c + A * (schemaMaxTree * M) + E * (schemaMaxTree * M) := by omega
    _ = c + (A + E) * (schemaMaxTree * M) := by rw [Nat.add_assoc, Nat.add_mul]

private theorem qef_assume_and {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.imp B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail ((H.and A).imp B)
      (c + 16 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 10))) := by
  let K := H.and A; let M := H.formSize + A.formSize + B.formSize + 10
  have hmK : K.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH, hmA⟩
  have hsK : K.formSize = H.formSize + A.formSize + 5 := formSize_and H A
  have hmAB : (A.imp B).maxVarSucc ≤ base + defs.length := by simp [PForm.maxVarSucc, hmA, hmB]
  have hsAB : (A.imp B).formSize = A.formSize + B.formSize + 1 := by simp [PForm.formSize]; omega
  have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hH := qef_and_left_under href hmK hmH hmA; have hA := qef_and_right_under href hmK hmH hmA
  have hB := qef_mp_under (qef_imp_trans hH h hmK hmH hmAB) hA hmK hmA hmB
  refine hB.mono (fun _ hx => hx) ?_
  have h1 : schemaMaxTree * (K.formSize + 1) ≤ 1 * (schemaMaxTree * M) := by
    simpa [Nat.one_mul] using sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by omega)
  have h2 := sch_k_le 4 4 (max K.formSize (H.formSize + A.formSize + 6) + 1) M (Nat.le_refl _) (by omega)
  have h3 := sch_k_le 3 3 (max K.formSize (max H.formSize (A.imp B).formSize) + 1) M (Nat.le_refl _) (by omega)
  have h4 := sch_k_le 3 3 (max K.formSize (max A.formSize B.formSize) + 1) M (Nat.le_refl _) (by omega)
  dsimp only [M] at h1 h2 h3 h4; omega

private theorem qef_swap_imp {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.imp B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (A.imp (H.imp B))
      (c + 18 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 10))) := by
  let M := H.formSize + A.formSize + B.formSize + 10
  have hc := qef_and_curry_rev (qef_assume_and h hmH hmA hmB) hmH hmA hmB
  refine hc.mono (fun _ hx => hx) ?_
  have h2 := sch_k_le 2 2 (max H.formSize (max A.formSize B.formSize) + 1) M (Nat.le_refl _) (by omega)
  dsimp only [M] at h2; omega

private theorem qef_and_curry {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail ((H.and A).imp B) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp B))
      (c + 20 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 10))) := by
  let M := H.formSize + A.formSize + B.formSize + 10
  have h2 := qef_swap_imp (qef_and_curry_rev h hmH hmA hmB) hmA hmH hmB
  refine h2.mono (fun _ hx => hx) ?_
  have ha := sch_k_le 2 2 (max H.formSize (max A.formSize B.formSize) + 1) M (Nat.le_refl _) (by omega)
  have hb := sch_k_le 18 18 (A.formSize + H.formSize + B.formSize + 10) M (Nat.le_refl _) (by omega)
  dsimp only [M] at ha hb; omega

private theorem qef_or_elim_under {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B C : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp C)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (B.imp C)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hmC : C.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp ((A.or B).imp C))
      (c1 + c2 + 60 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + C.formSize + 15))) := by
  let M := H.formSize + A.formSize + B.formSize + C.formSize + 15
  have hs1 := qef_swap_imp h1 hmH hmA hmC; have hs2 := qef_swap_imp h2 hmH hmB hmC
  have hmHC : (H.imp C).maxVarSucc ≤ base + defs.length := by simp [PForm.maxVarSucc, hmH, hmC]
  have hsHC : (H.imp C).formSize = H.formSize + C.formSize + 1 := by simp [PForm.formSize]; omega
  have hmAB : (A.or B).maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_or]; exact Nat.max_le.mpr ⟨hmA, hmB⟩
  have hsAB : (A.or B).formSize = A.formSize + B.formSize + 3 := formSize_or A B
  have hfin := qef_swap_imp (qef_or_elim hs1 hs2 hmA hmB hmHC) hmAB hmH hmC
  refine hfin.mono (fun _ hx => hx) ?_
  have k1 := sch_k_le 18 18 (H.formSize + A.formSize + C.formSize + 10) M (Nat.le_refl _) (by omega)
  have k2 := sch_k_le 18 18 (H.formSize + B.formSize + C.formSize + 10) M (Nat.le_refl _) (by omega)
  have k3 := sch_k_le 3 3 (max A.formSize (max B.formSize (H.imp C).formSize) + 1) M (Nat.le_refl _) (by omega)
  have k4 := sch_k_le 18 18 ((A.or B).formSize + H.formSize + C.formSize + 10) M (Nat.le_refl _) (by omega)
  dsimp only [M] at k1 k2 k3 k4; omega

private theorem qef_or_elim_not_left {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.or B)) c1) (h2 : QEFDerives Φ base defs avail (H.imp A.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B)
      (c1 + c2 + 3 * (schemaMaxTree * (max H.formSize (max A.neg.formSize B.formSize) + 1))) :=
  qef_mp_under h1 h2 hmH (by rw [maxVarSucc_neg]; exact hmA) hmB

private theorem qef_not_and_right {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.and B).neg) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp A) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp B.neg)
      (c1 + c2 + 60 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 16))) := by
  let K := H.and B; let M := H.formSize + A.formSize + B.formSize + 16; let S := schemaMaxTree * M
  have hS : S = schemaMaxTree * M := rfl
  have hmK : K.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH, hmB⟩
  have hsK : K.formSize = H.formSize + B.formSize + 5 := formSize_and H B
  have hmAB : (A.and B).maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmA, hmB⟩
  have hsAB : (A.and B).formSize = A.formSize + B.formSize + 5 := formSize_and A B
  have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have href' : QEFDerives Φ base defs avail (K.imp K) (1 * S) := by
    refine href.mono (fun _ hx => hx) ?_
    have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
    rw [← hS] at h; simpa [Nat.one_mul] using h
  have hH : QEFDerives Φ base defs avail (K.imp H) (5 * S) := by
    refine (qef_and_left_under href' hmK hmH hmB).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 4 4 (max K.formSize (H.formSize + B.formSize + 6) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; omega)
    rw [← hS] at hE; omega
  have hB : QEFDerives Φ base defs avail (K.imp B) (5 * S) := by
    refine (qef_and_right_under href' hmK hmH hmB).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 4 4 (max K.formSize (H.formSize + B.formSize + 6) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; omega)
    rw [← hS] at hE; omega
  have hA : QEFDerives Φ base defs avail (K.imp A) (c2 + 8 * S) := by
    refine (qef_imp_trans hH h2 hmK hmH hmA).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 3 3 (max K.formSize (max H.formSize A.formSize) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; omega)
    rw [← hS] at hE; omega
  have hAB : QEFDerives Φ base defs avail (K.imp (A.and B)) (c2 + 16 * S) := by
    refine (qef_and_intro_under hA hB hmK hmA hmB).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 3 3 (max K.formSize (max A.formSize B.formSize) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; omega)
    rw [← hS] at hE; omega
  have hnAB : QEFDerives Φ base defs avail (K.imp (A.and B).neg) (c1 + 8 * S) := by
    refine (qef_imp_trans hH h1 hmK hmH (by rw [maxVarSucc_neg]; exact hmAB)).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 3 3 (max K.formSize (max H.formSize (A.and B).neg.formSize) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; rw [formSize_neg]; omega)
    rw [← hS] at hE; omega
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hbot : QEFDerives Φ base defs avail (K.imp PForm.bot) (c1 + c2 + 40 * S) := by
    refine (qef_ex_falso_under hAB hnAB hmK hmAB hm_bot).mono (fun _ hx => hx) ?_
    have hE := sch_k_le 16 16 (max K.formSize ((A.and B).formSize + PForm.bot.formSize + 6) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
    rw [← hS] at hE; omega
  refine (qef_and_curry hbot hmH hmB hm_bot).mono (fun _ hx => hx) ?_
  have k7 := sch_k_le 20 20 (H.formSize + B.formSize + PForm.bot.formSize + 10) M
    (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
  rw [← hS] at k7; dsimp only [S, M] at *; omega

/-- Derive `eq_0` and `¬dif_0` from `resPolicyDefs` under any context `H`. -/
theorem qef_resEqDif_0 {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    QEFDerives Φ base defs' avail (H.imp (PForm.var (resEqVar base0 0))) (14 * (schemaMaxTree * (H.formSize + 20))) ∧
    QEFDerives Φ base defs' avail (H.imp (PForm.var (resDifVar base0 0)).neg)
      (12 * (schemaMaxTree * (H.formSize + 20))) := by
  intro base0 defs'
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hdef0 := qef_of_extDef (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    hvalid' defs.length (by dsimp only [defs']; rw [List.length_append, hlen]; omega)
  have hget0 : defs'[defs.length]'(by dsimp only [defs']; rw [List.length_append, hlen]; omega) = PForm.top := by
    have hsub := getElem_append_add defs (resPolicyDefs Φ P_L P_R v τ ξ σ base0) (k := 0) (by rw [hlen]; omega)
    rw [resPolicyDefs_getElem_0] at hsub; simpa [defs'] using hsub
  rw [show base + defs.length = resEqVar base0 0 by simp [resEqVar, base0], hget0] at hdef0
  have htop := qef_top (Φ := Φ) (base := base) (defs := defs') (avail := avail)
  have hm0 : (PForm.var (resEqVar base0 0)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp [resEqVar, base0, PForm.maxVarSucc]
  have hmt : PForm.top.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_top]; exact Nat.zero_le _
  have hm_iff0 : ((PForm.var (resEqVar base0 0)).iff PForm.top).maxVarSucc ≤ base + defs'.length := by
    rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm0, hmt⟩
  have hres0 := qef_mp_under (qef_iff_mpr_under (qef_imp_const hdef0 hmH' hm_iff0) hmH' hm0 hmt)
    (qef_imp_const htop hmH' hmt) hmH' hmt hm0
  have hdef1 := qef_of_extDef (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    hvalid' (defs.length + 1) (by dsimp only [defs']; rw [List.length_append, hlen]; omega)
  have hget1 : defs'[defs.length + 1]'(by dsimp only [defs']; rw [List.length_append, hlen]; omega) = PForm.bot := by
    dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; omega)]
    exact resPolicyDefs_getElem_1 Φ P_L P_R v τ ξ σ base0
  rw [show base + (defs.length + 1) = resDifVar base0 0 by simp [resDifVar, base0]; omega, hget1] at hdef1
  have hm1 : (PForm.var (resDifVar base0 0)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp [resDifVar, base0, PForm.maxVarSucc]; omega
  have hmb : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hm_iff1 : ((PForm.var (resDifVar base0 0)).iff PForm.bot).maxVarSucc ≤ base + defs'.length := by
    rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm1, hmb⟩
  have hres1 := qef_iff_mp_under (qef_imp_const hdef1 hmH' hm_iff1) hmH' hm1 hmb
  have hbot_sz : PForm.bot.formSize = 1 := rfl; have htop_sz : PForm.top.formSize = 3 := rfl
  have hv_sz : ∀ idx, (PForm.var idx).formSize = 1 := fun _ => rfl
  have hsch16 : 16 ≤ schemaMaxTree := by decide
  constructor
  · refine hres0.mono (fun _ hx => hx) ?_
    have hiff_sz : ((PForm.var (resEqVar base0 0)).iff PForm.top).formSize = 15 := by
      simp [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.formSize]
    have ha := sch_k_le 2 2 (max H.formSize ((PForm.var (resEqVar base0 0)).iff PForm.top).formSize + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [hiff_sz]; omega)
    have hb := sch_k_le 2 2 (max H.formSize PForm.top.formSize + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [htop_sz]; omega)
    have hc := sch_k_le 5 5
      (max H.formSize (2 * (PForm.var (resEqVar base0 0)).formSize + 2 * PForm.top.formSize + 8) + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [hv_sz, htop_sz]; omega)
    have hd := sch_k_le 3 3 (max H.formSize (max PForm.top.formSize (PForm.var (resEqVar base0 0)).formSize) + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [hv_sz, htop_sz]; omega)
    have h15 : 15 ≤ 1 * (schemaMaxTree * (H.formSize + 20)) := by
      have : 15 ≤ schemaMaxTree * 1 := by omega
      exact Nat.le_trans this (by simpa using sch_mul_le (a := 1) (b := H.formSize + 20) (by omega))
    have hs1 : schemaMaxTree ≤ 1 * (schemaMaxTree * (H.formSize + 20)) := by
      simpa using sch_k_le 1 1 1 (H.formSize + 20) (Nat.le_refl _) (by omega)
    simp only [hiff_sz, hv_sz, htop_sz] at ha hb hc hd ⊢; omega
  · refine hres1.mono (fun _ hx => hx) ?_
    have hiff_sz : ((PForm.var (resDifVar base0 0)).iff PForm.bot).formSize = 11 := by
      simp [PForm.iff, PForm.and, PForm.neg, PForm.formSize]
    have ha := sch_k_le 2 2 (max H.formSize ((PForm.var (resDifVar base0 0)).iff PForm.bot).formSize + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [hiff_sz]; omega)
    have hc := sch_k_le 5 5
      (max H.formSize (2 * (PForm.var (resDifVar base0 0)).formSize + 2 * PForm.bot.formSize + 8) + 1)
      (H.formSize + 20) (Nat.le_refl _) (by rw [hv_sz, hbot_sz]; omega)
    have h11 : 11 ≤ 1 * (schemaMaxTree * (H.formSize + 20)) := by
      have : 11 ≤ schemaMaxTree * 1 := by omega
      exact Nat.le_trans this (by simpa using sch_mul_le (a := 1) (b := H.formSize + 20) (by omega))
    simp only [hiff_sz, hv_sz, hbot_sz] at ha hc ⊢; omega

/-- Extract the four extension equivalences for coordinate `k` of `resPolicyDefs`. -/
theorem qef_resQuad_iff {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let q := resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resSetVar base0 k)).iff q.1))
      (3 * (schemaMaxTree * (H.formSize + 300))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resValVar base0 k)).iff q.2.1))
      (3 * (schemaMaxTree * (H.formSize + 300))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 (k + 1))).iff q.2.2.1))
      (3 * (schemaMaxTree * (H.formSize + 300))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 (k + 1))).iff q.2.2.2))
      (3 * (schemaMaxTree * (H.formSize + 300))) := by
  intro base0 defs' q
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hquad := resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk
  have hqsz := resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)
  have hmk : ∀ (off : Nat) (hoff : off < 2 + 4 * (univVarsAsc Φ).length) (varIdx : Nat)
      (hvar : base + (defs.length + off) = varIdx) (rhs : PForm)
      (hrhs_eq : GetElem.getElem (resPolicyDefs Φ P_L P_R v τ ξ σ base0) off (by rw [hlen]; exact hoff) = rhs)
      (hrhs_sz : rhs.formSize ≤ 140),
      QEFDerives Φ base defs' avail (H.imp ((PForm.var varIdx).iff rhs))
        (3 * (schemaMaxTree * (H.formSize + 300))) := by
    intro off hoff varIdx hvar rhs hrhs_eq hrhs_sz
    have hj : defs.length + off < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
    have hdef := qef_of_extDef (Φ := Φ) (base := base) (defs := defs') (avail := avail) hvalid' (defs.length + off) hj
    have hget : defs'[defs.length + off]'hj = rhs := by
      dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; exact hoff)]; exact hrhs_eq
    rw [hvar, hget] at hdef
    have hm_rhs : rhs.maxVarSucc ≤ base + defs'.length := by
      have hm_d := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + off) hj; rw [hget] at hm_d; omega
    have hm_var : (PForm.var varIdx).maxVarSucc ≤ base + defs'.length := by simp [PForm.maxVarSucc]; omega
    have hm_iff : ((PForm.var varIdx).iff rhs).maxVarSucc ≤ base + defs'.length := by
      rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm_var, hm_rhs⟩
    refine (qef_imp_const hdef hmH' hm_iff).mono (fun _ hx => hx) ?_
    have hiff_sz : ((PForm.var varIdx).iff rhs).formSize = 2 + 2 * rhs.formSize + 7 := by
      rw [formSize_iff]; simp [PForm.formSize]
    have ha := sch_k_le 2 2 (max H.formSize ((PForm.var varIdx).iff rhs).formSize + 1)
      (H.formSize + 300) (Nat.le_refl _) (by rw [hiff_sz]; omega)
    have h289 : 2 * rhs.formSize + 9 ≤ 1 * (schemaMaxTree * (H.formSize + 300)) := by
      have hsch : 16 ≤ schemaMaxTree := by decide
      have : 2 * rhs.formSize + 9 ≤ 289 * 1 := by omega
      have hmul : schemaMaxTree * 1 ≤ schemaMaxTree * (H.formSize + 300) := sch_mul_le (by omega)
      nlinarith
    omega
  refine ⟨hmk (2 + 4 * k) (by omega) (resSetVar base0 k) (by simp [resSetVar, base0]; omega) q.1 hquad.1 hqsz.1,
    hmk (2 + 4 * k + 1) (by omega) (resValVar base0 k) (by simp [resValVar, base0]; omega) q.2.1 hquad.2.1 hqsz.2.1,
    hmk (2 + 4 * k + 2) (by omega) (resEqVar base0 (k + 1)) (by simp [resEqVar, base0]; omega)
      q.2.2.1 hquad.2.2.1 hqsz.2.2.1,
    hmk (2 + 4 * k + 3) (by omega) (resDifVar base0 (k + 1)) (by simp [resDifVar, base0]; omega)
      q.2.2.2 hquad.2.2.2 hqsz.2.2.2⟩

/-- Fresh variable index `resEqVar base0 k` lies strictly below `base0 + 2 + 4 * m`. -/
theorem cs24_resEqVar_lt {base0 m k : Nat} (hk : k ≤ m) : resEqVar base0 k < base0 + 2 + 4 * m := by
  dsimp only [resEqVar]; split_ifs <;> omega

/-- Fresh variable index `resDifVar base0 k` lies strictly below `base0 + 2 + 4 * m`. -/
theorem cs24_resDifVar_lt {base0 m k : Nat} (hk : k ≤ m) : resDifVar base0 k < base0 + 2 + 4 * m := by
  dsimp only [resDifVar]; split_ifs <;> omega

/-- When `¬(u_k < v)`, `eq_{k+1} ↔ eq_k` and `dif_{k+1} ↔ dif_k`. -/
theorem qef_res_gt_eq_dif_step {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hnlt : ¬(levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v)) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 (k + 1))).iff (PForm.var (resEqVar base0 k))))
      (3 * (schemaMaxTree * (H.formSize + 300))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 (k + 1))).iff (PForm.var (resDifVar base0 k))))
      (3 * (schemaMaxTree * (H.formSize + 300))) := by
  intro base0 defs'; have hq := qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk
  have heq : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)).2.2.1 =
      PForm.var (resEqVar base0 k) := by simp [resStepQuad, hnlt]
  have hdif : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)).2.2.2 =
      PForm.var (resDifVar base0 k) := by simp [resStepQuad, hnlt]
  exact ⟨heq ▸ hq.2.2.1, hdif ▸ hq.2.2.2⟩

/-- One-step backward monotonicity `eq_{k+1} → eq_k` (`CS24` Lemma 5.1 step). -/
theorem qef_res_eq_succ_imp_prev {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 300
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 (k + 1))).imp (PForm.var (resEqVar base0 k))))
      (150 * (schemaMaxTree * M)) := by
  intro base0 defs' M
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hmeq0 : (PForm.var (resEqVar base0 k)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := k) (by omega)
    dsimp only [base0] at hlt ⊢; omega
  have hmeq1 : (PForm.var (resEqVar base0 (k + 1))).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := k + 1) (by omega)
    dsimp only [base0] at hlt ⊢; omega
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  by_cases hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v
  · have hq := (qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk).2.2.1
    set eqK := PForm.var (resEqVar base0 k)
    set eqK1 := PForm.var (resEqVar base0 (k + 1))
    set itQ := (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)).2.2.1
    have hs_it : itQ.formSize ≤ 140 :=
      (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k _).2.2.1
    have hm_it : itQ.maxVarSucc ≤ base + defs'.length := by
      have hj : defs.length + (2 + 4 * k + 2) < defs'.length := by
        dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hm_d := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 2)) hj
      have hg : defs'[defs.length + (2 + 4 * k + 2)]'hj = itQ := by
        dsimp only [defs', itQ]
        rw [getElem_append_add defs _ (by rw [hlen]; omega)]
        exact (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).2.2.1
      rw [hg] at hm_d
      omega
    have hq' : QEFDerives Φ base defs' avail (H.imp (eqK1.iff itQ)) (3 * (schemaMaxTree * M)) := hq
    have hmp := (qef_iff_mp_under hq' hmH' hmeq1 hm_it).mono (fun _ hx => hx)
      (cs24_cost_le1 (Nat.le_refl _) (by simp [eqK1, PForm.formSize]; omega))
    let K := H.and eqK1
    have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hmeq1⟩
    have hsK : K.formSize = H.formSize + 6 := by rw [formSize_and]; simp [eqK1, PForm.formSize]
    have href : QEFDerives Φ base defs' avail (K.imp K) (1 * (schemaMaxTree * M)) := by
      refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK).mono (fun _ hx => hx) ?_
      have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
      simpa [Nat.one_mul] using h
    have hKH := (qef_and_left_under href hmK hmH' hmeq1).mono (fun _ hx => hx)
      (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M]; simp [eqK1, PForm.formSize, hsK]))
    have hKe1 := (qef_and_right_under href hmK hmH' hmeq1).mono (fun _ hx => hx)
      (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M]; simp [eqK1, PForm.formSize, hsK]))
    have hKe1_it := (qef_imp_trans hKH hmp hmK hmH' (by simp [PForm.maxVarSucc, hmeq1, hm_it])).mono
      (fun _ hx => hx) (cs24_cost_le2 (Nat.le_refl _) (Nat.le_refl _) (by
        dsimp only [M]; simp [PForm.formSize, eqK1]; omega))
    have hKit := (qef_mp_under hKe1_it hKe1 hmK hmeq1 hm_it).mono (fun _ hx => hx) (cs24_cost_le2
      (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [M]; simp [eqK1, PForm.formSize]; omega))
    have hb_pos : QEFDerives Φ base defs' avail (K.imp (eqK.imp eqK)) (3 * (schemaMaxTree * M)) :=
      (qef_imp_const (qef_imp_refl eqK hmeq0) hmK (by simp [PForm.maxVarSucc, hmeq0])).mono
        (fun _ hx => hx) (by
          have h1 : schemaMaxTree * (eqK.formSize + 1) ≤ 1 * (schemaMaxTree * M) := by
            have h := sch_k_le 1 1 (eqK.formSize + 1) M (Nat.le_refl _) (by
              dsimp only [M]; simp [eqK, PForm.formSize])
            simpa [Nat.one_mul] using h
          have h2 := sch_k_le 2 2 (max K.formSize (eqK.imp eqK).formSize + 1) M (Nat.le_refl _) (by
            dsimp only [M]; simp [PForm.formSize, eqK]; omega)
          have hadd := Nat.add_le_add h1 h2
          omega)
    let K2 := K.and eqK.neg
    have hm_n0 : eqK.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hmeq0
    have hmK2 : K2.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hm_n0⟩
    have hsK2 : K2.formSize = H.formSize + 14 := by
      rw [formSize_and, formSize_neg]; simp [eqK, PForm.formSize]; omega
    have href2 : QEFDerives Φ base defs' avail (K2.imp K2) (1 * (schemaMaxTree * M)) := by
      refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2 hmK2).mono
        (fun _ hx => hx) ?_
      have h := sch_k_le 1 1 (K2.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
      simpa [Nat.one_mul] using h
    have hK2K := (qef_and_left_under href2 hmK2 hmK hm_n0).mono (fun _ hx => hx) (cs24_cost_le1 (Nat.le_refl _) (by
      dsimp only [M]; simp [eqK, PForm.formSize, hsK, hsK2]))
    have hK2n0 := (qef_and_right_under href2 hmK2 hmK hm_n0).mono (fun _ hx => hx) (cs24_cost_le1 (Nat.le_refl _) (by
      dsimp only [M]; simp [eqK, PForm.formSize, hsK, hsK2]))
    have hK2it := (qef_imp_trans hK2K hKit hmK2 hmK hm_it).mono (fun _ hx => hx) (cs24_cost_le2
      (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [M]; simp only [hsK, hsK2]; omega))
    let rhsAnd := (annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk)))).and
      (annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk))))
    have hit_eq : itQ = PForm.iteForm eqK rhsAnd PForm.bot := by
      dsimp only [itQ, resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [hit_eq] at hK2it
    have hm_and : rhsAnd.maxVarSucc ≤ base + defs'.length := by
      rw [hit_eq, maxVarSucc_iteForm, Nat.max_le, Nat.max_le] at hm_it
      exact hm_it.2.1
    have hs_and : rhsAnd.formSize ≤ 140 := by
      rw [hit_eq] at hs_it; simp only [PForm.iteForm, PForm.and, PForm.neg, PForm.formSize] at hs_it; omega
    have hK2bot : QEFDerives Φ base defs' avail (K2.imp PForm.bot) (50 * (schemaMaxTree * M)) := by
      refine (qef_ite_mp_false hK2it hK2n0 hmK2 hmeq0 hm_and hm_bot).mono (fun _ hx => hx) ?_
      have hite := sch_k_le 12 12 (max K2.formSize (2 * eqK.formSize + rhsAnd.formSize + PForm.bot.formSize + 15) + 1) M
        (Nat.le_refl _) (by dsimp only [M]; simp [eqK, PForm.formSize]; omega)
      dsimp only [M] at hite ⊢; omega
    have hK2eq : QEFDerives Φ base defs' avail (K2.imp eqK) (54 * (schemaMaxTree * M)) := by
      refine (qef_imp_trans hK2bot (qef_bot_imp eqK hmeq0) hmK2 hm_bot hmeq0).mono (fun _ hx => hx) ?_
      have h1 : schemaMaxTree * (eqK.formSize + 1) ≤ 1 * (schemaMaxTree * M) := by
        simpa [Nat.one_mul] using sch_k_le 1 1 (eqK.formSize + 1) M (Nat.le_refl _) (by
          dsimp only [M]; simp [eqK, PForm.formSize])
      have h2 := sch_k_le 3 3 (max K2.formSize (max PForm.bot.formSize eqK.formSize) + 1) M (Nat.le_refl _) (by
        dsimp only [M]; simp [PForm.formSize, eqK]; omega)
      dsimp only [M] at h1 h2 ⊢; omega
    have hb_neg := (qef_and_curry hK2eq hmK hm_n0 hmeq0).mono (fun _ hx => hx) (cs24_cost_le1
      (Nat.le_refl _) (by dsimp only [M]; rw [formSize_neg]; simp [eqK, PForm.formSize]; omega))
    have hKeq := (qef_case_split_under hb_pos hb_neg hmK hmeq0 hmeq0).mono (fun _ hx => hx)
      (cs24_cost_le2 (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [M]; simp [eqK, PForm.formSize]; omega))
    have hfin := (qef_and_curry hKeq hmH' hmeq1 hmeq0).mono (fun _ hx => hx)
      (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M]; simp [eqK, eqK1, PForm.formSize]))
    exact hfin.mono (fun _ hx => hx) (sch_k_le _ _ _ _ (by omega) (Nat.le_refl _))
  · have hstep := (qef_res_gt_eq_dif_step (avail := avail) τ ξ σ H hmH hvalid' hk hlt).1
    have hmp := (qef_iff_mp_under hstep hmH' hmeq1 hmeq0).mono (fun _ hx => hx) (cs24_cost_le1
      (Nat.le_refl _) (by simp [PForm.formSize]))
    exact hmp.mono (fun _ hx => hx) (sch_k_le _ _ _ _ (by omega) (Nat.le_refl _))

/-- Backward monotonicity `eq_j → eq_k` (`CS24` Lemma 5.1) for `k ≤ j ≤ m`. -/
theorem qef_res_eq_j_imp_k {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k j : Nat} (hkj : k ≤ j) (hj : j ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 300
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 j)).imp (PForm.var (resEqVar base0 k))))
      ((j - k + 1) * (190 * (schemaMaxTree * M))) := by
  intro base0 defs' M
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hm_eq : ∀ s ≤ (univVarsAsc Φ).length, (PForm.var (resEqVar base0 s)).maxVarSucc ≤ base + defs'.length := by
    intro s hs; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := s) hs
    dsimp only [base0] at hlt ⊢; omega
  have hgen : ∀ (d : Nat), k + d ≤ (univVarsAsc Φ).length →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 (k + d))).imp (PForm.var (resEqVar base0 k))))
        ((d + 1) * (190 * (schemaMaxTree * M))) := by
    intro d hd; induction d with
    | zero =>
        have hmk := hm_eq k (by omega)
        have hcon := qef_imp_const (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail)
          (PForm.var (resEqVar base0 k)) hmk) hmH' (by simp only [PForm.maxVarSucc] at hmk ⊢; omega)
        refine hcon.mono (fun _ hx => hx) ?_
        have h1 : schemaMaxTree * ((PForm.var (resEqVar base0 k)).formSize + 1) ≤ 1 * (schemaMaxTree * M) := by
          simpa [Nat.one_mul] using sch_k_le 1 1 ((PForm.var (resEqVar base0 k)).formSize + 1) M (Nat.le_refl _) (by
            dsimp only [M]; simp [PForm.formSize])
        have h2 := sch_k_le 2 2
          (max H.formSize ((PForm.var (resEqVar base0 k)).imp (PForm.var (resEqVar base0 k))).formSize + 1)
          M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize])
        dsimp only [M] at h1 h2 ⊢; omega
    | succ d ih =>
        have hkd : k + d < (univVarsAsc Φ).length := by omega
        have htr := qef_imp_trans_under (qef_res_eq_succ_imp_prev (avail := avail) τ ξ σ H hmH hvalid' hkd)
          (ih (by omega)) hmH' (hm_eq _ (by omega)) (hm_eq _ (by omega)) (hm_eq k (by omega))
        refine htr.mono (fun _ hx => hx) ?_
        have h36 := sch_k_le 36 36
          (H.formSize + (PForm.var (resEqVar base0 (k + d + 1))).formSize +
            (PForm.var (resEqVar base0 (k + d))).formSize + (PForm.var (resEqVar base0 k)).formSize + 15)
          M (Nat.le_refl _) (by dsimp only [M]; simp only [PForm.formSize]; omega)
        have hS : (d + 1 + 1) * (190 * (schemaMaxTree * M)) =
            (d + 1) * (190 * (schemaMaxTree * M)) + 190 * (schemaMaxTree * M) := by rw [Nat.add_mul, Nat.one_mul]
        simp only [PForm.formSize] at h36 ⊢; dsimp only [M] at h36 hS ⊢; omega
  simpa [show k + (j - k) = j by omega] using hgen (j - k) (by omega)

/-- Mutual exclusivity `eq_k → ¬dif_k` (`CS24` Lemma 5.2) for all `k ≤ m`. -/
theorem qef_res_eq_imp_not_dif {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 350
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 k)).imp (PForm.var (resDifVar base0 k)).neg))
      ((k + 1) * (250 * (schemaMaxTree * M))) := by
  intro base0 defs' M
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hm_eq : ∀ s ≤ (univVarsAsc Φ).length, (PForm.var (resEqVar base0 s)).maxVarSucc ≤ base + defs'.length := by
    intro s hs; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := s) hs
    dsimp only [base0] at hlt ⊢; omega
  have hm_dif : ∀ s ≤ (univVarsAsc Φ).length, (PForm.var (resDifVar base0 s)).maxVarSucc ≤ base + defs'.length := by
    intro s hs; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resDifVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := s) hs
    dsimp only [base0] at hlt ⊢; omega
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  induction k with
  | zero =>
      have hm0 := hm_eq 0 (Nat.zero_le _)
      have hmd0 : (PForm.var (resDifVar base0 0)).neg.maxVarSucc ≤ base + defs'.length := by
        rw [maxVarSucc_neg]; exact hm_dif 0 (Nat.zero_le _)
      let K := H.and (PForm.var (resEqVar base0 0))
      have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hm0⟩
      have hK_dif := (qef_resEqDif_0 (avail := avail) τ ξ σ K (by
          dsimp only [defs'] at hmK; rw [List.length_append, hlen] at hmK; omega) hvalid').2
      refine (qef_and_curry hK_dif hmH' hm0 hmd0).mono (fun _ hx => hx) ?_
      have hsK : K.formSize = H.formSize + 6 := by rw [formSize_and]; simp [PForm.formSize]
      have h12 := sch_k_le 12 12 (K.formSize + 20) M (Nat.le_refl _) (by dsimp only [M]; omega)
      have h20 := sch_k_le 20 20 (H.formSize + (PForm.var (resEqVar base0 0)).formSize +
        (PForm.var (resDifVar base0 0)).neg.formSize + 10) M (Nat.le_refl _) (by
          dsimp only [M]; rw [formSize_neg]; simp [PForm.formSize])
      rw [← hS] at h12 h20; dsimp only [base0] at h12 h20 ⊢; rw [Nat.zero_add, Nat.one_mul, ← hS]; omega
  | succ k ih =>
      have hk_lt : k < (univVarsAsc Φ).length := by omega
      let eqK := PForm.var (resEqVar base0 k); let difK := PForm.var (resDifVar base0 k)
      let eqK1 := PForm.var (resEqVar base0 (k + 1)); let difK1 := PForm.var (resDifVar base0 (k + 1))
      have hme0 := hm_eq k (by omega); have hme1 := hm_eq (k + 1) hk
      have hmd0 := hm_dif k (by omega); have hmd1 := hm_dif (k + 1) hk
      have hme0n : eqK.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hme0
      have hmd0n : difK.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hmd0
      have hmd1n : difK1.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hmd1
      let K := H.and eqK1; let K2 := K.and difK1
      have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hme1⟩
      have hsK : K.formSize = H.formSize + 6 := by rw [formSize_and]; simp [eqK1, PForm.formSize]
      have hmK2 : K2.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hmd1⟩
      have hsK2 : K2.formSize = H.formSize + 12 := by rw [formSize_and]; simp [difK1, PForm.formSize]; omega
      have href2 : QEFDerives Φ base defs' avail (K2.imp K2) (1 * S) := by
        refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2 hmK2).mono (fun _ h => h) ?_
        have h := sch_k_le 1 1 (K2.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
        rw [← hS] at h; simpa [Nat.one_mul] using h
      have hK2K : QEFDerives Φ base defs' avail (K2.imp K) (5 * S) := by
        refine (qef_and_left_under href2 hmK2 hmK hmd1).mono (fun _ h => h) ?_
        have h := sch_k_le 4 4 (max K2.formSize (K.formSize + difK1.formSize + 6) + 1) M (Nat.le_refl _)
          (by dsimp only [M, difK1]; simp [PForm.formSize]; omega)
        rw [← hS] at h; omega
      have hK2d1 : QEFDerives Φ base defs' avail (K2.imp difK1) (5 * S) := by
        refine (qef_and_right_under href2 hmK2 hmK hmd1).mono (fun _ h => h) ?_
        have h := sch_k_le 4 4 (max K2.formSize (K.formSize + difK1.formSize + 6) + 1) M (Nat.le_refl _)
          (by dsimp only [M, difK1]; simp [PForm.formSize]; omega)
        rw [← hS] at h; omega
      have hK2H : QEFDerives Φ base defs' avail (K2.imp H) (10 * S) := by
        refine (qef_and_left_under hK2K hmK2 hmH' hme1).mono (fun _ h => h) ?_
        have h := sch_k_le 4 4 (max K2.formSize (H.formSize + eqK1.formSize + 6) + 1) M (Nat.le_refl _)
          (by dsimp only [M, eqK1]; simp [PForm.formSize]; omega)
        rw [← hS] at h; omega
      have hK2e1 : QEFDerives Φ base defs' avail (K2.imp eqK1) (10 * S) := by
        refine (qef_and_right_under hK2K hmK2 hmH' hme1).mono (fun _ h => h) ?_
        have h := sch_k_le 4 4 (max K2.formSize (H.formSize + eqK1.formSize + 6) + 1) M (Nat.le_refl _)
          (by dsimp only [M, eqK1]; simp [PForm.formSize]; omega)
        rw [← hS] at h; omega
      by_cases hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk_lt) < levelOf Φ.qprefix v
      · have hq := qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk_lt
        let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
            (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk_lt)))
        let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk_lt)))
        have hit_eq : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk_lt)).2.2.1 =
            PForm.iteForm eqK (okL.and okR) PForm.bot := by
          dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hit_dif : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk_lt)).2.2.2 =
            PForm.iteForm eqK (okL.and okR.neg) difK := by
          dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hj2 : defs.length + (2 + 4 * k + 2) < defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; omega
        have hm_itE := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 2)) hj2
        have hg_E : defs'[defs.length + (2 + 4 * k + 2)]'hj2 = PForm.iteForm eqK (okL.and okR) PForm.bot := by
          dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; omega)]
          rw [(resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk_lt).2.2.1, hit_eq]
        rw [hg_E, maxVarSucc_iteForm, Nat.max_le, maxVarSucc_and, Nat.max_le] at hm_itE
        have hm_okL : okL.maxVarSucc ≤ base + defs'.length := by omega
        have hm_okR : okR.maxVarSucc ≤ base + defs'.length := by omega
        have hm_okRn : okR.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hm_okR
        have hs_okL : okL.formSize ≤ 9 := by
          have := formSize_annoBoolPForm_le (s := PForm.var (P_L.setAt k)) (v := PForm.var (P_L.valAt k))
            (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
            ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
              (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk_lt))); omega
        have hs_okR : okR.formSize ≤ 9 := by
          have := formSize_annoBoolPForm_le (s := PForm.var (P_R.setAt k)) (v := PForm.var (P_R.valAt k))
            (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
            ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
              (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk_lt))); omega
        have hm_andE : (okL.and okR).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hm_okL, hm_okR⟩
        have hm_andD : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hm_okL, hm_okRn⟩
        have hm_itE' : (PForm.iteForm eqK (okL.and okR) PForm.bot).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hme0, Nat.max_le.mpr ⟨hm_andE, hm_bot⟩⟩
        have hm_itD' : (PForm.iteForm eqK (okL.and okR.neg) difK).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hme0, Nat.max_le.mpr ⟨hm_andD, hmd0⟩⟩
        have hs_andE : (okL.and okR).formSize ≤ 23 := by rw [formSize_and]; omega
        have hs_andD : (okL.and okR.neg).formSize ≤ 25 := by rw [formSize_and, formSize_neg]; omega
        have hs_itE : (PForm.iteForm eqK (okL.and okR) PForm.bot).formSize ≤ 35 := by
          simp only [PForm.iteForm, PForm.and, PForm.neg, PForm.formSize, eqK]; omega
        have hs_itD : (PForm.iteForm eqK (okL.and okR.neg) difK).formSize ≤ 37 := by
          simp only [PForm.iteForm, PForm.and, PForm.neg, PForm.formSize, eqK, difK]; omega
        have hqE' : QEFDerives Φ base defs' avail
            (H.imp (eqK1.iff (PForm.iteForm eqK (okL.and okR) PForm.bot))) (3 * S) := by
          refine (hit_eq ▸ hq.2.2.1).mono (fun _ h => h) ?_
          have h3 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h3; exact h3
        have hqD' : QEFDerives Φ base defs' avail
            (H.imp (difK1.iff (PForm.iteForm eqK (okL.and okR.neg) difK))) (3 * S) := by
          refine (hit_dif ▸ hq.2.2.2).mono (fun _ h => h) ?_
          have h3 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h3; exact h3
        have hK2_itE : QEFDerives Φ base defs' avail (K2.imp (PForm.iteForm eqK (okL.and okR) PForm.bot)) (34 * S) := by
          have h1 := qef_imp_trans hK2H hqE' hmK2 hmH' (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hme1, hm_itE'⟩)
          refine (qef_mp_under (qef_iff_mp_under h1 hmK2 hme1 hm_itE') hK2e1 hmK2 hme1 hm_itE').mono
            (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2.formSize
            (max H.formSize (eqK1.iff (PForm.iteForm eqK (okL.and okR) PForm.bot)).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2, formSize_iff]; simp only [eqK1, PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K2.formSize
            (2 * eqK1.formSize + 2 * (PForm.iteForm eqK (okL.and okR) PForm.bot).formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2]; simp only [eqK1, PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2.formSize
            (max eqK1.formSize (PForm.iteForm eqK (okL.and okR) PForm.bot).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2]; simp only [eqK1, PForm.formSize]; omega)
          rw [← hS] at k1 k2 k3; omega
        have hK2_itD : QEFDerives Φ base defs' avail (K2.imp (PForm.iteForm eqK (okL.and okR.neg) difK)) (34 * S) := by
          have h1 := qef_imp_trans hK2H hqD' hmK2 hmH' (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hmd1, hm_itD'⟩)
          refine (qef_mp_under (qef_iff_mp_under h1 hmK2 hmd1 hm_itD') hK2d1 hmK2 hmd1 hm_itD').mono
            (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2.formSize
            (max H.formSize (difK1.iff (PForm.iteForm eqK (okL.and okR.neg) difK)).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2, formSize_iff]; simp only [difK1, PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K2.formSize
            (2 * difK1.formSize + 2 * (PForm.iteForm eqK (okL.and okR.neg) difK).formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2]; simp only [difK1, PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2.formSize
            (max difK1.formSize (PForm.iteForm eqK (okL.and okR.neg) difK).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; rw [hsK2]; simp only [difK1, PForm.formSize]; omega)
          rw [← hS] at k1 k2 k3; omega
        let K2p := K2.and eqK
        have hmK2p : K2p.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK2, hme0⟩
        have hsK2p : K2p.formSize = H.formSize + 18 := by rw [formSize_and]; simp [eqK, PForm.formSize]; omega
        have hrefp : QEFDerives Φ base defs' avail (K2p.imp K2p) (1 * S) := by
          refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2p hmK2p).mono
            (fun _ h => h) ?_
          have h := sch_k_le 1 1 (K2p.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h; simpa [Nat.one_mul] using h
        have hpK2 : QEFDerives Φ base defs' avail (K2p.imp K2) (5 * S) := by
          refine (qef_and_left_under hrefp hmK2p hmK2 hme0).mono (fun _ h => h) ?_
          have h := sch_k_le 4 4 (max K2p.formSize (K2.formSize + eqK.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hpe0 : QEFDerives Φ base defs' avail (K2p.imp eqK) (5 * S) := by
          refine (qef_and_right_under hrefp hmK2p hmK2 hme0).mono (fun _ h => h) ?_
          have h := sch_k_le 4 4 (max K2p.formSize (K2.formSize + eqK.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hp_okR : QEFDerives Φ base defs' avail (K2p.imp okR) (63 * S) := by
          have hit := qef_imp_trans hpK2 hK2_itE hmK2p hmK2 hm_itE'
          refine (qef_and_right_under (qef_ite_mp_true hit hpe0 hmK2p hme0 hm_andE hm_bot) hmK2p hm_okL hm_okR).mono
            (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2p.formSize
            (max K2.formSize (PForm.iteForm eqK (okL.and okR) PForm.bot).formSize) + 1) M (Nat.le_refl _)
            (by dsimp only [M]; omega)
          have k2 := sch_k_le 12 12 (max K2p.formSize
            (2 * eqK.formSize + (okL.and okR).formSize + PForm.bot.formSize + 15) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 4 4 (max K2p.formSize (okL.formSize + okR.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M]; omega)
          rw [← hS] at k1 k2 k3; omega
        have hp_okRn : QEFDerives Φ base defs' avail (K2p.imp okR.neg) (63 * S) := by
          have hit := qef_imp_trans hpK2 hK2_itD hmK2p hmK2 hm_itD'
          refine (qef_and_right_under (qef_ite_mp_true hit hpe0 hmK2p hme0 hm_andD hmd0) hmK2p hm_okL hm_okRn).mono
            (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2p.formSize
            (max K2.formSize (PForm.iteForm eqK (okL.and okR.neg) difK).formSize) + 1) M (Nat.le_refl _)
            (by dsimp only [M]; omega)
          have k2 := sch_k_le 12 12 (max K2p.formSize
            (2 * eqK.formSize + (okL.and okR.neg).formSize + difK.formSize + 15) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 4 4 (max K2p.formSize (okL.formSize + okR.neg.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M]; rw [formSize_neg]; omega)
          rw [← hS] at k1 k2 k3; omega
        have hp_bot : QEFDerives Φ base defs' avail (K2p.imp PForm.bot) (142 * S) := by
          refine (qef_ex_falso_under hp_okR hp_okRn hmK2p hm_okR hm_bot).mono (fun _ h => h) ?_
          have k := sch_k_le 16 16 (max K2p.formSize (okR.formSize + PForm.bot.formSize + 6) + 1) M
            (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
          rw [← hS] at k; omega
        have hpos_imp : QEFDerives Φ base defs' avail (K2.imp (eqK.imp PForm.bot)) (162 * S) := by
          refine (qef_and_curry hp_bot hmK2 hme0 hm_bot).mono (fun _ h => h) ?_
          have k := sch_k_le 20 20 (K2.formSize + eqK.formSize + PForm.bot.formSize + 10) M
            (Nat.le_refl _) (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          rw [← hS] at k; omega
        let K2n := K2.and eqK.neg
        have hmK2n : K2n.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK2, hme0n⟩
        have hsK2n : K2n.formSize = H.formSize + 20 := by
          rw [formSize_and, formSize_neg]; simp [eqK, PForm.formSize]; omega
        have hrefn : QEFDerives Φ base defs' avail (K2n.imp K2n) (1 * S) := by
          refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2n hmK2n).mono
            (fun _ h => h) ?_
          have h := sch_k_le 1 1 (K2n.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h; simpa [Nat.one_mul] using h
        have hnK2 : QEFDerives Φ base defs' avail (K2n.imp K2) (5 * S) := by
          refine (qef_and_left_under hrefn hmK2n hmK2 hme0n).mono (fun _ h => h) ?_
          have h := sch_k_le 4 4 (max K2n.formSize (K2.formSize + eqK.neg.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hne0 : QEFDerives Φ base defs' avail (K2n.imp eqK.neg) (5 * S) := by
          refine (qef_and_right_under hrefn hmK2n hmK2 hme0n).mono (fun _ h => h) ?_
          have h := sch_k_le 4 4 (max K2n.formSize (K2.formSize + eqK.neg.formSize + 6) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hn_bot : QEFDerives Φ base defs' avail (K2n.imp PForm.bot) (59 * S) := by
          have hit := qef_imp_trans hnK2 hK2_itE hmK2n hmK2 hm_itE'
          refine (qef_ite_mp_false hit hne0 hmK2n hme0 hm_andE hm_bot).mono (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2n.formSize
            (max K2.formSize (PForm.iteForm eqK (okL.and okR) PForm.bot).formSize) + 1) M (Nat.le_refl _)
            (by dsimp only [M]; omega)
          have k2 := sch_k_le 12 12 (max K2n.formSize
            (2 * eqK.formSize + (okL.and okR).formSize + PForm.bot.formSize + 15) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          rw [← hS] at k1 k2; omega
        have hneg_imp : QEFDerives Φ base defs' avail (K2.imp (eqK.neg.imp PForm.bot)) (79 * S) := by
          refine (qef_and_curry hn_bot hmK2 hme0n hm_bot).mono (fun _ h => h) ?_
          have k := sch_k_le 20 20 (K2.formSize + eqK.neg.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _)
            (by dsimp only [M, eqK]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k; omega
        have hK2bot : QEFDerives Φ base defs' avail (K2.imp PForm.bot) (265 * S) := by
          refine (qef_case_split_under hpos_imp hneg_imp hmK2 hme0 hm_bot).mono (fun _ h => h) ?_
          have k := sch_k_le 24 24 (max K2.formSize (eqK.formSize + PForm.bot.formSize + 6) + 1) M
            (Nat.le_refl _) (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
          rw [← hS] at k; omega
        refine (qef_and_curry (qef_and_curry hK2bot hmK hmd1 hm_bot) hmH' hme1 hmd1n).mono (fun _ h => h) ?_
        have c1 := sch_k_le 20 20 (K.formSize + difK1.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _)
          (by dsimp only [M, difK1]; simp [PForm.formSize]; omega)
        have c2 := sch_k_le 20 20 (H.formSize + eqK1.formSize + difK1.neg.formSize + 10) M (Nat.le_refl _)
          (by dsimp only [M, eqK1, difK1]; rw [formSize_neg]; simp [PForm.formSize])
        rw [show difK1.neg = difK1.imp PForm.bot from rfl] at c2; dsimp only [K] at c1; rw [← hS] at c1 c2
        have hk2 : 2 * (250 * S) ≤ (k + 1 + 1) * (250 * S) := Nat.mul_le_mul_right _ (by omega)
        change _ ≤ (k + 1 + 1) * (250 * S); omega
      · have hgt := qef_res_gt_eq_dif_step (avail := avail) τ ξ σ H hmH hvalid' hk_lt hlt
        have hih := ih (by omega)
        have hK2_e0 : QEFDerives Φ base defs' avail (K2.imp eqK) (34 * S) := by
          have he := qef_imp_trans hK2H hgt.1 hmK2 hmH' (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hme1, hme0⟩)
          refine (qef_mp_under (qef_iff_mp_under he hmK2 hme1 hme0) hK2e1 hmK2 hme1 hme0).mono (fun _ h => h) ?_
          have k0 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
          have k1 := sch_k_le 3 3 (max K2.formSize (max H.formSize (eqK1.iff eqK).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M, eqK1, eqK]; rw [formSize_iff]; simp [PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K2.formSize (2 * eqK1.formSize + 2 * eqK.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, eqK1, eqK]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2.formSize (max eqK1.formSize eqK.formSize) + 1) M (Nat.le_refl _)
            (by dsimp only [M, eqK1, eqK]; simp [PForm.formSize]; omega)
          dsimp only [eqK1, eqK] at k1 k2 k3; simp only [formSize_iff, PForm.formSize] at k1 k2 k3 ⊢
          rw [← hS] at k0 k1 k2 k3; omega
        have hK2_d0 : QEFDerives Φ base defs' avail (K2.imp difK) (34 * S) := by
          have hd := qef_imp_trans hK2H hgt.2 hmK2 hmH' (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hmd1, hmd0⟩)
          refine (qef_mp_under (qef_iff_mp_under hd hmK2 hmd1 hmd0) hK2d1 hmK2 hmd1 hmd0).mono (fun _ h => h) ?_
          have k0 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
          have k1 := sch_k_le 3 3 (max K2.formSize (max H.formSize (difK1.iff difK).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M, difK1, difK]; rw [formSize_iff]; simp [PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K2.formSize (2 * difK1.formSize + 2 * difK.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, difK1, difK]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2.formSize (max difK1.formSize difK.formSize) + 1) M (Nat.le_refl _)
            (by dsimp only [M, difK1, difK]; simp [PForm.formSize]; omega)
          dsimp only [difK1, difK] at k1 k2 k3; simp only [formSize_iff, PForm.formSize] at k1 k2 k3 ⊢
          rw [← hS] at k0 k1 k2 k3; omega
        have hK2_d0n : QEFDerives Φ base defs' avail (K2.imp difK.neg) ((k + 1) * (250 * S) + 50 * S) := by
          have hi := qef_imp_trans hK2H hih hmK2 hmH' (by
            simp only [PForm.maxVarSucc, maxVarSucc_neg] at hme0 hmd0n ⊢; exact Nat.max_le.mpr ⟨hme0, hmd0n⟩)
          refine (qef_mp_under hi hK2_e0 hmK2 hme0 hmd0n).mono (fun _ h => h) ?_
          have k1 := sch_k_le 3 3 (max K2.formSize (max H.formSize (eqK.imp difK.neg).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
          have k2 := sch_k_le 3 3 (max K2.formSize (max eqK.formSize difK.neg.formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
          dsimp only [eqK, difK] at k1 k2; simp only [PForm.formSize] at k1 k2 ⊢
          rw [← hS] at k1 k2; rw [show schemaMaxTree * (H.formSize + 350) = S from rfl]; omega
        have hK2bot := qef_ex_falso_under hK2_d0 hK2_d0n hmK2 hmd0 hm_bot
        refine (qef_and_curry (qef_and_curry hK2bot hmK hmd1 hm_bot) hmH' hme1 hmd1n).mono (fun _ h => h) ?_
        have c0 := sch_k_le 16 16 (max K2.formSize (difK.formSize + PForm.bot.formSize + 6) + 1) M
          (Nat.le_refl _) (by dsimp only [M, difK]; simp [PForm.formSize]; omega)
        have c1 := sch_k_le 20 20 (K.formSize + difK1.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _)
          (by dsimp only [M, difK1]; simp [PForm.formSize]; omega)
        have c2 := sch_k_le 20 20 (H.formSize + eqK1.formSize + difK1.neg.formSize + 10) M (Nat.le_refl _)
          (by dsimp only [M, eqK1, difK1]; rw [formSize_neg]; simp [PForm.formSize])
        rw [show difK1.neg = difK1.imp PForm.bot from rfl] at c2; dsimp only [K] at c1; rw [← hS] at c0 c1 c2
        have hstep_sum : (k + 1 + 1) * (250 * S) = (k + 1) * (250 * S) + 250 * S := by rw [Nat.add_mul, Nat.one_mul]
        change _ ≤ (k + 1 + 1) * (250 * S); omega

/-- Step monotonicity `dif_k → dif_{k+1}` (`CS24` Lemma 5.3 step). -/
theorem qef_res_dif_succ {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 350
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 k)).imp (PForm.var (resDifVar base0 (k + 1)))))
      ((k + 1) * (250 * (schemaMaxTree * M)) + 150 * (schemaMaxTree * M)) := by
  intro base0 defs' M
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hm_eq : ∀ s ≤ (univVarsAsc Φ).length, (PForm.var (resEqVar base0 s)).maxVarSucc ≤ base + defs'.length := by
    intro s hs; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := s) hs
    dsimp only [base0] at hlt ⊢; omega
  have hm_dif : ∀ s ≤ (univVarsAsc Φ).length, (PForm.var (resDifVar base0 s)).maxVarSucc ≤ base + defs'.length := by
    intro s hs; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resDifVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := s) hs
    dsimp only [base0] at hlt ⊢; omega
  have hme0 := hm_eq k (by omega); have hmd0 := hm_dif k (by omega); have hmd1 := hm_dif (k + 1) hk
  have hmd0n : (PForm.var (resDifVar base0 k)).neg.maxVarSucc ≤ base + defs'.length := by
    rw [maxVarSucc_neg]; exact hmd0
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  let eqK := PForm.var (resEqVar base0 k); let difK := PForm.var (resDifVar base0 k)
  let difK1 := PForm.var (resDifVar base0 (k + 1))
  by_cases hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v
  · let K := H.and difK
    have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hmd0⟩
    have hsK : K.formSize = H.formSize + 6 := by rw [formSize_and]; simp [difK, PForm.formSize]
    have hrefK : QEFDerives Φ base defs' avail (K.imp K) (1 * S) := by
      refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK).mono (fun _ h => h) ?_
      have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; simpa [Nat.one_mul] using h
    have hKH : QEFDerives Φ base defs' avail (K.imp H) (5 * S) := by
      refine (qef_and_left_under hrefK hmK hmH' hmd0).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K.formSize (H.formSize + difK.formSize + 6) + 1) M (Nat.le_refl _)
        (by dsimp only [M, difK]; simp [PForm.formSize]; omega)
      rw [← hS] at h; omega
    have hKd0 : QEFDerives Φ base defs' avail (K.imp difK) (5 * S) := by
      refine (qef_and_right_under hrefK hmK hmH' hmd0).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K.formSize (H.formSize + difK.formSize + 6) + 1) M (Nat.le_refl _)
        (by dsimp only [M, difK]; simp [PForm.formSize]; omega)
      rw [← hS] at h; omega
    have hneq : QEFDerives Φ base defs' avail (K.imp eqK.neg) ((k + 1) * (250 * S) + 75 * S) := by
      have hex := qef_res_eq_imp_not_dif (avail := avail) τ ξ σ H hmH hvalid' (k := k) (by omega)
      have hK_imp := qef_imp_trans hKH hex hmK hmH' (by
        simp only [PForm.maxVarSucc, maxVarSucc_neg] at hme0 hmd0n ⊢; exact Nat.max_le.mpr ⟨hme0, hmd0n⟩)
      let K2 := K.and eqK
      have hmK2 : K2.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hme0⟩
      have hsK2 : K2.formSize = H.formSize + 12 := by rw [formSize_and]; simp [eqK, PForm.formSize]; omega
      have href2 : QEFDerives Φ base defs' avail (K2.imp K2) (1 * S) := by
        refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2 hmK2).mono (fun _ h => h) ?_
        have h := sch_k_le 1 1 (K2.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
        rw [← hS] at h; simpa [Nat.one_mul] using h
      have h2K := qef_and_left_under href2 hmK2 hmK hme0; have h2e := qef_and_right_under href2 hmK2 hmK hme0
      have h2dn := qef_mp_under (qef_imp_trans h2K hK_imp hmK2 hmK (by
        simp only [PForm.maxVarSucc, maxVarSucc_neg] at hme0 hmd0n ⊢; exact Nat.max_le.mpr ⟨hme0, hmd0n⟩))
        h2e hmK2 hme0 hmd0n
      have h2bot := qef_ex_falso_under (qef_imp_trans h2K hKd0 hmK2 hmK hmd0) h2dn hmK2 hmd0 hm_bot
      refine (qef_and_curry h2bot hmK hme0 hm_bot).mono (fun _ h => h) ?_
      have k0 := sch_k_le 3 3 (max K.formSize (max H.formSize (eqK.imp difK.neg).formSize) + 1) M
        (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
      have k1 := sch_k_le 4 4 (max K2.formSize (K.formSize + eqK.formSize + 6) + 1) M (Nat.le_refl _)
        (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
      have k2 := sch_k_le 3 3 (max K2.formSize (max K.formSize (eqK.imp difK.neg).formSize) + 1) M
        (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
      have k3 := sch_k_le 3 3 (max K2.formSize (max eqK.formSize difK.neg.formSize) + 1) M
        (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
      have k4 := sch_k_le 3 3 (max K2.formSize (max K.formSize difK.formSize) + 1) M (Nat.le_refl _)
        (by dsimp only [M, difK]; simp [PForm.formSize]; omega)
      have k5 := sch_k_le 16 16 (max K2.formSize (difK.formSize + PForm.bot.formSize + 6) + 1) M
        (Nat.le_refl _) (by dsimp only [M, difK]; simp [PForm.formSize]; omega)
      have k6 := sch_k_le 20 20 (K.formSize + eqK.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _)
        (by dsimp only [M, eqK]; simp [PForm.formSize]; omega)
      dsimp only [eqK, difK, base0] at k0 k1 k2 k3 k4 k5 k6 ⊢
      simp only [formSize_neg, PForm.formSize] at k0 k1 k2 k3 k4 k5 k6 ⊢
      rw [← hS] at k0 k1 k2 k3 k4 k5 k6; rw [show schemaMaxTree * (H.formSize + 350) = S from rfl]; omega
    have hq := (qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk).2.2.2
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
        (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk)))
    let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
      ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
        (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk)))
    have hit_dif : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk)).2.2.2 =
        PForm.iteForm eqK (okL.and okR.neg) difK := by
      dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hj3 : defs.length + (2 + 4 * k + 3) < defs'.length := by
      dsimp only [defs']; rw [List.length_append, hlen]; omega
    have hm_itD := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 3)) hj3
    have hg_D : defs'[defs.length + (2 + 4 * k + 3)]'hj3 = PForm.iteForm eqK (okL.and okR.neg) difK := by
      dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; omega)]
      rw [(resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).2.2.2, hit_dif]
    rw [hg_D, maxVarSucc_iteForm, Nat.max_le, maxVarSucc_and, Nat.max_le] at hm_itD
    have hm_andD : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := by
      rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
    have hm_itD' : (PForm.iteForm eqK (okL.and okR.neg) difK).maxVarSucc ≤ base + defs'.length := by
      rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hme0, Nat.max_le.mpr ⟨hm_andD, hmd0⟩⟩
    have hs_okL : okL.formSize ≤ 9 := by
      have := formSize_annoBoolPForm_le (s := PForm.var (P_L.setAt k)) (v := PForm.var (P_L.valAt k))
        (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk))); omega
    have hs_okR : okR.formSize ≤ 9 := by
      have := formSize_annoBoolPForm_le (s := PForm.var (P_R.setAt k)) (v := PForm.var (P_R.valAt k))
        (Ks := 1) (Kv := 1) (by simp [PForm.formSize]) (by simp [PForm.formSize])
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk))); omega
    have hs_andD : (okL.and okR.neg).formSize ≤ 25 := by rw [formSize_and, formSize_neg]; omega
    have hs_itD : (PForm.iteForm eqK (okL.and okR.neg) difK).formSize ≤ 37 := by
      simp only [PForm.iteForm, PForm.and, PForm.neg, PForm.formSize, eqK, difK]; omega
    have hKit := qef_ite_mpr_false hneq hKd0 hmK hme0 hm_andD hmd0
    have hqD' : QEFDerives Φ base defs' avail
        (H.imp (difK1.iff (PForm.iteForm eqK (okL.and okR.neg) difK))) (3 * S) := by
      refine (hit_dif ▸ hq).mono (fun _ h => h) ?_
      have h3 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h3; exact h3
    have hKmpr := qef_iff_mpr_under (qef_imp_trans hKH hqD' hmK hmH'
      (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hmd1, hm_itD'⟩)) hmK hmd1 hm_itD'
    have hKd1 := qef_mp_under hKmpr hKit hmK hm_itD' hmd1
    have hfin := qef_and_curry hKd1 hmH' hmd0 hmd1
    refine hfin.mono (fun _ h => h) ?_
    have k1 := sch_k_le 24 24 (max K.formSize
      (2 * eqK.formSize + (okL.and okR.neg).formSize + difK.formSize + 15) + 1) M
      (Nat.le_refl _) (by dsimp only [M, eqK, difK]; simp [PForm.formSize]; omega)
    have k2 := sch_k_le 3 3 (max K.formSize
      (max H.formSize (difK1.iff (PForm.iteForm eqK (okL.and okR.neg) difK)).formSize) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; rw [hsK, formSize_iff]; simp only [difK1, PForm.formSize]; omega)
    have k3 := sch_k_le 5 5 (max K.formSize
      (2 * difK1.formSize + 2 * (PForm.iteForm eqK (okL.and okR.neg) difK).formSize + 8) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; simp only [difK1, PForm.formSize]; omega)
    have k4 := sch_k_le 3 3 (max K.formSize
      (max (PForm.iteForm eqK (okL.and okR.neg) difK).formSize difK1.formSize) + 1) M
      (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; simp only [difK1, PForm.formSize]; omega)
    have k5 := sch_k_le 20 20 (H.formSize + difK.formSize + difK1.formSize + 10) M (Nat.le_refl _)
      (by dsimp only [M, difK, difK1]; simp [PForm.formSize])
    rw [← hS] at k1 k2 k3 k4 k5; change _ ≤ (k + 1) * (250 * S) + 150 * S; omega
  · have hgt := (qef_res_gt_eq_dif_step (avail := avail) τ ξ σ H hmH hvalid' hk hlt).2
    refine (qef_iff_mpr_under hgt hmH' hmd1 hmd0).mono (fun _ h => h) ?_
    have k0 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
    have k1 := sch_k_le 5 5 (max H.formSize (2 * difK1.formSize + 2 * difK.formSize + 8) + 1) M
      (Nat.le_refl _) (by dsimp only [M, difK, difK1]; simp [PForm.formSize])
    rw [show difK1.formSize = 1 from rfl, show difK.formSize = 1 from rfl] at k1
    simp only [PForm.formSize] at ⊢; rw [← hS] at k0 k1; change _ ≤ (k + 1) * (250 * S) + 150 * S; omega

/-- Multi-step monotonicity `dif_k → dif_j` (`CS24` Lemma 5.3) for `k ≤ j ≤ m`. -/
theorem qef_res_dif_k_imp_j {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k j : Nat} (hkj : k ≤ j) (hj : j ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 350
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 k)).imp (PForm.var (resDifVar base0 j))))
      ((j - k + 1) * (((univVarsAsc Φ).length + 1) * (270 * (schemaMaxTree * M)))) := by
  intro base0 defs' M
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; omega
  let S := schemaMaxTree * M
  have hS : S = schemaMaxTree * M := rfl
  let m := (univVarsAsc Φ).length
  have hgen : ∀ d, k + d ≤ m →
      QEFDerives Φ base defs' avail
        (H.imp ((PForm.var (resDifVar base0 k)).imp (PForm.var (resDifVar base0 (k + d)))))
        ((d + 1) * ((m + 1) * (270 * S))) := by
    intro d hd
    induction d with
    | zero =>
        have hmk : (PForm.var (resDifVar base0 k)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k) (by omega)
          dsimp only [base0, m] at hlt ⊢; omega
        have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail)
          (PForm.var (resDifVar base0 k)) hmk
        have hcon := qef_imp_const href hmH' (by
          simp only [PForm.maxVarSucc]
          simp only [PForm.maxVarSucc] at hmk
          omega)
        refine hcon.mono (fun _ hx => hx) ?_
        have h1 : schemaMaxTree * ((PForm.var (resDifVar base0 k)).formSize + 1) ≤ 1 * S := by
          have h := sch_k_le 1 1 ((PForm.var (resDifVar base0 k)).formSize + 1) M (Nat.le_refl _) (by
            dsimp only [M]; simp [PForm.formSize])
          rw [← hS] at h; simpa [Nat.one_mul] using h
        have h2 := sch_k_le 2 2
          (max H.formSize ((PForm.var (resDifVar base0 k)).imp (PForm.var (resDifVar base0 k))).formSize + 1)
          M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize])
        rw [← hS] at h2
        have h12 := Nat.add_le_add h1 h2
        have h10 : 1 * S + 2 * S ≤ 1 * ((m + 1) * (270 * S)) := by
          have h270 : 3 * S ≤ 270 * S := Nat.mul_le_mul_right S (by omega)
          have h270m : 270 * S ≤ (m + 1) * (270 * S) := cs24_le_add_one_mul (270 * S) m
          omega
        exact Nat.le_trans h12 h10
    | succ d ih =>
        have hkd : k + d < m := by omega
        have hih := ih (by omega)
        have hst := qef_res_dif_succ (avail := avail) τ ξ σ H hmH hvalid' hkd
        have hm0 : (PForm.var (resDifVar base0 k)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k) (by omega)
          dsimp only [base0, m] at hlt ⊢; omega
        have hm1 : (PForm.var (resDifVar base0 (k + d))).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k + d) (by omega)
          dsimp only [base0, m] at hlt ⊢; omega
        have hm2 : (PForm.var (resDifVar base0 (k + d + 1))).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k + d + 1) (by omega)
          dsimp only [base0, m] at hlt ⊢; omega
        have htr := qef_imp_trans_under hih hst hmH' hm0 hm1 hm2
        refine htr.mono (fun _ hx => hx) ?_
        have h36 := sch_k_le 36 36
          (H.formSize + (PForm.var (resDifVar base0 k)).formSize +
            (PForm.var (resDifVar base0 (k + d))).formSize +
            (PForm.var (resDifVar base0 (k + d + 1))).formSize + 15)
          M (Nat.le_refl _) (by dsimp only [M]; simp only [PForm.formSize]; omega)
        rw [← hS] at h36
        simp only [PForm.formSize] at h36 ⊢
        have hst_bound : (k + d + 1) * (250 * S) + 150 * S + 36 * S ≤ (m + 1) * (270 * S) := by
          have hkdm : k + d + 1 ≤ m := by omega
          have hmul : (k + d + 1) * (250 * S) ≤ m * (250 * S) := Nat.mul_le_mul_right _ hkdm
          have hmle : m * (250 * S) ≤ m * (270 * S) := Nat.mul_le_mul_left m (Nat.mul_le_mul_right S (by omega))
          have hadd : m * (270 * S) + 270 * S = (m + 1) * (270 * S) := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hstep_sum : (d + 1 + 1) * ((m + 1) * (270 * S)) =
            (d + 1) * ((m + 1) * (270 * S)) + (m + 1) * (270 * S) := by
          rw [Nat.add_mul, Nat.one_mul]
        dsimp only [M] at h36 hst_bound hstep_sum hS ⊢
        rw [← hS] at *
        omega
  have hres := hgen (j - k) (by omega)
  have hj_eq : k + (j - k) = j := by omega
  simpa [hj_eq, m, S] using hres

/-- When `∀ j ≥ k, ¬(u_j < v)`, both `eq_k ↔ eq_m` and `dif_k ↔ dif_m` hold. -/
theorem qef_res_gt_eq_dif_iff {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k ≤ (univVarsAsc Φ).length)
    (hnlt : ∀ j, k ≤ j → (hj : j < (univVarsAsc Φ).length) →
      ¬(levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) j hj) < levelOf Φ.qprefix v)) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let m := (univVarsAsc Φ).length
    let M := H.formSize + 300
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 k)).iff (PForm.var (resEqVar base0 m))))
      ((m - k + 1) * (200 * (schemaMaxTree * M))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 k)).iff (PForm.var (resDifVar base0 m))))
      ((m - k + 1) * (200 * (schemaMaxTree * M))) := by
  intro base0 defs' m M
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * m :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; omega
  let S := schemaMaxTree * M
  have hS : S = schemaMaxTree * M := rfl
  have hiff_lin : ∀ {a b c_f : Nat} {cost1 cost2 : Nat},
      (PForm.var a).maxVarSucc ≤ base + defs'.length →
      (PForm.var b).maxVarSucc ≤ base + defs'.length →
      (PForm.var c_f).maxVarSucc ≤ base + defs'.length →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var b).iff (PForm.var a))) cost1 →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var b).iff (PForm.var c_f))) cost2 →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var a).iff (PForm.var c_f)))
        (cost1 + cost2 + 185 * S) := by
    intro a b c_f cost1 cost2 ha hb hc h1 h2
    let P1 := (PForm.var b).iff (PForm.var a); let P2 := (PForm.var b).iff (PForm.var c_f)
    let P3 := (PForm.var a).iff (PForm.var c_f); let K1 := H.and P1; let K := K1.and P2
    have hmP1 : P1.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hb, ha⟩
    have hmP2 : P2.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hb, hc⟩
    have hmP3 : P3.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨ha, hc⟩
    have hmK1 : K1.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hmP1⟩
    have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK1, hmP2⟩
    have hsP1 : P1.formSize = 11 := by simp [P1, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
    have hsP2 : P2.formSize = 11 := by simp [P2, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
    have hsP3 : P3.formSize = 11 := by simp [P3, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
    have hsK1 : K1.formSize = H.formSize + 16 := by rw [formSize_and]; omega
    have hsK : K.formSize = H.formSize + 32 := by rw [formSize_and]; omega
    have href : QEFDerives Φ base defs' avail (K.imp K) (1 * S) := by
      refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hmK).mono (fun _ h => h) ?_
      have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; simpa [Nat.one_mul] using h
    have hK_K1 : QEFDerives Φ base defs' avail (K.imp K1) (5 * S) := by
      refine (qef_and_left_under href hmK hmK1 hmP2).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K.formSize (K1.formSize + P2.formSize + 6) + 1) M
        (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    have hK_P2 : QEFDerives Φ base defs' avail (K.imp P2) (5 * S) := by
      refine (qef_and_right_under href hmK hmK1 hmP2).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K.formSize (K1.formSize + P2.formSize + 6) + 1) M
        (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    have hK_P1 : QEFDerives Φ base defs' avail (K.imp P1) (9 * S) := by
      refine (qef_and_right_under hK_K1 hmK hmH' hmP1).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K.formSize (H.formSize + P1.formSize + 6) + 1) M
        (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    have h12 : QEFDerives Φ base defs' avail (K.imp ((PForm.var a).imp (PForm.var c_f))) (60 * S) := by
      refine (qef_imp_trans_under (qef_iff_mpr_under hK_P1 hmK hb ha)
        (qef_iff_mp_under hK_P2 hmK hb hc) hmK ha hb hc).mono (fun _ h => h) ?_
      have k1 := sch_k_le 5 5 (max K.formSize (2 * (PForm.var b).formSize + 2 * (PForm.var a).formSize + 8) + 1)
        M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      have k2 := sch_k_le 5 5 (max K.formSize (2 * (PForm.var b).formSize + 2 * (PForm.var c_f).formSize + 8) + 1)
        M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      have k3 := sch_k_le 36 36 (K.formSize + (PForm.var a).formSize + (PForm.var b).formSize +
        (PForm.var c_f).formSize + 15) M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      rw [← hS] at k1 k2 k3; omega
    have h21 : QEFDerives Φ base defs' avail (K.imp ((PForm.var c_f).imp (PForm.var a))) (60 * S) := by
      refine (qef_imp_trans_under (qef_iff_mpr_under hK_P2 hmK hb hc)
        (qef_iff_mp_under hK_P1 hmK hb ha) hmK hc hb ha).mono (fun _ h => h) ?_
      have k1 := sch_k_le 5 5 (max K.formSize (2 * (PForm.var b).formSize + 2 * (PForm.var c_f).formSize + 8) + 1)
        M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      have k2 := sch_k_le 5 5 (max K.formSize (2 * (PForm.var b).formSize + 2 * (PForm.var a).formSize + 8) + 1)
        M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      have k3 := sch_k_le 36 36 (K.formSize + (PForm.var c_f).formSize + (PForm.var b).formSize +
        (PForm.var a).formSize + 15) M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize]; omega)
      rw [← hS] at k1 k2 k3; omega
    have hint : QEFDerives Φ base defs' avail (K.imp P3) (123 * S) := by
      refine (qef_iff_intro_under h12 h21 hmK ha hc).mono (fun _ h => h) ?_
      have k1 := sch_k_le 3 3 (max K.formSize (max ((PForm.var a).imp (PForm.var c_f)).formSize
        ((PForm.var c_f).imp (PForm.var a)).formSize) + 1) M (Nat.le_refl _)
        (by dsimp only [M]; simp [PForm.formSize]; omega)
      rw [← hS] at k1; omega
    have hcur1 : QEFDerives Φ base defs' avail (K1.imp (P2.imp P3)) (143 * S) := by
      refine (qef_and_curry hint hmK1 hmP2 hmP3).mono (fun _ h => h) ?_
      have k1 := sch_k_le 20 20 (K1.formSize + P2.formSize + P3.formSize + 10) M (Nat.le_refl _)
        (by dsimp only [M]; omega)
      rw [← hS] at k1; omega
    have href1 : QEFDerives Φ base defs' avail (K1.imp K1) (1 * S) := by
      refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K1 hmK1).mono (fun _ h => h) ?_
      have h := sch_k_le 1 1 (K1.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
      rw [← hS] at h; simpa [Nat.one_mul] using h
    have hK1_H : QEFDerives Φ base defs' avail (K1.imp H) (5 * S) := by
      refine (qef_and_left_under href1 hmK1 hmH' hmP1).mono (fun _ h => h) ?_
      have h := sch_k_le 4 4 (max K1.formSize (H.formSize + P1.formSize + 6) + 1) M (Nat.le_refl _)
        (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    have hK1_P2 : QEFDerives Φ base defs' avail (K1.imp P2) (cost2 + 8 * S) := by
      refine (qef_imp_trans hK1_H h2 hmK1 hmH' hmP2).mono (fun _ h => h) ?_
      have h := sch_k_le 3 3 (max K1.formSize (max H.formSize P2.formSize) + 1) M (Nat.le_refl _)
        (by dsimp only [M]; omega)
      dsimp only [P2] at h; rw [← hS] at h; omega
    have hK1_P3 : QEFDerives Φ base defs' avail (K1.imp P3) (cost2 + 154 * S) := by
      refine (qef_mp_under hcur1 hK1_P2 hmK1 hmP2 hmP3).mono (fun _ h => h) ?_
      have h := sch_k_le 3 3 (max K1.formSize (max P2.formSize P3.formSize) + 1) M (Nat.le_refl _)
        (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    have hcur2 : QEFDerives Φ base defs' avail (H.imp (P1.imp P3)) (cost2 + 174 * S) := by
      refine (qef_and_curry hK1_P3 hmH' hmP1 hmP3).mono (fun _ h => h) ?_
      have h := sch_k_le 20 20 (H.formSize + P1.formSize + P3.formSize + 10) M (Nat.le_refl _)
        (by dsimp only [M]; omega)
      rw [← hS] at h; omega
    refine (qef_mp_under hcur2 h1 hmH' hmP1 hmP3).mono (fun _ h => h) ?_
    have h := sch_k_le 3 3 (max H.formSize (max P1.formSize P3.formSize) + 1) M (Nat.le_refl _)
      (by dsimp only [M]; omega)
    rw [← hS] at h; omega
  have href_iff : ∀ idx, (PForm.var idx).maxVarSucc ≤ base + defs'.length →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var idx).iff (PForm.var idx))) (200 * S) := by
    intro idx hm_idx
    have hrr : QEFDerives Φ base defs' avail (H.imp ((PForm.var idx).imp (PForm.var idx))) (3 * S) := by
      refine (qef_imp_const (qef_imp_refl (PForm.var idx) hm_idx) hmH'
        (by simp [PForm.maxVarSucc]; simpa [PForm.maxVarSucc] using hm_idx)).mono (fun _ h => h) ?_
      have h1 : schemaMaxTree * ((PForm.var idx).formSize + 1) ≤ 1 * S := by
        have h := sch_k_le 1 1 ((PForm.var idx).formSize + 1) M (Nat.le_refl _)
          (by dsimp only [M]; simp [PForm.formSize])
        rw [← hS] at h; simpa [Nat.one_mul] using h
      have h2 := sch_k_le 2 2 (max H.formSize ((PForm.var idx).imp (PForm.var idx)).formSize + 1) M
        (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize])
      rw [← hS] at h2; omega
    refine (qef_iff_intro_under hrr hrr hmH' hm_idx hm_idx).mono (fun _ h => h) ?_
    have h3 := sch_k_le 3 3 (max H.formSize (max ((PForm.var idx).imp (PForm.var idx)).formSize
      ((PForm.var idx).imp (PForm.var idx)).formSize) + 1) M (Nat.le_refl _) (by dsimp only [M]; simp [PForm.formSize])
    rw [← hS] at h3; omega
  have hgen : ∀ (d k0 : Nat), k0 + d = m →
      (∀ j, k0 ≤ j → (hj : j < m) → ¬(levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) j hj) < levelOf Φ.qprefix v)) →
      QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 k0)).iff (PForm.var (resEqVar base0 m))))
        ((d + 1) * (200 * S)) ∧
      QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 k0)).iff (PForm.var (resDifVar base0 m))))
        ((d + 1) * (200 * S)) := by
    intro d; induction d with
    | zero =>
        intro k0 hsum _; have hkm : k0 = m := by omega
        subst hkm
        have hme : (PForm.var (resEqVar base0 m)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := m) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hmd : (PForm.var (resDifVar base0 m)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := m) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        simpa [Nat.one_mul] using ⟨href_iff _ hme, href_iff _ hmd⟩
    | succ d ih =>
        intro k0 hsum hnlt0
        have hk0_lt : k0 < m := by omega
        have ih1 := ih (k0 + 1) (by omega) (fun j hj1 hj => hnlt0 j (by omega) hj)
        have hst := qef_res_gt_eq_dif_step (avail := avail) τ ξ σ H hmH hvalid' hk0_lt
          (hnlt0 k0 (Nat.le_refl k0) hk0_lt)
        have hm_eq0 : (PForm.var (resEqVar base0 k0)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := k0) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hm_eq1 : (PForm.var (resEqVar base0 (k0 + 1))).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := k0 + 1) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hm_eqm : (PForm.var (resEqVar base0 m)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := m) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hm_d0 : (PForm.var (resDifVar base0 k0)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k0) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hm_d1 : (PForm.var (resDifVar base0 (k0 + 1))).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k0 + 1) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hm_dm : (PForm.var (resDifVar base0 m)).maxVarSucc ≤ base + defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
          have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := m) (by omega)
          dsimp only [base0] at hlt ⊢; omega
        have hEq : QEFDerives Φ base defs' avail
            (H.imp ((PForm.var (resEqVar base0 k0)).iff (PForm.var (resEqVar base0 m))))
            ((d + 1 + 1) * (200 * S)) :=
          (hiff_lin hm_eq0 hm_eq1 hm_eqm hst.1 ih1.1).mono (fun _ h => h) (by
            rw [show schemaMaxTree * (H.formSize + 300) = S from rfl,
              show (d + 1 + 1) * (200 * S) = (d + 1) * (200 * S) + 200 * S by ring]; omega)
        have hDif : QEFDerives Φ base defs' avail
            (H.imp ((PForm.var (resDifVar base0 k0)).iff (PForm.var (resDifVar base0 m))))
            ((d + 1 + 1) * (200 * S)) :=
          (hiff_lin hm_d0 hm_d1 hm_dm hst.2 ih1.2).mono (fun _ h => h) (by
            rw [show schemaMaxTree * (H.formSize + 300) = S from rfl,
              show (d + 1 + 1) * (200 * S) = (d + 1) * (200 * S) + 200 * S by ring]; omega)
        exact ⟨hEq, hDif⟩
  exact hgen (m - k) k (Nat.add_sub_of_le hk) hnlt

/-- Extract coordinate `u` (`us[i] = u`) from `annoPForm Φ x P α` when `levelOf u < levelOf x`. -/
theorem cs24_qef_annoPForm_mem {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {x u i : Nat} {P : PolicyVars} (α : List (Nat × LDPol))
    (hmH : H.maxVarSucc ≤ base + defs.length) (hp : PolicyValid Φ base defs P)
    (hi : i < (univVarsAsc Φ).length) (hu : GetElem.getElem (univVarsAsc Φ) i hi = u)
    (hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix x) :
    QEFDerives Φ base defs avail
      (H.imp ((annoPForm Φ x P α).imp (annoVarPForm (P.setAt i) (P.valAt i) (irmLookup α u))))
      ((Φ.qprefix.length + 1) * (15 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30)))) := by
  let fs := annoPrefixList Φ x P α; let f := annoVarPForm (P.setAt i) (P.valAt i) (irmLookup α u)
  have hf_mem : f ∈ fs := by
    dsimp only [fs, annoPrefixList]; refine List.mem_filterMap.mpr ⟨(u, i), cs24_mem_zipIdx_iff.mpr ⟨hi, hu⟩, ?_⟩
    simp [hlt, f]
  have hmax := maxVarSucc_annoPrefixList_le hp x α
  have hK : ∀ g ∈ fs, g.formSize ≤ 9 := by
    intro g hg; dsimp only [fs, annoPrefixList] at hg
    rcases List.mem_filterMap.mp hg with ⟨⟨u', j⟩, _, hj⟩
    split_ifs at hj; cases hj; exact formSize_annoVarPForm_le _ _ _
  have hm_a := maxVarSucc_annoPForm_le hp x α
  have hm_f : f.maxVarSucc ≤ base + defs.length :=
    maxVarSucc_annoVarPForm_le (hp.setVars_lt i hi) (hp.valVars_lt i hi)
  have hcon := qef_imp_const (qef_wrapAnd_mem (Φ := Φ) (base := base) (defs := defs) (avail := avail) fs hf_mem hmax hK)
    hmH (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hm_a, hm_f⟩)
  refine hcon.mono (fun _ h => h) ?_
  have hlen_le : fs.length ≤ Φ.qprefix.length :=
    Nat.le_trans (annoPrefixList_length_le Φ x P α) (univVarsAsc_length_le Φ)
  have hsa : (annoPForm Φ x P α).formSize ≤ Φ.qprefix.length * 14 + 3 :=
    Nat.le_trans (formSize_annoPForm_le Φ x P α)
      (Nat.add_le_add_right (Nat.mul_le_mul_right 14 (univVarsAsc_length_le Φ)) 3)
  have hsf : f.formSize ≤ 9 := formSize_annoVarPForm_le _ _ _; dsimp only [f] at hsf
  let M := H.formSize + Φ.qprefix.length * 14 + 30
  have h10 : 10 * schemaMaxTree * (fs.length * (9 + 5) + 9 + 15) ≤ 10 * (schemaMaxTree * M) := by
    have h := sch_k_le 10 10 (fs.length * 14 + 24) M (Nat.le_refl _) (by dsimp only [M]; omega)
    have hmul : 10 * schemaMaxTree * (fs.length * (9 + 5) + 9 + 15) = 10 * (schemaMaxTree * (fs.length * 14 + 24)) :=
      by ring
    omega
  have h2 := sch_k_le 2 2
    (max H.formSize ((annoPForm Φ x P α).imp (annoVarPForm (P.setAt i) (P.valAt i) (irmLookup α u))).formSize + 1)
    M (Nat.le_refl _) (by dsimp only [M]; simp only [PForm.formSize]; omega)
  have hle : fs.length * (10 * schemaMaxTree * (fs.length * (9 + 5) + 9 + 15)) ≤
      (Φ.qprefix.length + 1) * (10 * (schemaMaxTree * M)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ h10)
  have h2m : 2 * (schemaMaxTree *
      (max H.formSize ((annoPForm Φ x P α).imp (annoVarPForm (P.setAt i) (P.valAt i) (irmLookup α u))).formSize + 1)) ≤
      (Φ.qprefix.length + 1) * (2 * (schemaMaxTree * M)) := Nat.le_trans h2 (cs24_le_add_one_mul _ Φ.qprefix.length)
  dsimp only [M] at hle h2m
  have h5 : (Φ.qprefix.length + 1) * (2 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30))) ≤
      (Φ.qprefix.length + 1) * (5 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hmul : (Φ.qprefix.length + 1) * (15 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30))) =
      (Φ.qprefix.length + 1) * (10 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30))) +
      (Φ.qprefix.length + 1) * (5 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 14 + 30))) := by ring
  rw [hmul]; exact Nat.add_le_add hle (Nat.le_trans h2m h5)

/-- Under `¬eq_k`, `dif_k ↔ dif_m` propagates cleanly to the end of the policy. -/
theorem qef_res_not_eq_dif_iff {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let M := H.formSize + 400
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 k)).neg.imp
        ((PForm.var (resDifVar base0 k)).iff (PForm.var (resDifVar base0 (univVarsAsc Φ).length)))))
      (((univVarsAsc Φ).length - k + 1) * (960 * (schemaMaxTree * M))) := by
  intro base0 defs' M; let m := (univVarsAsc Φ).length
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have hm_eqv : ∀ j ≤ m, (PForm.var (resEqVar base0 j)).maxVarSucc ≤ base + defs'.length := by
    intro j hj; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := j) hj; dsimp only [base0] at hlt ⊢; omega
  have hm_difv : ∀ j ≤ m, (PForm.var (resDifVar base0 j)).maxVarSucc ≤ base + defs'.length := by
    intro j hj; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := j) hj; dsimp only [base0] at hlt ⊢; omega
  have hstep : ∀ (j : Nat) (hj : j < m) (K : PForm) {cNe : Nat} (hmK : K.maxVarSucc ≤ base + defs'.length)
      (hne : QEFDerives Φ base defs' avail (K.imp (PForm.var (resEqVar base0 j)).neg) cNe),
      QEFDerives Φ base defs' avail (K.imp ((PForm.var (resDifVar base0 j)).iff (PForm.var (resDifVar base0 (j + 1)))))
        (2 * cNe + 150 * (schemaMaxTree * (K.formSize + 300))) := by
    intro j hj K cNe hmK hne; let MK := K.formSize + 300; let SK := schemaMaxTree * MK
    have hSK : SK = schemaMaxTree * MK := rfl
    have hmK0 : K.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
      dsimp only [defs'] at hmK; rw [List.length_append, hlen] at hmK; omega
    let dj := PForm.var (resDifVar base0 j); let dj1 := PForm.var (resDifVar base0 (j + 1))
    let ej := PForm.var (resEqVar base0 j)
    have hdj := hm_difv j (by omega); have hdj1 := hm_difv (j + 1) (by omega); have hej := hm_eqv j (by omega)
    by_cases hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) j hj) < levelOf Φ.qprefix v
    · have hq := (qef_resQuad_iff (avail := avail) τ ξ σ K hmK0 hvalid' hj).2.2.2
      let okL := annoBoolPForm (PForm.var (P_L.setAt j)) (PForm.var (P_L.valAt j))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) j hj)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) j hj)))
      let okR := annoBoolPForm (PForm.var (P_R.setAt j)) (PForm.var (P_R.valAt j))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) j hj)).or
          (irmLookup σ (GetElem.getElem (univVarsAsc Φ) j hj)))
      have hit : (resStepQuad Φ P_L P_R v τ ξ σ base0 j (GetElem.getElem (univVarsAsc Φ) j hj)).2.2.2 =
          PForm.iteForm ej (okL.and okR.neg) dj := by
        dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [hit] at hq
      have hj3 : defs.length + (2 + 4 * j + 3) < defs'.length := by
        dsimp only [defs']; rw [List.length_append, hlen]; omega
      have hm_it := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * j + 3)) hj3
      have hg_D : defs'[defs.length + (2 + 4 * j + 3)]'hj3 = PForm.iteForm ej (okL.and okR.neg) dj := by
        dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; omega)]
        rw [(resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hj).2.2.2, hit]
      rw [hg_D, maxVarSucc_iteForm, Nat.max_le, Nat.max_le] at hm_it
      have hm_and : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := Nat.le_trans hm_it.2.1 (by omega)
      have hs_it : (PForm.iteForm ej (okL.and okR.neg) dj).formSize ≤ 140 := by
        rw [← hit]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 j _).2.2.2
      have hs_and : (okL.and okR.neg).formSize ≤ 140 := by
        have h := hs_it; dsimp only [PForm.iteForm] at h; rw [formSize_and] at h; simp only [PForm.formSize] at h; omega
      have hm_it' : (PForm.iteForm ej (okL.and okR.neg) dj).maxVarSucc ≤ base + defs'.length := by
        rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hej, Nat.max_le.mpr ⟨hm_and, hdj⟩⟩
      let K1 := K.and dj1
      have hmK1 : K1.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hdj1⟩
      have hsK1 : K1.formSize = K.formSize + 6 := by rw [formSize_and]; simp [dj1, PForm.formSize]
      have href1 : QEFDerives Φ base defs' avail (K1.imp K1) (1 * SK) := by
        refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K1 hmK1).mono (fun _ h => h) ?_
        have h := sch_k_le 1 1 (K1.formSize + 1) MK (Nat.le_refl _) (by dsimp only [MK]; omega)
        rw [← hSK] at h; simpa [Nat.one_mul] using h
      have h1K := (qef_and_left_under href1 hmK1 hmK hdj1).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [MK, dj1]; simp [PForm.formSize, hsK1]))
      have h1d1 := (qef_and_right_under href1 hmK1 hmK hdj1).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [MK, dj1]; simp [PForm.formSize, hsK1]))
      have hq' : QEFDerives Φ base defs' avail (K.imp (dj1.iff (PForm.iteForm ej (okL.and okR.neg) dj))) (3 * SK) :=
        hq
      have h1_mp : QEFDerives Φ base defs' avail
          (K1.imp (dj1.imp (PForm.iteForm ej (okL.and okR.neg) dj))) (16 * SK) := by
        refine (qef_iff_mp_under (qef_imp_trans h1K hq' hmK1 hmK (by
          rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hdj1, hm_it'⟩)) hmK1 hdj1 hm_it').mono (fun _ h => h) ?_
        have k3 := sch_k_le 3 3 (max K1.formSize (max K.formSize
          (dj1.iff (PForm.iteForm ej (okL.and okR.neg) dj)).formSize) + 1) MK (Nat.le_refl _)
          (by dsimp only [MK]; rw [formSize_iff, hsK1, show dj1.formSize = 1 from rfl]; omega)
        have k5 := sch_k_le 5 5 (max K1.formSize
          (2 * dj1.formSize + 2 * (PForm.iteForm ej (okL.and okR.neg) dj).formSize + 8) + 1) MK
          (Nat.le_refl _) (by dsimp only [MK]; rw [hsK1, show dj1.formSize = 1 from rfl]; omega)
        rw [← hSK] at k3 k5; omega
      have h1_d := (qef_mp_under h1_mp h1d1 hmK1 hdj1 hm_it').mono (fun _ h => h)
        (cs24_cost_le2 (Nat.le_refl _) (Nat.le_refl _)
          (by dsimp only [MK]; rw [hsK1, show dj1.formSize = 1 from rfl]; omega))
      have h1_ne : QEFDerives Φ base defs' avail (K1.imp ej.neg) (cNe + 8 * SK) := by
        refine (qef_imp_trans h1K hne hmK1 hmK (by rw [maxVarSucc_neg]; exact hej)).mono (fun _ h => h) ?_
        have h := sch_k_le 3 3 (max K1.formSize (max K.formSize ej.neg.formSize) + 1) MK (Nat.le_refl _)
          (by dsimp only [MK, ej]; rw [formSize_neg]; simp [PForm.formSize, hsK1])
        dsimp only [ej] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      have h1_d0 : QEFDerives Φ base defs' avail (K1.imp dj) (cNe + 44 * SK) := by
        refine (qef_ite_mp_false h1_d h1_ne hmK1 hej hm_and hdj).mono (fun _ h => h) ?_
        have h := sch_k_le 12 12 (max K1.formSize (2 * ej.formSize + (okL.and okR.neg).formSize + dj.formSize + 15) + 1)
          MK (Nat.le_refl _)
          (by dsimp only [MK]; rw [hsK1, show ej.formSize = 1 from rfl, show dj.formSize = 1 from rfl]; omega)
        dsimp only [ej, dj] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      have hfwd : QEFDerives Φ base defs' avail (K.imp (dj1.imp dj)) (cNe + 64 * SK) := by
        refine (qef_and_curry h1_d0 hmK hdj1 hdj).mono (fun _ h => h) ?_
        have h := sch_k_le 20 20 (K.formSize + dj1.formSize + dj.formSize + 10) MK (Nat.le_refl _)
          (by dsimp only [MK, dj1, dj]; simp [PForm.formSize])
        dsimp only [dj1, dj] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      let K2 := K.and dj
      have hmK2 : K2.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hdj⟩
      have hsK2 : K2.formSize = K.formSize + 6 := by rw [formSize_and]; simp [dj, PForm.formSize]
      have href2 : QEFDerives Φ base defs' avail (K2.imp K2) (1 * SK) := by
        refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K2 hmK2).mono (fun _ h => h) ?_
        have h := sch_k_le 1 1 (K2.formSize + 1) MK (Nat.le_refl _) (by dsimp only [MK]; omega)
        rw [← hSK] at h; simpa [Nat.one_mul] using h
      have h2K := (qef_and_left_under href2 hmK2 hmK hdj).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [MK, dj]; simp [PForm.formSize, hsK2]))
      have h2d0 := (qef_and_right_under href2 hmK2 hmK hdj).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [MK, dj]; simp [PForm.formSize, hsK2]))
      have h2_ne : QEFDerives Φ base defs' avail (K2.imp ej.neg) (cNe + 8 * SK) := by
        refine (qef_imp_trans h2K hne hmK2 hmK (by rw [maxVarSucc_neg]; exact hej)).mono (fun _ h => h) ?_
        have h := sch_k_le 3 3 (max K2.formSize (max K.formSize ej.neg.formSize) + 1) MK (Nat.le_refl _)
          (by dsimp only [MK, ej]; rw [formSize_neg]; simp [PForm.formSize, hsK2])
        dsimp only [ej] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      have h2_it : QEFDerives Φ base defs' avail
          (K2.imp (PForm.iteForm ej (okL.and okR.neg) dj)) (cNe + 37 * SK) := by
        refine (qef_ite_mpr_false h2_ne h2d0 hmK2 hej hm_and hdj).mono (fun _ h => h) ?_
        have h := sch_k_le 24 24 (max K2.formSize (2 * ej.formSize + (okL.and okR.neg).formSize + dj.formSize + 15) + 1)
          MK (Nat.le_refl _)
          (by dsimp only [MK]; rw [hsK2, show ej.formSize = 1 from rfl, show dj.formSize = 1 from rfl]; omega)
        dsimp only [ej, dj] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      have h2_mpr : QEFDerives Φ base defs' avail
          (K2.imp ((PForm.iteForm ej (okL.and okR.neg) dj).imp dj1)) (16 * SK) := by
        refine (qef_iff_mpr_under (qef_imp_trans h2K hq' hmK2 hmK (by
          rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hdj1, hm_it'⟩)) hmK2 hdj1 hm_it').mono (fun _ h => h) ?_
        have k3 := sch_k_le 3 3 (max K2.formSize (max K.formSize
          (dj1.iff (PForm.iteForm ej (okL.and okR.neg) dj)).formSize) + 1) MK (Nat.le_refl _)
          (by dsimp only [MK]; rw [formSize_iff, hsK2, show dj1.formSize = 1 from rfl]; omega)
        have k5 := sch_k_le 5 5 (max K2.formSize
          (2 * dj1.formSize + 2 * (PForm.iteForm ej (okL.and okR.neg) dj).formSize + 8) + 1) MK
          (Nat.le_refl _) (by dsimp only [MK]; rw [hsK2, show dj1.formSize = 1 from rfl]; omega)
        rw [← hSK] at k3 k5; omega
      have h2_d1 : QEFDerives Φ base defs' avail (K2.imp dj1) (cNe + 56 * SK) := by
        refine (qef_mp_under h2_mpr h2_it hmK2 hm_it' hdj1).mono (fun _ h => h) ?_
        have h3 := sch_k_le 3 3
          (max K2.formSize (max (PForm.iteForm ej (okL.and okR.neg) dj).formSize dj1.formSize) + 1)
          MK (Nat.le_refl _) (by dsimp only [MK]; rw [hsK2, show dj1.formSize = 1 from rfl]; omega)
        rw [← hSK] at h3; omega
      have hbwd : QEFDerives Φ base defs' avail (K.imp (dj.imp dj1)) (cNe + 76 * SK) := by
        refine (qef_and_curry h2_d1 hmK hdj hdj1).mono (fun _ h => h) ?_
        have h := sch_k_le 20 20 (K.formSize + dj.formSize + dj1.formSize + 10) MK (Nat.le_refl _)
          (by dsimp only [MK, dj, dj1]; simp [PForm.formSize])
        dsimp only [dj, dj1] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
      refine (qef_iff_intro_under hbwd hfwd hmK hdj hdj1).mono (fun _ h => h) ?_
      have h := sch_k_le 3 3 (max K.formSize (max (dj.imp dj1).formSize (dj1.imp dj).formSize) + 1) MK
        (Nat.le_refl _) (by dsimp only [MK, dj, dj1]; simp [PForm.formSize])
      dsimp only [dj, dj1] at h ⊢; rw [← hSK] at h; dsimp only [SK, MK] at h ⊢; omega
    · have hgt := (qef_res_gt_eq_dif_step (avail := avail) τ ξ σ K hmK0 hvalid' hj hlt).2
      have hmp := (qef_iff_mp_under hgt hmK hdj1 hdj).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by simp [PForm.formSize]))
      have hmpr := (qef_iff_mpr_under hgt hmK hdj1 hdj).mono (fun _ h => h)
        (cs24_cost_le1 (Nat.le_refl _) (by simp [PForm.formSize]))
      refine (qef_iff_intro_under hmpr hmp hmK hdj hdj1).mono (fun _ h => h) ?_
      have h := sch_k_le 3 3 (max K.formSize (max (dj.imp dj1).formSize (dj1.imp dj).formSize) + 1) MK
        (Nat.le_refl _) (by dsimp only [MK, dj, dj1]; simp [PForm.formSize])
      simp only [PForm.formSize, dj, dj1] at h ⊢; dsimp only [SK, MK] at h ⊢; omega
  have hgen : ∀ (d k0 : Nat), k0 + d = m →
      QEFDerives Φ base defs' avail
        (H.imp ((PForm.var (resEqVar base0 k0)).neg.imp
          ((PForm.var (resDifVar base0 k0)).iff (PForm.var (resDifVar base0 m)))))
        ((d + 1) * (960 * S)) := by
    intro d
    induction d with
    | zero =>
        intro k0 hsum
        have hkm : k0 = m := by omega
        subst hkm
        let K := H.and (PForm.var (resEqVar base0 m)).neg
        have hmK : K.maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and, maxVarSucc_neg]; exact Nat.max_le.mpr ⟨hmH', hm_eqv m (Nat.le_refl m)⟩
        have hsK : K.formSize = H.formSize + 8 := by rw [formSize_and, formSize_neg]; simp [PForm.formSize]
        have hdm := hm_difv m (Nat.le_refl m)
        have href := qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail)
          (PForm.var (resDifVar base0 m)) hdm
        have hrr := qef_imp_const href hmK (by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hdm, hdm⟩)
        have hint := qef_iff_intro_under hrr hrr hmK hdm hdm
        have hfin := qef_and_curry hint hmH' (by rw [maxVarSucc_neg]; exact hm_eqv m (Nat.le_refl m))
          (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hdm, hdm⟩)
        refine hfin.mono (fun _ hx => hx) ?_
        have k1 : schemaMaxTree * ((PForm.var (resDifVar base0 m)).formSize + 1) ≤ 1 * S := by
          have h := sch_k_le 1 1 ((PForm.var (resDifVar base0 m)).formSize + 1) M (Nat.le_refl _)
            (by dsimp only [M]; simp only [PForm.formSize]; omega)
          rw [← hS] at h; simpa [Nat.one_mul] using h
        have k2 := sch_k_le 2 2
          (max K.formSize ((PForm.var (resDifVar base0 m)).imp (PForm.var (resDifVar base0 m))).formSize + 1) M
          (Nat.le_refl _) (by dsimp only [M]; simp only [hsK, PForm.formSize]; omega)
        have k3 := sch_k_le 3 3
          (max K.formSize (max ((PForm.var (resDifVar base0 m)).imp (PForm.var (resDifVar base0 m))).formSize
            ((PForm.var (resDifVar base0 m)).imp (PForm.var (resDifVar base0 m))).formSize) + 1) M
          (Nat.le_refl _) (by dsimp only [M]; simp only [hsK, PForm.formSize]; omega)
        have k20 := sch_k_le 20 20 (H.formSize + (PForm.var (resEqVar base0 m)).neg.formSize +
          ((PForm.var (resDifVar base0 m)).iff (PForm.var (resDifVar base0 m))).formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M]; rw [formSize_neg, formSize_iff]; simp [PForm.formSize])
        simp only [PForm.formSize, hsK, formSize_neg, formSize_iff] at k1 k2 k3 k20 ⊢
        rw [← hS] at k2 k3 k20
        simp only [Nat.zero_add, Nat.one_mul]
        omega
    | succ d ih =>
        intro k0 hsum
        have hk0 : k0 < m := by omega
        have ih1 := ih (k0 + 1) (by omega)
        let eq0 := PForm.var (resEqVar base0 k0)
        let eq1 := PForm.var (resEqVar base0 (k0 + 1))
        let d0 := PForm.var (resDifVar base0 k0)
        let d1 := PForm.var (resDifVar base0 (k0 + 1))
        let dm := PForm.var (resDifVar base0 m)
        let P1 := eq1.neg.imp (d1.iff dm)
        let K1 := H.and eq0.neg
        let K := K1.and P1
        have hm_eq0 := hm_eqv k0 (by omega); have hm_eq1 := hm_eqv (k0 + 1) (by omega)
        have hm_d0 := hm_difv k0 (by omega)
        have hm_d1 := hm_difv (k0 + 1) (by omega)
        have hm_dm := hm_difv m (by omega)
        have hm_P1 : P1.maxVarSucc ≤ base + defs'.length := by
          simp only [P1, PForm.maxVarSucc, maxVarSucc_neg, maxVarSucc_iff]
          exact Nat.max_le.mpr ⟨hm_eq1, Nat.max_le.mpr ⟨hm_d1, hm_dm⟩⟩
        have hm_K1 : K1.maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and, maxVarSucc_neg]; exact Nat.max_le.mpr ⟨hmH', hm_eq0⟩
        have hm_K : K.maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hm_K1, hm_P1⟩
        have hsP1 : P1.formSize = 15 := by simp [P1, eq1, d1, dm, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
        have hsK1 : K1.formSize = H.formSize + 8 := by
          rw [formSize_and, formSize_neg]; simp [eq0, PForm.formSize]
        have hsK : K.formSize = H.formSize + 28 := by rw [formSize_and]; omega
        have hrefK : QEFDerives Φ base defs' avail (K.imp K) (1 * S) := by
          refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K hm_K).mono
            (fun _ hx => hx) ?_
          have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h; simpa [Nat.one_mul] using h
        have hK_K1 := (qef_and_left_under hrefK hm_K hm_K1 hm_P1).mono (fun _ hx => hx)
          (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M]; omega))
        have hK_P1 := (qef_and_right_under hrefK hm_K hm_K1 hm_P1).mono (fun _ hx => hx)
          (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M]; omega))
        have hK_H := (qef_and_left_under hK_K1 hm_K hmH' (by rw [maxVarSucc_neg]; exact hm_eq0)).mono
          (fun _ hx => hx) (cs24_cost_le1 (Nat.le_refl _) (by
            dsimp only [M, eq0]; rw [formSize_neg]; simp [PForm.formSize]; omega))
        have hK_ne0 := (qef_and_right_under hK_K1 hm_K hmH' (by rw [maxVarSucc_neg]; exact hm_eq0)).mono
          (fun _ hx => hx) (cs24_cost_le1 (Nat.le_refl _) (by
            dsimp only [M, eq0]; rw [formSize_neg]; simp [PForm.formSize]; omega))
        have hK_ne1 : QEFDerives Φ base defs' avail (K.imp eq1.neg) (225 * S) := by
          have hmK0 : K.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
            dsimp only [defs'] at hm_K; rw [List.length_append, hlen] at hm_K; omega
          have hbk : QEFDerives Φ base defs' avail (K.imp (eq1.imp eq0)) (150 * S) := by
            refine (qef_res_eq_succ_imp_prev (avail := avail) τ ξ σ K hmK0 hvalid' hk0).mono (fun _ hx => hx) ?_
            have h := sch_k_le 150 150 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
            rw [← hS] at h; exact h
          let Kn := K.and eq1
          have hmKn : Kn.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hm_K, hm_eq1⟩
          have hsKn : Kn.formSize = H.formSize + 34 := by rw [formSize_and]; simp [eq1, PForm.formSize]; omega
          have hrefKn : QEFDerives Φ base defs' avail (Kn.imp Kn) (1 * S) := by
            refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) Kn hmKn).mono
              (fun _ hx => hx) ?_
            have h := sch_k_le 1 1 (Kn.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
            rw [← hS] at h; simpa [Nat.one_mul] using h
          have hnK := (qef_and_left_under hrefKn hmKn hm_K hm_eq1).mono (fun _ hx => hx)
            (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M, eq1]; simp [PForm.formSize]; omega))
          have hne1 := (qef_and_right_under hrefKn hmKn hm_K hm_eq1).mono (fun _ hx => hx)
            (cs24_cost_le1 (Nat.le_refl _) (by dsimp only [M, eq1]; simp [PForm.formSize]; omega))
          have hn0 : QEFDerives Φ base defs' avail (Kn.imp eq0.neg) (17 * S) := by
            refine (qef_imp_trans hnK hK_ne0 hmKn hm_K (by rw [maxVarSucc_neg]; exact hm_eq0)).mono
              (fun _ hx => hx) ?_
            have h := sch_k_le 3 3 (max Kn.formSize (max K.formSize eq0.neg.formSize) + 1) M (Nat.le_refl _) (by
              dsimp only [M, eq0]; rw [formSize_neg]; simp [PForm.formSize]; omega)
            rw [← hS] at h; omega
          have hnp0 : QEFDerives Φ base defs' avail (Kn.imp eq0) (166 * S) := by
            refine (qef_mp_under (qef_imp_trans hnK hbk hmKn hm_K (by
              simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hm_eq1, hm_eq0⟩)) hne1 hmKn hm_eq1 hm_eq0).mono
              (fun _ hx => hx) ?_
            have k1 := sch_k_le 3 3 (max Kn.formSize (max K.formSize (eq1.imp eq0).formSize) + 1) M
              (Nat.le_refl _) (by dsimp only [M, eq0, eq1]; simp [PForm.formSize]; omega)
            have k2 := sch_k_le 3 3 (max Kn.formSize (max eq1.formSize eq0.formSize) + 1) M
              (Nat.le_refl _) (by dsimp only [M, eq0, eq1]; simp [PForm.formSize]; omega)
            rw [← hS] at k1 k2; omega
          have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
          have hbot : QEFDerives Φ base defs' avail (Kn.imp PForm.bot) (199 * S) := by
            refine (qef_ex_falso_under hnp0 hn0 hmKn hm_eq0 hm_bot).mono (fun _ hx => hx) ?_
            have h := sch_k_le 16 16 (max Kn.formSize (eq0.formSize + PForm.bot.formSize + 6) + 1) M
              (Nat.le_refl _) (by dsimp only [M, eq0]; simp [PForm.formSize]; omega)
            rw [← hS] at h; omega
          refine (qef_and_curry hbot hm_K hm_eq1 hm_bot).mono (fun _ hx => hx) ?_
          have h := sch_k_le 20 20 (K.formSize + eq1.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, eq1]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hK_iff1 : QEFDerives Φ base defs' avail (K.imp (d1.iff dm)) (233 * S) := by
          refine (qef_mp_under hK_P1 hK_ne1 hm_K (by rw [maxVarSucc_neg]; exact hm_eq1)
            (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm_d1, hm_dm⟩)).mono (fun _ hx => hx) ?_
          have h := sch_k_le 3 3 (max K.formSize (max eq1.neg.formSize (d1.iff dm).formSize) + 1) M
            (Nat.le_refl _) (by
              dsimp only [M, eq1, d1, dm]; rw [formSize_neg, formSize_iff]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hK_step : QEFDerives Φ base defs' avail (K.imp (d0.iff d1)) (168 * S) := by
          refine (hstep k0 hk0 K hm_K hK_ne0).mono (fun _ hx => hx) ?_
          have h := sch_k_le 150 150 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
          rw [← hS] at h; omega
        have h_fwd : QEFDerives Φ base defs' avail (K.imp (d0.imp dm)) (449 * S) := by
          refine (qef_imp_trans_under (qef_iff_mp_under hK_step hm_K hm_d0 hm_d1)
            (qef_iff_mp_under hK_iff1 hm_K hm_d1 hm_dm) hm_K hm_d0 hm_d1 hm_dm).mono (fun _ hx => hx) ?_
          have k1 := sch_k_le 5 5 (max K.formSize (2 * d0.formSize + 2 * d1.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, d0, d1]; simp [PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K.formSize (2 * d1.formSize + 2 * dm.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, d1, dm]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 36 36 (K.formSize + d0.formSize + d1.formSize + dm.formSize + 15) M
            (Nat.le_refl _) (by dsimp only [M, d0, d1, dm]; simp [PForm.formSize]; omega)
          rw [← hS] at k1 k2 k3; omega
        have h_bwd : QEFDerives Φ base defs' avail (K.imp (dm.imp d0)) (449 * S) := by
          refine (qef_imp_trans_under (qef_iff_mpr_under hK_iff1 hm_K hm_d1 hm_dm)
            (qef_iff_mpr_under hK_step hm_K hm_d0 hm_d1) hm_K hm_dm hm_d1 hm_d0).mono (fun _ hx => hx) ?_
          have k1 := sch_k_le 5 5 (max K.formSize (2 * d1.formSize + 2 * dm.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, d1, dm]; simp [PForm.formSize]; omega)
          have k2 := sch_k_le 5 5 (max K.formSize (2 * d0.formSize + 2 * d1.formSize + 8) + 1) M
            (Nat.le_refl _) (by dsimp only [M, d0, d1]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 36 36 (K.formSize + dm.formSize + d1.formSize + d0.formSize + 15) M
            (Nat.le_refl _) (by dsimp only [M, dm, d1, d0]; simp [PForm.formSize]; omega)
          rw [← hS] at k1 k2 k3; omega
        have hint : QEFDerives Φ base defs' avail (K.imp (d0.iff dm)) (901 * S) := by
          refine (qef_iff_intro_under h_fwd h_bwd hm_K hm_d0 hm_dm).mono (fun _ hx => hx) ?_
          have h := sch_k_le 3 3 (max K.formSize (max (d0.imp dm).formSize (dm.imp d0).formSize) + 1) M
            (Nat.le_refl _) (by dsimp only [M, d0, dm]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hcur1 : QEFDerives Φ base defs' avail (K1.imp (P1.imp (d0.iff dm))) (921 * S) := by
          refine (qef_and_curry hint hm_K1 hm_P1 (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm_d0, hm_dm⟩)).mono
            (fun _ hx => hx) ?_
          have h := sch_k_le 20 20 (K1.formSize + P1.formSize + (d0.iff dm).formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, d0, dm]; rw [formSize_iff]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hK1_H : QEFDerives Φ base defs' avail (K1.imp H) (5 * S) := by
          have href1 : QEFDerives Φ base defs' avail (K1.imp K1) (1 * S) := by
            refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs') (avail := avail) K1 hm_K1).mono
              (fun _ hx => hx) ?_
            have h := sch_k_le 1 1 (K1.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
            rw [← hS] at h; simpa [Nat.one_mul] using h
          refine (qef_and_left_under href1 hm_K1 hmH' (by rw [maxVarSucc_neg]; exact hm_eq0)).mono (fun _ hx => hx) ?_
          have h := sch_k_le 4 4 (max K1.formSize (H.formSize + eq0.neg.formSize + 6) + 1) M (Nat.le_refl _) (by
            dsimp only [M, eq0]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at h; omega
        have hK1_P1 : QEFDerives Φ base defs' avail (K1.imp P1) ((d + 1) * (960 * S) + 8 * S) := by
          refine (qef_imp_trans hK1_H ih1 hm_K1 hmH' hm_P1).mono (fun _ hx => hx) ?_
          have h := sch_k_le 3 3 (max K1.formSize (max H.formSize P1.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M]; rw [hsK1, hsP1]; omega)
          dsimp only [P1, eq1, d1, dm] at h
          rw [← hS] at h; omega
        have hK1_iff := qef_mp_under hcur1 hK1_P1 hm_K1 hm_P1
          (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm_d0, hm_dm⟩)
        have hfin := qef_and_curry hK1_iff hmH' (by rw [maxVarSucc_neg]; exact hm_eq0)
          (by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hm_d0, hm_dm⟩)
        refine hfin.mono (fun _ hx => hx) ?_
        have k3 := sch_k_le 3 3 (max K1.formSize (max P1.formSize (d0.iff dm).formSize) + 1) M
          (Nat.le_refl _) (by dsimp only [M, d0, dm]; rw [formSize_iff]; simp [PForm.formSize]; omega)
        have k20 := sch_k_le 20 20 (H.formSize + eq0.neg.formSize + (d0.iff dm).formSize + 10) M (Nat.le_refl _)
          (by dsimp only [M, eq0, d0, dm]; rw [formSize_neg, formSize_iff]; simp [PForm.formSize])
        rw [← hS] at k3 k20
        have hsum_eq : (d + 1 + 1) * (960 * S) = (d + 1) * (960 * S) + 960 * S := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [P1, eq1, eq0, d0, d1, dm] at hsum_eq k3 k20 ⊢
        omega
  simpa [m, S, M] using hgen (m - k) k (Nat.add_sub_of_le hk)

/-- Left and right projections from `H ∧ A` in QEF. -/
theorem qef_and_intro_ctx {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A : PForm} (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail ((H.and A).imp H) (5 * (schemaMaxTree * (H.formSize + A.formSize + 10))) ∧
    QEFDerives Φ base defs avail ((H.and A).imp A) (5 * (schemaMaxTree * (H.formSize + A.formSize + 10))) := by
  let M := H.formSize + A.formSize + 10
  let K := H.and A
  have hmK : K.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH, hmA⟩
  have hsK : K.formSize = H.formSize + A.formSize + 5 := formSize_and H A
  have href : QEFDerives Φ base defs avail (K.imp K) (1 * (schemaMaxTree * M)) := by
    refine (qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK).mono (fun _ hx => hx) ?_
    have h := sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; omega)
    simpa [Nat.one_mul] using h
  refine ⟨(qef_and_left_under href hmK hmH hmA).mono (fun _ hx => hx)
    (cs24_cost_le1 (Nat.le_refl _) (by omega)),
    (qef_and_right_under href hmK hmH hmA).mono (fun _ hx => hx)
      (cs24_cost_le1 (Nat.le_refl _) (by omega))⟩

/-- Left and right projections from `K = H ∧ A` preserving `K` syntactically. -/
theorem qef_and_intro_ctx_as {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    (K : PForm) {H A : PForm} (hK : K = H.and A)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (K.imp H) (5 * (schemaMaxTree * (H.formSize + A.formSize + 10))) ∧
    QEFDerives Φ base defs avail (K.imp A) (5 * (schemaMaxTree * (H.formSize + A.formSize + 10))) := by
  subst hK; exact qef_and_intro_ctx hmH hmA

/-- Contraposition under a context hypothesis `H` in QEF. -/
theorem qef_contra_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.imp B)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (B.neg.imp A.neg))
      (c + 95 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 30))) := by
  let M := H.formSize + A.formSize + B.formSize + 30
  let S := schemaMaxTree * M
  have hS : S = schemaMaxTree * M := rfl
  have hmBn : B.neg.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_neg]; exact hmB
  have hmAn : A.neg.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_neg]; exact hmA
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  let K := H.and B.neg; let K2 := K.and A
  have hmK : K.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH, hmBn⟩
  have hmK2 : K2.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hmA⟩
  have hsK : K.formSize = H.formSize + B.formSize + 7 := by rw [formSize_and, formSize_neg]; omega
  have hsK2 : K2.formSize = H.formSize + A.formSize + B.formSize + 12 := by rw [formSize_and]; omega
  obtain ⟨h2K, h2A⟩ := qef_and_intro_ctx (Φ := Φ) (avail := avail) hmK hmA
  obtain ⟨hKH, hKBn⟩ := qef_and_intro_ctx (Φ := Φ) (avail := avail) hmH hmBn
  have h2H := qef_imp_trans h2K hKH hmK2 hmK hmH
  have h2Bn := qef_imp_trans h2K hKBn hmK2 hmK hmBn
  have h2B := qef_mp_under (qef_imp_trans h2H h hmK2 hmH (by
    simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmA, hmB⟩)) h2A hmK2 hmA hmB
  have hfin := qef_and_curry (qef_and_curry (qef_ex_falso_under h2B h2Bn hmK2 hmB hm_bot) hmK hmA hm_bot)
    hmH hmBn hmAn
  refine hfin.mono (fun _ hx => hx) ?_
  have k5a : 5 * (schemaMaxTree * (K.formSize + A.formSize + 10)) ≤ 5 * S :=
    sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M]; omega)
  have k5b : 5 * (schemaMaxTree * (H.formSize + B.neg.formSize + 10)) ≤ 5 * S :=
    sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M]; rw [formSize_neg]; omega)
  have k3a := sch_k_le 3 3 (max K2.formSize (max K.formSize H.formSize) + 1) M (Nat.le_refl _) (by
    dsimp only [M]; omega)
  have k3b := sch_k_le 3 3 (max K2.formSize (max K.formSize B.neg.formSize) + 1) M (Nat.le_refl _) (by
    dsimp only [M]; rw [formSize_neg]; omega)
  have k3c := sch_k_le 3 3 (max K2.formSize (max H.formSize (A.imp B).formSize) + 1) M (Nat.le_refl _) (by
    dsimp only [M]; simp [PForm.formSize]; omega)
  have k3d := sch_k_le 3 3 (max K2.formSize (max A.formSize B.formSize) + 1) M (Nat.le_refl _) (by
    dsimp only [M]; omega)
  have k16 := sch_k_le 16 16 (max K2.formSize (B.formSize + PForm.bot.formSize + 6) + 1) M (Nat.le_refl _) (by
    dsimp only [M]; simp [PForm.formSize]; omega)
  have k20a := sch_k_le 20 20 (K.formSize + A.formSize + PForm.bot.formSize + 10) M (Nat.le_refl _) (by
    dsimp only [M]; simp [PForm.formSize]; omega)
  have k20b := sch_k_le 20 20 (H.formSize + B.neg.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
    dsimp only [M]; rw [formSize_neg, formSize_neg]; omega)
  rw [show A.neg = A.imp PForm.bot from rfl] at k20b
  dsimp only [K2, K, S, M] at k5a k5b k3a k3b k3c k3d k16 k20a k20b ⊢
  omega

/-- Pivot falsifies `annoPForm Φ v P_R τR` when `dif_k` holds (`CS24` Lemma 5.6 right lock). -/
theorem qef_res_lockR_neg_anno {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpR : PolicyValid Φ base defs P_R) (_hv_ex : isExistVar Φ.qprefix v = true)
    (_hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {k : Nat} (hk : k ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let τR := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)
    let M := H.formSize + Φ.qprefix.length * 28 + 400
    QEFDerives Φ base defs' avail
      (H.imp ((PForm.var (resDifVar base0 k)).imp (annoPForm Φ v P_R τR).neg))
      ((k + 1) * ((Φ.qprefix.length + 1) * (550 * (schemaMaxTree * M)))) := by
  intro base0 defs' τR M
  let m := (univVarsAsc Φ).length; let qlen := Φ.qprefix.length
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * m :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hpR' : PolicyValid Φ base defs' P_R := hpR.append_right hvalid hvalid'
  let A := annoPForm Φ v P_R τR
  have hmA : A.maxVarSucc ≤ base + defs'.length := maxVarSucc_annoPForm_le hpR' v τR
  have hmAn : A.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hmA
  have hsA : A.formSize ≤ qlen * 14 + 3 := Nat.le_trans (formSize_annoPForm_le Φ v P_R τR) (by
    have := univVarsAsc_length_le Φ; exact Nat.add_le_add_right (Nat.mul_le_mul_right 14 this) 3)
  have hsAn : A.neg.formSize ≤ qlen * 14 + 5 := by rw [formSize_neg]; exact Nat.add_le_add_right hsA 2
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hs_bot : PForm.bot.formSize = 1 := rfl
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have hm_eqv : ∀ j, j ≤ m → (PForm.var (resEqVar base0 j)).maxVarSucc ≤ base + defs'.length := by
    intro j hj; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resEqVar_lt (base0 := base0) (m := m) (k := j) hj
    dsimp only [base0] at hlt ⊢; omega
  have hm_difv : ∀ j, j ≤ m → (PForm.var (resDifVar base0 j)).maxVarSucc ≤ base + defs'.length := by
    intro j hj; dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have hlt := cs24_resDifVar_lt (base0 := base0) (m := m) (k := j) hj
    dsimp only [base0] at hlt ⊢; omega
  induction k with
  | zero =>
      let d0 := PForm.var (resDifVar base0 0); have hmd0 := hm_difv 0 (by omega)
      let K := H.and d0; have hmK : K.maxVarSucc ≤ base + defs'.length := by
        rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hmd0⟩
      have hsK : K.formSize = H.formSize + 6 := by rw [formSize_and]; simp [d0, PForm.formSize]
      have hKd0 := (qef_and_intro_ctx_as (Φ := Φ) K rfl (avail := avail) hmH' hmd0).2
      have hKnd0 : QEFDerives Φ base defs' avail (K.imp d0.neg) (12 * S) := by
        refine (qef_resEqDif_0 (avail := avail) τ ξ σ K (by
          dsimp only [defs'] at hmK; rw [List.length_append, hlen] at hmK; omega) hvalid').2.mono
          (fun _ hx => hx) ?_
        have h := sch_k_le 12 12 (K.formSize + 20) M (Nat.le_refl _) (by dsimp only [M]; omega)
        rw [← hS] at h; exact h
      have hfin := qef_and_curry (qef_imp_trans (qef_ex_falso_under hKd0 hKnd0 hmK hmd0 hm_bot)
        (qef_bot_imp A.neg hmAn) hmK hm_bot hmAn) hmH' hmd0 hmAn
      refine hfin.mono (fun _ hx => hx) ?_
      have k5 : 5 * (schemaMaxTree * (H.formSize + d0.formSize + 10)) ≤ 5 * S :=
        sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, d0]; simp [PForm.formSize]; omega)
      have k1 : schemaMaxTree * (A.neg.formSize + 1) ≤ 1 * S := by
        have h := sch_k_le 1 1 (A.neg.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; rw [formSize_neg]; omega)
        rw [← hS] at h; simpa [Nat.one_mul] using h
      have k3 := sch_k_le 3 3 (max K.formSize (max PForm.bot.formSize A.neg.formSize) + 1) M (Nat.le_refl _) (by
        dsimp only [M]; rw [formSize_neg]; simp [PForm.formSize]; omega)
      have k16 := sch_k_le 16 16 (max K.formSize (d0.formSize + PForm.bot.formSize + 6) + 1) M (Nat.le_refl _) (by
        dsimp only [M, d0]; simp [PForm.formSize]; omega)
      have k20 := sch_k_le 20 20 (H.formSize + d0.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
        dsimp only [M, d0]; rw [formSize_neg]; simp [PForm.formSize]; omega)
      rw [← hS] at k3 k16 k20
      dsimp only [K, A, d0, qlen] at k1 k5 k3 k16 k20 ⊢
      simp only [PForm.formSize] at k1 k5 k3 k16 k20 ⊢
      have hle : 60 * S ≤ 550 * S := Nat.mul_le_mul_right S (by omega)
      have hmul : 550 * S ≤ (Φ.qprefix.length + 1) * (550 * S) := cs24_le_add_one_mul _ Φ.qprefix.length
      rw [← hS]
      simp only [Nat.zero_add, Nat.one_mul]; omega
  | succ k ih =>
      have hk_lt : k < m := by omega
      have ih1 := ih (by omega)
      let d0 := PForm.var (resDifVar base0 k); let d1 := PForm.var (resDifVar base0 (k + 1))
      let e0 := PForm.var (resEqVar base0 k)
      have hsd0 : d0.formSize = 1 := rfl; have hsd1 : d1.formSize = 1 := rfl
      have hse0 : e0.formSize = 1 := rfl
      have hsd0n : d0.neg.formSize = 3 := rfl
      have hmd0 : d0.maxVarSucc ≤ base + defs'.length := hm_difv k (by omega)
      have hmd1 : d1.maxVarSucc ≤ base + defs'.length := hm_difv (k + 1) (by omega)
      have hme0 : e0.maxVarSucc ≤ base + defs'.length := hm_eqv k (by omega)
      have hmd0n : d0.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hmd0
      have hme0n : e0.neg.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_neg]; exact hme0
      by_cases hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk_lt) < levelOf Φ.qprefix v
      · let P1 := d0.imp A.neg; let K1 := H.and d1; let K := K1.and P1
        have hmP1 : P1.maxVarSucc ≤ base + defs'.length := by
          simp only [P1, PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hmd0, hmAn⟩
        have hmK1 : K1.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmH', hmd1⟩
        have hmK : K.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK1, hmP1⟩
        have hsP1 : P1.formSize ≤ qlen * 14 + 7 := by simp only [P1, PForm.formSize, formSize_neg, hsd0]; omega
        have hsK1 : K1.formSize = H.formSize + 6 := by rw [formSize_and, hsd1]
        have hsK : K.formSize ≤ H.formSize + qlen * 14 + 18 := by rw [formSize_and]; omega
        obtain ⟨hK_K1, hK_P1⟩ := qef_and_intro_ctx_as (Φ := Φ) K rfl (avail := avail) hmK1 hmP1
        obtain ⟨hK1_H, hK1_d1⟩ := qef_and_intro_ctx_as (Φ := Φ) K1 rfl (avail := avail) hmH' hmd1
        have hK_d1 := qef_imp_trans hK_K1 hK1_d1 hmK hmK1 hmd1
        let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
            (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk_lt)))
        let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk_lt)).or
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk_lt)))
        have hit : (resStepQuad Φ P_L P_R v τ ξ σ base0 k (GetElem.getElem (univVarsAsc Φ) k hk_lt)).2.2.2 =
            PForm.iteForm e0 (okL.and okR.neg) d0 := by
          dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hj3 : defs.length + (2 + 4 * k + 3) < defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; omega
        have hm_it := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 3)) hj3
        have hg_D : defs'[defs.length + (2 + 4 * k + 3)]'hj3 = PForm.iteForm e0 (okL.and okR.neg) d0 := by
          dsimp only [defs']; rw [getElem_append_add defs _ (by rw [hlen]; omega)]
          rw [(resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk_lt).2.2.2, hit]
        rw [hg_D, maxVarSucc_iteForm, Nat.max_le, Nat.max_le] at hm_it
        have hm_and : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := Nat.le_trans hm_it.2.1 (by omega)
        rw [maxVarSucc_and, Nat.max_le] at hm_and
        have hm_okRn := hm_and.2; have hm_okR : okR.maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_neg] at hm_okRn; exact hm_okRn
        have hm_and' : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and]; exact Nat.max_le.mpr hm_and
        have hm_it' : (PForm.iteForm e0 (okL.and okR.neg) d0).maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hme0, Nat.max_le.mpr ⟨hm_and', hmd0⟩⟩
        have hs_it : (PForm.iteForm e0 (okL.and okR.neg) d0).formSize ≤ 140 := by
          rw [← hit]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k _).2.2.2
        have hs_and : (okL.and okR.neg).formSize ≤ 140 := by
          have h := hs_it; dsimp only [PForm.iteForm] at h; rw [formSize_and] at h
          simp only [PForm.formSize] at h; omega
        have hs_okR : okR.formSize ≤ 140 := by have h := hs_and; rw [formSize_and, formSize_neg] at h; omega
        have hokL_sz : okL.formSize ≤ 140 := by have h := hs_and; rw [formSize_and] at h; omega
        have hK_it : QEFDerives Φ base defs' avail (K.imp (PForm.iteForm e0 (okL.and okR.neg) d0)) (30 * S) := by
          have hq := hit ▸ (qef_resQuad_iff (avail := avail) τ ξ σ K (by
            dsimp only [defs'] at hmK; rw [List.length_append, hlen] at hmK; omega) hvalid' hk_lt).2.2.2
          have hq' : QEFDerives Φ base defs' avail
              (K.imp (d1.iff (PForm.iteForm e0 (okL.and okR.neg) d0))) (3 * S) := by
            refine hq.mono (fun _ hx => hx) ?_
            have h := sch_k_le 3 3 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
            rw [← hS] at h; exact h
          refine (qef_mp_under (qef_iff_mp_under hq' hmK hmd1 hm_it') hK_d1 hmK hmd1 hm_it').mono
            (fun _ hx => hx) ?_
          have k5a : 5 * (schemaMaxTree * (K1.formSize + P1.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k5b : 5 * (schemaMaxTree * (H.formSize + d1.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; rw [hsd1]; omega)
          have k3a := sch_k_le 3 3 (max K.formSize (max K1.formSize d1.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; rw [hsd1]; omega)
          have k5c := sch_k_le 5 5 (max K.formSize (2 * d1.formSize + 2 *
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize + 8) + 1) M (Nat.le_refl _) (by
              dsimp only [M, qlen]; rw [hsd1]; omega)
          have k3b := sch_k_le 3 3 (max K.formSize (max d1.formSize
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize) + 1) M (Nat.le_refl _) (by
              dsimp only [M, qlen]; rw [hsd1]; omega)
          rw [← hS] at k3a k5c k3b; omega
        have hb_pos : QEFDerives Φ base defs' avail (K.imp (d0.imp A.neg)) (45 * S) := by
          let K2 := K.and d0; have hmK2 : K2.maxVarSucc ≤ base + defs'.length := by
            rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hmd0⟩
          have hsK2 : K2.formSize ≤ K.formSize + 6 := by rw [formSize_and]; simp [d0, PForm.formSize]
          obtain ⟨h2K, h2d0⟩ := qef_and_intro_ctx_as (Φ := Φ) K2 rfl (avail := avail) hmK hmd0
          have h2an := qef_mp_under (qef_imp_trans h2K hK_P1 hmK2 hmK hmP1) h2d0 hmK2 hmd0 hmAn
          refine (qef_and_curry h2an hmK hmd0 hmAn).mono (fun _ hx => hx) ?_
          have k5a : 5 * (schemaMaxTree * (K1.formSize + P1.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k5b : 5 * (schemaMaxTree * (K.formSize + d0.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, d0, qlen]; simp [PForm.formSize]; omega)
          have k3a := sch_k_le 3 3 (max K2.formSize (max K.formSize P1.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; omega)
          have k3b := sch_k_le 3 3 (max K2.formSize (max d0.formSize A.neg.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          have k20 := sch_k_le 20 20 (K.formSize + d0.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k3a k3b k20
          dsimp only [K2, P1] at k5a k3a k3b k20 ⊢
          omega
        let K2n := K.and d0.neg; have hmK2n : K2n.maxVarSucc ≤ base + defs'.length := by
          rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK, hmd0n⟩
        have hsK2n : K2n.formSize ≤ K.formSize + 8 := by rw [formSize_and, formSize_neg]; simp [d0, PForm.formSize]
        obtain ⟨h2nK, h2nd0n⟩ := qef_and_intro_ctx_as (Φ := Φ) K2n rfl (avail := avail) hmK hmd0n
        have h2n_it := qef_imp_trans h2nK hK_it hmK2n hmK hm_it'
        have hb_neg_e0n : QEFDerives Φ base defs' avail (K2n.imp (e0.neg.imp A.neg)) (120 * S) := by
          let K3 := K2n.and e0.neg; have hmK3 : K3.maxVarSucc ≤ base + defs'.length := by
            rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK2n, hme0n⟩
          have hsK3 : K3.formSize ≤ K.formSize + 16 := by
            rw [formSize_and, formSize_neg]; simp [e0, PForm.formSize]; omega
          obtain ⟨h3_2n, h3_e0n⟩ := qef_and_intro_ctx_as (Φ := Φ) K3 rfl (avail := avail) hmK2n hme0n
          have h3_d0 := qef_ite_mp_false (qef_imp_trans h3_2n h2n_it hmK3 hmK2n hm_it') h3_e0n hmK3 hme0 hm_and' hmd0
          have h3_bot := qef_ex_falso_under h3_d0 (qef_imp_trans h3_2n h2nd0n hmK3 hmK2n hmd0n) hmK3 hmd0 hm_bot
          refine (qef_and_curry (qef_imp_trans h3_bot (qef_bot_imp A.neg hmAn) hmK3 hm_bot hmAn)
            hmK2n hme0n hmAn).mono (fun _ hx => hx) ?_
          have k1 : schemaMaxTree * (A.neg.formSize + 1) ≤ 1 * S := by
            have h := sch_k_le 1 1 (A.neg.formSize + 1) M (Nat.le_refl _)
              (by dsimp only [M, qlen]; rw [formSize_neg]; omega)
            rw [← hS] at h; simpa [Nat.one_mul] using h
          have k5a : 5 * (schemaMaxTree * (K.formSize + d0.neg.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; rw [hsd0n]; omega)
          have k5b : 5 * (schemaMaxTree * (K2n.formSize + e0.neg.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _)
              (by dsimp only [M, e0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2n.formSize (max K.formSize
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k3b := sch_k_le 3 3 (max K3.formSize (max K2n.formSize
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k3c := sch_k_le 3 3 (max K3.formSize (max K2n.formSize d0.neg.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          have k3d := sch_k_le 3 3 (max K3.formSize (max PForm.bot.formSize A.neg.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          have k12 := sch_k_le 12 12 (max K3.formSize (2 * e0.formSize + (okL.and okR.neg).formSize +
            d0.formSize + 15) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; rw [hse0, hsd0]; omega)
          have k16 := sch_k_le 16 16 (max K3.formSize (d0.formSize + PForm.bot.formSize + 6) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; rw [hsd0, hs_bot]; omega)
          have k20 := sch_k_le 20 20 (K2n.formSize + e0.neg.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, e0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k3 k3b k3c k3d k12 k16 k20
          dsimp only [K3] at k3 k3b k3c k3d k12 k16 k20 ⊢
          omega
        have hb_neg_e0 : QEFDerives Φ base defs' avail (K2n.imp (e0.imp A.neg))
            ((qlen + 1) * (15 * S) + 190 * S) := by
          let K3 := K2n.and e0; have hmK3 : K3.maxVarSucc ≤ base + defs'.length := by
            rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmK2n, hme0⟩
          have hsK3 : K3.formSize ≤ K.formSize + 14 := by rw [formSize_and]; simp [e0, PForm.formSize]; omega
          obtain ⟨h3_2n, h3_e0⟩ := qef_and_intro_ctx_as (Φ := Φ) K3 rfl (avail := avail) hmK2n hme0
          have h3_and := qef_ite_mp_true (qef_imp_trans h3_2n h2n_it hmK3 hmK2n hm_it') h3_e0 hmK3 hme0 hm_and' hmd0
          have h3_nokR := qef_and_right_under h3_and hmK3 hm_and.1 hm_okRn
          have hu_eq : quantOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk_lt) = some .univ :=
            mem_univVarsAsc_iff.mp (List.getElem_mem hk_lt)
          have hok_eq : annoVarPForm (P_R.setAt k) (P_R.valAt k)
              (irmLookup τR (GetElem.getElem (univVarsAsc Φ) k hk_lt)) = okR := by
            dsimp only [τR]; rw [irmLookup_irmCanonAnnot_lt_u Φ.wf_prefix _ hu_eq hlt, irmLookup_append_some_none]
            exact (annoBoolPForm_vars _ _ _).symm
          have h3_mem := cs24_qef_annoPForm_mem (avail := avail) τR hmK3 hpR' hk_lt rfl hlt
          rw [hok_eq] at h3_mem
          have h3_an := qef_mp_under (qef_contra_under h3_mem hmK3 hmA hm_okR) h3_nokR hmK3 hm_okRn hmAn
          refine (qef_and_curry h3_an hmK2n hme0 hmAn).mono (fun _ hx => hx) ?_
          have kmem : (qlen + 1) * (15 * (schemaMaxTree * (K3.formSize + qlen * 14 + 30))) ≤ (qlen + 1) * (15 * S) :=
            Nat.mul_le_mul_left _ (sch_k_le 15 15 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; omega))
          have k5a : 5 * (schemaMaxTree * (K.formSize + d0.neg.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, qlen]; rw [hsd0n]; omega)
          have k5b : 5 * (schemaMaxTree * (K2n.formSize + e0.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, e0, qlen]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K2n.formSize (max K.formSize
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k3b := sch_k_le 3 3 (max K3.formSize (max K2n.formSize
            (PForm.iteForm e0 (okL.and okR.neg) d0).formSize) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega)
          have k12 := sch_k_le 12 12 (max K3.formSize (2 * e0.formSize + (okL.and okR.neg).formSize +
            d0.formSize + 15) + 1) M (Nat.le_refl _) (by dsimp only [M, qlen]; rw [hse0, hsd0]; omega)
          have k4 := sch_k_le 4 4 (max K3.formSize (okL.formSize + okR.neg.formSize + 6) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; rw [formSize_neg]; omega)
          have k90 := sch_k_le 95 95 (K3.formSize + A.formSize + okR.formSize + 30) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; omega)
          have k3c := sch_k_le 3 3 (max K3.formSize (max okR.neg.formSize A.neg.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; rw [formSize_neg, formSize_neg]; omega)
          have k20 := sch_k_le 20 20 (K2n.formSize + e0.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, e0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k3 k3b k12 k4 k90 k3c k20
          have hsum : (qlen + 1) * (15 * S) + 190 * S = 190 * S + (qlen + 1) * (15 * S) := by ring
          dsimp only [A, qlen] at kmem k90 k3c k20 hsAn ⊢
          omega
        have hb_neg : QEFDerives Φ base defs' avail (K.imp (d0.neg.imp A.neg))
            ((qlen + 1) * (15 * S) + 360 * S) := by
          refine (qef_and_curry (qef_case_split_under hb_neg_e0 hb_neg_e0n hmK2n hme0 hmAn) hmK hmd0n hmAn).mono
            (fun _ hx => hx) ?_
          have k24 := sch_k_le 24 24 (max K2n.formSize (e0.formSize + A.neg.formSize + 6) + 1) M (Nat.le_refl _) (by
            dsimp only [M, e0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          have k20 := sch_k_le 20 20 (K.formSize + d0.neg.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
            dsimp only [M, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k24 k20
          dsimp only [K2n] at k24 ⊢
          omega
        have hK_an : QEFDerives Φ base defs' avail (K.imp A.neg) ((qlen + 1) * (15 * S) + 435 * S) := by
          refine (qef_case_split_under hb_pos hb_neg hmK hmd0 hmAn).mono (fun _ hx => hx) ?_
          have k24 := sch_k_le 24 24 (max K.formSize (d0.formSize + A.neg.formSize + 6) + 1) M (Nat.le_refl _) (by
            dsimp only [M, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
          rw [← hS] at k24; omega
        have hK1_P1 : QEFDerives Φ base defs' avail (K1.imp P1) ((k + 1) * ((qlen + 1) * (550 * S)) + 8 * S) := by
          refine (qef_imp_trans hK1_H ih1 hmK1 hmH' hmP1).mono (fun _ hx => hx) ?_
          have k5 : 5 * (schemaMaxTree * (H.formSize + d1.formSize + 10)) ≤ 5 * S :=
            sch_k_le 5 5 _ M (Nat.le_refl _) (by dsimp only [M, d1]; simp [PForm.formSize]; omega)
          have k3 := sch_k_le 3 3 (max K1.formSize (max H.formSize P1.formSize) + 1) M (Nat.le_refl _) (by
            dsimp only [M, qlen]; omega)
          rw [← hS] at k3
          rw [← hS]; dsimp only [P1, A, d0, qlen] at k3 ⊢; omega
        have hfin := qef_and_curry (qef_mp_under (qef_and_curry hK_an hmK1 hmP1 hmAn) hK1_P1 hmK1 hmP1 hmAn)
          hmH' hmd1 hmAn
        refine hfin.mono (fun _ hx => hx) ?_
        have k1 := sch_k_le 20 20 (K1.formSize + P1.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
          dsimp only [M, qlen]; rw [formSize_neg]; omega)
        have k2 := sch_k_le 3 3 (max K1.formSize (max P1.formSize A.neg.formSize) + 1) M (Nat.le_refl _) (by
          dsimp only [M, qlen]; rw [formSize_neg]; omega)
        have k3 := sch_k_le 20 20 (H.formSize + d1.formSize + A.neg.formSize + 10) M (Nat.le_refl _) (by
          dsimp only [M, qlen]; rw [hsd1, formSize_neg]; omega)
        rw [← hS] at k1 k2 k3
        have hstep_b : (qlen + 1) * (15 * S) + 490 * S ≤ (qlen + 1) * (550 * S) := by
          have h1 : 490 * S ≤ (qlen + 1) * (490 * S) := cs24_le_add_one_mul _ qlen
          have hsum : (qlen + 1) * (550 * S) = (qlen + 1) * (15 * S) + (qlen + 1) * (535 * S) := by ring
          have h2 : (qlen + 1) * (490 * S) ≤ (qlen + 1) * (535 * S) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega))
          omega
        have htot : (k + 1 + 1) * ((qlen + 1) * (550 * S)) =
            (k + 1) * ((qlen + 1) * (550 * S)) + (qlen + 1) * (550 * S) := by
          rw [Nat.add_mul, Nat.one_mul]
        dsimp only [K1, P1, A, d1, qlen] at k1 k2 k3 hstep_b htot ⊢
        rw [← hS]; omega
      · have hgt := (qef_res_gt_eq_dif_step (avail := avail) τ ξ σ H hmH hvalid' hk_lt hlt).2
        have htr := qef_imp_trans_under (qef_iff_mp_under hgt hmH' hmd1 hmd0) ih1 hmH' hmd1 hmd0 hmAn
        refine htr.mono (fun _ hx => hx) ?_
        have k0 := sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
        have k5 := sch_k_le 5 5 (max H.formSize (2 * d1.formSize + 2 * d0.formSize + 8) + 1) M
          (Nat.le_refl _) (by dsimp only [M, d1, d0]; simp [PForm.formSize]; omega)
        have k36 := sch_k_le 36 36 (H.formSize + d1.formSize + d0.formSize + A.neg.formSize + 15) M
          (Nat.le_refl _) (by dsimp only [M, d1, d0, qlen]; rw [formSize_neg]; simp [PForm.formSize]; omega)
        rw [← hS] at k0 k5 k36
        have h44 : 44 * S ≤ (qlen + 1) * (550 * S) :=
          Nat.le_trans (Nat.mul_le_mul_right S (by omega)) (cs24_le_add_one_mul _ qlen)
        have htot : (k + 1 + 1) * ((qlen + 1) * (550 * S)) =
            (k + 1) * ((qlen + 1) * (550 * S)) + (qlen + 1) * (550 * S) := by
          rw [Nat.add_mul, Nat.one_mul]
        dsimp only [A, d1, d0, base0] at k0 k5 k36 ⊢
        simp only [PForm.formSize] at k5 k36 ⊢
        change _ + (k + 1) * ((qlen + 1) * (550 * S)) + _ ≤ (k + 1 + 1) * ((qlen + 1) * (550 * S))
        omega

/-- Positivity of `schemaMaxTree`. -/
theorem cs24_sch_pos : 0 < schemaMaxTree := sch_pos

/-- Monotonicity of `schemaMaxTree * ·`. -/
theorem cs24_sch_mul_le {a b : Nat} (h : a ≤ b) : schemaMaxTree * a ≤ schemaMaxTree * b :=
  sch_mul_le h

/-- Scaled schema cost monotonicity `k1 * (schemaMaxTree * a) ≤ k2 * (schemaMaxTree * b)`. -/
theorem cs24_sch_k_le (k1 k2 a b : Nat) (hk : k1 ≤ k2) (hab : a ≤ b) :
    k1 * (schemaMaxTree * a) ≤ k2 * (schemaMaxTree * b) :=
  sch_k_le k1 k2 a b hk hab

/-- Any natural `m` is bounded by `(n + 1) * m`. -/
theorem cs24_le_add_one_mul_pub (m n : Nat) : m ≤ (n + 1) * m :=
  cs24_le_add_one_mul m n

/-- List append indexing at `a.length + k` yields `b[k]`. -/
theorem cs24_getElem_append_add {α : Type*} (a b : List α) {k : Nat} (hk : k < b.length) :
    GetElem.getElem (a ++ b) (a.length + k) (by rw [List.length_append]; omega) = b[k] :=
  getElem_append_add a b hk

/-- `irmLookup` over appended annotation lists combines via `Option.or`. -/
theorem cs24_irmLookup_append_some_none (τ₁ τ₂ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (τ₁ ++ τ₂) u = (irmLookup τ₁ u).or (irmLookup τ₂ u) :=
  irmLookup_append_some_none

/-- Under `irmCanonAnnot P v α`, any variable with `levelOf P v ≤ levelOf P u` maps to `none`. -/
theorem cs24_irmLookup_irmCanonAnnot_ge {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (α : List (Nat × LDPol)) {v u : Nat} (hge : levelOf P v ≤ levelOf P u) :
    irmLookup (irmCanonAnnot P v α) u = none := by
  rw [irmLookup_irmCanonAnnot P hnodup v u α]
  have hf : decide (levelOf P u < levelOf P v) = false := decide_eq_false (by omega)
  simp [hf]

/-- Under `irmCanonAnnot P v α`, universal variables strictly below `v` retain `irmLookup α u`. -/
theorem cs24_irmLookup_irmCanonAnnot_lt_u {P : Prefix} (hnodup : (P.map Prod.snd).Nodup)
    (α : List (Nat × LDPol)) {v u : Nat} (hu : quantOf P u = some .univ)
    (hlt : levelOf P u < levelOf P v) :
    irmLookup (irmCanonAnnot P v α) u = irmLookup α u := by
  rw [irmLookup_irmCanonAnnot P hnodup v u α]
  have hu' : isUnivVar P u = true := by simp [isUnivVar, hu]
  simp [hu', hlt]

/-- Currying `((H.and A).imp B)` to `(H.imp (A.imp B))` inside `QEFDerives`. -/
theorem cs24_qef_and_curry {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail ((H.and A).imp B) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp B))
      (c + 20 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 10))) :=
  qef_and_curry h hmH hmA hmB

/-- Lookup over `irmBoolAnnot τ` yields `some (.pos / .neg)` iff `τ` assigns `u`. -/
theorem cs24_irmLookup_irmBoolAnnot_find (τ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot τ) u =
      Option.map (fun b => if b then LDPol.pos else LDPol.neg)
        (Option.map Prod.snd (τ.find? (fun p => p.1 == u))) := by
  induction τ with
  | nil => simp [irmBoolAnnot, irmLookup]
  | cons p ps ih =>
      rcases p with ⟨w, b⟩
      simp only [irmBoolAnnot, List.map_cons, irmLookup, List.find?]
      cases hwu : (w == u)
      · exact ih
      · cases b <;> rfl

/-- Domain disjointness consequences of `irmResolveDomainsOK P v τ ξ σ = true`. -/
theorem cs24_irmResolveDomainsOK_props {P : Prefix} {v u : Nat}
    {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hdok : irmResolveDomainsOK P v τ ξ σ = true) :
    (ξ = irmCanonAnnot P v ξ ∧ σ = irmCanonAnnot P v σ ∧ τ = canonAnnot P v τ) ∧
    ((irmLookup (irmBoolAnnot τ) u).isSome → irmLookup ξ u = none ∧ irmLookup σ u = none) ∧
    ((irmLookup ξ u).isSome → irmLookup (irmBoolAnnot τ) u = none ∧ irmLookup σ u = none) ∧
    ((irmLookup σ u).isSome → irmLookup (irmBoolAnnot τ) u = none ∧ irmLookup ξ u = none) ∧
    ((irmLookup (irmBoolAnnot τ) u).isSome → ∃ b : Bool, irmLookup (irmBoolAnnot τ) u =
      some (if b then .pos else .neg)) := by
  dsimp only [irmResolveDomainsOK] at hdok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdok
  obtain ⟨⟨⟨⟨hτ_can, hξ_can⟩, hσ_can⟩, hτ_disj⟩, hξ_disj⟩ := hdok
  have hdisj_τξσ : ∀ {q : LDPol}, irmLookup (irmBoolAnnot τ) u = some q →
      irmLookup ξ u = none ∧ irmLookup σ u = none := by
    intro q hq
    rw [cs24_irmLookup_irmBoolAnnot_find] at hq
    cases hf : τ.find? (fun p => p.1 == u) with
    | none => simp [hf] at hq
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hp1 : p.1 = u := eq_of_beq (by simpa using List.find?_some hf)
        have hp := hτ_disj p hmem
        simp only [Option.isNone_iff_eq_none, hp1] at hp
        exact hp
  have hdisj_ξσ : ∀ {q : LDPol}, irmLookup ξ u = some q → irmLookup σ u = none := by
    intro q hq
    dsimp only [irmLookup] at hq
    cases hf : ξ.find? (fun p => p.1 == u) with
    | none => simp [hf] at hq
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hp1 : p.1 = u := eq_of_beq (by simpa using List.find?_some hf)
        have hp := hξ_disj p hmem
        rw [hp1, Option.isNone_iff_eq_none] at hp
        exact hp
  refine ⟨⟨hξ_can, hσ_can, hτ_can⟩, ?_, ?_, ?_, ?_⟩
  · intro hs; rcases Option.isSome_iff_exists.mp hs with ⟨q, hq⟩; exact hdisj_τξσ hq
  · intro hs; rcases Option.isSome_iff_exists.mp hs with ⟨q, hq⟩
    refine ⟨?_, hdisj_ξσ hq⟩
    cases ht : irmLookup (irmBoolAnnot τ) u with
    | none => rfl
    | some qt => exact False.elim (by have := (hdisj_τξσ ht).1; rw [hq] at this; cases this)
  · intro hs; rcases Option.isSome_iff_exists.mp hs with ⟨q, hq⟩
    refine ⟨?_, ?_⟩
    · cases ht : irmLookup (irmBoolAnnot τ) u with
      | none => rfl
      | some qt => exact False.elim (by have := (hdisj_τξσ ht).2; rw [hq] at this; cases this)
    · cases hx : irmLookup ξ u with
      | none => rfl
      | some qx => exact False.elim (by have := hdisj_ξσ hx; rw [hq] at this; cases this)
  · intro hs
    rw [cs24_irmLookup_irmBoolAnnot_find] at hs ⊢
    cases hf : τ.find? (fun p => p.1 == u) with
    | none => rw [hf] at hs; cases hs
    | some p => exact ⟨p.2, rfl⟩

/-- Weakening under `H`: from `H → B` derive `H → (A → B)` without quadratic `H.formSize`. -/
theorem cs24_qef_imp_const_under {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat}
    (h : QEFDerives Φ base defs avail (H.imp B) c)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (A.imp B))
      (c + 12 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 15))) := by
  let K := A.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmA, hmH⟩
  have hsK : K.formSize = A.formSize + H.formSize + 5 := by rw [formSize_and]
  have hK_H := qef_and_right_under
    (qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK) hmK hmA hmH
  have hK_B := qef_imp_trans hK_H h hmK hmH hmB
  refine (qef_and_curry_rev hK_B hmA hmH hmB).mono (fun _ hx => hx) ?_
  let M := H.formSize + A.formSize + B.formSize + 15
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have k1 := cs24_sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; omega)
  have k4 := cs24_sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k3 := cs24_sch_k_le 3 3 (max K.formSize (max H.formSize B.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k2 := cs24_sch_k_le 2 2 (max A.formSize (max H.formSize B.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; omega)
  rw [← hS] at k1 k4 k3 k2
  have hgoal : schemaMaxTree * (H.formSize + A.formSize + B.formSize + 15) = S := rfl
  rw [hgoal]; omega

/-- Contraposition to negation under `H`: from `H → (A → B)` and `H → ¬B`, derive `H → ¬A`. -/
theorem cs24_qef_contrapose_bot {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c1 c2 : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp B.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp A.neg)
      (c1 + c2 + 44 * (schemaMaxTree * (H.formSize + A.formSize + B.formSize + 15))) := by
  let K := A.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by
    rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmA, hmH⟩
  have hsK : K.formSize = A.formSize + H.formSize + 5 := by rw [formSize_and]
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_A := qef_and_left_under hK_ref hmK hmA hmH
  have hK_H := qef_and_right_under hK_ref hmK hmA hmH
  have hmAB : (A.imp B).maxVarSucc ≤ base + defs.length := by
    simp only [PForm.maxVarSucc, Nat.max_le]; exact ⟨hmA, hmB⟩
  have hmBn : B.neg.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_neg]; exact hmB
  have hK_B := qef_mp_under (qef_imp_trans hK_H h1 hmK hmH hmAB) hK_A hmK hmA hmB
  have hK_Bn := qef_imp_trans hK_H h2 hmK hmH hmBn
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs.length := by
    rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hs_bot : PForm.bot.formSize = 1 := rfl
  have hK_bot := qef_ex_falso_under hK_B hK_Bn hmK hmB hm_bot
  refine (qef_and_curry_rev hK_bot hmA hmH hm_bot).mono (fun _ hx => hx) ?_
  let M := H.formSize + A.formSize + B.formSize + 15
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have k1 := cs24_sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; omega)
  have k4 := cs24_sch_k_le 4 4 (max K.formSize (A.formSize + H.formSize + 6) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k3a := cs24_sch_k_le 3 3 (max K.formSize (max H.formSize (A.imp B).formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; simp only [PForm.formSize]; rw [hsK]; omega)
  have k3b := cs24_sch_k_le 3 3 (max K.formSize (max A.formSize B.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k3c := cs24_sch_k_le 3 3 (max K.formSize (max H.formSize B.neg.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK, formSize_neg]; omega)
  have k16 := cs24_sch_k_le 16 16 (max K.formSize (B.formSize + PForm.bot.formSize + 6) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; rw [hsK, hs_bot]; omega)
  have k2 := cs24_sch_k_le 2 2 (max A.formSize (max H.formSize PForm.bot.formSize) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; rw [hs_bot]; omega)
  have hgoal : schemaMaxTree * (H.formSize + A.formSize + B.formSize + 15) = S := rfl
  rw [hgoal]; omega

/-- From `H → ¬(ite c t e)` and `H → c`, derive `H → ¬t`. -/
theorem cs24_qef_ite_neg_left {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat}
    (h_nit : QEFDerives Φ base defs avail (H.imp (PForm.iteForm c t e).neg) c1)
    (hc : QEFDerives Φ base defs avail (H.imp c) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length)
    (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp t.neg)
      (c1 + c2 + 86 * (schemaMaxTree * (H.formSize + 2 * c.formSize + 2 * t.formSize + e.formSize + 25))) := by
  let it := PForm.iteForm c t e
  have hmit : it.maxVarSucc ≤ base + defs.length := by
    rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hmc, Nat.max_le.mpr ⟨hmt, hme⟩⟩
  let K := t.and H
  have hmK : K.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hmt, hmH⟩
  have hsK : K.formSize = t.formSize + H.formSize + 5 := by rw [formSize_and]
  have hK_ref := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) K hmK
  have hK_t := qef_and_left_under hK_ref hmK hmt hmH
  have hK_H := qef_and_right_under hK_ref hmK hmt hmH
  have hK_c := qef_imp_trans hK_H hc hmK hmH hmc
  have hK_it := qef_ite_mpr_true hK_c hK_t hmK hmc hmt hme
  have hH_t_it := qef_and_curry_rev hK_it hmt hmH hmit
  refine (cs24_qef_contrapose_bot hH_t_it h_nit hmH hmt hmit).mono (fun _ hx => hx) ?_
  let M := H.formSize + 2 * c.formSize + 2 * t.formSize + e.formSize + 25
  let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have hsit : it.formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 10 := by
    dsimp only [it, PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize]; rw [formSize_neg]; omega
  have k1 := cs24_sch_k_le 1 1 (K.formSize + 1) M (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; omega)
  have k4 := cs24_sch_k_le 4 4 (max K.formSize (t.formSize + H.formSize + 6) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k3 := cs24_sch_k_le 3 3 (max K.formSize (max H.formSize c.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hsK]; omega)
  have k25 := cs24_sch_k_le 25 25 (max K.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; rw [hsK]; omega)
  have k2 := cs24_sch_k_le 2 2 (max t.formSize (max H.formSize it.formSize) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; omega)
  have k40 := cs24_sch_k_le 44 44 (H.formSize + t.formSize + it.formSize + 15) M (Nat.le_refl _)
    (by dsimp only [M]; omega)
  dsimp only [it] at k2 k40
  rw [← hS] at k1 k4 k3 k25 k2 k40
  have hgoal : schemaMaxTree * (H.formSize + 2 * c.formSize + 2 * t.formSize + e.formSize + 25) = S := rfl
  rw [hgoal]; omega

/-- Shared bounds on `okL` and `okR` in `resStepQuad` at index `k < m` when `u_k < v`. -/
theorem cs24_res_ok_bounds {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
    okL.maxVarSucc ≤ base + defs'.length ∧ okR.maxVarSucc ≤ base + defs'.length ∧
      okL.formSize ≤ 140 ∧ okR.formSize ≤ 140 := by
  intro base0 defs' u okL okR
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * (univVarsAsc Φ).length :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hit : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.1 =
      PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hj2 : defs.length + (2 + 4 * k + 2) < defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hm_it := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 2)) hj2
  have hg_E : defs'[defs.length + (2 + 4 * k + 2)]'hj2 =
      PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot := by
    dsimp only [defs']; rw [cs24_getElem_append_add defs _ (by rw [hlen]; omega)]
    rw [(resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).2.2.1, hit]
  rw [hg_E, maxVarSucc_iteForm, maxVarSucc_and, Nat.max_le, Nat.max_le, Nat.max_le] at hm_it
  have hs_it : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).formSize ≤ 140 := by
    rw [← hit]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u).2.2.1
  dsimp only [PForm.iteForm] at hs_it
  rw [formSize_and] at hs_it
  simp only [PForm.formSize, formSize_neg] at hs_it
  rw [formSize_and] at hs_it
  exact ⟨Nat.le_trans hm_it.2.1.1 (by dsimp only [defs']; rw [List.length_append, hlen]; omega),
    Nat.le_trans hm_it.2.1.2 (by dsimp only [defs']; rw [List.length_append, hlen]; omega), by omega, by omega⟩

/-- If `¬(u_k < v)`, then `(eq_k ↔ eq_m) ∧ (dif_k ↔ dif_m)` by prefix monotonicity. -/
theorem cs24_res_gt_eq_dif_chain {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hnlt : ¬ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let m := (univVarsAsc Φ).length
    QEFDerives Φ base defs' avail
      (H.imp ((PForm.var (resEqVar base0 k)).iff (PForm.var (resEqVar base0 m))))
      ((m - k + 1) * (200 * (schemaMaxTree * (H.formSize + 300)))) ∧
    QEFDerives Φ base defs' avail
      (H.imp ((PForm.var (resDifVar base0 k)).iff (PForm.var (resDifVar base0 m))))
      ((m - k + 1) * (200 * (schemaMaxTree * (H.formSize + 300)))) := by
  refine qef_res_gt_eq_dif_iff (avail := avail) τ ξ σ H hmH hvalid' (Nat.le_of_lt hk) ?_
  intro j hkj hj hlt
  have hle := univVarsAsc_mono Φ hk hj hkj
  exact hnlt (Nat.lt_of_le_of_lt hle hlt)

/-- Under `eq_k` and `eq_{k+1}` when `u_k < v`, both `okL` and `okR` hold. -/
theorem cs24_res_lt_okLR_of_eq {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v)
    {c0 c1 : Nat}
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resEqVar (base + defs.length) k))) c0)
    (heq1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resEqVar (base + defs.length) (k + 1)))) c1) :
    let base0 := base + defs.length
    let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
    QEFDerives Φ base defs' avail (H.imp okL) (c0 + c1 + 40 * (schemaMaxTree * (H.formSize + 350))) ∧
    QEFDerives Φ base defs' avail (H.imp okR) (c0 + c1 + 40 * (schemaMaxTree * (H.formSize + 350))) := by
  intro base0 defs' u okL okR
  let m := (univVarsAsc Φ).length
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * m :=
    resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  obtain ⟨hm_okL, hm_okR, hs_okL0, hs_okR0⟩ := cs24_res_ok_bounds τ ξ σ hvalid' hk hlt
  have hs_okL : okL.formSize ≤ 140 := hs_okL0
  have hs_okR : okR.formSize ≤ 140 := hs_okR0
  have hme0 : (PForm.var (resEqVar base0 k)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have := cs24_resEqVar_lt (base0 := base0) (m := m) (k := k) (Nat.le_of_lt hk); dsimp only [base0] at this ⊢; omega
  have hme1 : (PForm.var (resEqVar base0 (k + 1))).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have := cs24_resEqVar_lt (base0 := base0) (m := m) (k := k + 1) hk; dsimp only [base0] at this ⊢; omega
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hm_ok : (okL.and okR).maxVarSucc ≤ base + defs'.length := by
    rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hm_okL, hm_okR⟩
  have hm_it : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).maxVarSucc ≤
      base + defs'.length := by
    rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hme0, Nat.max_le.mpr ⟨hm_ok, hm_bot⟩⟩
  have hit : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.1 =
      PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hq := hit ▸ (qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk).2.2.1
  have hmp := qef_mp_under (qef_iff_mp_under hq hmH' hme1 hm_it) heq1 hmH' hme1 hm_it
  have h_ok := qef_ite_mp_true hmp heq0 hmH' hme0 hm_ok hm_bot
  have hL := qef_and_left_under h_ok hmH' hm_okL hm_okR
  have hR := qef_and_right_under h_ok hmH' hm_okL hm_okR
  let M := H.formSize + 350; let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have hse0 : (PForm.var (resEqVar base0 k)).formSize = 1 := rfl
  have hse1 : (PForm.var (resEqVar base0 (k + 1))).formSize = 1 := rfl
  have hsbot : PForm.bot.formSize = 1 := rfl
  have hsok : (okL.and okR).formSize ≤ 285 := by rw [formSize_and]; omega
  have hsit : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).formSize ≤ 140 := by
    rw [← hit]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u).2.2.1
  have k3a := cs24_sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp only [M]; omega)
  have k5 := cs24_sch_k_le 5 5 (max H.formSize (2 * (PForm.var (resEqVar base0 (k + 1))).formSize +
    2 * (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).formSize + 8) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; rw [hse1]; omega)
  have k3b := cs24_sch_k_le 3 3 (max H.formSize (max (PForm.var (resEqVar base0 (k + 1))).formSize
    (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).formSize) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; rw [hse1]; omega)
  have k12 := cs24_sch_k_le 12 12 (max H.formSize (2 * (PForm.var (resEqVar base0 k)).formSize +
    (okL.and okR).formSize + PForm.bot.formSize + 15) + 1) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hse0, hsbot]; omega)
  have k4 := cs24_sch_k_le 4 4 (max H.formSize (okL.formSize + okR.formSize + 6) + 1) M
    (Nat.le_refl _) (by dsimp only [M]; omega)
  rw [← hS] at k3a k5 k3b k12 k4
  have hgoal : schemaMaxTree * (H.formSize + 350) = S := rfl
  refine ⟨hL.mono (fun _ hx => hx) (by dsimp only [base0] at k3a k5 k3b k12 k4 ⊢; rw [hgoal]; omega),
    hR.mono (fun _ hx => hx) (by dsimp only [base0] at k3a k5 k3b k12 k4 ⊢; rw [hgoal]; omega)⟩

private theorem cs24_listFormSize_flattenPairs_le (ps : List (PForm × PForm)) (B : Nat)
    (h : ∀ p ∈ ps, p.1.formSize ≤ B ∧ p.2.formSize ≤ B) :
    PForm.listFormSize (flattenPairs ps) ≤ 2 * B * ps.length := by
  induction ps with
  | nil => simp [flattenPairs, PForm.listFormSize]
  | cons p rest ih =>
      have hp := h p (by simp); have hrest := ih fun q hq => h q (by simp [hq])
      simp only [flattenPairs, PForm.listFormSize, List.map_cons, List.sum_cons, List.length_cons] at hrest ⊢
      have hmul : 2 * B * (rest.length + 1) = 2 * B + 2 * B * rest.length := by ring
      omega

/-- Formula-size bound for `axiomPolicyDefs`: at most `6 * Φ.qprefix.length`. -/
theorem axiomPolicyDefs_listFormSize_le (Φ : PCNF) (ξ : List (Nat × Bool)) :
    PForm.listFormSize (axiomPolicyDefs Φ ξ) ≤ 6 * Φ.qprefix.length := by
  have hle : PForm.listFormSize (flattenPairs (axiomPolicyPairs Φ ξ)) ≤ 2 * 3 * (axiomPolicyPairs Φ ξ).length := by
    refine cs24_listFormSize_flattenPairs_le _ 3 fun p hp => ?_
    dsimp only [axiomPolicyPairs] at hp; rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    cases irLookup ξ u with
    | none => simp [PForm.formSize] | some b => cases b <;> simp [boolPForm, PForm.top, PForm.formSize]
  have hlen : (axiomPolicyPairs Φ ξ).length ≤ Φ.qprefix.length := by
    dsimp only [axiomPolicyPairs]; rw [List.length_map]; exact univVarsAsc_length_le Φ
  dsimp only [axiomPolicyDefs]; omega

/-- Formula-size bound for `instLDPolicyDefs`: at most `32 * Φ.qprefix.length`. -/
theorem instLDPolicyDefs_listFormSize_le (Φ : PCNF) (P₀ : PolicyVars) (σ : List (Nat × LDPol)) :
    PForm.listFormSize (instLDPolicyDefs Φ P₀ σ) ≤ 32 * Φ.qprefix.length := by
  have hle : PForm.listFormSize (flattenPairs (instLDPolicyPairs Φ P₀ σ)) ≤
      2 * 16 * (instLDPolicyPairs Φ P₀ σ).length := by
    refine cs24_listFormSize_flattenPairs_le _ 16 fun p hp => ?_
    dsimp only [instLDPolicyPairs] at hp; rcases List.mem_map.mp hp with ⟨⟨u, i⟩, _, rfl⟩; dsimp only [instLDPair]
    have hite (e : PForm) (he : e.formSize ≤ 3) :
        (PForm.iteForm (PForm.var (P₀.setAt i)) (PForm.var (P₀.valAt i)) e).formSize ≤ 16 := by
      dsimp only [PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize, formSize_neg]; omega
    cases irmLookup σ u with
    | none => simp [PForm.formSize]
    | some pol => cases pol <;> first
        | exact ⟨by simp [PForm.top, PForm.formSize], hite PForm.bot (by simp [PForm.formSize])⟩
        | exact ⟨by simp [PForm.top, PForm.formSize], hite PForm.top (by simp [PForm.top, PForm.formSize])⟩
  have hlen : (instLDPolicyPairs Φ P₀ σ).length ≤ Φ.qprefix.length := by
    dsimp only [instLDPolicyPairs]; rw [List.length_map, List.length_zipIdx]; exact univVarsAsc_length_le Φ
  dsimp only [instLDPolicyDefs]; omega

private theorem cs24_foldl_length_le {α : Type*} (w : α → Nat) (hw : ∀ x, 1 ≤ w x) (xs : List α) (init : Nat) :
    init + xs.length ≤ xs.foldl (fun acc x => acc + w x) init := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      have hx := hw x; have h := ih (init + w x); simp only [List.foldl_cons, List.length_cons] at h ⊢; omega

/-- Step-list length of `π : IRMCalcProof Φ` is bounded by `irmProofSymSize π`. -/
theorem cs24_steps_length_le_irmProofSymSize {Φ : PCNF} (π : IRMCalcProof Φ) :
    π.steps.length ≤ irmProofSymSize π := by
  have hw : ∀ s : IRMStep, 1 ≤ irmStepSymSize s := fun s => by cases s <;> dsimp only [irmStepSymSize] <;> omega
  have h := cs24_foldl_length_le irmStepSymSize hw π.steps 0; dsimp only [irmProofSymSize]; omega

/-- Lift an `IRLit` into `IRMLit` via Boolean polarity embedding. -/
def cs24LiftLit (l : IRLit) : IRMLit := ⟨l.var, l.sign, irmBoolAnnot l.annot⟩

/-- Lift an `IRClause` into `IRMClause`. -/
def cs24LiftClause (c : IRClause) : IRMClause := c.map cs24LiftLit

/-- Lift an `IRStep` into `IRMStep` with empty residual annotations on resolutions. -/
def cs24LiftStep : IRStep → IRMStep
  | .axiomClause raw c => .axiomClause raw (cs24LiftClause c)
  | .inst idx ξ c => .inst idx ξ (cs24LiftClause c)
  | .resolve v τ iL iR c => .resolve v τ [] [] iL iR (cs24LiftClause c)

private theorem cs24_irmBoolAnnot_inj {τ₁ τ₂ : List (Nat × Bool)}
    (h : irmBoolAnnot τ₁ = irmBoolAnnot τ₂) : τ₁ = τ₂ := by
  induction τ₁ generalizing τ₂ with
  | nil => cases τ₂ with | nil => rfl | cons _ _ => simp [irmBoolAnnot] at h
  | cons p r ih => cases τ₂ with
    | nil => simp [irmBoolAnnot] at h
    | cons q s =>
        simp only [irmBoolAnnot, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        have hb : p.2 = q.2 := by cases hbp : p.2 <;> cases hbq : q.2 <;> simp_all [ldPolOfBool]
        rw [Prod.ext h.1.1 hb, ih h.2]

private theorem cs24_liftLit_inj {l₁ l₂ : IRLit} (h : cs24LiftLit l₁ = cs24LiftLit l₂) : l₁ = l₂ := by
  cases l₁; cases l₂; simp only [cs24LiftLit, IRMLit.mk.injEq] at h
  rcases h with ⟨rfl, rfl, h3⟩; rw [cs24_irmBoolAnnot_inj h3]

private theorem cs24_irmCanonAnnot_loop_irmBoolAnnot (P R : Prefix) (x : Nat) (τ : List (Nat × Bool)) :
    R.filterMap (fun qu => if (qu.1 == Quant.univ && decide (levelOf P qu.2 < levelOf P x)) = true
        then Option.map (fun b => (qu.2, b)) (irmLookup (irmBoolAnnot τ) qu.2) else none) =
      irmBoolAnnot (R.filterMap (fun qu => if (qu.1 == Quant.univ && decide (levelOf P qu.2 < levelOf P x)) = true
        then Option.map (fun b => (qu.2, b)) (irLookup τ qu.2) else none)) := by
  induction R with
  | nil => rfl
  | cons qu rest ih => cases qu with | mk q u =>
      simp only [List.filterMap_cons]
      by_cases h : (q == Quant.univ && decide (levelOf P u < levelOf P x)) = true
      · simp only [h, ↓reduceIte]; rw [cs24_irmLookup_irmBoolAnnot, ih]
        cases irLookup τ u <;> simp [irmBoolAnnot]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]

private theorem cs24_irmCanonAnnot_irmBoolAnnot (P : Prefix) (x : Nat) (τ : List (Nat × Bool)) :
    irmCanonAnnot P x (irmBoolAnnot τ) = irmBoolAnnot (canonAnnot P x τ) :=
  cs24_irmCanonAnnot_loop_irmBoolAnnot P P x τ

private theorem cs24_irmCanonAnnot_nil (P : Prefix) (x : Nat) : irmCanonAnnot P x [] = [] := by
  dsimp only [irmCanonAnnot]; exact List.filterMap_eq_nil_iff.mpr fun qu _ => by split_ifs <;> simp [irmLookup]

private theorem cs24_irClauseWF_of_isValid {Φ : PCNF} {prev : List IRClause} {s : IRStep}
    (hv : s.isValid Φ prev = true) : irClauseWF Φ.qprefix s.clause = true := by
  cases s with
  | axiomClause _ _ | resolve _ _ _ _ _ => simp only [IRStep.isValid, Bool.and_eq_true] at hv; exact hv.1.2
  | inst _ _ _ => simp only [IRStep.isValid, Bool.and_eq_true] at hv; exact hv.1

/-- Lifting preserves validity of `IRStep` sequences into `IR(M)-calc`. -/
theorem cs24_irmStepsValid_lift (Φ : PCNF) (ss : List IRStep) : ∀ (prev : List IRClause),
    (∀ c ∈ prev, irClauseWF Φ.qprefix c = true) → irStepsValid Φ prev ss = true →
    irmStepsValid Φ (prev.map cs24LiftClause) (ss.map cs24LiftStep) = true := by
  induction ss with
  | nil => intro _ _ _; simp [irmStepsValid]
  | cons s rest ih =>
      intro prev hwf_prev hv; rw [irStepsValid, Bool.and_eq_true] at hv
      rw [List.map_cons, irmStepsValid, Bool.and_eq_true]
      have hs_cl : (cs24LiftStep s).clause = cs24LiftClause s.clause := by cases s <;> rfl
      have hs_wf := cs24_irClauseWF_of_isValid hv.1
      have hs_val : (cs24LiftStep s).isValid Φ (prev.map cs24LiftClause) = true := by
        have hwf : ∀ {c : IRClause}, irClauseWF Φ.qprefix c = true →
            irmClauseWF Φ.qprefix (cs24LiftClause c) = true := by
          intro c hc; simp only [irClauseWF, irmClauseWF, cs24LiftClause, List.all_map, List.all_eq_true,
            Function.comp_def, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
          exact fun l hl => ⟨(hc l hl).1, by simp [cs24LiftLit, cs24_irmCanonAnnot_irmBoolAnnot, ← (hc l hl).2]⟩
        have heq : ∀ {c₁ c₂ : IRClause}, irClauseEq c₁ c₂ = true →
            irmClauseEq (cs24LiftClause c₁) (cs24LiftClause c₂) = true := by
          intro c₁ c₂ h
          simp only [irClauseEq, irmClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
            cs24LiftClause] at h ⊢
          exact ⟨fun _ hy => by
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy; exact decide_eq_true (List.mem_map_of_mem (h.1 l hl)),
            fun _ hy => by
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy; exact decide_eq_true (List.mem_map_of_mem (h.2 l hl))⟩
        have hfil : ∀ (c : IRClause) (p : IRLit),
            cs24LiftClause (c.filter (· != p)) = (cs24LiftClause c).filter (· != cs24LiftLit p) := by
          intro c p; induction c with
          | nil => rfl
          | cons x xs ihf => cases hxp : (x != p) with
            | false =>
                have hx : x = p := by simpa using hxp
                subst hx; dsimp only [cs24LiftClause] at ihf ⊢; simp [ihf]
            | true =>
                have hne : x ≠ p := by simpa using hxp
                have hne2 : (cs24LiftLit x != cs24LiftLit p) = true :=
                  bne_iff_ne.mpr fun h => hne (cs24_liftLit_inj h)
                dsimp only [cs24LiftClause] at ihf ⊢; simp [hxp, hne2, ihf]
        have hinst_nil : ∀ {c : IRClause}, irClauseWF Φ.qprefix c = true →
            irmInstClauseLD Φ.qprefix [] (cs24LiftClause c) = cs24LiftClause c := by
          intro c hc; simp only [irClauseWF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
          dsimp only [irmInstClauseLD, cs24LiftClause]; rw [List.map_map]; refine List.map_congr_left fun l hl => ?_
          dsimp only [Function.comp_def, irmInstLitLD, irmInstAnnotLD, cs24LiftLit]
          rw [List.append_nil, cs24_irmCanonAnnot_irmBoolAnnot, ← (hc l hl).2]
        have hfil_wf : ∀ {c : IRClause} (p : IRLit), irClauseWF Φ.qprefix c = true →
            irClauseWF Φ.qprefix (c.filter (· != p)) = true := fun p hc => by
          simp only [irClauseWF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_filter] at hc ⊢
          exact fun l hl => hc l hl.1
        have hs := hv.1; cases s with
        | axiomClause raw c =>
            simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp only [cs24LiftStep, IRMStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hs.1.1, hwf hs.1.2⟩, ?_⟩
            cases hf : univLitsFalsifying Φ.qprefix raw with
            | none => rw [hf] at hs; simp at hs
            | some ξ => rw [hf] at hs; dsimp only
                        have hax : cs24LiftClause (irAxiomClause Φ.qprefix raw ξ) = irmAxiomClause Φ.qprefix raw ξ := by
                          dsimp only [cs24LiftClause, irAxiomClause, irmAxiomClause]; rw [List.map_map]
                          refine List.map_congr_left fun l _ => ?_
                          dsimp only [Function.comp_def, cs24LiftLit]; rw [cs24_irmCanonAnnot_irmBoolAnnot]
                        rw [← hax]; exact heq hs.2
        | inst idx ξ c =>
            simp only [IRStep.isValid, Bool.and_eq_true] at hs
            simp only [cs24LiftStep, IRMStep.isValid, Bool.and_eq_true, List.getElem?_map]; refine ⟨hwf hs.1, ?_⟩
            cases hg : prev[idx]? with
            | none => rw [hg] at hs; simp at hs
            | some c₀ => rw [hg] at hs; dsimp only [Option.map]
                         have hin : cs24LiftClause (irInstClause Φ.qprefix ξ c₀) =
                             irmInstClause Φ.qprefix ξ (cs24LiftClause c₀) := by
                           dsimp only [cs24LiftClause, irInstClause, irmInstClause]; rw [List.map_map, List.map_map]
                           refine List.map_congr_left fun l _ => ?_
                           dsimp only [Function.comp_def, cs24LiftLit, irInstLit, irmInstLit, irInstAnnot, irmInstAnnot]
                           have hca := cs24_irmCanonAnnot_irmBoolAnnot Φ.qprefix l.var (l.annot ++ ξ)
                           dsimp only [irmBoolAnnot] at hca ⊢; rw [List.map_append] at hca
                           exact congrArg (IRMLit.mk l.var l.sign) hca.symm
                         rw [← hin]; exact heq hs.2
        | resolve v τ iL iR c =>
            simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hdom : irmResolveDomainsOK Φ.qprefix v τ [] [] = true := by
              simp [irmResolveDomainsOK, hs.1.1.2.symm, cs24_irmCanonAnnot_nil, irmLookup]
            simp only [cs24LiftStep, IRMStep.isValid, Bool.and_eq_true, List.getElem?_map]
            refine ⟨⟨⟨hs.1.1.1, hdom⟩, hwf hs.1.2⟩, ?_⟩
            cases hgL : prev[iL]? with
            | none => rw [hgL] at hs; simp at hs
            | some cL => cases hgR : prev[iR]? with
              | none => rw [hgL, hgR] at hs; simp at hs
              | some cR =>
                  rw [hgL, hgR] at hs; dsimp only [Option.map]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
                  have hτ : irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ []) = irmBoolAnnot τ := by
                    rw [List.append_nil, cs24_irmCanonAnnot_irmBoolAnnot, ← hs.1.1.2]
                  have hres : irmInstClauseLD Φ.qprefix [] ((cs24LiftClause cL).filter
                      (· != ⟨v, true, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ [])⟩)) ++
                      irmInstClauseLD Φ.qprefix [] ((cs24LiftClause cR).filter
                      (· != ⟨v, false, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ [])⟩)) =
                      cs24LiftClause (cL.filter (· != ⟨v, true, τ⟩) ++ cR.filter (· != ⟨v, false, τ⟩)) := by
                    rw [hτ]
                    change irmInstClauseLD Φ.qprefix []
                        ((cs24LiftClause cL).filter (· != cs24LiftLit ⟨v, true, τ⟩)) ++
                      irmInstClauseLD Φ.qprefix []
                        ((cs24LiftClause cR).filter (· != cs24LiftLit ⟨v, false, τ⟩)) = _
                    rw [← hfil cL ⟨v, true, τ⟩, ← hfil cR ⟨v, false, τ⟩,
                      hinst_nil (hfil_wf ⟨v, true, τ⟩ (hwf_prev cL (List.mem_of_getElem? hgL))),
                      hinst_nil (hfil_wf ⟨v, false, τ⟩ (hwf_prev cR (List.mem_of_getElem? hgR)))]
                    simp [cs24LiftClause, List.map_append]
                  refine ⟨⟨?_, ?_⟩, hres ▸ heq hs.2.2⟩
                  · rw [hτ]; exact List.mem_map_of_mem hs.2.1.1
                  · rw [hτ]; exact List.mem_map_of_mem hs.2.1.2
      refine ⟨hs_val, ?_⟩; simp only [hs_cl, ← List.map_singleton, ← List.map_append]
      exact ih (prev ++ [s.clause]) (fun c hc =>
        (List.mem_append.mp hc).elim (hwf_prev c) (fun h => (List.mem_singleton.mp h) ▸ hs_wf)) hv.2

/-- Lift an `IRCalcProof Φ` into `IRMCalcProof Φ` preserving symbol size. -/
def cs24LiftProof {Φ : PCNF} (π : IRCalcProof Φ) : IRMCalcProof Φ where
  steps := π.steps.map cs24LiftStep; nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  valid := cs24_irmStepsValid_lift Φ π.steps [] (fun _ h => nomatch h) π.valid
  concludes_empty := by
    have hcl : ∀ s, (cs24LiftStep s).clause = cs24LiftClause s.clause := fun s => by cases s <;> rfl
    rw [List.getLast_map (fun h => π.nonempty (List.map_eq_nil_iff.mp h)), hcl, π.concludes_empty]; rfl

/-- Symbol size is strictly preserved by `cs24LiftProof`. -/
theorem irmProofSymSize_cs24LiftProof {Φ : PCNF} (π : IRCalcProof Φ) :
    irmProofSymSize (cs24LiftProof π) = irProofSymSize π := by
  have hcl : ∀ c : IRClause, irmClauseSymSize (cs24LiftClause c) = irClauseSymSize c := by
    intro c; dsimp only [irmClauseSymSize, irClauseSymSize, cs24LiftClause]; rw [List.foldl_map]
    congr 1; induction c using List.reverseRecOn with
    | nil => rfl | append_singleton _ _ _ => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        irmLitSymSize, irLitSymSize, cs24LiftLit, irmBoolAnnot, List.length_map]
  have hst : ∀ s : IRStep, irmStepSymSize (cs24LiftStep s) = irStepSymSize s := fun s => by
    cases s <;> simp [irmStepSymSize, irStepSymSize, cs24LiftStep, hcl]
  dsimp only [irmProofSymSize, irProofSymSize, cs24LiftProof]; rw [List.foldl_map]
  congr 1; induction π.steps using List.reverseRecOn with
  | nil => rfl | append_singleton _ _ _ => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hst]

end PNP.CS24IRAndExpansionSim
