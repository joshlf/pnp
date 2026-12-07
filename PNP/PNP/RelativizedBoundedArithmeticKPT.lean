import PNP.RelativizedBoundedArithmeticWitnessing

/-!
# Relativized KPT Witnessing, Stateful Oracle Adversaries & Proof Combinators (`PNP.RelativizedBoundedArithmeticKPT`)

This module extends `PNP.RelativizedBoundedArithmeticCore` and
`PNP.RelativizedBoundedArithmeticWitnessing` with three reusable engines powering the
unconditional relativized bounded arithmetic hierarchy separations in
`PNP.RelativizedBoundedArithmeticSeparations`:

1. **Section 1A — Relativized KPT (1991) Student–Teacher Witnessing**:
   - Defines `KPTTail`, `KPTGoalWitness`, `KPTRefutes`, and `KPTTail.Wins`, proving
     `pv1Alpha_kpt_witnessing_seq` and `pv1Alpha_kpt_witnessing` (extracting a constant-length
     list `[w₁, …, wₖ]` of `RelPV1Func` student strategies from any `PV1AlphaProof` or
     `PV1AlphaSeqProof` of a `∀Σ₂ᵇ(α)` statement).
2. **Section 1B — Stateful Adaptive Oracle Adversary Evaluator (`evalRelPV1Adv`)**:
   - Evaluates any `RelPV1Func` against an arbitrary stateful adversary step function while logging
     all `(query, answer)` pairs, proving `evalRelPV1Adv_eq_of_agree` and
     `evalRelPV1Adv_poly_bitLen`.
3. **Section 1C — Shared Term-Substitution Lemmas, Sequent Combinators & Adversary Primitives**:
   - Provides term-level substitution/renaming lemmas, `S¹₂(α)`/`T¹₂(α)` sequent combinators
     (`sepAx`, `sepBasicAx`, `sepMpAx`, `sepLeTrans`, `sepEqTrans`, `sepHalfOneEqZero`,
     `sepBitLenOneEqOne`, `sepOracleBitCases`), and finite-table oracle adversary utilities
     (`exists_poly_lt_two_pow`, `bitLen_two_pow_sub_one`, `assocOracle`).
-/
namespace PNP.RelativizedBoundedArithmetic

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

private theorem sq_succ_bound_rel (m : Nat) : m * m + 1 ≤ (m + 1) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-! ## Section 1A: Relativized KPT (1991) Student–Teacher Witnessing -/

/-- Pure `0`-query constant function `fun _ => n` in `RelPV1Func k`. -/
def relNatConstFn (k n : Nat) : RelPV1Func k :=
  if h0 : n = 0 then .zero k
  else if n % 2 = 0 then .comp .s0 (fun _ => relNatConstFn k (n / 2))
  else .comp .s1 (fun _ => relNatConstFn k (n / 2))
termination_by n
decreasing_by all_goals omega

/-- Evaluation of `relNatConstFn k n` returns `n` for every oracle `α` and input `xs`. -/
@[simp] theorem evalRelPV1_relNatConstFn (α : Oracle) (k n : Nat) (xs : Fin k → Nat) :
    evalRelPV1 α (relNatConstFn k n) xs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold relNatConstFn
      split_ifs with h0 hmod
      · subst h0; rfl
      · simp only [evalRelPV1_comp, evalRelPV1_s0]
        rw [ih (n / 2) (by omega)]; omega
      · simp only [evalRelPV1_comp, evalRelPV1_s1]
        rw [ih (n / 2) (by omega)]; omega

/-- Pure `0`-query function returning `1` iff `f xs = c` (`c : Nat`), else `0`. -/
def relEqConstBoolFn {k : Nat} (c : Nat) (f : RelPV1Func k) : RelPV1Func k :=
  .comp .eqB (relVec2 f (relNatConstFn k c))

/-- Evaluation of `relEqConstBoolFn c f`. -/
@[simp] theorem evalRelPV1_relEqConstBoolFn (α : Oracle) {k : Nat} (c : Nat)
    (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relEqConstBoolFn c f) xs = if evalRelPV1 α f xs = c then 1 else 0 := by
  rw [relEqConstBoolFn, evalRelPV1_comp, evalRelPV1_eqB]
  have h0 : relVec2 f (relNatConstFn k c) 0 = f := rfl
  have h1 : relVec2 f (relNatConstFn k c) 1 = relNatConstFn k c := rfl
  rw [h0, h1, evalRelPV1_relNatConstFn]

/-- Pure `RelPV1Func` table lookup replacing index `slotFn` with `table.getD idx fallback`. -/
def relSlotLookupAux {k : Nat} (fallback : RelPV1Func k) (slotFn : RelPV1Func k) :
    Nat → List Nat → RelPV1Func k
  | _, [] => fallback
  | idx, t :: ts =>
      relIteFn (relEqConstBoolFn idx slotFn) (relNatConstFn k t)
        (relSlotLookupAux fallback slotFn (idx + 1) ts)

private theorem evalRelPV1_relSlotLookupAux (α : Oracle) {k : Nat} (fallback slotFn : RelPV1Func k)
    (xs : Fin k → Nat) :
    ∀ (base : Nat) (ts : List Nat),
      evalRelPV1 α (relSlotLookupAux fallback slotFn base ts) xs =
        if base ≤ evalRelPV1 α slotFn xs ∧ evalRelPV1 α slotFn xs - base < ts.length
        then ts.getD (evalRelPV1 α slotFn xs - base) 0
        else evalRelPV1 α fallback xs
  | base, [] => by
      simp only [relSlotLookupAux, List.length_nil]
      split_ifs with h
      · exfalso; omega
      · rfl
  | base, t :: ts => by
      simp only [relSlotLookupAux, evalRelPV1_relIteFn, evalRelPV1_relEqConstBoolFn,
        evalRelPV1_relNatConstFn]
      have hih := evalRelPV1_relSlotLookupAux α fallback slotFn xs (base + 1) ts
      by_cases heq : evalRelPV1 α slotFn xs = base
      · have hpos : (if (if evalRelPV1 α slotFn xs = base then 1 else 0) = 0 then
            evalRelPV1 α (relSlotLookupAux fallback slotFn (base + 1) ts) xs else t) = t := by
          simp [heq]
        rw [hpos]
        simp only [heq, le_refl, Nat.sub_self, List.length_cons, Nat.zero_lt_succ, and_self,
          ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      · simp only [heq, ↓reduceIte, hih]
        by_cases hcond : base ≤ evalRelPV1 α slotFn xs ∧
            evalRelPV1 α slotFn xs - base < (t :: ts).length
        · have hlt : base + 1 ≤ evalRelPV1 α slotFn xs ∧
              evalRelPV1 α slotFn xs - (base + 1) < ts.length := by
            simp only [List.length_cons] at hcond; omega
          simp only [hcond, hlt]
          have hsub : evalRelPV1 α slotFn xs - base = (evalRelPV1 α slotFn xs - (base + 1)) + 1 := by
            omega
          rw [hsub, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ]
        · have hnot : ¬ (base + 1 ≤ evalRelPV1 α slotFn xs ∧
              evalRelPV1 α slotFn xs - (base + 1) < ts.length) := by
            simp only [List.length_cons] at hcond; omega
          simp only [hcond, hnot, ↓reduceIte]

/-- Map the slot coordinate `fstNat out` through lookup list `ts`, preserving `sndNat out`. -/
def relRemapPairSlot {k : Nat} (ts : List Nat) (outFn : RelPV1Func k) : RelPV1Func k :=
  relPairFn (relSlotLookupAux (relFstFn outFn) (relFstFn outFn) 0 ts) (relSndFn outFn)

/-- Evaluation of `relRemapPairSlot`: if `fstNat (eval outFn) < ts.length`, maps `fstNat` to
`ts.getD (fstNat ...) 0` while preserving `sndNat`. -/
theorem evalRelPV1_relRemapPairSlot (α : Oracle) {k : Nat} (ts : List Nat) (outFn : RelPV1Func k)
    (xs : Fin k → Nat) (hlt : fstNat (evalRelPV1 α outFn xs) < ts.length) :
    evalRelPV1 α (relRemapPairSlot ts outFn) xs =
      pairNat (ts.getD (fstNat (evalRelPV1 α outFn xs)) 0) (sndNat (evalRelPV1 α outFn xs)) := by
  rw [relRemapPairSlot, evalRelPV1_relPairFn, evalRelPV1_relSlotLookupAux]
  simp only [evalRelPV1_relFstFn, evalRelPV1_relSndFn, Nat.zero_le, Nat.sub_zero, hlt,
    and_self, ↓reduceIte]

/-- Find the first index `idx < Δ'.length` whose formula matches `φ` under `beqRelBussForm`. -/
def findFormulaIdx {ctx : Nat} (φ : RelBussForm ctx) : List (RelBussForm ctx) → Nat
  | [] => 0
  | δ :: Δ => if beqRelBussForm φ δ then 0 else findFormulaIdx φ Δ + 1

private theorem findFormulaIdx_spec {ctx : Nat} (φ : RelBussForm ctx) :
    ∀ {Δ : List (RelBussForm ctx)}, φ ∈ Δ →
      findFormulaIdx φ Δ < Δ.length ∧ Δ.getD (findFormulaIdx φ Δ) .bot = φ
  | [], hm => False.elim (List.not_mem_nil hm)
  | δ :: Δ, hm => by
      simp only [findFormulaIdx]
      split_ifs with heq
      · have hfeq := (beqRelBussForm_eq_true φ δ).mp heq
        subst hfeq
        exact ⟨Nat.zero_lt_succ _, rfl⟩
      · have hne : φ ≠ δ := fun he => heq ((beqRelBussForm_eq_true φ δ).mpr he)
        rcases List.mem_cons.mp hm with h1 | hm'
        · exact absurd h1 hne
        · have hih := findFormulaIdx_spec φ hm'
          refine ⟨Nat.add_lt_add_right hih.1 1, ?_⟩
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using hih.2

/-- Permutation lookup table mapping each position `i < Δ.length` to a matching index in `Δ'`. -/
def permSlotTable {ctx : Nat} (Δ Δ' : List (RelBussForm ctx)) : List Nat :=
  Δ.map (findFormulaIdx · Δ')

private theorem permSlotTable_spec {ctx : Nat} {Δ Δ' : List (RelBussForm ctx)} (hp : Δ.Perm Δ')
    {idx : Nat} (hlt : idx < Δ.length) :
    (permSlotTable Δ Δ').getD idx 0 < Δ'.length ∧
    Δ'.getD ((permSlotTable Δ Δ').getD idx 0) .bot = Δ.getD idx .bot := by
  have hmem : Δ[idx] ∈ Δ' := hp.mem_iff.mp (List.getElem_mem hlt)
  have hget : (permSlotTable Δ Δ').getD idx 0 = findFormulaIdx (Δ[idx]) Δ' := by
    simp only [permSlotTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  rw [hget]
  have hsp := findFormulaIdx_spec (Δ[idx]) hmem
  refine ⟨hsp.1, ?_⟩
  rw [hsp.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- Scan `Δ` for a true `Σ₀ᵇ(α)` formula, returning `pairNat idx 0` for the first satisfied slot. -/
def findTrueSigma0bFn {ctx : Nat} : Nat → List (RelBussForm ctx) → RelPV1Func ctx
  | _, [] => .zero ctx
  | idx, φ :: Δ =>
      if IsRelSigma0b φ then
        relIteFn (relSigma0bFunc φ) (relPairFn (relNatConstFn ctx idx) (.zero ctx))
          (findTrueSigma0bFn (idx + 1) Δ)
      else findTrueSigma0bFn (idx + 1) Δ

/-- `findTrueSigma0bFn` returns `(idx, 0)` with `idx < Δ.length`, `IsRelSigma0b (Δ.getD idx .bot)`,
and `RelSat α ρ (Δ.getD idx .bot)` whenever some `Σ₀ᵇ(α)` formula in `Δ` holds. -/
theorem findTrueSigma0bFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (base : Nat) (Δ : List (RelBussForm ctx)),
      (∃ δ ∈ Δ, IsRelSigma0b δ = true ∧ RelSat α ρ δ) →
      let out := evalRelPV1 α (findTrueSigma0bFn base Δ) ρ
      base ≤ fstNat out ∧
      fstNat out - base < Δ.length ∧
      IsRelSigma0b (Δ.getD (fstNat out - base) .bot) = true ∧
      RelSat α ρ (Δ.getD (fstNat out - base) .bot) ∧
      sndNat out = 0
  | _, [], ⟨_, hm, _⟩ => False.elim (List.not_mem_nil hm)
  | base, φ :: Δ, ⟨δ, hm, hδ0, hδs⟩ => by
      simp only [findTrueSigma0bFn]
      split_ifs with hφ0
      · simp only [evalRelPV1_relIteFn, evalRelPV1_relPairFn, evalRelPV1_relNatConstFn,
          evalRelPV1_zero]
        have hbd := evalRelPV1_relSigma0bFunc α ρ φ hφ0
        by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
        · simp only [hc, ↓reduceIte]
          have hnsat : ¬ RelSat α ρ φ := fun hs => by
            have h1 := hbd.2.mpr hs; omega
          have hex : ∃ δ' ∈ Δ, IsRelSigma0b δ' = true ∧ RelSat α ρ δ' := by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact absurd hδs hnsat
            · exact ⟨δ, hm', hδ0, hδs⟩
          have hih := findTrueSigma0bFn_spec α ρ (base + 1) Δ hex
          have hsub : fstNat (evalRelPV1 α (findTrueSigma0bFn (base + 1) Δ) ρ) - base =
              (fstNat (evalRelPV1 α (findTrueSigma0bFn (base + 1) Δ) ρ) - (base + 1)) + 1 := by
            omega
          refine ⟨by omega, ?_, ?_, ?_, hih.2.2.2.2⟩
          · rw [List.length_cons, hsub]; exact Nat.add_lt_add_right hih.2.1 1
          · rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            exact hih.2.2.1
          · rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            exact hih.2.2.2.1
        · have hval : (if evalRelPV1 α (relSigma0bFunc φ) ρ = 0 then
              evalRelPV1 α (findTrueSigma0bFn (base + 1) Δ) ρ else pairNat base 0) =
              pairNat base 0 := by
            simp only [hc, ↓reduceIte]
          rw [hval, fstNat_pairNat, sndNat_pairNat, Nat.sub_self]
          have hsat : RelSat α ρ φ := hbd.2.mp (by have := hbd.1; omega)
          exact ⟨le_refl _, Nat.zero_lt_succ _, hφ0, hsat, rfl⟩
      · have hex : ∃ δ' ∈ Δ, IsRelSigma0b δ' = true ∧ RelSat α ρ δ' := by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd hδ0 hφ0
          · exact ⟨δ, hm', hδ0, hδs⟩
        have hih := findTrueSigma0bFn_spec α ρ (base + 1) Δ hex
        have hsub : fstNat (evalRelPV1 α (findTrueSigma0bFn (base + 1) Δ) ρ) - base =
            (fstNat (evalRelPV1 α (findTrueSigma0bFn (base + 1) Δ) ρ) - (base + 1)) + 1 := by
          omega
        refine ⟨by omega, ?_, ?_, ?_, hih.2.2.2.2⟩
        · rw [List.length_cons, hsub]; exact Nat.add_lt_add_right hih.2.1 1
        · rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          exact hih.2.2.1
        · rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          exact hih.2.2.2.1

/-- Lift `f : RelPV1Func ctx` into `RelPV1Func (r + ctx)` reading coordinates `r .. r + ctx - 1`. -/
def liftRelArityLeft (r : Nat) {ctx : Nat} (f : RelPV1Func ctx) : RelPV1Func (r + ctx) :=
  .comp f (fun i => .proj ⟨r + i.val, by omega⟩)

/-- Cast `RelPV1Func (r + (ctx + 1))` into `RelPV1Func ((r + 1) + ctx)` without reordering
coordinates `0 .. r` followed by `ρ`. -/
def shiftCtxHead {r ctx : Nat} (f : RelPV1Func (r + (ctx + 1))) : RelPV1Func ((r + 1) + ctx) :=
  .comp f (fun i => .proj ⟨i.val, by omega⟩)

/-- Merge `r`-step teacher history `hist : Fin r → Nat` with base parameters `ρ : Fin ctx → Nat`. -/
def mergeKPTEnv {r ctx : Nat} (hist : Fin r → Nat) (ρ : Fin ctx → Nat) : Fin (r + ctx) → Nat :=
  fun i => if h : i.val < r then hist ⟨i.val, h⟩ else ρ ⟨i.val - r, by omega⟩

/-- Evaluating `liftRelArityLeft r f` on `mergeKPTEnv hist ρ` ignores `hist` and evaluates `f` on `ρ`. -/
@[simp] theorem evalRelPV1_liftRelArityLeft (α : Oracle) (r : Nat) {ctx : Nat}
    (f : RelPV1Func ctx) (hist : Fin r → Nat) (ρ : Fin ctx → Nat) :
    evalRelPV1 α (liftRelArityLeft r f) (mergeKPTEnv hist ρ) = evalRelPV1 α f ρ := by
  rw [liftRelArityLeft, evalRelPV1_comp]
  congr 1; funext i
  simp only [evalRelPV1_proj, mergeKPTEnv]
  split_ifs with hlt
  · exfalso; omega
  · congr 1; apply Fin.ext; simp

/-- Append scalar `y₀` at the bottom of `hist : Fin r → Nat` (position `r`). -/
def snocKPTEnv {r : Nat} (hist : Fin r → Nat) (y₀ : Nat) : Fin (r + 1) → Nat :=
  fun i => if h : i.val < r then hist ⟨i.val, h⟩ else y₀

private theorem mergeKPTEnv_snoc (r ctx : Nat) (hist : Fin r → Nat) (y₀ : Nat)
    (ρ : Fin ctx → Nat) (i : Fin (r + (ctx + 1))) :
    mergeKPTEnv (snocKPTEnv hist y₀) ρ ⟨i.val, by omega⟩ =
      mergeKPTEnv hist (consEnv y₀ ρ) i := by
  dsimp only [mergeKPTEnv, snocKPTEnv, consEnv]
  by_cases hlt : i.val < r
  · have hlt1 : i.val < r + 1 := by omega
    simp only [hlt1, hlt, ↓reduceDIte]
  · by_cases heq : i.val = r
    · have hlt1 : i.val < r + 1 := by omega
      simp only [hlt1, hlt, ↓reduceDIte]
      have hz : (⟨i.val - r, by omega⟩ : Fin (ctx + 1)) = 0 := Fin.ext (by simp [heq])
      rw [hz]; rfl
    · have hgt : i.val > r := by omega
      have hnl1 : ¬ i.val < r + 1 := by omega
      simp only [hnl1, hlt, ↓reduceDIte]
      have hs : (⟨i.val - r, by omega⟩ : Fin (ctx + 1)) =
          Fin.succ ⟨i.val - (r + 1), by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hs]; rfl

/-- Evaluating `shiftCtxHead f` transfers the newest context variable `y₀` into teacher history. -/
theorem evalRelPV1_shiftCtxHead (α : Oracle) (r ctx : Nat)
    (f : RelPV1Func (r + (ctx + 1))) (hist : Fin r → Nat) (y₀ : Nat) (ρ : Fin ctx → Nat) :
    evalRelPV1 α (shiftCtxHead f) (mergeKPTEnv (snocKPTEnv hist y₀) ρ) =
      evalRelPV1 α f (mergeKPTEnv hist (consEnv y₀ ρ)) := by
  rw [shiftCtxHead, evalRelPV1_comp]
  congr 1; funext i
  exact mergeKPTEnv_snoc r ctx hist y₀ ρ i

/-- Evaluation of `consEnv z (snocKPTEnv hist y₀)` matches `snocKPTEnv (consEnv z hist) y₀`. -/
theorem consEnv_snocKPTEnv {r : Nat} (z : Nat) (hist : Fin r → Nat) (y₀ : Nat) :
    consEnv z (snocKPTEnv hist y₀) = snocKPTEnv (consEnv z hist) y₀ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [consEnv, Fin.cases_succ, snocKPTEnv, Fin.val_succ]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl

/-- Syntactic winning condition for a single KPT student round guessing `wit` for target formula `δ`. -/
def KPTGoalWitness (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Nat → Prop
  | _, ρ, δ, wit =>
      if IsRelSigma0b δ then RelSat α ρ δ
      else
        match δ with
        | .allB s χ => ∀ z : Nat, z ≤ evalRelTerm α ρ s → RelSat α (consEnv z ρ) χ
        | .exB t (.allB s χ) =>
            wit ≤ evalRelTerm α ρ t ∧
            ∀ z : Nat, z ≤ evalRelTerm α (consEnv wit ρ) s →
              RelSat α (consEnv z (consEnv wit ρ)) χ
        | .exSharp t (.allB s χ) =>
            wit ≤ bitLen (evalRelTerm α ρ t) ∧
            ∀ z : Nat, z ≤ evalRelTerm α (consEnv wit ρ) s →
              RelSat α (consEnv z (consEnv wit ρ)) χ
        | .exB t φ => wit ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv wit ρ) φ
        | .exSharp t φ => wit ≤ bitLen (evalRelTerm α ρ t) ∧ RelSat α (consEnv wit ρ) φ
        | _ => False

/-- Syntactic teacher refutation condition: `z` refutes student guess `wit` on target formula `δ`. -/
def KPTRefutes (α : Oracle) :
    ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Nat → Nat → Prop
  | _, ρ, δ, wit, z =>
      if IsRelSigma0b δ then ¬ RelSat α ρ δ
      else
        match δ with
        | .allB s χ => z ≤ evalRelTerm α ρ s ∧ ¬ RelSat α (consEnv z ρ) χ
        | .exB t (.allB s χ) =>
            (¬ (wit ≤ evalRelTerm α ρ t)) ∨
            (wit ≤ evalRelTerm α ρ t ∧
              z ≤ evalRelTerm α (consEnv wit ρ) s ∧
              ¬ RelSat α (consEnv z (consEnv wit ρ)) χ)
        | .exSharp t (.allB s χ) =>
            (¬ (wit ≤ bitLen (evalRelTerm α ρ t))) ∨
            (wit ≤ bitLen (evalRelTerm α ρ t) ∧
              z ≤ evalRelTerm α (consEnv wit ρ) s ∧
              ¬ RelSat α (consEnv z (consEnv wit ρ)) χ)
        | .exB t φ => ¬ (wit ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv wit ρ) φ)
        | .exSharp t φ => ¬ (wit ≤ bitLen (evalRelTerm α ρ t) ∧ RelSat α (consEnv wit ρ) φ)
        | _ => True

private theorem kpt_consEnv_liftRen_succ (y z : Nat) {ctx : Nat} (ρ : Fin ctx → Nat) :
    (fun i : Fin (ctx + 1) => consEnv z (consEnv y ρ) (liftRen Fin.succ i)) = consEnv z ρ := by
  funext i; cases i using Fin.cases <;> rfl

private theorem kpt_relSat_liftSucc (α : Oracle) (y wit : Nat) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm (ctx + 1)) :
    RelSat α (consEnv wit (consEnv y ρ)) (φ.rename (liftRen Fin.succ)) ↔
      RelSat α (consEnv wit ρ) φ := by
  rw [relSat_rename, kpt_consEnv_liftRen_succ]

/-- `KPTGoalWitness` implies semantic truth `RelSat` for any `IsRelKPTGoal` formula. -/
theorem relSat_of_kptGoalWitness (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {δ : RelBussForm ctx} (hk : IsRelKPTGoal δ = true) {wit : Nat}
    (hw : KPTGoalWitness α ρ δ wit) : RelSat α ρ δ := by
  dsimp only [KPTGoalWitness] at hw
  by_cases h0 : IsRelSigma0b δ = true
  · simp only [h0] at hw; exact hw
  · have h0f : IsRelSigma0b δ = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hw
    cases δ with
    | allB s χ => exact hw
    | exB t φ =>
        cases φ with
        | allB s χ => exact ⟨wit, hw.1, hw.2⟩
        | _ => exact ⟨wit, hw.1, hw.2⟩
    | exSharp t φ =>
        cases φ with
        | allB s χ => exact ⟨wit, hw.1, hw.2⟩
        | _ => exact ⟨wit, hw.1, hw.2⟩
    | allSharp s χ =>
        have hχ : IsRelSigma0b χ = true := hk
        exact absurd (show IsRelSigma0b (.allSharp s χ) = true from hχ) h0
    | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _ =>
        have h1 : IsRelSigma0b _ = true := hk
        exact absurd h1 h0

/-- Weakening invariance of `IsRelSigma0b`. -/
@[simp] theorem isRelSigma0b_weakenRelForm {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelSigma0b (weakenRelForm φ) = IsRelSigma0b φ :=
  isRelSigma0b_rename Fin.succ φ

/-- Weakening invariance of `IsRelKPTGoal`. -/
@[simp] theorem isRelKPTGoal_weakenRelForm {ctx : Nat} (φ : RelBussForm ctx) :
    IsRelKPTGoal (weakenRelForm φ) = IsRelKPTGoal φ := by
  cases φ with
  | exB _ ψ | exSharp _ ψ =>
      cases ψ <;> simp only [weakenRelForm, RelBussForm.rename, IsRelKPTGoal, IsRelKPTPi1,
        IsRelSigma0b, isRelSigma0b_rename]
  | allB _ _ | allSharp _ _ =>
      simp only [weakenRelForm, RelBussForm.rename, IsRelKPTGoal, IsRelKPTPi1,
        isRelSigma0b_rename]
  | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _ =>
      exact isRelSigma0b_rename Fin.succ _

/-- Weakening invariance of `KPTGoalWitness`. -/
theorem kptGoalWitness_weakenRelForm (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (δ : RelBussForm ctx) (wit : Nat) :
    KPTGoalWitness α (consEnv y ρ) (weakenRelForm δ) wit ↔ KPTGoalWitness α ρ δ wit := by
  unfold weakenRelForm KPTGoalWitness
  by_cases h0 : IsRelSigma0b δ = true
  · simp only [isRelSigma0b_rename, h0, ↓reduceIte]
    exact relSat_weaken α y ρ δ
  · have h0f : IsRelSigma0b δ = false := Bool.eq_false_iff.mpr h0
    simp only [isRelSigma0b_rename, h0f, Bool.false_eq_true, ↓reduceIte]
    cases δ with
    | allB s χ =>
        simp only [RelBussForm.rename, evalRelTerm_weaken]
        constructor <;> intro h z hz
        · have hs := h z hz; rwa [relSat_rename, kpt_consEnv_liftRen_succ] at hs
        · have hs := h z hz; rw [relSat_rename, kpt_consEnv_liftRen_succ]; exact hs
    | exB t φ =>
        cases hφ : φ with
        | allB s χ =>
            simp only [RelBussForm.rename, evalRelTerm_weaken]
            constructor <;> rintro ⟨ht, hall⟩ <;> refine ⟨ht, fun z hz => ?_⟩
            · have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                  evalRelTerm α (consEnv wit ρ) s := by
                rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
              have hz' : z ≤ evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) := by
                rwa [hev]
              have hs := hall z hz'
              have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                  (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
                funext i; cases i using Fin.cases with
                | zero => rfl
                | succ j => cases j using Fin.cases <;> rfl
              rwa [relSat_rename, hr] at hs
            · have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                  evalRelTerm α (consEnv wit ρ) s := by
                rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
              rw [hev] at hz
              have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                  (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
                funext i; cases i using Fin.cases with
                | zero => rfl
                | succ j => cases j using Fin.cases <;> rfl
              rw [relSat_rename, hr]; exact hall z hz
        | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
        | exB _ _ | exSharp _ _ | allSharp _ _ =>
            have hsat := kpt_relSat_liftSucc α y wit ρ φ
            rw [hφ] at hsat
            simp only [RelBussForm.rename, evalRelTerm_weaken] at hsat ⊢
            rw [hsat]
    | exSharp t φ =>
        cases hφ : φ with
        | allB s χ =>
            simp only [RelBussForm.rename, evalRelTerm_weaken]
            constructor <;> rintro ⟨ht, hall⟩ <;> refine ⟨ht, fun z hz => ?_⟩
            · have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                  evalRelTerm α (consEnv wit ρ) s := by
                rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
              have hs := hall z (hev ▸ hz)
              have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                  (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
                funext i; cases i using Fin.cases with
                | zero => rfl
                | succ j => cases j using Fin.cases <;> rfl
              rwa [relSat_rename, hr] at hs
            · have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                  evalRelTerm α (consEnv wit ρ) s := by
                rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
              rw [hev] at hz
              have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                  (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
                funext i; cases i using Fin.cases with
                | zero => rfl
                | succ j => cases j using Fin.cases <;> rfl
              rw [relSat_rename, hr]; exact hall z hz
        | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
        | exB _ _ | exSharp _ _ | allSharp _ _ =>
            have hsat := kpt_relSat_liftSucc α y wit ρ φ
            rw [hφ] at hsat
            simp only [RelBussForm.rename, evalRelTerm_weaken] at hsat ⊢
            rw [hsat]
    | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
    | allSharp _ _ => exact Iff.rfl

/-- Weakening invariance of `KPTRefutes`. -/
theorem kptRefutes_weakenRelForm (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (δ : RelBussForm ctx) (wit z : Nat) :
    KPTRefutes α (consEnv y ρ) (weakenRelForm δ) wit z ↔ KPTRefutes α ρ δ wit z := by
  unfold weakenRelForm KPTRefutes
  by_cases h0 : IsRelSigma0b δ = true
  · simp only [isRelSigma0b_rename, h0, ↓reduceIte]
    exact not_congr (relSat_weaken α y ρ δ)
  · have h0f : IsRelSigma0b δ = false := Bool.eq_false_iff.mpr h0
    simp only [isRelSigma0b_rename, h0f, Bool.false_eq_true, ↓reduceIte]
    cases δ with
    | allB s χ =>
        simp only [RelBussForm.rename, evalRelTerm_weaken, relSat_rename, kpt_consEnv_liftRen_succ]
    | exB t φ =>
        cases hφ : φ with
        | allB s χ =>
            simp only [RelBussForm.rename, evalRelTerm_weaken]
            have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                evalRelTerm α (consEnv wit ρ) s := by
              rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
            have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
              funext i; cases i using Fin.cases with
              | zero => rfl
              | succ j => cases j using Fin.cases <;> rfl
            simp only [hev, relSat_rename, hr]
        | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
        | exB _ _ | exSharp _ _ | allSharp _ _ =>
            have hsat := kpt_relSat_liftSucc α y wit ρ φ
            rw [hφ] at hsat
            simp only [RelBussForm.rename, evalRelTerm_weaken] at hsat ⊢
            rw [hsat]
    | exSharp t φ =>
        cases hφ : φ with
        | allB s χ =>
            simp only [RelBussForm.rename, evalRelTerm_weaken]
            have hev : evalRelTerm α (consEnv wit (consEnv y ρ)) (s.rename (liftRen Fin.succ)) =
                evalRelTerm α (consEnv wit ρ) s := by
              rw [evalRelTerm_rename]; congr 1; funext i; exact kpt_consEnv_liftRen_succ y wit ρ ▸ rfl
            have hr : (fun i => consEnv z (consEnv wit (consEnv y ρ))
                (liftRen (liftRen Fin.succ) i)) = consEnv z (consEnv wit ρ) := by
              funext i; cases i using Fin.cases with
              | zero => rfl
              | succ j => cases j using Fin.cases <;> rfl
            simp only [hev, relSat_rename, hr]
        | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
        | exB _ _ | exSharp _ _ | allSharp _ _ =>
            have hsat := kpt_relSat_liftSucc α y wit ρ φ
            rw [hφ] at hsat
            simp only [RelBussForm.rename, evalRelTerm_weaken] at hsat ⊢
            rw [hsat]
    | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
    | allSharp _ _ => exact Iff.rfl

/-- Constant-depth sequential KPT student–teacher interaction tree indexed by current round `r`.
Each round `head : RelPV1Func (r + ctx)` receives the prior teacher replies `z_{r-1}, …, z₀`
followed by base parameters `ρ`, and returns `pairNat slotIdx candidateWitness`. -/
inductive KPTTail (ctx : Nat) : Nat → Type
  | nil {r : Nat} : KPTTail ctx r
  | cons {r : Nat} (head : RelPV1Func (r + ctx)) (tail : KPTTail ctx (r + 1)) : KPTTail ctx r

/-- Number of rounds in a `KPTTail` strategy. -/
def KPTTail.len {ctx : Nat} : ∀ {r : Nat}, KPTTail ctx r → Nat
  | _, .nil => 0
  | _, .cons _ tl => tl.len + 1

/-- Apply a round-wise transformation `fn` to every step function in `KPTTail`. -/
def KPTTail.mapHeads {ctx : Nat} (fn : ∀ {r : Nat}, RelPV1Func (r + ctx) → RelPV1Func (r + ctx)) :
    ∀ {r : Nat}, KPTTail ctx r → KPTTail ctx r
  | _, .nil => .nil
  | _, .cons hd tl => .cons (fn hd) (tl.mapHeads fn)

/-- Remap target slot index `fstNat` of every round in `KPTTail` using table `ts`. -/
def KPTTail.remapSlots {ctx : Nat} (ts : List Nat) :
    ∀ {r : Nat}, KPTTail ctx r → KPTTail ctx r :=
  KPTTail.mapHeads (relRemapPairSlot ts)

/-- For `exBR` when the body is `.allB s χ`: whenever the student proposes slot `0`, supply witness
`u` while preserving all non-zero slots unchanged. -/
def KPTTail.setZeroWit {ctx : Nat} (u : RelPV1Term ctx) :
    ∀ {r : Nat}, KPTTail ctx r → KPTTail ctx r
  | _, .nil => .nil
  | r, .cons hd tl =>
      let wNew := relIteFn (relEqConstBoolFn 0 (relFstFn hd))
        (liftRelArityLeft r u.toFunc) (relSndFn hd)
      .cons (relPairFn (relFstFn hd) wNew) (tl.setZeroWit u)

/-- Conditional choice between two `KPTTail` strategies driven by a `Σ₀ᵇ(α)` Boolean `condFn`. -/
def KPTTail.branch {ctx : Nat} (condFn : RelPV1Func ctx) :
    ∀ {r : Nat}, KPTTail ctx r → KPTTail ctx r → KPTTail ctx r
  | _, .nil, t₂ => t₂
  | _, t₁, .nil => t₁
  | r, .cons h₁ tl₁, .cons h₂ tl₂ =>
      .cons (relIteFn (liftRelArityLeft r condFn) h₁ h₂) (KPTTail.branch condFn tl₁ tl₂)

/-- Shift context `(ctx + 1)` at round `r` into context `ctx` at round `r + 1`. -/
def KPTTail.shiftCtx {ctx : Nat} : ∀ {r : Nat}, KPTTail (ctx + 1) r → KPTTail ctx (r + 1)
  | _, .nil => .nil
  | _, .cons hd tl => .cons (shiftCtxHead hd) (KPTTail.shiftCtx tl)

/-- Student round validity invariant: chosen slot `idx` is in bounds of `Δ`, and if `Δ[idx]` is
`Σ₀ᵇ(α)`, it must already hold under `(α, ρ)`. -/
def KPTValidSlot (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (Δ : List (RelBussForm ctx))
    (out : Nat) : Prop :=
  fstNat out < Δ.length ∧
  (IsRelSigma0b (Δ.getD (fstNat out) .bot) = true → RelSat α ρ (Δ.getD (fstNat out) .bot))

/-- Multi-round KPT game winning semantics for `KPTTail`: at every active round, student picks a
valid slot and witness; either `KPTGoalWitness` holds now, or every valid teacher counterexample `z`
advances to a winning tail round. -/
def KPTTail.Wins (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (Δ : List (RelBussForm ctx)) :
    ∀ {r : Nat}, (Fin r → Nat) → KPTTail ctx r → Prop
  | _, _, .nil => False
  | _, hist, .cons hd tl =>
      let out := evalRelPV1 α hd (mergeKPTEnv hist ρ)
      let idx := fstNat out
      let wit := sndNat out
      KPTValidSlot α ρ Δ out ∧
      (KPTGoalWitness α ρ (Δ.getD idx .bot) wit ∨
        ∀ z : Nat, KPTRefutes α ρ (Δ.getD idx .bot) wit z →
          tl.Wins α ρ Δ (consEnv z hist))

private def zeroAddCast {ctx : Nat} (f : RelPV1Func ctx) : RelPV1Func (0 + ctx) :=
  .comp f (fun i => .proj ⟨i.val, by omega⟩)

private theorem evalRelPV1_zeroAddCast (α : Oracle) {ctx : Nat} (f : RelPV1Func ctx)
    (ρ : Fin ctx → Nat) :
    evalRelPV1 α (zeroAddCast f) (mergeKPTEnv (r := 0) Fin.elim0 ρ) = evalRelPV1 α f ρ := by
  rw [zeroAddCast, evalRelPV1_comp]
  apply congrArg (evalRelPV1 α f)
  funext i
  simp only [evalRelPV1_proj, mergeKPTEnv]
  split_ifs with hlt
  · exfalso; omega
  · congr 1

private theorem kpt_relProofDepth_pos : ∀ {sys : RelProofSys} {ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (π : RelProof sys ctx Γ Δ), 1 ≤ relProofDepth π
  | _, _, _, _, .ax _ _ _ _ _ _ _ | _, _, _, _, .botL _ _ _ | _, _, _, _, .topR _ _ _
  | _, _, _, _, .basicAx _ _ _ _ | _, _, _, _, .eqSubst _ _ _ _
  | _, _, _, _, .weakenL _ _ _ _ _ | _, _, _, _, .weakenR _ _ _ _ _
  | _, _, _, _, .exchangeL _ _ _ | _, _, _, _, .exchangeR _ _ _
  | _, _, _, _, .contractL _ _ _ _ | _, _, _, _, .contractR _ _ _ _
  | _, _, _, _, .negL _ _ _ _ _ | _, _, _, _, .negR _ _ _ _ _
  | _, _, _, _, .conjL _ _ _ _ _ | _, _, _, _, .disjR _ _ _ _ _ _
  | _, _, _, _, .implR _ _ _ _ _ _ | _, _, _, _, .exBL _ _ _ _ _ _
  | _, _, _, _, .allBR _ _ _ _ _ _ | _, _, _, _, .exSharpL _ _ _ _ _ _
  | _, _, _, _, .allSharpR _ _ _ _ _ _ | _, _, _, _, .conjR _ _ _ _ _ _ _
  | _, _, _, _, .disjL _ _ _ _ _ _ _ | _, _, _, _, .implL _ _ _ _ _ _ _
  | _, _, _, _, .cut _ _ _ _ _ _ | _, _, _, _, .pind _ _ _ _ _ _ _
  | _, _, _, _, .ind _ _ _ _ _ _ _ | _, _, _, _, .exBR _ _ _ _ _ _ _ _
  | _, _, _, _, .exSharpR _ _ _ _ _ _ _ _
  | _, _, _, _, .allSharpL _ _ _ _ _ _ _ _ => by simp [relProofDepth]

private theorem kptTail_wins_remapValid (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ₁ Δ₂ : List (RelBussForm ctx)) (ts : List Nat)
    (hmap : ∀ idx < Δ₁.length,
      (IsRelSigma0b (Δ₁.getD idx .bot) = true → RelSat α ρ (Δ₁.getD idx .bot)) →
      idx < ts.length ∧ ts.getD idx 0 < Δ₂.length ∧
        Δ₂.getD (ts.getD idx 0) .bot = Δ₁.getD idx .bot) :
    ∀ {r : Nat} (hist : Fin r → Nat) (t : KPTTail ctx r),
      t.Wins α ρ Δ₁ hist → (t.remapSlots ts).Wins α ρ Δ₂ hist
  | _, _, .nil, hw => False.elim hw
  | r, hist, .cons hd tl, hw => by
      dsimp only [KPTTail.remapSlots, KPTTail.mapHeads, KPTTail.Wins, KPTValidSlot] at hw ⊢
      rcases hw with ⟨⟨hlt1, hsig1⟩, hgoal | hcont⟩
      · have hmp := hmap (fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ))) hlt1 hsig1
        have hev := evalRelPV1_relRemapPairSlot α ts hd (mergeKPTEnv hist ρ) hmp.1
        rw [hev, fstNat_pairNat, sndNat_pairNat, hmp.2.2]
        exact ⟨⟨hmp.2.1, hsig1⟩, Or.inl hgoal⟩
      · have hmp := hmap (fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ))) hlt1 hsig1
        have hev := evalRelPV1_relRemapPairSlot α ts hd (mergeKPTEnv hist ρ) hmp.1
        rw [hev, fstNat_pairNat, sndNat_pairNat, hmp.2.2]
        refine ⟨⟨hmp.2.1, hsig1⟩, Or.inr fun z hz => ?_⟩
        exact kptTail_wins_remapValid α ρ Δ₁ Δ₂ ts hmap (consEnv z hist) tl (hcont z hz)

private theorem kptTail_wins_setZeroWit (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (s : RelPV1Term (ctx + 1)) (χ : RelBussForm (ctx + 2))
    (u : RelPV1Term ctx) (Δ : List (RelBussForm ctx))
    (hute : evalRelTerm α ρ u ≤ evalRelTerm α ρ t) :
    ∀ {r : Nat} (hist : Fin r → Nat) (p : KPTTail ctx r),
      p.Wins α ρ (((RelBussForm.allB s χ).subst (relSubstOne u)) :: Δ) hist →
      (p.setZeroWit u).Wins α ρ ((RelBussForm.exB t (.allB s χ)) :: Δ) hist
  | _, _, .nil, hw => False.elim hw
  | r, hist, .cons hd tl, hw => by
      dsimp only [KPTTail.setZeroWit, KPTTail.Wins, KPTValidSlot] at hw ⊢
      have hev : evalRelPV1 α (relPairFn (relFstFn hd)
          (relIteFn (relEqConstBoolFn 0 (relFstFn hd))
            (liftRelArityLeft r u.toFunc) (relSndFn hd))) (mergeKPTEnv hist ρ) =
          pairNat (fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ)))
            (if fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ)) = 0
             then evalRelTerm α ρ u
             else sndNat (evalRelPV1 α hd (mergeKPTEnv hist ρ))) := by
        simp only [evalRelPV1_relPairFn, evalRelPV1_relIteFn, evalRelPV1_relEqConstBoolFn,
          evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_liftRelArityLeft,
          evalRelPV1_termToFunc]
        by_cases hz : fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ)) = 0
        · simp [hz]
        · simp [hz]
      have hs_eq : evalRelTerm α ρ (s.subst (relSubstOne u)) =
          evalRelTerm α (consEnv (evalRelTerm α ρ u) ρ) s := by
        rw [evalRelTerm_subst]
        congr 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have hren : ∀ z : Nat, (fun i => evalRelTerm α (consEnv z ρ)
          (liftRelSubst (relSubstOne u) i)) =
          consEnv z (consEnv (evalRelTerm α ρ u) ρ) := by
        intro z; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                simp only [liftRelSubst, Fin.cases_succ, Fin.cases_zero,
                  relSubstOne, evalRelTerm_weaken]; rfl
            | succ k =>
                simp only [liftRelSubst, Fin.cases_succ, relSubstOne,
                  evalRelTerm_weaken, evalRelTerm]; rfl
      rcases hw with ⟨⟨hlt1, hsig1⟩, hgoal | hcont⟩
      · rw [hev, fstNat_pairNat, sndNat_pairNat]
        cases hidx : fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ)) with
        | zero =>
            rw [hidx] at hlt1 hsig1 hgoal
            simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              Option.getD_some]
            refine ⟨⟨Nat.zero_lt_succ _, fun hs => False.elim (by cases hs)⟩, Or.inl ?_⟩
            unfold KPTGoalWitness at hgoal ⊢
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              RelBussForm.subst, IsRelSigma0b, Bool.false_eq_true, ↓reduceIte] at hgoal ⊢
            refine ⟨hute, fun z hz => ?_⟩
            have hrel := hgoal z (hs_eq.symm ▸ hz)
            rw [relSat_subst, hren z] at hrel
            exact hrel
        | succ m =>
            rw [hidx] at hlt1 hsig1 hgoal
            simp only [Nat.add_one_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ] at hlt1 hsig1 hgoal ⊢
            exact ⟨⟨hlt1, hsig1⟩, Or.inl hgoal⟩
      · rw [hev, fstNat_pairNat, sndNat_pairNat]
        cases hidx : fstNat (evalRelPV1 α hd (mergeKPTEnv hist ρ)) with
        | zero =>
            rw [hidx] at hlt1 hsig1 hcont
            simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              Option.getD_some]
            refine ⟨⟨Nat.zero_lt_succ _, fun hs => False.elim (by cases hs)⟩, Or.inr fun z hz => ?_⟩
            unfold KPTRefutes at hz
            simp only [IsRelSigma0b, Bool.false_eq_true, ↓reduceIte] at hz
            rcases hz with hbad | ⟨_, hzbd, hnsat⟩
            · exact False.elim (hbad hute)
            · have hzbd' : z ≤ evalRelTerm α ρ (s.subst (relSubstOne u)) := hs_eq.symm ▸ hzbd
              have hnsat' : ¬ RelSat α (consEnv z ρ)
                  (χ.subst (liftRelSubst (relSubstOne u))) := by
                rw [relSat_subst, hren z]; exact hnsat
              have href : KPTRefutes α ρ
                  ((((RelBussForm.allB s χ).subst (relSubstOne u)) :: Δ).getD 0 .bot)
                  (sndNat (evalRelPV1 α hd (mergeKPTEnv hist ρ))) z := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                  KPTRefutes, RelBussForm.subst, IsRelSigma0b, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hzbd', hnsat'⟩
              exact kptTail_wins_setZeroWit α ρ t s χ u Δ hute (consEnv z hist) tl (hcont z href)
        | succ m =>
            rw [hidx] at hlt1 hsig1 hcont
            simp only [Nat.add_one_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ] at hlt1 hsig1 hcont ⊢
            refine ⟨⟨hlt1, hsig1⟩, Or.inr fun z hz => ?_⟩
            exact kptTail_wins_setZeroWit α ρ t s χ u Δ hute (consEnv z hist) tl (hcont z hz)

private theorem kptTail_wins_branch_pos (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) (condFn : RelPV1Func ctx) (hcond : evalRelPV1 α condFn ρ = 1) :
    ∀ {r : Nat} (hist : Fin r → Nat) (t₁ t₂ : KPTTail ctx r),
      t₁.Wins α ρ Δ hist → (KPTTail.branch condFn t₁ t₂).Wins α ρ Δ hist
  | _, _, .nil, _, hw => False.elim hw
  | _, hist, .cons h₁ tl₁, .nil, hw => by
      dsimp only [KPTTail.branch]; exact hw
  | r, hist, .cons h₁ tl₁, .cons h₂ tl₂, hw => by
      dsimp only [KPTTail.branch, KPTTail.Wins] at hw ⊢
      have hev : evalRelPV1 α (relIteFn (liftRelArityLeft r condFn) h₁ h₂) (mergeKPTEnv hist ρ) =
          evalRelPV1 α h₁ (mergeKPTEnv hist ρ) := by
        simp only [evalRelPV1_relIteFn, evalRelPV1_liftRelArityLeft, hcond, Nat.one_ne_zero,
          ↓reduceIte]
      rw [hev]
      rcases hw with ⟨hv, hgoal | hcont⟩
      · exact ⟨hv, Or.inl hgoal⟩
      · exact ⟨hv, Or.inr fun z hz => kptTail_wins_branch_pos α ρ Δ condFn hcond (consEnv z hist) tl₁ tl₂ (hcont z hz)⟩

private theorem kptTail_wins_branch_neg (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) (condFn : RelPV1Func ctx) (hcond : evalRelPV1 α condFn ρ = 0) :
    ∀ {r : Nat} (hist : Fin r → Nat) (t₁ t₂ : KPTTail ctx r),
      t₂.Wins α ρ Δ hist → (KPTTail.branch condFn t₁ t₂).Wins α ρ Δ hist
  | _, _, _, .nil, hw => False.elim hw
  | _, hist, .nil, .cons h₂ tl₂, hw => by
      dsimp only [KPTTail.branch]; exact hw
  | r, hist, .cons h₁ tl₁, .cons h₂ tl₂, hw => by
      dsimp only [KPTTail.branch, KPTTail.Wins] at hw ⊢
      have hev : evalRelPV1 α (relIteFn (liftRelArityLeft r condFn) h₁ h₂) (mergeKPTEnv hist ρ) =
          evalRelPV1 α h₂ (mergeKPTEnv hist ρ) := by
        simp only [evalRelPV1_relIteFn, evalRelPV1_liftRelArityLeft, hcond, ↓reduceIte]
      rw [hev]
      rcases hw with ⟨hv, hgoal | hcont⟩
      · exact ⟨hv, Or.inl hgoal⟩
      · exact ⟨hv, Or.inr fun z hz => kptTail_wins_branch_neg α ρ Δ condFn hcond (consEnv z hist) tl₁ tl₂ (hcont z hz)⟩

private theorem kptTail_wins_shiftCtx (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (tTerm : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ0 : IsRelSigma0b φ = true)
    (Δ : List (RelBussForm ctx)) (y₀ : Nat) (hy₀ : y₀ ≤ evalRelTerm α ρ tTerm)
    (hnsat : ¬ RelSat α (consEnv y₀ ρ) φ) :
    ∀ {r : Nat} (hist : Fin r → Nat) (p : KPTTail (ctx + 1) r),
      p.Wins α (consEnv y₀ ρ) (φ :: Δ.map weakenRelForm) hist →
      (p.shiftCtx).Wins α ρ (.allB tTerm φ :: Δ) (snocKPTEnv hist y₀)
  | _, _, .nil, hw => False.elim hw
  | r, hist, .cons hd tl, hw => by
      dsimp only [KPTTail.shiftCtx, KPTTail.Wins] at hw ⊢
      unfold KPTValidSlot at hw ⊢
      rw [evalRelPV1_shiftCtxHead]
      rcases hw with ⟨⟨hlt1, hsig1⟩, hgoal | hcont⟩
      · cases hidx : fstNat (evalRelPV1 α hd (mergeKPTEnv hist (consEnv y₀ ρ))) with
        | zero =>
            rw [hidx] at hlt1 hsig1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hsig1
            exact False.elim (hnsat (hsig1 hφ0))
        | succ j =>
            rw [hidx] at hlt1 hsig1 hgoal
            simp only [List.length_cons, List.length_map] at hlt1
            have hj : j < Δ.length := by omega
            have hgetW : (φ :: Δ.map weakenRelForm).getD (j + 1) .bot =
                weakenRelForm (Δ.getD j .bot) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
            have hgetD : (.allB tTerm φ :: Δ).getD (j + 1) .bot = Δ.getD j .bot := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_eq_getElem hj, Option.getD_some]
            rw [hgetW] at hsig1 hgoal
            refine ⟨⟨by simp only [List.length_cons]; omega, fun h0 => ?_⟩, Or.inl ?_⟩
            · rw [hgetD] at h0
              exact (relSat_weaken α y₀ ρ _).mp (hsig1 (by simpa [isRelSigma0b_weakenRelForm] using h0))
            · rw [hgetD]; exact (kptGoalWitness_weakenRelForm α y₀ ρ _ _).mp hgoal
      · cases hidx : fstNat (evalRelPV1 α hd (mergeKPTEnv hist (consEnv y₀ ρ))) with
        | zero =>
            rw [hidx] at hlt1 hsig1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hsig1
            exact False.elim (hnsat (hsig1 hφ0))
        | succ j =>
            rw [hidx] at hlt1 hsig1 hcont
            simp only [List.length_cons, List.length_map] at hlt1
            have hj : j < Δ.length := by omega
            have hgetW : (φ :: Δ.map weakenRelForm).getD (j + 1) .bot =
                weakenRelForm (Δ.getD j .bot) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
            have hgetD : (.allB tTerm φ :: Δ).getD (j + 1) .bot = Δ.getD j .bot := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_eq_getElem hj, Option.getD_some]
            rw [hgetW] at hsig1 hcont
            refine ⟨⟨by simp only [List.length_cons]; omega, fun h0 => ?_⟩,
              Or.inr fun z hz => ?_⟩
            · rw [hgetD] at h0
              exact (relSat_weaken α y₀ ρ _).mp (hsig1 (by simpa [isRelSigma0b_weakenRelForm] using h0))
            · rw [hgetD] at hz
              rw [consEnv_snocKPTEnv]
              exact kptTail_wins_shiftCtx α ρ tTerm φ hφ0 Δ y₀ hy₀ hnsat (consEnv z hist) tl
                (hcont z ((kptRefutes_weakenRelForm α y₀ ρ _ _ z).mpr hz))

private theorem kptTail_wins_base (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) (hex : ∃ δ ∈ Δ, IsRelSigma0b δ = true ∧ RelSat α ρ δ) :
    (KPTTail.cons (zeroAddCast (findTrueSigma0bFn 0 Δ)) .nil).Wins α ρ Δ Fin.elim0 := by
  dsimp only [KPTTail.Wins]
  rw [evalRelPV1_zeroAddCast]
  have hsp := findTrueSigma0bFn_spec α ρ 0 Δ hex
  simp only [Nat.sub_zero] at hsp
  exact ⟨⟨hsp.2.1, fun _ => hsp.2.2.2.1⟩, Or.inl (by
    unfold KPTGoalWitness; simp only [hsp.2.2.1, ↓reduceIte, hsp.2.2.2.1])⟩

private theorem anySigma0bSat_of_all (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {Δ : List (RelBussForm ctx)} (hAll : AllRelSigma0b Δ) (hSat : AnySat α ρ Δ) :
    ∃ δ ∈ Δ, IsRelSigma0b δ = true ∧ RelSat α ρ δ :=
  let ⟨δ, hm, hs⟩ := hSat
  ⟨δ, hm, hAll δ hm, hs⟩

private theorem relBussForm_isRelKPTPi1_cases {ctx : Nat} {φ : RelBussForm (ctx + 1)}
    (hk : IsRelKPTPi1 φ = true) (hnot : IsRelSigma0b φ = false) :
    ∃ (s : RelPV1Term (ctx + 1)) (χ : RelBussForm (ctx + 2)),
      φ = .allB s χ ∧ IsRelSigma0b χ = true := by
  cases φ with
  | allB s χ => exact ⟨s, χ, rfl, hk⟩
  | allSharp s χ =>
      have hχ : IsRelSigma0b χ = true := hk
      have : IsRelSigma0b (.allSharp s χ) = true := hχ
      rw [hnot] at this; exact absurd this Bool.false_ne_true
  | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
  | exB _ _ | exSharp _ _ =>
      have hσ : IsRelSigma0b _ = true := hk
      rw [hnot] at hσ; exact absurd hσ Bool.false_ne_true

private theorem isRelKPTGoal_substOne {ctx : Nat} {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx)
    (hk : IsRelKPTPi1 φ = true) : IsRelKPTGoal (φ.subst (relSubstOne u)) = true := by
  cases φ with
  | allB s χ =>
      have hχ : IsRelSigma0b χ = true := hk
      simp only [RelBussForm.subst, IsRelKPTGoal, IsRelKPTPi1, isRelSigma0b_subst, hχ]
  | allSharp s χ =>
      have hχ : IsRelSigma0b χ = true := hk
      simp only [RelBussForm.subst, IsRelKPTGoal, IsRelKPTPi1, isRelSigma0b_subst, hχ]
  | bot | top | eq _ _ | le _ _ | neg _ | conj _ _ | disj _ _ | impl _ _
  | exB _ _ | exSharp _ _ =>
      exact isRelKPTGoal_of_isRelSigma0b (by rw [isRelSigma0b_subst]; exact hk)

private theorem kptGoalWitness_exB_sigma0b (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ0 : IsRelSigma0b φ = true)
    (hle : evalRelTerm α ρ u ≤ evalRelTerm α ρ t)
    (hsat : RelSat α ρ (φ.subst (relSubstOne u))) :
    KPTGoalWitness α ρ (.exB t φ) (evalRelTerm α ρ u) := by
  dsimp only [KPTGoalWitness]
  simp only [IsRelSigma0b, Bool.false_eq_true, ↓reduceIte]
  have hsat' : RelSat α (consEnv (evalRelTerm α ρ u) ρ) φ := (relSat_substOne α ρ u φ).mp hsat
  cases φ with
  | allB _ _ => cases hφ0
  | _ => exact ⟨hle, hsat'⟩

/-- Structural `Nat`-fuel KPT student strategy extraction from any `PV1AlphaSeqProof` whose
antecedents are `Σ₀ᵇ(α)` and succedents are `IsRelKPTGoal`. -/
def kptSeqStratFuel : Nat → ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    PV1AlphaSeqProof ctx Γ Δ → KPTTail ctx 0
  | 0, _, _, _, _ => .nil
  | _ + 1, _, _, _, .ax _ Δ _ _ _ _ _ => .cons (zeroAddCast (findTrueSigma0bFn 0 Δ)) .nil
  | _ + 1, _, _, _, .botL _ Δ _ => .cons (zeroAddCast (findTrueSigma0bFn 0 Δ)) .nil
  | _ + 1, _, _, _, .topR _ Δ _ => .cons (zeroAddCast (findTrueSigma0bFn 0 (.top :: Δ))) .nil
  | _ + 1, _, _, _, .basicAx _ Δ (φ := φ) _ _ =>
      .cons (zeroAddCast (findTrueSigma0bFn 0 (φ :: Δ))) .nil
  | n + 1, _, _, _, .weakenL _ _ _ _ h => kptSeqStratFuel n h
  | n + 1, _, _, _, .weakenR _ Δ _ _ h =>
      (kptSeqStratFuel n h).remapSlots ((List.range Δ.length).map (· + 1))
  | n + 1, _, _, _, .exchangeL _ _ h => kptSeqStratFuel n h
  | n + 1, _, _, _, .exchangeR _ (Δ := Δ) (Δ' := Δ') _ h =>
      (kptSeqStratFuel n h).remapSlots (permSlotTable Δ Δ')
  | n + 1, _, _, _, .contractL _ _ _ h => kptSeqStratFuel n h
  | n + 1, _, _, _, .contractR _ Δ _ h =>
      (kptSeqStratFuel n h).remapSlots (0 :: List.range (Δ.length + 1))
  | n + 1, _, _, _, .negL _ Δ _ _ h =>
      (kptSeqStratFuel n h).remapSlots (0 :: List.range Δ.length)
  | n + 1, ctx, _, _, .negR _ Δ φ _ h =>
      let win0 : KPTTail ctx 0 := .cons (zeroAddCast (relPairFn (.zero ctx) (.zero ctx))) .nil
      KPTTail.branch (relNotBoolFn (relSigma0bFunc φ)) win0
        ((kptSeqStratFuel n h).remapSlots ((List.range Δ.length).map (· + 1)))
  | n + 1, _, _, _, .conjL _ _ _ _ h => kptSeqStratFuel n h
  | n + 1, ctx, _, _, .conjR _ Δ φ ψ _ h₁ h₂ =>
      let win0 : KPTTail ctx 0 := .cons (zeroAddCast (relPairFn (.zero ctx) (.zero ctx))) .nil
      let failBranch := KPTTail.branch (relNotBoolFn (relSigma0bFunc φ))
        ((kptSeqStratFuel n h₁).remapSlots (0 :: ((List.range Δ.length).map (· + 1))))
        ((kptSeqStratFuel n h₂).remapSlots (0 :: ((List.range Δ.length).map (· + 1))))
      KPTTail.branch (relAndBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) win0 failBranch
  | n + 1, _, _, _, .disjL _ _ φ _ _ h₁ h₂ =>
      KPTTail.branch (relSigma0bFunc φ) (kptSeqStratFuel n h₁) (kptSeqStratFuel n h₂)
  | n + 1, ctx, _, _, .disjR _ Δ φ ψ _ h =>
      let win0 : KPTTail ctx 0 := .cons (zeroAddCast (relPairFn (.zero ctx) (.zero ctx))) .nil
      let tbl := 0 :: 0 :: ((List.range Δ.length).map (· + 1))
      KPTTail.branch (relOrBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) win0
        ((kptSeqStratFuel n h).remapSlots tbl)
  | n + 1, _, _, _, .implL _ Δ φ _ _ h₁ h₂ =>
      KPTTail.branch (relNotBoolFn (relSigma0bFunc φ))
        ((kptSeqStratFuel n h₁).remapSlots (0 :: List.range Δ.length))
        (kptSeqStratFuel n h₂)
  | n + 1, ctx, _, _, .implR _ Δ φ ψ _ h =>
      let win0 : KPTTail ctx 0 := .cons (zeroAddCast (relPairFn (.zero ctx) (.zero ctx))) .nil
      let tbl := 0 :: ((List.range Δ.length).map (· + 1))
      KPTTail.branch (relOrBoolFn (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ))
        win0 ((kptSeqStratFuel n h).remapSlots tbl)
  | _ + 1, _, _, _, .eqSubst _ t₂ φ _ =>
      .cons (zeroAddCast (findTrueSigma0bFn 0 [φ.subst (relSubstOne t₂)])) .nil
  | n + 1, _, _, _, .cut _ Δ χ _ h₁ h₂ =>
      KPTTail.branch (relSigma0bFunc χ) (kptSeqStratFuel n h₂)
        ((kptSeqStratFuel n h₁).remapSlots (0 :: List.range Δ.length))
  | _ + 1, _, _, _, .pind _ Δ φ _ t _ _ =>
      .cons (zeroAddCast (findTrueSigma0bFn 0 (φ.subst (relSubstOne t) :: Δ))) .nil
  | _, _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, _, .exBL _ _ _ _ hok _ => False.elim (by rcases hok with h | h <;> cases h)
  | n + 1, ctx, _, _, .exBR _ Δ t u φ _ h₁ h₂ =>
      let leBranch := (kptSeqStratFuel n h₁).remapSlots (0 :: ((List.range Δ.length).map (· + 1)))
      let hitBranch :=
        if IsRelSigma0b φ then
          let winU : KPTTail ctx 0 := .cons (zeroAddCast (relPairFn (.zero ctx) u.toFunc)) .nil
          KPTTail.branch (relSigma0bFunc (φ.subst (relSubstOne u))) winU
            ((kptSeqStratFuel n h₂).remapSlots (0 :: ((List.range Δ.length).map (· + 1))))
        else
          (kptSeqStratFuel n h₂).setZeroWit u
      KPTTail.branch (relSigma0bFunc (.le u t)) hitBranch leBranch
  | n + 1, ctx, _, _, .allBR _ _ _ _ _ h =>
      .cons (zeroAddCast (relPairFn (.zero ctx) (.zero ctx))) (kptSeqStratFuel n h).shiftCtx
  | _ + 1, _, _, _, .exSharpL _ Δ _ _ _ _ => .cons (zeroAddCast (findTrueSigma0bFn 0 Δ)) .nil
  | _ + 1, _, _, _, .exSharpR _ Δ t _ φ _ _ _ =>
      .cons (zeroAddCast (findTrueSigma0bFn 0 (.exSharp t φ :: Δ))) .nil
  | n + 1, _, _, _, .allSharpL _ Δ t u _ _ h₁ h₂ =>
      KPTTail.branch (relSigma0bFunc (.le u (relBitLenTerm t)))
        (kptSeqStratFuel n h₂)
        ((kptSeqStratFuel n h₁).remapSlots (0 :: List.range Δ.length))
  | _ + 1, _, _, _, .allSharpR _ Δ t φ _ _ =>
      .cons (zeroAddCast (findTrueSigma0bFn 0 (.allSharp t φ :: Δ))) .nil

private theorem evalSigma0b_one_of_sat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (h0 : IsRelSigma0b φ = true) (hs : RelSat α ρ φ) :
    evalRelPV1 α (relSigma0bFunc φ) ρ = 1 :=
  (evalRelPV1_relSigma0bFunc α ρ φ h0).2.mpr hs

private theorem evalSigma0b_zero_of_not_sat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (h0 : IsRelSigma0b φ = true) (hns : ¬ RelSat α ρ φ) :
    evalRelPV1 α (relSigma0bFunc φ) ρ = 0 := by
  have hb := evalRelPV1_relSigma0bFunc α ρ φ h0
  by_contra hnz
  exact hns (hb.2.mp (by have := hb.1; omega))

private theorem list_getD_map_range_succ {n idx : Nat} (h : idx < n) :
    ((List.range n).map (· + 1)).getD idx 0 = idx + 1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]

private theorem list_getD_range {n idx : Nat} (h : idx < n) :
    (List.range n).getD idx 0 = idx := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_range h, Option.getD_some]

/-- Correctness of `kptSeqStratFuel` when `relProofDepth π ≤ n`. -/
theorem kptSeqStratFuel_sound (α : Oracle) :
    ∀ (n : Nat) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : PV1AlphaSeqProof ctx Γ Δ),
      relProofDepth π ≤ n →
      AllRelSigma0b Γ → AllRelKPTGoal Δ →
      ∀ (ρ : Fin ctx → Nat), AllSat α ρ Γ →
        (kptSeqStratFuel n π).Wins α ρ Δ Fin.elim0
  | 0, _, _, _, π, hle, _, _, _, _ => by
      have := kpt_relProofDepth_pos π; omega
  | _ + 1, _, _, _, .ax Γ Δ φ hσ _ hmΓ hmΔ, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      exact kptTail_wins_base α ρ Δ ⟨φ, hmΔ, hσ, hΓ φ hmΓ⟩
  | _ + 1, _, _, _, .botL _ _ _, _, _, _, ρ, hΓ =>
      False.elim (hΓ .bot List.mem_cons_self)
  | _ + 1, _, _, _, .topR _ Δ _, _, _, _, ρ, _ => by
      dsimp only [kptSeqStratFuel]
      exact kptTail_wins_base α ρ (.top :: Δ) ⟨.top, List.mem_cons_self, rfl, trivial⟩
  | _ + 1, _, _, _, .basicAx _ Δ (φ := φ) hb _, _, _, _, ρ, _ => by
      dsimp only [kptSeqStratFuel]
      exact kptTail_wins_base α ρ (φ :: Δ)
        ⟨φ, List.mem_cons_self, relBasicAx_isRelSigma0b hb,
          (relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b hb)).mp
            (relBasicAx_sound α ρ hb)⟩
  | n + 1, _, _, _, .weakenL Γ Δ φ hφ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      exact kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        (fun χ hm => hΓ χ (.tail _ hm)) hΔ ρ (fun χ hm => hSat χ (.tail _ hm))
  | n + 1, _, _, _, .weakenR Γ Δ φ _ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        hΓ (fun χ hm => hΔ χ (.tail _ hm)) ρ hSat
      refine kptTail_wins_remapValid α ρ Δ (φ :: Δ) ((List.range Δ.length).map (· + 1))
        (fun idx hlt _ => ?_) Fin.elim0 _ hih
      refine ⟨by simp only [List.length_map, List.length_range]; exact hlt, ?_, ?_⟩
      · rw [list_getD_map_range_succ hlt, List.length_cons]; omega
      · rw [list_getD_map_range_succ hlt]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  | n + 1, _, _, _, .exchangeL (Γ := Γ) Δ hp h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      exact kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        (fun χ hm => hΓ χ (hp.mem_iff.mp hm)) hΔ ρ (fun χ hm => hSat χ (hp.mem_iff.mp hm))
  | n + 1, _, _, _, .exchangeR Γ (Δ := Δ) (Δ' := Δ') hp h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        hΓ (fun χ hm => hΔ χ (hp.mem_iff.mp hm)) ρ hSat
      refine kptTail_wins_remapValid α ρ Δ Δ' (permSlotTable Δ Δ') (fun idx hlt _ => ?_)
        Fin.elim0 _ hih
      have hsp := permSlotTable_spec hp hlt
      exact ⟨by simp only [permSlotTable, List.length_map]; exact hlt, hsp.1, hsp.2⟩
  | n + 1, _, _, _, .contractL Γ Δ φ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hΓ φ List.mem_cons_self
      have hφS : RelSat α ρ φ := hSat φ List.mem_cons_self
      exact kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        (fun χ hm => by rcases List.mem_cons.mp hm with rfl | h'; exact hφ0; exact hΓ χ h')
        hΔ ρ (fun χ hm => by rcases List.mem_cons.mp hm with rfl | h'; exact hφS; exact hSat χ h')
  | n + 1, _, _, _, .contractR Γ Δ φ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        hΓ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hΔ χ List.mem_cons_self
          · exact hΔ χ hm') ρ hSat
      refine kptTail_wins_remapValid α ρ (φ :: φ :: Δ) (φ :: Δ) (0 :: List.range (Δ.length + 1))
        (fun idx hlt _ => ?_) Fin.elim0 _ hih
      refine ⟨by simp only [List.length_cons, List.length_range] at hlt ⊢; omega, ?_, ?_⟩
      · cases idx with
        | zero => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            List.length_cons, Nat.zero_lt_succ]
        | succ m =>
            simp only [List.length_cons] at hlt
            have hm : m < Δ.length + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_range hm,
              Option.getD_some, List.length_cons]
            exact hm
      · cases idx with
        | zero => rfl
        | succ m =>
            simp only [List.length_cons] at hlt
            have hm : m < Δ.length + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_range hm,
              Option.getD_some]
  | n + 1, _, _, _, .negL Γ Δ φ hσ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ
      have hnsat : ¬ RelSat α ρ φ := hSat (.neg φ) List.mem_cons_self
      have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        (fun χ hm => hΓ χ (.tail _ hm))
        (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact isRelKPTGoal_of_isRelSigma0b hφ0
          · exact hΔ χ hm') ρ (fun χ hm => hSat χ (.tail _ hm))
      refine kptTail_wins_remapValid α ρ (φ :: Δ) Δ (0 :: List.range Δ.length)
        (fun idx hlt hok => ?_) Fin.elim0 _ hih
      cases idx with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
          exact False.elim (hnsat (hok hφ0))
      | succ j =>
          simp only [List.length_cons] at hlt
          have hj : j < Δ.length := by omega
          refine ⟨by simp only [List.length_cons, List.length_range]; omega, ?_, ?_⟩
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_range hj,
              Option.getD_some, hj]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_range hj,
              Option.getD_some]
  | n + 1, _, _, _, .negR Γ Δ φ hσ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ
      by_cases hp : RelSat α ρ φ
      · have hev0 : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 0 := by
          have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ true
            (evalSigma0b_one_of_sat α ρ hφ0 hp)
          simpa using this
        refine kptTail_wins_branch_neg α ρ (.neg φ :: Δ) _ hev0 Fin.elim0 _ _ ?_
        have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hφ0; exact hΓ χ hm')
          (fun χ hm => hΔ χ (.tail _ hm)) ρ
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hp; exact hSat χ hm')
        refine kptTail_wins_remapValid α ρ Δ (.neg φ :: Δ) ((List.range Δ.length).map (· + 1))
          (fun idx hlt _ => ?_) Fin.elim0 _ hih
        refine ⟨by simp only [List.length_map, List.length_range]; exact hlt,
          by rw [list_getD_map_range_succ hlt, List.length_cons]; omega, ?_⟩
        rw [list_getD_map_range_succ hlt]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      · have hev1 : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 1 := by
          have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ false
            (evalSigma0b_zero_of_not_sat α ρ hφ0 hp)
          simpa using this
        refine kptTail_wins_branch_pos α ρ (.neg φ :: Δ) _ hev1 Fin.elim0 _ _ ?_
        dsimp only [KPTTail.Wins, KPTValidSlot]
        rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero, fstNat_pairNat,
          sndNat_pairNat]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨⟨Nat.zero_lt_succ _, fun _ => hp⟩, Or.inl ?_⟩
        unfold KPTGoalWitness; simp only [IsRelSigma0b, hφ0, ↓reduceIte]; exact hp
  | n + 1, _, _, _, .conjL Γ Δ φ ψ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hcs : IsRelSigma0b (.conj φ ψ) = true := hΓ (.conj φ ψ) List.mem_cons_self
      simp only [IsRelSigma0b, Bool.and_eq_true] at hcs
      have hconj := hSat (.conj φ ψ) List.mem_cons_self
      exact kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
        (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hcs.1
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact hcs.2
            · exact hΓ χ (.tail _ hm''))
        hΔ ρ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hconj.1
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact hconj.2
            · exact hSat χ (.tail _ hm''))
  | n + 1, _, _, _, .conjR Γ Δ φ ψ hσ h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ.1
      have hψ0 : IsRelSigma0b ψ = true := hσ.2
      by_cases hc : RelSat α ρ φ ∧ RelSat α ρ ψ
      · have hev1 : evalRelPV1 α (relAndBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) ρ = 1 := by
          have := evalRelPV1_relAndBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ true true
            (evalSigma0b_one_of_sat α ρ hφ0 hc.1) (evalSigma0b_one_of_sat α ρ hψ0 hc.2)
          simpa using this
        refine kptTail_wins_branch_pos α ρ (.conj φ ψ :: Δ) _ hev1 Fin.elim0 _ _ ?_
        dsimp only [KPTTail.Wins, KPTValidSlot]
        rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero, fstNat_pairNat,
          sndNat_pairNat]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨⟨Nat.zero_lt_succ _, fun _ => hc⟩, Or.inl ?_⟩
        unfold KPTGoalWitness; simp only [IsRelSigma0b, hφ0, hψ0, Bool.and_self, ↓reduceIte]; exact hc
      · have hev0 : evalRelPV1 α (relAndBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) ρ = 0 := by
          by_cases hp : RelSat α ρ φ
          · have hnq : ¬ RelSat α ρ ψ := fun hq => hc ⟨hp, hq⟩
            have := evalRelPV1_relAndBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ true false
              (evalSigma0b_one_of_sat α ρ hφ0 hp) (evalSigma0b_zero_of_not_sat α ρ hψ0 hnq)
            simpa using this
          · by_cases hq : RelSat α ρ ψ
            · have := evalRelPV1_relAndBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ false true
                (evalSigma0b_zero_of_not_sat α ρ hφ0 hp) (evalSigma0b_one_of_sat α ρ hψ0 hq)
              simpa using this
            · have := evalRelPV1_relAndBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ false false
                (evalSigma0b_zero_of_not_sat α ρ hφ0 hp) (evalSigma0b_zero_of_not_sat α ρ hψ0 hq)
              simpa using this
        refine kptTail_wins_branch_neg α ρ (.conj φ ψ :: Δ) _ hev0 Fin.elim0 _ _ ?_
        by_cases hp : RelSat α ρ φ
        · have hnq : ¬ RelSat α ρ ψ := fun hq => hc ⟨hp, hq⟩
          have hevφ : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 0 := by
            have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ true
              (evalSigma0b_one_of_sat α ρ hφ0 hp)
            simpa using this
          refine kptTail_wins_branch_neg α ρ (.conj φ ψ :: Δ) _ hevφ Fin.elim0 _ _ ?_
          have hih := kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
            hΓ (fun χ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact isRelKPTGoal_of_isRelSigma0b hψ0
              · exact hΔ χ (.tail _ hm')) ρ hSat
          refine kptTail_wins_remapValid α ρ (ψ :: Δ) (.conj φ ψ :: Δ)
            (0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok => ?_) Fin.elim0 _ hih
          cases idx with
          | zero =>
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
              exact False.elim (hnq (hok hψ0))
          | succ j =>
              simp only [List.length_cons] at hlt
              have hj : j < Δ.length := by omega
              refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
                omega
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.getD_some]
        · have hevφ : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 1 := by
            have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ false
              (evalSigma0b_zero_of_not_sat α ρ hφ0 hp)
            simpa using this
          refine kptTail_wins_branch_pos α ρ (.conj φ ψ :: Δ) _ hevφ Fin.elim0 _ _ ?_
          have hih := kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
            hΓ (fun χ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact isRelKPTGoal_of_isRelSigma0b hφ0
              · exact hΔ χ (.tail _ hm')) ρ hSat
          refine kptTail_wins_remapValid α ρ (φ :: Δ) (.conj φ ψ :: Δ)
            (0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok => ?_) Fin.elim0 _ hih
          cases idx with
          | zero =>
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
              exact False.elim (hp (hok hφ0))
          | succ j =>
              simp only [List.length_cons] at hlt
              have hj : j < Δ.length := by omega
              refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
                omega
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.getD_some]
  | n + 1, _, _, _, .disjL Γ Δ φ ψ hσ h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ.1
      have hψ0 : IsRelSigma0b ψ = true := hσ.2
      have hdisj := hSat (.disj φ ψ) List.mem_cons_self
      by_cases hp : RelSat α ρ φ
      · refine kptTail_wins_branch_pos α ρ Δ _ (evalSigma0b_one_of_sat α ρ hφ0 hp) Fin.elim0 _ _ ?_
        exact kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hφ0; exact hΓ χ (.tail _ hm'))
          hΔ ρ (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hp; exact hSat χ (.tail _ hm'))
      · have hq : RelSat α ρ ψ := hdisj.resolve_left hp
        refine kptTail_wins_branch_neg α ρ Δ _ (evalSigma0b_zero_of_not_sat α ρ hφ0 hp) Fin.elim0 _ _ ?_
        exact kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hψ0; exact hΓ χ (.tail _ hm'))
          hΔ ρ (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hq; exact hSat χ (.tail _ hm'))
  | n + 1, _, _, _, .disjR Γ Δ φ ψ hσ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ.1
      have hψ0 : IsRelSigma0b ψ = true := hσ.2
      by_cases hd : RelSat α ρ φ ∨ RelSat α ρ ψ
      · have hev1 : evalRelPV1 α (relOrBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) ρ = 1 := by
          rcases hd with hp | hq
          · by_cases hq : RelSat α ρ ψ
            · have := evalRelPV1_relOrBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ true true
                (evalSigma0b_one_of_sat α ρ hφ0 hp) (evalSigma0b_one_of_sat α ρ hψ0 hq)
              simpa using this
            · have := evalRelPV1_relOrBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ true false
                (evalSigma0b_one_of_sat α ρ hφ0 hp) (evalSigma0b_zero_of_not_sat α ρ hψ0 hq)
              simpa using this
          · by_cases hp : RelSat α ρ φ
            · have := evalRelPV1_relOrBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ true true
                (evalSigma0b_one_of_sat α ρ hφ0 hp) (evalSigma0b_one_of_sat α ρ hψ0 hq)
              simpa using this
            · have := evalRelPV1_relOrBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ false true
                (evalSigma0b_zero_of_not_sat α ρ hφ0 hp) (evalSigma0b_one_of_sat α ρ hψ0 hq)
              simpa using this
        refine kptTail_wins_branch_pos α ρ (.disj φ ψ :: Δ) _ hev1 Fin.elim0 _ _ ?_
        dsimp only [KPTTail.Wins, KPTValidSlot]
        rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero, fstNat_pairNat,
          sndNat_pairNat]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨⟨Nat.zero_lt_succ _, fun _ => hd⟩, Or.inl ?_⟩
        unfold KPTGoalWitness; simp only [IsRelSigma0b, hφ0, hψ0, Bool.and_self, ↓reduceIte]; exact hd
      · have hnp : ¬ RelSat α ρ φ := fun hp => hd (Or.inl hp)
        have hnq : ¬ RelSat α ρ ψ := fun hq => hd (Or.inr hq)
        have hev0 : evalRelPV1 α (relOrBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)) ρ = 0 := by
          have := evalRelPV1_relOrBoolFn α (relSigma0bFunc φ) (relSigma0bFunc ψ) ρ false false
            (evalSigma0b_zero_of_not_sat α ρ hφ0 hnp) (evalSigma0b_zero_of_not_sat α ρ hψ0 hnq)
          simpa using this
        refine kptTail_wins_branch_neg α ρ (.disj φ ψ :: Δ) _ hev0 Fin.elim0 _ _ ?_
        have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
          hΓ (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b hφ0
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact isRelKPTGoal_of_isRelSigma0b hψ0
              · exact hΔ χ (.tail _ hm'')) ρ hSat
        refine kptTail_wins_remapValid α ρ (φ :: ψ :: Δ) (.disj φ ψ :: Δ)
          (0 :: 0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok => ?_) Fin.elim0 _ hih
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
            exact False.elim (hnp (hok hφ0))
        | succ m =>
            cases m with
            | zero =>
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.getD_some] at hok
                exact False.elim (hnq (hok hψ0))
            | succ j =>
                simp only [List.length_cons] at hlt
                have hj : j < Δ.length := by omega
                refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                    List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
                  omega
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                    List.getElem?_range hj, Option.map_some, Option.getD_some]
  | n + 1, _, _, _, .implL Γ Δ φ ψ hσ h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ
      have himpl0 : IsRelSigma0b (.impl φ ψ) = true := hΓ (.impl φ ψ) List.mem_cons_self
      have hψ0 : IsRelSigma0b ψ = true := by
        simp only [IsRelSigma0b, Bool.and_eq_true] at himpl0; exact himpl0.2
      have himpl := hSat (.impl φ ψ) List.mem_cons_self
      by_cases hp : RelSat α ρ φ
      · have hq : RelSat α ρ ψ := himpl hp
        have hev0 : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 0 := by
          have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ true
            (evalSigma0b_one_of_sat α ρ hφ0 hp)
          simpa using this
        refine kptTail_wins_branch_neg α ρ Δ _ hev0 Fin.elim0 _ _ ?_
        exact kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hψ0; exact hΓ χ (.tail _ hm'))
          hΔ ρ (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hq; exact hSat χ (.tail _ hm'))
      · have hev1 : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 1 := by
          have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ false
            (evalSigma0b_zero_of_not_sat α ρ hφ0 hp)
          simpa using this
        refine kptTail_wins_branch_pos α ρ Δ _ hev1 Fin.elim0 _ _ ?_
        have hih := kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => hΓ χ (.tail _ hm))
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b hφ0
            · exact hΔ χ hm') ρ (fun χ hm => hSat χ (.tail _ hm))
        refine kptTail_wins_remapValid α ρ (φ :: Δ) Δ (0 :: List.range Δ.length)
          (fun idx hlt hok => ?_) Fin.elim0 _ hih
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
            exact False.elim (hp (hok hφ0))
        | succ j =>
            simp only [List.length_cons] at hlt
            have hj : j < Δ.length := by omega
            refine ⟨by simp only [List.length_cons, List.length_range]; omega, ?_, ?_⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some, hj]
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some]
  | n + 1, _, _, _, .implR Γ Δ φ ψ hσ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hφ0 : IsRelSigma0b φ = true := hσ.1
      have hψ0 : IsRelSigma0b ψ = true := hσ.2
      by_cases hi : RelSat α ρ φ → RelSat α ρ ψ
      · have hev1 : evalRelPV1 α
            (relOrBoolFn (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ)) ρ = 1 := by
          by_cases hp : RelSat α ρ φ
          · have hq := hi hp
            have hnp : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 0 := by
              have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ true
                (evalSigma0b_one_of_sat α ρ hφ0 hp)
              simpa using this
            have := evalRelPV1_relOrBoolFn α (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ) ρ
              false true hnp (evalSigma0b_one_of_sat α ρ hψ0 hq)
            simpa using this
          · have hnp : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 1 := by
              have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ false
                (evalSigma0b_zero_of_not_sat α ρ hφ0 hp)
              simpa using this
            by_cases hq : RelSat α ρ ψ
            · have := evalRelPV1_relOrBoolFn α (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ) ρ
                true true hnp (evalSigma0b_one_of_sat α ρ hψ0 hq)
              simpa using this
            · have := evalRelPV1_relOrBoolFn α (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ) ρ
                true false hnp (evalSigma0b_zero_of_not_sat α ρ hψ0 hq)
              simpa using this
        refine kptTail_wins_branch_pos α ρ (.impl φ ψ :: Δ) _ hev1 Fin.elim0 _ _ ?_
        dsimp only [KPTTail.Wins, KPTValidSlot]
        rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero, fstNat_pairNat,
          sndNat_pairNat]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨⟨Nat.zero_lt_succ _, fun _ => hi⟩, Or.inl ?_⟩
        unfold KPTGoalWitness; simp only [IsRelSigma0b, hφ0, hψ0, Bool.and_self, ↓reduceIte]; exact hi
      · have hp : RelSat α ρ φ := by by_contra hnp; exact hi fun p => absurd p hnp
        have hnq : ¬ RelSat α ρ ψ := fun hq => hi fun _ => hq
        have hev0 : evalRelPV1 α
            (relOrBoolFn (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ)) ρ = 0 := by
          have hnp : evalRelPV1 α (relNotBoolFn (relSigma0bFunc φ)) ρ = 0 := by
            have := evalRelPV1_relNotBoolFn α (relSigma0bFunc φ) ρ true
              (evalSigma0b_one_of_sat α ρ hφ0 hp)
            simpa using this
          have := evalRelPV1_relOrBoolFn α (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ) ρ
            false false hnp (evalSigma0b_zero_of_not_sat α ρ hψ0 hnq)
          simpa using this
        refine kptTail_wins_branch_neg α ρ (.impl φ ψ :: Δ) _ hev0 Fin.elim0 _ _ ?_
        have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hφ0; exact hΓ χ hm')
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b hψ0
            · exact hΔ χ (.tail _ hm')) ρ
          (fun χ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hp; exact hSat χ hm')
        refine kptTail_wins_remapValid α ρ (ψ :: Δ) (.impl φ ψ :: Δ)
          (0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok => ?_) Fin.elim0 _ hih
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
            exact False.elim (hnq (hok hψ0))
        | succ j =>
            simp only [List.length_cons] at hlt
            have hj : j < Δ.length := by omega
            refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
              omega
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some]
  | _ + 1, _, _, _, .eqSubst t₁ t₂ φ hσ, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      have hsat : AnySat α ρ _ := relProof_sound α (.eqSubst t₁ t₂ φ hσ) ρ hΓ
      rcases hsat with ⟨δ, hm, hs⟩
      exact kptTail_wins_base α ρ _ ⟨δ, hm, by
        rcases List.mem_singleton.mp hm with rfl; rw [isRelSigma0b_subst]; exact hσ, hs⟩
  | n + 1, _, Γ, Δ, .cut _ _ χ hχ h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hχ0 : IsRelSigma0b χ = true := hχ
      by_cases hc : RelSat α ρ χ
      · refine kptTail_wins_branch_pos α ρ Δ _ (evalSigma0b_one_of_sat α ρ hχ0 hc) Fin.elim0 _ _ ?_
        exact kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
          (fun γ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hχ0; exact hΓ γ hm')
          hΔ ρ (fun γ hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hc; exact hSat γ hm')
      · refine kptTail_wins_branch_neg α ρ Δ _ (evalSigma0b_zero_of_not_sat α ρ hχ0 hc) Fin.elim0 _ _ ?_
        have hih := kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
          hΓ (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b hχ0
            · exact hΔ δ hm') ρ hSat
        refine kptTail_wins_remapValid α ρ (χ :: Δ) Δ (0 :: List.range Δ.length)
          (fun idx hlt hok => ?_) Fin.elim0 _ hih
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok
            exact False.elim (hc (hok hχ0))
        | succ j =>
            simp only [List.length_cons] at hlt
            have hj : j < Δ.length := by omega
            refine ⟨by simp only [List.length_cons, List.length_range]; omega, ?_, ?_⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some, hj]
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some]
  | _ + 1, _, _, _, .pind Γ Δ φ hok t h0 hs, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      have hsat : AnySat α ρ (φ.subst (relSubstOne t) :: Δ) :=
        relProof_sound α (.pind Γ Δ φ hok t h0 hs) ρ hΓ
      have hAll : AllRelSigma0b (φ.subst (relSubstOne t) :: Δ) := fun δ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · rw [isRelSigma0b_subst]; exact hok.1
        · exact hok.2 δ hm'
      exact kptTail_wins_base α ρ _ (anySigma0bSat_of_all α ρ hAll hsat)
  | _, _, _, _, .ind _ _ _ hok _ _ _, _, _, _, _, _ => False.elim (by cases hok.1)
  | _, _, _, _, .exBL _ _ _ _ hok _, _, _, _, _, _ =>
      False.elim (by rcases hok with h | h <;> cases h)
  | n + 1, _, _, _, .exBR Γ Δ t u φ hok h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      by_cases hute : RelSat α ρ (.le u t)
      · refine kptTail_wins_branch_pos α ρ (.exB t φ :: Δ) _
          (evalSigma0b_one_of_sat α ρ rfl hute) Fin.elim0 _ _ ?_
        split_ifs with hφ0
        · by_cases hφsat : RelSat α ρ (φ.subst (relSubstOne u))
          · refine kptTail_wins_branch_pos α ρ (.exB t φ :: Δ) _
              (evalSigma0b_one_of_sat α ρ (by rw [isRelSigma0b_subst]; exact hφ0) hφsat)
              Fin.elim0 _ _ ?_
            dsimp only [KPTTail.Wins, KPTValidSlot]
            rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero,
              evalRelPV1_termToFunc, fstNat_pairNat, sndNat_pairNat]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
            refine ⟨⟨Nat.zero_lt_succ _, fun hs => False.elim (by cases hs)⟩, Or.inl ?_⟩
            exact kptGoalWitness_exB_sigma0b α ρ t u φ hφ0 hute hφsat
          · refine kptTail_wins_branch_neg α ρ (.exB t φ :: Δ) _
              (evalSigma0b_zero_of_not_sat α ρ (by rw [isRelSigma0b_subst]; exact hφ0) hφsat)
              Fin.elim0 _ _ ?_
            have hih2 := kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
              hΓ (fun χ hm => by
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact isRelKPTGoal_substOne u hok
                · exact hΔ χ (.tail _ hm')) ρ hSat
            refine kptTail_wins_remapValid α ρ (φ.subst (relSubstOne u) :: Δ) (.exB t φ :: Δ)
              (0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok2 => ?_) Fin.elim0 _ hih2
            cases idx with
            | zero =>
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok2
                exact False.elim (hφsat (hok2 (by rw [isRelSigma0b_subst]; exact hφ0)))
            | succ j =>
                simp only [List.length_cons] at hlt
                have hj : j < Δ.length := by omega
                refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                    List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
                  omega
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                    List.getElem?_range hj, Option.map_some, Option.getD_some]
        · have hφf : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr hφ0
          obtain ⟨s, χ, rfl, hχ0⟩ := relBussForm_isRelKPTPi1_cases hok hφf
          have hih2 := kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
            hΓ (fun δ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact isRelKPTGoal_substOne u hok
              · exact hΔ δ (.tail _ hm')) ρ hSat
          exact kptTail_wins_setZeroWit α ρ t s χ u Δ hute Fin.elim0 _ hih2
      · refine kptTail_wins_branch_neg α ρ (.exB t φ :: Δ) _
          (evalSigma0b_zero_of_not_sat α ρ rfl hute) Fin.elim0 _ _ ?_
        have hih1 := kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
          hΓ (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b rfl
            · exact hΔ δ (.tail _ hm')) ρ hSat
        refine kptTail_wins_remapValid α ρ (.le u t :: Δ) (.exB t φ :: Δ)
          (0 :: ((List.range Δ.length).map (· + 1))) (fun idx hlt hok1 => ?_) Fin.elim0 _ hih1
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok1
            exact False.elim (hute (hok1 rfl))
        | succ j =>
            simp only [List.length_cons] at hlt
            have hj : j < Δ.length := by omega
            refine ⟨by simp only [List.length_cons, List.length_map, List.length_range]; omega, ?_, ?_⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some, List.length_cons]
              omega
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some]
  | n + 1, _, _, _, .allBR Γ Δ t φ hσ h, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel, KPTTail.Wins, KPTValidSlot]
      rw [evalRelPV1_zeroAddCast, evalRelPV1_relPairFn, evalRelPV1_zero, fstNat_pairNat,
        sndNat_pairNat]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨⟨Nat.zero_lt_succ _, fun hs => False.elim (by cases hs)⟩, ?_⟩
      by_cases hall : ∀ z : Nat, z ≤ evalRelTerm α ρ t → RelSat α (consEnv z ρ) φ
      · left
        unfold KPTGoalWitness; simp only [IsRelSigma0b, Bool.false_eq_true, ↓reduceIte]; exact hall
      · right; intro y₀ href
        unfold KPTRefutes at href
        simp only [IsRelSigma0b, Bool.false_eq_true, ↓reduceIte] at href
        have hih := kptSeqStratFuel_sound α n h (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · rfl
            · rcases List.mem_map.mp hm' with ⟨γ, hγ, rfl⟩
              rw [isRelSigma0b_weakenRelForm]; exact hΓ γ hγ)
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b hσ
            · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
              rw [isRelKPTGoal_weakenRelForm]; exact hΔ δ (.tail _ hδ))
          (consEnv y₀ ρ)
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [RelSat, evalRelTerm, consEnv_zero, weakenRelTerm, evalRelTerm_weaken]
              exact href.1
            · rcases List.mem_map.mp hm' with ⟨γ, hγ, rfl⟩
              exact (relSat_weaken α y₀ ρ γ).mpr (hSat γ hγ))
        have hsnoc : consEnv y₀ (Fin.elim0 : Fin 0 → Nat) = snocKPTEnv Fin.elim0 y₀ := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
        rw [hsnoc]
        exact kptTail_wins_shiftCtx α ρ t φ hσ Δ y₀ href.1 href.2 Fin.elim0 _ hih
  | _ + 1, _, _, _, .exSharpL Γ Δ t φ hok h, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      have hsat : AnySat α ρ Δ := relProof_sound α (.exSharpL Γ Δ t φ hok h) ρ hΓ
      exact kptTail_wins_base α ρ Δ (anySigma0bSat_of_all α ρ hok.2 hsat)
  | _ + 1, _, _, _, .exSharpR Γ Δ t u φ hok h₁ h₂, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      have hsat : AnySat α ρ (.exSharp t φ :: Δ) :=
        relProof_sound α (.exSharpR Γ Δ t u φ hok h₁ h₂) ρ hΓ
      have hAll : AllRelSigma0b (.exSharp t φ :: Δ) := fun δ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hok.1
        · exact hok.2 δ hm'
      exact kptTail_wins_base α ρ (.exSharp t φ :: Δ) (anySigma0bSat_of_all α ρ hAll hsat)
  | n + 1, _, _, _, .allSharpL Γ Δ t u φ hok h₁ h₂, hle, hΓ, hΔ, ρ, hSat => by
      dsimp only [kptSeqStratFuel]
      have hall := hSat (.allSharp t φ) List.mem_cons_self
      by_cases hleU : RelSat α ρ (.le u (relBitLenTerm t))
      · refine kptTail_wins_branch_pos α ρ Δ _
          (evalSigma0b_one_of_sat α ρ rfl hleU) Fin.elim0 _ _ ?_
        have hleU' : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
          simpa only [RelSat, evalRelTerm_bitLen] using hleU
        have hφu : RelSat α ρ (φ.subst (relSubstOne u)) :=
          (relSat_substOne α ρ u φ).mpr (hall (evalRelTerm α ρ u) hleU')
        exact kptSeqStratFuel_sound α n h₂ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · rw [isRelSigma0b_subst]; exact hok
            · exact hΓ χ (.tail _ hm'))
          hΔ ρ (fun χ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hφu
            · exact hSat χ (.tail _ hm'))
      · refine kptTail_wins_branch_neg α ρ Δ _
          (evalSigma0b_zero_of_not_sat α ρ rfl hleU) Fin.elim0 _ _ ?_
        have hih1 := kptSeqStratFuel_sound α n h₁ (by simp only [relProofDepth] at hle; omega)
          (fun χ hm => hΓ χ (.tail _ hm))
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact isRelKPTGoal_of_isRelSigma0b rfl
            · exact hΔ δ hm')
          ρ (fun χ hm => hSat χ (.tail _ hm))
        refine kptTail_wins_remapValid α ρ (.le u (relBitLenTerm t) :: Δ) Δ
          (0 :: List.range Δ.length) (fun idx hlt hok1 => ?_) Fin.elim0 _ hih1
        cases idx with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hok1
            exact False.elim (hleU (hok1 rfl))
        | succ j =>
            simp only [List.length_cons] at hlt
            have hj : j < Δ.length := by omega
            refine ⟨by simp only [List.length_cons, List.length_range]; omega, ?_, ?_⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some, hj]
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_range hj, Option.getD_some]
  | _ + 1, _, _, _, .allSharpR Γ Δ t φ hok h, _, _, _, ρ, hΓ => by
      dsimp only [kptSeqStratFuel]
      have hsat : AnySat α ρ (.allSharp t φ :: Δ) :=
        relProof_sound α (.allSharpR Γ Δ t φ hok h) ρ hΓ
      have hAll : AllRelSigma0b (.allSharp t φ :: Δ) := fun δ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hok.1
        · exact hok.2 δ hm'
      exact kptTail_wins_base α ρ (.allSharp t φ :: Δ) (anySigma0bSat_of_all α ρ hAll hsat)

/-- Encode a list of prior teacher replies `[z_{r-1}, …, z₀]` (newest first) into one `Nat`. -/
def packKPTHist : List Nat → Nat
  | [] => 0
  | z :: zs => pairNat z (packKPTHist zs)

private theorem consEnv_eq_packKPTHist {r : Nat} (z : Nat) (zs : List Nat) :
    ∀ i : Fin (r + 1),
      (consEnv z (fun j : Fin r => (zs.getD j.val 0))) i = (z :: zs).getD i.val 0 := by
  intro i
  cases i using Fin.cases <;> rfl

/-- Construct the `RelPV1Func (ctx + 1)` unpacking `hist` (`proj 0`) and `ρ` (`proj j.succ`)
into `RelPV1Func (r + ctx)`. -/
def unpackKPTHistArg (r ctx : Nat) (i : Fin (r + ctx)) : RelPV1Func (ctx + 1) :=
  if h : i.val < r then
    relFstFn (relSndPowFn i.val (.proj 0))
  else
    .proj ⟨(i.val - r) + 1, by omega⟩

private theorem evalRelPV1_unpackKPTHistArg (α : Oracle) (r ctx : Nat) (ρ : Fin ctx → Nat)
    (zs : List Nat) (hl : zs.length = r) (i : Fin (r + ctx)) :
    evalRelPV1 α (unpackKPTHistArg r ctx i) (consEnv (packKPTHist zs) ρ) =
      mergeKPTEnv (fun j : Fin r => zs.getD j.val 0) ρ i := by
  unfold unpackKPTHistArg mergeKPTEnv
  split_ifs with hlt
  · have hev : ∀ (m : Nat) (l : List Nat), m < l.length →
        fstNat ((sndNat^[m]) (packKPTHist l)) = l.getD m 0 := by
      intro m
      induction m with
      | zero =>
          intro l hml
          cases l with
          | nil => exact absurd hml (Nat.not_lt_zero _)
          | cons a _ => simp [packKPTHist, fstNat_pairNat]
      | succ m ih =>
          intro l hml
          cases l with
          | nil => exact absurd hml (Nat.not_lt_zero _)
          | cons a l' =>
              simp only [List.length_cons] at hml
              simp only [Function.iterate_succ_apply, packKPTHist, sndNat_pairNat]
              exact ih l' (Nat.lt_of_succ_lt_succ hml)
    simp only [evalRelPV1_relFstFn, evalRelPV1_relSndPowFn, evalRelPV1_proj, consEnv_zero]
    exact hev i.val zs (hl ▸ hlt)
  · rfl

/-- Flatten a `KPTTail ctx r` into a constant-length list `[w₀, …, w_{k-1}]` of homogeneous
`RelPV1Func (ctx + 1)` student functions taking `(consEnv (packKPTHist zs) ρ)` and outputting
the witness `sndNat (head (zs, ρ))`. -/
def KPTTail.toStudentList {ctx : Nat} : ∀ {r : Nat}, KPTTail ctx r → List (RelPV1Func (ctx + 1))
  | _, .nil => []
  | r, .cons hd tl =>
      relSndFn (.comp hd (unpackKPTHistArg r ctx)) :: tl.toStudentList

/-- `k`-round sequential KPT student–teacher game over a concrete list `[w₁, …, wₖ]` of `RelPV1Func`
student functions taking `(packKPTHist zs, ρ)` where `zs` lists prior teacher counterexamples in
newest-first order. -/
def KPTListWins (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (tTerm : RelPV1Term ctx) (sTerm : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 2)) :
    List (RelPV1Func (ctx + 1)) → List Nat → Prop
  | [], _ => False
  | w :: ws, zs =>
      let y := evalRelPV1 α w (consEnv (packKPTHist zs) ρ)
      (y ≤ evalRelTerm α ρ tTerm ∧
        ∀ z : Nat, z ≤ evalRelTerm α (consEnv y ρ) sTerm →
          RelSat α (consEnv z (consEnv y ρ)) φ) ∨
      ∀ z : Nat,
        ((¬ (y ≤ evalRelTerm α ρ tTerm) ∧ z = 0) ∨
          (y ≤ evalRelTerm α ρ tTerm ∧ z ≤ evalRelTerm α (consEnv y ρ) sTerm ∧
            ¬ RelSat α (consEnv z (consEnv y ρ)) φ)) →
        KPTListWins α ρ tTerm sTerm φ ws (z :: zs)

private theorem kptTail_wins_toStudentList (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (tTerm : RelPV1Term ctx) (sTerm : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 2)) :
    ∀ {r : Nat} (zs : List Nat) (_hl : zs.length = r) (p : KPTTail ctx r),
      p.Wins α ρ [.exB tTerm (.allB sTerm φ)] (fun j => zs.getD j.val 0) →
      KPTListWins α ρ tTerm sTerm φ p.toStudentList zs
  | _, _, _, .nil, hw => False.elim hw
  | r, zs, hl, .cons hd tl, hw => by
      dsimp only [KPTTail.Wins] at hw
      dsimp only [KPTTail.toStudentList, KPTListWins]
      let hist : Fin r → Nat := fun j => zs.getD j.val 0
      let out := evalRelPV1 α hd (mergeKPTEnv hist ρ)
      let y := sndNat out
      have hevW : evalRelPV1 α (relSndFn (.comp hd (unpackKPTHistArg r ctx)))
          (consEnv (packKPTHist zs) ρ) = y := by
        simp only [evalRelPV1_relSndFn, evalRelPV1_comp]
        congr 2; funext i; exact evalRelPV1_unpackKPTHistArg α r ctx ρ zs hl i
      rw [hevW]
      have hidx0 : fstNat out = 0 := by
        have hv : fstNat out < 1 := hw.1.1
        omega
      rcases hw.2 with hgoal | hcont
      · left
        dsimp only [y, out, hist] at hgoal ⊢
        rw [hidx0] at hgoal
        simpa only [KPTGoalWitness, IsRelSigma0b, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] using hgoal
      · right
        intro z hchal
        have href : KPTRefutes α ρ ([.exB tTerm (.allB sTerm φ)].getD (fstNat out) .bot) y z := by
          rw [hidx0]
          simp only [KPTRefutes, IsRelSigma0b, Bool.false_eq_true, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          rcases hchal with ⟨hbd, _⟩ | hrest
          · exact Or.inl hbd
          · exact Or.inr hrest
        have htl := hcont z href
        have henv : (fun j : Fin (r + 1) => (z :: zs).getD j.val 0) = consEnv z hist := by
          funext j; exact (consEnv_eq_packKPTHist z zs j).symm
        exact kptTail_wins_toStudentList α ρ tTerm sTerm φ (z :: zs)
          (by simp only [List.length_cons, hl]) tl (by rwa [henv])

/-- **Relativized KPT (1991) Student–Teacher Witnessing (`pv1Alpha_kpt_witnessing_seq`)**:
Every `PV1AlphaSeqProof` of a `∀Σ₂ᵇ(α)` formula `⊢ ∃y ≤ t(x), ∀z ≤ s(x, y), φ(x, y, z)` (with
`IsRelSigma0b φ = true`) constructively extracts a finite list `[w₁, …, wₖ]` of `RelPV1Func`
student functions (`k` constant independent of `α` and `x`) winning `KPTListWins` across every
oracle `α : Oracle` and input assignment `ρ : Fin ctx → Nat`. -/
def pv1Alpha_kpt_witnessing_seq {ctx : Nat} (t : RelPV1Term ctx) (s : RelPV1Term (ctx + 1))
    (φ : RelBussForm (ctx + 2)) (hφ0 : IsRelSigma0b φ = true)
    (π : PV1AlphaSeqProof ctx [] [.exB t (.allB s φ)]) :
    { ws : List (RelPV1Func (ctx + 1)) //
      ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        KPTListWins α ρ t s φ ws [] } :=
  let strat := kptSeqStratFuel (relProofDepth π) π
  ⟨strat.toStudentList, fun α ρ =>
    kptTail_wins_toStudentList α ρ t s φ [] rfl strat (by
      have hwin := kptSeqStratFuel_sound α (relProofDepth π) π le_rfl
        (fun _ hm => False.elim (List.not_mem_nil hm))
        (fun δ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [IsRelKPTGoal, IsRelKPTPi1, hφ0]
          · exact False.elim (List.not_mem_nil hm'))
        ρ (fun _ hm => False.elim (List.not_mem_nil hm))
      convert hwin
      exact Fin.elim0 ‹_›)⟩

/-- Relativized KPT witnessing directly from `PV1AlphaProof` (`pv1Open`) via embedding into
`PV1AlphaSeqProof`. -/
def pv1Alpha_kpt_witnessing {ctx : Nat} (t : RelPV1Term ctx) (s : RelPV1Term (ctx + 1))
    (φ : RelBussForm (ctx + 2)) (hφ0 : IsRelSigma0b φ = true)
    (π : PV1AlphaProof ctx [] [.exB t (.allB s φ)]) :
    { ws : List (RelPV1Func (ctx + 1)) //
      ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        KPTListWins α ρ t s φ ws [] } :=
  pv1Alpha_kpt_witnessing_seq t s φ hφ0 (pv1Alpha_to_pv1AlphaSeq π)

/-! ### Section 1B: Stateful Adversary Evaluator `evalRelPV1Adv` & Query-Agreement Bridge -/

/-- Query-logging `LRN` evaluator against a stateful oracle `step : S → Nat → Nat × S`. -/
def evalRelLRNAdv {S : Type}
    (base : S → Nat × S × List (Nat × Nat))
    (step0 step1 : Nat → Nat → S → Nat × S × List (Nat × Nat))
    (bound : Nat → S → Nat × S × List (Nat × Nat))
    (st : S) : Nat → Nat × S × List (Nat × Nat)
  | 0 => base st
  | m + 1 =>
      let cur := m + 1
      let prevRes := evalRelLRNAdv base step0 step1 bound st (cur / 2)
      let stepRes := if cur % 2 = 0 then step0 cur prevRes.1 prevRes.2.1
                     else step1 cur prevRes.1 prevRes.2.1
      let bdRes := bound cur stepRes.2.1
      (Nat.min stepRes.1 bdRes.1, bdRes.2.1, prevRes.2.2 ++ stepRes.2.2 ++ bdRes.2.2)
termination_by x => x
decreasing_by omega

/-- Thread state `S` sequentially across a `Fin m`-indexed array of state-passing computations. -/
def seqRelAdv {S : Type} :
    ∀ {m : Nat}, (Fin m → S → Nat × S × List (Nat × Nat)) → S →
      (Fin m → Nat) × S × List (Nat × Nat)
  | 0, _, st => (Fin.elim0, st, [])
  | _ + 1, fs, st =>
      let r0 := fs 0 st
      let rRest := seqRelAdv (fun i => fs i.succ) r0.2.1
      (consEnv r0.1 rRest.1, rRest.2.1, r0.2.2 ++ rRest.2.2)

/-- Stateful adversary evaluator returning `(value, final_state, query_answer_log)` for any
`f : RelPV1Func k` and oracle transition `step : S → Nat → Nat × S`. -/
def evalRelPV1Adv {S : Type} (step : S → Nat → Nat × S) :
    ∀ {k : Nat}, RelPV1Func k → (Fin k → Nat) → S → Nat × S × List (Nat × Nat)
  | _, .zero _, _, st => (0, st, [])
  | _, .proj i, xs, st => (xs i, st, [])
  | _, .s0, xs, st => (2 * xs 0, st, [])
  | _, .s1, xs, st => (2 * xs 0 + 1, st, [])
  | _, .half, xs, st => (xs 0 / 2, st, [])
  | _, .smash, xs, st => (smash (xs 0) (xs 1), st, [])
  | _, .cond, xs, st => (if xs 0 = 0 then xs 2 else xs 1, st, [])
  | _, .eqB, xs, st => (if xs 0 = xs 1 then 1 else 0, st, [])
  | _, .leB, xs, st => (if xs 0 ≤ xs 1 then 1 else 0, st, [])
  | _, .comp g hs, xs, st =>
      let argsRes := seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st
      let gRes := evalRelPV1Adv step g argsRes.1 argsRes.2.1
      (gRes.1, gRes.2.1, argsRes.2.2 ++ gRes.2.2)
  | _, .lrn base step0 step1 bound, xs, st =>
      let rest := tailEnv xs
      evalRelLRNAdv
        (fun s => evalRelPV1Adv step base rest s)
        (fun cur prev s => evalRelPV1Adv step step0 (consEnv cur (consEnv prev rest)) s)
        (fun cur prev s => evalRelPV1Adv step step1 (consEnv cur (consEnv prev rest)) s)
        (fun cur s => evalRelPV1Adv step bound (consEnv cur rest) s)
        st (xs 0)
  | _, .oracle, xs, st =>
      let res := step st (xs 1)
      (Nat.min res.1 (xs 0), res.2, [(xs 1, res.1)])

private theorem seqRelAdv_eq_of_agree {S : Type} (α : Oracle) :
    ∀ {m : Nat} (fs : Fin m → S → Nat × S × List (Nat × Nat))
      (gs : Fin m → Nat × List Nat) (st : S),
      (∀ j s, (∀ p ∈ (fs j s).2.2, α p.1 = p.2) →
        (gs j).1 = (fs j s).1 ∧ (gs j).2 = (fs j s).2.2.map Prod.fst) →
      (∀ p ∈ (seqRelAdv fs st).2.2, α p.1 = p.2) →
      (seqRelAdv fs st).1 = (seqRelResults gs).1 ∧
      (seqRelResults gs).2 = (seqRelAdv fs st).2.2.map Prod.fst
  | 0, _, _, _, _, _ => ⟨funext fun i => Fin.elim0 i, rfl⟩
  | _ + 1, fs, gs, st, hjs, hlog => by
      simp only [seqRelAdv, seqRelResults] at hlog ⊢
      have h0 := hjs 0 st fun p hp => hlog p (List.mem_append_left _ hp)
      have hRest := seqRelAdv_eq_of_agree α (fun i => fs i.succ) (fun i => gs i.succ)
        (fs 0 st).2.1 (fun i s => hjs i.succ s)
        (fun p hp => hlog p (List.mem_append_right _ hp))
      rw [h0.1, h0.2, hRest.1, hRest.2, List.map_append]
      exact ⟨rfl, rfl⟩

/-- **Adversary Soundness Lemma (`evalRelPV1Adv_eq_of_agree`)**:
Whenever an oracle `α : Nat → Nat` agrees with every `(query, answer)` pair recorded in the log of
`evalRelPV1Adv step f xs st`, evaluating `f` directly against `α` produces the exact same output
and query trace. -/
theorem evalRelPV1Adv_eq_of_agree {S : Type} (step : S → Nat → Nat × S) (α : Oracle) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : S),
      (∀ p ∈ (evalRelPV1Adv step f xs st).2.2, α p.1 = p.2) →
      evalRelPV1 α f xs = (evalRelPV1Adv step f xs st).1 ∧
      (evalRelPV1WithQueries f α xs).2 = (evalRelPV1Adv step f xs st).2.2.map Prod.fst
  | _, .zero _, _, _, _ | _, .proj _, _, _, _ | _, .s0, _, _, _
  | _, .s1, _, _, _ | _, .half, _, _, _ | _, .smash, _, _, _
  | _, .cond, _, _, _ | _, .eqB, _, _, _ | _, .leB, _, _, _ => ⟨rfl, rfl⟩
  | _, .oracle, xs, st, hlog => by
      simp only [evalRelPV1, evalRelPV1Adv, evalRelPV1WithQueries] at hlog ⊢
      have hq : α (xs 1) = (step st (xs 1)).1 := hlog (xs 1, (step st (xs 1)).1) (by simp)
      rw [hq]; exact ⟨rfl, rfl⟩
  | _, .comp g hs, xs, st, hlog => by
      simp only [evalRelPV1, evalRelPV1Adv, evalRelPV1WithQueries] at hlog ⊢
      have hseq := seqRelAdv_eq_of_agree α
        (fun j s => evalRelPV1Adv step (hs j) xs s)
        (fun j => evalRelPV1WithQueries (hs j) α xs)
        st (fun j s hp => evalRelPV1Adv_eq_of_agree step α (hs j) xs s hp)
        (fun p hp => hlog p (List.mem_append_left _ hp))
      have hg := evalRelPV1Adv_eq_of_agree step α g
        (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1
        (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).2.1
        (fun p hp => hlog p (List.mem_append_right _ hp))
      have hfst :
          (evalRelPV1WithQueries g α
            (seqRelResults fun j => evalRelPV1WithQueries (hs j) α xs).1).1 =
          (evalRelPV1Adv step g (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1
            (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).2.1).1 := by
        rw [← hseq.1]; simpa only [evalRelPV1] using hg.1
      have hsnd :
          (evalRelPV1WithQueries g α
            (seqRelResults fun j => evalRelPV1WithQueries (hs j) α xs).1).2 =
          List.map Prod.fst (evalRelPV1Adv step g
            (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1
            (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).2.1).2.2 := by
        rw [← hseq.1]; exact hg.2
      rw [hfst, List.map_append, hseq.2, hsnd]
      exact ⟨rfl, rfl⟩
  | _, .lrn base step0 step1 bound, xs, st, hlog => by
      simp only [evalRelPV1, evalRelPV1Adv, evalRelPV1WithQueries] at hlog ⊢
      let rest := tailEnv xs
      have hgen : ∀ cur : Nat,
          (∀ p ∈ (evalRelLRNAdv
            (fun s => evalRelPV1Adv step base rest s)
            (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
            (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
            (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st cur).2.2, α p.1 = p.2) →
          evalRelLRNWithQueries
            (evalRelPV1WithQueries base α rest)
            (fun c pr => evalRelPV1WithQueries step0 α (consEnv c (consEnv pr rest)))
            (fun c pr => evalRelPV1WithQueries step1 α (consEnv c (consEnv pr rest)))
            (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur =
          ((evalRelLRNAdv
              (fun s => evalRelPV1Adv step base rest s)
              (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
              (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
              (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st cur).1,
           (evalRelLRNAdv
              (fun s => evalRelPV1Adv step base rest s)
              (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
              (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
              (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st cur).2.2.map Prod.fst) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ih =>
            intro hq
            cases c with
            | zero =>
                rw [evalRelLRNAdv, evalRelLRNWithQueries]
                rw [evalRelLRNAdv] at hq
                have hb := evalRelPV1Adv_eq_of_agree step α base rest st hq
                exact Prod.ext hb.1 hb.2
            | succ m =>
                rw [evalRelLRNAdv] at hq
                rw [evalRelLRNWithQueries, evalRelLRNAdv]
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv step base rest s)
                  (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
                  (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
                  (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st ((m + 1) / 2)
                have hprev := ih ((m + 1) / 2) (by omega) fun p hp =>
                  hq p (List.mem_append_left _ (List.mem_append_left _ hp))
                rw [hprev]
                let hstep_res :=
                  (if (m + 1) % 2 = 0 then
                    evalRelPV1Adv step step0 (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1
                  else
                    evalRelPV1Adv step step1 (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1)
                have hbd := evalRelPV1Adv_eq_of_agree step α bound (consEnv (m + 1) rest)
                  ((if (m + 1) % 2 = 0 then
                      evalRelPV1Adv step step0 (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1
                    else
                      evalRelPV1Adv step step1 (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1).2.1)
                  fun p hp => hq p (List.mem_append_right _ hp)
                have hstep :
                    (if (m + 1) % 2 = 0 then
                      evalRelPV1WithQueries step0 α (consEnv (m + 1) (consEnv prev.1 rest))
                    else
                      evalRelPV1WithQueries step1 α (consEnv (m + 1) (consEnv prev.1 rest))) =
                    (hstep_res.1, hstep_res.2.2.map Prod.fst) := by
                  dsimp only [hstep_res]
                  split_ifs with hmod
                  · have hs := evalRelPV1Adv_eq_of_agree step α step0
                      (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1 fun p hp =>
                      hq p (List.mem_append_left _ (List.mem_append_right _ (by
                        simp only [hmod, ↓reduceIte]; exact hp)))
                    exact Prod.ext hs.1 hs.2
                  · have hs := evalRelPV1Adv_eq_of_agree step α step1
                      (consEnv (m + 1) (consEnv prev.1 rest)) prev.2.1 fun p hp =>
                      hq p (List.mem_append_left _ (List.mem_append_right _ (by
                        simp only [hmod, ↓reduceIte]; exact hp)))
                    exact Prod.ext hs.1 hs.2
                change (let p := (evalRelLRNAdv (fun s => evalRelPV1Adv step base rest s)
                    (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
                    (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
                    (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st ((m + 1) / 2))
                  let s := if (m + 1) % 2 = 0 then
                    evalRelPV1WithQueries step0 α (consEnv (m + 1) (consEnv p.1 rest))
                  else
                    evalRelPV1WithQueries step1 α (consEnv (m + 1) (consEnv p.1 rest))
                  let b := evalRelPV1WithQueries bound α (consEnv (m + 1) rest)
                  (Nat.min s.1 b.1,
                    ((List.map Prod.fst p.2.2 ++ s.2) ++ b.2))) = _
                dsimp only
                rw [hstep, show evalRelPV1WithQueries bound α (consEnv (m + 1) rest) =
                    (_, _) from Prod.ext hbd.1 hbd.2, List.map_append, List.map_append]
      have hres := hgen (xs 0) hlog
      exact ⟨congrArg Prod.fst hres, congrArg Prod.snd hres⟩

/-- Uniform polynomial upper bound on the query log length of `evalRelPV1Adv`. -/
theorem evalRelPV1Adv_poly_bitLen {S : Type} (step : S → Nat → Nat × S) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : S),
      bitLen (evalRelPV1Adv step f xs st).1 ≤ (relLenPoly f).eval (maxBitLen xs) ∧
      (evalRelPV1Adv step f xs st).2.2.length ≤ (relQueryPoly f).eval (maxBitLen xs) := by
  intro k f xs st
  induction f generalizing st with
  | zero _ | proj _ | s0 | s1 | half | cond | eqB | leB =>
      refine ⟨?_, Nat.zero_le _⟩
      first
      | (simp only [evalRelPV1Adv, bitLen_zero, relLenPoly, PolyBound.eval_const]; omega)
      | (simp only [evalRelPV1Adv, relLenPoly, PolyBound.eval_id]
         first
         | (exact Nat.le_trans (bitLen_le_maxBitLen xs _) (Nat.le_succ _))
         | (exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1))
         | (rw [bitLen_s1]; exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1)
         | (rw [bitLen_div_two]; have := bitLen_le_maxBitLen xs 0; omega)
         | (split_ifs
            · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
            · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)))
      | (simp only [evalRelPV1Adv, relLenPoly, PolyBound.eval_const]
         split_ifs <;> simp only [bitLen_one, bitLen_zero] <;> omega)
  | smash =>
      refine ⟨?_, Nat.zero_le _⟩
      simp only [evalRelPV1Adv, bitLen_smash, relLenPoly, PolyBound.eval, Nat.one_mul]
      have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
      have hsq := sq_succ_bound_rel (maxBitLen xs); omega
  | oracle =>
      simp only [evalRelPV1Adv, List.length_singleton, relLenPoly, relQueryPoly,
        PolyBound.eval_id, PolyBound.eval_const]
      exact ⟨Nat.le_trans (bitLen_min_le_right _ _)
        (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)), by omega⟩
  | @comp m k' g hs ihg ihhs =>
      simp only [evalRelPV1Adv, List.length_append, relLenPoly, relQueryPoly]
      let M := maxBitLen xs
      have hseq : ∀ {n : Nat} (fs : Fin n → S → Nat × S × List (Nat × Nat))
          (psL psQ : Fin n → PolyBound)
          (ihs : ∀ j s, bitLen (fs j s).1 ≤ (psL j).eval M ∧ (fs j s).2.2.length ≤ (psQ j).eval M)
          (s : S),
          (∀ j, bitLen ((seqRelAdv fs s).1 j) ≤ (psL j).eval M) ∧
          (seqRelAdv fs s).2.2.length ≤ (sumPolyFin psQ).eval M := by
        intro n
        induction n with
        | zero => intro _ _ _ _ _; exact ⟨fun j => Fin.elim0 j, Nat.zero_le _⟩
        | succ n ihn =>
            intro fs psL psQ ihs s
            simp only [seqRelAdv, List.length_append, sumPolyFin]
            have h0 := ihs 0 s
            have hr := ihn (fun i => fs i.succ) (fun i => psL i.succ) (fun i => psQ i.succ)
              (fun i s' => ihs i.succ s') (fs 0 s).2.1
            refine ⟨fun j => ?_, Nat.le_trans (Nat.add_le_add h0.2 hr.2) (PolyBound.le_eval_add _ _ M)⟩
            cases j using Fin.cases with
            | zero => exact h0.1
            | succ i => exact hr.1 i
      have hsSpec := hseq (fun j s => evalRelPV1Adv step (hs j) xs s)
        (fun j => relLenPoly (hs j)) (fun j => relQueryPoly (hs j))
        (fun j s => ihhs j xs s) st
      have hys : maxBitLen (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1 ≤
          (maxPolyFin (fun j => relLenPoly (hs j))).eval M :=
        maxBitLen_le fun j => Nat.le_trans (hsSpec.1 j)
          (le_eval_maxPolyFin (fun j => relLenPoly (hs j)) j M)
      have hgSpec := ihg (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1
        (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).2.1
      refine ⟨Nat.le_trans hgSpec.1 (Nat.le_trans ((relLenPoly g).eval_mono hys)
          (PolyBound.le_eval_comp _ _ M)), ?_⟩
      have hgQ : (evalRelPV1Adv step g
          (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).1
          (seqRelAdv (fun j s => evalRelPV1Adv step (hs j) xs s) st).2.1).2.2.length ≤
          ((relQueryPoly g).comp (maxPolyFin (fun j => relLenPoly (hs j)))).eval M :=
        Nat.le_trans hgSpec.2 (Nat.le_trans ((relQueryPoly g).eval_mono hys)
          (PolyBound.le_eval_comp _ _ M))
      exact Nat.le_trans (Nat.add_le_add hsSpec.2 hgQ) (PolyBound.le_eval_add _ _ M)
  | @lrn k' base step0 step1 bound ihBase ih0 ih1 ihBound =>
      simp only [evalRelPV1Adv, relLenPoly, relQueryPoly]
      let M := maxBitLen xs; let rest := tailEnv xs
      have hrest : maxBitLen rest ≤ M := maxBitLen_tailEnv_le xs
      let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
      let perBit := (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).add
        (relQueryPoly bound)
      have hgen : ∀ cur : Nat, cur ≤ xs 0 →
          let res := evalRelLRNAdv
            (fun s => evalRelPV1Adv step base rest s)
            (fun c pr s => evalRelPV1Adv step step0 (consEnv c (consEnv pr rest)) s)
            (fun c pr s => evalRelPV1Adv step step1 (consEnv c (consEnv pr rest)) s)
            (fun c s => evalRelPV1Adv step bound (consEnv c rest) s) st cur
          bitLen res.1 ≤ ((relLenPoly base).max (relLenPoly bound)).eval M ∧
          res.2.2.length ≤ (relQueryPoly base).eval M + bitLen cur * perBit.eval M := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero =>
                dsimp only
                simp only [evalRelLRNAdv, bitLen_zero, Nat.zero_mul, Nat.add_zero]
                have hb := ihBase rest st
                exact ⟨Nat.le_trans hb.1 (Nat.le_trans ((relLenPoly base).eval_mono hrest)
                    (PolyBound.le_eval_max_left _ _ M)),
                  Nat.le_trans hb.2 ((relQueryPoly base).eval_mono hrest)⟩
            | succ m =>
                let c := m + 1
                have ih_div := ih (c / 2) (by omega) (by omega)
                have hbit_c : bitLen c = bitLen (c / 2) + 1 := bitLen_pos (by omega)
                dsimp only
                simp only [evalRelLRNAdv, List.length_append]
                have hcM : maxBitLen (consEnv c rest) ≤ M := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0), hrest⟩
                have hMle : M ≤ prevLen.eval M :=
                  Nat.le_trans (Nat.le_succ M) (by
                    simpa only [PolyBound.eval_id] using
                      PolyBound.le_eval_max_left PolyBound.id
                        ((relLenPoly base).max (relLenPoly bound)) M)
                let prevRes := evalRelLRNAdv
                  (fun s => evalRelPV1Adv step base rest s)
                  (fun c' pr s => evalRelPV1Adv step step0 (consEnv c' (consEnv pr rest)) s)
                  (fun c' pr s => evalRelPV1Adv step step1 (consEnv c' (consEnv pr rest)) s)
                  (fun c' s => evalRelPV1Adv step bound (consEnv c' rest) s) st (c / 2)
                let prevV := prevRes.1
                let stepRes := if c % 2 = 0 then
                  evalRelPV1Adv step step0 (consEnv c (consEnv prevV rest)) prevRes.2.1
                else
                  evalRelPV1Adv step step1 (consEnv c (consEnv prevV rest)) prevRes.2.1
                have hprevM : maxBitLen (consEnv c (consEnv prevV rest)) ≤ prevLen.eval M := by
                  rw [maxBitLen_consEnv, maxBitLen_consEnv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0)) hMle,
                     Nat.max_le.mpr
                      ⟨Nat.le_trans ih_div.1 (PolyBound.le_eval_max_right PolyBound.id _ M),
                       Nat.le_trans hrest hMle⟩⟩
                have hbd := ihBound (consEnv c rest) stepRes.2.1
                have hstepQ : stepRes.2.2.length ≤
                    (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M := by
                  dsimp only [stepRes]
                  split_ifs
                  · exact Nat.le_trans (ih0 _ _).2
                      (Nat.le_trans (PolyBound.le_eval_max_left _ _ _)
                        (Nat.le_trans (((relQueryPoly step0).max (relQueryPoly step1)).eval_mono hprevM)
                          (PolyBound.le_eval_comp _ _ M)))
                  · exact Nat.le_trans (ih1 _ _).2
                      (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
                        (Nat.le_trans (((relQueryPoly step0).max (relQueryPoly step1)).eval_mono hprevM)
                          (PolyBound.le_eval_comp _ _ M)))
                have hbdQ : _ ≤ (relQueryPoly bound).eval M :=
                  Nat.le_trans hbd.2 ((relQueryPoly bound).eval_mono hcM)
                have hbitQ := Nat.le_trans (Nat.add_le_add hstepQ hbdQ) (PolyBound.le_eval_add _ _ M)
                refine ⟨Nat.le_trans (bitLen_min_le_right _ _)
                  (Nat.le_trans hbd.1 (Nat.le_trans ((relLenPoly bound).eval_mono hcM)
                    (PolyBound.le_eval_max_right _ _ M))), ?_⟩
                rw [hbit_c, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                dsimp only [c, stepRes, prevV, prevRes] at hbitQ ih_div ⊢
                exact Nat.le_trans (Nat.add_le_add ih_div.2 hbitQ) (by
                  dsimp only [perBit]; omega)
      have hres := hgen (xs 0) (Nat.le_refl _)
      have hbit0 : bitLen (xs 0) ≤ PolyBound.id.eval M := by
        simp only [PolyBound.eval_id]
        exact Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)
      have hmul : bitLen (xs 0) * perBit.eval M ≤ (PolyBound.id.mul perBit).eval M := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hbit0
      exact ⟨hres.1, Nat.le_trans hres.2
        (Nat.le_trans (Nat.add_le_add_left hmul _) (PolyBound.le_eval_add _ _ M))⟩

/-! ## Section 1C: Shared Term Lemmas, Sequent Combinators & Adversary Helpers -/

private theorem sepVec2_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (fun j => (relVec2 a b j).subst σ) = relVec2 (a.subst σ) (b.subst σ) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl

private theorem sepVec2_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (a b : RelPV1Term ctx₁) :
    (fun j => (relVec2 a b j).rename f) = relVec2 (a.rename f) (b.rename f) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl

private theorem sepVec3_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b c : RelPV1Term ctx₁) :
    (fun j => (relVec3 a b c j).subst σ) = relVec3 (a.subst σ) (b.subst σ) (c.subst σ) :=
  funext fun j => by dsimp only [relVec3, vec3]; split_ifs <;> rfl

private theorem sepVec3_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (a b c : RelPV1Term ctx₁) :
    (fun j => (relVec3 a b c j).rename f) = relVec3 (a.rename f) (b.rename f) (c.rename f) :=
  funext fun j => by dsimp only [relVec3, vec3]; split_ifs <;> rfl

/-- Composition of two variable renamings on `RelPV1Term`. -/
theorem sepRelPV1Term_rename_rename {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename]
      congr 1; funext j; exact sepRelPV1Term_rename_rename r₁ r₂ (args j)

/-- Identity renaming on `RelPV1Term`. -/
theorem sepRelPV1Term_rename_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename]
      congr 1; funext j; exact sepRelPV1Term_rename_id (args j)

/-- Identity substitution on `RelPV1Term`. -/
theorem sepRelPV1Term_subst_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.subst]
      congr 1; funext j; exact sepRelPV1Term_subst_id (args j)

/-- Commutation of renaming and substitution on `RelPV1Term`. -/
theorem sepRelPV1Term_rename_subst {a b c d : Nat} (r : Fin a → Fin b) (r' : Fin c → Fin d)
    (σ₁ : Fin a → RelPV1Term c) (σ₂ : Fin b → RelPV1Term d)
    (h : ∀ i, σ₂ (r i) = (σ₁ i).rename r') :
    ∀ t : RelPV1Term a, (t.rename r).subst σ₂ = (t.subst σ₁).rename r'
  | .var i => h i
  | .app f args => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]
      congr 1; funext j; exact sepRelPV1Term_rename_subst r r' σ₁ σ₂ h (args j)

/-- Substitution distributes over `relS1Term`. -/
@[simp] theorem relS1Term_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relS1Term t).subst σ = relS1Term (t.subst σ) := rfl

/-- Renaming distributes over `relS1Term`. -/
@[simp] theorem relS1Term_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relS1Term t).rename f = relS1Term (t.rename f) := rfl

/-- Substitution distributes over `relHalfTerm`. -/
@[simp] theorem relHalfTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relHalfTerm t).subst σ = relHalfTerm (t.subst σ) := rfl

/-- Renaming distributes over `relHalfTerm`. -/
@[simp] theorem relHalfTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relHalfTerm t).rename f = relHalfTerm (t.rename f) := rfl

/-- Substitution distributes over `relSuccTerm`. -/
@[simp] theorem relSuccTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relSuccTerm t).subst σ = relSuccTerm (t.subst σ) := rfl

/-- Renaming distributes over `relSuccTerm`. -/
@[simp] theorem relSuccTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relSuccTerm t).rename f = relSuccTerm (t.rename f) := rfl

/-- Substitution distributes over `relPredTerm`. -/
@[simp] theorem relPredTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) : (relPredTerm t).subst σ = relPredTerm (t.subst σ) := rfl

/-- Renaming distributes over `relPredTerm`. -/
@[simp] theorem relPredTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) : (relPredTerm t).rename f = relPredTerm (t.rename f) := rfl

/-- Substitution distributes over `relPairTerm`. -/
@[simp] theorem relPairTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) : (relPairTerm a b).subst σ = relPairTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel pairPV1Func)) (sepVec2_subst σ a b)

/-- Renaming distributes over `relPairTerm`. -/
@[simp] theorem relPairTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (a b : RelPV1Term ctx₁) : (relPairTerm a b).rename f = relPairTerm (a.rename f) (b.rename f) :=
  congrArg (RelPV1Term.app (liftPureToRel pairPV1Func)) (sepVec2_rename f a b)

/-- Substitution distributes over `relPadAppendTerm`. -/
@[simp] theorem relPadAppendTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (wm arr v : RelPV1Term ctx₁) :
    (relPadAppendTerm wm arr v).subst σ = relPadAppendTerm (wm.subst σ) (arr.subst σ) (v.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel padAppendPV1Func)) (sepVec3_subst σ wm arr v)

/-- Renaming distributes over `relPadAppendTerm`. -/
@[simp] theorem relPadAppendTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (wm arr v : RelPV1Term ctx₁) :
    (relPadAppendTerm wm arr v).rename f =
      relPadAppendTerm (wm.rename f) (arr.rename f) (v.rename f) :=
  congrArg (RelPV1Term.app (liftPureToRel padAppendPV1Func)) (sepVec3_rename f wm arr v)

/-- Substitution distributes over `relSeqGetTerm`. -/
@[simp] theorem relSeqGetTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (s y : RelPV1Term ctx₁) : (relSeqGetTerm s y).subst σ = relSeqGetTerm (s.subst σ) (y.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel seqGetPV1Func)) (sepVec2_subst σ s y)

/-- Renaming distributes over `relSeqGetTerm`. -/
@[simp] theorem relSeqGetTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (s y : RelPV1Term ctx₁) :
    (relSeqGetTerm s y).rename f = relSeqGetTerm (s.rename f) (y.rename f) :=
  congrArg (RelPV1Term.app (liftPureToRel seqGetPV1Func)) (sepVec2_rename f s y)

/-- Substitution distributes over `relSmashTerm`. -/
@[simp] theorem relSmashTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) : (relSmashTerm a b).subst σ = relSmashTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app .smash) (sepVec2_subst σ a b)

/-- Renaming distributes over `relSmashTerm`. -/
@[simp] theorem relSmashTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relSmashTerm a b).rename f = relSmashTerm (a.rename f) (b.rename f) :=
  congrArg (RelPV1Term.app .smash) (sepVec2_rename f a b)

/-- Substitution distributes over `relOracleTerm`. -/
@[simp] theorem relOracleTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (b x : RelPV1Term ctx₁) : (relOracleTerm b x).subst σ = relOracleTerm (b.subst σ) (x.subst σ) :=
  congrArg (RelPV1Term.app .oracle) (sepVec2_subst σ b x)

/-- Renaming distributes over `relOracleTerm`. -/
@[simp] theorem relOracleTerm_rename {ctx₁ ctx₂ : Nat} (f : Fin ctx₁ → Fin ctx₂)
    (b x : RelPV1Term ctx₁) :
    (relOracleTerm b x).rename f = relOracleTerm (b.rename f) (x.rename f) :=
  congrArg (RelPV1Term.app .oracle) (sepVec2_rename f b x)

/-- Substituting `relSubstOne u` into `weakenRelTerm t` cancels the weakening. -/
theorem sep_weakenRelTerm_substOne {ctx : Nat} (t u : RelPV1Term ctx) :
    (weakenRelTerm t).subst (relSubstOne u) = t := by
  simpa only [weakenRelTerm, sepRelPV1Term_rename_id, sepRelPV1Term_subst_id] using
    (sepRelPV1Term_rename_subst Fin.succ id RelPV1Term.var (relSubstOne u) (fun _ => rfl) t)

/-- Substituting `liftRelSubst (relSubstOne u)` into `weakenRelTerm (weakenRelTerm t)` leaves one weakening. -/
theorem sep_weakenRelTerm_substLift {ctx : Nat} (t u : RelPV1Term ctx) :
    (weakenRelTerm (weakenRelTerm t)).subst (liftRelSubst (relSubstOne u)) = weakenRelTerm t := by
  rw [weakenRelTerm, weakenRelTerm, sepRelPV1Term_rename_rename]
  simpa only [sepRelPV1Term_subst_id] using
    (sepRelPV1Term_rename_subst (fun i => Fin.succ (Fin.succ i)) Fin.succ RelPV1Term.var
      (liftRelSubst (relSubstOne u)) (fun _ => rfl) t)

/-- Substituting `relSubstZeroInPlace u` into `weakenRelTerm t` is a no-op. -/
theorem sep_weakenRelTerm_substZeroInPlace {ctx : Nat} (t : RelPV1Term ctx)
    (u : RelPV1Term (ctx + 1)) :
    (weakenRelTerm t).subst (relSubstZeroInPlace u) = weakenRelTerm t := by
  simpa only [weakenRelTerm, sepRelPV1Term_subst_id] using
    (sepRelPV1Term_rename_subst Fin.succ Fin.succ RelPV1Term.var (relSubstZeroInPlace u)
      (fun _ => rfl) t)

/-- Axiom rule helper for `S¹₂(α)` and `T¹₂(α)`. -/
def sepAx {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
    (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : RelProof sys ctx Γ Δ :=
  .ax Γ Δ φ (by rcases hs with rfl | rfl <;> trivial)
    (by rcases hs with rfl | rfl <;> trivial) hΓ hΔ

/-- Basic arithmetic/oracle axiom introduction for `S¹₂(α)` and `T¹₂(α)`. -/
def sepBasicAx {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) {φ : RelBussForm ctx}
    (hb : RelBasicAx ctx φ) : RelProof sys ctx Γ (φ :: Δ) :=
  .basicAx Γ Δ hb (by rcases hs with rfl | rfl <;> trivial)

/-- Left weakening helper for `S¹₂(α)` and `T¹₂(α)`. -/
def sepWeakL {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
    (h : RelProof sys ctx Γ Δ) : RelProof sys ctx (φ :: Γ) Δ :=
  .weakenL Γ Δ φ (by rcases hs with rfl | rfl <;> trivial) h

/-- Right weakening helper for `S¹₂(α)` and `T¹₂(α)`. -/
def sepWeakR {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
    (h : RelProof sys ctx Γ Δ) : RelProof sys ctx Γ (φ :: Δ) :=
  .weakenR Γ Δ φ (by rcases hs with rfl | rfl <;> trivial) h

/-- Modus ponens against an implicational `RelBasicAx` in `S¹₂(α)`/`T¹₂(α)`. -/
def sepMpAx {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) {φ ψ : RelBussForm ctx}
    (hb : RelBasicAx ctx (.impl φ ψ)) (ha : RelProof sys ctx Γ (φ :: Δ)) :
    RelProof sys ctx Γ (ψ :: Δ) :=
  have h0 : IsRelSigma0b (.impl φ ψ) = true := relBasicAx_isRelSigma0b hb
  have hφ : IsRelSigma0b φ = true := (Bool.and_eq_true _ _ |>.mp h0).1
  have hψ : IsRelSigma1b ψ = true := isRelSigma1b_of_isRelSigma0b (Bool.and_eq_true _ _ |>.mp h0).2
  relModusPonens hs Γ Δ φ ψ hφ hψ ha (sepBasicAx hs Γ Δ hb)

/-- Two-premise modus ponens against a conjunctive `RelBasicAx` in `S¹₂(α)`/`T¹₂(α)`. -/
def sepMp2Ax {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) {φ₁ φ₂ ψ : RelBussForm ctx}
    (hb : RelBasicAx ctx (.impl (.conj φ₁ φ₂) ψ))
    (h₁ : RelProof sys ctx Γ (φ₁ :: Δ)) (h₂ : RelProof sys ctx Γ (φ₂ :: Δ)) :
    RelProof sys ctx Γ (ψ :: Δ) :=
  sepMpAx hs Γ Δ hb (.conjR Γ Δ φ₁ φ₂ (by rcases hs with rfl | rfl <;> trivial) h₁ h₂)

/-- Derive `Γ ⊢ Δ` from both `Γ ⊢ φ :: Δ` and `Γ ⊢ ¬φ :: Δ` for `Σ₀ᵇ(α)` `φ`. -/
def sepContraNeg {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
    (hφ : IsRelSigma0b φ = true)
    (hp : RelProof sys ctx Γ (φ :: Δ)) (hn : RelProof sys ctx Γ (.neg φ :: Δ)) :
    RelProof sys ctx Γ Δ :=
  .cut Γ Δ (.neg φ) (by rcases hs with rfl | rfl <;> exact hφ) hn
    (.negL Γ Δ φ (by rcases hs with rfl | rfl <;> exact hφ) hp)

/-- Transitivity of `≤` in `S¹₂(α)`/`T¹₂(α)`. -/
def sepLeTrans {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (a b c : RelPV1Term ctx)
    (h1 : RelProof sys ctx Γ (.le a b :: Δ)) (h2 : RelProof sys ctx Γ (.le b c :: Δ)) :
    RelProof sys ctx Γ (.le a c :: Δ) :=
  sepMp2Ax hs Γ Δ (.leTrans a b c) h1 h2

/-- Derive `a ≤ b` from `succ a ≤ b` in `S¹₂(α)`/`T¹₂(α)`. -/
def sepSuccLeToLe {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (a b : RelPV1Term ctx)
    (h : RelProof sys ctx Γ (.le (relSuccTerm a) b :: Δ)) :
    RelProof sys ctx Γ (.le a b :: Δ) :=
  let hconj := sepMpAx hs Γ Δ (.succLeToLt a b) h
  .cut Γ (.le a b :: Δ) (.conj (.le a b) (.neg (.eq a b)))
    (by rcases hs with rfl | rfl <;> rfl)
    (.exchangeR _ (.swap _ _ Δ) (sepWeakR hs (.le a b) hconj))
    (.conjL Γ (.le a b :: Δ) (.le a b) (.neg (.eq a b))
      (sepAx hs _ _ (.le a b) List.mem_cons_self List.mem_cons_self))

/-- Transitivity of `=` in `S¹₂(α)`/`T¹₂(α)`. -/
def sepEqTrans {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (a b c : RelPV1Term ctx)
    (h1 : RelProof sys ctx Γ (.eq a b :: Δ)) (h2 : RelProof sys ctx Γ (.eq b c :: Δ)) :
    RelProof sys ctx Γ (.eq a c :: Δ) :=
  let φ : RelBussForm (ctx + 1) := .eq (weakenRelTerm a) (.var 0)
  have hsub1 : φ.subst (relSubstOne b) = .eq a b := by
    simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
  have hsub2 : φ.subst (relSubstOne c) = .eq a c := by
    simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
  by
    rw [← hsub2]
    exact relEqSubstSucc hs Γ Δ b c φ rfl h2 (by rw [hsub1]; exact h1)

/-- Derive `half 1 = 0` inside `S¹₂(α)`/`T¹₂(α)` purely from `RelBasicAx`. -/
def sepHalfOneEqZero {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) :
    RelProof sys ctx Γ (.eq (relHalfTerm relOneTerm) relZeroTerm :: Δ) := by
  let h1 := sepBasicAx hs Γ Δ (.halfLe (relOneTerm (ctx := ctx)))
  let h10 := relEqSym hs Γ Δ (relSuccTerm relZeroTerm) relOneTerm (sepBasicAx hs Γ Δ .succZeroEqOne)
  let φLe : RelBussForm (ctx + 1) := .le (relHalfTerm relOneTerm) (.var 0)
  have hLe1 : φLe.subst (relSubstOne relOneTerm) = .le (relHalfTerm relOneTerm) relOneTerm := by
    simp only [φLe, RelBussForm.subst, relHalfTerm_subst, relOneTerm_subst]; rfl
  have hLeS : φLe.subst (relSubstOne (relSuccTerm relZeroTerm)) =
      .le (relHalfTerm relOneTerm) (relSuccTerm relZeroTerm) := by
    simp only [φLe, RelBussForm.subst, relHalfTerm_subst, relOneTerm_subst]; rfl
  let hLeSucc : RelProof sys ctx Γ (.le (relHalfTerm relOneTerm) (relSuccTerm relZeroTerm) :: Δ) := by
    rw [← hLeS]; exact relEqSubstSucc hs Γ Δ relOneTerm (relSuccTerm relZeroTerm) φLe rfl h10
      (by rw [hLe1]; exact h1)
  let hDisj := sepMpAx hs Γ Δ (.leSuccIff (relHalfTerm relOneTerm) relZeroTerm) hLeSucc
  refine .cut Γ (.eq (relHalfTerm relOneTerm) relZeroTerm :: Δ)
    (.disj (.le (relHalfTerm relOneTerm) relZeroTerm)
      (.eq (relHalfTerm relOneTerm) (relSuccTerm relZeroTerm)))
    (by rcases hs with rfl | rfl <;> rfl)
    (.exchangeR _ (.swap _ _ Δ) (sepWeakR hs _ hDisj))
    (.disjL Γ (.eq (relHalfTerm relOneTerm) relZeroTerm :: Δ) _ _
      (by rcases hs with rfl | rfl <;> trivial) ?_ ?_)
  · exact sepMp2Ax hs _ Δ (.leAntisym (relHalfTerm relOneTerm) relZeroTerm)
      (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self) (sepBasicAx hs _ Δ (.leZero _))
  · let Γ₁ := .eq (relHalfTerm relOneTerm) (relSuccTerm relZeroTerm) :: Γ
    let Δ₁ := .eq (relHalfTerm relOneTerm) relZeroTerm :: Δ
    let hEq1 : RelProof sys ctx Γ₁ (.eq (relHalfTerm relOneTerm) relOneTerm :: Δ₁) :=
      sepEqTrans hs Γ₁ Δ₁ _ _ _ (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
        (sepBasicAx hs Γ₁ Δ₁ .succZeroEqOne)
    let hBL := sepMpAx hs Γ₁ Δ₁ (.bitLenHalfSucc relOneTerm) (sepBasicAx hs Γ₁ Δ₁ (.leRefl relOneTerm))
    let φBL : RelBussForm (ctx + 1) :=
      .eq (relSuccTerm (relBitLenTerm (.var 0))) (relBitLenTerm relOneTerm)
    have hBL1 : φBL.subst (relSubstOne (relHalfTerm relOneTerm)) =
        .eq (relSuccTerm (relBitLenTerm (relHalfTerm relOneTerm))) (relBitLenTerm relOneTerm) := by
      simp only [φBL, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
    have hBL2 : φBL.subst (relSubstOne relOneTerm) =
        .eq (relSuccTerm (relBitLenTerm relOneTerm)) (relBitLenTerm relOneTerm) := by
      simp only [φBL, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
    let hEqSelf : RelProof sys ctx Γ₁
        (.eq (relSuccTerm (relBitLenTerm relOneTerm)) (relBitLenTerm relOneTerm) :: Δ₁) := by
      rw [← hBL2]; exact relEqSubstSucc hs Γ₁ Δ₁ _ _ φBL rfl hEq1 (by rw [hBL1]; exact hBL)
    let φL : RelBussForm (ctx + 1) := .le (.var 0) (relBitLenTerm relOneTerm)
    have hL1 : φL.subst (relSubstOne (relBitLenTerm relOneTerm)) =
        .le (relBitLenTerm relOneTerm) (relBitLenTerm relOneTerm) := by
      simp only [φL, RelBussForm.subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
    have hL2 : φL.subst (relSubstOne (relSuccTerm (relBitLenTerm relOneTerm))) =
        .le (relSuccTerm (relBitLenTerm relOneTerm)) (relBitLenTerm relOneTerm) := by
      simp only [φL, RelBussForm.subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
    let hPos : RelProof sys ctx Γ₁
        (.le (relSuccTerm (relBitLenTerm relOneTerm)) (relBitLenTerm relOneTerm) :: Δ₁) := by
      rw [← hL2]
      exact relEqSubstSucc hs Γ₁ Δ₁ _ _ φL rfl (relEqSym hs Γ₁ Δ₁ _ _ hEqSelf)
        (by rw [hL1]; exact sepBasicAx hs Γ₁ Δ₁ (.leRefl _))
    exact sepContraNeg hs Γ₁ Δ₁ _ rfl hPos (sepBasicAx hs Γ₁ Δ₁ (.succNotLeSelf _))

/-- Derive `bitLen 1 = 1` inside `S¹₂(α)`/`T¹₂(α)` purely from `RelBasicAx`. -/
def sepBitLenOneEqOne {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) :
    RelProof sys ctx Γ (.eq (relBitLenTerm relOneTerm) relOneTerm :: Δ) := by
  let hBL := sepMpAx hs Γ Δ (.bitLenHalfSucc relOneTerm) (sepBasicAx hs Γ Δ (.leRefl relOneTerm))
  let φ1 : RelBussForm (ctx + 1) :=
    .eq (relSuccTerm (relBitLenTerm (.var 0))) (relBitLenTerm relOneTerm)
  have h1a : φ1.subst (relSubstOne (relHalfTerm relOneTerm)) =
      .eq (relSuccTerm (relBitLenTerm (relHalfTerm relOneTerm))) (relBitLenTerm relOneTerm) := by
    simp only [φ1, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
  have h1b : φ1.subst (relSubstOne relZeroTerm) =
      .eq (relSuccTerm (relBitLenTerm relZeroTerm)) (relBitLenTerm relOneTerm) := by
    simp only [φ1, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
  let hS0 : RelProof sys ctx Γ
      (.eq (relSuccTerm (relBitLenTerm relZeroTerm)) (relBitLenTerm relOneTerm) :: Δ) := by
    rw [← h1b]; exact relEqSubstSucc hs Γ Δ _ _ φ1 rfl (sepHalfOneEqZero hs Γ Δ) (by rw [h1a]; exact hBL)
  let φ2 : RelBussForm (ctx + 1) := .eq (relSuccTerm (.var 0)) (relBitLenTerm relOneTerm)
  have h2a : φ2.subst (relSubstOne (relBitLenTerm relZeroTerm)) =
      .eq (relSuccTerm (relBitLenTerm relZeroTerm)) (relBitLenTerm relOneTerm) := by
    simp only [φ2, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
  have h2b : φ2.subst (relSubstOne relZeroTerm) =
      .eq (relSuccTerm relZeroTerm) (relBitLenTerm relOneTerm) := by
    simp only [φ2, RelBussForm.subst, relSuccTerm_subst, relBitLenTerm_subst, relOneTerm_subst]; rfl
  let hSZ : RelProof sys ctx Γ (.eq (relSuccTerm relZeroTerm) (relBitLenTerm relOneTerm) :: Δ) := by
    rw [← h2b]; exact relEqSubstSucc hs Γ Δ _ _ φ2 rfl (sepBasicAx hs Γ Δ .bitLenZero) (by rw [h2a]; exact hS0)
  let h1BL := sepEqTrans hs Γ Δ relOneTerm (relSuccTerm relZeroTerm) (relBitLenTerm relOneTerm)
    (relEqSym hs Γ Δ _ _ (sepBasicAx hs Γ Δ .succZeroEqOne)) hSZ
  exact relEqSym hs Γ Δ _ _ h1BL

/-- Derive binary trichotomy `oracle 1 x = 0 ∨ oracle 1 x = 1` inside `S¹₂(α)`/`T¹₂(α)`. -/
def sepOracleBitCases {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (x : RelPV1Term ctx) :
    RelProof sys ctx Γ
      (.disj (.eq (relOracleTerm relOneTerm x) relZeroTerm)
        (.eq (relOracleTerm relOneTerm x) relOneTerm) :: Δ) := by
  let b := relOracleTerm relOneTerm x
  let hLe1 := sepBasicAx hs Γ Δ (.oracleLeBound relOneTerm x)
  let h10 := relEqSym hs Γ Δ (relSuccTerm relZeroTerm) relOneTerm (sepBasicAx hs Γ Δ .succZeroEqOne)
  let φ : RelBussForm (ctx + 1) := .le (weakenRelTerm b) (.var 0)
  have h1 : φ.subst (relSubstOne relOneTerm) = .le b relOneTerm := by
    simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
  have h2 : φ.subst (relSubstOne (relSuccTerm relZeroTerm)) = .le b (relSuccTerm relZeroTerm) := by
    simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
  let hLeS : RelProof sys ctx Γ (.le b (relSuccTerm relZeroTerm) :: Δ) := by
    rw [← h2]; exact relEqSubstSucc hs Γ Δ _ _ φ rfl h10 (by rw [h1]; exact hLe1)
  let hDisj := sepMpAx hs Γ Δ (.leSuccIff b relZeroTerm) hLeS
  let target := RelBussForm.disj (.eq b relZeroTerm) (.eq b relOneTerm)
  refine .cut Γ (target :: Δ) (.disj (.le b relZeroTerm) (.eq b (relSuccTerm relZeroTerm)))
    (by rcases hs with rfl | rfl <;> rfl)
    (.exchangeR _ (.swap _ _ Δ) (sepWeakR hs target hDisj))
    (.disjL Γ (target :: Δ) _ _ (by rcases hs with rfl | rfl <;> trivial) ?_ ?_)
  · refine .disjR _ Δ _ _ (by rcases hs with rfl | rfl <;> trivial) ?_
    exact .exchangeR _ (.swap _ _ Δ) (sepWeakR hs _
      (sepMp2Ax hs _ Δ (.leAntisym b relZeroTerm)
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self) (sepBasicAx hs _ Δ (.leZero b))))
  · refine .disjR _ Δ _ _ (by rcases hs with rfl | rfl <;> trivial) ?_
    exact sepWeakR hs _ (sepEqTrans hs _ Δ b (relSuccTerm relZeroTerm) relOneTerm
      (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self) (sepBasicAx hs _ Δ .succZeroEqOne))

/-- Elementary exponential domination over any `PolyBound` `P` and threshold `m₀`. -/
theorem exists_poly_lt_two_pow (P : PolyBound) (m0 : Nat) :
    ∃ m : Nat, m0 ≤ m ∧ P.eval m + 16 < 2 ^ m := by
  have hsq : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
        by_cases hk : 4 ≤ k
        · have ihk := ih hk
          have h2 : 2 * k + 1 ≤ k * k := by nlinarith
          calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
            _ ≤ k * k + k * k := Nat.add_le_add_left h2 _
            _ = 2 * (k * k) := by omega
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ihk
            _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        · have hk3 : k = 3 := by omega
          subst hk3; decide
  let a := P.coeff + P.deg + m0 + 6
  let m := (P.deg + 2) * a
  refine ⟨m, ?_, ?_⟩
  · have : 1 * a ≤ (P.deg + 2) * a := Nat.mul_le_mul_right a (by omega)
    omega
  · have ha4 : 4 ≤ a := by omega
    have hsqA : a * a ≤ 2 ^ a := hsq a ha4
    have hm1 : m + 1 ≤ 2 ^ a := by
      have : (P.deg + 2) * a + 1 ≤ a * a := by
        have h1 : P.deg + 3 ≤ a := by omega
        calc (P.deg + 2) * a + 1 ≤ (P.deg + 2) * a + a := by omega
          _ = (P.deg + 3) * a := by ring
          _ ≤ a * a := Nat.mul_le_mul_right a h1
      exact Nat.le_trans this hsqA
    have hC16 : P.coeff + 16 < 2 ^ a := by
      have h1 : P.coeff + 16 < a * a := by
        have : P.coeff + 6 ≤ a := by omega
        nlinarith
      exact Nat.lt_of_lt_of_le h1 hsqA
    have hpow : (m + 1) ^ P.deg ≤ (2 ^ a) ^ P.deg := Nat.pow_le_pow_left hm1 P.deg
    have h1 : P.eval m + 16 ≤ (P.coeff + 16) * (m + 1) ^ P.deg := by
      dsimp only [PolyBound.eval]
      have hpos : 1 ≤ (m + 1) ^ P.deg := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : (P.coeff + 16) * (m + 1) ^ P.deg < 2 ^ a * (2 ^ a) ^ P.deg :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow)
        (Nat.mul_lt_mul_of_pos_right hC16 (Nat.pow_pos (by omega)))
    have h3 : 2 ^ a * (2 ^ a) ^ P.deg = 2 ^ ((P.deg + 1) * a) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    have h4 : 2 ^ ((P.deg + 1) * a) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [m]; nlinarith)
    omega

/-- Exact bit-length `bitLen (2 ^ m - 1) = m` for every `m : Nat`. -/
theorem bitLen_two_pow_sub_one : ∀ m : Nat, bitLen (2 ^ m - 1) = m
  | 0 => by simp [bitLen_zero]
  | m + 1 => by
      have hne : 2 ^ (m + 1) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        rw [Nat.pow_succ]; omega
      rw [bitLen_pos hne, hdiv, bitLen_two_pow_sub_one m]

/-- Lookup key `q` in an association-list finite-support oracle table, defaulting to `0`. -/
def assocOracle (tbl : List (Nat × Nat)) (q : Nat) : Nat :=
  match tbl.find? (fun p => p.1 == q) with
  | some p => p.2
  | none => 0

/-- Appending a fresh key `(q, v)` updates `assocOracle` solely at `q`. -/
theorem assocOracle_append_fresh (tbl : List (Nat × Nat)) (q v x : Nat)
    (hfresh : ∀ p ∈ tbl, p.1 ≠ q) :
    assocOracle (tbl ++ [(q, v)]) x = if x = q then v else assocOracle tbl x := by
  unfold assocOracle
  induction tbl with
  | nil =>
      simp only [List.nil_append, List.find?_cons, List.find?_nil]
      by_cases hx : x = q
      · subst hx; simp
      · have hne : (q == x) = false := beq_false_of_ne (Ne.symm hx)
        simp [hne, hx]
  | cons hd tl ih =>
      simp only [List.cons_append, List.find?_cons]
      have hhd : hd.1 ≠ q := hfresh hd List.mem_cons_self
      have htl : ∀ p ∈ tl, p.1 ≠ q := fun p hp => hfresh p (.tail _ hp)
      by_cases heq : (hd.1 == x) = true
      · have hx : hd.1 = x := eq_of_beq heq
        have hxq : x ≠ q := by omega
        simp [heq, hxq]
      · have hne : (hd.1 == x) = false := Bool.eq_false_iff.mpr heq
        simp only [hne]
        exact ih htl

/-- Any entry `(q, v)` present in a duplicate-free table `tbl` is returned by `assocOracle tbl q`. -/
theorem assocOracle_eq_of_mem_nodup (tbl : List (Nat × Nat))
    (hnd : (tbl.map Prod.fst).Nodup) {q v : Nat} (hm : (q, v) ∈ tbl) :
    assocOracle tbl q = v := by
  induction tbl with
  | nil => cases hm
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp [assocOracle]
      · have hne : hd.1 ≠ q := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
        have hbf : (hd.1 == q) = false := beq_false_of_ne hne
        simp only [assocOracle, List.find?_cons, hbf]
        exact ih hnd.2 htl

end PNP.RelativizedBoundedArithmetic
