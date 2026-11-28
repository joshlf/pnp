import PNP.ExtendedAndSubstitutionFregeSFToEF
import PNP.ExtendedFregeTFNPWitnessing

/-!
# `EF ≡_p SF ≡_p SF₀₁ ≡_p CF`, `TIER 1F` Bridge, and Grand Propositional Equivalence

Completes the constructive, choice-free (`[propext, Quot.sound]`) propositional proof-system
equivalence hierarchy building on `PNP.ExtendedAndSubstitutionFregeCore`,
`PNP.ExtendedAndSubstitutionFregeBasis`, and `PNP.ExtendedAndSubstitutionFregeSFToEF`:

1. **Bundled `EF ≡_p SF ≡_p SF₀₁` Equivalence:**
   unites Cook–Reckhow (1979) Theorem 4.10 (`EF ≤_p SF₀₁ ≤_p SF`) with Dowd (1985) /
   Krajíček–Pudlák (1989) (`SF ≤_p EF`) in `ef_p_equiv_sf` and `ef_p_equiv_sf01`.
2. **Circuit Frege (`CF`, Krajíček `arXiv:2606.13367v2`) and `EF ≡_p CF`:**
   formalizes shared-DAG propositional circuits (`CircuitGate`, `CircuitDAG`, `evalCircuitDAG`,
   `CircuitDAG.Represents`), Circuit Frege derivations (`CFStep`, `CFDeriv`), semantic soundness
   (`cf_sound`), linear-size hash-consed simulation `efToCF` (`cf_p_simulates_ef`), quadratic-size
   wire-replay simulation `cfToEF` (`ef_p_simulates_cf`), and bidirectional `ef_p_equivalent_cf`.
3. **Bidirectional `TIER 1F` / `BoundedDepthFregeAndInterpolation` Bridge:**
   translates between `FregeFormula n` and `PForm`, embeds `FregeProof` and `EFDeriv` into
   `PEFDeriv` (`fregeProofToPEFDeriv`, `efDerivToPEFDeriv`), compiles `PEFDeriv` back into
   `EFDeriv` (`pefDerivToEFDeriv`) with explicit linear step-size bounds, and wires `PEFDeriv`,
   `SFDeriv`, and `CFDeriv` refutations directly to `efRefutationVerifier`.
4. **Grand Synthesis:**
   `ef_poly_bounded_iff_sf_poly_bounded`, `ef_poly_bounded_iff_cf_poly_bounded`, and
   `frege_ef_sf_cf_grand_equivalence` uniting rule-set invariance, Boolean basis invariance,
   `EF ≡_p SF₀₁ ≡_p SF ≡_p CF`, and `efRefutationVerifier` acceptance.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedAndSubstitutionFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word

/-! ## Section 1: Bundled `EF ≡_p SF ≡_p SF₀₁` Equivalences -/

/-- **Cook–Reckhow (1979) + Dowd (1985) / Krajíček–Pudlák (1989) (`EF ≡_p SF`):**
Extended Frege and Substitution Frege mutually `p`-simulate each other with explicit polynomial
symbol-size bounds (`O(S^3)` forward, `O(S^4)` backward), proved choice-free. -/
theorem ef_p_equiv_sf :
    (∀ {goal : PForm} (π : PEFDeriv [] goal),
      ∃ π' : SFDeriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
    (∀ {goal : PForm} (π : SFDeriv goal),
      ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4) :=
  ⟨fun π => ⟨sf01ToSF (efToSF01 π), sf_p_simulates_ef π⟩,
   fun π => ⟨sfToEF π, ef_p_simulates_sf π⟩⟩

/-- **Cook–Reckhow (1979) + Dowd (1985) / Krajíček–Pudlák (1989) (`EF ≡_p SF₀₁`):**
Extended Frege and `0/1`-Substitution Frege mutually `p`-simulate each other with explicit
polynomial symbol-size bounds (`O(S^3)` forward, `O(S^4)` backward). -/
theorem ef_p_equiv_sf01 :
    (∀ {goal : PForm} (π : PEFDeriv [] goal),
      ∃ π' : SF01Deriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
    (∀ {goal : PForm} (π : SF01Deriv goal),
      ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4) :=
  ⟨fun π => ⟨efToSF01 π, sf01_p_simulates_ef π⟩,
   fun π => ⟨sfToEF (sf01ToSF π), by
     rw [← sf01ToSF_proofSize π]; exact ef_p_simulates_sf (sf01ToSF π)⟩⟩

/-! ### Compact Direct Hilbert Schemas (Zero Truth-Table Overhead) -/

private def cfAndIntroDeriv :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 0).and (PForm.var 1)))) :=
  let A := PForm.var 0; let B := PForm.var 1; let H := A.imp (B.imp PForm.bot)
  let Γ : List PForm := [H, B, A]
  let hH : FDeriv Γ H := .hyp Γ H List.mem_cons_self
  let hB : FDeriv Γ B := .hyp Γ B (List.mem_cons_of_mem _ List.mem_cons_self)
  let hA : FDeriv Γ A := .hyp Γ A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  fDeriv_deduction_cons A (fDeriv_deduction_cons B (fDeriv_deduction_cons H (.mp (.mp hH hA) hB)))

private def cfAndElimLDeriv :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let H := A.and B; let nA := A.neg
  let Γ : List PForm := [nA, H]
  let hH : FDeriv Γ H := .hyp Γ H (List.mem_cons_of_mem _ List.mem_cons_self)
  let hNA : FDeriv Γ nA := .hyp Γ nA List.mem_cons_self
  let d1 : FDeriv Γ (A.imp B.neg) := fDeriv_comp (fDeriv_efq Γ B.neg) hNA
  let dBot : FDeriv Γ PForm.bot := .mp hH d1
  fDeriv_deduction_cons H (.mp (.axDN [H] A) (fDeriv_deduction_cons nA dBot))

private def cfAndElimRDeriv :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let H := A.and B; let nB := B.neg
  let Γ : List PForm := [nB, H]
  let hH : FDeriv Γ H := .hyp Γ H (List.mem_cons_of_mem _ List.mem_cons_self)
  let hNB : FDeriv Γ nB := .hyp Γ nB List.mem_cons_self
  let d1 : FDeriv Γ (A.imp B.neg) := .mp (.axK Γ B.neg A) hNB
  let dBot : FDeriv Γ PForm.bot := .mp hH d1
  fDeriv_deduction_cons H (.mp (.axDN [H] B) (fDeriv_deduction_cons nB dBot))

private def cfIffMpDeriv :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 1))) :=
  cfAndElimLDeriv.subst (fun v =>
    if v = 0 then (PForm.var 0).imp (PForm.var 1) else (PForm.var 1).imp (PForm.var 0))

private def cfIffMprDeriv :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).imp (PForm.var 0))) :=
  cfAndElimRDeriv.subst (fun v =>
    if v = 0 then (PForm.var 0).imp (PForm.var 1) else (PForm.var 1).imp (PForm.var 0))

private def cfIffSymmDeriv :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).iff (PForm.var 0))) :=
  let A := PForm.var 0; let B := PForm.var 1
  let dIntro : FDeriv [] ((B.imp A).imp ((A.imp B).imp (B.iff A))) :=
    cfAndIntroDeriv.subst (fun v => if v = 0 then B.imp A else A.imp B)
  let dStep : FDeriv [] ((A.iff B).imp ((A.imp B).imp (B.iff A))) :=
    fDeriv_comp dIntro cfIffMprDeriv
  .mp (.mp (.axS [] (A.iff B) (A.imp B) (B.iff A)) dStep) cfIffMpDeriv

private def cfSelfIffDeriv : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  let I := (PForm.var 0).imp (PForm.var 0)
  let H := I.imp (I.imp PForm.bot)
  let dI : FDeriv [H] I := fDeriv_id [H] (PForm.var 0)
  let hH : FDeriv [H] H := .hyp [H] H List.mem_cons_self
  fDeriv_deduction_cons H (.mp (.mp hH dI) dI)

private def cfSmallSchemaMax : Nat := 120000

private theorem cfAndIntro_le : cfAndIntroDeriv.treeSize ≤ cfSmallSchemaMax := by decide
private theorem cfIffMp_le : cfIffMpDeriv.treeSize ≤ cfSmallSchemaMax := by decide
private theorem cfIffMpr_le : cfIffMprDeriv.treeSize ≤ cfSmallSchemaMax := by decide
private theorem cfIffSymm_le : cfIffSymmDeriv.treeSize ≤ cfSmallSchemaMax := by decide
private theorem cfSelfIff_le : cfSelfIffDeriv.treeSize ≤ cfSmallSchemaMax := by decide

private def cfPushSmall1 {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm}
    (d : FDeriv [] (A.imp B)) (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) (hd : d.treeSize ≤ cfSmallSchemaMax)
    (iA : Nat) (hiA : iA < b.steps.length) (hgA : b.lines.getD iA pformLang.botForm = A.subst σ) :
    WireRes hyps b (B.subst σ) (cfSmallSchemaMax * M + (B.subst σ).formSize) := by
  let d' : FDeriv hyps ((A.imp B).subst σ) := (d.subst σ).weaken (fun _ h => by cases h)
  let b1 := b.pushFDeriv d'
  have hi1 : iA < b1.steps.length := Nat.lt_trans hiA (b.pushFDeriv_steps_gt d')
  have hgt := b.pushFDeriv_steps_gt d'
  have hlastLt : b1.steps.length - 1 < b1.steps.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) Nat.one_pos
  have hg1 : b1.lines.getD iA pformLang.botForm = A.subst σ :=
    (b.pushFDeriv_getD_old d' hiA).trans hgA
  have hgImp : b1.lines.getD (b1.steps.length - 1) pformLang.botForm = (A.subst σ).imp (B.subst σ) :=
    b.pushFDeriv_getD_last d'
  let rMP := wirePushMP b1 (b1.steps.length - 1) iA hlastLt hi1 hgImp hg1
  refine ⟨rMP.1, Nat.lt_trans hgt rMP.2.1,
    fun k hk => (rMP.2.2.1 k (Nat.lt_trans hk hgt)).trans (b.pushFDeriv_getD_old d' hk),
    rMP.2.2.2.1, ?_⟩
  have hb1 : b1.linesSize ≤ b.linesSize + cfSmallSchemaMax * M := by
    rw [b.pushFDeriv_linesSize d', FDeriv.treeSize_weaken]
    exact Nat.add_le_add_left
      (Nat.le_trans (FDeriv.treeSize_subst_le σ d M hM hσ) (Nat.mul_le_mul_right M hd)) _
  rw [← Nat.add_assoc]
  exact Nat.le_trans rMP.2.2.2.2 (Nat.add_le_add_right hb1 _)

/-! ## Section 2: Circuit Frege (`CF`, Krajíček `arXiv:2606.13367v2`) and `EF ≡_p CF` -/

/-- A single gate in a propositional implicational circuit DAG over `{var, ⊥, →}`. -/
inductive CircuitGate where
  | input (v : Nat)
  | constFalse
  | imp (l r : Nat)
  deriving DecidableEq, Repr

/-- Acyclic circuit DAG whose implication gates reference strictly earlier gate indices. -/
structure CircuitDAG where
  gates : List CircuitGate
  valid : ∀ i (hi : i < gates.length),
    match gates[i]'hi with
    | .imp l r => l < i ∧ r < i
    | _ => True

/-- Fuel-bounded Boolean evaluator for a list of circuit gates under assignment `ρ`. -/
def evalCircuitDAGFuel (ρ : Nat → Bool) (gates : List CircuitGate) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
      match gates[i]? with
      | some (.input v) => ρ v
      | some .constFalse => false
      | some (.imp l r) =>
          !(evalCircuitDAGFuel ρ gates fuel l) || evalCircuitDAGFuel ρ gates fuel r
      | none => false

/-- Semantic Boolean value of gate `i` in `dag` under assignment `ρ`. -/
def evalCircuitDAG (ρ : Nat → Bool) (dag : CircuitDAG) (i : Nat) : Bool :=
  evalCircuitDAGFuel ρ dag.gates (i + 1) i

/-- Fuel irrelevance: any fuel strictly exceeding `i` computes `evalCircuitDAG ρ dag i`. -/
theorem evalCircuitDAGFuel_eq (ρ : Nat → Bool) (dag : CircuitDAG) :
    ∀ f i, i < f → evalCircuitDAGFuel ρ dag.gates f i = evalCircuitDAG ρ dag i := by
  intro f
  refine Nat.strongRecOn f ?_
  intro f ih i h
  cases f with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f =>
      dsimp only [evalCircuitDAG, evalCircuitDAGFuel]
      cases hg : dag.gates[i]? with
      | none => rfl
      | some g =>
          have hi : i < dag.gates.length := (List.getElem?_eq_some_iff.mp hg).1
          have hgi : dag.gates[i]'hi = g := (List.getElem?_eq_some_iff.mp hg).2
          have hv := dag.valid i hi
          rw [hgi] at hv
          cases g with
          | input _ | constFalse => rfl
          | imp l r =>
              have hlf : l < f := Nat.lt_of_lt_of_le hv.1 (Nat.le_of_lt_succ h)
              have hrf : r < f := Nat.lt_of_lt_of_le hv.2 (Nat.le_of_lt_succ h)
              dsimp only
              rw [ih f (Nat.lt_succ_self f) l hlf, ih i h l hv.1,
                ih f (Nat.lt_succ_self f) r hrf, ih i h r hv.2]

/-- Evaluating an `.input v` gate returns `ρ v`. -/
theorem evalCircuitDAG_input (ρ : Nat → Bool) (dag : CircuitDAG) {g v : Nat}
    (hg : dag.gates[g]? = some (.input v)) :
    evalCircuitDAG ρ dag g = ρ v := by
  dsimp only [evalCircuitDAG, evalCircuitDAGFuel]; rw [hg]

/-- Evaluating a `.constFalse` gate returns `false`. -/
theorem evalCircuitDAG_constFalse (ρ : Nat → Bool) (dag : CircuitDAG) {g : Nat}
    (hg : dag.gates[g]? = some .constFalse) :
    evalCircuitDAG ρ dag g = false := by
  dsimp only [evalCircuitDAG, evalCircuitDAGFuel]; rw [hg]

/-- Evaluating an `.imp l r` gate equals `(!eval l) || eval r`. -/
theorem evalCircuitDAG_imp (ρ : Nat → Bool) (dag : CircuitDAG) {g l r : Nat}
    (hg : dag.gates[g]? = some (.imp l r)) :
    evalCircuitDAG ρ dag g = (!(evalCircuitDAG ρ dag l) || evalCircuitDAG ρ dag r) := by
  have hi : g < dag.gates.length := (List.getElem?_eq_some_iff.mp hg).1
  have hv := dag.valid g hi
  rw [(List.getElem?_eq_some_iff.mp hg).2] at hv
  conv_lhs => dsimp only [evalCircuitDAG, evalCircuitDAGFuel]; rw [hg]; dsimp only
  rw [evalCircuitDAGFuel_eq ρ dag g l hv.1, evalCircuitDAGFuel_eq ρ dag g r hv.2]

/-- Structural relation asserting that gate `g` in `dag` directly represents propositional formula `φ`. -/
def CircuitDAG.Represents (dag : CircuitDAG) : Nat → PForm → Prop
  | g, .var v => dag.gates[g]? = some (.input v)
  | g, .bot => dag.gates[g]? = some .constFalse
  | g, .imp α β =>
      ∃ l r, dag.gates[g]? = some (.imp l r) ∧ dag.Represents l α ∧ dag.Represents r β

/-- Every gate representing a formula `φ` lies strictly below `dag.gates.length`. -/
theorem CircuitDAG.Represents.lt {dag : CircuitDAG} {g : Nat} {φ : PForm}
    (h : dag.Represents g φ) : g < dag.gates.length := by
  cases φ with
  | var _ | bot => exact (List.getElem?_eq_some_iff.mp h).1
  | imp _ _ => rcases h with ⟨_, _, hg, _, _⟩; exact (List.getElem?_eq_some_iff.mp hg).1

/-- Any gate representing `φ` evaluates identically to `φ.eval ρ`. -/
theorem CircuitDAG.Represents.eval_eq {dag : CircuitDAG} {g : Nat} {φ : PForm}
    (h : dag.Represents g φ) (ρ : Nat → Bool) :
    evalCircuitDAG ρ dag g = φ.eval ρ := by
  induction φ generalizing g with
  | var v => exact evalCircuitDAG_input ρ dag h
  | bot => exact evalCircuitDAG_constFalse ρ dag h
  | imp α β ih₁ ih₂ =>
      rcases h with ⟨l, r, hg, hl, hr⟩
      rw [evalCircuitDAG_imp ρ dag hg, ih₁ hl, ih₂ hr]; rfl

/-- Single derivation step in Circuit Frege (`CF`) operating directly on gate IDs of a shared DAG. -/
inductive CFStep where
  | axK (a b ba k : Nat)
  | axS (a b c bc abc ab ac abac s : Nat)
  | axDN (a bot na nna dn : Nat)
  | mp (iImp iAnt : Nat)
  deriving DecidableEq, Repr

/-- Output gate index derived by a single `CFStep`. -/
def CFStep.gate (dag : CircuitDAG) (prev : List Nat) : CFStep → Nat
  | .axK _ _ _ k => k
  | .axS _ _ _ _ _ _ _ _ s => s
  | .axDN _ _ _ _ dn => dn
  | .mp iImp _ =>
      match dag.gates[prev.getD iImp 0]? with
      | some (.imp _ r) => r
      | _ => 0

/-- Local structural validity check for a single `CFStep` against `dag` and prior derived gates. -/
def CFStep.isValid (dag : CircuitDAG) (prev : List Nat) : CFStep → Bool
  | .axK a b ba k =>
      decide (a < dag.gates.length) && decide (b < dag.gates.length) &&
      decide (dag.gates[ba]? = some (.imp b a)) &&
      decide (dag.gates[k]? = some (.imp a ba))
  | .axS a b c bc abc ab ac abac s =>
      decide (a < dag.gates.length) && decide (b < dag.gates.length) &&
      decide (c < dag.gates.length) &&
      decide (dag.gates[bc]? = some (.imp b c)) &&
      decide (dag.gates[abc]? = some (.imp a bc)) &&
      decide (dag.gates[ab]? = some (.imp a b)) &&
      decide (dag.gates[ac]? = some (.imp a c)) &&
      decide (dag.gates[abac]? = some (.imp ab ac)) &&
      decide (dag.gates[s]? = some (.imp abc abac))
  | .axDN a bot na nna dn =>
      decide (a < dag.gates.length) &&
      decide (dag.gates[bot]? = some .constFalse) &&
      decide (dag.gates[na]? = some (.imp a bot)) &&
      decide (dag.gates[nna]? = some (.imp na bot)) &&
      decide (dag.gates[dn]? = some (.imp nna a))
  | .mp iImp iAnt =>
      decide (iImp < prev.length) && decide (iAnt < prev.length) &&
      match dag.gates[prev.getD iImp 0]? with
      | some (.imp l _) => decide (prev.getD iAnt 0 = l)
      | _ => false

/-- Execute a sequence of `CFStep`s, recording the derived gate index at each line. -/
def cfRun (dag : CircuitDAG) (prev : List Nat) : List CFStep → List Nat
  | [] => prev
  | s :: ss => cfRun dag (prev ++ [s.gate dag prev]) ss

/-- Sequential validity check for a list of `CFStep`s. -/
def cfStepsValid (dag : CircuitDAG) (prev : List Nat) : List CFStep → Bool
  | [] => true
  | s :: ss => s.isValid dag prev && cfStepsValid dag (prev ++ [s.gate dag prev]) ss

/-- Length of `cfRun dag prev ss` equals `prev.length + ss.length`. -/
theorem cfRun_length (dag : CircuitDAG) (prev : List Nat) (ss : List CFStep) :
    (cfRun dag prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cfRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Distributivity of `cfRun` over list concatenation. -/
theorem cfRun_append (dag : CircuitDAG) (prev : List Nat) (s₁ s₂ : List CFStep) :
    cfRun dag prev (s₁ ++ s₂) = cfRun dag (cfRun dag prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cfRun, ih]

/-- Splitting `cfStepsValid` over list concatenation. -/
theorem cfStepsValid_append (dag : CircuitDAG) (prev : List Nat) (s₁ s₂ : List CFStep) :
    cfStepsValid dag prev (s₁ ++ s₂) =
      (cfStepsValid dag prev s₁ && cfStepsValid dag (cfRun dag prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cfStepsValid, cfRun, ih, Bool.and_assoc]

/-- Prefix gate indices in `prev` are preserved identically after `cfRun`. -/
theorem cfRun_getD_prefix (dag : CircuitDAG) (prev : List Nat) (ss : List CFStep)
    (k : Nat) (hk : k < prev.length) :
    (cfRun dag prev ss).getD k 0 = prev.getD k 0 := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.gate dag prev]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hk
      dsimp only [cfRun]
      rw [ih _ hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Closed Circuit Frege (`CF`) derivation of propositional formula `goal`. -/
structure CFDeriv (goal : PForm) where
  dag : CircuitDAG
  outGate : Nat
  outRep : dag.Represents outGate goal
  steps : List CFStep
  valid : cfStepsValid dag [] steps = true
  nonempty : steps ≠ []
  last_eq : (cfRun dag [] steps).getD (steps.length - 1) 0 = outGate

/-- Total proof size of a `CFDeriv`: number of DAG gates plus number of derivation steps. -/
def CFDeriv.proofSize {goal : PForm} (π : CFDeriv goal) : Nat :=
  π.dag.gates.length + π.steps.length

private theorem cfStep_sound (dag : CircuitDAG) (prev : List Nat) (s : CFStep) (ρ : Nat → Bool)
    (hv : s.isValid dag prev = true)
    (hprev : ∀ i < prev.length, evalCircuitDAG ρ dag (prev.getD i 0) = true) :
    evalCircuitDAG ρ dag (s.gate dag prev) = true := by
  cases s with
  | axK a b ba k =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [CFStep.gate]
      rw [evalCircuitDAG_imp ρ dag hv.2, evalCircuitDAG_imp ρ dag hv.1.2]
      cases evalCircuitDAG ρ dag a <;> cases evalCircuitDAG ρ dag b <;> rfl
  | axS a b c bc abc ab ac abac s =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [CFStep.gate]
      rw [evalCircuitDAG_imp ρ dag hv.2, evalCircuitDAG_imp ρ dag hv.1.2,
        evalCircuitDAG_imp ρ dag hv.1.1.2, evalCircuitDAG_imp ρ dag hv.1.1.1.2,
        evalCircuitDAG_imp ρ dag hv.1.1.1.1.2, evalCircuitDAG_imp ρ dag hv.1.1.1.1.1.2]
      cases evalCircuitDAG ρ dag a <;> cases evalCircuitDAG ρ dag b <;>
        cases evalCircuitDAG ρ dag c <;> rfl
  | axDN a bot na nna dn =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [CFStep.gate]
      rw [evalCircuitDAG_imp ρ dag hv.2, evalCircuitDAG_imp ρ dag hv.1.2,
        evalCircuitDAG_imp ρ dag hv.1.1.2, evalCircuitDAG_constFalse ρ dag hv.1.1.1.2]
      cases evalCircuitDAG ρ dag a <;> rfl
  | mp iImp iAnt =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [CFStep.gate]
      have hImp := hprev iImp hv.1.1
      have hAnt := hprev iAnt hv.1.2
      cases hg : dag.gates[prev.getD iImp 0]? with
      | none => rw [hg] at hv; cases hv.2
      | some g =>
          rw [hg] at hv
          cases g with
          | input _ | constFalse => cases hv.2
          | imp l r =>
              have hl : prev.getD iAnt 0 = l := of_decide_eq_true hv.2
              rw [evalCircuitDAG_imp ρ dag hg, ← hl, hAnt] at hImp
              exact hImp

private theorem cfSteps_sound_inv (dag : CircuitDAG) (ρ : Nat → Bool) (ss : List CFStep) :
    ∀ prev, cfStepsValid dag prev ss = true →
      (∀ i < prev.length, evalCircuitDAG ρ dag (prev.getD i 0) = true) →
      ∀ i < (cfRun dag prev ss).length, evalCircuitDAG ρ dag ((cfRun dag prev ss).getD i 0) = true := by
  induction ss with
  | nil => intro prev _ hp i hi; exact hp i hi
  | cons s ss ih =>
      intro prev hv hp i hi
      simp only [cfStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.gate dag prev]) hv.2 _ i hi
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hp k hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact cfStep_sound dag prev s ρ hv.1 hp

/-- **Soundness of Circuit Frege (`cf_sound`, `[propext, Quot.sound]`):**
every closed `CFDeriv goal` certifies that `goal` is a tautology. -/
theorem cf_sound {goal : PForm} (π : CFDeriv goal) (ρ : Nat → Bool) :
    goal.eval ρ = true := by
  have hall := cfSteps_sound_inv π.dag ρ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cfRun π.dag [] π.steps).length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hev := hall (π.steps.length - 1) hlt
  rw [π.last_eq, π.outRep.eval_eq ρ] at hev
  exact hev

/-! ### Direction A: `CF` `p`-Simulates `EF` (`efToCF`, Linear Size via Hash-Consed DAG) -/

private theorem cfStep_append_gates {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) (prev : List Nat) (s : CFStep)
    (hv : s.isValid dag₁ prev = true) :
    s.isValid dag₂ prev = true ∧ s.gate dag₂ prev = s.gate dag₁ prev := by
  have hget : ∀ {idx : Nat} {g : CircuitGate},
      dag₁.gates[idx]? = some g → dag₂.gates[idx]? = some g := fun h => by
    rw [hExt, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hlen : ∀ {idx : Nat}, idx < dag₁.gates.length → idx < dag₂.gates.length := fun h => by
    rw [hExt, List.length_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  cases s with
  | axK a b ba k =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨⟨⟨hlen hv.1.1.1, hlen hv.1.1.2⟩, hget hv.1.2⟩, hget hv.2⟩, rfl⟩
  | axS a b c bc abc ab ac abac s =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen hv.1.1.1.1.1.1.1.1, hlen hv.1.1.1.1.1.1.1.2⟩,
        hlen hv.1.1.1.1.1.1.2⟩, hget hv.1.1.1.1.1.2⟩, hget hv.1.1.1.1.2⟩,
        hget hv.1.1.1.2⟩, hget hv.1.1.2⟩, hget hv.1.2⟩, hget hv.2⟩, rfl⟩
  | axDN a bot na nna dn =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨⟨⟨⟨⟨hlen hv.1.1.1.1, hget hv.1.1.1.2⟩, hget hv.1.1.2⟩, hget hv.1.2⟩, hget hv.2⟩, rfl⟩
  | mp iImp iAnt =>
      simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      dsimp only [CFStep.gate]
      cases hg : dag₁.gates[prev.getD iImp 0]? with
      | none => rw [hg] at hv; cases hv.2
      | some g =>
          rw [hg] at hv; rw [hget hg]
          cases g with
          | input _ | constFalse => cases hv.2
          | imp l r => exact ⟨⟨hv.1, hv.2⟩, rfl⟩

private theorem cfSteps_append_gates {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) (ss : List CFStep) :
    ∀ prev, cfStepsValid dag₁ prev ss = true →
      cfStepsValid dag₂ prev ss = true ∧ cfRun dag₂ prev ss = cfRun dag₁ prev ss := by
  induction ss with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cfStepsValid, Bool.and_eq_true] at hv
      have hs := cfStep_append_gates hExt prev s hv.1
      have hrec := ih (prev ++ [s.gate dag₁ prev]) hv.2
      exact ⟨by simp only [cfStepsValid, Bool.and_eq_true, hs.1, hs.2, hrec.1, and_self],
        by simp only [cfRun, hs.2, hrec.2]⟩

private structure DAGAlloc where
  dag : CircuitDAG
  nodup : dag.gates.Nodup

private def findGateIdx (g : CircuitGate) :
    (gs : List CircuitGate) →
    PSum { idx : Nat // gs[idx]? = some g } (g ∉ gs)
  | [] => PSum.inr (fun h => by cases h)
  | x :: xs =>
      if h : x = g then
        PSum.inl ⟨0, by rw [List.getElem?_cons_zero, h]⟩
      else
        match findGateIdx g xs with
        | PSum.inl ⟨idx, hidx⟩ => PSum.inl ⟨idx + 1, by rw [List.getElem?_cons_succ]; exact hidx⟩
        | PSum.inr hnot => PSum.inr (fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact h rfl
            · exact hnot hrest)

private def DAGAlloc.findOrPush (da : DAGAlloc) (g : CircuitGate)
    (hg : match g with | .imp l r => l < da.dag.gates.length ∧ r < da.dag.gates.length | _ => True) :
    { r : DAGAlloc × Nat //
      (∃ more, r.1.dag.gates = da.dag.gates ++ more ∧ more.length ≤ 1) ∧
      r.1.dag.gates[r.2]? = some g } :=
  match findGateIdx g da.dag.gates with
  | PSum.inl ⟨idx, hidx⟩ =>
      ⟨(da, idx), ⟨[], (List.append_nil _).symm, Nat.zero_le 1⟩, hidx⟩
  | PSum.inr hnot =>
      let dag' : CircuitDAG :=
        { gates := da.dag.gates ++ [g]
          valid := fun i hi => by
            rw [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
            · simp only [List.getElem_append_left hlt]; exact da.dag.valid i hlt
            · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact hg }
      have hnd' : dag'.gates.Nodup := by
        refine List.nodup_append.mpr ⟨da.nodup, List.nodup_singleton g, ?_⟩
        intro a ha b hb heq
        subst heq; rw [List.mem_singleton.mp hb] at ha; exact hnot ha
      ⟨(⟨dag', hnd'⟩, da.dag.gates.length),
        ⟨[g], rfl, Nat.le_refl 1⟩,
        by simp only [dag', List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero]⟩

private theorem dag_nodup_getElem?_inj {dag : CircuitDAG} (hnd : dag.gates.Nodup)
    {i j : Nat} {g : CircuitGate} (hi : dag.gates[i]? = some g) (hj : dag.gates[j]? = some g) :
    i = j := by
  have hi' := List.getElem?_eq_some_iff.mp hi
  have hj' := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hnd).mp (hi'.2.trans hj'.2.symm)

private theorem dag_len_mono {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) {x : Nat} (hx : x < dag₁.gates.length) :
    x < dag₂.gates.length := by
  rw [hExt, List.length_append]; exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)

private theorem dag_get?_mono {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) {idx : Nat} {g : CircuitGate}
    (hg : dag₁.gates[idx]? = some g) : dag₂.gates[idx]? = some g := by
  rw [hExt, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]; exact hg

private def MatchesWith (dag : CircuitDAG) (vm : Nat → Option Nat) : Nat → PForm → Prop
  | g, .var v =>
      match vm v with
      | some gv => g = gv
      | none => dag.gates[g]? = some (.input v)
  | g, .bot => dag.gates[g]? = some .constFalse
  | g, .imp α β =>
      ∃ l r, dag.gates[g]? = some (.imp l r) ∧
        MatchesWith dag vm l α ∧ MatchesWith dag vm r β

private def VarMapOk (dag : CircuitDAG) (vm : Nat → Option Nat) : Prop :=
  ∀ v g, vm v = some g → g < dag.gates.length

private theorem VarMapOk.append_right {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) {vm : Nat → Option Nat}
    (h : VarMapOk dag₁ vm) : VarMapOk dag₂ vm :=
  fun v g hv => dag_len_mono hExt (h v g hv)

private theorem MatchesWith.append_right {dag₁ dag₂ : CircuitDAG} {more : List CircuitGate}
    (hExt : dag₂.gates = dag₁.gates ++ more) {vm : Nat → Option Nat}
    {g : Nat} {φ : PForm} (h : MatchesWith dag₁ vm g φ) :
    MatchesWith dag₂ vm g φ := by
  induction φ generalizing g with
  | var v =>
      dsimp only [MatchesWith] at h ⊢
      cases hvm : vm v with
      | some gv => rw [hvm] at h; exact h
      | none => rw [hvm] at h; exact dag_get?_mono hExt h
  | bot => exact dag_get?_mono hExt h
  | imp α β ih₁ ih₂ =>
      rcases h with ⟨l, r, hg, hl, hr⟩
      exact ⟨l, r, dag_get?_mono hExt hg, ih₁ hl, ih₂ hr⟩

private theorem MatchesWith.lt {dag : CircuitDAG} {vm : Nat → Option Nat}
    (hok : VarMapOk dag vm) {g : Nat} {φ : PForm} (h : MatchesWith dag vm g φ) :
    g < dag.gates.length := by
  cases φ with
  | var v =>
      dsimp only [MatchesWith] at h
      cases hvm : vm v with
      | some gv => rw [hvm] at h; rw [h]; exact hok v gv hvm
      | none => rw [hvm] at h; exact (List.getElem?_eq_some_iff.mp h).1
  | bot => exact (List.getElem?_eq_some_iff.mp h).1
  | imp _ _ => rcases h with ⟨_, _, hg, _, _⟩; exact (List.getElem?_eq_some_iff.mp hg).1

private theorem MatchesWith.unique {dag : CircuitDAG} (hnd : dag.gates.Nodup)
    {vm : Nat → Option Nat} {φ : PForm} :
    ∀ {g₁ g₂}, MatchesWith dag vm g₁ φ → MatchesWith dag vm g₂ φ → g₁ = g₂ := by
  induction φ with
  | var v =>
      intro g₁ g₂ h₁ h₂
      dsimp only [MatchesWith] at h₁ h₂
      cases hvm : vm v with
      | some gv => rw [hvm] at h₁ h₂; exact h₁.trans h₂.symm
      | none => rw [hvm] at h₁ h₂; exact dag_nodup_getElem?_inj hnd h₁ h₂
  | bot => intro _ _ h₁ h₂; exact dag_nodup_getElem?_inj hnd h₁ h₂
  | imp α β ih₁ ih₂ =>
      intro _ _ h₁ h₂
      rcases h₁ with ⟨l₁, r₁, hg₁, hl₁, hr₁⟩
      rcases h₂ with ⟨l₂, r₂, hg₂, hl₂, hr₂⟩
      have hl := ih₁ hl₁ hl₂; have hr := ih₂ hr₁ hr₂
      subst hl; subst hr; exact dag_nodup_getElem?_inj hnd hg₁ hg₂

private def extVarMap (base defsLen : Nat) (extGate : Nat → Nat) : Nat → Option Nat :=
  fun v => if base ≤ v ∧ v < base + defsLen then some (extGate (v - base)) else none

private theorem MatchesWith.toRepresents {dag : CircuitDAG} {extGate : Nat → Nat}
    {base defsLen g : Nat} {φ : PForm}
    (h : MatchesWith dag (extVarMap base defsLen extGate) g φ) (hlt : φ.maxVarSucc ≤ base) :
    dag.Represents g φ := by
  induction φ generalizing g with
  | var v =>
      simp only [PForm.maxVarSucc] at hlt
      have hnot : ¬ (base ≤ v ∧ v < base + defsLen) := fun hc => Nat.not_lt_of_ge hc.1 hlt
      dsimp only [MatchesWith, extVarMap] at h
      simp only [hnot, ↓reduceIte] at h; exact h
  | bot => exact h
  | imp α β ih₁ ih₂ =>
      simp only [PForm.maxVarSucc, Nat.max_le] at hlt
      rcases h with ⟨l, r, hg, hl, hr⟩
      exact ⟨l, r, hg, ih₁ hl hlt.1, ih₂ hr hlt.2⟩

private theorem MatchesWith.congr_ext {dag : CircuitDAG} {e₁ e₂ : Nat → Nat} {base d₁ d₂ : Nat}
    (hd : d₁ ≤ d₂) (he : ∀ j < d₁, e₂ j = e₁ j) {g : Nat} {φ : PForm}
    (hlt : φ.maxVarSucc ≤ base + d₁)
    (h : MatchesWith dag (extVarMap base d₁ e₁) g φ) :
    MatchesWith dag (extVarMap base d₂ e₂) g φ := by
  induction φ generalizing g with
  | var v =>
      simp only [PForm.maxVarSucc] at hlt
      dsimp only [MatchesWith, extVarMap] at h ⊢
      rcases Decidable.em (base ≤ v) with hge | hltB
      · have h1 : base ≤ v ∧ v < base + d₁ := ⟨hge, hlt⟩
        have h2 : base ≤ v ∧ v < base + d₂ :=
          ⟨hge, Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left hd base)⟩
        simp only [h1, h2, ↓reduceIte] at h ⊢
        rw [he (v - base) (Nat.sub_lt_left_of_lt_add hge hlt)]; exact h
      · have h1 : ¬ (base ≤ v ∧ v < base + d₁) := fun hc => hltB hc.1
        have h2 : ¬ (base ≤ v ∧ v < base + d₂) := fun hc => hltB hc.1
        simp only [h1, h2, ↓reduceIte] at h ⊢; exact h
  | bot => exact h
  | imp α β ih₁ ih₂ =>
      simp only [PForm.maxVarSucc, Nat.max_le] at hlt
      rcases h with ⟨l, r, hg, hl, hr⟩
      exact ⟨l, r, hg, ih₁ hlt.1 hl, ih₂ hlt.2 hr⟩

private def compilePFormWith (da : DAGAlloc) (vm : Nat → Option Nat) (hok : VarMapOk da.dag vm) :
    (φ : PForm) →
    { r : DAGAlloc × Nat //
      (∃ more, r.1.dag.gates = da.dag.gates ++ more ∧ more.length ≤ φ.formSize) ∧
      MatchesWith r.1.dag vm r.2 φ }
  | .var v =>
      match hvm : vm v with
      | some gv =>
          ⟨(da, gv), ⟨[], (List.append_nil _).symm, Nat.zero_le 1⟩,
            by dsimp only [MatchesWith]; rw [hvm]⟩
      | none =>
          match da.findOrPush (.input v) trivial with
          | ⟨(da', g), hm, hg⟩ =>
              ⟨(da', g), hm, by dsimp only [MatchesWith]; rw [hvm]; exact hg⟩
  | .bot =>
      match da.findOrPush .constFalse trivial with
      | ⟨(da', g), hm, hg⟩ => ⟨(da', g), hm, hg⟩
  | .imp α β =>
      match compilePFormWith da vm hok α with
      | ⟨(da1, gL), hm1, hML⟩ =>
        have hok1 : VarMapOk da1.dag vm := let ⟨_, e1, _⟩ := hm1; hok.append_right e1
        match compilePFormWith da1 vm hok1 β with
        | ⟨(da2, gR), hm2, hMR⟩ =>
          have hok2 : VarMapOk da2.dag vm := let ⟨_, e2, _⟩ := hm2; hok1.append_right e2
          have hML2 : MatchesWith da2.dag vm gL α := let ⟨_, e2, _⟩ := hm2; hML.append_right e2
          match da2.findOrPush (.imp gL gR) ⟨hML2.lt hok2, hMR.lt hok2⟩ with
          | ⟨(da3, gI), hm3, hgI⟩ =>
            ⟨(da3, gI),
              by
                rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
                rcases hm3 with ⟨m3, e3, l3⟩
                dsimp only at e1 e2 e3
                refine ⟨m1 ++ m2 ++ m3, by simp only [e3, e2, e1, List.append_assoc], ?_⟩
                simp only [List.length_append, PForm.formSize]
                rw [Nat.add_comm 1 α.formSize, Nat.add_right_comm α.formSize 1 β.formSize]
                exact Nat.add_le_add (Nat.add_le_add l1 l2) l3,
              let ⟨_, e3, _⟩ := hm3
              ⟨gL, gR, hgI, hML2.append_right e3, hMR.append_right e3⟩⟩

private def allocExtDefsDAGAux (base : Nat) :
    (done : Nat) → (rest : List PForm) → pefExtValid (base + done) rest →
    (da : DAGAlloc) → (extGate : Nat → Nat) →
    (∀ j < done, extGate j < da.dag.gates.length) →
    { r : DAGAlloc × (Nat → Nat) //
      (∃ more, r.1.dag.gates = da.dag.gates ++ more ∧ more.length ≤ PForm.listFormSize rest) ∧
      (∀ j < done, r.2 j = extGate j) ∧
      (∀ j < done + rest.length, r.2 j < r.1.dag.gates.length) ∧
      (∀ j (hj : j < rest.length),
        MatchesWith r.1.dag (extVarMap base (done + rest.length) r.2) (r.2 (done + j)) (rest[j]'hj)) }
  | _, [], _, da, extGate, hext =>
      ⟨(da, extGate), ⟨[], (List.append_nil _).symm, Nat.zero_le 0⟩,
        fun _ _ => rfl, fun j hj => hext j (by rw [List.length_nil, Nat.add_zero] at hj; exact hj),
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | done, D :: rest, hval, da, extGate, hext =>
      have hok0 : VarMapOk da.dag (extVarMap base done extGate) := fun v g hv => by
        dsimp only [extVarMap] at hv
        split at hv
        · rename_i hc; cases hv; exact hext (v - base) (Nat.sub_lt_left_of_lt_add hc.1 hc.2)
        · cases hv
      match compilePFormWith da (extVarMap base done extGate) hok0 D with
      | ⟨(da1, gD), hm1, hMD⟩ =>
        let extGate1 : Nat → Nat := fun j => if j = done then gD else extGate j
        have hok1D : VarMapOk da1.dag (extVarMap base done extGate) :=
          let ⟨_, e1, _⟩ := hm1; hok0.append_right e1
        have hext1 : ∀ j < done + 1, extGate1 j < da1.dag.gates.length := fun j hj => by
          dsimp only [extGate1]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · have hne : j ≠ done := Nat.ne_of_lt hlt
            simp only [hne, ↓reduceIte]
            let ⟨_, e1, _⟩ := hm1; exact dag_len_mono e1 (hext j hlt)
          · simp only [↓reduceIte]; exact hMD.lt hok1D
        have hvalR : pefExtValid (base + (done + 1)) rest := by rw [← Nat.add_assoc]; exact hval.2
        match allocExtDefsDAGAux base (done + 1) rest hvalR da1 extGate1 hext1 with
        | ⟨(da2, extGate2), hm2, hEq2, hlt2, hMR⟩ =>
          have hlenEq : done + (D :: rest).length = done + 1 + rest.length := by
            rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
          ⟨(da2, extGate2),
            by
              rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
              dsimp only at e1 e2
              refine ⟨m1 ++ m2, by simp only [e2, e1, List.append_assoc], ?_⟩
              simp only [List.length_append, PForm.listFormSize, List.map_cons, List.sum_cons]
              exact Nat.add_le_add l1 l2,
            fun j hj => by
              dsimp only at hEq2 ⊢
              rw [hEq2 j (Nat.lt_succ_of_lt hj)]
              have hne : j ≠ done := Nat.ne_of_lt hj
              dsimp only [extGate1]; simp only [hne, ↓reduceIte],
            fun j hj => hlt2 j (hlenEq ▸ hj),
            fun j hj => by
              cases j with
              | zero =>
                  simp only [Nat.add_zero, List.getElem_cons_zero]
                  dsimp only at hEq2
                  have heqD : extGate2 done = gD := by
                    rw [hEq2 done (Nat.lt_succ_self done)]
                    dsimp only [extGate1]; simp only [↓reduceIte]
                  rw [heqD]
                  rcases hm2 with ⟨_, e2, _⟩
                  exact (hMD.append_right e2).congr_ext (Nat.le_add_right done (D :: rest).length)
                    (fun i hi => by
                      rw [hEq2 i (Nat.lt_succ_of_lt hi)]
                      have hne : i ≠ done := Nat.ne_of_lt hi
                      dsimp only [extGate1]; simp only [hne, ↓reduceIte])
                    hval.1
              | succ j' =>
                  have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                  have hidx : done + (j' + 1) = (done + 1) + j' := by
                    rw [Nat.add_assoc, Nat.add_comm 1 j']
                  simp only [List.getElem_cons_succ, hidx, hlenEq]
                  exact hMR j' hj'⟩

private structure CFBuilder where
  da : DAGAlloc
  steps : List CFStep
  lines : List Nat
  valid : cfStepsValid da.dag [] steps = true
  lines_eq : lines = cfRun da.dag [] steps

private theorem CFBuilder.lines_length (cb : CFBuilder) : cb.lines.length = cb.steps.length := by
  rw [cb.lines_eq, cfRun_length, List.length_nil, Nat.zero_add]

private def CFBuilder.withDAG (cb : CFBuilder) (da' : DAGAlloc)
    (hExt : ∃ more, da'.dag.gates = cb.da.dag.gates ++ more) : CFBuilder where
  da := da'
  steps := cb.steps
  lines := cb.lines
  valid := let ⟨_, e⟩ := hExt; (cfSteps_append_gates e cb.steps [] cb.valid).1
  lines_eq := let ⟨_, e⟩ := hExt; cb.lines_eq.trans (cfSteps_append_gates e cb.steps [] cb.valid).2.symm

private def CFBuilder.pushStep (cb : CFBuilder) (s : CFStep)
    (hs : s.isValid cb.da.dag cb.lines = true) : CFBuilder where
  da := cb.da
  steps := cb.steps ++ [s]
  lines := cb.lines ++ [s.gate cb.da.dag cb.lines]
  valid := by
    rw [cfStepsValid_append, cb.valid, Bool.true_and, ← cb.lines_eq]
    simp only [cfStepsValid, hs, Bool.and_true]
  lines_eq := by rw [cfRun_append, ← cb.lines_eq]; rfl

private theorem CFBuilder.pushStep_getD_old (cb : CFBuilder) (s : CFStep)
    (hs : s.isValid cb.da.dag cb.lines = true) {k : Nat} (hk : k < cb.lines.length) :
    (cb.pushStep s hs).lines.getD k 0 = cb.lines.getD k 0 := by
  simp only [CFBuilder.pushStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem CFBuilder.pushStep_getD_new (cb : CFBuilder) (s : CFStep)
    (hs : s.isValid cb.da.dag cb.lines = true) :
    (cb.pushStep s hs).lines.getD cb.lines.length 0 = s.gate cb.da.dag cb.lines := by
  simp only [CFBuilder.pushStep, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private abbrev CFStepRes (cb : CFBuilder) (vm : Nat → Option Nat) (T : PForm) (gBud sBud : Nat) :=
  { cb' : CFBuilder //
    (∃ more, cb'.da.dag.gates = cb.da.dag.gates ++ more ∧ more.length ≤ gBud) ∧
    cb.lines.length < cb'.lines.length ∧
    cb'.lines.length ≤ cb.lines.length + sBud ∧
    (∀ k < cb.lines.length, cb'.lines.getD k 0 = cb.lines.getD k 0) ∧
    MatchesWith cb'.da.dag vm (cb'.lines.getD (cb'.lines.length - 1) 0) T }

private def cfEmitAxK (cb : CFBuilder) (vm : Nat → Option Nat) (hok : VarMapOk cb.da.dag vm)
    (φ ψ : PForm) : CFStepRes cb vm (φ.imp (ψ.imp φ)) (φ.imp (ψ.imp φ)).formSize 1 :=
  match compilePFormWith cb.da vm hok φ with
  | ⟨(da1, a), hm1, hMa⟩ =>
    have hok1 := let ⟨_, e1, _⟩ := hm1; hok.append_right e1
    match compilePFormWith da1 vm hok1 ψ with
    | ⟨(da2, b), hm2, hMb⟩ =>
      have hok2 := let ⟨_, e2, _⟩ := hm2; hok1.append_right e2
      have hMa2 := let ⟨_, e2, _⟩ := hm2; hMa.append_right e2
      match da2.findOrPush (.imp b a) ⟨hMb.lt hok2, hMa2.lt hok2⟩ with
      | ⟨(da3, ba), hm3, hgBA⟩ =>
        have hok3 := let ⟨_, e3, _⟩ := hm3; hok2.append_right e3
        have hMa3 := let ⟨_, e3, _⟩ := hm3; hMa2.append_right e3
        have hMb3 := let ⟨_, e3, _⟩ := hm3; hMb.append_right e3
        match da3.findOrPush (.imp a ba) ⟨hMa3.lt hok3, (List.getElem?_eq_some_iff.mp hgBA).1⟩ with
        | ⟨(da4, k), hm4, hgK⟩ =>
          have hTot : ∃ more, da4.dag.gates = cb.da.dag.gates ++ more ∧
              more.length ≤ (φ.imp (ψ.imp φ)).formSize := by
            rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
            rcases hm3 with ⟨m3, e3, l3⟩; rcases hm4 with ⟨m4, e4, l4⟩
            dsimp only at e1 e2 e3 e4
            refine ⟨m1 ++ m2 ++ m3 ++ m4, by simp only [e4, e3, e2, e1, List.append_assoc], ?_⟩
            simp only [List.length_append, PForm.formSize]
            have := PForm.formSize_pos φ; omega
          let cb1 := cb.withDAG da4 (let ⟨m, e, _⟩ := hTot; ⟨m, e⟩)
          have hok4 := let ⟨_, e4, _⟩ := hm4; hok3.append_right e4
          have hMa4 := let ⟨_, e4, _⟩ := hm4; hMa3.append_right e4
          have hMb4 := let ⟨_, e4, _⟩ := hm4; hMb3.append_right e4
          have hgBA4 : da4.dag.gates[ba]? = some (.imp b a) :=
            let ⟨_, e4, _⟩ := hm4; dag_get?_mono e4 hgBA
          have hv : (CFStep.axK a b ba k).isValid cb1.da.dag cb1.lines = true := by
            simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hMa4.lt hok4, hMb4.lt hok4⟩, hgBA4⟩, hgK⟩
          let cb2 := cb1.pushStep (.axK a b ba k) hv
          ⟨cb2, hTot,
            by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                 List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
            by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                 List.length_append, List.length_singleton]; exact Nat.le_refl _,
            fun j hj => cb1.pushStep_getD_old _ hv hj,
            by
              have hlen : cb2.lines.length - 1 = cb1.lines.length := by
                simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton,
                  Nat.add_sub_cancel]
              rw [hlen, cb1.pushStep_getD_new _ hv]
              exact ⟨a, ba, hgK, hMa4, ⟨b, a, hgBA4, hMb4, hMa4⟩⟩⟩

private def cfEmitAxS_sub (da : DAGAlloc) (vm : Nat → Option Nat) (hok : VarMapOk da.dag vm)
    (φ ψ χ : PForm) :
    { r : DAGAlloc × Nat × Nat × Nat × Nat × Nat //
      (∃ more, r.1.dag.gates = da.dag.gates ++ more ∧
        more.length ≤ φ.formSize + ψ.formSize + χ.formSize + 2) ∧
      MatchesWith r.1.dag vm r.2.1 φ ∧ MatchesWith r.1.dag vm r.2.2.1 ψ ∧
      MatchesWith r.1.dag vm r.2.2.2.1 χ ∧
      r.1.dag.gates[r.2.2.2.2.1]? = some (.imp r.2.2.1 r.2.2.2.1) ∧
      r.1.dag.gates[r.2.2.2.2.2]? = some (.imp r.2.1 r.2.2.2.2.1) } :=
  match compilePFormWith da vm hok φ with
  | ⟨(da1, a), hm1, hMa⟩ =>
    have hok1 := let ⟨_, e1, _⟩ := hm1; hok.append_right e1
    match compilePFormWith da1 vm hok1 ψ with
    | ⟨(da2, b), hm2, hMb⟩ =>
      have hok2 := let ⟨_, e2, _⟩ := hm2; hok1.append_right e2
      match compilePFormWith da2 vm hok2 χ with
      | ⟨(da3, c), hm3, hMc⟩ =>
        have hok3 : VarMapOk da3.dag vm := let ⟨_, e3, _⟩ := hm3; hok2.append_right e3
        have hMa3 : MatchesWith da3.dag vm a φ :=
          let ⟨_, e2, _⟩ := hm2; let ⟨_, e3, _⟩ := hm3; (hMa.append_right e2).append_right e3
        have hMb3 : MatchesWith da3.dag vm b ψ := let ⟨_, e3, _⟩ := hm3; hMb.append_right e3
        match da3.findOrPush (.imp b c) ⟨hMb3.lt hok3, hMc.lt hok3⟩ with
        | ⟨(da4, bc), hm4, hgBC⟩ =>
          have hok4 : VarMapOk da4.dag vm := let ⟨_, e4, _⟩ := hm4; hok3.append_right e4
          have hMa4 : MatchesWith da4.dag vm a φ := let ⟨_, e4, _⟩ := hm4; hMa3.append_right e4
          have hMb4 : MatchesWith da4.dag vm b ψ := let ⟨_, e4, _⟩ := hm4; hMb3.append_right e4
          have hMc4 : MatchesWith da4.dag vm c χ := let ⟨_, e4, _⟩ := hm4; hMc.append_right e4
          match da4.findOrPush (.imp a bc) ⟨hMa4.lt hok4, (List.getElem?_eq_some_iff.mp hgBC).1⟩ with
          | ⟨(da5, abc), hm5, hgABC⟩ =>
            ⟨(da5, a, b, c, bc, abc),
              by
                rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
                rcases hm3 with ⟨m3, e3, l3⟩; rcases hm4 with ⟨m4, e4, l4⟩; rcases hm5 with ⟨m5, e5, l5⟩
                dsimp only at e1 e2 e3 e4 e5
                refine ⟨m1 ++ m2 ++ m3 ++ m4 ++ m5,
                  by simp only [e5, e4, e3, e2, e1, List.append_assoc], ?_⟩
                simp only [List.length_append]; omega,
              let ⟨_, e5, _⟩ := hm5; hMa4.append_right e5,
              let ⟨_, e5, _⟩ := hm5; hMb4.append_right e5,
              let ⟨_, e5, _⟩ := hm5; hMc4.append_right e5,
              let ⟨_, e5, _⟩ := hm5; dag_get?_mono e5 hgBC, hgABC⟩

private def cfEmitAxS (cb : CFBuilder) (vm : Nat → Option Nat) (hok : VarMapOk cb.da.dag vm)
    (φ ψ χ : PForm) :
    CFStepRes cb vm ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
      ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize 1 :=
  match cfEmitAxS_sub cb.da vm hok φ ψ χ with
  | ⟨(da5, a, b, c, bc, abc), hm5, hMa5, hMb5, hMc5, hgBC5, hgABC5⟩ =>
    have hok5 := let ⟨_, e5, _⟩ := hm5; hok.append_right e5
    match da5.findOrPush (.imp a b) ⟨hMa5.lt hok5, hMb5.lt hok5⟩ with
    | ⟨(da6, ab), hm6, hgAB⟩ =>
      have hok6 := let ⟨_, e6, _⟩ := hm6; hok5.append_right e6
      have hMa6 := let ⟨_, e6, _⟩ := hm6; hMa5.append_right e6
      have hMc6 := let ⟨_, e6, _⟩ := hm6; hMc5.append_right e6
      match da6.findOrPush (.imp a c) ⟨hMa6.lt hok6, hMc6.lt hok6⟩ with
      | ⟨(da7, ac), hm7, hgAC⟩ =>
        have hgAB7 := let ⟨_, e7, _⟩ := hm7; dag_get?_mono e7 hgAB
        match da7.findOrPush (.imp ab ac)
            ⟨(List.getElem?_eq_some_iff.mp hgAB7).1, (List.getElem?_eq_some_iff.mp hgAC).1⟩ with
        | ⟨(da8, abac), hm8, hgABAC⟩ =>
          have hgABC8 : da8.dag.gates[abc]? = some (.imp a bc) :=
            let ⟨_, e6, _⟩ := hm6; let ⟨_, e7, _⟩ := hm7; let ⟨_, e8, _⟩ := hm8
            dag_get?_mono e8 (dag_get?_mono e7 (dag_get?_mono e6 hgABC5))
          match da8.findOrPush (.imp abc abac)
              ⟨(List.getElem?_eq_some_iff.mp hgABC8).1, (List.getElem?_eq_some_iff.mp hgABAC).1⟩ with
          | ⟨(da9, s), hm9, hgS⟩ =>
            have hTot : ∃ more, da9.dag.gates = cb.da.dag.gates ++ more ∧
                more.length ≤ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize := by
              rcases hm5 with ⟨m5, e5, l5⟩; rcases hm6 with ⟨m6, e6, l6⟩
              rcases hm7 with ⟨m7, e7, l7⟩; rcases hm8 with ⟨m8, e8, l8⟩; rcases hm9 with ⟨m9, e9, l9⟩
              dsimp only at e5 e6 e7 e8 e9
              refine ⟨m5 ++ m6 ++ m7 ++ m8 ++ m9,
                by simp only [e9, e8, e7, e6, e5, List.append_assoc], ?_⟩
              simp only [List.length_append, PForm.formSize]
              have := PForm.formSize_pos φ; have := PForm.formSize_pos ψ
              have := PForm.formSize_pos χ; omega
            let cb1 := cb.withDAG da9 (let ⟨m, e, _⟩ := hTot; ⟨m, e⟩)
            have e59 : ∃ ms, da9.dag.gates = da5.dag.gates ++ ms := by
              rcases hm6 with ⟨m6, e6, _⟩; rcases hm7 with ⟨m7, e7, _⟩
              rcases hm8 with ⟨m8, e8, _⟩; rcases hm9 with ⟨m9, e9, _⟩
              dsimp only at e6 e7 e8 e9
              exact ⟨m6 ++ m7 ++ m8 ++ m9, by simp only [e9, e8, e7, e6, List.append_assoc]⟩
            have hok9 : VarMapOk da9.dag vm := let ⟨_, e⟩ := e59; hok5.append_right e
            have hMa9 : MatchesWith da9.dag vm a φ := let ⟨_, e⟩ := e59; hMa5.append_right e
            have hMb9 : MatchesWith da9.dag vm b ψ := let ⟨_, e⟩ := e59; hMb5.append_right e
            have hMc9 : MatchesWith da9.dag vm c χ := let ⟨_, e⟩ := e59; hMc5.append_right e
            have hgBC9 : da9.dag.gates[bc]? = some (.imp b c) := let ⟨_, e⟩ := e59; dag_get?_mono e hgBC5
            have hgABC9 : da9.dag.gates[abc]? = some (.imp a bc) := let ⟨_, e⟩ := e59; dag_get?_mono e hgABC5
            have hgAB9 : da9.dag.gates[ab]? = some (.imp a b) :=
              let ⟨_, e8, _⟩ := hm8; let ⟨_, e9, _⟩ := hm9; dag_get?_mono e9 (dag_get?_mono e8 hgAB7)
            have hgAC9 : da9.dag.gates[ac]? = some (.imp a c) :=
              let ⟨_, e8, _⟩ := hm8; let ⟨_, e9, _⟩ := hm9; dag_get?_mono e9 (dag_get?_mono e8 hgAC)
            have hgABAC9 : da9.dag.gates[abac]? = some (.imp ab ac) :=
              let ⟨_, e9, _⟩ := hm9; dag_get?_mono e9 hgABAC
            have hv : (CFStep.axS a b c bc abc ab ac abac s).isValid cb1.da.dag cb1.lines = true := by
              simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨⟨⟨⟨⟨⟨hMa9.lt hok9, hMb9.lt hok9⟩, hMc9.lt hok9⟩, hgBC9⟩,
                hgABC9⟩, hgAB9⟩, hgAC9⟩, hgABAC9⟩, hgS⟩
            let cb2 := cb1.pushStep (.axS a b c bc abc ab ac abac s) hv
            ⟨cb2, hTot,
              by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                   List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
              by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                   List.length_append, List.length_singleton]; exact Nat.le_refl _,
              fun j hj => cb1.pushStep_getD_old _ hv hj,
              by
                have hlen : cb2.lines.length - 1 = cb1.lines.length := by
                  simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton,
                    Nat.add_sub_cancel]
                rw [hlen, cb1.pushStep_getD_new _ hv]
                exact ⟨abc, abac, hgS,
                  ⟨a, bc, hgABC9, hMa9, ⟨b, c, hgBC9, hMb9, hMc9⟩⟩,
                  ⟨ab, ac, hgABAC9, ⟨a, b, hgAB9, hMa9, hMb9⟩, ⟨a, c, hgAC9, hMa9, hMc9⟩⟩⟩⟩

private def cfEmitAxDN (cb : CFBuilder) (vm : Nat → Option Nat) (hok : VarMapOk cb.da.dag vm)
    (φ : PForm) : CFStepRes cb vm (φ.neg.neg.imp φ) (φ.neg.neg.imp φ).formSize 1 :=
  match compilePFormWith cb.da vm hok φ with
  | ⟨(da1, a), hm1, hMa⟩ =>
    have hok1 := let ⟨_, e1, _⟩ := hm1; hok.append_right e1
    match da1.findOrPush .constFalse trivial with
    | ⟨(da2, bot), hm2, hgBot⟩ =>
      have hok2 := let ⟨_, e2, _⟩ := hm2; hok1.append_right e2
      have hMa2 := let ⟨_, e2, _⟩ := hm2; hMa.append_right e2
      match da2.findOrPush (.imp a bot) ⟨hMa2.lt hok2, (List.getElem?_eq_some_iff.mp hgBot).1⟩ with
      | ⟨(da3, na), hm3, hgNA⟩ =>
        have hgBot3 := let ⟨_, e3, _⟩ := hm3; dag_get?_mono e3 hgBot
        match da3.findOrPush (.imp na bot)
            ⟨(List.getElem?_eq_some_iff.mp hgNA).1, (List.getElem?_eq_some_iff.mp hgBot3).1⟩ with
        | ⟨(da4, nna), hm4, hgNNA⟩ =>
          have hok4 : VarMapOk da4.dag vm :=
            let ⟨_, e3, _⟩ := hm3; let ⟨_, e4, _⟩ := hm4; (hok2.append_right e3).append_right e4
          have hMa4 : MatchesWith da4.dag vm a φ :=
            let ⟨_, e3, _⟩ := hm3; let ⟨_, e4, _⟩ := hm4; (hMa2.append_right e3).append_right e4
          match da4.findOrPush (.imp nna a) ⟨(List.getElem?_eq_some_iff.mp hgNNA).1, hMa4.lt hok4⟩ with
          | ⟨(da5, dn), hm5, hgDN⟩ =>
            have hTot : ∃ more, da5.dag.gates = cb.da.dag.gates ++ more ∧
                more.length ≤ (φ.neg.neg.imp φ).formSize := by
              rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
              rcases hm3 with ⟨m3, e3, l3⟩; rcases hm4 with ⟨m4, e4, l4⟩; rcases hm5 with ⟨m5, e5, l5⟩
              dsimp only at e1 e2 e3 e4 e5
              refine ⟨m1 ++ m2 ++ m3 ++ m4 ++ m5,
                by simp only [e5, e4, e3, e2, e1, List.append_assoc], ?_⟩
              simp only [List.length_append, PForm.neg, PForm.formSize]
              have := PForm.formSize_pos φ; omega
            let cb1 := cb.withDAG da5 (let ⟨m, e, _⟩ := hTot; ⟨m, e⟩)
            have hok5 : VarMapOk da5.dag vm := let ⟨_, e5, _⟩ := hm5; hok4.append_right e5
            have hMa5 : MatchesWith da5.dag vm a φ := let ⟨_, e5, _⟩ := hm5; hMa4.append_right e5
            have hgBot5 : da5.dag.gates[bot]? = some .constFalse :=
              let ⟨_, e4, _⟩ := hm4; let ⟨_, e5, _⟩ := hm5; dag_get?_mono e5 (dag_get?_mono e4 hgBot3)
            have hgNA5 : da5.dag.gates[na]? = some (.imp a bot) :=
              let ⟨_, e4, _⟩ := hm4; let ⟨_, e5, _⟩ := hm5; dag_get?_mono e5 (dag_get?_mono e4 hgNA)
            have hgNNA5 : da5.dag.gates[nna]? = some (.imp na bot) :=
              let ⟨_, e5, _⟩ := hm5; dag_get?_mono e5 hgNNA
            have hv : (CFStep.axDN a bot na nna dn).isValid cb1.da.dag cb1.lines = true := by
              simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨⟨hMa5.lt hok5, hgBot5⟩, hgNA5⟩, hgNNA5⟩, hgDN⟩
            let cb2 := cb1.pushStep (.axDN a bot na nna dn) hv
            ⟨cb2, hTot,
              by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                   List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
              by simp only [cb2, cb1, CFBuilder.pushStep, CFBuilder.withDAG,
                   List.length_append, List.length_singleton]; exact Nat.le_refl _,
              fun j hj => cb1.pushStep_getD_old _ hv hj,
              by
                have hlen : cb2.lines.length - 1 = cb1.lines.length := by
                  simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton,
                    Nat.add_sub_cancel]
                rw [hlen, cb1.pushStep_getD_new _ hv]
                exact ⟨nna, a, hgDN, ⟨na, bot, hgNNA5, ⟨a, bot, hgNA5, hMa5, hgBot5⟩, hgBot5⟩, hMa5⟩⟩

private def cfEmitMP (cb : CFBuilder) (vm : Nat → Option Nat) {α β : PForm}
    (iImp iAnt : Nat) (hiImp : iImp < cb.lines.length) (hiAnt : iAnt < cb.lines.length)
    (hImp : MatchesWith cb.da.dag vm (cb.lines.getD iImp 0) (α.imp β))
    (hAnt : MatchesWith cb.da.dag vm (cb.lines.getD iAnt 0) α) :
    CFStepRes cb vm β 0 1 := by
  have hSpec : ∃ l r, cb.da.dag.gates[cb.lines.getD iImp 0]? = some (.imp l r) ∧
      cb.lines.getD iAnt 0 = l ∧ MatchesWith cb.da.dag vm r β := by
    rcases hImp with ⟨l, r, hgI, hMl, hMr⟩
    exact ⟨l, r, hgI, MatchesWith.unique cb.da.nodup hAnt hMl, hMr⟩
  have hv : (CFStep.mp iImp iAnt).isValid cb.da.dag cb.lines = true := by
    rcases hSpec with ⟨l, r, hgI, hlEq, _⟩
    simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hiImp, hiAnt, hgI, hlEq, and_self]
  let cb2 := cb.pushStep (.mp iImp iAnt) hv
  refine ⟨cb2, ⟨[], (List.append_nil _).symm, Nat.zero_le 0⟩,
    by simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
    by simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton]; exact Nat.le_refl _,
    fun j hj => cb.pushStep_getD_old _ hv hj, ?_⟩
  have hlen : cb2.lines.length - 1 = cb.lines.length := by
    simp only [cb2, CFBuilder.pushStep, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [hlen, cb.pushStep_getD_new _ hv]
  rcases hSpec with ⟨l, r, hgI, _, hMr⟩
  dsimp only [CFStep.gate]; rw [hgI]; exact hMr

private def cfCompileFDeriv (cb : CFBuilder) (vm : Nat → Option Nat) (hok : VarMapOk cb.da.dag vm) :
    {T : PForm} → (d : FDeriv [] T) → CFStepRes cb vm T d.treeSize d.treeSize
  | _, .hyp _ _ hm => False.elim (by cases hm)
  | _, .axK [] φ ψ =>
      match cfEmitAxK cb vm hok φ ψ with
      | ⟨cb', hm, hlt, hup, hold, hM⟩ =>
        ⟨cb', hm, hlt, Nat.le_trans hup (Nat.add_le_add_left (FDeriv.treeSize_pos _) _), hold, hM⟩
  | _, .axS [] φ ψ χ =>
      match cfEmitAxS cb vm hok φ ψ χ with
      | ⟨cb', hm, hlt, hup, hold, hM⟩ =>
        ⟨cb', hm, hlt, Nat.le_trans hup (Nat.add_le_add_left (FDeriv.treeSize_pos _) _), hold, hM⟩
  | _, .axDN [] φ =>
      match cfEmitAxDN cb vm hok φ with
      | ⟨cb', hm, hlt, hup, hold, hM⟩ =>
        ⟨cb', hm, hlt, Nat.le_trans hup (Nat.add_le_add_left (FDeriv.treeSize_pos _) _), hold, hM⟩
  | _, .mp (A := φ) (B := ψ) d₁ d₂ =>
      match cfCompileFDeriv cb vm hok d₁ with
      | ⟨cb1, hm1, hlt1, hup1, hold1, hM1⟩ =>
        have hok1 := let ⟨_, e1, _⟩ := hm1; hok.append_right e1
        match cfCompileFDeriv cb1 vm hok1 d₂ with
        | ⟨cb2, hm2, hlt2, hup2, hold2, hM2⟩ =>
          have hi1 : cb1.lines.length - 1 < cb1.lines.length :=
            Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt1) Nat.one_pos
          have hi1' : cb1.lines.length - 1 < cb2.lines.length := Nat.lt_trans hi1 hlt2
          have hi2 : cb2.lines.length - 1 < cb2.lines.length :=
            Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt2) Nat.one_pos
          have hM1' : MatchesWith cb2.da.dag vm (cb2.lines.getD (cb1.lines.length - 1) 0) (φ.imp ψ) := by
            rw [hold2 _ hi1]; let ⟨_, e2, _⟩ := hm2; exact hM1.append_right e2
          match cfEmitMP cb2 vm (cb1.lines.length - 1) (cb2.lines.length - 1) hi1' hi2 hM1' hM2 with
          | ⟨cb3, hm3, hlt3, hup3, hold3, hM3⟩ =>
            ⟨cb3,
              by
                rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩; rcases hm3 with ⟨m3, e3, l3⟩
                refine ⟨m1 ++ m2 ++ m3, by simp only [e3, e2, e1, List.append_assoc], ?_⟩
                simp only [List.length_append, FDeriv.treeSize]
                have := PForm.formSize_pos ψ
                exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add l1 l2) l3)
                  (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_add_right _ _)),
              Nat.lt_trans hlt1 (Nat.lt_trans hlt2 hlt3),
              by
                simp only [FDeriv.treeSize]
                have h12 : cb2.lines.length ≤ cb.lines.length + (d₁.treeSize + d₂.treeSize) :=
                  Nat.le_trans hup2 (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hup1 _)
                rw [← Nat.add_assoc]
                exact Nat.le_trans hup3 (Nat.add_le_add h12 (PForm.formSize_pos ψ)),
              fun j hj => (hold3 j (Nat.lt_trans (Nat.lt_trans hj hlt1) hlt2)).trans
                ((hold2 j (Nat.lt_trans hj hlt1)).trans (hold1 j hj)),
              hM3⟩

private def findExtHypIdx (base : Nat) :
    (defs : List PForm) → (φ : PForm) → φ ∈ pefExtHyps base defs →
    { p : Nat × PForm // ∃ hj : p.1 < defs.length, p.2 = defs[p.1]'hj ∧
      φ = (PForm.var (base + p.1)).iff p.2 }
  | [], _, h => False.elim (by cases h)
  | D :: rest, φ, h =>
      if heq : φ = (PForm.var base).iff D then
        ⟨(0, D), ⟨Nat.zero_lt_succ _, rfl, by rw [Nat.add_zero]; exact heq⟩⟩
      else
        have hrest : φ ∈ pefExtHyps (base + 1) rest := (List.mem_cons.mp h).resolve_left heq
        match findExtHypIdx (base + 1) rest φ hrest with
        | ⟨(j, Dj), hj⟩ =>
            ⟨(j + 1, Dj), by
              rcases hj with ⟨hjlt, hDj, hφ⟩
              refine ⟨Nat.succ_lt_succ hjlt, hDj, ?_⟩
              have hidx : base + 1 + j = base + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
              rw [← hidx]; exact hφ⟩

private theorem matchesConst_selfIff_to_ext {dag : CircuitDAG} {extGate : Nat → Nat}
    {base defsLen j g : Nat} {D : PForm} (hj : j < defsLen)
    (hMD : MatchesWith dag (extVarMap base defsLen extGate) (extGate j) D)
    (hMC : MatchesWith dag (fun _ => some (extGate j)) g ((PForm.var 0).iff (PForm.var 0))) :
    MatchesWith dag (extVarMap base defsLen extGate) g ((PForm.var (base + j)).iff D) := by
  have hMV : MatchesWith dag (extVarMap base defsLen extGate) (extGate j) (PForm.var (base + j)) := by
    dsimp only [MatchesWith, extVarMap]
    have hc : base ≤ base + j ∧ base + j < base + defsLen :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj base⟩
    simp only [hc, ↓reduceIte, Nat.add_sub_cancel_left]; rfl
  rcases hMC with ⟨gL, gB1, hg1, hML, hB1⟩
  rcases hML with ⟨gF, gNB, hg2, hMF, hNB⟩
  rcases hMF with ⟨gV1, gV2, hg3, hV1, hV2⟩
  rcases hNB with ⟨gB, gB2, hg4, hMB, hB2⟩
  rcases hMB with ⟨gV3, gV4, hg5, hV3, hV4⟩
  dsimp only [MatchesWith] at hV1 hV2 hV3 hV4
  rw [hV1, hV2] at hg3; rw [hV3, hV4] at hg5
  exact ⟨gL, gB1, hg1, ⟨gF, gNB, hg2, ⟨extGate j, extGate j, hg3, hMV, hMD⟩,
    ⟨gB, gB2, hg4, ⟨extGate j, extGate j, hg5, hMD, hMV⟩, hB2⟩⟩, hB1⟩

private def toPForm (φ : pformLang.Form) : PForm := φ

private def efToCFReplayStep (base : Nat) (defs : List PForm) (extGate : Nat → Nat)
    (prev : List PForm) (cb : CFBuilder) (idxMap : Nat → Nat)
    (hext : ∀ j < defs.length, extGate j < cb.da.dag.gates.length)
    (hDefsM : ∀ j (hj : j < defs.length),
      MatchesWith cb.da.dag (extVarMap base defs.length extGate) (extGate j) (defs[j]'hj))
    (hMap : ∀ t < prev.length, idxMap t < cb.lines.length ∧
      MatchesWith cb.da.dag (extVarMap base defs.length extGate) (cb.lines.getD (idxMap t) 0)
        (prev.getD t PForm.bot))
    (s : GenFregeStep pformLang)
    (hs : s.isValid (pefExtHyps base defs ++ []) stdPFormRules prev = true) :
    CFStepRes cb (extVarMap base defs.length extGate) (toPForm (s.formula stdPFormRules))
      (cfSmallSchemaMax * (toPForm (s.formula stdPFormRules)).formSize)
      (cfSmallSchemaMax * (toPForm (s.formula stdPFormRules)).formSize) := by
  have hok : VarMapOk cb.da.dag (extVarMap base defs.length extGate) := fun v g hv => by
    dsimp only [extVarMap] at hv
    split at hv
    · rename_i hc; cases hv; exact hext (v - base) (Nat.sub_lt_left_of_lt_add hc.1 hc.2)
    · cases hv
  have hFpos : 1 ≤ (toPForm (s.formula stdPFormRules)).formSize :=
    PForm.formSize_pos (toPForm (s.formula stdPFormRules))
  have hFmul : (toPForm (s.formula stdPFormRules)).formSize ≤
      cfSmallSchemaMax * (toPForm (s.formula stdPFormRules)).formSize :=
    Nat.le_mul_of_pos_left _ (by dsimp only [cfSmallSchemaMax]; omega)
  have h1mul : 1 ≤ cfSmallSchemaMax * (toPForm (s.formula stdPFormRules)).formSize :=
    Nat.le_trans hFpos hFmul
  cases s with
  | hyp φ =>
      have hm : (φ : PForm) ∈ pefExtHyps base defs := by
        dsimp only [GenFregeStep.isValid] at hs
        have h1 := of_decide_eq_true hs
        rcases List.mem_append.mp h1 with hL | hR
        · exact hL
        · cases hR
      match findExtHypIdx base defs φ hm with
      | ⟨(j, Dj), hjSpec⟩ =>
        have hjlt : j < defs.length := let ⟨h, _, _⟩ := hjSpec; h
        have hokC : VarMapOk cb.da.dag (fun _ => some (extGate j)) := fun _ _ hv => by
          cases hv; exact hext j hjlt
        match cfCompileFDeriv cb (fun _ => some (extGate j)) hokC cfSelfIffDeriv with
        | ⟨cb', hmG, hltL, hupL, holdL, hMC⟩ =>
          have hB : cfSelfIffDeriv.treeSize ≤
              cfSmallSchemaMax * (toPForm ((GenFregeStep.hyp φ).formula stdPFormRules)).formSize :=
            Nat.le_trans cfSelfIff_le (Nat.le_mul_of_pos_right _ hFpos)
          refine ⟨cb', ?_, hltL, Nat.le_trans hupL (Nat.add_le_add_left hB _), holdL, ?_⟩
          · rcases hmG with ⟨m, e, l⟩; exact ⟨m, e, Nat.le_trans l hB⟩
          · rcases hjSpec with ⟨hjlt', hDj, hφ⟩
            have hMD := let ⟨_, e, _⟩ := hmG; hDj ▸ (hDefsM j hjlt').append_right e
            change MatchesWith cb'.da.dag _ _ (φ : PForm)
            rw [hφ]; exact matchesConst_selfIff_to_ext hjlt' hMD hMC
  | rule idx prems σ =>
      dsimp only [GenFregeStep.isValid] at hs
      match idx with
      | 0 =>
          have h0lt : 0 < stdPFormRules.length := by decide
          have hFeq : toPForm ((GenFregeStep.rule 0 prems σ).formula stdPFormRules) =
              (σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 0)) := by
            dsimp only [toPForm, GenFregeStep.formula]; simp only [h0lt, ↓reduceDIte]; rfl
          match cfEmitAxK cb (extVarMap base defs.length extGate) hok (σ 0) (σ 1) with
          | ⟨cb', hmG, hltL, hupL, holdL, hM⟩ =>
            exact ⟨cb', let ⟨m, e, l⟩ := hmG; ⟨m, e, Nat.le_trans l (hFeq ▸ hFmul)⟩,
              hltL, Nat.le_trans hupL (Nat.add_le_add_left h1mul _), holdL, hFeq.symm ▸ hM⟩
      | 1 =>
          have h1lt : 1 < stdPFormRules.length := by decide
          have hFeq : toPForm ((GenFregeStep.rule 1 prems σ).formula stdPFormRules) =
              ((σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 2))).imp
                (((σ 0 : PForm).imp (σ 1)).imp ((σ 0 : PForm).imp (σ 2))) := by
            dsimp only [toPForm, GenFregeStep.formula]; simp only [h1lt, ↓reduceDIte]; rfl
          match cfEmitAxS cb (extVarMap base defs.length extGate) hok (σ 0) (σ 1) (σ 2) with
          | ⟨cb', hmG, hltL, hupL, holdL, hM⟩ =>
            exact ⟨cb', let ⟨m, e, l⟩ := hmG; ⟨m, e, Nat.le_trans l (hFeq ▸ hFmul)⟩,
              hltL, Nat.le_trans hupL (Nat.add_le_add_left h1mul _), holdL, hFeq.symm ▸ hM⟩
      | 2 =>
          have h2lt : 2 < stdPFormRules.length := by decide
          have hFeq : toPForm ((GenFregeStep.rule 2 prems σ).formula stdPFormRules) =
              (σ 0 : PForm).neg.neg.imp (σ 0) := by
            dsimp only [toPForm, GenFregeStep.formula]; simp only [h2lt, ↓reduceDIte]; rfl
          match cfEmitAxDN cb (extVarMap base defs.length extGate) hok (σ 0) with
          | ⟨cb', hmG, hltL, hupL, holdL, hM⟩ =>
            exact ⟨cb', let ⟨m, e, l⟩ := hmG; ⟨m, e, Nat.le_trans l (hFeq ▸ hFmul)⟩,
              hltL, Nat.le_trans hupL (Nat.add_le_add_left h1mul _), holdL, hFeq.symm ▸ hM⟩
      | 3 =>
          have h3lt : 3 < stdPFormRules.length := by decide
          simp only [h3lt, ↓reduceDIte] at hs
          match prems with
          | [p0, p1] =>
              simp only [stdPFormRules, List.getElem_cons_succ, List.getElem_cons_zero,
                List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
                pformLang, PForm.subst] at hs
              have hM0 := hMap p0 (of_decide_eq_true hs.2.1.1)
              have hM1 := hMap p1 (of_decide_eq_true hs.2.2.1)
              have hEq0 : prev.getD p0 PForm.bot = (σ 0 : PForm).imp (σ 1) :=
                of_decide_eq_true (p := prev.getD p0 PForm.bot = (σ 0 : PForm).imp (σ 1)) hs.2.1.2
              have hEq1 : prev.getD p1 PForm.bot = toPForm (σ 0) :=
                of_decide_eq_true (p := prev.getD p1 PForm.bot = toPForm (σ 0)) hs.2.2.2
              rw [hEq0] at hM0
              rw [hEq1] at hM1
              have hFeq : toPForm ((GenFregeStep.rule 3 [p0, p1] σ).formula stdPFormRules) =
                  (σ 1 : PForm) := by
                dsimp only [toPForm, GenFregeStep.formula]; simp only [h3lt, ↓reduceDIte]; rfl
              match cfEmitMP cb (extVarMap base defs.length extGate) (idxMap p0) (idxMap p1)
                  hM0.1 hM1.1 hM0.2 hM1.2 with
              | ⟨cb', hmG, hltL, hupL, holdL, hM⟩ =>
                exact ⟨cb', let ⟨m, e, l⟩ := hmG; ⟨m, e, Nat.le_trans l (Nat.zero_le _)⟩,
                  hltL, Nat.le_trans hupL (Nat.add_le_add_left h1mul _), holdL, hFeq.symm ▸ hM⟩
          | [] | [_] | _ :: _ :: _ :: _ =>
              simp only [stdPFormRules, List.getElem_cons_succ, List.getElem_cons_zero,
                List.length_cons, List.length_nil, Bool.and_eq_true, decide_eq_true_eq] at hs
              exact False.elim (by cases hs.1)
      | n + 4 =>
          have hnot : ¬ (n + 4 < stdPFormRules.length) := by
            simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
          simp only [hnot, ↓reduceDIte] at hs; cases hs

private def efToCFReplayLoop (base : Nat) (defs : List PForm) (extGate : Nat → Nat)
    (ss : List (GenFregeStep pformLang)) :
    (prev : List PForm) →
    genFregeStepsValid (pefExtHyps base defs ++ []) stdPFormRules prev ss = true →
    (cb : CFBuilder) → (idxMap : Nat → Nat) →
    (∀ j < defs.length, extGate j < cb.da.dag.gates.length) →
    (∀ j (hj : j < defs.length),
      MatchesWith cb.da.dag (extVarMap base defs.length extGate) (extGate j) (defs[j]'hj)) →
    (∀ t < prev.length, idxMap t < cb.lines.length ∧
      MatchesWith cb.da.dag (extVarMap base defs.length extGate) (cb.lines.getD (idxMap t) 0)
        (prev.getD t PForm.bot)) →
    { r : CFBuilder × (Nat → Nat) //
      (∃ more, r.1.da.dag.gates = cb.da.dag.gates ++ more ∧
        more.length ≤ cfSmallSchemaMax * (ss.map (fun s => PForm.formSize (s.formula stdPFormRules))).sum) ∧
      cb.lines.length ≤ r.1.lines.length ∧
      r.1.lines.length ≤ cb.lines.length +
        cfSmallSchemaMax * (ss.map (fun s => PForm.formSize (s.formula stdPFormRules))).sum ∧
      (∀ t < (genFregeRun stdPFormRules prev ss).length,
        r.2 t < r.1.lines.length ∧
        MatchesWith r.1.da.dag (extVarMap base defs.length extGate) (r.1.lines.getD (r.2 t) 0)
          ((genFregeRun stdPFormRules prev ss).getD t PForm.bot)) ∧
      ((ss = [] → r = (cb, idxMap)) ∧
       (ss ≠ [] → r.2 (prev.length + ss.length - 1) = r.1.lines.length - 1)) } :=
  match ss with
  | [] => fun _ _ cb idxMap _ _ hMap =>
      ⟨(cb, idxMap), ⟨[], (List.append_nil _).symm, Nat.zero_le 0⟩,
        Nat.le_refl _, Nat.le_add_right _ _, hMap, ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩⟩
  | s :: ss => fun prev hval cb idxMap hext hDefsM hMap =>
      let sf : PForm := s.formula stdPFormRules
      have hv0 : s.isValid (pefExtHyps base defs ++ []) stdPFormRules prev = true ∧
          genFregeStepsValid (pefExtHyps base defs ++ []) stdPFormRules
            (prev ++ [sf]) ss = true :=
        (Bool.and_eq_true _ _).mp hval
      match efToCFReplayStep base defs extGate prev cb idxMap hext hDefsM hMap s hv0.1 with
      | ⟨cb1, hm1, hlt1, hup1, hold1, hM1⟩ =>
        let idx1 := cb1.lines.length - 1
        have hi1 : idx1 < cb1.lines.length :=
          Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt1) Nat.one_pos
        let idxMap1 : Nat → Nat := fun t => if t = prev.length then idx1 else idxMap t
        have hext1 : ∀ j < defs.length, extGate j < cb1.da.dag.gates.length := fun j hj =>
          let ⟨_, e1, _⟩ := hm1; dag_len_mono e1 (hext j hj)
        have hDefsM1 : ∀ j (hj : j < defs.length),
            MatchesWith cb1.da.dag (extVarMap base defs.length extGate) (extGate j) (defs[j]'hj) :=
          fun j hj => let ⟨_, e1, _⟩ := hm1; (hDefsM j hj).append_right e1
        have hMap1 : ∀ t < (prev ++ [sf]).length,
            idxMap1 t < cb1.lines.length ∧
            MatchesWith cb1.da.dag (extVarMap base defs.length extGate) (cb1.lines.getD (idxMap1 t) 0)
              ((prev ++ [sf]).getD t PForm.bot) := fun t ht => by
          rw [List.length_append, List.length_singleton] at ht
          dsimp only [idxMap1]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
          · have hne : t ≠ prev.length := Nat.ne_of_lt hlt
            simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            have h0 := hMap t hlt
            refine ⟨Nat.lt_trans h0.1 hlt1, ?_⟩
            rw [← List.getD_eq_getElem?_getD, hold1 _ h0.1]
            let ⟨_, e1, _⟩ := hm1; exact h0.2.append_right e1
          · simp only [↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact ⟨hi1, hM1⟩
        match efToCFReplayLoop base defs extGate ss
            (prev ++ [sf]) hv0.2 cb1 idxMap1 hext1 hDefsM1 hMap1 with
        | ⟨(cb2, idxMap2), hm2, hle2, hup2, hMap2, hNil2, hLast2⟩ =>
          ⟨(cb2, idxMap2),
            by
              rcases hm1 with ⟨m1, e1, l1⟩; rcases hm2 with ⟨m2, e2, l2⟩
              dsimp only at e1 e2
              refine ⟨m1 ++ m2, by simp only [e2, e1, List.append_assoc], ?_⟩
              rw [List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
              exact Nat.add_le_add l1 l2,
            Nat.le_trans (Nat.le_of_lt hlt1) hle2,
            by
              rw [List.map_cons, List.sum_cons, Nat.mul_add, ← Nat.add_assoc]
              exact Nat.le_trans hup2 (Nat.add_le_add_right hup1 _),
            hMap2,
            ⟨fun h => False.elim (List.cons_ne_nil _ _ h),
             fun _ => by
               cases ss with
               | nil =>
                   have heq := hNil2 rfl
                   have hcb : cb2 = cb1 := congrArg Prod.fst heq
                   have him : idxMap2 = idxMap1 := congrArg Prod.snd heq
                   subst hcb; subst him
                   simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
                     idxMap1, ↓reduceIte]; rfl
               | cons s' ss' =>
                   have hidx : prev.length + (s :: s' :: ss').length - 1 =
                       (prev ++ [sf]).length + (s' :: ss').length - 1 := by
                     clear hm1 hm2
                     rw [List.length_append, List.length_singleton, List.length_cons,
                       List.length_cons]
                     omega
                   rw [hidx]; exact hLast2 (List.cons_ne_nil _ _)⟩⟩
termination_by structural ss

/-- Constant linear factor for translating `PEFDeriv [] goal` into `CFDeriv goal`. -/
def efToCFConst : Nat :=
  2 * cfSmallSchemaMax + 2

private theorem listFormSize_genFregeRun (ss : List (GenFregeStep pformLang)) :
    ∀ (prev : List PForm), PForm.listFormSize (genFregeRun stdPFormRules prev ss) =
      PForm.listFormSize prev + (ss.map (fun s => PForm.formSize (s.formula stdPFormRules))).sum := by
  induction ss with
  | nil => intro prev; simp only [genFregeRun, List.map_nil, List.sum_nil, Nat.add_zero]
  | cons s ss ih =>
      intro prev
      let sf : PForm := s.formula stdPFormRules
      change PForm.listFormSize (genFregeRun stdPFormRules (prev ++ [sf]) ss) = _
      rw [ih (prev ++ [sf]), List.map_cons, List.sum_cons]
      simp only [PForm.listFormSize, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Nat.add_assoc]; rfl

private theorem listFormSize_defs_le_pefExtHyps (base : Nat) (defs : List PForm) :
    PForm.listFormSize defs ≤ PForm.listFormSize (pefExtHyps base defs) := by
  induction defs generalizing base with
  | nil => exact Nat.le_refl 0
  | cons D rest ih =>
      simp only [pefExtHyps, PForm.listFormSize, List.map_cons, List.sum_cons,
        PForm.iff, PForm.and, PForm.neg, PForm.formSize]
      have hrec := ih (base + 1)
      dsimp only [PForm.listFormSize] at hrec; omega

private def efToCFWithBound {goal : PForm} (π : PEFDeriv [] goal) :
    { π' : CFDeriv goal // π'.proofSize ≤ efToCFConst * (π.proofSize + 1) } := by
  let da0 : DAGAlloc := ⟨⟨[], fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩, List.nodup_nil⟩
  have hval0 : pefExtValid (π.base + 0) π.defs := by rw [Nat.add_zero]; exact π.extValid
  match allocExtDefsDAGAux π.base 0 π.defs hval0 da0 (fun _ => 0)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) with
  | ⟨(daE, extGate), hmE, _, hltE, hDefsE⟩ =>
    dsimp only at hmE hltE hDefsE
    let cb0 : CFBuilder := ⟨daE, [], [], rfl, rfl⟩
    have hext0 : ∀ j < π.defs.length, extGate j < cb0.da.dag.gates.length := fun j hj =>
      hltE j (by rw [Nat.zero_add]; exact hj)
    have hDefsM0 : ∀ j (hj : j < π.defs.length),
        MatchesWith cb0.da.dag (extVarMap π.base π.defs.length extGate)
          (extGate j) (π.defs[j]'hj) := fun j hj => by
      have h := hDefsE j hj; simp only [Nat.zero_add] at h; exact h
    match efToCFReplayLoop π.base π.defs extGate π.proof.steps [] π.proof.valid
        cb0 (fun _ => 0) hext0 hDefsM0 (fun _ h => False.elim (Nat.not_lt_zero _ h)) with
    | ⟨(cbF, idxF), hmF, _, hupF, hMapF, _, hLastF⟩ =>
      dsimp only at hmF hupF hMapF hLastF
      have hsPos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
      have hLastLt : π.proof.steps.length - 1 < (genFregeRun stdPFormRules [] π.proof.steps).length := by
        rw [genFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hsPos Nat.one_pos
      have hLastM := hMapF (π.proof.steps.length - 1) hLastLt
      have hLastEq := hLastF π.proof.nonempty
      simp only [List.length_nil, Nat.zero_add] at hLastEq
      have hGoalM : MatchesWith cbF.da.dag (extVarMap π.base π.defs.length extGate)
          (cbF.lines.getD (cbF.lines.length - 1) 0) goal := by
        rw [← hLastEq]
        exact Eq.mp (congrArg
          (MatchesWith cbF.da.dag (extVarMap π.base π.defs.length extGate)
            (cbF.lines.getD (idxF (π.proof.steps.length - 1)) 0))
          π.proof.last_eq) hLastM.2
      have hNe : cbF.steps ≠ [] := fun h => by
        have hlt := hLastM.1; rw [cbF.lines_length, h] at hlt; exact Nat.not_lt_zero _ hlt
      let π' : CFDeriv goal :=
        { dag := cbF.da.dag
          outGate := cbF.lines.getD (cbF.lines.length - 1) 0
          outRep := hGoalM.toRepresents π.goal_lt
          steps := cbF.steps
          valid := cbF.valid
          nonempty := hNe
          last_eq := by rw [← cbF.lines_eq, cbF.lines_length] }
      refine ⟨π', ?_⟩
      have hSumEq : (π.proof.steps.map (fun s => PForm.formSize (s.formula stdPFormRules))).sum =
          π.proof.proofSize := by
        have h := listFormSize_genFregeRun π.proof.steps []
        simp only [PForm.listFormSize, List.map_nil, List.sum_nil, Nat.zero_add] at h
        dsimp only [GenFregeDeriv.proofSize, langListFormSize, pformLang]
        exact h.symm
      have hGates : cbF.da.dag.gates.length ≤
          PForm.listFormSize π.defs + cfSmallSchemaMax * π.proof.proofSize := by
        rcases hmE with ⟨m0, e0, l0⟩
        rcases hmF with ⟨m1, e1, l1⟩
        rw [e1, List.length_append]
        change daE.dag.gates.length + m1.length ≤ _
        rw [e0, List.length_append, List.length_nil, Nat.zero_add, ← hSumEq]
        exact Nat.add_le_add l0 l1
      have hSteps : cbF.steps.length ≤ cfSmallSchemaMax * π.proof.proofSize := by
        rw [← cbF.lines_length, ← hSumEq]
        simp only [cb0, List.length_nil, Nat.zero_add] at hupF
        exact hupF
      have hDefsLe : PForm.listFormSize π.defs ≤ π.proofSize :=
        Nat.le_trans (listFormSize_defs_le_pefExtHyps π.base π.defs) (Nat.le_add_right _ _)
      have hPrfLe : π.proof.proofSize ≤ π.proofSize := Nat.le_add_left _ _
      have hTot : cbF.da.dag.gates.length + cbF.steps.length ≤
          π.proofSize + cfSmallSchemaMax * π.proofSize + cfSmallSchemaMax * π.proofSize :=
        Nat.add_le_add (Nat.le_trans hGates (Nat.add_le_add hDefsLe (Nat.mul_le_mul_left _ hPrfLe)))
          (Nat.le_trans hSteps (Nat.mul_le_mul_left _ hPrfLe))
      have hArith : π.proofSize + cfSmallSchemaMax * π.proofSize + cfSmallSchemaMax * π.proofSize ≤
          efToCFConst * (π.proofSize + 1) := by
        have h1 : (1 + cfSmallSchemaMax + cfSmallSchemaMax) * π.proofSize ≤
            efToCFConst * (π.proofSize + 1) :=
          Nat.mul_le_mul (by clear hmE hmF; dsimp only [efToCFConst, cfSmallSchemaMax]; omega)
            (Nat.le_succ _)
        simp only [Nat.add_mul, Nat.one_mul] at h1; exact h1
      exact Nat.le_trans hTot hArith

/-- **Krajíček (`arXiv:2606.13367v2`) `EF ≤_p CF` Translation:**
explicitly compiles any closed Extended Frege derivation `π : PEFDeriv [] goal` into a closed
Circuit Frege derivation `CFDeriv goal` via hash-consed DAG compilation. -/
def efToCF {goal : PForm} (π : PEFDeriv [] goal) : CFDeriv goal :=
  (efToCFWithBound π).1

/-- **Krajíček (`arXiv:2606.13367v2`, `CF` `p`-Simulates `EF`, `[propext, Quot.sound]`):**
every closed Extended Frege proof `π` translates to a Circuit Frege proof of the exact same
formula with explicit linear size bound `(efToCF π).proofSize ≤ efToCFConst * (π.proofSize + 1)`. -/
theorem cf_p_simulates_ef {goal : PForm} (π : PEFDeriv [] goal) :
    (efToCF π).proofSize ≤ efToCFConst * (π.proofSize + 1) :=
  (efToCFWithBound π).2

/-! ### Direction B: `EF` `p`-Simulates `CF` (`cfToEF`, Quadratic Size via Wire Replay) -/

/-- Maximum base input variable index `+ 1` appearing in `dag` (at least `1`). -/
def dagMaxInput (dag : CircuitDAG) : Nat :=
  max (dag.gates.foldr (fun g acc => match g with | .input v => max (v + 1) acc | _ => acc) 0) 1

private theorem dagMaxInput_lt (dag : CircuitDAG) {i v : Nat}
    (hg : dag.gates[i]? = some (.input v)) : v + 1 ≤ dagMaxInput dag := by
  have hmem : CircuitGate.input v ∈ dag.gates := List.mem_of_getElem? hg
  have hle : ∀ gs : List CircuitGate, CircuitGate.input v ∈ gs →
      v + 1 ≤ gs.foldr (fun g acc => match g with | .input w => max (w + 1) acc | _ => acc) 0 := by
    intro gs hm
    induction gs with
    | nil => cases hm
    | cons g rest ih =>
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact Nat.le_max_left _ _
        · dsimp only [List.foldr]
          cases g with
          | input _ => exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)
          | constFalse => exact ih hrest
          | imp _ _ => exact ih hrest
  exact Nat.le_trans (hle dag.gates hmem) (Nat.le_max_left _ _)

private def gateToDef (base : Nat) : CircuitGate → PForm
  | .input v => PForm.var v
  | .constFalse => PForm.bot
  | .imp l r => (PForm.var (base + l)).imp (PForm.var (base + r))

private theorem gateToDef_formSize_le (base : Nat) (g : CircuitGate) :
    (gateToDef base g).formSize ≤ 3 := by
  cases g <;> (simp only [gateToDef, PForm.formSize]; decide)

private theorem pefExtValid_of_dag (dag : CircuitDAG) (base : Nat) (hb : dagMaxInput dag ≤ base) :
    pefExtValid base (dag.gates.map (gateToDef base)) := by
  have haux : ∀ (off : Nat) (gs : List CircuitGate),
      (∀ idx (hidx : idx < gs.length),
        match gs[idx]'hidx with
        | .input v => v + 1 ≤ base
        | .constFalse => True
        | .imp l r => l < off + idx ∧ r < off + idx) →
      pefExtValid (base + off) (gs.map (gateToDef base)) := by
    intro off gs
    induction gs generalizing off with
    | nil => intro _; trivial
    | cons g rest ih =>
        intro hvalid
        have h0 := hvalid 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        refine ⟨?_, ?_⟩
        · cases g with
          | input v => simp only [gateToDef, PForm.maxVarSucc]; exact Nat.le_trans h0 (Nat.le_add_right _ _)
          | constFalse => exact Nat.zero_le _
          | imp l r =>
              simp only [gateToDef, PForm.maxVarSucc, Nat.max_le]
              exact ⟨Nat.add_lt_add_left h0.1 base, Nat.add_lt_add_left h0.2 base⟩
        · have hrec := ih (off + 1) (fun idx hidx => by
            have h1 := hvalid (idx + 1) (Nat.succ_lt_succ hidx)
            simp only [List.getElem_cons_succ] at h1
            have heq : off + (idx + 1) = (off + 1) + idx := by rw [Nat.add_assoc, Nat.add_comm 1 idx]
            cases hg : rest[idx]'hidx with
            | input v => rw [hg] at h1; exact h1
            | constFalse => trivial
            | imp l r => rw [hg] at h1; rw [← heq]; exact h1)
          rw [Nat.add_assoc]; exact hrec
  have h0 := haux 0 dag.gates (fun idx hidx => by
    have hv := dag.valid idx hidx
    cases hg : dag.gates[idx]'hidx with
    | input v =>
        have hget : dag.gates[idx]? = some (.input v) := by rw [List.getElem?_eq_getElem hidx, hg]
        exact Nat.le_trans (dagMaxInput_lt dag hget) hb
    | constFalse => trivial
    | imp l r => rw [hg] at hv; rw [Nat.zero_add]; exact hv)
  rw [Nat.add_zero] at h0; exact h0

private theorem dag_gate_def_spec (dag : CircuitDAG) (base : Nat) {idx : Nat} {g : CircuitGate}
    (hg : dag.gates[idx]? = some g) :
    let defs := dag.gates.map (gateToDef base)
    ∃ j, ∃ hj : j < defs.length, base + idx = base + j ∧ defs[j]'hj = gateToDef base g := by
  have hi := List.getElem?_eq_some_iff.mp hg
  exact ⟨idx, by rw [List.length_map]; exact hi.1, rfl, by rw [List.getElem_map, hi.2]⟩

private theorem cf_le_add2 {a b c x y z : Nat}
    (h1 : b ≤ a + x) (h2 : c ≤ b + y) (hxy : x + y ≤ z) : c ≤ a + z :=
  Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right h1 y)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hxy a))

private theorem cf_le_add3 {a b c d x y z w : Nat}
    (h1 : b ≤ a + x) (h2 : c ≤ b + y) (h3 : d ≤ c + z) (h : x + y + z ≤ w) : d ≤ a + w :=
  cf_le_add2 (cf_le_add2 h1 h2 (Nat.le_refl _)) h3 h

private theorem cf_le_add4 {a b c d e x y z u w : Nat}
    (h1 : b ≤ a + x) (h2 : c ≤ b + y) (h3 : d ≤ c + z) (h4 : e ≤ d + u)
    (h : x + y + z + u ≤ w) : e ≤ a + w :=
  cf_le_add2 (cf_le_add3 h1 h2 h3 (Nat.le_refl _)) h4 h

private theorem cf_le_add5 {a b c d e f x y z u v w : Nat}
    (h1 : b ≤ a + x) (h2 : c ≤ b + y) (h3 : d ≤ c + z) (h4 : e ≤ d + u) (h5 : f ≤ e + v)
    (h : x + y + z + u + v ≤ w) : f ≤ a + w :=
  cf_le_add2 (cf_le_add4 h1 h2 h3 h4 (Nat.le_refl _)) h5 h

private theorem cf_unroll_var_arith :
    ((PForm.var 0).iff (PForm.var 0)).formSize +
      (cfSmallSchemaMax * 1 + ((PForm.var 0).iff (PForm.var 0)).formSize) ≤
      wireNodeConst * 1 * 1 := by
  dsimp only [wireNodeConst, wireSchemaMaxSize, cfSmallSchemaMax, PForm.iff, PForm.and, PForm.neg,
    PForm.formSize]; omega

private theorem cf_wireStepLe : wireStepConst ≤ wireNodeConst := by
  dsimp only [wireStepConst, wireNodeConst, wireSchemaMaxSize]; omega

private theorem cf_axK_arith :
    5 + wireSchemaMaxSize + wireSchemaMaxSize + wireStepConst * 1 + wireStepConst * 3 +
      (2 * wireSchemaMaxSize + 1) * 5 ≤ wireAxConst := by
  dsimp only [wireAxConst, wireNodeConst, wireStepConst, wireSchemaMaxSize]; omega

private theorem cf_axS_refls_arith :
    wireSchemaMaxSize + wireSchemaMaxSize + wireSchemaMaxSize ≤ 3 * wireSchemaMaxSize := by
  dsimp only [wireSchemaMaxSize]; omega

private theorem cf_axS_rhs_arith :
    wireStepConst * 1 + wireStepConst * 1 + wireStepConst * 3 ≤ 5 * wireStepConst := by
  dsimp only [wireStepConst, wireSchemaMaxSize]; omega

private theorem cf_axS_arith :
    13 + 3 * wireSchemaMaxSize + wireStepConst * 1 + wireStepConst * 3 + 5 * wireStepConst +
      wireStepConst * 7 + (2 * wireSchemaMaxSize + 1) * 13 ≤ wireAxConst := by
  dsimp only [wireAxConst, wireNodeConst, wireStepConst, wireSchemaMaxSize]; omega

private theorem cf_axDN_arith :
    7 + wireSchemaMaxSize + wireNodeConst + wireStepConst * 1 + wireStepConst * 3 +
      wireStepConst * 5 + (2 * wireSchemaMaxSize + 1) * 7 ≤ wireAxConst := by
  dsimp only [wireAxConst, wireNodeConst, wireStepConst, wireSchemaMaxSize]; omega

private theorem cf_mp_arith :
    15 + (2 * wireSchemaMaxSize + 1) * 3 + 1 ≤ wireAxConst := by
  dsimp only [wireAxConst, wireNodeConst, wireSchemaMaxSize]; omega

private def unrollDAGRep (dag : CircuitDAG) (base : Nat) (φ : PForm) :
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base)))) →
    (g : Nat) → dag.Represents g φ →
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b
      (φ.iff (PForm.var (base + g))) (wireNodeConst * φ.formSize * φ.formSize) :=
  match φ with
  | .var v => fun b g hrep => by
      have hm : (PForm.var (base + g)).iff (PForm.var v) ∈
          pefExtHyps base (dag.gates.map (gateToDef base)) := by
        rcases dag_gate_def_spec dag base hrep with ⟨j, hj, hEq, hdef⟩
        dsimp only [gateToDef] at hdef
        rw [hEq, ← hdef]; exact mem_pefExtHyps_getElem base _ j hj
      let rH := wirePushHyp b ((PForm.var (base + g)).iff (PForm.var v)) hm
      let σ : Nat → PForm := fun k => if k = 0 then PForm.var (base + g) else PForm.var v
      have hσ : ∀ k, (σ k).formSize ≤ 1 := fun k => by dsimp only [σ]; split <;> exact Nat.le_refl 1
      let rS := cfPushSmall1 rH.1 cfIffSymmDeriv σ (Nat.le_refl 1) hσ cfIffSymm_le
        (rH.1.steps.length - 1) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rH.2.1) Nat.one_pos)
        rH.2.2.2.1
      refine ⟨(rS.1, rS.1.steps.length - 1), Nat.le_of_lt (Nat.lt_trans rH.2.1 rS.2.1),
        fun k hk => (rS.2.2.1 k (Nat.lt_trans hk rH.2.1)).trans (rH.2.2.1 k hk),
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rS.2.1) Nat.one_pos, rS.2.2.2.1, ?_⟩
      exact cf_le_add2 rH.2.2.2.2 rS.2.2.2.2 (by
        simp only [σ, PForm.subst, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
        exact cf_unroll_var_arith)
  | .bot => fun b g hrep => by
      have rB := wireBotToVarIff b (base + g) (dag_gate_def_spec dag base hrep)
      exact ⟨rB.1, rB.2.1, rB.2.2.1, rB.2.2.2.1, rB.2.2.2.2.1,
        Nat.le_trans rB.2.2.2.2.2
          (Nat.add_le_add_left (by simp only [PForm.formSize, Nat.mul_one]; exact Nat.le_refl _) _)⟩
  | .imp α β => fun b g hrep => by
      match hg : dag.gates[g]? with
      | some (.imp l r) =>
          have hLR : dag.Represents l α ∧ dag.Represents r β := by
            rcases hrep with ⟨l', r', hg', hl', hr'⟩
            rw [hg] at hg'; cases hg'; exact ⟨hl', hr'⟩
          match unrollDAGRep dag base α b l hLR.1 with
          | ⟨(bL, iL), hleL, holdL, hiL, hgL, hszL⟩ =>
            match unrollDAGRep dag base β bL r hLR.2 with
            | ⟨(bR, iR), hleR, holdR, hiR, hgR, hszR⟩ =>
              dsimp only at hleL holdL hiL hgL hszL hleR holdR hiR hgR hszR
              have hiL' : iL < bR.steps.length := Nat.lt_of_lt_of_le hiL hleR
              have hgL' : bR.lines.getD iL pformLang.botForm = α.iff (PForm.var (base + l)) :=
                (holdR iL hiL).trans hgL
              have hMpos : 1 ≤ (α.imp β).formSize := PForm.formSize_pos _
              have hαle : α.formSize ≤ (α.imp β).formSize := by simp only [PForm.formSize]; omega
              have hβle : β.formSize ≤ (α.imp β).formSize := by simp only [PForm.formSize]; omega
              match wireStepImpLift bR α β (base + g) (base + l) (base + r)
                  hMpos hαle hβle (dag_gate_def_spec dag base hg) iL iR hiL' hiR hgL' hgR with
              | ⟨(bF, iF), hleF, holdF, hiF, hgF, hszF⟩ =>
                dsimp only at hleF holdF hiF hgF hszF
                refine ⟨(bF, iF), Nat.le_trans hleL (Nat.le_trans hleR hleF),
                  fun k hk => ?_, hiF, hgF, ?_⟩
                · have hk1 : k < bL.steps.length := Nat.lt_of_lt_of_le hk hleL
                  have hk2 : k < bR.steps.length := Nat.lt_of_lt_of_le hk1 hleR
                  exact (holdF k hk2).trans ((holdR k hk1).trans (holdL k hk))
                · have hBound : wireNodeConst * α.formSize * α.formSize +
                      wireNodeConst * β.formSize * β.formSize + wireStepConst * (α.imp β).formSize ≤
                      wireNodeConst * (α.imp β).formSize * (α.imp β).formSize := by
                    have hStepLe : wireStepConst ≤ wireNodeConst := cf_wireStepLe
                    have hA := PForm.formSize_pos α; have hB := PForm.formSize_pos β
                    have hSq : α.formSize * α.formSize + β.formSize * β.formSize + (α.imp β).formSize ≤
                        (α.imp β).formSize * (α.imp β).formSize := by
                      have h1 : α.formSize * α.formSize + β.formSize * β.formSize ≤
                          (α.formSize + β.formSize) * (α.formSize + β.formSize) := by
                        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                      have h2 : (α.imp β).formSize * (α.imp β).formSize =
                          (1 + (α.formSize + β.formSize)) * (1 + (α.formSize + β.formSize)) := by
                        simp only [PForm.formSize, Nat.add_assoc]
                      simp only [h2, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, PForm.formSize]
                      omega
                    have hMul := Nat.mul_le_mul_left wireNodeConst hSq
                    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at hMul
                    have hS := Nat.mul_le_mul_right (α.imp β).formSize hStepLe
                    omega
                  exact cf_le_add3 hszL hszR hszF hBound
      | some (.input _) | some .constFalse | none =>
          exact False.elim (by rcases hrep with ⟨_, _, hg', _, _⟩; rw [hg] at hg'; cases hg')
termination_by structural φ

private def cfReplayAxK (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (a gB ba k : Nat)
    (hba : dag.gates[ba]? = some (.imp gB a)) (hk : dag.gates[k]? = some (.imp a ba)) :
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b (PForm.var (base + k)) wireAxConst := by
  let rAx := wirePushAxK b (PForm.var (base + a)) (PForm.var (base + gB))
  let rRa := wirePushIffRefl rAx.1 (base + a)
  let rRb := wirePushIffRefl rRa.1.1 (base + gB)
  have mRa1 := widx_mono_old rRb rRa.2.2.2.1
  let rIn := wireStepImpLift rRb.1.1 (PForm.var (base + gB)) (PForm.var (base + a))
    (base + ba) (base + gB) (base + a) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    (dag_gate_def_spec dag base hba) rRb.1.2 rRa.1.2 rRb.2.2.2.1 mRa1.1
    rRb.2.2.2.2.1 (mRa1.2.trans rRa.2.2.2.2.1)
  have mRa2 := widx_mono_old rIn mRa1.1
  let rOut := wireStepImpLift rIn.1.1 (PForm.var (base + a))
    ((PForm.var (base + gB)).imp (PForm.var (base + a)))
    (base + k) (base + a) (base + ba) (by decide : 1 ≤ 3) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) (dag_gate_def_spec dag base hk)
    rRa.1.2 rIn.1.2 mRa2.1 rIn.2.2.2.1 (mRa2.2.trans (mRa1.2.trans rRa.2.2.2.2.1)) rIn.2.2.2.2.1
  have mAx0 : rAx.1.steps.length - 1 < rAx.1.steps.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rAx.2.1) Nat.one_pos
  have mAx1 := widx_mono_old rRa mAx0; have mAx2 := widx_mono_old rRb mAx1.1
  have mAx3 := widx_mono_old rIn mAx2.1; have mAx4 := widx_mono_old rOut mAx3.1
  have hgAx := mAx4.2.trans (mAx3.2.trans (mAx2.2.trans (mAx1.2.trans rAx.2.2.2.1)))
  let rFin := wireApplyIffMP rOut.1.1
    ((PForm.var (base + a)).imp ((PForm.var (base + gB)).imp (PForm.var (base + a))))
    (PForm.var (base + k)) (by decide : 1 ≤ 5) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) rOut.1.2 (rAx.1.steps.length - 1)
    rOut.2.2.2.1 mAx4.1 rOut.2.2.2.2.1 hgAx
  refine ⟨rFin.1, Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans rRa.2.1
    (Nat.le_trans rRb.2.1 (Nat.le_trans rIn.2.1 (Nat.le_trans rOut.2.1 rFin.2.1)))),
    fun j hj => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
  · have j0 := wireRes_mono_old rAx hj; have j1 := widx_mono_old rRa j0.1
    have j2 := widx_mono_old rRb j1.1; have j3 := widx_mono_old rIn j2.1
    have j4 := widx_mono_old rOut j3.1; have j5 := widx_mono_old rFin j4.1
    exact j5.2.trans (j4.2.trans (j3.2.trans (j2.2.trans (j1.2.trans j0.2))))
  · have hAxS : rAx.1.linesSize ≤ b.linesSize + 5 := rAx.2.2.2.2
    have hc1 := cf_le_add5 hAxS rRa.2.2.2.2.2 rRb.2.2.2.2.2 rIn.2.2.2.2.2 rOut.2.2.2.2.2 (Nat.le_refl _)
    exact cf_le_add2 hc1 rFin.2.2.2.2.2 cf_axK_arith

private def cfReplayAxS_refls (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (a gB c : Nat) :
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))) ×
        Nat × Nat × Nat //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < b.steps.length, r.1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      r.2.1 < r.1.steps.length ∧ r.2.2.1 < r.1.steps.length ∧ r.2.2.2 < r.1.steps.length ∧
      r.1.lines.getD r.2.1 pformLang.botForm = (PForm.var (base + a)).iff (PForm.var (base + a)) ∧
      r.1.lines.getD r.2.2.1 pformLang.botForm = (PForm.var (base + gB)).iff (PForm.var (base + gB)) ∧
      r.1.lines.getD r.2.2.2 pformLang.botForm = (PForm.var (base + c)).iff (PForm.var (base + c)) ∧
      r.1.linesSize ≤ b.linesSize + 3 * wireSchemaMaxSize } := by
  let rA := wirePushIffRefl b (base + a)
  let rB := wirePushIffRefl rA.1.1 (base + gB)
  let rC := wirePushIffRefl rB.1.1 (base + c)
  have mA1 := widx_mono_old rB rA.2.2.2.1; have mA2 := widx_mono_old rC mA1.1
  have mB1 := widx_mono_old rC rB.2.2.2.1
  refine ⟨(rC.1.1, rA.1.2, rB.1.2, rC.1.2), Nat.le_trans rA.2.1 (Nat.le_trans rB.2.1 rC.2.1),
    fun k hk => by
      have k1 := widx_mono_old rA hk; have k2 := widx_mono_old rB k1.1; have k3 := widx_mono_old rC k2.1
      exact k3.2.trans (k2.2.trans k1.2),
    mA2.1, mB1.1, rC.2.2.2.1, mA2.2.trans (mA1.2.trans rA.2.2.2.2.1),
    mB1.2.trans rB.2.2.2.2.1, rC.2.2.2.2.1,
    cf_le_add3 rA.2.2.2.2.2 rB.2.2.2.2.2 rC.2.2.2.2.2 cf_axS_refls_arith⟩

private def cfReplayAxS_rhs (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (a gB c ab ac abac : Nat)
    (hab : dag.gates[ab]? = some (.imp a gB)) (hac : dag.gates[ac]? = some (.imp a c))
    (habac : dag.gates[abac]? = some (.imp ab ac))
    (iA iB iC : Nat) (hiA : iA < b.steps.length) (hiB : iB < b.steps.length) (hiC : iC < b.steps.length)
    (hgA : b.lines.getD iA pformLang.botForm = (PForm.var (base + a)).iff (PForm.var (base + a)))
    (hgB : b.lines.getD iB pformLang.botForm = (PForm.var (base + gB)).iff (PForm.var (base + gB)))
    (hgC : b.lines.getD iC pformLang.botForm = (PForm.var (base + c)).iff (PForm.var (base + c))) :
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b
      ((((PForm.var (base + a)).imp (PForm.var (base + gB))).imp
        ((PForm.var (base + a)).imp (PForm.var (base + c)))).iff (PForm.var (base + abac)))
      (5 * wireStepConst) := by
  let rAB := wireStepImpLift b (PForm.var (base + a)) (PForm.var (base + gB))
    (base + ab) (base + a) (base + gB) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    (dag_gate_def_spec dag base hab) iA iB hiA hiB hgA hgB
  have mA := widx_mono_old rAB hiA; have mC := widx_mono_old rAB hiC
  let rAC := wireStepImpLift rAB.1.1 (PForm.var (base + a)) (PForm.var (base + c))
    (base + ac) (base + a) (base + c) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    (dag_gate_def_spec dag base hac) iA iC mA.1 mC.1 (mA.2.trans hgA) (mC.2.trans hgC)
  have mAB := widx_mono_old rAC rAB.2.2.2.1
  let rOut := wireStepImpLift rAC.1.1
    ((PForm.var (base + a)).imp (PForm.var (base + gB)))
    ((PForm.var (base + a)).imp (PForm.var (base + c)))
    (base + abac) (base + ab) (base + ac) (by decide : 1 ≤ 3)
    (by simp only [PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (dag_gate_def_spec dag base habac) rAB.1.2 rAC.1.2 mAB.1 rAC.2.2.2.1
    (mAB.2.trans rAB.2.2.2.2.1) rAC.2.2.2.2.1
  refine ⟨rOut.1, Nat.le_trans rAB.2.1 (Nat.le_trans rAC.2.1 rOut.2.1), fun k hk => ?_,
    rOut.2.2.2.1, rOut.2.2.2.2.1, cf_le_add3 rAB.2.2.2.2.2 rAC.2.2.2.2.2 rOut.2.2.2.2.2 cf_axS_rhs_arith⟩
  have k1 := widx_mono_old rAB hk; have k2 := widx_mono_old rAC k1.1; have k3 := widx_mono_old rOut k2.1
  exact k3.2.trans (k2.2.trans k1.2)

private def cfReplayAxS (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (a gB c bc abc ab ac abac s : Nat)
    (hbc : dag.gates[bc]? = some (.imp gB c)) (habc : dag.gates[abc]? = some (.imp a bc))
    (hab : dag.gates[ab]? = some (.imp a gB)) (hac : dag.gates[ac]? = some (.imp a c))
    (habac : dag.gates[abac]? = some (.imp ab ac)) (hs : dag.gates[s]? = some (.imp abc abac)) :
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b (PForm.var (base + s)) wireAxConst := by
  let rAx := wirePushAxS b (PForm.var (base + a)) (PForm.var (base + gB)) (PForm.var (base + c))
  let rRef := cfReplayAxS_refls dag base rAx.1 a gB c
  let rBC := wireStepImpLift rRef.1.1 (PForm.var (base + gB)) (PForm.var (base + c))
    (base + bc) (base + gB) (base + c) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    (dag_gate_def_spec dag base hbc) rRef.1.2.2.1 rRef.1.2.2.2
    rRef.2.2.2.2.1 rRef.2.2.2.2.2.1 rRef.2.2.2.2.2.2.2.1 rRef.2.2.2.2.2.2.2.2.1
  have mA1 := widx_mono_old rBC rRef.2.2.2.1
  let rABC := wireStepImpLift rBC.1.1 (PForm.var (base + a))
    ((PForm.var (base + gB)).imp (PForm.var (base + c)))
    (base + abc) (base + a) (base + bc) (by decide : 1 ≤ 3)
    (by simp only [PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (dag_gate_def_spec dag base habc) rRef.1.2.1 rBC.1.2 mA1.1 rBC.2.2.2.1
    (mA1.2.trans rRef.2.2.2.2.2.2.1) rBC.2.2.2.2.1
  have mA2 := widx_mono_old rABC mA1.1
  have mB1 := widx_mono_old rBC rRef.2.2.2.2.1; have mB2 := widx_mono_old rABC mB1.1
  have mC1 := widx_mono_old rBC rRef.2.2.2.2.2.1; have mC2 := widx_mono_old rABC mC1.1
  let rR := cfReplayAxS_rhs dag base rABC.1.1 a gB c ab ac abac hab hac habac
    rRef.1.2.1 rRef.1.2.2.1 rRef.1.2.2.2 mA2.1 mB2.1 mC2.1
    (mA2.2.trans (mA1.2.trans rRef.2.2.2.2.2.2.1))
    (mB2.2.trans (mB1.2.trans rRef.2.2.2.2.2.2.2.1))
    (mC2.2.trans (mC1.2.trans rRef.2.2.2.2.2.2.2.2.1))
  have mL := widx_mono_old rR rABC.2.2.2.1
  let rOut := wireStepImpLift rR.1.1
    ((PForm.var (base + a)).imp ((PForm.var (base + gB)).imp (PForm.var (base + c))))
    (((PForm.var (base + a)).imp (PForm.var (base + gB))).imp
      ((PForm.var (base + a)).imp (PForm.var (base + c))))
    (base + s) (base + abc) (base + abac) (by decide : 1 ≤ 7)
    (by simp only [PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (dag_gate_def_spec dag base hs) rABC.1.2 rR.1.2 mL.1 rR.2.2.2.1
    (mL.2.trans rABC.2.2.2.2.1) rR.2.2.2.2.1
  have hAx0 : rAx.1.steps.length - 1 < rAx.1.steps.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rAx.2.1) Nat.one_pos
  have hAx1 : rAx.1.steps.length - 1 < rRef.1.1.steps.length := Nat.lt_of_lt_of_le hAx0 rRef.2.1
  have mAx2 := widx_mono_old rBC hAx1; have mAx3 := widx_mono_old rABC mAx2.1
  have mAx4 := widx_mono_old rR mAx3.1; have mAx5 := widx_mono_old rOut mAx4.1
  have hgAx := mAx5.2.trans (mAx4.2.trans (mAx3.2.trans (mAx2.2.trans
    ((rRef.2.2.1 _ hAx0).trans rAx.2.2.2.1))))
  let rFin := wireApplyIffMP rOut.1.1
    (((PForm.var (base + a)).imp ((PForm.var (base + gB)).imp (PForm.var (base + c)))).imp
      (((PForm.var (base + a)).imp (PForm.var (base + gB))).imp
        ((PForm.var (base + a)).imp (PForm.var (base + c)))))
    (PForm.var (base + s)) (by decide : 1 ≤ 13) (by simp only [PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) rOut.1.2 (rAx.1.steps.length - 1)
    rOut.2.2.2.1 mAx5.1 rOut.2.2.2.2.1 hgAx
  refine ⟨rFin.1, Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans rRef.2.1
    (Nat.le_trans rBC.2.1 (Nat.le_trans rABC.2.1 (Nat.le_trans rR.2.1
      (Nat.le_trans rOut.2.1 rFin.2.1))))), fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
  · have k0 := wireRes_mono_old rAx hk
    have k1 : k < rRef.1.1.steps.length := Nat.lt_of_lt_of_le k0.1 rRef.2.1
    have k2 := widx_mono_old rBC k1; have k3 := widx_mono_old rABC k2.1
    have k4 := widx_mono_old rR k3.1; have k5 := widx_mono_old rOut k4.1
    have k6 := widx_mono_old rFin k5.1
    exact k6.2.trans (k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans
      ((rRef.2.2.1 k k0.1).trans k0.2)))))
  · have hAxS : rAx.1.linesSize ≤ b.linesSize + 13 := rAx.2.2.2.2
    have hc1 := cf_le_add5 hAxS rRef.2.2.2.2.2.2.2.2.2 rBC.2.2.2.2.2 rABC.2.2.2.2.2
      rR.2.2.2.2.2 (Nat.le_refl _)
    exact cf_le_add3 hc1 rOut.2.2.2.2.2 rFin.2.2.2.2.2 cf_axS_arith

private def cfReplayAxDN (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (a bot na nna dn : Nat)
    (hbot : dag.gates[bot]? = some .constFalse) (hna : dag.gates[na]? = some (.imp a bot))
    (hnna : dag.gates[nna]? = some (.imp na bot)) (hdn : dag.gates[dn]? = some (.imp nna a)) :
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b (PForm.var (base + dn)) wireAxConst := by
  let rAx := wirePushAxDN b (PForm.var (base + a))
  let rRa := wirePushIffRefl rAx.1 (base + a)
  let rBot := wireBotToVarIff rRa.1.1 (base + bot) (dag_gate_def_spec dag base hbot)
  have mRa1 := widx_mono_old rBot rRa.2.2.2.1
  let rNA := wireStepImpLift rBot.1.1 (PForm.var (base + a)) PForm.bot
    (base + na) (base + a) (base + bot) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)
    (dag_gate_def_spec dag base hna) rRa.1.2 rBot.1.2 mRa1.1 rBot.2.2.2.1
    (mRa1.2.trans rRa.2.2.2.2.1) rBot.2.2.2.2.1
  have mBot1 := widx_mono_old rNA rBot.2.2.2.1
  let rNNA := wireStepImpLift rNA.1.1 (PForm.var (base + a)).neg PForm.bot
    (base + nna) (base + na) (base + bot) (by decide : 1 ≤ 3)
    (by simp only [PForm.neg, PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (dag_gate_def_spec dag base hnna) rNA.1.2 rBot.1.2 rNA.2.2.2.1 mBot1.1
    rNA.2.2.2.2.1 (mBot1.2.trans rBot.2.2.2.2.1)
  have mRa2 := widx_mono_old rNA mRa1.1; have mRa3 := widx_mono_old rNNA mRa2.1
  let rOut := wireStepImpLift rNNA.1.1 (PForm.var (base + a)).neg.neg (PForm.var (base + a))
    (base + dn) (base + nna) (base + a) (by decide : 1 ≤ 5)
    (by simp only [PForm.neg, PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (dag_gate_def_spec dag base hdn) rNNA.1.2 rRa.1.2 rNNA.2.2.2.1 mRa3.1
    rNNA.2.2.2.2.1 (mRa3.2.trans (mRa2.2.trans (mRa1.2.trans rRa.2.2.2.2.1)))
  have hAx0 : rAx.1.steps.length - 1 < rAx.1.steps.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rAx.2.1) Nat.one_pos
  have mAx1 := widx_mono_old rRa hAx0; have mAx2 := widx_mono_old rBot mAx1.1
  have mAx3 := widx_mono_old rNA mAx2.1; have mAx4 := widx_mono_old rNNA mAx3.1
  have mAx5 := widx_mono_old rOut mAx4.1
  have hgAx := mAx5.2.trans (mAx4.2.trans (mAx3.2.trans (mAx2.2.trans (mAx1.2.trans rAx.2.2.2.1))))
  let rFin := wireApplyIffMP rOut.1.1 ((PForm.var (base + a)).neg.neg.imp (PForm.var (base + a)))
    (PForm.var (base + dn)) (by decide : 1 ≤ 7) (by simp only [PForm.neg, PForm.formSize]; decide)
    (by simp only [PForm.formSize]; decide) rOut.1.2 (rAx.1.steps.length - 1)
    rOut.2.2.2.1 mAx5.1 rOut.2.2.2.2.1 hgAx
  refine ⟨rFin.1, Nat.le_trans (Nat.le_of_lt rAx.2.1) (Nat.le_trans rRa.2.1
    (Nat.le_trans rBot.2.1 (Nat.le_trans rNA.2.1 (Nat.le_trans rNNA.2.1
      (Nat.le_trans rOut.2.1 rFin.2.1))))), fun k hk => ?_, rFin.2.2.2.1, rFin.2.2.2.2.1, ?_⟩
  · have k0 := wireRes_mono_old rAx hk; have k1 := widx_mono_old rRa k0.1
    have k2 := widx_mono_old rBot k1.1; have k3 := widx_mono_old rNA k2.1
    have k4 := widx_mono_old rNNA k3.1; have k5 := widx_mono_old rOut k4.1
    have k6 := widx_mono_old rFin k5.1
    exact k6.2.trans (k5.2.trans (k4.2.trans (k3.2.trans (k2.2.trans (k1.2.trans k0.2)))))
  · have hAxS : rAx.1.linesSize ≤ b.linesSize + 7 := rAx.2.2.2.2
    have hc1 := cf_le_add5 hAxS rRa.2.2.2.2.2 rBot.2.2.2.2.2 rNA.2.2.2.2.2 rNNA.2.2.2.2.2 (Nat.le_refl _)
    exact cf_le_add3 hc1 rOut.2.2.2.2.2 rFin.2.2.2.2.2 cf_axDN_arith

private def cfReplayMP (dag : CircuitDAG) (base : Nat)
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))))
    (gImp l r iImp iAnt : Nat) (hg : dag.gates[gImp]? = some (.imp l r))
    (hiImp : iImp < b.steps.length) (hiAnt : iAnt < b.steps.length)
    (hImp : b.lines.getD iImp pformLang.botForm = PForm.var (base + gImp))
    (hAnt : b.lines.getD iAnt pformLang.botForm = PForm.var (base + l)) :
    WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b (PForm.var (base + r)) wireAxConst := by
  have hm : (PForm.var (base + gImp)).iff ((PForm.var (base + l)).imp (PForm.var (base + r))) ∈
      pefExtHyps base (dag.gates.map (gateToDef base)) := by
    rcases dag_gate_def_spec dag base hg with ⟨j, hj, hEq, hdef⟩
    dsimp only [gateToDef] at hdef
    rw [hEq, ← hdef]; exact mem_pefExtHyps_getElem base _ j hj
  let rH := wirePushHyp b ((PForm.var (base + gImp)).iff
    ((PForm.var (base + l)).imp (PForm.var (base + r)))) hm
  have mImp := wireRes_mono_old rH hiImp
  let rU := wireApplyIffMP rH.1 (PForm.var (base + gImp))
    ((PForm.var (base + l)).imp (PForm.var (base + r))) (by decide : 1 ≤ 3)
    (by simp only [PForm.formSize]; decide) (by simp only [PForm.formSize]; decide)
    (rH.1.steps.length - 1) iImp
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rH.2.1) Nat.one_pos) mImp.1
    rH.2.2.2.1 (mImp.2.trans hImp)
  have mAnt1 := wireRes_mono_old rH hiAnt; have mAnt2 := widx_mono_old rU mAnt1.1
  let rFin := wirePushMP rU.1.1 rU.1.2 iAnt rU.2.2.2.1 mAnt2.1 rU.2.2.2.2.1
    (mAnt2.2.trans (mAnt1.2.trans hAnt))
  refine ⟨(rFin.1, rFin.1.steps.length - 1),
    Nat.le_of_lt (Nat.lt_of_lt_of_le rH.2.1 (Nat.le_trans rU.2.1 (Nat.le_of_lt rFin.2.1))),
    fun k hk => ?_, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rFin.2.1) Nat.one_pos,
    rFin.2.2.2.1, ?_⟩
  · have k0 := wireRes_mono_old rH hk; have k1 := widx_mono_old rU k0.1
    exact (rFin.2.2.1 k k1.1).trans (k1.2.trans k0.2)
  · have hH : rH.1.linesSize ≤ b.linesSize + 15 := rH.2.2.2.2
    have hF : rFin.1.linesSize ≤ rU.1.1.linesSize + 1 := rFin.2.2.2.2
    exact cf_le_add3 hH rU.2.2.2.2.2 hF cf_mp_arith

private def cfReplayLoop (dag : CircuitDAG) (base : Nat) :
    (ss : List CFStep) → (prev : List Nat) → cfStepsValid dag prev ss = true →
    (b : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base)))) →
    (idxMap : Nat → Nat) →
    (∀ k < prev.length, idxMap k < b.steps.length ∧
      b.lines.getD (idxMap k) pformLang.botForm = PForm.var (base + prev.getD k 0)) →
    { r : GFBuilder pformLang stdPFormRules (pefExtHyps base (dag.gates.map (gateToDef base))) ×
        (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < (cfRun dag prev ss).length, r.2 k < r.1.steps.length ∧
        r.1.lines.getD (r.2 k) pformLang.botForm = PForm.var (base + (cfRun dag prev ss).getD k 0)) ∧
      r.1.linesSize ≤ b.linesSize + ss.length * wireAxConst }
  | [], _, _, b, idxMap, hMap =>
      ⟨(b, idxMap), Nat.le_refl _, hMap, by rw [List.length_nil, Nat.zero_mul, Nat.add_zero]⟩
  | s :: ss, prev, hv, b, idxMap, hMap => by
      have hv0 : s.isValid dag prev = true ∧ cfStepsValid dag (prev ++ [s.gate dag prev]) ss = true :=
        (Bool.and_eq_true _ _).mp hv
      let stepRes : WIdx (pefExtHyps base (dag.gates.map (gateToDef base))) b
          (PForm.var (base + s.gate dag prev)) wireAxConst := by
        cases s with
        | axK a gB ba k =>
            have h := hv0.1
            simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            exact cfReplayAxK dag base b a gB ba k h.1.2 h.2
        | axS a gB c bc abc ab ac abac s =>
            have h := hv0.1
            simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            exact cfReplayAxS dag base b a gB c bc abc ab ac abac s
              h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
        | axDN a bot na nna dn =>
            have h := hv0.1
            simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            exact cfReplayAxDN dag base b a bot na nna dn h.1.1.1.2 h.1.1.2 h.1.2 h.2
        | mp iImp iAnt =>
            have h := hv0.1
            simp only [CFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            have hmI := hMap iImp h.1.1; have hmA := hMap iAnt h.1.2
            cases hg : dag.gates[prev.getD iImp 0]? with
            | none => rw [hg] at h; cases h.2
            | some g =>
                rw [hg] at h
                cases g with
                | input _ | constFalse => cases h.2
                | imp l r =>
                    have hl : prev.getD iAnt 0 = l := of_decide_eq_true h.2
                    rw [hl] at hmA
                    dsimp only [CFStep.gate]; rw [hg]
                    exact cfReplayMP dag base b (prev.getD iImp 0) l r
                      (idxMap iImp) (idxMap iAnt) hg hmI.1 hmA.1 hmI.2 hmA.2
      let idxMap1 : Nat → Nat := fun k => if k = prev.length then stepRes.1.2 else idxMap k
      have hMap1 : ∀ k < (prev ++ [s.gate dag prev]).length,
          idxMap1 k < stepRes.1.1.steps.length ∧
          stepRes.1.1.lines.getD (idxMap1 k) pformLang.botForm =
            PForm.var (base + (prev ++ [s.gate dag prev]).getD k 0) := fun k hk => by
        rw [List.length_append, List.length_singleton] at hk
        dsimp only [idxMap1]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · have hne : k ≠ prev.length := Nat.ne_of_lt hlt
          simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h0 := hMap k hlt; have hm := widx_mono_old stepRes h0.1
          rw [← List.getD_eq_getElem?_getD]
          exact ⟨hm.1, hm.2.trans h0.2⟩
        · simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact ⟨stepRes.2.2.2.1, stepRes.2.2.2.2.1⟩
      match cfReplayLoop dag base ss (prev ++ [s.gate dag prev]) hv0.2 stepRes.1.1 idxMap1 hMap1 with
      | ⟨(b2, idxMap2), hle2, hMap2, hsz2⟩ =>
        exact ⟨(b2, idxMap2), Nat.le_trans stepRes.2.1 hle2, hMap2,
          cf_le_add2 stepRes.2.2.2.2.2 hsz2 (by
            rw [List.length_cons, Nat.succ_mul ss.length, Nat.add_comm])⟩

/-- Explicit quadratic constant for compiling `CFDeriv goal` into `PEFDeriv [] goal`. -/
def cfToEFConst : Nat :=
  wireAxConst + wireNodeConst + 2 * wireSchemaMaxSize + cfSmallSchemaMax + 50

private theorem cfToEF_quad_arith (g s G : Nat) :
    15 * g + (s * wireAxConst + wireNodeConst * G * G + (cfSmallSchemaMax * G + (2 * G + 1)) +
      (2 * wireSchemaMaxSize + 1) * G) ≤
    cfToEFConst * (g + s + G + 1) ^ 2 := by
  set N := g + s + G + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNsq : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN1
  have hg : g ≤ N ^ 2 := Nat.le_trans (by omega) hNsq
  have hs : s ≤ N ^ 2 := Nat.le_trans (by omega) hNsq
  have hG : G ≤ N ^ 2 := Nat.le_trans (by omega) hNsq
  have hG2 : G * G ≤ N ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h1 : 15 * g ≤ 15 * N ^ 2 := Nat.mul_le_mul_left 15 hg
  have h2 : s * wireAxConst ≤ wireAxConst * N ^ 2 := by
    rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left wireAxConst hs
  have h3 : wireNodeConst * G * G ≤ wireNodeConst * N ^ 2 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left wireNodeConst hG2
  have h4 : cfSmallSchemaMax * G + (2 * G + 1) + (2 * wireSchemaMaxSize + 1) * G ≤
      (2 * wireSchemaMaxSize + cfSmallSchemaMax + 35) * N ^ 2 := by
    have ha : cfSmallSchemaMax + 2 + 1 + (2 * wireSchemaMaxSize + 1) ≤
        2 * wireSchemaMaxSize + cfSmallSchemaMax + 35 := by
      dsimp only [cfSmallSchemaMax, wireSchemaMaxSize]; omega
    have hG1 : 1 ≤ N ^ 2 := Nat.le_trans hN1 hNsq
    have hm1 := Nat.mul_le_mul_left cfSmallSchemaMax hG
    have hm2 := Nat.mul_le_mul_left 2 hG
    have hm3 := Nat.mul_le_mul_left (2 * wireSchemaMaxSize + 1) hG
    have hsum := Nat.mul_le_mul_right (N ^ 2) ha
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hsum
    omega
  have hFin : (15 + wireAxConst + wireNodeConst + (2 * wireSchemaMaxSize + cfSmallSchemaMax + 35)) *
        N ^ 2 ≤
      cfToEFConst * N ^ 2 :=
    Nat.mul_le_mul_right _ (by dsimp only [cfToEFConst]; omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hFin; omega

private def cfToEFWithBound {goal : PForm} (π : CFDeriv goal) :
    { π' : PEFDeriv [] goal // π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2 } := by
  let base := max goal.maxVarSucc (dagMaxInput π.dag)
  let defs := π.dag.gates.map (gateToDef base)
  have hGoalLt : goal.maxVarSucc ≤ base := Nat.le_max_left _ _
  have hExtVal : pefExtValid base defs := pefExtValid_of_dag π.dag base (Nat.le_max_right _ _)
  let b0 : GFBuilder pformLang stdPFormRules (pefExtHyps base defs) :=
    GFBuilder.empty pformLang stdPFormRules (pefExtHyps base defs)
  match cfReplayLoop π.dag base π.steps [] π.valid b0 (fun _ => 0)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) with
  | ⟨(bRep, idxRep), _, hMapRep, hSzRep⟩ =>
    dsimp only at hMapRep hSzRep
    have hsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hLastLt : π.steps.length - 1 < (cfRun π.dag [] π.steps).length := by
      rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hsPos Nat.one_pos
    have hLast := hMapRep (π.steps.length - 1) hLastLt
    rw [π.last_eq] at hLast
    match unrollDAGRep π.dag base goal bRep π.outGate π.outRep with
    | ⟨(bUnr, iUnr), hleU, holdU, hiU, hgU, hszU⟩ =>
      dsimp only at hleU holdU hiU hgU hszU
      have hGoalPos : 1 ≤ goal.formSize := PForm.formSize_pos goal
      let σMPR : Nat → PForm := fun v => if v = 0 then goal else PForm.var (base + π.outGate)
      have hσMPR : ∀ v, (σMPR v).formSize ≤ goal.formSize := fun v => by
        dsimp only [σMPR]
        split
        · exact Nat.le_refl _
        · exact hGoalPos
      match cfPushSmall1 bUnr cfIffMprDeriv σMPR hGoalPos hσMPR cfIffMpr_le iUnr hiU hgU with
      | ⟨bImp, hltI, holdI, hgI, hszI⟩ =>
        have hiL1 : idxRep (π.steps.length - 1) < bUnr.steps.length :=
          Nat.lt_of_lt_of_le hLast.1 hleU
        have hgL1 : bUnr.lines.getD (idxRep (π.steps.length - 1)) pformLang.botForm =
            PForm.var (base + π.outGate) := (holdU _ hLast.1).trans hLast.2
        have hiL2 : idxRep (π.steps.length - 1) < bImp.steps.length := Nat.lt_trans hiL1 hltI
        have hgL2 : bImp.lines.getD (idxRep (π.steps.length - 1)) pformLang.botForm =
            PForm.var (base + π.outGate) := (holdI _ hiL1).trans hgL1
        match wirePushMP bImp (bImp.steps.length - 1) (idxRep (π.steps.length - 1))
            (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hltI) Nat.one_pos) hiL2 hgI hgL2 with
        | ⟨bFin, hltF, _, hgF, hszF⟩ =>
          have hExtHypsEq : pefExtHyps base defs = pefExtHyps base defs ++ [] :=
            (List.append_nil _).symm
          have hNe : bFin.steps ≠ [] := fun h => by
            rw [h] at hltF; exact Nat.not_lt_zero _ hltF
          let drv0 : GenFregeDeriv stdPFormRules (pefExtHyps base defs) goal :=
            bFin.toDeriv hNe hgF
          let drv : GenFregeDeriv stdPFormRules (pefExtHyps base defs ++ []) goal :=
            hExtHypsEq ▸ drv0
          let π' : PEFDeriv [] goal :=
            ⟨base, defs, fun _ h => False.elim (by cases h), hGoalLt, hExtVal, drv⟩
          refine ⟨π', ?_⟩
          have hExtSz : PForm.listFormSize (pefExtHyps base defs) ≤ 15 * π.dag.gates.length := by
            have h3 : ∀ d ∈ defs, d.formSize ≤ 3 := fun d hd => by
              rcases List.mem_map.mp hd with ⟨g, _, rfl⟩; exact gateToDef_formSize_le base g
            have h := pefExtHyps_listFormSize_le base defs 3 h3
            rw [List.length_map] at h; exact h
          have hDrvSz : drv.proofSize = bFin.linesSize := by
            have heq : ∀ {h₁ h₂ : List PForm} (e : h₁ = h₂) (d : GenFregeDeriv stdPFormRules h₁ goal),
                (e ▸ d).proofSize = d.proofSize := fun e _ => by subst e; rfl
            dsimp only [drv, drv0]; rw [heq hExtHypsEq]; rfl
          have hBodySz : bFin.linesSize ≤
              π.steps.length * wireAxConst + wireNodeConst * goal.formSize * goal.formSize +
              (cfSmallSchemaMax * goal.formSize + (2 * goal.formSize + 1)) +
              (2 * wireSchemaMaxSize + 1) * goal.formSize := by
            have h0 : bRep.linesSize ≤ π.steps.length * wireAxConst := by
              change bRep.linesSize ≤ 0 + π.steps.length * wireAxConst at hSzRep
              rw [Nat.zero_add] at hSzRep; exact hSzRep
            have hRImpSz : ((PForm.var 1).imp (PForm.var 0)).subst σMPR =
                (PForm.var (base + π.outGate)).imp goal := rfl
            have hF1 : (((PForm.var 1).imp (PForm.var 0)).subst σMPR).formSize ≤
                2 * goal.formSize + 1 := by
              rw [hRImpSz]; simp only [PForm.formSize]; omega
            have hR2 : bImp.linesSize ≤
                bUnr.linesSize + (cfSmallSchemaMax * goal.formSize + (2 * goal.formSize + 1)) :=
              Nat.le_trans hszI (Nat.add_le_add_left (Nat.add_le_add_left hF1 _) _)
            have hR3 : bFin.linesSize ≤
                bImp.linesSize + (2 * wireSchemaMaxSize + 1) * goal.formSize :=
              Nat.le_trans hszF (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _)
            exact Nat.le_trans hR3 (Nat.add_le_add_right
              (Nat.le_trans hR2 (Nat.add_le_add_right
                (Nat.le_trans hszU (Nat.add_le_add_right h0 _)) _)) _)
          dsimp only [PEFDeriv.proofSize, π']
          rw [hDrvSz]
          exact Nat.le_trans (Nat.add_le_add hExtSz hBodySz)
            (cfToEF_quad_arith π.dag.gates.length π.steps.length goal.formSize)

/-- **Krajíček (`arXiv:2606.13367v2`) `CF ≤_p EF` Translation:**
explicitly compiles any closed Circuit Frege derivation `π : CFDeriv goal` into a closed
Extended Frege derivation `PEFDeriv [] goal` via gate-wire extension definitions. -/
def cfToEF {goal : PForm} (π : CFDeriv goal) : PEFDeriv [] goal :=
  (cfToEFWithBound π).1

/-- **Krajíček (`arXiv:2606.13367v2`, `EF` `p`-Simulates `CF`, `[propext, Quot.sound]`):**
every closed Circuit Frege proof `π` translates to an Extended Frege proof of the same formula
with explicit quadratic size bound `(cfToEF π).proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2`. -/
theorem ef_p_simulates_cf {goal : PForm} (π : CFDeriv goal) :
    (cfToEF π).proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2 :=
  (cfToEFWithBound π).2

/-- **Krajíček (`arXiv:2606.13367v2`, `EF ≡_p CF` Equivalence, `[propext, Quot.sound]`):**
Extended Frege and Circuit Frege mutually `p`-simulate each other with explicit linear/quadratic
size bounds (`O(S)` forward, `O((S + |φ|)^2)` backward). -/
theorem ef_p_equivalent_cf :
    (∀ {goal : PForm} (π : PEFDeriv [] goal),
      ∃ π' : CFDeriv goal, π'.proofSize ≤ efToCFConst * (π.proofSize + 1)) ∧
    (∀ {goal : PForm} (π : CFDeriv goal),
      ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2) :=
  ⟨fun π => ⟨efToCF π, cf_p_simulates_ef π⟩, fun π => ⟨cfToEF π, ef_p_simulates_cf π⟩⟩

/-! ## Section 3: Bidirectional `TIER 1F` / `BoundedDepthFregeAndInterpolation` Bridge -/

/-- Embed `BoundedDepthFregeAndInterpolation.FregeFormula n` into `PForm`. -/
def fregeFormulaToPForm {n : Nat} : FregeFormula n → PForm
  | .var v => .var v.val
  | .falsum => .bot
  | .imp φ ψ => .imp (fregeFormulaToPForm φ) (fregeFormulaToPForm ψ)

/-- `fregeFormulaToPForm` preserves Boolean evaluation identically on assignments `a : Assignment n`. -/
theorem fregeFormulaToPForm_eval {n : Nat} (φ : FregeFormula n) (a : Assignment n)
    (ρ : Nat → Bool) (hρ : ∀ v : Fin n, ρ v.val = a v) :
    (fregeFormulaToPForm φ).eval ρ = φ.eval a := by
  induction φ with
  | var v => exact hρ v
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp only [fregeFormulaToPForm, PForm.eval, FregeFormula.eval, ih₁, ih₂]

/-- Every variable index appearing in `fregeFormulaToPForm φ` lies strictly below `n`. -/
theorem fregeFormulaToPForm_maxVarSucc {n : Nat} (φ : FregeFormula n) :
    (fregeFormulaToPForm φ).maxVarSucc ≤ n := by
  induction φ with
  | var v => exact v.isLt
  | falsum => exact Nat.zero_le n
  | imp φ ψ ih₁ ih₂ => simp only [fregeFormulaToPForm, PForm.maxVarSucc, Nat.max_le]; exact ⟨ih₁, ih₂⟩

/-- `fregeFormulaToPForm` commutes with `liftFormula`. -/
theorem fregeFormulaToPForm_lift {n m : Nat} (φ : FregeFormula n) :
    fregeFormulaToPForm (liftFormula m φ) = fregeFormulaToPForm φ := by
  induction φ with
  | var v => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp only [liftFormula, fregeFormulaToPForm, ih₁, ih₂]

/-- Inverse translation from `PForm` (with variables `< N`) back into `FregeFormula N`. -/
def pformToFregeFormula (N : Nat) : (φ : PForm) → φ.maxVarSucc ≤ N → FregeFormula N
  | .var v, h => .var ⟨v, h⟩
  | .bot, _ => .falsum
  | .imp α β, h =>
      have h' : α.maxVarSucc ≤ N ∧ β.maxVarSucc ≤ N := Nat.max_le.mp h
      .imp (pformToFregeFormula N α h'.1) (pformToFregeFormula N β h'.2)

/-- Left inverse: `pformToFregeFormula n (fregeFormulaToPForm φ) _ = φ`. -/
theorem pformToFregeFormula_fregeFormulaToPForm {n : Nat} (φ : FregeFormula n) :
    pformToFregeFormula n (fregeFormulaToPForm φ) (fregeFormulaToPForm_maxVarSucc φ) = φ := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp only [fregeFormulaToPForm, pformToFregeFormula, ih₁, ih₂]

/-- Right inverse: `fregeFormulaToPForm (pformToFregeFormula N φ h) = φ`. -/
theorem fregeFormulaToPForm_pformToFregeFormula (N : Nat) (φ : PForm) (h : φ.maxVarSucc ≤ N) :
    fregeFormulaToPForm (pformToFregeFormula N φ h) = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      have h' : α.maxVarSucc ≤ N ∧ β.maxVarSucc ≤ N := Nat.max_le.mp h
      simp only [pformToFregeFormula, fregeFormulaToPForm, ih₁ h'.1, ih₂ h'.2]

private def fregeReplayLoop {n : Nat} (cnf : CNF n) :
    (ss : List (FregeStep n)) → (prev : List (FregeFormula n)) →
    fregeStepsValid cnf prev ss = true →
    (b : GFBuilder pformLang stdPFormRules (cnf.map (fun c => fregeFormulaToPForm (clauseToFrege c)))) →
    b.steps.length = prev.length →
    (∀ k < prev.length, b.lines.getD k pformLang.botForm = fregeFormulaToPForm (prev.getD k .falsum)) →
    { b' : GFBuilder pformLang stdPFormRules (cnf.map (fun c => fregeFormulaToPForm (clauseToFrege c))) //
      b'.steps.length = (fregeRun prev ss).length ∧
      (∀ k < (fregeRun prev ss).length,
        b'.lines.getD k pformLang.botForm = fregeFormulaToPForm ((fregeRun prev ss).getD k .falsum)) }
  | [], prev, _, b, hlen, hlines => ⟨b, hlen, hlines⟩
  | s :: ss, prev, hval, b, hlen, hlines => by
      have hv0 : s.isValid cnf prev = true ∧ fregeStepsValid cnf (prev ++ [s.formula prev]) ss = true :=
        (Bool.and_eq_true _ _).mp hval
      let b1 : { b' : GFBuilder pformLang stdPFormRules
            (cnf.map (fun c => fregeFormulaToPForm (clauseToFrege c))) //
          b'.steps.length = prev.length + 1 ∧
          (∀ k < prev.length, b'.lines.getD k pformLang.botForm = fregeFormulaToPForm (prev.getD k .falsum)) ∧
          b'.lines.getD prev.length pformLang.botForm = fregeFormulaToPForm (s.formula prev) } := by
        cases s with
        | hyp c =>
            have hc : c ∈ cnf := of_decide_eq_true hv0.1
            have hm : fregeFormulaToPForm (clauseToFrege c) ∈
                cnf.map (fun cl => fregeFormulaToPForm (clauseToFrege cl)) :=
              List.mem_map.mpr ⟨c, hc, rfl⟩
            let r := wirePushHyp b (fregeFormulaToPForm (clauseToFrege c)) hm
            have hlen1 : r.1.steps.length = prev.length + 1 := by
              simp only [r, wirePushHyp, GFBuilder.pushHyp, GFBuilder.push,
                List.length_append, List.length_singleton, hlen]
            exact ⟨r.1, hlen1, fun k hk => (r.2.2.1 k (hlen ▸ hk)).trans (hlines k hk),
              by rw [← Nat.add_sub_cancel prev.length 1, ← hlen1]; exact r.2.2.2.1⟩
        | axK φ ψ =>
            let r := wirePushAxK b (fregeFormulaToPForm φ) (fregeFormulaToPForm ψ)
            have hlen1 : r.1.steps.length = prev.length + 1 := by
              change (b.steps ++ [_]).length = prev.length + 1
              rw [List.length_append, List.length_singleton, hlen]
            exact ⟨r.1, hlen1, fun k hk => (r.2.2.1 k (hlen ▸ hk)).trans (hlines k hk),
              by rw [← Nat.add_sub_cancel prev.length 1, ← hlen1]; exact r.2.2.2.1⟩
        | axS φ ψ χ =>
            let r := wirePushAxS b (fregeFormulaToPForm φ) (fregeFormulaToPForm ψ) (fregeFormulaToPForm χ)
            have hlen1 : r.1.steps.length = prev.length + 1 := by
              change (b.steps ++ [_]).length = prev.length + 1
              rw [List.length_append, List.length_singleton, hlen]
            exact ⟨r.1, hlen1, fun k hk => (r.2.2.1 k (hlen ▸ hk)).trans (hlines k hk),
              by rw [← Nat.add_sub_cancel prev.length 1, ← hlen1]; exact r.2.2.2.1⟩
        | axDN φ =>
            let r := wirePushAxDN b (fregeFormulaToPForm φ)
            have hlen1 : r.1.steps.length = prev.length + 1 := by
              change (b.steps ++ [_]).length = prev.length + 1
              rw [List.length_append, List.length_singleton, hlen]
            exact ⟨r.1, hlen1, fun k hk => (r.2.2.1 k (hlen ▸ hk)).trans (hlines k hk),
              by rw [← Nat.add_sub_cancel prev.length 1, ← hlen1]; exact r.2.2.2.1⟩
        | mp i j =>
            have h := hv0.1
            simp only [FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            cases hj : prev.getD j .falsum with
            | var _ | falsum => rw [hj] at h; cases h.2
            | imp φ ψ =>
                rw [hj] at h
                have hi : prev.getD i .falsum = φ := of_decide_eq_true h.2
                have hgJ : b.lines.getD j pformLang.botForm =
                    (fregeFormulaToPForm φ).imp (fregeFormulaToPForm ψ) := by
                  rw [hlines j h.1.2, hj]; rfl
                have hgI : b.lines.getD i pformLang.botForm = fregeFormulaToPForm φ := by
                  rw [hlines i h.1.1, hi]
                let r := wirePushMP b j i (hlen ▸ h.1.2) (hlen ▸ h.1.1) hgJ hgI
                have hlen1 : r.1.steps.length = prev.length + 1 := by
                  simp only [r, wirePushMP, GFBuilder.pushMP, GFBuilder.pushRule2, GFBuilder.push,
                    List.length_append, List.length_singleton, hlen]
                exact ⟨r.1, hlen1, fun k hk => (r.2.2.1 k (hlen ▸ hk)).trans (hlines k hk), by
                  dsimp only [FregeStep.formula]; rw [hj, ← Nat.add_sub_cancel prev.length 1, ← hlen1]
                  exact r.2.2.2.1⟩
      have hlen1 : b1.1.steps.length = (prev ++ [s.formula prev]).length := by
        rw [List.length_append, List.length_singleton]; exact b1.2.1
      have hlines1 : ∀ k < (prev ++ [s.formula prev]).length,
          b1.1.lines.getD k pformLang.botForm = fregeFormulaToPForm ((prev ++ [s.formula prev]).getD k .falsum) :=
        fun k hk => by
          rw [List.length_append, List.length_singleton] at hk
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [← List.getD_eq_getElem?_getD]; exact b1.2.2.1 k hlt
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact b1.2.2.2
      exact fregeReplayLoop cnf ss (prev ++ [s.formula prev]) hv0.2 b1.1 hlen1 hlines1

/-- Embed any `BoundedDepthFregeAndInterpolation.FregeProof cnf` directly into `PEFDeriv`
with zero extension variables and exact 1-to-1 line count preservation. -/
def fregeProofToPEFDeriv {n : Nat} (cnf : CNF n) (π : FregeProof cnf) :
    PEFDeriv (cnf.map (fun c => fregeFormulaToPForm (clauseToFrege c))) PForm.bot := by
  let hyps := cnf.map (fun c => fregeFormulaToPForm (clauseToFrege c))
  let b0 := GFBuilder.empty pformLang stdPFormRules hyps
  let rep := fregeReplayLoop cnf π.steps [] π.valid b0 rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hLen : rep.1.steps.length = π.steps.length := by
    rw [rep.2.1, fregeRun_length, List.length_nil, Nat.zero_add]
  have hNe : rep.1.steps ≠ [] := fun h => by rw [h, List.length_nil] at hLen; exact Nat.ne_of_gt hsPos hLen.symm
  have hLast : rep.1.lines.getD (rep.1.steps.length - 1) pformLang.botForm = PForm.bot := by
    have hlt : π.steps.length - 1 < (fregeRun [] π.steps).length := by
      rw [fregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hsPos Nat.one_pos
    rw [hLen, rep.2.2 (π.steps.length - 1) hlt, π.last_falsum]; rfl
  let drv0 := rep.1.toDeriv hNe hLast
  have hEqHyps : hyps = pefExtHyps n [] ++ hyps := rfl
  exact
    { base := n
      defs := []
      hyps_lt := fun h hm => by
        rcases List.mem_map.mp hm with ⟨c, _, rfl⟩; exact fregeFormulaToPForm_maxVarSucc _
      goal_lt := Nat.zero_le n
      extValid := trivial
      proof := hEqHyps ▸ drv0 }

/-- `fregeProofToPEFDeriv` preserves the number of derivation lines identically (`proofLines = π.size`). -/
theorem fregeProofToPEFDeriv_lines {n : Nat} (cnf : CNF n) (π : FregeProof cnf) :
    (fregeProofToPEFDeriv cnf π).proof.proofLines = π.size := by
  dsimp only [fregeProofToPEFDeriv, GenFregeDeriv.proofLines, FregeProof.size, GFBuilder.toDeriv]
  have h := (fregeReplayLoop cnf π.steps [] π.valid
    (GFBuilder.empty pformLang stdPFormRules _) rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))).2.1
  exact h.trans (by rw [fregeRun_length, List.length_nil, Nat.zero_add])

private theorem maxVarSucc_of_formulaUsesVarsLt {N k : Nat} {φ : FregeFormula N}
    (h : formulaUsesVarsLt k φ = true) : (fregeFormulaToPForm φ).maxVarSucc ≤ k := by
  induction φ with
  | var v => exact of_decide_eq_true h
  | falsum => exact Nat.zero_le k
  | imp α β ih₁ ih₂ =>
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at h
      simp only [fregeFormulaToPForm, PForm.maxVarSucc, Nat.max_le]
      exact ⟨ih₁ h.1, ih₂ h.2⟩

private theorem pefExtValid_of_extDefsValid {n m : Nat} :
    ∀ idx (ds : List (FregeFormula (n + m))),
      extDefsValid n m idx ds = true → pefExtValid (n + idx) (ds.map fregeFormulaToPForm)
  | _, [], _ => trivial
  | idx, φ :: rest, h => by
      simp only [extDefsValid, Bool.and_eq_true] at h
      refine ⟨maxVarSucc_of_formulaUsesVarsLt h.1, ?_⟩
      have hrec := pefExtValid_of_extDefsValid (idx + 1) rest h.2
      rw [Nat.add_assoc]; exact hrec

private def efReplayLoop {n m : Nat} (hyps : List (FregeFormula n))
    (extDefs : List (FregeFormula (n + m))) (ss : List (EFStep n m)) :
    (prev : List (FregeFormula (n + m))) →
    efStepsValid hyps extDefs prev ss = true →
    (b : GFBuilder pformLang stdPFormRules
      (pefExtHyps n (extDefs.map fregeFormulaToPForm) ++ hyps.map fregeFormulaToPForm)) →
    (idxMap : Nat → Nat) →
    (∀ k < prev.length, idxMap k < b.steps.length ∧
      b.lines.getD (idxMap k) pformLang.botForm = fregeFormulaToPForm (prev.getD k .falsum)) →
    { r : GFBuilder pformLang stdPFormRules
        (pefExtHyps n (extDefs.map fregeFormulaToPForm) ++ hyps.map fregeFormulaToPForm) ×
        (Nat → Nat) //
      b.steps.length ≤ r.1.steps.length ∧
      (∀ k < (efRun extDefs prev ss).length, r.2 k < r.1.steps.length ∧
        r.1.lines.getD (r.2 k) pformLang.botForm =
          fregeFormulaToPForm ((efRun extDefs prev ss).getD k .falsum)) ∧
      ((ss = [] → r = (b, idxMap)) ∧
       (ss ≠ [] → r.2 (prev.length + ss.length - 1) = r.1.steps.length - 1)) } :=
  match ss with
  | [] => fun _ _ b idxMap hMap =>
      ⟨(b, idxMap), Nat.le_refl _, hMap, ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩⟩
  | s :: ss => fun prev hval b idxMap hMap => by
      have hv0 : s.isValid hyps extDefs prev = true ∧
          efStepsValid hyps extDefs (prev ++ [s.formula extDefs prev]) ss = true :=
        (Bool.and_eq_true _ _).mp hval
      let H := pefExtHyps n (extDefs.map fregeFormulaToPForm) ++ hyps.map fregeFormulaToPForm
      let stepRes : { b' : GFBuilder pformLang stdPFormRules H //
          b.steps.length < b'.steps.length ∧
          (∀ k < b.steps.length, b'.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
          b'.lines.getD (b'.steps.length - 1) pformLang.botForm =
            fregeFormulaToPForm (s.formula extDefs prev) } := by
        cases s with
        | hyp φ =>
            have hmem : fregeFormulaToPForm φ ∈ H :=
              List.mem_append_right _ (List.mem_map.mpr ⟨φ, of_decide_eq_true hv0.1, rfl⟩)
            let r := wirePushHyp b (fregeFormulaToPForm φ) hmem
            exact ⟨r.1, r.2.1, r.2.2.1, by rw [r.2.2.2.1]; exact (fregeFormulaToPForm_lift φ).symm⟩
        | extFwd i =>
            have h := hv0.1
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            let mdefs := extDefs.map fregeFormulaToPForm
            have hiM : i < mdefs.length := by dsimp only [mdefs]; rw [List.length_map]; exact h.2
            have hm : ((PForm.var (n + i)).iff (mdefs[i]'hiM)) ∈ H :=
              List.mem_append_left _ (mem_pefExtHyps_getElem n mdefs i hiM)
            let rH := wirePushHyp b _ hm
            let D := fregeFormulaToPForm (extDefs[i]'h.2)
            let σ : Nat → PForm := fun v => if v = 0 then PForm.var (n + i) else D
            have hσ : ∀ v, (σ v).formSize ≤ D.formSize := fun v => by
              dsimp only [σ]
              split
              · exact PForm.formSize_pos D
              · exact Nat.le_refl _
            have hgH : rH.1.lines.getD (rH.1.steps.length - 1) pformLang.botForm =
                ((PForm.var 0).iff (PForm.var 1)).subst σ := by
              rw [rH.2.2.2.1]
              simp only [mdefs, σ, D, List.getElem_map, PForm.subst, PForm.iff, PForm.and, PForm.neg,
                ↓reduceIte, Nat.one_ne_zero]; rfl
            let rMp := cfPushSmall1 rH.1 cfIffMpDeriv σ (PForm.formSize_pos D) hσ cfIffMp_le
              (rH.1.steps.length - 1)
              (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rH.2.1) Nat.one_pos) hgH
            exact ⟨rMp.1, Nat.lt_trans rH.2.1 rMp.2.1,
              fun k hk => (rMp.2.2.1 k (Nat.lt_trans hk rH.2.1)).trans (rH.2.2.1 k hk), by
                rw [rMp.2.2.2.1]
                dsimp only [EFStep.formula]; simp only [h.1, ↓reduceDIte, fregeFormulaToPForm, σ, D,
                  PForm.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.2, Option.getD_some,
                  ↓reduceIte, Nat.one_ne_zero]; rfl⟩
        | extBwd i =>
            have h := hv0.1
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            let mdefs := extDefs.map fregeFormulaToPForm
            have hiM : i < mdefs.length := by dsimp only [mdefs]; rw [List.length_map]; exact h.2
            have hm : ((PForm.var (n + i)).iff (mdefs[i]'hiM)) ∈ H :=
              List.mem_append_left _ (mem_pefExtHyps_getElem n mdefs i hiM)
            let rH := wirePushHyp b _ hm
            let D := fregeFormulaToPForm (extDefs[i]'h.2)
            let σ : Nat → PForm := fun v => if v = 0 then PForm.var (n + i) else D
            have hσ : ∀ v, (σ v).formSize ≤ D.formSize := fun v => by
              dsimp only [σ]
              split
              · exact PForm.formSize_pos D
              · exact Nat.le_refl _
            have hgH : rH.1.lines.getD (rH.1.steps.length - 1) pformLang.botForm =
                ((PForm.var 0).iff (PForm.var 1)).subst σ := by
              rw [rH.2.2.2.1]
              simp only [mdefs, σ, D, List.getElem_map, PForm.subst, PForm.iff, PForm.and, PForm.neg,
                ↓reduceIte, Nat.one_ne_zero]; rfl
            let rMpr := cfPushSmall1 rH.1 cfIffMprDeriv σ (PForm.formSize_pos D) hσ cfIffMpr_le
              (rH.1.steps.length - 1)
              (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rH.2.1) Nat.one_pos) hgH
            exact ⟨rMpr.1, Nat.lt_trans rH.2.1 rMpr.2.1,
              fun k hk => (rMpr.2.2.1 k (Nat.lt_trans hk rH.2.1)).trans (rH.2.2.1 k hk), by
                rw [rMpr.2.2.2.1]
                dsimp only [EFStep.formula]; simp only [h.1, ↓reduceDIte, fregeFormulaToPForm, σ, D,
                  PForm.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.2, Option.getD_some,
                  ↓reduceIte, Nat.one_ne_zero]; rfl⟩
        | axK φ ψ =>
            let r := wirePushAxK b (fregeFormulaToPForm φ) (fregeFormulaToPForm ψ)
            exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
        | axS φ ψ χ =>
            let r := wirePushAxS b (fregeFormulaToPForm φ) (fregeFormulaToPForm ψ) (fregeFormulaToPForm χ)
            exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
        | axDN φ =>
            let r := wirePushAxDN b (fregeFormulaToPForm φ)
            exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
        | mp i j =>
            have h := hv0.1
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h
            cases hj : prev.getD j .falsum with
            | var _ | falsum => rw [hj] at h; cases h.2
            | imp φ ψ =>
                rw [hj] at h
                have hi : prev.getD i .falsum = φ := of_decide_eq_true h.2
                have hmJ := hMap j h.1.2; have hmI := hMap i h.1.1
                rw [hj] at hmJ; rw [hi] at hmI
                let r := wirePushMP b (idxMap j) (idxMap i) hmJ.1 hmI.1 hmJ.2 hmI.2
                exact ⟨r.1, r.2.1, r.2.2.1, by dsimp only [EFStep.formula]; rw [hj]; exact r.2.2.2.1⟩
      let idx1 := stepRes.1.steps.length - 1
      have hi1 : idx1 < stepRes.1.steps.length :=
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) stepRes.2.1) Nat.one_pos
      let idxMap1 : Nat → Nat := fun k => if k = prev.length then idx1 else idxMap k
      have hMap1 : ∀ k < (prev ++ [s.formula extDefs prev]).length,
          idxMap1 k < stepRes.1.steps.length ∧
          stepRes.1.lines.getD (idxMap1 k) pformLang.botForm =
            fregeFormulaToPForm ((prev ++ [s.formula extDefs prev]).getD k .falsum) := fun k hk => by
        rw [List.length_append, List.length_singleton] at hk
        dsimp only [idxMap1]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · have hne : k ≠ prev.length := Nat.ne_of_lt hlt
          simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h0 := hMap k hlt
          rw [← List.getD_eq_getElem?_getD]
          exact ⟨Nat.lt_trans h0.1 stepRes.2.1, (stepRes.2.2.1 _ h0.1).trans h0.2⟩
        · simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact ⟨hi1, stepRes.2.2.2⟩
      match efReplayLoop hyps extDefs ss (prev ++ [s.formula extDefs prev]) hv0.2
          stepRes.1 idxMap1 hMap1 with
      | ⟨(b2, idxMap2), hle2, hMap2, hNil2, hLast2⟩ =>
        exact ⟨(b2, idxMap2), Nat.le_trans (Nat.le_of_lt stepRes.2.1) hle2, hMap2,
          ⟨fun h => False.elim (List.cons_ne_nil _ _ h),
           fun _ => by
             cases ss with
             | nil =>
                 have heq := hNil2 rfl
                 have hb : b2 = stepRes.1 := congrArg Prod.fst heq
                 have him : idxMap2 = idxMap1 := congrArg Prod.snd heq
                 subst hb; subst him
                 simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
                   idxMap1, ↓reduceIte]; rfl
             | cons s' ss' =>
                 have hidx : prev.length + (s :: s' :: ss').length - 1 =
                     (prev ++ [s.formula extDefs prev]).length + (s' :: ss').length - 1 := by
                   rw [List.length_append, List.length_singleton, List.length_cons, List.length_cons]
                   omega
                 rw [hidx]; exact hLast2 (List.cons_ne_nil _ _)⟩⟩
termination_by structural ss

/-- Embed any `ExtendedFregeTFNPWitnessing.EFDeriv hyps goal` constructively into `PEFDeriv`. -/
def efDerivToPEFDeriv {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : EFDeriv hyps goal) :
    PEFDeriv (hyps.map fregeFormulaToPForm) (fregeFormulaToPForm goal) := by
  let defs := π.extDefs.map fregeFormulaToPForm
  have hExt : pefExtValid n defs := by
    have h := pefExtValid_of_extDefsValid 0 π.extDefs π.extValid
    rw [Nat.add_zero] at h; exact h
  let b0 := GFBuilder.empty pformLang stdPFormRules (pefExtHyps n defs ++ hyps.map fregeFormulaToPForm)
  match efReplayLoop hyps π.extDefs π.steps [] π.valid b0 (fun _ => 0)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) with
  | ⟨(bF, idxF), _, hMapF, _, hLastF⟩ =>
    dsimp only at hMapF hLastF
    have hsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hLastLt : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
      rw [efRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hsPos Nat.one_pos
    have hLastM := hMapF (π.steps.length - 1) hLastLt
    have hLastEq := hLastF π.nonempty
    simp only [List.length_nil, Nat.zero_add] at hLastEq
    have hNe : bF.steps ≠ [] := fun h => by
      have hlt := hLastM.1; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
    have hLastGoal : bF.lines.getD (bF.steps.length - 1) pformLang.botForm =
        fregeFormulaToPForm goal := by
      rw [← hLastEq, hLastM.2, π.last_eq, fregeFormulaToPForm_lift]
    exact
      { base := n
        defs := defs
        hyps_lt := fun h hm => by
          rcases List.mem_map.mp hm with ⟨φ, _, rfl⟩; exact fregeFormulaToPForm_maxVarSucc φ
        goal_lt := fregeFormulaToPForm_maxVarSucc goal
        extValid := hExt
        proof := bF.toDeriv hNe hLastGoal }

private def pformMapToFrege (n base defsLen : Nat) : PForm → FregeFormula (n + defsLen)
  | .var v =>
      if h1 : v < base ∧ v < n then .var ⟨v, Nat.lt_of_lt_of_le h1.2 (Nat.le_add_right n defsLen)⟩
      else if h2 : base ≤ v ∧ v < base + defsLen then
        .var ⟨n + (v - base), Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add h2.1 h2.2) n⟩
      else .falsum
  | .bot => .falsum
  | .imp α β => .imp (pformMapToFrege n base defsLen α) (pformMapToFrege n base defsLen β)

private theorem pformMapToFrege_frege {n base defsLen : Nat} (φ : FregeFormula n)
    (h : (fregeFormulaToPForm φ).maxVarSucc ≤ base) :
    pformMapToFrege n base defsLen (fregeFormulaToPForm φ) = liftFormula defsLen φ := by
  induction φ with
  | var v =>
      simp only [fregeFormulaToPForm, PForm.maxVarSucc] at h
      have h1 : v.val < base ∧ v.val < n := ⟨h, v.isLt⟩
      simp only [pformMapToFrege, fregeFormulaToPForm, liftFormula, h1, ↓reduceDIte]; rfl
  | falsum => rfl
  | imp α β ih₁ ih₂ =>
      simp only [fregeFormulaToPForm, PForm.maxVarSucc, Nat.max_le] at h
      simp only [pformMapToFrege, fregeFormulaToPForm, liftFormula, ih₁ h.1, ih₂ h.2]

private theorem formulaUsesVarsLt_pformMapToFrege {n base defsLen j : Nat}
    (_hj : j ≤ defsLen) (φ : PForm) (h : φ.maxVarSucc ≤ base + j) :
    formulaUsesVarsLt (n + j) (pformMapToFrege n base defsLen φ) = true := by
  induction φ with
  | var v =>
      simp only [PForm.maxVarSucc] at h
      dsimp only [pformMapToFrege]
      split
      · rename_i h1; simp only [formulaUsesVarsLt, decide_eq_true_eq]
        exact Nat.lt_of_lt_of_le h1.2 (Nat.le_add_right n j)
      · split
        · rename_i h2; simp only [formulaUsesVarsLt, decide_eq_true_eq]
          exact Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add h2.1 h) n
        · rfl
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [PForm.maxVarSucc, Nat.max_le] at h
      simp only [pformMapToFrege, formulaUsesVarsLt, Bool.and_eq_true, ih₁ h.1, ih₂ h.2, and_self]

private theorem extDefsValid_pformMapToFrege {n base defsLen : Nat} :
    ∀ idx (ds : List PForm), idx + ds.length ≤ defsLen → pefExtValid (base + idx) ds →
      extDefsValid n defsLen idx (ds.map (pformMapToFrege n base defsLen)) = true
  | _, [], _, _ => rfl
  | idx, D :: rest, hlen, hval => by
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
      refine ⟨formulaUsesVarsLt_pformMapToFrege (by rw [List.length_cons] at hlen; omega) D hval.1, ?_⟩
      exact extDefsValid_pformMapToFrege (defsLen := defsLen) (idx + 1) rest
        (by rw [List.length_cons] at hlen; omega) (by rw [← Nat.add_assoc]; exact hval.2)

private def pformSubstFrege {N : Nat} (σ : Nat → FregeFormula N) : PForm → FregeFormula N
  | .var v => σ v
  | .bot => .falsum
  | .imp α β => .imp (pformSubstFrege σ α) (pformSubstFrege σ β)

private theorem efB_hasLine_push_last {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    (b.push s hs).HasLine ((b.push s hs).lines.length - 1) (s.formula extDefs b.lines) := by
  dsimp only [EFBuilder.HasLine, EFBuilder.push]
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  refine ⟨Nat.lt_succ_self _, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem efB_push_lines_lt {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    b.lines.length < (b.push s hs).lines.length := by
  dsimp only [EFBuilder.push]; rw [List.length_append, List.length_singleton]
  exact Nat.lt_succ_self _

private theorem efB_push_lines_eq {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    (b.push s hs).lines.length = b.lines.length + 1 := by
  dsimp only [EFBuilder.push]; rw [List.length_append, List.length_singleton]

private def efBPushFDeriv {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (σ : Nat → FregeFormula (n + m)) :
    {T : PForm} → (d : FDeriv [] T) →
    { b' : EFBuilder hyps extDefs //
      b.lines.length < b'.lines.length ∧
      b'.lines.length ≤ b.lines.length + d.treeSize ∧
      (∀ i φ, b.HasLine i φ → b'.HasLine i φ) ∧
      b'.HasLine (b'.lines.length - 1) (pformSubstFrege σ T) }
  | _, .hyp _ _ hm => False.elim (by cases hm)
  | _, .axK [] φ ψ =>
      let b1 := b.push (.axK (pformSubstFrege σ φ) (pformSubstFrege σ ψ)) rfl
      ⟨b1, efB_push_lines_lt b _ rfl,
        by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (FDeriv.treeSize_pos _) _,
        fun _ _ hi => b.hasLine_push_old _ rfl hi, efB_hasLine_push_last b _ rfl⟩
  | _, .axS [] φ ψ χ =>
      let b1 := b.push (.axS (pformSubstFrege σ φ) (pformSubstFrege σ ψ) (pformSubstFrege σ χ)) rfl
      ⟨b1, efB_push_lines_lt b _ rfl,
        by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (FDeriv.treeSize_pos _) _,
        fun _ _ hi => b.hasLine_push_old _ rfl hi, efB_hasLine_push_last b _ rfl⟩
  | _, .axDN [] φ =>
      let b1 := b.push (.axDN (pformSubstFrege σ φ)) rfl
      ⟨b1, efB_push_lines_lt b _ rfl,
        by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (FDeriv.treeSize_pos _) _,
        fun _ _ hi => b.hasLine_push_old _ rfl hi, efB_hasLine_push_last b _ rfl⟩
  | _, .mp (A := φ) (B := ψ) d₁ d₂ =>
      match efBPushFDeriv b σ d₁ with
      | ⟨b1, hlt1, hup1, hold1, hL1⟩ =>
        match efBPushFDeriv b1 σ d₂ with
        | ⟨b2, hlt2, hup2, hold2, hL2⟩ =>
          have hImp := hold2 _ _ hL1
          have hv : (EFStep.mp (b2.lines.length - 1) (b1.lines.length - 1)).isValid
              hyps extDefs b2.lines = true := by
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hL2.1, hImp.1, hImp.2,
              hL2.2, pformSubstFrege, and_self]
          let b3 := b2.push (.mp (b2.lines.length - 1) (b1.lines.length - 1)) hv
          ⟨b3, Nat.lt_trans hlt1 (Nat.lt_trans hlt2 (efB_push_lines_lt b2 _ hv)),
            by
              rw [efB_push_lines_eq b2 _ hv]; simp only [FDeriv.treeSize]
              have h12 : b2.lines.length ≤ b.lines.length + (d₁.treeSize + d₂.treeSize) :=
                Nat.le_trans hup2 (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hup1 _)
              rw [← Nat.add_assoc]
              exact Nat.add_le_add h12 (PForm.formSize_pos ψ),
            fun _ _ hi => b2.hasLine_push_old _ hv (hold2 _ _ (hold1 _ _ hi)),
            by
              have hl := efB_hasLine_push_last b2 (.mp (b2.lines.length - 1) (b1.lines.length - 1)) hv
              simp only [EFStep.formula, hImp.2, pformSubstFrege] at hl; exact hl⟩

private def findHypOrig {n : Nat} :
    (hyps : List (FregeFormula n)) → (φ : PForm) → φ ∈ hyps.map fregeFormulaToPForm →
    { ψ : FregeFormula n // ψ ∈ hyps ∧ fregeFormulaToPForm ψ = φ }
  | [], _, h => False.elim (by cases h)
  | ψ :: rest, φ, h =>
      if heq : fregeFormulaToPForm ψ = φ then
        ⟨ψ, List.mem_cons_self, heq⟩
      else
        have hrest : φ ∈ rest.map fregeFormulaToPForm := (List.mem_cons.mp h).resolve_left (Ne.symm heq)
        match findHypOrig rest φ hrest with
        | ⟨ψ', hm, hf⟩ => ⟨ψ', List.mem_cons_of_mem _ hm, hf⟩

private def pefToEFReplayLoop {n base : Nat} (hyps : List (FregeFormula n)) (defs : List PForm)
    (hHypsLt : ∀ h ∈ hyps.map fregeFormulaToPForm, h.maxVarSucc ≤ base)
    (ss : List (GenFregeStep pformLang)) :
    (prev : List PForm) →
    genFregeStepsValid (pefExtHyps base defs ++ hyps.map fregeFormulaToPForm) stdPFormRules prev ss = true →
    (b : EFBuilder hyps (defs.map (pformMapToFrege n base defs.length))) →
    (idxMap : Nat → Nat) →
    (∀ k < prev.length, b.HasLine (idxMap k) (pformMapToFrege n base defs.length (prev.getD k PForm.bot))) →
    { r : EFBuilder hyps (defs.map (pformMapToFrege n base defs.length)) × (Nat → Nat) //
      b.lines.length ≤ r.1.lines.length ∧
      r.1.lines.length ≤ b.lines.length + ss.length * (cfSmallSchemaMax + 4) ∧
      (∀ k < (genFregeRun stdPFormRules prev ss).length,
        r.1.HasLine (r.2 k)
          (pformMapToFrege n base defs.length ((genFregeRun stdPFormRules prev ss).getD k PForm.bot))) ∧
      ((ss = [] → r = (b, idxMap)) ∧
       (ss ≠ [] → r.2 (prev.length + ss.length - 1) = r.1.lines.length - 1)) } :=
  match ss with
  | [] => fun _ _ b idxMap hMap =>
      ⟨(b, idxMap), Nat.le_refl _, by rw [List.length_nil, Nat.zero_mul, Nat.add_zero],
        hMap, ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩⟩
  | s :: ss => fun prev hval b idxMap hMap => by
      let sf : PForm := s.formula stdPFormRules
      have hv0 : s.isValid (pefExtHyps base defs ++ hyps.map fregeFormulaToPForm) stdPFormRules prev = true ∧
          genFregeStepsValid (pefExtHyps base defs ++ hyps.map fregeFormulaToPForm) stdPFormRules
            (prev ++ [sf]) ss = true :=
        (Bool.and_eq_true _ _).mp hval
      let extDefs := defs.map (pformMapToFrege n base defs.length)
      let stepRes : { b' : EFBuilder hyps extDefs //
          b.lines.length < b'.lines.length ∧
          b'.lines.length ≤ b.lines.length + (cfSmallSchemaMax + 4) ∧
          (∀ i φ, b.HasLine i φ → b'.HasLine i φ) ∧
          b'.HasLine (b'.lines.length - 1)
            (pformMapToFrege n base defs.length (toPForm (s.formula stdPFormRules))) } := by
        cases s with
        | hyp φ =>
            let φ' : PForm := φ
            have hmem : φ' ∈ pefExtHyps base defs ++ hyps.map fregeFormulaToPForm := by
              have h := hv0.1; dsimp only [GenFregeStep.isValid] at h; exact of_decide_eq_true h
            if hExt : φ' ∈ pefExtHyps base defs then
              match findExtHypIdx base defs φ' hExt with
              | ⟨(j, Dj), hjSpec⟩ =>
                have hjlt : j < defs.length := let ⟨h, _, _⟩ := hjSpec; h
                have hvF : (EFStep.extFwd j : EFStep n defs.length).isValid hyps extDefs b.lines = true := by
                  simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, extDefs, List.length_map,
                    hjlt, and_self]
                let b1 := b.push (.extFwd j) hvF
                have hvB : (EFStep.extBwd j : EFStep n defs.length).isValid hyps extDefs b1.lines = true := by
                  simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, extDefs, List.length_map,
                    hjlt, and_self]
                let b2 := b1.push (.extBwd j) hvB
                let V : FregeFormula (n + defs.length) := .var ⟨n + j, Nat.add_lt_add_left hjlt n⟩
                let D : FregeFormula (n + defs.length) := extDefs.getD j .falsum
                have hL1 : b2.HasLine (b1.lines.length - 1) (V.imp D) := by
                  have h := b1.hasLine_push_old (.extBwd j) hvB
                    (efB_hasLine_push_last b (.extFwd j) hvF)
                  simp only [EFStep.formula, hjlt, ↓reduceDIte] at h; exact h
                have hL2 : b2.HasLine (b2.lines.length - 1) (D.imp V) := by
                  have h := efB_hasLine_push_last b1 (.extBwd j) hvB
                  simp only [EFStep.formula, hjlt, ↓reduceDIte] at h; exact h
                let σ : Nat → FregeFormula (n + defs.length) := fun v => if v = 0 then V.imp D else D.imp V
                match efBPushFDeriv b2 σ cfAndIntroDeriv with
                | ⟨b3, hlt3, hup3, hold3, hL3⟩ =>
                  have hL1' := hold3 _ _ hL1; have hL2' := hold3 _ _ hL2
                  have hvM1 : (EFStep.mp (b1.lines.length - 1) (b3.lines.length - 1)).isValid
                      hyps extDefs b3.lines = true := by
                    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hL1'.1, hL3.1,
                      hL3.2, hL1'.2, pformSubstFrege, σ, ↓reduceIte, PForm.and, PForm.neg, and_self]
                  let b4 := b3.push (.mp (b1.lines.length - 1) (b3.lines.length - 1)) hvM1
                  have hL4 : b4.HasLine (b4.lines.length - 1) ((D.imp V).imp (fregeIff V D)) := by
                    have h := efB_hasLine_push_last b3 (.mp (b1.lines.length - 1) (b3.lines.length - 1)) hvM1
                    simp only [EFStep.formula, hL3.2, pformSubstFrege, σ, ↓reduceIte,
                      PForm.and, PForm.neg, fregeIff, fregeAnd, FregeFormula.neg] at h
                    exact h
                  have hL2'' : b4.HasLine (b2.lines.length - 1) (D.imp V) :=
                    b3.hasLine_push_old _ hvM1 hL2'
                  have hvM2 : (EFStep.mp (b2.lines.length - 1) (b4.lines.length - 1)).isValid
                      hyps extDefs b4.lines = true := by
                    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hL2''.1, hL4.1,
                      hL4.2, hL2''.2, and_self]
                  let b5 := b4.push (.mp (b2.lines.length - 1) (b4.lines.length - 1)) hvM2
                  have hGoalEq : fregeIff V D = pformMapToFrege n base defs.length φ' := by
                    rcases hjSpec with ⟨hjlt', hDj, hφ⟩
                    dsimp only at hjlt' hDj hφ
                    rw [hφ]
                    have hV : pformMapToFrege n base defs.length (PForm.var (base + j)) = V := by
                      dsimp only [pformMapToFrege]
                      have h1 : ¬ (base + j < base ∧ base + j < n) :=
                        fun hc => Nat.not_lt_of_ge (Nat.le_add_right base j) hc.1
                      have h2 : base ≤ base + j ∧ base + j < base + defs.length :=
                        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hjlt' base⟩
                      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
                    have hD : pformMapToFrege n base defs.length Dj = D := by
                      have hmlt : j < (defs.map (pformMapToFrege n base defs.length)).length := by
                        rw [List.length_map]; exact hjlt'
                      simp only [D, extDefs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt,
                        Option.getD_some, List.getElem_map, hDj]
                    have hImpM : ∀ a b, pformMapToFrege n base defs.length (a.imp b) =
                        (pformMapToFrege n base defs.length a).imp
                          (pformMapToFrege n base defs.length b) := fun _ _ => rfl
                    have hBotM : pformMapToFrege n base defs.length PForm.bot = .falsum := rfl
                    simp only [PForm.iff, PForm.and, PForm.neg, hImpM, hBotM, hV, hD,
                      fregeIff, fregeAnd, FregeFormula.neg]
                  have hlt1 : b.lines.length < b1.lines.length := by
                    change b.lines.length < (b.lines ++ [_]).length
                    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
                  have hlt2 : b1.lines.length < b2.lines.length := by
                    change b1.lines.length < (b1.lines ++ [_]).length
                    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
                  have hlt4 : b3.lines.length < b4.lines.length := by
                    change b3.lines.length < (b3.lines ++ [_]).length
                    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
                  have hlt5 : b4.lines.length < b5.lines.length := by
                    change b4.lines.length < (b4.lines ++ [_]).length
                    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
                  exact ⟨b5,
                    Nat.lt_trans hlt1 (Nat.lt_trans hlt2 (Nat.lt_trans hlt3 (Nat.lt_trans hlt4 hlt5))),
                    by
                      have h5 : b5.lines.length = b4.lines.length + 1 := by
                        change (b4.lines ++ [_]).length = b4.lines.length + 1
                        rw [List.length_append, List.length_singleton]
                      have h4 : b4.lines.length = b3.lines.length + 1 := by
                        change (b3.lines ++ [_]).length = b3.lines.length + 1
                        rw [List.length_append, List.length_singleton]
                      have h12 : b2.lines.length = b.lines.length + 2 := by
                        change ((b.lines ++ [_]) ++ [_]).length = b.lines.length + 2
                        simp only [List.length_append, List.length_singleton]
                      have hT := cfAndIntro_le
                      have h3' : b3.lines.length ≤ b.lines.length + (cfSmallSchemaMax + 2) := by
                        rw [h12] at hup3; omega
                      omega,
                    fun _ _ hi => b4.hasLine_push_old _ hvM2 (b3.hasLine_push_old _ hvM1
                      (hold3 _ _ (b1.hasLine_push_old _ hvB (b.hasLine_push_old _ hvF hi)))),
                    by
                      have h := efB_hasLine_push_last b4 (.mp (b2.lines.length - 1) (b4.lines.length - 1)) hvM2
                      simp only [EFStep.formula, hL4.2] at h
                      change b5.HasLine (b5.lines.length - 1) (pformMapToFrege n base defs.length φ')
                      rw [← hGoalEq]; exact h⟩
            else
              have hH : φ' ∈ hyps.map fregeFormulaToPForm := (List.mem_append.mp hmem).resolve_left hExt
              match findHypOrig hyps φ' hH with
              | ⟨ψ, hψm, hψf⟩ =>
                have hvH : (EFStep.hyp ψ : EFStep n defs.length).isValid hyps extDefs b.lines = true :=
                  decide_eq_true hψm
                let b1 := b.push (.hyp ψ) hvH
                have hEq : liftFormula defs.length ψ = pformMapToFrege n base defs.length φ' := by
                  rw [← hψf]
                  exact (pformMapToFrege_frege ψ (hψf.symm ▸ hHypsLt φ' hH)).symm
                exact ⟨b1, efB_push_lines_lt b _ hvH,
                  by rw [efB_push_lines_eq b _ hvH]; exact Nat.add_le_add_left (by decide) _,
                  fun _ _ hi => b.hasLine_push_old _ hvH hi,
                  by have h := efB_hasLine_push_last b (.hyp ψ) hvH
                     simp only [EFStep.formula] at h
                     change b1.HasLine (b1.lines.length - 1) (pformMapToFrege n base defs.length φ')
                     rw [← hEq]; exact h⟩
        | rule idx prems σ =>
            dsimp only [GenFregeStep.isValid] at hv0
            match idx with
            | 0 =>
                have h0lt : 0 < stdPFormRules.length := by decide
                have hsf : toPForm ((GenFregeStep.rule 0 prems σ).formula stdPFormRules) =
                    (σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 0)) := by
                  dsimp only [toPForm, GenFregeStep.formula]; simp only [h0lt, ↓reduceDIte]; rfl
                let b1 := b.push (.axK (pformMapToFrege n base defs.length (σ 0))
                  (pformMapToFrege n base defs.length (σ 1))) rfl
                exact ⟨b1, efB_push_lines_lt b _ rfl,
                  by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (by decide) _,
                  fun _ _ hi => b.hasLine_push_old _ rfl hi,
                  by change b1.HasLine (b1.lines.length - 1)
                       (pformMapToFrege n base defs.length
                         (toPForm ((GenFregeStep.rule 0 prems σ).formula stdPFormRules)))
                     rw [hsf]; exact efB_hasLine_push_last b _ rfl⟩
            | 1 =>
                have h1lt : 1 < stdPFormRules.length := by decide
                have hsf : toPForm ((GenFregeStep.rule 1 prems σ).formula stdPFormRules) =
                    ((σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 2))).imp
                      (((σ 0 : PForm).imp (σ 1)).imp ((σ 0 : PForm).imp (σ 2))) := by
                  dsimp only [toPForm, GenFregeStep.formula]; simp only [h1lt, ↓reduceDIte]; rfl
                let b1 := b.push (.axS (pformMapToFrege n base defs.length (σ 0))
                  (pformMapToFrege n base defs.length (σ 1))
                  (pformMapToFrege n base defs.length (σ 2))) rfl
                exact ⟨b1, efB_push_lines_lt b _ rfl,
                  by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (by decide) _,
                  fun _ _ hi => b.hasLine_push_old _ rfl hi,
                  by change b1.HasLine (b1.lines.length - 1)
                       (pformMapToFrege n base defs.length
                         (toPForm ((GenFregeStep.rule 1 prems σ).formula stdPFormRules)))
                     rw [hsf]; exact efB_hasLine_push_last b _ rfl⟩
            | 2 =>
                have h2lt : 2 < stdPFormRules.length := by decide
                have hsf : toPForm ((GenFregeStep.rule 2 prems σ).formula stdPFormRules) =
                    (σ 0 : PForm).neg.neg.imp (σ 0) := by
                  dsimp only [toPForm, GenFregeStep.formula]; simp only [h2lt, ↓reduceDIte]; rfl
                let b1 := b.push (.axDN (pformMapToFrege n base defs.length (σ 0))) rfl
                exact ⟨b1, efB_push_lines_lt b _ rfl,
                  by rw [efB_push_lines_eq b _ rfl]; exact Nat.add_le_add_left (by decide) _,
                  fun _ _ hi => b.hasLine_push_old _ rfl hi,
                  by change b1.HasLine (b1.lines.length - 1)
                       (pformMapToFrege n base defs.length
                         (toPForm ((GenFregeStep.rule 2 prems σ).formula stdPFormRules)))
                     rw [hsf]; exact efB_hasLine_push_last b _ rfl⟩
            | 3 =>
                have h3lt : 3 < stdPFormRules.length := by decide
                match prems with
                | [p0, p1] =>
                    have h := hv0.1
                    simp only [h3lt, ↓reduceDIte] at h
                    simp only [stdPFormRules, List.length_cons, List.length_nil,
                      List.getElem_cons_succ, List.getElem_cons_zero,
                      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, pformLang, PForm.subst] at h
                    have hm0 := hMap p0 (of_decide_eq_true h.2.1.1)
                    have hm1 := hMap p1 (of_decide_eq_true h.2.2.1)
                    have hEq0 : prev.getD p0 PForm.bot = (σ 0 : PForm).imp (σ 1) :=
                      of_decide_eq_true (p := prev.getD p0 PForm.bot = (σ 0 : PForm).imp (σ 1)) h.2.1.2
                    have hEq1 : prev.getD p1 PForm.bot = toPForm (σ 0) :=
                      of_decide_eq_true (p := prev.getD p1 PForm.bot = toPForm (σ 0)) h.2.2.2
                    rw [hEq0] at hm0
                    rw [hEq1] at hm1
                    have hvM : (EFStep.mp (idxMap p1) (idxMap p0) : EFStep n defs.length).isValid
                        hyps extDefs b.lines = true := by
                      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hm1.1, hm0.1,
                        hm0.2, hm1.2, pformMapToFrege, toPForm, and_self]
                    have hsf : toPForm ((GenFregeStep.rule 3 [p0, p1] σ).formula stdPFormRules) =
                        (σ 1 : PForm) := by
                      dsimp only [toPForm, GenFregeStep.formula]; simp only [h3lt, ↓reduceDIte]; rfl
                    let b1 := b.push (.mp (idxMap p1) (idxMap p0)) hvM
                    exact ⟨b1, efB_push_lines_lt b _ hvM,
                      by rw [efB_push_lines_eq b _ hvM]; exact Nat.add_le_add_left (by decide) _,
                      fun _ _ hi => b.hasLine_push_old _ hvM hi,
                      by have hl := efB_hasLine_push_last b (.mp (idxMap p1) (idxMap p0)) hvM
                         simp only [EFStep.formula, hm0.2, pformMapToFrege] at hl
                         change b1.HasLine (b1.lines.length - 1)
                           (pformMapToFrege n base defs.length
                             (toPForm ((GenFregeStep.rule 3 [p0, p1] σ).formula stdPFormRules)))
                         rw [hsf]; exact hl⟩
                | [] | [_] | _ :: _ :: _ :: _ =>
                    have h := hv0.1
                    simp only [h3lt, ↓reduceDIte] at h
                    simp only [stdPFormRules, List.length_cons, List.length_nil,
                      List.getElem_cons_succ, List.getElem_cons_zero, Bool.and_eq_true,
                      decide_eq_true_eq] at h
                    exact False.elim (by cases h.1)
            | m + 4 =>
                have h := hv0.1
                have hnot : ¬ (m + 4 < stdPFormRules.length) := by
                  simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
                simp only [hnot, ↓reduceDIte] at h; cases h
      let idx1 := stepRes.1.lines.length - 1
      let idxMap1 : Nat → Nat := fun k => if k = prev.length then idx1 else idxMap k
      have hMap1 : ∀ k < (prev ++ [sf]).length,
          stepRes.1.HasLine (idxMap1 k)
            (pformMapToFrege n base defs.length ((prev ++ [sf]).getD k PForm.bot)) :=
        fun k hk => by
          rw [List.length_append, List.length_singleton] at hk
          dsimp only [idxMap1]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hne : k ≠ prev.length := Nat.ne_of_lt hlt
            simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [← List.getD_eq_getElem?_getD]
            exact stepRes.2.2.2.1 _ _ (hMap k hlt)
          · simp only [↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact stepRes.2.2.2.2
      match pefToEFReplayLoop hyps defs hHypsLt ss
          (prev ++ [sf]) hv0.2 stepRes.1 idxMap1 hMap1 with
      | ⟨(b2, idxMap2), hle2, hup2, hMap2, hNil2, hLast2⟩ =>
        exact ⟨(b2, idxMap2), Nat.le_trans (Nat.le_of_lt stepRes.2.1) hle2,
          cf_le_add2 stepRes.2.2.1 hup2 (by
            rw [List.length_cons, Nat.succ_mul ss.length, Nat.add_comm]),
          hMap2,
          ⟨fun h => False.elim (List.cons_ne_nil _ _ h),
           fun _ => by
             cases ss with
             | nil =>
                 have heq := hNil2 rfl
                 have hb : b2 = stepRes.1 := congrArg Prod.fst heq
                 have him : idxMap2 = idxMap1 := congrArg Prod.snd heq
                 subst hb; subst him
                 simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
                   idxMap1, ↓reduceIte]; rfl
             | cons s' ss' =>
                 have hidx : prev.length + (s :: s' :: ss').length - 1 =
                     (prev ++ [sf]).length + (s' :: ss').length - 1 := by
                   rw [List.length_append, List.length_singleton, List.length_cons, List.length_cons]
                   omega
                 rw [hidx]; exact hLast2 (List.cons_ne_nil _ _)⟩⟩
termination_by structural ss

/-- Constant linear factor for translating `PEFDeriv` back into `ExtendedFregeTFNPWitnessing.EFDeriv`. -/
def pefToEFConst : Nat :=
  cfSmallSchemaMax + 5

private def pefDerivToEFDerivWithBound {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : PEFDeriv (hyps.map fregeFormulaToPForm) (fregeFormulaToPForm goal)) :
    { π' : EFDeriv hyps goal // π'.size ≤ pefToEFConst * (π.proofSize + 1) } := by
  let extDefs := π.defs.map (pformMapToFrege n π.base π.defs.length)
  have hExtLen : extDefs.length = π.defs.length := List.length_map _
  have hExtVal : extDefsValid n π.defs.length 0 extDefs = true :=
    extDefsValid_pformMapToFrege 0 π.defs (by rw [Nat.zero_add])
      (by rw [Nat.add_zero]; exact π.extValid)
  let b0 := EFBuilder.empty hyps extDefs
  match pefToEFReplayLoop hyps π.defs π.hyps_lt π.proof.steps [] π.proof.valid b0 (fun _ => 0)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) with
  | ⟨(bF, idxF), _, hupF, hMapF, _, hLastF⟩ =>
    dsimp only at hupF hMapF hLastF
    have hsPos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
    have hLastLt : π.proof.steps.length - 1 < (genFregeRun stdPFormRules [] π.proof.steps).length := by
      rw [genFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hsPos Nat.one_pos
    have hLastM := hMapF (π.proof.steps.length - 1) hLastLt
    have hLastEq := hLastF π.proof.nonempty
    simp only [List.length_nil, Nat.zero_add] at hLastEq
    have hNe : bF.steps ≠ [] := fun h => by
      have hlt := hLastM.1; rw [bF.lines_length, h] at hlt; exact Nat.not_lt_zero _ hlt
    have hLastLine : bF.HasLine (bF.lines.length - 1) (liftFormula π.defs.length goal) := by
      rw [hLastEq] at hLastM
      have h1 : (genFregeRun stdPFormRules [] π.proof.steps).getD (π.proof.steps.length - 1) PForm.bot =
          fregeFormulaToPForm goal := π.proof.last_eq
      have h2 := Eq.mp (congrArg
        (fun x => bF.HasLine (bF.lines.length - 1) (pformMapToFrege n π.base π.defs.length x)) h1) hLastM
      rwa [pformMapToFrege_frege goal π.goal_lt] at h2
    let π' : EFDeriv hyps goal := bF.toDeriv hExtLen hExtVal hNe hLastLine
    refine ⟨π', ?_⟩
    have hDefsLe : π.defs.length ≤ π.proofSize :=
      Nat.le_trans (list_length_le_listFormSize π.defs)
        (Nat.le_trans (listFormSize_defs_le_pefExtHyps π.base π.defs) (Nat.le_add_right _ _))
    have hStepsLe : π.proof.steps.length ≤ π.proofSize := by
      have h1 : π.proof.steps.length = (genFregeRun stdPFormRules [] π.proof.steps).length := by
        rw [genFregeRun_length, List.length_nil, Nat.zero_add]
      have h2 : (genFregeRun stdPFormRules [] π.proof.steps).length ≤ π.proof.proofSize :=
        list_length_le_listFormSize (genFregeRun stdPFormRules [] π.proof.steps)
      exact Nat.le_trans (Nat.le_of_eq h1) (Nat.le_trans h2 (Nat.le_add_left _ _))
    have hRepLen : bF.steps.length ≤ π.proof.steps.length * (cfSmallSchemaMax + 4) := by
      rw [← bF.lines_length]
      simp only [b0, EFBuilder.empty, List.length_nil, Nat.zero_add] at hupF; exact hupF
    dsimp only [EFDeriv.size, π', EFBuilder.toDeriv]
    have h1 : π.defs.length + bF.steps.length ≤
        π.proofSize + π.proofSize * (cfSmallSchemaMax + 4) :=
      Nat.add_le_add hDefsLe (Nat.le_trans hRepLen (Nat.mul_le_mul_right _ hStepsLe))
    have h2 : π.proofSize + π.proofSize * (cfSmallSchemaMax + 4) ≤ pefToEFConst * (π.proofSize + 1) := by
      have h3 : (1 + (cfSmallSchemaMax + 4)) * π.proofSize ≤ pefToEFConst * (π.proofSize + 1) :=
        Nat.mul_le_mul (by dsimp only [pefToEFConst]; omega) (Nat.le_succ _)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (cfSmallSchemaMax + 4)] at h3; exact h3
    exact Nat.le_trans h1 h2

/-- Compile any `PEFDeriv` over translated `FregeFormula n`s back into
`ExtendedFregeTFNPWitnessing.EFDeriv` with linear step-size bound. -/
def pefDerivToEFDeriv {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : PEFDeriv (hyps.map fregeFormulaToPForm) (fregeFormulaToPForm goal)) : EFDeriv hyps goal :=
  (pefDerivToEFDerivWithBound π).1

/-- Linear step-size bound for `pefDerivToEFDeriv`:
`(pefDerivToEFDeriv π).size ≤ pefToEFConst * (π.proofSize + 1)`. -/
theorem pefDerivToEFDeriv_size {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : PEFDeriv (hyps.map fregeFormulaToPForm) (fregeFormulaToPForm goal)) :
    (pefDerivToEFDeriv π).size ≤ pefToEFConst * (π.proofSize + 1) :=
  (pefDerivToEFDerivWithBound π).2

private def pefNegToRefut {F : PForm} (π : PEFDeriv [] F.neg) : PEFDeriv [F] PForm.bot := by
  have hFlt : F.maxVarSucc ≤ π.base := by
    have h := π.goal_lt; simp only [PForm.neg, PForm.maxVarSucc, Nat.max_le] at h; exact h.1
  let hyps' : List pformLang.Form := (pefExtHyps π.base π.defs ++ [F] : List PForm)
  have hWeak : genFregeStepsValid hyps' stdPFormRules [] π.proof.steps = true := by
    have haux : ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
        genFregeStepsValid (pefExtHyps π.base π.defs ++ []) stdPFormRules prev ss = true →
        genFregeStepsValid hyps' stdPFormRules prev ss = true := by
      intro ss
      induction ss with
      | nil => intro _ _; rfl
      | cons s rest ih =>
          intro prev hv
          simp only [genFregeStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih _ hv.2⟩
          cases s with
          | hyp φ =>
              dsimp only [GenFregeStep.isValid] at hv ⊢
              apply decide_eq_true
              rcases List.mem_append.mp (@of_decide_eq_true _ _ hv.1) with hL | hR
              · exact List.mem_append_left [F] hL
              · cases hR
          | rule idx prems σ => exact hv.1
    exact haux π.proof.steps [] π.proof.valid
  let k := π.proof.steps.length
  have hkPos : 0 < k := List.length_pos_of_ne_nil π.proof.nonempty
  let F' : pformLang.Form := F
  let bot' : pformLang.Form := PForm.bot
  let sHyp : GenFregeStep pformLang := .hyp F'
  let sMP : GenFregeStep pformLang := .rule 3 [k - 1, k] (fun v => if v = 0 then F' else bot')
  let runs : List pformLang.Form := genFregeRun stdPFormRules [] π.proof.steps
  have hPrevLen : runs.length = k :=
    (genFregeRun_length stdPFormRules ([] : List pformLang.Form) π.proof.steps).trans
      (by simp only [List.length_nil, Nat.zero_add]; rfl)
  have hLast : runs.getD (k - 1) pformLang.botForm = F.imp PForm.bot := π.proof.last_eq
  have hValidExt : genFregeStepsValid hyps' stdPFormRules runs [sHyp, sMP] = true := by
    simp only [genFregeStepsValid, Bool.and_eq_true, Bool.and_true]
    refine ⟨by
      dsimp only [sHyp, GenFregeStep.isValid]
      apply decide_eq_true
      exact List.mem_append_right _ List.mem_cons_self, ?_⟩
    have h3lt : 3 < stdPFormRules.length := by decide
    dsimp only [sMP, sHyp, GenFregeStep.isValid, GenFregeStep.formula]
    simp only [h3lt, ↓reduceDIte]
    simp only [stdPFormRules, List.length_cons, List.length_nil, List.getElem_cons_succ,
      List.getElem_cons_zero, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, pformLang, PForm.subst, ↓reduceIte,
      Nat.one_ne_zero]
    have hlt1 : k - 1 < (runs ++ [F']).length := by
      rw [List.length_append, List.length_singleton, hPrevLen]
      exact Nat.lt_succ_of_lt (Nat.sub_lt hkPos Nat.one_pos)
    have hlt2 : k < (runs ++ [F']).length := by
      rw [List.length_append, List.length_singleton, hPrevLen]; exact Nat.lt_succ_self k
    have hg1 : (runs ++ [F']).getD (k - 1) pformLang.botForm = F.imp PForm.bot := by
      have hlt0 : k - 1 < runs.length := by rw [hPrevLen]; exact Nat.sub_lt hkPos Nat.one_pos
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt0]
      rw [← List.getD_eq_getElem?_getD]; exact hLast
    have hg2 : (runs ++ [F']).getD k pformLang.botForm = F' := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hPrevLen),
        hPrevLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact ⟨trivial, ⟨decide_eq_true hlt1, hg1⟩, ⟨decide_eq_true hlt2, hg2⟩⟩
  let steps' := π.proof.steps ++ [sHyp, sMP]
  have hLastBot : (genFregeRun stdPFormRules [] steps').getD (steps'.length - 1) pformLang.botForm =
      PForm.bot := by
    have hrun : genFregeRun stdPFormRules [] steps' = (runs ++ [F']) ++ [bot'] := by
      dsimp only [steps', runs]; rw [genFregeRun_append]; rfl
    have hlen : steps'.length - 1 = (runs ++ [F']).length := by
      simp only [steps', List.length_append, List.length_cons, List.length_nil, hPrevLen]; omega
    rw [hrun, hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact
    { base := π.base
      defs := π.defs
      hyps_lt := fun h hm => by rw [List.mem_singleton.mp hm]; exact hFlt
      goal_lt := Nat.zero_le _
      extValid := π.extValid
      proof :=
        { steps := steps'
          valid :=
            (genFregeStepsValid_append hyps' stdPFormRules ([] : List pformLang.Form)
              π.proof.steps [sHyp, sMP]).trans (by rw [hWeak, Bool.true_and]; exact hValidExt)
          nonempty := fun h => by
            have := congrArg List.length h
            simp only [steps', List.length_append, List.length_cons, List.length_nil] at this; omega
          last_eq := hLastBot } }

/-- Every `PEFDeriv` refutation of `formulaToFrege f` compiles to a witness accepted by
`ExtendedFregeTFNPWitnessing.efRefutationVerifier`. -/
theorem pefDeriv_accepted_by_efRefutationVerifier {n : Nat} (f : Formula n)
    (π : PEFDeriv [fregeFormulaToPForm (formulaToFrege f)] PForm.bot) :
    efRefutationVerifier.accepts (SATCertificate.encodeFormula f)
      (encodeEFDerivWord (pefDerivToEFDeriv (hyps := [formulaToFrege f]) (goal := .falsum) π)) = true :=
  efDeriv_accepted_by_efRefutationVerifier f (pefDerivToEFDeriv (hyps := [formulaToFrege f]) (goal := .falsum) π)

/-- Every closed Substitution Frege proof `SFDeriv` of `¬f` compiles constructively into an
Extended Frege certificate accepted by `efRefutationVerifier`. -/
theorem sfDeriv_accepted_by_efRefutationVerifier {n : Nat} (f : Formula n)
    (π : SFDeriv (fregeFormulaToPForm (formulaToFrege f)).neg) :
    ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
      efRefutationVerifier.accepts (SATCertificate.encodeFormula f) w = true :=
  let πef := pefNegToRefut (sfToEF π)
  ⟨encodeEFDerivWord (pefDerivToEFDeriv (hyps := [formulaToFrege f]) (goal := .falsum) πef),
    pefDeriv_accepted_by_efRefutationVerifier f πef⟩

/-- Every closed Circuit Frege proof `CFDeriv` of `¬f` compiles constructively into an
Extended Frege certificate accepted by `efRefutationVerifier`. -/
theorem cfDeriv_accepted_by_efRefutationVerifier {n : Nat} (f : Formula n)
    (π : CFDeriv (fregeFormulaToPForm (formulaToFrege f)).neg) :
    ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
      efRefutationVerifier.accepts (SATCertificate.encodeFormula f) w = true :=
  let πef := pefNegToRefut (cfToEF π)
  ⟨encodeEFDerivWord (pefDerivToEFDeriv (hyps := [formulaToFrege f]) (goal := .falsum) πef),
    pefDeriv_accepted_by_efRefutationVerifier f πef⟩

/-! ## Section 4: Polynomial-Boundedness Equivalences and Grand Synthesis -/

/-- **Polynomial Boundedness of `EF` ↔ `SF` ↔ `SF₀₁` (`[propext, Quot.sound]`):**
Extended Frege has polynomial-size proofs on a family of tautologies if and only if
Substitution Frege does, if and only if `0/1`-Substitution Frege does. -/
theorem ef_poly_bounded_iff_sf_poly_bounded (F : Nat → PForm) :
    ((∃ c d : Nat, ∀ n, ∃ π : PEFDeriv [] (F n), π.proofSize ≤ c * (n + 1) ^ d) ↔
     (∃ c d : Nat, ∀ n, ∃ π : SFDeriv (F n), π.proofSize ≤ c * (n + 1) ^ d)) ∧
    ((∃ c d : Nat, ∀ n, ∃ π : PEFDeriv [] (F n), π.proofSize ≤ c * (n + 1) ^ d) ↔
     (∃ c d : Nat, ∀ n, ∃ π : SF01Deriv (F n), π.proofSize ≤ c * (n + 1) ^ d)) := by
  have hPowSucc : ∀ (a n d k : Nat),
      (a * (n + 1) ^ d + 1) ^ k ≤ (a + 1) ^ k * (n + 1) ^ (d * k) := fun a n d k => by
    have hb1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have h1 : a * (n + 1) ^ d + 1 ≤ (a + 1) * (n + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hb1 _
    have h2 := Nat.pow_le_pow_left h1 k
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2; exact h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, d, h⟩
    refine ⟨cookReckhowEFToSFConst * (c + 1) ^ 3, d * 3, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨sf01ToSF (efToSF01 π), ?_⟩
    have h1 := sf_p_simulates_ef π
    have h2 := Nat.mul_le_mul_left cookReckhowEFToSFConst
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hπ 1) 3) (hPowSucc c n d 3))
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  · rintro ⟨c, d, h⟩
    refine ⟨sfToEFConst * (c + 1) ^ 4, d * 4, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨sfToEF π, ?_⟩
    have h1 := ef_p_simulates_sf π
    have h2 := Nat.mul_le_mul_left sfToEFConst
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hπ 1) 4) (hPowSucc c n d 4))
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  · rintro ⟨c, d, h⟩
    refine ⟨cookReckhowEFToSFConst * (c + 1) ^ 3, d * 3, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨efToSF01 π, ?_⟩
    have h1 := sf01_p_simulates_ef π
    have h2 := Nat.mul_le_mul_left cookReckhowEFToSFConst
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hπ 1) 3) (hPowSucc c n d 3))
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  · rintro ⟨c, d, h⟩
    refine ⟨sfToEFConst * (c + 1) ^ 4, d * 4, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨sfToEF (sf01ToSF π), ?_⟩
    have h1 := ef_p_simulates_sf (sf01ToSF π)
    rw [sf01ToSF_proofSize] at h1
    have h2 := Nat.mul_le_mul_left sfToEFConst
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hπ 1) 4) (hPowSucc c n d 4))
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2

/-- **Polynomial Boundedness of `EF` ↔ `CF` (`[propext, Quot.sound]`):**
for any polynomially sized formula family `F : Nat → PForm`, Extended Frege has polynomial-size
proofs of `F` if and only if Circuit Frege does. -/
theorem ef_poly_bounded_iff_cf_poly_bounded (F : Nat → PForm)
    (hF : ∃ cF dF : Nat, ∀ n, (F n).formSize ≤ cF * (n + 1) ^ dF) :
    (∃ c d : Nat, ∀ n, ∃ π : PEFDeriv [] (F n), π.proofSize ≤ c * (n + 1) ^ d) ↔
    (∃ c d : Nat, ∀ n, ∃ π : CFDeriv (F n), π.proofSize ≤ c * (n + 1) ^ d) := by
  have hPowSucc : ∀ (a n d k : Nat),
      (a * (n + 1) ^ d + 1) ^ k ≤ (a + 1) ^ k * (n + 1) ^ (d * k) := fun a n d k => by
    have hb1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have h1 : a * (n + 1) ^ d + 1 ≤ (a + 1) * (n + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hb1 _
    have h2 := Nat.pow_le_pow_left h1 k
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2; exact h2
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨efToCFConst * (c + 1), d, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨efToCF π, ?_⟩
    have h1 := cf_p_simulates_ef π
    have hb1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have h2 : π.proofSize + 1 ≤ (c + 1) * (n + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hπ hb1
    have h3 := Nat.mul_le_mul_left efToCFConst h2
    rw [← Nat.mul_assoc] at h3
    exact Nat.le_trans h1 h3
  · rintro ⟨c, d, h⟩
    rcases hF with ⟨cF, dF, hFs⟩
    let D := max d dF
    refine ⟨cfToEFConst * (c + cF + 1) ^ 2, D * 2, fun n => ?_⟩
    rcases h n with ⟨π, hπ⟩
    refine ⟨cfToEF π, ?_⟩
    have h1 := ef_p_simulates_cf π
    have hpow1 : (n + 1) ^ d ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have hpow2 : (n + 1) ^ dF ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
    have hsum : π.proofSize + (F n).formSize + 1 ≤ (c + cF) * (n + 1) ^ D + 1 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.le_trans hπ (Nat.mul_le_mul_left c hpow1))
        (Nat.le_trans (hFs n) (Nat.mul_le_mul_left cF hpow2))) 1
    have h2 := Nat.mul_le_mul_left cfToEFConst
      (Nat.le_trans (Nat.pow_le_pow_left hsum 2) (hPowSucc (c + cF) n D 2))
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2

/-- **Grand Propositional Proof-System Equivalence Synthesis:**
unites Cook–Reckhow (1979) Frege rule-set `p`-invariance, Boolean basis `p`-equivalence
(`{var, bot, imp} ≡_p {¬, ∧, ∨}` and `{NAND}` downward simulation), Cook–Reckhow Theorem 4.10 +
Dowd (1985) / Krajíček–Pudlák (1989) `EF ≡_p SF₀₁ ≡_p SF`, Krajíček (`arXiv:2606.13367v2`)
`EF ≡_p CF` (all core simulations strictly `[propext, Quot.sound]`), and constructive
`efRefutationVerifier` acceptance for `PEF`, `SF`, and `CF` (via upstream
`ExtendedFregeTFNPWitnessing.efDeriv_accepted_by_efRefutationVerifier`). -/
theorem frege_ef_sf_cf_grand_equivalence :
    (∀ {L : FormulaLang} (S₁ S₂ : GenFregeSystem L) {hyps : List L.Form} {goal : L.Form}
        (π : GenFregeDeriv S₁.rules hyps goal),
      (translateGenFrege S₁ S₂ π).proofLines ≤ (translationLineFactor S₁ S₂ + 1) * π.proofLines ∧
      (translateGenFrege S₁ S₂ π).proofSize ≤
        (cookReckhowRuleSimConst S₁ S₂ + 1) * maxRulePremises S₁ * (π.proofSize + 1) ^ 2) ∧
    (∀ (S_p : GenFregeSystem pformLang) (S_nao : GenFregeSystem negAndOrLang),
      (∀ {hyps : List PForm} {goal : PForm} (π : GenFregeDeriv S_p.rules hyps goal),
        ∃ π' : GenFregeDeriv S_nao.rules (hyps.map pFormToNegAndOr) (pFormToNegAndOr goal),
          π'.proofSize ≤
            (cookReckhowRuleSimConst stdNegAndOrFrege S_nao + 1) * maxRulePremises stdNegAndOrFrege *
              (4 * (cookReckhowRuleSimConst S_p stdPFormFrege + 1) * maxRulePremises S_p *
                (π.proofSize + 1) ^ 2 + 1) ^ 2) ∧
      (∀ {hyps : List NegAndOrForm} {goal : NegAndOrForm} (π : GenFregeDeriv S_nao.rules hyps goal),
        ∃ π' : GenFregeDeriv S_p.rules (hyps.map negAndOrToPForm) (negAndOrToPForm goal),
          π'.proofSize ≤
            (cookReckhowRuleSimConst (crossMidSystem negAndOrToPForm negAndOrToPForm_eval S_nao S_p)
              S_p + 1) *
              maxRulePremises (crossMidSystem negAndOrToPForm negAndOrToPForm_eval S_nao S_p) *
              (5 * π.proofSize + 1) ^ 2)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : SFDeriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : SF01Deriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SF01Deriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : CFDeriv goal, π'.proofSize ≤ efToCFConst * (π.proofSize + 1)) ∧
      (∀ {goal : PForm} (π : CFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2)) ∧
    (∀ {n : Nat} (f : Formula n),
      (∀ _ : SFDeriv (fregeFormulaToPForm (formulaToFrege f)).neg,
        ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
          efRefutationVerifier.accepts (SATCertificate.encodeFormula f) w = true) ∧
      (∀ _ : CFDeriv (fregeFormulaToPForm (formulaToFrege f)).neg,
        ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
          efRefutationVerifier.accepts (SATCertificate.encodeFormula f) w = true)) :=
  ⟨fun {_} S₁ S₂ {_} {_} π => cook_reckhow_frege_p_simulation S₁ S₂ π,
   fun S_p S_nao => basisNegAndOr_frege_p_equiv S_p S_nao,
   ef_p_equiv_sf,
   ef_p_equiv_sf01,
   ef_p_equivalent_cf,
   fun f => ⟨sfDeriv_accepted_by_efRefutationVerifier f, cfDeriv_accepted_by_efRefutationVerifier f⟩⟩

end PNP.ExtendedAndSubstitutionFrege
