/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HrubesTzameretArithProofCore
import PNP.HrubesTzameretMatrixInverseCore
import PNP.HrubesTzameretDetIdentitiesProofs
import PNP.MatrixProofComplexityAtlas
import PNP.NonCommutativeFormulaIPSAndEFSim
import PNP.AlgebraicFormulaVsMonomialGrandAtlas

/-!
# Grand Atlas: Hrubeš–Tzameret Determinant Identities, `P_c`/`P_f`, & `𝔽₂`/Non-Commutative Bridges

Integrates `HrubesTzameretArithProofCore`, `HrubesTzameretMatrixInverseCore`, and
`HrubesTzameretDetIdentitiesProofs` with `BerkowitzNC2DeterminantCore`,
`MatrixProofComplexityAtlas`, `NonCommutativeFormulaIPSAndEFSim`, and
`AlgebraicFormulaVsMonomialGrandAtlas`:

1. **Propositional `𝔽₂` Consequences (`Section 1`):**
   - Sound parity translation `algFormulaZMod2ToFrege` (`+ ↦ ⊕`, `* ↦ ∧`), linear-step
     compilation of `PFProof (ZMod 2)` into zero-extension `Frege` (`pfProofZMod2ToFrege`),
     `O(log² n)`-depth `P_c(𝔽₂)` to `n^{O(log n)}` extension-free `Frege` compilation
     (`pcProofZMod2_log2Sq_to_frege`), and `f2_hard_matrix_identities_consequences` uniting
     `IPS_{𝔽₂}`, `ER`, `EF`, `AC⁰`-Frege/`DAGRes` lower bounds, and
     `MatrixInverseFregeOpenFrontier` (`matInv_frege_compiles_to_nc1_frege`).
2. **Master Grand Atlas (`Section 2`):**
   - `hrubesTzameret_determinant_identities_grand_atlas` uniting syntactic `P_c(R)`/`P_f(R)`
     soundness, `det(AB) = det(A)det(B)`, Laplace & `A·adj(A) = det(A)I`, division-free
     `HM2 + HM4 → HM1` (`[CommRing R]`), characteristic-zero trace-log integration
     (`[Field F] [CharZero F]`), `MatrixProofComplexityAtlas`, `NCFormula-ExtIPS_F` / `NCFormula-IPS_F`,
     and `algebraic_formula_vs_monomial_grand_atlas`.
-/

namespace PNP.DeterminantIdentitiesProofAtlas

open scoped BigOperators
open PNP.HrubesTzameretArithProofCore
open PNP.HrubesTzameretMatrixInverseCore
open PNP.HrubesTzameretDetIdentitiesProofs
open PNP.MatrixProofComplexityAtlas
open PNP.BerkowitzNC2Determinant
open PNP.IdealProofSystem
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BussFregePHP hiding BForm
open PNP.ExtendedResAndPR hiding liftLit liftClause liftCNF
open PNP.AC0FregePHPLowerBound
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.AlgebraicEquationalFrege
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesIPSAndLA
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: Propositional `𝔽₂` Consequences (`P_f(𝔽₂) → Frege`, `EF`, `IPS_{𝔽₂}`) -/

/-- Parity XOR connective `φ ⊕ ψ := ¬(φ ↔ ψ)` in `FregeFormula`. -/
def fregeXor {n : Nat} (φ ψ : FregeFormula n) : FregeFormula n := (fregeIff φ ψ).neg

/-- Evaluation of `fregeXor φ ψ`: `true` iff `φ.eval a ≠ ψ.eval a`. -/
@[simp] theorem fregeXor_eval {n : Nat} (φ ψ : FregeFormula n) (a : Assignment n) :
    (fregeXor φ ψ).eval a = (φ.eval a != ψ.eval a) := by
  dsimp only [fregeXor, FregeFormula.neg, FregeFormula.eval]; rw [fregeIff_eval]
  cases φ.eval a <;> cases ψ.eval a <;> rfl

/-- Compile an `AlgFormula (ZMod 2) n` into a propositional `FregeFormula n` (`+ ↦ ⊕`, `* ↦ ∧`,
`-f ↦ f`, `0 ↦ ⊥`, `1 ↦ ⊤`). -/
def algFormulaZMod2ToFrege {n : Nat} : AlgFormula (ZMod 2) n → FregeFormula n
  | .const c => if c = 0 then .falsum else fregeTop
  | .var i => .var i
  | .add f g => fregeXor (algFormulaZMod2ToFrege f) (algFormulaZMod2ToFrege g)
  | .mul f g => fregeAnd (algFormulaZMod2ToFrege f) (algFormulaZMod2ToFrege g)
  | .neg f => algFormulaZMod2ToFrege f

/-- Semantic soundness of `algFormulaZMod2ToFrege`: evaluating in `FregeFormula` matches `ZMod 2`
evaluation (`= 1`) under `a v ↦ if a v then 1 else 0`. -/
theorem algFormulaZMod2ToFrege_eval {n : Nat} (f : AlgFormula (ZMod 2) n) (a : Assignment n) :
    (algFormulaZMod2ToFrege f).eval a = decide (f.eval (fun v => if a v then 1 else 0) = 1) := by
  have hz2 : ∀ x y : ZMod 2, (decide (x = 1) != decide (y = 1)) = decide (x + y = 1) := by decide
  have hm2 : ∀ x y : ZMod 2, (decide (x = 1) && decide (y = 1)) = decide (x * y = 1) := by decide
  have hn2 : ∀ x : ZMod 2, decide (x = 1) = decide (-x = 1) := by decide
  induction f with
  | const c =>
      have hz2c : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2c c with rfl | rfl
      · rfl
      · dsimp only [algFormulaZMod2ToFrege, AlgFormula.eval, AlgFormula.evalHom, RingHom.id_apply, id_eq]
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne, fregeTop, FregeFormula.eval]
  | var i =>
      by_cases h : a i = true <;>
        simp [algFormulaZMod2ToFrege, AlgFormula.eval, AlgFormula.evalHom, FregeFormula.eval, h]
  | add f g ihf ihg =>
      simp only [algFormulaZMod2ToFrege, fregeXor_eval, ihf, ihg, AlgFormula.eval, AlgFormula.evalHom]
      exact hz2 _ _
  | mul f g ihf ihg =>
      simp only [algFormulaZMod2ToFrege, fregeAnd_eval, ihf, ihg, AlgFormula.eval, AlgFormula.evalHom]
      exact hm2 _ _
  | neg f ih =>
      simp only [algFormulaZMod2ToFrege, ih, AlgFormula.eval, AlgFormula.evalHom]
      exact hn2 _

/-- Exponential-in-depth symbol-size bound for `algFormulaZMod2ToFrege`: `≤ 12 * 5 ^ f.depth`. -/
theorem algFormulaZMod2ToFrege_formSize_le {n : Nat} :
    ∀ f : AlgFormula (ZMod 2) n, (algFormulaZMod2ToFrege f).formSize ≤ 12 * 5 ^ f.depth
  | .const c => by
      dsimp only [algFormulaZMod2ToFrege]; split_ifs <;>
        simp [fregeTop, FregeFormula.formSize, AlgFormula.depth]
  | .var _ => by simp [algFormulaZMod2ToFrege, FregeFormula.formSize, AlgFormula.depth]
  | .neg f => by
      have ih := algFormulaZMod2ToFrege_formSize_le f
      have hp : 5 ^ f.depth ≤ 5 ^ (f.depth + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      simpa [algFormulaZMod2ToFrege, AlgFormula.depth] using Nat.le_trans ih (Nat.mul_le_mul_left 12 hp)
  | .add f g => by
      have ihf := algFormulaZMod2ToFrege_formSize_le f; have ihg := algFormulaZMod2ToFrege_formSize_le g
      have h1 : 5 ^ f.depth ≤ 5 ^ max f.depth g.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 5 ^ g.depth ≤ 5 ^ max f.depth g.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hp : 1 ≤ 5 ^ max f.depth g.depth := Nat.one_le_pow _ _ (by omega)
      simp only [algFormulaZMod2ToFrege, fregeXor, fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.formSize,
        AlgFormula.depth]; rw [Nat.pow_succ]; omega
  | .mul f g => by
      have ihf := algFormulaZMod2ToFrege_formSize_le f; have ihg := algFormulaZMod2ToFrege_formSize_le g
      have h1 : 5 ^ f.depth ≤ 5 ^ max f.depth g.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 5 ^ g.depth ≤ 5 ^ max f.depth g.depth := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hp : 1 ≤ 5 ^ max f.depth g.depth := Nat.one_le_pow _ _ (by omega)
      simp only [algFormulaZMod2ToFrege, fregeAnd, FregeFormula.neg, FregeFormula.formSize, AlgFormula.depth]
      rw [Nat.pow_succ]; omega

private abbrev F0 {n : Nat} (h : List (FregeFormula n)) (g : FregeFormula n) : Type :=
  { d : EFDeriv h g // d.extCount = 0 }

private def z2CaseSplit {n : Nat} (hyps : List (FregeFormula n)) (p q : FregeFormula n) :
    F0 hyps (.imp (.imp p q) (.imp (.imp p.neg q) q)) :=
  let h3 := [p, q.neg, p.neg.imp q, p.imp q]
  let b3 := efDeriv_mp (efDeriv_mp (efDeriv_hyp h3 p List.mem_cons_self)
    (efDeriv_hyp h3 (p.imp q) (by simp [h3]))) (efDeriv_hyp h3 q.neg (by simp [h3]))
  let b2 := efDeriv_mp (efDeriv_mp (ef_deduction b3) (efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] (p.neg.imp q)
    (by simp))) (efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] q.neg List.mem_cons_self)
  ⟨efDeriv_weaken (fun _ h => False.elim (List.not_mem_nil h))
    (ef_deduction (ef_deduction (efDeriv_mp (ef_deduction b2) (efDeriv_axDN [p.neg.imp q, p.imp q] q)))), rfl⟩

private def z2Hyps (n : Nat) : Nat → Assignment n → List (FregeFormula n)
  | 0, _ => []
  | k + 1, a => if h : k < n then
      (if a ⟨k, h⟩ then FregeFormula.var ⟨k, h⟩ else (FregeFormula.var ⟨k, h⟩).neg) :: z2Hyps n k a else z2Hyps n k a

private theorem z2Mem {n : Nat} (k : Nat) (a : Assignment n) (v : Fin n) (hv : v.val < k) :
    (if a v then FregeFormula.var v else (FregeFormula.var v).neg) ∈ z2Hyps n k a := by
  induction k with
  | zero => cases hv
  | succ k ih =>
      dsimp only [z2Hyps]; by_cases hlt : k < n
      · simp only [hlt, ↓reduceDIte]; by_cases heq : v.val = k
        · have hf : (⟨k, hlt⟩ : Fin n) = v := Fin.ext heq.symm; rw [hf]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by omega))
      · simp only [hlt, ↓reduceDIte]; exact ih (by omega)

private def f0Cast {n : Nat} {h : List (FregeFormula n)} {φ ψ : FregeFormula n}
    (heq : φ = ψ) (x : F0 h φ) : F0 h ψ := heq ▸ x

private def f0HypCast {n : Nat} {h1 h2 : List (FregeFormula n)} {φ : FregeFormula n}
    (heq : h1 = h2) (x : F0 h1 φ) : F0 h2 φ := heq ▸ x

private theorem z2SetBit {n : Nat} (k : Nat) (a : Assignment n) (b : Bool) :
    z2Hyps n k (fun v => if v.val = k then b else a v) = z2Hyps n k a := by
  have go : ∀ m ≤ k, z2Hyps n m (fun v => if v.val = k then b else a v) = z2Hyps n m a := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih => dsimp only [z2Hyps]; by_cases hmn : m < n
                   · have hne : m ≠ k := (by omega)
                     simp only [hmn, ↓reduceDIte, hne, ↓reduceIte, ih (by omega)]
                   · simp only [hmn, ↓reduceDIte, ih (by omega)]
  exact go k (Nat.le_refl _)

private theorem f0_mp {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n}
    (d₁ : EFDeriv hyps φ) (d₂ : EFDeriv hyps (φ.imp ψ))
    (h₁ : d₁.extCount = 0) (h₂ : d₂.extCount = 0) : (efDeriv_mp d₁ d₂).extCount = 0 := by
  change d₁.extCount + d₂.extCount = 0; rw [h₁, h₂]

private theorem f0_exFalso {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    (efDeriv_exFalso hyps φ).extCount = 0 := rfl

private theorem f0_syllogism {n : Nat} {hyps : List (FregeFormula n)} {φ ψ χ : FregeFormula n}
    (d₁ : EFDeriv hyps (.imp φ ψ)) (d₂ : EFDeriv hyps (.imp ψ χ))
    (h₁ : d₁.extCount = 0) (h₂ : d₂.extCount = 0) : (efDeriv_syllogism d₁ d₂).extCount = 0 := by
  change (0 + d₁.extCount) + d₂.extCount = 0; rw [h₁, h₂]

private def z2EvalAssign {n : Nat} (a : Assignment n) : (φ : FregeFormula n) →
    F0 (z2Hyps n n a) (if φ.eval a then φ else φ.neg)
  | .var v => ⟨efDeriv_hyp _ _ (z2Mem n a v v.isLt), rfl⟩
  | .falsum => ⟨efDeriv_id _ .falsum, rfl⟩
  | .imp α β =>
      let ⟨dα, hα0⟩ := z2EvalAssign a α; let ⟨dβ, hβ0⟩ := z2EvalAssign a β
      match hα : α.eval a, hβ : β.eval a with
      | false, false | false, true =>
          let dα' := f0Cast (by simp [hα]; rfl) ⟨dα, hα0⟩
          f0Cast (by simp [FregeFormula.eval, hα, hβ])
            ⟨efDeriv_syllogism dα'.1 (efDeriv_exFalso (z2Hyps n n a) β),
             f0_syllogism dα'.1 _ dα'.2 (f0_exFalso _ _)⟩
      | true, true =>
          let dβ' := f0Cast (by simp [hβ]) ⟨dβ, hβ0⟩
          f0Cast (by simp [FregeFormula.eval, hα, hβ])
            ⟨efDeriv_mp dβ'.1 (efDeriv_axK _ β α),
             f0_mp dβ'.1 (efDeriv_axK _ β α) dβ'.2 rfl⟩
      | true, false =>
          let hyps' := (α.imp β) :: z2Hyps n n a
          let dα' : F0 (z2Hyps n n a) α := f0Cast (by simp [hα]) ⟨dα, hα0⟩
          let dβ' : F0 (z2Hyps n n a) β.neg := f0Cast (by simp [hβ]) ⟨dβ, hβ0⟩
          let hwα := efDeriv_weaken (hyps₂ := hyps') (fun _ h => List.mem_cons_of_mem _ h) dα'.1
          let hwβ := efDeriv_weaken (hyps₂ := hyps') (fun _ h => List.mem_cons_of_mem _ h) dβ'.1
          f0Cast (by simp [FregeFormula.eval, FregeFormula.neg, hα, hβ])
            ⟨ef_deduction (efDeriv_mp (efDeriv_mp hwα (efDeriv_hyp hyps' (α.imp β) List.mem_cons_self)) hwβ),
             f0_mp (efDeriv_mp hwα (efDeriv_hyp hyps' (α.imp β) List.mem_cons_self)) hwβ
               (f0_mp hwα (efDeriv_hyp hyps' (α.imp β) List.mem_cons_self) dα'.2 rfl) dβ'.2⟩

private def z2ElimVars {n : Nat} (φ : FregeFormula n) :
    ∀ (k : Nat), k ≤ n → (∀ a : Assignment n, F0 (z2Hyps n k a) φ) → F0 [] φ
  | 0, _, h => h (fun _ => false)
  | k + 1, hk, h => z2ElimVars φ k (by omega) fun a =>
      let aT : Assignment n := fun v => if v.val = k then true else a v
      let aF : Assignment n := fun v => if v.val = k then false else a v
      have hT0 : z2Hyps n (k + 1) aT = FregeFormula.var ⟨k, by omega⟩ :: z2Hyps n k a := by
        dsimp only [z2Hyps]; simp only [show k < n by omega, ↓reduceDIte, aT, ↓reduceIte, z2SetBit]
      have hF0 : z2Hyps n (k + 1) aF = (FregeFormula.var ⟨k, by omega⟩).neg :: z2Hyps n k a := by
        dsimp only [z2Hyps]; simp only [show k < n by omega, ↓reduceDIte, aF, ↓reduceIte, Bool.false_eq_true, z2SetBit]
      let rT := f0HypCast hT0 (h aT); let rF := f0HypCast hF0 (h aF)
      let ⟨dCS, hCS0⟩ := z2CaseSplit (z2Hyps n k a) (FregeFormula.var ⟨k, by omega⟩) φ
      let dT := ef_deduction rT.1; let dF := ef_deduction rF.1
      ⟨efDeriv_mp dF (efDeriv_mp dT dCS), f0_mp dF (efDeriv_mp dT dCS) rF.2 (f0_mp dT dCS rT.2 hCS0)⟩

private theorem z2ClosedSchema_nonempty {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true) : Nonempty (ClosedFregeSchema k φ) :=
  let r := z2ElimVars φ k (Nat.le_refl _) fun a => f0Cast (by simp [htaut a]) (z2EvalAssign a φ)
  ⟨ClosedFregeSchema.ofEFDeriv r.1 r.2⟩

private noncomputable def z2ClosedSchema {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true) : ClosedFregeSchema k φ :=
  Classical.choice (z2ClosedSchema_nonempty φ htaut)

private noncomputable def z2SchRefl : ClosedFregeSchema 1 (fregeIff (.var 0) (.var 0)) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, FregeFormula.eval]; cases a 0 <;> rfl)
private noncomputable def z2SchSymm :
    ClosedFregeSchema 2 ((fregeIff (.var 0) (.var 1)).imp (fregeIff (.var 1) (.var 0))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)
private noncomputable def z2SchIffCopy :
    ClosedFregeSchema 2 ((fregeIff (.var 0) (.var 1)).imp (fregeIff (.var 0) (.var 1))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)
private noncomputable def z2SchTrans : ClosedFregeSchema 3
    ((fregeIff (.var 0) (.var 1)).imp ((fregeIff (.var 1) (.var 2)).imp (fregeIff (.var 0) (.var 2)))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)
private noncomputable def z2SchCongrXor : ClosedFregeSchema 4 ((fregeIff (.var 0) (.var 1)).imp
    ((fregeIff (.var 2) (.var 3)).imp (fregeIff (fregeXor (.var 0) (.var 2)) (fregeXor (.var 1) (.var 3))))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeXor_eval, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)
private noncomputable def z2SchCongrAnd : ClosedFregeSchema 4 ((fregeIff (.var 0) (.var 1)).imp
    ((fregeIff (.var 2) (.var 3)).imp (fregeIff (fregeAnd (.var 0) (.var 2)) (fregeAnd (.var 1) (.var 3))))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeAnd_eval, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)
private noncomputable def z2SchXorAssoc : ClosedFregeSchema 3
    (fregeIff (fregeXor (fregeXor (.var 0) (.var 1)) (.var 2)) (fregeXor (.var 0) (fregeXor (.var 1) (.var 2)))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeXor_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)
private noncomputable def z2SchXorComm :
    ClosedFregeSchema 2 (fregeIff (fregeXor (.var 0) (.var 1)) (fregeXor (.var 1) (.var 0))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeXor_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)
private noncomputable def z2SchFalseXor : ClosedFregeSchema 1 (fregeIff (fregeXor .falsum (.var 0)) (.var 0)) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeXor_eval, FregeFormula.eval]; cases a 0 <;> rfl)
private noncomputable def z2SchXorSelf : ClosedFregeSchema 1 (fregeIff (fregeXor (.var 0) (.var 0)) .falsum) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeXor_eval, FregeFormula.eval]; cases a 0 <;> rfl)
private noncomputable def z2SchAndAssoc : ClosedFregeSchema 3
    (fregeIff (fregeAnd (fregeAnd (.var 0) (.var 1)) (.var 2)) (fregeAnd (.var 0) (fregeAnd (.var 1) (.var 2)))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeAnd_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)
private noncomputable def z2SchAndComm :
    ClosedFregeSchema 2 (fregeIff (fregeAnd (.var 0) (.var 1)) (fregeAnd (.var 1) (.var 0))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeAnd_eval, FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)
private noncomputable def z2SchTopAnd : ClosedFregeSchema 1 (fregeIff (fregeAnd fregeTop (.var 0)) (.var 0)) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeAnd_eval, fregeTop, FregeFormula.eval]; cases a 0 <;> rfl)
private noncomputable def z2SchAndXorDistrib : ClosedFregeSchema 3 (fregeIff
    (fregeAnd (.var 0) (fregeXor (.var 1) (.var 2)))
    (fregeXor (fregeAnd (.var 0) (.var 1)) (fregeAnd (.var 0) (.var 2)))) :=
  z2ClosedSchema _ (fun a => by
    simp only [fregeIff_eval, fregeAnd_eval, fregeXor_eval, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)
private noncomputable def z2SchXorConst (b₁ b₂ : Bool) : ClosedFregeSchema 0
    (fregeIff (fregeXor (if b₁ then fregeTop else .falsum) (if b₂ then fregeTop else .falsum))
      (if b₁ != b₂ then fregeTop else .falsum)) :=
  z2ClosedSchema _ (fun _ => by
    cases b₁ <;> cases b₂ <;> simp [fregeIff_eval, fregeXor_eval, fregeTop, FregeFormula.eval])
private noncomputable def z2SchAndConst (b₁ b₂ : Bool) : ClosedFregeSchema 0
    (fregeIff (fregeAnd (if b₁ then fregeTop else .falsum) (if b₂ then fregeTop else .falsum))
      (if b₁ && b₂ then fregeTop else .falsum)) :=
  z2ClosedSchema _ (fun _ => by
    cases b₁ <;> cases b₂ <;> simp [fregeIff_eval, fregeAnd_eval, fregeTop, FregeFormula.eval])

/-- Constant Frege step-overhead bound per compiled `PFProof (ZMod 2)` line. -/
noncomputable def z2FregeStepBound : Nat :=
  z2SchRefl.steps.length + z2SchSymm.steps.length + z2SchIffCopy.steps.length + z2SchTrans.steps.length +
  z2SchCongrXor.steps.length + z2SchCongrAnd.steps.length + z2SchXorAssoc.steps.length + z2SchXorComm.steps.length +
  z2SchFalseXor.steps.length + z2SchXorSelf.steps.length + z2SchAndAssoc.steps.length + z2SchAndComm.steps.length +
  z2SchTopAnd.steps.length + z2SchAndXorDistrib.steps.length +
  (z2SchXorConst false false).steps.length + (z2SchXorConst false true).steps.length +
  (z2SchXorConst true false).steps.length + (z2SchXorConst true true).steps.length +
  (z2SchAndConst false false).steps.length + (z2SchAndConst false true).steps.length +
  (z2SchAndConst true false).steps.length + (z2SchAndConst true true).steps.length + 3

private def z2Bool (c : ZMod 2) : Bool := decide (c ≠ 0)

private theorem z2Bool_ite_eq {V : Nat} (u : ZMod 2) :
    (if z2Bool u = true then (fregeTop : FregeFormula V) else .falsum) =
      (if u = 0 then .falsum else fregeTop) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rcases hz2 u with rfl | rfl <;> simp [z2Bool, hne]

private theorem z2Bool_xor_ite {V : Nat} (u v : ZMod 2) :
    (if (z2Bool u != z2Bool v) = true then (fregeTop : FregeFormula V) else .falsum) =
      (if u + v = 0 then .falsum else fregeTop) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have ha11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz2 u with rfl | rfl <;> rcases hz2 v with rfl | rfl <;> simp [z2Bool, hne, ha11]

private theorem z2Bool_and_ite {V : Nat} (u v : ZMod 2) :
    (if (z2Bool u && z2Bool v) = true then (fregeTop : FregeFormula V) else .falsum) =
      (if u * v = 0 then .falsum else fregeTop) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rcases hz2 u with rfl | rfl <;> rcases hz2 v with rfl | rfl <;> simp [z2Bool, hne]

private theorem z2Sch_bounds :
    z2SchRefl.steps.length ≤ z2FregeStepBound ∧ z2SchSymm.steps.length + 1 ≤ z2FregeStepBound ∧
    z2SchIffCopy.steps.length + 1 ≤ z2FregeStepBound ∧ z2SchTrans.steps.length + 2 ≤ z2FregeStepBound ∧
    z2SchCongrXor.steps.length + 2 ≤ z2FregeStepBound ∧ z2SchCongrAnd.steps.length + 2 ≤ z2FregeStepBound ∧
    z2SchXorAssoc.steps.length ≤ z2FregeStepBound ∧ z2SchXorComm.steps.length ≤ z2FregeStepBound ∧
    z2SchFalseXor.steps.length ≤ z2FregeStepBound ∧ z2SchXorSelf.steps.length ≤ z2FregeStepBound ∧
    z2SchAndAssoc.steps.length ≤ z2FregeStepBound ∧ z2SchAndComm.steps.length ≤ z2FregeStepBound ∧
    z2SchTopAnd.steps.length ≤ z2FregeStepBound ∧ z2SchAndXorDistrib.steps.length ≤ z2FregeStepBound ∧
    (∀ b₁ b₂, (z2SchXorConst b₁ b₂).steps.length ≤ z2FregeStepBound) ∧
    (∀ b₁ b₂, (z2SchAndConst b₁ b₂).steps.length ≤ z2FregeStepBound) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b₁ b₂ => ?_, fun b₁ b₂ => ?_⟩ <;>
    first
    | (cases b₁ <;> cases b₂ <;> dsimp only [z2FregeStepBound] <;> omega)
    | (dsimp only [z2FregeStepBound]; omega)

private theorem substFormula_fregeTop {n m : Nat} (σ : Fin n → FregeFormula m) :
    substFormula σ fregeTop = fregeTop := rfl

private theorem substFormula_fregeAnd {n m : Nat} (σ : Fin n → FregeFormula m) (φ ψ : FregeFormula n) :
    substFormula σ (fregeAnd φ ψ) = fregeAnd (substFormula σ φ) (substFormula σ ψ) := rfl

private theorem substFormula_fregeIff {n m : Nat} (σ : Fin n → FregeFormula m) (φ ψ : FregeFormula n) :
    substFormula σ (fregeIff φ ψ) = fregeIff (substFormula σ φ) (substFormula σ ψ) := rfl

private theorem substFormula_fregeXor {n m : Nat} (σ : Fin n → FregeFormula m) (φ ψ : FregeFormula n) :
    substFormula σ (fregeXor φ ψ) = fregeXor (substFormula σ φ) (substFormula σ ψ) := rfl

private def z2EmitSch {V k : Nat} {φ : FregeFormula k}
    (b : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))))
    (sch : ClosedFregeSchema k φ) (σ : Fin k → FregeFormula (V + 0))
    (hlen : sch.steps.length ≤ z2FregeStepBound) :
    { p : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))) × Nat //
      p.1.lines.length ≤ b.lines.length + z2FregeStepBound ∧
      p.1.HasLine p.2 (substFormula σ φ) ∧ ∀ j ψ, b.HasLine j ψ → p.1.HasLine j ψ } :=
  have sp := emitClosedSchema_spec b sch σ
  ⟨(emitClosedSchema b sch σ, b.lines.length + sch.steps.length - 1),
    by dsimp only; have := sp.1; omega, sp.2.1, sp.2.2⟩

private theorem substFormula_z2Const {m : Nat} (σ : Fin 0 → FregeFormula m) (b : Bool) :
    substFormula σ (if b = true then fregeTop else .falsum) = (if b = true then fregeTop else .falsum) := by
  cases b <;> rfl

private noncomputable def z2EmitAx {V : Nat}
    (b : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))))
    (ax : AlgRingAx (ZMod 2) V) :
    { p : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))) × Nat //
      p.1.lines.length ≤ b.lines.length + z2FregeStepBound ∧
      p.1.HasLine p.2 (fregeIff (algFormulaZMod2ToFrege ax.lhs) (algFormulaZMod2ToFrege ax.rhs)) ∧
      ∀ j ψ, b.HasLine j ψ → p.1.HasLine j ψ } := by
  let tr := @algFormulaZMod2ToFrege V
  let s1 (x : FregeFormula V) : Fin 1 → FregeFormula (V + 0) := fun _ => x
  let s2 (x y : FregeFormula V) : Fin 2 → FregeFormula (V + 0) := fun k => if k.val = 0 then x else y
  let s3 (x y z : FregeFormula V) : Fin 3 → FregeFormula (V + 0) :=
    fun k => if k.val = 0 then x else if k.val = 1 then y else z
  cases ax with
  | addAssoc f g h =>
      let r := z2EmitSch b z2SchXorAssoc (s3 (tr f) (tr g) (tr h)) z2Sch_bounds.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeXor, substFormula,
        tr, AlgRingAx.lhs, AlgRingAx.rhs, algFormulaZMod2ToFrege, s3] using r.2.2.1, r.2.2.2⟩
  | addComm f g =>
      let r := z2EmitSch b z2SchXorComm (s2 (tr f) (tr g)) z2Sch_bounds.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeXor, substFormula,
        tr, AlgRingAx.lhs, AlgRingAx.rhs, algFormulaZMod2ToFrege, s2] using r.2.2.1, r.2.2.2⟩
  | zeroAdd f =>
      let r := z2EmitSch b z2SchFalseXor (s1 (tr f)) z2Sch_bounds.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeXor, substFormula,
        tr, algFormulaZMod2ToFrege, AlgRingAx.lhs, AlgRingAx.rhs, s1] using r.2.2.1, r.2.2.2⟩
  | addNeg f =>
      let r := z2EmitSch b z2SchXorSelf (s1 (tr f)) z2Sch_bounds.2.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeXor, substFormula,
        tr, algFormulaZMod2ToFrege, AlgRingAx.lhs, AlgRingAx.rhs, s1] using r.2.2.1, r.2.2.2⟩
  | mulAssoc f g h =>
      let r := z2EmitSch b z2SchAndAssoc (s3 (tr f) (tr g) (tr h)) z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeAnd, substFormula,
        tr, AlgRingAx.lhs, AlgRingAx.rhs, algFormulaZMod2ToFrege, s3] using r.2.2.1, r.2.2.2⟩
  | mulComm f g =>
      let r := z2EmitSch b z2SchAndComm (s2 (tr f) (tr g)) z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeAnd, substFormula,
        tr, AlgRingAx.lhs, AlgRingAx.rhs, algFormulaZMod2ToFrege, s2] using r.2.2.1, r.2.2.2⟩
  | oneMul f =>
      let r := z2EmitSch b z2SchTopAnd (s1 (tr f)) z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeAnd, substFormula_fregeTop,
        substFormula, tr, algFormulaZMod2ToFrege, AlgRingAx.lhs, AlgRingAx.rhs, s1] using r.2.2.1, r.2.2.2⟩
  | leftDistrib f g h =>
      let r := z2EmitSch b z2SchAndXorDistrib (s3 (tr f) (tr g) (tr h))
        z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨r.1, r.2.1, by simpa [substFormula_fregeIff, substFormula_fregeAnd, substFormula_fregeXor,
        substFormula, tr, AlgRingAx.lhs, AlgRingAx.rhs, algFormulaZMod2ToFrege, s3] using r.2.2.1, r.2.2.2⟩
  | constAdd u v =>
      obtain ⟨p, hlen, hline, hkeep⟩ := z2EmitSch b (z2SchXorConst (z2Bool u) (z2Bool v)) Fin.elim0
        (z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _)
      rw [substFormula_fregeIff, substFormula_fregeXor, substFormula_z2Const, substFormula_z2Const,
        substFormula_z2Const, z2Bool_ite_eq, z2Bool_ite_eq, z2Bool_xor_ite] at hline
      exact ⟨p, hlen, hline, hkeep⟩
  | constMul u v =>
      obtain ⟨p, hlen, hline, hkeep⟩ := z2EmitSch b (z2SchAndConst (z2Bool u) (z2Bool v)) Fin.elim0
        (z2Sch_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _)
      rw [substFormula_fregeIff, substFormula_fregeAnd, substFormula_z2Const, substFormula_z2Const,
        substFormula_z2Const, z2Bool_ite_eq, z2Bool_ite_eq, z2Bool_and_ite] at hline
      exact ⟨p, hlen, hline, hkeep⟩
  | constNeg u =>
      let r := z2EmitSch b z2SchRefl (s1 (algFormulaZMod2ToFrege (.const (-u)))) z2Sch_bounds.1
      have heq : -u = u := by
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hz2 u with rfl | rfl <;> decide
      exact ⟨r.1, r.2.1, (by simpa [substFormula_fregeIff, substFormula, AlgRingAx.lhs, AlgRingAx.rhs,
        algFormulaZMod2ToFrege, heq, s1] using r.2.2.1), r.2.2.2⟩

private noncomputable def z2CompileLines {V : Nat} :
    ∀ (ls : List (PFLine (ZMod 2) V)) (prev : List (AlgFormula (ZMod 2) V × AlgFormula (ZMod 2) V))
      (b : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0)))) (idxs : List Nat),
      PFValid [] prev ls →
      (∀ k (hk : k < prev.length),
        b.HasLine (idxs.getD k 0) (fregeIff (algFormulaZMod2ToFrege (prev[k]'hk).1)
          (algFormulaZMod2ToFrege (prev[k]'hk).2))) →
      idxs.length = prev.length →
      let cur := prev ++ ls.map fun l => (l.lhs, l.rhs)
      { p : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))) × List Nat //
        p.1.lines.length ≤ b.lines.length + ls.length * z2FregeStepBound ∧
        ∀ k (hk : k < cur.length),
          p.1.HasLine (p.2.getD k 0)
            (fregeIff (algFormulaZMod2ToFrege (cur[k]'hk).1)
              (algFormulaZMod2ToFrege (cur[k]'hk).2)) }
  | [], prev, b, idxs, _, hidx, _ => ⟨(b, idxs), by simp, by simpa using hidx⟩
  | l :: ls, prev, b, idxs, ⟨hl, hls⟩, hidx, hlen => by
      let tr := @algFormulaZMod2ToFrege V
      let step : { p : EFBuilder ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))) × Nat //
          p.1.lines.length ≤ b.lines.length + z2FregeStepBound ∧
          p.1.HasLine p.2 (fregeIff (tr l.lhs) (tr l.rhs)) ∧ ∀ j ψ, b.HasLine j ψ → p.1.HasLine j ψ } := by
        cases hr : l.rule <;> simp only [PFLine.Valid, hr] at hl
        · rename_i ax; let r := z2EmitAx b ax
          exact ⟨r.1, r.2.1, (by obtain ⟨h1, h2⟩ := hl; rw [h1, h2]; exact r.2.2.1), r.2.2.2⟩
        · rename_i f; let r := z2EmitSch b z2SchRefl (fun _ => tr f) z2Sch_bounds.1
          exact ⟨r.1, r.2.1,
            (by obtain ⟨h1, h2⟩ := hl; rw [h1, h2]; simpa [substFormula_fregeIff, substFormula] using r.2.2.1),
            r.2.2.2⟩
        · rename_i i
          if hi : i < prev.length then
            let σ : Fin 2 → FregeFormula (V + 0) :=
              fun k => if k.val = 0 then tr (prev[i]'hi).1 else tr (prev[i]'hi).2
            have sp := emitSchemaMP1_spec b z2SchSymm σ (idxs.getD i 0) (hidx i hi)
            exact ⟨emitSchemaMP1 b z2SchSymm σ (idxs.getD i 0) (hidx i hi),
              (by have := sp.1; have := z2Sch_bounds.2.1; omega),
              (by obtain ⟨_, h1, h2⟩ := hl; rw [h1, h2]
                  simpa [substFormula_fregeIff, substFormula, σ] using sp.2.1), sp.2.2⟩
          else exact False.elim (hl.elim fun h _ => hi h)
        · rename_i i j
          if hi : i < prev.length then
            if hj : j < prev.length then
              if hm : (prev[i]'hi).2 = (prev[j]'hj).1 then
                have hj' := hidx j hj; rw [← hm] at hj'
                let σ : Fin 3 → FregeFormula (V + 0) := fun k => if k.val = 0 then tr (prev[i]'hi).1
                  else if k.val = 1 then tr (prev[i]'hi).2 else tr (prev[j]'hj).2
                have sp := emitSchemaMP2_spec b z2SchTrans σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) hj'
                exact ⟨emitSchemaMP2 b z2SchTrans σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) hj',
                  (by have := sp.1; have := z2Sch_bounds.2.2.2.1; omega),
                  (by obtain ⟨_, _, _, h1, h2⟩ := hl; rw [h1, h2]
                      simpa [substFormula_fregeIff, substFormula, σ] using sp.2.1), sp.2.2⟩
              else exact False.elim (by obtain ⟨_, _, hm0, _⟩ := hl; exact hm hm0)
            else exact False.elim (by obtain ⟨_, hj0, _⟩ := hl; exact hj hj0)
          else exact False.elim (by obtain ⟨hi0, _⟩ := hl; exact hi hi0)
        · rename_i i j
          if hi : i < prev.length then
            if hj : j < prev.length then
              let σ : Fin 4 → FregeFormula (V + 0) := fun k => match k.val with
                | 0 => tr (prev[i]'hi).1 | 1 => tr (prev[i]'hi).2 | 2 => tr (prev[j]'hj).1 | _ => tr (prev[j]'hj).2
              have sp := emitSchemaMP2_spec b z2SchCongrXor σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) (hidx j hj)
              exact ⟨emitSchemaMP2 b z2SchCongrXor σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) (hidx j hj),
                (by have := sp.1; have := z2Sch_bounds.2.2.2.2.1; omega),
                (by obtain ⟨_, _, h1, h2⟩ := hl; rw [h1, h2]
                    simpa [substFormula_fregeIff, substFormula_fregeXor, substFormula,
                      σ, tr, algFormulaZMod2ToFrege] using sp.2.1), sp.2.2⟩
            else exact False.elim (by obtain ⟨_, hj0, _⟩ := hl; exact hj hj0)
          else exact False.elim (by obtain ⟨hi0, _⟩ := hl; exact hi hi0)
        · rename_i i j
          if hi : i < prev.length then
            if hj : j < prev.length then
              let σ : Fin 4 → FregeFormula (V + 0) := fun k => match k.val with
                | 0 => tr (prev[i]'hi).1 | 1 => tr (prev[i]'hi).2 | 2 => tr (prev[j]'hj).1 | _ => tr (prev[j]'hj).2
              have sp := emitSchemaMP2_spec b z2SchCongrAnd σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) (hidx j hj)
              exact ⟨emitSchemaMP2 b z2SchCongrAnd σ (idxs.getD i 0) (idxs.getD j 0) (hidx i hi) (hidx j hj),
                (by have := sp.1; have := z2Sch_bounds.2.2.2.2.2.1; omega),
                (by obtain ⟨_, _, h1, h2⟩ := hl; rw [h1, h2]
                    simpa [substFormula_fregeIff, substFormula_fregeAnd, substFormula,
                      σ, tr, algFormulaZMod2ToFrege] using sp.2.1), sp.2.2⟩
            else exact False.elim (by obtain ⟨_, hj0, _⟩ := hl; exact hj hj0)
          else exact False.elim (by obtain ⟨hi0, _⟩ := hl; exact hi hi0)
        · rename_i i
          if hi : i < prev.length then
            exact ⟨(b, idxs.getD i 0), Nat.le_add_right _ _,
              by obtain ⟨_, h1, h2⟩ := hl; rw [h1, h2]; simpa [tr, algFormulaZMod2ToFrege] using hidx i hi,
              fun _ _ h => h⟩
          else exact False.elim (hl.elim fun h _ => hi h)
        · exact False.elim (by obtain ⟨hidx0, _⟩ := hl; exact Nat.not_lt_zero _ hidx0)
      let prev' := prev ++ [(l.lhs, l.rhs)]
      have hidx' : ∀ k (hk : k < prev'.length),
          step.1.1.HasLine ((idxs ++ [step.1.2]).getD k 0)
            (fregeIff (tr (prev'[k]'hk).1) (tr (prev'[k]'hk).2)) := fun k hk => by
        by_cases hlt : k < prev.length
        · have hk1 : k < idxs.length := by omega
          simp only [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hk1, List.getElem_append_left hlt]
          exact step.2.2.2 _ _ (by simpa [List.getD_eq_getElem?_getD] using hidx k hlt)
        · have hkl : k = prev.length := by
            simp only [prev', List.length_append, List.length_singleton] at hk; omega
          subst hkl; have hidx_eq : (idxs ++ [step.1.2]).getD prev.length 0 = step.1.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self]; rfl
          rw [hidx_eq]; have hp_eq : prev'[prev.length]'hk = (l.lhs, l.rhs) := by
            simp only [prev', List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rw [hp_eq]; exact step.2.2.1
      have recRes := z2CompileLines ls prev' step.1.1 (idxs ++ [step.1.2]) hls hidx' (by simp [prev', hlen])
      refine ⟨recRes.1, by simp only [List.length_cons, Nat.succ_mul]; have := step.2.1; have := recRes.2.1; omega,
        fun k hk => by
          simpa [prev', List.append_assoc] using recRes.2.2 k (by simpa [prev', List.append_assoc] using hk)⟩

/-- Compile any assumption-free `PFProof (ZMod 2) [] lhs rhs` into an extension-free **Frege**
derivation (`EFDeriv [] (fregeIff (algFormulaZMod2ToFrege lhs) (algFormulaZMod2ToFrege rhs))`
with `extCount = 0`) of linear step count `≤ z2FregeStepBound * (π.lines.length + 1)`. -/
noncomputable def pfProofZMod2ToFrege {V : Nat} {lhs rhs : AlgFormula (ZMod 2) V}
    (π : PFProof (ZMod 2) [] lhs rhs) :
    { d : EFDeriv ([] : List (FregeFormula V))
        (fregeIff (algFormulaZMod2ToFrege lhs) (algFormulaZMod2ToFrege rhs)) //
      d.extCount = 0 ∧ d.steps.length ≤ z2FregeStepBound * (π.lines.length + 1) } := by
  let b0 := EFBuilder.empty ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0)))
  let comp := z2CompileLines π.lines [] b0 [] π.valid (fun _ h => False.elim (Nat.not_lt_zero _ h)) rfl
  have hne : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  let pairs := [] ++ π.lines.map fun l => (l.lhs, l.rhs)
  have hk : π.lines.length - 1 < pairs.length := by simp only [pairs, List.nil_append, List.length_map]; omega
  have hlastLine := comp.2.2 (π.lines.length - 1) hk
  have hgl : pairs[π.lines.length - 1]'hk = (lhs, rhs) := by
    simp only [pairs, List.nil_append, List.getElem_map, ← List.getLast_eq_getElem π.nonempty]
    exact Prod.ext π.derives.1 π.derives.2
  rw [hgl] at hlastLine
  let goal := fregeIff (algFormulaZMod2ToFrege lhs) (algFormulaZMod2ToFrege rhs)
  let σ : Fin 2 → FregeFormula (V + 0) :=
    fun k => if k.val = 0 then algFormulaZMod2ToFrege lhs else algFormulaZMod2ToFrege rhs
  let b1 := emitClosedSchema comp.1.1 z2SchIffCopy σ
  have hsp := emitClosedSchema_spec comp.1.1 z2SchIffCopy σ
  have hsp_eq : b1.HasLine (comp.1.1.lines.length + z2SchIffCopy.steps.length - 1) (goal.imp goal) := by
    simpa [b1, goal, σ, substFormula_fregeIff, substFormula] using hsp.2.1
  let jImp := comp.1.1.lines.length + z2SchIffCopy.steps.length - 1
  have hval : EFStep.isValid ([] : List (FregeFormula V)) ([] : List (FregeFormula (V + 0))) b1.lines
      (.mp (comp.1.2.getD (π.lines.length - 1) 0) jImp) = true := by
    have ha := hsp.2.2 _ _ hlastLine; have hi := hsp_eq
    dsimp only [EFStep.isValid]; rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨⟨ha.1, hi.1⟩, ?_⟩; rw [ha.2, hi.2]; exact decide_eq_true rfl
  let b2 := b1.push (.mp (comp.1.2.getD (π.lines.length - 1) 0) jImp) hval
  have hlast : b2.HasLine (b2.lines.length - 1) (liftFormula 0 goal) := by
    have h0 := b1.hasLine_push_last (.mp (comp.1.2.getD (π.lines.length - 1) 0) jImp) hval
    have hform : EFStep.formula ([] : List (FregeFormula (V + 0))) b1.lines
        (.mp (comp.1.2.getD (π.lines.length - 1) 0) jImp) = liftFormula 0 goal := by
      dsimp only [EFStep.formula]; rw [hsp_eq.2, liftFormula_zero]
    rwa [hform] at h0
  have hlen_le : b2.steps.length ≤ z2FregeStepBound * (π.lines.length + 1) := by
    rw [← b2.lines_length, b1.push_lines_length, hsp.1]
    have hc := comp.2.1; have hb0 : b0.lines.length = 0 := rfl
    have hz : z2SchIffCopy.steps.length + 1 ≤ z2FregeStepBound := z2Sch_bounds.2.2.1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm z2FregeStepBound]; omega
  exact ⟨b2.toDeriv rfl rfl (b1.push_steps_nonempty _ hval) hlast, rfl, hlen_le⟩

private theorem pfLines_le_size {R : Type} [CommRing R] {V : Nat}
    {hyps : List (AlgFormula R V × AlgFormula R V)} {lhs rhs : AlgFormula R V}
    (π : PFProof R hyps lhs rhs) : π.lines.length ≤ π.size := by
  have go : ∀ ls : List (PFLine R V), ls.length ≤ (ls.map PFLine.size).sum := fun ls => by
    induction ls with
    | nil => simp
    | cons l ls ih => simp only [List.length_cons, List.map_cons, List.sum_cons, PFLine.size]; omega
  exact Nat.le_trans (go π.lines) (Nat.le_succ _)

/-- Quasipolynomial `O(log² n)`-depth `P_c(𝔽₂)` to extension-free **Frege** compilation: any
assumption-free `PCProof (ZMod 2) V [] lhs rhs` of `≤ L` lines and depth `≤ C * (log₂(m + 2) + 1)^2`
compiles to an `EFDeriv []` with `extCount = 0` and quasipolynomial `n^{O(log n)}` steps. -/
noncomputable def pcProofZMod2_log2Sq_to_frege {V m C L : Nat} {lhs rhs : Nat}
    (π : PCProof (ZMod 2) V [] lhs rhs) (hlen : π.lines.length ≤ L)
    (hK : AllWireDepthBounded π.b (C * (Nat.log2 (m + 2) + 1) ^ 2)) :
    { d : EFDeriv ([] : List (FregeFormula V))
        (fregeIff (algFormulaZMod2ToFrege (wireToFormula π.b lhs))
          (algFormulaZMod2ToFrege (wireToFormula π.b rhs))) //
      let K := C * (Nat.log2 (m + 2) + 1) ^ 2
      d.extCount = 0 ∧
      d.steps.length ≤ z2FregeStepBound * (L * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 7) } := by
  let pf : PFProof (ZMod 2) [] (wireToFormula π.b lhs) (wireToFormula π.b rhs) := pcProof_to_pfProof π
  let res := pfProofZMod2ToFrege pf
  have hpf := (pcProof_log2Sq_to_quasipoly_pfProof π hlen hK).2
  have hlin := Nat.le_trans (pfLines_le_size pf) hpf
  exact ⟨res.1, res.2.1, le_trans res.2.2 (Nat.mul_le_mul_left _ (by omega))⟩

/-- **Propositional `𝔽₂` Hard Matrix Identity Consequences (`f2_hard_matrix_identities_consequences`):**
Combines `O(log² n)`-depth `IPS_{𝔽₂}` refutations (`ips_refutes_matInvF2CNF_poly`,
`ips_refutes_rectMatInvF2CNF_poly`), polynomial-size `ER` and `EF` refutations
(`er_refutes_hard_matrix_identity_poly`, `extendedFrege_refutes_hard_matrix_identity_poly`),
unconditional exponential `AC⁰`-Frege and `DAGRes` lower bounds on `rectMatInvF2CNF`
(`ac0Frege_rectMatInv_exponential_lower_bound`, `dagRes_rectMatInv_exponential_lower_bound`), and
`Frege → NC¹-Frege` compilation (`matInv_frege_compiles_to_nc1_frege`), while explicitly leaving
`MatrixInverseFregeOpenFrontier` (polynomial-size unrestricted Frege for `AB = I → BA = I`) open. -/
theorem f2_hard_matrix_identities_consequences (n : Nat) (i₀ j₀ : Fin n) :
    (∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
      π.size ≤ 90 * (n + 2) ^ 5 ∧ π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
    (∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
      π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
      π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
    (∃ C : Nat, ∀ (m : Nat) (a b : Fin m),
      ∃ π : ERProof (matInvF2CNF m a b), π.size ≤ C * (m + 2) ^ 4) ∧
    (∃ C k : Nat, ∀ (m : Nat) (a b : Fin m),
      ∃ π : EFProof (matInvF2CNF m a b), π.size ≤ C * (m + 2) ^ k ∧ π.symbolSize ≤ C * (m + 2) ^ k) ∧
    (∀ d : Nat, let E₀ := 5 ^ (d + 4); let E := 5 ^ (d + 5); let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ m : Nat, N₀ ≤ m → ∀ π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeRefutation (rectMatInvF2CNF m) d,
        4 ≤ natRoot E m ∧ 2 ^ (natRoot E m) ≤ π.symbolSize) ∧
    (let E₀ := 5 ^ 6; let E := 5 ^ 7; let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ m : Nat, N₀ ≤ m → ∀ π : DAGResProof (rectMatInvF2CNF m),
        4 ≤ natRoot E m ∧ 2 ^ (natRoot E m) ≤ π.size) ∧
    (∀ (m : Nat) (a b : Fin m)
      (π : PNP.FregeTreeAndDepth.DAGFregeProof (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b)))),
      (∃ π' : PNP.FregeTreeAndDepth.DAGFregeProof
          (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b))),
        π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
        π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + m + 2) + 195) ∧
      (∃ τ' : PNP.FregeTreeAndDepth.TreeFregeProof
          (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b))),
        τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
        τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + m + 2) + 310)) :=
  ⟨ips_refutes_matInvF2CNF_poly n i₀ j₀, ips_refutes_rectMatInvF2CNF_poly n,
   er_refutes_hard_matrix_identity_poly, extendedFrege_refutes_hard_matrix_identity_poly,
   ac0Frege_rectMatInv_exponential_lower_bound, dagRes_rectMatInv_exponential_lower_bound,
   matInv_frege_compiles_to_nc1_frege⟩

/-! ## Section 2: Master Grand Atlas & Non-Commutative / Algebraic Hierarchy Bridges -/

/-- **Hrubeš–Tzameret Determinant Identities Grand Atlas
(`hrubesTzameret_determinant_identities_grand_atlas`):**
Master synthesis uniting the four pillars of our algebraic proof-complexity formalization:
1. **Syntactic `P_c(R)` / `P_f(R)` Engines & Soundness:** `PFProof` and `PCProof` soundness over
   `MvPolynomial` (`pfProof_sound`, `pcProof_sound`), bounded-depth `P_c → P_f` unfolding
   (`pcProof_log2Sq_to_quasipoly_pfProof`), VSBR depth-reduction bridge (`vsbr_pc_semantic_bridge`),
   and `O(log D · log m)` binary-splitting geometric inverse depth bound (`pcTruncMatGeomInv_depth_bound`).
2. **Determinant Identities, Adjugate, Laplace, `IPS_R`, & `2 × 2` Schur-Complement Inverse:**
   Berkowitz `O(log² n)`-depth determinant and adjugate circuits (`det_mul_adj_cofactor_and_ips_bridge`),
   `det(AB) = det(A)det(B)`, `A · adj(A) = det(A)I`, Laplace cofactor expansion, `IPS_R`
   refutations of square and rectangular matrix inverse contradictions over every `[CommRing R]`,
   plus arbitrary-ring Schur-complement LDU inverse (`pcSchurInvBlock`) and `[Field F] [CharZero F]`
   formal power-series integration (`pcCharZero_polyDerivZero_const`).
3. **Propositional `𝔽₂` Hard Matrix Consequences & `MatrixProofComplexityAtlas`:**
   `matrix_proof_complexity_grand_atlas` (`LA`/`LAP`/Berkowitz-`LAP`, `DET ∈ VNC²`, `IPS_{𝔽₂}`,
   `ER`/`EF`, exponential `AC⁰`-Frege/`DAGRes` lower bounds, and `Frege → NC¹-Frege` compilation)
   together with `f2_hard_matrix_identities_consequences`.
4. **Non-Commutative `IPS` & Algebraic Formula-vs.-Monomial Hierarchy:**
   `NCFormula-ExtIPS_F` `p`-simulation of `EF` and `ER`, `NCFormula-IPS_F` `p`-simulation of
   `Frege`, `IPS_LIN,R` / `IPS_R` simulations of `ExtPC_R`, and
   `algebraic_formula_vs_monomial_grand_atlas`. -/
theorem hrubesTzameret_determinant_identities_grand_atlas :
    -- Part I: P_c / P_f soundness (R-algebras & MvPolynomial) & geometric inverse depth
    ((∀ (R S : Type) [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
        {hyps : List (AlgFormula R n × AlgFormula R n)} {lhs rhs : AlgFormula R n},
        PFProof R hyps lhs rhs → ∀ (x : Fin n → S),
        (∀ p ∈ hyps, p.1.evalHom ι x = p.2.evalHom ι x) → lhs.evalHom ι x = rhs.evalHom ι x) ∧
     (∀ (R : Type) [CommRing R] {n : Nat} {lhs rhs : AlgFormula R n},
        PFProof R [] lhs rhs → lhs.toMvPoly = rhs.toMvPoly) ∧
     (∀ (R S : Type) [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
        {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) (x : Fin n → S),
        (∀ p ∈ hyps, π.b.evalWire ι x p.1 = π.b.evalWire ι x p.2) →
        π.b.evalWire ι x lhs = π.b.evalWire ι x rhs) ∧
     (∀ (R : Type) [CommRing R] {n : Nat} {lhs rhs : Nat} (π : PCProof R n [] lhs rhs),
        (π.b.toCircuit lhs).toMvPoly = (π.b.toCircuit rhs).toMvPoly) ∧
     (∀ m D : Nat, (Nat.log2 (D + 1) + 1) * (2 * Nat.log2 m + 12) ≤
       12 * (Nat.log2 (D + 1) + 1) * (Nat.log2 (m + 2) + 1))) ∧
    -- Part II: Determinant, adjugate, Laplace, IPS_R, Schur LDU, & [CharZero] integration
    ((∀ (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n),
        ((berkowitzDetCirc R n).size ≤ 18 * (n + 2) ^ 5 ∧
          (berkowitzDetCirc R n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          (berkowitzDetCirc R n).ComputesAt (detFamily R) n) ∧
        ((berkowitzAdjCirc R n i₀ j₀).size ≤ 29 * (n + 2) ^ 5 ∧
          (berkowitzAdjCirc R n i₀ j₀).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
        (∀ (A B : Matrix (Fin n) (Fin n) R), (A * B).det = A.det * B.det ∧
          A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) R) ∧
          A.adjugate * A = A.det • (1 : Matrix (Fin n) (Fin n) R)) ∧
        (∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
          A.det = ∑ i : Fin (n + 1), (-1) ^ (i : Nat) * A 0 i * (A.submatrix Fin.succ i.succAbove).det) ∧
        (∃ π : IPSProof R (matInvPolyAxioms R n i₀ j₀),
          π.size ≤ 73 * (n + 2) ^ 5 ∧ π.cert.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
        (∃ π : IPSProof R (rectMatInvPolyAxioms R n),
          π.size ≤ 20 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
          π.formalDegree ≤ 8 * (n + 3) ^ 2)) ∧
     (∀ (F : Type) [Field F] [CharZero F] {V D : Nat} {hyps : List (Nat × Nat)}
        (s : PCState F V hyps) (cW : Fin D → Nat) (p : PolyWires D) {Kall Kp : Nat},
        AllWireDepthBounded s.b Kall →
        (∀ k, cW k < s.b.gates.length ∧ s.b.gates[cW k]? = some (.const ((k.val + 1 : Nat) : F))) →
        (∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp) →
        (∀ k : Fin D, ∃ w, w < s.b.gates.length ∧
          s.b.gates[w]? = some (.mul (cW k) (p ⟨k.val + 1, by omega⟩)) ∧ ∃ idx, s.HasEq idx w 0) →
        ∃ st' : PCState F V hyps, s.IsPrefix st' ∧
          st'.b.gates.length ≤ s.b.gates.length + 21 * D ∧
          st'.lines.length ≤ s.lines.length + 48 * D ∧
          (∀ k : Fin D, ∃ idx, st'.HasEq idx (p ⟨k.val + 1, by omega⟩) 0) ∧
          AllWireDepthBounded st'.b (max Kall (Kp + 4)))) ∧
    -- Part III: Matrix Proof Complexity Atlas & 𝔽₂ Hard Matrix Identity Consequences
    ((∀ (n : Nat) (i₀ j₀ : Fin n),
        (∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
          π.size ≤ 90 * (n + 2) ^ 5 ∧ π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
        (∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
          π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
          π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
        (∃ C : Nat, ∀ (m : Nat) (a b : Fin m),
          ∃ π : ERProof (matInvF2CNF m a b), π.size ≤ C * (m + 2) ^ 4) ∧
        (∃ C k : Nat, ∀ (m : Nat) (a b : Fin m),
          ∃ π : EFProof (matInvF2CNF m a b), π.size ≤ C * (m + 2) ^ k ∧ π.symbolSize ≤ C * (m + 2) ^ k) ∧
        (∀ d : Nat, let E₀ := 5 ^ (d + 4); let E := 5 ^ (d + 5); let N₀ := (200 * E₀ ^ 2) ^ E
          ∀ m : Nat, N₀ ≤ m → ∀ π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeRefutation (rectMatInvF2CNF m) d,
            4 ≤ natRoot E m ∧ 2 ^ (natRoot E m) ≤ π.symbolSize) ∧
        (let E₀ := 5 ^ 6; let E := 5 ^ 7; let N₀ := (200 * E₀ ^ 2) ^ E
          ∀ m : Nat, N₀ ≤ m → ∀ π : DAGResProof (rectMatInvF2CNF m),
            4 ≤ natRoot E m ∧ 2 ^ (natRoot E m) ≤ π.size) ∧
        (∀ (m : Nat) (a b : Fin m)
          (π : PNP.FregeTreeAndDepth.DAGFregeProof
            (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b)))),
          (∃ π' : PNP.FregeTreeAndDepth.DAGFregeProof
              (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b))),
            π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
            π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + m + 2) + 195) ∧
          (∃ τ' : PNP.FregeTreeAndDepth.TreeFregeProof
              (.neg (PNP.FregeTreeAndLogDepth.cnfToBalBForm (matInvF2CNF m a b))),
            τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
            τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + m + 2) + 310))) ∧
     (∀ (R : Type) [CommRing R] {S : PNP.LinearAlgebraProofSystem.LASequent},
       BerkowitzLAPProof S →
       ∀ ρ : PNP.LinearAlgebraProofSystem.LAEnv R, S.holds ρ)) ∧
    -- Part IV: Non-Commutative IPS_F & Algebraic Formula-vs.-Monomial Hierarchy
    ((∀ (F : Type) [Field F],
        PSimulates (PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPSSystem F)
          PNP.ExtendedResAndPR.efSymbolSystem ∧
        PSimulates (PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPSSystem F) erSystem ∧
        PSimulates (PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaIPSSystem F)
          PNP.IdealProofSystem.fregeSymbolSystem) ∧
     (∀ (R : Type) [CommRing R] [Nontrivial R],
        PSimulates (PNP.IdealProofSystem.linearIPSCNFSystem R)
          (PNP.ExtendedPolynomialCalculus.extPCCNFSystem R) ∧
        PSimulates (PNP.IdealProofSystem.ipsCNFSystem R)
          (PNP.IdealProofSystem.linearIPSCNFSystem R) ∧
        PSimulates (PNP.IdealProofSystem.ipsCNFSystem R)
          (PNP.ExtendedPolynomialCalculus.extPCCNFSystem R))) :=
  ⟨⟨fun _ _ _ _ ι _ _ _ _ π x hx => π.sound ι x hx,
    fun _ _ _ _ _ π => π.sound_toMvPoly,
    fun _ _ _ _ ι _ _ _ _ π x hx => π.sound ι x hx,
    fun _ _ _ _ _ π => π.sound_toMvPoly,
    pcTruncMatGeomInv_depth_bound⟩,
   ⟨det_mul_adj_cofactor_and_ips_bridge,
    fun _ _ _ _ _ _ s cW p _ _ hK hc hp hdp => pcCharZero_expDet_traceDeriv_bridge s cW p hK hc hp hdp⟩,
   ⟨f2_hard_matrix_identities_consequences, matrix_proof_complexity_grand_atlas.1.2.2.1⟩,
   ⟨fun F => ⟨PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPS_p_simulates_ef F,
      PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPS_p_simulates_er F,
      PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaIPS_p_simulates_fregeSymbol F⟩,
    fun R => ⟨PNP.AlgebraicFormulaVsMonomialGrandAtlas.ips_lin_p_simulates_extPC R,
      PNP.AlgebraicFormulaVsMonomialGrandAtlas.ips_p_simulates_linearIPS R,
      PNP.AlgebraicFormulaVsMonomialGrandAtlas.ips_p_simulates_extPC R⟩⟩⟩

end PNP.DeterminantIdentitiesProofAtlas
