import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Foundation.Vorspiel.Nat.Matrix
import PNP.ArithmeticEvaluator

/-! Reified 7-constructor primitive-recursive syntax (`PrimrecAST`) with three
verified backends (`evalAST`, `compileAST`, computable `toBlueprint`) plus pure
arithmetic, list, bounded-quantifier, and course-of-values combinators. -/

namespace PNP.ReifiedPartrec

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

inductive PrimrecAST : Type
  | zero | succ | left | right
  | pair : PrimrecAST → PrimrecAST → PrimrecAST
  | comp : PrimrecAST → PrimrecAST → PrimrecAST
  | prec : PrimrecAST → PrimrecAST → PrimrecAST

/-! ### Backend 1: Standard `Nat` Evaluator and `Primrec` Soundness -/

def evalAST : PrimrecAST → Nat → Nat
  | .zero, _ => 0 | .succ, n => n + 1 | .left, n => n.unpair.1 | .right, n => n.unpair.2
  | .pair a b, n => Nat.pair (evalAST a n) (evalAST b n)
  | .comp a b, n => evalAST a (evalAST b n)
  | .prec f g, n =>
    Nat.rec (evalAST f n.unpair.1) (fun y ih => evalAST g (Nat.pair n.unpair.1 (Nat.pair y ih))) n.unpair.2

@[simp] theorem evalAST_zero (n : Nat) : evalAST .zero n = 0 := rfl
@[simp] theorem evalAST_succ (n : Nat) : evalAST .succ n = n + 1 := rfl
@[simp] theorem evalAST_left (n : Nat) : evalAST .left n = n.unpair.1 := rfl
@[simp] theorem evalAST_right (n : Nat) : evalAST .right n = n.unpair.2 := rfl
@[simp] theorem evalAST_pair (a b : PrimrecAST) (n : Nat) :
    evalAST (.pair a b) n = Nat.pair (evalAST a n) (evalAST b n) := rfl
@[simp] theorem evalAST_comp (a b : PrimrecAST) (n : Nat) :
    evalAST (.comp a b) n = evalAST a (evalAST b n) := rfl
theorem evalAST_prec (f g : PrimrecAST) (n : Nat) :
    evalAST (.prec f g) n = Nat.rec (evalAST f n.unpair.1)
      (fun y ih => evalAST g (Nat.pair n.unpair.1 (Nat.pair y ih))) n.unpair.2 := rfl
@[simp] theorem evalAST_prec_zero (f g : PrimrecAST) (a : Nat) :
    evalAST (.prec f g) (Nat.pair a 0) = evalAST f a := by simp [evalAST_prec]
@[simp] theorem evalAST_prec_succ (f g : PrimrecAST) (a m : Nat) :
    evalAST (.prec f g) (Nat.pair a (m + 1)) =
      evalAST g (Nat.pair a (Nat.pair m (evalAST (.prec f g) (Nat.pair a m)))) := by simp [evalAST_prec]

theorem evalAST_natPrimrec : ∀ e : PrimrecAST, Nat.Primrec (evalAST e)
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .pair a b => (evalAST_natPrimrec a).pair (evalAST_natPrimrec b)
  | .comp a b => (evalAST_natPrimrec a).comp (evalAST_natPrimrec b)
  | .prec f g => (evalAST_natPrimrec f).prec (evalAST_natPrimrec g)

theorem evalAST_primrec (e : PrimrecAST) : Primrec (evalAST e) := Primrec.nat_iff.mpr (evalAST_natPrimrec e)

/-! ### Backend 2: Unbundled `Nat.Partrec.Code` Compiler and `rfindBoolCode` -/

section PartrecBackend
open Nat.Partrec (Code)
def compileAST : PrimrecAST → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .pair a b => .pair (compileAST a) (compileAST b)
  | .comp a b => .comp (compileAST a) (compileAST b)
  | .prec f g => .prec (compileAST f) (compileAST g)

def Implements1 (c : Code) (f : Nat →. Nat) : Prop := ∀ n, c.eval n = f n
def ImplementsTotal1 (c : Code) (f : Nat → Nat) : Prop := ∀ n, c.eval n = Part.some (f n)

theorem compileAST_sound : ∀ e : PrimrecAST, ImplementsTotal1 (compileAST e) (evalAST e)
  | .zero, _ | .succ, _ | .left, _ | .right, _ => rfl
  | .pair a b, n => by simp [compileAST, Code.eval, Seq.seq, compileAST_sound a n, compileAST_sound b n]
  | .comp a b, n => by
    simp only [compileAST, Code.eval, compileAST_sound b n, evalAST_comp]
    change (Part.some (evalAST b n)).bind (fun x => (compileAST a).eval x) = _
    rw [Part.bind_some]; exact compileAST_sound a (evalAST b n)
  | .prec f g, n => by
    rw [← Nat.pair_unpair n]; generalize n.unpair.1 = a, n.unpair.2 = m
    induction m with
    | zero => simpa [compileAST, Code.eval_prec_zero] using compileAST_sound f a
    | succ y ih =>
      rw [compileAST, Code.eval_prec_succ]
      change ((compileAST (.prec f g)).eval (Nat.pair a y)).bind
        (fun i => (compileAST g).eval (Nat.pair a (Nat.pair y i))) = _
      rw [ih, Part.bind_some, evalAST_prec_succ]; exact compileAST_sound g _

def notCode : Code := .comp (.prec (Code.const 1) .zero) (.pair .zero Code.id)

@[simp] theorem notCode_eval (n : Nat) : notCode.eval n = Part.some (if n = 0 then 1 else 0) := by
  have hrec : ∀ m, (Code.prec (Code.const 1) .zero).eval (Nat.pair 0 m) =
      Part.some (if m = 0 then 1 else 0) := fun m => by
    induction m with
    | zero => simp [Code.eval_prec_zero]
    | succ m ih =>
      rw [Code.eval_prec_succ]
      change ((Code.prec (Code.const 1) .zero).eval (Nat.pair 0 m)).bind
        (fun i => Code.zero.eval (Nat.pair 0 (Nat.pair m i))) = _
      rw [ih, Part.bind_some]; simp [Code.eval, pure, PFun.pure]
  have hp : (Code.pair .zero Code.id).eval n = Part.some (Nat.pair 0 n) := by
    simp [Code.eval, Seq.seq, pure, PFun.pure]
  rw [notCode, Code.eval]
  change ((Code.pair .zero Code.id).eval n).bind
    (fun x => (Code.prec (Code.const 1) .zero).eval x) = _
  rw [hp, Part.bind_some]; exact hrec n

def rfindBoolCode (predCode : Code) : Code :=
  .comp (.rfind' (.comp notCode predCode)) (.pair Code.id .zero)

theorem rfindBoolCode_eval (predCode : Code) (a : Nat) :
    (rfindBoolCode predCode).eval a =
      Nat.rfind (fun n => (fun v => decide (v ≠ 0)) <$> predCode.eval (Nat.pair a n)) := by
  have hp : (Code.pair Code.id .zero).eval a = Part.some (Nat.pair a 0) := by
    simp [Code.eval, Seq.seq, pure, PFun.pure]
  rw [rfindBoolCode, Code.eval]
  change ((Code.pair Code.id .zero).eval a).bind
    (fun x => (Code.rfind' (.comp notCode predCode)).eval x) = _
  rw [hp, Part.bind_some]
  simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Nat.add_zero]
  have hbody : (fun n => (fun m => decide (m = 0)) <$>
      ((predCode.eval (Nat.pair a n)).bind (fun x => notCode.eval x))) =
      (fun n => (fun v => decide (v ≠ 0)) <$> predCode.eval (Nat.pair a n)) := by
    funext n; apply Part.ext; intro b
    simp only [Functor.map, Part.mem_map_iff, Part.mem_bind_iff, notCode_eval, Part.mem_some_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by cases v with | zero => rfl | succ _ => simp⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨if v = 0 then 1 else 0, ⟨v, hv, rfl⟩, by cases v with | zero => rfl | succ _ => simp⟩
  change Part.map (· + 0) (Nat.rfind (fun n => (fun m => decide (m = 0)) <$>
    ((predCode.eval (Nat.pair a n)).bind (fun x => notCode.eval x)))) = _
  rw [hbody]; exact Part.map_id' Nat.add_zero _

theorem rfindBoolCode_eval_bool {predCode : Code} {p : Nat → Nat → Bool}
    (hp : ∀ a n, predCode.eval (Nat.pair a n) = Part.some (p a n).toNat) (a : Nat) :
    (rfindBoolCode predCode).eval a = Nat.rfind (fun n => Part.some (p a n)) := by
  rw [rfindBoolCode_eval]; congr 1; funext n; rw [hp a n]; cases p a n <;> simp

def condZeroCode (condCode thenCode : Code) : Code :=
  .comp (.prec .zero (.comp thenCode .left))
    (.pair Code.id (.comp notCode (.comp notCode condCode)))

theorem condZeroCode_eval {condCode thenCode : Code} {b : Nat → Bool}
    (hb : ∀ n, condCode.eval n = Part.some (b n).toNat) (n : Nat) :
    (condZeroCode condCode thenCode).eval n = cond (b n) (thenCode.eval n) (Part.some 0) := by
  let bb := Code.comp notCode (.comp notCode condCode)
  have hc1 : (Code.comp notCode condCode).eval n = Part.some (if (b n).toNat = 0 then 1 else 0) := by
    rw [Code.eval]; change (condCode.eval n).bind (fun x => notCode.eval x) = _; rw [hb n, Part.bind_some, notCode_eval]
  have hc2 : bb.eval n = Part.some (b n).toNat := by
    dsimp only [bb]; rw [Code.eval]; change ((Code.comp notCode condCode).eval n).bind (fun x => notCode.eval x) = _
    rw [hc1, Part.bind_some, notCode_eval]; cases b n <;> rfl
  have hp : (Code.pair Code.id bb).eval n = Part.some (Nat.pair n (b n).toNat) := by
    rw [Code.eval]; simp [Seq.seq, hc2]
  rw [condZeroCode, Code.eval]
  change ((Code.pair Code.id bb).eval n).bind
    (fun x => (Code.prec .zero (.comp thenCode .left)).eval x) = _
  rw [hp, Part.bind_some]
  cases b n with
  | false => rw [Bool.toNat_false, Bool.cond_false, Code.eval_prec_zero]; rfl
  | true =>
    simp only [Bool.toNat_true, Bool.cond_true]; rw [Code.eval_prec_succ]
    change ((Code.prec .zero (.comp thenCode .left)).eval (Nat.pair n 0)).bind
      (fun ih => (Code.comp thenCode .left).eval (Nat.pair n (Nat.pair 0 ih))) = _
    rw [Code.eval_prec_zero, show Code.zero.eval n = Part.some 0 from rfl,
      Part.bind_some, Code.eval]
    change (Code.left.eval (Nat.pair n (Nat.pair 0 0))).bind (fun x => thenCode.eval x) = _
    rw [show Code.left.eval (Nat.pair n (Nat.pair 0 0)) = Part.some n by simp [Code.eval],
      Part.bind_some]

end PartrecBackend
/-! ### Backend 3: Computable `PR.Blueprint 0` Internalization in `𝗜𝚺₁` -/

def blueprintOfGraph (G : 𝚺ᴬ₁.Semisentence 2) : PR.Blueprint 0 :=
  { zero := .mkSigma “z. !G z 0”, succ := .mkSigma “u z i. !G u (i + 1)” }

def precAuxBlueprint (bpF bpG : PR.Blueprint 0) : PR.Blueprint 1 :=
  { zero := bpF.resultDef
    succ := .mkSigma “u z i a. ∃ p1, !pairDef p1 i z ∧ ∃ p2, !pairDef p2 a p1 ∧ !bpG.resultDef u p2” }

def toBlueprint : PrimrecAST → PR.Blueprint 0
  | .zero => blueprintOfGraph (.mkSigma “z x. z = 0”)
  | .succ => blueprintOfGraph (.mkSigma “z x. z = x + 1”)
  | .left => blueprintOfGraph (.mkSigma “z x. !pi₁Def z x”)
  | .right => blueprintOfGraph (.mkSigma “z x. !pi₂Def z x”)
  | .pair a b => blueprintOfGraph (.mkSigma
      “z x. ∃ za, !(toBlueprint a).resultDef za x ∧ ∃ zb, !(toBlueprint b).resultDef zb x ∧ !pairDef z za zb”)
  | .comp a b => blueprintOfGraph (.mkSigma
      “z x. ∃ y, !(toBlueprint b).resultDef y x ∧ !(toBlueprint a).resultDef z y”)
  | .prec f g =>
    let aux := precAuxBlueprint (toBlueprint f) (toBlueprint g)
    blueprintOfGraph (.mkSigma “z x. ∃ a, !pi₁Def a x ∧ ∃ m, !pi₂Def m x ∧ !aux.resultDef z m a”)

private noncomputable def constructionOfGraph {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : V → V) (G : 𝚺ᴬ₁.Semisentence 2) (hG : 𝚺ᴬ₁-Function₁[V] F via G) :
    PR.Construction V (blueprintOfGraph G) where
  zero _ := F 0; succ _ i _ := F (i + 1)
  zero_defined := .mk fun _ => by simp [blueprintOfGraph, hG.iff]
  succ_defined := .mk fun _ => by simp [blueprintOfGraph, hG.iff]

private lemma constructionOfGraph_result {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : V → V) (G : 𝚺ᴬ₁.Semisentence 2) (hG : 𝚺ᴬ₁-Function₁[V] F via G) (u : V) :
    (constructionOfGraph F G hG).result ![] u = F u := by
  rcases zero_or_succ u with rfl | ⟨i, rfl⟩ <;> simp [constructionOfGraph]

private noncomputable def precAuxConstruction {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {bpF bpG : PR.Blueprint 0} (cF : PR.Construction V bpF) (cG : PR.Construction V bpG) :
    PR.Construction V (precAuxBlueprint bpF bpG) where
  zero v := cF.result ![] (v 0); succ v i z := cG.result ![] ⟪v 0, ⟪i, z⟫⟫
  zero_defined := .mk fun v => by simpa [precAuxBlueprint, Matrix.empty_eq] using cF.result_defined_iff v
  succ_defined := .mk fun _ => by simp [precAuxBlueprint, cG.result_defined_iff, Matrix.empty_eq]

noncomputable def toBlueprint_construction :
    ∀ (e : PrimrecAST) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], PR.Construction V (toBlueprint e)
  | .zero, V, _, _ => constructionOfGraph (fun _ : V => 0) _ (.mk fun _ => by simp)
  | .succ, V, _, _ => constructionOfGraph (fun x : V => x + 1) _ (.mk fun _ => by simp)
  | .left, V, _, _ => constructionOfGraph (fun x : V => π₁ x) _ (.mk fun _ => by simp)
  | .right, V, _, _ => constructionOfGraph (fun x : V => π₂ x) _ (.mk fun _ => by simp)
  | .pair a b, V, _, _ =>
    let cA := toBlueprint_construction a V; let cB := toBlueprint_construction b V
    constructionOfGraph (fun x : V => ⟪cA.result ![] x, cB.result ![] x⟫) _
      (.mk fun _ => by simp [cA.result_defined_iff, cB.result_defined_iff, Matrix.empty_eq])
  | .comp a b, V, _, _ =>
    let cA := toBlueprint_construction a V; let cB := toBlueprint_construction b V
    constructionOfGraph (fun x : V => cA.result ![] (cB.result ![] x)) _
      (.mk fun _ => by simp [cA.result_defined_iff, cB.result_defined_iff, Matrix.empty_eq])
  | .prec f g, V, _, _ =>
    let cAux := precAuxConstruction (toBlueprint_construction f V) (toBlueprint_construction g V)
    constructionOfGraph (fun x : V => cAux.result ![π₁ x] (π₂ x)) _
      (.mk fun _ => by simp [cAux.result_defined_iff, Matrix.constant_eq_singleton])

section BlueprintLemmas
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
@[simp] theorem toBlueprint_resultDef_eval (e : PrimrecAST) (z u : V) :
    (toBlueprint e).resultDef.val.Evalb ![z, u] ↔ z = (toBlueprint_construction e V).result ![] u := by
  simpa [Matrix.empty_eq] using (toBlueprint_construction e V).result_defined_iff ![z, u]
@[simp] theorem toBlueprint_result_zero_ast (u : V) : (toBlueprint_construction .zero V).result ![] u = 0 := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_succ_ast (u : V) : (toBlueprint_construction .succ V).result ![] u = u + 1 := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_left_ast (u : V) : (toBlueprint_construction .left V).result ![] u = π₁ u := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_right_ast (u : V) : (toBlueprint_construction .right V).result ![] u = π₂ u := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_pair_ast (a b : PrimrecAST) (u : V) :
    (toBlueprint_construction (.pair a b) V).result ![] u =
      ⟪(toBlueprint_construction a V).result ![] u, (toBlueprint_construction b V).result ![] u⟫ := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_comp_ast (a b : PrimrecAST) (u : V) :
    (toBlueprint_construction (.comp a b) V).result ![] u =
      (toBlueprint_construction a V).result ![] ((toBlueprint_construction b V).result ![] u) := by
  dsimp only [toBlueprint, toBlueprint_construction]; exact constructionOfGraph_result _ _ _ u
@[simp] theorem toBlueprint_result_prec_zero_ast (f g : PrimrecAST) (a : V) :
    (toBlueprint_construction (.prec f g) V).result ![] ⟪a, 0⟫ = (toBlueprint_construction f V).result ![] a := by
  dsimp only [toBlueprint, toBlueprint_construction]; rw [constructionOfGraph_result]; simp [precAuxConstruction]
@[simp] theorem toBlueprint_result_prec_succ_ast (f g : PrimrecAST) (a m : V) :
    (toBlueprint_construction (.prec f g) V).result ![] ⟪a, m + 1⟫ =
      (toBlueprint_construction g V).result ![] ⟪a, ⟪m, (toBlueprint_construction (.prec f g) V).result ![] ⟪a, m⟫⟫⟫ := by
  dsimp only [toBlueprint, toBlueprint_construction]
  rw [constructionOfGraph_result, constructionOfGraph_result]; simp [precAuxConstruction]
end BlueprintLemmas

@[simp] theorem toBlueprint_result_nat :
    ∀ (e : PrimrecAST) (u : Nat), (toBlueprint_construction e Nat).result ![] u = evalAST e u
  | .zero, _ => toBlueprint_result_zero_ast _ | .succ, _ => toBlueprint_result_succ_ast _
  | .left, u => (toBlueprint_result_left_ast u).trans (PNP.ArithmeticCoding.pi_one_nat u)
  | .right, u => (toBlueprint_result_right_ast u).trans (PNP.ArithmeticCoding.pi_two_nat u)
  | .pair a b, u => by rw [toBlueprint_result_pair_ast, toBlueprint_result_nat a, toBlueprint_result_nat b, nat_pair_eq]; rfl
  | .comp a b, u => by rw [toBlueprint_result_comp_ast, toBlueprint_result_nat b, toBlueprint_result_nat a]; rfl
  | .prec f g, u => by
    have hu : (⟪u.unpair.1, u.unpair.2⟫ : Nat) = u := by simp [nat_pair_eq]
    conv_lhs => rw [← hu]
    rw [evalAST_prec]; induction u.unpair.2 with
    | zero => exact (toBlueprint_result_prec_zero_ast f g u.unpair.1).trans (toBlueprint_result_nat f _)
    | succ m ih =>
      rw [toBlueprint_result_prec_succ_ast, ih]
      simpa [nat_pair_eq] using toBlueprint_result_nat g (Nat.pair u.unpair.1 (Nat.pair m _))

@[simp] theorem toBlueprint_resultDef_eval_nat (e : PrimrecAST) (z u : Nat) :
    (toBlueprint e).resultDef.val.Evalb ![z, u] ↔ z = evalAST e u := by
  rw [toBlueprint_resultDef_eval, toBlueprint_result_nat]

theorem toBlueprint_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : PrimrecAST) :
    𝚺ᴬ₁-Function₁[V] (fun u : V => (toBlueprint_construction e V).result ![] u) via (toBlueprint e).resultDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact toBlueprint_resultDef_eval e (v 0) (v 1)

theorem toBlueprint_result_natCast (e : PrimrecAST) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (u : Nat) :
    ((evalAST e u : Nat) : V) = (toBlueprint_construction e V).result ![] (u : V) := by
  simpa [toBlueprint_result_nat] using DefinedFunction.shigmaOne_absolute_func V
    (toBlueprint_defined (V := Nat) e) (toBlueprint_defined (V := V) e) ![u]

/-! ### Pure `PrimrecAST` Combinator Library (`Lean.collectAxioms = #[]`) -/

def idAST : PrimrecAST := .pair .left .right
@[simp] theorem evalAST_idAST (n : Nat) : evalAST idAST n = n := by simp [idAST]
def constAST : Nat → PrimrecAST | 0 => .zero | k + 1 => .comp .succ (constAST k)
@[simp] theorem evalAST_constAST (k n : Nat) : evalAST (constAST k) n = k := by
  induction k with | zero => rfl | succ k ih => simp [constAST, ih]
def iteAST (c t f : PrimrecAST) : PrimrecAST := .comp (.prec f (.comp t .left)) (.pair idAST c)
@[simp] theorem evalAST_iteAST (c t f : PrimrecAST) (n : Nat) :
    evalAST (iteAST c t f) n = if evalAST c n = 0 then evalAST f n else evalAST t n := by
  simp only [iteAST, evalAST_comp, evalAST_pair, evalAST_idAST]; cases evalAST c n <;> simp
def predAST : PrimrecAST := .comp (.prec .zero (.comp .left .right)) (.pair .zero idAST)
@[simp] theorem evalAST_predAST (n : Nat) : evalAST predAST n = n - 1 := by cases n <;> simp [predAST]
attribute [irreducible] idAST constAST iteAST predAST

def addAST : PrimrecAST := .prec idAST (.comp .succ (.comp .right .right))
@[simp] theorem evalAST_addAST (n : Nat) : evalAST addAST n = n.unpair.1 + n.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair n]
  generalize n.unpair.1 = a, n.unpair.2 = b
  induction b with
  | zero => simp [addAST]
  | succ y ih =>
    rw [addAST, evalAST_prec_succ]; simp only [evalAST_comp, evalAST_succ, evalAST_right, Nat.unpair_pair]
    change evalAST addAST (Nat.pair a y) + 1 = _; rw [ih, Nat.add_assoc]

def subAST : PrimrecAST := .prec idAST (.comp predAST (.comp .right .right))
@[simp] theorem evalAST_subAST (n : Nat) : evalAST subAST n = n.unpair.1 - n.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair n]
  generalize n.unpair.1 = a, n.unpair.2 = b
  induction b with
  | zero => simp [subAST]
  | succ y ih =>
    rw [subAST, evalAST_prec_succ]; simp only [evalAST_comp, evalAST_predAST, evalAST_right, Nat.unpair_pair]
    change evalAST subAST (Nat.pair a y) - 1 = _; rw [ih, Nat.sub_add_eq]
attribute [irreducible] addAST subAST

def mulAST : PrimrecAST := .prec .zero (.comp addAST (.pair (.comp .right .right) .left))
@[simp] theorem evalAST_mulAST (n : Nat) : evalAST mulAST n = n.unpair.1 * n.unpair.2 := by
  conv_lhs => rw [← Nat.pair_unpair n]
  generalize n.unpair.1 = a, n.unpair.2 = b
  induction b with
  | zero => simp [mulAST]
  | succ y ih =>
    rw [mulAST, evalAST_prec_succ]
    simp only [evalAST_comp, evalAST_addAST, evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair]
    change evalAST mulAST (Nat.pair a y) + a = _; rw [ih, Nat.mul_succ]

def pow2AST : PrimrecAST :=
  .comp (.prec (constAST 1) (.comp addAST (.pair (.comp .right .right) (.comp .right .right)))) (.pair .zero idAST)
@[simp] theorem evalAST_pow2AST (n : Nat) : evalAST pow2AST n = Nat.pow 2 n := by
  simp only [pow2AST, evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST]
  induction n with | zero => simp | succ y ih => rw [evalAST_prec_succ, ih]; simp [Nat.pow_succ, Nat.mul_two]
attribute [irreducible] mulAST pow2AST

def notBoolAST : PrimrecAST := iteAST idAST .zero (constAST 1)
@[simp] theorem evalAST_notBoolAST (n : Nat) : evalAST notBoolAST n = if n = 0 then 1 else 0 := by
  cases n <;> simp [notBoolAST]
def toBoolAST : PrimrecAST := iteAST idAST (constAST 1) .zero
@[simp] theorem evalAST_toBoolAST (n : Nat) : evalAST toBoolAST n = if n = 0 then 0 else 1 := by
  cases n <;> simp [toBoolAST]
attribute [irreducible] notBoolAST toBoolAST

def andBoolAST : PrimrecAST := iteAST .left (.comp toBoolAST .right) .zero
@[simp] theorem evalAST_andBoolAST (n : Nat) :
    evalAST andBoolAST n = ((n.unpair.1 != 0) && (n.unpair.2 != 0)).toNat := by
  simp only [andBoolAST, evalAST_iteAST, evalAST_left, evalAST_comp, evalAST_toBoolAST, evalAST_right, evalAST_zero]
  cases n.unpair.1 <;> cases n.unpair.2 <;> rfl
def orBoolAST : PrimrecAST := iteAST .left (constAST 1) (.comp toBoolAST .right)
@[simp] theorem evalAST_orBoolAST (n : Nat) :
    evalAST orBoolAST n = ((n.unpair.1 != 0) || (n.unpair.2 != 0)).toNat := by
  simp only [orBoolAST, evalAST_iteAST, evalAST_left, evalAST_constAST, evalAST_comp, evalAST_toBoolAST, evalAST_right]
  cases n.unpair.1 <;> cases n.unpair.2 <;> rfl
def leAST : PrimrecAST := .comp notBoolAST subAST
@[simp] theorem evalAST_leAST (n : Nat) : evalAST leAST n = (decide (n.unpair.1 ≤ n.unpair.2)).toNat := by
  simp only [leAST, evalAST_comp, evalAST_notBoolAST, evalAST_subAST, Nat.sub_eq_zero_iff_le]
  by_cases h : n.unpair.1 ≤ n.unpair.2 <;> simp [h]
attribute [irreducible] andBoolAST orBoolAST leAST

def ltAST : PrimrecAST := .comp leAST (.pair (.comp .succ .left) .right)
@[simp] theorem evalAST_ltAST (n : Nat) : evalAST ltAST n = (decide (n.unpair.1 < n.unpair.2)).toNat := by simp [ltAST]
def eqAST : PrimrecAST := .comp andBoolAST (.pair leAST (.comp leAST (.pair .right .left)))
@[simp] theorem evalAST_eqAST (n : Nat) : evalAST eqAST n = (decide (n.unpair.1 = n.unpair.2)).toNat := by
  simp only [eqAST, evalAST_comp, evalAST_andBoolAST, evalAST_pair, evalAST_leAST, evalAST_right, evalAST_left, Nat.unpair_pair]
  by_cases h1 : n.unpair.1 ≤ n.unpair.2 <;> by_cases h2 : n.unpair.2 ≤ n.unpair.1 <;> simp [h1, h2, Nat.le_antisymm_iff]
attribute [irreducible] ltAST eqAST

def maxAST : PrimrecAST := iteAST ltAST .right .left
@[simp] theorem evalAST_maxAST (n : Nat) : evalAST maxAST n = max n.unpair.1 n.unpair.2 := by
  simp only [maxAST, evalAST_iteAST, evalAST_ltAST, evalAST_right, evalAST_left]
  by_cases h : n.unpair.1 < n.unpair.2
  · simp [h, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]

def divModAST : PrimrecAST :=
  let qr := PrimrecAST.comp .right .right; let q := PrimrecAST.comp .left qr; let r := PrimrecAST.comp .right qr
  let step := iteAST (.comp eqAST (.pair (.comp .succ r) .left)) (.pair (.comp .succ q) .zero) (.pair q (.comp .succ r))
  .comp (.prec .zero step) (.pair .right .left)

private theorem evalAST_divModAST_aux (b a : Nat) : evalAST divModAST (Nat.pair a b) = Nat.pair (a / b) (a % b) := by
  simp only [divModAST, evalAST_comp, evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair]
  induction a with
  | zero => rw [evalAST_prec_zero]; simp; rfl
  | succ a ih =>
    rw [evalAST_prec_succ, ih]
    simp only [evalAST_iteAST, evalAST_comp, evalAST_eqAST, evalAST_pair, evalAST_succ, evalAST_right, evalAST_left,
      evalAST_zero, Nat.unpair_pair]
    by_cases hb : b = 0
    · subst hb; simp
    · have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero hb); have hdm := Nat.div_add_mod a b
      by_cases heq : a % b + 1 = b
      · simp only [heq, decide_true, Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte]
        have ha1 : a + 1 = b * (a / b + 1) := (congrArg (· + 1) hdm.symm).trans (by rw [Nat.add_assoc, heq, Nat.mul_succ])
        rw [ha1, Nat.mul_div_right _ (Nat.pos_of_ne_zero hb), Nat.mul_mod_right]
      · simp only [heq, decide_false, Bool.toNat_false, ↓reduceIte]
        have hlt' : a % b + 1 < b := Nat.lt_of_le_of_ne hlt heq
        have ha1 : a + 1 = a % b + 1 + b * (a / b) := (congrArg (· + 1) hdm.symm).trans (by rw [Nat.add_comm (b * _), Nat.add_right_comm])
        rw [ha1, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hb), Nat.div_eq_of_lt hlt', Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
attribute [irreducible] maxAST divModAST

def divAST : PrimrecAST := .comp .left divModAST
def modAST : PrimrecAST := .comp .right divModAST
@[simp] theorem evalAST_divAST (n : Nat) : evalAST divAST n = n.unpair.1 / n.unpair.2 := by
  simpa [divAST] using congrArg (fun x => x.unpair.1) (evalAST_divModAST_aux n.unpair.2 n.unpair.1)
@[simp] theorem evalAST_modAST (n : Nat) : evalAST modAST n = n.unpair.1 % n.unpair.2 := by
  simpa [modAST] using congrArg (fun x => x.unpair.2) (evalAST_divModAST_aux n.unpair.2 n.unpair.1)
attribute [irreducible] divAST modAST

def bitTestAST : PrimrecAST := .comp modAST (.pair (.comp divAST (.pair .left (.comp pow2AST .right))) (constAST 2))
@[simp] theorem evalAST_bitTestAST (n : Nat) : evalAST bitTestAST n = (n.unpair.1 / Nat.pow 2 n.unpair.2) % 2 := by
  simp [bitTestAST]
theorem bitTest_eq_one_iff_mem (s i : Nat) : (s / Nat.pow 2 i) % 2 = 1 ↔ i ∈ s := by
  simpa [Nat.pow_eq] using (FFL.FirstOrder.Arithmetic.Bootstrapping.nat_mem_iff (x := i) (s := s)).symm
attribute [irreducible] bitTestAST

/-! ### Bounded Quantifiers, Search, Lists, and Strong Recursion -/

def boundedAllAST (pred : PrimrecAST) : PrimrecAST :=
  .prec (constAST 1) (.comp andBoolAST (.pair (.comp .right .right) (.comp pred (.pair .left (.comp .left .right)))))

@[simp] theorem evalAST_boundedAllAST (pred : PrimrecAST) (ctx bound : Nat) :
    evalAST (boundedAllAST pred) (Nat.pair ctx bound) =
      (decide (∀ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0)).toNat := by
  induction bound with
  | zero => simp [boundedAllAST]
  | succ m ih =>
    rw [boundedAllAST, evalAST_prec_succ]
    simp only [evalAST_comp, evalAST_andBoolAST, evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair]
    change ((evalAST (boundedAllAST pred) (Nat.pair ctx m) != 0) && (evalAST pred (Nat.pair ctx m) != 0)).toNat = _
    rw [ih]
    cases hp : decide (∀ i < m, evalAST pred (Nat.pair ctx i) ≠ 0)
    · rw [decide_eq_false (fun h => of_decide_eq_false hp (fun i hi => h i (Nat.lt_succ_of_lt hi)))]; rfl
    · by_cases hm : evalAST pred (Nat.pair ctx m) = 0
      · rw [hm, decide_eq_false (fun h => h m (Nat.lt_succ_self m) hm)]; rfl
      · rw [decide_eq_true (fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exact of_decide_eq_true hp i h; exact hm)]
        simp [hm]
attribute [irreducible] boundedAllAST

def boundedExsAST (pred : PrimrecAST) : PrimrecAST := .comp notBoolAST (boundedAllAST (.comp notBoolAST pred))
@[simp] theorem evalAST_boundedExsAST (pred : PrimrecAST) (ctx bound : Nat) :
    evalAST (boundedExsAST pred) (Nat.pair ctx bound) =
      (decide (∃ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0)).toNat := by
  simp only [boundedExsAST, evalAST_comp, evalAST_boundedAllAST, evalAST_notBoolAST]
  have hiff : (∀ i < bound, (if evalAST pred (Nat.pair ctx i) = 0 then 1 else 0) ≠ 0) ↔
      ¬ ∃ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0 :=
    ⟨fun hall ⟨i, hi, hp⟩ => by have := hall i hi; simp [hp] at this,
     fun hne x hx => by
       have hx0 : evalAST pred (Nat.pair ctx x) = 0 := by by_contra h; exact hne ⟨x, hx, h⟩
       simp [hx0]⟩
  cases hQ : decide (∃ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0)
  · rw [decide_eq_true (hiff.mpr (of_decide_eq_false hQ))]; rfl
  · rw [decide_eq_false (mt hiff.mp (not_not.mpr (of_decide_eq_true hQ)))]; rfl

def findLtAST (pred : PrimrecAST) : PrimrecAST :=
  let i := PrimrecAST.comp .left .right; let ih := PrimrecAST.comp .right .right
  .prec .zero (iteAST (.comp ltAST (.pair ih i)) ih (iteAST (.comp pred (.pair .left i)) i (.comp .succ i)))

private theorem evalAST_findLtAST_succ (pred : PrimrecAST) (ctx m : Nat) :
    evalAST (findLtAST pred) (Nat.pair ctx (m + 1)) =
      if evalAST (findLtAST pred) (Nat.pair ctx m) < m then evalAST (findLtAST pred) (Nat.pair ctx m)
      else if evalAST pred (Nat.pair ctx m) = 0 then m + 1 else m := by
  conv_lhs => unfold findLtAST
  rw [evalAST_prec_succ]
  have hprev : evalAST (.prec .zero (iteAST (.comp ltAST (.pair (.comp .right .right) (.comp .left .right)))
      (.comp .right .right) (iteAST (.comp pred (.pair .left (.comp .left .right)))
        (.comp .left .right) (.comp .succ (.comp .left .right))))) (Nat.pair ctx m) =
      evalAST (findLtAST pred) (Nat.pair ctx m) := rfl
  simp only [evalAST_iteAST, evalAST_comp, evalAST_ltAST, evalAST_pair, evalAST_right, evalAST_left, evalAST_succ,
    Nat.unpair_pair, hprev]
  by_cases hlt : evalAST (findLtAST pred) (Nat.pair ctx m) < m <;> simp [hlt]

private theorem evalAST_findLtAST_none {pred : PrimrecAST} {ctx bound : Nat}
    (h : ¬ ∃ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0) :
    evalAST (findLtAST pred) (Nat.pair ctx bound) = bound := by
  induction bound with
  | zero => simp [findLtAST]
  | succ k ih =>
    have hk := ih fun ⟨i, hi, hp⟩ => h ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    have hpk : evalAST pred (Nat.pair ctx k) = 0 := by by_contra hne; exact h ⟨k, Nat.lt_succ_self k, hne⟩
    rw [evalAST_findLtAST_succ, hk, hpk]; simp

theorem evalAST_findLtAST_lt {pred : PrimrecAST} {ctx bound : Nat}
    (h : ∃ i < bound, evalAST pred (Nat.pair ctx i) ≠ 0) :
    evalAST (findLtAST pred) (Nat.pair ctx bound) < bound ∧
      evalAST pred (Nat.pair ctx (evalAST (findLtAST pred) (Nat.pair ctx bound))) ≠ 0 ∧
      ∀ j < evalAST (findLtAST pred) (Nat.pair ctx bound), evalAST pred (Nat.pair ctx j) = 0 := by
  induction bound with
  | zero => exact False.elim <| h.elim fun _ hi => Nat.not_lt_zero _ hi.1
  | succ m ih =>
    by_cases hm : ∃ i < m, evalAST pred (Nat.pair ctx i) ≠ 0
    · obtain ⟨hlt, hp, hmin⟩ := ih hm
      rw [evalAST_findLtAST_succ]; simp only [hlt, ↓reduceIte]; exact ⟨Nat.lt_succ_of_lt hlt, hp, hmin⟩
    · have heqm := evalAST_findLtAST_none hm
      have hpm : evalAST pred (Nat.pair ctx m) ≠ 0 := by
        rcases h with ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl; exact absurd ⟨i, hlt, hp⟩ hm; exact hp
      rw [evalAST_findLtAST_succ, heqm]; simp only [Nat.lt_irrefl, hpm, ↓reduceIte]
      refine ⟨Nat.lt_succ_self m, hpm, fun j hj => ?_⟩; by_contra hne; exact hm ⟨j, hj, hne⟩
attribute [irreducible] boundedExsAST findLtAST

def listCode : List Nat → Nat | [] => 0 | x :: xs => Nat.pair x (listCode xs) + 1
@[simp] theorem natToList_listCode (l : List Nat) : Nat.natToList (listCode l) = l := by
  induction l with | nil => simp [listCode, Nat.natToList] | cons _ _ ih => simp [listCode, Nat.natToList, ih]
@[simp] theorem listCode_natToList (e : Nat) : listCode (Nat.natToList e) = e := by
  induction e using Nat.strong_induction_on with
  | h e ih => cases e with
    | zero => simp [Nat.natToList, listCode]
    | succ m => simp [Nat.natToList, listCode, ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))]
theorem natToList_length_le (e : Nat) : (Nat.natToList e).length ≤ e := by
  induction e using Nat.strong_induction_on with
  | h e ih => cases e with
    | zero => simp [Nat.natToList]
    | succ m =>
      simpa [Nat.natToList] using Nat.succ_le_succ <|
        Nat.le_trans (ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))) (Nat.unpair_right_le m)

def natToListAST : PrimrecAST := idAST
def listNilAST : PrimrecAST := .zero
def listConsAST : PrimrecAST := .comp .succ idAST
@[simp] theorem evalAST_listConsAST (hd tl : Nat) : evalAST listConsAST (Nat.pair hd tl) = Nat.pair hd tl + 1 := by
  simp [listConsAST]
def listHeadAST : PrimrecAST := iteAST idAST (.comp .left predAST) .zero
def listTailAST : PrimrecAST := iteAST idAST (.comp .right predAST) .zero
@[simp] theorem evalAST_listHeadAST (e : Nat) : evalAST listHeadAST e = (Nat.natToList e).headD 0 := by
  cases e <;> simp [listHeadAST, Nat.natToList]
@[simp] theorem evalAST_listTailAST (e : Nat) : evalAST listTailAST e = listCode (Nat.natToList e).tail := by
  cases e <;> simp [listTailAST, Nat.natToList, listCode]
attribute [irreducible] listConsAST listHeadAST listTailAST

def listDropAST : PrimrecAST := .prec idAST (.comp listTailAST (.comp .right .right))
@[simp] theorem evalAST_listDropAST (e i : Nat) :
    evalAST listDropAST (Nat.pair e i) = listCode ((Nat.natToList e).drop i) := by
  induction i with
  | zero => simp [listDropAST]
  | succ i ih =>
    rw [listDropAST, evalAST_prec_succ]; simp only [evalAST_comp, evalAST_listTailAST, evalAST_right, Nat.unpair_pair]
    change listCode (Nat.natToList (evalAST listDropAST (Nat.pair e i))).tail = _
    rw [ih, natToList_listCode, List.tail_drop]
attribute [irreducible] listDropAST

def listGetD0AST : PrimrecAST := .comp listHeadAST listDropAST
@[simp] theorem evalAST_listGetD0AST (e i : Nat) : evalAST listGetD0AST (Nat.pair e i) = (Nat.natToList e).getD i 0 := by
  simp only [listGetD0AST, evalAST_comp, evalAST_listDropAST, evalAST_listHeadAST, natToList_listCode]
  induction (Nat.natToList e) generalizing i with | nil => simp | cons _ _ _ => cases i <;> simp

def listGetDAST : PrimrecAST :=
  let rem := PrimrecAST.comp listDropAST (.pair .left (.comp .left .right))
  iteAST rem (.comp listHeadAST rem) (.comp .right .right)
@[simp] theorem evalAST_listGetDAST (e i d : Nat) :
    evalAST listGetDAST (Nat.pair e (Nat.pair i d)) = (Nat.natToList e).getD i d := by
  simp only [listGetDAST, evalAST_iteAST, evalAST_comp, evalAST_listDropAST, evalAST_pair, evalAST_left, evalAST_right,
    Nat.unpair_pair, evalAST_listHeadAST, natToList_listCode]
  generalize Nat.natToList e = l; induction l generalizing i with
  | nil => simp [listCode]
  | cons _ _ ih => cases i with | zero => simp [listCode] | succ i => simpa only [List.drop_succ_cons, List.getD_cons_succ] using ih i

def listLenAST : PrimrecAST := .comp (findLtAST (.comp notBoolAST listDropAST)) (.pair idAST (.comp .succ idAST))
@[simp] theorem evalAST_listLenAST (e : Nat) : evalAST listLenAST e = (Nat.natToList e).length := by
  have hex : ∃ i < e + 1, evalAST (.comp notBoolAST listDropAST) (Nat.pair e i) ≠ 0 :=
    ⟨(Nat.natToList e).length, Nat.lt_succ_of_le (natToList_length_le e), by simp [listCode]⟩
  obtain ⟨_, hp, hmin⟩ := evalAST_findLtAST_lt hex
  have hle : (Nat.natToList e).length ≤ evalAST listLenAST e := by
    simp only [listLenAST, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_succ] at hp ⊢
    simp only [evalAST_notBoolAST, evalAST_listDropAST] at hp
    let k := evalAST (findLtAST (.comp notBoolAST listDropAST)) (Nat.pair e (e + 1))
    have hdrop0 : listCode ((Nat.natToList e).drop k) = 0 := by by_contra hne; simp [k, hne] at hp
    exact List.drop_eq_nil_iff.mp (by simpa [Nat.natToList] using congrArg Nat.natToList hdrop0)
  have hge : evalAST listLenAST e ≤ (Nat.natToList e).length := by
    by_contra hlt; have hj := hmin (Nat.natToList e).length (by simpa [listLenAST] using Nat.gt_of_not_le hlt)
    simp [listCode] at hj
  exact Nat.le_antisymm hge hle
attribute [irreducible] listGetD0AST listGetDAST listLenAST

def listFoldlAST (step : PrimrecAST) : PrimrecAST :=
  let loop := PrimrecAST.prec (.comp .right .right)
    (.comp step (.pair (.comp .left .left) (.pair (.comp .right .right)
      (.comp listGetD0AST (.pair (.comp .left (.comp .right .left)) (.comp .left .right))))))
  .comp loop (.pair idAST (.comp listLenAST (.comp .left .right)))
@[simp] theorem evalAST_listFoldlAST (step : PrimrecAST) (ctx e acc0 : Nat) :
    evalAST (listFoldlAST step) (Nat.pair ctx (Nat.pair e acc0)) =
      (Nat.natToList e).foldl (fun acc x => evalAST step (Nat.pair ctx (Nat.pair acc x))) acc0 := by
  let p := Nat.pair ctx (Nat.pair e acc0); let f := fun acc x => evalAST step (Nat.pair ctx (Nat.pair acc x))
  have hrec : ∀ m ≤ (Nat.natToList e).length,
      evalAST (.prec (.comp .right .right) (.comp step (.pair (.comp .left .left)
        (.pair (.comp .right .right) (.comp listGetD0AST (.pair (.comp .left (.comp .right .left)) (.comp .left .right)))))))
        (Nat.pair p m) = ((Nat.natToList e).take m).foldl f acc0 := fun m hm => by
    induction m with
    | zero => simp [p]
    | succ m ih =>
      rw [evalAST_prec_succ, ih (Nat.le_of_succ_le hm)]; have hm' : m < (Nat.natToList e).length := hm
      have htake : (Nat.natToList e).take (m + 1) = (Nat.natToList e).take m ++ [(Nat.natToList e).getD m 0] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.toList_some, Option.getD_some]
      rw [htake, List.foldl_append]
      simp only [evalAST_comp, evalAST_pair, evalAST_left, evalAST_right, evalAST_listGetD0AST, Nat.unpair_pair,
        List.foldl_cons, List.foldl_nil, p, f]
  simpa [listFoldlAST, p, f, List.take_length] using hrec (Nat.natToList e).length (Nat.le_refl _)
attribute [irreducible] listFoldlAST

def listRevAST : PrimrecAST :=
  .comp (listFoldlAST (.comp listConsAST (.pair (.comp .right .right) (.comp .left .right)))) (.pair .zero (.pair idAST .zero))
@[simp] theorem evalAST_listRevAST (e : Nat) : evalAST listRevAST e = listCode (Nat.natToList e).reverse := by
  simp only [listRevAST, evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST, evalAST_left, evalAST_right,
    evalAST_listFoldlAST, Nat.unpair_pair, evalAST_listConsAST]
  have h : ∀ (l acc : List Nat), l.foldl (fun a x => Nat.pair x a + 1) (listCode acc) = listCode (l.reverse ++ acc) :=
    fun l => by induction l with | nil => intro acc; simp | cons hd tl ih => intro acc; simpa [listCode, List.reverse_cons, List.append_assoc] using ih (hd :: acc)
  simpa [listCode] using h (Nat.natToList e) []
attribute [irreducible] listRevAST

def listSnocAST : PrimrecAST := .comp listRevAST (.comp listConsAST (.pair .right (.comp listRevAST .left)))
@[simp] theorem evalAST_listSnocAST (e x : Nat) :
    evalAST listSnocAST (Nat.pair e x) = listCode (Nat.natToList e ++ [x]) := by simp [listSnocAST, Nat.natToList]

def listFoldrAST (step : PrimrecAST) : PrimrecAST :=
  .comp (listFoldlAST (.comp step (.pair .left (.pair (.comp .right .right) (.comp .left .right)))))
    (.pair .left (.pair (.comp listRevAST (.comp .left .right)) (.comp .right .right)))
@[simp] theorem evalAST_listFoldrAST (step : PrimrecAST) (ctx e acc0 : Nat) :
    evalAST (listFoldrAST step) (Nat.pair ctx (Nat.pair e acc0)) =
      (Nat.natToList e).foldr (fun x acc => evalAST step (Nat.pair ctx (Nat.pair x acc))) acc0 := by
  simp [listFoldrAST, List.foldl_reverse]
attribute [irreducible] listSnocAST listFoldrAST

def listBuildAST (elem : PrimrecAST) : PrimrecAST :=
  .prec .zero (.comp listSnocAST (.pair (.comp .right .right) (.comp elem (.pair .left (.comp .left .right)))))
@[simp] theorem evalAST_listBuildAST (elem : PrimrecAST) (ctx n : Nat) :
    evalAST (listBuildAST elem) (Nat.pair ctx n) =
      listCode ((List.range n).map (fun i => evalAST elem (Nat.pair ctx i))) := by
  induction n with
  | zero => simp [listBuildAST, listCode]
  | succ m ih =>
    rw [listBuildAST, evalAST_prec_succ]
    simp only [evalAST_comp, evalAST_listSnocAST, evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair]
    change listCode (Nat.natToList (evalAST (listBuildAST elem) (Nat.pair ctx m)) ++ [evalAST elem (Nat.pair ctx m)]) = _
    rw [ih, natToList_listCode, List.range_succ, List.map_append, List.map_singleton]
attribute [irreducible] listBuildAST

def listMapAST (elem : PrimrecAST) : PrimrecAST :=
  .comp (listBuildAST (.comp elem (.pair (.comp .left .left) (.comp listGetD0AST (.pair (.comp .right .left) .right)))))
    (.pair idAST (.comp listLenAST .right))
@[simp] theorem evalAST_listMapAST (elem : PrimrecAST) (ctx e : Nat) :
    evalAST (listMapAST elem) (Nat.pair ctx e) =
      listCode ((Nat.natToList e).map (fun x => evalAST elem (Nat.pair ctx x))) := by
  simp only [listMapAST, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_listLenAST, evalAST_right, Nat.unpair_pair,
    evalAST_listBuildAST, evalAST_left, evalAST_listGetD0AST]
  congr 1; apply List.ext_getElem; · simp
  · intro i _ h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
attribute [irreducible] listMapAST

def strongTableAST (step : PrimrecAST) : PrimrecAST :=
  .prec .zero (.comp listSnocAST (.pair (.comp .right .right) (.comp step (.pair .left .right))))
def strongRecAST (step : PrimrecAST) : PrimrecAST := .comp step (.pair .left (.pair .right (strongTableAST step)))
theorem evalAST_strongTableAST (step : PrimrecAST) (ctx n : Nat) :
    evalAST (strongTableAST step) (Nat.pair ctx n) =
      listCode ((List.range n).map (fun j => evalAST (strongRecAST step) (Nat.pair ctx j))) := by
  induction n with
  | zero => simp [strongTableAST, listCode]
  | succ m ih =>
    rw [strongTableAST, evalAST_prec_succ]
    simp only [evalAST_comp, evalAST_listSnocAST, evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair]
    have hdef : evalAST step (Nat.pair ctx (Nat.pair m (evalAST (strongTableAST step) (Nat.pair ctx m)))) =
        evalAST (strongRecAST step) (Nat.pair ctx m) := by simp [strongRecAST]
    change listCode (Nat.natToList (evalAST (strongTableAST step) (Nat.pair ctx m)) ++
      [evalAST step (Nat.pair ctx (Nat.pair m (evalAST (strongTableAST step) (Nat.pair ctx m))))]) = _
    rw [hdef, ih, natToList_listCode, List.range_succ, List.map_append, List.map_singleton]
theorem evalAST_strongRecAST (step : PrimrecAST) (ctx n : Nat) :
    evalAST (strongRecAST step) (Nat.pair ctx n) =
      evalAST step (Nat.pair ctx (Nat.pair n
        (listCode ((List.range n).map (fun j => evalAST (strongRecAST step) (Nat.pair ctx j)))))) := by
  conv_lhs => unfold strongRecAST
  simp only [evalAST_comp, evalAST_pair, evalAST_left, evalAST_right, Nat.unpair_pair]; rw [evalAST_strongTableAST]
attribute [irreducible] strongTableAST strongRecAST

def binderHist (q : Nat → Nat) (step : Nat → Nat → Nat → Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | e + 1, a =>
    let hSame := binderHist q step e a; let hNext := binderHist q step e (q a)
    hSame ++ [step a e (listCode hSame) (listCode hNext)]
def binderRec (q : Nat → Nat) (step : Nat → Nat → Nat → Nat → Nat) (a e : Nat) : Nat :=
  step a e (listCode (binderHist q step e a)) (listCode (binderHist q step e (q a)))
theorem binderHist_eq_map (q : Nat → Nat) (step : Nat → Nat → Nat → Nat → Nat) :
    ∀ (e a : Nat), binderHist q step e a = (List.range e).map (binderRec q step a)
  | 0, _ => rfl | e + 1, a => by simp [binderHist, binderRec, List.range_succ, binderHist_eq_map q step e a]
theorem binderRec_eq (q : Nat → Nat) (step : Nat → Nat → Nat → Nat → Nat) (a e : Nat) :
    binderRec q step a e = step a e (listCode ((List.range e).map (binderRec q step a)))
      (listCode ((List.range e).map (binderRec q step (q a)))) := by simp [binderRec, ← binderHist_eq_map]

def qIterAST (qParam : PrimrecAST) : PrimrecAST := .prec idAST (.comp qParam (.comp .right .right))
@[simp] theorem evalAST_qIterAST (qParam : PrimrecAST) (a k : Nat) :
    evalAST (qIterAST qParam) (Nat.pair a k) = (evalAST qParam)^[k] a := by
  induction k generalizing a with
  | zero => simp [qIterAST]
  | succ k ih =>
    rw [qIterAST, evalAST_prec_succ]; simp only [evalAST_comp, evalAST_right, Nat.unpair_pair]
    change evalAST qParam (evalAST (qIterAST qParam) (Nat.pair a k)) = _; rw [ih, Function.iterate_succ_apply']
attribute [irreducible] qIterAST

def strongRecBinderAST (qParam step : PrimrecAST) : PrimrecAST :=
  let initRow := PrimrecAST.comp (listBuildAST .zero) (.pair .zero (.comp .succ (.comp .succ .right)))
  let prev_in := PrimrecAST.comp .right (.comp .right .left)
  let hSame := PrimrecAST.comp listGetD0AST (.pair prev_in .right)
  let hNext := PrimrecAST.comp listGetD0AST (.pair prev_in (.comp .succ .right))
  let val := PrimrecAST.comp step (.pair (.comp (qIterAST qParam) (.pair (.comp .left (.comp .left .left)) .right))
    (.pair (.comp .left (.comp .right .left)) (.pair hSame hNext)))
  let nextRow := PrimrecAST.comp (listBuildAST (.comp listSnocAST (.pair hSame val)))
    (.pair idAST (.comp predAST (.comp listLenAST (.comp .right .right))))
  let finalRow := PrimrecAST.comp (.prec initRow nextRow) (.pair idAST .right)
  .comp step (.pair .left (.pair .right
    (.pair (.comp listGetD0AST (.pair finalRow .zero)) (.comp listGetD0AST (.pair finalRow (constAST 1))))))

theorem evalAST_strongRecBinderAST (qParam step : PrimrecAST) (a0 e0 : Nat) :
    evalAST (strongRecBinderAST qParam step) (Nat.pair a0 e0) =
      binderRec (evalAST qParam)
        (fun a e hSame hNext => evalAST step (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))) a0 e0 := by
  let q := evalAST qParam
  let st := fun a e hSame hNext => evalAST step (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  let p := Nat.pair a0 e0
  let initRow := PrimrecAST.comp (listBuildAST .zero) (.pair .zero (.comp .succ (.comp .succ .right)))
  let hSame := PrimrecAST.comp listGetD0AST (.pair (.comp .right (.comp .right .left)) .right)
  let hNext := PrimrecAST.comp listGetD0AST (.pair (.comp .right (.comp .right .left)) (.comp .succ .right))
  let rowElem := PrimrecAST.comp listSnocAST (.pair hSame
    (.comp step (.pair (.comp (qIterAST qParam) (.pair (.comp .left (.comp .left .left)) .right))
      (.pair (.comp .left (.comp .right .left)) (.pair hSame hNext)))))
  let nextRow := PrimrecAST.comp (listBuildAST rowElem)
    (.pair idAST (.comp predAST (.comp listLenAST (.comp .right .right))))
  have hrow : ∀ e ≤ e0, evalAST (.prec initRow nextRow) (Nat.pair p e) =
      listCode ((List.range (e0 + 2 - e)).map (fun k => listCode (binderHist q st e (q^[k] a0)))) := fun e he => by
    induction e with
    | zero => simp [initRow, p, binderHist, listCode]
    | succ e ih =>
      rw [evalAST_prec_succ, ih (Nat.le_of_succ_le he)]
      simp only [nextRow, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_predAST, evalAST_listLenAST,
        evalAST_right, Nat.unpair_pair, natToList_listCode, List.length_map, List.length_range, evalAST_listBuildAST]
      rw [Nat.sub_sub]; congr 1; apply List.ext_getElem; · simp
      · intro k hk1 _
        rw [List.length_map, List.length_range, ← Nat.sub_sub] at hk1
        have hk1' : k + 1 < e0 + 2 - e := Nat.lt_sub_iff_add_lt.mp hk1; have hk0 := Nat.lt_of_succ_lt hk1'
        simp only [List.getElem_map, List.getElem_range, rowElem, hSame, hNext, p, evalAST_comp, evalAST_pair,
          evalAST_left, evalAST_right, evalAST_succ, Nat.unpair_pair, evalAST_listSnocAST, evalAST_listGetD0AST,
          evalAST_qIterAST, natToList_listCode]
        have hg0 : ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q st e (q^[j] a0)))).getD k 0 =
            listCode (binderHist q st e (q^[k] a0)) := by simp [List.getD_eq_getElem?_getD, List.getElem?_range hk0]
        have hg1 : ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q st e (q^[j] a0)))).getD (k + 1) 0 =
            listCode (binderHist q st e (q (q^[k] a0))) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_range hk1', Function.iterate_succ_apply']
        rw [hg0, hg1, natToList_listCode]; rfl
  have he0 := hrow e0 (Nat.le_refl _); rw [Nat.add_sub_cancel_left] at he0
  unfold strongRecBinderAST
  simp only [evalAST_comp, evalAST_pair, evalAST_left, evalAST_right, evalAST_idAST, evalAST_zero, evalAST_constAST,
    Nat.unpair_pair, evalAST_listGetD0AST]
  rw [show evalAST (.prec initRow nextRow) (Nat.pair (Nat.pair a0 e0) e0) = _ from he0, natToList_listCode]; rfl
attribute [irreducible] strongRecBinderAST

end PNP.ReifiedPartrec
