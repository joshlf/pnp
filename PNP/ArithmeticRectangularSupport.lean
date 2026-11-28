import PNP.ArithmeticFiniteCollection
import PNP.ArithmeticRawProgramDiagonal
import PNP.ArithmeticRectangularResidual

/-! PA collects first-successful-channel support into two internal vectors.
The resulting support need not be effectively selectable from the parameter. -/
namespace PNP.ArithmeticRectangularSupport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticEvaluator
open PNP.ArithmeticFiniteCollection PNP.ArithmeticRawProgramDiagonal
open PNP.ArithmeticRectangularRows PNP.ArithmeticRectangularResidual
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

def stageDef : ArithmeticSemisentence 3 := “p e n. p≤n ∧ !fastDef e n”
@[simp] theorem stageDef_eval (p e n : V) :
    stageDef.Evalb ![p,e,n] ↔ p≤n ∧ Fast e n := by
  simp [stageDef,Semiformula.eval_substs,Matrix.fun_eq_vec_two]

/-- A single internal bound covers a successful test in every inhabited channel. -/
theorem successful_channel_bound (p : V) : ∃ H, p≤H ∧
    ∀ e<p, (∃ n, p≤n ∧ Fast e n) → ∃ n≤H, p≤n ∧ Fast e n := by
  simpa [Bounds] using (finite_collection stageDef p p)

theorem pa_successful_channel_bound : Peano ⊢
    (“∀ p, ∃ H, p≤H ∧ ∀ e<p, (∃ n, p≤n ∧ !fastDef e n) →
      ∃ n≤H, p≤n ∧ !fastDef e n” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two] using
    (successful_channel_bound (V := M))

theorem first_le_bound {p H : V}
    (hH : ∀ e<p, (∃ n, p≤n ∧ Fast e n) → ∃ n≤H, p≤n ∧ Fast e n)
    {e n : V} (he : e<p) (hn : First p e n) : n≤H := by
  obtain ⟨m,hmH,hmp,hmF⟩ := hH e he ⟨n,hn.1,hn.2.1⟩
  have hnm : n≤m := by
    by_contra h
    exact hn.2.2 m hmp (lt_of_not_ge h) hmF
  exact le_trans hnm hmH

def Active (p e : V) : Prop := ∃ n, First p e n ∧
  evaluate e (testWord e n) (power 2 n)=1

def activeDef : ArithmeticSemisentence 2 :=
  “p e. ∃ n, !firstDef p e n ∧ ∃ x t, !testWordDef x e n ∧
    !powerDef t n 2 ∧ !evaluateDef 1 e x t”
@[simp] theorem activeDef_eval (p e : V) : activeDef.Evalb ![p,e] ↔ Active p e := by
  simp [activeDef,Active,Semiformula.eval_substs,Matrix.fun_eq_vec_three,eq_comm]

/-- Entry data is chosen only by finite PA choice, with a default zero entry
for every inactive channel. -/
def Entry (d i a n : V) : Prop := a<2 ∧ n≤height d ∧
  (a=1 ↔ Active (channels d) i) ∧
  (a=1 → First (channels d) i n ∧ evaluate i (testWord i n) (power 2 n)=1)

def entryDef : ArithmeticSemisentence 4 :=
  “d i a n. ∃ p H, !channelsDef p d ∧ !heightDef H d ∧ a<2 ∧ n≤H ∧
    (a=1 ↔ !activeDef p i) ∧
    (a=1 → !firstDef p i n ∧ ∃ x t, !testWordDef x i n ∧
      !powerDef t n 2 ∧ !evaluateDef 1 i x t)”
@[simp] theorem entryDef_eval (d i a n : V) :
    entryDef.Evalb ![d,i,a,n] ↔ Entry d i a n := by
  simp [entryDef,Entry,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three,eq_comm]

/-- Each bounded channel has admissible data, whether or not it ever succeeds. -/
theorem entry_exists {p H : V}
    (hH : ∀ e<p, (∃ n, p≤n ∧ Fast e n) → ∃ n≤H, p≤n ∧ Fast e n)
    {i : V} (hi : i<p) : ∃ a n, Entry ⟪p,H⟫ i a n := by
  classical
  by_cases h : Active p i
  · obtain ⟨n,hn,hfalse⟩ := h
    refine ⟨1,n,?_,?_,?_,?_⟩
    · norm_num
    · simpa [height] using first_le_bound hH hi hn
    · simpa [channels] using (show (1 : V)=1 ↔ Active p i from ⟨fun _ => ⟨n,hn,hfalse⟩,fun _ => rfl⟩)
    · intro _
      simpa [channels] using And.intro hn hfalse
  · refine ⟨0,0,?_,?_,?_,?_⟩
    · norm_num
    · simp
    · simp [channels,h]
    · simp

def Support (d v : V) : Prop := TableData d v ∧
  ∀ x, Family (channels d) x ↔ VectorLanguage d v x

def supportDef : ArithmeticSemisentence 2 :=
  “d v. !tableDataDef d v ∧ ∃ p, !channelsDef p d ∧
    ∀ x, (!familyDef p x ↔ !vectorLanguage d v x)”
@[simp] theorem supportDef_eval (d v : V) :
    supportDef.Evalb ![d,v] ↔ Support d v := by
  simp [supportDef,Support,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three]

/-- The internal activity and length vectors represent the entire raw-program
family, uniformly on all raw input codes. -/
theorem support_exists (p : V) : ∃ H v, p≤H ∧ Support ⟪p,H⟫ v := by
  obtain ⟨H,hp,hH⟩ := successful_channel_bound p
  obtain ⟨a,n,ha,hla,hn,hln,hentries⟩ := finite_choice_two entryDef ⟪p,H⟫ p
    (fun i hi => by simpa only [entryDef_eval] using entry_exists hH hi)
  have entries : ∀ i<p, Entry ⟪p,H⟫ i (znth a i) (znth n i) := by
    intro i hi
    exact (entryDef_eval _ _ _ _).mp (hentries i hi)
  refine ⟨H,⟪a,n⟫,hp,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · simpa [activity,channels] using ha
    · intro i hi
      have hi' : i<p := by simpa [activity,channels,hla] using hi
      simpa [activity,channels] using (entries i hi').1
    · simpa [activity,channels] using hla
    · simpa [lengths,height] using hn
    · simpa [lengths,height,channels] using hln
    · intro i hi
      have hi' : i<p := by simpa [channels] using hi
      simpa [lengths,height] using (entries i hi').2.1
  · intro x
    simp only [VectorLanguage,Family,channels,activity,lengths,height,pi₁_pair,pi₂_pair]
    constructor
    · rintro ⟨e,he,m,hm,hx,hfalse⟩
      have hd := entries e he
      have hea : znth a e=1 := hd.2.2.1.mpr (by simpa [channels] using ⟨m,hm,hfalse⟩)
      have hfirst := (hd.2.2.2 hea).1
      have heq : m=znth n e := first_unique hm (by simpa [channels] using hfirst)
      exact ⟨e,he,hea,by simpa [height] using hd.2.1,heq ▸ hx⟩
    · rintro ⟨e,he,hea,_,hx⟩
      have hd := (entries e he).2.2.2 hea
      exact ⟨e,he,znth n e,by simpa [channels] using hd.1,hx,hd.2⟩

/-- The concrete support representation required by the variable-length
compiler is a PA theorem, with no externally chosen support function. -/
theorem pa_support_representation : Peano ⊢
    (“∀ p, ∃ H d v, p≤H ∧ !pairDef d p H ∧ !supportDef d v” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two] using
    (support_exists (V := M))

end PNP.ArithmeticRectangularSupport
