import PNP.ArithmeticFiniteCollection
import PNP.ArithmeticRawProgramDiagonal
import PNP.ArithmeticRectangularResidual

/-!
# PA Support Representation for the Raw-Program Diagonal Family (`PNP.ArithmeticRectangularSupport`)

This module uses PA finite collection and paired finite choice
(`ArithmeticFiniteCollection`) to represent `ArithmeticRawProgramDiagonal.Family p`
as a rectangular table `VectorLanguage ⟪p, H⟫ ⟪a, n⟫` inside any model of PA:

1. `successful_channel_bound` / `pa_successful_channel_bound` apply
   `finite_collection` to find a single height bound `H ≥ p` covering at least
   one fast stage `n ≤ H` for every channel `e < p` that ever halts fast; hence
   every channel's *least* fast stage also satisfies `n ≤ H` (`first_le_bound`).
2. `entry_exists` and `finite_choice_two` select an HFS activity bit vector `a`
   and an HFS length vector `n` of length `p` recording, for each active channel
   `i < p`, its unique least fast stage `n_i ≤ H` (and `(0, 0)` for inactive
   channels).
3. `support_exists` and `pa_support_representation` prove in PA that
   `TableData ⟪p, H⟫ ⟪a, n⟫` holds and `Family p x ↔ VectorLanguage ⟪p, H⟫ ⟪a, n⟫ x`
   for all raw input codes `x`.

**Scope boundary:** This is a classical PA existence theorem; the support
vectors `(a, n)` and height `H` need not be effectively computable from `p`.
-/
namespace PNP.ArithmeticRectangularSupport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticEvaluator
open PNP.ArithmeticFiniteCollection PNP.ArithmeticRawProgramDiagonal
open PNP.ArithmeticRectangularRows PNP.ArithmeticRectangularResidual
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Formula asserting that stage `n ≥ p` is a fast halting stage (`Fast e n`)
for channel `e`. -/
def stageDef : ArithmeticSemisentence 3 := “p e n. p≤n ∧ !fastDef e n”

/-- Semantic evaluation of `stageDef` in any model of PA. -/
@[simp] theorem stageDef_eval (p e n : V) :
    stageDef.Evalb ![p,e,n] ↔ p≤n ∧ Fast e n := by
  simp [stageDef,Semiformula.eval_substs,Matrix.fun_eq_vec_two]

/-- Model-level collection bound: for every `p`, there exists `H ≥ p` such that
every channel `e < p` with any fast stage `≥ p` has a fast stage `n ≤ H`. -/
theorem successful_channel_bound (p : V) : ∃ H, p≤H ∧
    ∀ e<p, (∃ n, p≤n ∧ Fast e n) → ∃ n≤H, p≤n ∧ Fast e n := by
  simpa [Bounds] using (finite_collection stageDef p p)

/-- Syntactic PA theorem for `successful_channel_bound`. -/
theorem pa_successful_channel_bound : Peano ⊢
    (“∀ p, ∃ H, p≤H ∧ ∀ e<p, (∃ n, p≤n ∧ !fastDef e n) →
      ∃ n≤H, p≤n ∧ !fastDef e n” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two] using
    (successful_channel_bound (V := M))

/-- Any bound `H` witnessing at least one fast stage per inhabited channel
automatically bounds the *least* fast stage `First p e n` (`n ≤ H`). -/
theorem first_le_bound {p H : V}
    (hH : ∀ e<p, (∃ n, p≤n ∧ Fast e n) → ∃ n≤H, p≤n ∧ Fast e n)
    {e n : V} (he : e<p) (hn : First p e n) : n≤H := by
  obtain ⟨m,hmH,hmp,hmF⟩ := hH e he ⟨n,hn.1,hn.2.1⟩
  have hnm : n≤m := by
    by_contra h
    exact hn.2.2 m hmp (lt_of_not_ge h) hmF
  exact le_trans hnm hmH

/-- Channel `e` is active at cutoff `p` iff it has a least fast stage `n ≥ p`
at which `evaluate e (testWord e n) (2^n) = 1` (`false`, so the diagonal flips
it to accept). -/
def Active (p e : V) : Prop := ∃ n, First p e n ∧
  evaluate e (testWord e n) (power 2 n)=1

/-- Arithmetic formula defining `Active p e`. -/
def activeDef : ArithmeticSemisentence 2 :=
  “p e. ∃ n, !firstDef p e n ∧ ∃ x t, !testWordDef x e n ∧
    !powerDef t n 2 ∧ !evaluateDef 1 e x t”

/-- Semantic evaluation of `activeDef` in any model of PA. -/
@[simp] theorem activeDef_eval (p e : V) : activeDef.Evalb ![p,e] ↔ Active p e := by
  simp [activeDef,Active,Semiformula.eval_substs,Matrix.fun_eq_vec_three,eq_comm]

/-- Admissible per-channel table entry `(a, n)` for channel `i` under dimension
pair `d = ⟪p, H⟫`: `a ∈ {0, 1}` indicates `Active p i`, `n ≤ H`, and when
`a = 1`, `n` is the unique least fast stage with output `1` (`false`). Inactive
channels may take `(0, 0)`. -/
def Entry (d i a n : V) : Prop := a<2 ∧ n≤height d ∧
  (a=1 ↔ Active (channels d) i) ∧
  (a=1 → First (channels d) i n ∧ evaluate i (testWord i n) (power 2 n)=1)

/-- Arithmetic formula defining `Entry d i a n`. -/
def entryDef : ArithmeticSemisentence 4 :=
  “d i a n. ∃ p H, !channelsDef p d ∧ !heightDef H d ∧ a<2 ∧ n≤H ∧
    (a=1 ↔ !activeDef p i) ∧
    (a=1 → !firstDef p i n ∧ ∃ x t, !testWordDef x i n ∧
      !powerDef t n 2 ∧ !evaluateDef 1 i x t)”

/-- Semantic evaluation of `entryDef` in any model of PA. -/
@[simp] theorem entryDef_eval (d i a n : V) :
    entryDef.Evalb ![d,i,a,n] ↔ Entry d i a n := by
  simp [entryDef,Entry,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three,eq_comm]

/-- Given a channel bound `H`, every channel `i < p` admits a valid entry pair
`(a, n)` (active channels use their least fast stage `≤ H`; inactive channels
default to `(0, 0)`). -/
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

/-- Support predicate stating that `(d, v)` is valid `TableData` whose
rectangular `VectorLanguage d v` agrees with `Family (channels d)` on every raw
input `x`. -/
def Support (d v : V) : Prop := TableData d v ∧
  ∀ x, Family (channels d) x ↔ VectorLanguage d v x

/-- Arithmetic formula defining `Support d v`. -/
def supportDef : ArithmeticSemisentence 2 :=
  “d v. !tableDataDef d v ∧ ∃ p, !channelsDef p d ∧
    ∀ x, (!familyDef p x ↔ !vectorLanguage d v x)”

/-- Semantic evaluation of `supportDef` in any model of PA. -/
@[simp] theorem supportDef_eval (d v : V) :
    supportDef.Evalb ![d,v] ↔ Support d v := by
  simp [supportDef,Support,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three]

/-- Model-level support existence in PA: for every cutoff `p`, there exist
`H ≥ p` and packed support vectors `v = ⟪a, n⟫` satisfying `Support ⟪p, H⟫ v`. -/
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

/-- Syntactic PA theorem asserting that every cutoff `p` has a rectangular
support representation `(H, d = ⟪p, H⟫, v)` with `p ≤ H`, with no externally
chosen support function. -/
theorem pa_support_representation : Peano ⊢
    (“∀ p, ∃ H d v, p≤H ∧ !pairDef d p H ∧ !supportDef d v” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two] using
    (support_exists (V := M))

end PNP.ArithmeticRectangularSupport
