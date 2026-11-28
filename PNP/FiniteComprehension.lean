import PNP.WordNormalization

/-! Finite comprehension for each fixed arithmetic formula. The induction uses
full PA with the parameter held fixed; no bounded-complexity truth predicate or
Σ₁ comprehension for an arbitrary formula is assumed. -/
namespace PNP.FiniteComprehension
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization

variable {V : Type*} [ORingStructure V]

/-- A binary HFS sequence of exactly the specified length. -/
def BitVector [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s n : V) : Prop := Word s ∧ lh s = n

/-- Arguments are (sequence, length), with no membership formula embedded. -/
def bitVectorDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “s n. !wordDef s ∧ !lhDef n s”

/-- Semantic evaluation law for `bitVectorDef`: holds in any `𝗜𝚺₁` model iff `BitVector s n`. -/
@[simp] theorem bitVectorDef_eval [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s n : V) :
    bitVectorDef.val.Evalb ![s,n] ↔ BitVector s n := by
  simp [bitVectorDef, BitVector, eq_comm]

instance bitVector_defined [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₀-Relation[V] BitVector via bitVectorDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact bitVectorDef_eval _ _
instance bitVector_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₀-Relation[V] BitVector := bitVector_defined.to_definable

/-- Arguments are (fixed parameter, fresh induction bound, sequence). -/
def comprehension (B : ArithmeticSemisentence 2) : ArithmeticSemisentence 3 :=
  “p n s. !bitVectorDef.val s n ∧ ∀ i < n, (!znthDef.val 1 s i ↔ !B p i)”

/-- `s` is a length-`n` binary HFS vector whose `i`-th bit equals `1` iff `B(p, i)` holds for every `i < n`. -/
def Comprehends [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (B : ArithmeticSemisentence 2) (p n s : V) : Prop :=
  BitVector s n ∧ ∀ i < n, (znth s i = 1 ↔ B.Evalb ![p,i])

/-- Semantic evaluation law for the arithmetic formula `comprehension B` in any `𝗜𝚺₁` model. -/
@[simp] theorem comprehension_eval [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (B : ArithmeticSemisentence 2) (p n s : V) :
    (comprehension B).Evalb ![p,n,s] ↔ Comprehends B p n s := by
  simp [comprehension, Comprehends, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
    eq_comm]

private def existence (B : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “n p. ∃ s, !(comprehension B) p n s”

private theorem existence_eval [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (B : ArithmeticSemisentence 2) (n p : V) :
    (existence B).Evalb ![n,p] ↔ ∃ s, Comprehends B p n s := by
  simp [existence, Semiformula.eval_substs, Matrix.fun_eq_vec_three]

/-- Full PA induction for a literal two-variable formula, with its second
argument fixed throughout the induction. -/
private theorem fixed_parameter_induction [V↓[ℒₒᵣ] ⊧* Peano]
    (F : ArithmeticSemisentence 2) (p : V)
    (hzero : F.Evalb ![0,p])
    (hstep : ∀ n : V, F.Evalb ![n,p] → F.Evalb ![n+1,p]) :
    ∀ n : V, F.Evalb ![n,p] := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ)
    (P := fun n : V => F.Evalb ![n,p]) _ hzero hstep
  refine ⟨fun _ => p, φ, by trivial, ?_⟩
  intro n
  simp [φ, Semiformula.eval_rew, Matrix.fun_eq_vec_two, Empty.eq_elim]

/-- Every fixed formula has a finite truth vector in every PA model, even at a
nonstandard bound. This uses the actual full-induction axiom for that formula. -/
theorem finite_comprehension [V↓[ℒₒᵣ] ⊧* Peano]
    (B : ArithmeticSemisentence 2) (p n : V) : ∃ s, Comprehends B p n s := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  suffices (existence B).Evalb ![n,p] from (existence_eval B n p).mp this
  apply fixed_parameter_induction (existence B) p _ _ n
  · apply (existence_eval B 0 p).mpr
    refine ⟨0, ⟨word_zero, hz⟩, ?_⟩
    intro i hi
    exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)
  · intro m hm
    obtain ⟨s, ⟨hs, hlen⟩, hbits⟩ := (existence_eval B m p).mp hm
    classical
    let a : V := if B.Evalb ![p,m] then 1 else 0
    have ha : a < 2 := by
      dsimp [a]
      split <;> norm_num
    apply (existence_eval B (m+1) p).mpr
    refine ⟨s ⁀' a, ⟨hs.append ha, ?_⟩, ?_⟩
    · simpa [hlen] using hs.1.lh_seqCons a
    · intro i hi
      rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hi) with hi | he
      · rw [znth_append_old hs.1 (hlen ▸ hi)]
        exact hbits i hi
      · subst i
        rw [← hlen, znth_append_last hs.1]
        by_cases hb : B.Evalb ![p,m] <;> simp [a, hb, hlen]

/-- Actual PA finite-comprehension schema, one derivation for each supplied
formula B(p,i); n is a separate fresh bound. -/
theorem pa_finite_comprehension (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p n, ∃ s, !(comprehension B) p n s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  have h := finite_comprehension (V := M) B
  simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three] using h

/-- The requested diagonal vector is obtained only after the generalized
induction is complete, by substituting n=p. -/
theorem pa_diagonal_comprehension (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p, ∃ s, !(comprehension B) p p s” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  have h : ∀ p : M, ∃ s, Comprehends B p p s := fun p => finite_comprehension B p p
  simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three] using h

/-- In-range entries are exactly the two symbols, in arbitrary PA models. -/
theorem BitVector.bit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {s n i : V}
    (hs : BitVector s n) (hi : i < n) : znth s i = 0 ∨ znth s i = 1 := by
  exact le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hs.1.2 i (hs.2 ▸ hi)))

/-- The zero-bit half of the truth table follows from the binary invariant. -/
theorem Comprehends.bit_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {B : ArithmeticSemisentence 2}
    {p n s i : V} (h : Comprehends B p n s) (hi : i < n) :
    znth s i = 0 ↔ ¬B.Evalb ![p,i] := by
  constructor
  · intro hz hb
    have he := h.2 i hi |>.mpr hb
    rw [hz] at he
    exact zero_ne_one he
  · intro hn
    rcases h.1.bit hi with hz | ho
    · exact hz
    · exact False.elim (hn (h.2 i hi |>.mp ho))

/-- `Peano` proves that in any bit vector `s` comprehending `B(p, ·)` up to `n`, bit `i < n` is `0` iff `¬B(p, i)`. -/
theorem pa_comprehension_zero_bits (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p n s, !(comprehension B) p n s →
      ∀ i < n, (!znthDef.val 0 s i ↔ ¬!B p i)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p n s : M, Comprehends B p n s →
      ∀ i < n, (znth s i = 0 ↔ ¬B.Evalb ![p,i]) by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, eq_comm] using h
  intro p n s hs i hi
  exact hs.bit_zero hi

end PNP.FiniteComprehension
