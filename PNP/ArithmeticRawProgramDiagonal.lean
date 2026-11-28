import PNP.ArithmeticEvaluationPersistence
import PNP.ArithmeticPowerLaws
import PNP.ArithmeticTapeWords
import PNP.ArithmeticApplication
import PNP.RawProgramDiagonal

/-! The concrete arithmetic first-successful-fast-run family, distinct from
the earlier family indexed by packed program/clock triples. -/
namespace PNP.ArithmeticRawProgramDiagonal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.WordNormalization
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Fast (e n : V) : Prop := 0 < evaluate e (testWord e n) (power 2 n)
def fastDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e n. ∃ x t z, !testWordDef x e n ∧ !powerDef t n 2 ∧
    !evaluateDef z e x t ∧ 0<z”
@[simp] theorem fastDef_eval (e n : V) : fastDef.val.Evalb ![e,n] ↔ Fast e n := by
  simp [fastDef,Fast]
instance fast_defined : 𝚺ᴬ₁-Relation[V] Fast via fastDef := .mk fun _ => by
  simp [fastDef,Fast]
instance fast_definable : 𝚺ᴬ₁-Relation[V] Fast := fast_defined.to_definable

def First (p e n : V) : Prop :=
  p≤n ∧ Fast e n ∧ ∀ j, p≤j → j<n → ¬Fast e j

def firstDef : ArithmeticSemisentence 3 :=
  “p e n. p≤n ∧ !fastDef e n ∧ ∀ j, p≤j → j<n → ¬!fastDef e j”
@[simp] theorem firstDef_eval (p e n : V) : firstDef.Evalb ![p,e,n] ↔ First p e n := by
  simp [firstDef,First,Semiformula.eval_substs,Matrix.fun_eq_vec_two]

def Family (p x : V) : Prop := ∃ e<p, ∃ n,
  First p e n ∧ x=testWord e n ∧ evaluate e (testWord e n) (power 2 n)=1

def familyDef : ArithmeticSemisentence 2 :=
  “p x. ∃ e<p, ∃ n, !firstDef p e n ∧ !testWordDef x e n ∧
    ∃ t, !powerDef t n 2 ∧ !evaluateDef 1 e x t”
@[simp] theorem familyDef_eval (p x : V) : familyDef.Evalb ![p,x] ↔ Family p x := by
  simp [familyDef,Family,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three,Matrix.fun_eq_vec_four]
  constructor
  · rintro ⟨e,he,n,hn,rfl,h⟩
    exact ⟨e,he,n,hn,rfl,h.symm⟩
  · rintro ⟨e,he,n,hn,rfl,h⟩
    exact ⟨e,he,n,hn,rfl,h.symm⟩

theorem first_exists (p e : V) (h : ∃ n, p≤n ∧ Fast e n) : ∃ n, First p e n := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun n => p≤n ∧ Fast e n) (by definability) hn
  exact ⟨m,hm.1,hm.2,fun j hp hj hf => hmin j hj ⟨hp,hf⟩⟩

theorem first_unique {p e n m : V} (hn : First p e n) (hm : First p e m) : n=m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (hm.2.2 n hn.1 h hn.2.1)
  · exact h
  · exact False.elim (hn.2.2 m hm.1 h hm.2.1)

/-- Successful channels have a unique least successful internal stage. -/
theorem pa_first_exists_unique : Peano ⊢
    (“∀ p e, (∃ n, p≤n ∧ !fastDef e n) →
      ∃ n, !firstDef p e n ∧ ∀ m, !firstDef p e m → m=n” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three]
  intro p e n hp hf
  obtain ⟨n,hn⟩ := first_exists p e ⟨n,hp,hf⟩
  exact ⟨n,hn,fun m hm => first_unique hm hn⟩

/-- Both coordinates are recovered by the transition from ones to zeros. -/
theorem testWord_coordinates {e n f m : V} (h : testWord e n=testWord f m) : e=f ∧ n=m := by
  have hef : e=f := by
    rcases lt_trichotomy e f with hef | hef | hfe
    · have hz := PNP.ArithmeticTapeWords.testWord_nth_zero e n e (le_refl _) (by
        exact lt_of_le_of_lt (show e≤e+n from le_self_add) (lt_add_one _))
      have ho := PNP.ArithmeticTapeWords.testWord_nth_one f m e hef
      rw [h,ho] at hz
      exact False.elim (Arithmetic.one_ne_zero hz)
    · exact hef
    · have hz := PNP.ArithmeticTapeWords.testWord_nth_zero f m f (le_refl _) (by
        exact lt_of_le_of_lt (show f≤f+m from le_self_add) (lt_add_one _))
      have ho := PNP.ArithmeticTapeWords.testWord_nth_one e n f hfe
      rw [←h,ho] at hz
      exact False.elim (Arithmetic.one_ne_zero hz)
  refine ⟨hef,?_⟩
  subst f
  have hl := congrArg lh h
  simpa only [testWord_length,add_left_inj,add_right_inj] using hl

theorem family_testWord_iff (p e n : V) : Family p (testWord e n) ↔
    e<p ∧ First p e n ∧ evaluate e (testWord e n) (power 2 n)=1 := by
  constructor
  · rintro ⟨f,hf,m,hm,heq,hz⟩
    obtain ⟨rfl,rfl⟩ := testWord_coordinates heq
    exact ⟨hf,hm,hz⟩
  · rintro ⟨he,hn,hz⟩
    exact ⟨e,he,n,hn,rfl,hz⟩

/-- The unchanged evaluator relation and packed clock certify this family. -/
def certificateDef : ArithmeticSemisentence 4 :=
  “p e c k. ∃ w, !packDef w e c k ∧
    !(PNP.LanguageTransport.familyCertificate relation familyDef) p w”

def Certificate (p e c k : V) : Prop := ∀ x,
  (Family p x → evaluate e x (c*power (length x+1) k)=2) ∧
  (¬Family p x → evaluate e x (c*power (length x+1) k)=1)

@[simp] theorem certificateDef_eval (p e c k : V) :
    certificateDef.Evalb ![p,e,c,k] ↔ Certificate p e c k := by
  simp [certificateDef,Certificate,PNP.LanguageTransport.familyCertificate,
    Semiformula.eval_substs,Rew.q_subst,Function.comp_def,Matrix.fun_eq_vec_two,Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four,one_add_one_eq_two]

/-- Uniform defeat uses domination only to establish existence of a fast
stage. The least stage is compared across budgets by output uniqueness. -/
theorem defeats_all_clocks (p e c k : V) (he : e<p) : ¬Certificate p e c k := by
  intro hc
  obtain ⟨N,hN,hdom⟩ := PNP.ArithmeticPowerLaws.channel_domination p e c k he
  have hfast : ∃ n, p≤n ∧ Fast e n := by
    refine ⟨N,hN,?_⟩
    have hz : evaluate e (testWord e N) (c*power (length (testWord e N)+1) k) ≠ 0 := by
      by_cases h : Family p (testWord e N)
      · rw [(hc _).1 h]; norm_num
      · rw [(hc _).2 h]; norm_num
    have heq := PNP.ArithmeticEvaluationPersistence.evaluate_mono hdom.le hz
    unfold Fast
    rw [heq]
    exact pos_iff_ne_zero.mpr hz
  obtain ⟨n,hn⟩ := first_exists p e hfast
  have hnonzero : evaluate e (testWord e n) (power 2 n) ≠ 0 := ne_of_gt hn.2.1
  by_cases h : Family p (testWord e n)
  · have hone := (family_testWord_iff p e n).mp h |>.2.2
    have htwo := (hc _).1 h
    have heq := PNP.ArithmeticEvaluationPersistence.output_unique hnonzero
      (show evaluate e (testWord e n) (c*power (length (testWord e n)+1) k) ≠ 0 by
        rw [htwo]; norm_num)
    rw [hone,htwo] at heq
    exact (by norm_num : (1:V)≠2) heq
  · have hone := (hc _).2 h
    have heq := PNP.ArithmeticEvaluationPersistence.output_unique hnonzero
      (show evaluate e (testWord e n) (c*power (length (testWord e n)+1) k) ≠ 0 by
        rw [hone]; norm_num)
    exact h ((family_testWord_iff p e n).mpr ⟨he,hn,heq.trans hone⟩)

/-- A literal PA theorem quantifying over raw program, coefficient, and
exponent inside the theory, including nonstandard values of all four. -/
theorem pa_all_clock_defeat : Peano ⊢
    (“∀ p e c k, e<p → ¬!certificateDef p e c k” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_four] using
    (defeats_all_clocks (V:=M))

/-- Quantifying the unspecified clock also happens inside PA. -/
theorem pa_no_clock_certificate : Peano ⊢
    (“∀ p e, e<p → ¬∃ c k, !certificateDef p e c k” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_four]
  intro p e he c k
  exact defeats_all_clocks p e c k he

end PNP.ArithmeticRawProgramDiagonal

namespace PNP.ArithmeticRawProgramDiagonal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator

/-- The internal fast observation is exactly the earlier raw-program run. -/
theorem channel_evaluate_nat (e n : Nat) :
    evaluate e (testWord e n) (power 2 n)=outputTag (PNP.RawProgramDiagonal.run e n) := by
  have hw : (encodeWord (PNP.FiniteDiagonal.encode (e,n)) : Nat)=testWord e n := by
    simpa only [natCast_nat,PNP.ClockedDiagonal.testWord] using (encode_external_testWord (V:=Nat) e n)
  rw [power_nat,←hw,PNP.ArithmeticCorrespondence.evaluate_code_encodeWord]
  exact (outputTag_eq_encode _).symm

theorem fast_nat (e n : Nat) : Fast e n ↔ (PNP.RawProgramDiagonal.run e n).isSome=true := by
  simp only [Fast,OfNat.ofNat,natCast_nat]
  rw [channel_evaluate_nat]
  cases h : PNP.RawProgramDiagonal.run e n with
  | none => simp [outputTag]
  | some b => cases b <;> simp [outputTag] <;> decide

theorem channel_false_nat (e n : Nat) :
    evaluate e (testWord e n) (power 2 n)=1 ↔ PNP.RawProgramDiagonal.run e n=some false := by
  rw [channel_evaluate_nat]
  cases h : PNP.RawProgramDiagonal.run e n with
  | none => simp [outputTag]
  | some b => cases b <;> simp [outputTag]

theorem not_fast_nat (e n : Nat) : ¬Fast e n ↔ PNP.RawProgramDiagonal.run e n=none := by
  rw [fast_nat]
  cases h : PNP.RawProgramDiagonal.run e n <;> simp

/-- The raw family's arithmetic and external definitions agree, including
absence of an earlier successful run, rather than an earlier true answer. -/
theorem family_channel_nat (p e n : Nat) : Family p (testWord e n) ↔
    PNP.FiniteDiagonal.member PNP.RawProgramDiagonal.run p (e,n)=true := by
  rw [family_testWord_iff,PNP.FiniteDiagonal.member_spec]
  constructor
  · rintro ⟨he,⟨hp,_,hmin⟩,hf⟩
    have hp' : p≤n := by rcases hp with h | h; exact h.le; exact h.le
    have hf' : evaluate e (testWord e n) (power (2:Nat) n)=1 := by
      simpa only [OfNat.ofNat,One.one,natCast_nat] using hf
    refine ⟨he,hp',(channel_false_nat e n).mp hf',?_⟩
    intro j hpj hj
    apply (not_fast_nat e j).mp
    apply hmin j _ hj
    exact (Nat.le_iff_lt_or_eq.mp hpj).elim Or.inr Or.inl
  · rintro ⟨he,hp,hf,hmin⟩
    refine ⟨he,⟨?_,(fast_nat e n).mpr (by simp [hf]),?_⟩,?_⟩
    · exact (Nat.le_iff_lt_or_eq.mp hp).elim Or.inr Or.inl
    · intro j hpj hj
      apply (not_fast_nat e j).mpr
      exact hmin j (hpj.elim (fun h => h.le) (fun h => h.le)) hj
    · have hf' := (channel_false_nat e n).mpr hf
      simpa only [OfNat.ofNat,One.one,natCast_nat] using hf'

/-- Standard binary-word semantics identifies this formula with the distinct
RawProgramDiagonal family, without changing program or clock numbering. -/
theorem family_external (p : Nat) (xs : List Bool) :
    familyDef.Evalb ![p,encodeWord xs] ↔ PNP.RawProgramDiagonal.language p xs=true := by
  rw [familyDef_eval,PNP.RawProgramDiagonal.language,PNP.FiniteDiagonal.language_support]
  simp only [List.mem_map]
  constructor
  · rintro ⟨e,he,n,hn,hx,hout⟩
    have hm : PNP.FiniteDiagonal.member PNP.RawProgramDiagonal.run p (e,n)=true :=
      (family_channel_nat p e n).mp ⟨e,he,n,hn,rfl,hout⟩
    refine ⟨(e,n),(PNP.FiniteDiagonal.support_spec _ _ _ _).mpr hm,?_⟩
    apply PNP.ArithmeticApplication.encodeWord_injective
    have hw : (encodeWord (PNP.FiniteDiagonal.encode (e,n)) : Nat)=testWord e n := by
      simpa only [natCast_nat,PNP.ClockedDiagonal.testWord] using encode_external_testWord (V:=Nat) e n
    exact hw.trans hx.symm
  · rintro ⟨⟨e,n⟩,hmem,rfl⟩
    have hm := (PNP.FiniteDiagonal.support_spec _ _ _ _).mp hmem
    have hw : (encodeWord (PNP.FiniteDiagonal.encode (e,n)) : Nat)=testWord e n := by
      simpa only [natCast_nat,PNP.ClockedDiagonal.testWord] using encode_external_testWord (V:=Nat) e n
    rw [hw]
    exact (family_channel_nat p e n).mpr hm

end PNP.ArithmeticRawProgramDiagonal
