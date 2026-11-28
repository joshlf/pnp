import PNP.ArithmeticCircuitClosure
import PNP.CircuitClosureCollapse
import PNP.ConstructivePrenex
import PNP.WitnessBoundedSwitch
import PNP.OracleTrigger
import PNP.ArithmeticPowerLaws

/-! Uniform `𝗜𝚺₁` / `Peano` internalization of `PNP.OracleFiniteSchedule` over
`PNP.CircuitClosureOracle.bstar` (`#67` Part 2) and instantiation of the
specified-clock witness-bounded oracle consistency switch (`#69`). -/
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace PNP.ArithmeticOracleSchedule

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws
open PNP.WordNormalization PNP.HFSWordTable PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure

/-! ## Section 1: Schedule Resource Operations in `𝗜𝚺₁` and `Peano` -/

section ScheduleResources

section ModelISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem power_two_eq_exp (n : V) : power 2 n = Exp.exp n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => rw [power_succ, ih, exp_succ, mul_comm]

/-- Prepend a single HFS element `q` to the front of HFS sequence `S`. -/
noncomputable def consTable (q S : V) : V :=
  concatSeqIter ((0 : V) ⁀' q) S (lh S)

def consTableDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “res q S. ∃ u l, !seqConsDef u 0 q ∧ !lhDef l S ∧ !concatSeqIterDef res l u S”

@[simp] theorem consTableDef_eval (res q S : V) :
    consTableDef.val.Evalb ![res, q, S] ↔ res = consTable q S := by
  simp [consTableDef, consTable]

instance consTable_defined : 𝚺ᴬ₁-Function₂[V] consTable via consTableDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact consTableDef_eval _ _ _
instance consTable_definable : 𝚺ᴬ₁-Function₂[V] consTable := consTable_defined.to_definable

private theorem lh_singleton_zero (q : V) : lh ((0 : V) ⁀' q) = 1 := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  simpa [hz] using sequence_zero.lh_seqCons q

theorem consTable_seq (q S : V) : Seq (consTable q S) :=
  concatSeqIter_seq (sequence_zero.seqCons q) S (lh S)

@[simp] theorem consTable_lh (q S : V) : lh (consTable q S) = lh S + 1 := by
  rw [consTable, concatSeqIter_lh (sequence_zero.seqCons q), lh_singleton_zero, add_comm]

@[simp] theorem consTable_znth_zero (q S : V) : znth (consTable q S) 0 = q := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  rw [consTable, concatSeqIter_znth_left (sequence_zero.seqCons q) S (lh S) 0
    (by rw [lh_singleton_zero]; exact Arithmetic.zero_lt_one)]
  simpa [hz] using znth_append_last sequence_zero q

@[simp] theorem consTable_znth_succ (q S : V) {i : V} (hi : i < lh S) :
    znth (consTable q S) (i + 1) = znth S i := by
  have h1 := lh_singleton_zero q
  have heq : i + 1 = lh ((0 : V) ⁀' q) + i := by rw [h1, add_comm]
  rw [consTable, heq]
  exact concatSeqIter_znth_right (sequence_zero.seqCons q) S (lh S) i hi

theorem tableMem_consTable {S : V} (hS : Seq S) (q y : V) :
    TableMem (consTable q S) y ↔ q = norm y ∨ TableMem S y := by
  simp only [TableMem, consTable_seq q S, consTable_lh q S, hS, true_and]
  constructor
  · rintro ⟨i, hi, hzi⟩
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · exact Or.inl ((consTable_znth_zero q S).symm.trans hzi)
    · have hj : j < lh S := add_lt_add_iff_right 1 |>.mp hi
      exact Or.inr ⟨j, hj, (consTable_znth_succ q S hj).symm.trans hzi⟩
  · rintro (hq | ⟨j, hj, hzj⟩)
    · exact ⟨0, lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _),
        (consTable_znth_zero q S).trans hq⟩
    · exact ⟨j + 1, add_lt_add_left hj 1, (consTable_znth_succ q S hj).trans hzj⟩

/-- Maximum of two arithmetic elements via its `𝚺ᴬ₀` graph. -/
noncomputable def maxVal (a b : V) : V := max a b

@[simp] theorem maxVal_eq (a b : V) : maxVal a b = max a b := rfl

def maxValDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “m a b. (a ≤ b ∧ m = b) ∨ (b < a ∧ m = a)”

@[simp] theorem maxValDef_eval (m a b : V) :
    maxValDef.val.Evalb ![m, a, b] ↔ m = max a b := by
  rcases le_or_gt a b with hle | hgt
  · simp [maxValDef, hle, not_lt_of_ge hle, max_eq_right hle]
  · simp [maxValDef, hgt, not_le_of_gt hgt, max_eq_left (le_of_lt hgt)]

instance maxVal_defined : 𝚺ᴬ₀-Function₂[V] maxVal via maxValDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact maxValDef_eval _ _ _
instance maxVal_definable : 𝚺ᴬ₀-Function₂[V] maxVal := maxVal_defined.to_definable

/-- Maximum HFS entry length across a query-transcript sequence. -/
def maxLenBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “m tr. m = 0”
  succ := .mkSigma “u m i tr. ∃ q lq, !znthDef q tr i ∧ !lhDef lq q ∧ !maxValDef u m lq”

noncomputable def maxLenConstruction : PR.Construction V maxLenBlueprint where
  zero := fun _ => 0
  succ := fun p i m => max m (lh (znth (p 0) i))
  zero_defined := .mk fun _ => by simp [maxLenBlueprint]
  succ_defined := .mk fun _ => by simp [maxLenBlueprint]

noncomputable def maxLenIter (tr k : V) : V := maxLenConstruction.result ![tr] k
def maxLenIterDef : 𝚺ᴬ₁.Semisentence 3 := maxLenBlueprint.resultDef

instance maxLenIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k tr => maxLenIter tr k) via maxLenIterDef :=
  .mk fun _ => by simp [maxLenIterDef, maxLenConstruction.result_defined_iff]; rfl
def maxLenIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := maxLenIterDef.rew (Rew.subst ![#0, #2, #1])
instance maxLenIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] maxLenIter via maxLenIterOrderedDef :=
  .mk fun _ => by simp [maxLenIterOrderedDef]
instance maxLenIter_definable : 𝚺ᴬ₁-Function₂[V] maxLenIter := maxLenIter_ordered_defined.to_definable

@[simp] theorem maxLenIter_zero (tr : V) : maxLenIter tr 0 = 0 := by
  simp [maxLenIter, maxLenConstruction]
@[simp] theorem maxLenIter_succ (tr k : V) :
    maxLenIter tr (k + 1) = max (maxLenIter tr k) (lh (znth tr k)) := by
  simp [maxLenIter, maxLenConstruction]

noncomputable def maxLenHFS (tr : V) : V := maxLenIter tr (lh tr)

def maxLenHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “m tr. ∃ l, !lhDef l tr ∧ !maxLenIterDef m l tr”

@[simp] theorem maxLenHFSDef_eval (m tr : V) :
    maxLenHFSDef.val.Evalb ![m, tr] ↔ m = maxLenHFS tr := by
  simp [maxLenHFSDef, maxLenHFS]

instance maxLenHFS_defined : 𝚺ᴬ₁-Function₁[V] maxLenHFS via maxLenHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact maxLenHFSDef_eval _ _
instance maxLenHFS_definable : 𝚺ᴬ₁-Function₁[V] maxLenHFS := maxLenHFS_defined.to_definable

theorem lh_znth_le_maxLenIter (tr : V) :
    ∀ k i, i < k → lh (znth tr i) ≤ maxLenIter tr k := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · definability
  case zero => intro i hi; exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)
  case succ k ih =>
    intro i hi
    rw [maxLenIter_succ]
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
    · exact (ih i hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Internalized `FreshBlock.protection L n asked = max L (max (n + 1) (maxLength asked))`. -/
noncomputable def protectionVal (L n tr : V) : V :=
  max L (max (n + 1) (maxLenHFS tr))

def protectionValDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “res L n tr. ∃ ml m1, !maxLenHFSDef ml tr ∧ !maxValDef m1 (n + 1) ml ∧ !maxValDef res L m1”

@[simp] theorem protectionValDef_eval (res L n tr : V) :
    protectionValDef.val.Evalb ![res, L, n, tr] ↔ res = protectionVal L n tr := by
  simp [protectionValDef, protectionVal]

instance protectionVal_defined : 𝚺ᴬ₁-Function₃[V] protectionVal via protectionValDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact protectionValDef_eval _ _ _ _
instance protectionVal_definable : 𝚺ᴬ₁-Function₃[V] protectionVal := protectionVal_defined.to_definable

theorem protectionVal_old (L n tr : V) : L ≤ protectionVal L n tr := le_max_left _ _

theorem protectionVal_block (L n tr : V) : n + 1 ≤ protectionVal L n tr :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem protectionVal_trace {L n tr q : V} (hq : Word q) (hm : TableMem tr q) :
    lh q ≤ protectionVal L n tr := by
  obtain ⟨_, i, hi, hzi⟩ := hm
  have h1 : lh q = lh (znth tr i) := by rw [hzi, norm_of_word hq]
  exact (h1 ▸ lh_znth_le_maxLenIter tr (lh tr) i hi).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Internalized `OracleCircuitFresh.freshLength c k p L = FreshBlock.freshLength 16 2 c k p L`. -/
noncomputable def freshLengthVal (c k p L : V) : V :=
  power 2 (2 * (c * power 17 k + 2 * k + max p (L + 1) + 2))

def freshLengthValDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “n c k p L. ∃ p17 mx, !powerDef p17 k 17 ∧ !maxValDef mx p (L + 1) ∧
    !powerDef n (2 * (c * p17 + 2 * k + mx + 2)) 2”

private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) :
    v = ![v 0, v 1, v 2, v 3, v 4] := by
  ext ⟨i, hi⟩; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem freshLengthValDef_eval (n c k p L : V) :
    freshLengthValDef.val.Evalb ![n, c, k, p, L] ↔ n = freshLengthVal c k p L := by
  simp [freshLengthValDef, freshLengthVal, numeral_eq_natCast]

theorem freshLengthVal_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => freshLengthVal (v 0) (v 1) (v 2) (v 3))
      freshLengthValDef :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact freshLengthValDef_eval _ _ _ _ _

theorem freshLengthVal_spec (j p L : V) :
    let n := freshLengthVal (coefficient j) (exponent j) p L
    p ≤ n ∧ L < n ∧ clock j (testCircuitHFS n) < Exp.exp n := by
  set c := coefficient j
  set k := exponent j
  set n := freshLengthVal c k p L
  have hdom := explicit_domination (c * power 17 k) (2 * k) (max p (L + 1))
  have hn_eq : dominationWitness (c * power 17 k) (2 * k) (max p (L + 1)) = n := rfl
  rw [hn_eq] at hdom
  refine ⟨(le_max_left p (L + 1)).trans hdom.1,
    lt_of_lt_of_le (lt_add_one L) ((le_max_right p (L + 1)).trans hdom.1), ?_⟩
  rw [← power_two_eq_exp]
  have hlen : WordNormalization.length (testCircuitHFS n) + 1 ≤ 17 * power (n + 1) 2 := by
    rw [length_of_word (testCircuitHFS_word n)]
    have hb := testCircuitHFS_length_bound n
    have hp2 : power (n + 1) 2 = (n + 1) * (n + 1) := by
      rw [show (2 : V) = (0 + 1) + 1 by norm_num, power_succ, power_succ, power_zero, one_mul]
    rw [hp2]
    have h17 : 17 * ((n + 1) * (n + 1)) = (16 * (n + 1) * (n + 1) + 1) + (n * n + 2 * n) := by ring
    rw [h17]
    exact (add_le_add_left hb 1).trans le_self_add
  have hclk : clock j (testCircuitHFS n) ≤ (c * power 17 k) * power (n + 1) (2 * k) := by
    dsimp only [clock, c, k]
    calc
      c * power (WordNormalization.length (testCircuitHFS n) + 1) k
        ≤ c * power (17 * power (n + 1) 2) k := Arithmetic.mul_le_mul_left (power_base_mono hlen k)
      _ = (c * power 17 k) * power (n + 1) (2 * k) := by
        rw [mul_power, ← power_mul, mul_assoc]
  exact lt_of_le_of_lt hclk hdom.2

theorem freshLengthVal_input_guard (j p L : V) :
    p ≤ WordNormalization.length (testCircuitHFS (freshLengthVal (coefficient j) (exponent j) p L)) := by
  set n := freshLengthVal (coefficient j) (exponent j) p L
  have hp := (freshLengthVal_spec j p L).1
  rw [length_of_word (testCircuitHFS_word n), testCircuitHFS_lh]
  have hge : n ≤ n * n + 9 * n + 15 := by
    have heq : n * n + 9 * n + 15 = n + (n * n + 8 * n + 15) := by ring
    rw [heq]; exact le_self_add
  exact hp.trans hge

/-- Candidate fresh block word `true :: bits n m` (`1` prepended to `bitsHFS n m`). -/
noncomputable def candWord (n m : V) : V := prependBit 1 (bitsHFS n m)

def candWordDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “q n m. ∃ z, !bitsHFSDef z n m ∧ !prependBitDef q 1 z”

@[simp] theorem candWordDef_eval (q n m : V) :
    candWordDef.val.Evalb ![q, n, m] ↔ q = candWord n m := by
  simp [candWordDef, candWord]

instance candWord_defined : 𝚺ᴬ₁-Function₂[V] candWord via candWordDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact candWordDef_eval _ _ _
instance candWord_definable : 𝚺ᴬ₁-Function₂[V] candWord := candWord_defined.to_definable

theorem candWord_word (n m : V) : Word (candWord n m) := prependBit_word 1 (bitsHFS n m)

@[simp] theorem candWord_lh (n m : V) : lh (candWord n m) = n + 1 := by
  rw [candWord, prependBit_lh one_lt_two, length_of_word (bitsHFS_word n m), bitsHFS_lh, add_comm]

theorem candWord_znth_zero (n m : V) : znth (candWord n m) 0 = 1 :=
  prependBit_znth_zero one_lt_two (bitsHFS n m)

theorem candWord_inj {n m₁ m₂ : V} (h₁ : m₁ < Exp.exp n) (h₂ : m₂ < Exp.exp n)
    (heq : candWord n m₁ = candWord n m₂) : m₁ = m₂ := by
  apply mem_ext; intro i
  by_cases hi : i < n
  · have hlen₁ : i < WordNormalization.length (bitsHFS n m₁) := by
      simpa [length_of_word (bitsHFS_word n m₁)] using hi
    have hlen₂ : i < WordNormalization.length (bitsHFS n m₂) := by
      simpa [length_of_word (bitsHFS_word n m₂)] using hi
    have hz : znth (bitsHFS n m₁) i = znth (bitsHFS n m₂) i := by
      have h := congrArg (fun w => znth w (1 + i)) heq
      simpa [candWord, prependBit_znth_succ one_lt_two _ hlen₁,
        prependBit_znth_succ one_lt_two _ hlen₂,
        norm_of_word (bitsHFS_word n m₁), norm_of_word (bitsHFS_word n m₂)] using h
    rw [bitsHFS_znth m₁ n i hi, bitsHFS_znth m₂ n i hi] at hz
    by_cases hm₁ : i ∈ m₁ <;> by_cases hm₂ : i ∈ m₂ <;> simp_all
  · exact iff_of_false (fun hm => hi (lt_exp_iff.mp h₁ i hm))
      (fun hm => hi (lt_exp_iff.mp h₂ i hm))

/-- Bounded first-match search over `m < fuel + 1` for an unqueried `candWord n m`
(`0` represents `none`, `q + 1` represents `some q`), parameterized over abstract `CW`. -/
def chooseBlueprintOf (CW : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 2 where
  zero := .mkSigma “res n tr. res = 0”
  succ := .mkSigma “u z m n tr. (z ≠ 0 ∧ u = z) ∨
    (z = 0 ∧ ∃ q, !CW q n m ∧
      ((!tableMemDef tr q ∧ u = 0) ∨ (¬!tableMemDef tr q ∧ u = q + 1)))”

open scoped Classical in
noncomputable def chooseConstructionOf (CWVal : V → V → V) (CW : 𝚺ᴬ₁.Semisentence 3)
    (hCW : 𝚺ᴬ₁-Function₂[V] CWVal via CW) : PR.Construction V (chooseBlueprintOf CW) where
  zero := fun _ => 0
  succ := fun p m z =>
    if z = 0 then
      if TableMem (p 1) (CWVal (p 0) m) then 0
      else CWVal (p 0) m + 1
    else z
  zero_defined := .mk fun _ => by simp [chooseBlueprintOf]
  succ_defined := .mk fun v => by
    by_cases hz : v 1 = 0
    · by_cases hm : TableMem (v 4) (CWVal (v 3) (v 2)) <;> simp [chooseBlueprintOf, hCW.iff, hz, hm]
    · simp [chooseBlueprintOf, hz]

def chooseIterDef : 𝚺ᴬ₁.Semisentence 4 := (chooseBlueprintOf candWordDef).resultDef

noncomputable def chooseIter (n tr k : V) : V :=
  (chooseConstructionOf candWord candWordDef candWord_defined).result ![n, tr] k

instance chooseIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k n tr => chooseIter n tr k) via chooseIterDef :=
  .mk fun _ => by
    simp [chooseIterDef, chooseIter,
      (chooseConstructionOf candWord candWordDef candWord_defined).result_defined_iff]; rfl
def chooseIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := chooseIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance chooseIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] chooseIter via chooseIterOrderedDef :=
  .mk fun _ => by simp [chooseIterOrderedDef]
instance chooseIter_definable : 𝚺ᴬ₁-Function₃[V] chooseIter := chooseIter_ordered_defined.to_definable

@[simp] theorem chooseIter_zero (n tr : V) : chooseIter n tr 0 = 0 :=
  (chooseConstructionOf candWord candWordDef candWord_defined).result_zero ![n, tr]

open scoped Classical in
theorem chooseIter_succ (n tr m : V) :
    chooseIter n tr (m + 1) =
      if chooseIter n tr m = 0 then
        if TableMem tr (candWord n m) then 0
        else candWord n m + 1
      else chooseIter n tr m := by
  unfold chooseIter
  rw [(chooseConstructionOf candWord candWordDef candWord_defined).result_succ]
  rfl

noncomputable def chooseVal (n fuel tr : V) : V := chooseIter n tr (fuel + 1)

def chooseValDefOf (CI : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “res n fuel tr. !CI res (fuel + 1) n tr”

def chooseValDef : 𝚺ᴬ₁.Semisentence 4 := chooseValDefOf chooseIterDef

private theorem chooseValDefOf_eval (CI : 𝚺ᴬ₁.Semisentence 4) (res n fuel tr : V) :
    (chooseValDefOf CI).val.Evalb ![res, n, fuel, tr] ↔ CI.val.Evalb ![res, fuel + 1, n, tr] := by
  simp [chooseValDefOf, Semiformula.eval_substs, Matrix.fun_eq_vec_four]

@[simp] theorem chooseValDef_eval (res n fuel tr : V) :
    chooseValDef.val.Evalb ![res, n, fuel, tr] ↔ res = chooseVal n fuel tr :=
  (chooseValDefOf_eval chooseIterDef res n fuel tr).trans (chooseIter_defined.iff)

instance chooseVal_defined : 𝚺ᴬ₁-Function₃[V] chooseVal via chooseValDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact chooseValDef_eval _ _ _ _
instance chooseVal_definable : 𝚺ᴬ₁-Function₃[V] chooseVal := chooseVal_defined.to_definable

theorem chooseIter_spec (n tr : V) :
    ∀ k, (chooseIter n tr k = 0 → ∀ m < k, TableMem tr (candWord n m)) ∧
      (∀ q, chooseIter n tr k = q + 1 →
        ∃ m < k, q = candWord n m ∧ ¬TableMem tr q ∧ ∀ m' < m, TableMem tr (candWord n m')) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    refine ⟨fun _ m hm => False.elim ((not_lt_of_ge (Arithmetic.zero_le m)) hm),
      fun q hq => False.elim (by simpa using hq.symm)⟩
  case succ k ih =>
    rw [chooseIter_succ]
    by_cases hz : chooseIter n tr k = 0
    · simp only [hz, ↓reduceIte]
      by_cases hm : TableMem tr (candWord n k)
      · simp only [hm, ↓reduceIte]
        refine ⟨fun _ m hlt => ?_, fun q hq => False.elim (by simpa using hq.symm)⟩
        rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hlt) with hlt' | rfl
        · exact ih.1 hz m hlt'
        · exact hm
      · simp only [hm, ↓reduceIte]
        refine ⟨fun h0 => False.elim (by simpa using h0.symm), fun q hq => ?_⟩
        have hqk : candWord n k = q := add_right_cancel hq
        exact ⟨k, lt_add_one k, hqk.symm, hqk ▸ hm, ih.1 hz⟩
    · simp only [hz, ↓reduceIte]
      refine ⟨False.elim, fun q hq => ?_⟩
      obtain ⟨m, hm, hqm, hnm, hprev⟩ := ih.2 q hq
      exact ⟨m, lt_trans hm (lt_add_one k), hqm, hnm, hprev⟩

theorem chooseVal_sound {n fuel tr q : V} (h : chooseVal n fuel tr = q + 1) :
    ∃ m < fuel + 1, q = candWord n m ∧ Word q ∧ lh q = n + 1 ∧ znth q 0 = 1 ∧ ¬TableMem tr q := by
  obtain ⟨m, hm, rfl, hnm, _⟩ := (chooseIter_spec n tr (fuel + 1)).2 q h
  exact ⟨m, hm, rfl, candWord_word n m, candWord_lh n m, candWord_znth_zero n m, hnm⟩

/-- Sequence with index `u₀` omitted, used for `Peano` pigeonhole on fresh blocks. -/
def skipIdxBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “res s u0. res = 0”
  succ := .mkSigma “w res i s u0. ∃ idx a,
    ((i < u0 ∧ idx = i) ∨ (¬i < u0 ∧ idx = i + 1)) ∧ !znthDef a s idx ∧ !seqConsDef w res a”

open scoped Classical in
noncomputable def skipIdxConstruction : PR.Construction V skipIdxBlueprint where
  zero := fun _ => 0
  succ := fun p i res => res ⁀' znth (p 0) (if i < p 1 then i else i + 1)
  zero_defined := .mk fun _ => by simp [skipIdxBlueprint]
  succ_defined := .mk fun v => by by_cases h : v 2 < v 4 <;> simp [skipIdxBlueprint, h]

noncomputable def skipIdxIter (s u0 k : V) : V := skipIdxConstruction.result ![s, u0] k
def skipIdxIterDef : 𝚺ᴬ₁.Semisentence 4 := skipIdxBlueprint.resultDef
instance skipIdxIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k s u0 => skipIdxIter s u0 k) via skipIdxIterDef :=
  .mk fun _ => by simp [skipIdxIterDef, skipIdxIter, skipIdxConstruction.result_defined_iff]; rfl
def skipIdxIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := skipIdxIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance skipIdxIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] skipIdxIter via skipIdxIterOrderedDef :=
  .mk fun _ => by simp [skipIdxIterOrderedDef]
instance skipIdxIter_definable : 𝚺ᴬ₁-Function₃[V] skipIdxIter := skipIdxIter_ordered_defined.to_definable

@[simp] private theorem skipIdxIter_zero (s u0 : V) : skipIdxIter s u0 0 = 0 :=
  skipIdxConstruction.result_zero ![s, u0]

open scoped Classical in
private theorem skipIdxIter_succ (s u0 k : V) :
    skipIdxIter s u0 (k + 1) = skipIdxIter s u0 k ⁀' znth s (if k < u0 then k else k + 1) := by
  unfold skipIdxIter
  rw [skipIdxConstruction.result_succ]
  rfl

private theorem skipIdxIter_seq (s u0 k : V) : Seq (skipIdxIter s u0 k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [sequence_zero]
  case succ k ih => rw [skipIdxIter_succ]; exact ih.seqCons _

private theorem skipIdxIter_lh (s u0 k : V) : lh (skipIdxIter s u0 k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa [emptyset_def] using (lh_empty (V := V))
  case succ k ih => rw [skipIdxIter_succ]; simpa [ih] using (skipIdxIter_seq s u0 k).lh_seqCons _

private theorem skipIdxIter_znth (s u0 : V) :
    ∀ k i, i < k →
      (i < u0 → znth (skipIdxIter s u0 k) i = znth s i) ∧
      (¬i < u0 → znth (skipIdxIter s u0 k) i = znth s (i + 1)) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · definability
  case zero => intro i hi; exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)
  case succ k ih =>
    intro i hi
    classical
    have hs := skipIdxIter_seq s u0 k
    have hl := skipIdxIter_lh s u0 k
    rw [skipIdxIter_succ]
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
    · rw [znth_append_old hs (hl.symm ▸ hlt)]; exact ih i hlt
    · have hz : znth (skipIdxIter s u0 i ⁀' znth s (if i < u0 then i else i + 1)) i =
          znth s (if i < u0 then i else i + 1) := by
        simpa [hl] using znth_append_last hs (znth s (if i < u0 then i else i + 1))
      rw [hz]
      exact ⟨fun h => by simp [h], fun h => by simp [h]⟩

private theorem exists_unqueried_candWord_aux [V↓[ℒₒᵣ] ⊧* Peano]
    (CW : 𝚺ᴬ₁.Semisentence 3) (hCW : ∀ q n m : V, CW.val.Evalb ![q, n, m] ↔ q = candWord n m)
    (n : V) :
    ∀ k : V, k < Exp.exp n → ∀ s : V, Seq s → lh s ≤ k → ∃ m < k + 1, ¬TableMem s (candWord n m) := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let F : ArithmeticSemisentence 2 :=
    “k n. ∀ E, !expDef.val E n → k < E → ∀ s ls, :Seq s → !lhDef.val ls s → ls ≤ k →
      ∃ m < k + 1, ∃ q, !CW.val q n m ∧ ¬!tableMemDef.val s q”
  have hF : ∀ k : V, F.Evalb ![k, n] ↔
      (k < Exp.exp n → ∀ s : V, Seq s → lh s ≤ k → ∃ m < k + 1, ¬TableMem s (candWord n m)) := by
    intro k
    simp [F, hCW, Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three]
  intro k
  apply (hF k).mp
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ) (P := fun k : V => F.Evalb ![k, n])
  · refine ⟨fun _ => n, φ, by trivial, ?_⟩
    intro x; simp [φ, Semiformula.eval_rew, Matrix.fun_eq_vec_two, Empty.eq_elim]
  · apply (hF 0).mpr
    intro _ s _ hls
    refine ⟨0, lt_add_one 0, ?_⟩
    rintro ⟨_, i, hi, _⟩
    exact (not_lt_of_ge (Arithmetic.zero_le i)) (lt_of_lt_of_le hi hls)
  · intro k ih
    apply (hF (k + 1)).mpr
    intro hk1 s hs hls
    classical
    by_cases hlast : TableMem s (candWord n (k + 1))
    · obtain ⟨_, u0, hu0, hzu0⟩ := hlast
      rw [norm_of_word (candWord_word n (k + 1))] at hzu0
      have hpos : lh s ≠ 0 := fun hz => (not_lt_of_ge (Arithmetic.zero_le u0)) (hz ▸ hu0)
      obtain ⟨l', hl'⟩ := (zero_or_succ (lh s)).resolve_left hpos
      have hl'_le : l' ≤ k := le_of_add_le_add_right (hl' ▸ hls)
      let s' := skipIdxIter s u0 l'
      have hs' : Seq s' := skipIdxIter_seq s u0 l'
      have hls' : lh s' ≤ k := (skipIdxIter_lh s u0 l').trans_le hl'_le
      have hk_exp : k < Exp.exp n := lt_trans (lt_add_one k) hk1
      obtain ⟨m, hm, hnm'⟩ := (hF k).mp ih hk_exp s' hs' hls'
      refine ⟨m, lt_trans hm (lt_add_one (k + 1)), ?_⟩
      rintro ⟨_, i, hi, hzi⟩
      rw [norm_of_word (candWord_word n m)] at hzi
      rcases lt_trichotomy i u0 with hlt | rfl | hgt
      · have hi'' : i < l' := by
          have h1 : i + 1 < l' + 1 := hl' ▸ (lt_of_le_of_lt (lt_iff_succ_le.mp hlt) hu0)
          exact add_lt_add_iff_right 1 |>.mp h1
        apply hnm'
        refine ⟨hs', i, (skipIdxIter_lh s u0 l').symm ▸ hi'', ?_⟩
        rw [(skipIdxIter_znth s u0 l' i hi'').1 hlt, norm_of_word (candWord_word n m), hzi]
      · have heq_m : m = k + 1 := candWord_inj (lt_trans hm hk1) hk1 (hzi.symm.trans hzu0)
        exact _root_.ne_of_lt hm heq_m
      · have hi_pos : i ≠ 0 := fun hz => (not_lt_of_ge (Arithmetic.zero_le u0)) (hz ▸ hgt)
        obtain ⟨j, rfl⟩ := (zero_or_succ i).resolve_left hi_pos
        have hj_lt : j < l' := add_lt_add_iff_right 1 |>.mp (hl' ▸ hi)
        have hnot_lt : ¬j < u0 := not_lt_of_ge (le_of_add_le_add_right (lt_iff_succ_le.mp hgt))
        apply hnm'
        refine ⟨hs', j, (skipIdxIter_lh s u0 l').symm ▸ hj_lt, ?_⟩
        rw [(skipIdxIter_znth s u0 l' j hj_lt).2 hnot_lt, norm_of_word (candWord_word n m), hzi]
    · exact ⟨k + 1, lt_add_one (k + 1), hlast⟩

/-- Internal pigeonhole in `Peano`: if `lh tr ≤ fuel` and `fuel < Exp.exp n`, at least one
candidate in `0 .. fuel` is absent from `tr`, so `chooseVal n fuel tr ≠ 0`. -/
theorem chooseVal_ne_zero [V↓[ℒₒᵣ] ⊧* Peano] {n fuel tr : V}
    (hseq : Seq tr) (hlen : lh tr ≤ fuel) (hfuel : fuel < Exp.exp n) :
    chooseVal n fuel tr ≠ 0 := by
  intro h0
  obtain ⟨m, hm, hnm⟩ := exists_unqueried_candWord_aux candWordDef
    (fun q n m => candWordDef_eval q n m) n fuel hfuel tr hseq hlen
  exact hnm ((chooseIter_spec n tr (fuel + 1)).1 h0 m hm)

end ModelISigma1

/-! ### `Nat` Correspondence for Section 1 Resource Operations -/

private theorem oring_max_nat (a b : Nat) :
    @Max.max Nat
      (@SemilatticeSup.toMax Nat
        (@Lattice.toSemilatticeSup Nat
          (@DistribLattice.toLattice Nat (@instDistribLatticeOfLinearOrder Nat instLinearOrder_foundation))))
      a b = @Max.max Nat Nat.instMax a b := by
  by_cases h : Nat.le a b
  · have hf : @LE.le Nat instLinearOrder_foundation.toLE a b := by
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    rw [@max_eq_right Nat instLinearOrder_foundation a b hf, Nat.max_eq_right h]
  · have hlt : b < a := Nat.lt_of_not_ge h
    have hf : @LE.le Nat instLinearOrder_foundation.toLE b a := Or.inr hlt
    rw [@max_eq_left Nat instLinearOrder_foundation a b hf, Nat.max_eq_left (Nat.le_of_lt hlt)]

theorem consTable_nat (q : List Bool) (xs : List (List Bool)) :
    consTable (V := Nat) (encodeWordNat q) (encodeTableNat xs) = encodeTableNat (q :: xs) := by
  have h1 := consTable_seq (V := Nat) (encodeWordNat q) (encodeTableNat xs)
  have h2 := encodeTableNat_seq (q :: xs)
  have hl : (lh (consTable (V := Nat) (encodeWordNat q) (encodeTableNat xs)) : Nat) =
      lh (encodeTableNat (q :: xs) : Nat) := by simp
  apply h1.lh_ext h2 hl
  intro i a b ha hb
  have hi : i < xs.length + 1 := by simpa using h2.lt_lh_of_mem hb
  rw [← h1.znth_eq_of_mem ha, ← h2.znth_eq_of_mem hb, znth_encodeTableNat (q :: xs) hi]
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
    exact (consTable_znth_succ (V := Nat) (encodeWordNat q) (encodeTableNat xs)
      (by simpa using hj)).trans (znth_encodeTableNat xs hj)

private theorem maxLength_snoc (qs : List (List Bool)) (q : List Bool) :
    PNP.FreshBlock.maxLength (qs ++ [q]) = max (PNP.FreshBlock.maxLength qs) q.length := by
  induction qs with
  | nil => simp [PNP.FreshBlock.maxLength]
  | cons w ws ih => simp [PNP.FreshBlock.maxLength, ih, Nat.max_assoc]

theorem maxLenHFS_nat (asked : List (List Bool)) :
    maxLenHFS (V := Nat) (encodeTableNat asked) = PNP.FreshBlock.maxLength asked := by
  induction asked using List.reverseRecOn with
  | nil => simp [maxLenHFS, PNP.FreshBlock.maxLength]
  | append_singleton qs q ih =>
    have hpref : ∀ k ≤ qs.length,
        maxLenIter (V := Nat) (encodeTableNat (qs ++ [q])) k =
          maxLenIter (V := Nat) (encodeTableNat qs) k := by
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        have hlt : k < qs.length := Nat.lt_of_succ_le hk
        rw [maxLenIter_succ, maxLenIter_succ, ihk (Nat.le_of_lt hlt),
          znth_encodeTableNat (qs ++ [q]) (by simp; omega),
          znth_encodeTableNat qs hlt, List.getElem_append_left hlt]
    rw [maxLenHFS, lh_encodeTableNat, List.length_append, List.length_singleton,
      maxLenIter_succ, hpref qs.length (Nat.le_refl _)]
    have hlq : (lh (encodeWordNat q : Nat) : Nat) = q.length := by
      simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) q
    rw [znth_encodeTableNat (qs ++ [q]) (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlq, maxLength_snoc]
    have h1 : maxLenIter (V := Nat) (encodeTableNat qs) qs.length = PNP.FreshBlock.maxLength qs := by
      simpa [maxLenHFS] using ih
    rw [h1]; exact oring_max_nat _ _

theorem protectionVal_nat (L n : Nat) (asked : List (List Bool)) :
    protectionVal (V := Nat) L n (encodeTableNat asked) = PNP.FreshBlock.protection L n asked := by
  unfold protectionVal PNP.FreshBlock.protection
  rw [maxLenHFS_nat, oring_max_nat, oring_max_nat]

theorem freshLengthVal_nat (c k p L : Nat) :
    freshLengthVal (V := Nat) c k p L = PNP.OracleCircuitFresh.freshLength c k p L := by
  unfold freshLengthVal PNP.OracleCircuitFresh.freshLength PNP.FreshBlock.freshLength
    PNP.FreshBlock.coefficient PNP.FreshBlock.degree
    PNP.ExponentialDomination.witness PNP.ExponentialDomination.exponent
  rw [power_nat, power_nat, oring_max_nat]; rfl

theorem candWord_nat (n m : Nat) :
    candWord (V := Nat) n m = encodeWordNat (PNP.FreshBlock.word n m) := by
  rw [candWord, bitsHFS_nat, PNP.FreshBlock.word]
  simpa using prependBit_encodeWordNat true (PNP.FreshBlock.bits n m)

theorem chooseVal_nat (n fuel : Nat) (asked : List (List Bool)) :
    chooseVal (V := Nat) n fuel (encodeTableNat asked) =
      match PNP.FreshBlock.choose n fuel asked with
      | none => 0
      | some q => encodeWordNat q + 1 := by
  let pred : PNP.FreshBlock.Word → Bool :=
    fun x => !@List.contains PNP.FreshBlock.Word instBEqOfDecidableEq asked x
  have hmem : ∀ m : Nat,
      TableMem (V := Nat) (encodeTableNat asked) (candWord (V := Nat) n m) ↔
        pred (PNP.FreshBlock.word n m) = false := by
    intro m
    dsimp only [pred]
    rw [candWord_nat, ← tableMemNat_iff, tableMemNat_encodeTableNat]
    simp [List.contains_iff_mem]
  have hiter : ∀ k : Nat,
      chooseIter (V := Nat) n (encodeTableNat asked) k =
        match ((List.range k).map (PNP.FreshBlock.word n)).find? pred with
        | none => 0
        | some q => encodeWordNat q + 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [chooseIter_succ, ih, List.range_succ, List.map_append, List.find?_append]
      cases hf : List.find? pred (List.map (PNP.FreshBlock.word n) (List.range k)) with
      | some q =>
        simp
      | none =>
        simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil]
        rw [propext (hmem k), candWord_nat]
        cases pred (PNP.FreshBlock.word n k) <;> simp
  unfold chooseVal PNP.FreshBlock.choose PNP.FiniteOracleStages.freshChoice PNP.FreshBlock.candidates
  exact hiter (fuel + 1)

end ScheduleResources

/-! ## Section 2: Internalizing `OracleFiniteSchedule` in `𝗜𝚺₁` and `Peano` (`#67` Part 2) -/

section ScheduleInternalization

section TranscriptLaws
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance transcriptOracle_step_definable (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V) :
    𝚺ᴬ₁-Function₁[V] (transcriptOracle OVal hO param e x) := by
  unfold transcriptOracle; definability

private theorem execOracle_zero (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V) :
    execOracle OVal hO param e x 0 = ⟪initOracle x, 0⟫ :=
  (execOracleConstruction OVal OValDef hO).result_zero ![e, x, param]

private theorem execOracle_succ (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x k : V) :
    execOracle OVal hO param e x (k + 1) =
      stepOracleVal OVal param e (execOracle OVal hO param e x k) :=
  (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] k

theorem transcriptOracle_seq_lh (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) :
    Seq (transcriptOracle OVal hO param e x t) ∧ lh (transcriptOracle OVal hO param e x t) ≤ t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
    simp [transcriptOracle, execOracle_zero, sequence_zero, hz]
  case succ t ih =>
    have hs : Seq (π₂ (execOracle OVal hO param e x t)) := ih.1
    have hl : lh (π₂ (execOracle OVal hO param e x t)) ≤ t := ih.2
    dsimp only [transcriptOracle]
    rw [execOracle_succ]
    dsimp only [stepOracleVal]
    by_cases hm : oracleBranchMode e (π₁ (execOracle OVal hO param e x t)) = 2
    · simp only [hm, ↓reduceIte, pi₂_pair]
      exact ⟨hs.seqCons _, by rw [hs.lh_seqCons]; exact add_le_add_left hl 1⟩
    · simp only [hm, ↓reduceIte, pi₂_pair]
      exact ⟨hs, hl.trans (le_of_lt (lt_add_one t))⟩

private theorem transcriptOracle_grow (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V)
    {a i : V} (hi : i < lh (transcriptOracle OVal hO param e x a)) (d : V) :
    i < lh (transcriptOracle OVal hO param e x (a + d)) ∧
      znth (transcriptOracle OVal hO param e x (a + d)) i =
        znth (transcriptOracle OVal hO param e x a) i := by
  set T : V → V := transcriptOracle OVal hO param e x
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [T, hi]
  case succ d ih =>
    rw [← add_assoc]
    have hstep : T (a + d + 1) = T (a + d) ∨ ∃ w, T (a + d + 1) = T (a + d) ⁀' w := by
      dsimp only [T, transcriptOracle]
      rw [execOracle_succ]; dsimp only [stepOracleVal]
      by_cases hm : oracleBranchMode e (π₁ (execOracle OVal hO param e x (a + d))) = 2
      · simp only [hm, ↓reduceIte]; exact Or.inr ⟨_, pi₂_pair _ _⟩
      · simp only [hm, ↓reduceIte]; exact Or.inl (pi₂_pair _ _)
    rcases hstep with heq | ⟨w, hw⟩
    · simpa [heq] using ih
    · have hs := (transcriptOracle_seq_lh OVal hO param e x (a + d)).1
      refine ⟨?_, ?_⟩
      · rw [hw, hs.lh_seqCons]; exact lt_trans ih.1 (lt_add_one _)
      · rw [hw, znth_append_old hs ih.1]; exact ih.2

theorem execOracle_congr_transcript (OVal₁ OVal₂ : V → V → V)
    {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁)
    (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ e x t : V}
    (hag : ∀ q : V, Word q → TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q →
      (OVal₂ p₂ q = 1 ↔ OVal₁ p₁ q = 1)) :
    execOracle OVal₂ hO₂ p₂ e x t = execOracle OVal₁ hO₁ p₁ e x t := by
  suffices ∀ s, s ≤ t → execOracle OVal₂ hO₂ p₂ e x s = execOracle OVal₁ hO₁ p₁ e x s from
    this t (le_refl t)
  intro s; induction s using ISigma1.pi1_succ_induction
  · definability
  case zero => intro _; rw [execOracle_zero, execOracle_zero]
  case succ s ih =>
    intro hs
    have hlt : s < t := lt_of_lt_of_le (lt_add_one s) hs
    rw [execOracle_succ, execOracle_succ, ih (le_of_lt hlt)]
    set z := execOracle OVal₁ hO₁ p₁ e x s
    set cfg := π₁ z
    set q := cfgQueryWord cfg
    by_cases hm : oracleBranchMode e cfg = 2
    · have htr_grow : transcriptOracle OVal₁ hO₁ p₁ e x (s + 1) =
          transcriptOracle OVal₁ hO₁ p₁ e x s ⁀' q := by
        dsimp only [transcriptOracle]; rw [execOracle_succ]; simp [stepOracleVal, z, cfg, q, hm]
      obtain ⟨d, hd⟩ := le_iff_exists_add.mp hs
      have hs_seq := (transcriptOracle_seq_lh OVal₁ hO₁ p₁ e x s).1
      have hidx_s1 : lh (transcriptOracle OVal₁ hO₁ p₁ e x s) <
          lh (transcriptOracle OVal₁ hO₁ p₁ e x (s + 1)) := by
        rw [htr_grow, hs_seq.lh_seqCons]; exact lt_add_one _
      have hz_s1 : znth (transcriptOracle OVal₁ hO₁ p₁ e x (s + 1))
          (lh (transcriptOracle OVal₁ hO₁ p₁ e x s)) = q := by
        rw [htr_grow]; exact znth_append_last hs_seq q
      obtain ⟨hidx_t, hz_t⟩ := transcriptOracle_grow OVal₁ hO₁ p₁ e x hidx_s1 d
      rw [← hd] at hidx_t hz_t
      have htm : TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q :=
        ⟨(transcriptOracle_seq_lh OVal₁ hO₁ p₁ e x t).1, _, hidx_t,
          (hz_t.trans hz_s1).trans (norm_of_word (cfgQueryWord_word cfg)).symm⟩
      have hcfg : stepCfgByAnswer e cfg (OVal₂ p₂ q) = stepCfgByAnswer e cfg (OVal₁ p₁ q) :=
        stepCfgByAnswer_bool (hag q (cfgQueryWord_word cfg) htm)
      dsimp only [stepOracleVal]
      simp only [cfg, q, hm, ↓reduceIte, hcfg]
    · have hcfg : stepCfgByAnswer e cfg (OVal₂ p₂ q) = stepCfgByAnswer e cfg (OVal₁ p₁ q) :=
        stepCfgByAnswer_nonquery hm
      dsimp only [stepOracleVal]
      simp only [cfg, q, hm, ↓reduceIte, hcfg]

theorem evalOracle_congr_transcript (OVal₁ OVal₂ : V → V → V)
    {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁)
    (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ e x t : V}
    (hag : ∀ q : V, Word q → TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q →
      (OVal₂ p₂ q = 1 ↔ OVal₁ p₁ q = 1)) :
    evalOracle OVal₂ hO₂ p₂ e x t = evalOracle OVal₁ hO₁ p₁ e x t := by
  unfold evalOracle
  rw [execOracle_congr_transcript OVal₁ OVal₂ hO₁ hO₂ hag]

end TranscriptLaws

/-! ### Abstract-Parameterized `PR.Blueprint` for `OracleFiniteSchedule` -/

def scheduleBlueprintAux
    (FLDef : 𝚺ᴬ₁.Semisentence 5) (TCDef : 𝚺ᴬ₁.Semisentence 2) (CKDef : 𝚺ᴬ₁.Semisentence 3)
    (EvDef TrDef : 𝚺ᴬ₁.Semisentence 5) (ChDef : 𝚺ᴬ₁.Semisentence 4)
    (CTDef : 𝚺ᴬ₁.Semisentence 3) (PrDef : 𝚺ᴬ₁.Semisentence 4) : PR.Blueprint 1 where
  zero := .mkSigma “st p. !pairDef st 0 p”
  succ := .mkSigma “st' st j p. ∃ S L c k n e x t res tr sel S' L',
    !pi₁Def S st ∧ !pi₂Def L st ∧
    !coefficientDef c j ∧ !exponentDef k j ∧ !FLDef n c k p L ∧
    !programDef e j ∧ !TCDef x n ∧ !CKDef t j x ∧
    !EvDef res S e x t ∧ !TrDef tr S e x t ∧ !ChDef sel n t tr ∧
    (((res = 1 ∧ sel ≠ 0) ∧ ∃ q, !subDef q sel 1 ∧ !CTDef S' q S) ∨
     ((res ≠ 1 ∨ sel = 0) ∧ S' = S)) ∧
    !PrDef L' L n tr ∧ !pairDef st' S' L'”

def scheduleBlueprint (FBValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 1 :=
  scheduleBlueprintAux freshLengthValDef testCircuitHFSDef clockDef
    (evalOracleDef FBValDef) (transcriptOracleDef FBValDef)
    chooseValDef consTableDef protectionValDef

def scheduleFamilyValDefAux (StDef FBValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. ∃ st S, !StDef st p p ∧ !pi₁Def S st ∧ !FBValDef b S q”

def scheduleStateDef : 𝚺ᴬ₁.Semisentence 3 :=
  (scheduleBlueprint finiteBstarValDef).resultDef

def scheduleStateOrderedDef : 𝚺ᴬ₁.Semisentence 3 :=
  scheduleStateDef.rew (Rew.subst ![#0, #2, #1])

def scheduleFamilyValDef : 𝚺ᴬ₁.Semisentence 3 :=
  scheduleFamilyValDefAux scheduleStateDef finiteBstarValDef

def scheduleFamilyDef : ArithmeticSemisentence 2 :=
  “p q. !scheduleFamilyValDef.val 1 p q”

section ScheduleModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def stageLengthVal (p j st : V) : V :=
  freshLengthVal (coefficient j) (exponent j) p (π₂ st)

open scoped Classical in
noncomputable def scheduleStepAux
    (FL : V → V → V → V → V) (TC : V → V) (CK : V → V → V)
    (Ev Tr : V → V → V → V → V) (Ch : V → V → V → V)
    (CT : V → V → V) (Pr : V → V → V → V) (p j st : V) : V :=
  let S := π₁ st
  let L := π₂ st
  let n := FL (coefficient j) (exponent j) p L
  let x := TC n
  let t := CK j x
  let res := Ev S (program j) x t
  let tr := Tr S (program j) x t
  let sel := Ch n t tr
  let S' := if res = 1 ∧ sel ≠ 0 then CT (sel - 1) S else S
  let L' := Pr L n tr
  ⟪S', L'⟫

open scoped Classical in
noncomputable def scheduleConstructionAux
    (FL : V → V → V → V → V) (FLDef : 𝚺ᴬ₁.Semisentence 5)
    (hFL : ∀ n c k p L : V, FLDef.val.Evalb ![n, c, k, p, L] ↔ n = FL c k p L)
    (TC : V → V) (TCDef : 𝚺ᴬ₁.Semisentence 2) (hTC : 𝚺ᴬ₁-Function₁[V] TC via TCDef)
    (CK : V → V → V) (CKDef : 𝚺ᴬ₁.Semisentence 3) (hCK : 𝚺ᴬ₁-Function₂[V] CK via CKDef)
    (Ev : V → V → V → V → V) (EvDef : 𝚺ᴬ₁.Semisentence 5)
    (hEv : ∀ r S e x t : V, EvDef.val.Evalb ![r, S, e, x, t] ↔ r = Ev S e x t)
    (Tr : V → V → V → V → V) (TrDef : 𝚺ᴬ₁.Semisentence 5)
    (hTr : ∀ tr S e x t : V, TrDef.val.Evalb ![tr, S, e, x, t] ↔ tr = Tr S e x t)
    (Ch : V → V → V → V) (ChDef : 𝚺ᴬ₁.Semisentence 4) (hCh : 𝚺ᴬ₁-Function₃[V] Ch via ChDef)
    (CT : V → V → V) (CTDef : 𝚺ᴬ₁.Semisentence 3) (hCT : 𝚺ᴬ₁-Function₂[V] CT via CTDef)
    (Pr : V → V → V → V) (PrDef : 𝚺ᴬ₁.Semisentence 4) (hPr : 𝚺ᴬ₁-Function₃[V] Pr via PrDef) :
    PR.Construction V (scheduleBlueprintAux FLDef TCDef CKDef EvDef TrDef ChDef CTDef PrDef) where
  zero := fun v => ⟪0, v 0⟫
  succ := fun v j st => scheduleStepAux FL TC CK Ev Tr Ch CT Pr (v 0) j st
  zero_defined := .mk fun _ => by simp [scheduleBlueprintAux]
  succ_defined := .mk fun v => by
    have hfl' : ∀ w : Fin (1 + 1 + 1 + 1 + 1) → V, FLDef.val.Evalb w ↔ w 0 = FL (w 1) (w 2) (w 3) (w 4) :=
      fun w => by rw [fun_eq_vec_five w]; exact hFL _ _ _ _ _
    have hev' : ∀ w : Fin (1 + 1 + 1 + 1 + 1) → V, EvDef.val.Evalb w ↔ w 0 = Ev (w 1) (w 2) (w 3) (w 4) :=
      fun w => by rw [fun_eq_vec_five w]; exact hEv _ _ _ _ _
    have htr' : ∀ w : Fin (1 + 1 + 1 + 1 + 1) → V, TrDef.val.Evalb w ↔ w 0 = Tr (w 1) (w 2) (w 3) (w 4) :=
      fun w => by rw [fun_eq_vec_five w]; exact hTr _ _ _ _ _
    simp only [scheduleBlueprintAux, scheduleStepAux]
    simp [hfl', hTC.iff, hCK.iff, hev', htr', hCh.iff, hCT.iff, hPr.iff]
    set res := Ev (π₁ (v 1)) (program (v 2)) (TC (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1))))
      (CK (v 2) (TC (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1)))))
    set sel := Ch (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1)))
      (CK (v 2) (TC (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1)))))
      (Tr (π₁ (v 1)) (program (v 2)) (TC (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1))))
        (CK (v 2) (TC (FL (coefficient (v 2)) (exponent (v 2)) (v 3) (π₂ (v 1))))))
    by_cases hr : res = 1
    · by_cases hs : sel = 0 <;> simp [hr, hs]
    · simp [hr]

noncomputable def scheduleConstructionOf (FBVal : V → V → V) (FBValDef : 𝚺ᴬ₁.Semisentence 3)
    (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef) :
    PR.Construction V (scheduleBlueprint FBValDef) :=
  scheduleConstructionAux
    freshLengthVal freshLengthValDef freshLengthValDef_eval
    testCircuitHFS testCircuitHFSDef testCircuitHFS_defined
    clock clockDef clock_defined
    (evalOracle FBVal hFB) (evalOracleDef FBValDef) (evalOracleDef_eval FBVal hFB)
    (transcriptOracle FBVal hFB) (transcriptOracleDef FBValDef) (transcriptOracleDef_eval FBVal hFB)
    chooseVal chooseValDef chooseVal_defined
    consTable consTableDef consTable_defined
    protectionVal protectionValDef protectionVal_defined

open scoped Classical in
noncomputable def scheduleStepVal (p j st : V) : V :=
  let S := π₁ st
  let L := π₂ st
  let n := stageLengthVal p j st
  let x := testCircuitHFS n
  let t := clock j x
  let res := evalOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  let tr := transcriptOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  let sel := chooseVal n t tr
  let S' := if res = 1 ∧ sel ≠ 0 then consTable (sel - 1) S else S
  let L' := protectionVal L n tr
  ⟪S', L'⟫

noncomputable def scheduleState (p j : V) : V :=
  (scheduleConstructionOf finiteBstarVal finiteBstarValDef finiteBstarVal_defined).result ![p] j

instance scheduleState_defined : 𝚺ᴬ₁-Function₂[V] (fun j p => scheduleState p j) via scheduleStateDef :=
  .mk fun _ => by
    simp [scheduleStateDef, scheduleState,
      (scheduleConstructionOf finiteBstarVal finiteBstarValDef finiteBstarVal_defined).result_defined_iff]
    rfl

instance scheduleState_ordered_defined : 𝚺ᴬ₁-Function₂[V] scheduleState via scheduleStateOrderedDef :=
  .mk fun _ => by simp [scheduleStateOrderedDef]
instance scheduleState_definable : 𝚺ᴬ₁-Function₂[V] scheduleState :=
  scheduleState_ordered_defined.to_definable

@[simp] theorem scheduleState_zero (p : V) : scheduleState p 0 = ⟪0, p⟫ :=
  (scheduleConstructionOf finiteBstarVal finiteBstarValDef finiteBstarVal_defined).result_zero ![p]

theorem scheduleState_succ (p j : V) :
    scheduleState p (j + 1) = scheduleStepVal p j (scheduleState p j) := by
  unfold scheduleState
  rw [(scheduleConstructionOf finiteBstarVal finiteBstarValDef finiteBstarVal_defined).result_succ]
  rfl

noncomputable def scheduleFamilyVal (p q : V) : V :=
  finiteBstarVal (π₁ (scheduleState p p)) q

private theorem scheduleFamilyValDefAux_eval
    (StDef FBValDef : 𝚺ᴬ₁.Semisentence 3)
    (StFn : V → V → V) (hSt : 𝚺ᴬ₁-Function₂[V] (fun j p => StFn p j) via StDef)
    (FBFn : V → V → V) (hFB : 𝚺ᴬ₁-Function₂[V] FBFn via FBValDef)
    (b p q : V) :
    (scheduleFamilyValDefAux StDef FBValDef).val.Evalb ![b, p, q] ↔ b = FBFn (π₁ (StFn p p)) q := by
  simp [scheduleFamilyValDefAux, hSt.iff, hFB.iff]

@[simp] theorem scheduleFamilyValDef_eval (b p q : V) :
    scheduleFamilyValDef.val.Evalb ![b, p, q] ↔ b = scheduleFamilyVal p q :=
  scheduleFamilyValDefAux_eval scheduleStateDef finiteBstarValDef
    scheduleState scheduleState_defined finiteBstarVal finiteBstarVal_defined b p q

instance scheduleFamilyVal_defined : 𝚺ᴬ₁-Function₂[V] scheduleFamilyVal via scheduleFamilyValDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact scheduleFamilyValDef_eval _ _ _
instance scheduleFamilyVal_definable : 𝚺ᴬ₁-Function₂[V] scheduleFamilyVal :=
  scheduleFamilyVal_defined.to_definable

theorem scheduleFamilyVal_lt_two (p q : V) : scheduleFamilyVal p q < 2 :=
  finiteBstarVal_lt_two _ _

private theorem eval_one_two_aux (F : 𝚺ᴬ₁.Semisentence 3) (p q : V) :
    (“p q. !F.val 1 p q” : ArithmeticSemisentence 2).Evalb ![p, q] ↔ F.val.Evalb ![1, p, q] := by
  simp [Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three]

@[simp] theorem scheduleFamilyDef_eval (p q : V) :
    scheduleFamilyDef.Evalb ![p, q] ↔ scheduleFamilyVal p q = 1 :=
  (eval_one_two_aux scheduleFamilyValDef p q).trans
    ((scheduleFamilyValDef_eval 1 p q).trans eq_comm)

/-! ### Uniform Structural, Prefix, and Robustness Invariants -/

def ScheduleStructural (p j st : V) : Prop :=
  ReservedTable (π₁ st) ∧ lh (π₁ st) ≤ j ∧
    (∀ u < lh (π₁ st), p < lh (znth (π₁ st) u) ∧ lh (znth (π₁ st) u) ≤ π₂ st) ∧
    p ≤ π₂ st

private def scheduleStructuralPredOf (StOrd : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “j p. ∃ st S L lS, !StOrd st p j ∧ !pi₁Def S st ∧ !pi₂Def L st ∧
    !reservedTableDef S ∧ !lhDef lS S ∧ lS ≤ j ∧
    (∀ u < lS, ∃ w lw, !znthDef w S u ∧ !lhDef lw w ∧ p < lw ∧ lw ≤ L) ∧ p ≤ L”

private theorem scheduleStructuralPredOf_eval (StOrd : 𝚺ᴬ₁.Semisentence 3)
    (hSt : 𝚺ᴬ₁-Function₂[V] scheduleState via StOrd) (j p : V) :
    (scheduleStructuralPredOf StOrd).val.Evalb ![j, p] ↔ ScheduleStructural p j (scheduleState p j) := by
  simp [scheduleStructuralPredOf, ScheduleStructural, hSt.iff]

theorem scheduleStep_structural {p j st : V} (h : ScheduleStructural p j st) :
    ScheduleStructural p (j + 1) (scheduleStepVal p j st) := by
  obtain ⟨hres, hlen, hwords, hbound⟩ := h
  unfold scheduleStepVal; dsimp only
  set S := π₁ st
  set L := π₂ st
  set n := stageLengthVal p j st
  set x := testCircuitHFS n
  set t := clock j x
  set res := evalOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set tr := transcriptOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set sel := chooseVal n t tr
  have hmono : L ≤ protectionVal L n tr := protectionVal_old L n tr
  have hspec := freshLengthVal_spec j p L
  have hn_eq : freshLengthVal (coefficient j) (exponent j) p L = n := rfl
  rw [hn_eq] at hspec
  by_cases hins : res = 1 ∧ sel ≠ 0
  · simp only [ScheduleStructural, hins.1, hins.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, pi₁_pair, pi₂_pair]
    obtain ⟨q, hq_sel⟩ := (zero_or_succ sel).resolve_left hins.2
    have hsel_m1 : sel - 1 = q := by rw [hq_sel, add_sub_self]
    rw [hsel_m1]
    obtain ⟨_, _, _, hqw, hlhq, hqz0, _⟩ := chooseVal_sound hq_sel
    have hpos_q : 0 < lh q := by rw [hlhq]; exact lt_of_le_of_lt (Arithmetic.zero_le n) (lt_add_one n)
    have hgt_p : p < lh q := by rw [hlhq]; exact lt_of_le_of_lt hspec.1 (lt_add_one n)
    have hle_L' : lh q ≤ protectionVal L n tr := by rw [hlhq]; exact protectionVal_block L n tr
    refine ⟨⟨consTable_seq q S, fun u hu => ?_⟩, ?_, fun u hu => ?_, hbound.trans hmono⟩
    · rw [consTable_lh] at hu
      rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]; exact ⟨hqw, hpos_q, hqz0⟩
      · have hu' : u' < lh S := add_lt_add_iff_right 1 |>.mp hu
        rw [consTable_znth_succ q S hu']; exact hres.2 u' hu'
    · rw [consTable_lh]; exact add_le_add_left hlen 1
    · rw [consTable_lh] at hu
      rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]; exact ⟨hgt_p, hle_L'⟩
      · have hu' : u' < lh S := add_lt_add_iff_right 1 |>.mp hu
        rw [consTable_znth_succ q S hu']
        exact ⟨(hwords u' hu').1, (hwords u' hu').2.trans hmono⟩
  · simp only [ScheduleStructural, hins, ↓reduceIte, pi₁_pair, pi₂_pair]
    exact ⟨hres, hlen.trans (le_of_lt (lt_add_one j)),
      fun u hu => ⟨(hwords u hu).1, (hwords u hu).2.trans hmono⟩,
      hbound.trans hmono⟩

theorem scheduleState_structural (p j : V) :
    ScheduleStructural p j (scheduleState p j) := by
  let PDef := scheduleStructuralPredOf scheduleStateOrderedDef
  have hP : ∀ k : V, PDef.val.Evalb ![k, p] ↔ ScheduleStructural p k (scheduleState p k) :=
    fun k => scheduleStructuralPredOf_eval scheduleStateOrderedDef scheduleState_ordered_defined k p
  apply (hP j).mp
  have hd : 𝚺ᴬ₁-Predicate[V] (fun k => PDef.val.Evalb ![k, p]) :=
    ((show 𝚺ᴬ₁-Relation[V] (fun k p' => PDef.val.Evalb ![k, p']) via PDef from
      .mk fun v => by rw [Matrix.fun_eq_vec_two v]; rfl).to_definable.retractiont ![#0, &p]).of_iff
      fun _ => by simp
  refine ISigma1.sigma1_succ_induction hd ?_ ?_ j
  · apply (hP 0).mpr
    rw [ScheduleStructural, scheduleState_zero, pi₁_pair, pi₂_pair]
    have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
    refine ⟨⟨sequence_zero, fun i hi => False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) (hz ▸ hi))⟩,
      by simp [hz],
      fun u hu => False.elim ((not_lt_of_ge (Arithmetic.zero_le u)) (hz ▸ hu)),
      le_refl p⟩
  · intro k ih
    apply (hP (k + 1)).mpr
    rw [scheduleState_succ]
    exact scheduleStep_structural ((hP k).mp ih)

theorem scheduleFamily_reserved (p : V) : ReservedTable (π₁ (scheduleState p p)) :=
  (scheduleState_structural p p).1

theorem scheduleFamily_support_bound (p : V) : lh (π₁ (scheduleState p p)) ≤ p :=
  (scheduleState_structural p p).2.1

theorem scheduleFamilyVal_prefix (p q : V) (hq : WordNormalization.length q ≤ p) :
    scheduleFamilyVal p q = bstarVal1 q := by
  classical
  set S := π₁ (scheduleState p p)
  have hst := scheduleState_structural p p
  have hnm : ¬TableMem S q := by
    rintro ⟨_, u, hu, hzu⟩
    have hgt : p < lh (znth S u) := (hst.2.2.1 u hu).1
    rw [hzu] at hgt
    exact not_lt_of_ge hq hgt
  unfold scheduleFamilyVal finiteBstarVal
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two q)) with h0 | h1
  · simp [S, h0, hnm]
  · simp [S, h1, hnm]

theorem scheduleStep_prefix_agree {p j st q : V} (hst : Seq (π₁ st))
    (hq : Word q) (hlen : lh q ≤ π₂ st) :
    finiteBstarVal (π₁ (scheduleStepVal p j st)) q = finiteBstarVal (π₁ st) q ∧
      π₂ st ≤ π₂ (scheduleStepVal p j st) := by
  classical
  unfold scheduleStepVal; dsimp only
  set S := π₁ st
  set L := π₂ st
  set n := stageLengthVal p j st
  set x := testCircuitHFS n
  set t := clock j x
  set res := evalOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set tr := transcriptOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set sel := chooseVal n t tr
  have hmono : L ≤ protectionVal L n tr := protectionVal_old L n tr
  have hspec := freshLengthVal_spec j p L
  have hn_eq : freshLengthVal (coefficient j) (exponent j) p L = n := rfl
  rw [hn_eq] at hspec
  by_cases hins : res = 1 ∧ sel ≠ 0
  · simp only [hins.1, hins.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, pi₁_pair, pi₂_pair]
    refine ⟨?_, hmono⟩
    obtain ⟨w, hw_sel⟩ := (zero_or_succ sel).resolve_left hins.2
    have hsel_m1 : sel - 1 = w := by rw [hw_sel, add_sub_self]
    rw [hsel_m1]
    obtain ⟨_, _, _, _, hlhw, _, _⟩ := chooseVal_sound hw_sel
    have hw_ne : w ≠ norm q := by
      intro heq
      have hl1 : lh w = lh q := by rw [heq, norm_of_word hq]
      exact not_lt_of_ge hlen (lt_trans hspec.2.1 (by rw [← hl1, hlhw]; exact lt_add_one n))
    have htm : TableMem (consTable w S) q ↔ TableMem S q := by
      rw [tableMem_consTable hst]
      exact ⟨fun h => h.resolve_left hw_ne, Or.inr⟩
    unfold finiteBstarVal
    rw [propext htm]
  · simp [hins, hmono]

private def forwardAgreePredOf (StOrd FBVal : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “d p a q. ∃ sa sd b1 b2 La Ld,
    !StOrd sa p a ∧ !StOrd sd p (a + d) ∧
    !pi₁Def b1 sa ∧ !pi₁Def b2 sd ∧ !pi₂Def La sa ∧ !pi₂Def Ld sd ∧
    (∃ v, !FBVal v b1 q ∧ !FBVal v b2 q) ∧ La ≤ Ld”

theorem scheduleState_forward_agree (p a d : V) {q : V}
    (hq : Word q) (hlen : lh q ≤ π₂ (scheduleState p a)) :
    finiteBstarVal (π₁ (scheduleState p (a + d))) q =
      finiteBstarVal (π₁ (scheduleState p a)) q ∧
      π₂ (scheduleState p a) ≤ π₂ (scheduleState p (a + d)) := by
  let PDef := forwardAgreePredOf scheduleStateOrderedDef finiteBstarValDef
  have hP : ∀ k : V, PDef.val.Evalb ![k, p, a, q] ↔
      (finiteBstarVal (π₁ (scheduleState p (a + k))) q =
        finiteBstarVal (π₁ (scheduleState p a)) q ∧
        π₂ (scheduleState p a) ≤ π₂ (scheduleState p (a + k))) := by
    intro k
    simp [PDef, forwardAgreePredOf, scheduleState_ordered_defined.iff, finiteBstarVal_defined.iff, eq_comm]
  apply (hP d).mp
  have hd : 𝚺ᴬ₁-Predicate[V] (fun k => PDef.val.Evalb ![k, p, a, q]) :=
    ((show 𝚺ᴬ₁.Defined (fun v : Fin 4 → V => PDef.val.Evalb ![v 0, v 1, v 2, v 3]) PDef from
      .mk fun v => by rw [Matrix.fun_eq_vec_four v]; rfl).to_definable.retractiont ![#0, &p, &a, &q]).of_iff
      fun _ => by simp
  refine ISigma1.sigma1_succ_induction hd ?_ ?_ d
  · exact (hP 0).mpr (by simp)
  · intro k ih
    obtain ⟨heq_k, hle_k⟩ := (hP k).mp ih
    apply (hP (k + 1)).mpr
    rw [← add_assoc, scheduleState_succ]
    have hseq_ak := (scheduleState_structural p (a + k)).1.1
    obtain ⟨hstep_eq, hstep_le⟩ := scheduleStep_prefix_agree hseq_ak hq (hlen.trans hle_k)
    exact ⟨hstep_eq.trans heq_k, hle_k.trans hstep_le⟩

/-- Single-stage diagonal defeat in `Peano`: after executing stage `j` on `st`,
every table `T` agreeing with `π₁ st'` through `π₂ st'` defeats candidate `j`
on `testCircuitHFS (stageLengthVal p j st)`. -/
theorem scheduleStep_robust [V↓[ℒₒᵣ] ⊧* Peano] {p j st T : V}
    (hst : ScheduleStructural p j st)
    (hag : ∀ q : V, Word q → lh q ≤ π₂ (scheduleStepVal p j st) →
      finiteBstarVal T q = finiteBstarVal (π₁ (scheduleStepVal p j st)) q) :
    let n := stageLengthVal p j st
    let x := testCircuitHFS n
    let t := clock j x
    let ev := evalOracle finiteBstarVal finiteBstarVal_defined T (program j) x t
    let sb := satBoolVal finiteBstarVal finiteBstarVal_defined T x
    ¬((sb = 1 ∧ ev = 2) ∨ (sb = 0 ∧ ev = 1)) := by
  classical
  set S := π₁ st
  set L := π₂ st
  set n := stageLengthVal p j st
  set x := testCircuitHFS n
  set t := clock j x
  set res := evalOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set tr := transcriptOracle finiteBstarVal finiteBstarVal_defined S (program j) x t
  set sel := chooseVal n t tr
  have hst'_eq : scheduleStepVal p j st =
      ⟪if res = 1 ∧ sel ≠ 0 then consTable (sel - 1) S else S, protectionVal L n tr⟫ := rfl
  have hspec := freshLengthVal_spec j p L
  have hn_eq : freshLengthVal (coefficient j) (exponent j) p L = n := rfl
  rw [hn_eq] at hspec
  have hempty : ∀ z : V, Word z → lh z = n → finiteBstarVal S (prependBit 1 z) = 0 := by
    intro z hz hlz
    have hw := prependBit_word 1 z
    have hlw : lh (prependBit 1 z) = n + 1 := by
      rw [prependBit_lh one_lt_two, length_of_word hz, hlz, add_comm]
    have hnm : ¬TableMem S (prependBit 1 z) := by
      rintro ⟨_, u, hu, hzu⟩
      have hle_L : lh (znth S u) ≤ L := (hst.2.2.1 u hu).2
      rw [hzu, norm_of_word hw, hlw] at hle_L
      exact not_lt_of_ge hle_L (lt_trans hspec.2.1 (lt_add_one n))
    unfold finiteBstarVal
    simp [bstarVal1_prependBit_one, hnm]
  have htr_agree : ∀ q : V, Word q → TableMem tr q →
      (finiteBstarVal T q = 1 ↔ finiteBstarVal S q = 1) := by
    intro q hq htm
    have hprot : lh q ≤ π₂ (scheduleStepVal p j st) := by
      rw [hst'_eq, pi₂_pair]; exact protectionVal_trace hq htm
    rw [hag q hq hprot, hst'_eq, pi₁_pair]
    by_cases hins : res = 1 ∧ sel ≠ 0
    · simp only [hins.1, hins.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      obtain ⟨w, hw_sel⟩ := (zero_or_succ sel).resolve_left hins.2
      have hsel_m1 : sel - 1 = w := by rw [hw_sel, add_sub_self]
      rw [hsel_m1]
      obtain ⟨_, _, _, _, _, _, hnot_tr⟩ := chooseVal_sound hw_sel
      have hw_ne : w ≠ norm q := by
        intro heq; rw [norm_of_word hq] at heq; exact hnot_tr (heq ▸ htm)
      have htm_iff : TableMem (consTable w S) q ↔ TableMem S q := by
        rw [tableMem_consTable hst.1.1]
        exact ⟨fun h => h.resolve_left hw_ne, Or.inr⟩
      unfold finiteBstarVal
      rw [propext htm_iff]
    · simp [hins]
  have hev_eq : evalOracle finiteBstarVal finiteBstarVal_defined T (program j) x t = res :=
    evalOracle_congr_transcript finiteBstarVal finiteBstarVal
      finiteBstarVal_defined finiteBstarVal_defined htr_agree
  dsimp only
  rw [hev_eq]
  rintro (⟨hsb1, hres2⟩ | ⟨hsb0, hres1⟩)
  · have hins_false : ¬(res = 1 ∧ sel ≠ 0) := by
      rintro ⟨hr1, _⟩
      have h12 : (1 : V) + 0 = 1 + 1 :=
        (add_zero (1 : V)).trans (hr1.symm.trans (hres2.trans one_add_one_eq_two.symm))
      exact zero_ne_one (add_left_cancel h12)
    have hS'_eq : π₁ (scheduleStepVal p j st) = S := by
      rw [hst'_eq, pi₁_pair]; simp [hins_false]
    obtain ⟨z, hz, hlz, hTz⟩ :=
      (satBoolVal_testCircuitHFS finiteBstarVal finiteBstarVal_defined T n).mp hsb1
    have hwz := prependBit_word 1 z
    have hlwz : lh (prependBit 1 z) ≤ π₂ (scheduleStepVal p j st) := by
      rw [hst'_eq, pi₂_pair, prependBit_lh one_lt_two, length_of_word hz, hlz, add_comm]
      exact protectionVal_block L n tr
    rw [hag _ hwz hlwz, hS'_eq, hempty z hz hlz] at hTz
    exact zero_ne_one hTz
  · obtain ⟨htr_seq, htr_lh⟩ :=
      transcriptOracle_seq_lh finiteBstarVal finiteBstarVal_defined S (program j) x t
    have hsel_ne : sel ≠ 0 := chooseVal_ne_zero htr_seq htr_lh hspec.2.2
    have hins_true : res = 1 ∧ sel ≠ 0 := ⟨hres1, hsel_ne⟩
    obtain ⟨w, hw_sel⟩ := (zero_or_succ sel).resolve_left hsel_ne
    obtain ⟨m, _, rfl, hwm, hlhw, _, _⟩ := chooseVal_sound hw_sel
    have hS'_eq : π₁ (scheduleStepVal p j st) = consTable (candWord n m) S := by
      rw [hst'_eq, pi₁_pair]
      have hsub : sel - 1 = candWord n m := by rw [hw_sel, add_sub_self]
      simp [hins_true, hsub]
    have hl_le : lh (candWord n m) ≤ π₂ (scheduleStepVal p j st) := by
      rw [hst'_eq, pi₂_pair, hlhw]; exact protectionVal_block L n tr
    have hmem_S' : TableMem (π₁ (scheduleStepVal p j st)) (candWord n m) := by
      rw [hS'_eq, tableMem_consTable hst.1.1]
      exact Or.inl (norm_of_word hwm).symm
    have hS'1 : finiteBstarVal (π₁ (scheduleStepVal p j st)) (candWord n m) = 1 := by
      unfold finiteBstarVal; simp [hmem_S']
    have hT1 : finiteBstarVal T (prependBit 1 (bitsHFS n m)) = 1 :=
      (hag (candWord n m) hwm hl_le).trans hS'1
    have hsat1 : satBoolVal finiteBstarVal finiteBstarVal_defined T x = 1 :=
      (satBoolVal_testCircuitHFS finiteBstarVal finiteBstarVal_defined T n).mpr
        ⟨bitsHFS n m, bitsHFS_word n m, bitsHFS_lh n m, hT1⟩
    exact zero_ne_one (hsb0.symm.trans hsat1)

/-- Uniform family defeat in `Peano`: for every `i < p` (including nonstandard parameters),
`scheduleFamily p` defeats candidate `i` at `x = testCircuitHFS (stageLengthVal p i (scheduleState p i))`
(whose normalized length is `≥ p`). -/
theorem scheduleFamily_defeats_stage [V↓[ℒₒᵣ] ⊧* Peano] {p i : V} (hi : i < p) :
    let n := stageLengthVal p i (scheduleState p i)
    let x := testCircuitHFS n
    let t := clock i x
    let S_p := π₁ (scheduleState p p)
    p ≤ WordNormalization.length x ∧
      ¬((satBoolVal finiteBstarVal finiteBstarVal_defined S_p x = 1 ∧
          evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t = 2) ∨
        (satBoolVal finiteBstarVal finiteBstarVal_defined S_p x = 0 ∧
          evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t = 1)) := by
  refine ⟨freshLengthVal_input_guard i p (π₂ (scheduleState p i)), ?_⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hi)
  apply scheduleStep_robust (T := π₁ (scheduleState p p)) (scheduleState_structural p i)
  intro q hq hlen
  rw [← scheduleState_succ] at hlen ⊢
  have hfw := (scheduleState_forward_agree p (i + 1) d hq hlen).1
  rwa [← hd] at hfw

end ScheduleModel

/-! ### `Nat` Correspondence for `scheduleState` and `scheduleFamily` -/

private theorem sub_nat_one (a : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) (a + 1) 1 = a :=
  add_sub_self (a := a) (b := (1 : Nat))

theorem scheduleStepVal_nat (p j : Nat) (s : PNP.OracleFiniteSchedule.State) :
    scheduleStepVal (V := Nat) p j ⟪encodeTableNat s.1, s.2⟫ =
      (⟪encodeTableNat (PNP.OracleFiniteSchedule.step PNP.CircuitClosureOracle.bstar p j s).1,
        (PNP.OracleFiniteSchedule.step PNP.CircuitClosureOracle.bstar p j s).2⟫ : Nat) := by
  have hcand := projections_nat j
  have he : program (V := Nat) j = (PNP.OracleFiniteSchedule.candidate j).1 :=
    congrArg (fun t : Nat × Nat × Nat => t.1) hcand
  have hc : coefficient (V := Nat) j = (PNP.OracleFiniteSchedule.candidate j).2.1 :=
    congrArg (fun t : Nat × Nat × Nat => t.2.1) hcand
  have hk : exponent (V := Nat) j = (PNP.OracleFiniteSchedule.candidate j).2.2 :=
    congrArg (fun t : Nat × Nat × Nat => t.2.2) hcand
  have hn : stageLengthVal (V := Nat) p j ⟪encodeTableNat s.1, s.2⟫ =
      PNP.OracleFiniteSchedule.stageLength p j s := by
    simp [stageLengthVal, hc, hk, freshLengthVal_nat, PNP.OracleFiniteSchedule.stageLength]
  set n := PNP.OracleFiniteSchedule.stageLength p j s
  have hx : testCircuitHFS (V := Nat) n = encodeWordNat (PNP.OracleCircuitFresh.input n) :=
    testCircuitHFS_nat n
  have ht : clock (V := Nat) j (encodeWordNat (PNP.OracleCircuitFresh.input n)) =
      PNP.OracleFiniteSchedule.clock j n := by
    have hlen : WordNormalization.length (encodeWordNat (PNP.OracleCircuitFresh.input n) : Nat) =
        (PNP.OracleCircuitFresh.input n).length := by simp [encodeWordNat_eq]
    simp [clock, hc, hk, hlen, PNP.OracleFiniteSchedule.clock, PNP.OracleCircuitFresh.fuel]
  set t := PNP.OracleFiniteSchedule.clock j n
  have hev : evalOracle (V := Nat) finiteBstarVal finiteBstarVal_defined
      (encodeTableNat s.1) (program j) (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
      match PNP.OracleFiniteSchedule.result PNP.CircuitClosureOracle.bstar p j s with
      | none => 0 | some false => 1 | some true => 2 := by
    rw [he]
    dsimp only [PNP.OracleFiniteSchedule.result, n, t]
    exact evalOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat s.1)
      (PNP.OracleFiniteSchedule.candidate j).1
      (PNP.OracleTapeMachine.finiteOracle PNP.CircuitClosureOracle.bstar s.1)
      (finiteBstarVal_nat s.1) (PNP.OracleCircuitFresh.input n) t
  have htr : transcriptOracle (V := Nat) finiteBstarVal finiteBstarVal_defined
      (encodeTableNat s.1) (program j) (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
      encodeTableNat (PNP.OracleFiniteSchedule.asked PNP.CircuitClosureOracle.bstar p j s) := by
    rw [he]
    dsimp only [PNP.OracleFiniteSchedule.asked, n, t]
    exact transcriptOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat s.1)
      (PNP.OracleFiniteSchedule.candidate j).1
      (PNP.OracleTapeMachine.finiteOracle PNP.CircuitClosureOracle.bstar s.1)
      (finiteBstarVal_nat s.1) (PNP.OracleCircuitFresh.input n) t
  unfold scheduleStepVal; dsimp only
  rw [pi₁_pair, pi₂_pair, hn, hx, ht, hev, htr, chooseVal_nat, protectionVal_nat]
  unfold PNP.OracleFiniteSchedule.step PNP.OracleFiniteSchedule.selected
  change ⟪_, _⟫ = ⟪encodeTableNat ((if PNP.OracleFiniteSchedule.result PNP.CircuitClosureOracle.bstar p j s = some false then
      PNP.FreshBlock.choose n t (PNP.OracleFiniteSchedule.asked PNP.CircuitClosureOracle.bstar p j s) else none).map
      (fun q => q :: s.1) |>.getD s.1), _⟫
  cases hr : PNP.OracleFiniteSchedule.result PNP.CircuitClosureOracle.bstar p j s with
  | none => simp [n]
  | some b =>
    cases b with
    | true => simp [n]
    | false =>
      cases hch : PNP.FreshBlock.choose n t
          (PNP.OracleFiniteSchedule.asked PNP.CircuitClosureOracle.bstar p j s) with
      | none => simp [n]
      | some q =>
        have hne : ((encodeWordNat q : Nat) + 1 : Nat) ≠ 0 := Nat.succ_ne_zero _
        simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Option.map_some, Option.getD_some]
        rw [sub_nat_one, consTable_nat]

theorem scheduleState_nat (p j : Nat) :
    scheduleState (V := Nat) p j =
      (⟪encodeTableNat (PNP.OracleFiniteSchedule.state PNP.CircuitClosureOracle.bstar p j).1,
        (PNP.OracleFiniteSchedule.state PNP.CircuitClosureOracle.bstar p j).2⟫ : Nat) := by
  induction j with
  | zero => simp [PNP.OracleFiniteSchedule.state]
  | succ j ih =>
    rw [scheduleState_succ, ih, scheduleStepVal_nat]
    rfl

theorem scheduleFamilyVal_nat (p : Nat) (q : List Bool) :
    scheduleFamilyVal (V := Nat) p (encodeWordNat q) =
      if PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar p q then 1 else 0 := by
  rw [scheduleFamilyVal, scheduleState_nat, pi₁_pair, finiteBstarVal_nat]
  rfl

theorem scheduleFamilyDef_nat (p : Nat) (q : List Bool) :
    scheduleFamilyDef.Evalb (M := Nat) ![p, encodeWordNat q] ↔
      PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar p q = true := by
  rw [scheduleFamilyDef_eval, scheduleFamilyVal_nat]
  cases PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar p q <;> simp

/-! ### Uniform `Peano` Theorems for `scheduleState` and `scheduleFamily` -/

/-- Clocked Boolean evaluation relation `R_O(w, x, b)` for packed oracle-machine candidate
`w = ⟪e, ⟪c, k⟫⟫` under polynomial clock `c * (length x + 1)^k`. -/
def oracleClockedRel (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “w x b. b < 2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !(oracleRunTrace O) (b + 1) e x t”

/-- Specified `(e, c, k)` candidate certificate formula for `satFormula O`. -/
def oracleSpecCertOf (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate (oracleClockedRel O) (satFormula O)

private theorem oracleSpecCertOf_eval_aux {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (S : ArithmeticSemisentence 1) (RT : ArithmeticSemisentence 4) (w : V) :
    (PNP.LanguageTransport.certificate
      (“w x b. b < 2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧ !RT (b + 1) e x t” :
        ArithmeticSemisentence 3) S).Evalb ![w] ↔
      ∀ x : V,
        (S.Evalb ![x] → RT.Evalb ![2, program w, x, clock w x]) ∧
        (¬S.Evalb ![x] → RT.Evalb ![1, program w, x, clock w x]) := by
  simp [PNP.LanguageTransport.certificate, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, numeral_eq_natCast,
    one_lt_two, Arithmetic.two_pos, one_add_one_eq_two]

private theorem oracleSpecCertOf_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 1) (w : V) :
    (oracleSpecCertOf O).Evalb ![w] ↔
      ∀ x : V,
        ((satFormula O).Evalb ![x] →
          (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
        (¬(satFormula O).Evalb ![x] →
          (oracleRunTrace O).Evalb ![1, program w, x, clock w x]) :=
  oracleSpecCertOf_eval_aux (satFormula O) (oracleRunTrace O) w

theorem oracleSpecCert_of_reserved_table {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) {e : V} (he : ReservedTable e)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ finiteBstarVal e q = 1)) :
    (oracleSpecCertOf O).Evalb ![pack (compileOneQuery e) (3 * e + 31) 1] := by
  have aux : ∀ (FB0 : ArithmeticSemisentence 2),
      Peano ⊢ (“∀ e, !reservedTableDef.val e →
        (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !FB0 e q)) →
        ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l,
          !PNP.WordNormalization.lengthDef.val l x →
          ((!(satFormula O) x → !(oracleRunTrace O) 2 c x ((3 * e + 31) * (l + 1))) ∧
           (¬!(satFormula O) x → !(oracleRunTrace O) 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) →
      ∀ e0 : V, ReservedTable e0 →
        (∀ q : V, Word q → (O.Evalb ![q] ↔ FB0.Evalb ![e0, q])) →
        ∃ c : V, c = compileOneQuery e0 ∧ ∀ x : V,
          ((satFormula O).Evalb ![x] →
            (oracleRunTrace O).Evalb ![2, c, x, (3 * e0 + 31) * (WordNormalization.length x + 1)]) ∧
          (¬(satFormula O).Evalb ![x] →
            (oracleRunTrace O).Evalb ![1, c, x, (3 * e0 + 31) * (WordNormalization.length x + 1)]) := by
    intro FB0 hp
    have hs := Theory.Proof.sound hp (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four, numeral_eq_natCast,
      -satFormula_eval, -oracleRunTrace_eval] using hs
  obtain ⟨c, rfl, hrun⟩ := aux finiteBstarDef (pa_reserved_table_solves_oracle O) e he
    (fun q hq => (hag q hq).trans (finiteBstarDef_eval e q).symm)
  rw [oracleSpecCertOf_eval]
  intro x
  simpa [program_pack, clock_pack, power_one] using hrun x

theorem oracleSpecCert_defeated_by_schedule {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) {p i : V} (hi : i < p)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ scheduleFamilyVal p q = 1)) :
    ¬(oracleSpecCertOf O).Evalb ![i] := by
  intro hcert
  rw [oracleSpecCertOf_eval] at hcert
  set n := stageLengthVal p i (scheduleState p i)
  set x := testCircuitHFS n
  set t := clock i x
  set S_p := π₁ (scheduleState p p)
  have hag_S : ∀ q : V, Word q → (O.Evalb ![q] ↔ finiteBstarVal S_p q = 1) := hag
  have hsat_iff : (satFormula O).Evalb ![x] ↔
      satBoolVal finiteBstarVal finiteBstarVal_defined S_p x = 1 :=
    satFormula_iff_satBoolVal finiteBstarVal finiteBstarVal_defined (fun q hq _ => hag_S q hq)
  obtain ⟨tr, htr⟩ := isOracleTrace_exists O (program i) x t
  have hfin : observeOracle (program i) (znth tr t) =
      evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t := by
    rw [evalOracle]
    exact congrArg (observeOracle (program i))
      (isOracleTrace_eq_execOracle finiteBstarVal finiteBstarVal_defined hag_S htr t (le_refl _))
  have hextr : ∀ {b : V}, (oracleRunTrace O).Evalb ![b, program i, x, t] →
      evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t = b := fun {b} hr =>
    ((oracleRunTrace_eval O b (program i) x t).mp hr).2.elim fun _ htr' => by
      rw [← hfin, ← isOracleTrace_unique htr'.1 htr t (le_refl _)]; exact htr'.2.symm
  have hdef := (scheduleFamily_defeats_stage hi).2
  rcases le_one_iff_eq_zero_or_one.mp
      (lt_two_iff_le_one.mp (satBoolVal_lt_two finiteBstarVal finiteBstarVal_defined S_p x)) with hsb0 | hsb1
  · exact hdef (Or.inr ⟨hsb0, hextr ((hcert x).2 fun hs => zero_ne_one (hsb0.symm.trans (hsat_iff.mp hs)))⟩)
  · exact hdef (Or.inl ⟨hsb1, hextr ((hcert x).1 (hsat_iff.mpr hsb1))⟩)

private theorem pa_schedule_invariants_aux
    (StOrd : 𝚺ᴬ₁.Semisentence 3) (Fam : ArithmeticSemisentence 2)
    (B : ArithmeticSemisentence 1) (FB : ArithmeticSemisentence 2)
    (hSt : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (st p j : V),
      StOrd.val.Evalb ![st, p, j] ↔ st = scheduleState p j)
    (hFam : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p q : V),
      Fam.Evalb ![p, q] ↔ scheduleFamilyVal p q = 1)
    (hB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q : V),
      B.Evalb ![q] ↔ bstarVal1 q = 1)
    (hFB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e q : V),
      FB.Evalb ![e, q] ↔ finiteBstarVal e q = 1) :
    Peano ⊢ (“∀ p, ∃ st S lS, !StOrd.val st p p ∧ !pi₁Def.val S st ∧
      !reservedTableDef.val S ∧ !lhDef.val lS S ∧ lS ≤ p ∧
      (∀ q, (!Fam p q ↔ !FB S q)) ∧
      (∀ q lq, !PNP.WordNormalization.lengthDef.val lq q → lq ≤ p → (!Fam p q ↔ !B q))” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ p : M, ReservedTable (π₁ (scheduleState p p)) ∧
      lh (π₁ (scheduleState p p)) ≤ p ∧
      (∀ q : M, Fam.Evalb ![p, q] ↔ FB.Evalb ![π₁ (scheduleState p p), q]) ∧
      (∀ q : M, WordNormalization.length q ≤ p → (Fam.Evalb ![p, q] ↔ B.Evalb ![q])) by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, hSt] using this
  intro p
  refine ⟨scheduleFamily_reserved p, scheduleFamily_support_bound p,
    fun q => (hFam p q).trans (hFB _ q).symm, fun q hq => ?_⟩
  rw [hFam, hB, scheduleFamilyVal_prefix p q hq]

/-- Uniform `Peano` structural, reserved-table, support-bound (`lh S_p ≤ p`), and
prefix-agreement (`length q ≤ p → family p q ↔ bstar q`) invariants for `scheduleFamilyDef`. -/
theorem pa_schedule_invariants :
    Peano ⊢ (“∀ p, ∃ st S lS, !scheduleStateOrderedDef.val st p p ∧ !pi₁Def.val S st ∧
      !reservedTableDef.val S ∧ !lhDef.val lS S ∧ lS ≤ p ∧
      (∀ q, (!scheduleFamilyDef p q ↔ !finiteBstarDef S q)) ∧
      (∀ q lq, !PNP.WordNormalization.lengthDef.val lq q → lq ≤ p →
        (!scheduleFamilyDef p q ↔ !bstarDef q))” : ArithmeticSentence) :=
  pa_schedule_invariants_aux scheduleStateOrderedDef scheduleFamilyDef bstarDef finiteBstarDef
    (fun _ _ _ => scheduleState_ordered_defined.iff)
    (fun p q => scheduleFamilyDef_eval p q)
    (fun q => bstarDef_eval q)
    (fun e q => finiteBstarDef_eval e q)

/-- Uniform `Peano` solver & indexed candidate defeat for any oracle `O` agreeing on binary words
with `scheduleFamilyDef p` (handling arbitrary nonstandard `p, e, c, k`). -/
theorem pa_schedule_solves_and_defeats (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ p, (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !scheduleFamilyDef p q)) →
      (∃ w, !(oracleSpecCertOf O) w) ∧
      (∀ i < p, ¬!(oracleSpecCertOf O) i) ∧
      (∀ e c k w, !packDef.val w e c k → w < p → ¬!(oracleSpecCertOf O) w)” : ArithmeticSentence) := by
  have aux : ∀ (Fam : ArithmeticSemisentence 2) (Cert : ArithmeticSemisentence 1)
      (_hFam : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p q : V),
        Fam.Evalb ![p, q] ↔ scheduleFamilyVal p q = 1)
      (_hCert : Cert = oracleSpecCertOf O),
      Peano ⊢ (“∀ p, (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !Fam p q)) →
        (∃ w, !Cert w) ∧
        (∀ i < p, ¬!Cert i) ∧
        (∀ e c k w, !packDef.val w e c k → w < p → ¬!Cert w)” : ArithmeticSentence) := by
    intro Fam Cert hFam hCert
    apply complete.{0} Peano _; intro M _ _
    suffices ∀ p : M, (∀ q : M, Word q → (O.Evalb ![q] ↔ Fam.Evalb ![p, q])) →
        (∃ w : M, Cert.Evalb ![w]) ∧
        (∀ i : M, i < p → ¬Cert.Evalb ![i]) ∧
        (∀ e c k : M, pack e c k < p → ¬Cert.Evalb ![pack e c k]) by
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
        Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four] using this
    intro p hag
    subst hCert
    have hag_val : ∀ q : M, Word q → (O.Evalb ![q] ↔ scheduleFamilyVal p q = 1) :=
      fun q hq => (hag q hq).trans (hFam p q)
    refine ⟨⟨_, oracleSpecCert_of_reserved_table O (scheduleFamily_reserved p) hag_val⟩,
      fun i hi => oracleSpecCert_defeated_by_schedule O hi hag_val,
      fun e c k hlt => oracleSpecCert_defeated_by_schedule O hlt hag_val⟩
  exact aux scheduleFamilyDef (oracleSpecCertOf O) (fun p q => scheduleFamilyDef_eval p q) rfl

end ScheduleInternalization

/-! ## Section 3: Specified-Clock Witness-Bounded Oracle Consistency Switch (`#69`) -/

section SpecifiedClockSwitch

/-- Witness-bounded triggered oracle over `CircuitClosureOracle.bstar` switching to
`OracleFiniteSchedule.family bstar (r + 1)` at the least witness-bounded hit stage `r ≤ |q|`. -/
noncomputable def specifiedSwitchedOracle : List Bool → Bool :=
  PNP.OracleTrigger.triggeredOracle List.length PNP.CircuitClosureOracle.bstar
    (fun r => PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar (r + 1))
    PNP.WitnessBoundedTrigger.hit

theorem firstTrigger_primrec {test : Nat → Bool} (ht : Primrec test) :
    Primrec (PNP.OracleTrigger.firstTrigger test) := by
  have hstep : Primrec (fun p : Unit × Nat × Option Nat =>
      if p.2.2 = none then
        if test (p.2.1 + 1) then some (p.2.1 + 1) else none
      else p.2.2) := by
    have hn1 : Primrec (fun p : Unit × Nat × Option Nat => p.2.1 + 1) :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hacc : Primrec (fun p : Unit × Nat × Option Nat => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp hacc (Primrec.const (none : Option Nat)))
      (Primrec.ite (Primrec.eq.comp (ht.comp hn1) (Primrec.const true))
        (Primrec.option_some.comp hn1) (Primrec.const none))
      hacc
  have hrec : Primrec₂ (fun (_ : Unit) (n : Nat) => PNP.OracleTrigger.firstTrigger test n) :=
    (Primrec.nat_rec (Primrec.const (if test 0 then some 0 else none)) hstep.to₂).of_eq fun () n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Nat.rec_add_one, ih, PNP.OracleTrigger.firstTrigger]
        cases PNP.OracleTrigger.firstTrigger test n <;> cases test (n + 1) <;> rfl
  exact hrec.comp (Primrec.const ()) Primrec.id

theorem specifiedSwitchedOracle_primrec : Primrec specifiedSwitchedOracle := by
  have htrig : Primrec (fun q : List Bool =>
      PNP.OracleTrigger.firstTrigger PNP.WitnessBoundedTrigger.hit q.length) :=
    (firstTrigger_primrec PNP.WitnessBoundedTrigger.hit_primrec).comp Primrec.list_length
  have hfam : Primrec₂ (fun (q : List Bool) (r : Nat) =>
      PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar (r + 1) q) :=
    (PNP.OracleFiniteSchedule.family_primrec PNP.CircuitClosureOracle.bstar
      PNP.CircuitClosureOracle.bstar_primrec).comp (Primrec.succ.comp Primrec.snd) Primrec.fst
  exact (Primrec.option_getD.comp (Primrec.option_map htrig hfam)
    PNP.CircuitClosureOracle.bstar_primrec).of_eq fun q => by
      simp only [specifiedSwitchedOracle, PNP.OracleTrigger.triggeredOracle]
      cases PNP.OracleTrigger.firstTrigger PNP.WitnessBoundedTrigger.hit q.length <;> rfl

/-- Abstract positive `𝚺ᴬ₁` defining formula for the witness-bounded switched oracle. -/
noncomputable def switchedOraclePosOf (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !PNP.WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !PNP.WitnessBoundedSwitch.leastHitDef.val r ∧ !FamVal 1 (r + 1) q) ∨
     ((∀ r <⁺ l, ¬!PNP.WitnessBoundedSwitch.leastHitDef.val r) ∧ !BVal 1 q))”

/-- Abstract negative `𝚺ᴬ₁` defining formula for the witness-bounded switched oracle. -/
noncomputable def switchedOracleNegOf (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !PNP.WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !PNP.WitnessBoundedSwitch.leastHitDef.val r ∧ !FamVal 0 (r + 1) q) ∨
     ((∀ r <⁺ l, ¬!PNP.WitnessBoundedSwitch.leastHitDef.val r) ∧ !BVal 0 q))”

noncomputable def specifiedSwitchedOraclePos : 𝚺ᴬ₁.Semisentence 1 :=
  switchedOraclePosOf scheduleFamilyValDef bstarVal1Def

noncomputable def specifiedSwitchedOracleNeg : 𝚺ᴬ₁.Semisentence 1 :=
  switchedOracleNegOf scheduleFamilyValDef bstarVal1Def

noncomputable def specifiedSwitchedOracleDef : ArithmeticSemisentence 1 :=
  specifiedSwitchedOraclePos.val

section SwitchedOracleModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem switchedOraclePosOf_eval (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via FamVal)
    (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via BVal) (q : V) :
    (switchedOraclePosOf FamVal BVal).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q,
        PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r]) ∧
        bFn q = 1) := by
  simp [switchedOraclePosOf, hFam.iff, hB.iff, -PNP.WitnessBoundedSwitch.leastHitDef_eval,
    Semiformula.eval_substs, Matrix.constant_eq_singleton, eq_comm]

private theorem switchedOracleNegOf_eval (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via FamVal)
    (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via BVal) (q : V) :
    (switchedOracleNegOf FamVal BVal).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q,
        PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 0) ∨
      ((∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r]) ∧
        bFn q = 0) := by
  simp [switchedOracleNegOf, hFam.iff, hB.iff, -PNP.WitnessBoundedSwitch.leastHitDef_eval,
    Semiformula.eval_substs, Matrix.constant_eq_singleton, eq_comm]

@[simp] theorem specifiedSwitchedOracleDef_eval (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q,
        PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r]) ∧
        bstarVal1 q = 1) :=
  switchedOraclePosOf_eval scheduleFamilyValDef bstarVal1Def
    scheduleFamilyVal scheduleFamilyVal_defined bstarVal1 bstarVal1_defined q

theorem specifiedSwitchedOracleNeg_eval (q : V) :
    specifiedSwitchedOracleNeg.val.Evalb ![q] ↔ ¬specifiedSwitchedOracleDef.Evalb ![q] := by
  rw [specifiedSwitchedOracleNeg,
    switchedOracleNegOf_eval scheduleFamilyValDef bstarVal1Def
      scheduleFamilyVal scheduleFamilyVal_defined bstarVal1 bstarVal1_defined q,
    specifiedSwitchedOracleDef_eval]
  by_cases hex : ∃ r ≤ WordNormalization.length q, PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r]
  · obtain ⟨r₀, hr₀_le, hr₀⟩ := hex
    have hnotall : ¬∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] :=
      fun hall => hall r₀ hr₀_le hr₀
    have hex_eq : ∀ b : V,
        (∃ r ≤ WordNormalization.length q,
          PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = b) ↔
        scheduleFamilyVal (r₀ + 1) q = b := fun b =>
      ⟨fun hx => hx.elim fun _ hr => PNP.WitnessBoundedSwitch.leastHit_unique hr.2.1 hr₀ ▸ hr.2.2,
       fun hb => ⟨r₀, hr₀_le, hr₀, hb⟩⟩
    rw [hex_eq 0, hex_eq 1]
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (scheduleFamilyVal_lt_two (r₀ + 1) q)) with h0 | h1
    · simp [-PNP.WitnessBoundedSwitch.leastHitDef_eval, h0, hnotall]
    · simp [-PNP.WitnessBoundedSwitch.leastHitDef_eval, h1, hnotall]
  · have hall : ∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] :=
      fun r hle hr => hex ⟨r, hle, hr⟩
    have hnoex : ∀ b : V,
        ¬∃ r ≤ WordNormalization.length q,
          PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = b :=
      fun _ hx => hx.elim fun r hr => hex ⟨r, hr.1, hr.2.1⟩
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two q)) with h0 | h1
    · exact ⟨fun _ hb => zero_ne_one (h0.symm.trans (hb.elim (fun hx => False.elim (hnoex 1 hx)) And.right)),
        fun _ => Or.inr ⟨hall, h0⟩⟩
    · exact ⟨fun hn => False.elim (hn.elim (hnoex 0) fun hx => zero_ne_one (hx.2.symm.trans h1)),
        fun hnp => False.elim (hnp (Or.inr ⟨hall, h1⟩))⟩

/-- Global alignment at the least witness-bounded hit stage `r₀`: for EVERY element `q : V`
(both `r₀ ≤ length q` and short queries `length q < r₀` via `scheduleFamilyVal_prefix`),
`specifiedSwitchedOracleDef` agrees with `scheduleFamilyVal (r₀ + 1)`. -/
theorem specifiedSwitchedOracle_at_leastHit {r₀ : V}
    (hr₀ : PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r₀]) (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔ scheduleFamilyVal (r₀ + 1) q = 1 := by
  rw [specifiedSwitchedOracleDef_eval]
  rcases le_or_gt r₀ (WordNormalization.length q) with hle | hlt
  · exact ⟨fun h => h.elim (fun hx => hx.elim fun _ hr => PNP.WitnessBoundedSwitch.leastHit_unique hr.2.1 hr₀ ▸ hr.2.2)
        (fun hx => False.elim (hx.1 r₀ hle hr₀)),
      fun hf => Or.inl ⟨r₀, hle, hr₀, hf⟩⟩
  · have hall : ∀ r ≤ WordNormalization.length q, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] :=
      fun r hr_le hr => not_lt_of_ge hr_le (PNP.WitnessBoundedSwitch.leastHit_unique hr hr₀ ▸ hlt)
    have hpref : scheduleFamilyVal (r₀ + 1) q = bstarVal1 q :=
      scheduleFamilyVal_prefix (r₀ + 1) q (le_of_lt (lt_trans hlt (lt_add_one r₀)))
    exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => False.elim (hall r hr.1 hr.2.1))
        fun hx => hpref.trans hx.2,
      fun hf => Or.inr ⟨hall, hpref.symm.trans hf⟩⟩

/-- Global alignment when `Peano` has no contradiction proof in `V`:
`specifiedSwitchedOracleDef` agrees everywhere with `bstarVal1` (`= finiteBstarVal 0`). -/
theorem specifiedSwitchedOracle_without_hit
    (hno : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔ bstarVal1 q = 1 := by
  rw [specifiedSwitchedOracleDef_eval]
  have hall : ∀ r : V, ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb ![r] := fun r hr =>
    hno ((PNP.WitnessBoundedTrigger.exists_hit_iff_proof (V := V)).mp
      ⟨r, ((PNP.WitnessBoundedSwitch.leastHitDef_eval r).mp hr).1⟩)
  exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => False.elim (hall r hr.2.1)) And.right,
    fun hb => Or.inr ⟨fun r _ => hall r, hb⟩⟩

theorem finiteBstarVal_zero_eq_bstarVal1 (q : V) :
    finiteBstarVal (0 : V) q = bstarVal1 q := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  have hnm : ¬TableMem (0 : V) q := by
    rintro ⟨_, i, hi, _⟩
    exact not_lt_of_ge (Arithmetic.zero_le i) (hz ▸ hi)
  unfold finiteBstarVal
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two q)) with h0 | h1
  · simp [hnm, h0]
  · simp [hnm, h1]

theorem reservedTable_zero : ReservedTable (0 : V) := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  exact ⟨sequence_zero, fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) (hz ▸ hi))⟩

end SwitchedOracleModel

/-- Exact standard-model correspondence between `specifiedSwitchedOracle` on `List Bool`
and `specifiedSwitchedOracleDef` on `encodeWordNat`. -/
theorem specifiedSwitchedOracle_correspondence (q : List Bool) :
    specifiedSwitchedOracle q = true ↔
      specifiedSwitchedOracleDef.Evalb (M := Nat) ![encodeWordNat q] := by
  have hlen : WordNormalization.length (V := Nat) (encodeWordNat q) = q.length := by
    simpa [encodeWordNat_eq] using WordNormalization.length_encodeWord (V := Nat) q
  unfold specifiedSwitchedOracle PNP.OracleTrigger.triggeredOracle
  cases hs : PNP.OracleTrigger.firstTrigger PNP.WitnessBoundedTrigger.hit q.length with
  | none =>
    simp only [hs]
    have hnone := (PNP.OracleTrigger.firstTrigger_none_iff PNP.WitnessBoundedTrigger.hit q.length).mp hs
    have hall : ∀ r : Nat,
        @LE.le Nat instLE_foundation r (WordNormalization.length (V := Nat) (encodeWordNat q)) →
        ¬PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb (M := Nat) ![r] := by
      intro r hr_le hr
      have hr_nat : r ≤ q.length := by
        rw [hlen, Arithmetic.le_def] at hr_le
        rcases hr_le with rfl | hlt'
        · exact Nat.le_refl _
        · exact Nat.le_of_lt hlt'
      have hlt : PNP.WitnessBoundedSwitch.leastHit r = true :=
        (PNP.WitnessBoundedSwitch.leastHit_iff r).mpr hr
      have hh : PNP.WitnessBoundedTrigger.hit r = true := by
        unfold PNP.WitnessBoundedSwitch.leastHit at hlt
        exact (Bool.and_eq_true _ _).mp hlt |>.1
      exact Bool.noConfusion ((hnone r hr_nat).symm.trans hh)
    have hnoex : ¬∃ r,
        @LE.le Nat instLE_foundation r (WordNormalization.length (V := Nat) (encodeWordNat q)) ∧
        PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb (M := Nat) ![r] ∧
          scheduleFamilyVal (V := Nat) (r + 1) (encodeWordNat q) = 1 :=
      fun hx => hx.elim fun r hr => hall r hr.1 hr.2.1
    have hrhs : specifiedSwitchedOracleDef.Evalb (M := Nat) ![encodeWordNat q] ↔
        bstarVal1 (V := Nat) (encodeWordNat q) = 1 := by
      rw [specifiedSwitchedOracleDef_eval]
      exact ⟨fun h => h.elim (fun hx => False.elim (hnoex hx)) And.right,
        fun hb => Or.inr ⟨hall, hb⟩⟩
    rw [hrhs, bstarVal1_nat]
    cases hb : PNP.CircuitClosureOracle.bstar q <;> simp [hb]
  | some r₀ =>
    simp only [hs]
    obtain ⟨_, hhit, hmin⟩ :=
      PNP.OracleTrigger.firstTrigger_some_spec PNP.WitnessBoundedTrigger.hit q.length r₀ hs
    have hleast_bool : PNP.WitnessBoundedSwitch.leastHit r₀ = true := by
      unfold PNP.WitnessBoundedSwitch.leastHit
      refine (Bool.and_eq_true _ _).mpr ⟨hhit, ?_⟩
      have hany : (List.range r₀).any PNP.WitnessBoundedTrigger.hit = false :=
        List.any_eq_false.mpr fun s hs' => by rw [hmin s (List.mem_range.mp hs')]; decide
      rw [hany]; rfl
    have hleast : PNP.WitnessBoundedSwitch.leastHitDef.val.Evalb (M := Nat) ![r₀] :=
      (PNP.WitnessBoundedSwitch.leastHit_iff r₀).mp hleast_bool
    rw [specifiedSwitchedOracle_at_leastHit hleast, scheduleFamilyVal_nat]
    cases hb : PNP.OracleFiniteSchedule.family PNP.CircuitClosureOracle.bstar (r₀ + 1) q <;> simp [hb]

/-- Under `[Entailment.Consistent Peano]`, no witness-bounded hit stage fires in `Nat`,
so `specifiedSwitchedOracle` is extensionally equal to `CircuitClosureOracle.bstar`. -/
theorem specifiedSwitchedOracle_eq_bstar_fun [Entailment.Consistent Peano] :
    specifiedSwitchedOracle = PNP.CircuitClosureOracle.bstar := by
  have hc : Peano.Consistent Nat := (standard_consistent Peano).mpr inferInstance
  apply PNP.OracleTrigger.no_trigger_eq_baseline
  intro r
  cases hh : PNP.WitnessBoundedTrigger.hit r with
  | false => rfl
  | true =>
    have hr : PNP.WitnessBoundedTrigger.hitDef.val.Evalb (M := Nat) ![r] :=
      (PNP.WitnessBoundedTrigger.hit_iff r).mp hh
    exact False.elim (hc ((PNP.WitnessBoundedTrigger.exists_hit_iff_proof (V := Nat)).mp ⟨r, hr⟩))

theorem specifiedSwitchedOracle_eq_bstar [Entailment.Consistent Peano] (q : List Bool) :
    specifiedSwitchedOracle q = PNP.CircuitClosureOracle.bstar q :=
  congrFun specifiedSwitchedOracle_eq_bstar_fun q

/-- Specified `(e, c, k)` candidate certificate formula for `satFormula specifiedSwitchedOracleDef`. -/
noncomputable def certSpec : ArithmeticSemisentence 1 :=
  oracleSpecCertOf specifiedSwitchedOracleDef

/-- `Peano` proves `∃ w, certSpec w` by internal case split on `∃ p, Proof Peano p ⌜⊥⌝`:
under `leastHitDef r₀`, stage `r₀ + 1` supplies a reserved finite-table 1-query solver;
without any hit, the empty reserved table `0` supplies a 1-query solver for `bstar`. -/
theorem pa_certSpec_exists : Peano ⊢ ∃¹ certSpec := by
  have aux : ∀ (Cert : ArithmeticSemisentence 1),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ w : M, Cert.Evalb ![w]) →
      Peano ⊢ ∃¹ Cert := by
    intro Cert hex
    apply complete.{0} Peano _; intro M _ _
    simpa [models_iff, Semiformula.Evalb, Matrix.constant_eq_singleton] using hex (M := M)
  refine aux certSpec ?_
  intro M _ _
  by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
  · obtain ⟨r₀, hr₀⟩ := PNP.WitnessBoundedSwitch.exists_leastHit h
    refine ⟨_, oracleSpecCert_of_reserved_table specifiedSwitchedOracleDef
      (scheduleFamily_reserved (r₀ + 1)) fun q _ => specifiedSwitchedOracle_at_leastHit hr₀ q⟩
  · refine ⟨_, oracleSpecCert_of_reserved_table specifiedSwitchedOracleDef
      reservedTable_zero fun q _ => ?_⟩
    rw [specifiedSwitchedOracle_without_hit h, finiteBstarVal_zero_eq_bstarVal1]

/-- Any named candidate numeral `w : Nat` certifying `certSpec/[↑w]` forces every contradiction
proof code in `Peano` to lie at or below `w`. -/
theorem named_certSpec_forces_cutoff (w : Nat) :
    Peano ⊢ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE w) := by
  have aux : ∀ (Cert : ArithmeticSemisentence 1),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
        Cert.Evalb (M := M) ![(ORingStructure.numeral w : M)] →
        (∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)) →
        ∃ p : M, p ≤ (ORingStructure.numeral w : M) ∧ Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)) →
      Peano ⊢ Cert/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
        (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE w) := by
    intro Cert hcut
    apply complete.{0} Peano _; intro M _ _
    simpa [models_iff, PNP.FiniteObstruction.someProof_eval,
      PNP.FiniteObstruction.boundedProofLE_eval, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using fun hw (p : M) hp => hcut (M := M) hw ⟨p, hp⟩
  refine aux certSpec ?_
  intro M _ _ hw hex
  obtain ⟨r₀, hr₀⟩ := PNP.WitnessBoundedSwitch.exists_leastHit hex
  have hnot_lt : ¬ORingStructure.numeral w < r₀ + 1 := fun hlt =>
    oracleSpecCert_defeated_by_schedule specifiedSwitchedOracleDef hlt
      (fun q _ => specifiedSwitchedOracle_at_leastHit hr₀ q) hw
  have hbound : r₀ ≤ ORingStructure.numeral w :=
    le_trans (le_of_lt (lt_add_one r₀)) (not_lt.mp hnot_lt)
  obtain ⟨p₀, hp₀_le, hp₀⟩ :=
    PNP.WitnessBoundedTrigger.hit_implies_proof r₀
      ((PNP.WitnessBoundedSwitch.leastHitDef_eval r₀).mp hr₀).1
  exact ⟨p₀, hp₀_le.trans hbound, hp₀⟩

theorem no_named_certSpec [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ w (named_certSpec_forces_cutoff w)

theorem no_named_certSpec_index [Entailment.Consistent Peano] (e c k : Nat) :
    Peano ⊬ certSpec/[(↑(PNP.CodedClockedFamily.index e c k) : ClosedTerm ℒₒᵣ)] :=
  no_named_certSpec (PNP.CodedClockedFamily.index e c k)

theorem specified_oracle_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ certSpec) ∧
      ∀ w : Nat, Peano ⊬ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_certSpec_exists, no_named_certSpec⟩

/-! ### Constructive `PrenexBounded` Normal Form and `Heyting` Consequences (`#69`) -/

private def negPiOf (Neg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “q. ¬!Neg.val q”

noncomputable def specifiedSwitchedOraclePi : 𝚷ᴬ₁.Semisentence 1 :=
  negPiOf specifiedSwitchedOracleNeg

theorem pa_specifiedSwitchedOracle_delta1 :
    Peano ⊢ ∀¹ ((specifiedSwitchedOracleDef 🡘 specifiedSwitchedOraclePos.val) ⋏
      (specifiedSwitchedOracleDef 🡘 specifiedSwitchedOraclePi.val)) := by
  have aux : ∀ (Pos Neg : 𝚺ᴬ₁.Semisentence 1),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (q : M),
        Neg.val.Evalb ![q] ↔ ¬Pos.val.Evalb ![q]) →
      Peano ⊢ ∀¹ ((Pos.val 🡘 Pos.val) ⋏ (Pos.val 🡘 (negPiOf Neg).val)) := by
    intro Pos Neg hcomp
    apply complete.{0} Peano _; intro M _ _
    suffices ∀ q : M, Pos.val.Evalb ![q] ↔ ¬Neg.val.Evalb ![q] by
      simpa [models_iff, negPiOf, Semiformula.Evalb, Semiformula.eval_substs,
        Matrix.constant_eq_singleton] using this
    intro q
    rw [hcomp q, not_not]
  exact aux specifiedSwitchedOraclePos specifiedSwitchedOracleNeg
    fun q => specifiedSwitchedOracleNeg_eval q

/-- `𝚺ᴬ₁` Boolean-value graph `[0/1]` for any `𝚫ᴬ₁` oracle given by complementary `(Opos, Oneg)`. -/
def delta1ValDef (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. p = p ∧ ((!Opos.val q ∧ b = 1) ∨ (!Oneg.val q ∧ b = 0))”

open scoped Classical in
noncomputable def delta1Val {V : Type*} [ORingStructure V]
    (O : ArithmeticSemisentence 1) (_p q : V) : V :=
  if O.Evalb ![q] then 1 else 0

private theorem delta1ValDef_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hcomp : ∀ q : V, Oneg.val.Evalb ![q] ↔ ¬Opos.val.Evalb ![q])
    (b p q : V) :
    (delta1ValDef Opos Oneg).val.Evalb ![b, p, q] ↔ b = delta1Val (V := V) Opos.val p q := by
  classical
  have h : (delta1ValDef Opos Oneg).val.Evalb ![b, p, q] ↔
      ((Opos.val.Evalb ![q] ∧ b = 1) ∨ (Oneg.val.Evalb ![q] ∧ b = 0)) := by
    simp [delta1ValDef, Semiformula.eval_substs, Matrix.constant_eq_singleton]
  rw [h, hcomp q]
  by_cases hq : Opos.val.Evalb ![q] <;> simp [delta1Val, hq, eq_comm]

theorem delta1Val_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hcomp : ∀ q : V, Oneg.val.Evalb ![q] ↔ ¬Opos.val.Evalb ![q]) :
    𝚺ᴬ₁-Function₂[V] (delta1Val (V := V) Opos.val) via (delta1ValDef Opos Oneg) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact delta1ValDef_eval Opos Oneg hcomp _ _ _

/-- Abstract `𝚷ᴬ₁` presentation of `oracleSpecCertOf` parameterized over clock, evaluator,
and Boolean circuit-SAT graphs so `.mkPi` never unfolds nested `PR.Blueprint` DAGs. -/
def certSpecPiAux (CK : 𝚺ᴬ₁.Semisentence 3) (Ev : 𝚺ᴬ₁.Semisentence 5) (SB : 𝚺ᴬ₁.Semisentence 3) :
    𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x e t z, ¬!programDef.val e w ∨ ¬!CK.val t w x ∨ ¬!Ev.val z 0 e x t ∨
    ((z = 2 ∧ ¬!SB.val 0 0 x) ∨ (z = 1 ∧ ¬!SB.val 1 0 x))”

private theorem certSpecPiAux_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (CK : 𝚺ᴬ₁.Semisentence 3) (Ev : 𝚺ᴬ₁.Semisentence 5) (SB : 𝚺ᴬ₁.Semisentence 3)
    (hCK : 𝚺ᴬ₁-Function₂[V] clock via CK)
    (evFn : V → V → V → V → V)
    (hEv : 𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => evFn (v 0) (v 1) (v 2) (v 3)) Ev)
    (sbFn : V → V → V) (hSB : 𝚺ᴬ₁-Function₂[V] sbFn via SB)
    (hsb2 : ∀ x : V, sbFn 0 x < 2) (w : V) :
    (certSpecPiAux CK Ev SB).val.Evalb ![w] ↔
      ∀ x : V,
        (sbFn 0 x = 1 → evFn 0 (program w) x (clock w x) = 2) ∧
        (sbFn 0 x = 0 → evFn 0 (program w) x (clock w x) = 1) := by
  have hraw : (certSpecPiAux CK Ev SB).val.Evalb ![w] ↔
      ∀ x e t z : V, e ≠ program w ∨ t ≠ clock w x ∨ z ≠ evFn 0 e x t ∨
        ((z = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨ (z = 1 ∧ (1 : V) ≠ sbFn 0 x)) := by
    simp [certSpecPiAux, hCK.iff, hEv.iff, hSB.iff, numeral_eq_natCast,
      Semiformula.eval_substs, Matrix.constant_eq_singleton]
  rw [hraw]
  refine forall_congr' fun x => ?_
  have hdisj : (∀ e t z : V, e ≠ program w ∨ t ≠ clock w x ∨ z ≠ evFn 0 e x t ∨
      ((z = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨ (z = 1 ∧ (1 : V) ≠ sbFn 0 x))) ↔
      ((evFn 0 (program w) x (clock w x) = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨
       (evFn 0 (program w) x (clock w x) = 1 ∧ (1 : V) ≠ sbFn 0 x)) :=
    ⟨fun hall => ((hall _ _ _).resolve_left (not_not.mpr rfl)
        |>.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl),
     fun h e t z => by
      by_cases he : e = program w; swap; · exact Or.inl he
      by_cases ht : t = clock w x; swap; · exact Or.inr (Or.inl ht)
      by_cases hz : z = evFn 0 e x t; swap; · exact Or.inr (Or.inr (Or.inl hz))
      exact Or.inr (Or.inr (Or.inr (by rwa [hz, he, ht])))⟩
  rw [hdisj]
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hsb2 x)) with h | h <;>
    simp [h, zero_ne_one, zero_ne_one.symm]

noncomputable def switchedDelta1ValDef : 𝚺ᴬ₁.Semisentence 3 :=
  delta1ValDef specifiedSwitchedOraclePos specifiedSwitchedOracleNeg

/-- Pure `𝚷ᴬ₁` presentation of `certSpec`. -/
noncomputable def certSpecPi : 𝚷ᴬ₁.Semisentence 1 :=
  certSpecPiAux clockDef (evalOracleDef switchedDelta1ValDef) (satBoolValDef switchedDelta1ValDef)

/-- Constructive `Bounded` witness-collection matrix via `PNP.ConstructivePrenex.collectPi1`. -/
noncomputable def certSpecBoundedMatrix : ArithmeticSemisentence 2 :=
  PNP.ConstructivePrenex.collectPi1 certSpecPi.val

/-- Literal `PrenexBounded` (`∀¹` over `Bounded`) normal form of `certSpec`. -/
noncomputable def certSpecPrenex : ArithmeticSemisentence 1 :=
  ∀¹ certSpecBoundedMatrix

theorem certSpecBoundedMatrix_bounded : PNP.BoundedTranslation.Bounded certSpecBoundedMatrix :=
  PNP.ConstructivePrenex.collectPi1_bounded certSpecPi.pi_prop

theorem certSpecPrenex_supported : PNP.BoundedTranslation.PrenexBounded certSpecPrenex :=
  PNP.ConstructivePrenex.collectPi1_prenexBounded certSpecPi.pi_prop

private theorem pa_equiv_one_of_evalb (A B : ArithmeticSemisentence 1)
    (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (w : M),
      A.Evalb ![w] ↔ B.Evalb ![w]) :
    Peano ⊢ ∀¹ (A 🡘 B) := by
  apply complete.{0} Peano _; intro M _ _
  simpa [models_iff, Semiformula.Evalb, Matrix.constant_eq_singleton] using fun w : M => h w

private theorem pa_equiv_trans_one {A B C : ArithmeticSemisentence 1}
    (h₁ : Peano ⊢ ∀¹ (A 🡘 B)) (h₂ : Peano ⊢ ∀¹ (B 🡘 C)) :
    Peano ⊢ ∀¹ (A 🡘 C) := by
  apply complete.{0} Peano _; intro M _ _
  have s₁ := Theory.Proof.sound h₁ (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have s₂ := Theory.Proof.sound h₂ (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at s₁ s₂ ⊢
  intro w
  exact (s₁ w).trans (s₂ w)

private theorem pa_existential_congr_one {A B : ArithmeticSemisentence 1}
    (h : Peano ⊢ ∀¹ (A 🡘 B)) : Peano ⊢ (∃¹ A) 🡘 ∃¹ B := by
  apply complete.{0} Peano _; intro M _ _
  have s := Theory.Proof.sound h (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at s ⊢
  exact exists_congr s

private theorem pa_instance_congr_one {A B : ArithmeticSemisentence 1}
    (h : Peano ⊢ ∀¹ (A 🡘 B)) (w : Nat) :
    Peano ⊢ A/[(↑w : ClosedTerm ℒₒᵣ)] 🡘 B/[(↑w : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  have s := Theory.Proof.sound h (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at s
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    s (ORingStructure.numeral w)

theorem pa_certSpec_iff_certSpecPi : Peano ⊢ ∀¹ (certSpec 🡘 certSpecPi.val) := by
  refine pa_equiv_one_of_evalb certSpec certSpecPi.val ?_
  intro M _ _ w
  let hO := delta1Val_defined (V := M) specifiedSwitchedOraclePos specifiedSwitchedOracleNeg
    fun q => specifiedSwitchedOracleNeg_eval q
  rw [certSpec, oracleSpecCertOf_eval, certSpecPi,
    certSpecPiAux_eval clockDef (evalOracleDef switchedDelta1ValDef) (satBoolValDef switchedDelta1ValDef)
      clock_defined
      (evalOracle (delta1Val specifiedSwitchedOracleDef) hO)
      (evalOracle_defined (delta1Val specifiedSwitchedOracleDef) hO)
      (satBoolVal (delta1Val specifiedSwitchedOracleDef) hO)
      (satBoolVal_defined (delta1Val specifiedSwitchedOracleDef) hO)
      (fun x => satBoolVal_lt_two (delta1Val specifiedSwitchedOracleDef) hO 0 x) w]
  refine forall_congr' fun x => ?_
  have hag : ∀ q : M, Word q →
      (specifiedSwitchedOracleDef.Evalb ![q] ↔ delta1Val specifiedSwitchedOracleDef (0 : M) q = 1) := by
    intro q _; classical
    by_cases hq : specifiedSwitchedOracleDef.Evalb ![q] <;> simp [delta1Val, hq]
  have hsat : (satFormula specifiedSwitchedOracleDef).Evalb ![x] ↔
      satBoolVal (delta1Val specifiedSwitchedOracleDef) hO 0 x = 1 :=
    satFormula_iff_satBoolVal (delta1Val specifiedSwitchedOracleDef) hO fun q hq _ => hag q hq
  have hnsat : ¬(satFormula specifiedSwitchedOracleDef).Evalb ![x] ↔
      satBoolVal (delta1Val specifiedSwitchedOracleDef) hO 0 x = 0 := by
    rw [hsat]
    rcases le_one_iff_eq_zero_or_one.mp
      (lt_two_iff_le_one.mp (satBoolVal_lt_two (delta1Val specifiedSwitchedOracleDef) hO 0 x)) with h0 | h1
    · simp [h0]
    · simp [h1]
  obtain ⟨tr, htr⟩ := isOracleTrace_exists specifiedSwitchedOracleDef (program w) x (clock w x)
  have hfin : observeOracle (program w) (znth tr (clock w x)) =
      evalOracle (delta1Val specifiedSwitchedOracleDef) hO 0 (program w) x (clock w x) := by
    dsimp only [evalOracle]
    exact congrArg (observeOracle (program w))
      (isOracleTrace_eq_execOracle (delta1Val specifiedSwitchedOracleDef) hO hag htr (clock w x) (le_refl _))
  have hrt : ∀ b : M,
      (oracleRunTrace specifiedSwitchedOracleDef).Evalb ![b, program w, x, clock w x] ↔
        evalOracle (delta1Val specifiedSwitchedOracleDef) hO 0 (program w) x (clock w x) = b := by
    intro b
    rw [oracleRunTrace_eval]
    exact ⟨fun hx => hx.2.elim fun _ htr' =>
        (hfin.symm.trans (congrArg (observeOracle (program w))
          (isOracleTrace_unique htr htr'.1 (clock w x) (le_refl _)))).trans htr'.2.symm,
      fun hb => ⟨hb ▸ hfin ▸ observeOracle_lt_three _ _, tr, htr, hb.symm.trans hfin.symm⟩⟩
  rw [hnsat, hsat, hrt 2, hrt 1]

theorem pa_certSpecPi_iff_prenex : Peano ⊢ ∀¹ (certSpecPi.val 🡘 certSpecPrenex) :=
  PNP.ConstructivePrenex.collectPi1_provable_one certSpecPi.pi_prop

theorem pa_certSpec_iff_prenex : Peano ⊢ ∀¹ (certSpec 🡘 certSpecPrenex) :=
  pa_equiv_trans_one pa_certSpec_iff_certSpecPi pa_certSpecPi_iff_prenex

theorem pa_certSpecPrenex_exists : Peano ⊢ ∃¹ certSpecPrenex :=
  (Entailment.iff_of_E (pa_existential_congr_one pa_certSpec_iff_prenex)).mp pa_certSpec_exists

theorem no_named_certSpecPrenex [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)] := fun h =>
  no_named_certSpec w ((Entailment.iff_of_E (pa_instance_congr_one pa_certSpec_iff_prenex w)).mpr h)

theorem no_named_certSpecPrenex_index [Entailment.Consistent Peano] (e c k : Nat) :
    Peano ⊬ certSpecPrenex/[(↑(PNP.CodedClockedFamily.index e c k) : ClosedTerm ℒₒᵣ)] :=
  no_named_certSpecPrenex (PNP.CodedClockedFamily.index e c k)

theorem specified_oracle_prenex_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ certSpecPrenex) ∧
      ∀ w : Nat, Peano ⊬ certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_certSpecPrenex_exists, no_named_certSpecPrenex⟩

private theorem negative_consequences_of_switch (A : ArithmeticSemisentence 1)
    (hex : Peano ⊢ ∃¹ A) (hno : ∀ w : Nat, Peano ⊬ A/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ Aᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ Aᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) := by
  have hnn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation A).mp hex
  have hnot : PNP.StandardRoot.Heyting ⊬ ∃¹ Aᴺ := fun h => by
    obtain ⟨w, hw⟩ := (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A).mp h
    exact hno w hw
  exact ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

private theorem faithful_consequences_of_prenex_switch (A : ArithmeticSemisentence 1)
    (hsupp : PNP.BoundedTranslation.PrenexBounded A)
    (hex : Peano ⊢ ∃¹ A) (hno : ∀ w : Nat, Peano ⊬ A/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading A))) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ (PNP.StandardRoot.intuitionisticReading A)) ∧
    (PNP.StandardRoot.Heyting ⊬
      (∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading A)) 🡒
        ∃¹ (PNP.StandardRoot.intuitionisticReading A))) := by
  open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure in
  have hn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation A).mp hex
  have he : PNP.TranslationErasure.H ⊢
      ((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ (PNP.StandardRoot.intuitionisticReading A) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      PNP.LJPropositional.OpenTheory.ofTheory (T := PNP.TranslationErasure.H)
        (PNP.BoundedTranslation.heyting_existential_erasure A hsupp)
  have hn' : PNP.TranslationErasure.H ⊢ ∼∼((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_neg] using
      PNP.LJPropositional.OpenTheory.ofTheory (T := PNP.TranslationErasure.H) hn
  have hnn : PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading A)) := by
    apply PNP.LJPropositional.OpenTheory.toTheory (T := PNP.TranslationErasure.H)
    simpa only [LogicalConnective.HomClass.map_neg] using
      Entailment.mdp (Entailment.CNNNN_of_C (Entailment.C_of_E_mp he)) hn'
  have hnot : PNP.StandardRoot.Heyting ⊬ ∃¹ (PNP.StandardRoot.intuitionisticReading A) := fun h => by
    obtain ⟨w, hw⟩ := (PNP.BoundedTranslation.existential_iff_pa_certificate A hsupp).mp h
    exact hno w hw
  exact ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

/-- Negative-translated `StandardRoot.Heyting` consequences for `certSpec`. -/
theorem certSpec_negative_consequences [Entailment.Consistent Peano] :
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ certSpecᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ certSpecᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ certSpecᴺ) 🡒 ∃¹ certSpecᴺ)) :=
  negative_consequences_of_switch certSpec pa_certSpec_exists no_named_certSpec

/-- Negative-translated `StandardRoot.Heyting` consequences for `certSpecPrenex`. -/
theorem certSpecPrenex_negative_consequences [Entailment.Consistent Peano] :
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ certSpecPrenexᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ certSpecPrenexᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ certSpecPrenexᴺ) 🡒 ∃¹ certSpecPrenexᴺ)) :=
  negative_consequences_of_switch certSpecPrenex pa_certSpecPrenex_exists no_named_certSpecPrenex

theorem certSpecPrenex_heyting_erasure :
    PNP.StandardRoot.Heyting ⊢
      (∃¹ certSpecPrenexᴺ) 🡘 ∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex) :=
  PNP.BoundedTranslation.heyting_existential_erasure certSpecPrenex certSpecPrenex_supported

theorem certSpecPrenex_stability_iff_conditional_certificate :
    (PNP.StandardRoot.Heyting ⊢
      (∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex)) 🡒
        ∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex))) ↔
      ∃ w : Nat, Peano ⊢ ((∃¹ certSpecPrenex) 🡒 certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  PNP.BoundedTranslation.stability_iff_conditional_pa_certificate certSpecPrenex certSpecPrenex_supported

/-- Faithful `PrenexBounded` `StandardRoot.Heyting` consequences for `certSpecPrenex`. -/
theorem certSpecPrenex_faithful_consequences [Entailment.Consistent Peano] :
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex))) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex)) ∧
    (PNP.StandardRoot.Heyting ⊬
      (∼∼(∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex)) 🡒
        ∃¹ (PNP.StandardRoot.intuitionisticReading certSpecPrenex))) :=
  faithful_consequences_of_prenex_switch certSpecPrenex certSpecPrenex_supported
    pa_certSpecPrenex_exists no_named_certSpecPrenex

end SpecifiedClockSwitch

end PNP.ArithmeticOracleSchedule
