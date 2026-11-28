import PNP.ArithmeticSquareRows

/-! Standard-model boundary for the internally represented square compiler. -/
namespace PNP.ArithmeticSquareRows
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine

@[simp] theorem sink_nat (p : Nat) : sink p = PNP.SquareCompiler.sink p := rfl
@[simp] theorem count_nat (p : Nat) : count p = PNP.SquareCompiler.count p := rfl
@[simp] theorem zeroState_nat (p i j : Nat) : zeroState p i j = PNP.SquareCompiler.zeroState p i j := rfl

theorem advance_nat (p q : Nat) (b : Bool) (hq : q<count p) :
    advance p q (if b then 1 else 0) = PNP.SquareCompiler.advance p q b := by
  rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
  · rw [advance_prefix p q _ hp, PNP.SquareCompiler.advance_prefix p q hp b]
    cases b <;> simp
  · have hj' : Nat.le j p := Nat.le_of_lt_succ (lt_succ_iff_le.mpr hj)
    rw [advance_zero p i j _ hi hj]
    simp only [zeroState_nat, PNP.SquareCompiler.advance_zero p i j hi hj' b]
    cases b <;> simp
  · rw [advance_sink]
    simp

theorem output_nat (p q : Nat) (v : List Bool) (hv : v.length=p) (hq : q<count p) :
    output p (encodeWord v) q = if PNP.SquareCompiler.output p v q then 1 else 0 := by
  rcases state_cases p q hq with hp | ⟨i,hi,j,hj,rfl⟩ | rfl
  · rw [output_prefix p (encodeWord v) q hp, PNP.SquareCompiler.output_prefix p q hp v]
    rfl
  · have hiv : i<v.length := by omega
    have hn := PNP.ArithmeticInput.znth_encodeWord v i hiv
    rw [output_zero p (encodeWord v) i j hi hj]
    have hj' : Nat.le j p := Nat.le_of_lt_succ (lt_succ_iff_le.mpr hj)
    simp only [zeroState_nat, PNP.SquareCompiler.output_zero p i j hi hj' v]
    by_cases he : j=p <;> cases hb : v[i] <;>
      simp [he, PNP.SquareCompiler.bit, List.getElem?_eq_getElem hiv, hn, hb]
  · rw [output_sink]
    simp

theorem activeRow_nat (p q : Nat) (v : List Bool) (hv : v.length=p) (hq : q<count p) :
    activeRow p (encodeWord v) q = Encodable.encode (PNP.SquareCompiler.row p v q) := by
  simp only [activeRow, output_nat p q v hv hq, count_nat, PNP.SquareCompiler.row]
  have hf := advance_nat p q false hq
  have ht := advance_nat p q true hq
  simp only [Bool.false_eq_true, ite_false, ite_true] at hf ht
  rw [hf, ht]
  cases PNP.SquareCompiler.output p v q <;>
    simp [Encodable.encode_prod_val, adjoin_def, nat_pair_eq]

/-- The HFS acceptance-vector boundary agrees with the existing emitted
numerical program. The two acceptance-vector encodings are not identified. -/
theorem compile_nat (p : Nat) (v : List Bool) (hv : v.length=p) :
    compile p (encodeWord v) = PNP.SquareCompiler.compile p v := by
  unfold PNP.SquareCompiler.compile
  apply nth_ext
  · simp
  · intro q hq
    have hq' : q<count p+1 := by simpa using hq
    rw [compile_nth p (encodeWord v) q hq',
      nth_encode_list (PNP.SquareCompiler.program p v) q (by simpa using hq')]
    by_cases h : q<count p
    · simp only [row, h, ite_true]
      rw [activeRow_nat p q v hv h]
      congr 1
      have hh := PNP.SquareCompiler.program_row p v q h
      exact (List.getElem?_eq_some_iff.mp hh).2.symm
    · have he : q=count p := by omega
      subst q
      simp only [row, lt_self_iff_false, ite_false, count_nat]
      have hh := PNP.SquareCompiler.program_halt p v
      rw [(List.getElem?_eq_some_iff.mp hh).2]
      simp [haltRow, PNP.CodedTableMachine.haltRow, Encodable.encode_prod_val, adjoin_def, nat_pair_eq, Nat.pair]

/-- Exact correspondence requested at the encoded-Boolean-vector interface. -/
theorem compileVectorCode_nat (p : Nat) (v : List Bool) (hv : v.length=p) :
    compile p (encodeWord v) = PNP.SquareCompiler.compileVectorCode p (Encodable.encode v) := by
  rw [PNP.SquareCompiler.compileVectorCode_encode]
  exact compile_nat p v hv

end PNP.ArithmeticSquareRows
