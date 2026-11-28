import PNP.CodedClockedFamily
import PNP.ExponentialDomination

/-! A separate first-successful-fast-run family indexed by raw programs.
This closes external all-polynomial-clock defeat for the actual numerical
machine evaluator. It does not assert uniform PA defeat or a new consistency
switch, and it does not strengthen the earlier indexed-clock language. -/
namespace PNP.RawProgramDiagonal
open PNP.BinaryMachine

/-- Only actual successful Boolean outputs within the exponential transition
budget count as channel triggers. Timeout and invalid output stay `none`. -/
def run (e n : Nat) : Option Bool :=
  evalCode e (FiniteDiagonal.encode (e,n)) (2^n)

theorem run_primrec : Primrec₂ run :=
  evalCode_primrec.comp (Primrec.fst.pair
    (Primrec.pair ClockedDiagonal.testWord_primrec
      (ClockedDiagonal.pow_primrec.comp (Primrec.const 2) Primrec.snd)))

def language (p : Nat) (input : Word) : Bool := FiniteDiagonal.language run p input

theorem language_primrec : Primrec₂ language :=
  PrimitiveDiagonal.language_primrec run run_primrec

/-- Increasing a real transition budget preserves any successful answer. -/
theorem evalCode_mono {e : Nat} {input : Word} {s t : Nat} {b : Bool}
    (hst : s≤t) (h : evalCode e input s=some b) : evalCode e input t=some b := by
  obtain ⟨u,hu,c,hc,ho⟩ := (evaluate_spec (decodeProgram e) input s b).mp h
  exact (evaluate_spec (decodeProgram e) input t b).mpr ⟨u,hu.trans hst,c,hc,ho⟩

/-- Successful runs at unrelated budgets have the same Boolean answer. -/
theorem evalCode_output_unique {e : Nat} {input : Word} {s t : Nat} {a b : Bool}
    (ha : evalCode e input s=some a) (hb : evalCode e input t=some b) : a=b := by
  have hsa := evalCode_mono (Nat.le_max_left s t) ha
  have htb := evalCode_mono (Nat.le_max_right s t) hb
  exact Option.some.inj (hsa.symm.trans htb)

/-- The standard polynomial clock includes the existing `length+1` convention. -/
theorem channel_clock_domination (p e c k : Nat) (he : e<p) :
    ∃ n, p≤n ∧ c*((FiniteDiagonal.encode (e,n)).length+1)^k<2^n := by
  let n := ExponentialDomination.witness (c*2^k) k p
  obtain ⟨hn,hdom⟩ := ExponentialDomination.explicit_domination (c*2^k) k p
  refine ⟨n,hn,lt_of_le_of_lt ?_ hdom⟩
  have hlen : (FiniteDiagonal.encode (e,n)).length+1≤2*(n+1) := by
    rw [ExponentialDomination.channel_length]
    omega
  calc
    c*((FiniteDiagonal.encode (e,n)).length+1)^k ≤ c*(2*(n+1))^k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen k)
    _ = (c*2^k)*(n+1)^k := by rw [mul_pow,Nat.mul_assoc]

/-- Every raw program below p is defeated for every coefficient and exponent,
using the actual bounded evaluator, with no runtime-surrogate hypothesis. -/
theorem defeats_program_and_bound (p e c k : Nat) (he : e<p) :
    ¬ ∀ input : Word, evalCode e input (c*(input.length+1)^k)=some (language p input) := by
  intro hcorrect
  obtain ⟨N,hN,hclock⟩ := channel_clock_domination p e c k he
  have hfast : ∃ n, p≤n ∧ (run e n).isSome=true := by
    refine ⟨N,hN,?_⟩
    have hx := evalCode_mono (Nat.le_of_lt hclock) (hcorrect (FiniteDiagonal.encode (e,N)))
    simp only [run,hx,Option.isSome_some]
  obtain ⟨n,b,_,hb,hwrong⟩ := FiniteDiagonal.defeats_fast_channel run p e he hfast
  have hc := hcorrect (FiniteDiagonal.encode (e,n))
  have heq := evalCode_output_unique hb hc
  have hl : language p (FiniteDiagonal.encode (e,n))=FiniteDiagonal.member run p (e,n) := by
    simp [language]
  exact hwrong (hl.symm.trans heq.symm)

/-- The existentially unspecified polynomial clock is excluded externally for
this new raw-program family. This is not a PA nonprovability theorem. -/
theorem defeats_all_clocks (p e : Nat) (he : e<p) :
    ¬ ∃ c k, ∀ input : Word,
      evalCode e input (c*(input.length+1)^k)=some (language p input) := by
  rintro ⟨c,k,h⟩
  exact defeats_program_and_bound p e c k he h

/-- The finite support can have different channel lengths. Selecting the list
is classical; the membership algorithm above is independently primitive recursive. -/
noncomputable def support (p : Nat) : List Word :=
  (FiniteDiagonal.support run p).map FiniteDiagonal.encode

theorem support_spec (p : Nat) (input : Word) :
    language p input=true ↔ input∈support p := FiniteDiagonal.language_support run p input

theorem support_length_le (p : Nat) : (support p).length≤p := by
  simpa [support] using FiniteDiagonal.support_length_le run p

theorem prefix_empty (p : Nat) (input : Word) (h : input.length<p) : language p input=false :=
  FiniteDiagonal.language_prefix_empty run p input h

/-- Existing finite-control compilation supplies a real linear-time numerical
solver for each finite member. No uniform PR choice of these solver codes is claimed. -/
noncomputable def solverCode (p : Nat) : Nat := CodedTableMachine.tableCode (support p)

theorem solver_correct (p : Nat) (input : Word) (fuel : Nat) (hf : input.length+1≤fuel) :
    evalCode (solverCode p) input fuel=some (language p input) := by
  rw [solverCode,CodedTableMachine.tableCode_correct _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using (support_spec p input).symm

theorem solver_outside_prefix (p : Nat) : p≤solverCode p := by
  by_contra h
  apply defeats_program_and_bound p (solverCode p) 1 1 (by omega)
  intro input
  simpa using solver_correct p input (input.length+1) (by rfl)

end PNP.RawProgramDiagonal
