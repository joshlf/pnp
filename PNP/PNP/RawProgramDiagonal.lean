import PNP.CodedClockedFamily
import PNP.ExponentialDomination

/-!
# Raw-Program Diagonal Family Against All Polynomial Clocks (`PNP.RawProgramDiagonal`)

This module instantiates `PNP.FiniteDiagonal` directly on raw single-tape
machine codes `e : Nat` using the exponential budget `2^n` on channel word
`FiniteDiagonal.encode (e, n)`.

Because `2^n` eventually dominates every polynomial clock
`c * (|encode (e, n)| + 1)^k` (`channel_clock_domination`), the resulting
uniformly primitive-recursive family `language p` (`language_primrec`) has at
most `p` accepted strings (`support_length_le`), is empty below length `p`
(`prefix_empty`), and defeats every raw program `e < p` across *all* polynomial
clocks simultaneously (`defeats_program_and_bound`, `defeats_all_clocks`).
Each finite member `language p` still admits a linear-time finite-table solver
`solverCode p` (`solver_correct`), which must therefore satisfy `p ≤ solverCode p`
(`solver_outside_prefix`).

**Scope boundary:** All results here are external metatheoretic theorems over
`Nat` and `Word`. This module does not assert a uniform PA-internal defeat
theorem, a consistency switch, or a primitive-recursive choice of `solverCode`.
-/
namespace PNP.RawProgramDiagonal
open PNP.BinaryMachine

/-- Exponentially budgeted channel evaluator: runs program code `e` on
`FiniteDiagonal.encode (e, n)` for `2^n` transitions. Timeouts and invalid
outputs remain `none`. -/
def run (e n : Nat) : Option Bool :=
  evalCode e (FiniteDiagonal.encode (e,n)) (2^n)

/-- The channel evaluator `run e n` is binary primitive recursive. -/
theorem run_primrec : Primrec₂ run :=
  evalCode_primrec.comp (Primrec.fst.pair
    (Primrec.pair ClockedDiagonal.testWord_primrec
      (ClockedDiagonal.pow_primrec.comp (Primrec.const 2) Primrec.snd)))

/-- The `p`-th raw-program diagonal language on binary words, built from
`FiniteDiagonal.language run`. -/
def language (p : Nat) (input : Word) : Bool := FiniteDiagonal.language run p input

/-- `language p input` is jointly primitive recursive in `(p, input)`. -/
theorem language_primrec : Primrec₂ language :=
  PrimitiveDiagonal.language_primrec run run_primrec

/-- Monotonicity of `evalCode`: if `e` halts with `some b` within `s` steps,
it halts with the same `some b` under any larger step budget `t ≥ s`. -/
theorem evalCode_mono {e : Nat} {input : Word} {s t : Nat} {b : Bool}
    (hst : s≤t) (h : evalCode e input s=some b) : evalCode e input t=some b := by
  obtain ⟨u,hu,c,hc,ho⟩ := (evaluate_spec (decodeProgram e) input s b).mp h
  exact (evaluate_spec (decodeProgram e) input t b).mpr ⟨u,hu.trans hst,c,hc,ho⟩

/-- Determinism across step budgets: any two halting runs of `e` on the same
`input` return the same Boolean output. -/
theorem evalCode_output_unique {e : Nat} {input : Word} {s t : Nat} {a b : Bool}
    (ha : evalCode e input s=some a) (hb : evalCode e input t=some b) : a=b := by
  have hsa := evalCode_mono (Nat.le_max_left s t) ha
  have htb := evalCode_mono (Nat.le_max_right s t) hb
  exact Option.some.inj (hsa.symm.trans htb)

/-- Exponential domination on channel `e < p`: for any polynomial clock `(c, k)`,
there exists `n ≥ p` such that `c * (|encode (e, n)| + 1)^k < 2^n`. -/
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

/-- External defeat for a fixed polynomial clock `(c, k)`: no program `e < p`
decides `language p` within `c * (|input| + 1)^k` steps on all inputs. -/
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

/-- External defeat across all polynomial clocks simultaneously: no program
`e < p` decides `language p` in any polynomial time bound `c * (|input| + 1)^k`.
This is an external metatheoretic theorem, not a PA unprovability theorem. -/
theorem defeats_all_clocks (p e : Nat) (he : e<p) :
    ¬ ∃ c k, ∀ input : Word,
      evalCode e input (c*(input.length+1)^k)=some (language p input) := by
  rintro ⟨c,k,h⟩
  exact defeats_program_and_bound p e c k he h

/-- Classical finite list of words accepted by `language p`. While selecting
this list is noncomputable, membership `language p` is primitive recursive. -/
noncomputable def support (p : Nat) : List Word :=
  (FiniteDiagonal.support run p).map FiniteDiagonal.encode

/-- `language p input = true` if and only if `input` belongs to `support p`. -/
theorem support_spec (p : Nat) (input : Word) :
    language p input=true ↔ input∈support p := FiniteDiagonal.language_support run p input

/-- The finite support of `language p` contains at most `p` words. -/
theorem support_length_le (p : Nat) : (support p).length≤p := by
  simpa [support] using FiniteDiagonal.support_length_le run p

/-- Every word of length strictly less than `p` is rejected by `language p`. -/
theorem prefix_empty (p : Nat) (input : Word) (h : input.length<p) : language p input=false :=
  FiniteDiagonal.language_prefix_empty run p input h

/-- Linear-time finite-table machine code deciding `language p` via
`CodedTableMachine.tableCode (support p)`. No uniform primitive-recursive
choice of `solverCode` is claimed. -/
noncomputable def solverCode (p : Nat) : Nat := CodedTableMachine.tableCode (support p)

/-- `solverCode p` decides `language p` on every `input` whenever
`fuel ≥ input.length + 1`. -/
theorem solver_correct (p : Nat) (input : Word) (fuel : Nat) (hf : input.length+1≤fuel) :
    evalCode (solverCode p) input fuel=some (language p input) := by
  rw [solverCode,CodedTableMachine.tableCode_correct _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using (support_spec p input).symm

/-- Because `solverCode p` decides `language p` in linear time `|input| + 1`,
`defeats_program_and_bound` forces `p ≤ solverCode p`. -/
theorem solver_outside_prefix (p : Nat) : p≤solverCode p := by
  by_contra h
  apply defeats_program_and_bound p (solverCode p) 1 1 (by omega)
  intro input
  simpa using solver_correct p input (input.length+1) (by rfl)

end PNP.RawProgramDiagonal
