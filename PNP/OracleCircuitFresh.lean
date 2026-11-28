import PNP.OracleCircuit

/-!
# Fresh-Block Stage Instantiation for Encoded Test Circuits (`PNP.OracleCircuitFresh`)

This module instantiates the abstract fresh-block diagonalization adversary from
`PNP.FreshBlock` with the concrete encoded test circuits `encode (testCircuit n)`
from `PNP.OracleCircuit`. Because `testCircuit n` has an explicit quadratic size
bound (`testCircuit_size_bound`), the polynomial input-size premise of `FreshBlock`
is discharged directly.

Main exports:
- `input`, `freshLength`, and `fuel`: the concrete encoded test instance, fresh
  block length, and polynomial step budget `c * ((input n).length + 1)^k`.
- `stage_defeats`: shows that one finite adversary step defeats any fueled
  operational machine `M : OracleFuel.Machine C Word` attempting to decide
  `Sat B (input n)` within `fuel c k n` steps.
- `protection_preserves_sat`: shows that any later oracle modification agreeing
  up to `FreshBlock.protection L n asked` preserves `Sat` on `input n`.
- `input_primrec`, `freshLength_primrec`, `fuel_primrec`: primitive-recursiveness
  of the stage parameters.

**Scope boundary:** The operational machine `M` and its input initializer
`initInput` remain abstract parameters here; no concrete machine coding or
enumeration of oracle Turing machines is fixed in this module.
-/
namespace PNP.OracleCircuitFresh
open PNP.OracleCircuit
set_option maxHeartbeats 1200000

/-- The concrete encoded `testCircuit n` word used as the diagonalizing SAT
instance at fresh-block parameter `n`. -/
def input (n : Nat) : Word := encode (testCircuit n)

/-- Fresh block length chosen via `FreshBlock.freshLength` for the quadratic
size bound `(16, 2)` of `testCircuit`, polynomial clock `(c, k)`, input guard
`p`, and previously frozen query-length bound `L`. -/
def freshLength (c k p L : Nat) : Nat := FreshBlock.freshLength 16 2 c k p L

/-- Concrete polynomial step budget `c * ((input n).length + 1)^k` supplied on
the encoded test circuit `input n`. -/
def fuel (c k n : Nat) : Nat := c * ((input n).length + 1)^k

/-- Specification of `freshLength c k p L`: it is at least the guard `p`,
strictly exceeds the frozen-query bound `L`, and satisfies
`fuel c k n < 2^n`, leaving at least one unqueried candidate string in the
block of length `n`. -/
theorem freshLength_spec (c k p L : Nat) :
    p ≤ freshLength c k p L ∧ L < freshLength c k p L ∧
      fuel c k (freshLength c k p L) < 2^freshLength c k p L :=
  FreshBlock.freshLength_spec (fun n => (input n).length) 16 2 c k p L
    testCircuit_size_bound

/-- The encoded test circuit at `freshLength c k p L` has bit-length at least
the requested input guard `p`. -/
theorem guarded_input (c k p L : Nat) : p ≤ (input (freshLength c k p L)).length := by
  have hp := (freshLength_spec c k p L).1
  dsimp only [input]
  rw [testCircuit_length]
  nlinarith

/-- Single-stage defeat theorem on `input (freshLength c k p L)`: given a
clocked oracle state whose frozen queries have length at most `L` and whose
block `{true :: z | |z| = n}` is initially false, advancing the adversary yields
an oracle `B` such that a fresh unqueried candidate exists and `M` fails to
certify `Sat B (input n)` within `fuel c k n` steps. -/
theorem stage_defeats {C : Type} (M : OracleFuel.Machine C Word)
    (initInput : Word → C) (c k p L : Nat) (s : ClockedOracle.State (α := Word))
    (hold : ∀ q ∈ s.frozen, q.length ≤ L)
    (hempty : ∀ z : Word, z.length = freshLength c k p L →
      s.oracle (true :: z) = false) :
    let n := freshLength c k p L
    let t := fuel c k n
    let r := OracleFuel.stage M t (initInput (input n)) (FreshBlock.candidates n t)
    let B := (ClockedOracle.advance s r).oracle
    p ≤ n ∧
      (∃ q, FreshBlock.choose n t (OracleFuel.transcript M s.oracle t (initInput (input n))) = some q) ∧
      ¬∃ b : Bool, OracleFuel.evalOracle M B (initInput (input n)) t = some b ∧
        (b = true ↔ Sat B (input n)) := by
  dsimp only
  obtain ⟨hp, hchoose, hdefeat⟩ := FreshBlock.explicit_stage_defeats M
    (fun n => initInput (input n)) (fun n => (input n).length) 16 2 c k p L s
      testCircuit_size_bound hold hempty
  refine ⟨hp, hchoose, ?_⟩
  rintro ⟨b, hb, hs⟩
  exact hdefeat ⟨b, hb, hs.trans (testCircuit_sat _ _)⟩

/-- Any two oracles `A` and `B` that agree on all words of length at most
`FreshBlock.protection L n asked` assign the same satisfiability truth value to
`input n`. -/
theorem protection_preserves_sat (A B : Word → Bool) (L n : Nat) (asked : List Word)
    (hag : ∀ q, q.length ≤ FreshBlock.protection L n asked → B q = A q) :
    Sat B (input n) ↔ Sat A (input n) := by
  rw [input, testCircuit_sat, testCircuit_sat]
  exact FreshBlock.protection_preserves_block A B L n asked hag

/-- Encoding `testCircuit n` as `input n` is primitive recursive in `n`. -/
theorem input_primrec : Primrec input := testCircuit_primrec

/-- The fresh-block length selector `freshLength` is jointly primitive recursive
in its four parameters `((c, k), (p, L))`. -/
theorem freshLength_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => freshLength a.1.1 a.1.2 a.2.1 a.2.2) := by
  have h : Primrec (fun a : (Nat × Nat) × (Nat × Nat) => (((16 : Nat),(2 : Nat)),a.1,a.2)) :=
    (Primrec.const ((16 : Nat),(2 : Nat))).pair (Primrec.fst.pair Primrec.snd)
  apply (FreshBlock.freshLength_primrec.comp h).of_eq
  intro a
  rfl

/-- The polynomial step budget `fuel c k n` is jointly primitive recursive in
`(c, k, n)`. -/
theorem fuel_primrec : Primrec (fun a : Nat × Nat × Nat => fuel a.1 a.2.1 a.2.2) :=
  Primrec.nat_mul.comp Primrec.fst
    (ClockedDiagonal.pow_primrec.comp
      (Primrec.succ.comp (Primrec.list_length.comp
        (input_primrec.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd))

end PNP.OracleCircuitFresh
