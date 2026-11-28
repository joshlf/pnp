import PNP.OracleCircuit

/-! The concrete test-circuit encoder discharges the polynomial-size premise
of the previous finite-stage adversary. The operational machine and its
initializer remain explicit; no concrete oracle-machine compiler is assumed. -/
namespace PNP.OracleCircuitFresh
open PNP.OracleCircuit
set_option maxHeartbeats 1200000

def input (n : Nat) : Word := encode (testCircuit n)

def freshLength (c k p L : Nat) : Nat := FreshBlock.freshLength 16 2 c k p L

def fuel (c k n : Nat) : Nat := c * ((input n).length + 1)^k

theorem freshLength_spec (c k p L : Nat) :
    p ≤ freshLength c k p L ∧ L < freshLength c k p L ∧
      fuel c k (freshLength c k p L) < 2^freshLength c k p L :=
  FreshBlock.freshLength_spec (fun n => (input n).length) 16 2 c k p L
    testCircuit_size_bound

theorem guarded_input (c k p L : Nat) : p ≤ (input (freshLength c k p L)).length := by
  have hp := (freshLength_spec c k p L).1
  dsimp only [input]
  rw [testCircuit_length]
  nlinarith

/-- On the actual encoded circuit and its actual supplied polynomial clock,
the finite adversary defeats successful SAT certification. No separate input
size hypothesis or transcript-query bound remains. -/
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

/-- The same numerical protection bound preserves the truth of the encoded
SAT test under every later oracle modification below that bound. -/
theorem protection_preserves_sat (A B : Word → Bool) (L n : Nat) (asked : List Word)
    (hag : ∀ q, q.length ≤ FreshBlock.protection L n asked → B q = A q) :
    Sat B (input n) ↔ Sat A (input n) := by
  rw [input, testCircuit_sat, testCircuit_sat]
  exact FreshBlock.protection_preserves_block A B L n asked hag

theorem input_primrec : Primrec input := testCircuit_primrec

theorem freshLength_primrec :
    Primrec (fun a : (Nat × Nat) × (Nat × Nat) => freshLength a.1.1 a.1.2 a.2.1 a.2.2) := by
  have h : Primrec (fun a : (Nat × Nat) × (Nat × Nat) => (((16 : Nat),(2 : Nat)),a.1,a.2)) :=
    (Primrec.const ((16 : Nat),(2 : Nat))).pair (Primrec.fst.pair Primrec.snd)
  apply (FreshBlock.freshLength_primrec.comp h).of_eq
  intro a
  rfl

theorem fuel_primrec : Primrec (fun a : Nat × Nat × Nat => fuel a.1 a.2.1 a.2.2) :=
  Primrec.nat_mul.comp Primrec.fst
    (ClockedDiagonal.pow_primrec.comp
      (Primrec.succ.comp (Primrec.list_length.comp
        (input_primrec.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd))

end PNP.OracleCircuitFresh
