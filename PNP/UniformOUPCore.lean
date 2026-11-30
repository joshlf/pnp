import PNP.UniformOMCollapse
import PNP.ClockedAlternationCore
import PNP.ClockedAlternationHierarchy

/-!
# Uniform Clocked `BinaryMachine` Unambiguous Complexity Classes (`UP`, `OUP`, `SOUP`)

This module extends the uniform clocked `BinaryMachine` oblivious complexity framework of
`PNP.UniformOMCollapse` to unambiguous polynomial-time and input-oblivious unambiguous
complexity classes following Edward A. Hirsch (*A note on input-oblivious unambiguous hierarchies*,
ECCC TR26-352, 2026) and Hirsch–Volkovich–Williams (ECCC TR26-250, 2026):

1. **Section 1 — Uniform Clocked `BinaryMachine` Unambiguous Classes & Oracle Machines:**
   - Concrete clocked oracle machines (`ClockedOracleMachine`, adaptive and non-adaptive) and
     clocked oracle transducers (`ClockedOracleTransducer`).
   - Uniform clocked `BinaryMachine` classes `InBM_P_Clocked`, `InBM_prP`, `InBM_UP`,
     `InBM_prUP`, `InBM_OUP`, `InBM_prOUP`, `InBM_SOUP`, `InBM_Tally`, `InBM_Tally_NP`.
   - Relativized classes under language oracles and loose promise oracles (`InBM_P_Oracle`,
     `InBM_P_Lang`, `InBM_P_Parallel_Oracle`, `InBM_P_Parallel_Lang`, `InBM_NP_Lang`,
     `InBM_prUP_Oracle`, `InBM_UP_Lang`, `InBM_prOUP_Oracle`, `InBM_OUP_Lang`, and single-query
     classes `InBM_prOUP_OneQuery`, `InBM_OUP_OneQuery`, `InBM_prUP_OneQuery`, `InBM_UP_OneQuery`).
   - Input-oblivious unambiguous dot-operators `InBM_DotOExists` and `InBM_DotOForall`.
2. **Section 2 — Reusable `BinaryBlock` Gadgets & Parametric Oracle Simulator:**
   - Exact polynomial-length check (`checkExactPolyLenBlock`), length-regularity predicate
     (`LengthRegular`), all-ones word check (`checkAllTrueBlock`), and the parametric adaptive
     oracle simulation block (`bmOracleSimBlock`).
3. **Section 3 — Fundamental Containment Lattice, Closures & `P/poly` Extraction:**
   - `InBM_P ⊆ InBM_OUP ⊆ InBM_UP ∩ InBM_ONP ⊆ InBM_OM ⊆ InPPoly`, conjunction closure
     `inBM_OUP_and`, length-regular reduction closure `inBM_OUP_lengthRegular_reduces`,
     `InBM_SOUP ↔ InBM_OUP ∧ co-InBM_OUP`, full closure and self-lowness of `InBM_SOUP`, and
     the bundled `oup_containment_lattice`.
4. **Section 4 — Dot-Operator Collapse & Single-Query Promise-to-Language Reductions:**
   - `InBM_DotOExists (InBM_prOUP)` equals `InBM_OUP`, `InBM_DotOExists (co-InBM_OUP)`
     collapses to `InBM_OUP ∪ co-InBM_OUP`, alternating dot-operator hierarchy collapse, and
     the single-query theorems `OUP^{prOUP[1]} = OUP^{OUP[1]}` and `UP^{prUP[1]} = UP^{UP[1]}`.
-/

namespace PNP.UniformOUP

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy

/-- Binary word alias (`List Bool`), matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Uniform Clocked `BinaryMachine` Unambiguous Classes & Oracle Machines -/

section Definitions

/-- Concrete polynomial-time clocked `BinaryMachine` oracle machine making `cQ * (|pkt| + 1)^kQ`
adaptive queries of length at most `cL * (|pkt| + 1)^kL` via `(p_qcont, p_qbit, p_dec)`. -/
structure ClockedOracleMachine where
  -- Program testing whether query bit `j` is emitted.
  p_qcont : BinaryMachine.Program
  -- Program computing the `j`-th bit of the current query.
  p_qbit : BinaryMachine.Program
  -- Final decision program run on `pairPacket pkt ans`.
  p_dec : BinaryMachine.Program
  -- Coefficient of the query-count polynomial.
  cQ : Nat
  -- Degree of the query-count polynomial.
  kQ : Nat
  -- Coefficient of the query-length polynomial.
  cL : Nat
  -- Degree of the query-length polynomial.
  kL : Nat
  -- Clock coefficient for query generation.
  cq : Nat
  -- Clock degree for query generation.
  kq : Nat
  -- Clock coefficient for the final decider.
  cd : Nat
  -- Clock degree for the final decider.
  kd : Nat

/-- Number of adaptive oracle rounds performed by `M` on packet `pkt`. -/
def ClockedOracleMachine.queryCount (M : ClockedOracleMachine) (pkt : Word) : Nat :=
  M.cQ * (pkt.length + 1) ^ M.kQ

/-- Maximum bit-length of each oracle query produced by `M` on packet `pkt`. -/
def ClockedOracleMachine.maxQueryLen (M : ClockedOracleMachine) (pkt : Word) : Nat :=
  M.cL * (pkt.length + 1) ^ M.kL

/-- Evaluates `M` on packet `pkt` with oracle `O`. -/
def ClockedOracleMachine.eval (M : ClockedOracleMachine) (O : Word → Bool) (pkt : Word) :
    Option Bool :=
  bmOracleEval M.p_qcont M.p_qbit M.p_dec M.cq M.kq M.cd M.kd
    (M.queryCount pkt) (M.maxQueryLen pkt) O pkt

/-- List of oracle queries asked by `M` on `pkt` across rounds `0 .. Q - 1` under oracle `O`. -/
def ClockedOracleMachine.queriesOf (M : ClockedOracleMachine) (O : Word → Bool)
    (pkt : Word) : List Word :=
  (List.range (M.queryCount pkt)).map fun r =>
    let ans := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O pkt r
    bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ans

/-- All non-adaptive oracle queries computed by `M` on `pkt` before receiving any oracle
answers (`r`-th query uses `pairPacket pkt (1^r)` and empty transcript `[]`). -/
def ClockedOracleMachine.nonAdaptiveQueries (M : ClockedOracleMachine) (pkt : Word) : List Word :=
  (List.range (M.queryCount pkt)).map fun r =>
    bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt)
      (pairPacket pkt (List.replicate r true)) []

/-- Non-adaptive oracle evaluation of `M` on `pkt` with oracle `O`. -/
def ClockedOracleMachine.evalNonAdaptive (M : ClockedOracleMachine) (O : Word → Bool)
    (pkt : Word) : Option Bool :=
  let ans := (M.nonAdaptiveQueries pkt).map O
  BinaryMachine.evaluate M.p_dec (pairPacket pkt ans) (bmClock M.cd M.kd (pairPacket pkt ans))

/-- Length of `bmOracleAnswers` equals the round count `r`. -/
theorem bmOracleAnswers_length (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (O : Word → Bool) (pkt : Word) :
    ∀ r : Nat, (bmOracleAnswers p_qcont p_qbit cq kq L_q O pkt r).length = r
  | 0 => rfl
  | r + 1 => by
      simp [bmOracleAnswers, bmOracleAnswers_length p_qcont p_qbit cq kq L_q O pkt r]

/-- Length of every query emitted by `bmBuildQuery` is at most `L_q`. -/
theorem bmBuildQuery_length_le (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (pkt ans : Word) :
    (bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans).length ≤ L_q :=
  Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- Agreement of two oracles on all queries up to `M.maxQueryLen pkt` preserves `M.eval`
and `M.queriesOf`. -/
theorem ClockedOracleMachine.eval_eq_of_agree (M : ClockedOracleMachine)
    {O₁ O₂ : Word → Bool} (pkt : Word)
    (hagree : ∀ q : Word, q.length ≤ M.maxQueryLen pkt → O₁ q = O₂ q) :
    M.eval O₁ pkt = M.eval O₂ pkt ∧ M.queriesOf O₁ pkt = M.queriesOf O₂ pkt := by
  have hans : ∀ r : Nat,
      bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O₁ pkt r =
        bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) O₂ pkt r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        simp only [bmOracleAnswers, ih]
        rw [hagree _ (bmBuildQuery_length_le _ _ _ _ _ _ _)]
  constructor
  · simp only [ClockedOracleMachine.eval, bmOracleEval, hans]
  · simp only [ClockedOracleMachine.queriesOf]
    congr 1
    funext r
    simp only [hans]

/-- Clocked `BinaryMachine` deterministic polynomial time (`P`) with uniform `bmClock ct kt`. -/
def InBM_P_Clocked (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (ct kt : Nat),
    ∀ x : Word, BinaryMachine.evaluate p x (bmClock ct kt x) = some (L x)

/-- Uniform clocked `BinaryMachine` promise `P` (`prP`): disjoint promise pair `(O_yes, O_no)`
decided by a single clocked `BinaryMachine.Program` in `bmClock ct kt q` steps. -/
def InBM_prP (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (ct kt : Nat),
    ∀ q : Word,
      (O_yes q = true → BinaryMachine.evaluate p q (bmClock ct kt q) = some true) ∧
      (O_no q = true → BinaryMachine.evaluate p q (bmClock ct kt q) = some false)

/-- Uniform clocked `BinaryMachine` unambiguous polynomial time (`UP`): a single clocked
`BinaryMachine.Program` `p` accepts at most one bounded witness `w` (`|w| ≤ cw * (|x| + 1)^kw`)
on each YES instance and rejects all bounded witnesses on NO instances and non-witnesses. -/
def InBM_UP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ x : Word,
      let B := cw * (x.length + 1) ^ kw
      (L x = true → ∃ w : Word, w.length ≤ B ∧
        BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true ∧
        ∀ w' : Word, w'.length ≤ B → w' ≠ w →
          BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) = some false) ∧
      (L x = false → ∀ w' : Word, w'.length ≤ B →
        BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) = some false)

/-- Uniform clocked `BinaryMachine` promise unambiguous polynomial time (`prUP`). -/
def InBM_prUP (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ q : Word,
      let B := cw * (q.length + 1) ^ kw
      (O_yes q = true → ∃ w : Word, w.length ≤ B ∧
        BinaryMachine.evaluate p (pairPacket q w) (bmClock ct kt (pairPacket q w)) = some true ∧
        ∀ w' : Word, w'.length ≤ B → w' ≠ w →
          BinaryMachine.evaluate p (pairPacket q w') (bmClock ct kt (pairPacket q w')) = some false) ∧
      (O_no q = true → ∀ w' : Word, w'.length ≤ B →
        BinaryMachine.evaluate p (pairPacket q w') (bmClock ct kt (pairPacket q w')) = some false)

/-- Uniform clocked `BinaryMachine` input-oblivious unambiguous polynomial time (`OUP`,
Hirsch `TR26-352` / Hirsch–Volkovich–Williams `TR26-250`): at each input length `n`, a single
slice-wide witness `w_n` (`|w_n| ≤ cw * (n + 1)^kw`) is the unique bounded witness accepted by
`p` on every YES instance of length `n`, while every bounded witness is rejected on NO instances. -/
def InBM_OUP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true →
          BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
              some false) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
            some false)

/-- Uniform clocked `BinaryMachine` promise input-oblivious unambiguous polynomial time
(`prOUP`). -/
def InBM_prOUP (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ m : Nat, ∃ w : Word, w.length ≤ cw * (m + 1) ^ kw ∧
      ∀ q : Word, q.length = m →
        (O_yes q = true →
          BinaryMachine.evaluate p (pairPacket q w) (bmClock ct kt (pairPacket q w)) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw → w' ≠ w →
            BinaryMachine.evaluate p (pairPacket q w') (bmClock ct kt (pairPacket q w')) =
              some false) ∧
        (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw →
          BinaryMachine.evaluate p (pairPacket q w') (bmClock ct kt (pairPacket q w')) =
            some false)

/-- Uniform clocked `BinaryMachine` same-witness oblivious unambiguous polynomial time (`SOUP`,
Hirsch–Volkovich–Williams): both `L` and `!L` have oblivious unambiguous `BinaryMachine`
verifiers sharing the exact same witness `w_n` at each input length `n`. -/
def InBM_SOUP (L : Word → Bool) : Prop :=
  ∃ (p_Y p_Z : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true →
          BinaryMachine.evaluate p_Y (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            BinaryMachine.evaluate p_Y (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
              some false) ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            BinaryMachine.evaluate p_Z (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
              some false)) ∧
        (L x = false →
          BinaryMachine.evaluate p_Z (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            BinaryMachine.evaluate p_Z (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
              some false) ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            BinaryMachine.evaluate p_Y (pairPacket x w') (bmClock ct kt (pairPacket x w')) =
              some false))

/-- Uniform clocked `BinaryMachine` deterministic polynomial time with loose access to promise
oracle `(O_yes, O_no)` (`P^Π`): `M.eval O x = some (L x)` for every consistent `O`. -/
def InBM_P_Oracle (O_yes O_no : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleMachine, ∀ O : Word → Bool, PromiseValid O_yes O_no O →
    ∀ x : Word, M.eval O x = some (L x)

/-- Uniform clocked `BinaryMachine` deterministic polynomial time with language oracle `A`
(`P^A`). -/
def InBM_P_Lang (A L : Word → Bool) : Prop :=
  InBM_P_Oracle A (fun q => !A q) L

/-- Uniform clocked `BinaryMachine` non-adaptive polynomial time with loose promise oracle
`(O_yes, O_no)` (`P_∥^Π`). -/
def InBM_P_Parallel_Oracle (O_yes O_no : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleMachine, ∀ O : Word → Bool, PromiseValid O_yes O_no O →
    ∀ x : Word, M.evalNonAdaptive O x = some (L x)

/-- Uniform clocked `BinaryMachine` non-adaptive polynomial time with language oracle `A`
(`P_∥^A`). -/
def InBM_P_Parallel_Lang (A L : Word → Bool) : Prop :=
  InBM_P_Parallel_Oracle A (fun q => !A q) L

/-- Uniform clocked `BinaryMachine` nondeterministic polynomial time with language oracle `A`
(`NP^A`). -/
def InBM_NP_Lang (A L : Word → Bool) : Prop :=
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        M.eval A (pairPacket x w) = some true

/-- Uniform clocked `BinaryMachine` relativized promise `UP` (`prUP^Π`) under loose access:
for every `x` in the promise set, the unique accepted witness `w` is independent of the
consistent language `O` realizing `(O_yes, O_no)`. -/
def InBM_prUP_Oracle (O_yes O_no G_yes G_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) ∧
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    ∀ x : Word,
      let B := cw * (x.length + 1) ^ kw
      (G_yes x = true → ∃ w : Word, w.length ≤ B ∧
        ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ B → w' ≠ w →
            M.eval O (pairPacket x w') = some false) ∧
      (G_no x = true → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        ∀ w' : Word, w'.length ≤ B → M.eval O (pairPacket x w') = some false)

/-- Uniform clocked `BinaryMachine` relativized `UP^A`. -/
def InBM_UP_Lang (A L : Word → Bool) : Prop :=
  InBM_prUP_Oracle A (fun q => !A q) L (fun x => !L x)

/-- Uniform clocked `BinaryMachine` relativized promise `OUP` (`prOUP^Π`, Hirsch `TR26-352`
Definition 2.1) under loose access: for each length `n`, a single oblivious witness `w_n` works
uniformly across all `x ∈ G_yes ∩ {0,1}^n` and all oracle realizations `O` consistent with
`(O_yes, O_no)`. -/
def InBM_prOUP_Oracle (O_yes O_no G_yes G_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) ∧
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        (G_yes x = true →
          M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M.eval O (pairPacket x w') = some false) ∧
        (G_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          M.eval O (pairPacket x w') = some false)

/-- Uniform clocked `BinaryMachine` relativized `OUP^A`. -/
def InBM_OUP_Lang (A L : Word → Bool) : Prop :=
  InBM_prOUP_Oracle A (fun q => !A q) L (fun x => !L x)

/-- Input-oblivious witness pairing helper: identifies `(x, [])` with `x` when the witness
polynomial coefficient `cw = 0`, and uses `pairPacket x w` when `cw ≥ 1` (Hirsch `TR26-352`
Definition 2.3). -/
def dotWitnessPacket (cw : Nat) (x w : Word) : Word :=
  if cw = 0 then x else pairPacket x w

/-- Input-oblivious unambiguous existential dot-operator `∃_ou · C` (Hirsch `TR26-352`
Definition 2.3) over a class `C` of promise problems: either `cw = 0` (`dotWitnessPacket 0 x [] = x`,
putting `L` directly in `C`), or `w_n` of exact polynomial length `cw * (n + 1)^kw` uniquely puts
`pairPacket x w_n ∈ Π_yes` for `x ∈ L`. -/
def InBM_DotOExists (C : (Word → Bool) → (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ (P_yes P_no : Word → Bool) (cw kw : Nat),
    C P_yes P_no ∧
    ∀ n : Nat, ∃ w : Word, w.length = cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true →
          P_yes (dotWitnessPacket cw x w) = true ∧
          ∀ w' : Word, w'.length = cw * (n + 1) ^ kw → w' ≠ w →
            P_no (dotWitnessPacket cw x w') = true) ∧
        (L x = false → ∀ w' : Word, w'.length = cw * (n + 1) ^ kw →
          P_no (dotWitnessPacket cw x w') = true)

/-- Complement of a promise-problem class: exchanges `P_yes` and `P_no`. -/
def PromiseClassCompl (C : (Word → Bool) → (Word → Bool) → Prop) :
    (Word → Bool) → (Word → Bool) → Prop :=
  fun P_yes P_no => C P_no P_yes

/-- Dual input-oblivious unambiguous universal dot-operator `∀_ou · C := co-(∃_ou · co-C)`. -/
def InBM_DotOForall (C : (Word → Bool) → (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  InBM_DotOExists (PromiseClassCompl C) (fun x => !L x)

/-- Embed a language complexity class `C : (Word → Bool) → Prop` as a promise class of total
languages `(L, !L)`. -/
def LangClassAsPromise (C : (Word → Bool) → Prop) : (Word → Bool) → (Word → Bool) → Prop :=
  fun P_yes P_no => (∀ q : Word, P_no q = !P_yes q) ∧ C P_yes

/-- Length-regularity predicate for word maps: outputs of equal-length inputs have equal length. -/
def LengthRegular (f : Word → Word) : Prop :=
  ∀ x y : Word, x.length = y.length → (f x).length = (f y).length

end Definitions

/-! ## Section 2: Reusable Gadgets, Witness Padding, and `StackBlock` Simulators -/

section Gadgets

/-- Equivalence between `InBM_P_Clocked L` (`bmClock ct kt`) and `SATCertificate.InP L`
(`c * (|x| + 1)^k`). -/
theorem inBM_P_Clocked_iff_inP (L : Word → Bool) :
    InBM_P_Clocked L ↔ SATCertificate.InP L := by
  constructor
  · rintro ⟨p, ct, kt, hp⟩
    refine ⟨p, ct * 2 ^ kt, kt, fun x => ?_⟩
    have hclock : bmClock ct kt x ≤ ct * 2 ^ kt * (x.length + 1) ^ kt := by
      have hbase : x.length + 2 ≤ 2 * (x.length + 1) := by omega
      have hpow : (x.length + 2) ^ kt ≤ (2 * (x.length + 1)) ^ kt :=
        Nat.pow_le_pow_left hbase kt
      rw [Nat.mul_pow] at hpow
      calc bmClock ct kt x
        _ = ct * (x.length + 2) ^ kt := rfl
        _ ≤ ct * (2 ^ kt * (x.length + 1) ^ kt) := Nat.mul_le_mul_left ct hpow
        _ = ct * 2 ^ kt * (x.length + 1) ^ kt := by ring
    have hev := hp x
    rw [← bmEvaluate_eq_evaluate] at hev ⊢
    exact bmEvaluate_mono_fuel hclock hev
  · rintro ⟨p, c, k, hp⟩
    refine ⟨p, c, k, fun x => ?_⟩
    have hclock : c * (x.length + 1) ^ k ≤ bmClock c k x := by
      have hpow : (x.length + 1) ^ k ≤ (x.length + 2) ^ k :=
        Nat.pow_le_pow_left (by omega) k
      exact Nat.mul_le_mul_left c hpow
    have hev := hp x
    rw [← bmEvaluate_eq_evaluate] at hev ⊢
    exact bmEvaluate_mono_fuel hclock hev

/-- Exact length of `pairPacket a b`. -/
@[simp] theorem pairPacket_length (a b : Word) :
    (pairPacket a b).length = 2 * a.length + b.length + 1 := by
  show (pairProof a b).length = 2 * a.length + b.length + 1
  simp only [pairProof, SATCertificate.unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem mkFin_ne' {k i j : Nat} {hi : i < k} {hj : j < k} (h : i ≠ j) :
    (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq)

/-- Destructively moves `st src` into empty `st dst` while preserving bit order (`scr = []`). -/
def sbMoveWord (k : Nat) (src dst scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbRevInto k src scr) (sbRevInto k scr dst)

/-- `SB` specification for `sbMoveWord`. -/
theorem sb_moveWord {k : Nat} {src dst scr : Fin k}
    (h12 : src ≠ dst) (h13 : src ≠ scr) (h23 : dst ≠ scr)
    (st : SBState k) (hdst : st dst = []) (hscr : st scr = []) :
    SB (sbMoveWord k src dst scr) st 0 (sbUpd (sbUpd st src []) dst (st src))
      (6 * (st src).length + 4) := by
  have e1 := sb_revInto h13 st
  let s1 := sbUpd (sbUpd st src []) scr ((st src).reverse ++ st scr)
  have e2 := sb_revInto h23.symm s1
  have heq : sbUpd (sbUpd s1 scr []) dst ((s1 scr).reverse ++ s1 dst) =
      sbUpd (sbUpd st src []) dst (st src) := by
    funext i
    by_cases hi2 : i = dst <;> by_cases hi3 : i = scr <;> by_cases hi1 : i = src <;>
      simp [s1, sbUpd, hi1, hi2, hi3, h12, h13, h23, h12.symm, h13.symm, h23.symm, hscr, hdst]
  have hcomb := sb_seq1 e1 e2
  rw [heq] at hcomb
  have hlen : (s1 scr).length = (st src).length := by simp [s1, hscr]
  rw [hlen] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Cleans `rA` and `rB`, exiting `0` iff `|st rA| ≤ |st rB|` and `1` otherwise (`rScr = []`). -/
def sbUnaryLeClean (k : Nat) (rA rB rScr : Fin k) : StackBlock k 2 :=
  let step : StackBlock k 2 :=
    sbIfPop rA (sbRet 0)
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  sbSeq1 (.loop step)
    (sbSeq1 (sbClear k rA)
      (sbSeq1 (sbClear k rB)
        (sbIfPop rScr (sbRet 0) (sbRet 1) (sbRet 1))))

/-- `SB` specification for `sbUnaryLeClean`. -/
theorem sb_unaryLeClean {k : Nat} {rA rB rScr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rScr) (h23 : rB ≠ rScr)
    (st : SBState k) (hscr : st rScr = []) :
    SB (sbUnaryLeClean k rA rB rScr) st
      (if (st rA).length ≤ (st rB).length then 0 else 1)
      (sbUpd (sbUpd st rA []) rB [])
      (6 * (st rA).length + 4 * (st rB).length + 14) := by
  let step : StackBlock k 2 :=
    sbIfPop rA (sbRet 0)
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  have hloop : ∀ (u v : Word) (s0 : SBState k), s0 rA = u → s0 rB = v → s0 rScr = [] →
      ∃ s1, SB (.loop step) s0 0 s1 (3 * u.length + 3) ∧
        s1 rScr = (if u.length ≤ v.length then [] else [true]) ∧
        (s1 rA).length ≤ u.length ∧ (s1 rB).length ≤ v.length ∧
        ∀ r, r ≠ rA → r ≠ rB → r ≠ rScr → s1 r = s0 r := by
    intro u
    induction u with
    | nil =>
        intro v s0 hu hv hs
        refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret 0 s0))) (by omega), ?_⟩
        simp [hu, hv, hs]
    | cons a us ih =>
        intro v s0 hu hv hs
        cases v with
        | nil =>
            let s1 := sbUpd (sbUpd s0 rA us) rScr [true]
            have hp : SB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbUpd s0 rA us) 0 s1 2 := by
              have hp0 := sb_push rScr true (sbUpd s0 rA us)
              have hs_eq : sbUpd (sbUpd s0 rA us) rScr (true :: sbUpd s0 rA us rScr) = s1 := by
                simp [s1, hs, h13.symm]
              rw [hs_eq] at hp0
              exact sb_seq1 hp0 (sb_ret (0 : Fin 2) s1)
            have hbi : SB (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbRet 1) (sbRet 1))
                (sbUpd s0 rA us) 0 s1 3 := by
              exact sb_ifPop_empty (by simp [hv, h12.symm]) hp
            have hstep : SB step s0 0 s1 4 := by
              cases a
              · exact sb_ifPop_false hu hbi
              · exact sb_ifPop_true hu hbi
            refine ⟨s1, sb_weaken (sb_loop_exit hstep) (by simp; omega), ?_⟩
            refine ⟨by simp [s1], by simp [s1, sbUpd, h13],
              by simp [s1, sbUpd, hv, h12.symm, h23.symm],
              fun r ha hb hc => by simp [s1, sbUpd, ha, hc]⟩
        | cons b vs =>
            let s1 := sbUpd (sbUpd s0 rA us) rB vs
            have hstep : SB step s0 1 s1 3 := by
              have hbi : SB (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbRet 1) (sbRet 1))
                  (sbUpd s0 rA us) 1 s1 2 := by
                cases b
                · exact sb_ifPop_false (by simp [hv, h12.symm]) (sb_ret 1 _)
                · exact sb_ifPop_true (by simp [hv, h12.symm]) (sb_ret 1 _)
              cases a
              · exact sb_ifPop_false hu hbi
              · exact sb_ifPop_true hu hbi
            obtain ⟨s2, hl2, hs2, ha2, hb2, hpres⟩ :=
              ih vs s1 (by simp [s1, h12.symm]) (by simp [s1]) (by simp [s1, hs, h13.symm, h23.symm])
            refine ⟨s2, sb_weaken (sb_loop_step hstep hl2) (by simp; omega), ?_⟩
            refine ⟨?_, ?_, ?_, fun r ha hb hc => ?_⟩
            · simpa using hs2
            · simp at ha2 ⊢; omega
            · simp at hb2 ⊢; omega
            · rw [hpres r ha hb hc]; simp [s1, sbUpd, ha, hb]
  obtain ⟨s1, hl1, hs1, ha1, hb1, hpres⟩ := hloop (st rA) (st rB) st rfl rfl hscr
  have ecA := sb_clear rA s1
  let s2 := sbUpd s1 rA []
  have ecB := sb_clear rB s2
  let s3 := sbUpd s2 rB []
  have hs3scr : s3 rScr = if (st rA).length ≤ (st rB).length then [] else [true] := by
    simp [s3, s2, hs1, h13.symm, h23.symm]
  have hs3_final : sbUpd s3 rScr [] = sbUpd (sbUpd st rA []) rB [] := by
    funext r
    by_cases ha : r = rA <;> by_cases hb : r = rB <;> by_cases hc : r = rScr
    · exact absurd (ha.symm.trans hb) h12
    · exact absurd (ha.symm.trans hb) h12
    · exact absurd (ha.symm.trans hc) h13
    · subst ha; simp [s3, s2, sbUpd, h12]
    · exact absurd (hb.symm.trans hc) h23
    · subst hb; simp [s3, s2, sbUpd]
    · subst hc; simp [s3, sbUpd, h13.symm, h23.symm, hscr]
    · dsimp [s3, s2]
      rw [sbUpd_ne _ hc, sbUpd_ne _ hb, sbUpd_ne _ ha, hpres r ha hb hc,
        sbUpd_ne _ hb, sbUpd_ne _ ha]
  have ecScr : SB (sbIfPop rScr (sbRet (0 : Fin 2)) (sbRet 1) (sbRet 1)) s3
      (if (st rA).length ≤ (st rB).length then 0 else 1) (sbUpd (sbUpd st rA []) rB []) 2 := by
    by_cases hle : (st rA).length ≤ (st rB).length
    · simp only [hle, ↓reduceIte] at hs3scr ⊢
      have hs3_eq : s3 = sbUpd (sbUpd st rA []) rB [] := by
        rw [← hs3_final, ← hs3scr, sbUpd_eq_self]
      rw [hs3_eq]
      exact sb_ifPop_empty (by rw [← hs3_eq]; exact hs3scr) (sb_ret (0 : Fin 2) _)
    · simp only [hle, ↓reduceIte] at hs3scr ⊢
      simpa [hs3_final] using sb_ifPop_true hs3scr (sb_ret (1 : Fin 2) _)
  have hs2B : (s2 rB).length ≤ (st rB).length := by simpa [s2, sbUpd, h12.symm] using hb1
  have htot := sb_seq1 hl1 (sb_seq1 ecA (sb_seq1 ecB ecScr))
  exact sb_weaken htot (by omega)

/-- Computes `List.replicate (c * ((st rX).length + baseAdd)^d) true` into empty `rOut`
(assuming `1 ≤ baseAdd` and empty scratch registers `rBase, rPow, rScr1, rScr2`), restoring all
scratch registers and `rX`. -/
def sbPolyP (k c d baseAdd : Nat) (rX rOut rBase rPow rScr1 rScr2 : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbPushLenOnes k rX rBase rScr1)
    (sbSeq1 (sbPushWord k rBase (List.replicate baseAdd true))
      (sbSeq1 (sbUnaryPowConst k d rBase rPow rScr1 rScr2)
        (sbSeq1 (sbUnaryScaleConst k c rPow rOut rScr1)
          (sbSeq1 (sbClear k rBase) (sbClear k rPow)))))

/-- Polynomial upper bound helper for `sbPolyP`. -/
theorem sb_polyP {k : Nat} (c d baseAdd : Nat) (hb : 1 ≤ baseAdd)
    {rX rOut rBase rPow rScr1 rScr2 : Fin k}
    (h12 : rX ≠ rOut) (h13 : rX ≠ rBase) (_h14 : rX ≠ rPow) (h15 : rX ≠ rScr1) (_h16 : rX ≠ rScr2)
    (h23 : rOut ≠ rBase) (h24 : rOut ≠ rPow) (h25 : rOut ≠ rScr1) (h26 : rOut ≠ rScr2)
    (h34 : rBase ≠ rPow) (h35 : rBase ≠ rScr1) (h36 : rBase ≠ rScr2)
    (h45 : rPow ≠ rScr1) (h46 : rPow ≠ rScr2) (h56 : rScr1 ≠ rScr2)
    (st : SBState k)
    (ho : st rOut = []) (hba : st rBase = []) (hpw : st rPow = [])
    (hs1 : st rScr1 = []) (hs2 : st rScr2 = []) :
    let m := (st rX).length + baseAdd
    SB (sbPolyP k c d baseAdd rX rOut rBase rPow rScr1 rScr2) st 0
      (sbUpd st rOut (List.replicate (c * m ^ d) true))
      ((d + 1) * (m ^ d * (7 * m + 14) + 5) + c * (7 * m ^ d + 7) + 9 * m + 2 * m ^ d + 20) := by
  intro m
  have e1 := sb_pushLenOnes h13 h15 h35 st hs1
  let s1 := sbUpd st rBase (List.replicate (st rX).length true ++ st rBase)
  have e2 := sb_pushWord rBase (List.replicate baseAdd true) s1
  let s2 := sbUpd s1 rBase (List.replicate baseAdd true ++ s1 rBase)
  have hs2_base : s2 rBase = List.replicate m true := by
    simp only [s2, s1, sbUpd_self, hba, List.append_nil, m]
    rw [← List.replicate_add, Nat.add_comm]
  have hs2_base_len : (s2 rBase).length = m := by rw [hs2_base, List.length_replicate]
  have hm_pos : 1 ≤ (s2 rBase).length := by rw [hs2_base_len]; dsimp [m]; omega
  have e3 := sb_unaryPowConst d h34 h35 h36 h45 h46 h56 s2
    (by simp [s2, s1, hpw, h34.symm])
    (by simp [s2, s1, hs1, h35.symm])
    (by simp [s2, s1, hs2, h36.symm]) hm_pos
  let s3 := sbUpd s2 rPow (List.replicate ((s2 rBase).length ^ d) true)
  have e4 := sb_unaryScaleConst c h24.symm h45 h25 s3 (by simp [s3, s2, s1, hs1, h35.symm, h45.symm])
  let s4 := sbUpd s3 rOut (List.replicate (c * (s3 rPow).length) true ++ s3 rOut)
  have e5 := sb_clear rBase s4
  let s5 := sbUpd s4 rBase []
  have e6 := sb_clear rPow s5
  let s6 := sbUpd s5 rPow []
  have hs6_eq : s6 = sbUpd st rOut (List.replicate (c * m ^ d) true) := by
    funext r
    by_cases h_out : r = rOut
    · subst h_out
      simp [s6, s5, s4, s3, s2, s1, sbUpd, ho, hba, h23, h24, m, Nat.add_comm]
    · by_cases h_base : r = rBase
      · subst h_base; simp [s6, s5, s4, s3, s2, s1, sbUpd, hba, h23.symm, h34.symm]
      · by_cases h_pow : r = rPow
        · subst h_pow; simp [s6, s5, s4, s3, s2, s1, sbUpd, h24.symm, hpw]
        · simp [s6, s5, s4, s3, s2, s1, sbUpd, h_out, h_base, h_pow]
  have hs3_pow_len : (s3 rPow).length = m ^ d := by simp [s3, hs2_base_len]
  have hs4_base_len : (s4 rBase).length = m := by
    simp [s4, s3, h23, h34, hs2_base_len]
  have hs5_pow_len : (s5 rPow).length = m ^ d := by
    simp [s5, s4, s3, h24, h34.symm, hs2_base_len]
  have hcomb := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 e6))))
  change SB _ st 0 s6 _ at hcomb
  rw [hs6_eq] at hcomb
  have hbd : (7 * (st rX).length + 7) + ((List.replicate baseAdd true).length + 1 +
      ((d + 1) * ((s2 rBase).length ^ d * (7 * (s2 rBase).length + 14) + 5) +
        (c * (7 * (s3 rPow).length + 7) + 1 +
          ((2 * (s4 rBase).length + 2) + (2 * (s5 rPow).length + 2))))) ≤
      (d + 1) * (m ^ d * (7 * m + 14) + 5) + c * (7 * m ^ d + 7) + 9 * m + 2 * m ^ d + 20 := by
    rw [hs2_base_len, hs3_pow_len, hs4_base_len, hs5_pow_len, List.length_replicate]
    have hx : (st rX).length ≤ m := by dsimp [m]; omega
    omega
  exact sb_weaken hcomb hbd

/-- Cleans registers `0..6` after `sbSimBM` while preserving the `Fin 3` exit. -/
def sbClearSimRegs (k : Nat) : StackBlock (k + 7) 1 :=
  let r0 : Fin (k + 7) := ⟨0, by omega⟩
  let r1 : Fin (k + 7) := ⟨1, by omega⟩
  let r2 : Fin (k + 7) := ⟨2, by omega⟩
  let r3 : Fin (k + 7) := ⟨3, by omega⟩
  let r4 : Fin (k + 7) := ⟨4, by omega⟩
  let r5 : Fin (k + 7) := ⟨5, by omega⟩
  let r6 : Fin (k + 7) := ⟨6, by omega⟩
  sbSeq1 (sbClear (k + 7) r0)
    (sbSeq1 (sbClear (k + 7) r1)
      (sbSeq1 (sbClear (k + 7) r2)
        (sbSeq1 (sbClear (k + 7) r3)
          (sbSeq1 (sbClear (k + 7) r4)
            (sbSeq1 (sbClear (k + 7) r5) (sbClear (k + 7) r6))))))

/-- Runs `BinaryMachine.evaluate p (st rArg) (bmClock ct kt (st rArg))` using working
registers `0..11` (all `[]` before and after) and preserving user registers `12..k+11`. -/
def sbRunClockedBM (p : BinaryMachine.Program) (ct kt k : Nat) (rArg : Fin (k + 12)) :
    StackBlock (k + 12) 3 :=
  let r0 : Fin (k + 12) := ⟨0, by omega⟩
  let r1 : Fin (k + 12) := ⟨1, by omega⟩
  let r7 : Fin (k + 12) := ⟨7, by omega⟩
  let r8 : Fin (k + 12) := ⟨8, by omega⟩
  let r9 : Fin (k + 12) := ⟨9, by omega⟩
  let r10 : Fin (k + 12) := ⟨10, by omega⟩
  let r11 : Fin (k + 12) := ⟨11, by omega⟩
  let sim : StackBlock (k + 12) 3 := by
    simpa [Nat.add_assoc] using sbSimBM p (k + 5)
  let clr : StackBlock (k + 12) 1 := by
    simpa [Nat.add_assoc] using sbClearSimRegs (k + 5)
  sbSeq1 (sbCopyWord (k + 12) rArg r0 r1)
    (sbSeq1 (sbPolyP (k + 12) ct kt 2 r0 r1 r7 r8 r9 r10)
      (sbSeq3 sim
        (sbSeq1 clr (sbRet 0))
        (sbSeq1 clr (sbRet 1))
        (sbSeq1 clr (sbRet 2))))

/-- Total bit-length across all registers in a register list. -/
def wordsTotalLen : List Word → Nat
  | [] => 0
  | w :: ws => w.length + wordsTotalLen ws

private theorem wordsTotalLen_set_cons (ws : List Word) (i : Nat) (b : Bool) (tl : Word)
    (hi : i < ws.length) (hw : ws[i] = b :: tl) :
    wordsTotalLen (ws.set i tl) ≤ wordsTotalLen ws := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hw
          simp only [List.set_cons_zero, wordsTotalLen, hw, List.length_cons]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ] at hw
          simp only [List.set_cons_succ, wordsTotalLen]
          have := ih i (by simpa using hi) hw
          omega

private theorem wordsTotalLen_set_push (ws : List Word) (i : Nat) (b : Bool) :
    wordsTotalLen (ws.set i (b :: ws[i]!)) ≤ wordsTotalLen ws + 1 := by
  induction ws generalizing i with
  | nil => simp [wordsTotalLen]
  | cons w ws ih =>
      cases i with
      | zero => simp [wordsTotalLen]; omega
      | succ i =>
          simp only [List.set_cons_succ, wordsTotalLen, List.getElem!_cons_succ]
          have := ih i
          omega

private theorem stackExec_wordsTotalLen_le {k m : Nat} {B : StackBlock k m}
    {xs ys : List Word} {q : Fin m} {s pk : Nat}
    (h : StackExec k B xs q ys s pk) :
    wordsTotalLen ys ≤ wordsTotalLen xs + s := by
  induction h with
  | nop _ => omega
  | push r b regs hlen =>
      have h' : wordsTotalLen (regs.set r.val (b :: regs[r.val]!)) ≤ wordsTotalLen regs + 1 :=
        wordsTotalLen_set_push regs r.val b
      have heq : regs[r.val]' (by omega) = regs[r.val]! := by simp [hlen]
      simpa [heq] using h'
  | pop_empty _ _ _ => omega
  | pop_cons r regs hlen b tl hhd =>
      have h' := wordsTotalLen_set_cons regs r.val b tl (by omega) (by simpa using hhd)
      omega
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => omega
  | retarget _ _ _ _ _ _ _ _ ih => omega
  | loop_exit _ _ _ _ _ _ ih => omega
  | loop_step _ _ _ _ _ _ _ _ _ _ ih1 ih2 => omega

private theorem wordsTotalLen_split7 {k : Nat} (st : SBState (k + 7)) :
    wordsTotalLen (List.ofFn st) =
      (st ⟨0, by omega⟩).length + (st ⟨1, by omega⟩).length + (st ⟨2, by omega⟩).length +
      (st ⟨3, by omega⟩).length + (st ⟨4, by omega⟩).length + (st ⟨5, by omega⟩).length +
      (st ⟨6, by omega⟩).length + wordsTotalLen (List.ofFn fun i : Fin k => st ⟨i.val + 7, by omega⟩) := by
  have hof : ∀ n (f : Fin (n + 1) → Word),
      wordsTotalLen (List.ofFn f) = (f 0).length + wordsTotalLen (List.ofFn fun i : Fin n => f i.succ) := by
    intro n f; simp [List.ofFn_succ, wordsTotalLen]
  rw [hof (k + 6) st, hof (k + 5), hof (k + 4), hof (k + 3), hof (k + 2), hof (k + 1), hof k]
  have htail : (fun i : Fin k => st ⟨i.val + 7, by omega⟩) =
      (fun i : Fin k => st i.succ.succ.succ.succ.succ.succ.succ) := by
    funext i; apply congrArg st; exact Fin.ext (by simp)
  rw [htail]
  change (st ⟨0, by omega⟩).length + ((st ⟨1, by omega⟩).length + ((st ⟨2, by omega⟩).length +
      ((st ⟨3, by omega⟩).length + ((st ⟨4, by omega⟩).length + ((st ⟨5, by omega⟩).length +
      ((st ⟨6, by omega⟩).length + _)))))) = _
  omega

/-- `SB` specification for `sbClearSimRegs`: clears registers `0..6` while preserving `7..k+6`. -/
theorem sb_clearSimRegs (k : Nat) (st : SBState (k + 7)) :
    let sum7 :=
      (st ⟨0, by omega⟩).length + (st ⟨1, by omega⟩).length + (st ⟨2, by omega⟩).length +
      (st ⟨3, by omega⟩).length + (st ⟨4, by omega⟩).length + (st ⟨5, by omega⟩).length +
      (st ⟨6, by omega⟩).length
    SB (sbClearSimRegs k) st 0 (fun r => if r.val < 7 then [] else st r) (2 * sum7 + 14) := by
  intro sum7
  let r0 : Fin (k + 7) := ⟨0, by omega⟩
  let r1 : Fin (k + 7) := ⟨1, by omega⟩
  let r2 : Fin (k + 7) := ⟨2, by omega⟩
  let r3 : Fin (k + 7) := ⟨3, by omega⟩
  let r4 : Fin (k + 7) := ⟨4, by omega⟩
  let r5 : Fin (k + 7) := ⟨5, by omega⟩
  let r6 : Fin (k + 7) := ⟨6, by omega⟩
  have e0 := sb_clear r0 st; let s0 := sbUpd st r0 []
  have e1 := sb_clear r1 s0; let s1 := sbUpd s0 r1 []
  have e2 := sb_clear r2 s1; let s2 := sbUpd s1 r2 []
  have e3 := sb_clear r3 s2; let s3 := sbUpd s2 r3 []
  have e4 := sb_clear r4 s3; let s4 := sbUpd s3 r4 []
  have e5 := sb_clear r5 s4; let s5 := sbUpd s4 r5 []
  have e6 := sb_clear r6 s5; let s6 := sbUpd s5 r6 []
  have hs6 : s6 = fun r : Fin (k + 7) => if r.val < 7 then [] else st r := by
    funext r
    rcases r with ⟨rv, hrv⟩
    by_cases h0 : rv = 0; · subst h0; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r0, r1, r2, r3, r4, r5, r6]
    by_cases h1 : rv = 1; · subst h1; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r1, r2, r3, r4, r5, r6]
    by_cases h2 : rv = 2; · subst h2; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r2, r3, r4, r5, r6]
    by_cases h3 : rv = 3; · subst h3; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r3, r4, r5, r6]
    by_cases h4 : rv = 4; · subst h4; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r4, r5, r6]
    by_cases h5 : rv = 5; · subst h5; simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r5, r6]
    by_cases h6 : rv = 6; · subst h6; simp [s6, s5, s4, s3, s2, s1, s0, r6]
    have hge : ¬ (rv < 7) := by omega
    simp [s6, s5, s4, s3, s2, s1, s0, sbUpd, r0, r1, r2, r3, r4, r5, r6,
      h0, h1, h2, h3, h4, h5, h6, hge]
  have l1 : (s0 r1).length = (st r1).length := by simp [s0, r0, r1]
  have l2 : (s1 r2).length = (st r2).length := by simp [s1, s0, sbUpd, r0, r1, r2]
  have l3 : (s2 r3).length = (st r3).length := by simp [s2, s1, s0, sbUpd, r0, r1, r2, r3]
  have l4 : (s3 r4).length = (st r4).length := by simp [s3, s2, s1, s0, sbUpd, r0, r1, r2, r3, r4]
  have l5 : (s4 r5).length = (st r5).length := by simp [s4, s3, s2, s1, s0, sbUpd, r0, r1, r2, r3, r4, r5]
  have l6 : (s5 r6).length = (st r6).length := by simp [s5, s4, s3, s2, s1, s0, sbUpd, r0, r1, r2, r3, r4, r5, r6]
  have hcomb := sb_seq1 e0 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 e6)))))
  change SB _ st 0 s6 _ at hcomb
  rw [hs6] at hcomb
  rw [l1, l2, l3, l4, l5, l6] at hcomb
  exact sb_weaken hcomb (by dsimp [sum7, r0, r1, r2, r3, r4, r5, r6]; omega)

/-- `SB` specification for `sbRunClockedBM`: runs `BinaryMachine.evaluate p (st rArg) (bmClock ct kt (st rArg))`
while cleaning registers `0..11` to `[]` and preserving user registers `12..k+11`. -/
theorem sb_runClockedBM (p : BinaryMachine.Program) (ct kt k : Nat) (rArg : Fin (k + 12))
    (hr : 12 ≤ rArg.val) (st : SBState (k + 12))
    (hclean : ∀ r : Fin (k + 12), r.val < 12 → st r = []) :
    let m := (st rArg).length + 2
    let fuel := ct * m ^ kt
    SB (sbRunClockedBM p ct kt k rArg) st
      (match BinaryMachine.evaluate p (st rArg) fuel with
        | some true => 0
        | some false => 1
        | none => 2)
      st
      (7 * (st rArg).length + 5 +
        ((kt + 1) * (m ^ kt * (7 * m + 14) + 5) + ct * (7 * m ^ kt + 7) + 9 * m + 2 * m ^ kt + 20) +
        (26 * (st rArg).length + 3 * (fuel + 1) * (2 * p.length + 18) + 2 * fuel + 75)) := by
  intro m fuel
  let r0 : Fin (k + 12) := ⟨0, by omega⟩
  let r1 : Fin (k + 12) := ⟨1, by omega⟩
  let r7 : Fin (k + 12) := ⟨7, by omega⟩
  let r8 : Fin (k + 12) := ⟨8, by omega⟩
  let r9 : Fin (k + 12) := ⟨9, by omega⟩
  let r10 : Fin (k + 12) := ⟨10, by omega⟩
  have h12 : rArg ≠ r0 := mkFin_ne' (by omega)
  have h13 : rArg ≠ r1 := mkFin_ne' (by omega)
  have h23 : r0 ≠ r1 := mkFin_ne' (by omega)
  have ecopy := sb_copyWord h12 h13 h23 st (hclean r1 (by simp [r1]))
  let s1 := sbUpd st r0 (st rArg ++ st r0)
  have hs1r0 : s1 r0 = st rArg := by simp [s1, hclean r0 (by simp [r0])]
  have ep := sb_polyP ct kt 2 (by omega)
    (rX := r0) (rOut := r1) (rBase := r7) (rPow := r8) (rScr1 := r9) (rScr2 := r10)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    s1
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r1 ≠ r0)]; exact hclean r1 (by simp [r1]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r7 ≠ r0)]; exact hclean r7 (by simp [r7]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r8 ≠ r0)]; exact hclean r8 (by simp [r8]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r9 ≠ r0)]; exact hclean r9 (by simp [r9]))
    (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : r10 ≠ r0)]; exact hclean r10 (by simp [r10]))
  rw [hs1r0] at ep
  let s2 := sbUpd s1 r1 (List.replicate (ct * ((st rArg).length + 2) ^ kt) true)
  have hs2_fuel : s2 r1 = List.replicate fuel true := by
    simp [s2, fuel, m]
  have hs2_zero : ∀ i : Nat, (hi : 2 ≤ i ∧ i < 7) → s2 ⟨i, by omega⟩ = [] := by
    intro i ⟨hi2, hi7⟩
    let ri : Fin (k + 12) := ⟨i, by omega⟩
    have hri1 : ri ≠ r1 := mkFin_ne' (by omega)
    have hri0 : ri ≠ r0 := mkFin_ne' (by omega)
    change s2 ri = []
    dsimp [s2, s1]
    rw [sbUpd_ne _ hri1, sbUpd_ne _ hri0]
    exact hclean ri (by simp [ri]; omega)
  have hs2_0 : s2 r0 = st rArg := by
    dsimp [s2]
    rw [sbUpd_ne _ (mkFin_ne' (by decide) : r0 ≠ r1)]
    exact hs1r0
  obtain ⟨s3, esim, hpres⟩ := sb_simBM p (k + 5) fuel (st rArg) s2
    hs2_0 hs2_fuel (hs2_zero 2 (by omega)) (hs2_zero 3 (by omega))
    (hs2_zero 4 (by omega)) (hs2_zero 5 (by omega)) (hs2_zero 6 (by omega))
  have hsum_le : (s3 ⟨0, by omega⟩).length + (s3 ⟨1, by omega⟩).length + (s3 ⟨2, by omega⟩).length +
      (s3 ⟨3, by omega⟩).length + (s3 ⟨4, by omega⟩).length + (s3 ⟨5, by omega⟩).length +
      (s3 ⟨6, by omega⟩).length ≤
      (st rArg).length + fuel + (8 * (st rArg).length + (fuel + 1) * (2 * p.length + 18) + 20) := by
    obtain ⟨steps, pk, hsteps_bd, hexec⟩ := esim
    have hwt := stackExec_wordsTotalLen_le hexec
    have hs3_split := wordsTotalLen_split7 (k := k + 5) s3
    have hs2_split := wordsTotalLen_split7 (k := k + 5) s2
    have htail_eq : wordsTotalLen (List.ofFn fun i : Fin (k + 5) => s3 ⟨i.val + 7, by omega⟩) =
        wordsTotalLen (List.ofFn fun i : Fin (k + 5) => s2 ⟨i.val + 7, by omega⟩) := by
      congr 1; apply List.ext_getElem (by simp) (fun i h1 h2 => by
        have hi_lt : i + 7 < k + 5 + 7 := by simp only [List.length_ofFn] at h1; omega
        simp only [List.getElem_ofFn]
        exact hpres ⟨i + 7, hi_lt⟩ (by simp))
    have hwt2 : wordsTotalLen (List.ofFn s3) ≤ wordsTotalLen (List.ofFn s2) + steps := hwt
    rw [hs3_split, hs2_split, htail_eq] at hwt2
    have hs2_0_len : (s2 ⟨0, by omega⟩).length = (st rArg).length := by
      change (s2 r0).length = _; rw [hs2_0]
    have hs2_1 : (s2 ⟨1, by omega⟩).length = fuel := by rw [hs2_fuel, List.length_replicate]
    have hs2_2 : (s2 ⟨2, by omega⟩).length = 0 := by simp [hs2_zero 2 (by omega)]
    have hs2_3 : (s2 ⟨3, by omega⟩).length = 0 := by simp [hs2_zero 3 (by omega)]
    have hs2_4 : (s2 ⟨4, by omega⟩).length = 0 := by simp [hs2_zero 4 (by omega)]
    have hs2_5 : (s2 ⟨5, by omega⟩).length = 0 := by simp [hs2_zero 5 (by omega)]
    have hs2_6 : (s2 ⟨6, by omega⟩).length = 0 := by simp [hs2_zero 6 (by omega)]
    omega
  have eclr := sb_clearSimRegs (k + 5) s3
  have hs_final : (fun r : Fin (k + 12) => if r.val < 7 then [] else s3 r) = st := by
    funext r
    by_cases hr7 : r.val < 7
    · simp [hr7, hclean r (by omega)]
    · have heq := hpres r (by omega)
      simp only [hr7, ↓reduceIte, heq]
      by_cases hr12 : r.val < 12
      · have hr_ne0 : r ≠ r0 := mkFin_ne' (by omega)
        have hr_ne1 : r ≠ r1 := mkFin_ne' (by omega)
        simp [s2, s1, sbUpd, hr_ne0, hr_ne1, hclean r hr12]
      · have hr_ne0 : r ≠ r0 := mkFin_ne' (by omega)
        have hr_ne1 : r ≠ r1 := mkFin_ne' (by omega)
        simp [s2, s1, sbUpd, hr_ne0, hr_ne1]
  rw [hs_final] at eclr
  have hbm : bmEvaluate p (st rArg) fuel = BinaryMachine.evaluate p (st rArg) fuel :=
    bmEvaluate_eq_evaluate p (st rArg) fuel
  rw [hbm] at esim
  have h3p : 3 * ((fuel + 1) * (2 * p.length + 18)) =
      3 * (fuel + 1) * (2 * p.length + 18) := by ring
  cases hev : BinaryMachine.evaluate p (st rArg) fuel with
  | none =>
      rw [hev] at esim
      have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_2 (B₀ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 0))
        (B₁ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 1)) esim
        (sb_seq1 eclr (sb_ret (2 : Fin 3) st))))
      exact sb_weaken htot (by dsimp only [m]; omega)
  | some b =>
      cases b
      · rw [hev] at esim
        have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_1 (B₀ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 0))
          (B₂ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 2)) esim
          (sb_seq1 eclr (sb_ret (1 : Fin 3) st))))
        exact sb_weaken htot (by dsimp only [m]; omega)
      · rw [hev] at esim
        have htot := sb_seq1 ecopy (sb_seq1 ep (sb_seq3_0 (B₁ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 1))
          (B₂ := sbSeq1 (sbClearSimRegs (k + 5)) (sbRet 2)) esim
          (sb_seq1 eclr (sb_ret (0 : Fin 3) st))))
        exact sb_weaken htot (by dsimp only [m]; omega)

/-- Polynomial-bound wrapper for `sb_polyP`. -/
theorem sb_polyP_poly {k : Nat} (c d baseAdd : Nat) (hb : 1 ≤ baseAdd)
    {rX rOut rBase rPow rScr1 rScr2 : Fin k}
    (h12 : rX ≠ rOut) (h13 : rX ≠ rBase) (h14 : rX ≠ rPow) (h15 : rX ≠ rScr1) (h16 : rX ≠ rScr2)
    (h23 : rOut ≠ rBase) (h24 : rOut ≠ rPow) (h25 : rOut ≠ rScr1) (h26 : rOut ≠ rScr2)
    (h34 : rBase ≠ rPow) (h35 : rBase ≠ rScr1) (h36 : rBase ≠ rScr2)
    (h45 : rPow ≠ rScr1) (h46 : rPow ≠ rScr2) (h56 : rScr1 ≠ rScr2) :
    ∃ C D : Nat, ∀ (st : SBState k),
      st rOut = [] → st rBase = [] → st rPow = [] → st rScr1 = [] → st rScr2 = [] →
      SB (sbPolyP k c d baseAdd rX rOut rBase rPow rScr1 rScr2) st 0
        (sbUpd st rOut (List.replicate (c * ((st rX).length + baseAdd) ^ d) true))
        (C * ((st rX).length + baseAdd) ^ D) := by
  refine ⟨(d + 1) * 26 + c * 14 + 31, d + 1, fun st ho hba hpw hs1 hs2 => ?_⟩
  have h := sb_polyP c d baseAdd hb h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    st ho hba hpw hs1 hs2
  dsimp at h
  set m := (st rX).length + baseAdd
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmp1 : m ≤ m ^ (d + 1) := by
    have := Nat.pow_le_pow_right hm (show 1 ≤ d + 1 by omega)
    simpa using this
  have hmd1 : m ^ d ≤ m ^ (d + 1) := Nat.pow_le_pow_right hm (Nat.le_succ d)
  have hmdm : m ^ d * m ≤ m ^ (d + 1) := by rw [← Nat.pow_succ]
  have h7m : m ^ d * (7 * m + 14) + 5 ≤ 26 * m ^ (d + 1) := by
    have h1 : 1 ≤ m ^ (d + 1) := Nat.one_le_pow _ _ hm
    calc m ^ d * (7 * m + 14) + 5
      _ = 7 * (m ^ d * m) + 14 * m ^ d + 5 := by ring
      _ ≤ 7 * m ^ (d + 1) + 14 * m ^ (d + 1) + 5 * m ^ (d + 1) := by omega
      _ = 26 * m ^ (d + 1) := by ring
  have hc : c * (7 * m ^ d + 7) ≤ c * 14 * m ^ (d + 1) := by
    have h1 : 1 ≤ m ^ (d + 1) := Nat.one_le_pow _ _ hm
    have hle : 7 * m ^ d + 7 ≤ 14 * m ^ (d + 1) := by omega
    calc c * (7 * m ^ d + 7) ≤ c * (14 * m ^ (d + 1)) := Nat.mul_le_mul_left c hle
      _ = c * 14 * m ^ (d + 1) := by ring
  have h9m : 9 * m + 2 * m ^ d + 20 ≤ 31 * m ^ (d + 1) := by
    have h1 : 1 ≤ m ^ (d + 1) := Nat.one_le_pow _ _ hm
    omega
  refine sb_weaken h ?_
  calc (d + 1) * (m ^ d * (7 * m + 14) + 5) + c * (7 * m ^ d + 7) + 9 * m + 2 * m ^ d + 20
    _ ≤ (d + 1) * (26 * m ^ (d + 1)) + c * 14 * m ^ (d + 1) + 31 * m ^ (d + 1) := by
        have := Nat.mul_le_mul_left (d + 1) h7m
        omega
    _ = ((d + 1) * 26 + c * 14 + 31) * m ^ (d + 1) := by ring

/-- Polynomial-bound wrapper for `sb_runClockedBM`. -/
theorem sb_runClockedBM_poly (p : BinaryMachine.Program) (ct kt k : Nat) (rArg : Fin (k + 12))
    (hr : 12 ≤ rArg.val) :
    ∃ C D : Nat, ∀ (st : SBState (k + 12)),
      (∀ r : Fin (k + 12), r.val < 12 → st r = []) →
      SB (sbRunClockedBM p ct kt k rArg) st
        (match BinaryMachine.evaluate p (st rArg) (bmClock ct kt (st rArg)) with
          | some true => 0 | some false => 1 | none => 2)
        st (C * ((st rArg).length + 2) ^ D) := by
  let D := kt + 1
  let C := (kt + 1) * 26 + ct * 14 + 135 + (ct + 1) * (6 * p.length + 56)
  refine ⟨C, D, fun st hclean => ?_⟩
  have h := sb_runClockedBM p ct kt k rArg hr st hclean
  dsimp at h
  set m := (st rArg).length + 2
  set fuel := ct * m ^ kt
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h1 : 1 ≤ m ^ D := Nat.one_le_pow _ _ hm
  have hmp1 : m ≤ m ^ D := by
    have := Nat.pow_le_pow_right hm (show 1 ≤ D by dsimp [D]; omega)
    simpa using this
  have hmk : m ^ kt ≤ m ^ D := Nat.pow_le_pow_right hm (Nat.le_succ kt)
  have hmkm : m ^ kt * m ≤ m ^ D := by rw [← Nat.pow_succ]
  have hfuel : fuel ≤ ct * m ^ D := Nat.mul_le_mul_left ct hmk
  have hpart1 : (kt + 1) * (m ^ kt * (7 * m + 14) + 5) ≤ (kt + 1) * 26 * m ^ D := by
    have h7m : m ^ kt * (7 * m + 14) + 5 ≤ 26 * m ^ D := by
      calc m ^ kt * (7 * m + 14) + 5
        _ = 7 * (m ^ kt * m) + 14 * m ^ kt + 5 := by ring
        _ ≤ 26 * m ^ D := by omega
    calc (kt + 1) * (m ^ kt * (7 * m + 14) + 5) ≤ (kt + 1) * (26 * m ^ D) :=
        Nat.mul_le_mul_left _ h7m
      _ = (kt + 1) * 26 * m ^ D := by ring
  have hpart2 : ct * (7 * m ^ kt + 7) ≤ ct * 14 * m ^ D := by
    have h14 : 7 * m ^ kt + 7 ≤ 14 * m ^ D := by omega
    calc ct * (7 * m ^ kt + 7) ≤ ct * (14 * m ^ D) := Nat.mul_le_mul_left ct h14
      _ = ct * 14 * m ^ D := by ring
  have hpart3 : 3 * (fuel + 1) * (2 * p.length + 18) ≤
      (ct + 1) * (6 * p.length + 54) * m ^ D := by
    have hf1 : fuel + 1 ≤ (ct + 1) * m ^ D := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc 3 * (fuel + 1) * (2 * p.length + 18)
      _ = (fuel + 1) * (6 * p.length + 54) := by ring
      _ ≤ (ct + 1) * m ^ D * (6 * p.length + 54) := Nat.mul_le_mul_right _ hf1
      _ = (ct + 1) * (6 * p.length + 54) * m ^ D := by ring
  have hlin : 7 * (st rArg).length + 5 + 9 * m + 2 * m ^ kt + 20 +
      26 * (st rArg).length + 2 * fuel + 75 ≤
      (135 + (ct + 1) * 2) * m ^ D := by
    have hx : (st rArg).length ≤ m := by dsimp [m]; omega
    have hct2 : (135 + (ct + 1) * 2) * m ^ D = 137 * m ^ D + 2 * (ct * m ^ D) := by ring
    rw [hct2]
    omega
  refine sb_weaken h ?_
  calc 7 * (st rArg).length + 5 +
        ((kt + 1) * (m ^ kt * (7 * m + 14) + 5) + ct * (7 * m ^ kt + 7) + 9 * m + 2 * m ^ kt + 20) +
        (26 * (st rArg).length + 3 * (fuel + 1) * (2 * p.length + 18) + 2 * fuel + 75)
    _ ≤ (kt + 1) * 26 * m ^ D + ct * 14 * m ^ D + (135 + (ct + 1) * 2) * m ^ D +
          (ct + 1) * (6 * p.length + 54) * m ^ D := by
        have hassoc : 3 * (fuel + 1) * (2 * p.length + 18) =
            (fuel + 1) * (6 * p.length + 54) := by ring
        omega
    _ = C * m ^ D := by dsimp [C]; ring

/-- Total `StackBlock` pair unpacker: parses `pairPacket a b` from `pkt` into `rU = a, rV = b`
(exit `0`), or cleans `pkt, rU, rV, rScr` and exits `1` when `pkt` is not a valid `pairPacket`. -/
def sbUnpackPairTotal (k : Nat) (pkt rU rV rScr : Fin k) : StackBlock k 2 :=
  let cleanRet1 : StackBlock k 2 :=
    sbSeq1 (sbClear k pkt)
      (sbSeq1 (sbClear k rU) (sbSeq1 (sbClear k rV) (sbSeq1 (sbClear k rScr) (sbRet 1))))
  let readUnary : StackBlock k 1 :=
    .loop (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
      (sbRet 0)
      (sbSeq1 (.push rU true) (sbRet 1)))
  let readData : StackBlock k 1 :=
    .loop (sbIfPop rU (sbRet 0)
      (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rV false) (sbRet 1))
        (sbSeq1 (.push rV true) (sbRet 1)))
      (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rV false) (sbRet 1))
        (sbSeq1 (.push rV true) (sbRet 1))))
  sbSeq1 readUnary
    (sbIfPop rScr
      (sbSeq1 readData
        (sbIfPop rScr
          (sbSeq1 (sbRevInto k rV rU) (sbSeq1 (sbMoveWord k pkt rV rScr) (sbRet 0)))
          cleanRet1 cleanRet1))
      cleanRet1 cleanRet1)

private theorem parseUnary_length_le :
    ∀ {w : Word} {n : Nat} {rest : Word},
      SATCertificate.parseUnary w = some (n, rest) → n + rest.length + 1 ≤ w.length
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: _, _, _, h => by
      simp [SATCertificate.parseUnary] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | true :: bs, n, rest, h => by
      simp only [SATCertificate.parseUnary, Option.map] at h
      cases hpu : SATCertificate.parseUnary bs with
      | none => simp [hpu] at h
      | some p' =>
          simp only [hpu, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := parseUnary_length_le hpu
          simp; omega

/-- `SB` specification for `sbUnpackPairTotal` covering both valid `pairPacket`s and invalid
inputs (`unpackPairProof pkt = none`). -/
theorem sb_unpackPairTotal {k : Nat} {pkt rU rV rScr : Fin k}
    (h12 : pkt ≠ rU) (h13 : pkt ≠ rV) (h14 : pkt ≠ rScr)
    (h23 : rU ≠ rV) (h24 : rU ≠ rScr) (h34 : rV ≠ rScr)
    (st : SBState k) (hu : st rU = []) (hv : st rV = []) (hs : st rScr = []) :
    ∃ st', SB (sbUnpackPairTotal k pkt rU rV rScr) st
        (match unpackPairProof (st pkt) with | some _ => 0 | none => 1)
        st' (20 * (st pkt).length + 30) ∧
      (∀ a b : Word, unpackPairProof (st pkt) = some (a, b) →
        st' = sbUpd (sbUpd (sbUpd st pkt []) rU a) rV b) ∧
      (unpackPairProof (st pkt) = none →
        st' = sbUpd st pkt []) := by
  let cleanRet1 : StackBlock k 2 :=
    sbSeq1 (sbClear k pkt)
      (sbSeq1 (sbClear k rU) (sbSeq1 (sbClear k rV) (sbSeq1 (sbClear k rScr) (sbRet 1))))
  let readUnary : StackBlock k 1 :=
    .loop (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
      (sbRet 0)
      (sbSeq1 (.push rU true) (sbRet 1)))
  let readData : StackBlock k 1 :=
    .loop (sbIfPop rU (sbRet 0)
      (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rV false) (sbRet 1))
        (sbSeq1 (.push rV true) (sbRet 1)))
      (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rV false) (sbRet 1))
        (sbSeq1 (.push rV true) (sbRet 1))))
  have hclean : ∀ (s0 : SBState k),
      (∀ r, r ≠ pkt → r ≠ rU → r ≠ rV → r ≠ rScr → s0 r = st r) →
      SB cleanRet1 s0 1 (sbUpd st pkt [])
        (2 * (s0 pkt).length + 2 * (s0 rU).length + 2 * (s0 rV).length + 2 * (s0 rScr).length + 9) := by
    intro s0 hpres
    have c1 := sb_clear pkt s0; let s1 := sbUpd s0 pkt []
    have c2 := sb_clear rU s1; let s2 := sbUpd s1 rU []
    have c3 := sb_clear rV s2; let s3 := sbUpd s2 rV []
    have c4 := sb_clear rScr s3; let s4 := sbUpd s3 rScr []
    have hs4 : s4 = sbUpd st pkt [] := by
      funext r
      by_cases hp : r = pkt; · subst hp; simp [s4, s3, s2, s1, sbUpd, h12, h13, h14]
      by_cases hu' : r = rU; · subst hu'; simp [s4, s3, s2, s1, sbUpd, h23, h24, hu, hp]
      by_cases hv' : r = rV; · subst hv'; simp [s4, s3, s2, s1, sbUpd, h34, hv, hp]
      by_cases hs' : r = rScr; · subst hs'; simp [s4, s3, s2, s1, sbUpd, hs, hp]
      simp [s4, s3, s2, s1, sbUpd, hp, hu', hv', hs', hpres r hp hu' hv' hs']
    have hcomb := sb_seq1 c1 (sb_seq1 c2 (sb_seq1 c3 (sb_seq1 c4 (sb_ret (1 : Fin 2) s4))))
    change SB _ s0 1 s4 _ at hcomb
    rw [hs4] at hcomb
    have l2 : (s1 rU).length = (s0 rU).length := by simp [s1, h12.symm]
    have l3 : (s2 rV).length = (s0 rV).length := by simp [s2, s1, sbUpd, h13.symm, h23.symm]
    have l4 : (s3 rScr).length = (s0 rScr).length := by
      simp [s3, s2, s1, sbUpd, h14.symm, h24.symm, h34.symm]
    rw [l2, l3, l4] at hcomb
    exact sb_weaken hcomb (by omega)
  have hunary : ∀ (w : Word) (n : Nat) (s0 : SBState k),
      s0 pkt = w → s0 rU = List.replicate n true → s0 rV = [] → s0 rScr = [] →
      (∀ r, r ≠ pkt → r ≠ rU → r ≠ rV → r ≠ rScr → s0 r = st r) →
      ∃ s1 bd,
        SB readUnary s0 0 s1 bd ∧
        bd ≤ 4 * w.length + 3 ∧
        (s1 rV = [] ∧ ∀ r, r ≠ pkt → r ≠ rU → r ≠ rV → r ≠ rScr → s1 r = st r) ∧
        (match SATCertificate.parseUnary w with
          | some (m, rest) =>
              s1 pkt = rest ∧
              s1 rU = List.replicate (n + m) true ∧
              s1 rScr = []
          | none =>
              s1 pkt = [] ∧ s1 rScr = [true] ∧
              (s1 rU).length ≤ n + w.length) := by
    intro w
    induction w with
    | nil =>
        intro n s0 hp hu' hv' hs' hpres
        let s1 := sbUpd s0 rScr [true]
        have hp_push := sb_push rScr true s0
        have hp_eq : sbUpd s0 rScr (true :: s0 rScr) = s1 := by simp [s1, hs']
        rw [hp_eq] at hp_push
        have e0 := sb_loop_exit (sb_ifPop_empty (Bf := sbRet 0) (Bt := sbSeq1 (.push rU true) (sbRet 1))
          hp (sb_seq1 hp_push (sb_ret (0 : Fin 2) s1)))
        refine ⟨s1, 3, e0, by omega,
          ⟨by simp [s1, hv', h34], fun r hr1 hr2 hr3 hr4 => by simp [s1, hpres r hr1 hr2 hr3 hr4, hr4]⟩, ?_⟩
        simp [SATCertificate.parseUnary, s1, hp, hu', h14.symm, h24.symm]
    | cons b bs ih =>
        intro n s0 hp hu' hv' hs' hpres
        cases b
        · have e0 := sb_loop_exit (sb_ifPop_false
            (B0 := sbSeq1 (.push rScr true) (sbRet 0)) (Bt := sbSeq1 (.push rU true) (sbRet 1))
            hp (sb_ret (0 : Fin 2) (sbUpd s0 pkt bs)))
          refine ⟨sbUpd s0 pkt bs, 2, e0, by omega,
            ⟨by simp [hv', h13.symm], fun r hr1 hr2 hr3 hr4 => by simp [hr1, hpres r hr1 hr2 hr3 hr4]⟩, ?_⟩
          simp [SATCertificate.parseUnary, hu', hs', h12.symm, h14.symm]
        · let s1 := sbUpd (sbUpd s0 pkt bs) rU (true :: s0 rU)
          have hp_push := sb_push rU true (sbUpd s0 pkt bs)
          have hp_eq : sbUpd (sbUpd s0 pkt bs) rU (true :: sbUpd s0 pkt bs rU) = s1 := by
            simp [s1, h12.symm]
          rw [hp_eq] at hp_push
          have ep := sb_seq1 hp_push (sb_ret (1 : Fin 2) s1)
          have hstep : SB (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbRet 0)
              (sbSeq1 (.push rU true) (sbRet 1))) s0 1 s1 3 := sb_ifPop_true hp ep
          obtain ⟨s2, bd2, e2, hbd2, ⟨hv2, hpres2⟩, hpost⟩ := ih (n + 1) s1
            (by simp [s1, sbUpd, h12])
            (by simp [s1, hu', List.replicate_succ])
            (by simp [s1, sbUpd, hv', h13.symm, h23.symm])
            (by simp [s1, sbUpd, hs', h14.symm, h24.symm])
            (fun r hr1 hr2 hr3 hr4 => by simp [s1, sbUpd, hr1, hr2, hpres r hr1 hr2 hr3 hr4])
          refine ⟨s2, 3 + bd2, sb_loop_step hstep e2, by simp; omega, ⟨hv2, hpres2⟩, ?_⟩
          simp only [SATCertificate.parseUnary, Option.map]
          cases hpu : SATCertificate.parseUnary bs with
          | none =>
              rw [hpu] at hpost
              simp only [List.length_cons]
              exact ⟨hpost.1, hpost.2.1, by omega⟩
          | some p' =>
              rw [hpu] at hpost
              simpa [show n + 1 + p'.1 = n + (p'.1 + 1) by omega] using hpost
  have hdata : ∀ (n : Nat) (w acc : Word) (s0 : SBState k),
      s0 pkt = w → s0 rU = List.replicate n true → s0 rV = acc → s0 rScr = [] →
      (∀ r, r ≠ pkt → r ≠ rU → r ≠ rV → r ≠ rScr → s0 r = st r) →
      ∃ s1 bd,
        SB readData s0 0 s1 bd ∧
        bd ≤ 5 * n + 4 ∧
        (∀ r, r ≠ pkt → r ≠ rU → r ≠ rV → r ≠ rScr → s1 r = st r) ∧
        (if hn : n ≤ w.length then
          s1 pkt = w.drop n ∧ s1 rU = [] ∧ s1 rV = (w.take n).reverse ++ acc ∧ s1 rScr = []
        else
          s1 pkt = [] ∧ s1 rScr = [true] ∧ (s1 rU).length ≤ n ∧ (s1 rV).length ≤ acc.length + w.length) := by
    intro n
    induction n with
    | zero =>
        intro w acc s0 hp hu' hv' hs' hpres
        refine ⟨s0, 2, sb_loop_exit (sb_ifPop_empty hu' (sb_ret (0 : Fin 2) s0)), by omega, hpres, ?_⟩
        simp [hp, hu', hv', hs']
    | succ n ih =>
        intro w acc s0 hp hu' hv' hs' hpres
        cases w with
        | nil =>
            let s1 := sbUpd (sbUpd s0 rU (List.replicate n true)) rScr [true]
            have hp_push := sb_push rScr true (sbUpd s0 rU (List.replicate n true))
            have hp_eq : sbUpd (sbUpd s0 rU (List.replicate n true)) rScr
                (true :: sbUpd s0 rU (List.replicate n true) rScr) = s1 := by
              simp [s1, hs', h24.symm]
            rw [hp_eq] at hp_push
            have hpop : SB (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2)))
                (sbSeq1 (.push rV false) (sbRet 1)) (sbSeq1 (.push rV true) (sbRet 1)))
                (sbUpd s0 rU (List.replicate n true)) 0 s1 3 :=
              sb_ifPop_empty (by simp [hp, h12.symm]) (sb_seq1 hp_push (sb_ret (0 : Fin 2) s1))
            have hstep : SB (sbIfPop rU (sbRet (0 : Fin 2))
                (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2)))
                  (sbSeq1 (.push rV false) (sbRet 1)) (sbSeq1 (.push rV true) (sbRet 1)))
                (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2)))
                  (sbSeq1 (.push rV false) (sbRet 1)) (sbSeq1 (.push rV true) (sbRet 1))))
                s0 0 s1 4 := by
              simpa [List.replicate_succ] using
                sb_ifPop_true (by simpa [List.replicate_succ] using hu') hpop
            refine ⟨s1, 4, sb_loop_exit hstep, by omega,
              fun r hr1 hr2 hr3 hr4 => by simp [s1, sbUpd, hr2, hr4, hpres r hr1 hr2 hr3 hr4], ?_⟩
            simp [s1, sbUpd, hp, hv', h12, h23.symm, h14.symm, h24.symm, h34.symm]
        | cons b bs =>
            let s1 := sbUpd (sbUpd (sbUpd s0 rU (List.replicate n true)) pkt bs) rV (b :: acc)
            have hpop : SB (sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2)))
                (sbSeq1 (.push rV false) (sbRet 1)) (sbSeq1 (.push rV true) (sbRet 1)))
                (sbUpd s0 rU (List.replicate n true)) 1 s1 3 := by
              have hp_push := sb_push rV b (sbUpd (sbUpd s0 rU (List.replicate n true)) pkt bs)
              have hp_eq : sbUpd (sbUpd (sbUpd s0 rU (List.replicate n true)) pkt bs) rV
                  (b :: sbUpd (sbUpd s0 rU (List.replicate n true)) pkt bs rV) = s1 := by
                simp [s1, hv', h13.symm, h23.symm]
              rw [hp_eq] at hp_push
              have hpkt : sbUpd s0 rU (List.replicate n true) pkt = b :: bs := by
                simp [hp, h12]
              cases b
              · exact sb_ifPop_false hpkt (sb_seq1 hp_push (sb_ret (1 : Fin 2) s1))
              · exact sb_ifPop_true hpkt (sb_seq1 hp_push (sb_ret (1 : Fin 2) s1))
            have hstep := sb_ifPop_true (B0 := sbRet (0 : Fin 2))
              (Bf := sbIfPop pkt (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2)))
                (sbSeq1 (.push rV false) (sbRet 1)) (sbSeq1 (.push rV true) (sbRet 1)))
              (by simpa [List.replicate_succ] using hu') hpop
            obtain ⟨s2, bd2, e2, hbd2, hpres2, hpost⟩ := ih bs (b :: acc) s1
              (by simp [s1, sbUpd, h13.symm])
              (by simp [s1, sbUpd, h12.symm, h23.symm])
              (by simp [s1])
              (by simp [s1, sbUpd, hs', h14.symm, h24.symm, h34.symm])
              (fun r hr1 hr2 hr3 hr4 => by simp [s1, sbUpd, hr1, hr2, hr3, hpres r hr1 hr2 hr3 hr4])
            refine ⟨s2, 4 + bd2, sb_loop_step hstep e2, by omega, hpres2, ?_⟩
            by_cases hn : n + 1 ≤ (b :: bs).length
            · have hn' : n ≤ bs.length := by simpa using hn
              simp only [hn, ↓reduceDIte, hn'] at hpost ⊢
              rcases hpost with ⟨hp2, hu2, hv2, hs2⟩
              refine ⟨hp2, hu2, ?_, hs2⟩
              rw [hv2]; simp [List.take_succ_cons, List.append_assoc]
            · have hn' : ¬ (n ≤ bs.length) := by simpa using hn
              simp only [hn, ↓reduceDIte, hn'] at hpost ⊢
              rcases hpost with ⟨hp2, hs2, hu2, hv2⟩
              refine ⟨hp2, hs2, by omega, by simp at hv2 ⊢; omega⟩
  obtain ⟨s1, bd1, eu, hbd1, ⟨hv1, hpres1⟩, hpost1⟩ :=
    hunary (st pkt) 0 st rfl (by simp [hu]) hv hs (fun _ _ _ _ _ => rfl)
  cases hpu : SATCertificate.parseUnary (st pkt) with
  | none =>
      rw [hpu] at hpost1
      rcases hpost1 with ⟨hp1, hs1, hu1⟩
      have hup : unpackPairProof (st pkt) = none := by simp [unpackPairProof, hpu]
      rw [hup]
      have ec := hclean (sbUpd s1 rScr []) (fun r hr1 hr2 hr3 hr4 => by
        simp [sbUpd, hr4, hpres1 r hr1 hr2 hr3 hr4])
      have eb : SB (sbIfPop rScr (sbSeq1 readData
          (sbIfPop rScr
            (sbSeq1 (sbRevInto k rV rU) (sbSeq1 (sbMoveWord k pkt rV rScr) (sbRet 0)))
            cleanRet1 cleanRet1))
          cleanRet1 cleanRet1) s1 1 (sbUpd st pkt []) _ :=
        sb_ifPop_true hs1 ec
      refine ⟨sbUpd st pkt [], sb_weaken (sb_seq1 eu eb) ?_,
        fun a b hab => by simp at hab, fun _ => rfl⟩
      simp only [hp1, sbUpd_self, sbUpd_ne _ h14, sbUpd_ne _ h24, sbUpd_ne _ h34,
        hv1, List.length_nil] at hbd1 ⊢
      omega
  | some pr =>
      rcases pr with ⟨n, rest⟩
      rw [hpu] at hpost1
      rcases hpost1 with ⟨hp1, hu1, hs1⟩
      obtain ⟨s2, bd2, ed, hbd2, hpres2, hpost2⟩ :=
        hdata n rest [] s1 hp1 (by simpa using hu1) hv1 hs1 hpres1
      by_cases hle : n ≤ rest.length
      · have hup : unpackPairProof (st pkt) = some (rest.take n, rest.drop n) := by
          simp [unpackPairProof, hpu, hle]
        rw [hup]
        simp only [hle, ↓reduceDIte, List.append_nil] at hpost2
        rcases hpost2 with ⟨hp2, hu2, hv2, hs2⟩
        have er := sb_revInto h23.symm s2
        let s3 := sbUpd (sbUpd s2 rV []) rU ((s2 rV).reverse ++ s2 rU)
        have em := sb_moveWord h13 h14 h34 s3 (by simp [s3, sbUpd, h23.symm])
          (by simp [s3, sbUpd, hs2, h24.symm, h34.symm])
        let s4 := sbUpd (sbUpd s3 pkt []) rV (s3 pkt)
        have hs4 : s4 = sbUpd (sbUpd (sbUpd st pkt []) rU (rest.take n)) rV (rest.drop n) := by
          funext r
          by_cases hr1 : r = pkt
          · subst hr1; simp [s4, s3, sbUpd, h12, h13]
          by_cases hr2 : r = rU
          · subst hr2; simp [s4, s3, sbUpd, h23, h13, hp2, hu2, hv2, h12.symm]
          by_cases hr3 : r = rV
          · subst hr3; simp [s4, s3, sbUpd, h12, h13, hp2, hu2]
          · simp [s4, s3, sbUpd, hr1, hr2, hr3]
            by_cases hr4 : r = rScr
            · subst hr4; rw [hs2, hs]
            · exact hpres2 r hr1 hr2 hr3 hr4
        have esuc : SB (sbSeq1 (sbRevInto k rV rU)
            (sbSeq1 (sbMoveWord k pkt rV rScr) (sbRet (0 : Fin 2)))) s2 0 s4 _ :=
          sb_seq1 er (sb_seq1 em (sb_ret (0 : Fin 2) s4))
        have eif2 := sb_ifPop_empty (Bf := cleanRet1) (Bt := cleanRet1) hs2 esuc
        have eif1 := sb_ifPop_empty (Bf := cleanRet1) (Bt := cleanRet1) hs1 (sb_seq1 ed eif2)
        have htot := sb_seq1 eu eif1
        rw [hs4] at htot
        have hsum_len : n + rest.length ≤ (st pkt).length := by
          have := parseUnary_length_le hpu
          omega
        refine ⟨_, sb_weaken htot ?_, fun a b hab => ?_, fun hnone => by simp at hnone⟩
        · have l_rv : (s2 rV).length ≤ n := by rw [hv2, List.length_reverse, List.length_take]; omega
          have l_pkt : (s3 pkt).length ≤ rest.length := by
            simp [s3, sbUpd, hp2, h12.symm, h13]
          omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩; rfl
      · have hup : unpackPairProof (st pkt) = none := by simp [unpackPairProof, hpu, hle]
        rw [hup]
        simp only [hle, ↓reduceDIte, List.length_nil] at hpost2
        rcases hpost2 with ⟨hp2, hs2, hu2, hv2⟩
        have ec := hclean (sbUpd s2 rScr []) (fun r hr1 hr2 hr3 hr4 => by
          simp [sbUpd, hr4, hpres2 r hr1 hr2 hr3 hr4])
        have eif2 := sb_ifPop_true (B0 := sbSeq1 (sbRevInto k rV rU)
          (sbSeq1 (sbMoveWord k pkt rV rScr) (sbRet 0))) (Bf := cleanRet1) hs2 ec
        have eif1 := sb_ifPop_empty (Bf := cleanRet1) (Bt := cleanRet1) hs1 (sb_seq1 ed eif2)
        have htot := sb_seq1 eu eif1
        have hsum_len : n + rest.length ≤ (st pkt).length := by
          have := parseUnary_length_le hpu
          omega
        refine ⟨sbUpd st pkt [], sb_weaken htot ?_,
          fun a b hab => by simp at hab, fun _ => rfl⟩
        simp only [hp2, sbUpd_self, sbUpd_ne _ h14, sbUpd_ne _ h24, sbUpd_ne _ h34,
          List.length_nil] at hbd1 hbd2 hu2 hv2 ⊢
        omega

private theorem unpackPairProof_lengths {pkt a b : Word} (h : unpackPairProof pkt = some (a, b)) :
    a.length + b.length ≤ pkt.length := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen := parseUnary_length_le hpu
        simp; omega
      · simp at h

private theorem parseUnary_some_eq {w r : Word} {n : Nat}
    (h : SATCertificate.parseUnary w = some (n, r)) :
    w = List.replicate n true ++ false :: r := by
  induction w generalizing n with
  | nil => simp [SATCertificate.parseUnary] at h
  | cons b tl ih =>
      cases b
      · simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · simp only [SATCertificate.parseUnary] at h
        cases htl : SATCertificate.parseUnary tl with
        | none => simp [htl] at h
        | some pr =>
            rcases pr with ⟨m, r'⟩
            simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [List.replicate_succ, ih htl]

private theorem unpackPairProof_eq_pairProof {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : pkt = pairProof a b := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hpw := parseUnary_some_eq hpu
        have hn : (rest.take n).length = n := List.length_take_of_le (by omega)
        simp only [pairProof, SATCertificate.unary, hn]
        rw [hpw]; simp [List.append_assoc, List.take_append_drop]
      · simp at h

/-- Compiles any polynomial-time `StackBlock (k + 15) 2` decider operating on `(rX = 12, rW = 13)`
with clean remaining registers into a clocked `BinaryMachine.Program` evaluating `f x w` on
`pairPacket x w`. -/
theorem sbCompilePairDecider (k : Nat) (B : StackBlock (k + 15) 2)
    (f : Word → Word → Bool) (C D : Nat)
    (hrun : ∀ x w : Word, ∃ st',
      SB B (fun i : Fin (k + 15) => if i.val = 12 then x else if i.val = 13 then w else [])
        (if f x w then 1 else 0) st' (C * (x.length + w.length + 2) ^ D)) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat),
      ∀ x w : Word,
        BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some (f x w) := by
  let r0 : Fin (k + 15) := ⟨0, by omega⟩
  let r12 : Fin (k + 15) := ⟨12, by omega⟩
  let r13 : Fin (k + 15) := ⟨13, by omega⟩
  let r14 : Fin (k + 15) := ⟨14, by omega⟩
  let W : StackBlock (k + 15) 2 :=
    sbSeq2 (sbUnpackPairTotal (k + 15) r0 r12 r13 r14) B (sbRet 0)
  let ans : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (x, w) => f x w
    | none => false
  have hW : ∀ pkt : Word, ∃ st',
      SB W (fun i : Fin (k + 15) => if i.val = 0 then pkt else [])
        (if ans pkt then 1 else 0) st' ((C + 21) * (pkt.length + 2) ^ (D + 1)) := by
    intro pkt
    let st0 : SBState (k + 15) := fun i => if i.val = 0 then pkt else []
    obtain ⟨st1, eu, hsome, _⟩ := sb_unpackPairTotal
      (mkFin_ne' (by decide : 0 ≠ 12)) (mkFin_ne' (by decide : 0 ≠ 13))
      (mkFin_ne' (by decide : 0 ≠ 14)) (mkFin_ne' (by decide : 12 ≠ 13))
      (mkFin_ne' (by decide : 12 ≠ 14)) (mkFin_ne' (by decide : 13 ≠ 14))
      st0 rfl rfl rfl
    have hst0_pkt : st0 ⟨0, by omega⟩ = pkt := rfl
    cases hup : unpackPairProof pkt with
    | none =>
        change SB (sbUnpackPairTotal (k + 15) r0 r12 r13 r14) st0
          (match unpackPairProof pkt with | some _ => 0 | none => 1) st1 _ at eu
        rw [hup] at eu
        have hans : ans pkt = false := by simp [ans, hup]
        rw [hans]
        refine ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret (0 : Fin 2) st1)) ?_⟩
        have hlin : pkt.length + 2 ≤ (pkt.length + 2) ^ (D + 1) := by
          have := Nat.pow_le_pow_right (show 1 ≤ pkt.length + 2 by omega) (show 1 ≤ D + 1 by omega)
          simpa using this
        have h20 : 20 * pkt.length + 30 ≤ 21 * (pkt.length + 2) ^ (D + 1) := by
          have h20' : 20 * pkt.length + 30 ≤ 21 * (pkt.length + 2) := by omega
          have h21 : 21 * (pkt.length + 2) ≤ 21 * (pkt.length + 2) ^ (D + 1) :=
            Nat.mul_le_mul_left 21 hlin
          omega
        rw [hst0_pkt, Nat.add_mul]
        omega
    | some pr =>
        rcases pr with ⟨x, w⟩
        change SB (sbUnpackPairTotal (k + 15) r0 r12 r13 r14) st0
          (match unpackPairProof pkt with | some _ => 0 | none => 1) st1 _ at eu
        rw [hup] at eu
        have hst1 := hsome x w hup
        have hst1_eq : st1 = fun i : Fin (k + 15) =>
            if i.val = 12 then x else if i.val = 13 then w else [] := by
          rw [hst1]
          funext i
          rcases i with ⟨iv, hiv⟩
          by_cases h0 : iv = 0; · subst h0; simp [sbUpd, st0]
          by_cases h12' : iv = 12; · subst h12'; simp [sbUpd]
          by_cases h13' : iv = 13; · subst h13'; simp [sbUpd]
          simp [sbUpd, st0, h0, h12', h13']
        rw [hst1_eq] at eu
        obtain ⟨st2, eB⟩ := hrun x w
        have hlen : x.length + w.length + 2 ≤ pkt.length + 2 := by
          have := unpackPairProof_lengths hup
          omega
        have hpow : (x.length + w.length + 2) ^ D ≤ (pkt.length + 2) ^ (D + 1) :=
          le_trans (Nat.pow_le_pow_left hlen D) (Nat.pow_le_pow_right (by omega) (Nat.le_succ D))
        have hlin : pkt.length + 2 ≤ (pkt.length + 2) ^ (D + 1) := by
          have := Nat.pow_le_pow_right (show 1 ≤ pkt.length + 2 by omega) (show 1 ≤ D + 1 by omega)
          simpa using this
        have hans : ans pkt = f x w := by simp [ans, hup]
        rw [hans]
        refine ⟨st2, sb_weaken (sb_seq2_0 eu eB) ?_⟩
        have hc : C * (x.length + w.length + 2) ^ D ≤ C * (pkt.length + 2) ^ (D + 1) :=
          Nat.mul_le_mul_left C hpow
        have h20 : 20 * pkt.length + 30 ≤ 21 * (pkt.length + 2) ^ (D + 1) := by
          have h20' : 20 * pkt.length + 30 ≤ 21 * (pkt.length + 2) := by omega
          have h21 : 21 * (pkt.length + 2) ≤ 21 * (pkt.length + 2) ^ (D + 1) :=
            Nat.mul_le_mul_left 21 hlin
          omega
        have hst0_pkt : st0 ⟨0, by omega⟩ = pkt := rfl
        rw [hst0_pkt, Nat.add_mul]
        omega
  obtain ⟨p, ct, kt, hp⟩ := sb_poly (by omega : 0 < k + 15) W ans (C + 21) (D + 1) hW
  refine ⟨p, ct, kt, fun x w => ?_⟩
  have hev := hp (pairPacket x w)
  rw [bmEvaluate_eq_evaluate] at hev
  have hans : ans (pairPacket x w) = f x w := by
    simp [ans, show unpackPairProof (pairPacket x w) = some (x, w) from unpackPairProof_pairProof x w]
  simpa [bmClock, hans] using hev

/-- Compiles any polynomial-time `StackBlock (k + 15) 2` decider operating on `rX = 12` (with all
other registers initially `[]`) into a clocked `BinaryMachine.Program` evaluating `ans x`. -/
theorem sbCompileDecider (k : Nat) (B : StackBlock (k + 15) 2)
    (ans : Word → Bool) (C D : Nat)
    (hrun : ∀ x : Word, ∃ st',
      SB B (fun i : Fin (k + 15) => if i.val = 12 then x else [])
        (if ans x then 1 else 0) st' (C * (x.length + 2) ^ D)) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat),
      ∀ x : Word, BinaryMachine.evaluate p x (bmClock ct kt x) = some (ans x) := by
  let r0 : Fin (k + 15) := ⟨0, by omega⟩
  let r12 : Fin (k + 15) := ⟨12, by omega⟩
  let r14 : Fin (k + 15) := ⟨14, by omega⟩
  let W : StackBlock (k + 15) 2 := sbSeq1 (sbMoveWord (k + 15) r0 r12 r14) B
  have hW : ∀ x : Word, ∃ st',
      SB W (fun i : Fin (k + 15) => if i.val = 0 then x else [])
        (if ans x then 1 else 0) st' ((C + 7) * (x.length + 2) ^ (D + 1)) := by
    intro x
    let st0 : SBState (k + 15) := fun i => if i.val = 0 then x else []
    have emv := sb_moveWord (src := r0) (dst := r12) (scr := r14)
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
      st0 rfl rfl
    have hmv_eq : sbUpd (sbUpd st0 r0 []) r12 (st0 r0) =
        fun i : Fin (k + 15) => if i.val = 12 then x else [] := by
      funext i
      rcases i with ⟨iv, hiv⟩
      by_cases h0 : iv = 0; · subst h0; simp [sbUpd, st0, r0, r12]
      by_cases h12 : iv = 12; · subst h12; simp [sbUpd, st0, r0, r12]
      simp [sbUpd, st0, r0, r12, h0, h12]
    rw [hmv_eq] at emv
    obtain ⟨st', eB⟩ := hrun x
    have h1 : 1 ≤ (x.length + 2) ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : (x.length + 2) ^ D ≤ (x.length + 2) ^ (D + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ D)
    have hlin : x.length + 2 ≤ (x.length + 2) ^ (D + 1) := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ x.length + 2 by omega) (show 1 ≤ D + 1 by omega)
    have h0 : st0 r0 = x := rfl
    have hC : C * (x.length + 2) ^ D ≤ C * (x.length + 2) ^ (D + 1) := Nat.mul_le_mul_left C hpow
    have hst0 : 6 * (st0 r0).length + 4 ≤ 7 * (x.length + 2) ^ (D + 1) := by rw [h0]; omega
    exact ⟨st', sb_weaken (sb_seq1 emv eB) (by rw [Nat.add_mul]; omega)⟩
  obtain ⟨p, ct, kt, hp⟩ := sb_poly (by omega : 0 < k + 15) W ans (C + 7) (D + 1) hW
  exact ⟨p, ct, kt, fun x => by simpa [bmClock, bmEvaluate_eq_evaluate] using hp x⟩

/-- Pushes `|st src|` copies of `false` onto `dst`, restoring `src` (`scr = []`). -/
def sbPushLenZeros (k : Nat) (src dst scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (.loop (sbIfPop src (sbRet 0)
      (sbSeq1 (.push dst false) (sbSeq1 (.push scr false) (sbRet 1)))
      (sbSeq1 (.push dst false) (sbSeq1 (.push scr true) (sbRet 1)))))
    (sbRevInto k scr src)

/-- `SB` specification for `sbPushLenZeros`. -/
theorem sb_pushLenZeros {k : Nat} {src dst scr : Fin k}
    (h12 : src ≠ dst) (h13 : src ≠ scr) (h23 : dst ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbPushLenZeros k src dst scr) st 0
      (sbUpd st dst (List.replicate (st src).length false ++ st dst))
      (7 * (st src).length + 7) := by
  have hloop : ∀ (u : Word) (s0 : SBState k), s0 src = u →
      SB (.loop (sbIfPop src (sbRet 0)
          (sbSeq1 (.push dst false) (sbSeq1 (.push scr false) (sbRet 1)))
          (sbSeq1 (.push dst false) (sbSeq1 (.push scr true) (sbRet 1)))))
        s0 0 (sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate u.length false ++ s0 dst))
          scr (u.reverse ++ s0 scr)) (4 * u.length + 2) := by
    intro u
    induction u with
    | nil =>
        intro s0 hu
        have heq : sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate 0 false ++ s0 dst))
            scr (([] : Word).reverse ++ s0 scr) = s0 := by
          funext i; by_cases h3 : i = scr <;> by_cases h2 : i = dst <;> by_cases h1 : i = src <;>
            simp [sbUpd, h1, h2, h3, hu, h12, h13, h23]
        rw [List.length_nil, heq]
        exact sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s0))
    | cons b tl ih =>
        intro s0 hu
        let s1 := sbUpd s0 src tl
        let s2 := sbUpd s1 dst (false :: s1 dst)
        let s3 := sbUpd s2 scr (b :: s2 scr)
        have hih := ih s3 (by simp [s3, s2, s1, sbUpd, h13, h12])
        have heq : sbUpd (sbUpd (sbUpd s3 src []) dst (List.replicate tl.length false ++ s3 dst))
            scr (tl.reverse ++ s3 scr) =
            sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate (b :: tl).length false ++ s0 dst))
              scr ((b :: tl).reverse ++ s0 scr) := by
          have hrep : List.replicate (tl.length + 1) false =
              List.replicate tl.length false ++ [false] :=
            List.replicate_succ' (n := tl.length) (a := false)
          funext i
          by_cases h3 : i = scr <;> by_cases h2 : i = dst <;> by_cases h1 : i = src <;>
            simp [s3, s2, s1, sbUpd, h1, h2, h3, h12, h13, h23, h12.symm, h13.symm, h23.symm,
              hrep, List.append_assoc]
        rw [heq] at hih
        have hs : SB (sbSeq1 (.push dst false) (sbSeq1 (.push scr b) (sbRet (1 : Fin 2))))
            s1 1 s3 3 :=
          sb_seq1 (sb_push dst false s1) (sb_seq1 (sb_push scr b s2) (sb_ret (1 : Fin 2) s3))
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hu hs) hih) (by simp only [List.length_cons]; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hu hs) hih) (by simp only [List.length_cons]; omega)
  have e1 := hloop (st src) st rfl
  let s1 := sbUpd (sbUpd (sbUpd st src []) dst (List.replicate (st src).length false ++ st dst))
    scr ((st src).reverse ++ st scr)
  have e2 := sb_revInto h13.symm s1
  have heq : sbUpd (sbUpd s1 scr []) src ((s1 scr).reverse ++ s1 src) =
      sbUpd st dst (List.replicate (st src).length false ++ st dst) := by
    funext i
    by_cases h1 : i = src <;> by_cases h2 : i = dst <;> by_cases h3 : i = scr <;>
      simp [s1, sbUpd, h1, h2, h3, h12, h13, h23, h12.symm, h13.symm, h23.symm, hscr]
  have hlen : (s1 scr).length = (st src).length := by simp [s1, hscr]
  have hcomb := sb_seq1 e1 e2
  change SB _ st 0 _ _ at hcomb
  rw [heq, hlen] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Cleans `rA` and `rB`, exiting `0` iff `|st rA| = |st rB|` and `1` otherwise (`rScr = []`). -/
def sbUnaryEqClean (k : Nat) (rA rB rScr : Fin k) : StackBlock k 2 :=
  let step : StackBlock k 2 :=
    sbIfPop rA
      (sbIfPop rB (sbRet 0) (sbSeq1 (.push rScr true) (sbRet 0)) (sbSeq1 (.push rScr true) (sbRet 0)))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  sbSeq1 (.loop step)
    (sbSeq1 (sbClear k rA)
      (sbSeq1 (sbClear k rB)
        (sbIfPop rScr (sbRet 0) (sbRet 1) (sbRet 1))))

/-- `SB` specification for `sbUnaryEqClean`. -/
theorem sb_unaryEqClean {k : Nat} {rA rB rScr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rScr) (h23 : rB ≠ rScr)
    (st : SBState k) (hscr : st rScr = []) :
    SB (sbUnaryEqClean k rA rB rScr) st
      (if (st rA).length == (st rB).length then 0 else 1)
      (sbUpd (sbUpd st rA []) rB [])
      (6 * (st rA).length + 4 * (st rB).length + 14) := by
  let step : StackBlock k 2 :=
    sbIfPop rA
      (sbIfPop rB (sbRet 0) (sbSeq1 (.push rScr true) (sbRet 0)) (sbSeq1 (.push rScr true) (sbRet 0)))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  have hloop : ∀ (u v : Word) (s0 : SBState k), s0 rA = u → s0 rB = v → s0 rScr = [] →
      ∃ s1, SB (.loop step) s0 0 s1 (3 * u.length + 4) ∧
        s1 rScr = (if u.length == v.length then [] else [true]) ∧
        (s1 rA).length ≤ u.length ∧ (s1 rB).length ≤ v.length ∧
        ∀ r, r ≠ rA → r ≠ rB → r ≠ rScr → s1 r = s0 r := by
    intro u
    induction u with
    | nil =>
        intro v s0 hu hv hs
        cases v with
        | nil =>
            refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty hu
              (sb_ifPop_empty hv (sb_ret (0 : Fin 2) s0)))) (by omega), ?_⟩
            simp [hu, hv, hs]
        | cons b vs =>
            let s1 := sbUpd (sbUpd s0 rB vs) rScr [true]
            have hp : SB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbUpd s0 rB vs) 0 s1 2 := by
              have hp0 := sb_push rScr true (sbUpd s0 rB vs)
              have hs_eq : sbUpd (sbUpd s0 rB vs) rScr (true :: sbUpd s0 rB vs rScr) = s1 := by
                simp [s1, hs, h23.symm]
              rw [hs_eq] at hp0
              exact sb_seq1 hp0 (sb_ret (0 : Fin 2) s1)
            have hbi : SB (sbIfPop rB (sbRet (0 : Fin 2))
                (sbSeq1 (.push rScr true) (sbRet 0)) (sbSeq1 (.push rScr true) (sbRet 0))) s0 0 s1 3 := by
              cases b
              · exact sb_ifPop_false hv hp
              · exact sb_ifPop_true hv hp
            refine ⟨s1, sb_weaken (sb_loop_exit (sb_ifPop_empty hu hbi)) (by omega), ?_⟩
            refine ⟨by simp [s1], by simp [s1, hu, h12, h13.symm],
              by simp [s1, h23.symm], fun r ha hb hc => by simp [s1, hb, hc]⟩
    | cons a us ih =>
        intro v s0 hu hv hs
        cases v with
        | nil =>
            let s1 := sbUpd (sbUpd s0 rA us) rScr [true]
            have hp : SB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbUpd s0 rA us) 0 s1 2 := by
              have hp0 := sb_push rScr true (sbUpd s0 rA us)
              have hs_eq : sbUpd (sbUpd s0 rA us) rScr (true :: sbUpd s0 rA us rScr) = s1 := by
                simp [s1, hs, h13.symm]
              rw [hs_eq] at hp0
              exact sb_seq1 hp0 (sb_ret (0 : Fin 2) s1)
            have hbi : SB (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbRet 1) (sbRet 1))
                (sbUpd s0 rA us) 0 s1 3 := sb_ifPop_empty (by simp [hv, h12.symm]) hp
            have hstep : SB step s0 0 s1 4 := by
              cases a
              · exact sb_ifPop_false hu hbi
              · exact sb_ifPop_true hu hbi
            refine ⟨s1, sb_weaken (sb_loop_exit hstep) (by simp), ?_⟩
            refine ⟨by simp [s1], by simp [s1, h13],
              by simp [s1, hv, h12.symm, h23.symm], fun r ha hb hc => by simp [s1, ha, hc]⟩
        | cons b vs =>
            let s1 := sbUpd (sbUpd s0 rA us) rB vs
            have hstep : SB step s0 1 s1 3 := by
              have hbi : SB (sbIfPop rB (sbSeq1 (.push rScr true) (sbRet (0 : Fin 2))) (sbRet 1) (sbRet 1))
                  (sbUpd s0 rA us) 1 s1 2 := by
                cases b
                · exact sb_ifPop_false (by simp [hv, h12.symm]) (sb_ret 1 _)
                · exact sb_ifPop_true (by simp [hv, h12.symm]) (sb_ret 1 _)
              cases a
              · exact sb_ifPop_false hu hbi
              · exact sb_ifPop_true hu hbi
            obtain ⟨s2, hl2, hs2, ha2, hb2, hpres⟩ :=
              ih vs s1 (by simp [s1, h12.symm]) (by simp [s1]) (by simp [s1, hs, h13.symm, h23.symm])
            refine ⟨s2, sb_weaken (sb_loop_step hstep hl2) (by simp; omega), ?_⟩
            refine ⟨?_, by simp at ha2 ⊢; omega, by simp at hb2 ⊢; omega,
              fun r ha hb hc => by rw [hpres r ha hb hc]; simp [s1, ha, hb]⟩
            simpa using hs2
  obtain ⟨s1, hl1, hs1, ha1, hb1, hpres⟩ := hloop (st rA) (st rB) st rfl rfl hscr
  have ecA := sb_clear rA s1
  let s2 := sbUpd s1 rA []
  have ecB := sb_clear rB s2
  let s3 := sbUpd s2 rB []
  have hs3scr : s3 rScr = if (st rA).length == (st rB).length then [] else [true] := by
    simp [s3, s2, hs1, h13.symm, h23.symm]
  have hs3_final : sbUpd s3 rScr [] = sbUpd (sbUpd st rA []) rB [] := by
    funext r
    by_cases ha : r = rA <;> by_cases hb : r = rB <;> by_cases hc : r = rScr
    · exact absurd (ha.symm.trans hb) h12
    · exact absurd (ha.symm.trans hb) h12
    · exact absurd (ha.symm.trans hc) h13
    · subst ha; simp [s3, s2, sbUpd, h12]
    · exact absurd (hb.symm.trans hc) h23
    · subst hb; simp [s3, s2, sbUpd]
    · subst hc; simp [s3, sbUpd, h13.symm, h23.symm, hscr]
    · dsimp [s3, s2]
      rw [sbUpd_ne _ hc, sbUpd_ne _ hb, sbUpd_ne _ ha, hpres r ha hb hc,
        sbUpd_ne _ hb, sbUpd_ne _ ha]
  have ecScr : SB (sbIfPop rScr (sbRet (0 : Fin 2)) (sbRet 1) (sbRet 1)) s3
      (if (st rA).length == (st rB).length then 0 else 1) (sbUpd (sbUpd st rA []) rB []) 2 := by
    by_cases heq : ((st rA).length == (st rB).length) = true
    · have hs3scr' : s3 rScr = [] := by simp [hs3scr, heq]
      have hs3_eq : s3 = sbUpd (sbUpd st rA []) rB [] := by
        rw [← hs3_final]
        funext i
        by_cases hi : i = rScr
        · subst hi; simp [sbUpd, hs3scr']
        · exact (sbUpd_ne s3 hi []).symm
      simpa [heq, hs3_eq] using sb_ifPop_empty hs3scr' (sb_ret (0 : Fin 2) s3)
    · simp only [heq] at hs3scr ⊢
      simpa [hs3_final] using sb_ifPop_true hs3scr (sb_ret (1 : Fin 2) _)
  have hs2B : (s2 rB).length ≤ (st rB).length := by simpa [s2, sbUpd, h12.symm] using hb1
  have htot := sb_seq1 hl1 (sb_seq1 ecA (sb_seq1 ecB ecScr))
  exact sb_weaken htot (by omega)

private theorem sb_reg_ne_of_val {k : Nat} {a b : Fin k} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-- Checks either `|st rW| ≤ c * (|st rX| + 1)^deg` (`leMode = true`) or
`|st rW| = c * (|st rX| + 1)^deg` (`leMode = false`), preserving `st` completely (`0` iff true). -/
def sbCheckPolyLen (leMode : Bool) (k c deg : Nat)
    (rX rW rOut1 rOut2 rBase rPow rScr1 rScr2 : Fin k) : StackBlock k 2 :=
  sbSeq1 (sbPolyP k c deg 1 rX rOut1 rBase rPow rScr1 rScr2)
    (sbSeq1 (sbPushLenOnes k rW rOut2 rScr1)
      (if leMode then sbUnaryLeClean k rOut2 rOut1 rScr1 else sbUnaryEqClean k rOut2 rOut1 rScr1))

/-- Polynomial-step `SB` specification for `sbCheckPolyLen`: returns `0` iff the target length
condition holds and `1` otherwise, restoring all scratch registers to `[]`. -/
theorem sb_checkPolyLen (leMode : Bool) (k c deg : Nat)
    {rX rW rOut1 rOut2 rBase rPow rScr1 rScr2 : Fin k}
    (hnodup : ([rX, rW, rOut1, rOut2, rBase, rPow, rScr1, rScr2].map Fin.val).Nodup) :
    ∃ C D : Nat, ∀ (st : SBState k),
      st rOut1 = [] → st rOut2 = [] → st rBase = [] → st rPow = [] →
      st rScr1 = [] → st rScr2 = [] →
      SB (sbCheckPolyLen leMode k c deg rX rW rOut1 rOut2 rBase rPow rScr1 rScr2) st
        (if (if leMode then decide ((st rW).length ≤ c * ((st rX).length + 1) ^ deg)
             else decide ((st rW).length = c * ((st rX).length + 1) ^ deg))
         then 0 else 1)
        st (C * ((st rX).length + (st rW).length + 2) ^ D) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨_, hXO1, hXO2, hXBa, hXPw, hXS1, hXS2⟩,
    ⟨hWO1, hWO2, hWBa, hWPw, hWS1, hWS2⟩, ⟨hO1O2, hO1Ba, hO1Pw, hO1S1, hO1S2⟩,
    ⟨hO2Ba, hO2Pw, hO2S1, hO2S2⟩, ⟨hBaPw, hBaS1, hBaS2⟩, ⟨hPwS1, hPwS2⟩, hS1S2⟩
  obtain ⟨Cp, Dp, hPoly⟩ := sb_polyP_poly (k := k) c deg 1 (by omega)
    (rX := rX) (rOut := rOut1) (rBase := rBase) (rPow := rPow) (rScr1 := rScr1) (rScr2 := rScr2)
    (sb_reg_ne_of_val hXO1) (sb_reg_ne_of_val hXBa) (sb_reg_ne_of_val hXPw)
    (sb_reg_ne_of_val hXS1) (sb_reg_ne_of_val hXS2) (sb_reg_ne_of_val hO1Ba)
    (sb_reg_ne_of_val hO1Pw) (sb_reg_ne_of_val hO1S1) (sb_reg_ne_of_val hO1S2)
    (sb_reg_ne_of_val hBaPw) (sb_reg_ne_of_val hBaS1) (sb_reg_ne_of_val hBaS2)
    (sb_reg_ne_of_val hPwS1) (sb_reg_ne_of_val hPwS2) (sb_reg_ne_of_val hS1S2)
  let K := max Dp (max deg 1)
  refine ⟨Cp + 10 * c + 20, K, fun st h1 h2 h3 h4 h5 h6 => ?_⟩
  have e1 := hPoly st h1 h3 h4 h5 h6
  let B := c * ((st rX).length + 1) ^ deg
  let s1 := sbUpd st rOut1 (List.replicate B true)
  have hS1_w : s1 rW = st rW := sbUpd_ne st (sb_reg_ne_of_val hWO1) _
  have hS1_s1 : s1 rScr1 = [] := by
    dsimp [s1]; rw [sbUpd_ne st (Ne.symm (sb_reg_ne_of_val hO1S1)) _, h5]
  have e2 := sb_pushLenOnes (sb_reg_ne_of_val hWO2) (sb_reg_ne_of_val hWS1)
    (sb_reg_ne_of_val hO2S1) s1 hS1_s1
  rw [hS1_w] at e2
  let s2 := sbUpd s1 rOut2 (List.replicate (st rW).length true ++ s1 rOut2)
  have hS2_o1 : s2 rOut1 = List.replicate B true := by
    dsimp [s2]; rw [sbUpd_ne s1 (sb_reg_ne_of_val hO1O2) _]; simp [s1]
  have hS2_o2 : s2 rOut2 = List.replicate (st rW).length true := by
    have hs1_2 : s1 rOut2 = [] := by
      dsimp [s1]; rw [sbUpd_ne st (Ne.symm (sb_reg_ne_of_val hO1O2)) _, h2]
    simp [s2, hs1_2]
  have hS2_s1 : s2 rScr1 = [] := by
    dsimp [s2]; rw [sbUpd_ne s1 (Ne.symm (sb_reg_ne_of_val hO2S1)) _, hS1_s1]
  have hS2_clr : sbUpd (sbUpd s2 rOut2 []) rOut1 [] = st := by
    funext i
    by_cases hi1 : i = rOut1; · subst hi1; simp [sbUpd, h1]
    by_cases hi2 : i = rOut2; · subst hi2; simp [sbUpd, h2]
    simp [s2, s1, sbUpd, hi1, hi2]
  let m := (st rX).length + (st rW).length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h1K : 1 ≤ m ^ K := Nat.one_le_pow _ _ hm
  have hm1 : (st rX).length + 1 ≤ m := by dsimp [m]; omega
  have hm_pow : m ≤ m ^ K := by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ K by dsimp [K]; omega)
  have hB_bd : B ≤ c * m ^ K := Nat.mul_le_mul_left c (le_trans (Nat.pow_le_pow_left hm1 deg)
    (Nat.pow_le_pow_right hm (le_trans (le_max_left deg 1) (le_max_right Dp _))))
  have hw_bd : (st rW).length ≤ m ^ K := le_trans (by dsimp [m]; omega) hm_pow
  have hP_bd : Cp * ((st rX).length + 1) ^ Dp ≤ Cp * m ^ K :=
    Nat.mul_le_mul_left Cp (le_trans (Nat.pow_le_pow_left hm1 Dp)
      (Nat.pow_le_pow_right hm (le_max_left _ _)))
  have hc_K : (Cp + 10 * c + 20) * m ^ K = Cp * m ^ K + 10 * (c * m ^ K) + 20 * m ^ K := by ring
  cases leMode with
  | true =>
      have e3 := sb_unaryLeClean (Ne.symm (sb_reg_ne_of_val hO1O2))
        (sb_reg_ne_of_val hO2S1) (sb_reg_ne_of_val hO1S1) s2 hS2_s1
      rw [hS2_o2, hS2_o1, hS2_clr] at e3
      simp only [List.length_replicate] at e3
      have htot := sb_seq1 e1 (sb_seq1 e2 e3)
      refine sb_weaken (by simpa [sbCheckPolyLen, B] using htot) ?_
      change Cp * ((st rX).length + 1) ^ Dp + (7 * (st rW).length + 7 + (6 * (st rW).length + 4 * B + 14)) ≤
        (Cp + 10 * c + 20) * m ^ K
      rw [hc_K]; omega
  | false =>
      have e3 := sb_unaryEqClean (Ne.symm (sb_reg_ne_of_val hO1O2))
        (sb_reg_ne_of_val hO2S1) (sb_reg_ne_of_val hO1S1) s2 hS2_s1
      rw [hS2_o2, hS2_o1, hS2_clr] at e3
      simp only [List.length_replicate] at e3
      have htot := sb_seq1 e1 (sb_seq1 e2 e3)
      refine sb_weaken (by simpa [sbCheckPolyLen, B] using htot) ?_
      change Cp * ((st rX).length + 1) ^ Dp + (7 * (st rW).length + 7 + (6 * (st rW).length + 4 * B + 14)) ≤
        (Cp + 10 * c + 20) * m ^ K
      rw [hc_K]; omega

/-- Packs `pairPacket (st rA) (st rB)` into empty `rArg`, evaluates `p` with clock `bmClock ct kt`,
clears `rArg`, and exits `0` iff `evaluate = some true` (and `1` otherwise), preserving `st`. -/
def sbCallPairBM (p : BinaryMachine.Program) (ct kt k : Nat)
    (rA rB rArg rScr : Fin (k + 12)) : StackBlock (k + 12) 2 :=
  sbSeq1 (sbPackPair (k + 12) rA rB rArg rScr)
    (sbSeq3 (sbRunClockedBM p ct kt k rArg)
      (sbSeq1 (sbClear (k + 12) rArg) (sbRet 0))
      (sbSeq1 (sbClear (k + 12) rArg) (sbRet 1))
      (sbSeq1 (sbClear (k + 12) rArg) (sbRet 1)))

/-- Polynomial-step `SB` specification for `sbCallPairBM`. -/
theorem sb_callPairBM (p : BinaryMachine.Program) (ct kt k : Nat)
    {rA rB rArg rScr : Fin (k + 12)} (hrArg : 12 ≤ rArg.val)
    (hnodup : ([rA, rB, rArg, rScr].map Fin.val).Nodup) :
    ∃ C D : Nat, ∀ (st : SBState (k + 12)),
      (∀ r : Fin (k + 12), r.val < 12 → st r = []) →
      st rArg = [] → st rScr = [] →
      SB (sbCallPairBM p ct kt k rA rB rArg rScr) st
        (if decide (BinaryMachine.evaluate p (pairPacket (st rA) (st rB))
              (bmClock ct kt (pairPacket (st rA) (st rB))) = some true)
         then 0 else 1)
        st (C * ((st rA).length + (st rB).length + 2) ^ D) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨_, hAAr, hAS⟩, ⟨hBAr, hBS⟩, hArS⟩
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly p ct kt k rArg hrArg
  refine ⟨Cd * 2 ^ Dd + 20, max Dd 1, fun st h0 hAr hS => ?_⟩
  have epack := sb_packPair (sb_reg_ne_of_val hAAr) (sb_reg_ne_of_val hAS)
    (sb_reg_ne_of_val hBAr) (sb_reg_ne_of_val hBS) (sb_reg_ne_of_val hArS) st hS
  let s1 := sbUpd st rArg (pairPacket (st rA) (st rB))
  have hs1_eq : sbUpd st rArg (pairProof (st rA) (st rB) ++ st rArg) = s1 := by
    simp [s1, hAr, pairPacket]
  rw [hs1_eq] at epack
  have hs1_0 : ∀ r : Fin (k + 12), r.val < 12 → s1 r = [] := fun r hr => by
    have hne : r ≠ rArg := sb_reg_ne_of_val (by omega)
    simp [s1, hne, h0 r hr]
  have ebm := hBM s1 hs1_0
  have hs1_arg : s1 rArg = pairPacket (st rA) (st rB) := by simp [s1]
  rw [hs1_arg] at ebm
  have eclr := sb_clear rArg s1
  have hs_clr : sbUpd s1 rArg [] = st := by
    funext r; by_cases hr : r = rArg
    · subst hr; simp [sbUpd, hAr]
    · simp [s1, sbUpd, hr]
  rw [hs_clr] at eclr
  let m := (st rA).length + (st rB).length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hD : 1 ≤ max Dd 1 := le_max_right _ _
  have hm_bd : m ≤ m ^ max Dd 1 := by
    simpa using Nat.pow_le_pow_right hm hD
  have h1_bd : 1 ≤ m ^ max Dd 1 := Nat.one_le_pow _ _ hm
  have hpp : (pairPacket (st rA) (st rB)).length + 2 ≤ 2 * m := by
    rw [pairPacket_length]; dsimp [m]; omega
  have hcd_bd : Cd * ((pairPacket (st rA) (st rB)).length + 2) ^ Dd ≤
      Cd * 2 ^ Dd * m ^ max Dd 1 := by
    have hp1 := Nat.pow_le_pow_left hpp Dd
    rw [Nat.mul_pow] at hp1
    have hp2 := Nat.pow_le_pow_right hm (le_max_left Dd 1)
    have hp3 := Nat.mul_le_mul_left Cd (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
    simpa [Nat.mul_assoc] using hp3
  have hC_eq : (Cd * 2 ^ Dd + 20) * m ^ max Dd 1 = Cd * 2 ^ Dd * m ^ max Dd 1 + 20 * m ^ max Dd 1 := by
    ring
  have htail : (14 * (st rA).length + 7 * (st rB).length + 20) +
      (Cd * ((pairPacket (st rA) (st rB)).length + 2) ^ Dd + ((2 * (s1 rArg).length + 2) + 1)) ≤
      (Cd * 2 ^ Dd + 20) * m ^ max Dd 1 := by
    rw [hs1_arg, pairPacket_length] at *
    have h4 : 18 * (st rA).length + 9 * (st rB).length + 25 ≤ 20 * m := by dsimp [m]; omega
    rw [hC_eq]; omega
  unfold sbCallPairBM
  cases hev : BinaryMachine.evaluate p (pairPacket (st rA) (st rB))
      (bmClock ct kt (pairPacket (st rA) (st rB))) with
  | none =>
      rw [hev] at ebm
      simpa [bmClock] using sb_weaken (sb_seq1 epack (sb_seq3_2 ebm (sb_seq1 eclr (sb_ret (1 : Fin 2) st)))) htail
  | some b =>
      cases b
      · rw [hev] at ebm
        simpa [bmClock] using sb_weaken (sb_seq1 epack (sb_seq3_1 ebm (sb_seq1 eclr (sb_ret (1 : Fin 2) st)))) htail
      · rw [hev] at ebm
        simpa [bmClock] using sb_weaken (sb_seq1 epack (sb_seq3_0 ebm (sb_seq1 eclr (sb_ret (0 : Fin 2) st)))) htail

end Gadgets

/-! ## Section 3: Containment Lattice, Closure Properties, and `SOUP = OUP ∩ co-OUP` -/

section ContainmentAndClosures

private theorem sb_fin_ne {k : Nat} {a b : Fin k} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-- Every uniformly clocked polynomial-time language belongs to `InBM_OUP` (`P ⊆ OUP`). -/
theorem inBM_P_Clocked_implies_inBM_OUP {L : Word → Bool} (h : InBM_P_Clocked L) :
    InBM_OUP L := by
  rcases h with ⟨p, ct, kt, hp⟩
  let rX : Fin 15 := ⟨12, by omega⟩
  let rW : Fin 15 := ⟨13, by omega⟩
  let dec : StackBlock 15 2 :=
    sbIfPop rW (sbSeq3 (sbRunClockedBM p ct kt 3 rX) (sbRet 1) (sbRet 0) (sbRet 0))
      (sbRet 0) (sbRet 0)
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly p ct kt 3 rX (by simp [rX])
  have hdec : ∃ C D : Nat, ∀ x w : Word, ∃ st',
      SB dec (fun i : Fin 15 => if i.val = 12 then x else if i.val = 13 then w else [])
        (if (L x && decide (w.length == 0)) then 1 else 0) st' (C * (x.length + w.length + 2) ^ D) := by
    refine ⟨Cd + 3, max Dd 1, fun x w => ?_⟩
    cases w with
    | nil =>
        let st0 : SBState 15 := fun i => if i.val = 12 then x else if i.val = 13 then [] else []
        have hrw : st0 rW = [] := by simp [st0, rW]
        have ebm := hBM st0 (fun r hr => by
          have h12 : r.val ≠ 12 := by omega
          simp [st0, h12])
        have hrx : st0 rX = x := by simp [st0, rX]
        have hev := hp x
        rw [hrx, hev] at ebm
        have hlen_bd : Cd * (x.length + 2) ^ Dd + 2 ≤
            (Cd + 3) * (x.length + ([] : Word).length + 2) ^ max Dd 1 := by
          have hp1 : (x.length + 2) ^ Dd ≤ (x.length + ([] : Word).length + 2) ^ max Dd 1 :=
            le_trans (Nat.pow_le_pow_left (by simp) _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          have hc1 : Cd * (x.length + 2) ^ Dd ≤ Cd * (x.length + ([] : Word).length + 2) ^ max Dd 1 :=
            Nat.mul_le_mul_left Cd hp1
          have hc2 : 2 ≤ 3 * (x.length + ([] : Word).length + 2) ^ max Dd 1 := by
            have h1' : 1 ≤ (x.length + ([] : Word).length + 2) ^ max Dd 1 := Nat.one_le_pow _ _ (by omega)
            omega
          rw [Nat.add_mul]; omega
        cases hLx : L x with
        | false =>
            rw [hLx] at ebm
            refine ⟨st0, sb_weaken (sb_ifPop_empty hrw (sb_seq3_1 ebm (sb_ret 0 st0))) (by omega)⟩
        | true =>
            rw [hLx] at ebm
            refine ⟨st0, sb_weaken (sb_ifPop_empty hrw (sb_seq3_0 ebm (sb_ret 1 st0))) (by omega)⟩
    | cons b tl =>
        let st0 : SBState 15 := fun i => if i.val = 12 then x else if i.val = 13 then b :: tl else []
        have hrw : st0 rW = b :: tl := by simp [st0, rW]
        refine ⟨sbUpd st0 rW tl, ?_⟩
        have h1' : 1 ≤ (x.length + (b :: tl).length + 2) ^ max Dd 1 :=
          Nat.one_le_pow _ _ (by omega)
        have hbd : 1 + 1 ≤ (Cd + 3) * (x.length + (b :: tl).length + 2) ^ max Dd 1 := by
          rw [Nat.add_mul]; omega
        cases b
        · simpa [dec] using sb_weaken (sb_ifPop_false hrw (sb_ret 0 _)) hbd
        · simpa [dec] using sb_weaken (sb_ifPop_true hrw (sb_ret 0 _)) hbd
  rcases hdec with ⟨C, D, hdec⟩
  obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 0 dec
    (fun x w => L x && decide (w.length == 0)) C D hdec
  refine ⟨p_out, 0, 0, ct_o, kt_o, fun n => ⟨[], by simp, fun x _ => ⟨?_, ?_⟩⟩⟩
  · intro hLx
    refine ⟨by simpa [hLx] using hspec x [], fun w' hw' hne => ?_⟩
    exfalso; apply hne; exact List.eq_nil_of_length_eq_zero (by simpa using hw')
  · intro hLf w' hw'
    simpa [hLf] using hspec x w'

/-- Every language in `InBM_OUP` belongs to `InBM_UP` (`OUP ⊆ UP`). -/
theorem inBM_OUP_implies_inBM_UP {L : Word → Bool} (h : InBM_OUP L) : InBM_UP L := by
  rcases h with ⟨p, cw, kw, ct, kt, hOUP⟩
  refine ⟨p, cw, kw, ct, kt, fun x => ?_⟩
  obtain ⟨w, hw, hspec⟩ := hOUP x.length
  exact ⟨fun hx => ⟨w, hw, (hspec x rfl).1 hx⟩, (hspec x rfl).2⟩

/-- Every language in `InBM_P_Clocked` belongs to `InBM_UP` (`P ⊆ UP`). -/
theorem inBM_P_Clocked_implies_inBM_UP {L : Word → Bool} (h : InBM_P_Clocked L) : InBM_UP L :=
  inBM_OUP_implies_inBM_UP (inBM_P_Clocked_implies_inBM_OUP h)

/-- Every promise problem in `InBM_prOUP` belongs to `InBM_prUP` (`prOUP ⊆ prUP`). -/
theorem inBM_prOUP_implies_inBM_prUP {O_yes O_no : Word → Bool} (h : InBM_prOUP O_yes O_no) :
    InBM_prUP O_yes O_no := by
  rcases h with ⟨hdisj, p, cw, kw, ct, kt, hOUP⟩
  refine ⟨hdisj, p, cw, kw, ct, kt, fun q => ?_⟩
  obtain ⟨w, hw, hspec⟩ := hOUP q.length
  exact ⟨fun hq => ⟨w, hw, (hspec q rfl).1 hq⟩, (hspec q rfl).2⟩

/-- Every language in `InBM_OUP` belongs to `InBM_ONP` (`OUP ⊆ ONP`). -/
theorem inBM_OUP_implies_inBM_ONP {L : Word → Bool} (h : InBM_OUP L) : InBM_ONP L := by
  rcases h with ⟨p, cw, kw, ct, kt, hOUP⟩
  exact ⟨p, cw, kw, ct, kt, fun n =>
    let ⟨w, hw, hspec⟩ := hOUP n
    ⟨w, hw, fun x hx => ⟨fun hxT => ((hspec x hx).1 hxT).1, (hspec x hx).2⟩⟩⟩

/-- Every promise problem in `InBM_prOUP` belongs to `InBM_prONP` (`prOUP ⊆ prONP`). -/
theorem inBM_prOUP_implies_inBM_prONP {O_yes O_no : Word → Bool} (h : InBM_prOUP O_yes O_no) :
    InBM_prONP O_yes O_no := by
  rcases h with ⟨hdisj, p, cw, kw, ct, kt, hOUP⟩
  exact ⟨hdisj, p, cw, kw, ct, kt, fun m =>
    let ⟨w, hw, hspec⟩ := hOUP m
    ⟨w, hw, fun q hq => ⟨fun hqT => ((hspec q hq).1 hqT).1, (hspec q hq).2⟩⟩⟩

/-- Full oblivious lattice embedding of `InBM_OUP`: `OUP ⊆ ONP ∩ OM ∩ OMIN ∩ O_2^p ∩ OMA ⊆ P/poly`. -/
theorem inBM_OUP_implies_om_lattice {L : Word → Bool} (h : InBM_OUP L) :
    InBM_ONP L ∧ InBM_OM L ∧ InBM_OMIN L ∧ InBM_O2P_Uniform L ∧ InBM_OMA L ∧ InPPoly L := by
  have hONP := inBM_OUP_implies_inBM_ONP h
  have u := uniform_bm_om_inclusion_lattice L
  have hOM := u.2.1 hONP
  have hOMA := u.2.2.1 hONP
  have hOM_rest := u.2.2.2.1 hOM
  exact ⟨hONP, hOM, hOM_rest.1, hOM_rest.2.1, hOMA, hOM_rest.2.2⟩

/-- Every promise problem in `InBM_prOUP` belongs to `InBM_prOMA` (`prOUP ⊆ prOMA`). -/
theorem inBM_prOUP_implies_inBM_prOMA {O_yes O_no : Word → Bool} (h : InBM_prOUP O_yes O_no) :
    InBM_prOMA O_yes O_no :=
  inBM_prONP_implies_inBM_prOMA (inBM_prOUP_implies_inBM_prONP h)

/-- Closure of `InBM_OUP` under intersection (`L₁ && L₂`): pairs witnesses `(w₁, w₂)` via
`pairPacket` and checks both length bounds and both verifiers in `StackBlock`. -/
theorem inBM_OUP_and {L₁ L₂ : Word → Bool} (h₁ : InBM_OUP L₁) (h₂ : InBM_OUP L₂) :
    InBM_OUP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨p₁, c₁, k₁, ct₁, kt₁, hO₁⟩
  rcases h₂ with ⟨p₂, c₂, k₂, ct₂, kt₂, hO₂⟩
  let rX : Fin 26 := ⟨12, by omega⟩
  let rW : Fin 26 := ⟨13, by omega⟩
  let rW1 : Fin 26 := ⟨14, by omega⟩
  let rW2 : Fin 26 := ⟨15, by omega⟩
  let rArg : Fin 26 := ⟨16, by omega⟩
  let rO1 : Fin 26 := ⟨17, by omega⟩
  let rO2 : Fin 26 := ⟨18, by omega⟩
  let rBa : Fin 26 := ⟨19, by omega⟩
  let rPw : Fin 26 := ⟨20, by omega⟩
  let rS1 : Fin 26 := ⟨21, by omega⟩
  let rS2 : Fin 26 := ⟨22, by omega⟩
  let chk1 := sbCheckPolyLen true 26 c₁ k₁ rX rW1 rO1 rO2 rBa rPw rS1 rS2
  let chk2 := sbCheckPolyLen true 26 c₂ k₂ rX rW2 rO1 rO2 rBa rPw rS1 rS2
  let cal1 := sbCallPairBM p₁ ct₁ kt₁ 14 rX rW1 rArg rS1
  let cal2 := sbCallPairBM p₂ ct₂ kt₂ 14 rX rW2 rArg rS1
  let body : StackBlock 26 2 :=
    sbSeq2 (sbUnpackPairTotal 26 rW rW1 rW2 rS1)
      (sbSeq2 chk1 (sbSeq2 chk2 (sbSeq2 cal1 (sbSeq2 cal2 (sbRet 1) (sbRet 0)) (sbRet 0))
        (sbRet 0)) (sbRet 0)) (sbRet 0)
  let okLen (x w1 w2 : Word) : Bool :=
    decide (w1.length ≤ c₁ * (x.length + 1) ^ k₁) && decide (w2.length ≤ c₂ * (x.length + 1) ^ k₂)
  let okEval (x w1 w2 : Word) : Bool :=
    decide (BinaryMachine.evaluate p₁ (pairPacket x w1) (bmClock ct₁ kt₁ (pairPacket x w1)) =
      some true) &&
    decide (BinaryMachine.evaluate p₂ (pairPacket x w2) (bmClock ct₂ kt₂ (pairPacket x w2)) =
      some true)
  let ansFn (x w : Word) : Bool :=
    match unpackPairProof w with
    | some (w1, w2) => okLen x w1 w2 && okEval x w1 w2
    | none => false
  obtain ⟨C1, D1, hC1⟩ := sb_checkPolyLen true 26 c₁ k₁ (rX := rX) (rW := rW1)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨C2, D2, hC2⟩ := sb_checkPolyLen true 26 c₂ k₂ (rX := rX) (rW := rW2)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨Ca1, Da1, hCa1⟩ := sb_callPairBM p₁ ct₁ kt₁ 14
    (rA := rX) (rB := rW1) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨Ca2, Da2, hCa2⟩ := sb_callPairBM p₂ ct₂ kt₂ 14
    (rA := rX) (rB := rW2) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  let Dtot := max (max D1 D2) (max Da1 (max Da2 1))
  let Ctot := C1 + C2 + Ca1 + Ca2 + 25
  have hbody : ∀ x w : Word, ∃ st',
      SB body (fun i : Fin 26 => if i.val = 12 then x else if i.val = 13 then w else [])
        (if ansFn x w then 1 else 0) st' (Ctot * (x.length + w.length + 2) ^ Dtot) := by
    intro x w
    let st0 : SBState 26 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
    obtain ⟨st1, eu, hsome, hnone⟩ := sb_unpackPairTotal (k := 26) (pkt := rW) (rU := rW1)
      (rV := rW2) (rScr := rS1) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
      (sb_fin_ne (by decide)) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
      (sb_fin_ne (by decide)) st0 rfl rfl rfl
    have hm : 1 ≤ x.length + w.length + 2 := by omega
    have h1D : 1 ≤ (x.length + w.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
    have hmD : x.length + w.length + 2 ≤ (x.length + w.length + 2) ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    cases hup : unpackPairProof w with
    | none =>
        have hst0_w : st0 rW = w := rfl
        rw [hst0_w, hup] at eu
        have hf : ansFn x w = false := by simp [ansFn, hup]
        rw [hf]
        refine ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret 0 st1)) ?_⟩
        have : 20 * w.length + 31 ≤ 25 * (x.length + w.length + 2) ^ Dtot := by omega
        dsimp [Ctot]; rw [Nat.add_mul]; omega
    | some ww =>
        rcases ww with ⟨w1, w2⟩
        have hst0_w : st0 rW = w := rfl
        rw [hst0_w, hup] at eu
        have hst1 := hsome w1 w2 hup
        have hlen := unpackPairProof_lengths (by simpa [hst0_w] using hup)
        have hst1_cl : ∀ r : Fin 26, r.val < 12 → st1 r = [] := fun r hr => by
          rw [hst1]
          have hne14 : r ≠ 14 := sb_fin_ne (by simp; omega)
          have hne15 : r ≠ 15 := sb_fin_ne (by simp; omega)
          simp [sbUpd, st0, rW, rW1, rW2, hne14, hne15,
            show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
        have hst1_x : st1 rX = x := by rw [hst1]; simp [sbUpd, st0, rX, rW, rW1, rW2]
        have hst1_w1 : st1 rW1 = w1 := by rw [hst1]; simp [sbUpd, rW1, rW2]
        have hst1_w2 : st1 rW2 = w2 := by rw [hst1]; simp [sbUpd, rW2]
        have hst1_m : ∀ r : Fin 26, 16 ≤ r.val → r.val ≤ 22 → st1 r = [] := fun r h1 h2 => by
          rw [hst1]
          have hn12 : r.val ≠ 12 := by omega
          have hn13 : r.val ≠ 13 := by omega
          have hn14 : r ≠ 14 := sb_fin_ne (by simp; omega)
          have hn15 : r ≠ 15 := sb_fin_ne (by simp; omega)
          simp [sbUpd, st0, rW, rW1, rW2, hn12, hn13, hn14, hn15]
        have eC1 := hC1 st1 (hst1_m rO1 (by decide) (by decide)) (hst1_m rO2 (by decide) (by decide))
          (hst1_m rBa (by decide) (by decide)) (hst1_m rPw (by decide) (by decide))
          (hst1_m rS1 (by decide) (by decide)) (hst1_m rS2 (by decide) (by decide))
        have eC2 := hC2 st1 (hst1_m rO1 (by decide) (by decide)) (hst1_m rO2 (by decide) (by decide))
          (hst1_m rBa (by decide) (by decide)) (hst1_m rPw (by decide) (by decide))
          (hst1_m rS1 (by decide) (by decide)) (hst1_m rS2 (by decide) (by decide))
        have eA1 := hCa1 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
        have eA2 := hCa2 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
        rw [hst1_x, hst1_w1] at eC1 eA1
        rw [hst1_x, hst1_w2] at eC2 eA2
        have hb1 : x.length + w1.length + 2 ≤ x.length + w.length + 2 := by omega
        have hb2 : x.length + w2.length + 2 ≤ x.length + w.length + 2 := by omega
        have bdC1 : C1 * (x.length + w1.length + 2) ^ D1 ≤ C1 * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left C1 (le_trans (Nat.pow_le_pow_left hb1 D1)
            (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _) (le_max_left _ _))))
        have bdC2 : C2 * (x.length + w2.length + 2) ^ D2 ≤ C2 * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left C2 (le_trans (Nat.pow_le_pow_left hb2 D2)
            (Nat.pow_le_pow_right hm (le_trans (le_max_right _ _) (le_max_left _ _))))
        have bdA1 : Ca1 * (x.length + w1.length + 2) ^ Da1 ≤ Ca1 * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left Ca1 (le_trans (Nat.pow_le_pow_left hb1 Da1)
            (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _) (le_max_right _ _))))
        have bdA2 : Ca2 * (x.length + w2.length + 2) ^ Da2 ≤ Ca2 * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left Ca2 (le_trans (Nat.pow_le_pow_left hb2 Da2)
            (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        have hsum_bd : 20 * w.length + 30 +
            (C1 * (x.length + w1.length + 2) ^ D1 +
              (C2 * (x.length + w2.length + 2) ^ D2 +
                (Ca1 * (x.length + w1.length + 2) ^ Da1 +
                  (Ca2 * (x.length + w2.length + 2) ^ Da2 + 1)))) ≤
            Ctot * (x.length + w.length + 2) ^ Dtot := by
          have hw20 : 20 * w.length + 31 ≤ 25 * (x.length + w.length + 2) ^ Dtot := by omega
          have hCeq : Ctot * (x.length + w.length + 2) ^ Dtot =
              C1 * (x.length + w.length + 2) ^ Dtot + C2 * (x.length + w.length + 2) ^ Dtot +
              Ca1 * (x.length + w.length + 2) ^ Dtot + Ca2 * (x.length + w.length + 2) ^ Dtot +
              25 * (x.length + w.length + 2) ^ Dtot := by
            dsimp [Ctot]; ring
          rw [hCeq]; omega
        simp only [↓reduceIte] at eC1 eC2
        refine ⟨st1, ?_⟩
        by_cases hL1 : decide (w1.length ≤ c₁ * (x.length + 1) ^ k₁) = true
        · simp only [hL1, ↓reduceIte] at eC1
          by_cases hL2 : decide (w2.length ≤ c₂ * (x.length + 1) ^ k₂) = true
          · simp only [hL2, ↓reduceIte] at eC2
            by_cases hE1 : decide (BinaryMachine.evaluate p₁ (pairPacket x w1)
                (bmClock ct₁ kt₁ (pairPacket x w1)) = some true) = true
            · simp only [hE1, ↓reduceIte] at eA1
              by_cases hE2 : decide (BinaryMachine.evaluate p₂ (pairPacket x w2)
                  (bmClock ct₂ kt₂ (pairPacket x w2)) = some true) = true
              · simp only [hE2, ↓reduceIte] at eA2
                have hansT : ansFn x w = true := by simp [ansFn, hup, okLen, okEval, hL1, hL2, hE1, hE2]
                rw [hansT]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eC1 (sb_seq2_0 eC2
                  (sb_seq2_0 eA1 (sb_seq2_0 eA2 (sb_ret 1 st1)))))) (by omega)
              · simp only [hE2, Bool.false_eq_true, ↓reduceIte] at eA2
                have hansF : ansFn x w = false := by simp [ansFn, hup, okLen, okEval, hE2]
                rw [hansF]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eC1 (sb_seq2_0 eC2
                  (sb_seq2_0 eA1 (sb_seq2_1 eA2 (sb_ret 0 st1)))))) (by omega)
            · simp only [hE1, Bool.false_eq_true, ↓reduceIte] at eA1
              have hansF : ansFn x w = false := by simp [ansFn, hup, okLen, okEval, hE1]
              rw [hansF]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eC1 (sb_seq2_0 eC2
                (sb_seq2_1 eA1 (sb_ret 0 st1))))) (by omega)
          · simp only [hL2, Bool.false_eq_true, ↓reduceIte] at eC2
            have hansF : ansFn x w = false := by simp [ansFn, hup, okLen, hL2]
            rw [hansF]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eC1 (sb_seq2_1 eC2 (sb_ret 0 st1))))
              (by omega)
        · simp only [hL1, Bool.false_eq_true, ↓reduceIte] at eC1
          have hansF : ansFn x w = false := by simp [ansFn, hup, okLen, hL1]
          rw [hansF]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_1 eC1 (sb_ret 0 st1))) (by omega)
  obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 11 body ansFn Ctot Dtot hbody
  refine ⟨p_out, 2 * c₁ + c₂ + 1, max k₁ k₂, ct_o, kt_o, fun n => ?_⟩
  obtain ⟨w₁, hw₁, hs₁⟩ := hO₁ n
  obtain ⟨w₂, hw₂, hs₂⟩ := hO₂ n
  have h1_max : 1 ≤ (n + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
  have hw_len : (pairPacket w₁ w₂).length ≤ (2 * c₁ + c₂ + 1) * (n + 1) ^ max k₁ k₂ := by
    rw [pairPacket_length]
    have hpow1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left k₁ k₂))
    have hpow2 := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right k₁ k₂))
    have h1w : w₁.length ≤ c₁ * (n + 1) ^ max k₁ k₂ := le_trans hw₁ hpow1
    have h2w : w₂.length ≤ c₂ * (n + 1) ^ max k₁ k₂ := le_trans hw₂ hpow2
    calc 2 * w₁.length + w₂.length + 1
      _ ≤ 2 * (c₁ * (n + 1) ^ max k₁ k₂) + c₂ * (n + 1) ^ max k₁ k₂ + (n + 1) ^ max k₁ k₂ :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h1w) h2w) h1_max
      _ = (2 * c₁ + c₂ + 1) * (n + 1) ^ max k₁ k₂ := by ring
  refine ⟨pairPacket w₁ w₂, hw_len, fun x hx => ⟨?_, ?_⟩⟩
  · intro hAnd
    simp only [Bool.and_eq_true] at hAnd
    obtain ⟨hs1_t, hs1_u⟩ := (hs₁ x hx).1 hAnd.1
    obtain ⟨hs2_t, hs2_u⟩ := (hs₂ x hx).1 hAnd.2
    refine ⟨?_, fun w' _ hne => ?_⟩
    · have hansT : ansFn x (pairPacket w₁ w₂) = true := by
        simp [ansFn, show unpackPairProof (pairPacket w₁ w₂) = some (w₁, w₂) from unpackPairProof_pairProof w₁ w₂,
          okLen, okEval, hx ▸ hw₁, hx ▸ hw₂, hs1_t, hs2_t]
      simpa [hansT] using hspec x (pairPacket w₁ w₂)
    · cases hup : unpackPairProof w' with
      | none =>
          have hansF : ansFn x w' = false := by simp [ansFn, hup]
          simpa [hansF] using hspec x w'
      | some ww =>
          rcases ww with ⟨w1', w2'⟩
          have hw'_eq : w' = pairPacket w1' w2' := by
            have := unpackPairProof_eq_pairProof hup
            simpa [pairPacket] using this
          by_cases hl1 : w1'.length ≤ c₁ * (x.length + 1) ^ k₁
          · by_cases hl2 : w2'.length ≤ c₂ * (x.length + 1) ^ k₂
            · have hne12 : w1' ≠ w₁ ∨ w2' ≠ w₂ := by
                by_contra hcon
                rw [not_or, not_ne_iff, not_ne_iff] at hcon
                exact hne (by rw [hw'_eq, hcon.1, hcon.2])
              have hevF : okEval x w1' w2' = false := by
                rcases hne12 with hne1 | hne2
                · simp [okEval, hs1_u w1' (hx ▸ hl1) hne1]
                · simp [okEval, hs2_u w2' (hx ▸ hl2) hne2]
              have hansF : ansFn x w' = false := by simp [ansFn, hup, hevF]
              simpa [hansF] using hspec x w'
            · have hansF : ansFn x w' = false := by simp [ansFn, hup, okLen, hl2]
              simpa [hansF] using hspec x w'
          · have hansF : ansFn x w' = false := by simp [ansFn, hup, okLen, hl1]
            simpa [hansF] using hspec x w'
  · intro hAndF w' _
    simp only [Bool.and_eq_false_iff] at hAndF
    cases hup : unpackPairProof w' with
    | none =>
        have hansF : ansFn x w' = false := by simp [ansFn, hup]
        simpa [hansF] using hspec x w'
    | some ww =>
        rcases ww with ⟨w1', w2'⟩
        by_cases hl1 : w1'.length ≤ c₁ * (x.length + 1) ^ k₁
        · by_cases hl2 : w2'.length ≤ c₂ * (x.length + 1) ^ k₂
          · have hevF : okEval x w1' w2' = false := by
              rcases hAndF with hF1 | hF2
              · simp [okEval, (hs₁ x hx).2 hF1 w1' (hx ▸ hl1)]
              · simp [okEval, (hs₂ x hx).2 hF2 w2' (hx ▸ hl2)]
            have hansF : ansFn x w' = false := by simp [ansFn, hup, hevF]
            simpa [hansF] using hspec x w'
          · have hansF : ansFn x w' = false := by simp [ansFn, hup, okLen, hl2]
            simpa [hansF] using hspec x w'
        · have hansF : ansFn x w' = false := by simp [ansFn, hup, okLen, hl1]
          simpa [hansF] using hspec x w'

private theorem seq2_pos_l {k : Nat} {b₂ : Block 2} {b₀ b₁ : Block k} (h : 0 < b₂.len) :
    0 < (b₂.seq2 b₀ b₁).len := by simp [Block.seq2_len, h]

private theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

private theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

private theorem jumpExec {k : Nat} {dst : Fin k} {p : Program} {s0 : Nat × TapeData}
    {base : Nat} {exits : Fin k → Nat} {t1 : Nat} {td1 : TapeData}
    (e1 : Executes (step p) s0 t1 (entry (passJump dst) base exits, td1))
    (iJ : Installed (passJump dst) p base exits) :
    Executes (step p) s0 (t1 + 1) (exits dst, td1) := by
  rw [entry_of_pos (passJump_len_pos _)] at e1; exact execComp e1 (passJump_exec iJ _)

/-- Closure of `InBM_OUP` under length-regular polynomial-time `BinaryMachine` many-one
reductions (`PolyTimeBlockMap f`, `LengthRegular f`, `L₁ x = L₂ (f x)`). -/
theorem inBM_OUP_reduces_of_lengthRegular {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hreg : LengthRegular f) (hmap : PolyTimeBlockMap f)
    (hcorr : ∀ x : Word, L₁ x = L₂ (f x)) (h₂ : InBM_OUP L₂) :
    InBM_OUP L₁ := by
  rcases hmap with ⟨B_f, c_f, k_f, hBpos, hflen, hB⟩
  rcases h₂ with ⟨p₂, cw₂, kw₂, ct₂, kt₂, hO₂⟩
  let redBlock : Block 2 :=
    (copyMapFieldBlock 3 1 (fun b => [b])).seq
      ((acrossFields1_irred 3 B_f).seq
        ((copyMapFieldBlock 4 2 (fun b => [b])).seq
          ((checkPolyLenBlock cw₂ kw₂ 3 1 4).seq2 (passJump 0)
            (packPairCallBlock p₂ ct₂ kt₂ 5 3 2))))
  have hredPos : 0 < redBlock.len := by
    simp [redBlock, copyMapFieldBlock_len_pos]
  let ansFn (x w : Word) : Bool :=
    decide (w.length ≤ cw₂ * ((f x).length + 1) ^ kw₂) &&
    decide (BinaryMachine.evaluate p₂ (pairPacket (f x) w) (bmClock ct₂ kt₂ (pairPacket (f x) w)) =
      some true)
  let K1 := max k_f 1
  let Kmax := max 3 (K1 * max 2 (max (2 * kw₂ + 4) (10 * kt₂ + 14)))
  let cF := c_f + 5
  let C_red := 80 * cF ^ 2 + c_f + checkPolyLenCost cw₂ kw₂ * cF ^ (2 * kw₂ + 4) +
    packPairCallCost p₂ ct₂ kt₂ * cF ^ (10 * kt₂ + 14) + 100
  have hKmax : 3 ≤ Kmax := le_max_left _ _
  have hExec : ∀ {prog : Program} {base : Nat} {exits : Fin 2 → Nat},
      Installed redBlock prog base exits → ∀ (pkt x w : Word) (M : Nat),
        x.length + w.length ≤ pkt.length →
        ∃ t L_out R_out, t ≤ C_red * (pkt.length + 10) ^ Kmax ∧
          Executes (step prog) (base, [], none, encodeFields [pkt, x, w] ++ blanks M)
            t (exits (if ansFn x w then 1 else 0), L_out, none, R_out) := by
    intro prog base exits hInst pkt x w M hlen
    unfold redBlock at hInst
    have j1 := sl hInst
    have j2 := sl hInst.seq_right
    have j3 := sl hInst.seq_right.seq_right
    obtain ⟨jChk, jNop, jCall⟩ := s2p hInst.seq_right.seq_right.seq_right
    let S := pkt.length + 10
    have hS10 : 10 ≤ S := Nat.le_add_left 10 _
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pkt, x, w] rfl (by simp)
      (fun b => [b]) (fun _ => rfl) j1 M
    rw [flatMap_id_word] at e1
    obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec [pkt, x, w] j2
      (L := []) (R := encodeFields [x] ++ blanks M1)
      (P := fun R2 => ∃ M2, R2 = encodeFields [f x] ++ blanks M2)
      (Bnd := c_f * (x.length + 10) ^ k_f)
      (fun hiB => by
        rw [entry_of_pos hBpos]
        obtain ⟨tb, Mb, htb, hexb⟩ := hB (leftStack [pkt, x, w] []) M1 hiB x
        exact ⟨tb, _, htb, ⟨Mb, rfl⟩, hexb⟩)
    rw [ef_app, ef_app] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec [pkt, x, w, f x] rfl (by simp)
      (fun b => [b]) (fun _ => rfl) j3 M2
    rw [flatMap_id_word] at e3
    have e4 := checkPolyLenBlock_exec cw₂ kw₂ [pkt, x, w] [] (f x) w rfl rfl rfl jChk M3
    rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e1
    rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e2
    rw [exits1_app, entry_of_pos (seq2_pos_l (checkPolyLenBlock_len_pos _ _ _ _ _))] at e3
    have e13 := execComp e1 (execComp e2 e3)
    have h1S : 1 ≤ S := by dsimp [S]; omega
    have hK1_pos : 1 ≤ K1 := le_max_right _ _
    have h1_Kmax : 1 ≤ S ^ Kmax := Nat.one_le_pow _ _ h1S
    have hS_K1 : S ≤ S ^ K1 := by simpa using Nat.pow_le_pow_right h1S hK1_pos
    have hK1_le : K1 ≤ Kmax := by
      have hm2 : 1 ≤ max 2 (max (2 * kw₂ + 4) (10 * kt₂ + 14)) := le_trans (by omega) (le_max_left _ _)
      have := Nat.le_mul_of_pos_right K1 hm2
      exact le_trans this (le_max_right _ _)
    have h2K1_le : 2 * K1 ≤ Kmax := by
      rw [Nat.mul_comm 2 K1]
      exact le_trans (Nat.mul_le_mul_left K1 (le_max_left _ _)) (le_max_right _ _)
    have hck_le : K1 * (2 * kw₂ + 4) ≤ Kmax :=
      le_trans (Nat.mul_le_mul_left K1 (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_right _ _)
    have hpk_le : K1 * (10 * kt₂ + 14) ≤ Kmax :=
      le_trans (Nat.mul_le_mul_left K1 (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_right _ _)
    have hfx_S : (f x).length ≤ c_f * S ^ K1 := by
      have hx1 : x.length + 1 ≤ S := by dsimp [S]; omega
      exact le_trans (hflen x) (Nat.mul_le_mul_left c_f
        (le_trans (Nat.pow_le_pow_left hx1 k_f) (Nat.pow_le_pow_right h1S (le_max_left _ _))))
    have hfc0 : fieldsCost [pkt, x, w] ≤ 2 * S := by
      simp only [fieldsCost, Nat.add_zero]; dsimp only [S]; omega
    have h4S : 4 * S ≤ cF * S := Nat.mul_le_mul_right S (by dsimp [cF]; omega)
    have hf3 : fieldsCost [pkt, x, w] + 10 ≤ cF * S := by omega
    have h1_K1 : 1 ≤ S ^ K1 := Nat.one_le_pow _ _ h1S
    have hS_K1 : S ≤ S ^ K1 := by simpa using Nat.pow_le_pow_right h1S hK1_pos
    have hfc0_K1 : fieldsCost [pkt, x, w] ≤ 2 * S ^ K1 := le_trans hfc0 (Nat.mul_le_mul_left 2 hS_K1)
    have hf4_eq : fieldsCost [pkt, x, w, f x] = fieldsCost [pkt, x, w] + ((f x).length + 2) := by
      simp [fieldsCost, Nat.add_assoc]
    have hfc4_K1 : fieldsCost [pkt, x, w, f x] ≤ (c_f + 3) * S ^ K1 := by
      rw [hf4_eq, show (c_f + 3) * S ^ K1 = c_f * S ^ K1 + 2 * S ^ K1 + S ^ K1 by ring]; omega
    have hf4 : fieldsCost [pkt, x, w, f x] + 10 ≤ cF * S ^ K1 := by
      rw [show cF * S ^ K1 = (c_f + 3) * S ^ K1 + 2 * S ^ K1 by dsimp [cF]; ring]
      have : 10 ≤ 2 * S ^ K1 := by omega
      omega
    have hf5_eq : fieldsCost [pkt, x, w, f x, w] = fieldsCost [pkt, x, w, f x] + (w.length + 2) := by
      simp [fieldsCost, Nat.add_assoc]
    have hf5 : fieldsCost [pkt, x, w, f x, w] + 10 ≤ cF * S ^ K1 := by
      rw [hf5_eq, show cF * S ^ K1 = (c_f + 3) * S ^ K1 + 2 * S ^ K1 by dsimp [cF]; ring]
      have hwS : w.length + 12 ≤ 2 * S ^ K1 := by
        have h2S : w.length + 12 ≤ 2 * S := by dsimp [S]; omega
        exact le_trans h2S (Nat.mul_le_mul_left 2 hS_K1)
      omega
    have ht1_b : t1 ≤ 40 * cF ^ 2 * S ^ Kmax + 1 := by
      have hp1 : (fieldsCost [pkt, x, w] + 10) ^ 2 ≤ (cF * S) ^ 2 := Nat.pow_le_pow_left hf3 2
      rw [Nat.mul_pow] at hp1
      have hp2 : S ^ 2 ≤ S ^ Kmax := Nat.pow_le_pow_right h1S (by omega)
      have hp3 := Nat.mul_le_mul_left 40 (le_trans hp1 (Nat.mul_le_mul_left (cF ^ 2) hp2))
      rw [← Nat.mul_assoc] at hp3; omega
    have ht2_b : t2 ≤ 16 * S + c_f * S ^ K1 + 1 := by
      have hx10 : x.length + 10 ≤ S := by dsimp [S]; omega
      have hfc : fieldsCost [pkt, x, w] ≤ 8 * S := by omega
      have hp : c_f * (x.length + 10) ^ k_f ≤ c_f * S ^ K1 :=
        Nat.mul_le_mul_left c_f (le_trans (Nat.pow_le_pow_left hx10 k_f)
          (Nat.pow_le_pow_right h1S (le_max_left k_f 1)))
      omega
    have ht3_b : t3 ≤ 40 * cF ^ 2 * S ^ Kmax + 1 := by
      have hp1 : (fieldsCost [pkt, x, w, f x] + 10) ^ 2 ≤ (cF * S ^ K1) ^ 2 :=
        Nat.pow_le_pow_left hf4 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K1 2] at hp1
      have hp2 := Nat.mul_le_mul_left 40 (le_trans hp1 (Nat.mul_le_mul_left (cF ^ 2)
        (Nat.pow_le_pow_right h1S h2K1_le)))
      rw [← Nat.mul_assoc] at hp2; omega
    have ht4_bd : ∀ t4, t4 ≤ checkPolyLenCost cw₂ kw₂ * (fieldsCost [pkt, x, w, f x] + w.length + 10) ^
        (2 * kw₂ + 4) →
        t4 ≤ checkPolyLenCost cw₂ kw₂ * cF ^ (2 * kw₂ + 4) * S ^ Kmax := fun t4 ht4 => by
      have harg : fieldsCost [pkt, x, w, f x] + w.length + 10 ≤ cF * S ^ K1 := by
        rw [hf5_eq] at hf5; omega
      have hp1 := Nat.pow_le_pow_left harg (2 * kw₂ + 4)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
      have hp2 := Nat.mul_le_mul_left (checkPolyLenCost cw₂ kw₂) (le_trans hp1
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1S hck_le)))
      simpa [Nat.mul_assoc] using le_trans ht4 hp2
    have ht5_bd : ∀ t5, t5 ≤ packPairCallCost p₂ ct₂ kt₂ * (fieldsCost [pkt, x, w, f x, w] + 10) ^
        (10 * kt₂ + 14) →
        t5 ≤ packPairCallCost p₂ ct₂ kt₂ * cF ^ (10 * kt₂ + 14) * S ^ Kmax := fun t5 ht5 => by
      have hp1 := Nat.pow_le_pow_left hf5 (10 * kt₂ + 14)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
      have hp2 := Nat.mul_le_mul_left (packPairCallCost p₂ ct₂ kt₂) (le_trans hp1
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1S hpk_le)))
      simpa [Nat.mul_assoc] using le_trans ht5 hp2
    have hS_Km : S ≤ S ^ Kmax := by simpa using Nat.pow_le_pow_right h1S (by omega : 1 ≤ Kmax)
    have hK1_Km : S ^ K1 ≤ S ^ Kmax := Nat.pow_le_pow_right h1S hK1_le
    have ht2_Km : t2 ≤ 16 * S ^ Kmax + c_f * S ^ Kmax + 1 := by
      have h1 := Nat.mul_le_mul_left 16 hS_Km
      have h2 := Nat.mul_le_mul_left c_f hK1_Km
      omega
    have hC_eq : C_red * S ^ Kmax = 40 * cF ^ 2 * S ^ Kmax + 40 * cF ^ 2 * S ^ Kmax +
        c_f * S ^ Kmax + checkPolyLenCost cw₂ kw₂ * cF ^ (2 * kw₂ + 4) * S ^ Kmax +
        packPairCallCost p₂ ct₂ kt₂ * cF ^ (10 * kt₂ + 14) * S ^ Kmax + 100 * S ^ Kmax := by
      dsimp [C_red]; ring
    obtain ⟨t4, M4, ht4, ex4⟩ := e4
    rw [List.append_assoc, List.cons_append, List.nil_append] at ex4
    by_cases hlen_w : w.length ≤ cw₂ * ((f x).length + 1) ^ kw₂
    · simp only [hlen_w, ↓reduceIte] at ex4
      rw [exits2_one, entry_of_pos (packPairCallBlock_len_pos _ _ _ _ _ _)] at ex4
      obtain ⟨t5, M5, ht5, ex5⟩ := packPairCallBlock_exec p₂ ct₂ kt₂ [pkt, x, w, f x, w]
        rfl (by simp) (by simp) jCall M4
      have hans : ansFn x w = decide (BinaryMachine.evaluate p₂ (pairPacket (f x) w)
          (bmClock ct₂ kt₂ (pairPacket (f x) w)) = some true) := by
        simp [ansFn, hlen_w]
      rw [hans]
      have h4' := ht4_bd t4 ht4
      have h5' := ht5_bd t5 ht5
      refine ⟨t1 + (t2 + t3) + (t4 + t5), _, _, by rw [hC_eq]; omega,
        execComp e13 (execComp ex4 (by
          cases hev : BinaryMachine.evaluate p₂ (pairPacket (f x) w)
              (bmClock ct₂ kt₂ (pairPacket (f x) w)) <;> simp [hev] at ex5 ⊢ <;> exact ex5))⟩
    · simp only [hlen_w, ↓reduceIte] at ex4
      rw [exits2_zero] at ex4
      have hans : ansFn x w = false := by simp [ansFn, hlen_w]
      rw [hans]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h4' := ht4_bd t4 ht4
      exact ⟨t1 + (t2 + t3) + (t4 + 1), _, _, by rw [hC_eq]; omega, execComp e13 (jumpExec ex4 jNop)⟩
  let p_out := pairEvalProg redBlock
  let cw₁ := cw₂ * (c_f + 1) ^ kw₂
  let kw₁ := k_f * kw₂
  let C_out := (C_red + 30000) * 5 ^ Kmax + 3
  refine ⟨p_out, cw₁, kw₁, C_out, Kmax, fun n => ?_⟩
  let x₀ := List.replicate n false
  have hx₀ : x₀.length = n := List.length_replicate
  obtain ⟨w, hw, hspec⟩ := hO₂ (f x₀).length
  have hw_len : w.length ≤ cw₁ * (n + 1) ^ kw₁ := by
    have hfx_1 : (f x₀).length + 1 ≤ (c_f + 1) * (n + 1) ^ k_f := by
      have h1_kf : 1 ≤ (n + 1) ^ k_f := Nat.one_le_pow _ _ (by omega)
      have := hflen x₀; rw [hx₀] at this; rw [Nat.add_mul, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hfx_1 kw₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have := Nat.mul_le_mul_left cw₂ hp
    dsimp [cw₁, kw₁]; rw [Nat.mul_assoc]; omega
  refine ⟨w, hw_len, fun x hx => ⟨?_, ?_⟩⟩
  · intro hL₁
    have hL₂ : L₂ (f x) = true := by rw [← hcorr x]; exact hL₁
    have hfl_eq : (f x).length = (f x₀).length := hreg x x₀ (by rw [hx, hx₀])
    obtain ⟨hacc, huniq⟩ := (hspec (f x) hfl_eq).1 hL₂
    refine ⟨?_, fun w' _ hne => ?_⟩
    · have hansT : ansFn x w = true := by simp [ansFn, hfl_eq, hw, hacc]
      simpa [hansT] using pairEvalProg_bmClock redBlock hredPos ansFn C_red Kmax hKmax hExec x w
    · have hansF : ansFn x w' = false := by
        by_cases hwl : w'.length ≤ cw₂ * ((f x).length + 1) ^ kw₂
        · simp [ansFn, hwl, huniq w' (hfl_eq ▸ hwl) hne]
        · simp [ansFn, hwl]
      simpa [hansF] using pairEvalProg_bmClock redBlock hredPos ansFn C_red Kmax hKmax hExec x w'
  · intro hL₁ w' _
    have hL₂ : L₂ (f x) = false := by rw [← hcorr x]; exact hL₁
    have hfl_eq : (f x).length = (f x₀).length := hreg x x₀ (by rw [hx, hx₀])
    have hansF : ansFn x w' = false := by
      by_cases hwl : w'.length ≤ cw₂ * ((f x).length + 1) ^ kw₂
      · simp [ansFn, hwl, (hspec (f x) hfl_eq).2 hL₂ w' (hfl_eq ▸ hwl)]
      · simp [ansFn, hwl]
    simpa [hansF] using pairEvalProg_bmClock redBlock hredPos ansFn C_red Kmax hKmax hExec x w'

private def soupSideBlock (p₁ p₂ : BinaryMachine.Program) (c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ : Nat)
    (wantY : Bool) : StackBlock 28 2 :=
  let rX : Fin 28 := ⟨12, by omega⟩
  let rW : Fin 28 := ⟨13, by omega⟩
  let rTag : Fin 28 := ⟨14, by omega⟩
  let rSub : Fin 28 := ⟨15, by omega⟩
  let rZero : Fin 28 := ⟨16, by omega⟩
  let rArg : Fin 28 := ⟨17, by omega⟩
  let rO1 : Fin 28 := ⟨18, by omega⟩
  let rO2 : Fin 28 := ⟨19, by omega⟩
  let rBa : Fin 28 := ⟨20, by omega⟩
  let rPw : Fin 28 := ⟨21, by omega⟩
  let rS1 : Fin 28 := ⟨22, by omega⟩
  let rS2 : Fin 28 := ⟨23, by omega⟩
  let checkBranch (p : BinaryMachine.Program) (c k ct kt : Nat) (okOnTrue : Bool) : StackBlock 28 2 :=
    sbSeq1 (sbPushLenZeros 28 rX rZero rS1)
      (sbSeq2 (sbCheckPolyLen true 28 c k rX rSub rO1 rO2 rBa rPw rS1 rS2)
        (sbSeq2 (sbCallPairBM p ct kt 16 rZero rSub rArg rS1)
          (sbSeq2 (sbCallPairBM p ct kt 16 rX rSub rArg rS1)
            (if okOnTrue then sbRet 1 else sbRet 0)
            (if okOnTrue then sbRet 0 else sbRet 1))
          (sbRet 0))
        (sbRet 0))
  let brFalse := sbIfPop rTag (checkBranch p₂ c₂ k₂ ct₂ kt₂ (!wantY)) (sbRet 0) (sbRet 0)
  let brTrue := sbIfPop rTag (checkBranch p₁ c₁ k₁ ct₁ kt₁ wantY) (sbRet 0) (sbRet 0)
  sbSeq2 (sbUnpackPairTotal 28 rW rTag rSub rS1)
    (sbIfPop rTag (sbRet 0) brFalse brTrue)
    (sbRet 0)

private def soupSideFn (p₁ p₂ : BinaryMachine.Program)
    (c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ : Nat) (wantY : Bool) (x w : Word) : Bool :=
  match unpackPairProof w with
  | some ([true], sub) =>
      decide (sub.length ≤ c₁ * (x.length + 1) ^ k₁) &&
      decide (BinaryMachine.evaluate p₁ (pairPacket (List.replicate x.length false) sub)
        (bmClock ct₁ kt₁ (pairPacket (List.replicate x.length false) sub)) = some true) &&
      (if wantY then
        decide (BinaryMachine.evaluate p₁ (pairPacket x sub)
          (bmClock ct₁ kt₁ (pairPacket x sub)) = some true)
       else
        decide (BinaryMachine.evaluate p₁ (pairPacket x sub)
          (bmClock ct₁ kt₁ (pairPacket x sub)) ≠ some true))
  | some ([false], sub) =>
      decide (sub.length ≤ c₂ * (x.length + 1) ^ k₂) &&
      decide (BinaryMachine.evaluate p₂ (pairPacket (List.replicate x.length false) sub)
        (bmClock ct₂ kt₂ (pairPacket (List.replicate x.length false) sub)) = some true) &&
      (if wantY then
        decide (BinaryMachine.evaluate p₂ (pairPacket x sub)
          (bmClock ct₂ kt₂ (pairPacket x sub)) ≠ some true)
       else
        decide (BinaryMachine.evaluate p₂ (pairPacket x sub)
          (bmClock ct₂ kt₂ (pairPacket x sub)) = some true))
  | _ => false

private theorem sb_soupSideBlock (p₁ p₂ : BinaryMachine.Program)
    (c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ : Nat) (wantY : Bool) :
    ∃ C D : Nat, ∀ x w : Word, ∃ st',
      SB (soupSideBlock p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY)
        (fun i : Fin 28 => if i.val = 12 then x else if i.val = 13 then w else [])
        (if soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w then 1 else 0) st'
        (C * (x.length + w.length + 2) ^ D) := by
  let rX : Fin 28 := ⟨12, by omega⟩
  let rW : Fin 28 := ⟨13, by omega⟩
  let rTag : Fin 28 := ⟨14, by omega⟩
  let rSub : Fin 28 := ⟨15, by omega⟩
  let rZero : Fin 28 := ⟨16, by omega⟩
  let rArg : Fin 28 := ⟨17, by omega⟩
  let rO1 : Fin 28 := ⟨18, by omega⟩
  let rO2 : Fin 28 := ⟨19, by omega⟩
  let rBa : Fin 28 := ⟨20, by omega⟩
  let rPw : Fin 28 := ⟨21, by omega⟩
  let rS1 : Fin 28 := ⟨22, by omega⟩
  let rS2 : Fin 28 := ⟨23, by omega⟩
  obtain ⟨CL1, DL1, hCL1⟩ := sb_checkPolyLen true 28 c₁ k₁ (rX := rX) (rW := rSub)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨CL2, DL2, hCL2⟩ := sb_checkPolyLen true 28 c₂ k₂ (rX := rX) (rW := rSub)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨CA1, DA1, hCA1⟩ := sb_callPairBM p₁ ct₁ kt₁ 16
    (rA := rZero) (rB := rSub) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CB1, DB1, hCB1⟩ := sb_callPairBM p₁ ct₁ kt₁ 16
    (rA := rX) (rB := rSub) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CA2, DA2, hCA2⟩ := sb_callPairBM p₂ ct₂ kt₂ 16
    (rA := rZero) (rB := rSub) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CB2, DB2, hCB2⟩ := sb_callPairBM p₂ ct₂ kt₂ 16
    (rA := rX) (rB := rSub) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  let Dtot := max (max DL1 DL2) (max (max DA1 DB1) (max (max DA2 DB2) 1))
  let Ctot := CL1 + CL2 + CA1 + CB1 + CA2 + CB2 + 40
  refine ⟨Ctot, Dtot, fun x w => ?_⟩
  let st0 : SBState 28 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
  obtain ⟨st1, eu, hsome, _⟩ := sb_unpackPairTotal (k := 28) (pkt := rW) (rU := rTag)
    (rV := rSub) (rScr := rS1) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
    (sb_fin_ne (by decide)) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
    (sb_fin_ne (by decide)) st0 rfl rfl rfl
  let m := x.length + w.length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
  have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
  have hC_eq : Ctot * m ^ Dtot = CL1 * m ^ Dtot + CL2 * m ^ Dtot + CA1 * m ^ Dtot +
      CB1 * m ^ Dtot + CA2 * m ^ Dtot + CB2 * m ^ Dtot + 40 * m ^ Dtot := by
    dsimp [Ctot]; ring
  cases hup : unpackPairProof w with
  | none =>
      have hw0 : st0 rW = w := rfl
      rw [hw0, hup] at eu
      have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
        simp [soupSideFn, hup]
      rw [hf]
      refine ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret 0 st1)) ?_⟩
      rw [hC_eq]; omega
  | some pr =>
      rcases pr with ⟨tag, sub⟩
      have hw0 : st0 rW = w := rfl
      rw [hw0, hup] at eu
      have hst1 := hsome tag sub hup
      have hlen := unpackPairProof_lengths (by simpa [hw0] using hup)
      have hst1_tag : st1 rTag = tag := by rw [hst1]; simp [sbUpd, rTag, rSub]
      cases tag with
      | nil =>
          have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
            simp [soupSideFn, hup]
          rw [hf]
          refine ⟨st1, sb_weaken (sb_seq2_0 eu (sb_ifPop_empty hst1_tag (sb_ret 0 st1))) ?_⟩
          rw [hC_eq]; omega
      | cons b tagRest =>
          let st2 := sbUpd st1 rTag tagRest
          have hst2_tag : st2 rTag = tagRest := by simp [st2]
          cases tagRest with
          | cons b2 rest2 =>
              refine ⟨sbUpd st2 rTag rest2, ?_⟩
              simp only [soupSideFn, hup, Bool.false_eq_true, ↓reduceIte]
              cases b <;> cases b2
              · exact sb_weaken (sb_seq2_0 eu
                  (sb_ifPop_false hst1_tag (sb_ifPop_false hst2_tag (sb_ret (0 : Fin 2) _))))
                  (by rw [hC_eq]; omega)
              · exact sb_weaken (sb_seq2_0 eu
                  (sb_ifPop_false hst1_tag (sb_ifPop_true hst2_tag (sb_ret (0 : Fin 2) _))))
                  (by rw [hC_eq]; omega)
              · exact sb_weaken (sb_seq2_0 eu
                  (sb_ifPop_true hst1_tag (sb_ifPop_false hst2_tag (sb_ret (0 : Fin 2) _))))
                  (by rw [hC_eq]; omega)
              · exact sb_weaken (sb_seq2_0 eu
                  (sb_ifPop_true hst1_tag (sb_ifPop_true hst2_tag (sb_ret (0 : Fin 2) _))))
                  (by rw [hC_eq]; omega)
          | nil =>
              have hst2_eq : ∀ r : Fin 28, r ≠ rW → r ≠ rTag → r ≠ rSub → st2 r = st0 r := fun r h1 h2 h3 => by
                rw [show st2 r = st1 r from sbUpd_ne st1 h2 [], hst1, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
              have hrX2 : st2 rX = x := by rw [hst2_eq rX (by decide) (by decide) (by decide)]; rfl
              have hrSub2 : st2 rSub = sub := by simp [st2, hst1, sbUpd, rTag, rSub]
              have hrS1_2 : st2 rS1 = [] := by rw [hst2_eq rS1 (by decide) (by decide) (by decide)]; rfl
              have hrZero2 : st2 rZero = [] := by rw [hst2_eq rZero (by decide) (by decide) (by decide)]; rfl
              have epz := sb_pushLenZeros (sb_fin_ne (by decide : rX.val ≠ rZero.val))
                (sb_fin_ne (by decide : rX.val ≠ rS1.val)) (sb_fin_ne (by decide : rZero.val ≠ rS1.val))
                st2 hrS1_2
              rw [hrX2, hrZero2] at epz
              let st3 := sbUpd st2 rZero (List.replicate x.length false)
              have hst3_eq : sbUpd st2 rZero (List.replicate x.length false ++ []) = st3 := by simp [st3]
              rw [hst3_eq] at epz
              have hst3_cl : ∀ r : Fin 28, r.val < 12 → st3 r = [] := fun r hr => by
                have hrW : r ≠ rW := sb_fin_ne (by simp [rW]; omega)
                have hrT : r ≠ rTag := sb_fin_ne (by simp [rTag]; omega)
                have hrS : r ≠ rSub := sb_fin_ne (by simp [rSub]; omega)
                rw [show st3 r = st2 r from sbUpd_ne st2 (sb_fin_ne (by simp [rZero]; omega)) _,
                  hst2_eq r hrW hrT hrS]
                dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
              have hst3_m : ∀ r : Fin 28, 17 ≤ r.val → r.val ≤ 23 → st3 r = [] := fun r h1 h2 => by
                have hrW : r ≠ rW := sb_fin_ne (by simp [rW]; omega)
                have hrT : r ≠ rTag := sb_fin_ne (by simp [rTag]; omega)
                have hrS : r ≠ rSub := sb_fin_ne (by simp [rSub]; omega)
                rw [show st3 r = st2 r from sbUpd_ne st2 (sb_fin_ne (by simp [rZero]; omega)) _,
                  hst2_eq r hrW hrT hrS]
                dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
              have hst3_x : st3 rX = x := by dsimp [st3]; rw [sbUpd_ne st2 (by decide : rX ≠ rZero) _, hrX2]
              have hst3_z : st3 rZero = List.replicate x.length false := by simp [st3]
              have hst3_sub : st3 rSub = sub := by dsimp [st3]; rw [sbUpd_ne st2 (by decide : rSub ≠ rZero) _, hrSub2]
              have hb_xw : x.length + sub.length + 2 ≤ m := by dsimp [m]; omega
              have hb_zw : (List.replicate x.length false).length + sub.length + 2 ≤ m := by
                simp only [List.length_replicate]; dsimp [m]; omega
              refine ⟨st3, ?_⟩
              cases b
              · have eL := hCL2 st3 (hst3_m rO1 (by decide) (by decide)) (hst3_m rO2 (by decide) (by decide))
                  (hst3_m rBa (by decide) (by decide)) (hst3_m rPw (by decide) (by decide))
                  (hst3_m rS1 (by decide) (by decide)) (hst3_m rS2 (by decide) (by decide))
                have eA := hCA2 st3 hst3_cl (hst3_m rArg (by decide) (by decide)) (hst3_m rS1 (by decide) (by decide))
                have eB := hCB2 st3 hst3_cl (hst3_m rArg (by decide) (by decide)) (hst3_m rS1 (by decide) (by decide))
                rw [hst3_x, hst3_sub] at eL eB
                rw [hst3_z, hst3_sub] at eA
                simp only [↓reduceIte] at eL
                have bL : CL2 * (x.length + sub.length + 2) ^ DL2 ≤ CL2 * m ^ Dtot :=
                  Nat.mul_le_mul_left CL2 (le_trans (Nat.pow_le_pow_left hb_xw DL2)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                have bA : CA2 * ((List.replicate x.length false).length + sub.length + 2) ^ DA2 ≤ CA2 * m ^ Dtot :=
                  Nat.mul_le_mul_left CA2 (le_trans (Nat.pow_le_pow_left hb_zw DA2)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                have bB : CB2 * (x.length + sub.length + 2) ^ DB2 ≤ CB2 * m ^ Dtot :=
                  Nat.mul_le_mul_left CB2 (le_trans (Nat.pow_le_pow_left hb_xw DB2)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                cases bL' : decide (sub.length ≤ c₂ * (x.length + 1) ^ k₂) with
                | false =>
                    simp only [bL', Bool.false_eq_true, ↓reduceIte] at eL
                    have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
                      simp [soupSideFn, hup, bL']
                    rw [hf]
                    exact sb_weaken (sb_seq2_0 eu (sb_ifPop_false hst1_tag (sb_ifPop_empty hst2_tag
                      (sb_seq1 epz (sb_seq2_1 eL (sb_ret (0 : Fin 2) st3)))))) (by rw [hC_eq]; omega)
                | true =>
                    simp only [bL', ↓reduceIte] at eL
                    cases bA' : decide (BinaryMachine.evaluate p₂ (pairPacket (List.replicate x.length false) sub)
                        (bmClock ct₂ kt₂ (pairPacket (List.replicate x.length false) sub)) = some true) with
                    | false =>
                        simp only [bA', Bool.false_eq_true, ↓reduceIte] at eA
                        have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
                          simp [soupSideFn, hup, bA']
                        rw [hf]
                        exact sb_weaken (sb_seq2_0 eu (sb_ifPop_false hst1_tag (sb_ifPop_empty hst2_tag
                          (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_1 eA (sb_ret (0 : Fin 2) st3)))))))
                          (by rw [hC_eq]; omega)
                    | true =>
                        simp only [bA', ↓reduceIte] at eA
                        cases bB' : decide (BinaryMachine.evaluate p₂ (pairPacket x sub)
                            (bmClock ct₂ kt₂ (pairPacket x sub)) = some true) with
                        | false =>
                            simp only [bB', Bool.false_eq_true, ↓reduceIte] at eB
                            have hans : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = wantY := by
                              cases wantY <;> simp [soupSideFn, hup, bL', bA', bB']
                            rw [hans]
                            cases wantY <;>
                              exact sb_weaken (sb_seq2_0 eu (sb_ifPop_false hst1_tag (sb_ifPop_empty hst2_tag
                                (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_0 eA (sb_seq2_1 eB (sb_ret _ st3))))))))
                                (by rw [hC_eq]; omega)
                        | true =>
                            simp only [bB', ↓reduceIte] at eB
                            have hans : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = !wantY := by
                              cases wantY <;> simp [soupSideFn, hup, bL', bA', bB']
                            rw [hans]
                            cases wantY <;>
                              exact sb_weaken (sb_seq2_0 eu (sb_ifPop_false hst1_tag (sb_ifPop_empty hst2_tag
                                (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_0 eA (sb_seq2_0 eB (sb_ret _ st3))))))))
                                (by rw [hC_eq]; omega)
              · have eL := hCL1 st3 (hst3_m rO1 (by decide) (by decide)) (hst3_m rO2 (by decide) (by decide))
                  (hst3_m rBa (by decide) (by decide)) (hst3_m rPw (by decide) (by decide))
                  (hst3_m rS1 (by decide) (by decide)) (hst3_m rS2 (by decide) (by decide))
                have eA := hCA1 st3 hst3_cl (hst3_m rArg (by decide) (by decide)) (hst3_m rS1 (by decide) (by decide))
                have eB := hCB1 st3 hst3_cl (hst3_m rArg (by decide) (by decide)) (hst3_m rS1 (by decide) (by decide))
                rw [hst3_x, hst3_sub] at eL eB
                rw [hst3_z, hst3_sub] at eA
                simp only [↓reduceIte] at eL
                have bL : CL1 * (x.length + sub.length + 2) ^ DL1 ≤ CL1 * m ^ Dtot :=
                  Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hb_xw DL1)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                have bA : CA1 * ((List.replicate x.length false).length + sub.length + 2) ^ DA1 ≤ CA1 * m ^ Dtot :=
                  Nat.mul_le_mul_left CA1 (le_trans (Nat.pow_le_pow_left hb_zw DA1)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                have bB : CB1 * (x.length + sub.length + 2) ^ DB1 ≤ CB1 * m ^ Dtot :=
                  Nat.mul_le_mul_left CB1 (le_trans (Nat.pow_le_pow_left hb_xw DB1)
                    (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
                cases bL' : decide (sub.length ≤ c₁ * (x.length + 1) ^ k₁) with
                | false =>
                    simp only [bL', Bool.false_eq_true, ↓reduceIte] at eL
                    have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
                      simp [soupSideFn, hup, bL']
                    rw [hf]
                    exact sb_weaken (sb_seq2_0 eu (sb_ifPop_true hst1_tag (sb_ifPop_empty hst2_tag
                      (sb_seq1 epz (sb_seq2_1 eL (sb_ret (0 : Fin 2) st3)))))) (by rw [hC_eq]; omega)
                | true =>
                    simp only [bL', ↓reduceIte] at eL
                    cases bA' : decide (BinaryMachine.evaluate p₁ (pairPacket (List.replicate x.length false) sub)
                        (bmClock ct₁ kt₁ (pairPacket (List.replicate x.length false) sub)) = some true) with
                    | false =>
                        simp only [bA', Bool.false_eq_true, ↓reduceIte] at eA
                        have hf : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = false := by
                          simp [soupSideFn, hup, bA']
                        rw [hf]
                        exact sb_weaken (sb_seq2_0 eu (sb_ifPop_true hst1_tag (sb_ifPop_empty hst2_tag
                          (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_1 eA (sb_ret (0 : Fin 2) st3)))))))
                          (by rw [hC_eq]; omega)
                    | true =>
                        simp only [bA', ↓reduceIte] at eA
                        cases bB' : decide (BinaryMachine.evaluate p₁ (pairPacket x sub)
                            (bmClock ct₁ kt₁ (pairPacket x sub)) = some true) with
                        | false =>
                            simp only [bB', Bool.false_eq_true, ↓reduceIte] at eB
                            have hans : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = !wantY := by
                              cases wantY <;> simp [soupSideFn, hup, bL', bA', bB']
                            rw [hans]
                            cases wantY <;>
                              exact sb_weaken (sb_seq2_0 eu (sb_ifPop_true hst1_tag (sb_ifPop_empty hst2_tag
                                (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_0 eA (sb_seq2_1 eB (sb_ret _ st3))))))))
                                (by rw [hC_eq]; omega)
                        | true =>
                            simp only [bB', ↓reduceIte] at eB
                            have hans : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ wantY x w = wantY := by
                              cases wantY <;> simp [soupSideFn, hup, bL', bA', bB']
                            rw [hans]
                            cases wantY <;>
                              exact sb_weaken (sb_seq2_0 eu (sb_ifPop_true hst1_tag (sb_ifPop_empty hst2_tag
                                (sb_seq1 epz (sb_seq2_0 eL (sb_seq2_0 eA (sb_seq2_0 eB (sb_ret _ st3))))))))
                                (by rw [hC_eq]; omega)

private theorem bmClock_mono {ct₁ kt₁ ct₂ kt₂ : Nat} (h1 : ct₁ ≤ ct₂) (h2 : kt₁ ≤ kt₂) (z : Word) :
    bmClock ct₁ kt₁ z ≤ bmClock ct₂ kt₂ z := by
  simp only [bmClock]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Characterization `SOUP = OUP ∩ co-OUP` (Hirsch `TR26-352` Proposition 6.6): `L ∈ InBM_SOUP`
if and only if both `L` and `!L` belong to `InBM_OUP`, via `0^n`-gated witness selection. -/
theorem inBM_SOUP_iff_inBM_OUP_and_coOUP (L : Word → Bool) :
    InBM_SOUP L ↔ InBM_OUP L ∧ InBM_OUP (fun x => !L x) := by
  constructor
  · intro hS
    rcases hS with ⟨pY, pZ, cw, kw, ct, kt, hspec⟩
    refine ⟨⟨pY, cw, kw, ct, kt, fun n => ?_⟩, ⟨pZ, cw, kw, ct, kt, fun n => ?_⟩⟩
    · obtain ⟨w, hw, hws⟩ := hspec n
      exact ⟨w, hw, fun x hx => ⟨fun hLx => ⟨((hws x hx).1 hLx).1, ((hws x hx).1 hLx).2.1⟩,
        fun hLf => ((hws x hx).2 hLf).2.2⟩⟩
    · obtain ⟨w, hw, hws⟩ := hspec n
      refine ⟨w, hw, fun x hx => ⟨fun hLc => ?_, fun hLcF w' hw' => ?_⟩⟩
      · have hLf : L x = false := by cases h : L x <;> simp_all
        exact ⟨((hws x hx).2 hLf).1, ((hws x hx).2 hLf).2.1⟩
      · have hLx : L x = true := by cases h : L x <;> simp_all
        exact ((hws x hx).1 hLx).2.2 w' hw'
  · rintro ⟨⟨p₁, c₁, k₁, ct₁, kt₁, hO₁⟩, ⟨p₂, c₂, k₂, ct₂, kt₂, hO₂⟩⟩
    obtain ⟨CY, DY, hBY⟩ := sb_soupSideBlock p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true
    obtain ⟨CZ, DZ, hBZ⟩ := sb_soupSideBlock p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false
    obtain ⟨pY_raw, ctY, ktY, hpY⟩ := sbCompilePairDecider 13 _
      (soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true) CY DY hBY
    obtain ⟨pZ_raw, ctZ, ktZ, hpZ⟩ := sbCompilePairDecider 13 _
      (soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false) CZ DZ hBZ
    let ct := max ctY ctZ
    let kt := max ktY ktZ
    let cw := max c₁ c₂ + 3
    let kw := max k₁ k₂
    refine ⟨pY_raw, pZ_raw, cw, kw, ct, kt, fun n => ?_⟩
    obtain ⟨u_n, hu_len, hu_spec⟩ := hO₁ n
    obtain ⟨v_n, hv_len, hv_spec⟩ := hO₂ n
    have h1_kw : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow _ _ (by omega)
    have hp1 : (n + 1) ^ k₁ ≤ (n + 1) ^ kw := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (n + 1) ^ k₂ ≤ (n + 1) ^ kw := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    let x₀ := List.replicate n false
    have hx₀ : x₀.length = n := List.length_replicate
    have hYmono : ∀ x w : Word, BinaryMachine.evaluate pY_raw (pairPacket x w)
        (bmClock ct kt (pairPacket x w)) =
        some (soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x w) := fun x w =>
      evaluate_mono_fuel (bmClock_mono (le_max_left _ _) (le_max_left _ _) (pairPacket x w)) (hpY x w)
    have hZmono : ∀ x w : Word, BinaryMachine.evaluate pZ_raw (pairPacket x w)
        (bmClock ct kt (pairPacket x w)) =
        some (soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x w) := fun x w =>
      evaluate_mono_fuel (bmClock_mono (le_max_right _ _) (le_max_right _ _) (pairPacket x w)) (hpZ x w)
    cases hL0 : L x₀ with
    | true =>
        have hw_n : (pairPacket [true] u_n).length ≤ cw * (n + 1) ^ kw := by
          rw [pairPacket_length]
          have : c₁ * (n + 1) ^ k₁ ≤ max c₁ c₂ * (n + 1) ^ kw :=
            Nat.mul_le_mul (le_max_left _ _) hp1
          have hcw : cw * (n + 1) ^ kw = max c₁ c₂ * (n + 1) ^ kw + 3 * (n + 1) ^ kw := by
            dsimp [cw]; ring
          rw [hcw]; simp only [List.length_singleton]; omega
        obtain ⟨hu0_t, hu0_u⟩ := (hu_spec x₀ hx₀).1 hL0
        have hv0_f : ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ →
            BinaryMachine.evaluate p₂ (pairPacket x₀ v') (bmClock ct₂ kt₂ (pairPacket x₀ v')) =
              some false :=
          (hv_spec x₀ hx₀).2 (by simp [hL0])
        refine ⟨pairPacket [true] u_n, hw_n, fun x hx => ⟨?_, ?_⟩⟩
        · intro hLx
          obtain ⟨hux_t, _⟩ := (hu_spec x hx).1 hLx
          refine ⟨?_, fun w' _ hne => ?_, fun w' _ => ?_⟩
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x (pairPacket [true] u_n) = true := by
              simp [soupSideFn, unpackPairProof_pairProof, hx, hu_len, x₀, hu0_t, hux_t]
            rw [hYmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · have := hv0_f sub (hx ▸ hl)
                        simp [soupSideFn, hup, x₀, hx, this]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · have hsub_ne : sub ≠ u_n := fun hs => hne
                          (by have := unpackPairProof_eq_pairProof hup; rw [hs] at this; simpa [pairPacket] using this)
                        simp [soupSideFn, hup, x₀, hx, hu0_u sub (hx ▸ hl) hsub_ne]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hYmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · simp [soupSideFn, hup, x₀, hx, hv0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · by_cases hsu : sub = u_n
                        · subst hsu; simp [soupSideFn, hup, hx, hux_t]
                        · simp [soupSideFn, hup, x₀, hx, hu0_u sub (hx ▸ hl) hsu]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hZmono, this]
        · intro hLx
          have hux_f := (hu_spec x hx).2 hLx
          refine ⟨?_, fun w' _ hne => ?_, fun w' _ => ?_⟩
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x (pairPacket [true] u_n) = true := by
              simp [soupSideFn, unpackPairProof_pairProof, hx, hu_len, x₀, hu0_t, hux_f u_n hu_len]
            rw [hZmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · simp [soupSideFn, hup, x₀, hx, hv0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · have hsub_ne : sub ≠ u_n := fun hs => hne
                          (by have := unpackPairProof_eq_pairProof hup; rw [hs] at this; simpa [pairPacket] using this)
                        simp [soupSideFn, hup, x₀, hx, hu0_u sub (hx ▸ hl) hsub_ne]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hZmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · simp [soupSideFn, hup, x₀, hx, hv0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · simp [soupSideFn, hup, hux_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hYmono, this]
    | false =>
        have hw_n : (pairPacket [false] v_n).length ≤ cw * (n + 1) ^ kw := by
          rw [pairPacket_length]
          have : c₂ * (n + 1) ^ k₂ ≤ max c₁ c₂ * (n + 1) ^ kw :=
            Nat.mul_le_mul (le_max_right _ _) hp2
          have hcw : cw * (n + 1) ^ kw = max c₁ c₂ * (n + 1) ^ kw + 3 * (n + 1) ^ kw := by
            dsimp [cw]; ring
          rw [hcw]; simp only [List.length_singleton]; omega
        obtain ⟨hv0_t, hv0_u⟩ := (hv_spec x₀ hx₀).1 (by simp [hL0])
        have hu0_f := (hu_spec x₀ hx₀).2 hL0
        refine ⟨pairPacket [false] v_n, hw_n, fun x hx => ⟨?_, ?_⟩⟩
        · intro hLx
          have hvx_f := (hv_spec x hx).2 (by simp [hLx])
          refine ⟨?_, fun w' _ hne => ?_, fun w' _ => ?_⟩
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x (pairPacket [false] v_n) = true := by
              simp [soupSideFn, unpackPairProof_pairProof, hx, hv_len, x₀, hv0_t, hvx_f v_n hv_len]
            rw [hYmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · have hsub_ne : sub ≠ v_n := fun hs => hne
                          (by have := unpackPairProof_eq_pairProof hup; rw [hs] at this; simpa [pairPacket] using this)
                        simp [soupSideFn, hup, x₀, hx, hv0_u sub (hx ▸ hl) hsub_ne]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · simp [soupSideFn, hup, x₀, hx, hu0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hYmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · simp [soupSideFn, hup, hvx_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · simp [soupSideFn, hup, x₀, hx, hu0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hZmono, this]
        · intro hLx
          obtain ⟨hvx_t, _⟩ := (hv_spec x hx).1 (by simp [hLx])
          refine ⟨?_, fun w' _ hne => ?_, fun w' _ => ?_⟩
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x (pairPacket [false] v_n) = true := by
              simp [soupSideFn, unpackPairProof_pairProof, hx, hv_len, x₀, hv0_t, hvx_t]
            rw [hZmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ false x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · have hsub_ne : sub ≠ v_n := fun hs => hne
                          (by have := unpackPairProof_eq_pairProof hup; rw [hs] at this; simpa [pairPacket] using this)
                        simp [soupSideFn, hup, x₀, hx, hv0_u sub (hx ▸ hl) hsub_ne]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · simp [soupSideFn, hup, x₀, hx, hu0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hZmono, this]
          · have : soupSideFn p₁ p₂ c₁ k₁ ct₁ kt₁ c₂ k₂ ct₂ kt₂ true x w' = false := by
              cases hup : unpackPairProof w' with
              | none => simp [soupSideFn, hup]
              | some pr =>
                  rcases pr with ⟨tg, sub⟩
                  rcases tg with _ | ⟨b, _ | _⟩
                  · simp [soupSideFn, hup]
                  · cases b
                    · by_cases hl : sub.length ≤ c₂ * (x.length + 1) ^ k₂
                      · by_cases hsv : sub = v_n
                        · subst hsv; simp [soupSideFn, hup, hx, hvx_t]
                        · simp [soupSideFn, hup, x₀, hx, hv0_u sub (hx ▸ hl) hsv]
                      · simp [soupSideFn, hup, hl]
                    · by_cases hl : sub.length ≤ c₁ * (x.length + 1) ^ k₁
                      · simp [soupSideFn, hup, x₀, hx, hu0_f sub (hx ▸ hl)]
                      · simp [soupSideFn, hup, hl]
                  · simp [soupSideFn, hup]
            rw [hYmono, this]

/-- Closure of `InBM_P_Clocked` under complementation (`!L`). -/
theorem inBM_P_Clocked_not {L : Word → Bool} (h : InBM_P_Clocked L) :
    InBM_P_Clocked (fun x => !L x) := by
  rcases h with ⟨p, ct, kt, hp⟩
  let rX : Fin 15 := ⟨12, by omega⟩
  let dec : StackBlock 15 2 := sbSeq3 (sbRunClockedBM p ct kt 3 rX) (sbRet 0) (sbRet 1) (sbRet 0)
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly p ct kt 3 rX (by simp [rX])
  refine sbCompileDecider 0 dec (fun x => !L x) (Cd + 2) (max Dd 1) (fun x => ?_)
  let st0 : SBState 15 := fun i => if i.val = 12 then x else []
  have ebm := hBM st0 (fun r hr => by dsimp [st0]; simp [show r.val ≠ 12 by omega])
  have hrx : st0 rX = x := by simp [st0, rX]
  rw [hrx, hp x] at ebm
  have h1 : 1 ≤ (x.length + 2) ^ max Dd 1 := Nat.one_le_pow _ _ (by omega)
  have hpow : (x.length + 2) ^ Dd ≤ (x.length + 2) ^ max Dd 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hc : Cd * (x.length + 2) ^ Dd ≤ Cd * (x.length + 2) ^ max Dd 1 :=
    Nat.mul_le_mul_left Cd hpow
  cases hLx : L x with
  | false =>
      rw [hLx] at ebm
      exact ⟨st0, sb_weaken (sb_seq3_1 ebm (sb_ret 1 st0)) (by simp; rw [Nat.add_mul]; omega)⟩
  | true =>
      rw [hLx] at ebm
      exact ⟨st0, sb_weaken (sb_seq3_0 ebm (sb_ret 0 st0)) (by simp; rw [Nat.add_mul]; omega)⟩

/-- Closure of `InBM_SOUP` under complementation (`!L`): swaps `p_Y` and `p_Z`. -/
theorem inBM_SOUP_not {L : Word → Bool} (h : InBM_SOUP L) : InBM_SOUP (fun x => !L x) := by
  rw [inBM_SOUP_iff_inBM_OUP_and_coOUP] at h ⊢
  exact ⟨h.2, by simpa using h.1⟩

private def soupBinOpBlock (pY₁ pZ₁ : BinaryMachine.Program) (c₁ k₁ ct₁ kt₁ : Nat)
    (pY₂ pZ₂ : BinaryMachine.Program) (c₂ k₂ ct₂ kt₂ : Nat)
    (g : Bool → Bool → Bool) (want : Bool) : StackBlock 26 2 :=
  let rX : Fin 26 := ⟨12, by omega⟩
  let rW : Fin 26 := ⟨13, by omega⟩
  let rW1 : Fin 26 := ⟨14, by omega⟩
  let rW2 : Fin 26 := ⟨15, by omega⟩
  let rArg : Fin 26 := ⟨16, by omega⟩
  let rO1 : Fin 26 := ⟨17, by omega⟩
  let rO2 : Fin 26 := ⟨18, by omega⟩
  let rBa : Fin 26 := ⟨19, by omega⟩
  let rPw : Fin 26 := ⟨20, by omega⟩
  let rS1 : Fin 26 := ⟨21, by omega⟩
  let rS2 : Fin 26 := ⟨22, by omega⟩
  let dec2 (a₁ : Bool) : StackBlock 26 2 :=
    sbSeq2 (sbCallPairBM pY₂ ct₂ kt₂ 14 rX rW2 rArg rS1)
      (sbSeq2 (sbCallPairBM pZ₂ ct₂ kt₂ 14 rX rW2 rArg rS1) (sbRet 0)
        (if g a₁ true == want then sbRet 1 else sbRet 0))
      (sbSeq2 (sbCallPairBM pZ₂ ct₂ kt₂ 14 rX rW2 rArg rS1)
        (if g a₁ false == want then sbRet 1 else sbRet 0) (sbRet 0))
  sbSeq2 (sbUnpackPairTotal 26 rW rW1 rW2 rS1)
    (sbSeq2 (sbCheckPolyLen true 26 c₁ k₁ rX rW1 rO1 rO2 rBa rPw rS1 rS2)
      (sbSeq2 (sbCheckPolyLen true 26 c₂ k₂ rX rW2 rO1 rO2 rBa rPw rS1 rS2)
        (sbSeq2 (sbCallPairBM pY₁ ct₁ kt₁ 14 rX rW1 rArg rS1)
          (sbSeq2 (sbCallPairBM pZ₁ ct₁ kt₁ 14 rX rW1 rArg rS1) (sbRet 0) (dec2 true))
          (sbSeq2 (sbCallPairBM pZ₁ ct₁ kt₁ 14 rX rW1 rArg rS1) (dec2 false) (sbRet 0)))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private def soupBinOpFn (pY₁ pZ₁ : BinaryMachine.Program) (c₁ k₁ ct₁ kt₁ : Nat)
    (pY₂ pZ₂ : BinaryMachine.Program) (c₂ k₂ ct₂ kt₂ : Nat)
    (g : Bool → Bool → Bool) (want : Bool) (x w : Word) : Bool :=
  match unpackPairProof w with
  | some (w₁, w₂) =>
      let bY1 := decide (BinaryMachine.evaluate pY₁ (pairPacket x w₁)
        (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true)
      let bZ1 := decide (BinaryMachine.evaluate pZ₁ (pairPacket x w₁)
        (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true)
      let bY2 := decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
        (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)
      let bZ2 := decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
        (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)
      decide (w₁.length ≤ c₁ * (x.length + 1) ^ k₁) &&
      decide (w₂.length ≤ c₂ * (x.length + 1) ^ k₂) &&
      (bY1 != bZ1) && (bY2 != bZ2) && (g bY1 bY2 == want)
  | none => false

private theorem sb_soupBinOpBlock (pY₁ pZ₁ : BinaryMachine.Program) (c₁ k₁ ct₁ kt₁ : Nat)
    (pY₂ pZ₂ : BinaryMachine.Program) (c₂ k₂ ct₂ kt₂ : Nat)
    (g : Bool → Bool → Bool) (want : Bool) :
    ∃ C D : Nat, ∀ x w : Word, ∃ st',
      SB (soupBinOpBlock pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want)
        (fun i : Fin 26 => if i.val = 12 then x else if i.val = 13 then w else [])
        (if soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w then 1 else 0)
        st' (C * (x.length + w.length + 2) ^ D) := by
  let rX : Fin 26 := ⟨12, by omega⟩
  let rW : Fin 26 := ⟨13, by omega⟩
  let rW1 : Fin 26 := ⟨14, by omega⟩
  let rW2 : Fin 26 := ⟨15, by omega⟩
  let rArg : Fin 26 := ⟨16, by omega⟩
  let rO1 : Fin 26 := ⟨17, by omega⟩
  let rO2 : Fin 26 := ⟨18, by omega⟩
  let rBa : Fin 26 := ⟨19, by omega⟩
  let rPw : Fin 26 := ⟨20, by omega⟩
  let rS1 : Fin 26 := ⟨21, by omega⟩
  let rS2 : Fin 26 := ⟨22, by omega⟩
  obtain ⟨CL1, DL1, hCL1⟩ := sb_checkPolyLen true 26 c₁ k₁ (rX := rX) (rW := rW1)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨CL2, DL2, hCL2⟩ := sb_checkPolyLen true 26 c₂ k₂ (rX := rX) (rW := rW2)
    (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide)
  obtain ⟨CY1, DY1, hCY1⟩ := sb_callPairBM pY₁ ct₁ kt₁ 14
    (rA := rX) (rB := rW1) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CZ1, DZ1, hCZ1⟩ := sb_callPairBM pZ₁ ct₁ kt₁ 14
    (rA := rX) (rB := rW1) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CY2, DY2, hCY2⟩ := sb_callPairBM pY₂ ct₂ kt₂ 14
    (rA := rX) (rB := rW2) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  obtain ⟨CZ2, DZ2, hCZ2⟩ := sb_callPairBM pZ₂ ct₂ kt₂ 14
    (rA := rX) (rB := rW2) (rArg := rArg) (rScr := rS1) (by simp [rArg]) (by decide)
  let Dtot := max (max DL1 DL2) (max (max DY1 DZ1) (max (max DY2 DZ2) 1))
  let Ctot := CL1 + CL2 + CY1 + CZ1 + CY2 + CZ2 + 30
  refine ⟨Ctot, Dtot, fun x w => ?_⟩
  let st0 : SBState 26 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
  obtain ⟨st1, eu, hsome, _⟩ := sb_unpackPairTotal (k := 26) (pkt := rW) (rU := rW1)
    (rV := rW2) (rScr := rS1) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
    (sb_fin_ne (by decide)) (sb_fin_ne (by decide)) (sb_fin_ne (by decide))
    (sb_fin_ne (by decide)) st0 rfl rfl rfl
  let m := x.length + w.length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
  have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
  have hC_eq : Ctot * m ^ Dtot = CL1 * m ^ Dtot + CL2 * m ^ Dtot + CY1 * m ^ Dtot +
      CZ1 * m ^ Dtot + CY2 * m ^ Dtot + CZ2 * m ^ Dtot + 30 * m ^ Dtot := by
    dsimp [Ctot]; ring
  cases hup : unpackPairProof w with
  | none =>
      have hw0 : st0 rW = w := rfl; rw [hw0, hup] at eu
      have hf : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w = false := by
        simp [soupBinOpFn, hup]
      rw [hf]
      refine ⟨st1, sb_weaken (sb_seq2_1 eu (sb_ret 0 st1)) ?_⟩
      rw [hC_eq]; omega
  | some ww =>
      rcases ww with ⟨w₁, w₂⟩
      have hw0 : st0 rW = w := rfl; rw [hw0, hup] at eu
      have hst1 := hsome w₁ w₂ hup
      have hlen := unpackPairProof_lengths (by simpa [hw0] using hup)
      have hst1_cl : ∀ r : Fin 26, r.val < 12 → st1 r = [] := fun r hr => by
        rw [hst1]
        have hne14 : r ≠ 14 := sb_fin_ne (by simp; omega)
        have hne15 : r ≠ 15 := sb_fin_ne (by simp; omega)
        simp [sbUpd, st0, rW, rW1, rW2, hne14, hne15,
          show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
      have hst1_x : st1 rX = x := by rw [hst1]; simp [sbUpd, st0, rX, rW, rW1, rW2]
      have hst1_w1 : st1 rW1 = w₁ := by rw [hst1]; simp [sbUpd, rW1, rW2]
      have hst1_w2 : st1 rW2 = w₂ := by rw [hst1]; simp [sbUpd, rW2]
      have hst1_m : ∀ r : Fin 26, 16 ≤ r.val → r.val ≤ 22 → st1 r = [] := fun r h1 h2 => by
        rw [hst1]
        have hn12 : r.val ≠ 12 := by omega
        have hn13 : r.val ≠ 13 := by omega
        have hn14 : r ≠ 14 := sb_fin_ne (by simp; omega)
        have hn15 : r ≠ 15 := sb_fin_ne (by simp; omega)
        simp [sbUpd, st0, rW, rW1, rW2, hn12, hn13, hn14, hn15]
      have hb1 : x.length + w₁.length + 2 ≤ m := by dsimp [m]; omega
      have hb2 : x.length + w₂.length + 2 ≤ m := by dsimp [m]; omega
      have eL1 := hCL1 st1 (hst1_m rO1 (by decide) (by decide)) (hst1_m rO2 (by decide) (by decide))
        (hst1_m rBa (by decide) (by decide)) (hst1_m rPw (by decide) (by decide))
        (hst1_m rS1 (by decide) (by decide)) (hst1_m rS2 (by decide) (by decide))
      have eL2 := hCL2 st1 (hst1_m rO1 (by decide) (by decide)) (hst1_m rO2 (by decide) (by decide))
        (hst1_m rBa (by decide) (by decide)) (hst1_m rPw (by decide) (by decide))
        (hst1_m rS1 (by decide) (by decide)) (hst1_m rS2 (by decide) (by decide))
      have eY1 := hCY1 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
      have eZ1 := hCZ1 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
      have eY2 := hCY2 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
      have eZ2 := hCZ2 st1 hst1_cl (hst1_m rArg (by decide) (by decide)) (hst1_m rS1 (by decide) (by decide))
      rw [hst1_x, hst1_w1] at eL1 eY1 eZ1; rw [hst1_x, hst1_w2] at eL2 eY2 eZ2
      have bL1 : CL1 * (x.length + w₁.length + 2) ^ DL1 ≤ CL1 * m ^ Dtot :=
        Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hb1 DL1)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      have bL2 : CL2 * (x.length + w₂.length + 2) ^ DL2 ≤ CL2 * m ^ Dtot :=
        Nat.mul_le_mul_left CL2 (le_trans (Nat.pow_le_pow_left hb2 DL2)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      have bY1 : CY1 * (x.length + w₁.length + 2) ^ DY1 ≤ CY1 * m ^ Dtot :=
        Nat.mul_le_mul_left CY1 (le_trans (Nat.pow_le_pow_left hb1 DY1)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      have bZ1 : CZ1 * (x.length + w₁.length + 2) ^ DZ1 ≤ CZ1 * m ^ Dtot :=
        Nat.mul_le_mul_left CZ1 (le_trans (Nat.pow_le_pow_left hb1 DZ1)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      have bY2 : CY2 * (x.length + w₂.length + 2) ^ DY2 ≤ CY2 * m ^ Dtot :=
        Nat.mul_le_mul_left CY2 (le_trans (Nat.pow_le_pow_left hb2 DY2)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      have bZ2 : CZ2 * (x.length + w₂.length + 2) ^ DZ2 ≤ CZ2 * m ^ Dtot :=
        Nat.mul_le_mul_left CZ2 (le_trans (Nat.pow_le_pow_left hb2 DZ2)
          (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
      simp only [↓reduceIte] at eL1 eL2
      refine ⟨st1, ?_⟩
      cases hbl1 : decide (w₁.length ≤ c₁ * (x.length + 1) ^ k₁)
      · simp only [hbl1, Bool.false_eq_true, ↓reduceIte] at eL1
        have hf : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w = false := by
          simp [soupBinOpFn, hup, hbl1]
        rw [hf]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_1 eL1 (sb_ret 0 st1))) (by rw [hC_eq]; omega)
      · simp only [hbl1, ↓reduceIte] at eL1
        cases hbl2 : decide (w₂.length ≤ c₂ * (x.length + 1) ^ k₂)
        · simp only [hbl2, Bool.false_eq_true, ↓reduceIte] at eL2
          have hf : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w = false := by
            simp [soupBinOpFn, hup, hbl2]
          rw [hf]; exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL1 (sb_seq2_1 eL2 (sb_ret 0 st1))))
            (by rw [hC_eq]; omega)
        · simp only [hbl2, ↓reduceIte] at eL2
          have hdec2 : ∀ (a₁ : Bool),
              SB (sbSeq2 (sbCallPairBM pY₂ ct₂ kt₂ 14 rX rW2 rArg rS1)
                  (sbSeq2 (sbCallPairBM pZ₂ ct₂ kt₂ 14 rX rW2 rArg rS1) (sbRet (0 : Fin 2))
                    (if g a₁ true == want then sbRet 1 else sbRet 0))
                  (sbSeq2 (sbCallPairBM pZ₂ ct₂ kt₂ 14 rX rW2 rArg rS1)
                    (if g a₁ false == want then sbRet 1 else sbRet 0) (sbRet 0)))
                st1 (if (decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) !=
                    decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) &&
                    (g a₁ (decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) == want)
                  then 1 else 0)
                st1 (CY2 * (x.length + w₂.length + 2) ^ DY2 + CZ2 * (x.length + w₂.length + 2) ^ DZ2 + 2) := by
            intro a₁
            cases hby2 : decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) <;>
            cases hbz2 : decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
                (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) <;>
            simp only [hby2, hbz2] at eY2 eZ2 ⊢
            · exact sb_weaken (sb_seq2_1 eY2 (sb_seq2_1 eZ2 (sb_ret 0 st1))) (by omega)
            · cases hgw : (g a₁ false == want)
              · exact sb_weaken (sb_seq2_1 eY2 (sb_seq2_0 eZ2 (by simp; exact sb_ret 0 st1))) (by omega)
              · exact sb_weaken (sb_seq2_1 eY2 (sb_seq2_0 eZ2 (by simp; exact sb_ret 1 st1))) (by omega)
            · cases hgw : (g a₁ true == want)
              · exact sb_weaken (sb_seq2_0 eY2 (sb_seq2_1 eZ2 (by simp; exact sb_ret 0 st1))) (by omega)
              · exact sb_weaken (sb_seq2_0 eY2 (sb_seq2_1 eZ2 (by simp; exact sb_ret 1 st1))) (by omega)
            · exact sb_weaken (sb_seq2_0 eY2 (sb_seq2_0 eZ2 (sb_ret 0 st1))) (by omega)
          cases hby1 : decide (BinaryMachine.evaluate pY₁ (pairPacket x w₁)
              (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true) <;>
          cases hbz1 : decide (BinaryMachine.evaluate pZ₁ (pairPacket x w₁)
              (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true) <;>
          simp only [hby1, hbz1] at eY1 eZ1
          · have hf : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w = false := by
              simp [soupBinOpFn, hup, hby1, hbz1]
            rw [hf]
            exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL1 (sb_seq2_0 eL2
              (sb_seq2_1 eY1 (sb_seq2_1 eZ1 (sb_ret 0 st1)))))) (by rw [hC_eq]; omega)
          · have ed := hdec2 false
            have hans : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w =
                ((decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) !=
                  decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) &&
                  (g false (decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) == want)) := by
              simp [soupBinOpFn, hup, hbl1, hbl2, hby1, hbz1]
            rw [hans]
            exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL1 (sb_seq2_0 eL2
              (sb_seq2_1 eY1 (sb_seq2_0 eZ1 ed))))) (by rw [hC_eq]; omega)
          · have ed := hdec2 true
            have hans : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w =
                ((decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) !=
                  decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) &&
                  (g true (decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
                    (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true)) == want)) := by
              simp [soupBinOpFn, hup, hbl1, hbl2, hby1, hbz1]
            rw [hans]
            exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL1 (sb_seq2_0 eL2
              (sb_seq2_0 eY1 (sb_seq2_1 eZ1 ed))))) (by rw [hC_eq]; omega)
          · have hf : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w = false := by
              simp [soupBinOpFn, hup, hby1, hbz1]
            rw [hf]
            exact sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL1 (sb_seq2_0 eL2
              (sb_seq2_0 eY1 (sb_seq2_0 eZ1 (sb_ret 0 st1)))))) (by rw [hC_eq]; omega)

/-- Closure of `InBM_SOUP` under any binary Boolean connective `g : Bool → Bool → Bool`: combines
both shared witnesses via `pairPacket w₁ w₂` and verifies both components on `true` and `false`. -/
theorem inBM_SOUP_binOp (g : Bool → Bool → Bool) {L₁ L₂ : Word → Bool}
    (h₁ : InBM_SOUP L₁) (h₂ : InBM_SOUP L₂) :
    InBM_SOUP (fun x => g (L₁ x) (L₂ x)) := by
  rcases h₁ with ⟨pY₁, pZ₁, c₁, k₁, ct₁, kt₁, hs₁⟩
  rcases h₂ with ⟨pY₂, pZ₂, c₂, k₂, ct₂, kt₂, hs₂⟩
  obtain ⟨CY, DY, hBY⟩ := sb_soupBinOpBlock pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g true
  obtain ⟨CZ, DZ, hBZ⟩ := sb_soupBinOpBlock pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g false
  obtain ⟨pY_r, ctY, ktY, hpY⟩ := sbCompilePairDecider 11 _
    (soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g true) CY DY hBY
  obtain ⟨pZ_r, ctZ, ktZ, hpZ⟩ := sbCompilePairDecider 11 _
    (soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g false) CZ DZ hBZ
  let ct := max ctY ctZ
  let kt := max ktY ktZ
  let cw := 2 * c₁ + c₂ + 1
  let kw := max k₁ k₂
  refine ⟨pY_r, pZ_r, cw, kw, ct, kt, fun n => ?_⟩
  obtain ⟨w₁, hw₁, sp₁⟩ := hs₁ n
  obtain ⟨w₂, hw₂, sp₂⟩ := hs₂ n
  have h1_kw : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow _ _ (by omega)
  have hpow1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left k₁ k₂))
  have hpow2 := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right k₁ k₂))
  have hwn : (pairPacket w₁ w₂).length ≤ cw * (n + 1) ^ kw := by
    rw [pairPacket_length]
    have h1w : w₁.length ≤ c₁ * (n + 1) ^ kw := le_trans hw₁ hpow1
    have h2w : w₂.length ≤ c₂ * (n + 1) ^ kw := le_trans hw₂ hpow2
    calc 2 * w₁.length + w₂.length + 1
      _ ≤ 2 * (c₁ * (n + 1) ^ kw) + c₂ * (n + 1) ^ kw + 1 := by omega
      _ ≤ 2 * (c₁ * (n + 1) ^ kw) + c₂ * (n + 1) ^ kw + (n + 1) ^ kw := by omega
      _ = cw * (n + 1) ^ kw := by dsimp [cw]; ring
  have hYm : ∀ x w : Word, BinaryMachine.evaluate pY_r (pairPacket x w) (bmClock ct kt (pairPacket x w)) =
      some (soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g true x w) := fun x w =>
    evaluate_mono_fuel (bmClock_mono (le_max_left _ _) (le_max_left _ _) (pairPacket x w)) (hpY x w)
  have hZm : ∀ x w : Word, BinaryMachine.evaluate pZ_r (pairPacket x w) (bmClock ct kt (pairPacket x w)) =
      some (soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g false x w) := fun x w =>
    evaluate_mono_fuel (bmClock_mono (le_max_right _ _) (le_max_right _ _) (pairPacket x w)) (hpZ x w)
  have h_only : ∀ (x : Word) (hx : x.length = n) (want : Bool) (w' : Word),
      (soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g want x w' = true) ↔
      (w' = pairPacket w₁ w₂ ∧ g (L₁ x) (L₂ x) = want) := by
    intro x hx want w'
    constructor
    · intro htr
      cases hup : unpackPairProof w' with
      | none => simp [soupBinOpFn, hup] at htr
      | some ww =>
          rcases ww with ⟨u₁, u₂⟩
          have hw'_eq : w' = pairPacket u₁ u₂ := by
            simpa [pairPacket] using unpackPairProof_eq_pairProof hup
          simp only [soupBinOpFn, hup, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at htr
          rcases htr with ⟨⟨⟨⟨hl1, hl2⟩, hd1⟩, hd2⟩, hgw⟩
          have hu1 : u₁ = w₁ := by
            cases ha1 : L₁ x with
            | true =>
                obtain ⟨_, hq1, hzf⟩ := (sp₁ x hx).1 ha1
                by_cases hu : u₁ = w₁
                · exact hu
                · exfalso
                  have h1f := hq1 u₁ (hx ▸ hl1) hu
                  have h2f := hzf u₁ (hx ▸ hl1)
                  simp [h1f, h2f] at hd1
            | false =>
                obtain ⟨_, hq1, hyf⟩ := (sp₁ x hx).2 ha1
                by_cases hu : u₁ = w₁
                · exact hu
                · exfalso
                  have h1f := hq1 u₁ (hx ▸ hl1) hu
                  have h2f := hyf u₁ (hx ▸ hl1)
                  simp [h1f, h2f] at hd1
          have hu2 : u₂ = w₂ := by
            cases ha2 : L₂ x with
            | true =>
                obtain ⟨_, hq2, hzf⟩ := (sp₂ x hx).1 ha2
                by_cases hu : u₂ = w₂
                · exact hu
                · exfalso
                  have h1f := hq2 u₂ (hx ▸ hl2) hu
                  have h2f := hzf u₂ (hx ▸ hl2)
                  simp [h1f, h2f] at hd2
            | false =>
                obtain ⟨_, hq2, hyf⟩ := (sp₂ x hx).2 ha2
                by_cases hu : u₂ = w₂
                · exact hu
                · exfalso
                  have h1f := hq2 u₂ (hx ▸ hl2) hu
                  have h2f := hyf u₂ (hx ▸ hl2)
                  simp [h1f, h2f] at hd2
          rw [hu1, hu2] at hw'_eq hgw
          refine ⟨hw'_eq, ?_⟩
          have hb1 : decide (BinaryMachine.evaluate pY₁ (pairPacket x w₁)
              (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true) = L₁ x := by
            cases ha1 : L₁ x with
            | true => simp [((sp₁ x hx).1 ha1).1]
            | false => simp [((sp₁ x hx).2 ha1).2.2 w₁ hw₁]
          have hb2 : decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
              (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) = L₂ x := by
            cases ha2 : L₂ x with
            | true => simp [((sp₂ x hx).1 ha2).1]
            | false => simp [((sp₂ x hx).2 ha2).2.2 w₂ hw₂]
          rw [hb1, hb2] at hgw
          simpa using hgw
    · rintro ⟨rfl, rfl⟩
      have hb1 : decide (BinaryMachine.evaluate pY₁ (pairPacket x w₁)
          (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true) = L₁ x ∧
          decide (BinaryMachine.evaluate pZ₁ (pairPacket x w₁)
          (bmClock ct₁ kt₁ (pairPacket x w₁)) = some true) = !L₁ x := by
        cases ha1 : L₁ x with
        | true =>
            obtain ⟨ht, _, hf⟩ := (sp₁ x hx).1 ha1
            simp [ht, hf w₁ hw₁]
        | false =>
            obtain ⟨ht, _, hf⟩ := (sp₁ x hx).2 ha1
            simp [ht, hf w₁ hw₁]
      have hb2 : decide (BinaryMachine.evaluate pY₂ (pairPacket x w₂)
          (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) = L₂ x ∧
          decide (BinaryMachine.evaluate pZ₂ (pairPacket x w₂)
          (bmClock ct₂ kt₂ (pairPacket x w₂)) = some true) = !L₂ x := by
        cases ha2 : L₂ x with
        | true =>
            obtain ⟨ht, _, hf⟩ := (sp₂ x hx).1 ha2
            simp [ht, hf w₂ hw₂]
        | false =>
            obtain ⟨ht, _, hf⟩ := (sp₂ x hx).2 ha2
            simp [ht, hf w₂ hw₂]
      simp [soupBinOpFn, unpackPairProof_pairProof, hx, hw₁, hw₂, hb1.1, hb1.2, hb2.1, hb2.2]
  refine ⟨pairPacket w₁ w₂, hwn, fun x hx => ⟨?_, ?_⟩⟩
  · intro hg
    change g (L₁ x) (L₂ x) = true at hg
    refine ⟨by rw [hYm, ((h_only x hx true (pairPacket w₁ w₂)).mpr ⟨rfl, hg⟩)], fun w' _ hne => ?_, fun w' _ => ?_⟩
    · cases hfn : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g true x w' with
      | false => rw [hYm, hfn]
      | true => exact absurd ((h_only x hx true w').mp hfn).1 hne
    · cases hfn : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g false x w' with
      | false => rw [hZm, hfn]
      | true => have hgf := ((h_only x hx false w').mp hfn).2; rw [hg] at hgf; exact Bool.noConfusion hgf
  · intro hg
    change g (L₁ x) (L₂ x) = false at hg
    refine ⟨by rw [hZm, ((h_only x hx false (pairPacket w₁ w₂)).mpr ⟨rfl, hg⟩)], fun w' _ hne => ?_, fun w' _ => ?_⟩
    · cases hfn : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g false x w' with
      | false => rw [hZm, hfn]
      | true => exact absurd ((h_only x hx false w').mp hfn).1 hne
    · cases hfn : soupBinOpFn pY₁ pZ₁ c₁ k₁ ct₁ kt₁ pY₂ pZ₂ c₂ k₂ ct₂ kt₂ g true x w' with
      | false => rw [hYm, hfn]
      | true => have hgt := ((h_only x hx true w').mp hfn).2; rw [hg] at hgt; exact Bool.noConfusion hgt

/-- Closure of `InBM_SOUP` under intersection (`L₁ && L₂`). -/
theorem inBM_SOUP_and {L₁ L₂ : Word → Bool} (h₁ : InBM_SOUP L₁) (h₂ : InBM_SOUP L₂) :
    InBM_SOUP (fun x => L₁ x && L₂ x) :=
  inBM_SOUP_binOp (· && ·) h₁ h₂

/-- Closure of `InBM_SOUP` under union (`L₁ || L₂`). -/
theorem inBM_SOUP_or {L₁ L₂ : Word → Bool} (h₁ : InBM_SOUP L₁) (h₂ : InBM_SOUP L₂) :
    InBM_SOUP (fun x => L₁ x || L₂ x) :=
  inBM_SOUP_binOp (· || ·) h₁ h₂

/-- Bundled Fundamental Containment & Closure Lattice for uniform clocked `BinaryMachine`
unambiguous classes: `P ⊆ SOUP ⊆ OUP ⊆ UP ∩ ONP ⊆ OM ⊆ OMIN ∩ O_2^p ∩ OMA ⊆ P/poly`,
alongside `prOUP ⊆ prUP ∩ prONP ⊆ prOMA`, `OUP` closure under `∧` and length-regular
`PolyTimeBlockMap` reductions, and `SOUP = OUP ∩ co-OUP` closure under `¬, ∧, ∨`. -/
theorem oup_containment_lattice (L : Word → Bool) :
    (InBM_P_Clocked L → InBM_SOUP L) ∧
    (InBM_SOUP L ↔ InBM_OUP L ∧ InBM_OUP (fun x => !L x)) ∧
    (InBM_OUP L → InBM_UP L ∧ InBM_ONP L) ∧
    (InBM_OUP L → InBM_OM L ∧ InBM_OMIN L ∧ InBM_O2P_Uniform L ∧ InBM_OMA L ∧ InPPoly L) := by
  refine ⟨fun hP => ?_, inBM_SOUP_iff_inBM_OUP_and_coOUP L,
    fun hO => ⟨inBM_OUP_implies_inBM_UP hO, inBM_OUP_implies_inBM_ONP hO⟩,
    fun hO => (inBM_OUP_implies_om_lattice hO).2⟩
  rw [inBM_SOUP_iff_inBM_OUP_and_coOUP]
  exact ⟨inBM_P_Clocked_implies_inBM_OUP hP, inBM_P_Clocked_implies_inBM_OUP (inBM_P_Clocked_not hP)⟩

end ContainmentAndClosures

end PNP.UniformOUP
