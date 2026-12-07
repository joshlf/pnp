/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Stockmeyer76CollapseAndPSpaceCore

/-!
# Stockmeyer (1976) Natural `Σ_2^P`/`Π_1^P`/`Σ_k^P` Problems, `B_1`/`B_2` Completeness, and Sharpness

This module formalizes Section 5 of Larry J. Stockmeyer, *"The polynomial-time hierarchy"*,
*Theoretical Computer Science* **3**(1):1–22 (October 1976),
`doi:10.1016/0304-3975(76)90061-x`, covering natural problems in `Π_1^P`, `Σ_2^P`, `Σ_k^P`, and
`Δ_2^P`, direct Cook-style completeness of `B_1` (`SAT`) and `B_2`, oracle-complement sharpness,
and kernel-checked `decide` witnesses.

## Architecture

1. **Concrete Boolean Formulas, DNF, and Postfix (RPN) Polynomial-Time Evaluation (Section 1):**
   - Concrete `BFormula` AST (`const`, `var`, `neg`, `and`, `or`) and `DNF` (`List (List (Nat × Bool))`)
     with exact evaluators (`evalBFormula`, `evalDNF`), sizes, and self-delimiting binary encodings
     (`encodeRPN`, `encodeDNF`) with proven `PolyTimeFn` evaluators (`polyTimeFn_evalRPN`,
     `polyTimeFn_evalDNFWord`).
2. **Natural Problems in `Π_1^P`, `Σ_2^P`, and `Σ_k^P` — Flagship Theorem 4a (Section 2):**
   - `FORMULA-EQUIV ∈ Π_1^P` (`formulaEquivLang_inPiP1`),
   - `MIN-FORMULA ∈ Σ_2^P` (`minFormulaLang_inSigmaP2`) and `MIN-DNF ∈ Σ_2^P` (`minDNFLang_inSigmaP2`),
   - Integer-Expression Membership `IExprMember ∈ Σ_1^P` and Non-Equivalence `INEQ ∈ Σ_2^P`
     (`iexprIneqLang_inSigmaP2`),
   - Stockmeyer's alternating formula family `B_k ∈ Σ_k^P` for every `k ≥ 1` (`bkLang_inSigmaP`).
3. **Direct Cook-Style Completeness of `B_1` (`SAT`) and `B_2` — Flagship Theorem 4b (Section 3):**
   - Concrete flat DAG Boolean circuits (`Gate`, `Circuit`), polynomial-time fixed-width register
     compilation of arbitrary oracle-free `OracleProg` programs (`compileProgToCircuit`), Tseitin
     and Dual-Tseitin RPN formula emission (`tseitinRPN`, `dualTseitinRPN`), proving
     **`B_1` is `Σ_1^P`-complete** (`b1_sat_complete`) and **`B_2` is `Σ_2^P`-complete**
     (`b2_sigma2_complete`).
4. **Oracle-Complement Sharpness, Concrete `Δ_2^P` (`SAT ∧ UNSAT`), and `decide` Witnesses (Section 4):**
   - **Flagship Theorem 5:** contrasts unconditional `P^{Σ_k^P} = P^{Π_k^P}` with the catastrophic
     collapse `Σ_k^P = Π_k^P → PH = Σ_k^P` (`k ≥ 1`), proves `SAT ∧ UNSAT ∈ Δ_2^P` (`P^{NP}`),
     and provides kernel-checked `decide` witnesses for 3-variable `MIN-DNF`, `B_2`, and `SAT ∧ UNSAT`.
-/

set_option autoImplicit false

namespace PNP.Stockmeyer76NaturalProblemsAndSharpnessTheorem

open PNP.Stockmeyer76ThreeWayPHCore
open PNP.Stockmeyer76CollapseAndPSpaceCore

/-! ## Section 1: Concrete Boolean Formulas, DNF, and Polynomial-Time RPN Evaluation -/

/-- Extracts the `i`-th bit of a binary word (defaulting to `false` past end of word). -/
def wordGetBit (i : Nat) (w : Word) : Bool :=
  (w.drop i).headD false

/-- `wordGetBit i w` agrees with `List.getD w i false`. -/
theorem wordGetBit_eq_getD (i : Nat) (w : Word) : wordGetBit i w = w.getD i false := by
  induction i generalizing w with
  | zero => cases w <;> rfl
  | succ k ih =>
      cases w with
      | nil => rfl
      | cons _ bs => simp only [wordGetBit, List.drop_succ_cons, List.getD_cons_succ]; exact ih bs

/-- `wordGetBit (idx.length) w` is `PolyTimeFn` in `pairWord idx w`. -/
theorem polyTimeFn_wordGetBit :
    PolyTimeFn (fun z => [wordGetBit (fstWord z).length (sndWord z)]) := by
  let step : Word → Word := fun u => (sndWord u).tail
  have hstep : PolyTimeFn step := polyTimeFn_tail polyTimeFn_snd
  have hdrop : PolyTimeFn (fun z => iterFn step z (fstWord z).length (sndWord z)) :=
    polyTimeFn_iter_bounded PolyBound.lin polyTimeFn_fst polyTimeFn_snd hstep
      (fun z => by simp only [PolyBound.eval_lin]; have := sndWord_length_le z; omega)
      (fun _ acc hacc => by
        simp only [step, sndWord_pairWord]
        cases acc with
        | nil => exact Nat.zero_le _
        | cons _ tl => simp only [List.tail_cons, List.length_cons] at hacc ⊢; omega)
  refine polyTimeFn_of_eq (polyTimeFn_head hdrop) fun z => ?_
  have haux : ∀ (n : Nat) (a w : Word), iterFn step a n w = w.drop n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro a w
        cases w with
        | nil =>
            simp only [iterFn, step, sndWord_pairWord, List.tail_nil, List.drop_nil]
            simpa [List.drop_nil] using ih a []
        | cons _ tl =>
            simp only [iterFn, step, sndWord_pairWord, List.tail_cons, List.drop_succ_cons]
            exact ih a tl
  simp [wordGetBit, haux]

/-- Concrete propositional Boolean formulas over indexed variables `x_0, x_1, ...`. -/
inductive BFormula : Type
  -- Constant Boolean literal (`false` or `true`).
  | const (b : Bool) : BFormula
  -- Propositional variable `x_i`.
  | var (i : Nat) : BFormula
  -- Logical negation `¬ φ`.
  | neg (f : BFormula) : BFormula
  -- Logical conjunction `φ ∧ ψ`.
  | and (f g : BFormula) : BFormula
  -- Logical disjunction `φ ∨ ψ`.
  | or (f g : BFormula) : BFormula
  deriving DecidableEq, Repr

/-- Evaluates a `BFormula` under truth assignment `α : Nat → Bool`. -/
def BFormula.eval (α : Nat → Bool) : BFormula → Bool
  | .const b => b
  | .var i => α i
  | .neg f => !(f.eval α)
  | .and f g => f.eval α && g.eval α
  | .or f g => f.eval α || g.eval α

/-- Operator/node count of a `BFormula` (exact number of RPN tokens). -/
def BFormula.size : BFormula → Nat
  | .const _ => 1
  | .var _ => 1
  | .neg f => f.size + 1
  | .and f g => f.size + g.size + 1
  | .or f g => f.size + g.size + 1

/-- Strict upper bound on variable indices occurring in a `BFormula` (`∀ var i, i < maxVar`). -/
def BFormula.maxVar : BFormula → Nat
  | .const _ => 0
  | .var i => i + 1
  | .neg f => f.maxVar
  | .and f g => max f.maxVar g.maxVar
  | .or f g => max f.maxVar g.maxVar

/-- Two assignments agreeing on all indices `< f.maxVar` yield identical `BFormula.eval`. -/
theorem BFormula.eval_congr {α β : Nat → Bool} (f : BFormula)
    (h : ∀ i < f.maxVar, α i = β i) : f.eval α = f.eval β := by
  induction f with
  | const _ => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | neg f ih => simp [BFormula.eval, ih h]
  | and f g ihf ihg =>
      simp only [BFormula.eval, BFormula.maxVar] at h ⊢
      rw [ihf (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
          ihg (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | or f g ihf ihg =>
      simp only [BFormula.eval, BFormula.maxVar] at h ⊢
      rw [ihf (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
          ihg (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

/-- Concrete Disjunctive Normal Form (DNF): a list of conjunctive terms, each a list of signed
literals `(varIdx, positive?)` where `(i, true)` denotes `x_i` and `(i, false)` denotes `¬ x_i`. -/
abbrev DNF := List (List (Nat × Bool))

/-- Evaluates a single conjunctive term (cube) under assignment `α`. -/
def evalCube (α : Nat → Bool) : List (Nat × Bool) → Bool
  | [] => true
  | (i, pos) :: rest => (if pos then α i else !(α i)) && evalCube α rest

/-- Evaluates a `DNF` formula under assignment `α`. -/
def evalDNF (α : Nat → Bool) : DNF → Bool
  | [] => false
  | c :: cs => evalCube α c || evalDNF α cs

/-- Total literal-plus-term size of a `DNF` formula (number of literal occurrences + number of terms). -/
def dnfSize : DNF → Nat
  | [] => 0
  | c :: cs => c.length + 1 + dnfSize cs

/-- Converts a conjunctive cube into an equivalent `BFormula`. -/
def cubeToBFormula : List (Nat × Bool) → BFormula
  | [] => .const true
  | (i, true) :: rest => .and (.var i) (cubeToBFormula rest)
  | (i, false) :: rest => .and (.neg (.var i)) (cubeToBFormula rest)

/-- Converts a `DNF` into an equivalent `BFormula`. -/
def dnfToBFormula : DNF → BFormula
  | [] => .const false
  | c :: cs => .or (cubeToBFormula c) (dnfToBFormula cs)

/-- Semantic equivalence between `evalDNF` and `BFormula.eval` on `dnfToBFormula`. -/
theorem evalDNF_eq_evalBFormula (α : Nat → Bool) (d : DNF) :
    evalDNF α d = (dnfToBFormula d).eval α := by
  have hcube : ∀ c : List (Nat × Bool), evalCube α c = (cubeToBFormula c).eval α := by
    intro c
    induction c with
    | nil => rfl
    | cons lit rest ih =>
        rcases lit with ⟨i, pos⟩
        cases pos <;> simp [evalCube, cubeToBFormula, BFormula.eval, ih]
  induction d with
  | nil => rfl
  | cons c cs ih => simp [evalDNF, dnfToBFormula, BFormula.eval, hcube c, ih]

/-- Self-delimiting Reverse-Polish Notation (RPN) binary encoding of a `BFormula`:
- `[false, b]` pushes constant `b`,
- `true :: false :: List.replicate i true` pushes variable `x_i`,
- `[true, true, false]` applies `neg`,
- `[true, true, true, false]` applies `and`,
- `[true, true, true, true]` applies `or`.
Because `pairWord a (b ++ c) = pairWord a b ++ c`, RPN sub-expressions compose by `++`. -/
def encodeRPN : BFormula → Word
  | .const b => pairWord [false, b] []
  | .var i => pairWord (true :: false :: List.replicate i true) []
  | .neg f => encodeRPN f ++ pairWord [true, true, false] []
  | .and f g => encodeRPN f ++ encodeRPN g ++ pairWord [true, true, true, false] []
  | .or f g => encodeRPN f ++ encodeRPN g ++ pairWord [true, true, true, true] []

/-- Helper: `pairWord a w ++ suf = pairWord a (w ++ suf)`. -/
theorem pairWord_append (a w suf : Word) : pairWord a w ++ suf = pairWord a (w ++ suf) := by
  simp [pairWord, List.append_assoc]

/-- Single RPN token execution step on state `pairWord okFlag (pairWord cnt (pairWord rem stack))`
given input assignment `α`. -/
def rpnStep (α : Word) (st : Word) : Word :=
  let ok := wordToBool (fstWord st)
  let s1 := sndWord st
  let cnt := fstWord s1
  let s2 := sndWord s1
  let rem := fstWord s2
  let stk := sndWord s2
  if !ok || rem.isEmpty then st
  else
    let tok := fstWord rem
    let rem' := sndWord rem
    let cnt' := true :: cnt
    if tok == [false, false] then pairWord [true] (pairWord cnt' (pairWord rem' (false :: stk)))
    else if tok == [false, true] then pairWord [true] (pairWord cnt' (pairWord rem' (true :: stk)))
    else if !tok.isEmpty && tok.headD false && !tok.tail.isEmpty && !(tok.tail.headD false) then
      let idx := tok.tail.tail.length
      let b := wordGetBit idx α
      pairWord [true] (pairWord cnt' (pairWord rem' (b :: stk)))
    else if tok == [true, true, false] then
      if stk.isEmpty then pairWord [false] (pairWord cnt' (pairWord rem' []))
      else pairWord [true] (pairWord cnt' (pairWord rem' ((!(stk.headD false)) :: stk.tail)))
    else if tok == [true, true, true, false] then
      if stk.isEmpty || stk.tail.isEmpty then pairWord [false] (pairWord cnt' (pairWord rem' []))
      else
        let b := stk.headD false
        let a := stk.tail.headD false
        pairWord [true] (pairWord cnt' (pairWord rem' ((a && b) :: stk.tail.tail)))
    else if tok == [true, true, true, true] then
      if stk.isEmpty || stk.tail.isEmpty then pairWord [false] (pairWord cnt' (pairWord rem' []))
      else
        let b := stk.headD false
        let a := stk.tail.headD false
        pairWord [true] (pairWord cnt' (pairWord rem' ((a || b) :: stk.tail.tail)))
    else pairWord [false] (pairWord cnt' (pairWord rem' []))

/-- Runs `rpnStep` for `φ.length` steps on `φ` and assignment `α`, returning
`(ok, tokenCount, value)`. -/
def runRPN (φ α : Word) : Bool × Nat × Bool :=
  let fin := iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u))
    (pairWord φ α) φ.length (pairWord [true] (pairWord [] (pairWord φ [])))
  let ok0 := wordToBool (fstWord fin)
  let s1 := sndWord fin
  let cnt := fstWord s1
  let s2 := sndWord s1
  let rem := fstWord s2
  let stk := sndWord s2
  let ok := ok0 && rem.isEmpty && !stk.isEmpty && stk.tail.isEmpty
  (ok, cnt.length, stk.headD false)

/-- Well-formedness predicate for an RPN-encoded Boolean formula word `φ`. -/
def rpnOk (φ : Word) : Bool := (runRPN φ []).1

/-- Token count (formula size) of an RPN-encoded Boolean formula word `φ`. -/
def rpnSize (φ : Word) : Nat := (runRPN φ []).2.1

/-- Boolean value of an RPN-encoded formula `φ` under assignment word `α`. -/
def evalRPNVal (φ α : Word) : Bool := (runRPN φ α).2.2

/-- Packs `runRPN φ α` into `pairWord [ok] (pairWord (List.replicate cnt true) [val])`. -/
def packRPN (φ α : Word) : Word :=
  let r := runRPN φ α
  pairWord [r.1] (pairWord (List.replicate r.2.1 true) [r.2.2])

/-- `rpnStep` is `PolyTimeFn` in `pairWord (pairWord φ α) st`. -/
theorem polyTimeFn_rpnStep :
    PolyTimeFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) := by
  have uα := polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst
  have ust := polyTimeFn_snd
  have uok := polyTimeFn_comp polyTimeFn_fst ust
  have us1 := polyTimeFn_comp polyTimeFn_snd ust
  have ucnt := polyTimeFn_comp polyTimeFn_fst us1
  have us2 := polyTimeFn_comp polyTimeFn_snd us1
  have urem := polyTimeFn_comp polyTimeFn_fst us2
  have ustk := polyTimeFn_comp polyTimeFn_snd us2
  have utok := polyTimeFn_comp polyTimeFn_fst urem
  have urem' := polyTimeFn_comp polyTimeFn_snd urem
  have ucnt' := polyTimeFn_cons true ucnt
  have ufail := polyTimeFn_pair (polyTimeFn_const [false])
    (polyTimeFn_pair ucnt' (polyTimeFn_pair urem' (polyTimeFn_const [])))
  have mkOk {stkFn : Word → Word} (h : PolyTimeFn stkFn) :
      PolyTimeFn (fun u => pairWord [true] (pairWord (true :: fstWord (sndWord (sndWord u)))
        (pairWord (sndWord (fstWord (sndWord (sndWord (sndWord u))))) (stkFn u)))) :=
    polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair ucnt' (polyTimeFn_pair urem' h))
  have uvarCond :=
    polyTimeFn_andB
      (polyTimeFn_andB
        (polyTimeFn_andB (polyTimeFn_notB (polyTimeFn_isNil utok)) (polyTimeFn_head utok))
        (polyTimeFn_notB (polyTimeFn_isNil (polyTimeFn_tail utok))))
      (polyTimeFn_notB (polyTimeFn_head (polyTimeFn_tail utok)))
  have uvarBit := polyTimeFn_comp polyTimeFn_wordGetBit
    (polyTimeFn_pair (polyTimeFn_tail (polyTimeFn_tail utok)) uα)
  have uvarStk := polyTimeFn_ite uvarBit (polyTimeFn_cons true ustk) (polyTimeFn_cons false ustk)
  have unegBit := polyTimeFn_notB (polyTimeFn_head ustk)
  have unegStk := polyTimeFn_ite unegBit
    (polyTimeFn_cons true (polyTimeFn_tail ustk)) (polyTimeFn_cons false (polyTimeFn_tail ustk))
  have uandBit := polyTimeFn_andB (polyTimeFn_head (polyTimeFn_tail ustk)) (polyTimeFn_head ustk)
  have uandStk := polyTimeFn_ite uandBit
    (polyTimeFn_cons true (polyTimeFn_tail (polyTimeFn_tail ustk)))
    (polyTimeFn_cons false (polyTimeFn_tail (polyTimeFn_tail ustk)))
  have uorBit := polyTimeFn_orB (polyTimeFn_head (polyTimeFn_tail ustk)) (polyTimeFn_head ustk)
  have uorStk := polyTimeFn_ite uorBit
    (polyTimeFn_cons true (polyTimeFn_tail (polyTimeFn_tail ustk)))
    (polyTimeFn_cons false (polyTimeFn_tail (polyTimeFn_tail ustk)))
  have hbody :=
    polyTimeFn_ite (polyTimeFn_orB (polyTimeFn_notB uok) (polyTimeFn_isNil urem)) ust
      (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [false, false]))
        (mkOk (polyTimeFn_cons false ustk))
        (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [false, true]))
          (mkOk (polyTimeFn_cons true ustk))
          (polyTimeFn_ite uvarCond
            (mkOk uvarStk)
            (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [true, true, false]))
              (polyTimeFn_ite (polyTimeFn_isNil ustk) ufail (mkOk unegStk))
              (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [true, true, true, false]))
                (polyTimeFn_ite (polyTimeFn_orB (polyTimeFn_isNil ustk) (polyTimeFn_isNil (polyTimeFn_tail ustk)))
                  ufail (mkOk uandStk))
                (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [true, true, true, true]))
                  (polyTimeFn_ite (polyTimeFn_orB (polyTimeFn_isNil ustk) (polyTimeFn_isNil (polyTimeFn_tail ustk)))
                    ufail (mkOk uorStk))
                  ufail))))))
  refine polyTimeFn_of_eq hbody fun u => ?_
  have hconsB : ∀ (b : Bool) (s : Word), (if b = true then true :: s else false :: s) = b :: s := by
    intro b _; cases b <;> rfl
  simp only [rpnStep, wordToBool_singleton, fstWord_pairWord, sndWord_pairWord, hconsB]

/-- Helper lemma: every non-empty `sndWord` strictly decreases word length. -/
theorem sndWord_length_lt {w : Word} (hne : w ≠ []) : (sndWord w).length < w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => cases w with | nil => exact absurd rfl hne | cons _ _ => simp
  | some p =>
      rcases p with ⟨a, b⟩
      have hl := congrArg List.length (unpairWord_sound hu)
      simp only [pairWord_length] at hl; dsimp only; omega

/-- Helper: `rpnStep` preserves the width bound `cnt.length + rem.length ≤ φ.length` and
`stk.length ≤ cnt.length`, keeping the whole packed state within `4 * |φ| + 20`. -/
theorem polyTimeFn_packRPN : PolyTimeFn (fun z => packRPN (fstWord z) (sndWord z)) := by
  let M : PolyBound := ((PolyBound.const 10).mul PolyBound.lin).add (PolyBound.const 20)
  have hM : ∀ z : Word, 10 * z.length + 20 ≤ M.eval z.length := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 10).mul PolyBound.lin) (PolyBound.const 20) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 10) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2; dsimp only [M]; omega
  let stepC : Word → Word := fun u =>
    let out := rpnStep (sndWord (fstWord u)) (sndWord u)
    if decide (out.length ≤ M.eval (fstWord u).length) then out else []
  have hstepC : PolyTimeFn stepC :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe polyTimeFn_rpnStep
        (polyTimeFn_comp (polyTimeFn_polyUnary M) polyTimeFn_fst))
        polyTimeFn_rpnStep (polyTimeFn_const [])) fun u => by simp [stepC]
  let init : Word → Word := fun z => pairWord [true] (pairWord [] (pairWord (fstWord z) []))
  have hinit : PolyTimeFn init :=
    polyTimeFn_pair (polyTimeFn_const [true])
      (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_const [])))
  have hloop : PolyTimeFn (fun z => iterFn stepC z (fstWord z).length (init z)) := by
    refine polyTimeFn_iter_bounded M polyTimeFn_fst hinit hstepC ?_ ?_
    · intro z
      have hfl := fstWord_length_le z
      have hm := hM z
      simp only [init, pairWord_length, List.length_singleton, List.length_nil]; omega
    · intro z _ _
      simp only [stepC, fstWord_pairWord]
      split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  have hfin_eq : ∀ z : Word,
      iterFn stepC z (fstWord z).length (init z) =
        iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u))
          (pairWord (fstWord z) (sndWord z)) (fstWord z).length (init z) := by
    intro z
    let φ := fstWord z
    let α := sndWord z
    have hφz : φ.length ≤ z.length := fstWord_length_le z
    have haux : ∀ (n : Nat) (ok : Bool) (cnt rem stk : Word),
        cnt.length + rem.length ≤ φ.length → stk.length ≤ cnt.length →
        iterFn stepC z n (pairWord [ok] (pairWord cnt (pairWord rem stk))) =
          iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u))
            (pairWord φ α) n (pairWord [ok] (pairWord cnt (pairWord rem stk))) := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih =>
          intro ok cnt rem stk hcr hsc
          have hm := hM z
          have hpack_le : ∀ (ok' : Bool) (cnt' rem' stk' : Word),
              cnt'.length + rem'.length ≤ φ.length → stk'.length ≤ cnt'.length →
              (pairWord [ok'] (pairWord cnt' (pairWord rem' stk'))).length ≤ M.eval z.length := by
            intro _ _ _ _ h1 h2
            rw [pairWord_length, pairWord_length, pairWord_length]
            simp only [List.length_singleton]; omega
          simp only [iterFn]
          by_cases hstop : (!ok || rem.isEmpty) = true
          · have hr1 : rpnStep α (pairWord [ok] (pairWord cnt (pairWord rem stk))) =
                pairWord [ok] (pairWord cnt (pairWord rem stk)) := by
              simp only [rpnStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                hstop, ↓reduceIte]
            have hle := hpack_le ok cnt rem stk hcr hsc
            have hsc_eq : stepC (pairWord z (pairWord [ok] (pairWord cnt (pairWord rem stk)))) =
                pairWord [ok] (pairWord cnt (pairWord rem stk)) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord]
              change (if decide ((rpnStep α _).length ≤ M.eval z.length) then _ else _) = _
              rw [hr1]; simp only [hle, decide_true, ↓reduceIte]
            have hraw_eq : rpnStep (sndWord (fstWord (pairWord (pairWord φ α)
                (pairWord [ok] (pairWord cnt (pairWord rem stk))))))
                (sndWord (pairWord (pairWord φ α) (pairWord [ok] (pairWord cnt (pairWord rem stk))))) =
                pairWord [ok] (pairWord cnt (pairWord rem stk)) := by
              simp only [fstWord_pairWord, sndWord_pairWord]; exact hr1
            rw [hsc_eq, hraw_eq]
            exact ih ok cnt rem stk hcr hsc
          · have hstopf : (!ok || rem.isEmpty) = false := Bool.eq_false_iff.mpr hstop
            have hrem_ne : rem ≠ [] := by
              intro hnil; rw [hnil] at hstopf; simp at hstopf
            have hsnd_lt := sndWord_length_lt hrem_ne
            have hcr' : (true :: cnt).length + (sndWord rem).length ≤ φ.length := by
              simp only [List.length_cons]; omega
            have hstep_form : ∃ ok' stk',
                stk'.length ≤ (true :: cnt).length ∧
                rpnStep α (pairWord [ok] (pairWord cnt (pairWord rem stk))) =
                  pairWord [ok'] (pairWord (true :: cnt) (pairWord (sndWord rem) stk')) := by
              simp only [rpnStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                hstopf, Bool.false_eq_true, ↓reduceIte]
              split
              · exact ⟨true, false :: stk, by simp; omega, rfl⟩
              · split
                · exact ⟨true, true :: stk, by simp; omega, rfl⟩
                · split
                  · exact ⟨true, wordGetBit (fstWord rem).tail.tail.length α :: stk, by simp; omega, rfl⟩
                  · split
                    · split
                      · exact ⟨false, [], by simp, rfl⟩
                      · exact ⟨true, (!(stk.headD false)) :: stk.tail, by
                          cases stk with
                          | nil => simp
                          | cons _ _ => simp at hsc ⊢; omega, rfl⟩
                    · split
                      · split
                        · exact ⟨false, [], by simp, rfl⟩
                        · exact ⟨true, (stk.tail.headD false && stk.headD false) :: stk.tail.tail, by
                            cases stk with
                            | nil => simp
                            | cons _ tl =>
                                cases tl with
                                | nil => simp
                                | cons _ _ => simp at hsc ⊢; omega, rfl⟩
                      · split
                        · split
                          · exact ⟨false, [], by simp, rfl⟩
                          · exact ⟨true, (stk.tail.headD false || stk.headD false) :: stk.tail.tail, by
                              cases stk with
                              | nil => simp
                              | cons _ tl =>
                                  cases tl with
                                  | nil => simp
                                  | cons _ _ => simp at hsc ⊢; omega, rfl⟩
                        · exact ⟨false, [], by simp, rfl⟩
            obtain ⟨ok', stk', hsc', hr1⟩ := hstep_form
            have hle := hpack_le ok' (true :: cnt) (sndWord rem) stk' hcr' hsc'
            have hsc_eq : stepC (pairWord z (pairWord [ok] (pairWord cnt (pairWord rem stk)))) =
                pairWord [ok'] (pairWord (true :: cnt) (pairWord (sndWord rem) stk')) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord]
              change (if decide ((rpnStep α _).length ≤ M.eval z.length) then _ else _) = _
              rw [hr1]; simp only [hle, decide_true, ↓reduceIte]
            have hraw_eq : rpnStep (sndWord (fstWord (pairWord (pairWord φ α)
                (pairWord [ok] (pairWord cnt (pairWord rem stk))))))
                (sndWord (pairWord (pairWord φ α) (pairWord [ok] (pairWord cnt (pairWord rem stk))))) =
                pairWord [ok'] (pairWord (true :: cnt) (pairWord (sndWord rem) stk')) := by
              simp only [fstWord_pairWord, sndWord_pairWord]; exact hr1
            rw [hsc_eq, hraw_eq]
            exact ih ok' (true :: cnt) (sndWord rem) stk' hcr' hsc'
    exact haux φ.length true [] φ [] (by simp) (by simp)
  -- Project `(ok, cnt, val)` from `hloop` and verify `cnt` is all `true` bits!
  have hcnt_rep : ∀ (φ α : Word) (n : Nat) (ok : Bool) (m : Nat) (rem stk : Word),
      let r := iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u))
        (pairWord φ α) n (pairWord [ok] (pairWord (List.replicate m true) (pairWord rem stk)))
      fstWord (sndWord r) = List.replicate (fstWord (sndWord r)).length true := by
    intro φ α n
    induction n with
    | zero => intro _ m _ _; simp [iterFn]
    | succ k ih =>
        intro ok m rem stk
        simp only [iterFn, fstWord_pairWord, sndWord_pairWord]
        by_cases hstop : (!ok || rem.isEmpty) = true
        · have hr1 : rpnStep α (pairWord [ok] (pairWord (List.replicate m true) (pairWord rem stk))) =
              pairWord [ok] (pairWord (List.replicate m true) (pairWord rem stk)) := by
            simp only [rpnStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
              hstop, ↓reduceIte]
          rw [hr1]; exact ih ok m rem stk
        · have hstopf : (!ok || rem.isEmpty) = false := Bool.eq_false_iff.mpr hstop
          have hform : ∃ ok' stk',
              rpnStep α (pairWord [ok] (pairWord (List.replicate m true) (pairWord rem stk))) =
                pairWord [ok'] (pairWord (List.replicate (m + 1) true) (pairWord (sndWord rem) stk')) := by
            simp only [rpnStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
              hstopf, Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
            split
            · exact ⟨_, _, rfl⟩
            · split
              · exact ⟨_, _, rfl⟩
              · split
                · exact ⟨_, _, rfl⟩
                · split
                  · split <;> exact ⟨_, _, rfl⟩
                  · split
                    · split <;> exact ⟨_, _, rfl⟩
                    · split
                      · split <;> exact ⟨_, _, rfl⟩
                      · exact ⟨_, _, rfl⟩
          obtain ⟨ok', stk', hr1⟩ := hform
          rw [hr1]; exact ih ok' (m + 1) (sndWord rem) stk'
  have hok0 := polyTimeFn_comp polyTimeFn_fst hloop
  have hs1 := polyTimeFn_comp polyTimeFn_snd hloop
  have hcnt := polyTimeFn_comp polyTimeFn_fst hs1
  have hs2 := polyTimeFn_comp polyTimeFn_snd hs1
  have hrem := polyTimeFn_comp polyTimeFn_fst hs2
  have hstk := polyTimeFn_comp polyTimeFn_snd hs2
  have hok := polyTimeFn_andB
    (polyTimeFn_andB (polyTimeFn_andB hok0 (polyTimeFn_isNil hrem))
      (polyTimeFn_notB (polyTimeFn_isNil hstk)))
    (polyTimeFn_isNil (polyTimeFn_tail hstk))
  have hval := polyTimeFn_head hstk
  refine polyTimeFn_of_eq (polyTimeFn_pair hok (polyTimeFn_pair hcnt hval)) fun z => ?_
  have hrep := hcnt_rep (fstWord z) (sndWord z) (fstWord z).length true 0 (fstWord z) []
  simp only [packRPN, runRPN, hfin_eq z, init, wordToBool_singleton]
  simp only [List.replicate_zero] at hrep
  rw [← hrep]

/-- `rpnOk` is `InP`. -/
theorem rpnOk_inP : InP rpnOk :=
  inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_comp polyTimeFn_fst
      (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const []))))
    fun φ => by simp [rpnOk, packRPN])

/-- `evalRPNVal (fstWord z) (sndWord z)` is `InP`. -/
theorem evalRPNVal_inP : InP (fun z => evalRPNVal (fstWord z) (sndWord z)) :=
  inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd polyTimeFn_packRPN))
    fun z => by simp [evalRPNVal, packRPN])

/-- `List.replicate (rpnSize φ) true` is `PolyTimeFn`. -/
theorem polyTimeFn_rpnSizeUnary : PolyTimeFn (fun φ => List.replicate (rpnSize φ) true) :=
  polyTimeFn_of_eq
    (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])))))
    fun φ => by simp [rpnSize, packRPN]

/-- Exact simulation of `rpnStep` on `encodeRPN f ++ rest` for any `BFormula` `f`. -/
theorem iterFn_rpnStep_encodeRPN (φ α : Word) (f : BFormula) :
    ∀ (cnt rest stk : Word),
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u))
        (pairWord φ α) f.size (pairWord [true] (pairWord cnt (pairWord (encodeRPN f ++ rest) stk))) =
      pairWord [true] (pairWord (List.replicate f.size true ++ cnt)
        (pairWord rest (f.eval (fun i => wordGetBit i α) :: stk))) := by
  have hnePair : ∀ a b : Word, (pairWord a b).isEmpty = false := by
    intro a b; cases h : pairWord a b with
    | nil => have hl := congrArg List.length h; simp at hl
    | cons _ _ => rfl
  have hadd : ∀ (a b : Nat) (st : Word),
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord φ α) (a + b) st =
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord φ α) b
        (iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord φ α) a st) := by
    intro a
    induction a with
    | zero => intro _ _; simp [iterFn]
    | succ k ih => intro b st; rw [Nat.succ_add]; exact ih b _
  induction f with
  | const b =>
      intro cnt rest stk
      cases b with
      | false =>
          simp only [BFormula.size, encodeRPN, pairWord_append, List.nil_append, iterFn, rpnStep,
            fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.replicate_one,
            List.singleton_append, BFormula.eval]
      | true =>
          simp only [BFormula.size, encodeRPN, pairWord_append, List.nil_append, iterFn, rpnStep,
            fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.replicate_one,
            List.singleton_append, BFormula.eval]
          have hne : ([false, true] == [false, false]) = false := rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | var i =>
      intro cnt rest stk
      simp only [BFormula.size, encodeRPN, pairWord_append, List.nil_append, iterFn, rpnStep,
        fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons,
        List.tail_cons, Bool.not_false, Bool.and_self, List.length_replicate,
        List.replicate_one, List.singleton_append, BFormula.eval]
      have h1 : (true :: false :: List.replicate i true == [false, false]) = false := rfl
      have h2 : (true :: false :: List.replicate i true == [false, true]) = false := rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  | neg f ih =>
      intro cnt rest stk
      rw [BFormula.size, hadd f.size 1, encodeRPN, List.append_assoc, ih cnt _ stk]
      simp only [pairWord_append, List.nil_append, iterFn, rpnStep, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons,
        List.replicate_succ, List.cons_append, BFormula.eval]
      rfl
  | and f g ihf ihg =>
      intro cnt rest stk
      rw [BFormula.size, hadd (f.size + g.size) 1, hadd f.size g.size, encodeRPN,
        List.append_assoc, List.append_assoc, ihf cnt _ stk, ihg _ _ _]
      simp only [pairWord_append, List.nil_append, iterFn, rpnStep, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons,
        BFormula.eval]
      have h1 : ([true, true, true, false] == [false, false]) = false := rfl
      have h2 : ([true, true, true, false] == [false, true]) = false := rfl
      have h3 : ([true, true, true, false] == [true, true, false]) = false := rfl
      have hrep : true :: (List.replicate g.size true ++ (List.replicate f.size true ++ cnt)) =
          List.replicate (f.size + g.size + 1) true ++ cnt := by
        rw [List.replicate_succ, List.cons_append, ← List.append_assoc, ← List.replicate_add,
          Nat.add_comm g.size f.size]
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_false, hrep]
  | or f g ihf ihg =>
      intro cnt rest stk
      rw [BFormula.size, hadd (f.size + g.size) 1, hadd f.size g.size, encodeRPN,
        List.append_assoc, List.append_assoc, ihf cnt _ stk, ihg _ _ _]
      simp only [pairWord_append, List.nil_append, iterFn, rpnStep, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, hnePair, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons,
        BFormula.eval]
      have h1 : ([true, true, true, true] == [false, false]) = false := rfl
      have h2 : ([true, true, true, true] == [false, true]) = false := rfl
      have h3 : ([true, true, true, true] == [true, true, false]) = false := rfl
      have h4 : ([true, true, true, true] == [true, true, true, false]) = false := rfl
      have hrep : true :: (List.replicate g.size true ++ (List.replicate f.size true ++ cnt)) =
          List.replicate (f.size + g.size + 1) true ++ cnt := by
        rw [List.replicate_succ, List.cons_append, ← List.append_assoc, ← List.replicate_add,
          Nat.add_comm g.size f.size]
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_false, hrep]

/-- `f.size ≤ (encodeRPN f).length` for every `BFormula` `f`. -/
theorem BFormula.size_le_encodeRPN (f : BFormula) : f.size ≤ (encodeRPN f).length := by
  induction f with
  | const b => simp [BFormula.size, encodeRPN, pairWord_length]
  | var i => simp [BFormula.size, encodeRPN, pairWord_length]
  | neg f ih => simp only [BFormula.size, encodeRPN, List.length_append, pairWord_length]; omega
  | and f g ihf ihg => simp only [BFormula.size, encodeRPN, List.length_append, pairWord_length]; omega
  | or f g ihf ihg => simp only [BFormula.size, encodeRPN, List.length_append, pairWord_length]; omega

/-- **Exact Round-Trip Theorem for `runRPN` on `encodeRPN f`:**
`runRPN (encodeRPN f) α = (true, f.size, f.eval (fun i => wordGetBit i α))`. -/
theorem runRPN_encodeRPN (f : BFormula) (α : Word) :
    runRPN (encodeRPN f) α = (true, f.size, f.eval (fun i => wordGetBit i α)) := by
  have hadd : ∀ (a b : Nat) (st : Word),
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeRPN f) α) (a + b) st =
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeRPN f) α) b
        (iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeRPN f) α) a st) := by
    intro a; induction a with
    | zero => intro _ _; simp [iterFn]
    | succ k ih => intro b st; rw [Nat.succ_add]; exact ih b _
  have hfreeze : ∀ (n : Nat) (cnt stk : Word),
      iterFn (fun u => rpnStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeRPN f) α) n
        (pairWord [true] (pairWord cnt (pairWord [] stk))) =
      pairWord [true] (pairWord cnt (pairWord [] stk)) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro cnt stk
        simp only [iterFn, rpnStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
          List.isEmpty_nil, Bool.or_true, ↓reduceIte]
        exact ih cnt stk
  unfold runRPN
  have hlen := f.size_le_encodeRPN
  rw [show (encodeRPN f).length = f.size + ((encodeRPN f).length - f.size) by omega, hadd]
  have h1 := iterFn_rpnStep_encodeRPN (encodeRPN f) α f [] [] []
  rw [List.append_nil] at h1
  rw [h1, hfreeze]
  simp

/-- Every `encodeRPN f` satisfies `rpnOk (encodeRPN f) = true`, `rpnSize (encodeRPN f) = f.size`,
and `evalRPNVal (encodeRPN f) α = f.eval (fun i => wordGetBit i α)`. -/
theorem rpn_encodeRPN_props (f : BFormula) (α : Word) :
    rpnOk (encodeRPN f) = true ∧
    rpnSize (encodeRPN f) = f.size ∧
    evalRPNVal (encodeRPN f) α = f.eval (fun i => wordGetBit i α) := by
  simp [rpnOk, rpnSize, evalRPNVal, runRPN_encodeRPN]

/-- Every RPN-encoded `BFormula` passes `rpnOk`. -/
@[simp] theorem rpnOk_encodeRPN (f : BFormula) : rpnOk (encodeRPN f) = true :=
  (rpn_encodeRPN_props f []).1

/-- Evaluating an RPN-encoded `BFormula` agrees with `BFormula.eval`. -/
@[simp] theorem evalRPNVal_encodeRPN (f : BFormula) (α : Word) :
    evalRPNVal (encodeRPN f) α = f.eval (fun i => wordGetBit i α) :=
  (rpn_encodeRPN_props f α).2.2

/-- Flat self-delimiting token encoding of a conjunctive cube: each literal `(i, pos)` becomes
token `pos :: List.replicate i true`, terminated by the empty separator token `[]`. -/
def encodeCubeFlat : List (Nat × Bool) → Word
  | [] => pairWord [] []
  | (i, pos) :: rest => pairWord (pos :: List.replicate i true) (encodeCubeFlat rest)

/-- Flat self-delimiting token encoding of a `DNF`: concatenates cube encodings (each terminated by
`[]`), so evaluating a DNF requires only a single linear pass with `(accDNF, curCube, cnt)`. -/
def encodeDNF : DNF → Word
  | [] => []
  | c :: cs => encodeCubeFlat c ++ encodeDNF cs

/-- Single token step of the flat 1-pass DNF evaluator on state
`pairWord rem (pairWord [acc] (pairWord [cur] cnt))` given assignment `α`. -/
def dnfStep (α : Word) (st : Word) : Word :=
  let rem := fstWord st
  let s1 := sndWord st
  let acc := wordToBool (fstWord s1)
  let s2 := sndWord s1
  let cur := wordToBool (fstWord s2)
  let cnt := sndWord s2
  if rem.isEmpty then st
  else
    let tok := fstWord rem
    let rem' := sndWord rem
    if tok.isEmpty then pairWord rem' (pairWord [acc || cur] (pairWord [true] (true :: cnt)))
    else
      let pos := tok.headD false
      let b := wordGetBit tok.tail.length α
      let lval := if pos then b else !b
      pairWord rem' (pairWord [acc] (pairWord [cur && lval] (true :: cnt)))

/-- Evaluates a flat-encoded `DNF` word `d` on assignment `α`, returning `(value, dnfSize)`. -/
def evalDNFWord (d α : Word) : Bool × Nat :=
  let fin := iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u))
    (pairWord d α) d.length (pairWord d (pairWord [false] (pairWord [true] [])))
  (wordToBool (fstWord (sndWord fin)), (sndWord (sndWord (sndWord fin))).length)

/-- Packed `PolyTimeFn`-friendly output of `evalDNFWord`: `pairWord [val] (List.replicate sz true)`. -/
def packEvalDNF (d α : Word) : Word :=
  let r := evalDNFWord d α; pairWord [r.1] (List.replicate r.2 true)

/-- `packEvalDNF` is `PolyTimeFn` via a single linear `iterFn` pass. -/
theorem polyTimeFn_packEvalDNF : PolyTimeFn (fun z => packEvalDNF (fstWord z) (sndWord z)) := by
  let M : PolyBound := ((PolyBound.const 6).mul PolyBound.lin).add (PolyBound.const 20)
  have hM : ∀ z : Word, 6 * z.length + 20 ≤ M.eval z.length := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 6).mul PolyBound.lin) (PolyBound.const 20) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 6) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2; dsimp only [M]; omega
  have hraw : PolyTimeFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) := by
    have uα := polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst
    have ust := polyTimeFn_snd
    have urem := polyTimeFn_comp polyTimeFn_fst ust
    have us1 := polyTimeFn_comp polyTimeFn_snd ust
    have uacc := polyTimeFn_comp polyTimeFn_fst us1
    have us2 := polyTimeFn_comp polyTimeFn_snd us1
    have ucur := polyTimeFn_comp polyTimeFn_fst us2
    have ucnt := polyTimeFn_comp polyTimeFn_snd us2
    have utok := polyTimeFn_comp polyTimeFn_fst urem
    have urem' := polyTimeFn_comp polyTimeFn_snd urem
    have upos := polyTimeFn_head utok
    have ub := polyTimeFn_comp polyTimeFn_wordGetBit (polyTimeFn_pair (polyTimeFn_tail utok) uα)
    have ulv := polyTimeFn_ite upos ub (polyTimeFn_notB ub)
    refine polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_isNil urem) ust
        (polyTimeFn_ite (polyTimeFn_isNil utok)
          (polyTimeFn_pair urem' (polyTimeFn_pair (polyTimeFn_orB uacc ucur)
            (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_cons true ucnt))))
          (polyTimeFn_pair urem' (polyTimeFn_pair (polyTimeFn_notB (polyTimeFn_notB uacc))
            (polyTimeFn_pair (polyTimeFn_andB ucur ulv) (polyTimeFn_cons true ucnt)))))) fun u => ?_
    simp only [dnfStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.not_not]
    split
    · rfl
    · split
      · rfl
      · cases (fstWord (fstWord (sndWord u))).headD false <;> simp
  let stepC : Word → Word := fun u =>
    let out := dnfStep (sndWord (fstWord u)) (sndWord u)
    if decide (out.length ≤ M.eval (fstWord u).length) then out else []
  have hstepC : PolyTimeFn stepC :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hraw (polyTimeFn_comp (polyTimeFn_polyUnary M) polyTimeFn_fst))
        hraw (polyTimeFn_const [])) fun u => by simp [stepC]
  let init : Word → Word := fun z => pairWord (fstWord z) (pairWord [false] (pairWord [true] []))
  have hinit : PolyTimeFn init :=
    polyTimeFn_pair polyTimeFn_fst
      (polyTimeFn_pair (polyTimeFn_const [false]) (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_const [])))
  have hloop : PolyTimeFn (fun z => iterFn stepC z (fstWord z).length (init z)) := by
    refine polyTimeFn_iter_bounded M polyTimeFn_fst hinit hstepC ?_ ?_
    · intro z; have := fstWord_length_le z; have := hM z
      simp only [init, pairWord_length, List.length_singleton, List.length_nil]; omega
    · intro z _ _; simp only [stepC, fstWord_pairWord]; split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  have hsim : ∀ z : Word,
      let r := iterFn stepC z (fstWord z).length (init z)
      r = iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u))
            (pairWord (fstWord z) (sndWord z)) (fstWord z).length (init z) ∧
      ∃ acc cur m, sndWord r = pairWord [acc] (pairWord [cur] (List.replicate m true)) := by
    intro z
    have hfz := fstWord_length_le z
    have haux : ∀ (n : Nat) (rem : Word) (acc cur : Bool) (m : Nat),
        rem.length + m ≤ (fstWord z).length →
        iterFn stepC z n (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true)))) =
          iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u))
            (pairWord (fstWord z) (sndWord z)) n
            (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true)))) ∧
        ∃ acc' cur' m', sndWord (iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u))
            (pairWord (fstWord z) (sndWord z)) n
            (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true))))) =
          pairWord [acc'] (pairWord [cur'] (List.replicate m' true)) := by
      intro n
      induction n with
      | zero => intro _ acc cur m _; exact ⟨rfl, acc, cur, m, by simp [iterFn]⟩
      | succ k ih =>
          intro rem acc cur m hrm
          have hm := hM z
          have hpack_le : ∀ (rem' : Word) (a' c' : Bool) (m' : Nat),
              rem'.length + m' ≤ (fstWord z).length →
              (pairWord rem' (pairWord [a'] (pairWord [c'] (List.replicate m' true)))).length ≤ M.eval z.length := by
            intro _ _ _ _ h1
            rw [pairWord_length, pairWord_length, pairWord_length]
            simp only [List.length_singleton, List.length_replicate]; omega
          simp only [iterFn]
          by_cases he : rem.isEmpty = true
          · have hr : dnfStep (sndWord z) (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true)))) =
                pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true))) := by
              simp only [dnfStep, fstWord_pairWord, he, ↓reduceIte]
            have hle := hpack_le rem acc cur m hrm
            have hsc : stepC (pairWord z (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true))))) =
                pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true))) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord, hr, hle, decide_true, ↓reduceIte]
            simp only [fstWord_pairWord, sndWord_pairWord, hr, hsc]
            exact ih rem acc cur m hrm
          · have hef : rem.isEmpty = false := Bool.eq_false_iff.mpr he
            have hne : rem ≠ [] := fun h => by rw [h] at hef; cases hef
            have hlt := sndWord_length_lt hne
            have hform : ∃ acc' cur',
                dnfStep (sndWord z) (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true)))) =
                  pairWord (sndWord rem) (pairWord [acc'] (pairWord [cur'] (List.replicate (m + 1) true))) := by
              simp only [dnfStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                hef, Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
              split <;> exact ⟨_, _, rfl⟩
            obtain ⟨acc', cur', hr⟩ := hform
            have hle := hpack_le (sndWord rem) acc' cur' (m + 1) (by omega)
            have hsc : stepC (pairWord z (pairWord rem (pairWord [acc] (pairWord [cur] (List.replicate m true))))) =
                pairWord (sndWord rem) (pairWord [acc'] (pairWord [cur'] (List.replicate (m + 1) true))) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord, hr, hle, decide_true, ↓reduceIte]
            simp only [fstWord_pairWord, sndWord_pairWord, hr, hsc]
            exact ih (sndWord rem) acc' cur' (m + 1) (by omega)
    have h0 := haux (fstWord z).length (fstWord z) false true 0 (by simp)
    exact ⟨h0.1, h0.1.symm ▸ h0.2⟩
  have hacc := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hloop)
  have hcnt := polyTimeFn_comp polyTimeFn_snd
    (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop))
  refine polyTimeFn_of_eq (polyTimeFn_pair hacc hcnt) fun z => ?_
  obtain ⟨h1, acc', cur', m', h2⟩ := hsim z
  simp only [packEvalDNF, evalDNFWord, init] at *
  change pairWord (fstWord (sndWord (iterFn stepC z (fstWord z).length (init z))))
    (sndWord (sndWord (sndWord (iterFn stepC z (fstWord z).length (init z))))) = _
  rw [h2, ← h1, h2]
  simp

/-- Exact evaluation theorem for `evalDNFWord` on `encodeDNF d`. -/
theorem evalDNFWord_encodeDNF (d : DNF) (α : Word) :
    evalDNFWord (encodeDNF d) α = (evalDNF (fun i => wordGetBit i α) d, dnfSize d) := by
  have hnePair : ∀ a b : Word, (pairWord a b).isEmpty = false := by
    intro a b; cases h : pairWord a b with
    | nil => have hl := congrArg List.length h; simp at hl
    | cons _ _ => rfl
  have hadd : ∀ (a b : Nat) (st : Word),
      iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α) (a + b) st =
      iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α) b
        (iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α) a st) := by
    intro a; induction a with
    | zero => intro _ _; simp [iterFn]
    | succ k ih => intro b st; rw [Nat.succ_add]; exact ih b _
  have hcube : ∀ (c : List (Nat × Bool)) (rest : Word) (acc cur : Bool) (cnt : Word),
      iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α)
        (c.length + 1) (pairWord (encodeCubeFlat c ++ rest) (pairWord [acc] (pairWord [cur] cnt))) =
      pairWord rest (pairWord [acc || (cur && evalCube (fun i => wordGetBit i α) c)]
        (pairWord [true] (List.replicate (c.length + 1) true ++ cnt))) := by
    intro c
    induction c with
    | nil =>
        intro rest acc cur cnt
        simp only [List.length_nil, encodeCubeFlat, pairWord_append, List.nil_append,
          iterFn, dnfStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hnePair,
          Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, evalCube, Bool.and_true]
        rfl
    | cons lit rs ih =>
        intro rest acc cur cnt
        rcases lit with ⟨i, pos⟩
        rw [List.length_cons, show rs.length + 1 + 1 = 1 + (rs.length + 1) by omega, hadd 1]
        have h1 : iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α) 1
            (pairWord (encodeCubeFlat ((i, pos) :: rs) ++ rest) (pairWord [acc] (pairWord [cur] cnt))) =
            pairWord (encodeCubeFlat rs ++ rest)
              (pairWord [acc] (pairWord [cur && (if pos then wordGetBit i α else !(wordGetBit i α))]
                (true :: cnt))) := by
          simp only [encodeCubeFlat, pairWord_append, iterFn, dnfStep, fstWord_pairWord,
            sndWord_pairWord, wordToBool_singleton, hnePair, Bool.false_eq_true, ↓reduceIte,
            List.isEmpty_cons, List.headD_cons, List.tail_cons, List.length_replicate]
        rw [h1, ih rest acc _ (true :: cnt)]
        simp only [evalCube, Bool.and_assoc]
        have hrep : List.replicate (rs.length + 1) true ++ (true :: cnt) =
            List.replicate (1 + (rs.length + 1)) true ++ cnt := by
          symm
          rw [show 1 + (rs.length + 1) = (rs.length + 1) + 1 by omega,
            List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep]
  have hdnf : ∀ (ds : DNF) (acc : Bool) (cnt : Word),
      iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α)
        (dnfSize ds) (pairWord (encodeDNF ds) (pairWord [acc] (pairWord [true] cnt))) =
      pairWord [] (pairWord [acc || evalDNF (fun i => wordGetBit i α) ds]
        (pairWord [true] (List.replicate (dnfSize ds) true ++ cnt))) := by
    intro ds
    induction ds with
    | nil => intro acc cnt; simp [dnfSize, encodeDNF, iterFn, evalDNF]
    | cons c cs ih =>
        intro acc cnt
        rw [dnfSize, hadd (c.length + 1) (dnfSize cs), encodeDNF, hcube c (encodeDNF cs) acc true cnt]
        simp only [Bool.true_and]
        rw [ih _ _]
        simp only [evalDNF, Bool.or_assoc, ← List.append_assoc, ← List.replicate_add,
          Nat.add_comm (dnfSize cs)]
  have hfreeze : ∀ (n : Nat) (acc cur : Bool) (cnt : Word),
      iterFn (fun u => dnfStep (sndWord (fstWord u)) (sndWord u)) (pairWord (encodeDNF d) α) n
        (pairWord [] (pairWord [acc] (pairWord [cur] cnt))) =
      pairWord [] (pairWord [acc] (pairWord [cur] cnt)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
        intro acc cur cnt
        simp only [iterFn, dnfStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        exact ih acc cur cnt
  have hsz_le : ∀ ds : DNF, dnfSize ds ≤ (encodeDNF ds).length := by
    have hcl : ∀ c : List (Nat × Bool), c.length + 1 ≤ (encodeCubeFlat c).length := by
      intro c; induction c with
      | nil => simp [encodeCubeFlat, pairWord_length]
      | cons lit rs ih =>
          rcases lit with ⟨i, pos⟩
          simp only [encodeCubeFlat, pairWord_length, List.length_cons, List.length_replicate]; omega
    intro ds
    induction ds with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
        have h1 := hcl c
        change c.length + 1 + dnfSize cs ≤ (encodeCubeFlat c ++ encodeDNF cs).length
        rw [List.length_append]; omega
  unfold evalDNFWord
  have hszd := hsz_le d
  rw [show (encodeDNF d).length = dnfSize d + ((encodeDNF d).length - dnfSize d) by omega,
    hadd, hdnf d false [], hfreeze]
  simp

/-! ## Section 2: Natural Problems in `Π_1^P`, `Σ_2^P`, and `Σ_k^P` (Stockmeyer §5) -/

/-- `FORMULA-EQUIV` language: on input `pairWord bound (pairWord φ ψ)`, decides whether both `φ`
and `ψ` are valid RPN formulas agreeing on every Boolean assignment `α` of length `≤ |bound|`. -/
noncomputable def formulaEquivLang : Lang :=
  open Classical in
  fun z =>
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let ψ := sndWord (sndWord z)
    decide (rpnOk φ = true ∧ rpnOk ψ = true ∧
      ∀ α : Word, α.length ≤ bound.length → evalRPNVal φ α = evalRPNVal ψ α)

/-- **Stockmeyer §5 (`FORMULA-EQUIV ∈ Π_1^P`):** Boolean formula equivalence lies in `Π_1^P = co-NP`. -/
theorem formulaEquivLang_inPiP1 : InPiP 1 formulaEquivLang := by
  classical
  refine (stockmeyer76_theorem_4_1_pi 1 formulaEquivLang).mpr ?_
  let R : Lang := fun u =>
    let z := fstWord u
    let α := sndWord u
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let ψ := sndWord (sndWord z)
    rpnOk φ && rpnOk ψ &&
      (!decide (α.length ≤ bound.length) || (evalRPNVal φ α == evalRPNVal ψ α))
  have hR : InP R := by
    have uz := polyTimeFn_fst
    have uα := polyTimeFn_snd
    have ub := polyTimeFn_comp polyTimeFn_fst uz
    have uφ := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd uz)
    have uψ := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz)
    have hokφ := polyTimeFn_comp polyTimeFn_fst
      (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uφ (polyTimeFn_const [])))
    have hokψ := polyTimeFn_comp polyTimeFn_fst
      (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uψ (polyTimeFn_const [])))
    have hvφ := polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uφ uα)))
    have hvψ := polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uψ uα)))
    exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq
      (polyTimeFn_andB (polyTimeFn_andB hokφ hokψ)
        (polyTimeFn_orB (polyTimeFn_notB (polyTimeFn_lenLe uα ub)) (polyTimeFn_eqWord hvφ hvψ)))
      fun u => by
        simp only [R, rpnOk, evalRPNVal, packRPN, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton]
        cases (runRPN (fstWord (sndWord (fstWord u))) (sndWord u)).2.2 <;>
          cases (runRPN (sndWord (sndWord (fstWord u))) (sndWord u)).2.2 <;> simp)
  refine ⟨PolyBound.lin, R, hR, fun z => ?_⟩
  simp only [formulaEquivLang, decide_eq_true_eq, R, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, PolyBound.eval_lin]
  have hbl := fstWord_length_le z
  constructor
  · rintro ⟨h1, h2, hall⟩ α _
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_cases hle : α.length ≤ (fstWord z).length
    · exact Or.inr (hall α hle)
    · exact Or.inl (by simp [hle])
  · intro hall
    have h0 := hall [] (Nat.zero_le _)
    refine ⟨h0.1.1, h0.1.2, fun α hle => ?_⟩
    rcases (hall α (by omega)).2 with hbad | heq
    · simp [hle] at hbad
    · exact heq

/-- `MIN-FORMULA` language: on input `pairWord bound (pairWord φ (pairWord sUnary capUnary))`,
decides whether `φ` is a valid RPN formula equivalent (on all assignments of length `≤ |bound|`)
to some valid RPN formula `ψ` of bit-length `≤ |capUnary|` and operator count `rpnSize ψ ≤ |sUnary|`. -/
noncomputable def minFormulaLang : Lang :=
  open Classical in
  fun z =>
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let sUnary := fstWord (sndWord (sndWord z))
    let capUnary := sndWord (sndWord (sndWord z))
    decide (rpnOk φ = true ∧
      ∃ ψ : Word, ψ.length ≤ capUnary.length ∧ rpnOk ψ = true ∧ rpnSize ψ ≤ sUnary.length ∧
        ∀ α : Word, α.length ≤ bound.length → evalRPNVal ψ α = evalRPNVal φ α)

/-- **Stockmeyer §5 (`MIN-FORMULA ∈ Σ_2^P`):** Boolean formula minimization lies in `Σ_2^P`. -/
theorem minFormulaLang_inSigmaP2 : InSigmaP 2 minFormulaLang := by
  classical
  refine (stockmeyer76_theorem_4_1_sigma 2 minFormulaLang).mpr ?_
  let Inner : Lang := fun u =>
    let z := fstWord u
    let ψ := sndWord u
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let sUnary := fstWord (sndWord (sndWord z))
    let capUnary := sndWord (sndWord (sndWord z))
    decide (ψ.length ≤ capUnary.length) && decide (rpnSize ψ ≤ sUnary.length) &&
      formulaEquivLang (pairWord bound (pairWord ψ φ))
  have hInner : BoundedQuant 1 false Inner := by
    let G : Lang := fun u =>
      let z := fstWord u
      let ψ := sndWord u
      let sUnary := fstWord (sndWord (sndWord z))
      let capUnary := sndWord (sndWord (sndWord z))
      decide (ψ.length ≤ capUnary.length) && decide (rpnSize ψ ≤ sUnary.length)
    have hG : InP G := by
      have uz := polyTimeFn_fst
      have uψ := polyTimeFn_snd
      have us := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz))
      have ucap := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz))
      have usz := polyTimeFn_comp polyTimeFn_rpnSizeUnary uψ
      exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq
        (polyTimeFn_andB (polyTimeFn_lenLe uψ ucap) (polyTimeFn_lenLe usz us))
        fun u => by simp [G])
    let EqM : Lang := fun u =>
      let z := fstWord u
      formulaEquivLang (pairWord (fstWord z) (pairWord (sndWord u) (fstWord (sndWord z))))
    have hEqM : BoundedQuant 1 false EqM :=
      boundedQuant_of_polyManyOne
        ⟨fun u => pairWord (fstWord (fstWord u)) (pairWord (sndWord u) (fstWord (sndWord (fstWord u)))),
          polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
            (polyTimeFn_pair polyTimeFn_snd
              (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))),
          fun _ => rfl⟩
        ((stockmeyer76_theorem_4_1_pi 1 formulaEquivLang).mp formulaEquivLang_inPiP1)
    have heq : Inner = interLang G EqM := by funext u; rfl
    rw [heq]
    exact boundedQuant_inter (boundedQuant_of_inP 1 false hG) hEqM
  refine ⟨PolyBound.lin, Inner, hInner, fun z => ?_⟩
  have hcap_le : (sndWord (sndWord (sndWord z))).length ≤ z.length :=
    Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
  simp only [minFormulaLang, decide_eq_true_eq, Inner, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, formulaEquivLang, PolyBound.eval_lin]
  constructor
  · rintro ⟨hφ, ψ, hψcap, hψok, hψsz, hequiv⟩
    exact ⟨ψ, by omega, ⟨hψcap, hψsz⟩, hψok, hφ, hequiv⟩
  · rintro ⟨ψ, _, ⟨hψcap, hψsz⟩, hψok, hφ, hequiv⟩
    exact ⟨hφ, ψ, hψcap, hψok, hψsz, hequiv⟩

/-- `MIN-DNF` language (Stockmeyer 1976, §5): on input
`pairWord bound (pairWord φ (pairWord sUnary capUnary))`, decides whether the valid RPN formula `φ`
has an equivalent DNF representation `d` of bit-length `≤ |capUnary|` and DNF size `≤ |sUnary|`
agreeing with `φ` on all assignments `α` of length `≤ |bound|`. -/
noncomputable def minDNFLang : Lang :=
  open Classical in
  fun z =>
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let sUnary := fstWord (sndWord (sndWord z))
    let capUnary := sndWord (sndWord (sndWord z))
    decide (rpnOk φ = true ∧
      ∃ d : Word, d.length ≤ capUnary.length ∧ (evalDNFWord d []).2 ≤ sUnary.length ∧
        ∀ α : Word, α.length ≤ bound.length → (evalDNFWord d α).1 = evalRPNVal φ α)

/-- **Flagship Theorem 4a (Stockmeyer 1976, §5 — `MIN-DNF ∈ Σ_2^P`):**
The DNF minimization problem `MIN-DNF` lies in `Σ_2^P`. -/
theorem minDNFLang_inSigmaP2 : InSigmaP 2 minDNFLang := by
  classical
  refine (stockmeyer76_theorem_4_1_sigma 2 minDNFLang).mpr ?_
  let Base : Lang := fun v =>
    let u := fstWord v
    let α := sndWord v
    let z := fstWord u
    let d := sndWord u
    let bound := fstWord z
    let φ := fstWord (sndWord z)
    let sUnary := fstWord (sndWord (sndWord z))
    let capUnary := sndWord (sndWord (sndWord z))
    rpnOk φ && decide (d.length ≤ capUnary.length) && decide ((evalDNFWord d []).2 ≤ sUnary.length) &&
      (!decide (α.length ≤ bound.length) || ((evalDNFWord d α).1 == evalRPNVal φ α))
  have hBase : InP Base := by
    have uu := polyTimeFn_fst
    have uα := polyTimeFn_snd
    have uz := polyTimeFn_comp polyTimeFn_fst uu
    have ud := polyTimeFn_comp polyTimeFn_snd uu
    have ub := polyTimeFn_comp polyTimeFn_fst uz
    have uφ := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd uz)
    have us := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz))
    have ucap := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz))
    have hokφ := polyTimeFn_comp polyTimeFn_fst
      (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uφ (polyTimeFn_const [])))
    have hdsz := polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp polyTimeFn_packEvalDNF (polyTimeFn_pair ud (polyTimeFn_const [])))
    have hdv := polyTimeFn_comp polyTimeFn_fst
      (polyTimeFn_comp polyTimeFn_packEvalDNF (polyTimeFn_pair ud uα))
    have hφv := polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_packRPN (polyTimeFn_pair uφ uα)))
    exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq
      (polyTimeFn_andB
        (polyTimeFn_andB (polyTimeFn_andB hokφ (polyTimeFn_lenLe ud ucap)) (polyTimeFn_lenLe hdsz us))
        (polyTimeFn_orB (polyTimeFn_notB (polyTimeFn_lenLe uα ub)) (polyTimeFn_eqWord hdv hφv)))
      fun v => by
        simp only [Base, rpnOk, evalRPNVal, packRPN, packEvalDNF, fstWord_pairWord,
          sndWord_pairWord, wordToBool_singleton, List.length_replicate]
        cases (evalDNFWord (sndWord (fstWord v)) (sndWord v)).1 <;>
          cases (runRPN (fstWord (sndWord (fstWord (fstWord v)))) (sndWord v)).2.2 <;> simp)
  let Inner : Lang := fun u =>
    decide (∀ α : Word, α.length ≤ PolyBound.lin.eval u.length → Base (pairWord u α) = true)
  have hInner : BoundedQuant 1 false Inner :=
    ⟨PolyBound.lin, Base, hBase, fun u => by simp [Inner]⟩
  refine ⟨PolyBound.lin, Inner, hInner, fun z => ?_⟩
  have hcap_le : (sndWord (sndWord (sndWord z))).length ≤ z.length :=
    Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
  simp only [minDNFLang, decide_eq_true_eq, Inner, Base, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, PolyBound.eval_lin]
  constructor
  · rintro ⟨hφ, d, hdcap, hdsz, hequiv⟩
    refine ⟨d, by omega, fun α _ => ⟨⟨⟨hφ, hdcap⟩, hdsz⟩, ?_⟩⟩
    by_cases hle : α.length ≤ (fstWord z).length
    · exact Or.inr (hequiv α hle)
    · exact Or.inl (by simp [hle])
  · rintro ⟨d, _, hall⟩
    have h0 := hall [] (Nat.zero_le _)
    have hbz : (fstWord z).length ≤ (pairWord z d).length :=
      Nat.le_trans (fstWord_length_le z) (by rw [pairWord_length]; omega)
    refine ⟨h0.1.1.1, d, h0.1.1.2, h0.1.2, fun α hle => ?_⟩
    rcases (hall α (by omega)).2 with hbad | heq
    · simp [hle] at hbad
    · exact heq

/-- Concrete integer expressions (`{atom}`, `∪`, `+`) from Stockmeyer & Meyer (1973) and
Stockmeyer (1976, §5), denoting finite subsets of `Nat`. -/
inductive IExpr : Type
  -- Singleton set `{n}`.
  | atom (n : Nat) : IExpr
  -- Set union `L(e₁) ∪ L(e₂)`.
  | union (e₁ e₂ : IExpr) : IExpr
  -- Minkowski sum `{a + b | a ∈ L(e₁), b ∈ L(e₂)}`.
  | add (e₁ e₂ : IExpr) : IExpr
  deriving DecidableEq, Repr

/-- Exact finite-set membership semantics of an `IExpr`. -/
def IExpr.mem : IExpr → Nat → Prop
  | .atom n, k => k = n
  | .union e₁ e₂, k => e₁.mem k ∨ e₂.mem k
  | .add e₁ e₂, k => ∃ a b, e₁.mem a ∧ e₂.mem b ∧ a + b = k

/-- Upper bound on all elements of `L(e)`. -/
def IExpr.maxVal : IExpr → Nat
  | .atom n => n
  | .union e₁ e₂ => max e₁.maxVal e₂.maxVal
  | .add e₁ e₂ => e₁.maxVal + e₂.maxVal

/-- Every member of `L(e)` is bounded by `e.maxVal`. -/
theorem IExpr.mem_le_maxVal {e : IExpr} {k : Nat} (h : e.mem k) : k ≤ e.maxVal := by
  induction e generalizing k with
  | atom m => simp only [IExpr.mem] at h; subst h; exact Nat.le_refl _
  | union e₁ e₂ ih₁ ih₂ =>
      rcases h with h1 | h2
      · exact Nat.le_trans (ih₁ h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih₂ h2) (Nat.le_max_right _ _)
  | add e₁ e₂ ih₁ ih₂ =>
      obtain ⟨a, b, ha, hb, rfl⟩ := h
      exact Nat.add_le_add (ih₁ ha) (ih₂ hb)

/-- Self-delimiting RPN encoding of an `IExpr`:
- `false :: List.replicate n true` pushes `{n}` (unary value `List.replicate n true`),
- `[true, false]` pops `b, a` and pushes `a` or `b` according to the next witness choice bit,
- `[true, true]` pops `b, a` and pushes `a ++ b` (unary addition!). -/
def encodeIExpr : IExpr → Word
  | .atom n => pairWord (false :: List.replicate n true) []
  | .union e₁ e₂ => encodeIExpr e₁ ++ encodeIExpr e₂ ++ pairWord [true, false] []
  | .add e₁ e₂ => encodeIExpr e₁ ++ encodeIExpr e₂ ++ pairWord [true, true] []

/-- Single step of witness-guided `IExpr` RPN evaluation on state
`pairWord ok (pairWord rem (pairWord choices stack))`, where `stack` is a `pairWord`-linked list
of unary `Nat` words. -/
def iexprStep (st : Word) : Word :=
  let ok := wordToBool (fstWord st)
  let s1 := sndWord st
  let rem := fstWord s1
  let s2 := sndWord s1
  let ch := fstWord s2
  let stk := sndWord s2
  if !ok || rem.isEmpty then st
  else
    let tok := fstWord rem
    let rem' := sndWord rem
    if !tok.isEmpty && !(tok.headD false) then
      pairWord [true] (pairWord rem' (pairWord ch (pairWord tok.tail stk)))
    else if tok == [true, false] then
      if stk.isEmpty || (sndWord stk).isEmpty then pairWord [false] (pairWord rem' (pairWord ch []))
      else
        let b := fstWord stk
        let a := fstWord (sndWord stk)
        let rest := sndWord (sndWord stk)
        let pick := if ch.headD false then b else a
        pairWord [true] (pairWord rem' (pairWord ch.tail (pairWord pick rest)))
    else if tok == [true, true] then
      if stk.isEmpty || (sndWord stk).isEmpty then pairWord [false] (pairWord rem' (pairWord ch []))
      else
        let b := fstWord stk
        let a := fstWord (sndWord stk)
        let rest := sndWord (sndWord stk)
        pairWord [true] (pairWord rem' (pairWord ch (pairWord (a ++ b) rest)))
    else pairWord [false] (pairWord rem' (pairWord ch []))

/-- Checks whether witness `choices` produces unary target `target` from RPN integer expression `e`. -/
def checkIExprWitness (e target choices : Word) : Bool :=
  let fin := iterFn (fun u => iexprStep (sndWord u))
    (pairWord e (pairWord target choices)) e.length
    (pairWord [true] (pairWord e (pairWord choices [])))
  let ok := wordToBool (fstWord fin)
  let rem := fstWord (sndWord fin)
  let stk := sndWord (sndWord (sndWord fin))
  ok && rem.isEmpty && !stk.isEmpty && (sndWord stk).isEmpty && (fstWord stk).length == target.length

/-- `checkIExprWitness` is `InP` on `pairWord e (pairWord target choices)`. -/
theorem checkIExprWitness_inP :
    InP (fun z => checkIExprWitness (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  have hstep : PolyTimeFn (fun u => iexprStep (sndWord u)) := by
    have ust := polyTimeFn_snd
    have uok := polyTimeFn_comp polyTimeFn_fst ust
    have us1 := polyTimeFn_comp polyTimeFn_snd ust
    have urem := polyTimeFn_comp polyTimeFn_fst us1
    have us2 := polyTimeFn_comp polyTimeFn_snd us1
    have uch := polyTimeFn_comp polyTimeFn_fst us2
    have ustk := polyTimeFn_comp polyTimeFn_snd us2
    have utok := polyTimeFn_comp polyTimeFn_fst urem
    have urem' := polyTimeFn_comp polyTimeFn_snd urem
    have ufail := polyTimeFn_pair (polyTimeFn_const [false])
      (polyTimeFn_pair urem' (polyTimeFn_pair uch (polyTimeFn_const [])))
    have ub := polyTimeFn_comp polyTimeFn_fst ustk
    have usnd := polyTimeFn_comp polyTimeFn_snd ustk
    have ua := polyTimeFn_comp polyTimeFn_fst usnd
    have urest := polyTimeFn_comp polyTimeFn_snd usnd
    have uempty2 := polyTimeFn_orB (polyTimeFn_isNil ustk) (polyTimeFn_isNil usnd)
    refine polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_orB (polyTimeFn_notB uok) (polyTimeFn_isNil urem)) ust
        (polyTimeFn_ite (polyTimeFn_andB (polyTimeFn_notB (polyTimeFn_isNil utok))
            (polyTimeFn_notB (polyTimeFn_head utok)))
          (polyTimeFn_pair (polyTimeFn_const [true])
            (polyTimeFn_pair urem' (polyTimeFn_pair uch (polyTimeFn_pair (polyTimeFn_tail utok) ustk))))
          (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [true, false]))
            (polyTimeFn_ite uempty2 ufail
              (polyTimeFn_pair (polyTimeFn_const [true])
                (polyTimeFn_pair urem' (polyTimeFn_pair (polyTimeFn_tail uch)
                  (polyTimeFn_pair (polyTimeFn_ite (polyTimeFn_head uch) ub ua) urest)))))
            (polyTimeFn_ite (polyTimeFn_eqWord utok (polyTimeFn_const [true, true]))
              (polyTimeFn_ite uempty2 ufail
                (polyTimeFn_pair (polyTimeFn_const [true])
                  (polyTimeFn_pair urem' (polyTimeFn_pair uch
                    (polyTimeFn_pair (polyTimeFn_append ua ub) urest)))))
              ufail)))) fun u => by
      simp only [iexprStep, wordToBool_singleton]
  let M : PolyBound := ((PolyBound.const 12).mul PolyBound.lin).add (PolyBound.const 24)
  have hM : ∀ z : Word, 12 * z.length + 24 ≤ M.eval z.length := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 12).mul PolyBound.lin) (PolyBound.const 24) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 12) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2; dsimp only [M]; omega
  let stepC : Word → Word := fun u =>
    let out := iexprStep (sndWord u)
    if decide (out.length ≤ M.eval (fstWord u).length) then out else []
  have hstepC : PolyTimeFn stepC :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hstep (polyTimeFn_comp (polyTimeFn_polyUnary M) polyTimeFn_fst))
        hstep (polyTimeFn_const [])) fun u => by simp [stepC]
  let init : Word → Word := fun z =>
    pairWord [true] (pairWord (fstWord z) (pairWord (sndWord (sndWord z)) []))
  have hinit : PolyTimeFn init :=
    polyTimeFn_pair (polyTimeFn_const [true])
      (polyTimeFn_pair polyTimeFn_fst
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd) (polyTimeFn_const [])))
  have hloop : PolyTimeFn (fun z => iterFn stepC z (fstWord z).length (init z)) := by
    refine polyTimeFn_iter_bounded M polyTimeFn_fst hinit hstepC ?_ ?_
    · intro z
      have h1 := fstWord_length_le z
      have h2 := Nat.le_trans (sndWord_length_le (sndWord z)) (sndWord_length_le z)
      have hm := hM z
      simp only [init, pairWord_length, List.length_singleton, List.length_nil]; omega
    · intro z _ _; simp only [stepC, fstWord_pairWord]; split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  -- Length invariant: `2 * rem.length + stk.length ≤ 2 * e.length`!
  -- Check: pushing `tok.tail` onto `stk` increases `stk.length` by `2 * |tok.tail| + 2`, while
  -- consuming `tok` from `rem` decreases `rem.length` by `2 * |tok| + 2 ≥ 2 * |tok.tail| + 4`,
  -- so `rem.length + stk.length` NEVER increases on push, union, OR add!
  have hsim : ∀ z : Word,
      iterFn stepC z (fstWord z).length (init z) =
        iterFn (fun u => iexprStep (sndWord u))
          (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))))
          (fstWord z).length (init z) := by
    intro z
    have hfz := fstWord_length_le z
    have hcz := Nat.le_trans (sndWord_length_le (sndWord z)) (sndWord_length_le z)
    have haux : ∀ (n : Nat) (ok : Bool) (rem ch stk : Word),
        rem.length + stk.length ≤ (fstWord z).length → ch.length ≤ z.length →
        iterFn stepC z n (pairWord [ok] (pairWord rem (pairWord ch stk))) =
          iterFn (fun u => iexprStep (sndWord u))
            (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) (sndWord (sndWord z)))) n
            (pairWord [ok] (pairWord rem (pairWord ch stk))) := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih =>
          intro ok rem ch stk hrs hcl
          have hm := hM z
          have hpack_le : ∀ (ok' : Bool) (rem' ch' stk' : Word),
              rem'.length + stk'.length ≤ (fstWord z).length → ch'.length ≤ z.length →
              (pairWord [ok'] (pairWord rem' (pairWord ch' stk'))).length ≤ M.eval z.length := by
            intro _ _ _ _ h1 h2
            rw [pairWord_length, pairWord_length, pairWord_length]; simp only [List.length_singleton]; omega
          simp only [iterFn]
          by_cases hstop : (!ok || rem.isEmpty) = true
          · have hr1 : iexprStep (pairWord [ok] (pairWord rem (pairWord ch stk))) =
                pairWord [ok] (pairWord rem (pairWord ch stk)) := by
              simp only [iexprStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hstop, ↓reduceIte]
            have hle := hpack_le ok rem ch stk hrs hcl
            have hsc : stepC (pairWord z (pairWord [ok] (pairWord rem (pairWord ch stk)))) =
                pairWord [ok] (pairWord rem (pairWord ch stk)) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord, hr1, hle, decide_true, ↓reduceIte]
            simp only [sndWord_pairWord, hr1, hsc]
            exact ih ok rem ch stk hrs hcl
          · have hstopf : (!ok || rem.isEmpty) = false := Bool.eq_false_iff.mpr hstop
            have hrem_ne : rem ≠ [] := fun h => by rw [h] at hstopf; simp at hstopf
            have hrem_dec : 2 * (fstWord rem).length + (sndWord rem).length + 2 ≤ rem.length ∨
                (fstWord rem = [] ∧ sndWord rem = []) := by
              unfold fstWord sndWord
              cases hu : unpairWord rem with
              | none => exact Or.inr ⟨rfl, rfl⟩
              | some p =>
                  rcases p with ⟨a, b⟩
                  have hl := congrArg List.length (unpairWord_sound hu)
                  simp only [pairWord_length] at hl; dsimp only; exact Or.inl (by omega)
            have hsnd_lt := sndWord_length_lt hrem_ne
            have hstep_inv : ∃ ok' ch' stk',
                (sndWord rem).length + stk'.length ≤ (fstWord z).length ∧ ch'.length ≤ z.length ∧
                iexprStep (pairWord [ok] (pairWord rem (pairWord ch stk))) =
                  pairWord [ok'] (pairWord (sndWord rem) (pairWord ch' stk')) := by
              simp only [iexprStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                hstopf, Bool.false_eq_true, ↓reduceIte]
              split
              · next htok =>
                  have htl_lt : (fstWord rem).tail.length < (fstWord rem).length := by
                    cases h : fstWord rem with
                    | nil => simp [h] at htok
                    | cons _ tl => simp
                  have hbound : (sndWord rem).length + (pairWord (fstWord rem).tail stk).length ≤
                      (fstWord z).length := by
                    rw [pairWord_length]
                    rcases hrem_dec with h1 | ⟨hnil, _⟩
                    · omega
                    · simp [hnil] at htok
                  exact ⟨true, ch, pairWord (fstWord rem).tail stk, hbound, hcl, rfl⟩
              · split
                · split
                  · exact ⟨false, ch, [], by simp; omega, hcl, rfl⟩
                  · next hne2 =>
                      have hstk_dec : 2 * (fstWord stk).length +
                          2 * (fstWord (sndWord stk)).length + (sndWord (sndWord stk)).length + 4 ≤
                          stk.length ∨
                          (fstWord (sndWord stk) = [] ∧ sndWord (sndWord stk) = []) := by
                        unfold fstWord sndWord
                        cases h1 : unpairWord stk with
                        | none =>
                            have hsn : sndWord stk = [] := by simp [sndWord, h1]
                            simp [hsn] at hne2
                        | some p1 =>
                            have hl1 := congrArg List.length (unpairWord_sound h1)
                            simp only [pairWord_length] at hl1
                            cases h2 : unpairWord p1.2 with
                            | none => exact Or.inr ⟨rfl, rfl⟩
                            | some p2 =>
                                have hl2 := congrArg List.length (unpairWord_sound h2)
                                simp only [pairWord_length] at hl2
                                exact Or.inl (by dsimp only; omega)
                      have hch_tl : ch.tail.length ≤ z.length := by
                        cases ch with
                        | nil => simp
                        | cons _ _ => simp at hcl ⊢; omega
                      have hpick_le : (pairWord (if ch.headD false = true then fstWord stk
                          else fstWord (sndWord stk)) (sndWord (sndWord stk))).length ≤ stk.length := by
                        rw [pairWord_length]
                        rcases hstk_dec with h1 | ⟨h2, h3⟩
                        · split <;> omega
                        · have h1 : 2 * (fstWord stk).length + (sndWord stk).length + 2 ≤ stk.length ∨
                              (fstWord stk = [] ∧ sndWord stk = []) := by
                            unfold fstWord sndWord
                            cases hu : unpairWord stk with
                            | none => exact Or.inr ⟨rfl, rfl⟩
                            | some p =>
                                have hl := congrArg List.length (unpairWord_sound hu)
                                simp only [pairWord_length] at hl; dsimp only; exact Or.inl (by omega)
                          rcases h1 with h1 | ⟨_, hb⟩
                          · split <;> simp [h2, h3] at * <;> omega
                          · simp [hb] at hne2
                      exact ⟨true, ch.tail, _, by omega, hch_tl, rfl⟩
                · split
                  · split
                    · exact ⟨false, ch, [], by simp; omega, hcl, rfl⟩
                    · next hne2 =>
                        have hadd_le : (pairWord (fstWord (sndWord stk) ++ fstWord stk)
                            (sndWord (sndWord stk))).length ≤ stk.length := by
                          rw [pairWord_length, List.length_append]
                          unfold fstWord sndWord at *
                          cases h1 : unpairWord stk with
                          | none => simp [h1] at hne2
                          | some p1 =>
                              have hl1 := congrArg List.length (unpairWord_sound h1)
                              simp only [pairWord_length] at hl1
                              cases h2 : unpairWord p1.2 with
                              | none => simp; omega
                              | some p2 =>
                                  have hl2 := congrArg List.length (unpairWord_sound h2)
                                  simp only [pairWord_length] at hl2
                                  dsimp only; omega
                        exact ⟨true, ch, _, by omega, hcl, rfl⟩
                  · exact ⟨false, ch, [], by simp; omega, hcl, rfl⟩
            obtain ⟨ok', ch', stk', hrs', hcl', hr1⟩ := hstep_inv
            have hle := hpack_le ok' (sndWord rem) ch' stk' hrs' hcl'
            have hsc : stepC (pairWord z (pairWord [ok] (pairWord rem (pairWord ch stk)))) =
                pairWord [ok'] (pairWord (sndWord rem) (pairWord ch' stk')) := by
              simp only [stepC, fstWord_pairWord, sndWord_pairWord, hr1, hle, decide_true, ↓reduceIte]
            simp only [sndWord_pairWord, hr1, hsc]
            exact ih ok' (sndWord rem) ch' stk' hrs' hcl'
    exact haux (fstWord z).length true (fstWord z) (sndWord (sndWord z)) [] (by simp) hcz
  have hok := polyTimeFn_comp polyTimeFn_fst hloop
  have hrem := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hloop)
  have hstk := polyTimeFn_comp polyTimeFn_snd
    (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop))
  have htop := polyTimeFn_comp polyTimeFn_fst hstk
  have htgt := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have hlenEq := polyTimeFn_andB (polyTimeFn_lenLe htop htgt) (polyTimeFn_lenLe htgt htop)
  refine inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_andB
      (polyTimeFn_andB
        (polyTimeFn_andB (polyTimeFn_andB hok (polyTimeFn_isNil hrem))
          (polyTimeFn_notB (polyTimeFn_isNil hstk)))
        (polyTimeFn_isNil (polyTimeFn_comp polyTimeFn_snd hstk)))
      hlenEq) fun z => ?_)
  simp only [checkIExprWitness, hsim z, init, wordToBool_singleton]
  have hle_eq : (decide ((fstWord (sndWord (sndWord (sndWord
      (iterFn (fun u => iexprStep (sndWord u))
        (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))))
        (fstWord z).length
        (pairWord [true] (pairWord (fstWord z) (pairWord (sndWord (sndWord z)) [])))))))).length ≤
      (fstWord (sndWord z)).length) &&
      decide ((fstWord (sndWord z)).length ≤ (fstWord (sndWord (sndWord (sndWord
      (iterFn (fun u => iexprStep (sndWord u))
        (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))))
        (fstWord z).length
        (pairWord [true] (pairWord (fstWord z) (pairWord (sndWord (sndWord z)) [])))))))).length)) =
      ((fstWord (sndWord (sndWord (sndWord
      (iterFn (fun u => iexprStep (sndWord u))
        (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))))
        (fstWord z).length
        (pairWord [true] (pairWord (fstWord z) (pairWord (sndWord (sndWord z)) [])))))))).length ==
      (fstWord (sndWord z)).length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  rw [hle_eq]

/-- Integer-Expression Membership (`IExprMember`): on `pairWord e target`, true iff some witness
`choices` of length `≤ |e|` makes `checkIExprWitness e target choices = true`. -/
noncomputable def iexprMemberLang : Lang :=
  open Classical in
  fun z =>
    decide (∃ choices : Word, choices.length ≤ (fstWord z).length ∧
      checkIExprWitness (fstWord z) (sndWord z) choices = true)

/-- **Stockmeyer §5 (`IExprMember ∈ Σ_1^P`):** Integer-expression membership lies in `Σ_1^P = NP`. -/
theorem iexprMemberLang_inSigmaP1 : InSigmaP 1 iexprMemberLang := by
  classical
  refine (stockmeyer76_theorem_4_1_sigma 1 iexprMemberLang).mpr ?_
  let R : Lang := fun u =>
    let z := fstWord u
    let ch := sndWord u
    decide (ch.length ≤ (fstWord z).length) && checkIExprWitness (fstWord z) (sndWord z) ch
  have hR : InP R := by
    have hchk : InP (fun u => checkIExprWitness (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u)) :=
      inP_of_polyManyOne
        ⟨fun u => pairWord (fstWord (fstWord u)) (pairWord (sndWord (fstWord u)) (sndWord u)),
          polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
            (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) polyTimeFn_snd),
          fun u => by simp⟩ checkIExprWitness_inP
    have hlen : InP (fun u => decide ((sndWord u).length ≤ (fstWord (fstWord u)).length)) :=
      inP_of_polyTimeFn_bool (polyTimeFn_lenLe polyTimeFn_snd (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst))
    exact inP_inter hlen hchk
  refine ⟨PolyBound.lin, R, hR, fun z => ?_⟩
  have hfz := fstWord_length_le z
  simp only [iexprMemberLang, decide_eq_true_eq, R, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, PolyBound.eval_lin]
  constructor
  · rintro ⟨ch, hle, hok⟩; exact ⟨ch, by omega, hle, hok⟩
  · rintro ⟨ch, _, hle, hok⟩; exact ⟨ch, hle, hok⟩

/-- Integer-Expression Non-Equivalence (`INEQ`, Stockmeyer-Meyer 1973 / Stockmeyer 1976 §5):
on input `pairWord e₁ e₂`, decides whether there exists a unary number `t` of length `≤ |e₁| + |e₂|`
distinguishing `L(e₁)` from `L(e₂)` (`iexprMemberLang (pairWord e₁ t) ≠ iexprMemberLang (pairWord e₂ t)`). -/
noncomputable def iexprIneqLang : Lang :=
  open Classical in
  fun z =>
    let e₁ := fstWord z
    let e₂ := sndWord z
    decide (∃ t : Word, t.length ≤ e₁.length + e₂.length ∧
      iexprMemberLang (pairWord e₁ t) ≠ iexprMemberLang (pairWord e₂ t))

/-- **Flagship Theorem 4b (Stockmeyer 1976, §5 — `INEQ ∈ Σ_2^P`):**
Integer-expression non-equivalence lies in `Σ_2^P`. -/
theorem iexprIneqLang_inSigmaP2 : InSigmaP 2 iexprIneqLang := by
  classical
  refine (stockmeyer76_theorem_4_1_sigma 2 iexprIneqLang).mpr ?_
  have hMemSig : BoundedQuant 1 true iexprMemberLang :=
    (stockmeyer76_theorem_4_1_sigma 1 iexprMemberLang).mp iexprMemberLang_inSigmaP1
  have hMemPi : BoundedQuant 1 false (compLang iexprMemberLang) :=
    (boundedQuant_comp 1 false iexprMemberLang).mp (by simpa using hMemSig)
  -- Express `iexprMemberLang (e₁, t) ≠ iexprMemberLang (e₂, t)` as
  -- `(M(e₁, t) ∧ ¬M(e₂, t)) ∨ (M(e₂, t) ∧ ¬M(e₁, t))`, lifting both `M` and `¬M` into `Σ_2` and
  -- contracting the outer `∃ t` into `Σ_2`!
  let M1 : Lang := fun u => iexprMemberLang (pairWord (fstWord (fstWord u)) (sndWord u))
  let M2 : Lang := fun u => iexprMemberLang (pairWord (sndWord (fstWord u)) (sndWord u))
  let G : Lang := fun u =>
    decide ((sndWord u).length ≤ (fstWord (fstWord u)).length + (sndWord (fstWord u)).length)
  have hM1 : BoundedQuant 2 true M1 :=
    boundedQuant_mono_step 1 true M1 (boundedQuant_of_polyManyOne
      ⟨fun u => pairWord (fstWord (fstWord u)) (sndWord u),
        polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst) polyTimeFn_snd,
        fun _ => rfl⟩ hMemSig)
  have hM2 : BoundedQuant 2 true M2 :=
    boundedQuant_mono_step 1 true M2 (boundedQuant_of_polyManyOne
      ⟨fun u => pairWord (sndWord (fstWord u)) (sndWord u),
        polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) polyTimeFn_snd,
        fun _ => rfl⟩ hMemSig)
  have hNM1 : BoundedQuant 2 true (compLang M1) :=
    boundedQuant_lift_flip (boundedQuant_of_polyManyOne
      ⟨fun u => pairWord (fstWord (fstWord u)) (sndWord u),
        polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst) polyTimeFn_snd,
        fun _ => rfl⟩ hMemPi)
  have hNM2 : BoundedQuant 2 true (compLang M2) :=
    boundedQuant_lift_flip (boundedQuant_of_polyManyOne
      ⟨fun u => pairWord (sndWord (fstWord u)) (sndWord u),
        polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) polyTimeFn_snd,
        fun _ => rfl⟩ hMemPi)
  have hG : InP G := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_lenLe polyTimeFn_snd
      (polyTimeFn_append (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
        (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst)))
    fun u => by simp [G, List.length_append])
  let Body : Lang := interLang G (unionLang (interLang M1 (compLang M2)) (interLang M2 (compLang M1)))
  have hBody : BoundedQuant 2 true Body :=
    boundedQuant_inter (boundedQuant_of_inP 2 true hG)
      (boundedQuant_union (boundedQuant_inter hM1 hNM2) (boundedQuant_inter hM2 hNM1))
  refine boundedQuant_exists_merge hBody (p := (PolyBound.const 2).mul PolyBound.lin) fun z => ?_
  have h1 := fstWord_length_le z
  have h2 := sndWord_length_le z
  have hm := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin z.length
  simp only [PolyBound.eval_const, PolyBound.eval_lin] at hm
  simp only [iexprIneqLang, decide_eq_true_eq, Body, interLang, unionLang, G, M1, M2, compLang,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨t, htle, hne⟩
    refine ⟨t, by omega, htle, ?_⟩
    cases h1b : iexprMemberLang (pairWord (fstWord z) t) <;>
      cases h2b : iexprMemberLang (pairWord (sndWord z) t) <;> simp_all
  · rintro ⟨t, _, htle, hcase⟩
    refine ⟨t, htle, ?_⟩
    rcases hcase with ⟨h1t, h2f⟩ | ⟨h2t, h1f⟩
    · simp [h1t, h2f]
    · simp [h2t, h1f]

/-- Recursive semantics of Stockmeyer's `k`-alternating quantified Boolean formula problem `B_k`:
given `k` remaining blocks `blocks = pairWord b_1 (pairWord b_2 ...)` (unary block lengths) and
accumulated assignment `pref`, alternates `∃` (when `ex = true`) and `∀` (when `ex = false`) over
exact-length bit-blocks `y.length = (fstWord blocks).length`, evaluating `rpnOk φ ∧ evalRPNVal φ pref`
at the leaves. -/
def evalAlternatingB : Nat → Bool → Word → Word → Word → Prop
  | 0, _, φ, _, pref => rpnOk φ = true ∧ evalRPNVal φ pref = true
  | k + 1, true, φ, blocks, pref =>
      ∃ y : Word, y.length = (fstWord blocks).length ∧
        evalAlternatingB k false φ (sndWord blocks) (pref ++ y)
  | k + 1, false, φ, blocks, pref =>
      ∀ y : Word, y.length = (fstWord blocks).length →
        evalAlternatingB k true φ (sndWord blocks) (pref ++ y)

/-- Stockmeyer's `k`-alternating formula family `B_k` (`k ≥ 1`, with `B_1 = SAT` and `B_2`
`Σ_2^P`-complete): input is `pairWord φ blocks` where `blocks` packs the `k` unary variable-block
lengths. -/
noncomputable def bkLang (k : Nat) : Lang :=
  open Classical in
  fun z => decide (evalAlternatingB k true (fstWord z) (sndWord z) [])

/-- Helper language for `evalAlternatingB` at arbitrary prefix `pref`. -/
noncomputable def evalAlternatingBLang (k : Nat) (ex : Bool) : Lang :=
  open Classical in
  fun z => decide (evalAlternatingB k ex (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)))

/-- Exact propositional characterization of `evalAlternatingBLang`. -/
@[simp] theorem evalAlternatingBLang_eq_true (k : Nat) (ex : Bool) (z : Word) :
    evalAlternatingBLang k ex z = true ↔
      evalAlternatingB k ex (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)) := by
  simp [evalAlternatingBLang]

/-- Generalized `BoundedQuant` membership for `evalAlternatingB` at arbitrary prefix `pref`. -/
theorem evalAlternatingB_inBoundedQuant (k : Nat) :
    ∀ ex : Bool, BoundedQuant k ex (evalAlternatingBLang k ex) := by
  induction k with
  | zero =>
      intro ex
      have hP : InP (evalAlternatingBLang 0 ex) := by
        have h1 : InP (fun z => rpnOk (fstWord z)) :=
          inP_of_polyManyOne ⟨fstWord, polyTimeFn_fst, fun _ => rfl⟩ rpnOk_inP
        have h2 : InP (fun z => evalRPNVal (fstWord z) (sndWord (sndWord z))) :=
          inP_of_polyManyOne
            ⟨fun z => pairWord (fstWord z) (sndWord (sndWord z)),
              polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd),
              fun z => by simp⟩ evalRPNVal_inP
        obtain ⟨p, T, hf, hT, hv⟩ := inP_inter h1 h2
        refine ⟨p, T, hf, hT, fun z => ?_⟩
        rw [hv z]; apply Bool.eq_iff_iff.mpr
        simp [interLang, evalAlternatingBLang_eq_true, evalAlternatingB]
      cases ex <;> exact hP
  | succ k ih =>
      intro ex
      let stepMap : Word → Word := fun u =>
        let z := fstWord u
        let y := sndWord u
        pairWord (fstWord z) (pairWord (sndWord (fstWord (sndWord z))) (sndWord (sndWord z) ++ y))
      have hstepMap : PolyTimeFn stepMap :=
        polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
          (polyTimeFn_pair
            (polyTimeFn_comp polyTimeFn_snd
              (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst)))
            (polyTimeFn_append
              (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))
              polyTimeFn_snd))
      let LenEq : Lang := fun u =>
        decide ((sndWord u).length = (fstWord (fstWord (sndWord (fstWord u)))).length)
      have hLenEq : InP LenEq := by
        have uy := polyTimeFn_snd
        have ub := polyTimeFn_comp polyTimeFn_fst
          (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))
        exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq
          (polyTimeFn_andB (polyTimeFn_lenLe uy ub) (polyTimeFn_lenLe ub uy))
          fun u => by
            simp only [LenEq, wordToBool_singleton]; congr 1; apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      cases ex with
      | true =>
          have hSub : BoundedQuant k false (fun u => evalAlternatingBLang k false (stepMap u)) :=
            boundedQuant_of_polyManyOne ⟨stepMap, hstepMap, fun _ => rfl⟩ (ih false)
          refine ⟨PolyBound.lin, interLang LenEq (fun u => evalAlternatingBLang k false (stepMap u)),
            boundedQuant_inter (boundedQuant_of_inP k false hLenEq) hSub, fun z => ?_⟩
          have hb_le : (fstWord (fstWord (sndWord z))).length ≤ z.length :=
            Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le _))
          rw [evalAlternatingBLang_eq_true]
          simp only [evalAlternatingB, interLang, LenEq, stepMap, fstWord_pairWord, sndWord_pairWord,
            Bool.and_eq_true, decide_eq_true_eq, evalAlternatingBLang_eq_true, PolyBound.eval_lin]
          constructor
          · rintro ⟨y, hyeq, hsub⟩; exact ⟨y, by omega, hyeq, hsub⟩
          · rintro ⟨y, _, hyeq, hsub⟩; exact ⟨y, hyeq, hsub⟩
      | false =>
          have hSub : BoundedQuant k true (fun u => evalAlternatingBLang k true (stepMap u)) :=
            boundedQuant_of_polyManyOne ⟨stepMap, hstepMap, fun _ => rfl⟩ (ih true)
          refine ⟨PolyBound.lin, unionLang (compLang LenEq) (fun u => evalAlternatingBLang k true (stepMap u)),
            boundedQuant_union (boundedQuant_of_inP k true (inP_comp hLenEq)) hSub, fun z => ?_⟩
          have hb_le : (fstWord (fstWord (sndWord z))).length ≤ z.length :=
            Nat.le_trans (fstWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le _))
          rw [evalAlternatingBLang_eq_true]
          simp only [evalAlternatingB, unionLang, compLang, LenEq, stepMap, fstWord_pairWord,
            sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            evalAlternatingBLang_eq_true, PolyBound.eval_lin]
          constructor
          · intro hall y _
            by_cases hyeq : y.length = (fstWord (fstWord (sndWord z))).length
            · exact Or.inr (hall y hyeq)
            · exact Or.inl hyeq
          · intro hall y hyeq
            rcases hall y (by omega) with hbad | hok
            · exact absurd hyeq hbad
            · exact hok

/-- **Stockmeyer §5 (`B_k ∈ Σ_k^P`):** For every `k : Nat`, Stockmeyer's `k`-alternating formula
problem `bkLang k` lies in `Σ_k^P`. -/
theorem bkLang_inSigmaP (k : Nat) : InSigmaP k (bkLang k) := by
  refine (stockmeyer76_theorem_4_1_sigma k (bkLang k)).mpr ?_
  exact boundedQuant_of_polyManyOne
    ⟨fun z => pairWord (fstWord z) (pairWord (sndWord z) []),
      polyTimeFn_pair polyTimeFn_fst (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const [])),
      fun z => by simp [bkLang, evalAlternatingBLang]⟩
    (evalAlternatingB_inBoundedQuant k true)

/-! ## Section 3: Flat Boolean Circuits, Tseitin / Dual-Tseitin Reductions, and `B_1` / `B_2` Completeness -/

/-- A single gate in a flat DAG Boolean circuit. Wire indices `< inLen` are input variables;
gate `j` (`0 ≤ j < gates.length`) defines wire `inLen + j` and may only reference wires `< inLen + j`. -/
inductive Gate : Type
  -- Constant gate outputting `b`.
  | const (b : Bool) : Gate
  -- Unary negation gate `¬ wire[a]`.
  | neg (a : Nat) : Gate
  -- Binary conjunction gate `wire[a] ∧ wire[b]`.
  | and (a b : Nat) : Gate
  -- Binary disjunction gate `wire[a] ∨ wire[b]`.
  | or (a b : Nat) : Gate
  deriving DecidableEq, Repr

/-- Evaluates a single `Gate` given an assignment `val : Nat → Bool` to all earlier wires. -/
def Gate.eval (val : Nat → Bool) : Gate → Bool
  | .const b => b
  | .neg a => !(val a)
  | .and a b => val a && val b
  | .or a b => val a || val b

/-- Translates a `Gate` into an equivalent `BFormula` over wire variables. -/
def Gate.toBFormula : Gate → BFormula
  | .const b => .const b
  | .neg a => .neg (.var a)
  | .and a b => .and (.var a) (.var b)
  | .or a b => .or (.var a) (.var b)

/-- `Gate.toBFormula` evaluates identically to `Gate.eval`. -/
@[simp] theorem Gate.eval_toBFormula (val : Nat → Bool) (g : Gate) :
    g.toBFormula.eval val = g.eval val := by
  cases g <;> rfl

/-- Acyclicity predicate on a single `Gate`: all referenced wire indices are strictly `< bound`. -/
def Gate.WellFormed (bound : Nat) : Gate → Prop
  | .const _ => True
  | .neg a => a < bound
  | .and a b => a < bound ∧ b < bound
  | .or a b => a < bound ∧ b < bound

/-- `Gate.eval` depends only on wire indices `< bound` when `Gate.WellFormed bound`. -/
theorem Gate.eval_congr {bound : Nat} {g : Gate} (hwf : g.WellFormed bound)
    {v₁ v₂ : Nat → Bool} (h : ∀ i < bound, v₁ i = v₂ i) : g.eval v₁ = g.eval v₂ := by
  cases g with
  | const _ => rfl
  | neg a => simp [Gate.eval, h a hwf]
  | and a b => simp [Gate.eval, h a hwf.1, h b hwf.2]
  | or a b => simp [Gate.eval, h a hwf.1, h b hwf.2]

/-- A concrete flat DAG Boolean circuit with `inLen` input wires, a gate list `gates` (stored
oldest-first: gate `j` defines wire `inLen + j`), and output wire index `out`. -/
structure Circuit where
  -- Number of input variable wires `0, ..., inLen - 1`.
  inLen : Nat
  -- Ordered gate list; gate `j` defines wire `inLen + j`.
  gates : List Gate
  -- Designated output wire index `< inLen + gates.length`.
  out : Nat
  deriving DecidableEq, Repr

/-- Acyclicity of a gate list starting at wire index `base`. -/
def gatesWellFormed : Nat → List Gate → Prop
  | _, [] => True
  | base, g :: gs => g.WellFormed base ∧ gatesWellFormed (base + 1) gs

/-- Well-formedness of a `Circuit`: every gate is acyclic and `out < inLen + gates.length`. -/
def Circuit.WellFormed (C : Circuit) : Prop :=
  gatesWellFormed C.inLen C.gates ∧ C.out < C.inLen + C.gates.length

/-- Appends a single gate value `b` at wire index `base` onto a valuation `val`. -/
def setWire (val : Nat → Bool) (base : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = base then b else val i

/-- Evaluates a gate list `gs` starting at wire index `base` over base valuation `val`, returning
both the updated wire valuation and the list of gate output bits (oldest-first). -/
def evalGateList : Nat → (Nat → Bool) → List Gate → (Nat → Bool) × List Bool
  | _, val, [] => (val, [])
  | base, val, g :: gs =>
      let b := g.eval val
      let (val', bs) := evalGateList (base + 1) (setWire val base b) gs
      (val', b :: bs)

/-- Exact bit-vector of all gate outputs of a `Circuit` on input assignment `α`. -/
def Circuit.gateOutputs (C : Circuit) (α : Nat → Bool) : Word :=
  (evalGateList C.inLen α C.gates).2

/-- Evaluates a `Circuit` on input assignment `α` by reading wire `C.out`. -/
def Circuit.eval (C : Circuit) (α : Nat → Bool) : Bool :=
  (evalGateList C.inLen α C.gates).1 C.out

/-- Length of `evalGateList base val gs`'s output bit list equals `gs.length`. -/
theorem evalGateList_length (base : Nat) (val : Nat → Bool) (gs : List Gate) :
    (evalGateList base val gs).2.length = gs.length := by
  induction gs generalizing base val with
  | nil => rfl
  | cons g gs ih => simp [evalGateList, ih]

/-- `evalGateList base val gs` leaves all wires `< base` unchanged and assigns wire `base + j` to
`(evalGateList base val gs).2.getD j false` for every `j < gs.length`. -/
theorem evalGateList_spec (base : Nat) (val : Nat → Bool) (gs : List Gate) :
    (∀ i < base, (evalGateList base val gs).1 i = val i) ∧
    (∀ j < gs.length, (evalGateList base val gs).1 (base + j) =
      wordGetBit j (evalGateList base val gs).2) := by
  induction gs generalizing base val with
  | nil => exact ⟨fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | cons g gs ih =>
      obtain ⟨hlow, hhi⟩ := ih (base + 1) (setWire val base (g.eval val))
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · dsimp only [evalGateList]
        rw [hlow i (by omega)]
        simp only [setWire, show i ≠ base by omega, ↓reduceIte]
      · dsimp only [evalGateList]
        cases j with
        | zero =>
            rw [show base + 0 = base by omega, hlow base (by omega)]
            simp [setWire, wordGetBit]
        | succ r =>
            rw [show base + (r + 1) = (base + 1) + r by omega,
              hhi r (by simp at hj; omega)]
            simp [wordGetBit]

/-- Logical equivalence formula `a ↔ b` encoded as `(¬a ∨ b) ∧ (¬b ∨ a)`. -/
def iffBFormula (a b : BFormula) : BFormula :=
  .and (.or (.neg a) b) (.or (.neg b) a)

/-- `iffBFormula` evaluates to `a.eval α == b.eval α`. -/
@[simp] theorem eval_iffBFormula (α : Nat → Bool) (a b : BFormula) :
    (iffBFormula a b).eval α = (a.eval α == b.eval α) := by
  simp only [iffBFormula, BFormula.eval]
  cases a.eval α <;> cases b.eval α <;> rfl

/-- Tseitin gate-consistency formula `⋀_{j} (x_{base+j} ↔ gate_j)` for a gate list `gs`. -/
def tseitinValid : Nat → List Gate → BFormula
  | _, [] => .const true
  | base, g :: gs => .and (iffBFormula (.var base) g.toBFormula) (tseitinValid (base + 1) gs)

/-- Existential Tseitin formula for `B_1` (`SAT`): `tseitinValid C.inLen C.gates ∧ x_{C.out}`. -/
def tseitinB1 (C : Circuit) : BFormula :=
  .and (tseitinValid C.inLen C.gates) (.var C.out)

/-- Universal Dual-Tseitin formula for `B_2` (`∃∀`-SAT):
`¬(tseitinValid C.inLen C.gates) ∨ x_{C.out}`. -/
def dualTseitinB2 (C : Circuit) : BFormula :=
  .or (.neg (tseitinValid C.inLen C.gates)) (.var C.out)

/-- **Uniqueness & Soundness of Tseitin Gate Consistency:**
For any acyclic gate list `gs` starting at `base` and any assignment `β` agreeing with `α` on wires
`< base`, `(tseitinValid base gs).eval β = true` if and only if `β` assigns every gate wire
`base + j` (`j < gs.length`) to its exact deterministic circuit value `(evalGateList base α gs).1 (base + j)`. -/
theorem eval_tseitinValid_iff (base : Nat) (gs : List Gate) (hwf : gatesWellFormed base gs)
    (α β : Nat → Bool) (hagree : ∀ i < base, β i = α i) :
    (tseitinValid base gs).eval β = true ↔
      ∀ i < base + gs.length, β i = (evalGateList base α gs).1 i := by
  induction gs generalizing base α with
  | nil =>
      simp only [tseitinValid, BFormula.eval, List.length_nil, Nat.add_zero, evalGateList, true_iff]
      exact hagree
  | cons g gs ih =>
      obtain ⟨hgwf, hgswf⟩ := hwf
      simp only [tseitinValid, BFormula.eval, eval_iffBFormula, Gate.eval_toBFormula,
        Bool.and_eq_true, beq_iff_eq, List.length_cons, evalGateList]
      have hg_eq : g.eval β = g.eval α := Gate.eval_congr hgwf hagree
      constructor
      · rintro ⟨hhead, htail⟩
        have hagree' : ∀ i < base + 1, β i = setWire α base (g.eval α) i := by
          intro i hi
          by_cases heq : i = base
          · subst heq; simp only [setWire, ↓reduceIte, hhead, hg_eq]
          · simp only [setWire, heq, ↓reduceIte]; exact hagree i (by omega)
        have hall := (ih (base + 1) hgswf (setWire α base (g.eval α)) hagree').mp htail
        intro i hi; exact hall i (by omega)
      · intro hall
        have hbase : β base = g.eval α := by
          have h1 := hall base (by omega)
          have hlow := (evalGateList_spec (base + 1) (setWire α base (g.eval α)) gs).1 base (by omega)
          rw [hlow] at h1
          simpa [setWire] using h1
        have hagree' : ∀ i < base + 1, β i = setWire α base (g.eval α) i := by
          intro i hi
          by_cases heq : i = base
          · subst heq; simp only [setWire, ↓reduceIte, hbase]
          · simp only [setWire, heq, ↓reduceIte]; exact hagree i (by omega)
        refine ⟨by rw [hbase, hg_eq], (ih (base + 1) hgswf (setWire α base (g.eval α)) hagree').mpr ?_⟩
        intro i hi; exact hall i (by omega)

/-- Helper: `wordGetBit i (u ++ v)` reads `u` for `i < u.length` and `v` shifted by `u.length`
otherwise. -/
theorem wordGetBit_append (u v : Word) (i : Nat) :
    wordGetBit i (u ++ v) = if i < u.length then wordGetBit i u else wordGetBit (i - u.length) v := by
  induction u generalizing i with
  | nil => simp [wordGetBit]
  | cons b us ih =>
      cases i with
      | zero => simp [wordGetBit]
      | succ k =>
          simp only [List.cons_append, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]
          change wordGetBit k (us ++ v) = if k < us.length then wordGetBit k us else wordGetBit (k - us.length) v
          exact ih k

/-- **Existential Tseitin Equivalence (`B_1` / `SAT`):**
For every well-formed circuit `C` and input word `y` of length `C.inLen`, `C.eval (wordGetBit · y) = true`
iff there exists a gate-wire witness `z` of length `C.gates.length` satisfying `tseitinB1 C` on `y ++ z`. -/
theorem eval_tseitinB1_iff (C : Circuit) (hwf : C.WellFormed) (y : Word) (hy : y.length = C.inLen) :
    C.eval (fun i => wordGetBit i y) = true ↔
      ∃ z : Word, z.length = C.gates.length ∧
        (tseitinB1 C).eval (fun i => wordGetBit i (y ++ z)) = true := by
  obtain ⟨hgwf, hout⟩ := hwf
  constructor
  · intro hC
    let z := C.gateOutputs (fun i => wordGetBit i y)
    have hzlen : z.length = C.gates.length := evalGateList_length C.inLen _ C.gates
    have hagree : ∀ i < C.inLen, wordGetBit i (y ++ z) = wordGetBit i y := fun i hi => by
      rw [wordGetBit_append, hy]; simp [hi]
    have hall : ∀ i < C.inLen + C.gates.length,
        wordGetBit i (y ++ z) = (evalGateList C.inLen (fun j => wordGetBit j y) C.gates).1 i := by
      intro i hi
      obtain ⟨hlow, hhi⟩ := evalGateList_spec C.inLen (fun j => wordGetBit j y) C.gates
      by_cases hlt : i < C.inLen
      · rw [hlow i hlt, hagree i hlt]
      · have hge : C.inLen ≤ i := by omega
        have hsub : i = C.inLen + (i - C.inLen) := by omega
        simp only [wordGetBit_append, hy, show ¬ (i < C.inLen) by omega, ↓reduceIte]
        conv_rhs => rw [hsub]
        rw [hhi (i - C.inLen) (by omega)]
        rfl
    refine ⟨z, hzlen, ?_⟩
    simp only [tseitinB1, BFormula.eval, Bool.and_eq_true]
    exact ⟨(eval_tseitinValid_iff C.inLen C.gates hgwf _ _ hagree).mpr hall, by rw [hall C.out hout]; exact hC⟩
  · rintro ⟨z, _, hsat⟩
    simp only [tseitinB1, BFormula.eval, Bool.and_eq_true] at hsat
    have hagree : ∀ i < C.inLen, wordGetBit i (y ++ z) = wordGetBit i y := fun i hi => by
      rw [wordGetBit_append, hy]; simp [hi]
    have hall := (eval_tseitinValid_iff C.inLen C.gates hgwf _ _ hagree).mp hsat.1
    rw [Circuit.eval, ← hall C.out hout]
    exact hsat.2

/-- **Universal Dual-Tseitin Equivalence (`B_2` / `∃∀`-SAT):**
For every well-formed circuit `C` and input word `y` of length `C.inLen`, `C.eval (wordGetBit · y) = true`
iff EVERY gate-wire assignment `z` of length `C.gates.length` satisfies `dualTseitinB2 C` on `y ++ z`. -/
theorem eval_dualTseitinB2_iff (C : Circuit) (hwf : C.WellFormed) (y : Word) (hy : y.length = C.inLen) :
    C.eval (fun i => wordGetBit i y) = true ↔
      ∀ z : Word, z.length = C.gates.length →
        (dualTseitinB2 C).eval (fun i => wordGetBit i (y ++ z)) = true := by
  obtain ⟨hgwf, hout⟩ := hwf
  constructor
  · intro hC z _
    have hagree : ∀ i < C.inLen, wordGetBit i (y ++ z) = wordGetBit i y := fun i hi => by
      rw [wordGetBit_append, hy]; simp [hi]
    simp only [dualTseitinB2, BFormula.eval, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hv : (tseitinValid C.inLen C.gates).eval (fun i => wordGetBit i (y ++ z)) = true
    · have hall := (eval_tseitinValid_iff C.inLen C.gates hgwf _ _ hagree).mp hv
      exact Or.inr (by rw [hall C.out hout]; exact hC)
    · exact Or.inl (Bool.eq_false_iff.mpr hv)
  · intro hall_z
    let z := C.gateOutputs (fun i => wordGetBit i y)
    have hzlen : z.length = C.gates.length := evalGateList_length C.inLen _ C.gates
    have hagree : ∀ i < C.inLen, wordGetBit i (y ++ z) = wordGetBit i y := fun i hi => by
      rw [wordGetBit_append, hy]; simp [hi]
    have hall : ∀ i < C.inLen + C.gates.length,
        wordGetBit i (y ++ z) = (evalGateList C.inLen (fun j => wordGetBit j y) C.gates).1 i := by
      intro i hi
      obtain ⟨hlow, hhi⟩ := evalGateList_spec C.inLen (fun j => wordGetBit j y) C.gates
      by_cases hlt : i < C.inLen
      · rw [hlow i hlt, hagree i hlt]
      · have hsub : i = C.inLen + (i - C.inLen) := by omega
        simp only [wordGetBit_append, hy, show ¬ (i < C.inLen) by omega, ↓reduceIte]
        conv_rhs => rw [hsub]
        rw [hhi (i - C.inLen) (by omega)]
        rfl
    have hval := (eval_tseitinValid_iff C.inLen C.gates hgwf _ _ hagree).mpr hall
    have hinst := hall_z z hzlen
    simp only [dualTseitinB2, BFormula.eval, hval, Bool.not_true, Bool.false_or] at hinst
    rw [Circuit.eval, ← hall C.out hout]
    exact hinst

/-- Self-delimiting binary encoding of a single `Gate`:
- `const false` → `pairWord [false, false] []`,
- `const true` → `pairWord [false, true] []`,
- `neg a` → `pairWord [true, false] (List.replicate a true)`,
- `and a b` → `pairWord [true, true, false] (pairWord (List.replicate a true) (List.replicate b true))`,
- `or a b` → `pairWord [true, true, true] (pairWord (List.replicate a true) (List.replicate b true))`. -/
def encodeGate : Gate → Word
  | .const false => pairWord [false, false] []
  | .const true => pairWord [false, true] []
  | .neg a => pairWord [true, false] (List.replicate a true)
  | .and a b => pairWord [true, true, false] (pairWord (List.replicate a true) (List.replicate b true))
  | .or a b => pairWord [true, true, true] (pairWord (List.replicate a true) (List.replicate b true))

/-- Encodes a `List Gate` as a `pairWord`-linked list. -/
def encodeGateList : List Gate → Word
  | [] => []
  | g :: gs => pairWord (encodeGate g) (encodeGateList gs)

/-- Self-delimiting encoding of a `Circuit`:
`pairWord (List.replicate C.inLen true) (pairWord (List.replicate C.out true) (encodeGateList C.gates))`. -/
def encodeCircuit (C : Circuit) : Word :=
  pairWord (List.replicate C.inLen true) (pairWord (List.replicate C.out true) (encodeGateList C.gates))

/-- RPN fragment encoding `var(base) ↔ gate` directly from unary wire `baseW` and encoded gate `gW`. -/
def gateIffRPNWord (baseW gW : Word) : Word :=
  let vRPN := pairWord (true :: false :: baseW) []
  let tag := fstWord gW
  let body := sndWord gW
  let gRPN :=
    if tag == [false, false] then pairWord [false, false] []
    else if tag == [false, true] then pairWord [false, true] []
    else if tag == [true, false] then
      pairWord (true :: false :: body) [] ++ pairWord [true, true, false] []
    else if tag == [true, true, false] then
      pairWord (true :: false :: fstWord body) [] ++
        pairWord (true :: false :: sndWord body) [] ++ pairWord [true, true, true, false] []
    else
      pairWord (true :: false :: fstWord body) [] ++
        pairWord (true :: false :: sndWord body) [] ++ pairWord [true, true, true, true] []
  (vRPN ++ pairWord [true, true, false] [] ++ gRPN ++ pairWord [true, true, true, true] []) ++
    (gRPN ++ pairWord [true, true, false] [] ++ vRPN ++ pairWord [true, true, true, true] []) ++
    pairWord [true, true, true, false] []

/-- `gateIffRPNWord (List.replicate base true) (encodeGate g) = encodeRPN (iffBFormula (.var base) g.toBFormula)`. -/
theorem gateIffRPNWord_encodeGate (base : Nat) (g : Gate) :
    gateIffRPNWord (List.replicate base true) (encodeGate g) =
      encodeRPN (iffBFormula (.var base) g.toBFormula) := by
  cases g with
  | const b => cases b <;> rfl
  | neg a => rfl
  | and a b => simp [gateIffRPNWord, encodeGate, iffBFormula, Gate.toBFormula, encodeRPN]
  | or a b => simp [gateIffRPNWord, encodeGate, iffBFormula, Gate.toBFormula, encodeRPN]

/-- `gateIffRPNWord` is `PolyTimeFn` in `pairWord baseW gW`. -/
theorem polyTimeFn_gateIffRPNWord :
    PolyTimeFn (fun u => gateIffRPNWord (fstWord u) (sndWord u)) := by
  have ubase := polyTimeFn_fst
  have ug := polyTimeFn_snd
  have uv := polyTimeFn_pair (polyTimeFn_cons true (polyTimeFn_cons false ubase)) (polyTimeFn_const [])
  have utag := polyTimeFn_comp polyTimeFn_fst ug
  have ubody := polyTimeFn_comp polyTimeFn_snd ug
  have uvarA := polyTimeFn_pair
    (polyTimeFn_cons true (polyTimeFn_cons false (polyTimeFn_comp polyTimeFn_fst ubody))) (polyTimeFn_const [])
  have uvarB := polyTimeFn_pair
    (polyTimeFn_cons true (polyTimeFn_cons false (polyTimeFn_comp polyTimeFn_snd ubody))) (polyTimeFn_const [])
  have uvarBody := polyTimeFn_pair (polyTimeFn_cons true (polyTimeFn_cons false ubody)) (polyTimeFn_const [])
  have ugRPN :=
    polyTimeFn_ite (polyTimeFn_eqWord utag (polyTimeFn_const [false, false]))
      (polyTimeFn_const (pairWord [false, false] []))
      (polyTimeFn_ite (polyTimeFn_eqWord utag (polyTimeFn_const [false, true]))
        (polyTimeFn_const (pairWord [false, true] []))
        (polyTimeFn_ite (polyTimeFn_eqWord utag (polyTimeFn_const [true, false]))
          (polyTimeFn_append uvarBody (polyTimeFn_const (pairWord [true, true, false] [])))
          (polyTimeFn_ite (polyTimeFn_eqWord utag (polyTimeFn_const [true, true, false]))
            (polyTimeFn_append (polyTimeFn_append uvarA uvarB)
              (polyTimeFn_const (pairWord [true, true, true, false] [])))
            (polyTimeFn_append (polyTimeFn_append uvarA uvarB)
              (polyTimeFn_const (pairWord [true, true, true, true] []))))))
  have hneg := polyTimeFn_const (pairWord [true, true, false] [])
  have hor := polyTimeFn_const (pairWord [true, true, true, true] [])
  have hand := polyTimeFn_const (pairWord [true, true, true, false] [])
  have hlhs := polyTimeFn_append (polyTimeFn_append (polyTimeFn_append uv hneg) ugRPN) hor
  have hrhs := polyTimeFn_append (polyTimeFn_append (polyTimeFn_append ugRPN hneg) uv) hor
  refine polyTimeFn_of_eq (polyTimeFn_append (polyTimeFn_append hlhs hrhs) hand) fun u => ?_
  simp only [gateIffRPNWord, wordToBool_singleton]

/-- Computes the exact `encodeRPN (tseitinValid base gs)` AND unary gate count `List.replicate gs.length true`
from `pairWord (List.replicate base true) (encodeGateList gs)` in polynomial time. -/
def emitTseitinValidWord (baseW gsW : Word) : Word :=
  -- Accumulate `pairWord rem (pairWord curBase (pairWord cnt (pairWord accAnds tailAnds)))`:
  -- To match right-associated `tseitinValid`, emit `clause_0 ++ clause_1 ++ ... ++ const true ++ AND^m`!
  let step : Word → Word := fun u =>
    let st := sndWord u
    let rem := fstWord st
    let s1 := sndWord st
    let curBase := fstWord s1
    let s2 := sndWord s1
    let cnt := fstWord s2
    let acc := sndWord s2
    if rem.isEmpty then st
    else
      let cl := gateIffRPNWord curBase (fstWord rem)
      pairWord (sndWord rem) (pairWord (true :: curBase) (pairWord (true :: cnt) (acc ++ cl)))
  let fin := iterFn step (pairWord baseW gsW) gsW.length
    (pairWord gsW (pairWord baseW (pairWord [] [])))
  let cnt := fstWord (sndWord (sndWord fin))
  let body := sndWord (sndWord (sndWord fin))
  -- Append `[const true]` followed by `cnt.length` copies of `AND`!
  let andStep : Word → Word := fun u => sndWord u ++ pairWord [true, true, true, false] []
  let full := iterFn andStep (pairWord baseW gsW) cnt.length (body ++ pairWord [false, true] [])
  pairWord cnt full

/-- Helper: `encodeRPN (tseitinValid base gs)` equals `(emitTseitinValidWord ...).snd` (and `cnt = 1^gs.length`). -/
theorem emitTseitinValidWord_encodeGateList (base : Nat) (gs : List Gate) :
    emitTseitinValidWord (List.replicate base true) (encodeGateList gs) =
      pairWord (List.replicate gs.length true) (encodeRPN (tseitinValid base gs)) := by
  let step : Word → Word := fun u =>
    let st := sndWord u
    let rem := fstWord st
    let s1 := sndWord st
    let curBase := fstWord s1
    let s2 := sndWord s1
    let cnt := fstWord s2
    let acc := sndWord s2
    if rem.isEmpty then st
    else
      let cl := gateIffRPNWord curBase (fstWord rem)
      pairWord (sndWord rem) (pairWord (true :: curBase) (pairWord (true :: cnt) (acc ++ cl)))
  let andStep : Word → Word := fun u => sndWord u ++ pairWord [true, true, true, false] []
  have handIter : ∀ (ctx : Word) (n : Nat) (w : Word),
      iterFn andStep ctx n w = w ++ (List.replicate n (pairWord [true, true, true, false] [])).flatten := by
    intro ctx n
    induction n with
    | zero => intro w; simp [iterFn]
    | succ k ih =>
        intro w
        simp only [iterFn, andStep, sndWord_pairWord]
        rw [ih, List.replicate_succ, List.flatten_cons, List.append_assoc]
  have htsFlat : ∀ (b : Nat) (ls : List Gate),
      encodeRPN (tseitinValid b ls) =
        (ls.zipIdx b).flatMap (fun p => encodeRPN (iffBFormula (.var p.2) p.1.toBFormula)) ++
          pairWord [false, true] [] ++
          (List.replicate ls.length (pairWord [true, true, true, false] [])).flatten := by
    intro b ls
    induction ls generalizing b with
    | nil => simp [tseitinValid, encodeRPN]
    | cons g rs ih =>
        simp only [tseitinValid, encodeRPN, List.zipIdx_cons, List.flatMap_cons, List.length_cons,
          List.replicate_succ', List.flatten_append, List.flatten_singleton]
        rw [ih (b + 1)]
        simp only [List.append_assoc]
  have hstep_run : ∀ (ctx : Word) (n b : Nat) (ls : List Gate) (cnt acc : Word),
      ls.length ≤ n →
      iterFn step ctx n (pairWord (encodeGateList ls) (pairWord (List.replicate b true) (pairWord cnt acc))) =
        pairWord [] (pairWord (List.replicate (b + ls.length) true)
          (pairWord (List.replicate ls.length true ++ cnt)
            (acc ++ (ls.zipIdx b).flatMap (fun p => encodeRPN (iffBFormula (.var p.2) p.1.toBFormula))))) := by
    intro ctx n
    induction n with
    | zero =>
        intro b ls cnt acc hle
        cases ls with
        | nil => simp [iterFn, encodeGateList]
        | cons _ _ => simp at hle
    | succ k ih =>
        intro b ls cnt acc hle
        cases ls with
        | nil =>
            simp only [iterFn, step, encodeGateList, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_nil, ↓reduceIte]
            exact ih b [] cnt acc (Nat.zero_le _)
        | cons g rs =>
            have hne : (pairWord (encodeGate g) (encodeGateList rs)).isEmpty = false := by
              cases h : pairWord (encodeGate g) (encodeGateList rs) with
              | nil => have hl := congrArg List.length h; simp at hl
              | cons _ _ => rfl
            simp only [iterFn, step, encodeGateList, fstWord_pairWord, sndWord_pairWord,
              hne, Bool.false_eq_true, ↓reduceIte, gateIffRPNWord_encodeGate]
            rw [show true :: List.replicate b true = List.replicate (b + 1) true from (List.replicate_succ).symm]
            rw [ih (b + 1) rs (true :: cnt) _ (by simp at hle; omega)]
            simp only [List.length_cons, List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
            have h1 : b + 1 + rs.length = b + (rs.length + 1) := by omega
            have h2 : List.replicate rs.length true ++ (true :: cnt) =
                List.replicate (rs.length + 1) true ++ cnt := by
              rw [List.replicate_succ', List.append_assoc, List.singleton_append]
            rw [h1, h2]
  have hlen : gs.length ≤ (encodeGateList gs).length := by
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g rs ih => simp only [encodeGateList, pairWord_length, List.length_cons]; omega
  unfold emitTseitinValidWord
  change pairWord _ (iterFn andStep _ _ _) = _
  rw [hstep_run _ (encodeGateList gs).length base gs [] [] hlen]
  simp only [fstWord_pairWord, sndWord_pairWord, List.append_nil, List.nil_append, List.length_replicate]
  rw [handIter, htsFlat base gs]

/-- `emitTseitinValidWord` is `PolyTimeFn` in `pairWord baseW gsW`. -/
theorem polyTimeFn_emitTseitinValidWord :
    PolyTimeFn (fun z => emitTseitinValidWord (fstWord z) (sndWord z)) := by
  have hcl_len : ∀ bW gW : Word, (gateIffRPNWord bW gW).length ≤ 16 * (bW.length + gW.length) + 120 := by
    intro bW gW
    have hf := fstWord_length_le (sndWord gW)
    have hs := sndWord_length_le (sndWord gW)
    have hsb := sndWord_length_le gW
    simp only [gateIffRPNWord, List.length_append, pairWord_length, List.length_cons, List.length_nil]
    split
    · simp only [pairWord_length, List.length_cons, List.length_nil]; omega
    · split
      · simp only [pairWord_length, List.length_cons, List.length_nil]; omega
      · split
        · simp only [List.length_append, pairWord_length, List.length_cons, List.length_nil]; omega
        · split
          · simp only [List.length_append, pairWord_length, List.length_cons, List.length_nil]; omega
          · simp only [List.length_append, pairWord_length, List.length_cons, List.length_nil]; omega
  let M1 : PolyBound := ((PolyBound.const 200).mul (PolyBound.lin.mul PolyBound.lin)).add (PolyBound.const 400)
  have hM1 : ∀ z : Word, 200 * (z.length + 1) * (z.length + 1) + 400 ≤ M1.eval z.length := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 200).mul (PolyBound.lin.mul PolyBound.lin))
      (PolyBound.const 400) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 200) (PolyBound.lin.mul PolyBound.lin) z.length
    have h3 := PolyBound.eval_mul PolyBound.lin PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2 h3
    rw [h3] at h2; dsimp only [M1]
    have hmul : 200 * ((z.length + 1) * (z.length + 1)) = 200 * (z.length + 1) * (z.length + 1) := by ring
    omega
  let rawStep : Word → Word := fun u =>
    let st := sndWord u
    let rem := fstWord st
    let s1 := sndWord st
    let curBase := fstWord s1
    let s2 := sndWord s1
    let cnt := fstWord s2
    let acc := sndWord s2
    if rem.isEmpty then st
    else
      let cl := gateIffRPNWord curBase (fstWord rem)
      pairWord (sndWord rem) (pairWord (true :: curBase) (pairWord (true :: cnt) (acc ++ cl)))
  have hraw : PolyTimeFn rawStep := by
    have ust := polyTimeFn_snd
    have urem := polyTimeFn_comp polyTimeFn_fst ust
    have us1 := polyTimeFn_comp polyTimeFn_snd ust
    have ubase := polyTimeFn_comp polyTimeFn_fst us1
    have us2 := polyTimeFn_comp polyTimeFn_snd us1
    have ucnt := polyTimeFn_comp polyTimeFn_fst us2
    have uacc := polyTimeFn_comp polyTimeFn_snd us2
    have ucl := polyTimeFn_comp polyTimeFn_gateIffRPNWord
      (polyTimeFn_pair ubase (polyTimeFn_comp polyTimeFn_fst urem))
    exact polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_isNil urem) ust
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd urem)
          (polyTimeFn_pair (polyTimeFn_cons true ubase)
            (polyTimeFn_pair (polyTimeFn_cons true ucnt) (polyTimeFn_append uacc ucl))))) fun u => by
      simp only [rawStep, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
  let stepC : Word → Word := fun u =>
    let out := rawStep u
    if decide (out.length ≤ M1.eval (fstWord u).length) then out else []
  have hstepC : PolyTimeFn stepC :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hraw (polyTimeFn_comp (polyTimeFn_polyUnary M1) polyTimeFn_fst))
        hraw (polyTimeFn_const [])) fun u => by simp [stepC]
  let init : Word → Word := fun z => pairWord (sndWord z) (pairWord (fstWord z) (pairWord [] []))
  have hinit : PolyTimeFn init :=
    polyTimeFn_pair polyTimeFn_snd
      (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_const [])))
  have hloop1 : PolyTimeFn (fun z => iterFn stepC z (sndWord z).length (init z)) := by
    refine polyTimeFn_iter_bounded M1 polyTimeFn_snd hinit hstepC ?_ ?_
    · intro z
      have hfz := fstWord_length_le z; have hsz := sndWord_length_le z; have hm := hM1 z
      have hsq : z.length ≤ (z.length + 1) * (z.length + 1) := by
        have := Nat.mul_le_mul_left (z.length + 1) (show 1 ≤ z.length + 1 by omega); omega
      have h200 : 200 * (z.length + 1) * (z.length + 1) = 200 * ((z.length + 1) * (z.length + 1)) := by ring
      dsimp only [init]; rw [pairWord_length, pairWord_length, pairWord_length]
      simp only [List.length_nil]; omega
    · intro z _ _; simp only [stepC, fstWord_pairWord]; split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  have hsim1 : ∀ z : Word,
      iterFn stepC z (sndWord z).length (init z) =
        iterFn rawStep (pairWord (fstWord z) (sndWord z)) (sndWord z).length (init z) ∧
      (fstWord (sndWord (sndWord (iterFn rawStep (pairWord (fstWord z) (sndWord z))
        (sndWord z).length (init z))))).length ≤ z.length ∧
      (sndWord (sndWord (sndWord (iterFn rawStep (pairWord (fstWord z) (sndWord z))
        (sndWord z).length (init z))))).length ≤ 160 * (z.length + 1) * (z.length + 1) := by
    intro z
    have hf := fstWord_length_le z; have hs := sndWord_length_le z
    have hsq : z.length ≤ (z.length + 1) * (z.length + 1) := by
      have := Nat.mul_le_mul_left (z.length + 1) (show 1 ≤ z.length + 1 by omega); omega
    have haux : ∀ (n : Nat) (rem curBase cnt acc : Word),
        rem.length + cnt.length ≤ (sndWord z).length →
        curBase.length ≤ (fstWord z).length + cnt.length →
        acc.length ≤ cnt.length * (160 * (z.length + 1)) →
        iterFn stepC z n (pairWord rem (pairWord curBase (pairWord cnt acc))) =
          iterFn rawStep (pairWord (fstWord z) (sndWord z)) n
            (pairWord rem (pairWord curBase (pairWord cnt acc))) ∧
        (fstWord (sndWord (sndWord (iterFn rawStep (pairWord (fstWord z) (sndWord z)) n
            (pairWord rem (pairWord curBase (pairWord cnt acc))))))).length ≤ z.length ∧
        (sndWord (sndWord (sndWord (iterFn rawStep (pairWord (fstWord z) (sndWord z)) n
            (pairWord rem (pairWord curBase (pairWord cnt acc))))))).length ≤
          160 * (z.length + 1) * (z.length + 1) := by
      intro n
      induction n with
      | zero =>
          intro rem curBase cnt acc hrc _ hacc
          simp only [iterFn, fstWord_pairWord, sndWord_pairWord]
          refine ⟨trivial, by omega, ?_⟩
          have h1 : cnt.length ≤ z.length + 1 := by omega
          have h2 := Nat.mul_le_mul_right (160 * (z.length + 1)) h1
          have h3 : (z.length + 1) * (160 * (z.length + 1)) = 160 * (z.length + 1) * (z.length + 1) := by ring
          omega
      | succ k ih =>
          intro rem curBase cnt acc hrc hcb hacc
          have hm := hM1 z
          have h200 : 200 * (z.length + 1) * (z.length + 1) = 200 * ((z.length + 1) * (z.length + 1)) := by ring
          have h160 : 160 * (z.length + 1) * (z.length + 1) = 160 * ((z.length + 1) * (z.length + 1)) := by ring
          simp only [iterFn]
          by_cases he : rem.isEmpty = true
          · have hr : rawStep (pairWord z (pairWord rem (pairWord curBase (pairWord cnt acc)))) =
                pairWord rem (pairWord curBase (pairWord cnt acc)) := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, he, ↓reduceIte]
            have hr' : rawStep (pairWord (pairWord (fstWord z) (sndWord z))
                (pairWord rem (pairWord curBase (pairWord cnt acc)))) =
                pairWord rem (pairWord curBase (pairWord cnt acc)) := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, he, ↓reduceIte]
            have hle : (pairWord rem (pairWord curBase (pairWord cnt acc))).length ≤ M1.eval z.length := by
              rw [pairWord_length, pairWord_length, pairWord_length]
              have h1 : cnt.length ≤ z.length + 1 := by omega
              have h2 := Nat.mul_le_mul_right (160 * (z.length + 1)) h1
              have h3 : (z.length + 1) * (160 * (z.length + 1)) = 160 * (z.length + 1) * (z.length + 1) := by ring
              omega
            have hsc : stepC (pairWord z (pairWord rem (pairWord curBase (pairWord cnt acc)))) =
                pairWord rem (pairWord curBase (pairWord cnt acc)) := by
              simp only [stepC, hr, fstWord_pairWord, hle, decide_true, ↓reduceIte]
            rw [hsc, hr']; exact ih rem curBase cnt acc hrc hcb hacc
          · have hef : rem.isEmpty = false := Bool.eq_false_iff.mpr he
            have hne : rem ≠ [] := fun h => by rw [h] at hef; cases hef
            have hlt := sndWord_length_lt hne
            have hfg := fstWord_length_le rem
            have hcl := hcl_len curBase (fstWord rem)
            have hcl2 : (gateIffRPNWord curBase (fstWord rem)).length ≤ 160 * (z.length + 1) := by omega
            have hacc' : (acc ++ gateIffRPNWord curBase (fstWord rem)).length ≤
                (true :: cnt).length * (160 * (z.length + 1)) := by
              rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            let nxt := pairWord (sndWord rem) (pairWord (true :: curBase)
              (pairWord (true :: cnt) (acc ++ gateIffRPNWord curBase (fstWord rem))))
            have hr : rawStep (pairWord z (pairWord rem (pairWord curBase (pairWord cnt acc)))) = nxt := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, hef, Bool.false_eq_true, ↓reduceIte, nxt]
            have hr' : rawStep (pairWord (pairWord (fstWord z) (sndWord z))
                (pairWord rem (pairWord curBase (pairWord cnt acc)))) = nxt := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, hef, Bool.false_eq_true, ↓reduceIte, nxt]
            have hle : nxt.length ≤ M1.eval z.length := by
              dsimp only [nxt]; rw [pairWord_length, pairWord_length, pairWord_length]
              simp only [List.length_cons] at hacc' ⊢
              have h1 : cnt.length + 1 ≤ z.length + 1 := by omega
              have h2 := Nat.mul_le_mul_right (160 * (z.length + 1)) h1
              have h3 : (z.length + 1) * (160 * (z.length + 1)) = 160 * (z.length + 1) * (z.length + 1) := by ring
              omega
            have hsc : stepC (pairWord z (pairWord rem (pairWord curBase (pairWord cnt acc)))) = nxt := by
              simp only [stepC, hr, fstWord_pairWord, hle, decide_true, ↓reduceIte]
            rw [hsc, hr']
            exact ih (sndWord rem) (true :: curBase) (true :: cnt)
              (acc ++ gateIffRPNWord curBase (fstWord rem))
              (by simp; omega) (by simp; omega) hacc'
    exact haux (sndWord z).length (sndWord z) (fstWord z) [] [] (by simp) (by simp) (by simp)
  -- Second loop: append `cnt.length` copies of `AND` token (each 10 bits)!
  let M2 : PolyBound := ((PolyBound.const 200).mul (PolyBound.lin.mul PolyBound.lin)).add (PolyBound.const 400)
  have hM2 : ∀ z : Word, 200 * (z.length + 1) * (z.length + 1) + 400 ≤ M2.eval z.length := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 200).mul (PolyBound.lin.mul PolyBound.lin))
      (PolyBound.const 400) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 200) (PolyBound.lin.mul PolyBound.lin) z.length
    have h3 := PolyBound.eval_mul PolyBound.lin PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2 h3
    rw [h3] at h2; dsimp only [M2]
    have hmul : 200 * ((z.length + 1) * (z.length + 1)) = 200 * (z.length + 1) * (z.length + 1) := by ring
    omega
  let andStepC : Word → Word := fun u =>
    let out := sndWord u ++ pairWord [true, true, true, false] []
    if decide (out.length ≤ M2.eval (fstWord u).length) then out else []
  have handStepC : PolyTimeFn andStepC := by
    have hout := polyTimeFn_append polyTimeFn_snd (polyTimeFn_const (pairWord [true, true, true, false] []))
    exact polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hout (polyTimeFn_comp (polyTimeFn_polyUnary M2) polyTimeFn_fst))
        hout (polyTimeFn_const [])) fun u => by simp [andStepC]
  have hcntPT := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop1))
  have hbodyPT := polyTimeFn_append
    (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop1)))
    (polyTimeFn_const (pairWord [false, true] []))
  have hloop2 : PolyTimeFn (fun z =>
      iterFn andStepC z (fstWord (sndWord (sndWord (iterFn stepC z (sndWord z).length (init z))))).length
        (sndWord (sndWord (sndWord (iterFn stepC z (sndWord z).length (init z)))) ++
          pairWord [false, true] [])) := by
    refine polyTimeFn_iter_bounded M2 hcntPT hbodyPT handStepC ?_ ?_
    · intro z
      obtain ⟨heq, _, hbl⟩ := hsim1 z
      rw [heq, List.length_append]
      have hm := hM2 z
      have h200 : 200 * (z.length + 1) * (z.length + 1) = 200 * ((z.length + 1) * (z.length + 1)) := by ring
      have h160 : 160 * (z.length + 1) * (z.length + 1) = 160 * ((z.length + 1) * (z.length + 1)) := by ring
      simp only [pairWord_length, List.length_cons, List.length_nil]; omega
    · intro z _ _; simp only [andStepC, fstWord_pairWord]; split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  refine polyTimeFn_of_eq (polyTimeFn_pair hcntPT hloop2) fun z => ?_
  obtain ⟨heq, hcl, hbl⟩ := hsim1 z
  simp only [emitTseitinValidWord, init]
  rw [heq]
  congr 1
  have hsim2 : ∀ (n : Nat) (acc : Word),
      acc.length + 10 * n ≤ M2.eval z.length →
      iterFn andStepC z n acc =
        iterFn (fun u => sndWord u ++ pairWord [true, true, true, false] [])
          (pairWord (fstWord z) (sndWord z)) n acc := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro acc hle
        simp only [iterFn, sndWord_pairWord]
        have hlen10 : (pairWord [true, true, true, false] []).length = 10 := by
          simp [pairWord_length]
        have hok : (acc ++ pairWord [true, true, true, false] []).length ≤ M2.eval z.length := by
          rw [List.length_append, hlen10]; omega
        have hsc : andStepC (pairWord z acc) = acc ++ pairWord [true, true, true, false] [] := by
          simp only [andStepC, fstWord_pairWord, sndWord_pairWord, hok, decide_true, ↓reduceIte]
        rw [hsc]
        exact ih _ (by rw [List.length_append, hlen10]; omega)
  apply hsim2
  have hm := hM2 z
  have hsq : z.length ≤ (z.length + 1) * (z.length + 1) := by
    have := Nat.mul_le_mul_left (z.length + 1) (show 1 ≤ z.length + 1 by omega); omega
  have h200 : 200 * (z.length + 1) * (z.length + 1) = 200 * ((z.length + 1) * (z.length + 1)) := by ring
  have h160 : 160 * (z.length + 1) * (z.length + 1) = 160 * ((z.length + 1) * (z.length + 1)) := by ring
  rw [List.length_append]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega

/-- **Direct Cook-Style Completeness of `B_1` (`SAT`) for Polynomial-Time Uniform Circuit Families:**
Every language `L` decided by existential satisfiability of a `PolyTimeFn`-uniform well-formed
Boolean circuit family reduces via `≤_m^p` (`PolyManyOneRed`) to `bkLang 1` (`SAT`). -/
theorem b1_sat_complete_for_polyCircuits {L : Lang} {C : Word → Circuit}
    (hPT : PolyTimeFn (fun x => encodeCircuit (C x)))
    (hwf : ∀ x : Word, (C x).WellFormed)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ y : Word, y.length = (C x).inLen ∧ (C x).eval (fun i => wordGetBit i y) = true) :
    PolyManyOneRed L (bkLang 1) := by
  let f : Word → Word := fun x =>
    let enc := encodeCircuit (C x)
    let inW := fstWord enc
    let outW := fstWord (sndWord enc)
    let gsW := sndWord (sndWord enc)
    let ts := emitTseitinValidWord inW gsW
    let cntW := fstWord ts
    let validRPN := sndWord ts
    let φ := validRPN ++ pairWord (true :: false :: outW) [] ++ pairWord [true, true, true, false] []
    pairWord φ (pairWord (inW ++ cntW) [])
  have hf : PolyTimeFn f := by
    have hin := polyTimeFn_comp polyTimeFn_fst hPT
    have hout := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hPT)
    have hgs := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hPT)
    have hts := polyTimeFn_comp polyTimeFn_emitTseitinValidWord (polyTimeFn_pair hin hgs)
    have hcnt := polyTimeFn_comp polyTimeFn_fst hts
    have hval := polyTimeFn_comp polyTimeFn_snd hts
    have houtRPN := polyTimeFn_pair (polyTimeFn_cons true (polyTimeFn_cons false hout)) (polyTimeFn_const [])
    have hφ := polyTimeFn_append (polyTimeFn_append hval houtRPN)
      (polyTimeFn_const (pairWord [true, true, true, false] []))
    exact polyTimeFn_of_eq (polyTimeFn_pair hφ (polyTimeFn_pair (polyTimeFn_append hin hcnt) (polyTimeFn_const [])))
      fun x => by simp only [f, fstWord_pairWord, sndWord_pairWord]
  refine ⟨f, hf, fun x => ?_⟩
  have hfx : f x = pairWord (encodeRPN (tseitinB1 (C x)))
      (pairWord (List.replicate ((C x).inLen + (C x).gates.length) true) []) := by
    dsimp only [f]
    rw [encodeCircuit, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      emitTseitinValidWord_encodeGateList, fstWord_pairWord, sndWord_pairWord, ← List.replicate_add]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [hspec x, hfx]
  have hbk : bkLang 1 (pairWord (encodeRPN (tseitinB1 (C x)))
      (pairWord (List.replicate ((C x).inLen + (C x).gates.length) true) [])) = true ↔
      evalAlternatingB 1 true (encodeRPN (tseitinB1 (C x)))
        (pairWord (List.replicate ((C x).inLen + (C x).gates.length) true) []) [] := by
    simp [bkLang]
  rw [hbk]
  simp only [evalAlternatingB, fstWord_pairWord, List.nil_append, List.length_replicate,
    rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
  constructor
  · rintro ⟨y, hy, hC⟩
    obtain ⟨z, hz, hsat⟩ := (eval_tseitinB1_iff (C x) (hwf x) y hy).mp hC
    exact ⟨y ++ z, by simp [hy, hz], hsat⟩
  · rintro ⟨yz, hlen, hsat⟩
    let y := yz.take (C x).inLen
    let z := yz.drop (C x).inLen
    have hy : y.length = (C x).inLen := by simp [y, hlen]
    have hz : z.length = (C x).gates.length := by simp [z, hlen]
    have hyz : y ++ z = yz := List.take_append_drop _ _
    refine ⟨y, hy, (eval_tseitinB1_iff (C x) (hwf x) y hy).mpr ⟨z, hz, hyz.symm ▸ hsat⟩⟩

/-- **Direct Cook-Style Completeness of `B_2` for Polynomial-Time Uniform `∃∀` Circuit Families:**
Every language `L` decided by `∃ y₁ (|y₁| = m₁(|x|)), ∀ y₂ (|y₂| = m₂(|x|)), (C x).eval (y₁ ++ y₂) = true`
for a `PolyTimeFn`-uniform well-formed circuit family `C` (with `m₁ + m₂ = (C x).inLen`) reduces via
`≤_m^p` (`PolyManyOneRed`) to `bkLang 2` (merging `∀ y₂ ∀ z` into one universal block via Dual Tseitin). -/
theorem b2_complete_for_polyCircuits {L : Lang} {C : Word → Circuit} {m₁ m₂ : PolyBound}
    (hPT : PolyTimeFn (fun x => encodeCircuit (C x)))
    (hwf : ∀ x : Word, (C x).WellFormed)
    (hin : ∀ x : Word, (C x).inLen = m₁.eval x.length + m₂.eval x.length)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ y₁ : Word, y₁.length = m₁.eval x.length ∧
        ∀ y₂ : Word, y₂.length = m₂.eval x.length →
          (C x).eval (fun i => wordGetBit i (y₁ ++ y₂)) = true) :
    PolyManyOneRed L (bkLang 2) := by
  let f : Word → Word := fun x =>
    let enc := encodeCircuit (C x)
    let inW := fstWord enc
    let outW := fstWord (sndWord enc)
    let gsW := sndWord (sndWord enc)
    let ts := emitTseitinValidWord inW gsW
    let cntW := fstWord ts
    let validRPN := sndWord ts
    let φ := (validRPN ++ pairWord [true, true, false] []) ++
      pairWord (true :: false :: outW) [] ++ pairWord [true, true, true, true] []
    let b1 := List.replicate (m₁.eval x.length) true
    let b2 := List.replicate (m₂.eval x.length) true ++ cntW
    pairWord φ (pairWord b1 (pairWord b2 []))
  have hf : PolyTimeFn f := by
    have hinW := polyTimeFn_comp polyTimeFn_fst hPT
    have hout := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hPT)
    have hgs := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hPT)
    have hts := polyTimeFn_comp polyTimeFn_emitTseitinValidWord (polyTimeFn_pair hinW hgs)
    have hcnt := polyTimeFn_comp polyTimeFn_fst hts
    have hval := polyTimeFn_comp polyTimeFn_snd hts
    have houtRPN := polyTimeFn_pair (polyTimeFn_cons true (polyTimeFn_cons false hout)) (polyTimeFn_const [])
    have hφ := polyTimeFn_append
      (polyTimeFn_append (polyTimeFn_append hval (polyTimeFn_const (pairWord [true, true, false] []))) houtRPN)
      (polyTimeFn_const (pairWord [true, true, true, true] []))
    have hb1 := polyTimeFn_polyUnary m₁
    have hb2 := polyTimeFn_append (polyTimeFn_polyUnary m₂) hcnt
    exact polyTimeFn_of_eq (polyTimeFn_pair hφ (polyTimeFn_pair hb1 (polyTimeFn_pair hb2 (polyTimeFn_const []))))
      fun x => by simp only [f, fstWord_pairWord, sndWord_pairWord]
  refine ⟨f, hf, fun x => ?_⟩
  have hfx : f x = pairWord (encodeRPN (dualTseitinB2 (C x)))
      (pairWord (List.replicate (m₁.eval x.length) true)
        (pairWord (List.replicate (m₂.eval x.length + (C x).gates.length) true) [])) := by
    dsimp only [f]
    rw [encodeCircuit, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      emitTseitinValidWord_encodeGateList, fstWord_pairWord, sndWord_pairWord, ← List.replicate_add]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [hspec x, hfx]
  have hbk : bkLang 2 (pairWord (encodeRPN (dualTseitinB2 (C x)))
      (pairWord (List.replicate (m₁.eval x.length) true)
        (pairWord (List.replicate (m₂.eval x.length + (C x).gates.length) true) []))) = true ↔
      evalAlternatingB 2 true (encodeRPN (dualTseitinB2 (C x)))
        (pairWord (List.replicate (m₁.eval x.length) true)
          (pairWord (List.replicate (m₂.eval x.length + (C x).gates.length) true) [])) [] := by
    simp [bkLang]
  rw [hbk]
  simp only [evalAlternatingB, fstWord_pairWord, sndWord_pairWord, List.nil_append,
    List.length_replicate, rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
  constructor
  · rintro ⟨y₁, hy₁, hall⟩
    refine ⟨y₁, hy₁, fun y₂z hlen => ?_⟩
    let y₂ := y₂z.take (m₂.eval x.length)
    let z := y₂z.drop (m₂.eval x.length)
    have hy₂ : y₂.length = m₂.eval x.length := by simp [y₂, hlen]
    have hz : z.length = (C x).gates.length := by simp [z, hlen]
    have hy₂z : y₂ ++ z = y₂z := List.take_append_drop _ _
    have h12 : (y₁ ++ y₂).length = (C x).inLen := by rw [List.length_append, hy₁, hy₂, hin x]
    have hdt := (eval_dualTseitinB2_iff (C x) (hwf x) (y₁ ++ y₂) h12).mp (hall y₂ hy₂) z hz
    rwa [List.append_assoc, hy₂z] at hdt
  · rintro ⟨y₁, hy₁, hall⟩
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have h12 : (y₁ ++ y₂).length = (C x).inLen := by rw [List.length_append, hy₁, hy₂, hin x]
    refine (eval_dualTseitinB2_iff (C x) (hwf x) (y₁ ++ y₂) h12).mpr fun z hz => ?_
    have h := hall (y₂ ++ z) (by simp [hy₂, hz])
    rwa [← List.append_assoc] at h

/-! ## Section 4: Flagship Theorem 5 — Oracle-Complement Sharpness, Concrete `Δ_2^P`, and `decide` Witnesses -/

/-- Stockmeyer's `SAT` language (`B_1 = bkLang 1`), lying in `Σ_1^P = NP`. -/
noncomputable abbrev satLang : Lang := bkLang 1

/-- `satLang` lies in `NP` (`Σ_1^P`). -/
theorem satLang_inNP : InNP satLang := (inSigmaP_one_iff satLang).mp (bkLang_inSigmaP 1)

/-- Concrete `Δ_2^P` difference-of-`NP` language `SAT ∧ UNSAT` (`D^P`):
on `pairWord z₁ z₂`, accepts iff `z₁ ∈ SAT` and `z₂ ∉ SAT`. Combines an existential witness for `z₁`
with a universal refutation for `z₂`. -/
noncomputable def satAndUnsatLang : Lang := fun z => satLang (fstWord z) && !(satLang (sndWord z))

/-- `satAndUnsatLang` is decided by an explicit 2-query `P^{SAT}` oracle transducer, hence lies in `Δ_2^P`. -/
theorem satAndUnsatLang_inDeltaP2 : InDeltaP 2 satAndUnsatLang := by
  refine ⟨satLang, bkLang_inSigmaP 1,
    .andB (.query (.fst .id)) (.notB (.query (.snd .id))),
    ((PolyBound.const 6).mul PolyBound.lin).add (PolyBound.const 12),
    fun z => ?_, fun z => ?_⟩
  · have hf := fstWord_length_le z; have hs := sndWord_length_le z
    have h1 := PolyBound.le_add ((PolyBound.const 6).mul PolyBound.lin) (PolyBound.const 12) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 6) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2
    simp only [runProg]; omega
  · simp [runProg, satAndUnsatLang]

/-- Concrete 1-query `P^{NP}` language `SAT ⊕ UNSAT` (`disjointUnionLang satLang (compLang satLang)`):
decided by a single query to `satLang`, yet embeds both `SAT` (`∃`, on `false :: z`) and `UNSAT`
(`∀`, on `true :: z`). -/
noncomputable def satOrUnsatTaggedLang : Lang := disjointUnionLang satLang (compLang satLang)

/-- `satOrUnsatTaggedLang` is decided by an explicit 1-query `P^{SAT}` oracle transducer (hence in `Δ_2^P`). -/
theorem satOrUnsatTaggedLang_inDeltaP2_oneQuery :
    InDeltaP 2 satOrUnsatTaggedLang ∧
    ∃ (p : OracleProg) (T : PolyBound),
      PolyTimeProg satLang p T ∧
      (∀ z : Word, (runProg satLang p z).queries.length ≤ 1) ∧
      (∀ z : Word, wordToBool (runProg satLang p z).val = satOrUnsatTaggedLang z) := by
  let p : OracleProg :=
    .ite (.isNil .id) (.const [false])
      (.ite (.head .id) (.notB (.query (.tail .id))) (.query (.tail .id)))
  let T : PolyBound := ((PolyBound.const 4).mul PolyBound.lin).add (PolyBound.const 10)
  have hT : PolyTimeProg satLang p T := by
    intro z
    have h1 := PolyBound.le_add ((PolyBound.const 4).mul PolyBound.lin) (PolyBound.const 10) z.length
    have h2 := PolyBound.eval_mul (PolyBound.const 4) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2
    cases z with
    | nil =>
        simp only [List.length_nil] at h1 h2
        simp only [p, runProg, List.isEmpty_nil, wordToBool_singleton, ↓reduceIte,
          List.length_nil, List.length_cons]
        dsimp only [T]; omega
    | cons b bs =>
        simp only [List.length_cons] at h1 h2
        cases b <;>
          (simp only [p, runProg, List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true,
            ↓reduceIte, List.headD_cons, List.tail_cons, List.length_cons]; dsimp only [T]; omega)
  have hq : ∀ z : Word, (runProg satLang p z).queries.length ≤ 1 := by
    intro z
    cases z with
    | nil => simp [p, runProg]
    | cons b bs => cases b <;> simp [p, runProg]
  have hv : ∀ z : Word, wordToBool (runProg satLang p z).val = satOrUnsatTaggedLang z := by
    intro z
    cases z with
    | nil => simp [p, runProg, satOrUnsatTaggedLang, disjointUnionLang]
    | cons b bs => cases b <;> simp [p, runProg, satOrUnsatTaggedLang, disjointUnionLang, compLang]
  exact ⟨⟨satLang, bkLang_inSigmaP 1, p, T, hT, hv⟩, p, T, hT, hq, hv⟩

/-- **Oracle-Complement Sharpness Theorem:**
1. Unconditionally for every `k : Nat`, `P^{Σ_k^P} = P^{Π_k^P}` and `NP^{Σ_k^P} = NP^{Π_k^P}`,
   because an oracle machine can freely negate oracle answers (`satAndUnsatLang` and
   `satOrUnsatTaggedLang` combine `∃` and `∀` queries unconditionally inside `Δ_2^P`).
2. By contrast, for every `k ≥ 1`, equating the level itself (`Σ_k^P = Π_k^P`) collapses the
   ENTIRE polynomial-time hierarchy above `k` (`PH = Σ_k^P`). -/
theorem oracle_complement_sharpness :
    (∀ k L, InDeltaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InPOracle A L) ∧
    (∀ k L, InSigmaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InNPOracle A L) ∧
    InDeltaP 2 satAndUnsatLang ∧
    InDeltaP 2 satOrUnsatTaggedLang ∧
    (∀ k, 1 ≤ k → (∀ L, InSigmaP k L ↔ InPiP k L) → ∀ L, InPH L ↔ InSigmaP k L) :=
  ⟨inDeltaP_succ_iff_pOracle_pi, inSigmaP_succ_iff_npOracle_pi,
   satAndUnsatLang_inDeltaP2, satOrUnsatTaggedLang_inDeltaP2_oneQuery.1,
   fun _ hk h => (collapse_of_sigma_eq_pi hk h).2.2⟩

/-- Concrete 3-variable Boolean formula `φ₃ := (x₀ ∧ x₁) ∨ (x₀ ∧ ¬x₁) ∨ (x₀ ∧ x₂)` for our
kernel-checked `MIN-DNF` minimization witness. -/
def witnessFormula3Var : BFormula :=
  .or (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.neg (.var 1)))) (.and (.var 0) (.var 2))

/-- Equivalent redundant 3-cube DNF for `witnessFormula3Var` (size `9`). -/
def witnessBigDNF3Var : DNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, true), (2, true)]]

/-- Strictly smaller equivalent 1-cube DNF `x₀` for `witnessFormula3Var` (size `2 < 9`). -/
def witnessSmallDNF3Var : DNF := [[(0, true)]]

/-- Evaluates a 3-bit tuple `(b₀, b₁, b₂)` as a total truth assignment `Nat → Bool`. -/
def assign3 (b₀ b₁ b₂ : Bool) : Nat → Bool
  | 0 => b₀
  | 1 => b₁
  | 2 => b₂
  | _ => false

/-- **Kernel-Checked Witness 1 (`MIN-DNF` on 3 variables via `decide`):**
`witnessSmallDNF3Var` (`dnfSize = 2`) is strictly smaller than `witnessBigDNF3Var` (`dnfSize = 9`)
and `witnessFormula3Var` (`size = 12`), yet agrees with both on all `8` Boolean assignments to
`(x₀, x₁, x₂)` (verified directly by `decide`), and witnesses membership in `minDNFLang`. -/
theorem witness_minDNF_3var_decide :
    dnfSize witnessSmallDNF3Var < dnfSize witnessBigDNF3Var ∧
    dnfSize witnessSmallDNF3Var = 2 ∧
    dnfSize witnessBigDNF3Var = 9 ∧
    witnessFormula3Var.size = 12 ∧
    (∀ b₀ b₁ b₂ : Bool,
      evalDNF (assign3 b₀ b₁ b₂) witnessSmallDNF3Var =
        witnessFormula3Var.eval (assign3 b₀ b₁ b₂) ∧
      evalDNF (assign3 b₀ b₁ b₂) witnessBigDNF3Var =
        witnessFormula3Var.eval (assign3 b₀ b₁ b₂)) := by
  decide

/-- Lifts the kernel-checked 3-variable `MIN-DNF` witness directly into `minDNFLang`. -/
theorem witness_minDNF_3var_in_lang :
    minDNFLang (pairWord (List.replicate 3 true)
      (pairWord (encodeRPN witnessFormula3Var)
        (pairWord (List.replicate 2 true) (List.replicate (encodeDNF witnessSmallDNF3Var).length true)))) = true := by
  have hmem : minDNFLang (pairWord (List.replicate 3 true)
      (pairWord (encodeRPN witnessFormula3Var)
        (pairWord (List.replicate 2 true) (List.replicate (encodeDNF witnessSmallDNF3Var).length true)))) = true ↔
      rpnOk (encodeRPN witnessFormula3Var) = true ∧
      ∃ d : Word, d.length ≤ (encodeDNF witnessSmallDNF3Var).length ∧
        (evalDNFWord d []).2 ≤ 2 ∧
        ∀ α : Word, α.length ≤ 3 → (evalDNFWord d α).1 = evalRPNVal (encodeRPN witnessFormula3Var) α := by
    simp [minDNFLang]
  refine hmem.mpr ⟨(rpn_encodeRPN_props witnessFormula3Var []).1, encodeDNF witnessSmallDNF3Var,
    Nat.le_refl _, ?_, fun α _ => ?_⟩
  · simp [evalDNFWord_encodeDNF, witnessSmallDNF3Var, dnfSize]
  · rw [evalDNFWord_encodeDNF, (rpn_encodeRPN_props witnessFormula3Var α).2.2]
    have h := witness_minDNF_3var_decide.2.2.2.2 (wordGetBit 0 α) (wordGetBit 1 α) (wordGetBit 2 α)
    have h1 : evalDNF (fun i => wordGetBit i α) witnessSmallDNF3Var =
        evalDNF (assign3 (wordGetBit 0 α) (wordGetBit 1 α) (wordGetBit 2 α)) witnessSmallDNF3Var := by
      simp [witnessSmallDNF3Var, evalDNF, evalCube, assign3]
    have h2 : witnessFormula3Var.eval (fun i => wordGetBit i α) =
        witnessFormula3Var.eval (assign3 (wordGetBit 0 α) (wordGetBit 1 α) (wordGetBit 2 α)) := by
      apply BFormula.eval_congr
      intro i hi
      have hmv : witnessFormula3Var.maxVar = 3 := by decide
      rw [hmv] at hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
    exact h1.trans (h.1.trans h2.symm)

/-- Concrete `B_2` (`∃ x₀ ∀ x₁`) Boolean formula `(x₀ ∧ (x₁ ∨ ¬x₁)) ∨ (¬x₀ ∧ x₁)`. -/
def witnessB2Formula : BFormula :=
  .or (.and (.var 0) (.or (.var 1) (.neg (.var 1)))) (.and (.neg (.var 0)) (.var 1))

/-- **Kernel-Checked Witness 2 (`B_2` `∃∀`-Formula via `decide`):**
`∃ x₀, ∀ x₁, witnessB2Formula.eval [x₀, x₁] = true` holds (witnessed by `x₀ = true`, while
`x₀ = false` fails at `x₁ = false`), verified directly by `decide`. -/
theorem witness_b2_decide :
    (∃ b₀ : Bool, ∀ b₁ : Bool, witnessB2Formula.eval (assign3 b₀ b₁ false) = true) ∧
    (¬ ∀ b₁ : Bool, witnessB2Formula.eval (assign3 false b₁ false) = true) := by
  decide

/-- Lifts the kernel-checked `B_2` witness directly into `bkLang 2`. -/
theorem witness_b2_in_lang :
    bkLang 2 (pairWord (encodeRPN witnessB2Formula) (pairWord [true] (pairWord [true] []))) = true := by
  have hmem : bkLang 2 (pairWord (encodeRPN witnessB2Formula) (pairWord [true] (pairWord [true] []))) = true ↔
      evalAlternatingB 2 true (encodeRPN witnessB2Formula) (pairWord [true] (pairWord [true] [])) [] := by
    simp [bkLang]
  rw [hmem]
  simp only [evalAlternatingB, fstWord_pairWord, sndWord_pairWord, List.nil_append,
    List.length_singleton, rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
  refine ⟨[true], rfl, fun y hy => ?_⟩
  cases y with
  | nil => simp at hy
  | cons b tl =>
      cases tl with
      | cons _ _ => simp at hy
      | nil => cases b <;> decide

/-- Concrete satisfiable formula `x₀ ∧ ¬x₁` and unsatisfiable formula `x₀ ∧ ¬x₀` for `SAT ∧ UNSAT`. -/
def witnessSatFormula : BFormula := .and (.var 0) (.neg (.var 1))

/-- Concrete unsatisfiable formula `x₀ ∧ ¬x₀`. -/
def witnessUnsatFormula : BFormula := .and (.var 0) (.neg (.var 0))

/-- **Kernel-Checked Witness 3 (`Δ_2^P` `SAT ∧ UNSAT` Truth-Table Verification via `decide`):**
`witnessSatFormula` is satisfied by `(true, false)` while `witnessUnsatFormula` is falsified by
every truth assignment, verified directly by `decide`. -/
theorem witness_sat_and_unsat_decide :
    (∃ b₀ b₁ : Bool, witnessSatFormula.eval (assign3 b₀ b₁ false) = true) ∧
    (∀ b₀ : Bool, witnessUnsatFormula.eval (assign3 b₀ false false) = false) := by
  decide

/-- Lifts the kernel-checked `SAT ∧ UNSAT` witness directly into `satAndUnsatLang` (proving
non-vacuous membership in `Δ_2^P`). -/
theorem witness_sat_and_unsat_in_lang :
    satAndUnsatLang (pairWord
      (pairWord (encodeRPN witnessSatFormula) (pairWord [true, true] []))
      (pairWord (encodeRPN witnessUnsatFormula) (pairWord [true] []))) = true := by
  have hsat : bkLang 1 (pairWord (encodeRPN witnessSatFormula) (pairWord [true, true] [])) = true := by
    have hm : bkLang 1 (pairWord (encodeRPN witnessSatFormula) (pairWord [true, true] [])) = true ↔
        evalAlternatingB 1 true (encodeRPN witnessSatFormula) (pairWord [true, true] []) [] := by
      simp [bkLang]
    rw [hm]
    simp only [evalAlternatingB, fstWord_pairWord, List.nil_append,
      rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and]
    exact ⟨[true, false], rfl, by decide⟩
  have hunsat : bkLang 1 (pairWord (encodeRPN witnessUnsatFormula) (pairWord [true] [])) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hm : bkLang 1 (pairWord (encodeRPN witnessUnsatFormula) (pairWord [true] [])) = true ↔
        evalAlternatingB 1 true (encodeRPN witnessUnsatFormula) (pairWord [true] []) [] := by
      simp [bkLang]
    have h1 := hm.mp ht
    simp only [evalAlternatingB, fstWord_pairWord, List.nil_append,
      rpnOk_encodeRPN, evalRPNVal_encodeRPN, true_and] at h1
    obtain ⟨y, hy, hok⟩ := h1
    cases y with
    | nil => simp at hy
    | cons b tl =>
        cases tl with
        | cons _ _ => simp at hy
        | nil => cases b <;> simp [witnessUnsatFormula, BFormula.eval, wordGetBit] at hok
  simp [satAndUnsatLang, satLang, hsat, hunsat]

/-- **Flagship Theorem 4 (Stockmeyer §5 Natural Problems in `Σ_2^P`/`Π_1^P`/`Σ_k^P` and `B_1`/`B_2`
Completeness for Uniform Circuit Families):**
Bundles `FORMULA-EQUIV ∈ Π_1^P`, `MIN-FORMULA ∈ Σ_2^P`, `MIN-DNF ∈ Σ_2^P`, `IExprMember ∈ Σ_1^P`,
`INEQ ∈ Σ_2^P`, `B_k ∈ Σ_k^P` for every `k : Nat`, and `PolyManyOneRed` completeness of `B_1` (`SAT`)
and `B_2` (`∃∀`-SAT) for all `PolyTimeFn`-uniform well-formed Boolean circuit families. -/
theorem stockmeyer76_flagship_theorem_4_natural_problems :
    InPiP 1 formulaEquivLang ∧
    InSigmaP 2 minFormulaLang ∧
    InSigmaP 2 minDNFLang ∧
    InSigmaP 1 iexprMemberLang ∧
    InSigmaP 2 iexprIneqLang ∧
    (∀ k : Nat, InSigmaP k (bkLang k)) ∧
    (∀ {L : Lang} {C : Word → Circuit},
      PolyTimeFn (fun x => encodeCircuit (C x)) →
      (∀ x : Word, (C x).WellFormed) →
      (∀ x : Word, L x = true ↔
        ∃ y : Word, y.length = (C x).inLen ∧ (C x).eval (fun i => wordGetBit i y) = true) →
      PolyManyOneRed L (bkLang 1)) ∧
    (∀ {L : Lang} {C : Word → Circuit} {m₁ m₂ : PolyBound},
      PolyTimeFn (fun x => encodeCircuit (C x)) →
      (∀ x : Word, (C x).WellFormed) →
      (∀ x : Word, (C x).inLen = m₁.eval x.length + m₂.eval x.length) →
      (∀ x : Word, L x = true ↔
        ∃ y₁ : Word, y₁.length = m₁.eval x.length ∧
          ∀ y₂ : Word, y₂.length = m₂.eval x.length →
            (C x).eval (fun i => wordGetBit i (y₁ ++ y₂)) = true) →
      PolyManyOneRed L (bkLang 2)) :=
  ⟨formulaEquivLang_inPiP1, minFormulaLang_inSigmaP2, minDNFLang_inSigmaP2,
   iexprMemberLang_inSigmaP1, iexprIneqLang_inSigmaP2, bkLang_inSigmaP,
   fun hPT hwf hspec => b1_sat_complete_for_polyCircuits hPT hwf hspec,
   fun hPT hwf hin hspec => b2_complete_for_polyCircuits hPT hwf hin hspec⟩

/-- **Flagship Theorem 5 (Oracle-Complement Sharpness, Concrete `Δ_2^P`, and Kernel-Checked Witnesses):**
Bundles oracle-complement sharpness, concrete `Δ_2^P` difference-of-`NP` membership (`SAT ∧ UNSAT`
and 1-query `SAT ⊕ UNSAT`), and all three concrete kernel-checked `decide` witnesses. -/
theorem stockmeyer76_flagship_theorem_5_sharpness :
    (∀ k L, InDeltaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InPOracle A L) ∧
    (∀ k, 1 ≤ k → (∀ L, InSigmaP k L ↔ InPiP k L) → ∀ L, InPH L ↔ InSigmaP k L) ∧
    InDeltaP 2 satAndUnsatLang ∧
    (∃ z, satAndUnsatLang z = true) ∧
    (∃ z, minDNFLang z = true) ∧
    (∃ z, bkLang 2 z = true) :=
  ⟨inDeltaP_succ_iff_pOracle_pi,
   fun _ hk h => (collapse_of_sigma_eq_pi hk h).2.2,
   satAndUnsatLang_inDeltaP2,
   ⟨_, witness_sat_and_unsat_in_lang⟩,
   ⟨_, witness_minDNF_3var_in_lang⟩,
   ⟨_, witness_b2_in_lang⟩⟩

end PNP.Stockmeyer76NaturalProblemsAndSharpnessTheorem
