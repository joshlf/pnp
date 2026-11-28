import PNP.HFSWordTable
import PNP.LocalCorrectness
import PNP.ArithmeticEvaluator
import PNP.ArithmeticEvaluationPersistence
import PNP.ArithmeticCorrespondence
import PNP.ArithmeticTapeWords
import PNP.BoundedTranslation
import PNP.ExistentialClockErasure
import PNP.WordCertificates
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-!
# Binary SAT Codec, `𝗜𝚺₁` Internalization, Arithmetic Certificates, and Cook-Levin (`PNP.SATCertificate`)

This module constructs a self-contained binary SAT language `satWord`, internalizes it in
`𝗜𝚺₁` / Peano arithmetic, builds literal `PrenexBounded` `Π₁` solver certificates and their
classical/intuitionistic proof-theoretic equivalences, and proves a primitive-recursive
polynomial-size Cook-Levin reduction from `InNP` to `satWord`:

1. **Monotone binary formula codec & `Primrec satWord`**: Encodes `Formula n` as a
   self-delimiting unary arity prefix followed by a Polish-prefix body (`encodeFormula` /
   `decodeFormula`) whose bit-length strictly shrinks under variable restriction
   (`encodeFormula_restrict_length_lt`). Defines `satWord`, bridges it to
   `LocalCorrectness`, and proves `Primrec satWord` via a flat state-machine tokenizer and
   reverse-Polish stack evaluator (`satWordRPN`).
2. **`𝗜𝚺₁` internalization (`satWordDef`)**: Formalizes the tokenizer and RPN evaluator as
   `𝚺ᴬ₁`-definable HFS primitive recursions, defines `Δ₁`-equivalent formulas `satWordPos`,
   `satWordNeg`, `satWordDef`, and `satWordPi`, proves normalization invariance in `Peano`,
   and verifies exact agreement with `satWord` on `Nat`.
3. **Arithmetic SAT certificates & `Peano`/`Heyting` equivalences**: Builds the packed
   candidate certificate `satCertRaw`, its literal `PrenexBounded` `Π₁` normal form
   `satCert`, the existential solver sentence `satExists`, the dyadic presentation
   `dyadicSatCert`, and the fixed-program existential-clock certificate `satPsi`. Proves
   internal adequacy (`satCorrect ∧ satPolytime ↔ satRawCert` in `𝗜𝚺₁`), negative-translation
   erasure in `Heyting`, witness extraction, double-negation stability equivalences, and
   finite-counterexample refutation.
4. **Primitive-recursive polynomial-size Cook-Levin reduction**: Compiles `T` steps of a
   `BinaryMachine.Program` on `x ++ w` (`|w| = m`) over a flat tape window into a Boolean
   DAG (`tableauDAG`), applies Tseitin compilation (`compileDAG`, `compileTableauWord`),
   and proves `inNP_polyPrimrecReduces_satWord` with an explicit degree-6 length bound.

## Modeling Boundaries

- `InP` and `InNP` are formulated over `BinaryMachine.Program` with polynomial step bounds
  `c * (x.length + 1) ^ k` and witness lengths `cw * (x.length + 1) ^ kw`.
- `PolyPrimrecReduces` establishes a primitive-recursive, polynomial-size many-one reduction
  rather than a polynomial-time Turing reduction.
- This module defines encodings, reductions, and proof-theoretic equivalences; it neither
  assumes nor decides `InP satWord`.
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SATCertificate
open PNP.FiniteSearch PNP.LocalCorrectness PNP.HFSWordTable

/-- Raw binary input word represented as a list of Booleans. -/
abbrev Word := List Bool

/-- Self-delimiting unary prefix: `n` ones followed by one zero (`n + 1` bits). -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Parses a leading self-delimiting `unary n` prefix, returning `(n, rest)` or `none` if no terminating `false` bit exists. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- The unary encoding of `n` has bit-length `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simpa only [unary, List.replicate_succ, List.cons_append, parseUnary, Option.map_some] using
        congrArg (Option.map fun p : Nat × Word => (p.1 + 1, p.2)) ih

/-- Soundness of `parseUnary`: returning `some (n, rest)` implies `xs = unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          obtain ⟨rfl, rfl⟩ : n = 0 ∧ rest = xs := by simpa [parseUnary, eq_comm] using h
          simp [unary]
      | true =>
          rcases hp : parseUnary xs with _ | ⟨m, r⟩ <;> simp [parseUnary, hp] at h
          rcases h with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hp)

/-- Monotone Polish prefix body codec: `.var i` has length `4 + i.val ≥ 4`. -/
def encodeBody {n : Nat} : Formula n → Word
  | .falsum => [false, false]
  | .neg g => [false, true] ++ encodeBody g
  | .conj g₁ g₂ => [true, false] ++ encodeBody g₁ ++ encodeBody g₂
  | .var i => [true, true, true] ++ unary i.val

/-- Self-delimiting binary encoding of a `Formula n`: `unary n` followed by its Polish-prefix body. -/
def encodeFormula {n : Nat} (f : Formula n) : Word := unary n ++ encodeBody f

/-- Every encoded formula body has length at least `2` bits. -/
theorem encodeBody_length_ge_two {n : Nat} (f : Formula n) : 2 ≤ (encodeBody f).length := by
  cases f <;> simp [encodeBody]

/-- Restricting variable `0` to `b` does not increase the bit-length of `encodeBody f`. -/
theorem encodeBody_restrict_length_le {n : Nat} (f : Formula (n + 1)) (b : Bool) :
    (encodeBody (f.restrict b)).length ≤ (encodeBody f).length := by
  induction f with
  | falsum => exact Nat.le_refl _
  | neg g ih => simpa [Formula.restrict, encodeBody] using ih
  | conj g₁ g₂ ih₁ ih₂ => simp [Formula.restrict, encodeBody]; omega
  | var i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · cases b <;> simp [Formula.restrict, encodeBody, unary]
      · simp [Formula.restrict, encodeBody, unary]

/-- Strict restriction shrinkage: substituting a bit for variable `0`
strictly decreases encoded bit-length on both `false` and `true`. -/
theorem encodeFormula_restrict_length_lt {n : Nat} (f : Formula (n + 1)) (b : Bool) :
    (encodeFormula (f.restrict b)).length < (encodeFormula f).length := by
  have hb := encodeBody_restrict_length_le f b
  simp only [encodeFormula, List.length_append, unary_length]
  omega

/-- Fuel-bounded Polish-prefix decoder for a `Formula n` body, returning the parsed formula and unconsumed suffix. -/
def decodeBody (n : Nat) : Nat → Word → Option (Formula n × Word)
  | 0, _ => none
  | _ + 1, false :: false :: rest => some (.falsum, rest)
  | fuel + 1, false :: true :: rest => (decodeBody n fuel rest).map fun p => (.neg p.1, p.2)
  | fuel + 1, true :: false :: rest => do
      let (g₁, r₁) ← decodeBody n fuel rest
      let (g₂, r₂) ← decodeBody n fuel r₁
      pure (.conj g₁ g₂, r₂)
  | _ + 1, true :: true :: true :: rest => do
      let (i, r) ← parseUnary rest
      if h : i < n then some (.var ⟨i, h⟩, r) else none
  | _ + 1, _ => none

/-- Total binary formula decoder: parses the unary arity `n`, decodes one `Formula n` body, and requires an empty remainder. -/
def decodeFormula (xs : Word) : Option (Σ n, Formula n) := do
  let (n, tail) ← parseUnary xs
  let (f, rest) ← decodeBody n tail.length tail
  if rest.isEmpty then some ⟨n, f⟩ else none

/-- Left-inverse property of `decodeBody` on `encodeBody f ++ rest` whenever `fuel ≥ (encodeBody f).length`. -/
theorem decodeBody_encodeBody {n : Nat} (f : Formula n) :
    ∀ {fuel : Nat} (rest : Word), (encodeBody f).length ≤ fuel →
      decodeBody n fuel (encodeBody f ++ rest) = some (f, rest) := by
  induction f with
  | falsum =>
      intro fuel rest hf; cases fuel with
      | zero => simp [encodeBody] at hf
      | succ _ => rfl
  | neg g ih =>
      intro fuel rest hf; cases fuel with
      | zero => simp [encodeBody] at hf
      | succ fuel =>
          simp only [encodeBody, List.cons_append, List.nil_append, decodeBody]
          rw [ih rest (by simp [encodeBody] at hf; omega)]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro fuel rest hf; cases fuel with
      | zero => simp [encodeBody] at hf
      | succ fuel =>
          have h1 : (encodeBody g₁).length ≤ fuel := by simp [encodeBody] at hf; omega
          have h2 : (encodeBody g₂).length ≤ fuel := by simp [encodeBody] at hf; omega
          simp only [encodeBody, List.cons_append, List.nil_append, List.append_assoc, decodeBody]
          simp [Bind.bind, Option.bind, ih₁ (encodeBody g₂ ++ rest) h1, ih₂ rest h2]
  | var i =>
      intro fuel rest hf; cases fuel with
      | zero => simp [encodeBody] at hf
      | succ _ =>
          simp [encodeBody, List.append_assoc, decodeBody, i.isLt]

/-- Soundness of `decodeBody`: a successful parse `some (f, rest)` reconstructs `xs = encodeBody f ++ rest`. -/
theorem decodeBody_sound {n fuel : Nat} {xs rest : Word} {f : Formula n}
    (h : decodeBody n fuel xs = some (f, rest)) : xs = encodeBody f ++ rest := by
  induction fuel generalizing xs rest f with
  | zero => simp [decodeBody] at h
  | succ fuel ih =>
      match xs with
      | false :: false :: r =>
          simp only [decodeBody, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | false :: true :: r =>
          simp only [decodeBody, Option.map_eq_some_iff] at h
          obtain ⟨⟨g, r'⟩, hg, rfl, rfl⟩ := h
          simpa [encodeBody] using congrArg (fun u => false :: true :: u) (ih hg)
      | true :: false :: r =>
          simp only [decodeBody] at h
          obtain ⟨⟨g₁, r₁⟩, hg₁, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only at h
          obtain ⟨⟨g₂, r₂⟩, hg₂, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only [pure] at h
          injection h with h; rcases h with ⟨rfl, rfl⟩
          rw [ih hg₁, ih hg₂]; simp [encodeBody, List.append_assoc]
      | true :: true :: true :: r =>
          simp only [decodeBody] at h
          obtain ⟨⟨i, r'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only at h
          split at h <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          rw [parseUnary_sound hp]; simp [encodeBody]
      | [] | [_] | true :: true :: false :: _ => simp [decodeBody] at h

/-- `decodeFormula` is a left inverse to `encodeFormula`. -/
@[simp] theorem decodeFormula_encodeFormula {n : Nat} (f : Formula n) :
    decodeFormula (encodeFormula f) = some ⟨n, f⟩ := by
  have hb := decodeBody_encodeBody f [] (Nat.le_refl _)
  simp only [List.append_nil] at hb
  simp [decodeFormula, encodeFormula, hb]

/-- Soundness of `decodeFormula`: `decodeFormula xs = some ⟨n, f⟩` implies `xs = encodeFormula f`. -/
theorem decodeFormula_sound {xs : Word} {n : Nat} {f : Formula n}
    (h : decodeFormula xs = some ⟨n, f⟩) : xs = encodeFormula f := by
  unfold decodeFormula at h
  obtain ⟨⟨m, tail⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨g, rest⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  cases hrest : rest with
  | cons _ _ => simp [hrest] at h
  | nil =>
      simp only [hrest, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
      cases h
      simp [encodeFormula, parseUnary_sound hp, decodeBody_sound hb, hrest]

/-- Characterization of `decodeFormula xs = some ⟨n, f⟩` as exact equality `xs = encodeFormula f`. -/
theorem decodeFormula_eq_some_iff (xs : Word) (n : Nat) (f : Formula n) :
    decodeFormula xs = some ⟨n, f⟩ ↔ xs = encodeFormula f :=
  ⟨decodeFormula_sound, fun h => h ▸ decodeFormula_encodeFormula f⟩

/-- `encodeFormula` is injective across dependent pairs `Σ k, Formula k`. -/
theorem encodeFormula_injective {n m : Nat} {f : Formula n} {g : Formula m}
    (h : encodeFormula f = encodeFormula g) : (⟨n, f⟩ : Σ k, Formula k) = ⟨m, g⟩ := by
  have hd := congrArg decodeFormula h
  simpa using hd

/-- Executable total Boolean SAT membership on raw binary words; malformed words are rejected. -/
def satWord (xs : Word) : Bool :=
  match decodeFormula xs with
  | none => false
  | some ⟨_, f⟩ => FiniteSearch.sat f

/-- On valid formula encodings `encodeFormula f`, `satWord` agrees with `FiniteSearch.sat f`. -/
@[simp] theorem satWord_encodeFormula {n : Nat} (f : Formula n) :
    satWord (encodeFormula f) = FiniteSearch.sat f := by simp [satWord]

/-- `satWord (encodeFormula f) = true` iff `f` is `FiniteSearch.Satisfiable`. -/
theorem satWord_encodeFormula_iff {n : Nat} (f : Formula n) :
    satWord (encodeFormula f) = true ↔ FiniteSearch.Satisfiable f := by
  rw [satWord_encodeFormula, sat_iff_satisfiable]

/-- Malformed words (`decodeFormula xs = none`) are rejected by `satWord`. -/
theorem satWord_malformed {xs : Word} (h : decodeFormula xs = none) : satWord xs = false := by
  simp [satWord, h]

/-- All-zero word refutation: `0^m` is rejected for every `m: Nat`
(`m = 3` decodes to unsatisfiable `.falsum: Formula 0`, and `m ≠ 3` is malformed). -/
@[simp] theorem satWord_replicate_false (m : Nat) :
    satWord (List.replicate m false) = false := by
  match m with
  | 0 | 1 | 2 => rfl
  | 3 => rfl
  | k + 4 =>
      have hd : decodeFormula (List.replicate (k + 4) false) = none := by
        simp [decodeFormula, List.replicate_succ, parseUnary, decodeBody]
      exact satWord_malformed hd

/-- Adapts packed clocked candidate `w` to `LocalCorrectness.BoundedCandidate` by running it on `encodeFormula f`. -/
def candidateRun (w : Nat) : BoundedCandidate :=
  fun _ f => PNP.CodedClockedFamily.run w (encodeFormula f)

/-- `candidateRun w` passes all `LocalCorrectness` restriction tests iff `run w` agrees with `sat` on every `encodeFormula f`. -/
theorem passesLocalTests_candidateRun_iff (w : Nat) :
    PassesLocalTests (candidateRun w) ↔
      ∀ n (f : Formula n), PNP.CodedClockedFamily.run w (encodeFormula f) = some (sat f) :=
  passesLocalTests_iff_boundedCorrect (candidateRun w)

/-- Packed candidate `w` decides `satWord` within its clock iff `candidateRun w` passes local tests and `run w` returns `some false` on every malformed word. -/
theorem correctWithinClock_satWord_iff_localTests (w : Nat) :
    PNP.ClockedDiagonal.CorrectWithinClock PNP.CodedClockedFamily.run satWord w ↔
      PassesLocalTests (candidateRun w) ∧
        ∀ xs : Word, decodeFormula xs = none → PNP.CodedClockedFamily.run w xs = some false := by
  rw [passesLocalTests_candidateRun_iff]
  constructor
  · intro h
    exact ⟨fun n f => by simpa [satWord] using h (encodeFormula f),
      fun xs hnone => by simpa [satWord, hnone] using h xs⟩
  · rintro ⟨hform, hmal⟩ xs
    rcases hd : decodeFormula xs with _ | ⟨n, f⟩
    · simpa [satWord, hd] using hmal xs hd
    · obtain rfl := decodeFormula_sound hd
      simpa [satWord] using hform n f

/-! ### Token/RPN Evaluator & `Primrec satWord` -/

/-- State `(phase, (arity, (curVar, revTokens)))` of the single-pass formula tokenizer. -/
abbrev TokState := Nat × (Nat × (Nat × List Nat))

/-- One-bit transition of the formula tokenizer: phase `0` reads unary arity, phases `1–5` decode Polish opcodes/variables into reversed tokens, and phase `6` is an absorbing error state. -/
def tokStep (st : TokState) (b : Bool) : TokState :=
  let n := st.2.1; let cur := st.2.2.1; let rev := st.2.2.2
  match st.1 with
  | 0 => if b then (0, (n + 1, (0, []))) else (1, (n, (0, [])))
  | 1 => if b then (3, (n, (0, rev))) else (2, (n, (0, rev)))
  | 2 => if b then (1, (n, (0, 1 :: rev))) else (1, (n, (0, 0 :: rev)))
  | 3 => if b then (4, (n, (0, rev))) else (1, (n, (0, 2 :: rev)))
  | 4 => if b then (5, (n, (0, rev))) else (6, (0, (0, [])))
  | 5 =>
      if b then (5, (n, (cur + 1, rev)))
      else if cur < n then (1, (n, (0, (cur + 3) :: rev)))
      else (6, (0, (0, [])))
  | _ => (6, (0, (0, [])))

/-- Runs `tokStep` across `xs` from initial state `(0, (0, (0, [])))`, yielding the final `TokState`. -/
def tokenize (xs : Word) : TokState := xs.foldl tokStep (0, (0, (0, [])))

/-- One token step of the reverse-Polish Boolean stack evaluator under assignment bitmask `a`; once the validity flag becomes `false` it stays `false`. -/
def rpnStep (a : Nat) (st : Bool × List Bool) (tok : Nat) : Bool × List Bool :=
  if !st.1 then (false, [])
  else match tok with
  | 0 => (true, false :: st.2)
  | 1 =>
      match st.2 with
      | b :: tl => (true, (!b) :: tl)
      | [] => (false, [])
  | 2 =>
      match st.2 with
      | b₁ :: b₂ :: tl => (true, (b₁ && b₂) :: tl)
      | _ => (false, [])
  | k + 3 => (true, a.testBit k :: st.2)

/-- Evaluates an encoded formula `xs` under bitmask assignment `a : Nat` by tokenizing `xs` and folding `rpnStep a` over the reversed token stream; returns `none` on malformed input. -/
def evalFormulaNat (xs : Word) (a : Nat) : Option Bool :=
  let st := tokenize xs
  if st.1 = 1 then
    let r := st.2.2.2.foldl (rpnStep a) (true, [])
    if r.1 then
      match r.2 with
      | [b] => some b
      | _ => none
    else none
  else none

/-- Converts a `Formula n` into its Polish-order token stream (`0` = falsum, `1` = neg, `2` = conj, `i + 3` = var `i`). -/
def bodyTokens {n : Nat} : Formula n → List Nat
  | .falsum => [0]
  | .neg g => 1 :: bodyTokens g
  | .conj g₁ g₂ => 2 :: (bodyTokens g₁ ++ bodyTokens g₂)
  | .var i => [i.val + 3]

/-- Encodes a single formula token back into its bit-level Polish opcode representation. -/
def encodeToken : Nat → Word
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]
  | k + 3 => [true, true, true] ++ unary k

private theorem flatMap_bodyTokens {n : Nat} (f : Formula n) :
    (bodyTokens f).flatMap encodeToken = encodeBody f := by
  induction f with
  | falsum => rfl
  | neg g ih => simpa [bodyTokens, encodeToken, encodeBody] using ih
  | conj g₁ g₂ ih₁ ih₂ =>
      simp [bodyTokens, encodeToken, encodeBody, List.flatMap_append, ih₁, ih₂, List.append_assoc]
  | var i => simp [bodyTokens, encodeToken, encodeBody]

private theorem foldl_tokStep_phase0 (k m : Nat) (rest : Word) :
    (List.replicate k true ++ false :: rest).foldl tokStep (0, (m, (0, []))) =
      rest.foldl tokStep (1, (m + k, (0, []))) := by
  induction k generalizing m with
  | zero => simp [tokStep]
  | succ k ih =>
      simpa [List.replicate_succ, tokStep, Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1)

private theorem foldl_tokStep_phase5 (k n cur : Nat) (rev : List Nat) (rest : Word)
    (h : cur + k < n) :
    (List.replicate k true ++ false :: rest).foldl tokStep (5, (n, (cur, rev))) =
      rest.foldl tokStep (1, (n, (0, (cur + k + 3) :: rev))) := by
  induction k generalizing cur with
  | zero =>
      have hc : cur < n := by omega
      simp [tokStep, hc]
  | succ k ih =>
      simpa [List.replicate_succ, tokStep, Nat.add_assoc, Nat.add_comm 1 k] using
        ih (cur + 1) (by omega)

private theorem foldl_tokStep_encodeBody {n : Nat} (f : Formula n) :
    ∀ (rev : List Nat) (rest : Word),
      (encodeBody f ++ rest).foldl tokStep (1, (n, (0, rev))) =
        rest.foldl tokStep (1, (n, (0, (bodyTokens f).reverse ++ rev))) := by
  induction f with
  | falsum => intro rev rest; rfl
  | neg g ih =>
      intro rev rest
      simp only [encodeBody, bodyTokens, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (1 :: rev) rest
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rev rest
      simp only [encodeBody, bodyTokens, List.reverse_cons, List.reverse_append, List.append_assoc,
        List.singleton_append]
      change (encodeBody g₁ ++ (encodeBody g₂ ++ rest)).foldl tokStep (1, (n, (0, 2 :: rev))) = _
      rw [ih₁ (2 :: rev) (encodeBody g₂ ++ rest), ih₂ _ rest]
  | var i =>
      intro rev rest
      simpa only [encodeBody, unary, bodyTokens, List.reverse_singleton, List.singleton_append,
        List.cons_append, List.nil_append, List.append_assoc, List.foldl_cons, tokStep,
        ↓reduceIte, Nat.zero_add] using foldl_tokStep_phase5 i.val n 0 rev rest (by simp [i.isLt])

private theorem tokenize_encodeFormula {n : Nat} (f : Formula n) :
    tokenize (encodeFormula f) = (1, (n, (0, (bodyTokens f).reverse))) := by
  have h1 := foldl_tokStep_phase0 n 0 (encodeBody f)
  have h2 := foldl_tokStep_encodeBody f [] []
  simp only [Nat.zero_add, List.append_nil] at h1 h2
  simpa [tokenize, encodeFormula, unary, List.append_assoc] using h1.trans h2

private theorem foldl_rpnStep_bodyTokens {n : Nat} (f : Formula n) (a : Nat) :
    ∀ stk : List Bool,
      (bodyTokens f).reverse.foldl (rpnStep a) (true, stk) =
        (true, f.eval (fun i => a.testBit i.val) :: stk) := by
  induction f with
  | falsum => intro stk; rfl
  | var i => intro stk; rfl
  | neg g ih =>
      intro stk
      simp only [bodyTokens, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih stk, Formula.eval]
      rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro stk
      simp only [bodyTokens, List.reverse_cons, List.reverse_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih₂ stk, ih₁, Formula.eval]
      rfl

private theorem foldl_tokStep_error (bs : Word) :
    bs.foldl tokStep (6, (0, (0, []))) = (6, (0, (0, []))) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [tokStep] using ih

private theorem foldl_tokStep_phase5_sound :
    ∀ (bs : Word) (n cur : Nat) (rev : List Nat) (out : TokState),
      bs.foldl tokStep (5, (n, (cur, rev))) = out → out.1 = 1 →
      ∃ k rest, cur + k < n ∧ bs = unary k ++ rest ∧
        rest.foldl tokStep (1, (n, (0, (cur + k + 3) :: rev))) = out := by
  intro bs
  induction bs with
  | nil => intro n cur rev out h h1; subst h; simp at h1
  | cons b rest ih =>
      intro n cur rev out h h1
      cases b with
      | false =>
          dsimp only [List.foldl_cons, tokStep] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          next hlt => exact ⟨0, rest, by omega, by simp [unary], by simpa using h⟩
          next => rw [foldl_tokStep_error] at h; subst h; simp at h1
      | true =>
          dsimp only [List.foldl_cons, tokStep] at h
          simp only [↓reduceIte] at h
          obtain ⟨k, rest', hlt, rfl, hout⟩ := ih n (cur + 1) rev out h h1
          exact ⟨k + 1, rest', by omega, by simp [unary, List.replicate_succ],
            by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hout⟩

private theorem foldl_tokStep_phase1_sound (n : Nat) :
    ∀ (m : Nat) (bs : Word), bs.length ≤ m →
      ∀ (rev : List Nat) (out : TokState),
        bs.foldl tokStep (1, (n, (0, rev))) = out → out.1 = 1 →
        out.2.1 = n ∧ ∃ ts : List Nat, (∀ t ∈ ts, t < n + 3) ∧
          bs = ts.flatMap encodeToken ∧ out.2.2.2 = ts.reverse ++ rev := by
  intro m
  induction m with
  | zero =>
      intro bs hm rev out h _
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h; exact ⟨rfl, [], by simp, rfl, rfl⟩
  | succ m ih =>
      intro bs hm rev out h h1
      match bs with
      | [] => subst h; exact ⟨rfl, [], by simp, rfl, rfl⟩
      | [false] | [true] | [true, true] => subst h; simp [tokStep] at h1
      | false :: false :: rest =>
          dsimp only [List.foldl_cons, tokStep] at h
          obtain ⟨hn, ts, hts, rfl, hrev⟩ := ih rest (by simp at hm; omega) (0 :: rev) out h h1
          exact ⟨hn, 0 :: ts, fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; omega; exact hts t ht,
            rfl, by simp [hrev, List.append_assoc]⟩
      | false :: true :: rest =>
          dsimp only [List.foldl_cons, tokStep] at h
          obtain ⟨hn, ts, hts, rfl, hrev⟩ := ih rest (by simp at hm; omega) (1 :: rev) out h h1
          exact ⟨hn, 1 :: ts, fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; omega; exact hts t ht,
            rfl, by simp [hrev, List.append_assoc]⟩
      | true :: false :: rest =>
          dsimp only [List.foldl_cons, tokStep] at h
          obtain ⟨hn, ts, hts, rfl, hrev⟩ := ih rest (by simp at hm; omega) (2 :: rev) out h h1
          exact ⟨hn, 2 :: ts, fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; omega; exact hts t ht,
            rfl, by simp [hrev, List.append_assoc]⟩
      | true :: true :: false :: rest =>
          change rest.foldl tokStep (6, (0, (0, []))) = out at h
          rw [foldl_tokStep_error] at h; subst h; simp at h1
      | true :: true :: true :: rest =>
          change rest.foldl tokStep (5, (n, (0, rev))) = out at h
          obtain ⟨k, rest', hk, rfl, hout⟩ := foldl_tokStep_phase5_sound rest n 0 rev out h h1
          simp only [Nat.zero_add] at hk hout
          obtain ⟨hn, ts, hts, rfl, hrev⟩ := ih rest' (by simp [unary] at hm; omega) ((k + 3) :: rev) out hout h1
          refine ⟨hn, (k + 3) :: ts, fun t ht => ?_, ?_, by simp [hrev, List.append_assoc]⟩
          · rcases List.mem_cons.mp ht with rfl | ht
            · omega
            · exact hts t ht
          · simp [encodeToken, List.append_assoc]

private theorem foldl_tokStep_phase0_sound :
    ∀ (bs : Word) (m : Nat) (out : TokState),
      bs.foldl tokStep (0, (m, (0, []))) = out → out.1 = 1 →
      ∃ k body, bs = List.replicate k true ++ false :: body ∧
        body.foldl tokStep (1, (m + k, (0, []))) = out := by
  intro bs
  induction bs with
  | nil => intro m out h h1; subst h; simp at h1
  | cons b rest ih =>
      intro m out h h1
      cases b with
      | false => exact ⟨0, rest, rfl, by simpa [tokStep] using h⟩
      | true =>
          obtain ⟨k, body, rfl, hout⟩ := ih (m + 1) out (by simpa [tokStep] using h) h1
          exact ⟨k + 1, body, by simp [List.replicate_succ],
            by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hout⟩

private theorem rpn_false_absorbing (a : Nat) (ts : List Nat) :
    ts.foldl (rpnStep a) (false, []) = (false, []) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [rpnStep] using ih

private theorem bodyTokens_pos {n : Nat} (f : Formula n) : 0 < (bodyTokens f).length := by
  cases f <;> simp [bodyTokens]

private theorem rpn_parse_sound (n a : Nat) :
    ∀ (fuel : Nat) (ts : List Nat), ts.length ≤ fuel → (∀ t ∈ ts, t < n + 3) →
      ∀ (b : Bool) (restStk : List Bool),
        ts.reverse.foldl (rpnStep a) (true, []) = (true, b :: restStk) →
        ∃ (f : Formula n) (rem : List Nat),
          ts = bodyTokens f ++ rem ∧ b = f.eval (fun i => a.testBit i.val) ∧
            rem.reverse.foldl (rpnStep a) (true, []) = (true, restStk) := by
  intro fuel
  induction fuel with
  | zero =>
      intro ts hlen _ b restStk h
      obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp at h
  | succ fuel ih =>
      intro ts hlen hts b restStk h
      match ts with
      | [] => simp at h
      | t :: ts' =>
          simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
          rcases hr : ts'.reverse.foldl (rpnStep a) (true, []) with ⟨ok', stk'⟩
          rw [hr] at h
          cases ok' with
          | false => simp [rpnStep] at h
          | true =>
              match t with
              | 0 =>
                  simp only [rpnStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Prod.mk.injEq, List.cons.injEq] at h
                  rcases h with ⟨_, ⟨rfl, rfl⟩⟩
                  exact ⟨.falsum, ts', rfl, rfl, hr⟩
              | 1 =>
                  rcases stk' with _ | ⟨b₀, tl⟩
                  · simp [rpnStep] at h
                  · simp only [rpnStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      Prod.mk.injEq, List.cons.injEq] at h
                    rcases h with ⟨_, ⟨rfl, rfl⟩⟩
                    obtain ⟨g, rem, rfl, rfl, hrem⟩ := ih ts' (by simp at hlen; omega)
                      (fun u hu => hts u (List.mem_cons_of_mem _ hu)) b₀ tl hr
                    exact ⟨.neg g, rem, rfl, rfl, hrem⟩
              | 2 =>
                  rcases stk' with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩
                  · simp [rpnStep] at h
                  · simp [rpnStep] at h
                  · simp only [rpnStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      Prod.mk.injEq, List.cons.injEq] at h
                    rcases h with ⟨_, ⟨rfl, rfl⟩⟩
                    have hts' : ∀ u ∈ ts', u < n + 3 := fun u hu => hts u (List.mem_cons_of_mem _ hu)
                    obtain ⟨g₁, rem₁, rfl, rfl, hrem₁⟩ := ih ts' (by simp at hlen; omega) hts' b₁ (b₂ :: tl) hr
                    have hpos₁ := bodyTokens_pos g₁
                    obtain ⟨g₂, rem₂, rfl, rfl, hrem₂⟩ := ih rem₁
                      (by simp at hlen; omega) (fun u hu => hts' u (List.mem_append_right _ hu)) b₂ tl hrem₁
                    exact ⟨.conj g₁ g₂, rem₂, by simp [bodyTokens, List.append_assoc], rfl, hrem₂⟩
              | k + 3 =>
                  have hlt : k < n := by have := hts (k + 3) (by simp); omega
                  simp only [rpnStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Prod.mk.injEq, List.cons.injEq] at h
                  rcases h with ⟨_, ⟨rfl, rfl⟩⟩
                  exact ⟨.var ⟨k, hlt⟩, ts', rfl, rfl, hr⟩

private theorem rpn_empty_nil (a : Nat) (rem : List Nat)
    (h : rem.reverse.foldl (rpnStep a) (true, []) = (true, [])) : rem = [] := by
  cases rem with
  | nil => rfl
  | cons t rem' =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      rcases hr : rem'.reverse.foldl (rpnStep a) (true, []) with ⟨ok', stk'⟩
      rw [hr] at h
      cases ok' with
      | false => simp [rpnStep] at h
      | true =>
          match t with
          | 0 => simp [rpnStep] at h
          | 1 => cases stk' <;> simp [rpnStep] at h
          | 2 => rcases stk' with _ | ⟨_, _ | _⟩ <;> simp [rpnStep] at h
          | _ + 3 => simp [rpnStep] at h

/-- `evalFormulaNat xs a` returns `some (f.eval (fun i => a.testBit i.val))` when `decodeFormula xs = some ⟨_, f⟩`, and `none` when `xs` is malformed. -/
theorem evalFormulaNat_eq (xs : Word) (a : Nat) :
    evalFormulaNat xs a =
      match decodeFormula xs with
      | none => none
      | some ⟨_, f⟩ => some (f.eval (fun i => a.testBit i.val)) := by
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · cases he : evalFormulaNat xs a with
    | none => rfl
    | some b =>
        exfalso
        dsimp only [evalFormulaNat] at he
        split at he <;> try simp at he
        next hph =>
          obtain ⟨k, body, rfl, hbody⟩ := foldl_tokStep_phase0_sound xs 0 (tokenize xs) rfl hph
          simp only [Nat.zero_add] at hbody
          obtain ⟨hn, ts, hts, rfl, hrev⟩ := foldl_tokStep_phase1_sound k body.length body
            (Nat.le_refl _) [] (tokenize _) hbody hph
          simp only [List.append_nil] at hrev
          rcases hr : (tokenize _).2.2.2.foldl (rpnStep a) (true, []) with ⟨ok, stk⟩
          rw [hr] at he
          cases ok <;> simp at he
          rcases stk with _ | ⟨b', _ | _⟩ <;> simp at he
          rw [hrev] at hr
          obtain ⟨f', rem, rfl, _, hrem⟩ := rpn_parse_sound k a ts.length ts (Nat.le_refl _) hts b' [] hr
          obtain rfl := rpn_empty_nil a rem hrem
          simp only [List.append_nil, flatMap_bodyTokens] at hd
          have hform : List.replicate k true ++ false :: encodeBody f' = encodeFormula f' := by
            simp [encodeFormula, unary]
          rw [hform, decodeFormula_encodeFormula] at hd
          simp at hd
  · obtain rfl := decodeFormula_sound hd
    simp only [evalFormulaNat, tokenize_encodeFormula, ↓reduceIte, foldl_rpnStep_bodyTokens]

private def packAssignment : {n : Nat} → Assignment n → Nat
  | 0, _ => 0
  | _ + 1, a => (if a 0 then 1 else 0) + 2 * packAssignment (fun i => a i.succ)

private theorem packAssignment_lt {n : Nat} (a : Assignment n) : packAssignment a < 2 ^ n := by
  induction n with
  | zero => simp [packAssignment]
  | succ n ih =>
      have := ih (fun i => a i.succ)
      rw [packAssignment, Nat.pow_succ]
      cases a 0 <;> simp <;> omega

private theorem testBit_packAssignment {n : Nat} (a : Assignment n) (i : Fin n) :
    (packAssignment a).testBit i.val = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, packAssignment]
        rw [Nat.testBit_zero]
        cases a 0 <;> simp [Nat.add_mod]
      · simp only [Fin.val_succ, packAssignment]
        have hdiv : ((if a 0 then 1 else 0) + 2 * packAssignment (fun k => a k.succ)) / 2 =
            packAssignment (fun k => a k.succ) := by
          cases h0 : a 0
          · simp
          · simp; omega
        rw [Nat.testBit_succ, hdiv]
        exact ih (fun k => a k.succ) j

/-- Primitive-recursive SAT decision procedure: checks tokenizer acceptance (`phase = 1`) and tests whether any `a < 2 ^ arity` satisfies `evalFormulaNat xs a = some true`. -/
def satWordRPN (xs : Word) : Bool :=
  let st := tokenize xs
  (st.1 == 1) && (List.range (2 ^ st.2.1)).any fun a => evalFormulaNat xs a == some true

/-- The token/RPN decision procedure `satWordRPN` agrees extensionally with `satWord`. -/
theorem satWordRPN_eq_satWord (xs : Word) : satWordRPN xs = satWord xs := by
  apply Bool.eq_iff_iff.mpr
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · simp [satWordRPN, satWord, evalFormulaNat_eq, hd]
  · obtain rfl := decodeFormula_sound hd
    simp only [satWordRPN, tokenize_encodeFormula, beq_self_eq_true, Bool.true_and,
      List.any_eq_true, List.mem_range, beq_iff_eq, evalFormulaNat_eq,
      decodeFormula_encodeFormula, Option.some.injEq, satWord_encodeFormula_iff,
      FiniteSearch.Satisfiable]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨fun i => a.testBit i.val, ha⟩,
      fun ⟨assign, ha⟩ => ⟨packAssignment assign, packAssignment_lt assign,
        by simpa [funext (testBit_packAssignment assign)] using ha⟩⟩

private theorem tokStep_primrec : Primrec₂ tokStep := by
  have ph : Primrec (fun p : TokState × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have n : Primrec (fun p : TokState × Bool => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have cur : Primrec (fun p : TokState × Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have rev : Primrec (fun p : TokState × Bool => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have b : Primrec (fun p : TokState × Bool => p.2) := Primrec.snd
  have mkSt (cph cn ccur : TokState × Bool → Nat) (crev : TokState × Bool → List Nat)
      (hph : Primrec cph) (hn : Primrec cn) (hcur : Primrec ccur) (hrev : Primrec crev) :
      Primrec (fun p => (cph p, (cn p, (ccur p, crev p)))) :=
    hph.pair (hn.pair (hcur.pair hrev))
  have err := mkSt _ _ _ _ (Primrec.const 6) (Primrec.const 0) (Primrec.const 0) (Primrec.const [])
  have br5 := Primrec.cond b
    (mkSt _ _ _ _ (Primrec.const 5) n (Primrec.succ.comp cur) rev)
    (Primrec.ite (Primrec.nat_lt.comp cur n)
      (mkSt _ _ _ _ (Primrec.const 1) n (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.nat_add.comp cur (Primrec.const 3)) rev))
      err)
  have br4 := Primrec.cond b (mkSt _ _ _ _ (Primrec.const 5) n (Primrec.const 0) rev) err
  have br3 := Primrec.cond b (mkSt _ _ _ _ (Primrec.const 4) n (Primrec.const 0) rev)
    (mkSt _ _ _ _ (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 2) rev))
  have br2 := Primrec.cond b
    (mkSt _ _ _ _ (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 1) rev))
    (mkSt _ _ _ _ (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 0) rev))
  have br1 := Primrec.cond b (mkSt _ _ _ _ (Primrec.const 3) n (Primrec.const 0) rev)
    (mkSt _ _ _ _ (Primrec.const 2) n (Primrec.const 0) rev)
  have br0 := Primrec.cond b
    (mkSt _ _ _ _ (Primrec.const 0) (Primrec.succ.comp n) (Primrec.const 0) (Primrec.const []))
    (mkSt _ _ _ _ (Primrec.const 1) n (Primrec.const 0) (Primrec.const []))
  refine (Primrec.ite (Primrec.eq.comp ph (Primrec.const 0)) br0 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 2)) br2 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 4)) br4 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 5)) br5 err).of_eq fun ⟨⟨phv, nv, curv, revv⟩, bit⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [tokStep, Bool.cond_eq_ite]
  | _ + 6 => simp [tokStep]

private theorem tokenize_primrec : Primrec tokenize :=
  Primrec.list_foldl Primrec.id (Primrec.const (0, (0, (0, []))))
    (tokStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem rpnStep_primrec :
    Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => rpnStep p.1 p.2.1 p.2.2) := by
  have a : Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => p.1) := Primrec.fst
  have ok : Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have stk : Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have tok : Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hd1 := Primrec.option_getD.comp (Primrec.list_head?.comp stk) (Primrec.const false)
  have tl1 := Primrec.list_tail.comp stk
  have hd2 := Primrec.option_getD.comp (Primrec.list_head?.comp tl1) (Primrec.const false)
  have tl2 := Primrec.list_tail.comp tl1
  have fail : Primrec (fun _ : Nat × ((Bool × List Bool) × Nat) => (false, ([] : List Bool))) :=
    Primrec.const (false, [])
  have c1 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp stk))
    ((Primrec.const true).pair (Primrec.list_cons.comp (Primrec.not.comp hd1) tl1)) fail
  have c2 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp stk))
    ((Primrec.const true).pair (Primrec.list_cons.comp (Primrec.and.comp hd1 hd2) tl2)) fail
  have cvar := (Primrec.const true).pair
    (Primrec.list_cons.comp
      (FreshBlock.testBit_primrec.comp a (Primrec.nat_sub.comp tok (Primrec.const 3))) stk)
  refine (Primrec.cond (Primrec.not.comp ok) fail <|
    Primrec.ite (Primrec.eq.comp tok (Primrec.const 0))
      ((Primrec.const true).pair (Primrec.list_cons.comp (Primrec.const false) stk)) <|
    Primrec.ite (Primrec.eq.comp tok (Primrec.const 1)) c1 <|
    Primrec.ite (Primrec.eq.comp tok (Primrec.const 2)) c2 cvar).of_eq fun ⟨av, ⟨⟨okv, stkv⟩, tokv⟩⟩ => ?_
  cases okv with
  | false => simp [rpnStep]
  | true =>
      match tokv with
      | 0 => simp [rpnStep]
      | 1 => rcases stkv with _ | ⟨b, tl⟩ <;> simp [rpnStep]
      | 2 => rcases stkv with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩ <;> simp [rpnStep]
      | k + 3 => simp [rpnStep]

private theorem evalFormulaNat_primrec : Primrec₂ evalFormulaNat := by
  have st : Primrec (fun p : Word × Nat => tokenize p.1) := tokenize_primrec.comp Primrec.fst
  have rev : Primrec (fun p : Word × Nat => (tokenize p.1).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp st))
  have rpn : Primrec (fun p : Word × Nat =>
      (tokenize p.1).2.2.2.foldl (rpnStep p.2) (true, ([] : List Bool))) :=
    Primrec.list_foldl rev (Primrec.const (true, ([] : List Bool)))
      (rpnStep_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  have r_ok := Primrec.fst.comp rpn
  have r_stk := Primrec.snd.comp rpn
  have out := Primrec.cond r_ok
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp r_stk) (Primrec.const 1))
      (Primrec.list_head?.comp r_stk) (Primrec.const (none : Option Bool)))
    (Primrec.const (none : Option Bool))
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp st) (Primrec.const 1))
    out (Primrec.const (none : Option Bool))).of_eq fun ⟨xs, a⟩ => ?_
  simp only [evalFormulaNat]
  split
  · rcases (tokenize xs).2.2.2.foldl (rpnStep a) (true, []) with ⟨ok, stk⟩
    cases ok with
    | false => rfl
    | true => rcases stk with _ | ⟨b, _ | _⟩ <;> simp
  · rfl

/-- `satWord : Word → Bool` is primitive recursive. -/
theorem satWord_primrec : Primrec satWord := by
  classical
  have hbound : Primrec (fun xs : Word => 2 ^ (tokenize xs).2.1) :=
    ClockedDiagonal.pow_primrec.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp tokenize_primrec))
  have hrel : PrimrecRel (fun (xs : Word) (a : Nat) => evalFormulaNat xs a = some true) :=
    Primrec.eq.comp evalFormulaNat_primrec (Primrec.const (some true))
  have hany : Primrec (fun xs : Word => (List.range (2 ^ (tokenize xs).2.1)).any
      fun a => evalFormulaNat xs a == some true) :=
    (PrimrecPred.exists_lt' hbound hrel).decide.of_eq fun xs =>
      Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  have hrpn : Primrec satWordRPN :=
    (Primrec.and.comp
      ((Primrec.eq.comp (Primrec.fst.comp tokenize_primrec) (Primrec.const 1)).decide.of_eq
        fun xs => Bool.eq_iff_iff.mpr (by simp))
      hany).of_eq fun _ => rfl
  exact hrpn.of_eq satWordRPN_eq_satWord

/-! ## Section 2: `𝗜𝚺₁` Internalization (`satWordDef`) & Agreement -/

section ISigma1SAT

open FFL FFL.FirstOrder in
local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩

section EvalEq
open FFL FirstOrder Arithmetic Semiformula Semiterm
open scoped FirstOrder Arithmetic Bounding
variable {V : Type*} [ORingStructure V] {n k : Nat} {ξ : Type*} {b : Fin n → V} {f : ξ → V} {φ : Semiformula ℒₒᵣ ξ (n + 1)} {t : Semiterm ℒₒᵣ ξ n}
private theorem e_mod {σ : Sentence ℒₒᵣ} : (V↓[ℒₒᵣ] ⊧ σ) = Realize V σ := propext models_iff
private theorem e_ex : Eval b f (∃¹ φ) = ∃ x : V, Eval (x :> b) f φ := propext eval_ex
private theorem e_all : Eval b f (∀¹ φ) = ∀ x : V, Eval (x :> b) f φ := propext eval_all
private theorem e_blt : Eval b f (ballLT t φ) = ∀ x < val b f t, Eval (x :> b) f φ := propext eval_ballLT
private theorem e_xlt : Eval b f (bexsLT t φ) = ∃ x < val b f t, Eval (x :> b) f φ := propext eval_bexsLT
private theorem e_sub (w : Fin k → Semiterm ℒₒᵣ ξ n) (ψ : Semiformula ℒₒᵣ ξ k) : Eval b f (ψ ⇜ w) = Eval (val b f ∘ w) f ψ := propext (eval_substs w ψ)
private theorem e_op {o : Semiformula.Operator ℒₒᵣ k} {v : Fin k → Semiterm ℒₒᵣ ξ n} : Eval b f (o.operator v) = o.val (val b f ∘ v) := propext eval_operator
private theorem e_def {ℌ : ℬ[<, ℒₒᵣ].HierarchySymbol} {v : Fin k → V} {R : (Fin k → V) → Prop} {ψ : ℌ.Semisentence k} [h : ℌ.Defined R ψ] : ψ.val.Evalb v = R v := propext h.iff
private theorem op_eq_v (a b : V) : (Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).val (M := V) ![a, b] = (a = b) := propext (by simp)
private theorem op_lt_v (a b : V) : (Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val (M := V) ![a, b] = (a < b) := propext (by simp)
private theorem op_add_v (a b : V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val (M := V) ![a, b] = a + b := by simp
private theorem op_mul_v (a b : V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val (M := V) ![a, b] = a * b := by simp
private theorem op_zero_v : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val (M := V) ![] = 0 := by simp
private theorem op_one_v : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val (M := V) ![] = 1 := by simp
private theorem op_num_v [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m : Nat) : (Semiterm.Operator.numeral ℒₒᵣ m).val (M := V) ![] = (m : V) := by simp [numeral_eq_natCast]
private theorem fs3 {m : Nat} : (3 : Fin (m + 4)).succ = 4 := rfl
private theorem comp5 {α β : Type*} (g : α → β) (a b c d e : α) : g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
private theorem ex_eq {α : Type*} {a : α} {P : α → Prop} : (∃ x, x = a ∧ P x) = P a := propext exists_eq_left
private theorem ex_and_l {α : Type*} {P : Prop} {Q : α → Prop} : (∃ x : α, P ∧ Q x) = (P ∧ ∃ x, Q x) := propext exists_and_left
private theorem ite_iff {α : Type*} {r a b : α} {P : Prop} [Decidable P] : ((P ∧ r = a) ∨ (¬P ∧ r = b)) ↔ r = if P then a else b := by by_cases hp : P <;> simp [hp]
private theorem ite2_iff {α : Type*} {r a b c : α} {P Q : Prop} [Decidable P] [Decidable Q] :
    ((P ∧ r = a) ∨ (¬P ∧ Q ∧ r = b) ∨ (¬P ∧ ¬Q ∧ r = c)) ↔ r = if P then a else if Q then b else c := by by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
private theorem ite6_num [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x r a₀ a₁ a₂ a₃ a₄ a₅ a₆ : V} :
    ((x = 0 ∧ r = a₀) ∨ (x = 1 ∧ r = a₁) ∨ (x = 2 ∧ r = a₂) ∨ (x = 3 ∧ r = a₃) ∨ (x = 4 ∧ r = a₄) ∨ (x = 5 ∧ r = a₅) ∨
      (¬(x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) ∧ r = a₆)) ↔
      r = if x = 0 then a₀ else if x = 1 then a₁ else if x = 2 then a₂ else if x = 3 then a₃ else if x = 4 then a₄ else if x = 5 then a₅ else a₆ := by
  by_cases h0 : x = 0; · subst h0; simp
  · by_cases h1 : x = 1; · subst h1; simp
    · by_cases h2 : x = 2; · subst h2; simp
      · by_cases h3 : x = 3; · subst h3; simp
        · by_cases h4 : x = 4; · subst h4; simp
          · by_cases h5 : x = 5; · subst h5; simp
            · simp [h0, h1, h2, h3, h4, h5]
private theorem v_mkS {m} {φ : Semisentence ℒₒᵣ n} {hp : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m φ} : (Bounding.HierarchySymbol.Semiformula.mkSigma φ hp).val = φ := Eq.symm rfl
private theorem v_mkP {m} {φ : Semisentence ℒₒᵣ n} {hp : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 m φ} : (Bounding.HierarchySymbol.Semiformula.mkPi φ hp).val = φ := Eq.symm rfl
private theorem bp_zero {z : 𝚺ᴬ₁.Semisentence (k + 1)} {s : 𝚺ᴬ₁.Semisentence (k + 3)} : (PR.Blueprint.mk z s).zero = z := Eq.symm rfl
private theorem bp_succ {z : 𝚺ᴬ₁.Semisentence (k + 1)} {s : 𝚺ᴬ₁.Semisentence (k + 3)} : (PR.Blueprint.mk z s).succ = s := Eq.symm rfl
end EvalEq

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping in
local macro "eval_sigma" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [e_mod, Semiformula.Realize, Semiformula.Evalb,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, bp_zero, bp_succ, v_mkS, v_mkP,
    e_ex, e_all, e_blt, e_xlt,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
    LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    e_sub, e_op, Semiterm.val_bvar, Semiterm.val_operator,
    Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, comp5, Matrix.constant_eq_singleton,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_succ,
    Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_two_eq_three, fs3,
    Matrix.cons_app_two, Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five,
    Matrix.cons_app_six, Matrix.cons_app_seven, Matrix.cons_app_eight,
    op_num_v, op_add_v, op_mul_v, op_zero_v, op_one_v, op_eq_v, op_lt_v,
    numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
    LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq, e_def, ne_eq, ex_and_l, ex_eq] $[$loc]?)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticInput
open PNP.ArithmeticMachine PNP.ArithmeticEvaluator PNP.ArithmeticEvaluationPersistence
open PNP.ArithmeticCorrespondence PNP.BoundedTranslation PNP.ExistentialClockErasure
open PNP.WordCertificates PNP.StandardRoot PNP.LJPropositional
open PNP.TranslationErasure PNP.EqualityTransport PNP.ObjectLogic PNP.ReadingTranslation
open PNP.ArithmeticExecution

section ModelDefs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Model-level (`V ⊧* 𝗜𝚺₁`) transition function for the tokenizer over HFS-encoded states, reading symbol `2` as `true` and any other symbol as `false`. -/
noncomputable def tokNextState (sym st : V) : V :=
  let ph := label st; let n := leftTape st; let cur := head st; let rev := rightTape st
  if ph = 0 then
    if sym = 2 then state 0 (n + 1) 0 0 else state 1 n 0 0
  else if ph = 1 then
    if sym = 2 then state 3 n 0 rev else state 2 n 0 rev
  else if ph = 2 then
    if sym = 2 then state 1 n 0 (1 ∷ rev) else state 1 n 0 (0 ∷ rev)
  else if ph = 3 then
    if sym = 2 then state 4 n 0 rev else state 1 n 0 (2 ∷ rev)
  else if ph = 4 then
    if sym = 2 then state 5 n 0 rev else state 6 0 0 0
  else if ph = 5 then
    if sym = 2 then state 5 n (cur + 1) rev
    else if cur < n then state 1 n 0 ((cur + 3) ∷ rev)
    else state 6 0 0 0
  else state 6 0 0 0

/-- `𝚺ᴬ₁` formula defining the phase-`0` (unary arity prefix) transition of `tokNextState`. -/
def tokPh0Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n, !leftDef n st ∧
    ((sym = 2 ∧ !stateDef st' 0 (n + 1) 0 0) ∨ (sym ≠ 2 ∧ !stateDef st' 1 n 0 0))”

@[simp] private theorem tokPh0Def_eval (st' sym st : V) :
    tokPh0Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 0 (leftTape st + 1) 0 0 else state 1 (leftTape st) 0 0) := by
  unfold tokPh0Def; eval_sigma; apply ite_iff

/-- `𝚺ᴬ₁` formula defining the phase-`1` (leading opcode bit) transition of `tokNextState`. -/
def tokPh1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n rev, !leftDef n st ∧ !rightDef rev st ∧
    ((sym = 2 ∧ !stateDef st' 3 n 0 rev) ∨ (sym ≠ 2 ∧ !stateDef st' 2 n 0 rev))”

@[simp] private theorem tokPh1Def_eval (st' sym st : V) :
    tokPh1Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 3 (leftTape st) 0 (rightTape st) else state 2 (leftTape st) 0 (rightTape st)) := by
  unfold tokPh1Def; eval_sigma; apply ite_iff

/-- `𝚺ᴬ₁` formula defining the phase-`2` (`falsum`/`neg` opcode second bit) transition of `tokNextState`. -/
def tokPh2Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n rev r', !leftDef n st ∧ !rightDef rev st ∧ !stateDef st' 1 n 0 r' ∧
    ((sym = 2 ∧ !adjoinDef r' 1 rev) ∨ (sym ≠ 2 ∧ !adjoinDef r' 0 rev))”

@[simp] private theorem tokPh2Def_eval (st' sym st : V) :
    tokPh2Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 1 (leftTape st) 0 (1 ∷ rightTape st) else state 1 (leftTape st) 0 (0 ∷ rightTape st)) := by
  unfold tokPh2Def; eval_sigma; by_cases hs : sym = 2 <;> simp [hs]

/-- `𝚺ᴬ₁` formula defining the phase-`3` (`conj`/`var` prefix second bit) transition of `tokNextState`. -/
def tokPh3Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n rev, !leftDef n st ∧ !rightDef rev st ∧
    ((sym = 2 ∧ !stateDef st' 4 n 0 rev) ∨
     (sym ≠ 2 ∧ ∃ r', !adjoinDef r' 2 rev ∧ !stateDef st' 1 n 0 r'))”

@[simp] private theorem tokPh3Def_eval (st' sym st : V) :
    tokPh3Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 4 (leftTape st) 0 (rightTape st) else state 1 (leftTape st) 0 (2 ∷ rightTape st)) := by
  unfold tokPh3Def; eval_sigma; apply ite_iff

/-- `𝚺ᴬ₁` formula defining the phase-`4` (third bit of variable prefix `111`) transition of `tokNextState`. -/
def tokPh4Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n rev, !leftDef n st ∧ !rightDef rev st ∧
    ((sym = 2 ∧ !stateDef st' 5 n 0 rev) ∨ (sym ≠ 2 ∧ !stateDef st' 6 0 0 0))”

@[simp] private theorem tokPh4Def_eval (st' sym st : V) :
    tokPh4Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 5 (leftTape st) 0 (rightTape st) else state 6 0 0 0) := by
  unfold tokPh4Def; eval_sigma; apply ite_iff

/-- `𝚺ᴬ₁` formula defining the phase-`5` (unary variable index with bounds check `cur < n`) transition of `tokNextState`. -/
def tokPh5Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ n cur rev, !leftDef n st ∧ !headDef cur st ∧ !rightDef rev st ∧
    ((sym = 2 ∧ !stateDef st' 5 n (cur + 1) rev) ∨
     (sym ≠ 2 ∧ cur < n ∧ ∃ r', !adjoinDef r' (cur + 3) rev ∧ !stateDef st' 1 n 0 r') ∨
     (sym ≠ 2 ∧ ¬cur < n ∧ !stateDef st' 6 0 0 0))”

@[simp] private theorem tokPh5Def_eval (st' sym st : V) :
    tokPh5Def.val.Evalb ![st', sym, st] ↔
      st' = (if sym = 2 then state 5 (leftTape st) (head st + 1) (rightTape st)
        else if head st < leftTape st then state 1 (leftTape st) 0 ((head st + 3) ∷ rightTape st)
        else state 6 0 0 0) := by
  unfold tokPh5Def; eval_sigma; apply ite2_iff

/-- `𝚺ᴬ₁` formula defining the full tokenizer transition `tokNextState`. -/
def tokNextStateDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “st' sym st. ∃ ph, !pi₁Def ph st ∧
    ((ph = 0 ∧ !tokPh0Def st' sym st) ∨
     (ph = 1 ∧ !tokPh1Def st' sym st) ∨
     (ph = 2 ∧ !tokPh2Def st' sym st) ∨
     (ph = 3 ∧ !tokPh3Def st' sym st) ∨
     (ph = 4 ∧ !tokPh4Def st' sym st) ∨
     (ph = 5 ∧ !tokPh5Def st' sym st) ∨
     (¬(ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ ph = 4 ∨ ph = 5) ∧ !stateDef st' 6 0 0 0))”

/-- In any `V ⊧* 𝗜𝚺₁`, `tokNextStateDef` defines the graph of `tokNextState`. -/
@[simp] theorem tokNextStateDef_eval (st' sym st : V) :
    tokNextStateDef.val.Evalb ![st', sym, st] ↔ st' = tokNextState sym st := by
  unfold tokNextStateDef tokNextState label; eval_sigma
  simp only [tokPh0Def_eval, tokPh1Def_eval, tokPh2Def_eval, tokPh3Def_eval, tokPh4Def_eval, tokPh5Def_eval]
  apply ite6_num

/-- Single tape-consuming step of the internalized tokenizer on pair `z = ⟪remainingInput, tokState⟫`, staying fixed once `remainingInput = 0`. -/
noncomputable def tokStepV (z : V) : V :=
  if π₁ z = 0 then z else ⟪sndIdx (π₁ z), tokNextState (fstIdx (π₁ z)) (π₂ z)⟫

/-- `𝚺ᴬ₁` formula defining the graph of `tokStepV`. -/
def tokStepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u z. ∃ v st, !pi₁Def v z ∧ !pi₂Def st z ∧
    ((v = 0 ∧ u = z) ∨
     (v ≠ 0 ∧ ∃ sym v' st', !fstIdxDef sym v ∧ !sndIdxDef v' v ∧
       !tokNextStateDef st' sym st ∧ !pairDef u v' st'))”

/-- In any `V ⊧* 𝗜𝚺₁`, `tokStepDef` defines the graph of `tokStepV`. -/
@[simp] theorem tokStepDef_eval (u z : V) : tokStepDef.val.Evalb ![u, z] ↔ u = tokStepV z := by
  unfold tokStepDef tokStepV; eval_sigma; simp only [tokNextStateDef_eval, ex_and_l, ex_eq]; apply ite_iff

/-- Primitive-recursion blueprint iterating `tokStepDef` from `⟪v₀, state 0 0 0 0⟫`. -/
def tokBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z v₀. ∃ st0, !stateDef st0 0 0 0 0 ∧ !pairDef z v₀ st0”
  succ := .mkSigma “u z i v₀. !tokStepDef u z”

private theorem tokBlueprint_succ_val : tokBlueprint.succ.val = ↑tokStepDef/[#0, #1] := by
  delta tokBlueprint; rw [bp_succ, v_mkS]

/-- Model-level realization of `tokBlueprint` in `V ⊧* 𝗜𝚺₁`. -/
noncomputable def tokConstruction : PR.Construction V tokBlueprint where
  zero := fun v => ⟪v 0, state 0 0 0 0⟫
  succ := fun _ _ z => tokStepV z
  zero_defined := .mk fun _ => by delta tokBlueprint; eval_sigma
  succ_defined := .mk fun _ => by rw [tokBlueprint_succ_val]; eval_sigma; exact tokStepDef_eval _ _

/-- `t`-step iteration of `tokStepV` starting from encoded input list `v₀` and initial tokenizer state `state 0 0 0 0`. -/
noncomputable def tokIter (v₀ t : V) : V := tokConstruction.result ![v₀] t
/-- `𝚺ᴬ₁` formula defining `tokIter` via `tokBlueprint.resultDef`. -/
def tokIterDef : 𝚺ᴬ₁.Semisentence 3 := tokBlueprint.resultDef
instance tokIter_defined : 𝚺ᴬ₁-Function₂[V] (fun t v₀ => tokIter v₀ t) via tokIterDef :=
  .mk fun _ => by simp [tokIterDef, tokConstruction.result_defined_iff]; rfl

/-- Base case `t = 0` of `tokIter`. -/
@[simp] theorem tokIter_zero (v₀ : V) : tokIter v₀ 0 = ⟪v₀, state 0 0 0 0⟫ := by
  simp [tokIter, tokConstruction]
/-- Step equation `t + 1` of `tokIter`. -/
@[simp] theorem tokIter_succ (v₀ t : V) : tokIter v₀ (t + 1) = tokStepV (tokIter v₀ t) := by
  simp [tokIter, tokConstruction]

/-- Final internalized tokenizer state obtained by running `tokIter` for `WordNormalization.length x` steps on `input x`. -/
noncomputable def tokOut (x : V) : V := π₂ (tokIter (input x) (WordNormalization.length x))
/-- `𝚺ᴬ₁` formula defining the graph of `tokOut`. -/
def tokOutDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “st x. ∃ v l z, !inputDef v x ∧ !WordNormalization.lengthDef l x ∧ !tokIterDef z l v ∧ !pi₂Def st z”
/-- In any `V ⊧* 𝗜𝚺₁`, `tokOutDef` defines the graph of `tokOut`. -/
@[simp] theorem tokOutDef_eval (st x : V) : tokOutDef.val.Evalb ![st, x] ↔ st = tokOut x := by
  unfold tokOutDef tokOut; eval_sigma
instance tokOut_defined : 𝚺ᴬ₁-Function₁[V] tokOut via tokOutDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact tokOutDef_eval _ _
instance tokOut_definable : 𝚺ᴬ₁-Function₁[V] tokOut := tokOut_defined.to_definable

/-- Extracted formula arity (`leftTape (tokOut x)`) of an HFS-encoded word `x`. -/
noncomputable def arityHFS (x : V) : V := leftTape (tokOut x)
/-- `𝚺ᴬ₁` formula defining the graph of `arityHFS`. -/
def arityDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n x. ∃ st, !tokOutDef st x ∧ !leftDef n st”
/-- In any `V ⊧* 𝗜𝚺₁`, `arityDef` defines the graph of `arityHFS`. -/
@[simp] theorem arityDef_eval (n x : V) : arityDef.val.Evalb ![n, x] ↔ n = arityHFS x := by
  unfold arityDef arityHFS; eval_sigma
instance arityHFS_defined : 𝚺ᴬ₁-Function₁[V] arityHFS via arityDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact arityDef_eval _ _
instance arityHFS_definable : 𝚺ᴬ₁-Function₁[V] arityHFS := arityHFS_defined.to_definable

/-- Evaluates variable token `tok = idx + 3` against bitset assignment `a`, returning `1` if `idx ∈ a` and `0` otherwise. -/
noncomputable def rpnBit (a tok : V) : V := by
  classical
  exact if ∃ idx ≤ tok, tok = idx + 3 ∧ idx ∈ a then 1 else 0

/-- `𝚺ᴬ₁` formula defining the graph of `rpnBit`. -/
def rpnVarBitDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “bit a tok. ((∃ idx <⁺ tok, tok = idx + 3 ∧ idx ∈ a) ∧ bit = 1) ∨
    ((∀ idx <⁺ tok, tok = idx + 3 → idx ∉ a) ∧ bit = 0)”

/-- In any `V ⊧* 𝗜𝚺₁`, `rpnVarBitDef` defines the graph of `rpnBit`. -/
@[simp] theorem rpnVarBitDef_eval (bit a tok : V) :
    rpnVarBitDef.val.Evalb ![bit, a, tok] ↔ bit = rpnBit a tok := by
  classical
  by_cases h : ∃ idx ≤ tok, tok = idx + 3 ∧ idx ∈ a
  · simp [rpnVarBitDef, rpnBit, h]
  · simp [rpnVarBitDef, rpnBit, h]
    push Not at h
    exact fun _ => h

/-- Model-level RPN stack transition consuming the head token of `ts` against stack `stk` and assignment `a`; returns `⟪0, ⟪0, 0⟫⟫` on stack underflow. -/
noncomputable def rpnBranch (a ts stk : V) : V :=
  let tok := fstIdx ts; let ts' := sndIdx ts
  if tok = 0 then ⟪ts', ⟪1, 0 ∷ stk⟫⟫
  else if tok = 1 then
    if stk = 0 then ⟪0, ⟪0, 0⟫⟫ else ⟪ts', ⟪1, (1 - fstIdx stk) ∷ sndIdx stk⟫⟫
  else if tok = 2 then
    if stk = 0 ∨ sndIdx stk = 0 then ⟪0, ⟪0, 0⟫⟫
    else ⟪ts', ⟪1, (fstIdx stk * fstIdx (sndIdx stk)) ∷ sndIdx (sndIdx stk)⟫⟫
  else ⟪ts', ⟪1, rpnBit a tok ∷ stk⟫⟫

/-- `𝚺ᴬ₁` helper formula constructing the valid RPN configuration `⟪ts', ⟪1, bit ∷ stk⟫⟫`. -/
def rpnPushDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u ts' bit stk. ∃ s' r', !adjoinDef s' bit stk ∧ !pairDef r' 1 s' ∧ !pairDef u ts' r'”

/-- Evaluation characterization of `rpnPushDef` in `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem rpnPushDef_eval (u ts' bit stk : V) :
    rpnPushDef.val.Evalb ![u, ts', bit, stk] ↔ u = ⟪ts', ⟪1, bit ∷ stk⟫⟫ := by
  unfold rpnPushDef; eval_sigma

/-- `𝚺ᴬ₁` helper formula for the non-underflowing conjunction branch (`tok = 2`) of `rpnBranch`. -/
def rpnConjDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u ts' stk. stk ≠ 0 ∧ ∃ b₁ tl b₂ tl₂,
    !fstIdxDef b₁ stk ∧ !sndIdxDef tl stk ∧ tl ≠ 0 ∧
    !fstIdxDef b₂ tl ∧ !sndIdxDef tl₂ tl ∧ !rpnPushDef u ts' (b₁ * b₂) tl₂”

/-- Evaluation characterization of `rpnConjDef` in `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem rpnConjDef_eval (u ts' stk : V) :
    rpnConjDef.val.Evalb ![u, ts', stk] ↔
      stk ≠ 0 ∧ sndIdx stk ≠ 0 ∧ u = ⟪ts', ⟪1, (fstIdx stk * fstIdx (sndIdx stk)) ∷ sndIdx (sndIdx stk)⟫⟫ := by
  unfold rpnConjDef; eval_sigma; simp only [rpnPushDef_eval, and_assoc]

/-- `𝚺ᴬ₁` formula defining the graph of `rpnBranch`. -/
def rpnBranchDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u a ts stk. ∃ tok ts', !fstIdxDef tok ts ∧ !sndIdxDef ts' ts ∧
    ((tok = 0 ∧ !rpnPushDef u ts' 0 stk) ∨
     (tok = 1 ∧ stk = 0 ∧ ∃ r0, !pairDef r0 0 0 ∧ !pairDef u 0 r0) ∨
     (tok = 1 ∧ stk ≠ 0 ∧ ∃ b tl nb, !fstIdxDef b stk ∧ !sndIdxDef tl stk ∧
       !subDef nb 1 b ∧ !rpnPushDef u ts' nb tl) ∨
     (tok = 2 ∧ (stk = 0 ∨ ∃ tl, !sndIdxDef tl stk ∧ tl = 0) ∧ ∃ r0, !pairDef r0 0 0 ∧ !pairDef u 0 r0) ∨
     (tok = 2 ∧ !rpnConjDef u ts' stk) ∨
     (¬(tok = 0 ∨ tok = 1 ∨ tok = 2) ∧ ∃ bit, !rpnVarBitDef bit a tok ∧ !rpnPushDef u ts' bit stk))”

/-- In any `V ⊧* 𝗜𝚺₁`, `rpnBranchDef` defines the graph of `rpnBranch`. -/
@[simp] theorem rpnBranchDef_eval (u a ts stk : V) :
    rpnBranchDef.val.Evalb ![u, a, ts, stk] ↔ u = rpnBranch a ts stk := by
  unfold rpnBranchDef rpnBranch; eval_sigma
  simp only [rpnPushDef_eval, rpnConjDef_eval, rpnVarBitDef_eval, ex_and_l, ex_eq]
  by_cases ht0 : fstIdx ts = 0; · simp [ht0]
  · by_cases ht1 : fstIdx ts = 1
    · by_cases hs0 : stk = 0 <;> simp [ht0, ht1, hs0]
    · by_cases ht2 : fstIdx ts = 2
      · by_cases hs0 : stk = 0
        · simp [ht0, ht1, ht2, hs0]
        · by_cases hs1 : sndIdx stk = 0 <;> simp [ht0, ht1, ht2, hs0, hs1]
      · simp [ht0, ht1, ht2]

/-- Single step of the internalized RPN evaluator on `z = ⟪tokens, ⟪ok, stk⟫⟫`, remaining fixed once `tokens = 0` or `ok = 0`. -/
noncomputable def rpnStepV (a z : V) : V :=
  if π₁ z = 0 ∨ π₁ (π₂ z) = 0 then z
  else rpnBranch a (π₁ z) (π₂ (π₂ z))

/-- `𝚺ᴬ₁` formula defining the graph of `rpnStepV`. -/
def rpnStepDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u a z. ∃ ts r ok stk, !pi₁Def ts z ∧ !pi₂Def r z ∧ !pi₁Def ok r ∧ !pi₂Def stk r ∧
    (((ts = 0 ∨ ok = 0) ∧ u = z) ∨ (ts ≠ 0 ∧ ok ≠ 0 ∧ !rpnBranchDef u a ts stk))”

/-- In any `V ⊧* 𝗜𝚺₁`, `rpnStepDef` defines the graph of `rpnStepV`. -/
@[simp] theorem rpnStepDef_eval (u a z : V) :
    rpnStepDef.val.Evalb ![u, a, z] ↔ u = rpnStepV a z := by
  unfold rpnStepDef rpnStepV; eval_sigma; simp only [rpnBranchDef_eval, ← and_assoc, ← not_or]; apply ite_iff

/-- Primitive-recursion blueprint iterating `rpnStepDef` from `⟪rev₀, ⟪1, 0⟫⟫` with assignment parameter `a`. -/
def rpnBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z rev₀ a. ∃ r, !pairDef r 1 0 ∧ !pairDef z rev₀ r”
  succ := .mkSigma “u z i rev₀ a. !rpnStepDef u a z”

private theorem rpnBlueprint_succ_val : rpnBlueprint.succ.val = ↑rpnStepDef/[#0, #4, #1] := by
  delta rpnBlueprint; rw [bp_succ, v_mkS]

/-- Model-level realization of `rpnBlueprint` in `V ⊧* 𝗜𝚺₁`. -/
noncomputable def rpnConstruction : PR.Construction V rpnBlueprint where
  zero := fun v => ⟪v 0, ⟪1, 0⟫⟫
  succ := fun v _ z => rpnStepV (v 1) z
  zero_defined := .mk fun _ => by delta rpnBlueprint; eval_sigma
  succ_defined := .mk fun _ => by rw [rpnBlueprint_succ_val]; eval_sigma; exact rpnStepDef_eval _ _ _

/-- `t`-step iteration of `rpnStepV a` starting from reversed token list `rev₀` and empty valid stack `⟪1, 0⟫`. -/
noncomputable def rpnIter (rev₀ a t : V) : V := rpnConstruction.result ![rev₀, a] t
/-- `𝚺ᴬ₁` formula defining `rpnIter` via `rpnBlueprint.resultDef`. -/
def rpnIterDef : 𝚺ᴬ₁.Semisentence 4 := rpnBlueprint.resultDef
instance rpnIter_defined : 𝚺ᴬ₁-Function₃[V] (fun t rev₀ a => rpnIter rev₀ a t) via rpnIterDef :=
  .mk fun _ => by simp [rpnIterDef, rpnConstruction.result_defined_iff]; rfl

/-- Base case `t = 0` of `rpnIter`. -/
@[simp] theorem rpnIter_zero (rev₀ a : V) : rpnIter rev₀ a 0 = ⟪rev₀, ⟪1, 0⟫⟫ := by
  simp [rpnIter, rpnConstruction]
/-- Step equation `t + 1` of `rpnIter`. -/
@[simp] theorem rpnIter_succ (rev₀ a t : V) : rpnIter rev₀ a (t + 1) = rpnStepV a (rpnIter rev₀ a t) := by
  simp [rpnIter, rpnConstruction]

/-- Final `(ok, stk)` pair produced by running `rpnIter` over the reversed token list `rightTape st` under assignment `a`. -/
noncomputable def rpnOut (st a : V) : V :=
  π₂ (rpnIter (rightTape st) a (len (rightTape st)))

/-- `𝚺ᴬ₁` formula defining the graph of `rpnOut`. -/
def rpnOutDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r st a. ∃ rev k rz, !rightDef rev st ∧ !lenDef k rev ∧ !rpnIterDef rz k rev a ∧ !pi₂Def r rz”

/-- In any `V ⊧* 𝗜𝚺₁`, `rpnOutDef` defines the graph of `rpnOut`. -/
@[simp] theorem rpnOutDef_eval (r st a : V) :
    rpnOutDef.val.Evalb ![r, st, a] ↔ r = rpnOut st a := by
  unfold rpnOutDef rpnOut; eval_sigma

instance rpnOut_defined : 𝚺ᴬ₁-Function₂[V] rpnOut via rpnOutDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact rpnOutDef_eval _ _ _
instance rpnOut_definable : 𝚺ᴬ₁-Function₂[V] rpnOut := rpnOut_defined.to_definable

/-- Internalized formula evaluation on HFS word `x` and assignment `a`: returns `0` (`none`), `1` (`some false`), or `2` (`some true`). -/
noncomputable def evalFormulaHFS (x a : V) : V := by
  classical
  let st := tokOut x
  let r := rpnOut st a
  let stk := π₂ r
  exact if label st = 1 ∧ π₁ r = 1 ∧ stk ≠ 0 ∧ sndIdx stk = 0 ∧ fstIdx stk < 2
    then fstIdx stk + 1 else 0

/-- Extracts the top stack bit of an RPN output `r`, returning sentinel `2` if the stack is empty. -/
noncomputable def rpnHeadCode (r : V) : V :=
  if π₂ r = 0 then 2 else fstIdx (π₂ r)

/-- `𝚺ᴬ₁` helper formula unpacking `(ok, headCode, tail)` from an RPN output pair `r`. -/
def rpnUnpackDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “ok hd tl r. ∃ stk, !pi₁Def ok r ∧ !pi₂Def stk r ∧ !sndIdxDef tl stk ∧
    ((stk = 0 ∧ hd = 2) ∨ (stk ≠ 0 ∧ !fstIdxDef hd stk))”

@[simp] private theorem rpnUnpackDef_eval (ok hd tl r : V) :
    rpnUnpackDef.val.Evalb ![ok, hd, tl, r] ↔
      ok = π₁ r ∧ hd = rpnHeadCode r ∧ tl = sndIdx (π₂ r) := by
  unfold rpnUnpackDef rpnHeadCode; eval_sigma; simp only [ite_iff]; exact and_congr_right fun _ => and_comm

/-- `𝚺ᴬ₁` formula defining the graph of `evalFormulaHFS`. -/
def evalFormulaDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z x a. ∃ st ph r, !tokOutDef st x ∧ !pi₁Def ph st ∧ !rpnOutDef r st a ∧
    ∃ ok hd tl, !rpnUnpackDef ok hd tl r ∧
      ((ph = 1 ∧ ok = 1 ∧ tl = 0 ∧ hd < 2 ∧ z = hd + 1) ∨
       (¬(ph = 1 ∧ ok = 1 ∧ tl = 0 ∧ hd < 2) ∧ z = 0))”

/-- In any `V ⊧* 𝗜𝚺₁`, `evalFormulaDef` defines the graph of `evalFormulaHFS`. -/
@[simp] theorem evalFormulaDef_eval (z x a : V) :
    evalFormulaDef.val.Evalb ![z, x, a] ↔ z = evalFormulaHFS x a := by
  classical
  unfold evalFormulaDef evalFormulaHFS label; eval_sigma
  simp only [rpnUnpackDef_eval, ex_and_l, ex_eq, ← and_assoc, ite_iff]
  by_cases hs : π₂ (rpnOut (tokOut x) a) = 0
  · simp [rpnHeadCode, hs]
  · simp [rpnHeadCode, hs, and_assoc]

instance evalFormulaHFS_defined : 𝚺ᴬ₁-Function₂[V] evalFormulaHFS via evalFormulaDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact evalFormulaDef_eval _ _ _
instance evalFormulaHFS_definable : 𝚺ᴬ₁-Function₂[V] evalFormulaHFS := evalFormulaHFS_defined.to_definable

/-- Every value of `evalFormulaHFS x a` lies in `{0, 1, 2}`. -/
theorem evalFormulaHFS_range (x a : V) :
    evalFormulaHFS x a = 0 ∨ evalFormulaHFS x a = 1 ∨ evalFormulaHFS x a = 2 := by
  classical
  dsimp only [evalFormulaHFS]
  split_ifs with h
  · rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h.2.2.2.2) with h0 | h1
    · exact Or.inr (Or.inl (by simp [h0]))
    · exact Or.inr (Or.inr (by simp [h1, one_add_one_eq_two]))
  · exact Or.inl rfl

/-- `tokOut` is invariant under HFS word normalization `norm`. -/
@[simp] theorem tokOut_norm (x : V) : tokOut (norm x) = tokOut x := by
  simp [tokOut, WordNormalization.length]
/-- `arityHFS` is invariant under HFS word normalization `norm`. -/
@[simp] theorem arityHFS_norm (x : V) : arityHFS (norm x) = arityHFS x := by simp [arityHFS]
/-- `evalFormulaHFS` is invariant under HFS word normalization `norm`. -/
@[simp] theorem evalFormulaHFS_norm (x a : V) : evalFormulaHFS (norm x) a = evalFormulaHFS x a := by
  simp [evalFormulaHFS]

end ModelDefs

/-- `𝚺ᴬ₁` definition of SAT membership: there exists `a < 2 ^ arityHFS x` with `evalFormulaHFS x a = 2`. -/
def satWordPos : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n p, !arityDef n x ∧ !expDef p n ∧ ∃ a < p, !evalFormulaDef 2 x a”

/-- `𝚺ᴬ₁` definition of SAT non-membership: for all `a < 2 ^ arityHFS x`, `evalFormulaHFS x a < 2`. -/
def satWordNeg : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n p, !arityDef n x ∧ !expDef p n ∧ ∀ a < p, ∃ v < 2, !evalFormulaDef v x a”

/-- Primary `ℒₒᵣ` semisentence representing `satWord`, taken to be `satWordPos.val`. -/
def satWordDef : ArithmeticSemisentence 1 := satWordPos.val

/-- Dual `𝚷ᴬ₁` form `¬satWordNeg` witnessing that `satWordDef` is `Δ₁` in `𝗜𝚺₁`. -/
def satWordPi : 𝚷ᴬ₁.Semisentence 1 := .mkPi “x. ¬!satWordNeg.val x”

section ModelProps
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Semantic evaluation of `satWordPos` in any `V ⊧* 𝗜𝚺₁`. -/
theorem satWordPos_eval (x : V) :
    satWordPos.val.Evalb ![x] ↔ ∃ a < Exp.exp (arityHFS x), evalFormulaHFS x a = 2 := by
  unfold satWordPos; eval_sigma; exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Semantic evaluation of `satWordDef` in any `V ⊧* 𝗜𝚺₁`. -/
theorem satWordDef_eval (x : V) :
    satWordDef.Evalb ![x] ↔ ∃ a < Exp.exp (arityHFS x), evalFormulaHFS x a = 2 :=
  satWordPos_eval x

/-- In any `V ⊧* 𝗜𝚺₁`, `satWordNeg` evaluates to the exact negation of `satWordDef`. -/
@[simp] theorem satWordNeg_eval (x : V) :
    satWordNeg.val.Evalb ![x] ↔ ¬satWordDef.Evalb ![x] := by
  rw [satWordDef_eval]
  have hneg : satWordNeg.val.Evalb ![x] ↔
      ∀ a < Exp.exp (arityHFS x), evalFormulaHFS x a < 2 := by
    unfold satWordNeg; eval_sigma
    exact forall_congr' fun a => imp_congr_right fun _ => ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨_, h, rfl⟩⟩
  rw [hneg]
  constructor
  · rintro h ⟨a, ha, h2⟩
    have hlt := h a ha; rw [h2] at hlt; norm_num at hlt
  · intro hn a ha
    rcases evalFormulaHFS_range x a with h0 | h1 | h2
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · exact False.elim (hn ⟨a, ha, h2⟩)

/-- In any `V ⊧* 𝗜𝚺₁`, `satWordDef` is invariant under `norm`. -/
@[simp] theorem satWordDef_norm (x : V) :
    satWordDef.Evalb ![norm x] ↔ satWordDef.Evalb ![x] := by
  simp [satWordDef_eval]

end ModelProps

private theorem iff_of_models {T : Theory ℒₒᵣ} [𝗘𝗤 ℒₒᵣ ⪯ T] {A B : ArithmeticSemisentence 1}
    (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : M), A.Evalb ![x] ↔ B.Evalb ![x]) :
    T ⊢ ∀¹ (A 🡘 B) := by
  apply complete.{0} T _; intro M _ _; eval_sigma; exact h (M := M)

private theorem sound_iff {T : Theory ℒₒᵣ} {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]
    {A B : ArithmeticSemisentence 1} (h : T ⊢ ∀¹ (A 🡘 B)) (x : M) : A.Evalb ![x] ↔ B.Evalb ![x] := by
  have hs := Theory.Proof.sound h (inferInstance : M↓[ℒₒᵣ] ⊧* T); eval_sigma at hs; exact hs x

/-- `𝗜𝚺₁` proves that `satWordDef` is equivalent to both its `𝚺ᴬ₁` form `satWordPos` and its `𝚷ᴬ₁` form `satWordPi`. -/
theorem isigma1_satWord_delta1 : 𝗜𝚺₁ ⊢ ∀¹
    ((satWordDef 🡘 satWordPos.val) ⋏ (satWordDef 🡘 satWordPi.val)) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : M),
      (satWordDef.Evalb ![x] ↔ satWordPos.val.Evalb ![x]) ∧ (satWordDef.Evalb ![x] ↔ ¬satWordNeg.val.Evalb ![x]) :=
    fun x => ⟨Iff.rfl, by rw [satWordNeg_eval, not_not]⟩
  rw [satWordPi, v_mkP]
  generalize satWordDef = D at hm ⊢; generalize satWordPos.val = P at hm ⊢; generalize satWordNeg.val = N at hm ⊢
  apply complete.{0} 𝗜𝚺₁ _; intro M _ _; eval_sigma; exact hm (M := M)

/-- `Peano` proves the `Δ₁` equivalence of `satWordDef` with `satWordPos` and `satWordPi`. -/
theorem pa_satWord_delta1 : Peano ⊢ ∀¹
    ((satWordDef 🡘 satWordPos.val) ⋏ (satWordDef 🡘 satWordPi.val)) :=
  Entailment.WeakerThan.pbl isigma1_satWord_delta1

/-- `Peano` proves `normalizationInvariant satWordDef`. -/
theorem pa_satWord_normalization : Peano ⊢ normalizationInvariant satWordDef := by
  apply complete.{0} Peano _; intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.constant_eq_singleton]

/-! ### Standard `Nat` Correspondence of `tokOut`, `evalFormulaHFS`, and `satWordDef` -/

private noncomputable def encodeTokState (st : TokState) : Nat :=
  state st.1 st.2.1 st.2.2.1 (Encodable.encode st.2.2.2)

private theorem tokIter_nat_eq (v₀ k : Nat) :
    tokIter (V := Nat) v₀ k = tokStepV^[k] (⟪v₀, state 0 0 0 0⟫ : Nat) := by
  induction k with
  | zero => simp
  | succ k ih => rw [tokIter_succ, ih, Function.iterate_succ_apply']

private theorem tokStepV_cons (b : Bool) (bs : Word) (st : TokState) :
    tokStepV (V := Nat) ⟪Encodable.encode ((b :: bs).map some), encodeTokState st⟫ =
      ⟪Encodable.encode (bs.map some), encodeTokState (tokStep st b)⟫ := by
  rcases st with ⟨ph, n, cur, rev⟩
  have hcons : (Encodable.encode ((b :: bs).map some) : Nat) =
      ((if b then 2 else 1) ∷ Encodable.encode (bs.map some) : Nat) := by
    rw [List.map_cons, encode_list_cons]; cases b <;> rfl
  have hne : ((if b then 2 else 1) ∷ Encodable.encode (bs.map some) : Nat) ≠ 0 := by simp
  have hfst : fstIdx (((if b then 2 else 1) ∷ Encodable.encode (bs.map some)) : Nat) =
      if b then 2 else 1 := by simp
  have hsnd : sndIdx (((if b then 2 else 1) ∷ Encodable.encode (bs.map some)) : Nat) =
      Encodable.encode (bs.map some) := by simp
  have hadj (t : Nat) : (Encodable.encode (t :: rev) : Nat) = (t ∷ Encodable.encode rev : Nat) := by
    simpa using encode_list_cons t rev
  rw [hcons]
  dsimp only [tokStepV, tokNextState, encodeTokState]
  simp only [pi₁_pair, pi₂_pair, state_label, state_left, state_head, state_right,
    hne, ↓reduceIte, hfst, hsnd, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  match ph with
  | 0 | 1 | 2 | 3 | 4 =>
      cases b <;> simp [tokStep, encodeTokState, hadj, encode_list_nil]
  | 5 =>
      cases b with
      | true => simp [tokStep, encodeTokState]
      | false =>
          by_cases hc : cur < n <;> simp [tokStep, encodeTokState, hc, hadj, encode_list_nil]
  | k + 6 =>
      have hk (j) (hj : decide (j ≤ 5) = true) : (k + 6 : Nat) ≠ j := by have := of_decide_eq_true hj; omega
      simp [tokStep, encodeTokState, hk 0 rfl, hk 1 rfl, hk 2 rfl, hk 3 rfl, hk 4 rfl, hk 5 rfl, encode_list_nil]

private theorem tokStepV_iterate (bs : Word) (st : TokState) :
    (tokStepV (V := Nat))^[bs.length] ⟪Encodable.encode (bs.map some), encodeTokState st⟫ =
      ⟪0, encodeTokState (bs.foldl tokStep st)⟫ := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
      rw [List.length_cons, Function.iterate_succ_apply, tokStepV_cons, ih]
      rfl

/-- On standard `Nat`, `tokOut (encodeWord xs)` equals the HFS encoding of `tokenize xs`. -/
theorem tokOut_encodeWord (xs : Word) :
    tokOut (V := Nat) (encodeWord xs) = encodeTokState (tokenize xs) := by
  have hi : input (encodeWord xs : Nat) = Encodable.encode (xs.map some) := input_encodeWord xs
  have hl : WordNormalization.length (encodeWord xs : Nat) = xs.length := by
    simp [length_encodeWord]
  have h0 : (state 0 0 0 0 : Nat) = encodeTokState (0, (0, (0, []))) := rfl
  rw [tokOut, hi, hl, tokIter_nat_eq, h0, tokStepV_iterate, pi₂_pair]; rfl

/-- On standard `Nat`, `arityHFS (encodeWord xs)` equals `(tokenize xs).2.1`. -/
theorem arityHFS_encodeWord (xs : Word) :
    arityHFS (V := Nat) (encodeWord xs) = (tokenize xs).2.1 := by
  simp [arityHFS, tokOut_encodeWord, encodeTokState]

private def encodeBoolStk (stk : List Bool) : Nat :=
  Encodable.encode (stk.map fun b => if b then (1 : Nat) else 0)

private theorem rpnIter_nat_eq (rev₀ a k : Nat) :
    rpnIter (V := Nat) rev₀ a k = (rpnStepV a)^[k] (⟪rev₀, ⟪1, 0⟫⟫ : Nat) := by
  induction k with
  | zero => simp
  | succ k ih => rw [rpnIter_succ, ih, Function.iterate_succ_apply']

private theorem rpnStepV_zero_ok (a : Nat) :
    rpnStepV (V := Nat) a ⟪0, ⟪0, 0⟫⟫ = ⟪0, ⟪0, 0⟫⟫ := by simp [rpnStepV]

private theorem rpnStepV_iterate_zero (a k : Nat) :
    (rpnStepV (V := Nat) a)^[k] ⟪0, ⟪0, 0⟫⟫ = ⟪0, ⟪0, 0⟫⟫ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, rpnStepV_zero_ok, ih]

private theorem rpnStepV_cons (a t : Nat) (ts : List Nat) (stk : List Bool) :
    rpnStepV (V := Nat) a ⟪Encodable.encode (t :: ts), ⟪1, encodeBoolStk stk⟫⟫ =
      let r := rpnStep a (true, stk) t
      if r.1 then ⟪Encodable.encode ts, ⟪1, encodeBoolStk r.2⟫⟫ else ⟪0, ⟪0, 0⟫⟫ := by
  have hts : (Encodable.encode (t :: ts) : Nat) = (t ∷ Encodable.encode ts : Nat) := by
    simpa using encode_list_cons t ts
  have hne : (t ∷ Encodable.encode ts : Nat) ≠ 0 := by simp
  have hpush (b : Bool) (tl : List Bool) :
      encodeBoolStk (b :: tl) = ((if b then 1 else 0) ∷ encodeBoolStk tl : Nat) := by
    dsimp only [encodeBoolStk]; rw [List.map_cons, encode_list_cons]; simp
  rw [hts]
  dsimp only [rpnStepV, rpnBranch]
  simp only [pi₁_pair, pi₂_pair, hne, One.one, Nat.one_ne_zero, or_self, ↓reduceIte,
    fstIdx_adjoin, sndIdx_adjoin, OfNat.ofNat, Zero.zero, natCast_nat]
  match t with
  | 0 => simp [rpnStep, hpush]
  | 1 =>
      rcases stk with _ | ⟨b, tl⟩
      · simp [rpnStep, encodeBoolStk]
      · rw [hpush b tl]; cases b <;> simp [rpnStep, hpush]
  | 2 =>
      rcases stk with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩
      · simp [rpnStep, encodeBoolStk]
      · rw [hpush b₁ []]; simp [rpnStep, encodeBoolStk]
      · rw [hpush b₁ (b₂ :: tl), hpush b₂ tl]
        cases b₁ <;> cases b₂ <;> simp [rpnStep, hpush]
  | k + 3 =>
      have hk (j) (hj : decide (j ≤ 2) = true) : (k + 3 : Nat) ≠ j := by have := of_decide_eq_true hj; omega
      have hk0 := hk 0 rfl; have hk1 := hk 1 rfl; have hk2 := hk 2 rfl
      have hbit : rpnBit (V := Nat) a (k + 3) = if a.testBit k then 1 else 0 := by
        dsimp only [rpnBit]
        cases ht : a.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1
          · obtain ⟨idx, _, h, hm⟩ := h1
            obtain rfl : idx = k := by omega
            have ht' : a.testBit idx = true := by
              simpa [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq] using hm
            simp [ht] at ht'
          · rfl
        · simp only [↓reduceIte]
          split_ifs with h1
          · rfl
          · exact False.elim (h1 ⟨k, by simp, rfl, by
              simpa [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq] using ht⟩)
      simp [rpnStep, hk0, hk1, hk2, hpush, hbit]

private theorem rpn_false_fst (a : Nat) (ts : List Nat) (s : List Bool) :
    (ts.foldl (rpnStep a) (false, s)).1 = false := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simpa [rpnStep] using ih []

private theorem rpnStepV_iterate (a : Nat) (ts : List Nat) (stk : List Bool) :
    (rpnStepV (V := Nat) a)^[ts.length] ⟪Encodable.encode ts, ⟪1, encodeBoolStk stk⟫⟫ =
      let r := ts.foldl (rpnStep a) (true, stk)
      if r.1 then ⟪0, ⟪1, encodeBoolStk r.2⟫⟫ else ⟪0, ⟪0, 0⟫⟫ := by
  induction ts generalizing stk with
  | nil => rfl
  | cons t ts ih =>
      rw [List.length_cons, Function.iterate_succ_apply, rpnStepV_cons]
      rcases hr : rpnStep a (true, stk) t with ⟨ok, stk'⟩
      simp only [List.foldl_cons, hr]
      cases ok with
      | false => simp [rpnStepV_iterate_zero, rpn_false_fst]
      | true => simpa using ih stk'

/-- On standard `Nat`, `evalFormulaHFS (encodeWord xs) a` equals `Encodable.encode (evalFormulaNat xs a)`. -/
theorem evalFormulaHFS_encodeWord (xs : Word) (a : Nat) :
    evalFormulaHFS (V := Nat) (encodeWord xs) a = Encodable.encode (evalFormulaNat xs a) := by
  have htok := tokOut_encodeWord xs
  have hlen : len (Encodable.encode (tokenize xs).2.2.2 : Nat) = (tokenize xs).2.2.2.length :=
    len_encode_list _
  have hrpn := rpnStepV_iterate a (tokenize xs).2.2.2 []
  have hpush (b : Bool) (tl : List Bool) :
      encodeBoolStk (b :: tl) = ((if b then 1 else 0) ∷ encodeBoolStk tl : Nat) := by
    dsimp only [encodeBoolStk]; rw [List.map_cons, encode_list_cons]; simp
  have hnil : encodeBoolStk [] = 0 := rfl
  dsimp only [evalFormulaHFS, rpnOut, evalFormulaNat]
  rw [htok]
  simp only [encodeTokState, state_label, state_right, hlen, rpnIter_nat_eq]
  by_cases hph : (tokenize xs).1 = 1
  · rw [← hnil, hrpn]
    rcases hr : (tokenize xs).2.2.2.foldl (rpnStep a) (true, []) with ⟨ok, stk⟩
    dsimp only
    cases ok with
    | false => simp [hph, hnil]
    | true =>
        rcases stk with _ | ⟨b, _ | ⟨b₂, tl⟩⟩
        · simp [hph, hnil]
        · cases b <;> simp [hph, hpush, hnil, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
        · simp [hph, hpush, hnil, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  · simp [hph]

/-- Standard-model agreement: `satWordDef` holds at `encodeWord xs` iff `satWord xs = true`. -/
@[simp] theorem satWordDef_encodeWord (xs : Word) :
    satWordDef.Evalb (M := Nat) ![encodeWord xs] ↔ satWord xs = true := by
  rw [← satWordRPN_eq_satWord, satWordDef_eval, arityHFS_encodeWord, exp_nat_eq_two_pow]
  simp only [satWordRPN, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, ha, h2⟩
    have hev : evalFormulaNat xs a = some true := by
      have h := (evalFormulaHFS_encodeWord xs a).symm.trans h2
      rcases hv : evalFormulaNat xs a with _ | b
      · simp [hv] at h
      · cases b <;> simp [hv] at h; rfl
    have hph : (tokenize xs).1 = 1 := by
      dsimp only [evalFormulaNat] at hev
      split at hev <;> simp_all
    exact ⟨hph, a, ha, hev⟩
  · rintro ⟨hph, a, ha, hev⟩
    exact ⟨a, ha, by rw [evalFormulaHFS_encodeWord, hev]; rfl⟩

/-- Standard-model agreement at `encodeWordNat xs`. -/
@[simp] theorem satWordDef_encodeWordNat (xs : Word) :
    satWordDef.Evalb (M := Nat) ![encodeWordNat xs] ↔ satWord xs = true := by
  rw [encodeWordNat_eq]; exact satWordDef_encodeWord xs

/-- On standard `Nat`, `norm m` equals `encodeWord (wordUnrank (wordRankHFS m))`. -/
theorem norm_nat_eq_encodeWord (m : Nat) :
    norm (m : Nat) = encodeWord (V := Nat) (wordUnrank (wordRankHFS (V := Nat) m)) := by
  have h1 := wordUnrankHFS_wordRankHFS (V := Nat) m
  have h2 := wordUnrankHFS_nat (wordRankHFS (V := Nat) m)
  rw [← h1, h2, encodeWordNat_eq]

/-- On arbitrary `m : Nat`, `satWordDef` holds iff `satWord` accepts the normalized word `wordUnrank (wordRankHFS m)`. -/
theorem satWordDef_nat (m : Nat) :
    satWordDef.Evalb (M := Nat) ![m] ↔
      satWord (wordUnrank (wordRankHFS (V := Nat) m)) = true := by
  rw [← satWordDef_norm, norm_nat_eq_encodeWord, satWordDef_encodeWord]

/-! ## Section 3: Represented SAT Certificate, `PrenexBounded` Π₁ Syntax, Adequacy & Stability Equivalences -/

/-- Represented evaluator certificate over packed candidates `w = ⟪e, ⟪c, k⟫⟫`
with supplied polynomial word-length clock `c * (length x + 1)^k`. -/
def satCertRaw : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate relation satWordDef

/-- `𝚺ᴬ₁` formula defining the output `z = evaluate (program w) x (clock w x)` of packed candidate `w` on `x`. -/
def satEvalRunDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z w x. ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧ !evaluateDef.val z e x t”

@[simp] private theorem satEvalRunDef_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (z w x : V) :
    satEvalRunDef.val.Evalb ![z, w, x] ↔ z = evaluate (program w) x (clock w x) := by
  unfold satEvalRunDef; eval_sigma

/-- `𝚷ᴬ₁` reformulation of `satCertRaw` asserting that every run output `z` agrees with `satWordDef` via `satWordNeg`/`satWordPos`. -/
def satCertPi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x z, ¬!satEvalRunDef.val z w x ∨
    ((z = 2 ∧ ¬!satWordNeg.val x) ∨ (z = 1 ∧ ¬!satWordPos.val x))”

private theorem bounded_of_closure {ξ : Type*} {n : Nat} {A : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Closure A) : Bounded A := by
  induction h with
  | verum | falsum | rel | nrel => exact .matrix (by simp)
  | and _ _ ihA ihB => exact .and ihA ihB
  | or _ _ ihA ihB => exact .or ihA ihB
  | ball hR ht _ ih =>
      subst hR; obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht; exact Bounded.ball (t := t) ih
  | bexs hR ht _ ih =>
      subst hR; obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht; exact Bounded.bex (t := t) ih

/-- Existence (by `ISigma1.exists_matrix_provable_pi`) of a bounded semisentence `A` such that `𝗜𝚺₁ ⊢ ∀¹ (satCertPi 🡘 ∀¹ A)`. -/
theorem exists_sat_bounded_matrix : ∃ A : ℬ[<, ℒₒᵣ].Semisentence 2,
    𝗜𝚺₁ ⊢ ∀¹ (satCertPi.val 🡘 ∀¹ A.val) :=
  ISigma1.exists_matrix_provable_pi satCertPi.pi_prop

/-- Chosen bounded (`ℬ[<, ℒₒᵣ]`) matrix witnessing `exists_sat_bounded_matrix`. -/
noncomputable def satBoundedSemisentence : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  Classical.choose exists_sat_bounded_matrix

/-- Underlying `ArithmeticSemisentence 2` of `satBoundedSemisentence`. -/
noncomputable def satBoundedMatrix : ArithmeticSemisentence 2 :=
  satBoundedSemisentence.val

/-- Literal `PrenexBounded` Π₁ SAT certificate preserving `w = ⟪e, ⟪c, k⟫⟫`. -/
noncomputable def satCert : ArithmeticSemisentence 1 := ∀¹ satBoundedMatrix

/-- Arithmetic `Σ₂` sentence `∃¹ satCert` asserting that some packed polynomial-clocked candidate decides `satWord`. -/
noncomputable def satExists : ArithmeticSentence := ∃¹ satCert

/-- `satBoundedMatrix` satisfies the `BoundedTranslation.Bounded` syntactic fragment. -/
theorem satBoundedMatrix_supported : Bounded satBoundedMatrix :=
  bounded_of_closure satBoundedSemisentence.bounded

/-- `satCert` lies in the `BoundedTranslation.PrenexBounded` fragment (universal closure of a bounded matrix). -/
theorem satCert_supported : PrenexBounded satCert :=
  .universal (.matrix satBoundedMatrix_supported)

/-- `satCert` belongs to the arithmetic hierarchy class `𝚷₁`. -/
theorem satCert_pi1 : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 satCert :=
  .all (.bounded _ _ _ satBoundedSemisentence.bounded)

/-- `𝗜𝚺₁` proves that the raw evaluator certificate `satCertRaw` and the `PrenexBounded` `Π₁` certificate `satCert` are equivalent for every `w`. -/
theorem isigma1_satCert_equiv : 𝗜𝚺₁ ⊢ ∀¹ (satCertRaw 🡘 satCert) :=
  iff_of_models fun {M} _ _ w => by
    have hpi : 𝗜𝚺₁ ⊢ ∀¹ (satCertPi.val 🡘 satCert) := Classical.choose_spec exists_sat_bounded_matrix
    rw [← sound_iff hpi w]
    have hpi_eval : satCertPi.val.Evalb ![w] ↔
        ∀ x : M, (evaluate (program w) x (clock w x) = 2 ∧ satWordDef.Evalb ![x]) ∨
          (evaluate (program w) x (clock w x) = 1 ∧ ¬satWordDef.Evalb ![x]) := by
      have hE := satEvalRunDef_eval (V := M) (w := w)
      have hN := satWordNeg_eval (V := M)
      have hP : ∀ x : M, satWordPos.val.Evalb ![x] ↔ satWordDef.Evalb ![x] := fun _ => Iff.rfl
      rw [satCertPi, v_mkP]
      generalize satEvalRunDef.val = E at hE ⊢; generalize satWordNeg.val = N at hN ⊢
      generalize satWordPos.val = P at hP ⊢
      eval_sigma; simp only [hE, hN, hP, or_iff_not_imp_left, not_not]
      exact forall_congr' fun x => ⟨fun h => h _ rfl, fun h z hz => hz ▸ h⟩
    have hraw_eval : satCertRaw.Evalb ![w] ↔
        ∀ x : M, (satWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 2) ∧
          (¬satWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 1) := by
      simp only [satCertRaw, certificate_eval, relation_eval, one_add_one_eq_two,
        show (1 : M) < 2 by norm_num, show (0 : M) < 2 by norm_num, true_and, zero_add]
    rw [hraw_eval, hpi_eval]
    exact forall_congr' fun x => by by_cases hsat : satWordDef.Evalb ![x] <;> simp [hsat]

/-- `Peano` proves `∀¹ (satCertRaw 🡘 satCert)`. -/
theorem pa_satCert_equiv : Peano ⊢ ∀¹ (satCertRaw 🡘 satCert) :=
  Entailment.WeakerThan.pbl isigma1_satCert_equiv

/-- `Peano` proves `(∃¹ satCertRaw) 🡘 satExists`. -/
theorem pa_satExists_equiv : Peano ⊢ (∃¹ satCertRaw) 🡘 satExists := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (w : M),
      satCertRaw.Evalb ![w] ↔ satCert.Evalb ![w] := sound_iff pa_satCert_equiv
  rw [satExists]; generalize satCertRaw = R at hm ⊢; generalize satCert = C at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact exists_congr (hm (M := M))

/-- For each numeral `w : Nat`, `Peano` proves `satCertRaw/[↑w] 🡘 satCert/[↑w]`. -/
theorem pa_satCert_instance_equiv (w : Nat) : Peano ⊢
    satCertRaw/[(↑w : ClosedTerm ℒₒᵣ)] 🡘 satCert/[(↑w : ClosedTerm ℒₒᵣ)] := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      satCertRaw.Evalb ![((w : Nat) : M)] ↔ satCert.Evalb ![((w : Nat) : M)] := fun {M} _ _ => sound_iff pa_satCert_equiv _
  generalize satCertRaw = R at hm ⊢; generalize satCert = C at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

/-- Bijective dyadic presentation of the SAT solver certificate quantifying over word ranks `r` via `wordUnrankHFS`. -/
def dyadicSatCert : ArithmeticSemisentence 1 :=
  “w. ∀ r, ∃ y, !wordUnrankHFSDef.val y r ∧
    ((!satWordDef y → !relation w y 1) ∧ (¬!satWordDef y → !relation w y 0))”

/-- `Peano` proves equivalence between `satCert` and the word-guarded certificate `guardedCertificate relation satWordDef`. -/
theorem pa_satCert_guarded : Peano ⊢
    ∀¹ (satCert 🡘 guardedCertificate relation satWordDef) :=
  iff_of_models fun w => by
    have hgs := sound_iff (pa_guarded_certificate relation satWordDef pa_satWord_normalization) w
    eval_sigma at hgs
    rw [← sound_iff pa_satCert_equiv w, ← hgs]; simp [satCertRaw]

/-- `Peano` proves equivalence between `satCert` and the bijective rank-quantified certificate `dyadicSatCert`. -/
theorem pa_satCert_dyadic : Peano ⊢ ∀¹ (satCert 🡘 dyadicSatCert) :=
  iff_of_models fun w => by
    rw [sound_iff pa_satCert_guarded w, guardedCertificate_eval, dyadicSatCert]
    generalize satWordDef = SW; generalize relation = Rel; eval_sigma
    refine ⟨fun h r => h (wordUnrankHFS r) (wordUnrankHFS_word r), fun h x hx => ?_⟩
    have hxr : wordUnrankHFS (wordRankHFS x) = x := by simp [norm_of_word hx]
    simpa [hxr] using h (wordRankHFS x)

/-- Standard-model semantics of `satCertRaw` at `w : Nat`: `CodedClockedFamily.run w` agrees with `satWord` on every binary word `xs`. -/
theorem satCertRaw_nat_iff (w : Nat) :
    satCertRaw.Evalb (M := Nat) ![w] ↔
      ∀ xs : Word, PNP.CodedClockedFamily.run w xs = some (satWord xs) := by
  simp only [satCertRaw, certificate_eval]
  constructor
  · intro h xs
    rcases hs : satWord xs with _ | _
    · have h0 := (h (encodeWord xs)).2 (by simp [hs])
      exact (relation_run w xs false).mp h0
    · have h1 := (h (encodeWord xs)).1 (by simp [hs])
      exact (relation_run w xs true).mp h1
  · intro h m
    set xs := wordUnrank (wordRankHFS (V := Nat) m)
    have hm : norm (m : Nat) = encodeWord (V := Nat) xs := norm_nat_eq_encodeWord m
    rw [← satWordDef_norm, ← relation_norm w m 1, ← relation_norm w m 0, hm, satWordDef_encodeWord]
    rcases hs : satWord xs with _ | _
    · exact ⟨fun ht => by simp [hs] at ht, fun _ => (relation_run w xs false).mpr (by simpa [hs] using h xs)⟩
    · exact ⟨fun _ => (relation_run w xs true).mpr (by simpa [hs] using h xs), fun hf => False.elim (hf rfl)⟩

/-- Standard-model semantics of `satCert` at `w : Nat`: `CodedClockedFamily.run w` agrees with `satWord` on every binary word `xs`. -/
theorem satCert_nat_iff (w : Nat) :
    satCert.Evalb (M := Nat) ![w] ↔
      ∀ xs : Word, PNP.CodedClockedFamily.run w xs = some (satWord xs) :=
  (sound_iff pa_satCert_equiv w).symm.trans (satCertRaw_nat_iff w)

/-- Standard-model semantics of `satCert` on packed index `index e c k`: `BinaryMachine.evalCode e` decides `satWord` within clock `c * (xs.length + 1) ^ k`. -/
theorem satCert_pack_nat_iff (e c k : Nat) :
    satCert.Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k] ↔
      ∀ xs : Word, BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some (satWord xs) := by
  simpa using satCert_nat_iff (PNP.CodedClockedFamily.index e c k)

/-- Standard-model semantics of `satExists`: holds in `Nat` iff some `(e, c, k)` decides `satWord` in polynomial step bound `c * (xs.length + 1) ^ k`. -/
theorem satExists_nat_iff :
    satExists.Evalb (M := Nat) ![] ↔
      ∃ e c k : Nat, ∀ xs : Word,
        BinaryMachine.evalCode e xs (c * (xs.length + 1) ^ k) = some (satWord xs) := by
  simp only [satExists, Semiformula.Evalb, Semiformula.eval_ex, Matrix.constant_eq_singleton]
  have hconv (w : Nat) : satCert.Eval ![w] Empty.elim ↔ satCert.Evalb (M := Nat) ![w] := Iff.rfl
  simp only [hconv, satCert_nat_iff]
  refine ⟨fun ⟨w, hw⟩ => ⟨w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2, fun xs => ?_⟩,
    fun ⟨e, c, k, h⟩ => ⟨PNP.CodedClockedFamily.index e c k, fun xs => by simpa using h xs⟩⟩
  have hi : PNP.CodedClockedFamily.index w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2 = w := by
    simp [PNP.CodedClockedFamily.index]
  have hw' := hw xs
  rw [← hi] at hw'
  simpa using hw'

/-! ### Fixed-Program Existential-Clock Certificate (`satPsi`) & Internal Adequacy -/

/-- Unconditional SAT correctness of raw program `e` (halting at *some* fuel on every input). -/
def satCorrect : ArithmeticSemisentence 1 :=
  “e. ∀ x, (!satWordDef x → ∃ t, !evaluateDef.val 2 e x t) ∧
    (¬!satWordDef x → ∃ t, !evaluateDef.val 1 e x t)”

/-- Polynomial-time halting of raw program `e` (with *some* Boolean answer, independent of SAT). -/
def satPolytime : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ ∀ x, (!relation w x 0 ∨ !relation w x 1)”

/-- Raw-program existential-clock SAT certificate `∃ c k, satCertRaw ⟪e, ⟪c, k⟫⟫`. -/
def satRawCert : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ !satCertRaw w”

/-- `𝚷ᴬ₁` three-variable certificate matrix in `(k, c, e)` asserting `satBoundedSemisentence` for the packed triple `pack e c k`. -/
noncomputable def satPsiPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ w u, ¬!packDef.val w e c k ∨ !satBoundedSemisentence.val u w”

/-- Existence of a bounded 4-variable semisentence `B` such that `𝗜𝚺₁` proves `satPsiPi 🡘 ∀¹ B`. -/
theorem exists_satPsi_matrix : ∃ B : ℬ[<, ℒₒᵣ].Semisentence 4,
    𝗜𝚺₁ ⊢ ∀¹* (satPsiPi.val 🡘 ∀¹ B.val) :=
  ISigma1.exists_matrix_provable_pi satPsiPi.pi_prop

/-- Underlying bounded 4-variable matrix chosen from `exists_satPsi_matrix`. -/
noncomputable def satPsiBounded : ArithmeticSemisentence 4 :=
  (Classical.choose exists_satPsi_matrix).val

/-- Literal `Π₁` matrix `∀¹ satPsiBounded` over `(k, c, e)`. -/
noncomputable def satPsiMatrix : ArithmeticSemisentence 3 := ∀¹ satPsiBounded

/-- Supported visible-`∃ c k` SAT certificate `∃ c, ∃ k, ∀ u, B(k, c, e, u)`. -/
noncomputable def satPsi : ArithmeticSemisentence 1 := rawCert satPsiMatrix

/-- `satPsiMatrix` satisfies `PrenexBounded`. -/
theorem satPsiMatrix_supported : PrenexBounded satPsiMatrix :=
  .universal (.matrix (bounded_of_closure (Classical.choose exists_satPsi_matrix).bounded))

/-- `𝗜𝚺₁` proves that `satRawCert` and the visible-existential certificate `satPsi` are equivalent for every raw program `e`. -/
theorem isigma1_satPsi_equiv : 𝗜𝚺₁ ⊢ ∀¹ (satRawCert 🡘 satPsi) :=
  iff_of_models fun {M} _ _ e => by
    have hs (k c : M) : satPsiPi.val.Evalb ![k, c, e] ↔ satPsiMatrix.Evalb ![k, c, e] := by
      have hp : 𝗜𝚺₁ ⊢ ∀¹* (satPsiPi.val 🡘 satPsiMatrix) := Classical.choose_spec exists_satPsi_matrix
      have h := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
      generalize satPsiPi.val = P at h ⊢; generalize satPsiMatrix = PM at h ⊢
      simp [models_iff] at h; simpa [Matrix.fun_eq_vec_three] using h ![k, c, e]
    have hpsi : satPsi.Evalb ![e] ↔ ∃ c k : M, satPsiMatrix.Evalb ![k, c, e] := by
      rw [satPsi, rawCert]; generalize satPsiMatrix = PM; eval_sigma
    have hraw : satRawCert.Evalb ![e] ↔ ∃ c k : M, satCertRaw.Evalb ![pack e c k] := by
      rw [satRawCert]; generalize satCertRaw = R; eval_sigma
    rw [hraw, hpsi]
    refine exists_congr fun c => exists_congr fun k => ?_
    rw [← hs k c, sound_iff isigma1_satCert_equiv (pack e c k), satPsiPi,
      v_mkP, satCert, satBoundedMatrix]
    generalize satBoundedSemisentence.val = SB; eval_sigma; simp only [or_iff_not_imp_left, not_not]
    exact ⟨fun h x u hx => hx ▸ h u, fun h u => h (pack e c k) u rfl⟩


/-- `Peano` proves `∀¹ (satRawCert 🡘 satPsi)`. -/
theorem pa_satPsi_equiv : Peano ⊢ ∀¹ (satRawCert 🡘 satPsi) :=
  Entailment.WeakerThan.pbl isigma1_satPsi_equiv

/-- Internal `𝗜𝚺₁` adequacy: unconditional SAT correctness plus polynomial-time
Boolean halting is equivalent to the existential-clock SAT certificate (via
`ArithmeticEvaluationPersistence.successful_bits_unique`). -/
theorem isigma1_correct_and_polytime_iff_rawCert :
    𝗜𝚺₁ ⊢ ∀¹ ((satCorrect ⋏ satPolytime) 🡘 satRawCert) :=
  iff_of_models fun {M} _ _ e => by
    have h1lt2 : (1 : M) < 2 := by norm_num
    have h0lt2 : (0 : M) < 2 := by norm_num
    have hcorr_iff : satCorrect.Evalb ![e] ↔
        ∀ x : M, (satWordDef.Evalb ![x] → ∃ t, evaluate e x t = 2) ∧
          (¬satWordDef.Evalb ![x] → ∃ t, evaluate e x t = 1) := by
      rw [satCorrect]; generalize satWordDef = SW; eval_sigma
      exact forall_congr' fun x => and_congr (imp_congr_right fun _ => exists_congr fun _ => eq_comm)
        (imp_congr_right fun _ => exists_congr fun _ => eq_comm)
    have hpoly_iff : satPolytime.Evalb ![e] ↔
        ∃ c k : M, ∀ x : M, evaluate e x (clock (pack e c k) x) = 1 ∨
          evaluate e x (clock (pack e c k) x) = 2 := by
      have hRel := relation_eval (V := M)
      rw [satPolytime]; generalize relation = Rel at hRel ⊢; eval_sigma
      simp only [hRel, h0lt2, h1lt2, true_and, zero_add, one_add_one_eq_two, program_pack]
    have hraw_iff : satRawCert.Evalb ![e] ↔
        ∃ c k : M, ∀ x : M, (satWordDef.Evalb ![x] → evaluate e x (clock (pack e c k) x) = 2) ∧
          (¬satWordDef.Evalb ![x] → evaluate e x (clock (pack e c k) x) = 1) := by
      have hSCR (w : M) : satCertRaw.Evalb ![w] ↔ ∀ x : M, (satWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 2) ∧
          (¬satWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 1) := by
        simp only [satCertRaw, certificate_eval, relation_eval, h0lt2, h1lt2, true_and, zero_add, one_add_one_eq_two]
      rw [satRawCert]; generalize satCertRaw = SCR at hSCR ⊢; eval_sigma
      simp only [hSCR, program_pack]
    change (satCorrect.Evalb ![e] ∧ satPolytime.Evalb ![e]) ↔ _
    rw [hcorr_iff, hpoly_iff, hraw_iff]
    constructor
    · rintro ⟨hcorr, c, k, hpoly⟩
      refine ⟨c, k, fun x => ⟨fun hsat => ?_, fun hnsat => ?_⟩⟩
      · obtain ⟨t, ht⟩ := (hcorr x).1 hsat
        rcases hpoly x with h0 | h1
        · exact False.elim (zero_ne_one (successful_bits_unique (s := clock (pack e c k) x) (t := t) (a := 0) (b := 1) (by rw [zero_add]; exact h0) (by rw [one_add_one_eq_two]; exact ht)))
        · exact h1
      · obtain ⟨t, ht⟩ := (hcorr x).2 hnsat
        rcases hpoly x with h0 | h1
        · exact h0
        · exact False.elim (zero_ne_one (successful_bits_unique (s := t) (t := clock (pack e c k) x) (a := 0) (b := 1) (by rw [zero_add]; exact ht) (by rw [one_add_one_eq_two]; exact h1)))
    · rintro ⟨c, k, hcert⟩
      refine ⟨fun x => ⟨fun h => ⟨clock (pack e c k) x, (hcert x).1 h⟩, fun h => ⟨clock (pack e c k) x, (hcert x).2 h⟩⟩,
        c, k, fun x => by by_cases hs : satWordDef.Evalb ![x]; exact Or.inr ((hcert x).1 hs); exact Or.inl ((hcert x).2 hs)⟩

/-- `Peano` lifts internal adequacy: `satCorrect ∧ satPolytime` is equivalent to `satRawCert` for all `e`. -/
theorem pa_correct_and_polytime_iff_rawCert :
    Peano ⊢ ∀¹ ((satCorrect ⋏ satPolytime) 🡘 satRawCert) :=
  Entailment.WeakerThan.pbl isigma1_correct_and_polytime_iff_rawCert

/-- `Peano` proves that `satCorrect ∧ satPolytime` is equivalent to the visible-clock certificate `satPsi` for all `e`. -/
theorem pa_correct_and_polytime_iff_satPsi :
    Peano ⊢ ∀¹ ((satCorrect ⋏ satPolytime) 🡘 satPsi) :=
  iff_of_models fun e => (sound_iff pa_correct_and_polytime_iff_rawCert e).trans (sound_iff pa_satPsi_equiv e)

/-- `Peano` proves `satExists 🡘 ∃¹ satPsi`, identifying packed-candidate and raw-program solver existence. -/
theorem pa_satExists_iff_exists_satPsi : Peano ⊢ satExists 🡘 (∃¹ satPsi) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      satExists.Evalb (M := M) ![] ↔ ∃ e : M, satPsi.Evalb ![e] := fun {M} _ _ => by
    have h1 : (∃ w : M, satCertRaw.Evalb ![w]) ↔ satExists.Evalb (M := M) ![] := by
      have h := Theory.Proof.sound pa_satExists_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
      generalize satCertRaw = R at h ⊢; generalize satExists = E at h ⊢; eval_sigma at h; exact h
    have hraw (e : M) : satRawCert.Evalb ![e] ↔ ∃ c k : M, satCertRaw.Evalb ![pack e c k] := by
      rw [satRawCert]; generalize satCertRaw = R; eval_sigma
    rw [← h1]
    exact ⟨by rintro ⟨w, hw⟩; exact ⟨program w, (sound_iff pa_satPsi_equiv _).mp ((hraw _).mpr ⟨coefficient w, exponent w, by simpa using hw⟩)⟩,
      by rintro ⟨e, he⟩; rcases (hraw e).mp ((sound_iff pa_satPsi_equiv e).mpr he) with ⟨c, k, hck⟩; exact ⟨pack e c k, hck⟩⟩
  generalize satExists = E at hm ⊢; generalize satPsi = P at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

/-! ### Erasure, Faithful `Heyting` Equivalences, Stability & Counterexample Refutation -/

/-- In `Heyting`, the double-negation translation `satCertᴺ` agrees universally with the faithful `intuitionisticReading satCert`. -/
theorem heyting_satCert_universal_erasure :
    Heyting ⊢ ∀¹ (satCertᴺ 🡘 intuitionisticReading satCert) :=
  heyting_universal_erasure satCert satCert_supported

/-- In `Heyting`, `∃¹ satCertᴺ` is equivalent to `∃¹ intuitionisticReading satCert`. -/
theorem heyting_satCert_existential_erasure :
    Heyting ⊢ (∃¹ satCertᴺ) 🡘 (∃¹ intuitionisticReading satCert) :=
  heyting_existential_erasure satCert satCert_supported

/-- For each numeral `w : Nat`, `Heyting ⊢ intuitionisticReading (satCert/[↑w])` iff `Peano ⊢ satCert/[↑w]`. -/
theorem heyting_satCert_instance_iff_pa (w : Nat) :
    (Heyting ⊢ intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)])) ↔
      (Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  reading_provable_iff_pa _ (satCert_supported.rew _)

/-- `Heyting` proves `∃¹ satCertᴺ` iff some standard candidate `w : Nat` has a `Peano` proof of `satCert/[↑w]`. -/
theorem sat_negative_existential_iff_pa_certificate :
    (Heyting ⊢ ∃¹ satCertᴺ) ↔ ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.NegativeCertificates.negative_existential_iff_pa_certificate satCert

/-- `Heyting` proves `∃¹ intuitionisticReading satCert` iff some standard candidate `w : Nat` satisfies `Peano ⊢ satCert/[↑w]`. -/
theorem sat_existential_iff_pa_certificate :
    (Heyting ⊢ ∃¹ intuitionisticReading satCert) ↔
      ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  existential_iff_pa_certificate satCert satCert_supported

/-- `Peano ⊢ satExists` iff `Heyting` proves the double negation of `∃¹ satCertᴺ`. -/
theorem pa_satExists_iff_negative_doubleNeg :
    (Peano ⊢ satExists) ↔ (Heyting ⊢ ∼∼(∃¹ satCertᴺ)) :=
  PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation satCert

/-- `Peano ⊢ satExists` iff `Heyting` proves `∼∼(∃¹ intuitionisticReading satCert)`. -/
theorem pa_satExists_iff_heyting_doubleNeg :
    (Peano ⊢ satExists) ↔ (Heyting ⊢ ∼∼(∃¹ intuitionisticReading satCert)) := by
  have he : H ⊢ ((∃¹ satCertᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading satCert : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := H) heyting_satCert_existential_erasure
  have step {A B : Sentenceᵢ ℒₒᵣ}
      (hc : H ⊢ (A : Propositionᵢ ℒₒᵣ) 🡒 (B : Propositionᵢ ℒₒᵣ)) (h : Heyting ⊢ ∼∼A) :
      Heyting ⊢ ∼∼B :=
    OpenTheory.toTheory (T := H) <| by
      simpa only [LogicalConnective.HomClass.map_neg] using
        Entailment.mdp (Entailment.CNNNN_of_C hc)
          (by simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := H) h)
  exact pa_satExists_iff_negative_doubleNeg.trans
    ⟨step (Entailment.C_of_E_mp he), step (Entailment.C_of_E_mpr he)⟩

/-- In `Heyting`, `(∃¹ satPsi)ᴺ` is equivalent to `∼∼(∃¹ intuitionisticReading satPsi)`. -/
theorem heyting_satPsi_doubleNeg_erasure :
    Heyting ⊢ (∃¹ satPsi)ᴺ 🡘 ∼∼(∃¹ (intuitionisticReading satPsi)) :=
  heyting_rawCert_doubleNeg_erasure satPsiMatrix satPsiMatrix_supported

/-- `Peano ⊢ ∃¹ satPsi` iff `Heyting ⊢ ∼∼(∃¹ intuitionisticReading satPsi)`. -/
theorem pa_iff_heyting_doubleNeg_satPsi :
    (Peano ⊢ ∃¹ satPsi) ↔ (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading satPsi))) :=
  pa_iff_heyting_doubleNeg_rawCert satPsiMatrix satPsiMatrix_supported

/-- `Heyting ⊢ ∃¹ intuitionisticReading satPsi` iff there exist standard numerals `e, c, k : Nat` with `Peano ⊢ satPsiMatrix/[↑k, ↑c, ↑e]`. -/
theorem heyting_satPsi_exists_iff_pa_instance :
    (Heyting ⊢ ∃¹ (intuitionisticReading satPsi)) ↔
      ∃ e c k : Nat, Peano ⊢
        (satPsiMatrix ⇜ ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) :=
  heyting_rawCert_exists_iff_pa_instance satPsiMatrix satPsiMatrix_supported

/-- `Heyting` double-negation stability of `∃¹ satCertᴺ` holds iff some standard candidate `w` satisfies `Peano ⊢ satExists 🡒 satCert/[↑w]`. -/
theorem sat_r01_negative_stability_iff_conditional_pa :
    (Heyting ⊢ (∼∼(∃¹ satCertᴺ) 🡒 ∃¹ satCertᴺ)) ↔
      ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  PNP.NegativeCertificates.stability_iff_conditional_pa_certificate satCert

/-- `Heyting` double-negation stability of `∃¹ intuitionisticReading satCert` holds iff some standard `w` satisfies `Peano ⊢ satExists 🡒 satCert/[↑w]`. -/
theorem sat_r01_stability_iff_conditional_pa :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)) ↔
      ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate satCert satCert_supported

/-- Witness extraction from a double-negated premise in `Heyting`: if `Heyting ⊢ ∼∼(intuitionisticReading P) 🡒 ∃¹ intuitionisticReading satCert`, then some standard `w : Nat` witnesses both `Peano ⊢ P 🡒 satCert/[↑w]` and `Heyting ⊢ Pᴺ 🡒 intuitionisticReading (satCert/[↑w])`. -/
theorem sat_r01_negative_premise_bridge (P : ArithmeticSentence)
    (h : Heyting ⊢ (∼∼(intuitionisticReading P) 🡒 ∃¹ intuitionisticReading satCert)) :
    ∃ w : Nat, (Peano ⊢ (P 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
      (Heyting ⊢ (Pᴺ 🡒 intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)]))) := by
  obtain ⟨w, hw⟩ := PNP.Witnesses.heyting_negative_premise_witness
    (intuitionisticReading P) (intuitionisticReading satCert) h
  have hP : Peano ⊢ classicalReading (intuitionisticReading P) 🡘 P := by
    apply complete.{0} Peano _; intro V _ _
    simpa [models_iff, Truth] using reading_truth (V := V) P ![] Empty.elim
  have hCw : Peano ⊢ classicalReading (PNP.Witnesses.numeralInstance (intuitionisticReading satCert) w) 🡘
      satCert/[(↑w : ClosedTerm ℒₒᵣ)] := by
    generalize satCert = C
    apply complete.{0} Peano _; intro V _ _
    have ht := reading_truth (V := V) C ![ORingStructure.numeral w] Empty.elim
    simpa [models_iff, PNP.Witnesses.numeralInstance, classicalReading_rew, Semiformula.eval_rew,
      Function.comp_def, Matrix.empty_eq, Matrix.constant_eq_singleton, Truth] using ht
  have hpa : Peano ⊢ (P 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
    Entailment.C_trans (Entailment.C_of_E_mpr hP) (Entailment.C_trans hw (Entailment.C_of_E_mp hCw))
  have herase : Heyting ⊢ (satCert/[(↑w : ClosedTerm ℒₒᵣ)])ᴺ 🡘 intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
    heyting_sentence_erasure _ (satCert_supported.rew _)
  refine ⟨w, hpa, ?_⟩
  generalize satCert/[(↑w : ClosedTerm ℒₒᵣ)] = Q at hpa herase ⊢
  obtain ⟨d⟩ := id hpa
  have ei : LJ.Derivation.InterDerivation ℒₒᵣ ((((P 🡒 Q)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ))
      (((Pᴺ 🡒 Qᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) := by
    simpa [Semiformula.emb_doubleNegation] using PNP.ArithmeticTranslation.implicationTranslation (Rewriting.emb P) (Rewriting.emb Q)
  have h1 : H ⊢ ((Pᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡒 ((Qᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_imply] using
      OpenTheory.ofTheory (T := H) ⟨PNP.NegativeTranslation.transport ei (PNP.HANegativeTranslation.paToHeyting d)⟩
  have h2 : H ⊢ ((Qᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘 ((intuitionisticReading Q : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H) herase
  exact OpenTheory.toTheory (T := H) <| by simpa only [LogicalConnective.HomClass.map_imply] using Entailment.C_trans h1 (Entailment.C_of_E_mp h2)

/-- Assuming `satExists` is false in `Nat`, `Heyting` stability of `∃¹ satCertᴺ` is equivalent to `Peano ⊢ ∼satExists`. -/
theorem sat_r02_negative_stability_iff_pa_refutation
    (hfalse : ¬satExists.Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ satCertᴺ) 🡒 ∃¹ satCertᴺ)) ↔ (Peano ⊢ ∼satExists) :=
  PNP.NegativeCertificates.false_pi_one_stability_iff_pa_refutation satCert satCert_pi1 hfalse

/-- Assuming `satExists` is false in `Nat`, `Heyting` stability of `∃¹ intuitionisticReading satCert` is equivalent to `Peano ⊢ ∼satExists`. -/
theorem sat_r02_stability_iff_pa_refutation
    (hfalse : ¬satExists.Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)) ↔
      (Peano ⊢ ∼satExists) :=
  (stability_provability_erasure satCert satCert_supported).symm.trans
    (sat_r02_negative_stability_iff_pa_refutation hfalse)

/-- Assuming `Peano ⊢ satExists`, `Heyting` stability of `∃¹ intuitionisticReading satCert` is equivalent to a standard `Peano` certificate `satCert/[↑w]`. -/
theorem sat_r03_stability_iff_certificate (h : Peano ⊢ satExists) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)) ↔
      ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  (stability_provability_erasure satCert satCert_supported).symm.trans
    (PNP.NegativeCertificates.negative_existential_stability_iff_certificate satCert h)

/-- Assuming `Peano ⊢ satExists`, `Heyting` stability of `∃¹ intuitionisticReading satCert` is equivalent to constructive provability `Heyting ⊢ ∃¹ intuitionisticReading satCert`. -/
theorem sat_r03_stability_iff_heyting_exists (h : Peano ⊢ satExists) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)) ↔
      (Heyting ⊢ ∃¹ intuitionisticReading satCert) :=
  (sat_r03_stability_iff_certificate h).trans sat_existential_iff_pa_certificate.symm

/-- Numeralwise `Σ₁`-completeness for positive SAT instances: if `satWord xs = true`, then `Peano ⊢ satWordDef/[↑(encodeWordNat xs)]`. -/
theorem pa_satWord_numeral_true {xs : Word} (h : satWord xs = true) :
    Peano ⊢ satWordDef/[(↑(encodeWordNat xs) : ClosedTerm ℒₒᵣ)] := by
  apply sigma_one_completeness (by simp [satWordDef])
  simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
    Matrix.constant_eq_singleton, numeral_eq_natCast] using
    (satWordDef_encodeWordNat xs).mpr h

/-- Numeralwise refutation for negative SAT instances: if `satWord xs = false`, then `Peano ⊢ ∼(satWordDef/[↑(encodeWordNat xs)])`. -/
theorem pa_satWord_numeral_false {xs : Word} (h : satWord xs = false) :
    Peano ⊢ ∼(satWordDef/[(↑(encodeWordNat xs) : ClosedTerm ℒₒᵣ)]) := by
  have hneg : Peano ⊢ satWordNeg.val/[(↑(encodeWordNat xs) : ClosedTerm ℒₒᵣ)] := by
    apply sigma_one_completeness (by simp)
    have hf : ¬satWordDef.Evalb (M := Nat) ![encodeWordNat xs] := by
      rw [satWordDef_encodeWordNat]; simp [h]
    simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using
      (satWordNeg_eval (V := Nat) (encodeWordNat xs)).mpr hf
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ¬satWordDef.Evalb ![((encodeWordNat xs : Nat) : M)] := fun {M} _ _ => by
    have hs := Theory.Proof.sound hneg (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    eval_sigma at hs; exact (satWordNeg_eval _).mp hs
  generalize satWordDef = D at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

/-- Any finite counterexample word `xs` where `CodedClockedFamily.run w xs ≠ some (satWord xs)` yields formal refutations of `satCert/[↑w]` and `satCertRaw/[↑w]` in `Peano` and of `intuitionisticReading (satCert/[↑w])` in `Heyting`. -/
theorem sat_r04_counterexample_refutes (w : Nat) (xs : Word)
    (hfail : PNP.CodedClockedFamily.run w xs ≠ some (satWord xs)) :
    (Peano ⊢ ∼(satCert/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
    (Peano ⊢ ∼(satCertRaw/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊢ ∼intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)])) := by
  have hn : ¬satCert.Eval (M := Nat) ![w] Empty.elim := fun hw =>
    hfail ((satCert_nat_iff w).mp hw xs)
  have hpa : Peano ⊢ ∼(satCert/[(↑w : ClosedTerm ℒₒᵣ)]) := by
    apply sigma_one_completeness (by simp [satCert_pi1])
    simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using hn
  have hraw : Peano ⊢ ∼(satCertRaw/[(↑w : ClosedTerm ℒₒᵣ)]) :=
    Entailment.mdp (Entailment.contra (Entailment.C_of_E_mp (pa_satCert_instance_equiv w))) hpa
  have hha : Heyting ⊢ ∼intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)]) := by
    obtain ⟨d⟩ := hpa
    have hdne : Heyting ⊢ ∼(satCert/[(↑w : ClosedTerm ℒₒᵣ)])ᴺ := by
      have en : LJ.Derivation.InterDerivation ℒₒᵣ
          ((((∼(satCert/[(↑w : ClosedTerm ℒₒᵣ)]))ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ))
          (((∼(satCert/[(↑w : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) := by
        simpa [Semiformula.emb_doubleNegation] using
          (FFL.FirstOrder.LJ.Derivation.negDoubleNegation
            (Rewriting.emb (satCert/[(↑w : ClosedTerm ℒₒᵣ)]))).symm
      exact ⟨PNP.NegativeTranslation.transport en (PNP.HANegativeTranslation.paToHeyting d)⟩
    have h1 := OpenTheory.ofTheory (T := H)
      (heyting_sentence_erasure (satCert/[(↑w : ClosedTerm ℒₒᵣ)]) (satCert_supported.rew _))
    have h2 := OpenTheory.ofTheory (T := H) hdne
    simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg] at h1 h2
    exact OpenTheory.toTheory (T := H) <| by
      simpa only [LogicalConnective.HomClass.map_neg] using
        Entailment.mdp (Entailment.contra (Entailment.C_of_E_mpr h1)) h2
  exact ⟨hpa, hraw, hha⟩

end ISigma1SAT

/-! ## Section 4: `Primrec` Polynomial-Size `BinaryMachine → Formula` Cook-Levin Reduction -/

section CookLevin

/-- Boolean DAG gate `(op, (u, v))`: `0` = const `false`, `1` = const `true`,
`2` = `!wire u`, `3` = `wire u && wire v`. -/
abbrev BGate := Nat × (Nat × Nat)

/-- Well-formedness of a gate `g` relative to wire count `bound`: input wires of unary/binary gates must be `< bound`. -/
def wfGate (bound : Nat) (g : BGate) : Prop :=
  match g.1 with
  | 0 | 1 => True
  | 2 => g.2.1 < bound
  | _ => g.2.1 < bound ∧ g.2.2 < bound

/-- Well-formedness of a reverse-ordered gate list `gs` over `m` input wires (head gate is evaluated last and sees `m + tail.length` prior wires). -/
def wfDAG (m : Nat) : List BGate → Prop
  | [] => True
  | g :: gs => wfDAG m gs ∧ wfGate (m + gs.length) g

/-- Reads wire `u` from wire-value vector `vals`, defaulting to `false` when `u` is out of bounds. -/
def wireVal (vals : Word) (u : Nat) : Bool := vals[u]?.getD false

/-- Evaluates a single `BGate` against prior wire values `vals`. -/
def evalGate (vals : Word) (g : BGate) : Bool :=
  match g.1 with
  | 0 => false
  | 1 => true
  | 2 => !(wireVal vals g.2.1)
  | _ => (wireVal vals g.2.1) && (wireVal vals g.2.2)

/-- Evaluates a reverse-ordered Boolean DAG `gs` starting from input wire assignment `w`, appending each gate output in topological order. -/
def evalDAG (w : Word) : List BGate → Word
  | [] => w
  | g :: gs => let vals := evalDAG w gs; vals ++ [evalGate vals g]

/-- Indexes wire bundle `ws` at position `i`, returning fallback wire `d` if out of bounds. -/
def wireAt (ws : List Nat) (d i : Nat) : Nat := ws[i]?.getD d

/-- Four wire lists `(qWires, (posWires, (isSomeWires, bitWires)))` encoding a one-hot machine state, one-hot head position, and two-bit cell symbols across the tape window. -/
abbrev WireBundles := List Nat × (List Nat × (List Nat × List Nat))
/-- Combined accumulated gate DAG and current `WireBundles` representing one time slice of the tableau circuit. -/
abbrev WireState := List BGate × WireBundles

/-- Monotonic extension relation between well-formed DAGs `gs` and `gs'` over `m` inputs: `gs'` is well-formed, at least as long, and preserves all wire values `< m + gs.length`. -/
structure ExtendsDAG (m : Nat) (gs gs' : List BGate) : Prop where
  wf : wfDAG m gs'
  len_le : gs.length ≤ gs'.length
  preserves : ∀ (w : Word), w.length = m → ∀ u < m + gs.length,
    wireVal (evalDAG w gs') u = wireVal (evalDAG w gs) u

/-- Well-formedness invariant for a tableau `WireState`: the DAG is well-formed, `fWire` is in range, and the four wire bundles have lengths `Q, W, W, W` with all indices `< m + ws.1.length`. -/
structure WireWF (m fWire Q W : Nat) (ws : WireState) : Prop where
  wf : wfDAG m ws.1
  f_lt : fWire < m + ws.1.length
  q_len : ws.2.1.length = Q
  q_lt : ∀ u ∈ ws.2.1, u < m + ws.1.length
  pos_len : ws.2.2.1.length = W
  pos_lt : ∀ u ∈ ws.2.2.1, u < m + ws.1.length
  is_len : ws.2.2.2.1.length = W
  is_lt : ∀ u ∈ ws.2.2.2.1, u < m + ws.1.length
  bit_len : ws.2.2.2.2.length = W
  bit_lt : ∀ u ∈ ws.2.2.2.2, u < m + ws.1.length

/-- Simulation relation stating that `ws` faithfully encodes flat-window configuration `st = (q, (pos, cells))` on witness `w` (with `fWire` evaluating to `false`). -/
structure WireRel (fWire Q W : Nat) (w : Word) (ws : WireState)
    (st : Nat × (Nat × List BinaryMachine.Symbol)) : Prop where
  f_val : wireVal (evalDAG w ws.1) fWire = false
  q_val : ∀ q < Q, wireVal (evalDAG w ws.1) (wireAt ws.2.1 fWire q) = decide (q = st.1)
  pos_val : ∀ i < W, wireVal (evalDAG w ws.1) (wireAt ws.2.2.1 fWire i) = decide (i = st.2.1)
  is_val : ∀ i < W, wireVal (evalDAG w ws.1) (wireAt ws.2.2.2.1 fWire i) = ((st.2.2[i]?).getD none).isSome
  bit_val : ∀ i < W, wireVal (evalDAG w ws.1) (wireAt ws.2.2.2.2 fWire i) = ((st.2.2[i]?).getD none).getD false

private theorem wireAt_lt {ws : List Nat} {d B : Nat} (hd : d < B) (hws : ∀ u ∈ ws, u < B) (i : Nat) :
    wireAt ws d i < B := by
  rcases h : ws[i]? with _ | u
  · simpa [wireAt, h] using hd
  · simpa [wireAt, h] using hws u (List.mem_of_getElem? h)

private theorem ExtendsDAG.refl {m : Nat} {gs : List BGate} (h : wfDAG m gs) : ExtendsDAG m gs gs :=
  ⟨h, Nat.le_refl _, fun _ _ _ _ => rfl⟩

private theorem ExtendsDAG.lt {m : Nat} {gs gs' : List BGate} (e : ExtendsDAG m gs gs')
    {u : Nat} (hu : u < m + gs.length) : u < m + gs'.length :=
  Nat.lt_of_lt_of_le hu (Nat.add_le_add_left e.len_le m)

private theorem ExtendsDAG.all_lt {m : Nat} {gs gs' : List BGate} (e : ExtendsDAG m gs gs')
    {ws : List Nat} (h : ∀ u ∈ ws, u < m + gs.length) : ∀ u ∈ ws, u < m + gs'.length :=
  fun u hu => e.lt (h u hu)

private theorem ExtendsDAG.trans {m : Nat} {gs₁ gs₂ gs₃ : List BGate}
    (h₁ : ExtendsDAG m gs₁ gs₂) (h₂ : ExtendsDAG m gs₂ gs₃) : ExtendsDAG m gs₁ gs₃ :=
  ⟨h₂.wf, h₁.len_le.trans h₂.len_le, fun w hw u hu =>
    (h₂.preserves w hw u (h₁.lt hu)).trans (h₁.preserves w hw u hu)⟩

private theorem ExtendsDAG.pr_at {m : Nat} {gs gs' : List BGate} (e : ExtendsDAG m gs gs')
    {w : Word} (hw : w.length = m) {ws : List Nat} {d : Nat}
    (hd : d < m + gs.length) (hws : ∀ u ∈ ws, u < m + gs.length) (i : Nat) :
    wireVal (evalDAG w gs') (wireAt ws d i) = wireVal (evalDAG w gs) (wireAt ws d i) :=
  e.preserves w hw _ (wireAt_lt hd hws i)

private theorem ExtendsDAG.pr_all {m K : Nat} {gs gs' : List BGate} (e : ExtendsDAG m gs gs')
    {w : Word} (hw : w.length = m) {ws : List Nat} {d : Nat}
    (hd : d < m + gs.length) (hws : ∀ u ∈ ws, u < m + gs.length) {f : Nat → Bool}
    (hv : ∀ i < K, wireVal (evalDAG w gs) (wireAt ws d i) = f i) :
    ∀ i < K, wireVal (evalDAG w gs') (wireAt ws d i) = f i :=
  fun i hi => (e.pr_at hw hd hws i).trans (hv i hi)

private theorem stepCircuit_quad (a b : Nat) :
    a * (13 * a) + 65 * a + 37 * b + 17 ≤ 80 * (a + b + 1) ^ 2 := by
  have hsq : a * a + a + b + 1 ≤ (a + b + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [Nat.mul_left_comm]; omega

private theorem tableauDAG_len_bound (pl xl m T gT gRh gAcc gOut : Nat)
    (h1 : gT ≤ 2 + T * (80 * (pl + 1 + (2 * T + xl + m + 2) + 1) ^ 2))
    (h2 : gRh ≤ gT + 10 * (2 * T + xl + m + 2) + 4) (h3 : gAcc = gRh + 4 * (pl + 1)) (h4 : gOut = gAcc + 1) :
    gOut ≤ 1320 * (pl + xl + m + T + 1) ^ 3 := by
  set S := pl + xl + m + T + 1
  have hsq : (pl + 1 + (2 * T + xl + m + 2) + 1) ^ 2 ≤ 16 * S ^ 2 := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left (by omega : pl + 1 + (2 * T + xl + m + 2) + 1 ≤ 4 * S) 2
  have hmul : T * (80 * (pl + 1 + (2 * T + xl + m + 2) + 1) ^ 2) ≤ 1280 * S ^ 3 :=
    (Nat.mul_le_mul (by omega : T ≤ S) (by omega : 80 * (pl + 1 + (2 * T + xl + m + 2) + 1) ^ 2 ≤ 1280 * S ^ 2)).trans
      (by rw [Nat.pow_succ S 2, ← Nat.mul_assoc, Nat.mul_comm S 1280, Nat.mul_assoc, Nat.mul_comm (S ^ 2) S])
  have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
  omega



@[simp] private theorem wireVal_of_lt {vals : Word} {u : Nat} (hu : u < vals.length) :
    wireVal vals u = vals[u] := by
  simp [wireVal, hu]

private theorem wireVal_append_left {xs ys : Word} {u : Nat} (hu : u < xs.length) :
    wireVal (xs ++ ys) u = wireVal xs u := by
  simp [wireVal, List.getElem?_append_left hu]

@[simp] private theorem wireVal_snoc_self (xs : Word) (b : Bool) :
    wireVal (xs ++ [b]) xs.length = b := by
  simp [wireVal]



/-- Evaluating `gs` on input `w` produces `w.length + gs.length` wire values. -/
@[simp] theorem evalDAG_length (w : Word) (gs : List BGate) :
    (evalDAG w gs).length = w.length + gs.length := by
  induction gs with
  | nil => simp [evalDAG]
  | cons g gs ih => simp [evalDAG, ih]; omega

/-- Appending gates in `evalDAG` preserves the values of the initial input wires `i < w.length`. -/
theorem evalDAG_prefix (w : Word) (gs : List BGate) {i : Nat} (hi : i < w.length) :
    wireVal (evalDAG w gs) i = wireVal w i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalDAG]
      rw [wireVal_append_left (by rw [evalDAG_length]; omega)]
      exact ih

/-- Encodes Boolean equivalence `a ↔ b` using only `.neg` and `.conj`. -/
def formulaIff {N : Nat} (a b : Formula N) : Formula N :=
  .neg (.conj (.neg (.conj a b)) (.neg (.conj (.neg a) (.neg b))))

/-- Evaluation of `formulaIff a b` equals `a.eval σ == b.eval σ`. -/
@[simp] theorem eval_formulaIff {N : Nat} (a b : Formula N) (σ : Assignment N) :
    (formulaIff a b).eval σ = (a.eval σ == b.eval σ) := by
  simp only [formulaIff, Formula.eval]
  cases a.eval σ <;> cases b.eval σ <;> rfl

/-- Propositional variable in `Formula (N + 1)` representing wire `u`, clamped to `min u N`. -/
def wireVar (N u : Nat) : Formula (N + 1) :=
  .var ⟨min u N, by omega⟩

/-- Propositional formula expressing the output of gate `g` in terms of `wireVar N`. -/
def gateRhs (N : Nat) (g : BGate) : Formula (N + 1) :=
  match g.1 with
  | 0 => .falsum
  | 1 => .neg .falsum
  | 2 => .neg (wireVar N g.2.1)
  | _ => .conj (wireVar N g.2.1) (wireVar N g.2.2)

/-- Tseitin equivalence constraint `wireVar N idx ↔ gateRhs N g` for the gate at wire `idx`. -/
def gateConstraint (N idx : Nat) (g : BGate) : Formula (N + 1) :=
  formulaIff (wireVar N idx) (gateRhs N g)

/-- Conjunction of Tseitin gate constraints for every gate in `gs` over `m` input wires (in ambient variable space `N + 1`). -/
def compileDAGConstraints (N m : Nat) : List BGate → Formula (N + 1)
  | [] => .neg .falsum
  | g :: gs => .conj (compileDAGConstraints N m gs) (gateConstraint N (m + gs.length) g)

/-- Full Tseitin compilation of `(m, gs, out)` into `Formula (m + gs.length + 1)`: conjoins all gate constraints, equates auxiliary output variable `N` to wire `out`, and asserts variable `N`. -/
def compileDAG (m : Nat) (gs : List BGate) (out : Nat) : Formula (m + gs.length + 1) :=
  let N := m + gs.length
  .conj (.conj (compileDAGConstraints N m gs) (formulaIff (wireVar N N) (wireVar N out)))
    (wireVar N N)

private theorem eval_wireVar {N u : Nat} (hu : u < N + 1) (σ : Assignment (N + 1)) :
    (wireVar N u).eval σ = σ ⟨u, hu⟩ := by
  have hm : min u N = u := Nat.min_eq_left (by omega)
  simp [wireVar, Formula.eval, hm]

private theorem eval_gateRhs {N : Nat} {vals : Word} {g : BGate} (σ : Assignment (N + 1))
    (hbound : vals.length ≤ N) (hg : wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = wireVal vals i) :
    (gateRhs N g).eval σ = evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => simp [gateRhs, evalGate, Formula.eval]
  | 2 =>
      have hu : u < vals.length := hg
      simp [gateRhs, evalGate, Formula.eval, eval_wireVar (by omega : u < N + 1), hagree u hu]
  | k + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp [gateRhs, evalGate, Formula.eval, eval_wireVar (by omega : u < N + 1),
        eval_wireVar (by omega : v < N + 1), hagree u hu, hagree v hv]

private def extractWitness (m : Nat) {K : Nat} (σ : Assignment K) : Word :=
  (List.range m).map fun j => if h : j < K then σ ⟨j, h⟩ else false

private theorem compileDAGConstraints_iff {N m : Nat} {gs : List BGate}
    (σ : Assignment (N + 1)) (hwf : wfDAG m gs) (hN : m + gs.length ≤ N) :
    (compileDAGConstraints N m gs).eval σ = true ↔
      ∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by omega⟩ = wireVal (evalDAG (extractWitness m σ) gs) i := by
  set w := extractWitness m σ
  have hw_len : w.length = m := by simp [w, extractWitness]
  induction gs with
  | nil =>
      simp only [compileDAGConstraints, Formula.eval, Bool.not_false, true_iff, List.length_nil, Nat.add_zero]
      intro i hi
      have hiN : i ≤ N := by omega
      simp [evalDAG, wireVal_of_lt (by omega : i < w.length), w, extractWitness, hi, hiN]
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf
      simp only [List.length_cons] at hN
      simp only [compileDAGConstraints, Formula.eval, Bool.and_eq_true, ih hwf_gs (by omega), List.length_cons]
      have hlen_vals : (evalDAG w gs).length = m + gs.length := by simp [hw_len]
      have hsnoc_self : wireVal (evalDAG w gs ++ [evalGate (evalDAG w gs) g]) (m + gs.length) =
          evalGate (evalDAG w gs) g := by
        rw [← hlen_vals]; exact wireVal_snoc_self (evalDAG w gs) (evalGate (evalDAG w gs) g)
      constructor
      · rintro ⟨hprev, hgate⟩ i hi
        simp only [evalDAG]
        by_cases hlt : i < m + gs.length
        · rw [wireVal_append_left (by omega)]
          exact hprev i hlt
        · have heq : i = m + gs.length := by omega
          subst heq
          have hrhs := eval_gateRhs σ (vals := evalDAG w gs) (by omega)
            (by simpa [hlen_vals] using hwf_g)
            (fun j hj => hprev j (by omega))
          simp only [gateConstraint, eval_formulaIff, beq_iff_eq,
            eval_wireVar (by omega : m + gs.length < N + 1), hrhs] at hgate
          exact hgate.trans hsnoc_self.symm
      · intro hall
        have hprev : ∀ (i : Nat) (hi : i < m + gs.length),
            σ ⟨i, by omega⟩ = wireVal (evalDAG w gs) i := by
          intro i hi
          have h := hall i (by omega)
          simpa only [evalDAG, wireVal_append_left (by omega : i < (evalDAG w gs).length)] using h
        refine ⟨hprev, ?_⟩
        have hrhs := eval_gateRhs σ (vals := evalDAG w gs) (by omega)
          (by simpa [hlen_vals] using hwf_g)
          (fun j hj => hprev j (by omega))
        have hlast := hall (m + gs.length) (by omega)
        simp only [evalDAG, hsnoc_self] at hlast
        simp [gateConstraint, eval_formulaIff, beq_iff_eq,
          eval_wireVar (by omega : m + gs.length < N + 1), hrhs, hlast]

/-- Generic Tseitin theorem: `compileDAG m gs out` is satisfiable iff some `m`-bit
witness `w` evaluates output wire `out` to `true`. -/
theorem satisfiable_compileDAG_iff {m : Nat} {gs : List BGate} {out : Nat}
    (hwf : wfDAG m gs) (hout : out < m + gs.length) :
    FiniteSearch.Satisfiable (compileDAG m gs out) ↔
      ∃ w : Word, w.length = m ∧ wireVal (evalDAG w gs) out = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [compileDAG, Formula.eval, Bool.and_eq_true, eval_formulaIff, beq_iff_eq,
      eval_wireVar (Nat.lt_succ_self (m + gs.length)),
      eval_wireVar (by omega : out < m + gs.length + 1)] at hσ
    obtain ⟨⟨hc, hout_eq⟩, htrue⟩ := hσ
    have hall := (compileDAGConstraints_iff σ hwf (Nat.le_refl _)).mp hc
    exact ⟨extractWitness m σ, by simp [extractWitness], by rw [← hall out hout, ← hout_eq, htrue]⟩
  · rintro ⟨w, hw, hout_true⟩
    let σ : Assignment (m + gs.length + 1) := fun i =>
      if i.val < m + gs.length then wireVal (evalDAG w gs) i.val else true
    have hw_eq : extractWitness m σ = w := by
      refine List.ext_getElem (by simp [extractWitness, hw]) fun j hj1 hj2 => ?_
      have hjN : j < m + gs.length := by omega
      have hjN1 : j ≤ m + gs.length := by omega
      simp [extractWitness, σ, hjN, hjN1, evalDAG_prefix w gs hj2, wireVal_of_lt hj2]
    refine ⟨σ, ?_⟩
    simp only [compileDAG, Formula.eval, Bool.and_eq_true, eval_formulaIff, beq_iff_eq,
      eval_wireVar (Nat.lt_succ_self (m + gs.length)),
      eval_wireVar (by omega : out < m + gs.length + 1)]
    have hc : (compileDAGConstraints (m + gs.length) m gs).eval σ = true := by
      apply (compileDAGConstraints_iff σ hwf (Nat.le_refl _)).mpr
      intro i hi
      simp only [hw_eq, σ, hi, ↓reduceIte]
    exact ⟨⟨hc, by simp [σ, hout, hout_true]⟩, by simp [σ]⟩

/-- Direct `Word`-level body encoder for wire variable `min u N`, matching `encodeBody (wireVar N u)` without dependent `Fin` types. -/
def encVarBody (N u : Nat) : Word := [true, true, true] ++ unary (min u N)
/-- Direct `Word`-level body encoder for negation (`01 ++ a`). -/
def encNegBody (a : Word) : Word := [false, true] ++ a
/-- Direct `Word`-level body encoder for conjunction (`10 ++ a ++ b`). -/
def encConjBody (a b : Word) : Word := [true, false] ++ a ++ b
/-- Direct `Word`-level body encoder for `formulaIff a b`. -/
def encIffBody (a b : Word) : Word :=
  encNegBody (encConjBody (encNegBody (encConjBody a b))
    (encNegBody (encConjBody (encNegBody a) (encNegBody b))))

/-- Direct `Word`-level body encoder matching `encodeBody (gateRhs N g)`. -/
def encGateRhsBody (N : Nat) (g : BGate) : Word :=
  match g.1 with
  | 0 => [false, false]
  | 1 => [false, true, false, false]
  | 2 => encNegBody (encVarBody N g.2.1)
  | _ => encConjBody (encVarBody N g.2.1) (encVarBody N g.2.2)

/-- Direct `Word`-level body encoder matching `encodeBody (compileDAGConstraints N m gs)`. -/
def encDAGConstraintsBody (N m : Nat) : List BGate → Word
  | [] => [false, true, false, false]
  | g :: gs => encConjBody (encDAGConstraintsBody N m gs)
      (encIffBody (encVarBody N (m + gs.length)) (encGateRhsBody N g))

/-- Direct `Word`-level Tseitin compiler producing `encodeFormula (compileDAG m gs out)` without dependent `Fin` types. -/
def encodeDAGWord (m : Nat) (gs : List BGate) (out : Nat) : Word :=
  let N := m + gs.length
  unary (N + 1) ++ encConjBody
    (encConjBody (encDAGConstraintsBody N m gs)
      (encIffBody (encVarBody N N) (encVarBody N out)))
    (encVarBody N N)

private theorem encVarBody_eq (N u : Nat) : encVarBody N u = encodeBody (wireVar N u) := by
  simp [encVarBody, wireVar, encodeBody]

private theorem encIffBody_eq {n : Nat} (a b : Formula n) :
    encIffBody (encodeBody a) (encodeBody b) = encodeBody (formulaIff a b) := by
  simp [encIffBody, encNegBody, encConjBody, formulaIff, encodeBody, List.append_assoc]

private theorem encGateRhsBody_eq (N : Nat) (g : BGate) :
    encGateRhsBody N g = encodeBody (gateRhs N g) := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => rfl
  | 2 => simp [encGateRhsBody, gateRhs, encNegBody, encVarBody_eq, encodeBody]
  | _ + 3 => simp [encGateRhsBody, gateRhs, encConjBody, encVarBody_eq, encodeBody, List.append_assoc]

private theorem encDAGConstraintsBody_eq (N m : Nat) (gs : List BGate) :
    encDAGConstraintsBody N m gs = encodeBody (compileDAGConstraints N m gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      rw [encDAGConstraintsBody, compileDAGConstraints, ih, gateConstraint,
        encVarBody_eq, encGateRhsBody_eq, encIffBody_eq]
      simp [encConjBody, encodeBody, List.append_assoc]

/-- `encodeDAGWord m gs out` is bit-for-bit identical to `encodeFormula (compileDAG m gs out)`. -/
theorem encodeDAGWord_eq (m : Nat) (gs : List BGate) (out : Nat) :
    encodeDAGWord m gs out = encodeFormula (compileDAG m gs out) := by
  dsimp only [encodeDAGWord, compileDAG]
  rw [encDAGConstraintsBody_eq, encVarBody_eq, encVarBody_eq, encIffBody_eq]
  simp [encodeFormula, encConjBody, encodeBody, List.append_assoc]

/-- Quadratic bit-length upper bound `(encodeDAGWord m gs out).length ≤ 52 * (m + gs.length + 1) ^ 2`. -/
theorem encodeDAGWord_length_le (m : Nat) (gs : List BGate) (out : Nat) :
    (encodeDAGWord m gs out).length ≤ 52 * (m + gs.length + 1) ^ 2 := by
  set N := m + gs.length
  have hvar (u : Nat) : (encVarBody N u).length ≤ N + 4 := by
    simp [encVarBody, unary_length]
  have hiff (a b : Word) : (encIffBody a b).length = 2 * a.length + 2 * b.length + 16 := by
    simp [encIffBody, encNegBody, encConjBody]; omega
  have hrhs (g : BGate) : (encGateRhsBody N g).length ≤ 2 * N + 10 := by
    rcases g with ⟨op, u, v⟩
    have hu := hvar u; have hv := hvar v
    match op with
    | 0 | 1 => simp [encGateRhsBody]
    | 2 => simp [encGateRhsBody, encNegBody]; omega
    | _ + 3 => simp [encGateRhsBody, encConjBody]; omega
  have hcons : ∀ l : List BGate,
      (encDAGConstraintsBody N m l).length ≤ 4 + l.length * (6 * N + 46) := by
    intro l; induction l with
    | nil => simp [encDAGConstraintsBody]
    | cons g l ih =>
        have h1 := hvar (m + l.length); have h2 := hrhs g
        simp only [encDAGConstraintsBody, encConjBody, List.length_append, List.length_cons, List.length_nil, hiff, Nat.add_mul, Nat.one_mul]
        omega
  have hc := hcons gs; have hvN := hvar N; have hvOut := hvar out
  have hmul : gs.length * (6 * N + 46) ≤ 6 * (N * N) + 46 * N :=
    (Nat.mul_le_mul_right _ (by omega : gs.length ≤ N)).trans
      (Nat.le_of_eq (by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm N 46]))
  have hsq : (N + 1) ^ 2 = N * N + 2 * N + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  change (unary (N + 1) ++ encConjBody
    (encConjBody (encDAGConstraintsBody N m gs)
      (encIffBody (encVarBody N N) (encVarBody N out)))
    (encVarBody N N)).length ≤ 52 * (N + 1) ^ 2
  simp only [List.length_append, unary_length, encConjBody, List.length_cons, List.length_nil, hiff, hsq]
  omega

/-- `unary : Nat → Word` is primitive recursive. -/
theorem unary_primrec : Primrec unary := by
  refine (Primrec.list_append.comp
    (Primrec.list_map Primrec.list_range (Primrec.const true).to₂)
    (Primrec.const [false])).of_eq fun n => ?_
  have hrep : List.map (fun _ => true) (List.range n) = List.replicate n true := by
    simp
  simp [unary, hrep]

private theorem encNegBody_primrec : Primrec encNegBody :=
  Primrec.list_append.comp (Primrec.const [false, true]) Primrec.id

private theorem encConjBody_primrec : Primrec₂ encConjBody :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [true, false]) Primrec.fst) Primrec.snd

private theorem encIffBody_primrec : Primrec₂ encIffBody :=
  encNegBody_primrec.comp <| encConjBody_primrec.comp
    (encNegBody_primrec.comp (encConjBody_primrec.comp Primrec.fst Primrec.snd))
    (encNegBody_primrec.comp (encConjBody_primrec.comp
      (encNegBody_primrec.comp Primrec.fst) (encNegBody_primrec.comp Primrec.snd)))

private theorem encVarBody_primrec : Primrec₂ encVarBody :=
  Primrec.list_append.comp (Primrec.const [true, true, true])
    (unary_primrec.comp (Primrec.nat_min.comp Primrec.snd Primrec.fst))

private theorem encGateRhsBody_primrec : Primrec₂ encGateRhsBody := by
  have op : Primrec (fun p : Nat × BGate => p.2.1) := Primrec.fst.comp Primrec.snd
  have u : Primrec (fun p : Nat × BGate => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have v : Primrec (fun p : Nat × BGate => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have vu := encVarBody_primrec.comp Primrec.fst u
  have vv := encVarBody_primrec.comp Primrec.fst v
  refine (Primrec.ite (Primrec.eq.comp op (Primrec.const 0)) (Primrec.const [false, false]) <|
    Primrec.ite (Primrec.eq.comp op (Primrec.const 1)) (Primrec.const [false, true, false, false]) <|
    Primrec.ite (Primrec.eq.comp op (Primrec.const 2)) (encNegBody_primrec.comp vu)
      (encConjBody_primrec.comp vu vv)).of_eq fun ⟨N, ⟨opv, uv, vv'⟩⟩ => ?_
  match opv with
  | 0 | 1 | 2 => simp [encGateRhsBody]
  | _ + 3 => simp [encGateRhsBody]

private theorem encDAGConstraintsBody_primrec :
    Primrec (fun p : (Nat × Nat) × List BGate => encDAGConstraintsBody p.1.1 p.1.2 p.2) := by
  let Dom := ((Nat × Nat) × List BGate) × (BGate × List BGate × Word)
  have step : Primrec₂ (fun (p : (Nat × Nat) × List BGate) (q : BGate × List BGate × Word) =>
      encConjBody q.2.2
        (encIffBody
          (encVarBody p.1.1 (p.1.2 + q.2.1.length))
          (encGateRhsBody p.1.1 q.1))) := by
    have N : Primrec (fun x : Dom => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have m : Primrec (fun x : Dom => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have g : Primrec (fun x : Dom => x.2.1) := Primrec.fst.comp Primrec.snd
    have tl : Primrec (fun x : Dom => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have acc : Primrec (fun x : Dom => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact (encConjBody_primrec.comp acc
      (encIffBody_primrec.comp
        (encVarBody_primrec.comp N (Primrec.nat_add.comp m (Primrec.list_length.comp tl)))
        (encGateRhsBody_primrec.comp N g))).to₂
  refine (Primrec.list_rec Primrec.snd (Primrec.const [false, true, false, false]) step).of_eq
    fun ⟨⟨N, m⟩, gs⟩ => ?_
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [encDAGConstraintsBody, ← ih]

/-- `encodeDAGWord` is primitive recursive in `(m, (gs, out))`. -/
theorem encodeDAGWord_primrec :
    Primrec (fun p : Nat × (List BGate × Nat) => encodeDAGWord p.1 p.2.1 p.2.2) := by
  let Dom := Nat × (List BGate × Nat)
  have m : Primrec (fun p : Dom => p.1) := Primrec.fst
  have gs : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have out : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have N := Primrec.nat_add.comp m (Primrec.list_length.comp gs)
  have vNN := encVarBody_primrec.comp N N
  have vNOut := encVarBody_primrec.comp N out
  have consB := encDAGConstraintsBody_primrec.comp ((N.pair m).pair gs)
  exact Primrec.list_append.comp (unary_primrec.comp (Primrec.succ.comp N))
    (encConjBody_primrec.comp
      (encConjBody_primrec.comp consB (encIffBody_primrec.comp vNN vNOut)) vNN)

/-! ### Monotone Gate-Emitter Combinators -/



/-- Appends gate `g` to DAG `gs` over `m` inputs and returns `(g :: gs, newWireIndex)`. -/
def emitGate (m : Nat) (gs : List BGate) (g : BGate) : List BGate × Nat :=
  (g :: gs, m + gs.length)

/-- Emits a constant Boolean gate (`false` = op `0`, `true` = op `1`). -/
def emitConst (m : Nat) (gs : List BGate) (b : Bool) : List BGate × Nat :=
  emitGate m gs (if b then 1 else 0, (0, 0))

/-- Emits a negation gate on wire `u`. -/
def emitNot (m : Nat) (gs : List BGate) (u : Nat) : List BGate × Nat :=
  emitGate m gs (2, (u, 0))

/-- Emits a conjunction gate on wires `u` and `v`. -/
def emitAnd (m : Nat) (gs : List BGate) (u v : Nat) : List BGate × Nat :=
  emitGate m gs (3, (u, v))

/-- Emits a disjunction gate on `u` and `v` via De Morgan's law (4 primitive gates). -/
def emitOr (m : Nat) (gs : List BGate) (u v : Nat) : List BGate × Nat :=
  let r₁ := emitNot m gs u
  let r₂ := emitNot m r₁.1 v
  let r₃ := emitAnd m r₂.1 r₁.2 r₂.2
  emitNot m r₃.1 r₃.2

/-- Emits a 2-to-1 multiplexer (`if sel then t else f`) using 7 primitive gates. -/
def emitMux (m : Nat) (gs : List BGate) (sel t f : Nat) : List BGate × Nat :=
  let r₁ := emitAnd m gs sel t
  let r₂ := emitNot m r₁.1 sel
  let r₃ := emitAnd m r₂.1 r₂.2 f
  emitOr m r₃.1 r₁.2 r₃.2

private theorem emitGate_spec {m : Nat} {gs : List BGate} {g : BGate}
    (hwf : wfDAG m gs) (hg : wfGate (m + gs.length) g) :
    let r := emitGate m gs g
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = evalGate (evalDAG w gs) g := by
  refine ⟨⟨⟨hwf, hg⟩, Nat.le_succ _, fun w hw u hu => ?_⟩, by simp [emitGate], rfl, fun w hw => ?_⟩
  · simp only [emitGate, evalDAG]
    exact wireVal_append_left (by simp [hw, hu])
  · simp only [emitGate, evalDAG]
    have hlen : (evalDAG w gs).length = m + gs.length := by simp [hw]
    rw [← hlen, wireVal_snoc_self]

private theorem emitConst_spec {m : Nat} {gs : List BGate} (hwf : wfDAG m gs) (b : Bool) :
    let r := emitConst m gs b
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = b := by
  have hg : wfGate (m + gs.length) (if b then 1 else 0, (0, 0)) := by cases b <;> trivial
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec hwf hg
  exact ⟨hext, hlt, hlen, fun w hw => (hev w hw).trans (by cases b <;> rfl)⟩

private theorem emitNot_spec {m : Nat} {gs : List BGate} {u : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) :
    let r := emitNot m gs u
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = !(wireVal (evalDAG w gs) u) := by
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec hwf (g := (2, (u, 0))) hu
  exact ⟨hext, hlt, hlen, hev⟩

private theorem emitAnd_spec {m : Nat} {gs : List BGate} {u v : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) (hv : v < m + gs.length) :
    let r := emitAnd m gs u v
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 = (wireVal (evalDAG w gs) u && wireVal (evalDAG w gs) v) := by
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec hwf (g := (3, (u, v))) ⟨hu, hv⟩
  exact ⟨hext, hlt, hlen, hev⟩

private theorem emitOr_spec {m : Nat} {gs : List BGate} {u v : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) (hv : v < m + gs.length) :
    let r := emitOr m gs u v
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 4 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 = (wireVal (evalDAG w gs) u || wireVal (evalDAG w gs) v) := by
  obtain ⟨h1, hu1, hl1, hv1⟩ := emitNot_spec hwf hu
  obtain ⟨h2, hu2, hl2, hv2⟩ := emitNot_spec h1.wf (u := v) (by omega)
  obtain ⟨h3, hu3, hl3, hv3⟩ := emitAnd_spec h2.wf (u := (emitNot m gs u).2) (by omega) hu2
  obtain ⟨h4, hu4, hl4, hv4⟩ := emitNot_spec h3.wf hu3
  refine ⟨h1.trans (h2.trans (h3.trans h4)), hu4, by dsimp only [emitOr]; omega, fun w hw => ?_⟩
  dsimp only [emitOr]
  rw [hv4 w hw, hv3 w hw, h2.preserves w hw _ hu1, hv1 w hw, hv2 w hw, h1.preserves w hw v hv]
  cases wireVal (evalDAG w gs) u <;> cases wireVal (evalDAG w gs) v <;> rfl

private theorem emitMux_spec {m : Nat} {gs : List BGate} {sel t f : Nat}
    (hwf : wfDAG m gs) (hs : sel < m + gs.length) (ht : t < m + gs.length) (hf : f < m + gs.length) :
    let r := emitMux m gs sel t f
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 7 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 =
          if wireVal (evalDAG w gs) sel then wireVal (evalDAG w gs) t else wireVal (evalDAG w gs) f := by
  obtain ⟨h1, hu1, hl1, hv1⟩ := emitAnd_spec hwf hs ht
  obtain ⟨h2, hu2, hl2, hv2⟩ := emitNot_spec h1.wf (u := sel) (by omega)
  obtain ⟨h3, hu3, hl3, hv3⟩ := emitAnd_spec h2.wf hu2 (v := f) (by omega)
  obtain ⟨h4, hu4, hl4, hv4⟩ := emitOr_spec h3.wf (u := (emitAnd m gs sel t).2) (by omega) hu3
  have h12 := h1.trans h2
  have h13 := h12.trans h3
  refine ⟨h13.trans h4, hu4, by dsimp only [emitMux]; omega, fun w hw => ?_⟩
  dsimp only [emitMux]
  rw [hv4 w hw, (h2.trans h3).preserves w hw _ hu1, hv1 w hw, hv3 w hw, hv2 w hw,
    h1.preserves w hw sel hs, h12.preserves w hw f hf]
  cases wireVal (evalDAG w gs) sel <;> cases wireVal (evalDAG w gs) t <;>
    cases wireVal (evalDAG w gs) f <;> rfl

/-- Emits the fold-disjunction of wire list `ws` seeded with `fWire` (which should evaluate to `false`). -/
def emitOrList (m fWire : Nat) (gs₀ : List BGate) (ws : List Nat) : List BGate × Nat :=
  ws.foldl (fun acc u => emitOr m acc.1 acc.2 u) (gs₀, fWire)



private theorem emitOrList_spec {m fWire : Nat} {gs₀ : List BGate} {ws : List Nat}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (hws : ∀ u ∈ ws, u < m + gs₀.length) :
    let r := emitOrList m fWire gs₀ ws
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs₀.length + 4 * ws.length ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 =
          (wireVal (evalDAG w gs₀) fWire || ws.any fun u => wireVal (evalDAG w gs₀) u) := by
  induction ws generalizing gs₀ fWire with
  | nil =>
      exact ⟨ExtendsDAG.refl hwf₀, hf, by simp [emitOrList], fun w _ => by simp [emitOrList]⟩
  | cons u tl ih =>
      have hu : u < m + gs₀.length := hws u (by simp)
      obtain ⟨h1, ho1, hl1, hv1⟩ := emitOr_spec hwf₀ hf hu
      have htl : ∀ v ∈ tl, v < m + (emitOr m gs₀ fWire u).1.length := fun v hv => by
        have := hws v (by simp [hv]); omega
      obtain ⟨h2, ho2, hl2, hv2⟩ := ih h1.wf ho1 htl
      have hstep : emitOrList m fWire gs₀ (u :: tl) =
          emitOrList m (emitOr m gs₀ fWire u).2 (emitOr m gs₀ fWire u).1 tl := rfl
      refine ⟨h1.trans (hstep ▸ h2), hstep ▸ ho2, ?_, fun w hw => ?_⟩
      · rw [hstep, hl2, hl1, List.length_cons]; omega
      · rw [hstep, hv2 w hw, hv1 w hw, List.any_cons, Bool.or_assoc]
        congr 2
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr fun v => and_congr_right fun hv => by
          rw [h1.preserves w hw v (hws v (by simp [hv]))]

/-- Emits `k` indexed wires by threading a DAG state through `step ctx (gs, 0)`, ..., `step ctx (gs, k - 1)`. -/
def emitMapRange {α : Type} (step : α → List BGate × Nat → List BGate × Nat)
    (ctx : α) (gs₀ : List BGate) : Nat → List BGate × List Nat
  | 0 => (gs₀, [])
  | k + 1 =>
      let prev := emitMapRange step ctx gs₀ k
      let r := step ctx (prev.1, k)
      (r.1, prev.2 ++ [r.2])

private theorem emitMapRange_spec {α : Type} {m C k : Nat}
    {step : α → List BGate × Nat → List BGate × Nat} {ctx : α} {gs₀ : List BGate}
    {R : Word → Nat → Bool → Prop} (hwf₀ : wfDAG m gs₀)
    (hstep : ∀ gs i, ExtendsDAG m gs₀ gs → i < k →
      let r := step ctx (gs, i)
      ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs.length + C ∧
        ∀ w : Word, w.length = m → R w i (wireVal (evalDAG w r.1) r.2)) :
    let res := emitMapRange step ctx gs₀ k
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = k ∧
      (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + k * C ∧
      ∀ w : Word, w.length = m → ∀ i < k, ∀ d : Nat,
        R w i (wireVal (evalDAG w res.1) (wireAt res.2 d i)) := by
  induction k with
  | zero => exact ⟨ExtendsDAG.refl hwf₀, rfl, by simp [emitMapRange], by simp [emitMapRange], fun _ _ _ h _ => by omega⟩
  | succ k ih =>
      obtain ⟨hext1, hlen1, hmem1, hcnt1, hev1⟩ := ih (fun gs i hg hi => hstep gs i hg (Nat.lt_succ_of_lt hi))
      set prev := emitMapRange step ctx gs₀ k
      obtain ⟨hext2, hlt2, hcnt2, hev2⟩ := hstep prev.1 k hext1 (Nat.lt_succ_self k)
      set r := step ctx (prev.1, k)
      have hres1 : (emitMapRange step ctx gs₀ (k + 1)).1 = r.1 := rfl
      have hres2 : (emitMapRange step ctx gs₀ (k + 1)).2 = prev.2 ++ [r.2] := rfl
      refine ⟨hext1.trans hext2, by rw [hres2]; simp [hlen1], ?_, by rw [hres1, Nat.succ_mul]; omega, ?_⟩
      · intro u hu; rw [hres1]; rw [hres2, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu1 | rfl; · exact hext2.lt (hmem1 u hu1)
        · exact hlt2
      · intro w hw i hi d; rw [hres1, hres2]
        by_cases hik : i < k
        · have hprev_i : wireAt (prev.2 ++ [r.2]) d i = wireAt prev.2 d i := by
            simp [wireAt, List.getElem?_append_left (by omega : i < prev.2.length)]
          have hu_lt : wireAt prev.2 d i < m + prev.1.length := by
            have hget : prev.2[i]? = some (prev.2[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
            simpa [wireAt, hget] using hmem1 _ (List.getElem_mem _)
          rw [hprev_i, hext2.preserves w hw _ hu_lt]; exact hev1 w hw i hik d
        · obtain rfl : i = k := by omega
          have hlast : wireAt (prev.2 ++ [r.2]) d i = r.2 := by
            simp [wireAt, List.getElem?_append_right (by omega : prev.2.length ≤ i), hlen1]
          rw [hlast]; exact hev2 w hw

section PrimrecEmit
open Primrec

private theorem emitGate_primrec :
    Primrec (fun p : Nat × (List BGate × BGate) => emitGate p.1 p.2.1 p.2.2) :=
  (list_cons.comp (snd.comp snd) (fst.comp snd)).pair
    (nat_add.comp fst (list_length.comp (fst.comp snd)))

private theorem emitConst_primrec :
    Primrec (fun p : Nat × (List BGate × Bool) => emitConst p.1 p.2.1 p.2.2) :=
  (emitGate_primrec.comp <| fst.pair <| (fst.comp snd).pair <|
    (cond (snd.comp snd) (const 1) (const 0)).pair
      (const (0, 0))).of_eq fun ⟨_, _, b⟩ => by cases b <;> rfl

private theorem emitNot_primrec :
    Primrec (fun p : Nat × (List BGate × Nat) => emitNot p.1 p.2.1 p.2.2) :=
  emitGate_primrec.comp <| fst.pair <| (fst.comp snd).pair <|
    (const 2).pair ((snd.comp snd).pair (const 0))

private theorem emitAnd_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × Nat)) => emitAnd p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  emitGate_primrec.comp <| fst.pair <| (fst.comp snd).pair <|
    (const 3).pair (snd.comp snd)

private theorem emitOr_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × Nat)) => emitOr p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := Nat × (List BGate × (Nat × Nat))
  have m : Primrec (fun p : Dom => p.1) := fst
  have gs : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  have u : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun p : Dom => p.2.2.2) := snd.comp (snd.comp snd)
  have r1 := emitNot_primrec.comp (m.pair (gs.pair u))
  have r2 := emitNot_primrec.comp (m.pair ((fst.comp r1).pair v))
  have r3 := emitAnd_primrec.comp
    (m.pair ((fst.comp r2).pair ((snd.comp r1).pair (snd.comp r2))))
  exact emitNot_primrec.comp (m.pair ((fst.comp r3).pair (snd.comp r3)))

private theorem emitMux_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × (Nat × Nat))) =>
      emitMux p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let Dom := Nat × (List BGate × (Nat × (Nat × Nat)))
  have m : Primrec (fun p : Dom => p.1) := fst
  have gs : Primrec (fun p : Dom => p.2.1) := fst.comp snd
  have sel : Primrec (fun p : Dom => p.2.2.1) := fst.comp (snd.comp snd)
  have t : Primrec (fun p : Dom => p.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have f : Primrec (fun p : Dom => p.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have r1 := emitAnd_primrec.comp (m.pair (gs.pair (sel.pair t)))
  have r2 := emitNot_primrec.comp (m.pair ((fst.comp r1).pair sel))
  have r3 := emitAnd_primrec.comp
    (m.pair ((fst.comp r2).pair ((snd.comp r2).pair f)))
  exact emitOr_primrec.comp
    (m.pair ((fst.comp r3).pair ((snd.comp r1).pair (snd.comp r3))))

private theorem emitOrList_primrec :
    Primrec (fun p : (Nat × Nat) × (List BGate × List Nat) =>
      emitOrList p.1.1 p.1.2 p.2.1 p.2.2) :=
  list_foldl (snd.comp snd)
    ((fst.comp snd).pair (snd.comp fst))
    (emitOr_primrec.comp <|
      (fst.comp (fst.comp fst)).pair
        ((fst.comp (fst.comp snd)).pair
          ((snd.comp (fst.comp snd)).pair
            (snd.comp snd)))).to₂

private theorem emitMapRange_primrec {α : Type} [Primcodable α]
    {step : α → List BGate × Nat → List BGate × Nat} (hstep : Primrec₂ step) :
    Primrec (fun p : α × (List BGate × Nat) => emitMapRange step p.1 p.2.1 p.2.2) := by
  let Dom := (α × (List BGate × Nat)) × (Nat × (List BGate × List Nat))
  have ctx : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have idx : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have accGs : Primrec (fun x : Dom => x.2.2.1) := fst.comp (snd.comp snd)
  have accWs : Primrec (fun x : Dom => x.2.2.2) := snd.comp (snd.comp snd)
  have r := hstep.comp ctx (accGs.pair idx)
  refine (Primrec.nat_rec' (snd.comp snd)
    ((fst.comp snd).pair (const ([] : List Nat)))
    ((fst.comp r).pair (list_concat.comp accWs (snd.comp r))).to₂).of_eq
    fun ⟨ctxv, gs₀, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [emitMapRange, ← ih]

end PrimrecEmit

/-! ### Flat-Window `BinaryMachine` Simulation -/

/-- Totalized single-step transition of `BinaryMachine.Program`: advances by `BinaryMachine.step`, or stays put on halting/undefined transitions. -/
def stepOrStay (p : BinaryMachine.Program) (c : BinaryMachine.Config) : BinaryMachine.Config :=
  (BinaryMachine.step p c).getD c

private theorem boundedRun_fst_eq_iterate (p : BinaryMachine.Program) (t : Nat)
    (c : BinaryMachine.Config) :
    (BinaryMachine.boundedRun p t c).1 = (stepOrStay p)^[t] c := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [BinaryMachine.boundedRun_succ, Function.iterate_succ_apply', ← ih]
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p t c).1 <;>
        simp [BinaryMachine.tick, stepOrStay, hs]

private theorem toConfig_stepOrStay_eq {p : BinaryMachine.Program}
    {c₁ c₂ : BinaryMachine.Config}
    (h : BinaryMachine.toConfig c₁ = BinaryMachine.toConfig c₂) :
    BinaryMachine.toConfig (stepOrStay p c₁) = BinaryMachine.toConfig (stepOrStay p c₂) := by
  have hstep : (BinaryMachine.step p c₁).map BinaryMachine.toConfig =
      (BinaryMachine.step p c₂).map BinaryMachine.toConfig := by
    rw [BinaryMachine.step_corresponds, BinaryMachine.step_corresponds, h]
  cases hs₁ : BinaryMachine.step p c₁ <;> cases hs₂ : BinaryMachine.step p c₂
  · simp [stepOrStay, hs₁, hs₂, h]
  · simp [hs₁, hs₂] at hstep
  · simp [hs₁, hs₂] at hstep
  · simp only [stepOrStay, hs₁, hs₂, Option.getD_some]
    simpa [hs₁, hs₂] using hstep

private theorem toConfig_iterate_stepOrStay {p : BinaryMachine.Program} (t : Nat)
    {c₁ c₂ : BinaryMachine.Config}
    (h : BinaryMachine.toConfig c₁ = BinaryMachine.toConfig c₂) :
    BinaryMachine.toConfig ((stepOrStay p)^[t] c₁) =
      BinaryMachine.toConfig ((stepOrStay p)^[t] c₂) := by
  induction t with
  | zero => exact h
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact toConfig_stepOrStay_eq ih

private theorem haltOutput_of_toConfig_eq {p : BinaryMachine.Program}
    {c₁ c₂ : BinaryMachine.Config}
    (h : BinaryMachine.toConfig c₁ = BinaryMachine.toConfig c₂) :
    BinaryMachine.haltOutput p c₁ = BinaryMachine.haltOutput p c₂ := by
  injection h with hq ht
  have hh : c₁.2.2.1 = c₂.2.2.1 := by
    simpa [BinaryMachine.toTape] using congrArg Turing.Tape.head ht
  simp [BinaryMachine.haltOutput, hq, hh]

/-- Embeds a flat tape window `(cells, pos)` into `BinaryMachine.TapeData` with blank padding outside the window. -/
def windowTapeData (cells : List BinaryMachine.Symbol) (pos : Nat) : BinaryMachine.TapeData :=
  ((cells.take pos).reverse, (cells[pos]?).getD none, cells.drop (pos + 1))

/-- Initial flat tape window of length `2 * T + inp.length + 2`: `T` leading blanks, `inp.map some`, and `T + 2` trailing blanks (head starts at index `T`). -/
def initWindowCells (inp : Word) (T : Nat) : List BinaryMachine.Symbol :=
  List.replicate T none ++ inp.map some ++ List.replicate (T + 2) none

private theorem listBlank_append_replicate_none (xs : List BinaryMachine.Symbol) (k : Nat) :
    Turing.ListBlank.mk (xs ++ List.replicate k none) = Turing.ListBlank.mk xs := by
  apply Turing.ListBlank.ext; intro i
  simp only [Turing.ListBlank.nth_mk, List.getI_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi]
  · have hxs : xs[i]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), hxs]
    let rep : List BinaryMachine.Symbol := List.replicate k none
    change (rep[i - xs.length]?).getD default = default
    rcases h : rep[i - xs.length]? with _ | s
    · rfl
    · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? h)).2; rfl

private theorem toConfig_initWindow (inp : Word) (T : Nat) :
    BinaryMachine.toConfig (0, windowTapeData (initWindowCells inp T) T) =
      BinaryMachine.toConfig (BinaryMachine.initial inp) := by
  let ic := initWindowCells inp T
  have htake : ic.take T = List.replicate T none := by
    simp [ic, initWindowCells, List.append_assoc]
  have hleft : Turing.ListBlank.mk (ic.take T).reverse = Turing.ListBlank.mk [] := by
    rw [htake, List.reverse_replicate]
    simpa using listBlank_append_replicate_none [] T
  have hdropT : ic.drop T = inp.map some ++ List.replicate (T + 2) none := by
    simp [ic, initWindowCells, List.append_assoc]
  have hgetT : (ic[T]?).getD none = (inp.map some).head?.getD none := by
    let dt := ic.drop T
    have h0 : ic[T]? = dt[0]? := by simp [dt, List.getElem?_drop]
    have hdt : dt = inp.map some ++ List.replicate (T + 2) none := hdropT
    rw [h0]
    cases inp <;> simp [hdt, List.replicate_succ]
  have hdropT1 : ic.drop (T + 1) = (ic.drop T).tail := by
    rw [← List.tail_drop]
  have hright : Turing.ListBlank.mk (ic.drop (T + 1)) =
      Turing.ListBlank.mk (inp.map some).tail := by
    rw [hdropT1, hdropT]
    cases inp with
    | nil =>
        simpa [List.replicate_succ] using listBlank_append_replicate_none [] (T + 1)
    | cons b bs =>
        simpa using listBlank_append_replicate_none (bs.map some) (T + 2)
  change BinaryMachine.toConfig (0, windowTapeData ic T) = _
  simp [BinaryMachine.toConfig, BinaryMachine.initial, BinaryMachine.toTape,
    windowTapeData, hgetT, hleft, hright]

private theorem windowTapeData_write (cells : List BinaryMachine.Symbol) (pos : Nat)
    (hpos : pos < cells.length) (s : BinaryMachine.Symbol) :
    BinaryMachine.write s (windowTapeData cells pos) = windowTapeData (cells.set pos s) pos := by
  have htake : (cells.set pos s).take pos = cells.take pos := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hip : pos ≠ i := by simp at hi1; omega
    simp [List.getElem_take, List.getElem_set, hip]
  have hdrop : (cells.set pos s).drop (pos + 1) = cells.drop (pos + 1) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hip : pos ≠ pos + 1 + i := by omega
    simp [List.getElem_drop, List.getElem_set, hip]
  simp [BinaryMachine.write, windowTapeData, htake, hdrop, hpos]

private theorem windowTapeData_left (cells : List BinaryMachine.Symbol) (pos : Nat)
    (h1 : 1 ≤ pos) (h2 : pos < cells.length) :
    BinaryMachine.left (windowTapeData cells pos) = windowTapeData cells (pos - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, pos = k + 1 := ⟨pos - 1, by omega⟩
  have hk : k < cells.length := by omega
  have htake : (cells.take (k + 1)).reverse = cells[k] :: (cells.take k).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  have hdrop : cells.drop (k + 1) = cells[k + 1] :: cells.drop (k + 2) :=
    List.drop_eq_getElem_cons h2
  dsimp only [BinaryMachine.left, windowTapeData]
  simp only [Nat.add_sub_cancel]
  rw [htake, hdrop]
  simp [hk, h2]

private theorem windowTapeData_right (cells : List BinaryMachine.Symbol) (pos : Nat)
    (h : pos + 1 < cells.length) :
    BinaryMachine.right (windowTapeData cells pos) = windowTapeData cells (pos + 1) := by
  have hp : pos < cells.length := by omega
  have htake : (cells.take (pos + 1)).reverse = cells[pos] :: (cells.take pos).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  have hdrop : cells.drop (pos + 1) = cells[pos + 1] :: cells.drop (pos + 2) :=
    List.drop_eq_getElem_cons h
  dsimp only [BinaryMachine.right, windowTapeData]
  rw [htake, hdrop]
  simp [hp, h]

/-- Returns `true` for the five non-halting `BinaryMachine` action opcodes (`1` = left, `2` = right, `3` = write blank, `4` = write `false`, `5` = write `true`). -/
def validActionOp : Nat → Bool
  | 1 | 2 | 3 | 4 | 5 => true
  | _ => false

/-- Classifies the transition `(q, sym)` in `p` as `(nextState, op)`, mapping halting or out-of-range transitions to stay-put `(q, 0)`. -/
def classifyTrans (p : BinaryMachine.Program) (q : Nat) (sym : BinaryMachine.Symbol) :
    Nat × Nat :=
  match BinaryMachine.lookup p q sym with
  | some (q', op) => if q' < p.length && validActionOp op then (q', op) else (q, 0)
  | none => (q, 0)

/-- Returns `true` iff program `p` has a halting transition (`op = 0`) from state `q` on head symbol `some true`. -/
def acceptsState (p : BinaryMachine.Program) (q : Nat) : Bool :=
  match BinaryMachine.lookup p q (some true) with
  | some (_, 0) => true
  | _ => false

/-- Applies classified action opcode `op` to flat-window head position `pos` and cell array `cells`. -/
def applyWindowOp (op pos : Nat) (cells : List BinaryMachine.Symbol) :
    Nat × List BinaryMachine.Symbol :=
  match op with
  | 1 => (pos - 1, cells)
  | 2 => (pos + 1, cells)
  | 3 => (pos, cells.set pos none)
  | 4 => (pos, cells.set pos (some false))
  | 5 => (pos, cells.set pos (some true))
  | _ => (pos, cells)

/-- One flat-window transition step of program `p` on `(q, (pos, cells))`. -/
def windowStep (p : BinaryMachine.Program)
    (st : Nat × (Nat × List BinaryMachine.Symbol)) :
    Nat × (Nat × List BinaryMachine.Symbol) :=
  let qo := classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)
  (qo.1, applyWindowOp qo.2 st.2.1 st.2.2)

private theorem classifyTrans_spec (p : BinaryMachine.Program) (q : Nat)
    (t : BinaryMachine.TapeData) (hq : q < p.length + 1) :
    let qo := classifyTrans p q t.2.1
    qo.1 < p.length + 1 ∧ qo.2 ≤ 5 ∧
      stepOrStay p (q, t) =
        match qo.2 with
        | 1 => (qo.1, BinaryMachine.left t)
        | 2 => (qo.1, BinaryMachine.right t)
        | 3 => (qo.1, BinaryMachine.write none t)
        | 4 => (qo.1, BinaryMachine.write (some false) t)
        | 5 => (qo.1, BinaryMachine.write (some true) t)
        | _ => (qo.1, t) := by
  dsimp only [classifyTrans, stepOrStay, BinaryMachine.step]
  change (match BinaryMachine.lookup p q t.2.1 with
      | some (q', op) => if q' < p.length && validActionOp op then (q', op) else (q, 0)
      | none => (q, 0)).1 < p.length + 1 ∧ _
  rcases hl : BinaryMachine.lookup p q t.2.1 with _ | ⟨q', op⟩
  · exact ⟨hq, Nat.zero_le 5, rfl⟩
  · simp only [Option.bind_some]
    by_cases hq' : q' < p.length
    · match op with
      | 0 => simp [hq', validActionOp, BinaryMachine.action, hq]
      | 1 | 2 | 3 | 4 | 5 =>
          exact ⟨by simp [hq', validActionOp]; omega, by simp [hq', validActionOp],
            by simp [hq', validActionOp, BinaryMachine.action]⟩
      | k + 6 =>
          have hk (j) (hj : decide (j ≤ 5) = true) : k + 6 ≠ j := by have := of_decide_eq_true hj; omega
          simp [hq', validActionOp, BinaryMachine.action, hq, hk 1 rfl, hk 2 rfl, hk 3 rfl, hk 4 rfl, hk 5 rfl]
    · simp [hq', hq]

private theorem windowStep_spec (p : BinaryMachine.Program) (q pos : Nat)
    (cells : List BinaryMachine.Symbol)
    (hq : q < p.length + 1) (h1 : 1 ≤ pos) (h2 : pos + 1 < cells.length) :
    let st' := windowStep p (q, (pos, cells))
    st'.1 < p.length + 1 ∧ pos - 1 ≤ st'.2.1 ∧ st'.2.1 ≤ pos + 1 ∧
      st'.2.2.length = cells.length ∧
      (st'.1, windowTapeData st'.2.2 st'.2.1) =
        stepOrStay p (q, windowTapeData cells pos) := by
  have hp : pos < cells.length := by omega
  obtain ⟨hq', hop_le, hstep⟩ := classifyTrans_spec p q (windowTapeData cells pos) hq
  have hhead : (windowTapeData cells pos).2.1 = (cells[pos]?).getD none := rfl
  rw [hhead] at hq' hop_le hstep
  dsimp only [windowStep]
  rcases hqo : classifyTrans p q ((cells[pos]?).getD none) with ⟨qn, op⟩
  rw [hqo] at hq' hop_le hstep
  rw [hstep]
  match op with
  | 0 => exact ⟨hq', by simp [applyWindowOp], by simp [applyWindowOp], rfl, rfl⟩
  | 1 =>
      exact ⟨hq', by simp [applyWindowOp], by simp [applyWindowOp]; omega, rfl,
        by simp [applyWindowOp, windowTapeData_left cells pos h1 hp]⟩
  | 2 =>
      exact ⟨hq', by simp [applyWindowOp]; omega, by simp [applyWindowOp], rfl,
        by simp [applyWindowOp, windowTapeData_right cells pos h2]⟩
  | 3 =>
      exact ⟨hq', by simp [applyWindowOp], by simp [applyWindowOp], by simp [applyWindowOp],
        by simp [applyWindowOp, windowTapeData_write cells pos hp none]⟩
  | 4 =>
      exact ⟨hq', by simp [applyWindowOp], by simp [applyWindowOp], by simp [applyWindowOp],
        by simp [applyWindowOp, windowTapeData_write cells pos hp (some false)]⟩
  | 5 =>
      exact ⟨hq', by simp [applyWindowOp], by simp [applyWindowOp], by simp [applyWindowOp],
        by simp [applyWindowOp, windowTapeData_write cells pos hp (some true)]⟩
  | k + 6 => omega

private theorem windowStep_iterate_spec (p : BinaryMachine.Program) (inp : Word) (T t : Nat)
    (ht : t ≤ T) :
    let st := (windowStep p)^[t] (0, (T, initWindowCells inp T))
    st.1 < p.length + 1 ∧ T - t ≤ st.2.1 ∧ st.2.1 ≤ T + t ∧
      st.2.2.length = 2 * T + inp.length + 2 ∧
      (st.1, windowTapeData st.2.2 st.2.1) =
        (stepOrStay p)^[t] (0, windowTapeData (initWindowCells inp T) T) := by
  induction t with
  | zero =>
      dsimp only [Function.iterate_zero, id]
      refine ⟨by omega, by omega, by omega, ?_, rfl⟩
      simp [initWindowCells]; omega
  | succ t ih =>
      obtain ⟨hq, hlo, hhi, hlen, heq⟩ := ih (by omega)
      rcases hst : (windowStep p)^[t] (0, (T, initWindowCells inp T)) with ⟨q, pos, cells⟩
      rw [hst] at hq hlo hhi hlen heq
      dsimp only at hq hlo hhi hlen heq
      obtain ⟨hq', hlo', hhi', hlen', hstep⟩ := windowStep_spec p q pos cells hq
        (by omega) (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst, ← heq]
      exact ⟨hq', by omega, by omega, hlen'.trans hlen, hstep⟩

private theorem haltOutput_eq_some_true_iff (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    BinaryMachine.haltOutput p c = some true ↔
      c.2.2.1 = some true ∧ acceptsState p c.1 = true := by
  rcases c with ⟨q, l, sym, r⟩
  cases sym with
  | none =>
      simp only [BinaryMachine.haltOutput, reduceCtorEq, false_and, iff_false]
      cases BinaryMachine.lookup p q none <;> simp
  | some b =>
      cases b with
      | false =>
          simp only [BinaryMachine.haltOutput, Option.some.injEq, Bool.false_eq_true, false_and, iff_false]
          rcases BinaryMachine.lookup p q (some false) with _ | ⟨q', op⟩
          · simp
          · by_cases h : op = 0 <;> simp [h]
      | true =>
          simp only [BinaryMachine.haltOutput, acceptsState, true_and]
          rcases BinaryMachine.lookup p q (some true) with _ | ⟨q', op⟩
          · simp
          · match op with
            | 0 => simp
            | _ + 1 => simp

private theorem evaluate_eq_some_true_iff_windowStep (p : BinaryMachine.Program) (inp : Word) (T : Nat) :
    BinaryMachine.evaluate p inp T = some true ↔
      let st := (windowStep p)^[T] (0, (T, initWindowCells inp T))
      (st.2.2[st.2.1]?).getD none = some true ∧ acceptsState p st.1 = true := by
  obtain ⟨_, _, _, _, heq⟩ := windowStep_iterate_spec p inp T T (Nat.le_refl T)
  have hcfg := toConfig_iterate_stepOrStay (p := p) T (toConfig_initWindow inp T)
  rw [BinaryMachine.evaluate, boundedRun_fst_eq_iterate,
    ← haltOutput_of_toConfig_eq hcfg, ← heq, haltOutput_eq_some_true_iff]
  rfl

/-! ### Tableau Circuit Compiler -/

/-- Indexed gate-emitter step for `emitDot`, emitting `xs[i] && ys[i]`. -/
def dotAndStep (ctx : (Nat × Nat) × (List Nat × List Nat)) (gi : List BGate × Nat) :
    List BGate × Nat :=
  emitAnd ctx.1.1 gi.1 (wireAt ctx.2.1 ctx.1.2 gi.2) (wireAt ctx.2.2 ctx.1.2 gi.2)

/-- Emits the Boolean inner product `⋁_{i < K} (xs[i] ∧ ys[i])`, acting as a one-hot multiplexer when `xs` is one-hot. -/
def emitDot (m fWire : Nat) (gs₀ : List BGate) (xs ys : List Nat) (K : Nat) :
    List BGate × Nat :=
  let mr := emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K
  emitOrList m fWire mr.1 mr.2

private theorem emitDot_spec {m fWire K : Nat} {gs₀ : List BGate} {xs ys : List Nat}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hxs : ∀ u ∈ xs, u < m + gs₀.length) (hys : ∀ u ∈ ys, u < m + gs₀.length) :
    let r := emitDot m fWire gs₀ xs ys K
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs₀.length + 5 * K ∧
      ∀ (w : Word) (_ : w.length = m) (idx : Nat), idx < K →
        wireVal (evalDAG w gs₀) fWire = false →
        (∀ i < K, wireVal (evalDAG w gs₀) (wireAt xs fWire i) = decide (i = idx)) →
        wireVal (evalDAG w r.1) r.2 = wireVal (evalDAG w gs₀) (wireAt ys fWire idx) := by
  have hmr := emitMapRange_spec (C := 1) (k := K) (step := dotAndStep) (ctx := ((m, fWire), (xs, ys)))
    (R := fun w i b => b = (wireVal (evalDAG w gs₀) (wireAt xs fWire i) && wireVal (evalDAG w gs₀) (wireAt ys fWire i)))
    hwf₀ fun gs i hg _ => by
      have hu0 := wireAt_lt hf hxs i; have hv0 := wireAt_lt hf hys i
      obtain ⟨he, hlt, hlen, hev⟩ := emitAnd_spec hg.wf (hg.lt hu0) (hg.lt hv0)
      refine ⟨he, hlt, by dsimp [dotAndStep]; omega, fun w hw => ?_⟩
      rw [dotAndStep, hev w hw, hg.preserves w hw _ hu0, hg.preserves w hw _ hv0]
  obtain ⟨hext1, hlen1, hmem1, hcnt1, hev1⟩ := hmr
  set mr := emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K
  have hf1 := hext1.lt hf
  obtain ⟨hext2, hlt2, hl2, hev2⟩ := emitOrList_spec hext1.wf hf1 hmem1
  have hed : emitDot m fWire gs₀ xs ys K = emitOrList m fWire mr.1 mr.2 := rfl
  refine ⟨hext1.trans (hed ▸ hext2), hed ▸ hlt2, by rw [hed]; omega,
    fun w hw idx hidx hf_val hxs_val => ?_⟩
  rw [hed, hev2 w hw, hext1.preserves w hw fWire hf, hf_val, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, htrue⟩
    have hiK : i < K := by omega
    have hw_at : wireAt mr.2 0 i = mr.2[i] := by simp [wireAt, hi]
    rw [← hw_at, hev1 w hw i hiK 0, hxs_val i hiK, Bool.and_eq_true, decide_eq_true_eq] at htrue
    exact htrue.1 ▸ htrue.2
  · intro hy
    have hidx_mr : idx < mr.2.length := by omega
    refine ⟨mr.2[idx], ⟨idx, hidx_mr, rfl⟩, ?_⟩
    have hw_at : wireAt mr.2 0 idx = mr.2[idx] := by simp [wireAt, hidx_mr]
    rw [← hw_at, hev1 w hw idx hidx 0, hxs_val idx hidx]
    simp [hy]

/-- Tests whether `classifyTrans p q sym` matches `target` on next state (`mode = 0`) or action opcode (`mode ≠ 0`). -/
def transTargetMatch (p : BinaryMachine.Program) (mode target q : Nat)
    (sym : BinaryMachine.Symbol) : Bool :=
  let qo := classifyTrans p q sym
  if mode == 0 then qo.1 == target else qo.2 == target

/-- Context tuple `((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2)))))` passed to `stateRowStep`. -/
abbrev StateRowCtx :=
  (BinaryMachine.Program × (Nat × Nat)) × (Nat × (Nat × (Nat × (Nat × Nat))))

/-- For a fixed control state `q`, emits a wire that holds iff the current one-hot head symbol `(sym0, sym1, sym2)` satisfies `transTargetMatch p mode target q`. -/
def stateRowStep (ctx : StateRowCtx) (gi : List BGate × Nat) : List BGate × Nat :=
  let p := ctx.1.1; let mode := ctx.1.2.1; let target := ctx.1.2.2
  let m := ctx.2.1; let fWire := ctx.2.2.1
  let sym0 := ctx.2.2.2.1; let sym1 := ctx.2.2.2.2.1; let sym2 := ctx.2.2.2.2.2
  let q := gi.2
  let w0 := if transTargetMatch p mode target q none then sym0 else fWire
  let w1 := if transTargetMatch p mode target q (some false) then sym1 else fWire
  let w2 := if transTargetMatch p mode target q (some true) then sym2 else fWire
  let r1 := emitOr m gi.1 w0 w1
  emitOr m r1.1 r1.2 w2

/-- Emits a wire evaluating `transTargetMatch p mode target curQ curSym` from one-hot state wires `qWires` and one-hot head-symbol wires `(sym0, sym1, sym2)`. -/
def emitStateSymPred (p : BinaryMachine.Program) (mode target m fWire sym0 sym1 sym2 : Nat)
    (qWires : List Nat) (Q : Nat) (gs₀ : List BGate) : List BGate × Nat :=
  let mr := emitMapRange stateRowStep
    ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) gs₀ Q
  emitDot m fWire mr.1 qWires mr.2 Q

private theorem emitStateSymPred_spec (p : BinaryMachine.Program)
    (mode target m fWire sym0 sym1 sym2 Q : Nat) (qWires : List Nat) (gs₀ : List BGate)
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hs0 : sym0 < m + gs₀.length) (hs1 : sym1 < m + gs₀.length) (hs2 : sym2 < m + gs₀.length)
    (hqw : ∀ u ∈ qWires, u < m + gs₀.length) :
    let r := emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs₀.length + 13 * Q ∧
      ∀ (w : Word) (_ : w.length = m) (curQ : Nat) (curSym : BinaryMachine.Symbol),
        curQ < Q →
        wireVal (evalDAG w gs₀) fWire = false →
        wireVal (evalDAG w gs₀) sym0 = decide (curSym = none) →
        wireVal (evalDAG w gs₀) sym1 = decide (curSym = some false) →
        wireVal (evalDAG w gs₀) sym2 = decide (curSym = some true) →
        (∀ q < Q, wireVal (evalDAG w gs₀) (wireAt qWires fWire q) = decide (q = curQ)) →
        wireVal (evalDAG w r.1) r.2 = transTargetMatch p mode target curQ curSym := by
  let ctx : StateRowCtx := ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2)))))
  let rowVal (w : Word) (q : Nat) : Bool :=
    ((if transTargetMatch p mode target q none
        then wireVal (evalDAG w gs₀) sym0 else wireVal (evalDAG w gs₀) fWire) ||
      (if transTargetMatch p mode target q (some false)
        then wireVal (evalDAG w gs₀) sym1 else wireVal (evalDAG w gs₀) fWire)) ||
      (if transTargetMatch p mode target q (some true)
        then wireVal (evalDAG w gs₀) sym2 else wireVal (evalDAG w gs₀) fWire)
  have hmr := emitMapRange_spec (C := 8) (k := Q) (step := stateRowStep) (ctx := ctx)
    (R := fun w q b => b = rowVal w q) hwf₀ fun gs q hg _ => by
      let w0 := if transTargetMatch p mode target q none then sym0 else fWire
      let w1 := if transTargetMatch p mode target q (some false) then sym1 else fWire
      let w2 := if transTargetMatch p mode target q (some true) then sym2 else fWire
      have hw0_0 : w0 < m + gs₀.length := by dsimp [w0]; split_ifs <;> assumption
      have hw1_0 : w1 < m + gs₀.length := by dsimp [w1]; split_ifs <;> assumption
      have hw2_0 : w2 < m + gs₀.length := by dsimp [w2]; split_ifs <;> assumption
      obtain ⟨h1, ho1, hl1, hv1⟩ := emitOr_spec hg.wf (hg.lt hw0_0) (hg.lt hw1_0)
      obtain ⟨h2, ho2, hl2, hv2⟩ := emitOr_spec h1.wf ho1 (h1.lt (hg.lt hw2_0))
      refine ⟨h1.trans h2, ho2, by rw [show (stateRowStep ctx (gs, q)).1.length = _ from hl2]; omega, fun w hw => ?_⟩
      rw [stateRowStep, hv2 w hw, hv1 w hw, h1.preserves w hw w2 (hg.lt hw2_0),
        hg.preserves w hw w0 hw0_0, hg.preserves w hw w1 hw1_0, hg.preserves w hw w2 hw2_0]
      dsimp only [rowVal, w0, w1, w2]; split_ifs <;> rfl
  obtain ⟨hext1, hlen1, hmem1, hcnt1, hev1⟩ := hmr
  set mr := emitMapRange stateRowStep ctx gs₀ Q
  have hf1 := hext1.lt hf; have hqw1 := hext1.all_lt hqw
  obtain ⟨hext2, hlt2, hcnt2, hev2⟩ := emitDot_spec (K := Q) hext1.wf hf1 hqw1 hmem1
  have hess : emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀ =
      emitDot m fWire mr.1 qWires mr.2 Q := rfl
  refine ⟨hext1.trans (hess ▸ hext2), hess ▸ hlt2, by rw [hess]; omega,
    fun w hw curQ curSym hcurQ hf_val hs0_val hs1_val hs2_val hqw_val => ?_⟩
  rw [hess]
  have hf1_val : wireVal (evalDAG w mr.1) fWire = false :=
    (hext1.preserves w hw fWire hf).trans hf_val
  have hqw1_val : ∀ q < Q, wireVal (evalDAG w mr.1) (wireAt qWires fWire q) = decide (q = curQ) :=
    fun q hq => (hext1.preserves w hw _ (wireAt_lt hf hqw q)).trans (hqw_val q hq)
  rw [hev2 w hw curQ hcurQ hf1_val hqw1_val, hev1 w hw curQ hcurQ fWire]
  dsimp only [rowVal]
  rw [hf_val, hs0_val, hs1_val, hs2_val]
  rcases curSym with _ | (_ | _) <;>
    cases transTargetMatch p mode target curQ none <;>
    cases transTargetMatch p mode target curQ (some false) <;>
    cases transTargetMatch p mode target curQ (some true) <;> rfl

/-- Context tuple `((m, fWire), ((staysPos, (moveLeft, moveRight)), (W, posWires)))` passed to `posUpdateStep`. -/
abbrev PosUpdateCtx := (Nat × Nat) × ((Nat × (Nat × Nat)) × (Nat × List Nat))

/-- Emits the next one-hot head-position wire for cell `i` from stay/left/right control wires and neighboring position wires. -/
def posUpdateStep (ctx : PosUpdateCtx) (gi : List BGate × Nat) : List BGate × Nat :=
  let m := ctx.1.1; let fWire := ctx.1.2
  let staysPos := ctx.2.1.1; let moveLeft := ctx.2.1.2.1; let moveRight := ctx.2.1.2.2
  let W := ctx.2.2.1; let posWires := ctx.2.2.2; let i := gi.2
  let pStay := wireAt posWires fWire i
  let pLeft := if i + 1 < W then wireAt posWires fWire (i + 1) else fWire
  let pRight := if 0 < i then wireAt posWires fWire (i - 1) else fWire
  let a1 := emitAnd m gi.1 staysPos pStay
  let a2 := emitAnd m a1.1 moveLeft pLeft
  let a3 := emitAnd m a2.1 moveRight pRight
  let o1 := emitOr m a3.1 a1.2 a2.2
  emitOr m o1.1 o1.2 a3.2

/-- Context tuple `((m, fWire), ((writes, newVal), (posWires, oldWires)))` passed to `cellUpdateStep`. -/
abbrev CellUpdateCtx := (Nat × Nat) × ((Nat × Nat) × (List Nat × List Nat))

/-- Emits the next bit wire for tape cell `i`, multiplexing `newVal` when `posWires[i] && writes` and preserving `oldWires[i]` otherwise. -/
def cellUpdateStep (ctx : CellUpdateCtx) (gi : List BGate × Nat) : List BGate × Nat :=
  let m := ctx.1.1; let fWire := ctx.1.2
  let writes := ctx.2.1.1; let newVal := ctx.2.1.2
  let posWires := ctx.2.2.1; let oldWires := ctx.2.2.2; let i := gi.2
  let cw := emitAnd m gi.1 (wireAt posWires fWire i) writes
  emitMux m cw.1 cw.2 newVal (wireAt oldWires fWire i)



/-- Indexed gate-emitter step computing the next one-hot wire for target control state `q'`. -/
def nextQRowStep (ctx : (BinaryMachine.Program × Nat) × ((Nat × (Nat × (Nat × Nat))) × (List Nat × Nat)))
    (gi : List BGate × Nat) : List BGate × Nat :=
  let p := ctx.1.1; let m := ctx.1.2
  let fWire := ctx.2.1.1; let sym0 := ctx.2.1.2.1
  let sym1 := ctx.2.1.2.2.1; let sym2 := ctx.2.1.2.2.2
  let qWires := ctx.2.2.1; let Q := ctx.2.2.2
  emitStateSymPred p 0 gi.2 m fWire sym0 sym1 sym2 qWires Q gi.1

/-- Emits one-hot head-symbol wires `(sym0 = blank, sym1 = some false, sym2 = some true)` by inner-product lookup against `posWires`. -/
def stepReadHead (m fWire W : Nat) (gs0 : List BGate)
    (posWires isSomeWires bitWires : List Nat) : List BGate × (Nat × (Nat × Nat)) :=
  let rHis := emitDot m fWire gs0 posWires isSomeWires W
  let rHb := emitDot m fWire rHis.1 posWires bitWires W
  let rSym0 := emitNot m rHb.1 rHis.2
  let rNotHb := emitNot m rSym0.1 rHb.2
  let rSym1 := emitAnd m rNotHb.1 rHis.2 rNotHb.2
  let rSym2 := emitAnd m rSym1.1 rHis.2 rHb.2
  (rSym2.1, (rSym0.2, (rSym1.2, rSym2.2)))

/-- Emits the next one-hot control-state bundle `qWires'` together with decoded movement and write-control wires `(stay, op1, op2, writes, writeNonBlank, op5)`. -/
def stepControlOps (p : BinaryMachine.Program) (m fWire Q wSym0 wSym1 wSym2 : Nat)
    (qWires : List Nat) (gs6 : List BGate) :
    List BGate × (List Nat × (Nat × (Nat × (Nat × (Nat × (Nat × Nat)))))) :=
  let rQW := emitMapRange nextQRowStep
    ((p, m), ((fWire, (wSym0, (wSym1, wSym2))), (qWires, Q))) gs6 Q
  let rOp1 := emitStateSymPred p 1 1 m fWire wSym0 wSym1 wSym2 qWires Q rQW.1
  let rOp2 := emitStateSymPred p 1 2 m fWire wSym0 wSym1 wSym2 qWires Q rOp1.1
  let rOp3 := emitStateSymPred p 1 3 m fWire wSym0 wSym1 wSym2 qWires Q rOp2.1
  let rOp4 := emitStateSymPred p 1 4 m fWire wSym0 wSym1 wSym2 qWires Q rOp3.1
  let rOp5 := emitStateSymPred p 1 5 m fWire wSym0 wSym1 wSym2 qWires Q rOp4.1
  let rMove := emitOr m rOp5.1 rOp1.2 rOp2.2
  let rStay := emitNot m rMove.1 rMove.2
  let rWFT := emitOr m rStay.1 rOp4.2 rOp5.2
  let rWr := emitOr m rWFT.1 rOp3.2 rWFT.2
  (rWr.1, (rQW.2, (rStay.2, (rOp1.2, (rOp2.2, (rWr.2, (rWFT.2, rOp5.2)))))))

/-- Emits updated one-hot head-position wires and updated `(isSome, bit)` tape-cell wire bundles across all `W` window cells. -/
def stepUpdateTape (m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : Nat)
    (posWires isSomeWires bitWires : List Nat) (gs16 : List BGate) :
    List BGate × (List Nat × (List Nat × List Nat)) :=
  let rPos := emitMapRange posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) gs16 W
  let rIsSome := emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) rPos.1 W
  let rBit := emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) rIsSome.1 W
  (rBit.1, (rPos.2, (rIsSome.2, rBit.2)))

/-- One full tableau circuit step combining `stepReadHead`, `stepControlOps`, and `stepUpdateTape`. -/
def stepCircuit (p : BinaryMachine.Program) (m fWire Q W : Nat) (ws : WireState) : WireState :=
  let rh := stepReadHead m fWire W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
  let rc := stepControlOps p m fWire Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
  let rt := stepUpdateTape m fWire W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
    rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
  (rt.1, (rc.2.1, rt.2))

private theorem posUpdate_spec {m fWire staysPos moveLeft moveRight W : Nat}
    {posWires : List Nat} {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hs : staysPos < m + gs₀.length) (hml : moveLeft < m + gs₀.length)
    (hmr_lt : moveRight < m + gs₀.length) (hpw : ∀ u ∈ posWires, u < m + gs₀.length) :
    let res := emitMapRange posUpdateStep
      ((m, fWire), ((staysPos, (moveLeft, moveRight)), (W, posWires))) gs₀ W
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = W ∧ (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + 11 * W ∧
      ∀ (w : Word) (_ : w.length = m) (pos op : Nat) (cells : List BinaryMachine.Symbol),
        1 ≤ pos → pos + 1 < W → op ≤ 5 →
        wireVal (evalDAG w gs₀) fWire = false →
        wireVal (evalDAG w gs₀) staysPos = !(decide (op = 1) || decide (op = 2)) →
        wireVal (evalDAG w gs₀) moveLeft = decide (op = 1) →
        wireVal (evalDAG w gs₀) moveRight = decide (op = 2) →
        (∀ i < W, wireVal (evalDAG w gs₀) (wireAt posWires fWire i) = decide (i = pos)) →
        ∀ i < W, wireVal (evalDAG w res.1) (wireAt res.2 fWire i) =
          decide (i = (applyWindowOp op pos cells).1) := by
  let ctx : PosUpdateCtx := ((m, fWire), ((staysPos, (moveLeft, moveRight)), (W, posWires)))
  let valFn (w : Word) (i : Nat) : Bool :=
    let pStay := wireAt posWires fWire i
    let pLeft := if i + 1 < W then wireAt posWires fWire (i + 1) else fWire
    let pRight := if 0 < i then wireAt posWires fWire (i - 1) else fWire
    ((wireVal (evalDAG w gs₀) staysPos && wireVal (evalDAG w gs₀) pStay) ||
      (wireVal (evalDAG w gs₀) moveLeft && wireVal (evalDAG w gs₀) pLeft)) ||
      (wireVal (evalDAG w gs₀) moveRight && wireVal (evalDAG w gs₀) pRight)
  have hm := emitMapRange_spec (C := 11) (k := W) (step := posUpdateStep) (ctx := ctx)
    (R := fun w i b => b = valFn w i) hwf₀ fun gs i hg _ => by
      let pStay := wireAt posWires fWire i
      let pLeft := if i + 1 < W then wireAt posWires fWire (i + 1) else fWire
      let pRight := if 0 < i then wireAt posWires fWire (i - 1) else fWire
      have hpS : pStay < m + gs₀.length := wireAt_lt hf hpw i
      have hpL : pLeft < m + gs₀.length := by dsimp [pLeft]; split_ifs; exact wireAt_lt hf hpw (i + 1); exact hf
      have hpR : pRight < m + gs₀.length := by dsimp [pRight]; split_ifs; exact wireAt_lt hf hpw (i - 1); exact hf
      obtain ⟨h1, ho1, hl1, hv1⟩ := emitAnd_spec hg.wf (hg.lt hs) (hg.lt hpS)
      obtain ⟨h2, ho2, hl2, hv2⟩ := emitAnd_spec h1.wf (h1.lt (hg.lt hml)) (h1.lt (hg.lt hpL))
      have h12 := h1.trans h2
      obtain ⟨h3, ho3, hl3, hv3⟩ := emitAnd_spec h2.wf (h12.lt (hg.lt hmr_lt)) (h12.lt (hg.lt hpR))
      have h23 := h2.trans h3
      obtain ⟨h4, ho4, hl4, hv4⟩ := emitOr_spec h3.wf (h23.lt ho1) (h3.lt ho2)
      obtain ⟨h5, ho5, hl5, hv5⟩ := emitOr_spec h4.wf ho4 (h4.lt ho3)
      refine ⟨(h12.trans (h3.trans h4)).trans h5, ho5, by rw [show (posUpdateStep ctx (gs, i)).1.length = _ from hl5]; omega, fun w hw => ?_⟩
      rw [posUpdateStep, hv5 w hw, hv4 w hw, h23.preserves w hw _ ho1, hv1 w hw,
        h3.preserves w hw _ ho2, hv2 w hw, h4.preserves w hw _ ho3, hv3 w hw,
        hg.preserves w hw staysPos hs, hg.preserves w hw pStay hpS,
        h1.preserves w hw moveLeft (hg.lt hml), hg.preserves w hw moveLeft hml,
        h1.preserves w hw pLeft (hg.lt hpL), hg.preserves w hw pLeft hpL,
        h12.preserves w hw moveRight (hg.lt hmr_lt), hg.preserves w hw moveRight hmr_lt,
        h12.preserves w hw pRight (hg.lt hpR), hg.preserves w hw pRight hpR]
  obtain ⟨hext, hlen, hmem, hcnt, hev⟩ := hm
  refine ⟨hext, hlen, hmem, by dsimp only [ctx] at hcnt; omega,
    fun w hw pos op cells h1 h2 hop hf_v hs_v hml_v hmr_v hpw_v i hi => ?_⟩
  rw [hev w hw i hi fWire]
  dsimp only [valFn]
  have hpS_v : wireVal (evalDAG w gs₀) (wireAt posWires fWire i) = decide (i = pos) := hpw_v i hi
  have hpL_v : wireVal (evalDAG w gs₀)
      (if i + 1 < W then wireAt posWires fWire (i + 1) else fWire) = decide (i + 1 = pos) := by
    by_cases hi1 : i + 1 < W
    · simp only [hi1, ↓reduceIte, hpw_v (i + 1) hi1]
    · simp only [hi1, ↓reduceIte, hf_v]; symm; exact decide_eq_false (by omega)
  have hpR_v : wireVal (evalDAG w gs₀)
      (if 0 < i then wireAt posWires fWire (i - 1) else fWire) = decide (0 < i ∧ i - 1 = pos) := by
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, hpw_v (i - 1) (by omega), true_and]
    · simp only [hi0, ↓reduceIte, hf_v, false_and, decide_false]
  rw [hs_v, hml_v, hmr_v, hpS_v, hpL_v, hpR_v]
  match op with
  | 0 | 3 | 4 | 5 => simp [applyWindowOp]
  | 1 =>
      simp only [applyWindowOp, decide_true, Bool.true_or, Bool.not_true, Bool.false_and,
        Bool.true_and, Bool.false_or, show ¬(1 = 2) by decide, decide_false, Bool.or_false]
      exact Bool.eq_iff_iff.mpr (by simp; omega)
  | 2 =>
      simp only [applyWindowOp, show ¬(2 = 1) by decide, decide_false, decide_true, Bool.or_true,
        Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
      exact Bool.eq_iff_iff.mpr (by simp; omega)
  | _ + 6 => omega

private theorem cellUpdate_spec {m fWire writes newVal W : Nat}
    {posWires oldWires : List Nat} {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hwr : writes < m + gs₀.length) (hnv : newVal < m + gs₀.length)
    (hpw : ∀ u ∈ posWires, u < m + gs₀.length) (how : ∀ u ∈ oldWires, u < m + gs₀.length) :
    let res := emitMapRange cellUpdateStep
      ((m, fWire), ((writes, newVal), (posWires, oldWires))) gs₀ W
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = W ∧ (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + 8 * W ∧
      ∀ (w : Word) (_ : w.length = m) (pos : Nat),
        (∀ i < W, wireVal (evalDAG w gs₀) (wireAt posWires fWire i) = decide (i = pos)) →
        ∀ i < W, wireVal (evalDAG w res.1) (wireAt res.2 fWire i) =
          if i = pos ∧ wireVal (evalDAG w gs₀) writes
          then wireVal (evalDAG w gs₀) newVal
          else wireVal (evalDAG w gs₀) (wireAt oldWires fWire i) := by
  let ctx : CellUpdateCtx := ((m, fWire), ((writes, newVal), (posWires, oldWires)))
  let valFn (w : Word) (i : Nat) : Bool :=
    if wireVal (evalDAG w gs₀) (wireAt posWires fWire i) && wireVal (evalDAG w gs₀) writes
    then wireVal (evalDAG w gs₀) newVal
    else wireVal (evalDAG w gs₀) (wireAt oldWires fWire i)
  have hm := emitMapRange_spec (C := 8) (k := W) (step := cellUpdateStep) (ctx := ctx)
    (R := fun w i b => b = valFn w i) hwf₀ fun gs i hg _ => by
      have hp_i := wireAt_lt hf hpw i; have ho_i := wireAt_lt hf how i
      obtain ⟨h1, ho1, hl1, hv1⟩ := emitAnd_spec hg.wf (hg.lt hp_i) (hg.lt hwr)
      obtain ⟨h2, ho2, hl2, hv2⟩ := emitMux_spec h1.wf ho1 (h1.lt (hg.lt hnv)) (h1.lt (hg.lt ho_i))
      refine ⟨h1.trans h2, ho2, by rw [show (cellUpdateStep ctx (gs, i)).1.length = _ from hl2]; omega, fun w hw => ?_⟩
      rw [cellUpdateStep, hv2 w hw, hv1 w hw, hg.preserves w hw _ hp_i, hg.preserves w hw writes hwr,
        h1.preserves w hw newVal (hg.lt hnv), hg.preserves w hw newVal hnv,
        h1.preserves w hw _ (hg.lt ho_i), hg.preserves w hw _ ho_i]
  obtain ⟨hext, hlen, hmem, hcnt, hev⟩ := hm
  refine ⟨hext, hlen, hmem, by dsimp only [ctx] at hcnt; omega, fun w hw pos hpw_v i hi => ?_⟩
  rw [hev w hw i hi fWire]
  dsimp only [valFn]
  rw [hpw_v i hi]
  by_cases hip : i = pos <;> cases wireVal (evalDAG w gs₀) writes <;> simp [hip]





private theorem stepReadHead_spec (m fWire W : Nat) (gs0 : List BGate)
    (posWires isSomeWires bitWires : List Nat)
    (hg0 : wfDAG m gs0) (hf0 : fWire < m + gs0.length)
    (hplt : ∀ u ∈ posWires, u < m + gs0.length)
    (hilt : ∀ u ∈ isSomeWires, u < m + gs0.length)
    (hblt : ∀ u ∈ bitWires, u < m + gs0.length) :
    let rh := stepReadHead m fWire W gs0 posWires isSomeWires bitWires
    ExtendsDAG m gs0 rh.1 ∧ rh.2.1 < m + rh.1.length ∧
      rh.2.2.1 < m + rh.1.length ∧ rh.2.2.2 < m + rh.1.length ∧
      rh.1.length ≤ gs0.length + 10 * W + 4 ∧
      ∀ (w : Word), w.length = m → ∀ (curPos : Nat) (cells : List BinaryMachine.Symbol),
        curPos < W →
        wireVal (evalDAG w gs0) fWire = false →
        (∀ i < W, wireVal (evalDAG w gs0) (wireAt posWires fWire i) = decide (i = curPos)) →
        (∀ i < W, wireVal (evalDAG w gs0) (wireAt isSomeWires fWire i) = ((cells[i]?).getD none).isSome) →
        (∀ i < W, wireVal (evalDAG w gs0) (wireAt bitWires fWire i) = ((cells[i]?).getD none).getD false) →
        let curSym := (cells[curPos]?).getD none
        wireVal (evalDAG w rh.1) rh.2.1 = decide (curSym = none) ∧
          wireVal (evalDAG w rh.1) rh.2.2.1 = decide (curSym = some false) ∧
          wireVal (evalDAG w rh.1) rh.2.2.2 = decide (curSym = some true) := by
  have s1 := emitDot_spec (fWire := fWire) (K := W) hg0 hf0 hplt hilt
  rcases hr1 : emitDot m fWire gs0 posWires isSomeWires W with ⟨gs1, wHis⟩
  rw [hr1] at s1; dsimp only at s1; obtain ⟨e1, hoHis, hc1, hvHis⟩ := s1
  have s2 := emitDot_spec (fWire := fWire) (K := W) e1.wf (e1.lt hf0) (e1.all_lt hplt) (e1.all_lt hblt)
  rcases hr2 : emitDot m fWire gs1 posWires bitWires W with ⟨gs2, wHb⟩
  simp only [hr2] at s2; obtain ⟨e2, hoHb, hc2, hvHb⟩ := s2
  have s3 := emitNot_spec e2.wf (e2.lt hoHis)
  rcases hr3 : emitNot m gs2 wHis with ⟨gs3, wSym0⟩
  simp only [hr3] at s3; obtain ⟨e3, hoS0, hc3, hvS0⟩ := s3
  have s4 := emitNot_spec e3.wf (e3.lt hoHb)
  rcases hr4 : emitNot m gs3 wHb with ⟨gs4, wNHb⟩
  simp only [hr4] at s4; obtain ⟨e4, hoNHb, hc4, hvNHb⟩ := s4
  have e24 := e2.trans (e3.trans e4)
  have s5 := emitAnd_spec e4.wf (e24.lt hoHis) hoNHb
  rcases hr5 : emitAnd m gs4 wHis wNHb with ⟨gs5, wSym1⟩
  simp only [hr5] at s5; obtain ⟨e5, hoS1, hc5, hvS1⟩ := s5
  have e35 := e3.trans (e4.trans e5)
  have s6 := emitAnd_spec e5.wf ((e2.trans e35).lt hoHis) (e35.lt hoHb)
  rcases hr6 : emitAnd m gs5 wHis wHb with ⟨gs6, wSym2⟩
  simp only [hr6] at s6; obtain ⟨e6, hoS2, hc6, hvS2⟩ := s6
  have e46 := e4.trans (e5.trans e6); have e06 := e1.trans (e2.trans (e3.trans e46))
  have hrh : stepReadHead m fWire W gs0 posWires isSomeWires bitWires = (gs6, (wSym0, (wSym1, wSym2))) := by
    dsimp only [stepReadHead]; rw [hr1, hr2, hr3, hr4, hr5, hr6]
  change let rh := stepReadHead m fWire W gs0 posWires isSomeWires bitWires; _
  rw [hrh]; dsimp only
  refine ⟨e06, e46.lt hoS0, e6.lt hoS1, hoS2, by omega, ?_⟩
  intro w hw curPos cells hcurPos_lt hf_v0 hp_v0 hi_v0 hb_v0
  set curSym : BinaryMachine.Symbol := (cells[curPos]?).getD none
  have hvHis_w : wireVal (evalDAG w gs1) wHis = curSym.isSome :=
    (hvHis w hw curPos hcurPos_lt hf_v0 hp_v0).trans (hi_v0 curPos hcurPos_lt)
  have hvHb_w : wireVal (evalDAG w gs2) wHb = curSym.getD false :=
    (hvHb w hw curPos hcurPos_lt ((e1.preserves w hw fWire hf0).trans hf_v0) (e1.pr_all hw hf0 hplt hp_v0)).trans
      ((e1.pr_at hw hf0 hblt curPos).trans (hb_v0 curPos hcurPos_lt))
  refine ⟨?_, ?_, ?_⟩
  · rw [(e4.trans (e5.trans e6)).preserves w hw wSym0 hoS0, hvS0 w hw,
      e2.preserves w hw wHis hoHis, hvHis_w]
    rcases curSym with _ | (_ | _) <;> rfl
  · rw [e6.preserves w hw wSym1 hoS1, hvS1 w hw,
      (e2.trans (e3.trans e4)).preserves w hw wHis hoHis, hvHis_w,
      hvNHb w hw, e3.preserves w hw wHb hoHb, hvHb_w]
    rcases curSym with _ | (_ | _) <;> rfl
  · rw [hvS2 w hw, (e2.trans (e3.trans (e4.trans e5))).preserves w hw wHis hoHis, hvHis_w,
      (e3.trans (e4.trans e5)).preserves w hw wHb hoHb, hvHb_w]
    rcases curSym with _ | (_ | _) <;> rfl

private theorem stepControlOps_spec (p : BinaryMachine.Program)
    (m fWire Q wSym0 wSym1 wSym2 : Nat) (qWires : List Nat) (gs6 : List BGate)
    (hg6 : wfDAG m gs6) (hf6 : fWire < m + gs6.length)
    (hs0_6 : wSym0 < m + gs6.length) (hs1_6 : wSym1 < m + gs6.length) (hs2_6 : wSym2 < m + gs6.length)
    (hqw6 : ∀ u ∈ qWires, u < m + gs6.length) :
    let rc := stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs6
    ExtendsDAG m gs6 rc.1 ∧ rc.2.1.length = Q ∧ (∀ u ∈ rc.2.1, u < m + rc.1.length) ∧
      rc.2.2.1 < m + rc.1.length ∧ rc.2.2.2.1 < m + rc.1.length ∧
      rc.2.2.2.2.1 < m + rc.1.length ∧ rc.2.2.2.2.2.1 < m + rc.1.length ∧
      rc.2.2.2.2.2.2.1 < m + rc.1.length ∧ rc.2.2.2.2.2.2.2 < m + rc.1.length ∧
      rc.1.length ≤ gs6.length + Q * (13 * Q) + 65 * Q + 13 ∧
      ∀ (w : Word), w.length = m → ∀ (curQ : Nat) (curSym : BinaryMachine.Symbol),
        curQ < Q →
        wireVal (evalDAG w gs6) fWire = false →
        wireVal (evalDAG w gs6) wSym0 = decide (curSym = none) →
        wireVal (evalDAG w gs6) wSym1 = decide (curSym = some false) →
        wireVal (evalDAG w gs6) wSym2 = decide (curSym = some true) →
        (∀ q < Q, wireVal (evalDAG w gs6) (wireAt qWires fWire q) = decide (q = curQ)) →
        let qo := classifyTrans p curQ curSym
        (∀ q' < Q, wireVal (evalDAG w rc.1) (wireAt rc.2.1 fWire q') = decide (q' = qo.1)) ∧
          wireVal (evalDAG w rc.1) rc.2.2.1 = !(decide (qo.2 = 1) || decide (qo.2 = 2)) ∧
          wireVal (evalDAG w rc.1) rc.2.2.2.1 = decide (qo.2 = 1) ∧
          wireVal (evalDAG w rc.1) rc.2.2.2.2.1 = decide (qo.2 = 2) ∧
          wireVal (evalDAG w rc.1) rc.2.2.2.2.2.1 =
            (decide (qo.2 = 3) || (decide (qo.2 = 4) || decide (qo.2 = 5))) ∧
          wireVal (evalDAG w rc.1) rc.2.2.2.2.2.2.1 = (decide (qo.2 = 4) || decide (qo.2 = 5)) ∧
          wireVal (evalDAG w rc.1) rc.2.2.2.2.2.2.2 = decide (qo.2 = 5) := by
  let qCtx := ((p, m), ((fWire, (wSym0, (wSym1, wSym2))), (qWires, Q)))
  have s7 := emitMapRange_spec (C := 13 * Q) (k := Q) (step := nextQRowStep) (ctx := qCtx)
    (R := fun w q' b => ∀ curQ curSym, curQ < Q → wireVal (evalDAG w gs6) fWire = false →
      wireVal (evalDAG w gs6) wSym0 = decide (curSym = none) →
      wireVal (evalDAG w gs6) wSym1 = decide (curSym = some false) →
      wireVal (evalDAG w gs6) wSym2 = decide (curSym = some true) →
      (∀ q < Q, wireVal (evalDAG w gs6) (wireAt qWires fWire q) = decide (q = curQ)) →
      b = decide (q' = (classifyTrans p curQ curSym).1))
    hg6 fun gs q' hg _ => by
      obtain ⟨he, ho, hc, hv⟩ := emitStateSymPred_spec p 0 q' m fWire wSym0 wSym1 wSym2 Q
        qWires gs hg.wf (hg.lt hf6) (hg.lt hs0_6) (hg.lt hs1_6) (hg.lt hs2_6) (hg.all_lt hqw6)
      refine ⟨he, ho, hc, fun w hw curQ curSym hcurQ hf_v6 hs0_v6 hs1_v6 hs2_v6 hq_v6 => ?_⟩
      rw [nextQRowStep, hv w hw curQ curSym hcurQ ((hg.preserves w hw fWire hf6).trans hf_v6)
        ((hg.preserves w hw wSym0 hs0_6).trans hs0_v6) ((hg.preserves w hw wSym1 hs1_6).trans hs1_v6)
        ((hg.preserves w hw wSym2 hs2_6).trans hs2_v6) (hg.pr_all hw hf6 hqw6 hq_v6)]
      apply Bool.eq_iff_iff.mpr; dsimp only [transTargetMatch]; simp only [beq_iff_eq, ↓reduceIte, decide_eq_true_eq]; exact eq_comm
  rcases hr7 : emitMapRange nextQRowStep qCtx gs6 Q with ⟨gs7, qWires'⟩
  rw [hr7] at s7; dsimp only at s7; obtain ⟨e7, hqwl7, hqwlt7, hc7, hqw_v7⟩ := s7
  have s8 := emitStateSymPred_spec p 1 1 m fWire wSym0 wSym1 wSym2 Q qWires gs7 e7.wf (e7.lt hf6) (e7.lt hs0_6) (e7.lt hs1_6) (e7.lt hs2_6) (e7.all_lt hqw6)
  rcases hr8 : emitStateSymPred p 1 1 m fWire wSym0 wSym1 wSym2 qWires Q gs7 with ⟨gs8, wOp1⟩
  simp only [hr8] at s8; obtain ⟨e8, hoOp1, hc8, hvOp1⟩ := s8
  have e78 := e7.trans e8
  have s9 := emitStateSymPred_spec p 1 2 m fWire wSym0 wSym1 wSym2 Q qWires gs8 e8.wf (e78.lt hf6) (e78.lt hs0_6) (e78.lt hs1_6) (e78.lt hs2_6) (e78.all_lt hqw6)
  rcases hr9 : emitStateSymPred p 1 2 m fWire wSym0 wSym1 wSym2 qWires Q gs8 with ⟨gs9, wOp2⟩
  simp only [hr9] at s9; obtain ⟨e9, hoOp2, hc9, hvOp2⟩ := s9
  have e79 := e78.trans e9
  have s10 := emitStateSymPred_spec p 1 3 m fWire wSym0 wSym1 wSym2 Q qWires gs9 e9.wf (e79.lt hf6) (e79.lt hs0_6) (e79.lt hs1_6) (e79.lt hs2_6) (e79.all_lt hqw6)
  rcases hr10 : emitStateSymPred p 1 3 m fWire wSym0 wSym1 wSym2 qWires Q gs9 with ⟨gs10, wOp3⟩
  simp only [hr10] at s10; obtain ⟨e10, hoOp3, hc10, hvOp3⟩ := s10
  have e710 := e79.trans e10
  have s11 := emitStateSymPred_spec p 1 4 m fWire wSym0 wSym1 wSym2 Q qWires gs10 e10.wf (e710.lt hf6) (e710.lt hs0_6) (e710.lt hs1_6) (e710.lt hs2_6) (e710.all_lt hqw6)
  rcases hr11 : emitStateSymPred p 1 4 m fWire wSym0 wSym1 wSym2 qWires Q gs10 with ⟨gs11, wOp4⟩
  simp only [hr11] at s11; obtain ⟨e11, hoOp4, hc11, hvOp4⟩ := s11
  have e711 := e710.trans e11
  have s12 := emitStateSymPred_spec p 1 5 m fWire wSym0 wSym1 wSym2 Q qWires gs11 e11.wf (e711.lt hf6) (e711.lt hs0_6) (e711.lt hs1_6) (e711.lt hs2_6) (e711.all_lt hqw6)
  rcases hr12 : emitStateSymPred p 1 5 m fWire wSym0 wSym1 wSym2 qWires Q gs11 with ⟨gs12, wOp5⟩
  simp only [hr12] at s12; obtain ⟨e12, hoOp5, hc12, hvOp5⟩ := s12
  have e11_12 := e11.trans e12; have e10_12 := e10.trans e11_12; have e9_12 := e9.trans e10_12
  have hop1_12 := e9_12.lt hoOp1; have hop2_12 := e10_12.lt hoOp2
  have hop3_12 := e11_12.lt hoOp3; have hop4_12 := e12.lt hoOp4
  have s13 := emitOr_spec e12.wf hop1_12 hop2_12
  rcases hr13 : emitOr m gs12 wOp1 wOp2 with ⟨gs13, wMv⟩
  simp only [hr13] at s13; obtain ⟨e13, hoMv, hc13, hvMv⟩ := s13
  have s14 := emitNot_spec e13.wf hoMv
  rcases hr14 : emitNot m gs13 wMv with ⟨gs14, wStay⟩
  simp only [hr14] at s14; obtain ⟨e14, hoSt, hc14, hvSt⟩ := s14
  have e12_14 := e13.trans e14
  have s15 := emitOr_spec e14.wf (e12_14.lt hop4_12) (e12_14.lt hoOp5)
  rcases hr15 : emitOr m gs14 wOp4 wOp5 with ⟨gs15, wWFT⟩
  simp only [hr15] at s15; obtain ⟨e15, hoWFT, hc15, hvWFT⟩ := s15
  have e12_15 := e12_14.trans e15
  have s16 := emitOr_spec e15.wf (e12_15.lt hop3_12) hoWFT
  rcases hr16 : emitOr m gs15 wOp3 wWFT with ⟨gs16, wWr⟩
  simp only [hr16] at s16; obtain ⟨e16, hoWr, hc16, hvWr⟩ := s16
  have e12_16 := e12_15.trans e16; have e8_16 := e8.trans (e9_12.trans e12_16); have e6_16 := e7.trans e8_16
  have hrc : stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs6 =
      (gs16, (qWires', (wStay, (wOp1, (wOp2, (wWr, (wWFT, wOp5))))))) := by
    dsimp only [stepControlOps]; change (let rQW := emitMapRange nextQRowStep qCtx gs6 Q; _) = _
    rw [hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15, hr16]
  change let rc := stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs6; _
  rw [hrc]; dsimp only
  refine ⟨e6_16, hqwl7, e8_16.all_lt hqwlt7, (e15.trans e16).lt hoSt, e12_16.lt hop1_12,
    e12_16.lt hop2_12, hoWr, e16.lt hoWFT, e12_16.lt hoOp5, by omega, ?_⟩
  intro w hw curQ curSym hcurQ hf_v6 hs0_v6 hs1_v6 hs2_v6 hq_v6
  set qo := classifyTrans p curQ curSym
  have hop_eval (k) {gsA gsB wOp} (eg : ExtendsDAG m gs6 gsA)
      (hvOp : ∀ w, w.length = m → ∀ cQ cS, cQ < Q → wireVal (evalDAG w gsA) fWire = false →
        wireVal (evalDAG w gsA) wSym0 = decide (cS = none) → wireVal (evalDAG w gsA) wSym1 = decide (cS = some false) →
        wireVal (evalDAG w gsA) wSym2 = decide (cS = some true) →
        (∀ q < Q, wireVal (evalDAG w gsA) (wireAt qWires fWire q) = decide (q = cQ)) →
        wireVal (evalDAG w gsB) wOp = transTargetMatch p 1 k cQ cS) :
      wireVal (evalDAG w gsB) wOp = decide (qo.2 = k) := by
    rw [hvOp w hw curQ curSym hcurQ ((eg.preserves w hw fWire hf6).trans hf_v6)
      ((eg.preserves w hw wSym0 hs0_6).trans hs0_v6) ((eg.preserves w hw wSym1 hs1_6).trans hs1_v6)
      ((eg.preserves w hw wSym2 hs2_6).trans hs2_v6) (eg.pr_all hw hf6 hqw6 hq_v6)]
    exact Bool.eq_iff_iff.mpr (by simp [transTargetMatch, qo, beq_iff_eq])
  have hvOp1_12 := (e9_12.preserves w hw wOp1 hoOp1).trans (hop_eval 1 e7 hvOp1)
  have hvOp2_12 := (e10_12.preserves w hw wOp2 hoOp2).trans (hop_eval 2 e78 hvOp2)
  have hvOp3_12 := (e11_12.preserves w hw wOp3 hoOp3).trans (hop_eval 3 e79 hvOp3)
  have hvOp4_12 := (e12.preserves w hw wOp4 hoOp4).trans (hop_eval 4 e710 hvOp4)
  have hvOp5_12 := hop_eval 5 e711 hvOp5
  refine ⟨e8_16.pr_all hw (e7.lt hf6) hqwlt7 (fun q' hq' => hqw_v7 w hw q' hq' fWire curQ curSym hcurQ hf_v6 hs0_v6 hs1_v6 hs2_v6 hq_v6),
    ?_, (e12_16.preserves w hw wOp1 hop1_12).trans hvOp1_12,
    (e12_16.preserves w hw wOp2 hop2_12).trans hvOp2_12, ?_, ?_,
    (e12_16.preserves w hw wOp5 hoOp5).trans hvOp5_12⟩
  · rw [(e15.trans e16).preserves w hw wStay hoSt, hvSt w hw, hvMv w hw, hvOp1_12, hvOp2_12]
  · rw [hvWr w hw, e12_15.preserves w hw wOp3 hop3_12, hvOp3_12,
      hvWFT w hw, e12_14.preserves w hw wOp4 hop4_12, hvOp4_12,
      e12_14.preserves w hw wOp5 hoOp5, hvOp5_12]
  · rw [e16.preserves w hw wWFT hoWFT, hvWFT w hw,
      e12_14.preserves w hw wOp4 hop4_12, hvOp4_12,
      e12_14.preserves w hw wOp5 hoOp5, hvOp5_12]

private theorem stepUpdateTape_spec (m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : Nat)
    (posWires isSomeWires bitWires : List Nat) (gs16 : List BGate)
    (hg16 : wfDAG m gs16) (hf16 : fWire < m + gs16.length)
    (hst16 : wStay < m + gs16.length) (ho1_16 : wOp1 < m + gs16.length)
    (ho2_16 : wOp2 < m + gs16.length) (hwr16 : wWr < m + gs16.length)
    (hwft16 : wWFT < m + gs16.length) (ho5_16 : wOp5 < m + gs16.length)
    (hplt16 : ∀ u ∈ posWires, u < m + gs16.length)
    (hilt16 : ∀ u ∈ isSomeWires, u < m + gs16.length)
    (hblt16 : ∀ u ∈ bitWires, u < m + gs16.length) :
    let rt := stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5
      posWires isSomeWires bitWires gs16
    ExtendsDAG m gs16 rt.1 ∧ rt.2.1.length = W ∧ (∀ u ∈ rt.2.1, u < m + rt.1.length) ∧
      rt.2.2.1.length = W ∧ (∀ u ∈ rt.2.2.1, u < m + rt.1.length) ∧
      rt.2.2.2.length = W ∧ (∀ u ∈ rt.2.2.2, u < m + rt.1.length) ∧
      rt.1.length ≤ gs16.length + 27 * W ∧
      ∀ (w : Word), w.length = m → ∀ (curPos op : Nat) (cells : List BinaryMachine.Symbol),
        1 ≤ curPos → curPos + 1 < W → cells.length = W → op ≤ 5 →
        wireVal (evalDAG w gs16) fWire = false →
        wireVal (evalDAG w gs16) wStay = !(decide (op = 1) || decide (op = 2)) →
        wireVal (evalDAG w gs16) wOp1 = decide (op = 1) →
        wireVal (evalDAG w gs16) wOp2 = decide (op = 2) →
        wireVal (evalDAG w gs16) wWr = (decide (op = 3) || (decide (op = 4) || decide (op = 5))) →
        wireVal (evalDAG w gs16) wWFT = (decide (op = 4) || decide (op = 5)) →
        wireVal (evalDAG w gs16) wOp5 = decide (op = 5) →
        (∀ i < W, wireVal (evalDAG w gs16) (wireAt posWires fWire i) = decide (i = curPos)) →
        (∀ i < W, wireVal (evalDAG w gs16) (wireAt isSomeWires fWire i) = ((cells[i]?).getD none).isSome) →
        (∀ i < W, wireVal (evalDAG w gs16) (wireAt bitWires fWire i) = ((cells[i]?).getD none).getD false) →
        let pc' := applyWindowOp op curPos cells
        (∀ i < W, wireVal (evalDAG w rt.1) (wireAt rt.2.1 fWire i) = decide (i = pc'.1)) ∧
          (∀ i < W, wireVal (evalDAG w rt.1) (wireAt rt.2.2.1 fWire i) = ((pc'.2[i]?).getD none).isSome) ∧
          (∀ i < W, wireVal (evalDAG w rt.1) (wireAt rt.2.2.2 fWire i) = ((pc'.2[i]?).getD none).getD false) := by
  have s17 := posUpdate_spec (W := W) hg16 hf16 hst16 ho1_16 ho2_16 hplt16
  rcases hr17 : emitMapRange posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) gs16 W with ⟨gs17, posWires'⟩
  rw [hr17] at s17; dsimp only at s17; obtain ⟨e17, hpl17, hplt17, hc17, hvPos⟩ := s17
  have s18 := cellUpdate_spec (fWire := fWire) (writes := wWr) (newVal := wWFT) (W := W) e17.wf
    (e17.lt hf16) (e17.lt hwr16) (e17.lt hwft16) (e17.all_lt hplt16) (e17.all_lt hilt16)
  rcases hr18 : emitMapRange cellUpdateStep ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) gs17 W with ⟨gs18, isSomeWires'⟩
  simp only [hr18] at s18; obtain ⟨e18, hil18, hilt18, hc18, hvIs⟩ := s18
  have e17_18 := e17.trans e18
  have s19 := cellUpdate_spec (fWire := fWire) (writes := wWr) (newVal := wOp5) (W := W) e18.wf
    (e17_18.lt hf16) (e17_18.lt hwr16) (e17_18.lt ho5_16) (e17_18.all_lt hplt16) (e17_18.all_lt hblt16)
  rcases hr19 : emitMapRange cellUpdateStep ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) gs18 W with ⟨gs19, bitWires'⟩
  simp only [hr19] at s19; obtain ⟨e19, hbl19, hblt19, hc19, hvBit⟩ := s19
  have e18_19 := e18.trans e19; have e16_19 := e17_18.trans e19
  have hrt : stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 posWires isSomeWires bitWires gs16 =
      (gs19, (posWires', (isSomeWires', bitWires'))) := by
    dsimp only [stepUpdateTape]; rw [hr17, hr18, hr19]
  change let rt := stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 posWires isSomeWires bitWires gs16; _
  rw [hrt]; dsimp only
  refine ⟨e16_19, hpl17, e18_19.all_lt hplt17, hil18, e19.all_lt hilt18, hbl19, hblt19, by omega, ?_⟩
  intro w hw curPos op cells hpos1 hpos2 hclen hop_le hf_v hst_v ho1_v ho2_v hwr_v hwft_v ho5_v hp_v hi_v hb_v
  have hic : curPos < cells.length := by omega
  let wr (o : Nat) := decide (o = 3) || (decide (o = 4) || decide (o = 5))
  have hcell (i : Nat) : ((applyWindowOp op curPos cells).2[i]?).getD none =
      if i = curPos ∧ wr op = true then (if (decide (op = 4) || decide (op = 5)) = true then some (decide (op = 5)) else none)
      else (cells[i]?).getD none := by
    by_cases hip : curPos = i
    · subst hip; match op with | 0 | 1 | 2 | 3 | 4 | 5 => simp [applyWindowOp, hic, wr] | _ + 6 => omega
    · match op with | 0 | 1 | 2 | 3 | 4 | 5 => simp [applyWindowOp, hip, Ne.symm hip, List.getElem?_set_ne hip, wr] | _ + 6 => omega
  refine ⟨e18_19.pr_all hw (e17.lt hf16) hplt17 (hvPos w hw curPos op cells hpos1 hpos2 hop_le hf_v hst_v ho1_v ho2_v hp_v), ?_, ?_⟩
  · intro i hi
    rw [e19.pr_at hw (e17_18.lt hf16) hilt18 i, hvIs w hw curPos (e17.pr_all hw hf16 hplt16 hp_v) i hi,
      e17.preserves w hw wWr hwr16, hwr_v, e17.preserves w hw wWFT hwft16, hwft_v,
      e17.pr_at hw hf16 hilt16 i, hi_v i hi, hcell i]
    by_cases hc : i = curPos ∧ wr op = true
    · simp only [hc, wr, ↓reduceIte]; cases decide (op = 4) <;> cases decide (op = 5) <;> rfl
    · simp only [hc, wr, ↓reduceIte]
  · intro i hi
    rw [hvBit w hw curPos (e17_18.pr_all hw hf16 hplt16 hp_v) i hi,
      e17_18.preserves w hw wWr hwr16, hwr_v, e17_18.preserves w hw wOp5 ho5_16, ho5_v,
      e17_18.pr_at hw hf16 hblt16 i, hb_v i hi, hcell i]
    by_cases hc : i = curPos ∧ wr op = true
    · simp only [hc, wr, ↓reduceIte]; cases decide (op = 4) <;> cases decide (op = 5) <;> rfl
    · simp only [hc, wr, ↓reduceIte]

private theorem stepCircuit_spec (p : BinaryMachine.Program) (m fWire Q W : Nat)
    (ws : WireState) (hwf : WireWF m fWire Q W ws) :
    let ws' := stepCircuit p m fWire Q W ws
    ExtendsDAG m ws.1 ws'.1 ∧ WireWF m fWire Q W ws' ∧
      ws'.1.length ≤ ws.1.length + 80 * (Q + W + 1) ^ 2 ∧
      ∀ (w : Word), w.length = m →
        ∀ (st : Nat × (Nat × List BinaryMachine.Symbol)),
          Q = p.length + 1 → st.1 < Q → 1 ≤ st.2.1 → st.2.1 + 1 < W → st.2.2.length = W →
          WireRel fWire Q W w ws st →
          WireRel fWire Q W w ws' (windowStep p st) := by
  rcases ws with ⟨gs0, qWires, posWires, isSomeWires, bitWires⟩
  obtain ⟨hg0, hf0, hql, hqlt, hpl, hplt, hil, hilt, hbl, hblt⟩ := hwf
  dsimp only at hg0 hf0 hql hqlt hpl hplt hil hilt hbl hblt
  have srh := stepReadHead_spec m fWire W gs0 posWires isSomeWires bitWires hg0 hf0 hplt hilt hblt
  rcases hrh : stepReadHead m fWire W gs0 posWires isSomeWires bitWires with ⟨gs6, wSym0, wSym1, wSym2⟩
  rw [hrh] at srh; dsimp only at srh; obtain ⟨e06, hs0_6, hs1_6, hs2_6, hc_rh, hv_rh⟩ := srh
  have hf6 := e06.lt hf0
  have src := stepControlOps_spec p m fWire Q wSym0 wSym1 wSym2 qWires gs6 e06.wf hf6 hs0_6 hs1_6 hs2_6 (e06.all_lt hqlt)
  rcases hrc : stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs6 with
    ⟨gs16, qWires', wStay, wOp1, wOp2, wWr, wWFT, wOp5⟩
  simp only [hrc] at src; obtain ⟨e6_16, hqwl, hqwlt, hst16, ho1_16, ho2_16, hwr16, hwft16, ho5_16, hc_rc, hv_rc⟩ := src
  have e016 := e06.trans e6_16; have hf16 := e016.lt hf0
  have srt := stepUpdateTape_spec m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 posWires isSomeWires bitWires gs16
    e6_16.wf hf16 hst16 ho1_16 ho2_16 hwr16 hwft16 ho5_16 (e016.all_lt hplt) (e016.all_lt hilt) (e016.all_lt hblt)
  rcases hrt : stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5
    posWires isSomeWires bitWires gs16 with ⟨gs19, posWires', isSomeWires', bitWires'⟩
  simp only [hrt] at srt; obtain ⟨e16_19, hpl', hplt', hil', hilt', hbl', hblt', hc_rt, hv_rt⟩ := srt
  have e019 := e016.trans e16_19
  have hsc : stepCircuit p m fWire Q W (gs0, (qWires, (posWires, (isSomeWires, bitWires)))) =
      (gs19, (qWires', (posWires', (isSomeWires', bitWires')))) := by
    dsimp only [stepCircuit]; rw [hrh, hrc, hrt]
  change let ws' := stepCircuit p m fWire Q W (gs0, (qWires, (posWires, (isSomeWires, bitWires)))); _
  rw [hsc]; dsimp only
  refine ⟨e019, ⟨e16_19.wf, e019.lt hf0, hqwl, e16_19.all_lt hqwlt, hpl', hplt', hil', hilt', hbl', hblt'⟩,
    by have := stepCircuit_quad Q W; omega, ?_⟩
  rintro w hw ⟨curQ, curPos, cells⟩ hQ_eq hcurQ hpos1 hpos2 hclen ⟨hf_v0, hq_v0, hp_v0, hi_v0, hb_v0⟩
  dsimp only at hf_v0 hq_v0 hp_v0 hi_v0 hb_v0 hcurQ hpos1 hpos2 hclen
  obtain ⟨hs0_v, hs1_v, hs2_v⟩ := hv_rh w hw curPos cells (by omega) hf_v0 hp_v0 hi_v0 hb_v0
  obtain ⟨hqw'_v, hst_v, ho1_v, ho2_v, hwr_v, hwft_v, ho5_v⟩ := hv_rc w hw curQ ((cells[curPos]?).getD none) hcurQ
    ((e06.preserves w hw fWire hf0).trans hf_v0) hs0_v hs1_v hs2_v (e06.pr_all hw hf0 hqlt hq_v0)
  have hc := classifyTrans_spec p curQ ([], (cells[curPos]?).getD none, []) (by omega)
  obtain ⟨hp'_v, hi'_v, hb'_v⟩ := hv_rt w hw curPos (classifyTrans p curQ ((cells[curPos]?).getD none)).2 cells
    hpos1 hpos2 hclen hc.2.1 ((e016.preserves w hw fWire hf0).trans hf_v0) hst_v ho1_v ho2_v hwr_v hwft_v ho5_v
    (e016.pr_all hw hf0 hplt hp_v0) (e016.pr_all hw hf0 hilt hi_v0) (e016.pr_all hw hf0 hblt hb_v0)
  exact ⟨(e019.preserves w hw fWire hf0).trans hf_v0, e16_19.pr_all hw hf16 hqwlt hqw'_v, hp'_v, hi'_v, hb'_v⟩

/-- Wire index for the initial bit value of window cell `i`: constant `x[i - T]` on the fixed input slice, free witness input wire `i - (T + nx)` on the witness slice, and `fWire` elsewhere. -/
def initBitWire (fWire tWire T nx m i : Nat) (x : Word) : Nat :=
  if i < T then fWire
  else if i < T + nx then (if (x[i - T]?).getD false then tWire else fWire)
  else if i < T + nx + m then i - (T + nx)
  else fWire

/-- Constructs the time-`0` `WireState` for fixed input `x`, `m` free witness wires `0 .. m - 1`, constant wires `fWire = m` and `tWire = m + 1`, head at `T`, and state `0`. -/
def initWireState (x : Word) (m T Q W : Nat) : WireState :=
  let fWire := m
  let tWire := m + 1
  let gs0 : List BGate := [(1, (0, 0)), (0, (0, 0))]
  let qWires0 := (List.range Q).map fun q => if q == 0 then tWire else fWire
  let posWires0 := (List.range W).map fun i => if i == T then tWire else fWire
  let isSomeWires0 := (List.range W).map fun i =>
    if decide (T ≤ i ∧ i < T + x.length + m) then tWire else fWire
  let bitWires0 := (List.range W).map fun i => initBitWire fWire tWire T x.length m i x
  (gs0, (qWires0, (posWires0, (isSomeWires0, bitWires0))))

private theorem evalDAG_initGs0 (w : Word) :
    evalDAG w [(1, (0, 0)), (0, (0, 0))] = w ++ [false, true] := by
  simp [evalDAG, evalGate, List.append_assoc]

private theorem initWindowCells_getElem (x w : Word) (T i : Nat) :
    (GetElem?.getElem? (initWindowCells (x ++ w) T) i).getD none =
      if i < T then none
      else if i < T + x.length then x[i - T]?
      else if i < T + x.length + w.length then w[i - (T + x.length)]?
      else none := by
  let a : List BinaryMachine.Symbol := List.replicate T none
  let b : List BinaryMachine.Symbol := (x ++ w).map some
  let c : List BinaryMachine.Symbol := List.replicate (T + 2) none
  let abc : List BinaryMachine.Symbol := (a ++ b) ++ c
  have ha : a.length = T := by simp [a]
  have hb : b.length = x.length + w.length := by simp [b]
  have hab : (a ++ b).length = T + x.length + w.length := by simp [ha, hb, Nat.add_assoc]
  change (abc[i]?).getD none = _
  dsimp only [abc]
  by_cases hiT : i < T
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    have hrep : a[i]? = some none := by
      rw [List.getElem?_eq_getElem (by omega)]; simp [a]
    simp [hiT, hrep]
  · by_cases h1 : i < T + x.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
      have hget : b[i - a.length]? = some (some (x[i - T]'(by omega))) := by
        rw [List.getElem?_eq_getElem (by omega), List.getElem_map]
        simp [ha, List.getElem_append_left (by omega : i - T < x.length)]
      have hx_some : x[i - T]? = some (x[i - T]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      simp [hiT, h1, hget, hx_some]
    · by_cases h2 : i < T + x.length + w.length
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
        have hget : b[i - a.length]? = some (some (w[i - (T + x.length)]'(by omega))) := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_map]
          have hsub : i - T - x.length = i - (T + x.length) := by omega
          simp [ha, List.getElem_append_right (by omega : x.length ≤ i - T), hsub]
        have hw_some : w[i - (T + x.length)]? = some (w[i - (T + x.length)]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        simp [hiT, h1, h2, hget, hw_some]
      · rw [List.getElem?_append_right (by omega)]
        simp only [hiT, h1, h2, ↓reduceIte]
        rcases hc : c[i - (a ++ b).length]? with _ | s
        · rfl
        · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hc)).2; rfl

private theorem initWireState_spec (x : Word) (m T Q W : Nat) :
    let ws0 := initWireState x m T Q W
    WireWF m m Q W ws0 ∧ ws0.1.length = 2 ∧
      ∀ (w : Word), w.length = m → W = 2 * T + x.length + m + 2 →
        WireRel m Q W w ws0 (0, (T, initWindowCells (x ++ w) T)) := by
  dsimp only [initWireState]
  refine ⟨?_, rfl, ?_⟩
  · have hite (b : Bool) : (if b then m + 1 else m) < m + 2 := by cases b <;> simp
    refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, by dsimp; omega, by simp,
      by simp only [List.mem_map, List.mem_range, List.length]; rintro _ ⟨q, _, rfl⟩; exact hite _,
      by simp, by simp only [List.mem_map, List.mem_range, List.length]; rintro _ ⟨i, _, rfl⟩; exact hite _,
      by simp, by simp only [List.mem_map, List.mem_range, List.length]; rintro _ ⟨i, _, rfl⟩; exact hite _,
      by simp, by simp only [List.mem_map, List.mem_range, List.length]; rintro _ ⟨i, _, rfl⟩; dsimp only [initBitWire]; split_ifs <;> omega⟩
  · intro w hw hW
    have hev := evalDAG_initGs0 w
    have hf : wireVal (w ++ [false, true]) m = false := by
      simp [wireVal, List.getElem?_append_right (by omega : w.length ≤ m), hw]
    have ht : wireVal (w ++ [false, true]) (m + 1) = true := by
      simp [wireVal, List.getElem?_append_right (by omega : w.length ≤ m + 1), show m + 1 - w.length = 1 by omega]
    have hw_at (j : Nat) (hj : j < m) : wireVal (w ++ [false, true]) j = w[j]'(by omega) := by
      simp [wireVal, List.getElem?_append_left (by omega : j < w.length), show j < w.length by omega]
    have hbf (b : Bool) : wireVal (w ++ [false, true]) (if b then m + 1 else m) = b := by cases b <;> assumption
    refine ⟨by dsimp only; rw [hev]; exact hf, ?_, ?_, ?_, ?_⟩
    · intro q hq; dsimp only; rw [hev]
      simp only [wireAt, List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.getD_some, hbf]
      exact Bool.eq_iff_iff.mpr (by simp)
    · intro i hi; dsimp only; rw [hev]
      simp only [wireAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, hbf]
      exact Bool.eq_iff_iff.mpr (by simp)
    · intro i hi; dsimp only; rw [hev, initWindowCells_getElem]
      simp only [wireAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, hbf, hw]
      by_cases hi1 : i < T
      · simp only [hi1, ↓reduceIte, Option.isSome_none, decide_eq_false (by omega : ¬(T ≤ i ∧ i < T + x.length + m))]
      · by_cases hi2 : i < T + x.length
        · simp only [hi1, hi2, ↓reduceIte, List.getElem?_eq_getElem (by omega : i - T < x.length), Option.isSome_some, decide_eq_true (by omega : T ≤ i ∧ i < T + x.length + m)]
        · by_cases hi3 : i < T + x.length + m
          · simp only [hi1, hi2, hi3, ↓reduceIte, List.getElem?_eq_getElem (by omega : i - (T + x.length) < w.length), Option.isSome_some, and_true, Nat.le_of_not_lt hi1, decide_true]
          · simp only [hi1, hi2, hi3, ↓reduceIte, Option.isSome_none, and_false, decide_false]
    · intro i hi; dsimp only; rw [hev, initWindowCells_getElem]
      simp only [wireAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, initBitWire, hw]
      by_cases hi1 : i < T
      · simp only [hi1, ↓reduceIte, hf, Option.getD_none]
      · by_cases hi2 : i < T + x.length
        · simp only [hi1, hi2, ↓reduceIte, List.getElem?_eq_getElem (by omega : i - T < x.length), Option.getD_some, hbf]
        · by_cases hi3 : i < T + x.length + m
          · simp only [hi1, hi2, hi3, ↓reduceIte, List.getElem?_eq_getElem (by omega : i - (T + x.length) < w.length), Option.getD_some, hw_at (i - (T + x.length)) (by omega)]
          · simp only [hi1, hi2, hi3, ↓reduceIte, hf, Option.getD_none]

/-- Iterates `stepCircuit` for `t` time steps starting from `ws0`. -/
def runStepCircuit (p : BinaryMachine.Program) (m fWire Q W : Nat)
    (ws0 : WireState) (t : Nat) : WireState :=
  Nat.rec ws0 (fun _ ws => stepCircuit p m fWire Q W ws) t

private theorem runStepCircuit_spec (p : BinaryMachine.Program) (x : Word) (m T t : Nat)
    (ht : t ≤ T) :
    let Q := p.length + 1
    let W := 2 * T + x.length + m + 2
    let ws := runStepCircuit p m m Q W (initWireState x m T Q W) t
    WireWF m m Q W ws ∧
      ws.1.length ≤ 2 + t * (80 * (Q + W + 1) ^ 2) ∧
      ∀ (w : Word), w.length = m →
        WireRel m Q W w ws ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))) := by
  dsimp only
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  induction t with
  | zero =>
      obtain ⟨hwf0, hlen0, hrel0⟩ := initWireState_spec x m T Q W
      exact ⟨hwf0, by simp [runStepCircuit, hlen0], fun w hw => hrel0 w hw rfl⟩
  | succ t ih =>
      obtain ⟨hwf, hlen, hrel⟩ := ih (by omega)
      set wst := runStepCircuit p m m Q W (initWireState x m T Q W) t
      obtain ⟨_, hwf', hlen', hstep⟩ := stepCircuit_spec p m m Q W wst hwf
      have hsucc : runStepCircuit p m m Q W (initWireState x m T Q W) (t + 1) =
          stepCircuit p m m Q W wst := rfl
      refine ⟨hsucc ▸ hwf', ?_, fun w hw => ?_⟩
      · rw [hsucc, Nat.succ_mul]; omega
      · obtain ⟨hq, hlo, hhi, hclen, _⟩ := windowStep_iterate_spec p (x ++ w) T t (by omega)
        have hW : ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.2.length = W := by
          rw [hclen, List.length_append, hw]; omega
        rw [hsucc, Function.iterate_succ_apply']
        exact hstep w hw _ rfl hq (by omega) (by omega) hW (hrel w hw)

/-- Boolean DAG simulating `T` steps of `p` on input `x ++ w` (`|w| = m`) and testing
whether the final configuration halts with output `some true`. -/
def tableauDAG (p : BinaryMachine.Program) (x : Word) (m T : Nat) : List BGate × Nat :=
  let Q := p.length + 1
  let W := 2 * T + x.length + m + 2
  let fWire := m
  let wsT := runStepCircuit p m fWire Q W (initWireState x m T Q W) T
  let rh := stepReadHead m fWire W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  let accWires := (List.range Q).map fun q =>
    if acceptsState p q then wireAt wsT.2.1 fWire q else fWire
  let rAcc := emitOrList m fWire rh.1 accWires
  emitAnd m rAcc.1 rh.2.2.2 rAcc.2

/-- Correctness and cubic size bound for `tableauDAG p x m T`: produces a well-formed DAG with at most `1320 * (p.length + x.length + m + T + 1) ^ 3` gates whose output wire accepts witness `w` (`|w| = m`) iff `BinaryMachine.evaluate p (x ++ w) T = some true`. -/
theorem tableauDAG_spec (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    let dag := tableauDAG p x m T
    wfDAG m dag.1 ∧ dag.2 < m + dag.1.length ∧
      dag.1.length ≤ 1320 * (p.length + x.length + m + T + 1) ^ 3 ∧
      ∀ (w : Word), w.length = m →
        (wireVal (evalDAG w dag.1) dag.2 = true ↔
          BinaryMachine.evaluate p (x ++ w) T = some true) := by
  have hrsc := runStepCircuit_spec p x m T T (Nat.le_refl T)
  dsimp only at hrsc
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  set wsT := runStepCircuit p m m Q W (initWireState x m T Q W) T
  obtain ⟨hwfT, hlenT, hrelT⟩ := hrsc
  have srh := stepReadHead_spec m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
    hwfT.wf hwfT.f_lt hwfT.pos_lt hwfT.is_lt hwfT.bit_lt
  rcases hrh : stepReadHead m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2 with
    ⟨gsRh, wSym0, wSym1, wSym2⟩
  rw [hrh] at srh; dsimp only at srh
  obtain ⟨eRh, _, _, hs2_rh, hc_rh, hv_rh⟩ := srh
  let accWires := (List.range Q).map fun q =>
    if acceptsState p q then wireAt wsT.2.1 m q else m
  have hf_rh := eRh.lt hwfT.f_lt
  have hacc_lt : ∀ u ∈ accWires, u < m + gsRh.length := by
    simp only [accWires, List.mem_map, List.mem_range]; rintro _ ⟨q, _, rfl⟩
    split_ifs; · exact eRh.lt (wireAt_lt hwfT.f_lt hwfT.q_lt q)
    · exact hf_rh
  have sacc := emitOrList_spec eRh.wf hf_rh hacc_lt
  rcases hracc : emitOrList m m gsRh accWires with ⟨gsAcc, wAcc⟩
  rw [hracc] at sacc; dsimp only at sacc
  obtain ⟨eAcc, hoAcc, hc_acc, hv_acc⟩ := sacc
  have hs2_acc := eAcc.lt hs2_rh
  have sout := emitAnd_spec eAcc.wf hs2_acc hoAcc
  rcases hrout : emitAnd m gsAcc wSym2 wAcc with ⟨gsOut, wOut⟩
  rw [hrout] at sout; dsimp only at sout
  obtain ⟨eOut, hoOut, hc_out, hv_out⟩ := sout
  have hdag : tableauDAG p x m T = (gsOut, wOut) := by
    dsimp only [tableauDAG]
    change (let rh := stepReadHead m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2; _) = _
    rw [hrh]; dsimp only
    change (let rAcc := emitOrList m m gsRh accWires; _) = _
    rw [hracc]; dsimp only; exact hrout
  change (let dag := tableauDAG p x m T; _)
  rw [hdag]; dsimp only
  refine ⟨eOut.wf, hoOut, ?_, ?_⟩
  · have hacc_len : accWires.length = Q := by simp [accWires]
    exact tableauDAG_len_bound p.length x.length m T wsT.1.length gsRh.length gsAcc.length gsOut.length
      hlenT hc_rh (by rw [hc_acc, hacc_len]) hc_out
  · intro w hw
    have hwit := windowStep_iterate_spec p (x ++ w) T T (Nat.le_refl T)
    dsimp only at hwit
    have hrel_w := hrelT w hw
    set stT := (windowStep p)^[T] (0, (T, initWindowCells (x ++ w) T))
    obtain ⟨hqT, _, hhiT, _, _⟩ := hwit
    obtain ⟨hf_vT, hq_vT, hp_vT, hi_vT, hb_vT⟩ := hrel_w
    obtain ⟨_, _, hs2_v⟩ := hv_rh w hw stT.2.1 stT.2.2 (by omega) hf_vT hp_vT hi_vT hb_vT
    have hf_vRh : wireVal (evalDAG w gsRh) m = false :=
      (eRh.preserves w hw m hwfT.f_lt).trans hf_vT
    have hacc_v : wireVal (evalDAG w gsAcc) wAcc = acceptsState p stT.1 := by
      rw [hv_acc w hw, hf_vRh, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [accWires, List.any_eq_true, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨u, ⟨q, hq, rfl⟩, htrue⟩
        by_cases ha : acceptsState p q = true
        · simp only [ha, ↓reduceIte] at htrue
          rw [eRh.preserves w hw _ (wireAt_lt hwfT.f_lt hwfT.q_lt q), hq_vT q hq,
            decide_eq_true_eq] at htrue
          exact htrue ▸ ha
        · simp [ha, hf_vRh] at htrue
      · intro ha
        refine ⟨wireAt wsT.2.1 m stT.1, ⟨stT.1, hqT, by simp [ha]⟩, ?_⟩
        rw [eRh.preserves w hw _ (wireAt_lt hwfT.f_lt hwfT.q_lt stT.1), hq_vT stT.1 hqT]
        simp
    rw [hv_out w hw, eAcc.preserves w hw wSym2 hs2_rh, hs2_v, hacc_v,
      Bool.and_eq_true, decide_eq_true_eq, evaluate_eq_some_true_iff_windowStep]

/-- Number of variables in the compiled Cook-Levin formula for `(p, x, m, T)`. -/
def tableauVarCount (p : BinaryMachine.Program) (x : Word) (m T : Nat) : Nat :=
  m + (tableauDAG p x m T).1.length + 1

/-- Polynomial-size propositional `Formula` encoding `T`-step `BinaryMachine` acceptance
with an `m`-bit witness appended to `x`. -/
def compileTableauFormula (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    Formula (tableauVarCount p x m T) :=
  compileDAG m (tableauDAG p x m T).1 (tableauDAG p x m T).2

/-- Direct `Word`-level Cook-Levin formula encoder (`encodeFormula (compileTableauFormula p x m T)`). -/
def compileTableauWord (p : BinaryMachine.Program) (x : Word) (m T : Nat) : Word :=
  encodeDAGWord m (tableauDAG p x m T).1 (tableauDAG p x m T).2

/-- `compileTableauWord p x m T` equals `encodeFormula (compileTableauFormula p x m T)`. -/
theorem compileTableauWord_eq (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    compileTableauWord p x m T = encodeFormula (compileTableauFormula p x m T) :=
  encodeDAGWord_eq m (tableauDAG p x m T).1 (tableauDAG p x m T).2

/-- `compileTableauFormula p x m T` is satisfiable iff there exists an `m`-bit witness `w` accepted by `p` on `x ++ w` within `T` steps. -/
theorem satisfiable_compileTableauFormula_iff (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    FiniteSearch.Satisfiable (compileTableauFormula p x m T) ↔
      ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true := by
  obtain ⟨hwf, hout, _, hev⟩ := tableauDAG_spec p x m T
  exact (satisfiable_compileDAG_iff hwf hout).trans
    (exists_congr fun w => and_congr_right fun hw => hev w hw)

/-- `satWord (compileTableauWord p x m T) = true` iff some `m`-bit witness `w` causes `BinaryMachine.evaluate p (x ++ w) T = some true`. -/
theorem satWord_compileTableauWord_iff (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    satWord (compileTableauWord p x m T) = true ↔
      ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true := by
  rw [compileTableauWord_eq, satWord_encodeFormula_iff, satisfiable_compileTableauFormula_iff]

/-- Explicit degree-6 polynomial bit-length bound for the compiled Cook-Levin word `compileTableauWord p x m T`. -/
theorem compileTableauWord_length_le (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    (compileTableauWord p x m T).length ≤
      91000000 * (p.length + x.length + m + T + 1) ^ 6 := by
  obtain ⟨_, _, hgs, _⟩ := tableauDAG_spec p x m T
  have henc := encodeDAGWord_length_le m (tableauDAG p x m T).1 (tableauDAG p x m T).2
  set S := p.length + x.length + m + T + 1
  have hS1 : 1 ≤ S := by omega
  have hS_le_S3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
  have h1_le_S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hN : m + (tableauDAG p x m T).1.length + 1 ≤ 1322 * S ^ 3 := by omega
  have hsq : (m + (tableauDAG p x m T).1.length + 1) ^ 2 ≤ (1322 * S ^ 3) ^ 2 :=
    Nat.pow_le_pow_left hN 2
  have hpow : 52 * (1322 * S ^ 3) ^ 2 ≤ 91000000 * S ^ 6 := by
    rw [Nat.mul_pow, show S ^ 6 = (S ^ 3) ^ 2 by rw [← Nat.pow_mul]]; omega
  exact Nat.le_trans henc (Nat.le_trans (Nat.mul_le_mul_left 52 hsq) hpow)

/-! ### `Primrec` Proofs for `tableauDAG` & `compileTableauWord` -/

section PrimrecTableau
open Primrec

private theorem wireAt_prim {α : Type} [Primcodable α] {ws : α → List Nat} {d i : α → Nat}
    (hws : Primrec ws) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun a => wireAt (ws a) (d a) (i a)) :=
  option_getD.comp (Primrec.list_getElem?.comp hws hi) hd

private theorem emitNot_prim {α : Type} [Primcodable α] {m u : α → Nat} {gs : α → List BGate}
    (hm : Primrec m) (hgs : Primrec gs) (hu : Primrec u) :
    Primrec (fun a => emitNot (m a) (gs a) (u a)) :=
  emitNot_primrec.comp (hm.pair (hgs.pair hu))

private theorem emitAnd_prim {α : Type} [Primcodable α] {m u v : α → Nat} {gs : α → List BGate}
    (hm : Primrec m) (hgs : Primrec gs) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => emitAnd (m a) (gs a) (u a) (v a)) :=
  emitAnd_primrec.comp (hm.pair (hgs.pair (hu.pair hv)))

private theorem emitOr_prim {α : Type} [Primcodable α] {m u v : α → Nat} {gs : α → List BGate}
    (hm : Primrec m) (hgs : Primrec gs) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => emitOr (m a) (gs a) (u a) (v a)) :=
  emitOr_primrec.comp (hm.pair (hgs.pair (hu.pair hv)))

private theorem emitMux_prim {α : Type} [Primcodable α] {m sel t f : α → Nat} {gs : α → List BGate}
    (hm : Primrec m) (hgs : Primrec gs) (hsel : Primrec sel) (ht : Primrec t) (hf : Primrec f) :
    Primrec (fun a => emitMux (m a) (gs a) (sel a) (t a) (f a)) :=
  emitMux_primrec.comp (hm.pair (hgs.pair (hsel.pair (ht.pair hf))))

private theorem emitOrList_prim {α : Type} [Primcodable α] {m fWire : α → Nat}
    {gs₀ : α → List BGate} {ws : α → List Nat}
    (hm : Primrec m) (hf : Primrec fWire) (hgs : Primrec gs₀) (hws : Primrec ws) :
    Primrec (fun a => emitOrList (m a) (fWire a) (gs₀ a) (ws a)) :=
  emitOrList_primrec.comp ((hm.pair hf).pair (hgs.pair hws))

private theorem emitMapRange_prim {α β : Type} [Primcodable α] [Primcodable β]
    {step : α → List BGate × Nat → List BGate × Nat} (hstep : Primrec₂ step)
    {ctx : β → α} {gs₀ : β → List BGate} {k : β → Nat}
    (hctx : Primrec ctx) (hgs : Primrec gs₀) (hk : Primrec k) :
    Primrec (fun b => emitMapRange step (ctx b) (gs₀ b) (k b)) :=
  (emitMapRange_primrec hstep).comp (hctx.pair (hgs.pair hk))

private theorem validActionOp_primrec : Primrec validActionOp := by
  refine ((nat_le.comp (const 1) Primrec.id).and
    (nat_le.comp Primrec.id (const 5))).decide.of_eq fun op => ?_
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => simp [validActionOp, show ¬(k + 6 ≤ 5) by omega]

private theorem classifyTrans_primrec :
    Primrec (fun x : BinaryMachine.Program × (Nat × BinaryMachine.Symbol) =>
      classifyTrans x.1 x.2.1 x.2.2) := by
  let Dom := (BinaryMachine.Program × (Nat × BinaryMachine.Symbol)) × BinaryMachine.Instruction
  let _ : Primcodable Dom := inferInstance
  have p : Primrec (fun a : Dom => a.1.1) := fst.comp fst
  have q : Primrec (fun a : Dom => a.1.2.1) := fst.comp (snd.comp fst)
  have condB : Primrec (fun a : Dom => decide (a.2.1 < a.1.1.length) && validActionOp a.2.2) :=
    Primrec.and.comp ((nat_lt.comp (fst.comp snd) (list_length.comp p)).decide)
      (validActionOp_primrec.comp (snd.comp snd))
  refine (option_casesOn BinaryMachine.lookup_primrec
    ((fst.comp snd).pair (const 0))
    (cond condB snd (q.pair (const 0))).to₂).of_eq fun ⟨pv, qv, sv⟩ => ?_
  rcases hl : BinaryMachine.lookup pv qv sv with _ | ⟨qv', opv⟩ <;> simp [classifyTrans, hl]

private theorem acceptsState_primrec : Primrec₂ acceptsState := by
  let Dom := (BinaryMachine.Program × Nat) × BinaryMachine.Instruction
  let _ : Primcodable Dom := inferInstance
  have op : Primrec (fun a : Dom => a.2.2) := snd.comp snd
  have lkp : Primrec (fun a : BinaryMachine.Program × Nat => BinaryMachine.lookup a.1 a.2 (some true)) :=
    BinaryMachine.lookup_primrec.comp (fst.pair (snd.pair (const (some true))))
  refine (option_casesOn lkp (const false)
    (ite (Primrec.eq.comp op (const 0))
      (const true) (const false)).to₂).of_eq fun ⟨pv, qv⟩ => ?_
  rcases hl : BinaryMachine.lookup pv qv (some true) with _ | ⟨_, _ | _⟩ <;> simp [acceptsState, hl]

private theorem transTargetMatch_primrec :
    Primrec (fun x : (BinaryMachine.Program × (Nat × Nat)) × (Nat × BinaryMachine.Symbol) =>
      transTargetMatch x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  let Dom := (BinaryMachine.Program × (Nat × Nat)) × (Nat × BinaryMachine.Symbol)
  let _ : Primcodable Dom := inferInstance
  have p : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have mode : Primrec (fun x : Dom => x.1.2.1) := fst.comp (snd.comp fst)
  have target : Primrec (fun x : Dom => x.1.2.2) := snd.comp (snd.comp fst)
  have qs : Primrec (fun x : Dom => x.2) := snd
  have qo := classifyTrans_primrec.comp (p.pair qs)
  refine (ite (Primrec.eq.comp mode (const 0))
    ((Primrec.eq.comp (fst.comp qo) target).decide)
    ((Primrec.eq.comp (snd.comp qo) target).decide)).of_eq fun ⟨⟨pv, mv, tv⟩, ⟨qv, sv⟩⟩ => ?_
  apply Bool.eq_iff_iff.mpr; by_cases hm : mv = 0 <;> simp [transTargetMatch, hm, beq_iff_eq]

private theorem dotAndStep_primrec : Primrec₂ dotAndStep := by
  let Dom := ((Nat × Nat) × (List Nat × List Nat)) × (List BGate × Nat)
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have c2 : Primrec (fun x : Dom => x.1.2) := snd.comp fst
  have gs : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have i : Primrec (fun x : Dom => x.2.2) := snd.comp snd
  have fWire := snd.comp c1
  exact emitAnd_prim (fst.comp c1) gs
    (wireAt_prim (fst.comp c2) fWire i) (wireAt_prim (snd.comp c2) fWire i)

private theorem emitDot_prim {α : Type} [Primcodable α] {m fWire K : α → Nat}
    {gs₀ : α → List BGate} {xs ys : α → List Nat}
    (hm : Primrec m) (hf : Primrec fWire) (hgs : Primrec gs₀)
    (hxs : Primrec xs) (hys : Primrec ys) (hK : Primrec K) :
    Primrec (fun a => emitDot (m a) (fWire a) (gs₀ a) (xs a) (ys a) (K a)) := by
  have mr := emitMapRange_prim dotAndStep_primrec ((hm.pair hf).pair (hxs.pair hys)) hgs hK
  exact emitOrList_prim hm hf (fst.comp mr) (snd.comp mr)

private theorem stateRowStep_primrec : Primrec₂ stateRowStep := by
  let Dom := StateRowCtx × (List BGate × Nat)
  let _ : Primcodable Dom := inferInstance
  have pmt : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have r0 : Primrec (fun x : Dom => x.1.2) := snd.comp fst
  have gs : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have q : Primrec (fun x : Dom => x.2.2) := snd.comp snd
  have r1 := snd.comp r0; have r2 := snd.comp r1; have r3 := snd.comp r2
  have m := fst.comp r0; have fWire := fst.comp r1
  have mkW (s : BinaryMachine.Symbol) {w : Dom → Nat} (hw : Primrec w) :=
    ite (Primrec.eq.comp (transTargetMatch_primrec.comp (pmt.pair (q.pair (const s))))
      (const true)) hw fWire
  have g1 := emitOr_prim m gs
    (mkW none (fst.comp r2)) (mkW (some false) (fst.comp r3))
  exact emitOr_prim m (fst.comp g1) (snd.comp g1) (mkW (some true) (snd.comp r3))

private theorem emitStateSymPred_prim {α : Type} [Primcodable α]
    {p : α → BinaryMachine.Program} {mode target m fWire sym0 sym1 sym2 Q : α → Nat}
    {qWires : α → List Nat} {gs₀ : α → List BGate}
    (hp : Primrec p) (hmode : Primrec mode) (htarget : Primrec target)
    (hm : Primrec m) (hf : Primrec fWire)
    (hs0 : Primrec sym0) (hs1 : Primrec sym1) (hs2 : Primrec sym2)
    (hqw : Primrec qWires) (hQ : Primrec Q) (hgs : Primrec gs₀) :
    Primrec (fun a => emitStateSymPred (p a) (mode a) (target a) (m a) (fWire a)
      (sym0 a) (sym1 a) (sym2 a) (qWires a) (Q a) (gs₀ a)) := by
  let _ : Primcodable StateRowCtx := inferInstance
  have ctx := (hp.pair (hmode.pair htarget)).pair (hm.pair (hf.pair (hs0.pair (hs1.pair hs2))))
  have mr := emitMapRange_prim stateRowStep_primrec ctx hgs hQ
  exact emitDot_prim hm hf (fst.comp mr) hqw (snd.comp mr) hQ

private theorem nextQRowStep_primrec : Primrec₂ nextQRowStep := by
  let Dom := ((BinaryMachine.Program × Nat) × ((Nat × (Nat × (Nat × Nat))) × (List Nat × Nat))) ×
    (List BGate × Nat)
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have c2 : Primrec (fun x : Dom => x.1.2) := snd.comp fst
  have gs : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have q' : Primrec (fun x : Dom => x.2.2) := snd.comp snd
  have fs := fst.comp c2; have fs1 := snd.comp fs; have fs2 := snd.comp fs1
  have qQ := snd.comp c2
  exact emitStateSymPred_prim (fst.comp c1) (const 0) q'
    (snd.comp c1) (fst.comp fs) (fst.comp fs1)
    (fst.comp fs2) (snd.comp fs2)
    (fst.comp qQ) (snd.comp qQ) gs

private theorem posUpdateStep_primrec : Primrec₂ posUpdateStep := by
  let Dom := PosUpdateCtx × (List BGate × Nat)
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have c2 : Primrec (fun x : Dom => x.1.2) := snd.comp fst
  have gs : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have i : Primrec (fun x : Dom => x.2.2) := snd.comp snd
  have mv := fst.comp c2; have wp := snd.comp c2
  have m := fst.comp c1; have fWire := snd.comp c1
  have posWires := snd.comp wp
  have pLeft := ite (nat_lt.comp (succ.comp i) (fst.comp wp))
    (wireAt_prim posWires fWire (succ.comp i)) fWire
  have pRight := ite (nat_lt.comp (const 0) i)
    (wireAt_prim posWires fWire (pred.comp i)) fWire
  have a1 := emitAnd_prim m gs (fst.comp mv) (wireAt_prim posWires fWire i)
  have a2 := emitAnd_prim m (fst.comp a1) (fst.comp (snd.comp mv)) pLeft
  have a3 := emitAnd_prim m (fst.comp a2) (snd.comp (snd.comp mv)) pRight
  have o1 := emitOr_prim m (fst.comp a3) (snd.comp a1) (snd.comp a2)
  exact emitOr_prim m (fst.comp o1) (snd.comp o1) (snd.comp a3)

private theorem cellUpdateStep_primrec : Primrec₂ cellUpdateStep := by
  let Dom := CellUpdateCtx × (List BGate × Nat)
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun x : Dom => x.1.1) := fst.comp fst
  have c2 : Primrec (fun x : Dom => x.1.2) := snd.comp fst
  have gs : Primrec (fun x : Dom => x.2.1) := fst.comp snd
  have i : Primrec (fun x : Dom => x.2.2) := snd.comp snd
  have wn := fst.comp c2; have po := snd.comp c2
  have m := fst.comp c1; have fWire := snd.comp c1
  have cw := emitAnd_prim m gs
    (wireAt_prim (fst.comp po) fWire i) (fst.comp wn)
  exact emitMux_prim m (fst.comp cw) (snd.comp cw)
    (snd.comp wn) (wireAt_prim (snd.comp po) fWire i)

private theorem stepReadHead_prim {α : Type} [Primcodable α] {m fWire W : α → Nat}
    {gs0 : α → List BGate} {pw iw bw : α → List Nat}
    (hm : Primrec m) (hf : Primrec fWire) (hW : Primrec W)
    (hgs : Primrec gs0) (hpw : Primrec pw) (hiw : Primrec iw) (hbw : Primrec bw) :
    Primrec (fun a => stepReadHead (m a) (fWire a) (W a) (gs0 a) (pw a) (iw a) (bw a)) := by
  have rHis := emitDot_prim hm hf hgs hpw hiw hW
  have rHb := emitDot_prim hm hf (fst.comp rHis) hpw hbw hW
  have rSym0 := emitNot_prim hm (fst.comp rHb) (snd.comp rHis)
  have rNotHb := emitNot_prim hm (fst.comp rSym0) (snd.comp rHb)
  have rSym1 := emitAnd_prim hm (fst.comp rNotHb) (snd.comp rHis) (snd.comp rNotHb)
  have rSym2 := emitAnd_prim hm (fst.comp rSym1) (snd.comp rHis) (snd.comp rHb)
  exact (fst.comp rSym2).pair
    ((snd.comp rSym0).pair ((snd.comp rSym1).pair (snd.comp rSym2)))

private theorem stepControlOps_prim {α : Type} [Primcodable α]
    {p : α → BinaryMachine.Program} {m fWire Q s0 s1 s2 : α → Nat}
    {qw : α → List Nat} {gs6 : α → List BGate}
    (hp : Primrec p) (hm : Primrec m) (hf : Primrec fWire) (hQ : Primrec Q)
    (hs0 : Primrec s0) (hs1 : Primrec s1) (hs2 : Primrec s2)
    (hqw : Primrec qw) (hgs : Primrec gs6) :
    Primrec (fun a => stepControlOps (p a) (m a) (fWire a) (Q a) (s0 a) (s1 a) (s2 a) (qw a) (gs6 a)) := by
  have rQW := emitMapRange_prim nextQRowStep_primrec
    ((hp.pair hm).pair ((hf.pair (hs0.pair (hs1.pair hs2))).pair (hqw.pair hQ))) hgs hQ
  have opP (k : Nat) {g : α → List BGate} (hg : Primrec g) :=
    emitStateSymPred_prim hp (const 1) (const k) hm hf hs0 hs1 hs2 hqw hQ hg
  have rOp1 := opP 1 (fst.comp rQW)
  have rOp2 := opP 2 (fst.comp rOp1)
  have rOp3 := opP 3 (fst.comp rOp2)
  have rOp4 := opP 4 (fst.comp rOp3)
  have rOp5 := opP 5 (fst.comp rOp4)
  have rMove := emitOr_prim hm (fst.comp rOp5) (snd.comp rOp1) (snd.comp rOp2)
  have rStay := emitNot_prim hm (fst.comp rMove) (snd.comp rMove)
  have rWFT := emitOr_prim hm (fst.comp rStay) (snd.comp rOp4) (snd.comp rOp5)
  have rWr := emitOr_prim hm (fst.comp rWFT) (snd.comp rOp3) (snd.comp rWFT)
  exact (fst.comp rWr).pair ((snd.comp rQW).pair ((snd.comp rStay).pair
    ((snd.comp rOp1).pair ((snd.comp rOp2).pair
      ((snd.comp rWr).pair ((snd.comp rWFT).pair (snd.comp rOp5)))))))

private theorem stepUpdateTape_prim {α : Type} [Primcodable α]
    {m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : α → Nat}
    {pw iw bw : α → List Nat} {gs16 : α → List BGate}
    (hm : Primrec m) (hf : Primrec fWire) (hW : Primrec W)
    (hst : Primrec wStay) (ho1 : Primrec wOp1) (ho2 : Primrec wOp2)
    (hwr : Primrec wWr) (hwft : Primrec wWFT) (ho5 : Primrec wOp5)
    (hpw : Primrec pw) (hiw : Primrec iw) (hbw : Primrec bw) (hgs : Primrec gs16) :
    Primrec (fun a => stepUpdateTape (m a) (fWire a) (W a)
      (wStay a) (wOp1 a) (wOp2 a) (wWr a) (wWFT a) (wOp5 a)
      (pw a) (iw a) (bw a) (gs16 a)) := by
  let _ : Primcodable PosUpdateCtx := inferInstance
  let _ : Primcodable CellUpdateCtx := inferInstance
  have mf := hm.pair hf
  have rPos := emitMapRange_prim posUpdateStep_primrec
    (mf.pair ((hst.pair (ho1.pair ho2)).pair (hW.pair hpw))) hgs hW
  have rIs := emitMapRange_prim cellUpdateStep_primrec
    (mf.pair ((hwr.pair hwft).pair (hpw.pair hiw))) (fst.comp rPos) hW
  have rBit := emitMapRange_prim cellUpdateStep_primrec
    (mf.pair ((hwr.pair ho5).pair (hpw.pair hbw))) (fst.comp rIs) hW
  exact (fst.comp rBit).pair
    ((snd.comp rPos).pair ((snd.comp rIs).pair (snd.comp rBit)))

private theorem stepCircuit_primrec :
    Primrec (fun x : (BinaryMachine.Program × (Nat × (Nat × (Nat × Nat)))) × WireState =>
      stepCircuit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  let Dom := (BinaryMachine.Program × (Nat × (Nat × (Nat × Nat)))) × WireState
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun x : Dom => x.1) := fst
  have r1 := snd.comp c1; have r2 := snd.comp r1; have r3 := snd.comp r2
  have m := fst.comp r1; have fWire := fst.comp r2
  have Q := fst.comp r3; have W := snd.comp r3
  have ws : Primrec (fun x : Dom => x.2) := snd
  have tapes := snd.comp (snd.comp ws)
  have pw := fst.comp tapes
  have iw := fst.comp (snd.comp tapes)
  have bw := snd.comp (snd.comp tapes)
  have rh := stepReadHead_prim m fWire W (fst.comp ws) pw iw bw
  have rc := stepControlOps_prim (fst.comp c1) m fWire Q
    (fst.comp (snd.comp rh))
    (fst.comp (snd.comp (snd.comp rh)))
    (snd.comp (snd.comp (snd.comp rh)))
    (fst.comp (snd.comp ws)) (fst.comp rh)
  have o0 := snd.comp (snd.comp rc)
  have o1 := snd.comp o0; have o2 := snd.comp o1
  have o3 := snd.comp o2; have o4 := snd.comp o3
  have rt := stepUpdateTape_prim m fWire W
    (fst.comp o0) (fst.comp o1) (fst.comp o2)
    (fst.comp o3) (fst.comp o4) (snd.comp o4)
    pw iw bw (fst.comp rc)
  exact (fst.comp rt).pair ((fst.comp (snd.comp rc)).pair (snd.comp rt))

private theorem runStepCircuit_primrec :
    Primrec (fun x : (BinaryMachine.Program × (Nat × (Nat × (Nat × Nat)))) × (WireState × Nat) =>
      runStepCircuit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2) := by
  let _ : Primcodable ((BinaryMachine.Program × (Nat × (Nat × (Nat × Nat)))) × (WireState × Nat)) := inferInstance
  let _ : Primcodable WireState := inferInstance
  exact Primrec.nat_rec' (snd.comp snd) (fst.comp snd)
    (stepCircuit_primrec.comp
      ((fst.comp fst).pair (snd.comp snd))).to₂

private theorem initBitWire_primrec :
    Primrec (fun a : (Nat × (Nat × (Nat × (Nat × Nat)))) × (Word × Nat) =>
      initBitWire a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.2.2.2 a.2.2 a.2.1) := by
  let Dom := (Nat × (Nat × (Nat × (Nat × Nat)))) × (Word × Nat)
  let _ : Primcodable Dom := inferInstance
  have c1 : Primrec (fun a : Dom => a.1) := fst
  have x : Primrec (fun a : Dom => a.2.1) := fst.comp snd
  have i : Primrec (fun a : Dom => a.2.2) := snd.comp snd
  have r1 := snd.comp c1; have r2 := snd.comp r1; have r3 := snd.comp r2
  have fWire := fst.comp c1; have tWire := fst.comp r1; have T := fst.comp r2
  have Tnx := nat_add.comp T (fst.comp r3)
  have xbit := option_getD.comp
    (Primrec.list_getElem?.comp x (nat_sub.comp i T))
    (const false)
  exact ite (nat_lt.comp i T) fWire <|
    ite (nat_lt.comp i Tnx)
      (ite (Primrec.eq.comp xbit (const true)) tWire fWire) <|
    ite (nat_lt.comp i (nat_add.comp Tnx (snd.comp r3)))
      (nat_sub.comp i Tnx) fWire

private theorem initWireState_primrec :
    Primrec (fun a : Word × (Nat × (Nat × (Nat × Nat))) =>
      initWireState a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  let Dom := Word × (Nat × (Nat × (Nat × Nat)))
  let _ : Primcodable Dom := inferInstance
  let MDom := Dom × Nat
  let _ : Primcodable MDom := inferInstance
  have r0 : Primrec (fun a : Dom => a.2) := snd
  have r1 := snd.comp r0; have r2 := snd.comp r1
  have x : Primrec (fun a : Dom => a.1) := fst
  have m := fst.comp r0; have T := fst.comp r1
  have Q := fst.comp r2; have W := snd.comp r2
  have tWire := succ.comp m
  have dT : Primrec (fun z : MDom => z.1.2.2.1) := T.comp fst
  have dz2 : Primrec (fun z : MDom => z.2) := snd
  have dEnd : Primrec (fun z : MDom => z.1.2.2.1 + z.1.1.length + z.1.2.1) :=
    nat_add.comp (nat_add.comp dT (list_length.comp (x.comp fst))) (m.comp fst)
  have qWires0 : Primrec (fun a : Dom =>
      (List.range a.2.2.2.1).map fun q => if q == 0 then a.2.1 + 1 else a.2.1) :=
    (list_map (list_range.comp Q)
      (ite (Primrec.eq.comp dz2 (const 0))
        (tWire.comp fst) (m.comp fst)).to₂).of_eq fun a =>
      List.map_congr_left fun q _ => by by_cases hq : q = 0 <;> simp [hq]
  have posWires0 : Primrec (fun a : Dom =>
      (List.range a.2.2.2.2).map fun i => if i == a.2.2.1 then a.2.1 + 1 else a.2.1) :=
    (list_map (list_range.comp W)
      (ite (Primrec.eq.comp dz2 dT)
        (tWire.comp fst) (m.comp fst)).to₂).of_eq fun a =>
      List.map_congr_left fun i _ => by by_cases hi : i = a.2.2.1 <;> simp [hi]
  have isSomeWires0 : Primrec (fun a : Dom =>
      (List.range a.2.2.2.2).map fun i =>
        if decide (a.2.2.1 ≤ i ∧ i < a.2.2.1 + a.1.length + a.2.1) then a.2.1 + 1 else a.2.1) :=
    (list_map (list_range.comp W)
      (cond (((nat_le.comp dT dz2).and (nat_lt.comp dz2 dEnd)).decide)
        (tWire.comp fst) (m.comp fst)).to₂).of_eq fun a =>
      List.map_congr_left fun i _ => by by_cases hc : a.2.2.1 ≤ i ∧ i < a.2.2.1 + a.1.length + a.2.1 <;> simp [hc]
  have ctxB := (m.comp fst).pair ((tWire.comp fst).pair (dT.pair
    ((list_length.comp (x.comp fst)).pair (m.comp fst))))
  have bitWires0 := list_map (list_range.comp W)
    (initBitWire_primrec.comp (ctxB.pair ((x.comp fst).pair dz2))).to₂
  exact (const ([(1, (0, 0)), (0, (0, 0))] : List BGate)).pair
    (qWires0.pair (posWires0.pair (isSomeWires0.pair bitWires0)))

/-- `tableauDAG` is primitive recursive in `(p, (x, (m, T)))`. -/
theorem tableauDAG_primrec :
    Primrec (fun a : BinaryMachine.Program × (Word × (Nat × Nat)) =>
      tableauDAG a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let Dom := BinaryMachine.Program × (Word × (Nat × Nat))
  let _ : Primcodable Dom := inferInstance
  have p : Primrec (fun a : Dom => a.1) := fst
  have x : Primrec (fun a : Dom => a.2.1) := fst.comp snd
  have mT : Primrec (fun a : Dom => a.2.2) := snd.comp snd
  have m := fst.comp mT; have T := snd.comp mT
  have Q := succ.comp (list_length.comp p)
  have W := nat_add.comp (nat_add.comp
    (nat_add.comp (nat_mul.comp (const 2) T) (list_length.comp x)) m)
    (const 2)
  have wsT := runStepCircuit_primrec.comp ((p.pair (m.pair (m.pair (Q.pair W)))).pair
    ((initWireState_primrec.comp (x.pair (m.pair (T.pair (Q.pair W))))).pair T))
  have tapesT := snd.comp (snd.comp wsT)
  have rh := stepReadHead_prim m m W (fst.comp wsT)
    (fst.comp tapesT) (fst.comp (snd.comp tapesT))
    (snd.comp (snd.comp tapesT))
  have qWiresT := fst.comp (snd.comp wsT)
  let ADom := Dom × Nat
  let _ : Primcodable ADom := inferInstance
  have aq : Primrec (fun z : ADom => z.2) := snd
  have accWires := list_map (list_range.comp Q)
    (ite (Primrec.eq.comp (acceptsState_primrec.comp (p.comp fst) aq) (const true))
      (wireAt_prim (qWiresT.comp fst) (m.comp fst) aq)
      (m.comp fst)).to₂
  have rAcc := emitOrList_prim m m (fst.comp rh) accWires
  exact emitAnd_prim m (fst.comp rAcc)
    (snd.comp (snd.comp (snd.comp rh))) (snd.comp rAcc)

/-- `compileTableauWord` is primitive recursive in `(p, (x, (m, T)))`. -/
theorem compileTableauWord_primrec :
    Primrec (fun a : BinaryMachine.Program × (Word × (Nat × Nat)) =>
      compileTableauWord a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  encodeDAGWord_primrec.comp
    ((fst.comp (snd.comp snd)).pair tableauDAG_primrec)

end PrimrecTableau

/-- Binary language `L : Word → Bool` belongs to `InP` iff some `BinaryMachine.Program` decides `L x` within step bound `c * (x.length + 1) ^ k`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : Nat),
    ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some (L x)

/-- Binary language `L : Word → Bool` belongs to `InNP` iff some `BinaryMachine.Program` verifier accepts `x ++ w` in polynomial time for some witness `w` of exact polynomial length `cw * (x.length + 1) ^ kw` iff `L x = true`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧
        BinaryMachine.evaluate p (x ++ w) (ct * (x.length + 1) ^ kt) = some true

/-- Polynomial-size primitive-recursive many-one reducibility between binary languages `L₁` and `L₂`. -/
def PolyPrimrecReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (f : Word → Word) (C d : Nat), Primrec f ∧
    (∀ x : Word, (f x).length ≤ C * (x.length + 1) ^ d) ∧
    (∀ x : Word, L₁ x = L₂ (f x))

/-- `InP satWord` holds iff the arithmetic sentence `satExists` is true in the standard model `Nat`. -/
theorem inP_satWord_iff_satExists :
    InP satWord ↔ satExists.Evalb (M := Nat) ![] := by
  rw [satExists_nat_iff]
  exact ⟨fun ⟨p, c, k, hp⟩ => ⟨Encodable.encode p, c, k, fun xs => by simp [hp xs]⟩,
    fun ⟨e, c, k, he⟩ => ⟨BinaryMachine.decodeProgram e, c, k, he⟩⟩

/-- Cook-Levin reduction: every language `L` satisfying `InNP L` admits a polynomial-size primitive-recursive many-one reduction (`PolyPrimrecReduces L satWord`) to `satWord`. -/
theorem inNP_polyPrimrecReduces_satWord {L : Word → Bool} (hL : InNP L) :
    PolyPrimrecReduces L satWord := by
  rcases hL with ⟨p, cw, kw, ct, kt, hp⟩
  let polyP (c k : Nat) : Primrec (fun x : Word => c * (x.length + 1) ^ k) :=
    Primrec.nat_mul.comp (Primrec.const c)
      (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp Primrec.list_length) (Primrec.const k))
  let mw (x : Word) : Nat := cw * (x.length + 1) ^ kw
  let Tw (x : Word) : Nat := ct * (x.length + 1) ^ kt
  have hcomp := compileTableauWord_primrec.comp ((Primrec.const p).pair (Primrec.id.pair ((polyP cw kw).pair (polyP ct kt))))
  let K := kw + kt + 1
  let B := p.length + cw + ct + 2
  refine ⟨fun x => compileTableauWord p x (mw x) (Tw x), 91000000 * B ^ 6, 6 * K, hcomp,
    fun x => ?_, fun x => Bool.eq_iff_iff.mpr ((hp x).trans (satWord_compileTableauWord_iff p x (mw x) (Tw x)).symm)⟩
  set N := x.length + 1
  have hN1 : 1 ≤ N := by omega
  have hmw_le : mw x ≤ cw * N ^ K := Nat.mul_le_mul_left cw (Nat.pow_le_pow_right hN1 (by omega))
  have hTw_le : Tw x ≤ ct * N ^ K := Nat.mul_le_mul_left ct (Nat.pow_le_pow_right hN1 (by omega))
  have hp_le : p.length ≤ p.length * N ^ K := by simpa using Nat.mul_le_mul_left p.length (Nat.one_le_pow K N hN1)
  have hx_le : x.length + 1 ≤ 1 * N ^ K := by simpa [N] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ K)
  have hB_exp : B * N ^ K = p.length * N ^ K + cw * N ^ K + ct * N ^ K + 2 * N ^ K := by simp [B, Nat.add_mul]
  have h6 : (p.length + x.length + mw x + Tw x + 1) ^ 6 ≤ B ^ 6 * N ^ (6 * K) := by
    simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K 6] using Nat.pow_le_pow_left (by omega : _ ≤ B * N ^ K) 6
  exact Nat.le_trans (compileTableauWord_length_le p x (mw x) (Tw x))
    (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 91000000 h6)

end CookLevin

end PNP.SATCertificate
