import PNP.ExtendedFregeTFNPWitnessing
import PNP.HardnessVsRandomnessNW

/-!
# Proof Complexity Generators: `τ`-Formulas, Student–Teacher Games, and Flagship Generators

This support module mechanizes the propositional core of the theory of **proof complexity
generators** (Krajíček; Alekhnovich–Ben-Sasson–Razborov–Wigderson): Boolean circuit maps
`g : {0,1}^n → {0,1}^m` with `m > n` together with the propositional formulas `τ(g)_b` asserting
that a string `b` lies outside the range of `g`.

## Contents

1. **Tseitin translation of circuit maps (`gatesCNF`, `gates_consistent_iff`)**: a total clause
   translation of `OracleCircuit.Gate` lists over an arbitrary variable layout, proved exactly
   equivalent to the functional gate semantics `evalPureAt`.
2. **Student–Teacher game formulas (`Student`, `KPTWins`, `gameCNF`)**: the `k`-round
   counterexample game for finding a non-image of `g`, its Herbrand-style winning condition, and
   the propositional encoding `gameCNF` of the statement "the Teacher refutes every candidate",
   with `gameCNF_unsat_iff_kptWins`, the clause bound `gameCNF_length_le`, and the width bound
   `gameCNF_width_le`.
3. **`τ`-formulas (`tauCNF`, `tauFormula`)**: the one-round instance with a constant candidate,
   `tauFormula_tautology_iff_not_in_range`, `exists_non_image_tau_tautology`, and Extended Frege
   provability `tau_efProof_iff_non_image`.
4. **Generator families and hardness (`PCGen`, `HardFor`, `IterHardFor`, `HardForVerifier`)**,
   with `iterHardFor_implies_hardFor`.
5. **The truth-table generator (`ttGen`)**: `tau_ttGen_iff_circuit_lower_bound` and
   `ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P`.
6. **The Nisan–Wigderson generator as a circuit map (`nwCircuit`)**: `nwCircuit_eval`,
   `nwGen_circuit_size_poly`, and `tau_nwGen_iff_not_in_range`.
7. **Dual weak pigeonhole generators (`dWPHPGen`) and range avoidance**:
   `tau_avoid_instance_iff` and `tau_dwphp_iff_avoid_instance`.

Semantics are total: gate references that are out of range read `false` both in `evalPureAt`
and in the clause translation, so the correctness theorems need no well-formedness hypotheses.

Scope note: the module defines hardness notions and proves the exact semantic correspondence
between `τ`-formulas, range avoidance, and circuit lower bounds. It does not assert that any
concrete generator is hard for any concrete proof system.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ProofComplexityGenerators

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen evalPure circuitTable)
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OracleCircuit (lookup evalGates)

/-- Binary word represented as a list of Booleans. -/
abbrev Word := List Bool

/-! ## Section 1: Total Tseitin Translation of `OracleCircuit.Gate` Lists -/

/-- Truth value of the variable with index `i` under `a`, defaulting to `false` out of range. -/
def varVal {N : Nat} (a : Assignment N) (i : Nat) : Bool :=
  if h : i < N then a ⟨i, h⟩ else false

/-- Literal of polarity `sign` on variable index `i`; an out-of-range index denotes the constant
`false` variable, so the term degenerates to the constant `!sign`. -/
def varTerm (N i : Nat) (sign : Bool) : TseitinTerm N :=
  if h : i < N then .lit ⟨⟨i, h⟩, sign⟩ else .const (!sign)

/-- A `varTerm` evaluates to the comparison of the variable value with its polarity. -/
theorem varTerm_eval {N : Nat} (a : Assignment N) (i : Nat) (sign : Bool) :
    (varTerm N i sign).eval a = (varVal a i == sign) := by
  by_cases h : i < N
  · simp only [varTerm, varVal, h, ↓reduceDIte, TseitinTerm.eval, Lit.eval]
  · simp only [varTerm, varVal, h, ↓reduceDIte, TseitinTerm.eval]
    cases sign <;> rfl

/-- Literal on the variable of gate `i` under layout `gateIdx`, guarded by `i < bound`: a
reference to a gate at or beyond `bound` reads the constant `false`. -/
def refTerm (N : Nat) (gateIdx : Nat → Nat) (bound i : Nat) (sign : Bool) : TseitinTerm N :=
  if i < bound then varTerm N (gateIdx i) sign else .const (!sign)

/-- A `refTerm` evaluates to the guarded gate-variable value compared with its polarity. -/
theorem refTerm_eval {N : Nat} (a : Assignment N) (gateIdx : Nat → Nat) (bound i : Nat)
    (sign : Bool) :
    (refTerm N gateIdx bound i sign).eval a =
      ((decide (i < bound) && varVal a (gateIdx i)) == sign) := by
  by_cases h : i < bound
  · simp only [refTerm, h, ↓reduceIte, varTerm_eval, decide_true, Bool.true_and]
  · simp only [refTerm, h, ↓reduceIte, TseitinTerm.eval, decide_false, Bool.false_and]
    cases sign <;> rfl

/-- Functional semantics of a single gate given input reader `X` and predecessor reader `P`
(oracle gates read the empty oracle and therefore evaluate to `false`). -/
def gateSem (X P : Nat → Bool) : OracleCircuit.Gate → Bool
  | .falsum => false
  | .verum => true
  | .input i => X i
  | .neg i => !P i
  | .conj i l => P i && P l
  | .oracle _ => false

/-- `gateSem` on list readers coincides with `OracleCircuit.Gate.eval` under the empty oracle. -/
theorem gateSem_lookup (x prev : Word) (g : OracleCircuit.Gate) :
    gateSem (lookup x) (lookup prev) g = g.eval emptyOracle x prev := by
  cases g <;> rfl

/-- `gateSem` only depends on the pointwise values of its two readers. -/
theorem gateSem_congr {X X' P P' : Nat → Bool} (hX : ∀ i, X i = X' i) (hP : ∀ i, P i = P' i)
    (g : OracleCircuit.Gate) : gateSem X P g = gateSem X' P' g := by
  have h1 : X = X' := funext hX
  have h2 : P = P' := funext hP
  rw [h1, h2]

/-- Evaluation of a concatenated CNF is the conjunction of the evaluations of its parts. -/
theorem cnf_eval_append {N : Nat} (c₁ c₂ : CNF N) (a : Assignment N) :
    CNF.eval (c₁ ++ c₂) a = (CNF.eval c₁ a && CNF.eval c₂ a) := by
  simp only [CNF.eval, List.all_append]

/-- Tseitin clauses asserting that the variable of gate `j` equals the gate function of `g`
applied to the input variables (layout `inIdx`) and earlier gate variables (layout `gateIdx`). -/
def gateClauses (N : Nat) (inIdx gateIdx : Nat → Nat) (j : Nat) : OracleCircuit.Gate → CNF N
  | .falsum => termsToClauses [varTerm N (gateIdx j) false]
  | .verum => termsToClauses [varTerm N (gateIdx j) true]
  | .input i =>
      termsToClauses [varTerm N (gateIdx j) false, varTerm N (inIdx i) true] ++
        termsToClauses [varTerm N (gateIdx j) true, varTerm N (inIdx i) false]
  | .neg i =>
      termsToClauses [varTerm N (gateIdx j) false, refTerm N gateIdx j i false] ++
        termsToClauses [varTerm N (gateIdx j) true, refTerm N gateIdx j i true]
  | .conj i l =>
      termsToClauses [varTerm N (gateIdx j) false, refTerm N gateIdx j i true] ++
        (termsToClauses [varTerm N (gateIdx j) false, refTerm N gateIdx j l true] ++
          termsToClauses [varTerm N (gateIdx j) true, refTerm N gateIdx j i false,
            refTerm N gateIdx j l false])
  | .oracle _ => termsToClauses [varTerm N (gateIdx j) false]

/-- Each gate contributes at most three Tseitin clauses. -/
theorem gateClauses_length_le (N : Nat) (inIdx gateIdx : Nat → Nat) (j : Nat)
    (g : OracleCircuit.Gate) : (gateClauses N inIdx gateIdx j g).length ≤ 3 := by
  cases g with
  | falsum => exact Nat.le_trans (termsToClauses_length _) (by decide)
  | verum => exact Nat.le_trans (termsToClauses_length _) (by decide)
  | input i =>
      have h1 := termsToClauses_length [varTerm N (gateIdx j) false, varTerm N (inIdx i) true]
      have h2 := termsToClauses_length [varTerm N (gateIdx j) true, varTerm N (inIdx i) false]
      simp only [gateClauses, List.length_append]; omega
  | neg i =>
      have h1 := termsToClauses_length
        [varTerm N (gateIdx j) false, refTerm N gateIdx j i false]
      have h2 := termsToClauses_length
        [varTerm N (gateIdx j) true, refTerm N gateIdx j i true]
      simp only [gateClauses, List.length_append]; omega
  | conj i l =>
      have h1 := termsToClauses_length
        [varTerm N (gateIdx j) false, refTerm N gateIdx j i true]
      have h2 := termsToClauses_length
        [varTerm N (gateIdx j) false, refTerm N gateIdx j l true]
      have h3 := termsToClauses_length
        [varTerm N (gateIdx j) true, refTerm N gateIdx j i false, refTerm N gateIdx j l false]
      simp only [gateClauses, List.length_append]; omega
  | oracle is => exact Nat.le_trans (termsToClauses_length _) (by decide)

/-- **Single-gate Tseitin correctness:** the clauses of gate `j` hold under `a` exactly when the
variable of gate `j` carries the gate function of its guarded predecessors. -/
theorem gateClauses_eval {N : Nat} (inIdx gateIdx : Nat → Nat) (j : Nat)
    (g : OracleCircuit.Gate) (a : Assignment N) :
    (gateClauses N inIdx gateIdx j g).eval a =
      (varVal a (gateIdx j) ==
        gateSem (fun i => varVal a (inIdx i))
          (fun i => decide (i < j) && varVal a (gateIdx i)) g) := by
  cases g with
  | falsum =>
      simp only [gateClauses, termsToClauses_eval, List.any_cons, List.any_nil, varTerm_eval,
        gateSem, Bool.or_false]
  | verum =>
      simp only [gateClauses, termsToClauses_eval, List.any_cons, List.any_nil, varTerm_eval,
        gateSem, Bool.or_false]
  | input i =>
      simp only [gateClauses, cnf_eval_append, termsToClauses_eval, List.any_cons, List.any_nil,
        varTerm_eval, gateSem, Bool.or_false]
      cases varVal a (gateIdx j) <;> cases varVal a (inIdx i) <;> rfl
  | neg i =>
      simp only [gateClauses, cnf_eval_append, termsToClauses_eval, List.any_cons, List.any_nil,
        varTerm_eval, refTerm_eval, gateSem, Bool.or_false]
      cases varVal a (gateIdx j) <;> cases (decide (i < j) && varVal a (gateIdx i)) <;> rfl
  | conj i l =>
      simp only [gateClauses, cnf_eval_append, termsToClauses_eval, List.any_cons, List.any_nil,
        varTerm_eval, refTerm_eval, gateSem, Bool.or_false]
      cases varVal a (gateIdx j) <;> cases (decide (i < j) && varVal a (gateIdx i)) <;>
        cases (decide (l < j) && varVal a (gateIdx l)) <;> rfl
  | oracle is =>
      simp only [gateClauses, termsToClauses_eval, List.any_cons, List.any_nil, varTerm_eval,
        gateSem, Bool.or_false]

/-- Tseitin clauses for a gate list whose first gate sits at position `j`. -/
def gatesCNF (N : Nat) (inIdx gateIdx : Nat → Nat) : Nat → List OracleCircuit.Gate → CNF N
  | _, [] => []
  | j, g :: gs => gateClauses N inIdx gateIdx j g ++ gatesCNF N inIdx gateIdx (j + 1) gs

/-- A gate list of length `L` contributes at most `3 * L` Tseitin clauses. -/
theorem gatesCNF_length_le (N : Nat) (inIdx gateIdx : Nat → Nat) (j : Nat)
    (gs : List OracleCircuit.Gate) :
    (gatesCNF N inIdx gateIdx j gs).length ≤ 3 * gs.length := by
  induction gs generalizing j with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      have h1 := gateClauses_length_le N inIdx gateIdx j g
      have h2 := ih (j + 1)
      simp only [gatesCNF, List.length_append, List.length_cons]; omega

/-- **Gate-list Tseitin correctness:** `gatesCNF` holds under `a` exactly when every gate
variable carries the gate function of its guarded predecessors. -/
theorem gatesCNF_eval_iff {N : Nat} (inIdx gateIdx : Nat → Nat) (j : Nat)
    (gs : List OracleCircuit.Gate) (a : Assignment N) :
    (gatesCNF N inIdx gateIdx j gs).eval a = true ↔
      ∀ (i : Nat) (hi : i < gs.length),
        varVal a (gateIdx (j + i)) =
          gateSem (fun t => varVal a (inIdx t))
            (fun t => decide (t < j + i) && varVal a (gateIdx t)) gs[i] := by
  induction gs generalizing j with
  | nil =>
      constructor
      · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro _; rfl
  | cons g gs ih =>
      rw [gatesCNF, cnf_eval_append, Bool.and_eq_true, gateClauses_eval, ih (j + 1)]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => exact eq_of_beq h0
        | succ i =>
            have hi' : i < gs.length := Nat.lt_of_succ_lt_succ hi
            have h := hrest i hi'
            have harith : j + 1 + i = j + (i + 1) := by omega
            rw [harith] at h
            exact h
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have h0 := h 0 (Nat.succ_pos _)
          exact beq_iff_eq.mpr h0
        · have hs := h (i + 1) (Nat.succ_lt_succ hi)
          have harith : j + 1 + i = j + (i + 1) := by omega
          rw [harith]
          exact hs

/-- Looking up an index at or beyond the length of a word returns `false`. -/
theorem lookup_of_le {xs : Word} {i : Nat} (h : xs.length ≤ i) : lookup xs i = false := by
  simp only [lookup, List.getElem?_eq_none h, Option.getD_none]

/-- Sequential gate evaluation extends its accumulator by exactly one value per gate. -/
theorem evalGates_length (A : Word → Bool) (x : Word) (gs : List OracleCircuit.Gate)
    (acc : Word) : (evalGates A x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [evalGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Sequential gate evaluation never changes values already stored in its accumulator. -/
theorem lookup_evalGates_of_lt (A : Word → Bool) (x : Word) (gs : List OracleCircuit.Gate)
    (acc : Word) {i : Nat} (hi : i < acc.length) :
    lookup (evalGates A x gs acc) i = lookup acc i := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [evalGates, ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      exact lookup_append_left_lt hi

/-- Reading a gate index at or beyond the gate count yields `false`. -/
theorem evalPureAt_of_le {gs : List OracleCircuit.Gate} {x : Word} {o : Nat}
    (h : gs.length ≤ o) : evalPureAt gs x o = false := by
  unfold evalPureAt
  exact lookup_of_le (by rw [evalGates_length, List.length_nil, Nat.zero_add]; exact h)

/-- **Determinism of gate constraints (accumulator form):** any reader `P` agreeing with `acc`
on the first `j` positions and satisfying the gate equations of `gs` from position `j` on
agrees with the sequential evaluation of `gs` started from `acc`. -/
theorem gates_determined_acc (x : Word) (P : Nat → Bool) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word) (j : Nat), acc.length = j →
      (∀ i, i < j → P i = lookup acc i) →
      (∀ (i : Nat) (hi : i < gs.length),
        P (j + i) = gateSem (lookup x) (fun t => decide (t < j + i) && P t) gs[i]) →
      ∀ i, i < j + gs.length → P i = lookup (evalGates emptyOracle x gs acc) i
  | [], acc, j, _, hacc, _ => fun i hi => hacc i (by simpa using hi)
  | g :: gs, acc, j, hlen, hacc, hgs => by
      intro i hi
      have hg0 := hgs 0 (Nat.succ_pos _)
      have hfun : ∀ t, (decide (t < j + 0) && P t) = lookup acc t := by
        intro t
        by_cases ht : t < j
        · simp only [Nat.add_zero, ht, decide_true, Bool.true_and, hacc t ht]
        · simp only [Nat.add_zero, ht, decide_false, Bool.false_and]
          exact (lookup_of_le (by omega)).symm
      have hPj : P j = g.eval emptyOracle x acc := by
        have h := hg0
        rw [Nat.add_zero] at h
        rw [h, ← gateSem_lookup]
        exact gateSem_congr (fun _ => rfl) (fun t => by simpa using hfun t) g
      have hacc' : ∀ t, t < j + 1 → P t = lookup (acc ++ [g.eval emptyOracle x acc]) t := by
        intro t ht
        by_cases htj : t < j
        · rw [hacc t htj, lookup_append_left_lt (by omega)]
        · have hte : t = j := by omega
          subst hte
          rw [hPj, lookup_append_singleton_eq hlen]
      have hgs' : ∀ (i : Nat) (hi : i < gs.length),
          P (j + 1 + i) = gateSem (lookup x) (fun t => decide (t < j + 1 + i) && P t) gs[i] := by
        intro i hi
        have h := hgs (i + 1) (Nat.succ_lt_succ hi)
        have harith : j + (i + 1) = j + 1 + i := by omega
        rw [harith] at h
        exact h
      have hlen' : (acc ++ [g.eval emptyOracle x acc]).length = j + 1 := by
        rw [List.length_append, List.length_singleton, hlen]
      have hi' : i < j + 1 + gs.length := by
        rw [List.length_cons] at hi; omega
      exact gates_determined_acc x P gs _ (j + 1) hlen' hacc' hgs' i hi'

/-- **Consistency of sequential evaluation (accumulator form):** the values computed by
`evalGates` satisfy every gate equation of `gs`. -/
theorem evalGates_consistent_acc (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word) (i : Nat) (hi : i < gs.length),
      lookup (evalGates emptyOracle x gs acc) (acc.length + i) =
        gateSem (lookup x)
          (fun t => decide (t < acc.length + i) &&
            lookup (evalGates emptyOracle x gs acc) t) gs[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, i, hi => by
      have hlen' : (acc ++ [g.eval emptyOracle x acc]).length = acc.length + 1 := by
        rw [List.length_append, List.length_singleton]
      cases i with
      | zero =>
          have hval : lookup (evalGates emptyOracle x (g :: gs) acc) (acc.length + 0) =
              g.eval emptyOracle x acc := by
            rw [Nat.add_zero, evalGates, lookup_evalGates_of_lt _ _ _ _ (by rw [hlen']; omega)]
            exact lookup_append_singleton_eq rfl
          rw [hval, ← gateSem_lookup]
          refine gateSem_congr (fun _ => rfl) (fun t => ?_) g
          by_cases ht : t < acc.length
          · simp only [Nat.add_zero, ht, decide_true, Bool.true_and]
            rw [evalGates, lookup_evalGates_of_lt _ _ _ _ (by rw [hlen']; omega)]
            exact (lookup_append_left_lt ht).symm
          · simp only [Nat.add_zero, ht, decide_false, Bool.false_and]
            exact lookup_of_le (by omega)
      | succ i =>
          have hi' : i < gs.length := Nat.lt_of_succ_lt_succ hi
          have ih := evalGates_consistent_acc x gs (acc ++ [g.eval emptyOracle x acc]) i hi'
          rw [hlen'] at ih
          have harith : acc.length + (i + 1) = acc.length + 1 + i := by omega
          rw [harith]
          exact ih

/-- **Exact Tseitin characterization of gate lists:** a reader `P` whose input reader agrees
with the word `x` satisfies all gate equations of `gs` iff it agrees with `evalPureAt gs x` on
every gate position. -/
theorem gates_consistent_iff (gs : List OracleCircuit.Gate) (x : Word) (X P : Nat → Bool)
    (hX : ∀ i, X i = lookup x i) :
    (∀ (o : Nat) (ho : o < gs.length),
      P o = gateSem X (fun t => decide (t < o) && P t) gs[o]) ↔
      ∀ o, o < gs.length → P o = evalPureAt gs x o := by
  constructor
  · intro h o ho
    have hgs : ∀ (i : Nat) (hi : i < gs.length),
        P (0 + i) = gateSem (lookup x) (fun t => decide (t < 0 + i) && P t) gs[i] := by
      intro i hi
      rw [Nat.zero_add, h i hi]
      exact gateSem_congr hX (fun _ => rfl) _
    exact gates_determined_acc x P gs [] 0 rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) hgs o
      (by rw [Nat.zero_add]; exact ho)
  · intro h o ho
    have hc := evalGates_consistent_acc x gs [] o ho
    simp only [List.length_nil, Nat.zero_add] at hc
    rw [h o ho]
    unfold evalPureAt
    rw [hc]
    refine gateSem_congr (fun i => (hX i).symm) (fun t => ?_) _
    by_cases ht : t < o
    · simp only [ht, decide_true, Bool.true_and]
      exact (h t (Nat.lt_trans ht ho)).symm
    · simp only [ht, decide_false, Bool.false_and]

/-! ## Section 2: The Student–Teacher Game and Its Propositional Encoding `gameCNF`

In the `k`-round game for a circuit map `G`, the Student proposes a candidate non-image `b₀`;
the Teacher either fails or answers with a preimage `x₀` (`G(x₀) = b₀`); the Student then
proposes `b₁` depending on `x₀`, and so on. The Student wins if some candidate is not refuted.
`KPTWins` is the Herbrand-style winning condition quantifying over all answer sequences, and
`gameCNF` is the conjunction "every candidate is refuted", whose unsatisfiability is exactly
`KPTWins` for Student moves computed by circuits. -/

/-- Source of a single candidate bit of a Student move: a constant, a bit of the concatenated
Teacher answers received so far, or the output of a gate of the Student circuit. -/
inductive StudentWire where
  | const (b : Bool)
  | answer (idx : Nat)
  | gate (o : Nat)
  deriving DecidableEq, Repr

/-- A circuit-computed Student: a gate list reading the concatenated Teacher answers, and for
every round `i` and output position `j` the wire `move i j` supplying candidate bit `j`. -/
structure Student where
  gates : List OracleCircuit.Gate
  move : Nat → Nat → StudentWire

/-- Concatenation of the Teacher answers `pre`, each read as exactly `n` bits. -/
def transcriptWord (n : Nat) (pre : List Word) : Word :=
  (List.range (pre.length * n)).map (fun idx => lookup (pre.getD (idx / n) []) (idx % n))

/-- The transcript word of `pre` has length `pre.length * n`. -/
@[simp] theorem transcriptWord_length (n : Nat) (pre : List Word) :
    (transcriptWord n pre).length = pre.length * n := by
  simp only [transcriptWord, List.length_map, List.length_range]

/-- Bit `idx` of the transcript word is bit `idx % n` of answer number `idx / n`. -/
theorem lookup_transcriptWord (n : Nat) (pre : List Word) (idx : Nat) :
    lookup (transcriptWord n pre) idx =
      (decide (idx < pre.length * n) && lookup (pre.getD (idx / n) []) (idx % n)) := by
  by_cases h : idx < pre.length * n
  · have hlen : idx < (transcriptWord n pre).length := by rw [transcriptWord_length]; exact h
    rw [lookup_eq_getElem hlen]
    simp only [transcriptWord, List.getElem_map, List.getElem_range, h, decide_true,
      Bool.true_and]
  · rw [lookup_of_le (by rw [transcriptWord_length]; omega)]
    simp only [h, decide_false, Bool.false_and]

/-- Value of a Student wire on the transcript word `xw`. -/
def Student.wireVal (St : Student) (xw : Word) : StudentWire → Bool
  | .const b => b
  | .answer idx => lookup xw idx
  | .gate o => evalPureAt St.gates xw o

/-- The `m`-bit candidate proposed by `St` in round `i` on transcript word `xw`. -/
def Student.candidate (St : Student) (m i : Nat) (xw : Word) : Word :=
  (List.range m).map (fun j => St.wireVal xw (St.move i j))

/-- Every candidate has exactly `m` bits. -/
@[simp] theorem Student.candidate_length (St : Student) (m i : Nat) (xw : Word) :
    (St.candidate m i xw).length = m := by
  simp only [Student.candidate, List.length_map, List.length_range]

/-- The strategy function of a circuit Student: the candidate proposed after the Teacher
answers `pre` (answers of `n` bits, candidates of `m` bits). -/
def Student.strategy (St : Student) (n m : Nat) (pre : List Word) : Word :=
  St.candidate m pre.length (transcriptWord n pre)

/-- **Herbrand-style winning condition of the `k`-round Student–Teacher game:** for every
sequence of `k` Teacher answers of the right length, some round's answer fails to be a
preimage of the candidate proposed by strategy `S` in that round. -/
def KPTWins (G : MultiOutputCircuit) (k : Nat) (S : List Word → Word) : Prop :=
  ∀ xs : List Word, xs.length = k → (∀ x ∈ xs, x.length = G.inLen) →
    ∃ i, i < k ∧ evalMulti G (xs.getD i []) ≠ S (xs.take i)

/-- The `k`-round Student–Teacher witnessing game for `G` is won by the strategy `S`
(alias of `KPTWins`). -/
abbrev WitnessingGame (G : MultiOutputCircuit) (k : Nat) (S : List Word → Word) : Prop :=
  KPTWins G k S

/-- Number of propositional variables used by one round of the game formula: the Teacher
answer, the Student gate values, and the gate values of the copy of `G`. -/
def blockWidth (G : MultiOutputCircuit) (St : Student) : Nat :=
  G.inLen + St.gates.length + G.gates.length

/-- Variable index read by input `idx` of the round-`i` copy of the Student circuit: bit
`idx % n` of answer `idx / n` when that answer precedes round `i`, otherwise the out-of-range
index `N` (constant `false`). -/
def stuInIdx (N : Nat) (G : MultiOutputCircuit) (St : Student) (i idx : Nat) : Nat :=
  if idx < i * G.inLen then (idx / G.inLen) * blockWidth G St + idx % G.inLen else N

/-- Variable index read by input `idx` of the round-`i` copy of `G`. -/
def genInIdx (N : Nat) (G : MultiOutputCircuit) (St : Student) (i idx : Nat) : Nat :=
  if idx < G.inLen then i * blockWidth G St + idx else N

/-- Variable index of gate `o` of the round-`i` copy of the Student circuit. -/
def stuIdx (G : MultiOutputCircuit) (St : Student) (i o : Nat) : Nat :=
  i * blockWidth G St + G.inLen + o

/-- Variable index of gate `o` of the round-`i` copy of `G`. -/
def genIdx (G : MultiOutputCircuit) (St : Student) (i o : Nat) : Nat :=
  i * blockWidth G St + G.inLen + St.gates.length + o

/-- Literal-or-constant term denoting a Student wire of the round-`i` copy. -/
def wireTerm (N : Nat) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    StudentWire → Bool → TseitinTerm N
  | .const b, sign => .const (b == sign)
  | .answer idx, sign => varTerm N (stuInIdx N G St i idx) sign
  | .gate o, sign => refTerm N (stuIdx G St i) St.gates.length o sign

/-- Value of a Student wire of the round-`i` copy as read off an assignment. -/
def wireRead {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    StudentWire → Bool
  | .const b => b
  | .answer idx => varVal a (stuInIdx N G St i idx)
  | .gate o => decide (o < St.gates.length) && varVal a (stuIdx G St i o)

/-- A `wireTerm` evaluates to the comparison of the wire value with its polarity. -/
theorem wireTerm_eval {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (i : Nat) (w : StudentWire) (sign : Bool) :
    (wireTerm N G St i w sign).eval a = (wireRead a G St i w == sign) := by
  cases w with
  | const b => rfl
  | answer idx => exact varTerm_eval a _ sign
  | gate o => exact refTerm_eval a _ _ o sign

/-- Clauses equating output `j + t` of the round-`i` copy of `G` (gate `os[t]`) with candidate
bit `j + t` of the Student's round-`i` move. -/
def outClauses (N : Nat) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    Nat → List Nat → CNF N
  | _, [] => []
  | j, o :: os =>
      termsToClauses [refTerm N (genIdx G St i) G.gates.length o false,
          wireTerm N G St i (St.move i j) true] ++
        (termsToClauses [refTerm N (genIdx G St i) G.gates.length o true,
            wireTerm N G St i (St.move i j) false] ++
          outClauses N G St i (j + 1) os)

/-- Output equality contributes at most two clauses per output position. -/
theorem outClauses_length_le (N : Nat) (G : MultiOutputCircuit) (St : Student) (i j : Nat)
    (os : List Nat) : (outClauses N G St i j os).length ≤ 2 * os.length := by
  induction os generalizing j with
  | nil => exact Nat.le_refl 0
  | cons o os ih =>
      have h1 := termsToClauses_length [refTerm N (genIdx G St i) G.gates.length o false,
        wireTerm N G St i (St.move i j) true]
      have h2 := termsToClauses_length [refTerm N (genIdx G St i) G.gates.length o true,
        wireTerm N G St i (St.move i j) false]
      have h3 := ih (j + 1)
      simp only [outClauses, List.length_append, List.length_cons]; omega

/-- The output clauses hold exactly when every output gate value equals its candidate bit. -/
theorem outClauses_eval_iff {N : Nat} (a : Assignment N) (G : MultiOutputCircuit)
    (St : Student) (i j : Nat) (os : List Nat) :
    (outClauses N G St i j os).eval a = true ↔
      ∀ (t : Nat) (ht : t < os.length),
        (decide (os[t] < G.gates.length) && varVal a (genIdx G St i os[t])) =
          wireRead a G St i (St.move i (j + t)) := by
  induction os generalizing j with
  | nil =>
      constructor
      · intro _ t ht; exact absurd ht (Nat.not_lt_zero _)
      · intro _; rfl
  | cons o os ih =>
      rw [outClauses, cnf_eval_append, cnf_eval_append, Bool.and_eq_true, Bool.and_eq_true,
        ih (j + 1)]
      simp only [termsToClauses_eval, List.any_cons, List.any_nil, refTerm_eval, wireTerm_eval,
        Bool.or_false]
      have hbool : ∀ p q : Bool, (((p == false) || (q == true)) = true ∧
          ((p == true) || (q == false)) = true) ↔ p = q := by
        intro p q; cases p <;> cases q <;> decide
      constructor
      · rintro ⟨h1, h2, hrest⟩ t ht
        cases t with
        | zero => exact (hbool _ _).mp ⟨h1, h2⟩
        | succ t =>
            have h := hrest t (Nat.lt_of_succ_lt_succ ht)
            have harith : j + 1 + t = j + (t + 1) := by omega
            rw [harith] at h
            exact h
      · intro h
        have h0 := (hbool _ _).mpr (h 0 (Nat.succ_pos _))
        refine ⟨h0.1, h0.2, fun t ht => ?_⟩
        have hs := h (t + 1) (Nat.succ_lt_succ ht)
        have harith : j + 1 + t = j + (t + 1) := by omega
        rw [harith]
        exact hs

/-- Clauses of round `i`: the Student circuit copy, the copy of `G`, and output equality. -/
def roundCNF (N : Nat) (G : MultiOutputCircuit) (St : Student) (i : Nat) : CNF N :=
  gatesCNF N (stuInIdx N G St i) (stuIdx G St i) 0 St.gates ++
    (gatesCNF N (genInIdx N G St i) (genIdx G St i) 0 G.gates ++
      outClauses N G St i 0 G.outputs)

/-- **The `k`-round game formula:** over `N` variables, the conjunction over all rounds `i < k`
of "the Teacher's answer `xᵢ` is a preimage of the Student's round-`i` candidate". -/
def gameCNF (N : Nat) (G : MultiOutputCircuit) (St : Student) : Nat → CNF N
  | 0 => []
  | k + 1 => gameCNF N G St k ++ roundCNF N G St k

/-- Each round contributes at most `3 * (s + g) + 2 * m` clauses. -/
theorem roundCNF_length_le (N : Nat) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    (roundCNF N G St i).length ≤
      3 * (St.gates.length + G.gates.length) + 2 * G.outputs.length := by
  have h1 := gatesCNF_length_le N (stuInIdx N G St i) (stuIdx G St i) 0 St.gates
  have h2 := gatesCNF_length_le N (genInIdx N G St i) (genIdx G St i) 0 G.gates
  have h3 := outClauses_length_le N G St i 0 G.outputs
  simp only [roundCNF, List.length_append]; omega

/-- **Polynomial size of the game formula:** `gameCNF` has at most
`k * (3 * (s + g) + 2 * m)` clauses. -/
theorem gameCNF_length_le (N : Nat) (G : MultiOutputCircuit) (St : Student) (k : Nat) :
    (gameCNF N G St k).length ≤
      k * (3 * (St.gates.length + G.gates.length) + 2 * G.outputs.length) := by
  induction k with
  | zero => simp [gameCNF]
  | succ k ih =>
      have h := roundCNF_length_le N G St k
      rw [gameCNF, List.length_append, Nat.succ_mul]
      omega

/-- Semantic content of the round-`i` clauses under an assignment `a`. -/
def RoundSem {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    Prop :=
  (∀ (o : Nat) (ho : o < St.gates.length),
    varVal a (stuIdx G St i o) =
      gateSem (fun t => varVal a (stuInIdx N G St i t))
        (fun t => decide (t < o) && varVal a (stuIdx G St i t)) St.gates[o]) ∧
  (∀ (o : Nat) (ho : o < G.gates.length),
    varVal a (genIdx G St i o) =
      gateSem (fun t => varVal a (genInIdx N G St i t))
        (fun t => decide (t < o) && varVal a (genIdx G St i t)) G.gates[o]) ∧
  (∀ (t : Nat) (ht : t < G.outputs.length),
    (decide (G.outputs[t] < G.gates.length) && varVal a (genIdx G St i G.outputs[t])) =
      wireRead a G St i (St.move i t))

/-- The round-`i` clauses hold under `a` exactly when `RoundSem a G St i` holds. -/
theorem roundCNF_eval_iff {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (i : Nat) : (roundCNF N G St i).eval a = true ↔ RoundSem a G St i := by
  rw [roundCNF, cnf_eval_append, cnf_eval_append, Bool.and_eq_true, Bool.and_eq_true,
    gatesCNF_eval_iff, gatesCNF_eval_iff, outClauses_eval_iff]
  simp only [Nat.zero_add]
  rfl

/-- The game formula holds under `a` exactly when every round `i < k` holds semantically. -/
theorem gameCNF_eval_iff {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (k : Nat) : (gameCNF N G St k).eval a = true ↔ ∀ i, i < k → RoundSem a G St i := by
  induction k with
  | zero =>
      constructor
      · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro _; rfl
  | succ k ih =>
      rw [gameCNF, cnf_eval_append, Bool.and_eq_true, ih, roundCNF_eval_iff]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h]; exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- A guarded gate variable agreeing with `evalPureAt` in range agrees with it everywhere. -/
theorem guarded_eq_evalPureAt {gs : List OracleCircuit.Gate} {x : Word} {V : Nat → Bool}
    (h : ∀ o, o < gs.length → V o = evalPureAt gs x o) (o : Nat) :
    (decide (o < gs.length) && V o) = evalPureAt gs x o := by
  by_cases ho : o < gs.length
  · simp only [ho, decide_true, Bool.true_and, h o ho]
  · simp only [ho, decide_false, Bool.false_and]
    exact (evalPureAt_of_le (Nat.le_of_not_lt ho)).symm

/-- A generator output equals a Student candidate iff they agree at every output position. -/
theorem evalMulti_eq_candidate_iff (G : MultiOutputCircuit) (St : Student) (i : Nat)
    (x xw : Word) :
    evalMulti G x = St.candidate G.outputs.length i xw ↔
      ∀ (t : Nat) (ht : t < G.outputs.length),
        evalPureAt G.gates x G.outputs[t] = St.wireVal xw (St.move i t) := by
  constructor
  · intro h t ht
    have h1 := congrArg (fun l : Word => l[t]?) h
    simp only [evalMulti, Student.candidate, List.getElem?_map, List.getElem?_eq_getElem ht,
      List.getElem?_range ht, Option.map_some, Option.some.injEq] at h1
    exact h1
  · intro h
    refine List.ext_getElem (by simp [evalMulti]) fun t h1 _ => ?_
    have ht : t < G.outputs.length := by simpa [evalMulti] using h1
    simp only [evalMulti, Student.candidate, List.getElem_map, List.getElem_range]
    exact h t ht

/-- **Semantic reading of one round:** when the input variables of the two circuit copies read
the transcript word `xw` and the answer `x`, the round-`i` constraints say exactly that all gate
variables carry the circuit values and that `G(x)` equals the Student's round-`i` candidate. -/
theorem roundSem_iff {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (i : Nat) (x xw : Word)
    (hS : ∀ idx, varVal a (stuInIdx N G St i idx) = lookup xw idx)
    (hG : ∀ idx, varVal a (genInIdx N G St i idx) = lookup x idx) :
    RoundSem a G St i ↔
      (∀ o, o < St.gates.length → varVal a (stuIdx G St i o) = evalPureAt St.gates xw o) ∧
      (∀ o, o < G.gates.length → varVal a (genIdx G St i o) = evalPureAt G.gates x o) ∧
      evalMulti G x = St.candidate G.outputs.length i xw := by
  have hwire : (∀ o, o < St.gates.length →
      varVal a (stuIdx G St i o) = evalPureAt St.gates xw o) →
      ∀ w, wireRead a G St i w = St.wireVal xw w := by
    intro hA w
    cases w with
    | const b => rfl
    | answer idx => exact hS idx
    | gate o => exact guarded_eq_evalPureAt (V := fun o => varVal a (stuIdx G St i o)) hA o
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hA := (gates_consistent_iff St.gates xw _ (fun o => varVal a (stuIdx G St i o)) hS).mp h1
    have hB := (gates_consistent_iff G.gates x _ (fun o => varVal a (genIdx G St i o)) hG).mp h2
    refine ⟨hA, hB, (evalMulti_eq_candidate_iff G St i x xw).mpr fun t ht => ?_⟩
    rw [← hwire hA, ← h3 t ht]
    exact (guarded_eq_evalPureAt (V := fun o => varVal a (genIdx G St i o)) hB _).symm
  · rintro ⟨hA, hB, hC⟩
    refine ⟨(gates_consistent_iff St.gates xw _ (fun o => varVal a (stuIdx G St i o)) hS).mpr hA,
      (gates_consistent_iff G.gates x _ (fun o => varVal a (genIdx G St i o)) hG).mpr hB,
      fun t ht => ?_⟩
    rw [hwire hA, ← (evalMulti_eq_candidate_iff G St i x xw).mp hC t ht]
    exact guarded_eq_evalPureAt (V := fun o => varVal a (genIdx G St i o)) hB _

/-- The out-of-range index `N` always reads `false`. -/
@[simp] theorem varVal_self {N : Nat} (a : Assignment N) : varVal a N = false := by
  simp only [varVal, Nat.lt_irrefl, ↓reduceDIte]

/-- Quotient of a block-layout index `i * W + r` with `r < W`. -/
theorem block_div {W i r : Nat} (hr : r < W) : (i * W + r) / W = i := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hr),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Remainder of a block-layout index `i * W + r` with `r < W`. -/
theorem block_mod {W i r : Nat} (hr : r < W) : (i * W + r) % W = r := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- A block-layout index `i * W + r` with `i < k` and `r < W` lies below `k * W`. -/
theorem block_lt {W i r k : Nat} (hi : i < k) (hr : r < W) : i * W + r < k * W :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W hi)

/-- Taking a prefix does not change the entries below the cut. -/
theorem getD_take_of_lt (xs : List Word) {q i : Nat} (hq : q < i) :
    (xs.take i).getD q [] = xs.getD q [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hq, ↓reduceIte]

/-- The Teacher answer of round `i` encoded by an assignment. -/
def answerOf {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    Word :=
  (List.range G.inLen).map (fun j => varVal a (i * blockWidth G St + j))

/-- The list of the first `k` Teacher answers encoded by an assignment. -/
def answersOf {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student) (k : Nat) :
    List Word :=
  (List.range k).map (answerOf a G St)

/-- Every decoded Teacher answer has exactly `G.inLen` bits. -/
@[simp] theorem answerOf_length {N : Nat} (a : Assignment N) (G : MultiOutputCircuit)
    (St : Student) (i : Nat) : (answerOf a G St i).length = G.inLen := by
  simp only [answerOf, List.length_map, List.length_range]

/-- Bit `r` of the decoded answer of round `i` is the variable `i * W + r` (for `r < n`). -/
theorem lookup_answerOf {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (i r : Nat) :
    lookup (answerOf a G St i) r =
      (decide (r < G.inLen) && varVal a (i * blockWidth G St + r)) := by
  by_cases h : r < G.inLen
  · rw [lookup_eq_getElem (by rw [answerOf_length]; exact h)]
    simp only [answerOf, List.getElem_map, List.getElem_range, h, decide_true, Bool.true_and]
  · rw [lookup_of_le (by rw [answerOf_length]; omega)]
    simp only [h, decide_false, Bool.false_and]

/-- The decoded answer list has length `k`. -/
@[simp] theorem answersOf_length {N : Nat} (a : Assignment N) (G : MultiOutputCircuit)
    (St : Student) (k : Nat) : (answersOf a G St k).length = k := by
  simp only [answersOf, List.length_map, List.length_range]

/-- Entry `i < k` of the decoded answer list is the decoded answer of round `i`. -/
theorem answersOf_getD {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    {k i : Nat} (hi : i < k) : (answersOf a G St k).getD i [] = answerOf a G St i := by
  simp only [answersOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- The generator-copy inputs of round `i` read the decoded answer of round `i`. -/
theorem genIn_answerOf {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    (i idx : Nat) :
    varVal a (genInIdx N G St i idx) = lookup (answerOf a G St i) idx := by
  rw [lookup_answerOf]
  by_cases h : idx < G.inLen
  · simp only [genInIdx, h, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [genInIdx, h, ↓reduceIte, varVal_self, decide_false, Bool.false_and]

/-- The Student-copy inputs of round `i ≤ k` read the transcript word of the first `i` decoded
answers. -/
theorem stuIn_answersOf {N : Nat} (a : Assignment N) (G : MultiOutputCircuit) (St : Student)
    {k i : Nat} (hi : i ≤ k) (idx : Nat) :
    varVal a (stuInIdx N G St i idx) =
      lookup (transcriptWord G.inLen ((answersOf a G St k).take i)) idx := by
  have hlen : ((answersOf a G St k).take i).length = i := by
    rw [List.length_take, answersOf_length]; exact Nat.min_eq_left hi
  rw [lookup_transcriptWord, hlen]
  by_cases h : idx < i * G.inLen
  · have hn : 0 < G.inLen := by
      rcases Nat.eq_zero_or_pos G.inLen with h0 | h0
      · rw [h0, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
      · exact h0
    have hq : idx / G.inLen < i := (Nat.div_lt_iff_lt_mul hn).mpr h
    have hr : idx % G.inLen < G.inLen := Nat.mod_lt _ hn
    rw [getD_take_of_lt _ hq, answersOf_getD a G St (Nat.lt_of_lt_of_le hq hi), lookup_answerOf]
    simp only [stuInIdx, h, ↓reduceIte, hr, decide_true, Bool.true_and]
  · simp only [stuInIdx, h, ↓reduceIte, varVal_self, decide_false, Bool.false_and]

/-- **Soundness of the game formula:** from any satisfying assignment one reads off Teacher
answers that refute the Student's candidate in every round. -/
theorem gameCNF_sat_refutes {N : Nat} {a : Assignment N} (G : MultiOutputCircuit)
    (St : Student) (k : Nat) (h : (gameCNF N G St k).eval a = true) :
    ∀ i, i < k →
      evalMulti G ((answersOf a G St k).getD i []) =
        St.strategy G.inLen G.outputs.length ((answersOf a G St k).take i) := by
  intro i hi
  have hround := (gameCNF_eval_iff a G St k).mp h i hi
  have hlen : ((answersOf a G St k).take i).length = i := by
    rw [List.length_take, answersOf_length]; exact Nat.min_eq_left (Nat.le_of_lt hi)
  have hsem := (roundSem_iff a G St i (answerOf a G St i)
    (transcriptWord G.inLen ((answersOf a G St k).take i))
    (stuIn_answersOf a G St (Nat.le_of_lt hi)) (genIn_answerOf a G St i)).mp hround
  rw [answersOf_getD a G St hi, Student.strategy, hlen]
  exact hsem.2.2

/-- The canonical assignment induced by a Teacher answer sequence `xs`: answer bits, Student
gate values on the transcript prefix, and generator gate values on the round's answer. -/
def gameAssign (N : Nat) (G : MultiOutputCircuit) (St : Student) (xs : List Word) :
    Assignment N := fun v =>
  if v.val % blockWidth G St < G.inLen then
    lookup (xs.getD (v.val / blockWidth G St) []) (v.val % blockWidth G St)
  else if v.val % blockWidth G St < G.inLen + St.gates.length then
    evalPureAt St.gates (transcriptWord G.inLen (xs.take (v.val / blockWidth G St)))
      (v.val % blockWidth G St - G.inLen)
  else
    evalPureAt G.gates (xs.getD (v.val / blockWidth G St) [])
      (v.val % blockWidth G St - G.inLen - St.gates.length)

/-- Reading an answer-bit variable of the canonical assignment. -/
theorem varVal_gameAssign_ans {N k : Nat} (G : MultiOutputCircuit) (St : Student)
    (xs : List Word) (hN : N = k * blockWidth G St) {i r : Nat} (hi : i < k)
    (hr : r < G.inLen) :
    varVal (gameAssign N G St xs) (i * blockWidth G St + r) = lookup (xs.getD i []) r := by
  have hrW : r < blockWidth G St := by unfold blockWidth; omega
  have hlt : i * blockWidth G St + r < N := by rw [hN]; exact block_lt hi hrW
  simp only [varVal, hlt, ↓reduceDIte, gameAssign, block_div hrW, block_mod hrW, hr, ↓reduceIte]

/-- Reading a Student gate variable of the canonical assignment. -/
theorem varVal_gameAssign_stu {N k : Nat} (G : MultiOutputCircuit) (St : Student)
    (xs : List Word) (hN : N = k * blockWidth G St) {i o : Nat} (hi : i < k)
    (ho : o < St.gates.length) :
    varVal (gameAssign N G St xs) (stuIdx G St i o) =
      evalPureAt St.gates (transcriptWord G.inLen (xs.take i)) o := by
  have hrW : G.inLen + o < blockWidth G St := by unfold blockWidth; omega
  have hlt : i * blockWidth G St + (G.inLen + o) < N := by rw [hN]; exact block_lt hi hrW
  have h1 : ¬ G.inLen + o < G.inLen := by omega
  have h2 : G.inLen + o < G.inLen + St.gates.length := by omega
  have h3 : G.inLen + o - G.inLen = o := by omega
  rw [stuIdx, Nat.add_assoc]
  simp only [varVal, hlt, ↓reduceDIte, gameAssign, block_div hrW, block_mod hrW, h1, h2,
    ↓reduceIte, h3]

/-- Reading a generator gate variable of the canonical assignment. -/
theorem varVal_gameAssign_gen {N k : Nat} (G : MultiOutputCircuit) (St : Student)
    (xs : List Word) (hN : N = k * blockWidth G St) {i o : Nat} (hi : i < k)
    (ho : o < G.gates.length) :
    varVal (gameAssign N G St xs) (genIdx G St i o) = evalPureAt G.gates (xs.getD i []) o := by
  have hrW : G.inLen + St.gates.length + o < blockWidth G St := by unfold blockWidth; omega
  have hlt : i * blockWidth G St + (G.inLen + St.gates.length + o) < N := by
    rw [hN]; exact block_lt hi hrW
  have h1 : ¬ G.inLen + St.gates.length + o < G.inLen := by omega
  have h2 : ¬ G.inLen + St.gates.length + o < G.inLen + St.gates.length := by omega
  have h3 : G.inLen + St.gates.length + o - G.inLen - St.gates.length = o := by omega
  have hidx : genIdx G St i o = i * blockWidth G St + (G.inLen + St.gates.length + o) := by
    unfold genIdx; omega
  rw [hidx]
  simp only [varVal, hlt, ↓reduceDIte, gameAssign, block_div hrW, block_mod hrW, h1, h2,
    ↓reduceIte, h3]

/-- **Completeness of the game formula:** if the Teacher answers `xs` refute the Student's
candidate in every round, the canonical assignment satisfies `gameCNF`. -/
theorem gameCNF_sat_of_refutes {N k : Nat} (G : MultiOutputCircuit) (St : Student)
    (hN : N = k * blockWidth G St) (xs : List Word) (hlen : xs.length = k)
    (hxs : ∀ x ∈ xs, x.length = G.inLen)
    (href : ∀ i, i < k →
      evalMulti G (xs.getD i []) = St.strategy G.inLen G.outputs.length (xs.take i)) :
    (gameCNF N G St k).eval (gameAssign N G St xs) = true := by
  refine (gameCNF_eval_iff _ G St k).mpr fun i hi => ?_
  have htake : (xs.take i).length = i := by
    rw [List.length_take, hlen]; exact Nat.min_eq_left (Nat.le_of_lt hi)
  have hxi : (xs.getD i []).length = G.inLen := by
    have hmem : xs.getD i [] ∈ xs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
      exact List.getElem_mem _
    exact hxs _ hmem
  have hG : ∀ idx, varVal (gameAssign N G St xs) (genInIdx N G St i idx) =
      lookup (xs.getD i []) idx := by
    intro idx
    by_cases h : idx < G.inLen
    · simp only [genInIdx, h, ↓reduceIte]
      exact varVal_gameAssign_ans G St xs hN hi h
    · simp only [genInIdx, h, ↓reduceIte, varVal_self]
      exact (lookup_of_le (by rw [hxi]; omega)).symm
  have hS : ∀ idx, varVal (gameAssign N G St xs) (stuInIdx N G St i idx) =
      lookup (transcriptWord G.inLen (xs.take i)) idx := by
    intro idx
    rw [lookup_transcriptWord, htake]
    by_cases h : idx < i * G.inLen
    · have hn : 0 < G.inLen := by
        rcases Nat.eq_zero_or_pos G.inLen with h0 | h0
        · rw [h0, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
        · exact h0
      have hq : idx / G.inLen < i := (Nat.div_lt_iff_lt_mul hn).mpr h
      have hr : idx % G.inLen < G.inLen := Nat.mod_lt _ hn
      rw [getD_take_of_lt _ hq]
      simp only [stuInIdx, h, ↓reduceIte, decide_true, Bool.true_and]
      exact varVal_gameAssign_ans G St xs hN (Nat.lt_trans hq hi) hr
    · simp only [stuInIdx, h, ↓reduceIte, varVal_self, decide_false, Bool.false_and]
  refine (roundSem_iff _ G St i (xs.getD i []) (transcriptWord G.inLen (xs.take i)) hS hG).mpr
    ⟨fun o ho => varVal_gameAssign_stu G St xs hN hi ho,
      fun o ho => varVal_gameAssign_gen G St xs hN hi ho, ?_⟩
  have h := href i hi
  rw [Student.strategy, htake] at h
  exact h

/-- Choice-free bounded search: a decidable predicate failing somewhere below `k` fails at an
explicit index below `k`. -/
theorem exists_lt_not_of_not_forall_lt {P : Nat → Prop} [DecidablePred P] :
    ∀ k : Nat, ¬ (∀ i, i < k → P i) → ∃ i, i < k ∧ ¬ P i
  | 0, h => absurd (fun i hi => absurd hi (Nat.not_lt_zero i)) h
  | k + 1, h => by
      by_cases hk : P k
      · have hnot : ¬ ∀ i, i < k → P i := fun hall => h fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact hall i h1
          · rw [h1]; exact hk
        obtain ⟨i, hi, hni⟩ := exists_lt_not_of_not_forall_lt k hnot
        exact ⟨i, Nat.lt_succ_of_lt hi, hni⟩
      · exact ⟨k, Nat.lt_succ_self k, hk⟩

/-- **Exact correctness of the game formula (`gameCNF_unsat_iff_kptWins`):** over the block
layout `N = k * blockWidth G St`, the formula "the Teacher refutes every candidate" is
unsatisfiable iff the circuit Student wins the `k`-round game against every answer sequence. -/
theorem gameCNF_unsat_iff_kptWins {N k : Nat} (G : MultiOutputCircuit) (St : Student)
    (hN : N = k * blockWidth G St) :
    (gameCNF N G St k).Unsatisfiable ↔
      KPTWins G k (St.strategy G.inLen G.outputs.length) := by
  constructor
  · intro hunsat xs hlen hxs
    have hnot : ¬ ∀ i, i < k →
        evalMulti G (xs.getD i []) = St.strategy G.inLen G.outputs.length (xs.take i) := by
      intro href
      have hsat := gameCNF_sat_of_refutes G St hN xs hlen hxs href
      rw [hunsat (gameAssign N G St xs)] at hsat
      exact Bool.false_ne_true hsat
    exact exists_lt_not_of_not_forall_lt k hnot
  · intro hwin a
    cases hev : (gameCNF N G St k).eval a with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨i, hi, hne⟩ := hwin (answersOf a G St k) (answersOf_length a G St k)
          (fun x hx => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
            exact answerOf_length a G St j)
        exact hne (gameCNF_sat_refutes G St k hev i hi)

/-! ## Section 3: The `τ`-Formulas `tauCNF` and `tauFormula`

`τ(g)_b` is the one-round game formula for the Student who proposes the constant candidate `b`:
its clauses are the Tseitin clauses of `g` together with unit clauses fixing each output bit to
the corresponding bit of `b`. -/

/-- The gate-free Student who proposes the constant candidate `b` in every round. -/
def constStudent (b : Word) : Student where
  gates := []
  move := fun _ j => .const (lookup b j)

/-- The constant Student always proposes the first `m` bits of `b`. -/
theorem constStudent_strategy (b : Word) (n m : Nat) (pre : List Word) :
    (constStudent b).strategy n m pre = (List.range m).map (lookup b) := rfl

/-- On candidates of the right length the constant Student proposes exactly `b`. -/
theorem constStudent_strategy_of_length {b : Word} {m : Nat} (hb : b.length = m) (n : Nat)
    (pre : List Word) : (constStudent b).strategy n m pre = b := by
  rw [constStudent_strategy, ← hb]
  exact OracleCircuit.lookup_range b

/-- **The refutation form of `τ(g)_b`:** the CNF over the `n` seed variables and one variable
per gate of `G` asserting `G(x) = b`. -/
def tauCNF (G : MultiOutputCircuit) (b : Word) : CNF (G.inLen + G.gates.length) :=
  gameCNF (G.inLen + G.gates.length) G (constStudent b) 1

/-- The variable count of `tauCNF` is the one-round block layout of the constant Student. -/
theorem tau_layout (G : MultiOutputCircuit) (b : Word) :
    G.inLen + G.gates.length = 1 * blockWidth G (constStudent b) := by
  simp [blockWidth, constStudent]

/-- **Polynomial size of `τ(g)_b`:** at most `3 * g + 2 * m` clauses. -/
theorem tauCNF_length_le (G : MultiOutputCircuit) (b : Word) :
    (tauCNF G b).length ≤ 3 * G.gates.length + 2 * G.outputs.length := by
  have h := gameCNF_length_le (G.inLen + G.gates.length) G (constStudent b) 1
  simpa [tauCNF, constStudent] using h

/-- The constant Student wins the one-round game iff its candidate is a non-image. -/
theorem kptWins_one_const_iff (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    KPTWins G 1 ((constStudent b).strategy G.inLen G.outputs.length) ↔ IsAvoidSolution G b := by
  constructor
  · intro h
    refine ⟨hb, fun x hx hev => ?_⟩
    obtain ⟨i, hi, hne⟩ := h [x] rfl (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx)
    have hi0 : i = 0 := by omega
    subst hi0
    apply hne
    rw [constStudent_strategy_of_length hb]
    exact hev
  · rintro ⟨_, h⟩ xs hlen hxs
    refine ⟨0, Nat.one_pos, ?_⟩
    rw [constStudent_strategy_of_length hb]
    match xs, hlen, hxs with
    | [x], _, hxs => exact h x (hxs x (List.mem_singleton.mpr rfl))

/-- **`tauCNF` is unsatisfiable iff `b` avoids the range of `G`.** -/
theorem tauCNF_unsat_iff_avoid (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    (tauCNF G b).Unsatisfiable ↔ IsAvoidSolution G b :=
  (gameCNF_unsat_iff_kptWins G (constStudent b) (tau_layout G b)).trans
    (kptWins_one_const_iff G hb)

/-- A propositional formula is a tautology if it evaluates to `true` under every assignment. -/
def FregeTautology {N : Nat} (φ : FregeFormula N) : Prop :=
  ∀ a : Assignment N, φ.eval a = true

/-- **The tautology form of `τ(g)_b`:** the negated conjunction of the clauses of `tauCNF`,
asserting `∀ x, G(x) ≠ b`. -/
def tauFormula (G : MultiOutputCircuit) (b : Word) : FregeFormula (G.inLen + G.gates.length) :=
  (fregeConj ((tauCNF G b).map clauseToFrege)).neg

/-- `tauFormula` evaluates to the negation of `tauCNF`. -/
theorem tauFormula_eval (G : MultiOutputCircuit) (b : Word)
    (a : Assignment (G.inLen + G.gates.length)) :
    (tauFormula G b).eval a = !(tauCNF G b).eval a := by
  simp only [tauFormula, FregeFormula.neg, FregeFormula.eval, fregeConj_eval, List.all_map,
    Bool.or_false, CNF.eval]
  congr 2
  funext c
  exact clauseToFrege_eval c a

/-- `tauFormula` is a tautology iff `tauCNF` is unsatisfiable. -/
theorem tauFormula_tautology_iff_unsat (G : MultiOutputCircuit) (b : Word) :
    FregeTautology (tauFormula G b) ↔ (tauCNF G b).Unsatisfiable := by
  constructor
  · intro h a
    have ha := h a
    rw [tauFormula_eval] at ha
    cases hc : (tauCNF G b).eval a with
    | false => rfl
    | true => rw [hc] at ha; exact absurd ha (by decide)
  · intro h a
    rw [tauFormula_eval, h a]
    rfl

/-- **`tauFormula_tautology_iff_avoid`:** `τ(g)_b` is a tautology iff `b` is a range-avoidance
solution for `G`. -/
theorem tauFormula_tautology_iff_avoid (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    FregeTautology (tauFormula G b) ↔ IsAvoidSolution G b :=
  (tauFormula_tautology_iff_unsat G b).trans (tauCNF_unsat_iff_avoid G hb)

/-- **`tauFormula_tautology_iff_not_in_range`:** for a string `b` of output length, `τ(g)_b`
is a propositional tautology iff no seed `x ∈ {0,1}^n` satisfies `G(x) = b`. -/
theorem tauFormula_tautology_iff_not_in_range (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    FregeTautology (tauFormula G b) ↔ ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b := by
  rw [tauFormula_tautology_iff_avoid G hb]
  exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

/-- **`exists_non_image_tau_tautology`:** every stretching circuit map has a non-image `b`, and
for it `τ(g)_b` is a tautology (by finite counting, without choice). -/
theorem exists_non_image_tau_tautology (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) :
    ∃ b : Word, b.length = G.outputs.length ∧
      (∀ x : Word, x.length = G.inLen → evalMulti G x ≠ b) ∧
      FregeTautology (tauFormula G b) := by
  obtain ⟨b, hb⟩ := avoid_always_has_solution G hStretch
  exact ⟨b, hb.1, hb.2, (tauFormula_tautology_iff_avoid G hb.1).mpr hb⟩

/-- **Extended Frege refutes `tauCNF` exactly for non-images:** by soundness and completeness of
`EF`, the CNF `G(x) = b` has an `EF` refutation iff `b` avoids the range of `G`. -/
theorem tau_efProof_iff_non_image (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    Nonempty (EFProof (tauCNF G b)) ↔ IsAvoidSolution G b :=
  ⟨fun ⟨π⟩ => (tauCNF_unsat_iff_avoid G hb).mp (ef_sound π),
    fun h => ⟨ef_complete ((tauCNF_unsat_iff_avoid G hb).mpr h)⟩⟩

/-- Any `EF` refutation of `tauCNF` converts into an `EF` derivation of `tauFormula`. -/
def tauFormula_efDeriv {G : MultiOutputCircuit} {b : Word} (π : EFProof (tauCNF G b)) :
    EFDeriv [] (tauFormula G b) :=
  ef_conj_deduction π

/-- **Extended Frege proves `tauFormula` exactly for non-images.** -/
theorem tauFormula_efDeriv_iff_non_image (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    Nonempty (EFDeriv [] (tauFormula G b)) ↔ IsAvoidSolution G b := by
  constructor
  · rintro ⟨π⟩
    exact (tauFormula_tautology_iff_avoid G hb).mp fun a =>
      efDeriv_sound π a (fun _ h => nomatch h)
  · intro h
    exact ⟨tauFormula_efDeriv (ef_complete ((tauCNF_unsat_iff_avoid G hb).mpr h))⟩

/-! ### Width: all game formulas and `τ`-formulas are 3-CNFs -/

/-- A clause emitted by `termsToClauses` has at most as many literals as there were terms. -/
theorem termsToClauses_width {N : Nat} (ts : List (TseitinTerm N)) :
    ∀ c ∈ termsToClauses ts, c.length ≤ ts.length := by
  intro c hc
  unfold termsToClauses at hc
  split at hc
  · exact absurd hc List.not_mem_nil
  · rw [List.mem_singleton.mp hc]
    exact List.length_filterMap_le _ _

/-- Every Tseitin clause of a single gate has at most three literals. -/
theorem gateClauses_width (N : Nat) (inIdx gateIdx : Nat → Nat) (j : Nat)
    (g : OracleCircuit.Gate) : ∀ c ∈ gateClauses N inIdx gateIdx j g, c.length ≤ 3 := by
  intro c hc
  have hw : ∀ ts : List (TseitinTerm N), ts.length ≤ 3 → c ∈ termsToClauses ts → c.length ≤ 3 :=
    fun ts hts h => Nat.le_trans (termsToClauses_width ts c h) hts
  have h1 : ∀ t : TseitinTerm N, [t].length ≤ 3 := fun _ => by
    simp only [List.length_cons, List.length_nil]; omega
  have h2 : ∀ t u : TseitinTerm N, [t, u].length ≤ 3 := fun _ _ => by
    simp only [List.length_cons, List.length_nil]; omega
  have h3 : ∀ t u v : TseitinTerm N, [t, u, v].length ≤ 3 := fun _ _ _ => by
    simp only [List.length_cons, List.length_nil]; omega
  cases g with
  | falsum => exact hw _ (h1 _) hc
  | verum => exact hw _ (h1 _) hc
  | input i => rcases List.mem_append.mp hc with h | h <;> exact hw _ (h2 _ _) h
  | neg i => rcases List.mem_append.mp hc with h | h <;> exact hw _ (h2 _ _) h
  | conj i l =>
      rcases List.mem_append.mp hc with h | h
      · exact hw _ (h2 _ _) h
      · rcases List.mem_append.mp h with h | h
        · exact hw _ (h2 _ _) h
        · exact hw _ (h3 _ _ _) h
  | oracle is => exact hw _ (h1 _) hc

/-- Every Tseitin clause of a gate list has at most three literals. -/
theorem gatesCNF_width (N : Nat) (inIdx gateIdx : Nat → Nat) :
    ∀ (gs : List OracleCircuit.Gate) (j : Nat), ∀ c ∈ gatesCNF N inIdx gateIdx j gs, c.length ≤ 3
  | [], _, _, hc => absurd hc List.not_mem_nil
  | g :: gs, j, c, hc => by
      rcases List.mem_append.mp hc with h | h
      · exact gateClauses_width N inIdx gateIdx j g c h
      · exact gatesCNF_width N inIdx gateIdx gs (j + 1) c h

/-- Every output-equality clause has at most three (in fact two) literals. -/
theorem outClauses_width (N : Nat) (G : MultiOutputCircuit) (St : Student) (i : Nat) :
    ∀ (os : List Nat) (j : Nat), ∀ c ∈ outClauses N G St i j os, c.length ≤ 3
  | [], _, _, hc => absurd hc List.not_mem_nil
  | o :: os, j, c, hc => by
      have h2 : ∀ t u : TseitinTerm N, [t, u].length ≤ 3 := fun _ _ => by
        simp only [List.length_cons, List.length_nil]; omega
      rcases List.mem_append.mp hc with h | h
      · exact Nat.le_trans (termsToClauses_width _ c h) (h2 _ _)
      · rcases List.mem_append.mp h with h | h
        · exact Nat.le_trans (termsToClauses_width _ c h) (h2 _ _)
        · exact outClauses_width N G St i os (j + 1) c h

/-- **The game formula is a 3-CNF.** -/
theorem gameCNF_width_le (N : Nat) (G : MultiOutputCircuit) (St : Student) :
    ∀ (k : Nat), ∀ c ∈ gameCNF N G St k, c.length ≤ 3
  | 0, _, hc => absurd hc List.not_mem_nil
  | k + 1, c, hc => by
      rcases List.mem_append.mp hc with h | h
      · exact gameCNF_width_le N G St k c h
      · rcases List.mem_append.mp h with h | h
        · exact gatesCNF_width N _ _ St.gates 0 c h
        · rcases List.mem_append.mp h with h | h
          · exact gatesCNF_width N _ _ G.gates 0 c h
          · exact outClauses_width N G St k G.outputs 0 c h

/-- **`τ(g)_b` is a 3-CNF.** -/
theorem tauCNF_width_le (G : MultiOutputCircuit) (b : Word) :
    ∀ c ∈ tauCNF G b, c.length ≤ 3 :=
  gameCNF_width_le _ G (constStudent b) 1

/-! ## Section 4: Generator Families, Hardness, and Iterated Hardness -/

/-- **Proof complexity generator:** a family of stretching Boolean circuit maps
`circ n : {0,1}^{inLen} → {0,1}^{outLen}` with `inLen < outLen`. -/
structure PCGen where
  circ : Nat → MultiOutputCircuit
  stretch : ∀ n, IsStretchingGenerator (circ n)

/-- Size parameter of the `n`-th `τ`-formula: seed length plus gate count plus output length. -/
def PCGen.tauSize (g : PCGen) (n : Nat) : Nat :=
  (g.circ n).inLen + (g.circ n).gates.length + (g.circ n).outputs.length

/-- The generator is computed by circuits of size polynomial in the output length. -/
def PCGen.PolySize (g : PCGen) : Prop :=
  ∃ c d : Nat, ∀ n, (g.circ n).gates.length ≤ c * ((g.circ n).outputs.length + 1) ^ d

/-- Every member of a generator family has a non-image. -/
theorem PCGen.exists_non_image (g : PCGen) (n : Nat) :
    ∃ b : Word, IsAvoidSolution (g.circ n) b :=
  avoid_always_has_solution (g.circ n) (g.stretch n)

/-- The number of clauses of `τ(g_n)_b` is at most three times the size parameter. -/
theorem PCGen.tauCNF_length_le (g : PCGen) (n : Nat) (b : Word) :
    (tauCNF (g.circ n) b).length ≤ 3 * g.tauSize n := by
  have h := ProofComplexityGenerators.tauCNF_length_le (g.circ n) b
  unfold PCGen.tauSize
  omega

/-- **Hardness of a generator for a proof system (`HardFor`):** for every polynomial bound,
from some index on every `τ(g_n)_b` with `b` outside the range of `g_n` has only
`P`-refutations larger than the bound. -/
def HardFor (P : CNFProofSystem) (g : PCGen) : Prop :=
  ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word, IsAvoidSolution (g.circ n) b →
    ∀ π : P.Proof (tauCNF (g.circ n) b), c * (g.tauSize n + 1) ^ d < P.size π

/-- **Iterated hardness (`IterHardFor`):** for every constant number of rounds `k` and every
polynomial bound, from some index on every game formula of a polynomial-size winning circuit
Student has only `P`-refutations larger than the bound. For `k = 1` and constant Students this
is `HardFor`. -/
def IterHardFor (P : CNFProofSystem) (g : PCGen) : Prop :=
  ∀ k c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ (St : Student) (N : Nat),
    N = k * blockWidth (g.circ n) St → St.gates.length ≤ c * (g.tauSize n + 1) ^ d →
    KPTWins (g.circ n) k (St.strategy (g.circ n).inLen (g.circ n).outputs.length) →
    ∀ π : P.Proof (gameCNF N (g.circ n) St k), c * (g.tauSize n + 1) ^ d < P.size π

/-- **Iterated hardness implies hardness:** `τ(g)_b` is the one-round game formula of the
constant Student. -/
theorem iterHardFor_implies_hardFor {P : CNFProofSystem} {g : PCGen} (h : IterHardFor P g) :
    HardFor P g := by
  intro c d
  obtain ⟨n₀, hn₀⟩ := h 1 c d
  refine ⟨n₀, fun n hn b hb π => ?_⟩
  exact hn₀ n hn (constStudent b) _ (tau_layout (g.circ n) b) (Nat.zero_le _)
    ((kptWins_one_const_iff (g.circ n) hb.1).mpr hb) π

/-- Binary word encoding of the refutation form of `τ(g)_b`. -/
def tauWord (G : MultiOutputCircuit) (b : Word) : Word :=
  SATCertificate.encodeFormula (tauCNF G b).toFormula

/-- The word `tauWord G b` is an unsatisfiable-formula instance iff `b` avoids `G`. -/
theorem unSatWord_tauWord_iff (G : MultiOutputCircuit) {b : Word}
    (hb : b.length = G.outputs.length) :
    OptimalProofSystems.unSatWord (tauWord G b) = true ↔ IsAvoidSolution G b :=
  (CNF.unsat_iff_unSatWord (tauCNF G b)).symm.trans (tauCNF_unsat_iff_avoid G hb)

/-- **Hardness for a Cook–Reckhow proof system on binary words:** for every polynomial bound in
the length of the encoded `τ`-formula, from some index on every accepted proof of a
`τ`-formula of a non-image is longer than the bound. -/
def HardForVerifier (S : OptimalProofSystems.CookReckhowSystem) (g : PCGen) : Prop :=
  ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word, IsAvoidSolution (g.circ n) b →
    ∀ pf : Word, S.accepts (tauWord (g.circ n) b) pf = true →
      c * ((tauWord (g.circ n) b).length + 1) ^ d < pf.length

/-! ## Section 5: Generator 1 — The Truth-Table Generator

The truth-table generator maps the description of a size-`s` circuit on `k` inputs to its
`2 ^ k`-bit truth table. It is realized by the universal circuit `universalTTGen k s`, whose
range consists exactly of the truth tables of circuits with at most `s` gates. -/

/-- The truth table `f` is not computed by any pure well-formed circuit on `k` inputs with at
most `s` gates. -/
def HardTruthTable (k s : Nat) (f : Word) : Prop :=
  ¬ ∃ C : OracleCircuit.Circuit,
    IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧ circuitTable k C = f

/-- **`tau_ttGen_iff_circuit_lower_bound`:** for a `2 ^ k`-bit truth table `f`, the formula
`τ(tt_{k,s})_f` is a tautology iff `f` has circuit complexity greater than `s`. -/
theorem tau_ttGen_iff_circuit_lower_bound (k s : Nat) (hs : 1 ≤ s) {f : Word}
    (hf : f.length = 2 ^ k) :
    FregeTautology (tauFormula (universalTTGen k s) f) ↔ HardTruthTable k s f := by
  rw [tauFormula_tautology_iff_avoid _ (by rw [universalTTGen_outputs_length]; exact hf),
    AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table k s hs f]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- The refutation form of the circuit lower bound "`f` requires more than `s` gates" has an
Extended Frege refutation iff the lower bound is true. -/
theorem ef_refutes_ttGen_iff_circuit_lower_bound (k s : Nat) (hs : 1 ≤ s) {f : Word}
    (hf : f.length = 2 ^ k) :
    Nonempty (EFProof (tauCNF (universalTTGen k s) f)) ↔ HardTruthTable k s f := by
  rw [tau_efProof_iff_non_image _ (by rw [universalTTGen_outputs_length]; exact hf),
    AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table k s hs f]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- **The truth-table generator family `ttGen`:** for a size function `s` whose circuit
descriptions are shorter than truth tables, `k ↦ universalTTGen k (s k)`. -/
def ttGen (s : Nat → Nat) (hstretch : ∀ k, genInLen k (s k) < 2 ^ k) : PCGen where
  circ := fun k => universalTTGen k (s k)
  stretch := fun k => by
    show (universalTTGen k (s k)).inLen < (universalTTGen k (s k)).outputs.length
    rw [universalTTGen_inLen, universalTTGen_outputs_length]
    exact hstretch k

/-- **`ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P`:** the truth-table generator is hard
for `P` iff for every polynomial bound, from some `k` on, no truth table `f` of circuit
complexity above `s k` has a `P`-refutation within the bound of the formula stating its
`s k`-gate circuit lower bound. -/
theorem ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P (P : CNFProofSystem) (s : Nat → Nat)
    (hs : ∀ k, 1 ≤ s k) (hstretch : ∀ k, genInLen k (s k) < 2 ^ k) :
    HardFor P (ttGen s hstretch) ↔
      ∀ c d : Nat, ∃ k₀ : Nat, ∀ k, k₀ ≤ k → ∀ f : Word, f.length = 2 ^ k →
        HardTruthTable k (s k) f →
        ∀ π : P.Proof (tauCNF (universalTTGen k (s k)) f),
          c * ((ttGen s hstretch).tauSize k + 1) ^ d < P.size π := by
  constructor
  · intro h c d
    obtain ⟨k₀, hk₀⟩ := h c d
    refine ⟨k₀, fun k hk f hf hhard π => hk₀ k hk f ?_ π⟩
    exact (AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table
      k (s k) (hs k) f).mpr ⟨hf, hhard⟩
  · intro h c d
    obtain ⟨k₀, hk₀⟩ := h c d
    refine ⟨k₀, fun k hk b hb π => ?_⟩
    have hb' := (AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table
      k (s k) (hs k) b).mp hb
    exact hk₀ k hk b hb'.1 hb'.2 π

/-! ## Section 6: Generator 2 — The Nisan–Wigderson Generator as a Circuit Map

Given a set system `S : Fin m → Finset (Fin d)` and a base circuit `C` on `ℓ` inputs, the
Nisan–Wigderson generator outputs, for each `i`, the value of `C` on the seed restricted to
`S i`. We realize it as a `MultiOutputCircuit` made of `m` relocated copies of `C`, so its gate
count is exactly `m * |C|`. -/

open PNP.HardnessVsRandomnessNW (finsetElems restrictBit nwGen finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord)

/-- Relocate a gate: inputs are renamed through `σ` and gate references are shifted by `off`. -/
def relocGate (σ : Nat → Nat) (off : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i => .input (σ i)
  | .neg i => .neg (off + i)
  | .conj i l => .conj (off + i) (off + l)
  | .oracle is => .oracle (is.map (off + ·))

/-- Reading past a prefix `acc` of an appended value list reads the suffix. -/
theorem lookup_append_right_add (acc vs : Word) (i : Nat) :
    lookup (acc ++ vs) (acc.length + i) = lookup vs i := by
  simp only [lookup, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A relocated gate evaluated after a prefix `acc` of earlier values behaves like the original
gate on the renamed input word. -/
theorem relocGate_eval (A : Word → Bool) (x x' : Word) (σ : Nat → Nat)
    (hσ : ∀ i, lookup x (σ i) = lookup x' i) (acc vs : Word) (g : OracleCircuit.Gate) :
    (relocGate σ acc.length g).eval A x (acc ++ vs) = g.eval A x' vs := by
  cases g with
  | falsum => rfl
  | verum => rfl
  | input i => exact hσ i
  | neg i =>
      simp only [relocGate, OracleCircuit.Gate.eval, lookup_append_right_add]
  | conj i l =>
      simp only [relocGate, OracleCircuit.Gate.eval, lookup_append_right_add]
  | oracle is =>
      simp only [relocGate, OracleCircuit.Gate.eval, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      exact lookup_append_right_add acc vs i

/-- **Relocation lemma:** evaluating a relocated copy of `gs` after `acc.length` earlier gates
appends the values of `gs` on the renamed input word. -/
theorem evalGates_reloc (A : Word → Bool) (x x' : Word) (σ : Nat → Nat)
    (hσ : ∀ i, lookup x (σ i) = lookup x' i) (acc : Word) :
    ∀ (gs : List OracleCircuit.Gate) (vs : Word),
      evalGates A x (gs.map (relocGate σ acc.length)) (acc ++ vs) = acc ++ evalGates A x' gs vs
  | [], _ => rfl
  | g :: gs, vs => by
      simp only [List.map_cons, evalGates]
      rw [relocGate_eval A x x' σ hσ acc vs g, List.append_assoc]
      exact evalGates_reloc A x x' σ hσ acc gs _

/-- Seed position read by input `idx` of the `j`-th copy of the base circuit: the `idx`-th
element of `S j` in increasing order (out-of-range positions read constant `false`). -/
def nwInputMap {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (j idx : Nat) : Nat :=
  if h : j < m then
    if idx < ℓ then ((finsetElems (S ⟨j, h⟩)).map Fin.val).getD idx d else d
  else d

/-- The seed `z` restricted to `S j`, as an `ℓ`-bit word (empty for `j ≥ m`). -/
def nwRestrict {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (z : Fin d → Bool)
    (j : Nat) : Word :=
  if h : j < m then finVecToWord (restrictBit (S ⟨j, h⟩) z : Fin ℓ → Bool) else []

/-- The renamed inputs of the `j`-th copy read exactly the restricted seed. -/
theorem lookup_nwInputMap {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (z : Fin d → Bool) {j : Nat} (hj : j < m) (idx : Nat) :
    lookup (finVecToWord z) (nwInputMap ℓ S j idx) = lookup (nwRestrict ℓ S z j) idx := by
  have hd : lookup (finVecToWord z) d = false :=
    lookup_of_le (Nat.le_of_eq (finVecToWord_length z))
  by_cases hidx : idx < ℓ
  · have hr : lookup (finVecToWord (restrictBit (S ⟨j, hj⟩) z : Fin ℓ → Bool)) idx =
        restrictBit (S ⟨j, hj⟩) z ⟨idx, hidx⟩ := lookup_finVecToWord _ ⟨idx, hidx⟩
    simp only [nwInputMap, nwRestrict, hj, ↓reduceDIte, hidx, ↓reduceIte]
    rw [hr]
    unfold restrictBit
    generalize finsetElems (S ⟨j, hj⟩) = elems
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases elems[idx]? with
    | none => exact hd
    | some p => exact lookup_finVecToWord z p
  · simp only [nwInputMap, nwRestrict, hj, ↓reduceDIte, hidx, ↓reduceIte]
    rw [hd]
    exact (lookup_of_le (by rw [finVecToWord_length]; omega)).symm

/-- Gates of the first `j` relocated copies of the base circuit `C`. -/
def nwGates {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit) :
    Nat → List OracleCircuit.Gate
  | 0 => []
  | j + 1 =>
      nwGates ℓ S C j ++ C.gates.map (relocGate (nwInputMap ℓ S j) (j * C.gates.length))

/-- The first `j` copies contain exactly `j * |C|` gates. -/
theorem nwGates_length {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (j : Nat) :
    (nwGates ℓ S C j).length = j * C.gates.length := by
  induction j with
  | zero => simp [nwGates]
  | succ j ih => rw [nwGates, List.length_append, List.length_map, ih, Nat.succ_mul]

/-- **The Nisan–Wigderson generator circuit:** `m` relocated copies of the base circuit `C`,
copy `j` reading the seed positions in `S j`, with output `j` taken from copy `j`. -/
def nwCircuit {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d)) (C : OracleCircuit.Circuit) :
    MultiOutputCircuit where
  inLen := d
  gates := nwGates ℓ S C m
  outputs := (List.range m).map (fun j => j * C.gates.length + C.output)

/-- **`nwGen_circuit_size_poly`:** the Nisan–Wigderson circuit maps `d` seed bits to `m` output
bits using exactly `m * |C|` gates, i.e. size linear in the output length times the size of the
base circuit. -/
theorem nwGen_circuit_size_poly {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) :
    (nwCircuit ℓ S C).inLen = d ∧ (nwCircuit ℓ S C).outputs.length = m ∧
      (nwCircuit ℓ S C).gates.length = m * C.gates.length :=
  ⟨rfl, by simp [nwCircuit], nwGates_length ℓ S C m⟩

/-- Gate `o` of copy `t` in the first `j` copies carries the value of gate `o` of the base
circuit on the seed restricted to `S t`. -/
theorem lookup_nwGates {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (z : Fin d → Bool) :
    ∀ j, j ≤ m → ∀ t, t < j → ∀ o, o < C.gates.length →
      lookup (evalGates emptyOracle (finVecToWord z) (nwGates ℓ S C j) [])
          (t * C.gates.length + o) =
        lookup (evalGates emptyOracle (nwRestrict ℓ S z t) C.gates []) o
  | 0, _, t, ht, _, _ => absurd ht (Nat.not_lt_zero t)
  | j + 1, hj, t, ht, o, ho => by
      have hjm : j < m := hj
      have hlen : (evalGates emptyOracle (finVecToWord z) (nwGates ℓ S C j) []).length =
          j * C.gates.length := by
        rw [evalGates_length, List.length_nil, Nat.zero_add, nwGates_length]
      have hreloc := evalGates_reloc emptyOracle (finVecToWord z) (nwRestrict ℓ S z j)
        (nwInputMap ℓ S j) (lookup_nwInputMap ℓ S z hjm)
        (evalGates emptyOracle (finVecToWord z) (nwGates ℓ S C j) []) C.gates []
      rw [hlen, List.append_nil] at hreloc
      rw [nwGates, OracleCircuit.evalGates_append, hreloc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · rw [lookup_append_left_lt (by rw [hlen]; exact block_lt h ho)]
        exact lookup_nwGates ℓ S C z j (Nat.le_of_lt hjm) t h o ho
      · rw [h, ← hlen]
        exact lookup_append_right_add _ _ o

/-- **Correctness of the Nisan–Wigderson circuit:** on the seed `z`, `nwCircuit` outputs
`nwGen S f z` for the Boolean function `f` computed by the base circuit `C`. -/
theorem nwCircuit_eval {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hout : C.output < C.gates.length) (z : Fin d → Bool) :
    evalMulti (nwCircuit ℓ S C) (finVecToWord z) =
      finVecToWord (nwGen S (fun v : Fin ℓ → Bool => evalPure C (finVecToWord v)) z) := by
  refine List.ext_getElem (by simp [evalMulti, nwCircuit]) fun t h1 h2 => ?_
  have ht : t < m := by simpa using h2
  have hL : lookup (evalMulti (nwCircuit ℓ S C) (finVecToWord z)) t =
      evalPureAt (nwGates ℓ S C m) (finVecToWord z) (t * C.gates.length + C.output) := by
    rw [lookup_eq_getElem h1]
    simp only [evalMulti, nwCircuit, List.getElem_map, List.getElem_range]
  rw [← lookup_eq_getElem h1, hL, ← lookup_eq_getElem h2,
    lookup_finVecToWord (nwGen S (fun v : Fin ℓ → Bool => evalPure C (finVecToWord v)) z)
      ⟨t, ht⟩]
  unfold evalPureAt
  rw [lookup_nwGates ℓ S C z m (Nat.le_refl m) t ht C.output hout]
  simp only [nwRestrict, ht, ↓reduceDIte]
  rfl

/-- Two bit vectors with the same word encoding are equal. -/
theorem finVecToWord_injective {n : Nat} {v w : Fin n → Bool}
    (h : finVecToWord v = finVecToWord w) : v = w := by
  have h' := congrArg (wordToFinVec n) h
  rwa [wordToFinVec_finVecToWord, wordToFinVec_finVecToWord] at h'

/-- **`τ`-formulas of the Nisan–Wigderson generator:** `τ(NW_{S,f})_b` is a tautology iff no
seed `z` satisfies `NW_{S,f}(z) = b`. -/
theorem tau_nwGen_iff_not_in_range {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hout : C.output < C.gates.length) (b : Fin m → Bool) :
    FregeTautology (tauFormula (nwCircuit ℓ S C) (finVecToWord b)) ↔
      ∀ z : Fin d → Bool,
        nwGen S (fun v : Fin ℓ → Bool => evalPure C (finVecToWord v)) z ≠ b := by
  rw [tauFormula_tautology_iff_not_in_range _ (by simp [nwCircuit])]
  constructor
  · intro h z hz
    apply h (finVecToWord z) (finVecToWord_length z)
    rw [nwCircuit_eval ℓ S C hout z, hz]
  · intro h x hx hev
    have hx' : x.length = d := hx
    rw [← finVecToWord_wordToFinVec hx', nwCircuit_eval ℓ S C hout] at hev
    exact h _ (finVecToWord_injective hev)

/-- **The Nisan–Wigderson circuit is a proof complexity generator when `d < m`:** it stretches,
and therefore has a non-image `b` whose formula `τ(NW_{S,f})_b` is a tautology. -/
theorem nwCircuit_stretching_tau {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hdm : d < m) :
    IsStretchingGenerator (nwCircuit ℓ S C) ∧
      ∃ b : Word, b.length = m ∧ FregeTautology (tauFormula (nwCircuit ℓ S C) b) := by
  have hlen : (nwCircuit ℓ S C).outputs.length = m := (nwGen_circuit_size_poly ℓ S C).2.1
  have hstretch : IsStretchingGenerator (nwCircuit ℓ S C) := by
    show d < (nwCircuit ℓ S C).outputs.length
    rw [hlen]; exact hdm
  obtain ⟨b, hb, _, ht⟩ := exists_non_image_tau_tautology _ hstretch
  exact ⟨hstretch, b, by rw [← hlen]; exact hb, ht⟩

/-- **Polynomial-design instance:** for a prime `q`, `ℓ ≤ q`, and overlap parameter `a ≥ 2`,
the Nisan–Wigderson circuit over the polynomial design maps `q ^ 2` seed bits to `q ^ (a + 1)`
output bits with `q ^ (a + 1) * |C|` gates, and is a stretching generator. -/
theorem polyNW_generator_stretches {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    (ha : 2 ≤ a) (C : OracleCircuit.Circuit) :
    let S := PNP.HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos
    PNP.HardnessVsRandomnessNW.IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a S ∧
      IsStretchingGenerator (nwCircuit ℓ S C) ∧
      (nwCircuit ℓ S C).gates.length = q ^ (a + 1) * C.gates.length := by
  intro S
  have hlt : q ^ 2 < q ^ (a + 1) := Nat.pow_lt_pow_right hprime.one_lt (by omega)
  exact ⟨PNP.HardnessVsRandomnessNW.polyNWDesign_isNWDesign hprime hq,
    (nwCircuit_stretching_tau ℓ S C hlt).1, (nwGen_circuit_size_poly ℓ S C).2.2⟩

/-! ## Section 7: Generator 3 — Dual Weak Pigeonhole Generators and Range Avoidance

For a circuit map `M : {0,1}^n → {0,1}^m` with `m > n`, the strings `b` for which `τ(M)_b` is a
tautology are exactly the solutions of the range avoidance instance `M` (Korten's `AVOID`), and
for one-bit stretch exactly the solutions of the dual weak pigeonhole instance `dWPHP(M)`. -/

open PNP.AvoidAndIntuitionisticBounds (avoidSearchProblem dwphpSearchProblem encodeMultiCircuit
  parseMultiCircuit_encode dwphpSearchProblem_spec)

/-- On the encoding of a pure well-formed stretching circuit, `avoidSearchProblem` accepts
exactly the range-avoidance solutions. -/
theorem avoidSearchProblem_spec (M : MultiOutputCircuit) (hwf : M.WellFormed)
    (hpure : M.IsPure) (hstretch : IsStretchingGenerator M) (y : Word) :
    avoidSearchProblem.rel (encodeMultiCircuit M) y ↔ IsAvoidSolution M y := by
  have hlt : M.inLen < M.outputs.length := hstretch
  simp only [avoidSearchProblem, parseMultiCircuit_encode M hwf hpure, hlt, ↓reduceIte]

/-- **`tau_avoid_instance_iff`:** for a pure well-formed stretching circuit `M`, a string `b`
solves the `AVOID` instance `M` iff it has output length and `τ(M)_b` is a tautology. -/
theorem tau_avoid_instance_iff (M : MultiOutputCircuit) (hwf : M.WellFormed)
    (hpure : M.IsPure) (hstretch : IsStretchingGenerator M) (b : Word) :
    avoidSearchProblem.rel (encodeMultiCircuit M) b ↔
      (b.length = M.outputs.length ∧ FregeTautology (tauFormula M b)) := by
  rw [avoidSearchProblem_spec M hwf hpure hstretch]
  constructor
  · intro h
    exact ⟨h.1, (tauFormula_tautology_iff_avoid M h.1).mpr h⟩
  · rintro ⟨hb, ht⟩
    exact (tauFormula_tautology_iff_avoid M hb).mp ht

/-- **`tau_dwphp_iff_avoid_instance`:** for a pure well-formed circuit `M` stretching by one
bit, a string `b` solves the dual weak pigeonhole instance `dWPHP(M)` iff it has output length
and `τ(M)_b` is a tautology, iff it solves the `AVOID` instance `M`. -/
theorem tau_dwphp_iff_avoid_instance (M : MultiOutputCircuit) (hwf : M.WellFormed)
    (hpure : M.IsPure) (heq : M.outputs.length = M.inLen + 1) (b : Word) :
    (dwphpSearchProblem.rel (encodeMultiCircuit M) b ↔
        (b.length = M.outputs.length ∧ FregeTautology (tauFormula M b))) ∧
      (dwphpSearchProblem.rel (encodeMultiCircuit M) b ↔
        avoidSearchProblem.rel (encodeMultiCircuit M) b) := by
  have hstretch : IsStretchingGenerator M := by
    show M.inLen < M.outputs.length
    omega
  have h1 := dwphpSearchProblem_spec M hwf hpure heq b
  have h2 := avoidSearchProblem_spec M hwf hpure hstretch b
  have h3 := tau_avoid_instance_iff M hwf hpure hstretch b
  exact ⟨h1.trans (h2.symm.trans h3), h1.trans h2.symm⟩

/-- **The dual weak pigeonhole generator family `dWPHPGen`:** any family of circuit maps
`{0,1}^n → {0,1}^{2n}` on non-empty seeds is a proof complexity generator. -/
def dWPHPGen (circ : Nat → MultiOutputCircuit) (hpos : ∀ n, 0 < (circ n).inLen)
    (hdouble : ∀ n, (circ n).outputs.length = 2 * (circ n).inLen) : PCGen where
  circ := circ
  stretch := fun n => by
    show (circ n).inLen < (circ n).outputs.length
    have := hpos n
    rw [hdouble n]
    omega

/-- For a length-doubling generator given by pure well-formed circuits, the strings `b` whose
`τ`-formula is a tautology are exactly the solutions of the corresponding `AVOID` instance. -/
theorem tau_dWPHPGen_iff_avoid (circ : Nat → MultiOutputCircuit)
    (hpos : ∀ n, 0 < (circ n).inLen) (hdouble : ∀ n, (circ n).outputs.length = 2 * (circ n).inLen)
    (n : Nat) (hwf : (circ n).WellFormed) (hpure : (circ n).IsPure) (b : Word) :
    avoidSearchProblem.rel (encodeMultiCircuit (circ n)) b ↔
      (b.length = 2 * (circ n).inLen ∧ FregeTautology (tauFormula (circ n) b)) := by
  rw [tau_avoid_instance_iff (circ n) hwf hpure ((dWPHPGen circ hpos hdouble).stretch n) b,
    hdouble n]

end PNP.ProofComplexityGenerators
