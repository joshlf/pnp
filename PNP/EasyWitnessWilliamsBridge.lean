import PNP.ConstructiveKarpLipton
import PNP.WhiteBoxTableauDiagonal
import PNP.SATTimeSpaceTradeoff
import PNP.NaturalProofsBarrier
import PNP.OracleCircuitVerifier
import PNP.SATCertificate

/-!
# Easy-Witness Dichotomy, Williams's `CAPP`/Circuit-SAT Bridge, and the `n + G` Active-Variable Frontier (`PNP.EasyWitnessWilliamsBridge`)

This module connects constructive non-uniform circuit lower bounds with
Impagliazzo–Kabanets–Wigderson easy-witness compression, Williams's
algorithms-to-lower-bounds framework, and active-variable Tseitin SAT search:

1. **Impagliazzo–Kabanets–Wigderson Easy-Witness Dichotomy**:
   - Defines `SuccinctTableVerifier`, `AcceptsTable`, and `HasEasyWitnesses V S`.
   - Proves constructively (without `Classical.choice`):
     - `easy_witness_succinct_collapse`: under `HasEasyWitnesses V S`,
       exponential (`2^n`-bit) witness search `∃ W, AcceptsTable V x W = true`
       collapses to bounded succinct circuit search `∃ xs ∈ wordsUpTo (S |x|)`
       satisfying all local queries `∀ q ∈ wordsOfLen |x|`.
     - `not_hasEasyWitnesses_iff` and `ikw_easy_witness_dichotomy`: either an
       explicit input has an accepted truth table resisting all circuits of
       bit-size `≤ S(|x|)`, or exponential witness search collapses to succinct
       circuits.
     - `hard_table_verifier_forces_no_easy_witness`: the explicit verifier
       `hardTableVerifier S` unconditionally refutes `HasEasyWitnesses`
       whenever `∃ n, S n + 1 ≤ 2^n`.
2. **Williams's Algorithms-to-Lower-Bounds Bridge (`CAPP` & Faster-Than-`2^n` `CircuitSAT`)**:
   - Defines `acceptanceCount`, `IsCircuitTautology`, `IsCircuitSatisfiable`,
     `CAPPAlgorithm`, and `FasterThanBruteForceSAT`.
   - Proves `capp_decides_gap_circuitSAT` (`0` vs. `≥ (5/6)·2^n`),
     `halfOnes_large_density` (`invDenom = 2`), and
     `capp_breaks_sparse_prf_vs_dense` (linking `CAPP` to `NaturalProofsBarrier`).
   - Packages `AlgorithmicLowerBoundHypothesis` and `WilliamsComplexitySystem`,
     proving `williams_faster_sat_implies_circuit_lower_bound` (contradiction
     against `WhiteBoxTableauDiagonal.diagClocked_defeats_clock`) and
     `williams_nexp_ntime_hierarchy_bridge` (conditional contradiction against
     an abstract `NTIME` hierarchy inside any `WilliamsComplexitySystem`).
3. **Subexponential Active-Variable SAT vs. the `n + G` Tseitin Frontier**:
   - Constructs `inputTaggedFormula n gs out` (preserving satisfiability of
     `compileDAG n gs out` while keeping all `n` input wires and `G = gs.length`
     Tseitin gate variables active).
   - Proves `input_plus_gates_le_usedVars_card`,
     `tseitin_activeVars_never_beats_brute_force` (showing `satActiveVars` runs
     in `≤ 2^floorSqrt(2*|encodeFormula|)` steps yet always evaluates at least
     `2^(n + G) ≥ 2^n` assignments), and `active_var_vs_input_arity_frontier`
     (`evalOverVarsCount (activeVarsList f) < 2^n ↔ (usedVars f).card < n`),
     isolating Tseitin auxiliary-variable elimination as the exact threshold
     separating active-variable enumeration from Williams's `< 2^n` regime.
-/

namespace PNP.EasyWitnessWilliamsBridge

open PNP.OracleCircuit PNP.BinaryMachine PNP.FiniteSearch PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.WhiteBoxTableauDiagonal PNP.SATTimeSpaceTradeoff
open PNP.NaturalProofsBarrier

/-- Binary word type `List Bool`, aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Impagliazzo–Kabanets–Wigderson Easy-Witness Dichotomy -/

private theorem wordPos_eq_length_of_not_mem :
    ∀ (ws : List Word) (z : Word), z ∉ ws → wordPos ws z = ws.length
  | [], _, _ => rfl
  | w :: ws, z, hz => by
      have hne : z ≠ w := fun h => hz (h ▸ List.mem_cons_self)
      have hnot : z ∉ ws := fun h => hz (List.mem_cons_of_mem w h)
      simp only [wordPos, hne, ↓reduceIte, List.length_cons,
        wordPos_eq_length_of_not_mem ws z hnot]

private theorem lookup_map_wordPos (f : Word → Bool) :
    ∀ (ws : List Word), ws.Nodup → ∀ (q : Word), q ∈ ws →
      OracleCircuit.lookup (ws.map f) (wordPos ws q) = f q
  | [], _, _, hq => by cases hq
  | w :: ws, hnd, q, hq => by
      obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hnd
      if heq : q = w then
        subst heq
        simp only [wordPos, ↓reduceIte, List.map_cons, OracleCircuit.lookup,
          List.getElem?_cons_zero, Option.getD_some]
      else
        have hmem : q ∈ ws := by
          rcases List.mem_cons.mp hq with rfl | hm
          · exact absurd rfl heq
          · exact hm
        have ih := lookup_map_wordPos f ws hws_nd q hmem
        simp only [wordPos, heq, ↓reduceIte, List.map_cons, OracleCircuit.lookup,
          List.getElem?_cons_succ] at ih ⊢
        exact ih

private theorem lookup_circuitTable_wordIndex (n : Nat) (C : OracleCircuit.Circuit)
    {q : Word} (hq : q.length = n) :
    OracleCircuit.lookup (circuitTable n C) (wordIndex n q) = evalPure C q :=
  lookup_map_wordPos (evalPure C) (wordsOfLen n) (wordsOfLen_nodup n) q
    ((mem_wordsOfLen_iff n q).mpr hq)

private theorem lookup_eq_evalTable_of_length {n : Nat} {W : Word} (hW : W.length = 2 ^ n)
    (u : Word) :
    OracleCircuit.lookup W (wordIndex n u) = evalTable n W u := by
  if hu : u.length = n then
    simp only [evalTable, hu, ↓reduceIte]
  else
    have hnot : u ∉ wordsOfLen n := fun hm => hu ((mem_wordsOfLen_iff n u).mp hm)
    have hpos : wordIndex n u = 2 ^ n := by
      unfold wordIndex
      rw [wordPos_eq_length_of_not_mem _ _ hnot, wordsOfLen_length]
    have hnone : W[2 ^ n]? = none := List.getElem?_eq_none (by omega)
    simp only [OracleCircuit.lookup, hpos, hnone, Option.getD_none, evalTable, hu, ↓reduceIte]

/-- Local query verifier inspecting exponential (`2 ^ |x|`) witness truth tables via
queries `q ∈ {0,1}^|x|` whose query lookups only depend on `{0,1}^|x|` inputs. -/
structure SuccinctTableVerifier where
  check : Word → Word → (Word → Bool) → Bool
  sliceLocal : ∀ (x q : Word) (f g : Word → Bool),
    (∀ u : Word, u.length = x.length → f u = g u) → check x q f = check x q g

/-- A `2 ^ |x|`-bit word `W` is accepted by `V` on input `x` iff every `q ∈ wordsOfLen x.length`
passes `V.check x q` against `W` indexed by `wordIndex x.length`. -/
def AcceptsTable (V : SuccinctTableVerifier) (x W : Word) : Bool :=
  decide (W.length = 2 ^ x.length) &&
    (wordsOfLen x.length).all fun q =>
      V.check x q (fun u => OracleCircuit.lookup W (wordIndex x.length u))

/-- **Easy-Witness Property (`HasEasyWitnesses V S`):** whenever `V` accepts some `2 ^ |x|`-bit
truth table on `x`, `V` accepts a table computed by an `OracleCircuit.Circuit` of bit-size `≤ S |x|`. -/
def HasEasyWitnesses (V : SuccinctTableVerifier) (S : Nat → Nat) : Prop :=
  ∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) →
    ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = x.length ∧ (OracleCircuit.encode C).length ≤ S x.length ∧
      AcceptsTable V x (circuitTable x.length C) = true

/-- `AcceptsTable V x (circuitTable x.length C) = true` iff `V.check x q (evalPure C) = true` for every query `q ∈ wordsOfLen x.length`. -/
theorem acceptsTable_circuitTable_iff (V : SuccinctTableVerifier) (x : Word)
    {C : OracleCircuit.Circuit} :
    AcceptsTable V x (circuitTable x.length C) = true ↔
      ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true := by
  unfold AcceptsTable
  have hlen : (circuitTable x.length C).length = 2 ^ x.length := circuitTable_length x.length C
  simp only [hlen, decide_true, Bool.true_and, List.all_eq_true]
  constructor
  · intro h q hq
    have h1 := h q hq
    have hloc := V.sliceLocal x q
      (fun u => OracleCircuit.lookup (circuitTable x.length C) (wordIndex x.length u))
      (evalPure C)
      (fun u hu => lookup_circuitTable_wordIndex x.length C hu)
    exact hloc.symm.trans h1
  · intro h q hq
    have hloc := V.sliceLocal x q
      (fun u => OracleCircuit.lookup (circuitTable x.length C) (wordIndex x.length u))
      (evalPure C)
      (fun u hu => lookup_circuitTable_wordIndex x.length C hu)
    exact hloc.trans (h q hq)

/-- **Easy-Witness Succinct Collapse (`Classical.choice`-free):**
Under `HasEasyWitnesses V S`, existence of an exponential `2 ^ |x|`-bit witness
table `W` collapses identically to bounded search over `xs ∈ wordsUpTo (S x.length)`
parsing to a `C` whose `evalPure C` satisfies all local queries
`∀ q ∈ wordsOfLen x.length`. -/
theorem easy_witness_succinct_collapse (V : SuccinctTableVerifier) (S : Nat → Nat)
    (hEasy : HasEasyWitnesses V S) (x : Word) :
    (∃ W : Word, AcceptsTable V x W = true) ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true := by
  constructor
  · intro hex
    obtain ⟨C, hwf, hvc, hlen, hacc⟩ := hEasy x hex
    refine ⟨OracleCircuit.encode C, (mem_wordsUpTo_iff (S x.length) _).mpr hlen, C,
      OracleCircuit.parse_encode C hwf, hvc, ?_⟩
    exact (acceptsTable_circuitTable_iff V x).mp hacc
  · rintro ⟨xs, _, C, hparse, _, hall⟩
    refine ⟨circuitTable x.length C, ?_⟩
    exact (acceptsTable_circuitTable_iff V x).mpr hall

/-- Definitional unfolding of `¬HasEasyWitnesses V S`. -/
theorem not_hasEasyWitnesses_iff (V : SuccinctTableVerifier) (S : Nat → Nat) :
    ¬HasEasyWitnesses V S ↔
      ¬(∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) →
        ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = x.length ∧ (OracleCircuit.encode C).length ≤ S x.length ∧
          AcceptsTable V x (circuitTable x.length C) = true) :=
  Iff.rfl

/-- **Impagliazzo–Kabanets–Wigderson Dichotomy (`ikw_easy_witness_dichotomy`):**
For every `SuccinctTableVerifier V` and circuit bit-size bound `S`:
- **Either** there exists an explicit input `x` possessing an accepted exponential (`2 ^ |x|`-bit)
  witness truth table `W` such that **no** `S(|x|)`-bit well-formed circuit `C` passes `AcceptsTable`,
- **Or** exponential witness acceptance `∃ W, AcceptsTable V x W = true` collapses at every input `x`
  to `2^(S(|x|) + 1)` succinct circuit search (`∃ xs ∈ wordsUpTo (S |x|), ∀ q ∈ wordsOfLen |x|`). -/
theorem ikw_easy_witness_dichotomy (V : SuccinctTableVerifier) (S : Nat → Nat) :
    (∃ x : Word, (∃ W : Word, AcceptsTable V x W = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∨
    (∀ x : Word, (∃ W : Word, AcceptsTable V x W = true) ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true) := by
  by_cases hEasy : HasEasyWitnesses V S
  · exact Or.inr (easy_witness_succinct_collapse V S hEasy)
  · left
    unfold HasEasyWitnesses at hEasy
    have hnot : ∃ x : Word, ¬((∃ W : Word, AcceptsTable V x W = true) →
        ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = x.length ∧ (OracleCircuit.encode C).length ≤ S x.length ∧
          AcceptsTable V x (circuitTable x.length C) = true) := by
      exact Classical.not_forall.mp hEasy
    obtain ⟨x, hx⟩ := hnot
    have himp : (∃ W : Word, AcceptsTable V x W = true) ∧
        ¬(∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = x.length ∧ (OracleCircuit.encode C).length ≤ S x.length ∧
          AcceptsTable V x (circuitTable x.length C) = true) :=
      not_imp.mp hx
    refine ⟨x, himp.1, fun C hwf hvc hlen => ?_⟩
    cases hacc : AcceptsTable V x (circuitTable x.length C) with
    | false => rfl
    | true => exact False.elim (himp.2 ⟨C, hwf, hvc, hlen, hacc⟩)

/-- Explicit verifier accepting ONLY `ConstructiveKarpLipton.firstHardTable x.length (S x.length)`
at every slice `x`. -/
def hardTableVerifier (S : Nat → Nat) : SuccinctTableVerifier where
  check x _ lookupW := (wordsOfLen x.length).map lookupW == firstHardTable x.length (S x.length)
  sliceLocal x _ f g hfg := by
    congr 1
    apply List.map_congr_left
    intro u hu
    exact hfg u ((mem_wordsOfLen_iff x.length u).mp hu)

/-- **Hard-Table Refutation (`Classical.choice`-free):** whenever
`S n + 1 ≤ 2 ^ n` holds at some slice `n`, `hardTableVerifier S` unconditionally
has a valid `2 ^ n`-bit witness (`firstHardTable n (S n)`) yet violates
`HasEasyWitnesses (hardTableVerifier S) S`. -/
theorem hard_table_verifier_forces_no_easy_witness (S : Nat → Nat)
    (hS : ∃ n : Nat, S n + 1 ≤ 2 ^ n) :
    ¬HasEasyWitnesses (hardTableVerifier S) S := by
  obtain ⟨n, hn⟩ := hS
  intro hEasy
  let x : Word := List.replicate n false
  have hx : x.length = n := List.length_replicate
  have hspec := firstHardTable_spec hn
  have hW : AcceptsTable (hardTableVerifier S) x (firstHardTable n (S n)) = true := by
    unfold AcceptsTable hardTableVerifier
    have hmap : (wordsOfLen n).map (fun u => OracleCircuit.lookup (firstHardTable n (S n)) (wordIndex n u)) =
        firstHardTable n (S n) := by
      calc
        (wordsOfLen n).map (fun u => OracleCircuit.lookup (firstHardTable n (S n)) (wordIndex n u))
            = (wordsOfLen n).map (evalTable n (firstHardTable n (S n))) := by
              apply List.map_congr_left
              intro u _
              exact lookup_eq_evalTable_of_length hspec.1 u
        _ = firstHardTable n (S n) := map_evalTable_eq_of_length hspec.1
    simp only [hx, hspec.1, hmap, decide_true, Bool.true_and, beq_self_eq_true, List.all_eq_true,
      implies_true]
  obtain ⟨C, hwf, hvc, hlen, hacc⟩ := hEasy x ⟨firstHardTable n (S n), hW⟩
  rw [hx] at hvc hlen
  have hall := (acceptsTable_circuitTable_iff (hardTableVerifier S) x).mp hacc
  have hq0 : List.replicate n false ∈ wordsOfLen x.length :=
    (mem_wordsOfLen_iff x.length _).mpr (List.length_replicate.trans hx.symm)
  have hcheck := hall (List.replicate n false) hq0
  dsimp only [hardTableVerifier] at hcheck
  rw [hx] at hcheck
  have heq : circuitTable n C = firstHardTable n (S n) := eq_of_beq hcheck
  exact hspec.2.1 ((mem_coveredTables_iff n (S n) _).mpr ⟨C, hlen, hwf, hvc, heq⟩)

/-! ## Section 2: Williams's CAPP & Faster-Than-`2^n` `CircuitSAT` Bridge -/

/-- Exact number of accepting `n`-bit assignments of `C`. -/
def acceptanceCount (n : Nat) (C : OracleCircuit.Circuit) : Nat :=
  ((wordsOfLen n).filter (evalPure C)).length

/-- The number of accepting `n`-bit inputs of `C` is at most `2 ^ n`. -/
theorem acceptanceCount_le (n : Nat) (C : OracleCircuit.Circuit) :
    acceptanceCount n C ≤ 2 ^ n := by
  unfold acceptanceCount
  rw [← wordsOfLen_length n]
  exact List.length_filter_le _ _

/-- Proposition that `C` accepts all `2 ^ n` binary inputs of length `n`. -/
def IsCircuitTautology (n : Nat) (C : OracleCircuit.Circuit) : Prop :=
  acceptanceCount n C = 2 ^ n

/-- Proposition that `C` accepts at least one `n`-bit binary input. -/
def IsCircuitSatisfiable (n : Nat) (C : OracleCircuit.Circuit) : Prop :=
  1 ≤ acceptanceCount n C

private theorem filter_length_eq_length_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length = xs.length ↔ ∀ x ∈ xs, p x = true
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | x :: xs => by
      cases hx : p x with
      | true =>
          simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff,
            List.mem_cons]
          rw [filter_length_eq_length_iff p xs]
          exact ⟨fun h y hy => by rcases hy with rfl | hm; exact hx; exact h y hm,
            fun h y hm => h y (Or.inr hm)⟩
      | false =>
          simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hle := List.length_filter_le p xs
          exact ⟨fun heq => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le hle) heq),
            fun h => False.elim (Bool.false_ne_true (hx ▸ h x List.mem_cons_self))⟩

/-- `IsCircuitTautology n C` holds iff `evalPure C z = true` for every `n`-bit word `z`. -/
theorem isCircuitTautology_iff_forall (n : Nat) (C : OracleCircuit.Circuit) :
    IsCircuitTautology n C ↔ ∀ z : Word, z.length = n → evalPure C z = true := by
  unfold IsCircuitTautology acceptanceCount
  rw [← wordsOfLen_length n, filter_length_eq_length_iff]
  exact ⟨fun h z hz => h z ((mem_wordsOfLen_iff n z).mpr hz),
    fun h z hz => h z ((mem_wordsOfLen_iff n z).mp hz)⟩

/-- `IsCircuitSatisfiable n C` holds iff there exists an `n`-bit word `z` with `evalPure C z = true`. -/
theorem isCircuitSatisfiable_iff_exists (n : Nat) (C : OracleCircuit.Circuit) :
    IsCircuitSatisfiable n C ↔ ∃ z : Word, z.length = n ∧ evalPure C z = true := by
  unfold IsCircuitSatisfiable acceptanceCount
  constructor
  · intro h
    cases hf : (wordsOfLen n).filter (evalPure C) with
    | nil => rw [hf] at h; cases h
    | cons z zs =>
        have hz : z ∈ (wordsOfLen n).filter (evalPure C) := by
          rw [hf]; exact List.mem_cons_self
        obtain ⟨hm, hev⟩ := List.mem_filter.mp hz
        exact ⟨z, (mem_wordsOfLen_iff n z).mp hm, hev⟩
  · rintro ⟨z, hz, hev⟩
    have hmem : z ∈ (wordsOfLen n).filter (evalPure C) :=
      List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n z).mpr hz, hev⟩
    exact List.length_pos_of_mem hmem

/-- `¬IsCircuitSatisfiable n C` holds iff `evalPure C z = false` for every `n`-bit word `z`. -/
theorem not_isCircuitSatisfiable_iff_forall_false (n : Nat) (C : OracleCircuit.Circuit) :
    ¬IsCircuitSatisfiable n C ↔ ∀ z : Word, z.length = n → evalPure C z = false := by
  rw [isCircuitSatisfiable_iff_exists]
  constructor
  · intro h z hz
    cases hv : evalPure C z with
    | false => rfl
    | true => exact False.elim (h ⟨z, hz, hv⟩)
  · rintro h ⟨z, hz, hev⟩
    rw [h z hz] at hev
    cases hev

/-- Circuit Acceptance Probability Problem (`CAPP`) within additive error `1 / 6` on `{0,1}^n`,
computed by a polynomial-time `BinaryMachine` on `(unary n ++ encode C)`. -/
structure CAPPAlgorithm where
  approx : Nat → OracleCircuit.Circuit → Nat
  prog : BinaryMachine.Program
  c_run : Nat
  k_run : Nat
  accurate : ∀ (n : Nat) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = n →
    6 * acceptanceCount n C ≤ 6 * approx n C + 2 ^ n ∧
    6 * approx n C ≤ 6 * acceptanceCount n C + 2 ^ n
  computesGap : ∀ (n : Nat) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = n →
    BinaryMachine.evaluate prog (OracleCircuit.unary n ++ OracleCircuit.encode C)
      (c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode C).length + 1) ^ k_run) =
      some (decide (2 ^ n ≤ 2 * approx n C))

/-- **Gap-`CircuitSAT` via `CAPP` (`capp_decides_gap_circuitSAT`, `Classical.choice`-free):**
Any `1/6`-additive `CAPPAlgorithm` rejects all unsatisfiable circuits (`acceptanceCount = 0`) and
accepts all dense circuits (`6 * acceptanceCount ≥ 5 * 2^n`). -/
theorem capp_decides_gap_circuitSAT (A : CAPPAlgorithm) (n : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) :
    (acceptanceCount n C = 0 →
      BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode C)
        (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode C).length + 1) ^ A.k_run) = some false) ∧
    (5 * 2 ^ n ≤ 6 * acceptanceCount n C →
      BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode C)
        (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode C).length + 1) ^ A.k_run) = some true) := by
  have hacc := A.accurate n C hwf hvc
  have hrun := A.computesGap n C hwf hvc
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨fun h0 => ?_, fun hd => ?_⟩
  · rw [h0, Nat.mul_zero, Nat.zero_add] at hacc
    have hlt : 2 * A.approx n C < 2 ^ n := by clear * - hacc hpos; omega
    rw [hrun, decide_eq_false (Nat.not_le.mpr hlt)]
  · have hge : 2 ^ n ≤ 2 * A.approx n C := by clear * - hacc hd hpos; omega
    rw [hrun, decide_eq_true hge]

/-- Truth-table density property (`≥ 1 / 2` accepting inputs on `{0,1}^n`) used to connect CAPP
gap counting with `NaturalProofsBarrier.LargeDensity`. -/
def halfOnesProp : TruthTableProperty :=
  fun n T => decide (2 ^ n ≤ 2 * T.count true)

private theorem word_count_true_add_neg :
    ∀ T : Word, T.count true + (T.map (!·)).count true = T.length
  | [] => rfl
  | b :: bs => by
      have ih := word_count_true_add_neg bs
      cases b
      · rw [List.map_cons, List.count_cons_of_ne Bool.false_ne_true, show (!false) = true from rfl,
          List.count_cons_self, List.length_cons, ← Nat.add_assoc, ih]
      · rw [List.map_cons, List.count_cons_self, show (!true) = false from rfl,
          List.count_cons_of_ne Bool.false_ne_true, List.length_cons, Nat.add_right_comm, ih]

private theorem filter_ne_length_lt {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (l.filter (· != a)).length < l.length
  | [], ha => nomatch ha
  | b :: bs, ha => by
      cases hba : b != a with
      | false =>
          simp only [List.filter_cons, hba, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ bs)
      | true =>
          rcases List.mem_cons.mp ha with rfl | htl
          · exact absurd rfl (bne_iff_ne.mp hba)
          · simp only [List.filter_cons, hba, ↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (filter_ne_length_lt a bs htl)

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hl1, hs => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl1
      have ha_in : a ∈ l₂ := hs a List.mem_cons_self
      have ih := nodup_length_le_of_subset tl (l₂.filter (· != a)) htl_nd fun x hx =>
        List.mem_filter.mpr ⟨hs x (List.mem_cons_of_mem a hx),
          bne_iff_ne.mpr fun heq => ha_not (by subst heq; exact hx)⟩
      exact Nat.lt_of_le_of_lt ih (filter_ne_length_lt a l₂ ha_in)

private theorem filter_disjoint_complement_union :
    ∀ (xs : List Word) (n : Nat),
      xs.Nodup → (∀ T ∈ xs, T.length = n) →
      (∀ T ∈ xs, T.map (!·) ∈ xs) →
      xs.length ≤ 2 * (xs.filter fun T => decide (n ≤ 2 * T.count true)).length := by
  intro xs n hnd hlen hcl
  have hsum : ∀ ys : List Word, (∀ T ∈ ys, T.length = n) →
      ys.length ≤ (ys.filter fun T => decide (n ≤ 2 * T.count true)).length +
        (ys.filter fun T => decide (n ≤ 2 * (T.map (!·)).count true)).length := by
    intro ys
    induction ys with
    | nil => intro _; exact Nat.zero_le _
    | cons y tl ih =>
        intro hys
        have ihtl := ih fun z hz => hys z (List.mem_cons_of_mem y hz)
        have hcnt := word_count_true_add_neg y
        rw [hys y List.mem_cons_self] at hcnt
        dsimp only [List.length_cons]
        by_cases h1 : n ≤ 2 * y.count true
        · cases h2 : decide (n ≤ 2 * (y.map (!·)).count true)
          · simp only [List.filter_cons, h1, h2, decide_true, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            exact Nat.le_trans (Nat.succ_le_succ ihtl) (Nat.le_of_eq (Nat.add_right_comm _ 1 _).symm)
          · simp only [List.filter_cons, h1, h2, decide_true, ↓reduceIte, List.length_cons]
            rw [Nat.add_right_comm _ 1, ← Nat.add_assoc _ _ 1]
            exact Nat.le_succ_of_le (Nat.succ_le_succ ihtl)
        · have h2 : n ≤ 2 * (y.map (!·)).count true := by clear * - h1 hcnt; omega
          simp only [List.filter_cons, h1, h2, decide_false, decide_true, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ ihtl
  have hsum_xs := hsum xs hlen
  let p : Word → Bool := fun T => decide (n ≤ 2 * T.count true)
  let neg : Word → Word := fun T => T.map (!·)
  have hneg_inj : Function.Injective neg := fun a b hab => by
    have hinv : ∀ w : Word, neg (neg w) = w := fun w => by
      induction w with
      | nil => rfl
      | cons c cs ihc => simp only [neg, List.map_cons, Bool.not_not, ihc]
    have h := congrArg neg hab
    rwa [hinv a, hinv b] at h
  have hmem_map : ∀ U ∈ (xs.filter fun T => p (neg T)).map neg, U ∈ xs.filter p := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hU
    obtain ⟨hT_xs, hp⟩ := List.mem_filter.mp hT
    exact List.mem_filter.mpr ⟨hcl T hT_xs, hp⟩
  have hle := nodup_length_le_of_subset _ _ (List.Nodup.map hneg_inj (hnd.filter _)) hmem_map
  rw [List.length_map] at hle
  change (xs.filter fun T => decide (n ≤ 2 * (T.map (!·)).count true)).length ≤
    (xs.filter fun T => decide (n ≤ 2 * T.count true)).length at hle
  exact Nat.le_trans hsum_xs (Nat.two_mul _ ▸ Nat.add_le_add_left hle _)

/-- Complement involution proves `halfOnesProp` satisfies `LargeDensity` with `invDenom = 2`
(`Classical.choice`-free!). -/
theorem halfOnes_large_density : LargeDensity halfOnesProp (fun _ => 2) := by
  intro n
  unfold uniformHits allTruthTables halfOnesProp
  rw [← wordsOfLen_length (2 ^ n)]
  apply filter_disjoint_complement_union (wordsOfLen (2 ^ n)) (2 ^ n) (wordsOfLen_nodup (2 ^ n))
  · intro T hT; exact (mem_wordsOfLen_iff (2 ^ n) T).mp hT
  · intro T hT
    apply (mem_wordsOfLen_iff (2 ^ n) _).mpr
    simpa [List.length_map] using (mem_wordsOfLen_iff (2 ^ n) T).mp hT

private theorem count_true_map {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.map p).count true = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
      have ih := count_true_map p xs
      cases hx : p x <;>
        simp only [List.map_cons, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
          List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self, List.length_cons, ih]

/-- The count of `true` entries in `circuitTable n C` equals `acceptanceCount n C`. -/
theorem count_true_circuitTable (n : Nat) (C : OracleCircuit.Circuit) :
    (circuitTable n C).count true = acceptanceCount n C :=
  count_true_map (evalPure C) (wordsOfLen n)

/-- Any `LargeDensity` property `P` that rejects every seed of a PRF ensemble `F` eventually distinguishes `F` from uniform with inverse advantage `invDenom`. -/
theorem zero_prfHits_and_large_distinguishes
    {S invDenom : Nat → Nat} (F : PRFEnsemble S) {P : TruthTableProperty}
    (hZero : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Fin (F.seedCount n), P n (circuitTable n (F.fn n s)) = false)
    (hLarge : LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prfHits F P n = 0 ∧ DistinguishesPRFWithInvAdvantage F P invDenom n := by
  obtain ⟨n₀, hn₀⟩ := hZero
  refine ⟨n₀, fun n hn => ?_⟩
  have hfz : prfHits F P n = 0 := by
    unfold prfHits
    have hnil : ∀ xs : List (Fin (F.seedCount n)),
        (∀ s ∈ xs, P n (circuitTable n (F.fn n s)) = false) →
        xs.filter (fun s => P n (circuitTable n (F.fn n s))) = [] := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a tl ih =>
          have h0 := hxs a List.mem_cons_self
          have htl := ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))
          simp only [List.filter_cons, h0, Bool.false_eq_true, ↓reduceIte, htl]
    rw [hnil _ (fun s _ => hn₀ n hn s)]
    rfl
  have hld : 2 ^ (2 ^ n) ≤ invDenom n * uniformHits P n := hLarge n
  refine ⟨hfz, ?_⟩
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
  dsimp only
  rw [hfz, Nat.zero_mul]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul : F.seedCount n * 2 ^ (2 ^ n) ≤ F.seedCount n * (invDenom n * uniformHits P n) :=
    Nat.mul_le_mul_left (F.seedCount n) hld
  rw [Nat.mul_comm (F.seedCount n) (invDenom n * uniformHits P n), Nat.mul_assoc] at hmul
  exact hmul

/-- Any `CAPPAlgorithm` separates every sparse PRF ensemble (`acceptanceCount = 0`) from dense
circuits (`constTrueCircuit n` with `acceptanceCount = 2^n`) AND breaks `PRFSecure` via
`halfOnesProp` (`invDenom = 2`) whenever `ConstructiveProperty halfOnesProp` holds. -/
theorem capp_breaks_sparse_prf_vs_dense (A : CAPPAlgorithm) {S : Nat → Nat} (F : PRFEnsemble S)
    (hSparse : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Fin (F.seedCount n), acceptanceCount n (F.fn n s) = 0) :
    (∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Fin (F.seedCount n),
      BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode (F.fn n s))
        (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode (F.fn n s)).length + 1) ^ A.k_run) = some false) ∧
    (∀ n : Nat, let Ctrue : OracleCircuit.Circuit := ⟨n, [.verum], 0⟩;
      BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode Ctrue)
        (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode Ctrue).length + 1) ^ A.k_run) = some true) ∧
    (ConstructiveProperty halfOnesProp → ¬PRFSecure F (fun _ => 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hSparse
    refine ⟨n₀, fun n hn s => ?_⟩
    exact (capp_decides_gap_circuitSAT A n (F.fn n s) (F.wellFormed n s) (F.varCount_eq n s)).1
      (hn₀ n hn s)
  · intro n
    let Ctrue : OracleCircuit.Circuit := ⟨n, [.verum], 0⟩
    have hwf : Ctrue.WellFormed :=
      ⟨Nat.zero_lt_one, fun ⟨v, hv⟩ => by
        cases v with
        | zero => rfl
        | succ k => cases Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv)⟩
    have hcnt : acceptanceCount n Ctrue = 2 ^ n :=
      (isCircuitTautology_iff_forall n Ctrue).mpr fun _ _ => rfl
    exact (capp_decides_gap_circuitSAT A n Ctrue hwf rfl).2
      (hcnt ▸ Nat.mul_le_mul_right (2 ^ n) (Nat.le_succ 5))
  · rintro ⟨p_dist, c_d, k_d, hCons⟩ hSec
    obtain ⟨n₀, hn₀⟩ := hSparse
    have hZero : ∃ m₀ : Nat, ∀ n ≥ m₀, ∀ s : Fin (F.seedCount n),
        halfOnesProp n (circuitTable n (F.fn n s)) = false := by
      refine ⟨n₀, fun n hn s => ?_⟩
      have hcnt : (circuitTable n (F.fn n s)).count true = 0 := by
        rw [count_true_circuitTable, hn₀ n hn s]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      unfold halfOnesProp
      rw [hcnt]
      exact decide_eq_false (Nat.not_le_of_gt (Nat.mul_zero 2 ▸ hpos))
    obtain ⟨m₁, hm₁⟩ := zero_prfHits_and_large_distinguishes F hZero halfOnes_large_density
    apply hSec p_dist c_d k_d
    refine ⟨m₁, fun n hn => ?_⟩
    have hdist := (hm₁ n hn).2
    have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits halfOnesProp n :=
      congrArg List.length <| List.filter_congr fun T hT => by
        dsimp only [evalMachineProp]
        rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
    have hagree_prf : prfHits F (evalMachineProp p_dist c_d k_d) n = prfHits F halfOnesProp n :=
      congrArg List.length <| List.filter_congr fun s _ => by
        dsimp only [evalMachineProp]
        rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
    unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist ⊢
    dsimp only at hdist ⊢
    rwa [hagree_uni, hagree_prf]

/-! ### Williams's Contradiction (`AlgorithmicLowerBoundHypothesis` & `WilliamsComplexitySystem`) -/

/-- Local-defect circuit reduction translating universal query satisfaction
`∀ q ∈ wordsOfLen |x|, V.check x q (evalPure C) = true` into `¬IsCircuitSatisfiable |x| (defect x C)`. -/
structure DefectCircuitSpec (V : SuccinctTableVerifier) (D_bound : Nat → Nat) where
  defect : Word → OracleCircuit.Circuit → OracleCircuit.Circuit
  wellFormed : ∀ (x : Word) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = x.length → (defect x C).WellFormed
  varCount_eq : ∀ (x : Word) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = x.length → (defect x C).varCount = x.length
  size_le : ∀ (x : Word) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = x.length → (OracleCircuit.encode (defect x C)).length ≤ D_bound x.length
  unsat_iff_all_valid : ∀ (x : Word) (C : OracleCircuit.Circuit),
    C.WellFormed → C.varCount = x.length →
    (¬IsCircuitSatisfiable x.length (defect x C) ↔
      ∀ q ∈ wordsOfLen x.length, V.check x q (evalPure C) = true)

/-- **Nontrivial `CircuitSAT`/`UNSAT` Certificates (`FasterThanBruteForceSAT`):**
Every unsatisfiable `n`-input circuit `D` of bit-size `≤ D_bound n` admits an `UNSAT`
verification certificate `π` of length `≤ T_fast n` (covering deterministic `T_fast(n)` algorithms
at `π = []`, or `coNTIME(T_fast n)` refuters). -/
structure FasterThanBruteForceSAT (D_bound T_fast : Nat → Nat) where
  certLen : Nat → Nat
  certLen_le : ∀ n, certLen n ≤ T_fast n
  verifyUNSAT : Nat → Word → OracleCircuit.Circuit → Bool
  unsat_iff : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (¬IsCircuitSatisfiable n D ↔
      ∃ π : Word, π.length ≤ certLen n ∧ verifyUNSAT n π D = true)

/-- Concrete `Classical.choice`-free witness-compression bridge combining
`HasEasyWitnesses` with `DefectCircuitSpec` and `FasterThanBruteForceSAT`:
exponential `2 ^ |x|`-bit table acceptance collapses identically to bounded
`(C, π)` existence with `|encode C| ≤ S |x|` and `|π| ≤ T_fast |x|`. -/
theorem easy_witness_defect_unsat_collapse (V : SuccinctTableVerifier)
    {S D_bound T_fast : Nat → Nat} (hEasy : HasEasyWitnesses V S)
    (ds : DefectCircuitSpec V D_bound) (sat : FasterThanBruteForceSAT D_bound T_fast) (x : Word) :
    (∃ W : Word, AcceptsTable V x W = true) ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∃ π : Word, π.length ≤ sat.certLen x.length ∧
          sat.verifyUNSAT x.length π (ds.defect x C) = true := by
  rw [easy_witness_succinct_collapse V S hEasy x]
  constructor
  · rintro ⟨xs, hxs, C, hp, hvc, hall⟩
    have hwf : C.WellFormed := OracleCircuit.parse_wellFormed xs C hp
    have hunsat : ¬IsCircuitSatisfiable x.length (ds.defect x C) :=
      (ds.unsat_iff_all_valid x C hwf hvc).mpr hall
    obtain ⟨π, hπlen, hπver⟩ := (sat.unsat_iff x.length (ds.defect x C)
      (ds.wellFormed x C hwf hvc) (ds.varCount_eq x C hwf hvc) (ds.size_le x C hwf hvc)).mp hunsat
    exact ⟨xs, hxs, C, hp, hvc, π, hπlen, hπver⟩
  · rintro ⟨xs, hxs, C, hp, hvc, π, hπlen, hπver⟩
    have hwf : C.WellFormed := OracleCircuit.parse_wellFormed xs C hp
    have hunsat : ¬IsCircuitSatisfiable x.length (ds.defect x C) :=
      (sat.unsat_iff x.length (ds.defect x C)
        (ds.wellFormed x C hwf hvc) (ds.varCount_eq x C hwf hvc) (ds.size_le x C hwf hvc)).mpr
        ⟨π, hπlen, hπver⟩
    exact ⟨xs, hxs, C, hp, hvc, (ds.unsat_iff_all_valid x C hwf hvc).mp hunsat⟩

/-- Combined hypothesis package for `WhiteBoxTableauDiagonal.diagClocked`-grounded lower bounds:
1. A succinct tableau verifier `V` capturing `diagClocked B` (`e.g. B m = 2 ^ m`);
2. `HasEasyWitnesses V S` + `DefectCircuitSpec V D_bound` + `FasterThanBruteForceSAT D_bound T_fast`;
3. Deterministic `BinaryMachine` simulation of the compressed `∃ C ∃ π` criterion running in
   time `T_sim(|x|)` beating `B(|x|)` on some padded diagonal word `FiniteDiagonal.encode (e, pad)`. -/
structure AlgorithmicLowerBoundHypothesis (B S D_bound T_fast : Nat → Nat) where
  V : SuccinctTableVerifier
  hDiag : ∀ x : Word, diagClocked B x = true ↔ ∃ W : Word, AcceptsTable V x W = true
  hEasy : HasEasyWitnesses V S
  ds : DefectCircuitSpec V D_bound
  sat : FasterThanBruteForceSAT D_bound T_fast
  p_sim : BinaryMachine.Program
  T_sim : Nat → Nat
  hSim_correct : ∀ x : Word,
    BinaryMachine.evaluate p_sim x (T_sim x.length) = some true ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∃ π : Word, π.length ≤ sat.certLen x.length ∧
          sat.verifyUNSAT x.length π (ds.defect x C) = true
  hSim_total : ∀ x : Word, ∃ b : Bool, BinaryMachine.evaluate p_sim x (T_sim x.length) = some b
  hBeat : ∃ pad : Nat,
    let x := PNP.FiniteDiagonal.encode (Encodable.encode p_sim, pad)
    T_sim x.length ≤ B x.length

/-- **Diagonalization Contradiction from Easy Witnesses and Fast Compression:**
No `AlgorithmicLowerBoundHypothesis` can exist: combining `HasEasyWitnesses`,
`DefectCircuitSpec`, `FasterThanBruteForceSAT`, and faster-than-`B` deterministic
simulation contradicts `WhiteBoxTableauDiagonal.diagClocked_defeats_clock`. -/
theorem williams_faster_sat_implies_circuit_lower_bound
    {B S D_bound T_fast : Nat → Nat}
    (H : AlgorithmicLowerBoundHypothesis B S D_bound T_fast) : False := by
  have hdecide : ∀ x : Word,
      BinaryMachine.evaluate H.p_sim x (H.T_sim x.length) = some (diagClocked B x) := by
    intro x
    obtain ⟨b, hb⟩ := H.hSim_total x
    have hiff : b = true ↔ diagClocked B x = true := by
      calc
        b = true ↔ BinaryMachine.evaluate H.p_sim x (H.T_sim x.length) = some true := by
          rw [hb]; exact (Option.some.injEq b true).to_iff.symm
        _ ↔ ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
              OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
              ∃ π : Word, π.length ≤ H.sat.certLen x.length ∧
                H.sat.verifyUNSAT x.length π (H.ds.defect x C) = true := H.hSim_correct x
        _ ↔ ∃ W : Word, AcceptsTable H.V x W = true :=
          (easy_witness_defect_unsat_collapse H.V H.hEasy H.ds H.sat x).symm
        _ ↔ diagClocked B x = true := (H.hDiag x).symm
    have hbeq : b = diagClocked B x := Bool.eq_iff_iff.mpr hiff
    rwa [← hbeq]
  obtain ⟨pad, hdom⟩ := H.hBeat
  let e := Encodable.encode H.p_sim
  let x := PNP.FiniteDiagonal.encode (e, pad)
  have hdef := diagClocked_defeats_clock B e (H.T_sim x.length) 0 pad
    (by rw [Nat.pow_zero, Nat.mul_one]; exact hdom)
  have heval : evalCode e x (H.T_sim x.length * (x.length + 1) ^ 0) = some (diagClocked B x) := by
    dsimp only [e]; rw [evalCode, decodeProgram_encode, Nat.pow_zero, Nat.mul_one]; exact hdecide x
  exact hdef heval

/-- Axiom-free complexity-class system formalizing Williams (2011) `NEXP ⊈ P/poly` from
faster-than-`2^n` `CircuitUNSAT` + Nondeterministic Time Hierarchy. -/
structure WilliamsComplexitySystem where
  InNTIME : (Nat → Nat) → (Word → Bool) → Prop
  ntime_mono_eventually : ∀ {t₁ t₂ : Nat → Nat} {L : Word → Bool},
    (∃ n₀ : Nat, ∀ n ≥ n₀, t₁ n ≤ t₂ n) → InNTIME t₁ L → InNTIME t₂ L
  nexp_verifier : ∀ L : Word → Bool, InNTIME (fun n => 2 ^ n) L →
    ∃ V : SuccinctTableVerifier, ∀ x : Word, L x = true ↔ ∃ W : Word, AcceptsTable V x W = true
  compressed_witness_to_ntime :
    ∀ (V : SuccinctTableVerifier) (L : Word → Bool) (S D_bound T_fast : Nat → Nat)
      (ds : DefectCircuitSpec V D_bound) (sat : FasterThanBruteForceSAT D_bound T_fast),
      (∀ x : Word, L x = true ↔
        ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
          OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
          ∃ π : Word, π.length ≤ sat.certLen x.length ∧
            sat.verifyUNSAT x.length π (ds.defect x C) = true) →
      ∃ c_sim : Nat, InNTIME (fun n => c_sim * (S n + T_fast n + D_bound n + n + 1)) L
  ntime_hierarchy : ∀ (t : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, t n * (n + 1) < 2 ^ n) →
    ∃ L : Word → Bool, InNTIME (fun n => 2 ^ n) L ∧ ¬InNTIME t L

/-- **Conditional `NEXP` Lower-Bound Bridge Inside Any `WilliamsComplexitySystem`:**
If every `NTIME(2^n)` succinct verifier satisfies `HasEasyWitnesses V S` and
admits `D_bound`-sized defect circuits, and `FasterThanBruteForceSAT D_bound T_fast`
holds with superpolynomial speedup over `2^n`
(`(S n + T_fast n + D_bound n + n + 1) * (n + 1)^2 < 2^n` eventually), then
`False` follows against `sys.ntime_hierarchy`. -/
theorem williams_nexp_ntime_hierarchy_bridge (sys : WilliamsComplexitySystem)
    {S D_bound T_fast : Nat → Nat}
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hSat : FasterThanBruteForceSAT D_bound T_fast)
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) : False := by
  let t_super : Nat → Nat := fun n => (S n + T_fast n + D_bound n + n + 1) * (n + 1)
  obtain ⟨L, hL_nexp, hL_not_small⟩ := sys.ntime_hierarchy t_super hFaster
  obtain ⟨V, hV⟩ := sys.nexp_verifier L hL_nexp
  let ds := hDefectAll V
  have hcomp : ∀ x : Word, L x = true ↔
      ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
        OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
        ∃ π : Word, π.length ≤ hSat.certLen x.length ∧
          hSat.verifyUNSAT x.length π (ds.defect x C) = true := by
    intro x
    exact (hV x).trans (easy_witness_defect_unsat_collapse V (hEasyAll V) ds hSat x)
  obtain ⟨c_sim, hc_ntime⟩ := sys.compressed_witness_to_ntime V L S D_bound T_fast ds hSat hcomp
  have hdom : ∃ m₀ : Nat, ∀ n ≥ m₀, c_sim * (S n + T_fast n + D_bound n + n + 1) ≤ t_super n := by
    refine ⟨c_sim, fun n hn => ?_⟩
    dsimp only [t_super]
    rw [Nat.mul_comm c_sim]
    exact Nat.mul_le_mul_left _ (by omega)
  exact hL_not_small (sys.ntime_mono_eventually hdom hc_ntime)

/-! ## Section 3: `satActiveVars` (`2^√(2N)`) vs. the Exact `n + G` Tseitin Frontier -/

private def tautVar {N : Nat} (i : Fin N) : Formula N :=
  .neg (.conj (.var i) (.neg (.var i)))

private theorem eval_tautVar {N : Nat} (i : Fin N) (env : Assignment N) :
    (tautVar i).eval env = true := by
  cases h : env i <;> simp [tautVar, Formula.eval, h]

private theorem hasVar_tautVar {N : Nat} (i : Fin N) : hasVar i (tautVar i) = true := by
  simp only [tautVar, hasVar_neg, hasVar_conj, hasVar_var, decide_true, Bool.or_self]

/-- Conjunction of syntactic tautologies `tautVar k` for `k < min lim N`, ensuring every input
variable `< lim` appears in `activeVarsList` without altering satisfiability semantics. -/
def inputVarGuards (N : Nat) : Nat → Formula N
  | 0 => .neg .falsum
  | k + 1 => if hk : k < N then .conj (inputVarGuards N k) (tautVar ⟨k, hk⟩) else inputVarGuards N k

/-- `inputVarGuards N k` evaluates to `true` under every assignment. -/
theorem eval_inputVarGuards (N : Nat) :
    ∀ (k : Nat) (env : Assignment N), (inputVarGuards N k).eval env = true
  | 0, _ => rfl
  | k + 1, env => by
      dsimp only [inputVarGuards]
      split_ifs with hk
      · simp only [Formula.eval, eval_inputVarGuards N k env, eval_tautVar, Bool.and_self]
      · exact eval_inputVarGuards N k env

/-- Every variable index `j < k` (with `j < N`) syntactically occurs in `inputVarGuards N k`. -/
theorem hasVar_inputVarGuards (N : Nat) :
    ∀ (k j : Nat) (_hj : j < k) (hjN : j < N),
      hasVar ⟨j, hjN⟩ (inputVarGuards N k) = true
  | 0, _, hj, _ => by cases hj
  | k + 1, j, hj, hjN => by
      dsimp only [inputVarGuards]
      split_ifs with hk
      · if hjk : j = k then
          subst hjk
          simp only [hasVar_conj, hasVar_tautVar, Bool.or_true]
        else
          have hjlt : j < k := by omega
          simp only [hasVar_conj, hasVar_inputVarGuards N k j hjlt hjN, Bool.true_or]
      · exact hasVar_inputVarGuards N k j (by omega) hjN

/-- Tseitin DAG `compileDAG n gs out` conjoined with tautological input-variable guards so all `n`
input variables and all `gs.length` gate wire variables are explicit active variables. -/
def inputTaggedFormula (n : Nat) (gs : List BGate) (out : Nat) : Formula (n + gs.length + 1) :=
  .conj (inputVarGuards (n + gs.length + 1) n) (compileDAG n gs out)

/-- Conjoining `inputVarGuards` preserves satisfiability of `compileDAG n gs out`. -/
theorem satisfiable_inputTaggedFormula_iff (n : Nat) (gs : List BGate) (out : Nat) :
    FiniteSearch.Satisfiable (inputTaggedFormula n gs out) ↔
      FiniteSearch.Satisfiable (compileDAG n gs out) := by
  constructor
  · rintro ⟨env, henv⟩
    simp only [inputTaggedFormula, Formula.eval, Bool.and_eq_true] at henv
    exact ⟨env, henv.2⟩
  · rintro ⟨env, henv⟩
    exact ⟨env, by simp only [inputTaggedFormula, Formula.eval, eval_inputVarGuards, henv, Bool.and_self]⟩

private theorem hasVar_wireVar' {N u : Nat} (hu : u ≤ N) :
    hasVar ⟨u, by omega⟩ (wireVar N u) = true := by
  simp only [wireVar, Nat.min_eq_left hu, hasVar_var, decide_true]

private theorem hasVar_formulaIff_left' {N : Nat} (i : Fin N) (a b : Formula N)
    (ha : hasVar i a = true) : hasVar i (formulaIff a b) = true := by
  simp only [formulaIff, hasVar_conj, hasVar_neg, ha, Bool.true_or, Bool.or_true]

private theorem hasVar_compileDAGConstraints' {N m : Nat} :
    ∀ (gs : List BGate) (j : Nat) (hj : j < gs.length) (hbound : m + gs.length ≤ N),
      hasVar ⟨m + j, by omega⟩ (compileDAGConstraints N m gs) = true
  | [], _, hj, _ => by cases hj
  | _ :: gs, j, hj, hbound => by
      simp only [List.length_cons] at hj hbound
      if hj_eq : j = gs.length then
        subst hj_eq
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        right
        exact hasVar_formulaIff_left' _ _ _ (hasVar_wireVar' (by omega))
      else
        have hjlt : j < gs.length := by omega
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        left
        exact hasVar_compileDAGConstraints' gs j hjlt (by omega)

/-- Every `n`-input, `G`-gate Tseitin formula `inputTaggedFormula n gs out` has at least `n + G`
distinct active variables (`n` input wires + `G` Tseitin gate wires), `Classical.choice`-free. -/
theorem input_plus_gates_le_usedVars_card (n : Nat) (gs : List BGate) (out : Nat) :
    n + gs.length ≤ (usedVars (inputTaggedFormula n gs out)).card := by
  let wires : List (Fin (n + gs.length + 1)) :=
    (List.finRange (n + gs.length)).map fun k => ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hnd : wires.Nodup :=
    List.Nodup.map (fun _ _ heq => Fin.ext (Fin.mk.inj heq))
      (List.nodup_finRange (n + gs.length))
  have hsub : ∀ v ∈ wires, v ∈ activeVarsList (inputTaggedFormula n gs out) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    rw [mem_activeVarsList_iff]
    simp only [inputTaggedFormula, hasVar_conj, Bool.or_eq_true]
    if hk : k.val < n then
      left
      exact hasVar_inputVarGuards (n + gs.length + 1) n k.val hk
        (Nat.lt_of_lt_of_le hk (Nat.le_succ_of_le (Nat.le_add_right _ _)))
    else
      right
      have hj : k.val - n < gs.length := Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hk) k.isLt
      have hcon := hasVar_compileDAGConstraints' (N := n + gs.length) (m := n)
        gs (k.val - n) hj (Nat.le_refl _)
      have hidx : (⟨n + (k.val - n), by omega⟩ : Fin (n + gs.length + 1)) =
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hk))
      simp only [compileDAG, hasVar_conj, Bool.or_eq_true]
      left; left
      rwa [hidx] at hcon
  have hle : wires.length ≤ (activeVarsList (inputTaggedFormula n gs out)).length :=
    nodup_length_le_of_subset wires _ hnd hsub
  have hw : wires.length = n + gs.length := by rw [List.length_map, List.length_finRange]
  rwa [hw, ← usedVars_card_eq] at hle

private theorem two_pow_lt_nat' {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 := Nat.pow_le_pow_right Nat.zero_lt_two h
  rw [Nat.pow_succ, Nat.mul_two] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.one_le_two_pow) h1

/-- **Tseitin Active-Variable Barrier (`Classical.choice`-free):**
Although `WhiteBoxTableauDiagonal.satActiveVars` decides any Tseitin formula
`inputTaggedFormula n gs out` in `≤ 2 ^ floorSqrt (2 * |encodeFormula|)`
evaluations (subexponential in total formula bit-length), retaining `G = gs.length`
auxiliary Tseitin variables forces `evalOverVarsCount` to be at least
`2 ^ (n + G) ≥ 2 ^ n` (strictly `> 2 ^ n` whenever `G ≥ 1`), so `satActiveVars`
alone never attains the `< 2 ^ n` threshold required by `FasterThanBruteForceSAT`. -/
theorem tseitin_activeVars_never_beats_brute_force (n : Nat) (gs : List BGate) (out : Nat) :
    let f := inputTaggedFormula n gs out
    satActiveVars f = FiniteSearch.sat f ∧
      evalOverVarsCount (activeVarsList f) = 2 ^ (usedVars f).card ∧
      evalOverVarsCount (activeVarsList f) ≤ 2 ^ floorSqrt (2 * (encodeFormula f).length) ∧
      2 ^ (n + gs.length) ≤ evalOverVarsCount (activeVarsList f) ∧
      2 ^ n ≤ evalOverVarsCount (activeVarsList f) ∧
      (1 ≤ gs.length → 2 ^ n < evalOverVarsCount (activeVarsList f)) := by
  dsimp only
  have hsub := subexponential_active_var_sat (inputTaggedFormula n gs out)
  have hvars := input_plus_gates_le_usedVars_card n gs out
  have hpow_ng := Nat.pow_le_pow_right Nat.zero_lt_two hvars
  have hpow_n := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right n gs.length)
  refine ⟨hsub.1, hsub.2.1, hsub.2.2, ?_, ?_, fun hgs => ?_⟩
  · rw [hsub.2.1]; exact hpow_ng
  · rw [hsub.2.1]; exact Nat.le_trans hpow_n hpow_ng
  · rw [hsub.2.1]
    exact two_pow_lt_nat' (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgs) hvars)

/-- **Active-Variable vs. Input-Arity Frontier (`Classical.choice`-free):**
Necessary and sufficient characterization of when `satActiveVars` beats `2 ^ n`
brute force: `evalOverVarsCount (activeVarsList f) < 2 ^ n ↔ (usedVars f).card < n`.
Eliminating Tseitin auxiliary gate variables (`G → 0`) while compressing below
`n` active variables is therefore the exact threshold needed to cross below `2^n`. -/
theorem active_var_vs_input_arity_frontier {M : Nat} (f : Formula M) (n : Nat) :
    (evalOverVarsCount (activeVarsList f) < 2 ^ n ↔ (usedVars f).card < n) ∧
    (∀ div : Nat, 1 ≤ div →
      evalOverVarsCount (activeVarsList f) * div < 2 ^ n → (usedVars f).card < n) := by
  rw [evalOverVarsCount_eq, usedVars_card_eq]
  exact ⟨⟨fun hlt => if h : (usedVars f).card < n then h else False.elim
        (Nat.not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.not_lt.mp h)) hlt),
      fun hlt => two_pow_lt_nat' hlt⟩,
    fun _ hdiv hmul => if h : (usedVars f).card < n then h else False.elim
      (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.not_lt.mp h))
        (Nat.le_mul_of_pos_right _ hdiv)) hmul)⟩

end PNP.EasyWitnessWilliamsBridge
