/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekPseudoSurjectiveCore
import PNP.ProofComplexityGeneratorsCore
import PNP.APC1WitnessingCore

/-!
# Krajíček's `dWPHP` Student–Teacher Engine: Circuit Games, `APC₁` Witnessing, and `ttGen`

This module connects the abstract Student–Teacher game of `KrajicekPseudoSurjectiveCore` with
three concrete settings from Jan Krajíček, *Dual weak pigeonhole principle, pseudo-surjective
functions, and provability of circuit lower bounds*, *J. Symbolic Logic* 69(1):265–286 (2004):

1. **Circuit generators and the KPT game (`circGen`, `kptWins_iff_winsIn`):** a multi-output
   circuit `G` computes the bit generator `circGen G`. The Herbrand-style winning condition
   `KPTWins` of a history strategy and the propositional game formulas `gameCNF` of circuit
   Students are exactly the tree game `WinsIn` (`gameCNF_unsat_iff_winsIn`), and `τ`-tautologies
   are exactly the non-outputs of `circGen G` (`isAvoidSolution_iff_nonOutput`).
2. **Student–Teacher witnessing for `APC₁ = PV₁ + dWPHP(PV₁)`
   (`krajicek_dwphp_kpt_witnessing`):** from every `APC₁` witnessing proof of a `Σ₁ᵇ` search
   problem we extract an adaptive `PV₁` query tree with at most `dwphpDepth` dual weak pigeonhole
   queries in which every query is resolved by a Student–Teacher game (`STEval`); every such run
   outputs a solution, and such runs exist on every input. Each `dWPHP` query `(a, f)` is the game
   for the generator `natGen a f : [0, a) → ℕ` with candidates below `2a` (`STWitness`), won in one
   round by a constant Student (`stWitness_exists`) and soundly answered by any winning Student
   (`stWitness_sound`, `stWitness_of_winsIn`).
3. **The truth-table generator (`ttGenBits`):** `ttGenBits k s` maps a size-`s` circuit
   description to its `2^k`-bit truth table. It stretches whenever descriptions are shorter than
   truth tables (`ttGenBits_card_lt`); its non-outputs are exactly the truth tables of circuit
   complexity greater than `s` (`nonOutput_ttGenBits_iff_hard`); a `k`-round Student against it
   yields an explicit list of at most `k` truth tables, one of which is hard
   (`stGame_ttGen_implies_hard_list`); conversely any hard truth table wins in one round
   (`hard_truth_table_wins_one_round`), and pseudo-surjectivity against constant Students drawn
   from a class `Q` is equivalent to `Q` containing no hard truth table
   (`isPseudoSurjective_ttGen_const_iff`).
4. **Reduction to one-bit stretch (`generator_reduces_to_one_bit_stretch`):** breaking the
   one-bit-stretch truncation of a circuit generator breaks the generator in the same number of
   rounds; `truthTable_generator_is_dwphp` packages `ttGenBits` as a stretching generator.

Scope note: the witnessing theorem is proved for the `APC1WitnessProof` calculus formalized in
`APC1WitnessingCore` (a syntactic presentation of `PV₁` sequents with `dWPHP` hypotheses), not for
an arbitrary first-order axiomatization of `APC₁`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekDWPHPStudentTeacherEngine

open PNP.KrajicekPseudoSurjectiveCore
open PNP.RangeAvoidanceAndNktAsymmetry (MultiOutputCircuit evalMulti evalMulti_length
  IsAvoidSolution IsStretchingGenerator universalTTGen universalTTGen_inLen
  universalTTGen_outputs_length genInLen)
open PNP.HardnessVsRandomnessNW (finVecToWord wordToFinVec finVecToWord_length
  wordToFinVec_finVecToWord finVecToWord_wordToFinVec)
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.APC1ApproxCounting
open PNP.APC1WitnessingCore

/-! ## Section 1: Circuit Generators -/

/-- The bit generator `{0,1}^{inLen} → {0,1}^{|outputs|}` computed by a multi-output circuit. -/
def circGen (G : MultiOutputCircuit) : (Fin G.inLen → Bool) → (Fin G.outputs.length → Bool) :=
  fun x => wordToFinVec G.outputs.length (evalMulti G (finVecToWord x))

/-- `circGen G v` equals the vector of an output-length word `w` iff `G` maps the word of `v`
to `w`. -/
theorem circGen_eq_iff (G : MultiOutputCircuit) (v : Fin G.inLen → Bool) {w : List Bool}
    (hw : w.length = G.outputs.length) :
    circGen G v = wordToFinVec G.outputs.length w ↔ evalMulti G (finVecToWord v) = w := by
  constructor
  · intro h
    have h' := congrArg finVecToWord h
    unfold circGen at h'
    rwa [finVecToWord_wordToFinVec (evalMulti_length G _), finVecToWord_wordToFinVec hw] at h'
  · intro h
    unfold circGen
    rw [h]

/-- Range membership for circuit generators is range membership for the word semantics. -/
theorem inRange_circGen_iff (G : MultiOutputCircuit) {w : List Bool}
    (hw : w.length = G.outputs.length) :
    InRange (circGen G) (wordToFinVec G.outputs.length w) ↔
      ∃ x : List Bool, x.length = G.inLen ∧ evalMulti G x = w := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨finVecToWord v, finVecToWord_length v, (circGen_eq_iff G v hw).mp hv⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨wordToFinVec G.inLen x, (circGen_eq_iff G _ hw).mpr ?_⟩
    rw [finVecToWord_wordToFinVec hx, he]

/-- **Range avoidance is non-output-hood (`isAvoidSolution_iff_nonOutput`):** an output-length
word `w` solves the `AVOID` instance `G` iff its vector is a non-output of `circGen G`. -/
theorem isAvoidSolution_iff_nonOutput (G : MultiOutputCircuit) {w : List Bool}
    (hw : w.length = G.outputs.length) :
    IsAvoidSolution G w ↔ ¬ InRange (circGen G) (wordToFinVec G.outputs.length w) := by
  rw [inRange_circGen_iff G hw]
  constructor
  · rintro ⟨_, h⟩ ⟨x, hx, he⟩
    exact h x hx he
  · intro h
    exact ⟨hw, fun x hx he => h ⟨x, hx, he⟩⟩

/-- **`τ`-tautologies of circuits are non-outputs:** for an output-length word `b`, the Frege
formula `τ(G)_b` is a tautology iff the vector of `b` is a non-output of `circGen G`. -/
theorem tauFormula_tautology_iff_nonOutput (G : MultiOutputCircuit) {b : List Bool}
    (hb : b.length = G.outputs.length) :
    ProofComplexityGenerators.FregeTautology (ProofComplexityGenerators.tauFormula G b) ↔
      ¬ InRange (circGen G) (wordToFinVec G.outputs.length b) := by
  rw [ProofComplexityGenerators.tauFormula_tautology_iff_avoid G hb,
    isAvoidSolution_iff_nonOutput G hb]

/-! ## Section 2: The Herbrand/KPT Game of Circuit Students -/

/-- The bit-vector history strategy induced by a word strategy `S`. -/
def historyStudent (G : MultiOutputCircuit) (S : List (List Bool) → List Bool) :
    List (Fin G.inLen → Bool) → (Fin G.outputs.length → Bool) :=
  fun h => wordToFinVec G.outputs.length (S (h.map finVecToWord))

/-- The Student tree induced by a word strategy `S` for `k` rounds. -/
def treeOfStrategy (G : MultiOutputCircuit) (S : List (List Bool) → List Bool) (k : Nat) :
    Student (Fin G.inLen → Bool) (Fin G.outputs.length → Bool) :=
  ofHistory (historyStudent G S) k []

/-- **Bridge to the KPT game (`kptWins_iff_winsIn`):** for a word strategy proposing candidates of
output length, the Herbrand-style condition `KPTWins` is exactly the tree game `WinsIn` of the
induced Student against `circGen G`. -/
theorem kptWins_iff_winsIn (G : MultiOutputCircuit) (k : Nat) (S : List (List Bool) → List Bool)
    (hS : ∀ pre, (S pre).length = G.outputs.length) :
    ProofComplexityGenerators.KPTWins G k S ↔ WinsIn (circGen G) k (treeOfStrategy G S k) := by
  unfold treeOfStrategy
  rw [winsIn_ofHistory_iff]
  simp only [List.nil_append]
  constructor
  · intro H vs hlen
    obtain ⟨i, hi, hne⟩ := H (vs.map finVecToWord) (by simp [hlen])
      (fun x hx => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        exact finVecToWord_length v)
    have hi' : i < vs.length := by omega
    refine ⟨i, hi', fun heq => hne ?_⟩
    have hget : (vs.map finVecToWord).getD i [] = finVecToWord vs[i] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi')]
      simp
    rw [hget, ← List.map_take]
    exact (circGen_eq_iff G vs[i] (hS _)).mp heq
  · intro H xs hlen hxs
    set vs : List (Fin G.inLen → Bool) := xs.map (wordToFinVec G.inLen) with hvs
    have hmap : vs.map finVecToWord = xs := by
      rw [hvs, List.map_map]
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left fun x hx => finVecToWord_wordToFinVec (hxs x hx)
    obtain ⟨i, hi, hne⟩ := H vs (by simp [hvs, hlen])
    have hi' : i < xs.length := by simpa [hvs] using hi
    refine ⟨i, by omega, fun heq => hne ?_⟩
    apply (circGen_eq_iff G _ (hS _)).mpr
    have hx : finVecToWord vs[i] = xs.getD i [] := by
      rw [List.getD_eq_getElem _ _ hi']
      simp only [hvs, List.getElem_map]
      exact finVecToWord_wordToFinVec (hxs _ (List.getElem_mem hi'))
    rw [hx, List.map_take, hmap]
    exact heq

/-- Circuit Students always propose candidates of output length. -/
theorem circuitStudent_candidate_length (G : MultiOutputCircuit)
    (St : ProofComplexityGenerators.Student) (pre : List (List Bool)) :
    (St.strategy G.inLen G.outputs.length pre).length = G.outputs.length :=
  ProofComplexityGenerators.Student.candidate_length St _ _ _

/-- **Circuit Students in the tree game:** a circuit Student wins the KPT game iff its induced tree
Student wins `WinsIn` against `circGen G`. -/
theorem kptWins_student_iff_winsIn (G : MultiOutputCircuit) (k : Nat)
    (St : ProofComplexityGenerators.Student) :
    ProofComplexityGenerators.KPTWins G k (St.strategy G.inLen G.outputs.length) ↔
      WinsIn (circGen G) k (treeOfStrategy G (St.strategy G.inLen G.outputs.length) k) :=
  kptWins_iff_winsIn G k _ (circuitStudent_candidate_length G St)

/-- **Game formulas and the tree game (`gameCNF_unsat_iff_winsIn`):** the propositional formula
"the Teacher refutes every candidate of `St` for `k` rounds" is unsatisfiable iff the tree Student
of `St` wins the `k`-round game against `circGen G`. -/
theorem gameCNF_unsat_iff_winsIn {N k : Nat} (G : MultiOutputCircuit)
    (St : ProofComplexityGenerators.Student) (hN : N = k * ProofComplexityGenerators.blockWidth G St) :
    (ProofComplexityGenerators.gameCNF N G St k).Unsatisfiable ↔
      WinsIn (circGen G) k (treeOfStrategy G (St.strategy G.inLen G.outputs.length) k) :=
  (ProofComplexityGenerators.gameCNF_unsat_iff_kptWins G St hN).trans
    (kptWins_student_iff_winsIn G k St)

/-! ## Section 3: Student–Teacher Witnessing for `APC₁` -/

/-- The generator of a `dWPHP` query `(a, f)`: the map `x ↦ f x` on the seeds `x < a`. -/
def natGen (a : Nat) (f : Nat → Nat) : Fin a → Nat := fun x => f x.val

/-- All candidates proposed by the Student are below `b`. -/
def QueriesBelow {α : Type} (b : Nat) : Student α Nat → Prop
  | .giveUp => True
  | .query y next => y < b ∧ ∀ x, QueriesBelow b (next x)

/-- Every teacher-consistent candidate of a Student with candidates below `b` is below `b`. -/
theorem consistentQuery_lt {α : Type} {g : α → Nat} {b y : Nat} {S : Student α Nat}
    (hS : QueriesBelow b S) (hq : ConsistentQuery g S y) : y < b := by
  induction hq with
  | here y next => exact hS.1
  | there a _ _ ih => exact ih (hS.2 a)

/-- **Student–Teacher answer to a `dWPHP` query (`STWitness`):** `y` is a teacher-consistent
non-output found by a Student with candidates below `b` that wins the `k`-round game for
`natGen a f`. -/
def STWitness (f : Nat → Nat) (a b k y : Nat) : Prop :=
  ∃ S : Student (Fin a) Nat, WinsIn (natGen a f) k S ∧ QueriesBelow b S ∧
    ConsistentQuery (natGen a f) S y ∧ ¬ InRange (natGen a f) y

/-- **Soundness:** every Student–Teacher answer is a genuine `dWPHP` witness. -/
theorem stWitness_sound {f : Nat → Nat} {a b k y : Nat} (h : STWitness f a b k y) :
    DWPHPWitness f a b y := by
  obtain ⟨_, _, hbelow, hq, hnr⟩ := h
  exact ⟨consistentQuery_lt hbelow hq, fun x hx hfx => hnr ⟨⟨x, hx⟩, hfx⟩⟩

/-- **Any winning Student answers the query:** a Student with candidates below `b` that wins the
game for `natGen a f` produces a Student–Teacher answer. -/
theorem stWitness_of_winsIn {f : Nat → Nat} {a b k : Nat} {S : Student (Fin a) Nat}
    (hw : WinsIn (natGen a f) k S) (hS : QueriesBelow b S) : ∃ y, STWitness f a b k y := by
  obtain ⟨y, hq, hnr⟩ := exists_nonOutput_consistentQuery (natGen a f) k S hw
  exact ⟨y, S, hw, hS, hq, hnr⟩

/-- **Existence:** for `a < b` a constant Student wins the game for `natGen a f` with a candidate
below `b`, so every `dWPHP` query has a Student–Teacher answer for every positive number of
rounds. -/
theorem stWitness_exists (f : Nat → Nat) {a b : Nat} (hab : a < b) (k : Nat) :
    ∃ y, STWitness f a b (k + 1) y := by
  obtain ⟨y, hyb, hav⟩ := dwphp_witness_exists a f b hab
  have hnr : ¬ InRange (natGen a f) y := fun ⟨x, hx⟩ => hav x.val x.isLt hx
  exact ⟨y, constStudent y, (winsIn_const_iff _ k y).mpr hnr, ⟨hyb, fun _ => trivial⟩,
    .here y _, hnr⟩

/-- **Student–Teacher evaluation of `dWPHP` query trees (`STEval`):** the relational semantics of
`DWPHPQueryTree` in which every positive `dWPHP` query `(a, f)` is answered by a Student–Teacher
answer for `natGen a f` with candidates below `2a`, obtained from a `k`-round game. -/
inductive STEval (k : Nat) : {ctx : Nat} → DWPHPQueryTree ctx → (Fin ctx → Nat) → Nat → Prop
  | leaf {ctx : Nat} (out : PV1Term false ctx) (ρ : Fin ctx → Nat) :
      STEval k (.leaf out) ρ (evalTermPure ρ out)
  | branchTrue {ctx : Nat} {c : PV1SharpFormula ctx} {t e : DWPHPQueryTree ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = true → STEval k t ρ y → STEval k (.branch c t e) ρ y
  | branchFalse {ctx : Nat} {c : PV1SharpFormula ctx} {t e : DWPHPQueryTree ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = false → STEval k e ρ y → STEval k (.branch c t e) ρ y
  | askZero {ctx : Nat} {a : PV1Term false ctx} {f : PV1Term false (ctx + 1)}
      {cont : DWPHPQueryTree (ctx + 1)} {ρ : Fin ctx → Nat} {z : Nat} :
      evalTermPure ρ a = 0 → STEval k cont (consEnv 0 ρ) z → STEval k (.askDWPHP a f cont) ρ z
  | askPos {ctx : Nat} {a : PV1Term false ctx} {f : PV1Term false (ctx + 1)}
      {cont : DWPHPQueryTree (ctx + 1)} {ρ : Fin ctx → Nat} {y z : Nat} :
      0 < evalTermPure ρ a →
      STWitness (fun x => evalTermPure (consEnv x ρ) f) (evalTermPure ρ a)
        (2 * evalTermPure ρ a) k y →
      STEval k cont (consEnv y ρ) z → STEval k (.askDWPHP a f cont) ρ z

/-- **Soundness of Student–Teacher evaluation:** every `STEval` run is a run of the oracle
semantics `RelEval`. -/
theorem stEval_relEval {k : Nat} :
    ∀ {ctx : Nat} {T : DWPHPQueryTree ctx} {ρ : Fin ctx → Nat} {y : Nat},
      STEval k T ρ y → T.RelEval ρ y := by
  intro ctx T ρ y h
  induction h with
  | leaf out ρ => exact .leaf out ρ
  | branchTrue hc _ ih => exact .branchTrue hc ih
  | branchFalse hc _ ih => exact .branchFalse hc ih
  | askZero ha _ ih => exact .askZero ha ih
  | askPos ha hw _ ih => exact .askPos ha (stWitness_sound hw) ih

/-- **Totality of Student–Teacher evaluation:** for every positive number of rounds, every query
tree has an `STEval` run on every input. -/
theorem stEval_total (k : Nat) :
    ∀ {ctx : Nat} (T : DWPHPQueryTree ctx) (ρ : Fin ctx → Nat), ∃ y, STEval (k + 1) T ρ y
  | _, .leaf out, ρ => ⟨evalTermPure ρ out, .leaf out ρ⟩
  | _, .branch c t e, ρ => by
      cases hc : evalSharp ρ c with
      | true =>
          obtain ⟨y, hy⟩ := stEval_total k t ρ
          exact ⟨y, .branchTrue hc hy⟩
      | false =>
          obtain ⟨y, hy⟩ := stEval_total k e ρ
          exact ⟨y, .branchFalse hc hy⟩
  | _, .askDWPHP a f cont, ρ => by
      cases ha : evalTermPure ρ a with
      | zero =>
          obtain ⟨z, hz⟩ := stEval_total k cont (consEnv 0 ρ)
          exact ⟨z, .askZero ha hz⟩
      | succ m =>
          obtain ⟨y, hy⟩ := stWitness_exists (fun x => evalTermPure (consEnv x ρ) f)
            (a := evalTermPure ρ a) (b := 2 * evalTermPure ρ a) (by omega) k
          obtain ⟨z, hz⟩ := stEval_total k cont (consEnv y ρ)
          exact ⟨z, .askPos (by omega) hy hz⟩

/-- **Krajíček's Student–Teacher witnessing theorem for `dWPHP`
(`krajicek_dwphp_kpt_witnessing`):** from every `APC₁` witnessing proof `π` of a `Σ₁ᵇ` search
problem `R` we obtain a `PV₁` query tree `T` with at most `π.dwphpDepth` dual weak pigeonhole
queries such that, for every positive number of rounds, (a) every run in which each query is
resolved by a Student–Teacher game outputs a solution of `R`, and (b) such runs exist on every
input. -/
theorem krajicek_dwphp_kpt_witnessing {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : APC1WitnessProof [] [R.toSigma1b] []) (k : Nat) :
    ∃ T : DWPHPQueryTree ctx, T.maxQueries ≤ π.dwphpDepth ∧
      (∀ (ρ : Fin ctx → Nat) (y : Nat), STEval (k + 1) T ρ y → R.IsSolution ρ y) ∧
      (∀ ρ : Fin ctx → Nat, ∃ y, STEval (k + 1) T ρ y) := by
  obtain ⟨T, hq, hsol⟩ := apc1_sigma1b_witnessed_by_dwphp R π
  exact ⟨T, hq, fun ρ y h => hsol ρ y (stEval_relEval h), fun ρ => stEval_total k T ρ⟩

/-! ## Section 4: The Truth-Table Generator -/

/-- **The truth-table generator `ttGenBits k s`:** the bit generator of the universal circuit
mapping the description of a circuit with at most `s` gates on `k` inputs to its truth table. -/
def ttGenBits (k s : Nat) :
    (Fin (universalTTGen k s).inLen → Bool) → (Fin (universalTTGen k s).outputs.length → Bool) :=
  circGen (universalTTGen k s)

/-- `ttGenBits k s` maps `genInLen k s` description bits to `2^k` truth-table bits. -/
theorem ttGenBits_card (k s : Nat) :
    Fintype.card (Fin (universalTTGen k s).inLen → Bool) = 2 ^ genInLen k s ∧
      Fintype.card (Fin (universalTTGen k s).outputs.length → Bool) = 2 ^ 2 ^ k := by
  rw [card_bits, card_bits, universalTTGen_inLen, universalTTGen_outputs_length]
  exact ⟨rfl, rfl⟩

/-- **`ttGenBits` stretches** whenever circuit descriptions are shorter than truth tables. -/
theorem ttGenBits_card_lt {k s : Nat} (hstretch : genInLen k s < 2 ^ k) :
    Fintype.card (Fin (universalTTGen k s).inLen → Bool) <
      Fintype.card (Fin (universalTTGen k s).outputs.length → Bool) := by
  rw [(ttGenBits_card k s).1, (ttGenBits_card k s).2]
  exact Nat.pow_lt_pow_right (by norm_num) hstretch

/-- **Non-outputs of the truth-table generator are hard truth tables
(`nonOutput_ttGenBits_iff_hard`):** a `2^k`-bit vector is a non-output of `ttGenBits k s` iff its
truth table has no circuit with at most `s` gates. -/
theorem nonOutput_ttGenBits_iff_hard {k s : Nat} (hs : 1 ≤ s)
    (v : Fin (universalTTGen k s).outputs.length → Bool) :
    ¬ InRange (ttGenBits k s) v ↔ ProofComplexityGenerators.HardTruthTable k s (finVecToWord v) := by
  have hlen : (finVecToWord v).length = (universalTTGen k s).outputs.length :=
    finVecToWord_length v
  have h := isAvoidSolution_iff_nonOutput (universalTTGen k s) hlen
  rw [wordToFinVec_finVecToWord] at h
  unfold ttGenBits
  rw [← h, AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table k s hs]
  constructor
  · exact fun h' => h'.2
  · intro h'
    refine ⟨?_, h'⟩
    rw [hlen, universalTTGen_outputs_length]

/-- A stretching truth-table generator has a hard truth table among its non-outputs. -/
theorem exists_hard_truth_table {k s : Nat} (hs : 1 ≤ s) (hstretch : genInLen k s < 2 ^ k) :
    ∃ v : Fin (universalTTGen k s).outputs.length → Bool,
      ProofComplexityGenerators.HardTruthTable k s (finVecToWord v) ∧
        (finVecToWord v).length = 2 ^ k := by
  obtain ⟨v, hv⟩ := exists_nonOutput (ttGenBits k s) (ttGenBits_card_lt hstretch)
  refine ⟨v, (nonOutput_ttGenBits_iff_hard hs v).mp hv, ?_⟩
  rw [finVecToWord_length, universalTTGen_outputs_length]

/-- **A Student against `ttGen` constructs a hard truth table
(`stGame_ttGen_implies_hard_list`):** if a Student wins `r` rounds against `ttGenBits k s`, then
against every honest Teacher it proposes an explicit list of at most `r` truth tables, at least one
of which has circuit complexity greater than `s`. -/
theorem stGame_ttGen_implies_hard_list {k s : Nat} (hs : 1 ≤ s) {r : Nat}
    {S : Student (Fin (universalTTGen k s).inLen → Bool)
      (Fin (universalTTGen k s).outputs.length → Bool)}
    (hw : WinsIn (ttGenBits k s) r S) (t : (Fin (universalTTGen k s).outputs.length → Bool) →
      (Fin (universalTTGen k s).inLen → Bool)) (ht : HonestTeacher (ttGenBits k s) t) :
    (play t r S).length ≤ r ∧
      ∃ v ∈ play t r S, ProofComplexityGenerators.HardTruthTable k s (finVecToWord v) := by
  refine ⟨play_length_le t r S, ?_⟩
  obtain ⟨v, hv, hnr⟩ := winsIn_play_has_nonOutput (ttGenBits k s) t ht r S hw
  exact ⟨v, hv, (nonOutput_ttGenBits_iff_hard hs v).mp hnr⟩

/-- The teacher-consistent form: a winning Student proposes a hard truth table on a branch where
all earlier candidates were answered by circuits computing them. -/
theorem stGame_ttGen_consistent_hard {k s : Nat} (hs : 1 ≤ s) {r : Nat}
    {S : Student (Fin (universalTTGen k s).inLen → Bool)
      (Fin (universalTTGen k s).outputs.length → Bool)}
    (hw : WinsIn (ttGenBits k s) r S) :
    ∃ v, ConsistentQuery (ttGenBits k s) S v ∧
      ProofComplexityGenerators.HardTruthTable k s (finVecToWord v) := by
  obtain ⟨v, hq, hnr⟩ := exists_nonOutput_consistentQuery (ttGenBits k s) r S hw
  exact ⟨v, hq, (nonOutput_ttGenBits_iff_hard hs v).mp hnr⟩

/-- **A hard truth table wins in one round (`hard_truth_table_wins_one_round`):** the constant
Student proposing a truth table of circuit complexity greater than `s` wins the `(r + 1)`-round
game against `ttGenBits k s`. -/
theorem hard_truth_table_wins_one_round {k s : Nat} (hs : 1 ≤ s) {f : List Bool}
    (hf : f.length = 2 ^ k) (hhard : ProofComplexityGenerators.HardTruthTable k s f) (r : Nat) :
    WinsIn (ttGenBits k s) (r + 1)
      (constStudent (wordToFinVec (universalTTGen k s).outputs.length f)) := by
  rw [winsIn_const_iff, nonOutput_ttGenBits_iff_hard hs,
    finVecToWord_wordToFinVec (by rw [hf, universalTTGen_outputs_length])]
  exact hhard

/-- **Pseudo-surjectivity of `ttGen` against constant Students
(`isPseudoSurjective_ttGen_const_iff`):** `ttGenBits k s` is pseudo-surjective for one round
against the constant Students proposing truth tables from a class `Q` iff no truth table in `Q`
has circuit complexity greater than `s`. -/
theorem isPseudoSurjective_ttGen_const_iff {k s : Nat} (hs : 1 ≤ s)
    (Q : (Fin (universalTTGen k s).outputs.length → Bool) → Prop) :
    IsPseudoSurjective (ttGenBits k s) (fun S => ∃ v, Q v ∧ S = constStudent v) 1 ↔
      ∀ v, Q v → ¬ ProofComplexityGenerators.HardTruthTable k s (finVecToWord v) := by
  constructor
  · intro h v hQ hhard
    apply h (constStudent v) ⟨v, hQ, rfl⟩
    rw [winsIn_const_iff, nonOutput_ttGenBits_iff_hard hs]
    exact hhard
  · rintro h S ⟨v, hQ, rfl⟩ hw
    rw [winsIn_const_iff, nonOutput_ttGenBits_iff_hard hs] at hw
    exact h v hQ hw

/-! ## Section 5: Reduction to One-Bit Stretch -/

/-- **The truth-table generator is a dual weak pigeonhole generator
(`truthTable_generator_is_dwphp`):** for a size function with descriptions shorter than truth
tables, every member of the family `ttGen s` is a stretching circuit map whose bit generator has
fewer seeds than outputs, and its non-outputs are exactly the hard truth tables. -/
theorem truthTable_generator_is_dwphp (s : Nat → Nat) (hs : ∀ k, 1 ≤ s k)
    (hstretch : ∀ k, genInLen k (s k) < 2 ^ k) (k : Nat) :
    IsStretchingGenerator ((ProofComplexityGenerators.ttGen s hstretch).circ k) ∧
      Fintype.card (Fin (universalTTGen k (s k)).inLen → Bool) <
        Fintype.card (Fin (universalTTGen k (s k)).outputs.length → Bool) ∧
      ∀ v, ¬ InRange (ttGenBits k (s k)) v ↔
        ProofComplexityGenerators.HardTruthTable k (s k) (finVecToWord v) :=
  ⟨(ProofComplexityGenerators.ttGen s hstretch).stretch k, ttGenBits_card_lt (hstretch k),
    fun v => nonOutput_ttGenBits_iff_hard (hs k) v⟩

/-- **Reduction to one-bit stretch (`generator_reduces_to_one_bit_stretch`):** for a circuit
generator with `inLen < |outputs|`, a Student breaking the truncation of `circGen G` to its first
`inLen + 1` output bits yields a Student breaking `circGen G` in the same number of rounds. -/
theorem generator_reduces_to_one_bit_stretch (G : MultiOutputCircuit)
    (hG : IsStretchingGenerator G) (k : Nat)
    (S : Student (Fin G.inLen → Bool) (Fin (G.inLen + 1) → Bool))
    (hw : WinsIn (truncate (Nat.succ_le_of_lt hG) ∘ circGen G) k S) :
    WinsIn (circGen G) k (mapQueries extendZero S) :=
  stGame_truncation_reduction (Nat.succ_le_of_lt hG) (circGen G) k S hw

end PNP.KrajicekDWPHPStudentTeacherEngine
