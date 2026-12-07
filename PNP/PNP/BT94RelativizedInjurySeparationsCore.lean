/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT94PriorityInjuryFrameworkCore

/-!
# Relativized Finite-Injury Separations and Coding Oracles (Buhrman–Torenvliet 1994, Core 2)

This module instantiates the concrete clocked oracle machine model and resource-bounded
finite-injury priority engine of `PNP.BT94PriorityInjuryFrameworkCore` to formalize two
flagship relativized separation and self-coding constructions from Harry Buhrman and Leen
Torenvliet (1994), *"On the cutting edge of relativization: The resource bounded injury method"*,
*ICALP '94*, LNCS **820**, pp. 263–273 (`doi:10.1007/3-540-58201-0_74`).

## Main Components

1. **Relativized Test & Coded Languages (`Section 1`):**
   Defines the unary diagonalization language `diagLang O ∈ NP^O`, the reduction-diagonalization
   witness language `witLang O ∈ NP^O`, and the two-half coded set `codedSet O ∈ NP^O`, proving
   that either positive disjunctive (`orCodingWitness`) or non-monotone parity (`xorCodingWitness`)
   global coding of `univNP O` makes `codedSet O` both `≤_{2-tt}^{p,O}`-complete and
   `≤_T^{p,O}`-complete for `NP^O`.

2. **Unified Finite-Injury Stage Construction (`Section 2`):**
   Constructs the stage-by-stage priority run `buildBT94Run mode` for `mode ∈ {.orCode, .xorCode}`
   interleaving:
   - Diagonalization half-stages `2 * s` where the highest-priority unsatisfied ready requirement
     `k ≤ s` fires (preempting and injuring all strictly lower-priority requirements `m > k`,
     recording its query footprint `Q_k`, length ceiling `bound`, and optional coding half-ban);
   - Global coding half-stages `2 * s + 1` encoding `univNP A_s u` for every `u ∈ {0,1}^s` into
     an unbanned half and unqueried witness slot `tagCode u b* w*` without disturbing any active
     restraint.
   Proves the cascading injury potential invariant (`acts ≤ 2^k`, `injuries ≤ 2^k - 1`), constructs
   the concrete `PriorityRun` instance, and applies `bt94_finite_injury_stabilization` and
   `bt94_limit_oracle_agrees_on_restraint`.

3. **Flagship Theorem 1 (`bt94_injury_oracle_p_neq_np_and_self_coding`, `Section 3`):**
   Constructs limit oracle `A*` simultaneously realizing:
   - Positive global `NP^{A*}` self-coding (`∀ u, univNP A* u = true ↔ orCodingWitness A* u = true`);
   - Strict separation `P^{A*} ⊊ NP^{A*}`;
   - A set `codedSet A* ∈ NP^{A*}` that is `≤_{2-tt}^{p,A*}`-complete and `≤_T^{p,A*}`-complete
     for `NP^{A*}` yet NOT `≤_m^{p,A*}`-complete;
   - Explicit cascading injury budget `injuries(k) ≤ 2^k - 1` and stabilization stages `s*(k)`.

4. **Flagship Theorem 2 (`bt94_injury_separates_adaptive_and_many_one_completeness`, `Section 4`):**
   Constructs limit oracle `B*` via parity (`xor`) coding and `1-tt` diagonalization, proving
   `P^{B*} ⊊ NP^{B*}` together with a set `codedSet B* ∈ NP^{B*}` that is `≤_{2-tt}^{p,B*}`-complete
   and `≤_T^{p,B*}`-complete for `NP^{B*}` yet neither `≤_{1-tt}^{p,B*}`-complete nor
   `≤_m^{p,B*}`-complete, under the same explicit finite-injury convergence guarantee.
-/

set_option autoImplicit false

namespace PNP.BT94

/-- Local non-deprecated positive `if`-reduction lemma. -/
private theorem ite_pos {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

/-- Local non-deprecated negative `if`-reduction lemma. -/
private theorem ite_neg {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-! ## Section 1: Relativized Test Languages, Coded Set & 2-TT Completeness Transfers -/

/-- Unary `NP^O` test language separating `P^O` from `NP^O`: accepts `1^n` iff some length-`n`
witness `w` satisfies `O (tagDiag w) = true`. -/
def diagLang (O : Word → Bool) (x : Word) : Bool :=
  if x = List.replicate x.length true then
    (allWordsOfLen x.length).any fun w => O (tagDiag w)
  else false

/-- Semantic characterization of `diagLang O` on unary inputs `1^n`. -/
theorem diagLang_unary_iff (O : Word → Bool) (n : Nat) :
    diagLang O (List.replicate n true) = true ↔
      ∃ w : Word, w.length = n ∧ O (tagDiag w) = true := by
  unfold diagLang
  simp only [List.length_replicate, ↓reduceIte, List.any_eq_true, mem_allWordsOfLen]

/-- `diagLang O` belongs to `NP^O` for every oracle `O`. -/
theorem diagLang_inNPRel (O : Word → Bool) : InNPRel O (diagLang O) := by
  refine ⟨.queryDiag, 3, 1, 1, 1, fun x => ?_⟩
  unfold diagLang
  by_cases hx : x = List.replicate x.length true
  · rw [ite_pos hx]
    simp only [List.any_eq_true, mem_allWordsOfLen]
    constructor
    · rintro ⟨w, hw, hO⟩
      refine ⟨w, by simp [polyBound]; omega, ?_⟩
      unfold evalProgOut; rw [evalProg]
      have hcond : x = List.replicate x.length true ∧ w.length = x.length := ⟨hx, hw⟩
      have hfuel : (tagDiag w).length + 1 ≤ polyBound 3 1 x.length := by
        simp [tagDiag_length, polyBound]; omega
      rw [ite_pos hcond, ite_pos hfuel]
      exact hO
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      by_cases hw : w.length = x.length
      · have hcond : x = List.replicate x.length true ∧ w.length = x.length := ⟨hx, hw⟩
        have hfuel : (tagDiag w).length + 1 ≤ polyBound 3 1 x.length := by
          simp [tagDiag_length, polyBound]; omega
        rw [ite_pos hcond, ite_pos hfuel] at hacc
        exact ⟨w, hw, hacc⟩
      · have hcond : ¬(x = List.replicate x.length true ∧ w.length = x.length) := fun h => hw h.2
        rw [ite_neg hcond] at hacc
        cases hacc
  · rw [ite_neg hx]
    constructor
    · intro h; cases h
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      have hcond : ¬(x = List.replicate x.length true ∧ w.length = x.length) := fun h => hx h.1
      rw [ite_neg hcond] at hacc
      cases hacc

/-- Unary `NP^O` witness language used to diagonalize `≤_m^{p,O}` and `≤_{1-tt}^{p,O}` reductions:
accepts `1^n` iff some length-`n` witness `w` satisfies `O (tagWit n w) = true`. -/
def witLang (O : Word → Bool) (x : Word) : Bool :=
  if x = List.replicate x.length true then
    (allWordsOfLen x.length).any fun w => O (tagWit x.length w)
  else false

/-- Semantic characterization of `witLang O` on unary inputs `1^n`. -/
theorem witLang_unary_iff (O : Word → Bool) (n : Nat) :
    witLang O (List.replicate n true) = true ↔
      ∃ w : Word, w.length = n ∧ O (tagWit n w) = true := by
  unfold witLang
  simp only [List.length_replicate, ↓reduceIte, List.any_eq_true, mem_allWordsOfLen]

/-- `witLang O` belongs to `NP^O` for every oracle `O`. -/
theorem witLang_inNPRel (O : Word → Bool) : InNPRel O (witLang O) := by
  refine ⟨.queryWit, 4, 1, 1, 1, fun x => ?_⟩
  unfold witLang
  by_cases hx : x = List.replicate x.length true
  · rw [ite_pos hx]
    simp only [List.any_eq_true, mem_allWordsOfLen]
    constructor
    · rintro ⟨w, hw, hO⟩
      refine ⟨w, by simp [polyBound]; omega, ?_⟩
      unfold evalProgOut; rw [evalProg]
      have hcond : x = List.replicate x.length true ∧ w.length = x.length := ⟨hx, hw⟩
      have hfuel : (tagWit x.length w).length + 1 ≤ polyBound 4 1 x.length := by
        simp [tagWit_length, polyBound]; omega
      rw [ite_pos hcond, ite_pos hfuel]
      exact hO
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      by_cases hw : w.length = x.length
      · have hcond : x = List.replicate x.length true ∧ w.length = x.length := ⟨hx, hw⟩
        have hfuel : (tagWit x.length w).length + 1 ≤ polyBound 4 1 x.length := by
          simp [tagWit_length, polyBound]; omega
        rw [ite_pos hcond, ite_pos hfuel] at hacc
        exact ⟨w, hw, hacc⟩
      · have hcond : ¬(x = List.replicate x.length true ∧ w.length = x.length) := fun h => hw h.2
        rw [ite_neg hcond] at hacc
        cases hacc
  · rw [ite_neg hx]
    constructor
    · intro h; cases h
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      have hcond : ¬(x = List.replicate x.length true ∧ w.length = x.length) := fun h => hx h.1
      rw [ite_neg hcond] at hacc
      cases hacc

/-- Two-half coded set `codedSet O ∈ NP^O`: accepts `pairBit u b = b :: u` iff there exists
a witness `w` of length `|u|` with `O (tagCode u b w) = true`. -/
def codedSet (O : Word → Bool) (x : Word) : Bool :=
  match unpairBit x with
  | none => false
  | some (u, b) => (allWordsOfLen u.length).any fun w => O (tagCode u b w)

/-- `codedSet O` rejects the empty word. -/
@[simp] theorem codedSet_nil (O : Word → Bool) : codedSet O [] = false := rfl

/-- Semantic characterization of `codedSet O` on `pairBit u b`. -/
theorem codedSet_pairBit_iff (O : Word → Bool) (u : Word) (b : Bool) :
    codedSet O (pairBit u b) = true ↔
      ∃ w : Word, w.length = u.length ∧ O (tagCode u b w) = true := by
  unfold codedSet
  simp only [unpairBit_pairBit, List.any_eq_true, mem_allWordsOfLen]

/-- `codedSet O` belongs to `NP^O` for every oracle `O`. -/
theorem codedSet_inNPRel (O : Word → Bool) : InNPRel O (codedSet O) := by
  refine ⟨.queryCoded, 4, 1, 1, 1, fun x => ?_⟩
  unfold codedSet
  cases hu : unpairBit x with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      simp [hu] at hacc
  | some p =>
    rcases p with ⟨u, b⟩
    have hxlen : x.length = u.length + 1 := by
      cases x with
      | nil => simp [unpairBit] at hu
      | cons hd tl =>
        simp only [unpairBit, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩
        simp
    simp only [List.any_eq_true, mem_allWordsOfLen]
    constructor
    · rintro ⟨w, hw, hO⟩
      refine ⟨w, by simp [polyBound]; omega, ?_⟩
      unfold evalProgOut; rw [evalProg]
      simp only [hu]
      have hfuel : (tagCode u b w).length + 1 ≤ polyBound 4 1 x.length := by
        simp [tagCode_length, polyBound]; omega
      rw [ite_pos hw, ite_pos hfuel]
      exact hO
    · rintro ⟨w, _, hacc⟩
      unfold evalProgOut at hacc; rw [evalProg] at hacc
      simp only [hu] at hacc
      by_cases hw : w.length = u.length
      · have hfuel : (tagCode u b w).length + 1 ≤ polyBound 4 1 x.length := by
          simp [tagCode_length, polyBound]; omega
        rw [ite_pos hw, ite_pos hfuel] at hacc
        exact ⟨w, hw, hacc⟩
      · rw [ite_neg hw] at hacc
        cases hacc

/-- Positive 2-disjunctive (`OR`) coding witness predicate on `codedSet O`. -/
def orCodingWitness (O : Word → Bool) (u : Word) : Bool :=
  codedSet O (pairBit u false) || codedSet O (pairBit u true)

/-- Non-monotone 2-parity (`XOR`) coding witness predicate on `codedSet O`. -/
def xorCodingWitness (O : Word → Bool) (u : Word) : Bool :=
  xor (codedSet O (pairBit u false)) (codedSet O (pairBit u true))

/-- Any oracle satisfying global positive `OR`-coding of `univNP` makes `codedSet O` both
`≤_{2-tt}^{p,O}`-complete and `≤_T^{p,O}`-complete for `NP^O`. -/
theorem codedSet_complete_of_orCoding {O : Word → Bool}
    (hcode : ∀ u : Word, univNP O u = orCodingWitness O u) :
    IsNPBoundedTTComplete O 2 (codedSet O) ∧ IsNPTuringComplete O (codedSet O) := by
  have h2 : IsNPBoundedTTComplete O 2 (codedSet O) := by
    refine ⟨codedSet_inNPRel O, fun L hL => ?_⟩
    rcases univNP_manyOne_hard O hL with ⟨t, c, k, ht⟩
    let qs : Fin 2 → OracleTransducer := fun i =>
      if i.val = 0 then .prependBit false t else .prependBit true t
    refine ⟨qs, fun ans => .constB (ans 0 || ans 1), c, k, fun x => ?_⟩
    have h0 : evalTransducerOut O (polyBound c k x.length) (qs 0) x =
        pairBit (evalTransducerOut O (polyBound c k x.length) t x) false := rfl
    have h1 : evalTransducerOut O (polyBound c k x.length) (qs 1) x =
        pairBit (evalTransducerOut O (polyBound c k x.length) t x) true := rfl
    simp only [evalProgOut, evalProg, h0, h1]
    exact (ht x).trans (hcode _)
  exact ⟨h2, isNPBoundedTT2Complete_imp_turing h2⟩

/-- Any oracle satisfying global `XOR`-coding of `univNP` makes `codedSet O` both
`≤_{2-tt}^{p,O}`-complete and `≤_T^{p,O}`-complete for `NP^O`. -/
theorem codedSet_complete_of_xorCoding {O : Word → Bool}
    (hcode : ∀ u : Word, univNP O u = xorCodingWitness O u) :
    IsNPBoundedTTComplete O 2 (codedSet O) ∧ IsNPTuringComplete O (codedSet O) := by
  have h2 : IsNPBoundedTTComplete O 2 (codedSet O) := by
    refine ⟨codedSet_inNPRel O, fun L hL => ?_⟩
    rcases univNP_manyOne_hard O hL with ⟨t, c, k, ht⟩
    let qs : Fin 2 → OracleTransducer := fun i =>
      if i.val = 0 then .prependBit false t else .prependBit true t
    refine ⟨qs, fun ans => .constB (xor (ans 0) (ans 1)), c, k, fun x => ?_⟩
    have h0 : evalTransducerOut O (polyBound c k x.length) (qs 0) x =
        pairBit (evalTransducerOut O (polyBound c k x.length) t x) false := rfl
    have h1 : evalTransducerOut O (polyBound c k x.length) (qs 1) x =
        pairBit (evalTransducerOut O (polyBound c k x.length) t x) true := rfl
    simp only [evalProgOut, evalProg, h0, h1]
    exact (ht x).trans (hcode _)
  exact ⟨h2, isNPBoundedTT2Complete_imp_turing h2⟩

/-! ## Section 2: Unified Finite-Injury Stage Construction (`buildBT94Run`) -/

/-- Coding and diagonalization mode for the unified Buhrman–Torenvliet priority engine:
- `.orCode`: diagonalizes `P^O` and `≤_m^{p,O}` reductions (yielding Flagship Oracle `A*`);
- `.xorCode`: diagonalizes `P^O` and `≤_{1-tt}^{p,O}` reductions (yielding Flagship Oracle `B*`). -/
inductive CodingMode where
  -- Positive 2-disjunctive coding + `≤_m^{p,O}` diagonalization.
  | orCode
  -- 2-query parity (`XOR`) coding + `≤_{1-tt}^{p,O}` diagonalization.
  | xorCode
  deriving DecidableEq, Repr

/-- Active restraint record held by a currently satisfied diagonalization requirement `D_k`. -/
structure ActiveDiag where
  -- Logical stage `s` at which `D_k` most recently acted.
  actStage : Nat
  -- Strict length ceiling exceeding `actStage`, all query lengths, and output word length.
  bound : Nat
  -- Concrete finite list of oracle queries frozen by `D_k`.
  queries : List Word
  -- Optional half-ban `(u, b)` forbidding coding into `tagCode u b ·`.
  ban : Option (Word × Bool)
  deriving DecidableEq, Repr

/-- Full state of the finite-injury priority construction at a logical stage `s`. -/
structure BTState where
  -- Current stage oracle approximation.
  oracle : Word → Bool
  -- Active diagonalization records indexed by requirement priority `k`.
  active : Nat → Option ActiveDiag

/-- Pointwise single-string `true` update on an oracle. -/
def setOracleTrue (O : Word → Bool) (target : Word) : Word → Bool :=
  fun q => if q = target then true else O q

/-- Decode an index `e` into an `InPRel` candidate `(prog, c, deg)`. -/
def decodePReq (e : Nat) : OracleProg × Nat × Nat :=
  let p1 := Nat.unpair e
  let p2 := Nat.unpair p1.2
  (decodeProg p1.1, p2.1, p2.2)

/-- Encode an `InPRel` candidate `(prog, c, deg)` into `Nat`. -/
def encodePReq (p : OracleProg) (c deg : Nat) : Nat :=
  Nat.pair (encodeProg p) (Nat.pair c deg)

/-- Round-trip law for `decodePReq` and `encodePReq`. -/
@[simp] theorem decodePReq_encodePReq (p : OracleProg) (c deg : Nat) :
    decodePReq (encodePReq p c deg) = (p, c, deg) := by
  simp [decodePReq, encodePReq, Nat.unpair_pair]

/-- Decode an index `e` into a `PolyManyOneRel` candidate `(transducer, c, deg)`. -/
def decodeMReq (e : Nat) : OracleTransducer × Nat × Nat :=
  let p1 := Nat.unpair e
  let p2 := Nat.unpair p1.2
  (decodeTransducer p1.1, p2.1, p2.2)

/-- Encode a `PolyManyOneRel` candidate `(transducer, c, deg)` into `Nat`. -/
def encodeMReq (t : OracleTransducer) (c deg : Nat) : Nat :=
  Nat.pair (encodeTransducer t) (Nat.pair c deg)

/-- Round-trip law for `decodeMReq` and `encodeMReq`. -/
@[simp] theorem decodeMReq_encodeMReq (t : OracleTransducer) (c deg : Nat) :
    decodeMReq (encodeMReq t c deg) = (t, c, deg) := by
  simp [decodeMReq, encodeMReq, Nat.unpair_pair]

/-- Decode an index `e` into a `PolyBoundedTTRel _ 1` candidate `(qT, p0, p1, c, deg)`. -/
def decodeTT1Req (e : Nat) : OracleTransducer × OracleProg × OracleProg × Nat × Nat :=
  let (tCode, p0Code, p1Code, c, deg) := decodeNat5 e
  (decodeTransducer tCode, decodeProg p0Code, decodeProg p1Code, c, deg)

/-- Encode a `PolyBoundedTTRel _ 1` candidate `(qT, p0, p1, c, deg)` into `Nat`. -/
def encodeTT1Req (qT : OracleTransducer) (p0 p1 : OracleProg) (c deg : Nat) : Nat :=
  encodeNat5 (encodeTransducer qT) (encodeProg p0) (encodeProg p1) c deg

/-- Round-trip law for `decodeTT1Req` and `encodeTT1Req`. -/
@[simp] theorem decodeTT1Req_encodeTT1Req (qT : OracleTransducer) (p0 p1 : OracleProg)
    (c deg : Nat) :
    decodeTT1Req (encodeTT1Req qT p0 p1 c deg) = (qT, p0, p1, c, deg) := by
  simp [decodeTT1Req, encodeTT1Req]

/-- Query-budget ceiling required by diagonalization requirement `k` at logical stage `s`. -/
def reqQueryBudget (mode : CodingMode) (k s : Nat) : Nat :=
  if k % 2 = 0 then
    polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s
  else
    match mode with
    | .orCode =>
      polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s
    | .xorCode =>
      3 * polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s

/-- Readiness predicate for diagonalization requirement `k` at logical stage `s`:
`k` is currently unsatisfied, `s` strictly exceeds the restraint ceiling of every currently active
higher-priority requirement `j < k`, and `2 ^ s` strictly exceeds `reqQueryBudget mode k s + 2`. -/
def isReqReady (mode : CodingMode) (st : BTState) (s k : Nat) : Bool :=
  (st.active k).isNone &&
  ((List.range k).all fun j =>
    match st.active j with
    | none => true
    | some d => decide (d.bound < s)) &&
  decide (reqQueryBudget mode k s + 2 < 2 ^ s)

/-- Select the highest-priority (smallest) ready requirement `k ≤ s`, if any exists. -/
def pickReadyReq (mode : CodingMode) (st : BTState) (s : Nat) : Option Nat :=
  (List.range (s + 1)).find? fun k => isReqReady mode st s k

/-- Compute the largest-index active diagonalization record among indices `0..s`. -/
def lastActiveDiag (st : BTState) (s : Nat) : Option ActiveDiag :=
  match (List.range (s + 1)).reverse.find? fun k => (st.active k).isSome with
  | none => none
  | some k => st.active k

/-- Protected query list of the unique most-recent active requirement at stage `s`. -/
def lastActiveQueries (st : BTState) (s : Nat) : List Word :=
  match lastActiveDiag st s with
  | none => []
  | some d => d.queries

/-- Active half-ban `(u₀, b₀)` of the unique most-recent active requirement at stage `s`. -/
def lastActiveBan (st : BTState) (s : Nat) : Option (Word × Bool) :=
  match lastActiveDiag st s with
  | none => none
  | some d => d.ban

/-- Select an unbanned coding half `b* ∈ {false, true}` for string `u` given optional ban `ban`. -/
def chooseCodingHalf (ban : Option (Word × Bool)) (u : Word) : Bool :=
  match ban with
  | some (u₀, false) => if u = u₀ then true else false
  | _ => false

/-- `chooseCodingHalf ban u` never matches the banned half `b₀` whenever `ban = some (u, b₀)`. -/
theorem chooseCodingHalf_ne_ban {u u₀ : Word} {b₀ : Bool} (hu : u = u₀) :
    chooseCodingHalf (some (u₀, b₀)) u ≠ b₀ := by
  subst hu
  cases b₀ <;> simp [chooseCodingHalf]

/-- Execute diagonalization action for requirement `k` at logical stage `s`, injuring all strictly
lower-priority requirements `m > k` and installing `k`'s new restraint record. -/
def applyDiagAction (mode : CodingMode) (s k : Nat) (st : BTState) : BTState :=
  let x := List.replicate s true
  let res : (Word → Bool) × ActiveDiag :=
    if k % 2 = 0 then
      let pcd := decodePReq (k / 2)
      let F := polyBound pcd.2.1 pcd.2.2 s
      let ev := evalProg st.oracle F pcd.1 x []
      let Q := ev.2.1
      let O' :=
        if ev.1 then st.oracle
        else
          let wStar := findUnqueriedWord s tagDiag Q
          setOracleTrue st.oracle (tagDiag wStar)
      let bnd := max (s + 1) (F + 1)
      (O', ⟨s, bnd, Q, none⟩)
    else
      match mode with
      | .orCode =>
        let tcd := decodeMReq (k / 2)
        let F := polyBound tcd.2.1 tcd.2.2 s
        let ev := evalTransducer st.oracle F tcd.1 x
        let y := ev.1
        let Q := ev.2.1
        let bnd := max (s + 1) (max (F + 1) (y.length + 1))
        let wStar := findUnqueriedWord s (tagWit s) Q
        match unpairBit y with
        | none =>
          (setOracleTrue st.oracle (tagWit s wStar), ⟨s, bnd, Q, none⟩)
        | some ub =>
          if ub.1.length < s then
            if codedSet st.oracle y then
              (st.oracle, ⟨s, bnd, Q, none⟩)
            else
              (setOracleTrue st.oracle (tagWit s wStar), ⟨s, bnd, Q, none⟩)
          else
            (setOracleTrue st.oracle (tagWit s wStar), ⟨s, bnd, Q, some ub⟩)
      | .xorCode =>
        let td := decodeTT1Req (k / 2)
        let F := polyBound td.2.2.2.1 td.2.2.2.2 s
        let evQ := evalTransducer st.oracle F td.1 x
        let y := evQ.1
        let ev0 := evalProg st.oracle F td.2.1 x []
        let ev1 := evalProg st.oracle F td.2.2.1 x []
        let Q := evQ.2.1 ++ ev0.2.1 ++ ev1.2.1
        let bnd := max (s + 1) (max (F + 1) (y.length + 1))
        let targetBit : Bool :=
          match unpairBit y with
          | none => !ev0.1
          | some ub =>
            if ub.1.length < s then
              !(if codedSet st.oracle y then ev1.1 else ev0.1)
            else !ev0.1
        let banOpt : Option (Word × Bool) :=
          match unpairBit y with
          | none => none
          | some ub => if ub.1.length < s then none else some ub
        let O' :=
          if targetBit then
            let wStar := findUnqueriedWord s (tagWit s) Q
            setOracleTrue st.oracle (tagWit s wStar)
          else st.oracle
        (O', ⟨s, bnd, Q, banOpt⟩)
  let active' : Nat → Option ActiveDiag := fun j =>
    if j < k then st.active j
    else if j = k then some res.2
    else none
  ⟨res.1, active'⟩

/-- Diagonalization half-stage (`2 * s`): fire the highest-priority ready requirement `k ≤ s` if
one exists, otherwise leave the state unchanged. -/
def btDiagHalfStep (mode : CodingMode) (s : Nat) (st : BTState) : BTState × Option Nat :=
  match pickReadyReq mode st s with
  | none => (st, none)
  | some k => (applyDiagAction mode s k st, some k)

/-- Global coding oracle update at coding half-stage (`2 * s + 1`): simultaneously encodes
`univNP st.oracle u` for every `u` of length `s` into `tagCode u b* w*` respecting the active
half-ban and avoiding the active query footprint. -/
def btCodeOracle (s : Nat) (st : BTState) (q : Word) : Bool :=
  if st.oracle q then true
  else
    match q with
    | true :: b :: rest =>
      match unpairWord rest with
      | some (u, w) =>
        if u.length = s ∧ univNP st.oracle u = true then
          let bStar := chooseCodingHalf (lastActiveBan st s) u
          let wStar := findUnqueriedWord s (tagCode u bStar) (lastActiveQueries st s)
          decide (b = bStar ∧ w = wStar)
        else false
      | none => false
    | _ => false

/-- Coding half-stage (`2 * s + 1`): apply `btCodeOracle s` while keeping `active` unchanged. -/
def btCodeHalfStep (s : Nat) (st : BTState) : BTState :=
  ⟨btCodeOracle s st, st.active⟩

/-- Initial empty state at half-stage `0`. -/
def btInitState : BTState :=
  ⟨fun _ => false, fun _ => none⟩

/-- Stage sequence indexed by half-stages `t : Nat`:
- `t = 2 * s` → `t + 1`: diagonalization half-stage `btDiagHalfStep mode s`;
- `t = 2 * s + 1` → `t + 1`: global coding half-stage `btCodeHalfStep s`. -/
def btHalfState (mode : CodingMode) : Nat → BTState
  | 0 => btInitState
  | t + 1 =>
    if t % 2 = 0 then (btDiagHalfStep mode (t / 2) (btHalfState mode t)).1
    else btCodeHalfStep (t / 2) (btHalfState mode t)

/-- Logical-stage state right before stage `s` begins (`btHalfState mode (2 * s)`). -/
def btState (mode : CodingMode) (s : Nat) : BTState :=
  btHalfState mode (2 * s)

/-- Logical-stage state right after diagonalization step `s` and before coding step `s`. -/
def btMidState (mode : CodingMode) (s : Nat) : BTState :=
  btHalfState mode (2 * s + 1)

/-- Diagonalization requirement (if any) acting at logical stage `s`. -/
def btDiagActed (mode : CodingMode) (s : Nat) : Option Nat :=
  pickReadyReq mode (btState mode s) s

/-- Half-stage transition identity for even steps `2 * s → 2 * s + 1`. -/
theorem btMidState_eq (mode : CodingMode) (s : Nat) :
    btMidState mode s = (btDiagHalfStep mode s (btState mode s)).1 := by
  unfold btMidState btState
  rw [btHalfState]
  have hd : (2 * s) / 2 = s := by omega
  simp [hd]

/-- Half-stage transition identity for odd steps `2 * s + 1 → 2 * (s + 1)`. -/
theorem btState_succ_eq (mode : CodingMode) (s : Nat) :
    btState mode (s + 1) = btCodeHalfStep s (btMidState mode s) := by
  unfold btState btMidState
  have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  rw [h2, btHalfState]
  have hd : (2 * s + 1) / 2 = s := by omega
  simp [hd]

/-- `btMidState` preserves the `active` table across coding half-stage `s`. -/
@[simp] theorem btState_succ_active (mode : CodingMode) (s : Nat) :
    (btState mode (s + 1)).active = (btMidState mode s).active := by
  rw [btState_succ_eq, btCodeHalfStep]

/-- Exact computable limit oracle `btLimitOracle mode q := (btState mode q.length).oracle q`. -/
def btLimitOracle (mode : CodingMode) (q : Word) : Bool :=
  (btState mode q.length).oracle q

/-! ### Structural Invariants of the Finite-Injury Construction -/

/-- `applyDiagAction` only turns `false` bits into `true` and only modifies strings of length `> s`. -/
theorem applyDiagAction_mono_and_len (mode : CodingMode) (s k : Nat) (st : BTState)
    (hbd : reqQueryBudget mode k s + 2 < 2 ^ s) :
    (∀ q, st.oracle q = true → (applyDiagAction mode s k st).oracle q = true) ∧
    (∀ q, (applyDiagAction mode s k st).oracle q ≠ st.oracle q →
      s < q.length ∧
      (∀ u b w, q ≠ tagCode u b w) ∧
      (∀ w, q = tagDiag w → w.length = s) ∧
      (∀ n w, q = tagWit n w → n = s ∧ w.length = s)) := by
  have hset : ∀ (O : Word → Bool) (target : Word),
      (∀ q, O q = true → setOracleTrue O target q = true) ∧
      (∀ q, setOracleTrue O target q ≠ O q → q = target) := fun O target =>
    ⟨fun q hq => by unfold setOracleTrue; split_ifs <;> simp [hq],
     fun q hne => by
       unfold setOracleTrue at hne
       by_cases hqt : q = target
       · exact hqt
       · rw [ite_neg hqt] at hne; exact absurd rfl hne⟩
  unfold applyDiagAction
  by_cases heven : k % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hQlt : (evalProg st.oracle (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
        (decodePReq (k / 2)).1 (List.replicate s true) []).2.1.length < 2 ^ s := by
      have h1 := evalProg_queries_length_le st.oracle
        (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
        (decodePReq (k / 2)).1 (List.replicate s true) []
      unfold reqQueryBudget at hbd
      simp only [heven, ↓reduceIte] at hbd
      unfold evalProgQueries at h1
      omega
    have hwSpec := findUnqueriedWord_spec hQlt (fun _ _ _ _ h => tagDiag_injective h)
    cases hev1 : (evalProg st.oracle (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
        (decodePReq (k / 2)).1 (List.replicate s true) []).1 with
    | true =>
      rw [ite_pos rfl]
      exact ⟨fun _ h => h, fun _ h => absurd rfl h⟩
    | false =>
      rw [ite_neg (by simp)]
      refine ⟨(hset _ _).1, fun q hne => ?_⟩
      have hq := (hset _ _).2 q hne
      subst hq
      refine ⟨by simp [hwSpec.1], fun u b w h => tagDiag_ne_tagCode _ u b w h,
        fun w hw => by rw [← tagDiag_injective hw]; exact hwSpec.1,
        fun n w h => absurd h (tagDiag_ne_tagWit _ n w)⟩
  · simp only [heven, ↓reduceIte]
    cases mode with
    | orCode =>
      simp only []
      have hQlt : (evalTransducer st.oracle (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
          (decodeMReq (k / 2)).1 (List.replicate s true)).2.1.length < 2 ^ s := by
        have h1 := evalTransducer_queries_length_le st.oracle
          (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
          (decodeMReq (k / 2)).1 (List.replicate s true)
        unfold reqQueryBudget at hbd
        simp only [heven, ↓reduceIte] at hbd
        unfold evalTransducerQueries at h1
        omega
      have hwSpec := @findUnqueriedWord_spec s (tagWit s) _ hQlt
        (fun _ _ _ _ h => (tagWit_injective h).2)
      cases hu : unpairBit (evalTransducer st.oracle
          (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
          (decodeMReq (k / 2)).1 (List.replicate s true)).1 with
      | none =>
        dsimp only []
        refine ⟨(hset _ _).1, fun q hne => ?_⟩
        have hq := (hset _ _).2 q hne
        subst hq
        refine ⟨by simp [hwSpec.1]; omega, fun u b w h => tagWit_ne_tagCode _ _ u b w h,
          fun w h => absurd h.symm (tagDiag_ne_tagWit w _ _),
          fun n w h => by
            rcases tagWit_injective h with ⟨rfl, rfl⟩
            exact ⟨rfl, hwSpec.1⟩⟩
      | some ub =>
        dsimp only []
        split_ifs
        · exact ⟨fun _ h => h, fun _ h => absurd rfl h⟩
        · refine ⟨(hset _ _).1, fun q hne => ?_⟩
          have hq := (hset _ _).2 q hne
          subst hq
          refine ⟨by simp [hwSpec.1]; omega, fun u b w h => tagWit_ne_tagCode _ _ u b w h,
            fun w h => absurd h.symm (tagDiag_ne_tagWit w _ _),
            fun n w h => by
              rcases tagWit_injective h with ⟨rfl, rfl⟩
              exact ⟨rfl, hwSpec.1⟩⟩
        · refine ⟨(hset _ _).1, fun q hne => ?_⟩
          have hq := (hset _ _).2 q hne
          subst hq
          refine ⟨by simp [hwSpec.1]; omega, fun u b w h => tagWit_ne_tagCode _ _ u b w h,
            fun w h => absurd h.symm (tagDiag_ne_tagWit w _ _),
            fun n w h => by
              rcases tagWit_injective h with ⟨rfl, rfl⟩
              exact ⟨rfl, hwSpec.1⟩⟩
    | xorCode =>
      simp only []
      set td := decodeTT1Req (k / 2)
      set F := polyBound td.2.2.2.1 td.2.2.2.2 s
      set evQ := evalTransducer st.oracle F td.1 (List.replicate s true)
      set ev0 := evalProg st.oracle F td.2.1 (List.replicate s true) []
      set ev1 := evalProg st.oracle F td.2.2.1 (List.replicate s true) []
      set Q := evQ.2.1 ++ ev0.2.1 ++ ev1.2.1
      have hQlt : Q.length < 2 ^ s := by
        have hq := evalTransducer_queries_length_le st.oracle F td.1 (List.replicate s true)
        have h0 := evalProg_queries_length_le st.oracle F td.2.1 (List.replicate s true) []
        have h1 := evalProg_queries_length_le st.oracle F td.2.2.1 (List.replicate s true) []
        unfold reqQueryBudget at hbd
        simp only [heven, ↓reduceIte] at hbd
        unfold evalTransducerQueries at hq
        unfold evalProgQueries at h0 h1
        have hlen : Q.length = evQ.2.1.length + ev0.2.1.length + ev1.2.1.length := by
          simp [Q, List.length_append, Nat.add_assoc]
        have hFeq : F = polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s := rfl
        have hq' : evQ.2.1.length ≤ F := hq
        have h0' : ev0.2.1.length ≤ F := h0
        have h1' : ev1.2.1.length ≤ F := h1
        omega
      have hwSpec := @findUnqueriedWord_spec s (tagWit s) _ hQlt
        (fun _ _ _ _ h => (tagWit_injective h).2)
      have hwrite :
          (∀ q, st.oracle q = true →
            setOracleTrue st.oracle (tagWit s (findUnqueriedWord s (tagWit s) Q)) q = true) ∧
          (∀ q, setOracleTrue st.oracle (tagWit s (findUnqueriedWord s (tagWit s) Q)) q ≠
            st.oracle q →
            s < q.length ∧ (∀ u b w, q ≠ tagCode u b w) ∧
            (∀ w, q = tagDiag w → w.length = s) ∧
            (∀ n w, q = tagWit n w → n = s ∧ w.length = s)) := by
        refine ⟨(hset _ _).1, fun q hne => ?_⟩
        have hq := (hset _ _).2 q hne
        subst hq
        refine ⟨by simp [hwSpec.1]; omega, fun u b w h => tagWit_ne_tagCode _ _ u b w h,
          fun w h => absurd h.symm (tagDiag_ne_tagWit w _ _),
          fun n w h => by
            rcases tagWit_injective h with ⟨rfl, rfl⟩
            exact ⟨rfl, hwSpec.1⟩⟩
      split_ifs
      all_goals
        first
        | exact hwrite
        | exact ⟨fun _ h => h, fun _ h => absurd rfl h⟩

/-- `btCodeOracle s st` is monotone and only modifies strings of the form `tagCode u b* w*`
with `u.length = s`, `univNP st.oracle u = true`, `b* = chooseCodingHalf (lastActiveBan st s) u`,
and `w* = findUnqueriedWord s (tagCode u b*) (lastActiveQueries st s)`. -/
theorem btCodeOracle_mono_and_spec (s : Nat) (st : BTState) :
    (∀ q, st.oracle q = true → btCodeOracle s st q = true) ∧
    (∀ q, btCodeOracle s st q ≠ st.oracle q →
      ∃ u b w, q = tagCode u b w ∧ u.length = s ∧ univNP st.oracle u = true ∧
        b = chooseCodingHalf (lastActiveBan st s) u ∧
        w = findUnqueriedWord s (tagCode u b) (lastActiveQueries st s) ∧
        s < q.length) := by
  constructor
  · intro q hq
    unfold btCodeOracle
    rw [ite_pos hq]
  · intro q hne
    unfold btCodeOracle at hne
    cases hst : st.oracle q with
    | true => rw [hst] at hne; simp at hne
    | false =>
      rw [hst] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne
      cases q with
      | nil => simp at hne
      | cons b0 rest0 =>
        cases b0 with
        | false => simp at hne
        | true =>
          cases rest0 with
          | nil => simp at hne
          | cons b rest =>
            cases hu : unpairWord rest with
            | none => simp [hu] at hne
            | some uw =>
              rcases uw with ⟨u, w⟩
              simp only [hu] at hne
              split_ifs at hne with hcond
              · have hdec : b = chooseCodingHalf (lastActiveBan st s) u ∧
                    w = findUnqueriedWord s (tagCode u (chooseCodingHalf (lastActiveBan st s) u))
                      (lastActiveQueries st s) := by
                  cases hd : decide (b = chooseCodingHalf (lastActiveBan st s) u ∧
                      w = findUnqueriedWord s (tagCode u (chooseCodingHalf (lastActiveBan st s) u))
                        (lastActiveQueries st s)) with
                  | false => simp [hd] at hne
                  | true => exact of_decide_eq_true hd
                have hrest := unpairWord_sound hu
                have hqeq : true :: b :: rest = tagCode u b w := by
                  rw [hrest]; rfl
                refine ⟨u, b, w, hqeq, hcond.1, hcond.2, hdec.1, ?_, ?_⟩
                · rw [hdec.1]; exact hdec.2
                · rw [hqeq, tagCode_length]; omega
              · simp at hne

/-- Unpacking a successful `pickReadyReq` call. -/
theorem pickReadyReq_spec {mode : CodingMode} {st : BTState} {s k : Nat}
    (h : pickReadyReq mode st s = some k) :
    k ≤ s ∧
    st.active k = none ∧
    (∀ j < k, ∀ d, st.active j = some d → d.bound < s) ∧
    reqQueryBudget mode k s + 2 < 2 ^ s := by
  unfold pickReadyReq at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some (p := fun k => isReqReady mode st s k) h
  rw [List.mem_range] at hmem
  unfold isReqReady at hpred
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hpred
  refine ⟨by omega, hpred.1.1, fun j hjk d hd => ?_, hpred.2⟩
  have hjj := hpred.1.2 j hjk
  simp only [hd, decide_eq_true_eq] at hjj
  exact hjj

/-- Half-stage monotonicity and strict length preservation: every step `t → t + 1` is monotone
and preserves every oracle bit of length `≤ t / 2` (i.e. `< t / 2 + 1`). -/
theorem btHalfState_step_mono_and_len (mode : CodingMode) (t : Nat) :
    (∀ q, (btHalfState mode t).oracle q = true → (btHalfState mode (t + 1)).oracle q = true) ∧
    (∀ q, q.length < t / 2 + 1 →
      (btHalfState mode (t + 1)).oracle q = (btHalfState mode t).oracle q) := by
  rw [btHalfState]
  split_ifs with hev
  · unfold btDiagHalfStep
    cases hp : pickReadyReq mode (btHalfState mode t) (t / 2) with
    | none => exact ⟨fun _ h => h, fun _ _ => rfl⟩
    | some k =>
      have hspec := pickReadyReq_spec hp
      have hma := applyDiagAction_mono_and_len mode (t / 2) k (btHalfState mode t) hspec.2.2.2
      refine ⟨hma.1, fun q hq => ?_⟩
      by_contra hne
      have hlt := (hma.2 q hne).1
      omega
  · unfold btCodeHalfStep
    have hmc := btCodeOracle_mono_and_spec (t / 2) (btHalfState mode t)
    refine ⟨hmc.1, fun q hq => ?_⟩
    by_contra hne
    obtain ⟨_, _, _, _, _, _, _, _, hlt⟩ := hmc.2 q hne
    omega

/-- Multi-step monotonicity of `btHalfState`. -/
theorem btHalfState_oracle_mono (mode : CodingMode) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (q : Word)
    (h : (btHalfState mode t₁).oracle q = true) : (btHalfState mode t₂).oracle q = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ m ih =>
    have hstep : t₁ + (m + 1) = t₁ + m + 1 := by omega
    rw [hstep]
    exact (btHalfState_step_mono_and_len mode (t₁ + m)).1 q ih

/-- Oracle stability below `t / 2 + 1`: for every `t₂ ≥ t₁` and `q` with `q.length < t₁ / 2 + 1`,
`(btHalfState mode t₂).oracle q = (btHalfState mode t₁).oracle q`. -/
theorem btHalfState_oracle_stable_below (mode : CodingMode) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (q : Word) (hq : q.length < t₁ / 2 + 1) :
    (btHalfState mode t₂).oracle q = (btHalfState mode t₁).oracle q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ m ih =>
    have hstep : t₁ + (m + 1) = t₁ + m + 1 := by omega
    rw [hstep]
    exact ((btHalfState_step_mono_and_len mode (t₁ + m)).2 q (by omega)).trans ih

/-- Exact stabilization of every string `q` to `btLimitOracle mode q` at half-stage `2 * q.length`. -/
theorem btHalfState_eq_limitOracle (mode : CodingMode) (q : Word) (t : Nat)
    (ht : 2 * q.length ≤ t) :
    (btHalfState mode t).oracle q = btLimitOracle mode q :=
  btHalfState_oracle_stable_below mode ht q (by omega)

/-- Logical-stage specialization: for all `s ≥ q.length`, `(btState mode s).oracle q = btLimitOracle mode q`. -/
theorem btState_eq_limitOracle (mode : CodingMode) (q : Word) (s : Nat) (hs : q.length ≤ s) :
    (btState mode s).oracle q = btLimitOracle mode q :=
  btHalfState_eq_limitOracle mode q (2 * s) (by omega)

/-- Every `btState` bit `true` persists into `btLimitOracle`. -/
theorem btLimitOracle_of_halfState_true (mode : CodingMode) (t : Nat) (q : Word)
    (h : (btHalfState mode t).oracle q = true) : btLimitOracle mode q = true := by
  let M := max t (2 * q.length)
  have h1 := btHalfState_oracle_mono mode (le_max_left t (2 * q.length)) q h
  have h2 := btHalfState_eq_limitOracle mode q M (le_max_right t (2 * q.length))
  exact h2.symm.trans h1

/-- Exact lane-exclusivity invariants across logical stages:
1. No `tagDiag w` with `|w| ≥ s` is set before logical stage `s`;
2. No `tagWit n w` with `n ≥ s` is set before logical stage `s`;
3. No `tagCode u b w` with `|u| ≥ s` is set before logical stage `s`;
4. No `tagCode u b w` with `|u| ≥ s` is set in `btMidState mode s` either! -/
theorem btState_fresh_lanes (mode : CodingMode) (s : Nat) :
    (∀ w, s ≤ w.length → (btState mode s).oracle (tagDiag w) = false) ∧
    (∀ n w, s ≤ n → (btState mode s).oracle (tagWit n w) = false) ∧
    (∀ u b w, s ≤ u.length → (btState mode s).oracle (tagCode u b w) = false) := by
  induction s with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    have hmid :
        (∀ w, m + 1 ≤ w.length → (btMidState mode m).oracle (tagDiag w) = false) ∧
        (∀ n w, m + 1 ≤ n → (btMidState mode m).oracle (tagWit n w) = false) ∧
        (∀ u b w, m ≤ u.length → (btMidState mode m).oracle (tagCode u b w) = false) := by
      rw [btMidState_eq, btDiagHalfStep]
      cases hp : pickReadyReq mode (btState mode m) m with
      | none =>
        exact ⟨fun w hw => ih.1 w (by omega), fun n w hn => ih.2.1 n w (by omega), ih.2.2⟩
      | some k =>
        have hma := applyDiagAction_mono_and_len mode m k (btState mode m) (pickReadyReq_spec hp).2.2.2
        refine ⟨fun w hw => ?_, fun n w hn => ?_, fun u b w hu => ?_⟩
        · by_contra hne
          have hchg : (applyDiagAction mode m k (btState mode m)).oracle (tagDiag w) ≠
              (btState mode m).oracle (tagDiag w) := by rw [ih.1 w (by omega)]; exact hne
          have hlen := (hma.2 _ hchg).2.2.1 w rfl
          omega
        · by_contra hne
          have hchg : (applyDiagAction mode m k (btState mode m)).oracle (tagWit n w) ≠
              (btState mode m).oracle (tagWit n w) := by rw [ih.2.1 n w (by omega)]; exact hne
          have hlen := ((hma.2 _ hchg).2.2.2 n w rfl).1
          omega
        · by_contra hne
          have hchg : (applyDiagAction mode m k (btState mode m)).oracle (tagCode u b w) ≠
              (btState mode m).oracle (tagCode u b w) := by rw [ih.2.2 u b w hu]; exact hne
          exact (hma.2 _ hchg).2.1 u b w rfl
    rw [btState_succ_eq, btCodeHalfStep]
    have hmc := btCodeOracle_mono_and_spec m (btMidState mode m)
    refine ⟨fun w hw => ?_, fun n w hn => ?_, fun u b w hu => ?_⟩
    · by_contra hne
      have hchg : btCodeOracle m (btMidState mode m) (tagDiag w) ≠
          (btMidState mode m).oracle (tagDiag w) := by rw [hmid.1 w hw]; exact hne
      obtain ⟨u, b, w', heq, _⟩ := hmc.2 _ hchg
      exact tagDiag_ne_tagCode w u b w' heq
    · by_contra hne
      have hchg : btCodeOracle m (btMidState mode m) (tagWit n w) ≠
          (btMidState mode m).oracle (tagWit n w) := by rw [hmid.2.1 n w hn]; exact hne
      obtain ⟨u, b, w', heq, _⟩ := hmc.2 _ hchg
      exact tagWit_ne_tagCode n w u b w' heq
    · by_contra hne
      have hchg : btCodeOracle m (btMidState mode m) (tagCode u b w) ≠
          (btMidState mode m).oracle (tagCode u b w) := by rw [hmid.2.2 u b w (by omega)]; exact hne
      obtain ⟨u', b', w', heq, hulen, _⟩ := hmc.2 _ hchg
      rcases tagCode_injective heq with ⟨rfl, _, _⟩
      omega

/-- Post-stage lane freeze:
1. `tagDiag w` (`|w| = s`) never changes after `btMidState mode s`;
2. `tagWit s w` never changes after `btMidState mode s`;
3. `tagCode u b w` (`|u| = s`) never changes after `btState mode (s + 1)`. -/
theorem btHalfState_post_lane_freeze (mode : CodingMode) (s : Nat) :
    (∀ t ≥ 2 * s + 1, ∀ w, w.length = s →
      (btHalfState mode t).oracle (tagDiag w) = (btMidState mode s).oracle (tagDiag w)) ∧
    (∀ t ≥ 2 * s + 1, ∀ w,
      (btHalfState mode t).oracle (tagWit s w) = (btMidState mode s).oracle (tagWit s w)) ∧
    (∀ t ≥ 2 * (s + 1), ∀ u b w, u.length = s →
      (btHalfState mode t).oracle (tagCode u b w) = (btState mode (s + 1)).oracle (tagCode u b w)) := by
  refine ⟨fun t ht w hw => ?_, fun t ht w => ?_, fun t ht u b w hu => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction d with
    | zero => rfl
    | succ m ih =>
      have hstep : 2 * s + 1 + (m + 1) = (2 * s + 1 + m) + 1 := by omega
      rw [hstep, ← ih, btHalfState]
      split_ifs with hev
      · unfold btDiagHalfStep
        cases hp : pickReadyReq mode (btHalfState mode (2 * s + 1 + m)) ((2 * s + 1 + m) / 2) with
        | none => rfl
        | some k =>
          by_contra hne
          have hma := applyDiagAction_mono_and_len mode ((2 * s + 1 + m) / 2) k
            (btHalfState mode (2 * s + 1 + m)) (pickReadyReq_spec hp).2.2.2
          have hlen := (hma.2 _ hne).2.2.1 w rfl
          omega
      · unfold btCodeHalfStep
        by_contra hne
        obtain ⟨u, b, w', heq, _⟩ :=
          (btCodeOracle_mono_and_spec ((2 * s + 1 + m) / 2)
            (btHalfState mode (2 * s + 1 + m))).2 _ hne
        exact tagDiag_ne_tagCode w u b w' heq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction d with
    | zero => rfl
    | succ m ih =>
      have hstep : 2 * s + 1 + (m + 1) = (2 * s + 1 + m) + 1 := by omega
      rw [hstep, ← ih, btHalfState]
      split_ifs with hev
      · unfold btDiagHalfStep
        cases hp : pickReadyReq mode (btHalfState mode (2 * s + 1 + m)) ((2 * s + 1 + m) / 2) with
        | none => rfl
        | some k =>
          by_contra hne
          have hma := applyDiagAction_mono_and_len mode ((2 * s + 1 + m) / 2) k
            (btHalfState mode (2 * s + 1 + m)) (pickReadyReq_spec hp).2.2.2
          have hlen := ((hma.2 _ hne).2.2.2 s w rfl).1
          omega
      · unfold btCodeHalfStep
        by_contra hne
        obtain ⟨u, b, w', heq, _⟩ :=
          (btCodeOracle_mono_and_spec ((2 * s + 1 + m) / 2)
            (btHalfState mode (2 * s + 1 + m))).2 _ hne
        exact tagWit_ne_tagCode s w u b w' heq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction d with
    | zero => rfl
    | succ m ih =>
      have hstep : 2 * (s + 1) + (m + 1) = (2 * (s + 1) + m) + 1 := by omega
      rw [hstep, ← ih, btHalfState]
      split_ifs with hev
      · unfold btDiagHalfStep
        cases hp : pickReadyReq mode (btHalfState mode (2 * (s + 1) + m)) ((2 * (s + 1) + m) / 2) with
        | none => rfl
        | some k =>
          by_contra hne
          have hma := applyDiagAction_mono_and_len mode ((2 * (s + 1) + m) / 2) k
            (btHalfState mode (2 * (s + 1) + m)) (pickReadyReq_spec hp).2.2.2
          exact (hma.2 _ hne).2.1 u b w rfl
      · unfold btCodeHalfStep
        by_contra hne
        obtain ⟨u', b', w', heq, hu', _⟩ :=
          (btCodeOracle_mono_and_spec ((2 * (s + 1) + m) / 2)
            (btHalfState mode (2 * (s + 1) + m))).2 _ hne
        rcases tagCode_injective heq with ⟨rfl, _, _⟩
        omega

/-- Limit-oracle lane transfer:
1. `btLimitOracle mode (tagDiag w) = (btMidState mode |w|).oracle (tagDiag w)`;
2. `btLimitOracle mode (tagWit s w) = (btMidState mode s).oracle (tagWit s w)`;
3. `btLimitOracle mode (tagCode u b w) = (btState mode (|u| + 1)).oracle (tagCode u b w)`. -/
theorem btLimitOracle_lanes (mode : CodingMode) :
    (∀ w, btLimitOracle mode (tagDiag w) = (btMidState mode w.length).oracle (tagDiag w)) ∧
    (∀ s w, btLimitOracle mode (tagWit s w) = (btMidState mode s).oracle (tagWit s w)) ∧
    (∀ u b w, btLimitOracle mode (tagCode u b w) =
      (btState mode (u.length + 1)).oracle (tagCode u b w)) := by
  refine ⟨fun w => ?_, fun s w => ?_, fun u b w => ?_⟩
  · have h1 := btHalfState_eq_limitOracle mode (tagDiag w) (2 * (tagDiag w).length) (le_refl _)
    have h2 := (btHalfState_post_lane_freeze mode w.length).1 (2 * (tagDiag w).length)
      (by simp [tagDiag_length]; omega) w rfl
    exact h1.symm.trans h2
  · have h1 := btHalfState_eq_limitOracle mode (tagWit s w) (2 * (tagWit s w).length) (le_refl _)
    have h2 := (btHalfState_post_lane_freeze mode s).2.1 (2 * (tagWit s w).length)
      (by simp [tagWit_length]; omega) w
    exact h1.symm.trans h2
  · have h1 := btHalfState_eq_limitOracle mode (tagCode u b w) (2 * (tagCode u b w).length) (le_refl _)
    have h2 := (btHalfState_post_lane_freeze mode u.length).2.2 (2 * (tagCode u b w).length)
      (by simp [tagCode_length]; omega) u b w rfl
    exact h1.symm.trans h2

/-- Core active-record invariants maintained at every half-stage `t`:
1. Every active requirement `k` satisfies `k ≤ d.actStage < t / 2 + 1` (and `k < t / 2 + 1`);
2. Every active requirement's query list satisfies `d.queries.length < 2 ^ d.actStage` and
   `∀ q ∈ d.queries, q.length < d.bound`, and `d.actStage < d.bound`;
3. Active-chain nesting: if `j < k` are BOTH active with records `dj, dk`, then
   `dj.bound < dk.actStage`!
4. For every active `k` with `d.ban = some (u, b)`, `d.actStage ≤ u.length ∧ u.length < d.bound`. -/
def ActiveInv (st : BTState) (lim : Nat) : Prop :=
  (∀ k d, st.active k = some d →
    k ≤ d.actStage ∧ d.actStage < lim ∧ d.actStage < d.bound ∧
    d.queries.length < 2 ^ d.actStage ∧
    (∀ q ∈ d.queries, q.length < d.bound) ∧
    (∀ u b, d.ban = some (u, b) → d.actStage ≤ u.length ∧ u.length < d.bound)) ∧
  (∀ j k dj dk, j < k → st.active j = some dj → st.active k = some dk →
    dj.bound < dk.actStage)

/-- `ActiveInv` holds at every logical stage `btState mode s` (with `lim = s`) and every
mid-stage `btMidState mode s` (with `lim = s + 1`). -/
theorem btState_activeInv (mode : CodingMode) (s : Nat) :
    ActiveInv (btState mode s) s ∧ ActiveInv (btMidState mode s) (s + 1) := by
  induction s with
  | zero =>
    have h0 : ActiveInv (btState mode 0) 0 :=
      ⟨fun _ _ h => by simp [btState, btHalfState, btInitState] at h,
       fun _ _ _ _ _ h => by simp [btState, btHalfState, btInitState] at h⟩
    refine ⟨h0, ?_⟩
    rw [btMidState_eq, btDiagHalfStep]
    cases hp : pickReadyReq mode (btState mode 0) 0 with
    | none =>
      exact ⟨fun k d h => by simp [btState, btHalfState, btInitState] at h,
        fun _ _ _ _ _ h => by simp [btState, btHalfState, btInitState] at h⟩
    | some k =>
      have hspec := pickReadyReq_spec hp
      have hbd := hspec.2.2.2
      -- At `s = 0`, `2 ^ 0 = 1`, so `reqQueryBudget mode k 0 + 2 < 1` is impossible!
      omega
  | succ m ih =>
    have hprev : ActiveInv (btState mode (m + 1)) (m + 1) := by
      have hm := ih.2
      unfold ActiveInv at hm ⊢
      rw [btState_succ_active]
      exact hm
    refine ⟨hprev, ?_⟩
    rw [btMidState_eq, btDiagHalfStep]
    cases hp : pickReadyReq mode (btState mode (m + 1)) (m + 1) with
    | none =>
      exact ⟨fun k d h =>
        let r := hprev.1 k d h
        ⟨r.1, by omega, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩,
        hprev.2⟩
    | some k₀ =>
      have hspec := pickReadyReq_spec hp
      -- Verify the newly installed `ActiveDiag` record for `k₀` at stage `s = m + 1`.
      set s := m + 1
      have hnew : ∃ d₀, (applyDiagAction mode s k₀ (btState mode s)).active k₀ = some d₀ ∧
          d₀.actStage = s ∧ s < d₀.bound ∧ d₀.queries.length < 2 ^ s ∧
          (∀ q ∈ d₀.queries, q.length < d₀.bound) ∧
          (∀ u b, d₀.ban = some (u, b) → s ≤ u.length ∧ u.length < d₀.bound) := by
        unfold applyDiagAction
        have hbd := hspec.2.2.2
        by_cases hev : k₀ % 2 = 0
        · simp only [hev, ↓reduceIte, lt_irrefl]
          have hqle := evalProg_queries_length_le (btState mode s).oracle
            (polyBound (decodePReq (k₀ / 2)).2.1 (decodePReq (k₀ / 2)).2.2 s)
            (decodePReq (k₀ / 2)).1 (List.replicate s true) []
          have hqlt := evalProg_query_length_lt (btState mode s).oracle
            (polyBound (decodePReq (k₀ / 2)).2.1 (decodePReq (k₀ / 2)).2.2 s)
            (decodePReq (k₀ / 2)).1 (List.replicate s true) []
          unfold evalProgQueries at hqle hqlt
          unfold reqQueryBudget at hbd; simp only [hev, ↓reduceIte] at hbd
          refine ⟨⟨s, max (s + 1) (polyBound (decodePReq (k₀ / 2)).2.1 (decodePReq (k₀ / 2)).2.2 s + 1),
            (evalProg (btState mode s).oracle
              (polyBound (decodePReq (k₀ / 2)).2.1 (decodePReq (k₀ / 2)).2.2 s)
              (decodePReq (k₀ / 2)).1 (List.replicate s true) []).2.1, none⟩,
            rfl, rfl, by dsimp only []; omega, by dsimp only []; omega,
            fun q hq => by dsimp only [] at hq ⊢; have := hqlt q hq; omega, fun _ _ h => by cases h⟩
        · simp only [hev, ↓reduceIte, lt_irrefl]
          cases mode with
          | orCode =>
            simp only []
            have hqle := evalTransducer_queries_length_le (btState .orCode s).oracle
              (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
              (decodeMReq (k₀ / 2)).1 (List.replicate s true)
            have hqlt := evalTransducer_query_length_lt (btState .orCode s).oracle
              (decodeMReq (k₀ / 2)).1
              (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
              (List.replicate s true)
            unfold evalTransducerQueries at hqle hqlt
            unfold reqQueryBudget at hbd; simp only [hev, ↓reduceIte] at hbd
            cases hu : unpairBit (evalTransducer (btState .orCode s).oracle
                (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1 with
            | none =>
              dsimp only []
              refine ⟨⟨s, max (s + 1) (max (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s + 1)
                  ((evalTransducer (btState .orCode s).oracle
                    (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                    (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                (evalTransducer (btState .orCode s).oracle
                  (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                  (decodeMReq (k₀ / 2)).1 (List.replicate s true)).2.1, none⟩,
                rfl, rfl, by dsimp only []; omega, by dsimp only []; omega,
                fun q hq => by dsimp only [] at hq ⊢; have := hqlt q hq; omega, fun _ _ h => by cases h⟩
            | some ub =>
              rcases ub with ⟨u₀, b₀⟩
              have hulen : (evalTransducer (btState .orCode s).oracle
                  (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                  (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1.length = u₀.length + 1 := by
                cases hy : (evalTransducer (btState .orCode s).oracle
                    (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                    (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1 with
                | nil => simp [hy, unpairBit] at hu
                | cons hd tl =>
                  simp only [hy, unpairBit, Option.some.injEq, Prod.mk.injEq] at hu
                  rcases hu with ⟨rfl, rfl⟩; simp
              dsimp only []
              split_ifs with hlt hcs
              · refine ⟨⟨s, max (s + 1) (max (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s + 1)
                    ((evalTransducer (btState .orCode s).oracle
                      (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                      (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                  (evalTransducer (btState .orCode s).oracle
                    (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                    (decodeMReq (k₀ / 2)).1 (List.replicate s true)).2.1, none⟩,
                  rfl, rfl, by dsimp only []; omega, by dsimp only []; omega,
                  fun q hq => by dsimp only [] at hq ⊢; have := hqlt q hq; omega, fun _ _ h => by cases h⟩
              · refine ⟨⟨s, max (s + 1) (max (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s + 1)
                    ((evalTransducer (btState .orCode s).oracle
                      (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                      (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                  (evalTransducer (btState .orCode s).oracle
                    (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                    (decodeMReq (k₀ / 2)).1 (List.replicate s true)).2.1, none⟩,
                  rfl, rfl, by dsimp only []; omega, by dsimp only []; omega,
                  fun q hq => by dsimp only [] at hq ⊢; have := hqlt q hq; omega, fun _ _ h => by cases h⟩
              · refine ⟨⟨s, max (s + 1) (max (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s + 1)
                    ((evalTransducer (btState .orCode s).oracle
                      (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                      (decodeMReq (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                  (evalTransducer (btState .orCode s).oracle
                    (polyBound (decodeMReq (k₀ / 2)).2.1 (decodeMReq (k₀ / 2)).2.2 s)
                    (decodeMReq (k₀ / 2)).1 (List.replicate s true)).2.1, some (u₀, b₀)⟩,
                  rfl, rfl, by dsimp only []; omega, by dsimp only []; omega,
                  fun q hq => by dsimp only [] at hq ⊢; have := hqlt q hq; omega, fun u b h => ?_⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                dsimp only []
                omega
          | xorCode =>
            simp only []
            have hq1 := evalTransducer_queries_length_le (btState .xorCode s).oracle
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)
            have hq2 := evalProg_queries_length_le (btState .xorCode s).oracle
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (decodeTT1Req (k₀ / 2)).2.1 (List.replicate s true) []
            have hq3 := evalProg_queries_length_le (btState .xorCode s).oracle
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (decodeTT1Req (k₀ / 2)).2.2.1 (List.replicate s true) []
            have hl1 := evalTransducer_query_length_lt (btState .xorCode s).oracle
              (decodeTT1Req (k₀ / 2)).1
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (List.replicate s true)
            have hl2 := evalProg_query_length_lt (btState .xorCode s).oracle
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (decodeTT1Req (k₀ / 2)).2.1 (List.replicate s true) []
            have hl3 := evalProg_query_length_lt (btState .xorCode s).oracle
              (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
              (decodeTT1Req (k₀ / 2)).2.2.1 (List.replicate s true) []
            unfold evalTransducerQueries at hq1 hl1
            unfold evalProgQueries at hq2 hq3 hl2 hl3
            unfold reqQueryBudget at hbd; simp only [hev, ↓reduceIte] at hbd
            have hQlen :
                ((evalTransducer (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).2.1 ++
                  (evalProg (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).2.1 (List.replicate s true) []).2.1 ++
                  (evalProg (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).2.2.1 (List.replicate s true) []).2.1).length < 2 ^ s := by
              simp only [List.length_append]
              omega
            have hQlt : ∀ q ∈
                (evalTransducer (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).2.1 ++
                  (evalProg (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).2.1 (List.replicate s true) []).2.1 ++
                  (evalProg (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).2.2.1 (List.replicate s true) []).2.1,
                q.length < max (s + 1)
                  (max (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s + 1)
                    ((evalTransducer (btState .xorCode s).oracle
                      (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                      (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1.length + 1)) := by
              intro q hq
              simp only [List.mem_append] at hq
              rcases hq with (hq | hq) | hq
              · have := hl1 q hq; omega
              · have := hl2 q hq; omega
              · have := hl3 q hq; omega
            cases hu : unpairBit (evalTransducer (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1 with
            | none =>
              dsimp only []
              refine ⟨⟨s, max (s + 1)
                  (max (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s + 1)
                    ((evalTransducer (btState .xorCode s).oracle
                      (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                      (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                _, none⟩, rfl, rfl, by dsimp only []; omega, hQlen, hQlt, fun _ _ h => by cases h⟩
            | some ub =>
              rcases ub with ⟨u₀, b₀⟩
              have hulen : (evalTransducer (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                  (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1.length = u₀.length + 1 := by
                cases hy : (evalTransducer (btState .xorCode s).oracle
                    (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                    (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1 with
                | nil => simp [hy, unpairBit] at hu
                | cons hd tl =>
                  simp only [hy, unpairBit, Option.some.injEq, Prod.mk.injEq] at hu
                  rcases hu with ⟨rfl, rfl⟩; simp
              dsimp only []
              split_ifs with hlt
              · refine ⟨⟨s, max (s + 1)
                    (max (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s + 1)
                      ((evalTransducer (btState .xorCode s).oracle
                        (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                        (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                  _, none⟩, rfl, rfl, by dsimp only []; omega, hQlen, hQlt, fun _ _ h => by cases h⟩
              · refine ⟨⟨s, max (s + 1)
                    (max (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s + 1)
                      ((evalTransducer (btState .xorCode s).oracle
                        (polyBound (decodeTT1Req (k₀ / 2)).2.2.2.1 (decodeTT1Req (k₀ / 2)).2.2.2.2 s)
                        (decodeTT1Req (k₀ / 2)).1 (List.replicate s true)).1.length + 1)),
                  _, some (u₀, b₀)⟩, rfl, rfl, by dsimp only []; omega, hQlen, hQlt, fun u b h => ?_⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                dsimp only []
                omega
      rcases hnew with ⟨d₀, hd₀_eq, hd₀_stage, hd₀_bnd, hd₀_qlen, hd₀_qlt, hd₀_ban⟩
      have hact_rule : ∀ j, (applyDiagAction mode s k₀ (btState mode s)).active j =
          if j < k₀ then (btState mode s).active j
          else if j = k₀ then some d₀ else none := by
        intro j
        by_cases hjk : j < k₀
        · simp [applyDiagAction, hjk]
        · by_cases heq : j = k₀
          · subst heq; simpa [hjk] using hd₀_eq
          · simp [applyDiagAction, hjk, heq]
      constructor
      · intro k d hk
        rw [hact_rule k] at hk
        by_cases hkk : k < k₀
        · rw [ite_pos hkk] at hk
          have r := hprev.1 k d hk
          exact ⟨r.1, by omega, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩
        · rw [ite_neg hkk] at hk
          by_cases heq : k = k₀
          · rw [ite_pos heq, Option.some.injEq] at hk
            subst hk; subst heq
            rw [hd₀_stage]
            exact ⟨hspec.1, by omega, hd₀_stage ▸ hd₀_bnd, hd₀_stage ▸ hd₀_qlen,
              hd₀_qlt, fun u b h => hd₀_stage ▸ hd₀_ban u b h⟩
          · rw [ite_neg heq] at hk; cases hk
      · intro j k dj dk hjk hj hk
        rw [hact_rule j] at hj
        rw [hact_rule k] at hk
        by_cases hkk : k < k₀
        · have hjk0 : j < k₀ := lt_trans hjk hkk
          rw [ite_pos hjk0] at hj
          rw [ite_pos hkk] at hk
          exact hprev.2 j k dj dk hjk hj hk
        · rw [ite_neg hkk] at hk
          by_cases hkeq : k = k₀
          · rw [ite_pos hkeq, Option.some.injEq] at hk
            subst hk; subst hkeq
            rw [ite_pos hjk] at hj
            rw [hd₀_stage]
            exact hspec.2.2.1 j hjk dj hj
          · rw [ite_neg hkeq] at hk; cases hk

/-- Helper: `lastActiveDiag st s` returns `some d` for the unique largest active index `k_max ≤ s`,
and every active requirement `j` with `j < k_max` has `dj.bound < s`, while if `d` is active with
`s ≤ d.bound` then `lastActiveDiag st s = some d`! -/
theorem lastActiveDiag_spec {st : BTState} {s : Nat} (hinv : ActiveInv st (s + 1)) :
    ((lastActiveQueries st s).length < 2 ^ s ∨ lastActiveQueries st s = []) ∧
    (∀ k d, st.active k = some d → s ≤ d.bound → lastActiveDiag st s = some d) := by
  have hmax : ∀ k d, st.active k = some d →
      ∃ kmax dmax, lastActiveDiag st s = some dmax ∧ st.active kmax = some dmax ∧ k ≤ kmax := by
    intro k d hk
    have hks : k ≤ s := by
      have r := hinv.1 k d hk; omega
    have hex : ∃ x ∈ (List.range (s + 1)).reverse, (st.active x).isSome = true :=
      ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), by simp [hk]⟩
    cases hf : (List.range (s + 1)).reverse.find? (fun x => (st.active x).isSome) with
    | none =>
      rcases hex with ⟨x, hxmem, hxpred⟩
      have := List.find?_eq_none.mp hf x hxmem
      simp [hxpred] at this
    | some km =>
      have hkm_pred := List.find?_some (p := fun x => (st.active x).isSome) hf
      cases hdm : st.active km with
      | none => simp [hdm] at hkm_pred
      | some dmax =>
        refine ⟨km, dmax, by simp [lastActiveDiag, hf, hdm], hdm, ?_⟩
        by_contra hlt
        have hkm_lt : km < k := by omega
        -- In `(List.range (s + 1)).reverse`, `k` appears strictly BEFORE `km` because `km < k ≤ s`!
        -- Prove via `List.find?_eq_some_iff_append`: any element before `km` fails the predicate.
        obtain ⟨_, pre, suf, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hf
        have hkpre : k ∈ pre := by
          have hp : ((List.range (s + 1)).reverse).Pairwise (· > ·) := by
            rw [List.pairwise_reverse]
            exact List.pairwise_lt_range
          rw [hsplit] at hp
          have hkmem : k ∈ pre ++ km :: suf := by
            rw [← hsplit]; exact List.mem_reverse.mpr (List.mem_range.mpr (by omega))
          simp only [List.mem_append, List.mem_cons] at hkmem
          rcases hkmem with hkp | rfl | hksuf
          · exact hkp
          · omega
          · have hkm_suf := (List.pairwise_append.mp hp).2.1
            have hgt := (List.pairwise_cons.mp hkm_suf).1 k hksuf
            omega
        have hfalse := hpre k hkpre
        simp [hk] at hfalse
  constructor
  · cases hl : lastActiveDiag st s with
    | none => exact Or.inr (by simp [lastActiveQueries, hl])
    | some d =>
      unfold lastActiveDiag at hl
      cases hf : (List.range (s + 1)).reverse.find? (fun k => (st.active k).isSome) with
      | none => simp [hf] at hl
      | some km =>
        simp only [hf] at hl
        have r := hinv.1 km d hl
        left
        have hpow : 2 ^ d.actStage ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [lastActiveQueries, lastActiveDiag, hf, hl]
        omega
  · intro k d hk hbd
    obtain ⟨km, dmax, hlast, hkm, hle⟩ := hmax k d hk
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [hk] at hkm; cases hkm; exact hlast
    · have hnest := hinv.2 k km d dmax hlt hk hkm
      have rmax := hinv.1 km dmax hkm
      omega

/-- Exact query-footprint preservation for any active requirement `k` while it stays uninjured:
if `(btMidState mode t).active k = some d` and `st.active k` remains `some d` at every half-stage
from `2 * d.actStage + 1` through `T`, then `(btHalfState mode T).oracle` agrees with
`(btState mode d.actStage).oracle` on every query `q ∈ d.queries`! -/
theorem active_queries_preserved (mode : CodingMode) (k s₀ : Nat) (d : ActiveDiag)
    (_hinit : (btMidState mode s₀).active k = some d)
    (hstage : d.actStage = s₀)
    (hstart : ∀ q ∈ d.queries, (btMidState mode s₀).oracle q = (btState mode s₀).oracle q) :
    ∀ T ≥ 2 * s₀ + 1,
      (∀ t, 2 * s₀ + 1 ≤ t → t ≤ T → (btHalfState mode t).active k = some d) →
      ∀ q ∈ d.queries, (btHalfState mode T).oracle q = (btState mode s₀).oracle q := by
  intro T hT hstay
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hT
  clear hT
  induction delta with
  | zero => exact hstart
  | succ m ih =>
    intro q hq
    have hstep : 2 * s₀ + 1 + (m + 1) = (2 * s₀ + 1 + m) + 1 := by omega
    rw [hstep]
    have hprev := ih (fun t ht1 ht2 => hstay t ht1 (by omega)) q hq
    rw [← hprev]
    set t := 2 * s₀ + 1 + m
    have hakt : (btHalfState mode t).active k = some d := hstay t (by omega) (by omega)
    have hakt1 : (btHalfState mode (t + 1)).active k = some d := hstay (t + 1) (by omega) (by omega)
    rw [btHalfState]
    by_cases hev : t % 2 = 0
    · rw [ite_pos hev]
      -- Even step `t = 2 * s` (with `s = t / 2 > s₀`): `btDiagHalfStep`.
      set s := t / 2
      have hts : t = 2 * s := by omega
      have hs_eq : btHalfState mode t = btState mode s := by rw [hts]; rfl
      unfold btDiagHalfStep
      cases hp : pickReadyReq mode (btHalfState mode t) s with
      | none => rfl
      | some k' =>
        have hspec := pickReadyReq_spec hp
        have hkk' : k < k' := by
          have hact' : (applyDiagAction mode s k' (btHalfState mode t)).active k = some d := by
            have h1 := hakt1
            rw [btHalfState, ite_pos hev] at h1
            change (btDiagHalfStep mode s (btHalfState mode t)).1.active k = some d at h1
            simpa [btDiagHalfStep, hp] using h1
          by_contra hge
          by_cases heq : k = k'
          · subst heq; rw [hakt] at hspec; cases hspec.2.1
          · have : ¬(k < k') := hge
            simp [applyDiagAction, this, heq] at hact'
        have hbnd_lt_s : d.bound < s := hspec.2.2.1 k hkk' d hakt
        have hinv := (btState_activeInv mode s).1
        rw [← hs_eq] at hinv
        have hqlt : q.length < d.bound := (hinv.1 k d hakt).2.2.2.2.1 q hq
        have hma := applyDiagAction_mono_and_len mode s k' (btHalfState mode t) hspec.2.2.2
        by_contra hchg
        have hgt := (hma.2 q hchg).1
        omega
    · rw [ite_neg hev]
      -- Odd step `t = 2 * s + 1` (with `s = t / 2 ≥ s₀`): `btCodeHalfStep`.
      set s := t / 2
      have hts : t = 2 * s + 1 := by omega
      have hmid_eq : btHalfState mode t = btMidState mode s := by rw [hts]; rfl
      have hinv := (btState_activeInv mode s).2
      rw [← hmid_eq] at hinv
      have hqlt : q.length < d.bound := (hinv.1 k d hakt).2.2.2.2.1 q hq
      unfold btCodeHalfStep
      by_cases hsb : s ≤ d.bound
      · have hlast := (lastActiveDiag_spec hinv).2 k d hakt hsb
        have hqprot : lastActiveQueries (btHalfState mode t) s = d.queries := by
          simp [lastActiveQueries, hlast]
        have hqlen : (lastActiveQueries (btHalfState mode t) s).length < 2 ^ s := by
          rw [hqprot]
          have h1 := (hinv.1 k d hakt).2.2.2.1
          have h2 : 2 ^ d.actStage ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        by_contra hchg
        obtain ⟨u, b, w, hqeq, hulen, _, hb, hw, _⟩ :=
          (btCodeOracle_mono_and_spec s (btHalfState mode t)).2 q hchg
        have hws := @findUnqueriedWord_spec s (tagCode u b) (lastActiveQueries (btHalfState mode t) s)
          hqlen (fun _ _ _ _ h => (tagCode_injective h).2.2)
        have hnotmem : tagCode u b w ∉ d.queries := by
          rw [hw, ← hqprot]
          exact hws.2
        rw [← hqeq] at hnotmem
        exact hnotmem hq
      · by_contra hchg
        obtain ⟨_, _, _, _, _, _, _, _, hgt⟩ :=
          (btCodeOracle_mono_and_spec s (btHalfState mode t)).2 q hchg
        omega

/-- Exact global coding theorem: for EVERY `u : Word`, both `orCodingWitness` and
`xorCodingWitness` equal `univNP (btLimitOracle mode) u`! -/
theorem btLimitOracle_global_coding (mode : CodingMode) (u : Word) :
    univNP (btLimitOracle mode) u = orCodingWitness (btLimitOracle mode) u ∧
    univNP (btLimitOracle mode) u = xorCodingWitness (btLimitOracle mode) u := by
  set s := u.length
  -- At stage `s`, `btMidState mode s` agrees with `btLimitOracle mode` on all strings `< s`,
  -- so `univNP (btLimitOracle mode) u = univNP (btMidState mode s).oracle u`.
  have huniv : univNP (btLimitOracle mode) u = univNP (btMidState mode s).oracle u := by
    apply univNP_congr_lt
    intro q hq
    have h1 := btHalfState_eq_limitOracle mode q (2 * s + 1) (by omega)
    exact h1.symm
  -- Also no `tagCode u b w` was set in `btMidState mode s`!
  have hfresh : ∀ b w, (btMidState mode s).oracle (tagCode u b w) = false := by
    have h0 := (btState_fresh_lanes mode s).2.2 u
    rw [btMidState_eq, btDiagHalfStep]
    cases hp : pickReadyReq mode (btState mode s) s with
    | none => intro b w; exact h0 b w (le_refl s)
    | some k =>
      intro b w
      have hma := applyDiagAction_mono_and_len mode s k (btState mode s) (pickReadyReq_spec hp).2.2.2
      by_contra hne
      have hchg : (applyDiagAction mode s k (btState mode s)).oracle (tagCode u b w) ≠
          (btState mode s).oracle (tagCode u b w) := by rw [h0 b w (le_refl s)]; exact hne
      exact (hma.2 _ hchg).2.1 u b w rfl
  -- And `btLimitOracle mode (tagCode u b w) = btCodeOracle s (btMidState mode s) (tagCode u b w)`.
  have hlim_code : ∀ b w, btLimitOracle mode (tagCode u b w) =
      btCodeOracle s (btMidState mode s) (tagCode u b w) := by
    intro b w
    rw [(btLimitOracle_lanes mode).2.2 u b w, btState_succ_eq, btCodeHalfStep]
  have hinv := (btState_activeInv mode s).2
  set bStar := chooseCodingHalf (lastActiveBan (btMidState mode s) s) u
  set wStar := findUnqueriedWord s (tagCode u bStar) (lastActiveQueries (btMidState mode s) s)
  have hwStar_len : wStar.length = s := by
    rcases (lastActiveDiag_spec hinv).1 with hlt | hemp
    · exact (findUnqueriedWord_spec hlt (fun _ _ _ _ h => (tagCode_injective h).2.2)).1
    · have hlt : (lastActiveQueries (btMidState mode s) s).length < 2 ^ s := by
        rw [hemp]; simp
      exact (findUnqueriedWord_spec hlt (fun _ _ _ _ h => (tagCode_injective h).2.2)).1
  cases hans : univNP (btMidState mode s).oracle u with
  | false =>
    have hnone : ∀ b, codedSet (btLimitOracle mode) (pairBit u b) = false := by
      intro b
      cases hc : codedSet (btLimitOracle mode) (pairBit u b) with
      | false => rfl
      | true =>
        obtain ⟨w, _, hwO⟩ := (codedSet_pairBit_iff _ u b).mp hc
        rw [hlim_code] at hwO
        unfold btCodeOracle at hwO
        rw [ite_neg (by rw [hfresh b w]; simp)] at hwO
        simp only [tagCode, unpairWord_pairWord] at hwO
        rw [ite_neg (by simp [hans])] at hwO
        cases hwO
    rw [huniv, hans]
    simp [orCodingWitness, xorCodingWitness, hnone false, hnone true]
  | true =>
    have hpos : codedSet (btLimitOracle mode) (pairBit u bStar) = true := by
      rw [codedSet_pairBit_iff]
      refine ⟨wStar, hwStar_len, ?_⟩
      rw [hlim_code]
      unfold btCodeOracle
      rw [ite_neg (by rw [hfresh bStar wStar]; simp)]
      simp only [tagCode, unpairWord_pairWord]
      have hcond : u.length = s ∧ univNP (btMidState mode s).oracle u = true := ⟨rfl, hans⟩
      rw [ite_pos hcond]
      simp [bStar, wStar]
    have hneg : codedSet (btLimitOracle mode) (pairBit u (!bStar)) = false := by
      cases hc : codedSet (btLimitOracle mode) (pairBit u (!bStar)) with
      | false => rfl
      | true =>
        obtain ⟨w, _, hwO⟩ := (codedSet_pairBit_iff _ u (!bStar)).mp hc
        rw [hlim_code] at hwO
        unfold btCodeOracle at hwO
        rw [ite_neg (by rw [hfresh (!bStar) w]; simp)] at hwO
        simp only [tagCode, unpairWord_pairWord] at hwO
        have hcond : u.length = s ∧ univNP (btMidState mode s).oracle u = true := ⟨rfl, hans⟩
        rw [ite_pos hcond] at hwO
        have hdec := of_decide_eq_true hwO
        have hcontra : (!bStar) ≠ bStar := by
          generalize bStar = bb; cases bb <;> decide
        exact absurd hdec.1 hcontra
    rw [huniv, hans]
    have hcases : ∀ b0 : Bool,
        codedSet (btLimitOracle mode) (pairBit u b0) = true →
        codedSet (btLimitOracle mode) (pairBit u (!b0)) = false →
        true = orCodingWitness (btLimitOracle mode) u ∧
        true = xorCodingWitness (btLimitOracle mode) u := by
      intro b0 h1 h2
      cases b0 with
      | false =>
        simp only [Bool.not_false] at h2
        simp [orCodingWitness, xorCodingWitness, h1, h2]
      | true =>
        simp only [Bool.not_true] at h2
        simp [orCodingWitness, xorCodingWitness, h1, h2]
    exact hcases bStar hpos hneg

/-! ### Cascading Injury Budget, Stabilization, and `PriorityRun` Instantiation -/

/-- Finite set of logical stages `< N` at which diagonalization requirement `k` acts. -/
def diagActsBelow (mode : CodingMode) (k N : Nat) : Finset Nat :=
  (Finset.range N).filter fun s => btDiagActed mode s = some k

/-- Potential-function proof of the cascading injury budget at every finite horizon `N`:
`card(diagActsBelow k N) + credit(k, N) ≤ 1 + ∑_{j < k} card(diagActsBelow j N)`. -/
theorem diagActsBelow_potential (mode : CodingMode) (k N : Nat) :
    (diagActsBelow mode k N).card + (if ((btState mode N).active k).isSome then 0 else 1) ≤
      1 + ∑ j ∈ Finset.range k, (diagActsBelow mode j N).card := by
  induction N with
  | zero =>
    simp [diagActsBelow, btState, btHalfState, btInitState]
  | succ s ih =>
    have hstep_card : ∀ j, (diagActsBelow mode j (s + 1)).card =
        (diagActsBelow mode j s).card + (if btDiagActed mode s = some j then 1 else 0) := by
      intro j
      unfold diagActsBelow
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : s ∉ (Finset.range s).filter (fun s' => btDiagActed mode s' = some j) := by
        simp
      split_ifs with hact
      · rw [Finset.card_insert_of_notMem hnot]
      · simp
    have hsum_step : ∑ j ∈ Finset.range k, (diagActsBelow mode j (s + 1)).card =
        (∑ j ∈ Finset.range k, (diagActsBelow mode j s).card) +
        (∑ j ∈ Finset.range k, if btDiagActed mode s = some j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hstep_card j
    have hact_upd : (btState mode (s + 1)).active k =
        match btDiagActed mode s with
        | none => (btState mode s).active k
        | some m =>
          if k < m then (btState mode s).active k
          else if k = m then (applyDiagAction mode s m (btState mode s)).active m
          else none := by
      rw [btState_succ_active, btMidState_eq, btDiagHalfStep]
      unfold btDiagActed
      cases hp : pickReadyReq mode (btState mode s) s with
      | none => rfl
      | some m =>
        simp only [applyDiagAction]
        by_cases hkm : k < m
        · simp [hkm]
        · by_cases hkeq : k = m
          · subst hkeq; simp
          · simp [hkm, hkeq]
    rw [hstep_card k, hsum_step, hact_upd]
    cases hp : btDiagActed mode s with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
      exact ih
    | some m =>
      by_cases hmk : m < k
      · have hne : some m ≠ some k := by intro h; cases h; omega
        have hsum1 : ∑ j ∈ Finset.range k, (if some m = some j then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [Option.some.injEq, Ne.symm hjm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hmk) hnot
        have hnotlt : ¬(k < m) := by omega
        have hneq : k ≠ m := by omega
        simp only [hne, ↓reduceIte, add_zero, hsum1, hnotlt, hneq, Option.isSome_none,
          Bool.false_eq_true]
        omega
      · by_cases hmeq : m = k
        · subst hmeq
          have hwas_none : (btState mode s).active m = none := (pickReadyReq_spec hp).2.1
          have his_some : ((applyDiagAction mode s m (btState mode s)).active m).isSome = true := by
            simp [applyDiagAction]
          have hsum0 : ∑ j ∈ Finset.range m, (if some m = some j then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            have hne : some m ≠ some j := by intro h; cases h; omega
            simp [hne]
          simp only [↓reduceIte, hsum0, add_zero, lt_irrefl, his_some]
          rw [hwas_none] at ih
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ih
          omega
        · have hkm : k < m := by omega
          have hne : some m ≠ some k := by intro h; cases h; omega
          have hsum0 : ∑ j ∈ Finset.range k, (if some m = some j then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            have hnej : some m ≠ some j := by intro h; cases h; omega
            simp [hnej]
          simp only [hne, ↓reduceIte, add_zero, hsum0, hkm]
          exact ih

/-- Concrete cascading upper bound on actions up to every finite horizon `N`:
`(diagActsBelow mode k N).card ≤ 2 ^ k` and total higher-priority injuries `≤ 2 ^ k - 1`. -/
theorem diagActsBelow_card_le (mode : CodingMode) (N : Nat) :
    ∀ k, (diagActsBelow mode k N).card ≤ 2 ^ k ∧
      ∑ j ∈ Finset.range k, (diagActsBelow mode j N).card ≤ 2 ^ k - 1 := by
  apply bt94_cascading_injury_budget (fun k => (diagActsBelow mode k N).card)
  intro k
  have hp := diagActsBelow_potential mode k N
  omega

/-- Elementary stabilization of a bounded monotone sequence `g : Nat → Nat`. -/
private theorem bounded_mono_stabilizes (g : Nat → Nat) (B : Nat)
    (hmono : ∀ n, g n ≤ g (n + 1)) (hbd : ∀ n, g n ≤ B) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, g n = g N₀ := by
  have hmono_le : ∀ a b, a ≤ b → g a ≤ g b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (hmono (a + m))
  have haux : ∀ m : Nat, ∀ start : Nat, B - g start ≤ m →
      ∃ N₀ ≥ start, ∀ n ≥ N₀, g n = g N₀ := by
    intro m
    induction m with
    | zero =>
      intro start h0
      refine ⟨start, le_refl _, fun n hn => ?_⟩
      have h1 := hmono_le start n hn
      have h2 := hbd n
      have h3 := hbd start
      omega
    | succ d ih =>
      intro start hle
      by_cases hall : ∀ n ≥ start, g n = g start
      · exact ⟨start, le_refl _, hall⟩
      · push Not at hall
        rcases hall with ⟨n₁, hn₁, hne⟩
        have hgt : g start < g n₁ := lt_of_le_of_ne (hmono_le start n₁ hn₁) (Ne.symm hne)
        have hbd1 := hbd n₁
        obtain ⟨N₀, hN₀, hst⟩ := ih n₁ (by omega)
        exact ⟨N₀, le_trans hn₁ hN₀, hst⟩
  obtain ⟨N₀, _, hst⟩ := haux B 0 (by omega)
  exact ⟨N₀, hst⟩

/-- Existence of a finite horizon `N₀` capturing all action stages of diagonalization requirement `k`. -/
theorem exists_diagAction_horizon (mode : CodingMode) (k : Nat) :
    ∃ N₀ : Nat, ∀ s, btDiagActed mode s = some k → s < N₀ := by
  have hmono : ∀ n, (diagActsBelow mode k n).card ≤ (diagActsBelow mode k (n + 1)).card := by
    intro n
    apply Finset.card_le_card
    intro x hx
    simp only [diagActsBelow, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  obtain ⟨N₀, hstab⟩ := bounded_mono_stabilizes (fun n => (diagActsBelow mode k n).card) (2 ^ k)
    hmono (fun n => (diagActsBelow_card_le mode n k).1)
  refine ⟨N₀, fun s hs => ?_⟩
  by_contra hge
  have hle : N₀ ≤ s := by omega
  have hsub : diagActsBelow mode k s ⊂ diagActsBelow mode k (s + 1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [diagActsBelow, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · have hmem : s ∈ diagActsBelow mode k (s + 1) := by
        simp [diagActsBelow, hs]
      rw [← heq] at hmem
      simp [diagActsBelow] at hmem
  have hlt := Finset.card_lt_card hsub
  have h1 := hstab s hle
  have h2 := hstab (s + 1) (by omega)
  omega

/-- Concrete finite set of all half-stages `2 * s` where diagonalization requirement `k` acts. -/
noncomputable def diagActionHalfStages (mode : CodingMode) (k : Nat) : Finset Nat :=
  let N₀ := Classical.choose (exists_diagAction_horizon mode k)
  (diagActsBelow mode k N₀).image (2 * ·)

/-- `diagActionHalfStages mode k` has cardinality `≤ 2 ^ k` and contains every `2 * s` where `k` acts. -/
theorem diagActionHalfStages_spec (mode : CodingMode) (k : Nat) :
    (diagActionHalfStages mode k).card ≤ 2 ^ k ∧
    (∀ s, btDiagActed mode s = some k → 2 * s ∈ diagActionHalfStages mode k) := by
  let N₀ := Classical.choose (exists_diagAction_horizon mode k)
  have hN₀ := Classical.choose_spec (exists_diagAction_horizon mode k)
  refine ⟨le_trans Finset.card_image_le (diagActsBelow_card_le mode N₀ k).1, fun s hs => ?_⟩
  unfold diagActionHalfStages
  exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN₀ s hs), hs⟩, rfl⟩

/-- Concrete `PriorityRun` instance from `BT94PriorityInjuryFrameworkCore` for `mode`:
- Even priority `2 * k` = diagonalization requirement `D_k` (budget `2 ^ k`);
- Odd priority `2 * m + 1` = coding requirement `C_m` (budget `1`, acting once at half-stage `2 * m + 1`). -/
noncomputable def buildBT94Run (mode : CodingMode) : PriorityRun where
  stages := fun t =>
    let s := t / 2
    let st := btHalfState mode t
    let actedOpt : Option Nat :=
      if t % 2 = 0 then (btDiagActed mode s).map (2 * ·)
      else some (2 * s + 1)
    let restr : Nat → Restraint := fun p =>
      if p % 2 = 0 then
        match st.active (p / 2) with
        | none => ⟨0⟩
        | some d => ⟨min d.bound (s + 1)⟩
      else
        if p / 2 < s then ⟨p / 2 + 1⟩ else ⟨0⟩
    ⟨t, st.oracle, restr, actedOpt, s + 1⟩
  stage_index := fun _ => rfl
  idle_preserves := fun t hnone q => by
    dsimp only [] at hnone ⊢
    by_cases hev : t % 2 = 0
    · rw [ite_pos hev] at hnone
      rw [btHalfState, ite_pos hev]
      have hpick : pickReadyReq mode (btHalfState mode t) (t / 2) = none := by
        have ht2 : t = 2 * (t / 2) := by omega
        have heq : btDiagActed mode (t / 2) = none := by
          cases hd : btDiagActed mode (t / 2) with
          | none => rfl
          | some k => simp [hd] at hnone
        unfold btDiagActed btState at heq
        rwa [← ht2] at heq
      simp [btDiagHalfStep, hpick]
    · rw [ite_neg hev] at hnone
      cases hnone
  mod_preserves_below := fun t q hq =>
    (btHalfState_step_mono_and_len mode t).2 q hq
  respects_higher_restraint := fun t j p hact hpj => by
    dsimp only [] at hact ⊢
    by_cases hp : p % 2 = 0
    · rw [ite_pos hp]
      cases ha : (btHalfState mode t).active (p / 2) with
      | none => simp
      | some d => exact Nat.min_le_right _ _
    · rw [ite_neg hp]
      by_cases hlt : p / 2 < t / 2
      · rw [ite_pos hlt]; dsimp only []; omega
      · rw [ite_neg hlt]; dsimp only []; omega
  restraint_preserved_uninjured := fun t p hno => by
    dsimp only []
    by_cases hp : p % 2 = 0
    · rw [ite_pos hp, ite_pos hp]
      by_cases hev : t % 2 = 0
      · have hact_eq : (btHalfState mode (t + 1)).active (p / 2) =
            (btHalfState mode t).active (p / 2) := by
          have ht2 : t = 2 * (t / 2) := by omega
          rw [btHalfState, ite_pos hev, btDiagHalfStep]
          cases hpick : pickReadyReq mode (btHalfState mode t) (t / 2) with
          | none => rfl
          | some k =>
            have hact : (if t % 2 = 0 then (btDiagActed mode (t / 2)).map (2 * ·)
                else some (2 * (t / 2) + 1)) = some (2 * k) := by
              rw [ite_pos hev]
              have hda : btDiagActed mode (t / 2) = some k := by
                unfold btDiagActed btState; rwa [← ht2]
              simp [hda]
            have hgt : p < 2 * k := by
              by_contra hle
              exact hno (2 * k) (by omega) hact
            have hpk : p / 2 < k := by omega
            simp [applyDiagAction, hpk]
        rw [hact_eq]
        cases (btHalfState mode t).active (p / 2) with
        | none => simp
        | some d =>
          have hle : t / 2 + 1 ≤ (t + 1) / 2 + 1 := by omega
          exact min_le_min_left d.bound hle
      · have hact_eq : (btHalfState mode (t + 1)).active (p / 2) =
            (btHalfState mode t).active (p / 2) := by
          rw [btHalfState, ite_neg hev, btCodeHalfStep]
        rw [hact_eq]
        cases (btHalfState mode t).active (p / 2) with
        | none => simp
        | some d =>
          have hle : t / 2 + 1 ≤ (t + 1) / 2 + 1 := by omega
          exact min_le_min_left d.bound hle
    · rw [ite_neg hp, ite_neg hp]
      by_cases h1 : p / 2 < t / 2
      · have h2 : p / 2 < (t + 1) / 2 := by omega
        rw [ite_pos h1, ite_pos h2]
      · rw [ite_neg h1]; dsimp only []; omega
  actionBudget := fun p => if p % 2 = 0 then 2 ^ (p / 2) else 1
  actionStages := fun p => if p % 2 = 0 then diagActionHalfStages mode (p / 2) else {p}
  actionStages_card_le := fun p => by
    split_ifs with hp
    · exact (diagActionHalfStages_spec mode (p / 2)).1
    · simp
  acted_mem_actionStages := fun t p hact => by
    dsimp only [] at hact
    split_ifs at hact with hev
    · cases hda : btDiagActed mode (t / 2) with
      | none => simp [hda] at hact
      | some k =>
        simp only [hda, Option.map_some, Option.some.injEq] at hact
        subst hact
        have hp0 : (2 * k) % 2 = 0 := by omega
        have hpd : (2 * k) / 2 = k := by omega
        have ht2 : 2 * (t / 2) = t := by omega
        rw [ite_pos hp0, hpd, ← ht2]
        exact (diagActionHalfStages_spec mode k).2 (t / 2) hda
    · simp only [Option.some.injEq] at hact
      subst hact
      have hp1 : (2 * (t / 2) + 1) % 2 ≠ 0 := by omega
      rw [ite_neg hp1, Finset.mem_singleton]
      omega
  length_separation := fun L => by
    refine ⟨2 * L + 2, fun t j hact hge => ?_⟩
    dsimp only [] at hact ⊢
    split_ifs at hact with hev
    · cases hda : btDiagActed mode (t / 2) with
      | none => simp [hda] at hact
      | some k =>
        simp only [hda, Option.map_some, Option.some.injEq] at hact
        subst hact
        have hks : k ≤ t / 2 := (pickReadyReq_spec hda).1
        omega
    · simp only [Option.some.injEq] at hact
      omega

/-- The `PriorityRun.limitOracle` of `buildBT94Run mode` equals `btLimitOracle mode` identically! -/
theorem buildBT94Run_limitOracle_eq (mode : CodingMode) :
    (buildBT94Run mode).limitOracle = btLimitOracle mode := by
  funext q
  obtain ⟨S, hS⟩ := (buildBT94Run mode).limitOracle_stabilizes q
  let M := max S (2 * q.length)
  have h1 := hS M (le_max_left _ _)
  have h2 := btHalfState_eq_limitOracle mode q M (le_max_right _ _)
  exact h1.symm.trans h2

/-- Exact injury-budget bound for diagonalization requirements in `buildBT94Run mode`:
every requirement `k` has at most `2 ^ k` total actions and suffers at most `2 ^ k - 1`
higher-priority diagonalization injuries (`diagInjurySet`). -/
noncomputable def diagInjurySet (mode : CodingMode) (k : Nat) : Finset Nat :=
  (Finset.range k).biUnion (diagActionHalfStages mode)

/-- Cardinality bound `(diagInjurySet mode k).card ≤ 2 ^ k - 1`. -/
theorem diagInjurySet_card_le (mode : CodingMode) (k : Nat) :
    (diagInjurySet mode k).card ≤ 2 ^ k - 1 := by
  unfold diagInjurySet
  calc ((Finset.range k).biUnion (diagActionHalfStages mode)).card
      ≤ ∑ j ∈ Finset.range k, (diagActionHalfStages mode j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
        Finset.sum_le_sum fun j _ => (diagActionHalfStages_spec mode j).1
    _ = 2 ^ k - 1 := sum_two_pow_range k

/-- Permanent diagonalization stabilization: every diagonalization requirement `k` reaches a
final logical stage `s*` at which it holds an active record `d` (`d.actStage = s*`) that is NEVER
injured at any half-stage `t ≥ 2 * s* + 1`, with all its queries `Q` preserved identically into
`btLimitOracle mode`! -/
theorem diagReq_stabilizes_active (mode : CodingMode) (k : Nat) :
    ∃ (sStar : Nat) (d : ActiveDiag),
      (btMidState mode sStar).active k = some d ∧
      d.actStage = sStar ∧
      btDiagActed mode sStar = some k ∧
      (∀ t ≥ 2 * sStar + 1, (btHalfState mode t).active k = some d) ∧
      (∀ q ∈ d.queries, btLimitOracle mode q = (btState mode sStar).oracle q) := by
  let run := buildBT94Run mode
  let S₀ := run.finalStage (2 * k) / 2 + 1
  -- No requirement `j < k` ever acts at any logical stage `s ≥ S₀`!
  have hno_le : ∀ s ≥ S₀, ∀ j ≤ k, btDiagActed mode s ≠ some j := by
    intro s hs j hjk hda
    have hact : (run.stages (2 * s)).acted = some (2 * j) := by
      dsimp [run, buildBT94Run]
      have hm : (2 * s) % 2 = 0 := by omega
      have hd : (2 * s) / 2 = s := by omega
      simp [hm, hd, hda]
    exact run.no_le_action_after_final (2 * k) (2 * s) (by omega) (2 * j) (by omega) hact
  -- Therefore `(btState mode S₀).active k` MUST be `some d`!
  have hact_some : ∃ d, (btState mode S₀).active k = some d := by
    cases hk : (btState mode S₀).active k with
    | some d => exact ⟨d, rfl⟩
    | none =>
      exfalso
      -- Since no `j ≤ k` acts at any stage `≥ S₀`, `(btState mode s).active j` is constant for `j ≤ k`!
      have hconst : ∀ s ≥ S₀, ∀ j ≤ k, (btState mode s).active j = (btState mode S₀).active j := by
        intro s hs
        obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs
        induction delta with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro j hjk
          have hstep : S₀ + (m + 1) = S₀ + m + 1 := by omega
          rw [hstep, btState_succ_active, btMidState_eq, btDiagHalfStep]
          cases hp : pickReadyReq mode (btState mode (S₀ + m)) (S₀ + m) with
          | none => exact ih j hjk
          | some k' =>
            have hk'_gt : k < k' := by
              by_contra hle
              exact hno_le (S₀ + m) (by omega) k' (by omega) hp
            have hjk' : j < k' := by omega
            simp only [applyDiagAction]
            rw [ite_pos hjk']
            exact ih j hjk
      -- Pick a stage `s₁ ≥ max S₀ k` strictly exceeding all higher bounds and `reqQueryBudget + 2 < 2^s₁`.
      let B_hi : Nat := ∑ j ∈ Finset.range k,
        match (btState mode S₀).active j with
        | none => 0
        | some dj => dj.bound
      let B := max (max S₀ k) (B_hi + 1)
      have hex_s1 : ∃ s₁ ≥ B, reqQueryBudget mode k s₁ + 2 < 2 ^ s₁ := by
        unfold reqQueryBudget
        by_cases hev : k % 2 = 0
        · simp only [hev, ↓reduceIte]
          rcases exists_two_pow_gt_poly 1 (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 B with
            ⟨n, hnB, hgt⟩
          simp only [Nat.one_mul] at hgt
          exact ⟨n, hnB, hgt⟩
        · simp only [hev, ↓reduceIte]
          cases mode with
          | orCode =>
            rcases exists_two_pow_gt_poly 1 (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 B with
              ⟨n, hnB, hgt⟩
            simp only [Nat.one_mul] at hgt
            exact ⟨n, hnB, hgt⟩
          | xorCode =>
            rcases exists_two_pow_gt_poly 3
                (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 B with
              ⟨n, hnB, hgt⟩
            exact ⟨n, hnB, hgt⟩
      rcases hex_s1 with ⟨s₁, hs₁B, hs₁pow⟩
      have hready_k : isReqReady mode (btState mode s₁) s₁ k = true := by
        unfold isReqReady
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range,
          decide_eq_true_eq]
        refine ⟨⟨by rw [hconst s₁ (by omega) k (le_refl k), hk], fun j hjk => ?_⟩, hs₁pow⟩
        rw [hconst s₁ (by omega) j (by omega)]
        cases hj : (btState mode S₀).active j with
        | none => simp
        | some dj =>
          simp only [decide_eq_true_eq]
          have hle : dj.bound ≤ B_hi := by
            have h1 := Finset.single_le_sum (f := fun i =>
                match (btState mode S₀).active i with | none => 0 | some di => di.bound)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjk)
            simpa [hj] using h1
          omega
      have hsome : (pickReadyReq mode (btState mode s₁) s₁).isSome = true := by
        unfold pickReadyReq
        exact List.find?_isSome.mpr ⟨k, List.mem_range.mpr (by omega), hready_k⟩
      cases hp : pickReadyReq mode (btState mode s₁) s₁ with
      | none => rw [hp] at hsome; simp at hsome
      | some k' =>
        -- `k'` is the FIRST ready element in `List.range (s₁ + 1)`, so `k' ≤ k`!
        have hk'_le : k' ≤ k := by
          by_contra hgt
          have hlt : k < k' := by omega
          unfold pickReadyReq at hp
          obtain ⟨_, pre, suf, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hp
          have hp_ord : (List.range (s₁ + 1)).Pairwise (· < ·) := List.pairwise_lt_range
          rw [hsplit] at hp_ord
          have hkmem : k ∈ pre ++ k' :: suf := by
            rw [← hsplit]; exact List.mem_range.mpr (by omega)
          simp only [List.mem_append, List.mem_cons] at hkmem
          rcases hkmem with hkp | rfl | hksuf
          · have hf := hpre k hkp
            rw [hready_k] at hf; simp at hf
          · omega
          · have hk'_suf := (List.pairwise_append.mp hp_ord).2.1
            have hlt2 := (List.pairwise_cons.mp hk'_suf).1 k hksuf
            omega
        exact hno_le s₁ (by omega) k' hk'_le hp
  rcases hact_some with ⟨d, hdS₀⟩
  -- Trace back to `sStar := d.actStage`: show `k` acted at `sStar` producing `d` and stayed `some d`
  -- forever from `2 * sStar + 1` onward!
  have htrace : ∀ s, (btState mode s).active k = some d →
      btDiagActed mode d.actStage = some k ∧
      (btMidState mode d.actStage).active k = some d ∧
      (∀ t, 2 * d.actStage + 1 ≤ t → t ≤ 2 * s → (btHalfState mode t).active k = some d) := by
    intro s
    induction s with
    | zero =>
      intro h; simp [btState, btHalfState, btInitState] at h
    | succ m ih =>
      intro hm1
      have hmid_orig : (btMidState mode m).active k = some d := by
        rwa [btState_succ_active] at hm1
      have hmid := hmid_orig
      rw [btMidState_eq, btDiagHalfStep] at hmid
      cases hp : pickReadyReq mode (btState mode m) m with
      | none =>
        have hprev : (btState mode m).active k = some d := by simpa [hp] using hmid
        obtain ⟨hact, hmid0, hstay⟩ := ih hprev
        refine ⟨hact, hmid0, fun t ht1 ht2 => ?_⟩
        by_cases ht_le : t ≤ 2 * m
        · exact hstay t ht1 ht_le
        · have hcases : t = 2 * m + 1 ∨ t = 2 * (m + 1) := by omega
          rcases hcases with rfl | rfl
          · exact hmid_orig
          · exact hm1
      | some k' =>
        simp only [hp] at hmid
        by_cases hkk' : k < k'
        · have hprev : (btState mode m).active k = some d := by
            simpa [applyDiagAction, hkk'] using hmid
          obtain ⟨hact, hmid0, hstay⟩ := ih hprev
          refine ⟨hact, hmid0, fun t ht1 ht2 => ?_⟩
          by_cases ht_le : t ≤ 2 * m
          · exact hstay t ht1 ht_le
          · have hcases : t = 2 * m + 1 ∨ t = 2 * (m + 1) := by omega
            rcases hcases with rfl | rfl
            · exact hmid_orig
            · exact hm1
        · by_cases hkeq : k = k'
          · subst hkeq
            have hactstage : d.actStage = m := by
              unfold applyDiagAction at hmid
              dsimp only [] at hmid
              rw [ite_neg (lt_irrefl k), ite_pos rfl, Option.some.injEq] at hmid
              rw [← hmid]
              by_cases hev : k % 2 = 0
              · rw [ite_pos hev]
              · rw [ite_neg hev]
                cases mode with
                | orCode =>
                  dsimp only []
                  cases unpairBit (evalTransducer (btState .orCode m).oracle
                      (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 m)
                      (decodeMReq (k / 2)).1 (List.replicate m true)).1 with
                  | none => rfl
                  | some ub =>
                    dsimp only []
                    split_ifs <;> rfl
                | xorCode => rfl
            refine ⟨by rw [hactstage]; exact hp, ?_, fun t ht1 ht2 => ?_⟩
            · rw [hactstage]; exact hmid_orig
            · have hcases : t = 2 * m + 1 ∨ t = 2 * (m + 1) := by omega
              rcases hcases with rfl | rfl
              · exact hmid_orig
              · exact hm1
          · simp [applyDiagAction, hkk', hkeq] at hmid
  obtain ⟨hact_sStar, hmid_sStar, hstay_le⟩ := htrace S₀ hdS₀
  -- Also stays `some d` for all `t ≥ 2 * S₀` since no `j ≤ k` ever acts at `s ≥ S₀`!
  have hstay_all : ∀ t ≥ 2 * d.actStage + 1, (btHalfState mode t).active k = some d := by
    intro t ht
    by_cases hle : t ≤ 2 * S₀
    · exact hstay_le t ht hle
    · have hge : 2 * S₀ ≤ t := by omega
      obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hge; clear hge hle ht
      induction delta with
      | zero => exact hdS₀
      | succ m ih =>
        have hstep : 2 * S₀ + (m + 1) = (2 * S₀ + m) + 1 := by omega
        rw [hstep, btHalfState]
        by_cases hev : (2 * S₀ + m) % 2 = 0
        · rw [ite_pos hev, btDiagHalfStep]
          have ht2 : 2 * S₀ + m = 2 * ((2 * S₀ + m) / 2) := by omega
          cases hp : pickReadyReq mode (btHalfState mode (2 * S₀ + m)) ((2 * S₀ + m) / 2) with
          | none => exact ih
          | some k' =>
            have hda : btDiagActed mode ((2 * S₀ + m) / 2) = some k' := by
              unfold btDiagActed btState; rwa [← ht2]
            have hkk' : k < k' := by
              by_contra hle'
              exact hno_le ((2 * S₀ + m) / 2) (by omega) k' (by omega) hda
            dsimp only []
            unfold applyDiagAction
            dsimp only []
            rw [ite_pos hkk']
            exact ih
        · rw [ite_neg hev, btCodeHalfStep]
          exact ih
  -- Finally verify `hstart` (the single bit written by `k` itself at `sStar` avoided `d.queries`!)
  -- and transfer via `active_queries_preserved` to `btLimitOracle mode`!
  have hstart : ∀ q ∈ d.queries, (btMidState mode d.actStage).oracle q =
      (btState mode d.actStage).oracle q := by
    intro q hq
    set s := d.actStage
    have hbd := (pickReadyReq_spec hact_sStar).2.2.2
    have hpick : pickReadyReq mode (btState mode s) s = some k := hact_sStar
    have hmid_eq : btMidState mode s = applyDiagAction mode s k (btState mode s) := by
      rw [btMidState_eq, btDiagHalfStep, hpick]
    have hd_eq : (applyDiagAction mode s k (btState mode s)).active k = some d := by
      rwa [← hmid_eq]
    rw [hmid_eq]
    unfold applyDiagAction at hd_eq ⊢
    dsimp only [] at hd_eq ⊢
    rw [ite_neg (lt_irrefl k), ite_pos rfl, Option.some.injEq] at hd_eq
    by_cases hev : k % 2 = 0
    · rw [ite_pos hev] at hd_eq ⊢
      have hQlt : (evalProg (btState mode s).oracle
          (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
          (decodePReq (k / 2)).1 (List.replicate s true) []).2.1.length < 2 ^ s := by
        have h1 := evalProg_queries_length_le (btState mode s).oracle
          (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
          (decodePReq (k / 2)).1 (List.replicate s true) []
        unfold reqQueryBudget at hbd; rw [ite_pos hev] at hbd
        unfold evalProgQueries at h1; omega
      have hws := findUnqueriedWord_spec hQlt (fun _ _ _ _ h => tagDiag_injective h)
      have hq' : q ∈ (evalProg (btState mode s).oracle
          (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
          (decodePReq (k / 2)).1 (List.replicate s true) []).2.1 := by
        rw [← hd_eq] at hq; exact hq
      cases hev1 : (evalProg (btState mode s).oracle
          (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
          (decodePReq (k / 2)).1 (List.replicate s true) []).1 with
      | true => rw [ite_pos rfl]
      | false =>
        rw [ite_neg (by simp)]
        unfold setOracleTrue
        dsimp only []
        have hne : q ≠ tagDiag (findUnqueriedWord s tagDiag
            (evalProg (btState mode s).oracle
              (polyBound (decodePReq (k / 2)).2.1 (decodePReq (k / 2)).2.2 s)
              (decodePReq (k / 2)).1 (List.replicate s true) []).2.1) :=
          fun h => hws.2 (h ▸ hq')
        rw [ite_neg hne]
    · rw [ite_neg hev] at hd_eq ⊢
      cases mode with
      | orCode =>
        dsimp only [] at hd_eq ⊢
        have hQlt : (evalTransducer (btState .orCode s).oracle
            (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
            (decodeMReq (k / 2)).1 (List.replicate s true)).2.1.length < 2 ^ s := by
          have h1 := evalTransducer_queries_length_le (btState .orCode s).oracle
            (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
            (decodeMReq (k / 2)).1 (List.replicate s true)
          unfold reqQueryBudget at hbd; rw [ite_neg hev] at hbd; dsimp only [] at hbd
          unfold evalTransducerQueries at h1; omega
        have hws := @findUnqueriedWord_spec s (tagWit s) _ hQlt
          (fun _ _ _ _ h => (tagWit_injective h).2)
        have hq' : q ∈ (evalTransducer (btState .orCode s).oracle
            (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
            (decodeMReq (k / 2)).1 (List.replicate s true)).2.1 := by
          rw [← hd_eq] at hq
          cases hu : unpairBit (evalTransducer (btState .orCode s).oracle
              (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
              (decodeMReq (k / 2)).1 (List.replicate s true)).1 with
          | none => simpa [hu] using hq
          | some ub => simp only [hu] at hq; split_ifs at hq <;> exact hq
        have havoid : setOracleTrue (btState .orCode s).oracle
            (tagWit s (findUnqueriedWord s (tagWit s)
              (evalTransducer (btState .orCode s).oracle
                (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
                (decodeMReq (k / 2)).1 (List.replicate s true)).2.1)) q =
            (btState .orCode s).oracle q := by
          unfold setOracleTrue
          have hne : q ≠ tagWit s (findUnqueriedWord s (tagWit s)
              (evalTransducer (btState .orCode s).oracle
                (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
                (decodeMReq (k / 2)).1 (List.replicate s true)).2.1) :=
            fun h => hws.2 (h ▸ hq')
          rw [ite_neg hne]
        cases hu : unpairBit (evalTransducer (btState .orCode s).oracle
            (polyBound (decodeMReq (k / 2)).2.1 (decodeMReq (k / 2)).2.2 s)
            (decodeMReq (k / 2)).1 (List.replicate s true)).1 with
        | none => simpa [hu] using havoid
        | some ub =>
          dsimp only []
          split_ifs
          · rfl
          · exact havoid
          · exact havoid
      | xorCode =>
        dsimp only [] at hd_eq ⊢
        have hq1 := evalTransducer_queries_length_le (btState .xorCode s).oracle
          (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
          (decodeTT1Req (k / 2)).1 (List.replicate s true)
        have hq2 := evalProg_queries_length_le (btState .xorCode s).oracle
          (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
          (decodeTT1Req (k / 2)).2.1 (List.replicate s true) []
        have hq3 := evalProg_queries_length_le (btState .xorCode s).oracle
          (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
          (decodeTT1Req (k / 2)).2.2.1 (List.replicate s true) []
        unfold reqQueryBudget at hbd; rw [ite_neg hev] at hbd; dsimp only [] at hbd
        unfold evalTransducerQueries at hq1
        unfold evalProgQueries at hq2 hq3
        have hQlt :
            ((evalTransducer (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).1 (List.replicate s true)).2.1 ++
              (evalProg (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).2.1 (List.replicate s true) []).2.1 ++
              (evalProg (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).2.2.1 (List.replicate s true) []).2.1).length < 2 ^ s := by
          simp only [List.length_append]; omega
        have hws := @findUnqueriedWord_spec s (tagWit s) _ hQlt
          (fun _ _ _ _ h => (tagWit_injective h).2)
        have hq' : q ∈
            (evalTransducer (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).1 (List.replicate s true)).2.1 ++
              (evalProg (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).2.1 (List.replicate s true) []).2.1 ++
              (evalProg (btState .xorCode s).oracle
                (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                (decodeTT1Req (k / 2)).2.2.1 (List.replicate s true) []).2.1 := by
          rw [← hd_eq] at hq; exact hq
        have havoid : setOracleTrue (btState .xorCode s).oracle
            (tagWit s (findUnqueriedWord s (tagWit s)
              ((evalTransducer (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).1 (List.replicate s true)).2.1 ++
                (evalProg (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).2.1 (List.replicate s true) []).2.1 ++
                (evalProg (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).2.2.1 (List.replicate s true) []).2.1))) q =
            (btState .xorCode s).oracle q := by
          unfold setOracleTrue
          have hne : q ≠ tagWit s (findUnqueriedWord s (tagWit s)
              ((evalTransducer (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).1 (List.replicate s true)).2.1 ++
                (evalProg (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).2.1 (List.replicate s true) []).2.1 ++
                (evalProg (btState .xorCode s).oracle
                  (polyBound (decodeTT1Req (k / 2)).2.2.2.1 (decodeTT1Req (k / 2)).2.2.2.2 s)
                  (decodeTT1Req (k / 2)).2.2.1 (List.replicate s true) []).2.1)) :=
            fun h => hws.2 (h ▸ hq')
          rw [ite_neg hne]
        split_ifs
        all_goals
          first
          | exact havoid
          | rfl
  refine ⟨d.actStage, d, hmid_sStar, rfl, hact_sStar, hstay_all, fun q hq => ?_⟩
  let M := max (2 * d.actStage + 1) (2 * q.length)
  have h1 := active_queries_preserved mode k d.actStage d hmid_sStar rfl hstart M
    (le_max_left _ _) (fun t ht1 _ => hstay_all t ht1) q hq
  have h2 := btHalfState_eq_limitOracle mode q M (le_max_right _ _)
  exact h2.symm.trans h1

/-- Permanent diagonalization of every `InPRel (btLimitOracle mode)` machine against `diagLang`. -/
theorem diagLang_not_inPRel_btLimitOracle (mode : CodingMode) :
    ¬ InPRel (btLimitOracle mode) (diagLang (btLimitOracle mode)) := by
  rintro ⟨p, c, deg, hp⟩
  let e := encodePReq p c deg
  let k := 2 * e
  obtain ⟨s, d, hmid_act, _, hact, _, hq_ag⟩ := diagReq_stabilizes_active mode k
  have hpick : pickReadyReq mode (btState mode s) s = some k := hact
  have hmid_eq : btMidState mode s = applyDiagAction mode s k (btState mode s) := by
    rw [btMidState_eq, btDiagHalfStep, hpick]
  have hd_eq : (applyDiagAction mode s k (btState mode s)).active k = some d := by
    rwa [← hmid_eq]
  have hev0 : k % 2 = 0 := by omega
  have hkdiv : k / 2 = e := by omega
  have hbd := (pickReadyReq_spec hact).2.2.2
  have hd_val : d.queries = (evalProg (btState mode s).oracle (polyBound c deg s) p
      (List.replicate s true) []).2.1 := by
    unfold applyDiagAction at hd_eq
    dsimp only [] at hd_eq
    rw [ite_neg (lt_irrefl k), ite_pos rfl, ite_pos hev0, hkdiv, decodePReq_encodePReq,
      Option.some.injEq] at hd_eq
    rw [← hd_eq]
  -- By query-footprint locality, `evalProg` on `btLimitOracle mode` equals `ev`!
  have heval_eq : evalProg (btLimitOracle mode) (polyBound c deg s) p (List.replicate s true) [] =
      evalProg (btState mode s).oracle (polyBound c deg s) p (List.replicate s true) [] :=
    (evalProg_congr (btState mode s).oracle (btLimitOracle mode) (polyBound c deg s) p
      (List.replicate s true) [] fun q hq =>
      (hq_ag q (hd_val.symm ▸ hq)).symm).symm
  have hpx := hp (List.replicate s true)
  simp only [List.length_replicate] at hpx
  have hout : evalProgOut (btLimitOracle mode) (polyBound c deg s) p (List.replicate s true) [] =
      (evalProg (btState mode s).oracle (polyBound c deg s) p (List.replicate s true) []).1 :=
    congrArg Prod.fst heval_eq
  rw [hout] at hpx
  -- Now compare `ev.1` with `diagLang (btLimitOracle mode) (List.replicate s true)`!
  have hQlt : (evalProg (btState mode s).oracle (polyBound c deg s) p
      (List.replicate s true) []).2.1.length < 2 ^ s := by
    have h1 := evalProg_queries_length_le (btState mode s).oracle (polyBound c deg s) p
      (List.replicate s true) []
    unfold reqQueryBudget at hbd
    rw [ite_pos hev0, hkdiv, decodePReq_encodePReq] at hbd
    dsimp only [] at hbd
    unfold evalProgQueries at h1; omega
  have hws := findUnqueriedWord_spec hQlt (fun _ _ _ _ h => tagDiag_injective h)
  cases hev1 : (evalProg (btState mode s).oracle (polyBound c deg s) p
      (List.replicate s true) []).1 with
  | true =>
    rw [hev1] at hpx
    have hdiag_t : diagLang (btLimitOracle mode) (List.replicate s true) = true := hpx.symm
    obtain ⟨w, hwlen, hwO⟩ := (diagLang_unary_iff (btLimitOracle mode) s).mp hdiag_t
    rw [(btLimitOracle_lanes mode).1 w, hwlen, hmid_eq] at hwO
    unfold applyDiagAction at hwO
    dsimp only [] at hwO
    rw [ite_pos hev0, hkdiv, decodePReq_encodePReq] at hwO
    dsimp only [] at hwO
    rw [hev1, ite_pos rfl] at hwO
    have hfresh := (btState_fresh_lanes mode s).1 w (by omega)
    rw [hfresh] at hwO; cases hwO
  | false =>
    rw [hev1] at hpx
    have hdiag_f : diagLang (btLimitOracle mode) (List.replicate s true) = false := hpx.symm
    have hdiag_t : diagLang (btLimitOracle mode) (List.replicate s true) = true := by
      rw [diagLang_unary_iff]
      refine ⟨findUnqueriedWord s tagDiag
        (evalProg (btState mode s).oracle (polyBound c deg s) p (List.replicate s true) []).2.1,
        hws.1, ?_⟩
      rw [(btLimitOracle_lanes mode).1, hws.1, hmid_eq]
      unfold applyDiagAction
      dsimp only []
      rw [ite_pos hev0, hkdiv, decodePReq_encodePReq]
      dsimp only []
      rw [hev1, ite_neg (by simp)]
      simp [setOracleTrue]
    rw [hdiag_t] at hdiag_f; cases hdiag_f

/-- Helper: if requirement `k` stabilized with half-ban `d.ban = some (u, b)` (where `s ≤ |u| < d.bound`),
then `codedSet (btLimitOracle mode) (pairBit u b) = false`! -/
theorem active_ban_forces_codedSet_false (mode : CodingMode) (k s : Nat) (d : ActiveDiag)
    (u : Word) (b : Bool)
    (hact_s : d.actStage = s)
    (hstay : ∀ t ≥ 2 * s + 1, (btHalfState mode t).active k = some d)
    (hban : d.ban = some (u, b)) :
    codedSet (btLimitOracle mode) (pairBit u b) = false := by
  have hinv_s := (btState_activeInv mode s).2
  have hmid_s : (btMidState mode s).active k = some d := hstay (2 * s + 1) (le_refl _)
  have hub := (hinv_s.1 k d hmid_s).2.2.2.2.2 u b hban
  rw [hact_s] at hub
  cases hc : codedSet (btLimitOracle mode) (pairBit u b) with
  | false => rfl
  | true =>
    obtain ⟨w, _, hwO⟩ := (codedSet_pairBit_iff _ u b).mp hc
    set su := u.length
    rw [(btLimitOracle_lanes mode).2.2 u b w, btState_succ_eq, btCodeHalfStep] at hwO
    have hfresh_u : (btMidState mode su).oracle (tagCode u b w) = false := by
      have h0 := (btState_fresh_lanes mode su).2.2 u b w (le_refl su)
      rw [btMidState_eq, btDiagHalfStep]
      cases hp : pickReadyReq mode (btState mode su) su with
      | none => exact h0
      | some k' =>
        have hma := applyDiagAction_mono_and_len mode su k' (btState mode su) (pickReadyReq_spec hp).2.2.2
        by_contra hne
        have hchg : (applyDiagAction mode su k' (btState mode su)).oracle (tagCode u b w) ≠
            (btState mode su).oracle (tagCode u b w) := by rw [h0]; exact hne
        exact (hma.2 _ hchg).2.1 u b w rfl
    have hact_u : (btMidState mode su).active k = some d := hstay (2 * su + 1) (by omega)
    have hinv_u := (btState_activeInv mode su).2
    have hlast_u : lastActiveDiag (btMidState mode su) su = some d :=
      (lastActiveDiag_spec hinv_u).2 k d hact_u (by omega)
    have hban_u : lastActiveBan (btMidState mode su) su = some (u, b) := by
      simp [lastActiveBan, hlast_u, hban]
    unfold btCodeOracle at hwO
    change (if (btMidState mode su).oracle (tagCode u b w) = true then true else _) = true at hwO
    rw [ite_neg (by rw [hfresh_u]; simp)] at hwO
    rw [unpairWord_pairWord] at hwO
    dsimp only [] at hwO
    split_ifs at hwO with hcond
    have hdec := of_decide_eq_true hwO
    rw [hban_u] at hdec
    exact absurd hdec.1.symm (chooseCodingHalf_ne_ban rfl)

/-- Helper: if `|u| < s` then `codedSet (btLimitOracle mode) (pairBit u b)` already agrees with
`codedSet (btState mode s).oracle (pairBit u b)`. -/
theorem codedSet_frozen_below (mode : CodingMode) (s : Nat) (u : Word) (b : Bool)
    (hu : u.length < s) :
    codedSet (btLimitOracle mode) (pairBit u b) =
      codedSet (btState mode s).oracle (pairBit u b) := by
  apply Bool.eq_iff_iff.mpr
  rw [codedSet_pairBit_iff, codedSet_pairBit_iff]
  have hbit : ∀ w, btLimitOracle mode (tagCode u b w) =
      (btState mode s).oracle (tagCode u b w) := by
    intro w
    rw [(btLimitOracle_lanes mode).2.2 u b w]
    exact ((btHalfState_post_lane_freeze mode u.length).2.2 (2 * s) (by omega) u b w rfl).symm
  constructor
  · rintro ⟨w, hw, hO⟩; exact ⟨w, hw, (hbit w) ▸ hO⟩
  · rintro ⟨w, hw, hO⟩; exact ⟨w, hw, (hbit w).symm ▸ hO⟩

/-! ## Section 3: Flagship Theorem 1 (`A*`: Global Positive Coding + `P ⊊ NP` + `≤_T` vs `≤_m`) -/

/-- Flagship Oracle `A*`: limit oracle of `buildBT94Run .orCode`. -/
def oracleAStar : Word → Bool :=
  btLimitOracle .orCode

/-- `witLang oracleAStar` does not `≤_m^{p,A*}`-reduce to `codedSet oracleAStar`. -/
theorem witLang_not_polyManyOne_codedSet_AStar :
    ¬ PolyManyOneRel oracleAStar (witLang oracleAStar) (codedSet oracleAStar) := by
  rintro ⟨t, c, deg, ht⟩
  let e := encodeMReq t c deg
  let k := 2 * e + 1
  obtain ⟨s, d, hmid_act, hd_stage, hact, hstay, hq_ag⟩ := diagReq_stabilizes_active .orCode k
  have hpick : pickReadyReq .orCode (btState .orCode s) s = some k := hact
  have hmid_eq : btMidState .orCode s = applyDiagAction .orCode s k (btState .orCode s) := by
    rw [btMidState_eq, btDiagHalfStep, hpick]
  have hd_eq : (applyDiagAction .orCode s k (btState .orCode s)).active k = some d := by
    rwa [← hmid_eq]
  have hodd : k % 2 ≠ 0 := by omega
  have hkdiv : k / 2 = e := by omega
  have hbd := (pickReadyReq_spec hact).2.2.2
  have hQlt : (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
      (List.replicate s true)).2.1.length < 2 ^ s := by
    have h1 := evalTransducer_queries_length_le (btState .orCode s).oracle (polyBound c deg s) t
      (List.replicate s true)
    unfold reqQueryBudget at hbd
    rw [ite_neg hodd, hkdiv, decodeMReq_encodeMReq] at hbd
    dsimp only [] at hbd
    unfold evalTransducerQueries at h1; omega
  have hws := @findUnqueriedWord_spec s (tagWit s) _ hQlt
    (fun _ _ _ _ h => (tagWit_injective h).2)
  have hd_q : d.queries = (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
      (List.replicate s true)).2.1 := by
    unfold applyDiagAction at hd_eq
    dsimp only [] at hd_eq
    rw [ite_neg (lt_irrefl k), ite_pos rfl, ite_neg hodd, hkdiv, decodeMReq_encodeMReq,
      Option.some.injEq] at hd_eq
    rw [← hd_eq]
    dsimp only []
    cases unpairBit (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).1 with
    | none => rfl
    | some ub => dsimp only []; split_ifs <;> rfl
  have heval_eq : evalTransducer oracleAStar (polyBound c deg s) t (List.replicate s true) =
      evalTransducer (btState .orCode s).oracle (polyBound c deg s) t (List.replicate s true) :=
    (evalTransducer_congr t (btState .orCode s).oracle oracleAStar (polyBound c deg s)
      (List.replicate s true) fun q hq =>
      (hq_ag q (hd_q.symm ▸ hq)).symm).symm
  have htx := ht (List.replicate s true)
  simp only [List.length_replicate] at htx
  have hout : evalTransducerOut oracleAStar (polyBound c deg s) t (List.replicate s true) =
      (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).1 := congrArg Prod.fst heval_eq
  rw [hout] at htx
  -- Helper proving `witLang oracleAStar (List.replicate s true) = true` when `setOracleTrue` was used.
  have hwit_true : ∀ (hO : (btMidState .orCode s).oracle
        (tagWit s (findUnqueriedWord s (tagWit s)
          (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
            (List.replicate s true)).2.1)) = true),
      witLang oracleAStar (List.replicate s true) = true := fun hO => by
    rw [witLang_unary_iff]
    refine ⟨findUnqueriedWord s (tagWit s)
      (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).2.1, hws.1, ?_⟩
    rw [oracleAStar, (btLimitOracle_lanes .orCode).2.1 s _]
    exact hO
  have hwit_false : (btMidState .orCode s).oracle = (btState .orCode s).oracle →
      witLang oracleAStar (List.replicate s true) = false := fun hO => by
    cases hw : witLang oracleAStar (List.replicate s true) with
    | false => rfl
    | true =>
      obtain ⟨w, _, hwO⟩ := (witLang_unary_iff oracleAStar s).mp hw
      rw [oracleAStar, (btLimitOracle_lanes .orCode).2.1 s w, hO] at hwO
      rw [(btState_fresh_lanes .orCode s).2.1 s w (le_refl s)] at hwO
      cases hwO
  cases hu : unpairBit (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
      (List.replicate s true)).1 with
  | none =>
    have hy_nil : (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).1 = [] := by
      cases hy : (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
          (List.replicate s true)).1 with
      | nil => rfl
      | cons _ _ => simp [hy, unpairBit] at hu
    have hcs_f : codedSet oracleAStar (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).1 = false := by rw [hy_nil]; rfl
    have hmid_t : (btMidState .orCode s).oracle (tagWit s (findUnqueriedWord s (tagWit s)
        (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
          (List.replicate s true)).2.1)) = true := by
      rw [hmid_eq]; unfold applyDiagAction; dsimp only []
      rw [ite_neg hodd, hkdiv, decodeMReq_encodeMReq]
      dsimp only []
      rw [hu]; simp [setOracleTrue]
    have hw_t := hwit_true hmid_t
    rw [hw_t, hcs_f] at htx; cases htx
  | some ub =>
    rcases ub with ⟨u, b⟩
    have hy_eq : (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
        (List.replicate s true)).1 = pairBit u b := by
      cases hy : (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
          (List.replicate s true)).1 with
      | nil => simp [hy, unpairBit] at hu
      | cons hd tl =>
        simp only [hy, unpairBit, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩; rfl
    by_cases hlt : u.length < s
    · cases hcs : codedSet (btState .orCode s).oracle
          (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
            (List.replicate s true)).1 with
      | true =>
        have hcs_lim : codedSet oracleAStar
            (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
              (List.replicate s true)).1 = true := by
          rw [hy_eq, oracleAStar, codedSet_frozen_below .orCode s u b hlt, ← hy_eq, hcs]
        have hmid_same : (btMidState .orCode s).oracle = (btState .orCode s).oracle := by
          rw [hmid_eq]; unfold applyDiagAction; dsimp only []
          rw [ite_neg hodd, hkdiv, decodeMReq_encodeMReq]
          dsimp only []
          rw [hu]; dsimp only []
          rw [ite_pos hlt, hcs, ite_pos rfl]
        have hw_f := hwit_false hmid_same
        rw [hw_f, hcs_lim] at htx; cases htx
      | false =>
        have hcs_lim : codedSet oracleAStar
            (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
              (List.replicate s true)).1 = false := by
          rw [hy_eq, oracleAStar, codedSet_frozen_below .orCode s u b hlt, ← hy_eq, hcs]
        have hmid_t : (btMidState .orCode s).oracle (tagWit s (findUnqueriedWord s (tagWit s)
            (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
              (List.replicate s true)).2.1)) = true := by
          rw [hmid_eq]; unfold applyDiagAction; dsimp only []
          rw [ite_neg hodd, hkdiv, decodeMReq_encodeMReq]
          dsimp only []
          rw [hu]; dsimp only []
          rw [ite_pos hlt, hcs, ite_neg (by simp)]
          simp [setOracleTrue]
        have hw_t := hwit_true hmid_t
        rw [hw_t, hcs_lim] at htx; cases htx
    · have hban : d.ban = some (u, b) := by
        unfold applyDiagAction at hd_eq
        dsimp only [] at hd_eq
        rw [ite_neg (lt_irrefl k), ite_pos rfl, ite_neg hodd, hkdiv, decodeMReq_encodeMReq,
          Option.some.injEq] at hd_eq
        rw [← hd_eq]
        dsimp only []
        rw [hu]; dsimp only []
        rw [ite_neg hlt]
      have hcs_lim : codedSet oracleAStar
          (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
            (List.replicate s true)).1 = false := by
        rw [hy_eq, oracleAStar]
        exact active_ban_forces_codedSet_false .orCode k s d u b hd_stage hstay hban
      have hmid_t : (btMidState .orCode s).oracle (tagWit s (findUnqueriedWord s (tagWit s)
          (evalTransducer (btState .orCode s).oracle (polyBound c deg s) t
            (List.replicate s true)).2.1)) = true := by
        rw [hmid_eq]; unfold applyDiagAction; dsimp only []
        rw [ite_neg hodd, hkdiv, decodeMReq_encodeMReq]
        dsimp only []
        rw [hu]; dsimp only []
        rw [ite_neg hlt]
        simp [setOracleTrue]
      have hw_t := hwit_true hmid_t
      rw [hw_t, hcs_lim] at htx; cases htx

/-- **Flagship Theorem 1 (`bt94_injury_oracle_p_neq_np_and_self_coding`):**
Instantiates `BT94PriorityInjuryFrameworkCore` (`run := buildBT94Run .orCode`, limit oracle
`A* := oracleAStar = run.limitOracle`) to prove simultaneously:
1. Positive global `NP^{A*}` self-coding: `∀ u, univNP A* u = orCodingWitness A* u`;
2. Strict separation `P^{A*} ⊊ NP^{A*}`: `P^{A*} ⊆ NP^{A*}` and `diagLang A* ∈ NP^{A*} \ P^{A*}`;
3. `codedSet A* ∈ NP^{A*}` is `≤_{2-tt}^{p,A*}`-complete and `≤_T^{p,A*}`-complete for `NP^{A*}`,
   yet NOT `≤_m^{p,A*}`-complete (witnessed by `witLang A* ∈ NP^{A*}`);
4. Explicit finite-injury convergence and cascading injury budget: every diagonalization
   requirement `k` suffers at most `2^k - 1` diagonalization injuries, acts at most `2^k` times,
   and every priority rank `p` in `run` reaches its stabilization stage `run.stabStage p`. -/
theorem bt94_injury_oracle_p_neq_np_and_self_coding :
    ∃ A : Word → Bool,
      A = (buildBT94Run .orCode).limitOracle ∧
      -- (1) Global positive self-coding of `univNP A`:
      (∀ u : Word, univNP A u = orCodingWitness A u) ∧
      -- (2) Strict separation `P^A ⊊ NP^A`:
      ((∀ L : Word → Bool, InPRel A L → InNPRel A L) ∧
        InNPRel A (diagLang A) ∧ ¬ InPRel A (diagLang A)) ∧
      -- (3) `codedSet A` is `≤_{2-tt}^{p,A}`- and `≤_T^{p,A}`-complete for `NP^A`, NOT `≤_m^{p,A}`-complete:
      (IsNPBoundedTTComplete A 2 (codedSet A) ∧
        IsNPTuringComplete A (codedSet A) ∧
        ¬ IsNPManyOneComplete A (codedSet A)) ∧
      -- (4) Explicit cascading injury budget & priority-run stabilization:
      ((∀ k : Nat, (diagInjurySet .orCode k).card ≤ 2 ^ k - 1 ∧
          (diagActionHalfStages .orCode k).card ≤ 2 ^ k) ∧
        (∀ p : Nat, ∀ s ≥ (buildBT94Run .orCode).stabStage p, ∀ j < p,
          ((buildBT94Run .orCode).stages s).acted ≠ some j)) := by
  refine ⟨oracleAStar, (buildBT94Run_limitOracle_eq .orCode).symm,
    fun u => (btLimitOracle_global_coding .orCode u).1,
    ⟨fun _ h => inPRel_subset_inNPRel h, diagLang_inNPRel oracleAStar,
      diagLang_not_inPRel_btLimitOracle .orCode⟩,
    ?_,
    ⟨fun k => ⟨diagInjurySet_card_le .orCode k, (diagActionHalfStages_spec .orCode k).1⟩,
      fun p => (buildBT94Run .orCode).no_higher_action_after_stab p⟩⟩
  have hcomp := codedSet_complete_of_orCoding (fun u => (btLimitOracle_global_coding .orCode u).1)
  refine ⟨hcomp.1, hcomp.2, fun hmc => ?_⟩
  exact witLang_not_polyManyOne_codedSet_AStar (hmc.2 (witLang oracleAStar) (witLang_inNPRel oracleAStar))

/-! ## Section 4: Flagship Theorem 2 (`B*`: Separating `≤_T`/`≤_{2-tt}` From `≤_{1-tt}` and `≤_m`) -/

/-- Flagship Oracle `B*`: limit oracle of `buildBT94Run .xorCode`. -/
def oracleBStar : Word → Bool :=
  btLimitOracle .xorCode

/-- `witLang oracleBStar` does not `≤_{1-tt}^{p,B*}`-reduce (hence does not `≤_m^{p,B*}`-reduce)
to `codedSet oracleBStar`. -/
theorem witLang_not_polyBoundedTT1_codedSet_BStar :
    ¬ PolyBoundedTTRel oracleBStar 1 (witLang oracleBStar) (codedSet oracleBStar) := by
  rintro ⟨qs, evalTT, c, deg, hspec⟩
  let qT := qs 0
  let p0 := evalTT (fun _ => false)
  let p1 := evalTT (fun _ => true)
  let e := encodeTT1Req qT p0 p1 c deg
  let k := 2 * e + 1
  obtain ⟨s, d, hmid_act, hd_stage, hact, hstay, hq_ag⟩ := diagReq_stabilizes_active .xorCode k
  have hpick : pickReadyReq .xorCode (btState .xorCode s) s = some k := hact
  have hmid_eq : btMidState .xorCode s = applyDiagAction .xorCode s k (btState .xorCode s) := by
    rw [btMidState_eq, btDiagHalfStep, hpick]
  have hd_eq : (applyDiagAction .xorCode s k (btState .xorCode s)).active k = some d := by
    rwa [← hmid_eq]
  have hodd : k % 2 ≠ 0 := by omega
  have hkdiv : k / 2 = e := by omega
  have hbd := (pickReadyReq_spec hact).2.2.2
  have hQlt :
      ((evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).2.1 ++
        (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).2.1 ++
        (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1 (List.replicate s true) []).2.1).length <
        2 ^ s := by
    have hq1 := evalTransducer_queries_length_le (btState .xorCode s).oracle (polyBound c deg s) qT
      (List.replicate s true)
    have hq2 := evalProg_queries_length_le (btState .xorCode s).oracle (polyBound c deg s) p0
      (List.replicate s true) []
    have hq3 := evalProg_queries_length_le (btState .xorCode s).oracle (polyBound c deg s) p1
      (List.replicate s true) []
    unfold reqQueryBudget at hbd
    rw [ite_neg hodd, hkdiv, decodeTT1Req_encodeTT1Req] at hbd
    dsimp only [] at hbd
    unfold evalTransducerQueries at hq1
    unfold evalProgQueries at hq2 hq3
    simp only [List.length_append]
    omega
  have hws := @findUnqueriedWord_spec s (tagWit s) _ hQlt
    (fun _ _ _ _ h => (tagWit_injective h).2)
  have hd_q : d.queries =
      (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).2.1 ++
        (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).2.1 ++
        (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1 (List.replicate s true) []).2.1 := by
    unfold applyDiagAction at hd_eq
    dsimp only [] at hd_eq
    rw [ite_neg (lt_irrefl k), ite_pos rfl, ite_neg hodd, hkdiv, decodeTT1Req_encodeTT1Req,
      Option.some.injEq] at hd_eq
    rw [← hd_eq]
  have hevQ_eq : evalTransducer oracleBStar (polyBound c deg s) qT (List.replicate s true) =
      evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT (List.replicate s true) :=
    (evalTransducer_congr qT (btState .xorCode s).oracle oracleBStar (polyBound c deg s)
      (List.replicate s true) fun q hq =>
      (hq_ag q (by rw [hd_q]; exact List.mem_append_left _ (List.mem_append_left _ hq))).symm).symm
  have hev0_eq : evalProg oracleBStar (polyBound c deg s) p0 (List.replicate s true) [] =
      evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) [] :=
    (evalProg_congr (btState .xorCode s).oracle oracleBStar (polyBound c deg s) p0
      (List.replicate s true) [] fun q hq =>
      (hq_ag q (by rw [hd_q]; exact List.mem_append_left _ (List.mem_append_right _ hq))).symm).symm
  have hev1_eq : evalProg oracleBStar (polyBound c deg s) p1 (List.replicate s true) [] =
      evalProg (btState .xorCode s).oracle (polyBound c deg s) p1 (List.replicate s true) [] :=
    (evalProg_congr (btState .xorCode s).oracle oracleBStar (polyBound c deg s) p1
      (List.replicate s true) [] fun q hq =>
      (hq_ag q (by rw [hd_q]; exact List.mem_append_right _ hq)).symm).symm
  have hsx := hspec (List.replicate s true)
  simp only [List.length_replicate] at hsx
  have hq0_out : evalTransducerOut oracleBStar (polyBound c deg s) (qs 0) (List.replicate s true) =
      (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
        (List.replicate s true)).1 := congrArg Prod.fst hevQ_eq
  have hans_fn : (fun i : Fin 1 =>
        codedSet oracleBStar (evalTransducerOut oracleBStar (polyBound c deg s) (qs i)
          (List.replicate s true))) =
      (fun _ : Fin 1 => codedSet oracleBStar
        (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).1) := by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, hq0_out]
  rw [hans_fn] at hsx
  have hcheck_wit : ∀ (tb : Bool) (hO : (btMidState .xorCode s).oracle =
      if tb then setOracleTrue (btState .xorCode s).oracle
        (tagWit s (findUnqueriedWord s (tagWit s)
          ((evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
              (List.replicate s true)).2.1 ++
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
              (List.replicate s true) []).2.1 ++
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1
              (List.replicate s true) []).2.1)))
      else (btState .xorCode s).oracle),
      witLang oracleBStar (List.replicate s true) = tb := by
    intro tb hO
    cases tb with
    | true =>
      rw [witLang_unary_iff]
      refine ⟨findUnqueriedWord s (tagWit s) _, hws.1, ?_⟩
      rw [oracleBStar, (btLimitOracle_lanes .xorCode).2.1 s _, hO]
      simp [setOracleTrue]
    | false =>
      cases hw : witLang oracleBStar (List.replicate s true) with
      | false => rfl
      | true =>
        obtain ⟨w, _, hwO⟩ := (witLang_unary_iff oracleBStar s).mp hw
        rw [oracleBStar, (btLimitOracle_lanes .xorCode).2.1 s w, hO] at hwO
        simp only [Bool.false_eq_true, ↓reduceIte] at hwO
        rw [(btState_fresh_lanes .xorCode s).2.1 s w (le_refl s)] at hwO
        cases hwO
  have hmid_tb : (btMidState .xorCode s).oracle =
      let tb := match unpairBit (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).1 with
        | none => !(evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
            (List.replicate s true) []).1
        | some (u, _) =>
          if u.length < s then
            !(if codedSet (btState .xorCode s).oracle
                (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
                  (List.replicate s true)).1
              then (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1
                (List.replicate s true) []).1
              else (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
                (List.replicate s true) []).1)
          else !(evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
            (List.replicate s true) []).1
      if tb then setOracleTrue (btState .xorCode s).oracle
        (tagWit s (findUnqueriedWord s (tagWit s)
          ((evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
              (List.replicate s true)).2.1 ++
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
              (List.replicate s true) []).2.1 ++
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1
              (List.replicate s true) []).2.1)))
      else (btState .xorCode s).oracle := by
    rw [hmid_eq]; unfold applyDiagAction; dsimp only []
    rw [ite_neg hodd, hkdiv, decodeTT1Req_encodeTT1Req]
    dsimp only []
    cases unpairBit (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
        (List.replicate s true)).1 with
    | none => rfl
    | some ub =>
      rcases ub with ⟨u, b⟩
      by_cases hlt : u.length < s <;> simp [hlt]
  have heval0 : evalProgOut oracleBStar (polyBound c deg s) p0 (List.replicate s true) [] =
      (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).1 :=
    congrArg Prod.fst hev0_eq
  have heval1 : evalProgOut oracleBStar (polyBound c deg s) p1 (List.replicate s true) [] =
      (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1 (List.replicate s true) []).1 :=
    congrArg Prod.fst hev1_eq
  cases hu : unpairBit (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
      (List.replicate s true)).1 with
  | none =>
    have hy_nil : (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
        (List.replicate s true)).1 = [] := by
      cases hy : (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).1 with
      | nil => rfl
      | cons _ _ => simp [hy, unpairBit] at hu
    have hcs_f : codedSet oracleBStar
        (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).1 = false := by rw [hy_nil]; rfl
    rw [hcs_f] at hsx
    have hrhs : evalProgOut oracleBStar (polyBound c deg s) (evalTT fun _ => false)
        (List.replicate s true) [] =
        (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).1 :=
      heval0
    rw [hrhs] at hsx
    have hw_eq := hcheck_wit (!(evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
        (List.replicate s true) []).1) (by simpa [hu] using hmid_tb)
    rw [hw_eq] at hsx
    generalize (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
        (List.replicate s true) []).1 = bb at hsx
    cases bb <;> cases hsx
  | some ub =>
    rcases ub with ⟨u, b⟩
    have hy_eq : (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
        (List.replicate s true)).1 = pairBit u b := by
      cases hy : (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
          (List.replicate s true)).1 with
      | nil => simp [hy, unpairBit] at hu
      | cons hd tl =>
        simp only [hy, unpairBit, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩; rfl
    by_cases hlt : u.length < s
    · have hcs_eq : codedSet oracleBStar
          (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
            (List.replicate s true)).1 =
          codedSet (btState .xorCode s).oracle
            (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
              (List.replicate s true)).1 := by
        rw [hy_eq, oracleBStar, codedSet_frozen_below .xorCode s u b hlt, ← hy_eq]
      rw [hcs_eq] at hsx
      have hw_eq := hcheck_wit
        (!(if codedSet (btState .xorCode s).oracle
              (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
                (List.replicate s true)).1
            then (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1
              (List.replicate s true) []).1
            else (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
              (List.replicate s true) []).1))
        (by simpa [hu, hlt] using hmid_tb)
      rw [hw_eq] at hsx
      cases hv : codedSet (btState .xorCode s).oracle
          (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
            (List.replicate s true)).1 with
      | false =>
        rw [hv] at hsx
        simp only [Bool.false_eq_true, ↓reduceIte] at hsx
        have hrhs : evalProgOut oracleBStar (polyBound c deg s) (evalTT fun _ => false)
            (List.replicate s true) [] =
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).1 :=
          heval0
        rw [hrhs] at hsx
        generalize (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
            (List.replicate s true) []).1 = bb at hsx
        cases bb <;> cases hsx
      | true =>
        rw [hv] at hsx
        simp only [↓reduceIte] at hsx
        have hrhs : evalProgOut oracleBStar (polyBound c deg s) (evalTT fun _ => true)
            (List.replicate s true) [] =
            (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1 (List.replicate s true) []).1 :=
          heval1
        rw [hrhs] at hsx
        generalize (evalProg (btState .xorCode s).oracle (polyBound c deg s) p1
            (List.replicate s true) []).1 = bb at hsx
        cases bb <;> cases hsx
    · have hban : d.ban = some (u, b) := by
        unfold applyDiagAction at hd_eq
        dsimp only [] at hd_eq
        rw [ite_neg (lt_irrefl k), ite_pos rfl, ite_neg hodd, hkdiv, decodeTT1Req_encodeTT1Req,
          Option.some.injEq] at hd_eq
        rw [← hd_eq]
        dsimp only []
        rw [hu]
        dsimp only []
        rw [ite_neg hlt]
      have hcs_f : codedSet oracleBStar
          (evalTransducer (btState .xorCode s).oracle (polyBound c deg s) qT
            (List.replicate s true)).1 = false := by
        rw [hy_eq, oracleBStar]
        exact active_ban_forces_codedSet_false .xorCode k s d u b hd_stage hstay hban
      rw [hcs_f] at hsx
      have hrhs : evalProgOut oracleBStar (polyBound c deg s) (evalTT fun _ => false)
          (List.replicate s true) [] =
          (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0 (List.replicate s true) []).1 :=
        heval0
      rw [hrhs] at hsx
      have hw_eq := hcheck_wit (!(evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
          (List.replicate s true) []).1) (by simpa [hu, hlt] using hmid_tb)
      rw [hw_eq] at hsx
      generalize (evalProg (btState .xorCode s).oracle (polyBound c deg s) p0
          (List.replicate s true) []).1 = bb at hsx
      cases bb <;> cases hsx

/-- **Flagship Theorem 2 (`bt94_injury_separates_adaptive_and_many_one_completeness`):**
Proves explicitly via the `BT94PriorityInjuryFrameworkCore` engine (`run := buildBT94Run .xorCode`,
limit oracle `B* := oracleBStar = run.limitOracle`) that there exists a limit oracle `B*` where:
1. Global 2-query parity coding holds (`∀ u, univNP B* u = xorCodingWitness B* u`);
2. `P^{B*} ⊊ NP^{B*}` (witnessed by `diagLang B* ∈ NP^{B*} \ P^{B*}`);
3. `codedSet B* ∈ NP^{B*}` is `≤_{2-tt}^{p,B*}`-complete and `≤_T^{p,B*}`-complete for `NP^{B*}`,
   yet **neither `≤_{1-tt}^{p,B*}`-complete nor `≤_m^{p,B*}`-complete** for `NP^{B*}`;
4. Every diagonalization requirement `k` obeys the explicit finite-injury budget `≤ 2^k - 1`
   injuries and `≤ 2^k` actions, and stabilizes in `run`. -/
theorem bt94_injury_separates_adaptive_and_many_one_completeness :
    ∃ B : Word → Bool,
      B = (buildBT94Run .xorCode).limitOracle ∧
      (∀ u : Word, univNP B u = xorCodingWitness B u) ∧
      ((∀ L : Word → Bool, InPRel B L → InNPRel B L) ∧
        InNPRel B (diagLang B) ∧ ¬ InPRel B (diagLang B)) ∧
      (∃ S : Word → Bool,
        InNPRel B S ∧
        IsNPBoundedTTComplete B 2 S ∧
        IsNPTuringComplete B S ∧
        ¬ IsNPBoundedTTComplete B 1 S ∧
        ¬ IsNPManyOneComplete B S) ∧
      ((∀ k : Nat, (diagInjurySet .xorCode k).card ≤ 2 ^ k - 1 ∧
          (diagActionHalfStages .xorCode k).card ≤ 2 ^ k) ∧
        (∀ p : Nat, ∀ s ≥ (buildBT94Run .xorCode).stabStage p, ∀ j < p,
          ((buildBT94Run .xorCode).stages s).acted ≠ some j)) := by
  have hcomp := codedSet_complete_of_xorCoding (fun u => (btLimitOracle_global_coding .xorCode u).2)
  have hnot1 : ¬ IsNPBoundedTTComplete oracleBStar 1 (codedSet oracleBStar) := fun h1 =>
    witLang_not_polyBoundedTT1_codedSet_BStar (h1.2 (witLang oracleBStar) (witLang_inNPRel oracleBStar))
  have hnotm : ¬ IsNPManyOneComplete oracleBStar (codedSet oracleBStar) := fun hm =>
    witLang_not_polyBoundedTT1_codedSet_BStar
      (polyManyOne_imp_boundedTT1 (hm.2 (witLang oracleBStar) (witLang_inNPRel oracleBStar)))
  exact ⟨oracleBStar, (buildBT94Run_limitOracle_eq .xorCode).symm,
    fun u => (btLimitOracle_global_coding .xorCode u).2,
    ⟨fun _ h => inPRel_subset_inNPRel h, diagLang_inNPRel oracleBStar,
      diagLang_not_inPRel_btLimitOracle .xorCode⟩,
    ⟨codedSet oracleBStar, codedSet_inNPRel oracleBStar, hcomp.1, hcomp.2, hnot1, hnotm⟩,
    ⟨fun k => ⟨diagInjurySet_card_le .xorCode k, (diagActionHalfStages_spec .xorCode k).1⟩,
      fun p => (buildBT94Run .xorCode).no_higher_action_after_stab p⟩⟩

end PNP.BT94
