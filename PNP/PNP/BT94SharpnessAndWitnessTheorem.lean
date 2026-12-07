/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.

Sharpness Contrasts and Executable `decide` Witnesses for the Buhrman–Torenvliet (1994)
Resource-Bounded Finite-Injury Priority Method.

Establishes three structural sharpness contrasts showing why each ingredient of the
Buhrman–Torenvliet (1994, ICALP '94, LNCS 820, pp. 263–273) construction is indispensable:
1. `bt94_naive_no_injury_blocked_by_coding`: a naive zero-injury step that refuses to override
   a lower-priority restraint is permanently blocked once that restraint covers a coding target.
2. `bt94_infinite_injury_no_limit`: violating well-founded priority order permits mutual injury
   between two requirements, causing permanent oscillation with no pointwise limit oracle.
3. `bt94_poly_query_bound_finiteness`: polynomial query bounds leave exponentially many
   unqueried witnesses and stay strictly below the next sparse restraint tower, whereas an
   exhaustive length-`n` functional cannot be locked by any restraint of size `< 2^n`.

Also provides four kernel-checked `decide` witnesses:
1. Four-requirement priority-injury preemption and re-initialization stabilizing by stage `s = 6`.
2. Tight cascading injury-count verification `injuries(k) = 2^k - 1` across `k : Fin 4`.
3. Mutual-injury oscillation counterexample on `Fin 2` without priority ordering.
4. Finite oracle query-restraint preservation for `evalProg` on `{0, 1}³`.
-/
import PNP.BT94RelativizedInjurySeparationsCore

namespace PNP.BT94

private theorem ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by
  split_ifs; rfl

/-! ## Section 1: Sharpness Contrast 1 — Naive Zero-Injury Constructions Are Blocked by Coding -/

/-- State of a naive injury-free construction that records an oracle and a permanent list
of lower-priority restraint strings that subsequent stages refuse to modify. -/
structure NaiveNoInjuryState where
  -- Current finite-stage oracle.
  oracle : Word → Bool
  -- Permanent restraint list that the zero-injury rule refuses to override.
  restraints : List Word

/-- Naive zero-injury coding step attempting to set `target` to `true`: if `target` already
appears in `st.restraints`, the step refuses to injure the restraint and leaves `st` unchanged. -/
def naiveNoInjuryStep (target : Word) (st : NaiveNoInjuryState) : NaiveNoInjuryState :=
  if target ∈ st.restraints then
    st
  else
    { oracle := setOracleTrue st.oracle target, restraints := st.restraints }

/-- Iterated execution of `naiveNoInjuryStep` for `t` stages. -/
def naiveNoInjuryRun (target : Word) (st₀ : NaiveNoInjuryState) : Nat → NaiveNoInjuryState
  | 0 => st₀
  | t + 1 => naiveNoInjuryStep target (naiveNoInjuryRun target st₀ t)

/-- If `target` is already present in `st₀.restraints`, then `naiveNoInjuryRun` leaves the
state completely unchanged at every stage `t`. -/
theorem naiveNoInjuryRun_stuck (target : Word) (st₀ : NaiveNoInjuryState)
    (hmem : target ∈ st₀.restraints) :
    ∀ t : Nat, naiveNoInjuryRun target st₀ t = st₀ := by
  intro t
  induction t with
  | zero => rfl
  | succ m ih =>
    simp only [naiveNoInjuryRun, ih, naiveNoInjuryStep]
    rw [ite_pos hmem]

/-- Concrete lower-priority oracle program that queries the coding address `tagCode [] false []`
and therefore places that address into its computation restraint list. -/
def lowPriorityRestraintProg : OracleProg :=
  OracleProg.queryT (OracleTransducer.constT (tagCode [] false []))

/-- Evaluating `lowPriorityRestraintProg` with fuel `4` queries `tagCode [] false []`. -/
theorem lowPriorityRestraintProg_queries (O : Word → Bool) :
    tagCode [] false [] ∈ evalProgQueries O 4 lowPriorityRestraintProg [] [] := by
  unfold evalProgQueries lowPriorityRestraintProg
  rw [evalProg, evalTransducer_constT]
  have hlen : (tagCode [] false []).length + 1 ≤ 4 := by decide
  rw [ite_pos hlen]
  simp

/-- **Sharpness Contrast 1 (`bt94_naive_no_injury_blocked_by_coding`):**
1. Whenever a lower-priority restraint already covers a coding address `target` with
   `st₀.oracle target = false`, the naive zero-injury rule is permanently blocked at every
   stage `t`, keeping `(naiveNoInjuryRun target st₀ t).oracle target = false`.
2. Concretely, `lowPriorityRestraintProg` places `tagCode [] false []` in its restraint list,
   permanently preventing the zero-injury step from flipping that coding witness bit (and
   keeping `orCodingWitness` false on `[]` whenever `tagCode [] true []` is also unset).
3. By contrast, the priority-injury engine (`bt94_injury_oracle_p_neq_np_and_self_coding`)
   resolves coding/restraint conflicts by bounded preemption, achieving simultaneous global
   positive self-coding and `P^{A*} ⊊ NP^{A*}`. -/
theorem bt94_naive_no_injury_blocked_by_coding :
    (∀ (target : Word) (st₀ : NaiveNoInjuryState),
      target ∈ st₀.restraints →
      st₀.oracle target = false →
      ∀ t : Nat, (naiveNoInjuryRun target st₀ t).oracle target = false) ∧
    (let target := tagCode [] false []
     let st₀ : NaiveNoInjuryState :=
       { oracle := fun _ => false
         restraints := evalProgQueries (fun _ => false) 4 lowPriorityRestraintProg [] [] }
     target ∈ st₀.restraints ∧
     (∀ t : Nat, (naiveNoInjuryRun target st₀ t).oracle target = false) ∧
     (∀ t : Nat, orCodingWitness (naiveNoInjuryRun target st₀ t).oracle [] = false)) ∧
    (∃ A : Word → Bool,
      (∀ u : Word, univNP A u = orCodingWitness A u) ∧
      InNPRel A (diagLang A) ∧ ¬ InPRel A (diagLang A)) := by
  refine ⟨fun target st₀ hmem hfalse t => ?_, ?_, ?_⟩
  · rw [naiveNoInjuryRun_stuck target st₀ hmem t]
    exact hfalse
  · dsimp only []
    have hmem : tagCode [] false [] ∈
        evalProgQueries (fun _ => false) 4 lowPriorityRestraintProg [] [] :=
      lowPriorityRestraintProg_queries (fun _ => false)
    refine ⟨hmem, fun t => ?_, fun t => ?_⟩
    · rw [naiveNoInjuryRun_stuck _ _ hmem t]
    · rw [naiveNoInjuryRun_stuck _ _ hmem t]
      have hcoded : ∀ b : Bool, codedSet (fun _ => false) (pairBit [] b) = false := by
        intro b
        cases hc : codedSet (fun _ => false) (pairBit [] b) with
        | false => rfl
        | true =>
          obtain ⟨_, _, hwO⟩ := (codedSet_pairBit_iff (fun _ => false) [] b).mp hc
          cases hwO
      simp [orCodingWitness, hcoded false, hcoded true]
  · obtain ⟨A, _, hcode, ⟨_, hnp, hnotp⟩, _, _⟩ := bt94_injury_oracle_p_neq_np_and_self_coding
    exact ⟨A, hcode, hnp, hnotp⟩

/-! ## Section 2: Sharpness Contrast 2 — Priority-Violating Mutual Injury Has No Limit Oracle -/

/-- State of an unordered two-requirement system (`0` and `1` in `Fin 2`) where requirement `0`
demands `bit = true`, requirement `1` demands `bit = false`, and each is allowed to injure the
other without well-founded priority order. -/
structure MutualInjuryState where
  -- Current value of the contested oracle bit at `q = []`.
  bit : Bool
  -- Satisfaction flag for requirement `0` (`bit = true`).
  sat0 : Bool
  -- Satisfaction flag for requirement `1` (`bit = false`).
  sat1 : Bool
  -- Cumulative injury counter for requirement `0`.
  inj0 : Nat
  -- Cumulative injury counter for requirement `1`.
  inj1 : Nat
  deriving DecidableEq, Repr

/-- Initial state of the mutual-injury counterexample: `bit = false`, so requirement `1` holds
and requirement `0` is unsatisfied. -/
def mutualInit : MutualInjuryState :=
  { bit := false, sat0 := false, sat1 := true, inj0 := 0, inj1 := 0 }

/-- One step of the priority-violating mutual-injury transition: whichever requirement is
currently unsatisfied acts, flips `bit`, and injures the other requirement. -/
def mutualStep (st : MutualInjuryState) : MutualInjuryState :=
  if st.sat0 = false then
    { bit := true
      sat0 := true
      sat1 := false
      inj0 := st.inj0
      inj1 := st.inj1 + if st.sat1 then 1 else 0 }
  else
    { bit := false
      sat0 := false
      sat1 := true
      inj0 := st.inj0 + if st.sat0 then 1 else 0
      inj1 := st.inj1 }

/-- Stage `s` state of the mutual-injury process. -/
def mutualRun : Nat → MutualInjuryState
  | 0 => mutualInit
  | s + 1 => mutualStep (mutualRun s)

/-- Exact closed form for `mutualRun s` at even and odd stages. -/
theorem mutualRun_spec (s : Nat) :
    (s % 2 = 0 →
      (mutualRun s).bit = false ∧ (mutualRun s).sat0 = false ∧ (mutualRun s).sat1 = true ∧
      (mutualRun s).inj0 = s / 2 ∧ (mutualRun s).inj1 = s / 2) ∧
    (s % 2 = 1 →
      (mutualRun s).bit = true ∧ (mutualRun s).sat0 = true ∧ (mutualRun s).sat1 = false ∧
      (mutualRun s).inj0 = s / 2 ∧ (mutualRun s).inj1 = s / 2 + 1) := by
  induction s with
  | zero =>
    constructor
    · intro _; simp [mutualRun, mutualInit]
    · intro h; omega
  | succ m ih =>
    by_cases hev : m % 2 = 0
    · obtain ⟨hbit, hs0, hs1, hi0, hi1⟩ := ih.1 hev
      constructor
      · intro h; omega
      · intro _
        have hstep : mutualRun (m + 1) = mutualStep (mutualRun m) := rfl
        rw [hstep, mutualStep, ite_pos hs0]
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · dsimp only []; omega
        · dsimp only []; rw [hs1]; simp only [↓reduceIte]; omega
    · have hodd : m % 2 = 1 := by omega
      obtain ⟨hbit, hs0, hs1, hi0, hi1⟩ := ih.2 hodd
      constructor
      · intro _
        have hstep : mutualRun (m + 1) = mutualStep (mutualRun m) := rfl
        rw [hstep, mutualStep, ite_neg (by rw [hs0]; decide)]
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · dsimp only []; rw [hs0]; simp only [↓reduceIte]; omega
        · dsimp only []; omega
      · intro h; omega

/-- Stage oracle induced by `mutualRun`: the empty word `[]` tracks `(mutualRun s).bit` while
all nonempty words remain `false`. -/
def oscOracle (s : Nat) (q : Word) : Bool :=
  if q = [] then (mutualRun s).bit else false

/-- Every step of `mutualRun` flips `oscOracle s []`. -/
theorem oscOracle_empty_parity (s : Nat) :
    oscOracle (2 * s) [] = false ∧ oscOracle (2 * s + 1) [] = true := by
  constructor
  · unfold oscOracle
    rw [ite_pos rfl]
    exact ((mutualRun_spec (2 * s)).1 (by omega)).1
  · unfold oscOracle
    rw [ite_pos rfl]
    exact ((mutualRun_spec (2 * s + 1)).2 (by omega)).1

/-- **Sharpness Contrast 2 (`bt94_infinite_injury_no_limit`):**
When priority ordering is violated so that two requirements can injure each other without
restriction:
1. Both requirements suffer unboundedly many injuries (`∀ N, ∃ s, N ≤ inj0 ∧ N ≤ inj1`).
2. The stage oracle sequence `oscOracle` flips at `[]` on every single step and therefore
   admits NO pointwise limit oracle `A : Word → Bool`.
3. By contrast, every well-ordered Buhrman–Torenvliet run (`btHalfState`) stabilizes every
   query `q` by half-stage `2 * q.length`. -/
theorem bt94_infinite_injury_no_limit :
    (∀ N : Nat, ∃ s : Nat, N ≤ (mutualRun s).inj0 ∧ N ≤ (mutualRun s).inj1) ∧
    (¬ ∃ A : Word → Bool, ∀ q : Word, ∃ S : Nat, ∀ s ≥ S, oscOracle s q = A q) ∧
    (∀ (mode : CodingMode) (q : Word),
      ∀ t ≥ 2 * q.length, (btHalfState mode t).oracle q = btLimitOracle mode q) := by
  refine ⟨fun N => ?_, ?_, fun mode q t ht => btHalfState_eq_limitOracle mode q t ht⟩
  · refine ⟨2 * N, ?_, ?_⟩
    · have h := ((mutualRun_spec (2 * N)).1 (by omega)).2.2.2.1
      omega
    · have h := ((mutualRun_spec (2 * N)).1 (by omega)).2.2.2.2
      omega
  · rintro ⟨A, hlim⟩
    obtain ⟨S, hS⟩ := hlim []
    have h0 := hS (2 * S) (by omega)
    have h1 := hS (2 * S + 1) (by omega)
    rw [(oscOracle_empty_parity S).1] at h0
    rw [(oscOracle_empty_parity S).2] at h1
    have hcontra : false = true := h0.trans h1.symm
    cases hcontra

/-! ## Section 3: Sharpness Contrast 3 — Polynomial Query Bounds vs. Exhaustive Restraints -/

/-- **Sharpness Contrast 3 (`bt94_poly_query_bound_finiteness`):**
1. Every clocked polynomial `OracleProg` `(p, c, deg)` satisfies a uniform query-count and
   query-length bound `polyBound c deg n`, and for every sufficiently large `n ≥ N₀` satisfies
   `polyBound c deg n + 2 < 2 ^ n`, strictly bounding every restraint window below the sparse
   tower threshold `max (n + 1) (polyBound c deg n + 1)` while preserving unqueried length-`n`
   witnesses.
2. Conversely, any exhaustive length-`n` predicate such as `diagLang O (List.replicate n true)`
   cannot be locked by any finite restraint list `R` of cardinality `< 2 ^ n`: for every base
   oracle `O` that rejects `List.replicate n true` and every `R` with `R.length < 2 ^ n`, there
   exists an oracle `O'` agreeing with `O` on all of `R` yet flipping `diagLang` to `true`. -/
theorem bt94_poly_query_bound_finiteness :
    (∀ (p : OracleProg) (c deg : Nat),
      (∀ (O : Word → Bool) (x : Word),
        (evalProgQueries O (polyBound c deg x.length) p x []).length ≤ polyBound c deg x.length ∧
        ∀ q ∈ evalProgQueries O (polyBound c deg x.length) p x [],
          q.length < max (x.length + 1) (polyBound c deg x.length + 1)) ∧
      ∀ B : Nat, ∃ n ≥ B, polyBound c deg n + 2 < 2 ^ n) ∧
    (∀ (n : Nat) (O : Word → Bool) (R : List Word),
      diagLang O (List.replicate n true) = false →
      R.length < 2 ^ n →
      ∃ O' : Word → Bool,
        (∀ q ∈ R, O' q = O q) ∧
        diagLang O' (List.replicate n true) = true) := by
  constructor
  · intro p c deg
    refine ⟨fun O x => ⟨evalProg_queries_length_le O (polyBound c deg x.length) p x [],
        fun q hq => ?_⟩, fun B => ?_⟩
    · have hlt := evalProg_query_length_lt O (polyBound c deg x.length) p x [] q hq
      omega
    · obtain ⟨n, hnB, hlt⟩ := exists_two_pow_gt_poly 1 c deg B
      exact ⟨n, hnB, by omega⟩
  · intro n O R _hfalse hRlt
    have hws := findUnqueriedWord_spec hRlt (fun _ _ _ _ h => tagDiag_injective h)
    let wStar := findUnqueriedWord n tagDiag R
    refine ⟨setOracleTrue O (tagDiag wStar), fun q hq => ?_, ?_⟩
    · unfold setOracleTrue
      rw [ite_neg (show q ≠ tagDiag wStar from fun heq => hws.2 (heq ▸ hq))]
    · rw [diagLang_unary_iff]
      refine ⟨wStar, hws.1, ?_⟩
      simp [setOracleTrue]

/-! ## Section 4: Executable Kernel-Checked `decide` Witnesses -/

/-! ### Witness 1: 4-Requirement Preemption, Re-Initialization, and Stabilization by `s = 6` -/

/-- State of a finite `4`-requirement priority simulation over `Fin 4` (`0 > 1 > 2 > 3`). -/
structure Fin4PriorityState where
  -- Whether requirement `k : Fin 4` is currently active/satisfied.
  active : Fin 4 → Bool
  -- Number of times requirement `k : Fin 4` has been injured by a higher-priority action.
  injuries : Fin 4 → Nat
  -- Number of times requirement `k : Fin 4` has acted.
  actions : Fin 4 → Nat
  -- Requirement that acted on the transition producing this state, if any.
  lastActed : Option (Fin 4)
  deriving DecidableEq

/-- Execute an action by requirement `k : Fin 4`: mark `k` active, injure and reset every
strictly lower-priority requirement `j > k` that was previously active. -/
def fin4ApplyAction (k : Fin 4) (st : Fin4PriorityState) : Fin4PriorityState :=
  { active := fun j => if j.val < k.val then st.active j else if j = k then true else false
    injuries := fun j =>
      if k.val < j.val && st.active j then st.injuries j + 1 else st.injuries j
    actions := fun j => if j = k then st.actions j + 1 else st.actions j
    lastActed := some k }

/-- Initial state for Witness 1: all four requirements inactive, zero injuries/actions. -/
def fin4InitState : Fin4PriorityState :=
  { active := fun _ => false
    injuries := fun _ => 0
    actions := fun _ => 0
    lastActed := none }

/-- Scheduled availability of requirements in Witness 1:
- `s = 0`: `R_2` becomes ready and acts;
- `s = 1`: `R_1` becomes ready, acts, and preempts `R_2`;
- `s = 2`: `R_0` becomes ready, acts, and preempts `R_1`;
- `s = 3`: `R_1` re-initializes;
- `s = 4`: `R_2` re-initializes;
- `s = 5`: `R_3` acts (all four now active);
- `s ≥ 6`: no requirement is inactive, so the simulation is permanently stabilized. -/
def witness1Ready (s : Nat) (k : Fin 4) : Bool :=
  match k.val with
  | 0 => decide (2 ≤ s)
  | 1 => decide (1 ≤ s)
  | 2 => true
  | _ => decide (5 ≤ s)

/-- Smallest-index (highest-priority) inactive and ready requirement in Witness 1 at stage `s`. -/
def witness1Pick (s : Nat) (st : Fin4PriorityState) : Option (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).find? fun k => !st.active k && witness1Ready s k

/-- One transition step of Witness 1. -/
def witness1Step (s : Nat) (st : Fin4PriorityState) : Fin4PriorityState :=
  match witness1Pick s st with
  | none => { st with lastActed := none }
  | some k => fin4ApplyAction k st

/-- Stage `s` of Witness 1. -/
def witness1Trace : Nat → Fin4PriorityState
  | 0 => fin4InitState
  | s + 1 => witness1Step s (witness1Trace s)

/-- **Executable `decide` Witness 1 (`bt94_witness_four_req_preemption_stabilizes`):**
Kernel-verified `4`-requirement priority-injury trace (`R_0 > R_1 > R_2 > R_3`):
- `R_2` acts at `s = 0`, is preempted by `R_1` at `s = 1`, `R_1` is preempted by `R_0` at `s = 2`,
  both `R_1` and `R_2` re-initialize (`s = 3, 4`), and `R_3` finishes at `s = 5`;
- By stage `s = 6`, all four requirements are active, exact injury counts are `(0, 1, 1, 0)`,
  exact action counts are `(1, 2, 2, 1)`, and no further actions occur at `s = 7, 8, 9, 10`. -/
theorem bt94_witness_four_req_preemption_stabilizes :
    (witness1Trace 1).lastActed = some 2 ∧
    (witness1Trace 2).lastActed = some 1 ∧
    (witness1Trace 3).lastActed = some 0 ∧
    (witness1Trace 4).lastActed = some 1 ∧
    (witness1Trace 5).lastActed = some 2 ∧
    (witness1Trace 6).lastActed = some 3 ∧
    (∀ k : Fin 4, (witness1Trace 6).active k = true) ∧
    (witness1Trace 6).injuries 0 = 0 ∧
    (witness1Trace 6).injuries 1 = 1 ∧
    (witness1Trace 6).injuries 2 = 1 ∧
    (witness1Trace 6).injuries 3 = 0 ∧
    (witness1Trace 6).actions 0 = 1 ∧
    (witness1Trace 6).actions 1 = 2 ∧
    (witness1Trace 6).actions 2 = 2 ∧
    (witness1Trace 6).actions 3 = 1 ∧
    (witness1Trace 7).lastActed = none ∧
    (witness1Trace 8).lastActed = none ∧
    (witness1Trace 9).lastActed = none ∧
    (witness1Trace 10).lastActed = none := by
  decide

/-- Symbolic permanence corollary for Witness 1: for EVERY `s ≥ 6`, all four requirements
remain active and no further action occurs (`lastActed = none` for all `s ≥ 7`). -/
theorem witness1Trace_permanent_after_six (s : Nat) (hs : 6 ≤ s) :
    (∀ k : Fin 4, (witness1Trace s).active k = true) ∧
    (7 ≤ s → (witness1Trace s).lastActed = none) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs
  induction d with
  | zero =>
    exact ⟨bt94_witness_four_req_preemption_stabilizes.2.2.2.2.2.2.1, fun h => by omega⟩
  | succ m ih =>
    have hstep : 6 + (m + 1) = (6 + m) + 1 := by omega
    rw [hstep, witness1Trace, witness1Step]
    have hpick : witness1Pick (6 + m) (witness1Trace (6 + m)) = none := by
      unfold witness1Pick
      have hall := ih.1
      simp [hall 0, hall 1, hall 2, hall 3]
    rw [hpick]
    exact ⟨ih.1, fun _ => rfl⟩

/-! ### Witness 2: Tight Cascading Injury Budget `injuries(k) = 2^k - 1` Across `Fin 4` -/

/-- Worst-case cascading scheduler on `Fin 4`: picks the lowest-priority (largest-index)
currently inactive requirement, maximizing preemption cascades (`3, 2, 3, 1, 3, 2, 3, 0, ...`). -/
def cascadePick (st : Fin4PriorityState) : Option (Fin 4) :=
  ([3, 2, 1, 0] : List (Fin 4)).find? fun k => !st.active k

/-- One step of the worst-case cascading priority simulation on `Fin 4`. -/
def cascadeStep (st : Fin4PriorityState) : Fin4PriorityState :=
  match cascadePick st with
  | none => { st with lastActed := none }
  | some k => fin4ApplyAction k st

/-- Stage `s` of the worst-case cascading simulation on `Fin 4`. -/
def cascadeTrace : Nat → Fin4PriorityState
  | 0 => fin4InitState
  | s + 1 => cascadeStep (cascadeTrace s)

/-- **Executable `decide` Witness 2 (`bt94_witness_cascading_injury_budget_fin4`):**
In the worst-case cascading priority trace on `Fin 4`, all four requirements stabilize by
stage `s = 15 = 2^4 - 1`, hitting the exact cascading injury budget `injuries(k) = 2^k - 1`
and action budget `actions(k) = 2^k` for every `k : Fin 4`, with `injuries(k) ≤ 2^k - 1`
verified at every intermediate stage `s : Fin 17`! -/
theorem bt94_witness_cascading_injury_budget_fin4 :
    (∀ k : Fin 4, (cascadeTrace 15).active k = true) ∧
    (∀ k : Fin 4, (cascadeTrace 15).injuries k ≤ 2 ^ k.val - 1) ∧
    (∀ k : Fin 4, (cascadeTrace 15).injuries k = 2 ^ k.val - 1) ∧
    (∀ k : Fin 4, (cascadeTrace 15).actions k = 2 ^ k.val) ∧
    (cascadeTrace 16).lastActed = none ∧
    (∀ s : Fin 17, ∀ k : Fin 4, (cascadeTrace s.val).injuries k ≤ 2 ^ k.val - 1) := by
  decide

/-! ### Witness 3: Mutual-Injury Oscillation Counterexample on `Fin 2` -/

/-- **Executable `decide` Witness 3 (`bt94_witness_mutual_injury_oscillation_fin2`):**
Kernel-verified finite witness on `Fin 2` demonstrating that without priority ordering:
- the contested bit flips on every single step `t : Fin 8`;
- requirement satisfaction alternates between `(false, true)` and `(true, false)`;
- both requirements accumulate `4` injuries within `8` stages (violating any `2^0 - 1 = 0`
  bound for a highest-priority requirement);
- the `(bit, sat0, sat1)` tuple forms a strict 2-cycle. -/
theorem bt94_witness_mutual_injury_oscillation_fin2 :
    (∀ t : Fin 8, (mutualRun (t.val + 1)).bit ≠ (mutualRun t.val).bit) ∧
    (mutualRun 8).inj0 = 4 ∧
    (mutualRun 8).inj1 = 4 ∧
    ((mutualRun 2).bit = (mutualRun 0).bit ∧
     (mutualRun 2).sat0 = (mutualRun 0).sat0 ∧
     (mutualRun 2).sat1 = (mutualRun 0).sat1 ∧
     (mutualRun 1).bit ≠ (mutualRun 0).bit) := by
  decide

/-! ### Witness 4: Finite Oracle Query-Restraint Preservation on `{0, 1}³` -/

/-- Canonical enumeration of the `8` binary words of length `3`. -/
def word3OfFin8 (i : Fin 8) : Word :=
  [i.val / 4 % 2 == 1, i.val / 2 % 2 == 1, i.val % 2 == 1]

/-- Decoding a 3-bit word back to its index in `Fin 8`, returning `none` for words of other
lengths. -/
def fin8OfWord3 : Word → Option (Fin 8)
  | [b2, b1, b0] =>
    let v := (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0)
    if h : v < 8 then some ⟨v, h⟩ else none
  | _ => none

/-- Oracle on `Word` supported on `{0, 1}³` decoded from an 8-bit truth table code `n : Nat`. -/
def oracle3OfNat (n : Nat) (q : Word) : Bool :=
  match fin8OfWord3 q with
  | none => false
  | some idx => (n / (2 ^ idx.val)) % 2 == 1

/-- Adaptive `OracleProg` on `{0, 1}³`: queries `[false, false, false]`; if `true`, queries
`[false, false, true]` and negates it; otherwise queries `[false, true, false]`. -/
def cubeAdaptiveProg : OracleProg :=
  OracleProg.ifP
    (OracleProg.queryT (OracleTransducer.constT [false, false, false]))
    (OracleProg.notP (OracleProg.queryT (OracleTransducer.constT [false, false, true])))
    (OracleProg.queryT (OracleTransducer.constT [false, true, false]))

/-- Structurally recursive adaptive query tree on `{0, 1}³` paired with its recorded query
restraint list, used for kernel-checked `decide` verification across all `256` truth tables
on `{0, 1}³`. -/
inductive CubeQueryTree where
  -- Leaf decision returning Boolean `b` with empty query trace.
  | leaf (b : Bool)
  -- Adaptive oracle query at 3-bit index `idx : Fin 8`, branching to `tBranch` or `fBranch`.
  | query (idx : Fin 8) (tBranch fBranch : CubeQueryTree)

/-- Evaluate a `CubeQueryTree` against an 8-bit truth table `n : Nat`, returning the Boolean
decision and the list of queried `Fin 8` indices (the restraint set). -/
def evalCubeTree (n : Nat) : CubeQueryTree → Bool × List (Fin 8)
  | .leaf b => (b, [])
  | .query idx tBranch fBranch =>
    let bit := (n / (2 ^ idx.val)) % 2 == 1
    let res := if bit then evalCubeTree n tBranch else evalCubeTree n fBranch
    (res.1, idx :: res.2)

/-- Concrete adaptive query tree on `{0, 1}³` corresponding identically to `cubeAdaptiveProg`:
queries `0` (`000`); if `true`, queries `1` (`001`) and negates; else queries `2` (`010`). -/
def cubeAdaptiveTree : CubeQueryTree :=
  .query 0
    (.query 1 (.leaf false) (.leaf true))
    (.query 2 (.leaf true) (.leaf false))

/-- Helper reduction for evaluating a constant-address oracle query program with sufficient fuel. -/
theorem evalProg_queryT_constT (O : Word → Bool) (fuel : Nat) (w : Word)
    (hw : w.length + 1 ≤ fuel) :
    evalProg O fuel (.queryT (.constT w)) [] [] = (O w, [w], w.length + 1) := by
  rw [evalProg, evalTransducer_constT]
  dsimp only []
  rw [ite_pos hw]
  simp only [List.nil_append]
  have hsub : fuel - (fuel - (w.length + 1)) = w.length + 1 := by omega
  rw [hsub]

/-- Exact equivalence between `evalProg` on `cubeAdaptiveProg` (fuel `8`) and `evalCubeTree` on
`cubeAdaptiveTree` for every `{0, 1}³` oracle code `n : Nat`. -/
theorem cubeAdaptiveProg_eq_evalCubeTree (n : Nat) :
    evalProgOut (oracle3OfNat n) 8 cubeAdaptiveProg [] [] =
      (evalCubeTree n cubeAdaptiveTree).1 ∧
    evalProgQueries (oracle3OfNat n) 8 cubeAdaptiveProg [] [] =
      (evalCubeTree n cubeAdaptiveTree).2.map word3OfFin8 := by
  unfold evalProgOut evalProgQueries cubeAdaptiveProg cubeAdaptiveTree
  rw [evalProg]
  rw [evalProg_queryT_constT (oracle3OfNat n) 8 [false, false, false] (by decide)]
  have hbit0 : oracle3OfNat n [false, false, false] = ((n / 2 ^ (0 : Fin 8).val) % 2 == 1) := rfl
  have hbit1 : oracle3OfNat n [false, false, true] = ((n / 2 ^ (1 : Fin 8).val) % 2 == 1) := rfl
  have hbit2 : oracle3OfNat n [false, true, false] = ((n / 2 ^ (2 : Fin 8).val) % 2 == 1) := rfl
  cases hb0 : oracle3OfNat n [false, false, false] with
  | true =>
    have hb0' : ((n / 2 ^ (0 : Fin 8).val) % 2 == 1) = true := hbit0.symm.trans hb0
    dsimp only []
    rw [ite_pos rfl]
    simp only [evalCubeTree, hb0', ↓reduceIte]
    rw [evalProg]
    rw [evalProg_queryT_constT (oracle3OfNat n) (8 - ([false, false, false].length + 1))
      [false, false, true] (by decide)]
    cases hb1 : oracle3OfNat n [false, false, true] with
    | true =>
      have hb1' : ((n / 2 ^ (1 : Fin 8).val) % 2 == 1) = true := hbit1.symm.trans hb1
      rw [hb1']; simp [word3OfFin8]
    | false =>
      have hb1' : ((n / 2 ^ (1 : Fin 8).val) % 2 == 1) = false := hbit1.symm.trans hb1
      rw [hb1']; simp [word3OfFin8]
  | false =>
    have hb0' : ((n / 2 ^ (0 : Fin 8).val) % 2 == 1) = false := hbit0.symm.trans hb0
    dsimp only []
    rw [ite_neg (by decide)]
    simp only [evalCubeTree, hb0', Bool.false_eq_true, ↓reduceIte]
    rw [evalProg_queryT_constT (oracle3OfNat n) (8 - ([false, false, false].length + 1))
      [false, true, false] (by decide)]
    cases hb2 : oracle3OfNat n [false, true, false] with
    | true =>
      have hb2' : ((n / 2 ^ (2 : Fin 8).val) % 2 == 1) = true := hbit2.symm.trans hb2
      rw [hb2']; simp [word3OfFin8]
    | false =>
      have hb2' : ((n / 2 ^ (2 : Fin 8).val) % 2 == 1) = false := hbit2.symm.trans hb2
      rw [hb2']; simp [word3OfFin8]

/-- Checks whether two `{0, 1}³` oracle truth tables agree on every queried `Fin 8` index in
a restraint list `R`. -/
def agreesOnFin8List (n1 n2 : Nat) (R : List (Fin 8)) : Bool :=
  R.all fun idx => ((n1 / (2 ^ idx.val)) % 2 == 1) == ((n2 / (2 ^ idx.val)) % 2 == 1)

/-- Toggles the single bit at index `idx : Fin 8` in an 8-bit truth table `n : Nat`. -/
def toggleCode3 (n : Nat) (idx : Fin 8) : Nat :=
  Nat.xor n (2 ^ idx.val) % 256

/-- **Executable `decide` Witness 4 (`bt94_witness_finite_restraint_preservation_cube`):**
Kernel-verified query-restraint preservation for the adaptive query machine `cubeAdaptiveTree`
(proven equivalent to `cubeAdaptiveProg` under `evalProg` in `cubeAdaptiveProg_eq_evalCubeTree`)
across ALL `16 × 16 = 256` oracle truth tables (`lo + 16 * hi`) on `{0, 1}³`:
1. For base oracle `n₁ = 42` and EVERY `n₂ = lo + 16 * hi` (`lo, hi : Fin 16`) agreeing with
   `n₁` on the recorded query restraint list, the evaluation outcome agrees identically;
2. For base oracle `n₁ = 173` (opposite adaptive branch!) and EVERY `n₂ = lo + 16 * hi`
   agreeing with `n₁` on the recorded query restraint list, the outcome agrees identically;
3. Across ALL `256` oracles `n₁ = lo + 16 * hi` (`lo, hi : Fin 16`) and ALL `8` 3-bit indices
   `idx : Fin 8` of `{0, 1}³`, whenever `idx` lies outside the restraint list, toggling bit
   `idx` leaves the evaluation outcome completely invariant! -/
theorem bt94_witness_finite_restraint_preservation_cube :
    (∀ lo hi : Fin 16,
      let n2 := lo.val + 16 * hi.val
      let R := (evalCubeTree 42 cubeAdaptiveTree).2
      agreesOnFin8List 42 n2 R = true →
      (evalCubeTree n2 cubeAdaptiveTree).1 = (evalCubeTree 42 cubeAdaptiveTree).1) ∧
    (∀ lo hi : Fin 16,
      let n2 := lo.val + 16 * hi.val
      let R := (evalCubeTree 173 cubeAdaptiveTree).2
      agreesOnFin8List 173 n2 R = true →
      (evalCubeTree n2 cubeAdaptiveTree).1 = (evalCubeTree 173 cubeAdaptiveTree).1) ∧
    (∀ lo hi : Fin 16, ∀ idx : Fin 8,
      let n1 := lo.val + 16 * hi.val
      let n2 := toggleCode3 n1 idx
      let R := (evalCubeTree n1 cubeAdaptiveTree).2
      (idx ∉ R) →
      (evalCubeTree n2 cubeAdaptiveTree).1 = (evalCubeTree n1 cubeAdaptiveTree).1) := by
  decide

/-! ## Section 5: Combined Sharpness and Witness Summary -/

/-- Unified summary bundling all three sharpness contrasts and all four `decide`-checked
executable witnesses of the Buhrman–Torenvliet (1994) resource-bounded injury method. -/
theorem bt94_sharpness_and_witnesses_bundle :
    (∀ (target : Word) (st₀ : NaiveNoInjuryState),
      target ∈ st₀.restraints →
      st₀.oracle target = false →
      ∀ t : Nat, (naiveNoInjuryRun target st₀ t).oracle target = false) ∧
    (¬ ∃ A : Word → Bool, ∀ q : Word, ∃ S : Nat, ∀ s ≥ S, oscOracle s q = A q) ∧
    (∀ (n : Nat) (O : Word → Bool) (R : List Word),
      diagLang O (List.replicate n true) = false →
      R.length < 2 ^ n →
      ∃ O' : Word → Bool,
        (∀ q ∈ R, O' q = O q) ∧
        diagLang O' (List.replicate n true) = true) ∧
    (∀ k : Fin 4, (witness1Trace 6).active k = true) ∧
    (∀ k : Fin 4, (cascadeTrace 15).injuries k = 2 ^ k.val - 1) ∧
    (∀ t : Fin 8, (mutualRun (t.val + 1)).bit ≠ (mutualRun t.val).bit) ∧
    (∀ lo hi : Fin 16, ∀ idx : Fin 8,
      let n1 := lo.val + 16 * hi.val
      let n2 := toggleCode3 n1 idx
      let R := (evalCubeTree n1 cubeAdaptiveTree).2
      (idx ∉ R) →
      (evalCubeTree n2 cubeAdaptiveTree).1 = (evalCubeTree n1 cubeAdaptiveTree).1) :=
  ⟨bt94_naive_no_injury_blocked_by_coding.1,
   bt94_infinite_injury_no_limit.2.1,
   bt94_poly_query_bound_finiteness.2,
   bt94_witness_four_req_preemption_stabilizes.2.2.2.2.2.2.1,
   bt94_witness_cascading_injury_budget_fin4.2.2.1,
   bt94_witness_mutual_injury_oscillation_fin2.1,
   bt94_witness_finite_restraint_preservation_cube.2.2⟩

end PNP.BT94
